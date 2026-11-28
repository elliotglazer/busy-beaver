"""Gamma-framed segmented circuit diagrams for deterministic binary blank TMs.

Rows and transitions are literal. The exhaustive checker can require exponential
time; max_steps is a caller work budget, never a semantic history bound.
"""
from dataclasses import dataclass


class Invalid(ValueError):
    pass


class WorkBudget(Exception):
    pass


def width(n):
    return max(1, n.bit_length())


def gamma(n):
    if n <= 0:
        raise Invalid("gamma field must be positive")
    value = format(n, "b")
    return "0" * (len(value) - 1) + value


class Reader:
    def __init__(self, value):
        if type(value) is not int or value < 1:
            raise Invalid("missing marker")
        self.bits = format(value, "b")
        self.at = 1

    def positive(self):
        first = self.bits.find("1", self.at)
        if first < 0:
            raise Invalid("truncated gamma")
        stop = first + (first - self.at) + 1
        if stop > len(self.bits):
            raise Invalid("truncated gamma payload")
        self.at = stop
        return int(self.bits[first:stop], 2)


@dataclass(frozen=True)
class Circuit:
    inputs: int
    # Each gate is (0,), (1,), or (2,left,right). Wires start at zero.
    gates: tuple
    outputs: tuple

    def bits(self):
        fields = [gamma(len(self.gates) + 1)]
        for gate in self.gates:
            fields.append(gamma(gate[0] + 1))
            fields.extend(gamma(x + 1) for x in gate[1:])
        fields.extend(gamma(x + 1) for x in self.outputs)
        return "".join(fields)

    @classmethod
    def parse(cls, reader, inputs, outputs):
        count = reader.positive() - 1
        if count + outputs > len(reader.bits) - reader.at:
            raise Invalid("unfunded gate or output count")
        gates = []
        for i in range(count):
            tag = reader.positive() - 1
            if tag in (0, 1):
                gates.append((tag,))
            elif tag == 2:
                left = reader.positive() - 1
                right = reader.positive() - 1
                if max(left, right) >= inputs + i:
                    raise Invalid("forward or cyclic edge")
                gates.append((2, left, right))
            else:
                raise Invalid("unknown gate")
        wires = tuple(reader.positive() - 1 for _ in range(outputs))
        if any(i >= inputs + count for i in wires):
            raise Invalid("unknown output wire")
        return cls(inputs, tuple(gates), wires)

    def evaluate(self, x):
        if not 0 <= x < (1 << self.inputs):
            raise Invalid("input does not fit")
        wires = [(x >> i) & 1 for i in reversed(range(self.inputs))]
        for gate in self.gates:
            if len(gate) == 1:
                wires.append(gate[0])
            else:
                wires.append(1 ^ (wires[gate[1]] & wires[gate[2]]))
        value = 0
        for i in self.outputs:
            value = 2 * value + wires[i]
        return value


@dataclass(frozen=True)
class Diagram:
    blocks: int
    local_bound: int
    radius: int
    length: Circuit
    row: Circuit

    def code(self):
        header = gamma(self.blocks) + gamma(self.local_bound) + gamma(self.radius + 1)
        return int("1" + header + self.length.bits() + self.row.bits(), 2)

    @classmethod
    def parse(cls, value, controls):
        stream = Reader(value)
        blocks = stream.positive()
        local_bound = stream.positive()
        radius = stream.positive() - 1
        if radius > len(stream.bits):
            raise Invalid("unfunded radius")
        ju = width(blocks)
        su = width(local_bound)
        length = Circuit.parse(stream, ju, su)
        row_size = width(controls - 1) + width(2 * radius) + 2 * radius + 1
        row = Circuit.parse(stream, ju + su, row_size)
        if stream.at != len(stream.bits):
            raise Invalid("trailing bits")
        return cls(blocks, local_bound, radius, length, row)

    def fields(self, j, u, controls):
        bits = self.row.evaluate((j << width(self.local_bound)) | u)
        tape_size = 2 * self.radius + 1
        tape = bits & ((1 << tape_size) - 1)
        high = bits >> tape_size
        head_size = width(2 * self.radius)
        offset = high & ((1 << head_size) - 1)
        control = high >> head_size
        if offset >= tape_size or control >= controls:
            raise Invalid("invalid physical configuration")
        return control, offset, tape


def check(table, witness, max_steps=None):
    # Table[q][bit] is (written bit, -1 or +1, new control).
    controls = len(table) + 1
    if controls < 2 or any(len(row) != 2 for row in table):
        raise Invalid("invalid table shape")
    for row in table:
        for write, move, nxt in row:
            if write not in (0, 1) or move not in (-1, 1) or not 0 <= nxt < controls:
                raise Invalid("invalid table action")
    d = Diagram.parse(witness, controls)
    first = d.fields(0, 0, controls)
    if first != (0, d.radius, 0):
        raise Invalid("not the literal blank start")
    steps = 0
    previous = None
    for j in range(d.blocks):
        ell = d.length.evaluate(j)
        if not 1 <= ell <= d.local_bound:
            raise Invalid("invalid block length")
        current = d.fields(j, 0, controls)
        if previous is not None and current != previous:
            raise Invalid("unequal boundary rows")
        for u in range(ell):
            if max_steps is not None and steps >= max_steps:
                raise WorkBudget("exhaustive check reached its caller budget")
            control, head, tape = current
            if control == controls - 1:
                raise Invalid("halted before final endpoint")
            shift = 2 * d.radius - head
            read = (tape >> shift) & 1
            write, move, nxt = table[control][read]
            updated = (tape & ~(1 << shift)) | (write << shift)
            next_head = head + move
            if not 0 <= next_head <= 2 * d.radius:
                raise Invalid("move leaves represented interval")
            required = (nxt, next_head, updated)
            current = d.fields(j, u + 1, controls)
            if current != required:
                raise Invalid("incorrect literal transition")
            steps += 1
        previous = current
    if previous[0] != controls - 1:
        raise Invalid("final control is live")
    return steps
