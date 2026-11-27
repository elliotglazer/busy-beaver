"""Canonical flat natural-field encoding for the ordinary G proof stream.

This file defines packing only. Mathematical G validity additionally uses the
uncapped field grammar. It does not certify the general Buss-to-G translator.
"""
from typing import Iterable

class BadCode(ValueError):
    pass

def gamma_positive(value: int) -> str:
    if type(value) is not int or value < 1:
        raise BadCode("gamma input must be a positive integer")
    payload = bin(value)[2:]
    return "0" * (len(payload) - 1) + payload

def pack(fields: Iterable[int]) -> int:
    fields = tuple(fields)
    if any(type(x) is not int or x < 0 for x in fields):
        raise BadCode("fields must be natural numbers")
    bits = "1" + gamma_positive(len(fields) + 1)
    bits += "".join(gamma_positive(x + 1) for x in fields)
    return int(bits, 2)

def unpack(code: int) -> tuple[int, ...]:
    if type(code) is not int or code < 1:
        raise BadCode("code must be a positive integer")
    bits = bin(code)[2:]
    cursor = 1

    def take() -> int:
        nonlocal cursor
        zeroes = 0
        while cursor < len(bits) and bits[cursor] == "0":
            zeroes += 1
            cursor += 1
        if cursor == len(bits):
            raise BadCode("truncated gamma marker")
        end = cursor + zeroes + 1
        if end > len(bits):
            raise BadCode("truncated gamma payload")
        value = int(bits[cursor:end], 2)
        cursor = end
        return value

    count = take() - 1
    # Every field requires at least one bit. Check before the field loop.
    if count > len(bits) - cursor:
        raise BadCode("impossible field count")
    output = tuple(take() - 1 for _ in range(count))
    if cursor != len(bits):
        raise BadCode("trailing bits")
    return output

def bit_length_formula(fields: Iterable[int]) -> int:
    fields = tuple(fields)
    if any(type(x) is not int or x < 0 for x in fields):
        raise BadCode("fields must be natural numbers")
    return 1 + 2 * (len(fields) + 1).bit_length() - 1 + sum(
        2 * (x + 1).bit_length() - 1 for x in fields
    )
