"""Interpreter and exact serializer for the QIL first-order instruction language.

There is no primitive parser, substitution operation, proof rule, or checker.
The execution cap is diagnostic and raises BudgetExceeded, never rejection.
"""
import re


class Reject(Exception): pass
class BudgetExceeded(Exception): pass


def parse_program(text):
    # Semicolon comments end at newline; strings are not part of QIL.
    text = re.sub(r';[^\n]*', '', text)
    words = re.findall(r'\(|\)|[^\s()]+', text)
    roots, stack = [], []
    for word in words:
        if word == '(':
            stack.append([])
        elif word == ')':
            if not stack: raise ValueError('unmatched close')
            node = stack.pop()
            (stack[-1] if stack else roots).append(node)
        else:
            if not stack: raise ValueError('top-level atom')
            stack[-1].append(int(word) if word.isdecimal() else word)
    if stack: raise ValueError('unclosed form')
    return roots


def data_value(tree):
    if type(tree) is int: return tree
    if tree == 'nil': return None
    if not isinstance(tree, list): raise ValueError('non-numeric data atom')
    value = None
    for item in reversed(tree):
        value = (data_value(item), value)
    return value


class Program:
    PRIMITIVES = ('nil?', 'nat?', 'cons', 'head', 'tail', 'add', 'sub', 'half', 'eqn', 'ltn', 'fail')

    def __init__(self, forms):
        self.forms, self.defs, self.data = forms, {}, {}
        for form in forms:
            if form[0] == 'def' and len(form) == 4:
                _, name, args, body = form
                if name in self.defs or name in self.PRIMITIVES: raise ValueError('duplicate definition')
                self.defs[name] = (args, body)
            elif form[0] == 'data' and len(form) == 3:
                self.data[form[1]] = data_value(form[2])
            else:
                raise ValueError('bad top-level form')

    @staticmethod
    def primitive(name, args):
        def arity(n):
            if len(args) != n: raise ValueError('primitive arity')
        def nat(x):
            if type(x) is not int or x < 0: raise Reject('natural operand required')
            return x
        if name == 'fail':
            arity(0)
            raise Reject('explicit reject')
        if name == 'nil?': arity(1); return int(args[0] is None)
        if name == 'nat?': arity(1); return int(type(args[0]) is int)
        if name == 'cons': arity(2); return (args[0], args[1])
        if name in ('head', 'tail'):
            arity(1)
            if not isinstance(args[0], tuple): raise Reject('non-cons operand')
            return args[0][0 if name == 'head' else 1]
        if name == 'half': arity(1); return nat(args[0]) // 2
        arity(2)
        a, b = nat(args[0]), nat(args[1])
        if name == 'add': return a + b
        if name == 'sub': return max(0, a - b)
        if name == 'eqn': return int(a == b)
        if name == 'ltn': return int(a < b)
        raise ValueError('unknown primitive')

    def run(self, function, args, *, limit=5000000):
        params, expr = self.defs[function]
        if len(params) != len(args): raise ValueError('call arity')
        env, stack, steps, max_stack = dict(zip(params, args)), [], 0, 0
        while True:
            steps += 1
            if steps > limit: raise BudgetExceeded(limit)
            max_stack = max(max_stack, len(stack))
            if type(expr) is int:
                value = expr
            elif isinstance(expr, str):
                if expr == 'nil': value = None
                elif expr in env: value = env[expr]
                elif expr in self.data: value = self.data[expr]
                else: raise ValueError(f'unbound name {expr}')
            else:
                op = expr[0]
                if op == 'if':
                    if len(expr) != 4: raise ValueError('if arity')
                    stack.append(('if', expr[2], expr[3], env))
                    expr = expr[1]
                    continue
                if op == 'let':
                    if len(expr) != 4 or not isinstance(expr[1], str): raise ValueError('let form')
                    stack.append(('let', expr[1], expr[3], env))
                    expr = expr[2]
                    continue
                if len(expr) > 1:
                    stack.append(('args', op, expr[2:], [], env))
                    expr = expr[1]
                    continue
                value = self.primitive(op, [])
            while stack:
                frame = stack.pop()
                if frame[0] == 'if':
                    _, yes, no, env = frame
                    if type(value) is not int: raise Reject('non-natural condition')
                    expr = yes if value else no
                    break
                if frame[0] == 'let':
                    _, name, expr, old_env = frame
                    env = dict(old_env)
                    env[name] = value
                    break
                _, op, rest, vals, old_env = frame
                vals.append(value)
                if rest:
                    stack.append(('args', op, rest[1:], vals, old_env))
                    expr, env = rest[0], old_env
                    break
                if op in self.PRIMITIVES:
                    value = self.primitive(op, vals)
                    continue
                params, expr = self.defs[op]
                if len(params) != len(vals): raise ValueError('function arity')
                env = dict(zip(params, vals))
                break
            else:
                return value, {'expression_steps': steps, 'max_continuations': max_stack}


def gamma(k):
    bits = bin(k)[2:]
    return '0' * (len(bits) - 1) + bits


def serialize(forms):
    """QIL1 bit format. 00=list, 01=nat, 10=symbol, 11 reserved.

    Header: 32 ASCII bits QIL1; gamma(symbol_count+1); sorted UTF-8 symbol
    strings, each gamma(byte_length+1), then literal bytes. Then one AST root.
    Lists carry gamma(length+1); naturals gamma(value+1); symbols gamma(index+1).
    """
    symbols, nodes, applications, literals = set(), 0, 0, 0
    stack = [forms]
    while stack:
        node = stack.pop()
        nodes += 1
        if isinstance(node, str): symbols.add(node)
        elif type(node) is int: literals += 1
        else:
            applications += 1
            stack.extend(node)
    symbols = sorted(symbols)
    indexes = {symbol: i for i, symbol in enumerate(symbols)}
    parts = [''.join(f'{b:08b}' for b in b'QIL1'), gamma(len(symbols) + 1)]
    for symbol in symbols:
        encoded = symbol.encode('utf-8')
        parts.extend((gamma(len(encoded) + 1), ''.join(f'{b:08b}' for b in encoded)))
    stack = [forms]
    while stack:
        node = stack.pop()
        if type(node) is int: parts.extend(('01', gamma(node + 1)))
        elif isinstance(node, str): parts.extend(('10', gamma(indexes[node] + 1)))
        else:
            parts.extend(('00', gamma(len(node) + 1)))
            stack.extend(reversed(node))
    bits = ''.join(parts)
    padded = bits + '0' * ((-len(bits)) % 8)
    payload = bytes(int(padded[i:i + 8], 2) for i in range(0, len(padded), 8))
    return payload, {'serialized_bits': len(bits), 'serialized_bytes_padded': len(payload),
                     'AST_nodes_including_data_and_forms': nodes, 'list_nodes': applications,
                     'natural_literals': literals, 'distinct_symbols': len(symbols),
                     'symbol_table': symbols, 'padding_zero_bits': len(padded) - len(bits)}


def deserialize(payload, bit_length):
    if len(payload) != (bit_length + 7) // 8:
        raise ValueError('byte framing')
    full = ''.join(f'{byte:08b}' for byte in payload)
    if any(bit != '0' for bit in full[bit_length:]):
        raise ValueError('nonzero padding')
    bits, pos = full[:bit_length], 0
    def get(n):
        nonlocal pos
        if pos + n > len(bits): raise ValueError('truncated QIL1')
        result = bits[pos:pos + n]
        pos += n
        return result
    def read_gamma():
        zeros = 0
        while get(1) == '0': zeros += 1
        return int('1' + get(zeros), 2)
    if int(get(32), 2).to_bytes(4, 'big') != b'QIL1':
        raise ValueError('magic')
    count = read_gamma() - 1
    symbols = []
    for _ in range(count):
        size = read_gamma() - 1
        symbols.append(bytes(int(get(8), 2) for _ in range(size)).decode('utf-8'))
    if symbols != sorted(set(symbols)): raise ValueError('symbol table order')
    def tree():
        tag = get(2)
        value = read_gamma() - 1
        if tag == '00': return [tree() for _ in range(value)]
        if tag == '01': return value
        if tag == '10':
            if value >= len(symbols): raise ValueError('symbol index')
            return symbols[value]
        raise ValueError('reserved tag')
    root = tree()
    if pos != len(bits): raise ValueError('trailing QIL1 bits')
    return root
