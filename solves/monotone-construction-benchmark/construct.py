"""Construct six-input circuits by factoring truth tables and sharing common gates."""
from functools import lru_cache
from itertools import combinations
import subprocess

def values(n, gates):
    wires = [sum(((r >> i) & 1) << r for r in range(1 << n)) for i in range(n)]
    mask = (1 << (1 << n)) - 1
    for op, a, b in gates:
        if max(a,b) >= len(wires):
            break
        wires.append(wires[a] & wires[b] if op == 0 else wires[a] | wires[b] if op == 1 else mask ^ wires[a])
    return wires


def reduced(gates, steps, n):
    pins = list(range(6))
    wires = list(range(6))
    # Negative indices represent the two constants during restriction.
    for _, _, _, removed, _, neutral in steps:
        wires[pins.pop(removed)] = -2 if neutral else -1
    for i, old in enumerate(pins):
        wires[old] = i
    program = []
    existing = {}
    for op, a, b in gates:
        x,y = wires[a],wires[b]
        if op == 2 and x < 0:
            result = -3-x
        elif op != 2 and min(x,y) < 0:
            const,other = (x,y) if x < 0 else (y,x)
            result = other if const == op-2 else const
        elif op != 2 and x == y:
            result = x
        else:
            if op != 2 and x > y:
                x,y = y,x
            key = op,x,y
            if key not in existing:
                existing[key] = n+len(program)
                program.append(key)
            result = existing[key]
        wires.append(result)
    live = {wires[-1]}
    if wires[-1] < n:
        return []
    for j in reversed(range(len(program))):
        if n+j in live:
            live.update(program[j][1:])
    output = []
    indices = {i:i for i in range(n)}
    for j,(op,a,b) in enumerate(program):
        if n+j in live:
            indices[n+j] = n + len(output)
            output.append([op,indices[a],indices[b]])
    return output

FULL = (1 << 64) - 1
INPUTS = values(6, [])
AND, OR, NOT = range(3)


def cofactors(table, pin):
    column = INPUTS[pin]
    shift = 1 << pin
    low, high = table & ~column, table & column
    return low | (low << shift), high | (high >> shift)


@lru_cache(None)
def assignments(pins):
    mask = sum(1 << pin for pin in pins)
    return [(pattern, sum(1 << row for row in range(64) if row & mask == pattern))
            for pattern in range(64) if pattern & mask == pattern]


def group_factors(table, pins):
    """If the group selects just two distinct cofactors, yield both selector polarities."""
    distinct = {}
    for pattern, rows in assignments(pins):
        section = (table & rows) >> pattern
        for pin in pins:
            section |= section << (1 << pin)
        distinct[section] = distinct.get(section, 0) | rows
        if len(distinct) > 2:
            return
    if len(distinct) == 2:
        (low, low_rows), (high, high_rows) = distinct.items()
        pin = pins[0]
        column = INPUTS[pin]
        yield high_rows, pin, (low & ~column) | (high & column)
        yield low_rows, pin, (high & ~column) | (low & column)


def construct(target):
    # Intern expressions so a gate used twice costs one gate in the final circuit.
    gates = []
    tables = []
    cones = []
    interned = {}

    def node(op, a, b, table):
        key = op, a, b
        if key not in interned:
            wire = len(gates)
            interned[key] = wire
            gates.append(key)
            tables.append(table)
            cones.append(cones[a] | cones[b] | {wire} if op >= 0 else frozenset())
        return interned[key]

    direct = {table: node(-1, pin, pin, table) for pin, table in enumerate(INPUTS)}
    zero = direct[0] = node(-2, 0, 0, 0)
    one = direct[FULL] = node(-3, 0, 0, FULL)

    def invert(wire):
        if wire == zero:
            return one
        if wire == one:
            return zero
        op, a, _ = gates[wire]
        return a if op == NOT else node(NOT, wire, wire, FULL ^ tables[wire])

    direct.update({FULL ^ table: invert(pin) for pin, table in enumerate(INPUTS)})

    def join(op, a, b):
        left, right = tables[a], tables[b]
        table = left & right if op == AND else left | right
        if table == left:
            return a
        if table == right:
            return b
        if table in direct:
            return direct[table]
        return node(op, min(a,b), max(a,b), table)

    @lru_cache(None)
    def substitute(root, pin, selector):
        if root == pin:
            return selector
        op, a, b = gates[root]
        if op < 0:
            return root
        left = substitute(a, pin, selector)
        return invert(left) if op == NOT else join(op, left, substitute(b, pin, selector))

    def synth(table):
        if table in direct:
            return direct[table]
        return solve(table ^ FULL)[1] if table & 1 else solve(table)[0]

    @lru_cache(None)
    def solve(table):
        facets = {pin: cofactors(table, pin) for pin in range(6)}
        active = {pin: pair for pin, pair in facets.items() if pair[0] != pair[1]}
        choices = [[], []]
        for pin, (low, high) in active.items():
            for sign, (l, r) in enumerate(((low, high), (FULL ^ low, FULL ^ high))):
                a, b = synth(l), synth(r)
                if l & r == l or l & r == r:
                    pos = pin if l & r == l else invert(pin)
                    if pos != pin:
                        a, b = b, a
                    choices[sign].extend((join(OR, a, join(AND, pos, b)),
                                          join(AND, b, join(OR, pos, a))))
                else:
                    neg = invert(pin)
                    choices[sign].extend((join(OR, join(AND, neg, a), join(AND, pin, b)),
                                          join(AND, join(OR, pin, a), join(OR, neg, b))))
        for size in range(2, len(active)):
            for pins in combinations(active, size):
                for selector, pin, outer in group_factors(table, pins):
                    wire = synth(selector)
                    for sign, polarity in enumerate((outer, FULL ^ outer)):
                        choices[sign].append(substitute(synth(polarity), pin, wire))
        for (al, ar), (bl, br) in combinations(active.values(), 2):
            # Existentially eliminate a different input from each factor.
            # Recombine only when both factors together recover the target.
            for sign, (a, b) in enumerate(((al | ar, bl | br),
                                           (FULL ^ (al & ar), FULL ^ (bl & br)))):
                if a & b == (table if sign == 0 else FULL ^ table):
                    choices[sign].append(join(AND, synth(a), synth(b)))
                    choices[1-sign].append(join(OR, synth(FULL ^ a), synth(FULL ^ b)))
        def cost(wire):
            return len(cones[wire])
        best = [min(candidates, key=cost) for candidates in choices]
        return tuple(min((wire, invert(best[1-sign])), key=cost) for sign, wire in enumerate(best))

    root = synth(target)
    emitted = []
    wires = {pin: pin for pin in range(6)}
    for wire in sorted(cones[root]):
        op, a, b = gates[wire]
        wires[wire] = 6 + len(emitted)
        emitted.append([op, wires[a], wires[b]])
    # The desk form represents a gate output. Handle projections and constants explicitly.
    if not emitted:
        if root in (zero, one):
            emitted = [[NOT, 0, 0], [AND if root == zero else OR, 0, 6]]
        else:
            emitted = [[AND, root, root]]
    assert values(6, emitted)[-1] == target
    return emitted


def simplify(program, table, gates):
    payload = [len(gates), table, *(value for gate in gates for value in gate)]
    result = subprocess.run([program, '--simplify'], input=' '.join(map(str,payload)),
                            capture_output=True, text=True, check=True)
    if not result.stdout.strip():
        return None
    drop, source, edit, op, a, b = map(int,result.stdout.split())
    changed = [gate[:] for gate in gates]
    for j in range(drop+1,len(changed)):
        kind, left, right = changed[j]
        changed[j] = [kind, source if left == 6+drop else left, source if right == 6+drop else right]
    if edit >= 0:
        changed[edit] = [op,a,b]
    changed = reduced(changed, [], 6)
    assert changed and len(changed) < len(gates) and values(6,changed)[-1] == table
    return changed


REVERSED_ROWS = [int(format(row, '06b')[::-1], 2) for row in range(64)]



def monotone_cover(target, cap):
    """Factor minimal true rows, also trying the dual, and share repeated subexpressions."""
    if target in (0, FULL) or any(low & ~high for low, high in
                                  (cofactors(target, pin) for pin in range(6))):
        return None
    dual = sum((1 - ((target >> (63 - row)) & 1)) << row for row in range(64))
    forms = []
    for flipped, table in enumerate((target, dual)):
        primes = tuple(row for row in range(1, 64) if table >> row & 1 and
                       all(not (table >> (row ^ (1 << i)) & 1) for i in range(6) if row >> i & 1))
        # A subset partition costs exponential time in the number of prime terms.
        if len(primes) <= 10:
            forms.append((len(primes), flipped, primes))

    for _, flipped, primes in sorted(forms):
        nodes = [None] * 6
        dependencies = [frozenset() for _ in range(6)]
        shared = {}

        @lru_cache(None)
        def roots(terms):
            if len(terms) == 1 and terms[0].bit_count() == 1:
                return (terms[0].bit_length() - 1,)
            best = []

            def combine(op, left, right):
                for a in roots(left):
                    for b in roots(right):
                        needed = dependencies[a] | dependencies[b]
                        size = len(needed) + 1
                        if size > cap or (len(best) == 3 and size >= best[-1][0]):
                            continue
                        key = (op, min(a, b), max(a, b))
                        node = shared.get(key)
                        if node is None:
                            node = len(nodes)
                            shared[key] = node
                            nodes.append(key)
                            dependencies.append(needed | {node})
                        if (size, node) not in best:
                            best.append((size, node))
                            best.sort(key=lambda entry: entry[0])
                            del best[3:]

            for pin in range(6):
                bit = 1 << pin
                if all(term & bit for term in terms):
                    combine(AND, (bit,), tuple(term ^ bit for term in terms))
            for mask in range(1, 1 << (len(terms) - 1)):
                left = tuple(t for i, t in enumerate(terms) if mask >> i & 1)
                right = tuple(t for i, t in enumerate(terms) if not (mask >> i & 1))
                combine(OR, left, right)
            return tuple(node for _, node in best)

        for root in roots(primes):
            wires = {i: i for i in range(6)}
            gates = []
            for node in sorted(dependencies[root]):
                op, a, b = nodes[node]
                wires[node] = 6 + len(gates)
                gates.append([op ^ flipped, wires[a], wires[b]])
            if gates and values(6, gates)[-1] == target:
                return gates
    return None


def baseline(target, cap, program):
    # Reversing input order explores different choices among equal-size factorizations.
    reflected = sum(((target >> row) & 1) << i for i,row in enumerate(REVERSED_ROWS))
    for reverse, table in ((False,target),(True,reflected)):
        gates = construct(table)
        while gates and cap < len(gates) <= cap + 2:
            gates = simplify(program, table, gates)
        if gates and len(gates) <= cap:
            if reverse:
                gates = [[op, 5-a if a < 6 else a, 5-b if b < 6 else b] for op,a,b in gates]
            assert values(6,gates)[-1] == target
            return gates
    return None
