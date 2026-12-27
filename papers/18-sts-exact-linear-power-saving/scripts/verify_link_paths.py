"""Exact small-order checks of (5.10), (A.14) and (A.33) before truncation.

Fix root 0. By relabelling this suffices for any specified root. Check path
weights after clearing common powers of h, with positive integer ambient
multipliers. These checks use no assumption about existence of a scaling.
"""
from collections import Counter
from itertools import combinations
from math import prod


def packings(n):
    """List each triangle packing once by increasing index of the last block."""
    triples = [(t, frozenset(combinations(t, 2))) for t in combinations(range(n), 3)]

    def visit(start, blocks, used):
        yield blocks, used
        for i in range(start, len(triples)):
            t, pairs = triples[i]
            if used.isdisjoint(pairs):
                yield from visit(i + 1, blocks + (t,), used | pairs)
    yield from visit(0, (), frozenset())


def verify(n):
    vertices = range(1, n)
    levels, insertions = Counter(), Counter()
    deletions, additions = Counter(), Counter()
    forward, reverse, same, signed = Counter(), Counter(), Counter(), Counter()
    for blocks, used in packings(n):
        level = len(blocks)
        levels[level] += 1
        leave = [set(range(n)) - {v} for v in range(n)]
        for a, b in used:
            leave[a].remove(b)
            leave[b].remove(a)
        insertions[level] += sum(len(leave[a] & leave[b]) for a in range(n) for b in leave[a])
        mate = {}
        for x, a, b in blocks:
            if x == 0:
                mate[a], mate[b] = b, a
        free = leave[0]
        assert set(vertices) - free == set(mate)
        graph = {v: leave[v] - {0} for v in vertices}
        for a, b in mate.items():
            graph[a].add(b)
        f = {a: 1 + len(graph[a]) for a in vertices}

        # Compare counts of each observable input, before averaging over levels.
        ambient = tuple(tuple(sorted(graph[a])) for a in vertices)
        for a in mate:
            deletions[level, ambient, frozenset(free), a] += 1
        for a in free:
            for b in graph[a] & free:
                additions[level + 1, ambient, frozenset(free - {a, b}), a] += 1

        # The next edge is a leave edge. A matched endpoint forces the next step.
        def walks(path):
            for y in leave[path[-1]] - {0}:
                if y in path:
                    continue
                if y in free:
                    yield path + (y,)
                elif mate[y] not in path:
                    extended = path + (y, mate[y])
                    yield extended
                    yield from walks(extended)

        def paired_product(path):
            return prod(f[a] * f[b] for a, b in zip(path[::2], path[1::2]))

        for a in free:
            for path in walks((a,)):
                b = path[-1]
                if b in free:
                    if len(path) >= 4:
                        forward[level, ambient, path] += paired_product(path)
                else:
                    weight, rem = divmod(paired_product(path[:-1]), f[a])
                    assert rem == 0
                    psi = len(leave[a]) - len(leave[b]) - 2
                    same[level, ambient, path, psi] += weight
                    signed[level, len(path)] += weight * psi
        # Enumerate from the target independently. Its first and last edges
        # must both be link matching edges. No endpoint is free here.
        for a, b in mate.items():
            for path in walks((a, b)):
                if path[-1] in mate:
                    reverse[level - 1, ambient, path] += f[a] * f[path[-1]] * paired_product(path[1:-1])

    for i in levels:
        assert insertions[i] == 6 * (i + 1) * levels[i + 1]
    assert deletions == additions and forward == reverse
    assert {len(key[2]) for key in forward} == set(range(4, n, 2))
    assert any(key[-1] != 0 for key in same)
    assert all(same[i, g, path[::-1], -psi] == weight
               for (i, g, path, psi), weight in same.items())
    assert all(value == 0 for value in signed.values())
    print(f"[PASS] N={n}, {sum(levels.values())} packings, level sizes {list(levels.values())}. "
          "Exact insertions, ordered deletion, weighted forward/reverse and signed same-size paths.")


if __name__ == "__main__":
    for order in (6, 7):
        verify(order)
