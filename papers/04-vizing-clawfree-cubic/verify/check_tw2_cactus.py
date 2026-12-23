"""Round 16. Exact integer Good checks for degree-two extensions.
Run with Python >= 3.9. Vertex i is bit i, and w is the highest bit.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

size = [bin(i).count("1") for i in range(1 << 12)]


def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b


def graph(n, edges):
    a = [1 << i for i in range(n)]
    for i, j in edges:
        a[i] |= 1 << j
        a[j] |= 1 << i
    return tuple(a)


def width_two(a):
    # At degree two, deleting and filling is a minor (contract either edge).
    # Conversely the removed vertex fits into a bag with its two neighbors.
    a = list(a)
    live = (1 << len(a)) - 1
    while live:
        for v in bits(live):
            nbr = a[v.bit_length()-1] & (live ^ v)
            if bin(nbr).count("1") <= 2:
                for u in bits(nbr):
                    a[u.bit_length()-1] |= nbr
                live ^= v
                break
        else:
            return False
    return True


def fair(x, k, dom):
    # x inclusion-minimal for cost k, so any fair k-family has union x.
    # Enumerate partitions by assigning the least remaining bit first.
    rows = [d for d in range(1, len(dom)) if size[d] < k]
    limits = [sum(1 << i for i, d in enumerate(rows) if size[d] == j)
              for j in range(k)]
    masks = {}

    def search(y, r, levels):
        for j in (range(1, size[y]-r+2) if r > 1 else [size[y]]):
            for extra in combinations(bits(y & (y-1)), j-1):
                s = (y & -y) | sum(extra)
                if s not in masks:
                    masks[s] = sum(1 << i for i, d in enumerate(rows)
                                   if d & s or not (s & ~dom[d]))
                m = masks[s]
                if any(m & levels[t] & limits[t] for t in range(1, k)):
                    continue
                new = [levels[0]] + [levels[t] | (levels[t-1] & m) for t in range(1, k)]
                if r == 1 or search(y ^ s, r-1, new):
                    return True
        return False

    return search(x, k, [-1] + [0]*(k-1))


def check(a):
    n = len(a)
    dom = [0]*(1 << n)
    cost = [n]*(1 << n)
    cost[0] = 0
    for d in range(1, 1 << n):
        dom[d] = dom[d & (d-1)] | a[(d & -d).bit_length()-1]
        cost[dom[d]] = min(cost[dom[d]], size[d])
    for x in reversed(range(1 << n)):
        for b in bits(x):
            if cost[x ^ b] > cost[x]:
                cost[x ^ b] = cost[x]
    # good_of_two handles every target of cost <= 2 (apply its proof
    # to the target itself). Larger supersets of equal cost inherit.
    for x, k in enumerate(cost):
        if k > 2 and all(cost[x ^ b] < k for b in bits(x)) and not fair(x, k, dom):
            return x, k
    return None


def sample(tw, trials=10000):
    rng = Random(1616 + tw)
    seen = set()
    counts = Counter()
    while len(seen) < trials:
        n = 8
        if tw:
            # Build in reverse elimination order, keeping a random subgraph.
            pairs = [(0, 1)]
            for i in range(2, n):
                u, v = rng.choice(pairs)
                pairs.extend([(u, i), (v, i)])
            u, v = rng.choice(pairs)
            p = rng.uniform(.5, 1)
            edges = [e for e in pairs if rng.random() < p]
        else:
            p = rng.uniform(.25, .65)
            edges = [e for e in combinations(range(n), 2) if rng.random() < p]
            u, v = rng.sample(range(n), 2)
        a = graph(n, edges)
        b = graph(n+1, edges + [(u, n), (v, n)])
        if b in seen or check(a):
            continue
        seen.add(b)
        if tw:
            assert width_two(b)
        bad = check(b)
        counts['edge' if a[u] & (1 << v) else 'nonedge'] += 1
        if bad:
            if not counts['bad']:
                print('first failure', a, (u, v), b, 'target/cost', bad)
            counts['bad'] += 1
            counts['bad_base_tw2'] += width_two(a)
            counts['bad_result_tw2'] += width_two(b)
            counts['bad_edge'] += bool(a[u] & (1 << v))
    print('tw2' if tw else 'unrestricted', len(seen), dict(counts))


# Terminal modes: selected free, optional, required. Each triple delegates
# modes to the two children and lists the cost of buying the vertex once.
MODES = (((0, 0, 0),),
         ((0, 0, 1), (1, 1, 0)),
         ((0, 0, 1), (1, 2, 0), (2, 1, 0)))


def cost_join(a, b, mode):
    if mode == 'parallel':
        return tuple(min(a[3*i+j] + b[3*s+t] + w + z
                         for i, s, w in x for j, t, z in y)
                     for x in MODES for y in MODES)
    return tuple(min(a[3*i+t] + b[3*s+j] + w for t, s, w in MODES[mode])
                 for i in range(3) for j in range(3))


def closure():
    # Allow a missing edge as a second leaf (partial 2-trees).
    tables = {(0, 0, 1, 0, 0, 1, 1, 1, 2), (0, 0, 0, 0, 0, 1, 0, 1, 1)}
    while True:
        n = len(tables)
        for a, b, mode in product(tuple(tables), tuple(tables), (1, 2, 'parallel')):
            t = cost_join(a, b, mode)
            tables.add(tuple(v-t[0] for v in t))
        if len(tables) == n:
            assert n == 30
            print("Normalized domination tables", n)
            return


def path(i, j, *rest):
    return ('series', (i, j), path(j, *rest)) if rest else (i, j)


def parallel(left, right):
    return ('parallel', left, right)


def network():
    # Explicit two-terminal SP decomposition. Each of the five consecutive
    # sections consists of two paths in parallel.
    a = parallel(path(8, 0, 4), path(8, 1, 4))
    b = parallel(path(4, 13), path(4, 2, 3, 13))
    c = parallel(path(8, 12), path(8, 6, 5, 7, 12))
    d = parallel(path(12, 14), path(12, 10, 9, 11, 14))
    e = parallel(path(14, 13), path(14, 16, 15, 17, 13))
    return parallel(('series', a, b), ('series', c, ('series', d, e)))


def certificate_dp(tree, family):
    """Minimum cost to satisfy every member of a given family.

    Keep terminal selection and domination bits, and two masks on the
    unfinished sets (met, has an undominated vertex). A completed set must
    be met or have no undominated vertex. Singleton families encode covers.
    """
    labels = {v: sum(1 << i for i, s in enumerate(family) if v in s)
              for v in range(18)}

    def visit(node):
        if len(node) == 2:
            u, v = node
            table = {(i, j, i | j, i | j, 0, 0): 0 for i, j in product(range(2), repeat=2)}
            return u, v, {u, v}, {(u, v)}, table
        mode, left, right = node
        u, x, a, ea, ta = visit(left)
        y, v, b, eb, tb = visit(right)
        series = mode == 'series'
        if series:
            assert x == y and a & b == {x}
        else:
            assert u == y and v == x and a & b == {u, v}
        inside = (a | b) - {u, v}
        done = sum(1 << i for i, s in enumerate(family) if s <= inside)
        table = {}
        for (i, j, di, dj, h, r), price in ta.items():
            for (l, m, dl, dm, g, s), fee in tb.items():
                hit, miss, cost = h | g, r | s, price + fee
                if series:
                    if j != l:
                        continue
                    cost += j
                    if j:
                        hit |= labels[x]
                    if not (dj or dl):
                        miss |= labels[x]
                    flags = (i, m, di, dm)
                else:
                    if (i, j) != (l, m):
                        continue
                    flags = (i, j, di | dl, dj | dm)
                if done & miss & ~hit:
                    continue
                state = flags + (hit & ~done, miss & ~done)
                table[state] = min(cost, table.get(state, cost))
        return u, v, a | b, ea | eb, table

    u, v, vertices, edges, table = visit(tree)
    assert vertices == set(range(18))
    costs = []
    for (i, j, di, dj, hit, miss), cost in table.items():
        for t, chosen, dominated in ((u, i, di), (v, j, dj)):
            if chosen:
                hit |= labels[t]
            if not dominated:
                miss |= labels[t]
        if not (miss & ~hit):
            costs.append(cost + i + j)
    return graph(18, edges), min(costs)


def mask(vertices):
    return sum(1 << i for i in vertices)


def verify_dual(a, target, k, rows, denominator):
    def closed(d):
        out = 0
        for v in bits(d):
            out |= a[v.bit_length()-1]
        return out

    # All smaller center sets extend to size k-1.
    x = mask(target)
    assert all(x & ~closed(mask(d)) for d in combinations(range(len(a)), k-1))
    assert any(not x & ~closed(mask(d)) for d in combinations(range(len(a)), k))
    pairs = [(d, closed(d)) for d in rows]
    y, minimum = x, len(rows)
    while y:
        minimum = min(minimum, sum(bool(y & d or not (y & ~nb)) for d, nb in pairs))
        y = (y-1) & x
    total = sum(bin(d).count("1") for d in rows)
    assert minimum == denominator and total < k * denominator
    print(len(a), "vertices, target cost", k, "fair upper bound", f"{total}/{minimum}")



def full_obstruction(a, target):
    # Vertex numbering agrees with FullExample in Lean.
    omitted = sorted(set(range(18)) - target)
    edges = [(20+i, 20+j) for i, j in combinations(range(18), 2) if a[i] >> j & 1]
    for i, y in enumerate(omitted):
        u, v = 10+2*i, 11+2*i
        edges += [(u, v), (20+y, u), (20+y, v), (u, u-10), (v, v-10)]
    h = graph(38, edges)
    assert width_two(h)
    old = {20+x for x in target}
    leaves = set(range(10))
    parents = set(range(10, 20))

    def covers(d):
        result = 0
        for i in d:
            result |= h[i]
        return result

    # The ten leaf neighborhoods are disjoint and miss all old targets.
    # Any cover must also pay the six-center restricted cost on old vertices.
    for i in leaves:
        assert h[i] == mask([i, i+10])
    assert all(h[i] & mask(old) == 0 for i in leaves | parents)
    assert covers(parents | {24, 25, 28, 29, 33, 35}) == (1 << 38)-1
    assert covers(parents) | mask(old) == (1 << 38)-1
    base_covers = [(2,4,5,11,12,15), (0,1,3,7,9,16), (2,5,8,10,14,15),
                   (0,4,7,9,13,15), (2,4,6,9,12,17)]
    for p in leaves:
        seen = set()
        for k, d in enumerate(base_covers):
            centers = {20+j for j in d}
            for j in leaves - {p}:
                # The sibling's parent can be omitted when d buys the anchor.
                leaf = omitted[p//2] in d if j == (p ^ 1) else j % 2 == k % 2
                centers.add(j if leaf else j+10)
            assert len(centers) == 15
            assert covers(centers) == ((1 << 38)-1) ^ (1 << p)
            seen |= centers
        assert old | (leaves - {p}) <= seen
    print("38 vertices, gamma = 16, verified 50 near-covers forcing the full fair gap")


def witnesses():
    small = (177, 214, 30, 92, 31, 97, 106, 131)
    assert small[7] == 131 and (small[2] | small[5]) & 127 == 127
    verify_dual(small, set(range(8)) - {4}, 3,
                [3, 4, 9, 17, 18, 32, 65, 66, 80, 136, 192], 7)
    target = {0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15}
    a, cost = certificate_dp(network(), [{x} for x in target])
    assert cost == 6 and width_two(a)
    assert a == (273, 274, 28, 8204, 8215, 224, 352, 4256, 4419, 3584, 5632,
                 18944, 21888, 155672, 96256, 229376, 114688, 172032)
    rows = [{4,5,8,9,13}, {2,5,8,14,15}, {2,4,6,10,15}, {4,8,9,13,15},
            {4,5,8,9,16}, {3,5,8,9,16}, {4,7,9,13,15}, {2,5,8,12,17},
            {2,5,8,9,17}, {2,4,6,14,17}, {4,6,10,14,15}, {4,6,10,11,17},
            {11}, {14}, {10}, {3}, {3}]
    verify_dual(a, target, 6, list(map(mask, rows)), 11)
    f = [{7,8,11,12}, {0,4,13}, {1,2,3}, {5,6}, {9,10}, {15,16}]
    assert certificate_dp(network(), f)[1] == 6
    assert certificate_dp(network(), [{v} for v in range(18)])[1] == 6
    for n in range(6):
        for d in combinations(range(18), n):
            near = 0
            for v in d:
                near |= a[v]
            assert sum(bool(set(d) & s or not (mask(s) & ~near)) for s in f) <= n
    print("Full graph: gamma = 6, fair family of six verified by DP and enumeration")
    full_obstruction(a, target)


if __name__ == '__main__':
    sample(False)
    sample(True)
    closure()
    witnesses()
