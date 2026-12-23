"""Round 17. Python 3.10+, deterministic bit-mask experiments."""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache, reduce
from random import Random


def bits(m):
    while m:
        yield m & -m
        m &= m - 1


def row(a, b):
    return a[b.bit_length() - 1]


def add(a, m):
    b = 1 << len(a)
    for v in bits(m):
        a[v.bit_length() - 1] |= b
    a.append(m | b)


def dh(r, n):
    a = [1]
    for i in range(1, n):
        j = r.randrange(i)
        v = 1 << j
        add(a, r.choices([v, a[j], a[j] ^ v], [6, 2, 4])[0] or v)
    return a


def solver(a):
    @lru_cache(None)
    def solve(x):
        if not x:
            return 0
        u = min(bits(x), key=lambda v: row(a, v).bit_count())
        opts = {x & row(a, c) for c in bits(row(a, u))}
        return 1 + min(
            solve(x ^ z) for z in opts if not any(z != t and z & t == z for t in opts)
        )

    return solve


def critical(x, g):
    k = g(x)
    for v in bits(x):
        if g(x ^ v) == k:
            x ^= v
    return x


def alpha(a, x):
    if not x:
        return 0
    u = x & -x
    return max(1 + alpha(a, x & ~row(a, u)), alpha(a, x ^ u))


def pilot():
    r = Random(17)
    seen = Counter()
    while sum(seen.values()) < 3000:
        a = dh(r, r.randint(10, 30))
        x = (1 << len(a)) - 1
        g = solver(a)
        k = g(x)
        if k < 4:
            continue
        t = critical(x, g)
        d = alpha(a, t) - k
        if d and not seen[d]:
            print("gap", d, a, k, t, flush=True)
        seen[d] += 1
    print(seen)


# States B,I,J,E,N,D. Plain, bonus and spare families (D has two spares).
@dataclass
class State:
    t: str
    f: tuple = ()
    plus: tuple = ()
    z: int = 0
    w: int = 0

    def bonus(self):
        return self.plus or self.f + (self.z,)


def combine(l, r, op, final=False):
    a, b = l.t, r.t
    f = l.f + r.f
    z = l.z | r.z
    if final:
        assert op != "F"
        top = combine(l, r, "P")
        return top.bonus() if top.t in "IND" else top.f
    if op == "F":
        if a in "IND" or b in "IND":
            if a in "BEI" or b in "BEI":
                p = l.bonus() + r.f if a in "IND" else l.f + r.bonus()
                return State("I", f, p)
            if a == "J":
                return State(b, f, z=r.z, w=r.w)
            if b == "J":
                return State(a, f, z=l.z, w=l.w)
            return State("D", f, z=l.z, w=r.z)
        if "B" in a + b:
            return State("B", f)
        if "E" in a + b:
            return State("E", f, z=z)
        return State("J", f)
    if op == "T":
        if a in "BEI" or b in "BEI":
            if a in "BEI" and b in "BEI" or "B" in a + b:
                return State("B", f)
            if "I" in a + b:
                return State("I", f, l.bonus() + r.f if a == "I" else l.f + r.bonus())
            # E with J or N: if jL free and jR free, j free; E+N => I
            if "J" in a + b:
                return State("E", f, z=z)
            return State("I", f, f + (z,))
        if a + b == "JJ":
            return State("J", f)
        if a + b == "DD":
            return State("D", f, z=z, w=l.w | r.w)
        return State("N", f, z=z)
    assert op == "P"
    if a in "BEI":
        if a == "B" or b in "BEI":
            return State("B", f)
        if a == "I":
            return State("I", f, l.bonus() + r.f)
        if b == "J":
            return State("E", f, z=l.z)
        return State("I", f, f + (z,))
    if b in "BJE":
        if a == "J" or b == "B":
            return State("J", f)
        if b == "E":
            return State("N", f, z=z)
        return State(a, f, z=l.z, w=l.w)
    g = l.f + r.bonus()
    if a != "D" or b == "I":
        return State("B", g)
    if b == "N":
        return State("E", f + (z,), z=l.w)
    return State("I", g, f + (z, l.w | r.w))


def make(r, n, mode):
    a = [1]
    steps = []
    for i in range(1, n):
        j = r.randrange(i)
        op = r.choices("PTF", weights=[6, 2, 4])[0]
        if mode == 1:
            op = "P" if i % 2 else "F"
            j = max(0, i - 2) if i % 2 else i - 1
        if mode == 2:
            j = r.randrange(min(i, 2)) if i < n // 2 else j
            op = "F" if 1 < i < n // 2 else "P"
        if mode == 3:
            op = "FPP"[i % 3]
            j = i - 2 if op == "F" else (i - 1 if i % 3 == 2 else j)
        if i == 1:
            op = "P"
        v = 1 << j
        add(a, {"P": v, "T": a[j], "F": a[j] ^ v}[op])
        steps.append((j, i, op))
    return a, steps


def certificate(steps, x):
    states = [
        State("N", z=v) if v & x else State("J") for v in bits((2 << len(steps)) - 1)
    ]
    for j, i, op in steps[::-1]:
        states[j] = combine(states[j], states[i], op, i == 1)
    return states[0]


def fair(a, x, f, g):
    assert (
        len(f) == g(x)
        and all(s and not s & ~x for s in f)
        and sum(f) == reduce(int.__or__, f, 0)
    )

    # Check every choice of groups to hit or cover as a transversal problem.
    @lru_cache(None)
    def minimum(req):
        if not req:
            return 0
        u = min(req, key=int.bit_count)
        return 1 + min(
            minimum(req.difference(t for t in req if t & v)) for v in bits(u)
        )

    def check(i, req, n):
        if i == len(f):
            return minimum(req) >= n
        return (
            check(i + 1, req, n)
            and check(i + 1, req | {f[i]}, n + 1)
            and check(i + 1, req.union(row(a, v) for v in bits(f[i])), n + 1)
        )

    return check(0, frozenset(), 0)


def testdh(count=3000):
    r = Random(171)
    seen = Counter()
    i = 0
    unique = set()
    modes = Counter()
    while i < count:
        mode = r.choices([0, 1, 2, 3], [9, 1, 2, 2])[0]
        a, steps = make(r, r.randint(10, 30), mode)
        if tuple(a) in unique:
            continue
        g = solver(a)
        x = (1 << len(a)) - 1
        if g(x) > 7 or g(x) < 4 + (i // 10) % 4:
            continue
        unique.add(tuple(a))
        modes[mode] += 1
        for y in (x, r.getrandbits(len(a))):
            f = certificate(steps, y)
            try:
                assert fair(a, y, f, g)
            except AssertionError:
                print(a, steps, y, g(y), f)
                raise
        seen[g(x)] += 1
        i += 1
    print(
        "DH",
        seen,
        "modes",
        modes,
        "orders",
        min(map(len, unique)),
        max(map(len, unique)),
        flush=True,
    )


def lean_cases():
    """Emit the transition proofs. Lean checks all choices independently."""
    names = dict(zip("BIJEND", ["both", "emit", "cover", "either", "single", "pair"]))

    def pattern(a, x):
        return (
            names[a]
            + " "
            + x
            + (" " + x + "j" if a in "EN" else "")
            + " "
            + x
            + "f"
            + (" " + x + "p" if a == "I" else "")
        )

    def options(a, x):
        o = [(x, a in "BIE", a in "BJ", 0)]
        if a in "EN":
            o.append((x + "j", a == "N", True, int(a == "N")))
        return o + [(p + ".buy", True, j, 1) for p, i, j, c in o if not c and not i]

    def pay(i, j, c):
        for p, h, l, d in options(a, "x"):
            for q, u, v, e in options(b, "y"):
                if d + e != c or i and not (h or op != "P" and u):
                    continue
                if j and not (l or op != "F" and u):
                    continue
                if (op == "P" or j) and not (v or op != "F" and h):
                    continue
                return (
                    "(t.pay"
                    + ("L" if d else "R" if e else "")
                    + " "
                    + p
                    + " "
                    + q
                    + ")"
                )
        raise ValueError((op, a, b, i, j, c))

    def lock(a, x):
        return x + "f" + {"J": "", "N": ".locked", "D": ".one.locked"}[a]

    def plain(a, x):
        if a in "JND":
            return "(base " + lock(a, x) + ")"
        return x + "f" + (".base" if a == "E" else "")

    def nn(a, x):
        return x + "f" + (".one" if a == "D" else "")

    def bonus(a, x):
        return x + "p" if a == "I" else nn(a, x) + ".bonus"

    def rev(s):
        return "(Nat.add_comm m n ▸ " + s + ")"

    def gen():
        s = combine(State(a, z=1, w=2), State(b, z=4, w=8), op).t
        c = int(op == "P" and a in "JND" and b in "IND")
        out = "exact ⟨n+m" + ("+1" if c else "") + ", ." + names[s] + " "
        out += pay(s in "BIE", s in "BJ", c) + " "
        if s in "EN":
            out += pay(s == "N", True, c + int(s == "N")) + " "
        if s in "BI":
            out += (
                "(t.basic " + plain(a, "x") + " " + plain(b, "y") + ")"
                if not c
                else "(t.rightBonus " + lock(a, "x") + " " + bonus(b, "y") + ")"
            )
        if s == "I":
            if c:
                return out + " (t.double xf yf)"
            if op == "F":
                if a in "IND":
                    return (
                        out
                        + " (t.freeBonus "
                        + bonus(a, "x")
                        + " "
                        + plain(b, "y")
                        + ")"
                    )
                return (
                    out
                    + " "
                    + rev("t.flip.freeBonus " + bonus(b, "y") + " " + plain(a, "x"))
                )
            if a == "I":
                return out + " (t.leftBonus xp " + lock(b, "y") + ")"
            if b == "I":
                return out + " " + rev("t.flip.leftBonus yp " + lock(a, "x"))
            if a == "E":
                return out + " (t.matchE xf " + nn(b, "y") + ")"
            return out + " " + rev("t.flip.matchE yf " + nn(a, "x"))
        if s == "J":
            if op == "P":
                return out + "(t.save " + lock(a, "x") + " " + plain(b, "y") + " id)"
            return out + "(t.locks xf yf)"
        if s == "E":
            if c:
                return out + "(t.makeE xf yf)"
            if a + b == "EE":
                return out + "(t.parallelE xf yf)"
            if a == "E":
                return out + "(t.keepE xf yf)"
            return out + rev("t.flip.keepE yf xf")
        if s == "N":
            if op == "P" and b == "E":
                return out + "(t.hangE " + nn(a, "x") + " yf)"
            if a == "J":
                return out + rev("t.flip.keepN " + nn(b, "y") + " xf")
            return out + "(t.keepN " + nn(a, "x") + " " + lock(b, "y") + ")"
        if s == "D":
            if op == "T":
                return out + "(t.seriesT xf yf)"
            if b == "J":
                return out + "(t.keepT xf yf (by simp))"
            if a == "J":
                return out + rev("t.flip.keepT yf xf (by simp)")
            return out + "(t.parallelN " + nn(a, "x") + " " + nn(b, "y") + ")"
        return out

    for op, kind in zip("FTP", ["False True", "True True", "True False"]):
        print(f"""set_option maxHeartbeats 1600000 in
lemma Link.step{op} (t : Link H L R M {kind}) (f : Win H X L n) (g : Win H X R m) :
    ∃ o, Win H X M o := by
  cases f with""")
        for a in names:
            print("  | " + pattern(a, "x") + " =>\n    cases g with")
            for b in names:
                print("    | " + pattern(b, "y") + " => " + gen() + "⟩")
        print()


def cb(r, n):
    """Reverse weakly simplicial order. Every new vertex sees a chain."""
    a = [3, 3]
    sides = [1, 2]
    for i in range(2, n):
        j = r.randrange(2)
        order = list(bits(sides[j]))
        r.shuffle(order)
        chain = []
        for v in order:
            if all(
                (row(a, v) ^ v) & (row(a, u) ^ u) in (row(a, v) ^ v, row(a, u) ^ u)
                for u in chain
            ) and (not chain or r.random() < 0.78):
                chain.append(v)
        add(a, sum(chain))
        sides[1 - j] |= 1 << i
    return a


def match(a, x, k):
    if not x:
        return () if k == 0 else None
    if not k or x.bit_count() > 2 * k:
        return
    u = min(bits(x), key=lambda v: (x & row(a, v)).bit_count())
    for v in [*bits((x ^ u) & row(a, u)), 0]:
        f = match(a, x ^ u ^ v, k - 1)
        if f is not None:
            return f + (u | v,)


def testcb(count=1500):
    r = Random(172)
    seen = Counter()
    gaps = Counter()
    while sum(seen.values()) < count:
        a = cb(r, r.randrange(10, 24))
        x = (1 << len(a)) - 1
        g = solver(a)
        k = g(x)
        if not 4 + sum(seen.values()) % 3 <= k <= 7:
            continue
        seen[k] += 1
        for y in (x, r.getrandbits(len(a))):
            t = critical(y, g)
            f = match(a, t, g(y))
            if f is None:
                f = fair_partition(a, t, g(y))
                assert f and fair(a, y, f, g), (a, y, t, g(y))
                gaps[g(y)] += 1
            else:
                assert all(not s & ~row(a, u) for s in f for u in bits(s))
    print("CB", seen, "nonclique fallback", gaps, flush=True)


def fair_partition(a, t, k):
    from itertools import combinations

    # For each group use the two covering modes. Check all subfamilies.
    @lru_cache(None)
    def trans(req):
        if not req:
            return 0
        u = min(req, key=int.bit_count)
        return 1 + min(trans(frozenset(w for w in req if not w & v)) for v in bits(u))

    def rec(t, f, reqs, connected):
        if len(f) == k:
            return f if not t else None
        v = min(bits(t), key=lambda u: (t & row(a, u)).bit_count())
        for i in range(t.bit_count() - (k - len(f)) + 1):
            if len(f) == k - 1 and i != t.bit_count() - 1:
                continue
            for group in combinations(bits(t ^ v), i):
                s = sum(group) + v
                if connected:
                    y = v
                    while True:
                        w = y
                        for u in bits(y):
                            w |= row(a, u) & s
                        if w == y:
                            break
                        y = w
                    if y != s:
                        continue
                more = []
                for mode in (frozenset([s]), frozenset(row(a, u) for u in bits(s))):
                    for q, j in reqs:
                        if trans(q | mode) <= j:
                            break
                        more.append((q | mode, j + 1))
                    else:
                        continue
                    break
                else:
                    z = rec(t ^ s, f + (s,), reqs + more, connected)
                    if z:
                        return z

    return rec(t, (), [(frozenset(), 0)], True) or rec(t, (), [(frozenset(), 0)], False)


def subsets(x):
    s = x
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & x


def cover(a, d):
    y = 0
    for v in bits(d):
        y |= row(a, v)
    return y


def sat(d, c, s):
    return bool(d & s or not s & ~c)


def validate(a, x, A, P, state):
    t = state.t
    n = len(state.f)
    upper = set()
    for d in subsets(A):
        cost = d.bit_count()
        if cost > n + 1:
            continue
        i = bool(d & P)
        c0 = cover(a, d) & A
        if not x & A & ~P & ~c0:
            j = not x & A & ~c0
            upper.add((cost, i, j))
        for e, c in enumerate((c0, c0 | P)):
            slack = cost - sum(sat(d, c, s) for s in state.f)
            assert slack >= 0
            if t == "I":
                assert len(state.plus) == n + 1
                assert sum(sat(d, c, s) for s in state.plus) <= cost + e
            if not slack and t in "JND":
                assert not i
            if not slack and t in "ND":
                for s in [state.z, state.w] if t == "D" else [state.z]:
                    assert not s & d and (e or not sat(d, c, s))
            if t == "D" and not e and slack == 1 and (i or (state.z | state.w) & d):
                assert not (sat(d, c, state.z) and sat(d, c, state.w))
            if t == "E" and not slack and not e:
                assert not state.z & d and (not i or not sat(d, c, state.z))

    def can(m, i, j):
        return any(cost <= m and u >= i and v >= j for cost, u, v in upper)

    assert can(n, t in "BIE", t in "BJ")
    if t == "E":
        assert can(n, False, True)
    if t == "N":
        assert can(n + 1, True, True)


def validate_tree(a, x, steps, seen):
    u = (1 << len(a)) - 1
    s = [State("N", z=v) if v & x else State("J") for v in bits(u)]
    areas = list(bits(u))
    ports = areas[:]
    for j, i, op in steps[::-1]:
        seen[op + s[j].t + s[i].t] += 1
        s[j] = combine(s[j], s[i], op)
        areas[j] |= areas[i]
        if op != "P":
            ports[j] |= ports[i]
        validate(a, x, areas[j], ports[j], s[j])


def gamma_i(a, g):
    return max(
        g(d)
        for d in subsets((1 << len(a)) - 1)
        if all(d & row(a, v) == v for v in bits(d))
    )


def product(a, b):
    return [
        (s << (i * len(b)))
        | sum(1 << (j * len(b) + v) for j in range(len(a)) if t >> j & 1)
        for i, t in enumerate(a)
        for v, s in enumerate(b)
    ]


def products(count=3000):
    r = Random(1717)
    seen, ops, gi, ratios = Counter(), Counter(), Counter(), Counter()
    pairs = set()
    checked = 0
    while len(pairs) < count:
        a, steps = make(r, r.randint(4, 8), r.choice([0, 0, 0, 1, 2, 3]))
        b = [1]
        for i in range(1, r.randint(2, min(5, 28 // len(a)))):
            add(b, r.getrandbits(i))
        pair = tuple(a), tuple(b)
        if pair in pairs:
            continue
        pairs.add(pair)
        x = (1 << len(a)) - 1
        g = solver(a)
        for y in subsets(x):
            f = certificate(steps, y)
            assert fair(a, y, f, g)
            checked += 1
        for y in (x, r.getrandbits(len(a))):
            validate_tree(a, y, steps, seen)
        old = [v & (x >> 1) for v in a[:-1]]
        go = solver(old)
        op = steps[-1][2]
        delta = g(x) - go(x >> 1)
        ops[op, delta] += 1
        assert delta in (0, 1) and (op != "T" or not delta)
        gi[op, gamma_i(a, g) - gamma_i(old, go)] += 1
        p = product(a, b)
        z = solver(p)((1 << len(p)) - 1)
        lb = g(x) * solver(b)((1 << len(b)) - 1)
        assert z >= lb
        ratios[z - lb] += 1
    print(
        "products",
        len(pairs),
        "all targets",
        checked,
        "transition cases",
        len(seen),
        "visits",
        sum(seen.values()),
        "gamma change",
        ops,
        "gamma_i change",
        gi,
        "slack",
        ratios,
        flush=True,
    )


def fixtures():
    # Smallest simple examples for the six states. The 108 joins form
    # components of a single disjoint union. Add an exterior port neighbor.
    d = ("F", "N", "N")
    shapes = {
        "N": "N",
        "J": "J",
        "D": d,
        "B": ("P", "N", "N"),
        "E": ("P", d, "N"),
        "I": ("P", d, d),
    }
    for op in "FTP":
        for left in shapes.values():
            for right in shapes.values():
                a = []

                def build(tree, a=a):
                    if isinstance(tree, str):
                        v = 1 << len(a)
                        add(a, 0)
                        return (
                            (v, v, State("N", z=v))
                            if tree == "N"
                            else (0, v, State("J"))
                        )
                    kind, l, r = tree
                    x, p, s = build(l)
                    y, q, t = build(r)
                    if kind != "F":
                        for u in bits(p):
                            a[u.bit_length() - 1] |= q
                        for u in bits(q):
                            a[u.bit_length() - 1] |= p
                    return x | y, p if kind == "P" else p | q, combine(s, t, kind)

                x, p, s = build((op, left, right))
                validate(a, x, (1 << len(a)) - 1, p, s)
                add(a, p)
                k = (1 << len(a)) - 1
                g = solver(a)
                f = certificate_from_graph(a)
                assert fair(a, k, f, g)
                yield a, k, f, g(k), x, p, s


def certificate_from_graph(a):
    # Recover a pruning sequence by searching for a leaf or twin pair.
    x = (1 << len(a)) - 1
    order = []
    while x > 1 and x & (x - 1):
        for v in bits(x):
            near = row(a, v) & x ^ v
            if near.bit_count() == 1:
                order.append((near, v, "P"))
                break
            u = next(
                (u for u in bits(x ^ v) if not (row(a, v) ^ row(a, u)) & (x ^ v ^ u)),
                None,
            )
            if u:
                order.append((u, v, "T" if u & near else "F"))
                break
        else:
            raise ValueError(a)
        x ^= v
    s = {v: State("N", z=v) for v in bits((1 << len(a)) - 1)}
    for i, (u, v, op) in enumerate(order):
        s[u] = combine(s[u], s[v], op, i == len(order) - 1)
    return s[x]


def stress(count=3000):
    # Each random first factor is paired with the union of all 108
    # components. Work componentwise, since products distribute over union.
    examples = list(fixtures())
    assert len(examples) == 108
    r = Random(17017)
    seen = set()
    while len(seen) < count:
        b = [1]
        for i in range(1, r.randint(7, 11)):
            add(b, r.getrandbits(i))
        if tuple(b) in seen:
            continue
        seen.add(tuple(b))
        m = (1 << len(b)) - 1
        lb = solver(b)(m)
        for a, k, f, g, x, p, s in examples:
            # Pick a random set in the product and add every uncovered cell.
            layers = [r.getrandbits(len(a)) & r.getrandbits(len(a)) for _ in b]
            fixed = []
            for j, neigh in enumerate(b):
                c = cover(a, layers[j])
                for v in bits(neigh):
                    c |= row(layers, v)
                fixed.append(layers[j] | (k ^ c))
            labels = [0] * len(f)
            for j, d in enumerate(fixed):
                c = cover(a, d)
                paid = 0
                for h, y in enumerate(f):
                    if sat(d, c, y):
                        labels[h] |= 1 << j
                        paid += 1
                assert paid <= d.bit_count()
                # Project onto the original interface, before the last vertex.
                ext = 1 << (len(a) - 1)
                cost = (d & ~ext).bit_count()
                assert sum(sat(d, c, y) for y in s.f) <= cost
                if s.t in "IND":
                    assert sum(sat(d, c, y) for y in s.bonus()) <= cost + bool(d & ext)
            assert all(cover(b, u) == m and u.bit_count() >= lb for u in labels)
            assert sum(v.bit_count() for v in fixed) >= g * lb
    print(
        "stress",
        len(seen),
        "products x",
        len(examples),
        "rules, union order",
        sum(len(z[0]) for z in examples),
        flush=True,
    )


def cb_audit():
    # Inspect deletion-minimal full targets, including all outside centers.
    r = Random(21322)
    size = 0
    for _ in range(40000):
        a = cb(r, r.randrange(10, 24))
        x = (1 << len(a)) - 1
        g = solver(a)
        t = critical(x, g)
        y = t
        while y:
            for v in bits(y):
                if (row(a, v) & y).bit_count() <= 2 or any(
                    (row(a, v) ^ row(a, u)) & (y ^ u ^ v) == 0 for u in bits(y ^ v)
                ):
                    break
            else:
                raise AssertionError((a, t, y))
            y ^= v
        for v in bits(t):
            if (row(a, v) & t) != v:
                continue
            w = cover(a, row(a, v)) & t
            if any(not w & ~row(a, u) for u in bits(row(a, v))):
                assert w == v
                size += 1
    print("CB audit 40000 prunable minimal targets, isolated reductions", size)


if __name__ == "__main__":
    import sys

    tasks = {
        "dh": testdh,
        "cb": testcb,
        "products": products,
        "stress": stress,
        "audit": cb_audit,
        "pilot": pilot,
        "lean": lean_cases,
    }
    for key in sys.argv[1:] or ["dh", "cb", "products", "stress"]:
        tasks[key]()
