"""Round 12. Run with assertions, NetworkX and OR-Tools."""

import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

import networkx as nx
from ortools.sat.python import cp_model as cp
from verify_round5 import low, num, up
from verify_round6 import O, Poly, Z, bisect, envelope, nums, r2, r3, taylor
from verify_round10 import PRICES as old
from verify_round10 import certify
from verify_round11_bhk2 import PRICES as previous
from verify_round11_bhk2 import price as previous_price

if not __debug__:
    raise RuntimeError("enable assertions")

counts = Counter()
records = {}


def solve(model, variables):
    s = cp.CpSolver()
    s.parameters.num_search_workers = 1
    assert s.solve(model) == cp.OPTIMAL
    return [s.value(v) for v in variables]


def nbh(graph):
    return tuple(frozenset([i, *graph[i]]) for i in range(len(graph)))


@lru_cache(None)
def factor(N):
    V = set(range(len(N)))

    def costs():
        for r in range(len(N) + 1):
            best = min(
                len(V - set().union(*(N[i] for i in C))) for C in combinations(V, r)
            )
            yield r, best
            if not best:
                break

    vals = list(costs())
    m = vals[-1][0]
    p = cp.CpModel()
    w = [p.new_bool_var("") for _ in V]
    for U in N:
        p.add(sum(w[i] for i in U) <= 1)
    p.maximize(sum(w))
    x = Q(sum(solve(p, w)), m)
    return m, x, min(13 * a + 5 * b for a, b in vals)


def cover(N, k):
    p = cp.CpModel()
    w = [p.new_int_var(0, k, "") for _ in N]
    for U in N:
        p.add(sum(w[i] for i in U) >= k)
    p.minimize(sum(w))
    z = solve(p, w)
    assert all(sum(z[i] for i in U) >= k for U in N)
    return z


def defect(N, F):
    # Two subsets of singles, every single used at least once.
    p = cp.CpModel()
    S = {i for i, v in enumerate(F) if v == 1}
    D = {i for i, v in enumerate(F) if v == 2}
    X = [{i: p.new_bool_var("") for i in S} for _ in range(2)]
    for i in S:
        p.add(X[0][i] + X[1][i] >= 1)
    for U in N:
        if U & D:
            continue
        assert len(U & S) >= 2
        for x in X:
            p.add(sum(x[i] for i in U & S) >= 1)
    if S:
        p.add(X[0][min(S)] == 1)
    keys = [(j, i) for j in range(2) for i in S]
    w = [X[j][i] for j, i in keys]
    p.minimize(sum(w))
    z = solve(p, w)
    A, B = [D | {i for (j, i), v in zip(keys, z) if j == k and v} for k in range(2)]
    assert all(U & A and U & B for U in N)
    assert len(A) + len(B) == sum(F) + len(A & B & S)
    return len(A & B & S)


def design(s, r):
    g = nx.complete_graph(s)
    for j, A in enumerate(combinations(range(s), r), s):
        g.add_edges_from((i, j) for i in A)
    return g


def domination(N):
    masks = [sum(1 << i for i in U) for U in N]
    pop = lambda i: bin(i).count("1")  # noqa: FURB161 (Python 3.9)

    def ok(t, k):
        if not t:
            return True
        if not k:
            return False
        j = (t & -t).bit_length() - 1
        if k == 1:
            return any(t & ~masks[i] == 0 for i in N[j])
        if pop(t) > k * degree:
            return False
        return any(ok(t & ~masks[i], k - 1) for i in N[j])

    degree = max(map(len, N))
    return next(i for i in range(1, len(N) + 1) if ok((1 << len(N)) - 1, i))


def case(a, b, G, H):
    m, x, u = factor(G)
    n, y, v = factor(H)
    N = tuple(
        frozenset([i * len(H) + k for k in B] + [k * len(H) + j for k in A])
        for i, A in enumerate(G)
        for j, B in enumerate(H)
    )
    if a.startswith("D") and b.endswith("K1"):
        F = [int(i < m + 1) for i in range(len(G)) for j in range(len(H))]
    elif a.isdigit():
        # Reverse deletion from all singles.
        F = [1] * len(N)
        ids = list(range(len(N)))
        import random

        random.Random(int(a) * 10000 + int(b)).shuffle(ids)
        for i in ids:
            if all(sum(F[j] for j in N[k]) >= 3 for k in N[i]):
                F[i] = 0
    else:
        F = cover(N, 2)
    c = sum(F)
    g = (
        m * n
        if a.startswith("D") and b.endswith("K1")
        else (domination(N) if a.isdigit() else sum(cover(N, 1)))
    )
    d = defect(N, F)
    if a.startswith("D") and b.endswith("K1"):
        assert d == (m - 1) * n
    assert c + d >= 2 * g and c >= m * n and 13 * c >= max(m * v, n * u)
    assert 2 * g - d >= m * n, (a, b, c, g, d)
    groups = ["all"]
    if max(x, y) <= Q(2, 3):
        groups.append("low")
    if (
        max(sum(F[i :: len(H)]) for i in range(len(H))) <= m
        and max(sum(F[i : i + len(H)]) for i in range(0, len(F), len(H))) <= n
    ):
        groups.append("caps")
        if "low" in groups:
            groups.append("low+caps")
    for key in groups:
        counts[key] += 1
        records[key] = max(records.get(key, ()), (Q(d, c), a, b, d, c, g, m, n, x, y))
    if a == b or a.startswith("D") or b.startswith("D"):
        print(a, b, "weight,gamma,bp", c, g, d)
    return F


def examples():
    special = {
        "K1": nx.empty_graph(1),
        "C4": nx.cycle_graph(4),
        "C5": nx.cycle_graph(5),
        "Petersen": nx.petersen_graph(),
        "K222": nx.complete_multipartite_graph(2, 2, 2),
        "D42": design(4, 2),
        "D53": design(5, 3),
        "D62": design(6, 2),
        "D64": design(6, 4),
    }
    for a, b in [
        ("C4", "C4"),
        ("C5", "C5"),
        ("K222", "K222"),
        ("C4", "Petersen"),
        ("D42", "C4"),
    ]:
        case(a, b, nbh(special[a]), nbh(special[b]))
    for a in ["D42", "D53", "D62", "D64"]:
        for k in [1, 2, 4]:
            case(a, str(k) + "K1", nbh(special[a]), nbh(nx.empty_graph(k)))
    atlas = [
        (str(i), nbh(g))
        for i, g in enumerate(nx.graph_atlas_g())
        if 4 <= len(g) <= 7 and nx.is_connected(g)
    ]
    low = [(a, G) for a, G in atlas if factor(G)[1] <= Q(2, 3)]
    print("pool", len(low))
    import random

    pairs = random.Random(12).sample(
        [(a, b) for a, b in combinations_with_replacement(low, 2) if len(a[1]) <= 6],
        2100,
    )
    for j, ((a, G), (b, H)) in enumerate(pairs):
        case(a, b, G, H)
        if j % 500 == 499:
            print(j + 1, counts)
    print(counts, records)


F = Q(".190")
A, L, z = Q("14.17"), Q(".927"), Q(".35")
steps = (7, 11, 13, 16, 21, 31, 61)


def layers():
    lines = list(r3.rungs(F, F, 6))
    del lines[4]
    for j in steps:
        a, k = lines[-1]
        assert 60 % (j - 1) == 0
        lines.append(((j * a - (j - k) * (j - 1) * F) / k, j))
    assert all(
        {k: a for a, k in lines}[j] >= b
        for j, b in [(16, Q("8.91")), (31, Q("12.8")), (61, A)]
    )
    return lines


def scalar(emit=False):
    lines = layers()[:5] + [(Q("8.91"), 16), (Q("12.8"), 31)]
    cuts = [z, Q(".5"), Q(".79"), Q(".805")]
    pts, M = envelope(lines, cuts)

    def coeff(t):
        return next(
            h for b, h in zip(cuts[1:] + [O], nums(".68 .59 .62 .642")) if t <= b
        )

    head = [
        """module
public import Vizing.Stage

/- Generated by scripts/verify_round12_bhk2.py --emit -/
@[expose] public section
namespace Vizing.WeightedTwo
open Real
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1024

noncomputable def unitPay (a : ℝ) : ℝ :=
  if a < 0.5 then 9.6356 else if a < 0.79 then 8.3603 else if a < 0.805 then 8.7854 else 9.09714

noncomputable def pay (a : ℝ) : ℝ := if a < 0.35 then 61*a else unitPay a

noncomputable def fee (a : ℝ) : ℝ := 14.17 - unitPay a
"""
    ]
    cache = {}

    def upper(x):
        if x not in cache:
            key = "u" + str(len(cache))
            cache[x] = key
            head.append(
                f"private lemma {key} : exp (-({num(x)}:ℝ)) ≤ {num(up(x))} := by\n  apply expUp <;> norm_num"
            )
        return cache[x]

    body = []
    assert L * A + 1 <= A
    assert [A * coeff(t) for t in cuts[1:] + [O]] == list(
        nums("9.6356 8.3603 8.7854 9.09714")
    )
    for inner in (False, True):
        label, cond, openmass, right = (
            ("inside", "0.35 ≤ a", "2*m", "14.17*(r+a)")
            if inner
            else ("outside", "0 ≤ a", "m", "14.17*r")
        )
        body.extend(
            [
                "",
                f"lemma {label} {{a r m y : ℝ}} (ha : {cond}) (hr : {'0' if inner else 'a'} ≤ r)",
                "    (mn : 0 ≤ m) (hd : 8.91 ≤ 16*a+m) (_hj : 12.8 ≤ 31*a+m) (hm : BandLayer 190 a m)",
                f"    (hy : r + {openmass} ≤ y) :",
                "    14.17*(1-exp (-(0.927*r))) + r * exp (-(0.927*r)) + pay a * exp (-(0.927*y)) +",
                f"      {'fee a' if inner else '0'} ≤ {right} := by",
                "  unfold BandLayer at hm",
                "  push_cast at hm",
                "  unfold pay",
                "  have hr0 : 0 ≤ r := by linarith",
                "  have rest := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (show -(0.927*r) ≤ 0 by linarith)) hr0",
            ]
        )
        if inner:
            body.extend(
                [
                    "  rw [ite_eq_right (by linarith)]",
                    "  have aux := Real.add_one_le_exp (-(0.927*r))",
                ]
            )
        else:
            body.append("  have aux := omission (by norm_num : (0:ℝ) ≤ 0.927) ha hr")
        pieces = []

        def rate(a, inner=inner):
            return L * (2 * M(a) if inner else a + M(a))

        def check(a, b, inner=inner, pieces=pieces):
            t = (a + b) / 2 if a else Z
            h = coeff(b)
            for x in (a, b):
                q = up(rate(b) if b <= z else rate(x))
                lhs = (
                    A * (1 - h + h * q)
                    if inner
                    else A * (1 - (1 - L * (x - t)) * low(L * t))
                    + x * up(L * a)
                    + (61 * x if b <= z else A * h) * q
                )
                if lhs > A * x:
                    return False
            pieces.append((a, b, t))
            return True

        print(label, bisect([a for a in pts if not inner or a >= z], check), "chords")
        for i, (a, b, t) in enumerate(pieces):
            op = "<" if b in cuts else "≤"
            body.extend(
                [
                    f"  by_cases b{i} : a {op} {num(b)}",
                    f"  · have left : ({num(a)}:ℝ) ≤ a := by linarith",
                ]
            )
            if not inner:
                body.extend(
                    [
                        f"    rw [{'ite_eq_left' if b <= z else 'ite_eq_right'} (by linarith)]",
                        f"    have disc := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (show -(0.927*r) ≤ -({num(L * a)}:ℝ) by linarith)).trans {upper(L * a)}) hr0",
                    ]
                )
            if b > z:
                body.append(
                    "    " + ("unfold fee unitPay" if inner else "unfold unitPay")
                )
                for threshold in cuts[1:]:
                    body.append(
                        "    rw [ite_eq_"
                        + ("left" if b <= threshold else "right")
                        + " (by linarith)]"
                    )
                    if b <= threshold:
                        break
            x, y = rate(b), rate(a)
            if x == y or b <= z:
                body.append(
                    f"    have hh := (Real.exp_le_exp.mpr (show -(0.927*y) ≤ -({num(x)}:ℝ) by linarith)).trans {upper(x)}"
                )
                if b <= z:
                    body.append("    have hx := mul_le_mul_of_nonneg_left hh ha")
            else:
                slope = (x - y) / (b - a)
                val = f"({num(y - slope * a)}+({num(slope)})*a)"
                body.append(
                    f"    have hh := expChord (x := {val}) (y := 0.927*y) (l := {num(x)}) (r := {num(y)})\n      (by linarith) (by linarith) (by norm_num) {upper(x)} {upper(y)} (by linarith)"
                )
            if not inner:
                body.append(
                    f"    have ht := expTan (x := 0.927*a) (r := {num(L * t)}) (z := {num(low(L * t))}) (by norm_num) (by norm_num) (by linarith)"
                )
            body.append("    linarith")
        if inner:
            body.extend(
                [
                    "  unfold fee unitPay",
                    "  rw [ite_eq_right (by linarith),ite_eq_right (by linarith),ite_eq_right (by linarith)]",
                ]
            )
            body.append(
                "  linarith [Real.exp_le_one_iff.mpr (show -(0.927*y) ≤ 0 by linarith)]"
            )
        else:
            body.extend(
                [
                    "  rw [ite_eq_right (by linarith)]",
                    "  unfold unitPay",
                    "  rw [ite_eq_right (by linarith),ite_eq_right (by linarith),ite_eq_right (by linarith)]",
                    "  have hq := Real.exp_le_exp.mpr (show -(0.927*y) ≤ -(0.927*r) by linarith)",
                    "  have ht := expTan (x := 0.927*1) (r := 0.927) (z := 0.39) (by norm_num) (by norm_num) (by norm_num)",
                    "  linarith [omission (by norm_num : (0:ℝ) ≤ 0.927) (by norm_num : (0:ℝ) ≤ 1) (show 1 ≤ r by linarith)]",
                ]
            )
    src = "\n".join(head + body + ["end Vizing.WeightedTwo", ""])
    path = Path(__file__).resolve().parents[1] / "lean/Vizing/TwoWeightedPrice.lean"
    if emit:
        path.write_text(src)
    assert path.read_text() == src


TARGET = Q(".878")
KNOTS = nums("0 .05 .1 .15 .2 .225 .25 .325")
TABLE = [
    nums(row)
    for row in [
        ".5 .46 0 2.251 2.295 2.342 2.392 2.444 2.471 2.499 2.588",
        ".41 .595 0 2.3042 2.3444 2.3867 2.4309 2.4781 2.5023 2.5268 2.6026",
        ".425 .59 0 2.2951 2.3349 2.378 2.4231 2.4717 2.4966 2.5219 2.6001",
        ".4 .62 .055 2.3234 2.3619 2.4013 2.4415 2.4827 2.5054 2.5294 2.6044",
        ".375 .64 .08 2.3568 2.3912 2.4266 2.4627 2.4997 2.5185 2.5402 2.6118",
        ".35 .66 .13 2.3907 2.4209 2.4519 2.4835 2.5157 2.5321 2.5528 2.6207",
        ".30 .69 .14 2.4505 2.4764 2.503 2.53 2.5575 2.5714 2.5855 2.6446",
        ".25 .72 .14 2.5128 2.5349 2.5573 2.58 2.6031 2.6148 2.6266 2.6789",
    ]
]


def price(t, prices):
    q = t / (2 - t)
    for j, v in enumerate(KNOTS[1:]):
        if q <= v:
            return prices[j] + (prices[j + 1] - prices[j]) * (q - KNOTS[j]) / (
                v - KNOTS[j]
            )
    raise AssertionError


def cells():
    used = Counter()

    def rec(a, b, c, d, k=0):
        if a >= d:
            return 0
        if (1 - a) * (1 - c) <= 2 * (1 - TARGET):
            used["residual"] += 1
            return 1

        def test(u, v, D):
            return all(
                2 + (u + 2 * v - Q(3, 2)) * (x + y) + (1 - 3 * v - u) * x * y
                >= D * TARGET
                for x, y in product((a, b), (c, d))
            )

        for l, r, D, h in old:
            v = (1 + l) / 2 - r
            u = D - 1 - l + r - v
            if test(u, v, D):
                used["old"] += 1
                return 1
        for l, r, w, *prices in TABLE + [(l, r, Z, *t) for l, r, *t in previous]:
            new = len(prices) == len(KNOTS)
            if max(b, d) > (Q(26, 53) if new else Q(2, 3)):
                continue
            p, s = sorted((price if new else previous_price)(t, prices) for t in (b, d))
            D = (p + s) / 2
            m = max(2 * (r + w), (s - 1 + w) / 2)
            v = min(
                O / 2,
                O / 2 + l - r + (s - p) / 2,
                (D - O / 2 - m) / 2,
                p - 1 - l + r - m,
                D - 1 - l - m / 2,
            )
            u = min(D - O / 2 - 2 * v, p - 1 - l + r - v, 2 * (D - 1 - l - v))
            if v < 0 or u < m:
                continue
            assert (
                3 * v + u <= D
                and 1 + 4 * v + 2 * u <= 2 * D
                and 1 + l + v + u / 2 <= D
                and 1 + l + s - r + v + u <= 2 * D
            )
            if test(u, v, D):
                used[str(l) if new else "prior"] += 1
                return 1
        assert k < 17, (float(a), float(c))
        t, w = (a + b) / 2, (c + d) / 2
        return sum(
            rec(x, y, i, j, k + 1)
            for x, y in [(a, t), (t, b)]
            for i, j in [(c, w), (w, d)]
        )

    print("squares", rec(Z, O, Z, O), used)


def trim_prices():
    X = Poly({(1, 0, 0): O})
    b = Poly({(0, 1, 0): O})
    for L, r, w, *prices in TABLE:
        assert (
            0 < L <= 1
            and 0 <= w
            and 0 < r <= min(prices) - 1 - L
            and sorted(prices) == prices
        )
        assert 2 * KNOTS[-1] * Q(3, 2) <= 1

        def test(z, q, d, left, L=L, r=r, w=w):
            den = 1 - z * (1 + b)
            a = 1 - q - 2 * z
            y = z + z * b + (2 if left else 1) * a
            base = den * (d - r * b - L * taylor(z * L, 1) - (1 - b) * taylor(z * L))
            base -= (2 * den - z * (1 - b) ** 2) * taylor(y * L)
            n = 0
            for p in (
                [
                    base,
                    base - a * (L * den - (1 - b) * (1 - Q(3, 2) * z * b if w else 1)),
                ]
                if left
                else [base]
            ):
                n += certify([p + w * (1 - b) * den])
                if w:
                    n += certify(
                        [
                            p * den
                            + Q(3, 2) * z * b * (1 - 2 * z) ** 2 * (1 - L * z) * (1 - b)
                        ]
                    )
            return n

        n = 0
        for i, (q, d) in enumerate(zip(KNOTS, prices)):
            n += test((1 - q) * X * Q(1, 2), q, d, True)
            n += test((1 - q + q * X) * Q(1, 2), q, d, False)
            if i:
                t = q + (X - 1) * (q - KNOTS[i - 1])
                n += test(
                    (1 - t) * Q(1, 2), t, d + (X - 1) * (d - prices[i - 1]), False
                )
        print("trim", L, n, flush=True)


def slope_certificate():
    from math import factorial

    t = Poly({(1, 0, 0): O})
    s, l = Q(13, 5), Q(".545")
    u = s - (s - 1) * t
    p = sum((2 * s * l * (1 - t)) ** j * Q(1, factorial(j)) for j in range(8))
    q = sum((-l * t) ** j * Q(1, factorial(j)) for j in range(6))
    gap = ((s - t) * u * p - t * (s * u - t)) * q - s * (1 - t) * u * p
    print("slope Bernstein leaves", certify([gap]))


def padding():
    from math import comb

    G = nbh(nx.complete_multipartite_graph(2, 2, 2))
    rows = [{0}, {3, 5}, {1, 4}, {1, 2}, {3, 5}, {0}]
    N = tuple(
        frozenset([6 * i + k for k in B] + [6 * k + j for k in A])
        for i, A in enumerate(G)
        for j, B in enumerate(G)
    )
    F = [int(j in rows[i]) for i, j in product(range(6), repeat=2)]
    assert sum(cover(N, 2)) == sum(F) == 10 and sum(cover(N, 1)) == 6
    assert all(sum(F[k] for k in U) >= 2 for U in N)
    assert all(sum(F[i::6]) <= 2 for i in range(6))
    assert all(sum(len(rows[(i + 2 * j) % 6]) for j in range(3)) == 5 for i in range(6))
    d = defect(N, F)
    print("padding defect", d)
    for q in range(8, 2008):
        r = 2 * q + 2
        # Worst deficient row with 1, 2 or >=3 missing units.
        assert min(q - 1, r + 1) >= 6 and min(q - 2, r + 1) >= 6
        assert (q - 2) * r >= 12 and r + 1 >= 12
        assert comb(r + 2, 2) >= 6 * q and r + 1 >= 18
        c = 6 * q + 30
        b = 6 * (q - 2) + 3 * d
        assert 2 * (6 * (q - 1) + 18) <= c + b
        assert b > Q(".49") * 2 * (q + 5)
        assert Q(b, c) >= Q(q - 2, q + 5)
    print("2000 implicit capped design products verified")


def four():
    G = nbh(nx.cycle_graph(4))
    N = tuple(
        frozenset([4 * i + k for k in B] + [4 * k + j for k in A])
        for i, A in enumerate(G)
        for j, B in enumerate(G)
    )
    dist = Counter()
    for S in combinations_with_replacement(range(16), 7):
        if all(sum(i in U for i in S) >= 2 for U in N):
            F = [S.count(i) for i in range(16)]
            assert max(F) <= 2
            dist[defect(N, F)] += 1
    print("C4 x C4 all weight-seven defects", dist)
    assert dist and min(dist) > 1


def charge(a):
    return next(
        j
        for u, j in zip(nums(".5 .79 .805") + (a + 1,), nums(".68 .59 .62 .642"))
        if a < u
    )


def forced():
    """Forced marked rows with additional white witnesses in both orientations."""
    from math import exp
    from random import Random

    from verify_round11_bhk2 import fracpack

    rng = Random(120190)
    stats = Counter()
    pool = []
    sigs = set()
    while len(pool) < 70:
        n = rng.randrange(10, 15)
        edges = [(i, j) for i, j in combinations(range(n), 2) if rng.randrange(2)]
        G = r2.Graph(n, edges)
        if G.gamma != 3 or any(not (i & j) for i, j in combinations(G.N, 2)):
            continue
        sig = tuple(sorted(map(len, G.N)))
        if sig in sigs:
            continue
        sigs.add(sig)
        G.p = min(G.V, key=lambda i: len(G.N[i]))
        G.W = G.V - G.N[G.p]
        G.B = G.N[G.p] - {G.p}
        G.b = min(
            13 * len(C) + 5 * len(G.V - G.union(C))
            for k in range(4)
            for C in combinations(G.V, k)
        )
        G.f = fracpack(G.N, G.V)
        assert G.b >= 39 - 8 * G.f
        pool.append(G)

    def orient(G, H, T, i, v):
        # Both gammas are three, both ordinary packing numbers are one.
        m = n = 3
        J = 5
        total = lambda I, U: sum(T[g][h] for g, h in product(I, U))
        M = sum(map(sum, T))
        assert 13 * M >= m * H.b and 500 * M >= 439 * m * n
        supp = [frozenset(h for h in H.V if row[h]) for row in T]
        t = list(map(sum, T))
        S = frozenset(g for g in G.V if rng.randrange(5) == 0)
        X = G.V - G.union(S)
        heavy = [g for g in G.V if 20 * len(supp[g]) >= 7 * n]
        fees = {g: 1 - charge(Q(len(supp[g]), n)) for g in heavy}
        P = {max(heavy, key=fees.get)} if heavy else set()
        D = X.intersection(heavy)
        assert len(G.cover(D)) <= sum(1 - fees[g] for g in D) + sum(fees[g] for g in P)
        rem = [t[g] - len(supp[g]) * (g in P) for g in G.V]
        sc = Q(13, 5)
        R = Q(H.b, 13)
        d = []
        for g in G.V:
            U = H.V - H.union(supp[g])
            f = H.f
            assert 8 * len(H.cover(U)) <= 2 * len(U) + 7 * f
            assert 40 * len(H.cover(U)) <= 8 * len(U) + 43 * f
            assert sum(rem[k] for k in G.N[g] - {g}) >= (1 + (g in P)) * len(U)
            x = Q(t[g], 1) / R
            y = sum(t[k] for k in G.N[g]) / R
            assert y >= x + 2 * sc * (1 - x)
            eta = x / (sc - (sc - 1) * x) if x < 1 else O
            d.append(eta)
            assert (
                sc + (x - sc) * exp(-0.545 * x) + x * (sc - eta) * exp(-0.545 * y)
                <= sc * x + 1e-9
            )
            stats["slope rows"] += 1
        assert sc * R * (m - len(S)) <= sum(t[g] for g in G.V - S) + sum(
            (sc - d[g]) * t[g] for g in X
        )
        C = {g for g in G.V if T[g][H.p]}
        misses = G.V - G.union(C)
        assert i in misses & G.W and v in H.W
        e = Q(total(G.W, H.B), 2) + len(C) + int(bool(G.N[G.p] & misses)) - m
        assert e >= 0 and total(G.W, H.B) <= 2 + 4 * e
        marks = sorted(H.B, key=lambda j: -T[i][j])
        marks = set(marks[:1] if T[i][marks[0]] == 2 else marks[:2])
        assert sum(T[i][j] for j in marks) >= 2
        K = [int(H.p in row) for row in supp]
        a = [frozenset(h for h in H.V if T[g][h] > (h == H.p)) for g in G.V]
        s = [t[g] - K[g] for g in G.V]
        reduction = {}
        for g in G.W:
            for h in H.V - H.union(a[g]):
                # Delete one unit on each mark and in every occupied white
                # column of the chosen row. Check actual surviving witnesses.
                assert (
                    sum(
                        T[k][h] - int(k == i and h in marks | H.W and T[k][h] > 0)
                        for k in G.N[g] - {g}
                    )
                    >= 1
                )
                stats["witness checks"] += 1
            B = len(marks) if g == i else 0
            D = len(a[g])
            U = len(a[g] & H.W)
            Y = sum(s[k] for k in G.N[g])
            assert Y >= max(D, 2 * J - 2 - 3 * D - K[g] + B, J - 1 - D + B)
            assert 0 <= B <= D and U + B <= D
            rho = Q(3 * B, 2 * J) if 2 * D <= J else Z
            extra = rho * U
            if extra:
                stats["strict extra trim"] += 1
            assert 0 <= rho <= 1 and (g == i or rho == 0)
            V = t[g] - B - extra
            eta = (D - B - extra) / (J - D - B - extra) if 2 * D <= J else O
            reduction[g] = (V, 2 * D - eta * V if 2 * D <= J else J - V)
            for l, r, w, *prices in TABLE:
                d = price(Q(1, 3), prices)
                if w:
                    pay = max(0, reduction[g][1])
                    witness = V
                else:
                    witness = t[g] - B
                    pay = max(
                        0,
                        2 * D - Q(D - B, J - D - B) * witness
                        if 2 * D <= J
                        else J - witness,
                    )
                if 0 < D and 2 * D <= J:
                    u, b, rate = float(Q(D, J)), float(Q(B, D)), float(l)
                    gap = 1 - 1 / J - 2 * u
                    den = 1 - u * (1 + b)
                    h = u + u * b + gap + max(0, gap)
                    thick = 1.5 * u * b if w else 0
                    price8 = (
                        (1 - exp(-rate * u)) / u
                        + (1 - b) * exp(-rate * u)
                        + (2 - u * (1 - b) ** 2 / den) * exp(-rate * h)
                        + max(0, gap) * max(0, rate - (1 - b) * (1 - thick) / den)
                        - (1 - b)
                        * min(
                            float(w), thick * (1 - 2 * u) ** 2 * (1 - rate * u) / den**2
                        )
                    )
                    assert price8 <= float(d) - float(r) * b + 1e-8
                    stats["small row tests"] += 1
                cost = (
                    J * (1 - exp(-l * s[g] / J))
                    + witness * exp(-l * s[g] / J)
                    + pay * exp(-l * Y / J)
                )
                assert (
                    cost
                    <= K[g]
                    + d * D
                    - r * B
                    + w * (D - B - U)
                    + (1 + l) * (s[g] - D)
                    + 1e-8
                )
                stats["trim prices"] += 1
        S = S | {G.p}
        X = G.V - G.union(S)
        assert J * (m - len(S)) <= sum(
            reduction[g][0] if g in G.W else t[g] for g in G.V - S
        ) + sum(max(0, reduction[g][1]) for g in X)
        wp = total(G.W, {H.p})
        loss = wp - sum(K[g] for g in G.W)
        assert sum(len(a[g] - H.W) for g in G.W) - len(marks) <= 4 * e + loss
        assert (
            len(marks) + sum(s[g] - len(a[g]) for g in G.W) >= total(G.W, H.B) - 4 * e
        )
        for l, r, w, *prices in TABLE:
            d = price(Q(1, 3), prices)
            bound = (
                total(G.B, {H.p})
                + wp
                + (1 + l) * total(G.B, H.B | H.W)
                + d * total(G.W, H.B | H.W)
            )
            assert (
                J * (m - 1)
                <= bound - r * total(G.W, H.B) + (d - 1 + w) * loss + 4 * (r + w) * e
            )
        stats["orientations"] += 1

    for G, H in rng.sample(list(combinations(pool, 2)), 2000):
        i = rng.choice(sorted(G.W))
        v = rng.choice(sorted(H.W))
        T = r2.function(G, H, 2, rng.randrange(4))
        banned = {(k, H.p) for k in G.N[i]} | {(G.p, j) for j in H.N[v]}
        for k, j in banned:
            T[k][j] = 0
        # Sparse cross. Both marked positions are doubles.
        T[i] = [0] * len(H.V)
        for row in T:
            row[v] = 0
        T[i][v] = 1
        T[i][rng.choice(sorted(H.B))] = 2
        T[rng.choice(sorted(G.B))][v] = 2
        for k, j in product(G.V, H.V):
            arm = {(g, j) for g in G.N[k]} | {(k, h) for h in H.N[j]}
            while sum(T[g][h] for g, h in arm) < 2:
                choices = sorted(arm - banned)
                g, h = rng.choice(
                    [(g, h) for g, h in choices if g != i and h != v] or choices
                )
                T[g][h] += 1
        orient(G, H, T, i, v)
        orient(H, G, list(zip(*T)), v, i)
    print("2000 marked products", stats)


def threshold():
    from math import comb, exp
    from random import Random

    rng = Random(12190)
    n = 11
    size = 20 + comb(20, 10)
    assert Q(2, n) <= F and Q(2, n) > Q(".175")
    for leaves in range(2, 2002):
        a = rng.randrange(13)
        miss = comb(20 - a, 10) + 20 * (a == 0)
        assert size >= miss and all(i * n <= j * a + miss for i, j in layers())
        hub = a < z * n or charge(Q(size, n)) <= charge(Q(a, n))
        R = (1 if hub else 2) * size
        local = [
            (a, a, a, a + R, 0),
            (2 * size, size, R, R + (leaves - int(not hub)) * a, int(hub)),
        ]
        if not hub:
            local.append((a, a, 0, R, 1))
        for t, k, r, y, p in local:
            h = charge(Q(k, n))
            pay = 61 * k if k < z * n else A * h * n
            assert (
                A * n * (1 - exp(-L * r / n))
                + r * exp(-L * r / n)
                + pay * exp(-L * y / n)
                + A * n * (1 - h) * p
                <= A * t + 1e-7
            )
        # Any singleton is a packing. Take the maximum fee on the heavy set.
        eligible = [size] + ([a] if a >= z * n else [])
        fee = max(1 - charge(Q(k, n)) for k in eligible)
        assert all(charge(Q(k, n)) + fee >= 1 for k in eligible)
        assert 2 * size + a * leaves >= n
    print("2000 threshold products verified")


def obstruction():
    x, c, f = nums(".35 .88 .5")
    pb = bw = x * x
    pw = x - 2 * pb
    ww = c - 2 * x
    assert 2 * (bw + ww) >= (1 - x) ** 2 and c - bw - ww == 2 * x - x * x
    assert 4 * (pb + pw) + bw == 4 * x - 3 * x * x and 2 * (pb + pw) <= c * (
        2 * x - x * x
    )
    assert 2 * f * f <= c * (2 * f - f * f)
    # One hypothetical projection of size 1-x with x misses.
    b = [Z, O, Q(2), Q(7, 2)]
    for j in range(5, 9):
        b.append(1 + b[-1] * j / (j - 1))
    assert max(j - a / 2 for j, a in enumerate(b, 1)) == Q(37, 16)
    assert all(j * x <= x + (x if j == 2 else a * f) for j, a in enumerate(b, 1))
    assert 13 * (1 - x) + 5 * x <= 13 * c
    for l, r, d, h in old:
        assert (2 - x) * (1 - x) <= (1 + l) * (pb + bw) + d * (
            pw + bw + ww
        ) - r * bw - h * pw
    floors = []
    for l, r, w, *prices in TABLE + [(l, r, Z, *t) for l, r, *t in previous]:
        d = (price if len(prices) == len(KNOTS) else previous_price)(x, prices)
        diff = pb + pw + (1 + l) * bw + d * (bw + ww) - r * bw - (2 - x) * (1 - x)
        assert diff >= 0
        floors.append(c - diff / d)
    print("symmetric floor", max(floors))


if __name__ == "__main__":
    scalar("--emit" in sys.argv)
    if "--emit" not in sys.argv:
        from verify_round10 import white_certificate
        from verify_round11_bhk2 import selective

        slope_certificate()
        cells()
        obstruction()
        threshold()
        padding()
        four()
        examples()
        forced()
        white_certificate()
        selective()
        trim_prices()
        print("zero violations")
