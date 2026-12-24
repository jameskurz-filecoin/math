# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "networkx>=3.4", "scipy>=1.13", "ortools>=9.12", "pynauty", "sympy"]
# ///
"""Recheck the stored Lean primal, Farkas obstruction and concrete stars."""

import argparse
import ast
import math
import random
import re
import sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def audit():
    """Walk source files outside build and dependency directories, fail on I/O errors."""
    import os

    def fail(error):
        raise error

    count = 0
    token = re.compile(
        r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"|\b(?:sorry|axiom|admit|native_decide)\b'
    )
    for folder, dirs, files in os.walk(LEAN, onerror=fail):
        if ".lake" in dirs:
            dirs.remove(".lake")
        for name in files:
            if not name.endswith(".lean"):
                continue
            path = Path(folder) / name
            count += 1
            text = path.read_text()
            pos = depth = 0
            while m := (
                re.search(r"/-|-/", text[pos:]) if depth else token.search(text, pos)
            ):
                start = m.start() + (pos if depth else 0)
                pos = start + len(m[0])
                if m[0] == "/-":
                    depth += 1
                elif m[0] == "-/":
                    depth -= 1
                elif not m[0].startswith(("--", '"')):
                    line = text.count("\n", 0, start) + 1
                    raise SystemExit(f"{path}:{line}: forbidden token {m[0]}")
            if depth:
                raise SystemExit(f"{path}: unmatched block comment")
    if not count:
        raise SystemExit("No Lean sources found")
    print(f"Source audit passed for {count} Lean files")


def receipts(file):
    """Echo Lean's output and require every requested axiom report."""
    source = (LEAN / file).read_text()
    names = re.findall(r"^#print axioms (\S+)", source, re.MULTILINE)
    if file == "TSP/HalfIntRecord.lean":
        assert set(names) == set(re.findall(r"^theorem (\w+)", source, re.MULTILINE))
        names = ["TSP.HalfIntRecord." + name for name in names]
    log = sys.stdin.read()
    print(log, end="")
    assert names, "No axiom reports requested"
    for name in names:
        match = re.search(
            r"'(?:_private\.Audit\.\d+\.)?"
            + re.escape(name)
            + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            log,
        )
        assert match, f"missing axiom report for {name}"
        if match[1]:
            actual = {a.strip() for a in match[1].split(",")}
            assert actual <= {"propext", "Classical.choice", "Quot.sound"}, (
                name,
                actual,
            )
    print(f"{len(names)} axiom reports checked in {file}")


def boundary():
    # Exact scalar tests. These deliberately force the rare branch and
    # make no claim that the inputs arise from graphical projections.
    t = F(11, 20)
    rich = (F(25, 27) - max(F(1, 5) ** 5, t * ((2 + t) / 3) ** 3)) / 4
    bal = (4 * rich - t * ((1 + t) / 2) ** 2 - F(1, 16)) / 8
    assert rich >= F(7, 64) and bal >= F(1, 64)
    for k in range(2001):
        i = F(k, 64000)
        j = F(1, 32) - i
        for x in (i, j):
            assert (1 - 16 * x / 5) ** 3 <= 1 - 8 * x
        assert 96 * (i + j) / 5 / 2 <= t * t
        v = F(k, 2000)
        q = F(321, 2000) * v
        delta = F(25, 27) - 4 * q - (1 - (F(19, 125) + 95 * q / 8) / 6) ** 3
        coeff = [14908653568, 232992701497344, 204901388736384, 282269429983]
        assert delta * 884736000000000 == sum(
            a * v**i * (1 - v) ** (3 - i) for i, a in enumerate(coeff)
        )
        assert delta >= 0
        x = F(k, 6000)
        u = 3 * x
        P = (1 - x) * (1 + x) ** 2 / 4
        E = (1 - 2 * x) * x * x / 2
        assert (
            72 * (P / (2 * (1 - x)) - 3 * E - F(1, 8))
            == 6 * u * (1 - u) ** 2 + u * u * (1 - u) + 3 * u**3
        )
        assert 36 * (P - 4 * E - F(2, 9)) == (1 - u) ** 3 + 6 * u * (1 - u) ** 2
    print("2001 exact boundary splits and Bernstein samples passed", rich, bal)


def replay():
    import codex_round8_tsp as r8

    source = (LEAN / "TSP/HalfIntRecord.lean").read_text()
    shared = ast.literal_eval(
        source.split("def sharedNum : List ℕ := ")[1].splitlines()[0]
    )
    raw = source.split("def witness : List (ℕ × List ℕ) := ")[1].split("def localNum")[
        0
    ]
    witness = ast.literal_eval(raw)
    p = [F(a, 4096) for a in shared]
    assert p == [1, F(7, 32), F(11, 64), F(145, 4096), F(3, 16), F(3, 32)]
    assert len(witness) == 120
    for scale, nums in witness:
        assert scale > 0 and min(nums) >= 0
        p.extend(F(a, 4096 * scale) for a in nums)
    assert len(p) == 3396

    def check(rows, tags, _, weights):
        assert len(rows) == 10984
        assert sum(name == "reserve" for _, name in tags) == 820
        for row, tag in zip(rows, tags, strict=True):
            assert sum(v * p[j] for j, v in row.items()) <= 0, tag
        used = [2, 7, 6809, 6815, 6851, 6857]
        assert [tags[i][1] for i in used] == ["", "", "s", "s", "budget", "end near"]
        assert tags[6857][0] == ([(0, 3), (1, 2)], (0, 1, 1, 1), [(1, 2)], 0)
        combo = [F(0)] * len(p)
        for i, w in zip(used, [28, 9, 28, 28, 28, 32], strict=True):
            for j, v in rows[i].items():
                combo[j] += w * v
        assert combo[:2] == [-F(105, 8), 60] and min(combo[2:]) >= 0
        assert combo[2:6] == [0] * 4
        print(
            "Stored Lean primal and six-row dual passed. Positive residuals",
            [(i, x) for i, x in enumerate(combo) if i > 1 and x],
        )

    r8.ledger(
        "experiment", lam=F(5, 8), exchange9=True, excess=F(1, 32), certificate=check
    )
    assert F(3, 2) - p[1] / 24 == F(1145, 768)
    # A small perturbation of an actual Round 8 multiplier changes the
    # old reconstruction. Perturb the solver output, not any LP row.
    q = F(10499984, 46639103)
    rounded = float(q)
    for _ in range(6):
        rounded = math.nextafter(rounded, math.inf)
    assert F(rounded).limit_denominator(10**8) != q
    from unittest.mock import patch

    solve = r8.linprog

    def noisy(*args, **kwargs):
        result = solve(*args, **kwargs)
        y = result.ineqlin.marginals
        for _ in range(64):
            y[:] = np.nextafter(y, -np.inf, where=y < 0, out=y)
        return result

    with patch.object(r8, "linprog", noisy):
        r8.ledger("proved")

    # Case 70 even with unlimited other rows relaxed. Let w be the total
    # reservation of the two opposite dangling labels in the near test.
    floor = F(3, 16)

    def cap(w):
        return (F(5, 8) - floor - F(7, 8) * (F(1, 8) - w)) * F(8, 15)

    w0 = F(373, 3456)
    assert cap(F(3, 32)) == F(7, 32)
    assert cap(w0) < F(6, 25) == cap(F(39, 280))
    print(
        "Unchanged two-label budget",
        w0,
        "optimistic ceiling",
        cap(w0),
        "necessary for sub-1.490: total reservation > 39/280",
    )


def instances(count):
    """Distinct simple completed degree blocks, each with a case-70 root."""
    import networkx as nx
    import pynauty as na

    rng = random.Random(140768)
    n = 14
    seen = set()
    masks = np.arange(1 << (n - 1), dtype=np.int32)
    bits = (masks[:, None] >> np.arange(n) & 1).astype(np.int8).T.copy()
    proper = (bits.sum(axis=0) >= 2) & (bits.sum(axis=0) <= n - 2)
    while len(seen) < count:
        g = nx.random_regular_graph(4, n, seed=rng)
        for root in range(n):
            terminals = set(g[root])
            if not all(len(terminals.intersection(g[v])) == 1 for v in terminals):
                continue
            if any(terminals.isdisjoint(g[v]) for v in set(g) - terminals - {root}):
                break
        else:
            continue
        key = na.certificate(na.Graph(n, adjacency_dict={v: list(g[v]) for v in g}))
        if key in seen:
            continue
        cuts = sum(bits[i] ^ bits[j] for i, j in g.edges)
        if cuts[proper].min() < 6:
            continue
        seen.add(key)
        labels = sorted(set(g) - {root})
        edges = sorted(
            tuple(sorted((labels.index(i), labels.index(j))))
            for i, j in g.edges
            if root not in (i, j)
        )
        yield edges, {labels.index(i) for i in terminals}


def projection(edges):
    """Newton fit for the positive weighted tree with every marginal 1/2."""
    m = len(edges)
    n = m // 2 + 1
    u, v = np.array(edges).T
    A = (np.eye(n)[u] - np.eye(n)[v]).T[1:]
    theta = np.zeros(m)
    for _ in range(60):
        C = A * np.exp(theta / 2)
        K = C.T @ np.linalg.solve(C @ C.T, C)
        p = K.diagonal()
        if max(abs(p - 0.5)) < 1e-12:
            assert np.max(abs(K @ K - K)) < 1e-11
            return (K + K.T) / 2
        delta = np.linalg.solve(np.diag(p) - K * K + 1 / m, 0.5 - p)
        theta += delta / max(1, max(abs(delta)) / 2)
    raise ArithmeticError("tree fit failed")


def fuzz(count):
    eps = 1e-8
    minima = [1.0] * 3
    stars = pairs = rich = 0
    for edges, terminals in instances(count):
        K = projection(edges)
        N = np.eye(len(edges)) - 2 * K
        S = [{i for i, e in enumerate(edges) if v in e} for v in range(13)]
        phi_cache = {}

        def phi(s, N=N, phi_cache=phi_cache):
            key = tuple(sorted(s))
            if key not in phi_cache:
                phi_cache[key] = np.linalg.det(N[np.ix_(key, key)])
            return phi_cache[key]

        # At every root, check the unchanged-branch terminal sum including
        # every possible choice of horizontal partner of the upward bit.
        for v in terminals:
            ds = [i for i in S[v] if len(terminals.intersection(edges[i])) == 1]
            assert len(ds) == 2
            for k in S[v]:
                B = S[v] - {k}
                w = 0
                for i in ds:
                    u = sum(edges[i]) - v
                    w += (1 - phi(B) + phi(S[u]) - phi(B ^ S[u])) / 8
                assert w + eps >= 373 / 3456
        found = False
        for v, st in enumerate(S):
            if v in terminals or any(sum(edges[i]) - v in terminals for i in st):
                continue
            found = True
            stars += 1
            order = sorted(st)
            lam, Q = np.linalg.eigh(K[np.ix_(order, order)])
            x = lam[0]
            P = (1 - x) * (1 + x) ** 2 / 4
            E = (1 - 2 * x) * x * x / 2
            assert abs(lam[-1] - 1) < eps and -eps <= x <= 1 / 3 + eps
            assert (1 + x) ** 2 / 8 - 3 * E + eps >= 1 / 8 and P - 4 * E + eps >= 2 / 9
            p, L = {}, {}
            for i, a in zip(order, Q[:, -1] ** 2, strict=True):
                u = sum(edges[i]) - v
                C = st ^ S[u]
                p[i] = (1 + phi(st) + phi(S[u]) + phi(C)) / 4
                assert p[i] + eps >= P * a - E
                L[i] = 6 - np.sum(N[np.ix_(list(C), list(C))] ** 2)
                assert 1 - 8 * p[i] <= (1 - L[i] / 6) ** 3 + eps
                assert 25 / 27 - 4 * p[i] <= (1 - L[i] / 6) ** 3 + eps
                if p[i] <= 321 / 2000:
                    assert L[i] <= 19 / 125 + 95 * p[i] / 8 + eps
                assert L[i] <= 96 * p[i] / 5 + eps or p[i] > 1 / 32
                # Also test the determinant envelopes for the remaining
                # edges directly, whether or not a poor pair occurs.
                for f in st - {i}:
                    t = math.sqrt(max(0, 1 - N[i, f] ** 2))
                    assert 4 * p[i] + eps >= 25 / 27 - max(
                        5**-5, t * ((2 + t) / 3) ** 3
                    )
                    for j in S[u] - {i}:
                        B = {i, j}
                        Bp = S[u] - B
                        bal = (
                            4 * p[i] - phi(B) - phi(Bp) - phi(B ^ st) - phi(Bp | st)
                        ) / 8
                        assert (
                            8 * bal + eps >= 4 * p[i] - t * ((1 + t) / 2) ** 2 - 1 / 16
                        )
            ps = sorted(p.values())
            for m in (2, 3, 4):
                minima[m - 2] = min(minima[m - 2], float(sum(ps[:m])))
            assert sum(L.values()) + eps >= 4
            assert sum(ps[:3]) + eps >= 1 / 8 and sum(ps) + eps >= 571 / 2000
            for i, j in combinations(order, 2):
                pairs += 1
                e, f = st - {i, j}
                assert (
                    2 * (1 - N[e, f] ** 2) <= L[i] + L[j] + eps
                    or L[i] + L[j] >= 1 - eps
                )
                if p[i] + p[j] <= 1 / 32:
                    rich += 1
                    assert 1 - N[e, f] ** 2 <= 3 / 10 + eps
                    assert min(p[e], p[f]) + eps >= 7 / 64
        assert found
    print(
        f"{count} nonisomorphic quartics, {stars} full stars, {pairs} pairs,"
        f" {rich} poor pairs, zero violations. Minima for 2,3,4:",
        minima,
    )


if __name__ == "__main__":
    if not __debug__ or sys.version_info < (3, 11):
        raise SystemExit("Python >=3.11 and enabled assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--receipts", choices=["Audit.lean", "TSP/HalfIntRecord.lean"])
    args = parser.parse_args()
    if args.audit:
        audit()
    elif args.receipts:
        receipts(args.receipts)
    else:
        import numpy as np

        replay()
        boundary()
        fuzz(2000)
