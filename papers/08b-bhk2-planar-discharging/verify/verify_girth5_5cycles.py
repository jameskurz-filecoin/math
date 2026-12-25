#!/usr/bin/env python3
"""Exact Fraction certificates for the Adaptive Reduction Lemma on 5-cycles in girth >= 5 graphs:
  - Certifies all 27 target patterns across (3,3,3,3,3), (2,3,3,3,3), and (2,4,3,3,3) in pure Fraction arithmetic.
  - Verifies 600/600 corrupted leaf certificates are rejected by check().
  - Verifies negative controls (4,3,3,3,3) and (4,4,3,3,3) are refused.
"""
import random
import time
from fractions import Fraction as F

import numpy as np

from ad_adapt import cyc, mk, pats
from fast_adapt import Conf


def check(r, E, bd, T, modes, cols, lam, z, s):
    """Pure Fraction check directly from the Adaptive Reduction Lemma definitions."""
    m = len(bd)
    nb = [set() for _ in range(r + m)]
    for a, b in E:
        nb[a].add(b)
        nb[b].add(a)
    for i, x in enumerate(bd):
        for a in x:
            nb[r + i].add(a)
            nb[a].add(r + i)
    if (
        sum(lam) != 1
        or min(lam) < 0
        or min(s, default=0) < 0
        or any(not 0 <= q <= 1 for q in z)
        or any(z[v] and v not in T for v in range(r))
    ):
        return False
    Y = [F(0)] * m
    L = [F(0)] * m
    for B, l in zip(cols, lam):
        if any(v not in B and not nb[v] & B for v in T):
            return False
        for i in range(m):
            p = r + i
            if p in B:
                continue
            if nb[p] & B:
                L[i] += 2 * l
            else:
                y, q = {"A": (F(2, 3), 2), "C": (1, 1), "M": (1, 2)}[modes[i]]
                Y[i] += y * l
                L[i] += q * l
    for i in range(m):
        if modes[i] == "A":
            Y[i] -= s[i] / 3
            L[i] += s[i]
        elif modes[i] == "C":
            Y[i] += s[i] / 3
            L[i] -= s[i]
        elif s[i]:
            return False
    for i in range(m):
        q = sum(z[v] for v in bd[i])
        if q + L[i] > 2 or q / 4 + F(3, 4) * Y[i] + L[i] / 4 > 1:
            return False
    for v in range(r):
        q = sum(z[u] for u in nb[v] if u < r) + sum(Y[u - r] for u in nb[v] if u >= r)
        if z[v] + q > 2 or z[v] + q / 4 > 1:
            return False
    return sum(z) >= sum(l * len(B) for B, l in zip(cols, lam))


def leaf(C, md, r, E, bd, T):
    v, g, q = C.lp(md)
    if v < 1e-9:
        return None
    x = q.x
    J = C.J
    for den in (12, 60, 840, 10**5, 10**7):
        lam = [F(float(t)).limit_denominator(den) for t in x[:J]]
        k = int(np.argmax(x[:J]))
        lam[k] += 1 - sum(lam)
        sh = F(1) - (F(v).limit_denominator(1000) / 8 if den >= 10**5 else 0)
        z = [F(float(t)).limit_denominator(den) * sh for t in x[J : J + r]]
        s = [F(float(t)).limit_denominator(den) if md[i] != "M" else F(0) for i, t in enumerate(x[J + r :])]
        I = [j for j in range(J) if lam[j]]
        cols = [{u for u in range(r + len(bd)) if int(C.X[j]) >> u & 1} for j in I]
        l2 = [lam[j] for j in I]
        if check(r, E, bd, set(T), md, cols, l2, z, s):
            return cols, l2, z, s
    return None


def cert(r, E, bd, T, cap=3000):
    C = Conf(r, E, bd, T)
    st = ["M" * len(bd)]
    L = []
    while st:
        md = st.pop()
        w = leaf(C, md, r, E, bd, T)
        if w:
            L.append((md, w))
            continue
        if "M" not in md or len(L) > cap:
            return None
        C.lp(md)
        i = max((i for i in range(len(bd)) if md[i] == "M"), key=lambda i: C.last[i])
        st += [md[:i] + c + md[i + 1 :] for c in "AC"]
    return L


def covers(L, m):
    return sum(F(2) ** -sum(c != "M" for c in md) for md, _ in L) == 1


def main():
    t0 = time.time()
    rng = random.Random(3)
    tot = rej = tot_pats = tot_leaves = 0
    for nm, deg in [("33333", [3] * 5), ("23333", [2, 3, 3, 3, 3]), ("24333", [2, 4, 3, 3, 3])]:
        r, E, bd = mk(deg, cyc(5))
        P = nl = 0
        for T in pats(deg, E):
            L = cert(r, E, bd, T)
            assert L and covers(L, len(bd)), (nm, T)
            P += 1
            nl += len(L)
            for md, (c, l, z, s) in L:
                for _ in range(20):
                    z2 = list(z)
                    i = rng.choice(sorted(T))
                    z2[i] += rng.choice((-1, 1)) * F(1, 2)
                    tot += 1
                    rej += not check(r, E, bd, set(T), md, c, l, z2, s)
        tot_pats += P
        tot_leaves += nl
        print(f"  5-cycle {nm}: {P} patterns, {nl} exact-Fraction leaf certificates", flush=True)

    assert tot_pats == 27, f"Expected 27 patterns, got {tot_pats}"
    assert tot == 600 and rej == 600, f"Expected 600/600 corrupted rejected, got {rej}/{tot}"

    for nm, deg in [("43333", [4, 3, 3, 3, 3]), ("44333", [4, 4, 3, 3, 3])]:
        r, E, bd = mk(deg, cyc(5))
        ok_ctrl = cert(r, E, bd, list(range(5)), 200) is not None
        assert not ok_ctrl, f"Control {nm} should have been refused!"
        print(f"  control {nm}: correctly refused (certified={ok_ctrl})", flush=True)

    print(
        f"verify_girth5_5cycles: PASS — all {tot_pats} patterns ({tot_leaves} exact-Fraction leaves) | "
        f"corrupted rejected: {rej}/{tot} | controls (4,3,3,3,3) & (4,4,3,3,3) refused ({time.time() - t0:.1f}s)"
    )


if __name__ == "__main__":
    main()
