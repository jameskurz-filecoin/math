#!/usr/bin/env python3
"""Negative controls for girth >= 6 reducible configuration verifier:
  1. Positive baseline A2 ([2,3,3,2]) certifies across all target patterns.
  2. Non-reducible 5-cycle of 3-vertices (C_5) is REFUSED on the all-targets pattern.
  3. 1,000 corrupted leaf certificates on A3 ([2,3,3,3,2]) are 100% REJECTED by check().
"""
import random
from fractions import Fraction as Fr

from cert6 import Cfg, bnb, check


def main():
    c_a2 = Cfg([2, 3, 3, 2], [(0, 1), (1, 2), (2, 3)])
    a2_res = [bnb(c_a2, T, cap=60)[0] for T in c_a2.pats()]
    assert all(a2_res), f"Baseline A2 failed: {a2_res}"

    c_c5 = Cfg([3] * 5, [(i, (i + 1) % 5) for i in range(5)])
    c5_res = [bnb(c_c5, T, cap=60)[0] for T in c_c5.pats()]
    assert not c5_res[0], f"Control C5 all-targets should have been refused: {c5_res}"

    random.seed(0)
    rej = tot = 0
    c_a3 = Cfg([2, 3, 3, 3, 2], [(0, 1), (1, 2), (2, 3), (3, 4)])
    for T in c_a3.pats():
        st = []
        ok, _, _, _ = bnb(c_a3, T, store=st)
        assert ok
        for T_, g, cmp_, (lam, e, z) in st:
            assert check(c_a3, T_, g, cmp_, lam, e, z)
            for _ in range(200):
                z2 = list(z)
                i = random.randrange(len(z))
                z2[i] += random.choice((-1, 1)) * Fr(1, 5)
                l2 = dict(lam)
                if random.random() < 0.5:
                    k = random.choice(list(l2))
                    l2[k] += Fr(1, 20)
                tot += 1
                rej += not check(c_a3, T_, g, cmp_, l2, e, z2)

    assert tot == 1000 and rej == 1000, f"Expected 1000/1000 corrupted rejected, got {rej}/{tot}"
    print(
        f"ctrl6: PASS — baseline A2 certified ({len(a2_res)}/{len(a2_res)}) | "
        f"5-cycle control refused ({c5_res[0]}) | corrupted certificates rejected: {rej}/{tot}"
    )


if __name__ == "__main__":
    main()
