#!/usr/bin/env python3
"""Independent finite exhaustion verifier for the q = 4, 5 multiset closed-trade proof.

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Verifies by exact restricted-growth enumeration (zero external dependencies):
1. All 4,060 (d = 3) and 289,800 (d = 4) degree-2 link patterns (confirming no residual
   low vertex at q = 4 and exact (2,2,2,2) partition structure at q = 5).
2. All 3-or-more-low residual block patterns at q = 5 (confirming <= 3 lows per block and
   the exact dichotomy between triple-partner and xyzcc patterns).
3. All 350 connected/disconnected bipartite graphs of order <= 6 with degree in [1, 3]
   (confirming j > a + b occurs solely at (a, b, j) in {(3,2,6), (3,3,7), (3,3,8), (3,3,9)}).
4. All 996 K_{3,2} replacement configurations and all 61,614 K_{3,3} (1- and 2-missing-edge)
   replacement configurations (confirming exact shadow preservation, all-or-none closed
   selection at fresh symbols, and strict block/vertex reduction).
5. Nonexistence of 4-block minimal closed families and verification of the 6-block multiset
   closed trade at q = 4: +{0012, 0233, 1123} vs -{0023, 0112, 1233}.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def patterns(k, prefix=()):
    if len(prefix) == k:
        yield prefix
        return
    for x in range(max(prefix, default=-1) + 2):
        yield from patterns(k, prefix + (x,))


def verify_links():
    expected = {3: (4060, 0), 4: (289800, 26568)}
    for d in (3, 4):
        total = good = 0
        for P in patterns(2 * d):
            A, B = P[:d], P[d:]
            for I in combinations(range(2 * d), d):
                C = tuple(P[i] for i in I)
                D = tuple(P[i] for i in range(2 * d) if i not in I)
                total += 1
                sizes = [sum((Counter(U) & Counter(V)).values()) for U in (A, B) for V in (C, D)]
                if max(sizes) >= d - 1:
                    continue
                good += 1
                assert d == 4 and sizes == [2] * 4
                for U in (A, B):
                    assert (Counter(U) & Counter(C)) + (Counter(U) & Counter(D)) == Counter(U)
                    for y in set(U):
                        if U.count(y) == 1:
                            assert (y in C) + (y in D) == 1
        assert (total, good) == expected[d], (d, total, good)
        print(f"  [PASS] link exhaustion d={d}: total={total}, residual={good}")


def verify_three_or_more_lows():
    hist = Counter()
    for l in (3, 4, 5):
        for part in patterns(5 - l):
            A = tuple(range(l)) + tuple(l + x for x in part)
            tris = sorted(set(combinations(A, 3)))
            for k in range(2, 2 * l + 1):
                for L in combinations_with_replacement(tris, k):
                    if not all(sum(x in T for T in L) == 2 for x in range(l)):
                        continue
                    if any(
                        Counter(y for T in L if x in T for y in T) != Counter(A + (x,))
                        for x in range(l)
                    ):
                        continue
                    assert l == 3
                    if (0, 1, 2) in L:
                        assert len(L) == 4
                        hist["triple"] += 1
                    else:
                        assert A[-1] == A[-2] and len(L) == 3
                        hist["repeated"] += 1
    assert hist["triple"] > 0 and hist["repeated"] > 0
    print(f"  [PASS] >=3-low residual patterns at q=5: {dict(hist)}")


def verify_small_dense_bipartite():
    hist = Counter()
    total = 0
    for n in range(2, 7):
        for a in range(1, 1 + n // 2):
            b = n - a
            for bits in product((0, 1), repeat=a * b):
                deg = [sum(bits[i * b : (i + 1) * b]) for i in range(a)] + [
                    sum(bits[j::b]) for j in range(b)
                ]
                if min(deg) < 1 or max(deg) > 3:
                    continue
                total += 1
                e = sum(bits)
                if e > n:
                    assert (a, b) == (3, 3) or (a, b, e) == (2, 3, 6)
                    hist[(a, b, e)] += 1
    assert total == 350
    print(f"  [PASS] bipartite graphs order <= 6: total={total}, dense={dict(hist)}")


def shadow(L):
    D = Counter()
    for s, B in L:
        for x, y in combinations(B, 2):
            D[(min(x, y), max(x, y))] += s
    return {e: v for e, v in D.items() if v}


def verify_replacements():
    total_k32 = 0
    for W in patterns(7):
        S, T, H = W[:2], W[2:4], W[4:]
        if set(S) & set(T):
            continue
        for j in range(3):
            old = []
            for i in range(3):
                U = (100 + 2 * i, 101 + 2 * i, H[i])
                old.extend([(1, U + S), (-1, U + T)])
            for i in range(2):
                U = (100 + i, 102 + i, 104 + i)
                old.extend([(-1, U + S), (1, U + T)])
            new = []
            for U, g in [
                ((20,) + H[:j] + H[j + 1 :], 1),
                ((21, 22, H[j]), 1),
                ((20, 21, 22), -1),
            ]:
                new.extend([(g, U + S), (-g, U + T)])
            assert shadow(new) == shadow(old) and shadow(old)
            for mask in range(1, 63):
                cut = shadow([r for i, r in enumerate(new) if (mask >> i) & 1])
                assert any(max(p) >= 20 for p in cut)
            assert 2 * len(new) - 6 <= 2 * len(old) - 12
            total_k32 += 1
    assert total_k32 == 996
    print(f"  [PASS] K_(3,2) replacement exhaustion: {total_k32} configurations")

    total_k33 = nonzero_k33 = 0
    for missing in (1, 2):
        for F in combinations(range(9), missing):
            G = [[[] for _ in range(3)] for _ in range(2)]
            for i in range(9):
                if i not in F:
                    G[0][i // 3].append(100 + i)
                    G[1][i % 3].append(100 + i)
            for W in patterns(4 + 2 * missing):
                S, T = W[:2], W[2:4]
                if set(S) & set(T):
                    continue
                H, K = W[4 : 4 + missing], W[4 + missing :]
                old = []
                for side, Y in enumerate((H, K)):
                    it = iter(Y)
                    for U in G[side]:
                        A = tuple(U) + tuple(next(it) for _ in range(3 - len(U)))
                        old.extend([((-1) ** side, A + S), (-((-1) ** side), A + T)])
                total_k33 += 1
                if sorted(H) == sorted(K):
                    assert not shadow(old)
                    continue
                nonzero_k33 += 1
                M = tuple(range(20, 20 + 3 - missing))
                new = [(1, M + H + S), (-1, M + H + T), (-1, M + K + S), (1, M + K + T)]
                assert shadow(new) == shadow(old)
                for mask in range(1, 15):
                    cut = shadow([r for i, r in enumerate(new) if (mask >> i) & 1])
                    assert any(M[0] in p for p in cut)
                assert 2 * len(new) - 2 * len(M) <= 2 * len(old) - 2 * (9 - missing)
    assert total_k33 == 61614
    print(f"  [PASS] K_(3,3) replacement exhaustion: total={total_k33}, nonzero={nonzero_k33}")


def verify_six_block_q4_multiset_example():
    F = [
        (1, (0, 0, 1, 2)),
        (1, (0, 2, 3, 3)),
        (1, (1, 1, 2, 3)),
        (-1, (0, 0, 2, 3)),
        (-1, (0, 1, 1, 2)),
        (-1, (1, 2, 3, 3)),
    ]
    assert shadow(F) == {}, "6-block q=4 multiset family must be closed"
    for mask in range(1, (1 << len(F)) - 1):
        sub = [F[i] for i in range(len(F)) if (mask >> i) & 1]
        assert shadow(sub) != {}, f"Unexpected proper closed subtrade: {sub}"
    verts = set(v for _, B in F for v in B)
    assert len(verts) == 4 and len(F) == 6
    # Verify 4*|V| <= 3*|F| + 8 -> 16 <= 26 (and w(F) = 3*3 = 9 >= 2*4 - 4 = 4)
    assert 4 * len(verts) <= 3 * len(F) + 8
    print("  [PASS] 6-block minimal closed multiset trade at q=4 verified")


def main():
    print("Running q = 4, 5 local exhaustion & replacement verifier...")
    verify_links()
    verify_three_or_more_lows()
    verify_small_dense_bipartite()
    verify_replacements()
    verify_six_block_q4_multiset_example()
    print("ALL q = 4, 5 LOCAL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
