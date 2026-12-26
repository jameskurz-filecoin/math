#!/usr/bin/env python3
"""Gate 1: Exhaustive finite verification of alternating-path switches, two-endpoint
Laplacian identity, conditional invariances, triangle counts, and exact weighted
augmenting-path reversibility on all 5,596 partial STS on N = 7 vertices.

Finite combinatorial identities only; does not test asymptotic estimates.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import isclose
import numpy as np


def all_packings(n: int):
    triples = list(combinations(range(n), 3))
    pairs = list(combinations(range(n), 2))
    pair_idx = {e: idx for idx, e in enumerate(pairs)}
    masks = [sum(1 << pair_idx[e] for e in combinations(t, 2)) for t in triples]

    def visit(start: int, used: int, blocks: tuple):
        yield blocks
        for i in range(start, len(masks)):
            if masks[i] & used == 0:
                yield from visit(i + 1, used | masks[i], blocks + (triples[i],))

    yield from visit(0, 0, ())


def tables(n: int, blocks: tuple):
    A = np.ones((n, n), dtype=int) - np.eye(n, dtype=int)
    links = np.full((n, n), -1, dtype=int)
    for t in blocks:
        for a, b in combinations(t, 2):
            assert A[a, b] == 1
            A[a, b] = A[b, a] = 0
            links[a, b] = links[b, a] = sum(t) - a - b
    return A, links


def flip_with_end(blocks: tuple, links: np.ndarray, x: int, y: int, start: int):
    """Apply the alternating-path switch starting at `start` for anchors (x, y).
    Returns (new_blocks, other_endpoint, internal_vertices).
    """
    u = start
    cx, cy = x, y
    change = set()
    internal = set()
    if links[cx, u] < 0:
        cx, cy = cy, cx
    while links[cx, u] >= 0:
        v = int(links[cx, u])
        change.add(tuple(sorted((cx, u, v))))
        change.add(tuple(sorted((cy, u, v))))
        if u != start:
            internal.add(u)
        u = v
        cx, cy = cy, cx
    return tuple(sorted(set(blocks) ^ change)), u, internal


def verify_switches_on_packing(n: int, blocks: tuple, A: np.ndarray, L: np.ndarray):
    g = np.fromfunction(lambda i, j: (i + j + 1) ** 3 + 2 * i * j, (n, n), dtype=int)
    total_diff = 0
    rhs_lap = 0
    lhs_sq = 0
    rhs_sq = 0
    equal_sign = 0
    opp_sign = 0
    cond_f_checked = 0

    for x, y in combinations(range(n), 2):
        for w in range(n):
            if w == x or w == y:
                continue
            rhs_lap += int((g[x, w] - g[y, w]) * (A[x, w] - A[y, w]))
            rhs_sq += int((g[x, w] - g[y, w]) ** 2 * (A[x, w] + A[y, w]))
            if A[x, w] == A[y, w]:
                continue
            B2, w2, internal = flip_with_end(blocks, L, x, y, w)
            D, L2 = tables(n, B2)
            assert len(B2) == len(blocks)
            B_back, w2_back, _ = flip_with_end(B2, L2, x, y, w)
            assert B_back == blocks and w2_back == w2
            assert int(np.sum(np.abs(D - A))) == 8
            assert D[x, w] == A[y, w] and D[y, w] == A[x, w]
            assert D[x, w2] == A[y, w2] and D[y, w2] == A[x, w2]

            # Exact two-endpoint Laplacian identity (no opposite-sign cancellation)
            diff = int(((A - D) * g).sum() // 2)
            two_end = int((g[x, w] - g[y, w]) * (A[x, w] - A[y, w])
                          + (g[x, w2] - g[y, w2]) * (A[x, w2] - A[y, w2]))
            assert diff == two_end
            total_diff += diff
            lhs_sq += diff * diff

            if (A[x, w] - A[y, w]) == (A[x, w2] - A[y, w2]):
                equal_sign += 1
            else:
                opp_sign += 1

            # Largest allowed conditioned set F = V \ {x, y, w, w2}: all entries touching F invariant
            for u in range(n):
                if u in (x, y, w, w2):
                    continue
                assert np.array_equal(A[u], D[u])
                assert int(A[u].sum()) == int(D[u].sum())
            # Also non-anchor degrees at w, w2 are preserved
            assert int(A[w].sum()) == int(D[w].sum())
            assert int(A[w2].sum()) == int(D[w2].sum())
            cond_f_checked += 1

    assert total_diff == 2 * rhs_lap
    assert lhs_sq <= 4 * rhs_sq
    return equal_sign, opp_sign, cond_f_checked


def verify_two_step_return_conditioning(n: int, blocks: tuple, A: np.ndarray, L: np.ndarray):
    """Check invariance of full link of x, leave row of y, and non-anchor degrees when
    switching at (r, z) avoiding paths through x and paths ending at y.
    """
    checked = 0
    for x in range(n):
        for y in range(n):
            if y == x or L[x, y] < 0:
                continue
            r = int(L[x, y])
            for z in range(n):
                if z in (x, y, r):
                    continue
                for w in range(n):
                    if w in (r, z) or A[r, w] == A[z, w]:
                        continue
                    B2, w2, internal = flip_with_end(blocks, L, r, z, w)
                    # Skip the at most 2 forbidden paths: containing x or having endpoint y
                    if x in (w, w2) or x in internal or y in (w, w2):
                        continue
                    D, L2 = tables(n, B2)
                    assert np.array_equal(L[x], L2[x])
                    assert np.array_equal(A[y], D[y])
                    for u in range(n):
                        if u not in (r, z):
                            assert int(A[u].sum()) == int(D[u].sum())
                    checked += 1
    return checked


def augmenting_paths_at_root0(A: np.ndarray, L: np.ndarray, j: int, reverse: int):
    S = np.flatnonzero(L[0] >= 0)
    U = np.flatnonzero(A[0])
    G = A.copy()
    G[:, 0] = G[0, :] = 0
    G[S, L[0, S]] = 1
    h = 5.0
    f = 1.0 + (G.sum(1) + np.arange(len(A))) / 17.0
    W = np.outer(f, f) * G / h
    P = (L[0, S, None] == S[None, :]).astype(float)
    T = W[np.ix_(S, S)] * (1.0 - P)
    c = W[np.ix_(S, U)].sum(1)
    mat_val = (
        float(f[S] @ P @ np.linalg.matrix_power(T @ P, j) @ f[S] / h)
        if reverse
        else float(c @ P @ np.linalg.matrix_power(T @ P, j - 1) @ c)
    )
    unrestricted = 0.0
    simple = 0.0

    def walk(v: int, step: int, seen: set, weight: float, repeated: bool):
        nonlocal unrestricted, simple
        if step == 2 * j + 1:
            if not reverse and A[0, v] == 0:
                return
            cost = weight * f[v] if reverse else weight
            unrestricted += cost
            if not repeated:
                simple += cost
            return
        if (step + reverse) % 2 == 1:
            w = int(L[0, v])
            if w >= 0:
                walk(w, step + 1, seen | {w}, weight, repeated or (w in seen))
        else:
            for w in np.flatnonzero(A[v]):
                if w > 0:
                    walk(w, step + 1, seen | {w}, weight * W[v, w], repeated or (w in seen))

    for v in (S if reverse else U):
        walk(int(v), 0, {int(v)}, f[v] / h if reverse else 1.0, False)

    assert isclose(mat_val, unrestricted, abs_tol=1e-10, rel_tol=1e-10)
    return simple


def main():
    n = 7
    counts = Counter()
    triangles = Counter()
    fwd = defaultdict(float)
    rev = defaultdict(float)
    eq_total = 0
    opp_total = 0
    cond_total = 0
    two_step_total = 0

    for B in all_packings(n):
        A, L = tables(n, B)
        eq_c, opp_c, cf_c = verify_switches_on_packing(n, B, A, L)
        eq_total += eq_c
        opp_total += opp_c
        cond_total += cf_c
        two_step_total += verify_two_step_return_conditioning(n, B, A, L)
        i = len(B)
        counts[i] += 1
        triangles[i] += int(np.trace(A @ A @ A) // 6)
        for j in (1, 2):
            fwd[i, j] += augmenting_paths_at_root0(A, L, j, 0)
            rev[i - 1, j] += augmenting_paths_at_root0(A, L, j, 1)

    total_packings = sum(counts.values())
    total_switches = eq_total + opp_total
    assert total_packings == 5596
    assert total_switches == 268800
    assert eq_total == 183120 and opp_total == 85680
    assert cond_total == 268800

    # Check exact triangle identity and (O) bound at N = 7
    max_o_ratio = 0.0
    for i in sorted(counts):
        assert triangles[i] == (i + 1) * counts[i + 1]
        h = (n - 1) - 6 * i / n
        if h > 0:
            mean_tr = 6.0 * triangles[i] / counts[i]
            pred_tr = n * (n - 1) * (n - 2) * (h / (n - 1)) ** 3
            max_o_ratio = max(max_o_ratio, abs(mean_tr - pred_tr) / (n * h))
        for j in (1, 2):
            assert isclose(fwd[i, j], rev[i, j], abs_tol=1e-9, rel_tol=1e-10)

    assert isclose(fwd[3, 1], 1466.298352, abs_tol=1e-5)
    assert isclose(fwd[3, 2], 202.411987, abs_tol=1e-5)
    assert max_o_ratio < 0.91

    print(f"Gate 1 PASSED: {total_packings} packings on N=7, {total_switches} marked switches "
          f"({eq_total} equal-sign + {opp_total} opposite-sign), "
          f"{two_step_total} two-step return checks.")
    print(f"  Level-3 exact reversible masses: j=1 -> {fwd[3,1]:.6f} = {rev[3,1]:.6f}, "
          f"j=2 -> {fwd[3,2]:.6f} = {rev[3,2]:.6f}.")
    print(f"  Max |(E tr A^3 - NL(L-1)p^3)| / (Nh) at N=7: {max_o_ratio:.4f}.")


if __name__ == "__main__":
    main()
