"""Finite tests for Section 2.  All pseudorandom generators have fixed seeds, so every run
tests the same cases.

Sampled masked-host tests of the two-coloring CLL bound (Theorem 2.1, with unequal masks),
Carlen-Lieb-Loss permanent inequality checks, non-trivial two-end exchangeability and
entropy-inequality checks (Theorem 2.2), and bipartite trace-transfer splitting ratio <= 3
tests (Corollary 2.6).
Run with: python3 -B -W error verify_two_coloring_and_splitting.py
"""
from collections import Counter
from itertools import combinations, permutations
import math
import random
import numpy as np


def perfect_matchings(verts, edges_set):
    """Yield all perfect matchings (as frozensets of edges) of vertex set `verts` inside `edges_set`."""
    if not verts:
        yield frozenset()
        return
    if len(verts) % 2 == 1:
        return
    v0 = min(verts)
    rest = verts - {v0}
    for u in sorted(rest):
        e = (v0, u) if v0 < u else (u, v0)
        if e in edges_set:
            for sub in perfect_matchings(rest - {u}, edges_set):
                yield sub | {e}


def verify_two_coloring_random_masked_hosts():
    rng = random.Random(20261226)
    tested = 0
    unequal = 0
    min_slack_per_vertex = float("inf")

    for n in (6, 8):
        all_edges = list(combinations(range(n), 2))
        trials = 260 if n == 6 else 200
        for _ in range(trials):
            # Random simple host graph G on [n]
            p_edge = rng.uniform(0.45, 0.95)
            edges = {e for e in all_edges if rng.random() < p_edge}
            if not edges:
                continue
            deg = [0] * n
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            R = max(deg)
            if R == 0:
                continue

            # Random unequal masks of even sizes in {2, 4, ..., n}
            s = rng.choice([2, 3, 4] if n == 6 else [2, 3])
            masks = []
            for _ in range(s):
                k = rng.choice([m for m in range(2, n + 1, 2)])
                masks.append(frozenset(rng.sample(range(n), k)))

            # Enumerate all ordered blocks (M_1, ..., M_s) of disjoint matchings covering masks
            counts = Counter({frozenset(): 1})
            for mask in masks:
                nxt = Counter()
                for used, cnt in counts.items():
                    avail = edges - used
                    for pm in perfect_matchings(mask, avail):
                        nxt[used | pm] += cnt
                counts = nxt
                if not counts:
                    break

            if not counts:
                continue

            # Count ordered pairs with the same union, retaining the full fibre sizes.
            unequal += int(len(set(masks)) > 1)
            Z = sum(c * c for c in counts.values())
            g_s = math.log(math.factorial(s)) - 0.5 * s * math.log(s)
            A_Rs = sum(math.log(j + s) for j in range(R + 1)) / (R + 1)
            rhs = n * (g_s + 0.5 * s * A_Rs)
            lhs = math.log(Z)
            slack = (rhs - lhs) / n
            assert lhs <= rhs + 1e-10, f"Theorem 2.1(ii) violated: lhs={lhs}, rhs={rhs}"
            min_slack_per_vertex = min(min_slack_per_vertex, slack)
            tested += 1

    assert tested >= 200, f"Expected >= 200 nontrivial masked hosts, got {tested}"
    print(
        f"[PASS] Two-coloring CLL bound (Theorem 2.1(ii)) verified on {tested} random masked hosts "
        f"({unequal} with differing masks, n in {{6,8}}, s in {{2,3,4}}); min slack/vertex = {min_slack_per_vertex:.6f}"
    )


def verify_cll_and_identity_extension():
    rng = random.Random(314159)
    # 1. Verify Carlen-Lieb-Loss Theorem 1.1 constant s! / s^(s/2) for s = 1..6
    for s in range(1, 7):
        const = math.factorial(s) / (s ** (s / 2))
        perms = list(permutations(range(s)))
        # All-ones matrix attains exact equality = 1.0
        ones_perm = float(math.factorial(s))
        ones_bound = const * (math.sqrt(s) ** s)
        assert abs(ones_perm / ones_bound - 1.0) < 1e-12
        max_ratio = 0.0
        n_mat = 60 if s <= 5 else 15
        for _ in range(n_mat):
            M = np.array([[rng.random() for _ in range(s)] for _ in range(s)])
            perm_val = sum(math.prod(M[i, p[i]] for i in range(s)) for p in perms)
            row_norms = [math.sqrt(sum(M[i, j] ** 2 for j in range(s))) for i in range(s)]
            bound = const * math.prod(row_norms)
            if bound > 0:
                ratio = perm_val / bound
                assert ratio <= 1.0 + 1e-11, f"CLL violated at s={s}: {ratio}"
                max_ratio = max(max_ratio, ratio)

    # 2. Verify identity-extension constant row sums s + k_v
    for s in (2, 3, 4, 5):
        for k_v in range(0, 8):
            prev_perms = [list(rng.choice(list(permutations(range(s))))) for _ in range(k_v)]
            for i in range(s):
                row_sum = sum(1 + sum(1 for p in prev_perms if p[i] == j) for j in range(s))
                assert row_sum == s + k_v

    print("[PASS] Sampled Carlen-Lieb-Loss inequalities (s=1..6) and identity-extension row sums verified.")


def verify_two_end_exchangeability():
    """Verify non-trivial two-end exchangeability and finite two-end entropy inequality (Theorem 2.2)
    across 25 random masked hosts (n = 6, R = 4 colors, s = 2, all 24 color orders) with random
    non-uniform laws, plus a 5-color masked host check with non-empty middle term (R = 5, s = 2)."""
    rng = random.Random(271828)
    n = 6
    all_edges = list(combinations(range(n), 2))
    all_orders_4 = list(permutations(range(4)))
    assert len(all_orders_4) == 24

    def enum_decomps(host_edges, masks, idx=0, used=frozenset()):
        if idx == len(masks):
            if used == host_edges:
                yield ()
            return
        avail = host_edges - used
        for pm in perfect_matchings(masks[idx], avail):
            for rest in enum_decomps(host_edges, masks, idx + 1, used | pm):
                yield (pm,) + rest

    def pair_recolor_counts(host_edges, mask_a, mask_b):
        counts = Counter()
        for m1 in perfect_matchings(mask_a, host_edges):
            for m2 in perfect_matchings(mask_b, host_edges - m1):
                counts[m1 | m2] += 1
        return counts

    tested = 0
    max_exch_diff = 0.0
    min_entropy_slack_exact = float("inf")
    min_entropy_slack_cll = float("inf")
    nonconst_c_hosts = 0

    while tested < 25:
        # Build a host graph G as the union of 4 pairwise edge-disjoint matchings on random even masks
        masks = []
        chosen = []
        used = set()
        ok = True
        for _ in range(4):
            k = rng.choice([2, 4, 6])
            mask = frozenset(rng.sample(range(n), k))
            pms = list(perfect_matchings(mask, frozenset(all_edges) - used))
            if not pms:
                ok = False
                break
            pm = rng.choice(pms)
            masks.append(mask)
            chosen.append(pm)
            used |= pm
        if not ok:
            continue
        # Require masks not all identical so the order genuinely matters
        if len(set(masks)) == 1:
            continue

        host_edges = frozenset(used)
        decomps = list(enum_decomps(host_edges, masks))
        if len(decomps) < 2:
            continue

        # Random strongly non-uniform probability law on all valid decompositions of G
        raw = [math.exp(rng.uniform(-3.0, 3.0)) for _ in decomps]
        Z = sum(raw)
        probs = [w / Z for w in raw]
        H_full = -sum(p * math.log(p) for p in probs)

        # Precompute c_{(a,b)}(U) for all ordered color pairs (a, b)
        c_pair = {}
        log_Z_pair = {}
        c_vals_seen = set()
        for a in range(4):
            for b in range(4):
                if a != b:
                    cnt = pair_recolor_counts(host_edges, masks[a], masks[b])
                    c_pair[(a, b)] = cnt
                    log_Z_pair[(a, b)] = math.log(sum(v * v for v in cnt.values()))

        # Loop over all 24 color orders pi in S_4
        exp_first = 0.0
        exp_last = 0.0
        avg_log_Z_first = 0.0
        for pi in all_orders_4:
            first_key = (pi[0], pi[1])
            last_key = (pi[2], pi[3])
            avg_log_Z_first += log_Z_pair[first_key] / 24.0
            for d, prob in zip(decomps, probs):
                u_first = d[pi[0]] | d[pi[1]]
                u_last = d[pi[2]] | d[pi[3]]
                cf = c_pair[first_key][u_first]
                cl = c_pair[last_key][u_last]
                c_vals_seen.add(cf)
                exp_first += prob * math.log(cf) / 24.0
                exp_last += prob * math.log(cl) / 24.0

        diff = abs(exp_first - exp_last)
        assert diff < 1e-14, f"Exchangeability mismatch: {diff}"
        max_exch_diff = max(max_exch_diff, diff)
        if len(c_vals_seen) >= 2:
            nonconst_c_hosts += 1

        # Exact finite two-end inequality (R = 4, s = 2 -> empty middle sum):
        # H(M) <= E_pi[log sum_U c_{pi,first}(U)^2] <= N g(s) + (1/2) N s A(R_max, s)
        deg = [0] * n
        for u, v in host_edges:
            deg[u] += 1
            deg[v] += 1
        R_max = max(deg)
        s = 2
        g_s = math.log(math.factorial(s)) - 0.5 * s * math.log(s)
        A_Rs = sum(math.log(j + s) for j in range(R_max + 1)) / (R_max + 1)
        cll_rhs = n * (g_s + 0.5 * s * A_Rs)

        slack_exact = avg_log_Z_first - H_full
        slack_cll = cll_rhs - H_full
        assert slack_exact >= -1e-12, f"Two-end exact bound violated: {H_full} > {avg_log_Z_first}"
        assert avg_log_Z_first <= cll_rhs + 1e-12
        assert slack_cll >= -1e-12, f"Two-end CLL bound violated: {H_full} > {cll_rhs}"
        min_entropy_slack_exact = min(min_entropy_slack_exact, slack_exact)
        min_entropy_slack_cll = min(min_entropy_slack_cll, slack_cll)
        tested += 1

    assert nonconst_c_hosts >= 15, f"Expected non-constant c(U) on >= 15 hosts, got {nonconst_c_hosts}"

    # Also test R = 5, s = 2 (non-empty middle term r = 3) over all 120 color orders on K_6
    verts = frozenset(range(n))
    k6_edges = frozenset(all_edges)
    k6_masks = [verts] * 5
    facts = list(enum_decomps(k6_edges, k6_masks))
    assert len(facts) == 720
    raw = [math.exp(rng.uniform(-4.0, 4.0)) for _ in facts]
    Z = sum(raw)
    probs = [w / Z for w in raw]
    H_k6 = -sum(p * math.log(p) for p in probs)
    c_k6 = pair_recolor_counts(k6_edges, verts, verts)
    log_Z_k6 = math.log(sum(v * v for v in c_k6.values()))
    all_orders_5 = list(permutations(range(5)))
    exp_mid_k6 = 0.0
    exp_f_k6 = 0.0
    exp_l_k6 = 0.0
    pm_cache = {}
    for pi in all_orders_5:
        for f, prob in zip(facts, probs):
            u_f = f[pi[0]] | f[pi[1]]
            u_l = f[pi[3]] | f[pi[4]]
            c_mid = f[pi[2]] | u_l
            if c_mid not in pm_cache:
                pm_cache[c_mid] = sum(1 for _ in perfect_matchings(verts, c_mid))
            exp_f_k6 += prob * math.log(c_k6[u_f]) / 120.0
            exp_l_k6 += prob * math.log(c_k6[u_l]) / 120.0
            exp_mid_k6 += prob * math.log(pm_cache[c_mid]) / 120.0
    assert abs(exp_f_k6 - exp_l_k6) < 1e-14
    g_2 = math.log(2.0) - math.log(2.0)
    A_5_2 = sum(math.log(j + 2) for j in range(6)) / 6.0
    k6_rhs_exact = log_Z_k6 + exp_mid_k6
    k6_rhs_cll = n * (g_2 + A_5_2) + exp_mid_k6
    assert H_k6 <= k6_rhs_exact + 1e-12
    assert k6_rhs_exact <= k6_rhs_cll + 1e-12

    print(
        f"[PASS] Two-end exchangeability & entropy inequality (Theorem 2.2) verified on "
        f"25 random masked hosts (n=6, R=4, s=2, 24 orders; {nonconst_c_hosts}/25 non-constant c(U); "
        f"max |E_first - E_last| = {max_exch_diff:.2e}, min exact slack = {min_entropy_slack_exact:.4f}, "
        f"min CLL slack = {min_entropy_slack_cll:.4f}) and K_6 (R=5, s=2, 120 orders, H={H_k6:.4f} <= {k6_rhs_exact:.4f} <= {k6_rhs_cll:.4f})."
    )


def greedy_3_disjoint_split(arcs):
    """Decompose a fixed-point-free partial permutation into <= 3 vertex-disjoint arc lists."""
    colors = {}
    for e in arcs:
        used = set()
        for e2, c in colors.items():
            if e[0] in e2 or e[1] in e2:
                used.add(c)
        avail = [c for c in (0, 1, 2) if c not in used]
        assert avail, f"Failed 3-coloring at {e}"
        colors[e] = avail[0]
    lists = [[e for e, c in colors.items() if c == k] for k in range(3)]
    for M in lists:
        seen = set()
        for u, v in M:
            assert u != v and u not in seen and v not in seen
            seen.add(u)
            seen.add(v)
    return lists


def max_disjoint_weight(c_mat):
    """Exact maximum weight of a vertex-disjoint directed pair list M via bitmask DP (N <= 16)."""
    n = c_mat.shape[0]
    # For symmetric c_mat, a directed pair (x, y) has same weight as (y, x); vertex-disjoint list
    # is just an undirected matching of K_n with edge weight c_mat[x, y].
    # Use exact DP for n <= 16.
    dp = [0.0] * (1 << n)
    for mask in range(1, 1 << n):
        # Lowest set bit i
        lsb = mask & -mask
        i = lsb.bit_length() - 1
        without_i = mask ^ lsb
        best = dp[without_i]
        rem = without_i
        while rem:
            b = rem & -rem
            j = b.bit_length() - 1
            val = c_mat[i, j] + dp[without_i ^ b]
            if val > best:
                best = val
            rem ^= b
        dp[mask] = best
    return dp[(1 << n) - 1]


def verify_bipartite_trace_transfer():
    rng = random.Random(161803)

    # 1. Test greedy 3-disjoint split on 200 random fixed-point-free partial permutations
    for n in (5, 8, 12, 20):
        for _ in range(50):
            perm = list(range(n))
            rng.shuffle(perm)
            arcs = []
            for x, y in enumerate(perm):
                if x != y and rng.random() < 0.85:
                    arcs.append((x, y))
            lists = greedy_3_disjoint_split(arcs)
            assert sum(len(M) for M in lists) == len(arcs)

    # 2. Test trace-transfer ratio (sum_{x != y} c_{xy}^2) / (H^2 * max_M sum_M c) <= 3
    #    Note: for symmetric c_{xy}, each unordered pair {x,y} appears twice in sum_{x!=y} c^2,
    #    and max_M over directed vertex-disjoint lists equals max matching weight on unordered pairs.
    graphs = []
    # (a) Disjoint unions of K_{H,H}
    for H in (3, 4, 5):
        n = 2 * H
        A = np.zeros((n, n), dtype=int)
        for i in range(H):
            for j in range(H, 2 * H):
                A[i, j] = A[j, i] = 1
        graphs.append((f"K_{{{H},{H}}}", H, A))
    # (b) Complete graphs K_6, K_8 (H = n - 1) and disjoint union of two K_6
    for n in (6, 8):
        A = np.ones((n, n), dtype=int) - np.eye(n, dtype=int)
        graphs.append((f"K_{n}", n - 1, A))
    A2 = np.zeros((12, 12), dtype=int)
    for off in (0, 6):
        for i in range(6):
            for j in range(6):
                if i != j:
                    A2[off + i, off + j] = 1
    graphs.append(("2xK_6", 5, A2))
    # (c) Circulant H-regular graphs on N = 12, 14
    for n, shifts in [(12, [1, 3, 5]), (12, [1, 2, 4, 5]), (14, [1, 2, 5])]:
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            for s in shifts:
                A[i, (i + s) % n] = 1
                A[i, (i - s) % n] = 1
        H = int(A.sum(axis=1)[0])
        assert all(A.sum(axis=1) == H)
        graphs.append((f"Circ({n},H={H})", H, A))

    max_ratio = 0.0
    for name, H, A in graphs:
        C = A @ A
        np.fill_diagonal(C, 0)
        # Check doubly substochastic row sums = H(H-1) <= H^2
        assert np.all(C.sum(axis=1) == H * (H - 1))
        lhs = float(np.sum(C * C))
        max_M = max_disjoint_weight(C.astype(float))
        ratio = lhs / (H * H * max_M)
        assert ratio <= 3.0 + 1e-12, f"Splitting bound > 3 on {name}: {ratio}"
        max_ratio = max(max_ratio, ratio)

    print(
        f"[PASS] Bipartite trace-transfer 3-matching split & ratio <= 3 verified "
        f"(200 partial perms + {len(graphs)} regular hosts; max ratio = {max_ratio:.6f} <= 3.0)."
    )


if __name__ == "__main__":
    verify_cll_and_identity_extension()
    verify_two_coloring_random_masked_hosts()
    verify_two_end_exchangeability()
    verify_bipartite_trace_transfer()
    print("ALL SECTION 2 CHECKS PASSED.")
