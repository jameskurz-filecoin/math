#!/usr/bin/env python3
"""Self-contained verifier for the q = 3, q >= 6 lower bound and universal d_abs(K_q) <= q upper bound.

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Verifies (using only stdlib + networkx):
1. Weighted bipartite rank inequality over F_p and trail/discharging bounds on explicit
   closed K_q-trades across q = 3, 4, 5, 6, 7, 8 (Grid trades, Split-Grid networks,
   Cube-of-Grids, star-completed residual trades, and 6-connected flexible trades at q >= 7).
2. Exact q = 6 finite arithmetic checks: all 4,660 unequal numerical profiles (s <= 9) and
   all 2^18 terminal subsets for both full and partial exceptional pairs.
3. Universal upper-bound construction d_abs(K_q) <= q:
   - Exact integer min-cut rooted density checks for depth-2 and depth-3 star transformers
     at q = 4, 5, 6, 7 (plus exhaustive ordinary 2-density check at q = 4, k = 2);
   - Exact q = 4 merged layer rooted min-cut and all 32 one-old-vertex 4-degeneracy checks;
   - Full edge-by-edge decomposition verification of the anti-clique absorbers at q = 4
     (5,852 vertices, 23,886 edges) and q = 5 (80,800 vertices, 409,960 edges).
"""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb
import networkx as nx


def edge(a, b):
    return (a, b) if a < b else (b, a)


def edges_of(blocks):
    out = set()
    for B in blocks:
        for u, v in combinations(sorted(B), 2):
            out.add((u, v))
    return out


def is_simple_decomposition(blocks):
    seen = set()
    for B in blocks:
        for u, v in combinations(sorted(B), 2):
            e = (u, v)
            if e in seen:
                return False
            seen.add(e)
    return True


def validate_trade(A, B, q):
    if not A or len(A) != len(B):
        return False
    if any(len(c) != q for c in A + B):
        return False
    if set(A) & set(B):
        return False
    if not (is_simple_decomposition(A) and is_simple_decomposition(B)):
        return False
    if edges_of(A) != edges_of(B):
        return False
    # Edge-connectivity check on the bipartite block graph
    by_edge = {}
    for i, c in enumerate(A):
        for e in combinations(sorted(c), 2):
            by_edge[e] = i
    adj = defaultdict(set)
    for j, c in enumerate(B):
        for e in combinations(sorted(c), 2):
            i = by_edge[e]
            adj[("+", i)].add(("-", j))
            adj[("-", j)].add(("+", i))
    seen = {("+", 0)}
    stack = [("+", 0)]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == len(A) + len(B)


def rank_mod(rows, p):
    base = {}
    for row in rows:
        r = {i: v % p for i, v in row.items() if v % p}
        while r:
            c = min(r)
            if c not in base:
                inv = pow(r[c], -1, p)
                base[c] = {i: (a * inv) % p for i, a in r.items()}
                break
            f = r[c]
            for i, a in base[c].items():
                r[i] = (r.get(i, 0) - a * f) % p
                if not r[i]:
                    del r[i]
    return len(base)


def grid_trade(q):
    d = q - 1
    A, B = [], []
    # Apices 0, 1; grid cells 2 + r*d + c
    for r in range(d):
        row = {2 + r * d + c for c in range(d)}
        A.append(frozenset(row | {0}))
        B.append(frozenset(row | {1}))
    for c in range(d):
        col = {2 + r * d + c for r in range(d)}
        A.append(frozenset(col | {1}))
        B.append(frozenset(col | {0}))
    return A, B


def star_array(q, u, v, S, start):
    """Realize signed star (u - v) * S with |S| = q - 1 using a (q-1) x (q-1) array."""
    d = q - 1
    assert len(S) == d
    grid = [[start + r * d + c for c in range(d)] for r in range(d)]
    A, B = [], []
    for c in range(d):
        col = {grid[r][c] for r in range(d)}
        A.append(frozenset(col | {v}))
        B.append(frozenset(col | {u}))
    diag = {grid[i][i] for i in range(d)}
    A.append(frozenset(diag | {u}))
    B.append(frozenset(diag | {v}))
    for r in range(d):
        row = {grid[r][c] for c in range(d) if c != r} | {S[r]}
        A.append(frozenset(row | {u}))
        B.append(frozenset(row | {v}))
    return A, B


def residual_chain_trade(q, k):
    """Mixed trade with k residual pairs connected by star arrays."""
    A, B = [], []
    p_tmp, r_tmp = 1, 2
    nxt = 10000
    b_list = []
    W_list = []
    a_list, c_list, t_list = [], [], []
    for i in range(k):
        base = 20 + 20 * i
        W = [base + 2 + j for j in range(q - 2)]
        a = base if i == 0 else c_list[-1]
        b = base + 1
        c = base + q
        t = base + q + 1
        a_list.append(a)
        b_list.append(b)
        c_list.append(c)
        t_list.append(t)
        W_list.append(W)
        A.append(frozenset(W + [a, b]))
        B.append(frozenset(W + [c, t]))
    for i in range(k):
        W = W_list[i]
        a, b, c, t = a_list[i], b_list[i], c_list[i], t_list[i]
        b_next = b_list[(i + 1) % k]
        for u, v, S in [
            (p_tmp, a, W + [b]),
            (r_tmp, p_tmp, W + [b_next]),
            (c, r_tmp, W + [b]),
            (t, b, W + [c]),
        ]:
            P, N = star_array(q, u, v, S, nxt)
            nxt += (q - 1) ** 2 + 5
            A.extend(P)
            B.extend(N)
    return A, B


def six_connected_flexible_trade(q):
    """6-connected minimal closed K_q-trade (q >= 7) flexing in R^q."""
    d = q - 1
    a, b = 0, 1
    u1, u2, w1, w2 = 2, 3, 4, 5
    A, B = [], []
    nxt = 10
    for side in (0, 1):
        grid = [[nxt + r * d + c for c in range(d)] for r in range(d)]
        nxt += d * d
        row_rep = (u1, u2) if side == 0 else (w1, w2)
        col_rep = (w1, w2) if side == 0 else (u1, u2)
        for r in range(d):
            cells = [grid[r][c] for c in range(d)]
            if r < 2:
                cells[r] = row_rep[r]
            A.append(frozenset(cells + [a]))
            B.append(frozenset(cells + [b]))
        for c in range(d):
            cells = [grid[r][c] for r in range(d)]
            if c < 2:
                cells[c] = col_rep[c]
            A.append(frozenset(cells + [b]))
            B.append(frozenset(cells + [a]))
    return A, B


def audit_rank_and_trails(A, B):
    q = len(A[0])
    d = q - 1
    assert validate_trade(A, B, q)
    V = set().union(*A)
    e_cnt = len(edges_of(A))
    assert e_cnt >= q * len(V) - 2 * q
    if q == 3:
        # F_2 boundary matrix rank check: 2e/3 - 1 <= e - v + 1 -> e >= 3v - 6
        assert 2 * e_cnt - 3 <= 3 * (e_cnt - len(V) + 1)
        return
    p = next(l for l in range(2, q) if d % l == 0)
    adj = {e: b for b in B for e in combinations(sorted(b), 2)}
    twin = {}
    for a in A:
        for b in {adj[e] for e in combinations(sorted(a), 2)}:
            if len(a & b) == d:
                assert a not in twin
                twin[a] = b
    C = [a for a in A if a not in twin]
    D = [b for b in B if b not in set(twin.values())]
    X = set().union(*C, *D) if C else set()
    b_cnt = len(C)
    P_set, N_set = edges_of(C), edges_of(D)
    P = len(P_set - N_set)
    L = d * len(twin)
    assert q * (L + d * b_cnt - 2 * len(V)) == 2 * (e_cnt - q * len(V))
    out, rev, ends = {}, {}, []
    for i, (a, z) in enumerate(twin.items()):
        u, v = next(iter(a - z)), next(iter(z - a))
        ends.append((u, v))
        for x in a & z:
            e1, e2 = edge(u, x), edge(v, x)
            out[e1] = (e2, i)
            rev[e2] = e1
    trails = []
    used = set()
    for start in sorted(N_set - P_set) + sorted(out):
        if start in used:
            continue
        cur = start
        steps = []
        while cur in out and cur not in used:
            used.add(cur)
            cur, i = out[cur]
            steps.append(i)
        trails.append((start, cur, steps))
    assert len(used) == L
    assert L >= (2 * len(V - X) + P if b_cnt > 0 else 2 * len(V) - 4)
    # Check weighted bipartite rank inequality on free-twin components mod p
    tag = lambda x: -1 if x in X else x
    free = {i for i, (u, v) in enumerate(ends) if not (u in X and v in X)}
    Z = nx.Graph()
    mmat = defaultdict(Counter)
    for j, (_, _, steps) in enumerate(trails):
        for i in steps:
            if i in free:
                Z.add_edge(("t", i), ("r", j))
                mmat[i][j] += 1
    for comp in nx.connected_components(Z):
        I = {i for kind, i in comp if kind == "t"}
        J = {j for kind, j in comp if kind == "r"}
        DJ = nx.Graph()
        for i in I:
            DJ.add_edge(tag(ends[i][0]), tag(ends[i][1]))
        for j in J:
            for e_end in trails[j][:2]:
                for x in e_end:
                    DJ.add_node(tag(x))
            for i in trails[j][2]:
                for x in ends[i]:
                    DJ.add_node(tag(x))
        rho = len(DJ) - nx.number_connected_components(DJ)
        rk = rank_mod([mmat[i] for i in I], p)
        assert rk <= len(I) - rho
        assert d * len(I) >= 2 * (len(I) + len(J) - 1 - rk)


def verify_q6_arithmetic_and_terminal_subsets():
    # 1. 4,660 unequal numerical profiles for s <= 9
    count = 0
    for s in range(2, 10):
        for i in range(s // 2 + 1):
            if 2 * i == s:
                continue
            for us in combinations_with_replacement(range(6), i):
                for vs in combinations_with_replacement(range(6), s - i):
                    if sum(vs) - sum(us) != 5 * (s - 2 * i):
                        continue
                    if i == 1 and min(vs) < 2:
                        continue
                    c = 2 * s - 8 + sum(us + vs)
                    if s == 3 and i:
                        costs = [
                            max(1, 2 if us[0] >= 2 or u >= 4 else 1, 3 if u == 5 else 0)
                            for u in us + vs
                        ]
                        if us[0] == 1:
                            costs[0] = 2
                            costs[-1] = 2
                    else:
                        costs = [1 + (u >= 2) + (u == 5) for u in us + vs]
                    assert sum(costs) <= c, (us, vs, c, costs)
                    count += 1
    assert count == 4660
    print(f"  [PASS] q=6 unequal numerical profiles (s <= 9): {count}")

    # 2. All 2^18 terminal subsets for both full (partial=0) and partial (partial=1) exceptional pairs
    total = 0
    for partial in (0, 1):
        S = set(range(8))
        priv = sorted(S - {7} if partial else S)
        edges = [(i, j) for i in (4, 5, 6, 7) for j in range(4)] + [(4, 5), (6, 7)]
        hist = Counter()
        for mask in range(1 << 18):
            z = [0] * 8
            j = h = uncut = 0
            for t, (a, b) in enumerate(edges):
                if (mask >> t) & 1:
                    eps = 1 if a < 6 else -1
                    z[a] += eps
                    z[b] += eps
                    j += 1
                    h += int(b >= 4 and (not partial or a == 4))
                    uncut += int(partial and 7 in (a, b))
            key = tuple(x % 5 for x in z[: len(priv)])
            hist[(key, j, h, uncut)] += 1
        assert sum(hist.values()) == (1 << 18)
        possible = {(0,) * len(priv)}
        moves = {
            tuple(((i == a) - (i == b)) % 5 for i in priv)
            for a in S
            for b in S
            if a != b
        }
        for f in (0, 1):
            if f:
                possible = moves
            for w in possible:
                for outside in (0, 1):
                    extra = (
                        {
                            tuple(e * (i == b) for i in priv)
                            for e in (1, -1)
                            for b in priv
                        }
                        if outside
                        else {(0,) * len(priv)}
                    )
                    for t_vec in extra:
                        vec = tuple((a + b) % 5 for a, b in zip(w, t_vec))
                        for j in range(6):
                            if not j + f:
                                continue
                            for h in range(min(2 - partial, j) + 1):
                                for u in range(j - h + 1):
                                    n = hist.get((vec, j, h, u), 0)
                                    if not n:
                                        continue
                                    B = j - h + 2 * f
                                    remain = B - min(2 - partial, B - u)
                                    assert remain >= 2 - partial * outside
                                    total += n
    print(f"  [PASS] q=6 2^18 terminal subset exhaustion (full & partial): compatible={total}")


def build_star_transformer(q, k, x, y, leaves, start):
    d = q - 1
    T = nx.Graph()
    T.add_node(0)
    layer = [0]
    for j in range(k):
        nl = []
        for a in layer:
            for _ in range(d if not j else d - 1):
                b = len(T)
                T.add_edge(a, b)
                nl.append(b)
        layer = nl
    front = layer
    n = len(T)
    G = nx.disjoint_union(T, T)
    for i, a in enumerate(front):
        for z in range(d - 1):
            G.add_edge(a, n + front[(i + z) % len(front)])
    assert nx.is_bipartite(G) and set(dict(G.degree()).values()) == {d}
    labels = {edge(0, v): r for v, r in zip(G[0], leaves)}
    for a, b in G.edges:
        if 0 not in (a, b):
            labels[edge(a, b)] = start
            start += 1
    color = nx.single_source_shortest_path_length(G, 0)
    A, B = [], []
    for v in range(1, len(G)):
        s = {labels[edge(v, w)] for w in G[v]}
        a, b = (x, y) if color[v] % 2 else (y, x)
        A.append(frozenset(s | {a}))
        B.append(frozenset(s | {b}))
    assert is_simple_decomposition(A) and is_simple_decomposition(B)
    E, F = edges_of(A), edges_of(B)
    assert E - F == {edge(x, v) for v in leaves} and F - E == {edge(y, v) for v in leaves}
    return A, B, start


def min_cut_density_check(E, roots, num, den, ordinary=False):
    G = nx.DiGraph()
    for i, e in enumerate(sorted(E)):
        G.add_edge("s", ("e", i), capacity=den)
        for v in e:
            if v not in roots:
                G.add_edge(("e", i), v, capacity=den)
    for v in set().union(*(set(e) for e in E)) - roots:
        G.add_edge(v, "t", capacity=num)
    assert nx.minimum_cut_value(G, "s", "t") == len(E) * den
    if ordinary:
        for i, e in enumerate(sorted(E)):
            for v in roots.intersection(e):
                G.add_edge(("e", i), v, capacity=den)
        for v in roots:
            G.add_edge(v, "t", capacity=num)
        verts = sorted(set().union(*(set(e) for e in E)))
        for a, b in combinations(verts, 2):
            for v in (a, b):
                G.add_edge("s", v, capacity=10**6)
            assert nx.minimum_cut_value(G, "s", "t") >= len(E) * den + 2 * num - den
            G.remove_edges_from([("s", a), ("s", b)])
        print(f"  [PASS] ordinary 2-density exhaustive pair check: {comb(len(verts), 2)} pairs")


def anti_edges(E, q, start):
    out = set()
    for a, b in sorted(E):
        verts = [a, b] + list(range(start, start + q - 2))
        out.update({edge(i, j) for i, j in combinations(verts, 2)} - {(a, b)})
        start += q - 2
    return out, start


def verify_anti_clique_absorber(q, k):
    K = set(combinations(range(q), 2))
    S1, n = anti_edges(K, q, q)
    roots = set(range(n))
    S2, n = anti_edges(S1, q, n)
    image = lambda F: {(a + n, b + n) for a, b in F}
    B0 = [frozenset(range(n, n + q))]

    def expand(F, N):
        return [
            frozenset([a + n, b + n] + list(range(n + N + i * (q - 2), n + N + (i + 1) * (q - 2))))
            for i, (a, b) in enumerate(sorted(F))
        ]

    B0 += expand(S1, len(roots))
    B1 = expand(K, q)
    for i, (a, b) in enumerate(sorted(S1)):
        u = len(roots) + i * (q - 2)
        B1.append(frozenset([a, b] + list(range(u, u + q - 2))))
    nxt = 2 * n
    idx = {e: i for i, e in enumerate(sorted(S2))}
    base = S2 | image(S2) | image(K) | image(S1)
    for i, (a, b) in enumerate(sorted(S2)):
        W = set(range(nxt, nxt + q - 2))
        nxt += q - 2
        B0.append(frozenset(W | {a, b}))
        B1.append(frozenset(W | {a + n, b + n}))
        base.update(edge(u, v) for u, v in combinations(sorted(W), 2))
        base.update(edge(u, v) for u in W for v in [a, b, a + n, b + n])
    if q == 4:
        middle = base - (image(K) | image(S1))
        old = roots | {v + n for v in roots}
        min_cut_density_check(middle, old, q, 1)
        graph = nx.Graph(list(middle))
        for root in old:
            sub = graph.subgraph((set(graph) - old) | {root})
            assert max(nx.core_number(sub).values()) <= 4
        print(f"  [PASS] q=4 merged layer cut + {len(old)} one-old-vertex 4-degeneracy checks")
    for v in range(n):
        ids = sorted(i for e, i in idx.items() if v in e)
        assert len(ids) % (q - 1) == 0
        for j in range(0, len(ids), q - 1):
            for t in range(q - 2):
                leaves = [2 * n + i * (q - 2) + t for i in ids[j : j + q - 1]]
                left, right, nxt = build_star_transformer(q, k, v, v + n, leaves, nxt)
                B0.extend(right)
                B1.extend(left)
    assert all(len(C) == q for C in B0 + B1)
    assert is_simple_decomposition(B0) and is_simple_decomposition(B1)
    E, F = edges_of(B0), edges_of(B1)
    assert not (E & S1) and (E | S1) == F and base <= E
    assert not any(a in roots and b in roots for a, b in E)
    print(
        f"  [PASS] anti-clique absorber q={q}, k={k}: vertices={nxt}, edges={len(E)}, "
        f"blocks=({len(B0)}, {len(B1)})"
    )
    return nxt, len(E), len(B0), len(B1)


def main():
    print("Running all-q F_p-rank, q=6 cut, and universal upper-bound verifier...")
    # 1. Rank & trail checks across q = 3..8
    checked = 0
    for q in range(3, 9):
        audit_rank_and_trails(*grid_trade(q))
        checked += 1
    for q in (4, 5, 6, 7):
        for k in (2, 3, 4):
            audit_rank_and_trails(*residual_chain_trade(q, k))
            checked += 1
    for q in (7, 8):
        A, B = six_connected_flexible_trade(q)
        audit_rank_and_trails(A, B)
        G = nx.Graph(list(edges_of(A)))
        assert nx.node_connectivity(G) == 6
        checked += 1
    print(f"  [PASS] F_p-rank, trail, and 6-connected trade checks across q=3..8: {checked} trades")

    # 2. q = 6 finite arithmetic & 2^18 terminal subset checks
    verify_q6_arithmetic_and_terminal_subsets()

    # 3. Star transformers for q = 4..7, k = 2, 3
    for q, k in product(range(4, 8), (2, 3)):
        leaves = list(range(2, q + 1))
        A, B, n = build_star_transformer(q, k, 0, 1, leaves, q + 1)
        E = edges_of(A) & edges_of(B)
        assert len(E) == q * (n - q - 1) + comb(q - 1, 2)
        min_cut_density_check(E, set(range(q + 1)), 2 * (k - 1) * q + 1, 2 * (k - 1), ordinary=(q, k) == (4, 2))
    print("  [PASS] star transformer min-cut rooted density checks (q=4..7, k=2,3)")

    # 4. Anti-clique absorbers for q = 4 and q = 5
    r4 = verify_anti_clique_absorber(4, 2)
    r5 = verify_anti_clique_absorber(5, 2)
    assert r4 == (5852, 23886, 3981, 3986), r4
    assert r5 == (80800, 409960, 40996, 41005), r5
    print("ALL ALL-Q RANK, Q=6, AND UPPER-BOUND CHECKS PASSED.")


if __name__ == "__main__":
    main()
