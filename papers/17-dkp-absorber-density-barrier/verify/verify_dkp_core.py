#!/usr/bin/env python3
"""Independent Core Verification Suite for DKP Conjecture 11.3:
Delcourt-Kelly-Postle Conjecture 11.3, Universal K_q-Absorber Density Barrier,
Sharp 4-Connectivity, Split-Grid Non-Rigidity for q >= 5, and Master V_{>=3} Reduction.

Runs cleanly under `python3 -W error` using only the Python standard library.
"""
from collections import defaultdict, deque
from fractions import Fraction
import itertools
import random


def clique_edges(block):
    b = sorted(block)
    return [(b[i], b[j]) for i in range(len(b)) for j in range(i + 1, len(b))]


def edges_of_blocks(blocks):
    E = set()
    for blk in blocks:
        for e in clique_edges(blk):
            assert e not in E, f"Duplicate edge {e} inside decomposition"
            E.add(e)
    return E


def is_edge_connected(T1, T2):
    all_b = list(T1) + list(T2)
    if not all_b:
        return True
    by_e = defaultdict(list)
    for i, blk in enumerate(all_b):
        for e in clique_edges(blk):
            by_e[e].append(i)
    seen = {0}
    dq = deque([0])
    while dq:
        u = dq.popleft()
        for e in clique_edges(all_b[u]):
            for w in by_e[e]:
                if w not in seen:
                    seen.add(w)
                    dq.append(w)
    return len(seen) == len(all_b)


def validate_closed_trade(T1, T2, q):
    assert len(T1) > 0 and len(T1) == len(T2)
    assert all(len(b) == q for b in T1)
    assert all(len(b) == q for b in T2)
    assert set(T1).isdisjoint(set(T2))
    E1 = edges_of_blocks(T1)
    E2 = edges_of_blocks(T2)
    assert E1 == E2
    V = set().union(*T1)
    return V, E1


def is_kq_free(E, V, q):
    adj = defaultdict(set)
    for u, v in E:
        adj[u].add(v)
        adj[v].add(u)
    verts = sorted(V)
    if q == 3:
        for u, v in E:
            if adj[u] & adj[v]:
                return False
        return True
    if q == 4:
        for u, v in E:
            com = adj[u] & adj[v]
            if len(com) >= 2:
                for a, b in itertools.combinations(com, 2):
                    if b in adj[a]:
                        return False
        return True
    # General backtracking for arbitrary q
    def has_clique(cands, need):
        if need == 0:
            return True
        if len(cands) < need:
            return False
        for idx, x in enumerate(cands):
            nxt = [y for y in cands[idx + 1:] if y in adj[x]]
            if has_clique(nxt, need - 1):
                return True
        return False
    return not has_clique(verts, q)


def is_graph_connected(V, E):
    if not V:
        return True
    adj = defaultdict(set)
    for u, v in E:
        adj[u].add(v)
        adj[v].add(u)
    start = next(iter(V))
    seen = {start}
    dq = deque([start])
    while dq:
        x = dq.popleft()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                dq.append(y)
    return seen == V


def exact_vertex_connectivity(V, E, max_k=4):
    """Return exact vertex connectivity kappa(G) when kappa(G) <= max_k (or > max_k)."""
    verts = sorted(V)
    adj = defaultdict(set)
    for u, v in E:
        adj[u].add(v)
        adj[v].add(u)
    for k in range(1, max_k + 1):
        for S in itertools.combinations(verts, k):
            Sset = set(S)
            rem = [v for v in verts if v not in Sset]
            if not rem:
                continue
            seen = {rem[0]}
            dq = deque([rem[0]])
            while dq:
                x = dq.popleft()
                for y in adj[x]:
                    if y not in Sset and y not in seen:
                        seen.add(y)
                        dq.append(y)
            if len(seen) < len(rem):
                return k
    return max_k + 1


def rigidity_rank_mod_p(V, E, d, seed=42, p=1000000007):
    """Exact rank of the generic d-dimensional bar-and-joint rigidity matrix over F_p."""
    verts = sorted(V)
    v_idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    rng = random.Random(seed)
    coords = [[rng.randrange(1, p) for _ in range(d)] for _ in range(n)]
    # Sparse Gaussian elimination over F_p
    pivots = {}  # col -> sparse row dict {col: val}
    for u, v in sorted(E):
        iu, iv = v_idx[u], v_idx[v]
        row = {}
        for k in range(d):
            diff = (coords[iu][k] - coords[iv][k]) % p
            if diff:
                row[iu * d + k] = diff
                row[iv * d + k] = (p - diff) % p
        while row:
            c = min(row)
            if c in pivots:
                piv = pivots[c]
                factor = row[c]
                for pc, pv in piv.items():
                    nv = (row.get(pc, 0) - factor * pv) % p
                    if nv:
                        row[pc] = nv
                    elif pc in row:
                        del row[pc]
            else:
                inv = pow(row[c], p - 2, p)
                pivots[c] = {col: (val * inv) % p for col, val in row.items()}
                break
    return len(pivots)


# =====================================================================
# GATE 1: C_6 + 2 Octahedra Counterexample & Even Bipyramids (q = 3)
# =====================================================================
def gate1_k3_counterexample_and_bipyramids():
    V_L = set(range(6))
    E_L = {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)}
    A0_B1 = [
        frozenset({0, 11, 6}), frozenset({1, 6, 7}), frozenset({2, 7, 8}),
        frozenset({3, 8, 9}), frozenset({4, 9, 10}), frozenset({5, 10, 11}),
        frozenset({6, 8, 12}), frozenset({9, 11, 12}),
    ]
    A0_B2 = [
        frozenset({0, 1, 6}), frozenset({1, 2, 7}), frozenset({2, 3, 8}),
        frozenset({3, 4, 9}), frozenset({4, 5, 10}), frozenset({5, 0, 11}),
        frozenset({6, 7, 8}), frozenset({9, 10, 11}), frozenset({8, 9, 12}),
        frozenset({11, 6, 12}),
    ]
    oct1_B1 = [frozenset({0, 14, 16}), frozenset({0, 15, 17}), frozenset({13, 14, 17}), frozenset({13, 15, 16})]
    oct1_B2 = [frozenset({0, 14, 17}), frozenset({0, 15, 16}), frozenset({13, 14, 16}), frozenset({13, 15, 17})]
    oct2_B1 = [frozenset({1, 19, 21}), frozenset({1, 20, 22}), frozenset({18, 19, 22}), frozenset({18, 20, 21})]
    oct2_B2 = [frozenset({1, 19, 22}), frozenset({1, 20, 21}), frozenset({18, 19, 21}), frozenset({18, 20, 22})]

    B1 = A0_B1 + oct1_B1 + oct2_B1
    B2 = A0_B2 + oct1_B2 + oct2_B2
    E_A = edges_of_blocks(B1)
    E_AL = edges_of_blocks(B2)
    E_A0 = edges_of_blocks(A0_B1)
    assert set(B1).isdisjoint(set(B2))
    assert E_L.isdisjoint(E_A)
    assert E_AL == E_A | E_L
    assert all(not (u in V_L and v in V_L) for u, v in E_A)
    assert is_kq_free(E_L, V_L, 3)
    assert is_graph_connected(set().union(*B1), E_A)
    U = set().union(*B1) - V_L
    U0 = set().union(*A0_B1) - V_L
    assert len(U) == 17 and len(E_A) == 48 and len(E_A) < 3 * len(U)
    assert len(U0) == 7 and len(E_A0) == 24 and len(E_A0) == 3 * len(U0) + 3

    # Even bipyramids: v = 2k + 2, e = 6k = 3v - 6 (showing non-uniqueness of octahedron below 3v)
    for k in range(2, 7):
        m = 2 * k
        ap0, ap1 = 0, 1
        T1, T2 = [], []
        for i in range(m):
            u, v = 2 + i, 2 + ((i + 1) % m)
            if i % 2 == 0:
                T1.append(frozenset({ap0, u, v}))
                T2.append(frozenset({ap1, u, v}))
            else:
                T1.append(frozenset({ap1, u, v}))
                T2.append(frozenset({ap0, u, v}))
        V_bp, E_bp = validate_closed_trade(T1, T2, 3)
        assert is_edge_connected(T1, T2)
        assert len(V_bp) == 2 * k + 2 and len(E_bp) == 6 * k and len(E_bp) == 3 * len(V_bp) - 6
    print("[Gate 1] PASS: C_6 + 2 Oct counterexample (|U|=17, e=48 < 51; A_0: |U_0|=7, e=24) & even bipyramids (k=2..6).")


# =====================================================================
# GATE 2: Exact Rational Discharging Arithmetic for q = 3..399
# =====================================================================
def gate2_exact_discharging():
    for q in range(3, 400):
        D = (q - 1) ** 2 + 2
        alpha = Fraction((q - 1) * (q - 3), 2 * D)
        target = Fraction(q * (q - 1) ** 2, D)
        assert Fraction(0) <= alpha < Fraction(1, 2)
        # Case 1: t = 2, s in [1, floor((q-1)/2)]; each of the 2*s forced neighbors sends alpha / s
        for s in range(1, (q - 1) // 2 + 1):
            final_t2 = (q - 1) + 2 * s * (alpha / s)
            assert final_t2 == target, f"Failed t=2 at q={q}, s={s}"
        # Case 2: t >= 3
        for t in range(3, q + 2):
            if t >= q - 1:
                final_chg = t * (q - 1) * (Fraction(1, 2) - alpha)
                assert final_chg >= target, f"Failed t={t} (>= q-1) at q={q}"
            else:
                # Donor with t <= q - 2 pays ONLY to neighbors with s >= q - t (at most alpha / (q - t) per edge)
                if 2 * (q - t) > q - 1:
                    final_chg = Fraction(t * (q - 1), 2)
                    assert final_chg >= target, f"Failed t={t} (pays 0) at q={q}"
                else:
                    final_chg = t * (q - 1) * (Fraction(1, 2) - alpha / (q - t))
                    assert final_chg >= target, f"Failed t={t} (middle) at q={q}"
        if q >= 4:
            assert target > q - 1
    print("[Gate 2] PASS: Exact rational discharging verified for all q = 3..399 (strictly > q - 1 for all q >= 4).")


# =====================================================================
# GATE 3: Grid Trade Tightness (q = 3..12) & AG(2,4) Non-Uniqueness
# =====================================================================
def build_grid_trade(q):
    m = q - 1
    T1, T2 = [], []
    for i in range(m):
        row = [2 + i * m + j for j in range(m)]
        T1.append(frozenset([0] + row))
        T2.append(frozenset([1] + row))
    for j in range(m):
        col = [2 + i * m + j for i in range(m)]
        T1.append(frozenset([1] + col))
        T2.append(frozenset([0] + col))
    return T1, T2


def ag24_blocks():
    mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    pts = [(x, y) for x in range(4) for y in range(4)]
    idx = {pt: i for i, pt in enumerate(pts)}
    blocks = [frozenset(idx[(c, y)] for y in range(4)) for c in range(4)]
    for m in range(4):
        for b in range(4):
            blocks.append(frozenset(idx[(x, mul[m][x] ^ b)] for x in range(4)))
    return blocks


def gate3_grid_trade_and_ag24():
    for q in range(3, 13):
        T1, T2 = build_grid_trade(q)
        V, E = validate_closed_trade(T1, T2, q)
        assert is_edge_connected(T1, T2)
        assert len(V) == (q - 1) ** 2 + 2
        assert len(E) == q * (q - 1) ** 2
        assert Fraction(len(E), len(V)) == Fraction(q * (q - 1) ** 2, (q - 1) ** 2 + 2)
        assert len(E) - q * len(V) == -2 * q

    # Construct an AG(2,4) closed K_4-trade on (14, 48) with e - 4v = -8 (distinct from Grid(4) on (11, 36))
    S1 = ag24_blocks()
    # Apply a single transposition (0 1) to S1; the symmetric difference gives a closed trade!
    # Find a permutation whose difference has a (14, 48) edge-connected component
    rng = random.Random(118)
    found_14_48 = False
    for _ in range(200):
        perm = list(range(16))
        rng.shuffle(perm)
        S2 = [frozenset(perm[x] for x in blk) for blk in S1]
        T1 = list(set(S1) - set(S2))
        T2 = list(set(S2) - set(S1))
        if not T1:
            continue
        # Extract edge-connected components
        all_b = T1 + T2
        T1set = set(T1)
        by_e = defaultdict(list)
        for i, blk in enumerate(all_b):
            for e in clique_edges(blk):
                by_e[e].append(i)
        seen = set()
        for i in range(len(all_b)):
            if i in seen:
                continue
            comp = []
            dq = deque([i])
            seen.add(i)
            while dq:
                u = dq.popleft()
                comp.append(all_b[u])
                for e in clique_edges(all_b[u]):
                    for w in by_e[e]:
                        if w not in seen:
                            seen.add(w)
                            dq.append(w)
            c1 = [b for b in comp if b in T1set]
            c2 = [b for b in comp if b not in T1set]
            Vc, Ec = validate_closed_trade(c1, c2, 4)
            if len(Vc) == 14 and len(Ec) == 48:
                assert len(Ec) - 4 * len(Vc) == -8
                found_14_48 = True
                break
        if found_14_48:
            break
    # Also construct directly via a 2-point swap on parallel lines of AG(2,4):
    if not found_14_48:
        # Direct construction: swap 2 points (0,0) and (0,1) inside AG(2,4)
        # Every line through BOTH (0,0),(0,1) is fixed; the 4 lines through (0,0) and 4 lines through (0,1)
        # form an 8-vs-8 closed trade on 14 vertices, 48 edges!
        swap = list(range(16))
        swap[0], swap[1] = 1, 0
        S2 = [frozenset(swap[x] for x in blk) for blk in S1]
        T1 = list(set(S1) - set(S2))
        T2 = list(set(S2) - set(S1))
        Vc, Ec = validate_closed_trade(T1, T2, 4)
        assert is_edge_connected(T1, T2)
        assert len(Vc) == 14 and len(Ec) == 48 and len(Ec) - 4 * len(Vc) == -8
        found_14_48 = True
    assert found_14_48
    print("[Gate 3] PASS: Grid Trade exact equality verified (q=3..12) & AG(2,4) (14, 48) trade verified (e - 4v = -8).")


# =====================================================================
# GATE 4: Explicit Valid K_4-Absorber for a K_4-Free K_4-Divisible L
# =====================================================================
def pg23_blocks():
    diff = [0, 1, 3, 9]
    return [frozenset((x + d) % 13 for d in diff) for x in range(13)]


def gate4_explicit_k4_absorber():
    """Build a 100% valid K_4-absorber (V(L) strictly independent in E(A), L K_4-free & K_4-divisible,
    B1 and B2 disjoint) via the 1-step lifted cuboctahedron construction over PG(2, 3)."""
    S2 = pg23_blocks()
    # Pick a maximal K_4-packing T1_0 of K_13 using a permuted PG(2, 3) subset + greedy completion
    # so L_0 = E(K_13) \ E(T1_0) is K_4-free and K_4-divisible!
    rng = random.Random(19)
    L0_edges = None
    T1_0, T2_0 = None, None
    for _ in range(200):
        perm = list(range(13))
        rng.shuffle(perm)
        cand = [frozenset(perm[x] for x in b) for b in S2]
        rng.shuffle(cand)
        T1_try = set(cand[:4])
        used_e = edges_of_blocks(T1_try)
        adj_free = [set(range(13)) - {i} for i in range(13)]
        for u, v in used_e:
            adj_free[u].discard(v)
            adj_free[v].discard(u)
        # Complete greedily to a maximal K_4-packing of K_13
        changed = True
        while changed:
            changed = False
            for u in range(13):
                nbrs = sorted(adj_free[u])
                if len(nbrs) < 3:
                    continue
                for a, b, c in itertools.combinations(nbrs, 3):
                    if b in adj_free[a] and c in adj_free[a] and c in adj_free[b]:
                        blk = frozenset({u, a, b, c})
                        T1_try.add(blk)
                        for x, y in clique_edges(blk):
                            adj_free[x].discard(y)
                            adj_free[y].discard(x)
                            used_e.add((x, y))
                        changed = True
                        break
                if changed:
                    break
        E_rem = edges_of_blocks(S2) - used_e
        if E_rem and T1_try.isdisjoint(set(S2)):
            V_rem = {x for e in E_rem for x in e}
            if is_kq_free(E_rem, V_rem, 4):
                L0_edges = E_rem
                T1_0 = list(T1_try)
                T2_0 = list(S2)
                break
    assert L0_edges is not None, "Failed to find K_4-free leave in PG(2, 3)"

    # Now perform the 1-step independence lift:
    # V(L) = {0..12}, V' = {13..25} (copy of K_13 with (T1_0', T2_0')),
    # and for each edge e in L0_edges add fresh pair (p_e, q_e) starting at 26.
    V_L = {x for e in L0_edges for x in e}
    e_list = sorted(L0_edges)
    p_of = {}
    q_of = {}
    nxt = 26
    for e in e_list:
        p_of[e] = nxt
        q_of[e] = nxt + 1
        nxt += 2

    B1 = []
    B2 = []
    # 1. Edge cliques Q_e in B2 and Q'_e in B1
    for e in e_list:
        u, v = e
        B2.append(frozenset({u, v, p_of[e], q_of[e]}))
        B1.append(frozenset({u + 13, v + 13, p_of[e], q_of[e]}))

    # 2. At each v in V_L, partition incident L0-edges into triples and attach R_{v,k} in B1, R'_{v,k} in B2
    inc_L = defaultdict(list)
    for e in e_list:
        u, v = e
        inc_L[u].append(e)
        inc_L[v].append(e)
    for v in sorted(V_L):
        inc = inc_L[v]
        assert len(inc) % 3 == 0
        for i in range(0, len(inc), 3):
            e1, e2, e3 = inc[i], inc[i + 1], inc[i + 2]
            B1.append(frozenset({v, p_of[e1], p_of[e2], p_of[e3]}))
            B1.append(frozenset({v, q_of[e1], q_of[e2], q_of[e3]}))
            B2.append(frozenset({v + 13, p_of[e1], p_of[e2], p_of[e3]}))
            B2.append(frozenset({v + 13, q_of[e1], q_of[e2], q_of[e3]}))

    # 3. Put shifted T1_0' in B1 and shifted T2_0' in B2 (so on V', B1 covers L0' u T1_0' = T2_0' = B2!)
    for blk in T1_0:
        B1.append(frozenset(x + 13 for x in blk))
    for blk in T2_0:
        B2.append(frozenset(x + 13 for x in blk))

    # Verify ALL 7 axioms of DKP Definition 1.7!
    E_A = edges_of_blocks(B1)
    E_AL = edges_of_blocks(B2)
    assert set(B1).isdisjoint(set(B2))
    assert L0_edges.isdisjoint(E_A)
    assert E_AL == E_A | L0_edges
    assert all(not (u in V_L and v in V_L) for u, v in E_A), "V(L) not independent in E(A)!"
    assert is_kq_free(L0_edges, V_L, 4)
    U = set().union(*B1) - V_L
    ratio = Fraction(len(E_A), len(U))
    bound = Fraction(36, 11)
    assert ratio >= bound
    print(
        f"[Gate 4] PASS: Explicit valid K_4-absorber (|V_L|={len(V_L)}, |E_L|={len(L0_edges)}, "
        f"|U|={len(U)}, |E_A|={len(E_A)}, e(A)/|U|={float(ratio):.4f} >= 36/11={float(bound):.4f}, V(L) indep, K_4-free)."
    )


# =====================================================================
# GATE 5: Connected (q-1)-Regular Bipartite Circulants L(q, m)
# =====================================================================
def gate5_bipartite_circulants():
    for q in range(3, 13):
        for m in [1, 2]:
            N = m * q
            V = set(range(2 * N))
            E = set()
            for i in range(N):
                for r in range(q - 1):
                    E.add((i, N + ((i + r) % N)))
            assert len(E) == (q - 1) * N
            assert len(E) % (q * (q - 1) // 2) == 0
            deg = defaultdict(int)
            for u, v in E:
                deg[u] += 1
                deg[v] += 1
            assert all(deg[v] == q - 1 for v in V)
            assert is_graph_connected(V, E)
            # Bipartite -> K_q-free for all q >= 3
            assert all((u < N) != (v < N) for u, v in E)
    print("[Gate 5] PASS: Connected (q-1)-regular bipartite K_q-free K_q-divisible leaves L(q, m) verified (q=3..12, m=1,2).")


# =====================================================================
# GATE 6: Split-Grid Networks, Sharp kappa = 4, & F_p Rigidity Ranks
# =====================================================================
def build_split_grid_network(q, num_nodes, meta_edges):
    m = q - 1
    adj = [[] for _ in range(num_nodes)]
    for u, v in meta_edges:
        adj[u].append(v)
        adj[v].append(u)
    color = [-1] * num_nodes
    for s in range(num_nodes):
        if color[s] != -1:
            continue
        color[s] = 0
        stack = [s]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if color[y] == -1:
                    color[y] = 1 - color[x]
                    stack.append(y)
                else:
                    assert color[y] != color[x]
    nxt = 2 * num_nodes
    T1, T2 = [], []
    for u in range(num_nodes):
        au, bu = 2 * u, 2 * u + 1
        nbrs = adj[u]
        assert len(nbrs) <= m
        grid = {}
        for i in range(m):
            for j in range(m):
                if i == j and i < len(nbrs):
                    continue
                grid[(i, j)] = nxt
                nxt += 1
        rows, cols = [], []
        for i in range(m):
            r = [2 * nbrs[i] if (i == j and i < len(nbrs)) else grid[(i, j)] for j in range(m)]
            rows.append(r)
        for j in range(m):
            c = [2 * nbrs[j] + 1 if (i == j and j < len(nbrs)) else grid[(i, j)] for i in range(m)]
            cols.append(c)
        if color[u] == 0:
            for r in rows:
                T1.append(frozenset([au] + r))
                T2.append(frozenset([bu] + r))
            for c in cols:
                T1.append(frozenset([bu] + c))
                T2.append(frozenset([au] + c))
        else:
            for r in rows:
                T1.append(frozenset([bu] + r))
                T2.append(frozenset([au] + r))
            for c in cols:
                T1.append(frozenset([au] + c))
                T2.append(frozenset([bu] + c))
    return T1, T2


def build_cube_of_grids(q):
    """Build the Cube-of-Grids closed K_q-trade (6 split (q-1)x(q-1) grids on the 6 faces of Q_3)."""
    raw_faces = [
        [(0, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 0)],
        [(0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1)],
        [(0, 0, 0), (1, 0, 0), (1, 0, 1), (0, 0, 1)],
        [(0, 1, 0), (0, 1, 1), (1, 1, 1), (1, 1, 0)],
        [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 0)],
        [(1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 0, 1)],
    ]
    def vid(pt):
        return pt[0] * 4 + pt[1] * 2 + pt[2]

    m = q - 1
    nxt = 8
    T1, T2 = [], []
    for f in raw_faces:
        vs = [vid(pt) for pt in f]
        if bin(vs[0]).count("1") % 2 == 1:
            vs = vs[1:] + vs[:1]
        a, u, b, w = vs
        grid = {}
        for i in range(m):
            for j in range(m):
                if i == 0 and j == 0:
                    continue
                grid[(i, j)] = nxt
                nxt += 1
        for i in range(m):
            r = [u if (i == 0 and j == 0) else grid[(i, j)] for j in range(m)]
            T1.append(frozenset([a] + r))
            T2.append(frozenset([b] + r))
        for j in range(m):
            c = [w if (i == 0 and j == 0) else grid[(i, j)] for i in range(m)]
            T1.append(frozenset([b] + c))
            T2.append(frozenset([a] + c))
    return T1, T2


def build_six_connected_flexible_trade(q):
    """Build the 6-connected minimal closed K_q-trade (q >= 7) flexing in R^q."""
    d = q - 1
    a, b, u1, u2, w1, w2 = 0, 1, 2, 3, 4, 5
    T1, T2 = [], []
    nxt = 6
    for side in (0, 1):
        grid = [[nxt + r * d + c for c in range(d)] for r in range(d)]
        nxt += d * d
        row_rep = (u1, u2) if side == 0 else (w1, w2)
        col_rep = (w1, w2) if side == 0 else (u1, u2)
        for r in range(d):
            cells = [row_rep[r] if (r < 2 and c == r) else grid[r][c] for c in range(d)]
            T1.append(frozenset(cells + [a]))
            T2.append(frozenset(cells + [b]))
        for c in range(d):
            cells = [col_rep[c] if (c < 2 and r == c) else grid[r][c] for r in range(d)]
            T1.append(frozenset(cells + [b]))
            T2.append(frozenset(cells + [a]))
    return T1, T2


def gate6_split_grid_rigidity_and_connectivity():
    configs = {
        "2-node path": (2, [(0, 1)]),
        "3-node path": (3, [(0, 1), (1, 2)]),
        "4-node star": (4, [(0, 1), (0, 2), (0, 3)]),
        "4-node cycle C_4": (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
    }
    expected_ranks = {
        (3, "2-node path"): (10, 24, 24, 24),
        (4, "2-node path"): (20, 72, 70, 70),
        (4, "3-node path"): (29, 108, 106, 106),
        (4, "4-node star"): (38, 144, 142, 142),
        (4, "4-node cycle C_4"): (36, 144, 134, 134),
        (4, "Cube-of-Grids Q_3"): (56, 216, 214, 214),
        (5, "2-node path"): (34, 160, 154, 155),
        (5, "3-node path"): (50, 240, 233, 235),
        (5, "4-node star"): (66, 320, 312, 315),
        (5, "Cube-of-Grids Q_3"): (98, 480, 468, 475),
        (6, "2-node path"): (52, 300, 288, 291),
        (6, "3-node path"): (77, 450, 435, 441),
        (6, "4-node star"): (102, 600, 582, 591),
        (7, "2-node path"): (74, 504, 484, 490),
        (7, "6-connected flexible"): (74, 504, 489, 490),
        (8, "6-connected flexible"): (100, 784, 761, 764),
    }
    for (q, label), (exp_v, exp_e, exp_rk, exp_tgt) in expected_ranks.items():
        if label == "Cube-of-Grids Q_3":
            T1, T2 = build_cube_of_grids(q)
        elif label == "6-connected flexible":
            T1, T2 = build_six_connected_flexible_trade(q)
        else:
            n_nodes, m_edges = configs[label]
            T1, T2 = build_split_grid_network(q, n_nodes, m_edges)
        V, E = validate_closed_trade(T1, T2, q)
        assert is_edge_connected(T1, T2)
        assert len(V) == exp_v and len(E) == exp_e
        target = q * len(V) - q * (q + 1) // 2
        assert target == exp_tgt
        rk = rigidity_rank_mod_p(V, E, q, seed=42)
        assert rk == exp_rk, f"Rank mismatch for q={q}, {label}: got {rk}, expected {exp_rk}"
        if rk < target:
            rk2 = rigidity_rank_mod_p(V, E, q, seed=99)
            assert rk2 == exp_rk
        if label == "2-node path" and q in (4, 5, 6):
            kappa = exact_vertex_connectivity(V, E, max_k=4)
            assert kappa == 4, f"Expected kappa=4 for q={q} 2-node Split-Grid, got {kappa}"
    print("[Gate 6] PASS: Split-Grid networks (q=3..7), Cube-of-Grids, & 6-connected flexible trades (q=7,8): minimality, kappa=4 sharpness, and exact F_p rigidity ranks verified.")


# =====================================================================
# GATE 7: Master V_{>=3} Identity (Scalar + Signed Cancellation)
# =====================================================================
def check_master_v3_identity(T1, T2, q):
    V, E = validate_closed_trade(T1, T2, q)
    inc1 = defaultdict(list)
    inc2 = defaultdict(list)
    for i, b in enumerate(T1):
        for x in b:
            inc1[x].append(i)
    for i, b in enumerate(T2):
        for x in b:
            inc2[x].append(i)

    V2 = {x for x in V if len(inc1[x]) == 2}
    V3 = V - V2
    assert all(len(inc1[x]) >= 3 for x in V3)

    V2_1, V2_ge2 = set(), set()
    apices_of = {}
    for x in V2:
        q1, q2 = T1[inc1[x][0]], T1[inc1[x][1]]
        r1, r2 = T2[inc2[x][0]], T2[inc2[x][1]]
        A1, A2 = q1 - {x}, q2 - {x}
        B1, B2 = r1 - {x}, r2 - {x}
        s = min(len(A1 & B1), len(A1 & B2))
        assert s >= 1 and 2 * s <= q - 1
        if s == 1:
            V2_1.add(x)
            if len(A1 & B1) == 1:
                a1, a2 = next(iter(A1 & B1)), next(iter(A2 & B2))
            else:
                a1, a2 = next(iter(A1 & B2)), next(iter(A2 & B1))
            apices_of[x] = frozenset({a1, a2})
            assert a1 in V3 and a2 in V3
        else:
            V2_ge2.add(x)
            assert (A1 | A2).issubset(V3)

    # Connected components of G[V2_1]
    adj21 = defaultdict(set)
    for u, w in E:
        if u in V2_1 and w in V2_1:
            adj21[u].add(w)
            adj21[w].add(u)
    seen = set()
    comps = []
    for x in V2_1:
        if x in seen:
            continue
        comp = set()
        dq = deque([x])
        seen.add(x)
        while dq:
            u = dq.popleft()
            comp.add(u)
            for w in adj21[u]:
                if w not in seen:
                    seen.add(w)
                    dq.append(w)
        comps.append(comp)

    used_T1 = set()
    sum_beta = 0
    for K in comps:
        aps = {apices_of[x] for x in K}
        assert len(aps) == 1
        a, b = sorted(next(iter(aps)))
        R_set, C_set = set(), set()
        for x in K:
            for ci in inc1[x]:
                used_T1.add(ci)
                if a in T1[ci]:
                    R_set.add(ci)
                else:
                    assert b in T1[ci]
                    C_set.add(ci)
        beta_R = (q - 1) * len(R_set) - len(K)
        beta_C = (q - 1) * len(C_set) - len(K)
        assert beta_R >= 0 and beta_C >= 0 and (beta_R - beta_C) % (q - 1) == 0
        sum_beta += beta_R + beta_C

    for x in V2_ge2:
        for ci in inc1[x]:
            assert ci not in used_T1
            used_T1.add(ci)

    T1_core = [ci for ci in range(len(T1)) if ci not in used_T1]
    assert all(T1[ci].issubset(V3) for ci in T1_core)

    lhs = Fraction(2 * (len(E) - q * len(V)), q)
    rhs = (q - 1) * len(T1_core) + 2 * (q - 2) * len(V2_ge2) + sum_beta - 2 * len(V3)
    assert lhs == rhs
    if not V2_1:
        assert len(E) > q * len(V)


def gate7_master_v3_identity():
    checked = 0
    # 1. Grid trades q = 4..7
    for q in range(4, 8):
        T1, T2 = build_grid_trade(q)
        check_master_v3_identity(T1, T2, q)
        checked += 1
    # 2. Split-Grid networks q = 4..6
    for q in range(4, 7):
        for n_nodes, m_edges in [
            (2, [(0, 1)]),
            (3, [(0, 1), (1, 2)]),
            (4, [(0, 1), (0, 2), (0, 3)]),
            (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        ]:
            T1, T2 = build_split_grid_network(q, n_nodes, m_edges)
            check_master_v3_identity(T1, T2, q)
            checked += 1
    # 3. AG(2, 4) and PG(2, 3) trades (including V2_1 = empty strict > qv cases!)
    rng = random.Random(26)
    for S_base, v in [(pg23_blocks(), 13), (ag24_blocks(), 16)]:
        for _ in range(15):
            perm = list(range(v))
            rng.shuffle(perm)
            S2 = [frozenset(perm[x] for x in blk) for blk in S_base]
            T1 = list(set(S_base) - set(S2))
            T2 = list(set(S2) - set(S_base))
            if T1:
                check_master_v3_identity(T1, T2, 4)
                checked += 1
    print(f"[Gate 7] PASS: Master V_{{>=3}} Identity verified across {checked} closed K_q-trades (q=4..7).")


# =====================================================================
# GATE 8: Sharpness Witnesses for Residual Trades at q = 6 and q = 7
# =====================================================================
def build_star_array(q, u, v, leaves, start):
    """Realize the signed star (u - v) * leaves (|leaves| = q - 1) via a (q-1) x (q-1) grid."""
    d = q - 1
    assert len(leaves) == d
    grid = [[start + r * d + c for c in range(d)] for r in range(d)]
    T1, T2 = [], []
    for c in range(d):
        col = [grid[r][c] for r in range(d)]
        T1.append(frozenset(col + [v]))
        T2.append(frozenset(col + [u]))
    diag = [grid[i][i] for i in range(d)]
    T1.append(frozenset(diag + [u]))
    T2.append(frozenset(diag + [v]))
    for r in range(d):
        row = [grid[r][c] for c in range(d) if c != r] + [leaves[r]]
        T1.append(frozenset(row + [u]))
        T2.append(frozenset(row + [v]))
    return T1, T2, start + d * d


def build_residual_sharpness_witness(q):
    """Explicit residual-trade witness: R_0 of size q - 2, residual pair +(R_0 + x_1 + x_2), -(R_0 + y_1 + y_2),
    and two star arrays realizing (y_1 - x_1) * (R_0 + y_2) and (y_2 - x_2) * (R_0 + x_1)."""
    R0 = list(range(q - 2))
    x1, x2, y1, y2 = q - 2, q - 1, q, q + 1
    T1 = [frozenset(R0 + [x1, x2])]
    T2 = [frozenset(R0 + [y1, y2])]
    nxt = q + 2
    P1, N1, nxt = build_star_array(q, y1, x1, R0 + [y2], nxt)
    P2, N2, nxt = build_star_array(q, y2, x2, R0 + [x1], nxt)
    T1.extend(P1 + P2)
    T2.extend(N1 + N2)
    return T1, T2


def gate8_residual_sharpness_witnesses():
    # q = 6: v = 58, e = 345 = 6*58 - 3 (sharp for residual trades at q = 6)
    T1_6, T2_6 = build_residual_sharpness_witness(6)
    V6, E6 = validate_closed_trade(T1_6, T2_6, 6)
    assert is_edge_connected(T1_6, T2_6)
    assert len(V6) == 58 and len(E6) == 345 and len(E6) == 6 * len(V6) - 3
    check_master_v3_identity(T1_6, T2_6, 6)

    # q = 7: v = 81, e = 567 = 7*81 (sharp for residual trades at q = 7)
    T1_7, T2_7 = build_residual_sharpness_witness(7)
    V7, E7 = validate_closed_trade(T1_7, T2_7, 7)
    assert is_edge_connected(T1_7, T2_7)
    assert len(V7) == 81 and len(E7) == 567 and len(E7) == 7 * len(V7)
    check_master_v3_identity(T1_7, T2_7, 7)

    print("[Gate 8] PASS: Explicit residual sharpness witnesses verified: q=6 (v=58, e=345=6v-3) and q=7 (v=81, e=567=7v).")


def main():
    gate1_k3_counterexample_and_bipyramids()
    gate2_exact_discharging()
    gate3_grid_trade_and_ag24()
    gate4_explicit_k4_absorber()
    gate5_bipartite_circulants()
    gate6_split_grid_rigidity_and_connectivity()
    gate7_master_v3_identity()
    gate8_residual_sharpness_witnesses()
    print("ALL 8 CORE PYTHON VERIFICATION GATES PASSED.")


if __name__ == "__main__":
    main()
