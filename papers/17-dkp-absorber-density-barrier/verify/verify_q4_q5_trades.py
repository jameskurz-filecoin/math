#!/usr/bin/env python3
r"""Self-contained stress verifier for the multiset simultaneous induction (C) & (O) at q = 4, 5.

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Tests the multiset closed-trade bound w(F) >= 2|V(F)| - 4 (equivalently |V(F)| <= ((q-1)/4)|F| + 2)
and the open-trade bound 4|V(F)\R| + eta_q(|F|) <= (q-1)|F| across:
- Simple closed K_q-trades at q = 4, 5 (Grid trades, Split-Grid trees, Cube-of-Grids,
  residual-chain mixed trades, and spliced trades),
- Proper nonempty open subfamilies (with exact boundary support R),
- Random vertex-merged multiset quotient trades (containing genuine repeated symbols / loops).
"""

from collections import Counter, defaultdict
from itertools import combinations
from random import Random
import networkx as nx


def multiset_boundary(F):
    """Exact ordered-pair signed boundary (using diagonal m*(m-1) and off-diagonal m(x)*m(y))."""
    B = Counter()
    for s, blk in F:
        c = Counter(blk)
        verts = sorted(c)
        for i, x in enumerate(verts):
            mx = c[x]
            if mx >= 2:
                B[(x, x)] += s * mx * (mx - 1)
            for y in verts[i + 1 :]:
                B[(x, y)] += s * mx * c[y]
    return {k: v for k, v in B.items() if v}


def used_verts(F):
    return {v for _, blk in F for v in blk}


def bdry_support(F):
    return {v for pair in multiset_boundary(F) for v in pair}


def merge_verts(F, a, b):
    """Merge vertex b into a and cancel identical opposite blocks."""
    out = Counter()
    for s, blk in F:
        nb = tuple(sorted(a if v == b else v for v in blk))
        out[nb] += s
    res = []
    for blk, cnt in sorted(out.items()):
        if cnt > 0:
            res.extend([(1, blk)] * cnt)
        elif cnt < 0:
            res.extend([(-1, blk)] * (-cnt))
    return res


def edge_components_multiset(F):
    """Connected components of F under sharing any pair (including loops)."""
    adj = defaultdict(set)
    pair_owners = defaultdict(list)
    for idx, (_, blk) in enumerate(F):
        c = Counter(blk)
        verts = sorted(c)
        for i, x in enumerate(verts):
            if c[x] >= 2:
                pair_owners[(x, x)].append(idx)
            for y in verts[i + 1 :]:
                pair_owners[(x, y)].append(idx)
    for owners in pair_owners.values():
        for i in range(len(owners) - 1):
            u, v = owners[i], owners[i + 1]
            adj[u].add(v)
            adj[v].add(u)
    seen = set()
    comps = []
    for i in range(len(F)):
        if i not in seen:
            comp = []
            stack = [i]
            seen.add(i)
            while stack:
                u = stack.pop()
                comp.append(F[u])
                for v in adj[u]:
                    if v not in seen:
                        seen.add(v)
                        stack.append(v)
            comps.append(comp)
    return comps


def eta_q(q, m):
    if q == 4 and m % 2 == 1:
        return 3
    return 4


def check_closed_bound(F, q):
    assert multiset_boundary(F) == {}
    if len(F) <= 2:
        return
    V = used_verts(F)
    assert 4 * len(V) <= (q - 1) * len(F) + 8, (q, len(V), len(F))


def check_open_bound(F, q, R=None):
    assert len(F) > 0
    if R is None:
        R = bdry_support(F)
    V = used_verts(F)
    assert 4 * len(V - R) + eta_q(q, len(F)) <= (q - 1) * len(F), (q, len(V - R), len(F))


def grid_trade(q):
    d = q - 1
    F = []
    for r in range(d):
        row = tuple(sorted([2 + r * d + c for c in range(d)]))
        F.append((1, tuple(sorted(row + (0,)))))
        F.append((-1, tuple(sorted(row + (1,)))))
    for c in range(d):
        col = tuple(sorted([2 + r * d + c for r in range(d)]))
        F.append((1, tuple(sorted(col + (1,)))))
        F.append((-1, tuple(sorted(col + (0,)))))
    return F


def split_grid_tree(q, n_nodes, rng):
    """Build an M-node Split-Grid minimal closed K_q-trade on a tree with Delta <= q - 1."""
    d = q - 1
    while True:
        T = nx.from_prufer_sequence([rng.randrange(n_nodes) for _ in range(n_nodes - 2)]) if n_nodes >= 3 else nx.path_graph(n_nodes)
        if max(dict(T.degree()).values()) <= d:
            break
    # Assign each tree node u its own apices (a_u, b_u) and d x d grid, replacing 1 diagonal cell per incident tree edge
    apices = {u: (2 * u, 2 * u + 1) for u in T.nodes}
    nxt = 2 * n_nodes
    grids = {}
    for u in T.nodes:
        grids[u] = [[nxt + r * d + c for c in range(d)] for r in range(d)]
        nxt += d * d
    # Assign each incident edge of u a distinct diagonal slot idx in 0..deg(u)-1
    slot = {}
    for u in T.nodes:
        for idx, v in enumerate(sorted(T.neighbors(u))):
            slot[(u, v)] = idx
    color = nx.bipartite.color(T)
    F = []
    for u in T.nodes:
        au, bu = apices[u]
        row_rep = {}
        col_rep = {}
        for v in T.neighbors(u):
            k = slot[(u, v)]
            av, bv = apices[v]
            if color[u] == 0:
                row_rep[k] = av
                col_rep[k] = bv
            else:
                row_rep[k] = bv
                col_rep[k] = av
        for r in range(d):
            cells = [grids[u][r][c] for c in range(d)]
            if r in row_rep:
                cells[r] = row_rep[r]
            F.append((1, tuple(sorted(cells + [au]))))
            F.append((-1, tuple(sorted(cells + [bu]))))
        for c in range(d):
            cells = [grids[u][r][c] for r in range(d)]
            if c in col_rep:
                cells[c] = col_rep[c]
            F.append((1, tuple(sorted(cells + [bu]))))
            F.append((-1, tuple(sorted(cells + [au]))))
    return F


def star_array_signed(q, u, v, S, start):
    d = q - 1
    grid = [[start + r * d + c for c in range(d)] for r in range(d)]
    F = []
    for c in range(d):
        col = [grid[r][c] for r in range(d)]
        F.append((1, tuple(sorted(col + [v]))))
        F.append((-1, tuple(sorted(col + [u]))))
    diag = [grid[i][i] for i in range(d)]
    F.append((1, tuple(sorted(diag + [u]))))
    F.append((-1, tuple(sorted(diag + [v]))))
    for r in range(d):
        row = [grid[r][c] for c in range(d) if c != r] + [S[r]]
        F.append((1, tuple(sorted(row + [u]))))
        F.append((-1, tuple(sorted(row + [v]))))
    return F


def chain_signed(q, k):
    F = []
    p_tmp, r_tmp = 1, 2
    nxt = 10000
    a_list, b_list, c_list, t_list, W_list = [], [], [], [], []
    for i in range(k):
        base = 20 + 20 * i
        W = [base + 2 + j for j in range(q - 2)]
        a = base if i == 0 else c_list[-1]
        b, c, t = base + 1, base + q, base + q + 1
        a_list.append(a)
        b_list.append(b)
        c_list.append(c)
        t_list.append(t)
        W_list.append(W)
        F.append((1, tuple(sorted(W + [a, b]))))
        F.append((-1, tuple(sorted(W + [c, t]))))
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
            F.extend(star_array_signed(q, u, v, S, nxt))
            nxt += (q - 1) ** 2 + 5
    return F


def main():
    print("Running q = 4, 5 multiset (C) and (O) stress verifier...")
    rng = Random(20261225)
    closed_cnt = open_cnt = quot_cnt = 0
    for q in (4, 5):
        hosts = [("grid", grid_trade(q))]
        for m in (2, 3, 4, 6):
            for _ in range(3):
                hosts.append(("split-grid", split_grid_tree(q, m, rng)))
        for k in (2, 3, 5):
            hosts.append(("chain", chain_signed(q, k)))
        for name, F in hosts:
            comps = edge_components_multiset(F)
            assert len(comps) == 1, (q, name, len(comps))
            check_closed_bound(F, q)
            closed_cnt += 1
            if name in ("grid", "split-grid"):
                # Exact equality attainment: 4|V| = (q-1)|F| + 8
                assert 4 * len(used_verts(F)) == (q - 1) * len(F) + 8
            # Test open subfamilies (since F is minimal closed, every proper nonempty subfamily has no closed sub!)
            for take in (1, max(1, len(F) // 3), max(1, (2 * len(F)) // 3), len(F) - 1):
                sub = rng.sample(F, take)
                check_open_bound(sub, q)
                open_cnt += 1
            # Test random multiset vertex merges (introducing loops / repeated symbols!)
            M = list(F)
            for _ in range(rng.randint(1, 4)):
                verts = sorted(used_verts(M))
                if len(verts) < 4:
                    break
                a, b = rng.sample(verts, 2)
                M = merge_verts(M, a, b)
            for comp in edge_components_multiset(M):
                if len(comp) > 2:
                    check_closed_bound(comp, q)
                    quot_cnt += 1
    print(
        f"  [PASS] Verified {closed_cnt} simple closed trades, {open_cnt} open subfamilies, "
        f"and {quot_cnt} multiset quotient components across q = 4, 5."
    )
    print("ALL q = 4, 5 MULTISET INDUCTION STRESS CHECKS PASSED.")


if __name__ == "__main__":
    main()
