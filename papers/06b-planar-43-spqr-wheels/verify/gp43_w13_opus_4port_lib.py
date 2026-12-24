#!/usr/bin/env python3
"""Wave 13A (Opus) -- core library for planar 4-port boundary-state gluing of CPC(1/3).

Setting.  G is a planar 4-regular 4-edge-connected multigraph (dual of a quadrangulation Q).  A *tour*
is a connected spanning even subgraph of G using each edge at most once (every vertex has degree 2 or 4).
CPC(1/3) <=> there is a law on tours with Pr[e in T] <= 2/3 for every edge e.

A *4-port block* B is one side of a 4-edge cut: internal multigraph on vertices 0..n-1 plus four boundary
half-edges ("ports") attached at vertices port[0..3], listed in the cyclic order in which the cut edges
cross the separating Jordan curve.  An *open tour* of B is an edge set T of internal edges plus a set U of
used ports (|U| in {2,4}) such that every vertex has degree 2 or 4 and every component of T meets a used
port.  Boundary states (index):
    0..5  two-port states {i,j} for (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)  -- one spanning component
    6     J   = all four ports in one component
    7     P1  = 01|23   (non-crossing pairing)
    8     P2  = 03|12   (non-crossing pairing)
    9     PX  = 02|13   (crossing pairing -- impossible in a planar disk; enumerated only to check)

Exact arithmetic: all certificates use fractions.Fraction.  Floating LPs (HiGHS) are used only to locate
supports; every reported number is re-derived exactly (exact simplex on a restricted column set plus an
exact reduced-cost check over ALL columns, or an exact rational primal witness).
"""
from fractions import Fraction as F
from itertools import combinations
import math
import numpy as np
from scipy.optimize import linprog

PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
PAIR_IDX = {p: i for i, p in enumerate(PAIRS)}
J, P1, P2, PX = 6, 7, 8, 9
STATE_NAMES = ['01', '02', '03', '12', '13', '23', 'J', 'P1(01|23)', 'P2(03|12)', 'PX(02|13)']
PORTSETS = [frozenset(p) for p in PAIRS] + [frozenset(range(4))]
TWO_THIRDS = F(2, 3)


def port_marginal_matrix():
    """M[i][s] = 1 if state s uses port i."""
    M = [[0] * 9 for _ in range(4)]
    for s, (a, b) in enumerate(PAIRS):
        M[a][s] = M[b][s] = 1
    for s in (J, P1, P2):
        for i in range(4):
            M[i][s] = 1
    return M


PMARG = port_marginal_matrix()


# ----------------------------------------------------------------------------------------------- blocks
class Block:
    """Internal multigraph + 4 ports in cyclic order."""

    def __init__(self, n, edges, ports, name=''):
        self.n, self.edges, self.ports, self.name = n, list(edges), list(ports), name
        assert len(self.ports) == 4
        deg = [0] * n
        for u, v in self.edges:
            assert u != v, 'loop'
            deg[u] += 1; deg[v] += 1
        for p in self.ports:
            deg[p] += 1
        assert all(d == 4 for d in deg), (name, deg)
        self._tours = None

    def closure(self):
        """Contract the outside to one vertex x = n: returns (n+1, edges, rotation-at-x as edge ids)."""
        es = list(self.edges)
        rot = []
        for p in self.ports:
            rot.append(len(es)); es.append((p, self.n))
        return self.n + 1, es, rot

    def tours(self):
        if self._tours is None:
            self._tours = enumerate_open_tours(self)
        return self._tours


def series(A, B, name=''):
    """Chain composition.  Port convention for chain blocks: [TL, TR, BR, BL] (cyclic).
    A.TR -- B.TL and A.BR -- B.BL become internal edges; result ports [A.TL, B.TR, B.BR, A.BL]."""
    off = A.n
    es = list(A.edges) + [(u + off, v + off) for u, v in B.edges]
    es += [(A.ports[1], B.ports[0] + off), (A.ports[2], B.ports[3] + off)]
    return Block(A.n + B.n, es, [A.ports[0], B.ports[1] + off, B.ports[2] + off, A.ports[3]], name)


def vertex_block():
    return Block(1, [], [0, 0, 0, 0], 'V1')


def wheel_block():
    """4-rim wheel W5 = octahedron minus a vertex: hub 4, rim 0-1-2-3-0; ports [TL=r1,TR=r2,BR=r3,BL=r0]."""
    es = [(4, i) for i in range(4)] + [(0, 1), (1, 2), (2, 3), (3, 0)]
    return Block(5, es, [1, 2, 3, 0], 'W5')


def chain(blocks, name=''):
    X = blocks[0]
    for Y in blocks[1:]:
        X = series(X, Y)
    X.name = name
    return X


def digon_path(m):
    """D_m: doubled path on m vertices (m=1: single vertex, m=2: the digon)."""
    return chain([vertex_block() for _ in range(m)], f'D{m}')


def wheel_chain(L):
    return chain([wheel_block() for _ in range(L)], f'Wchain{L}')


def block_from_graph(n, edges, rot_x, x, name=''):
    """Delete vertex x from graph (n, edges); rot_x = edge ids at x in planar cyclic order."""
    keep = [v for v in range(n) if v != x]
    idx = {v: i for i, v in enumerate(keep)}
    ports = []
    for eid in rot_x:
        u, v = edges[eid]
        w = v if u == x else u
        assert w != x, 'loop at x'
        ports.append(idx[w])
    es = [(idx[u], idx[v]) for u, v in edges if u != x and v != x]
    return Block(n - 1, es, ports, name)


def glue(X, Y):
    """Graph obtained by identifying port i of X with port i of Y (one edge per i).  Returns (n, edges, cut_ids)."""
    off = X.n
    es = list(X.edges) + [(u + off, v + off) for u, v in Y.edges]
    cut = []
    for i in range(4):
        cut.append(len(es)); es.append((X.ports[i], Y.ports[i] + off))
    return X.n + Y.n, es, cut


# ------------------------------------------------------------------------------------- planarity checks
def is_planar_with_rotation(n, edges, x, rot_x):
    """True iff the multigraph has a planar embedding whose rotation at x is rot_x (up to reflection).
    Replace x by a 4-cycle gadget (wheel rim) and parallel edges by subdivided paths, then test planarity."""
    import networkx as nx
    g = nx.Graph(); nxt = [n]

    def new():
        nxt[0] += 1; return nxt[0] - 1
    k = len(rot_x)
    cyc = [new() for _ in range(k)]
    for i in range(k):
        g.add_edge(cyc[i], cyc[(i + 1) % k])
    hub = new()
    for c in cyc:
        g.add_edge(hub, c)
    pos = {eid: i for i, eid in enumerate(rot_x)}
    for eid, (u, v) in enumerate(edges):
        if u == x or v == x:
            w = v if u == x else u
            u, v = cyc[pos[eid]], w
        m = new()  # subdivide every edge (handles parallels)
        g.add_edge(u, m); g.add_edge(m, v)
    return nx.check_planarity(g)[0]


def edge_connectivity(n, edges):
    import networkx as nx
    g = nx.MultiGraph(); g.add_nodes_from(range(n)); g.add_edges_from(edges)
    h = nx.Graph(); h.add_nodes_from(range(n))
    for u, v in edges:
        if h.has_edge(u, v):
            h[u][v]['weight'] += 1
        else:
            h.add_edge(u, v, weight=1)
    return int(nx.stoer_wagner(h)[0])


def nontrivial_4cuts(n, edges, limit=None):
    """All vertex sets S (containing vertex 0's complement convention: 0 notin S) with |delta(S)|=4,
    2<=|S|<=n-2.  Exponential; only for small n."""
    out = []
    for mask in range(1, 1 << n):
        if mask & 1:
            continue
        sz = bin(mask).count('1')
        if sz < 2 or sz > n - 2:
            continue
        c = sum(1 for u, v in edges if ((mask >> u) & 1) != ((mask >> v) & 1))
        if c == 4:
            out.append(mask)
            if limit and len(out) >= limit:
                break
    return out


# --------------------------------------------------------------------------------- tour enumeration
def _gf2_affine(n, edges, odd):
    """Particular solution (bitmask over edges) of deg_T(v) = odd(v) mod 2 plus a basis of the cycle space.
    Returns None if inconsistent (component with odd number of odd vertices)."""
    m = len(edges)
    par = list(range(n))

    def f(a):
        while par[a] != a:
            par[a] = par[par[a]]; a = par[a]
        return a
    tree, nontree = [], []
    for i, (u, v) in enumerate(edges):
        a, b = f(u), f(v)
        if a != b:
            par[a] = b; tree.append(i)
        else:
            nontree.append(i)
    adj = [[] for _ in range(n)]
    for i in tree:
        u, v = edges[i]
        adj[u].append((v, i)); adj[v].append((u, i))
    # root each tree component; compute parent edges and order
    seen = [False] * n; parent = [(-1, -1)] * n; order = []
    for r in range(n):
        if seen[r]:
            continue
        seen[r] = True; stack = [r]
        while stack:
            u = stack.pop(); order.append(u)
            for w, i in adj[u]:
                if not seen[w]:
                    seen[w] = True; parent[w] = (u, i); stack.append(w)
    need = list(odd); T = 0
    for u in reversed(order):
        if need[u] & 1:
            p, i = parent[u]
            if p < 0:
                return None
            T ^= (1 << i); need[u] ^= 1; need[p] ^= 1
    # fundamental cycles
    basis = []
    for i in nontree:
        u, v = edges[i]
        # path u..v in tree: climb to LCA
        anc = {}
        a = u; d = 0
        while a >= 0:
            anc[a] = d; a = parent[a][0]; d += 1
        c = 1 << i; b = v
        while b not in anc:
            c ^= 1 << parent[b][1]; b = parent[b][0]
        a = u
        while a != b:
            c ^= 1 << parent[a][1]; a = parent[a][0]
        basis.append(c)
    return T, basis


def enumerate_open_tours(B):
    """All open tours of block B.  Returns list of (state, used_port_set, edge_mask)."""
    n, edges, ports = B.n, B.edges, B.ports
    m = len(edges)
    assert m <= 62
    inc = [0] * n
    for i, (u, v) in enumerate(edges):
        inc[u] |= 1 << i; inc[v] |= 1 << i
    out = []
    for U in PORTSETS:
        pc = [0] * n
        for i in U:
            pc[ports[i]] += 1
        sol = _gf2_affine(n, edges, [c & 1 for c in pc])
        if sol is None:
            continue
        T0, basis = sol
        arr = np.array([T0], dtype=np.uint64)
        for c in basis:
            arr = np.concatenate([arr, arr ^ np.uint64(c)])
        ok = np.ones(len(arr), dtype=bool)
        for v in range(n):
            d = np.bitwise_count(arr & np.uint64(inc[v])).astype(np.int64) + pc[v]
            ok &= d >= 2
        for T in arr[ok].tolist():
            st = classify(n, edges, ports, U, T)
            if st is not None:
                out.append((st, U, T))
    return out


def classify(n, edges, ports, U, T):
    par = list(range(n))

    def f(a):
        while par[a] != a:
            par[a] = par[par[a]]; a = par[a]
        return a
    t = T; i = 0
    while t:
        if t & 1:
            u, v = edges[i]
            a, b = f(u), f(v)
            if a != b:
                par[a] = b
        t >>= 1; i += 1
    roots = {f(v) for v in range(n)}
    proots = {f(ports[i]) for i in U}
    if roots != proots:
        return None            # a component without a used port: closed internal component
    if len(U) == 2:
        a, b = sorted(U)
        assert len(roots) == 1
        return PAIR_IDX[(a, b)]
    if len(roots) == 1:
        return J
    assert len(roots) == 2
    r0 = f(ports[0])
    mate = [i for i in (1, 2, 3) if f(ports[i]) == r0]
    assert len(mate) == 1
    return {1: P1, 3: P2, 2: PX}[mate[0]]


def tour_arrays(B):
    """(states np.int8, usage matrix np.int8 [num_tours x m])."""
    ts = B.tours()
    m = len(B.edges)
    st = np.array([s for s, _, _ in ts], dtype=np.int64)
    masks = np.array([T for _, _, T in ts], dtype=np.uint64)
    use = ((masks[:, None] >> np.arange(m, dtype=np.uint64)[None, :]) & np.uint64(1)).astype(np.int64)
    return st, use


# ---------------------------------------------------------------------------------- exact simplex
def exact_simplex(c, A_ub, b_ub, A_eq, b_eq):
    """min c.x  s.t. A_ub x <= b_ub, A_eq x = b_eq, x >= 0.  All Fractions.  Dense tableau, Bland's rule.
    Returns (status, x, obj, y_ub, y_eq) with duals such that c - A^T y >= 0, y_ub <= 0."""
    nv = len(c)
    rows = [(list(r), F(b), 'ub') for r, b in zip(A_ub, b_ub)] + [(list(r), F(b), 'eq') for r, b in zip(A_eq, b_eq)]
    R = len(rows)
    ns = sum(1 for _, _, k in rows if k == 'ub')
    ncol = nv + ns + R          # x, slacks, artificials
    T = []; sign = []; si = 0
    for r, b, k in rows:
        row = [F(v) for v in r] + [F(0)] * (ns + R) + [b]
        if k == 'ub':
            row[nv + si] = F(1); si += 1
        s = 1
        if b < 0:
            row = [-v for v in row]; s = -1
        sign.append(s)
        T.append(row)
    for i in range(R):
        T[i][nv + ns + i] = F(1)
    basis = [nv + ns + i for i in range(R)]

    def pivot(r, col):
        pv = T[r][col]
        T[r] = [v / pv for v in T[r]]
        for i in range(R):
            if i != r and T[i][col] != 0:
                fct = T[i][col]
                Ti, Tr = T[i], T[r]
                T[i] = [a - fct * b for a, b in zip(Ti, Tr)]
        basis[r] = col

    def run(cost, allowed):
        while True:
            cb = [cost[b] for b in basis]
            best = None
            for j in allowed:
                if j in basis:
                    continue
                rc = cost[j] - sum(cb[i] * T[i][j] for i in range(R) if T[i][j] != 0)
                if rc < 0:
                    best = j; break
            if best is None:
                return 'opt'
            j = best; rmin = None; rr = None
            for i in range(R):
                if T[i][j] > 0:
                    q = T[i][-1] / T[i][j]
                    if rmin is None or q < rmin or (q == rmin and basis[i] < basis[rr]):
                        rmin, rr = q, i
            if rr is None:
                return 'unbounded'
            pivot(rr, j)

    cost1 = [F(0)] * (nv + ns) + [F(1)] * R
    run(cost1, list(range(ncol)))
    if sum(T[i][-1] for i in range(R) if basis[i] >= nv + ns) > 0:
        return 'infeasible', None, None, None, None
    # drive artificials out of the basis
    for i in range(R):
        if basis[i] >= nv + ns:
            for j in range(nv + ns):
                if T[i][j] != 0 and j not in basis:
                    pivot(i, j); break
    cost2 = [F(v) for v in c] + [F(0)] * (ns + R)
    st = run(cost2, list(range(nv + ns)))
    if st != 'opt':
        return st, None, None, None, None
    x = [F(0)] * ncol
    for i, b in enumerate(basis):
        x[b] = T[i][-1]
    obj = sum(F(c[j]) * x[j] for j in range(nv))
    cb = [cost2[b] for b in basis]
    # y = c_B B^{-1}: reduced cost of artificial i equals 0 - y_i (artificial column = e_i in flipped rows)
    y = []
    for i in range(R):
        col = nv + ns + i
        rc = cost2[col] - sum(cb[k] * T[k][col] for k in range(R) if T[k][col] != 0)
        y.append(-rc * sign[i])
    nub = len(A_ub)
    return 'opt', x[:nv], obj, y[:nub], y[nub:]


def _lcm(a, b):
    return a * b // math.gcd(a, b)


def int_scale(vals):
    """Fractions -> (integers, common denominator)."""
    d = 1
    for v in vals:
        d = _lcm(d, F(v).denominator)
    return [int(F(v) * d) for v in vals], d


# ------------------------------------------------------------------------- column LP over tours
class TourLP:
    """Generic LP over tour weights lam_T >= 0 and a few extra variables z >= 0:
        rows r:  sum_T A[r,T] lam_T + sum_k Z[r][k] z_k   (<= or ==)   b[r]
        minimise sum_k cz[k] z_k.
    A[r,T] = coef_state[r][state_T] + coef_use[r] . usage_T    (integer coefficients)
    """

    def __init__(self, st, use, nz):
        self.st, self.use = st, use
        self.nT, self.m = use.shape
        self.nz = nz
        self.rows = []   # (kind, state_coef[10], use_coef[m] or None, zcoef[nz], b)
        self.cz = [F(0)] * nz

    def add(self, kind, state_coef=None, use_coef=None, zcoef=None, b=0):
        sc = [0] * 10 if state_coef is None else list(state_coef) + [0] * (10 - len(state_coef))
        self.rows.append((kind, sc, use_coef, [F(v) for v in (zcoef or [0] * self.nz)], F(b)))

    def col_matrix(self, idx=None):
        """Integer matrix rows x tours (numpy int64)."""
        st = self.st if idx is None else self.st[idx]
        use = self.use if idx is None else self.use[idx]
        M = np.zeros((len(self.rows), len(st)), dtype=np.int64)
        for r, (_, sc, uc, _, _) in enumerate(self.rows):
            M[r] = np.array(sc, dtype=np.int64)[st]
            if uc is not None:
                M[r] += use @ np.array(uc, dtype=np.int64)
        return M

    def solve_float(self):
        M = self.col_matrix().astype(float)
        Zc = np.array([[float(v) for v in zc] for _, _, _, zc, _ in self.rows]) if self.nz else np.zeros((len(self.rows), 0))
        A = np.hstack([M, Zc])
        b = np.array([float(bb) for *_, bb in self.rows])
        ub = [i for i, r in enumerate(self.rows) if r[0] == 'ub']
        eq = [i for i, r in enumerate(self.rows) if r[0] == 'eq']
        c = np.r_[np.zeros(self.nT), [float(v) for v in self.cz]]
        res = linprog(c, A_ub=A[ub] if ub else None, b_ub=b[ub] if ub else None,
                      A_eq=A[eq] if eq else None, b_eq=b[eq] if eq else None,
                      bounds=[(0, None)] * (self.nT + self.nz), method='highs')
        return res

    def solve_exact(self, max_rounds=30, seed_cols=None):
        """Exact optimum by column generation: float support -> exact simplex on restricted columns ->
        exact reduced-cost check of every tour column.  Returns dict with exact obj, primal weights, duals."""
        res = self.solve_float()
        if res.status == 2:
            return dict(status='infeasible')
        assert res.status == 0, res.message
        cols = set(np.nonzero(res.x[:self.nT] > 1e-12)[0].tolist())
        if seed_cols:
            cols |= set(seed_cols)
        Mall = self.col_matrix()
        kinds = [r[0] for r in self.rows]
        for _ in range(max_rounds):
            idx = sorted(cols)
            Msub = Mall[:, idx]
            nv = len(idx) + self.nz
            def rowcoefs(r):
                return [F(int(v)) for v in Msub[r]] + list(self.rows[r][3])
            A_ub = [rowcoefs(r) for r in range(len(self.rows)) if kinds[r] == 'ub']
            b_ub = [self.rows[r][4] for r in range(len(self.rows)) if kinds[r] == 'ub']
            A_eq = [rowcoefs(r) for r in range(len(self.rows)) if kinds[r] == 'eq']
            b_eq = [self.rows[r][4] for r in range(len(self.rows)) if kinds[r] == 'eq']
            c = [F(0)] * len(idx) + list(self.cz)
            st, x, obj, yu, ye = exact_simplex(c, A_ub, b_ub, A_eq, b_eq)
            if st == 'infeasible':
                # add every column of a fresh float solve (rare); fall back to all columns with nonzero float rc
                cols |= set(np.argsort(-res.x[:self.nT])[:200].tolist())
                continue
            assert st == 'opt', st
            y = [None] * len(self.rows); iu = ie = 0
            for r in range(len(self.rows)):
                if kinds[r] == 'ub':
                    y[r] = yu[iu]; iu += 1
                else:
                    y[r] = ye[ie]; ie += 1
            yi, d = int_scale(y)
            # reduced cost of tour column T: 0 - sum_r y_r M[r,T] >= 0  <=>  sum_r yi_r M[r,T] <= 0
            red = np.zeros(self.nT, dtype=object)
            for r in range(len(self.rows)):
                if yi[r]:
                    red = red + Mall[r].astype(object) * yi[r]
            viol = [j for j in range(self.nT) if red[j] > 0]
            if not viol:
                lam = {idx[k]: x[k] for k in range(len(idx)) if x[k] != 0}
                z = x[len(idx):]
                assert all(v <= 0 for v, k in zip(y, kinds) if k == 'ub')
                # exact dual objective equals primal objective
                dual_obj = sum(yv * self.rows[r][4] for r, yv in enumerate(y))
                assert dual_obj == obj, (dual_obj, obj)
                return dict(status='opt', obj=obj, lam=lam, z=z, y=y)
            viol.sort(key=lambda j: -red[j])
            cols |= set(viol[:100])
        raise RuntimeError('exact column generation did not converge')


def state_distribution(st, lam):
    mu = [F(0)] * 10
    for j, w in lam.items():
        mu[int(st[j])] += w
    return mu


def check_primal(st, use, lam, mu_target_fn, cap):
    """Independent exact recheck of a primal witness: weights sum to 1, usage <= cap."""
    tot = sum(lam.values())
    assert tot == 1, tot
    m = use.shape[1]
    load = [F(0)] * m
    for j, w in lam.items():
        assert w >= 0
        for e in np.nonzero(use[j])[0]:
            load[int(e)] += w
    return max(load) if load else F(0), load


# ------------------------------------------------------------- vertex enumeration of small polytopes
def solve_linear_exact(A, b):
    """Solve square system exactly; None if singular."""
    n = len(A)
    M = [[F(v) for v in row] + [F(bb)] for row, bb in zip(A, b)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fct = M[r][col]
                M[r] = [a - fct * bb for a, bb in zip(M[r], M[col])]
    return [M[r][n] for r in range(n)]


def polytope_vertices(dim, eqs, ineqs):
    """Vertices of {x in R^dim : eqs (a.x = b), ineqs (a.x <= b)} by brute force over tight sets."""
    need = dim - len(eqs)
    verts = set()
    for S in combinations(range(len(ineqs)), need):
        A = [a for a, _ in eqs] + [ineqs[i][0] for i in S]
        b = [bb for _, bb in eqs] + [ineqs[i][1] for i in S]
        x = solve_linear_exact(A, b)
        if x is None:
            continue
        if all(sum(F(a) * xi for a, xi in zip(aa, x)) <= bb for aa, bb in ineqs):
            verts.add(tuple(x))
    return sorted(verts)


def V7_vertices():
    """Vertices of {nu in R^7 (6 pairs + J) : nu >= 0, sum = 1, every port marginal <= 2/3}."""
    eqs = [([1] * 7, 1)]
    ineqs = [([-1 if k == i else 0 for k in range(7)], 0) for i in range(7)]
    for i in range(4):
        ineqs.append(([PMARG[i][s] for s in range(7)], TWO_THIRDS))
    return polytope_vertices(7, eqs, ineqs)


def D9_vertices():
    """Vertices of {mu in R^9 : mu >= 0, sum = 1, port marginals <= 2/3}: the J-mass of a V7 vertex may sit
    on J, P1 or P2 (the three columns are identical in every constraint)."""
    out = []
    for v in V7_vertices():
        base = list(v[:6])
        if v[6] == 0:
            out.append(tuple(base + [F(0)] * 3))
        else:
            for k in range(3):
                q = [F(0)] * 3; q[k] = v[6]
                out.append(tuple(base + q))
    return out


# ----------------------------------------------------------------------------------- plantri input
def read_plantri_ascii(line):
    n, s = line.split()
    return [[ord(ch) - 97 for ch in r] for r in s.split(',')]


def dual_of_quad(rot):
    """Plane dual of a quadrangulation given by rotation system.  Returns (nG, edges, rotG) where rotG[f]
    lists G-edge ids around G-vertex f in cyclic order."""
    face_of = {}; faces = []
    for u in range(len(rot)):
        for v in rot[u]:
            if (u, v) in face_of:
                continue
            fid = len(faces); cyc = []
            a, b = u, v
            while (a, b) not in face_of:
                face_of[(a, b)] = fid; cyc.append((a, b))
                # next half-edge around the face: at b, take the neighbour after a in b's rotation
                r = rot[b]; i = r.index(a)
                a, b = b, r[(i - 1) % len(r)]
            faces.append(cyc)
    eid = {}; edges = []
    for u in range(len(rot)):
        for v in rot[u]:
            if u < v:
                eid[(u, v)] = eid[(v, u)] = len(edges)
                edges.append((face_of[(u, v)], face_of[(v, u)]))
    rotG = [[eid[h] for h in cyc] for cyc in faces]
    return len(faces), edges, rotG
