"""Wave 22A (Opus): core library for the E1 parent lemma and E2 base atoms.

Model (Wave 13A).  A 4-port block P is one side of a 4-edge cut of a planar 4-regular graph; an open tour
uses internal edges T and a port set U (|U| in {2,4}); every vertex has degree 2 or 4 and every component
meets a used port.  Boundary states 0..5 = two-port states (01,02,03,12,13,23), 6 = J, 7 = P1 (01|23),
8 = P2 (03|12), 9 = PX (02|13, never planar).

Fat vertices.  A vertex u in S is replaced by an abstract child.  Seen from P the child is a vertex that may
additionally *split* along one of its two non-crossing pairings of its 4 edges (child state P1 / P2 in u's
own cyclic labelling).  A fat-vertex open tour assigns every u in S one of the 9 local states; by Wave 13A
Theorem 2 (conditional-independence gluing) any child realising its local marginal glues in.

Frames (Wave 18D, maps copied verbatim from gp43_w20c_opus_gp_universal.py):
  SER: RJ = P2 (03|12), PAR: RJ = P1 (01|23).  The frame of a 4-port is the choice of which of its two
  non-crossing pairings is "rails joined".

Child polytopes (exact H-representations, verified in gp43_w22a_opus_polytopes.py):
  K1 = conv(G_p U {nu}) = { J = EJ = PX = 0, sum = 1, Eq+D = 2/3, Eq >= h, D >= h, 4 port monos >= 1/3 }
       (a 5-simplex; Eq = Eq1+Eq2, D = D= + Dx, h = h1+h2).
  K2 = conv(BMP9 U {nu}), BMP9 = { PX = 0, sum = 1, rails-differ = 2/3, ends-differ = 2/3, ports >= 1/3 }:
       K2 = { PX = 0, sum = 1, rails = 2/3, ends <= 2/3, x >= 0, x_s >= 1/3 - ends/2 (s in Eq1,Eq2,RJ),
              ports >= 1/3 }   (a pyramid over BMP9 with apex nu).
  rails-differ = Eq + D ; ends-differ = D + h.
At a fat vertex, the port-mono rows are implied by the parent's edge loads <= 2/3 (port mono = 1 - load).
"""
import os
import sys
import subprocess
from fractions import Fraction as F
from itertools import product

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gp43_w13_opus_4port_lib import (PAIRS, PAIR_IDX, PORTSETS, Block, _gf2_affine,  # noqa: E402
                                      dual_of_quad, exact_simplex)

PLANTRI = "/tmp/plantri_dl/plantri55/plantri"
J_, P1_, P2_, PX_ = 6, 7, 8, 9
SER = {'Eq1': 5, 'Eq2': 0, 'D=': 4, 'Dx': 1, 'h1': 3, 'h2': 2, 'J': 6, 'RJ': 8, 'EJ': 7}
PAR = {'Eq1': 3, 'Eq2': 2, 'D=': 4, 'Dx': 1, 'h1': 5, 'h2': 0, 'J': 6, 'RJ': 7, 'EJ': 8}
FRAMES = {'SER': SER, 'PAR': PAR}
T3 = F(1, 3)
CAP = F(2, 3)


# ------------------------------------------------------------------------------------------ polytopes
def frame_vec(fr, d):
    """9+1 vector (state index -> value) from a dict of uniform names."""
    v = [F(0)] * 10
    for k, x in d.items():
        v[fr[k]] += F(x)
    return v


K1_NAMED = {  # 18D: five vertices of G_p plus the closing law nu
    "V0": {"D=": T3, "Dx": T3, "RJ": T3},
    "U_a": {"Eq2": T3, "Dx": T3, "h1": T3}, "U_b": {"Eq2": T3, "D=": T3, "h2": T3},
    "U_c": {"Eq1": T3, "Dx": T3, "h2": T3}, "U_d": {"Eq1": T3, "D=": T3, "h1": T3},
    "nu": {"Eq1": T3, "Eq2": T3, "RJ": T3},
}


def coeff_rows(fr, which):
    """Linear functionals on the 10 state masses, as integer vectors (state index -> coefficient)."""
    def v(names):
        out = [0] * 10
        for nm in names:
            out[fr[nm]] += 1
        return out
    if which == 'rails':
        return v(['Eq1', 'Eq2', 'D=', 'Dx'])
    if which == 'ends':
        return v(['D=', 'Dx', 'h1', 'h2'])
    if which == 'Eq':
        return v(['Eq1', 'Eq2'])
    if which == 'D':
        return v(['D=', 'Dx'])
    if which == 'h':
        return v(['h1', 'h2'])
    raise KeyError(which)


def child_rows(fr, kind):
    """Constraints on a child's 10-state marginal x:  list of (sense, coef[10], rhs) with sense in
    {'eq','le'}; the normalisation sum x = 1 is implicit (always holds for a law over tours).
    Port-mono rows are omitted (implied by edge loads)."""
    R = []
    rails, ends = coeff_rows(fr, 'rails'), coeff_rows(fr, 'ends')
    Eq, D, h = coeff_rows(fr, 'Eq'), coeff_rows(fr, 'D'), coeff_rows(fr, 'h')
    unit = lambda s: [1 if i == s else 0 for i in range(10)]  # noqa: E731
    R.append(('eq', unit(PX_), F(0)))
    R.append(('eq', rails, CAP))
    if kind == 'K1':
        R.append(('eq', unit(fr['J']), F(0)))
        R.append(('eq', unit(fr['EJ']), F(0)))
        R.append(('le', [a - b for a, b in zip(h, Eq)], F(0)))
        R.append(('le', [a - b for a, b in zip(h, D)], F(0)))
    elif kind == 'K2':
        R.append(('le', ends, CAP))
        # x_s >= 1/3 - ends/2  <=>  -6 x_s - 3 ends + 2*sum <= 0  (sum x = 1 folded in via constant 2)
        for nm in ('Eq1', 'Eq2', 'RJ'):
            c = [-6 * (1 if i == fr[nm] else 0) - 3 * ends[i] + 2 for i in range(10)]
            R.append(('le', c, F(0)))
    elif kind == 'BMP9':
        R.append(('eq', ends, CAP))
    else:
        raise KeyError(kind)
    return R


def port_mono_rows(fr):
    """port mono rows (>= 1/3) written as -mono <= -1/3: mono of port i = mass of 2-port states avoiding i."""
    out = []
    for i in range(4):
        c = [0] * 10
        for s, (a, b) in enumerate(PAIRS):
            if i not in (a, b):
                c[s] = -1
        out.append(('le', c, -T3))
    return out


def in_child_poly(x, fr, kind):
    """Exact membership of a 10-vector law x in K(fr)."""
    if any(v < 0 for v in x) or sum(x) != 1:
        return False
    for sense, c, b in child_rows(fr, kind) + port_mono_rows(fr):
        val = sum(F(ci) * xi for ci, xi in zip(c, x))
        if sense == 'eq' and val != b:
            return False
        if sense == 'le' and val > b:
            return False
    return True


# --------------------------------------------------------------------------------------- atoms / blocks
def plantri_atoms(n, flag="-qc4"):
    out = subprocess.run([PLANTRI, flag, "-a", str(n)], capture_output=True, text=True).stdout
    res = []
    for line in out.splitlines():
        line = line.strip()
        if not line or not line[0].isdigit():
            continue
        k, body = line.split(" ", 1)
        rot = [[ord(ch) - ord("a") for ch in w] for w in body.split(",")]
        assert len(rot) == int(k)
        res.append(rot)
    return res


class FatBlock:
    """Block plus, for every internal vertex u, the cyclic list cyc[u] of its 4 edge ids (ports = m+i)."""

    def __init__(self, n, edges, ports, cyc, name=''):
        self.blk = Block(n, edges, ports, name)
        self.n, self.edges, self.ports, self.cyc, self.name = n, list(edges), list(ports), cyc, name
        self.m = len(edges)
        pos = {}
        for u in range(n):
            assert len(cyc[u]) == 4
            for p, e in enumerate(cyc[u]):
                pos[(u, e)] = p
        self.pos = pos
        # sanity: every internal edge appears at both ends, every port once at its vertex
        for e, (a, b) in enumerate(edges):
            assert (a, e) in pos and (b, e) in pos
        for i, v in enumerate(ports):
            assert (v, self.m + i) in pos


def block_from_M(nG, edges, rotG, x, name=''):
    """Delete vertex x of a plane 4-regular graph given by rotation system (rotG[v] = edge ids in cyclic
    order).  Ports are numbered in x's cyclic order."""
    keep = [v for v in range(nG) if v != x]
    vid = {v: i for i, v in enumerate(keep)}
    port_of = {e: i for i, e in enumerate(rotG[x])}
    new_e = {}; es = []
    for e, (a, b) in enumerate(edges):
        if a == x or b == x:
            assert not (a == x and b == x)
            continue
        new_e[e] = len(es); es.append((vid[a], vid[b]))
    m = len(es)
    ports = []
    for e in rotG[x]:
        a, b = edges[e]
        ports.append(vid[b if a == x else a])
    cyc = []
    for v in keep:
        cyc.append([new_e[e] if e in new_e else m + port_of[e] for e in rotG[v]])
    return FatBlock(len(keep), es, ports, cyc, name)


def atom_block(rotQ, x, name=''):
    nG, edges, rotG = dual_of_quad(rotQ)
    return block_from_M(nG, edges, rotG, x, name)


def M_of_quad(rotQ):
    return dual_of_quad(rotQ)


# ---------------------------------------------------------------------------------- fat tour enumeration
def fat_tours(fb, fat=None):
    """All fat-vertex open tours with every vertex in `fat` (default: all vertices) allowed to split.
    Returns (out_state[nt], use[nt, m] int8, loc[nt, n] int8) with loc = local 10-state of every vertex in
    its own cyc labelling (non-fat vertices only ever get 0..6)."""
    n, edges, ports, m = fb.n, fb.edges, fb.ports, fb.m
    fat = set(range(n)) if fat is None else set(fat)
    inc = [0] * n
    for i, (u, v) in enumerate(edges):
        inc[u] |= 1 << i; inc[v] |= 1 << i
    # per vertex: bitmask of internal edges at each cyclic position (ports -> 0)
    posmask = [[(1 << e) if e < m else 0 for e in fb.cyc[u]] for u in range(n)]
    portpos = [[1 if (e >= m) else 0 for e in fb.cyc[u]] for u in range(n)]
    outs, uses, locs = [], [], []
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
        Ulist = sorted(U)
        for T in arr[ok].tolist():
            # used positions at every vertex
            usedpos = []
            for u in range(n):
                up = []
                for p in range(4):
                    e = fb.cyc[u][p]
                    if e < m:
                        if (T >> e) & 1:
                            up.append(p)
                    elif (e - m) in U:
                        up.append(p)
                usedpos.append(tuple(up))
            f4 = [u for u in range(n) if len(usedpos[u]) == 4 and u in fat]
            for opt in product((J_, P1_, P2_), repeat=len(f4)):
                split = dict(zip(f4, opt))
                res = _classify_fat(fb, T, Ulist, split)
                if res is None:
                    continue
                loc = np.zeros(n, dtype=np.int8)
                for u in range(n):
                    if len(usedpos[u]) == 2:
                        loc[u] = PAIR_IDX[usedpos[u]]
                    else:
                        loc[u] = split.get(u, J_)
                outs.append(res); uses.append(T); locs.append(loc)
    outs = np.array(outs, dtype=np.int8)
    masks = np.array(uses, dtype=np.uint64)
    use = ((masks[:, None] >> np.arange(m, dtype=np.uint64)[None, :]) & np.uint64(1)).astype(np.int8)
    return outs, use, np.array(locs, dtype=np.int8)


def _classify_fat(fb, T, Ulist, split):
    n, m = fb.n, fb.m
    par = list(range(2 * n))

    def f(a):
        while par[a] != a:
            par[a] = par[par[a]]; a = par[a]
        return a

    def node(u, e):
        s = split.get(u)
        if s is None or s == J_:
            return u
        p = fb.pos[(u, e)]
        if s == P1_:
            return u if p in (0, 1) else n + u
        return u if p in (0, 3) else n + u      # P2: 03 | 12

    t = T; i = 0
    while t:
        if t & 1:
            a, b = fb.edges[i]
            x, y = f(node(a, i)), f(node(b, i))
            if x != y:
                par[x] = y
        t >>= 1; i += 1
    nodes = list(range(n)) + [n + u for u, s in split.items() if s in (P1_, P2_)]
    roots = {f(v) for v in nodes}
    proot = {i: f(node(fb.ports[i], m + i)) for i in Ulist}
    if roots != set(proot.values()):
        return None
    if len(Ulist) == 2:
        if len(roots) != 1:
            return None
        return PAIR_IDX[tuple(Ulist)]
    if len(roots) == 1:
        return J_
    if len(roots) != 2:
        return None
    r0 = proot[0]
    mate = [i for i in (1, 2, 3) if proot[i] == r0]
    if len(mate) != 1:
        return None
    return {1: P1_, 3: P2_, 2: PX_}[mate[0]]


# ------------------------------------------------------------------------------------------- E1 LP
class E1Instance:
    """Columns = fat tours allowed for (S, frames); rows built for a target outer law mu (10-vector)."""

    def __init__(self, outs, use, loc, S, fr_of, kind='K1', parent_ports=None):
        self.S = list(S); self.fr_of = fr_of; self.kind = kind
        n = loc.shape[1]
        allowed = np.ones(len(outs), dtype=bool)
        nonfat = [v for v in range(n) if v not in set(S)]
        if nonfat:
            allowed &= ~np.isin(loc[:, nonfat], [P1_, P2_]).any(axis=1)
        allowed &= outs != PX_
        if kind == 'K1':  # J and EJ at fat vertices have zero mass: drop columns
            for u in S:
                fr = fr_of[u]
                allowed &= ~np.isin(loc[:, u], [fr['J'], fr['EJ']])
        self.idx = np.nonzero(allowed)[0]
        self.outs, self.use, self.loc = outs[self.idx], use[self.idx].astype(np.int64), loc[self.idx]
        self.nt = len(self.idx)
        # static rows (independent of target): child rows and loads
        rows_eq, rhs_eq, rows_ub, rhs_ub = [], [], [], []
        for u in S:
            st = self.loc[:, u].astype(np.int64)
            for sense, c, b in child_rows(fr_of[u], kind):
                coef = np.array(c, dtype=np.int64)[st]
                if kind == 'K1' and sense == 'eq' and (b == 0) and coef.sum() == 0:
                    continue
                if sense == 'eq':
                    rows_eq.append(coef); rhs_eq.append(b)
                else:
                    rows_ub.append(coef); rhs_ub.append(b)
        for e in range(self.use.shape[1]):
            rows_ub.append(self.use[:, e]); rhs_ub.append(CAP)
        self.s_eq, self.s_req, self.s_ub, self.s_rub = rows_eq, rhs_eq, rows_ub, rhs_ub

    def rows_for(self, mu):
        eq = [np.ones(self.nt, dtype=np.int64)]; req = [F(1)]
        for s in range(9):
            eq.append((self.outs == s).astype(np.int64)); req.append(F(mu[s]))
        return eq + self.s_eq, req + self.s_req, self.s_ub, self.s_rub

    def feasible_float(self, mu):
        if self.nt == 0:
            return None
        eq, req, ub, rub = self.rows_for(mu)
        rng = np.random.default_rng(1)
        r = linprog(rng.random(self.nt), A_ub=np.array(ub, dtype=float), b_ub=[float(x) for x in rub],
                    A_eq=np.array(eq, dtype=float), b_eq=[float(x) for x in req],
                    bounds=[(0, None)] * self.nt, method='highs-ds')
        return r if r.status == 0 else None

    def certify_feasible(self, mu, r):
        """Exact rational witness from the float basic solution; returns (lam dict, max_load) or None."""
        eq, req, ub, rub = self.rows_for(mu)
        sup = [j for j in range(self.nt) if r.x[j] > 1e-10]
        tight = [i for i in range(len(ub)) if abs(ub[i] @ r.x - float(rub[i])) < 1e-9]
        rows = [eq[i][sup] for i in range(len(eq))] + [ub[i][sup] for i in tight]
        rhs = list(req) + [rub[i] for i in tight]
        x = rref_solve([[F(int(v)) for v in row] for row in rows], rhs)
        lam = None
        if x is not None:
            lam = {sup[k]: x[k] for k in range(len(sup)) if x[k] != 0}
            if not self.check(mu, lam):
                lam = None
        if lam is None:  # exact simplex on the support columns (always exact)
            A_eq = [[F(int(v)) for v in eq[i][sup]] for i in range(len(eq))]
            A_ub = [[F(int(v)) for v in ub[i][sup]] for i in range(len(ub))]
            st, xx, obj, _, _ = exact_simplex([F(0)] * len(sup), A_ub, rub, A_eq, req)
            if st != 'opt':
                return None
            lam = {sup[k]: xx[k] for k in range(len(sup)) if xx[k] != 0}
            if not self.check(mu, lam):
                return None
        loads = self.loads(lam)
        return lam, max(loads) if loads else F(0)

    def loads(self, lam):
        m = self.use.shape[1]
        L = [F(0)] * m
        for j, w in lam.items():
            for e in np.nonzero(self.use[j])[0]:
                L[int(e)] += w
        return L

    def check(self, mu, lam):
        """Independent exact re-check of every E1 condition."""
        if any(w < 0 for w in lam.values()) or sum(lam.values()) != 1:
            return False
        out = [F(0)] * 10
        for j, w in lam.items():
            out[int(self.outs[j])] += w
        if any(out[s] != F(mu[s]) for s in range(10)):
            return False
        if max(self.loads(lam), default=F(0)) > CAP:
            return False
        for u in self.S:
            x = [F(0)] * 10
            for j, w in lam.items():
                x[int(self.loc[j, u])] += w
            if not in_child_poly(x, self.fr_of[u], self.kind):
                return False
        return True

    def tstar_exact(self, mu, max_rounds=40):
        """Exact min over laws of max edge load (outer = mu, child rows hold).  Column generation with an
        exact reduced-cost check over ALL columns; returns (status, t*, duals)."""
        eq, req, ub, rub = self.rows_for(mu)
        nload = self.use.shape[1]
        nub_child = len(ub) - nload
        # variables: lam (nt), t ; loads rows: use_e . lam - t <= 0 ; child ub rows unchanged
        Aeq = np.array(eq, dtype=float); Aub = np.array(ub, dtype=float)
        tcol = np.r_[np.zeros(nub_child), -np.ones(nload)]
        bub = np.r_[[float(x) for x in rub[:nub_child]], np.zeros(nload)]
        c = np.r_[np.zeros(self.nt), 1.0]
        r = linprog(c, A_ub=np.c_[Aub, tcol], b_ub=bub, A_eq=np.c_[Aeq, np.zeros(len(eq))],
                    b_eq=[float(x) for x in req], bounds=[(0, None)] * (self.nt + 1), method='highs')
        if r.status == 2:
            return 'infeasible', None, None
        cols = set(np.nonzero(r.x[:self.nt] > 1e-12)[0].tolist())
        Eall = np.array(eq, dtype=np.int64); Uall = np.array(ub, dtype=np.int64)
        for _ in range(max_rounds):
            idx = sorted(cols)
            A_ub = [[F(int(v)) for v in Uall[i, idx]] + [F(int(tcol[i]))] for i in range(len(ub))]
            b_ub = [F(rub[i]) if i < nub_child else F(0) for i in range(len(ub))]
            A_eq = [[F(int(v)) for v in Eall[i, idx]] + [F(0)] for i in range(len(eq))]
            st, x, obj, yu, ye = exact_simplex([F(0)] * len(idx) + [F(1)], A_ub, b_ub, A_eq, req)
            if st == 'infeasible':
                cols |= set(np.argsort(-r.x[:self.nt])[:300].tolist())
                if len(cols) >= self.nt:
                    return 'infeasible_exact', None, None
                continue
            # reduced cost of column j: 0 - (yu . Uall[:,j] + ye . Eall[:,j]) >= 0 required
            from math import lcm
            den = 1
            for v in list(yu) + list(ye):
                den = lcm(den, v.denominator)
            yui = [int(v * den) for v in yu]; yei = [int(v * den) for v in ye]
            red = np.zeros(self.nt, dtype=object)
            for i, v in enumerate(yui):
                if v:
                    red = red + Uall[i].astype(object) * v
            for i, v in enumerate(yei):
                if v:
                    red = red + Eall[i].astype(object) * v
            viol = [j for j in range(self.nt) if red[j] > 0]
            if not viol:
                dual_obj = sum(y * b for y, b in zip(yu, b_ub)) + sum(y * b for y, b in zip(ye, req))
                assert dual_obj == obj
                return 'opt', obj, (yu, ye)
            viol.sort(key=lambda j: -red[j])
            cols |= set(viol[:200])
        raise RuntimeError('tstar column generation did not converge')


def rref_solve(rows, rhs):
    """Exact solution of rows x = rhs (free vars 0); None if inconsistent."""
    R = len(rows)
    if R == 0:
        return []
    C = len(rows[0])
    M = [list(r) + [F(b)] for r, b in zip(rows, rhs)]
    piv_cols = []; r = 0
    for c in range(C):
        p = next((i for i in range(r, R) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(R):
            if i != r and M[i][c] != 0:
                fct = M[i][c]
                M[i] = [a - fct * b for a, b in zip(M[i], M[r])]
        piv_cols.append(c); r += 1
        if r == R:
            break
    for i in range(r, R):
        if M[i][C] != 0:
            return None
    x = [F(0)] * C
    for i, c in enumerate(piv_cols):
        x[c] = M[i][C]
    return x


# ------------------------------------------------------------------------------- concrete children
def replace_with_Dk(fb, reps):
    """Replace vertex u by a digon chain D_k (k >= 2) whose RJ pairing (the two edges at one end bead) is
    the pairing named by the frame at u:  reps = {u: (frame_name, k)}.  frame 'PAR' (RJ = P1 = 01|23):
    left end gets cyc positions (0,1); 'SER' (RJ = P2 = 03|12): left end gets positions (3,0).
    Returns a new FatBlock (cyc orders kept planar: bead order along the chain)."""
    n, m = fb.n, fb.m
    newv = {}; nxt = 0; beads = {}
    for u in range(n):
        if u in reps:
            k = reps[u][1]; beads[u] = list(range(nxt, nxt + k)); nxt += k
        else:
            newv[u] = nxt; nxt += 1
    # endpoint of edge e at old vertex u -> new vertex
    def end(u, e):
        if u not in reps:
            return newv[u]
        fr, k = reps[u]
        p = fb.pos[(u, e)]
        left = (0, 1) if fr == 'PAR' else (3, 0)
        return beads[u][0] if p in left else beads[u][-1]
    es = []; emap = {}
    for e, (a, b) in enumerate(fb.edges):
        emap[e] = len(es); es.append((end(a, e), end(b, e)))
    chain_edges = {}
    for u, bs in beads.items():
        lst = []
        for i in range(len(bs) - 1):
            lst.append((len(es), len(es) + 1))
            es.append((bs[i], bs[i + 1])); es.append((bs[i], bs[i + 1]))
        chain_edges[u] = lst
    M = len(es)
    ports = [end(fb.ports[i], m + i) for i in range(4)]
    def nid(e):  # old edge id (incl ports) -> new id
        return emap[e] if e < m else M + (e - m)
    cyc = [None] * nxt
    for u in range(n):
        if u not in reps:
            cyc[newv[u]] = [nid(e) for e in fb.cyc[u]]
            continue
        fr, k = reps[u]; bs = beads[u]; ce = chain_edges[u]
        c = fb.cyc[u]
        if fr == 'PAR':
            L, R = (c[0], c[1]), (c[2], c[3])
        else:
            L, R = (c[3], c[0]), (c[1], c[2])
        # cyclic order around the chain boundary: L0, L1, (top edges ->), R0, R1, (<- bottom edges)
        # left bead: L0, L1, top_0, bot_0  ; middle bead i: top_{i-1}, top_i, bot_i, bot_{i-1}
        # right bead: top_last, R0, R1, bot_last   (top = first parallel copy, bot = second)
        for i, b in enumerate(bs):
            if i == 0:
                cyc[b] = [nid(L[0]), nid(L[1]), ce[0][1], ce[0][0]]
            elif i == len(bs) - 1:
                cyc[b] = [ce[i - 1][0], ce[i - 1][1], nid(R[0]), nid(R[1])]
            else:
                cyc[b] = [ce[i - 1][0], ce[i - 1][1], ce[i][1], ce[i][0]]
    return FatBlock(nxt, es, ports, cyc, fb.name + "[" + ",".join(f"{u}<-D{k}{f}" for u, (f, k) in reps.items()) + "]")


# ------------------------------------------------------------------- generalised candidate invariants
def child_rows_g(fr, kind):
    """Child constraints for candidate invariants beyond K1/K2/BMP9:
       GP     : G_p = {J=EJ=0, Eq=h, rails=2/3}                       (18D's induction hypothesis)
       BMPGE  : {rails >= 2/3, ends >= 2/3}                            (both-axes MP form, Prop A)
       RGE    : {J=EJ=0, rails >= 2/3, Eq >= h, D >= h}               (K1 with rails relaxed to >=)
    plus PX = 0 always; ports are implied by loads."""
    if kind in ('K1', 'K2', 'BMP9'):
        return child_rows(fr, kind)
    unit = lambda s: [1 if i == s else 0 for i in range(10)]  # noqa: E731
    rails, ends = coeff_rows(fr, 'rails'), coeff_rows(fr, 'ends')
    Eq, D, h = coeff_rows(fr, 'Eq'), coeff_rows(fr, 'D'), coeff_rows(fr, 'h')
    R = [('eq', unit(PX_), F(0))]
    if kind == 'GP':
        R += [('eq', unit(fr['J']), F(0)), ('eq', unit(fr['EJ']), F(0)), ('eq', rails, CAP),
              ('eq', [a - b for a, b in zip(Eq, h)], F(0))]
    elif kind == 'BMPGE':
        R += [('le', [-x for x in rails], -CAP), ('le', [-x for x in ends], -CAP)]
    elif kind == 'RGE':
        R += [('eq', unit(fr['J']), F(0)), ('eq', unit(fr['EJ']), F(0)), ('le', [-x for x in rails], -CAP),
              ('le', [a - b for a, b in zip(h, Eq)], F(0)), ('le', [a - b for a, b in zip(h, D)], F(0))]
    else:
        raise KeyError(kind)
    return R


def in_poly_g(x, fr, kind):
    if any(v < 0 for v in x) or sum(x) != 1:
        return False
    for sense, c, b in child_rows_g(fr, kind) + port_mono_rows(fr):
        val = sum(F(ci) * xi for ci, xi in zip(c, x))
        if (sense == 'eq' and val != b) or (sense == 'le' and val > b):
            return False
    return True


_VCACHE = {}


def kind_vertices(fr, kind):
    """Exact vertex list (10-vectors) of the candidate invariant in frame fr."""
    from gp43_w13_opus_4port_lib import polytope_vertices
    key = (id(fr), kind)
    if key in _VCACHE:
        return _VCACHE[key]
    eqs = [([1] * 9, F(1))]; ineqs = []
    for sense, c, b in child_rows_g(fr, kind) + port_mono_rows(fr):
        c9 = c[:9]
        if sense == 'eq':
            if any(c9):
                eqs.append((c9, b))
        else:
            ineqs.append((c9, b))
    for i in range(9):
        ineqs.append(([-1 if k == i else 0 for k in range(9)], F(0)))
    V = [list(v) + [F(0)] for v in polytope_vertices(9, eqs, ineqs)]
    _VCACHE[key] = V
    return V


class E1G(E1Instance):
    """E1 instance for a generalised invariant (child rows from child_rows_g)."""

    def __init__(self, outs, use, loc, S, fr_of, kind, frames_free=None):
        self.S = list(S); self.fr_of = fr_of; self.kind = kind
        n = loc.shape[1]
        allowed = (outs != PX_)
        nonfat = [v for v in range(n) if v not in set(S)]
        if nonfat:
            allowed &= ~np.isin(loc[:, nonfat], [P1_, P2_]).any(axis=1)
        if kind in ('K1', 'GP', 'RGE'):
            for u in S:
                fr = fr_of[u]
                allowed &= ~np.isin(loc[:, u], [fr['J'], fr['EJ']])
        self.idx = np.nonzero(allowed)[0]
        self.outs, self.use, self.loc = outs[self.idx], use[self.idx].astype(np.int64), loc[self.idx]
        self.nt = len(self.idx)
        rows_eq, rhs_eq, rows_ub, rhs_ub = [], [], [], []
        for u in S:
            st = self.loc[:, u].astype(np.int64)
            for sense, c, b in child_rows_g(fr_of[u], kind):
                coef = np.array(c, dtype=np.int64)[st]
                if not coef.any():
                    if (sense == 'eq' and b != 0) or (sense == 'le' and b < 0):
                        rows_eq.append(coef); rhs_eq.append(b)   # keep: makes LP infeasible
                    continue
                if sense == 'eq':
                    rows_eq.append(coef); rhs_eq.append(b)
                else:
                    rows_ub.append(coef); rhs_ub.append(b)
        for e in range(self.use.shape[1]):
            rows_ub.append(self.use[:, e]); rhs_ub.append(CAP)
        self.s_eq, self.s_req, self.s_ub, self.s_rub = rows_eq, rhs_eq, rows_ub, rhs_ub

    def check(self, mu, lam):
        if any(w < 0 for w in lam.values()) or sum(lam.values()) != 1:
            return False
        out = [F(0)] * 10
        for j, w in lam.items():
            out[int(self.outs[j])] += w
        if any(out[s] != F(mu[s]) for s in range(10)):
            return False
        if max(self.loads(lam), default=F(0)) > CAP:
            return False
        for u in self.S:
            x = [F(0)] * 10
            for j, w in lam.items():
                x[int(self.loc[j, u])] += w
            if not in_poly_g(x, self.fr_of[u], self.kind):
                return False
        return True


def digon_chain_block(k):
    """D_k as a FatBlock with planar cyc (beads 0..k-1; ports [TL,TR,BR,BL])."""
    es = []; ce = []
    for i in range(k - 1):
        ce.append((len(es), len(es) + 1)); es += [(i, i + 1), (i, i + 1)]
    M = len(es)
    TL, TR, BR, BL = M, M + 1, M + 2, M + 3
    cyc = []
    for i in range(k):
        # clockwise: left-top, right-top, right-bottom, left-bottom
        lt = TL if i == 0 else ce[i - 1][1]
        lb = BL if i == 0 else ce[i - 1][0]
        rt = TR if i == k - 1 else ce[i][1]
        rb = BR if i == k - 1 else ce[i][0]
        cyc.append([lt, rt, rb, lb])
    return FatBlock(k, es, [0, k - 1, k - 1, 0], cyc, f"D{k}")


# ---------------------------------------------------------------- the rails-only invariant (Wave 22A)
_child_rows_g_base = child_rows_g


def child_rows_g(fr, kind):  # noqa: F811  (extends the dispatcher above)
    """RAIL  : {EJ = 0, rails-differ >= 2/3}            = R(D_infinity) (exact SP-chain region)
       RAILJ0: RAIL cap {J = 0}."""
    if kind not in ('RAIL', 'RAILJ0'):
        return _child_rows_g_base(fr, kind)
    unit = lambda s: [1 if i == s else 0 for i in range(10)]  # noqa: E731
    rails = coeff_rows(fr, 'rails')
    R = [('eq', unit(PX_), F(0)), ('eq', unit(fr['EJ']), F(0)), ('le', [-x for x in rails], -CAP)]
    if kind == 'RAILJ0':
        R.append(('eq', unit(fr['J']), F(0)))
    return R


_child_rows_g_base2 = child_rows_g


def child_rows_g(fr, kind):  # noqa: F811
    """GPJ    : BMP9 cap {EJ = 0} = conv(G_p U {(D= + Dx + J)/3})   (both axes exactly 2/3, J allowed)
       BMPGE0 : {EJ = 0, rails >= 2/3, ends >= 2/3}
       K1J    : conv(G_p U {nu, nu_J}),  nu_J = (Eq1 + Eq2 + J)/3  = K1 with J free, EJ = 0, Eq+D = 2/3,
                Eq >= h + 3/2 * 0 ... (H-rep: EJ = 0, rails = 2/3, D >= h, Eq >= h)"""
    unit = lambda s: [1 if i == s else 0 for i in range(10)]  # noqa: E731
    rails, ends = coeff_rows(fr, 'rails'), coeff_rows(fr, 'ends')
    Eq, D, h = coeff_rows(fr, 'Eq'), coeff_rows(fr, 'D'), coeff_rows(fr, 'h')
    if kind == 'GPJ':
        return [('eq', unit(PX_), F(0)), ('eq', unit(fr['EJ']), F(0)), ('eq', rails, CAP), ('eq', ends, CAP)]
    if kind == 'BMPGE0':
        return [('eq', unit(PX_), F(0)), ('eq', unit(fr['EJ']), F(0)),
                ('le', [-x for x in rails], -CAP), ('le', [-x for x in ends], -CAP)]
    if kind == 'K1J':
        return [('eq', unit(PX_), F(0)), ('eq', unit(fr['EJ']), F(0)), ('eq', rails, CAP),
                ('le', [a - b for a, b in zip(h, Eq)], F(0)), ('le', [a - b for a, b in zip(h, D)], F(0))]
    return _child_rows_g_base2(fr, kind)
