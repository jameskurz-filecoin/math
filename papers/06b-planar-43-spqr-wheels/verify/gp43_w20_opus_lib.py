#!/usr/bin/env python3
"""Wave 20A (Opus) -- plane-multigraph toolkit for the SPQR audit of Wave 13A Theorem 8 and for
pure-state / marked tests on -qc4 atom leaves.

Model (Wave 16C/18D).  Gamma is a 2-connected plane multigraph given by a rotation system.
  Q = radial graph: vertices V(Gamma) u F(Gamma), one Q-edge per corner (angle).
  G = M(Gamma) = Q^*: one vertex v_e per edge e of Gamma, one G-edge per corner.
  A tour of G  <->  a 2-colouring of V(Q) whose monochromatic ("mono") Q-subgraph is a forest;
  the G-edge of a corner is used iff the corner's Q-edge is bichromatic.
For an edge e = uv of Gamma with faces L, R, the Q-face of v_e is the 4-cycle u-L-v-R.
  P-mark at e (e replaced by a long parallel bundle):  Pr[u != v] >= 2/3   ("terminals differ")
  S-mark at e (e replaced by a long subdivided path):  Pr[L != R] >= 2/3   ("faces differ")
(The crossing probability of v_e along the chain axis of the substituted chain equals exactly these.)

All verdicts are exact: float HiGHS only proposes supports; Wave 13A's TourLP re-solves exactly and checks
every column's reduced cost with integer arithmetic.  Wave 13A's library is imported read-only.
"""
import os
import sys
from fractions import Fraction as F
from itertools import product
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w13_opus_4port_lib as L13  # noqa: E402  (read-only import)


# ------------------------------------------------------------------------------------- plane graphs
class Plane:
    """Plane multigraph.  edges[i] = (u, v); darts 2i (tail u) and 2i+1 (tail v);
    rot[v] = darts leaving v in cyclic order."""

    def __init__(self, n, edges, rot):
        self.n, self.edges, self.rot = n, list(edges), [list(r) for r in rot]
        m = len(edges)
        for v in range(n):
            for d in self.rot[v]:
                assert self.tail(d) == v
        assert sorted(d for r in self.rot for d in r) == list(range(2 * m))
        self._faces()

    def tail(self, d):
        u, v = self.edges[d >> 1]
        return u if d % 2 == 0 else v

    def head(self, d):
        return self.tail(d ^ 1)

    def _faces(self):
        pos = {}
        for v in range(self.n):
            for i, d in enumerate(self.rot[v]):
                pos[d] = (v, i)
        self.pos = pos
        face_of = [-1] * (2 * len(self.edges))
        faces = []
        for d0 in range(2 * len(self.edges)):
            if face_of[d0] >= 0:
                continue
            fid = len(faces); orb = []; d = d0
            while face_of[d] < 0:
                face_of[d] = fid; orb.append(d)
                r = d ^ 1; v, i = pos[r]
                d = self.rot[v][(i + 1) % len(self.rot[v])]
            faces.append(orb)
        self.faces, self.face_of = faces, face_of
        nf = len(faces)
        assert self.n - len(self.edges) + nf == 2, 'not a connected plane embedding (Euler)'
        # corners: at v between rot[v][i] and rot[v][i+1]; the corner lies in the face of rot[v][i+1]
        self.corners = []        # (v, face, dart_i, dart_i+1)
        self.corner_at = {}
        for v in range(self.n):
            r = self.rot[v]
            for i in range(len(r)):
                a, b = r[i], r[(i + 1) % len(r)]
                f = face_of[b]
                self.corner_at[(v, i)] = len(self.corners)
                self.corners.append((v, f, a, b))
        # Q
        self.nQ = self.n + nf
        self.Qedges = [(v, self.n + f) for (v, f, _, _) in self.corners]
        # for each edge e: (u, L, v, R) and the 4 corner ids in cyclic order uL, Lv, vR, Ru
        self.efaces = []
        self.ecorners = []
        for e, (u, v) in enumerate(self.edges):
            du, dv = 2 * e, 2 * e + 1
            fu = face_of[du]          # face to the "next" side of dart du ...
            fv = face_of[dv]
            # corner at u containing dart du as its *second* dart lies in face_of[du]
            vu, iu = pos[du]; ru = self.rot[u]
            c_u_prev = self.corner_at[(u, (iu - 1) % len(ru))]   # (rot[u][iu-1], du): face_of[du]
            c_u_next = self.corner_at[(u, iu)]                    # (du, rot[u][iu+1])
            vv, iv = pos[dv]; rv = self.rot[v]
            c_v_prev = self.corner_at[(v, (iv - 1) % len(rv))]   # face_of[dv]
            c_v_next = self.corner_at[(v, iv)]
            # faces: corner (u, iu) lies in face_of[rot[u][iu+1]] which is the face on the other side of du
            Lf = face_of[du]              # face containing dart du
            Rf = face_of[dv]              # face containing dart dv
            # identify which corners lie in Lf / Rf
            cu = {self.corners[c_u_prev][1]: c_u_prev, self.corners[c_u_next][1]: c_u_next}
            cv = {self.corners[c_v_prev][1]: c_v_prev, self.corners[c_v_next][1]: c_v_next}
            if Lf == Rf:
                raise ValueError('edge with the same face on both sides (bridge): Gamma not 2-connected')
            self.efaces.append((u, self.n + Lf, v, self.n + Rf))
            self.ecorners.append((cu[Lf], cv[Lf], cv[Rf], cu[Rf]))

    # --------------------------------------------------------------------------- medial graph G
    def medial(self):
        """G = M(Gamma): vertex e per edge; one G-edge per corner (joining the corner's two edges)."""
        Ged = [(a >> 1, b >> 1) for (_, _, a, b) in self.corners]
        return len(self.edges), Ged


def from_plantri(line):
    """plantri -a line 'n adj,adj,...' (rotation per vertex) -> Plane (simple graph)."""
    n, s = line.split()[:2]
    nbr = [[ord(ch) - 97 for ch in r] for r in s.split(',')]
    n = len(nbr)
    eid = {}; edges = []
    for u in range(n):
        for v in nbr[u]:
            if u < v and (u, v) not in eid:
                eid[(u, v)] = len(edges); edges.append((u, v))
    rot = []
    for u in range(n):
        r = []
        for v in nbr[u]:
            e = eid[(min(u, v), max(u, v))]
            r.append(2 * e if edges[e][0] == u else 2 * e + 1)
        rot.append(r)
    return Plane(n, edges, rot)


# ------------------------------------------------------------------------- 2-connected substitution
def substitute(P, e, kind, k):
    """Replace edge e of plane graph P by a parallel bundle (kind 'P') or a path (kind 'S') of k edges."""
    n, edges, rot = P.n, list(P.edges), [list(r) for r in P.rot]
    u, v = edges[e]
    if kind == 'P':
        # new parallel copies inserted right after dart 2e at u and right before dart 2e+1 at v
        for _ in range(k - 1):
            ne = len(edges); edges.append((u, v))
            iu = rot[u].index(2 * e); rot[u].insert(iu + 1, 2 * ne)
            iv = rot[v].index(2 * e + 1); rot[v].insert(iv, 2 * ne + 1)
        return Plane(n, edges, rot)
    # path: u - w1 - ... - w_{k-1} - v ; reuse edge e as (u, w1)
    prev = u; prevdart_at_v = None
    ws = list(range(n, n + k - 1))
    n2 = n + k - 1
    rot += [[] for _ in ws]
    edges[e] = (u, ws[0])
    # dart 2e still tails at u; dart 2e+1 now tails at w1
    iv = rot[v].index(2 * e + 1)
    rot[ws[0]].append(2 * e + 1)
    for j in range(len(ws)):
        a = ws[j]; b = ws[j + 1] if j + 1 < len(ws) else v
        ne = len(edges); edges.append((a, b))
        rot[a].append(2 * ne)
        if b == v:
            rot[v][iv] = 2 * ne + 1
        else:
            rot[b].append(2 * ne + 1)
    return Plane(n2, edges, rot)


# ------------------------------------------------------------------------------- colourings / tours
def components_vec(nQ, Qedges, colors_bits, mono):
    """Vectorised component labels of the mono subgraph for many colourings (rows)."""
    N = colors_bits.shape[0]
    lab = np.tile(np.arange(nQ, dtype=np.int32), (N, 1))
    changed = True
    while changed:
        changed = False
        for k, (a, b) in enumerate(Qedges):
            m = mono[:, k]
            if not m.any():
                continue
            la, lb = lab[:, a], lab[:, b]
            mn = np.minimum(la, lb)
            upd = m & (la != lb)
            if upd.any():
                changed = True
                lab[upd, a] = mn[upd]; lab[upd, b] = mn[upd]
        # pointer jumping
        for _ in range(3):
            lab = np.take_along_axis(lab, lab, axis=1)
    return lab


def valid_colourings(P, fix0=None):
    """All 2-colourings of V(Q) (colour of Q-vertex fix0 normalised to 0) whose mono subgraph is a forest.
    Returns (bits [N x nQ] uint8, mono [N x |Qedges|] bool, labels)."""
    nQ = P.nQ
    if fix0 is None:
        fix0 = 0
    free = [q for q in range(nQ) if q != fix0]
    assert nQ <= 26, 'too large for exhaustive colouring'
    N = 1 << len(free)
    idx = np.arange(N, dtype=np.int64)
    bits = np.zeros((N, nQ), dtype=np.uint8)
    for j, q in enumerate(free):
        bits[:, q] = (idx >> j) & 1
    A = np.array([a for a, _ in P.Qedges]); B = np.array([b for _, b in P.Qedges])
    mono = bits[:, A] == bits[:, B]
    lab = components_vec(nQ, P.Qedges, bits, mono)
    ncomp = np.array([len(set(r)) for r in lab]) if N <= 4096 else _count_distinct(lab)
    forest = mono.sum(axis=1) == nQ - ncomp
    return bits[forest], mono[forest], lab[forest]


def _count_distinct(lab):
    s = np.sort(lab, axis=1)
    return 1 + (s[:, 1:] != s[:, :-1]).sum(axis=1)


# leaf boundary states at a reference edge e* with Q-face (u, L, v, R), ports = Q-edges uL, Lv, vR, Ru
# indices 0..5 pairs (as Wave 13A PAIRS), 6 J, 7 P1(01|23), 8 P2(03|12)
def leaf_states(P, estar, bits, lab):
    u, Lq, v, Rq = P.efaces[estar]
    cyc = [u, Lq, v, Rq]
    col = bits[:, cyc].astype(np.int8)
    bic = np.stack([col[:, i] != col[:, (i + 1) % 4] for i in range(4)], axis=1)  # port i used
    st = np.full(bits.shape[0], -1, dtype=np.int64)
    nb = bic.sum(axis=1)
    for s, (a, b) in enumerate(L13.PAIRS):
        sel = (nb == 2) & bic[:, a] & bic[:, b]
        st[sel] = s
    four = nb == 4
    # ports 0 (uL) and 1 (Lv) meet at L; ports 2,3 at R.  If L~R mono-connected the tour separates u from v:
    # components {ports 3,0} (around u) and {1,2} (around v) -> P2(03|12).  If u~v: {0,1} and {2,3} -> P1.
    LR = lab[:, Lq] == lab[:, Rq]
    UV = lab[:, u] == lab[:, v]
    st[four & ~LR & ~UV] = L13.J
    st[four & UV] = L13.P1
    st[four & LR] = L13.P2
    assert not (four & UV & LR).any()
    assert (st >= 0).all()
    return st


def internal_corner_ids(P, estar):
    return [c for c in range(len(P.corners)) if c not in set(P.ecorners[estar])]


def exact_max_z(st_sel, feats, coefs):
    """max z s.t. law on the given columns, sum feats[:,k]*lam >= coefs[k]*z for all k.  Exact (TourLP).
    feats: int matrix [ncol x K] (0/1); coefs: list of Fractions (target levels)."""
    ncol, K = feats.shape
    st = np.zeros(ncol, dtype=np.int64)
    lp = L13.TourLP(st, feats.astype(np.int64), 1)
    lp.add('eq', state_coef=[1] + [0] * 9, b=1)
    for k in range(K):
        uc = [0] * K; uc[k] = -1
        lp.add('ub', use_coef=uc, zcoef=[coefs[k]], b=0)
    # z <= 3 keeps the LP bounded
    lp.add('ub', zcoef=[1], b=3)
    lp.cz = [F(-1)]
    r = lp.solve_exact()
    if r['status'] != 'opt':
        return None, r
    return -r['obj'], r


def leaf_features(P, estar, bits, mono, marks):
    """Columns: mono indicator of each internal corner; then one column per mark (e, 'P'|'S')."""
    ints = internal_corner_ids(P, estar)
    cols = [mono[:, ints].astype(np.int64)]
    coefs = [F(1, 3)] * len(ints)
    for e, kind in marks:
        u, Lq, v, Rq = P.efaces[e]
        if kind == 'P':
            c = bits[:, u] != bits[:, v]
        else:
            c = bits[:, Lq] != bits[:, Rq]
        cols.append(c.astype(np.int64)[:, None]); coefs.append(F(2, 3))
    return np.hstack(cols), coefs


# --------------------------------------------------------------------------------- small examples
def K4():
    return from_plantri('4 bcd,adc,abd,acb')


def plantri_lines(flags, n):
    import subprocess
    out = subprocess.run(['/tmp/plantri_dl/plantri55/plantri', flags, str(n)], capture_output=True, text=True)
    return [l for l in out.stdout.splitlines() if l.strip() and l[0].isdigit()]


# ------------------------------------------------------------------ fast exact feasibility certificate
def certify_min_t(st, feats, eq_rows, ub_rows):
    """Generic LP over columns j (a law lam_j >= 0) plus a relaxation variable t >= 0:
        eq rows:  sum_j a_s[st_j] lam_j (+ sum_j f_j . uc) = b           (no t)
        ub rows:  sum_j (sc[st_j] + feats_j . uc) lam_j - g * t <= b
    eq_rows / ub_rows: lists of (state_coef[10] or None, use_coef[K] or None, b[, g]) with Fractions b, g.
    Returns ('pass', witness dict) with an EXACT rational witness at t = 0 (re-verified here), or
            ('value', exact t*) from Wave 13A's exact column generation (reduced costs checked in integers),
            or ('infeasible', None) if the eq rows alone cannot be met."""
    from scipy.optimize import linprog
    nT = len(st)
    K = feats.shape[1]

    def rowvec(sc, uc):
        v = np.zeros(nT, dtype=np.int64)
        if sc is not None:
            v += np.array(list(sc) + [0] * (10 - len(sc)), dtype=np.int64)[st]
        if uc is not None:
            v += feats @ np.array(uc, dtype=np.int64)
        return v
    Aeq = np.array([rowvec(r[0], r[1]) for r in eq_rows]) if eq_rows else np.zeros((0, nT), dtype=np.int64)
    beq = [F(r[2]) for r in eq_rows]
    Aub = np.array([rowvec(r[0], r[1]) for r in ub_rows]) if ub_rows else np.zeros((0, nT), dtype=np.int64)
    bub = [F(r[2]) for r in ub_rows]
    gub = [F(r[3]) if len(r) > 3 else F(0) for r in ub_rows]
    c = np.r_[np.zeros(nT), 1.0]
    A1 = np.hstack([Aub.astype(float), -np.array([[float(g)] for g in gub]) if ub_rows else np.zeros((0, 1))])
    A2 = np.hstack([Aeq.astype(float), np.zeros((len(eq_rows), 1))])
    res = linprog(c, A_ub=A1 if ub_rows else None, b_ub=[float(b) for b in bub] if ub_rows else None,
                  A_eq=A2 if eq_rows else None, b_eq=[float(b) for b in beq] if eq_rows else None,
                  bounds=[(0, None)] * (nT + 1), method='highs')
    if res.status == 2:
        return 'infeasible', None
    assert res.status == 0, res.message
    if res.x[-1] < 1e-9:
        supp = np.nonzero(res.x[:nT] > 1e-12)[0]
        for attempt in range(3):
            cols = supp.tolist()
            A_ub = [[F(int(Aub[r, j])) for j in cols] for r in range(len(ub_rows))]
            A_eq = [[F(int(Aeq[r, j])) for j in cols] for r in range(len(eq_rows))]
            stx, x, _, _, _ = L13.exact_simplex([F(0)] * len(cols), A_ub, bub, A_eq, beq)
            if stx == 'opt':
                lam = {cols[k]: x[k] for k in range(len(cols)) if x[k] != 0}
                # independent exact re-verification of every row at t = 0
                for r in range(len(eq_rows)):
                    assert sum(int(Aeq[r, j]) * w for j, w in lam.items()) == beq[r]
                for r in range(len(ub_rows)):
                    assert sum(int(Aub[r, j]) * w for j, w in lam.items()) <= bub[r]
                assert all(w > 0 for w in lam.values())
                return 'pass', lam
            # widen the support with the next-largest float columns
            order = np.argsort(-res.x[:nT])
            supp = np.unique(np.r_[supp, order[:len(supp) * 2 + 20]])
    # exact optimum via Wave 13A column generation
    lp = L13.TourLP(st, feats, 1)
    for r in eq_rows:
        lp.add('eq', state_coef=r[0], use_coef=r[1], b=r[2])
    for r in ub_rows:
        lp.add('ub', state_coef=r[0], use_coef=r[1], zcoef=[-(F(r[3]) if len(r) > 3 else F(0))], b=r[2])
    lp.cz = [F(1)]
    rr = lp.solve_exact()
    if rr['status'] != 'opt':
        return 'infeasible', None
    return ('pass', rr['lam']) if rr['obj'] == 0 else ('value', rr['obj'])
