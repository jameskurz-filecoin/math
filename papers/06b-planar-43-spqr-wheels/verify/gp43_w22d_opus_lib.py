#!/usr/bin/env python3
"""Wave 22D (Opus): typed-interface engine for the structure-aware R-Transfer test.

Setting (Wave 18D / 20A).  A piece is a plane graph Gamma with a reference edge e*; its ports are the four
corners of e*; its boundary Q-vertices are (u, L, v, R) = P.efaces[e*].  A law on 2-colourings of V(Q)
(plus the four-port choices of the typed children) realises a 9-state law mu on the piece's uniform
boundary states (Wave 18D section 2) in frame S (rails = faces L, R) or P (rails = terminals u, v).

Every edge e != e* carries a child type:
  'e'              real edge (no internal corner; any of its 7 non-joined states);
  ('pl', fr)       a plain long chain in frame fr in {'S','P'} (fr = 'S': long subdivided path, rails = faces;
                   'P': long parallel bundle, rails = terminals).  Long-chain limit realisable set:
                   {EJ = 0, Pr[child rails differ] >= 2/3}; J and RJ free, so in a four-port state the child
                   sits in J (no chord) -- a chord can only hurt validity.  (Finite chains realise more.)
  ('fam', fr, H)   a child whose 9-state law (in its own frame fr) must satisfy the exact H-rep H
                   (list of (coef[9], sense in {'ge','eq'}, rhs)).  In a four-port state the column chooses
                   J (no chord) or RJ (rail chord); EJ is never used (all families here have EJ = 0).
Validity of a column: mono(c) + chords is a forest (Wave 20A RT, with ports included as in RT).
Internal corners (all but the 4 of e*) must be mono with probability >= 1/3.

Target semantics ("up to RJ -> J", Lemma 18D'): realised law mu' equals mu off {J, RJ},
mu'(J) + mu'(RJ) = mu(J) + mu(RJ) and mu'(RJ) <= mu(RJ).  A child that gives J where RJ was asked only
removes a chord, so the parent stays valid and at worst turns its own RJ into J.  With EJ = 0 everywhere
this is closed under composition.

Exactness: float HiGHS proposes; every verdict is re-certified exactly (exact primal witness on the
support re-verified row by row, or Wave 13A exact column generation with integer reduced costs).
"""
import os
import sys
from fractions import Fraction as F
from itertools import product
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w20_opus_lib as W          # noqa: E402  (read-only import)
import gp43_w13_opus_4port_lib as L13  # noqa: E402  (read-only import)

UST = ['Eq1', 'Eq2', 'D=', 'Dx', 'h1', 'h2', 'J', 'RJ', 'EJ']
U = {s: i for i, s in enumerate(UST)}
T3 = F(1, 3)
T23 = F(2, 3)


def law(**kw):
    v = [F(0)] * 9
    for k, x in kw.items():
        v[U[k.replace('Deq', 'D=')]] += F(x)
    return v


NAMED = {
    'nu': law(Eq1=T3, Eq2=T3, RJ=T3),
    'Vsym': law(Deq=T3, Dx=T3, RJ=T3),
    'U0': law(Eq2=T3, Dx=T3, h1=T3), 'U1': law(Eq2=T3, Deq=T3, h2=T3),
    'U2': law(Eq1=T3, Dx=T3, h2=T3), 'U3': law(Eq1=T3, Deq=T3, h1=T3),
}

# port mono functionals (ports (e1,r1),(e1,r2),(e2,r1),(e2,r2)) on the 9 uniform states
PORTS = [
    [1, 0, 1, 0, 1, 0, 0, 0, 0],   # (e1,r1): Eq1 + D= + h1
    [0, 1, 0, 1, 1, 0, 0, 0, 0],   # (e1,r2): Eq2 + Dx + h1
    [1, 0, 0, 1, 0, 1, 0, 0, 0],   # (e2,r1): Eq1 + Dx + h2
    [0, 1, 1, 0, 0, 1, 0, 0, 0],   # (e2,r2): Eq2 + D= + h2
]
RAILS = [1, 1, 1, 1, 0, 0, 0, 0, 0]
ENDS = [0, 0, 1, 1, 1, 1, 0, 0, 0]

# Klein symmetries of a frame: swap rails (r1<->r2), swap ends (e1<->e2)
SWAP_R = {'Eq1': 'Eq2', 'Eq2': 'Eq1', 'D=': 'Dx', 'Dx': 'D=', 'h1': 'h1', 'h2': 'h2', 'J': 'J', 'RJ': 'RJ', 'EJ': 'EJ'}
SWAP_E = {'Eq1': 'Eq1', 'Eq2': 'Eq2', 'D=': 'Dx', 'Dx': 'D=', 'h1': 'h2', 'h2': 'h1', 'J': 'J', 'RJ': 'RJ', 'EJ': 'EJ'}


def perm_vec(v, mp):
    out = [F(0)] * 9
    for s, x in zip(UST, v):
        out[U[mp[s]]] += x
    return out


def klein_orbit(v):
    a = perm_vec(v, SWAP_R); b = perm_vec(v, SWAP_E); c = perm_vec(a, SWAP_E)
    return [list(v), a, b, c]


def gp_H():
    """Wave 18D G_p (exact H-rep), ports included."""
    H = [([0] * 6 + [1, 0, 0], 'eq', F(0)), ([0] * 8 + [1], 'eq', F(0)),
         ([1, 1, 0, 0, -1, -1, 0, 0, 0], 'eq', F(0)), (RAILS, 'eq', T23)]
    H += [(p, 'ge', T3) for p in PORTS]
    H += [([1 if j == i else 0 for j in range(9)], 'ge', F(0)) for i in range(9)]
    return H


# --------------------------------------------------------------------------------- typed piece engine
class TypedPiece:
    """Columns = (colouring of V(Q) with Q-vertex 0 fixed to 0, four-port choice of every typed child)."""

    def __init__(self, P, estar, tau):
        self.P, self.es, self.tau = P, estar, dict(tau)
        nQ = P.nQ
        free = list(range(1, nQ))
        N = 1 << len(free)
        idx = np.arange(N, dtype=np.int64)
        bits = np.zeros((N, nQ), dtype=np.uint8)
        for j, q in enumerate(free):
            bits[:, q] = (idx >> j) & 1
        A = np.array([a for a, _ in P.Qedges]); B = np.array([b for _, b in P.Qedges])
        mono = bits[:, A] == bits[:, B]
        ef = np.array(P.efaces)
        cu, cL, cv, cR = (bits[:, ef[:, k]] for k in range(4))
        four = (cu == cv) & (cL == cR) & (cu != cL)
        # pre-filter: mono graph alone must be a forest
        lab = W.components_vec(nQ, P.Qedges, bits, mono)
        ok = mono.sum(axis=1) == nQ - W._count_distinct(lab)
        bits, mono, four = bits[ok], mono[ok], four[ok]
        self.ints = W.internal_corner_ids(P, estar)
        typed = [e for e in range(len(P.edges)) if e != estar and tau[e] != 'e']
        cols_bits, cols_choice = [], []
        for r in range(bits.shape[0]):
            b = bits[r]
            # union-find on mono graph
            par = list(range(nQ))

            def find(x, par=par):
                while par[x] != x:
                    par[x] = par[par[x]]; x = par[x]
                return x
            for k, (a, c) in enumerate(P.Qedges):
                if mono[r, k]:
                    ra, rc = find(a), find(c)
                    par[ra] = rc
            fp = [e for e in typed if four[r, e]]
            opts = []
            for e in fp:
                t = tau[e]
                if t[0] == 'pl':
                    opts.append(('J',))
                else:
                    o = []
                    if t[3]['J']:
                        o.append('J')
                    if t[3]['RJ']:
                        o.append('RJ')
                    if t[3].get('EJ'):
                        o.append('EJ')
                    opts.append(tuple(o))
            if any(len(o) == 0 for o in opts):
                continue
            # DFS over choices with incremental forest check
            res = []

            def dfs(i, par, choice):
                if i == len(fp):
                    res.append((dict(choice), list(par)))
                    return
                e = fp[i]
                for o in opts[i]:
                    if o == 'J':
                        choice[e] = 'J'; dfs(i + 1, par, choice)
                    else:
                        u, Lq, v, Rq = P.efaces[e]
                        rail = (Lq, Rq) if tau[e][1] == 'S' else (u, v)
                        endp = (u, v) if tau[e][1] == 'S' else (Lq, Rq)
                        a, c = rail if o == 'RJ' else endp
                        p2 = list(par)

                        def f2(x, p2=p2):
                            while p2[x] != x:
                                p2[x] = p2[p2[x]]; x = p2[x]
                            return x
                        ra, rc = f2(a), f2(c)
                        if ra == rc:
                            continue
                        p2[ra] = rc
                        choice[e] = o; dfs(i + 1, p2, choice)
                choice.pop(e, None)
            dfs(0, par, {})
            for ch, pr in res:
                cols_bits.append(r); cols_choice.append((ch, pr))
        self.bits = bits[cols_bits]
        self.mono = mono[cols_bits]
        self.four = four[cols_bits]
        self.choice = [c for c, _ in cols_choice]
        roots = np.array([[self._find(pr, q) for q in range(nQ)] for _, pr in cols_choice], dtype=np.int64) \
            if cols_choice else np.zeros((0, nQ), dtype=np.int64)
        self.lab = roots
        self.typed = typed
        self.N = len(cols_bits)

    @staticmethod
    def _find(par, x):
        while par[x] != x:
            x = par[x]
        return x

    def states(self, frame, e=None):
        """Uniform state (0..8) of the piece (e None) or of child e, in the given frame, per column."""
        P = self.P
        es = self.es if e is None else e
        u, Lq, v, Rq = P.efaces[es]
        r1, r2, e1, e2 = (Lq, Rq, u, v) if frame == 'S' else (u, v, Lq, Rq)
        b = self.bits
        R1, R2, E1, E2 = b[:, r1], b[:, r2], b[:, e1], b[:, e2]
        s = np.full(self.N, -1, dtype=np.int64)
        rd = R1 != R2
        s[rd & (E1 == R1) & (E2 == R1)] = U['Eq1']
        s[rd & (E1 == R2) & (E2 == R2)] = U['Eq2']
        s[rd & (E1 == R1) & (E2 == R2)] = U['D=']
        s[rd & (E1 == R2) & (E2 == R1)] = U['Dx']
        rs = ~rd
        s[rs & (E1 == R1) & (E2 != R1)] = U['h1']
        s[rs & (E2 == R1) & (E1 != R1)] = U['h2']
        fp = rs & (E1 == E2) & (E1 != R1)
        if e is None:
            rj = self.lab[:, r1] == self.lab[:, r2]
            ej = self.lab[:, e1] == self.lab[:, e2]
            s[fp & rj] = U['RJ']; s[fp & ej] = U['EJ']; s[fp & ~rj & ~ej] = U['J']
        else:
            ch = np.array([1 if c.get(e) == 'RJ' else 0 for c in self.choice], dtype=bool)
            ce = np.array([1 if c.get(e) == 'EJ' else 0 for c in self.choice], dtype=bool)
            s[fp & ch] = U['RJ']; s[fp & ce] = U['EJ']; s[fp & ~ch & ~ce] = U['J']
        return s

    # ------------------------------------------------------------------ LP rows
    def connector_mask(self, j):
        """Columns in which Gamma-vertex j has every corner mono (j joins the two rails: a 'connector')."""
        cs = [c for c, (v, _, _, _) in enumerate(self.P.corners) if v == j]
        return self.mono[:, cs].all(axis=1)

    def build(self, frame, relax_rows=True, free=None):
        """Common rows.  Returns (st, feats, ub_rows(with relax), eq_rows_extra).
        free: optional Gamma-vertex that must never be a connector (insertion-lemma seeds)."""
        st = self.states(frame)
        okc = st >= 0
        if free is not None:
            okc &= ~self.connector_mask(free)
        keep = np.nonzero(okc)[0]
        feats = [self.mono[keep][:, self.ints].astype(np.int64)]
        ub = []
        ni = len(self.ints)
        K = 0
        blocks = []
        for e in self.typed:
            t = self.tau[e]
            u, Lq, v, Rq = self.P.efaces[e]
            if t[0] == 'pl':
                if t[1] == 'S':
                    c = self.bits[keep][:, Lq] != self.bits[keep][:, Rq]
                else:
                    c = self.bits[keep][:, u] != self.bits[keep][:, v]
                blocks.append(('pl', e, c.astype(np.int64)[:, None]))
            else:
                cs = self.states(t[1], e)[keep]
                oh = np.zeros((len(keep), 9), dtype=np.int64)
                oh[np.arange(len(keep)), cs] = 1
                blocks.append(('fam', e, oh))
        for _, _, blk in blocks:
            feats.append(blk)
        feats = np.hstack(feats)
        K = feats.shape[1]
        for k in range(ni):
            uc = [0] * K; uc[k] = -1; ub.append((None, uc, -T3, 1))
        off = ni
        eqx = []
        for kind, e, blk in blocks:
            if kind == 'pl':
                uc = [0] * K; uc[off] = -1; ub.append((None, uc, -T23, 1))
                off += 1
            else:
                H = self.tau[e][2]
                for coef, sense, rhs in H:
                    # scale the row to integer coefficients (exact)
                    den = 1
                    for x in list(coef) + [rhs]:
                        d = F(x).denominator
                        den = den * d // __import__('math').gcd(den, d)
                    coef = [F(x) * den for x in coef]; rhs = F(rhs) * den
                    uc = [0] * K
                    for s in range(9):
                        assert coef[s].denominator == 1
                        uc[off + s] = int(coef[s])
                    if sense == 'ge':
                        ub.append((None, [-x for x in uc], -F(rhs), 1))
                    else:
                        eqx.append((None, uc, F(rhs)))
                off += 9
        return st[keep], feats, ub, eqx

    def test(self, frame, mu, relax=True, free=None):
        """min t s.t. realise mu (up to RJ->J) with all inequality rows relaxed by t.  Exact.
        Returns ('pass', witness) / ('value', t*) / ('infeasible', None)."""
        st, feats, ub, eqx = self.build(frame, free=free)
        eq = list(eqx)
        for s in range(9):
            if s in (U['J'], U['RJ']):
                continue
            sc = [0] * 10; sc[s] = 1
            eq.append((sc, None, mu[s]))
        sc = [0] * 10; sc[U['J']] = 1; sc[U['RJ']] = 1
        eq.append((sc, None, mu[U['J']] + mu[U['RJ']]))
        ub2 = list(ub)
        sc = [0] * 10; sc[U['RJ']] = 1
        ub2.append((sc, None, mu[U['RJ']], 0))        # RJ realised <= RJ asked (not relaxed)
        return W.certify_min_t(st, feats, eq, ub2)


def tau_types(fr_fam):
    """helper: family child type tuple.  fr_fam = (frame, H, allowJ, allowRJ)."""
    fr, H, aj, arj = fr_fam
    return ('fam', fr, H, {'J': aj, 'RJ': arj})


def K4():
    return W.K4()


def cycle_piece(k):
    """Series chain of k children closed by e*: Gamma = cycle C_{k+1}; e* = edge 0.  Frame 'S' = series."""
    n = k + 1
    edges = [(i, (i + 1) % n) for i in range(n)]
    rot = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        rot[a].append(2 * i); rot[b].append(2 * i + 1)
    return W.Plane(n, edges, rot)


def bundle_piece(k):
    """Parallel bundle of k children closed by e*: Gamma = theta with k+1 parallel edges; e* = edge 0."""
    edges = [(0, 1)] * (k + 1)
    rot = [[2 * i for i in range(k + 1)], [2 * i + 1 for i in reversed(range(k + 1))]]
    return W.Plane(2, edges, rot)


# ------------------------------------------------------------------ fast exact membership test
def _rows_to_mats(st, feats, eq_rows, ub_rows):
    n = len(st)

    def rowvec(sc, uc):
        v = np.zeros(n, dtype=np.int64)
        if sc is not None:
            v += np.array(list(sc)[:9] + [0] * (9 - len(list(sc)[:9])), dtype=np.int64)[st]
        if uc is not None:
            v += feats @ np.array(uc, dtype=np.int64)
        return v
    Aeq = np.array([rowvec(r[0], r[1]) for r in eq_rows], dtype=np.int64).reshape(len(eq_rows), n)
    beq = [F(r[2]) for r in eq_rows]
    Aub = np.array([rowvec(r[0], r[1]) for r in ub_rows], dtype=np.int64).reshape(len(ub_rows), n)
    bub = [F(r[2]) for r in ub_rows]
    g = np.array([int(F(r[3])) if len(r) > 3 else 0 for r in ub_rows], dtype=np.int64)
    # append the relaxation variable t (column n): row - g t <= b
    Aub = np.hstack([Aub, -g[:, None]])
    Aeq = np.hstack([Aeq, np.zeros((Aeq.shape[0], 1), dtype=np.int64)])
    return Aub, bub, Aeq, beq


def test_fast(tp, frame, mu, free=None):
    """Exact min t (same LP as TypedPiece.test) via the fast exact path.  ('pass', t=0) / ('value', t*) /
    ('infeasible', None)."""
    import gp43_w22d_opus_xlp as XL
    import gp43_w22d_opus_poly as PO
    st, feats, ub, eqx = tp.build(frame, free=free)
    eq = list(eqx)
    for s in range(9):
        if s in (U['J'], U['RJ']):
            continue
        sc = [0] * 10; sc[s] = 1
        eq.append((sc, None, mu[s]))
    sc = [0] * 10; sc[U['J']] = 1; sc[U['RJ']] = 1
    eq.append((sc, None, mu[U['J']] + mu[U['RJ']]))
    sc = [0] * 10; sc[U['RJ']] = 1
    ub2 = list(ub) + [(sc, None, mu[U['RJ']], 0)]
    Aub, bub, Aeq, beq = _rows_to_mats(st, feats, eq, ub2)
    c = [0] * len(st) + [1]
    r = XL.exact_lp_min(c, Aub, bub, Aeq, beq, fallback=PO.exact_lp_min_slow)
    if r[0] == 'infeasible':
        return 'infeasible', None
    assert r[0] == 'opt', r[0]
    return ('pass', r[2]) if r[1] == 0 else ('value', r[1])


# 90-degree frame rotation (frame S coordinates <-> frame P coordinates of the same piece):
# Eq1<->h1, Eq2<->h2, D=, Dx, J fixed, RJ<->EJ.  An involution.
RHO = {'Eq1': 'h1', 'h1': 'Eq1', 'Eq2': 'h2', 'h2': 'Eq2', 'D=': 'D=', 'Dx': 'Dx', 'J': 'J', 'RJ': 'EJ', 'EJ': 'RJ'}


def rho(v):
    return perm_vec(v, RHO)
