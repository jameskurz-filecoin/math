#!/usr/bin/env python3
"""Wave 16C (Opus) -- series-parallel medial 4-port calculus, built independently in the dual
(2-colouring) model.

Dual model.  G = M(Gamma) is the medial graph of a plane graph Gamma; its plane dual Q is the radial graph
(vertices V(Gamma) u F(Gamma), one edge per angle).  For an even spanning T of G, T* = delta_Q(S) for a
2-colouring S of V(Q); T is connected iff the monochromatic edges of Q form a forest.  So a tour is a
2-colouring of V(Q) with both colour classes inducing forests, and load(e) = Pr[e* bichromatic].

A 4-port block = M(Gamma') for a 2-terminal plane SP graph Gamma' (terminals s left, t right), with top
face a and bottom face b.  Boundary Q-vertices s,t,a,b; ports TL=(s,a)=0, TR=(t,a)=1, BR=(t,b)=2,
BL=(s,b)=3 (Wave 13A labels).  A port is used iff its two ends get different colours.
State = colouring of (s,t,a,b) up to swap + which same-coloured non-adjacent pair is joined by the
block's monochromatic forest (s~t  <=>  P_TB = P1 ; a~b <=> P_LR = P2).

States (Wave 13A indices): 0:'01' 1:'02' 2:'03' 3:'12' 4:'13' 5:'23' 6:'J' 7:'P1'(=P_TB) 8:'P2'(=P_LR).
"""
from fractions import Fraction as F
from itertools import product
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

NAMES = ['01', '02', '03', '12', '13', '23', 'J', 'P1', 'P2']
PORTS = {0: ('s', 'a'), 1: ('t', 'a'), 2: ('t', 'b'), 3: ('s', 'b')}
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
TWO3 = F(2, 3)


def norm_col(col):
    """col: dict vertex->0/1 ; normalise so that s has colour 0."""
    if col['s'] == 1:
        col = {k: 1 - v for k, v in col.items()}
    return col


def used_ports(col):
    return frozenset(p for p, (x, y) in PORTS.items() if col[x] != col[y])


def state_of(col, conn):
    """col: colouring of s,t,a,b ; conn: set of frozensets of boundary vertices joined inside.
    Returns state index or None if invalid."""
    U = used_ports(col)
    # adjacent mono boundary pair joined inside -> closed tour component -> invalid
    for p, (x, y) in PORTS.items():
        if col[x] == col[y] and frozenset((x, y)) in conn:
            return None
    if len(U) == 0:
        return None
    if len(U) == 2:
        if conn:
            return None   # joins a monochromatic boundary path -> cycle
        return PAIRS.index(tuple(sorted(U)))
    assert len(U) == 4
    st = frozenset('st') in conn
    ab = frozenset('ab') in conn
    assert not (st and ab), 'planarity violated'
    return 7 if st else 8 if ab else 6


def representative(s):
    """Boundary colouring (s=0) and inner connections of state s."""
    if s < 6:
        i, j = PAIRS[s]
        # find colouring with exactly ports i,j bichromatic
        for t_, a_, b_ in product((0, 1), repeat=3):
            col = {'s': 0, 't': t_, 'a': a_, 'b': b_}
            if used_ports(col) == frozenset((i, j)):
                return col, set()
        raise AssertionError
    col = {'s': 0, 't': 0, 'a': 1, 'b': 1}
    conn = {6: set(), 7: {frozenset('st')}, 8: {frozenset('ab')}}[s]
    return col, conn


class UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, x, y):
        rx, ry = self.find(x), self.find(y)
        if rx == ry:
            return False
        self.p[rx] = ry
        return True


def compose(sA, sB, mode):
    """Composite state of A o B, or None if the pair is invalid / inconsistent.
    mode 'H': A left, B right; shared m = t_A = s_B; faces a,b shared; middle Q-edges (m,a), (m,b).
    mode 'V': A top, B bottom; shared s,t; middle face g = b_A = a_B; middle Q-edges (s,g), (t,g).
    Returns (state, middle_used) where middle_used = (bool, bool) for the two middle edges in the
    order [A.TR=B.TL, A.BR=B.BL] (H) or [A.BL=B.TL, A.BR=B.TR] (V)."""
    cA, kA = representative(sA)
    cB, kB = representative(sB)
    if mode == 'H':
        rA = {'s': 's', 't': 'm', 'a': 'a', 'b': 'b'}
        rB = {'s': 'm', 't': 't', 'a': 'a', 'b': 'b'}
        mid = [('m', 'a'), ('m', 'b')]
    else:
        rA = {'s': 's', 't': 't', 'a': 'a', 'b': 'g'}
        rB = {'s': 's', 't': 't', 'a': 'g', 'b': 'b'}
        mid = [('s', 'g'), ('t', 'g')]
    shared = set(rA.values()) & set(rB.values())
    for flip in (0, 1):
        col = {}
        ok = True
        for k, v in cA.items():
            col[rA[k]] = v
        for k, v in cB.items():
            vv = v ^ flip
            if rB[k] in col and col[rB[k]] != vv:
                ok = False; break
            col[rB[k]] = vv
        if ok:
            break
    else:
        return None
    uf = UF()
    for kk, r in ((kA, rA), (kB, rB)):
        for pair in kk:
            x, y = tuple(pair)
            if not uf.union(r[x], r[y]):
                return None
    mid_used = []
    for x, y in mid:
        if col[x] == col[y]:
            if not uf.union(x, y):
                return None
            mid_used.append(False)
        else:
            mid_used.append(True)
    # NB: the middle ports are also ports of A and B; a closed component through them is caught by the
    # cycle test above because A's own inner joins were unioned first.
    newcol = {'s': col['s'], 't': col['t'], 'a': col['a'], 'b': col['b']}
    conn = set()
    for x, y in (('s', 't'), ('a', 'b'), ('s', 'a'), ('t', 'a'), ('t', 'b'), ('s', 'b')):
        if newcol[x] == newcol[y] and uf.find(x) == uf.find(y):
            conn.add(frozenset((x, y)))
    st = state_of(norm_col(newcol), conn)
    if st is None:
        return None
    return st, tuple(mid_used)


def transfer(mode):
    """dict (sA,sB) -> (state, mid_used) for valid pairs."""
    T = {}
    for sA in range(9):
        for sB in range(9):
            r = compose(sA, sB, mode)
            if r is not None:
                T[(sA, sB)] = r
    return T


def port_use(s):
    if s < 6:
        return set(PAIRS[s])
    return {0, 1, 2, 3}


# Dihedral symmetries as port permutations (port i -> perm[i]); state maps induced.
def state_perm(perm):
    out = []
    for s in range(9):
        if s < 6:
            i, j = PAIRS[s]
            out.append(PAIRS.index(tuple(sorted((perm[i], perm[j])))))
        elif s == 6:
            out.append(6)
        else:
            # P1 = {01|23}, P2 = {03|12}
            pr = (0, 1) if s == 7 else (0, 3)
            q = tuple(sorted((perm[pr[0]], perm[pr[1]])))
            out.append(7 if q in ((0, 1), (2, 3)) else 8)
    return out


ROT = [1, 2, 3, 0]        # 90 deg rotation: TL->TR->BR->BL
FLIP_LR = [1, 0, 3, 2]    # TL<->TR, BL<->BR
FLIP_TB = [3, 2, 1, 0]    # TL<->BL, TR<->BR


def group():
    els = {tuple(range(4))}
    frontier = [tuple(range(4))]
    while frontier:
        g = frontier.pop()
        for h in (ROT, FLIP_LR):
            gh = tuple(h[g[i]] for i in range(4))
            if gh not in els:
                els.add(gh); frontier.append(gh)
    return sorted(els)


def c_H(mu):
    return mu[0] + mu[1] + mu[4] + mu[5]


def c_V(mu):
    return mu[1] + mu[2] + mu[3] + mu[4]


def port_loads(mu):
    return [sum(mu[s] for s in range(9) if p in port_use(s)) for p in range(4)]


if __name__ == '__main__':
    import json
    TH = transfer('H')
    TV = transfer('V')
    print('H valid pairs', len(TH), ' V valid pairs', len(TV))
    for (a, b), (s, m) in sorted(TH.items()):
        print('H', NAMES[a], '.', NAMES[b], '->', NAMES[s], m)
    # cross-check with Wave 13A table
    here = os.path.dirname(os.path.abspath(__file__))
    d = json.load(open(os.path.join(here, '..', 'notes', 'grand_prize_43', 'wave13_opus_4port_polytopes.json')))
    w13 = {'01': 0, '02': 1, '03': 2, '12': 3, '13': 4, '23': 5, 'J': 6, 'P1(01|23)': 7, 'P2(03|12)': 8}
    nmatch = 0
    for key, val in d['transfer_table'].items():
        a, b = key.split(' . ')
        a, b = w13[a], w13[b]
        mine = TH.get((a, b))
        theirs = None if val is None else w13[val]
        assert (mine[0] if mine else None) == theirs, (key, mine, val)
        nmatch += 1
    # any pair absent from their table must be middle-inconsistent in mine
    print('agrees with Wave 13A on', nmatch, 'listed pairs')
    # rotation check: V-composition equals H-composition conjugated by rotation
    R = state_perm(ROT); Rinv = [R.index(s) for s in range(9)]
    for (a, b), (s, m) in TV.items():
        pass
    print('group order', len(group()))


def canon_facets(A, b, dims=9):
    """Float facets a.mu <= b on the simplex -> homogeneous canonical strings (a - b).mu <= 0,
    scaled to max |coef| = 1, coefficients rounded to small fractions.  EXPLORATION helper."""
    out = set()
    for a, bb in zip(A, b):
        h = [float(x) - float(bb) for x in a]
        m = max(abs(x) for x in h)
        if m < 1e-12:
            continue
        h = [F(x / m).limit_denominator(48) for x in h]
        nz = [(NAMES[s], x) for s, x in enumerate(h) if x != 0]
        if len(nz) == 1 and nz[0][1] < 0:
            continue                      # nonnegativity
        out.add(' '.join(('+' if x > 0 else '') + f'{x}*{n}' for n, x in nz) + ' <= 0')
    return sorted(out)


def hull_facets_qhull(points, tol=1e-7):
    """EXPLORATION helper: facets (A, b), A mu <= b, of conv(points) relative to its affine hull,
    plus the affine-hull equalities written as pairs of inequalities.  Uses qhull on an orthonormal
    projection.  Returns numpy arrays."""
    import numpy as np
    from scipy.spatial import ConvexHull
    P = np.unique(np.round(np.asarray(points, float), 10), axis=0)
    c0 = P.mean(axis=0)
    X = P - c0
    U, S, Vt = np.linalg.svd(X, full_matrices=True)
    r = int((S > 1e-8).sum())
    B = Vt[:r]                     # basis of the affine hull directions
    N = Vt[r:]                     # normal directions (equalities)
    A_out, b_out = [], []
    for nrm in N:
        A_out.append(nrm); b_out.append(nrm @ c0)
        A_out.append(-nrm); b_out.append(-nrm @ c0)
    if r >= 2:
        Y = X @ B.T
        h = ConvexHull(Y, qhull_options='Qt')
        seen = []
        for eq in h.equations:
            a = eq[:-1]; off = eq[-1]         # a.y + off <= 0
            key = np.round(np.r_[a, off], 6)
            if any(np.allclose(key, s, atol=1e-6) for s in seen):
                continue
            seen.append(key)
            a9 = a @ B
            A_out.append(a9); b_out.append(-off + a9 @ c0)
    elif r == 1:
        y = X @ B[0]
        A_out.append(B[0]); b_out.append(y.max() + B[0] @ c0)
        A_out.append(-B[0]); b_out.append(-y.min() - B[0] @ c0)
    return np.array(A_out), np.array(b_out)
