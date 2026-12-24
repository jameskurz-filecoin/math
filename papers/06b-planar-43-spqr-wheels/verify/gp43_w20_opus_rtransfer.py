#!/usr/bin/env python3
"""Wave 20A (Opus): exact test of the R-node Transfer Property (RT) on 3-connected plane skeletons.

RT(Gamma_R, e*, tau, mu).  Gamma_R is a 3-connected plane graph, e* a reference edge (the virtual edge to the
parent, or the closing edge at the root), tau : E \ {e*} -> {'e' (real edge), 'S', 'P'} a typing of the
other edges (S = the child there is series-rooted, rails = the two faces of e; P = parallel-rooted, rails =
the two ends of e; an R-rooted child may be given either type), and mu a target law on the 9 uniform
states of the piece Gamma_R - e* in frame F in {S, P} (Wave 18D section 2 notation).

RT holds iff there is a law on 2-colourings c of V(Q_R) such that
  (1) mono(c) + {rail chord of e : tau(e) in {S,P}, v_e four-port under c} is a forest
      (a typed child in a four-port state is in RJ = 'rails joined inside the child');
  (2) the piece's uniform boundary state (read at the Q-face of e*, joins computed in the graph of (1))
      has law exactly mu;
  (3) every corner of Gamma_R other than the 4 corners of e* is mono with probability >= 1/3;
  (4) every typed edge e = uv with faces L, R has Pr[c(u) != c(v)] = Pr[c(L) != c(R)] = 2/3.
(3)+(4)+(1) say exactly that the local law at v_e lies in Wave 18D's G_p in the child's frame.

Targets: the 5 vertices of G_p and the closing law nu, in each frame (12 laws).  By convexity of the
realisable set it suffices to test these.

Exactness: minimise t >= 0 with (3),(4) relaxed by t (target law kept exact); float HiGHS proposes the
support, Wave 13A's TourLP re-solves exactly and checks every column's reduced cost in integers.
"""
import os
import sys
import json
import time
from fractions import Fraction as F
from itertools import product
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w20_opus_lib as W          # noqa: E402
import gp43_w13_opus_4port_lib as L13  # noqa: E402  (read-only)

UST = ['Eq1', 'Eq2', 'D=', 'Dx', 'h1', 'h2', 'J', 'RJ', 'EJ']
U = {s: i for i, s in enumerate(UST)}
T3 = F(1, 3)
RELAX_J = os.environ.get('W20_RELAXJ', '0') == '1'


def targets():
    def law(**kw):
        v = [F(0)] * 9
        for k, x in kw.items():
            v[U[k.replace('Deq', 'D=')]] += x
        return v
    out = [('nu', law(Eq1=T3, Eq2=T3, RJ=T3)),
           ('Vsym', law(Deq=T3, Dx=T3, RJ=T3)),
           ('U0', law(Eq2=T3, Dx=T3, h1=T3)), ('U1', law(Eq2=T3, Deq=T3, h2=T3)),
           ('U2', law(Eq1=T3, Dx=T3, h2=T3)), ('U3', law(Eq1=T3, Deq=T3, h1=T3))]
    return out


class Skeleton:
    def __init__(self, P, estar):
        self.P, self.es = P, estar
        nQ = P.nQ
        self.nQ = nQ
        free = list(range(1, nQ))
        N = 1 << len(free)
        idx = np.arange(N, dtype=np.int64)
        bits = np.zeros((N, nQ), dtype=np.uint8)
        for j, q in enumerate(free):
            bits[:, q] = (idx >> j) & 1
        self.bits = bits
        A = np.array([a for a, _ in P.Qedges]); B = np.array([b for _, b in P.Qedges])
        self.mono = bits[:, A] == bits[:, B]
        self.m = len(P.edges)
        ef = np.array(P.efaces)                       # m x 4: u, L, v, R
        cu, cL, cv, cR = (bits[:, ef[:, k]] for k in range(4))
        self.uv = cu != cv                            # N x m
        self.LR = cL != cR
        self.four = (cu == cv) & (cL == cR) & (cu != cL)
        self.ints = W.internal_corner_ids(P, estar)

    def columns(self, tau):
        """tau: dict e -> 'e'|'S'|'P'.  Returns (valid mask, frame-S states, frame-P states)."""
        P, N = self.P, self.bits.shape[0]
        edges = [P.Qedges[k] for k in range(len(P.Qedges))]
        # chords: one candidate per typed edge
        chord = []
        for e, t in tau.items():
            if t == 'e':
                continue
            u, Lq, v, Rq = P.efaces[e]
            chord.append((e, (Lq, Rq) if t == 'S' else (u, v)))
        allE = edges + [c for _, c in chord]
        act = np.hstack([self.mono] + [self.four[:, [e]] for e, _ in chord]) if chord else self.mono
        lab = W.components_vec(self.nQ, allE, self.bits, act)
        ncomp = W._count_distinct(lab)
        valid = act.sum(axis=1) == self.nQ - ncomp
        u, Lq, v, Rq = P.efaces[self.es]
        st = {}
        for frame in ('S', 'P'):
            r1, r2, e1, e2 = (Lq, Rq, u, v) if frame == 'S' else (u, v, Lq, Rq)
            b = self.bits
            R1, R2, E1, E2 = b[:, r1], b[:, r2], b[:, e1], b[:, e2]
            s = np.full(N, -1, dtype=np.int64)
            rd = R1 != R2
            s[rd & (E1 == R1) & (E2 == R1)] = U['Eq1']
            s[rd & (E1 == R2) & (E2 == R2)] = U['Eq2']
            s[rd & (E1 == R1) & (E2 == R2)] = U['D=']
            s[rd & (E1 == R2) & (E2 == R1)] = U['Dx']
            rs = ~rd
            s[rs & (E1 == R1) & (E2 != R1)] = U['h1']
            s[rs & (E2 == R1) & (E1 != R1)] = U['h2']
            fp = rs & (E1 == E2) & (E1 != R1)
            rj = lab[:, r1] == lab[:, r2]
            ej = lab[:, e1] == lab[:, e2]
            s[fp & rj] = U['RJ']; s[fp & ej] = U['EJ']; s[fp & ~rj & ~ej] = U['J']
            st[frame] = s
        return valid, st

    def solve(self, tau, frame, mu, valid=None, st=None):
        """Returns F(0) if RT holds (exact rational witness), the exact positive optimum t* otherwise,
        or None if the target law is not even a law of valid boundary states."""
        if valid is None:
            valid, stall = self.columns(tau); st = stall[frame]
        idx = np.nonzero(valid & (st >= 0))[0]
        typed = [e for e, t in tau.items() if t != 'e']
        feats = [self.mono[idx][:, self.ints].astype(np.int64)]
        for e in typed:
            feats.append(self.uv[idx][:, [e]].astype(np.int64)); feats.append(self.LR[idx][:, [e]].astype(np.int64))
        feats = np.hstack(feats)
        K = feats.shape[1]; ni = len(self.ints)
        eq_rows = []
        if RELAX_J:
            # G_p up to the J/RJ split: exact off {J, RJ}; J + RJ = mu(J) + mu(RJ); EJ = 0
            for s in range(9):
                if s in (U['J'], U['RJ']):
                    continue
                sc = [0] * 10; sc[s] = 1
                eq_rows.append((sc, None, mu[s]))
            sc = [0] * 10; sc[U['J']] = 1; sc[U['RJ']] = 1
            eq_rows.append((sc, None, mu[U['J']] + mu[U['RJ']]))
        else:
            for s in range(9):
                sc = [0] * 10; sc[s] = 1
                eq_rows.append((sc, None, mu[s]))
        ub_rows = []
        for k in range(K):
            if k < ni:
                uc = [0] * K; uc[k] = -1; ub_rows.append((None, uc, -T3, 1))      # mono >= 1/3 - t
            else:
                uc = [0] * K; uc[k] = 1; ub_rows.append((None, uc, 2 * T3, 1))    # Pr <= 2/3 + t
                uc2 = [0] * K; uc2[k] = -1; ub_rows.append((None, uc2, -2 * T3, 1))  # Pr >= 2/3 - t
        kind, val = W.certify_min_t(st[idx], feats, eq_rows, ub_rows)
        if kind == 'pass':
            return F(0)
        if kind == 'infeasible':
            return None
        return val


_SK = {}


def _work(args):
    key, P, estar, tt = args
    if key not in _SK:
        _SK[key] = Skeleton(P, estar)
    S = _SK[key]
    others = [e for e in range(len(P.edges)) if e != estar]
    tau = dict(zip(others, tt))
    valid, st = S.columns(tau)
    res = []
    for frame in ('S', 'P'):
        for tname, mu in targets():
            t = S.solve(tau, frame, mu, valid, st[frame])
            res.append((''.join(tt), frame, tname, t))
    return res


def run(P, estar, name, typings=None, log=None, workers=6):
    from multiprocessing import Pool
    others = [e for e in range(len(P.edges)) if e != estar]
    if typings is None:
        typings = list(product('ePS', repeat=len(others)))
    jobs = [((name, estar), P, estar, tt) for tt in typings]
    fails = []; ntest = 0; worst = (F(-1), None)
    with Pool(workers) as pool:
        for res in pool.imap_unordered(_work, jobs, chunksize=4):
            for tt, frame, tname, t in res:
                ntest += 1
                tv = F(10**9) if t is None else t
                if tv > 0:
                    fails.append((tt, frame, tname, 'unrealisable' if t is None else str(t)))
                if tv > worst[0]:
                    worst = (tv, (tt, frame, tname))
    msg = (f'{name}: e*={P.edges[estar]} typings={len(typings)} tests={ntest} fails={len(fails)} '
           f'worst t*={worst[0] if worst[0] < 10**9 else "unrealisable"} at {worst[1]}')
    print(msg, flush=True)
    if log is not None:
        log.append(dict(name=name, estar=list(P.edges[estar]), typings=len(typings), tests=ntest,
                        fails=len(fails), worst=str(worst[0]), worst_at=worst[1], fail_list=sorted(fails)[:300]))
    return fails


if __name__ == '__main__':
    t0 = time.time()
    log = []
    P = W.K4()
    run(P, 0, 'K4 (all 3^5 typings)' + (' [J/RJ split relaxed]' if RELAX_J else ' [RJ exact]'), log=log)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'notes', 'grand_prize_43',
                       'wave20_opus_rtransfer_K4%s.json' % ('_relaxJ' if RELAX_J else ''))
    with open(out, 'w') as fh:
        json.dump(log, fh, indent=1)
    print('time %.1fs' % (time.time() - t0))
