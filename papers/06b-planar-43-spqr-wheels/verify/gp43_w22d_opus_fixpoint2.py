#!/usr/bin/env python3
"""Wave 22D (Opus): greatest-fixpoint search for the 3-shape typed interface {e, pl, c}, version 2.

Differences from fixpoint.py (see the note, section 4):
  * base family  L2 = {EJ = 0, RD >= 2/3, four port monos >= 1/3}  (RD >= 2/3 is necessary for unbounded
    chains: at a non-connector interior vertex both angles need Pr[RD, y = b] >= 1/3);
  * chain test set = k = 2 (plain realisability) and k = 3, 4 *with a free interior vertex* (x_1 never a
    connector).  By the Insertion Lemma these seeds give every k >= 2, provided Fc contains the Vsym band or
    the B_h band (checked at the end);
  * R-skeleton structures: K4 (or any plantri skeleton) fully typed over {plS, plP, cS, cP}, frames S, P;
    cuts from failing (X, v) by exact L1 separation (float dual -> rational direction y -> exact minimum of
    y.mu over R~(X; F^n) by the exact oracle), symmetrised under the Klein group.
Every cut is a certified valid inequality for R~(X; F^n) superset of R~(X; Fc*), hence valid for Fc*.

Usage: fixpoint2.py <spec> <workers> <out.json> [start.json]
  spec e.g. 'chains+k4' | 'chains' | 'chains+sk:<plantri line with _>:<estar>'
"""
import os
import sys
import json
import time
from fractions import Fraction as F
from itertools import product
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w22d_opus_lib as D    # noqa: E402
import gp43_w22d_opus_poly as PO  # noqa: E402
import gp43_w20_opus_lib as W     # noqa: E402

T3, T23 = F(1, 3), F(2, 3)


def base_family():
    ineqs = [([F(1) if j == i else F(0) for j in range(9)], F(0)) for i in range(9)]
    ineqs += [([F(c) for c in p], -T3) for p in D.PORTS]
    ineqs.append(([F(c) for c in D.RAILS], -T23))
    eqs = [([F(1)] * 9, F(-1)), ([F(0)] * 8 + [F(1)], F(0))]
    return ineqs, eqs


def to_engine(ineqs, eqs):
    return [(a, 'ge', -b) for a, b in ineqs] + [(a, 'eq', -b) for a, b in eqs]


def bands():
    out = {}
    for nm, (x1, x2) in {'D': ('D=', 'Dx'), 'h': ('h1', 'h2')}.items():
        for fp in ('J', 'RJ'):
            out[f'band{nm}_{fp}'] = [D.law(**{x1.replace('D=', 'Deq'): T3, x2.replace('D=', 'Deq'): T3, fp: T3}),
                                     D.law(**{x1.replace('D=', 'Deq'): T3, x2.replace('D=', 'Deq'): 2 * T3}),
                                     D.law(**{x1.replace('D=', 'Deq'): 2 * T3, x2.replace('D=', 'Deq'): T3})]
    return out


def skeleton_from_line(line):
    return W.from_plantri(line)


def structures(spec):
    out = []
    for part in spec.split('+'):
        if part == 'chains':
            for k, free in ((2, None), (3, 2), (4, 2)):
                for tt in product(('pl', 'c'), repeat=k):
                    out.append(('chain', k, tt, 'S', free))
        elif part.startswith('pchains:'):
            # necessary-only chain conditions: every k = 2..K, plain realisability (no free vertex)
            for k in range(2, int(part.split(':')[1]) + 1):
                for tt in product(('pl', 'c'), repeat=k):
                    if tuple(reversed(tt)) < tt:
                        continue
                    out.append(('chain', k, tt, 'S', None))
        elif part == 'k4':
            for tt in product(('plS', 'plP', 'cS', 'cP'), repeat=5):
                for fr in ('S', 'P'):
                    out.append(('sk', '4 bcd,adc,abd,acb', 0, tt, fr))
        elif part.startswith('sk:'):
            _, line, es = part.split(':')
            line = line.replace('_', ' ')
            m = len(skeleton_from_line(line).edges)
            for tt in product(('plS', 'plP', 'cS', 'cP'), repeat=m - 1):
                for fr in ('S', 'P'):
                    out.append(('sk', line, int(es), tt, fr))
        else:
            raise ValueError(part)
    return out


_TP = {}


def make_piece(X, H):
    if X not in _TP:
        if X[0] == 'chain':
            k, tt = X[1], X[2]
            P = D.cycle_piece(k)
            tau = {e: (('pl', 'P') if t == 'pl' else ('fam', 'P', None, {'J': True, 'RJ': True}))
                   for e, t in zip(range(1, k + 1), tt)}
            _TP[X] = D.TypedPiece(P, 0, tau)
        else:
            _, line, es, tt, fr = X
            P = skeleton_from_line(line)
            others = [e for e in range(len(P.edges)) if e != es]
            tau = {e: (('pl', t[2]) if t.startswith('pl') else ('fam', t[1], None, {'J': True, 'RJ': True}))
                   for e, t in zip(others, tt)}
            _TP[X] = D.TypedPiece(P, es, tau)
    tp = _TP[X]
    for e, t in list(tp.tau.items()):
        if t != 'e' and t[0] == 'fam':
            tp.tau[e] = ('fam', t[1], H, t[3])
    return tp


def frame_free(X):
    return (X[3], X[4]) if X[0] == 'chain' else (X[4], None)


def work_test(args):
    X, H, verts = args
    tp = make_piece(X, H)
    fr, free = frame_free(X)
    bad = []
    for i, v in enumerate(verts):
        r = D.test_fast(tp, fr, list(v), free=free)
        if r[0] != 'pass':
            bad.append(i)
    return X, bad


def work_poly(args):
    X, H = args
    tp = make_piece(X, H)
    fr, free = frame_free(X)
    R = PO.realisable_polytope(PO.Oracle(tp, fr, free=free))
    if R is None:
        return X, None
    return X, (R['ineqs'], R['eqs'])


def separate(orc, v):
    """Exact valid cut y.mu >= b* for R~ violated by v (or None)."""
    n1 = orc.Aub.shape[1]
    Aub = np.hstack([orc.Aub, np.zeros((orc.Aub.shape[0], 18), dtype=np.int64)]).astype(float)
    Aeq1 = np.hstack([orc.Aeq, np.zeros((orc.Aeq.shape[0], 18), dtype=np.int64)]).astype(float)
    Aeq2 = np.hstack([orc.M, -np.eye(9, dtype=np.int64), np.eye(9, dtype=np.int64)]).astype(float)
    Aeq = np.vstack([Aeq1, Aeq2])
    beq = [float(b) for b in orc.beq] + [float(x) for x in v]
    c = np.r_[np.zeros(n1), np.ones(18)]
    res = linprog(c, A_ub=Aub, b_ub=[float(b) for b in orc.bub], A_eq=Aeq, b_eq=beq,
                  bounds=[(0, None)] * (n1 + 18), method='highs')
    if res.status != 0 or res.fun < 1e-9:
        return None
    y = res.eqlin.marginals[-9:]
    for sgn in (1, -1):
        for den in (6, 12, 36, 120, 1000):
            yr = [F(sgn * float(t)).limit_denominator(den) for t in y]
            if all(t == 0 for t in yr):
                continue
            val, mu = orc.minimize(yr)
            if sum(a * b for a, b in zip(yr, v)) < val:
                return (yr, -val)
    return None


def work_sep(args):
    X, H, verts = args
    tp = make_piece(X, H)
    fr, free = frame_free(X)
    orc = PO.Oracle(tp, fr, free=free)
    cuts = []
    for v in verts:
        c = separate(orc, list(v))
        if c is None:
            return X, None          # fall back to the full polytope
        cuts.append(c)
    return X, cuts


def canon(ineqs, eqs):
    V = PO.hull_V(ineqs, eqs)
    if len(V) <= 1:
        return ineqs, eqs, V
    I2, E2 = PO.hull_H(V)
    return I2, E2, V


def contains(ineqs, eqs, v):
    return all(sum(x * y for x, y in zip(a, v)) + b >= 0 for a, b in ineqs) and \
        all(sum(x * y for x, y in zip(a, v)) + b == 0 for a, b in eqs)


def main():
    spec, nw, outp = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    Xs = structures(spec)
    if len(sys.argv) > 4:
        d = json.load(open(sys.argv[4]))
        ineqs = [([F(x) for x in a], F(b)) for a, b in d['ineqs']]
        eqs = [([F(x) for x in a], F(b)) for a, b in d['eqs']]
    else:
        ineqs, eqs = base_family()
    ineqs, eqs, V = canon(ineqs, eqs)
    log = []
    print(f'{len(Xs)} structures; start family: {len(V)} vertices, {len(ineqs)} facets', flush=True)
    t0 = time.time()
    status = 'running'
    with Pool(nw) as pool:
        for it in range(1, 80):
            H = to_engine(ineqs, eqs)
            res = pool.map(work_test, [(X, H, V) for X in Xs], chunksize=1)
            failing = [(X, bad) for X, bad in res if bad]
            nbad = sum(len(b) for _, b in failing)
            print(f'iter {it}: {len(V)} vertices, {len(ineqs)} facets; failing structures {len(failing)}, '
                  f'failing (X,v) {nbad}  [{time.time()-t0:.0f}s]', flush=True)
            log.append(dict(iter=it, nV=len(V), nF=len(ineqs), nfailX=len(failing), nbad=nbad,
                            sample=[str(X) for X, _ in failing[:20]]))
            if not failing:
                status = 'FIXPOINT'
                print('FIXPOINT reached', flush=True)
                break
            chainsX = [X for X, _ in failing if X[0] == 'chain']
            skX = [(X, [V[i] for i in bad]) for X, bad in failing if X[0] != 'chain']
            newI, newE = list(ineqs), list(eqs)
            polys = pool.map(work_poly, [(X, H) for X in chainsX], chunksize=1) if chainsX else []
            seps = pool.map(work_sep, [(X, H, vs) for X, vs in skX], chunksize=1) if skX else []
            fallback = [X for X, c in seps if c is None]
            if fallback:
                polys += pool.map(work_poly, [(X, H) for X in fallback], chunksize=1)
            empty = False
            for X, R in polys:
                if R is None:
                    empty = True; print('  EMPTY realisable set:', X, flush=True); continue
                for a, b in R[0]:
                    for a2 in D.klein_orbit(a):
                        newI.append((a2, b))
                for a, b in R[1]:
                    for a2 in D.klein_orbit(a):
                        newE.append((a2, b))
            for X, cuts in seps:
                if cuts is None:
                    continue
                for a, b in cuts:
                    for a2 in D.klein_orbit(a):
                        newI.append((a2, b))
            if empty:
                status = 'EMPTY'; break
            ineqs, eqs, V = canon(newI, newE)
            if not V:
                status = 'EMPTY'; print('EMPTY family: interface impossible for this test set', flush=True)
                break
            # checkpoint
            json.dump(dict(spec=spec, status='partial', log=log,
                           ineqs=[([str(x) for x in a], str(b)) for a, b in ineqs],
                           eqs=[([str(x) for x in a], str(b)) for a, b in eqs],
                           vertices=[[str(x) for x in v] for v in V]), open(outp + '.ckpt', 'w'))
    rep = {}
    for nm, v in D.NAMED.items():
        rep[nm] = contains(ineqs, eqs, v)
    for nm, vs in bands().items():
        rep[nm] = all(contains(ineqs, eqs, v) for v in vs)
        rep[nm + '_apex'] = contains(ineqs, eqs, vs[0])
    print('status', status, 'final family:', len(V), 'vertices', len(ineqs), 'facets', flush=True)
    print('membership:', rep, flush=True)
    json.dump(dict(spec=spec, status=status, log=log, membership=rep,
                   ineqs=[([str(x) for x in a], str(b)) for a, b in ineqs],
                   eqs=[([str(x) for x in a], str(b)) for a, b in eqs],
                   vertices=[[str(x) for x in v] for v in V]), open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
