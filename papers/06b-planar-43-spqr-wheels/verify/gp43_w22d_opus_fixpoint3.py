#!/usr/bin/env python3
"""Wave 22D (Opus): greatest fixpoint of the 4-shape typed interface {e, pl, c, r}.

  e   real edge;   pl  plain long chain (one axis >= 2/3, J allowed);
  c   compound SP block (S-chain / P-bundle with >= 1 non-edge child): family Fc in its own frame;
  r   R-block (3-connected skeleton piece): family Fr, required in BOTH frames.
Closure conditions tested (all exact):
  chains  S-chain of k children in {pl, c, r} realises Fc (frame S; children in frame P), for
          k = 2 (plain) and k = 3, 4 with a free interior vertex x_1 (Insertion Lemma seeds);
          P-bundles are the V/F dual (same condition);
  skel    every listed 3-connected skeleton, every e* orbit rep, children in {plS,plP,cS,cP,rS,rP},
          realises Fr in frame S and in frame P.
Bases:  Fc0 = {EJ=0, RD >= 2/3, ports >= 1/3}  (RD >= 2/3 necessary for unbounded chains);
        Fr0 = {EJ=0, ports >= 1/3}.
Usage: fixpoint3.py <skeleton-spec> <workers> <out.json>
   skeleton-spec: 'k4'  or  'k4,<plantri line with _>@<estar>,...'
"""
import os
import sys
import json
import time
from fractions import Fraction as F
from itertools import product
from multiprocessing import Pool
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w22d_opus_lib as D        # noqa: E402
import gp43_w22d_opus_poly as PO      # noqa: E402
import gp43_w22d_opus_fixpoint2 as FP  # noqa: E402
import gp43_w20_opus_lib as W         # noqa: E402

T3, T23 = F(1, 3), F(2, 3)


def base(tag):
    ineqs = [([F(1) if j == i else F(0) for j in range(9)], F(0)) for i in range(9)]
    ineqs += [([F(c) for c in p], -T3) for p in D.PORTS]
    if tag == 'c':
        ineqs.append(([F(c) for c in D.RAILS], -T23))
    eqs = [([F(1)] * 9, F(-1)), ([F(0)] * 8 + [F(1)], F(0))]
    return ineqs, eqs


def stab_perms(P, es):
    """Automorphisms of the plane graph fixing e* setwise, as edge permutations (via networkx on Q-incidence
    is overkill: 3-connected planar => graph automorphisms are plane). Returns list of dict e->e'."""
    import networkx as nx
    from networkx.algorithms.isomorphism import GraphMatcher
    g = nx.Graph(); g.add_edges_from(P.edges)
    eid = {frozenset(e): i for i, e in enumerate(P.edges)}
    out = []
    for a in GraphMatcher(g, g).isomorphisms_iter():
        pe = {i: eid[frozenset((a[u], a[v]))] for i, (u, v) in enumerate(P.edges)}
        if pe[es] == es:
            out.append(pe)
    return out


def skeleton_structs(line, es):
    P = W.from_plantri(line)
    others = [e for e in range(len(P.edges)) if e != es]
    perms = stab_perms(P, es)
    seen = set(); out = []
    for tt in product(('plS', 'plP', 'cS', 'cP', 'rS', 'rP'), repeat=len(others)):
        key = tuple(tt)
        if key in seen:
            continue
        # orbit under the stabiliser (types keep their frame letter: automorphisms preserve S/P roles)
        for pe in perms:
            img = [None] * len(others)
            for i, e in enumerate(others):
                img[others.index(pe[e])] = tt[i]
            seen.add(tuple(img))
        for fr in ('S', 'P'):
            out.append(('sk', line, es, key, fr))
    return out


def structures(skspec):
    out = []
    for k, free in ((2, None), (3, 2), (4, 2)):
        for tt in product(('pl', 'c', 'r'), repeat=k):
            out.append(('chain', k, tt, 'S', free))
    for part in skspec.split(','):
        if part == 'k4':
            out += skeleton_structs('4 bcd,adc,abd,acb', 0)
        else:
            line, es = part.split('@')
            out += skeleton_structs(line.replace('_', ' '), int(es))
    return out


def out_tag(X):
    return 'c' if X[0] == 'chain' else 'r'


_TP = {}


def make_piece(X, Hs):
    if X not in _TP:
        if X[0] == 'chain':
            k, tt = X[1], X[2]
            P = D.cycle_piece(k)
            tau = {e: (('pl', 'P') if t == 'pl' else ('fam', 'P', t, {'J': True, 'RJ': True}))
                   for e, t in zip(range(1, k + 1), tt)}
            _TP[X] = (D.TypedPiece(P, 0, tau), dict(tau))
        else:
            _, line, es, tt, fr = X
            P = W.from_plantri(line)
            others = [e for e in range(len(P.edges)) if e != es]
            tau = {e: (('pl', t[2]) if t.startswith('pl') else ('fam', t[1], t[0], {'J': True, 'RJ': True}))
                   for e, t in zip(others, tt)}
            _TP[X] = (D.TypedPiece(P, es, tau), dict(tau))
    tp, tau0 = _TP[X]
    for e, t in tau0.items():
        if t != 'e' and t[0] == 'fam':
            tp.tau[e] = ('fam', t[1], Hs[t[2]], t[3])
    return tp


def ff(X):
    return (X[3], X[4]) if X[0] == 'chain' else (X[4], None)


def work_test(args):
    X, Hs, verts = args
    tp = make_piece(X, Hs)
    fr, free = ff(X)
    bad = [i for i, v in enumerate(verts) if D.test_fast(tp, fr, list(v), free=free)[0] != 'pass']
    return X, bad


def work_poly(args):
    X, Hs = args
    tp = make_piece(X, Hs)
    fr, free = ff(X)
    R = PO.realisable_polytope(PO.Oracle(tp, fr, free=free))
    return X, (None if R is None else (R['ineqs'], R['eqs']))


def work_sep(args):
    X, Hs, verts = args
    tp = make_piece(X, Hs)
    fr, free = ff(X)
    orc = PO.Oracle(tp, fr, free=free)
    cuts = []
    for v in verts:
        c = FP.separate(orc, list(v))
        if c is None:
            return X, None
        cuts.append(c)
    return X, cuts


def dump(fams):
    return {t: dict(ineqs=[([str(x) for x in a], str(b)) for a, b in I],
                    eqs=[([str(x) for x in a], str(b)) for a, b in E],
                    vertices=[[str(x) for x in v] for v in V]) for t, (I, E, V) in fams.items()}


def main():
    skspec, nw, outp = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    Xs = structures(skspec)
    fams = {t: FP.canon(*base(t)) for t in ('c', 'r')}
    if len(sys.argv) > 4:      # start families from a json (fixpoint2 output for 'c', or fixpoint3 output)
        d = json.load(open(sys.argv[4]))
        src = d['fams'] if 'fams' in d else {'c': d}
        for t, fd in src.items():
            fams[t] = FP.canon([([F(x) for x in a], F(b)) for a, b in fd['ineqs']],
                               [([F(x) for x in a], F(b)) for a, b in fd['eqs']])
    print(f'{len(Xs)} structures; start |V(Fc)|={len(fams["c"][2])} |V(Fr)|={len(fams["r"][2])}', flush=True)
    t0 = time.time(); log = []; status = 'running'
    with Pool(nw) as pool:
        for it in range(1, 80):
            Hs = {t: FP.to_engine(I, E) for t, (I, E, V) in fams.items()}
            res = pool.map(work_test, [(X, Hs, fams[out_tag(X)][2]) for X in Xs], chunksize=2)
            failing = [(X, bad) for X, bad in res if bad]
            cnt = {t: sum(1 for X, _ in failing if out_tag(X) == t) for t in 'cr'}
            print(f'iter {it}: |V(Fc)|={len(fams["c"][2])} |V(Fr)|={len(fams["r"][2])}; failing structures '
                  f'{cnt}, (X,v) {sum(len(b) for _, b in failing)}  [{time.time()-t0:.0f}s]', flush=True)
            log.append(dict(iter=it, nVc=len(fams['c'][2]), nVr=len(fams['r'][2]), fail=cnt,
                            sample=[str(X) for X, _ in failing[:12]]))
            if not failing:
                status = 'FIXPOINT'; print('FIXPOINT reached', flush=True); break
            chainsX = [X for X, _ in failing if X[0] == 'chain']
            skX = [(X, [fams['r'][2][i] for i in bad]) for X, bad in failing if X[0] != 'chain']
            polys = pool.map(work_poly, [(X, Hs) for X in chainsX], chunksize=1) if chainsX else []
            seps = pool.map(work_sep, [(X, Hs, vs) for X, vs in skX], chunksize=1) if skX else []
            fb = [X for X, c in seps if c is None]
            if fb:
                polys += pool.map(work_poly, [(X, Hs) for X in fb], chunksize=1)
            new = {t: (list(fams[t][0]), list(fams[t][1])) for t in 'cr'}
            empty = None
            for X, R in polys:
                t = out_tag(X)
                if R is None:
                    empty = X; continue
                for a, b in R[0]:
                    for a2 in D.klein_orbit(a):
                        new[t][0].append((a2, b))
                for a, b in R[1]:
                    for a2 in D.klein_orbit(a):
                        new[t][1].append((a2, b))
            for X, cuts in seps:
                if cuts:
                    for a, b in cuts:
                        for a2 in D.klein_orbit(a):
                            new['r'][0].append((a2, b))
            if empty is not None:
                status = 'EMPTY'; print('EMPTY realisable set at', empty, flush=True); break
            fams = {t: FP.canon(*new[t]) for t in 'cr'}
            if not fams['c'][2] or not fams['r'][2]:
                status = 'EMPTY'; print('EMPTY family', {t: len(fams[t][2]) for t in 'cr'}, flush=True); break
            json.dump(dict(status='partial', log=log, fams=dump(fams)), open(outp + '.ckpt', 'w'))
    rep = {}
    for t in 'cr':
        I, E, V = fams[t]
        for nm, v in D.NAMED.items():
            rep[f'{t}:{nm}'] = FP.contains(I, E, v)
        for nm, vs in FP.bands().items():
            rep[f'{t}:{nm}_apex'] = FP.contains(I, E, vs[0])
            rep[f'{t}:{nm}'] = all(FP.contains(I, E, v) for v in vs)
    print('status', status, {t: len(fams[t][2]) for t in 'cr'}, flush=True)
    print('membership', rep, flush=True)
    json.dump(dict(status=status, log=log, membership=rep, fams=dump(fams)), open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
