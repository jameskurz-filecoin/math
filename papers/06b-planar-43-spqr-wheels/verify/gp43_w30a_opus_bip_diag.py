#!/usr/bin/env python3
"""Wave 30A (Opus): exact diagnosis of the 15-edge G_theta-closure counterexample
   Gamma_R = pentagonal bipyramid B5 (plantri '7 bcdef,afgc,abgd,acge,adgf,aegb,bfedc'), e* = (0,1) (apex-equator),
   all 14 children compound-P (K1 in frame P).
1. exact phase-1 certificates (frame S: whole segment M([0,1]) and U0..U3; frame P: U0..U3);
2. the exact realisable polytope R (frame-P coordinates; frame S is rho of it) -- vertices and facets;
3. single-child repairs: which one child changed from cP to cS / plain-P / plain-S / real edge restores
   U0..U3 + some M(theta) in both frames;
4. the dual check: pentagonal prism with all children compound-S at the dual edge fails in frame P.
Usage: bip_diag.py <workers> <out.json>"""
import os, sys, json
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w30a_opus_lib as L          # noqa: E402
import gp43_w22d_opus_poly as PO        # noqa: E402
D = L.D
B5 = '7 bcdef,afgc,abgd,acge,adgf,aegb,bfedc'
PR5 = '10 bfe,cga,dhb,eic,ajd,jag,fbh,gci,hdj,ief'

def prof(args):
    line, es, tt, tag = args
    tp = L.make(line, es, tt)
    out = dict(tag=tag)
    for fr in ('S', 'P'):
        us = [L.test_target(tp, fr, u) == 'pass' for u in L.U4]
        I = L.theta_interval(tp, fr)
        out[fr] = dict(U=us, I=L.fmt_I(I))
    out['ok'] = all(all(out[f]['U']) and out[f]['I'] for f in 'SP')
    return out

def main():
    nw, outp = int(sys.argv[1]), sys.argv[2]
    rep = {}
    P = L.W.from_plantri(B5)
    es = 0
    assert set(P.edges[es]) == {0, 1}
    m1 = len(P.edges) - 1
    tp = L.make(B5, es, ['cP'] * m1)
    cert = {}
    cert['S_segment_phase1'] = str(L.theta_phase1(tp, 'S'))
    for k in range(4):
        cert[f'S_U{k}_phase1'] = str(L.target_phase1(tp, 'S', L.U4[k]))
        cert[f'P_U{k}_phase1'] = str(L.target_phase1(tp, 'P', L.U4[k]))
    cert['P_theta_interval'] = L.fmt_I(L.theta_interval(tp, 'P'))
    rep['certificates'] = cert
    print('certificates', cert, flush=True)
    # realisable polytope in frame P coordinates
    orc = PO.Oracle(tp, 'P')
    poly = PO.realisable_polytope(orc, log=lambda s: print(s, flush=True))
    rep['polytope_P'] = dict(vertices=[[str(x) for x in v] for v in poly['vertices']],
                             facets=[PO.fmt_ineq(a, b) for a, b in poly['ineqs']],
                             eqs=[PO.fmt_ineq(a, b).replace('>=', '==') for a, b in poly['eqs']])
    print('R (frame P): vertices', len(poly['vertices']), flush=True)
    for v in poly['vertices']:
        print('   ', {s: str(x) for s, x in zip(D.UST, v) if x}, flush=True)
    for f in rep['polytope_P']['eqs'] + rep['polytope_P']['facets']:
        print('   ', f, flush=True)
    # single-child repairs
    jobs = []
    for i in range(m1):
        for t in ('cS', 'plP', 'plS', 'e'):
            tt = ['cP'] * m1; tt[i] = t
            jobs.append((B5, es, tt, f'pos{i}:{t}:edge{P.edges[[e for e in range(len(P.edges)) if e != es][i]]}'))
    # dual: prism with all compound-S at the dual edge(s)
    Q = L.W.from_plantri(PR5)
    for e2 in range(len(Q.edges)):
        pass
    jobs.append((PR5, 0, ['cS'] * (len(Q.edges) - 1), 'prism e*=(0,1) all-cS'))
    jobs.append((PR5, 0, ['cP'] * (len(Q.edges) - 1), 'prism e*=(0,1) all-cP'))
    with Pool(nw) as pool:
        res = list(pool.imap_unordered(prof, jobs))
    rep['single_child_changes'] = [r for r in res if r['tag'].startswith('pos')]
    rep['prism'] = [r for r in res if r['tag'].startswith('prism')]
    for r in sorted(res, key=lambda r: r['tag']):
        print(r['tag'], 'OK' if r['ok'] else 'fail', {f: (r[f]['U'], r[f]['I']) for f in 'SP'}, flush=True)
    json.dump(rep, open(outp, 'w'), indent=1)

if __name__ == '__main__':
    main()
