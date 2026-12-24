#!/usr/bin/env python3
"""Wave 22D (Opus): R5 census -- Wave 20A RT~ (G_p children, J/RJ split relaxed) on every 3-connected plane
skeleton with at most M edges, one reference edge per automorphism orbit, every FULL S/P typing up to the
stabiliser of e*, both frames, targets U0..U3, Vsym, nu.  Uses Wave 20A's vectorised Skeleton (read-only).
U-target monotonicity (Wave 20A 6.5): full typings passing U => every typing passes U.

Usage: census.py <Mmax> <workers> <out.jsonl> [nmin nmax]
"""
import os
import sys
import json
import time
import collections
from itertools import product
from multiprocessing import Pool

os.environ['W20_RELAXJ'] = '1'
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w20_opus_lib as W            # noqa: E402
import gp43_w20_opus_rtransfer as RT     # noqa: E402
import gp43_w22d_opus_fixpoint3 as F3    # noqa: E402

PLANTRI = os.environ.get('PLANTRI', '/opt/work/w22d/plantri55/plantri')


def skeletons(M, nmin=4, nmax=8):
    import subprocess
    out = []
    for n in range(nmin, nmax + 1):
        res = subprocess.run([PLANTRI, '-pa', str(n)], capture_output=True, text=True).stdout
        for gi, line in enumerate(l for l in res.splitlines() if l.strip() and l[0].isdigit()):
            P = W.from_plantri(line)
            if len(P.edges) <= M:
                out.append((f'n{n}#{gi}', line, P))
    return out


def orbit_reps(P):
    import networkx as nx
    from networkx.algorithms.isomorphism import GraphMatcher
    g = nx.Graph(); g.add_edges_from(P.edges)
    eid = {frozenset(e): i for i, e in enumerate(P.edges)}
    autos = list(GraphMatcher(g, g).isomorphisms_iter())
    seen = set(); reps = []
    for i, e in enumerate(P.edges):
        if i in seen:
            continue
        orb = {eid[frozenset((a[e[0]], a[e[1]]))] for a in autos}
        seen |= orb; reps.append((i, len(orb)))
    return reps


def typings(P, es):
    others = [e for e in range(len(P.edges)) if e != es]
    perms = F3.stab_perms(P, es)
    seen = set(); out = []
    for tt in product('SP', repeat=len(others)):
        if tt in seen:
            continue
        orb = set()
        for pe in perms:
            img = [None] * len(others)
            for i, e in enumerate(others):
                img[others.index(pe[e])] = tt[i]
            orb.add(tuple(img))
        seen |= orb
        out.append((tt, len(orb)))
    return out


_SK = {}


def work(args):
    key, line, es, tt = args
    if key not in _SK:
        _SK.clear()
        _SK[key] = RT.Skeleton(W.from_plantri(line), es)
    S = _SK[key]
    others = [e for e in range(len(S.P.edges)) if e != es]
    tau = dict(zip(others, tt))
    valid, st = S.columns(tau)
    res = []
    for frame in ('S', 'P'):
        for tname, mu in RT.targets():
            t = S.solve(tau, frame, mu, valid, st[frame])
            res.append((frame, tname, 'unrealisable' if t is None else str(t)))
    return key, ''.join(tt), res


def main():
    M, nw, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    nmin, nmax = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (4, 8)
    sks = skeletons(M, nmin, nmax)
    sks.sort(key=lambda t: len(t[2].edges))
    print(f'{len(sks)} skeletons with <= {M} edges', flush=True)
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            r = json.loads(l); done.add((r['skeleton'], r['estar_id']))
    with Pool(nw) as pool:
        for name, line, P in sks:
            for es, osz in orbit_reps(P):
                if (name, es) in done:
                    continue
                t0 = time.time()
                tys = typings(P, es)
                key = (name, es)
                jobs = [(key, line, es, tt) for tt, _ in tys]
                wt = {''.join(tt): w for tt, w in tys}
                fails = collections.Counter(); wfails = collections.Counter(); worst = {}
                nt = 0
                for _, tts, res in pool.imap_unordered(work, jobs, chunksize=4):
                    for frame, tname, t in res:
                        nt += 1
                        if t != '0':
                            fails[(frame, tname)] += 1; wfails[(frame, tname)] += wt[tts]
                            worst.setdefault((frame, tname), (t, tts))
                rec = dict(skeleton=name, line=line, m=len(P.edges), estar_id=es, estar=list(P.edges[es]),
                           orbit_size=osz, typing_classes=len(tys), typings=2 ** (len(P.edges) - 1), tests=nt,
                           fails={f'{a}:{b}': c for (a, b), c in sorted(fails.items())},
                           weighted_fails={f'{a}:{b}': c for (a, b), c in sorted(wfails.items())},
                           U_fails=sum(c for (a, b), c in fails.items() if b.startswith('U')),
                           sample={f'{a}:{b}': v for (a, b), v in sorted(worst.items())},
                           secs=round(time.time() - t0, 1))
                with open(outp, 'a') as fh:
                    fh.write(json.dumps(rec) + '\n')
                print(name, line, 'e*', P.edges[es], 'classes', len(tys), 'U_fails', rec['U_fails'],
                      'fails', rec['fails'], f'{rec["secs"]}s', flush=True)


if __name__ == '__main__':
    main()
