#!/usr/bin/env python3
"""Wave 30A (Opus): the Z-test census.

Z = conv(U0..U3) is contained in every child family (real edge, plain F_pl, compound K1, and every R-child
interface GG(I_S, I_P), whatever its theta-intervals).  Realisable sets are monotone in the children's families.
So if a skeleton piece (Gamma_R, e*) with ALL children of type Z realises U0..U3 and M(theta) for theta in an
interval I_Z(frame) in each frame, then every R-block on that skeleton, with arbitrary children, realises
G_theta for every theta in I_Z(frame), in that frame.  (Lower bound valid for every typing at once.)

For every 3-connected plane graph from plantri -pa n with m <= Mmax edges, every e* up to automorphism,
frames S and P: exact U0..U3 tests, exact theta-interval; if empty, exact phase-1 certificate (> 0).
Usage: zcensus.py <Mmax> <workers> <out.jsonl> [nmin nmax] [Mmin]
"""
import os
import sys
import json
import time
import subprocess
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w30a_opus_lib as L          # noqa: E402
import gp43_w22d_opus_census as CEN     # noqa: E402

PLANTRI = os.environ.get('PLANTRI', '/usr/local/bin/plantri')


def skeletons(Mmax, nmin, nmax, Mmin=0):
    out = []
    for n in range(nmin, nmax + 1):
        res = subprocess.run([PLANTRI, '-pa', str(n)], capture_output=True, text=True).stdout
        for gi, line in enumerate(l for l in res.splitlines() if l.strip() and l[0].isdigit()):
            P = L.W.from_plantri(line)
            if Mmin <= len(P.edges) <= Mmax:
                out.append((f'n{n}#{gi}', line))
    return out


def work(args):
    name, line, es, osz = args
    t0 = time.time()
    P = L.W.from_plantri(line)
    tt = ['z'] * (len(P.edges) - 1)
    tp = L.make(P, es, tt)
    rec = dict(skeleton=name, line=line, n=P.n, m=len(P.edges), estar_id=es, estar=list(P.edges[es]),
               orbit_size=osz, degs=[len(P.rot[a]) for a in P.edges[es]])
    for fr in ('S', 'P'):
        us = [L.test_target(tp, fr, u) == 'pass' for u in L.U4]
        I = L.theta_interval(tp, fr)
        rec[fr] = dict(U=us, I=L.fmt_I(I))
        if I is None:
            rec[fr]['phase1'] = str(L.theta_phase1(tp, fr))
        for k, ok in enumerate(us):
            if not ok:
                rec[fr][f'U{k}_phase1'] = str(L.target_phase1(tp, fr, L.U4[k]))
    rec['secs'] = round(time.time() - t0, 2)
    return rec


def main():
    Mmax, nw, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    nmin, nmax = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (4, Mmax * 2 // 3)
    Mmin = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    sks = skeletons(Mmax, nmin, nmax, Mmin)
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            r = json.loads(l); done.add((r['line'], r['estar_id']))
    jobs = []
    for name, line in sks:
        P = L.W.from_plantri(line)
        for es, osz in CEN.orbit_reps(P):
            if (line, es) not in done:
                jobs.append((name, line, es, osz))
    jobs.sort(key=lambda j: L.W.from_plantri(j[1]).n + len(L.W.from_plantri(j[1]).edges))
    print(f'{len(sks)} skeletons, {len(jobs)} (skeleton, e*) jobs, m <= {Mmax}', flush=True)
    bad = 0
    with Pool(nw) as pool, open(outp, 'a') as fh:
        for rec in pool.imap_unordered(work, jobs, chunksize=1):
            fh.write(json.dumps(rec) + '\n'); fh.flush()
            ok = all(all(rec[f]['U']) and rec[f]['I'] is not None for f in ('S', 'P'))
            if not ok:
                bad += 1
                print('Z-FAIL', rec, flush=True)
    print('done; Z-fails', bad, flush=True)


if __name__ == '__main__':
    main()
