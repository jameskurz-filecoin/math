#!/usr/bin/env python3
"""Wave 22D (Opus): HH-interface closure census over all 3-connected plane skeletons.

For every 3-connected plane graph from plantri -pa n (n in [nmin, nmax]) with m <= M edges, every reference
edge up to automorphism, every typing of the other m-1 edges over the DOMINANT slots {cS, cP, r} (real
edges dominate everything; a plain child dominates a compound child in the same frame since K1 is inside
F_pl), up to the stabiliser of e*, both frames, targets U0..U3 and V0: exact pass/fail
(gp43_w22d_opus_verify_hh.work).  All pass on a skeleton  =>  R-nodes on that skeleton realise H_p in both
frames for any children (Theorem 2 of the note).
Usage: hh_census.py <M> <workers> <out.jsonl> [nmin nmax]
"""
import os
import sys
import json
import time
import collections
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w22d_opus_verify_hh as VHH   # noqa: E402
import gp43_w22d_opus_census as CEN      # noqa: E402

VHH.SLOTS = ('cS', 'cP', 'r')


def main():
    M, nw, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    nmin, nmax = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (4, 8)
    sks = CEN.skeletons(M, nmin, nmax)
    sks.sort(key=lambda t: len(t[2].edges))
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            r = json.loads(l); done.add((r['line'], r['estar_id']))
    print(f'{len(sks)} skeletons with <= {M} edges (n = {nmin}..{nmax})', flush=True)
    with Pool(nw) as pool:
        for name, line, P in sks:
            for es, osz in CEN.orbit_reps(P):
                if (line, es) in done:
                    continue
                t0 = time.time()
                reps = VHH.typing_reps(P, es, True)
                wt = dict(reps)
                cnt = collections.Counter(); fails = []
                for tt, out in pool.imap_unordered(VHH.work, [(line, es, tt) for tt, _ in reps], chunksize=2):
                    for fr, nm, st, val in out:
                        cnt[st == 'pass'] += 1
                        if st != 'pass':
                            fails.append((''.join(x[0] + (x[1] if len(x) > 1 else '') for x in tt), fr, nm, st, val))
                rec = dict(skeleton=name, line=line, n=P.n, m=len(P.edges), estar_id=es, estar=list(P.edges[es]),
                           orbit_size=osz, typing_classes=len(reps), tests=sum(cnt.values()),
                           passes=cnt[True], fails=len(fails), fail_list=fails[:200],
                           fail_targets=dict(collections.Counter((f[1], f[2]) for f in fails)),
                           secs=round(time.time() - t0, 1))
                with open(outp, 'a') as fh:
                    fh.write(json.dumps(rec) + '\n')
                print(name, line, 'm', len(P.edges), 'e*', P.edges[es], 'classes', len(reps), 'tests', rec['tests'],
                      'FAILS', len(fails), rec['fail_targets'], f'{rec["secs"]}s', flush=True)


if __name__ == '__main__':
    main()
