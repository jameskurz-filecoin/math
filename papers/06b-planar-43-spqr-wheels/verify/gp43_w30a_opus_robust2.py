#!/usr/bin/env python3
"""Wave 30A (Opus): robust G_theta-closure certificates with MEET letters and adaptive branching.

Every real child type contains one of three meet families (own frame-S coordinates of the child):
   A = conv(U0..U3, Vsym)          = G_1 in frame S       (contained in cS, r10, r11)
   B = conv(U0..U3, rho Vsym)      = rho G_1 (frame P)    (contained in cP, r01, r11)
   H = conv(U0..U3, V0, rho V0)    = GG({0},{0})          (= r00)
(cS = K1 in frame S contains A; cP = rho K1 contains B; r_ab = GG({a},{b}) contains A if a = 1, B if b = 1, and
equals H if a = b = 0; plain children and real edges dominate compound ones.)  By the corner lemma it suffices
to treat R-children at the four corners (a, b) in {0,1}^2.  So a decision tree whose nodes branch a position into
{A, B, H} (other positions Z = conv U) and whose leaves all pass proves robust closure.

Adaptive branching: at each failing node every unassigned position p is scored by min over letters of the
number of passed checks (U0..U3 + theta-interval, two frames: 10 checks); the best p is branched.  All child
nodes are evaluated anyway, so the scores are reused.
Usage: robust2.py <zcensus.jsonl> <workers> <out.jsonl> [maxnodes]
"""
import os
import sys
import json
import time
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w30a_opus_lib as L   # noqa: E402
D = L.D

VS = tuple(L.VSYM)
A_V = sorted(set([tuple(u) for u in L.U4] + [VS]))
B_V = sorted(set([tuple(u) for u in L.U4] + [tuple(D.rho(list(VS)))]))
H_V = sorted(set([tuple(u) for u in L.U4] + [tuple(L.V0), tuple(D.rho(list(L.V0)))]))
LET = {'A': ('fam', 'S', A_V, {'J': False, 'RJ': True, 'EJ': False}),
       'B': ('fam', 'S', B_V, {'J': False, 'RJ': False, 'EJ': True}),
       'H': ('fam', 'S', H_V, {'J': False, 'RJ': True, 'EJ': True})}
LETTERS = list(LET)


def ctype(t):
    if t == 'z':
        return L.child_type('z')
    k, fr, V, ch = LET[t]
    return (k, fr, L.H_of_verts(V), ch)


def evaluate(args):
    line, es, assign, m1 = args
    P = L.W.from_plantri(line)
    others = [e for e in range(len(P.edges)) if e != es]
    tau = {e: ctype(assign.get(i, 'z')) for i, e in enumerate(others)}
    tp = D.TypedPiece(P, es, tau)
    sc, det = 0, {}
    for fr in ('S', 'P'):
        us = [L.test_target(tp, fr, u) == 'pass' for u in L.U4]
        I = L.theta_interval(tp, fr)
        det[fr] = dict(U=us, I=L.fmt_I(I))
        sc += sum(us) + (I is not None)
    return tuple(sorted(assign.items())), sc, det


def certify(pool, line, es, m1, maxnodes, log):
    t0 = time.time()
    root = evaluate((line, es, {}, m1))
    if root[1] == 10:
        return dict(status='PROVED', nodes=1, leaves=1, tree=[[[], True]], secs=0)
    frontier = [{}]
    nodes, tree = 1, []
    depth = 0
    while frontier:
        jobs = []
        for a in frontier:
            for p in range(m1):
                if p in a:
                    continue
                for t in LETTERS:
                    jobs.append((line, es, {**a, p: t}, m1))
        nodes += len(jobs)
        if nodes > maxnodes:
            return dict(status='undecided', depth=depth, frontier=len(frontier), nodes=nodes,
                        secs=round(time.time() - t0, 1), example=[sorted(a.items()) for a in frontier[:5]])
        res = {}
        for key, sc, det in pool.imap_unordered(evaluate, jobs, chunksize=1):
            res[key] = (sc, det)
        nxt = []
        for a in frontier:
            best = None
            for p in range(m1):
                if p in a:
                    continue
                scs = [res[tuple(sorted({**a, p: t}.items()))][0] for t in LETTERS]
                key = (min(scs), sum(scs), -p)
                if best is None or key > best[0]:
                    best = (key, p)
            p = best[1]
            for t in LETTERS:
                b = {**a, p: t}
                sc, det = res[tuple(sorted(b.items()))]
                if sc == 10:
                    tree.append([sorted(b.items()), True])
                else:
                    if len(b) == m1:
                        return dict(status='COUNTEREXAMPLE_MEET', typing=[b[i] for i in range(m1)], detail=det,
                                    secs=round(time.time() - t0, 1))
                    nxt.append(b)
        depth += 1
        print(f'   depth {depth}: frontier {len(frontier)} -> {len(nxt)}, leaves so far {len(tree)}, '
              f'tests {nodes}, {time.time()-t0:.0f}s', flush=True, file=log)
        frontier = nxt
    return dict(status='PROVED', depth=depth, nodes=nodes, leaves=len(tree), secs=round(time.time() - t0, 1),
                tree=tree)


def main():
    src, nw, outp = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    maxnodes = int(sys.argv[4]) if len(sys.argv) > 4 else 100000
    only = os.environ.get('W30A_ONLY')
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            r = json.loads(l); done.add((r['line'], r['estar_id']))
    todo = []
    for l in open(src):
        r = json.loads(l)
        if 'S' in r and all(all(r[f]['U']) and r[f]['I'] is not None for f in 'SP') and not only:
            continue
        if only and r['skeleton'] not in only.split(','):
            continue
        if (r['line'], r['estar_id']) not in done:
            todo.append(r)
    todo.sort(key=lambda r: r['m'])
    print(len(todo), '(skeleton, e*) to certify', flush=True)
    with Pool(nw) as pool:
        for r in todo:
            print(r['skeleton'], r['line'], 'e*', r['estar'], flush=True)
            res = certify(pool, r['line'], r['estar_id'], r['m'] - 1, maxnodes, sys.stdout)
            rec = dict(skeleton=r['skeleton'], line=r['line'], m=r['m'], estar_id=r['estar_id'], estar=r['estar'],
                       letters=LETTERS, **res)
            with open(outp, 'a') as fh:
                fh.write(json.dumps(rec) + '\n')
            print('  ->', res['status'], {k: v for k, v in res.items() if k not in ('tree', 'detail')}, flush=True)


if __name__ == '__main__':
    main()
