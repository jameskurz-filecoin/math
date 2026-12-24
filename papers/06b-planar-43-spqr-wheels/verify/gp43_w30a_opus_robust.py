#!/usr/bin/env python3
"""Wave 30A (Opus): exact ROBUST G_theta-closure certificates (decision trees) for skeletons failing the Z-test.

Robust closure of (Gamma_R, e*): for EVERY typing of the other edges by real child types, with R-children of
ARBITRARY classes (theta_S, theta_P) in [0,1]^2, the piece realises U0..U3 and M(theta) for some theta, in
frame S and in frame P.

Minimal letters (everything else dominates one of them): cS, cP (compound, K1), r00, r01, r10, r11 (R-child
GG({a},{b}) at the four corners of [0,1]^2; corners suffice because, for each single child parameter, the
feasible parameter set is an interval -- see the note, Lemma C).  'z' (= conv U) is contained in every letter.

Certificate: a decision tree.  A node is a partial assignment {position: letter}, all other positions z.  If the
node passes (all 10 (frame, target) checks), every typing extending it passes (monotonicity) -> leaf.  Otherwise
branch on the next position into its 6 letters.  If every leaf passes, robust closure is proved.  A failing node
with all positions assigned is a concrete counterexample (corner classes).
Usage: robust.py <zcensus.jsonl> <workers> <out.jsonl> [maxdepth] [maxnodes]
"""
import os
import sys
import json
import time
from fractions import Fraction as F
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w30a_opus_lib as L   # noqa: E402


def R(a, b):
    return ('r', (F(a),) * 2, (F(b),) * 2)


LET = {'cS': 'cS', 'cP': 'cP', 'r00': R(0, 0), 'r01': R(0, 1), 'r10': R(1, 0), 'r11': R(1, 1)}
LETTERS = list(LET)


def score(line, es, assign, m1):
    tt = [LET[assign[i]] if i in assign else 'z' for i in range(m1)]
    tp = L.make(line, es, tt)
    sc, det = 0, {}
    for fr in ('S', 'P'):
        us = [L.test_target(tp, fr, u) == 'pass' for u in L.U4]
        I = L.theta_interval(tp, fr)
        det[fr] = dict(U=us, I=L.fmt_I(I))
        sc += sum(us) + (I is not None)
    return sc, det


def work(args):
    line, es, assign, m1 = args
    sc, det = score(line, es, assign, m1)
    return assign, sc, det


def certify(pool, line, es, m1, maxdepth, maxnodes, log):
    t0 = time.time()
    # single-position scan (also orders the positions)
    jobs = [(line, es, {i: t}, m1) for i in range(m1) for t in LETTERS]
    single = {}
    for assign, sc, det in pool.imap_unordered(work, jobs, chunksize=1):
        (i, t), = assign.items()
        single[(i, t)] = sc
    order = sorted(range(m1), key=lambda i: (-min(single[(i, t)] for t in LETTERS),
                                             -sum(single[(i, t)] for t in LETTERS), i))
    frontier = [{}]
    nodes, leaves, depth = 0, 0, 0
    tree = []          # (assignment as list, pass)
    while frontier:
        if depth >= min(maxdepth, m1):
            return dict(status='undecided', depth=depth, frontier=len(frontier), nodes=nodes, order=order,
                        secs=round(time.time() - t0, 1), example=[sorted(a.items()) for a in frontier[:5]])
        pos = order[depth]
        jobs = [(line, es, {**a, pos: t}, m1) for a in frontier for t in LETTERS]
        nodes += len(jobs)
        if nodes > maxnodes:
            return dict(status='undecided', depth=depth, frontier=len(frontier), nodes=nodes, order=order,
                        secs=round(time.time() - t0, 1), example=[sorted(a.items()) for a in frontier[:5]])
        nxt = []
        for assign, sc, det in pool.imap_unordered(work, jobs, chunksize=1):
            if sc == 10:
                leaves += 1; tree.append((sorted(assign.items()), True))
            else:
                nxt.append(assign)
                if len(assign) == m1:
                    return dict(status='COUNTEREXAMPLE', typing=[assign[i] for i in range(m1)], detail=det,
                                order=order, secs=round(time.time() - t0, 1))
        print(f'   depth {depth+1} pos {pos}: {len(jobs)} nodes, {len(jobs)-len(nxt)} leaves, frontier {len(nxt)}',
              flush=True, file=log)
        frontier = nxt
        depth += 1
    return dict(status='PROVED', depth=depth, nodes=nodes, leaves=leaves, order=order[:depth],
                secs=round(time.time() - t0, 1), tree=tree)


def main():
    src, nw, outp = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    maxdepth = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    maxnodes = int(sys.argv[5]) if len(sys.argv) > 5 else 60000
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            r = json.loads(l); done.add((r['line'], r['estar_id']))
    todo = []
    for l in open(src):
        r = json.loads(l)
        if all(all(r[f]['U']) and r[f]['I'] is not None for f in 'SP'):
            continue
        if (r['line'], r['estar_id']) not in done:
            todo.append(r)
    todo.sort(key=lambda r: r['m'])
    print(len(todo), 'Z-failing (skeleton, e*) to certify', flush=True)
    with Pool(nw) as pool:
        for r in todo:
            print(r['skeleton'], r['line'], 'e*', r['estar'], flush=True)
            res = certify(pool, r['line'], r['estar_id'], r['m'] - 1, maxdepth, maxnodes, sys.stdout)
            rec = dict(skeleton=r['skeleton'], line=r['line'], m=r['m'], estar_id=r['estar_id'], estar=r['estar'],
                       **res)
            with open(outp, 'a') as fh:
                fh.write(json.dumps(rec) + '\n')
            print('  ->', res['status'], {k: v for k, v in res.items() if k not in ('tree', 'detail')}, flush=True)


if __name__ == '__main__':
    main()
