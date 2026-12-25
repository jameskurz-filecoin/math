#!/usr/bin/env python3
"""Exact Fraction verification of all 149 reducible configurations (20,781 target patterns,
88,595 branch-and-bound nodes, 0 failures) for planar graphs of girth >= 6.
"""
import argparse
import os
import random
import time
from multiprocessing import Pool, cpu_count

from cert6 import Cfg, bnb
from fams6 import cyc, famA, structD

os.environ.setdefault("OMP_NUM_THREADS", "1")


def build_configs():
    C = {}
    for k in range(1, 8):
        C[f"A{k}"] = famA(k)
    C["B0_6"] = cyc(6, 0)
    for n in range(6, 14):
        C[f"B{n}"] = cyc(n, 1)
        C[f"B0_{n}"] = cyc(n, 0)
    for i, (d, E) in enumerate(structD()):
        C[f"D{i}"] = (d, E)
    return C


_CONFIGS = None
_CACHE = {}


def _init_worker(configs):
    global _CONFIGS, _CACHE
    _CONFIGS = configs
    _CACHE = {}


def _job(a):
    nm, T = a
    if nm not in _CACHE:
        _CACHE[nm] = Cfg(*_CONFIGS[nm])
    return nm, T, bnb(_CACHE[nm], T)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=max(1, min(cpu_count(), 10)))
    args = ap.parse_args()

    t0 = time.time()
    C = build_configs()
    assert len(C) == 149, f"Expected 149 configurations, got {len(C)}"
    J = []
    for nm, spec in C.items():
        cfg = Cfg(*spec)
        J.extend((nm, T) for T in cfg.pats())
    assert len(J) == 20781, f"Expected 20,781 patterns, got {len(J)}"
    random.Random(1).shuffle(J)

    res = {}
    with Pool(args.procs, initializer=_init_worker, initargs=(C,)) as pool:
        for nm, T, (ok, n, ms, f) in pool.imap_unordered(_job, J, chunksize=8):
            q = res.setdefault(nm, [0, 0, 0, 9.0, None])
            q[0] += 1
            q[1] += n
            q[3] = min(q[3], ms)
            if not ok:
                q[2] += 1
                q[4] = ([v for v in range(len(C[nm][0])) if v not in T], f)

    tot_pats = sum(q[0] for q in res.values())
    tot_nodes = sum(q[1] for q in res.values())
    tot_fails = sum(q[2] for q in res.values())
    bad = [nm for nm, q in res.items() if q[2]]
    d_min_slack = min(q[3] for nm, q in res.items() if nm[0] == "D")

    assert tot_fails == 0 and not bad, f"Failures in {len(bad)} configs: {bad[:5]}"
    assert tot_pats == 20781, f"Expected 20,781 patterns, got {tot_pats}"
    print(
        f"verify_planar_g6: PASS — {len(res)}/149 configurations | {tot_pats} patterns | "
        f"{tot_nodes} exact-Fraction nodes | {tot_fails} failures | "
        f"D-family min slack = {d_min_slack:.5f} | {time.time() - t0:.1f}s"
    )


if __name__ == "__main__":
    main()
