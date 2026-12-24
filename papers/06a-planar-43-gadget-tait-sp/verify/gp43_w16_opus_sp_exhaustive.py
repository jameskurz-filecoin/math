#!/usr/bin/env python3
"""Wave 16C (Opus) -- EXHAUSTIVE Marked-Parity census on series-parallel medials.

Graphs: Gamma = e0 || X for every plane 2-terminal SP graph X with n edges (n <= N), in canonical
alternating form (a series node has >= 2 ordered children none of which is series; a parallel node
has >= 2 ordered children none of which is parallel).  Markings: EVERY edge of Gamma, including e0,
gets an axis (H = crossed along the edge, V = across it): 2^(n+1) markings per graph (all-marked is the
hardest case; fewer marks only relax).  Value  s*(Gamma, marks) = max m with all loads <= 2/3 and every
marked vertex crossed along its axis w.p. >= m.  CPC(1/3) for SP medials <=> s* >= 2/3 always.
Float LP (HiGHS) for the census; the per-graph minima are re-certified exactly by
gp43_w16_opus_sp_exact_mp.py."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from gp43_w16_opus_sp_treelp import TreeLP, tree_str, leaves, CH_STATES, CV_STATES


def compositions(n, k):
    """ordered tuples of k positive ints summing to n"""
    if k == 1:
        yield (n,); return
    for a in range(1, n - k + 2):
        for rest in compositions(n - a, k - 1):
            yield (a,) + rest


@lru_cache(None)
def blocks(n, top):
    """canonical SP blocks with n edges whose root is NOT of kind `top` ('H','V' or None)."""
    out = []
    if n == 1:
        return ('e',)
    for kind in ('H', 'V'):
        if kind == top:
            continue
        for k in range(2, n + 1):
            for comp in compositions(n, k):
                for kids in product(*[blocks(c, kind) for c in comp]):
                    t = kids[0]
                    for c in kids[1:]:
                        t = (kind, t, c)
                    out.append(t)
    return tuple(out)


def mp_lp(t, marks, root_mark):
    lp = TreeLP(t, marks=marks)
    ub2 = []
    for d, r in lp.ub:
        d = dict(d); co = d.pop(0, 0)
        ub2.append((d, r - co * 2 / 3))
    rows = []
    for i, ax in marks.items():
        mu = lp.leaf_mu[i]
        S = CH_STATES if ax == 'H' else CV_STATES
        rows.append((mu, S))
    if root_mark:
        rows.append((lp.root_mu, CH_STATES if root_mark == 'H' else CV_STATES))
    for mu, S in rows:
        d = {0: 1}
        for s in S:
            for v, c in mu[s].items():
                d[v] = d.get(v, 0) - c
        ub2.append((d, 0))
    return lp, ub2


def mp_value(t, marks, root_mark):
    lp, ub2 = mp_lp(t, marks, root_mark)
    A = lil_matrix((len(ub2), lp.nvar)); b = np.zeros(len(ub2))
    for i, (d, r) in enumerate(ub2):
        for v, c in d.items(): A[i, v] = c
        b[i] = r
    E = lil_matrix((len(lp.eq), lp.nvar)); be = np.zeros(len(lp.eq))
    for i, (d, r) in enumerate(lp.eq):
        for v, c in d.items(): E[i, v] = c
        be[i] = r
    c = np.zeros(lp.nvar); c[0] = -1
    r = linprog(c, A_ub=A.tocsr(), b_ub=b, A_eq=E.tocsr(), b_eq=be,
                bounds=[(0, 1)] + [(0, None)] * (lp.nvar - 1), method='highs')
    assert r.status == 0, r.message
    return -r.fun


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    shard, nsh = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, 1)
    nmin = N if nsh > 1 else 1
    here = os.path.dirname(os.path.abspath(__file__))
    tag = f'n{N}' + (f'_shard{shard}of{nsh}' if nsh > 1 else '')
    out = open(os.path.join(here, '..', 'notes', 'grand_prize_43', f'wave16_opus_sp_exhaustive_{tag}.jsonl'), 'w')
    t0 = time.time()
    total_graphs = total_lps = 0
    worst = 9
    tight = 0
    for n in range(nmin, N + 1):
        B = [t for i, t in enumerate(blocks(n, None)) if i % nsh == shard]
        ng = 0
        for t in B:
            best = (9, None)
            for ax in product('HV', repeat=n + 1):
                marks = {i: ax[i] for i in range(n)}
                v = mp_value(t, marks, ax[n])
                total_lps += 1
                if v < best[0] - 1e-12:
                    best = (v, ''.join(ax))
            ng += 1
            total_graphs += 1
            worst = min(worst, best[0])
            tight += abs(best[0] - 2 / 3) < 1e-9
            out.write(json.dumps(dict(n=n, tree=tree_str(t), min_mp=best[0], argmin=best[1])) + '\n')
            if best[0] < 2 / 3 - 1e-9:
                print('!!!!! CANDIDATE FAILURE', tree_str(t), best, flush=True)
        print(f'n={n}: {len(B)} canonical blocks, worst so far {worst:.12f}, tight(=2/3) {tight}/{total_graphs}, LPs {total_lps}, {time.time()-t0:.0f}s', flush=True)
    out.close()
