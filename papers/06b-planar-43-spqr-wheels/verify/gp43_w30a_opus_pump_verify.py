#!/usr/bin/env python3
"""Wave 30A (Opus): the wheel M(1/2) certificates for ALL n, by pumping, with an independent checker.

1. Base sextuples (found by gp43_w30a_opus_pump.py; recomputed here and frozen to JSON): frame S at n = 18, 20,
   frame P at n = 16, 18, each with a pumpable window [c, c+7] (four columns pure-braid in four distinct phases,
   two columns P(+-2) on the window).
2. Pumping: insert one period (4 vertices) after position c+3, copying the 4-periodic used-edge pattern of the
   window; repeat.  Every pumped instance is checked from scratch by check(), which knows nothing about pumping:
     - every column is a Hamiltonian cycle of C_n(1,2) (degree 2 everywhere, connected) or a figure-eight at 0
       (degree 4 at 0, 2 elsewhere, connected; loops recovered by walking; pairing TT or PP as required),
     - every vertex j != 0 has each class P, T, X in exactly two columns (Z law with weights 1/6),
     - every edge (including the four at 0) is used by at most 4 columns (usage <= 2/3),
     - the states at 0 are exactly D=, Dx, h1, h2, RJ, RJ in the frame's dictionary (target M(1/2)).
Usage: pump_verify.py <nmax> <out.json>
"""
import os
import sys
import json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w30a_opus_circ as C   # noqa: E402
import gp43_w30a_opus_pump as PU  # noqa: E402

TARGET = sorted(['D=', 'Dx', 'h1', 'h2', 'RJ', 'RJ'])


def off(a, b, n):
    d = (b - a) % n
    return d if d <= 2 else d - n


def check(n, cols, frame):
    """cols: list of (edge set of frozensets, kind in {'ham','TT','PP'}).  Returns (ok, message)."""
    from collections import Counter
    states, use = [], Counter()
    cls_cnt = {j: Counter() for j in range(1, n)}
    for es, kind in cols:
        deg = Counter()
        for e in es:
            a, b = tuple(e)
            assert {off(a, b, n)} <= {1, 2, -1, -2}, 'not a C_n(1,2) edge'
            deg[a] += 1; deg[b] += 1
        want0 = 2 if kind == 'ham' else 4
        if deg[0] != want0 or any(deg[j] != 2 for j in range(1, n)):
            return False, f'degree failure in a {kind} column'
        # connectivity by walking
        adj = {j: [] for j in range(n)}
        for e in es:
            a, b = tuple(e); adj[a].append(b); adj[b].append(a)
        seen, stack = {0}, [0]
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if w not in seen:
                    seen.add(w); stack.append(w)
        if len(seen) != n:
            return False, f'{kind} column disconnected'
        # state at 0
        o0 = frozenset(off(0, w, n) for w in adj[0])
        if kind == 'ham':
            st = C.PAIR_STATE_S[o0]
        else:
            # recover the loops: walk from 0 along a first edge until back at 0
            first = adj[0][0]; prev, cur = 0, first
            while cur != 0:
                nxt = [w for w in adj[cur] if w != prev][0]
                prev, cur = cur, nxt
            pair = frozenset((off(0, first, n), off(0, prev, n)))
            got = 'TT' if pair in (frozenset((1, 2)), frozenset((-1, -2))) else (
                'PP' if pair in (frozenset((-1, 1)), frozenset((-2, 2))) else 'cross')
            if got != kind:
                return False, f'figure-eight pairing {got} != {kind}'
            st = 'RJ' if kind == 'TT' else 'EJ'
        states.append(st if frame == 'S' else C.RHO[st])
        for j in range(1, n):
            cls_cnt[j][C.CLS[frozenset(off(j, w, n) for w in adj[j])]] += 1
        for e in es:
            use[e] += 1          # every edge, including the four at 0 (their other quad is a Z child)
    for j in range(1, n):
        if cls_cnt[j] != Counter({'P': 2, 'T': 2, 'X': 2}):
            return False, f'class counts at {j}: {dict(cls_cnt[j])}'
    if max(use.values()) > 4:
        return False, 'edge used more than 4 times'
    if sorted(states) != TARGET:
        return False, f'states at 0: {sorted(states)}'
    return True, 'ok'


def pump(n, cols, c):
    """insert one period after position c+3 (new n = n+4).  Requires the used-edge pattern to be 4-periodic on
    [c, c+7] for every column (checked)."""
    m = n + 4
    out = []
    for es, kind in cols:
        used = lambda a, d: frozenset((a % n, (a + d) % n)) in es   # noqa: E731
        for a in range(c, c + 4):
            for d in (1, 2):
                if a + 4 + d <= c + 7 and used(a, d) != used(a + 4, d):
                    raise AssertionError('window not 4-periodic')
        new = set()
        for a in range(m):
            for d in (1, 2):
                if a < c:
                    u = used(a, d) if a + d < c + 4 else used(a, d)
                elif a + d <= c + 7:
                    u = used(c + ((a - c) % 4), d)
                elif a >= c + 4:
                    u = used(a - 4, d)
                else:
                    u = used(a, d)
                if u:
                    new.add(frozenset((a % m, (a + d) % m)))
        out.append((frozenset(new), kind))
    return m, out


def base(n, frame):
    for c in range(3, n - 10):
        sol = PU.solve(n, frame, c)
        if sol:
            cols = []
            for mult, st, col in sol:
                cols += [(col[0], col[1])] * mult
            return c, cols
    return None


def main():
    nmax, outp = int(sys.argv[1]), sys.argv[2]
    rep = {}
    for frame, bases in (('S', (18, 20)), ('P', (16, 18))):
        for n0 in bases:
            c, cols = base(n0, frame)
            ok, msg = check(n0, cols, frame)
            assert ok, (frame, n0, msg)
            key = f'{frame}_{n0}'
            rep[key] = dict(frame=frame, n0=n0, window=[c, c + 7],
                            base=[dict(kind=k, edges=sorted(sorted(e) for e in es)) for es, k in cols], checked=[n0])
            n, cur = n0, cols
            while n + 4 <= nmax:
                n, cur = pump(n, cur, c)
                ok, msg = check(n, cur, frame)
                if not ok:
                    rep[key]['FAIL'] = [n, msg]
                    print('FAIL', frame, n, msg, flush=True)
                    break
                rep[key]['checked'].append(n)
            print(frame, n0, 'window', c, 'checked n =', rep[key]['checked'][0], '..', rep[key]['checked'][-1],
                  'step 4: all ok' if 'FAIL' not in rep[key] else rep[key]['FAIL'], flush=True)
    json.dump(rep, open(outp, 'w'))


if __name__ == '__main__':
    main()
