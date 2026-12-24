#!/usr/bin/env python3
"""Wave 16D (Opus): exhaustive exact test of the TRUE face law with correlated Y-bits.

For a quadrangulation Q (both shore orientations), a triangulation T of M (one diagonal per
degree-4 face, a fan in larger faces), a proper 4-colouring cX of T and a proper 4-colouring cY of M*,
compute   max_H ex(H) = 2*S(H) - 3|E(H)|   exactly (C++ DFS) over all H in a state family:
  'compat' : N_H(y) is empty, a 2- or 3-subset of a triangle of T in f_y, or the union of two
             T-triangles of f_y sharing a chord (a 'T-quad', = full star when deg y = 4).
  'all4'   : every subset of size 0,2,3,4 of the corners (degree-4 faces only; incompatible allowed).
Pendant edges are omitted (they only lower ex).  Target: max over nonempty H <= 0 (conjecture), and
we record the exact maximum.

Usage: python3 gp43_w16_opus_corr_exhaust.py MODE NMIN NMAX [MAXGRAPHS] [NCOLX] [NCOLY] [WORKER NW]
"""
import itertools, os, random, subprocess, sys, json, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import gp43_w5_opus_4ct_lib as L
import gp43_w16_opus_corr_lib as C

ENUM = os.environ.get("CORR_ENUM", "/tmp/w16d/corr_enum")


def states_for(cq, y, mode):
    Q = cq.Q
    c = cq.corners[y]
    if mode == "all4":
        S = [()]
        for r in range(2, len(c) + 1):
            S += [tuple(sorted(s)) for s in itertools.combinations(c, r)]
        return S
    if mode == "tpoly":
        # every subset S (|S| >= 2) whose cyclically consecutive corners are T-adjacent: the vertex set
        # of a T-polygon (a union of T-triangles of f_y) = exactly the level-set shapes of face-greedy.
        Tadj = set()
        for t in cq.tri[y]:
            for a, b in itertools.combinations(t, 2):
                Tadj.add(frozenset((a, b)))
        out = [()]
        for r in range(2, len(c) + 1):
            for S in itertools.combinations(c, r):      # c is in cyclic order, so S is too
                if r == 2:
                    ok = frozenset(S) in Tadj
                else:
                    ok = all(frozenset((S[i], S[(i + 1) % r])) in Tadj for i in range(r))
                if ok:
                    out.append(tuple(sorted(S)))
        return out
    S = {()}
    tris = cq.tri[y]
    for t in tris:
        for r in (2, 3):
            for s in itertools.combinations(t, r):
                S.add(tuple(sorted(s)))
    for t1, t2 in itertools.combinations(tris, 2):
        u = set(t1) | set(t2)
        if len(u) == 4:
            S.add(tuple(sorted(u)))
    return sorted(S, key=lambda s: (len(s), s))


def run_enum(Q, labs, ys, st):
    lines = [f"{Q.n} {Q.m}"] + [f"{u} {v}" for u, v in Q.edges] + [str(len(labs))]
    lines += [" ".join(map(str, l)) for l in labs]
    lines.append(str(len(ys)))
    for y in ys:
        lines.append(str(len(st[y])))
        for s in st[y]:
            ids = [Q.eidx(y, x) for x in s]
            fl = len(s) >= 4   # flagged: a full T-quad / T-polygon with >= 4 corners (correlated-bit state)
            lines.append(" ".join(map(str, [(-1 if fl else 1) * len(ids)] + ids)))
    out = subprocess.run([ENUM], input="\n".join(lines) + "\n", capture_output=True, text=True).stdout.split("\n")
    best, bestNE, nodes, bestF = map(int, out[0].split())
    arg = list(map(int, out[1].split()))
    argF = list(map(int, out[2].split()))
    stF = {ys[i]: st[ys[i]][argF[i]] for i in range(len(ys))} if argF and argF[0] >= 0 else {}
    return best, bestNE, nodes, {ys[i]: st[ys[i]][arg[i]] for i in range(len(ys))}, bestF, stF


def main():
    mode = sys.argv[1]; nmin, nmax = int(sys.argv[2]), int(sys.argv[3])
    maxg = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
    ncx = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    ncy = int(sys.argv[6]) if len(sys.argv) > 6 else 3
    worker, nw = (int(sys.argv[7]), int(sys.argv[8])) if len(sys.argv) > 8 else (0, 1)
    maxdeg = int(os.environ.get("CORR_MAXYDEG", "4"))
    src = os.environ.get("CORR_SRC", "")
    rng = random.Random(16 + worker)
    t0 = time.time()
    glob_best = None; total = 0; fbest = None
    for n in range(nmin, nmax + 1):
        if src:
            rots = L.read_planar_code(open(src.replace("NN", str(n)), "rb").read())
        else:
            rots = L.plantri(["-qc4"], n)
        idxs = list(range(len(rots)))
        if len(idxs) > maxg:
            idxs = sorted(random.Random(n).sample(idxs, maxg))
        nbest = None; cnt = 0
        for gi in idxs:
            if gi % nw != worker: continue
            Q0 = L.Quad(rots[gi], f"qc4_{n}_{gi}")
            for orient, Q in (("a", Q0), ("b", C.swap_sides(Q0))):
                cq = C.CQ(Q)
                if max(len(c) for c in cq.corners.values()) > maxdeg: continue
                ys = sorted(Q.Y, key=lambda y: -len(cq.corners[y]))
                d4 = [y for y in ys if len(cq.corners[y]) >= 4]
                choices = list(itertools.product(*[range(len(cq.corners[y])) if len(cq.corners[y]) > 4 else (0, 1) for y in d4]))
                nch = int(os.environ.get("CORR_NCH", "8"))
                if len(choices) > nch:
                    choices = [tuple(rng.randrange(len(cq.corners[y]) if len(cq.corners[y]) > 4 else 2) for y in d4) for _ in range(nch)]
                for ch in choices:
                    cq.set_triangulation(dict(zip(d4, ch)))
                    TE = cq.T_edges()
                    cXs = L.all_colourings(Q.X, TE)
                    if len(cXs) > ncx: cXs = rng.sample(cXs, ncx)
                    cYs = L.all_colourings(Q.Y, Q.MY)
                    if len(cYs) > ncy: cYs = rng.sample(cYs, ncy)
                    st = {y: states_for(cq, y, mode) for y in ys}
                    for cX in cXs:
                        for cY in cYs:
                            labs = C.labelings(Q, cX, cY)
                            best, bestNE, nodes, arg, bestF, argF = run_enum(Q, labs, ys, st)
                            cnt += 1; total += 1
                            if bestF > -(1 << 59) and (fbest is None or bestF > fbest[0]):
                                fbest = (bestF, Q.name + orient, ch, {y: argF[y] for y in argF if argF[y]})
                            rec = (bestNE, Q.name + orient, ch, {y: arg[y] for y in arg if arg[y]})
                            if nbest is None or bestNE > nbest[0]:
                                nbest = rec
                            if glob_best is None or bestNE > glob_best[0]:
                                glob_best = rec
                            if bestNE > 0:
                                print("!!! VIOLATION", rec, "cX", cX, "cY", cY, flush=True)
        print(f"[{mode} w{worker}] n={n} graphs={len(idxs)} laws={cnt} max_nonempty_ex={nbest[0] if nbest else None} "
              f"at {nbest[1:3] if nbest else ''} | fullquad max={fbest[0] if fbest else None} [{time.time()-t0:.0f}s]", flush=True)
    print("FULLQUAD max ex over H containing a full T-quad:", fbest, flush=True)
    print("DONE", mode, "total laws", total, "global max nonempty ex", glob_best[0] if glob_best else None,
          glob_best[1:] if glob_best else "", flush=True)


if __name__ == "__main__":
    main()
