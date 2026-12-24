#!/usr/bin/env python3
"""Wave 16D (Opus): exact toolkit for the TRUE face law on quadrangulations with Y-faces of degree 4
("correlated-bit" setting: a degree-4 Y-vertex has ONE bit, shared by both triangles of its face).

Objects (all exact integers / Fractions):
  Q        simple plane quadrangulation, shores X (side 0) and Y (side 1), rotation system.
  corners  corners[y] = cyclic list of the X-neighbours of y = boundary of the face f_y of M.
  T        M plus a triangulation of every face f_y (deg 4: one diagonal; deg >= 5: a fan).
  law      cX proper on T, cY proper on G_Y (>= M*); 18 labelings (P_X, P_Y, sigma).
  S(H)     = sum over the 18 labelings of cyc(H cap F_s)   (integer).
  ex(H)    = 2 S(H) - 3 |E(H)|  ( = 36 E[cyc] - 3|E(H)| ).   Target: ex(H) <= 0  <=>  E[cyc] <= |E(H)|/12.

Imports the Wave 5D library read-only (plantri I/O, Quad, colourings).
"""
import itertools, os, random, sys
from fractions import Fraction
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gp43_w5_opus_4ct_lib as L

PAIRINGS = L.PAIRINGS


class DSU:
    __slots__ = ("p",)

    def __init__(self, n):
        self.p = list(range(n))

    def find(self, a):
        p = self.p
        while p[a] != a:
            p[a] = p[p[a]]; a = p[a]
        return a

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.p[a] = b
        return True


def swap_sides(Q):
    """Same quadrangulation with the roles of X and Y exchanged (relabel so side[0] == 1 -> 0)."""
    # L.Quad puts vertex 0 in X.  Pick a Y-vertex as new vertex 0.
    y0 = Q.Y[0]
    perm = [y0] + [v for v in range(Q.n) if v != y0]
    inv = {v: i for i, v in enumerate(perm)}
    rot = [[inv[u] for u in Q.rot[v]] for v in perm]
    return L.Quad(rot, Q.name + "_sw")


class CQ:
    """Quadrangulation + chosen triangulation T of M (per-face diagonal / fan)."""

    def __init__(self, Q):
        self.Q = Q
        self.n, self.m = Q.n, Q.m
        self.edges = Q.edges
        self.corners = {y: list(Q.rot[y]) for y in Q.Y}
        self.MX = [tuple(e) for e in Q.MX]
        self.MY = [tuple(e) for e in Q.MY]
        self.tri = {}       # y -> list of triangles (tuples of X-vertices) triangulating f_y
        self.chords = {}    # y -> list of chords (pairs) added inside f_y

    def set_triangulation(self, choice):
        """choice[y] = index k: deg-4 -> diagonal (c_k, c_{k+2}); deg>=5 -> fan from c_k."""
        self.tri, self.chords = {}, {}
        for y, c in self.corners.items():
            d = len(c)
            k = choice.get(y, 0) % d
            if d == 3:
                self.tri[y] = [tuple(c)]; self.chords[y] = []
                continue
            a = c[k]
            ring = [c[(k + i) % d] for i in range(d)]
            self.tri[y] = [(a, ring[i], ring[i + 1]) for i in range(1, d - 1)]
            self.chords[y] = [tuple(sorted((a, ring[i]))) for i in range(2, d - 1)]
        return self

    def T_edges(self):
        s = set(tuple(sorted(e)) for e in self.MX)
        for y in self.chords:
            for e in self.chords[y]:
                s.add(e)
        return sorted(s)


def labelings(Q, cX, cY):
    """18 labelings (tuples) of the product law."""
    out = []
    for P in PAIRINGS:
        sX = {x: (0 if cX[x] in P[0] else 1) for x in Q.X}
        for PY in PAIRINGS:
            sY = {y: (0 if cY[y] in PY[0] else 1) for y in Q.Y}
            for sig in (0, 1):
                lab = [0] * Q.n
                for x in Q.X: lab[x] = sX[x]
                for y in Q.Y: lab[y] = sY[y] ^ sig
                out.append(tuple(lab))
    return out


def S_of(Q, labs, Hids):
    """sum over labelings of cyc(H cap F)."""
    tot = 0
    E = Q.edges
    for lab in labs:
        d = DSU(Q.n); c = 0
        for i in Hids:
            u, v = E[i]
            if lab[u] == lab[v]:
                if not d.union(u, v):
                    c += 1
        tot += c
    return tot


def ex_true(Q, labs, Hids):
    """2 S - 3|H| scaled to 18 labelings: equals 36 E[cyc] - 3|E(H)|."""
    S = S_of(Q, labs, Hids)
    assert len(labs) == 18
    return 2 * S - 3 * len(Hids)


def credit_value(Q, labs, w):
    """exact E[credit_w] over the labelings (Fraction): credit = 2 w(maxforest in F) - w(F)."""
    tot = 0
    E = Q.edges
    order = sorted(range(Q.m), key=lambda i: -w[i])
    for lab in labs:
        d = DSU(Q.n); f = 0; F = 0
        for i in order:
            u, v = E[i]
            if lab[u] == lab[v] and w[i] > 0:
                F += w[i]
                if d.union(u, v):
                    f += w[i]
        tot += 2 * f - F
    return Fraction(tot, len(labs))


def proper(edges, col):
    return all(col[u] != col[v] for u, v in edges)


def H_from_states(cq, states):
    """states[y] = tuple of X-corners used by y (N_H(y)); returns sorted edge ids."""
    Q = cq.Q
    out = []
    for y, xs in states.items():
        for x in xs:
            out.append(Q.eidx(y, x))
    return sorted(out)


def compatible_states(cq, y, include_pendant=False):
    """T-compatible neighbourhoods N_H(y): subsets of a triangle of T inside f_y (size >= 2), or the
    full star (|f_y| = 4 only; larger faces: full star allowed too).  Plus the empty set."""
    c = cq.corners[y]
    S = {()}
    for t in cq.tri[y]:
        for r in (2, 3):
            for sub in itertools.combinations(t, r):
                S.add(tuple(sorted(sub)))
    if include_pendant:
        for x in c:
            S.add((x,))
    S.add(tuple(sorted(c)))
    return sorted(S, key=lambda s: (len(s), s))


def all_states(cq, y):
    c = cq.corners[y]
    S = []
    for r in (0, 2, 3, 4, 5, 6, 7, 8):
        if r > len(c): break
        if r == 1: continue
        for sub in itertools.combinations(sorted(c), r):
            S.append(tuple(sub))
    return S


def max_min_diagonal(cq, w):
    """M + greedy_w on an irreducible core: in each degree-4 face choose the opposite pair with the
    larger min-weight (= Neon greedy score, since opposite corners share only y).  Ties -> k=0."""
    Q = cq.Q
    ch = {}
    for y, c in cq.corners.items():
        if len(c) != 4: continue
        a = min(w[Q.eidx(y, c[0])], w[Q.eidx(y, c[2])])
        b = min(w[Q.eidx(y, c[1])], w[Q.eidx(y, c[3])])
        ch[y] = 0 if a >= b else 1
    return ch


# ------------------------------------------------------------------ builders

def radial_quad(nX, faces, name="radial"):
    """Radial (vertex-face) quadrangulation of a plane graph given by its vertex count and its faces
    (cyclic vertex lists, consistently oriented).  X = 0..nX-1 (original vertices), Y = nX.. (faces).
    Rotation at x is built from the corner order; returns L.Quad."""
    # half-edge successor: in face f, corner x has prev/next vertices.
    nF = len(faces)
    n = nX + nF
    rot = [[] for _ in range(n)]
    for fi, f in enumerate(faces):
        rot[nX + fi] = list(f)
    # rotation at x: faces around x in cyclic order. face f contains directed edge (a->b); around x,
    # the face containing (p->x) is followed by the face containing (x->q) with same neighbour.
    out_face = {}   # (x, nxt) -> face index containing directed edge x->nxt
    in_face = {}    # (prv, x) -> face
    for fi, f in enumerate(faces):
        k = len(f)
        for i in range(k):
            out_face[(f[i], f[(i + 1) % k])] = fi
    nbrs = {}
    for (a, b) in out_face:
        nbrs.setdefault(a, []).append(b)
    for x in range(nX):
        # start at some outgoing edge x->b in face f; next face around x: face containing b'->x... walk:
        start = nbrs[x][0]; b = start; seq = []
        while True:
            fi = out_face[(x, b)]
            seq.append(nX + fi)
            f = faces[fi]; k = len(f); i = f.index(x)
            p = f[(i - 1) % k]          # face f contains p->x->b ; the next face around x contains x->p
            b = p
            if b == start:
                break
        rot[x] = seq
    # make orientation consistent with L.Quad expectations (any consistent rotation system works)
    return L.Quad(rot, name)


def tri_faces_from_rot(rot):
    return [f for f in L.faces_of(rot)]
