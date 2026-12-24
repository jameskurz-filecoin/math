#!/usr/bin/env python3
"""Wave 14D (Opus): gem-surface toolkit for the subset Tait inequality B2(H) <= 1/12.

Imports the Wave 10A library read-only (triangulations, colourings, b2_excess).
G = T* (vertices = triangles, edge colour = pairing P of the dual T-edge).
P-face = component of G - M_P (a P'P''-bicoloured cycle).  Gem surface Sigma = G + all P-faces.
All arithmetic is exact integer.
"""
import os, sys, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")
sys.dont_write_bytecode = True
import gp43_w10_opus_planar43_lib as W

DSU = W.DSU


class Gem:
    def __init__(self, T, col):
        self.T = T; self.col = col
        self.ep = T.edge_pairing(col)
        v = self.v = T.f
        # G edges = T edges (index e), endpoints = the two triangles
        self.gE = [tuple(T.ef[e]) for e in range(T.m)]
        self.face_of = [[None] * v for _ in range(3)]   # face_of[P][y] = id of P-face containing y
        self.k = [0, 0, 0]
        for P in range(3):
            d = DSU(v)
            for e in range(T.m):
                if self.ep[e] != P:
                    d.union(*self.gE[e])
            ids = {}
            for y in range(v):
                self.face_of[P][y] = ids.setdefault(d.find(y), len(ids))
            self.k[P] = len(ids)
        self.chi = v - 3 * v // 2 + sum(self.k)
        self.eg = 2 - self.chi
        # bridges of T_P  <=>  both triangles of e on the same P-face
        self.bridge = [self.face_of[self.ep[e]][self.gE[e][0]] == self.face_of[self.ep[e]][self.gE[e][1]]
                       for e in range(T.m)]

    def excess(self, R, Y2=None):
        Y2 = Y2 or {}
        return W.b2_excess(self.T, self.ep, set(R), dict(Y2))[0]

    def decomposition(self, R):
        """Y2-free support R (set of triangles), O = complement nonempty, R nonempty.
        Returns dict with Psi, boundary, beta0K, chiK, rhoK, kPiall and the predicted excess."""
        T = self.T; v = self.v
        R = set(R); O = [y for y in range(v) if y not in R]
        inR = [y in R for y in range(v)]
        D = [e for e in range(T.m) if inR[self.gE[e][0]] and inR[self.gE[e][1]]]
        bd = [e for e in range(T.m) if inR[self.gE[e][0]] != inR[self.gE[e][1]]]
        # holes
        dO = DSU(v)
        for e in range(T.m):
            a, b = self.gE[e]
            if not inR[a] and not inR[b]:
                dO.union(a, b)
        holes = {}
        hole_of = {}
        for y in O:
            hole_of[y] = holes.setdefault(dO.find(y), len(holes))
        h = len(holes)
        # faces inside R per P
        inside = [[True] * self.k[P] for P in range(3)]
        for P in range(3):
            for y in O:
                inside[P][self.face_of[P][y]] = False
        Z = sum(sum(x) for x in inside)
        # K = R vertices, D edges, Z faces
        dK = DSU(v)
        for e in D:
            dK.union(*self.gE[e])
        beta0K = len({dK.find(y) for y in R})
        chiK = len(R) - len(D) + Z
        # Pi_all: holes + all faces meeting O (node ids: holes 0..h-1, faces (P,id))
        def comps(nodes_edges):
            nodes, edges = nodes_edges
            idx = {x: i for i, x in enumerate(nodes)}
            d = DSU(len(nodes))
            for a, b in edges:
                d.union(idx[a], idx[b])
            return len({d.find(i) for i in range(len(nodes))})
        all_nodes = [("h", j) for j in range(h)]
        all_edges = []
        meet = [set() for _ in range(3)]
        for y in O:
            for P in range(3):
                f = self.face_of[P][y]
                meet[P].add(f)
                all_edges.append((("h", hole_of[y]), ("f", P, f)))
        for P in range(3):
            all_nodes += [("f", P, f) for f in meet[P]]
        kPiall = comps((all_nodes, all_edges))
        Psi = -2 * kPiall
        A = 0
        for P in range(3):
            nodes = [("h", j) for j in range(h)] + [("f", P, f) for f in meet[P]]
            edges = [(("h", hole_of[y]), ("f", P, self.face_of[P][y])) for y in O]
            kP = comps((nodes, edges))
            # Pi^D_P: add far-end faces of boundary P-edges
            extra = set()
            edgesD = list(edges)
            for e in bd:
                if self.ep[e] != P:
                    continue
                a, b = self.gE[e]
                o, r = (a, b) if not inR[a] else (b, a)
                f = self.face_of[P][r]
                if f not in meet[P]:
                    extra.add(f)
                edgesD.append((("h", hole_of[o]), ("f", P, f)))
            nodesD = nodes + [("f", P, f) for f in extra]
            kPD = comps((nodesD, edgesD))
            Psi += kP + kPD - len(extra)
        betaK1 = beta0K - chiK
        rhoK = betaK1 - (kPiall - 1)
        pred = 6 * Psi - 7 * len(bd) - 12 * rhoK - 24 + 12 * beta0K
        return dict(h=h, bd=len(bd), Z=Z, beta0K=beta0K, chiK=chiK, rhoK=rhoK, kPiall=kPiall,
                    Psi=Psi, pred=pred)


def all_tri(n):
    return [W.Tri(r) for r in W.plantri([], n)]


# ---------------------------------------------------------------- auxiliary cubic graph G* (D-part)

def tait_counts(nv, edges):
    """edges: list of (a, b, colour).  Returns (k_0, k_1, k_2, components) for the multigraph."""
    ks = []
    for P in range(3):
        d = DSU(nv)
        for a, b, col in edges:
            if col != P:
                d.union(a, b)
        ks.append(len({d.find(x) for x in range(nv)}))
    d = DSU(nv)
    for a, b, _ in edges:
        d.union(a, b)
    return ks, len({d.find(x) for x in range(nv)})


def build_Gstar(g, R, rng=None, tries=30):
    """Replace every region S = union of closed stars of holes (O plus neighbours, merged when they
    share a neighbour) by a minimal cubic gadget: q = max_P b_P vertices, one outer end of each colour
    per vertex where available, internal perfect matchings on the rest.  Tries random end assignments
    and keeps the one with fewest components.  Returns (nv, edges, info)."""
    rng = rng or random.Random(0)
    T = g.T; v = g.v
    inR = [y in R for y in range(v)]
    O = [y for y in range(v) if not inR[y]]
    adj = [[] for _ in range(v)]
    for e in range(T.m):
        a, b = g.gE[e]; adj[a].append((b, e)); adj[b].append((a, e))
    N = {r for o in O for (r, _) in adj[o] if inR[r]}
    # regions: components of the graph on O u N with edges touching O
    d = DSU(v)
    for e in range(T.m):
        a, b = g.gE[e]
        if not inR[a] or not inR[b]:
            d.union(a, b)
    regs = {}
    for y in O + sorted(N):
        regs.setdefault(d.find(y), []).append(y)
    inS = {}
    for rid, (root, ys) in enumerate(regs.items()):
        for y in ys:
            inS[y] = rid
    plain = [y for y in range(v) if inR[y] and y not in N]
    pid = {y: i for i, y in enumerate(plain)}
    best = None
    for t in range(tries):
        nv = len(plain); edges = []; info = []
        rid_ends = {}
        # outer ends: edges from region vertex to plain vertex, or to a vertex of another region
        for e in range(T.m):
            a, b = g.gE[e]; col = g.ep[e]
            sa, sb = inS.get(a), inS.get(b)
            if sa is None and sb is None:
                edges.append((pid[a], pid[b], col))
            elif sa is not None and sb is not None and sa == sb:
                continue                      # internal to region: contracted / dropped
            else:
                # end(s) at region(s)
                for (x, sx, other) in ((a, sa, b), (b, sb, a)):
                    if sx is not None:
                        rid_ends.setdefault(sx, [[], [], []])[col].append(e)
        # build gadgets; region-region edges need both endpoints assigned: map edge -> gadget vertex per side
        end_vertex = {}
        for rid, ends in rid_ends.items():
            q = max(len(x) for x in ends)
            base = nv; nv += q
            info.append((rid, [len(x) for x in ends], q))
            for col in range(3):
                lst = list(ends[col]); rng.shuffle(lst) if t else None
                slots = list(range(q)); rng.shuffle(slots) if t else None
                for i, e in enumerate(lst):
                    end_vertex[(e, rid)] = base + slots[i]
                rest = [base + s for s in slots[len(lst):]]
                assert len(rest) % 2 == 0
                for i in range(0, len(rest), 2):
                    edges.append((rest[i], rest[i + 1], col))
        for rid in range(len(regs)):
            if rid not in rid_ends:
                info.append((rid, [0, 0, 0], 0))
                nv += 1                        # closed region = whole component: one isolated point
        for e in range(T.m):
            a, b = g.gE[e]; col = g.ep[e]
            sa, sb = inS.get(a), inS.get(b)
            if (sa is None) == (sb is None) and not (sa is not None and sa != sb):
                continue
            if sa is not None and sb is not None and sa == sb:
                continue
            xa = end_vertex[(e, sa)] if sa is not None else pid[a]
            xb = end_vertex[(e, sb)] if sb is not None else pid[b]
            edges.append((xa, xb, col))
        ks, comp = tait_counts(nv, edges)
        val = sum(ks)
        if best is None or (comp, val) < (best[3], best[4]):
            best = (nv, edges, info, comp, val, ks)
    return best
