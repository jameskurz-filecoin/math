#!/usr/bin/env python3
"""Wave 14D (Opus): step-by-step machine check of the GADGET-TAIT proof of B2(H) <= 1/12.

For a support (R = Y3, W = Y2 with chosen G-edge eps[w], O = rest) on G = T* we build
  G^ : R  + one gadget per U-hole   (q = 1 if |hole| odd, 2 if even)
  G* : R\\N + one gadget per D-region (q = 1 if |S| odd,  2 if even)
with chains (G-edges glued through per-(hole,colour) perfect matchings mu), make each connected by
2-switches on mu, and verify EVERY step of the proof exactly:
  (1) G^, G* are loopless cubic with a proper 3-edge-colouring, connected;
  (2) k(G - U_P) <= k(G^ - M_P)  and  k(G - D_P) <= k(G* - M_P)   for each P   (phi-lemma);
  (3) sum_P k(G^ - M_P) <= v^/2 + 2 and same for G*                            (Theorem G);
  (4) excess <= 2|D| - 3|R| - 3|N| - 6|W| + 3 sum q^U + 3 sum q^D - 12              (assembly);
  (5) that RHS <= sum_S [3 q^D_S - b_S + sum_{j in S}(3 q^U_j - 2 s_j)] - 12 <= -8      (charging).
All integer arithmetic.
"""
import os, sys, random, itertools, collections
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w14_opus_b2_lib as B
W10 = B.W
DSU = B.DSU


def comps(nv, pairs):
    d = DSU(nv)
    for a, b in pairs:
        d.union(a, b)
    return d


class Aux:
    """Generic gadget construction.  blocks: list of vertex sets (holes or regions) of G;
    'kept': G-vertices kept as themselves; ignore(e): True for G-edges internal to a block that are
    not represented.  Every other G-edge is either kept-kept (direct edge) or has >= 1 end in a block
    (that end is a PORT of the block)."""

    def __init__(self, g, blocks, kept, ignore, rng):
        self.g = g; self.rng = rng
        v = g.v
        self.blk = {}
        for i, S in enumerate(blocks):
            for x in S:
                self.blk[x] = i
        self.blocks = blocks
        self.kept = sorted(kept)
        self.kid = {x: i for i, x in enumerate(self.kept)}
        self.q = [1 if len(S) % 2 else 2 for S in blocks]
        self.goff = []
        nv = len(self.kept)
        for qq in self.q:
            self.goff.append(nv); nv += qq
        self.nv = nv
        # ports per (block, colour): list of tokens ('p', e, end) ; gadget slots ('s', gv)
        self.direct = []        # (a, b, col) kept-kept edges
        self.ports = collections.defaultdict(list)
        self.portblocks = collections.defaultdict(list)
        for e in range(g.T.m):
            if ignore(e):
                continue
            a, b = g.gE[e]; col = g.ep[e]
            ba, bb = self.blk.get(a), self.blk.get(b)
            if ba is None and bb is None:
                assert a in self.kid and b in self.kid
                self.direct.append((self.kid[a], self.kid[b], col))
                continue
            for end, (x, bx) in enumerate(((a, ba), (b, bb))):
                if bx is not None:
                    self.ports[(bx, col)].append(("p", e, end))
        self.s_count = [0] * len(blocks)
        for (bi, col), lst in self.ports.items():
            self.s_count[bi] += len(lst)
        # initial random perfect matchings mu[(block, col)]
        self.mu = {}
        for bi in range(len(blocks)):
            for col in range(3):
                toks = list(self.ports.get((bi, col), [])) + [("s", self.goff[bi] + t, col) for t in range(self.q[bi])]
                assert len(toks) % 2 == 0, ("parity", bi, col, len(toks))
                rng.shuffle(toks)
                self.mu[(bi, col)] = [(toks[i], toks[i + 1]) for i in range(0, len(toks), 2)]

    # -- trace chains -> edge list of the auxiliary cubic multigraph
    def build(self):
        g = self.g
        # token graph: node ids for tokens
        tid = {}
        def T(tok):
            if tok not in tid:
                tid[tok] = len(tid)
            return tid[tok]
        adj = collections.defaultdict(list)
        def link(a, b, lab):
            adj[a].append((b, lab)); adj[b].append((a, lab))
        endpoint = {}      # token id -> (aux vertex, colour)
        for (bi, col), prs in self.mu.items():
            for k, (t1, t2) in enumerate(prs):
                link(T(t1), T(t2), ("mu", bi, col, k))
                for t in (t1, t2):
                    if t[0] == "s":
                        endpoint[T(t)] = (t[1], col)
        for (bi, col), lst in self.ports.items():
            for (_, e, end) in lst:
                a, b = g.gE[e]
                other = (b, a)[end]
                tok_here = T(("p", e, end))
                # the other side of edge e
                if other in self.blk:
                    tok_other = T(("p", e, 1 - end))
                    if end == 0:
                        link(tok_here, tok_other, ("g", e))
                else:
                    tok_other = T(("k", other, col))
                    endpoint[tok_other] = (self.kid[other], col)
                    link(tok_here, tok_other, ("g", e))
        # trace paths between endpoints
        edges = []; chain_of = {}
        seen = set()
        for st in list(endpoint):
            if st in seen:
                continue
            path_labels = []; prev = None; cur = st; seen.add(cur)
            while True:
                nxt = [(y, lab) for (y, lab) in adj[cur] if (y, lab) != prev]
                if cur != st and cur in endpoint:
                    break
                if not nxt:
                    raise RuntimeError("dangling token")
                y, lab = nxt[0]
                prev = (cur, lab)
                path_labels.append(lab)
                cur = y; seen.add(cur)
            va, ca = endpoint[st]; vb, cb = endpoint[cur]
            assert ca == cb
            assert va != vb, "loop in auxiliary graph"
            eid = len(edges)
            edges.append((va, vb, ca))
            for lab in path_labels:
                if lab[0] == "mu":
                    chain_of[lab] = eid
        # closed chains: mu labels not on any real chain
        for (bi, col), prs in self.mu.items():
            for k in range(len(prs)):
                chain_of.setdefault(("mu", bi, col, k), None)
        edges += self.direct
        return edges, chain_of

    def make_connected(self, max_rounds=10000):
        for _ in range(max_rounds):
            edges, chain_of = self.build()
            d = comps(self.nv, [(a, b) for a, b, _ in edges])
            ncomp = len({d.find(x) for x in range(self.nv)})
            changed = False
            for (bi, col), prs in self.mu.items():
                lab = lambda k: ("mu", bi, col, k)
                real = [k for k in range(len(prs)) if chain_of[lab(k)] is not None]
                closed = [k for k in range(len(prs)) if chain_of[lab(k)] is None]
                if closed and real:          # absorb a closed chain
                    k1, k2 = closed[0], real[0]
                    (a1, b1), (a2, b2) = prs[k1], prs[k2]
                    prs[k1], prs[k2] = (a1, a2), (b1, b2)
                    changed = True; break
                compk = {}
                for k in real:
                    va = edges[chain_of[lab(k)]][0]
                    compk.setdefault(d.find(va), k)
                if len(compk) >= 2:         # 2-switch merges two components
                    k1, k2 = list(compk.values())[:2]
                    (a1, b1), (a2, b2) = prs[k1], prs[k2]
                    prs[k1], prs[k2] = (a1, a2), (b1, b2)
                    changed = True; break
            if not changed:
                return edges, ncomp
        raise RuntimeError("no convergence")


def tait(nv, edges):
    ks, comp = B.tait_counts(nv, edges)
    return ks, comp


def check(g, R, Wd, rng, verbose=False):
    """R: set of Y3 vertices; Wd: dict w -> chosen G-edge id (incident to w).  Returns dict."""
    T = g.T; v = g.v
    R = set(R)
    Wset = set(Wd)
    OW = [x for x in range(v) if x not in R]
    inR = [x in R for x in range(v)]
    eps = {}
    for w, e in Wd.items():
        assert w in g.gE[e]; eps[e] = eps.get(e, 0) + 1
    # supports in G-edge terms
    sup = [0] * T.m
    for e in range(T.m):
        a, b = g.gE[e]
        sup[e] = int(inR[a]) + int(inR[b]) + eps.get(e, 0)
    exact = W10.b2_excess(T, g.ep, set(R), {w: e for w, e in Wd.items()})[0]
    # direct component counts in G
    kU = []; kD = []
    for P in range(3):
        U = [e for e in range(T.m) if g.ep[e] == P and sup[e] >= 1]
        Dd = [e for e in range(T.m) if g.ep[e] == P and sup[e] >= 2]
        for lst, out in ((U, kU), (Dd, kD)):
            s = set(lst)
            d = comps(v, [g.gE[e] for e in range(T.m) if e not in s])
            out.append(len({d.find(x) for x in range(v)}))
    nD = sum(1 for e in range(T.m) if sup[e] >= 2)
    assert exact == 2 * nD + 6 * (sum(kU) + sum(kD) - 6) - 9 * len(R) - 6 * len(Wd)
    res = dict(exact=exact)
    if not R or not OW:
        return res
    # ---------------- U side: U-holes
    def u_ignore(e):
        a, b = g.gE[e]
        return (not inR[a]) and (not inR[b]) and e not in eps
    d = comps(v, [g.gE[e] for e in range(T.m) if u_ignore(e)])
    hol = collections.defaultdict(set)
    for x in OW:
        hol[d.find(x)].add(x)
    holes = list(hol.values())
    AU = Aux(g, holes, R, u_ignore, rng)
    eU, cU = AU.make_connected()
    # ---------------- D side: Xi-regions
    def in_xi(e):
        a, b = g.gE[e]
        if inR[a] and inR[b]:
            return False
        if e in eps:
            if eps[e] == 2:
                return False                   # doubled pair
            # eps edge into R ?
            if inR[a] or inR[b]:
                return False
        return True
    dx = comps(v, [g.gE[e] for e in range(T.m) if in_xi(e)])
    reg = collections.defaultdict(set)
    for x in OW:
        reg[dx.find(x)].add(x)
    rootset = set(reg)
    for x in range(v):
        if inR[x] and dx.find(x) in rootset:
            reg[dx.find(x)].add(x)
    regions = list(reg.values())
    Nset = {x for S in regions for x in S if inR[x]}
    blk = {x: i for i, S in enumerate(regions) for x in S}
    def d_ignore(e):
        a, b = g.gE[e]
        return a in blk and b in blk and blk[a] == blk[b]
    AD = Aux(g, regions, R - Nset, d_ignore, rng)
    eD, cD = AD.make_connected()
    # ---------------- checks
    for name, A, E, c in (("U", AU, eU, cU), ("D", AD, eD, cD)):
        deg = collections.Counter()
        for a, b, col in E:
            assert a != b, name + " loop"
            deg[(a, col)] += 1; deg[(b, col)] += 1
        assert all(deg[(x, col)] == 1 for x in range(A.nv) for col in range(3)), name + " not proper cubic"
        assert c == 1, name + " disconnected"
    kU2, _ = tait(AU.nv, eU); kD2, _ = tait(AD.nv, eD)
    for P in range(3):
        assert kU[P] <= kU2[P], ("phiU", P, kU, kU2)
        assert kD[P] <= kD2[P], ("phiD", P, kD, kD2)
    assert 2 * sum(kU2) <= AU.nv + 4 and 2 * sum(kD2) <= AD.nv + 4, "Theorem G"
    qU = sum(AU.q); qD = sum(AD.q)
    rhs4 = 2 * nD - 3 * len(R) - 3 * len(Nset) - 6 * len(Wd) + 3 * qU + 3 * qD - 12
    assert exact <= rhs4, (exact, rhs4)
    # charging bound
    hole_region = {}
    for j, Hh in enumerate(holes):
        x = next(iter(Hh)); hole_region[j] = blk[x]
    rhs5 = -12
    for i, S in enumerate(regions):
        bS = sum(1 for e in range(T.m) if (g.gE[e][0] in S) != (g.gE[e][1] in S))
        val = 3 * AD.q[i] - bS
        for j, Hh in enumerate(holes):
            if hole_region[j] == i:
                val += 3 * AU.q[j] - 2 * AU.s_count[j]
        rhs5 += val
    assert rhs4 <= rhs5 <= -8, (rhs4, rhs5)
    res.update(rhs4=rhs4, rhs5=rhs5, holes=len(holes), regions=len(regions))
    return res


def random_support(g, rng, p3, p2):
    R = set(); Wd = {}
    T = g.T
    for y in range(g.v):
        r = rng.random()
        if r < p3:
            R.add(y)
        elif r < p3 + p2:
            Wd[y] = rng.choice(T.fe[y])
    return R, Wd


if __name__ == "__main__":
    import time
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    ntrials = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    sizes = [int(x) for x in sys.argv[3].split(",")] if len(sys.argv) > 3 else [6, 8, 10, 14, 20, 30, 50]
    rng = random.Random(seed)
    stat = collections.Counter(); worst = -10 ** 9; t0 = time.time()
    for trial in range(ntrials):
        n = rng.choice(sizes)
        T = W10.Tri(W10.random_triangulation(n, rng))
        c = W10.random_colouring(T, rng)
        if rng.random() < 0.5:
            c = W10.kempe_shake(T, c, rng, rng.randrange(1, 60))
        g = B.Gem(T, c)
        p3 = rng.choice([0.05, 0.3, 0.6, 0.85, 0.95, 0.99]); p2 = rng.choice([0.0, 0.05, 0.2, 0.5]) * (1 - p3)
        R, Wd = random_support(g, rng, p3, p2)
        r = check(g, R, Wd, rng)
        stat["checked"] += 1
        if "rhs5" in r:
            stat["full"] += 1; worst = max(worst, r["exact"])
    print(f"seed={seed}: {dict(stat)}  max exact excess with Y3,(O u W) nonempty = {worst}  [{time.time()-t0:.0f}s]")
