#!/usr/bin/env python3
"""Wave 20A (Opus), Goal 1: computational audit of the SPQR Bridge Theorem (report section 2).

For random 2-connected plane multigraphs Gamma (3-connected plantri bases + nested series/parallel
substitutions, pure SP graphs, and K4 with every edge doubled) we check, exactly and exhaustively:
  (B1) nontrivial 4-edge cuts of G = M(Gamma)  <->  separating 4-cycles (v, f, w, f') of Q, each a bond;
  (B2) for every side Y:  prime (no 2|2 split, brute force on the closure in G)
                          <=> the 2-terminal piece Gamma_Y is neither series nor parallel (R-rooted)
                          <=> no Q-vertex inside the disk is adjacent to both members of an opposite pair;
  (B3) the contraction process (contract ANY prime side to one edge, repeat) always stops at
       an atom (no nontrivial 4-cut) or a series-parallel Gamma_0, and never at anything else;
       and a prime side exists iff Gamma is neither SP nor free of nontrivial 4-cuts.
"""
import os
import sys
import json
import random
import networkx as nx

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w20_opus_lib as W   # noqa: E402


def is_sp(P):
    """2-connected multigraph is series-parallel iff series/parallel reductions reach a single edge."""
    g = nx.MultiGraph(); g.add_nodes_from(range(P.n)); g.add_edges_from(P.edges)
    changed = True
    while changed:
        changed = False
        h = nx.Graph(g)   # merges parallel edges
        if h.number_of_edges() != g.number_of_edges():
            g = nx.MultiGraph(h); changed = True
        for x in list(g.nodes()):
            if g.degree(x) == 2 and g.number_of_nodes() > 2:
                nb = [y for _, y in g.edges(x)]
                if nb[0] != nb[1]:
                    g.remove_node(x); g.add_edge(nb[0], nb[1]); changed = True; break
    return g.number_of_nodes() == 2


def four_cuts(P):
    """All nontrivial 4-edge cuts of G via separating 4-cycles of Q.  Returns list of
    (v, w, f, f', cut_corner_ids, side_A_edges, side_B_edges)."""
    nG, Ged = P.medial()
    n = P.n
    inc = {}
    for c, (v, f, _, _) in enumerate(P.corners):
        assert (v, f) not in inc, 'Q not simple'
        inc[(v, f)] = c
    facial = set()
    for e, (u, L, v, R) in enumerate(P.efaces):
        facial.add((frozenset((u, v)), frozenset((L - n, R - n))))
    faces_of_v = [set() for _ in range(n)]
    for (v, f) in inc:
        faces_of_v[v].add(f)
    out = []
    for v in range(n):
        for w in range(v + 1, n):
            com = sorted(faces_of_v[v] & faces_of_v[w])
            for i in range(len(com)):
                for j in range(i + 1, len(com)):
                    f, g = com[i], com[j]
                    if (frozenset((v, w)), frozenset((f, g))) in facial:
                        continue
                    cut = [inc[(v, f)], inc[(w, f)], inc[(w, g)], inc[(v, g)]]
                    H = nx.MultiGraph(); H.add_nodes_from(range(nG))
                    H.add_edges_from(ed for k, ed in enumerate(Ged) if k not in cut)
                    comps = list(nx.connected_components(H))
                    assert len(comps) == 2, 'separating 4-cycle dual is not a bond'
                    A, B = sorted(comps, key=min)
                    # every cut edge joins A and B
                    for k in cut:
                        a, b = Ged[k]
                        assert (a in A) != (b in A)
                    if len(A) >= 2 and len(B) >= 2:
                        out.append((v, w, f, g, cut, frozenset(A), frozenset(B)))
    return out


def prime_G(P, side, cut):
    """Brute force 2|2 split on the closure of side (vertices = Gamma-edges)."""
    nG, Ged = P.medial()
    Y = sorted(side); idx = {x: i for i, x in enumerate(Y)}
    internal = [(idx[a], idx[b]) for k, (a, b) in enumerate(Ged) if a in side and b in side]
    pc = [0] * len(Y)
    for k in cut:
        a, b = Ged[k]
        pc[idx[a] if a in side else idx[b]] += 1
    m = len(Y)
    for mask in range(1, (1 << m) - 1):
        if sum(pc[i] for i in range(m) if (mask >> i) & 1) != 2:
            continue
        inner = sum(1 for a, b in internal if ((mask >> a) & 1) != ((mask >> b) & 1))
        if inner == 2:
            return False
    return True


def piece_type(P, side, v, w):
    E1 = [P.edges[e] for e in side]
    g = nx.MultiGraph(); g.add_edges_from(E1)
    # series: a cut vertex z (not v, w) separating v from w
    for z in list(g.nodes()):
        if z in (v, w):
            continue
        h = g.copy(); h.remove_node(z)
        if not nx.has_path(h, v, w):
            return 'S'
    # parallel: >= 2 bridges of {v, w} inside the piece
    uf = {}

    def find(a):
        while uf.setdefault(a, a) != a:
            a = uf[a]
        return a
    for i, (a, b) in enumerate(E1):
        for x in (a, b):
            if x not in (v, w):
                ra, rb = find(('e', i)), find(('x', x))
                uf[ra] = rb
    roots = {find(('e', i)) for i in range(len(E1))}
    return 'P' if len(roots) >= 2 else 'R'


def qcriterion_split(P, side, v, w, f, g):
    """True iff some Q-vertex strictly inside the disk is adjacent to both v,w or to both f,g."""
    n = P.n
    inside = set()
    for e in side:
        u_, L, v_, R = P.efaces[e]
        inside |= {u_, L, v_, R}
    inside -= {v, w, n + f, n + g}
    adj = {}
    for (x, F_) in [(c[0], c[1]) for c in P.corners]:
        adj.setdefault(x, set()).add(n + F_); adj.setdefault(n + F_, set()).add(x)
    for z in inside:
        if (v in adj[z] and w in adj[z]) or ((n + f) in adj[z] and (n + g) in adj[z]):
            return True
    return False


def contract(P, side, v, w):
    """Replace the piece (edge set `side`, terminals v, w) by a single edge vw, keeping the embedding."""
    E1 = set(side)
    Vin = set()
    for e in E1:
        Vin |= set(P.edges[e])
    Vint = Vin - {v, w}
    keepV = [x for x in range(P.n) if x not in Vint]
    vi = {x: i for i, x in enumerate(keepV)}
    keepE = [e for e in range(len(P.edges)) if e not in E1]
    ei = {e: i for i, e in enumerate(keepE)}
    ne = len(keepE)
    edges = [(vi[P.edges[e][0]], vi[P.edges[e][1]]) for e in keepE] + [(vi[v], vi[w])]
    rot = []
    NEW = object()
    for x in keepV:
        r = P.rot[x]
        if x in (v, w):
            inb = [((d >> 1) in E1) for d in r]
            k = len(r)
            starts = [i for i in range(k) if inb[i] and not inb[i - 1]]
            assert len(starts) == 1, 'piece darts not contiguous at a terminal'
            s = starts[0]
            rr = r[s:] + r[:s]
            blk = sum(inb)
            assert all(((d >> 1) in E1) for d in rr[:blk]) and not any(((d >> 1) in E1) for d in rr[blk:])
            rr = [NEW] + rr[blk:]
        else:
            rr = list(r)
            assert not any(((d >> 1) in E1) for d in rr)
        out = []
        for d in rr:
            if d is NEW:
                out.append(2 * ne if x == v else 2 * ne + 1)
            else:
                out.append(2 * ei[d >> 1] + (d & 1))
        rot.append(out)
    return W.Plane(len(keepV), edges, rot)


def random_graph(rng):
    kind = rng.random()
    lines = W.plantri_lines('-pa', rng.choice([4, 4, 5, 5, 6]))
    P = W.from_plantri(rng.choice(lines))
    if kind < 0.2:
        # pure SP: start from a triangle C3
        P = W.Plane(3, [(0, 1), (1, 2), (2, 0)], [[0, 5], [2, 1], [4, 3]])
    for _ in range(rng.randint(0, 4)):
        if len(P.edges) >= 14:
            break
        e = rng.randrange(len(P.edges))
        P = W.substitute(P, e, rng.choice('SP'), rng.choice([2, 2, 3]))
    return P


def K4_doubled():
    P = W.K4()
    for e in range(6):
        P = W.substitute(P, e, 'P', 2)
    return P


def audit(P, rng, stats, maxside=16):
    cuts = four_cuts(P)
    for (v, w, f, g, cut, A, B) in cuts:
        for side in (A, B):
            if len(side) > maxside:
                continue
            pg = prime_G(P, side, cut)
            pt = piece_type(P, side, v, w)
            qc = qcriterion_split(P, side, v, w, f, g)
            stats['sides'] += 1
            assert pg == (pt == 'R'), ('B2 mismatch', pg, pt)
            assert pg == (not qc), ('Q-criterion mismatch', pg, qc)
            stats['prime_sides'] += pg
    # B3: contraction process
    Q = P
    steps = 0
    while True:
        cuts = four_cuts(Q)
        primes = [(v, w, side) for (v, w, f, g, cut, A, B) in cuts for side in (A, B)
                  if piece_type(Q, side, v, w) == 'R']
        sp = is_sp(Q)
        if not primes:
            if not cuts:
                stats['end_atom'] += 1
                if len(Q.edges) > 3:
                    assert nx.node_connectivity(nx.Graph(Q.edges)) >= 3 and len(set(map(frozenset, Q.edges))) == len(Q.edges)
            else:
                assert sp, 'process stopped at a non-SP graph with nontrivial 4-cuts'
                stats['end_sp'] += 1
            if sp:
                stats['end_is_sp'] += 1
            break
        assert not sp, 'SP graph with a prime side'
        assert cuts, 'prime side without a cut'
        v, w, side = rng.choice(primes)
        Q = contract(Q, side, v, w)
        steps += 1
    stats['contractions'] += steps


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    rng = random.Random(20)
    stats = dict(graphs=0, sides=0, prime_sides=0, end_atom=0, end_sp=0, end_is_sp=0, contractions=0)
    special = K4_doubled()
    cuts = four_cuts(special)
    ex = []
    for (v, w, f, g, cut, A, B) in cuts:
        for side in (A, B):
            ex.append(dict(terminals=[v, w], size=len(side), type=piece_type(special, side, v, w),
                           prime_G=prime_G(special, side, cut) if len(side) <= 16 else None))
    audit(special, rng, stats); stats['graphs'] += 1
    for _ in range(N):
        P = random_graph(rng)
        audit(P, rng, stats)
        stats['graphs'] += 1
    # exhaustive: every 2-connected simple plane graph (plantri -pc2) with 4..7 vertices,
    # plus random multigraph decorations of each, plus a random sample at 8 vertices
    for n in (4, 5, 6, 7):
        for line in W.plantri_lines('-pc2a', n):
            P = W.from_plantri(line)
            audit(P, rng, stats); stats['graphs'] += 1; stats['pc2_exhaustive'] = stats.get('pc2_exhaustive', 0) + 1
            Pd = P
            for _ in range(rng.randint(1, 2)):
                Pd = W.substitute(Pd, rng.randrange(len(Pd.edges)), rng.choice('SP'), 2)
            if len(Pd.edges) <= 16:
                audit(Pd, rng, stats); stats['graphs'] += 1
    lines8 = W.plantri_lines('-pc2a', 8)
    for line in rng.sample(lines8, min(300, len(lines8))):
        P = W.from_plantri(line)
        audit(P, rng, stats); stats['graphs'] += 1; stats['pc2_n8_sample'] = stats.get('pc2_n8_sample', 0) + 1
    print(json.dumps(stats))
    print('K4 with all edges doubled: sides (size, type, prime_G):',
          sorted({(d['size'], d['type'], d['prime_G']) for d in ex}))
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'notes', 'grand_prize_43',
                       'wave20_opus_spqr_audit.json')
    with open(out, 'w') as fh:
        json.dump(dict(stats=stats, K4_doubled_sides=ex), fh, indent=1)


if __name__ == '__main__':
    main()
