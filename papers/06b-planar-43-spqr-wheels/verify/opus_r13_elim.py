"""Round 13 (Opus): mixed live-elimination test (Lemma E).

Lemma E. Let G be a graph and sigma = (w_1..w_N) an ordering of V(G).
Let core_i be the 2-core of G[w_i..w_N] and, for w_i in core_i,
L(w_i) = N(w_i) & core_i.  Let H be the union of the cliques on
{w_i} | L(w_i).  Every proper colouring of H is a Theorem-A colouring of G
(each two colour classes induce a forest, monochromatic G-edges allowed).
Proof: the first vertex of a bichromatic cycle C in sigma lies in the
2-core at its time and its two C-neighbours lie in L, so C sees 3 colours.

If moreover |L(w_i)| <= 3 always and H is planar, the Four Colour Theorem
gives Theorem A.  Face-Order (Round 10) is the special case
sigma = faces first.

This script searches for sigma with |L| <= 3 and H planar (randomised
greedy with restarts plus bounded DFS), reads plantri ASCII on stdin
(or '# n m u v ...' lines) and reports coverage.  Optional argv[1] =
'faces' restricts eliminations to one bipartition side, trying both sides
(Face-Order baseline: for a radial graph either side is a legitimate primal).
Note: with one side only, the live-degree rule is exactly Face-Order's
'shares at most 3 vertices with later faces', since the other side is
never eliminated and so never needs fill.
"""
import sys
import random
import networkx as nx


def read(line):
    line = line.strip()
    if not line:
        return None
    if line.startswith('#'):
        a = list(map(int, line[1:].split()))
        n, m = a[0], a[1]
        g = nx.Graph()
        g.add_nodes_from(range(n))
        for i in range(m):
            g.add_edge(a[2 + 2 * i], a[3 + 2 * i])
        return g
    n, s = line.split()
    g = nx.Graph()
    for v, row in enumerate(s.split(',')):
        for c in row:
            g.add_edge(v, ord(c) - 97)
    return g


def core_of(g, alive):
    deg = {v: sum(1 for u in g[v] if u in alive) for v in alive}
    alive = set(alive)
    stack = [v for v in alive if deg[v] <= 1]
    while stack:
        v = stack.pop()
        if v not in alive:
            continue
        alive.discard(v)
        for u in g[v]:
            if u in alive:
                deg[u] -= 1
                if deg[u] == 1:
                    stack.append(u)
    return alive


def attempt(g, rng, allowed=None, budget=4000):
    """DFS over eliminations; returns H edge set or None."""
    nodes = [0]

    def rec(alive, H):
        core = core_of(g, alive)
        if not core:
            return H
        nodes[0] += 1
        if nodes[0] > budget:
            return None
        cands = []
        for w in core:
            if allowed is not None and w not in allowed:
                continue
            L = [u for u in g[w] if u in core]
            if len(L) > 3:
                continue
            new = []
            cl = [w] + L
            for i in range(len(cl)):
                for j in range(i + 1, len(cl)):
                    e = (min(cl[i], cl[j]), max(cl[i], cl[j]))
                    if e not in H:
                        new.append(e)
            cands.append((len(new), rng.random(), w, new))
        cands.sort()
        for _, _, w, new in cands[:3]:
            H2 = H | set(new)
            if new:
                h = nx.Graph(list(H2))
                if not nx.check_planarity(h)[0]:
                    continue
            r = rec(core - {w}, H2)
            if r is not None:
                return r
        return None

    return rec(set(g), frozenset())


def check_theorem_a(g, H):
    """Colour H greedily-exactly (small) and verify Theorem A on g."""
    h = nx.Graph(list(H))
    h.add_nodes_from(g)
    col = {}
    order = sorted(h, key=lambda v: -h.degree(v))

    def bt(i):
        if i == len(order):
            return True
        v = order[i]
        used = {col[u] for u in h[v] if u in col}
        for c in range(4):
            if c not in used:
                col[v] = c
                if bt(i + 1):
                    return True
                del col[v]
        return False

    assert bt(0), "H not 4-colourable?!"
    for a in range(4):
        for b in range(a + 1, 4):
            sub = g.subgraph([v for v in g if col[v] in (a, b)])
            assert nx.is_forest(sub) or sub.number_of_nodes() == 0
    return True


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'mixed'
    tries = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    rng = random.Random(1)
    tot = ok = 0
    fails = []
    for line in sys.stdin:
        g = read(line)
        if g is None:
            continue
        tot += 1
        allowed = None
        found = None
        if mode == 'faces':
            # Face-Order baseline: eliminate only one bipartition side, either side
            side = nx.bipartite.color(g)
            for s in (0, 1):
                allowed = {v for v in g if side[v] == s}
                for t in range(tries):
                    found = attempt(g, rng, allowed)
                    if found is not None:
                        break
                if found is not None:
                    break
        else:
            for t in range(tries):
                found = attempt(g, rng, allowed)
                if found is not None:
                    break
        if found is not None:
            check_theorem_a(g, found)
            ok += 1
        else:
            fails.append(line.strip())
    print(f"mode {mode} total {tot} covered {ok} uncovered {tot - ok}")
    for f in fails[:5]:
        print("UNCOVERED", f)


if __name__ == '__main__':
    main()
