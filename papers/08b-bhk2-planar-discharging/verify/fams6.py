"""Complete list of all 149 reducible configurations needed for planar graphs of girth >= 6."""
import networkx as nx


def famA(k):
    return [2] + [3] * k + [2], [(i, i + 1) for i in range(k + 1)]


def cyc(n, two):
    return [2 if two and i == 0 else 3 for i in range(n)], [(i, (i + 1) % n) for i in range(n)]


def structD():
    """a=0 (deg 4), v0=1; three branches of 3-vertices, each reaching a 2-vertex after d<=4 3-vertices;
    branches may merge or share endpoints while preserving girth >= 6.
    """
    out = {}

    def free(deg, E, v):
        return deg[v] - sum(v in e for e in E)

    def rec(j, deg, E, dist):
        if j == 3:
            G = nx.Graph(E)
            if nx.girth(G) < 6:
                return
            key = nx.weisfeiler_lehman_graph_hash(nx.Graph(E))
            nx.set_node_attributes(G, {v: deg[v] for v in G}, "d")
            for K in out.setdefault((key, tuple(sorted(deg))), []):
                if nx.is_isomorphic(G, K, node_match=lambda a, b: a["d"] == b["d"]):
                    return
            out[(key, tuple(sorted(deg)))].append(G)
            res.append((deg, E))
            return
        for new in range(1, 5):
            d = list(deg)
            Ex = list(E)
            p = 0
            ids = []
            for _ in range(new):
                d.append(3)
                Ex.append((p, len(d) - 1))
                p = len(d) - 1
                ids.append(p)
            d1 = d + [2]
            E1 = Ex + [(p, len(d1) - 1)]
            di = dict(dist)
            di[len(d1) - 1] = 0
            for t, i in enumerate(ids):
                di[i] = new - t
            rec(j + 1, d1, E1, di)
            for w in range(1, len(deg)):
                if free(d, Ex, w) >= 1 and w in dist and new + dist[w] <= 4:
                    di = dict(dist)
                    for t, i in enumerate(ids):
                        di[i] = new - t + dist[w]
                    rec(j + 1, d, Ex + [(p, w)], di)

    res = []
    rec(0, [4, 2], [(0, 1)], {1: 0})
    return res
