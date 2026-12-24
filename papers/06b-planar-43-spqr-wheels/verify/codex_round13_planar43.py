"""Reproduce Round 13. Python 3.9+, NetworkX, plantri 5.5, Round 12 utilities."""

import os
import random
import subprocess
import sys
from collections import Counter, defaultdict
from itertools import combinations

import codex_round12_radial as old
import networkx as nx

PLANTRI = os.getenv("PLANTRI", "/tmp/plantri_dl/plantri55/plantri")
COL = set(range(4))


def generate(n, *opts):
    data = subprocess.check_output([PLANTRI, *opts, str(n)], stderr=subprocess.DEVNULL)
    yield from old.read_pc(data)


def coloring(adj, rng, fixed):
    c = [-1] * len(adj)
    for u, x in fixed.items():
        c[u] = x
    tie = [rng.random() for _ in c]

    def go():
        unseen = [i for i, x in enumerate(c) if x == -1]
        if not unseen:
            return True

        def avail(v):
            return COL - {c[w] for w in adj[v]}

        v = min(unseen, key=lambda i: (len(avail(i)), -len(adj[i]), tie[i]))
        opts = sorted(avail(v))
        rng.shuffle(opts)
        for a in opts:
            c[v] = a
            if go():
                return True
        c[v] = -1
        return False

    assert go()
    assert all(c[v] != c[u] for v, row in enumerate(adj) for u in row)
    return c


def peel(fs):
    live = set(range(len(fs)))
    count = Counter(v for f in fs for v in f)
    early = {}
    while True:
        for i in sorted(live):
            shared = [v for v in fs[i] if count[v] > 1]
            if len(shared) <= 3:
                early[i] = shared
                live.remove(i)
                count.subtract(fs[i])
                break
        else:
            return early, sorted(live), count


def verify(n, fs, c, d):
    adj = [[] for _ in range(n)] + fs
    edges = {}
    cols = [defaultdict(list) for _ in range(3)]

    def index(u, v):
        return edges.setdefault(tuple(sorted((u, v))), len(edges))

    for i, f in enumerate(fs):
        for j, v in enumerate(f):
            adj[v].append(n + i)
            a, b = index(f[j - 1], v), index(v, f[(j + 1) % len(f)])
            label = c[v] ^ d[i]
            used = 0
            for k, col in enumerate(cols, 1):
                if label and label != k:
                    col[a].append(b)
                    col[b].append(a)
                    used += 1
            assert used == 2 * bool(label)
    old.verify(adj, c + d, False)
    assert len(edges) == n + len(fs) - 2
    for col in cols:
        assert all(len(col[v]) in (2, 4) for v in range(len(edges)))
        assert old.connected(col)


def orient(ports, mate, groups, c, stats):
    # A port is (face, vertex). The pair mate[p] includes internal face colors.
    owner = {p: u for u in ports for p in ports[u]}
    end = {p: owner.get(mate[p][0]) for p in owner}
    assert all(len(row) >= 3 for row in ports.values())

    def acceptable(cycle):
        colors = set()
        for p in cycle.values():
            q, labels = mate[p]
            if q[0] != cycle[end[p]][0]:
                return True
            colors.update(labels)
            colors.add(c[p[1]])
        return len(colors) >= 3

    take = {}
    while len(take) < len(ports):
        start = next(u for u in ports if u not in take)
        comp = [start]
        seen = {start}
        for u in comp:
            for p in ports[u]:
                v = end[p]
                if v is not None and v not in seen:
                    seen.add(v)
                    comp.append(v)
        loose = next((p for u in comp for p in ports[u] if end[p] is None), None)
        if loose is not None:
            take[owner[loose]] = loose
            stats["sink"] += 1
        else:
            # A maximal path endpoint has all its neighbours on the path.
            path, back = [start], {}
            while True:
                u = path[-1]
                p = next((p for p in ports[u] if end[p] not in path), None)
                if p is None:
                    break
                path.append(end[p])
                back[end[p]] = mate[p][0]
            path.reverse()
            pos = {v: i for i, v in enumerate(path)}

            def candidates(u=u, pos=pos, path=path, back=back):
                for p in ports[u]:
                    if end[p] == u:
                        yield {u: p}
                for p, q in combinations(ports[u], 2):
                    a, b = sorted([p, q], key=lambda z: pos[end[z]])
                    j, k = pos[end[a]], pos[end[b]]
                    if j == 0:
                        continue
                    cyc = {u: b, end[a]: mate[a][0]}
                    for z in range(j + 1, k + 1):
                        cyc[path[z]] = mate[back[path[z - 1]]][0]
                    yield cyc

            # The return to u via the path is also one of the pairs above.
            cyc = next(t for t in candidates() if acceptable(t))
            assert set(cyc) == {end[p] for p in cyc.values()}
            take.update(cyc)
            stats["closed"] += 1
            stats["ring_on_cycle"] += any(len(groups[v]) > 1 for v in cyc)
        todo = [u for u in comp if u in take]
        for u in todo:
            for p in ports[u]:
                v = end[p]
                if v is not None and v not in take:
                    take[v] = mate[p][0]
                    todo.append(v)
        assert all(u in take for u in comp)
    assert all(mate[p][0] not in take.values() for p in take.values())
    return take


def construct(n, fs, rng, stats, fixed=None):
    early, core, count = peel(fs)
    if any(len(fs[i]) != 4 or sum(count[v] > 2 for v in fs[i]) > 1 for i in core):
        return False
    adj = [set() for _ in range(n)]

    def link(u, v):
        adj[u].add(v)
        adj[v].add(u)

    for s in early.values():
        for u, v in combinations(s, 2):
            link(u, v)
    pair = {}
    low = defaultdict(list)
    for i in core:
        f = fs[i]
        for j, v in enumerate(f):
            link(v, f[j - 1])
            if count[v] == 2:
                low[v].append(i)
        j = rng.choice([j for j in range(2) if count[f[j]] == count[f[j + 2]] == 2])
        pair[i] = f[j], f[j + 2]
        link(f[j - 1], f[j + 1])
    c = coloring(adj, rng, fixed or {})
    d = [-1] * len(fs)
    for i, s in early.items():
        d[i] = min(COL - {c[v] for v in s})
    repeat = nx.Graph()
    groups = {}
    for i in core:
        a, b = pair[i]
        if c[a] == c[b]:
            assert not repeat.has_edge(a, b)
            repeat.add_edge(a, b, i=i)
            (d[i],) = COL - {c[v] for v in fs[i]}
        else:
            assert len({c[v] for v in fs[i]}) == 4
            groups[i] = [i]
    # Only rings with a common missing color need repair.
    for vs in nx.connected_components(repeat):
        if all(repeat.degree[v] == 2 for v in vs):
            ids = [x["i"] for _, _, x in repeat.subgraph(vs).edges(data=True)]
            assert len(ids) >= 3
            if len({d[i] for i in ids}) == 1:
                groups[min(ids)] = ids
                stats["rings"] += 1
    ports = {
        u: [
            (i, v)
            for i in ids
            for v in fs[i]
            if count[v] == 2 and (len(ids) == 1 or v not in pair[i])
        ]
        for u, ids in groups.items()
    }
    active = {p for row in ports.values() for p in row}
    mate = {}
    for p in active:
        i, v = p
        labels = []
        while True:
            x, y = low[v]
            assert i in (x, y)
            i = x + y - i
            if (i, v) in active:
                mate[p] = ((i, v), set(labels))
                break
            if v not in pair[i]:
                mate[p] = (None, set(labels))
                break
            labels.append(d[i])
            assert len(labels) <= len(core)
            a, b = pair[i]
            v = a + b - v
            assert c[v] == c[p[1]]
    for p, (q, s) in mate.items():
        if q is not None:
            assert mate[q] == (p, s) and p != q
    chosen = list(orient(ports, mate, groups, c, stats).values())
    for i, v in chosen:
        d[i] = c[v]
    exit_order(fs, c, d, early, core, repeat, chosen)
    verify(n, fs, c, d)
    stats["verified"] += 1
    stats["high"] += any(t > 2 for t in count.values())
    stats["max"] = max(stats["max"], max(count.values()))
    stats["rainbow"] += sum(len(row) == 1 for row in groups.values())
    stats["repeat"] += repeat.size()
    return True


def fan(k, rng, expand):
    g = nx.Graph()
    for j in range(k):
        a, b, h = 2 + j, 2 + k + j, 2 + 2 * k + j
        a1, b1 = 2 + (j + 1) % k, 2 + k + (j + 1) % k
        nx.add_cycle(g, [0, a, h, a1])
        nx.add_cycle(g, [1, b, h, b1])
        g.add_edge(a, b)
    g.add_nodes_from(range(3 * k + 2))
    assert len(g) == 3 * k + 2
    for _ in range(expand):
        f = rng.choice([f for f in old.faces(old.rotation(g)) if len(f) == 3])
        v = len(g)
        g.add_edges_from((v, w) for w in f)
    return g


def stress():
    rng = random.Random(4313)
    for name in ["forced", "free", "band", "tri"]:
        stats = Counter()
        for j in range(400):
            k = 3 + j % 20
            fixed = {}
            if name in ("forced", "free"):
                g = fan(k, rng, rng.randrange(6))
                if name == "forced":
                    fixed = {0: 0, 1: 1, **{2 + i: i // k + 1 for i in range(3 * k)}}
            elif name == "band":
                g = old.tube(k + 1, 1, False, 2)
            else:
                g = old.random_tri(k + 4, 5 * j % 80, rng)
            rot = old.rotation(g)
            assert old.three_connected(rot)
            assert construct(len(g), old.faces(rot), rng, stats, fixed)
        print(name, dict(stats), flush=True)


def census():
    rng = random.Random(5313)
    summary, stats = Counter(), Counter()
    for n in range(4, 12):
        for rot in generate(n, "-pf4"):
            fs = old.faces(rot)
            _, q, d = peel(fs)
            if not q:
                summary["peel"] += 1
                if all(len(f) == 3 for f in fs):
                    summary["tri"] += 1
                    assert construct(n, fs, rng, stats)
            elif construct(n, fs, rng, stats):
                summary["new" if max(d.values()) > 2 else "P2"] += 1
            else:
                summary["outside"] += 1
        print(n, dict(summary), dict(stats), flush=True)


def quadrangulations():
    stats = Counter()
    for n in range(4, 16):
        for adj in generate(n, "-q", "-c2m2"):
            c = old.solve(adj, False)
            assert c is not None, adj
            old.verify(adj, c, False)
            stats["A"] += 1
            if min(map(len, adj)) >= 3 and old.three_connected(adj):
                common = max(len(set(a) & set(b)) for a, b in combinations(adj, 2))
                k = "3conn_K23" if common >= 3 else "3conn_free"
                d = old.solve(adj, True)
                if d is not None:
                    old.verify(adj, d, True)
                    stats[k] += 1
                else:
                    print("proper failure", adj, flush=True)
                    stats["proper_failure"] += 1
        print(n, dict(stats), flush=True)


def glue(g, h, rng, size):
    def seam(z):
        p = rng.choice(old.faces(old.rotation(z)))
        i = rng.randrange(len(p))
        return (p[i:] + p[:i])[:size]

    a, b = seam(g), seam(h)
    assert len(a) == len(b) == size
    ids = dict(zip(b, a))
    for i in h:
        if i not in ids:
            ids[i] = len(g) + len(ids) - size
    g.add_edges_from((ids[u], ids[v]) for u, v in h.edges)


def stacked(rng, n):
    g = nx.cycle_graph(4)
    g.graph["history"] = []
    faces = [(0, [0, 1, 2, 3]), (1, [3, 2, 1, 0])]
    for v in range(4, n):
        i = rng.randrange(len(faces)) if rng.randrange(2) else -1
        idx, f = faces.pop(i)
        j = rng.randrange(4)
        a, b, c, d = f[j:] + f[:j]
        g.add_edges_from([(a, v), (v, c)])
        g.graph["history"].append((idx, [a, b, c, d]))
        faces.extend([(2 + 2 * (v - 4), [a, b, c, v]), (3 + 2 * (v - 4), [a, v, c, d])])
    return g


def adversarial():
    rng = random.Random(7313)
    for name in ("double", "triple", "stack", "forcing"):
        total = Counter()
        for j in range(300):

            def disk():
                return old.km(
                    [rng.randrange(2, 5) for _ in range(rng.choice((5, 7, 9)))]
                )

            if name in ("double", "triple"):
                g = disk()
                for _ in range(1 + (name == "triple")):
                    glue(g, disk(), rng, 2 + 2 * (j % 2))
            elif name == "stack":
                g = stacked(rng, rng.randrange(15, 100))
            else:
                # Force equality on successive fourth vertices of a stack of K4s.
                # Each old edge becomes a K_{2,w} test of inequality.
                k = rng.randrange(5, 13)
                g = nx.empty_graph(k)
                for u, v in nx.power(nx.path_graph(k), 3).edges:
                    old.bundle(g, u, v, rng.randrange(4, 6))
                assert all((u - v) % 4 for u, v in nx.power(nx.path_graph(k), 3).edges)
            assert nx.check_planarity(g)[0] and nx.is_bipartite(g)
            if name != "forcing":
                deficit = (
                    (1 + (name == "triple")) if name != "stack" and j % 2 == 0 else 0
                )
                assert g.size() == 2 * len(g) - 4 - deficit
            adj = [list(g[v]) for v in range(len(g))]
            c = stack_colors(g) if name == "stack" else bundle_solve(adj)
            assert c is not None, adj
            old.verify(adj, c, False)
            if name == "stack":
                dual(old.faces(old.rotation(g)), c)
            if name == "forcing":
                assert all(c[i] == c[i - 4] for i in range(4, k))
            total["A"] += 1
            total["largest"] = max(total["largest"], len(g))
        print(name, dict(total), flush=True)


def bundle_solve(adj):
    # Set aside independent degree-two vertices. Requiring unequal endpoints
    # is a sufficient rule only. Verify on the entire graph after extending.
    kept = {i for i, row in enumerate(adj) if len(row) > 2}
    for i, row in enumerate(adj):
        if not set(row) <= kept:
            kept.add(i)
    extra = defaultdict(set)
    for i, row in enumerate(adj):
        if i not in kept:
            u, v = row
            extra[u].add(v)
            extra[v].add(u)
    for u, v in combinations(kept, 2):
        if len(set(adj[u]) & set(adj[v])) >= 4:
            extra[u].add(v)
            extra[v].add(u)
    c = [-1] * len(adj)

    def go(left, m):
        if not left:
            return True

        def key(u):
            near = set(adj[u]) | extra[u]
            return len({c[v] for v in near if c[v] >= 0}), len(near), -u

        v = max(left, key=key)
        for x in sorted(
            range(min(m + 1, 4)), key=lambda k: sum(c[u] == k for u in adj[v])
        ):
            if any(c[u] == x for u in extra[v]):
                continue
            c[v] = x
            try:
                # Uncolored vertices are absent from all six restrictions.
                for ab in old.PAIRS:
                    if x not in ab:
                        continue
                    forest = nx.utils.UnionFind()
                    for u in kept:
                        if c[u] in ab:
                            for w in adj[u]:
                                if w < u and c[w] in ab:
                                    if forest[u] == forest[w]:
                                        raise ValueError
                                    forest.union(u, w)
                if go(left - {v}, max(m, x + 1)):
                    return True
            except ValueError:
                pass
            c[v] = -1
        return False

    if not go(kept, 0):
        return old.solve(adj, False)
    for i, row in enumerate(adj):
        if i not in kept:
            a, b = row
            assert c[a] != c[b]
            c[i] = min(COL - {c[a], c[b]})
    return c


def stack_colors(g, check=True):
    # Recover insertion disks from the generator's insertion order.
    adj = [list(g[v]) for v in range(len(g))]
    # Disambiguate the two initial sides by recording generator history.
    history = g.graph["history"]
    children = {}
    for i, (j, _) in enumerate(history):
        children[j] = (4 + i, 2 + 2 * i, 3 + 2 * i)
    c = [0, 0, 1, 2] + [-1] * (len(g) - 4)
    pending = {}

    def check_open():
        if not check:
            return
        for ab in old.PAIRS:
            z = g.subgraph([u for u in g if c[u] in ab]).copy()
            for u, w in pending.values():
                if c[u] in ab and c[w] in ab:
                    assert not z.has_edge(u, w)
                    z.add_edge(u, w)
            assert not z or nx.is_forest(z)

    def disk(i, f):
        if i not in children:
            return
        v, _, _ = children[i]
        a, b, h, d = history[v - 4][1]
        assert set(f) == {a, b, h, d}
        poles = {a, h}

        # Process the entire parallel bundle before descending to other poles.
        def sector(i, x, y):
            if i not in children:
                return [(i, x, y)]
            w, l, r = children[i]
            u, s, t, z = history[w - 4][1]
            if {u, t} != poles:
                return [(i, x, y)]
            assert {s, z} == {x, y}
            if y == s:
                l, r = r, l
            return sector(l, x, w) + sector(r, w, y)

        row = sector(i, b, d)
        assert c[a] != c[h] and c[b] != c[d]
        other = COL - {c[a], c[h]}
        defects = [u for u in (b, d) if c[u] not in other]
        assert len(defects) <= 1
        if not defects and check:
            assert set(pending.pop(i)) == poles
            # The open boundary must have no existing two-colour pole path.
            z = g.subgraph([u for u in g if c[u] in {c[a], c[h]}])
            assert not nx.has_path(z, a, h)
        middle = [x for j, x, y in row[1:]]

        def fill(k):
            if k == len(middle):
                return c[middle[-1]] != c[d]
            prev = middle[k - 1] if k else b
            for col in [c[a]] if not defects and k == 0 else sorted(other):
                if col != c[prev]:
                    c[middle[k]] = col
                    if fill(k + 1):
                        return True
            c[middle[k]] = -1
            return False

        assert fill(0)
        assert sum(c[x] not in other for x in [b] + middle + [d]) == 1
        for j, x, y in row:
            if check and j in children and c[x] in other and c[y] in other:
                pending[j] = (x, y)
        check_open()
        for j, x, y in row:
            assert c[x] != c[y]
            disk(j, [a, x, h, y])

    for j in (0, 1):
        disk(j, range(4))
    assert not pending
    old.verify(adj, c, False)
    return c


def exit_order(fs, c, d, early, core, repeat, chosen):
    # Complete the oriented links to marks on the original faces.
    mark = {i: v for i, v in chosen}
    for vs in nx.connected_components(repeat):
        ends = [v for v in vs if repeat.degree[v] == 1]
        if ends:
            if ends[1] in mark.values():
                ends.reverse()
            assert ends[1] not in mark.values()
            path = nx.shortest_path(repeat, *ends)
            arcs = zip(path, path[1:])  # noqa: RUF007
        else:
            arcs = nx.find_cycle(repeat, source=min(vs))
        for a, b in arcs:
            mark.setdefault(repeat[a][b]["i"], b)
    assert set(mark) == set(core)
    level = {i: j for j, i in enumerate(early)}
    level.update({i: len(early) for i in core})
    occ = defaultdict(list)
    for i, row in enumerate(fs):
        for v in row:
            occ[v].append(i)
    for i, v in mark.items():
        assert v in fs[i] and all(level[g] <= level[i] for g in occ[v])
    for ab in old.PAIRS:
        viable = {}
        for i, row in enumerate(fs):
            live = [
                v
                for v in row
                if d[i] in ab
                and c[v] in ab
                and any(g != i and level[g] >= level[i] and d[g] in ab for g in occ[v])
            ]
            free = [c[v] for v in live if v != mark.get(i)]
            assert d[i] not in free and len(set(free)) == len(free)
            if len(live) > 1:
                assert i in mark and mark[i] in live
                viable[i] = live
        dig = nx.DiGraph()
        for i in viable:
            for g in occ[mark[i]]:
                if i != g and level[i] == level[g] and mark[i] in viable.get(g, []):
                    dig.add_edge(i, g)
        # height = longest remaining directed path
        height = {}
        for i in reversed(list(nx.topological_sort(dig))):
            height[i] = 1 + max((height[j] for j in dig[i]), default=0)
        assert all(height[i] > height[j] for i, j in dig.edges)


CPP = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
constexpr int N=64;
using Quad=array<int,4>;
int n, c[N], ord[N], uf[16][N], undo[16*N][2], sp;
bool proper;
vector<int> adj[N], prevs[N];
int root(int t,int x){while(uf[t][x]!=x)x=uf[t][x];return x;}
bool join(int t,int x,int y){
    x=root(t,x); y=root(t,y);
    if(x==y) return false;
    undo[sp][0]=t;undo[sp++][1]=x;uf[t][x]=y;return true;
}
bool insertEdge(int x,int y){
    if(proper && c[x]==c[y])return false;
    int mask=(1<<c[x])|(1<<c[y]);
    for(int t:{3,5,9,6,10,12})
        if((t&mask)==mask && !join(t,x,y)) return false;
    return true;
}
bool dfs(int j){
    if(j==n)return true;
    int x=ord[j], s=sp;
    for(c[x]=0;c[x]<4;c[x]++){
        bool ok=true;
        for(int y:prevs[x])if(!insertEdge(x,y)){ok=false;break;}
        if(ok&&dfs(j+1))return true;
        while(sp>s){--sp;int z=undo[sp][1];uf[undo[sp][0]][z]=z;}
    }
    return false;
}
bool solve(Quad f, Quad pat,bool strict){
    proper=strict;
    sp=0;
    for(int i=0;i<4;i++)c[f[i]]=pat[i];
    for(int t:{3,5,9,6,10,12}){
        int a=-1;
        for(int u=0;u<n;u++)uf[t][u]=u;
        for(int x:f)if((t>>c[x])&1){
            if(a==-1)a=x;
            uf[t][x]=a;
        }
    }
    return dfs(4);
}
void order(Quad f){
    bool used[N]={};
    for(int u=0;u<n;u++)prevs[u].clear();
    for(int j=0;j<n;j++){
        int x=-1;
        if(j<4)x=f[j];
        else for(int u=0;u<n;u++)if(!used[u]&&(x==-1||
            make_pair(prevs[u].size(),adj[u].size())>make_pair(prevs[x].size(),adj[x].size())))x=u;
        ord[j]=x;used[x]=true;
        for(int y:adj[x])if(!used[y])prevs[y].push_back(x);
    }
}
// Independent verification by deletion of leaves, retaining all boundary
// vertices. The ordinary boundary graph is checked separately.
void verify(Quad f,Quad pat,bool strict,vector<Quad>& fs,int face[N][N],int r){
    bool outer[N]={};
    for(int i=0;i<4;i++){outer[f[i]]=true;assert(c[f[i]]==pat[i]);}
    for(int v=0;v<n;v++)for(int w:adj[v]){
        assert(!strict||c[v]!=c[w]||(outer[v]&&outer[w]));
        if(outer[v]&&outer[w])assert(face[v][w]==r||face[w][v]==r);
    }
    for(int t:{3,5,9,6,10,12}){
        bool live[N]={};int deg[N]={};vector<int> st;
        for(int x:f)if(t>>c[x]&1)live[x]=true;
        assert(!live[f[0]]||!live[f[1]]||!live[f[2]]||!live[f[3]]);
        for(int x=0;x<n;x++)live[x]=t>>c[x]&1;
        for(int x=0;x<n;x++)if(live[x]&&!outer[x]){
            for(int y:adj[x])deg[x]+=live[y];
            if(deg[x]<2)st.push_back(x);
        }
        while(!st.empty()){
            int x=st.back();st.pop_back();live[x]=false;
            for(int y:adj[x])if(live[y]&&!outer[y]&&--deg[y]==1)st.push_back(y);
        }
        for(int x=0;x<n;x++)assert(!live[x]||outer[x]);
    }
    for(int k=1;k<=3;k++){
        vector<int> col[N];
        for(int x=0;x<n;x++)for(int y:adj[x]){
            int h=c[x]^c[y];
            if(h&&h!=k)col[face[x][y]].push_back(face[y][x]);
        }
        for(int j=0;j<n-2;j++)assert(col[j].size()==2||col[j].size()==4);
        int start=r?0:1;
        bool seen[N]={};seen[r]=seen[start]=true;
        vector<int> todo={start};
        for(size_t i=0;i<todo.size();i++)for(int j:col[todo[i]])if(!seen[j]){
            seen[j]=true;todo.push_back(j);
        }
        assert((int)todo.size()==n-3);
    }
}
int main(){
    for(char x:vector<char>{'>','>','p','l','a','n','a','r','_','c','o','d','e','<','<'})assert(getchar()==x);
    long long maps=0,roots=0,tests=0,fallback=0,blocked=0;
    while((n=getchar())!=EOF){
        assert(n>=8&&n<N);maps++;
        int face[N][N];
        for(int u=0;u<n;u++){
            fill(face[u],face[u]+n,-1);
            adj[u].clear();
            int x;while((x=getchar())!=0){assert(x>0&&x<=n);adj[u].push_back(x-1);}
        }
        vector<Quad> fs;
        for(int u=0;u<n;u++)for(int v:adj[u])if(face[u][v]<0){
            int x=u,y=v;
            Quad f;
            for(int j=0;j<4;j++){
                f[j]=x;assert(face[x][y]<0);face[x][y]=fs.size();
                auto it=find(adj[y].begin(),adj[y].end(),x);
                assert(it!=adj[y].end());
                int z=(it==adj[y].begin()?adj[y].back():it[-1]);
                x=y;y=z;
            }
            assert(x==u&&y==v);fs.push_back(f);
        }
        assert((int)fs.size()==n-2);
        for(int r=0;r<n-2;r++){
            roots++;Quad f=fs[r];order(f);
            for(Quad pat:vector<Quad>{{0,1,2,3},{0,1,0,2},{0,1,2,1},
                          {0,0,1,2},{0,1,1,2},{0,1,2,2},{0,1,2,0}}){
                tests++;
                bool bad=false;
                for(int j=0;j<2;j++)if(pat[j]==pat[j+2]){
                    auto &a=adj[f[j]],&b=adj[f[j+2]];
                    int count=0;for(int v:a)if(find(b.begin(),b.end(),v)!=b.end())count++;
                    if(count>2)bad=true;
                }
                if(bad){
                    blocked++;
                    // An added length-two path already contradicts the boundary condition.
                    assert(!solve(f,pat,false));
                    continue;
                }
                bool strict=solve(f,pat,true);
                if(!strict){
                    fallback++;
                    if(!solve(f,pat,false)){
                        fprintf(stderr,"Failure n=%d map=%lld root=%d pat=%d%d%d%d\n",n,maps,r,pat[0],pat[1],pat[2],pat[3]);
                        return 1;
                    }
                }
                verify(f,pat,strict,fs,face,r);
            }
        }
    }
    printf("%lld %lld %lld %lld %lld\n",maps,roots,tests,fallback,blocked);
}
"""


def boundaries(limit, kind="-qc4"):
    from pathlib import Path
    from tempfile import TemporaryDirectory

    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "boundary")
        subprocess.run(
            [os.getenv("CXX", "c++"), "-std=c++17", "-O3", "-x", "c++", "-", "-o", exe],
            input=CPP.encode(),
            check=True,
        )
        for n in range(8, limit + 1):
            data = subprocess.check_output(
                [PLANTRI, kind, str(n)], stderr=subprocess.DEVNULL
            )
            print(
                n,
                subprocess.check_output([exe], input=data).decode().strip(),
                flush=True,
            )


def prism_weave(n, pairs, rot):
    # Vertices of the touch graph are 0..2n-1 (triangles), then squares.
    # The original rungs, upper edges, lower edges are 0..3n-1.
    h = [(i, n + i) for i in range(n)] + [
        (r * n + i, r * n + (i + 1) % n) for r in range(2) for i in range(n)
    ]
    ports = [[] for _ in range(2 * n + len(pairs))]
    orig, ends = [], []
    strands = [[] for _ in h]

    def segment(e, x, y):
        j = len(orig)
        orig.append(e)
        ends.append((x, y))
        ports[x].append(j)
        ports[y].append(j)
        strands[e].append(j)

    site = {p: 2 * n + j for j, pair in enumerate(pairs) for p in pair}
    for e, (x, y) in enumerate(h):
        if e in site:
            segment(e, x, site[e])
            segment(e, site[e], y)
        else:
            segment(e, x, y)
    for j in range(len(pairs)):
        if rot >> j & 1:
            ports[2 * n + j][2:] = ports[2 * n + j][2:][::-1]
    assert len({tuple(sorted(x)) for x in ends}) == len(ends)
    assert all(len(row) == (3 if i < 2 * n else 4) for i, row in enumerate(ports))
    return h, ports, orig, ends, strands


def prism_matching(n, pairs, e, inside):
    force_domino = (e < n) != inside
    i = e % n
    block = set() if force_domino else {i}
    used = {i, (i + 1) % n} if force_domino else set()
    tiles = {i} if force_domino else set()
    for a, b in pairs:
        if b in used or a in block:
            a, b = b, a
        assert a not in block and b not in used
        if a not in used:
            j = next(
                j for j in [a, (a - 1) % n] if not {j, (j + 1) % n} & (used | block)
            )
            tiles.add(j)
            used.update([j, (j + 1) % n])
    M = (set(range(n)) - used) | {i + k * n for i in tiles for k in (1, 2)}
    assert all((a in M) != (b in M) for a, b in pairs) and (e in M) == inside
    return M


def weave_test(n, pairs, rot, stats):
    h, ports, orig, ends, strands = prism_weave(n, pairs, rot)
    N = len(orig)
    stars = [[] for _ in orig]
    D = []
    for i, row in enumerate(ports):
        for j, v in enumerate(row):
            w = row[j - 1]
            stars[v].append(len(D))
            stars[w].append(len(D))
            D.append((v, w, i))
    assert len(D) == 2 * N == len({tuple(sorted((v, w))) for v, w, _ in D})
    assert all(len(s) == 4 for s in stars)
    cache = {}

    def setup(M, reserve):
        assert Counter(v for e in M for v in h[e]) == Counter(range(2 * n))
        F = nx.Graph(h[e] for e in range(3 * n) if e not in M)
        assert len(F) == 2 * n and all(d == 2 for _, d in F.degree)
        comps = list(nx.connected_components(F))
        q = len(comps)
        stats["max_circuits"] = max(q, stats["max_circuits"])
        comp = {v: i for i, s in enumerate(comps) for v in s}
        links = [
            (comp[h[e][0]], comp[h[e][1]], e)
            for e in sorted(M)
            if comp[h[e][0]] != comp[h[e][1]]
        ]
        assert all(
            sum(((bits >> u) ^ (bits >> v)) & 1 for u, v, e in links) >= 4
            for bits in range(1, 1 << (q - 1))
        )
        links = [(u, v, e) for u, v, e in links if e not in reserve]

        def span(pool):
            forest = nx.utils.UnionFind()
            out = set()
            for u, v, e in pool:
                if forest[u] != forest[v]:
                    out.add(e)
                    forest.union(u, v)
            return out

        # Exhaustive fallback over the first tree. Check both trees directly.
        T = span(links)
        U = span(row for row in links if row[2] not in T)
        if len(U) < q - 1:
            for cand in combinations(links, q - 1):
                T = span(cand)
                if len(T) != q - 1:
                    continue
                U = span(row for row in links if row[2] not in T)
                if len(U) == q - 1:
                    break
        assert len(T) == len(U) == q - 1 and not T & U
        lookup = {frozenset(x): i for i, x in enumerate(h)}
        F.add_edges_from(h[e] for e in U)
        flow = set(T)
        for e in T:
            path = nx.shortest_path(F, *h[e])
            flow ^= {lookup[frozenset(x)] for x in zip(path, path[1:])}  # noqa: RUF007
        assert T <= flow and not flow & reserve
        assert all(x % 2 == 0 for x in Counter(v for e in flow for v in h[e]).values())
        stats["packs"] += 1
        return flow

    for r, (x, y) in enumerate(ends):
        signatures = set()
        for straight in (True, False):
            M = prism_matching(n, pairs, orig[r], straight)
            matching = [next(orig[v] for v in row if orig[v] in M) for row in ports]
            reserve = {matching[x], matching[y]}
            assert len(reserve) == (1 if straight else 2)
            key = frozenset(M), frozenset(reserve)
            if key not in cache:
                cache[key] = setup(M, reserve)
            B = cache[key]
            # Alternating designation on each zero path.
            sign = {}
            for e in M - B:
                path = (
                    [h[e][0]]
                    + ([ends[strands[e][0]][1]] if len(strands[e]) == 2 else [])
                    + [h[e][1]]
                )
                for j, z in enumerate(path):
                    sign[z] = j % 2
            for toggle in range(1 if straight else 2):
                colors = []
                for a, b, z in D:
                    m = matching[z]
                    k = next(orig[v] for v in ports[z] if orig[v] not in M)
                    direct = orig[a] not in M and orig[b] not in M
                    if m not in B:
                        t = sign[z] ^ (toggle and m == matching[y])
                        color = 0 if t != direct else 1 + int(k not in B)
                    elif direct:
                        color = 0
                    elif orig[a] in M and orig[b] in M:
                        color = 1 + int(k in B)
                        stats["live_square"] += 1
                    else:
                        f = orig[b] if orig[a] in M else orig[a]
                        color = 1 + int(f not in B)
                    colors.append(color)
                assert all(
                    sorted(Counter(colors[i] for i in row).values()) == [2, 2]
                    for row in stars
                )
                signature = tuple(
                    i for i in stars[r] if colors[i] == colors[stars[r][0]]
                )
                signatures.add(signature)
                assert (signature == tuple(stars[r][:2])) == straight
                # Check local prefix patterns from the actual corner coloring.
                values = [
                    0 if e in M - B else 1 if e in M else 2 + int(e in B) for e in orig
                ]
                for v, row in enumerate(stars):
                    assert all(
                        (colors[row[j]] + 1) ^ (colors[row[j + 1]] + 1) == values[v]
                        for j in (0, 2)
                    )
                for row in ports[2 * n :]:
                    a, b, c, d = [values[v] for v in row]
                    assert a != c or b != d or a == b
                for i in range(3):
                    adj = [[] for _ in orig]
                    for (v, w, _), color in zip(D, colors):
                        if i != color:
                            adj[v].append(w)
                            adj[w].append(v)
                    assert all(len(a) in (2, 4) for a in adj)
                    assert old.connected(adj) and old.connected(adj, r)
                stats["pairings"] += 1
        assert len(signatures) == 3
    stats["maps"] += 1
    stats["max_order"] = max(stats["max_order"], N)


def weave():
    stats = Counter()
    rng = random.Random(8313)
    for j in range(400):
        n = 10 + j % 31
        count = 2 * (1 + rng.randrange(n // 10))
        gaps = [5] * count
        for _ in range(n - 5 * count):
            gaps[rng.randrange(count)] += 1
        sites = [sum(gaps[:k]) for k in range(count)]
        rng.shuffle(sites)
        pairs = list(zip(sites[::2], sites[1::2]))
        weave_test(n, pairs, rng.randrange(1 << len(pairs)), stats)
        if j % 50 == 49:
            print("weave", dict(stats), flush=True)


def dual(fs, c):
    # Sphere quadrangulation with labelled dual edges (parallels allowed).
    edge = defaultdict(list)
    adj = [[] for _ in c]
    for i, f in enumerate(fs):
        assert len(f) == len(set(f)) == 4
        for j, x in enumerate(f):
            edge[tuple(sorted((x, f[j - 1])))].append(i)
    assert len(fs) == len(c) - 2 and len(edge) == 2 * len(fs)
    columns = [[[] for _ in fs] for _ in range(3)]
    for (x, y), (i, j) in edge.items():
        assert i != j
        adj[x].append(y)
        adj[y].append(x)
        h = c[x] ^ c[y]
        for k, col in enumerate(columns, 1):
            if h and h != k:
                col[i].append(j)
                col[j].append(i)
    old.verify(adj, c, False)
    for col in columns:
        assert all(len(row) in (2, 4) for row in col) and old.connected(col)


def patch_colors(adj, outer, pat):
    # Independent small-disk implementation. Keep the boundary vertices
    # while stripping leaves from the added edges at each assignment.
    c = [-1] * len(adj)
    for u, k in zip(outer, pat):
        c[u] = k
    inner = set(range(len(adj))) - set(outer)

    def go(left):
        if not left:
            return True
        v = max(left, key=lambda x: (sum(c[u] >= 0 for u in adj[x]), len(adj[x]), -x))
        for k in sorted(COL - {c[u] for u in adj[v]}):
            c[v] = k
            for ab in old.PAIRS:
                if k not in ab:
                    continue
                deg = {i: sum(c[u] in ab for u in adj[i]) for i in inner if c[i] in ab}
                todo = [i for i in deg if deg[i] <= 1]
                for i in todo:
                    del deg[i]
                    for w in adj[i]:
                        if w in deg:
                            deg[w] -= 1
                            if deg[w] == 1:
                                todo.append(w)
                if deg:
                    break
            else:
                if go(left - {v}):
                    return True
            c[v] = -1
        return False

    assert go(inner)
    old.verify(adj, c, False)
    return c


def attachments():
    rng = random.Random(9313)
    pieces = [a for n in range(8, 18) for a in generate(n, "-qc4")]
    stats = Counter()
    for trial in range(500):
        if trial % 2:
            g = stacked(rng, rng.randrange(5, 25))
            fs = old.faces(old.rotation(g))
            c = stack_colors(g)
        else:
            adj = rng.choice(pieces)
            fs = old.faces(adj)
            c = old.solve(adj, True)
        dual(fs, c)
        for step in range(5):
            target = fs.pop(rng.randrange(len(fs)))
            pat = [c[v] for v in target]
            stats[
                "rainbow"
                if len(set(pat)) == 4
                else "opposite"
                if pat[0] == pat[2] or pat[1] == pat[3]
                else "adjacent"
            ] += 1
            disk = rng.choice(pieces)
            faces = old.faces(disk)
            outer = faces.pop(rng.randrange(len(faces)))
            if rng.randrange(2):
                outer.reverse()
            colors = patch_colors(disk, outer, pat)
            ids = dict(zip(outer, target))
            for i, x in enumerate(colors):
                if i not in ids:
                    ids[i] = len(c)
                    c.append(x)
            fs.extend([[ids[x] for x in row] for row in faces])
            dual(fs, c)
            stats["max"] = max(stats["max"], len(c))
    print("disk attachments", dict(stats), flush=True)


def sharp():
    # Three paths, two end triangles. Check the planar dual, the cut minima
    # conditional on the six endpoint bits, and explicit Hamiltonian orders.
    for L in range(4, 304):
        fs = []
        c = [0, 1, 0, 2, 3]
        for i in range(3):
            a, b = 2 + i, 2 + (i + 1) % 3
            z = min(COL - {c[a], c[b]})
            row = [0] + list(range(len(c), len(c) + L)) + [1]
            c.extend([z] * L)
            fs.extend([[a, row[j], b, row[j + 1]] for j in range(L + 1)])
        dual(fs, c)
        N = 3 * (L + 1)
        opposites = defaultdict(list)
        for i, f in enumerate(fs):
            for j, u in enumerate(f):
                opposites[tuple(sorted((u, f[j - 1])))].append(i)
        D = nx.MultiGraph()
        D.add_edges_from(opposites.values())
        assert len(D) == N and all(D.degree[i] == 4 for i in range(N))
        assert D.size() == 2 * N
        for i in range(3):
            a, b = i * (L + 1), ((i + 1) % 3) * (L + 1)
            assert D.number_of_edges(a, b) == D.number_of_edges(a + L, b + L) == 1
            assert all(D.number_of_edges(a + j, a + j + 1) == 2 for j in range(L))
        for bits in range(64):
            left, right = bits % 8, bits // 8
            w = (left not in (0, 7)) + (right not in (0, 7))
            changes = sum((left ^ right) >> k & 1 for k in range(3))
            # Path interiors can add any even number of transitions
            # on each path up to the length bound.
            assert 2 * (w + changes if bits not in (0, 63) else 2) >= 4
        # Capping multiplicities at two of the same parity preserves support.
        # DP for the least arm cost by parity, allowing at most one zero.
        state = {(0, 0): 0, (1, 0): 0}
        for _ in range(L):
            nxt = {}
            for (odd, gaps), val in state.items():
                for x in range(odd, 3, 2):
                    key = odd, gaps + int(x == 0)
                    if key[1] <= 1:
                        nxt[key] = min(nxt.get(key, 3 * L), val + x)
            state = nxt
        assert state == {(0, 0): 2 * L, (0, 1): 2 * L - 2, (1, 0): L}
        assert min(6 * L - 6, 4 * L + 2, 4 * L - 2 + 4) == 4 * L + 2
        # Twice through a broken third path, once through each other path.
        tour = nx.MultiGraph()
        for i in range(3):
            a = i * (L + 1)
            for j in range(L):
                if i == 2 and j == L // 2:
                    continue
                for _ in range(1 + (i == 2)):
                    tour.add_edge(a + j, a + j + 1)
        for end in (0, L):
            for i in range(2):
                tour.add_edge(2 * (L + 1) + end, i * (L + 1) + end)
        assert len(tour) == N and nx.is_eulerian(tour) and tour.size() == 4 * L + 2
        assert all(
            tour.number_of_edges(x, y) <= D.number_of_edges(x, y)
            for x, y in tour.edges()
        )
    print("sharp", 300, "length 4..303", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    tasks = dict(  # noqa: C408
        sharp=sharp,
        census=census,
        stress=stress,
        quadrangulations=quadrangulations,
        adversarial=adversarial,
        attachments=attachments,
        weave=weave,
        general=lambda: boundaries(21, "-q"),
        boundaries=lambda: boundaries(23),
    )
    for name in sys.argv[1:] or tasks:
        print(name, flush=True)
        tasks[name]()
