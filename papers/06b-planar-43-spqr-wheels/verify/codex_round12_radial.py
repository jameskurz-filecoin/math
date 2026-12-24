"""Round 12. Run with assertions enabled, NetworkX and a configured nauty tree."""

import json
import os
import random
import subprocess as sp
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

import networkx as nx

ROOT = Path(__file__).resolve().parents[1]
NAUTY = Path(os.getenv("NAUTY", "/tmp/nauty2_8_9"))
GENG = NAUTY / "geng"


def connected(adj, skip=None):
    start = int(skip == 0)
    seen = {start}
    todo = [start]
    while todo:
        for u in adj[todo.pop()]:
            if u != skip and u not in seen:
                seen.add(u)
                todo.append(u)
    return len(seen) == len(adj) - (skip is not None)


def build_labelg(directory):
    sources = [
        "labelg",
        "naututil",
        "traces",
        "nauty",
        "nautil",
        "nausparse",
        "naugraph",
        "schreier",
        "naurng",
        "gtnauty",
        "nautinv",
        "gtools",
    ]
    exe = directory / "labelg"
    sp.run(
        [os.getenv("CC", "cc"), "-O2", *(s + ".c" for s in sources), "-o", exe],
        cwd=NAUTY,
        check=True,
    )
    return exe


def canonical(exe, lines):
    if not lines:
        return []
    out = sp.check_output([exe, "-qg"], input=b"".join(lines)).splitlines()
    assert len(out) == len(lines)
    return out


def graph6(adj):
    n = len(adj)
    assert n < 63
    data = bytearray((n * (n - 1) // 2 + 5) // 6)
    for v, row in enumerate(adj):
        for u in row:
            if u < v:
                j = v * (v - 1) // 2 + u
                data[j // 6] |= 32 >> (j % 6)
    return bytes([63 + n]) + bytes(63 + x for x in data) + b"\n"


def summarize(exe, suites):
    all_g, all_r = set(), set()
    for name, records in suites.items():
        gs, rs = zip(*records)
        gs = canonical(exe, gs)
        rs = canonical(exe, rs)
        if name == "census":
            assert len(set(gs)) == len(gs) == 62633
        all_g.update(gs)
        all_r.update(rs)
        print(
            name,
            "runs, distinct bases, distinct radials",
            len(gs),
            len(set(gs)),
            len(set(rs)),
        )
        print(
            "distinct radials by m", sorted(Counter(r[0] - 65 for r in set(rs)).items())
        )
    print("union", len(all_g), len(all_r))


POPCOUNT = [bin(i).count("1") for i in range(1 << 16)]


def cut_type(g):
    """0 if cut <4, 1 if nontrivial 4-cut, 2 if degree-cut."""
    stars = [0] * len(g)
    for i, (u, v) in enumerate(g.edges):
        stars[u] |= 1 << i
        stars[v] |= 1 << i
    cut, result = 0, 2
    for i in range(1, 1 << (len(g) - 1)):
        cut ^= stars[(i & -i).bit_length() - 1]
        # All cuts even. Singleton cuts (including complements) equal a star.
        size = POPCOUNT[cut & 65535] + POPCOUNT[cut >> 16]
        if size < 4:
            return 0
        if size == 4 and cut not in stars:
            result = 1
    return result


def patches(directory, labelg):
    exe = directory / "roots"
    sp.run(
        [
            os.getenv("CXX", "c++"),
            "-std=c++17",
            "-O3",
            ROOT / "scripts/codex_round10_roots.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    inputs = b"".join(
        sp.check_output([GENG, "-cq", "-d4D4", str(n)]) for n in range(5, 15)
    )
    data = sp.run([exe], input=inputs, capture_output=True, check=True)
    rows = data.stdout.decode().splitlines()
    rows.extend((ROOT / "notes/codex_round11_patches.txt").read_text().splitlines())
    # Count (all masks, near masks, same-side masks) by order and cut class.
    counts = defaultdict(Counter)
    roots, seen, cuts = defaultdict(set), set(), {}
    near = defaultdict(list)
    for line in rows:
        if not line.startswith("patch "):
            continue
        _, s, v, *masks = line.split()
        r = int(v)
        g = nx.from_graph6_bytes(s.encode())
        n = len(g)
        if s not in cuts:
            cuts[s] = cut_type(g) if n <= 14 else 2  # R11 filtered at source
        assert cuts[s] and all(d == 4 for _, d in g.degree())
        key = n, cuts[s]
        edges = sorted((tuple(sorted(e)) for e in g.edges), key=lambda e: e[::-1])
        a, b, c = map(int, masks)
        assert (a | b | c) == (1 << len(edges)) - 1 and not (a & b or b & c or a & c)
        star = sum(1 << i for i, e in enumerate(edges) if r in e)
        assert not c & star and a & (star & -star)
        tag = (s, r, a & star)
        assert tag not in seen
        seen.add(tag)
        for mask in (a, b, c):
            adj = [[] for _ in g]
            for i, (u, w) in enumerate(edges):
                if not (mask >> i & 1):
                    adj[u].append(w)
                    adj[w].append(u)
            assert all(len(row) in (2, 4) for row in adj)
            assert connected(adj, skip=r)
        t = counts[key]
        t["masks"] += 1
        root = s, r
        roots[key].add(root)
        h = g.copy()
        h.remove_node(r)
        assert nx.is_connected(h)
        if not nx.is_bipartite(h):
            continue
        side = nx.bipartite.color(h)
        if sum(side[u] for u in g[r]) != 2:
            continue
        t["near"] += 1
        pair = [
            side[u + w - r] for i, (u, w) in enumerate(edges) if a & star & (1 << i)
        ]
        if pair[0] == pair[1]:
            t["same"] += 1
            near[key].append(nx.to_graph6_bytes(h, header=False))
    assert sum(t["masks"] for (n, _), t in counts.items() if n <= 14) == 3206
    assert [counts[n, 2]["masks"] for n in (15, 16)] == [1111, 1711]
    for key in sorted(counts):
        assert counts[key]["near"] == counts[key]["same"]
        print(key, len(roots[key]), dict(counts[key]), flush=True)

    # Independent denominator. Isomorphism of deletions extends over the
    # marked root since precisely the four degree-3 vertices are its neighbors.
    for k in range(4, 8):
        n = 2 * k + 1
        generated = defaultdict(list)
        for line in sp.check_output(
            [GENG, "-cqb", "-d3D4", str(2 * k), str(4 * k - 2)]
        ).splitlines():
            h = nx.from_graph6_bytes(line)
            g = h.copy()
            g.add_edges_from((2 * k, u) for u, d in h.degree() if d == 3)
            generated[cut_type(g)].append(line + b"\n")
        for kind in (1, 2):
            matches = canonical(labelg, near[n, kind])
            expected = canonical(labelg, generated[kind])
            if kind == 2 or n <= 14:
                print("independent", n, kind, len(set(matches)), "of", len(expected))
                assert Counter(matches) == Counter(expected)
                assert counts[n, kind]["near"] == len(matches)


PAIRS = list(combinations(range(4), 2))
TREES = [
    [
        tuple(i for i, pair in enumerate(PAIRS) if a in pair and b in pair)
        for b in range(4)
    ]
    for a in range(4)
]


def solve(adj, proper=True):
    """Six reversible union-finds. The last search has no budget."""
    n = len(adj)
    rng = random.Random(1243)
    # With equal endpoints, repeated colors on common neighbors give a
    # two-color square. In proper mode at most three colors are available.
    neq = [set() for _ in adj]
    if proper and min(map(len, adj)) < 3:  # only needed for the KM controls
        for v, u in combinations(range(n), 2):
            if len(set(adj[v]).intersection(adj[u])) >= 4:
                neq[v].add(u)
                neq[u].add(v)

    def attempt(trial, limit):
        color = [-1] * n
        parents = [list(range(n)) for _ in PAIRS]
        undo = []
        visits = 0
        priority = [rng.random() if trial else -v for v in range(n)]
        # Maximum cardinality order. Each edge is inserted at its later end.
        earlier = [[] for _ in adj]
        order = []
        left = set(range(n))
        while left:
            v = max(left, key=lambda u: (len(earlier[u]), len(adj[u]), priority[u]))
            order.append(v)
            left.remove(v)
            for u in adj[v]:
                if u in left:
                    earlier[u].append(v)

        def insert(v, k):
            if any(color[u] == k for u in neq[v]):
                return False
            for u in earlier[v]:
                if proper and color[u] == k:
                    return False
                for i in TREES[k][color[u]]:
                    p = parents[i]
                    x, y = u, v
                    while p[x] != x:
                        x = p[x]
                    while p[y] != y:
                        y = p[y]
                    if x == y:
                        return False
                    undo.append((p, x))
                    p[x] = y
            return True

        def dfs(d, used):
            nonlocal visits
            if d == n:
                return True
            visits += 1
            if limit and visits > limit:
                raise TimeoutError
            v = order[d]
            choices = list(range(min(4, used + 1)))
            if trial:
                rng.shuffle(choices)
            elif not proper:
                choices.sort(key=lambda k: sum(color[u] == k for u in earlier[v]))
            else:
                choices.reverse()
            for k in choices:
                mark = len(undo)
                if insert(v, k):
                    color[v] = k
                    if dfs(d + 1, max(used, k + 1)):
                        return True
                    color[v] = -1
                while len(undo) > mark:
                    p, x = undo.pop()
                    p[x] = x
            return False

        return color if dfs(0, 0) else None

    for trial in range(12):
        try:
            return attempt(trial, 4 * n)
        except TimeoutError:
            continue
    return attempt(12, None)


def verify(adj, colors, proper):
    """Independent two-color forest check by leaf stripping."""
    assert len(colors) == len(adj) and set(colors) <= set(range(4))
    if proper:
        assert all(colors[v] != colors[u] for v in range(len(adj)) for u in adj[v])
    for pair in PAIRS:
        deg = {
            v: sum(colors[u] in pair for u in adj[v])
            for v, c in enumerate(colors)
            if c in pair
        }
        todo = [v for v in deg if deg[v] <= 1]
        while todo:
            v = todo.pop()
            del deg[v]
            for u in adj[v]:
                if u in deg:
                    deg[u] -= 1
                    if deg[u] == 1:
                        todo.append(u)
        assert not deg


def three_connected(rot):
    """Check connectivity after deleting each vertex pair using bit sets."""
    n = len(rot)
    bits = [sum(1 << u for u in row) for row in rot]
    for a, b in combinations(range(n), 2):
        left = (1 << n) - 1 - (1 << a) - (1 << b)
        todo = left & -left
        while todo:
            t = todo & -todo
            left ^= t
            todo = (todo ^ t) | (bits[t.bit_length() - 1] & left)
        if left:
            return False
    return True


def faces(rot):
    seen = set()
    fs = []
    for v, row in enumerate(rot):
        for u in row:
            if (v, u) in seen:
                continue
            x, y = v, u
            f = []
            while (x, y) not in seen:
                seen.add((x, y))
                f.append(x)
                x, y = y, rot[y][rot[y].index(x) - 1]
            assert (x, y) == (v, u) and len(set(f)) == len(f) >= 3
            fs.append(f)
    assert len(seen) == sum(map(len, rot)) == 2 * (len(rot) + len(fs) - 2)
    return fs


def check(rot, records):
    n = len(rot)
    fs = faces(rot)
    m = n + len(fs) - 2
    adj = [[] for _ in range(n)] + fs
    for i, f in enumerate(fs, n):
        for v in f:
            adj[v].append(i)
    assert all(len(adj[v]) == len(rot[v]) for v in range(n))
    colors = solve(adj)
    proper = colors is not None
    if not proper:
        colors = solve(adj, False)
        print("PROPER FAILURE", rot, fs, "Theorem A", colors, flush=True)
        if colors is None:
            raise ValueError("Both failed")
    verify(adj, colors, proper)

    # Each corner of Gamma is one radial edge and one medial edge.
    # XOR labels 1,2,3 name the omitted column. Zero omits all three.
    ids = {}

    def edge(u, v):
        return ids.setdefault((min(u, v), max(u, v)), len(ids))

    columns = [[[] for _ in range(m)] for _ in range(3)]
    medial = set()
    for i, f in enumerate(fs, n):
        for j, v in enumerate(f):
            a = edge(f[j - 1], v)
            b = edge(v, f[(j + 1) % len(f)])
            medial.add((min(a, b), max(a, b)))
            label = colors[i] ^ colors[v]
            for k, col in enumerate(columns, 1):
                if label and label != k:
                    col[a].append(b)
                    col[b].append(a)
    assert len(ids) == m and len(medial) == 2 * m
    assert all(
        connected(col) and all(len(row) in (2, 4) for row in col) for col in columns
    )
    if not proper:
        raise ValueError((rot, ids, medial, colors))
    records.append((graph6(rot), graph6(adj)))
    return m


def read_pc(blob):
    header = b">>planar_code<<"
    assert blob.startswith(header)
    i = len(header)
    while i < len(blob):
        n = blob[i]
        i += 1
        rot = []
        for _ in range(n):
            j = blob.index(0, i)
            rot.append([x - 1 for x in blob[i:j]])
            i = j + 1
        yield rot


def census(directory, suites):
    exe = directory / "planarg"
    sp.run(
        [
            os.getenv("CC", "cc"),
            "-O3",
            "planarg.c",
            "planarity.c",
            "gtools.c",
            "-o",
            exe,
        ],
        cwd=NAUTY,
        check=True,
    )
    totals = Counter()
    bins = Counter()
    for n in range(8, 14):
        raw = sp.check_output([GENG, "-Cqd3", str(n), "17:20"])
        planar = sp.check_output([exe, "-qp"], input=raw)
        candidates = 0
        for rot in read_pc(planar):
            candidates += 1
            assert len(rot) == n and min(map(len, rot)) >= 3
            if three_connected(rot):
                m = check(rot, suites["census"])
                assert 17 <= m <= 20
                quad = radial_rotation(rot)
                assert three_connected(quad)
                if check(quad, suites["iterated"]) != 2 * m:
                    raise ValueError("wrong radial size")
                totals[m] += 1
                bins[n, m] += 1
        print(
            "census",
            n,
            raw.count(b"\n"),
            candidates,
            [bins[n, m] for m in range(17, 21)],
            flush=True,
        )
    assert all(bins[n, m] == bins[m + 2 - n, m] for n, m in list(bins))
    print("census total (before iteration)", totals, sum(totals.values()), flush=True)


def radial_rotation(rot):
    fs = faces(rot)
    result = [[None] * len(row) for row in rot] + fs
    for i, f in enumerate(fs, len(rot)):
        for j, v in enumerate(f):
            result[v][rot[v].index(f[j - 1])] = i
    assert all(len(f) == 4 for f in faces(result))
    return result


def rotation(g):
    assert set(g) == set(range(len(g))) and not nx.number_of_selfloops(g)
    ok, emb = nx.check_planarity(g)
    assert ok
    return [list(emb.neighbors_cw_order(v)) for v in range(len(g))]


def tube(k, bands, diagonal, caps):
    """Concentric k-cycles, with prism or antiprism strips between cycles."""
    g = nx.Graph()
    for j in range(bands + 1):
        nx.add_cycle(g, range(j * k, (j + 1) * k))
        if j:
            for i in range(k):
                g.add_edge(j * k + i, (j - 1) * k + i)
                if diagonal:
                    g.add_edge(j * k + i, (j - 1) * k + (i + 1) % k)
    for end in [0, bands][:caps]:
        apex = len(g)
        g.add_edges_from((apex, k * end + i) for i in range(k))
    return g


def bundle(g, u, v, width, anchor=None):
    """Parallel two-edge paths. Stitch the interiors to avoid a 2-cut in Gamma."""
    first = len(g)
    for x in range(first, first + width):
        g.add_edges_from([(u, x), (x, v)])
        if anchor is not None:
            g.add_edge(x, x - 1 if x > first else anchor)


def km(widths, anchors=None):
    n = len(widths)
    g = nx.complete_bipartite_graph(2, n)
    for j, w in enumerate(widths):
        bundle(g, 2 + j, 2 + (j + 1) % n, w, None if anchors is None else anchors[j])
    return g


def forcing_chain(n, amount, rng):
    # A stack of K4s sharing triangles forces period four. Replace selected
    # edges with inequality gadgets. Each anchor uses a different incident face.
    g = nx.power(nx.path_graph(n), 3)
    fs = faces(rotation(g))
    rng.shuffle(fs)
    c = [i % 4 for i in range(n)]
    for f in fs[:amount]:
        rng.shuffle(f)
        u, v, z = next(
            (f[j - 1], f[j - 2], f[j])
            for j in range(3)
            if g.has_edge(f[j - 1], f[j - 2])
        )
        g.remove_edge(u, v)
        bundle(g, u, v, 4, z)
        other = 6 - c[u] - c[v] - c[z]
        c.extend([other, c[z]] * 2)
    verify([list(g[v]) for v in range(len(g))], c, True)
    return g


def random_tri(n, flips, rng):
    g = nx.complete_graph(4)
    fs = list(combinations(range(4), 3))
    for v in range(4, n):
        f = fs.pop(rng.randrange(len(fs)))
        g.add_edges_from((v, u) for u in f)
        fs.extend((u, w, v) for u, w in combinations(f, 2))
    for _ in range(flips):
        i = rng.randrange(len(fs))
        u, v, x = rng.sample(fs[i], 3)
        j = next(j for j, f in enumerate(fs) if j != i and u in f and v in f)
        (y,) = set(fs[j]) - {u, v}
        if not g.has_edge(x, y):
            g.remove_edge(u, v)
            g.add_edge(x, y)
            fs[i], fs[j] = (x, y, u), (x, y, v)
    assert g.size() == 3 * n - 6
    return g


def flipped_quads(rng):
    # Flip shared edges across the hexagon formed by two square faces.
    g = tube(4, 7, False, 0)
    fs = faces(rotation(g))
    for _ in range(100):
        i = rng.randrange(len(fs))
        j = rng.randrange(4)
        a, b, u, v = fs[i][j:] + fs[i][:j]
        if min(g.degree[u], g.degree[v]) <= 3:
            continue
        t = next(t for t, f in enumerate(fs) if t != i and u in f and v in f)
        k = fs[t].index(v)
        x, y, c, d = fs[t][k:] + fs[t][:k]
        assert (x, y) == (v, u)
        if len({a, b, u, v, c, d}) < 6:
            continue
        ring = [a, b, u, c, d, v]
        j = rng.randrange(2)
        ring = ring[j:] + ring[:j]
        if g.has_edge(ring[0], ring[3]):
            continue
        g.remove_edge(u, v)
        g.add_edge(ring[0], ring[3])
        fs[i], fs[t] = ring[:4], ring[3:] + ring[:1]
    return g


def stress(suites):
    rng = random.Random(12343)
    runs = defaultdict(Counter)

    def test(name, g):
        rot = rotation(g)
        assert 20 <= g.size() <= 60 and three_connected(rot)
        m = check(rot, suites["stress"])
        assert m == g.size()
        runs[name][m] += 1

    for n in range(7, 21):
        test("double wheel", tube(n, 0, False, 2))
        test("prism", tube(n, 1, False, 0))
    for caps in (1, 2):
        for k in range(4, 16):
            if 20 <= k * (3 + caps) <= 60:
                test("capped prism", tube(k, 1, False, caps))
    for bands in range(1, 7):
        for k in range(3, 16):
            for caps in (0, 1, 2):
                if not 20 <= k * (3 * bands + 1 + caps) <= 60:
                    continue
                g = tube(k, bands, True, caps)
                if caps == 2 and k in (5, 6):
                    assert Counter(dict(g.degree()).values())[5] == 12
                    assert all(d in (5, 6) for _, d in g.degree())
                    assert all(len(f) == 3 for f in faces(rotation(g)))
                    test("fullerene dual", g)
                else:
                    test("antiprism" if bands == 1 else "nested antiprism", g)

    for n in (5, 7):
        for width in (2, 4):
            h = km([width] * n)
            assert nx.is_bipartite(h) and nx.check_planarity(h)[0]
            adj = [list(h[v]) for v in range(len(h))]
            assert solve(adj) is None
            c = solve(adj, False)
            verify(adj, c, False)
            print("control KM", n, width, "".join(map(str, c)), flush=True)
        for _ in range(100):
            widths = [2] * n
            for _ in range(rng.randrange((60 - 2 * n) // 3 - 2 * n + 1)):
                widths[rng.choice([i for i, w in enumerate(widths) if w < 4])] += 1
            test("stitched KM", km(widths, [rng.randrange(2) for _ in widths]))
    for n in range(5, 13):
        for amount in range(1, (60 - (3 * n - 6)) // 11 + 1):
            for _ in range(12):
                test("forcing chain", forcing_chain(n, amount, rng))

    for n in range(9, 23):
        for _ in range(40):
            test("stacked", random_tri(n, 0, rng))
            g = random_tri(n, 10 * n, rng)
            test("flipped", g)
            # Add both quadrangular and triangular faces to the stress set.
            if n <= 12:
                q = radial_rotation(rotation(g))
                h = nx.Graph({v: row for v, row in enumerate(q)})
                fs = faces(q)
                rng.shuffle(fs)
                for f in fs[: rng.randrange(61 - h.size())]:
                    i = rng.randrange(2)
                    h.add_edge(f[i], f[i + 2])
                test("radial plus diagonals", h)
    # Recover the fixed-extension obstruction from its recorded facial walks.
    log = (ROOT / "notes/codex_round11_runs.txt").read_text().splitlines()
    cap = next(line for line in log if line.startswith("cap "))
    g = nx.Graph()
    for face in json.loads(cap[cap.index("[[") : cap.index("]]") + 2]):
        nx.add_cycle(g, face)
    assert len(g) == 26 and g.size() == 48
    test("Round 11 cap", g)
    for k in range(10, 31):
        test("wheel", nx.wheel_graph(k + 1))
    for _ in range(1000):
        g = flipped_quads(rng)
        rot = rotation(g)
        if three_connected(rot):
            assert all(len(f) == 4 for f in faces(rot))
            test("flipped quads", g)
            if runs["flipped quads"][60] == 75:
                break
    assert runs["flipped quads"][60] == 75
    for name, sizes in runs.items():
        print(name, sum(sizes.values()), min(sizes), max(sizes), sizes[60])
    print("stress", sum(sum(s.values()) for s in runs.values()), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        labelg = build_labelg(directory)
        suites = defaultdict(list)
        stress(suites)
        census(directory, suites)
        summarize(labelg, suites)
        patches(directory, labelg)
