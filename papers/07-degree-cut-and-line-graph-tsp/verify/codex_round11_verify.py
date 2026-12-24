"""Independent replay of the exceptional masks with NetworkX."""
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx

data = Path(__file__).resolve().parents[1] / "notes/codex_round11_patches.txt"
seen = defaultdict(set)
totals = Counter()
for row in data.read_text().splitlines():
    _, s, v, *masks = row.split()
    g = nx.from_graph6_bytes(s.encode())
    r = int(v)
    edges = sorted((tuple(sorted(e)) for e in g.edges), key=lambda e: e[::-1])
    a, b, c = map(int, masks)
    assert a + b + c == a | b | c == (1 << len(edges)) - 1
    star = sum(1 << i for i, edge in enumerate(edges) if r in edge)
    assert star & c == 0 and star & -star & a
    assert star & a not in seen[s, r]
    seen[s, r].add(star & a)
    for m in (a, b, c):
        h = g.copy()
        h.remove_edges_from(e for j, e in enumerate(edges) if m >> j & 1)
        assert all(d in [2, 4] for _, d in h.degree())
        h.remove_node(r)
        assert nx.is_connected(h)
    totals[len(g)] += 1
assert totals == {15: 1111, 16: 1711}
no_hd = {s for (s, r), hits in seen.items() if len(hits) == 3}
assert len(no_hd) == 1
assert nx.is_isomorphic(nx.from_graph6_bytes(no_hd.pop().encode()), nx.line_graph(nx.petersen_graph()))
print(totals)
