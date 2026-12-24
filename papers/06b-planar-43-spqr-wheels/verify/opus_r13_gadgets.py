"""Round 13 (Opus): adversarial graphs in plantri-ASCII format for opus_r13_acyc.c.

Usage: python3 scripts/opus_r13_gadgets.py <family> > out.txt
Families:
  controls   octahedron, K4, KM(5,4), KM(7,2)  (negative/positive controls)
  km         Kostochka-Melnikov K_{2,k} + w two-paths per rim pair
"""
import sys
import itertools
import networkx as nx


def to_ascii(g):
    """Numeric format '# n m u v u v ...' read by opus_r13_acyc.c."""
    g = nx.convert_node_labels_to_integers(g)
    n = g.number_of_nodes()
    assert n <= 512 and max(d for _, d in g.degree()) <= 64
    flat = " ".join(f"{u} {v}" for u, v in g.edges())
    return f"# {n} {g.number_of_edges()} {flat}"


def km(k, w):
    g = nx.Graph()
    poles = ["p", "q"]
    rim = [("r", i) for i in range(k)]
    for r in rim:
        for p in poles:
            g.add_edge(p, r)
    for i in range(k):
        a, b = rim[i], rim[(i + 1) % k]
        for j in range(w):
            m = ("m", i, j)
            g.add_edge(a, m)
            g.add_edge(m, b)
    return g


def main():
    fam = sys.argv[1]
    out = []
    if fam == "controls":
        out.append(nx.octahedral_graph())
        out.append(nx.complete_graph(4))
        out.append(km(5, 4))
        out.append(km(7, 2))
    elif fam == "km":
        for k in (5, 7, 9):
            for w in (2, 3, 4, 6):
                out.append(km(k, w))
    for g in out:
        print(to_ascii(g))


if __name__ == "__main__":
    main()
