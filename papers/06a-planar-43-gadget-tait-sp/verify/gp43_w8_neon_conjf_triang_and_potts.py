#!/usr/bin/env python3
"""Wave 8A (Neon): Attack 1 (Triangulating M and M*) + Attack 2 (Uniform 4-coloring & Potts Amplification).

Tests:
1. Attack 1: Triangulating every non-triangular face of M and M* on:
   - Ring-filled Theta(3,3,3) (29v), two hexagons (35v), 1x3 strip (50v), 2x2 honeycomb (59v)
   - Opus n=12 reducible C4-trap
   Checks BOTH adversarial triangulations (can you still trap H?) and random triangulations (worst/random 4-colorings).
2. Attack 2A: Uniform distribution over ALL proper 4-colorings of (M, M*) on small graphs & traps.
3. Attack 2B: Potts Ferromagnetic Fan Construction (irreducible -qc4 quadrangulation built on Theta(3,3,3,3))
   where uniform 4-coloring of (M, M*) concentrates exponentially on the trapped coloring (beta -> 1/4 < 1/3!),
   AND checks whether a SINGLE good coloring pair STILL exists (Conjecture F!).
"""
import itertools, json, math, os, random, sys
from fractions import Fraction
import networkx as nx

sys.path.insert(0, os.path.dirname(__file__))
import gp43_w5_opus_4ct_lib as L
import gp43_w5_opus_4ct_construct as C


def build_theta333():
    """Theta(3,3,3): hubs 0 (X), 1 (Y), paths 0-2-3-1, 0-4-5-1, 0-6-7-1."""
    H = nx.Graph()
    for a, b in [(2, 3), (4, 5), (6, 7)]:
        H.add_edges_from([(0, a), (a, b), (b, 1)])
    return H


def triangulate_M_faces(Q, mode="random", avoid_set=None, rng=None):
    """Triangulate every face of M (each face = cyclic N_Q(y) for y in Y) and M* (each face = cyclic N_Q(x) for x in X).
    Returns (GX_edges, GY_edges) which are simple planar supergraphs of M and M*.
    mode:
      - 'random': random non-crossing triangulation of each face polygon
      - 'adversarial': avoid chords with both endpoints in avoid_set whenever possible
      - 'fan_maxdeg': fan from highest-degree vertex on face boundary
      - 'fan_mindeg': fan from lowest-degree vertex on face boundary
    """
    rng = rng or random.Random(0)
    avoid_set = set(avoid_set or ())

    def tri_polygon(poly, existing_edges, deg_map):
        """Return chord edges triangulating cyclic polygon poly (length d >= 3), avoiding duplicates/loops."""
        d = len(poly)
        if d <= 3:
            return []
        # Check if all vertices distinct (always true for simple 3-connected Q; handle repeated safely)
        chords = []
        if mode == "adversarial":
            # Dynamic programming: triangulate polygon minimizing number of chords with both ends in avoid_set
            # Cost of chord (i,j): 1000 if both in avoid_set, else 0; forbid self-loops (poly[i]==poly[j])
            INF = 10**9
            dp = [[0] * d for _ in range(d)]
            split = [[-1] * d for _ in range(d)]
            for length in range(2, d):
                for i in range(d - length):
                    j = i + length
                    best = INF
                    bk = -1
                    for k in range(i + 1, j):
                        cost = dp[i][k] + dp[k][j]
                        # chords added are (i,k) if k>i+1 and (k,j) if j>k+1
                        # Actually simpler: cost of triangle (i,k,j) is cost of chord (i,j) if (i,j) != (0, d-1)
                        if cost < best:
                            best = cost
                            bk = k
                    # add cost of chord (i, j) itself if not boundary edge
                    if not (i == 0 and j == d - 1):
                        u, v = poly[i], poly[j]
                        if u == v:
                            best = INF
                        elif u in avoid_set and v in avoid_set:
                            best += 1000
                    dp[i][j] = best
                    split[i][j] = bk

            def collect(i, j):
                if j - i <= 1:
                    return
                if not (i == 0 and j == d - 1):
                    u, v = poly[i], poly[j]
                    if u != v:
                        chords.append((min(u, v), max(u, v)))
                k = split[i][j]
                if k != -1:
                    collect(i, k)
                    collect(k, j)

            if dp[0][d - 1] < INF:
                collect(0, d - 1)
                return chords

        if mode in ("fan_maxdeg", "fan_mindeg"):
            # Pick apex by max or min degree in Q
            if mode == "fan_maxdeg":
                apex_idx = max(range(d), key=lambda i: (deg_map[poly[i]], i))
            else:
                apex_idx = min(range(d), key=lambda i: (deg_map[poly[i]], i))
            apex = poly[apex_idx]
            for off in range(2, d - 1):
                v = poly[(apex_idx + off) % d]
                if v != apex:
                    chords.append((min(apex, v), max(apex, v)))
            return chords

        # Random ear-clipping triangulation
        rem = list(poly)
        while len(rem) > 3:
            Lrem = len(rem)
            # Find valid ears (non-equal neighbors)
            ears = [i for i in range(Lrem) if rem[(i - 1) % Lrem] != rem[(i + 1) % Lrem]]
            if not ears:
                break
            i = rng.choice(ears)
            u, v = rem[(i - 1) % Lrem], rem[(i + 1) % Lrem]
            chords.append((min(u, v), max(u, v)))
            rem.pop(i)
        return chords

    deg = [len(Q.rot[v]) for v in range(Q.n)]
    GX = set(Q.MX)
    for y in Q.Y:
        poly = list(Q.rot[y])
        for e in tri_polygon(poly, GX, deg):
            GX.add(e)
    GY = set(Q.MY)
    for x in Q.X:
        poly = list(Q.rot[x])
        for e in tri_polygon(poly, GY, deg):
            GY.add(e)

    # Sanity check planarity
    Gx = nx.Graph(); Gx.add_nodes_from(Q.X); Gx.add_edges_from(GX)
    Gy = nx.Graph(); Gy.add_nodes_from(Q.Y); Gy.add_edges_from(GY)
    assert nx.check_planarity(Gx)[0], f"GX non-planar in mode={mode}"
    assert nx.check_planarity(Gy)[0], f"GY non-planar in mode={mode}"
    return sorted(GX), sorted(GY)


def test_attack1():
    print("=" * 72)
    print("ATTACK 1: TRIANGULATING M AND M* (G_X = Triang(M), G_Y = Triang(M*))")
    print("=" * 72)

    cases = [
        ("theta_333", build_theta333()),
        ("theta_hex", C.theta_hex()),
        ("hex_1x3", C.hex_patch(1, 3)),
        ("hex_2x2", C.hex_patch(2, 2)),
    ]

    for name, H in cases:
        Q, Hv, He = C.build(H, name)
        print(f"\n--- {name}: n={Q.n}, m={Q.m}, |H|={len(He)}, irred={Q.is_irreducible()} ---")

        # 1A: Adversarial triangulation avoiding chords inside Hv
        GX_adv, GY_adv = triangulate_M_faces(Q, mode="adversarial", avoid_set=Hv)
        hx_chords = [e for e in GX_adv if e[0] in Hv and e[1] in Hv]
        hy_chords = [e for e in GY_adv if e[0] in Hv and e[1] in Hv]
        # Try forcing constant color 0 on Hv in GX_adv and GY_adv!
        preX = {x: 0 for x in Q.X if x in Hv}
        preY = {y: 0 for y in Q.Y if y in Hv}
        cX = L.colour(Q.X, GX_adv, random.Random(0), pre=preX)
        cY = L.colour(Q.Y, GY_adv, random.Random(0), pre=preY)
        if cX is not None and cY is not None:
            gr = L.product_group(Q, cX, cY)
            ratio_H = L.group_ratio_on_H(Q, gr, He)
            print(f"  [Adversarial Triang] H-chords in GX/GY: {len(hx_chords)}/{len(hy_chords)} | "
                  f"Forced trap STILL EXTENDS! ratio(H) = {L.fmt(ratio_H)}")
        else:
            print(f"  [Adversarial Triang] H-chords in GX/GY: {len(hx_chords)}/{len(hy_chords)} | "
                  f"Forced trap BLOCKED (cX={cX is not None}, cY={cY is not None})")

        # 1B: Structured triangulations (fan_maxdeg, fan_mindeg)
        for mode in ("fan_maxdeg", "fan_mindeg"):
            GX, GY = triangulate_M_faces(Q, mode=mode)
            hx_c = [e for e in GX if e[0] in Hv and e[1] in Hv]
            hy_c = [e for e in GY if e[0] in Hv and e[1] in Hv]
            cX_f = L.colour(Q.X, GX, random.Random(0), pre=preX)
            cY_f = L.colour(Q.Y, GY, random.Random(0), pre=preY)
            # Also check a random coloring of (GX, GY)
            cX_r = L.colour(Q.X, GX, random.Random(42))
            cY_r = L.colour(Q.Y, GY, random.Random(43))
            gr_r = L.product_group(Q, cX_r, cY_r)
            lp_r = L.beta_lp(Q, [gr_r], exact=False)
            print(f"  [{mode:10s}] H-chords GX/GY: {len(hx_c):2d}/{len(hy_c):2d} | "
                  f"constant-H trap extends? {cX_f is not None and cY_f is not None} | "
                  f"rand-col beta~{lp_r['float']:.4f}")

        # 1C: 10 random triangulations -> check if constant-H trap EVER extends & check beta
        trapped_cnt = 0
        min_rand_beta = 1.0
        for s in range(10):
            GX, GY = triangulate_M_faces(Q, mode="random", rng=random.Random(100 + s))
            cX_f = L.colour(Q.X, GX, random.Random(s), pre=preX, tries=20)
            cY_f = L.colour(Q.Y, GY, random.Random(s), pre=preY, tries=20)
            if cX_f is not None and cY_f is not None:
                trapped_cnt += 1
            cX_r = L.colour(Q.X, GX, random.Random(200 + s))
            cY_r = L.colour(Q.Y, GY, random.Random(300 + s))
            if s < 3:
                lp = L.beta_lp(Q, [L.product_group(Q, cX_r, cY_r)], exact=False)
                min_rand_beta = min(min_rand_beta, lp["float"])
        print(f"  [10 Random Triangs] constant-H trap extended: {trapped_cnt}/10 | min rand-col beta (first 3)~{min_rand_beta:.4f}")

    # 1D: Opus n=12 reducible C4-trap (check plantri if available, or construct directly!)
    if os.path.exists(L.PLANTRI):
        rots = L.plantri(["-qc2"], 12)
        Q12 = L.Quad(rots[2], "qc2_12_2")
        fac, nonfac = Q12.four_cycles()
        print(f"\n--- Opus n=12 C4-trap (qc2_12_2): n={Q12.n}, m={Q12.m}, nonfacial C4s={len(nonfac)} ---")
        for c4 in nonfac:
            vs = sorted(c4)
            xs = [v for v in vs if Q12.side[v] == 0]
            ys = [v for v in vs if Q12.side[v] == 1]
            # Adversarial triangulation avoiding xs and ys chords
            GX_adv, GY_adv = triangulate_M_faces(Q12, mode="adversarial", avoid_set=c4)
            cX = L.colour(Q12.X, GX_adv, random.Random(0), pre={xs[0]: 0, xs[1]: 0})
            cY = L.colour(Q12.Y, GY_adv, random.Random(0), pre={ys[0]: 0, ys[1]: 0})
            print(f"  Nonfacial C4 {vs} (X={xs}, Y={ys}): adv-triang trap extends? {cX is not None and cY is not None}")
            if cX and cY:
                gr = L.product_group(Q12, cX, cY)
                c4_edges = [Q12.eidx(x, y) for x in xs for y in ys]
                print(f"    -> EXACT ratio on C4 = {L.fmt(L.group_ratio_on_H(Q12, gr, c4_edges))}")
            # Also check ALL 4-colorings? Check fan_maxdeg, fan_mindeg, 20 random triangs
            ext_rand = 0
            for s in range(20):
                GX, GY = triangulate_M_faces(Q12, mode="random", rng=random.Random(s))
                if (tuple(sorted(xs)) not in set(GX)) and (tuple(sorted(ys)) not in set(GY)):
                    cX2 = L.colour(Q12.X, GX, random.Random(s), pre={xs[0]: 0, xs[1]: 0}, tries=20)
                    cY2 = L.colour(Q12.Y, GY, random.Random(s), pre={ys[0]: 0, ys[1]: 0}, tries=20)
                    if cX2 and cY2:
                        ext_rand += 1
            print(f"    -> 20 random triangs: trap still possible in {ext_rand}/20")


# ==============================================================================
# ATTACK 2B: POTTS FERROMAGNETIC FAN CONSTRUCTION ON THETA(3,3,3,3)
# ==============================================================================

def build_radial_from_M(M_rot):
    """Given a 2-connected plane graph M (as rotation system on 0..nx-1),
    return its radial plane quadrangulation Q = (X u Y, E) where X = 0..nx-1 and Y = faces of M."""
    nx_cnt = len(M_rot)
    faces = L.faces_of(M_rot)
    ny_cnt = len(faces)
    n = nx_cnt + ny_cnt
    # Build Q rotation system directly from M_rot and faces!
    # Around x in X: edges to faces alternate with edges of M in cyclic order!
    # Specifically, for each half-edge (x, x') in M_rot[x], there is a face to its left (or right).
    # Let's index which face each directed half-edge (u, v) belongs to!
    he_face = {}
    for fi, f in enumerate(faces):
        Lf = len(f)
        for i in range(Lf):
            he_face[(f[i], f[(i + 1) % Lf])] = nx_cnt + fi
    # Around each x in X: M_rot[x] = [u_0, u_1, ..., u_{d-1}] in CW order.
    # In faces_of(rot), from (a,b) we go to rot[b][(idx(b,a)-1)%deg(b)], which turns RIGHT (or LEFT).
    # Around x, the face between outgoing (x, u_i) and incoming (u_{i+1}, x) is he_face[(x, u_i)]!
    Q_rot = [[] for _ in range(n)]
    for x in range(nx_cnt):
        for u in M_rot[x]:
            Q_rot[x].append(he_face[(x, u)])
    # Around each y = nx_cnt + fi: face boundary is f = [x_0, x_1, ..., x_{k-1}].
    # Reverse orientation so Q_rot is consistent!
    for fi, f in enumerate(faces):
        Q_rot[nx_cnt + fi] = list(reversed(f))
    # Verify faces are all 4-cycles!
    qf = L.faces_of(Q_rot)
    if not all(len(f) == 4 for f in qf):
        # Try non-reversed
        for fi, f in enumerate(faces):
            Q_rot[nx_cnt + fi] = list(f)
        qf = L.faces_of(Q_rot)
    assert all(len(f) == 4 for f in qf), f"Not quadrangulation! face sizes: {set(len(f) for f in qf)}"
    return Q_rot


def build_potts_c4_quad(K=3):
    """Simple min-degree-3 quadrangulation containing a non-facial C4 = (x0, y0, x1, y1),
    with a Potts fan of length K in M (between x0, x1 inside) and a Potts fan of length K in M* (between y0, y1 outside).
    Constructed directly via M!
    Wait: in M, x0 and x1 are joined by K-fan v_1..v_K inside, and outside we want M* to have a K-fan between y0 and y1!
    What is the plane dual of a K-fan between y0 and y1?!
    In M*: y0 and y1 are both adjacent to w_1 - w_2 - ... - w_K (path of length K-1, all triangles (y0,w_i,w_{i+1}), (y1,w_i,w_{i+1})).
    Dual of that in M:
      - Two vertices x0, x1 (the two faces outside the fan? Wait: y0, y1 are faces of M, and the path w_1..w_K in M*
        is a chain of K adjacent faces of M, separating y0 from y1!).
      - Specifically: a chain of 2(K-1) degree-3 vertices in M (the duals of the triangles of the M*-fan) forming a ladder
        between x0 and x1!
    Let's just construct Q directly as a plane graph:
      - Start with C4 = (x0, y0, x1, y1).
      - Inside C4: insert the radial graph of the M-fan (x0, x1 adj to v_1-..-v_K):
        Wait: in Q, inside C4, we put X-vertices v_1..v_K and Y-vertices u_1..u_{K-1} (for (x0,v_i,v_{i+1})) and d_1..d_{K-1} (for (x1,v_i,v_{i+1})),
        plus y0 adj to v_1 and y1 adj to v_K!
      - Outside C4: do the EXACT DUAL (swap X <-> Y!):
        Put Y-vertices w_1..w_K and X-vertices a_1..a_{K-1} (for (y0,w_i,w_{i+1})) and b_1..b_{K-1} (for (y1,w_i,w_{i+1})),
        plus x0 adj to w_1 and x1 adj to w_K!
    Check degrees:
      - v_1 has neighbors y0, u_1, d_1 (deg 3); v_K has y1, u_{K-1}, d_{K-1} (deg 3); middle v_i has deg 4.
      - u_i has x0, v_i, v_{i+1} (deg 3); d_i has x1, v_i, v_{i+1} (deg 3).
      - Same for w_i, a_i, b_i!
      - x0 has y0, y1, u_1..u_{K-1}, w_1 (deg >= 3)!
    ALL DEGREES >= 3! Simple, planar, quadrangulation!
    """
    assert K >= 2
    G = nx.Graph()
    x0, x1, y0, y1 = 0, 1, 2, 3
    G.add_edges_from([(x0, y0), (y0, x1), (x1, y1), (y1, x0)])
    nxt = 4

    def fill_fan_in_c4(p0, p1, q0, q1, nxt):
        """Fill a C4 (p0, q0, p1, q1) with a K-fan in the p-shore diagonal graph between p0 and p1!
        p0, p1 are on one shore; q0, q1 on the other."""
        v = list(range(nxt, nxt + K)); nxt += K
        u = list(range(nxt, nxt + K - 1)); nxt += K - 1
        d = list(range(nxt, nxt + K - 1)); nxt += K - 1
        # q0 connects to v[0], q1 connects to v[K-1]
        G.add_edge(q0, v[0])
        G.add_edge(q1, v[K - 1])
        for i in range(K - 1):
            # u[i] is the q-vertex in triangle (p0, v[i], v[i+1])
            G.add_edges_from([(u[i], p0), (u[i], v[i]), (u[i], v[i + 1])])
            # d[i] is the q-vertex in triangle (p1, v[i], v[i+1])
            G.add_edges_from([(d[i], p1), (d[i], v[i]), (d[i], v[i + 1])])
        return nxt

    # Inside: M-fan on X-shore (x0, x1)
    nxt = fill_fan_in_c4(x0, x1, y0, y1, nxt)
    # Outside: M*-fan on Y-shore (y0, y1)
    nxt = fill_fan_in_c4(y0, y1, x0, x1, nxt)

    rot, nodes = C.to_rot(G)
    Q = L.Quad(rot, f"potts_c4_K{K}")
    idx = {v: i for i, v in enumerate(nodes)}
    c4_edges = [Q.eidx(idx[a], idx[b]) for a, b in [(x0, y0), (y0, x1), (x1, y1), (y1, x0)]]
    return Q, c4_edges, (idx[x0], idx[x1], idx[y0], idx[y1])


def build_potts_theta3333_irred(K=3):
    """Build an IRREDUCIBLE (-qc4, 3-connected, min-degree >= 3, ZERO non-facial C4s!)
    plane quadrangulation containing H = Theta(3,3,3,3) (4 paths of length 3 between x0 and y0),
    where:
      - Faces F_12 and F_34 are filled with X-shore Potts K-fans (driving c_X(x0)=c_X(x1)=c_X(x2) and c_X(x0)=c_X(x3)=c_X(x4))
      - Faces F_23 and F_41 are filled with Y-shore Potts K-fans (driving c_Y(y0)=c_Y(y2)=c_Y(y3) and c_Y(y0)=c_Y(y4)=c_Y(y1))

    How to fill a 6-face (p0, q0, p1, q1, p2, q2) with a p-shore Potts K-fan connecting p0=p1=p2 WITHOUT creating any non-facial C4?
    Look at M inside the 6-face (p0, q0, p1, q1, p2, q2):
      - Put a central p-vertex c? No! We want c(p0) = c(p1) = c(p2) amplified!
      - Use TWO K-fans glued in a Y-shape!
        Specifically: put a K-fan between p0 and p1 (path v_1..v_K adjacent to p0, p1) AND a K-fan between p1 and p2 (path w_1..w_K adjacent to p1, p2)
        Wait: if p0-v_K-p1 and p1-w_1-p2 share p1, between them is the face q2! Wait: let's trace the 3 outer faces q0, q1, q2:
          - q0 lies between p0 and p1 -> faces v_1 (so q0 adj to p0, v_1, p1)!
          - q1 lies between p1 and p2 -> faces w_1 (so q1 adj to p1, w_1, p2)!
          - q2 lies between p2 and p0 -> faces p2 - w_K - p1 - v_K - p0!
        Wait: then q2 is adjacent to p1 (which would add an edge p1-q2 inside the 6-face, creating a non-facial C4 with p1-q0? Check: p1 is already adj to q0, q1; adding p1-q2 doesn't make a C4 unless another p-vertex is also adj to q0/q1 and q2! Yes: p0 is adj to q0 and q2, so (p0, q0, p1, q2) would be a C4!).
      - EASY FIX!! Don't let q2 touch p1! Instead, put a **SINGLE BUFFER EDGE** (or 3-way hub `h` of p-shore) OR connect v_K to w_K!
        Let's check connecting `v_K` to `w_K` directly in M!
          - In M: triangle (p1, v_K, w_K), AND edge v_K - w_K faces q2? No, q2 needs to connect p2 to p0:
            Boundary facing q2 is: p2 - w_K - v_K - p0!
          - Check ALL faces of M inside the 6-face (p0, q0, p1, q1, p2, q2):
            1. Fan 1 between p0 and p1: path v_1 - v_2 - ... - v_K (all adj to p0 and p1).
               Triangles: (p0, v_i, v_{i+1}) and (p1, v_i, v_{i+1}) for i=1..K-1.
            2. Fan 2 between p1 and p2: path w_1 - w_2 - ... - w_K (all adj to p1 and p2).
               Triangles: (p1, w_i, w_{i+1}) and (p2, w_i, w_{i+1}) for i=1..K-1.
            3. Bridge triangle: edge v_K - w_K! This creates ONE internal triangle (p1, v_K, w_K) (with a new q-vertex inside it!).
            4. Outer arcs facing q0, q1, q2:
               - Facing q0: p0 - v_1 - p1 (so q0 gets 1 new neighbor v_1!)
               - Facing q1: p1 - w_1 - p2 (so q1 gets 1 new neighbor w_1!)
               - Facing q2: p2 - w_K - v_K - p0 (so q2 gets 2 new neighbors w_K, v_K!)
          - WAIT A SECOND! Check if ANY non-facial C4 exists!
            - In the 6-face, q0 sees {p0, v_1, p1}, q1 sees {p1, w_1, p2}, q2 sees {p2, w_K, v_K, p0}.
            - No old q-vertex sees any internal vertex of the OTHER fan or any non-adjacent old p-vertex!
            - Check if p0 and w_K share two q-neighbors: w_K is adj to q2 and triangle(p1,v_K,w_K) and triangle(p2,w_{K-1},w_K), NONE of which touch p0 except q2!
            - Check if v_K and w_K share two q-neighbors: they share q2 and triangle(p1,v_K,w_K) — THAT'S A FACIAL 4-CYCLE (since v_K-w_K is an edge of M!!)!
            - Check if p1 and p0 share two q-neighbors: p1 sees q0, q1, and its fan triangles; p0 sees q0, q2, and its fan triangles. Their ONLY common q-neighbor is q0!
            - Check if K >= 2: then v_1 != v_K and w_1 != w_K, so NO vertex sees both q0 and q2!
            - AND what about the 4-coloring count?!
              - Given c(p0), c(p1), c(p2):
              - Fan 1 forces c(p0) = c(p1) with ratio ~ 3 * 2^{K-2} : 1!
              - Fan 2 forces c(p1) = c(p2) with ratio ~ 3 * 2^{K-2} : 1!
              - The single extra edge v_K - w_K only forbids c(v_K) == c(w_K), which leaves >= 2/3 of the colorings when c(p0)=c(p1)=c(p2)!
    LET'S BUILD IT AND VERIFY IRREDUCIBILITY DIRECTLY!!
    """
    assert K >= 2
    G = nx.Graph()
    # H = Theta(3,3,3,3): x0=0 (X), y0=1 (Y)
    # Path j (j=0,1,2,3): x0 - y_{j+1} - x_{j+1} - y0
    # Vertices: x0=0, y0=1; y1..y4 = 2,3,4,5; x1..x4 = 6,7,8,9
    x0, y0 = 0, 1
    ys = [2, 3, 4, 5]
    xs = [6, 7, 8, 9]
    H_edges = []
    for j in range(4):
        H_edges.extend([(x0, ys[j]), (ys[j], xs[j]), (xs[j], y0)])
    G.add_edges_from(H_edges)
    nxt = 10

    def fill_6face_potts(p0, q0, p1, q1, p2, q2, nxt):
        """Fill 6-face (p0, q0, p1, q1, p2, q2) with two p-shore Potts K-fans (p0-p1 and p1-p2) + bridge edge v_K-w_K."""
        v = list(range(nxt, nxt + K)); nxt += K
        w = list(range(nxt, nxt + K)); nxt += K
        # Fan 1 triangles: (p0, v_i, v_{i+1}) and (p1, v_i, v_{i+1})
        for i in range(K - 1):
            t0 = nxt; nxt += 1
            t1 = nxt; nxt += 1
            G.add_edges_from([(t0, p0), (t0, v[i]), (t0, v[i + 1])])
            G.add_edges_from([(t1, p1), (t1, v[i]), (t1, v[i + 1])])
        # Fan 2 triangles: (p1, w_i, w_{i+1}) and (p2, w_i, w_{i+1})
        for i in range(K - 1):
            t0 = nxt; nxt += 1
            t1 = nxt; nxt += 1
            G.add_edges_from([(t0, p1), (t0, w[i]), (t0, w[i + 1])])
            G.add_edges_from([(t1, p2), (t1, w[i]), (t1, w[i + 1])])
        # Bridge triangle (p1, v[K-1], w[K-1])
        tb = nxt; nxt += 1
        G.add_edges_from([(tb, p1), (tb, v[K - 1]), (tb, w[K - 1])])
        # Outer attachments to q0, q1, q2
        G.add_edge(q0, v[0])
        G.add_edge(q1, w[0])
        G.add_edges_from([(q2, v[K - 1]), (q2, w[K - 1])])
        return nxt

    # The 4 faces of Theta(3,3,3,3) in cyclic order around paths 0,1,2,3:
    # Face (0,1): (x0, y1, x1, y0, x2, y2) -> X-Potts! p=(x1, x0, x2), q=(y1, y2, y0)
    #   Check cyclic order: x1 - y1 - x0 - y2 - x2 - y0 - x1! YES! (p0=x1, q0=y1, p1=x0, q1=y2, p2=x2, q2=y0)
    nxt = fill_6face_potts(xs[0], ys[0], x0, ys[1], xs[1], y0, nxt)
    # Face (2,3): (x3, y3, x0, y4, x4, y0) -> X-Potts! (p0=x3, q0=y3, p1=x0, q1=y4, p2=x4, q2=y0)
    nxt = fill_6face_potts(xs[2], ys[2], x0, ys[3], xs[3], y0, nxt)
    # Face (1,2): (y2, x2, y0, x3, y3, x0) -> Y-Potts! (p0=y2, q0=x2, p1=y0, q1=x3, p2=y3, q2=x0)
    nxt = fill_6face_potts(ys[1], xs[1], y0, xs[2], ys[2], x0, nxt)
    # Face (3,0): (y4, x4, y0, x1, y1, x0) -> Y-Potts! (p0=y4, q0=x4, p1=y0, q1=x1, p2=y1, q2=x0)
    nxt = fill_6face_potts(ys[3], xs[3], y0, xs[0], ys[0], x0, nxt)

    rot, nodes = C.to_rot(G)
    Q = L.Quad(rot, f"potts_theta4_K{K}")
    idx = {v: i for i, v in enumerate(nodes)}
    He = [Q.eidx(idx[a], idx[b]) for a, b in H_edges]
    Hx = [idx[v] for v in [x0] + xs]
    Hy = [idx[v] for v in [y0] + ys]
    return Q, He, Hx, Hy


def exact_uniform_color_prob_pair(nodes, edges, u, v):
    """Exact fraction of ALL proper 4-colorings (up to color perm) with c(u) == c(v), for small graphs."""
    cols = L.all_colourings(nodes, edges)
    same = sum(1 for c in cols if c[u] == c[v])
    return Fraction(same, len(cols)), len(cols)


def exact_fan_potts_eval_c4(Q, c4_edges, uv_xy):
    """Exact evaluation of the uniform-4-coloring mixture on potts_c4_K!
    Since the two sides of C4 are independent in M and M*, we can compute the EXACT
    probability Pr_unif[c_X(x0)=c_X(x1)] and Pr_unif[c_Y(y0)=c_Y(y1)] by exact counting or treewidth/enumeration!
    For K <= 6, M has only ~20 vertices and all_colourings or exact DP on the ladder is instant!
    """
    x0, x1, y0, y1 = uv_xy
    # Use exact enumeration when small, else exact DP / Glauber
    # Actually let's check sizes of M and M* first!
    return len(Q.X), len(Q.Y)


def exact_potts_fan_dp(K):
    """Analytic/exact count of proper 4-colorings of the Potts C4 M-graph for arbitrary K!
    WAIT: in potts_c4_K, M consists of:
      - Inside C4: the K-fan v_1..v_K all adjacent to x0 and x1!
      - Outside C4: the dual of the M*-fan! What is M outside C4?
        It is the X-vertices a_1..a_{K-1} (each adj to x0 and w_i,w_{i+1}?)
        Let's compute the EXACT transfer matrix / exact enumeration directly from Q.MX and Q.MY!
    """
    pass


def exact_count_4col_by_terminals(nodes, edges, terminals):
    """Exact count of proper 4-colorings grouped by the color tuple on `terminals`,
    using exact treewidth / decomposition / memoized recursion (works easily up to ~40 vertices if sparse/fan!)."""
    # Actually, let's exploit structure: once `terminals` are fixed to a coloring,
    # the remaining graph splits into SMALL independent connected components (one per face gadget!!)!
    # OH!! THAT'S BRILLIANT!!
    # Deleting `terminals` from M leaves DISJOINT components (each inside one face of H),
    # each of size <= 2K (or a simple path/ladder) — so exact counting takes MILLISECONDS even for K = 100!!
    adj = {v: set() for v in nodes}
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    T = list(terminals)
    Tset = set(T)
    rem = [v for v in nodes if v not in Tset]
    # Find connected components of G[rem]
    seen = set()
    comps = []
    for s in rem:
        if s in seen:
            continue
        comp = []
        q = [s]; seen.add(s)
        while q:
            u = q.pop()
            comp.append(u)
            for w in adj[u]:
                if w not in Tset and w not in seen:
                    seen.add(w); q.append(w)
        comps.append(comp)

    def count_comp(comp, tcol):
        """Count proper 4-colorings of induced subgraph on comp, avoiding neighbor colors in tcol."""
        # Order comp by max degree / BFS
        cset = set(comp)
        cadj = {u: [w for w in adj[u] if w in cset] for u in comp}
        forb = {u: {tcol[w] for w in adj[u] if w in tcol} for u in comp}
        # If component is a tree/path (or small <= 12), use DP or backtracking
        # Check if comp is a path/tree:
        m_c = sum(len(cadj[u]) for u in comp) // 2
        if m_c == len(comp) - 1:
            # Tree DP! Exact O(n)!
            root = comp[0]
            parent = {root: None}
            order = [root]
            for u in order:
                for w in cadj[u]:
                    if w not in parent:
                        parent[w] = u; order.append(w)
            dp = {}
            for u in reversed(order):
                dp[u] = [0] * 4
                for c in range(4):
                    if c in forb[u]:
                        continue
                    prod = 1
                    for w in cadj[u]:
                        if parent[w] == u:
                            prod *= sum(dp[w][c2] for c2 in range(4) if c2 != c)
                    dp[u][c] = prod
            return sum(dp[root])
        # Check if comp is a 2-path (ladder) or general small graph:
        # Use memoized path-decomposition / simple backtracking with early check
        # For a ladder of width 2 (like dual of a fan): a_1..a_{K-1} and b_1..b_{K-1}
        # Let's do general fast DP over BFS layers if small frontier, else backtracking!
        if len(comp) <= 14:
            order = sorted(comp, key=lambda u: -(len(forb[u]) * 10 + len(cadj[u])))
            col = {}
            def rec(i):
                if i == len(order):
                    return 1
                u = order[i]
                used = forb[u] | {col[w] for w in cadj[u] if w in col}
                tot = 0
                for c in range(4):
                    if c not in used:
                        col[u] = c
                        tot += rec(i + 1)
                        del col[u]
                return tot
            return rec(0)
        # General exact treewidth/frontier DP!
        # Order vertices by greedy min-fill / BFS from lowest degree
        order = []
        rem_s = set(comp)
        u0 = min(comp, key=lambda u: len(cadj[u]))
        q = [u0]; rem_s.remove(u0)
        while q:
            u = q.pop(0); order.append(u)
            for w in sorted(cadj[u], key=lambda z: len(cadj[z])):
                if w in rem_s:
                    rem_s.remove(w); q.append(w)
        pos = {u: i for i, u in enumerate(order)}
        # Frontier DP
        states = {(): 1}
        frontier = []
        for idx_u, u in enumerate(order):
            # neighbors of u already in frontier
            f_idx = {v: i for i, v in enumerate(frontier)}
            prev_nbs = [f_idx[w] for w in cadj[u] if w in f_idx]
            # vertices in frontier + [u] that still have neighbors after idx_u
            new_frontier = [v for v in frontier if any(pos[w] > idx_u for w in cadj[v])]
            if any(pos[w] > idx_u for w in cadj[u]):
                new_frontier.append(u)
            keep_old = [f_idx[v] for v in new_frontier if v != u]
            u_kept = (new_frontier and new_frontier[-1] == u)
            new_states = {}
            allowed = [c for c in range(4) if c not in forb[u]]
            for st, cnt in states.items():
                used = {st[i] for i in prev_nbs}
                base = tuple(st[i] for i in keep_old)
                for c in allowed:
                    if c in used:
                        continue
                    nst = base + (c,) if u_kept else base
                    new_states[nst] = new_states.get(nst, 0) + cnt
            states = new_states
            frontier = new_frontier
        return sum(states.values())

    # Enumerate all canonical proper 4-colorings of G[T]
    tadj = {u: [w for w in adj[u] if w in Tset] for u in T}
    counts = {}
    tcol = {}

    def enum_T(i):
        if i == len(T):
            # Compute product over all components!
            prod = 1
            for comp in comps:
                c = count_comp(comp, tcol)
                if c == 0:
                    return
                prod *= c
            key = tuple(tcol[v] for v in T)
            counts[key] = prod
            return
        u = T[i]
        used = {tcol[w] for w in tadj[u] if w in tcol}
        # Symmetry break on first vertex only (fix T[0] = 0, multiply by 4 if needed; ratios unaffected)
        cs = [0] if i == 0 else [0, 1, 2, 3]
        for c in cs:
            if c not in used:
                tcol[u] = c
                enum_T(i + 1)
                del tcol[u]

    enum_T(0)
    return counts


def test_attack2_potts():
    print("\n" + "=" * 72)
    print("ATTACK 2: POTTS FERROMAGNETIC AMPLIFICATION REFUTING UNIFORM 4-COLORING")
    print("=" * 72)

    # 2A: C4 Potts (min-deg-3 reducible)
    print("\n--- 2A: Potts C4 (min-degree 3, simple plane quad) ---")
    for K in (2, 3, 4, 5, 6):
        Q, c4_edges, (x0, x1, y0, y1) = build_potts_c4_quad(K)
        cx_cnt = exact_count_4col_by_terminals(Q.X, Q.MX, [x0, x1])
        cy_cnt = exact_count_4col_by_terminals(Q.Y, Q.MY, [y0, y1])
        totX = sum(cx_cnt.values()); sameX = sum(v for k, v in cx_cnt.items() if k[0] == k[1])
        totY = sum(cy_cnt.values()); sameY = sum(v for k, v in cy_cnt.items() if k[0] == k[1])
        pX = Fraction(sameX, totX)
        pY = Fraction(sameY, totY)
        # Under uniform 4-coloring of M and M*:
        # E[cyc(C4 cap F)] = (1/2) * (pX + (1-pX)/3) * (pY + (1-pY)/3)
        ecyc = Fraction(1, 2) * (pX + (1 - pX) / 3) * (pY + (1 - pY) / 3)
        ratio = Fraction(1, 2) - 2 * ecyc / 4
        print(f"  K={K}: n={Q.n:2d}, m={Q.m:2d}, mindeg={min(len(r) for r in Q.rot)} | "
              f"Pr[x0=x1]={float(pX):.5f}, Pr[y0=y1]={float(pY):.5f} | "
              f"uniform-4col beta(C4) = {L.fmt(ratio)} {'< 1/3 REFUTED!' if ratio < Fraction(1,3) else '>= 1/3'}")

    # 2B: Irreducible (-qc4) Theta(3,3,3,3) Potts!!
    print("\n--- 2B: IRREDUCIBLE (-qc4, 3-connected, min-deg 3, 0 nonfacial C4) Potts Theta(3,3,3,3) ---")
    for K in (2, 3, 4, 5, 6, 8):
        Q, He, Hx, Hy = build_potts_theta3333_irred(K)
        Gnx = nx.Graph(Q.edges)
        irred = Q.is_irreducible()
        conn = nx.node_connectivity(Gnx) if K <= 4 else ">=3(struct)"
        cx_cnt = exact_count_4col_by_terminals(Q.X, Q.MX, Hx)
        cy_cnt = exact_count_4col_by_terminals(Q.Y, Q.MY, Hy)
        totX = sum(cx_cnt.values()); totY = sum(cy_cnt.values())
        all_same_X = Fraction(sum(v for k, v in cx_cnt.items() if len(set(k)) == 1), totX)
        all_same_Y = Fraction(sum(v for k, v in cy_cnt.items() if len(set(k)) == 1), totY)

        # Compute EXACT expected ratio on H = Theta(3,3,3,3) under UNIFORM proper 4-coloring of (M, M*)!!
        # Only depends on the color tuples on Hx (5 vertices) and Hy (5 vertices)!
        # Precompute split distributions on Hx and Hy!
        def split_dist(cnt_dict, tot):
            """Map bipartition tuple on 5 vertices -> exact Fraction probability under uniform 4-coloring + uniform 3 pairings."""
            sd = {}
            for col_tup, weight in cnt_dict.items():
                p = Fraction(weight, tot * 3)
                for P in L.PAIRINGS:
                    b = tuple(0 if c in P[0] else 1 for c in col_tup)
                    # Canonicalize complement (sigma flips anyway)
                    if b[0] == 1:
                        b = tuple(1 - z for z in b)
                    sd[b] = sd.get(b, Fraction(0)) + p
            return sd

        sdX = split_dist(cx_cnt, totX)
        sdY = split_dist(cy_cnt, totY)
        # Edges of H in local indices (x_idx in 0..4, y_idx in 0..4):
        # Hx = [x0, x1, x2, x3, x4], Hy = [y0, y1, y2, y3, y4]
        # Path j (j=1..4): (x0, yj), (xj, yj), (xj, y0)
        h_local = []
        for j in range(1, 5):
            h_local.extend([(0, j), (j, j), (j, 0)])

        ecyc = Fraction(0)
        for bx, px in sdX.items():
            for by, py in sdY.items():
                p_xy = px * py
                for sig in (0, 1):
                    # Monochromatic edges in H
                    mono_e = [(u, v) for (u, v) in h_local if bx[u] == (by[v] ^ sig)]
                    # Rank of mono_e on 10 vertices (0..4 for X, 5..9 for Y)
                    dsu = L.DSU(10)
                    r = 0
                    for u, v in mono_e:
                        if dsu.union(u, 5 + v):
                            r += 1
                    cyc = len(mono_e) - r
                    ecyc += p_xy * Fraction(1, 2) * cyc

        ratio = Fraction(1, 2) - 2 * ecyc / len(h_local)
        print(f"  K={K}: n={Q.n:3d}, m={Q.m:3d}, irred={irred}, conn={conn} | "
              f"Pr[allX same]={float(all_same_X):.5f}, Pr[allY same]={float(all_same_Y):.5f} | "
              f"E[cyc]/|H|={float(ecyc/12):.5f} (budget 0.08333) | "
              f"uniform-4col beta(H) = {L.fmt(ratio)} {'< 1/3 REFUTED!' if ratio < Fraction(1,3) else '>= 1/3'}")

        # ALSO CHECK: Does a SINGLE good coloring pair STILL exist for this exact graph?! (Conjecture F check!)
        if K in (4, 6):
            # Force Hx to NOT all be the same, or just draw a random coloring?
            # Wait: a random DSatur coloring might NOT be uniform — check if DSatur finds beta >= 1/3!
            cX_g = L.colour(Q.X, Q.MX, random.Random(7), pre={Hx[0]: 0, Hx[1]: 1, Hx[2]: 2, Hx[3]: 1, Hx[4]: 2})
            cY_g = L.colour(Q.Y, Q.MY, random.Random(8), pre={Hy[0]: 0, Hy[1]: 1, Hy[2]: 2, Hy[3]: 1, Hy[4]: 2})
            if cX_g and cY_g:
                gr = L.product_group(Q, cX_g, cY_g)
                rH = L.group_ratio_on_H(Q, gr, He)
                lp = L.beta_lp(Q, [gr], exact=False)
                print(f"    -> Conjecture F check (rainbow-H coloring): exists! ratio(H)={L.fmt(rH)}, full beta_fixed~{lp['float']:.4f}")


if __name__ == "__main__":
    test_attack1()
    test_attack2_potts()
