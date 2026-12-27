"""Finite tests of the reserve repair in Section 7.  The pseudorandom generator has a fixed
seed, so every run tests the same cases.

Small-scale structural and modified-threshold stress tests of deterministic
open-clique reserve repair (Phases 1 & 2), invariant checks, operation/deficit
accounting, and exact recovery of the initial block set upon undoing operations.
Run with: python3 -B -W error verify_open_clique_repair.py
"""
import math
import random


def pg_sts(k):
    """Projective Steiner triple system PG(k-1, 2) of order n = 2^k - 1 on {0, ..., n-1}."""
    n = (1 << k) - 1
    blocks = []
    for a in range(1, n + 1):
        for b in range(a + 1, n + 1):
            c = a ^ b
            if c > b:
                blocks.append((a - 1, b - 1, c - 1))
    assert len(blocks) == n * (n - 1) // 6
    return n, blocks


class PartialSTS:
    """Mutable partial Steiner triple system with fast link-matching and leave lookup."""

    def __init__(self, n, blocks):
        self.n = n
        self.blocks = set()
        # pair_third[u][v] = w iff {u, v, w} is a block, else -1
        self.third = [[-1] * n for _ in range(n)]
        self.leave = [set(range(n)) - {u} for u in range(n)]
        for a, b, c in blocks:
            self.add_block(a, b, c)

    def add_block(self, a, b, c):
        t = tuple(sorted((a, b, c)))
        assert t not in self.blocks
        assert b in self.leave[a] and c in self.leave[a] and c in self.leave[b]
        self.blocks.add(t)
        self.third[a][b] = self.third[b][a] = c
        self.third[a][c] = self.third[c][a] = b
        self.third[b][c] = self.third[c][b] = a
        self.leave[a].remove(b)
        self.leave[a].remove(c)
        self.leave[b].remove(a)
        self.leave[b].remove(c)
        self.leave[c].remove(a)
        self.leave[c].remove(b)

    def remove_block(self, a, b, c):
        t = tuple(sorted((a, b, c)))
        assert t in self.blocks
        self.blocks.remove(t)
        self.third[a][b] = self.third[b][a] = -1
        self.third[a][c] = self.third[c][a] = -1
        self.third[b][c] = self.third[c][b] = -1
        self.leave[a].add(b)
        self.leave[a].add(c)
        self.leave[b].add(a)
        self.leave[b].add(c)
        self.leave[c].add(a)
        self.leave[c].add(b)

    def link_path_from(self, a, b, start):
        """Follow the alternating path in (link(a) U link(b)) minus {abx} starting at `start`."""
        assert a != b and start not in (a, b)
        # Verify start is an endpoint: uncovered at exactly one of a, b
        in_a = start in self.leave[a]
        in_b = start in self.leave[b]
        assert in_a != in_b
        # If uncovered at a, first step uses link(b); if uncovered at b, first step uses link(a)
        use_a = in_b
        cur = start
        path = [cur]
        while True:
            nxt = self.third[a][cur] if use_a else self.third[b][cur]
            if nxt == -1 or nxt == (b if use_a else a):
                break
            path.append(nxt)
            cur = nxt
            use_a = not use_a
        return path

    def switch_path(self, a, b, start):
        """Execute the elementary two-anchor link switch on the path starting at `start`."""
        path = self.link_path_from(a, b, start)
        assert len(path) >= 2
        # Determine which anchor owns the first edge
        use_a = start not in self.leave[a]
        old_blocks = []
        new_blocks = []
        for idx in range(len(path) - 1):
            u, v = path[idx], path[idx + 1]
            if use_a:
                old_blocks.append((a, u, v))
                new_blocks.append((b, u, v))
            else:
                old_blocks.append((b, u, v))
                new_blocks.append((a, u, v))
            use_a = not use_a
        for blk in old_blocks:
            self.remove_block(*blk)
        for blk in new_blocks:
            self.add_block(*blk)
        return path[-1]

    def verify_integrity(self):
        """Recompute leave from scratch from self.blocks and check exact consistency."""
        seen_pairs = set()
        recomp = [set(range(self.n)) - {u} for u in range(self.n)]
        for a, b, c in self.blocks:
            assert 0 <= a < b < c < self.n
            for u, v in ((a, b), (a, c), (b, c)):
                assert (u, v) not in seen_pairs
                assert self.third[u][v] == self.third[v][u] == a + b + c - u - v
                seen_pairs.add((u, v))
                recomp[u].remove(v)
                recomp[v].remove(u)
        assert recomp == self.leave
        assert all(self.third[u][v] == -1 for u in range(self.n) for v in recomp[u])


def open_clique_repair(sys_obj, O_set, R_set, T_set, cap_s):
    """Run Phases 1 and 2 of the open-clique repair lemma, recording reversible operations."""
    H = len(R_set)
    R_list = sorted(R_set)
    T_list = sorted(T_set)
    O_list = sorted(O_set)
    R_minus_T = R_set - T_set

    def deficit(x):
        return (H - 1) - len(sys_obj.leave[x] & R_set)

    def cross_deg(x):
        return len(sys_obj.leave[x] & O_set)

    ops = []
    retired = set()
    correction_count = 0

    m = sum(len(sys_obj.leave[u] & O_set) for u in O_list) // 2 + sum(map(cross_deg, R_list))
    assert all(deficit(r) == 0 for r in R_list)
    assert all(cross_deg(t) == 0 for t in T_list)

    def check_prefix():
        assert len(ops) <= 30 * m
        assert sum(map(deficit, R_list)) <= 22 * m

    def do_switch(a, b, p):
        q = sys_obj.switch_path(a, b, p)
        ops.append(("S", a, b, p))
        check_prefix()
        return q

    def do_insert(a, b, c):
        sys_obj.add_block(a, b, c)
        ops.append(("I", a, b, c))
        check_prefix()

    def clean_T_vertex(a, v):
        # Move cross edge a-v (a in T, v in O) out of T using a clean unretired helper t in T
        if a in retired:
            return
        if deficit(a) > 10 * cap_s:
            retired.add(a)
            return
        t = next(
            x for x in T_list
            if x != a and x not in retired and cross_deg(x) == 0 and deficit(x) <= cap_s
        )
        P = (R_minus_T & sys_obj.leave[t] & sys_obj.leave[a]) - sys_obj.leave[v]
        # Find a path with both endpoints in P
        chosen = None
        for p in sorted(P):
            path = sys_obj.link_path_from(v, t, p)
            if path[-1] in P:
                chosen = (p, path[-1])
                break
        assert chosen is not None, "Majority pairing failed in Phase 1 cleaning"
        p, q = chosen
        do_switch(v, t, p)
        do_insert(v, a, p)
        if deficit(a) > 10 * cap_s:
            retired.add(a)
        if deficit(t) > 10 * cap_s:
            retired.add(t)

    # --- Phase 1: eliminate all ordinary-ordinary leave edges ---
    while True:
        ord_edge = None
        for u in O_list:
            nb_O = sys_obj.leave[u] & O_set
            if nb_O:
                ord_edge = (u, min(nb_O))
                break
        if ord_edge is None:
            break
        u, v = ord_edge
        z = next(
            x for x in T_list
            if x not in retired and cross_deg(x) == 0 and deficit(x) <= cap_s
        )
        w = do_switch(u, z, v)
        if deficit(z) > 10 * cap_s:
            retired.add(z)
        if w in T_set and deficit(w) > 10 * cap_s:
            retired.add(w)
        # Clean any newly created cross edges on unretired T vertices
        for a_cand in (z, w):
            if a_cand in T_set and a_cand not in retired:
                for v_end in sorted(sys_obj.leave[a_cand] & O_set):
                    clean_T_vertex(a_cand, v_end)

    # Verify Phase 1 postcondition: zero ordinary-ordinary leave edges
    for u in O_list:
        assert not (sys_obj.leave[u] & O_set)

    # --- Phase 2: enforce deficit <= 10*cap_s and eliminate all cross edges ---
    def enforce_deficits():
        nonlocal correction_count
        while True:
            high = [r for r in R_list if deficit(r) > 10 * cap_s]
            if not high:
                break
            r = high[0]
            t = next(x for x in R_list if x != r and deficit(x) + cross_deg(x) <= cap_s)
            P = (sys_obj.leave[t] & R_set) - (sys_obj.leave[r] | {r})
            chosen = None
            for p in sorted(P):
                q = sys_obj.link_path_from(r, t, p)[-1]
                # Good if q in P OR q is an exclusive ordinary neighbor of r
                if q in P or (q in O_set and q in sys_obj.leave[r] and q not in sys_obj.leave[t]):
                    chosen = p
                    break
            assert chosen is not None, "Deficit reduction switch failed"
            before = sum(max(0, deficit(x) - 10 * cap_s) for x in R_list)
            do_switch(r, t, chosen)
            assert sum(max(0, deficit(x) - 10 * cap_s) for x in R_list) < before
            correction_count += 1

    enforce_deficits()
    while True:
        v_cand = None
        for v in O_list:
            if sys_obj.leave[v]:
                v_cand = v
                break
        if v_cand is None:
            break
        v = v_cand
        nb = sorted(sys_obj.leave[v])
        assert len(nb) >= 2 and len(nb) % 2 == 0
        a, b = nb[0], nb[1]
        t = next(
            x for x in R_list
            if x not in (a, b) and deficit(x) + cross_deg(x) <= cap_s
        )
        P = (R_set & sys_obj.leave[t] & sys_obj.leave[a] & sys_obj.leave[b]) - sys_obj.leave[v]
        chosen = None
        for p in sorted(P):
            q = sys_obj.link_path_from(v, t, p)[-1]
            if q in P:
                chosen = (p, q)
                break
        assert chosen is not None, "Majority pairing failed in Phase 2 pair elimination"
        p, q = chosen
        do_switch(v, t, p)
        do_insert(v, a, p)
        do_insert(v, b, q)
        enforce_deficits()

    return ops, correction_count


def decode_repair(sys_obj, ops):
    """Invert the recorded operations backwards to recover the exact starting packing."""
    for op in reversed(ops):
        if op[0] == "I":
            _, a, b, c = op
            sys_obj.remove_block(a, b, c)
        else:
            _, a, b, p = op
            sys_obj.switch_path(a, b, p)


def verify_repair_instance(sys_obj, O_set, R_set, T_set, cap_s, label, min_corrections=0):
    """Run repair on a single instance, verify all post-repair invariants, and decode backwards."""
    H = len(R_set)
    start_snapshot = frozenset(sys_obj.blocks)
    m_init = sum(
        1
        for u in range(sys_obj.n)
        for v in sys_obj.leave[u]
        if u < v and not (u in R_set and v in R_set)
    )
    ops, corrs = open_clique_repair(sys_obj, O_set, R_set, T_set, cap_s)
    sys_obj.verify_integrity()

    # Verify all remaining leave edges lie inside R, degrees are even, deficits <= 10*cap_s,
    # total remaining edges divisible by 3, and operations <= 30*m_init.
    rem_edges = 0
    min_deg_R = H
    max_def_R = 0
    for u in range(sys_obj.n):
        if u in O_set:
            assert len(sys_obj.leave[u]) == 0, f"Ordinary vertex {u} still has leave edges"
        else:
            assert sys_obj.leave[u].issubset(R_set)
            deg_u = len(sys_obj.leave[u])
            assert deg_u % 2 == 0
            def_u = (H - 1) - deg_u
            assert def_u <= 10 * cap_s, f"Reserve deficit {def_u} exceeded 10*cap_s = {10*cap_s}"
            max_def_R = max(max_def_R, def_u)
            min_deg_R = min(min_deg_R, deg_u)
            rem_edges += deg_u
    assert rem_edges % 2 == 0
    rem_edges //= 2
    assert rem_edges % 3 == 0
    assert len(ops) <= 30 * m_init
    assert corrs >= min_corrections, f"Expected >= {min_corrections} Phase-2 corrections, got {corrs}"

    # Undo recorded operations and verify exact recovery of the initial block set
    decode_repair(sys_obj, ops)
    sys_obj.verify_integrity()
    assert frozenset(sys_obj.blocks) == start_snapshot

    print(
        f"[PASS] {label} (n={sys_obj.n}, H={H}, m={m_init}, cap_s={cap_s}): "
        f"ops={len(ops)} (ratio {len(ops)/m_init:.2f} <= 30), corrections={corrs}, "
        f"max_def={max_def_R}/{10*cap_s}, min_deg_R={min_deg_R}/{H-1}, rem_edges={rem_edges} (div by 3)."
    )


def run_repair_tests():
    rng = random.Random(20260030)
    # 1. Small-scale structural and modified-threshold tests on PG(k-1, 2) for k = 6, 7, 8 (n = 63, 127, 255).
    # These finite instances lie below Lemma 7.1's asymptotic H_0 threshold; k = 7, 8 override cap_s.
    # In PG(k-1, 2), vertices {0, ..., 2^(k-1) - 2} form a projective subspace PG(k-2, 2) of size H = 2^(k-1) - 1.
    for k, n_damage, cap_override in [(6, 12, None), (7, 45, 16), (8, 120, 20)]:
        n, all_blocks = pg_sts(k)
        H = (1 << (k - 1)) - 1
        R_set = set(range(H))
        O_set = set(range(H, n))
        init_blocks = [t for t in all_blocks if not set(t).issubset(R_set)]
        T_set = set(range(H // 5))
        damage_pool = [t for t in init_blocks if not (set(t) & T_set)]
        rng.shuffle(damage_pool)
        removed = set(damage_pool[:n_damage])
        start_blocks = [t for t in init_blocks if t not in removed]

        sys_obj = PartialSTS(n, start_blocks)
        sys_obj.verify_integrity()
        m_init = 3 * n_damage
        cap_s = cap_override if cap_override is not None else math.ceil(math.sqrt(m_init + H))
        lbl = "Structural repair" if cap_override is None else "Modified-threshold structural repair"
        verify_repair_instance(sys_obj, O_set, R_set, T_set, cap_s, lbl)

    # 2. Modified-threshold Phase-2 deficit-balancing stress tests on PG(8, 2) (n = 511, H = 255):
    # Delete triples incident to a single reserve point r0 in R \ T with overridden cap_s so that
    # Phase 2 triggers >= 50 genuine deficit-reduction switches while keeping all deficits <= 10*cap_s.
    n, all_blocks = pg_sts(9)
    H = (1 << 8) - 1
    R_set = set(range(H))
    O_set = set(range(H, n))
    init_blocks = [t for t in all_blocks if not set(t).issubset(R_set)]
    T_set = set(range(H // 5))
    r0 = H // 5 + 1
    assert r0 in R_set and r0 not in T_set
    r0_triples = [t for t in init_blocks if r0 in t and not (set(t) & T_set)]
    rng.shuffle(r0_triples)
    # Delete 110 triples through r0 (220 cross edges on r0, 110 ordinary edges; m = 330)
    # with modified threshold cap_s = 12 (10*cap_s = 120), forcing heavy Phase-2 deficit balancing on r0
    # while leaving ample helpers in T_set.
    removed = set(r0_triples[:110])
    start_blocks = [t for t in init_blocks if t not in removed]
    sys_obj = PartialSTS(n, start_blocks)
    sys_obj.verify_integrity()
    verify_repair_instance(
        sys_obj, O_set, R_set, T_set, cap_s=12,
        label="Modified-threshold Phase-2 stress test (110 triples)", min_corrections=50
    )

    # Also test all 128 triples through r0 (256 cross edges on r0; m = 384) with modified threshold
    # cap_s = 14 (10*cap_s = 140), triggering >= 55 Phase-2 deficit corrections.
    removed2 = set(r0_triples[:128])
    start_blocks2 = [t for t in init_blocks if t not in removed2]
    sys_obj2 = PartialSTS(n, start_blocks2)
    sys_obj2.verify_integrity()
    verify_repair_instance(
        sys_obj2, O_set, R_set, T_set, cap_s=14,
        label="Modified-threshold Phase-2 stress test (128 triples)", min_corrections=55
    )


if __name__ == "__main__":
    run_repair_tests()
    print("ALL REPAIR CHECKS PASSED.")
