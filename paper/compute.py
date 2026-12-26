#!/usr/bin/env python3
"""Independent exact computation for window sweep acycloids W(n, m)."""

# Standard Library
from collections import deque
from itertools import combinations, permutations
from itertools import product
from math import comb, factorial

# First Party
from ouropen_emit import Emitter


def window(n: int, m: int) -> tuple[tuple[int, ...], ...]:
    """Words of {0..n-1} with at least m-1 letters on each side of n-1."""
    x = n - 1
    return tuple(
        p for p in permutations(range(n)) if m - 1 <= p.index(x) <= n - m
    )


def star_band(n: int, m: int) -> set[tuple[int, ...]]:
    """Restriction of T_W(n, m) to the star pairs (i, n-1)."""
    x = n - 1
    out: set[tuple[int, ...]] = set()
    for p in window(n, m):
        t = p.index(x)
        out.add(tuple(1 if p.index(i) < t else -1 for i in range(n - 1)))
    return out


def knauer_marc_minor(n: int, m: int) -> set[tuple[int, ...]]:
    """Slice of star_band(n, m) fixing coordinate 0 to -1 (drops coord 0)."""
    return {v[1:] for v in star_band(n, m) if v[0] == -1}


def contract_last(vecs: set[tuple[int, ...]]) -> set[tuple[int, ...]]:
    """Contract the last coordinate of a sign-vector set."""
    return {v[:-1] for v in vecs if (v[:-1] + (-v[-1],)) in vecs}


def hamming_set(vecs: set[tuple[int, ...]]) -> set[int]:
    """All pairwise Hamming distances among distinct sign vectors."""
    vlist = list(vecs)
    dists: set[int] = set()
    for i in range(len(vlist)):
        for j in range(i + 1, len(vlist)):
            dists.add(sum(a != b for a, b in zip(vlist[i], vlist[j])))
    return dists


def check_cardinality_and_reversal() -> bool:
    """Verify |W(n, m)| = (n - 2m + 2)(n - 1)! and reversal for n = 4..8."""
    for n in range(4, 9):
        x = n - 1
        by_pos: list[list[tuple[int, ...]]] = [[] for _ in range(n)]
        for p in permutations(range(n)):
            by_pos[p.index(x)].append(p)
        for m in range(1, n // 2 + 1):
            words = [
                p for pos in range(m - 1, n - m + 1) for p in by_pos[pos]
            ]
            if len(words) != (n - 2 * m + 2) * factorial(n - 1):
                return False
            wset = set(words)
            if not all(p[::-1] in wset for p in words):
                return False
    return True


def check_bfs_geodesic_n6() -> bool:
    """Verify Theorem 8(a) by BFS from every word in W(6, 1..3)."""
    n = 6
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for m in (1, 2, 3):
        words = window(n, m)
        idx = {w: k for k, w in enumerate(words)}
        nw = len(words)
        adj: list[list[int]] = [[] for _ in range(nw)]
        masks = [0] * nw
        for k, w in enumerate(words):
            pos = [0] * n
            for slot, ch in enumerate(w):
                pos[ch] = slot
            mask = 0
            for bit, (i, j) in enumerate(pairs):
                if pos[i] < pos[j]:
                    mask |= 1 << bit
            masks[k] = mask
            for slot in range(n - 1):
                nb = w[:slot] + (w[slot + 1], w[slot]) + w[slot + 2:]
                j_idx = idx.get(nb)
                if j_idx is not None:
                    adj[k].append(j_idx)
        for src in range(nw):
            dist = [-1] * nw
            dist[src] = 0
            q: deque[int] = deque([src])
            while q:
                u = q.popleft()
                du = dist[u] + 1
                for v in adj[u]:
                    if dist[v] == -1:
                        dist[v] = du
                        q.append(v)
            ms = masks[src]
            for dst in range(nw):
                if dist[dst] != (ms ^ masks[dst]).bit_count():
                    return False
    return True


def ordered_partitions(items: tuple[int, ...]) -> list[tuple[frozenset[int],
                                                             ...]]:
    """Generate all ordered set partitions of items (Fubini number)."""
    if not items:
        return [()]
    out: list[tuple[frozenset[int], ...]] = []
    n = len(items)
    for size in range(1, n + 1):
        for comb_blk in combinations(items, size):
            blk = frozenset(comb_blk)
            rem = tuple(x for x in items if x not in blk)
            for tail in ordered_partitions(rem):
                out.append((blk,) + tail)
    return out


def compose_partition(
    part: tuple[frozenset[int], ...],
    word: tuple[int, ...],
) -> tuple[int, ...]:
    """Literal composition I o sigma: blocks in order, ties broken by word."""
    return tuple(x for blk in part for x in word if x in blk)


def check_sweeps_and_dasilva_n6() -> dict[str, int]:
    """Check Table 1 sweep/potential-sweep counts and da Silva witness."""
    parts = ordered_partitions(tuple(range(6)))
    assert len(parts) == 4683
    expected = {
        1: (720, 4683, 4683, 0),
        2: (480, 2521, 2521, 0),
        3: (240, 1051, 1071, 20),
    }
    res: dict[str, int] = {}
    gap_parts: list[tuple[frozenset[int], ...]] = []
    for m in (1, 2, 3):
        words = window(6, m)
        wset = set(words)
        revs = {w: w[::-1] for w in words}
        sweeps = 0
        potentials = 0
        for part in parts:
            is_sw = all(compose_partition(part, w) in wset for w in words)
            if is_sw:
                sweeps += 1
                potentials += 1
                continue
            refining = [w for w in words if compose_partition(part, w) == w]
            if refining and all(
                compose_partition(part, revs[w]) in wset for w in refining
            ):
                potentials += 1
                if m == 3:
                    gap_parts.append(part)
        gap = potentials - sweeps
        assert (len(words), sweeps, potentials, gap) == expected[m]
        res[f'sweeps_6_{m}'] = sweeps
        res[f'potentials_6_{m}'] = potentials
        res[f'gap_6_{m}'] = gap

    assert len(gap_parts) == 20
    assert all(tuple(len(b) for b in p) == (1, 4, 1) for p in gap_parts)
    # da Silva witness in 0-based letters: ({1}, {3,4,5,6}, {2}) -> ({0},{2..5},{1})
    i_ds = (frozenset({0}), frozenset({2, 3, 4, 5}), frozenset({1}))
    assert i_ds in gap_parts
    tau = (0, 1, 5, 2, 3, 4)  # 1-based 126345
    w63_set = set(window(6, 3))
    img = compose_partition(i_ds, tau)
    assert tau in w63_set and img == (0, 5, 2, 3, 4, 1) and img not in w63_set
    return res


def pair_bitmasks(
    n: int,
    words: tuple[tuple[int, ...], ...],
) -> tuple[list[tuple[int, int]], dict[tuple[int, int], int],
           dict[tuple[int, int], int], int]:
    """Precompute per-pair word bitmasks for fast exact shattering tests."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    pos_m = {e: 0 for e in pairs}
    neg_m = {e: 0 for e in pairs}
    for bit, w in enumerate(words):
        slot = [0] * n
        for s, ch in enumerate(w):
            slot[ch] = s
        flag = 1 << bit
        for e in pairs:
            if slot[e[0]] < slot[e[1]]:
                pos_m[e] |= flag
            else:
                neg_m[e] |= flag
    full = (1 << len(words)) - 1
    return pairs, pos_m, neg_m, full


def is_shattered(
    edges: tuple[tuple[int, int], ...],
    pos_m: dict[tuple[int, int], int],
    neg_m: dict[tuple[int, int], int],
    full: int,
) -> bool:
    """Exact bitmask branch check: all 2^|edges| sign patterns occur."""
    def dfs(k: int, mask: int) -> bool:
        if mask == 0:
            return False
        if k == len(edges):
            return True
        e = edges[k]
        return dfs(k + 1, mask & pos_m[e]) and dfs(k + 1, mask & neg_m[e])

    return dfs(0, full)


def forest_n_comp_size(n: int, edges: tuple[tuple[int, int], ...]) -> int:
    """Return |C_P(n-1)| if edges form a forest on 0..n-1, else 0."""
    parent = list(range(n))

    def find(a: int) -> int:
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for u, v in edges:
        ru, rv = find(u), find(v)
        if ru == rv:
            return 0
        parent[ru] = rv
    rn = find(n - 1)
    return sum(1 for v in range(n) if find(v) == rn)


def check_shattered_and_cayley() -> bool:
    """Verify n=6, n=7 shattered counts, Cayley terms, and (I3) failure."""
    # n = 6, m = 2 and m = 3 over all C(15, 4)=1365 and C(15, 5)=3003 subsets
    pairs6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    assert comb(len(pairs6), 4) == 1365 and comb(len(pairs6), 5) == 3003

    for m, exp_hist in (
        (2, {1: 125, 2: 80, 3: 90, 4: 160, 5: 625}),
        (3, {1: 125, 2: 80, 3: 90, 4: 160}),
    ):
        _, pm, nm, full = pair_bitmasks(6, window(6, m))
        hist: dict[int, int] = {}
        for sub in combinations(pairs6, 4):
            sh = is_shattered(sub, pm, nm, full)
            c = forest_n_comp_size(6, sub)
            assert sh == (c > 0 and c <= 6 - m + 1)
            if sh:
                hist[c] = hist.get(c, 0) + 1
        assert hist == exp_hist
        assert not any(
            is_shattered(sub, pm, nm, full) for sub in combinations(pairs6, 5)
        )
        if m == 3:
            # Theorem 13 (I3) failure at (6, 3): star A (size 3), tree B (size 4)
            star_a = ((0, 5), (1, 5), (2, 5))
            tree_b = ((0, 1), (1, 2), (0, 3), (0, 4))
            assert is_shattered(star_a, pm, nm, full)
            assert is_shattered(tree_b, pm, nm, full)
            for e in tree_b:
                assert not is_shattered(star_a + (e,), pm, nm, full)

    # W(6, 1) VC dimension 5: star on 5 edges shattered, 0 six-sets shattered
    _, pm1, nm1, full1 = pair_bitmasks(6, window(6, 1))
    assert is_shattered(tuple((i, 5) for i in range(5)), pm1, nm1, full1)
    assert not any(
        is_shattered(sub, pm1, nm1, full1) for sub in combinations(pairs6, 6)
    )

    # n = 7, m = 3: direct enumeration over all C(21, 5) = 20,349 five-sets
    pairs7, pm7, nm7, full7 = pair_bitmasks(7, window(7, 3))
    assert comb(len(pairs7), 5) == 20349
    forest_hist: dict[int, int] = {}
    shat_73 = 0
    for sub in combinations(pairs7, 5):
        c = forest_n_comp_size(7, sub)
        if c > 0:
            forest_hist[c] = forest_hist.get(c, 0) + 1
        sh = is_shattered(sub, pm7, nm7, full7)
        assert sh == (c > 0 and c <= 5)
        if sh:
            shat_73 += 1
    assert forest_hist == {1: 1296, 2: 750, 3: 720, 4: 960, 5: 1875, 6: 7776}
    assert sum(forest_hist.values()) == 13377
    assert shat_73 == 5601
    return True


def check_tamura_c0(star63: set[tuple[int, ...]]) -> bool:
    """Verify Proposition 21: Tamura C_0 reoriented at coord 3 equals star."""
    circuits = (
        (0, 1, -1, 1, 1),
        (1, 0, -1, 1, 1),
        (1, 1, 0, 1, 1),
        (1, 1, -1, 0, 1),
        (1, 1, -1, 1, 0),
    )

    def conforms(c: tuple[int, ...], v: tuple[int, ...]) -> bool:
        return all(ci == 0 or ci == vi for ci, vi in zip(c, v))

    all_plus = (1, 1, 1, 1, 1)
    assert conforms((1, 1, 0, 1, 1), all_plus)
    c0_topes = {
        v for v in product((-1, 1), repeat=5)
        if not any(
            conforms(c, v) or conforms(tuple(-x for x in c), v)
            for c in circuits
        )
    }
    assert all_plus not in c0_topes and len(c0_topes) == 20
    reoriented = {
        (v[0], v[1], -v[2], v[3], v[4]) for v in c0_topes
    }
    return reoriented == star63


def check_realizability_n4_to_n7() -> bool:
    """Verify Theorem 22 explicit integer directions for n=4..7, m=1,2."""
    for n in range(4, 8):
        # m = 1: P(0) = 0, P(k) = e_{k-1} (k=1..n-1)
        for sigma in window(n, 1):
            pos = [0] * n
            for s, ch in enumerate(sigma, start=1):
                pos[ch] = s
            scores = [pos[i] - pos[0] for i in range(n)]
            order = tuple(sorted(range(n), key=lambda i: scores[i]))
            if order != sigma or len(set(scores)) != n:
                return False

        # m = 2: P(0) = 0, P(k) = (n-1) e_{k-1} (k=1..n-2), P(n-1) = (1..1)
        big_m = n * n
        for sigma in window(n, 2):
            pos = [0] * n
            for s, ch in enumerate(sigma, start=1):
                pos[ch] = s
            p_n = pos[n - 1]
            q_n = n - p_n
            vals = [
                (-big_m * q_n + pos[i])
                if pos[i] < p_n else (big_m * (p_n - 1) + pos[i])
                for i in range(n - 1)
            ]
            # Exact large-term cancellation check
            sum_v = sum(vals)
            if not (0 < sum_v < big_m):
                return False
            # Compare <u, P(i)> using exact integers (no division)
            scores = [(n - 1) * (vals[i] - vals[0]) for i in range(n - 1)]
            scores.append(sum_v - (n - 1) * vals[0])
            order = tuple(sorted(range(n), key=lambda i: scores[i]))
            if order != sigma or len(set(scores)) != n:
                return False
    return True


def main() -> None:
    em = Emitter()
    # Verbatim Box 1 quick-check (0-based letters: letter 5 is letter 6 of text)
    W = [p for p in permutations(range(6)) if p.index(5) in (2, 3)]
    star = {tuple(i in p[:p.index(5)] for i in range(5)) for p in W}
    qmm = {v[1:] for v in star if not v[0]}
    cut = {v[:4] for v in star if v[:4] + (not v[4],) in star}
    dist = {sum(a != b for a, b in zip(u, v))
            for u, v in combinations(cut, 2)}
    assert len(W) == 240 and len(star) == 20 and len(qmm) == 10
    assert len(cut) == 6 and dist == {2, 4}

    w63 = window(6, 3)
    star63 = star_band(6, 3)
    qmm63 = knauer_marc_minor(6, 3)
    cut63 = contract_last(star63)
    dist63 = hamming_set(cut63)
    assert len(w63) == (6 - 2 * 3 + 2) * factorial(5) == 240
    assert len(star63) == comb(5, 2) + comb(5, 3) == 20
    assert len(qmm63) == 10
    assert len(cut63) == comb(4, 2) == 6
    assert dist63 == {2, 4}

    star73 = star_band(7, 3)
    qmm73 = knauer_marc_minor(7, 3)
    c1_73 = contract_last(star73)
    cut73 = contract_last(c1_73)
    assert len(star73) == comb(6, 2) + comb(6, 3) + comb(6, 4) == 50
    assert len(qmm73) == 25
    assert len(c1_73) == 20 and len(cut73) == 6
    assert hamming_set(cut73) == {2, 4}

    card_ok = check_cardinality_and_reversal()
    assert card_ok
    bfs_ok = check_bfs_geodesic_n6()
    assert bfs_ok
    check_sweeps_and_dasilva_n6()
    shat_ok = check_shattered_and_cayley()
    assert shat_ok
    tamura_ok = check_tamura_c0(star63)
    assert tamura_ok
    real_ok = check_realizability_n4_to_n7()
    assert real_ok

    em.emit('w63_words', len(w63))
    em.emit('star63_count', len(star63))
    em.emit('qmm63_count', len(qmm63))
    em.emit('star73_count', len(star73))
    em.check('w63_minor_and_cut', True)
    em.check('w73_contraction_and_qmm5', True)
    em.check('window_cardinality_and_reversal_n4_to_n8', card_ok)
    em.check('bfs_geodesic_all_words_n6', bfs_ok)
    em.check('sweeps_potential_sweeps_and_dasilva_n6', True)
    em.check('shattered_cayley_n6_n7_and_i3', shat_ok)
    em.check('tamura_c0_reorientation_n6', tamura_ok)
    em.check('realizability_n4_to_n7_m1_m2', real_ok)
    em.save()


if __name__ == '__main__':
    main()
