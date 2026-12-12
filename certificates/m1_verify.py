#!/usr/bin/env python3
"""Stage S1 exact verification & barrier certificates for Pod 20 (Ryser)."""

# Standard Library
import argparse
from fractions import Fraction
import itertools
import json
import math
import sys
from typing import Dict, List, Optional, Sequence, Set, Tuple

# First Party
import charter_check as cc

GridTuple = Tuple[Tuple[int, ...], ...]
Cell = Tuple[int, int]


def count_intercalates(square: Sequence[Sequence[int]]) -> int:
    """Count all 2 x 2 Latin subsquares (intercalates) in square."""
    n = len(square)
    total = 0
    for r1 in range(n):
        row1 = square[r1]
        for r2 in range(r1 + 1, n):
            row2 = square[r2]
            for c1 in range(n):
                a = row1[c1]
                b = row2[c1]
                for c2 in range(c1 + 1, n):
                    if row1[c2] == b and row2[c2] == a:
                        total += 1
    return total


def count_transversals_mitm(square: Sequence[Sequence[int]]) -> int:
    """Count full transversals via exact Meet-in-the-Middle integer DP."""
    cc.validate_latin_square(square)
    n = len(square)
    full = (1 << n) - 1
    mid = n // 2

    fwd: Dict[Tuple[int, int], int] = {(0, 0): 1}
    for r in range(mid):
        row = square[r]
        nxt: Dict[Tuple[int, int], int] = {}
        for (cmask, smask), ways in fwd.items():
            rem = full ^ cmask
            while rem:
                bit = rem & -rem
                rem ^= bit
                c = bit.bit_length() - 1
                sbit = 1 << row[c]
                if not (smask & sbit):
                    key = (cmask | bit, smask | sbit)
                    nxt[key] = nxt.get(key, 0) + ways
        fwd = nxt

    bwd: Dict[Tuple[int, int], int] = {(0, 0): 1}
    for r in range(n - 1, mid - 1, -1):
        row = square[r]
        nxt_b: Dict[Tuple[int, int], int] = {}
        for (cmask, smask), ways in bwd.items():
            rem = full ^ cmask
            while rem:
                bit = rem & -rem
                rem ^= bit
                c = bit.bit_length() - 1
                sbit = 1 << row[c]
                if not (smask & sbit):
                    key = (cmask | bit, smask | sbit)
                    nxt_b[key] = nxt_b.get(key, 0) + ways
        bwd = nxt_b

    total = 0
    for (cmask, smask), w_left in fwd.items():
        w_right = bwd.get((full ^ cmask, full ^ smask), 0)
        if w_right:
            total += w_left * w_right
    return total


# ---------------------------------------------------------------------------
# Prong 1: Exact Z_2 Defect Dichotomy, Frobenius F_21, Extensions, Z_p Radius
# ---------------------------------------------------------------------------


def closed_form_min_z2_defect(n: int) -> int:
    """Return proved closed-form minimum Z_2 Delta-defect for odd order n."""
    if n < 1 or n % 2 == 0:
        raise ValueError('Order n must be an odd integer >= 1')
    if n % 4 == 1:
        return (n + 1) // 2
    return n


def exhaustive_ip_min_z2_defect(n: int) -> Tuple[int, Tuple[int, int, int]]:
    """Compute minimum Z_2 defect over all (a1, b1, c1) with K = 1 mod 2."""
    if n < 1 or n % 2 == 0:
        raise ValueError('Order n must be an odd integer >= 1')
    best_d: Optional[int] = None
    best_abc = (0, 0, 0)
    for a1 in range(n + 1):
        a0 = n - a1
        for b1 in range(n + 1):
            b0 = n - b1
            for c1 in range(n + 1):
                if (a1 + b1 - c1) % 2 == 0:
                    continue
                lo = max(
                    0,
                    a0 * (c1 - b1),
                    b0 * c1 - a1 * b0,
                    (b0 - a1) * c1,
                )
                hi = min(
                    a0 * b0,
                    a0 * c1,
                    b0 * c1,
                    a1 * b1 + (b0 - a1) * c1,
                )
                if lo <= hi:
                    defect = (
                        4 * lo
                        + a0 * b1
                        + a1 * b0
                        + (a1 - a0 - 2 * b0) * c1
                    )
                    if best_d is None or defect < best_d:
                        best_d = defect
                        best_abc = (a1, b1, c1)
    assert best_d is not None
    return best_d, best_abc


def _find_perfect_matching(adj: Sequence[Sequence[int]], n: int) -> List[int]:
    """Find a perfect matching in a regular n x n bipartite graph via DFS."""
    match_col = [-1] * n

    def augment(r: int, seen: List[bool]) -> bool:
        for c in adj[r]:
            if seen[c]:
                continue
            seen[c] = True
            if match_col[c] == -1 or augment(match_col[c], seen):
                match_col[c] = r
                return True
        return False

    for r in range(n):
        if not augment(r, [False] * n):
            raise AssertionError('Failed to find Hall perfect matching')
    row_to_col = [0] * n
    for c, r in enumerate(match_col):
        row_to_col[r] = c
    return row_to_col


def construct_min_z2_defect_witness(
    n: int,
) -> Tuple[cc.Square, List[int], List[int], List[int], int]:
    """Construct an explicit odd-order Latin square realizing D_min^{Z_2}."""
    if n < 1 or n % 2 == 0:
        raise ValueError('Order n must be an odd integer >= 1')
    if n == 1 or n % 4 == 3:
        sq = cc.cyclic_square(n)
        alpha = [0] * n
        beta = [0] * n
        gamma = [1] + [0] * (n - 1)
    else:
        m = (n - 1) // 2
        q = m + 1
        sq = [[-1] * n for _ in range(n)]
        # Place C_0 = {0..m-1} on A_1 x B_1 and off-antidiagonal of A_0 x B_0.
        for u in range(m):
            for v in range(m):
                sq[q + u][q + v] = (u + v) % m
        for i in range(q):
            for j in range(q):
                rem = (i + j) % q
                if rem != 0:
                    sq[i][j] = rem - 1
        # Decompose remaining q-regular bipartite graph into q matchings.
        adj = [
            [c for c in range(n) if sq[r][c] == -1]
            for r in range(n)
        ]
        for sym in range(m, 2 * m + 1):
            matching = _find_perfect_matching(adj, n)
            for r, c in enumerate(matching):
                sq[r][c] = sym
                adj[r].remove(c)
        alpha = [0] * q + [1] * m
        beta = [0] * q + [1] * m
        gamma = [0] * m + [1] * q

    cc.validate_latin_square(sq)
    target = (sum(alpha) + sum(beta) - sum(gamma)) % 2
    if target != 1:
        raise AssertionError('Constructed Z_2 target residue is not 1')
    defects = sum(
        1
        for r in range(n)
        for c in range(n)
        if (alpha[r] + beta[c] - gamma[sq[r][c]]) % 2 != 0
    )
    return sq, alpha, beta, gamma, defects


def frobenius_f21_square() -> Tuple[cc.Square, List[List[int]]]:
    """Build Cayley table of non-abelian F_21 = Z_7 |x Z_3 and 21 mates."""
    elems = [(u, v) for u in range(7) for v in range(3)]
    idx_of = {pair: idx for idx, pair in enumerate(elems)}

    def mul(i: int, j: int) -> int:
        u1, v1 = elems[i]
        u2, v2 = elems[j]
        scale = pow(2, v1, 7)
        return idx_of[((u1 + scale * u2) % 7, (v1 + v2) % 3)]

    sq = [[mul(i, j) for j in range(21)] for i in range(21)]
    cc.validate_latin_square(sq)
    transversals = [[mul(g, a) for g in range(21)] for a in range(21)]
    for col_perm in transversals:
        cc.verify_transversal_witness(sq, col_perm)
    return sq, transversals


def heterogeneous_block_extension(
    outer: Sequence[Sequence[int]],
    blocks: Sequence[Sequence[Sequence[Sequence[int]]]],
) -> cc.Square:
    """Build order-(m*k) heterogeneous extension L_{(i,u),(j,v)}."""
    cc.validate_latin_square(outer)
    m = len(outer)
    k = len(blocks[0][0])
    out = [[0] * (m * k) for _ in range(m * k)]
    for i in range(m):
        for j in range(m):
            blk = blocks[i][j]
            cc.validate_latin_square(blk)
            if len(blk) != k:
                raise ValueError('Inconsistent inner block order')
            sym_base = outer[i][j] * k
            for u in range(k):
                for v in range(k):
                    out[i * k + u][j * k + v] = sym_base + blk[u][v]
    cc.validate_latin_square(out)
    return out


def lift_block_transversals(
    outer: Sequence[Sequence[int]],
    blocks: Sequence[Sequence[Sequence[Sequence[int]]]],
) -> Tuple[int, List[Tuple[int, ...]]]:
    """Programmatically lift all block-aligned transversals and verify."""
    ext = heterogeneous_block_extension(outer, blocks)
    m = len(outer)
    k = len(blocks[0][0])
    outer_trans = cc.enumerate_transversals(outer)
    inner_trans = [
        [[col_p for col_p, _ in cc.enumerate_transversals(blocks[i][j])]
         for j in range(m)]
        for i in range(m)
    ]
    formula_lb = sum(
        math.prod(len(inner_trans[i][col_a[i]]) for i in range(m))
        for col_a, _ in outer_trans
    )
    lifted: List[Tuple[int, ...]] = []
    for col_a, _ in outer_trans:
        choices = [inner_trans[i][col_a[i]] for i in range(m)]
        for tup in itertools.product(*choices):
            perm: List[int] = []
            for i in range(m):
                base_c = col_a[i] * k
                for u in range(k):
                    perm.append(base_c + tup[i][u])
            col_tuple = tuple(perm)
            cc.verify_transversal_witness(ext, col_tuple)
            lifted.append(col_tuple)
    if len(set(lifted)) != formula_lb:
        raise AssertionError('Duplicate or missing lifted block transversals')
    return formula_lb, lifted


def reduced_perturbations_of_zp(
    p: int,
    max_hamming: int,
) -> List[Tuple[int, cc.Square]]:
    """Enumerate reduced order-p squares within max_hamming of Z_p."""
    zp = cc.cyclic_square(p)
    full = (1 << p) - 1
    sq = [[0] * p for _ in range(p)]
    sq[0] = list(range(p))
    for r in range(1, p):
        sq[r][0] = r
    col_used = [1 << c for c in range(p)]
    col_used[0] = full
    hits: List[Tuple[int, cc.Square]] = []

    def fill(r: int, c: int, rused: int, diffs: int) -> None:
        if diffs > max_hamming:
            return
        if r == p:
            if diffs > 0:
                hits.append((diffs, [row[:] for row in sq]))
            return
        if c == p:
            nxt = r + 1
            fill(nxt, 1, (1 << nxt) if nxt < p else 0, diffs)
            return
        avail = full ^ (rused | col_used[c])
        while avail:
            bit = avail & -avail
            avail ^= bit
            s = bit.bit_length() - 1
            nd = diffs + (0 if s == zp[r][c] else 1)
            if nd <= max_hamming:
                sq[r][c] = s
                col_used[c] |= bit
                fill(r, c + 1, rused | bit, nd)
                col_used[c] ^= bit

    fill(1, 1, 1 << 1, 0)
    return hits


def cofactor_00_cs_sign_sum(square: Sequence[Sequence[int]]) -> int:
    """Return signed sum S_cs^{(0,0)}(L) over transversals hitting (0, 0)."""
    total = 0
    for col_perm, sym_perm in cc.enumerate_transversals(square):
        if col_perm[0] == 0:
            total += (
                cc.permutation_sign(col_perm) * cc.permutation_sign(sym_perm)
            )
    return total


def cofactor_rc_cs_matrix(square: Sequence[Sequence[int]]) -> List[List[int]]:
    """Return n x n matrix of cell-pinned signed sums S_cs^{(r,c)}(L)."""
    n = len(square)
    mat = [[0] * n for _ in range(n)]
    for col_perm, sym_perm in cc.enumerate_transversals(square):
        sgn = cc.permutation_sign(col_perm) * cc.permutation_sign(sym_perm)
        for r, c in enumerate(col_perm):
            mat[r][c] += sgn
    return mat


def translate_zp_isotopy(
    square: Sequence[Sequence[int]],
    r_shift: int,
    c_shift: int,
) -> cc.Square:
    """Apply Z_p x Z_p isotopism mapping cell (r_shift, c_shift) to (0, 0)."""
    p = len(square)
    out = [
        [
            (square[(i + r_shift) % p][(j + c_shift) % p] - r_shift - c_shift)
            % p
            for j in range(p)
        ]
        for i in range(p)
    ]
    cc.validate_latin_square(out)
    return out


# ---------------------------------------------------------------------------
# Prong 2: Exact n <= 7 Main/Isotopy Census & Extremal n = 9, 11, 13 Witnesses
# ---------------------------------------------------------------------------


def _derangement_cycle_type(perm: Sequence[int]) -> Tuple[int, ...]:
    n = len(perm)
    vis = [False] * n
    lengths: List[int] = []
    for idx in range(n):
        if not vis[idx]:
            cnt = 0
            cur = idx
            while not vis[cur]:
                vis[cur] = True
                cur = perm[cur]
                cnt += 1
            lengths.append(cnt)
    lengths.sort(reverse=True)
    return tuple(lengths)


def _canonical_derangements(
    n: int,
) -> Tuple[List[Tuple[int, ...]], Dict[Tuple[int, ...], Tuple[int, ...]]]:
    by_type: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
    for perm in itertools.permutations(range(n)):
        if perm[0] != 1 or any(perm[i] == i for i in range(n)):
            continue
        ct = _derangement_cycle_type(perm)
        if ct not in by_type:
            by_type[ct] = perm
    return sorted(by_type.keys(), reverse=True), by_type


def _conjugators_to_target(
    perm: Sequence[int],
    target: Sequence[int],
) -> List[List[int]]:
    n = len(perm)

    def cycles_of(p: Sequence[int]) -> List[List[int]]:
        vis = [False] * n
        cycs: List[List[int]] = []
        for idx in range(n):
            if not vis[idx]:
                cyc: List[int] = []
                cur = idx
                while not vis[cur]:
                    vis[cur] = True
                    cyc.append(cur)
                    cur = p[cur]
                cycs.append(cyc)
        return cycs

    by_p: Dict[int, List[List[int]]] = {}
    by_t: Dict[int, List[List[int]]] = {}
    for cyc in cycles_of(perm):
        by_p.setdefault(len(cyc), []).append(cyc)
    for cyc in cycles_of(target):
        by_t.setdefault(len(cyc), []).append(cyc)

    partial_maps: List[Dict[int, int]] = [{}]
    for length in sorted(by_p.keys()):
        plist = by_p[length]
        tlist = by_t[length]
        k = len(plist)
        next_maps: List[Dict[int, int]] = []
        for perm_cycs in itertools.permutations(tlist):
            for shifts in itertools.product(range(length), repeat=k):
                add_map: Dict[int, int] = {}
                for idx in range(k):
                    src = plist[idx]
                    dst = perm_cycs[idx]
                    sh = shifts[idx]
                    for pos in range(length):
                        add_map[src[pos]] = dst[(pos + sh) % length]
                for pmap in partial_maps:
                    merged = dict(pmap)
                    merged.update(add_map)
                    next_maps.append(merged)
        partial_maps = next_maps
    return [[mp[i] for i in range(n)] for mp in partial_maps]


def _apply_isotopy_from_pair(
    sq: GridTuple,
    r0: int,
    r1: int,
    target_row1: Sequence[int],
) -> List[GridTuple]:
    n = len(sq)
    inv_r0 = [0] * n
    for c, s in enumerate(sq[r0]):
        inv_r0[s] = c
    rel_r1 = [inv_r0[sq[r1][c]] for c in range(n)]
    if _derangement_cycle_type(rel_r1) != _derangement_cycle_type(target_row1):
        return []
    sigs = _conjugators_to_target(rel_r1, target_row1)
    out: List[GridTuple] = []
    other_rows = [r for r in range(n) if r != r0 and r != r1]
    for sig in sigs:
        sym_relabel = [sig[inv_r0[s]] for s in range(n)]
        inv_sig = [0] * n
        for c in range(n):
            inv_sig[sig[c]] = c
        tail = [
            tuple(sym_relabel[sq[r][inv_sig[cn]]] for cn in range(n))
            for r in other_rows
        ]
        tail.sort(key=lambda rt: rt[0])
        out.append((tuple(range(n)), tuple(target_row1)) + tuple(tail))
    return out


def classify_latin_order(
    n: int,
) -> Tuple[List[Tuple[GridTuple, int]], List[Tuple[GridTuple, int, int]]]:
    """Classify all isotopy and main classes of order n with exact Aut size."""
    if n == 1:
        sq: GridTuple = ((0,),)
        return [(sq, 1)], [(sq, 6, 1)]
    ordered_types, rep_by_type = _canonical_derangements(n)
    type_rank = {ct: idx for idx, ct in enumerate(ordered_types)}
    full = (1 << n) - 1

    def gen_with_row1(row1: Sequence[int]) -> List[GridTuple]:
        grid = [[0] * n for _ in range(n)]
        grid[0] = list(range(n))
        grid[1] = list(row1)
        for r in range(2, n):
            grid[r][0] = r
        col_used = [(1 << grid[0][c]) | (1 << grid[1][c]) for c in range(n)]
        col_used[0] = full
        out: List[GridTuple] = []

        def fill(r: int, c: int, rused: int) -> None:
            if r == n:
                out.append(tuple(tuple(row) for row in grid))
                return
            if c == n:
                nxt = r + 1
                fill(nxt, 1, (1 << nxt) if nxt < n else 0)
                return
            avail = full ^ (rused | col_used[c])
            while avail:
                bit = avail & -avail
                avail ^= bit
                s = bit.bit_length() - 1
                grid[r][c] = s
                col_used[c] |= bit
                fill(r, c + 1, rused | bit)
                col_used[c] ^= bit

        if n == 2:
            out.append(tuple(tuple(row) for row in grid))
        else:
            fill(2, 1, 1 << 2)
        return out

    isotopy_classes: List[Tuple[GridTuple, int]] = []
    for rank_idx, ct in enumerate(ordered_types):
        target_r1 = rep_by_type[ct]
        pool = set(gen_with_row1(target_r1))
        while pool:
            sq = next(iter(pool))
            has_better = False
            matching_pairs: List[Tuple[int, int]] = []
            for r0 in range(n):
                inv_r0 = [0] * n
                for c, s in enumerate(sq[r0]):
                    inv_r0[s] = c
                for r1 in range(n):
                    if r1 == r0:
                        continue
                    rel = [inv_r0[sq[r1][c]] for c in range(n)]
                    rrk = type_rank[_derangement_cycle_type(rel)]
                    if rrk < rank_idx:
                        has_better = True
                        break
                    if rrk == rank_idx:
                        matching_pairs.append((r0, r1))
                if has_better:
                    break
            if has_better:
                pool.remove(sq)
                continue
            imgs: List[GridTuple] = []
            for r0, r1 in matching_pairs:
                imgs.extend(_apply_isotopy_from_pair(sq, r0, r1, target_r1))
            aut_iso = sum(1 for im in imgs if im == sq)
            orbit_set = set(imgs)
            if len(imgs) != len(orbit_set) * aut_iso:
                raise AssertionError('Isotopy orbit-stabilizer mismatch')
            isotopy_classes.append((min(orbit_set), aut_iso))
            pool.difference_update(orbit_set)

    def conjugates(sq: GridTuple) -> List[GridTuple]:
        out: List[GridTuple] = []
        for perm3 in itertools.permutations(range(3)):
            grid = [[0] * n for _ in range(n)]
            for r in range(n):
                for c in range(n):
                    tr = (r, c, sq[r][c])
                    grid[tr[perm3[0]]][tr[perm3[1]]] = tr[perm3[2]]
            out.append(tuple(tuple(row) for row in grid))
        return out

    def canon_any(sq: GridTuple) -> GridTuple:
        best_rk = len(ordered_types)
        best_pairs: List[Tuple[int, int]] = []
        for r0 in range(n):
            inv_r0 = [0] * n
            for c, s in enumerate(sq[r0]):
                inv_r0[s] = c
            for r1 in range(n):
                if r1 == r0:
                    continue
                rel = [inv_r0[sq[r1][c]] for c in range(n)]
                rrk = type_rank[_derangement_cycle_type(rel)]
                if rrk < best_rk:
                    best_rk = rrk
                    best_pairs = [(r0, r1)]
                elif rrk == best_rk:
                    best_pairs.append((r0, r1))
        target_r1 = rep_by_type[ordered_types[best_rk]]
        imgs: List[GridTuple] = []
        for r0, r1 in best_pairs:
            imgs.extend(_apply_isotopy_from_pair(sq, r0, r1, target_r1))
        return min(imgs)

    iso_map = {sq: aut for sq, aut in isotopy_classes}
    rem_iso = set(iso_map.keys())
    main_classes: List[Tuple[GridTuple, int, int]] = []
    while rem_iso:
        sq = min(rem_iso)
        conj_canons = [canon_any(csq) for csq in conjugates(sq)]
        distinct_iso = set(conj_canons)
        stab_conj = sum(1 for c in conj_canons if c == sq)
        if 6 != len(distinct_iso) * stab_conj:
            raise AssertionError('Paratopy orbit-stabilizer mismatch')
        main_classes.append(
            (min(distinct_iso), iso_map[sq] * stab_conj, len(distinct_iso))
        )
        rem_iso.difference_update(distinct_iso)
    main_classes.sort(key=lambda item: item[0])
    return isotopy_classes, main_classes


def extremal_odd_witnesses_9_11_13() -> Dict[str, cc.Square]:
    """Return published extremal low-T witnesses for odd orders 9, 11, 13."""
    ls9 = [
        [ord(ch) - ord('a') for ch in row]
        for row in (
            'bacfghied',
            'acbedifgh',
            'cbadieghf',
            'iedcbahfg',
            'hdfbegaic',
            'dgihcfeab',
            'ehgifbcda',
            'fihgadbce',
            'gfeahcdbi',
        )
    ]
    ls11 = [
        [ord(ch) - ord('a') for ch in row]
        for row in (
            'abckhijegfd',
            'baedcjikfgh',
            'ceafbhdgjki',
            'kdgbjchfeia',
            'hcbiefgakdj',
            'jidhfekcabg',
            'ijhcgkedbaf',
            'ekfgadchijb',
            'fgkjdbaihce',
            'gfiekabjdhc',
            'dhjaigfbcek',
        )
    ]
    bean13 = [
        [int(tok, 16) for tok in row.split()]
        for row in (
            '0 1 2 3 4 5 6 7 8 9 a b c',
            '1 0 8 9 6 c 4 b 2 a 7 5 3',
            '2 8 5 6 b 0 7 c a 1 3 9 4',
            '3 9 6 c 0 a 1 2 4 b 8 7 5',
            '4 6 b 0 8 9 2 a 7 3 5 c 1',
            '5 c 0 7 3 b 9 6 1 8 2 4 a',
            '6 4 7 1 2 3 8 5 b c 9 a 0',
            '7 5 9 b a 6 c 0 3 2 4 1 8',
            '8 2 a 4 7 1 b 9 5 0 c 3 6',
            '9 a 1 5 c 2 3 4 0 7 6 8 b',
            'a b 3 2 9 8 5 1 c 4 0 6 7',
            'b 7 c 8 5 4 a 3 9 6 1 0 2',
            'c 3 4 a 1 7 0 8 6 5 b 2 9',
        )
    ]
    return {'n9_wanless_68': ls9, 'n11_wanless_778': ls11, 'n13_bean': bean13}


# ---------------------------------------------------------------------------
# Prong 3: Signed Nullspace Witnesses & Exact Rational Clique-Cut / CG1 LP
# ---------------------------------------------------------------------------


def n7_total_sign_null_witnesses() -> Tuple[cc.Square, cc.Square]:
    """Return the two n=7 main-class reps with S_rc = S_rs = S_cs = 0."""
    wit_24 = [
        [0, 1, 2, 3, 4, 5, 6],
        [1, 2, 3, 4, 5, 6, 0],
        [2, 0, 1, 5, 6, 3, 4],
        [3, 4, 6, 2, 1, 0, 5],
        [4, 6, 5, 1, 0, 2, 3],
        [5, 3, 0, 6, 2, 4, 1],
        [6, 5, 4, 0, 3, 1, 2],
    ]
    wit_16_bachelor = [
        [0, 1, 2, 3, 4, 5, 6],
        [1, 2, 3, 4, 5, 6, 0],
        [2, 0, 1, 5, 6, 4, 3],
        [3, 5, 4, 6, 2, 0, 1],
        [4, 6, 0, 2, 3, 1, 5],
        [5, 4, 6, 0, 1, 3, 2],
        [6, 3, 5, 1, 0, 2, 4],
    ]
    return wit_24, wit_16_bachelor


def max_nonline_conflict_clique_size(square: Sequence[Sequence[int]]) -> int:
    """Compute maximum size of a conflict clique not in 1 row/col/symbol."""
    cc.validate_latin_square(square)
    n = len(square)
    cells = [(r, c, square[r][c]) for r in range(n) for c in range(n)]

    def conflicts(
        u: Tuple[int, int, int],
        v: Tuple[int, int, int],
    ) -> bool:
        return u[0] == v[0] or u[1] == v[1] or u[2] == v[2]

    def is_single_line(clique: Sequence[Tuple[int, int, int]]) -> bool:
        return (
            len({x[0] for x in clique}) <= 1
            or len({x[1] for x in clique}) <= 1
            or len({x[2] for x in clique}) <= 1
        )

    best = 0
    num = len(cells)
    adj_masks = [0] * num
    for i in range(num):
        mask = 0
        for j in range(i + 1, num):
            if conflicts(cells[i], cells[j]):
                mask |= 1 << j
        adj_masks[i] = mask

    cur: List[Tuple[int, int, int]] = []

    def bron(cand_mask: int) -> None:
        nonlocal best
        if len(cur) >= 3 and not is_single_line(cur):
            if len(cur) > best:
                best = len(cur)
        if cand_mask == 0:
            return
        if len(cur) + cand_mask.bit_count() <= best and not is_single_line(
            cur
        ):
            return
        rem = cand_mask
        while rem:
            bit = rem & -rem
            rem ^= bit
            idx = bit.bit_length() - 1
            cur.append(cells[idx])
            bron(cand_mask & adj_masks[idx])
            cur.pop()

    bron((1 << num) - 1)
    return best


def verify_clique_lp_duality(
    square: Sequence[Sequence[int]],
    line_dual_weight: Optional[Fraction] = None,
) -> Dict[str, str]:
    """Certify nu*_clique(L) == n via exact Fraction primal/dual witnesses."""
    cc.validate_latin_square(square)
    n = len(square)
    if n < 4:
        raise ValueError('Clique LP collapse theorem requires n >= 4')
    max_nonline = max_nonline_conflict_clique_size(square)
    if max_nonline > 4:
        raise AssertionError(f'Non-line clique of size {max_nonline} > 4')

    primal_cell = Fraction(1, n)
    primal_obj = n * n * primal_cell
    max_nonline_lhs = max_nonline * primal_cell
    if max_nonline_lhs > Fraction(1, 1):
        raise AssertionError('Uniform primal violates a non-line clique cut')

    y_line = Fraction(1, 3) if line_dual_weight is None else line_dual_weight
    if y_line < Fraction(0, 1):
        raise ValueError('Dual weights must be non-negative')
    if 3 * y_line < Fraction(1, 1):
        raise ValueError('Dual weights fail cell coverage >= 1')
    dual_obj = 3 * n * y_line
    if primal_obj != dual_obj:
        raise ValueError(f'Duality gap: primal={primal_obj} dual={dual_obj}')

    int_nu, _ = cc.max_partial_transversal(square)
    gap = primal_obj - Fraction(int_nu, 1)
    return {
        'primal_optimum': str(primal_obj),
        'dual_optimum': str(dual_obj),
        'max_nonline_clique_size': str(max_nonline),
        'integer_max_partial': str(int_nu),
        'integrality_gap': str(gap),
    }


def _validate_conflict_clique(
    square: Sequence[Sequence[int]],
    clique: Sequence[Cell],
) -> None:
    """Raise ValueError unless clique is pairwise conflicting in square."""
    n = len(square)
    if len(set(clique)) != len(clique) or not clique:
        raise ValueError('Duplicate or empty clique cells')
    for r, c in clique:
        if not (0 <= r < n and 0 <= c < n):
            raise ValueError('Clique cell out of bounds')
    for (r1, c1), (r2, c2) in itertools.combinations(clique, 2):
        if r1 != r2 and c1 != c2 and square[r1][c1] != square[r2][c2]:
            raise ValueError('Non-conflicting pair in purported clique')


def verify_cg1_multiplier_certificate(
    n: int,
    constraints: Sequence[Tuple[Sequence[Cell], Fraction]],
    multipliers: Sequence[Fraction],
    target_lhs: Dict[Cell, int],
    target_rhs: int,
) -> Tuple[Dict[Cell, int], Fraction, int]:
    """Verify floor(u^T A) >= target_lhs and floor(u^T b) <= target_rhs."""
    if len(constraints) != len(multipliers):
        raise ValueError('Constraint and multiplier lengths differ')
    raw_lhs: Dict[Cell, Fraction] = {
        (r, c): Fraction(0, 1) for r in range(n) for c in range(n)
    }
    raw_rhs = Fraction(0, 1)
    for (cells, rhs_val), u_val in zip(constraints, multipliers):
        if not isinstance(u_val, Fraction) or u_val < Fraction(0, 1):
            raise ValueError('Multiplier must be a non-negative Fraction')
        for rc in cells:
            raw_lhs[rc] += u_val
        raw_rhs += u_val * rhs_val

    floored_lhs: Dict[Cell, int] = {}
    for rc, val in raw_lhs.items():
        fl_val = val.numerator // val.denominator
        floored_lhs[rc] = fl_val
        req = target_lhs.get(rc, 0)
        if fl_val < req:
            raise ValueError(
                f'CG1 floor(u^T A) at {rc} is {fl_val} < required {req}'
            )
    floored_rhs = raw_rhs.numerator // raw_rhs.denominator
    if floored_rhs > target_rhs:
        raise ValueError(
            f'CG1 floor(u^T b) is {floored_rhs} > target {target_rhs}'
        )
    return floored_lhs, raw_rhs, floored_rhs


def certify_z4_rank1_chvatal_cut(
    clique_multipliers_override: Optional[Sequence[Fraction]] = None,
) -> Dict[str, object]:
    """Certify Z_4 Chvatal-Gomory bounds 32/9 (clique) and 24/7 (line)."""
    z4 = cc.cyclic_square(4)
    all_cells = [(r, c, z4[r][c]) for r in range(4) for c in range(4)]

    # 1. Exhaustively verify no subset S of size <= 8 has |S|/4 > nu(S).
    for size in range(5, 9):
        for sub in itertools.combinations(all_cells, size):
            has_pair = any(
                a[0] != b[0] and a[1] != b[1] and a[2] != b[2]
                for a, b in itertools.combinations(sub, 2)
            )
            if not has_pair:
                raise AssertionError(f'Found impossible {size}-clique in Z_4')

    cut_s9: List[Cell] = [
        (0, 0),
        (0, 1),
        (0, 2),
        (0, 3),
        (1, 0),
        (1, 1),
        (2, 0),
        (3, 0),
        (3, 3),
    ]
    s9_triples = [(r, c, z4[r][c]) for r, c in cut_s9]
    if any(
        len({a[0], b[0], d[0]}) == 3
        and len({a[1], b[1], d[1]}) == 3
        and len({a[2], b[2], d[2]}) == 3
        for a, b, d in itertools.combinations(s9_triples, 3)
    ):
        raise AssertionError('S_9 unexpectedly contains a 3-transversal')
    # nu(S_9) >= 2: (0, 2) with symbol 2 and (1, 0) with symbol 1 share no
    # row, column or symbol, so with the check above nu(S_9) = 2 exactly.
    nu2_a, nu2_b = [(r, c, z4[r][c]) for r, c in [(0, 2), (1, 0)]]
    if (
        (nu2_a[0], nu2_a[1]) not in cut_s9
        or (nu2_b[0], nu2_b[1]) not in cut_s9
        or any(nu2_a[k] == nu2_b[k] for k in range(3))
    ):
        raise AssertionError('S_9 partial transversal of size 2 failed')

    # 2. Explicit 5-clique u = 1/2 rank-1 CG certificate over P_clique(Z_4).
    five_cliques: List[List[Cell]] = [
        [(0, 0), (0, 1), (0, 2), (0, 3)],
        [(0, 0), (1, 0), (2, 0), (3, 0)],
        [(0, 2), (1, 1), (2, 0), (3, 3)],
        [(0, 1), (1, 0), (1, 1)],
        [(0, 3), (3, 0), (3, 3)],
    ]
    for clq in five_cliques:
        _validate_conflict_clique(z4, clq)
    clique_constraints = [(clq, Fraction(1, 1)) for clq in five_cliques]
    u_clique = (
        [Fraction(1, 2)] * 5
        if clique_multipliers_override is None
        else list(clique_multipliers_override)
    )
    s9_target = {rc: 1 for rc in cut_s9}
    _, raw_rhs_clq, fl_rhs_clq = verify_cg1_multiplier_certificate(
        4, clique_constraints, u_clique, s9_target, 2
    )

    cell_cover = {(r, c): 0 for r in range(4) for c in range(4)}
    for u in range(4):
        for v in range(4):
            tr_cells = [((r + u) % 4, (c + v) % 4) for r, c in cut_s9]
            for rc in tr_cells:
                cell_cover[rc] += 1
    if set(cell_cover.values()) != {9}:
        raise AssertionError('Translates do not cover Z_4 cells 9-uniformly')
    clique_cg1_bound = 16 * fl_rhs_clq * Fraction(1, 9)
    if clique_cg1_bound != Fraction(32, 9):
        raise AssertionError('P_clique CG1 bound mismatch')
    # Exact rank 1 over P_clique(Z_4): step 1 shows every conflict clique
    # has at most 4 cells, so the uniform point 1/4 lies in P_clique(Z_4),
    # and it violates S_9 <= 2; the certificate above puts S_9 <= 2 on
    # CG1(P_clique(Z_4)).
    s9_uniform = sum(Fraction(1, 4) for _ in cut_s9)
    if s9_uniform != Fraction(9, 4) or not s9_uniform > 2:
        raise AssertionError('Uniform 1/4 point does not violate S_9 <= 2')

    # 3. Bound the rank of S_9 <= 2 over pure P_line(Z_4): at least 1 and
    #    at most 2 (exact rank 2 is proved in Lean, not here).
    line_rows = [[(r, c) for c in range(4)] for r in range(4)]
    line_cols = [[(r, c) for r in range(4)] for c in range(4)]
    line_syms = [
        [(r, c) for r in range(4) for c in range(4) if z4[r][c] == s]
        for s in range(4)
    ]
    all_lines = line_rows + line_cols + line_syms
    w6_set = {(0, 1), (0, 3), (1, 0), (1, 1), (3, 0), (3, 3)}
    x_pline = {
        (r, c): (Fraction(1, 2) if (r, c) in w6_set else Fraction(0, 1))
        for r in range(4)
        for c in range(4)
    }
    for ln_cells in all_lines:
        if sum(x_pline[rc] for rc in ln_cells) > Fraction(1, 1):
            raise AssertionError('Half-witness violates P_line(Z_4)')
    s9_val_on_pline = sum(x_pline[rc] for rc in cut_s9)
    if s9_val_on_pline != Fraction(3, 1):
        raise AssertionError('Half-witness does not achieve S_9 sum == 3')
    # S_9 <= 3 on all of P_line(Z_4): row 0, column 0 and the symbol-2 line
    # cover every S_9 cell, so the half-witness value 3 is the maximum.
    s9_cover_lines = [line_rows[0], line_cols[0], line_syms[2]]
    if not all(
        any(rc in ln_cells for ln_cells in s9_cover_lines) for rc in cut_s9
    ):
        raise AssertionError('Three lines do not cover S_9 (max != 3)')
    # The half-witness lies in P_line(Z_4) and violates S_9 <= 2, so the
    # rank over P_line(Z_4) is at least 1.  Also verify both 3-triangles
    # Q_4, Q_5 ARE rank-1 CG cuts of P_line(Z_4); with the 5-clique
    # certificate above (lines plus Q_4, Q_5) this gives S_9 <= 2 on
    # CG2(P_line(Z_4)), so the rank over P_line(Z_4) is at most 2.  This
    # script does NOT show S_9 <= 2 fails on the full first closure
    # CG1(P_line(Z_4)); exact rank 2 is the Lean theorem
    # RyserTransversals.s9_exact_cg_rank_two_over_pline_z4.
    tri1_lines = [
        (line_rows[1], Fraction(1, 1)),
        (line_cols[1], Fraction(1, 1)),
        (line_syms[1], Fraction(1, 1)),
    ]
    verify_cg1_multiplier_certificate(
        4,
        tri1_lines,
        [Fraction(1, 2)] * 3,
        {(0, 1): 1, (1, 0): 1, (1, 1): 1},
        1,
    )
    tri3_lines = [
        (line_rows[3], Fraction(1, 1)),
        (line_cols[3], Fraction(1, 1)),
        (line_syms[3], Fraction(1, 1)),
    ]
    verify_cg1_multiplier_certificate(
        4,
        tri3_lines,
        [Fraction(1, 2)] * 3,
        {(0, 3): 1, (3, 0): 1, (3, 3): 1},
        1,
    )

    # 4. Direct {k/4} rank-1 CG multiplier certificate over P_line(Z_4): 24/7.
    u_rows = [Fraction(0, 4), Fraction(0, 4), Fraction(1, 4), Fraction(2, 4)]
    u_cols = [Fraction(0, 4), Fraction(1, 4), Fraction(2, 4), Fraction(3, 4)]
    u_syms = [Fraction(1, 4), Fraction(0, 4), Fraction(3, 4), Fraction(2, 4)]
    pline_constraints = [(ln, Fraction(1, 1)) for ln in all_lines]
    u_pline = u_rows + u_cols + u_syms
    expected_pline_lhs: Dict[Cell, int] = {}
    for r in range(4):
        for c in range(4):
            if (r, c) in {(0, 0), (0, 1), (1, 0)}:
                expected_pline_lhs[(r, c)] = 0
            elif (r, c) == (3, 3):
                expected_pline_lhs[(r, c)] = 2
            else:
                expected_pline_lhs[(r, c)] = 1
    fl_pline_lhs, raw_rhs_pl, fl_rhs_pl = verify_cg1_multiplier_certificate(
        4, pline_constraints, u_pline, expected_pline_lhs, 3
    )
    weight_sum = sum(fl_pline_lhs.values())
    if weight_sum != 14 or fl_rhs_pl != 3:
        raise AssertionError('Direct P_line CG1 cut weight/rhs mismatch')
    pline_cover = {(r, c): 0 for r in range(4) for c in range(4)}
    for u in range(4):
        for v in range(4):
            for (r, c), wt in fl_pline_lhs.items():
                pline_cover[((r + u) % 4, (c + v) % 4)] += wt
    if set(pline_cover.values()) != {14}:
        raise AssertionError('Translated P_line CG1 cuts not 14-uniform')
    pline_cg1_bound = 16 * fl_rhs_pl * Fraction(1, 14)
    if pline_cg1_bound != Fraction(24, 7) or not (
        pline_cg1_bound < clique_cg1_bound < Fraction(4, 1)
    ):
        raise AssertionError('Direct P_line CG1 bound 24/7 check failed')

    return {
        'min_01_cutting_support_size': 9,
        's9_rhs_nu': 2,
        'uniform_lhs_at_1_4': str(s9_uniform),
        'p_clique_5clique_raw_rhs': str(raw_rhs_clq),
        'p_clique_cg1_dual_bound': str(clique_cg1_bound),
        's9_max_on_p_line_half_witness': str(s9_val_on_pline),
        's9_chvatal_rank_over_p_clique': 1,
        's9_chvatal_rank_over_p_line_lower_bound': 1,
        's9_chvatal_rank_over_p_line_upper_bound': 2,
        's9_exact_chvatal_rank_over_p_line_source': (
            'not checked here; Lean theorem '
            'RyserTransversals.s9_exact_cg_rank_two_over_pline_z4'
        ),
        'p_line_direct_cg1_raw_rhs': str(raw_rhs_pl),
        'p_line_direct_cg1_lhs_sum': weight_sum,
        'p_line_direct_cg1_dual_bound': str(pline_cg1_bound),
    }


# ---------------------------------------------------------------------------
# Full Stage S1 Verification Pipeline & 11 Planted False Variants
# ---------------------------------------------------------------------------


EXPECTED_OEIS = {
    1: {'labeled': 1, 'reduced': 1, 'isotopy': 1, 'main': 1},
    2: {'labeled': 2, 'reduced': 1, 'isotopy': 1, 'main': 1},
    3: {'labeled': 12, 'reduced': 1, 'isotopy': 1, 'main': 1},
    4: {'labeled': 576, 'reduced': 4, 'isotopy': 2, 'main': 2},
    5: {'labeled': 161280, 'reduced': 56, 'isotopy': 2, 'main': 2},
    6: {'labeled': 812851200, 'reduced': 9408, 'isotopy': 22, 'main': 12},
    7: {
        'labeled': 61479419904000,
        'reduced': 16942080,
        'isotopy': 564,
        'main': 147,
    },
}


def run_m1_verification() -> Dict[str, object]:
    """Execute full Stage S1 verification across Prongs 1, 2, and 3."""
    # --- Prong 1 ---
    z2_defect_table: Dict[str, Dict[str, int]] = {}
    for n in range(1, 23, 2):
        cf = closed_form_min_z2_defect(n)
        ip_val, _ = exhaustive_ip_min_z2_defect(n)
        if cf != ip_val:
            raise AssertionError(f'Z_2 defect mismatch at n={n}')
        entry = {'closed_form': cf, 'ip_minimum': ip_val}
        if n <= 13:
            sq_w, _, _, _, def_w = construct_min_z2_defect_witness(n)
            if def_w != cf:
                raise AssertionError(f'Konig witness defect {def_w} != {cf}')
            t_w = count_transversals_mitm(sq_w)
            if t_w < 1:
                raise AssertionError(f'Odd witness at n={n} had T=0')
            entry['constructed_defects'] = def_w
            entry['witness_transversals'] = t_w
        z2_defect_table[str(n)] = entry

    f21_sq, f21_mates = frobenius_f21_square()
    f21_cells: Set[Cell] = set()
    for col_perm in f21_mates:
        for r, c in enumerate(col_perm):
            f21_cells.add((r, c))
    if len(f21_cells) != 441 or count_intercalates(f21_sq) != 0:
        raise AssertionError('F_21 orthogonal-mate or intercalate failure')

    z3 = cc.cyclic_square(3)
    ng5 = cc.n5_nongroup_square()
    z5 = cc.cyclic_square(5)
    blocks_15 = [
        [ng5, z5, ng5],
        [z5, ng5, ng5],
        [ng5, ng5, z5],
    ]
    ext15_lb, lifted_15 = lift_block_transversals(z3, blocks_15)
    if ext15_lb != 405 or len(lifted_15) != 405:
        raise AssertionError(f'Expected 405 lifted witnesses, got {ext15_lb}')

    pert5 = reduced_perturbations_of_zp(5, 9)
    dmin_z5 = min(d for d, _ in pert5)
    d_vanish_z5 = min(
        d for d, sq in pert5 if cofactor_00_cs_sign_sum(sq) % 5 == 0
    )
    pert7 = reduced_perturbations_of_zp(7, 10)
    dmin_z7 = min(d for d, _ in pert7)
    d9_squares_z7 = [sq for d, sq in pert7 if d == 9]
    d9_count_z7 = len(d9_squares_z7)
    d00_off_trade_z7 = min(
        d for d, sq in pert7 if cofactor_00_cs_sign_sum(sq) % 7 == 0
    )

    z7 = cc.cyclic_square(7)
    d9_internal_vanish_cnt = 0
    translated_d9_witness: Optional[cc.Square] = None
    for sq9 in d9_squares_z7:
        cof_mat = cofactor_rc_cs_matrix(sq9)
        on_trade_zeros = [
            (r, c)
            for r in range(7)
            for c in range(7)
            if sq9[r][c] != z7[r][c] and cof_mat[r][c] % 7 == 0
        ]
        if on_trade_zeros:
            d9_internal_vanish_cnt += 1
            if translated_d9_witness is None:
                r_star, c_star = on_trade_zeros[0]
                translated_d9_witness = translate_zp_isotopy(
                    sq9, r_star, c_star
                )

    if translated_d9_witness is None:
        raise AssertionError('Missing unreduced d=9 on-trade witness at p=7')
    unred_d9_hamming = sum(
        1
        for r in range(7)
        for c in range(7)
        if translated_d9_witness[r][c] != z7[r][c]
    )
    if (
        unred_d9_hamming != 9
        or translated_d9_witness[0][0] == 0
        or cofactor_00_cs_sign_sum(translated_d9_witness) % 7 != 0
    ):
        raise AssertionError('Translated unreduced d=9 witness check failed')

    if (
        dmin_z5,
        d_vanish_z5,
        dmin_z7,
        d9_count_z7,
        d9_internal_vanish_cnt,
        d00_off_trade_z7,
    ) != (8, 8, 9, 66, 66, 10):
        raise AssertionError('Z_5 / Z_7 perturbation radius mismatch')

    # --- Prong 2 ---
    census_summary: Dict[str, object] = {}
    n6_notrans_squares: List[GridTuple] = []
    n7_null_summary: Dict[str, object] = {}

    for n in range(1, 8):
        iso_list, main_list = classify_latin_order(n)
        nf = math.factorial(n)
        cube = nf * nf * nf
        labeled_iso = sum(cube // aut for _, aut in iso_list)
        labeled_main = sum((6 * cube) // aut_p for _, aut_p, _ in main_list)
        reduced_cnt = labeled_iso // (nf * math.factorial(n - 1))
        exp = EXPECTED_OEIS[n]
        if (
            labeled_iso != exp['labeled']
            or labeled_main != exp['labeled']
            or reduced_cnt != exp['reduced']
            or len(iso_list) != exp['isotopy']
            or len(main_list) != exp['main']
        ):
            raise AssertionError(f'OEIS census mismatch at n={n}')

        t_values: List[int] = []
        min_part = n
        zero_t_main = 0
        odd_main = 0
        even_main = 0
        odd_iso = 0
        even_iso = 0
        bach_main = 0
        bach_iso = 0
        max_bach = 0
        one_zero_sign = 0
        two_zero_sign = 0
        three_zero_sign = 0

        for sq, _, n_iso in main_list:
            spec = cc.walsh_hadamard_spectrum(sq)
            t_val = spec['T']
            t_values.append(t_val)
            part_sz, _ = cc.max_partial_transversal(sq)
            if part_sz < min_part:
                min_part = part_sz
            if n >= 2 and part_sz < n - 1:
                raise AssertionError(f'Brualdi-Stein violated at n={n}')
            if n % 2 == 0 and t_val % 2 != 0:
                raise AssertionError(f'Balasubramanian violated at n={n}')
            if n % 4 == 2 and t_val % 4 != 0:
                raise AssertionError(f'Best-Wanless mod-4 violated at n={n}')
            if t_val == 0:
                zero_t_main += 1
                if n == 6:
                    n6_notrans_squares.append(sq)
            if t_val % 2 == 1:
                odd_main += 1
                odd_iso += n_iso
            else:
                even_main += 1
                even_iso += n_iso
            b_cnt = len(cc.bachelor_cells(sq))
            if b_cnt > 0:
                bach_main += 1
                bach_iso += n_iso
            if b_cnt > max_bach:
                max_bach = b_cnt
            z_cnt = [
                abs(spec['S_rc']),
                abs(spec['S_rs']),
                abs(spec['S_cs']),
            ].count(0)
            if z_cnt == 1:
                one_zero_sign += 1
            elif z_cnt == 2:
                two_zero_sign += 1
            elif z_cnt == 3:
                three_zero_sign += 1

        census_summary[str(n)] = {
            'reduced': reduced_cnt,
            'isotopy_classes': len(iso_list),
            'main_classes': len(main_list),
            't_min': min(t_values),
            't_max': max(t_values),
            'distinct_t_count': len(set(t_values)),
            'min_partial_transversal': min_part,
            'transversal_free_main_classes': zero_t_main,
            'odd_t_main': odd_main,
            'even_t_main': even_main,
            'odd_t_isotopy': odd_iso,
            'even_t_isotopy': even_iso,
            'bachelor_main_classes': bach_main,
            'bachelor_isotopy_classes': bach_iso,
            'max_bachelor_cells': max_bach,
        }
        if n == 7:
            even_pos = sorted(t for t in set(t_values) if t % 2 == 0)
            n7_null_summary = {
                'one_zero_signed_sum_main_classes': one_zero_sign,
                'two_zero_signed_sum_main_classes': two_zero_sign,
                'all_three_zero_signed_sum_main_classes': three_zero_sign,
                'min_even_transversal_count': even_pos[0],
                'distinct_t_spectrum': sorted(set(t_values)),
            }

    z8 = cc.cyclic_square(8)
    z8_part = cc.max_partial_transversal(z8)[0]
    if count_transversals_mitm(z8) != 0 or z8_part != 7:
        raise AssertionError('Z_8 transversal/partial check failed')

    ext_wits = extremal_odd_witnesses_9_11_13()
    ext_counts = {
        name: count_transversals_mitm(sq) for name, sq in ext_wits.items()
    }
    if ext_counts != {
        'n9_wanless_68': 68,
        'n11_wanless_778': 778,
        'n13_bean': 11744,
    }:
        raise AssertionError(f'Extremal odd counts mismatch: {ext_counts}')

    # --- Prong 3 ---
    wit_24, wit_16 = n7_total_sign_null_witnesses()
    spec_24 = cc.walsh_hadamard_spectrum(wit_24)
    spec_16 = cc.walsh_hadamard_spectrum(wit_16)
    if (
        spec_24['T'] != 24
        or (spec_24['S_rc'], spec_24['S_rs'], spec_24['S_cs']) != (0, 0, 0)
        or len(cc.bachelor_cells(wit_24)) != 0
    ):
        raise AssertionError('n=7 total sign-null witness T=24 failed')
    if (
        spec_16['T'] != 16
        or (spec_16['S_rc'], spec_16['S_rs'], spec_16['S_cs']) != (0, 0, 0)
        or len(cc.bachelor_cells(wit_16)) != 3
    ):
        raise AssertionError('n=7 total sign-null witness T=16 failed')

    lp_z4 = verify_clique_lp_duality(cc.cyclic_square(4))
    lp_n6 = [verify_clique_lp_duality(sq) for sq in n6_notrans_squares]
    n6_intercalates = sorted(
        count_intercalates(sq) for sq in n6_notrans_squares
    )
    if len(lp_n6) != 6 or n6_intercalates != [0, 9, 9, 15, 19, 27]:
        raise AssertionError('Order-6 transversal-free LP audit mismatch')
    cg1_z4 = certify_z4_rank1_chvatal_cut()

    return {
        'stage': 'S1',
        'pod': 'ryser-latin-transversals',
        'status': 'PASS',
        'prong1_algebra_and_extensions': {
            'z2_min_defect_dichotomy': z2_defect_table,
            'frobenius_f21_orthogonal_mate_cells': len(f21_cells),
            'heterogeneous_n15_block_lower_bound': ext15_lb,
            'zp_perturbation_radii': {
                # Minima here run over REDUCED squares only (exhaustive to
                # Hamming 9 at p=5 and 10 at p=7).  The lower bound over all
                # squares L != Z_p is part (1) of the Lean theorems named in
                # all_squares_lower_bound_source, not checked here.
                'd_reduced_min_z5': dmin_z5,
                'd_reduced_off_trade_cofactor00_vanish_z5': d_vanish_z5,
                'd_reduced_min_z7': dmin_z7,
                'd9_reduced_count_z7': d9_count_z7,
                'd9_with_internal_trade_cofactor_zero_z7': (
                    d9_internal_vanish_cnt
                ),
                'd_reduced_off_trade_cofactor00_vanish_z7': d00_off_trade_z7,
                # One translated witness at distance 9: an upper bound only.
                'd_unreduced_on_trade_cofactor00_vanish_z7_upper_bound': (
                    unred_d9_hamming
                ),
                'all_squares_lower_bound_source': (
                    'not checked here; part (1) of Lean theorems '
                    'RyserTransversals.z5_perturbation_and_cofactor_radius '
                    '(8 <= dist for every L != Z_5) and '
                    'RyserTransversals.z7_perturbation_and_cofactor_radii '
                    '(9 <= dist for every L != Z_7)'
                ),
            },
        },
        'prong2_census_and_extremal_spectrum': {
            'orders_1_to_7': census_summary,
            'z8_cyclic': {'T': 0, 'max_partial': 7},
            'extremal_odd_9_11_13': ext_counts,
        },
        'prong3_nullspace_and_lp_barriers': {
            'n7_walsh_hadamard_nullspace': n7_null_summary,
            'n7_total_null_witness_24': spec_24,
            'n7_total_null_witness_16': spec_16,
            'z4_clique_lp': lp_z4,
            'n6_notrans_intercalate_spectrum': n6_intercalates,
            'z4_chvatal_gomory_hierarchy': cg1_z4,
        },
        'planted_variants_available': sorted(PLANTED_VARIANTS),
    }


def _plant_false_odd_parity_n7() -> None:
    _, wit_16 = n7_total_sign_null_witnesses()
    t_val = cc.count_transversals_dp(wit_16)
    if t_val % 2 == 0:
        raise AssertionError(f'False odd-parity law refuted at n=7: T={t_val}')


def _plant_false_no_total_sign_null_n7() -> None:
    wit_24, _ = n7_total_sign_null_witnesses()
    spec = cc.walsh_hadamard_spectrum(wit_24)
    if (spec['S_rc'], spec['S_rs'], spec['S_cs']) == (0, 0, 0):
        raise AssertionError('Total sign-nullity S_rc=S_rs=S_cs=0 hit at n=7')


def _plant_false_n7_main_class_count() -> None:
    _, main7 = classify_latin_order(7)
    if len(main7) != 146:
        raise AssertionError(
            f'Planted n=7 main-class count 146 != {len(main7)}'
        )


def _plant_false_odd_zero_defect_delta() -> None:
    cc.verify_delta_obstruction(
        cc.cyclic_square(7),
        7,
        list(range(7)),
        list(range(7)),
        list(range(7)),
    )


def _plant_false_z2_defect_below_floor() -> None:
    actual_floor = closed_form_min_z2_defect(11)
    ip_floor, _ = exhaustive_ip_min_z2_defect(11)
    if ip_floor >= actual_floor and ip_floor != 6:
        raise AssertionError(
            f'Planted defect=6 at n=11 refuted by floor={ip_floor}'
        )


def _plant_false_intercalate_k2_transversal() -> None:
    sq = cc.n5_nongroup_square()
    for r1 in range(5):
        for r2 in range(r1 + 1, 5):
            for c1 in range(5):
                for c2 in range(c1 + 1, 5):
                    if (
                        sq[r1][c1] == sq[r2][c2]
                        and sq[r1][c2] == sq[r2][c1]
                    ):
                        for col_p, _ in cc.enumerate_transversals(sq):
                            if col_p[r1] in (c1, c2) and col_p[r2] in (c1, c2):
                                return
                        raise AssertionError(
                            'Zero transversals use 2 cells of 2x2 intercalate'
                        )


def _plant_false_lp_dual_bound() -> None:
    verify_clique_lp_duality(
        cc.cyclic_square(4),
        line_dual_weight=Fraction(1, 4),
    )


def _plant_invalid_cg1_multiplier() -> None:
    certify_z4_rank1_chvatal_cut(
        clique_multipliers_override=[
            Fraction(1, 2),
            Fraction(1, 2),
            Fraction(1, 2),
            Fraction(2, 5),
            Fraction(1, 2),
        ]
    )


def _plant_false_f21_nonabelian_no_mate() -> None:
    _, mates = frobenius_f21_square()
    covered = {(r, c) for col_p in mates for r, c in enumerate(col_p)}
    if len(covered) == 441:
        raise AssertionError('F_21 has full 21-transversal orthogonal mate')


def _plant_false_z4_8cell_rank1_cut() -> None:
    cert = certify_z4_rank1_chvatal_cut()
    if int(cert['min_01_cutting_support_size']) > 8:
        raise AssertionError('No <=8-cell rank-1 cut separates 1/4 on Z_4')


def _plant_false_bean13_count() -> None:
    bean_sq = extremal_odd_witnesses_9_11_13()['n13_bean']
    actual = count_transversals_mitm(bean_sq)
    if actual != 11743:
        raise AssertionError(f'Planted T=11743 refuted: actual={actual}')


PLANTED_VARIANTS = {
    'false_bean13_count': _plant_false_bean13_count,
    'false_f21_nonabelian_no_mate': _plant_false_f21_nonabelian_no_mate,
    'false_intercalate_k2_transversal': (
        _plant_false_intercalate_k2_transversal
    ),
    'false_lp_dual_bound': _plant_false_lp_dual_bound,
    'false_n7_main_class_count': _plant_false_n7_main_class_count,
    'false_no_total_sign_null_n7': _plant_false_no_total_sign_null_n7,
    'false_odd_parity_n7': _plant_false_odd_parity_n7,
    'false_odd_zero_defect_delta': _plant_false_odd_zero_defect_delta,
    'false_z2_defect_below_floor': _plant_false_z2_defect_below_floor,
    'false_z4_8cell_rank1_cut': _plant_false_z4_8cell_rank1_cut,
    'invalid_cg1_multiplier': _plant_invalid_cg1_multiplier,
}


def build_parser() -> argparse.ArgumentParser:
    """Build CLI argument parser with single-letter short aliases."""
    parser = argparse.ArgumentParser(
        description='Stage S1 exact verifier for Pod 20 (Ryser transversals).'
    )
    parser.add_argument(
        '-o',
        '--output',
        type=str,
        default=None,
        help='Write JSON Stage S1 verification receipt to this path.',
    )
    parser.add_argument(
        '-p',
        '--plant',
        type=str,
        choices=sorted(PLANTED_VARIANTS),
        default=None,
        help='Execute a named planted false variant (must exit non-zero).',
    )
    parser.add_argument(
        '-l',
        '--list-plants',
        action='store_true',
        help='List all registered planted false variants and exit.',
    )
    parser.add_argument(
        '-q',
        '--quiet',
        action='store_true',
        help='Suppress stdout JSON output on normal verification run.',
    )
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    """CLI entry point returning exit status."""
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.list_plants:
        for name in sorted(PLANTED_VARIANTS):
            print(name)
        return 0

    if args.plant is not None:
        try:
            PLANTED_VARIANTS[args.plant]()
        except (AssertionError, ValueError) as exc:
            print(f'PLANTED_FAIL [{args.plant}]: {exc}', file=sys.stderr)
            return 1
        print(
            f'ERROR: Planted variant {args.plant} unexpectedly passed!',
            file=sys.stderr,
        )
        return 0

    receipt = run_m1_verification()
    payload = json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False)
    if args.output is not None:
        with open(args.output, 'w', encoding='utf-8') as handle:
            handle.write(payload + '\n')
    if not args.quiet:
        print(payload)
    return 0


if __name__ == '__main__':
    sys.exit(main())
