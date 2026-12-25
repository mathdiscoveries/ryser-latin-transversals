"""Self-contained zero-float certificates for Ryser's transversal problem.

Uses integer and exact ``fractions.Fraction`` arithmetic only (no floating-point
operations or true division). Covers:
  1. Stage-0 calibration witnesses (Z_3, Z_4, V_4, Z_5, LS5nongrp, LS7mu flips).
  2. Mod-4 Z_2-defect dichotomy (n = 1..21) and Konig matching witnesses.
  3. Non-abelian Frobenius F_21 (441 cells, 0 intercalates) and n=15 block lift.
  4. Reduced perturbation radii around Z_5 (d=8) and Z_7 (d=9, 66 trades, d=10).
  5. Exact orbit-stabilizer Latin census for 1 <= n <= 7 and MITM DP for 8,9,11,13.
  6. Order-7 Walsh-Hadamard nullspace census and Z_4 / n=6 LP + CG1 bounds.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
import itertools
import math
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

Square = List[List[int]]
GridTuple = Tuple[Tuple[int, ...], ...]
Cell = Tuple[int, int]


def permutation_sign(perm: Sequence[int]) -> int:
    """Return +1 for an even permutation of 0..n-1 and -1 for an odd one."""
    n = len(perm)
    visited = [False] * n
    sign = 1
    for idx in range(n):
        if visited[idx]:
            continue
        cycle_len = 0
        cur = idx
        while not visited[cur]:
            visited[cur] = True
            cur = perm[cur]
            cycle_len += 1
        if cycle_len > 1 and (cycle_len - 1) % 2 == 1:
            sign = -sign
    return sign


def validate_latin_square(square: Sequence[Sequence[int]]) -> None:
    """Raise ValueError unless square is a valid n x n Latin square."""
    n = len(square)
    if n < 1:
        raise ValueError('Latin square order must be >= 1')
    expected = set(range(n))
    for r, row in enumerate(square):
        if len(row) != n:
            raise ValueError(f'Row {r} has length {len(row)} != {n}')
        for val in row:
            if not isinstance(val, int) or isinstance(val, bool):
                raise ValueError(f'Non-integer entry {val!r} at row {r}')
        if set(row) != expected:
            raise ValueError(f'Row {r} is not a permutation of 0..{n - 1}')
    for c in range(n):
        col = [square[r][c] for r in range(n)]
        if set(col) != expected:
            raise ValueError(f'Col {c} is not a permutation of 0..{n - 1}')


def cyclic_square(n: int) -> Square:
    """Return the Cayley table of cyclic group Z_n."""
    return [[(r + c) % n for c in range(n)] for r in range(n)]


def klein_four_square() -> Square:
    """Return the Cayley table of Klein four-group V_4 = Z_2 x Z_2."""
    return [[r ^ c for c in range(4)] for r in range(4)]


def n5_nongroup_square() -> Square:
    """Return the reduced non-group Latin square of order 5 (LS5nongrp)."""
    return [
        [0, 1, 2, 3, 4],
        [1, 3, 0, 4, 2],
        [2, 4, 1, 0, 3],
        [3, 2, 4, 1, 0],
        [4, 0, 3, 2, 1],
    ]


def n7_minimum_square() -> Square:
    """Return Wanless's order-7 minimum-transversal witness LS7mu (T = 3)."""
    return [
        [0, 1, 2, 3, 4, 5, 6],
        [1, 2, 0, 5, 6, 3, 4],
        [2, 0, 1, 4, 3, 6, 5],
        [3, 5, 4, 6, 1, 0, 2],
        [4, 6, 3, 1, 5, 2, 0],
        [5, 3, 6, 0, 2, 4, 1],
        [6, 4, 5, 2, 0, 1, 3],
    ]


def switch_intercalate(
    square: Sequence[Sequence[int]],
    r1: int,
    r2: int,
    c1: int,
    c2: int,
) -> Square:
    """Switch a validated 2 x 2 intercalate on {r1, r2} x {c1, c2}."""
    validate_latin_square(square)
    a = square[r1][c1]
    b = square[r1][c2]
    if r1 == r2 or c1 == c2 or a == b:
        raise ValueError('Degenerate 2 x 2 indices for intercalate')
    if square[r2][c1] != b or square[r2][c2] != a:
        raise ValueError('Cells do not form a 2 x 2 intercalate')
    out = [list(row) for row in square]
    out[r1][c1] = b
    out[r1][c2] = a
    out[r2][c1] = a
    out[r2][c2] = b
    validate_latin_square(out)
    return out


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
    validate_latin_square(square)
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


def verify_transversal_witness(
    square: Sequence[Sequence[int]],
    col_perm: Sequence[int],
) -> None:
    """Raise ValueError unless col_perm is a valid full transversal."""
    validate_latin_square(square)
    n = len(square)
    if len(col_perm) != n or set(col_perm) != set(range(n)):
        raise ValueError('Column sequence is not a permutation of 0..n-1')
    syms = [square[r][col_perm[r]] for r in range(n)]
    if set(syms) != set(range(n)):
        raise ValueError('Selected cells repeat a symbol')


def enumerate_transversals(
    square: Sequence[Sequence[int]],
) -> List[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
    """Enumerate all full transversals as (col_perm, sym_perm) tuples."""
    validate_latin_square(square)
    n = len(square)
    full = (1 << n) - 1
    out: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    cols = [0] * n
    syms = [0] * n

    def backtrack(r: int, cmask: int, smask: int) -> None:
        if r == n:
            out.append((tuple(cols), tuple(syms)))
            return
        rem = full ^ cmask
        row = square[r]
        while rem:
            bit = rem & -rem
            rem ^= bit
            c = bit.bit_length() - 1
            s = row[c]
            sbit = 1 << s
            if not (smask & sbit):
                cols[r] = c
                syms[r] = s
                backtrack(r + 1, cmask | bit, smask | sbit)

    backtrack(0, 0, 0)
    return out


def walsh_hadamard_spectrum(
    square: Sequence[Sequence[int]],
) -> Dict[str, int]:
    """Compute (T, S_rc, S_rs, S_cs) and quadrant counts t++/t+-/t-+/t--."""
    trans = enumerate_transversals(square)
    q_pp = 0
    q_pm = 0
    q_mp = 0
    q_mm = 0
    for col_perm, sym_perm in trans:
        erc = permutation_sign(col_perm)
        ers = permutation_sign(sym_perm)
        if erc == 1 and ers == 1:
            q_pp += 1
        elif erc == 1 and ers == -1:
            q_pm += 1
        elif erc == -1 and ers == 1:
            q_mp += 1
        else:
            q_mm += 1
    total = len(trans)
    s_rc = q_pp + q_pm - q_mp - q_mm
    s_rs = q_pp - q_pm + q_mp - q_mm
    s_cs = q_pp - q_pm - q_mp + q_mm
    if total + s_rc + s_rs + s_cs != 4 * q_pp:
        raise AssertionError('Walsh-Hadamard q_pp identity failed')
    if total + s_rc - s_rs - s_cs != 4 * q_pm:
        raise AssertionError('Walsh-Hadamard q_pm identity failed')
    if total - s_rc + s_rs - s_cs != 4 * q_mp:
        raise AssertionError('Walsh-Hadamard q_mp identity failed')
    if total - s_rc - s_rs + s_cs != 4 * q_mm:
        raise AssertionError('Walsh-Hadamard q_mm identity failed')
    return {
        'T': total,
        'S_rc': s_rc,
        'S_rs': s_rs,
        'S_cs': s_cs,
        't_pp': q_pp,
        't_pm': q_pm,
        't_mp': q_mp,
        't_mm': q_mm,
    }


def bachelor_cells(square: Sequence[Sequence[int]]) -> List[Cell]:
    """Return sorted list of cells (r, c) lying in zero full transversals."""
    n = len(square)
    covered: Set[Cell] = set()
    for col_perm, _ in enumerate_transversals(square):
        for r, c in enumerate(col_perm):
            covered.add((r, c))
    return [
        (r, c)
        for r in range(n)
        for c in range(n)
        if (r, c) not in covered
    ]


def max_partial_transversal(
    square: Sequence[Sequence[int]],
) -> Tuple[int, List[Tuple[int, int, int]]]:
    """Find maximum partial transversal size and certified (r, c, s) cells."""
    validate_latin_square(square)
    n = len(square)
    full = (1 << n) - 1
    best_cells: List[Tuple[int, int, int]] = []
    cur_cells: List[Tuple[int, int, int]] = []

    def search(r: int, cmask: int, smask: int) -> None:
        nonlocal best_cells
        if len(cur_cells) > len(best_cells):
            best_cells = list(cur_cells)
        if len(best_cells) == n:
            return
        if len(cur_cells) + (n - r) <= len(best_cells):
            return
        rem = full ^ cmask
        row = square[r]
        while rem:
            bit = rem & -rem
            rem ^= bit
            c = bit.bit_length() - 1
            s = row[c]
            sbit = 1 << s
            if not (smask & sbit):
                cur_cells.append((r, c, s))
                search(r + 1, cmask | bit, smask | sbit)
                cur_cells.pop()
                if len(best_cells) == n:
                    return
        search(r + 1, cmask, smask)

    search(0, 0, 0)
    return len(best_cells), best_cells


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
) -> Tuple[Square, List[int], List[int], List[int], int]:
    """Construct an explicit odd-order Latin square realizing D_min^{Z_2}."""
    if n < 1 or n % 2 == 0:
        raise ValueError('Order n must be an odd integer >= 1')
    if n == 1 or n % 4 == 3:
        sq = cyclic_square(n)
        alpha = [0] * n
        beta = [0] * n
        gamma = [1] + [0] * (n - 1)
    else:
        m = (n - 1) // 2
        q = m + 1
        sq = [[-1] * n for _ in range(n)]
        for u in range(m):
            for v in range(m):
                sq[q + u][q + v] = (u + v) % m
        for i in range(q):
            for j in range(q):
                rem = (i + j) % q
                if rem != 0:
                    sq[i][j] = rem - 1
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

    validate_latin_square(sq)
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


def frobenius_f21_square() -> Tuple[Square, List[List[int]]]:
    """Build Cayley table of non-abelian F_21 = Z_7 |x Z_3 and 21 mates."""
    elems = [(u, v) for u in range(7) for v in range(3)]
    idx_of = {pair: idx for idx, pair in enumerate(elems)}

    def mul(i: int, j: int) -> int:
        u1, v1 = elems[i]
        u2, v2 = elems[j]
        scale = pow(2, v1, 7)
        return idx_of[((u1 + scale * u2) % 7, (v1 + v2) % 3)]

    sq = [[mul(i, j) for j in range(21)] for i in range(21)]
    validate_latin_square(sq)
    transversals = [[mul(g, a) for g in range(21)] for a in range(21)]
    for col_perm in transversals:
        verify_transversal_witness(sq, col_perm)
    return sq, transversals


def heterogeneous_block_extension(
    outer: Sequence[Sequence[int]],
    blocks: Sequence[Sequence[Sequence[Sequence[int]]]],
) -> Square:
    """Build order-(m*k) heterogeneous extension L_{(i,u),(j,v)}."""
    validate_latin_square(outer)
    m = len(outer)
    k = len(blocks[0][0])
    out = [[0] * (m * k) for _ in range(m * k)]
    for i in range(m):
        for j in range(m):
            blk = blocks[i][j]
            validate_latin_square(blk)
            if len(blk) != k:
                raise ValueError('Inconsistent inner block order')
            sym_base = outer[i][j] * k
            for u in range(k):
                for v in range(k):
                    out[i * k + u][j * k + v] = sym_base + blk[u][v]
    validate_latin_square(out)
    return out


def lift_block_transversals(
    outer: Sequence[Sequence[int]],
    blocks: Sequence[Sequence[Sequence[Sequence[int]]]],
) -> Tuple[int, List[Tuple[int, ...]]]:
    """Programmatically lift all block-aligned transversals and verify."""
    ext = heterogeneous_block_extension(outer, blocks)
    m = len(outer)
    k = len(blocks[0][0])
    outer_trans = enumerate_transversals(outer)
    inner_trans = [
        [[col_p for col_p, _ in enumerate_transversals(blocks[i][j])]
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
            verify_transversal_witness(ext, col_tuple)
            lifted.append(col_tuple)
    if len(set(lifted)) != formula_lb:
        raise AssertionError('Duplicate or missing lifted block transversals')
    return formula_lb, lifted


def reduced_perturbations_of_zp(
    p: int,
    max_hamming: int,
) -> List[Tuple[int, Square]]:
    """Enumerate reduced order-p squares within max_hamming of Z_p."""
    zp = cyclic_square(p)
    full = (1 << p) - 1
    sq = [[0] * p for _ in range(p)]
    sq[0] = list(range(p))
    for r in range(1, p):
        sq[r][0] = r
    col_used = [1 << c for c in range(p)]
    col_used[0] = full
    hits: List[Tuple[int, Square]] = []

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
    for col_perm, sym_perm in enumerate_transversals(square):
        if col_perm[0] == 0:
            total += permutation_sign(col_perm) * permutation_sign(sym_perm)
    return total


def cofactor_rc_cs_matrix_and_total(
    square: Sequence[Sequence[int]],
) -> Tuple[List[List[int]], int]:
    """Return (n x n matrix of cell-pinned signed sums S_cs^{(r,c)}, total T)."""
    n = len(square)
    mat = [[0] * n for _ in range(n)]
    trans = enumerate_transversals(square)
    for col_perm, sym_perm in trans:
        sgn = permutation_sign(col_perm) * permutation_sign(sym_perm)
        for r, c in enumerate(col_perm):
            mat[r][c] += sgn
    return mat, len(trans)


def translate_zp_isotopy(
    square: Sequence[Sequence[int]],
    r_shift: int,
    c_shift: int,
) -> Square:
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
    validate_latin_square(out)
    return out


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


def extremal_odd_witnesses_9_11_13() -> Dict[str, Square]:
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


def n7_total_sign_null_witnesses() -> Tuple[Square, Square]:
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
    validate_latin_square(square)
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
) -> Dict[str, Any]:
    """Certify nu*_clique(L) == n via exact Fraction primal/dual witnesses."""
    validate_latin_square(square)
    n = len(square)
    if n < 4:
        raise ValueError('Clique LP collapse theorem requires n >= 4')
    max_nonline = max_nonline_conflict_clique_size(square)
    if max_nonline > 4:
        raise AssertionError(f'Non-line clique of size {max_nonline} > 4')

    primal_cell = Fraction(1, n)
    primal_obj = n * n * primal_cell
    if max_nonline * primal_cell > Fraction(1, 1):
        raise AssertionError('Uniform primal violates a non-line clique cut')

    y_line = Fraction(1, 3)
    dual_obj = 3 * n * y_line
    if primal_obj != dual_obj:
        raise ValueError(f'Duality gap: primal={primal_obj} dual={dual_obj}')

    int_nu, _ = max_partial_transversal(square)
    gap = primal_obj - Fraction(int_nu, 1)
    return {
        'primal_optimum': primal_obj,
        'dual_optimum': dual_obj,
        'max_nonline_clique_size': max_nonline,
        'integer_max_partial': int_nu,
        'integrality_gap': gap,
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


def certify_z4_chvatal_gomory_bounds() -> Dict[str, Any]:
    """Certify Z_4 0-1 support wall (<=8 vs 9) and CG1 bounds 24/7, 32/9."""
    z4 = cyclic_square(4)
    all_cells = [(r, c, z4[r][c]) for r in range(4) for c in range(4)]

    no_cut_sizes = 0
    for size in range(5, 9):
        for sub in itertools.combinations(all_cells, size):
            has_pair = any(
                a[0] != b[0] and a[1] != b[1] and a[2] != b[2]
                for a, b in itertools.combinations(sub, 2)
            )
            if not has_pair:
                raise AssertionError(f'Found impossible {size}-clique in Z_4')
        no_cut_sizes += 1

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
    u_clique = [Fraction(1, 2)] * len(five_cliques)
    s9_target = {rc: 1 for rc in cut_s9}
    _, raw_rhs_clq, fl_rhs_clq = verify_cg1_multiplier_certificate(
        4, clique_constraints, u_clique, s9_target, 2
    )

    cell_cover = {(r, c): 0 for r in range(4) for c in range(4)}
    for u in range(4):
        for v in range(4):
            for r, c in cut_s9:
                cell_cover[((r + u) % 4, (c + v) % 4)] += 1
    cover_vals = set(cell_cover.values())
    if len(cover_vals) != 1:
        raise AssertionError('Translates do not cover Z_4 cells uniformly')
    s9_cover = next(iter(cover_vals))
    clique_cg1_bound = Fraction(16 * fl_rhs_clq, s9_cover)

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

    s9_nonconflicting_edges: List[Tuple[Cell, Cell]] = [
        (a, b)
        for a, b in itertools.combinations(cut_s9, 2)
        if a[0] != b[0] and a[1] != b[1] and z4[a[0]][a[1]] != z4[b[0]][b[1]]
    ]
    cg1_denom = 1 + len(s9_nonconflicting_edges)
    x_s9_cg1: Dict[Cell, Fraction] = {
        (r, c): Fraction(0, 1) for r in range(4) for c in range(4)
    }
    for rc, val in x_pline.items():
        x_s9_cg1[rc] += val / cg1_denom
    for u_cell, v_cell in s9_nonconflicting_edges:
        x_s9_cg1[u_cell] += Fraction(1, cg1_denom)
        x_s9_cg1[v_cell] += Fraction(1, cg1_denom)
    for ln_cells in all_lines:
        if sum(x_s9_cg1[rc] for rc in ln_cells) > Fraction(1, 1):
            raise AssertionError('S_9 CG1 witness violates P_line(Z_4)')
    s9_cg1_witness_sum = sum(x_s9_cg1[rc] for rc in cut_s9)
    if s9_cg1_witness_sum <= Fraction(2, 1):
        raise AssertionError('S_9 CG1 witness fails to exceed 2 on S_9')
    rem_s9_cells = set(cut_s9) - w6_set
    w6_vals = {x_s9_cg1[rc] for rc in w6_set}
    rem_vals = {x_s9_cg1[rc] for rc in rem_s9_cells}
    if len(w6_vals) != 1 or len(rem_vals) != 1:
        raise AssertionError('S_9 CG1 witness not constant on w6 / S_9\\w6')
    s9_cg1_val_w6 = next(iter(w6_vals))
    s9_cg1_val_rem = next(iter(rem_vals))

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
    pline_cover = {(r, c): 0 for r in range(4) for c in range(4)}
    for u in range(4):
        for v in range(4):
            for (r, c), wt in fl_pline_lhs.items():
                pline_cover[((r + u) % 4, (c + v) % 4)] += wt
    pline_cover_vals = set(pline_cover.values())
    if len(pline_cover_vals) != 1 or next(iter(pline_cover_vals)) != weight_sum:
        raise AssertionError('Translated P_line CG1 cuts not cover-uniform')
    pline_cg1_bound = Fraction(16 * fl_rhs_pl, weight_sum)
    if not (pline_cg1_bound < clique_cg1_bound < Fraction(4, 1)):
        raise AssertionError('Z_4 CG1 rational ordering check failed')

    return {
        'no_cut_max_size': 8,
        'checked_size_range_count': no_cut_sizes,
        's9_card': len(cut_s9),
        's9_nu': 2,
        's9_uniform_lhs': Fraction(len(cut_s9), 4),
        's9_cover_multiplicity': s9_cover,
        'p_clique_5clique_raw_rhs': raw_rhs_clq,
        'p_clique_5clique_floor_rhs': fl_rhs_clq,
        'p_clique_cg1_bound': clique_cg1_bound,
        'z4_half_witness_s9_sum': s9_val_on_pline,
        's9_nonconflicting_edge_count': len(s9_nonconflicting_edges),
        's9_cg1_witness_denom': cg1_denom,
        's9_cg1_witness_val_w6': s9_cg1_val_w6,
        's9_cg1_witness_val_rem': s9_cg1_val_rem,
        's9_cg1_witness_sum': s9_cg1_witness_sum,
        'p_line_cg1_raw_rhs': raw_rhs_pl,
        'p_line_cg1_floor_rhs': fl_rhs_pl,
        'p_line_cg1_weight_sum': weight_sum,
        'p_line_cg1_bound': pline_cg1_bound,
        'p_line_dual_multiplier_cell': Fraction(fl_rhs_pl, weight_sum),
    }


def run_ryser_certificates() -> Dict[str, Any]:
    """Execute complete deterministic certificate suite and return typed data."""
    # Stage-0 calibration identities & LS7mu switch examples
    n7_min = n7_minimum_square()
    n7_flip1 = switch_intercalate(n7_min, 1, 2, 3, 6)
    n7_even = switch_intercalate(n7_flip1, 3, 4, 5, 6)
    s0_counts = {
        'z3': count_transversals_mitm(cyclic_square(3)),
        'z4': count_transversals_mitm(cyclic_square(4)),
        'v4': count_transversals_mitm(klein_four_square()),
        'z5': count_transversals_mitm(cyclic_square(5)),
        'n5_nongroup': count_transversals_mitm(n5_nongroup_square()),
        'n7_ls7mu': count_transversals_mitm(n7_min),
        'n7_one_flip': count_transversals_mitm(n7_flip1),
        'n7_two_flips': count_transversals_mitm(n7_even),
        'n5_bachelor_cells': len(bachelor_cells(n5_nongroup_square())),
        'n7_ls7mu_bach': len(bachelor_cells(n7_min)),
    }

    # Prong 1: Mod-4 Z_2 defect dichotomy (n = 1..21) and Konig witnesses (1..13)
    z2_rows: List[Dict[str, int]] = []
    for n in range(1, 23, 2):
        cf = closed_form_min_z2_defect(n)
        ip_val, (a1, b1, c1) = exhaustive_ip_min_z2_defect(n)
        if cf != ip_val:
            raise AssertionError(f'Z_2 defect mismatch at n={n}')
        row: Dict[str, int] = {
            'n': n,
            'closed_form': cf,
            'ip_min': ip_val,
            'a1': a1,
            'b1': b1,
            'c1': c1,
            'witness_defects': -1,
            'witness_T': -1,
        }
        if n <= 13:
            sq_w, _, _, _, def_w = construct_min_z2_defect_witness(n)
            if def_w != cf:
                raise AssertionError(f'Konig witness defect {def_w} != {cf}')
            t_w = count_transversals_mitm(sq_w)
            if t_w < 1:
                raise AssertionError(f'Odd witness at n={n} had T=0')
            row['witness_defects'] = def_w
            row['witness_T'] = t_w
        z2_rows.append(row)

    f21_sq, f21_mates = frobenius_f21_square()
    f21_cells: Set[Cell] = set()
    for col_perm in f21_mates:
        for r, c in enumerate(col_perm):
            f21_cells.add((r, c))
    f21_intercalates = count_intercalates(f21_sq)
    f21_summary = {
        'order': len(f21_sq),
        'mate_transversals': len(f21_mates),
        'covered_cells': len(f21_cells),
        'intercalates': f21_intercalates,
    }

    z3 = cyclic_square(3)
    ng5 = n5_nongroup_square()
    z5 = cyclic_square(5)
    blocks_15 = [
        [ng5, z5, ng5],
        [z5, ng5, ng5],
        [ng5, ng5, z5],
    ]
    ext15_lb, lifted_15 = lift_block_transversals(z3, blocks_15)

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

    z7 = cyclic_square(7)
    d9_internal_vanish_cnt = 0
    d9_t_values: Set[int] = set()
    translated_d9_witness: Optional[Square] = None
    for sq9 in d9_squares_z7:
        cof_mat, t_sq9 = cofactor_rc_cs_matrix_and_total(sq9)
        d9_t_values.add(t_sq9)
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

    if translated_d9_witness is None or len(d9_t_values) != 1:
        raise AssertionError('Unexpected d=9 Z_7 trade properties')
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

    zp_radii = {
        'd_min_z5': dmin_z5,
        'd_off_trade_z5': d_vanish_z5,
        'd_min_z7': dmin_z7,
        'd9_reduced_count_z7': d9_count_z7,
        'd9_internal_vanish_count_z7': d9_internal_vanish_cnt,
        'd9_common_t_z7': next(iter(d9_t_values)),
        'd_off_trade_z7': d00_off_trade_z7,
        'd_unred_on_trade_z7': unred_d9_hamming,
    }

    # Prong 2 & Prong 3: Exact 1 <= n <= 7 census + n=7 nullspace
    census_rows: List[Dict[str, Any]] = []
    n6_notrans_squares: List[GridTuple] = []
    n7_single_zero_specs: List[Dict[str, int]] = []
    n7_null_summary: Dict[str, Any] = {}

    for n in range(1, 8):
        iso_list, main_list = classify_latin_order(n)
        nf = math.factorial(n)
        cube = nf * nf * nf
        labeled_iso = sum(cube // aut for _, aut in iso_list)
        labeled_main = sum((6 * cube) // aut_p for _, aut_p, _ in main_list)
        if labeled_iso != labeled_main:
            raise AssertionError(f'Orbit sum mismatch at n={n}')
        reduced_cnt = labeled_iso // (nf * math.factorial(n - 1))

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
            spec = walsh_hadamard_spectrum(sq)
            t_val = spec['T']
            t_values.append(t_val)
            part_sz, _ = max_partial_transversal(sq)
            if part_sz < min_part:
                min_part = part_sz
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
            b_cnt = len(bachelor_cells(sq))
            if b_cnt > 0:
                bach_main += 1
                bach_iso += n_iso
            if b_cnt > max_bach:
                max_bach = b_cnt
            z_cnt = [spec['S_rc'], spec['S_rs'], spec['S_cs']].count(0)
            if z_cnt == 1:
                one_zero_sign += 1
                if n == 7:
                    n7_single_zero_specs.append(spec)
            elif z_cnt == 2:
                two_zero_sign += 1
            elif z_cnt == 3:
                three_zero_sign += 1

        census_rows.append({
            'n': n,
            'labeled': labeled_main,
            'reduced': reduced_cnt,
            'isotopy_classes': len(iso_list),
            'main_classes': len(main_list),
            't_min': min(t_values),
            't_max': max(t_values),
            'distinct_t': len(set(t_values)),
            'min_partial': min_part,
            'zero_t_main': zero_t_main,
            'odd_main': odd_main,
            'even_main': even_main,
            'odd_iso': odd_iso,
            'even_iso': even_iso,
            'bach_main': bach_main,
            'bach_iso': bach_iso,
            'max_bach': max_bach,
        })
        if n == 7:
            even_pos = sorted(t for t in set(t_values) if t % 2 == 0)
            n7_null_summary = {
                'one_zero_main': one_zero_sign,
                'two_zero_main': two_zero_sign,
                'three_zero_main': three_zero_sign,
                'min_even_t': even_pos[0],
                'even_distinct_count': len(even_pos),
                'single_zero_specs': sorted(
                    n7_single_zero_specs,
                    key=lambda d: d['T'],
                    reverse=True,
                ),
                'distinct_t_spectrum': sorted(set(t_values)),
            }

    z8 = cyclic_square(8)
    z8_t = count_transversals_mitm(z8)
    z8_part, _ = max_partial_transversal(z8)

    ext_wits = extremal_odd_witnesses_9_11_13()
    ext_counts = {
        name: count_transversals_mitm(sq) for name, sq in ext_wits.items()
    }

    wit_24, wit_16 = n7_total_sign_null_witnesses()
    spec_24 = walsh_hadamard_spectrum(wit_24)
    spec_16 = walsh_hadamard_spectrum(wit_16)
    spec_24['bachelor_cells'] = len(bachelor_cells(wit_24))
    spec_16['bachelor_cells'] = len(bachelor_cells(wit_16))
    spec_24['intercalates'] = count_intercalates(wit_24)
    spec_16['intercalates'] = count_intercalates(wit_16)

    lp_z4 = verify_clique_lp_duality(cyclic_square(4))
    lp_n6 = [verify_clique_lp_duality(sq) for sq in n6_notrans_squares]
    n6_intercalates = sorted(
        count_intercalates(sq) for sq in n6_notrans_squares
    )
    cg1_z4 = certify_z4_chvatal_gomory_bounds()

    return {
        's0_calibration': s0_counts,
        'z2_dichotomy': z2_rows,
        'f21': f21_summary,
        'hetero_15': {
            'order': 3 * 5,
            'lifted_count': len(lifted_15),
            'formula_lb': ext15_lb,
            'outer_t': count_transversals_mitm(z3),
            'z5_t': count_transversals_mitm(z5),
            'ng5_t': count_transversals_mitm(ng5),
        },
        'zp_radii': zp_radii,
        'census': census_rows,
        'n7_nullspace': n7_null_summary,
        'n7_wit24': spec_24,
        'n7_wit16': spec_16,
        'z8': {'T': z8_t, 'max_partial': z8_part},
        'extremal_odd': ext_counts,
        'lp_z4': lp_z4,
        'lp_n6_count': len(lp_n6),
        'lp_n6_opts': [int(item['primal_optimum'].numerator) for item in lp_n6],
        'lp_n6_int_nus': [int(item['integer_max_partial']) for item in lp_n6],
        'lp_n6_gaps': [int(item['integrality_gap'].numerator) for item in lp_n6],
        'n6_intercalates': n6_intercalates,
        'cg1_z4': cg1_z4,
    }
