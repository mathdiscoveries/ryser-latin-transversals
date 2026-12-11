#!/usr/bin/env python3
"""Stage S0 calibration and planted-variant gate for Pod 20 (Ryser)."""

# Standard Library
import argparse
import json
import sys
from typing import Dict, List, Optional, Sequence, Tuple

Square = List[List[int]]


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


def count_transversals_dp(square: Sequence[Sequence[int]]) -> int:
    """Count full transversals via exact (col_mask, sym_mask) integer DP."""
    validate_latin_square(square)
    n = len(square)
    full = (1 << n) - 1
    dp: Dict[Tuple[int, int], int] = {(0, 0): 1}
    for r in range(n):
        row = square[r]
        nxt: Dict[Tuple[int, int], int] = {}
        for (cmask, smask), ways in dp.items():
            rem = full ^ cmask
            while rem:
                bit = rem & -rem
                rem ^= bit
                col = bit.bit_length() - 1
                sbit = 1 << row[col]
                if not (smask & sbit):
                    key = (cmask | bit, smask | sbit)
                    nxt[key] = nxt.get(key, 0) + ways
        dp = nxt
    return dp.get((full, full), 0)


def ryser_permanent_01(rows_mask: Sequence[int], n: int) -> int:
    """Compute exact permanent of an n x n (0, 1)-matrix via Ryser IE."""
    total = 0
    limit = 1 << n
    for subset in range(1, limit):
        pop = subset.bit_count()
        prod = 1
        for rmask in rows_mask:
            row_sum = (rmask & subset).bit_count()
            if row_sum == 0:
                prod = 0
                break
            prod *= row_sum
        if (n - pop) % 2 == 1:
            total -= prod
        else:
            total += prod
    return total


def count_transversals_ryser_ie(
    square: Sequence[Sequence[int]],
    use_alternating_sign: bool = True,
) -> int:
    """Count transversals via symbol-subset IE over 0-1 permanents."""
    validate_latin_square(square)
    n = len(square)
    limit = 1 << n
    total = 0
    for sym_mask in range(1, limit):
        rows_mask = []
        for r in range(n):
            rmask = 0
            for c in range(n):
                if (sym_mask >> square[r][c]) & 1:
                    rmask |= 1 << c
            rows_mask.append(rmask)
        perm_val = ryser_permanent_01(rows_mask, n)
        if use_alternating_sign and (n - sym_mask.bit_count()) % 2 == 1:
            total -= perm_val
        else:
            total += perm_val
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
    for col_perm, _ in out:
        verify_transversal_witness(square, col_perm)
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


def bachelor_cells(square: Sequence[Sequence[int]]) -> List[Tuple[int, int]]:
    """Return sorted list of cells (r, c) lying in zero full transversals."""
    n = len(square)
    covered = set()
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
    rows_used = [cell[0] for cell in best_cells]
    cols_used = [cell[1] for cell in best_cells]
    syms_used = [cell[2] for cell in best_cells]
    if (
        len(set(rows_used)) != len(best_cells)
        or len(set(cols_used)) != len(best_cells)
        or len(set(syms_used)) != len(best_cells)
    ):
        raise AssertionError('Invalid partial transversal witness')
    for r, c, s in best_cells:
        if square[r][c] != s:
            raise AssertionError('Partial transversal symbol mismatch')
    return len(best_cells), best_cells


def verify_delta_obstruction(
    square: Sequence[Sequence[int]],
    modulus: int,
    alpha: Sequence[int],
    beta: Sequence[int],
    gamma: Sequence[int],
) -> Dict[str, int]:
    """Verify an exact zero-defect Delta-lemma obstruction modulo modulus."""
    validate_latin_square(square)
    n = len(square)
    if modulus < 2:
        raise ValueError('Modulus must be >= 2')
    if len(alpha) != n or len(beta) != n or len(gamma) != n:
        raise ValueError('Colourings must have length n')
    defects = 0
    for r in range(n):
        for c in range(n):
            delta = (alpha[r] + beta[c] - gamma[square[r][c]]) % modulus
            if delta != 0:
                defects += 1
    target = (sum(alpha) + sum(beta) - sum(gamma)) % modulus
    if defects != 0:
        raise ValueError(f'Delta colouring has {defects} nonzero defect cells')
    if target == 0:
        raise ValueError('Delta target residue is 0; no obstruction certified')
    return {'modulus': modulus, 'defects': defects, 'target_residue': target}


def run_calibration() -> Dict[str, object]:
    """Execute all Stage S0 calibration checks and return receipt dict."""
    n7_min = n7_minimum_square()
    n7_flip1 = switch_intercalate(n7_min, 1, 2, 3, 6)
    n7_even = switch_intercalate(n7_flip1, 3, 4, 5, 6)

    cases = [
        ('z3_cyclic', cyclic_square(3), 3, 3),
        ('z4_cyclic', cyclic_square(4), 0, 3),
        ('v4_klein', klein_four_square(), 8, 4),
        ('z5_cyclic', cyclic_square(5), 15, 5),
        ('n5_nongroup', n5_nongroup_square(), 3, 5),
        ('n7_ls7mu_min', n7_min, 3, 7),
        ('n7_one_flip', n7_flip1, 21, 7),
        ('n7_even_pos', n7_even, 30, 7),
    ]

    results: Dict[str, object] = {}
    for name, sq, exp_t, exp_part in cases:
        dp_t = count_transversals_dp(sq)
        ie_t = count_transversals_ryser_ie(sq)
        spec = walsh_hadamard_spectrum(sq)
        part_sz, _ = max_partial_transversal(sq)
        bach = bachelor_cells(sq)
        if dp_t != exp_t or ie_t != exp_t or spec['T'] != exp_t:
            raise AssertionError(
                f'{name}: count mismatch dp={dp_t} ie={ie_t} '
                f'enum={spec["T"]} expected={exp_t}'
            )
        if part_sz != exp_part:
            raise AssertionError(
                f'{name}: max partial {part_sz} != expected {exp_part}'
            )
        results[name] = {
            'order': len(sq),
            'transversals': dp_t,
            'max_partial': part_sz,
            'bachelor_cell_count': len(bach),
            'walsh_hadamard': spec,
        }

    # Verify specific structural assertions pre-registered in S0 charter.
    z4_delta = verify_delta_obstruction(
        cyclic_square(4),
        4,
        [0, 1, 2, 3],
        [0, 1, 2, 3],
        [0, 1, 2, 3],
    )
    n5_bach = results['n5_nongroup']
    assert isinstance(n5_bach, dict)
    if int(n5_bach['bachelor_cell_count']) == 0:
        raise AssertionError('n5_nongroup must be an odd bachelor witness')

    even_7_t = count_transversals_dp(n7_even)
    if even_7_t <= 0 or even_7_t % 2 != 0:
        raise AssertionError('n7_even_pos must have positive even T(L)')

    if (count_transversals_dp(n7_flip1) - even_7_t) % 2 == 0:
        raise AssertionError('Single 2x2 flip must change parity mod 2')

    return {
        'stage': 'S0',
        'pod': 'ryser-latin-transversals',
        'status': 'PASS',
        'cases': results,
        'z4_delta_obstruction': z4_delta,
        'parity_counterexample_n7': {
            'square': n7_even,
            'transversals': even_7_t,
            'refutes_odd_parity_strengthening': True,
        },
        'planted_variants_available': list(PLANTED_VARIANTS),
    }


def _plant_ryser_odd_parity_strengthening() -> None:
    receipt = run_calibration()
    cases = receipt['cases']
    assert isinstance(cases, dict)
    for name, info in cases.items():
        assert isinstance(info, dict)
        order = int(info['order'])
        t_val = int(info['transversals'])
        if order % 2 == 1 and t_val % 2 == 0:
            raise AssertionError(
                f'False parity claim refuted by {name}: n={order}, T={t_val}'
            )


def _plant_intercalate_preserves_parity() -> None:
    sq_a = switch_intercalate(n7_minimum_square(), 1, 2, 3, 6)
    sq_b = switch_intercalate(sq_a, 3, 4, 5, 6)
    ta = count_transversals_dp(sq_a)
    tb = count_transversals_dp(sq_b)
    if ta % 2 != tb % 2:
        raise AssertionError(
            f'Intercalate parity invariance refuted: {ta} -> {tb}'
        )


def _plant_z4_spurious_transversal() -> None:
    verify_transversal_witness(cyclic_square(4), [0, 1, 2, 3])


def _plant_corrupted_latin_row() -> None:
    bad = cyclic_square(5)
    bad[2][3] = bad[2][0]
    validate_latin_square(bad)


def _plant_wrong_z5_count() -> None:
    actual = count_transversals_dp(cyclic_square(5))
    if actual != 13:
        raise AssertionError(f'Planted T(Z_5)=13 refuted: actual={actual}')


def _plant_broken_ryser_ie_sign() -> None:
    sq = cyclic_square(5)
    dp_val = count_transversals_dp(sq)
    broken_ie = count_transversals_ryser_ie(sq, use_alternating_sign=False)
    if dp_val != broken_ie:
        raise AssertionError(
            f'Broken IE sign caught: dp={dp_val} != broken_ie={broken_ie}'
        )


def _plant_odd_zero_defect_delta() -> None:
    verify_delta_obstruction(
        cyclic_square(5),
        5,
        [0, 1, 2, 3, 4],
        [0, 1, 2, 3, 4],
        [0, 1, 2, 3, 4],
    )


PLANTED_VARIANTS = {
    'ryser_odd_parity_strengthening': _plant_ryser_odd_parity_strengthening,
    'intercalate_preserves_parity': _plant_intercalate_preserves_parity,
    'z4_spurious_transversal': _plant_z4_spurious_transversal,
    'corrupted_latin_row': _plant_corrupted_latin_row,
    'wrong_z5_count': _plant_wrong_z5_count,
    'broken_ryser_ie_sign': _plant_broken_ryser_ie_sign,
    'odd_zero_defect_delta': _plant_odd_zero_defect_delta,
}


def build_parser() -> argparse.ArgumentParser:
    """Build CLI argument parser with single-letter short aliases."""
    parser = argparse.ArgumentParser(
        description='Stage S0 calibration verifier for Ryser transversals.'
    )
    parser.add_argument(
        '-o',
        '--output',
        type=str,
        default=None,
        help='Write JSON calibration receipt to this path.',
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
        help='List all available planted false variants and exit.',
    )
    parser.add_argument(
        '-q',
        '--quiet',
        action='store_true',
        help='Suppress stdout summary on normal calibration run.',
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

    receipt = run_calibration()
    payload = json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False)
    if args.output is not None:
        with open(args.output, 'w', encoding='utf-8') as handle:
            handle.write(payload + '\n')
    if not args.quiet:
        print(payload)
    return 0


if __name__ == '__main__':
    sys.exit(main())
