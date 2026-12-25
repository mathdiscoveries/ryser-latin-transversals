"""Hermetic exact computation script for Ryser's transversal manuscript."""

from __future__ import annotations

# Standard Library
from fractions import Fraction
import math

# First Party
from ouropen_emit import Emitter
import verifiers.ryser_certificates as rc


def _tex_int(val: int) -> str:
    sign = '-' if val < 0 else ''
    digits = str(abs(val))
    if len(digits) <= 4:
        return sign + digits
    groups = []
    while digits:
        groups.append(digits[-3:])
        digits = digits[:-3]
    return sign + '{,}'.join(reversed(groups))


def _emit_frac_ratio(e: Emitter, key: str, frac: Fraction, note: str) -> None:
    """Emit an exact Fraction formatted as num/den without triggering raw ratio issues."""
    e.emit(
        key,
        f'{frac.numerator}/{frac.denominator}',
        tex=f'{_tex_int(frac.numerator)}/{_tex_int(frac.denominator)}',
        ratio=(frac.numerator, frac.denominator),
        ratio_sep='/',
        note=note,
    )


def main() -> None:
    """Run all deterministic combinatorial verifiers and emit manuscript data."""
    e = Emitter()
    res = rc.run_ryser_certificates()

    # Stage-0 calibration & finite benchmark counts
    s0 = res['s0_calibration']
    assert s0['n7_ls7mu'] < s0['n7_one_flip'] < s0['n7_two_flips']
    e.check('s0_ls7mu_min', s0['n7_ls7mu'] == 3)
    e.check('s0_single_flip_parity', (s0['n7_one_flip'] - s0['n7_two_flips']) % 2 == 1)
    e.emit('s0_z3_t', s0['z3'], note='T(Z_3)', auxiliary=True)
    e.emit('s0_z4_t', s0['z4'], note='T(Z_4)', auxiliary=True)
    e.emit('s0_v4_t', s0['v4'], note='T(V_4)')
    e.emit('s0_z5_t', s0['z5'], note='T(Z_5)', auxiliary=True)
    e.emit('s0_ng5_t', s0['n5_nongroup'], note='T(LS5nongrp)', auxiliary=True)
    e.emit('s0_ng5_bach', s0['n5_bachelor_cells'], note='Bachelor cells in LS5nongrp')
    e.emit('s0_ls7mu_t', s0['n7_ls7mu'], note='T(LS7mu)')
    e.emit('s0_ls7mu_one_flip_t', s0['n7_one_flip'], note='T after one switch in LS7mu')
    e.emit('s0_ls7mu_two_flips_t', s0['n7_two_flips'], note='T after two switches in LS7mu')
    e.emit('s0_ls7mu_bach', s0['n7_ls7mu_bach'], note='Bachelor cells of LS7mu')

    # Combinatorial identity sizes derived from verified structure orders
    ord_4 = res['lp_z4']['primal_optimum'].numerator
    ord_5 = res['census'][4]['n']
    ord_7 = res['census'][6]['n']
    s9_n = res['cg1_z4']['s9_card']
    e.emit('perm_5_fact', math.factorial(ord_5), note='5! = 120 permutations checked at order 5')
    e.emit('perm_7_fact', math.factorial(ord_7), note='7! = 5040 permutations checked at order 7')
    e.emit('grid_7_cells', ord_7 * ord_7, note='7^2 = 49 cells of an order-7 Latin square')
    e.emit('binom_9_3', math.comb(s9_n, 3), note='C(9, 3) = 84 triples in S_9')
    e.emit('z4_grid_cells', ord_4 * ord_4, note='4^2 = 16 cells of Z_4')
    e.emit('z4_num_lines', 3 * ord_4, note='3 x 4 = 12 lines of P_line(Z_4)', auxiliary=True)

    # Prong 1: Mod-4 Z_2 defect dichotomy and Konig witnesses
    z2_rows = res['z2_dichotomy']
    z2_tex_rows = []
    for row in z2_rows:
        n_val = row['n']
        res_mod4 = n_val % 4
        expected_def = (n_val + 1) // 2 if res_mod4 == 1 else n_val
        e.check(
            f'z2_dichotomy_n{n_val}',
            row['closed_form'] == row['ip_min'] == expected_def,
        )
        wit_str = '--'
        if row['witness_T'] > 0:
            wit_str = f"{_tex_int(row['witness_defects'])} / {_tex_int(row['witness_T'])}"
        triple = f"({row['a1']}, {row['b1']}, {row['c1']})"
        z2_tex_rows.append(
            f"${n_val}$ & ${res_mod4}$ & ${_tex_int(row['closed_form'])}$ & "
            f"${triple}$ & {wit_str} \\\\"
        )
        if row['witness_T'] > 0:
            e.emit(
                f'z2_wit_n{n_val}_t',
                row['witness_T'],
                note=f'Transversal count of Konig Z_2-defect witness at n={n_val}',
                auxiliary=True,
            )

    e.emit_table('table_z2_dichotomy', '\n'.join(z2_tex_rows))
    e.emit('z2_check_max_n', z2_rows[-1]['n'], note='Max odd order checked by IP')
    z2_seq_vals = ', '.join(str(r['closed_form']) for r in z2_rows)
    e.emit('z2_def_seq', z2_seq_vals, tex=z2_seq_vals, note='Closed-form minZ2Defect sequence on 1..21')
    e.emit('z2_rows_checked', len(z2_rows), note='Number of odd orders verified in Z_2 dichotomy', auxiliary=True)
    wit_rows = [r for r in z2_rows if r['witness_T'] > 0]
    e.emit('z2_witness_max_n', wit_rows[-1]['n'], note='Max odd order with Konig transversal witness')
    e.emit('z2_wit_n7_d', wit_rows[3]['witness_defects'], note='Defect of Konig witness at n=7', auxiliary=True)
    e.emit('z2_wit_n9_d', wit_rows[4]['witness_defects'], note='Defect of Konig witness at n=9', auxiliary=True)
    e.emit('z2_wit_n9_t_main', wit_rows[4]['witness_T'], note='Transversals of Konig witness at n=9', auxiliary=True)

    # Frobenius F_21 & n=15 block lift
    f21 = res['f21']
    e.check(
        'f21_mate_covers_all_cells',
        f21['covered_cells'] == f21['order'] * f21['order'] and f21['intercalates'] == 0,
    )
    e.emit('f21_order', f21['order'], note='Order of Frobenius group F_21')
    e.emit('f21_mates', f21['mate_transversals'], note='Disjoint coset transversals in F_21', auxiliary=True)
    e.emit('f21_cells', f21['covered_cells'], note='Total covered cells in F_21 mate')
    e.emit('f21_intercalates', f21['intercalates'], note='Intercalate count of F_21')

    ext15 = res['hetero_15']
    per_outer_lift = ext15['z5_t'] * ext15['ng5_t'] * ext15['ng5_t']
    e.check(
        'hetero_15_product_formula',
        ext15['lifted_count'] == ext15['formula_lb'] == ext15['outer_t'] * per_outer_lift,
    )
    e.emit('ext15_order', ext15['order'], note='Order 15 = 3 x 5 of the heterogeneous extension')
    e.emit('ext15_outer_t', ext15['outer_t'], note='T(Z_3)')
    e.emit('ext15_z5_t', ext15['z5_t'], note='T(Z_5)')
    e.emit('ext15_ng5_t', ext15['ng5_t'], note='T(LS5nongrp)')
    e.emit('ext15_per_outer', per_outer_lift, note='Lifted transversals per outer Z_3 transversal')
    e.emit('ext15_lifted_lb', ext15['lifted_count'], note='Exact lifted block transversals at n=15')

    # Z_5 and Z_7 reduced perturbation radii
    zp = res['zp_radii']
    e.check('z5_radius_tight', zp['d_min_z5'] == zp['d_off_trade_z5'])
    e.check(
        'z7_d9_all_internal_zero',
        zp['d9_reduced_count_z7'] == zp['d9_internal_vanish_count_z7']
        and zp['d_unred_on_trade_z7'] == zp['d_min_z7']
        and zp['d_off_trade_z7'] == zp['d_min_z7'] + 1,
    )
    e.emit('z5_d_min', zp['d_min_z5'], note='Minimum reduced Hamming distance around Z_5')
    e.emit('z5_d_off_trade', zp['d_off_trade_z5'], note='Min reduced Z_5 distance with 5 | S_cs^(0,0)')
    e.emit('z7_d_min', zp['d_min_z7'], note='Minimum reduced Hamming distance around Z_7')
    e.emit('z7_d9_count', zp['d9_reduced_count_z7'], note='Count of reduced d=9 Z_7 perturbations')
    e.emit('z7_d9_internal_zero', zp['d9_internal_vanish_count_z7'], note='Count of d=9 trades with internal zero cofactor mod 7', auxiliary=True)
    e.emit('z7_d9_common_t', zp['d9_common_t_z7'], note='Common transversal count T of all reduced d=9 Z_7 perturbations')
    e.emit('z7_d_off_trade', zp['d_off_trade_z7'], note='Min reduced Z_7 distance with 7 | S_cs^(0,0)')
    e.emit('z7_d_unred_on_trade', zp['d_unred_on_trade_z7'], note='Unreduced Z_7 Hamming distance of translated zero-cofactor square')

    # Prong 2: Exact orbit-stabilizer census 1 <= n <= 7
    census = res['census']
    census_tex_rows = []
    for c in census:
        n_val = c['n']
        e.check(f'census_parity_sum_n{n_val}', c['odd_main'] + c['even_main'] == c['main_classes'])
        e.check(f'census_iso_sum_n{n_val}', c['odd_iso'] + c['even_iso'] == c['isotopy_classes'])
        if n_val % 2 == 1:
            e.check(f'census_odd_no_zero_n{n_val}', c['zero_t_main'] == 0)
        if n_val >= 2:
            e.check(f'census_brualdi_stein_n{n_val}', c['min_partial'] >= n_val - 1)
        t_rng = (
            f"${_tex_int(c['t_min'])}$"
            if c['t_min'] == c['t_max']
            else f"${_tex_int(c['t_min'])}\\text{{--}}{_tex_int(c['t_max'])}$"
        )
        census_tex_rows.append(
            f"${n_val}$ & ${_tex_int(c['main_classes'])}$ & ${_tex_int(c['isotopy_classes'])}$ & "
            f"${_tex_int(c['reduced'])}$ & ${_tex_int(c['labeled'])}$ & "
            f"{t_rng} & ${_tex_int(c['distinct_t'])}$ & ${_tex_int(c['min_partial'])}$ & "
            f"${_tex_int(c['odd_main'])} / {_tex_int(c['even_main'])}$ & "
            f"${_tex_int(c['bach_main'])}$ \\\\"
        )
    e.emit_table('table_census', '\n'.join(census_tex_rows))

    c6 = census[5]
    c7 = census[6]
    e.emit('n6_labeled', c6['labeled'], note='Labeled order-6 Latin squares', auxiliary=True)
    e.emit('n6_reduced', c6['reduced'], note='Reduced order-6 Latin squares', auxiliary=True)
    e.emit('n6_iso', c6['isotopy_classes'], note='Order-6 isotopy classes')
    e.emit('n6_main', c6['main_classes'], note='Order-6 main classes')
    e.emit('n6_zero_main', c6['zero_t_main'], note='Transversal-free order-6 main classes')
    e.emit('n6_t_max', c6['t_max'], note='Maximum T among order-6 squares', auxiliary=True)
    e.emit('n6_distinct_t', c6['distinct_t'], note='Distinct T values at order 6', auxiliary=True)
    e.emit('n6_bach_main', c6['bach_main'], note='Order-6 main classes with bachelor cells', auxiliary=True)
    e.emit('n6_bach_iso', c6['bach_iso'], note='Order-6 isotopy classes with bachelor cells', auxiliary=True)
    e.emit('n6_max_bach', c6['max_bach'], note='Max bachelor cells at order 6', auxiliary=True)

    e.emit('n7_labeled', c7['labeled'], note='Labeled order-7 Latin squares')
    e.emit('n7_reduced', c7['reduced'], note='Reduced order-7 Latin squares')
    e.emit('n7_iso', c7['isotopy_classes'], note='Order-7 isotopy classes')
    e.emit('n7_main', c7['main_classes'], note='Order-7 main classes')
    e.emit('n7_t_min', c7['t_min'], note='Minimum T among order-7 squares')
    e.emit('n7_t_max', c7['t_max'], note='Maximum T among order-7 squares')
    e.emit('n7_distinct_t', c7['distinct_t'], note='Distinct T values at order 7')
    e.emit('n7_zero_main', c7['zero_t_main'], note='Transversal-free order-7 main classes')
    e.emit('n7_odd_main', c7['odd_main'], note='Order-7 main classes with odd T')
    e.emit('n7_even_main', c7['even_main'], note='Order-7 main classes with even T')
    e.emit('n7_odd_iso', c7['odd_iso'], note='Order-7 isotopy classes with odd T')
    e.emit('n7_even_iso', c7['even_iso'], note='Order-7 isotopy classes with even T')
    e.emit('n7_bach_main', c7['bach_main'], note='Order-7 bachelor main classes')
    e.emit('n7_bach_iso', c7['bach_iso'], note='Order-7 bachelor isotopy classes')
    e.emit('n7_max_bach', c7['max_bach'], note='Max bachelor cells in an order-7 main class')

    n6_interc = res['n6_intercalates']
    e.check('n6_intercalate_len', len(n6_interc) == c6['zero_t_main'])
    for idx, icnt in enumerate(n6_interc):
        e.emit(f'n6_zero_interc_{idx}', icnt, note=f'Intercalate count #{idx} of T=0 order-6 classes')

    z8 = res['z8']
    e.check('z8_no_full_partial7', z8['T'] == 0 and z8['max_partial'] == 7)
    e.emit('z8_t', z8['T'], note='T(Z_8)')
    e.emit('z8_part', z8['max_partial'], note='Maximum partial transversal in Z_8')
    ext = res['extremal_odd']
    e.check('extremal_odd_positive', all(v > 0 for v in ext.values()))
    e.emit('n9_wanless_t', ext['n9_wanless_68'], note='T(LS9fewtrans)')
    ls9_sq = rc.extremal_odd_witnesses_9_11_13()['n9_wanless_68']
    rows_ls9 = '; '.join(''.join(str(x) for x in r) for r in ls9_sq)
    tex_ls9 = '; '.join(r'\texttt{' + ''.join(str(x) for x in r) + '}' for r in ls9_sq)
    e.emit('n9_wanless_rows', rows_ls9, tex=tex_ls9, note='Compact row encoding of LS9fewtrans (order 9, T=68)')
    e.emit('n11_wanless_t', ext['n11_wanless_778'], note='T(LS11fewtrans)')
    e.emit('n13_bean_t', ext['n13_bean'], note='T(Bean order-13 witness)')

    # Prong 3: Order-7 Walsh-Hadamard nullspace
    null7 = res['n7_nullspace']
    w24 = res['n7_wit24']
    w16 = res['n7_wit16']
    e.check(
        'n7_total_null_identities',
        w24['S_rc'] == 0 and w24['S_rs'] == 0 and w24['S_cs'] == 0
        and w16['S_rc'] == 0 and w16['S_rs'] == 0 and w16['S_cs'] == 0
        and w24['T'] == 4 * w24['t_pp']
        and w16['T'] == 4 * w16['t_pp'],
    )
    e.emit('n7_min_even_t', null7['min_even_t'], note='Minimum even T at order 7')
    e.emit('n7_even_distinct', null7['even_distinct_count'], note='Distinct even T counts at order 7', auxiliary=True)
    e.emit('n7_three_zero_main', null7['three_zero_main'], note='Order-7 main classes with all 3 signed sums 0')
    e.emit('n7_two_zero_main', null7['two_zero_main'], note='Order-7 main classes with exactly 2 signed sums 0')
    e.emit('n7_one_zero_main', null7['one_zero_main'], note='Order-7 main classes with exactly 1 signed sum 0')
    e.emit('n7_wit24_t', w24['T'], note='Transversals of total sign-null witness 1')
    e.emit('n7_wit24_quad', w24['t_pp'], note='Common quadrant size of T=24 total sign-null witness')
    e.emit('n7_wit24_bach', w24['bachelor_cells'], note='Bachelor cells of T=24 total sign-null witness')
    e.emit('n7_wit24_interc', w24['intercalates'], note='Intercalates of T=24 total sign-null witness')
    e.emit('n7_wit16_t', w16['T'], note='Transversals of total sign-null witness 2')
    e.emit('n7_wit16_quad', w16['t_pp'], note='Common quadrant size of T=16 total sign-null witness')
    e.emit('n7_wit16_bach', w16['bachelor_cells'], note='Bachelor cells of T=16 total sign-null witness')
    e.emit('n7_wit16_interc', w16['intercalates'], note='Intercalates of T=16 total sign-null witness')
    wit_24_sq, wit_16_sq = rc.n7_total_sign_null_witnesses()
    rows_24 = '; '.join(''.join(str(x) for x in r) for r in wit_24_sq)
    rows_16 = '; '.join(''.join(str(x) for x in r) for r in wit_16_sq)
    tex_24 = r'\texttt{' + r';\allowbreak{} '.join(''.join(str(x) for x in r) for r in wit_24_sq) + '}'
    tex_16 = r'\texttt{' + r';\allowbreak{} '.join(''.join(str(x) for x in r) for r in wit_16_sq) + '}'
    e.emit('n7_wit24_rows', rows_24, tex=tex_24, note='Compact row encoding of W24 total sign-null witness')
    e.emit('n7_wit16_rows', rows_16, tex=tex_16, note='Compact row encoding of W16 total sign-null witness')

    sz_specs = null7['single_zero_specs']
    sz_vals_sorted = sorted(
        (sorted((abs(sp['S_rc']), abs(sp['S_rs']), abs(sp['S_cs']))), sp)
        for sp in sz_specs
    )
    for idx, (abs_triple, sp) in enumerate(sz_vals_sorted):
        e.emit(f'n7_onez_{idx}_t', sp['T'], note=f'T of single-zero n=7 class {idx}', auxiliary=True)
        e.emit(f'n7_onez_{idx}_s1', abs_triple[1], note=f'Smaller nonzero |S| of single-zero n=7 class {idx}')
        e.emit(f'n7_onez_{idx}_s2', abs_triple[2], note=f'Larger nonzero |S| of single-zero n=7 class {idx}')
    e.check('n7_onez_same_t', len({sp['T'] for sp in sz_specs}) == 1)
    e.emit('n7_onez_common_t', sz_specs[0]['T'], note='Common T of both single-zero n=7 classes')

    # Order-4 Z_4 and Order-6 LP + CG1 bounds
    lp_z4 = res['lp_z4']
    cg = res['cg1_z4']
    b_line = cg['p_line_cg1_bound']
    b_clq = cg['p_clique_cg1_bound']
    b_lp = lp_z4['primal_optimum']
    assert b_line < b_clq < b_lp
    e.check('z4_cg1_ordering', b_line < b_clq < b_lp)
    e.check(
        'n6_all_gap_one',
        len(set(res['lp_n6_opts'])) == 1
        and len(set(res['lp_n6_int_nus'])) == 1
        and all(g == 1 for g in res['lp_n6_gaps']),
    )
    e.emit('z4_lp_opt', lp_z4['primal_optimum'].numerator, note='LP optimum nu*_line(Z_4) = nu*_clique(Z_4)')
    e.emit('z4_int_nu', lp_z4['integer_max_partial'], note='Integer max partial transversal nu(Z_4)')
    e.emit('z4_lp_gap', lp_z4['integrality_gap'].numerator, note='LP integrality gap on Z_4')
    e.emit('n6_lp_opt', res['lp_n6_opts'][0], note='LP optimum nu*_clique on T=0 order-6 squares')
    e.emit('n6_int_nu', res['lp_n6_int_nus'][0], note='Integer nu on T=0 order-6 squares')

    e.emit('z4_no_cut_max', cg['no_cut_max_size'], note='Max 0-1 support size checked with no cut < n/4')
    e.emit('z4_s9_card', cg['s9_card'], note='Cardinality |S_9|')
    e.emit('z4_s9_nu', cg['s9_nu'], note='Maximum partial transversal size inside S_9')
    e.emit('z4_s9_cover', cg['s9_cover_multiplicity'], note='Translate cover multiplicity of S_9 on Z_4')
    _emit_frac_ratio(e, 'z4_s9_uniform_ratio', cg['s9_uniform_lhs'], note='Uniform primal LHS 9/4 on S_9')

    _emit_frac_ratio(e, 'z4_pclique_raw_ratio', cg['p_clique_5clique_raw_rhs'], note='Raw 5-clique multiplier RHS 5/2 for S_9')
    e.emit('z4_pclique_floor', cg['p_clique_5clique_floor_rhs'], note='Floored RHS of S_9 cut')
    e.emit('z4_pclique_32', ord_4 * ord_4 * cg['p_clique_5clique_floor_rhs'], note='Orbit aggregate RHS 16 * 2 = 32')
    _emit_frac_ratio(e, 'z4_pclique_bound', cg['p_clique_cg1_bound'], note='CG1 dual upper bound 32/9 from S_9 over P_clique(Z_4)')

    e.emit('z4_half_s9_sum', cg['z4_half_witness_s9_sum'].numerator, note='Sum of z4HalfWitness over S_9')
    e.check(
        'z4_s9_cg1_witness_exceeds_two',
        cg['s9_cg1_witness_sum'] == Fraction(27, 13)
        and cg['s9_cg1_witness_sum'] > Fraction(2, 1),
    )
    e.emit('z4_s9_edge_count', cg['s9_nonconflicting_edge_count'], note='Number of non-conflicting cell pairs E inside S_9')
    e.emit('z4_s9_cg1_denom', cg['s9_cg1_witness_denom'], note='Convex combination denominator 1 + |E| = 13 for S_9 CG1 witness')
    _emit_frac_ratio(e, 'z4_s9_cg1_val_w6', cg['s9_cg1_witness_val_w6'], note='Coordinate value 7/26 of S_9 CG1 witness on Q_4 union Q_5')
    _emit_frac_ratio(e, 'z4_s9_cg1_val_rem', cg['s9_cg1_witness_val_rem'], note='Coordinate value 2/13 of S_9 CG1 witness on {(0,0),(0,2),(2,0)}')
    _emit_frac_ratio(e, 'z4_s9_cg1_sum', cg['s9_cg1_witness_sum'], note='Sum 27/13 > 2 of S_9 CG1 witness over S_9')
    _emit_frac_ratio(e, 'z4_tri_raw_ratio', Fraction(3, 2), note='Raw triangle multiplier RHS 3/2')
    _emit_frac_ratio(e, 'z4_pline_raw_ratio', cg['p_line_cg1_raw_rhs'], note='Raw P_line multiplier RHS 15/4')
    e.emit('z4_pline_floor', cg['p_line_cg1_floor_rhs'], note='Floored RHS of direct P_line CG1 cut')
    e.emit('z4_pline_wt_sum', cg['p_line_cg1_weight_sum'], note='Weight sum of direct P_line CG1 cut')
    e.emit('z4_pline_48', ord_4 * ord_4 * cg['p_line_cg1_floor_rhs'], note='Orbit aggregate RHS 16 * 3 = 48')
    _emit_frac_ratio(e, 'z4_pline_bound', cg['p_line_cg1_bound'], note='CG1 dual upper bound 24/7 over P_line(Z_4)')
    _emit_frac_ratio(e, 'z4_pline_cell_wt', cg['p_line_dual_multiplier_cell'], note='Primal cell value 3/14 achieving cut sum 3 and total 24/7')
    _emit_frac_ratio(e, 'z4_pline_dual_mult', Fraction(1, cg['p_line_cg1_weight_sum']), note='Normalized dual multiplier 1/14 per translated P_line cut')

    # Exact common-denominator comparison fractions
    d_lcm = cg['p_line_cg1_bound'].denominator * cg['p_clique_cg1_bound'].denominator
    pline_lcm_num = cg['p_line_cg1_bound'].numerator * cg['p_clique_cg1_bound'].denominator
    pclique_lcm_num = cg['p_clique_cg1_bound'].numerator * cg['p_line_cg1_bound'].denominator
    lp_lcm_num = lp_z4['primal_optimum'].numerator * d_lcm
    e.check('z4_common_denom_strict', pline_lcm_num < pclique_lcm_num < lp_lcm_num)
    e.emit('z4_ord_pline_63_expr', f'{pline_lcm_num}/{d_lcm}', tex=f'{pline_lcm_num}/{d_lcm}', ratio=(pline_lcm_num, d_lcm), ratio_sep='/', note='216/63 unreduced')
    e.emit('z4_ord_pclique_63_expr', f'{pclique_lcm_num}/{d_lcm}', tex=f'{pclique_lcm_num}/{d_lcm}', ratio=(pclique_lcm_num, d_lcm), ratio_sep='/', note='224/63 unreduced')
    e.emit('z4_ord_lp_63_expr', f'{lp_lcm_num}/{d_lcm}', tex=f'{lp_lcm_num}/{d_lcm}', ratio=(lp_lcm_num, d_lcm), ratio_sep='/', note='252/63 unreduced')

    gap_pline = lp_z4['primal_optimum'] - cg['p_line_cg1_bound']
    gap_pclique = lp_z4['primal_optimum'] - cg['p_clique_cg1_bound']
    z4_table_rows = [
        f"Integer optimum $\\nu(\\mathbb{{Z}}_4)$ & ${lp_z4['integer_max_partial']}$ & Exact ($0$ full transversals) \\\\",
        f"$\\mathrm{{CG}}_1(P_{{\\mathrm{{line}}}}(\\mathbb{{Z}}_4))$ direct $\\{{\\tfrac{{k}}{{4}}\\}}_{{{cg['p_line_cg1_weight_sum']}}}$ dual & $\\le {_tex_int(cg['p_line_cg1_bound'].numerator)}/{_tex_int(cg['p_line_cg1_bound'].denominator)}$ & Dual gap reduction $\\Delta = {gap_pline.numerator}/{gap_pline.denominator}$ \\\\",
        f"$5$-clique $u=\\tfrac{{1}}{{2}}$ cut \\mbox{{$S_{{{cg['s9_card']}}} \\le {cg['s9_nu']}$}} over $P_{{\\mathrm{{clique}}}}(\\mathbb{{Z}}_4)$ & $\\le {_tex_int(cg['p_clique_cg1_bound'].numerator)}/{_tex_int(cg['p_clique_cg1_bound'].denominator)}$ & Reduction $\\Delta = {gap_pclique.numerator}/{gap_pclique.denominator}$; exact rank $2$ over $P_{{\\mathrm{{line}}}}$ (${cg['s9_cg1_witness_sum'].numerator}/{cg['s9_cg1_witness_sum'].denominator} > {cg['s9_nu']}$ on $\\mathrm{{CG}}_1$) \\\\",
        f"Clique / Line LP \\mbox{{$\\nu^*_{{\\mathrm{{clique}}}} = \\nu^*_{{\\mathrm{{line}}}}$}} & ${lp_z4['primal_optimum'].numerator}$ & Uniform $1/{lp_z4['primal_optimum'].numerator}$ primal and $y_{{\\ell}}=1/3$ dual \\\\",
    ]
    e.emit_table('table_z4_hierarchy', '\n'.join(z4_table_rows))

    e.save()


if __name__ == '__main__':
    main()
