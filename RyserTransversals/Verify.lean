/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RyserTransversals

/-!
# Six-Module Implementation Audit for `RyserTransversals`

Audits the 247 explicitly queried declarations (structures, definitions, instances,
and theorems) across the 6 implementation modules (`Defs.lean` plus the 5 proof
modules; excluding `Sanity.lean` and auto-generated public structure projections such
as `LatinSquare.entry`, `F21.u`, and `Intercalate.r1`) of `RyserTransversals` via
`#check` and `#print axioms`, including all 70 compared theorems declared in
`Challenge.lean`.
Generated and checked by AI systems.
-/

/-! ## Group 1: Foundations (`Defs.lean` [18] + `Basic.lean` [57] = 75 explicitly queried declarations) -/

#check @RyserTransversals.LatinSquare
#print axioms RyserTransversals.LatinSquare
#check @RyserTransversals.LatinSquare.ext
#print axioms RyserTransversals.LatinSquare.ext
#check @RyserTransversals.LatinSquare.ofInjective
#print axioms RyserTransversals.LatinSquare.ofInjective
#check @RyserTransversals.LatinSquare.row_injective
#print axioms RyserTransversals.LatinSquare.row_injective
#check @RyserTransversals.LatinSquare.row_surjective
#print axioms RyserTransversals.LatinSquare.row_surjective
#check @RyserTransversals.LatinSquare.col_injective
#print axioms RyserTransversals.LatinSquare.col_injective
#check @RyserTransversals.LatinSquare.col_surjective
#print axioms RyserTransversals.LatinSquare.col_surjective
#check @RyserTransversals.LatinSquare.rowEquiv
#print axioms RyserTransversals.LatinSquare.rowEquiv
#check @RyserTransversals.LatinSquare.colEquiv
#print axioms RyserTransversals.LatinSquare.colEquiv
#check @RyserTransversals.LatinSquare.rowEquiv_apply
#print axioms RyserTransversals.LatinSquare.rowEquiv_apply
#check @RyserTransversals.LatinSquare.colEquiv_apply
#print axioms RyserTransversals.LatinSquare.colEquiv_apply
#check @RyserTransversals.LatinSquare.IsReduced
#print axioms RyserTransversals.LatinSquare.IsReduced
#check @RyserTransversals.LatinSquare.hammingDist
#print axioms RyserTransversals.LatinSquare.hammingDist
#check @RyserTransversals.LatinSquare.hammingDist_self
#print axioms RyserTransversals.LatinSquare.hammingDist_self
#check @RyserTransversals.LatinSquare.hammingDist_comm
#print axioms RyserTransversals.LatinSquare.hammingDist_comm
#check @RyserTransversals.LatinSquare.hammingDist_eq_zero_iff
#print axioms RyserTransversals.LatinSquare.hammingDist_eq_zero_iff
#check @RyserTransversals.LatinSquare.toGrid
#print axioms RyserTransversals.LatinSquare.toGrid
#check @RyserTransversals.LatinSquare.toGrid_length
#print axioms RyserTransversals.LatinSquare.toGrid_length
#check @RyserTransversals.LatinSquare.toGrid_getD_getD
#print axioms RyserTransversals.LatinSquare.toGrid_getD_getD
#check @RyserTransversals.IsTransversal
#print axioms RyserTransversals.IsTransversal
#check @RyserTransversals.isTransversal_iff_injective
#print axioms RyserTransversals.isTransversal_iff_injective
#check @RyserTransversals.decidableIsTransversal
#print axioms RyserTransversals.decidableIsTransversal
#check @RyserTransversals.IsTransversal.symPerm
#print axioms RyserTransversals.IsTransversal.symPerm
#check @RyserTransversals.IsTransversal.symPerm_apply
#print axioms RyserTransversals.IsTransversal.symPerm_apply
#check @RyserTransversals.transversalFinset
#print axioms RyserTransversals.transversalFinset
#check @RyserTransversals.mem_transversalFinset
#print axioms RyserTransversals.mem_transversalFinset
#check @RyserTransversals.transversalCount
#print axioms RyserTransversals.transversalCount
#check @RyserTransversals.HasTransversal
#print axioms RyserTransversals.HasTransversal
#check @RyserTransversals.hasTransversal_iff_pos
#print axioms RyserTransversals.hasTransversal_iff_pos
#check @RyserTransversals.IsBachelorCell
#print axioms RyserTransversals.IsBachelorCell
#check @RyserTransversals.decidableIsBachelorCell
#print axioms RyserTransversals.decidableIsBachelorCell
#check @RyserTransversals.IsPartialTransversal
#print axioms RyserTransversals.IsPartialTransversal
#check @RyserTransversals.IsOrthogonalMate
#print axioms RyserTransversals.IsOrthogonalMate
#check @RyserTransversals.isOrthogonalMate_iff_injective
#print axioms RyserTransversals.isOrthogonalMate_iff_injective
#check @RyserTransversals.IsOrthogonalMate.transversalAt
#print axioms RyserTransversals.IsOrthogonalMate.transversalAt
#check @RyserTransversals.IsOrthogonalMate.transversalAt_mate_entry
#print axioms RyserTransversals.IsOrthogonalMate.transversalAt_mate_entry
#check @RyserTransversals.IsOrthogonalMate.transversalAt_isTransversal
#print axioms RyserTransversals.IsOrthogonalMate.transversalAt_isTransversal
#check @RyserTransversals.IsOrthogonalMate.transversalAt_disjoint
#print axioms RyserTransversals.IsOrthogonalMate.transversalAt_disjoint
#check @RyserTransversals.transversalCount_ge_sub_hammingDist_of_disjoint
#print axioms RyserTransversals.transversalCount_ge_sub_hammingDist_of_disjoint
#check @RyserTransversals.IsOrthogonalMate.transversalCount_ge_sub_hammingDist
#print axioms RyserTransversals.IsOrthogonalMate.transversalCount_ge_sub_hammingDist
#check @RyserTransversals.cayleySquareOfEquiv
#print axioms RyserTransversals.cayleySquareOfEquiv
#check @RyserTransversals.cayleySquareOfEquiv_entry
#print axioms RyserTransversals.cayleySquareOfEquiv_entry
#check @RyserTransversals.cayleySquare
#print axioms RyserTransversals.cayleySquare
#check @RyserTransversals.cyclicSquare
#print axioms RyserTransversals.cyclicSquare
#check @RyserTransversals.cyclicSquare_entry_val
#print axioms RyserTransversals.cyclicSquare_entry_val
#check @RyserTransversals.cyclicSquare_entry_zmod
#print axioms RyserTransversals.cyclicSquare_entry_zmod
#check @RyserTransversals.cyclicSquare_isReduced
#print axioms RyserTransversals.cyclicSquare_isReduced
#check @RyserTransversals.two_mul_sum_fin_val
#print axioms RyserTransversals.two_mul_sum_fin_val
#check @RyserTransversals.cyclicSquare_even_no_transversal
#print axioms RyserTransversals.cyclicSquare_even_no_transversal
#check @RyserTransversals.cyclicSquare_odd_id_transversal
#print axioms RyserTransversals.cyclicSquare_odd_id_transversal
#check @RyserTransversals.cyclicSquare_odd_has_transversal
#print axioms RyserTransversals.cyclicSquare_odd_has_transversal
#check @RyserTransversals.cyclicSquare_odd_transversalCount_pos
#print axioms RyserTransversals.cyclicSquare_odd_transversalCount_pos
#check @RyserTransversals.cyclicSquare_even_partialTransversal_card_le
#print axioms RyserTransversals.cyclicSquare_even_partialTransversal_card_le
#check @RyserTransversals.cyclicSquare8_nu_eq_seven
#print axioms RyserTransversals.cyclicSquare8_nu_eq_seven
#check @RyserTransversals.permInvCount
#print axioms RyserTransversals.permInvCount
#check @RyserTransversals.permInvCount_one
#print axioms RyserTransversals.permInvCount_one
#check @RyserTransversals.permInvCount_mul_swap_parity
#print axioms RyserTransversals.permInvCount_mul_swap_parity
#check @RyserTransversals.permSign_eq_neg_one_pow_invCount
#print axioms RyserTransversals.permSign_eq_neg_one_pow_invCount
#check @RyserTransversals.listInvCount
#print axioms RyserTransversals.listInvCount
#check @RyserTransversals.listSignInt
#print axioms RyserTransversals.listSignInt
#check @RyserTransversals.listInvCount_ofFn
#print axioms RyserTransversals.listInvCount_ofFn
#check @RyserTransversals.listSignInt_ofFn_eq_sign
#print axioms RyserTransversals.listSignInt_ofFn_eq_sign
#check @RyserTransversals.enumTransAux
#print axioms RyserTransversals.enumTransAux
#check @RyserTransversals.enumTransversals
#print axioms RyserTransversals.enumTransversals
#check @RyserTransversals.enumTransversalsPin00
#print axioms RyserTransversals.enumTransversalsPin00
#check @RyserTransversals.nodup_enumTransAux
#print axioms RyserTransversals.nodup_enumTransAux
#check @RyserTransversals.mem_enumTransAux_iff
#print axioms RyserTransversals.mem_enumTransAux_iff
#check @RyserTransversals.permToList
#print axioms RyserTransversals.permToList
#check @RyserTransversals.permToList_injective
#print axioms RyserTransversals.permToList_injective
#check @RyserTransversals.mem_enumTransversals_iff
#print axioms RyserTransversals.mem_enumTransversals_iff
#check @RyserTransversals.nodup_enumTransversals
#print axioms RyserTransversals.nodup_enumTransversals
#check @RyserTransversals.transversalCount_eq_enumTransversals_length
#print axioms RyserTransversals.transversalCount_eq_enumTransversals_length
#check @RyserTransversals.sum_transversalFinset_eq_enumTransversals
#print axioms RyserTransversals.sum_transversalFinset_eq_enumTransversals
#check @RyserTransversals.mem_enumTransversalsPin00_iff
#print axioms RyserTransversals.mem_enumTransversalsPin00_iff
#check @RyserTransversals.nodup_enumTransversalsPin00
#print axioms RyserTransversals.nodup_enumTransversalsPin00

/-! ## Group 2: Delta-Lemma No-Go, Mod-4 Z_2-Defect Dichotomy, Group Mates, & Block Extensions (`Defs.lean` [16] + `DeltaAndGroupMates.lean` [25] = 41 explicitly queried declarations) -/

#check @RyserTransversals.deltaTarget
#print axioms RyserTransversals.deltaTarget
#check @RyserTransversals.IsZeroDefectDelta
#print axioms RyserTransversals.IsZeroDefectDelta
#check @RyserTransversals.delta_lemma_obstruction
#print axioms RyserTransversals.delta_lemma_obstruction
#check @RyserTransversals.delta_zero_defect_odd_no_go
#print axioms RyserTransversals.delta_zero_defect_odd_no_go
#check @RyserTransversals.z2DefectCount
#print axioms RyserTransversals.z2DefectCount
#check @RyserTransversals.z2TargetOdd
#print axioms RyserTransversals.z2TargetOdd
#check @RyserTransversals.minZ2Defect
#print axioms RyserTransversals.minZ2Defect
#check @RyserTransversals.defectQuad
#print axioms RyserTransversals.defectQuad
#check @RyserTransversals.defectQuad_max_lower_bound
#print axioms RyserTransversals.defectQuad_max_lower_bound
#check @RyserTransversals.z2_defect_lower_bound
#print axioms RyserTransversals.z2_defect_lower_bound
#check @RyserTransversals.z2Mod4OneEntry
#print axioms RyserTransversals.z2Mod4OneEntry
#check @RyserTransversals.z2Mod4OneSquare
#print axioms RyserTransversals.z2Mod4OneSquare
#check @RyserTransversals.z2_defect_tight
#print axioms RyserTransversals.z2_defect_tight
#check @RyserTransversals.z2_min_defect_dichotomy
#print axioms RyserTransversals.z2_min_defect_dichotomy
#check @RyserTransversals.minZ2Defect_values_le_21
#print axioms RyserTransversals.minZ2Defect_values_le_21
#check @RyserTransversals.odd_group_sq_bijective
#print axioms RyserTransversals.odd_group_sq_bijective
#check @RyserTransversals.groupMateOfEquiv
#print axioms RyserTransversals.groupMateOfEquiv
#check @RyserTransversals.odd_group_cayley_orthogonalMate
#print axioms RyserTransversals.odd_group_cayley_orthogonalMate
#check @RyserTransversals.cayleySquare_odd_has_orthogonalMate
#print axioms RyserTransversals.cayleySquare_odd_has_orthogonalMate
#check @RyserTransversals.odd_group_cayley_transversalCount_ge_sub_hamming
#print axioms RyserTransversals.odd_group_cayley_transversalCount_ge_sub_hamming
#check @RyserTransversals.odd_group_cayley_no_intercalate
#print axioms RyserTransversals.odd_group_cayley_no_intercalate
#check @RyserTransversals.F21
#print axioms RyserTransversals.F21
#check @RyserTransversals.F21.ext
#print axioms RyserTransversals.F21.ext
#check @RyserTransversals.instFintypeF21
#print axioms RyserTransversals.instFintypeF21
#check @RyserTransversals.f21Scale
#print axioms RyserTransversals.f21Scale
#check @RyserTransversals.instGroupF21
#print axioms RyserTransversals.instGroupF21
#check @RyserTransversals.card_F21
#print axioms RyserTransversals.card_F21
#check @RyserTransversals.F21_nonabelian
#print axioms RyserTransversals.F21_nonabelian
#check @RyserTransversals.f21Equiv
#print axioms RyserTransversals.f21Equiv
#check @RyserTransversals.f21_orthogonalMate_and_no_intercalate
#print axioms RyserTransversals.f21_orthogonalMate_and_no_intercalate
#check @RyserTransversals.heteroExt
#print axioms RyserTransversals.heteroExt
#check @RyserTransversals.liftBlockPerm
#print axioms RyserTransversals.liftBlockPerm
#check @RyserTransversals.liftBlockPerm_isTransversal
#print axioms RyserTransversals.liftBlockPerm_isTransversal
#check @RyserTransversals.heteroExt_transversalCount_ge
#print axioms RyserTransversals.heteroExt_transversalCount_ge
#check @RyserTransversals.n5NonGroup
#print axioms RyserTransversals.n5NonGroup
#check @RyserTransversals.transversalCount_cyclic3
#print axioms RyserTransversals.transversalCount_cyclic3
#check @RyserTransversals.transversalCount_cyclic5
#print axioms RyserTransversals.transversalCount_cyclic5
#check @RyserTransversals.transversalCount_n5NonGroup
#print axioms RyserTransversals.transversalCount_n5NonGroup
#check @RyserTransversals.hetero15Blocks
#print axioms RyserTransversals.hetero15Blocks
#check @RyserTransversals.hetero15Witness
#print axioms RyserTransversals.hetero15Witness
#check @RyserTransversals.hetero15Witness_transversalCount_ge_405
#print axioms RyserTransversals.hetero15Witness_transversalCount_ge_405

/-! ## Group 3: Intercalate Turn Law, Vandermonde Divisibility, & Z_5 / Z_7 Radii (`Defs.lean` [19] + `IntercalatesAndRadii.lean` [45] = 64 explicitly queried declarations) -/

#check @RyserTransversals.Intercalate
#print axioms RyserTransversals.Intercalate
#check @RyserTransversals.Intercalate.hsyms
#print axioms RyserTransversals.Intercalate.hsyms
#check @RyserTransversals.turnIntercalate
#print axioms RyserTransversals.turnIntercalate
#check @RyserTransversals.Intercalate.switched
#print axioms RyserTransversals.Intercalate.switched
#check @RyserTransversals.turnIntercalate_involutive
#print axioms RyserTransversals.turnIntercalate_involutive
#check @RyserTransversals.turnIntercalate_hammingDist
#print axioms RyserTransversals.turnIntercalate_hammingDist
#check @RyserTransversals.intercalate_k2_empty
#print axioms RyserTransversals.intercalate_k2_empty
#check @RyserTransversals.intercalateHitCount
#print axioms RyserTransversals.intercalateHitCount
#check @RyserTransversals.intercalateHitCount_le_one
#print axioms RyserTransversals.intercalateHitCount_le_one
#check @RyserTransversals.k0Transversals
#print axioms RyserTransversals.k0Transversals
#check @RyserTransversals.k1Transversals
#print axioms RyserTransversals.k1Transversals
#check @RyserTransversals.transversalCount_intercalate_partition
#print axioms RyserTransversals.transversalCount_intercalate_partition
#check @RyserTransversals.turnIntercalate_k0Transversals_eq
#print axioms RyserTransversals.turnIntercalate_k0Transversals_eq
#check @RyserTransversals.turnIntercalate_transversalCount_change
#print axioms RyserTransversals.turnIntercalate_transversalCount_change
#check @RyserTransversals.intercalateCount
#print axioms RyserTransversals.intercalateCount
#check @RyserTransversals.intercalateCount_cyclic_even
#print axioms RyserTransversals.intercalateCount_cyclic_even
#check @RyserTransversals.symSign
#print axioms RyserTransversals.symSign
#check @RyserTransversals.signedSumRC
#print axioms RyserTransversals.signedSumRC
#check @RyserTransversals.signedSumRS
#print axioms RyserTransversals.signedSumRS
#check @RyserTransversals.signedSumCS
#print axioms RyserTransversals.signedSumCS
#check @RyserTransversals.cofactorCS
#print axioms RyserTransversals.cofactorCS
#check @RyserTransversals.listSymPerm
#print axioms RyserTransversals.listSymPerm
#check @RyserTransversals.listSymPerm_permToList
#print axioms RyserTransversals.listSymPerm_permToList
#check @RyserTransversals.evalCofactor00CS
#print axioms RyserTransversals.evalCofactor00CS
#check @RyserTransversals.cofactorCS_zero_eq_eval
#print axioms RyserTransversals.cofactorCS_zero_eq_eval
#check @RyserTransversals.vandermonde
#print axioms RyserTransversals.vandermonde
#check @RyserTransversals.vandermonde_perm_eq
#print axioms RyserTransversals.vandermonde_perm_eq
#check @RyserTransversals.vandermonde_mul_signedSumCS
#print axioms RyserTransversals.vandermonde_mul_signedSumCS
#check @RyserTransversals.prime_not_dvd_vandermonde
#print axioms RyserTransversals.prime_not_dvd_vandermonde
#check @RyserTransversals.cyclicShiftPerm
#print axioms RyserTransversals.cyclicShiftPerm
#check @RyserTransversals.cyclicShiftPerm_pow_card
#print axioms RyserTransversals.cyclicShiftPerm_pow_card
#check @RyserTransversals.odd_cyclicShiftPerm_sign_one
#print axioms RyserTransversals.odd_cyclicShiftPerm_sign_one
#check @RyserTransversals.odd_cyclic_dvd_signedSumCS
#print axioms RyserTransversals.odd_cyclic_dvd_signedSumCS
#check @RyserTransversals.perm_hamming_ne_one
#print axioms RyserTransversals.perm_hamming_ne_one
#check @RyserTransversals.exists_unchanged_row_and_col_of_hamming_lt_two_mul
#print axioms RyserTransversals.exists_unchanged_row_and_col_of_hamming_lt_two_mul
#check @RyserTransversals.translateCyclic
#print axioms RyserTransversals.translateCyclic
#check @RyserTransversals.translateCyclic_cyclicSquare
#print axioms RyserTransversals.translateCyclic_cyclicSquare
#check @RyserTransversals.hammingDist_translateCyclic_cyclicSquare
#print axioms RyserTransversals.hammingDist_translateCyclic_cyclicSquare
#check @RyserTransversals.translateCyclic_isReduced
#print axioms RyserTransversals.translateCyclic_isReduced
#check @RyserTransversals.unreduced_to_reduced_of_hamming_lt_two_mul
#print axioms RyserTransversals.unreduced_to_reduced_of_hamming_lt_two_mul
#check @RyserTransversals.cofactorCS_translateCyclic_eq
#print axioms RyserTransversals.cofactorCS_translateCyclic_eq
#check @RyserTransversals.chooseColsContaining
#print axioms RyserTransversals.chooseColsContaining
#check @RyserTransversals.mem_chooseColsContaining
#print axioms RyserTransversals.mem_chooseColsContaining
#check @RyserTransversals.assignRow
#print axioms RyserTransversals.assignRow
#check @RyserTransversals.tradeSearchAux
#print axioms RyserTransversals.tradeSearchAux
#check @RyserTransversals.enumReducedTrades
#print axioms RyserTransversals.enumReducedTrades
#check @RyserTransversals.applyTradeEntry
#print axioms RyserTransversals.applyTradeEntry
#check @RyserTransversals.applyTrade
#print axioms RyserTransversals.applyTrade
#check @RyserTransversals.rowDiffCols
#print axioms RyserTransversals.rowDiffCols
#check @RyserTransversals.rowTrade
#print axioms RyserTransversals.rowTrade
#check @RyserTransversals.prefixTrade
#print axioms RyserTransversals.prefixTrade
#check @RyserTransversals.fullTrade
#print axioms RyserTransversals.fullTrade
#check @RyserTransversals.fullTrade_mem_enumReducedTrades
#print axioms RyserTransversals.fullTrade_mem_enumReducedTrades
#check @RyserTransversals.applyTrade_fullTrade
#print axioms RyserTransversals.applyTrade_fullTrade
#check @RyserTransversals.z5_enumReducedTrades_le7_empty
#print axioms RyserTransversals.z5_enumReducedTrades_le7_empty
#check @RyserTransversals.L5_d8
#print axioms RyserTransversals.L5_d8
#check @RyserTransversals.z5_perturbation_and_cofactor_radius
#print axioms RyserTransversals.z5_perturbation_and_cofactor_radius
#check @RyserTransversals.z7_enumReducedTrades_le8_empty
#print axioms RyserTransversals.z7_enumReducedTrades_le8_empty
#check @RyserTransversals.z7_enumReducedTrades_d9_count_and_no_cofactor00_vanish
#print axioms RyserTransversals.z7_enumReducedTrades_d9_count_and_no_cofactor00_vanish
#check @RyserTransversals.z7_enumReducedTrades_d9_sound
#print axioms RyserTransversals.z7_enumReducedTrades_d9_sound
#check @RyserTransversals.L7_d9_red
#print axioms RyserTransversals.L7_d9_red
#check @RyserTransversals.L7_d9_unred
#print axioms RyserTransversals.L7_d9_unred
#check @RyserTransversals.L7_d10_red
#print axioms RyserTransversals.L7_d10_red
#check @RyserTransversals.z7_perturbation_and_cofactor_radii
#print axioms RyserTransversals.z7_perturbation_and_cofactor_radii
#check @RyserTransversals.z7_d9_all_t19_and_internal_cofactor_zero
#print axioms RyserTransversals.z7_d9_all_t19_and_internal_cofactor_zero

/-! ## Group 4: Best-Wanless Sign-Nullity Wall & Z_4 Chvatal-Gomory Hierarchy (`Defs.lean` [29] + `SignNullityAndCG1.lean` [35] = 64 explicitly queried declarations) -/

#check @RyserTransversals.tPP
#print axioms RyserTransversals.tPP
#check @RyserTransversals.tPM
#print axioms RyserTransversals.tPM
#check @RyserTransversals.tMP
#print axioms RyserTransversals.tMP
#check @RyserTransversals.tMM
#print axioms RyserTransversals.tMM
#check @RyserTransversals.best_wanless_4point_sums
#print axioms RyserTransversals.best_wanless_4point_sums
#check @RyserTransversals.best_wanless_walsh_hadamard
#print axioms RyserTransversals.best_wanless_walsh_hadamard
#check @RyserTransversals.total_sign_null_dvd_four
#print axioms RyserTransversals.total_sign_null_dvd_four
#check @RyserTransversals.applyIsotopy
#print axioms RyserTransversals.applyIsotopy
#check @RyserTransversals.LatinSquare.transpose
#print axioms RyserTransversals.LatinSquare.transpose
#check @RyserTransversals.LatinSquare.rowSymConj
#print axioms RyserTransversals.LatinSquare.rowSymConj
#check @RyserTransversals.isotopy_preserves_transversalCount_and_abs_sums
#print axioms RyserTransversals.isotopy_preserves_transversalCount_and_abs_sums
#check @RyserTransversals.transpose_preserves_transversalCount_and_swaps_sums
#print axioms RyserTransversals.transpose_preserves_transversalCount_and_swaps_sums
#check @RyserTransversals.rowSymConj_preserves_transversalCount_and_swaps_sums
#print axioms RyserTransversals.rowSymConj_preserves_transversalCount_and_swaps_sums
#check @RyserTransversals.evalSignedSumRC
#print axioms RyserTransversals.evalSignedSumRC
#check @RyserTransversals.evalSignedSumRS
#print axioms RyserTransversals.evalSignedSumRS
#check @RyserTransversals.evalSignedSumCS
#print axioms RyserTransversals.evalSignedSumCS
#check @RyserTransversals.signedSumRC_eq_eval
#print axioms RyserTransversals.signedSumRC_eq_eval
#check @RyserTransversals.signedSumRS_eq_eval
#print axioms RyserTransversals.signedSumRS_eq_eval
#check @RyserTransversals.signedSumCS_eq_eval
#print axioms RyserTransversals.signedSumCS_eq_eval
#check @RyserTransversals.isBachelorCell_iff_enum
#print axioms RyserTransversals.isBachelorCell_iff_enum
#check @RyserTransversals.bachelorCellCount
#print axioms RyserTransversals.bachelorCellCount
#check @RyserTransversals.bachelorCellCount_eq_eval
#print axioms RyserTransversals.bachelorCellCount_eq_eval
#check @RyserTransversals.n7TotalNullWit24
#print axioms RyserTransversals.n7TotalNullWit24
#check @RyserTransversals.n7TotalNullWit16
#print axioms RyserTransversals.n7TotalNullWit16
#check @RyserTransversals.n7TotalNullWit24_certified
#print axioms RyserTransversals.n7TotalNullWit24_certified
#check @RyserTransversals.n7TotalNullWit16_certified
#print axioms RyserTransversals.n7TotalNullWit16_certified
#check @RyserTransversals.kleinFourSquare
#print axioms RyserTransversals.kleinFourSquare
#check @RyserTransversals.n7LS7mu
#print axioms RyserTransversals.n7LS7mu
#check @RyserTransversals.n7LS7muIntercalate1
#print axioms RyserTransversals.n7LS7muIntercalate1
#check @RyserTransversals.n7Flip1
#print axioms RyserTransversals.n7Flip1
#check @RyserTransversals.n7Flip1Intercalate2
#print axioms RyserTransversals.n7Flip1Intercalate2
#check @RyserTransversals.n7EvenPos
#print axioms RyserTransversals.n7EvenPos
#check @RyserTransversals.finite_witnesses_le7_certified
#print axioms RyserTransversals.finite_witnesses_le7_certified
#check @RyserTransversals.Conflicts
#print axioms RyserTransversals.Conflicts
#check @RyserTransversals.instDecidableConflicts
#print axioms RyserTransversals.instDecidableConflicts
#check @RyserTransversals.IsConflictClique
#print axioms RyserTransversals.IsConflictClique
#check @RyserTransversals.IsLineSubset
#print axioms RyserTransversals.IsLineSubset
#check @RyserTransversals.nonline_conflict_clique_card_le_four
#print axioms RyserTransversals.nonline_conflict_clique_card_le_four
#check @RyserTransversals.conflict_clique_card_le_max_four
#print axioms RyserTransversals.conflict_clique_card_le_max_four
#check @RyserTransversals.InPLine
#print axioms RyserTransversals.InPLine
#check @RyserTransversals.InPClique
#print axioms RyserTransversals.InPClique
#check @RyserTransversals.inPClique_imp_inPLine
#print axioms RyserTransversals.inPClique_imp_inPLine
#check @RyserTransversals.pline_obj_le_n
#print axioms RyserTransversals.pline_obj_le_n
#check @RyserTransversals.clique_lp_collapse
#print axioms RyserTransversals.clique_lp_collapse
#check @RyserTransversals.IsIntegerPoint
#print axioms RyserTransversals.IsIntegerPoint
#check @RyserTransversals.cg1_cut_sound
#print axioms RyserTransversals.cg1_cut_sound
#check @RyserTransversals.InCG1
#print axioms RyserTransversals.InCG1
#check @RyserTransversals.InCG2
#print axioms RyserTransversals.InCG2
#check @RyserTransversals.intPoint_mem_inCG1
#print axioms RyserTransversals.intPoint_mem_inCG1
#check @RyserTransversals.valid_of_nonneg_multipliers
#print axioms RyserTransversals.valid_of_nonneg_multipliers
#check @RyserTransversals.z4_no_le8_01_cut
#print axioms RyserTransversals.z4_no_le8_01_cut
#check @RyserTransversals.z4S9
#print axioms RyserTransversals.z4S9
#check @RyserTransversals.z4S9_card_and_nu_le_two
#print axioms RyserTransversals.z4S9_card_and_nu_le_two
#check @RyserTransversals.z4ShiftCell
#print axioms RyserTransversals.z4ShiftCell
#check @RyserTransversals.cg1_pclique_z4_le_32_9
#print axioms RyserTransversals.cg1_pclique_z4_le_32_9
#check @RyserTransversals.z4HalfWitness
#print axioms RyserTransversals.z4HalfWitness
#check @RyserTransversals.z4S9CG1Witness
#print axioms RyserTransversals.z4S9CG1Witness
#check @RyserTransversals.s9_not_cg1_over_pline_z4
#print axioms RyserTransversals.s9_not_cg1_over_pline_z4
#check @RyserTransversals.s9_in_cg2_over_pline_z4
#print axioms RyserTransversals.s9_in_cg2_over_pline_z4
#check @RyserTransversals.s9_cg1_witness_separates
#print axioms RyserTransversals.s9_cg1_witness_separates
#check @RyserTransversals.s9_exact_cg_rank_two_over_pline_z4
#print axioms RyserTransversals.s9_exact_cg_rank_two_over_pline_z4
#check @RyserTransversals.z4LineCG1Weight
#print axioms RyserTransversals.z4LineCG1Weight
#check @RyserTransversals.cg1_pline_z4_le_24_7
#print axioms RyserTransversals.cg1_pline_z4_le_24_7
#check @RyserTransversals.z4_cg1_hierarchy_strict_and_tight
#print axioms RyserTransversals.z4_cg1_hierarchy_strict_and_tight

/-! ## Group 5: Concrete Order-9 Few-Transversal Witness `LS9fewtrans` (`Defs.lean` [1] + `LS9FewTrans.lean` [1] = 2 explicitly queried declarations) -/

#check @RyserTransversals.ls9FewTrans
#print axioms RyserTransversals.ls9FewTrans
#check @RyserTransversals.ls9FewTrans_transversalCount_eq_68
#print axioms RyserTransversals.ls9FewTrans_transversalCount_eq_68
