/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RyserTransversals

import Mathlib.Tactic

/-!
# Kernel-Checked Hypothesis-Satisfiability Witnesses and Definition Tests (`RyserTransversals.Sanity`)

Provides:
1. Constructive hypothesis-satisfiability witnesses (`∃ ..., True`) for every binder-bearing compared
   theorem in `Challenge.lean` (all 50 binder-bearing theorems of the 70 compared theorems;
   the remaining 20 are zero-leading-binder closed propositions);
2. Affirmative and negative/mutant tests for every public `def` and `structure` in
   `Challenge.lean` (all 78 non-instance definitions and structures).

Zero `sorry`, zero `native_decide`, standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace RyserTransversals.Sanity

open RyserTransversals
open scoped BigOperators

/-! ## 1. Internal Helpers for Small Constructive Witnesses -/

def z4Intercalate : Intercalate (cyclicSquare 4) where
  r1 := 0
  r2 := 2
  c1 := 0
  c2 := 2
  hr := of_decide_eq_true (p := (0 : Fin 4) ≠ 2) rfl
  hc := of_decide_eq_true (p := (0 : Fin 4) ≠ 2) rfl
  hdiag := of_decide_eq_true (p := (cyclicSquare 4).entry 0 0 = (cyclicSquare 4).entry 2 2) rfl
  hanti := of_decide_eq_true (p := (cyclicSquare 4).entry 0 2 = (cyclicSquare 4).entry 2 0) rfl

def kleinFourIntercalate : Intercalate kleinFourSquare where
  r1 := 0
  r2 := 1
  c1 := 0
  c2 := 1
  hr := of_decide_eq_true (p := (0 : Fin 4) ≠ 1) rfl
  hc := of_decide_eq_true (p := (0 : Fin 4) ≠ 1) rfl
  hdiag := of_decide_eq_true (p := kleinFourSquare.entry 0 0 = kleinFourSquare.entry 1 1) rfl
  hanti := of_decide_eq_true (p := kleinFourSquare.entry 0 1 = kleinFourSquare.entry 1 0) rfl

def kleinFourPerm : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨_, _⟩ => 1
  invFun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 3
    | ⟨2, _⟩ => 1
    | ⟨_, _⟩ => 2
  left_inv := fun x =>
    match x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨k + 4, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 4 k))
  right_inv := fun x =>
    match x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨k + 4, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 4 k))

private theorem kleinFourPerm_isTransversal :
    IsTransversal kleinFourSquare kleinFourPerm := by
  decide

private theorem odd_card_F21 : Odd (Fintype.card F21) := by
  rw [card_F21]
  exact ⟨10, rfl⟩

private theorem zero_mem_inPClique {n : ℕ} (L : LatinSquare n) :
    InPClique L (fun _ => (0 : ℚ)) :=
  ⟨fun _ => le_refl 0, fun _ _ => by simp⟩

private theorem zero_mem_inPLine {n : ℕ} (L : LatinSquare n) :
    InPLine L (fun _ => (0 : ℚ)) :=
  inPClique_imp_inPLine (zero_mem_inPClique L)

private theorem zero_isIntegerPoint {E : Type*} :
    IsIntegerPoint (fun _ : E => (0 : ℚ)) :=
  fun _ => ⟨0, by norm_num⟩

private theorem zero_mem_inCG1_pclique_z4 :
    InCG1 (InPClique (cyclicSquare 4)) (fun _ => (0 : ℚ)) :=
  intPoint_mem_inCG1 (zero_mem_inPClique (cyclicSquare 4)) zero_isIntegerPoint

private theorem zero_mem_inCG1_pline_z4 :
    InCG1 (InPLine (cyclicSquare 4)) (fun _ => (0 : ℚ)) :=
  intPoint_mem_inCG1 (zero_mem_inPLine (cyclicSquare 4)) zero_isIntegerPoint

private theorem zero_mem_inCG2_pline_z4 :
    InCG2 (InPLine (cyclicSquare 4)) (fun _ => (0 : ℚ)) :=
  intPoint_mem_inCG1 zero_mem_inCG1_pline_z4 zero_isIntegerPoint

/-! ## 2. Affirmative & Negative Definition Tests (Every Public `def` & `structure` in `Challenge.lean`) -/

-- 1. LatinSquare
theorem latinSquare_pos : (cyclicSquare 3).entry 1 2 = 0 := by decide

theorem latinSquare_neg : (cyclicSquare 3).entry 1 2 ≠ 1 := by decide

-- 2. LatinSquare.ofInjective
theorem ofInjective_pos :
    (LatinSquare.ofInjective (cyclicSquare 2).entry
      (cyclicSquare 2).row_injective (cyclicSquare 2).col_injective).entry 0 1 = 1 := by
  decide

theorem ofInjective_neg :
    (LatinSquare.ofInjective (cyclicSquare 2).entry
      (cyclicSquare 2).row_injective (cyclicSquare 2).col_injective).entry 0 1 ≠ 0 := by
  decide

-- 3. LatinSquare.colEquiv
theorem colEquiv_pos : (cyclicSquare 3).colEquiv 1 2 = 0 := by
  rw [LatinSquare.colEquiv_apply]
  decide

theorem colEquiv_neg : (cyclicSquare 3).colEquiv 1 2 ≠ 1 := by
  rw [LatinSquare.colEquiv_apply]
  decide

-- 4. LatinSquare.IsReduced
theorem isReduced_pos : (cyclicSquare 3).IsReduced :=
  cyclicSquare_isReduced 3

theorem isReduced_neg : ¬ L7_d9_unred.IsReduced := by
  intro h
  exact z7_perturbation_and_cofactor_radii.2.2.2.1.2.1 (h.1 0)

-- 5. LatinSquare.hammingDist
theorem hammingDist_pos : LatinSquare.hammingDist L5_d8 (cyclicSquare 5) = 8 :=
  z5_perturbation_and_cofactor_radius.2.2.1

theorem hammingDist_neg : LatinSquare.hammingDist L5_d8 (cyclicSquare 5) ≠ 0 := by
  rw [z5_perturbation_and_cofactor_radius.2.2.1]
  decide

-- 6. IsTransversal
theorem isTransversal_pos : IsTransversal (cyclicSquare 3) (Equiv.refl (Fin 3)) :=
  cyclicSquare_odd_id_transversal 1

theorem isTransversal_neg : ¬ IsTransversal (cyclicSquare 2) (Equiv.refl (Fin 2)) := by
  intro h
  have hpos : 0 < transversalCount (cyclicSquare 2) :=
    (hasTransversal_iff_pos (cyclicSquare 2)).mp ⟨Equiv.refl (Fin 2), h⟩
  have hzero : transversalCount (cyclicSquare 2) = 0 :=
    cyclicSquare_even_no_transversal 1 (le_refl 1)
  omega

-- 7. IsTransversal.symPerm
theorem symPerm_pos : IsTransversal.symPerm (cyclicSquare_odd_id_transversal 1) 1 = 2 := by
  rw [IsTransversal.symPerm_apply]
  decide

theorem symPerm_neg : IsTransversal.symPerm (cyclicSquare_odd_id_transversal 1) 1 ≠ 1 := by
  rw [IsTransversal.symPerm_apply]
  decide

-- 8. transversalFinset
theorem transversalFinset_pos : Equiv.refl (Fin 3) ∈ transversalFinset (cyclicSquare 3) :=
  (mem_transversalFinset).mpr (cyclicSquare_odd_id_transversal 1)

theorem transversalFinset_neg : Equiv.refl (Fin 2) ∉ transversalFinset (cyclicSquare 2) := by
  rw [mem_transversalFinset]
  exact isTransversal_neg

-- 9. transversalCount
theorem transversalCount_pos : transversalCount (cyclicSquare 3) = 3 :=
  transversalCount_cyclic3

theorem transversalCount_neg : transversalCount (cyclicSquare 4) ≠ 1 := by
  rw [cyclicSquare_even_no_transversal 2 (by omega)]
  decide

-- 10. HasTransversal
theorem hasTransversal_pos : HasTransversal (cyclicSquare 3) :=
  cyclicSquare_odd_has_transversal 1

theorem hasTransversal_neg : ¬ HasTransversal (cyclicSquare 2) := by
  rw [hasTransversal_iff_pos, cyclicSquare_even_no_transversal 1 (le_refl 1)]
  decide

-- 11. IsBachelorCell
theorem isBachelorCell_pos : IsBachelorCell (cyclicSquare 2) 0 0 := by
  intro σ hσ
  exact (hasTransversal_neg ⟨σ, hσ⟩).elim

theorem isBachelorCell_neg : ¬ IsBachelorCell (cyclicSquare 3) 0 0 := by
  intro h
  exact h (Equiv.refl (Fin 3)) (cyclicSquare_odd_id_transversal 1) rfl

-- 12. IsPartialTransversal
theorem isPartialTransversal_pos :
    IsPartialTransversal (cyclicSquare 4) ({(0, 0), (1, 2)} : Finset (Fin 4 × Fin 4)) := by
  intro p hp q hq hpq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact absurd rfl hpq
  · decide
  · decide
  · exact absurd rfl hpq

theorem isPartialTransversal_neg :
    ¬ IsPartialTransversal (cyclicSquare 4) ({(0, 0), (0, 1)} : Finset (Fin 4 × Fin 4)) := by
  intro h
  exact (h (0, 0) (by decide) (0, 1) (by decide) (by decide)).1 rfl

-- 13. IsOrthogonalMate
theorem isOrthogonalMate_pos :
    IsOrthogonalMate (cayleySquareOfEquiv f21Equiv) (groupMateOfEquiv f21Equiv) :=
  f21_orthogonalMate_and_no_intercalate.1

theorem isOrthogonalMate_neg : ¬ IsOrthogonalMate (cyclicSquare 2) (cyclicSquare 2) := by
  intro h
  have hinj := (isOrthogonalMate_iff_injective _ _).mp h
  have heq : (0, 1) = ((1, 0) : Fin 2 × Fin 2) := hinj (by decide)
  exact (by decide : ((0, 1) : Fin 2 × Fin 2) ≠ (1, 0)) heq

-- 14. cayleySquareOfEquiv
theorem cayleySquareOfEquiv_pos :
    (cayleySquareOfEquiv f21Equiv).entry 0 0 = 0 := by
  decide

theorem cayleySquareOfEquiv_neg :
    (cayleySquareOfEquiv f21Equiv).entry 0 0 ≠ 1 := by
  decide

-- 15. cayleySquare
theorem cayleySquare_pos :
    ∃ M : LatinSquare (Fintype.card F21), IsOrthogonalMate (cayleySquare F21) M :=
  cayleySquare_odd_has_orthogonalMate F21 odd_card_F21

theorem cayleySquare_neg :
    LatinSquare.hammingDist (cayleySquare F21) (cayleySquare F21) ≠ 1 := by
  rw [LatinSquare.hammingDist_self]
  decide

-- 16. cyclicSquare
theorem cyclicSquare_pos : ((cyclicSquare 5).entry 2 4).val = 1 := by decide

theorem cyclicSquare_neg : ((cyclicSquare 5).entry 2 4).val ≠ 0 := by decide

-- 17. deltaTarget
theorem deltaTarget_pos :
    deltaTarget (fun r : Fin 2 => (r.val : ZMod 2))
      (fun c : Fin 2 => (c.val : ZMod 2)) (fun s : Fin 2 => (s.val : ZMod 2)) = 1 := by
  decide

theorem deltaTarget_neg :
    deltaTarget (fun _ : Fin 3 => (0 : ZMod 2))
      (fun _ : Fin 3 => (0 : ZMod 2)) (fun _ : Fin 3 => (0 : ZMod 2)) ≠ 1 := by
  decide

-- 18. IsZeroDefectDelta
theorem isZeroDefectDelta_pos :
    IsZeroDefectDelta (cyclicSquare 2) (fun r => (r.val : ZMod 2))
      (fun c => (c.val : ZMod 2)) (fun s => (s.val : ZMod 2)) :=
  fun r c => cyclicSquare_entry_zmod 2 r c

theorem isZeroDefectDelta_neg :
    ¬ IsZeroDefectDelta (cyclicSquare 2) (fun _ => (0 : ZMod 2))
        (fun _ => (0 : ZMod 2)) (fun _ => (1 : ZMod 2)) := by
  intro h
  have h0 := h 0 0
  exact (by decide : (1 : ZMod 2) ≠ 0 + 0) h0

-- 19. z2DefectCount
theorem z2DefectCount_pos :
    z2DefectCount (cyclicSquare 3) (fun _ => (0 : ZMod 2))
      (fun _ => (0 : ZMod 2)) (fun s => if s = 0 then 1 else 0) = 3 := by
  decide

theorem z2DefectCount_neg :
    z2DefectCount (cyclicSquare 3) (fun _ => (0 : ZMod 2))
      (fun _ => (0 : ZMod 2)) (fun s => if s = 0 then 1 else 0) ≠ 2 := by
  decide

-- 20. z2TargetOdd
theorem z2TargetOdd_pos :
    z2TargetOdd (fun _ : Fin 3 => (0 : ZMod 2))
      (fun _ : Fin 3 => (0 : ZMod 2)) (fun s : Fin 3 => if s = 0 then 1 else 0) := by
  unfold z2TargetOdd
  decide

theorem z2TargetOdd_neg :
    ¬ z2TargetOdd (fun _ : Fin 3 => (0 : ZMod 2))
        (fun _ : Fin 3 => (0 : ZMod 2)) (fun _ : Fin 3 => (0 : ZMod 2)) := by
  unfold z2TargetOdd
  decide

-- 21. minZ2Defect
theorem minZ2Defect_pos : minZ2Defect 5 = 3 := by decide

theorem minZ2Defect_neg : minZ2Defect 7 ≠ 4 := by decide

-- 22. defectQuad
theorem defectQuad_pos : defectQuad 3 1 1 1 = 6 := by decide

theorem defectQuad_neg : defectQuad 3 1 1 1 ≠ 5 := by decide

-- 23. groupMateOfEquiv
theorem groupMateOfEquiv_pos : (groupMateOfEquiv f21Equiv).entry 0 0 = 0 := by decide

theorem groupMateOfEquiv_neg : (groupMateOfEquiv f21Equiv).entry 0 0 ≠ 1 := by decide

-- 24. F21
theorem f21_pos : (⟨1, 0⟩ : F21) * ⟨0, 1⟩ = ⟨1, 1⟩ := by decide

theorem f21_neg : (⟨1, 0⟩ : F21) * ⟨0, 1⟩ ≠ (⟨0, 1⟩ : F21) * ⟨1, 0⟩ := by decide

-- 25. f21Scale
theorem f21Scale_pos : f21Scale 1 = 2 := by decide

theorem f21Scale_neg : f21Scale 1 ≠ 1 := by decide

-- 26. f21Equiv
theorem f21Equiv_pos : f21Equiv 0 = ⟨0, 0⟩ := by decide

theorem f21Equiv_neg : f21Equiv 1 ≠ ⟨0, 0⟩ := by decide

-- 27. heteroExt
theorem heteroExt_pos :
    (heteroExt (cyclicSquare 3) hetero15Blocks).entry 0 0 = 0 := by
  decide

theorem heteroExt_neg :
    (heteroExt (cyclicSquare 3) hetero15Blocks).entry 0 1 ≠ 0 := by
  decide

-- 28. n5NonGroup
theorem n5NonGroup_pos : transversalCount n5NonGroup = 3 :=
  transversalCount_n5NonGroup

theorem n5NonGroup_neg : (n5NonGroup.entry 1 1).val ≠ 2 := by decide

-- 29. hetero15Blocks
theorem hetero15Blocks_pos : (hetero15Blocks 0 1).entry 1 1 = 2 := by decide

theorem hetero15Blocks_neg : (hetero15Blocks 0 0).entry 1 1 ≠ 2 := by decide

-- 30. hetero15Witness
theorem hetero15Witness_pos : 405 ≤ transversalCount hetero15Witness :=
  hetero15Witness_transversalCount_ge_405

theorem hetero15Witness_neg : (hetero15Witness.entry 0 1).val ≠ 0 := by decide

-- 31. Intercalate
theorem intercalate_pos : Nonempty (Intercalate (cyclicSquare 4)) :=
  ⟨z4Intercalate⟩

theorem intercalate_neg : ¬ Nonempty (Intercalate (cayleySquareOfEquiv f21Equiv)) := by
  rintro ⟨I⟩
  exact f21_orthogonalMate_and_no_intercalate.2 I.r1 I.r2 I.c1 I.c2 I.hr I.hc I.hdiag I.hanti

-- 32. turnIntercalate
theorem turnIntercalate_pos :
    LatinSquare.hammingDist (cyclicSquare 4) (turnIntercalate (cyclicSquare 4) z4Intercalate) = 4 :=
  turnIntercalate_hammingDist (cyclicSquare 4) z4Intercalate

theorem turnIntercalate_neg :
    (turnIntercalate (cyclicSquare 4) z4Intercalate).entry 0 0 ≠ 0 := by
  decide

-- 33. Intercalate.switched
theorem switched_pos : (Intercalate.switched z4Intercalate).r1 = 0 := rfl

theorem switched_neg : (Intercalate.switched z4Intercalate).r1 ≠ (Intercalate.switched z4Intercalate).r2 :=
  (Intercalate.switched z4Intercalate).hr

-- 34. intercalateHitCount
theorem intercalateHitCount_pos :
    intercalateHitCount kleinFourIntercalate kleinFourPerm = 1 := by
  decide

theorem intercalateHitCount_neg :
    intercalateHitCount kleinFourIntercalate kleinFourPerm ≠ 0 := by
  decide

-- 35. k0Transversals
theorem k0Transversals_pos :
    (k0Transversals (cyclicSquare 4) z4Intercalate).card = 0 := by
  have hpart := transversalCount_intercalate_partition (cyclicSquare 4) z4Intercalate
  have hz : transversalCount (cyclicSquare 4) = 0 :=
    cyclicSquare_even_no_transversal 2 (by omega)
  omega

theorem k0Transversals_neg :
    (k0Transversals (cyclicSquare 4) z4Intercalate).card ≠ 1 := by
  rw [k0Transversals_pos]
  decide

-- 36. k1Transversals
theorem k1Transversals_pos :
    kleinFourPerm ∈ k1Transversals kleinFourSquare kleinFourIntercalate := by
  simp only [k1Transversals, Finset.mem_filter, mem_transversalFinset]
  exact ⟨kleinFourPerm_isTransversal, intercalateHitCount_pos⟩

theorem k1Transversals_neg :
    (k1Transversals (cyclicSquare 4) z4Intercalate).card ≠ 1 := by
  have hpart := transversalCount_intercalate_partition (cyclicSquare 4) z4Intercalate
  have hz : transversalCount (cyclicSquare 4) = 0 :=
    cyclicSquare_even_no_transversal 2 (by omega)
  omega

-- 37. intercalateCount
theorem intercalateCount_pos : intercalateCount (cyclicSquare 4) = 4 :=
  intercalateCount_cyclic_even 2

theorem intercalateCount_neg : intercalateCount (cyclicSquare 4) ≠ 0 := by
  rw [intercalateCount_cyclic_even 2]
  decide

-- 38. symSign
theorem symSign_pos : symSign (cyclicSquare 1) (Equiv.refl (Fin 1)) = 1 := by
  unfold symSign
  rw [dite_eq_left (cyclicSquare_odd_id_transversal 0)]
  have h1 : (cyclicSquare_odd_id_transversal 0).symPerm = 1 :=
    Equiv.ext fun _ => Fin.ext (by omega)
  rw [h1, map_one]
  rfl

theorem symSign_neg : symSign (cyclicSquare 1) (Equiv.refl (Fin 1)) ≠ 0 := by
  rw [symSign_pos]
  decide

-- 39. signedSumRC
theorem signedSumRC_pos : signedSumRC n7TotalNullWit24 = 0 :=
  n7TotalNullWit24_certified.2.1

theorem signedSumRC_neg : signedSumRC (cyclicSquare 3) ≠ 0 := by
  rw [signedSumRC_eq_eval]
  decide

-- 40. signedSumRS
theorem signedSumRS_pos : signedSumRS n7TotalNullWit24 = 0 :=
  n7TotalNullWit24_certified.2.2.1

theorem signedSumRS_neg : signedSumRS (cyclicSquare 3) ≠ 0 := by
  rw [signedSumRS_eq_eval]
  decide

-- 41. signedSumCS
theorem signedSumCS_pos : signedSumCS n7TotalNullWit24 = 0 :=
  n7TotalNullWit24_certified.2.2.2.1

theorem signedSumCS_neg : signedSumCS (cyclicSquare 3) ≠ 0 := by
  rw [signedSumCS_eq_eval]
  decide

-- 42. cofactorCS
theorem cofactorCS_pos : cofactorCS L5_d8 0 0 = 0 :=
  z5_perturbation_and_cofactor_radius.2.2.2.2

theorem cofactorCS_neg : cofactorCS L7_d9_red 0 0 ≠ 0 := by
  rw [z7_perturbation_and_cofactor_radii.2.2.1.2.2.2.1]
  decide

-- 43. vandermonde
theorem vandermonde_pos : vandermonde 3 = 2 := by decide

theorem vandermonde_neg : vandermonde 3 ≠ 0 := by decide

-- 44. cyclicShiftPerm
theorem cyclicShiftPerm_pos : cyclicShiftPerm 5 2 4 = 1 := by decide

theorem cyclicShiftPerm_neg : cyclicShiftPerm 5 2 4 ≠ 4 := by decide

-- 45. translateCyclic
theorem translateCyclic_pos : translateCyclic (cyclicSquare 5) 1 2 = cyclicSquare 5 :=
  translateCyclic_cyclicSquare 1 2

theorem translateCyclic_neg : (translateCyclic L7_d9_red 1 1).entry 0 0 ≠ 0 :=
  z7_perturbation_and_cofactor_radii.2.2.2.1.2.1

-- 46. L5_d8
theorem l5_d8_pos : transversalCount L5_d8 = 3 :=
  z5_perturbation_and_cofactor_radius.2.2.2.1

theorem l5_d8_neg : (L5_d8.entry 1 1).val ≠ 2 := by decide

-- 47. L7_d9_red
theorem l7_d9_red_pos : transversalCount L7_d9_red = 19 :=
  z7_perturbation_and_cofactor_radii.2.2.1.2.2.1

theorem l7_d9_red_neg : (L7_d9_red.entry 1 1).val ≠ 2 := by decide

-- 48. L7_d9_unred
theorem l7_d9_unred_pos : cofactorCS L7_d9_unred 0 0 = 0 :=
  z7_perturbation_and_cofactor_radii.2.2.2.1.2.2

theorem l7_d9_unred_neg : L7_d9_unred.entry 0 0 ≠ 0 :=
  z7_perturbation_and_cofactor_radii.2.2.2.1.2.1

-- 49. L7_d10_red
theorem l7_d10_red_pos : transversalCount L7_d10_red = 23 :=
  z7_perturbation_and_cofactor_radii.2.2.2.2.2.2.1

theorem l7_d10_red_neg : (L7_d10_red.entry 1 1).val ≠ 2 := by decide

-- 50. tPP
theorem tPP_pos : tPP n7TotalNullWit24 = 6 :=
  n7TotalNullWit24_certified.2.2.2.2.1

theorem tPP_neg : tPP n7TotalNullWit24 ≠ 0 := by
  rw [n7TotalNullWit24_certified.2.2.2.2.1]
  decide

-- 51. tPM
theorem tPM_pos : tPM n7TotalNullWit24 = 6 :=
  n7TotalNullWit24_certified.2.2.2.2.2.1

theorem tPM_neg : tPM n7TotalNullWit24 ≠ 0 := by
  rw [n7TotalNullWit24_certified.2.2.2.2.2.1]
  decide

-- 52. tMP
theorem tMP_pos : tMP n7TotalNullWit24 = 6 :=
  n7TotalNullWit24_certified.2.2.2.2.2.2.1

theorem tMP_neg : tMP n7TotalNullWit24 ≠ 0 := by
  rw [n7TotalNullWit24_certified.2.2.2.2.2.2.1]
  decide

-- 53. tMM
theorem tMM_pos : tMM n7TotalNullWit24 = 6 :=
  n7TotalNullWit24_certified.2.2.2.2.2.2.2.1

theorem tMM_neg : tMM n7TotalNullWit24 ≠ 0 := by
  rw [n7TotalNullWit24_certified.2.2.2.2.2.2.2.1]
  decide

-- 54. applyIsotopy
theorem applyIsotopy_pos :
    (applyIsotopy (cyclicSquare 3) 1 1 1).entry 1 2 = 0 := by
  decide

theorem applyIsotopy_neg :
    (applyIsotopy (cyclicSquare 3) 1 1 1).entry 1 2 ≠ 1 := by
  decide

-- 55. LatinSquare.transpose
theorem transpose_pos : (cyclicSquare 3).transpose.entry 1 2 = 0 := by decide

theorem transpose_neg : (cyclicSquare 3).transpose.entry 1 2 ≠ 1 := by decide

-- 56. LatinSquare.rowSymConj
theorem rowSymConj_pos : transversalCount (cyclicSquare 3).rowSymConj = 3 := by
  rw [(rowSymConj_preserves_transversalCount_and_swaps_sums (cyclicSquare 3)).1,
    transversalCount_cyclic3]

theorem rowSymConj_neg : transversalCount (cyclicSquare 3).rowSymConj ≠ 0 := by
  rw [rowSymConj_pos]
  decide

-- 57. bachelorCellCount
theorem bachelorCellCount_pos : bachelorCellCount n5NonGroup = 12 :=
  finite_witnesses_le7_certified.2.1

theorem bachelorCellCount_neg : bachelorCellCount n7TotalNullWit16 ≠ 0 := by
  rw [n7TotalNullWit16_certified.2.2.2.2.2.2.2.2.1]
  decide

-- 58. n7TotalNullWit24
theorem n7TotalNullWit24_pos : transversalCount n7TotalNullWit24 = 24 :=
  n7TotalNullWit24_certified.1

theorem n7TotalNullWit24_neg : (n7TotalNullWit24.entry 2 1).val ≠ 3 := by decide

-- 59. n7TotalNullWit16
theorem n7TotalNullWit16_pos : transversalCount n7TotalNullWit16 = 16 :=
  n7TotalNullWit16_certified.1

theorem n7TotalNullWit16_neg : (n7TotalNullWit16.entry 2 1).val ≠ 3 := by decide

-- 60. kleinFourSquare
theorem kleinFourSquare_pos : transversalCount kleinFourSquare = 8 :=
  finite_witnesses_le7_certified.1

theorem kleinFourSquare_neg : (kleinFourSquare.entry 1 1).val ≠ 2 := by decide

-- 61. n7LS7mu
theorem n7LS7mu_pos : transversalCount n7LS7mu = 3 :=
  finite_witnesses_le7_certified.2.2.1

theorem n7LS7mu_neg : (n7LS7mu.entry 1 2).val ≠ 3 := by decide

-- 62. n7LS7muIntercalate1
theorem n7LS7muIntercalate1_pos : n7LS7muIntercalate1.r1 = 1 := rfl

theorem n7LS7muIntercalate1_neg : n7LS7muIntercalate1.r1 ≠ n7LS7muIntercalate1.r2 :=
  n7LS7muIntercalate1.hr

-- 63. n7Flip1
theorem n7Flip1_pos : transversalCount n7Flip1 = 21 :=
  finite_witnesses_le7_certified.2.2.2.2.1

theorem n7Flip1_neg : (n7Flip1.entry 1 3).val ≠ 5 := by decide

-- 64. n7Flip1Intercalate2
theorem n7Flip1Intercalate2_pos : n7Flip1Intercalate2.r1 = 3 := rfl

theorem n7Flip1Intercalate2_neg : n7Flip1Intercalate2.r1 ≠ n7Flip1Intercalate2.r2 :=
  n7Flip1Intercalate2.hr

-- 65. n7EvenPos
theorem n7EvenPos_pos : transversalCount n7EvenPos = 30 :=
  finite_witnesses_le7_certified.2.2.2.2.2

theorem n7EvenPos_neg : (n7EvenPos.entry 3 5).val ≠ 0 := by decide

-- 66. Conflicts
theorem conflicts_pos : Conflicts (cyclicSquare 4) (0, 0) (0, 1) := by decide

theorem conflicts_neg : ¬ Conflicts (cyclicSquare 4) (0, 0) (1, 2) := by decide

-- 67. IsConflictClique
theorem isConflictClique_pos :
    IsConflictClique kleinFourSquare ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (Fin 4 × Fin 4)) := by
  intro p hp q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> decide

theorem isConflictClique_neg :
    ¬ IsConflictClique (cyclicSquare 4) ({(0, 0), (1, 2)} : Finset (Fin 4 × Fin 4)) := by
  intro h
  exact conflicts_neg (h (0, 0) (by decide) (1, 2) (by decide))

-- 68. IsLineSubset
theorem isLineSubset_pos :
    IsLineSubset (cyclicSquare 4) ({(0, 0), (0, 1)} : Finset (Fin 4 × Fin 4)) :=
  Or.inl ⟨0, by decide⟩

theorem isLineSubset_neg :
    ¬ IsLineSubset kleinFourSquare ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (Fin 4 × Fin 4)) := by
  rintro (⟨r, hr⟩ | ⟨c, hc⟩ | ⟨s, hs⟩)
  · have h0 : ((0, 0) : Fin 4 × Fin 4).1 = r := hr (0, 0) (by decide)
    have h1 : ((1, 0) : Fin 4 × Fin 4).1 = r := hr (1, 0) (by decide)
    exact (by decide : (0 : Fin 4) ≠ 1) (h0.trans h1.symm)
  · have h0 : ((0, 0) : Fin 4 × Fin 4).2 = c := hc (0, 0) (by decide)
    have h1 : ((0, 1) : Fin 4 × Fin 4).2 = c := hc (0, 1) (by decide)
    exact (by decide : (0 : Fin 4) ≠ 1) (h0.trans h1.symm)
  · have h0 : kleinFourSquare.entry 0 0 = s := hs (0, 0) (by decide)
    have h1 : kleinFourSquare.entry 0 1 = s := hs (0, 1) (by decide)
    exact (by decide : kleinFourSquare.entry 0 0 ≠ kleinFourSquare.entry 0 1) (h0.trans h1.symm)

-- 69. InPLine
theorem inPLine_pos : InPLine (cyclicSquare 4) z4HalfWitness :=
  s9_not_cg1_over_pline_z4.1

theorem inPLine_neg : ¬ InPLine (cyclicSquare 4) (fun _ => (-1 : ℚ)) := by
  intro h
  have h0 := h.1 (0, 0)
  norm_num at h0

-- 70. InPClique
theorem inPClique_pos : InPClique (cyclicSquare 4) (fun _ => (1 : ℚ) / 4) :=
  (clique_lp_collapse (le_refl 4) (cyclicSquare 4)).2.2.1

theorem inPClique_neg : ¬ InPClique (cyclicSquare 4) (fun _ => (-1 : ℚ)) := by
  intro h
  have h0 := h.1 (0, 0)
  norm_num at h0

-- 71. IsIntegerPoint
theorem isIntegerPoint_pos : IsIntegerPoint (fun _ : Fin 4 × Fin 4 => (0 : ℚ)) :=
  zero_isIntegerPoint

theorem isIntegerPoint_neg : ¬ IsIntegerPoint z4HalfWitness := by
  intro h
  rcases h (0, 1) with ⟨k, hk⟩
  have hv : z4HalfWitness (0, 1) = (1 : ℚ) / 2 := by norm_num [z4HalfWitness]
  rw [hv] at hk
  have h2 : (2 : ℚ) * (k : ℚ) = 1 := by linarith
  have h2z : (2 : ℤ) * k = 1 := by exact_mod_cast h2
  omega

-- 72. InCG1
theorem inCG1_pos : InCG1 (InPLine (cyclicSquare 4)) (fun _ => (0 : ℚ)) :=
  zero_mem_inCG1_pline_z4

theorem inCG1_neg : ¬ InCG1 (InPLine (cyclicSquare 4)) (fun _ => (1 : ℚ) / 4) := by
  intro h
  have hle := cg1_pline_z4_le_24_7 h
  have hsum : ∑ _p : Fin 4 × Fin 4, ((1 : ℚ) / 4) = 4 := by simp; norm_num
  rw [hsum] at hle
  norm_num at hle

-- 73. InCG2
theorem inCG2_pos : InCG2 (InPLine (cyclicSquare 4)) (fun _ => (0 : ℚ)) :=
  zero_mem_inCG2_pline_z4

theorem inCG2_neg : ¬ InCG2 (InPLine (cyclicSquare 4)) z4HalfWitness := by
  intro h
  have hle := s9_in_cg2_over_pline_z4 h
  rw [s9_not_cg1_over_pline_z4.2.1] at hle
  norm_num at hle

-- 74. z4S9
theorem z4S9_pos : z4S9.card = 9 :=
  z4S9_card_and_nu_le_two.1

theorem z4S9_neg : ((1, 2) : Fin 4 × Fin 4) ∉ z4S9 := by decide

-- 75. z4HalfWitness
theorem z4HalfWitness_pos : z4HalfWitness (0, 1) = (1 : ℚ) / 2 := by norm_num [z4HalfWitness]

theorem z4HalfWitness_neg : z4HalfWitness (0, 0) ≠ (1 : ℚ) / 2 := by norm_num [z4HalfWitness]

-- 76. z4S9CG1Witness
theorem z4S9CG1Witness_pos : z4S9CG1Witness (0, 1) = (7 : ℚ) / 26 := by norm_num [z4S9CG1Witness]

theorem z4S9CG1Witness_neg : z4S9CG1Witness (1, 2) ≠ (7 : ℚ) / 26 := by norm_num [z4S9CG1Witness]

-- 77. z4LineCG1Weight
theorem z4LineCG1Weight_pos : z4LineCG1Weight (3, 3) = 2 := by decide

theorem z4LineCG1Weight_neg : z4LineCG1Weight (0, 0) ≠ 1 := by decide

-- 78. ls9FewTrans
theorem ls9FewTrans_pos : transversalCount ls9FewTrans = 68 :=
  ls9FewTrans_transversalCount_eq_68

theorem ls9FewTrans_neg : (ls9FewTrans.entry 0 0).val ≠ 0 := by decide

/-! ## 3. Hypothesis-Satisfiability Witnesses for All 50 Binder-Bearing Compared Theorems -/

-- [C01] transversalCount_ge_sub_hammingDist_of_disjoint
theorem transversalCount_ge_sub_hammingDist_of_disjoint_nonvacuous :
    ∃ (n : ℕ) (L _L' : LatinSquare n) (T : Fin n → Equiv.Perm (Fin n))
      (_ : ∀ a, IsTransversal L (T a))
      (_ : ∀ a b, a ≠ b → ∀ r, T a r ≠ T b r), True :=
  ⟨1, cyclicSquare 1, cyclicSquare 1, fun _ => Equiv.refl (Fin 1),
    fun _ => cyclicSquare_odd_id_transversal 0,
    fun a b hab => absurd (Subsingleton.elim a b) hab, trivial⟩

-- [C02] IsOrthogonalMate.transversalCount_ge_sub_hammingDist
theorem transversalCount_ge_sub_hammingDist_nonvacuous :
    ∃ (n : ℕ) (L M : LatinSquare n) (_ : IsOrthogonalMate L M) (_L' : LatinSquare n), True :=
  ⟨1, cyclicSquare 1, cyclicSquare 1,
    (isOrthogonalMate_iff_injective _ _).mpr (fun a b _ => Subsingleton.elim a b),
    cyclicSquare 1, trivial⟩

-- [C03] cyclicSquare_even_no_transversal
theorem cyclicSquare_even_no_transversal_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_refl 1, trivial⟩

-- [C04] cyclicSquare_odd_has_transversal
theorem cyclicSquare_odd_has_transversal_nonvacuous :
    ∃ _k : ℕ, True :=
  ⟨0, trivial⟩

-- [C05] cyclicSquare_odd_transversalCount_pos
theorem cyclicSquare_odd_transversalCount_pos_nonvacuous :
    ∃ _k : ℕ, True :=
  ⟨0, trivial⟩

-- [C06] cyclicSquare_even_partialTransversal_card_le
theorem cyclicSquare_even_partialTransversal_card_le_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (S : Finset (Fin (2 * k) × Fin (2 * k)))
      (_ : IsPartialTransversal (cyclicSquare (2 * k)) S), True :=
  ⟨2, by omega, ({(0, 0), (1, 2)} : Finset (Fin 4 × Fin 4)), isPartialTransversal_pos, trivial⟩

-- [C08] delta_lemma_obstruction
theorem delta_lemma_obstruction_nonvacuous :
    ∃ (n : ℕ) (A : Type) (_ : AddCommGroup A) (L : LatinSquare n) (α β γ : Fin n → A)
      (_ : IsZeroDefectDelta L α β γ) (_ : deltaTarget α β γ ≠ 0), True :=
  ⟨2, ZMod 2, inferInstance, cyclicSquare 2,
    fun r => (r.val : ZMod 2), fun c => (c.val : ZMod 2), fun s => (s.val : ZMod 2),
    isZeroDefectDelta_pos, by rw [deltaTarget_pos]; decide, trivial⟩

-- [C09] delta_zero_defect_odd_no_go
theorem delta_zero_defect_odd_no_go_nonvacuous :
    ∃ (n : ℕ) (A : Type) (_ : AddCommGroup A) (_ : Odd n) (L : LatinSquare n)
      (α β γ : Fin n → A) (_ : IsZeroDefectDelta L α β γ), True :=
  ⟨1, ZMod 2, inferInstance, ⟨0, rfl⟩, cyclicSquare 1,
    fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => (add_zero (0 : ZMod 2)).symm, trivial⟩

-- [C10] defectQuad_max_lower_bound
theorem defectQuad_max_lower_bound_nonvacuous :
    ∃ (n U V W M : ℤ) (_ : 3 ≤ n) (_ : n % 2 = 1)
      (_ : U % 2 = 1) (_ : V % 2 = 1) (_ : W % 2 = 1)
      (_ : |U| ≤ n) (_ : |V| ≤ n) (_ : |W| ≤ n)
      (_ : (U + V + W) % 4 = (3 * n - 2) % 4)
      (_ : defectQuad n U V W ≤ M)
      (_ : defectQuad n (-U) (-V) W ≤ M)
      (_ : defectQuad n (-U) V (-W) ≤ M)
      (_ : defectQuad n U (-V) (-W) ≤ M), True :=
  ⟨3, 1, 1, 1, 10, by omega, rfl, rfl, rfl, rfl,
    by norm_num, by norm_num, by norm_num, by decide,
    by decide, by decide, by decide, by decide, trivial⟩

-- [C11] z2_defect_lower_bound
theorem z2_defect_lower_bound_nonvacuous :
    ∃ (n : ℕ) (_ : Odd n) (_L : LatinSquare n) (α β γ : Fin n → ZMod 2)
      (_ : z2TargetOdd α β γ), True :=
  ⟨3, ⟨1, rfl⟩, cyclicSquare 3,
    fun _ => 0, fun _ => 0, fun s => if s = 0 then 1 else 0,
    z2TargetOdd_pos, trivial⟩

-- [C12] z2_defect_tight
theorem z2_defect_tight_nonvacuous :
    ∃ (n : ℕ) (_ : Odd n), True :=
  ⟨3, ⟨1, rfl⟩, trivial⟩

-- [C13] z2_min_defect_dichotomy
theorem z2_min_defect_dichotomy_nonvacuous :
    ∃ (n : ℕ) (_ : Odd n), True :=
  ⟨5, ⟨2, rfl⟩, trivial⟩

-- [C15] odd_group_sq_bijective
theorem odd_group_sq_bijective_nonvacuous :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Odd (Fintype.card G)), True :=
  ⟨F21, instGroupF21, instFintypeF21, odd_card_F21, trivial⟩

-- [C16] odd_group_cayley_orthogonalMate
theorem odd_group_cayley_orthogonalMate_nonvacuous :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (n : ℕ)
      (_ : Odd (Fintype.card G)) (_ : Fin n ≃ G), True :=
  ⟨F21, instGroupF21, instFintypeF21, 21, odd_card_F21, f21Equiv, trivial⟩

-- [C17] cayleySquare_odd_has_orthogonalMate
theorem cayleySquare_odd_has_orthogonalMate_nonvacuous :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Odd (Fintype.card G)), True :=
  ⟨F21, instGroupF21, instFintypeF21, odd_card_F21, trivial⟩

-- [C18] odd_group_cayley_transversalCount_ge_sub_hamming
theorem odd_group_cayley_transversalCount_ge_sub_hamming_nonvacuous :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (n : ℕ)
      (_ : Odd (Fintype.card G)) (_ : Fin n ≃ G) (_ : LatinSquare n), True :=
  ⟨F21, instGroupF21, instFintypeF21, 21, odd_card_F21, f21Equiv, cyclicSquare 21, trivial⟩

-- [C19] odd_group_cayley_no_intercalate (conclusion is `False`, so trailing `hanti` is popped)
theorem odd_group_cayley_no_intercalate_nonvacuous :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (n : ℕ)
      (_ : Odd (Fintype.card G)) (e : Fin n ≃ G)
      (r₁ r₂ c₁ c₂ : Fin n) (_ : r₁ ≠ r₂) (_ : c₁ ≠ c₂)
      (_ : (cayleySquareOfEquiv e).entry r₁ c₁ = (cayleySquareOfEquiv e).entry r₂ c₂), True :=
  ⟨F21, instGroupF21, instFintypeF21, 21, odd_card_F21, f21Equiv,
    0, 1, 1, 0, by decide, by decide, by decide, trivial⟩

-- [C23] heteroExt_transversalCount_ge
theorem heteroExt_transversalCount_ge_nonvacuous :
    ∃ (m k : ℕ) (_ : 0 < k) (_ : LatinSquare m) (_ : Fin m → Fin m → LatinSquare k), True :=
  ⟨3, 5, by omega, cyclicSquare 3, hetero15Blocks, trivial⟩

-- [C28] turnIntercalate_involutive
theorem turnIntercalate_involutive_nonvacuous :
    ∃ (n : ℕ) (L : LatinSquare n) (_ : Intercalate L), True :=
  ⟨4, cyclicSquare 4, z4Intercalate, trivial⟩

-- [C29] turnIntercalate_hammingDist
theorem turnIntercalate_hammingDist_nonvacuous :
    ∃ (n : ℕ) (L : LatinSquare n) (_ : Intercalate L), True :=
  ⟨4, cyclicSquare 4, z4Intercalate, trivial⟩

-- [C30] intercalate_k2_empty
theorem intercalate_k2_empty_nonvacuous :
    ∃ (n : ℕ) (L : LatinSquare n) (_ : Intercalate L)
      (σ : Equiv.Perm (Fin n)) (_ : IsTransversal L σ), True :=
  ⟨4, kleinFourSquare, kleinFourIntercalate, kleinFourPerm, kleinFourPerm_isTransversal, trivial⟩

-- [C31] transversalCount_intercalate_partition
theorem transversalCount_intercalate_partition_nonvacuous :
    ∃ (n : ℕ) (L : LatinSquare n) (_ : Intercalate L), True :=
  ⟨4, kleinFourSquare, kleinFourIntercalate, trivial⟩

-- [C32] turnIntercalate_k0Transversals_eq
theorem turnIntercalate_k0Transversals_eq_nonvacuous :
    ∃ (n : ℕ) (L : LatinSquare n) (_ : Intercalate L), True :=
  ⟨4, kleinFourSquare, kleinFourIntercalate, trivial⟩

-- [C33] turnIntercalate_transversalCount_change
theorem turnIntercalate_transversalCount_change_nonvacuous :
    ∃ (n : ℕ) (L : LatinSquare n) (_ : Intercalate L), True :=
  ⟨4, kleinFourSquare, kleinFourIntercalate, trivial⟩

-- [C34] intercalateCount_cyclic_even
theorem intercalateCount_cyclic_even_nonvacuous :
    ∃ _m : ℕ, True :=
  ⟨2, trivial⟩

-- [C35] vandermonde_mul_signedSumCS
theorem vandermonde_mul_signedSumCS_nonvacuous :
    ∃ (n : ℕ) (_ : LatinSquare n), True :=
  ⟨3, cyclicSquare 3, trivial⟩

-- [C36] prime_not_dvd_vandermonde
theorem prime_not_dvd_vandermonde_nonvacuous :
    ∃ (p : ℕ) (_ : Nat.Prime p), True :=
  ⟨3, Nat.prime_three, trivial⟩

-- [C37] odd_cyclic_dvd_signedSumCS
theorem odd_cyclic_dvd_signedSumCS_nonvacuous :
    ∃ (n : ℕ) (_ : Odd n), True :=
  ⟨3, ⟨1, rfl⟩, trivial⟩

-- [C38] exists_unchanged_row_and_col_of_hamming_lt_two_mul
theorem exists_unchanged_row_and_col_of_hamming_lt_two_mul_nonvacuous :
    ∃ (n : ℕ) (L L' : LatinSquare n) (_ : LatinSquare.hammingDist L L' < 2 * n), True :=
  ⟨5, L5_d8, cyclicSquare 5, by rw [z5_perturbation_and_cofactor_radius.2.2.1]; omega, trivial⟩

-- [C39] unreduced_to_reduced_of_hamming_lt_two_mul
theorem unreduced_to_reduced_of_hamming_lt_two_mul_nonvacuous :
    ∃ (n : ℕ) (_ : NeZero n) (L : LatinSquare n)
      (_ : LatinSquare.hammingDist L (cyclicSquare n) < 2 * n), True :=
  ⟨5, inferInstance, L5_d8, by rw [z5_perturbation_and_cofactor_radius.2.2.1]; omega, trivial⟩

-- [C40] cofactorCS_translateCyclic_eq
theorem cofactorCS_translateCyclic_eq_nonvacuous :
    ∃ (n : ℕ) (_ : NeZero n) (_ : Odd n) (_ : LatinSquare n) (_ _ : Fin n), True :=
  ⟨5, inferInstance, ⟨2, rfl⟩, cyclicSquare 5, 0, 0, trivial⟩

-- [C43] z7_d9_all_t19_and_internal_cofactor_zero
theorem z7_d9_all_t19_and_internal_cofactor_zero_nonvacuous :
    ∃ (L : LatinSquare 7) (_ : LatinSquare.hammingDist L (cyclicSquare 7) = 9), True :=
  ⟨L7_d9_red, z7_perturbation_and_cofactor_radii.2.2.1.2.1, trivial⟩

-- [C44] best_wanless_4point_sums
theorem best_wanless_4point_sums_nonvacuous :
    ∃ (n : ℕ) (_ : LatinSquare n), True :=
  ⟨3, cyclicSquare 3, trivial⟩

-- [C45] best_wanless_walsh_hadamard
theorem best_wanless_walsh_hadamard_nonvacuous :
    ∃ (n : ℕ) (_ : LatinSquare n), True :=
  ⟨3, cyclicSquare 3, trivial⟩

-- [C46] total_sign_null_dvd_four
theorem total_sign_null_dvd_four_nonvacuous :
    ∃ (n : ℕ) (L : LatinSquare n) (_ : signedSumRC L = 0)
      (_ : signedSumRS L = 0) (_ : signedSumCS L = 0), True :=
  ⟨7, n7TotalNullWit24, n7TotalNullWit24_certified.2.1,
    n7TotalNullWit24_certified.2.2.1, n7TotalNullWit24_certified.2.2.2.1, trivial⟩

-- [C47] isotopy_preserves_transversalCount_and_abs_sums
theorem isotopy_preserves_transversalCount_and_abs_sums_nonvacuous :
    ∃ (n : ℕ) (_ : LatinSquare n) (_ _ _ : Equiv.Perm (Fin n)), True :=
  ⟨3, cyclicSquare 3, 1, 1, 1, trivial⟩

-- [C48] transpose_preserves_transversalCount_and_swaps_sums
theorem transpose_preserves_transversalCount_and_swaps_sums_nonvacuous :
    ∃ (n : ℕ) (_ : LatinSquare n), True :=
  ⟨3, cyclicSquare 3, trivial⟩

-- [C49] rowSymConj_preserves_transversalCount_and_swaps_sums
theorem rowSymConj_preserves_transversalCount_and_swaps_sums_nonvacuous :
    ∃ (n : ℕ) (_ : LatinSquare n), True :=
  ⟨3, cyclicSquare 3, trivial⟩

-- [C53] nonline_conflict_clique_card_le_four
theorem nonline_conflict_clique_card_le_four_nonvacuous :
    ∃ (n : ℕ) (L : LatinSquare n) (Q : Finset (Fin n × Fin n))
      (_ : IsConflictClique L Q) (_ : ¬ IsLineSubset L Q), True :=
  ⟨4, kleinFourSquare, ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (Fin 4 × Fin 4)),
    isConflictClique_pos, isLineSubset_neg, trivial⟩

-- [C54] conflict_clique_card_le_max_four
theorem conflict_clique_card_le_max_four_nonvacuous :
    ∃ (n : ℕ) (L : LatinSquare n) (Q : Finset (Fin n × Fin n))
      (_ : IsConflictClique L Q), True :=
  ⟨4, kleinFourSquare, ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (Fin 4 × Fin 4)),
    isConflictClique_pos, trivial⟩

-- [C55] inPClique_imp_inPLine
theorem inPClique_imp_inPLine_nonvacuous :
    ∃ (n : ℕ) (L : LatinSquare n) (x : Fin n × Fin n → ℚ) (_ : InPClique L x), True :=
  ⟨4, cyclicSquare 4, fun _ => 0, zero_mem_inPClique (cyclicSquare 4), trivial⟩

-- [C56] pline_obj_le_n
theorem pline_obj_le_n_nonvacuous :
    ∃ (n : ℕ) (L : LatinSquare n) (x : Fin n × Fin n → ℚ) (_ : InPLine L x), True :=
  ⟨4, cyclicSquare 4, fun _ => 0, zero_mem_inPLine (cyclicSquare 4), trivial⟩

-- [C57] clique_lp_collapse
theorem clique_lp_collapse_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n) (_ : LatinSquare n), True :=
  ⟨4, le_refl 4, cyclicSquare 4, trivial⟩

-- [C58] cg1_cut_sound
theorem cg1_cut_sound_nonvacuous :
    ∃ (E : Type) (_ : Fintype E) (P : (E → ℚ) → Prop) (a : E → ℤ) (b : ℚ)
      (_ : ∀ y, P y → ∑ e, (a e : ℚ) * y e ≤ b)
      (x : E → ℚ) (_ : P x) (_ : IsIntegerPoint x), True :=
  ⟨Fin 1, inferInstance, fun y => ∀ e, y e = 0, fun _ => 0, 0,
    fun _ _ => by simp, fun _ => 0, fun _ => rfl, zero_isIntegerPoint, trivial⟩

-- [C59] intPoint_mem_inCG1
theorem intPoint_mem_inCG1_nonvacuous :
    ∃ (E : Type) (_ : Fintype E) (P : (E → ℚ) → Prop) (x : E → ℚ)
      (_ : P x) (_ : IsIntegerPoint x), True :=
  ⟨Fin 1, inferInstance, fun y => ∀ e, y e = 0, fun _ => 0,
    fun _ => rfl, zero_isIntegerPoint, trivial⟩

-- [C60] valid_of_nonneg_multipliers
theorem valid_of_nonneg_multipliers_nonvacuous :
    ∃ (E ι : Type) (_ : Fintype E) (_ : Fintype ι) (P : (E → ℚ) → Prop)
      (_ : ∀ y, P y → ∀ e, 0 ≤ y e)
      (A : ι → E → ℚ) (b : ι → ℚ) (u : ι → ℚ)
      (_ : ∀ i, 0 ≤ u i)
      (_ : ∀ y, P y → ∀ i, ∑ e, A i e * y e ≤ b i)
      (a : E → ℤ)
      (_ : ∀ e, (a e : ℚ) ≤ ∑ i, u i * A i e)
      (x : E → ℚ) (_ : InCG1 P x), True :=
  ⟨Fin 1, Fin 1, inferInstance, inferInstance, fun y => ∀ e, y e = 0,
    fun _ hy e => le_of_eq (hy e).symm,
    fun _ _ => 0, fun _ => 0, fun _ => 0,
    fun _ => le_refl 0,
    fun _ _ _ => by simp,
    fun _ => 0,
    fun _ => by simp,
    fun _ => 0,
    intPoint_mem_inCG1 (fun _ => rfl) zero_isIntegerPoint,
    trivial⟩

-- [C61] z4_no_le8_01_cut
theorem z4_no_le8_01_cut_nonvacuous :
    ∃ (S : Finset (Fin 4 × Fin 4)) (_ : 5 ≤ S.card), True :=
  ⟨z4S9, by rw [z4S9_card_and_nu_le_two.1]; omega, trivial⟩

-- [C63] cg1_pclique_z4_le_32_9
theorem cg1_pclique_z4_le_32_9_nonvacuous :
    ∃ (x : Fin 4 × Fin 4 → ℚ) (_ : InCG1 (InPClique (cyclicSquare 4)) x), True :=
  ⟨fun _ => 0, zero_mem_inCG1_pclique_z4, trivial⟩

-- [C65] s9_in_cg2_over_pline_z4
theorem s9_in_cg2_over_pline_z4_nonvacuous :
    ∃ (x : Fin 4 × Fin 4 → ℚ) (_ : InCG2 (InPLine (cyclicSquare 4)) x), True :=
  ⟨fun _ => 0, zero_mem_inCG2_pline_z4, trivial⟩

-- [C68] cg1_pline_z4_le_24_7
theorem cg1_pline_z4_le_24_7_nonvacuous :
    ∃ (x : Fin 4 × Fin 4 → ℚ) (_ : InCG1 (InPLine (cyclicSquare 4)) x), True :=
  ⟨fun _ => 0, zero_mem_inCG1_pline_z4, trivial⟩

end RyserTransversals.Sanity
