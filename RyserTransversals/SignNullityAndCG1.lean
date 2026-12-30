/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RyserTransversals.Defs
public import RyserTransversals.Basic
public import RyserTransversals.DeltaAndGroupMates
public import RyserTransversals.IntercalatesAndRadii
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs

/-!
# Best–Wanless 4-Point Walsh–Hadamard Identity, $n = 7$ Total Sign-Nullity Witnesses, Maximal Conflict-Clique Bound, Clique-LP Collapse, & $\mathbb{Z}_4$ $\mathrm{CG}_1$ Upper-Bound Certificates and Exact Rank-2 Separation

Pure-kernel formalization of parastrophy sign-nullity and polyhedral Chvátal–Gomory bounds for `RyserTransversals`:

- **Best–Wanless 4-Point Identity & $4 \mid T(L)$ Nullspace Law:**
  Exact quadrant decomposition $(t_{++}, t_{+-}, t_{-+}, t_{--})$ of $(T, S_{rc}, S_{rs}, S_{cs})$,
  the 4-point Walsh–Hadamard inversion formula
  $4 t_{\epsilon_1, \epsilon_2} = T(L) + \epsilon_1 S_{rc}(L) + \epsilon_2 S_{rs}(L) + \epsilon_1 \epsilon_2 S_{cs}(L)$,
  $4 \mid T(L)$ under simultaneous vanishing $(S_{rc}, S_{rs}, S_{cs}) = (0, 0, 0)$, isotopy and
  $S_3$-parastrophy invariance of $T(L)$ and $\{|S_{rc}|, |S_{rs}|, |S_{cs}|\}$, and pure-kernel
  certification of both $n = 7$ total-sign-null main-class witnesses (`n7TotalNullWit24` with
  $T = 24$, $0$ bachelor cells, $15$ intercalates; `n7TotalNullWit16` with $T = 16$, $3$ bachelor
  cells, $16$ intercalates) plus benchmark finite witnesses for $n \le 7$ (`kleinFourSquare`,
  `n5NonGroup`, `n7LS7mu`, `n7Flip1`, `n7EvenPos`).
- **Maximal Conflict-Clique Bound, Clique-LP Collapse, & $\mathbb{Z}_4$ $\mathrm{CG}_1$
  Upper-Bound Certificates and Exact Rank-2 Separation:**
  - Every non-line conflict clique in any order-$n$ Latin square satisfies $|Q| \le 4$
    (`nonline_conflict_clique_card_le_four`).
  - For every $n \ge 4$ and every Latin square $L$ of order $n$, $\nu^*_{\mathrm{clique}}(L)
    = \nu^*_{\mathrm{line}}(L) = n$ (`clique_lp_collapse`).
  - General Chvátal–Gomory rank-1 cut soundness (`cg1_cut_sound`), closure `InCG1` / `InCG2`,
    and non-negative rational multiplier soundness (`valid_of_nonneg_multipliers`).
  - On $\mathbb{Z}_4$: no $(0, 1)$-inequality valid on the partial-transversal incidence hull of
    support $\le 8$ separates $x^* = \frac{1}{4}\mathbf{1}$ (`z4_no_le8_01_cut` for $5 \le |S| \le 8$, singletons for $1 \le |S| \le 4$), a 5-clique rational rank-1 multiplier upper-bound certificate over
    $P_{\mathrm{clique}}(\mathbb{Z}_4)$ proving $\sum x \le \frac{32}{9}$ for all
    $x \in \mathrm{CG}_1(P_{\mathrm{clique}}(\mathbb{Z}_4))$ (`cg1_pclique_z4_le_32_9`; an
    upper-bound certificate, not an exact full-closure optimum — by monotonicity
    $\mathrm{CG}_1(P_{\mathrm{clique}}) \subseteq \mathrm{CG}_1(P_{\mathrm{line}})$, the
    sharper $\frac{24}{7}$ bound also applies to $\mathrm{CG}_1(P_{\mathrm{clique}})$),
    failure of direct single-step rounding of $\sum_{S_9} x \le 2$ (`s9_not_cg1_over_pline_z4`),
    full $\mathrm{CG}_1(P_{\mathrm{line}}(\mathbb{Z}_4))$ separation at $\frac{27}{13} > 2$
    (`s9_cg1_witness_separates`), rank-2 validity (`s9_in_cg2_over_pline_z4`), and exact
    Chvátal rank $2$ of $\sum_{S_9} x \le 2$ over $P_{\mathrm{line}}(\mathbb{Z}_4)$
    (`s9_exact_cg_rank_two_over_pline_z4`), alongside the direct $\{\frac{k}{4}\}$ rank-1
    multiplier upper-bound certificate over $P_{\mathrm{line}}(\mathbb{Z}_4)$ proving
    $\sum x \le \frac{24}{7}$ (`cg1_pline_z4_le_24_7`) and the numerical ordering
    $\frac{24}{7} < \frac{32}{9} < 4$ with primal saturation of the translated
    `z4LineCG1Weight` cut system at $x = \frac{3}{14}\mathbf{1}$
    (`z4_cg1_hierarchy_strict_and_tight`; does not claim exact optima over full
    $\mathrm{CG}_1(P_{\mathrm{line}})$ or $\mathrm{CG}_1(P_{\mathrm{clique}})$).
Generated and checked by AI systems.
-/

@[expose] public section

namespace RyserTransversals

open scoped BigOperators

/-! ## Best–Wanless 4-Point Walsh–Hadamard Identity & $4 \mid T(L)$ Nullspace Law -/

private theorem sign_int_eq_one_or_neg_one (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Best–Wanless forward Walsh–Hadamard equations expressing $(T, S_{rc}, S_{rs}, S_{cs})$
in terms of $(t_{++}, t_{+-}, t_{-+}, t_{--})$. -/
theorem best_wanless_4point_sums {n : ℕ} (L : LatinSquare n) :
    (transversalCount L : ℤ) = (tPP L : ℤ) + tPM L + tMP L + tMM L ∧
    signedSumRC L = (tPP L : ℤ) + tPM L - tMP L - tMM L ∧
    signedSumRS L = (tPP L : ℤ) - tPM L + tMP L - tMM L ∧
    signedSumCS L = (tPP L : ℤ) - tPM L - tMP L + tMM L := by
  classical
  let T := transversalFinset L
  let Qpp := T.filter (fun σ => (Equiv.Perm.sign σ : ℤ) = 1 ∧ symSign L σ = 1)
  let Qpm := T.filter (fun σ => (Equiv.Perm.sign σ : ℤ) = 1 ∧ symSign L σ = -1)
  let Qmp := T.filter (fun σ => (Equiv.Perm.sign σ : ℤ) = -1 ∧ symSign L σ = 1)
  let Qmm := T.filter (fun σ => (Equiv.Perm.sign σ : ℤ) = -1 ∧ symSign L σ = -1)
  have hmem_trich : ∀ σ ∈ T,
      ((Equiv.Perm.sign σ : ℤ) = 1 ∨ (Equiv.Perm.sign σ : ℤ) = -1) ∧
      (symSign L σ = 1 ∨ symSign L σ = -1) := by
    intro σ hσ
    have htr : IsTransversal L σ := (mem_transversalFinset).mp hσ
    refine ⟨sign_int_eq_one_or_neg_one _, ?_⟩
    simp only [symSign, htr, ↓reduceDIte]
    exact sign_int_eq_one_or_neg_one _
  have hd1 : Disjoint Qpp Qpm := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hd2 : Disjoint (Qpp ∪ Qpm) Qmp := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    simp only [Qpp, Qpm, Qmp, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have hd3 : Disjoint ((Qpp ∪ Qpm) ∪ Qmp) Qmm := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    simp only [Qpp, Qpm, Qmp, Qmm, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> omega
  have hunion : ((Qpp ∪ Qpm) ∪ Qmp) ∪ Qmm = T := by
    ext σ
    simp only [Qpp, Qpm, Qmp, Qmm, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((h | h) | h) | h) <;> exact h.1
    · intro hσ
      rcases hmem_trich σ hσ with ⟨hrc | hrc, hrs | hrs⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hσ, hrc, hrs⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hσ, hrc, hrs⟩))
      · exact Or.inl (Or.inr ⟨hσ, hrc, hrs⟩)
      · exact Or.inr ⟨hσ, hrc, hrs⟩
  have hsum_split : ∀ f : Equiv.Perm (Fin n) → ℤ,
      ∑ σ ∈ T, f σ = (∑ σ ∈ Qpp, f σ) + (∑ σ ∈ Qpm, f σ) +
        (∑ σ ∈ Qmp, f σ) + (∑ σ ∈ Qmm, f σ) := by
    intro f
    rw [← hunion, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have hT : (transversalCount L : ℤ) = (tPP L : ℤ) + tPM L + tMP L + tMM L := by
    have hnat : transversalCount L = Qpp.card + Qpm.card + Qmp.card + Qmm.card := by
      unfold transversalCount
      change T.card = Qpp.card + Qpm.card + Qmp.card + Qmm.card
      rw [← hunion, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1]
    exact_mod_cast hnat
  have hRC : signedSumRC L = (tPP L : ℤ) + tPM L - tMP L - tMM L := by
    unfold signedSumRC
    rw [hsum_split]
    have s1 : ∑ σ ∈ Qpp, (Equiv.Perm.sign σ : ℤ) = (Qpp.card : ℤ) := by
      calc ∑ σ ∈ Qpp, (Equiv.Perm.sign σ : ℤ) = ∑ _σ ∈ Qpp, (1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => (Finset.mem_filter.mp h).2.1)
        _ = _ := by simp
    have s2 : ∑ σ ∈ Qpm, (Equiv.Perm.sign σ : ℤ) = (Qpm.card : ℤ) := by
      calc ∑ σ ∈ Qpm, (Equiv.Perm.sign σ : ℤ) = ∑ _σ ∈ Qpm, (1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => (Finset.mem_filter.mp h).2.1)
        _ = _ := by simp
    have s3 : ∑ σ ∈ Qmp, (Equiv.Perm.sign σ : ℤ) = -(Qmp.card : ℤ) := by
      calc ∑ σ ∈ Qmp, (Equiv.Perm.sign σ : ℤ) = ∑ _σ ∈ Qmp, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => (Finset.mem_filter.mp h).2.1)
        _ = _ := by simp
    have s4 : ∑ σ ∈ Qmm, (Equiv.Perm.sign σ : ℤ) = -(Qmm.card : ℤ) := by
      calc ∑ σ ∈ Qmm, (Equiv.Perm.sign σ : ℤ) = ∑ _σ ∈ Qmm, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => (Finset.mem_filter.mp h).2.1)
        _ = _ := by simp
    rw [s1, s2, s3, s4]; unfold tPP tPM tMP tMM; ring
  have hRS : signedSumRS L = (tPP L : ℤ) - tPM L + tMP L - tMM L := by
    unfold signedSumRS
    rw [hsum_split]
    have s1 : ∑ σ ∈ Qpp, symSign L σ = (Qpp.card : ℤ) := by
      calc ∑ σ ∈ Qpp, symSign L σ = ∑ _σ ∈ Qpp, (1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => (Finset.mem_filter.mp h).2.2)
        _ = _ := by simp
    have s2 : ∑ σ ∈ Qpm, symSign L σ = -(Qpm.card : ℤ) := by
      calc ∑ σ ∈ Qpm, symSign L σ = ∑ _σ ∈ Qpm, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => (Finset.mem_filter.mp h).2.2)
        _ = _ := by simp
    have s3 : ∑ σ ∈ Qmp, symSign L σ = (Qmp.card : ℤ) := by
      calc ∑ σ ∈ Qmp, symSign L σ = ∑ _σ ∈ Qmp, (1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => (Finset.mem_filter.mp h).2.2)
        _ = _ := by simp
    have s4 : ∑ σ ∈ Qmm, symSign L σ = -(Qmm.card : ℤ) := by
      calc ∑ σ ∈ Qmm, symSign L σ = ∑ _σ ∈ Qmm, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => (Finset.mem_filter.mp h).2.2)
        _ = _ := by simp
    rw [s1, s2, s3, s4]; unfold tPP tPM tMP tMM; ring
  have hCS : signedSumCS L = (tPP L : ℤ) - tPM L - tMP L + tMM L := by
    unfold signedSumCS
    rw [hsum_split]
    have s1 : ∑ σ ∈ Qpp, (Equiv.Perm.sign σ : ℤ) * symSign L σ = (Qpp.card : ℤ) := by
      calc ∑ σ ∈ Qpp, (Equiv.Perm.sign σ : ℤ) * symSign L σ = ∑ _σ ∈ Qpp, (1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => by
              have hh := (Finset.mem_filter.mp h).2; rw [hh.1, hh.2]; norm_num)
        _ = _ := by simp
    have s2 : ∑ σ ∈ Qpm, (Equiv.Perm.sign σ : ℤ) * symSign L σ = -(Qpm.card : ℤ) := by
      calc ∑ σ ∈ Qpm, (Equiv.Perm.sign σ : ℤ) * symSign L σ = ∑ _σ ∈ Qpm, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => by
              have hh := (Finset.mem_filter.mp h).2; rw [hh.1, hh.2]; norm_num)
        _ = _ := by simp
    have s3 : ∑ σ ∈ Qmp, (Equiv.Perm.sign σ : ℤ) * symSign L σ = -(Qmp.card : ℤ) := by
      calc ∑ σ ∈ Qmp, (Equiv.Perm.sign σ : ℤ) * symSign L σ = ∑ _σ ∈ Qmp, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => by
              have hh := (Finset.mem_filter.mp h).2; rw [hh.1, hh.2]; norm_num)
        _ = _ := by simp
    have s4 : ∑ σ ∈ Qmm, (Equiv.Perm.sign σ : ℤ) * symSign L σ = (Qmm.card : ℤ) := by
      calc ∑ σ ∈ Qmm, (Equiv.Perm.sign σ : ℤ) * symSign L σ = ∑ _σ ∈ Qmm, (1 : ℤ) :=
            Finset.sum_congr rfl (fun σ h => by
              have hh := (Finset.mem_filter.mp h).2; rw [hh.1, hh.2]; norm_num)
        _ = _ := by simp
    rw [s1, s2, s3, s4]; unfold tPP tPM tMP tMM; ring
  exact ⟨hT, hRC, hRS, hCS⟩

/-- **Best–Wanless 4-Point Walsh–Hadamard Identity:**
For any order-$n$ Latin square $L$,
$4 t_{\epsilon_1, \epsilon_2} = T(L) + \epsilon_1 S_{rc}(L) + \epsilon_2 S_{rs}(L)
+ \epsilon_1 \epsilon_2 S_{cs}(L)$. -/
theorem best_wanless_walsh_hadamard {n : ℕ} (L : LatinSquare n) :
    4 * (tPP L : ℤ) = (transversalCount L : ℤ) + signedSumRC L + signedSumRS L + signedSumCS L ∧
    4 * (tPM L : ℤ) = (transversalCount L : ℤ) + signedSumRC L - signedSumRS L - signedSumCS L ∧
    4 * (tMP L : ℤ) = (transversalCount L : ℤ) - signedSumRC L + signedSumRS L - signedSumCS L ∧
    4 * (tMM L : ℤ) = (transversalCount L : ℤ) - signedSumRC L - signedSumRS L + signedSumCS L := by
  rcases best_wanless_4point_sums L with ⟨hT, hRC, hRS, hCS⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Total Sign-Nullity $4 \mid T(L)$ Criterion:**
Simultaneous vanishing $S_{rc}(L) = S_{rs}(L) = S_{cs}(L) = 0$ forces
$t_{++} = t_{+-} = t_{-+} = t_{--} = T(L)/4$ and hence $4 \mid T(L)$. -/
theorem total_sign_null_dvd_four {n : ℕ} (L : LatinSquare n)
    (hrc : signedSumRC L = 0) (hrs : signedSumRS L = 0) (hcs : signedSumCS L = 0) :
    tPP L = tPM L ∧ tPM L = tMP L ∧ tMP L = tMM L ∧
    transversalCount L = 4 * tPP L ∧ 4 ∣ transversalCount L := by
  rcases best_wanless_walsh_hadamard L with ⟨h1, h2, h3, h4⟩
  rw [hrc, hrs, hcs] at h1 h2 h3 h4
  refine ⟨by omega, by omega, by omega, by omega, ⟨tPP L, by omega⟩⟩

/-! ### Isotopy & $S_3$ Parastrophy Invariance of $T(L)$ and $\{|S_{rc}|, |S_{rs}|, |S_{cs}|\}$ -/

/-- Isotopisms preserve `T(L)` and each of `|S_rc|`, `|S_rs|`, `|S_cs|`. -/
theorem isotopy_preserves_transversalCount_and_abs_sums {n : ℕ} (L : LatinSquare n)
    (πr πc πs : Equiv.Perm (Fin n)) :
    let L' := applyIsotopy L πr πc πs
    transversalCount L' = transversalCount L ∧
    |signedSumRC L'| = |signedSumRC L| ∧
    |signedSumRS L'| = |signedSumRS L| ∧
    |signedSumCS L'| = |signedSumCS L| := by
  intro L'
  have hbij_tr : ∀ σ : Equiv.Perm (Fin n),
      IsTransversal L' σ ↔ IsTransversal L (πc * σ * πr.symm) := by
    intro σ
    rw [isTransversal_iff_injective, isTransversal_iff_injective]
    constructor
    · intro h r₁ r₂ heq
      have h' : L'.entry (πr.symm r₁) (σ (πr.symm r₁)) = L'.entry (πr.symm r₂) (σ (πr.symm r₂)) := by
        dsimp only [L', applyIsotopy, LatinSquare.ofInjective]
        simp only [Equiv.apply_symm_apply]
        exact congrArg πs heq
      exact πr.symm.injective (h h')
    · intro h r₁ r₂ heq
      dsimp only [L', applyIsotopy, LatinSquare.ofInjective] at heq
      have h1 := πs.injective heq
      have h2 : L.entry (πr r₁) ((πc * σ * πr.symm) (πr r₁)) =
          L.entry (πr r₂) ((πc * σ * πr.symm) (πr r₂)) := by
        simpa [Equiv.Perm.mul_apply] using h1
      exact πr.injective (h h2)
  have hsym_rel : ∀ σ : Equiv.Perm (Fin n), (h1 : IsTransversal L' σ) →
      (h2 : IsTransversal L (πc * σ * πr.symm)) →
      h1.symPerm = πs * h2.symPerm * πr := by
    intro σ h1 h2
    ext r
    simp [L', applyIsotopy, LatinSquare.ofInjective, Equiv.Perm.mul_apply]
  have hcancel : ∀ τ : Equiv.Perm (Fin n), πc * (πc.symm * τ * πr) * πr.symm = τ := fun τ => by
    ext x; simp [Equiv.Perm.mul_apply]
  have hT : transversalCount L' = transversalCount L := by
    unfold transversalCount
    refine Finset.card_bij (fun σ _ => πc * σ * πr.symm) ?_ ?_ ?_
    · intro σ hσ; rw [mem_transversalFinset] at hσ ⊢; exact (hbij_tr σ).mp hσ
    · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel (mul_right_cancel heq)
    · intro τ hτ
      refine ⟨πc.symm * τ * πr, ?_, hcancel τ⟩
      rw [mem_transversalFinset] at hτ ⊢
      rw [hbij_tr, hcancel τ]
      exact hτ
  have hunit_abs : ∀ (u : ℤˣ) (x : ℤ), |(u : ℤ) * x| = |x| := by
    intro u x
    rcases sign_int_eq_one_or_neg_one u with h | h <;> simp [h]
  have hRC : |signedSumRC L'| = |signedSumRC L| := by
    have hmul : signedSumRC L =
        ((Equiv.Perm.sign πc * Equiv.Perm.sign πr : ℤˣ) : ℤ) * signedSumRC L' := by
      unfold signedSumRC
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun σ _ => πc * σ * πr.symm) ?_ ?_ ?_ ?_
      · intro σ hσ; rw [mem_transversalFinset] at hσ ⊢; exact (hbij_tr σ).mp hσ
      · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel (mul_right_cancel heq)
      · intro τ hτ
        refine ⟨πc.symm * τ * πr, ?_, hcancel τ⟩
        rw [mem_transversalFinset] at hτ ⊢; rw [hbij_tr, hcancel τ]; exact hτ
      · intro σ _
        have hsr : Equiv.Perm.sign πr.symm = Equiv.Perm.sign πr := Equiv.Perm.sign_inv πr
        simp only [map_mul, hsr, Units.val_mul]
        ring
    rw [hmul, hunit_abs]
  have hRS : |signedSumRS L'| = |signedSumRS L| := by
    have hmul : signedSumRS L' =
        ((Equiv.Perm.sign πs * Equiv.Perm.sign πr : ℤˣ) : ℤ) * signedSumRS L := by
      unfold signedSumRS
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun σ _ => πc * σ * πr.symm) ?_ ?_ ?_ ?_
      · intro σ hσ; rw [mem_transversalFinset] at hσ ⊢; exact (hbij_tr σ).mp hσ
      · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel (mul_right_cancel heq)
      · intro τ hτ
        refine ⟨πc.symm * τ * πr, ?_, hcancel τ⟩
        rw [mem_transversalFinset] at hτ ⊢; rw [hbij_tr, hcancel τ]; exact hτ
      · intro σ hσ
        have h1 : IsTransversal L' σ := (mem_transversalFinset).mp hσ
        have h2 : IsTransversal L (πc * σ * πr.symm) := (hbij_tr σ).mp h1
        simp only [symSign, h1, h2, ↓reduceDIte, hsym_rel σ h1 h2, map_mul, Units.val_mul]
        ring
    rw [hmul, hunit_abs]
  have hCS : |signedSumCS L'| = |signedSumCS L| := by
    have hmul : signedSumCS L' =
        ((Equiv.Perm.sign πc * Equiv.Perm.sign πs : ℤˣ) : ℤ) * signedSumCS L := by
      unfold signedSumCS
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun σ _ => πc * σ * πr.symm) ?_ ?_ ?_ ?_
      · intro σ hσ; rw [mem_transversalFinset] at hσ ⊢; exact (hbij_tr σ).mp hσ
      · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel (mul_right_cancel heq)
      · intro τ hτ
        refine ⟨πc.symm * τ * πr, ?_, hcancel τ⟩
        rw [mem_transversalFinset] at hτ ⊢; rw [hbij_tr, hcancel τ]; exact hτ
      · intro σ hσ
        have h1 : IsTransversal L' σ := (mem_transversalFinset).mp hσ
        have h2 : IsTransversal L (πc * σ * πr.symm) := (hbij_tr σ).mp h1
        have hsr_inv : Equiv.Perm.sign πr.symm = Equiv.Perm.sign πr := Equiv.Perm.sign_inv πr
        simp only [symSign, h1, h2, ↓reduceDIte, hsym_rel σ h1 h2, map_mul,
          hsr_inv, Units.val_mul]
        rcases sign_int_eq_one_or_neg_one (Equiv.Perm.sign πc) with hc | hc <;>
        rcases sign_int_eq_one_or_neg_one (Equiv.Perm.sign πr) with hr | hr <;>
          simp only [hc, hr] <;> ring
    rw [hmul, hunit_abs]
  exact ⟨hT, hRC, hRS, hCS⟩

/-- Transposition preserves `T(L)` and `S_rc`, and swaps `S_rs ↔ S_cs`. -/
theorem transpose_preserves_transversalCount_and_swaps_sums {n : ℕ} (L : LatinSquare n) :
    transversalCount L.transpose = transversalCount L ∧
    signedSumRC L.transpose = signedSumRC L ∧
    signedSumRS L.transpose = signedSumCS L ∧
    signedSumCS L.transpose = signedSumRS L := by
  have hbij_tr : ∀ σ : Equiv.Perm (Fin n),
      IsTransversal L.transpose σ ↔ IsTransversal L σ.symm := by
    intro σ
    rw [isTransversal_iff_injective, isTransversal_iff_injective]
    constructor
    · intro h r₁ r₂ heq
      have h' : L.transpose.entry (σ.symm r₁) (σ (σ.symm r₁)) =
          L.transpose.entry (σ.symm r₂) (σ (σ.symm r₂)) := by
        simpa [LatinSquare.transpose, LatinSquare.ofInjective] using heq
      exact σ.symm.injective (h h')
    · intro h r₁ r₂ heq
      have h' : L.entry (σ r₁) (σ.symm (σ r₁)) = L.entry (σ r₂) (σ.symm (σ r₂)) := by
        simpa [LatinSquare.transpose, LatinSquare.ofInjective] using heq
      exact σ.injective (h h')
  have hsym_rel : ∀ σ : Equiv.Perm (Fin n), (h1 : IsTransversal L.transpose σ) →
      (h2 : IsTransversal L σ.symm) →
      h1.symPerm = h2.symPerm * σ := by
    intro σ h1 h2
    ext r
    simp [LatinSquare.transpose, LatinSquare.ofInjective]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold transversalCount
    refine Finset.card_bij (fun σ _ => σ.symm) ?_ ?_ ?_
    · intro σ hσ; rw [mem_transversalFinset] at hσ ⊢; exact (hbij_tr σ).mp hσ
    · intro σ₁ _ σ₂ _ h; exact Equiv.symm_bijective.1 h
    · intro τ hτ
      exact ⟨τ.symm, by rw [mem_transversalFinset] at hτ ⊢; rw [hbij_tr]; simpa using hτ,
        Equiv.symm_symm τ⟩
  · unfold signedSumRC
    refine Finset.sum_bij (fun σ _ => σ.symm) ?_ ?_ ?_ ?_
    · intro σ hσ; rw [mem_transversalFinset] at hσ ⊢; exact (hbij_tr σ).mp hσ
    · intro σ₁ _ σ₂ _ h; exact Equiv.symm_bijective.1 h
    · intro τ hτ
      exact ⟨τ.symm, by rw [mem_transversalFinset] at hτ ⊢; rw [hbij_tr]; simpa using hτ,
        Equiv.symm_symm τ⟩
    · intro σ _; simp
  · unfold signedSumRS signedSumCS
    refine Finset.sum_bij (fun σ _ => σ.symm) ?_ ?_ ?_ ?_
    · intro σ hσ; rw [mem_transversalFinset] at hσ ⊢; exact (hbij_tr σ).mp hσ
    · intro σ₁ _ σ₂ _ h; exact Equiv.symm_bijective.1 h
    · intro τ hτ
      exact ⟨τ.symm, by rw [mem_transversalFinset] at hτ ⊢; rw [hbij_tr]; simpa using hτ,
        Equiv.symm_symm τ⟩
    · intro σ hσ
      have h1 : IsTransversal L.transpose σ := (mem_transversalFinset).mp hσ
      have h2 : IsTransversal L σ.symm := (hbij_tr σ).mp h1
      have hs : Equiv.Perm.sign σ.symm = Equiv.Perm.sign σ := Equiv.Perm.sign_inv σ
      simp only [symSign, h1, h2, ↓reduceDIte, hsym_rel σ h1 h2, map_mul,
        hs, Units.val_mul]
      ring
  · unfold signedSumCS signedSumRS
    refine Finset.sum_bij (fun σ _ => σ.symm) ?_ ?_ ?_ ?_
    · intro σ hσ; rw [mem_transversalFinset] at hσ ⊢; exact (hbij_tr σ).mp hσ
    · intro σ₁ _ σ₂ _ h; exact Equiv.symm_bijective.1 h
    · intro τ hτ
      exact ⟨τ.symm, by rw [mem_transversalFinset] at hτ ⊢; rw [hbij_tr]; simpa using hτ,
        Equiv.symm_symm τ⟩
    · intro σ hσ
      have h1 : IsTransversal L.transpose σ := (mem_transversalFinset).mp hσ
      have h2 : IsTransversal L σ.symm := (hbij_tr σ).mp h1
      have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
        rcases sign_int_eq_one_or_neg_one (Equiv.Perm.sign σ) with h | h <;> simp [h]
      simp only [symSign, h1, h2, ↓reduceDIte, hsym_rel σ h1 h2, map_mul, Units.val_mul]
      linear_combination (Equiv.Perm.sign h2.symPerm : ℤ) * hsq

/-- Row–symbol conjugate preserves `T(L)` and `S_rs`, and swaps `S_rc ↔ S_cs`. -/
theorem rowSymConj_preserves_transversalCount_and_swaps_sums {n : ℕ} (L : LatinSquare n) :
    transversalCount L.rowSymConj = transversalCount L ∧
    signedSumRC L.rowSymConj = signedSumCS L ∧
    signedSumRS L.rowSymConj = signedSumRS L ∧
    signedSumCS L.rowSymConj = signedSumRC L := by
  let fwd : {σ // IsTransversal L σ} → {σ' // IsTransversal L.rowSymConj σ'} := fun ⟨σ, h⟩ =>
    ⟨σ * h.symPerm.symm, by
      rw [isTransversal_iff_injective]
      intro s₁ s₂ heq
      have hval : ∀ s : Fin n, L.rowSymConj.entry s ((σ * h.symPerm.symm) s) = h.symPerm.symm s := by
        intro s
        dsimp only [LatinSquare.rowSymConj, LatinSquare.ofInjective, Equiv.Perm.mul_apply]
        apply (L.colEquiv (σ (h.symPerm.symm s))).injective
        rw [Equiv.apply_symm_apply]
        simp [LatinSquare.colEquiv_apply, ← IsTransversal.symPerm_apply h]
      dsimp only at heq
      rw [hval s₁, hval s₂] at heq
      exact h.symPerm.symm.injective heq⟩
  let bwd : {σ' // IsTransversal L.rowSymConj σ'} → {σ // IsTransversal L σ} := fun ⟨σ', h'⟩ =>
    ⟨σ' * h'.symPerm.symm, by
      rw [isTransversal_iff_injective]
      intro r₁ r₂ heq
      have hval : ∀ r : Fin n, L.entry r ((σ' * h'.symPerm.symm) r) = h'.symPerm.symm r := by
        intro r
        have h1 : (L.colEquiv (σ' (h'.symPerm.symm r))).symm (h'.symPerm.symm r) = r := by
          have ha := h'.symPerm.apply_symm_apply r
          rw [IsTransversal.symPerm_apply h'] at ha
          exact ha
        have h2 := congrArg (L.colEquiv (σ' (h'.symPerm.symm r))) h1
        simpa [LatinSquare.colEquiv_apply, Equiv.Perm.mul_apply] using h2.symm
      dsimp only at heq
      rw [hval r₁, hval r₂] at heq
      exact h'.symPerm.symm.injective heq⟩
  have hsym_fwd : ∀ x : {σ // IsTransversal L σ}, (fwd x).2.symPerm = x.2.symPerm.symm := by
    rintro ⟨σ, h⟩
    apply Equiv.ext
    intro s
    rw [IsTransversal.symPerm_apply]
    dsimp only [fwd, LatinSquare.rowSymConj, LatinSquare.ofInjective, Equiv.Perm.mul_apply]
    apply (L.colEquiv (σ (h.symPerm.symm s))).injective
    rw [Equiv.apply_symm_apply]
    simp [LatinSquare.colEquiv_apply, ← IsTransversal.symPerm_apply h]
  have hfb : ∀ x, bwd (fwd x) = x := by
    rintro ⟨σ, h⟩
    apply Subtype.ext
    change (σ * h.symPerm.symm) * (fwd ⟨σ, h⟩).2.symPerm.symm = σ
    rw [hsym_fwd ⟨σ, h⟩, Equiv.symm_symm]
    ext a; simp only [Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  have hbf : ∀ y, fwd (bwd y) = y := by
    rintro ⟨σ', h'⟩
    apply Subtype.ext
    have hsym_bwd : (bwd ⟨σ', h'⟩).2.symPerm = h'.symPerm.symm := by
      apply Equiv.ext
      intro r
      rw [IsTransversal.symPerm_apply]
      dsimp only [bwd, Equiv.Perm.mul_apply]
      have h1 : (L.colEquiv (σ' (h'.symPerm.symm r))).symm (h'.symPerm.symm r) = r := by
        have ha := h'.symPerm.apply_symm_apply r
        rw [IsTransversal.symPerm_apply h'] at ha
        exact ha
      have h2 := congrArg (L.colEquiv (σ' (h'.symPerm.symm r))) h1
      simpa [LatinSquare.colEquiv_apply] using h2.symm
    change (σ' * h'.symPerm.symm) * (bwd ⟨σ', h'⟩).2.symPerm.symm = σ'
    rw [hsym_bwd, Equiv.symm_symm]
    ext a; simp only [Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  let heq_equiv : {σ // IsTransversal L σ} ≃ {σ' // IsTransversal L.rowSymConj σ'} :=
    ⟨fwd, bwd, hfb, hbf⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : transversalCount L = Fintype.card {σ // IsTransversal L σ} := by
      unfold transversalCount; rw [Fintype.card_subtype]; rfl
    have h2 : transversalCount L.rowSymConj = Fintype.card {σ' // IsTransversal L.rowSymConj σ'} := by
      unfold transversalCount; rw [Fintype.card_subtype]; rfl
    rw [h1, h2]
    exact (Fintype.card_congr heq_equiv).symm
  · have h1 : signedSumRC L.rowSymConj =
        ∑ y : {σ' // IsTransversal L.rowSymConj σ'}, (Equiv.Perm.sign y.1 : ℤ) := by
      unfold signedSumRC
      rw [← Finset.sum_attach (transversalFinset L.rowSymConj)]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => mem_transversalFinset)) _ _ (fun _ => rfl)
    have h2 : signedSumCS L =
        ∑ x : {σ // IsTransversal L σ}, (Equiv.Perm.sign x.1 : ℤ) * (Equiv.Perm.sign x.2.symPerm : ℤ) := by
      unfold signedSumCS
      rw [← Finset.sum_attach (transversalFinset L)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => mem_transversalFinset)) _ _ ?_
      intro ⟨σ, hσ⟩
      have htr : IsTransversal L σ := (mem_transversalFinset).mp hσ
      simp [symSign, htr]
    rw [h1, h2]
    symm
    exact Fintype.sum_equiv heq_equiv _ _ (fun ⟨σ, h⟩ => by
      have hs : Equiv.Perm.sign h.symPerm.symm = Equiv.Perm.sign h.symPerm := Equiv.Perm.sign_inv h.symPerm
      simp [heq_equiv, fwd, map_mul, hs])
  · have h1 : signedSumRS L.rowSymConj =
        ∑ y : {σ' // IsTransversal L.rowSymConj σ'}, (Equiv.Perm.sign y.2.symPerm : ℤ) := by
      unfold signedSumRS
      rw [← Finset.sum_attach (transversalFinset L.rowSymConj)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => mem_transversalFinset)) _ _ ?_
      intro ⟨σ', hσ'⟩
      have htr : IsTransversal L.rowSymConj σ' := (mem_transversalFinset).mp hσ'
      simp [symSign, htr]
    have h2 : signedSumRS L =
        ∑ x : {σ // IsTransversal L σ}, (Equiv.Perm.sign x.2.symPerm : ℤ) := by
      unfold signedSumRS
      rw [← Finset.sum_attach (transversalFinset L)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => mem_transversalFinset)) _ _ ?_
      intro ⟨σ, hσ⟩
      have htr : IsTransversal L σ := (mem_transversalFinset).mp hσ
      simp [symSign, htr]
    rw [h1, h2]
    symm
    exact Fintype.sum_equiv heq_equiv _ _ (fun x => by
      have hs : Equiv.Perm.sign x.2.symPerm.symm = Equiv.Perm.sign x.2.symPerm := Equiv.Perm.sign_inv x.2.symPerm
      simp [heq_equiv, hsym_fwd x, hs])
  · have h1 : signedSumCS L.rowSymConj =
        ∑ y : {σ' // IsTransversal L.rowSymConj σ'},
          (Equiv.Perm.sign y.1 : ℤ) * (Equiv.Perm.sign y.2.symPerm : ℤ) := by
      unfold signedSumCS
      rw [← Finset.sum_attach (transversalFinset L.rowSymConj)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => mem_transversalFinset)) _ _ ?_
      intro ⟨σ', hσ'⟩
      have htr : IsTransversal L.rowSymConj σ' := (mem_transversalFinset).mp hσ'
      simp [symSign, htr]
    have h2 : signedSumRC L =
        ∑ x : {σ // IsTransversal L σ}, (Equiv.Perm.sign x.1 : ℤ) := by
      unfold signedSumRC
      rw [← Finset.sum_attach (transversalFinset L)]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => mem_transversalFinset)) _ _ (fun _ => rfl)
    rw [h1, h2]
    symm
    exact Fintype.sum_equiv heq_equiv _ _ (fun x => by
      have hsq : (Equiv.Perm.sign x.2.symPerm : ℤ) * (Equiv.Perm.sign x.2.symPerm : ℤ) = 1 := by
        rcases sign_int_eq_one_or_neg_one (Equiv.Perm.sign x.2.symPerm) with h | h <;> simp [h]
      have hs : Equiv.Perm.sign x.2.symPerm.symm = Equiv.Perm.sign x.2.symPerm := Equiv.Perm.sign_inv x.2.symPerm
      simp only [heq_equiv, Equiv.coe_fn_mk, hsym_fwd x, fwd, map_mul, hs, Units.val_mul]
      linear_combination -(Equiv.Perm.sign x.1 : ℤ) * hsq)

/-! ### Pure-Kernel Signed-Sum & Bachelor-Cell Evaluators -/

/-- Pure-kernel evaluator for `signedSumRC L`. -/
def evalSignedSumRC (g : List (List ℕ)) (n : ℕ) : ℤ :=
  ((enumTransversals g n).map listSignInt).sum

/-- Pure-kernel evaluator for `signedSumRS L`. -/
def evalSignedSumRS (g : List (List ℕ)) (n : ℕ) : ℤ :=
  ((enumTransversals g n).map (fun cs => listSignInt (listSymPerm g cs))).sum

/-- Pure-kernel evaluator for `signedSumCS L`. -/
def evalSignedSumCS (g : List (List ℕ)) (n : ℕ) : ℤ :=
  ((enumTransversals g n).map (fun cs => listSignInt cs * listSignInt (listSymPerm g cs))).sum

theorem signedSumRC_eq_eval {n : ℕ} (L : LatinSquare n) :
    signedSumRC L = evalSignedSumRC L.toGrid n := by
  unfold signedSumRC evalSignedSumRC
  rw [← sum_transversalFinset_eq_enumTransversals L listSignInt]
  refine Finset.sum_congr rfl fun σ _ => (listSignInt_ofFn_eq_sign σ).symm

theorem signedSumRS_eq_eval {n : ℕ} (L : LatinSquare n) :
    signedSumRS L = evalSignedSumRS L.toGrid n := by
  unfold signedSumRS evalSignedSumRS
  rw [← sum_transversalFinset_eq_enumTransversals L (fun cs => listSignInt (listSymPerm L.toGrid cs))]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have htr : IsTransversal L σ := (mem_transversalFinset).mp hσ
  simp only [symSign, htr, ↓reduceDIte]
  rw [listSymPerm_permToList L htr, permToList, listSignInt_ofFn_eq_sign]

theorem signedSumCS_eq_eval {n : ℕ} (L : LatinSquare n) :
    signedSumCS L = evalSignedSumCS L.toGrid n := by
  unfold signedSumCS evalSignedSumCS
  rw [← sum_transversalFinset_eq_enumTransversals L
    (fun cs => listSignInt cs * listSignInt (listSymPerm L.toGrid cs))]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have htr : IsTransversal L σ := (mem_transversalFinset).mp hσ
  simp only [symSign, htr, ↓reduceDIte]
  rw [listSymPerm_permToList L htr, permToList, permToList, listSignInt_ofFn_eq_sign,
    listSignInt_ofFn_eq_sign]

/-- Pure-kernel bachelor-cell predicate via `enumTransversals`. -/
theorem isBachelorCell_iff_enum {n : ℕ} (L : LatinSquare n) (r c : Fin n) :
    IsBachelorCell L r c ↔
      (enumTransversals L.toGrid n).all (fun cs => cs.getD r.val n != c.val) = true := by
  unfold IsBachelorCell
  rw [List.all_eq_true]
  constructor
  · intro h cs hcs
    rcases (mem_enumTransversals_iff L cs).mp hcs with ⟨σ, htr, rfl⟩
    have hne := h σ htr
    have hget : (permToList σ).getD r.val n = (σ r).val := by
      simp [permToList, List.getD, r.isLt]
    rw [hget]
    exact bne_iff_ne.mpr (fun hv => hne (Fin.ext hv))
  · intro hall σ htr heq
    have hmem : permToList σ ∈ enumTransversals L.toGrid n :=
      (mem_enumTransversals_iff L _).mpr ⟨σ, htr, rfl⟩
    have hne := bne_iff_ne.mp (hall _ hmem)
    have hget : (permToList σ).getD r.val n = (σ r).val := by
      simp [permToList, List.getD, r.isLt]
    rw [hget, heq] at hne
    exact hne rfl

theorem bachelorCellCount_eq_eval {n : ℕ} (L : LatinSquare n) :
    bachelorCellCount L =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => (enumTransversals L.toGrid n).all (fun cs => cs.getD p.1.val n != p.2.val) = true)).card := by
  unfold bachelorCellCount
  congr 1
  ext p
  simp [isBachelorCell_iff_enum]

/-! ### Pure-Kernel Certification of the Two $n = 7$ Total Sign-Nullity Witnesses & $n \le 7$ Benchmarks -/

private theorem intercalateCount_eq_nested {n : ℕ} (L : LatinSquare n) :
    intercalateCount L =
      ∑ r1 : Fin n, ∑ r2 : Fin n,
        if r1 < r2 then
          ∑ c1 : Fin n, ∑ c2 : Fin n,
            if c1 < c2 then
              if L.entry r1 c1 = L.entry r2 c2 ∧ L.entry r1 c2 = L.entry r2 c1 then 1 else 0
            else 0
        else 0 := by
  unfold intercalateCount
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
  by_cases hr : r1 < r2
  · simp only [hr, true_and, ↓reduceIte]
    refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
    by_cases hc : c1 < c2 <;> simp [hc]
  · simp [hr]

/-- **Pure-Kernel Certification of `n7TotalNullWit24`:**
$T = 24$, $S_{rc} = S_{rs} = S_{cs} = 0$, $(t_{++}, t_{+-}, t_{-+}, t_{--}) = (6, 6, 6, 6)$,
$0$ bachelor cells, and $15$ intercalates. -/
theorem n7TotalNullWit24_certified :
    transversalCount n7TotalNullWit24 = 24 ∧
    signedSumRC n7TotalNullWit24 = 0 ∧
    signedSumRS n7TotalNullWit24 = 0 ∧
    signedSumCS n7TotalNullWit24 = 0 ∧
    tPP n7TotalNullWit24 = 6 ∧ tPM n7TotalNullWit24 = 6 ∧
    tMP n7TotalNullWit24 = 6 ∧ tMM n7TotalNullWit24 = 6 ∧
    bachelorCellCount n7TotalNullWit24 = 0 ∧
    intercalateCount n7TotalNullWit24 = 15 := by
  have hT : transversalCount n7TotalNullWit24 = 24 := by
    rw [transversalCount_eq_enumTransversals_length]; rfl
  have hrc : signedSumRC n7TotalNullWit24 = 0 := by rw [signedSumRC_eq_eval]; rfl
  have hrs : signedSumRS n7TotalNullWit24 = 0 := by rw [signedSumRS_eq_eval]; rfl
  have hcs : signedSumCS n7TotalNullWit24 = 0 := by rw [signedSumCS_eq_eval]; rfl
  have hq := total_sign_null_dvd_four n7TotalNullWit24 hrc hrs hcs
  have hbach : bachelorCellCount n7TotalNullWit24 = 0 := by
    rw [bachelorCellCount_eq_eval]; decide
  have hinter : intercalateCount n7TotalNullWit24 = 15 := by
    rw [intercalateCount_eq_nested]; decide
  refine ⟨hT, hrc, hrs, hcs, by omega, by omega, by omega, by omega, hbach, hinter⟩

/-- **Pure-Kernel Certification of `n7TotalNullWit16`:**
$T = 16$, $S_{rc} = S_{rs} = S_{cs} = 0$, $(t_{++}, t_{+-}, t_{-+}, t_{--}) = (4, 4, 4, 4)$,
$3$ bachelor cells, and $16$ intercalates. -/
theorem n7TotalNullWit16_certified :
    transversalCount n7TotalNullWit16 = 16 ∧
    signedSumRC n7TotalNullWit16 = 0 ∧
    signedSumRS n7TotalNullWit16 = 0 ∧
    signedSumCS n7TotalNullWit16 = 0 ∧
    tPP n7TotalNullWit16 = 4 ∧ tPM n7TotalNullWit16 = 4 ∧
    tMP n7TotalNullWit16 = 4 ∧ tMM n7TotalNullWit16 = 4 ∧
    bachelorCellCount n7TotalNullWit16 = 3 ∧
    intercalateCount n7TotalNullWit16 = 16 := by
  have hT : transversalCount n7TotalNullWit16 = 16 := by
    rw [transversalCount_eq_enumTransversals_length]; rfl
  have hrc : signedSumRC n7TotalNullWit16 = 0 := by rw [signedSumRC_eq_eval]; rfl
  have hrs : signedSumRS n7TotalNullWit16 = 0 := by rw [signedSumRS_eq_eval]; rfl
  have hcs : signedSumCS n7TotalNullWit16 = 0 := by rw [signedSumCS_eq_eval]; rfl
  have hq := total_sign_null_dvd_four n7TotalNullWit16 hrc hrs hcs
  have hbach : bachelorCellCount n7TotalNullWit16 = 3 := by
    rw [bachelorCellCount_eq_eval]; decide
  have hinter : intercalateCount n7TotalNullWit16 = 16 := by
    rw [intercalateCount_eq_nested]; decide
  refine ⟨hT, hrc, hrs, hcs, by omega, by omega, by omega, by omega, hbach, hinter⟩

/-- Certified finite $n \le 7$ benchmark witnesses. -/
theorem finite_witnesses_le7_certified :
    transversalCount kleinFourSquare = 8 ∧
    bachelorCellCount n5NonGroup = 12 ∧
    transversalCount n7LS7mu = 3 ∧
    bachelorCellCount n7LS7mu = 36 ∧
    transversalCount n7Flip1 = 21 ∧
    transversalCount n7EvenPos = 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [transversalCount_eq_enumTransversals_length]; rfl
  · rw [bachelorCellCount_eq_eval]; decide
  · rw [transversalCount_eq_enumTransversals_length]; rfl
  · rw [bachelorCellCount_eq_eval]; decide
  · rw [transversalCount_eq_enumTransversals_length]; rfl
  · rw [transversalCount_eq_enumTransversals_length]; rfl

/-! ## Maximal Conflict-Clique Bound & Clique-LP Collapse -/

/-- **Maximal Non-Line Conflict-Clique Bound:**
Any conflict clique $Q$ of an order-$n$ Latin square $L$ not contained in a single row,
column, or symbol has $|Q| \le 4$. -/
theorem nonline_conflict_clique_card_le_four {n : ℕ} (L : LatinSquare n)
    (Q : Finset (Fin n × Fin n))
    (hclq : IsConflictClique L Q) (hnonline : ¬ IsLineSubset L Q) :
    Q.card ≤ 4 := by
  classical
  by_cases hQne : Q.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hQne
    subst hQne
    simp
  -- Pick u₁ ∈ Q; since Q is not in one row, pick u₂ ∈ Q with u₂.1 ≠ u₁.1.
  rcases hQne with ⟨u₁, hu₁⟩
  have hnot_row : ¬ (∀ p ∈ Q, p.1 = u₁.1) := fun h => hnonline (Or.inl ⟨u₁.1, h⟩)
  push Not at hnot_row
  rcases hnot_row with ⟨u₂, hu₂, hr12⟩
  -- u₁ and u₂ conflict with u₂.1 ≠ u₁.1, so they share a column or a symbol.
  have hc12 := hclq u₁ hu₁ u₂ hu₂
  rcases hc12 with hrow | hcol | hsym
  · exact (hr12 hrow.symm).elim
  · -- Case A: u₁ and u₂ share column c₁ = u₁.2.
    have hnot_col : ¬ (∀ p ∈ Q, p.2 = u₁.2) := fun h => hnonline (Or.inr (Or.inl ⟨u₁.2, h⟩))
    push Not at hnot_col
    rcases hnot_col with ⟨u₃, hu₃, hc31⟩
    let s₁ := L.entry u₁.1 u₁.2
    let s₂ := L.entry u₂.1 u₂.2
    have hs12 : s₁ ≠ s₂ := by
      intro heq
      dsimp only [s₁, s₂] at heq
      rw [← hcol] at heq
      exact hr12 (L.col_injective u₁.2 heq).symm
    -- Every cell w ∈ Q outside col u₁.2 is uniquely fixed in row u₁.1 (sym s₂) or row u₂.1 (sym s₁).
    let wA : Fin n × Fin n := (u₁.1, (L.rowEquiv u₁.1).symm s₂)
    let wB : Fin n × Fin n := (u₂.1, (L.rowEquiv u₂.1).symm s₁)
    have hout : ∀ w ∈ Q, w.2 ≠ u₁.2 → w = wA ∨ w = wB := by
      intro w hw hwc
      have hc1 := hclq w hw u₁ hu₁
      have hc2 := hclq w hw u₂ hu₂
      rcases hc1 with hr1 | hc1' | hs1
      · rcases hc2 with hr2 | hc2' | hs2
        · exact (hr12 (hr2.symm.trans hr1)).elim
        · exact (hwc (hc2'.trans hcol.symm)).elim
        · left
          refine Prod.ext hr1 ?_
          apply (L.rowEquiv u₁.1).injective
          dsimp only [wA]
          rw [(L.rowEquiv u₁.1).apply_symm_apply s₂, LatinSquare.rowEquiv_apply, ← hr1]
          exact hs2
      · exact (hwc hc1').elim
      · rcases hc2 with hr2 | hc2' | hs2
        · right
          refine Prod.ext hr2 ?_
          apply (L.rowEquiv u₂.1).injective
          dsimp only [wB]
          rw [(L.rowEquiv u₂.1).apply_symm_apply s₁, LatinSquare.rowEquiv_apply, ← hr2]
          exact hs1
        · exact (hwc (hc2'.trans hcol.symm)).elim
        · exact (hs12 (hs1.symm.trans hs2)).elim
    -- In particular u₃ = wA or u₃ = wB; every cell w ∈ Q inside col u₁.2 conflicts with u₃,
    -- forcing w ∈ {u₁, u₂}!
    have hin : ∀ w ∈ Q, w.2 = u₁.2 → w = u₁ ∨ w = u₂ := by
      intro w hw hwc
      have hcw3 := hclq w hw u₃ hu₃
      rcases hout u₃ hu₃ hc31 with hu3A | hu3B
      · rcases hcw3 with hrw | hcw | hsw
        · left
          exact Prod.ext (hrw.trans (by rw [hu3A])) hwc
        · exact (hc31 (hcw.symm.trans hwc)).elim
        · right
          have hsym3 : L.entry u₃.1 u₃.2 = s₂ := by
            rw [hu3A]; exact (L.rowEquiv u₁.1).apply_symm_apply s₂
          have hweq : L.entry w.1 u₁.2 = L.entry u₂.1 u₁.2 := by
            have h1 : L.entry w.1 u₁.2 = L.entry w.1 w.2 := by rw [hwc]
            have h2 : s₂ = L.entry u₂.1 u₁.2 := by dsimp only [s₂]; rw [hcol]
            exact h1.trans (hsw.trans (hsym3.trans h2))
          exact Prod.ext (L.col_injective u₁.2 hweq) (hwc.trans hcol)
      · rcases hcw3 with hrw | hcw | hsw
        · right
          exact Prod.ext (hrw.trans (by rw [hu3B])) (hwc.trans hcol)
        · exact (hc31 (hcw.symm.trans hwc)).elim
        · left
          have hsym3 : L.entry u₃.1 u₃.2 = s₁ := by
            rw [hu3B]; exact (L.rowEquiv u₂.1).apply_symm_apply s₁
          have hweq : L.entry w.1 u₁.2 = L.entry u₁.1 u₁.2 := by
            have h1 : L.entry w.1 u₁.2 = L.entry w.1 w.2 := by rw [hwc]
            exact h1.trans (hsw.trans hsym3)
          exact Prod.ext (L.col_injective u₁.2 hweq) hwc
    have hsub : Q ⊆ {u₁, u₂, wA, wB} := by
      intro w hw
      by_cases hwc : w.2 = u₁.2
      · rcases hin w hw hwc with rfl | rfl <;> simp
      · rcases hout w hw hwc with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans (by
      calc ({u₁, u₂, wA, wB} : Finset _).card ≤ ({u₂, wA, wB} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({wA, wB} : Finset _).card + 1 + 1 := by linarith [Finset.card_insert_le u₂ {wA, wB}]
        _ ≤ ({wB} : Finset _).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le wA {wB}]
        _ = 4 := by simp)
  · -- Case B: u₁ and u₂ share symbol s₁ = L.entry u₁.1 u₁.2 (and have distinct cols c₁ ≠ c₂).
    have hc12_ne : u₁.2 ≠ u₂.2 := fun h => hr12 (L.col_injective u₁.2 (hsym.trans (by rw [h]))).symm
    have hnot_sym : ¬ (∀ p ∈ Q, L.entry p.1 p.2 = L.entry u₁.1 u₁.2) :=
      fun h => hnonline (Or.inr (Or.inr ⟨L.entry u₁.1 u₁.2, h⟩))
    push Not at hnot_sym
    rcases hnot_sym with ⟨u₃, hu₃, hs31⟩
    let wA : Fin n × Fin n := (u₁.1, u₂.2)
    let wB : Fin n × Fin n := (u₂.1, u₁.2)
    have hout : ∀ w ∈ Q, L.entry w.1 w.2 ≠ L.entry u₁.1 u₁.2 → w = wA ∨ w = wB := by
      intro w hw hws
      have hc1 := hclq w hw u₁ hu₁
      have hc2 := hclq w hw u₂ hu₂
      rcases hc1 with hr1 | hc1' | hs1
      · rcases hc2 with hr2 | hc2' | hs2
        · exact (hr12 (hr2.symm.trans hr1)).elim
        · exact Or.inl (Prod.ext hr1 hc2')
        · exact (hws (hs2.trans hsym.symm)).elim
      · rcases hc2 with hr2 | hc2' | hs2
        · exact Or.inr (Prod.ext hr2 hc1')
        · exact (hc12_ne (hc1'.symm.trans hc2')).elim
        · exact (hws (hs2.trans hsym.symm)).elim
      · exact (hws hs1).elim
    have hin : ∀ w ∈ Q, L.entry w.1 w.2 = L.entry u₁.1 u₁.2 → w = u₁ ∨ w = u₂ := by
      intro w hw hws
      have hcw3 := hclq w hw u₃ hu₃
      rcases hout u₃ hu₃ hs31 with hu3A | hu3B
      · rcases hcw3 with hrw | hcw | hsw
        · left
          have hr1 : w.1 = u₁.1 := hrw.trans (by rw [hu3A])
          have heq : L.entry u₁.1 w.2 = L.entry u₁.1 u₁.2 := by
            have h1 : L.entry u₁.1 w.2 = L.entry w.1 w.2 := by rw [hr1]
            exact h1.trans hws
          exact Prod.ext hr1 (L.row_injective u₁.1 heq)
        · right
          have hc2 : w.2 = u₂.2 := hcw.trans (by rw [hu3A])
          have heq : L.entry w.1 u₂.2 = L.entry u₂.1 u₂.2 := by
            have h1 : L.entry w.1 u₂.2 = L.entry w.1 w.2 := by rw [hc2]
            exact h1.trans (hws.trans hsym)
          exact Prod.ext (L.col_injective u₂.2 heq) hc2
        · exact (hs31 (hsw.symm.trans hws)).elim
      · rcases hcw3 with hrw | hcw | hsw
        · right
          have hr2 : w.1 = u₂.1 := hrw.trans (by rw [hu3B])
          have heq : L.entry u₂.1 w.2 = L.entry u₂.1 u₂.2 := by
            have h1 : L.entry u₂.1 w.2 = L.entry w.1 w.2 := by rw [hr2]
            exact h1.trans (hws.trans hsym)
          exact Prod.ext hr2 (L.row_injective u₂.1 heq)
        · left
          have hc1 : w.2 = u₁.2 := hcw.trans (by rw [hu3B])
          have heq : L.entry w.1 u₁.2 = L.entry u₁.1 u₁.2 := by
            have h1 : L.entry w.1 u₁.2 = L.entry w.1 w.2 := by rw [hc1]
            exact h1.trans hws
          exact Prod.ext (L.col_injective u₁.2 heq) hc1
        · exact (hs31 (hsw.symm.trans hws)).elim
    have hsub : Q ⊆ {u₁, u₂, wA, wB} := by
      intro w hw
      by_cases hws : L.entry w.1 w.2 = L.entry u₁.1 u₁.2
      · rcases hin w hw hws with rfl | rfl <;> simp
      · rcases hout w hw hws with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans (by
      calc ({u₁, u₂, wA, wB} : Finset _).card ≤ ({u₂, wA, wB} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({wA, wB} : Finset _).card + 1 + 1 := by linarith [Finset.card_insert_le u₂ {wA, wB}]
        _ ≤ ({wB} : Finset _).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le wA {wB}]
        _ = 4 := by simp)

/-- Every conflict clique of an order-$n$ Latin square has size $\le \max(n, 4)$. -/
theorem conflict_clique_card_le_max_four {n : ℕ} (L : LatinSquare n)
    (Q : Finset (Fin n × Fin n)) (hclq : IsConflictClique L Q) :
    Q.card ≤ max n 4 := by
  by_cases hline : IsLineSubset L Q
  · rcases hline with ⟨r, hr⟩ | ⟨c, hc⟩ | ⟨s, hs⟩
    · have hle : Q.card ≤ n := by
        calc Q.card ≤ (Finset.univ : Finset (Fin n)).card := by
              refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_
              intro p hp q hq heq
              rw [Finset.mem_coe] at hp hq
              exact Prod.ext ((hr p hp).trans (hr q hq).symm) heq
          _ = n := by simp
      exact le_trans hle (le_max_left n 4)
    · have hle : Q.card ≤ n := by
        calc Q.card ≤ (Finset.univ : Finset (Fin n)).card := by
              refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
              intro p hp q hq heq
              rw [Finset.mem_coe] at hp hq
              exact Prod.ext heq ((hc p hp).trans (hc q hq).symm)
          _ = n := by simp
      exact le_trans hle (le_max_left n 4)
    · have hle : Q.card ≤ n := by
        calc Q.card ≤ (Finset.univ : Finset (Fin n)).card := by
              refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
              intro p hp q hq heq
              rw [Finset.mem_coe] at hp hq
              have hsym : L.entry p.1 p.2 = L.entry p.1 q.2 := by
                rw [hs p hp, ← hs q hq, heq]
              exact Prod.ext heq (L.row_injective p.1 hsym)
          _ = n := by simp
      exact le_trans hle (le_max_left n 4)
  · exact le_trans (nonline_conflict_clique_card_le_four L Q hclq hline) (le_max_right n 4)

/-- Every point of $P_{\mathrm{clique}}(L)$ belongs to $P_{\mathrm{line}}(L)$. -/
theorem inPClique_imp_inPLine {n : ℕ} {L : LatinSquare n} {x : Fin n × Fin n → ℚ}
    (hx : InPClique L x) : InPLine L x := by
  refine ⟨hx.1, ?_, ?_, ?_⟩
  · intro r
    let Q : Finset (Fin n × Fin n) := Finset.univ.image (fun c => (r, c))
    have hclq : IsConflictClique L Q := by
      intro p hp q hq
      rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨_, _, rfl⟩
      exact Or.inl rfl
    have hsum : ∑ c : Fin n, x (r, c) = ∑ p ∈ Q, x p := by
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
    rw [hsum]
    exact hx.2 Q hclq
  · intro c
    let Q : Finset (Fin n × Fin n) := Finset.univ.image (fun r => (r, c))
    have hclq : IsConflictClique L Q := by
      intro p hp q hq
      rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨_, _, rfl⟩
      exact Or.inr (Or.inl rfl)
    have hsum : ∑ r : Fin n, x (r, c) = ∑ p ∈ Q, x p := by
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
    rw [hsum]
    exact hx.2 Q hclq
  · intro s
    let Q : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => L.entry p.1 p.2 = s)
    have hclq : IsConflictClique L Q := by
      intro p hp q hq
      exact Or.inr (Or.inr ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm))
    exact hx.2 Q hclq

/-- Every $x \in P_{\mathrm{line}}(L)$ satisfies $\sum x \le n$
(proved below by summing the row, column, and symbol inequalities). -/
theorem pline_obj_le_n {n : ℕ} (L : LatinSquare n) {x : Fin n × Fin n → ℚ}
    (hx : InPLine L x) :
    ∑ p : Fin n × Fin n, x p ≤ (n : ℚ) := by
  have hrows : ∑ r : Fin n, ∑ c : Fin n, x (r, c) ≤ (n : ℚ) := by
    calc
      ∑ r : Fin n, ∑ c : Fin n, x (r, c) ≤ ∑ _r : Fin n, (1 : ℚ) :=
        Finset.sum_le_sum (fun r _ => hx.2.1 r)
      _ = (n : ℚ) := by simp
  have hcols : ∑ c : Fin n, ∑ r : Fin n, x (r, c) ≤ (n : ℚ) := by
    calc
      ∑ c : Fin n, ∑ r : Fin n, x (r, c) ≤ ∑ _c : Fin n, (1 : ℚ) :=
        Finset.sum_le_sum (fun c _ => hx.2.2.1 c)
      _ = (n : ℚ) := by simp
  have hsyms : ∑ s : Fin n,
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => L.entry p.1 p.2 = s), x p ≤
      (n : ℚ) := by
    calc
      _ ≤ ∑ _s : Fin n, (1 : ℚ) := Finset.sum_le_sum (fun s _ => hx.2.2.2 s)
      _ = (n : ℚ) := by simp
  have heq1 : ∑ p : Fin n × Fin n, x p = ∑ r : Fin n, ∑ c : Fin n, x (r, c) :=
    Fintype.sum_prod_type x
  have heq2 : ∑ p : Fin n × Fin n, x p = ∑ c : Fin n, ∑ r : Fin n, x (r, c) :=
    Fintype.sum_prod_type_right x
  have heq3 : ∑ p : Fin n × Fin n, x p =
      ∑ s : Fin n, ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => L.entry p.1 p.2 = s), x p := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun p : Fin n × Fin n => L.entry p.1 p.2)
      (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)]
  linarith

/-- **Clique-LP Collapse for All $n \ge 4$:**
For every $n \ge 4$ and every order-$n$ Latin square $L$, the uniform point $x^* = \frac{1}{n}\mathbf{1}$
is feasible in $P_{\mathrm{clique}}(L) \subseteq P_{\mathrm{line}}(L)$ with objective $n$, so
$\nu^*_{\mathrm{clique}}(L) = \nu^*_{\mathrm{line}}(L) = n$. -/
theorem clique_lp_collapse {n : ℕ} (hn : 4 ≤ n) (L : LatinSquare n) :
    (∀ x, InPLine L x → ∑ p : Fin n × Fin n, x p ≤ (n : ℚ)) ∧
    (∀ x, InPClique L x → ∑ p : Fin n × Fin n, x p ≤ (n : ℚ)) ∧
    InPClique L (fun _ => (1 : ℚ) / n) ∧
    ∑ _p : Fin n × Fin n, ((1 : ℚ) / n) = (n : ℚ) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨fun _ hx => pline_obj_le_n L hx,
    fun _ hx => pline_obj_le_n L (inPClique_imp_inPLine hx), ?_, ?_⟩
  · refine ⟨fun _ => by positivity, ?_⟩
    intro Q hclq
    have hcard : Q.card ≤ n := by
      have hmax := conflict_clique_card_le_max_four L Q hclq
      omega
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one hn_pos]
    exact_mod_cast hcard
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp

/-! ## Chvátal–Gomory Rank-1 Soundness & $\mathbb{Z}_4$ Upper-Bound Certificates (`32/9`, Rank-2, `24/7`) -/

/-- **Chvátal–Gomory Rank-1 Cut Soundness:**
If $a \in \mathbb{Z}^E$ and $a^T y \le b$ holds for all $y \in P$, then $a^T x \le \lfloor b \rfloor$
holds for every integer point $x \in P$. -/
theorem cg1_cut_sound {E : Type*} [Fintype E] {P : (E → ℚ) → Prop}
    (a : E → ℤ) (b : ℚ)
    (hvalid : ∀ y, P y → ∑ e, (a e : ℚ) * y e ≤ b)
    {x : E → ℚ} (hx : P x) (hint : IsIntegerPoint x) :
    ∑ e, (a e : ℚ) * x e ≤ (⌊b⌋ : ℚ) := by
  choose k hk using hint
  have hle : ∑ e, (a e : ℚ) * x e ≤ b := hvalid x hx
  have hsum_int : ∑ e, (a e : ℚ) * x e = ((∑ e, a e * k e : ℤ) : ℚ) := by
    push_cast
    refine Finset.sum_congr rfl fun e _ => by rw [hk e]
  rw [hsum_int] at hle ⊢
  exact_mod_cast Int.le_floor.mpr hle

theorem intPoint_mem_inCG1 {E : Type*} [Fintype E] {P : (E → ℚ) → Prop}
    {x : E → ℚ} (hx : P x) (hint : IsIntegerPoint x) :
    InCG1 P x :=
  ⟨hx, fun a b hv => cg1_cut_sound a b hv hx hint⟩

/-- Exact rational Chvátal–Gomory multiplier derivation soundness:
non-negative multipliers $u \ge 0$ on valid inequalities $A_i^T y \le b_i$ of a non-negative
polyhedron $P$ certify the rounded cut $a^T x \le \lfloor u^T b \rfloor$ for every
$x \in \mathrm{CG}_1(P)$ whenever $a \le u^T A$ coordinatewise. -/
theorem valid_of_nonneg_multipliers {E ι : Type*} [Fintype E] [Fintype ι]
    {P : (E → ℚ) → Prop} (hnonneg : ∀ y, P y → ∀ e, 0 ≤ y e)
    (A : ι → E → ℚ) (b : ι → ℚ) (u : ι → ℚ)
    (hu : ∀ i, 0 ≤ u i)
    (hcons : ∀ y, P y → ∀ i, ∑ e, A i e * y e ≤ b i)
    (a : E → ℤ)
    (hfloor : ∀ e, (a e : ℚ) ≤ ∑ i, u i * A i e)
    {x : E → ℚ} (hx : InCG1 P x) :
    ∑ e, (a e : ℚ) * x e ≤ (⌊∑ i, u i * b i⌋ : ℚ) := by
  refine hx.2 a (∑ i, u i * b i) ?_
  intro y hy
  calc
    ∑ e, (a e : ℚ) * y e
        ≤ ∑ e, (∑ i, u i * A i e) * y e := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hfloor e) (hnonneg y hy e)
    _ = ∑ e, ∑ i, u i * (A i e * y e) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, ∑ e, u i * (A i e * y e) := Finset.sum_comm
    _ = ∑ i, u i * (∑ e, A i e * y e) := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i, u i * b i := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcons y hy i) (hu i)

/-! ### Exact $\mathbb{Z}_4$ Chvátal–Gomory Certificates -/

/-- No $(0, 1)$-inequality valid on the partial-transversal incidence hull of $\mathbb{Z}_4$ with support $|S| \le 8$ separates $x^* = \frac{1}{4}\mathbf{1}$:
this theorem proves $\nu(S) \ge 2$ for every subset $S \subseteq \mathbb{Z}_4 \times \mathbb{Z}_4$ with $|S| \ge 5$ (giving $|S|/4 \le 2 \le \nu(S)$ for $5 \le |S| \le 8$);
for $1 \le |S| \le 4$, any singleton cell is a partial transversal ($\nu(S) \ge 1 \ge |S|/4$), and $|S| = 0$ is immediate, so $|S|/4 \le \nu(S)$ holds for all $|S| \le 8$. -/
theorem z4_no_le8_01_cut (S : Finset (Fin 4 × Fin 4)) (hcard : 5 ≤ S.card) :
    ∃ T ⊆ S, IsPartialTransversal (cyclicSquare 4) T ∧ T.card = 2 := by
  have hnot_clq : ¬ IsConflictClique (cyclicSquare 4) S := by
    intro hclq
    have hle := conflict_clique_card_le_max_four (cyclicSquare 4) S hclq
    omega
  unfold IsConflictClique at hnot_clq
  push Not at hnot_clq
  rcases hnot_clq with ⟨p, hp, q, hq, hnc⟩
  unfold Conflicts at hnc
  push Not at hnc
  have hpq : p ≠ q := fun h => hnc.1 (congrArg Prod.fst h)
  refine ⟨{p, q}, by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hnc
    · exact ⟨hnc.1.symm, hnc.2.1.symm, hnc.2.2.symm⟩
    · exact (hab rfl).elim
  · exact Finset.card_pair hpq

theorem z4S9_card_and_nu_le_two :
    z4S9.card = 9 ∧
    ∀ T ⊆ z4S9, IsPartialTransversal (cyclicSquare 4) T → T.card ≤ 2 := by
  refine ⟨by decide, ?_⟩
  intro T hT hpt
  by_contra hgt
  have hge3 : 3 ≤ T.card := by omega
  -- Pick 3 distinct cells a, b, c ∈ T ⊆ z4S9!
  obtain ⟨a, ha, T1, hT1_sub, ha_not, hT1_card⟩ :
      ∃ a ∈ T, ∃ T1 ⊆ T, a ∉ T1 ∧ 2 ≤ T1.card := by
    rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨a, ha⟩
    exact ⟨a, ha, T.erase a, Finset.erase_subset _ _, Finset.notMem_erase _ _, by
      rw [Finset.card_erase_of_mem ha]; omega⟩
  obtain ⟨b, hb, T2, hT2_sub, hb_not, hT2_card⟩ :
      ∃ b ∈ T1, ∃ T2 ⊆ T1, b ∉ T2 ∧ 1 ≤ T2.card := by
    rcases Finset.card_pos.mp (by omega : 0 < T1.card) with ⟨b, hb⟩
    exact ⟨b, hb, T1.erase b, Finset.erase_subset _ _, Finset.notMem_erase _ _, by
      rw [Finset.card_erase_of_mem hb]; omega⟩
  rcases Finset.card_pos.mp hT2_card with ⟨c, hc⟩
  have haS : a ∈ z4S9 := hT ha
  have hbT : b ∈ T := hT1_sub hb
  have hcT : c ∈ T := hT1_sub (hT2_sub hc)
  have hbS : b ∈ z4S9 := hT hbT
  have hcS : c ∈ z4S9 := hT hcT
  have hab : a ≠ b := fun h => ha_not (h ▸ hb)
  have hac : a ≠ c := fun h => ha_not (h ▸ hT2_sub hc)
  have hbc : b ≠ c := fun h => hb_not (h ▸ hc)
  have h1 := hpt a ha b hbT hab
  have h2 := hpt a ha c hcT hac
  have h3 := hpt b hbT c hcT hbc
  have hno3 : ∀ x ∈ z4S9, ∀ y ∈ z4S9, ∀ z ∈ z4S9,
      (x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ (cyclicSquare 4).entry x.1 x.2 ≠ (cyclicSquare 4).entry y.1 y.2) →
      (x.1 ≠ z.1 ∧ x.2 ≠ z.2 ∧ (cyclicSquare 4).entry x.1 x.2 ≠ (cyclicSquare 4).entry z.1 z.2) →
      (y.1 ≠ z.1 ∧ y.2 ≠ z.2 ∧ (cyclicSquare 4).entry y.1 y.2 ≠ (cyclicSquare 4).entry z.1 z.2) →
      False := by
    decide
  exact hno3 a haS b hbS c hcS h1 h2 h3

/-- Cyclic translation of a cell in $\mathbb{Z}_4 \times \mathbb{Z}_4$. -/
def z4ShiftCell (u v : Fin 4) (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (⟨(p.1.val + u.val) % 4, Nat.mod_lt _ (by omega)⟩,
   ⟨(p.2.val + v.val) % 4, Nat.mod_lt _ (by omega)⟩)

private theorem z4ShiftCell_preserves_clique (u v : Fin 4)
    (Q : Finset (Fin 4 × Fin 4)) (hclq : IsConflictClique (cyclicSquare 4) Q) :
    IsConflictClique (cyclicSquare 4) (Q.image (z4ShiftCell u v)) := by
  intro p hp q hq
  rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
  rcases hclq a ha b hb with hr | hc | hs
  · exact Or.inl (by simp [z4ShiftCell, hr])
  · exact Or.inr (Or.inl (by simp [z4ShiftCell, hc]))
  · right; right
    have hsv : (a.1.val + a.2.val) % 4 = (b.1.val + b.2.val) % 4 := by
      simpa [cyclicSquare_entry_val] using congrArg Fin.val hs
    apply Fin.ext
    simp only [cyclicSquare_entry_val, z4ShiftCell]
    omega

private theorem z4ShiftCell_injective (u v : Fin 4) :
    Function.Injective (z4ShiftCell u v) := by
  intro a b h
  have h1 : (a.1.val + u.val) % 4 = (b.1.val + u.val) % 4 := congrArg (fun p => p.1.val) h
  have h2 : (a.2.val + v.val) % 4 = (b.2.val + v.val) % 4 := congrArg (fun p => p.2.val) h
  have ha1 := a.1.isLt; have hb1 := b.1.isLt; have ha2 := a.2.isLt; have hb2 := b.2.isLt
  have hu := u.isLt; have hv := v.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- **5-Clique $\mathrm{CG}_1(P_{\mathrm{clique}}(\mathbb{Z}_4)) \le \frac{32}{9}$ Upper Bound:**
Via multiplier $u = \frac{1}{2}$ on the 5 conflict cliques `Row 0`, `Col 0`, `Sym 2`,
$Q_4 = \{(0,1),(1,0),(1,1)\}$, and $Q_5 = \{(0,3),(3,0),(3,3)\}$ and summing all $16$
$\mathbb{Z}_4 \times \mathbb{Z}_4$ translates, every $x \in \mathrm{CG}_1(P_{\mathrm{clique}}(\mathbb{Z}_4))$
satisfies $\sum x \le \frac{32}{9}$ (an upper-bound certificate, not an exact full-closure
optimum; by monotonicity $\mathrm{CG}_1(P_{\mathrm{clique}}) \subseteq \mathrm{CG}_1(P_{\mathrm{line}})$,
the sharper $\frac{24}{7}$ bound of `cg1_pline_z4_le_24_7` also applies to
$\mathrm{CG}_1(P_{\mathrm{clique}}(\mathbb{Z}_4))$). -/
theorem cg1_pclique_z4_le_32_9 {x : Fin 4 × Fin 4 → ℚ}
    (hx : InCG1 (InPClique (cyclicSquare 4)) x) :
    ∑ p : Fin 4 × Fin 4, x p ≤ (32 : ℚ) / 9 := by
  let clq5 : Fin 5 → Finset (Fin 4 × Fin 4) := fun
    | 0 => {(0, 0), (0, 1), (0, 2), (0, 3)}
    | 1 => {(0, 0), (1, 0), (2, 0), (3, 0)}
    | 2 => {(0, 2), (1, 1), (2, 0), (3, 3)}
    | 3 => {(0, 1), (1, 0), (1, 1)}
    | 4 => {(0, 3), (3, 0), (3, 3)}
  have hclq5_valid : ∀ i : Fin 5, IsConflictClique (cyclicSquare 4) (clq5 i) := by
    intro i; fin_cases i <;>
    · intro p hp q hq
      revert p q hp hq
      decide
  -- For every translate (u, v), prove ∑ p ∈ z4S9.image (z4ShiftCell u v), x p ≤ 2!
  have hcut : ∀ u v : Fin 4, ∑ p ∈ z4S9.image (z4ShiftCell u v), x p ≤ 2 := by
    intro u v
    let A : Fin 5 → Fin 4 × Fin 4 → ℚ := fun i p =>
      if p ∈ (clq5 i).image (z4ShiftCell u v) then 1 else 0
    let b : Fin 5 → ℚ := fun _ => 1
    let mult : Fin 5 → ℚ := fun _ => (1 : ℚ) / 2
    let a : Fin 4 × Fin 4 → ℤ := fun p =>
      if p ∈ z4S9.image (z4ShiftCell u v) then 1 else 0
    have hcons : ∀ y, InPClique (cyclicSquare 4) y → ∀ i : Fin 5, ∑ p, A i p * y p ≤ b i := by
      intro y hy i
      have hsum : ∑ p : Fin 4 × Fin 4, A i p * y p =
          ∑ p ∈ (clq5 i).image (z4ShiftCell u v), y p := by
        simp only [A, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum]
      exact hy.2 _ (z4ShiftCell_preserves_clique u v (clq5 i) (hclq5_valid i))
    have hfloor_base : ∀ q : Fin 4 × Fin 4,
        (if q ∈ z4S9 then (1 : ℚ) else 0) ≤
          ∑ i : Fin 5, ((1 : ℚ) / 2) * (if q ∈ clq5 i then (1 : ℚ) else 0) := by
      intro q
      fin_cases q <;> norm_num [z4S9, clq5, Fin.sum_univ_five]
    have hfloor : ∀ p : Fin 4 × Fin 4, (a p : ℚ) ≤ ∑ i : Fin 5, mult i * A i p := by
      intro p
      -- Pull back p via inverse shift!
      let q : Fin 4 × Fin 4 :=
        (⟨(p.1.val + 4 - u.val) % 4, Nat.mod_lt _ (by omega)⟩,
         ⟨(p.2.val + 4 - v.val) % 4, Nat.mod_lt _ (by omega)⟩)
      have hqp : z4ShiftCell u v q = p := by
        apply Prod.ext <;> apply Fin.ext <;>
        · simp only [z4ShiftCell, q]
          have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hu := u.isLt; have hv := v.isLt
          omega
      have hmem_iff : ∀ S : Finset (Fin 4 × Fin 4),
          (p ∈ S.image (z4ShiftCell u v)) ↔ (q ∈ S) := by
        intro S
        rw [← hqp, Finset.mem_image]
        exact ⟨fun ⟨r, hr, heq⟩ => z4ShiftCell_injective u v heq ▸ hr, fun h => ⟨q, h, rfl⟩⟩
      have ha_eq : (a p : ℚ) = if q ∈ z4S9 then 1 else 0 := by
        by_cases hq : q ∈ z4S9
        · have hp : p ∈ z4S9.image (z4ShiftCell u v) := (hmem_iff z4S9).mpr hq
          simp only [a, hq, hp, ↓reduceIte, Int.cast_one]
        · have hp : p ∉ z4S9.image (z4ShiftCell u v) := mt (hmem_iff z4S9).mp hq
          simp only [a, hq, hp, ↓reduceIte, Int.cast_zero]
      have hA_eq : ∀ i : Fin 5, A i p = if q ∈ clq5 i then 1 else 0 := by
        intro i
        by_cases hq : q ∈ clq5 i
        · have hp : p ∈ (clq5 i).image (z4ShiftCell u v) := (hmem_iff (clq5 i)).mpr hq
          simp only [A, hq, hp, ↓reduceIte]
        · have hp : p ∉ (clq5 i).image (z4ShiftCell u v) := mt (hmem_iff (clq5 i)).mp hq
          simp only [A, hq, hp, ↓reduceIte]
      rw [ha_eq]
      simp_rw [hA_eq]
      exact hfloor_base q
    have hcg := valid_of_nonneg_multipliers (fun _ hy => hy.1) A b mult
      (fun _ => by norm_num) hcons a hfloor hx
    have hrhs : (⌊∑ i : Fin 5, mult i * b i⌋ : ℚ) = 2 := by
      have h52 : ∑ i : Fin 5, mult i * b i = (5 : ℚ) / 2 := by
        simp [mult, b]; norm_num
      rw [h52]
      have hfl : ⌊(5 : ℚ) / 2⌋ = 2 := by norm_num
      rw [hfl]; norm_num
    have hlhs : ∑ p : Fin 4 × Fin 4, (a p : ℚ) * x p =
        ∑ p ∈ z4S9.image (z4ShiftCell u v), x p := by
      simp only [a, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [hlhs, hrhs] at hcg
    exact hcg
  -- Sum hcut over all 16 translates (u, v) : Fin 4 × Fin 4!
  have hsum_cuts : ∑ uv : Fin 4 × Fin 4, ∑ p ∈ z4S9.image (z4ShiftCell uv.1 uv.2), x p ≤ 32 := by
    calc
      ∑ uv : Fin 4 × Fin 4, ∑ p ∈ z4S9.image (z4ShiftCell uv.1 uv.2), x p
          ≤ ∑ _uv : Fin 4 × Fin 4, (2 : ℚ) := Finset.sum_le_sum (fun uv _ => hcut uv.1 uv.2)
      _ = 32 := by simp; norm_num
  have hdouble :
      ∑ uv : Fin 4 × Fin 4, ∑ p ∈ z4S9.image (z4ShiftCell uv.1 uv.2), x p =
        9 * ∑ p : Fin 4 × Fin 4, x p := by
    have hexpand : ∀ uv : Fin 4 × Fin 4,
        ∑ p ∈ z4S9.image (z4ShiftCell uv.1 uv.2), x p =
          ∑ p : Fin 4 × Fin 4, (if p ∈ z4S9.image (z4ShiftCell uv.1 uv.2) then x p else 0) := by
      intro uv; simp only [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hexpand]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcnt : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
        (fun uv => p ∈ z4S9.image (z4ShiftCell uv.1 uv.2))).card = 9 := by
      -- Map each q ∈ z4S9 to the unique shift uv with z4ShiftCell uv.1 uv.2 q = p!
      rw [← z4S9_card_and_nu_le_two.1]
      refine Finset.card_bij
        (fun uv _ =>
          (⟨(p.1.val + 4 - uv.1.val) % 4, Nat.mod_lt _ (by omega)⟩,
           ⟨(p.2.val + 4 - uv.2.val) % 4, Nat.mod_lt _ (by omega)⟩)) ?_ ?_ ?_
      · intro uv huv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at huv
        rcases huv with ⟨q, hq, hqp⟩
        have hqeq : q = (⟨(p.1.val + 4 - uv.1.val) % 4, Nat.mod_lt _ (by omega)⟩,
            ⟨(p.2.val + 4 - uv.2.val) % 4, Nat.mod_lt _ (by omega)⟩) := by
          apply z4ShiftCell_injective uv.1 uv.2
          rw [hqp]
          apply Prod.ext <;> apply Fin.ext <;>
          · simp only [z4ShiftCell]
            have hp1 := p.1.isLt; have hp2 := p.2.isLt
            have hu := uv.1.isLt; have hv := uv.2.isLt
            omega
        rwa [← hqeq]
      · intro uv₁ _ uv₂ _ heq
        have h1 : (p.1.val + 4 - uv₁.1.val) % 4 = (p.1.val + 4 - uv₂.1.val) % 4 :=
          congrArg (fun q => q.1.val) heq
        have h2 : (p.2.val + 4 - uv₁.2.val) % 4 = (p.2.val + 4 - uv₂.2.val) % 4 :=
          congrArg (fun q => q.2.val) heq
        have hp1 := p.1.isLt; have hp2 := p.2.isLt
        have hu1 := uv₁.1.isLt; have hu2 := uv₂.1.isLt
        have hv1 := uv₁.2.isLt; have hv2 := uv₂.2.isLt
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro q hq
        let uv : Fin 4 × Fin 4 :=
          (⟨(p.1.val + 4 - q.1.val) % 4, Nat.mod_lt _ (by omega)⟩,
           ⟨(p.2.val + 4 - q.2.val) % 4, Nat.mod_lt _ (by omega)⟩)
        refine ⟨uv, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨q, hq, ?_⟩
          apply Prod.ext <;> apply Fin.ext <;>
          · simp only [z4ShiftCell, uv]
            have hp1 := p.1.isLt; have hp2 := p.2.isLt
            have hq1 := q.1.isLt; have hq2 := q.2.isLt
            omega
        · apply Prod.ext <;> apply Fin.ext <;>
          · simp only [uv]
            have hp1 := p.1.isLt; have hp2 := p.2.isLt
            have hq1 := q.1.isLt; have hq2 := q.2.isLt
            omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcnt, nsmul_eq_mul]
    norm_num
  linarith

/-- **Failure of Direct Single-Step Rounding of $1_{S_9}$ over $P_{\mathrm{line}}(\mathbb{Z}_4)$:**
`z4HalfWitness` lies in $P_{\mathrm{line}}(\mathbb{Z}_4)$ and achieves $\sum_{S_9} x = 3$, ruling out
any base-valid inequality $\sum_{S_9} y \le b$ with $\lfloor b \rfloor \le 2$ (for failure on
the full rank-1 closure $\mathrm{CG}_1(P_{\mathrm{line}}(\mathbb{Z}_4))$ and exact Chvátal rank $2$,
see `s9_cg1_witness_separates` and `s9_exact_cg_rank_two_over_pline_z4`). -/
theorem s9_not_cg1_over_pline_z4 :
    InPLine (cyclicSquare 4) z4HalfWitness ∧
    ∑ p ∈ z4S9, z4HalfWitness p = 3 ∧
    ¬ ∃ b : ℚ, (∀ y, InPLine (cyclicSquare 4) y → ∑ p ∈ z4S9, y p ≤ b) ∧ ⌊b⌋ ≤ 2 := by
  have hin : InPLine (cyclicSquare 4) z4HalfWitness := by
    refine ⟨fun p => by fin_cases p <;> norm_num [z4HalfWitness], ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> norm_num [z4HalfWitness, Fin.sum_univ_four]
    · intro c; fin_cases c <;> norm_num [z4HalfWitness, Fin.sum_univ_four]
    · intro s
      fin_cases s <;>
      · simp only [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
        norm_num [z4HalfWitness, cyclicSquare, LatinSquare.ofInjective]
  have hval : ∑ p ∈ z4S9, z4HalfWitness p = 3 := by
    norm_num [z4S9, z4HalfWitness]
  refine ⟨hin, hval, ?_⟩
  rintro ⟨b, hvb, hfl⟩
  have h3le : (3 : ℚ) ≤ b := by rw [← hval]; exact hvb z4HalfWitness hin
  have h3fl : (3 : ℤ) ≤ ⌊b⌋ := Int.le_floor.mpr (by exact_mod_cast h3le)
  omega

/-- **Rank-2 Closure Validity of $\sum_{S_9} x \le 2$ over $P_{\mathrm{line}}(\mathbb{Z}_4)$:**
First, both non-line triangles $Q_4 = \{(0,1),(1,0),(1,1)\}$ and $Q_5 = \{(0,3),(3,0),(3,3)\}$
are derived as rank-1 CG cuts of $P_{\mathrm{line}}(\mathbb{Z}_4)$ via
$\frac{1}{2}(\mathrm{Row}\, 1 + \mathrm{Col}\, 1 + \mathrm{Sym}\, 1)$ and
$\frac{1}{2}(\mathrm{Row}\, 3 + \mathrm{Col}\, 3 + \mathrm{Sym}\, 3)$ (rounding $\frac{3}{2}$
down to $1$). Second, over $\mathrm{CG}_1(P_{\mathrm{line}}(\mathbb{Z}_4))$, taking half the
sum of $\mathrm{Row}\, 0$, $\mathrm{Col}\, 0$, $\mathrm{Sym}\, 2$, $Q_4$, and $Q_5$ dominates
$1_{S_9}$ and rounds $\frac{5}{2}$ down to $\lfloor \frac{5}{2} \rfloor = 2$, certifying
$\sum_{S_9} x \le 2$ for every $x \in \mathrm{CG}_2(P_{\mathrm{line}}(\mathbb{Z}_4))$. -/
theorem s9_in_cg2_over_pline_z4 {x : Fin 4 × Fin 4 → ℚ}
    (hx : InCG2 (InPLine (cyclicSquare 4)) x) :
    ∑ p ∈ z4S9, x p ≤ 2 := by
  let Q4 : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 0), (1, 1)}
  let Q5 : Finset (Fin 4 × Fin 4) := {(0, 3), (3, 0), (3, 3)}
  -- Certify ∑_{Q4} y ≤ 1 for all y ∈ CG1(P_line(Z_4)) via 1/2*(Row 1 + Col 1 + Sym 1):
  have hQ4 : ∀ y, InCG1 (InPLine (cyclicSquare 4)) y → ∑ p ∈ Q4, y p ≤ 1 := by
    intro y hy
    let A : Fin 3 → Fin 4 × Fin 4 → ℚ := fun
      | 0, p => if p.1 = 1 then 1 else 0
      | 1, p => if p.2 = 1 then 1 else 0
      | 2, p => if (cyclicSquare 4).entry p.1 p.2 = 1 then 1 else 0
    let aQ4 : Fin 4 × Fin 4 → ℤ := fun p => if p ∈ Q4 then 1 else 0
    have hcons : ∀ z, InPLine (cyclicSquare 4) z → ∀ i : Fin 3, ∑ p, A i p * z p ≤ 1 := by
      intro z hz i
      fin_cases i
      · have : ∑ p : Fin 4 × Fin 4, A 0 p * z p = ∑ c : Fin 4, z (1, c) := by
          rw [Fintype.sum_prod_type]; simp [A]
        rw [this]; exact hz.2.1 1
      · have : ∑ p : Fin 4 × Fin 4, A 1 p * z p = ∑ r : Fin 4, z (r, 1) := by
          rw [Fintype.sum_prod_type_right]; simp [A]
        rw [this]; exact hz.2.2.1 1
      · have : ∑ p : Fin 4 × Fin 4, A 2 p * z p =
            ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => (cyclicSquare 4).entry p.1 p.2 = 1), z p := by
          simp [A, Finset.sum_ite]
        rw [this]; exact hz.2.2.2 1
    have hfl : ∀ p : Fin 4 × Fin 4,
        (aQ4 p : ℚ) ≤ ∑ i : Fin 3, ((1 : ℚ) / 2) * A i p := by
      intro p
      fin_cases p <;> norm_num [aQ4, Q4, A, Fin.sum_univ_three, cyclicSquare, LatinSquare.ofInjective]
    have hcg := valid_of_nonneg_multipliers (fun _ hz => hz.1) A (fun _ => 1) (fun _ => (1 : ℚ) / 2)
      (fun _ => by norm_num) hcons aQ4 hfl hy
    have hrhs : (⌊∑ _i : Fin 3, ((1 : ℚ) / 2) * 1⌋ : ℚ) = 1 := by
      have : ∑ _i : Fin 3, ((1 : ℚ) / 2) * 1 = (3 : ℚ) / 2 := by simp; norm_num
      rw [this]; have : ⌊(3 : ℚ) / 2⌋ = 1 := by norm_num
      rw [this]; norm_num
    have hlhs : ∑ p : Fin 4 × Fin 4, (aQ4 p : ℚ) * y p = ∑ p ∈ Q4, y p := by
      simp only [aQ4, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [hlhs, hrhs] at hcg
    exact hcg
  -- Certify ∑_{Q5} y ≤ 1 for all y ∈ CG1(P_line(Z_4)) via 1/2*(Row 3 + Col 3 + Sym 3):
  have hQ5 : ∀ y, InCG1 (InPLine (cyclicSquare 4)) y → ∑ p ∈ Q5, y p ≤ 1 := by
    intro y hy
    let A : Fin 3 → Fin 4 × Fin 4 → ℚ := fun
      | 0, p => if p.1 = 3 then 1 else 0
      | 1, p => if p.2 = 3 then 1 else 0
      | 2, p => if (cyclicSquare 4).entry p.1 p.2 = 3 then 1 else 0
    let aQ5 : Fin 4 × Fin 4 → ℤ := fun p => if p ∈ Q5 then 1 else 0
    have hcons : ∀ z, InPLine (cyclicSquare 4) z → ∀ i : Fin 3, ∑ p, A i p * z p ≤ 1 := by
      intro z hz i
      fin_cases i
      · have : ∑ p : Fin 4 × Fin 4, A 0 p * z p = ∑ c : Fin 4, z (3, c) := by
          rw [Fintype.sum_prod_type]; simp [A]
        rw [this]; exact hz.2.1 3
      · have : ∑ p : Fin 4 × Fin 4, A 1 p * z p = ∑ r : Fin 4, z (r, 3) := by
          rw [Fintype.sum_prod_type_right]; simp [A]
        rw [this]; exact hz.2.2.1 3
      · have : ∑ p : Fin 4 × Fin 4, A 2 p * z p =
            ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => (cyclicSquare 4).entry p.1 p.2 = 3), z p := by
          simp [A, Finset.sum_ite]
        rw [this]; exact hz.2.2.2 3
    have hfl : ∀ p : Fin 4 × Fin 4,
        (aQ5 p : ℚ) ≤ ∑ i : Fin 3, ((1 : ℚ) / 2) * A i p := by
      intro p
      fin_cases p <;> norm_num [aQ5, Q5, A, Fin.sum_univ_three, cyclicSquare, LatinSquare.ofInjective]
    have hcg := valid_of_nonneg_multipliers (fun _ hz => hz.1) A (fun _ => 1) (fun _ => (1 : ℚ) / 2)
      (fun _ => by norm_num) hcons aQ5 hfl hy
    have hrhs : (⌊∑ _i : Fin 3, ((1 : ℚ) / 2) * 1⌋ : ℚ) = 1 := by
      have : ∑ _i : Fin 3, ((1 : ℚ) / 2) * 1 = (3 : ℚ) / 2 := by simp; norm_num
      rw [this]; have : ⌊(3 : ℚ) / 2⌋ = 1 := by norm_num
      rw [this]; norm_num
    have hlhs : ∑ p : Fin 4 × Fin 4, (aQ5 p : ℚ) * y p = ∑ p ∈ Q5, y p := by
      simp only [aQ5, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [hlhs, hrhs] at hcg
    exact hcg
  -- Now apply u = 1/2 to Row 0, Col 0, Sym 2, Q4, Q5 over CG1(P_line(Z_4)) to get CG2 cut ∑_{S9} x ≤ 2!
  let A5 : Fin 5 → Fin 4 × Fin 4 → ℚ := fun
    | 0, p => if p.1 = 0 then 1 else 0
    | 1, p => if p.2 = 0 then 1 else 0
    | 2, p => if (cyclicSquare 4).entry p.1 p.2 = 2 then 1 else 0
    | 3, p => if p ∈ Q4 then 1 else 0
    | 4, p => if p ∈ Q5 then 1 else 0
  let aS9 : Fin 4 × Fin 4 → ℤ := fun p => if p ∈ z4S9 then 1 else 0
  have hcons5 : ∀ y, InCG1 (InPLine (cyclicSquare 4)) y → ∀ i : Fin 5, ∑ p, A5 i p * y p ≤ 1 := by
    intro y hy i
    fin_cases i
    · have : ∑ p : Fin 4 × Fin 4, A5 0 p * y p = ∑ c : Fin 4, y (0, c) := by
        rw [Fintype.sum_prod_type]; simp [A5]
      rw [this]; exact hy.1.2.1 0
    · have : ∑ p : Fin 4 × Fin 4, A5 1 p * y p = ∑ r : Fin 4, y (r, 0) := by
        rw [Fintype.sum_prod_type_right]; simp [A5]
      rw [this]; exact hy.1.2.2.1 0
    · have : ∑ p : Fin 4 × Fin 4, A5 2 p * y p =
          ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => (cyclicSquare 4).entry p.1 p.2 = 2), y p := by
        simp [A5, Finset.sum_ite]
      rw [this]; exact hy.1.2.2.2 2
    · have : ∑ p : Fin 4 × Fin 4, A5 3 p * y p = ∑ p ∈ Q4, y p := by simp [A5]
      rw [this]; exact hQ4 y hy
    · have : ∑ p : Fin 4 × Fin 4, A5 4 p * y p = ∑ p ∈ Q5, y p := by simp [A5]
      rw [this]; exact hQ5 y hy
  have hfl5 : ∀ p : Fin 4 × Fin 4,
      (aS9 p : ℚ) ≤ ∑ i : Fin 5, ((1 : ℚ) / 2) * A5 i p := by
    intro p
    fin_cases p <;> norm_num [aS9, z4S9, Q4, Q5, A5, Fin.sum_univ_five, cyclicSquare, LatinSquare.ofInjective]
  have hcg2 := valid_of_nonneg_multipliers (fun _ hy => hy.1.1) A5 (fun _ => 1) (fun _ => (1 : ℚ) / 2)
    (fun _ => by norm_num) hcons5 aS9 hfl5 hx
  have hrhs : (⌊∑ _i : Fin 5, ((1 : ℚ) / 2) * 1⌋ : ℚ) = 2 := by
    have : ∑ _i : Fin 5, ((1 : ℚ) / 2) * 1 = (5 : ℚ) / 2 := by simp; norm_num
    rw [this]; have : ⌊(5 : ℚ) / 2⌋ = 2 := by norm_num
    rw [this]; norm_num
  have hlhs : ∑ p : Fin 4 × Fin 4, (aS9 p : ℚ) * x p = ∑ p ∈ z4S9, x p := by
    simp only [aS9, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_mem, Finset.univ_inter]
  rw [hlhs, hrhs] at hcg2
  exact hcg2

private def z4W6 : Finset (Fin 4 × Fin 4) :=
  {(0, 1), (0, 3), (1, 0), (1, 1), (3, 0), (3, 3)}

/-- **Full $\mathrm{CG}_1(P_{\mathrm{line}}(\mathbb{Z}_4))$ Separation Certificate for $S_9$:**
The explicit point `z4S9CG1Witness` belongs to the full rank-1 Chvátal–Gomory closure
$\mathrm{CG}_1(P_{\mathrm{line}}(\mathbb{Z}_4))$ and attains $\sum_{p \in S_9} x(p) = \frac{27}{13} > 2$
(verified directly from its coordinate formula below, proving $\sum_{S_9} x \le 2$ is not valid
on $\mathrm{CG}_1(P_{\mathrm{line}}(\mathbb{Z}_4))$). -/
theorem s9_cg1_witness_separates :
    InCG1 (InPLine (cyclicSquare 4)) z4S9CG1Witness ∧
    ∑ p ∈ z4S9, z4S9CG1Witness p = (27 : ℚ) / 13 ∧
    (2 : ℚ) < ∑ p ∈ z4S9, z4S9CG1Witness p := by
  have hin : InPLine (cyclicSquare 4) z4S9CG1Witness := by
    refine ⟨fun p => by fin_cases p <;> norm_num [z4S9CG1Witness], ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> norm_num [z4S9CG1Witness, Fin.sum_univ_four]
    · intro c; fin_cases c <;> norm_num [z4S9CG1Witness, Fin.sum_univ_four]
    · intro s
      fin_cases s <;>
      · simp only [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
        norm_num [z4S9CG1Witness, cyclicSquare, LatinSquare.ofInjective]
  have hval : ∑ p ∈ z4S9, z4S9CG1Witness p = (27 : ℚ) / 13 := by
    norm_num [z4S9, z4S9CG1Witness]
  have hgt : (2 : ℚ) < ∑ p ∈ z4S9, z4S9CG1Witness p := by
    rw [hval]; norm_num
  refine ⟨⟨hin, ?_⟩, hval, hgt⟩
  intro a b hvalid
  let k : ℤ := ⌊b⌋
  change ∑ p : Fin 4 × Fin 4, (a p : ℚ) * z4S9CG1Witness p ≤ (k : ℚ)
  have hb_lt : b < (k : ℚ) + 1 := by
    by_contra hnot
    have hge : ((k + 1 : ℤ) : ℚ) ≤ b := by push_cast; linarith
    have hle := Int.le_floor.mpr hge
    dsimp only [k] at hle
    omega
  have hdot_pair : ∀ u v : Fin 4 × Fin 4, u ≠ v →
      ∑ p : Fin 4 × Fin 4, (a p : ℚ) * (if p = u ∨ p = v then (1 : ℚ) else 0) =
        ((a u + a v : ℤ) : ℚ) := by
    intro u v huv
    have hfilt : (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p = u ∨ p = v) = {u, v} := by
      ext p; simp [Finset.mem_insert, Finset.mem_singleton]
    have hmul : ∀ p : Fin 4 × Fin 4,
        (a p : ℚ) * (if p = u ∨ p = v then (1 : ℚ) else 0) =
          if p = u ∨ p = v then (a p : ℚ) else 0 := by
      intro p; split_ifs <;> ring
    simp_rw [hmul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt,
      Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
    push_cast; rfl
  have hpair_le : ∀ u v : Fin 4 × Fin 4,
      u.1 ≠ v.1 → u.2 ≠ v.2 →
      (cyclicSquare 4).entry u.1 u.2 ≠ (cyclicSquare 4).entry v.1 v.2 →
      a u + a v ≤ k := by
    intro u v hr hc hs
    let ve : Fin 4 × Fin 4 → ℚ := fun p => if p = u ∨ p = v then 1 else 0
    have huv : u ≠ v := fun h => hr (congrArg Prod.fst h)
    have hve_in : InPLine (cyclicSquare 4) ve := by
      apply inPClique_imp_inPLine
      refine ⟨fun p => by dsimp only [ve]; split_ifs <;> norm_num, ?_⟩
      intro Q hclq
      have hnotboth : ¬ (u ∈ Q ∧ v ∈ Q) := by
        rintro ⟨huQ, hvQ⟩
        rcases hclq u huQ v hvQ with h1 | h2 | h3
        · exact hr h1
        · exact hc h2
        · exact hs h3
      have hsub : Q.filter (fun p => p = u ∨ p = v) ⊆ {u} ∨
          Q.filter (fun p => p = u ∨ p = v) ⊆ {v} := by
        by_cases huQ : u ∈ Q
        · left
          intro p hp
          simp only [Finset.mem_filter] at hp
          rcases hp.2 with rfl | rfl
          · exact Finset.mem_singleton_self _
          · exact (hnotboth ⟨huQ, hp.1⟩).elim
        · right
          intro p hp
          simp only [Finset.mem_filter] at hp
          rcases hp.2 with rfl | rfl
          · exact (huQ hp.1).elim
          · exact Finset.mem_singleton_self _
      have hsum_eq : ∑ p ∈ Q, ve p = ((Q.filter (fun p => p = u ∨ p = v)).card : ℚ) := by
        dsimp only [ve]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      rcases hsub with h | h
      · have hle := Finset.card_le_card h
        simp only [Finset.card_singleton] at hle
        exact_mod_cast hle
      · have hle := Finset.card_le_card h
        simp only [Finset.card_singleton] at hle
        exact_mod_cast hle
    have hle_b : ((a u + a v : ℤ) : ℚ) ≤ b := by
      rw [← hdot_pair u v huv]
      exact hvalid ve hve_in
    exact Int.le_floor.mpr hle_b
  have he1  : a (0, 0) + a (1, 1) ≤ k := hpair_le (0, 0) (1, 1) (by decide) (by decide) (by decide)
  have he2  : a (1, 1) + a (0, 3) ≤ k := hpair_le (1, 1) (0, 3) (by decide) (by decide) (by decide)
  have he3  : a (0, 3) + a (1, 0) ≤ k := hpair_le (0, 3) (1, 0) (by decide) (by decide) (by decide)
  have he4  : a (1, 0) + a (3, 3) ≤ k := hpair_le (1, 0) (3, 3) (by decide) (by decide) (by decide)
  have he5  : a (3, 3) + a (0, 0) ≤ k := hpair_le (3, 3) (0, 0) (by decide) (by decide) (by decide)
  have he6  : a (0, 1) + a (3, 3) ≤ k := hpair_le (0, 1) (3, 3) (by decide) (by decide) (by decide)
  have he7  : a (3, 0) + a (1, 1) ≤ k := hpair_le (3, 0) (1, 1) (by decide) (by decide) (by decide)
  have he8  : a (0, 1) + a (2, 0) ≤ k := hpair_le (0, 1) (2, 0) (by decide) (by decide) (by decide)
  have he9  : a (0, 1) + a (3, 0) ≤ k := hpair_le (0, 1) (3, 0) (by decide) (by decide) (by decide)
  have he10 : a (0, 2) + a (1, 0) ≤ k := hpair_le (0, 2) (1, 0) (by decide) (by decide) (by decide)
  have he11 : a (0, 2) + a (3, 0) ≤ k := hpair_le (0, 2) (3, 0) (by decide) (by decide) (by decide)
  have he12 : a (0, 3) + a (2, 0) ≤ k := hpair_le (0, 3) (2, 0) (by decide) (by decide) (by decide)
  have hconv : ∀ p : Fin 4 × Fin 4,
      13 * z4S9CG1Witness p =
        z4HalfWitness p +
        (if p = (0, 0) ∨ p = (1, 1) then (1 : ℚ) else 0) +
        (if p = (1, 1) ∨ p = (0, 3) then (1 : ℚ) else 0) +
        (if p = (0, 3) ∨ p = (1, 0) then (1 : ℚ) else 0) +
        (if p = (1, 0) ∨ p = (3, 3) then (1 : ℚ) else 0) +
        (if p = (3, 3) ∨ p = (0, 0) then (1 : ℚ) else 0) +
        (if p = (0, 1) ∨ p = (3, 3) then (1 : ℚ) else 0) +
        (if p = (3, 0) ∨ p = (1, 1) then (1 : ℚ) else 0) +
        (if p = (0, 1) ∨ p = (2, 0) then (1 : ℚ) else 0) +
        (if p = (0, 1) ∨ p = (3, 0) then (1 : ℚ) else 0) +
        (if p = (0, 2) ∨ p = (1, 0) then (1 : ℚ) else 0) +
        (if p = (0, 2) ∨ p = (3, 0) then (1 : ℚ) else 0) +
        (if p = (0, 3) ∨ p = (2, 0) then (1 : ℚ) else 0) := by
    intro p
    fin_cases p <;> norm_num [z4S9CG1Witness, z4HalfWitness]
  have h13 : 13 * ∑ p : Fin 4 × Fin 4, (a p : ℚ) * z4S9CG1Witness p =
      (∑ p : Fin 4 × Fin 4, (a p : ℚ) * z4HalfWitness p) +
      ((a (0, 0) + a (1, 1) : ℤ) : ℚ) +
      ((a (1, 1) + a (0, 3) : ℤ) : ℚ) +
      ((a (0, 3) + a (1, 0) : ℤ) : ℚ) +
      ((a (1, 0) + a (3, 3) : ℤ) : ℚ) +
      ((a (3, 3) + a (0, 0) : ℤ) : ℚ) +
      ((a (0, 1) + a (3, 3) : ℤ) : ℚ) +
      ((a (3, 0) + a (1, 1) : ℤ) : ℚ) +
      ((a (0, 1) + a (2, 0) : ℤ) : ℚ) +
      ((a (0, 1) + a (3, 0) : ℤ) : ℚ) +
      ((a (0, 2) + a (1, 0) : ℤ) : ℚ) +
      ((a (0, 2) + a (3, 0) : ℤ) : ℚ) +
      ((a (0, 3) + a (2, 0) : ℤ) : ℚ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ p : Fin 4 × Fin 4,
        13 * ((a p : ℚ) * z4S9CG1Witness p) =
          (a p : ℚ) * z4HalfWitness p +
          (a p : ℚ) * (if p = (0, 0) ∨ p = (1, 1) then (1 : ℚ) else 0) +
          (a p : ℚ) * (if p = (1, 1) ∨ p = (0, 3) then (1 : ℚ) else 0) +
          (a p : ℚ) * (if p = (0, 3) ∨ p = (1, 0) then (1 : ℚ) else 0) +
          (a p : ℚ) * (if p = (1, 0) ∨ p = (3, 3) then (1 : ℚ) else 0) +
          (a p : ℚ) * (if p = (3, 3) ∨ p = (0, 0) then (1 : ℚ) else 0) +
          (a p : ℚ) * (if p = (0, 1) ∨ p = (3, 3) then (1 : ℚ) else 0) +
          (a p : ℚ) * (if p = (3, 0) ∨ p = (1, 1) then (1 : ℚ) else 0) +
          (a p : ℚ) * (if p = (0, 1) ∨ p = (2, 0) then (1 : ℚ) else 0) +
          (a p : ℚ) * (if p = (0, 1) ∨ p = (3, 0) then (1 : ℚ) else 0) +
          (a p : ℚ) * (if p = (0, 2) ∨ p = (1, 0) then (1 : ℚ) else 0) +
          (a p : ℚ) * (if p = (0, 2) ∨ p = (3, 0) then (1 : ℚ) else 0) +
          (a p : ℚ) * (if p = (0, 3) ∨ p = (2, 0) then (1 : ℚ) else 0) := by
      intro p
      have hc := hconv p
      calc 13 * ((a p : ℚ) * z4S9CG1Witness p)
          = (a p : ℚ) * (13 * z4S9CG1Witness p) := by ring
        _ = _ := by rw [hc]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [hdot_pair (0, 0) (1, 1) (by decide),
        hdot_pair (1, 1) (0, 3) (by decide),
        hdot_pair (0, 3) (1, 0) (by decide),
        hdot_pair (1, 0) (3, 3) (by decide),
        hdot_pair (3, 3) (0, 0) (by decide),
        hdot_pair (0, 1) (3, 3) (by decide),
        hdot_pair (3, 0) (1, 1) (by decide),
        hdot_pair (0, 1) (2, 0) (by decide),
        hdot_pair (0, 1) (3, 0) (by decide),
        hdot_pair (0, 2) (1, 0) (by decide),
        hdot_pair (0, 2) (3, 0) (by decide),
        hdot_pair (0, 3) (2, 0) (by decide)]
  have hw6_le_b : ∑ p : Fin 4 × Fin 4, (a p : ℚ) * z4HalfWitness p ≤ b :=
    hvalid z4HalfWitness s9_not_cg1_over_pline_z4.1
  by_cases hsum_eq :
      (a (0, 0) + a (1, 1)) + (a (1, 1) + a (0, 3)) + (a (0, 3) + a (1, 0)) +
      (a (1, 0) + a (3, 3)) + (a (3, 3) + a (0, 0)) + (a (0, 1) + a (3, 3)) +
      (a (3, 0) + a (1, 1)) + (a (0, 1) + a (2, 0)) + (a (0, 1) + a (3, 0)) +
      (a (0, 2) + a (1, 0)) + (a (0, 2) + a (3, 0)) + (a (0, 3) + a (2, 0)) = 12 * k
  · have q1  : a (0, 0) + a (1, 1) = k := by omega
    have q2  : a (1, 1) + a (0, 3) = k := by omega
    have q3  : a (0, 3) + a (1, 0) = k := by omega
    have q4  : a (1, 0) + a (3, 3) = k := by omega
    have q5  : a (3, 3) + a (0, 0) = k := by omega
    have q6  : a (0, 1) + a (3, 3) = k := by omega
    have q7  : a (3, 0) + a (1, 1) = k := by omega
    have q8  : a (0, 1) + a (2, 0) = k := by omega
    have q9  : a (0, 1) + a (3, 0) = k := by omega
    have q10 : a (0, 2) + a (1, 0) = k := by omega
    have q11 : a (0, 2) + a (3, 0) = k := by omega
    have q12 : a (0, 3) + a (2, 0) = k := by omega
    let h : ℤ := a (0, 0)
    have ha_W6 : ∀ p ∈ z4W6, a p = h := by
      intro p hp
      simp only [z4W6, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [h] <;> omega
    have hw6_eq : ∑ p : Fin 4 × Fin 4, (a p : ℚ) * z4HalfWitness p =
        ∑ p ∈ z4W6, (a p : ℚ) * ((1 : ℚ) / 2) := by
      have hmul : ∀ p : Fin 4 × Fin 4,
          (a p : ℚ) * z4HalfWitness p = if p ∈ z4W6 then (a p : ℚ) * ((1 : ℚ) / 2) else 0 := by
        intro p
        by_cases hp : p ∈ z4W6
        · have hp' : p ∈ ({(0, 1), (0, 3), (1, 0), (1, 1), (3, 0), (3, 3)} : Finset (Fin 4 × Fin 4)) := hp
          rw [ite_eq_left hp]
          unfold z4HalfWitness
          rw [ite_eq_left hp']
        · have hp' : p ∉ ({(0, 1), (0, 3), (1, 0), (1, 1), (3, 0), (3, 3)} : Finset (Fin 4 × Fin 4)) := hp
          rw [ite_eq_right hp]
          unfold z4HalfWitness
          rw [ite_eq_right hp', mul_zero]
      simp_rw [hmul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hw6_int : ∑ p : Fin 4 × Fin 4, (a p : ℚ) * z4HalfWitness p = ((3 * h : ℤ) : ℚ) := by
      rw [hw6_eq]
      have hcongr : ∑ p ∈ z4W6, (a p : ℚ) * ((1 : ℚ) / 2) =
          ∑ _p ∈ z4W6, (h : ℚ) * ((1 : ℚ) / 2) :=
        Finset.sum_congr rfl fun p hp => by rw [ha_W6 p hp]
      rw [hcongr, Finset.sum_const]
      have hW6_card : z4W6.card = 6 := by decide
      rw [hW6_card, nsmul_eq_mul]
      push_cast; ring
    have h3h_le_k : 3 * h ≤ k :=
      Int.le_floor.mpr (by rw [← hw6_int]; exact hw6_le_b)
    have h3h_q : ((3 * h : ℤ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast h3h_le_k
    rw [hw6_int, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12] at h13
    linarith
  · have hsum12_int :
        (a (0, 0) + a (1, 1)) + (a (1, 1) + a (0, 3)) + (a (0, 3) + a (1, 0)) +
        (a (1, 0) + a (3, 3)) + (a (3, 3) + a (0, 0)) + (a (0, 1) + a (3, 3)) +
        (a (3, 0) + a (1, 1)) + (a (0, 1) + a (2, 0)) + (a (0, 1) + a (3, 0)) +
        (a (0, 2) + a (1, 0)) + (a (0, 2) + a (3, 0)) + (a (0, 3) + a (2, 0)) ≤
        12 * k - 1 := by
      omega
    have hsum12_q :
        ((a (0, 0) + a (1, 1) : ℤ) : ℚ) + ((a (1, 1) + a (0, 3) : ℤ) : ℚ) +
        ((a (0, 3) + a (1, 0) : ℤ) : ℚ) + ((a (1, 0) + a (3, 3) : ℤ) : ℚ) +
        ((a (3, 3) + a (0, 0) : ℤ) : ℚ) + ((a (0, 1) + a (3, 3) : ℤ) : ℚ) +
        ((a (3, 0) + a (1, 1) : ℤ) : ℚ) + ((a (0, 1) + a (2, 0) : ℤ) : ℚ) +
        ((a (0, 1) + a (3, 0) : ℤ) : ℚ) + ((a (0, 2) + a (1, 0) : ℤ) : ℚ) +
        ((a (0, 2) + a (3, 0) : ℤ) : ℚ) + ((a (0, 3) + a (2, 0) : ℤ) : ℚ) ≤
        12 * (k : ℚ) - 1 := by
      have hcast : (((a (0, 0) + a (1, 1)) + (a (1, 1) + a (0, 3)) + (a (0, 3) + a (1, 0)) +
          (a (1, 0) + a (3, 3)) + (a (3, 3) + a (0, 0)) + (a (0, 1) + a (3, 3)) +
          (a (3, 0) + a (1, 1)) + (a (0, 1) + a (2, 0)) + (a (0, 1) + a (3, 0)) +
          (a (0, 2) + a (1, 0)) + (a (0, 2) + a (3, 0)) + (a (0, 3) + a (2, 0)) : ℤ) : ℚ) ≤
          ((12 * k - 1 : ℤ) : ℚ) := by
        exact_mod_cast hsum12_int
      push_cast at hcast ⊢
      linarith
    linarith

/-- **Exact Chvátal Rank 2 of $\sum_{S_9} x \le 2$ over $P_{\mathrm{line}}(\mathbb{Z}_4)$:**
There exists $x \in \mathrm{CG}_1(P_{\mathrm{line}}(\mathbb{Z}_4))$ with
$\sum_{p \in S_9} x(p) > 2$, while every $x \in \mathrm{CG}_2(P_{\mathrm{line}}(\mathbb{Z}_4))$
satisfies $\sum_{p \in S_9} x(p) \le 2$. -/
theorem s9_exact_cg_rank_two_over_pline_z4 :
    (∃ x : Fin 4 × Fin 4 → ℚ,
      InCG1 (InPLine (cyclicSquare 4)) x ∧ (2 : ℚ) < ∑ p ∈ z4S9, x p) ∧
    (∀ x : Fin 4 × Fin 4 → ℚ,
      InCG2 (InPLine (cyclicSquare 4)) x → ∑ p ∈ z4S9, x p ≤ 2) :=
  ⟨⟨z4S9CG1Witness, s9_cg1_witness_separates.1, s9_cg1_witness_separates.2.2⟩,
   fun _ hx => s9_in_cg2_over_pline_z4 hx⟩

/-- **Sharper Direct Rank-1 Bound $\mathrm{CG}_1(P_{\mathrm{line}}(\mathbb{Z}_4)) \le \frac{24}{7}$:**
Applying row multipliers $(0, 0, \frac{1}{4}, \frac{2}{4})$, column multipliers
$(0, \frac{1}{4}, \frac{2}{4}, \frac{3}{4})$, and symbol multipliers
$(\frac{1}{4}, 0, \frac{3}{4}, \frac{2}{4})$ to the 12 line inequalities of $P_{\mathrm{line}}(\mathbb{Z}_4)$
gives $u^T b = \frac{15}{4}$ ($\lfloor u^T b \rfloor = 3$) and cell weights summing to $14$;
averaging all $16$ $\mathbb{Z}_4 \times \mathbb{Z}_4$ translates proves
$\sum x \le \frac{48}{14} = \frac{24}{7}$ for every $x \in \mathrm{CG}_1(P_{\mathrm{line}}(\mathbb{Z}_4))$. -/
theorem cg1_pline_z4_le_24_7 {x : Fin 4 × Fin 4 → ℚ}
    (hx : InCG1 (InPLine (cyclicSquare 4)) x) :
    ∑ p : Fin 4 × Fin 4, x p ≤ (24 : ℚ) / 7 := by
  let uRow : Fin 4 → ℚ := fun | 0 => 0 | 1 => 0 | 2 => 1 / 4 | 3 => 2 / 4
  let uCol : Fin 4 → ℚ := fun | 0 => 0 | 1 => 1 / 4 | 2 => 2 / 4 | 3 => 3 / 4
  let uSym : Fin 4 → ℚ := fun | 0 => 1 / 4 | 1 => 0 | 2 => 3 / 4 | 3 => 2 / 4
  -- Inverse shift on Fin 4 × Fin 4:
  let invShift (u v : Fin 4) (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
    (⟨(p.1.val + 4 - u.val) % 4, Nat.mod_lt _ (by omega)⟩,
     ⟨(p.2.val + 4 - v.val) % 4, Nat.mod_lt _ (by omega)⟩)
  -- For every translate (u, v), prove ∑ p, z4LineCG1Weight (invShift u v p) * x p ≤ 3!
  have hcut : ∀ u v : Fin 4,
      ∑ p : Fin 4 × Fin 4, (z4LineCG1Weight (invShift u v p) : ℚ) * x p ≤ 3 := by
    intro u v
    -- Index the 12 line inequalities by Fin 3 × Fin 4: (0, r) = row r, (1, c) = col c, (2, s) = sym s.
    let A : Fin 3 × Fin 4 → Fin 4 × Fin 4 → ℚ := fun
      | (0, r), p => if p.1 = r then 1 else 0
      | (1, c), p => if p.2 = c then 1 else 0
      | (2, s), p => if (cyclicSquare 4).entry p.1 p.2 = s then 1 else 0
    let mult : Fin 3 × Fin 4 → ℚ := fun
      | (0, r) => uRow ⟨(r.val + 4 - u.val) % 4, Nat.mod_lt _ (by omega)⟩
      | (1, c) => uCol ⟨(c.val + 4 - v.val) % 4, Nat.mod_lt _ (by omega)⟩
      | (2, s) => uSym ⟨(s.val + 8 - u.val - v.val) % 4, Nat.mod_lt _ (by omega)⟩
    have hmu : ∀ i : Fin 3 × Fin 4, 0 ≤ mult i := by
      rintro ⟨t, k⟩
      fin_cases t <;>
      · dsimp only [mult]
        generalize (⟨_, _⟩ : Fin 4) = j
        fin_cases j <;> norm_num [uRow, uCol, uSym]
    have hcons : ∀ y, InPLine (cyclicSquare 4) y → ∀ i : Fin 3 × Fin 4, ∑ p, A i p * y p ≤ 1 := by
      intro y hy ⟨t, k⟩
      fin_cases t
      · have : ∑ p : Fin 4 × Fin 4, A (0, k) p * y p = ∑ c : Fin 4, y (k, c) := by
          rw [Fintype.sum_prod_type]; simp [A]
        rw [this]; exact hy.2.1 k
      · have : ∑ p : Fin 4 × Fin 4, A (1, k) p * y p = ∑ r : Fin 4, y (r, k) := by
          rw [Fintype.sum_prod_type_right]; simp [A]
        rw [this]; exact hy.2.2.1 k
      · have : ∑ p : Fin 4 × Fin 4, A (2, k) p * y p =
            ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => (cyclicSquare 4).entry p.1 p.2 = k), y p := by
          simp [A, Finset.sum_ite]
        rw [this]; exact hy.2.2.2 k
    have hbase_floor : ∀ q : Fin 4 × Fin 4,
        (z4LineCG1Weight q : ℚ) ≤ uRow q.1 + uCol q.2 + uSym ((cyclicSquare 4).entry q.1 q.2) := by
      intro q
      fin_cases q <;> norm_num [z4LineCG1Weight, uRow, uCol, uSym, cyclicSquare, LatinSquare.ofInjective]
    have hfloor : ∀ p : Fin 4 × Fin 4,
        (z4LineCG1Weight (invShift u v p) : ℚ) ≤ ∑ i : Fin 3 × Fin 4, mult i * A i p := by
      intro p
      have hsum_eq : ∑ i : Fin 3 × Fin 4, mult i * A i p =
          uRow (invShift u v p).1 + uCol (invShift u v p).2 +
            uSym ((cyclicSquare 4).entry (invShift u v p).1 (invShift u v p).2) := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_three]
        have s0 : ∑ r : Fin 4, mult (0, r) * A (0, r) p = uRow (invShift u v p).1 := by
          simp [A, mult, invShift]
        have s1 : ∑ c : Fin 4, mult (1, c) * A (1, c) p = uCol (invShift u v p).2 := by
          simp [A, mult, invShift]
        have s2 : ∑ s : Fin 4, mult (2, s) * A (2, s) p =
            uSym ((cyclicSquare 4).entry (invShift u v p).1 (invShift u v p).2) := by
          simp only [A, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mult]
          congr 1
          apply Fin.ext
          simp only [cyclicSquare_entry_val, invShift]
          have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hu := u.isLt; have hv := v.isLt
          omega
        rw [s0, s1, s2]
      rw [hsum_eq]
      exact hbase_floor (invShift u v p)
    have hcg := valid_of_nonneg_multipliers (fun _ hy => hy.1) A (fun _ => 1) mult hmu hcons
      (fun p => z4LineCG1Weight (invShift u v p)) hfloor hx
    have hsum_mult : ∑ i : Fin 3 × Fin 4, mult i * 1 = (15 : ℚ) / 4 := by
      simp only [mul_one, Fintype.sum_prod_type, Fin.sum_univ_three]
      have sr : ∑ r : Fin 4, mult (0, r) = (3 : ℚ) / 4 := by
        fin_cases u <;> norm_num [mult, uRow, Fin.sum_univ_four]
      have sc : ∑ c : Fin 4, mult (1, c) = (6 : ℚ) / 4 := by
        fin_cases v <;> norm_num [mult, uCol, Fin.sum_univ_four]
      have ss : ∑ s : Fin 4, mult (2, s) = (6 : ℚ) / 4 := by
        fin_cases u <;> fin_cases v <;> norm_num [mult, uSym, Fin.sum_univ_four]
      rw [sr, sc, ss]; norm_num
    rw [hsum_mult] at hcg
    have hfl15 : (⌊(15 : ℚ) / 4⌋ : ℚ) = 3 := by
      have : ⌊(15 : ℚ) / 4⌋ = 3 := by norm_num
      rw [this]; norm_num
    rw [hfl15] at hcg
    exact hcg
  -- Sum hcut over all 16 translates (u, v) : Fin 4 × Fin 4:
  have hsum_cuts :
      ∑ uv : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4, (z4LineCG1Weight (invShift uv.1 uv.2 p) : ℚ) * x p ≤ 48 := by
    calc
      _ ≤ ∑ _uv : Fin 4 × Fin 4, (3 : ℚ) := Finset.sum_le_sum (fun uv _ => hcut uv.1 uv.2)
      _ = 48 := by simp; norm_num
  have hdouble :
      ∑ uv : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4, (z4LineCG1Weight (invShift uv.1 uv.2 p) : ℚ) * x p =
        14 * ∑ p : Fin 4 × Fin 4, x p := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hw_sum : ∑ q : Fin 4 × Fin 4, (z4LineCG1Weight q : ℚ) = 14 := by
      rw [Fintype.sum_prod_type]
      norm_num [z4LineCG1Weight, Fin.sum_univ_four]
    rw [← hw_sum]
    refine Finset.sum_bij (fun uv _ => invShift uv.1 uv.2 p) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro uv₁ _ uv₂ _ heq
      have h1 : (p.1.val + 4 - uv₁.1.val) % 4 = (p.1.val + 4 - uv₂.1.val) % 4 :=
        congrArg (fun q => q.1.val) heq
      have h2 : (p.2.val + 4 - uv₁.2.val) % 4 = (p.2.val + 4 - uv₂.2.val) % 4 :=
        congrArg (fun q => q.2.val) heq
      have hp1 := p.1.isLt; have hp2 := p.2.isLt
      have hu1 := uv₁.1.isLt; have hu2 := uv₂.1.isLt
      have hv1 := uv₁.2.isLt; have hv2 := uv₂.2.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q _
      refine ⟨(⟨(p.1.val + 4 - q.1.val) % 4, Nat.mod_lt _ (by omega)⟩,
               ⟨(p.2.val + 4 - q.2.val) % 4, Nat.mod_lt _ (by omega)⟩), Finset.mem_univ _, ?_⟩
      apply Prod.ext <;> apply Fin.ext <;>
      · simp only [invShift]
        have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
        omega
  linarith

/-- Numerical ordering $\frac{24}{7} < \frac{32}{9} < 4$ of the certified upper bounds and primal
saturation of the translated `z4LineCG1Weight` cut system at $x = \frac{3}{14}\mathbf{1}$
(does not claim exact optima over full $\mathrm{CG}_1(P_{\mathrm{line}})$ or $\mathrm{CG}_1(P_{\mathrm{clique}})$). -/
theorem z4_cg1_hierarchy_strict_and_tight :
    ((24 : ℚ) / 7 < 32 / 9 ∧ (32 : ℚ) / 9 < 4) ∧
    (∑ _p : Fin 4 × Fin 4, ((3 : ℚ) / 14) = 24 / 7) ∧
    (∑ p : Fin 4 × Fin 4, (z4LineCG1Weight p : ℚ) * ((3 : ℚ) / 14) = 3) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · simp; norm_num
  · rw [← Finset.sum_mul, Fintype.sum_prod_type]
    norm_num [z4LineCG1Weight, Fin.sum_univ_four]

end RyserTransversals
