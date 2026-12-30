/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RyserTransversals.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# Foundations for `RyserTransversals`: Latin Squares, Transversals, Cayley Tables, and Exact Kernel Enumeration

Core definitions and foundational theorems for `RyserTransversals`:

- `LatinSquare n`: `n × n` Latin squares on `Fin n` with bijective rows and columns,
  reducedness `IsReduced`, and Hamming distance `hammingDist`.
- `IsTransversal L σ`, `transversalFinset L`, `transversalCount L` (`T(L)`),
  `HasTransversal L`, `IsBachelorCell L r c`, and `IsPartialTransversal L S`.
- `IsOrthogonalMate L M`, the cell-disjoint transversal decomposition induced by an
  orthogonal mate, and the Hamming-distance lower bound
  `n - hammingDist L L' ≤ transversalCount L'`.
- `cayleySquareOfEquiv`, `cayleySquare G`, and `cyclicSquare n` ($\mathbb{Z}_n$), with
  the classical Paige–Hall–Euler parity obstruction `cyclicSquare_even_no_transversal`
  ($T(\mathbb{Z}_{2k}) = 0$ for all $k \ge 1$), the induced even-order partial-transversal
  upper bound $\nu(\mathbb{Z}_{2k}) \le 2k - 1$ and exact $\nu(\mathbb{Z}_8) = 7$
  (`cyclicSquare_even_partialTransversal_card_le`, `cyclicSquare8_nu_eq_seven`), and
  odd-order identity transversal `cyclicSquare_odd_has_transversal`.
- Inversion-parity characterization of `Equiv.Perm.sign` (`permSign_eq_neg_one_pow_invCount`)
  and a verified pure-kernel backtracking enumerator (`enumTransversals`,
  `enumTransversalsPin00`) with exact soundness, completeness, and duplicate-freeness
  proofs.
Generated and checked by AI systems.
-/

@[expose] public section

namespace RyserTransversals

open scoped BigOperators

/-! ## Latin Squares, Reducedness, and Hamming Distance -/

namespace LatinSquare

variable {n : ℕ}

theorem ext {x y : LatinSquare n} (h : x.entry = y.entry) : x = y := by
  cases x; cases y; cases h; rfl

theorem row_injective (L : LatinSquare n) (r : Fin n) : Function.Injective (L.entry r) :=
  (L.row_bijective r).1

theorem row_surjective (L : LatinSquare n) (r : Fin n) : Function.Surjective (L.entry r) :=
  (L.row_bijective r).2

theorem col_injective (L : LatinSquare n) (c : Fin n) :
    Function.Injective (fun r => L.entry r c) :=
  (L.col_bijective c).1

theorem col_surjective (L : LatinSquare n) (c : Fin n) :
    Function.Surjective (fun r => L.entry r c) :=
  (L.col_bijective c).2

/-- Row `r` of `L` as a permutation of `Fin n`. -/
noncomputable def rowEquiv (L : LatinSquare n) (r : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.entry r) (L.row_bijective r)

@[simp]
theorem rowEquiv_apply (L : LatinSquare n) (r c : Fin n) :
    L.rowEquiv r c = L.entry r c := rfl

@[simp]
theorem colEquiv_apply (L : LatinSquare n) (r c : Fin n) :
    L.colEquiv c r = L.entry r c := rfl

theorem hammingDist_self (L : LatinSquare n) : hammingDist L L = 0 := by
  simp [hammingDist]

theorem hammingDist_comm (L₁ L₂ : LatinSquare n) : hammingDist L₁ L₂ = hammingDist L₂ L₁ := by
  unfold hammingDist
  congr 1
  ext p
  simp [ne_comm]

theorem hammingDist_eq_zero_iff (L₁ L₂ : LatinSquare n) :
    hammingDist L₁ L₂ = 0 ↔ L₁ = L₂ := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    apply LatinSquare.ext
    funext r c
    have hp := h (Finset.mem_univ (r, c))
    simpa using hp
  · intro h p _
    subst h
    simp

/-- Convert a `LatinSquare n` to a nested `List (List ℕ)` table for pure-kernel enumeration. -/
def toGrid (L : LatinSquare n) : List (List ℕ) :=
  List.ofFn fun r : Fin n => List.ofFn fun c : Fin n => (L.entry r c).val

theorem toGrid_length (L : LatinSquare n) : L.toGrid.length = n := by
  simp [toGrid]

theorem toGrid_getD_getD (L : LatinSquare n) (r c : Fin n) :
    (L.toGrid.getD r.val []).getD c.val 0 = (L.entry r c).val := by
  simp [toGrid, List.getD, r.isLt, c.isLt]

end LatinSquare

/-! ## Transversals, Transversal Count `T(L)`, Partial Transversals, and Bachelor Cells -/

theorem isTransversal_iff_injective {n : ℕ} (L : LatinSquare n) (σ : Equiv.Perm (Fin n)) :
    IsTransversal L σ ↔ Function.Injective (fun r : Fin n => L.entry r (σ r)) :=
  (Finite.injective_iff_bijective).symm

@[simp]
theorem IsTransversal.symPerm_apply {n : ℕ} {L : LatinSquare n} {σ : Equiv.Perm (Fin n)}
    (h : IsTransversal L σ) (r : Fin n) :
    h.symPerm r = L.entry r (σ r) := rfl

@[simp]
theorem mem_transversalFinset {n : ℕ} {L : LatinSquare n} {σ : Equiv.Perm (Fin n)} :
    σ ∈ transversalFinset L ↔ IsTransversal L σ := by
  simp [transversalFinset]

theorem hasTransversal_iff_pos {n : ℕ} (L : LatinSquare n) :
    HasTransversal L ↔ 0 < transversalCount L := by
  unfold HasTransversal transversalCount
  rw [Finset.card_pos]
  simp [transversalFinset, Finset.Nonempty]

/-! ## Orthogonal Mates and Hamming-Distance Lower Bound -/

theorem isOrthogonalMate_iff_injective {n : ℕ} (L M : LatinSquare n) :
    IsOrthogonalMate L M ↔
      Function.Injective (fun p : Fin n × Fin n => (L.entry p.1 p.2, M.entry p.1 p.2)) :=
  (Finite.injective_iff_bijective).symm

/-- For an orthogonal mate `M` of `L` and symbol `a`, the column permutation picking cells
with `M(r, c) = a`. -/
noncomputable def IsOrthogonalMate.transversalAt {n : ℕ} {L M : LatinSquare n}
    (_h : IsOrthogonalMate L M) (a : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun r => (M.rowEquiv r).symm a) <| by
    rw [← Finite.injective_iff_bijective]
    intro r₁ r₂ heq
    dsimp only at heq
    have h1 : M.entry r₁ ((M.rowEquiv r₁).symm a) = a := (M.rowEquiv r₁).apply_symm_apply a
    have h2 : M.entry r₂ ((M.rowEquiv r₂).symm a) = a := (M.rowEquiv r₂).apply_symm_apply a
    rw [heq] at h1
    exact M.col_injective ((M.rowEquiv r₂).symm a) (h1.trans h2.symm)

theorem IsOrthogonalMate.transversalAt_mate_entry {n : ℕ} {L M : LatinSquare n}
    (h : IsOrthogonalMate L M) (a r : Fin n) :
    M.entry r (h.transversalAt a r) = a := by
  change (M.rowEquiv r) ((M.rowEquiv r).symm a) = a
  exact (M.rowEquiv r).apply_symm_apply a

theorem IsOrthogonalMate.transversalAt_isTransversal {n : ℕ} {L M : LatinSquare n}
    (h : IsOrthogonalMate L M) (a : Fin n) :
    IsTransversal L (h.transversalAt a) := by
  rw [isTransversal_iff_injective]
  intro r₁ r₂ heq
  dsimp only at heq
  have hpair :
      (fun p : Fin n × Fin n => (L.entry p.1 p.2, M.entry p.1 p.2)) (r₁, h.transversalAt a r₁) =
      (fun p : Fin n × Fin n => (L.entry p.1 p.2, M.entry p.1 p.2)) (r₂, h.transversalAt a r₂) := by
    exact Prod.ext heq (by dsimp only; rw [h.transversalAt_mate_entry, h.transversalAt_mate_entry])
  have hrc := h.1 hpair
  exact congrArg Prod.fst hrc

theorem IsOrthogonalMate.transversalAt_disjoint {n : ℕ} {L M : LatinSquare n}
    (h : IsOrthogonalMate L M) {a b : Fin n} (hab : a ≠ b) (r : Fin n) :
    h.transversalAt a r ≠ h.transversalAt b r := by
  intro heq
  have ha := h.transversalAt_mate_entry a r
  have hb := h.transversalAt_mate_entry b r
  rw [heq] at ha
  exact hab (ha.symm.trans hb)

/-- If `L` admits `n` pairwise cell-disjoint transversals, then every `L'` of order `n` has
at least `n - |L △ L'|` transversals. -/
theorem transversalCount_ge_sub_hammingDist_of_disjoint {n : ℕ} (L L' : LatinSquare n)
    (T : Fin n → Equiv.Perm (Fin n))
    (hT : ∀ a, IsTransversal L (T a))
    (hdisj : ∀ a b, a ≠ b → ∀ r, T a r ≠ T b r) :
    n - LatinSquare.hammingDist L L' ≤ transversalCount L' := by
  let diffCells : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => L.entry p.1 p.2 ≠ L'.entry p.1 p.2)
  let hitIdx : Finset (Fin n) :=
    Finset.univ.filter (fun a => ∃ r : Fin n, (r, T a r) ∈ diffCells)
  let survIdx : Finset (Fin n) :=
    Finset.univ.filter (fun a => ∀ r : Fin n, (r, T a r) ∉ diffCells)
  have hpart : hitIdx.card + survIdx.card = n := by
    have hdisj_idx : Disjoint hitIdx survIdx := by
      rw [Finset.disjoint_left]
      intro a ha hs
      simp only [hitIdx, survIdx, Finset.mem_filter, Finset.mem_univ, true_and] at ha hs
      rcases ha with ⟨r, hr⟩
      exact hs r hr
    have hunion : hitIdx ∪ survIdx = Finset.univ := by
      ext a
      simp only [hitIdx, survIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      by_cases h : ∃ r : Fin n, (r, T a r) ∈ diffCells
      · exact Or.inl h
      · exact Or.inr (fun r hr => h ⟨r, hr⟩)
    rw [← Finset.card_union_of_disjoint hdisj_idx, hunion, Finset.card_univ, Fintype.card_fin]
  have hhit_le : hitIdx.card ≤ diffCells.card := by
    have hpick : ∀ a ∈ hitIdx, ∃ p ∈ diffCells, p.2 = T a p.1 := by
      intro a ha
      simp only [hitIdx, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases ha with ⟨r, hr⟩
      exact ⟨(r, T a r), hr, rfl⟩
    choose f hf_mem hf_eq using hpick
    refine Finset.card_le_card_of_injOn (fun a => if h : a ∈ hitIdx then f a h else (⟨0, by
        by_contra hn
        have hn0 : n = 0 := by omega
        subst hn0; exact Fin.elim0 a⟩, a)) ?_ ?_
    · intro a ha
      rw [Finset.mem_coe] at ha ⊢
      simp only [ha, ↓reduceDIte]
      exact hf_mem a ha
    · intro a ha b hb heq
      rw [Finset.mem_coe] at ha hb
      simp only [ha, hb, ↓reduceDIte] at heq
      by_contra hab
      have h1 := hf_eq a ha
      have h2 := hf_eq b hb
      rw [heq] at h1
      exact hdisj a b hab (f b hb).1 (h1.symm.trans h2)
  have hsurv_le : survIdx.card ≤ transversalCount L' := by
    unfold transversalCount
    refine Finset.card_le_card_of_injOn T ?_ ?_
    · intro a ha
      rw [Finset.mem_coe] at ha ⊢
      simp only [survIdx, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [mem_transversalFinset]
      have hagree : (fun r => L'.entry r (T a r)) = (fun r => L.entry r (T a r)) := by
        funext r
        have hnot := ha r
        simp only [diffCells, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        exact hnot.symm
      rw [IsTransversal, hagree]
      exact hT a
    · intro a _ b _ heq
      by_contra hab
      cases n with
      | zero => exact Fin.elim0 a
      | succ m =>
        have hr := hdisj a b hab ⟨0, Nat.succ_pos m⟩
        exact hr (congrArg (fun σ => σ ⟨0, Nat.succ_pos m⟩) heq)
  have hdiff_eq : diffCells.card = LatinSquare.hammingDist L L' := rfl
  omega

/-- Corollary: if `L` has an orthogonal mate `M`, then `n - |L △ L'| ≤ T(L')`. -/
theorem IsOrthogonalMate.transversalCount_ge_sub_hammingDist {n : ℕ} {L M : LatinSquare n}
    (h : IsOrthogonalMate L M) (L' : LatinSquare n) :
    n - LatinSquare.hammingDist L L' ≤ transversalCount L' :=
  transversalCount_ge_sub_hammingDist_of_disjoint L L' h.transversalAt
    h.transversalAt_isTransversal (fun _ _ hab => h.transversalAt_disjoint hab)

/-! ## Cayley Tables and Cyclic Latin Squares $\mathbb{Z}_n$ -/

@[simp]
theorem cayleySquareOfEquiv_entry {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G) (r c : Fin n) :
    (cayleySquareOfEquiv e).entry r c = e.symm (e r * e c) := rfl

@[simp]
theorem cyclicSquare_entry_val (n : ℕ) (r c : Fin n) :
    ((cyclicSquare n).entry r c).val = (r.val + c.val) % n := rfl

theorem cyclicSquare_entry_zmod (n : ℕ) [NeZero n] (r c : Fin n) :
    (((cyclicSquare n).entry r c).val : ZMod n) = (r.val : ZMod n) + (c.val : ZMod n) := by
  rw [cyclicSquare_entry_val]
  rw [ZMod.natCast_mod]
  push_cast
  rfl

theorem cyclicSquare_isReduced (n : ℕ) [NeZero n] : (cyclicSquare n).IsReduced := by
  constructor
  · intro c
    apply Fin.ext
    simp [Nat.mod_eq_of_lt c.isLt]
  · intro r
    apply Fin.ext
    simp [Nat.mod_eq_of_lt r.isLt]

/-! ## Classical Paige / Hall / Euler Obstruction on $\mathbb{Z}_{2k}$ and Odd $\mathbb{Z}_{2k+1}$ -/

/-- Sum of `0, 1, ..., m - 1` satisfies `2 * ∑ i : Fin m, i.val = m * (m - 1)`. -/
theorem two_mul_sum_fin_val (m : ℕ) :
    2 * ∑ i : Fin m, i.val = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.mul_add, ih]
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Classical Paige / Hall / Euler sum-of-entries obstruction: $T(\mathbb{Z}_{2k}) = 0$
for every $k \ge 1$. -/
theorem cyclicSquare_even_no_transversal (k : ℕ) (hk : 1 ≤ k) :
    transversalCount (cyclicSquare (2 * k)) = 0 := by
  have : NeZero (2 * k) := ⟨by omega⟩
  unfold transversalCount transversalFinset
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ htrans
  let S : ZMod (2 * k) := ∑ i : Fin (2 * k), (i.val : ZMod (2 * k))
  have hsum_eq :
      ∑ r : Fin (2 * k), (((cyclicSquare (2 * k)).entry r (σ r)).val : ZMod (2 * k)) =
      ∑ r : Fin (2 * k), ((r.val : ZMod (2 * k)) + ((σ r).val : ZMod (2 * k))) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    exact cyclicSquare_entry_zmod (2 * k) r (σ r)
  have hlhs :
      ∑ r : Fin (2 * k), (((cyclicSquare (2 * k)).entry r (σ r)).val : ZMod (2 * k)) = S := by
    exact Fintype.sum_bijective (fun r => (cyclicSquare (2 * k)).entry r (σ r)) htrans _ _
      (fun _ => rfl)
  have hrhs :
      ∑ r : Fin (2 * k), ((r.val : ZMod (2 * k)) + ((σ r).val : ZMod (2 * k))) = S + S := by
    rw [Finset.sum_add_distrib]
    congr 1
    exact Fintype.sum_bijective σ σ.bijective _ _ (fun _ => rfl)
  have hS0 : S = 0 := by
    have h := hlhs.symm.trans (hsum_eq.trans hrhs)
    have h' : S + 0 = S + S := by simpa using h
    exact (add_left_cancel h').symm
  have hS_nat : ∑ i : Fin (2 * k), i.val = k * (2 * k - 1) := by
    have h2 : 2 * ∑ i : Fin (2 * k), i.val = 2 * (k * (2 * k - 1)) := by
      rw [two_mul_sum_fin_val (2 * k), Nat.mul_assoc]
    omega
  have hcast : S = ((k * (2 * k - 1) : ℕ) : ZMod (2 * k)) := by
    change ∑ i : Fin (2 * k), (i.val : ZMod (2 * k)) = _
    rw [← Nat.cast_sum, hS_nat]
  have hdiv : (2 * k) ∣ k * (2 * k - 1) := by
    rw [← ZMod.natCast_eq_zero_iff, ← hcast]
    exact hS0
  rcases hdiv with ⟨q, hq⟩
  have hq2 : 2 * k - 1 = 2 * q := by
    have hk0 : 0 < k := by omega
    have hmul : k * (2 * k - 1) = k * (2 * q) := by
      calc
        k * (2 * k - 1) = 2 * k * q := hq
        _ = k * (2 * q) := by ring
    exact Nat.eq_of_mul_eq_mul_left hk0 hmul
  omega

/-- On every odd cyclic square $\mathbb{Z}_{2k+1}$, the identity permutation is a transversal. -/
theorem cyclicSquare_odd_id_transversal (k : ℕ) :
    IsTransversal (cyclicSquare (2 * k + 1)) (Equiv.refl (Fin (2 * k + 1))) := by
  rw [isTransversal_iff_injective]
  intro r₁ r₂ h
  have hv : (r₁.val + r₁.val) % (2 * k + 1) = (r₂.val + r₂.val) % (2 * k + 1) := by
    simpa [cyclicSquare_entry_val] using congrArg Fin.val h
  apply Fin.ext
  have h1 := r₁.isLt
  have h2 := r₂.isLt
  by_cases ha : r₁.val + r₁.val < 2 * k + 1 <;> by_cases hb : r₂.val + r₂.val < 2 * k + 1
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega

/-- Every odd cyclic square $\mathbb{Z}_{2k+1}$ has a full transversal (`T > 0`). -/
theorem cyclicSquare_odd_has_transversal (k : ℕ) :
    HasTransversal (cyclicSquare (2 * k + 1)) :=
  ⟨Equiv.refl _, cyclicSquare_odd_id_transversal k⟩

theorem cyclicSquare_odd_transversalCount_pos (k : ℕ) :
    0 < transversalCount (cyclicSquare (2 * k + 1)) :=
  (hasTransversal_iff_pos _).mp (cyclicSquare_odd_has_transversal k)

/-- Every partial transversal of an even cyclic Latin square $\mathbb{Z}_{2k}$ ($k \ge 1$) has
cardinality at most $2k - 1$ (since $T(\mathbb{Z}_{2k}) = 0$). -/
theorem cyclicSquare_even_partialTransversal_card_le (k : ℕ) (hk : 1 ≤ k)
    (S : Finset (Fin (2 * k) × Fin (2 * k)))
    (hS : IsPartialTransversal (cyclicSquare (2 * k)) S) :
    S.card ≤ 2 * k - 1 := by
  have hle : S.card ≤ 2 * k := by
    calc S.card ≤ (Finset.univ : Finset (Fin (2 * k))).card := by
          refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
          intro p hp q hq heq
          rw [Finset.mem_coe] at hp hq
          by_contra hne
          exact (hS p hp q hq hne).1 heq
      _ = 2 * k := by simp
  by_contra hgt
  have hcard : S.card = 2 * k := by omega
  have himg_card : S.card ≤ (S.image Prod.fst).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    · intro p hp q hq heq
      rw [Finset.mem_coe] at hp hq
      by_contra hne
      exact (hS p hp q hq hne).1 heq
  have himg_univ : S.image Prod.fst = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ, Fintype.card_fin]
      omega)
  have hex : ∀ r : Fin (2 * k), ∃ c : Fin (2 * k), (r, c) ∈ S := by
    intro r
    have hr : r ∈ S.image Prod.fst := by rw [himg_univ]; exact Finset.mem_univ r
    rcases Finset.mem_image.mp hr with ⟨⟨r', c⟩, hp, hpr⟩
    dsimp only at hpr
    subst hpr
    exact ⟨c, hp⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    by_contra hne
    have hpne : (r₁, f r₁) ≠ (r₂, f r₂) := fun h => hne (congrArg Prod.fst h)
    exact (hS (r₁, f r₁) (hf r₁) (r₂, f r₂) (hf r₂) hpne).2.1 heq
  let σ : Equiv.Perm (Fin (2 * k)) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  have htr : IsTransversal (cyclicSquare (2 * k)) σ := by
    rw [isTransversal_iff_injective]
    intro r₁ r₂ heq
    by_contra hne
    have hpne : (r₁, f r₁) ≠ (r₂, f r₂) := fun h => hne (congrArg Prod.fst h)
    have hsym : (cyclicSquare (2 * k)).entry r₁ (f r₁) = (cyclicSquare (2 * k)).entry r₂ (f r₂) := heq
    exact (hS (r₁, f r₁) (hf r₁) (r₂, f r₂) (hf r₂) hpne).2.2 hsym
  have hpos : 0 < transversalCount (cyclicSquare (2 * k)) :=
    (hasTransversal_iff_pos _).mp ⟨σ, htr⟩
  have hzero := cyclicSquare_even_no_transversal k hk
  omega

private def z8PartialWit : Finset (Fin 8 × Fin 8) :=
  {(0, 0), (1, 1), (2, 2), (3, 3), (4, 5), (5, 6), (6, 7)}

/-- **Exact Partial-Transversal Number $\nu(\mathbb{Z}_8) = 7$ (order-8 case certified in this package):**
$\mathbb{Z}_8$ has $T(\mathbb{Z}_8) = 0$, admits a 7-cell partial transversal (the compared statement
asserts existence only; the proof below instantiates it with the private witness `z8PartialWit` =
$\{(0,0),(1,1),(2,2),(3,3),(4,5),(5,6),(6,7)\}$, whose coordinates lie outside the compared
declaration), and admits no partial transversal of size $> 7$. Cf. Goddyn and Halasz (2020)
(not proved in Lean; near transversals in group tables); this certifies the order-8 case. -/
theorem cyclicSquare8_nu_eq_seven :
    transversalCount (cyclicSquare 8) = 0 ∧
    (∃ S : Finset (Fin 8 × Fin 8),
      IsPartialTransversal (cyclicSquare 8) S ∧ S.card = 7) ∧
    (∀ S : Finset (Fin 8 × Fin 8),
      IsPartialTransversal (cyclicSquare 8) S → S.card ≤ 7) := by
  refine ⟨cyclicSquare_even_no_transversal 4 (by omega), ?_, ?_⟩
  · have hW : ∀ p ∈ z8PartialWit, ∀ q ∈ z8PartialWit, p ≠ q →
        p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
        (cyclicSquare 8).entry p.1 p.2 ≠ (cyclicSquare 8).entry q.1 q.2 := by
      decide
    exact ⟨z8PartialWit, hW, by decide⟩
  · intro S hS
    exact cyclicSquare_even_partialTransversal_card_le 4 (by omega) S hS

/-! ## Inversion-Parity Characterization of `Equiv.Perm.sign` -/

/-- Number of inversions `{(i, j) | i < j ∧ σ j < σ i}` of a permutation `σ` on `Fin n`. -/
def permInvCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card

theorem permInvCount_one (n : ℕ) : permInvCount (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold permInvCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  exact (lt_asymm h.1 h.2).elim

/-- Multiplying `σ` on the right by a transposition `swap a b` (`a < b`) flips the parity
of `permInvCount`. -/
theorem permInvCount_mul_swap_parity {n : ℕ} (σ : Equiv.Perm (Fin n))
    {a b : Fin n} (hab : a < b) :
    (-1 : ℤˣ) ^ permInvCount (σ * Equiv.swap a b) = -((-1 : ℤˣ) ^ permInvCount σ) := by
  -- Use the indicator polynomial over `ℤˣ`: `(-1)^invCount σ = ∏_{i < j} (if σ j < σ i then -1 else 1)`
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let sgn (τ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : ℤˣ :=
    if τ p.2 < τ p.1 then -1 else 1
  have hprod : ∀ τ : Equiv.Perm (Fin n),
      ∏ p ∈ P, sgn τ p = (-1 : ℤˣ) ^ permInvCount τ := by
    intro τ
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    unfold permInvCount P
    rw [Finset.filter_filter]
  rw [← hprod, ← hprod]
  let τ := σ * Equiv.swap a b
  have hτ_eq : ∀ x : Fin n, τ x = σ (Equiv.swap a b x) := fun _ => rfl
  -- Partition `P` into: `{(a, b)}`, pairs disjoint from `{a, b}`, pairs `(k, a)/(k, b)` for `k < a`,
  -- pairs `(a, k)/(b, k)` for `b < k`, and pairs `(a, k)/(k, b)` for `a < k < b`.
  -- Instead, compare `∏ p ∈ P, sgn τ p` and `∏ p ∈ P, sgn σ p` via the explicit involution
  -- `φ : Fin n × Fin n → Fin n × Fin n` swapping `a ↔ b` and ordering the pair!
  let φ : Fin n × Fin n → Fin n × Fin n := fun p =>
    let x := Equiv.swap a b p.1
    let y := Equiv.swap a b p.2
    if x < y then (x, y) else (y, x)
  have hφ_mem : ∀ p ∈ P, φ p ∈ P := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp only [φ]
    have hne : Equiv.swap a b p.1 ≠ Equiv.swap a b p.2 :=
      (Equiv.swap a b).injective.ne (ne_of_lt hp)
    split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
  have hφ_invol : ∀ p ∈ P, φ (φ p) = p := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp only [φ]
    split_ifs with h1 h2 h3
    · simp
    · simp at h2; exact (not_le_of_gt hp h2).elim
    · simp at h3; exact (not_lt.mpr (le_of_lt hp) h3).elim
    · simp
  -- Reindex `∏ p ∈ P, sgn τ p` by the bijection `φ : P → P`:
  have hreindex : ∏ p ∈ P, sgn τ p = ∏ p ∈ P, sgn τ (φ p) := by
    symm
    refine Finset.prod_bij (fun p _ => φ p) hφ_mem ?_ ?_ (fun _ _ => rfl)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h := congrArg φ heq
      rw [hφ_invol p₁ hp₁, hφ_invol p₂ hp₂] at h
      exact h
    · intro q hq
      exact ⟨φ q, hφ_mem q hq, hφ_invol q hq⟩
  rw [hreindex]
  -- Now compare `sgn τ (φ p)` with `sgn σ p` for every `p ∈ P`!
  -- Notice: if `Equiv.swap a b p.1 < Equiv.swap a b p.2`, then `φ p = (swap p.1, swap p.2)`,
  -- so `τ (φ p).2 = σ p.2` and `τ (φ p).1 = σ p.1`, giving `sgn τ (φ p) = sgn σ p`!
  -- If `Equiv.swap a b p.2 < Equiv.swap a b p.1`, then `φ p = (swap p.2, swap p.1)`,
  -- so `τ (φ p).2 = σ p.1` and `τ (φ p).1 = σ p.2`, giving `sgn τ (φ p) = - sgn σ p`!
  let flipped : Finset (Fin n × Fin n) :=
    P.filter (fun p => Equiv.swap a b p.2 < Equiv.swap a b p.1)
  have hterm : ∀ p ∈ P, sgn τ (φ p) = (if p ∈ flipped then -1 else 1) * sgn σ p := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : Equiv.swap a b p.1 ≠ Equiv.swap a b p.2 :=
      (Equiv.swap a b).injective.ne (ne_of_lt hp)
    have hσne : σ p.1 ≠ σ p.2 := σ.injective.ne (ne_of_lt hp)
    by_cases hfl : Equiv.swap a b p.2 < Equiv.swap a b p.1
    · have hmem : p ∈ flipped := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, hfl⟩
      have hnotlt : ¬ (Equiv.swap a b p.1 < Equiv.swap a b p.2) := not_lt.mpr (le_of_lt hfl)
      simp only [hmem, ite_true, φ, hnotlt, ite_false, sgn, hτ_eq, Equiv.swap_apply_self]
      by_cases hlt : σ p.2 < σ p.1
      · have hnot : ¬ (σ p.1 < σ p.2) := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hnot]
      · have hlt' : σ p.1 < σ p.2 := lt_of_le_of_ne (not_lt.mp hlt) hσne
        simp [hlt, hlt']
    · have hmem : p ∉ flipped := by
        simp [flipped, hfl]
      have hlt' : Equiv.swap a b p.1 < Equiv.swap a b p.2 :=
        lt_of_le_of_ne (not_lt.mp hfl) hne
      simp [hmem, φ, hlt', sgn, hτ_eq]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  -- Evaluate `∏ p ∈ P, (if p ∈ flipped then -1 else 1) = (-1)^flipped.card`.
  have hfl_prod : ∏ p ∈ P, (if p ∈ flipped then (-1 : ℤˣ) else 1) = (-1 : ℤˣ) ^ flipped.card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2
    ext p
    simp [flipped]
  rw [hfl_prod]
  -- Count `flipped`: `p = (i, j)` with `i < j` and `swap a b j < swap a b i`.
  -- These are EXACTLY: `(a, b)`, plus for each `k` with `a < k < b`, BOTH `(a, k)` and `(k, b)`!
  -- So `flipped.card = 2 * |{k | a < k < b}| + 1`, which is ODD!
  let mid : Finset (Fin n) := Finset.univ.filter (fun k => a < k ∧ k < b)
  let Aset : Finset (Fin n × Fin n) := mid.image (fun k => (a, k))
  let Bset : Finset (Fin n × Fin n) := mid.image (fun k => (k, b))
  have hfl_eq : flipped = insert (a, b) (Aset ∪ Bset) := by
    ext ⟨i, j⟩
    simp only [flipped, P, Aset, Bset, mid, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, hsw⟩
      by_cases hia : i = a
      · subst hia
        by_cases hjb : j = b
        · exact Or.inl ⟨rfl, hjb⟩
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hij) hjb] at hsw
          exact Or.inr (Or.inl ⟨j, ⟨hij, hsw⟩, rfl, rfl⟩)
      · by_cases hib : i = b
        · subst hib
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hab hij)) (ne_of_gt hij)] at hsw
          exact (lt_asymm (lt_trans hab hij) hsw).elim
        · rw [Equiv.swap_apply_of_ne_of_ne hia hib] at hsw
          by_cases hja : j = a
          · subst hja
            rw [Equiv.swap_apply_left] at hsw
            exact (lt_asymm (lt_trans hij hab) hsw).elim
          · by_cases hjb : j = b
            · subst hjb
              rw [Equiv.swap_apply_right] at hsw
              exact Or.inr (Or.inr ⟨i, ⟨hsw, hij⟩, rfl, rfl⟩)
            · rw [Equiv.swap_apply_of_ne_of_ne hja hjb] at hsw
              exact (lt_asymm hij hsw).elim
    · rintro (⟨rfl, rfl⟩ | ⟨k, ⟨hak, hkb⟩, rfl, rfl⟩ | ⟨k, ⟨hak, hkb⟩, rfl, rfl⟩)
      · simp [hab]
      · refine ⟨hak, ?_⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hak) (ne_of_lt hkb)]
        exact hkb
      · refine ⟨hkb, ?_⟩
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hak) (ne_of_lt hkb)]
        exact hak
  have hab_notmem : (a, b) ∉ Aset ∪ Bset := by
    simp only [Aset, Bset, mid, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq, not_or, not_exists, not_and]
    exact ⟨fun k hk => ne_of_lt hk.2, fun k hk heq _ => ne_of_gt hk.1 heq⟩
  have hAB_disj : Disjoint Aset Bset := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [Aset, Bset, mid, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hpA hpB
    rcases hpA with ⟨k₁, ⟨_, _⟩, rfl⟩
    rcases hpB with ⟨k₂, ⟨ha2, _⟩, heq⟩
    have h1 : k₂ = a := congrArg Prod.fst heq
    exact (ne_of_gt ha2) h1
  have hcard : flipped.card = 2 * mid.card + 1 := by
    rw [hfl_eq, Finset.card_insert_of_notMem hab_notmem, Finset.card_union_of_disjoint hAB_disj]
    have hA : Aset.card = mid.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hB : Bset.card = mid.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
    omega
  rw [hcard, pow_succ, pow_mul]
  simp

/-- Exact inversion-parity formula for permutation sign:
`Equiv.Perm.sign σ = (-1) ^ permInvCount σ`. -/
theorem permSign_eq_neg_one_pow_invCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ permInvCount σ := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one =>
    rw [map_one, permInvCount_one, pow_zero]
  | mul_swap τ a b hab ih =>
    rw [map_mul, Equiv.Perm.sign_swap hab, ih]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [permInvCount_mul_swap_parity τ hlt]
      simp
    · rw [Equiv.swap_comm, permInvCount_mul_swap_parity τ hgt]
      simp

/-- Pure-`ℕ` inversion counter on a `List ℕ` for fast kernel evaluation. -/
def listInvCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.filter (fun y => decide (y < x))).length + listInvCount xs

/-- Pure-`ℤ` sign (`+1` or `-1`) of a permutation represented as a `List ℕ`. -/
def listSignInt (l : List ℕ) : ℤ :=
  if listInvCount l % 2 = 0 then 1 else -1

/-- Helper: count of pairs `i < j` with `f j < f i` equals `listInvCount (List.ofFn f)`. -/
theorem listInvCount_ofFn {n : ℕ} (f : Fin n → ℕ) :
    listInvCount (List.ofFn f) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)).card := by
  induction n with
  | zero =>
    simp [listInvCount]
  | succ m ih =>
    rw [List.ofFn_succ, listInvCount, ih (fun i : Fin m => f i.succ)]
    -- Split `Fin (m + 1) × Fin (m + 1)` pairs `(i, j)` with `i < j` into `i = 0` and `i = i'.succ`.
    let S := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)
    let S0 := S.filter (fun p => p.1 = 0)
    let S1 := S.filter (fun p => p.1 ≠ 0)
    have hsplit : S.card = S0.card + S1.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hsplit]
    congr 1
    · -- `S0.card = ((List.ofFn (fun i : Fin m => f i.succ)).filter (· < f 0)).length`
      have hlen : ((List.ofFn fun i : Fin m => f i.succ).filter (fun y => decide (y < f 0))).length =
          ((Finset.univ : Finset (Fin m)).filter (fun j => f j.succ < f 0)).card := by
        have haux : ∀ (k : ℕ) (g : Fin k → ℕ) (p : ℕ → Bool),
            ((List.ofFn g).filter p).length =
              ((Finset.univ : Finset (Fin k)).filter (fun i => p (g i) = true)).card := by
          intro k
          induction k with
          | zero => intro g p; simp
          | succ r ihr =>
            intro g p
            rw [List.ofFn_succ, List.filter_cons]
            have hcard :
                ((Finset.univ : Finset (Fin (r + 1))).filter (fun i => p (g i) = true)).card =
                  (if p (g 0) = true then 1 else 0) +
                    ((Finset.univ : Finset (Fin r)).filter (fun i => p (g i.succ) = true)).card := by
              rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert, Finset.filter_map]
              split_ifs with h0
              · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
                simp [Nat.add_comm]
              · rw [Finset.card_map]
                simp
            rw [hcard, ← ihr (fun i => g i.succ) p]
            cases hp0 : p (g 0) <;> simp [Nat.add_comm]
        simpa using haux m (fun i => f i.succ) (fun y => decide (y < f 0))
      rw [hlen]
      refine Finset.card_bij (fun j _ => ((0 : Fin (m + 1)), j.succ)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [S0, S, Fin.succ_pos, hj]
      · intro j₁ _ j₂ _ heq
        exact Fin.succ_injective _ (congrArg Prod.snd heq)
      · intro p hp
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hlt, hfl⟩, hp1⟩
        have hp2_ne : p.2 ≠ 0 := by
          intro h0
          rw [hp1, h0] at hlt
          exact lt_irrefl _ hlt
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hp2_ne
        refine ⟨j, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hj, ← hp1]
          exact hfl
        · exact Prod.ext hp1.symm hj
    · -- `S1.card` matches the tail `Fin m × Fin m` count
      refine Finset.card_bij (fun p _ => (p.1.succ, p.2.succ)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [S1, S, Fin.succ_lt_succ_iff, Fin.succ_ne_zero, hp]
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst heq))
          (Fin.succ_injective _ (congrArg Prod.snd heq))
      · intro p hp
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hlt, hfl⟩, hp1_ne⟩
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hp1_ne
        have hp2_ne : p.2 ≠ 0 := by
          intro h0
          rw [h0] at hlt
          exact Nat.not_lt_zero _ hlt
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hp2_ne
        refine ⟨(i, j), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hi, ← hj] at hlt
          exact ⟨Fin.succ_lt_succ_iff.mp hlt, by rw [hi, hj]; exact hfl⟩
        · exact Prod.ext hi hj

theorem listSignInt_ofFn_eq_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    listSignInt (List.ofFn (fun i : Fin n => (σ i).val)) = (Equiv.Perm.sign σ : ℤ) := by
  rw [permSign_eq_neg_one_pow_invCount]
  unfold listSignInt
  rw [listInvCount_ofFn]
  have hcnt : ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ (σ p.2).val < (σ p.1).val)).card = permInvCount σ := rfl
  rw [hcnt]
  rcases Nat.even_or_odd (permInvCount σ) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmod : permInvCount σ % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    rw [hk]
    have hev : Even (k + k) := ⟨k, rfl⟩
    simp [hev.neg_one_pow]
  · have hmod : permInvCount σ % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte]
    rw [hk]
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp [hodd.neg_one_pow]

/-! ## Pure-Kernel Backtracking Transversal Enumerator -/

/-- Structural pure-`ℕ` backtracking enumerator of column-index lists starting at row `r`,
choosing `fuel` columns from `remCols` and avoiding symbols in `usedSyms`. -/
def enumTransAux (g : List (List ℕ)) : ℕ → ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0, _, _, _ => [[]]
  | fuel + 1, r, remCols, usedSyms =>
    let row := g.getD r []
    remCols.flatMap fun c =>
      let s := row.getD c 0
      if s ∈ usedSyms then []
      else (enumTransAux g fuel (r + 1) (remCols.erase c) (s :: usedSyms)).map (c :: ·)

/-- Enumerate all full transversals of an `n × n` grid `g` as lists of column indices. -/
def enumTransversals (g : List (List ℕ)) (n : ℕ) : List (List ℕ) :=
  enumTransAux g n 0 (List.range n) []

/-- Enumerate all full transversals passing through cell `(0, 0)` (pinned cofactor). -/
def enumTransversalsPin00 (g : List (List ℕ)) (n : ℕ) : List (List ℕ) :=
  match n with
  | 0 => []
  | m + 1 =>
    let s0 := (g.getD 0 []).getD 0 0
    (enumTransAux g m 1 ((List.range (m + 1)).erase 0) [s0]).map (0 :: ·)

/-- `enumTransAux` produces a duplicate-free list whenever `remCols` is duplicate-free. -/
theorem nodup_enumTransAux (g : List (List ℕ)) :
    ∀ (fuel r : ℕ) (remCols usedSyms : List ℕ),
      remCols.Nodup → (enumTransAux g fuel r remCols usedSyms).Nodup := by
  intro fuel
  induction fuel with
  | zero =>
    intro r remCols usedSyms _
    simp [enumTransAux]
  | succ k ih =>
    intro r remCols usedSyms hnd
    simp only [enumTransAux]
    rw [List.nodup_flatMap]
    constructor
    · intro c _
      split_ifs
      · exact List.nodup_nil
      · exact (ih (r + 1) (remCols.erase c) _ (hnd.erase c)).map (List.cons_injective)
    · refine List.Pairwise.imp_of_mem ?_ hnd
      intro c₁ c₂ _ _ hne xs h1 h2
      dsimp only at h1 h2
      split_ifs at h1 <;> split_ifs at h2
      · simp at h1
      · simp at h1
      · simp at h2
      · simp only [List.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, heq⟩
        exact hne (List.cons.inj heq).1.symm

/-- Exact membership characterization of `enumTransAux`. -/
theorem mem_enumTransAux_iff (g : List (List ℕ)) :
    ∀ (fuel r : ℕ) (remCols usedSyms : List ℕ) (cs : List ℕ),
      remCols.Nodup → remCols.length = fuel →
      (cs ∈ enumTransAux g fuel r remCols usedSyms ↔
        cs.length = fuel ∧
        cs.Nodup ∧
        (∀ c ∈ cs, c ∈ remCols) ∧
        (∀ i (hi : i < cs.length), (g.getD (r + i) []).getD cs[i] 0 ∉ usedSyms) ∧
        (∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
          (g.getD (r + i) []).getD cs[i] 0 ≠ (g.getD (r + j) []).getD cs[j] 0)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r remCols usedSyms cs _ hlen
    simp only [enumTransAux, List.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨hl, _, _, _, _⟩
      exact List.eq_nil_of_length_eq_zero hl
  | succ k ih =>
    intro r remCols usedSyms cs hnd hlen
    simp only [enumTransAux, List.mem_flatMap]
    constructor
    · rintro ⟨c, hc_mem, hcs⟩
      split_ifs at hcs with hs_mem
      · simp at hcs
      · simp only [List.mem_map] at hcs
        rcases hcs with ⟨tl, htl_mem, rfl⟩
        have herase_len : (remCols.erase c).length = k := by
          rw [List.length_erase_of_mem hc_mem, hlen]
          simp
        have htl := (ih (r + 1) (remCols.erase c) ((g.getD r []).getD c 0 :: usedSyms) tl
          (hnd.erase c) herase_len).mp htl_mem
        rcases htl with ⟨htl_len, htl_nd, htl_sub, htl_avoid, htl_inj⟩
        refine ⟨by simp [htl_len], ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hc_tl => ?_, htl_nd⟩
          have hc_er := htl_sub c hc_tl
          exact (List.Nodup.not_mem_erase hnd) hc_er
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx_tl
          · exact hc_mem
          · exact List.mem_of_mem_erase (htl_sub x hx_tl)
        · intro i hi
          cases i with
          | zero => simpa using hs_mem
          | succ i' =>
            have hi' : i' < tl.length := by simpa using hi
            have hav := htl_avoid i' hi'
            rw [List.mem_cons, not_or] at hav
            have hidx : r + (i' + 1) = r + 1 + i' := by omega
            rw [hidx]
            simpa using hav.2
        · intro i j hi hj hij
          cases i with
          | zero =>
            cases j with
            | zero => exact (hij rfl).elim
            | succ j' =>
              have hj' : j' < tl.length := by simpa using hj
              have hav := htl_avoid j' hj'
              rw [List.mem_cons, not_or] at hav
              have hidx : r + (j' + 1) = r + 1 + j' := by omega
              rw [hidx]
              intro heq
              exact hav.1 (by simpa using heq.symm)
          | succ i' =>
            cases j with
            | zero =>
              have hi' : i' < tl.length := by simpa using hi
              have hav := htl_avoid i' hi'
              rw [List.mem_cons, not_or] at hav
              have hidx : r + (i' + 1) = r + 1 + i' := by omega
              rw [hidx]
              intro heq
              exact hav.1 (by simpa using heq)
            | succ j' =>
              have hi' : i' < tl.length := by simpa using hi
              have hj' : j' < tl.length := by simpa using hj
              have hne' : i' ≠ j' := fun h => hij (congrArg Nat.succ h)
              have hi_eq : r + (i' + 1) = r + 1 + i' := by omega
              have hj_eq : r + (j' + 1) = r + 1 + j' := by omega
              rw [hi_eq, hj_eq]
              exact htl_inj i' j' hi' hj' hne'
    · rintro ⟨hlen_cs, hnd_cs, hsub_cs, havoid_cs, hinj_cs⟩
      cases cs with
      | nil => simp at hlen_cs
      | cons c tl =>
        have hc_mem : c ∈ remCols := hsub_cs c List.mem_cons_self
        refine ⟨c, hc_mem, ?_⟩
        have hs_notmem : (g.getD r []).getD c 0 ∉ usedSyms := by
          have h0 := havoid_cs 0 (by simp)
          simpa using h0
        simp only [hs_notmem, ↓reduceIte, List.mem_map]
        refine ⟨tl, ?_, rfl⟩
        have herase_len : (remCols.erase c).length = k := by
          rw [List.length_erase_of_mem hc_mem, hlen]
          simp
        rw [ih (r + 1) (remCols.erase c) ((g.getD r []).getD c 0 :: usedSyms) tl
          (hnd.erase c) herase_len]
        rw [List.nodup_cons] at hnd_cs
        refine ⟨by simpa using hlen_cs, hnd_cs.2, ?_, ?_, ?_⟩
        · intro x hx
          have hx_ne : x ≠ c := fun h => hnd_cs.1 (h ▸ hx)
          exact (List.mem_erase_of_ne hx_ne).mpr (hsub_cs x (List.mem_cons_of_mem c hx))
        · intro i hi
          rw [List.mem_cons, not_or]
          have hidx : r + 1 + i = r + (i + 1) := by omega
          rw [hidx]
          constructor
          · have hne := hinj_cs (i + 1) 0 (by simpa using hi) (by simp) (Nat.succ_ne_zero i)
            simpa using hne
          · have hav := havoid_cs (i + 1) (by simpa using hi)
            simpa using hav
        · intro i j hi hj hij
          have hi_eq : r + 1 + i = r + (i + 1) := by omega
          have hj_eq : r + 1 + j = r + (j + 1) := by omega
          rw [hi_eq, hj_eq]
          exact hinj_cs (i + 1) (j + 1) (by simpa using hi) (by simpa using hj)
            (fun h => hij (Nat.succ.inj h))

/-- Canonical encoding of a permutation `σ : Equiv.Perm (Fin n)` as a `List ℕ`. -/
def permToList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i : Fin n => (σ i).val

theorem permToList_injective {n : ℕ} : Function.Injective (@permToList n) := by
  intro σ₁ σ₂ h
  ext i
  have h1 : (permToList σ₁)[i.val]'(by simp [permToList]) =
      (permToList σ₂)[i.val]'(by simp [permToList]) := by
    simp [h]
  simpa [permToList] using h1

/-- Exact soundness and completeness of `enumTransversals` for any `L : LatinSquare n`. -/
theorem mem_enumTransversals_iff {n : ℕ} (L : LatinSquare n) (cs : List ℕ) :
    cs ∈ enumTransversals L.toGrid n ↔
      ∃ σ : Equiv.Perm (Fin n), IsTransversal L σ ∧ cs = permToList σ := by
  unfold enumTransversals
  rw [mem_enumTransAux_iff L.toGrid n 0 (List.range n) [] cs List.nodup_range List.length_range]
  constructor
  · rintro ⟨hlen, hnd, hsub, _, hinj⟩
    have hlt : ∀ i : Fin n, cs[i.val]'(by omega) < n := fun i =>
      List.mem_range.mp (hsub _ (List.getElem_mem _))
    let f : Fin n → Fin n := fun i => ⟨cs[i.val]'(by omega), hlt i⟩
    have hf_inj : Function.Injective f := by
      intro i j heq
      have hv : cs[i.val]'(by omega) = cs[j.val]'(by omega) := congrArg Fin.val heq
      have hij := (List.Nodup.getElem_inj_iff hnd).mp hv
      exact Fin.ext hij
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
    refine ⟨σ, ?_, ?_⟩
    · rw [isTransversal_iff_injective]
      intro i j heq
      by_contra hij
      have hne := hinj i.val j.val (by omega) (by omega) (fun h => hij (Fin.ext h))
      simp only [zero_add] at hne
      have hi_eq : (L.toGrid.getD i.val []).getD cs[i.val] 0 = (L.entry i (σ i)).val := by
        simpa [σ, f] using L.toGrid_getD_getD i (σ i)
      have hj_eq : (L.toGrid.getD j.val []).getD cs[j.val] 0 = (L.entry j (σ j)).val := by
        simpa [σ, f] using L.toGrid_getD_getD j (σ j)
      rw [hi_eq, hj_eq] at hne
      exact hne (congrArg Fin.val heq)
    · apply List.ext_getElem
      · simp [permToList, hlen]
      · intro i hi1 hi2
        simp [permToList, σ, f]
  · rintro ⟨σ, htrans, rfl⟩
    refine ⟨by simp [permToList], ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have hval : (σ ⟨i.val, by simpa [permToList] using i.isLt⟩).val =
          (σ ⟨j.val, by simpa [permToList] using j.isLt⟩).val := by
        simpa [permToList] using hij
      have heq := σ.injective (Fin.ext hval)
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro c hc
      simp only [permToList, List.mem_ofFn] at hc
      rcases hc with ⟨i, rfl⟩
      exact List.mem_range.mpr (σ i).isLt
    · intro i _
      simp
    · intro i j hi hj hij
      have hi' : i < n := by simpa [permToList] using hi
      have hj' : j < n := by simpa [permToList] using hj
      simp only [zero_add, permToList, List.getElem_ofFn]
      rw [L.toGrid_getD_getD ⟨i, hi'⟩ (σ ⟨i, hi'⟩), L.toGrid_getD_getD ⟨j, hj'⟩ (σ ⟨j, hj'⟩)]
      intro heq
      have hfin := htrans.1 (Fin.ext heq)
      exact hij (congrArg Fin.val hfin)

theorem nodup_enumTransversals {n : ℕ} (L : LatinSquare n) :
    (enumTransversals L.toGrid n).Nodup :=
  nodup_enumTransAux L.toGrid n 0 (List.range n) [] List.nodup_range

/-- Exact pure-kernel bridge: `transversalCount L = (enumTransversals L.toGrid n).length`. -/
theorem transversalCount_eq_enumTransversals_length {n : ℕ} (L : LatinSquare n) :
    transversalCount L = (enumTransversals L.toGrid n).length := by
  unfold transversalCount
  rw [← List.toFinset_card_of_nodup (nodup_enumTransversals L)]
  refine Finset.card_bij (fun σ _ => permToList σ) ?_ ?_ ?_
  · intro σ hσ
    rw [List.mem_toFinset, mem_enumTransversals_iff]
    exact ⟨σ, (mem_transversalFinset).mp hσ, rfl⟩
  · intro σ₁ _ σ₂ _ heq
    exact permToList_injective heq
  · intro cs hcs
    rw [List.mem_toFinset, mem_enumTransversals_iff] at hcs
    rcases hcs with ⟨σ, htr, rfl⟩
    exact ⟨σ, (mem_transversalFinset).mpr htr, rfl⟩

/-- Exact pure-kernel sum bridge over `transversalFinset L`. -/
theorem sum_transversalFinset_eq_enumTransversals {n : ℕ} {α : Type*} [AddCommMonoid α]
    (L : LatinSquare n) (f : List ℕ → α) :
    ∑ σ ∈ transversalFinset L, f (permToList σ) =
      ((enumTransversals L.toGrid n).map f).sum := by
  rw [← List.sum_toFinset _ (nodup_enumTransversals L)]
  refine Finset.sum_bij (fun σ _ => permToList σ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ hσ
    rw [List.mem_toFinset, mem_enumTransversals_iff]
    exact ⟨σ, (mem_transversalFinset).mp hσ, rfl⟩
  · intro σ₁ _ σ₂ _ heq
    exact permToList_injective heq
  · intro cs hcs
    rw [List.mem_toFinset, mem_enumTransversals_iff] at hcs
    rcases hcs with ⟨σ, htr, rfl⟩
    exact ⟨σ, (mem_transversalFinset).mpr htr, rfl⟩

/-- Exact soundness and completeness of `enumTransversalsPin00` for any `n ≥ 1`. -/
theorem mem_enumTransversalsPin00_iff {n : ℕ} [NeZero n] (L : LatinSquare n) (cs : List ℕ) :
    cs ∈ enumTransversalsPin00 L.toGrid n ↔
      ∃ σ : Equiv.Perm (Fin n), IsTransversal L σ ∧ σ 0 = 0 ∧ cs = permToList σ := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    have hnd_er : ((List.range (m + 1)).erase 0).Nodup := List.nodup_range.erase 0
    have hlen_er : ((List.range (m + 1)).erase 0).length = m := by
      rw [List.length_erase_of_mem (List.mem_range.mpr (Nat.succ_pos m)), List.length_range]
      simp
    simp only [enumTransversalsPin00, List.mem_map]
    constructor
    · rintro ⟨tl, htl, rfl⟩
      have htl' := (mem_enumTransAux_iff L.toGrid m 1 ((List.range (m + 1)).erase 0)
        [(L.toGrid.getD 0 []).getD 0 0] tl hnd_er hlen_er).mp htl
      rcases htl' with ⟨htl_len, htl_nd, htl_sub, htl_avoid, htl_inj⟩
      have hfull : (0 :: tl) ∈ enumTransversals L.toGrid (m + 1) := by
        unfold enumTransversals
        rw [mem_enumTransAux_iff L.toGrid (m + 1) 0 (List.range (m + 1)) [] (0 :: tl)
          List.nodup_range List.length_range]
        refine ⟨by simp [htl_len], ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          exact ⟨fun h0 => (List.Nodup.not_mem_erase List.nodup_range) (htl_sub 0 h0), htl_nd⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc_tl
          · exact List.mem_range.mpr (Nat.succ_pos m)
          · exact List.mem_of_mem_erase (htl_sub c hc_tl)
        · intro i _; simp
        · intro i j hi hj hij
          cases i with
          | zero =>
            cases j with
            | zero => exact (hij rfl).elim
            | succ j' =>
              have hj' : j' < tl.length := by simpa using hj
              have hav := htl_avoid j' hj'
              have hidx : 0 + (j' + 1) = 1 + j' := by omega
              rw [hidx]
              intro heq
              exact hav (by simpa using heq.symm)
          | succ i' =>
            cases j with
            | zero =>
              have hi' : i' < tl.length := by simpa using hi
              have hav := htl_avoid i' hi'
              have hidx : 0 + (i' + 1) = 1 + i' := by omega
              rw [hidx]
              intro heq
              exact hav (by simpa using heq)
            | succ j' =>
              have hi' : i' < tl.length := by simpa using hi
              have hj' : j' < tl.length := by simpa using hj
              have hi_eq : 0 + (i' + 1) = 1 + i' := by omega
              have hj_eq : 0 + (j' + 1) = 1 + j' := by omega
              rw [hi_eq, hj_eq]
              exact htl_inj i' j' hi' hj' (fun h => hij (congrArg Nat.succ h))
      rcases (mem_enumTransversals_iff L (0 :: tl)).mp hfull with ⟨σ, htr, hσeq⟩
      refine ⟨σ, htr, ?_, hσeq⟩
      have h0 : (0 :: tl)[0]'(by simp) = (permToList σ)[0]'(by simp [permToList]) := by
        simp [hσeq]
      apply Fin.ext
      simpa [permToList] using h0.symm
    · rintro ⟨σ, htr, hσ0, rfl⟩
      have hfull := (mem_enumTransversals_iff L (permToList σ)).mpr ⟨σ, htr, rfl⟩
      unfold enumTransversals at hfull
      have hspec := (mem_enumTransAux_iff L.toGrid (m + 1) 0 (List.range (m + 1)) []
        (permToList σ) List.nodup_range List.length_range).mp hfull
      rcases hspec with ⟨hlen, hnd, hsub, _, hinj⟩
      have hcons : permToList σ = 0 :: (List.ofFn fun i : Fin m => (σ i.succ).val) := by
        simp [permToList, List.ofFn_succ, hσ0]
      rw [hcons]
      refine ⟨List.ofFn fun i : Fin m => (σ i.succ).val, ?_, rfl⟩
      rw [mem_enumTransAux_iff L.toGrid m 1 ((List.range (m + 1)).erase 0)
        [(L.toGrid.getD 0 []).getD 0 0] _ hnd_er hlen_er]
      rw [hcons, List.nodup_cons] at hnd
      refine ⟨by simp, hnd.2, ?_, ?_, ?_⟩
      · intro c hc
        have hc_ne : c ≠ 0 := fun h => hnd.1 (h ▸ hc)
        exact (List.mem_erase_of_ne hc_ne).mpr (hsub c (by rw [hcons]; exact List.mem_cons_of_mem 0 hc))
      · intro i hi
        simp only [List.mem_singleton]
        have hne := hinj (i + 1) 0 (by rw [hcons]; simpa using hi) (by rw [hcons]; simp)
          (Nat.succ_ne_zero i)
        have hidx : 1 + i = 0 + (i + 1) := by omega
        rw [hidx]
        simpa [hcons] using hne
      · intro i j hi hj hij
        have hi_eq : 1 + i = 0 + (i + 1) := by omega
        have hj_eq : 1 + j = 0 + (j + 1) := by omega
        rw [hi_eq, hj_eq]
        have hne := hinj (i + 1) (j + 1) (by rw [hcons]; simpa using hi)
          (by rw [hcons]; simpa using hj) (fun h => hij (Nat.succ.inj h))
        simpa [hcons] using hne

theorem nodup_enumTransversalsPin00 {n : ℕ} (L : LatinSquare n) :
    (enumTransversalsPin00 L.toGrid n).Nodup := by
  cases n with
  | zero => simp [enumTransversalsPin00]
  | succ m =>
    exact (nodup_enumTransAux L.toGrid m 1 ((List.range (m + 1)).erase 0) _
      (List.nodup_range.erase 0)).map List.cons_injective

end RyserTransversals
