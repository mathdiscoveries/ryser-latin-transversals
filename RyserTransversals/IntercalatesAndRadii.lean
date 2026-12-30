/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RyserTransversals.Defs
public import RyserTransversals.Basic
public import RyserTransversals.DeltaAndGroupMates
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# Intercalates, Translation-Autotopism Reduction, Vandermonde Formula, and Pure-Kernel $\mathbb{Z}_5$ / $\mathbb{Z}_7$ Perturbation & Cofactor Vanishing Radii

Pure-kernel formalization of intercalate dynamics, Vandermonde divisibility, and $\mathbb{Z}_5$/$\mathbb{Z}_7$ perturbation radii for `RyserTransversals`:

- **Intercalates & Turn Law:** `Intercalate L`, `turnIntercalate L I`, involution,
  `hammingDist = 4`, exact $k = 2$ emptiness (`intercalate_k2_empty`), exact $k \in \{0, 1\}$
  transversal partition and turn-change formula (`turnIntercalate_transversalCount_change`),
  and exact intercalate count `intercalateCount (cyclicSquare (2 * m)) = m * m`
  ($4$ in $\mathbb{Z}_4$, $9$ in $\mathbb{Z}_6$).
- **Signed Sums, Cell-Pinned Cofactors, & Vandermonde Formula:** `signedSumRC`, `signedSumRS`,
  `signedSumCS`, `cofactorCS`, the exact integer Vandermonde identity
  `vandermonde_mul_signedSumCS`, `prime_not_dvd_vandermonde`, and
  `odd_cyclic_dvd_signedSumCS`.
- **Unconditional $d < 2n$ Translation-Autotopism Reduction:** `perm_hamming_ne_one`,
  `exists_unchanged_row_and_col_of_hamming_lt_two_mul`, `translateCyclic`,
  `unreduced_to_reduced_of_hamming_lt_two_mul`, and exact odd-order cofactor invariance
  `cofactorCS_translateCyclic_eq`.
- **Pure-Kernel Verified Trade-Propagation Search & Exact $\mathbb{Z}_5$ / $\mathbb{Z}_7$ Radii:**
  `enumReducedTrades` with completeness proof `fullTrade_mem_enumReducedTrades` (showing every
  qualifying Latin square's canonical trade occurs in the enumeration; finite-instance witness
  validity is certified separately), certifying in pure kernel (zero `native_decide`):
  - $d_{\min}(\mathbb{Z}_5) = 8$ over all order-$5$ Latin squares, with reduced $d = 8$ witness
    `L5_d8` satisfying $5 \mid S_{cs}^{(0,0)}(L_{5,8})$.
  - $d_{\min}(\mathbb{Z}_7) = 9$ over all order-$7$ Latin squares, with all $66$ reduced $d = 9$
    squares having $7 \nmid S_{cs}^{(0,0)}(L)$ (certifying reduced/off-trade radius $d = 10$
    via witness `L7_d10_red` with $T = 23$, $S_{cs}^{(0,0)} = 0$), every distance-$9$
    $\mathbb{Z}_7$ trade having $T(L) = 19$ and an internal changed cell with
    $S_{cs}^{(r,c)}(L) = 0$ (`z7_d9_all_t19_and_internal_cofactor_zero`, backed in Lean by
    the exact 66-square pure-kernel census combining completeness `fullTrade_mem_enumReducedTrades`,
    length `66` / pairwise distinctness / $7 \nmid S_{cs}^{(0,0)}$ in
    `z7_enumReducedTrades_d9_count_and_no_cofactor00_vanish`, and soundness
    `z7_enumReducedTrades_d9_sound` proving every generated grid is a genuine reduced order-$7$
    Latin square at exact Hamming distance $9$ from $\mathbb{Z}_7$, together with an explicit
    affine $\mathbb{Z}_7$-autotopism witness mapping each reduced grid to one of three orbit
    representatives `L7_d9_red`, `L7_d9_orb1`, `L7_d9_orb2`; pairwise disjointness of those
    three affine orbits, their reduced-grid split $24, 24, 18$, and their full orbit sizes
    of $98$ grids each [$294$ distinct distance-$9$ squares total] are supplemental finite
    enumerations outside the current Lean certificate), and explicit
    unreduced/on-trade translated witness `L7_d9_unred` at distance $d = 9$ with
    $L(0,0) \ne 0$ and $S_{cs}^{(0,0)}(L_{7,9}^{\mathrm{unred}}) = 0$.
Generated and checked by AI systems.
-/

@[expose] public section

namespace RyserTransversals

open scoped BigOperators

/-! ## Intercalates ($2 \times 2$ Latin Subsquares) and Turn Operation -/

theorem Intercalate.hsyms {n : ℕ} {L : LatinSquare n} (I : Intercalate L) :
    L.entry I.r1 I.c1 ≠ L.entry I.r1 I.c2 :=
  fun h => I.hc (L.row_injective I.r1 h)

theorem turnIntercalate_involutive {n : ℕ} (L : LatinSquare n) (I : Intercalate L) :
    turnIntercalate (turnIntercalate L I) I.switched = L := by
  apply LatinSquare.ext
  funext r c
  dsimp only [turnIntercalate, LatinSquare.ofInjective, Intercalate.switched]
  by_cases hr1 : r = I.r1 <;> by_cases hr2 : r = I.r2 <;>
  by_cases hc1 : c = I.c1 <;> by_cases hc2 : c = I.c2 <;>
    simp [hr1, hr2, hc1, hc2, I.hr, I.hr.symm, I.hc, I.hc.symm, I.hdiag, I.hanti]

theorem turnIntercalate_hammingDist {n : ℕ} (L : LatinSquare n) (I : Intercalate L) :
    LatinSquare.hammingDist L (turnIntercalate L I) = 4 := by
  unfold LatinSquare.hammingDist
  have hset : (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => L.entry p.1 p.2 ≠ (turnIntercalate L I).entry p.1 p.2) =
      {(I.r1, I.c1), (I.r1, I.c2), (I.r2, I.c1), (I.r2, I.c2)} := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    dsimp only [turnIntercalate, LatinSquare.ofInjective]
    by_cases hr1 : r = I.r1
    · subst hr1
      by_cases hc1 : c = I.c1
      · subst hc1; simp [I.hsyms]
      · by_cases hc2 : c = I.c2
        · subst hc2; simp [I.hr, I.hc.symm, I.hsyms.symm]
        · simp [hc1, hc2, I.hr]
    · by_cases hr2 : r = I.r2
      · subst hr2
        by_cases hc1 : c = I.c1
        · subst hc1; simp [I.hr.symm, I.hc, I.hanti.symm, I.hsyms.symm]
        · by_cases hc2 : c = I.c2
          · subst hc2; simp [I.hr.symm, I.hdiag.symm, I.hsyms]
          · simp [hc1, hc2, I.hr.symm]
      · simp [hr1, hr2]
  rw [hset]
  rw [Finset.card_insert_of_notMem (by simp [I.hr, I.hc]),
      Finset.card_insert_of_notMem (by simp [I.hr]),
      Finset.card_insert_of_notMem (by simp [I.hc]),
      Finset.card_singleton]

/-- **$k = 2$ Intercalate Emptiness:**
Zero full transversals of `L` can intersect a $2 \times 2$ intercalate in $2$ cells. -/
theorem intercalate_k2_empty {n : ℕ} (L : LatinSquare n) (I : Intercalate L)
    (σ : Equiv.Perm (Fin n)) (htr : IsTransversal L σ) :
    ¬ ((σ I.r1 = I.c1 ∨ σ I.r1 = I.c2) ∧ (σ I.r2 = I.c1 ∨ σ I.r2 = I.c2)) := by
  rintro ⟨h1, h2⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact I.hr (σ.injective (h1.trans h2.symm))
  · have hsym : L.entry I.r1 (σ I.r1) = L.entry I.r2 (σ I.r2) := by
      rw [h1, h2]; exact I.hdiag
    exact I.hr (htr.1 hsym)
  · have hsym : L.entry I.r1 (σ I.r1) = L.entry I.r2 (σ I.r2) := by
      rw [h1, h2]; exact I.hanti
    exact I.hr (htr.1 hsym)
  · exact I.hr (σ.injective (h1.trans h2.symm))

theorem intercalateHitCount_le_one {n : ℕ} {L : LatinSquare n} (I : Intercalate L)
    {σ : Equiv.Perm (Fin n)} (htr : IsTransversal L σ) :
    intercalateHitCount I σ ≤ 1 := by
  unfold intercalateHitCount
  by_cases h1 : σ I.r1 = I.c1 ∨ σ I.r1 = I.c2 <;>
  by_cases h2 : σ I.r2 = I.c1 ∨ σ I.r2 = I.c2
  · exact (intercalate_k2_empty L I σ htr ⟨h1, h2⟩).elim
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem transversalCount_intercalate_partition {n : ℕ} (L : LatinSquare n) (I : Intercalate L) :
    transversalCount L = (k0Transversals L I).card + (k1Transversals L I).card := by
  unfold transversalCount k0Transversals k1Transversals
  have hdisj : Disjoint
      ((transversalFinset L).filter (fun σ => intercalateHitCount I σ = 0))
      ((transversalFinset L).filter (fun σ => intercalateHitCount I σ = 1)) :=
    Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by omega)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext σ
  simp only [Finset.mem_union, Finset.mem_filter, mem_transversalFinset]
  constructor
  · intro htr
    have hle := intercalateHitCount_le_one I htr
    by_cases h0 : intercalateHitCount I σ = 0
    · exact Or.inl ⟨htr, h0⟩
    · exact Or.inr ⟨htr, by omega⟩
  · rintro (⟨htr, _⟩ | ⟨htr, _⟩) <;> exact htr

/-- Turning an intercalate preserves the set of `k = 0` transversals identically. -/
theorem turnIntercalate_k0Transversals_eq {n : ℕ} (L : LatinSquare n) (I : Intercalate L) :
    k0Transversals (turnIntercalate L I) I.switched = k0Transversals L I := by
  ext σ
  simp only [k0Transversals, Finset.mem_filter, mem_transversalFinset]
  have hhit : intercalateHitCount I.switched σ = intercalateHitCount I σ := rfl
  rw [hhit]
  have hiff : intercalateHitCount I σ = 0 ↔
      (σ I.r1 ≠ I.c1 ∧ σ I.r1 ≠ I.c2 ∧ σ I.r2 ≠ I.c1 ∧ σ I.r2 ≠ I.c2) := by
    unfold intercalateHitCount
    by_cases h1 : σ I.r1 = I.c1 ∨ σ I.r1 = I.c2 <;>
    by_cases h2 : σ I.r2 = I.c1 ∨ σ I.r2 = I.c2 <;>
      simp [h1, h2] <;> tauto
  constructor <;> rintro ⟨htr, h0⟩ <;> refine ⟨?_, h0⟩
  · have hdisj := hiff.mp h0
    have hagree : (fun r => L.entry r (σ r)) = (fun r => (turnIntercalate L I).entry r (σ r)) := by
      funext r
      dsimp only [turnIntercalate, LatinSquare.ofInjective]
      split_ifs with h1 h2
      · rcases h1 with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> tauto
      · rcases h2 with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> tauto
      · rfl
    rw [IsTransversal, hagree]; exact htr
  · have hdisj := hiff.mp h0
    have hagree : (fun r => (turnIntercalate L I).entry r (σ r)) = (fun r => L.entry r (σ r)) := by
      funext r
      dsimp only [turnIntercalate, LatinSquare.ofInjective]
      split_ifs with h1 h2
      · rcases h1 with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> tauto
      · rcases h2 with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> tauto
      · rfl
    rw [IsTransversal, hagree]; exact htr

/-- **Intercalate-Turn Transversal Change & Lower-Bound Law:**
Turning an intercalate changes $T(L)$ exclusively via $k = 1$ transversals and always
preserves `k0Transversals L I` as a lower bound. -/
theorem turnIntercalate_transversalCount_change {n : ℕ} (L : LatinSquare n) (I : Intercalate L) :
    (transversalCount (turnIntercalate L I) : ℤ) - (transversalCount L : ℤ) =
      ((k1Transversals (turnIntercalate L I) I.switched).card : ℤ) -
        ((k1Transversals L I).card : ℤ) ∧
    (k0Transversals L I).card ≤ transversalCount (turnIntercalate L I) := by
  have h1 := transversalCount_intercalate_partition L I
  have h2 := transversalCount_intercalate_partition (turnIntercalate L I) I.switched
  rw [turnIntercalate_k0Transversals_eq] at h2
  constructor <;> omega

/-- Exact intercalate count of $\mathbb{Z}_{2m}$: `intercalateCount (cyclicSquare (2 * m)) = m * m`
($4$ in $\mathbb{Z}_4$, $9$ in $\mathbb{Z}_6$). -/
theorem intercalateCount_cyclic_even (m : ℕ) :
    intercalateCount (cyclicSquare (2 * m)) = m * m := by
  unfold intercalateCount
  have hcard : m * m = (Finset.univ : Finset (Fin m × Fin m)).card := by simp
  rw [hcard]
  symm
  refine Finset.card_bij
    (fun (rc : Fin m × Fin m) _ =>
      ((⟨rc.1.val, by omega⟩, ⟨rc.1.val + m, by omega⟩),
       (⟨rc.2.val, by omega⟩, ⟨rc.2.val + m, by omega⟩))) ?_ ?_ ?_
  · intro ⟨r, c⟩ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.ext_iff,
      cyclicSquare_entry_val]
    have hr := r.isLt; have hc := c.isLt
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have h1 : r.val + m + (c.val + m) = (r.val + c.val) + 2 * m := by omega
      rw [h1, Nat.add_mod_right]
    · have h1 : r.val + (c.val + m) = r.val + m + c.val := by omega
      rw [h1]
  · intro ⟨r₁, c₁⟩ _ ⟨r₂, c₂⟩ _ heq
    have hr : r₁.val = r₂.val := congrArg (fun q => q.1.1.val) heq
    have hc : c₁.val = c₂.val := congrArg (fun q => q.2.1.val) heq
    exact Prod.ext (Fin.ext hr) (Fin.ext hc)
  · intro ⟨⟨r₁, r₂⟩, ⟨c₁, c₂⟩⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.ext_iff,
      cyclicSquare_entry_val] at hq
    rcases hq with ⟨hrlt, hclt, hd, ha⟩
    have hr1 := r₁.isLt; have hr2 := r₂.isLt; have hc1 := c₁.isLt; have hc2 := c₂.isLt
    -- Deduce r₂ - r₁ = m and c₂ - c₁ = m via ZMod (2 * m).
    have : NeZero (2 * m) := ⟨by omega⟩
    have hd_z : (r₁.val : ZMod (2 * m)) + c₁.val = (r₂.val : ZMod (2 * m)) + c₂.val := by
      have := congrArg (fun x : ℕ => (x : ZMod (2 * m))) hd
      simpa [ZMod.natCast_mod] using this
    have ha_z : (r₁.val : ZMod (2 * m)) + c₂.val = (r₂.val : ZMod (2 * m)) + c₁.val := by
      have := congrArg (fun x : ℕ => (x : ZMod (2 * m))) ha
      simpa [ZMod.natCast_mod] using this
    have h2r : ((2 * (r₂.val - r₁.val) : ℕ) : ZMod (2 * m)) = 0 := by
      have hrsub : (r₂.val : ZMod (2 * m)) - r₁.val = ((r₂.val - r₁.val : ℕ) : ZMod (2 * m)) := by
        rw [Nat.cast_sub (le_of_lt hrlt)]
      have hsum : (r₂.val : ZMod (2 * m)) - r₁.val + ((r₂.val : ZMod (2 * m)) - r₁.val) = 0 := by
        linear_combination -(hd_z) - (ha_z)
      rw [hrsub] at hsum
      simpa [two_mul] using hsum
    have h2c : ((2 * (c₂.val - c₁.val) : ℕ) : ZMod (2 * m)) = 0 := by
      have hcsub : (c₂.val : ZMod (2 * m)) - c₁.val = ((c₂.val - c₁.val : ℕ) : ZMod (2 * m)) := by
        rw [Nat.cast_sub (le_of_lt hclt)]
      have hsum : (c₂.val : ZMod (2 * m)) - c₁.val + ((c₂.val : ZMod (2 * m)) - c₁.val) = 0 := by
        linear_combination -(hd_z) + (ha_z)
      rw [hcsub] at hsum
      simpa [two_mul] using hsum
    have hdiv_r : (2 * m) ∣ 2 * (r₂.val - r₁.val) := (ZMod.natCast_eq_zero_iff _ _).mp h2r
    have hdiv_c : (2 * m) ∣ 2 * (c₂.val - c₁.val) := (ZMod.natCast_eq_zero_iff _ _).mp h2c
    rcases hdiv_r with ⟨qr, hqr⟩
    rcases hdiv_c with ⟨qc, hqc⟩
    have hrm : r₂.val = r₁.val + m := by
      have hm_pos : 0 < m := by omega
      have hq1 : qr = 1 := by
        by_contra hne
        rcases Nat.eq_zero_or_pos qr with rfl | hqp
        · omega
        · have h2 : 2 ≤ qr := by omega
          have hge : 4 * m ≤ 2 * m * qr := by
            calc 4 * m = 2 * m * 2 := by ring
              _ ≤ 2 * m * qr := Nat.mul_le_mul_left _ h2
          omega
      subst hq1; omega
    have hcm : c₂.val = c₁.val + m := by
      have hm_pos : 0 < m := by omega
      have hq1 : qc = 1 := by
        by_contra hne
        rcases Nat.eq_zero_or_pos qc with rfl | hqp
        · omega
        · have h2 : 2 ≤ qc := by omega
          have hge : 4 * m ≤ 2 * m * qc := by
            calc 4 * m = 2 * m * 2 := by ring
              _ ≤ 2 * m * qc := Nat.mul_le_mul_left _ h2
          omega
      subst hq1; omega
    refine ⟨(⟨r₁.val, by omega⟩, ⟨c₁.val, by omega⟩), Finset.mem_univ _, ?_⟩
    apply Prod.ext <;> apply Prod.ext <;> apply Fin.ext <;> simp [hrm, hcm]

/-! ## Signed Sums (`S_rc`, `S_rs`, `S_cs`), Cell-Pinned Cofactor, & Vandermonde Formula -/

/-- Pure-`ℕ` symbol sequence `[g[0][cs[0]], g[1][cs[1]], ...]` for kernel sign evaluation. -/
def listSymPerm (g : List (List ℕ)) (cs : List ℕ) : List ℕ :=
  cs.mapIdx fun r c => (g.getD r []).getD c 0

theorem listSymPerm_permToList {n : ℕ} (L : LatinSquare n) {σ : Equiv.Perm (Fin n)}
    (h : IsTransversal L σ) :
    listSymPerm L.toGrid (permToList σ) = permToList h.symPerm := by
  apply List.ext_getElem
  · simp [listSymPerm, permToList]
  · intro i hi1 hi2
    have hi : i < n := by simpa [permToList] using hi2
    simp only [listSymPerm, List.getElem_mapIdx, permToList, List.getElem_ofFn]
    simpa [IsTransversal.symPerm_apply] using L.toGrid_getD_getD ⟨i, hi⟩ (σ ⟨i, hi⟩)

/-- Pure-`ℤ` kernel evaluator for `cofactorCS L 0 0`. -/
def evalCofactor00CS (g : List (List ℕ)) (n : ℕ) : ℤ :=
  ((enumTransversalsPin00 g n).map (fun cs => listSignInt cs * listSignInt (listSymPerm g cs))).sum

/-- Exact pure-kernel bridge: `cofactorCS L 0 0 = evalCofactor00CS L.toGrid n`. -/
theorem cofactorCS_zero_eq_eval {n : ℕ} [NeZero n] (L : LatinSquare n) :
    cofactorCS L 0 0 = evalCofactor00CS L.toGrid n := by
  unfold cofactorCS evalCofactor00CS
  rw [← List.sum_toFinset _ (nodup_enumTransversalsPin00 L)]
  refine Finset.sum_bij (fun σ _ => permToList σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, mem_transversalFinset] at hσ
    rw [List.mem_toFinset, mem_enumTransversalsPin00_iff]
    exact ⟨σ, hσ.1, hσ.2, rfl⟩
  · intro σ₁ _ σ₂ _ heq
    exact permToList_injective heq
  · intro cs hcs
    rw [List.mem_toFinset, mem_enumTransversalsPin00_iff] at hcs
    rcases hcs with ⟨σ, htr, h0, rfl⟩
    exact ⟨σ, by simp [htr, h0], rfl⟩
  · intro σ hσ
    simp only [Finset.mem_filter, mem_transversalFinset] at hσ
    have htr := hσ.1
    simp only [symSign, htr, ↓reduceDIte]
    rw [listSymPerm_permToList L htr]
    unfold permToList
    rw [listSignInt_ofFn_eq_sign, listSignInt_ofFn_eq_sign]

/-- Permutation action on the Vandermonde product:
$\prod_{i < j} (\tau(j) - \tau(i)) = \operatorname{sgn}(\tau) V_n$. -/
theorem vandermonde_perm_eq {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      (((τ p.2).val : ℤ) - ((τ p.1).val : ℤ)) =
      (Equiv.Perm.sign τ : ℤ) * vandermonde n := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let φ : Fin n × Fin n → Fin n × Fin n := fun p =>
    if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)
  have hterm : ∀ p ∈ P,
      (((τ p.2).val : ℤ) - ((τ p.1).val : ℤ)) =
        (if τ p.2 < τ p.1 then (-1 : ℤ) else 1) * (((φ p).2.val : ℤ) - ((φ p).1.val : ℤ)) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : τ p.1 ≠ τ p.2 := τ.injective.ne (ne_of_lt hp)
    dsimp only [φ]
    by_cases hinv : τ p.2 < τ p.1
    · have hnot : ¬ (τ p.1 < τ p.2) := not_lt.mpr (le_of_lt hinv)
      simp only [hinv, hnot, ↓reduceIte]; ring
    · have hlt : τ p.1 < τ p.2 := lt_of_le_of_ne (not_lt.mp hinv) hne
      simp only [hinv, hlt, ↓reduceIte]; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      permSign_eq_neg_one_pow_invCount]
    have hcard : (P.filter (fun p => τ p.2 < τ p.1)).card = permInvCount τ := by
      unfold P permInvCount
      rw [Finset.filter_filter]
    rw [hcard]
    simp
  · unfold vandermonde
    refine Finset.prod_bij (fun p _ => φ p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hne : τ p.1 ≠ τ p.2 := τ.injective.ne (ne_of_lt hp)
      dsimp only [φ]
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨i₁, j₁⟩
      rcases p₂ with ⟨i₂, j₂⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      dsimp only [φ] at heq
      split_ifs at heq with h1 h2 h3
      · exact Prod.ext (τ.injective (congrArg Prod.fst heq)) (τ.injective (congrArg Prod.snd heq))
      · have he1 : i₁ = j₂ := τ.injective (congrArg Prod.fst heq)
        have he2 : j₁ = i₂ := τ.injective (congrArg Prod.snd heq)
        subst he1; subst he2; exact (lt_asymm hp₁ hp₂).elim
      · have he1 : j₁ = i₂ := τ.injective (congrArg Prod.fst heq)
        have he2 : i₁ = j₂ := τ.injective (congrArg Prod.snd heq)
        subst he1; subst he2; exact (lt_asymm hp₁ hp₂).elim
      · exact Prod.ext (τ.injective (congrArg Prod.snd heq)) (τ.injective (congrArg Prod.fst heq))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hne : τ.symm q.1 ≠ τ.symm q.2 := τ.symm.injective.ne (ne_of_lt hq)
      by_cases hlt : τ.symm q.1 < τ.symm q.2
      · refine ⟨(τ.symm q.1, τ.symm q.2), by simp [P, hlt], ?_⟩
        simp [φ, hq]
      · have hgt : τ.symm q.2 < τ.symm q.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        refine ⟨(τ.symm q.2, τ.symm q.1), by simp [P, hgt], ?_⟩
        have hnot : ¬ (q.2 < q.1) := not_lt.mpr (le_of_lt hq)
        simp [φ, hnot]

/-- Exact integer Vandermonde identity for any Latin square `L`:
$\sum_{\sigma \in S_n} \operatorname{sgn}(\sigma) \prod_{i < j} (L_{j,\sigma(j)} - L_{i,\sigma(i)})
= V_n \cdot S_{cs}(L)$. -/
theorem vandermonde_mul_signedSumCS {n : ℕ} (L : LatinSquare n) :
    ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) *
        ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          (((L.entry p.2 (σ p.2)).val : ℤ) - ((L.entry p.1 (σ p.1)).val : ℤ)) =
      vandermonde n * signedSumCS L := by
  unfold signedSumCS
  rw [Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (transversalFinset L))]
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    have htr : IsTransversal L σ := (mem_transversalFinset).mp hσ
    simp only [symSign, htr, ↓reduceDIte]
    have hv := vandermonde_perm_eq htr.symPerm
    simp only [IsTransversal.symPerm_apply] at hv
    rw [hv]
    ring
  · intro σ _ hnot
    have hnot_inj : ¬ Function.Injective (fun r => L.entry r (σ r)) := by
      rw [← isTransversal_iff_injective]; exact fun h => hnot ((mem_transversalFinset).mpr h)
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, heq, hne⟩
    have hzero : ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        (((L.entry p.2 (σ p.2)).val : ℤ) - ((L.entry p.1 (σ p.1)).val : ℤ)) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hlt⟩)
          (by simp [heq])
      · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hgt⟩)
          (by simp [heq])
    rw [hzero, mul_zero]

/-- For every prime $p$, $p \nmid V_p$ (so Vandermonde is invertible mod $p$). -/
theorem prime_not_dvd_vandermonde {p : ℕ} (hp : Nat.Prime p) :
    ¬ ((p : ℤ) ∣ vandermonde p) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hdvd
  unfold vandermonde at hdvd
  rw [hp_int.dvd_finsetProd_iff] at hdvd
  rcases hdvd with ⟨⟨i, j⟩, hij, hd⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hij
  have hsub : (j.val : ℤ) - (i.val : ℤ) = ((j.val - i.val : ℕ) : ℤ) := by
    omega
  rw [hsub] at hd
  have hnat : p ∣ (j.val - i.val) := Int.ofNat_dvd.mp hd
  have hpos : 0 < j.val - i.val := by omega
  have hle := Nat.le_of_dvd hpos hnat
  have hj := j.isLt
  omega

theorem cyclicShiftPerm_pow_card (n : ℕ) (s : Fin n) :
    (cyclicShiftPerm n s) ^ n = 1 := by
  have hpow : ∀ k : ℕ, ∀ i : Fin n,
      (((cyclicShiftPerm n s) ^ k) i).val = (i.val + k * s.val) % n := by
    intro k
    induction k with
    | zero =>
      intro i
      simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply]
      change (((((cyclicShiftPerm n s) ^ m) i).val + s.val) % n) = _
      rw [ih i, Nat.mod_add_mod]
      congr 1
      ring
  ext i
  rw [Equiv.Perm.one_apply, hpow n i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

theorem odd_cyclicShiftPerm_sign_one {n : ℕ} (hodd : Odd n) (s : Fin n) :
    Equiv.Perm.sign (cyclicShiftPerm n s) = 1 := by
  have hp : (Equiv.Perm.sign (cyclicShiftPerm n s)) ^ n = 1 := by
    rw [← map_pow, cyclicShiftPerm_pow_card, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (cyclicShiftPerm n s)) with h | h
  · exact h
  · rw [h, hodd.neg_one_pow] at hp
    exact (by decide : (-1 : ℤˣ) ≠ 1) hp |>.elim

/-- On every odd cyclic square $\mathbb{Z}_n$, $n \mid S_{cs}(\mathbb{Z}_n)$. -/
theorem odd_cyclic_dvd_signedSumCS {n : ℕ} (hodd : Odd n) :
    (n : ℤ) ∣ signedSumCS (cyclicSquare n) := by
  have hn_pos : 0 < n := by rcases hodd with ⟨m, rfl⟩; omega
  have : NeZero n := ⟨by omega⟩
  have hfiber : ∀ c : Fin n,
      cofactorCS (cyclicSquare n) 0 c = cofactorCS (cyclicSquare n) 0 0 := by
    intro c
    unfold cofactorCS
    let sh : Equiv.Perm (Fin n) := cyclicShiftPerm n c
    have hcomp_symm : ∀ (σ : Equiv.Perm (Fin n)) (r : Fin n),
        (cyclicSquare n).entry r ((sh.symm * σ) r) =
          sh.symm ((cyclicSquare n).entry r (σ r)) := by
      intro σ r
      apply sh.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have hsh : ((sh.symm (σ r)).val + c.val) % n = (σ r).val :=
        congrArg Fin.val (sh.apply_symm_apply (σ r))
      change (((r.val + (sh.symm (σ r)).val) % n) + c.val) % n = (r.val + (σ r).val) % n
      calc
        (((r.val + (sh.symm (σ r)).val) % n) + c.val) % n
            = (r.val + ((sh.symm (σ r)).val + c.val)) % n := by
              rw [Nat.mod_add_mod, Nat.add_assoc]
        _ = (r.val + (((sh.symm (σ r)).val + c.val) % n)) % n := (Nat.add_mod_mod _ _ _).symm
        _ = (r.val + (σ r).val) % n := by rw [hsh]
    have hcomp_fwd : ∀ (τ : Equiv.Perm (Fin n)) (r : Fin n),
        (cyclicSquare n).entry r ((sh * τ) r) = sh ((cyclicSquare n).entry r (τ r)) := by
      intro τ r
      apply Fin.ext
      change (r.val + ((τ r).val + c.val) % n) % n = (((r.val + (τ r).val) % n) + c.val) % n
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    refine Finset.sum_bij (fun σ _ => sh.symm * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, mem_transversalFinset] at hσ ⊢
      have htr : IsTransversal (cyclicSquare n) (sh.symm * σ) := by
        rw [isTransversal_iff_injective]
        intro r₁ r₂ heq
        dsimp only at heq
        rw [hcomp_symm σ r₁, hcomp_symm σ r₂] at heq
        exact hσ.1.1 (sh.symm.injective heq)
      refine ⟨htr, ?_⟩
      change sh.symm (σ 0) = 0
      rw [hσ.2]
      apply sh.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      change c.val = (0 + c.val) % n
      rw [Nat.zero_add, Nat.mod_eq_of_lt c.isLt]
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro τ hτ
      simp only [Finset.mem_filter, mem_transversalFinset] at hτ
      refine ⟨sh * τ, ?_, by ext x; simp [Equiv.Perm.mul_apply]⟩
      simp only [Finset.mem_filter, mem_transversalFinset]
      have htr : IsTransversal (cyclicSquare n) (sh * τ) := by
        rw [isTransversal_iff_injective]
        intro r₁ r₂ heq
        dsimp only at heq
        rw [hcomp_fwd τ r₁, hcomp_fwd τ r₂] at heq
        exact hτ.1.1 (sh.injective heq)
      refine ⟨htr, ?_⟩
      change sh (τ 0) = c
      rw [hτ.2]
      apply Fin.ext
      change (0 + c.val) % n = c.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt c.isLt]
    · intro σ hσ
      simp only [Finset.mem_filter, mem_transversalFinset] at hσ
      have htr1 : IsTransversal (cyclicSquare n) σ := hσ.1
      have htr2 : IsTransversal (cyclicSquare n) (sh.symm * σ) := by
        rw [isTransversal_iff_injective]
        intro r₁ r₂ heq
        dsimp only at heq
        rw [hcomp_symm σ r₁, hcomp_symm σ r₂] at heq
        exact htr1.1 (sh.symm.injective heq)
      have hsym_eq : htr2.symPerm = sh.symm * htr1.symPerm := by
        ext r
        exact congrArg Fin.val (hcomp_symm σ r)
      have hsh_sgn : Equiv.Perm.sign sh = 1 := odd_cyclicShiftPerm_sign_one hodd c
      have hsh_inv_sgn : Equiv.Perm.sign sh.symm = 1 := by
        change Equiv.Perm.sign sh⁻¹ = 1
        rw [Equiv.Perm.sign_inv, hsh_sgn]
      simp only [symSign, htr1, htr2, ↓reduceDIte, hsym_eq, map_mul, hsh_inv_sgn, one_mul]
  have hpart : signedSumCS (cyclicSquare n) = ∑ c : Fin n, cofactorCS (cyclicSquare n) 0 c := by
    unfold signedSumCS cofactorCS
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => σ 0)
      (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  simp_rw [hfiber]
  simp

/-! ## Unconditional $d < 2n$ Translation-Autotopism Reduction -/

/-- Two bijections on `Fin n` cannot differ in exactly one position. -/
theorem perm_hamming_ne_one {n : ℕ} (f g : Fin n → Fin n)
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    ((Finset.univ : Finset (Fin n)).filter (fun x => f x ≠ g x)).card ≠ 1 := by
  intro h1
  rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
  have ha_mem : a ∈ Finset.univ.filter (fun x => f x ≠ g x) := by rw [ha]; simp
  have hfa_ne : f a ≠ g a := (Finset.mem_filter.mp ha_mem).2
  obtain ⟨b, hb⟩ := hg.2 (f a)
  by_cases hba : b = a
  · rw [hba] at hb; exact hfa_ne hb.symm
  · have hb_notmem : b ∉ Finset.univ.filter (fun x => f x ≠ g x) := by
      rw [ha, Finset.mem_singleton]; exact hba
    have hfb : f b = g b := by
      simpa using hb_notmem
    have hfab : f a = f b := hb.symm.trans hfb.symm
    exact hba (hf.1 hfab).symm

/-- If two order-$n$ Latin squares satisfy $|L \triangle L'| < 2n$, then at least one row $r_0$
and at least one column $c_0$ agree identically between $L$ and $L'$. -/
theorem exists_unchanged_row_and_col_of_hamming_lt_two_mul {n : ℕ} (L L' : LatinSquare n)
    (hdist : LatinSquare.hammingDist L L' < 2 * n) :
    (∃ r₀ : Fin n, ∀ c : Fin n, L'.entry r₀ c = L.entry r₀ c) ∧
    (∃ c₀ : Fin n, ∀ r : Fin n, L'.entry r c₀ = L.entry r c₀) := by
  constructor
  · by_contra hno
    push Not at hno
    have hge : ∀ r : Fin n,
        2 ≤ ((Finset.univ : Finset (Fin n)).filter (fun c => L.entry r c ≠ L'.entry r c)).card := by
      intro r
      rcases hno r with ⟨c, hc⟩
      have hpos : 0 < ((Finset.univ : Finset (Fin n)).filter (fun c => L.entry r c ≠ L'.entry r c)).card :=
        Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc.symm⟩⟩
      have hne1 := perm_hamming_ne_one (L.entry r) (L'.entry r) (L.row_bijective r) (L'.row_bijective r)
      omega
    have hsum : LatinSquare.hammingDist L L' =
        ∑ r : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun c => L.entry r c ≠ L'.entry r c)).card := by
      unfold LatinSquare.hammingDist
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [Finset.card_filter]
    have htot : 2 * n ≤ LatinSquare.hammingDist L L' := by
      rw [hsum]
      calc
        2 * n = ∑ _r : Fin n, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun r _ => hge r)
    omega
  · by_contra hno
    push Not at hno
    have hge : ∀ c : Fin n,
        2 ≤ ((Finset.univ : Finset (Fin n)).filter (fun r => L.entry r c ≠ L'.entry r c)).card := by
      intro c
      rcases hno c with ⟨r, hr⟩
      have hpos : 0 < ((Finset.univ : Finset (Fin n)).filter (fun r => L.entry r c ≠ L'.entry r c)).card :=
        Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr.symm⟩⟩
      have hne1 := perm_hamming_ne_one (fun r => L.entry r c) (fun r => L'.entry r c)
        (L.col_bijective c) (L'.col_bijective c)
      omega
    have hsum : LatinSquare.hammingDist L L' =
        ∑ c : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun r => L.entry r c ≠ L'.entry r c)).card := by
      unfold LatinSquare.hammingDist
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      simp_rw [Finset.card_filter]
    have htot : 2 * n ≤ LatinSquare.hammingDist L L' := by
      rw [hsum]
      calc
        2 * n = ∑ _c : Fin n, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun c _ => hge c)
    omega

theorem translateCyclic_cyclicSquare {n : ℕ} (r₀ c₀ : Fin n) :
    translateCyclic (cyclicSquare n) r₀ c₀ = cyclicSquare n := by
  apply LatinSquare.ext
  funext i j
  dsimp only [translateCyclic, LatinSquare.ofInjective]
  have hstep :
      (cyclicShiftPerm n r₀) ((cyclicShiftPerm n c₀)
        (((cyclicShiftPerm n r₀).symm * (cyclicShiftPerm n c₀).symm)
          ((cyclicSquare n).entry (cyclicShiftPerm n r₀ i) (cyclicShiftPerm n c₀ j)))) =
      (cyclicShiftPerm n r₀) ((cyclicShiftPerm n c₀) ((cyclicSquare n).entry i j)) := by
    have hcomm : cyclicShiftPerm n r₀ * cyclicShiftPerm n c₀ =
        cyclicShiftPerm n c₀ * cyclicShiftPerm n r₀ := by
      ext x
      change (((x.val + c₀.val) % n) + r₀.val) % n = (((x.val + r₀.val) % n) + c₀.val) % n
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; omega
    have hcancel :
        (cyclicShiftPerm n r₀) ((cyclicShiftPerm n c₀)
          (((cyclicShiftPerm n r₀).symm * (cyclicShiftPerm n c₀).symm)
            ((cyclicSquare n).entry (cyclicShiftPerm n r₀ i) (cyclicShiftPerm n c₀ j)))) =
        (cyclicSquare n).entry (cyclicShiftPerm n r₀ i) (cyclicShiftPerm n c₀ j) := by
      change ((cyclicShiftPerm n r₀ * cyclicShiftPerm n c₀) *
          ((cyclicShiftPerm n r₀).symm * (cyclicShiftPerm n c₀).symm)) _ = _
      rw [hcomm]
      simp [mul_assoc]
    rw [hcancel]
    apply Fin.ext
    change (((i.val + r₀.val) % n) + ((j.val + c₀.val) % n)) % n =
      (((((i.val + j.val) % n) + c₀.val) % n) + r₀.val) % n
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod,
      Nat.add_assoc ((i.val + j.val) % n), Nat.mod_add_mod]
    congr 1; omega
  exact (cyclicShiftPerm n c₀).injective ((cyclicShiftPerm n r₀).injective hstep)

theorem hammingDist_translateCyclic_cyclicSquare {n : ℕ} (L : LatinSquare n) (r₀ c₀ : Fin n) :
    LatinSquare.hammingDist (translateCyclic L r₀ c₀) (cyclicSquare n) =
      LatinSquare.hammingDist L (cyclicSquare n) := by
  have hfix : (cyclicSquare n) = translateCyclic (cyclicSquare n) r₀ c₀ :=
    (translateCyclic_cyclicSquare r₀ c₀).symm
  unfold LatinSquare.hammingDist
  let shR := cyclicShiftPerm n r₀
  let shC := cyclicShiftPerm n c₀
  let shS := (cyclicShiftPerm n r₀).symm * (cyclicShiftPerm n c₀).symm
  refine Finset.card_bij (fun p _ => (shR p.1, shC p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [hfix] at hp
    dsimp only [translateCyclic, LatinSquare.ofInjective] at hp
    exact fun h => hp (congrArg shS h)
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (shR.injective (congrArg Prod.fst heq)) (shC.injective (congrArg Prod.snd heq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(shR.symm q.1, shC.symm q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfix]
    dsimp only [translateCyclic, LatinSquare.ofInjective, shR, shC]
    simp only [Equiv.apply_symm_apply]
    exact fun h => hq (shS.injective h)

theorem translateCyclic_isReduced {n : ℕ} [NeZero n] (L : LatinSquare n) (r₀ c₀ : Fin n)
    (hrow : ∀ c : Fin n, L.entry r₀ c = (cyclicSquare n).entry r₀ c)
    (hcol : ∀ r : Fin n, L.entry r c₀ = (cyclicSquare n).entry r c₀) :
    (translateCyclic L r₀ c₀).IsReduced := by
  have hsh0 : ∀ s : Fin n, cyclicShiftPerm n s 0 = s := by
    intro s; apply Fin.ext; change (0 + s.val) % n = s.val; rw [Nat.zero_add, Nat.mod_eq_of_lt s.isLt]
  constructor
  · intro c
    have h1 : (translateCyclic L r₀ c₀).entry 0 c =
        (translateCyclic (cyclicSquare n) r₀ c₀).entry 0 c := by
      dsimp only [translateCyclic, LatinSquare.ofInjective]
      rw [hsh0 r₀, hrow]
    rw [h1, translateCyclic_cyclicSquare]
    exact (cyclicSquare_isReduced n).1 c
  · intro r
    have h1 : (translateCyclic L r₀ c₀).entry r 0 =
        (translateCyclic (cyclicSquare n) r₀ c₀).entry r 0 := by
      dsimp only [translateCyclic, LatinSquare.ofInjective]
      rw [hsh0 c₀, hcol]
    rw [h1, translateCyclic_cyclicSquare]
    exact (cyclicSquare_isReduced n).2 r

/-- **Unconditional Unreduced-to-Reduced Reduction for $d < 2n$:**
Any order-$n$ Latin square ($n \ge 1$) with $|L \triangle \mathbb{Z}_n| < 2n$ translates via a
$\mathbb{Z}_n \times \mathbb{Z}_n$ isotopism to a *reduced* Latin square at identical Hamming
distance from $\mathbb{Z}_n$. -/
theorem unreduced_to_reduced_of_hamming_lt_two_mul {n : ℕ} [NeZero n] (L : LatinSquare n)
    (hdist : LatinSquare.hammingDist L (cyclicSquare n) < 2 * n) :
    ∃ Lred : LatinSquare n, Lred.IsReduced ∧
      LatinSquare.hammingDist Lred (cyclicSquare n) = LatinSquare.hammingDist L (cyclicSquare n) := by
  have hdist' : LatinSquare.hammingDist (cyclicSquare n) L < 2 * n := by
    rw [LatinSquare.hammingDist_comm]; exact hdist
  obtain ⟨⟨r₀, hrow⟩, ⟨c₀, hcol⟩⟩ :=
    exists_unchanged_row_and_col_of_hamming_lt_two_mul (cyclicSquare n) L hdist'
  exact ⟨translateCyclic L r₀ c₀,
    translateCyclic_isReduced L r₀ c₀ hrow hcol,
    hammingDist_translateCyclic_cyclicSquare L r₀ c₀⟩

/-- Exact odd-order cell-pinned cofactor invariance under $\mathbb{Z}_n \times \mathbb{Z}_n$
translation isotopism: $S_{cs}^{(0, 0)}(\tilde{L}) = S_{cs}^{(r_0, c_0)}(L)$. -/
theorem cofactorCS_translateCyclic_eq {n : ℕ} [NeZero n] (hodd : Odd n)
    (L : LatinSquare n) (r₀ c₀ : Fin n) :
    cofactorCS (translateCyclic L r₀ c₀) 0 0 = cofactorCS L r₀ c₀ := by
  let shR := cyclicShiftPerm n r₀
  let shC := cyclicShiftPerm n c₀
  let shS := shR.symm * shC.symm
  have hshR0 : shR 0 = r₀ := by apply Fin.ext; change (0 + r₀.val) % n = r₀.val; rw [Nat.zero_add, Nat.mod_eq_of_lt r₀.isLt]
  have hshC0 : shC 0 = c₀ := by apply Fin.ext; change (0 + c₀.val) % n = c₀.val; rw [Nat.zero_add, Nat.mod_eq_of_lt c₀.isLt]
  have hsgnR : Equiv.Perm.sign shR = 1 := odd_cyclicShiftPerm_sign_one hodd r₀
  have hsgnC : Equiv.Perm.sign shC = 1 := odd_cyclicShiftPerm_sign_one hodd c₀
  have hsgnR_inv : Equiv.Perm.sign shR.symm = 1 := by
    change Equiv.Perm.sign shR⁻¹ = 1; rw [Equiv.Perm.sign_inv, hsgnR]
  have hsgnC_inv : Equiv.Perm.sign shC.symm = 1 := by
    change Equiv.Perm.sign shC⁻¹ = 1; rw [Equiv.Perm.sign_inv, hsgnC]
  have hsgnS : Equiv.Perm.sign shS = 1 := by
    dsimp only [shS]; rw [map_mul, hsgnR_inv, hsgnC_inv, one_mul]
  have hsgnS_inv : Equiv.Perm.sign shS.symm = 1 := by
    change Equiv.Perm.sign shS⁻¹ = 1; rw [Equiv.Perm.sign_inv, hsgnS]
  unfold cofactorCS
  refine Finset.sum_bij (fun τ _ => shC * τ * shR.symm) ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, mem_transversalFinset] at hτ ⊢
    have htr : IsTransversal L (shC * τ * shR.symm) := by
      rw [isTransversal_iff_injective]
      intro r₁ r₂ heq
      have heq' : shS (L.entry (shR (shR.symm r₁)) (shC (τ (shR.symm r₁)))) =
          shS (L.entry (shR (shR.symm r₂)) (shC (τ (shR.symm r₂)))) := by
        simpa [Equiv.Perm.mul_apply] using congrArg shS heq
      have hsub := hτ.1.1 heq'
      exact shR.symm.injective hsub
    refine ⟨htr, ?_⟩
    change shC (τ (shR.symm r₀)) = c₀
    have h0 : shR.symm r₀ = 0 := by apply shR.injective; rw [Equiv.apply_symm_apply, hshR0]
    rw [h0, hτ.2, hshC0]
  · intro τ₁ _ τ₂ _ heq
    exact mul_left_cancel (mul_right_cancel heq)
  · intro σ hσ
    simp only [Finset.mem_filter, mem_transversalFinset] at hσ
    refine ⟨shC.symm * σ * shR, ?_, by ext x; simp [Equiv.Perm.mul_apply]⟩
    simp only [Finset.mem_filter, mem_transversalFinset]
    have htr : IsTransversal (translateCyclic L r₀ c₀) (shC.symm * σ * shR) := by
      rw [isTransversal_iff_injective]
      intro i₁ i₂ heq
      dsimp only [translateCyclic, LatinSquare.ofInjective, shR, shC, shS] at heq
      have h1 := shS.injective heq
      simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h1
      exact shR.injective (hσ.1.1 h1)
    refine ⟨htr, ?_⟩
    change shC.symm (σ (shR 0)) = 0
    rw [hshR0, hσ.2]
    apply shC.injective
    rw [Equiv.apply_symm_apply, hshC0]
  · intro τ hτ
    simp only [Finset.mem_filter, mem_transversalFinset] at hτ
    have htr1 := hτ.1
    have htr2 : IsTransversal L (shC * τ * shR.symm) := by
      rw [isTransversal_iff_injective]
      intro r₁ r₂ heq
      have heq' : shS (L.entry (shR (shR.symm r₁)) (shC (τ (shR.symm r₁)))) =
          shS (L.entry (shR (shR.symm r₂)) (shC (τ (shR.symm r₂)))) := by
        simpa [Equiv.Perm.mul_apply] using congrArg shS heq
      exact shR.symm.injective (htr1.1 heq')
    have hsym_eq : htr2.symPerm = shS.symm * htr1.symPerm * shR.symm := by
      ext r
      have h1 : shS (htr2.symPerm r) = shS ((shS.symm * htr1.symPerm * shR.symm) r) := by
        change shS (L.entry r (shC (τ (shR.symm r)))) =
          shS (shS.symm (shS (L.entry (shR (shR.symm r)) (shC (τ (shR.symm r))))))
        simp
      exact congrArg Fin.val (shS.injective h1)
    simp only [symSign, htr1, htr2, ↓reduceDIte, hsym_eq, map_mul,
      hsgnR_inv, hsgnC, hsgnS_inv, one_mul, mul_one]

/-! ## Pure-Kernel Verified Trade-Propagation Engine & Exact $\mathbb{Z}_5$ / $\mathbb{Z}_7$ Radii -/

/-- Generate all sublists of `l` of length `≤ b` that contain every element of `req ∩ l`. -/
def chooseColsContaining (req : List ℕ) : ℕ → List ℕ → List (List ℕ)
  | _, [] => [[]]
  | 0, x :: xs => if x ∈ req then [] else chooseColsContaining req 0 xs
  | b + 1, x :: xs =>
    if x ∈ req then
      (chooseColsContaining req b xs).map (x :: ·)
    else
      chooseColsContaining req (b + 1) xs ++ (chooseColsContaining req b xs).map (x :: ·)

theorem mem_chooseColsContaining (req : List ℕ) :
    ∀ (b : ℕ) (l s : List ℕ),
      l.Nodup → s.Sublist l → s.length ≤ b → (∀ x ∈ l, x ∈ req → x ∈ s) →
      s ∈ chooseColsContaining req b l := by
  intro b l
  induction l generalizing b with
  | nil =>
    intro s _ hsub _ _
    rw [List.sublist_nil.mp hsub]
    cases b <;> simp [chooseColsContaining]
  | cons x xs ih =>
    intro s hnd hsub hlen hreq
    rw [List.nodup_cons] at hnd
    cases b with
    | zero =>
      have hs : s = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hs
      have hx_not : x ∉ req := fun h => by
        have := hreq x List.mem_cons_self h; simp at this
      simp only [chooseColsContaining, hx_not, ↓reduceIte]
      exact ih 0 [] hnd.2 (List.nil_sublist _) (Nat.zero_le _)
        (fun y hy hyr => hreq y (List.mem_cons_of_mem x hy) hyr)
    | succ b' =>
      simp only [chooseColsContaining]
      cases hsub with
      | cons _ hsub' =>
        have hx_not_s : x ∉ s := fun hxs => hnd.1 (hsub'.subset hxs)
        have hx_not : x ∉ req := fun hxr => hx_not_s (hreq x List.mem_cons_self hxr)
        simp only [hx_not, ↓reduceIte, List.mem_append]
        exact Or.inl (ih (b' + 1) s hnd.2 hsub' hlen
          (fun y hy hyr => hreq y (List.mem_cons_of_mem x hy) hyr))
      | cons_cons _ hsub' =>
        rename_i s'
        have hs'_len : s'.length ≤ b' := by simpa using hlen
        have hs'_req : ∀ y ∈ xs, y ∈ req → y ∈ s' := by
          intro y hy hyr
          have hy_in := hreq y (List.mem_cons_of_mem x hy) hyr
          rcases List.mem_cons.mp hy_in with rfl | hy'
          · exact (hnd.1 hy).elim
          · exact hy'
        have hmem := ih b' s' hnd.2 hsub' hs'_len hs'_req
        split_ifs
        · exact List.mem_map.mpr ⟨s', hmem, rfl⟩
        · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨s', hmem, rfl⟩))

/-- Assign differing symbols to column list `cs` in row `r` with column-consistency pruning
against earlier trade triples `placed`. -/
def assignRow (p r : ℕ) (placed : List (ℕ × ℕ × ℕ)) :
    List ℕ → List ℕ → List (List (ℕ × ℕ × ℕ))
  | [], _ => [[]]
  | c :: cs, remSyms =>
    let orig := (r + c) % p
    remSyms.flatMap fun s =>
      if s == orig then []
      else if placed.any (fun t => t.2.1 == c && t.2.2 == s) then []
      else
        let r2 := (s + p - c) % p
        if r2 == 0 then []
        else if r2 < r && !(placed.any (fun t => t.1 == r2 && t.2.1 == c)) then []
        else (assignRow p r placed cs (remSyms.erase s)).map ((r, c, s) :: ·)

/-- Structural row-by-row trade-propagation search for reduced Latin squares of order `p`
at Hamming distance `0 < d ≤ maxD` from `cyclicSquare p`. -/
def tradeSearchAux (p : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → List (List (ℕ × ℕ × ℕ))
  | 0, _, _, placed => if placed.isEmpty then [] else [placed]
  | remRows + 1, r, remBudget, placed =>
    let futureGe := (placed.filter (fun t => decide (r ≤ (t.2.2 + p - t.2.1) % p))).length
    if remBudget < futureGe then []
    else
      let futureGt := (placed.filter (fun t => decide (r < (t.2.2 + p - t.2.1) % p))).length
      let rowBudget := remBudget - futureGt
      let colsAll := List.range' 1 (p - 1)
      let reqCols := colsAll.filter (fun c =>
        placed.any (fun t => t.2.1 == c && t.2.2 == (r + c) % p))
      let colChoices := (chooseColsContaining reqCols rowBudget colsAll).filter
        (fun cs => cs.isEmpty || decide (2 ≤ cs.length))
      colChoices.flatMap fun cs =>
        let syms := cs.map (fun c => (r + c) % p)
        (assignRow p r placed cs syms).flatMap fun rowTr =>
          tradeSearchAux p remRows (r + 1) (remBudget - cs.length) (placed ++ rowTr)

/-- Enumerate all canonical trades of reduced order-`p` Latin squares within `0 < d ≤ maxD`
of `cyclicSquare p`. -/
def enumReducedTrades (p maxD : ℕ) : List (List (ℕ × ℕ × ℕ)) :=
  tradeSearchAux p (p - 1) 1 maxD []

/-- Reconstruct a `p × p` entry from a trade triple list over `cyclicSquare p`. -/
def applyTradeEntry (p : ℕ) (tr : List (ℕ × ℕ × ℕ)) (r c : ℕ) : ℕ :=
  match tr.find? (fun t => t.1 == r && t.2.1 == c) with
  | some (_, _, s) => s
  | none => (r + c) % p

/-- Reconstruct the full `p × p` grid `List (List ℕ)` from a trade triple list over `cyclicSquare p`. -/
def applyTrade (p : ℕ) (tr : List (ℕ × ℕ × ℕ)) : List (List ℕ) :=
  (List.range p).map fun r => (List.range p).map fun c => applyTradeEntry p tr r c

/-- Canonical list of differing columns in row `r` (`1 ≤ c < p`) of `L` relative to `cyclicSquare p`. -/
def rowDiffCols {p : ℕ} (L : LatinSquare p) (r : ℕ) : List ℕ :=
  (List.range' 1 (p - 1)).filter fun c =>
    if h : r < p ∧ c < p then
      decide ((L.entry ⟨r, h.1⟩ ⟨c, h.2⟩).val ≠ (r + c) % p)
    else false

/-- Canonical list of trade triples `(r, c, L(r, c))` in row `r`. -/
def rowTrade {p : ℕ} (L : LatinSquare p) (r : ℕ) : List (ℕ × ℕ × ℕ) :=
  (rowDiffCols L r).map fun c =>
    if h : r < p ∧ c < p then (r, c, (L.entry ⟨r, h.1⟩ ⟨c, h.2⟩).val) else (r, c, 0)

/-- Canonical trade triples accumulated across rows `1, ..., r - 1`. -/
def prefixTrade {p : ℕ} (L : LatinSquare p) (r : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range' 1 (r - 1)).flatMap (rowTrade L)

/-- Full canonical trade list across rows `1, ..., p - 1`. -/
def fullTrade {p : ℕ} (L : LatinSquare p) : List (ℕ × ℕ × ℕ) :=
  prefixTrade L p

private theorem mem_rowDiffCols_iff {p : ℕ} (L : LatinSquare p) {r c : ℕ} (hr : r < p) :
    c ∈ rowDiffCols L r ↔
      ∃ hc : c < p, 1 ≤ c ∧ (L.entry ⟨r, hr⟩ ⟨c, hc⟩).val ≠ (r + c) % p := by
  unfold rowDiffCols
  rw [List.mem_filter, List.mem_range'_1]
  constructor
  · rintro ⟨⟨hc1, hclt⟩, hcond⟩
    have hc : c < p := by omega
    refine ⟨hc, hc1, ?_⟩
    simp only [hr, hc, and_self, ↓reduceDIte, decide_eq_true_eq] at hcond
    exact hcond
  · rintro ⟨hc, hc1, hne⟩
    refine ⟨⟨hc1, by omega⟩, ?_⟩
    simp only [hr, hc, and_self, ↓reduceDIte, decide_eq_true_eq]
    exact hne

private theorem mem_prefixTrade_iff {p : ℕ} (L : LatinSquare p) {R : ℕ} (hR : R ≤ p)
    (t : ℕ × ℕ × ℕ) :
    t ∈ prefixTrade L R ↔
      ∃ (hr : t.1 < p) (hc : t.2.1 < p),
        1 ≤ t.1 ∧ t.1 < R ∧ 1 ≤ t.2.1 ∧
        (L.entry ⟨t.1, hr⟩ ⟨t.2.1, hc⟩).val ≠ (t.1 + t.2.1) % p ∧
        t.2.2 = (L.entry ⟨t.1, hr⟩ ⟨t.2.1, hc⟩).val := by
  unfold prefixTrade rowTrade
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr_mem, ht_mem⟩
    rw [List.mem_range'_1] at hr_mem
    have hrp : r < p := by omega
    rw [List.mem_map] at ht_mem
    rcases ht_mem with ⟨c, hc_mem, rfl⟩
    rcases (mem_rowDiffCols_iff L hrp).mp hc_mem with ⟨hcp, hc1, hne⟩
    rw [dite_eq_left ⟨hrp, hcp⟩]
    exact ⟨hrp, hcp, hr_mem.1, by omega, hc1, hne, rfl⟩
  · rintro ⟨hrp, hcp, hr1, hrR, hc1, hne, hs⟩
    refine ⟨t.1, List.mem_range'_1.mpr ⟨hr1, by omega⟩, ?_⟩
    rw [List.mem_map]
    refine ⟨t.2.1, (mem_rowDiffCols_iff L hrp).mpr ⟨hcp, hc1, hne⟩, ?_⟩
    rw [dite_eq_left ⟨hrp, hcp⟩]
    rcases t with ⟨tr, tc, ts⟩
    simp only at hs ⊢
    exact congrArg (fun x => (tr, tc, x)) hs.symm

private theorem prefixTrade_succ {p : ℕ} (L : LatinSquare p) {r : ℕ} (hr1 : 1 ≤ r) :
    prefixTrade L (r + 1) = prefixTrade L r ++ rowTrade L r := by
  unfold prefixTrade
  have hlen : r + 1 - 1 = (r - 1) + 1 := by omega
  rw [hlen, List.range'_concat]
  have h1 : 1 + 1 * (r - 1) = r := by omega
  rw [h1, List.flatMap_append, List.flatMap_singleton]

private theorem prefixTrade_nodup {p : ℕ} (L : LatinSquare p) (R : ℕ) :
    (prefixTrade L R).Nodup := by
  unfold prefixTrade
  rw [List.nodup_flatMap]
  constructor
  · intro r _
    unfold rowTrade
    have hnd : (rowDiffCols L r).Nodup := (List.nodup_range' (s := 1) (n := p - 1)).filter _
    refine hnd.map_on ?_
    intro c₁ _ c₂ _ heq
    split_ifs at heq <;> exact (Prod.mk.inj (Prod.mk.inj heq).2).1
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range' (s := 1) (n := R - 1))
    intro r₁ r₂ _ _ hne t h1 h2
    unfold rowTrade at h1 h2
    rw [List.mem_map] at h1 h2
    rcases h1 with ⟨c₁, _, rfl⟩
    rcases h2 with ⟨c₂, _, heq⟩
    have hf : (if h : r₁ < p ∧ c₁ < p then (r₁, c₁, (L.entry ⟨r₁, h.1⟩ ⟨c₁, h.2⟩).val) else (r₁, c₁, 0)).1 = r₁ := by
      split_ifs <;> rfl
    have hf2 : (if h : r₂ < p ∧ c₂ < p then (r₂, c₂, (L.entry ⟨r₂, h.1⟩ ⟨c₂, h.2⟩).val) else (r₂, c₂, 0)).1 = r₂ := by
      split_ifs <;> rfl
    have hreq := congrArg Prod.fst heq
    rw [hf, hf2] at hreq
    exact hne hreq.symm

private theorem prefixTrade_length_eq_card {p : ℕ} (L : LatinSquare p) {R : ℕ} (hR : R ≤ p) :
    (prefixTrade L R).length =
      ((Finset.univ : Finset (Fin p × Fin p)).filter (fun q =>
        1 ≤ q.1.val ∧ q.1.val < R ∧ 1 ≤ q.2.val ∧
        L.entry q.1 q.2 ≠ (cyclicSquare p).entry q.1 q.2)).card := by
  rw [← List.toFinset_card_of_nodup (prefixTrade_nodup L R)]
  refine Finset.card_bij
    (fun t ht =>
      let ht' := (mem_prefixTrade_iff L hR t).mp (List.mem_toFinset.mp ht)
      (⟨t.1, ht'.1⟩, ⟨t.2.1, ht'.2.1⟩)) ?_ ?_ ?_
  · intro t ht
    have ht' := (mem_prefixTrade_iff L hR t).mp (List.mem_toFinset.mp ht)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨ht'.2.2.1, ht'.2.2.2.1, ht'.2.2.2.2.1, ?_⟩
    intro heq
    exact ht'.2.2.2.2.2.1 (by simpa [cyclicSquare_entry_val] using congrArg Fin.val heq)
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 := (mem_prefixTrade_iff L hR t₁).mp (List.mem_toFinset.mp ht₁)
    have h2 := (mem_prefixTrade_iff L hR t₂).mp (List.mem_toFinset.mp ht₂)
    have hr : t₁.1 = t₂.1 := by simpa using congrArg (fun q : Fin p × Fin p => q.1.val) heq
    have hc : t₁.2.1 = t₂.2.1 := by simpa using congrArg (fun q : Fin p × Fin p => q.2.val) heq
    rcases t₁ with ⟨r₁, c₁, s₁⟩
    rcases t₂ with ⟨r₂, c₂, s₂⟩
    simp only at hr hc h1 h2
    subst hr; subst hc
    have hs : s₁ = s₂ := h1.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.symm
    subst hs
    rfl
  · intro ⟨r, c⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(r.val, c.val, (L.entry r c).val), ?_, rfl⟩
    rw [List.mem_toFinset, mem_prefixTrade_iff L hR]
    refine ⟨r.isLt, c.isLt, hq.1, hq.2.1, hq.2.2.1, ?_, rfl⟩
    intro hv
    exact hq.2.2.2 (Fin.ext (by simpa [cyclicSquare_entry_val] using hv))

private theorem fullTrade_length_eq_hammingDist {p : ℕ} [NeZero p] (L : LatinSquare p)
    (hred : L.IsReduced) :
    (fullTrade L).length = LatinSquare.hammingDist L (cyclicSquare p) := by
  unfold fullTrade LatinSquare.hammingDist
  rw [prefixTrade_length_eq_card L le_rfl]
  congr 1
  ext ⟨r, c⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact h.2.2.2
  · intro hne
    refine ⟨?_, r.isLt, ?_, hne⟩
    · by_contra h0
      have hr0 : r = 0 := Fin.ext (by change r.val = 0; omega)
      subst hr0
      exact hne ((hred.1 c).trans ((cyclicSquare_isReduced p).1 c).symm)
    · by_contra h0
      have hc0 : c = 0 := Fin.ext (by change c.val = 0; omega)
      subst hc0
      exact hne ((hred.2 r).trans ((cyclicSquare_isReduced p).2 r).symm)

private theorem rowTrade_length_eq_rowDiffs {p : ℕ} [NeZero p] (L : LatinSquare p)
    (hred : L.IsReduced) {r : ℕ} (hr : r < p) :
    (rowTrade L r).length =
      ((Finset.univ : Finset (Fin p)).filter
        (fun c => L.entry ⟨r, hr⟩ c ≠ (cyclicSquare p).entry ⟨r, hr⟩ c)).card := by
  unfold rowTrade
  rw [List.length_map]
  have hnd : (rowDiffCols L r).Nodup := (List.nodup_range' (s := 1) (n := p - 1)).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun c hc => ⟨c, ((mem_rowDiffCols_iff L hr).mp (List.mem_toFinset.mp hc)).1⟩) ?_ ?_ ?_
  · intro c hc
    have hc' := (mem_rowDiffCols_iff L hr).mp (List.mem_toFinset.mp hc)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq
    exact hc'.2.2 (by simpa [cyclicSquare_entry_val] using congrArg Fin.val heq)
  · intro c₁ _ c₂ _ heq
    exact by simpa using congrArg Fin.val heq
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hc1 : 1 ≤ c.val := by
      by_contra h0
      have hc0 : c = 0 := Fin.ext (by change c.val = 0; omega)
      subst hc0
      exact hc ((hred.2 ⟨r, hr⟩).trans ((cyclicSquare_isReduced p).2 ⟨r, hr⟩).symm)
    refine ⟨c.val, ?_, rfl⟩
    rw [List.mem_toFinset, mem_rowDiffCols_iff L hr]
    refine ⟨c.isLt, hc1, fun hv => hc (Fin.ext (by simpa [cyclicSquare_entry_val] using hv))⟩

/-- Completeness of `assignRow`: the true row trade `rowTrade L r` is always generated. -/
private theorem mem_assignRow_of_reduced {p : ℕ} [NeZero p] (L : LatinSquare p)
    (hred : L.IsReduced) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r < p) :
    rowTrade L r ∈ assignRow p r (prefixTrade L r) (rowDiffCols L r)
      ((rowDiffCols L r).map (fun c => (r + c) % p)) := by
  have hsub_gen : ∀ (cs remSyms : List ℕ),
      cs.Nodup →
      (∀ c ∈ cs, c ∈ rowDiffCols L r) →
      (∀ c ∈ cs, ∀ hc : c < p, (L.entry ⟨r, hrp⟩ ⟨c, hc⟩).val ∈ remSyms) →
      (cs.map fun c => if h : r < p ∧ c < p then (r, c, (L.entry ⟨r, h.1⟩ ⟨c, h.2⟩).val) else (r, c, 0)) ∈
        assignRow p r (prefixTrade L r) cs remSyms := by
    intro cs
    induction cs with
    | nil =>
      intro remSyms _ _ _
      simp [assignRow]
    | cons c₀ cs' ih =>
      intro remSyms hnd hmem hrem
      rw [List.nodup_cons] at hnd
      have hc₀_info := (mem_rowDiffCols_iff L hrp).mp (hmem c₀ List.mem_cons_self)
      rcases hc₀_info with ⟨hc₀_lt, hc₀_1, hc₀_ne⟩
      let s₀ := (L.entry ⟨r, hrp⟩ ⟨c₀, hc₀_lt⟩).val
      have hs₀_lt : s₀ < p := (L.entry ⟨r, hrp⟩ ⟨c₀, hc₀_lt⟩).isLt
      have hs₀_mem : s₀ ∈ remSyms := hrem c₀ List.mem_cons_self hc₀_lt
      simp only [List.map_cons, assignRow, List.mem_flatMap]
      refine ⟨s₀, hs₀_mem, ?_⟩
      -- 1. s₀ ≠ (r + c₀) % p
      have h1 : (s₀ == (r + c₀) % p) = false := beq_false_of_ne hc₀_ne
      -- 2. s₀ not already placed in col c₀ in rows < r
      have h2 : (prefixTrade L r).any (fun t => t.2.1 == c₀ && t.2.2 == s₀) = false := by
        rw [List.any_eq_false]
        intro t ht
        have ht' := (mem_prefixTrade_iff L (le_of_lt hrp) t).mp ht
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro htc hts
        rcases t with ⟨tr, tc, ts⟩
        simp only at htc hts ht'
        subst htc
        have hcol := L.col_injective ⟨tc, hc₀_lt⟩ (Fin.ext (ht'.2.2.2.2.2.2.symm.trans hts))
        have hreq : tr = r := congrArg Fin.val hcol
        omega
      -- 3. r2 = (s₀ + p - c₀) % p satisfies r2 ≠ 0 and (r2 < r → (r2, c₀) ∈ prefixTrade L r)
      let r2 := (s₀ + p - c₀) % p
      have hr2_lt : r2 < p := Nat.mod_lt _ (NeZero.pos p)
      have hr2_sum : (r2 + c₀) % p = s₀ := by
        dsimp only [r2]
        rw [Nat.mod_add_mod]
        have h1' : s₀ + p - c₀ + c₀ = s₀ + p := by omega
        rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt hs₀_lt]
      have h3 : (r2 == 0) = false := by
        refine beq_false_of_ne (fun hr20 => ?_)
        have hs_eq_c : s₀ = c₀ := by
          have := hr2_sum
          rw [hr20, Nat.zero_add, Nat.mod_eq_of_lt hc₀_lt] at this
          exact this.symm
        have hcol := L.col_injective ⟨c₀, hc₀_lt⟩ (Fin.ext (by
          change (L.entry ⟨r, hrp⟩ ⟨c₀, hc₀_lt⟩).val = (L.entry 0 ⟨c₀, hc₀_lt⟩).val
          rw [hred.1 ⟨c₀, hc₀_lt⟩]
          exact hs_eq_c))
        have hr0 : r = 0 := congrArg Fin.val hcol
        omega
      have h4 : (decide (r2 < r) && !((prefixTrade L r).any (fun t => t.1 == r2 && t.2.1 == c₀))) = false := by
        by_cases hr2r : r2 < r
        · have hany : (prefixTrade L r).any (fun t => t.1 == r2 && t.2.1 == c₀) = true := by
            rw [List.any_eq_true]
            refine ⟨(r2, c₀, (L.entry ⟨r2, hr2_lt⟩ ⟨c₀, hc₀_lt⟩).val), ?_, by simp⟩
            rw [mem_prefixTrade_iff L (le_of_lt hrp)]
            have hr2_ne0 : r2 ≠ 0 := by
              intro h0; rw [h0] at h3; simp at h3
            refine ⟨hr2_lt, hc₀_lt, by omega, hr2r, hc₀_1, ?_, rfl⟩
            intro heq
            rw [hr2_sum] at heq
            have hcol := L.col_injective ⟨c₀, hc₀_lt⟩ (Fin.ext heq)
            have hreq : r2 = r := congrArg Fin.val hcol
            omega
          simp [hr2r, hany]
        · simp [hr2r]
      dsimp only [r2] at h3 h4
      rw [dite_eq_left ⟨hrp, hc₀_lt⟩]
      simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, List.mem_map]
      refine ⟨cs'.map (fun c => if h : r < p ∧ c < p then (r, c, (L.entry ⟨r, h.1⟩ ⟨c, h.2⟩).val) else (r, c, 0)),
        ?_, rfl⟩
      refine ih (remSyms.erase s₀) hnd.2 (fun c hc => hmem c (List.mem_cons_of_mem c₀ hc)) ?_
      intro c hc hc_lt
      have hc_ne : c ≠ c₀ := fun heq => hnd.1 (heq ▸ hc)
      have hs_ne : (L.entry ⟨r, hrp⟩ ⟨c, hc_lt⟩).val ≠ s₀ := fun heq =>
        hc_ne (congrArg Fin.val (L.row_injective ⟨r, hrp⟩ (Fin.ext heq)))
      exact (List.mem_erase_of_ne hs_ne).mpr (hrem c (List.mem_cons_of_mem c₀ hc) hc_lt)
  -- Verify `remSyms = (rowDiffCols L r).map (fun c => (r + c) % p)` contains every `(L.entry r c).val`.
  unfold rowTrade
  refine hsub_gen (rowDiffCols L r) ((rowDiffCols L r).map (fun c => (r + c) % p))
    ((List.nodup_range' (s := 1) (n := p - 1)).filter _) (fun _ h => h) ?_
  intro c hc hc_lt
  have hc_info := (mem_rowDiffCols_iff L hrp).mp hc
  let s := (L.entry ⟨r, hrp⟩ ⟨c, hc_lt⟩).val
  have hs_lt : s < p := (L.entry ⟨r, hrp⟩ ⟨c, hc_lt⟩).isLt
  let c' := (s + p - r) % p
  have hc'_lt : c' < p := Nat.mod_lt _ (NeZero.pos p)
  have hsum : (r + c') % p = s := by
    dsimp only [c']
    rw [Nat.add_mod_mod]
    have h1' : r + (s + p - r) = s + p := by omega
    rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
  rw [List.mem_map]
  refine ⟨c', ?_, hsum⟩
  rw [mem_rowDiffCols_iff L hrp]
  have hc'_ne_c : c' ≠ c := by
    intro heq
    rw [heq] at hsum
    exact hc_info.2.2 hsum.symm
  have hc'_1 : 1 ≤ c' := by
    by_contra h0
    have hc'0 : c' = 0 := by omega
    have hs_r : s = r := by
      rw [hc'0, Nat.add_zero, Nat.mod_eq_of_lt hrp] at hsum
      exact hsum.symm
    have hrow := L.row_injective ⟨r, hrp⟩
      (show L.entry ⟨r, hrp⟩ ⟨c, hc_lt⟩ = L.entry ⟨r, hrp⟩ 0 from
        Fin.ext (by rw [hred.2 ⟨r, hrp⟩]; exact hs_r))
    have hc0 : c = 0 := congrArg Fin.val hrow
    omega
  refine ⟨hc'_lt, hc'_1, ?_⟩
  intro heq
  rw [hsum] at heq
  have hrow := L.row_injective ⟨r, hrp⟩ (Fin.ext heq)
  exact hc'_ne_c (congrArg Fin.val hrow)

/-- **Master Completeness Theorem for `enumReducedTrades`:**
Every reduced Latin square `L` of order `p ≥ 1` with `0 < hammingDist L (cyclicSquare p) ≤ maxD`
has its canonical trade `fullTrade L` enumerated by `enumReducedTrades p maxD`. -/
theorem fullTrade_mem_enumReducedTrades {p maxD : ℕ} [NeZero p] (L : LatinSquare p)
    (hred : L.IsReduced)
    (hpos : 0 < LatinSquare.hammingDist L (cyclicSquare p))
    (hle : LatinSquare.hammingDist L (cyclicSquare p) ≤ maxD) :
    fullTrade L ∈ enumReducedTrades p maxD := by
  -- Induction on `remRows` with invariant `r + remRows = p` and `1 ≤ r`.
  have haux : ∀ (remRows r : ℕ), 1 ≤ r → r + remRows = p →
      fullTrade L ∈ tradeSearchAux p remRows r (maxD - (prefixTrade L r).length) (prefixTrade L r) := by
    intro remRows
    induction remRows with
    | zero =>
      intro r _ hsum
      have hrp : r = p := by omega
      rw [hrp]
      simp only [tradeSearchAux]
      have hne : (prefixTrade L p).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]
        have hlen : 0 < (fullTrade L).length := by rw [fullTrade_length_eq_hammingDist L hred]; exact hpos
        cases hft : fullTrade L with
        | nil => simp [hft] at hlen
        | cons x xs => exact ⟨x, by change x ∈ fullTrade L; rw [hft]; simp⟩
      simp [hne, fullTrade]
    | succ k ih =>
      intro r hr1 hsum
      have hrp : r < p := by omega
      -- Bound future forced cells against suffix Hamming diffs in rows ≥ R:
      have hfuture_bound : ∀ R : ℕ, r ≤ R → R ≤ p →
          ((prefixTrade L r).filter (fun t => decide (R ≤ (t.2.2 + p - t.2.1) % p))).length ≤
            ((Finset.univ : Finset (Fin p × Fin p)).filter (fun q =>
              R ≤ q.1.val ∧ 1 ≤ q.2.val ∧
              L.entry q.1 q.2 ≠ (cyclicSquare p).entry q.1 q.2)).card := by
        intro R hR_ge hR_le
        let F := ((prefixTrade L r).filter (fun t => decide (R ≤ (t.2.2 + p - t.2.1) % p))).toFinset
        have hnd : ((prefixTrade L r).filter (fun t => decide (R ≤ (t.2.2 + p - t.2.1) % p))).Nodup :=
          (prefixTrade_nodup L r).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_le_card_of_injOn
          (fun t : ℕ × ℕ × ℕ =>
            (⟨(t.2.2 + p - t.2.1) % p, Nat.mod_lt _ (NeZero.pos p)⟩,
             ⟨t.2.1 % p, Nat.mod_lt _ (NeZero.pos p)⟩)) ?_ ?_
        · intro t ht
          rw [Finset.mem_coe] at ht ⊢
          have hmf := List.mem_filter.mp (List.mem_toFinset.mp ht)
          have ht' := (mem_prefixTrade_iff L (le_of_lt hrp) t).mp hmf.1
          have hR_cond : R ≤ (t.2.2 + p - t.2.1) % p := of_decide_eq_true hmf.2
          have htc_mod : t.2.1 % p = t.2.1 := Nat.mod_eq_of_lt ht'.2.1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, htc_mod]
          refine ⟨hR_cond, ht'.2.2.2.2.1, ?_⟩
          intro heq
          have hv : (L.entry ⟨(t.2.2 + p - t.2.1) % p, Nat.mod_lt _ (NeZero.pos p)⟩ ⟨t.2.1, ht'.2.1⟩).val =
              ((t.2.2 + p - t.2.1) % p + t.2.1) % p := by
            have := congrArg Fin.val heq
            simpa [cyclicSquare_entry_val, htc_mod] using this
          have hs_lt : t.2.2 < p := by
            rw [ht'.2.2.2.2.2.2]; exact (L.entry ⟨t.1, ht'.1⟩ ⟨t.2.1, ht'.2.1⟩).isLt
          have hsum_eq : ((t.2.2 + p - t.2.1) % p + t.2.1) % p = t.2.2 := by
            rw [Nat.mod_add_mod]
            have h1' : t.2.2 + p - t.2.1 + t.2.1 = t.2.2 + p := by
              have := ht'.2.1; omega
            rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
          have hv' : L.entry ⟨(t.2.2 + p - t.2.1) % p, Nat.mod_lt _ (NeZero.pos p)⟩ ⟨t.2.1, ht'.2.1⟩ =
              L.entry ⟨t.1, ht'.1⟩ ⟨t.2.1, ht'.2.1⟩ :=
            Fin.ext (by rw [hv, hsum_eq, ht'.2.2.2.2.2.2])
          have hcol := L.col_injective ⟨t.2.1, ht'.2.1⟩ hv'
          have hreq : (t.2.2 + p - t.2.1) % p = t.1 := congrArg Fin.val hcol
          have ht1_lt : t.1 < r := ht'.2.2.2.1
          omega
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_coe] at ht₁ ht₂
          have h1 := (mem_prefixTrade_iff L (le_of_lt hrp) t₁).mp
            (List.mem_filter.mp (List.mem_toFinset.mp ht₁)).1
          have h2 := (mem_prefixTrade_iff L (le_of_lt hrp) t₂).mp
            (List.mem_filter.mp (List.mem_toFinset.mp ht₂)).1
          have hc : t₁.2.1 = t₂.2.1 := by
            have hm : t₁.2.1 % p = t₂.2.1 % p := by simpa using congrArg (fun q : Fin p × Fin p => q.2.val) heq
            rw [Nat.mod_eq_of_lt h1.2.1, Nat.mod_eq_of_lt h2.2.1] at hm
            exact hm
          have hr2_eq : (t₁.2.2 + p - t₁.2.1) % p = (t₂.2.2 + p - t₂.2.1) % p := by
            simpa using congrArg (fun q : Fin p × Fin p => q.1.val) heq
          have hs1_lt : t₁.2.2 < p := by rw [h1.2.2.2.2.2.2]; exact (L.entry _ _).isLt
          have hs2_lt : t₂.2.2 < p := by rw [h2.2.2.2.2.2.2]; exact (L.entry _ _).isLt
          have hs : t₁.2.2 = t₂.2.2 := by
            have h1' : ((t₁.2.2 + p - t₁.2.1) % p + t₁.2.1) % p = t₁.2.2 := by
              rw [Nat.mod_add_mod]
              have : t₁.2.2 + p - t₁.2.1 + t₁.2.1 = t₁.2.2 + p := by have := h1.2.1; omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs1_lt]
            have h2' : ((t₂.2.2 + p - t₂.2.1) % p + t₂.2.1) % p = t₂.2.2 := by
              rw [Nat.mod_add_mod]
              have : t₂.2.2 + p - t₂.2.1 + t₂.2.1 = t₂.2.2 + p := by have := h2.2.1; omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs2_lt]
            rw [← h1', ← h2', hr2_eq, hc]
          rcases t₁ with ⟨r₁, c₁, s₁⟩
          rcases t₂ with ⟨r₂, c₂, s₂⟩
          simp only at hc hs h1 h2
          subst hc; subst hs
          have hcol := L.col_injective ⟨c₁, h1.2.1⟩ (Fin.ext (h1.2.2.2.2.2.2.symm.trans h2.2.2.2.2.2.2))
          have hr_eq : r₁ = r₂ := congrArg Fin.val hcol
          subst hr_eq
          rfl
      -- Split total Hamming distance into prefix (< r), row r, and suffix (≥ r + 1).
      have hsplit_r : (prefixTrade L r).length +
          ((Finset.univ : Finset (Fin p × Fin p)).filter (fun q =>
            r ≤ q.1.val ∧ 1 ≤ q.2.val ∧
            L.entry q.1 q.2 ≠ (cyclicSquare p).entry q.1 q.2)).card =
          LatinSquare.hammingDist L (cyclicSquare p) := by
        rw [prefixTrade_length_eq_card L (le_of_lt hrp), ← fullTrade_length_eq_hammingDist L hred,
          fullTrade, prefixTrade_length_eq_card L le_rfl]
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext ⟨r', c'⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have hr'lt := r'.isLt
          constructor
          · rintro (h | h)
            · exact ⟨h.1, hr'lt, h.2.2.1, h.2.2.2⟩
            · exact ⟨by omega, hr'lt, h.2.1, h.2.2⟩
          · intro h
            by_cases hlt : r'.val < r
            · exact Or.inl ⟨h.1, hlt, h.2.2.1, h.2.2.2⟩
            · exact Or.inr ⟨by omega, h.2.2.1, h.2.2.2⟩
        · exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
      have hsplit_r1 : (prefixTrade L (r + 1)).length +
          ((Finset.univ : Finset (Fin p × Fin p)).filter (fun q =>
            r + 1 ≤ q.1.val ∧ 1 ≤ q.2.val ∧
            L.entry q.1 q.2 ≠ (cyclicSquare p).entry q.1 q.2)).card =
          LatinSquare.hammingDist L (cyclicSquare p) := by
        rw [prefixTrade_length_eq_card L (by omega), ← fullTrade_length_eq_hammingDist L hred,
          fullTrade, prefixTrade_length_eq_card L le_rfl]
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext ⟨r', c'⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have hr'lt := r'.isLt
          constructor
          · rintro (h | h)
            · exact ⟨h.1, hr'lt, h.2.2.1, h.2.2.2⟩
            · exact ⟨by omega, hr'lt, h.2.1, h.2.2⟩
          · intro h
            by_cases hlt : r'.val < r + 1
            · exact Or.inl ⟨h.1, hlt, h.2.2.1, h.2.2.2⟩
            · exact Or.inr ⟨by omega, h.2.2.1, h.2.2.2⟩
        · exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
      have hge_le : ((prefixTrade L r).filter (fun t => decide (r ≤ (t.2.2 + p - t.2.1) % p))).length ≤
          maxD - (prefixTrade L r).length := by
        have hb := hfuture_bound r le_rfl (le_of_lt hrp)
        omega
      have hnot_lt : ¬ (maxD - (prefixTrade L r).length <
          ((prefixTrade L r).filter (fun t => decide (r ≤ (t.2.2 + p - t.2.1) % p))).length) := by
        omega
      simp only [tradeSearchAux, hnot_lt, ↓reduceIte, List.mem_flatMap]
      have hgt_eq : ((prefixTrade L r).filter (fun t => decide (r < (t.2.2 + p - t.2.1) % p))).length =
          ((prefixTrade L r).filter (fun t => decide (r + 1 ≤ (t.2.2 + p - t.2.1) % p))).length :=
        rfl
      have hgt_le := hfuture_bound (r + 1) (by omega) (by omega)
      have hpre_len : (prefixTrade L (r + 1)).length = (prefixTrade L r).length + (rowDiffCols L r).length := by
        rw [prefixTrade_succ L hr1, List.length_append, rowTrade, List.length_map]
      have hrow_le : (rowDiffCols L r).length ≤
          (maxD - (prefixTrade L r).length) -
            ((prefixTrade L r).filter (fun t => decide (r < (t.2.2 + p - t.2.1) % p))).length := by
        rw [hgt_eq]; omega
      -- Show `rowDiffCols L r ∈ colChoices`
      refine ⟨rowDiffCols L r, ?_, ?_⟩
      · rw [List.mem_filter]
        constructor
        · refine mem_chooseColsContaining _ _ (List.range' 1 (p - 1)) (rowDiffCols L r)
            (List.nodup_range' (s := 1) (n := p - 1)) (List.filter_sublist) hrow_le ?_
          intro c hc_rng hc_req
          rw [List.mem_filter] at hc_req
          rw [List.any_eq_true] at hc_req
          rcases hc_req.2 with ⟨t, ht_mem, ht_cond⟩
          have ht' := (mem_prefixTrade_iff L (le_of_lt hrp) t).mp ht_mem
          simp only [Bool.and_eq_true, beq_iff_eq] at ht_cond
          rw [mem_rowDiffCols_iff L hrp]
          have hc_lt : c < p := by rw [← ht_cond.1]; exact ht'.2.1
          have hc1 : 1 ≤ c := by rw [← ht_cond.1]; exact ht'.2.2.2.2.1
          refine ⟨hc_lt, hc1, ?_⟩
          intro heq
          have heq_t : (L.entry ⟨r, hrp⟩ ⟨c, hc_lt⟩).val = (L.entry ⟨t.1, ht'.1⟩ ⟨c, hc_lt⟩).val := by
            have := ht'.2.2.2.2.2.2
            have hc_eq := ht_cond.1
            subst hc_eq
            exact heq.trans (ht_cond.2.symm.trans this)
          have hcol := L.col_injective ⟨c, hc_lt⟩ (Fin.ext heq_t)
          have hreq : r = t.1 := congrArg Fin.val hcol
          have ht1_lt : t.1 < r := ht'.2.2.2.1
          omega
        · have hne1 : (rowDiffCols L r).length ≠ 1 := by
            have hlen_eq : (rowDiffCols L r).length = (rowTrade L r).length := by
              simp [rowTrade]
            rw [hlen_eq, rowTrade_length_eq_rowDiffs L hred hrp]
            exact perm_hamming_ne_one (L.entry ⟨r, hrp⟩) ((cyclicSquare p).entry ⟨r, hrp⟩)
              (L.row_bijective ⟨r, hrp⟩) ((cyclicSquare p).row_bijective ⟨r, hrp⟩)
          cases hlen : (rowDiffCols L r).length with
          | zero =>
            have hnil : rowDiffCols L r = [] := List.eq_nil_of_length_eq_zero hlen
            simp [hnil]
          | succ m =>
            have hm : 2 ≤ m + 1 := by omega
            simp [hm]
      · refine ⟨rowTrade L r, mem_assignRow_of_reduced L hred hr1 hrp, ?_⟩
        have hbud : maxD - (prefixTrade L r).length - (rowDiffCols L r).length =
            maxD - (prefixTrade L (r + 1)).length := by omega
        rw [hbud, ← prefixTrade_succ L hr1]
        exact ih (r + 1) (by omega) (by omega)
  unfold enumReducedTrades
  have h1 : 1 ≤ p := NeZero.one_le
  have hpre0 : prefixTrade L 1 = [] := by simp [prefixTrade]
  have h := haux (p - 1) 1 le_rfl (by omega)
  simpa [hpre0] using h

/-- Exact grid reconstruction: `applyTrade p (fullTrade L) = L.toGrid` for any reduced `L`. -/
theorem applyTrade_fullTrade {p : ℕ} [NeZero p] (L : LatinSquare p) (hred : L.IsReduced) :
    applyTrade p (fullTrade L) = L.toGrid := by
  apply List.ext_getElem
  · simp [applyTrade, LatinSquare.toGrid]
  · intro r hr1 hr2
    have hrp : r < p := by simpa [applyTrade] using hr1
    simp only [applyTrade, LatinSquare.toGrid, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem
    · simp
    · intro c hc1 hc2
      have hcp : c < p := by simpa using hc1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, applyTradeEntry]
      cases hfind : (fullTrade L).find? (fun t => t.1 == r && t.2.1 == c) with
      | some t =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        have ht' := (mem_prefixTrade_iff L le_rfl t).mp hmem
        rcases t with ⟨tr, tc, ts⟩
        simp only at hpred ht' ⊢
        rcases hpred with ⟨rfl, rfl⟩
        exact ht'.2.2.2.2.2.2
      | none =>
        have hnone := List.find?_eq_none.mp hfind
        by_contra hne
        have hr1' : 1 ≤ r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          have hr_fin : (⟨r, hrp⟩ : Fin p) = 0 := Fin.ext (by change r = 0; exact hr0)
          have hv : (L.entry ⟨r, hrp⟩ ⟨c, hcp⟩).val = c := by
            rw [hr_fin, hred.1]
          have hmod : (r + c) % p = c := by
            simp [hr0, Nat.mod_eq_of_lt hcp]
          exact hne (hmod.trans hv.symm)
        have hc1' : 1 ≤ c := by
          by_contra h0
          have hc0 : c = 0 := by omega
          have hc_fin : (⟨c, hcp⟩ : Fin p) = 0 := Fin.ext (by change c = 0; exact hc0)
          have hv : (L.entry ⟨r, hrp⟩ ⟨c, hcp⟩).val = r := by
            rw [hc_fin, hred.2]
          have hmod : (r + c) % p = r := by
            simp [hc0, Nat.mod_eq_of_lt hrp]
          exact hne (hmod.trans hv.symm)
        have hmem : (r, c, (L.entry ⟨r, hrp⟩ ⟨c, hcp⟩).val) ∈ fullTrade L := by
          rw [fullTrade, mem_prefixTrade_iff L le_rfl]
          exact ⟨hrp, hcp, hr1', hrp, hc1', Ne.symm hne, rfl⟩
        exact (hnone _ hmem) (by simp)

/-! ## Pure-Kernel Certificates for Exact $\mathbb{Z}_5$ & $\mathbb{Z}_7$ Radii -/

/-- No reduced Latin square of order 5 lies at Hamming distance `1 ≤ d ≤ 7` from `Z_5`. -/
theorem z5_enumReducedTrades_le7_empty : enumReducedTrades 5 7 = [] := by
  decide

/-- **$\mathbb{Z}_5$ Exact Minimum Trade & Cofactor-Vanishing Radius $d = 8$:**
Every order-5 Latin square $L \ne \mathbb{Z}_5$ (reduced or unreduced) satisfies
$|L \triangle \mathbb{Z}_5| \ge 8$, and the reduced witness `L5_d8` achieves distance $8$
with $T(L_{5,8}) = 3$ and $S_{cs}^{(0,0)}(L_{5,8}) = 0 \equiv 0 \pmod 5$. -/
theorem z5_perturbation_and_cofactor_radius :
    (∀ L : LatinSquare 5, L ≠ cyclicSquare 5 → 8 ≤ LatinSquare.hammingDist L (cyclicSquare 5)) ∧
    L5_d8.IsReduced ∧
    LatinSquare.hammingDist L5_d8 (cyclicSquare 5) = 8 ∧
    transversalCount L5_d8 = 3 ∧
    cofactorCS L5_d8 0 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L hne
    by_contra hlt
    have hlt8 : LatinSquare.hammingDist L (cyclicSquare 5) < 8 := by omega
    have hpos : 0 < LatinSquare.hammingDist L (cyclicSquare 5) := by
      by_contra h0
      have hz : LatinSquare.hammingDist L (cyclicSquare 5) = 0 := by omega
      exact hne ((LatinSquare.hammingDist_eq_zero_iff L (cyclicSquare 5)).mp hz)
    obtain ⟨Lred, hred, hdist⟩ := unreduced_to_reduced_of_hamming_lt_two_mul L (by omega)
    have hmem := fullTrade_mem_enumReducedTrades (maxD := 7) Lred hred (by omega) (by omega)
    rw [z5_enumReducedTrades_le7_empty] at hmem
    simp at hmem
  · constructor <;> intro x <;> fin_cases x <;> rfl
  · decide
  · rw [transversalCount_eq_enumTransversals_length]; rfl
  · rw [cofactorCS_zero_eq_eval]; rfl

/-- No reduced Latin square of order 7 lies at Hamming distance `1 ≤ d ≤ 8` from `Z_7`. -/
theorem z7_enumReducedTrades_le8_empty : enumReducedTrades 7 8 = [] := by
  decide

private def z7D9Chunk0 : List (List (ℕ × ℕ × ℕ)) := [
  [(3, 2, 1), (3, 5, 2), (3, 6, 5), (4, 4, 3), (4, 5, 1), (4, 6, 2), (6, 2, 5), (6, 4, 1), (6, 6, 3)],
  [(3, 2, 0), (3, 4, 2), (3, 6, 5), (5, 2, 1), (5, 3, 2), (5, 4, 0), (6, 2, 5), (6, 3, 1), (6, 6, 2)],
  [(3, 2, 6), (3, 3, 2), (3, 6, 5), (4, 1, 0), (4, 2, 5), (4, 3, 6), (6, 1, 5), (6, 3, 0), (6, 6, 2)],
  [(3, 1, 0), (3, 4, 2), (3, 6, 4), (5, 4, 3), (5, 5, 4), (5, 6, 2), (6, 1, 4), (6, 4, 0), (6, 5, 3)],
  [(3, 1, 0), (3, 4, 1), (3, 5, 4), (4, 3, 2), (4, 4, 0), (4, 5, 1), (6, 1, 4), (6, 3, 0), (6, 5, 2)],
  [(3, 1, 6), (3, 3, 1), (3, 5, 4), (5, 1, 0), (5, 2, 1), (5, 3, 6), (6, 1, 4), (6, 2, 0), (6, 5, 1)]
]

private def z7D9Chunk1 : List (List (ℕ × ℕ × ℕ)) := [
  [(2, 3, 1), (2, 6, 5), (4, 4, 3), (4, 6, 1), (5, 3, 2), (5, 4, 1), (6, 3, 5), (6, 4, 2), (6, 6, 3)],
  [(2, 3, 1), (2, 6, 5), (4, 1, 0), (4, 3, 5), (5, 2, 1), (5, 3, 0), (6, 1, 5), (6, 2, 0), (6, 6, 1)],
  [(2, 3, 0), (2, 5, 1), (2, 6, 5), (3, 5, 2), (3, 6, 1), (4, 3, 2), (4, 5, 0), (6, 3, 5), (6, 6, 2)],
  [(2, 3, 6), (2, 4, 1), (2, 6, 5), (3, 2, 6), (3, 3, 5), (4, 2, 1), (4, 4, 6), (6, 2, 5), (6, 6, 1)],
  [(2, 2, 1), (2, 6, 4), (4, 4, 3), (4, 6, 1), (5, 5, 4), (5, 6, 3), (6, 2, 4), (6, 4, 1), (6, 5, 3)],
  [(2, 2, 0), (2, 5, 4), (4, 3, 2), (4, 5, 0), (5, 2, 1), (5, 3, 0), (6, 2, 4), (6, 3, 1), (6, 5, 2)]
]

private def z7D9Chunk2 : List (List (ℕ × ℕ × ℕ)) := [
  [(2, 2, 0), (2, 5, 1), (2, 6, 4), (3, 4, 2), (3, 5, 0), (3, 6, 1), (5, 2, 4), (5, 4, 0), (5, 6, 2)],
  [(2, 2, 6), (2, 4, 1), (2, 6, 4), (4, 2, 0), (4, 3, 1), (4, 4, 6), (5, 2, 4), (5, 3, 0), (5, 6, 1)],
  [(2, 2, 6), (2, 4, 0), (2, 5, 4), (3, 4, 1), (3, 5, 0), (4, 2, 1), (4, 4, 6), (6, 2, 4), (6, 5, 1)],
  [(2, 2, 5), (2, 3, 1), (2, 6, 4), (3, 1, 6), (3, 2, 4), (3, 3, 5), (5, 1, 4), (5, 3, 6), (5, 6, 1)],
  [(2, 2, 5), (2, 3, 0), (2, 5, 4), (3, 1, 5), (3, 2, 4), (4, 1, 0), (4, 3, 5), (6, 1, 4), (6, 5, 0)],
  [(2, 1, 0), (2, 5, 3), (4, 3, 2), (4, 5, 0), (5, 4, 3), (5, 5, 2), (6, 1, 3), (6, 3, 0), (6, 4, 2)]
]

private def z7D9Chunk3 : List (List (ℕ × ℕ × ℕ)) := [
  [(2, 1, 0), (2, 5, 3), (4, 1, 3), (4, 6, 5), (5, 5, 4), (5, 6, 3), (6, 1, 5), (6, 5, 0), (6, 6, 4)],
  [(2, 1, 0), (2, 5, 1), (2, 6, 3), (3, 4, 1), (3, 5, 0), (4, 4, 3), (4, 6, 1), (6, 1, 3), (6, 4, 0)],
  [(2, 1, 6), (2, 4, 3), (4, 2, 1), (4, 4, 6), (5, 1, 0), (5, 2, 6), (6, 1, 3), (6, 2, 0), (6, 4, 1)],
  [(2, 1, 6), (2, 4, 1), (2, 6, 3), (4, 4, 2), (4, 5, 3), (4, 6, 1), (5, 1, 3), (5, 4, 6), (5, 5, 2)],
  [(2, 1, 6), (2, 4, 0), (2, 5, 3), (3, 3, 1), (3, 4, 6), (3, 5, 0), (5, 1, 3), (5, 3, 6), (5, 5, 1)],
  [(2, 1, 5), (2, 3, 0), (2, 5, 3), (4, 1, 6), (4, 2, 0), (4, 3, 5), (5, 1, 3), (5, 2, 6), (5, 5, 0)]
]

private def z7D9Chunk4 : List (List (ℕ × ℕ × ℕ)) := [
  [(2, 1, 5), (2, 3, 6), (2, 4, 3), (3, 3, 0), (3, 4, 6), (4, 1, 0), (4, 3, 5), (6, 1, 3), (6, 4, 0)],
  [(2, 1, 4), (2, 2, 1), (2, 6, 3), (3, 1, 5), (3, 2, 4), (4, 1, 3), (4, 6, 5), (6, 2, 5), (6, 6, 1)],
  [(1, 4, 0), (1, 6, 5), (2, 5, 1), (2, 6, 0), (3, 2, 1), (3, 4, 5), (3, 5, 0), (6, 2, 5), (6, 6, 1)],
  [(1, 4, 0), (1, 6, 5), (2, 3, 6), (2, 4, 5), (3, 3, 2), (3, 4, 6), (3, 6, 0), (6, 3, 5), (6, 6, 2)],
  [(1, 4, 6), (1, 5, 0), (1, 6, 5), (2, 1, 0), (2, 4, 3), (2, 5, 6), (6, 1, 3), (6, 4, 5), (6, 6, 0)],
  [(1, 3, 0), (1, 6, 4), (4, 3, 2), (4, 5, 3), (4, 6, 0), (5, 5, 4), (5, 6, 3), (6, 3, 4), (6, 5, 2)]
]

private def z7D9Chunk5 : List (List (ℕ × ℕ × ℕ)) := [
  [(1, 3, 0), (1, 6, 4), (3, 4, 2), (3, 6, 0), (4, 3, 1), (4, 4, 0), (5, 3, 4), (5, 4, 1), (5, 6, 2)],
  [(1, 3, 0), (1, 6, 4), (3, 1, 6), (3, 3, 4), (4, 2, 0), (4, 3, 6), (5, 1, 4), (5, 2, 6), (5, 6, 0)],
  [(1, 3, 6), (1, 5, 4), (2, 4, 0), (2, 5, 6), (3, 1, 0), (3, 3, 4), (3, 4, 6), (6, 1, 4), (6, 5, 0)],
  [(1, 3, 6), (1, 5, 4), (2, 2, 5), (2, 3, 4), (3, 2, 1), (3, 3, 5), (3, 5, 6), (6, 2, 4), (6, 5, 1)],
  [(1, 3, 6), (1, 5, 0), (1, 6, 4), (2, 5, 1), (2, 6, 0), (3, 3, 1), (3, 5, 6), (5, 3, 4), (5, 6, 1)],
  [(1, 3, 5), (1, 4, 0), (1, 6, 4), (2, 2, 5), (2, 3, 4), (3, 2, 0), (3, 4, 5), (5, 2, 4), (5, 6, 0)]
]

private def z7D9Chunk6 : List (List (ℕ × ℕ × ℕ)) := [
  [(1, 2, 0), (1, 6, 3), (4, 3, 1), (4, 4, 3), (4, 6, 0), (5, 2, 1), (5, 3, 0), (6, 2, 3), (6, 4, 1)],
  [(1, 2, 0), (1, 6, 3), (4, 1, 6), (4, 2, 3), (4, 6, 5), (5, 1, 0), (5, 2, 6), (6, 1, 5), (6, 6, 0)],
  [(1, 2, 0), (1, 6, 3), (3, 4, 2), (3, 6, 0), (4, 5, 3), (4, 6, 2), (5, 2, 3), (5, 4, 0), (5, 5, 2)],
  [(1, 2, 6), (1, 5, 3), (4, 2, 1), (4, 4, 2), (4, 5, 6), (5, 4, 3), (5, 5, 2), (6, 2, 3), (6, 4, 1)],
  [(1, 2, 6), (1, 5, 3), (3, 3, 1), (3, 5, 6), (4, 2, 0), (4, 3, 6), (5, 2, 3), (5, 3, 0), (5, 5, 1)],
  [(1, 2, 6), (1, 5, 0), (1, 6, 3), (2, 4, 1), (2, 5, 6), (2, 6, 0), (4, 2, 3), (4, 4, 6), (4, 6, 1)]
]

private def z7D9Chunk7 : List (List (ℕ × ℕ × ℕ)) := [
  [(1, 2, 5), (1, 4, 3), (2, 1, 4), (2, 2, 3), (3, 1, 0), (3, 2, 4), (3, 4, 5), (6, 1, 3), (6, 4, 0)],
  [(1, 2, 5), (1, 4, 0), (1, 6, 3), (3, 2, 6), (3, 3, 0), (3, 4, 5), (4, 2, 3), (4, 3, 6), (4, 6, 0)],
  [(1, 2, 0), (1, 4, 3), (1, 6, 5), (5, 2, 3), (5, 5, 4), (5, 6, 0), (6, 4, 5), (6, 5, 3), (6, 6, 4)],
  [(1, 2, 5), (1, 4, 6), (1, 5, 3), (2, 4, 0), (2, 5, 6), (3, 2, 0), (3, 4, 5), (5, 2, 3), (5, 5, 0)],
  [(1, 2, 4), (1, 3, 0), (1, 6, 3), (2, 1, 5), (2, 2, 3), (2, 3, 4), (4, 1, 3), (4, 3, 5), (4, 6, 0)],
  [(1, 2, 4), (1, 3, 6), (1, 5, 3), (2, 1, 4), (2, 2, 3), (3, 1, 6), (3, 3, 4), (5, 1, 3), (5, 5, 6)]
]

private def z7D9Chunk8 : List (List (ℕ × ℕ × ℕ)) := [
  [(1, 2, 4), (1, 3, 5), (1, 4, 3), (2, 2, 1), (2, 3, 4), (2, 6, 5), (6, 2, 3), (6, 4, 5), (6, 6, 1)],
  [(1, 1, 0), (1, 6, 2), (2, 5, 1), (2, 6, 0), (3, 1, 2), (3, 5, 4), (3, 6, 1), (6, 1, 4), (6, 5, 0)],
  [(1, 1, 6), (1, 5, 2), (4, 2, 0), (4, 3, 2), (4, 5, 6), (5, 1, 0), (5, 2, 6), (6, 1, 2), (6, 3, 0)],
  [(1, 1, 6), (1, 5, 2), (3, 3, 1), (3, 5, 6), (4, 4, 2), (4, 5, 1), (5, 1, 2), (5, 3, 6), (5, 4, 1)],
  [(1, 1, 6), (1, 5, 2), (3, 1, 2), (3, 6, 4), (4, 5, 3), (4, 6, 2), (5, 1, 4), (5, 5, 6), (5, 6, 3)],
  [(1, 1, 6), (1, 5, 0), (1, 6, 2), (2, 4, 0), (2, 5, 6), (3, 4, 2), (3, 6, 0), (5, 1, 2), (5, 4, 6)]
]

private def z7D9Chunk9 : List (List (ℕ × ℕ × ℕ)) := [
  [(1, 1, 5), (1, 4, 2), (4, 1, 2), (4, 5, 3), (4, 6, 5), (5, 4, 3), (5, 5, 2), (6, 4, 5), (6, 6, 3)],
  [(1, 1, 5), (1, 4, 2), (4, 1, 0), (4, 3, 1), (4, 4, 5), (5, 3, 2), (5, 4, 1), (6, 1, 2), (6, 3, 0)],
  [(1, 1, 5), (1, 4, 2), (3, 2, 0), (3, 4, 5), (4, 1, 6), (4, 2, 5), (5, 1, 2), (5, 2, 6), (5, 4, 0)],
  [(1, 1, 5), (1, 4, 0), (1, 6, 2), (3, 4, 1), (3, 5, 2), (3, 6, 0), (4, 1, 2), (4, 4, 5), (4, 5, 1)],
  [(1, 1, 5), (1, 4, 6), (1, 5, 2), (2, 3, 0), (2, 4, 5), (2, 5, 6), (4, 1, 2), (4, 3, 5), (4, 5, 0)],
  [(1, 1, 4), (1, 3, 2), (2, 2, 5), (2, 3, 4), (3, 1, 2), (3, 2, 4), (3, 6, 5), (6, 3, 5), (6, 6, 2)]
]

private def z7D9Chunk10 : List (List (ℕ × ℕ × ℕ)) := [
  [(1, 1, 0), (1, 3, 2), (1, 6, 4), (5, 2, 1), (5, 3, 4), (5, 6, 0), (6, 1, 2), (6, 2, 0), (6, 3, 1)],
  [(1, 1, 4), (1, 3, 6), (1, 5, 2), (3, 1, 5), (3, 2, 6), (3, 3, 4), (4, 1, 2), (4, 2, 5), (4, 5, 6)],
  [(1, 1, 6), (1, 3, 2), (1, 5, 4), (5, 1, 2), (5, 4, 3), (5, 5, 6), (6, 3, 4), (6, 4, 2), (6, 5, 3)],
  [(1, 1, 4), (1, 3, 5), (1, 4, 2), (2, 3, 6), (2, 4, 5), (3, 1, 6), (3, 3, 4), (5, 1, 2), (5, 4, 6)],
  [(1, 1, 3), (1, 2, 0), (1, 6, 2), (2, 1, 4), (2, 2, 3), (3, 1, 2), (3, 6, 4), (5, 2, 4), (5, 6, 0)],
  [(1, 1, 3), (1, 2, 4), (1, 3, 2), (2, 1, 0), (2, 2, 3), (2, 5, 4), (6, 1, 2), (6, 3, 4), (6, 5, 0)]
]

private def z7D9All : List (List (ℕ × ℕ × ℕ)) :=
  z7D9Chunk0 ++ z7D9Chunk1 ++ z7D9Chunk2 ++ z7D9Chunk3 ++ z7D9Chunk4 ++
  z7D9Chunk5 ++ z7D9Chunk6 ++ z7D9Chunk7 ++ z7D9Chunk8 ++ z7D9Chunk9 ++ z7D9Chunk10

private def z7Row1Cols : List (List ℕ) :=
  (chooseColsContaining [] 9 (List.range' 1 6)).filter
    (fun cs => cs.isEmpty || decide (2 ≤ cs.length))

private def z7Row1Step (cs : List ℕ) : List (List (ℕ × ℕ × ℕ)) :=
  (assignRow 7 1 [] cs (cs.map (fun c => (1 + c) % 7))).flatMap fun rowTr =>
    tradeSearchAux 7 5 2 (9 - cs.length) rowTr

private theorem z7Row1_slice0 :
    (z7Row1Cols.take 1).flatMap z7Row1Step = z7D9All.take 26 := by rfl

private theorem z7Row1_slice1 :
    ((z7Row1Cols.drop 1).take 11).flatMap z7Row1Step = (z7D9All.drop 26).take 10 := by rfl

private theorem z7Row1_slice2 :
    ((z7Row1Cols.drop 12).take 18).flatMap z7Row1Step = (z7D9All.drop 36).take 18 := by rfl

private theorem z7Row1_slice3 :
    (z7Row1Cols.drop 30).flatMap z7Row1Step = z7D9All.drop 54 := by rfl

private theorem z7_enumReducedTrades_d9_eq :
    enumReducedTrades 7 9 = z7D9All := by
  have h0 : enumReducedTrades 7 9 = z7Row1Cols.flatMap z7Row1Step := by
    change tradeSearchAux 7 (5 + 1) 1 9 [] = z7Row1Cols.flatMap z7Row1Step
    rw [tradeSearchAux]
    simp only [List.filter_nil, List.length_nil, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
      List.nil_append]
    exact congrArg (List.flatMap z7Row1Step ·) (by decide)
  have hsplit : z7Row1Cols =
      z7Row1Cols.take 1 ++ (z7Row1Cols.drop 1).take 11 ++
      (z7Row1Cols.drop 12).take 18 ++ z7Row1Cols.drop 30 := by decide
  have hrhs : z7D9All.take 26 ++ (z7D9All.drop 26).take 10 ++
      (z7D9All.drop 36).take 18 ++ z7D9All.drop 54 = z7D9All := by decide
  rw [h0, hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    z7Row1_slice0, z7Row1_slice1, z7Row1_slice2, z7Row1_slice3, hrhs]

private theorem z7D9Chunk0_ok :
    z7D9Chunk0.all (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true := by rfl
private theorem z7D9Chunk1_ok :
    z7D9Chunk1.all (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true := by rfl
private theorem z7D9Chunk2_ok :
    z7D9Chunk2.all (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true := by rfl
private theorem z7D9Chunk3_ok :
    z7D9Chunk3.all (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true := by rfl
private theorem z7D9Chunk4_ok :
    z7D9Chunk4.all (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true := by rfl
private theorem z7D9Chunk5_ok :
    z7D9Chunk5.all (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true := by rfl
private theorem z7D9Chunk6_ok :
    z7D9Chunk6.all (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true := by rfl
private theorem z7D9Chunk7_ok :
    z7D9Chunk7.all (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true := by rfl
private theorem z7D9Chunk8_ok :
    z7D9Chunk8.all (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true := by rfl
private theorem z7D9Chunk9_ok :
    z7D9Chunk9.all (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true := by rfl
private theorem z7D9Chunk10_ok :
    z7D9Chunk10.all (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true := by rfl

private def z7D9GridKey (g : List (List ℕ)) : ℕ :=
  let c (r col : ℕ) := (g.getD r []).getD col 0
  (((((((c 1 6 * 7 + c 6 1) * 7 + c 2 2) * 7 + c 5 5) * 7 + c 3 3) * 7 + c 4 5) * 7 + c 2 6) * 7 + c 3 4)

private def z7D9KeyChunk0 : List ℕ := [76545, 76596, 663467, 549593, 547142, 545475]
private def z7D9KeyChunk1 : List ℕ := [76622, 664867, 76524, 76279, 28595, 9268]
private def z7D9KeyChunk2 : List ℕ := [9389, 110229, 110209, 93079, 563997, 427042]
private def z7D9KeyChunk3 : List ℕ := [667240, 429556, 429541, 74256, 70083, 69391]
private def z7D9KeyChunk4 : List ℕ := [427489, 26187, 4194307, 4192943, 4547256, 3373216]
private def z7D9KeyChunk5 : List ℕ := [3370768, 3370080, 546510, 93058, 3369044, 3387578]
private def z7D9KeyChunk6 : List ℕ := [2547223, 3135468, 2544873, 74389, 70077, 2547216]
private def z7D9KeyChunk7 : List ℕ := [412739, 2545170, 4196710, 69396, 2530416, 66304]
private def z7D9KeyChunk8 : List ℕ := [26201, 2194269, 312088, 74830, 83846, 1723682]
private def z7D9KeyChunk9 : List ℕ := [74242, 311892, 76599, 1723632, 76496, 93401]
private def z7D9KeyChunk10 : List ℕ := [3606064, 76104, 83797, 75908, 1706873, 295085]

private def z7D9AllKeys : List ℕ :=
  z7D9KeyChunk0 ++ z7D9KeyChunk1 ++ z7D9KeyChunk2 ++ z7D9KeyChunk3 ++ z7D9KeyChunk4 ++
  z7D9KeyChunk5 ++ z7D9KeyChunk6 ++ z7D9KeyChunk7 ++ z7D9KeyChunk8 ++ z7D9KeyChunk9 ++
  z7D9KeyChunk10

private theorem z7D9KeyChunk0_eq :
    (z7D9Chunk0.map (applyTrade 7)).map z7D9GridKey = z7D9KeyChunk0 := by rfl
private theorem z7D9KeyChunk1_eq :
    (z7D9Chunk1.map (applyTrade 7)).map z7D9GridKey = z7D9KeyChunk1 := by rfl
private theorem z7D9KeyChunk2_eq :
    (z7D9Chunk2.map (applyTrade 7)).map z7D9GridKey = z7D9KeyChunk2 := by rfl
private theorem z7D9KeyChunk3_eq :
    (z7D9Chunk3.map (applyTrade 7)).map z7D9GridKey = z7D9KeyChunk3 := by rfl
private theorem z7D9KeyChunk4_eq :
    (z7D9Chunk4.map (applyTrade 7)).map z7D9GridKey = z7D9KeyChunk4 := by rfl
private theorem z7D9KeyChunk5_eq :
    (z7D9Chunk5.map (applyTrade 7)).map z7D9GridKey = z7D9KeyChunk5 := by rfl
private theorem z7D9KeyChunk6_eq :
    (z7D9Chunk6.map (applyTrade 7)).map z7D9GridKey = z7D9KeyChunk6 := by rfl
private theorem z7D9KeyChunk7_eq :
    (z7D9Chunk7.map (applyTrade 7)).map z7D9GridKey = z7D9KeyChunk7 := by rfl
private theorem z7D9KeyChunk8_eq :
    (z7D9Chunk8.map (applyTrade 7)).map z7D9GridKey = z7D9KeyChunk8 := by rfl
private theorem z7D9KeyChunk9_eq :
    (z7D9Chunk9.map (applyTrade 7)).map z7D9GridKey = z7D9KeyChunk9 := by rfl
private theorem z7D9KeyChunk10_eq :
    (z7D9Chunk10.map (applyTrade 7)).map z7D9GridKey = z7D9KeyChunk10 := by rfl

private theorem z7D9All_map_key :
    (z7D9All.map (applyTrade 7)).map z7D9GridKey = z7D9AllKeys := by
  unfold z7D9All z7D9AllKeys
  simp only [List.map_append, z7D9KeyChunk0_eq, z7D9KeyChunk1_eq, z7D9KeyChunk2_eq,
    z7D9KeyChunk3_eq, z7D9KeyChunk4_eq, z7D9KeyChunk5_eq, z7D9KeyChunk6_eq,
    z7D9KeyChunk7_eq, z7D9KeyChunk8_eq, z7D9KeyChunk9_eq, z7D9KeyChunk10_eq]

private def z7D9NatMem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with
    | true => true
    | false => z7D9NatMem x ys

private def z7D9NatNodup : List ℕ → Bool
  | [] => true
  | x :: xs => match z7D9NatMem x xs with
    | true => false
    | false => z7D9NatNodup xs

private theorem z7D9NatMem_eq_false_imp_not_mem (x : ℕ) (l : List ℕ) :
    z7D9NatMem x l = false → x ∉ l := by
  induction l with
  | nil => intro _; simp
  | cons y ys ih =>
    simp only [z7D9NatMem]
    cases hb : Nat.beq x y with
    | true => simp
    | false =>
      intro h hmem
      have hne : x ≠ y := Nat.ne_of_beq_eq_false hb
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hne rfl
      · exact ih h htail

private theorem nodup_of_z7D9NatNodup (l : List ℕ) :
    z7D9NatNodup l = true → l.Nodup := by
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    simp only [z7D9NatNodup]
    cases hm : z7D9NatMem x xs with
    | true => simp
    | false =>
      intro h
      exact List.nodup_cons.mpr ⟨z7D9NatMem_eq_false_imp_not_mem x xs hm, ih h⟩

private theorem nodup_of_list_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).Nodup → l.Nodup := by
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map.mpr ⟨x, hx, rfl⟩), ih h.2⟩

private theorem z7D9AllKeys_nodupBool : z7D9NatNodup z7D9AllKeys = true := by rfl

private theorem z7D9All_grids_nodup : (z7D9All.map (applyTrade 7)).Nodup := by
  apply nodup_of_list_map z7D9GridKey
  rw [z7D9All_map_key]
  exact nodup_of_z7D9NatNodup z7D9AllKeys z7D9AllKeys_nodupBool

/-- The pure-kernel trade enumeration `enumReducedTrades 7 9` has length `66`, pairwise distinct
reconstructed `7 × 7` grids, and satisfies `evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0` on
every generated trade (combined with completeness `fullTrade_mem_enumReducedTrades` and soundness
`z7_enumReducedTrades_d9_sound`, this certifies the exact census of `66` reduced order-7 Latin
squares at Hamming distance `9` from `Z_7`). -/
theorem z7_enumReducedTrades_d9_count_and_no_cofactor00_vanish :
    (enumReducedTrades 7 9).length = 66 ∧
    (enumReducedTrades 7 9).all
      (fun tr => decide (evalCofactor00CS (applyTrade 7 tr) 7 % 7 ≠ 0)) = true ∧
    ((enumReducedTrades 7 9).map (applyTrade 7)).Nodup := by
  rw [z7_enumReducedTrades_d9_eq]
  refine ⟨rfl, ?_, z7D9All_grids_nodup⟩
  unfold z7D9All
  simp only [List.all_append, z7D9Chunk0_ok, z7D9Chunk1_ok, z7D9Chunk2_ok, z7D9Chunk3_ok,
    z7D9Chunk4_ok, z7D9Chunk5_ok, z7D9Chunk6_ok, z7D9Chunk7_ok, z7D9Chunk8_ok, z7D9Chunk9_ok,
    z7D9Chunk10_ok, Bool.and_self]

/-- **$\mathbb{Z}_7$ Exact Trade Radius $d_{\min} = 9$, Unreduced On-Trade
Cofactor Radius $d = 9$, and Reduced Off-Trade Cofactor Radius $d = 10$:**
1. Every order-7 Latin square $L \ne \mathbb{Z}_7$ satisfies $|L \triangle \mathbb{Z}_7| \ge 9$.
2. Every *reduced* order-7 Latin square $L \ne \mathbb{Z}_7$ with $7 \mid S_{cs}^{(0,0)}(L)$
   satisfies $|L \triangle \mathbb{Z}_7| \ge 10$.
3. `L7_d9_red` achieves distance $9$ (reduced, $T = 19$, $S_{cs}^{(0,0)} = -2$, $S_{cs}^{(1,1)} = 0$).
4. `L7_d9_unred` achieves unreduced/on-trade cofactor vanishing at exact distance $9$
   ($L_{0,0} \ne 0$, $S_{cs}^{(0,0)} = 0$).
5. `L7_d10_red` achieves reduced/off-trade cofactor vanishing at exact distance $10$
   ($T = 23$, $S_{cs}^{(0,0)} = 0$). -/
theorem z7_perturbation_and_cofactor_radii :
    (∀ L : LatinSquare 7, L ≠ cyclicSquare 7 → 9 ≤ LatinSquare.hammingDist L (cyclicSquare 7)) ∧
    (∀ L : LatinSquare 7, L.IsReduced → L ≠ cyclicSquare 7 →
      (7 : ℤ) ∣ cofactorCS L 0 0 → 10 ≤ LatinSquare.hammingDist L (cyclicSquare 7)) ∧
    (L7_d9_red.IsReduced ∧ LatinSquare.hammingDist L7_d9_red (cyclicSquare 7) = 9 ∧
      transversalCount L7_d9_red = 19 ∧ cofactorCS L7_d9_red 0 0 = -2 ∧
      cofactorCS L7_d9_red 1 1 = 0) ∧
    (LatinSquare.hammingDist L7_d9_unred (cyclicSquare 7) = 9 ∧
      L7_d9_unred.entry 0 0 ≠ 0 ∧ cofactorCS L7_d9_unred 0 0 = 0) ∧
    (L7_d10_red.IsReduced ∧ LatinSquare.hammingDist L7_d10_red (cyclicSquare 7) = 10 ∧
      transversalCount L7_d10_red = 23 ∧ cofactorCS L7_d10_red 0 0 = 0) := by
  have hunred_c00 : cofactorCS L7_d9_unred 0 0 = 0 := by
    rw [cofactorCS_zero_eq_eval]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L hne
    by_contra hlt
    have hlt9 : LatinSquare.hammingDist L (cyclicSquare 7) < 9 := by omega
    have hpos : 0 < LatinSquare.hammingDist L (cyclicSquare 7) := by
      by_contra h0
      have hz : LatinSquare.hammingDist L (cyclicSquare 7) = 0 := by omega
      exact hne ((LatinSquare.hammingDist_eq_zero_iff L (cyclicSquare 7)).mp hz)
    obtain ⟨Lred, hred, hdist⟩ := unreduced_to_reduced_of_hamming_lt_two_mul L (by omega)
    have hmem := fullTrade_mem_enumReducedTrades (maxD := 8) Lred hred (by omega) (by omega)
    rw [z7_enumReducedTrades_le8_empty] at hmem
    simp at hmem
  · intro L hred hne hdvd
    by_contra hlt
    have hle9 : LatinSquare.hammingDist L (cyclicSquare 7) ≤ 9 := by omega
    have hpos : 0 < LatinSquare.hammingDist L (cyclicSquare 7) := by
      by_contra h0
      have hz : LatinSquare.hammingDist L (cyclicSquare 7) = 0 := by omega
      exact hne ((LatinSquare.hammingDist_eq_zero_iff L (cyclicSquare 7)).mp hz)
    have hmem := fullTrade_mem_enumReducedTrades (maxD := 9) L hred hpos hle9
    have hall := List.all_eq_true.mp z7_enumReducedTrades_d9_count_and_no_cofactor00_vanish.2.1
      (fullTrade L) hmem
    have hne0 : evalCofactor00CS (applyTrade 7 (fullTrade L)) 7 % 7 ≠ 0 := of_decide_eq_true hall
    rw [applyTrade_fullTrade L hred, ← cofactorCS_zero_eq_eval L] at hne0
    exact hne0 (Int.emod_eq_zero_of_dvd hdvd)
  · refine ⟨⟨fun x => by fin_cases x <;> rfl, fun x => by fin_cases x <;> rfl⟩,
      by decide, by rw [transversalCount_eq_enumTransversals_length]; rfl,
      by rw [cofactorCS_zero_eq_eval]; rfl, ?_⟩
    rw [← cofactorCS_translateCyclic_eq ⟨3, rfl⟩ L7_d9_red 1 1]
    exact hunred_c00
  · refine ⟨?_, by decide, hunred_c00⟩
    unfold L7_d9_unred
    rw [hammingDist_translateCyclic_cyclicSquare]
    decide
  · refine ⟨⟨fun x => by fin_cases x <;> rfl, fun x => by fin_cases x <;> rfl⟩,
      by decide, by rw [transversalCount_eq_enumTransversals_length]; rfl,
      by rw [cofactorCS_zero_eq_eval]; rfl⟩

/-! ## Pure-Kernel Certification of All 66 Reduced $d = 9$ $\mathbb{Z}_7$ Trades via Affine Orbits -/

private theorem applyIsotopy_preserves_T_and_cofactorCS_zero {n : ℕ} (L : LatinSquare n)
    (πr πc πs : Equiv.Perm (Fin n)) (r₀ c₀ : Fin n) :
    transversalCount (applyIsotopy L πr πc πs) = transversalCount L ∧
    (cofactorCS (applyIsotopy L πr πc πs) r₀ c₀ = 0 ↔ cofactorCS L (πr r₀) (πc c₀) = 0) := by
  let L' := applyIsotopy L πr πc πs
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
  have hunit : ∀ u : ℤˣ, (u : ℤ) = 1 ∨ (u : ℤ) = -1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  constructor
  · unfold transversalCount
    refine Finset.card_bij (fun σ _ => πc * σ * πr.symm) ?_ ?_ ?_
    · intro σ hσ; rw [mem_transversalFinset] at hσ ⊢; exact (hbij_tr σ).mp hσ
    · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel (mul_right_cancel heq)
    · intro τ hτ
      refine ⟨πc.symm * τ * πr, ?_, hcancel τ⟩
      rw [mem_transversalFinset] at hτ ⊢
      rw [hbij_tr, hcancel τ]
      exact hτ
  · have hmul : cofactorCS L' r₀ c₀ =
        ((Equiv.Perm.sign πc * Equiv.Perm.sign πs : ℤˣ) : ℤ) * cofactorCS L (πr r₀) (πc c₀) := by
      unfold cofactorCS
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun σ _ => πc * σ * πr.symm) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, mem_transversalFinset] at hσ ⊢
        refine ⟨(hbij_tr σ).mp hσ.1, ?_⟩
        simp [Equiv.Perm.mul_apply, hσ.2]
      · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel (mul_right_cancel heq)
      · intro τ hτ
        simp only [Finset.mem_filter, mem_transversalFinset] at hτ
        refine ⟨πc.symm * τ * πr, ?_, hcancel τ⟩
        simp only [Finset.mem_filter, mem_transversalFinset]
        refine ⟨by rw [hbij_tr, hcancel τ]; exact hτ.1, ?_⟩
        simp [Equiv.Perm.mul_apply, hτ.2]
      · intro σ hσ
        simp only [Finset.mem_filter, mem_transversalFinset] at hσ
        have h1 : IsTransversal L' σ := hσ.1
        have h2 : IsTransversal L (πc * σ * πr.symm) := (hbij_tr σ).mp h1
        have hsr_inv : Equiv.Perm.sign πr.symm = Equiv.Perm.sign πr := Equiv.Perm.sign_inv πr
        simp only [symSign, h1, h2, ↓reduceDIte, hsym_rel σ h1 h2, map_mul,
          hsr_inv, Units.val_mul]
        rcases hunit (Equiv.Perm.sign πc) with hc | hc <;>
        rcases hunit (Equiv.Perm.sign πr) with hr | hr <;>
          simp only [hc, hr] <;> ring
    rw [hmul]
    rcases hunit (Equiv.Perm.sign πc * Equiv.Perm.sign πs) with hu | hu <;> rw [hu] <;> simp

private def inv7Nat (a : ℕ) : ℕ :=
  match a with
  | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 0

private theorem affinePerm7_left_inv_all :
    ∀ (a b x : Fin 7), a ≠ 0 →
      (inv7Nat a.val * ((a.val * x.val + b.val) % 7 + (7 - b.val))) % 7 = x.val := by
  decide

private theorem affinePerm7_right_inv_all :
    ∀ (a b y : Fin 7), a ≠ 0 →
      (a.val * ((inv7Nat a.val * (y.val + (7 - b.val))) % 7) + b.val) % 7 = y.val := by
  decide

private def affinePerm7 (a b : Fin 7) (ha : a ≠ 0) : Equiv.Perm (Fin 7) where
  toFun x := ⟨(a.val * x.val + b.val) % 7, Nat.mod_lt _ (by omega)⟩
  invFun y := ⟨(inv7Nat a.val * (y.val + (7 - b.val))) % 7, Nat.mod_lt _ (by omega)⟩
  left_inv x := Fin.ext (affinePerm7_left_inv_all a b x ha)
  right_inv y := Fin.ext (affinePerm7_right_inv_all a b y ha)

private def affineSymPerm7 (a r₀ c₀ : Fin 7) (ha : a ≠ 0) : Equiv.Perm (Fin 7) :=
  (affinePerm7 a ⟨(r₀.val + c₀.val) % 7, Nat.mod_lt _ (by omega)⟩ ha).symm

private def affineIso7 (L : LatinSquare 7) (a r₀ c₀ : Fin 7) (ha : a ≠ 0) : LatinSquare 7 :=
  applyIsotopy L (affinePerm7 a r₀ ha) (affinePerm7 a c₀ ha) (affineSymPerm7 a r₀ c₀ ha)

private theorem affineIso7_cyclicSquare (a r₀ c₀ : Fin 7) (ha : a ≠ 0) :
    affineIso7 (cyclicSquare 7) a r₀ c₀ ha = cyclicSquare 7 := by
  apply LatinSquare.ext
  funext i j
  apply Fin.ext
  change (inv7Nat a.val *
      (((a.val * i.val + r₀.val) % 7 + (a.val * j.val + c₀.val) % 7) % 7 +
        (7 - (r₀.val + c₀.val) % 7))) % 7 = (i.val + j.val) % 7
  have hsum : ((a.val * i.val + r₀.val) % 7 + (a.val * j.val + c₀.val) % 7) % 7 =
      (a.val * ((i.val + j.val) % 7) + (r₀.val + c₀.val) % 7) % 7 := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have h1 : a.val * i.val + r₀.val + (a.val * j.val + c₀.val) =
        a.val * (i.val + j.val) + (r₀.val + c₀.val) := by ring
    rw [h1]
    have h2 : (a.val * (i.val + j.val) + (r₀.val + c₀.val) % 7) % 7 =
        (a.val * (i.val + j.val) + (r₀.val + c₀.val)) % 7 := Nat.add_mod_mod _ _ _
    rw [← h2]
    have hmul : (a.val * ((i.val + j.val) % 7)) % 7 = (a.val * (i.val + j.val)) % 7 := by
      rw [Nat.mul_mod a.val ((i.val + j.val) % 7), Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.add_mod (a.val * (i.val + j.val)), ← hmul, ← Nat.add_mod]
  rw [hsum]
  exact affinePerm7_left_inv_all a
    ⟨(r₀.val + c₀.val) % 7, Nat.mod_lt _ (by omega)⟩
    ⟨(i.val + j.val) % 7, Nat.mod_lt _ (by omega)⟩ ha

private def affineGrid7 (g : List (List ℕ)) (a r₀ c₀ : ℕ) : List (List ℕ) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j =>
      (inv7Nat a * ((g.getD ((a * i + r₀) % 7) []).getD ((a * j + c₀) % 7) 0 + (7 - (r₀ + c₀) % 7))) % 7

private theorem affineIso7_toGrid (L0 : LatinSquare 7) (a r₀ c₀ : Fin 7) (ha : a ≠ 0) :
    (affineIso7 L0 a r₀ c₀ ha).toGrid = affineGrid7 L0.toGrid a.val r₀.val c₀.val := by
  change (List.ofFn fun r : Fin 7 => List.ofFn fun c : Fin 7 =>
      ((affineIso7 L0 a r₀ c₀ ha).entry r c).val) =
    (List.range 7).map fun i =>
      (List.range 7).map fun j =>
        (inv7Nat a.val * ((L0.toGrid.getD ((a.val * i + r₀.val) % 7) []).getD
          ((a.val * j + c₀.val) % 7) 0 + (7 - (r₀.val + c₀.val) % 7))) % 7
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    apply List.ext_getElem
    · simp
    · intro j _ _
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have hget : (L0.toGrid.getD ((a.val * i + r₀.val) % 7) []).getD
          ((a.val * j + c₀.val) % 7) 0 =
        (L0.entry ⟨(a.val * i + r₀.val) % 7, Nat.mod_lt _ (by omega)⟩
          ⟨(a.val * j + c₀.val) % 7, Nat.mod_lt _ (by omega)⟩).val :=
        L0.toGrid_getD_getD ⟨(a.val * i + r₀.val) % 7, Nat.mod_lt _ (by omega)⟩
          ⟨(a.val * j + c₀.val) % 7, Nat.mod_lt _ (by omega)⟩
      rw [hget]
      rfl

private theorem latinSquare_ext_of_toGrid {n : ℕ} {L₁ L₂ : LatinSquare n}
    (h : L₁.toGrid = L₂.toGrid) : L₁ = L₂ := by
  apply LatinSquare.ext
  funext r c
  apply Fin.ext
  have h1 := L₁.toGrid_getD_getD r c
  have h2 := L₂.toGrid_getD_getD r c
  rw [h] at h1
  exact h1.symm.trans h2

private def L7_d9_orb1 : LatinSquare 7 :=
  let tbl : Fin 7 → Fin 7 → Fin 7 := fun r c =>
    match r.val, c.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6
    | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 5 | 1, 5 => 6 | 1, 6 => 0
    | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 4 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 0 | 2, 6 => 5
    | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 6 | 3, 4 => 0 | 3, 5 => 1 | 3, 6 => 2
    | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 0 | 4, 4 => 3 | 4, 5 => 2 | 4, 6 => 1
    | 5, 0 => 5 | 5, 1 => 6 | 5, 2 => 0 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 3 | 5, 6 => 4
    | _, 0 => 6 | _, 1 => 0 | _, 2 => 1 | _, 3 => 5 | _, 4 => 2 | _, 5 => 4 | _, _ => 3
  let rinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 6 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 4 | 1, _ => 5
    | 2, 0 => 5 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 6 | 2, _ => 4
    | 3, 0 => 4 | 3, 1 => 5 | 3, 2 => 6 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2 | 3, _ => 3
    | 4, 0 => 3 | 4, 1 => 6 | 4, 2 => 5 | 4, 3 => 4 | 4, 4 => 0 | 4, 5 => 1 | 4, _ => 2
    | 5, 0 => 2 | 5, 1 => 4 | 5, 2 => 3 | 5, 3 => 5 | 5, 4 => 6 | 5, 5 => 0 | 5, _ => 1
    | _, 0 => 1 | _, 1 => 2 | _, 2 => 4 | _, 3 => 6 | _, 4 => 5 | _, 5 => 3 | _, _ => 0
  let cinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 6 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 4 | 1, _ => 5
    | 2, 0 => 5 | 2, 1 => 6 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 3 | 2, _ => 4
    | 3, 0 => 4 | 3, 1 => 2 | 3, 2 => 5 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 6 | 3, _ => 3
    | 4, 0 => 3 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 4 | 4, 4 => 0 | 4, 5 => 1 | 4, _ => 2
    | 5, 0 => 2 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 5 | 5, 4 => 6 | 5, 5 => 0 | 5, _ => 1
    | _, 0 => 1 | _, 1 => 4 | _, 2 => 3 | _, 3 => 6 | _, 4 => 5 | _, 5 => 2 | _, _ => 0
  let hrow : ∀ r c : Fin 7, rinv r (tbl r c) = c := fun r c =>
    match r with
    | ⟨0, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨1, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨2, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨3, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨4, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨5, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨6, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
  let hcol : ∀ c r : Fin 7, cinv c (tbl r c) = r := fun c r =>
    match c with
    | ⟨0, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨1, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨2, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨3, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨4, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨5, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨6, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
  LatinSquare.ofInjective tbl
    (fun r c₁ c₂ h => (hrow r c₁).symm.trans ((congrArg (rinv r) h).trans (hrow r c₂)))
    (fun c r₁ r₂ h => (hcol c r₁).symm.trans ((congrArg (cinv c) h).trans (hcol c r₂)))

private def L7_d9_orb2 : LatinSquare 7 :=
  let tbl : Fin 7 → Fin 7 → Fin 7 := fun r c =>
    match r.val, c.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6
    | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 5 | 1, 5 => 6 | 1, 6 => 0
    | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 4 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 0 | 2, 6 => 5
    | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 6 | 3, 4 => 0 | 3, 5 => 1 | 3, 6 => 2
    | 4, 0 => 4 | 4, 1 => 0 | 4, 2 => 6 | 4, 3 => 5 | 4, 4 => 1 | 4, 5 => 2 | 4, 6 => 3
    | 5, 0 => 5 | 5, 1 => 6 | 5, 2 => 1 | 5, 3 => 0 | 5, 4 => 2 | 5, 5 => 3 | 5, 6 => 4
    | _, 0 => 6 | _, 1 => 5 | _, 2 => 0 | _, 3 => 2 | _, 4 => 3 | _, 5 => 4 | _, _ => 1
  let rinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 6 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 4 | 1, _ => 5
    | 2, 0 => 5 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 6 | 2, _ => 4
    | 3, 0 => 4 | 3, 1 => 5 | 3, 2 => 6 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2 | 3, _ => 3
    | 4, 0 => 1 | 4, 1 => 4 | 4, 2 => 5 | 4, 3 => 6 | 4, 4 => 0 | 4, 5 => 3 | 4, _ => 2
    | 5, 0 => 3 | 5, 1 => 2 | 5, 2 => 4 | 5, 3 => 5 | 5, 4 => 6 | 5, 5 => 0 | 5, _ => 1
    | _, 0 => 2 | _, 1 => 6 | _, 2 => 3 | _, 3 => 4 | _, 4 => 5 | _, 5 => 1 | _, _ => 0
  let cinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 4 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 6 | 1, _ => 5
    | 2, 0 => 6 | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 3 | 2, _ => 4
    | 3, 0 => 5 | 3, 1 => 2 | 3, 2 => 6 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 4 | 3, _ => 3
    | 4, 0 => 3 | 4, 1 => 4 | 4, 2 => 5 | 4, 3 => 6 | 4, 4 => 0 | 4, 5 => 1 | 4, _ => 2
    | 5, 0 => 2 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 5 | 5, 4 => 6 | 5, 5 => 0 | 5, _ => 1
    | _, 0 => 1 | _, 1 => 6 | _, 2 => 3 | _, 3 => 4 | _, 4 => 5 | _, 5 => 2 | _, _ => 0
  let hrow : ∀ r c : Fin 7, rinv r (tbl r c) = c := fun r c =>
    match r with
    | ⟨0, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨1, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨2, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨3, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨4, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨5, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨6, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
  let hcol : ∀ c r : Fin 7, cinv c (tbl r c) = r := fun c r =>
    match c with
    | ⟨0, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨1, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨2, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨3, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨4, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨5, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨6, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
    | ⟨k + 7, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 k))
  LatinSquare.ofInjective tbl
    (fun r c₁ c₂ h => (hrow r c₁).symm.trans ((congrArg (rinv r) h).trans (hrow r c₂)))
    (fun c r₁ r₂ h => (hcol c r₁).symm.trans ((congrArg (cinv c) h).trans (hcol c r₂)))

private def z7D9RepGrid0 : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6], [1, 0, 3, 2, 5, 6, 4], [2, 3, 4, 5, 6, 0, 1],
   [3, 4, 5, 6, 0, 1, 2], [4, 5, 6, 0, 1, 2, 3], [5, 6, 1, 4, 2, 3, 0],
   [6, 2, 0, 1, 3, 4, 5]]

private def z7D9RepGrid1 : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6, 0], [2, 3, 4, 1, 6, 0, 5],
   [3, 4, 5, 6, 0, 1, 2], [4, 5, 6, 0, 3, 2, 1], [5, 6, 0, 2, 1, 3, 4],
   [6, 0, 1, 5, 2, 4, 3]]

private def z7D9RepGrid2 : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6, 0], [2, 3, 4, 1, 6, 0, 5],
   [3, 4, 5, 6, 0, 1, 2], [4, 0, 6, 5, 1, 2, 3], [5, 6, 1, 0, 2, 3, 4],
   [6, 5, 0, 2, 3, 4, 1]]

private def z7D9RepGrid (k : ℕ) : List (List ℕ) :=
  match k with
  | 0 => z7D9RepGrid0
  | 1 => z7D9RepGrid1
  | _ => z7D9RepGrid2

private theorem L7_d9_red_toGrid_eq : L7_d9_red.toGrid = z7D9RepGrid0 := by rfl

private theorem L7_d9_orb1_certified :
    L7_d9_orb1.toGrid = z7D9RepGrid1 ∧
    transversalCount L7_d9_orb1 = 19 ∧
    L7_d9_orb1.entry 2 3 ≠ (cyclicSquare 7).entry 2 3 ∧
    cofactorCS L7_d9_orb1 2 3 = 0 := by
  refine ⟨rfl, ?_, by decide, ?_⟩
  · rw [transversalCount_eq_enumTransversals_length]; rfl
  · rw [← cofactorCS_translateCyclic_eq ⟨3, rfl⟩ L7_d9_orb1 2 3, cofactorCS_zero_eq_eval]; rfl

private theorem L7_d9_orb2_certified :
    L7_d9_orb2.toGrid = z7D9RepGrid2 ∧
    transversalCount L7_d9_orb2 = 19 ∧
    L7_d9_orb2.entry 2 3 ≠ (cyclicSquare 7).entry 2 3 ∧
    cofactorCS L7_d9_orb2 2 3 = 0 := by
  refine ⟨rfl, ?_, by decide, ?_⟩
  · rw [transversalCount_eq_enumTransversals_length]; rfl
  · rw [← cofactorCS_translateCyclic_eq ⟨3, rfl⟩ L7_d9_orb2 2 3, cofactorCS_zero_eq_eval]; rfl

private def z7D9OrbitCheck (tr : List (ℕ × ℕ × ℕ)) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (w.1 < 3 ∧ 1 ≤ w.2.1 ∧ w.2.1 < 7 ∧ w.2.2.1 < 7 ∧ w.2.2.2 < 7 ∧
    applyTrade 7 tr = affineGrid7 (z7D9RepGrid w.1) w.2.1 w.2.2.1 w.2.2.2)

private def checkZip {α β : Type*} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && checkZip f xs ys
  | _, _ => false

private theorem exists_of_checkZip {α β : Type*} (f : α → β → Bool) :
    ∀ (xs : List α) (ys : List β),
      checkZip f xs ys = true →
      ∀ x ∈ xs, ∃ y, f x y = true
  | [], [], _, _, hx => by simp at hx
  | x :: xs, y :: ys, hok, z, hz => by
    simp only [checkZip, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact ⟨y, hok.1⟩
    · exact exists_of_checkZip f xs ys hok.2 z hmem
  | [], _ :: _, hok, _, _ => by simp [checkZip] at hok
  | _ :: _, [], hok, _, _ => by simp [checkZip] at hok

private def z7D9Wit0 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 2, 4), (0, 3, 4, 4), (0, 1, 2, 0), (0, 3, 4, 5), (0, 1, 2, 5), (0, 3, 4, 0)]
private def z7D9Wit1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 0, 0), (2, 1, 0, 0), (1, 3, 0, 2), (2, 3, 0, 4), (2, 1, 0, 4), (1, 1, 0, 1)]
private def z7D9Wit2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 3, 4), (0, 3, 0, 4), (1, 3, 0, 5), (0, 1, 3, 0), (2, 3, 0, 0), (2, 1, 0, 5)]
private def z7D9Wit3 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 0, 5), (2, 3, 0, 5), (1, 1, 0, 2), (0, 3, 0, 5), (0, 1, 3, 5), (0, 3, 0, 0)]
private def z7D9Wit4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 3, 0, 1), (1, 3, 0, 0), (2, 1, 3, 4), (1, 1, 3, 0), (0, 3, 2, 5), (1, 3, 1, 2)]
private def z7D9Wit5 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 0), (2, 1, 1, 0), (2, 1, 3, 5), (1, 1, 3, 1), (1, 3, 3, 2), (2, 3, 3, 4)]
private def z7D9Wit6 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 3, 1, 4), (1, 3, 1, 0), (2, 1, 1, 4), (1, 3, 1, 5), (1, 1, 1, 1), (0, 1, 4, 4)]
private def z7D9Wit7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 3, 2), (0, 3, 3, 4), (0, 1, 0, 4), (1, 3, 3, 5), (0, 1, 4, 0), (2, 3, 3, 0)]
private def z7D9Wit8 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 3, 2, 4), (1, 1, 3, 5), (2, 3, 1, 0), (2, 1, 1, 5), (1, 1, 1, 5), (2, 3, 3, 5)]
private def z7D9Wit9 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 3, 1, 5), (1, 3, 1, 1), (1, 1, 1, 2), (0, 3, 3, 5), (0, 1, 4, 5), (2, 1, 3, 0)]
private def z7D9Wit10 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 0, 0), (0, 3, 3, 0), (0, 1, 0, 5), (1, 3, 3, 1), (1, 3, 3, 0), (0, 3, 2, 0)]

private theorem z7D9Wit0_ok : checkZip z7D9OrbitCheck z7D9Chunk0 z7D9Wit0 = true := by rfl
private theorem z7D9Wit1_ok : checkZip z7D9OrbitCheck z7D9Chunk1 z7D9Wit1 = true := by rfl
private theorem z7D9Wit2_ok : checkZip z7D9OrbitCheck z7D9Chunk2 z7D9Wit2 = true := by rfl
private theorem z7D9Wit3_ok : checkZip z7D9OrbitCheck z7D9Chunk3 z7D9Wit3 = true := by rfl
private theorem z7D9Wit4_ok : checkZip z7D9OrbitCheck z7D9Chunk4 z7D9Wit4 = true := by rfl
private theorem z7D9Wit5_ok : checkZip z7D9OrbitCheck z7D9Chunk5 z7D9Wit5 = true := by rfl
private theorem z7D9Wit6_ok : checkZip z7D9OrbitCheck z7D9Chunk6 z7D9Wit6 = true := by rfl
private theorem z7D9Wit7_ok : checkZip z7D9OrbitCheck z7D9Chunk7 z7D9Wit7 = true := by rfl
private theorem z7D9Wit8_ok : checkZip z7D9OrbitCheck z7D9Chunk8 z7D9Wit8 = true := by rfl
private theorem z7D9Wit9_ok : checkZip z7D9OrbitCheck z7D9Chunk9 z7D9Wit9 = true := by rfl
private theorem z7D9Wit10_ok : checkZip z7D9OrbitCheck z7D9Chunk10 z7D9Wit10 = true := by rfl

private theorem z7D9All_has_witness (tr : List (ℕ × ℕ × ℕ)) (h : tr ∈ z7D9All) :
    ∃ w, z7D9OrbitCheck tr w = true := by
  have hmem : tr ∈ z7D9Chunk0 ∨ tr ∈ z7D9Chunk1 ∨ tr ∈ z7D9Chunk2 ∨ tr ∈ z7D9Chunk3 ∨
      tr ∈ z7D9Chunk4 ∨ tr ∈ z7D9Chunk5 ∨ tr ∈ z7D9Chunk6 ∨ tr ∈ z7D9Chunk7 ∨
      tr ∈ z7D9Chunk8 ∨ tr ∈ z7D9Chunk9 ∨ tr ∈ z7D9Chunk10 := by
    unfold z7D9All at h
    simpa [List.mem_append, or_assoc] using h
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h
  · exact exists_of_checkZip z7D9OrbitCheck z7D9Chunk0 z7D9Wit0 z7D9Wit0_ok tr h
  · exact exists_of_checkZip z7D9OrbitCheck z7D9Chunk1 z7D9Wit1 z7D9Wit1_ok tr h
  · exact exists_of_checkZip z7D9OrbitCheck z7D9Chunk2 z7D9Wit2 z7D9Wit2_ok tr h
  · exact exists_of_checkZip z7D9OrbitCheck z7D9Chunk3 z7D9Wit3 z7D9Wit3_ok tr h
  · exact exists_of_checkZip z7D9OrbitCheck z7D9Chunk4 z7D9Wit4 z7D9Wit4_ok tr h
  · exact exists_of_checkZip z7D9OrbitCheck z7D9Chunk5 z7D9Wit5 z7D9Wit5_ok tr h
  · exact exists_of_checkZip z7D9OrbitCheck z7D9Chunk6 z7D9Wit6 z7D9Wit6_ok tr h
  · exact exists_of_checkZip z7D9OrbitCheck z7D9Chunk7 z7D9Wit7 z7D9Wit7_ok tr h
  · exact exists_of_checkZip z7D9OrbitCheck z7D9Chunk8 z7D9Wit8 z7D9Wit8_ok tr h
  · exact exists_of_checkZip z7D9OrbitCheck z7D9Chunk9 z7D9Wit9 z7D9Wit9_ok tr h
  · exact exists_of_checkZip z7D9OrbitCheck z7D9Chunk10 z7D9Wit10 z7D9Wit10_ok tr h

private theorem z7_d9_reduced_t19_and_internal_cofactor_zero (L : LatinSquare 7)
    (hred : L.IsReduced) (hdist : LatinSquare.hammingDist L (cyclicSquare 7) = 9) :
    transversalCount L = 19 ∧
    ∃ r c : Fin 7, L.entry r c ≠ (cyclicSquare 7).entry r c ∧ cofactorCS L r c = 0 := by
  have hmem : fullTrade L ∈ z7D9All := by
    rw [← z7_enumReducedTrades_d9_eq]
    exact fullTrade_mem_enumReducedTrades (maxD := 9) L hred (by omega) (by omega)
  obtain ⟨⟨k, a, r₀, c₀⟩, hw⟩ := z7D9All_has_witness (fullTrade L) hmem
  dsimp only [z7D9OrbitCheck] at hw
  have hcond := of_decide_eq_true hw
  rcases hcond with ⟨hk, ha1, ha7, hr7, hc7, heq_grid⟩
  let af : Fin 7 := ⟨a, ha7⟩
  let rf : Fin 7 := ⟨r₀, hr7⟩
  let cf : Fin 7 := ⟨c₀, hc7⟩
  have haf : af ≠ 0 := by
    intro h
    have hv : a = 0 := by simpa [af] using congrArg Fin.val h
    omega
  have hfrom_rep : ∀ (L0 : LatinSquare 7) (rw0 cw0 : Fin 7),
      L.toGrid = (affineIso7 L0 af rf cf haf).toGrid →
      transversalCount L0 = 19 →
      L0.entry rw0 cw0 ≠ (cyclicSquare 7).entry rw0 cw0 →
      cofactorCS L0 rw0 cw0 = 0 →
      transversalCount L = 19 ∧
      ∃ r c : Fin 7, L.entry r c ≠ (cyclicSquare 7).entry r c ∧ cofactorCS L r c = 0 := by
    intro L0 rw0 cw0 hgrid hT0 hchg0 hcof0
    have hLeq : L = affineIso7 L0 af rf cf haf := latinSquare_ext_of_toGrid hgrid
    rw [hLeq]
    let πr := affinePerm7 af rf haf
    let πc := affinePerm7 af cf haf
    let πs := affineSymPerm7 af rf cf haf
    let r' := πr.symm rw0
    let c' := πc.symm cw0
    have hiso := applyIsotopy_preserves_T_and_cofactorCS_zero L0 πr πc πs r' c'
    refine ⟨hiso.1.trans hT0, r', c', ?_, hiso.2.mpr (by simpa [r', c'] using hcof0)⟩
    intro heq
    have hcyc := affineIso7_cyclicSquare af rf cf haf
    rw [← hcyc] at heq
    have h1 : πs (L0.entry (πr r') (πc c')) = πs ((cyclicSquare 7).entry (πr r') (πc c')) := heq
    have h2 := πs.injective h1
    simp only [r', c', Equiv.apply_symm_apply] at h2
    exact hchg0 h2
  have hLgrid : L.toGrid = affineGrid7 (z7D9RepGrid k) a r₀ c₀ :=
    (applyTrade_fullTrade L hred).symm.trans heq_grid
  match k, hk, hLgrid with
  | 0, _, hg =>
    have hgrid : L.toGrid = (affineIso7 L7_d9_red af rf cf haf).toGrid := by
      rw [hg, affineIso7_toGrid, L7_d9_red_toGrid_eq]; rfl
    exact hfrom_rep L7_d9_red 1 1 hgrid
      z7_perturbation_and_cofactor_radii.2.2.1.2.2.1
      (by decide)
      z7_perturbation_and_cofactor_radii.2.2.1.2.2.2.2
  | 1, _, hg =>
    have hgrid : L.toGrid = (affineIso7 L7_d9_orb1 af rf cf haf).toGrid := by
      rw [hg, affineIso7_toGrid, L7_d9_orb1_certified.1]; rfl
    exact hfrom_rep L7_d9_orb1 2 3 hgrid
      L7_d9_orb1_certified.2.1
      L7_d9_orb1_certified.2.2.1
      L7_d9_orb1_certified.2.2.2
  | 2, _, hg =>
    have hgrid : L.toGrid = (affineIso7 L7_d9_orb2 af rf cf haf).toGrid := by
      rw [hg, affineIso7_toGrid, L7_d9_orb2_certified.1]; rfl
    exact hfrom_rep L7_d9_orb2 2 3 hgrid
      L7_d9_orb2_certified.2.1
      L7_d9_orb2_certified.2.2.1
      L7_d9_orb2_certified.2.2.2
  | k' + 3, hk', _ => omega

private theorem hammingDist_applyIsotopy {n : ℕ} (L₁ L₂ : LatinSquare n)
    (πr πc πs : Equiv.Perm (Fin n)) :
    LatinSquare.hammingDist (applyIsotopy L₁ πr πc πs) (applyIsotopy L₂ πr πc πs) =
      LatinSquare.hammingDist L₁ L₂ := by
  unfold LatinSquare.hammingDist
  refine Finset.card_bij (fun p _ => (πr p.1, πc p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp only [applyIsotopy, LatinSquare.ofInjective] at hp
    exact fun h => hp (congrArg πs h)
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (πr.injective (congrArg Prod.fst heq)) (πc.injective (congrArg Prod.snd heq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(πr.symm q.1, πc.symm q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [applyIsotopy, LatinSquare.ofInjective]
    simp only [Equiv.apply_symm_apply]
    exact fun h => hq (πs.injective h)

private theorem hammingDist_affineIso7_cyclicSquare (L0 : LatinSquare 7)
    (a r₀ c₀ : Fin 7) (ha : a ≠ 0) :
    LatinSquare.hammingDist (affineIso7 L0 a r₀ c₀ ha) (cyclicSquare 7) =
      LatinSquare.hammingDist L0 (cyclicSquare 7) := by
  have h := hammingDist_applyIsotopy L0 (cyclicSquare 7)
    (affinePerm7 a r₀ ha) (affinePerm7 a c₀ ha) (affineSymPerm7 a r₀ c₀ ha)
  change LatinSquare.hammingDist (affineIso7 L0 a r₀ c₀ ha)
      (affineIso7 (cyclicSquare 7) a r₀ c₀ ha) =
    LatinSquare.hammingDist L0 (cyclicSquare 7) at h
  rw [affineIso7_cyclicSquare a r₀ c₀ ha] at h
  exact h

private theorem L7_d9_orb1_dist : LatinSquare.hammingDist L7_d9_orb1 (cyclicSquare 7) = 9 := by
  decide

private theorem L7_d9_orb2_dist : LatinSquare.hammingDist L7_d9_orb2 (cyclicSquare 7) = 9 := by
  decide

private def isReducedGrid7 (g : List (List ℕ)) : Bool :=
  (g.getD 0 []).getD 0 0 == 0 && (g.getD 0 []).getD 1 0 == 1 &&
  (g.getD 0 []).getD 2 0 == 2 && (g.getD 0 []).getD 3 0 == 3 &&
  (g.getD 0 []).getD 4 0 == 4 && (g.getD 0 []).getD 5 0 == 5 &&
  (g.getD 0 []).getD 6 0 == 6 &&
  (g.getD 1 []).getD 0 0 == 1 && (g.getD 2 []).getD 0 0 == 2 &&
  (g.getD 3 []).getD 0 0 == 3 && (g.getD 4 []).getD 0 0 == 4 &&
  (g.getD 5 []).getD 0 0 == 5 && (g.getD 6 []).getD 0 0 == 6

private theorem isReduced_of_isReducedGrid7 (L : LatinSquare 7)
    (h : isReducedGrid7 L.toGrid = true) : L.IsReduced := by
  unfold isReducedGrid7 at h
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  rcases h with ⟨h00, h01, h02, h03, h04, h05, h06, h10, h20, h30, h40, h50, h60⟩
  constructor
  · intro c
    apply Fin.ext
    rw [← L.toGrid_getD_getD 0 c]
    fin_cases c
    · exact h00
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
    · exact h06
  · intro r
    apply Fin.ext
    rw [← L.toGrid_getD_getD r 0]
    fin_cases r
    · exact h00
    · exact h10
    · exact h20
    · exact h30
    · exact h40
    · exact h50
    · exact h60

private theorem z7D9Chunk0_red :
    z7D9Chunk0.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by rfl
private theorem z7D9Chunk1_red :
    z7D9Chunk1.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by rfl
private theorem z7D9Chunk2_red :
    z7D9Chunk2.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by rfl
private theorem z7D9Chunk3_red :
    z7D9Chunk3.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by rfl
private theorem z7D9Chunk4_red :
    z7D9Chunk4.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by rfl
private theorem z7D9Chunk5_red :
    z7D9Chunk5.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by rfl
private theorem z7D9Chunk6_red :
    z7D9Chunk6.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by rfl
private theorem z7D9Chunk7_red :
    z7D9Chunk7.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by rfl
private theorem z7D9Chunk8_red :
    z7D9Chunk8.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by rfl
private theorem z7D9Chunk9_red :
    z7D9Chunk9.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by rfl
private theorem z7D9Chunk10_red :
    z7D9Chunk10.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by rfl

private theorem z7D9All_isReduced :
    z7D9All.all (fun tr => isReducedGrid7 (applyTrade 7 tr)) = true := by
  unfold z7D9All
  simp only [List.all_append, z7D9Chunk0_red, z7D9Chunk1_red, z7D9Chunk2_red, z7D9Chunk3_red,
    z7D9Chunk4_red, z7D9Chunk5_red, z7D9Chunk6_red, z7D9Chunk7_red, z7D9Chunk8_red,
    z7D9Chunk9_red, z7D9Chunk10_red, Bool.and_self]

/-- **Soundness of the Order-7 Distance-9 Reduced-Trade Enumeration:**
Every trade `tr ∈ enumReducedTrades 7 9` reconstructs via `applyTrade 7 tr` a genuine reduced
order-7 Latin square `L : LatinSquare 7` at exact Hamming distance `|L △ Z_7| = 9`. Combined
with completeness (`fullTrade_mem_enumReducedTrades`) and
`z7_enumReducedTrades_d9_count_and_no_cofactor00_vanish` (length `66` and pairwise distinct
reconstructed grids), this certifies in pure Lean 4 kernel that there are exactly `66` reduced
order-7 Latin squares at Hamming distance `9` from `Z_7`. -/
theorem z7_enumReducedTrades_d9_sound :
    ∀ tr ∈ enumReducedTrades 7 9,
      ∃ L : LatinSquare 7,
        L.toGrid = applyTrade 7 tr ∧
        L.IsReduced ∧
        LatinSquare.hammingDist L (cyclicSquare 7) = 9 := by
  intro tr htr
  rw [z7_enumReducedTrades_d9_eq] at htr
  have hredB : isReducedGrid7 (applyTrade 7 tr) = true :=
    List.all_eq_true.mp z7D9All_isReduced tr htr
  obtain ⟨⟨k, a, r₀, c₀⟩, hw⟩ := z7D9All_has_witness tr htr
  dsimp only [z7D9OrbitCheck] at hw
  have hcond := of_decide_eq_true hw
  rcases hcond with ⟨hk, ha1, ha7, hr7, hc7, heq_grid⟩
  let af : Fin 7 := ⟨a, ha7⟩
  let rf : Fin 7 := ⟨r₀, hr7⟩
  let cf : Fin 7 := ⟨c₀, hc7⟩
  have haf : af ≠ 0 := by
    intro h
    have hv : a = 0 := by simpa [af] using congrArg Fin.val h
    omega
  have hfinish : ∀ (L0 : LatinSquare 7),
      (affineIso7 L0 af rf cf haf).toGrid = applyTrade 7 tr →
      LatinSquare.hammingDist L0 (cyclicSquare 7) = 9 →
      ∃ L : LatinSquare 7,
        L.toGrid = applyTrade 7 tr ∧
        L.IsReduced ∧
        LatinSquare.hammingDist L (cyclicSquare 7) = 9 := by
    intro L0 hgrid hdist
    refine ⟨affineIso7 L0 af rf cf haf, hgrid, ?_, ?_⟩
    · apply isReduced_of_isReducedGrid7
      rw [hgrid]
      exact hredB
    · rw [hammingDist_affineIso7_cyclicSquare]
      exact hdist
  match k, hk, heq_grid with
  | 0, _, hg =>
    have hgrid : (affineIso7 L7_d9_red af rf cf haf).toGrid = applyTrade 7 tr := by
      rw [affineIso7_toGrid, L7_d9_red_toGrid_eq, hg]; rfl
    exact hfinish L7_d9_red hgrid z7_perturbation_and_cofactor_radii.2.2.1.2.1
  | 1, _, hg =>
    have hgrid : (affineIso7 L7_d9_orb1 af rf cf haf).toGrid = applyTrade 7 tr := by
      rw [affineIso7_toGrid, L7_d9_orb1_certified.1, hg]; rfl
    exact hfinish L7_d9_orb1 hgrid L7_d9_orb1_dist
  | 2, _, hg =>
    have hgrid : (affineIso7 L7_d9_orb2 af rf cf haf).toGrid = applyTrade 7 tr := by
      rw [affineIso7_toGrid, L7_d9_orb2_certified.1, hg]; rfl
    exact hfinish L7_d9_orb2 hgrid L7_d9_orb2_dist
  | k' + 3, hk', _ => omega

/-- **All $d = 9$ $\mathbb{Z}_7$ Trades Have $T = 19$ and an Internal
Zero-Cofactor Cell:**
Every order-7 Latin square $L$ at Hamming distance $|L \triangle \mathbb{Z}_7| = 9$
satisfies $T(L) = 19$ and admits a changed cell $(r, c)$ ($L(r, c) \ne \mathbb{Z}_7(r, c)$)
with $S_{cs}^{(r, c)}(L) = 0$ (and hence $7 \mid S_{cs}^{(r, c)}(L)$).
In Lean, the exact census of $66$ reduced distance-$9$ Latin squares around $\mathbb{Z}_7$ is
certified by combining completeness (`fullTrade_mem_enumReducedTrades`), length $66$ / pairwise
distinctness / $7 \nmid S_{cs}^{(0,0)}$ (`z7_enumReducedTrades_d9_count_and_no_cofactor00_vanish`),
and soundness (`z7_enumReducedTrades_d9_sound`, verifying every generated grid is a genuine
reduced order-$7$ Latin square at exact Hamming distance $9$), and this proof supplies an explicit
affine $\mathbb{Z}_7$-autotopism witness mapping each reduced grid to one of three orbit
representatives (`L7_d9_red`, `L7_d9_orb1`, `L7_d9_orb2`). As supplemental finite
enumerations outside the current Lean certificate, those three affine orbits are pairwise
disjoint, contain $98$ grids each ($294$ distinct distance-$9$ squares total), and split
the $66$ reduced grids into $24$, $24$, and $18$. -/
theorem z7_d9_all_t19_and_internal_cofactor_zero (L : LatinSquare 7)
    (hdist : LatinSquare.hammingDist L (cyclicSquare 7) = 9) :
    transversalCount L = 19 ∧
    ∃ r c : Fin 7,
      L.entry r c ≠ (cyclicSquare 7).entry r c ∧
      cofactorCS L r c = 0 ∧
      (7 : ℤ) ∣ cofactorCS L r c := by
  have hdist' : LatinSquare.hammingDist (cyclicSquare 7) L < 2 * 7 := by
    rw [LatinSquare.hammingDist_comm, hdist]; omega
  obtain ⟨⟨r₀, hrow⟩, ⟨c₀, hcol⟩⟩ :=
    exists_unchanged_row_and_col_of_hamming_lt_two_mul (cyclicSquare 7) L hdist'
  let Lred := translateCyclic L r₀ c₀
  have hred : Lred.IsReduced := translateCyclic_isReduced L r₀ c₀ hrow hcol
  have hred_dist : LatinSquare.hammingDist Lred (cyclicSquare 7) = 9 :=
    (hammingDist_translateCyclic_cyclicSquare L r₀ c₀).trans hdist
  obtain ⟨hTred, r₁, c₁, hchg1, hcof1⟩ :=
    z7_d9_reduced_t19_and_internal_cofactor_zero Lred hred hred_dist
  let shR := cyclicShiftPerm 7 r₀
  let shC := cyclicShiftPerm 7 c₀
  let shS := shR.symm * shC.symm
  have htr_iso : Lred = applyIsotopy L shR shC shS := LatinSquare.ext rfl
  have hiso := applyIsotopy_preserves_T_and_cofactorCS_zero L shR shC shS r₁ c₁
  rw [← htr_iso] at hiso
  have hcofL : cofactorCS L (shR r₁) (shC c₁) = 0 := hiso.2.mp hcof1
  refine ⟨hiso.1.symm.trans hTred, shR r₁, shC c₁, ?_, hcofL, by rw [hcofL]; exact dvd_zero _⟩
  intro heq
  have h1 : Lred.entry r₁ c₁ = (translateCyclic (cyclicSquare 7) r₀ c₀).entry r₁ c₁ := by
    change shS (L.entry (shR r₁) (shC c₁)) = shS ((cyclicSquare 7).entry (shR r₁) (shC c₁))
    exact congrArg shS heq
  rw [translateCyclic_cyclicSquare] at h1
  exact hchg1 h1

end RyserTransversals
