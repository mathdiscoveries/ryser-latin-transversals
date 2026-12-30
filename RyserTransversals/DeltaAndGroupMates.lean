/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RyserTransversals.Defs
public import RyserTransversals.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs

/-!
# Universal Odd-Order $\Delta$-Lemma No-Go, Mod-4 $\mathbb{Z}_2$-Defect Law, Odd-Order Group Orthogonal Mates, and Heterogeneous Block Extensions

Pure-kernel formalizations for `RyserTransversals`:

- **Universal Odd-Order $\Delta$-Lemma No-Go (`delta_zero_defect_odd_no_go`):** For every odd order $n \ge 1$,
  every $n \times n$ Latin square $L$, and every abelian group $(A, +)$, any zero-defect
  $\Delta$-colouring $\gamma(L_{r,c}) = \alpha(r) + \beta(c)$ satisfies
  $K(\alpha, \beta, \gamma) = \sum_r \alpha(r) + \sum_c \beta(c) - \sum_s \gamma(s) = 0$.
- **Mod-4 $\mathbb{Z}_2$-Defect Dichotomy (`z2_defect_lower_bound`, `z2_defect_tight`,
  `z2_min_defect_dichotomy`):** Over $A = \mathbb{Z}_2$ with $K = 1$, for every odd
  $n \ge 1$, the minimum possible number of defect cells over all order-$n$ Latin squares
  is unconditionally equal to
  $D_{\min}^{\mathbb{Z}_2}(n) = (n + 1)/2$ when $n \equiv 1 \pmod 4$, and
  $D_{\min}^{\mathbb{Z}_2}(n) = n$ when $n \equiv 3 \pmod 4$.
  Both the universal lower bound and an explicit closed-form Latin-square witness achieving
  tightness are proved for all odd $n \ge 1$.
- **Odd-Order Group Orthogonal Mates (`odd_group_sq_bijective`, `odd_group_cayley_orthogonalMate`,
  `odd_group_cayley_no_intercalate`, `odd_group_cayley_transversalCount_ge_sub_hamming`):**
  Every finite group $G$ of odd order (abelian or non-abelian) admits an orthogonal mate
  via the squaring bijection $g \mapsto g^2$, decomposes into $|G|$ cell-disjoint
  transversals with zero $2 \times 2$ intercalates, and satisfies
  $|G| - |L(G) \triangle L'| \le T(L')$. Instantiated on the non-abelian Frobenius group
  $F_{21} = \mathbb{Z}_7 \rtimes \mathbb{Z}_3$.
- **Heterogeneous Block Extensions (`heteroExt`, `heteroExt_transversalCount_ge`):**
  For any order-$m$ outer Latin square $A$ and $m^2$ arbitrary order-$k$ ($k \ge 1$) inner
  Latin squares $B_{i,j}$,
  $\sum_{\sigma \in \mathcal{T}(A)} \prod_i T(B_{i, \sigma(i)}) \le T(A \wr (B_{i,j}))$,
  certified on the $n = 15$ heterogeneous block extension (`405 ≤ T(hetero15Witness)`; bachelor cells occur in its constituent order-5 `n5NonGroup` squares when considered on their own, and `C25` certifies only this lower bound of 405 transversals for the extension).
Generated and checked by AI systems.
-/

@[expose] public section

namespace RyserTransversals

open scoped BigOperators

/-! ## Universal Odd-Order $\Delta$-Lemma No-Go -/

/-- General $\Delta$-lemma obstruction: a zero-defect $\Delta$-colouring with nonzero target
forces $T(L) = 0$. -/
theorem delta_lemma_obstruction {n : ℕ} {A : Type*} [AddCommGroup A]
    (L : LatinSquare n) (α β γ : Fin n → A)
    (hzd : IsZeroDefectDelta L α β γ) (hne : deltaTarget α β γ ≠ 0) :
    transversalCount L = 0 := by
  unfold transversalCount transversalFinset
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ htr
  apply hne
  unfold deltaTarget
  have h1 : ∑ r : Fin n, γ (L.entry r (σ r)) = ∑ s : Fin n, γ s :=
    Fintype.sum_bijective (fun r => L.entry r (σ r)) htr _ _ (fun _ => rfl)
  have h2 : ∑ r : Fin n, β (σ r) = ∑ c : Fin n, β c :=
    Fintype.sum_bijective σ σ.bijective _ _ (fun _ => rfl)
  have h3 : ∑ r : Fin n, γ (L.entry r (σ r)) = (∑ r : Fin n, α r) + ∑ r : Fin n, β (σ r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => hzd r (σ r)
  rw [h1, h2] at h3
  rw [h3, sub_self]

/-- **Universal Odd-Order $\Delta$-Lemma No-Go:**
For every odd order $n \ge 1$, every $n \times n$ Latin square $L$, and every abelian group
$(A, +)$, any zero-defect $\Delta$-colouring satisfies $K(\alpha, \beta, \gamma) = 0$. -/
theorem delta_zero_defect_odd_no_go {n : ℕ} {A : Type*} [AddCommGroup A]
    (hodd : Odd n) (L : LatinSquare n) (α β γ : Fin n → A)
    (hzd : IsZeroDefectDelta L α β γ) :
    deltaTarget α β γ = 0 := by
  classical
  have hn_pos : 0 < n := by
    rcases hodd with ⟨m, rfl⟩
    omega
  let r0 : Fin n := ⟨0, hn_pos⟩
  -- Step 1: Normalize α'(r0) = 0, β'(r0) = 0 preserving zero-defect and deltaTarget.
  let α' : Fin n → A := fun r => α r - α r0
  let β' : Fin n → A := fun c => β c - β r0
  let γ' : Fin n → A := fun s => γ s - α r0 - β r0
  have hzd' : IsZeroDefectDelta L α' β' γ' := by
    intro r c
    dsimp only [α', β', γ']
    rw [hzd r c]
    abel
  have htarget_eq : deltaTarget α' β' γ' = deltaTarget α β γ := by
    unfold deltaTarget
    dsimp only [α', β', γ']
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    abel
  rw [← htarget_eq]
  have hα0 : α' r0 = 0 := sub_self _
  have hβ0 : β' r0 = 0 := sub_self _
  -- Step 2: Row r0 and Col r0 bijections equate the multisets M_α, M_β, M_γ.
  have hrow0 : ∀ c : Fin n, γ' (L.entry r0 c) = β' c := by
    intro c; rw [hzd' r0 c, hα0, zero_add]
  have hcol0 : ∀ r : Fin n, γ' (L.entry r r0) = α' r := by
    intro r; rw [hzd' r r0, hβ0, add_zero]
  let M : Multiset A := Finset.univ.val.map α'
  have hM_γ : Finset.univ.val.map γ' = M := by
    have hbij := L.col_bijective r0
    have hperm : Finset.univ.val.map (fun r => L.entry r r0) = Finset.univ.val := by
      have hfin : Finset.univ.image (fun r => L.entry r r0) = Finset.univ := by
        ext s
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact hbij.2 s
      have hnodup : (Finset.univ.val.map (fun r => L.entry r r0)).Nodup :=
        Finset.univ.nodup.map hbij.1
      have hset : (⟨Finset.univ.val.map (fun r => L.entry r r0), hnodup⟩ : Finset (Fin n)) =
          Finset.univ := by
        ext s
        simpa [Finset.mem_image] using (Finset.ext_iff.mp hfin s)
      exact congrArg Finset.val hset
    calc
      Finset.univ.val.map γ'
          = (Finset.univ.val.map (fun r => L.entry r r0)).map γ' := by rw [hperm]
      _ = Finset.univ.val.map (fun r => γ' (L.entry r r0)) := by rw [Multiset.map_map]; rfl
      _ = Finset.univ.val.map α' := by congr 1; funext r; exact hcol0 r
  have hM_β : Finset.univ.val.map β' = M := by
    have hbij := L.row_bijective r0
    have hperm : Finset.univ.val.map (fun c => L.entry r0 c) = Finset.univ.val := by
      have hfin : Finset.univ.image (fun c => L.entry r0 c) = Finset.univ := by
        ext s
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact hbij.2 s
      have hnodup : (Finset.univ.val.map (fun c => L.entry r0 c)).Nodup :=
        Finset.univ.nodup.map hbij.1
      have hset : (⟨Finset.univ.val.map (fun c => L.entry r0 c), hnodup⟩ : Finset (Fin n)) =
          Finset.univ := by
        ext s
        simpa [Finset.mem_image] using (Finset.ext_iff.mp hfin s)
      exact congrArg Finset.val hset
    calc
      Finset.univ.val.map β'
          = Finset.univ.val.map (fun c => γ' (L.entry r0 c)) := by
            congr 1; funext c; exact (hrow0 c).symm
      _ = (Finset.univ.val.map (fun c => L.entry r0 c)).map γ' := by rw [Multiset.map_map]; rfl
      _ = Finset.univ.val.map γ' := by rw [hperm]
      _ = M := hM_γ
  have hsum_βγ : (∑ c : Fin n, β' c) = ∑ s : Fin n, γ' s := by
    show (Finset.univ.val.map β').sum = (Finset.univ.val.map γ').sum
    rw [hM_β, hM_γ]
  have hdelta_eq : deltaTarget α' β' γ' = ∑ r : Fin n, α' r := by
    unfold deltaTarget
    rw [hsum_βγ, add_sub_cancel_right]
  rw [hdelta_eq]
  -- Step 3: H = image of α' is a finite subgroup of A with uniform multiplicity k = M.count 0.
  let H : Finset A := Finset.univ.image α'
  let k : ℕ := M.count 0
  have h0_mem_H : (0 : A) ∈ H := Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, hα0⟩
  have hmem_M_iff : ∀ x : A, x ∈ M ↔ x ∈ H := by
    intro x
    simp [M, H]
  have hk_pos : 0 < k := by
    exact Multiset.count_pos.mpr ((hmem_M_iff 0).mpr h0_mem_H)
  have htrans_M : ∀ a ∈ H, M.map (a + ·) = M := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    have hbij := L.row_bijective r
    have hperm : Finset.univ.val.map (fun c => L.entry r c) = Finset.univ.val := by
      have hfin : Finset.univ.image (fun c => L.entry r c) = Finset.univ := by
        ext s
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact hbij.2 s
      have hnodup : (Finset.univ.val.map (fun c => L.entry r c)).Nodup :=
        Finset.univ.nodup.map hbij.1
      have hset : (⟨Finset.univ.val.map (fun c => L.entry r c), hnodup⟩ : Finset (Fin n)) =
          Finset.univ := by
        ext s
        simpa [Finset.mem_image] using (Finset.ext_iff.mp hfin s)
      exact congrArg Finset.val hset
    calc
      M.map (α' r + ·)
          = (Finset.univ.val.map β').map (α' r + ·) := by rw [hM_β]
      _ = Finset.univ.val.map (fun c => α' r + β' c) := by rw [Multiset.map_map]; rfl
      _ = Finset.univ.val.map (fun c => γ' (L.entry r c)) := by
            congr 1; funext c; exact (hzd' r c).symm
      _ = (Finset.univ.val.map (fun c => L.entry r c)).map γ' := by rw [Multiset.map_map]; rfl
      _ = Finset.univ.val.map γ' := by rw [hperm]
      _ = M := hM_γ
  have hcount_shift : ∀ a ∈ H, ∀ b : A, M.count (a + b) = M.count b := by
    intro a ha b
    have h := congrArg (fun ms => Multiset.count (a + b) ms) (htrans_M a ha).symm
    have hmap_cnt : ∀ (s : Multiset A), Multiset.count (a + b) (s.map (a + ·)) = Multiset.count b s := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x xs ih =>
        rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
        congr 1
        simp
    rw [hmap_cnt M] at h
    exact h
  have hcount_eq_k : ∀ a ∈ H, M.count a = k := by
    intro a ha
    simpa [k] using hcount_shift a ha 0
  have hH_add : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H := by
    intro a ha b hb
    rw [← hmem_M_iff, ← Multiset.count_pos, hcount_shift a ha b, hcount_eq_k b hb]
    exact hk_pos
  have hH_neg : ∀ a ∈ H, -a ∈ H := by
    intro a ha
    have himg_sub : H.image (a + ·) ⊆ H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      exact hH_add a ha b hb
    have himg_card : (H.image (a + ·)).card = H.card :=
      Finset.card_image_of_injective H (add_right_injective a)
    have himg_eq : H.image (a + ·) = H := Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
    have h0_img : (0 : A) ∈ H.image (a + ·) := by rw [himg_eq]; exact h0_mem_H
    rcases Finset.mem_image.mp h0_img with ⟨b, hb, hab⟩
    have hba : -a = b := eq_neg_of_add_eq_zero_right hab |>.symm
    rw [hba]
    exact hb
  -- Step 4: Counting elements gives n = H.card * k, so H.card is odd.
  have hcard_M : M.card = H.card * k := by
    have hsum_cnt : M.card = ∑ a ∈ H, M.count a := by
      have hnd : M.toFinset = H := by
        ext x
        simp [hmem_M_iff]
      rw [← hnd, Multiset.toFinset_sum_count_eq]
    rw [hsum_cnt]
    calc
      ∑ a ∈ H, M.count a = ∑ _a ∈ H, k := Finset.sum_congr rfl hcount_eq_k
      _ = H.card * k := by simp
  have hn_eq : n = H.card * k := by
    have h1 : M.card = n := by simp [M]
    omega
  have hH_odd : Odd H.card := by
    rcases hodd with ⟨m, hm⟩
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨t, ht⟩
    rw [ht] at hn_eq
    have hev : (t + t) * k = 2 * (t * k) := by ring
    omega
  -- Step 5: S = ∑_{h ∈ H} h lies in H, so translation by S gives |H|•S = 0, negation gives 2•S = 0 ⇒ S = 0.
  let S : A := ∑ h ∈ H, h
  have hS_mem : S ∈ H := by
    have hsum_closed : ∀ T : Finset A, (∀ x ∈ T, x ∈ H) → ∑ x ∈ T, x ∈ H := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simpa using h0_mem_H
      | insert a s ha ih =>
        intro hsub
        rw [Finset.sum_insert ha]
        exact hH_add a (hsub a (Finset.mem_insert_self a s)) _
          (ih (fun x hx => hsub x (Finset.mem_insert_of_mem hx)))
    exact hsum_closed H (fun _ h => h)
  have hcardS : H.card • S = 0 := by
    have himg_sub : H.image (S + ·) ⊆ H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      exact hH_add S hS_mem b hb
    have himg_eq : H.image (S + ·) = H :=
      Finset.eq_of_subset_of_card_le himg_sub
        (Finset.card_image_of_injective H (add_right_injective S)).ge
    have hshift : S = H.card • S + S := by
      calc
        S = ∑ x ∈ H, x := rfl
        _ = ∑ x ∈ H.image (S + ·), x := by rw [himg_eq]
        _ = ∑ h ∈ H, (S + h) := Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)
        _ = (∑ _h ∈ H, S) + ∑ h ∈ H, h := Finset.sum_add_distrib
        _ = H.card • S + S := by simp [S]
    have hshift' : 0 + S = H.card • S + S := by simpa using hshift
    exact (add_right_cancel hshift').symm
  have h2S : (2 : ℕ) • S = 0 := by
    have himg_sub : H.image Neg.neg ⊆ H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      exact hH_neg b hb
    have himg_eq : H.image Neg.neg = H :=
      Finset.eq_of_subset_of_card_le himg_sub
        (Finset.card_image_of_injective H neg_injective).ge
    have hneg_sum : -S = S := by
      calc
        -S = ∑ h ∈ H, -h := by rw [Finset.sum_neg_distrib]
        _ = ∑ x ∈ H.image Neg.neg, x :=
          (Finset.sum_image (f := id) (fun _ _ _ _ h => neg_injective h)).symm
        _ = ∑ x ∈ H, x := by rw [himg_eq]
    rw [two_nsmul]
    nth_rw 2 [← hneg_sum]
    exact add_neg_cancel S
  have hsum_H_zero : ∑ h ∈ H, h = (0 : A) := by
    change S = 0
    rcases hH_odd with ⟨m, hm⟩
    rw [hm, add_nsmul, one_nsmul, mul_nsmul, h2S, smul_zero, zero_add] at hcardS
    exact hcardS
  -- Finally, ∑ r, α' r = M.sum = ∑ h ∈ H, M.count h • h = k • (∑ h ∈ H, h) = 0.
  have hM_sum : (∑ r : Fin n, α' r) = M.sum := rfl
  rw [hM_sum]
  have hM_sum_H : M.sum = ∑ h ∈ H, M.count h • h := by
    have hnd : M.toFinset = H := by
      ext x
      simp [hmem_M_iff]
    rw [← hnd]
    have hgen : ∀ (ms : Multiset A), ms.sum = ∑ x ∈ ms.toFinset, Multiset.count x ms • x := by
      intro ms
      induction ms using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        by_cases has : a ∈ s
        · have hto : (a ::ₘ s).toFinset = s.toFinset := by
            ext x
            simp only [Multiset.mem_toFinset, Multiset.mem_cons]
            exact ⟨fun h => h.elim (fun hx => hx ▸ has) id, Or.inr⟩
          rw [Multiset.sum_cons, hto, ih]
          rw [← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr has)]
          rw [← Finset.add_sum_erase _ (fun x => Multiset.count x (a ::ₘ s) • x)
            (Multiset.mem_toFinset.mpr has)]
          have hcnt_a : Multiset.count a (a ::ₘ s) • a = a + Multiset.count a s • a := by
            rw [Multiset.count_cons_self, succ_nsmul']
          rw [hcnt_a, add_assoc]
          congr 1
          congr 1
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
          rw [Multiset.count_cons_of_ne hxa]
        · have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
            ext x; simp
          rw [Multiset.sum_cons, hto, Finset.sum_insert (by simp [has]), ih]
          have hcnt_a : Multiset.count a (a ::ₘ s) • a = a := by
            rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr has, zero_add, one_nsmul]
          rw [hcnt_a]
          congr 1
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxa : x ≠ a := fun h => has (h ▸ Multiset.mem_toFinset.mp hx)
          rw [Multiset.count_cons_of_ne hxa]
    exact hgen M
  rw [hM_sum_H]
  calc
    ∑ h ∈ H, M.count h • h = ∑ h ∈ H, k • h := Finset.sum_congr rfl (fun h hh => by rw [hcount_eq_k h hh])
    _ = k • ∑ h ∈ H, h := (Finset.smul_sum).symm
    _ = k • (0 : A) := by rw [hsum_H_zero]
    _ = 0 := smul_zero k

/-! ## Exact Mod-4 Minimum $\mathbb{Z}_2$-Defect Law -/

private theorem linear_ge_of_endpoints {a b t A B C : ℤ}
    (hat : a ≤ t) (htb : t ≤ b) (ha : C ≤ A * a + B) (hb : C ≤ A * b + B) :
    C ≤ A * t + B := by
  by_cases hA : 0 ≤ A
  · nlinarith
  · nlinarith

/-- Box-corner bound: for $n \ge 3$ and $(x, y, z) \in [1, n]^2 \times [1, n - 2]$,
$f_n(x, y, z) \ge 2n$. -/
private theorem defectQuad_box_ge {n x y z : ℤ} (hn : 3 ≤ n)
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hz1 : 1 ≤ z) (hzn : z ≤ n - 2) :
    2 * n ≤ defectQuad n x y z := by
  have hx_end : ∀ X : ℤ, (X = 1 ∨ X = n) → 2 * n ≤ defectQuad n X y z := by
    intro X hX
    have hy_end : ∀ Y : ℤ, (Y = 1 ∨ Y = n) → 2 * n ≤ defectQuad n X Y z := by
      intro Y hY
      have hz_end : ∀ Z : ℤ, (Z = 1 ∨ Z = n - 2) → 2 * n ≤ defectQuad n X Y Z := by
        intro Z hZ
        unfold defectQuad
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> rcases hZ with rfl | rfl <;>
          nlinarith
      have hlin : ∀ t : ℤ, defectQuad n X Y t = (n - X - Y) * t + (n * (X + Y) - X * Y) := by
        intro t; unfold defectQuad; ring
      rw [hlin z]
      exact linear_ge_of_endpoints hz1 hzn
        (by rw [← hlin 1]; exact hz_end 1 (Or.inl rfl))
        (by rw [← hlin (n - 2)]; exact hz_end (n - 2) (Or.inr rfl))
    have hlin : ∀ t : ℤ, defectQuad n X t z = (n - X - z) * t + (n * (X + z) - X * z) := by
      intro t; unfold defectQuad; ring
    rw [hlin y]
    exact linear_ge_of_endpoints hy1 hyn
      (by rw [← hlin 1]; exact hy_end 1 (Or.inl rfl))
      (by rw [← hlin n]; exact hy_end n (Or.inr rfl))
  have hlin : ∀ t : ℤ, defectQuad n t y z = (n - y - z) * t + (n * (y + z) - y * z) := by
    intro t; unfold defectQuad; ring
  rw [hlin x]
  exact linear_ge_of_endpoints hx1 hxn
    (by rw [← hlin 1]; exact hx_end 1 (Or.inl rfl))
    (by rw [← hlin n]; exact hx_end n (Or.inr rfl))

/-- Isolated helper for sorted odd `(X, Y, Z)` in the negative-product orthant. -/
private theorem defectQuad_sorted_bound {n X Y Z M : ℤ}
    (hn3 : 3 ≤ n) (hX1 : 1 ≤ X) (hXY : X ≤ Y) (hYZ : Y ≤ Z) (hZn : Z ≤ n)
    (hXo : X % 2 = 1) (hYo : Y % 2 = 1) (hZo : Z % 2 = 1)
    (hnot111 : n % 4 ≠ 1 → ¬ (X = 1 ∧ Y = 1 ∧ Z = 1))
    (hle : defectQuad n (-X) Y Z ≤ M) :
    (if n % 4 = 1 then n + 1 else 2 * n) ≤ M := by
  have hdecomp : defectQuad n (-X) Y Z = n * (Y - X) + (n - Y) * Z + X * (Y + Z) := by
    unfold defectQuad; ring
  rw [hdecomp] at hle
  split_ifs with h41
  · have t1 : 0 ≤ n * (Y - X) := mul_nonneg (by omega) (by omega)
    have t2 : n - Y ≤ (n - Y) * Z := by
      have : 0 ≤ (n - Y) * (Z - 1) := mul_nonneg (by omega) (by omega)
      linarith
    have t3 : Y + 1 ≤ X * (Y + Z) := by
      have h1' : 0 ≤ (X - 1) * (Y + Z) := mul_nonneg (by omega) (by omega)
      linarith
    linarith
  · by_cases hYX : X = Y
    · subst hYX
      by_cases hX1eq : X = 1
      · subst hX1eq
        have hZ3 : 3 ≤ Z := by
          have hne1 : Z ≠ 1 := fun h => hnot111 h41 ⟨rfl, rfl, h⟩
          omega
        have h3n : 3 * n ≤ n * Z := by
          have : 0 ≤ n * (Z - 3) := mul_nonneg (by omega) (by omega)
          linarith
        linarith
      · have hX3 : 3 ≤ X := by omega
        have h3n : 3 * n ≤ n * Z := by
          have : 0 ≤ n * (Z - 3) := mul_nonneg (by omega) (by omega)
          linarith
        have hX2 : 0 ≤ X * X := mul_nonneg (by omega) (by omega)
        have hid : n * (X - X) + (n - X) * Z + X * (X + Z) = n * Z + X * X := by ring
        linarith
    · have hdiff2 : 2 ≤ Y - X := by omega
      have h2n : 2 * n ≤ n * (Y - X) := by
        have : 0 ≤ n * (Y - X - 2) := mul_nonneg (by omega) (by omega)
        linarith
      have t2 : 0 ≤ (n - Y) * Z := mul_nonneg (by omega) (by omega)
      have t3 : 0 ≤ X * (Y + Z) := mul_nonneg (by omega) (by omega)
      linarith

/-- Four-orthant integer optimization floor behind the mod-4 $\mathbb{Z}_2$-defect dichotomy. -/
theorem defectQuad_max_lower_bound {n U V W M : ℤ}
    (hn3 : 3 ≤ n) (hn_odd : n % 2 = 1)
    (hU_odd : U % 2 = 1) (hV_odd : V % 2 = 1) (hW_odd : W % 2 = 1)
    (hU_le : |U| ≤ n) (hV_le : |V| ≤ n) (hW_le : |W| ≤ n)
    (hmod4 : (U + V + W) % 4 = (3 * n - 2) % 4)
    (h1 : defectQuad n U V W ≤ M)
    (h2 : defectQuad n (-U) (-V) W ≤ M)
    (h3 : defectQuad n (-U) V (-W) ≤ M)
    (h4 : defectQuad n U (-V) (-W) ≤ M) :
    (if n % 4 = 1 then n + 1 else 2 * n) ≤ M := by
  have hU_ne : U ≠ 0 := by omega
  have hV_ne : V ≠ 0 := by omega
  have hW_ne : W ≠ 0 := by omega
  have hU_abs1 : 1 ≤ |U| := by rcases abs_cases U with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hV_abs1 : 1 ≤ |V| := by rcases abs_cases V with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hW_abs1 : 1 ≤ |W| := by rcases abs_cases W with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hUa_odd : |U| % 2 = 1 := by rcases abs_cases U with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hVa_odd : |V| % 2 = 1 := by rcases abs_cases V with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hWa_odd : |W| % 2 = 1 := by rcases abs_cases W with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  -- Case split on sign of U * V * W (8 orthants).
  by_cases hpos : 0 < U * V * W
  · -- In all 4 positive-product orthants, (|U|, |V|, |W|) is one of the 4 evaluated triples.
    have hM_abs : defectQuad n |U| |V| |W| ≤ M := by
      rcases lt_or_gt_of_ne hU_ne with hU | hU <;>
      rcases lt_or_gt_of_ne hV_ne with hV | hV <;>
      rcases lt_or_gt_of_ne hW_ne with hW | hW
      · nlinarith [mul_pos_of_neg_of_neg hU hV]
      · simpa [abs_of_neg hU, abs_of_neg hV, abs_of_pos hW] using h2
      · simpa [abs_of_neg hU, abs_of_pos hV, abs_of_neg hW] using h3
      · nlinarith [mul_neg_of_neg_of_pos hU hV]
      · simpa [abs_of_pos hU, abs_of_neg hV, abs_of_neg hW] using h4
      · nlinarith [mul_neg_of_pos_of_neg hU hV]
      · nlinarith [mul_pos hU hV]
      · simpa [abs_of_pos hU, abs_of_pos hV, abs_of_pos hW] using h1
    have hnot_all_n : ¬ (|U| = n ∧ |V| = n ∧ |W| = n) := by
      rintro ⟨hUn, hVn, hWn⟩
      rcases lt_or_gt_of_ne hU_ne with hU | hU <;>
      rcases lt_or_gt_of_ne hV_ne with hV | hV <;>
      rcases lt_or_gt_of_ne hW_ne with hW | hW
      · nlinarith [mul_pos_of_neg_of_neg hU hV]
      · rw [abs_of_neg hU] at hUn; rw [abs_of_neg hV] at hVn; rw [abs_of_pos hW] at hWn; omega
      · rw [abs_of_neg hU] at hUn; rw [abs_of_pos hV] at hVn; rw [abs_of_neg hW] at hWn; omega
      · nlinarith [mul_neg_of_neg_of_pos hU hV]
      · rw [abs_of_pos hU] at hUn; rw [abs_of_neg hV] at hVn; rw [abs_of_neg hW] at hWn; omega
      · nlinarith [mul_neg_of_pos_of_neg hU hV]
      · nlinarith [mul_pos hU hV]
      · rw [abs_of_pos hU] at hUn; rw [abs_of_pos hV] at hVn; rw [abs_of_pos hW] at hWn; omega
    have h2n : 2 * n ≤ defectQuad n |U| |V| |W| := by
      by_cases hWlt : |W| ≤ n - 2
      · exact defectQuad_box_ge hn3 hU_abs1 hU_le hV_abs1 hV_le hW_abs1 hWlt
      · by_cases hVlt : |V| ≤ n - 2
        · have hsym : defectQuad n |U| |V| |W| = defectQuad n |U| |W| |V| := by
            unfold defectQuad; ring
          rw [hsym]
          exact defectQuad_box_ge hn3 hU_abs1 hU_le hW_abs1 hW_le hV_abs1 hVlt
        · have hUlt : |U| ≤ n - 2 := by omega
          have hsym : defectQuad n |U| |V| |W| = defectQuad n |W| |V| |U| := by
            unfold defectQuad; ring
          rw [hsym]
          exact defectQuad_box_ge hn3 hW_abs1 hW_le hV_abs1 hV_le hU_abs1 hUlt
    split_ifs <;> omega
  · -- Negative-product orthants: all 3 single-minus triples of (|U|, |V|, |W|) are ≤ M.
    have hneg : U * V * W < 0 := by
      have hne0 : U * V * W ≠ 0 := mul_ne_zero (mul_ne_zero hU_ne hV_ne) hW_ne
      omega
    have hm1 : defectQuad n (-|U|) |V| |W| ≤ M := by
      rcases lt_or_gt_of_ne hU_ne with hU | hU <;>
      rcases lt_or_gt_of_ne hV_ne with hV | hV <;>
      rcases lt_or_gt_of_ne hW_ne with hW | hW
      · simpa [abs_of_neg hU, abs_of_neg hV, abs_of_neg hW] using h4
      · exact (lt_asymm hneg (mul_pos (mul_pos_of_neg_of_neg hU hV) hW)).elim
      · exact (lt_asymm hneg (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hU hV) hW)).elim
      · simpa [abs_of_neg hU, abs_of_pos hV, abs_of_pos hW] using h1
      · exact (lt_asymm hneg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hU hV) hW)).elim
      · simpa [abs_of_pos hU, abs_of_neg hV, abs_of_pos hW] using h2
      · simpa [abs_of_pos hU, abs_of_pos hV, abs_of_neg hW] using h3
      · exact (lt_asymm hneg (mul_pos (mul_pos hU hV) hW)).elim
    have hm2 : defectQuad n |U| (-|V|) |W| ≤ M := by
      rcases lt_or_gt_of_ne hU_ne with hU | hU <;>
      rcases lt_or_gt_of_ne hV_ne with hV | hV <;>
      rcases lt_or_gt_of_ne hW_ne with hW | hW
      · simpa [abs_of_neg hU, abs_of_neg hV, abs_of_neg hW] using h3
      · exact (lt_asymm hneg (mul_pos (mul_pos_of_neg_of_neg hU hV) hW)).elim
      · exact (lt_asymm hneg (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hU hV) hW)).elim
      · simpa [abs_of_neg hU, abs_of_pos hV, abs_of_pos hW] using h2
      · exact (lt_asymm hneg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hU hV) hW)).elim
      · simpa [abs_of_pos hU, abs_of_neg hV, abs_of_pos hW] using h1
      · simpa [abs_of_pos hU, abs_of_pos hV, abs_of_neg hW] using h4
      · exact (lt_asymm hneg (mul_pos (mul_pos hU hV) hW)).elim
    have hm3 : defectQuad n |U| |V| (-|W|) ≤ M := by
      rcases lt_or_gt_of_ne hU_ne with hU | hU <;>
      rcases lt_or_gt_of_ne hV_ne with hV | hV <;>
      rcases lt_or_gt_of_ne hW_ne with hW | hW
      · simpa [abs_of_neg hU, abs_of_neg hV, abs_of_neg hW] using h2
      · exact (lt_asymm hneg (mul_pos (mul_pos_of_neg_of_neg hU hV) hW)).elim
      · exact (lt_asymm hneg (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hU hV) hW)).elim
      · simpa [abs_of_neg hU, abs_of_pos hV, abs_of_pos hW] using h3
      · exact (lt_asymm hneg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hU hV) hW)).elim
      · simpa [abs_of_pos hU, abs_of_neg hV, abs_of_pos hW] using h4
      · simpa [abs_of_pos hU, abs_of_pos hV, abs_of_neg hW] using h1
      · exact (lt_asymm hneg (mul_pos (mul_pos hU hV) hW)).elim
    have hnot111_abs : n % 4 ≠ 1 → ¬ (|U| = 1 ∧ |V| = 1 ∧ |W| = 1) := by
      intro h41 ⟨hU1, hV1, hW1⟩
      rcases lt_or_gt_of_ne hU_ne with hU | hU <;>
      rcases lt_or_gt_of_ne hV_ne with hV | hV <;>
      rcases lt_or_gt_of_ne hW_ne with hW | hW
      · rw [abs_of_neg hU] at hU1; rw [abs_of_neg hV] at hV1; rw [abs_of_neg hW] at hW1; omega
      · exact (lt_asymm hneg (mul_pos (mul_pos_of_neg_of_neg hU hV) hW)).elim
      · exact (lt_asymm hneg (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hU hV) hW)).elim
      · rw [abs_of_neg hU] at hU1; rw [abs_of_pos hV] at hV1; rw [abs_of_pos hW] at hW1; omega
      · exact (lt_asymm hneg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hU hV) hW)).elim
      · rw [abs_of_pos hU] at hU1; rw [abs_of_neg hV] at hV1; rw [abs_of_pos hW] at hW1; omega
      · rw [abs_of_pos hU] at hU1; rw [abs_of_pos hV] at hV1; rw [abs_of_neg hW] at hW1; omega
      · exact (lt_asymm hneg (mul_pos (mul_pos hU hV) hW)).elim
    -- Pick the minimum of |U|, |V|, |W| and put the minus sign on it!
    by_cases hUV : |U| ≤ |V|
    · by_cases hUW : |U| ≤ |W|
      · by_cases hVW : |V| ≤ |W|
        · exact defectQuad_sorted_bound hn3 hU_abs1 hUV hVW hW_le hUa_odd hVa_odd hWa_odd hnot111_abs hm1
        · exact defectQuad_sorted_bound hn3 hU_abs1 hUW (le_of_not_ge hVW) hV_le hUa_odd hWa_odd hVa_odd
            (fun h41 ⟨a, b, c⟩ => hnot111_abs h41 ⟨a, c, b⟩)
            (by convert hm1 using 1; unfold defectQuad; ring)
      · exact defectQuad_sorted_bound hn3 hW_abs1 (le_of_not_ge hUW) hUV hV_le hWa_odd hUa_odd hVa_odd
          (fun h41 ⟨a, b, c⟩ => hnot111_abs h41 ⟨b, c, a⟩)
          (by convert hm3 using 1; unfold defectQuad; ring)
    · by_cases hVW : |V| ≤ |W|
      · by_cases hUW : |U| ≤ |W|
        · exact defectQuad_sorted_bound hn3 hV_abs1 (le_of_not_ge hUV) hUW hW_le hVa_odd hUa_odd hWa_odd
            (fun h41 ⟨a, b, c⟩ => hnot111_abs h41 ⟨b, a, c⟩)
            (by convert hm2 using 1; unfold defectQuad; ring)
        · exact defectQuad_sorted_bound hn3 hV_abs1 hVW (le_of_not_ge hUW) hU_le hVa_odd hWa_odd hUa_odd
            (fun h41 ⟨a, b, c⟩ => hnot111_abs h41 ⟨c, a, b⟩)
            (by convert hm2 using 1; unfold defectQuad; ring)
      · exact defectQuad_sorted_bound hn3 hW_abs1 (le_of_not_ge hVW) (le_of_not_ge hUV) hU_le
          hWa_odd hVa_odd hUa_odd
          (fun h41 ⟨a, b, c⟩ => hnot111_abs h41 ⟨c, b, a⟩)
          (by convert hm3 using 1; unfold defectQuad; ring)

/-- **Mod-4 $\mathbb{Z}_2$-Defect Dichotomy (Unconditional Lower Bound):**
For every odd order $n \ge 1$, every $n \times n$ Latin square $L$, and every
$\alpha, \beta, \gamma : \mathrm{Fin}\, n \to \mathbb{Z}_2$ with $K = 1$,
$D_{\min}^{\mathbb{Z}_2}(n) \le D(L; \alpha, \beta, \gamma)$. -/
theorem z2_defect_lower_bound {n : ℕ} (hodd : Odd n)
    (L : LatinSquare n) (α β γ : Fin n → ZMod 2)
    (hK : z2TargetOdd α β γ) :
    minZ2Defect n ≤ z2DefectCount L α β γ := by
  by_cases hn1 : n = 1
  · subst hn1
    have hdef : α 0 + β 0 ≠ γ (L.entry 0 0) := by
      have hL0 : L.entry 0 0 = 0 := Fin.eq_zero _
      rw [hL0]
      unfold z2TargetOdd deltaTarget at hK
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hK
      intro heq
      rw [heq, sub_self] at hK
      exact zero_ne_one hK
    have hmem : ((0 : Fin 1), (0 : Fin 1)) ∈
        (Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun p => α p.1 + β p.2 ≠ γ (L.entry p.1 p.2)) := by
      simp [hdef]
    have hpos : 0 < z2DefectCount L α β γ := Finset.card_pos.mpr ⟨(0, 0), hmem⟩
    have hmin1 : minZ2Defect 1 = 1 := by decide
    omega
  · have hn3 : 3 ≤ n := by rcases hodd with ⟨m, rfl⟩; omega
    -- Count support sizes a1, b1, c1 and block counts x, y, z, w.
    let A0 : Finset (Fin n) := Finset.univ.filter (fun r => α r = 0)
    let A1 : Finset (Fin n) := Finset.univ.filter (fun r => α r = 1)
    let B0 : Finset (Fin n) := Finset.univ.filter (fun c => β c = 0)
    let B1 : Finset (Fin n) := Finset.univ.filter (fun c => β c = 1)
    let C1 : Finset (Fin n) := Finset.univ.filter (fun s => γ s = 1)
    have hZ2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    have hA_part : A0.card + A1.card = n := by
      have hd : Disjoint A0 A1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by rw [h0] at h1; exact zero_ne_one h1)
      have hu : A0 ∪ A1 = Finset.univ := by
        ext r; simp only [A0, A1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hZ2 (α r)
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
    have hB_part : B0.card + B1.card = n := by
      have hd : Disjoint B0 B1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by rw [h0] at h1; exact zero_ne_one h1)
      have hu : B0 ∪ B1 = Finset.univ := by
        ext c; simp only [B0, B1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hZ2 (β c)
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
    let C0 : Finset (Fin n) := Finset.univ.filter (fun s => γ s = 0)
    have hC_part : C0.card + C1.card = n := by
      have hd : Disjoint C0 C1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by rw [h0] at h1; exact zero_ne_one h1)
      have hu : C0 ∪ C1 = Finset.univ := by
        ext s; simp only [C0, C1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hZ2 (γ s)
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
    let x := ((A0 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1)).card
    let y := ((A0 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 1)).card
    let z := ((A1 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1)).card
    let w := ((A1 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 1)).card
    let y' := ((A0 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 0)).card
    let z' := ((A1 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 0)).card
    -- Row-sum identities: each row has exactly C1.card cells with γ(L r c) = 1.
    have hrow_cnt : ∀ r : Fin n,
        ((Finset.univ : Finset (Fin n)).filter (fun c => γ (L.entry r c) = 1)).card = C1.card := by
      intro r
      refine Finset.card_bij (fun c _ => L.entry r c) ?_ ?_ ?_
      · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; simp [C1, hc]
      · intro c₁ _ c₂ _ h; exact L.row_injective r h
      · intro s hs
        simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨c, hc⟩ := L.row_surjective r s
        exact ⟨c, by simp [hc, hs], hc⟩
    have hcol_cnt : ∀ c : Fin n,
        ((Finset.univ : Finset (Fin n)).filter (fun r => γ (L.entry r c) = 1)).card = C1.card := by
      intro c
      refine Finset.card_bij (fun r _ => L.entry r c) ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; simp [C1, hr]
      · intro r₁ _ r₂ _ h; exact L.col_injective c h
      · intro s hs
        simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨r, hr⟩ := L.col_surjective c s
        exact ⟨r, by simp [hr, hs], hr⟩
    have hxy : x + y = A0.card * C1.card := by
      have hdisj : Disjoint ((A0 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1))
          ((A0 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 1)) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, B0, B1, Finset.mem_univ, true_and] at h1 h2
        rw [h1.1.2] at h2
        exact zero_ne_one h2.1.2
      have hu : ((A0 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1)) ∪
          ((A0 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 1)) =
          (A0 ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p => γ (L.entry p.1 p.2) = 1) := by
        ext ⟨r, c⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, B0, B1, Finset.mem_univ,
          true_and]
        rcases hZ2 (β c) with hc | hc <;> simp [hc]
      show ((A0 ×ˢ B0).filter _).card + ((A0 ×ˢ B1).filter _).card = A0.card * C1.card
      rw [← Finset.card_union_of_disjoint hdisj, hu]
      rw [Finset.card_filter, Finset.sum_product]
      simp only [← Finset.card_filter, hrow_cnt, Finset.sum_const, smul_eq_mul]
    have hzw : z + w = A1.card * C1.card := by
      have hdisj : Disjoint ((A1 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1))
          ((A1 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 1)) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, B0, B1, Finset.mem_univ, true_and] at h1 h2
        rw [h1.1.2] at h2
        exact zero_ne_one h2.1.2
      have hu : ((A1 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1)) ∪
          ((A1 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 1)) =
          (A1 ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p => γ (L.entry p.1 p.2) = 1) := by
        ext ⟨r, c⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, B0, B1, Finset.mem_univ,
          true_and]
        rcases hZ2 (β c) with hc | hc <;> simp [hc]
      show ((A1 ×ˢ B0).filter _).card + ((A1 ×ˢ B1).filter _).card = A1.card * C1.card
      rw [← Finset.card_union_of_disjoint hdisj, hu]
      rw [Finset.card_filter, Finset.sum_product]
      simp only [← Finset.card_filter, hrow_cnt, Finset.sum_const, smul_eq_mul]
    have hxz : x + z = B0.card * C1.card := by
      have hdisj : Disjoint ((A0 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1))
          ((A1 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1)) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, A0, A1, Finset.mem_univ, true_and] at h1 h2
        rw [h1.1.1] at h2
        exact zero_ne_one h2.1.1
      have hu : ((A0 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1)) ∪
          ((A1 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1)) =
          ((Finset.univ : Finset (Fin n)) ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1) := by
        ext ⟨r, c⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, A0, A1, Finset.mem_univ,
          true_and]
        rcases hZ2 (α r) with hr | hr <;> simp [hr]
      show ((A0 ×ˢ B0).filter _).card + ((A1 ×ˢ B0).filter _).card = B0.card * C1.card
      rw [← Finset.card_union_of_disjoint hdisj, hu]
      rw [Finset.card_filter, Finset.sum_product_right]
      simp only [← Finset.card_filter, hcol_cnt, Finset.sum_const, smul_eq_mul]
    have hyy' : y + y' = A0.card * B1.card := by
      have hdisj : Disjoint ((A0 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 1))
          ((A0 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 0)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h0 => by rw [h0] at h1; exact zero_ne_one h1)
      have hu : ((A0 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 1)) ∪
          ((A0 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 0)) = A0 ×ˢ B1 := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        rcases hZ2 (γ (L.entry p.1 p.2)) with h | h <;> simp [h]
      show ((A0 ×ˢ B1).filter _).card + ((A0 ×ˢ B1).filter _).card = A0.card * B1.card
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_product]
    have hzz' : z + z' = A1.card * B0.card := by
      have hdisj : Disjoint ((A1 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1))
          ((A1 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 0)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h0 => by rw [h0] at h1; exact zero_ne_one h1)
      have hu : ((A1 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1)) ∪
          ((A1 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 0)) = A1 ×ˢ B0 := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        rcases hZ2 (γ (L.entry p.1 p.2)) with h | h <;> simp [h]
      show ((A1 ×ˢ B0).filter _).card + ((A1 ×ˢ B0).filter _).card = A1.card * B0.card
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_product]
    -- Total defect count D = x + y' + z' + w.
    have hD_eq : z2DefectCount L α β γ = x + y' + z' + w := by
      let S00 := (A0 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 1)
      let S01 := (A0 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 0)
      let S10 := (A1 ×ˢ B0).filter (fun p => γ (L.entry p.1 p.2) = 0)
      let S11 := (A1 ×ˢ B1).filter (fun p => γ (L.entry p.1 p.2) = 1)
      have hU : (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => α p.1 + β p.2 ≠ γ (L.entry p.1 p.2)) = ((S00 ∪ S01) ∪ S10) ∪ S11 := by
        ext ⟨r, c⟩
        simp only [S00, S01, S10, S11, A0, A1, B0, B1, Finset.mem_union, Finset.mem_filter,
          Finset.mem_product, Finset.mem_univ, true_and]
        rcases hZ2 (α r) with hr | hr <;> rcases hZ2 (β c) with hc | hc <;>
          rcases hZ2 (γ (L.entry r c)) with hg | hg <;> (simp [hr, hc, hg]; try decide)
      have hd1 : Disjoint S00 S01 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [S00, S01, B0, B1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
        rw [h1.1.2] at h2; exact zero_ne_one h2.1.2
      have hd2 : Disjoint (S00 ∪ S01) S10 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [S00, S01, S10, A0, A1, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at h1 h2
        rcases h1 with h1 | h1
        · rw [h1.1.1] at h2; exact zero_ne_one h2.1.1
        · rw [h1.1.1] at h2; exact zero_ne_one h2.1.1
      have hd3 : Disjoint ((S00 ∪ S01) ∪ S10) S11 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [S00, S01, S10, S11, A0, A1, B0, B1, Finset.mem_union, Finset.mem_filter,
          Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with (h1 | h1) | h1
        · rw [h1.1.1] at h2; exact zero_ne_one h2.1.1
        · rw [h1.1.1] at h2; exact zero_ne_one h2.1.1
        · rw [h1.1.2] at h2; exact zero_ne_one h2.1.2
      unfold z2DefectCount
      rw [hU, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1]
    -- Parity of a1 + b1 + c1 from z2TargetOdd:
    have hsum_z2 : ∀ f : Fin n → ZMod 2,
        (∑ i : Fin n, f i) = (((Finset.univ.filter (fun i => f i = 1)).card : ℕ) : ZMod 2) := by
      intro f
      calc
        ∑ i : Fin n, f i = ∑ i : Fin n, (if f i = 1 then (1 : ZMod 2) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hZ2 (f i) with h | h <;> simp [h]
        _ = _ := by simp
    have hpar_odd : (A1.card + B1.card + C1.card) % 2 = 1 := by
      unfold z2TargetOdd deltaTarget at hK
      rw [hsum_z2 α, hsum_z2 β, hsum_z2 γ] at hK
      have hsub_eq_add : ∀ u v : ZMod 2, u - v = u + v := by decide
      rw [hsub_eq_add] at hK
      have hcast : (((A1.card + B1.card + C1.card : ℕ) : ZMod 2)) = (1 : ZMod 2) := by
        push_cast; exact hK
      have hne0 : (((A1.card + B1.card + C1.card : ℕ) : ZMod 2)) ≠ 0 := by
        rw [hcast]; exact one_ne_zero
      have hndiv : ¬ (2 ∣ (A1.card + B1.card + C1.card)) := by
        rwa [← ZMod.natCast_eq_zero_iff]
      omega
    -- Translate to ℤ with U = a0 - a1, V = b0 - b1, W = c0 - c1!
    let nz : ℤ := (n : ℤ)
    let U : ℤ := (A0.card : ℤ) - (A1.card : ℤ)
    let V : ℤ := (B0.card : ℤ) - (B1.card : ℤ)
    let W : ℤ := (C0.card : ℤ) - (C1.card : ℤ)
    have ha0_eq : (A0.card : ℤ) = nz - (A1.card : ℤ) := by dsimp only [nz]; omega
    have hb0_eq : (B0.card : ℤ) = nz - (B1.card : ℤ) := by dsimp only [nz]; omega
    have hc0_eq : (C0.card : ℤ) = nz - (C1.card : ℤ) := by dsimp only [nz]; omega
    have hD_int : (z2DefectCount L α β γ : ℤ) = (x : ℤ) + y' + z' + w := by exact_mod_cast hD_eq
    have hy_eq : (y : ℤ) = (A0.card : ℤ) * C1.card - x := by
      have : (x : ℤ) + y = (A0.card : ℤ) * C1.card := by exact_mod_cast hxy
      linarith
    have hz_eq : (z : ℤ) = (B0.card : ℤ) * C1.card - x := by
      have : (x : ℤ) + z = (B0.card : ℤ) * C1.card := by exact_mod_cast hxz
      linarith
    have hw_eq : (w : ℤ) = (A1.card : ℤ) * C1.card - z := by
      have : (z : ℤ) + w = (A1.card : ℤ) * C1.card := by exact_mod_cast hzw
      linarith
    have hy'_eq : (y' : ℤ) = (A0.card : ℤ) * B1.card - y := by
      have : (y : ℤ) + y' = (A0.card : ℤ) * B1.card := by exact_mod_cast hyy'
      linarith
    have hz'_eq : (z' : ℤ) = (A1.card : ℤ) * B0.card - z := by
      have : (z : ℤ) + z' = (A1.card : ℤ) * B0.card := by exact_mod_cast hzz'
      linarith
    have hq1 : defectQuad nz U V W ≤ 2 * (z2DefectCount L α β γ : ℤ) := by
      have hid : 2 * (z2DefectCount L α β γ : ℤ) - defectQuad nz U V W = 8 * (w : ℤ) := by
        dsimp only [defectQuad, U, V, W]
        rw [hD_int, hy'_eq, hz'_eq, hw_eq, hy_eq, hz_eq, ha0_eq, hb0_eq, hc0_eq]
        ring
      omega
    have hq2 : defectQuad nz (-U) (-V) W ≤ 2 * (z2DefectCount L α β γ : ℤ) := by
      have hid : 2 * (z2DefectCount L α β γ : ℤ) - defectQuad nz (-U) (-V) W = 8 * (x : ℤ) := by
        dsimp only [defectQuad, U, V, W]
        rw [hD_int, hy'_eq, hz'_eq, hw_eq, hy_eq, hz_eq, ha0_eq, hb0_eq, hc0_eq]
        ring
      omega
    have hq3 : defectQuad nz (-U) V (-W) ≤ 2 * (z2DefectCount L α β γ : ℤ) := by
      have hid : 2 * (z2DefectCount L α β γ : ℤ) - defectQuad nz (-U) V (-W) = 8 * (y' : ℤ) := by
        dsimp only [defectQuad, U, V, W]
        rw [hD_int, hy'_eq, hz'_eq, hw_eq, hy_eq, hz_eq, ha0_eq, hb0_eq, hc0_eq]
        ring
      omega
    have hq4 : defectQuad nz U (-V) (-W) ≤ 2 * (z2DefectCount L α β γ : ℤ) := by
      have hid : 2 * (z2DefectCount L α β γ : ℤ) - defectQuad nz U (-V) (-W) = 8 * (z' : ℤ) := by
        dsimp only [defectQuad, U, V, W]
        rw [hD_int, hy'_eq, hz'_eq, hw_eq, hy_eq, hz_eq, ha0_eq, hb0_eq, hc0_eq]
        ring
      omega
    have hnz_odd : nz % 2 = 1 := by rcases hodd with ⟨m, rfl⟩; dsimp only [nz]; omega
    have hbound := defectQuad_max_lower_bound
      (n := nz) (U := U) (V := V) (W := W) (M := 2 * (z2DefectCount L α β γ : ℤ))
      (by dsimp only [nz]; omega) hnz_odd
      (by dsimp only [U, nz]; omega) (by dsimp only [V, nz]; omega) (by dsimp only [W, nz]; omega)
      (by rw [abs_le]; dsimp only [U, nz]; constructor <;> omega)
      (by rw [abs_le]; dsimp only [V, nz]; constructor <;> omega)
      (by rw [abs_le]; dsimp only [W, nz]; constructor <;> omega)
      (by dsimp only [U, V, W, nz]; omega)
      hq1 hq2 hq3 hq4
    unfold minZ2Defect
    dsimp only [nz] at hbound
    split_ifs at hbound ⊢ with h1 h2 <;> omega

/-! ### Constructive Tightness for All Odd Orders $n \ge 1$ -/

/-- Explicit closed-form Latin square of order $n = 2m + 1$ ($q = m + 1$) realizing exactly
$q = (n + 1)/2$ defects under the block $\mathbb{Z}_2$-colouring. -/
def z2Mod4OneEntry (m : ℕ) (hm : 1 ≤ m) (r c : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  let q := m + 1
  if hr : r.val < q then
    if c.val < q then
      if (r.val + c.val) % q = 0 then
        ⟨m + r.val, by omega⟩
      else
        ⟨(r.val + c.val) % q - 1, by
          have := Nat.mod_lt (r.val + c.val) (by omega : 0 < q); omega⟩
    else
      ⟨m + (r.val + q - (c.val - q + 1)) % q, by
        have := Nat.mod_lt (r.val + q - (c.val - q + 1)) (by omega : 0 < q); omega⟩
  else
    if c.val < q then
      ⟨m + (q - c.val + (r.val - q) + 1) % q, by
        have := Nat.mod_lt (q - c.val + (r.val - q) + 1) (by omega : 0 < q); omega⟩
    else
      ⟨((r.val - q) + (c.val - q)) % m, by
        have := Nat.mod_lt ((r.val - q) + (c.val - q)) (by omega : 0 < m); omega⟩

/-- Helper: modulo-`q` addition cancellation on `[0, q)`. -/
private theorem mod_add_cancel {q a b c : ℕ} (ha : a < q) (hb : b < q) (hc : c < q)
    (h : (a + b) % q = (a + c) % q) : b = c := by
  by_cases h1 : a + b < q <;> by_cases h2 : a + c < q
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- Helper: modulo-`q` subtraction cancellation `(r + q - x) % q = (r + q - y) % q → x = y`. -/
private theorem mod_sub_cancel {q r x y : ℕ} (hr : r < q) (hx1 : 1 ≤ x) (hxq : x < q)
    (hy1 : 1 ≤ y) (hyq : y < q)
    (h : (r + q - x) % q = (r + q - y) % q) : x = y := by
  by_cases h1 : r + q - x < q <;> by_cases h2 : r + q - y < q
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- Helper: `(r + q - x) % q ≠ r` for `r < q` and `1 ≤ x < q`. -/
private theorem mod_sub_ne_self {q r x : ℕ} (hr : r < q) (hx1 : 1 ≤ x) (hxq : x < q) :
    (r + q - x) % q ≠ r := by
  by_cases h1 : r + q - x < q
  · rw [Nat.mod_eq_of_lt h1]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Helper: `(q - c + u + 1) % q = (q - c + u' + 1) % q → u = u'` for `c < q`, `u, u' < q - 1`. -/
private theorem mod_shift_cancel {q c u₁ u₂ : ℕ} (_hc : c < q) (h1 : u₁ + 1 < q) (h2 : u₂ + 1 < q)
    (h : (q - c + u₁ + 1) % q = (q - c + u₂ + 1) % q) : u₁ = u₂ := by
  have heq : ((q - c) % q + (u₁ + 1)) % q = ((q - c) % q + (u₂ + 1)) % q := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    simpa [Nat.add_assoc] using h
  have hlt : (q - c) % q < q := Nat.mod_lt _ (by omega)
  have hu := mod_add_cancel hlt h1 h2 heq
  omega

/-- Helper: `(r + c) % q = 0 ∧ (q - c + u + 1) % q = r` is impossible for `r, c < q`, `u + 1 < q`. -/
private theorem mod_antidiag_ne_shift {q r c u : ℕ} (hr : r < q) (hc : c < q) (hu : u + 1 < q)
    (hz : (r + c) % q = 0) (heq : (q - c + u + 1) % q = r) : False := by
  have hr_eq : r = (q - c) % q := by
    by_cases hc0 : c = 0
    · subst hc0; rw [Nat.add_zero, Nat.mod_eq_of_lt hr] at hz; simp [hz]
    · have hsum : r + c = q := by
        by_cases hlt : r + c < q
        · rw [Nat.mod_eq_of_lt hlt] at hz; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hz; omega
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h1 : ((q - c) % q + (u + 1)) % q = ((q - c) % q + 0) % q := by
    calc
      ((q - c) % q + (u + 1)) % q = (q - c + u + 1) % q := by
        rw [Nat.mod_add_mod, ← Nat.add_assoc]
      _ = r := heq
      _ = (q - c) % q := hr_eq
      _ = ((q - c) % q + 0) % q := by simp
  have hres := mod_add_cancel (Nat.mod_lt _ (by omega)) hu (by omega) h1
  omega

/-- The explicit closed-form table `z2Mod4OneEntry m` is a valid Latin square of order $2m + 1$. -/
def z2Mod4OneSquare (m : ℕ) (hm : 1 ≤ m) : LatinSquare (2 * m + 1) :=
  LatinSquare.ofInjective (z2Mod4OneEntry m hm)
    (fun r c₁ c₂ heq => by
      have hv := congrArg Fin.val heq
      dsimp only [z2Mod4OneEntry] at hv
      have hr := r.isLt; have h1 := c₁.isLt; have h2 := c₂.isLt
      apply Fin.ext
      by_cases hrq : r.val < m + 1
      · simp only [hrq, ↓reduceDIte] at hv
        by_cases hc1 : c₁.val < m + 1 <;> by_cases hc2 : c₂.val < m + 1
        · simp only [hc1, hc2, ↓reduceIte] at hv
          have hm1 := Nat.mod_lt (r.val + c₁.val) (by omega : 0 < m + 1)
          have hm2 := Nat.mod_lt (r.val + c₂.val) (by omega : 0 < m + 1)
          by_cases hz1 : (r.val + c₁.val) % (m + 1) = 0 <;>
          by_cases hz2 : (r.val + c₂.val) % (m + 1) = 0
          · simp only [hz1, hz2, ↓reduceIte] at hv
            exact mod_add_cancel hrq hc1 hc2 (hz1.trans hz2.symm)
          · simp only [hz1, hz2, ↓reduceIte] at hv; omega
          · simp only [hz1, hz2, ↓reduceIte] at hv; omega
          · simp only [hz1, hz2, ↓reduceIte] at hv
            exact mod_add_cancel hrq hc1 hc2 (by omega)
        · simp only [hc1, hc2, ↓reduceIte] at hv
          have hm1 := Nat.mod_lt (r.val + c₁.val) (by omega : 0 < m + 1)
          by_cases hz1 : (r.val + c₁.val) % (m + 1) = 0
          · simp only [hz1, ↓reduceIte] at hv
            exact (mod_sub_ne_self hrq (x := c₂.val - (m + 1) + 1) (by omega) (by omega) (by omega)).elim
          · simp only [hz1, ↓reduceIte] at hv; omega
        · simp only [hc1, hc2, ↓reduceIte] at hv
          have hm2 := Nat.mod_lt (r.val + c₂.val) (by omega : 0 < m + 1)
          by_cases hz2 : (r.val + c₂.val) % (m + 1) = 0
          · simp only [hz2, ↓reduceIte] at hv
            exact (mod_sub_ne_self hrq (x := c₁.val - (m + 1) + 1) (by omega) (by omega) (by omega)).elim
          · simp only [hz2, ↓reduceIte] at hv; omega
        · simp only [hc1, hc2, ↓reduceIte] at hv
          have hsub := mod_sub_cancel hrq (x := c₁.val - (m + 1) + 1) (y := c₂.val - (m + 1) + 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          omega
      · simp only [hrq, ↓reduceDIte] at hv
        by_cases hc1 : c₁.val < m + 1 <;> by_cases hc2 : c₂.val < m + 1
        · simp only [hc1, hc2, ↓reduceIte] at hv
          have hmod_eq : (m + 1 - c₁.val + (r.val - (m + 1)) + 1) % (m + 1) =
              (m + 1 - c₂.val + (r.val - (m + 1)) + 1) % (m + 1) := by omega
          have ha : ((r.val - (m + 1) + 1) + (m + 1 - c₁.val) % (m + 1)) % (m + 1) =
              ((r.val - (m + 1) + 1) + (m + 1 - c₂.val) % (m + 1)) % (m + 1) := by
            rw [Nat.add_mod_mod, Nat.add_mod_mod]
            have e1 : r.val - (m + 1) + 1 + (m + 1 - c₁.val) = m + 1 - c₁.val + (r.val - (m + 1)) + 1 := by omega
            have e2 : r.val - (m + 1) + 1 + (m + 1 - c₂.val) = m + 1 - c₂.val + (r.val - (m + 1)) + 1 := by omega
            rw [e1, e2]; exact hmod_eq
          have hcm := mod_add_cancel (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ha
          by_cases h01 : c₁.val = 0 <;> by_cases h02 : c₂.val = 0
          · omega
          · rw [h01, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hcm; omega
          · rw [h02, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hcm; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcm; omega
        · simp only [hc1, hc2, ↓reduceIte] at hv
          have := Nat.mod_lt ((r.val - (m + 1)) + (c₂.val - (m + 1))) (by omega : 0 < m)
          omega
        · simp only [hc1, hc2, ↓reduceIte] at hv
          have := Nat.mod_lt ((r.val - (m + 1)) + (c₁.val - (m + 1))) (by omega : 0 < m)
          omega
        · simp only [hc1, hc2, ↓reduceIte] at hv
          have hcm := mod_add_cancel (q := m) (a := r.val - (m + 1))
            (b := c₁.val - (m + 1)) (c := c₂.val - (m + 1)) (by omega) (by omega) (by omega) hv
          omega)
    (fun c r₁ r₂ heq => by
      have hv := congrArg Fin.val heq
      dsimp only [z2Mod4OneEntry] at hv
      have hc := c.isLt; have h1 := r₁.isLt; have h2 := r₂.isLt
      apply Fin.ext
      by_cases hcq : c.val < m + 1
      · by_cases hr1 : r₁.val < m + 1 <;> by_cases hr2 : r₂.val < m + 1
        · simp only [hr1, hr2, hcq, ↓reduceIte, ↓reduceDIte] at hv
          have hm1 := Nat.mod_lt (r₁.val + c.val) (by omega : 0 < m + 1)
          have hm2 := Nat.mod_lt (r₂.val + c.val) (by omega : 0 < m + 1)
          by_cases hz1 : (r₁.val + c.val) % (m + 1) = 0 <;>
          by_cases hz2 : (r₂.val + c.val) % (m + 1) = 0
          · simp only [hz1, hz2, ↓reduceIte] at hv; omega
          · simp only [hz1, hz2, ↓reduceIte] at hv; omega
          · simp only [hz1, hz2, ↓reduceIte] at hv; omega
          · simp only [hz1, hz2, ↓reduceIte] at hv
            have hcomm : (c.val + r₁.val) % (m + 1) = (c.val + r₂.val) % (m + 1) := by
              rw [Nat.add_comm c.val r₁.val, Nat.add_comm c.val r₂.val]; omega
            exact mod_add_cancel hcq hr1 hr2 hcomm
        · simp only [hr1, hr2, hcq, ↓reduceIte, ↓reduceDIte] at hv
          have hm1 := Nat.mod_lt (r₁.val + c.val) (by omega : 0 < m + 1)
          by_cases hz1 : (r₁.val + c.val) % (m + 1) = 0
          · simp only [hz1, ↓reduceIte] at hv
            exact (mod_antidiag_ne_shift hr1 hcq (u := r₂.val - (m + 1)) (by omega) hz1 (by omega)).elim
          · simp only [hz1, ↓reduceIte] at hv; omega
        · simp only [hr1, hr2, hcq, ↓reduceIte, ↓reduceDIte] at hv
          have hm2 := Nat.mod_lt (r₂.val + c.val) (by omega : 0 < m + 1)
          by_cases hz2 : (r₂.val + c.val) % (m + 1) = 0
          · simp only [hz2, ↓reduceIte] at hv
            exact (mod_antidiag_ne_shift hr2 hcq (u := r₁.val - (m + 1)) (by omega) hz2 (by omega)).elim
          · simp only [hz2, ↓reduceIte] at hv; omega
        · simp only [hr1, hr2, hcq, ↓reduceIte, ↓reduceDIte] at hv
          have hu := mod_shift_cancel hcq (u₁ := r₁.val - (m + 1)) (u₂ := r₂.val - (m + 1))
            (by omega) (by omega) (by omega)
          omega
      · by_cases hr1 : r₁.val < m + 1 <;> by_cases hr2 : r₂.val < m + 1
        · simp only [hr1, hr2, hcq, ↓reduceIte, ↓reduceDIte] at hv
          have hmod_eq : (r₁.val + (m + 1) - (c.val - (m + 1) + 1)) % (m + 1) =
              (r₂.val + (m + 1) - (c.val - (m + 1) + 1)) % (m + 1) := by omega
          have hsh : ((m + 1 - (c.val - (m + 1) + 1)) + r₁.val) % (m + 1) =
              ((m + 1 - (c.val - (m + 1) + 1)) + r₂.val) % (m + 1) := by
            have e1 : m + 1 - (c.val - (m + 1) + 1) + r₁.val = r₁.val + (m + 1) - (c.val - (m + 1) + 1) := by omega
            have e2 : m + 1 - (c.val - (m + 1) + 1) + r₂.val = r₂.val + (m + 1) - (c.val - (m + 1) + 1) := by omega
            rw [e1, e2]; exact hmod_eq
          exact mod_add_cancel (by omega) hr1 hr2 hsh
        · simp only [hr1, hr2, hcq, ↓reduceIte, ↓reduceDIte] at hv
          have := Nat.mod_lt ((r₂.val - (m + 1)) + (c.val - (m + 1))) (by omega : 0 < m)
          omega
        · simp only [hr1, hr2, hcq, ↓reduceIte, ↓reduceDIte] at hv
          have := Nat.mod_lt ((r₁.val - (m + 1)) + (c.val - (m + 1))) (by omega : 0 < m)
          omega
        · simp only [hr1, hr2, hcq, ↓reduceIte, ↓reduceDIte] at hv
          have hcomm : ((c.val - (m + 1)) + (r₁.val - (m + 1))) % m =
              ((c.val - (m + 1)) + (r₂.val - (m + 1))) % m := by
            rw [Nat.add_comm (c.val - (m + 1)), Nat.add_comm (c.val - (m + 1))]; exact hv
          have hrm := mod_add_cancel (q := m) (by omega) (by omega) (by omega) hcomm
          omega)

/-- **Mod-4 $\mathbb{Z}_2$-Defect Dichotomy (Universal Constructive Tightness):**
For every odd $n \ge 1$, there exists an order-$n$ Latin square $L$ and a $\mathbb{Z}_2$
colouring $(\alpha, \beta, \gamma)$ with $K = 1$ achieving exactly $D_{\min}^{\mathbb{Z}_2}(n)$
defect cells. -/
theorem z2_defect_tight {n : ℕ} (hodd : Odd n) :
    ∃ (L : LatinSquare n) (α β γ : Fin n → ZMod 2),
      z2TargetOdd α β γ ∧ z2DefectCount L α β γ = minZ2Defect n := by
  by_cases h1 : n = 1 ∨ n % 4 = 3
  · -- Constructive witness for n = 1 or n ≡ 3 (mod 4): cyclicSquare n, α = β = 0, γ = δ_0.
    have hn_pos : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
    let L := cyclicSquare n
    let α : Fin n → ZMod 2 := fun _ => 0
    let β : Fin n → ZMod 2 := fun _ => 0
    let γ : Fin n → ZMod 2 := fun s => if s.val = 0 then 1 else 0
    refine ⟨L, α, β, γ, ?_, ?_⟩
    · unfold z2TargetOdd deltaTarget
      have hγ : ∑ s : Fin n, γ s = 1 := by
        have h0 : (⟨0, hn_pos⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ h0]
        have hrest : ∑ s ∈ Finset.univ.erase (⟨0, hn_pos⟩ : Fin n), γ s = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          have hne : s.val ≠ 0 := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
          simp [γ, hne]
        simp [γ, hrest]
      simp [α, β, hγ]
    · have hmin : minZ2Defect n = n := by
        unfold minZ2Defect
        rcases h1 with rfl | h43
        · decide
        · have hne : n % 4 ≠ 1 := by omega
          simp [hne]
      rw [hmin]
      calc
        z2DefectCount L α β γ = (Finset.univ : Finset (Fin n)).card := by
          unfold z2DefectCount
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ heq
            rcases p₁ with ⟨r₁, c₁⟩
            rcases p₂ with ⟨r₂, c₂⟩
            dsimp only at heq
            subst heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, α, β, γ, zero_add] at hp₁ hp₂
            have h1z : (L.entry r₁ c₁).val = 0 := by
              by_contra hne; simp [hne] at hp₁
            have h2z : (L.entry r₁ c₂).val = 0 := by
              by_contra hne; simp [hne] at hp₂
            have hent : L.entry r₁ c₁ = L.entry r₁ c₂ := Fin.ext (h1z.trans h2z.symm)
            exact Prod.ext rfl (L.row_injective r₁ hent)
          · intro r _
            obtain ⟨c, hc⟩ := L.row_surjective r ⟨0, hn_pos⟩
            refine ⟨(r, c), ?_, rfl⟩
            simp [α, β, γ, hc]
        _ = n := by simp
  · -- Constructive witness for n = 2*m + 1 ≡ 1 (mod 4) with m ≥ 2 even: z2Mod4OneSquare m.
    push Not at h1
    rcases hodd with ⟨m, rfl⟩
    have hm_even : m % 2 = 0 := by omega
    have hm1 : 1 ≤ m := by omega
    let q := m + 1
    let L := z2Mod4OneSquare m hm1
    let α : Fin (2 * m + 1) → ZMod 2 := fun r => if r.val < q then 0 else 1
    let β : Fin (2 * m + 1) → ZMod 2 := fun c => if c.val < q then 0 else 1
    let γ : Fin (2 * m + 1) → ZMod 2 := fun s => if s.val < m then 0 else 1
    refine ⟨L, α, β, γ, ?_, ?_⟩
    · -- Compute target K = m + m - q ≡ 1 (mod 2) since m is even and q = m + 1 is odd.
      unfold z2TargetOdd deltaTarget
      have hcnt_lt : ∀ k : ℕ, k ≤ 2 * m + 1 →
          ((Finset.univ : Finset (Fin (2 * m + 1))).filter (fun i => ¬ (i.val < k))).card =
            (2 * m + 1) - k := by
        intro k hk
        have hcompl :
            ((Finset.univ : Finset (Fin (2 * m + 1))).filter (fun i => i.val < k)).card = k := by
          calc
            ((Finset.univ : Finset (Fin (2 * m + 1))).filter (fun i => i.val < k)).card
                = (Finset.univ : Finset (Fin k)).card := by
                  refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                  · intro j _
                    exact ⟨⟨j.val, by omega⟩, by simp [j.isLt], rfl⟩
            _ = k := by simp
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * m + 1)))) (p := fun i => i.val < k)
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        omega
      have hsum_α : ∑ r : Fin (2 * m + 1), α r = (m : ZMod 2) := by
        have : ∑ r : Fin (2 * m + 1), α r =
            (((Finset.univ : Finset (Fin (2 * m + 1))).filter (fun r => ¬ (r.val < q))).card : ZMod 2) := by
          simp [α, Finset.sum_ite]
        rw [this, hcnt_lt q (by omega)]
        have : 2 * m + 1 - q = m := by omega
        rw [this]
      have hsum_γ : ∑ s : Fin (2 * m + 1), γ s = (q : ZMod 2) := by
        have : ∑ s : Fin (2 * m + 1), γ s =
            (((Finset.univ : Finset (Fin (2 * m + 1))).filter (fun s => ¬ (s.val < m))).card : ZMod 2) := by
          simp [γ, Finset.sum_ite]
        rw [this, hcnt_lt m (by omega)]
        have : 2 * m + 1 - m = q := by omega
        rw [this]
      rw [hsum_α, hsum_γ]
      have hm0 : (m : ZMod 2) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; omega
      have hq1 : (q : ZMod 2) = 1 := by
        show ((m + 1 : ℕ) : ZMod 2) = 1
        push_cast; rw [hm0]; simp
      rw [hm0, hq1]
      decide
    · -- Defect cells are EXACTLY the q antidiagonal cells {(r, c) | r < q, c < q, (r+c)%q = 0}.
      have hmin : minZ2Defect (2 * m + 1) = q := by
        unfold minZ2Defect
        have h41 : (2 * m + 1) % 4 = 1 := by omega
        simp only [h41, ↓reduceIte]
        omega
      rw [hmin]
      have hdef_iff : ∀ p : Fin (2 * m + 1) × Fin (2 * m + 1),
          (α p.1 + β p.2 ≠ γ (L.entry p.1 p.2)) ↔
            (p.1.val < q ∧ p.2.val < q ∧ (p.1.val + p.2.val) % q = 0) := by
        intro ⟨r, c⟩
        dsimp only [α, β, γ, L, z2Mod4OneSquare, LatinSquare.ofInjective, z2Mod4OneEntry, q]
        by_cases hr : r.val < m + 1 <;> by_cases hc : c.val < m + 1
        · simp only [hr, hc, ↓reduceIte, ↓reduceDIte, zero_add]
          by_cases hz : (r.val + c.val) % (m + 1) = 0
          · simp only [hz, ↓reduceIte]
            have hge : ¬ (m + r.val < m) := by omega
            simp [hge]
          · simp only [hz, ↓reduceIte]
            have hmodlt := Nat.mod_lt (r.val + c.val) (by omega : 0 < m + 1)
            have hlt : (r.val + c.val) % (m + 1) - 1 < m := by omega
            simp [hlt]
        · simp only [hr, hc, ↓reduceIte, ↓reduceDIte, zero_add]
          have hge : ¬ (m + (r.val + (m + 1) - (c.val - (m + 1) + 1)) % (m + 1) < m) := by omega
          simp [hge]
        · simp only [hr, hc, ↓reduceIte, ↓reduceDIte, add_zero]
          have hge : ¬ (m + (m + 1 - c.val + (r.val - (m + 1)) + 1) % (m + 1) < m) := by omega
          simp [hge]
        · simp only [hr, hc, ↓reduceIte, ↓reduceDIte]
          have hlt : ((r.val - (m + 1)) + (c.val - (m + 1))) % m < m := Nat.mod_lt _ (by omega)
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp [hlt, h11]
      calc
        z2DefectCount L α β γ = (Finset.univ : Finset (Fin q)).card := by
          unfold z2DefectCount
          refine Finset.card_bij (fun p hp => (⟨p.1.val, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ((hdef_iff p).mp hp).1⟩ : Fin q)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            have h1' := (hdef_iff p₁).mp hp₁
            have h2' := (hdef_iff p₂).mp hp₂
            have hr_eq : p₁.1.val = p₂.1.val := by simpa using congrArg Fin.val heq
            have hc_eq : p₁.2.val = p₂.2.val :=
              mod_add_cancel h2'.1 h1'.2.1 h2'.2.1
                (by rw [← hr_eq]; exact h1'.2.2.trans (by rw [hr_eq]; exact h2'.2.2.symm))
            exact Prod.ext (Fin.ext hr_eq) (Fin.ext hc_eq)
          · intro i _
            let cval := (q - i.val) % q
            have hc_lt : cval < q := Nat.mod_lt _ (by omega)
            refine ⟨(⟨i.val, by omega⟩, ⟨cval, by omega⟩), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine (hdef_iff (⟨i.val, by omega⟩, ⟨cval, by omega⟩)).mpr ⟨i.isLt, hc_lt, ?_⟩
            dsimp only [cval]
            rw [Nat.add_mod_mod]
            have hi := i.isLt
            have hsum : i.val + (q - i.val) = q := by omega
            rw [hsum, Nat.mod_self]
        _ = q := by simp

/-- **Mod-4 $\mathbb{Z}_2$-Defect Dichotomy** for all odd orders $n \ge 1$. -/
theorem z2_min_defect_dichotomy {n : ℕ} (hodd : Odd n) :
    (∀ (L : LatinSquare n) (α β γ : Fin n → ZMod 2),
        z2TargetOdd α β γ → minZ2Defect n ≤ z2DefectCount L α β γ) ∧
    (∃ (L : LatinSquare n) (α β γ : Fin n → ZMod 2),
        z2TargetOdd α β γ ∧ z2DefectCount L α β γ = minZ2Defect n) :=
  ⟨fun L α β γ hK => z2_defect_lower_bound hodd L α β γ hK, z2_defect_tight hodd⟩

/-- Values of `minZ2Defect` at odd orders $n = 1, 3, 5, \dots, 21$:
`1, 3, 3, 7, 5, 11, 7, 15, 9, 19, 11`. -/
theorem minZ2Defect_values_le_21 :
    [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21].map minZ2Defect =
      [1, 3, 3, 7, 5, 11, 7, 15, 9, 19, 11] := by
  decide

/-! ## Odd-Order Group Orthogonal Mates, Intercalate-Freeness, and $F_{21}$ -/

/-- On any finite group `G` of odd order, the squaring map `g ↦ g * g` is bijective
(the compared statement asserts bijectivity; the proof uses inverse witness `g ↦ g ^ ((|G| + 1) / 2)`). -/
theorem odd_group_sq_bijective (G : Type*) [Group G] [Fintype G]
    (hodd : Odd (Fintype.card G)) :
    Function.Bijective (fun g : G => g * g) := by
  rcases hodd with ⟨m, hm⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun g => g ^ (m + 1), ?_, ?_⟩
  · intro g
    calc
      (g * g) ^ (m + 1) = (g ^ 2) ^ (m + 1) := by rw [sq]
      _ = g ^ (2 * (m + 1)) := (pow_mul g 2 (m + 1)).symm
      _ = g ^ (2 * m + 1 + 1) := by ring_nf
      _ = g ^ (Fintype.card G) * g := by rw [← hm, pow_succ]
      _ = 1 * g := by rw [pow_card_eq_one]
      _ = g := one_mul g
  · intro g
    calc
      g ^ (m + 1) * g ^ (m + 1) = g ^ ((m + 1) + (m + 1)) := (pow_add g (m + 1) (m + 1)).symm
      _ = g ^ (2 * m + 1 + 1) := by ring_nf
      _ = g ^ (Fintype.card G) * g := by rw [← hm, pow_succ]
      _ = 1 * g := by rw [pow_card_eq_one]
      _ = g := one_mul g

/-- **Odd-Order Group Orthogonal Mate:**
For every finite group $G$ of odd order (abelian or non-abelian) and any indexing `e : Fin n ≃ G`,
the Cayley table `cayleySquareOfEquiv e` has orthogonal mate `groupMateOfEquiv e`. -/
theorem odd_group_cayley_orthogonalMate {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (hodd : Odd (Fintype.card G)) (e : Fin n ≃ G) :
    IsOrthogonalMate (cayleySquareOfEquiv e) (groupMateOfEquiv e) := by
  rw [isOrthogonalMate_iff_injective]
  intro p₁ p₂ heq
  have h1 : e p₁.1 * e p₁.2 = e p₂.1 * e p₂.2 := e.symm.injective (congrArg Prod.fst heq)
  have h2 : (e p₁.1)⁻¹ * e p₁.2 = (e p₂.1)⁻¹ * e p₂.2 := e.symm.injective (congrArg Prod.snd heq)
  have hsq : e p₁.1 * e p₁.1 = e p₂.1 * e p₂.1 := by
    calc
      e p₁.1 * e p₁.1 = (e p₁.1 * e p₁.2) * ((e p₁.1)⁻¹ * e p₁.2)⁻¹ := by group
      _ = (e p₂.1 * e p₂.2) * ((e p₂.1)⁻¹ * e p₂.2)⁻¹ := by rw [h1, h2]
      _ = e p₂.1 * e p₂.1 := by group
  have hr : p₁.1 = p₂.1 := e.injective ((odd_group_sq_bijective G hodd).1 hsq)
  have hc : p₁.2 = p₂.2 := by
    rw [hr] at h1
    exact e.injective (mul_left_cancel h1)
  exact Prod.ext hr hc

/-- Unconditional orthogonal mate existence for `cayleySquare G` of any odd-order group `G`. -/
theorem cayleySquare_odd_has_orthogonalMate (G : Type*) [Group G] [Fintype G]
    (hodd : Odd (Fintype.card G)) :
    ∃ M : LatinSquare (Fintype.card G), IsOrthogonalMate (cayleySquare G) M :=
  ⟨groupMateOfEquiv (Fintype.equivFin G).symm, odd_group_cayley_orthogonalMate hodd _⟩

/-- **Odd-Order Group Hamming-Distance Transversal Lower Bound:**
For every finite group `G` of odd order `n` and every order-`n` Latin square `L'`,
`n - |L(G) △ L'| ≤ T(L')`. -/
theorem odd_group_cayley_transversalCount_ge_sub_hamming {G : Type*} [Group G] [Fintype G]
    {n : ℕ} (hodd : Odd (Fintype.card G)) (e : Fin n ≃ G) (L' : LatinSquare n) :
    n - LatinSquare.hammingDist (cayleySquareOfEquiv e) L' ≤ transversalCount L' :=
  (odd_group_cayley_orthogonalMate hodd e).transversalCount_ge_sub_hammingDist L'

/-- **Zero $2 \times 2$ Intercalates in Odd-Order Group Cayley Tables:**
No Cayley table of an odd-order finite group contains a $2 \times 2$ intercalate. -/
theorem odd_group_cayley_no_intercalate {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (hodd : Odd (Fintype.card G)) (e : Fin n ≃ G)
    (r₁ r₂ c₁ c₂ : Fin n) (_hr : r₁ ≠ r₂) (hc : c₁ ≠ c₂)
    (hdiag : (cayleySquareOfEquiv e).entry r₁ c₁ = (cayleySquareOfEquiv e).entry r₂ c₂)
    (hanti : (cayleySquareOfEquiv e).entry r₁ c₂ = (cayleySquareOfEquiv e).entry r₂ c₁) :
    False := by
  have hd : e r₁ * e c₁ = e r₂ * e c₂ := e.symm.injective hdiag
  have ha : e r₁ * e c₂ = e r₂ * e c₁ := e.symm.injective hanti
  have hrel1 : (e r₂)⁻¹ * e r₁ = e c₂ * (e c₁)⁻¹ := by
    calc
      (e r₂)⁻¹ * e r₁ = (e r₂)⁻¹ * (e r₁ * e c₁) * (e c₁)⁻¹ := by group
      _ = (e r₂)⁻¹ * (e r₂ * e c₂) * (e c₁)⁻¹ := by rw [hd]
      _ = e c₂ * (e c₁)⁻¹ := by group
  have hrel2 : (e r₂)⁻¹ * e r₁ = e c₁ * (e c₂)⁻¹ := by
    calc
      (e r₂)⁻¹ * e r₁ = (e r₂)⁻¹ * (e r₁ * e c₂) * (e c₂)⁻¹ := by group
      _ = (e r₂)⁻¹ * (e r₂ * e c₁) * (e c₂)⁻¹ := by rw [ha]
      _ = e c₁ * (e c₂)⁻¹ := by group
  let x : G := e c₁ * (e c₂)⁻¹
  have hsq : x * x = 1 * 1 := by
    have hinv : x⁻¹ = x := by
      calc
        x⁻¹ = e c₂ * (e c₁)⁻¹ := by dsimp only [x]; group
        _ = (e r₂)⁻¹ * e r₁ := hrel1.symm
        _ = x := hrel2
    calc
      x * x = x⁻¹ * x := by rw [hinv]
      _ = 1 * 1 := by simp
  have hx1 : x = 1 := (odd_group_sq_bijective G hodd).1 hsq
  have heq : e c₁ = e c₂ := mul_inv_eq_one.mp hx1
  exact hc (e.injective heq)

/-! ### Explicit Non-Abelian Witness: Frobenius Group $F_{21} = \mathbb{Z}_7 \rtimes \mathbb{Z}_3$ -/

theorem F21.ext {x y : F21} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x; cases y; cases hu; cases hv; rfl

theorem card_F21 : Fintype.card F21 = 21 := by
  change Fintype.card (ZMod 7 × ZMod 3) = 21
  simp

theorem F21_nonabelian : ∃ x y : F21, x * y ≠ y * x := by
  refine ⟨⟨1, 0⟩, ⟨0, 1⟩, ?_⟩
  intro h
  have hu : ((⟨1, 0⟩ : F21) * ⟨0, 1⟩).u = ((⟨0, 1⟩ : F21) * ⟨1, 0⟩).u := congrArg F21.u h
  have hne : ((⟨1, 0⟩ : F21) * ⟨0, 1⟩).u ≠ ((⟨0, 1⟩ : F21) * ⟨1, 0⟩).u := by decide
  exact hne hu

/-- The non-abelian Frobenius group $F_{21}$ Cayley square admits an orthogonal mate
and has zero $2 \times 2$ intercalates. -/
theorem f21_orthogonalMate_and_no_intercalate :
    IsOrthogonalMate (cayleySquareOfEquiv f21Equiv) (groupMateOfEquiv f21Equiv) ∧
    (∀ r₁ r₂ c₁ c₂ : Fin 21, r₁ ≠ r₂ → c₁ ≠ c₂ →
      (cayleySquareOfEquiv f21Equiv).entry r₁ c₁ = (cayleySquareOfEquiv f21Equiv).entry r₂ c₂ →
      (cayleySquareOfEquiv f21Equiv).entry r₁ c₂ = (cayleySquareOfEquiv f21Equiv).entry r₂ c₁ →
      False) := by
  have hodd : Odd (Fintype.card F21) := by rw [card_F21]; exact ⟨10, rfl⟩
  exact ⟨odd_group_cayley_orthogonalMate hodd f21Equiv,
    odd_group_cayley_no_intercalate hodd f21Equiv⟩

/-! ## Heterogeneous Block Extensions $A \wr (B_{i,j})$ -/

/-- Lift an outer transversal `σA` and a tuple of inner transversals `σB i` to a column
permutation of `Fin (m * k)`. -/
noncomputable def liftBlockPerm {m k : ℕ} (σA : Equiv.Perm (Fin m))
    (σB : Fin m → Equiv.Perm (Fin k)) : Equiv.Perm (Fin (m * k)) :=
  finProdFinEquiv.symm.trans <|
    (Equiv.ofBijective (fun p : Fin m × Fin k => (σA p.1, σB p.1 p.2)) <| by
      rw [← Finite.injective_iff_bijective]
      intro p₁ p₂ heq
      have h1 : p₁.1 = p₂.1 := σA.injective (congrArg Prod.fst heq)
      have h2 : p₁.2 = p₂.2 := by
        have hs := congrArg Prod.snd heq
        dsimp only at hs
        rw [h1] at hs
        exact (σB p₂.1).injective hs
      exact Prod.ext h1 h2).trans finProdFinEquiv

theorem liftBlockPerm_isTransversal {m k : ℕ} (A : LatinSquare m)
    (B : Fin m → Fin m → LatinSquare k)
    (σA : Equiv.Perm (Fin m)) (σB : Fin m → Equiv.Perm (Fin k))
    (hA : IsTransversal A σA) (hB : ∀ i : Fin m, IsTransversal (B i (σA i)) (σB i)) :
    IsTransversal (heteroExt A B) (liftBlockPerm σA σB) := by
  rw [isTransversal_iff_injective]
  intro r₁ r₂ heq
  dsimp only [heteroExt, LatinSquare.ofInjective, liftBlockPerm] at heq
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply] at heq
  have hp := finProdFinEquiv.injective heq
  have h1 : (finProdFinEquiv.symm r₁).1 = (finProdFinEquiv.symm r₂).1 :=
    hA.1 (congrArg Prod.fst hp)
  have h2 : (finProdFinEquiv.symm r₁).2 = (finProdFinEquiv.symm r₂).2 := by
    have hs := congrArg Prod.snd hp
    dsimp only at hs
    rw [h1] at hs
    exact (hB (finProdFinEquiv.symm r₂).1).1 hs
  exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)

/-- **Heterogeneous Block-Extension Transversal Lower Bound:**
For $k \ge 1$, $\sum_{\sigma_A \in \mathcal{T}(A)} \prod_{i=0}^{m-1} T(B_{i, \sigma_A(i)})
\le T(A \wr (B_{i,j}))$. -/
theorem heteroExt_transversalCount_ge {m k : ℕ} (hk : 0 < k)
    (A : LatinSquare m) (B : Fin m → Fin m → LatinSquare k) :
    ∑ σA ∈ transversalFinset A, ∏ i : Fin m, transversalCount (B i (σA i)) ≤
      transversalCount (heteroExt A B) := by
  classical
  let Dom := Σ σA : {σ // σ ∈ transversalFinset A},
    ∀ i : Fin m, {τ // τ ∈ transversalFinset (B i (σA.1 i))}
  have hcard_dom : Fintype.card Dom =
      ∑ σA ∈ transversalFinset A, ∏ i : Fin m, transversalCount (B i (σA i)) := by
    rw [Fintype.card_sigma]
    have hprod : ∀ σA : {σ // σ ∈ transversalFinset A},
        Fintype.card (∀ i : Fin m, {τ // τ ∈ transversalFinset (B i (σA.1 i))}) =
          ∏ i : Fin m, transversalCount (B i (σA.1 i)) := by
      intro σA
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.card_coe]
      rfl
    simp_rw [hprod]
    exact Finset.sum_attach (transversalFinset A) (fun σA => ∏ i : Fin m, transversalCount (B i (σA i)))
  let lift : Dom → {τ // τ ∈ transversalFinset (heteroExt A B)} := fun ⟨⟨σA, hA⟩, σB⟩ =>
    ⟨liftBlockPerm σA (fun i => (σB i).1),
      (mem_transversalFinset).mpr
        (liftBlockPerm_isTransversal A B σA (fun i => (σB i).1)
          ((mem_transversalFinset).mp hA) (fun i => (mem_transversalFinset).mp (σB i).2))⟩
  have hlift_inj : Function.Injective lift := by
    intro ⟨⟨σA₁, hA₁⟩, σB₁⟩ ⟨⟨σA₂, hA₂⟩, σB₂⟩ heq
    have hperm : liftBlockPerm σA₁ (fun i => (σB₁ i).1) =
        liftBlockPerm σA₂ (fun i => (σB₂ i).1) := congrArg Subtype.val heq
    have hσA : σA₁ = σA₂ := by
      ext i
      have hval := congrArg (fun τ => finProdFinEquiv.symm (τ (finProdFinEquiv (i, ⟨0, hk⟩)))) hperm
      dsimp only [liftBlockPerm] at hval
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply] at hval
      exact congrArg Fin.val (congrArg Prod.fst hval)
    subst hσA
    have hσB : σB₁ = σB₂ := by
      funext i
      apply Subtype.ext
      ext u
      have hval := congrArg (fun τ => finProdFinEquiv.symm (τ (finProdFinEquiv (i, u)))) hperm
      dsimp only [liftBlockPerm] at hval
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply] at hval
      exact congrArg Fin.val (congrArg Prod.snd hval)
    subst hσB
    rfl
  have hle := Fintype.card_le_of_injective lift hlift_inj
  rw [hcard_dom, Fintype.card_coe] at hle
  exact hle

/-! ### Certified Order-15 Heterogeneous Block Extension (`405 ≤ T(hetero15Witness)`; order-5 bachelor constituent blocks `n5NonGroup`) -/

theorem transversalCount_cyclic3 : transversalCount (cyclicSquare 3) = 3 := by
  rw [transversalCount_eq_enumTransversals_length]
  rfl

theorem transversalCount_cyclic5 : transversalCount (cyclicSquare 5) = 15 := by
  rw [transversalCount_eq_enumTransversals_length]
  rfl

theorem transversalCount_n5NonGroup : transversalCount n5NonGroup = 3 := by
  rw [transversalCount_eq_enumTransversals_length]
  rfl

/-- Pure-kernel certification of the order-15 heterogeneous block extension lower bound (`405 ≤ T(hetero15Witness)`): certifies the lower bound of `405` transversals for the `15 × 15` extension (bachelor cells occur within its constituent order-5 `n5NonGroup` squares when considered on their own, not claimed for the extension). -/
theorem hetero15Witness_transversalCount_ge_405 :
    405 ≤ transversalCount hetero15Witness := by
  have hge := heteroExt_transversalCount_ge (by omega : 0 < 5) (cyclicSquare 3) hetero15Blocks
  let score : List ℕ → ℕ := fun cs =>
    (match cs.getD 0 0 with | 1 => 15 | _ => 3) *
    (match cs.getD 1 0 with | 0 => 15 | _ => 3) *
    (match cs.getD 2 0 with | 2 => 15 | _ => 3)
  have hsum :
      ∑ σA ∈ transversalFinset (cyclicSquare 3),
        ∏ i : Fin 3, transversalCount (hetero15Blocks i (σA i)) = 405 := by
    have hcell0 : ∀ j : Fin 3,
        transversalCount (hetero15Blocks 0 j) = match j.val with | 1 => 15 | _ => 3 := by
      intro j; fin_cases j <;>
        [exact transversalCount_n5NonGroup; exact transversalCount_cyclic5; exact transversalCount_n5NonGroup]
    have hcell1 : ∀ j : Fin 3,
        transversalCount (hetero15Blocks 1 j) = match j.val with | 0 => 15 | _ => 3 := by
      intro j; fin_cases j <;>
        [exact transversalCount_cyclic5; exact transversalCount_n5NonGroup; exact transversalCount_n5NonGroup]
    have hcell2 : ∀ j : Fin 3,
        transversalCount (hetero15Blocks 2 j) = match j.val with | 2 => 15 | _ => 3 := by
      intro j; fin_cases j <;>
        [exact transversalCount_n5NonGroup; exact transversalCount_n5NonGroup; exact transversalCount_cyclic5]
    have hsum_eq :
        ∑ σA ∈ transversalFinset (cyclicSquare 3),
          ∏ i : Fin 3, transversalCount (hetero15Blocks i (σA i)) =
        ∑ σA ∈ transversalFinset (cyclicSquare 3), score (permToList σA) := by
      refine Finset.sum_congr rfl fun σA _ => ?_
      rw [Fin.prod_univ_three, hcell0, hcell1, hcell2]
      simp [score, permToList, List.ofFn_succ]
    rw [hsum_eq, sum_transversalFinset_eq_enumTransversals (cyclicSquare 3) score]
    rfl
  simpa [hetero15Witness, hsum] using hge

end RyserTransversals
