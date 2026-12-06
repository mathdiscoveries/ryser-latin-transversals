/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RyserTransversals.Defs
public import RyserTransversals.Basic

import Mathlib.Tactic

/-!
# Pure-Kernel Concrete Order-9 Witness (`LS9fewtrans`, $T = 68$)

Pure-kernel exact transversal count for Wanless's concrete order-$9$ few-transversal Latin square
`ls9FewTrans` (`LS9fewtrans`, `transversalCount ls9FewTrans = 68`; class-wide order-9 minimality
is cited from McKay–McLeod–Wanless 2006 and not proved in Lean).

The backtracking counter `countTransFn` is proven equal to `(enumTransAux L.toGrid ...).length`
and evaluated by depth-2 sharding across all 63 valid `(row 0, row 1)` column pairs
(at most 328 backtracking nodes per shard), compiling under default Lean 4 kernel limits
with zero `set_option`, zero `sorry`, zero `native_decide`, and standard axioms
`{propext, Classical.choice, Quot.sound}` only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace RyserTransversals

/-- Direct `ℕ → ℕ → ℕ` entry lookup for `ls9FewTrans` (`LS9fewtrans`). -/
private def ls9EntryNat (r : ℕ) : ℕ → ℕ :=
  match r with
  | 0 => fun c => (match c with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 5 | 4 => 6 | 5 => 7 | 6 => 8 | 7 => 4 | _ => 3)
  | 1 => fun c => (match c with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 8 | 6 => 5 | 7 => 6 | _ => 7)
  | 2 => fun c => (match c with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 8 | 5 => 4 | 6 => 6 | 7 => 7 | _ => 5)
  | 3 => fun c => (match c with | 0 => 8 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0 | 6 => 7 | 7 => 5 | _ => 6)
  | 4 => fun c => (match c with | 0 => 7 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 4 | 5 => 6 | 6 => 0 | 7 => 8 | _ => 2)
  | 5 => fun c => (match c with | 0 => 3 | 1 => 6 | 2 => 8 | 3 => 7 | 4 => 2 | 5 => 5 | 6 => 4 | 7 => 0 | _ => 1)
  | 6 => fun c => (match c with | 0 => 4 | 1 => 7 | 2 => 6 | 3 => 8 | 4 => 5 | 5 => 1 | 6 => 2 | 7 => 3 | _ => 0)
  | 7 => fun c => (match c with | 0 => 5 | 1 => 8 | 2 => 7 | 3 => 6 | 4 => 0 | 5 => 3 | 6 => 1 | 7 => 2 | _ => 4)
  | _ => fun c => (match c with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 7 | 5 => 2 | 6 => 3 | 7 => 1 | _ => 8)

private theorem ls9FewTrans_entry_val : ∀ r c : Fin 9,
    (ls9FewTrans.entry r c).val = ls9EntryNat r.val c.val := fun r c =>
  match r with
  | ⟨0, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
  | ⟨1, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
  | ⟨2, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
  | ⟨3, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
  | ⟨4, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
  | ⟨5, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
  | ⟨6, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
  | ⟨7, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
  | ⟨8, _⟩ => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
  | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))

private theorem ls9FewTrans_toGrid_getD (r c : ℕ) (hr : r < 9) (hc : c < 9) :
    (ls9FewTrans.toGrid.getD r []).getD c 0 = ls9EntryNat r c :=
  (ls9FewTrans.toGrid_getD_getD ⟨r, hr⟩ ⟨c, hc⟩).trans (ls9FewTrans_entry_val ⟨r, hr⟩ ⟨c, hc⟩)

private def natMem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with
    | true => true
    | false => natMem x ys

private def natErase (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => match Nat.beq y x with
    | true => ys
    | false => y :: natErase x ys

private def sumBy : List ℕ → (ℕ → ℕ) → ℕ
  | [], _ => 0
  | c :: cs, f => f c + sumBy cs f

private def countTransFn (f : ℕ → ℕ → ℕ) : ℕ → ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, r, remCols, usedSyms =>
    let rowFn := f r
    sumBy remCols fun c =>
      let s := rowFn c
      match natMem s usedSyms with
      | true => 0
      | false => countTransFn f fuel (r + 1) (natErase c remCols) (s :: usedSyms)

private theorem countTransFn_succ (f : ℕ → ℕ → ℕ) (fuel r : ℕ)
    (remCols usedSyms : List ℕ) :
    countTransFn f (fuel + 1) r remCols usedSyms =
      sumBy remCols (fun c =>
        let s := f r c
        match natMem s usedSyms with
        | true => 0
        | false => countTransFn f fuel (r + 1) (natErase c remCols) (s :: usedSyms)) := rfl

private theorem natMem_eq_true_iff (x : ℕ) (l : List ℕ) : natMem x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [natMem]
  | cons y ys ih =>
    simp only [natMem, List.mem_cons]
    cases h : Nat.beq x y with
    | true =>
      have hxy : x = y := Nat.eq_of_beq_eq_true h
      simp [hxy]
    | false =>
      have hne : x ≠ y := Nat.ne_of_beq_eq_false h
      simp [hne, ih]

private theorem natErase_eq_erase (x : ℕ) (l : List ℕ) : natErase x l = l.erase x := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [natErase]
    cases h : Nat.beq y x with
    | true =>
      have hyx : y = x := Nat.eq_of_beq_eq_true h
      subst hyx
      exact (List.erase_cons_head y ys).symm
    | false =>
      have hne : y ≠ x := Nat.ne_of_beq_eq_false h
      have hbe : ¬ ((y == x) = true) := fun hb => hne (Eq.mp (Nat.beq_eq_true_eq y x) hb)
      rw [List.erase_cons_tail hbe, ih]

private theorem length_flatMap_eq_sumBy {β : Type*} (l : List ℕ) (f : ℕ → List β) :
    (l.flatMap f).length = sumBy l (fun c => (f c).length) := by
  induction l with
  | nil => simp [sumBy]
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, sumBy, ih]

private theorem sumBy_congr (l : List ℕ) {f₁ f₂ : ℕ → ℕ}
    (h : ∀ c ∈ l, f₁ c = f₂ c) : sumBy l f₁ = sumBy l f₂ := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [sumBy]
    rw [h c List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem c hx))]

private theorem enumTransAux_length_eq_countTransFn (g : List (List ℕ)) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hf : ∀ r c, r < n → c < n → (g.getD r []).getD c 0 = f r c) :
    ∀ (fuel r : ℕ) (remCols usedSyms : List ℕ),
      r + fuel ≤ n → (∀ c ∈ remCols, c < n) →
      (enumTransAux g fuel r remCols usedSyms).length =
        countTransFn f fuel r remCols usedSyms := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _
    rfl
  | succ fuel ih =>
    intro r remCols usedSyms hrf hrem
    simp only [enumTransAux]
    rw [countTransFn_succ, length_flatMap_eq_sumBy]
    refine sumBy_congr remCols fun c hc => ?_
    have hr : r < n := by omega
    have hc_lt : c < n := hrem c hc
    have hcell : (g.getD r []).getD c 0 = f r c := hf r c hr hc_lt
    dsimp only
    rw [hcell]
    cases hbm : natMem (f r c) usedSyms with
    | true =>
      have hmem : f r c ∈ usedSyms := (natMem_eq_true_iff (f r c) usedSyms).mp hbm
      rw [ite_eq_left hmem, List.length_nil]
    | false =>
      have hnot : f r c ∉ usedSyms := fun hm => by
        rw [(natMem_eq_true_iff (f r c) usedSyms).mpr hm] at hbm
        exact Bool.noConfusion hbm
      rw [ite_eq_right hnot, List.length_map, natErase_eq_erase]
      exact ih (r + 1) (remCols.erase c) (f r c :: usedSyms) (by omega)
        (fun x hx => hrem x (List.mem_of_mem_erase hx))

private theorem sumBy_cons_eq {f : ℕ → ℕ} {c : ℕ} {cs : List ℕ} (v s : ℕ) {tot : ℕ}
    (hv : f c = v) (htot : v + s = tot) (hs : sumBy cs f = s) :
    sumBy (c :: cs) f = tot := by
  rw [sumBy, hv, hs, htot]

private theorem fn_branch_eq (f : ℕ → ℕ → ℕ) (fuel r c s : ℕ)
    (remCols rem' usedSyms : List ℕ) (v : ℕ)
    (hs : f r c = s)
    (hnot : natMem s usedSyms = false)
    (her : natErase c remCols = rem')
    (hv : countTransFn f fuel (r + 1) rem' (s :: usedSyms) = v) :
    (let s' := f r c
     match natMem s' usedSyms with
     | true => 0
     | false => countTransFn f fuel (r + 1) (natErase c remCols) (s' :: usedSyms)) = v := by
  dsimp only
  rw [hs, hnot, her]
  exact hv

private theorem fn_branch_skip (f : ℕ → ℕ → ℕ) (fuel r c s : ℕ)
    (remCols usedSyms : List ℕ)
    (hs : f r c = s)
    (hmem : natMem s usedSyms = true) :
    (let s' := f r c
     match natMem s' usedSyms with
     | true => 0
     | false => countTransFn f fuel (r + 1) (natErase c remCols) (s' :: usedSyms)) = 0 := by
  dsimp only
  rw [hs, hmem]

/-! ## Depth-2 Sharded Backtracking Counts (63 Active `(row 0, row 1)` Branches) -/

private theorem ls9_d2_0_1 :
    countTransFn ls9EntryNat 7 2 [2, 3, 4, 5, 6, 7, 8] [2, 1] = 1 := rfl

private theorem ls9_d2_0_3 :
    countTransFn ls9EntryNat 7 2 [1, 2, 4, 5, 6, 7, 8] [4, 1] = 2 := rfl

private theorem ls9_d2_0_4 :
    countTransFn ls9EntryNat 7 2 [1, 2, 3, 5, 6, 7, 8] [3, 1] = 0 := rfl

private theorem ls9_d2_0_5 :
    countTransFn ls9EntryNat 7 2 [1, 2, 3, 4, 6, 7, 8] [8, 1] = 3 := rfl

private theorem ls9_d2_0_6 :
    countTransFn ls9EntryNat 7 2 [1, 2, 3, 4, 5, 7, 8] [5, 1] = 2 := rfl

private theorem ls9_d2_0_7 :
    countTransFn ls9EntryNat 7 2 [1, 2, 3, 4, 5, 6, 8] [6, 1] = 0 := rfl

private theorem ls9_d2_0_8 :
    countTransFn ls9EntryNat 7 2 [1, 2, 3, 4, 5, 6, 7] [7, 1] = 0 := rfl

private theorem ls9_d2_1_2 :
    countTransFn ls9EntryNat 7 2 [0, 3, 4, 5, 6, 7, 8] [1, 0] = 1 := rfl

private theorem ls9_d2_1_3 :
    countTransFn ls9EntryNat 7 2 [0, 2, 4, 5, 6, 7, 8] [4, 0] = 0 := rfl

private theorem ls9_d2_1_4 :
    countTransFn ls9EntryNat 7 2 [0, 2, 3, 5, 6, 7, 8] [3, 0] = 2 := rfl

private theorem ls9_d2_1_5 :
    countTransFn ls9EntryNat 7 2 [0, 2, 3, 4, 6, 7, 8] [8, 0] = 3 := rfl

private theorem ls9_d2_1_6 :
    countTransFn ls9EntryNat 7 2 [0, 2, 3, 4, 5, 7, 8] [5, 0] = 0 := rfl

private theorem ls9_d2_1_7 :
    countTransFn ls9EntryNat 7 2 [0, 2, 3, 4, 5, 6, 8] [6, 0] = 0 := rfl

private theorem ls9_d2_1_8 :
    countTransFn ls9EntryNat 7 2 [0, 2, 3, 4, 5, 6, 7] [7, 0] = 2 := rfl

private theorem ls9_d2_2_0 :
    countTransFn ls9EntryNat 7 2 [1, 3, 4, 5, 6, 7, 8] [0, 2] = 2 := rfl

private theorem ls9_d2_2_3 :
    countTransFn ls9EntryNat 7 2 [0, 1, 4, 5, 6, 7, 8] [4, 2] = 1 := rfl

private theorem ls9_d2_2_4 :
    countTransFn ls9EntryNat 7 2 [0, 1, 3, 5, 6, 7, 8] [3, 2] = 1 := rfl

private theorem ls9_d2_2_5 :
    countTransFn ls9EntryNat 7 2 [0, 1, 3, 4, 6, 7, 8] [8, 2] = 1 := rfl

private theorem ls9_d2_2_6 :
    countTransFn ls9EntryNat 7 2 [0, 1, 3, 4, 5, 7, 8] [5, 2] = 1 := rfl

private theorem ls9_d2_2_7 :
    countTransFn ls9EntryNat 7 2 [0, 1, 3, 4, 5, 6, 8] [6, 2] = 1 := rfl

private theorem ls9_d2_2_8 :
    countTransFn ls9EntryNat 7 2 [0, 1, 3, 4, 5, 6, 7] [7, 2] = 1 := rfl

private theorem ls9_d2_3_0 :
    countTransFn ls9EntryNat 7 2 [1, 2, 4, 5, 6, 7, 8] [0, 5] = 0 := rfl

private theorem ls9_d2_3_1 :
    countTransFn ls9EntryNat 7 2 [0, 2, 4, 5, 6, 7, 8] [2, 5] = 1 := rfl

private theorem ls9_d2_3_2 :
    countTransFn ls9EntryNat 7 2 [0, 1, 4, 5, 6, 7, 8] [1, 5] = 2 := rfl

private theorem ls9_d2_3_4 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 5, 6, 7, 8] [3, 5] = 1 := rfl

private theorem ls9_d2_3_5 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 4, 6, 7, 8] [8, 5] = 0 := rfl

private theorem ls9_d2_3_7 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 4, 5, 6, 8] [6, 5] = 2 := rfl

private theorem ls9_d2_3_8 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 4, 5, 6, 7] [7, 5] = 3 := rfl

private theorem ls9_d2_4_0 :
    countTransFn ls9EntryNat 7 2 [1, 2, 3, 5, 6, 7, 8] [0, 6] = 0 := rfl

private theorem ls9_d2_4_1 :
    countTransFn ls9EntryNat 7 2 [0, 2, 3, 5, 6, 7, 8] [2, 6] = 0 := rfl

private theorem ls9_d2_4_2 :
    countTransFn ls9EntryNat 7 2 [0, 1, 3, 5, 6, 7, 8] [1, 6] = 2 := rfl

private theorem ls9_d2_4_3 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 5, 6, 7, 8] [4, 6] = 0 := rfl

private theorem ls9_d2_4_5 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 6, 7, 8] [8, 6] = 1 := rfl

private theorem ls9_d2_4_6 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 5, 7, 8] [5, 6] = 1 := rfl

private theorem ls9_d2_4_8 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 5, 6, 7] [7, 6] = 0 := rfl

private theorem ls9_d2_5_0 :
    countTransFn ls9EntryNat 7 2 [1, 2, 3, 4, 6, 7, 8] [0, 7] = 3 := rfl

private theorem ls9_d2_5_1 :
    countTransFn ls9EntryNat 7 2 [0, 2, 3, 4, 6, 7, 8] [2, 7] = 2 := rfl

private theorem ls9_d2_5_2 :
    countTransFn ls9EntryNat 7 2 [0, 1, 3, 4, 6, 7, 8] [1, 7] = 1 := rfl

private theorem ls9_d2_5_3 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 4, 6, 7, 8] [4, 7] = 0 := rfl

private theorem ls9_d2_5_4 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 6, 7, 8] [3, 7] = 0 := rfl

private theorem ls9_d2_5_6 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 4, 7, 8] [5, 7] = 1 := rfl

private theorem ls9_d2_5_7 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 4, 6, 8] [6, 7] = 2 := rfl

private theorem ls9_d2_6_0 :
    countTransFn ls9EntryNat 7 2 [1, 2, 3, 4, 5, 7, 8] [0, 8] = 3 := rfl

private theorem ls9_d2_6_1 :
    countTransFn ls9EntryNat 7 2 [0, 2, 3, 4, 5, 7, 8] [2, 8] = 1 := rfl

private theorem ls9_d2_6_2 :
    countTransFn ls9EntryNat 7 2 [0, 1, 3, 4, 5, 7, 8] [1, 8] = 2 := rfl

private theorem ls9_d2_6_3 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 4, 5, 7, 8] [4, 8] = 0 := rfl

private theorem ls9_d2_6_4 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 5, 7, 8] [3, 8] = 0 := rfl

private theorem ls9_d2_6_7 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 4, 5, 8] [6, 8] = 2 := rfl

private theorem ls9_d2_6_8 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 4, 5, 7] [7, 8] = 1 := rfl

private theorem ls9_d2_7_0 :
    countTransFn ls9EntryNat 7 2 [1, 2, 3, 4, 5, 6, 8] [0, 4] = 0 := rfl

private theorem ls9_d2_7_1 :
    countTransFn ls9EntryNat 7 2 [0, 2, 3, 4, 5, 6, 8] [2, 4] = 2 := rfl

private theorem ls9_d2_7_2 :
    countTransFn ls9EntryNat 7 2 [0, 1, 3, 4, 5, 6, 8] [1, 4] = 0 := rfl

private theorem ls9_d2_7_4 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 5, 6, 8] [3, 4] = 0 := rfl

private theorem ls9_d2_7_5 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 4, 6, 8] [8, 4] = 1 := rfl

private theorem ls9_d2_7_6 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 4, 5, 8] [5, 4] = 0 := rfl

private theorem ls9_d2_7_8 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 4, 5, 6] [7, 4] = 1 := rfl

private theorem ls9_d2_8_0 :
    countTransFn ls9EntryNat 7 2 [1, 2, 3, 4, 5, 6, 7] [0, 3] = 0 := rfl

private theorem ls9_d2_8_1 :
    countTransFn ls9EntryNat 7 2 [0, 2, 3, 4, 5, 6, 7] [2, 3] = 2 := rfl

private theorem ls9_d2_8_2 :
    countTransFn ls9EntryNat 7 2 [0, 1, 3, 4, 5, 6, 7] [1, 3] = 1 := rfl

private theorem ls9_d2_8_3 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 4, 5, 6, 7] [4, 3] = 1 := rfl

private theorem ls9_d2_8_5 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 4, 6, 7] [8, 3] = 0 := rfl

private theorem ls9_d2_8_6 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 4, 5, 7] [5, 3] = 3 := rfl

private theorem ls9_d2_8_7 :
    countTransFn ls9EntryNat 7 2 [0, 1, 2, 3, 4, 5, 6] [6, 3] = 2 := rfl

/-! ## Row-0 Branch Totals (`c = 0..8`) -/

private theorem ls9_c0_0 :
    countTransFn ls9EntryNat 8 1 [1, 2, 3, 4, 5, 6, 7, 8] [1] = 8 := by
  refine (countTransFn_succ ls9EntryNat 7 1 [1, 2, 3, 4, 5, 6, 7, 8] [1]).trans ?_
  refine sumBy_cons_eq 1 7 (fn_branch_eq ls9EntryNat 7 1 1 2 [1, 2, 3, 4, 5, 6, 7, 8] [2, 3, 4, 5, 6, 7, 8] [1] 1 rfl rfl rfl ls9_d2_0_1) rfl ?_
  refine sumBy_cons_eq 0 7 (fn_branch_skip ls9EntryNat 7 1 2 1 [1, 2, 3, 4, 5, 6, 7, 8] [1] rfl rfl) rfl ?_
  refine sumBy_cons_eq 2 5 (fn_branch_eq ls9EntryNat 7 1 3 4 [1, 2, 3, 4, 5, 6, 7, 8] [1, 2, 4, 5, 6, 7, 8] [1] 2 rfl rfl rfl ls9_d2_0_3) rfl ?_
  refine sumBy_cons_eq 0 5 (fn_branch_eq ls9EntryNat 7 1 4 3 [1, 2, 3, 4, 5, 6, 7, 8] [1, 2, 3, 5, 6, 7, 8] [1] 0 rfl rfl rfl ls9_d2_0_4) rfl ?_
  refine sumBy_cons_eq 3 2 (fn_branch_eq ls9EntryNat 7 1 5 8 [1, 2, 3, 4, 5, 6, 7, 8] [1, 2, 3, 4, 6, 7, 8] [1] 3 rfl rfl rfl ls9_d2_0_5) rfl ?_
  refine sumBy_cons_eq 2 0 (fn_branch_eq ls9EntryNat 7 1 6 5 [1, 2, 3, 4, 5, 6, 7, 8] [1, 2, 3, 4, 5, 7, 8] [1] 2 rfl rfl rfl ls9_d2_0_6) rfl ?_
  refine sumBy_cons_eq 0 0 (fn_branch_eq ls9EntryNat 7 1 7 6 [1, 2, 3, 4, 5, 6, 7, 8] [1, 2, 3, 4, 5, 6, 8] [1] 0 rfl rfl rfl ls9_d2_0_7) rfl ?_
  refine sumBy_cons_eq 0 0 (fn_branch_eq ls9EntryNat 7 1 8 7 [1, 2, 3, 4, 5, 6, 7, 8] [1, 2, 3, 4, 5, 6, 7] [1] 0 rfl rfl rfl ls9_d2_0_8) rfl ?_
  rfl

private theorem ls9_c0_1 :
    countTransFn ls9EntryNat 8 1 [0, 2, 3, 4, 5, 6, 7, 8] [0] = 8 := by
  refine (countTransFn_succ ls9EntryNat 7 1 [0, 2, 3, 4, 5, 6, 7, 8] [0]).trans ?_
  refine sumBy_cons_eq 0 8 (fn_branch_skip ls9EntryNat 7 1 0 0 [0, 2, 3, 4, 5, 6, 7, 8] [0] rfl rfl) rfl ?_
  refine sumBy_cons_eq 1 7 (fn_branch_eq ls9EntryNat 7 1 2 1 [0, 2, 3, 4, 5, 6, 7, 8] [0, 3, 4, 5, 6, 7, 8] [0] 1 rfl rfl rfl ls9_d2_1_2) rfl ?_
  refine sumBy_cons_eq 0 7 (fn_branch_eq ls9EntryNat 7 1 3 4 [0, 2, 3, 4, 5, 6, 7, 8] [0, 2, 4, 5, 6, 7, 8] [0] 0 rfl rfl rfl ls9_d2_1_3) rfl ?_
  refine sumBy_cons_eq 2 5 (fn_branch_eq ls9EntryNat 7 1 4 3 [0, 2, 3, 4, 5, 6, 7, 8] [0, 2, 3, 5, 6, 7, 8] [0] 2 rfl rfl rfl ls9_d2_1_4) rfl ?_
  refine sumBy_cons_eq 3 2 (fn_branch_eq ls9EntryNat 7 1 5 8 [0, 2, 3, 4, 5, 6, 7, 8] [0, 2, 3, 4, 6, 7, 8] [0] 3 rfl rfl rfl ls9_d2_1_5) rfl ?_
  refine sumBy_cons_eq 0 2 (fn_branch_eq ls9EntryNat 7 1 6 5 [0, 2, 3, 4, 5, 6, 7, 8] [0, 2, 3, 4, 5, 7, 8] [0] 0 rfl rfl rfl ls9_d2_1_6) rfl ?_
  refine sumBy_cons_eq 0 2 (fn_branch_eq ls9EntryNat 7 1 7 6 [0, 2, 3, 4, 5, 6, 7, 8] [0, 2, 3, 4, 5, 6, 8] [0] 0 rfl rfl rfl ls9_d2_1_7) rfl ?_
  refine sumBy_cons_eq 2 0 (fn_branch_eq ls9EntryNat 7 1 8 7 [0, 2, 3, 4, 5, 6, 7, 8] [0, 2, 3, 4, 5, 6, 7] [0] 2 rfl rfl rfl ls9_d2_1_8) rfl ?_
  rfl

private theorem ls9_c0_2 :
    countTransFn ls9EntryNat 8 1 [0, 1, 3, 4, 5, 6, 7, 8] [2] = 8 := by
  refine (countTransFn_succ ls9EntryNat 7 1 [0, 1, 3, 4, 5, 6, 7, 8] [2]).trans ?_
  refine sumBy_cons_eq 2 6 (fn_branch_eq ls9EntryNat 7 1 0 0 [0, 1, 3, 4, 5, 6, 7, 8] [1, 3, 4, 5, 6, 7, 8] [2] 2 rfl rfl rfl ls9_d2_2_0) rfl ?_
  refine sumBy_cons_eq 0 6 (fn_branch_skip ls9EntryNat 7 1 1 2 [0, 1, 3, 4, 5, 6, 7, 8] [2] rfl rfl) rfl ?_
  refine sumBy_cons_eq 1 5 (fn_branch_eq ls9EntryNat 7 1 3 4 [0, 1, 3, 4, 5, 6, 7, 8] [0, 1, 4, 5, 6, 7, 8] [2] 1 rfl rfl rfl ls9_d2_2_3) rfl ?_
  refine sumBy_cons_eq 1 4 (fn_branch_eq ls9EntryNat 7 1 4 3 [0, 1, 3, 4, 5, 6, 7, 8] [0, 1, 3, 5, 6, 7, 8] [2] 1 rfl rfl rfl ls9_d2_2_4) rfl ?_
  refine sumBy_cons_eq 1 3 (fn_branch_eq ls9EntryNat 7 1 5 8 [0, 1, 3, 4, 5, 6, 7, 8] [0, 1, 3, 4, 6, 7, 8] [2] 1 rfl rfl rfl ls9_d2_2_5) rfl ?_
  refine sumBy_cons_eq 1 2 (fn_branch_eq ls9EntryNat 7 1 6 5 [0, 1, 3, 4, 5, 6, 7, 8] [0, 1, 3, 4, 5, 7, 8] [2] 1 rfl rfl rfl ls9_d2_2_6) rfl ?_
  refine sumBy_cons_eq 1 1 (fn_branch_eq ls9EntryNat 7 1 7 6 [0, 1, 3, 4, 5, 6, 7, 8] [0, 1, 3, 4, 5, 6, 8] [2] 1 rfl rfl rfl ls9_d2_2_7) rfl ?_
  refine sumBy_cons_eq 1 0 (fn_branch_eq ls9EntryNat 7 1 8 7 [0, 1, 3, 4, 5, 6, 7, 8] [0, 1, 3, 4, 5, 6, 7] [2] 1 rfl rfl rfl ls9_d2_2_8) rfl ?_
  rfl

private theorem ls9_c0_3 :
    countTransFn ls9EntryNat 8 1 [0, 1, 2, 4, 5, 6, 7, 8] [5] = 9 := by
  refine (countTransFn_succ ls9EntryNat 7 1 [0, 1, 2, 4, 5, 6, 7, 8] [5]).trans ?_
  refine sumBy_cons_eq 0 9 (fn_branch_eq ls9EntryNat 7 1 0 0 [0, 1, 2, 4, 5, 6, 7, 8] [1, 2, 4, 5, 6, 7, 8] [5] 0 rfl rfl rfl ls9_d2_3_0) rfl ?_
  refine sumBy_cons_eq 1 8 (fn_branch_eq ls9EntryNat 7 1 1 2 [0, 1, 2, 4, 5, 6, 7, 8] [0, 2, 4, 5, 6, 7, 8] [5] 1 rfl rfl rfl ls9_d2_3_1) rfl ?_
  refine sumBy_cons_eq 2 6 (fn_branch_eq ls9EntryNat 7 1 2 1 [0, 1, 2, 4, 5, 6, 7, 8] [0, 1, 4, 5, 6, 7, 8] [5] 2 rfl rfl rfl ls9_d2_3_2) rfl ?_
  refine sumBy_cons_eq 1 5 (fn_branch_eq ls9EntryNat 7 1 4 3 [0, 1, 2, 4, 5, 6, 7, 8] [0, 1, 2, 5, 6, 7, 8] [5] 1 rfl rfl rfl ls9_d2_3_4) rfl ?_
  refine sumBy_cons_eq 0 5 (fn_branch_eq ls9EntryNat 7 1 5 8 [0, 1, 2, 4, 5, 6, 7, 8] [0, 1, 2, 4, 6, 7, 8] [5] 0 rfl rfl rfl ls9_d2_3_5) rfl ?_
  refine sumBy_cons_eq 0 5 (fn_branch_skip ls9EntryNat 7 1 6 5 [0, 1, 2, 4, 5, 6, 7, 8] [5] rfl rfl) rfl ?_
  refine sumBy_cons_eq 2 3 (fn_branch_eq ls9EntryNat 7 1 7 6 [0, 1, 2, 4, 5, 6, 7, 8] [0, 1, 2, 4, 5, 6, 8] [5] 2 rfl rfl rfl ls9_d2_3_7) rfl ?_
  refine sumBy_cons_eq 3 0 (fn_branch_eq ls9EntryNat 7 1 8 7 [0, 1, 2, 4, 5, 6, 7, 8] [0, 1, 2, 4, 5, 6, 7] [5] 3 rfl rfl rfl ls9_d2_3_8) rfl ?_
  rfl

private theorem ls9_c0_4 :
    countTransFn ls9EntryNat 8 1 [0, 1, 2, 3, 5, 6, 7, 8] [6] = 4 := by
  refine (countTransFn_succ ls9EntryNat 7 1 [0, 1, 2, 3, 5, 6, 7, 8] [6]).trans ?_
  refine sumBy_cons_eq 0 4 (fn_branch_eq ls9EntryNat 7 1 0 0 [0, 1, 2, 3, 5, 6, 7, 8] [1, 2, 3, 5, 6, 7, 8] [6] 0 rfl rfl rfl ls9_d2_4_0) rfl ?_
  refine sumBy_cons_eq 0 4 (fn_branch_eq ls9EntryNat 7 1 1 2 [0, 1, 2, 3, 5, 6, 7, 8] [0, 2, 3, 5, 6, 7, 8] [6] 0 rfl rfl rfl ls9_d2_4_1) rfl ?_
  refine sumBy_cons_eq 2 2 (fn_branch_eq ls9EntryNat 7 1 2 1 [0, 1, 2, 3, 5, 6, 7, 8] [0, 1, 3, 5, 6, 7, 8] [6] 2 rfl rfl rfl ls9_d2_4_2) rfl ?_
  refine sumBy_cons_eq 0 2 (fn_branch_eq ls9EntryNat 7 1 3 4 [0, 1, 2, 3, 5, 6, 7, 8] [0, 1, 2, 5, 6, 7, 8] [6] 0 rfl rfl rfl ls9_d2_4_3) rfl ?_
  refine sumBy_cons_eq 1 1 (fn_branch_eq ls9EntryNat 7 1 5 8 [0, 1, 2, 3, 5, 6, 7, 8] [0, 1, 2, 3, 6, 7, 8] [6] 1 rfl rfl rfl ls9_d2_4_5) rfl ?_
  refine sumBy_cons_eq 1 0 (fn_branch_eq ls9EntryNat 7 1 6 5 [0, 1, 2, 3, 5, 6, 7, 8] [0, 1, 2, 3, 5, 7, 8] [6] 1 rfl rfl rfl ls9_d2_4_6) rfl ?_
  refine sumBy_cons_eq 0 0 (fn_branch_skip ls9EntryNat 7 1 7 6 [0, 1, 2, 3, 5, 6, 7, 8] [6] rfl rfl) rfl ?_
  refine sumBy_cons_eq 0 0 (fn_branch_eq ls9EntryNat 7 1 8 7 [0, 1, 2, 3, 5, 6, 7, 8] [0, 1, 2, 3, 5, 6, 7] [6] 0 rfl rfl rfl ls9_d2_4_8) rfl ?_
  rfl

private theorem ls9_c0_5 :
    countTransFn ls9EntryNat 8 1 [0, 1, 2, 3, 4, 6, 7, 8] [7] = 9 := by
  refine (countTransFn_succ ls9EntryNat 7 1 [0, 1, 2, 3, 4, 6, 7, 8] [7]).trans ?_
  refine sumBy_cons_eq 3 6 (fn_branch_eq ls9EntryNat 7 1 0 0 [0, 1, 2, 3, 4, 6, 7, 8] [1, 2, 3, 4, 6, 7, 8] [7] 3 rfl rfl rfl ls9_d2_5_0) rfl ?_
  refine sumBy_cons_eq 2 4 (fn_branch_eq ls9EntryNat 7 1 1 2 [0, 1, 2, 3, 4, 6, 7, 8] [0, 2, 3, 4, 6, 7, 8] [7] 2 rfl rfl rfl ls9_d2_5_1) rfl ?_
  refine sumBy_cons_eq 1 3 (fn_branch_eq ls9EntryNat 7 1 2 1 [0, 1, 2, 3, 4, 6, 7, 8] [0, 1, 3, 4, 6, 7, 8] [7] 1 rfl rfl rfl ls9_d2_5_2) rfl ?_
  refine sumBy_cons_eq 0 3 (fn_branch_eq ls9EntryNat 7 1 3 4 [0, 1, 2, 3, 4, 6, 7, 8] [0, 1, 2, 4, 6, 7, 8] [7] 0 rfl rfl rfl ls9_d2_5_3) rfl ?_
  refine sumBy_cons_eq 0 3 (fn_branch_eq ls9EntryNat 7 1 4 3 [0, 1, 2, 3, 4, 6, 7, 8] [0, 1, 2, 3, 6, 7, 8] [7] 0 rfl rfl rfl ls9_d2_5_4) rfl ?_
  refine sumBy_cons_eq 1 2 (fn_branch_eq ls9EntryNat 7 1 6 5 [0, 1, 2, 3, 4, 6, 7, 8] [0, 1, 2, 3, 4, 7, 8] [7] 1 rfl rfl rfl ls9_d2_5_6) rfl ?_
  refine sumBy_cons_eq 2 0 (fn_branch_eq ls9EntryNat 7 1 7 6 [0, 1, 2, 3, 4, 6, 7, 8] [0, 1, 2, 3, 4, 6, 8] [7] 2 rfl rfl rfl ls9_d2_5_7) rfl ?_
  refine sumBy_cons_eq 0 0 (fn_branch_skip ls9EntryNat 7 1 8 7 [0, 1, 2, 3, 4, 6, 7, 8] [7] rfl rfl) rfl ?_
  rfl

private theorem ls9_c0_6 :
    countTransFn ls9EntryNat 8 1 [0, 1, 2, 3, 4, 5, 7, 8] [8] = 9 := by
  refine (countTransFn_succ ls9EntryNat 7 1 [0, 1, 2, 3, 4, 5, 7, 8] [8]).trans ?_
  refine sumBy_cons_eq 3 6 (fn_branch_eq ls9EntryNat 7 1 0 0 [0, 1, 2, 3, 4, 5, 7, 8] [1, 2, 3, 4, 5, 7, 8] [8] 3 rfl rfl rfl ls9_d2_6_0) rfl ?_
  refine sumBy_cons_eq 1 5 (fn_branch_eq ls9EntryNat 7 1 1 2 [0, 1, 2, 3, 4, 5, 7, 8] [0, 2, 3, 4, 5, 7, 8] [8] 1 rfl rfl rfl ls9_d2_6_1) rfl ?_
  refine sumBy_cons_eq 2 3 (fn_branch_eq ls9EntryNat 7 1 2 1 [0, 1, 2, 3, 4, 5, 7, 8] [0, 1, 3, 4, 5, 7, 8] [8] 2 rfl rfl rfl ls9_d2_6_2) rfl ?_
  refine sumBy_cons_eq 0 3 (fn_branch_eq ls9EntryNat 7 1 3 4 [0, 1, 2, 3, 4, 5, 7, 8] [0, 1, 2, 4, 5, 7, 8] [8] 0 rfl rfl rfl ls9_d2_6_3) rfl ?_
  refine sumBy_cons_eq 0 3 (fn_branch_eq ls9EntryNat 7 1 4 3 [0, 1, 2, 3, 4, 5, 7, 8] [0, 1, 2, 3, 5, 7, 8] [8] 0 rfl rfl rfl ls9_d2_6_4) rfl ?_
  refine sumBy_cons_eq 0 3 (fn_branch_skip ls9EntryNat 7 1 5 8 [0, 1, 2, 3, 4, 5, 7, 8] [8] rfl rfl) rfl ?_
  refine sumBy_cons_eq 2 1 (fn_branch_eq ls9EntryNat 7 1 7 6 [0, 1, 2, 3, 4, 5, 7, 8] [0, 1, 2, 3, 4, 5, 8] [8] 2 rfl rfl rfl ls9_d2_6_7) rfl ?_
  refine sumBy_cons_eq 1 0 (fn_branch_eq ls9EntryNat 7 1 8 7 [0, 1, 2, 3, 4, 5, 7, 8] [0, 1, 2, 3, 4, 5, 7] [8] 1 rfl rfl rfl ls9_d2_6_8) rfl ?_
  rfl

private theorem ls9_c0_7 :
    countTransFn ls9EntryNat 8 1 [0, 1, 2, 3, 4, 5, 6, 8] [4] = 4 := by
  refine (countTransFn_succ ls9EntryNat 7 1 [0, 1, 2, 3, 4, 5, 6, 8] [4]).trans ?_
  refine sumBy_cons_eq 0 4 (fn_branch_eq ls9EntryNat 7 1 0 0 [0, 1, 2, 3, 4, 5, 6, 8] [1, 2, 3, 4, 5, 6, 8] [4] 0 rfl rfl rfl ls9_d2_7_0) rfl ?_
  refine sumBy_cons_eq 2 2 (fn_branch_eq ls9EntryNat 7 1 1 2 [0, 1, 2, 3, 4, 5, 6, 8] [0, 2, 3, 4, 5, 6, 8] [4] 2 rfl rfl rfl ls9_d2_7_1) rfl ?_
  refine sumBy_cons_eq 0 2 (fn_branch_eq ls9EntryNat 7 1 2 1 [0, 1, 2, 3, 4, 5, 6, 8] [0, 1, 3, 4, 5, 6, 8] [4] 0 rfl rfl rfl ls9_d2_7_2) rfl ?_
  refine sumBy_cons_eq 0 2 (fn_branch_skip ls9EntryNat 7 1 3 4 [0, 1, 2, 3, 4, 5, 6, 8] [4] rfl rfl) rfl ?_
  refine sumBy_cons_eq 0 2 (fn_branch_eq ls9EntryNat 7 1 4 3 [0, 1, 2, 3, 4, 5, 6, 8] [0, 1, 2, 3, 5, 6, 8] [4] 0 rfl rfl rfl ls9_d2_7_4) rfl ?_
  refine sumBy_cons_eq 1 1 (fn_branch_eq ls9EntryNat 7 1 5 8 [0, 1, 2, 3, 4, 5, 6, 8] [0, 1, 2, 3, 4, 6, 8] [4] 1 rfl rfl rfl ls9_d2_7_5) rfl ?_
  refine sumBy_cons_eq 0 1 (fn_branch_eq ls9EntryNat 7 1 6 5 [0, 1, 2, 3, 4, 5, 6, 8] [0, 1, 2, 3, 4, 5, 8] [4] 0 rfl rfl rfl ls9_d2_7_6) rfl ?_
  refine sumBy_cons_eq 1 0 (fn_branch_eq ls9EntryNat 7 1 8 7 [0, 1, 2, 3, 4, 5, 6, 8] [0, 1, 2, 3, 4, 5, 6] [4] 1 rfl rfl rfl ls9_d2_7_8) rfl ?_
  rfl

private theorem ls9_c0_8 :
    countTransFn ls9EntryNat 8 1 [0, 1, 2, 3, 4, 5, 6, 7] [3] = 9 := by
  refine (countTransFn_succ ls9EntryNat 7 1 [0, 1, 2, 3, 4, 5, 6, 7] [3]).trans ?_
  refine sumBy_cons_eq 0 9 (fn_branch_eq ls9EntryNat 7 1 0 0 [0, 1, 2, 3, 4, 5, 6, 7] [1, 2, 3, 4, 5, 6, 7] [3] 0 rfl rfl rfl ls9_d2_8_0) rfl ?_
  refine sumBy_cons_eq 2 7 (fn_branch_eq ls9EntryNat 7 1 1 2 [0, 1, 2, 3, 4, 5, 6, 7] [0, 2, 3, 4, 5, 6, 7] [3] 2 rfl rfl rfl ls9_d2_8_1) rfl ?_
  refine sumBy_cons_eq 1 6 (fn_branch_eq ls9EntryNat 7 1 2 1 [0, 1, 2, 3, 4, 5, 6, 7] [0, 1, 3, 4, 5, 6, 7] [3] 1 rfl rfl rfl ls9_d2_8_2) rfl ?_
  refine sumBy_cons_eq 1 5 (fn_branch_eq ls9EntryNat 7 1 3 4 [0, 1, 2, 3, 4, 5, 6, 7] [0, 1, 2, 4, 5, 6, 7] [3] 1 rfl rfl rfl ls9_d2_8_3) rfl ?_
  refine sumBy_cons_eq 0 5 (fn_branch_skip ls9EntryNat 7 1 4 3 [0, 1, 2, 3, 4, 5, 6, 7] [3] rfl rfl) rfl ?_
  refine sumBy_cons_eq 0 5 (fn_branch_eq ls9EntryNat 7 1 5 8 [0, 1, 2, 3, 4, 5, 6, 7] [0, 1, 2, 3, 4, 6, 7] [3] 0 rfl rfl rfl ls9_d2_8_5) rfl ?_
  refine sumBy_cons_eq 3 2 (fn_branch_eq ls9EntryNat 7 1 6 5 [0, 1, 2, 3, 4, 5, 6, 7] [0, 1, 2, 3, 4, 5, 7] [3] 3 rfl rfl rfl ls9_d2_8_6) rfl ?_
  refine sumBy_cons_eq 2 0 (fn_branch_eq ls9EntryNat 7 1 7 6 [0, 1, 2, 3, 4, 5, 6, 7] [0, 1, 2, 3, 4, 5, 6] [3] 2 rfl rfl rfl ls9_d2_8_7) rfl ?_
  rfl

private theorem ls9_count_eq_68 :
    countTransFn ls9EntryNat 9 0 [0, 1, 2, 3, 4, 5, 6, 7, 8] [] = 68 := by
  refine (countTransFn_succ ls9EntryNat 8 0 [0, 1, 2, 3, 4, 5, 6, 7, 8] []).trans ?_
  refine sumBy_cons_eq 8 60 (fn_branch_eq ls9EntryNat 8 0 0 1 [0, 1, 2, 3, 4, 5, 6, 7, 8] [1, 2, 3, 4, 5, 6, 7, 8] [] 8 rfl rfl rfl ls9_c0_0) rfl ?_
  refine sumBy_cons_eq 8 52 (fn_branch_eq ls9EntryNat 8 0 1 0 [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 2, 3, 4, 5, 6, 7, 8] [] 8 rfl rfl rfl ls9_c0_1) rfl ?_
  refine sumBy_cons_eq 8 44 (fn_branch_eq ls9EntryNat 8 0 2 2 [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 1, 3, 4, 5, 6, 7, 8] [] 8 rfl rfl rfl ls9_c0_2) rfl ?_
  refine sumBy_cons_eq 9 35 (fn_branch_eq ls9EntryNat 8 0 3 5 [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 4, 5, 6, 7, 8] [] 9 rfl rfl rfl ls9_c0_3) rfl ?_
  refine sumBy_cons_eq 4 31 (fn_branch_eq ls9EntryNat 8 0 4 6 [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 5, 6, 7, 8] [] 4 rfl rfl rfl ls9_c0_4) rfl ?_
  refine sumBy_cons_eq 9 22 (fn_branch_eq ls9EntryNat 8 0 5 7 [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 4, 6, 7, 8] [] 9 rfl rfl rfl ls9_c0_5) rfl ?_
  refine sumBy_cons_eq 9 13 (fn_branch_eq ls9EntryNat 8 0 6 8 [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 4, 5, 7, 8] [] 9 rfl rfl rfl ls9_c0_6) rfl ?_
  refine sumBy_cons_eq 4 9 (fn_branch_eq ls9EntryNat 8 0 7 4 [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 4, 5, 6, 8] [] 4 rfl rfl rfl ls9_c0_7) rfl ?_
  refine sumBy_cons_eq 9 0 (fn_branch_eq ls9EntryNat 8 0 8 3 [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 4, 5, 6, 7] [] 9 rfl rfl rfl ls9_c0_8) rfl ?_
  rfl

/-- Pure-kernel exact transversal count for Wanless's concrete order-9 few-transversal witness `LS9fewtrans`:
`transversalCount ls9FewTrans = 68` (class-wide order-9 minimality is cited from McKay–McLeod–Wanless 2006
and not proved in Lean). -/
theorem ls9FewTrans_transversalCount_eq_68 :
    transversalCount ls9FewTrans = 68 := by
  rw [transversalCount_eq_enumTransversals_length, enumTransversals]
  rw [enumTransAux_length_eq_countTransFn ls9FewTrans.toGrid ls9EntryNat 9
    ls9FewTrans_toGrid_getD 9 0 (List.range 9) [] (by omega)
    (fun c hc => List.mem_range.mp hc)]
  have hrange : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  rw [hrange]
  exact ls9_count_eq_68

end RyserTransversals
