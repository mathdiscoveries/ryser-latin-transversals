/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Shared Specification Definitions for `RyserTransversals`

Canonical tactic-free public definitions, structures, and instances matching the
corresponding declarations in `Challenge.lean` (checked locally for definitionally equal
kernel statements across all 70 compared theorems in `comparator.json`; `comparator.json`
selects 70 theorems and no standalone definitions, and source formatting/layout differs
in places such as `LatinSquare.ofInjective`). Zero `sorry`, zero `native_decide`,
standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace RyserTransversals

open scoped BigOperators

/-! ## Foundations, Orthogonal Mates, & Classical Cyclic Parity -/

/-- An `n × n` Latin square on `Fin n`: every row and every column is a bijection. -/
structure LatinSquare (n : ℕ) where
  entry : Fin n → Fin n → Fin n
  row_bijective : ∀ r : Fin n, Function.Bijective (entry r)
  col_bijective : ∀ c : Fin n, Function.Bijective (fun r => entry r c)

namespace LatinSquare

variable {n : ℕ}

/-- Smart constructor on `Fin n`: row and column injectivity suffice for bijectivity. -/
def ofInjective (entry : Fin n → Fin n → Fin n)
    (hrow : ∀ r : Fin n, Function.Injective (entry r))
    (hcol : ∀ c : Fin n, Function.Injective (fun r => entry r c)) : LatinSquare n where
  entry := entry
  row_bijective r := (Finite.injective_iff_bijective).mp (hrow r)
  col_bijective c := (Finite.injective_iff_bijective).mp (hcol c)

/-- Column `c` of `L` as a permutation of `Fin n`. -/
noncomputable def colEquiv (L : LatinSquare n) (c : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun r => L.entry r c) (L.col_bijective c)

/-- A Latin square of positive order is reduced if row `0` and column `0` are the identity. -/
def IsReduced [NeZero n] (L : LatinSquare n) : Prop :=
  (∀ c : Fin n, L.entry 0 c = c) ∧ (∀ r : Fin n, L.entry r 0 = r)

/-- Hamming distance `|L₁ △ L₂|`: number of cells `(r, c)` where `L₁` and `L₂` differ. -/
def hammingDist (L₁ L₂ : LatinSquare n) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => L₁.entry p.1 p.2 ≠ L₂.entry p.1 p.2)).card

end LatinSquare

/-- A column permutation `σ` is a full transversal of `L` if `r ↦ L(r, σ(r))` is bijective. -/
def IsTransversal {n : ℕ} (L : LatinSquare n) (σ : Equiv.Perm (Fin n)) : Prop :=
  Function.Bijective (fun r : Fin n => L.entry r (σ r))

instance decidableIsTransversal {n : ℕ} (L : LatinSquare n) (σ : Equiv.Perm (Fin n)) :
    Decidable (IsTransversal L σ) :=
  decidable_of_iff (∀ r₁ r₂ : Fin n, L.entry r₁ (σ r₁) = L.entry r₂ (σ r₂) → r₁ = r₂)
    (Finite.injective_iff_bijective (f := fun r : Fin n => L.entry r (σ r)))

/-- The symbol permutation `τ(r) = L(r, σ(r))` associated to a transversal `σ`. -/
noncomputable def IsTransversal.symPerm {n : ℕ} {L : LatinSquare n} {σ : Equiv.Perm (Fin n)}
    (h : IsTransversal L σ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun r => L.entry r (σ r)) h

/-- The finset of all full transversals of `L`. -/
def transversalFinset {n : ℕ} (L : LatinSquare n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => IsTransversal L σ)

/-- The exact transversal count `T(L)`. -/
def transversalCount {n : ℕ} (L : LatinSquare n) : ℕ :=
  (transversalFinset L).card

/-- `L` admits at least one full transversal. -/
def HasTransversal {n : ℕ} (L : LatinSquare n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), IsTransversal L σ

/-- Cell `(r, c)` is a bachelor cell if no full transversal passes through it. -/
def IsBachelorCell {n : ℕ} (L : LatinSquare n) (r c : Fin n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), IsTransversal L σ → σ r ≠ c

instance decidableIsBachelorCell {n : ℕ} (L : LatinSquare n) (r c : Fin n) :
    Decidable (IsBachelorCell L r c) :=
  inferInstanceAs (Decidable (∀ σ : Equiv.Perm (Fin n), IsTransversal L σ → σ r ≠ c))

/-- A partial transversal is a set of cells with pairwise distinct rows, columns, and symbols. -/
def IsPartialTransversal {n : ℕ} (L : LatinSquare n) (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ L.entry p.1 p.2 ≠ L.entry q.1 q.2

/-- `M` is an orthogonal mate of `L` if `(r, c) ↦ (L(r, c), M(r, c))` is bijective. -/
def IsOrthogonalMate {n : ℕ} (L M : LatinSquare n) : Prop :=
  Function.Bijective (fun p : Fin n × Fin n => (L.entry p.1 p.2, M.entry p.1 p.2))

/-- The Cayley-table Latin square of a group `G` indexed by an equivalence `e : Fin n ≃ G`. -/
def cayleySquareOfEquiv {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G) : LatinSquare n :=
  LatinSquare.ofInjective (fun r c => e.symm (e r * e c))
    (fun _ _ _ h => e.injective (mul_left_cancel (e.symm.injective h)))
    (fun _ _ _ h => e.injective (mul_right_cancel (e.symm.injective h)))

/-- The Cayley-table Latin square of any finite group `G` on `Fin (Fintype.card G)`. -/
noncomputable def cayleySquare (G : Type*) [Group G] [Fintype G] :
    LatinSquare (Fintype.card G) :=
  cayleySquareOfEquiv (Fintype.equivFin G).symm

/-- The cyclic addition-table Latin square $\mathbb{Z}_n$: `entry r c = (r + c) mod n`. -/
def cyclicSquare (n : ℕ) : LatinSquare n :=
  LatinSquare.ofInjective
    (fun r c : Fin n => r + c)
    (Nat.casesOn (motive := fun k => ∀ r : Fin k, Function.Injective (fun c : Fin k => r + c)) n
      (fun r => Fin.elim0 r)
      (fun m (r c₁ c₂ : ZMod (m + 1)) (h : r + c₁ = r + c₂) =>
        ((neg_add_cancel_left r c₁).symm.trans (congrArg (-r + ·) h)).trans
          (neg_add_cancel_left r c₂)))
    (Nat.casesOn (motive := fun k => ∀ c : Fin k, Function.Injective (fun r : Fin k => r + c)) n
      (fun c => Fin.elim0 c)
      (fun m (c r₁ r₂ : ZMod (m + 1)) (h : r₁ + c = r₂ + c) =>
        ((add_sub_cancel_right r₁ c).symm.trans (congrArg (· - c) h)).trans
          (add_sub_cancel_right r₂ c)))

/-! ## Odd-Order Delta-Lemma No-Go, Mod-4 Z_2-Defect Dichotomy, Group Mates, & Heterogeneous Extensions -/

/-- Target obstruction sum $K(\alpha, \beta, \gamma) = \sum_r \alpha(r) + \sum_c \beta(c) - \sum_s \gamma(s)$. -/
def deltaTarget {n : ℕ} {A : Type*} [AddCommGroup A] (α β γ : Fin n → A) : A :=
  (∑ r : Fin n, α r) + (∑ c : Fin n, β c) - (∑ s : Fin n, γ s)

/-- Zero-defect $\Delta$-colouring predicate: $\gamma(L_{r,c}) = \alpha(r) + \beta(c)$ for all $(r, c)$. -/
def IsZeroDefectDelta {n : ℕ} {A : Type*} [AddCommGroup A]
    (L : LatinSquare n) (α β γ : Fin n → A) : Prop :=
  ∀ r c : Fin n, γ (L.entry r c) = α r + β c

/-- Number of defect cells `(r, c)` where `α r + β c ≠ γ (L.entry r c)` over `ZMod 2`. -/
def z2DefectCount {n : ℕ} (L : LatinSquare n) (α β γ : Fin n → ZMod 2) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => α p.1 + β p.2 ≠ γ (L.entry p.1 p.2))).card

/-- Nonzero $\mathbb{Z}_2$ $\Delta$-target condition ($K \equiv 1 \pmod 2$). -/
def z2TargetOdd {n : ℕ} (α β γ : Fin n → ZMod 2) : Prop :=
  deltaTarget α β γ = 1

/-- Closed-form minimum $\mathbb{Z}_2$-defect function for odd orders $n \ge 1$:
$(n + 1)/2$ when $n \equiv 1 \pmod 4$, and $n$ when $n \equiv 3 \pmod 4$. -/
def minZ2Defect (n : ℕ) : ℕ :=
  if n % 4 = 1 then (n + 1) / 2 else n

/-- Bilinear defect-bound polynomial $f_n(x, y, z) = n(x + y + z) - (xy + xz + yz)$. -/
def defectQuad (n x y z : ℤ) : ℤ :=
  n * (x + y + z) - (x * y + x * z + y * z)

/-- Latin square $M(r, c) = e^{-1}(e(r)^{-1} e(c))$ constructed for any indexed group `e : Fin n ≃ G`. It is not always orthogonal to `cayleySquareOfEquiv e` for even-order groups (for example, on the cyclic group of order 2, $g^{-1} = g$, so `groupMateOfEquiv e` equals `cayleySquareOfEquiv e` and is not orthogonal to it); the compared theorem `odd_group_cayley_orthogonalMate` proves orthogonality for finite groups of odd order. -/
def groupMateOfEquiv {G : Type*} [Group G] {n : ℕ} (e : Fin n ≃ G) : LatinSquare n :=
  LatinSquare.ofInjective (fun r c => e.symm ((e r)⁻¹ * e c))
    (fun _ _ _ h => e.injective (mul_left_cancel (e.symm.injective h)))
    (fun _ _ _ h => e.injective (inv_injective (mul_right_cancel (e.symm.injective h))))

/-- Elements of the non-abelian Frobenius group $F_{21} = \mathbb{Z}_7 \rtimes \mathbb{Z}_3$. -/
structure F21 where
  u : ZMod 7
  v : ZMod 3
  deriving DecidableEq

instance instFintypeF21 : Fintype F21 :=
  Fintype.ofEquiv (ZMod 7 × ZMod 3)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.u, x.v)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Automorphism action $v \mapsto 2^v \in (\mathbb{Z}_7)^\times$ of order $3$. -/
def f21Scale (v : ZMod 3) : ZMod 7 :=
  if v = 0 then 1 else if v = 1 then 2 else 4

instance instGroupF21 : Group F21 where
  mul x y := ⟨x.u + f21Scale x.v * y.u, x.v + y.v⟩
  one := ⟨0, 0⟩
  inv x := ⟨-(f21Scale (-x.v) * x.u), -x.v⟩
  mul_assoc x y z :=
    (congrArg (fun u => F21.mk u ((x.v + y.v) + z.v))
      ((add_assoc x.u (f21Scale x.v * y.u) (f21Scale (x.v + y.v) * z.u)).trans
        (congrArg (x.u + ·)
          ((congrArg (f21Scale x.v * y.u + ·)
            ((congrArg (· * z.u)
              ((of_decide_eq_true
                (p := ∀ a b : Fin 3, f21Scale (a + b) = f21Scale a * f21Scale b) rfl)
                x.v y.v)).trans
              (mul_assoc (f21Scale x.v) (f21Scale y.v) z.u))).trans
            (mul_add (f21Scale x.v) y.u (f21Scale y.v * z.u)).symm)))).trans
      (congrArg (F21.mk (x.u + f21Scale x.v * (y.u + f21Scale y.v * z.u)))
        (add_assoc x.v y.v z.v))
  one_mul x :=
    (congrArg (fun u => F21.mk u (0 + x.v))
      ((zero_add (f21Scale 0 * x.u)).trans
        ((congrArg (· * x.u) (of_decide_eq_true (p := f21Scale 0 = 1) rfl)).trans
          (one_mul x.u)))).trans
      (congrArg (F21.mk x.u) (zero_add x.v))
  mul_one x :=
    (congrArg (fun u => F21.mk u (x.v + 0))
      ((congrArg (x.u + ·) (mul_zero (f21Scale x.v))).trans (add_zero x.u))).trans
      (congrArg (F21.mk x.u) (add_zero x.v))
  inv_mul_cancel x :=
    (congrArg (fun u => F21.mk u (-x.v + x.v))
      (neg_add_cancel (f21Scale (-x.v) * x.u))).trans
      (congrArg (F21.mk 0) (neg_add_cancel x.v))

/-- Explicit equivalence `Fin 21 ≃ F21` giving a computable `21 × 21` Cayley Latin square. -/
def f21Equiv : Fin 21 ≃ F21 :=
  (finProdFinEquiv (m := 7) (n := 3)).symm.trans
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.u, x.v)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The heterogeneous block extension $A \wr (B_{i,j})$ of order $m \cdot k$. -/
def heteroExt {m k : ℕ} (A : LatinSquare m) (B : Fin m → Fin m → LatinSquare k) :
    LatinSquare (m * k) :=
  LatinSquare.ofInjective
    (fun r c =>
      finProdFinEquiv
        (A.entry (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1,
         (B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1).entry
           (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2))
    (fun r c₁ c₂ heq =>
      let hp := finProdFinEquiv.injective heq
      let hj : (finProdFinEquiv.symm c₁).1 = (finProdFinEquiv.symm c₂).1 :=
        (A.row_bijective (finProdFinEquiv.symm r).1).1 (congrArg Prod.fst hp)
      let h2 :=
        (congrArg
          (fun j => (B (finProdFinEquiv.symm r).1 j).entry
            (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c₁).2)
          hj.symm).trans (congrArg Prod.snd hp)
      let hv : (finProdFinEquiv.symm c₁).2 = (finProdFinEquiv.symm c₂).2 :=
        ((B (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c₂).1).row_bijective
          (finProdFinEquiv.symm r).2).1 h2
      finProdFinEquiv.symm.injective (Prod.ext hj hv))
    (fun c r₁ r₂ heq =>
      let hp := finProdFinEquiv.injective heq
      let hi : (finProdFinEquiv.symm r₁).1 = (finProdFinEquiv.symm r₂).1 :=
        (A.col_bijective (finProdFinEquiv.symm c).1).1 (congrArg Prod.fst hp)
      let h2 :=
        (congrArg
          (fun i => (B i (finProdFinEquiv.symm c).1).entry
            (finProdFinEquiv.symm r₁).2 (finProdFinEquiv.symm c).2)
          hi.symm).trans (congrArg Prod.snd hp)
      let hu : (finProdFinEquiv.symm r₁).2 = (finProdFinEquiv.symm r₂).2 :=
        ((B (finProdFinEquiv.symm r₂).1 (finProdFinEquiv.symm c).1).col_bijective
          (finProdFinEquiv.symm c).2).1 h2
      finProdFinEquiv.symm.injective (Prod.ext hi hu))

/-- The reduced non-group Latin square of order 5 (`LS5nongrp`, bachelor square with `T = 3`). -/
def n5NonGroup : LatinSquare 5 :=
  let tbl : Fin 5 → Fin 5 → Fin 5 := fun r c =>
    match r.val, c.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4
    | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 0 | 1, 3 => 4 | 1, 4 => 2
    | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 3
    | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 4 | 3, 3 => 1 | 3, 4 => 0
    | _, 0 => 4 | _, 1 => 0 | _, 2 => 3 | _, 3 => 2 | _, _ => 1
  LatinSquare.ofInjective tbl
    (fun r c₁ c₂ h =>
      (of_decide_eq_true (p := ∀ r c₁ c₂ : Fin 5, tbl r c₁ = tbl r c₂ → c₁ = c₂) rfl) r c₁ c₂ h)
    (fun c r₁ r₂ h =>
      (of_decide_eq_true (p := ∀ c r₁ r₂ : Fin 5, tbl r₁ c = tbl r₂ c → r₁ = r₂) rfl) c r₁ r₂ h)

/-- The `3 × 3` array of order-5 constituent blocks (`blocks_15`: three `cyclicSquare 5` blocks and six `n5NonGroup` blocks; bachelor cells occur in the order-5 `n5NonGroup` squares when considered on their own) defining the `15 × 15` heterogeneous block extension `hetero15Witness`. -/
def hetero15Blocks : Fin 3 → Fin 3 → LatinSquare 5
  | ⟨0, _⟩, ⟨1, _⟩ => cyclicSquare 5
  | ⟨1, _⟩, ⟨0, _⟩ => cyclicSquare 5
  | ⟨2, _⟩, ⟨2, _⟩ => cyclicSquare 5
  | _, _ => n5NonGroup

def hetero15Witness : LatinSquare 15 :=
  heteroExt (cyclicSquare 3) hetero15Blocks

/-! ## Intercalate Turn Law, Vandermonde Identity, Translation Reduction, & Exact Z_5 / Z_7 Radii -/

/-- A $2 \times 2$ Latin subsquare (intercalate) inside `L`. -/
structure Intercalate {n : ℕ} (L : LatinSquare n) where
  r1 : Fin n
  r2 : Fin n
  c1 : Fin n
  c2 : Fin n
  hr : r1 ≠ r2
  hc : c1 ≠ c2
  hdiag : L.entry r1 c1 = L.entry r2 c2
  hanti : L.entry r1 c2 = L.entry r2 c1

/-- Switch (turn) the $2 \times 2$ intercalate `I` in `L`, exchanging its two symbols on
`{r1, r2} × {c1, c2}`. -/
def turnIntercalate {n : ℕ} (L : LatinSquare n) (I : Intercalate L) : LatinSquare n :=
  let s1 := L.entry I.r1 I.c1
  let s2 := L.entry I.r1 I.c2
  let f : Fin n → Fin n → Fin n := fun r c =>
    if (r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2) then s2
    else if (r = I.r1 ∧ c = I.c2) ∨ (r = I.r2 ∧ c = I.c1) then s1
    else L.entry r c
  LatinSquare.ofInjective f
    (fun r c₁ c₂ heq =>
      if hr1 : r = I.r1 then
        let hsw : ∀ c : Fin n, f r c = Equiv.swap s1 s2 (L.entry r c) := fun c =>
          if hc1 : c = I.c1 then
            let hyes1 : (r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2) := Or.inl ⟨hr1, hc1⟩
            (if_pos hyes1).trans
              ((congrArg (Equiv.swap s1 s2) (congr (congrArg L.entry hr1) hc1)).trans
                (Equiv.swap_apply_left s1 s2)).symm
          else if hc2 : c = I.c2 then
            let hnot1 : ¬ ((r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2)) :=
              fun h => h.elim (fun a => hc1 a.2) (fun b => I.hr (hr1.symm.trans b.1))
            let hyes2 : (r = I.r1 ∧ c = I.c2) ∨ (r = I.r2 ∧ c = I.c1) := Or.inl ⟨hr1, hc2⟩
            ((if_neg hnot1).trans (if_pos hyes2)).trans
              ((congrArg (Equiv.swap s1 s2) (congr (congrArg L.entry hr1) hc2)).trans
                (Equiv.swap_apply_right s1 s2)).symm
          else
            let hnot1 : ¬ ((r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2)) :=
              fun h => h.elim (fun a => hc1 a.2) (fun b => I.hr (hr1.symm.trans b.1))
            let hnot2 : ¬ ((r = I.r1 ∧ c = I.c2) ∨ (r = I.r2 ∧ c = I.c1)) :=
              fun h => h.elim (fun a => hc2 a.2) (fun b => I.hr (hr1.symm.trans b.1))
            let hne1 : L.entry r c ≠ s1 :=
              fun h => hc1 ((L.row_bijective I.r1).1 ((congrArg (fun x => L.entry x c) hr1.symm).trans h))
            let hne2 : L.entry r c ≠ s2 :=
              fun h => hc2 ((L.row_bijective I.r1).1 ((congrArg (fun x => L.entry x c) hr1.symm).trans h))
            ((if_neg hnot1).trans (if_neg hnot2)).trans
              (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
        (L.row_bijective r).1 ((Equiv.swap s1 s2).injective ((hsw c₁).symm.trans (heq.trans (hsw c₂))))
      else if hr2 : r = I.r2 then
        let hsw : ∀ c : Fin n, f r c = Equiv.swap s1 s2 (L.entry r c) := fun c =>
          if hc2 : c = I.c2 then
            let hyes1 : (r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2) := Or.inr ⟨hr2, hc2⟩
            (if_pos hyes1).trans
              ((congrArg (Equiv.swap s1 s2) ((congr (congrArg L.entry hr2) hc2).trans I.hdiag.symm)).trans
                (Equiv.swap_apply_left s1 s2)).symm
          else if hc1 : c = I.c1 then
            let hnot1 : ¬ ((r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2)) :=
              fun h => h.elim (fun a => hr1 a.1) (fun b => hc2 b.2)
            let hyes2 : (r = I.r1 ∧ c = I.c2) ∨ (r = I.r2 ∧ c = I.c1) := Or.inr ⟨hr2, hc1⟩
            ((if_neg hnot1).trans (if_pos hyes2)).trans
              ((congrArg (Equiv.swap s1 s2) ((congr (congrArg L.entry hr2) hc1).trans I.hanti.symm)).trans
                (Equiv.swap_apply_right s1 s2)).symm
          else
            let hnot1 : ¬ ((r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2)) :=
              fun h => h.elim (fun a => hr1 a.1) (fun b => hc2 b.2)
            let hnot2 : ¬ ((r = I.r1 ∧ c = I.c2) ∨ (r = I.r2 ∧ c = I.c1)) :=
              fun h => h.elim (fun a => hr1 a.1) (fun b => hc1 b.2)
            let hne1 : L.entry r c ≠ s1 := fun h =>
              hc2 ((L.row_bijective I.r2).1 (((congrArg (fun x => L.entry x c) hr2.symm).trans h).trans I.hdiag))
            let hne2 : L.entry r c ≠ s2 := fun h =>
              hc1 ((L.row_bijective I.r2).1 (((congrArg (fun x => L.entry x c) hr2.symm).trans h).trans I.hanti))
            ((if_neg hnot1).trans (if_neg hnot2)).trans
              (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
        (L.row_bijective r).1 ((Equiv.swap s1 s2).injective ((hsw c₁).symm.trans (heq.trans (hsw c₂))))
      else
        let hf : ∀ c : Fin n, f r c = L.entry r c := fun c =>
          let hnot1 : ¬ ((r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2)) :=
            fun h => h.elim (fun a => hr1 a.1) (fun b => hr2 b.1)
          let hnot2 : ¬ ((r = I.r1 ∧ c = I.c2) ∨ (r = I.r2 ∧ c = I.c1)) :=
            fun h => h.elim (fun a => hr1 a.1) (fun b => hr2 b.1)
          (if_neg hnot1).trans (if_neg hnot2)
        (L.row_bijective r).1 ((hf c₁).symm.trans (heq.trans (hf c₂))))
    (fun c r₁ r₂ heq =>
      if hc1 : c = I.c1 then
        let hsw : ∀ r : Fin n, f r c = Equiv.swap s1 s2 (L.entry r c) := fun r =>
          if hr1 : r = I.r1 then
            let hyes1 : (r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2) := Or.inl ⟨hr1, hc1⟩
            (if_pos hyes1).trans
              ((congrArg (Equiv.swap s1 s2) (congr (congrArg L.entry hr1) hc1)).trans
                (Equiv.swap_apply_left s1 s2)).symm
          else if hr2 : r = I.r2 then
            let hnot1 : ¬ ((r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2)) :=
              fun h => h.elim (fun a => hr1 a.1) (fun b => I.hc (hc1.symm.trans b.2))
            let hyes2 : (r = I.r1 ∧ c = I.c2) ∨ (r = I.r2 ∧ c = I.c1) := Or.inr ⟨hr2, hc1⟩
            ((if_neg hnot1).trans (if_pos hyes2)).trans
              ((congrArg (Equiv.swap s1 s2) ((congr (congrArg L.entry hr2) hc1).trans I.hanti.symm)).trans
                (Equiv.swap_apply_right s1 s2)).symm
          else
            let hnot1 : ¬ ((r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2)) :=
              fun h => h.elim (fun a => hr1 a.1) (fun b => hr2 b.1)
            let hnot2 : ¬ ((r = I.r1 ∧ c = I.c2) ∨ (r = I.r2 ∧ c = I.c1)) :=
              fun h => h.elim (fun a => hr1 a.1) (fun b => hr2 b.1)
            let hne1 : L.entry r c ≠ s1 :=
              fun h => hr1 ((L.col_bijective I.c1).1 ((congrArg (L.entry r) hc1.symm).trans h))
            let hne2 : L.entry r c ≠ s2 := fun h =>
              hr2 ((L.col_bijective I.c1).1 (((congrArg (L.entry r) hc1.symm).trans h).trans I.hanti))
            ((if_neg hnot1).trans (if_neg hnot2)).trans
              (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
        (L.col_bijective c).1 ((Equiv.swap s1 s2).injective ((hsw r₁).symm.trans (heq.trans (hsw r₂))))
      else if hc2 : c = I.c2 then
        let hsw : ∀ r : Fin n, f r c = Equiv.swap s1 s2 (L.entry r c) := fun r =>
          if hr2 : r = I.r2 then
            let hyes1 : (r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2) := Or.inr ⟨hr2, hc2⟩
            (if_pos hyes1).trans
              ((congrArg (Equiv.swap s1 s2) ((congr (congrArg L.entry hr2) hc2).trans I.hdiag.symm)).trans
                (Equiv.swap_apply_left s1 s2)).symm
          else if hr1 : r = I.r1 then
            let hnot1 : ¬ ((r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2)) :=
              fun h => h.elim (fun a => hc1 a.2) (fun b => hr2 b.1)
            let hyes2 : (r = I.r1 ∧ c = I.c2) ∨ (r = I.r2 ∧ c = I.c1) := Or.inl ⟨hr1, hc2⟩
            ((if_neg hnot1).trans (if_pos hyes2)).trans
              ((congrArg (Equiv.swap s1 s2) (congr (congrArg L.entry hr1) hc2)).trans
                (Equiv.swap_apply_right s1 s2)).symm
          else
            let hnot1 : ¬ ((r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2)) :=
              fun h => h.elim (fun a => hr1 a.1) (fun b => hr2 b.1)
            let hnot2 : ¬ ((r = I.r1 ∧ c = I.c2) ∨ (r = I.r2 ∧ c = I.c1)) :=
              fun h => h.elim (fun a => hr1 a.1) (fun b => hr2 b.1)
            let hne1 : L.entry r c ≠ s1 := fun h =>
              hr2 ((L.col_bijective I.c2).1 (((congrArg (L.entry r) hc2.symm).trans h).trans I.hdiag))
            let hne2 : L.entry r c ≠ s2 :=
              fun h => hr1 ((L.col_bijective I.c2).1 ((congrArg (L.entry r) hc2.symm).trans h))
            ((if_neg hnot1).trans (if_neg hnot2)).trans
              (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
        (L.col_bijective c).1 ((Equiv.swap s1 s2).injective ((hsw r₁).symm.trans (heq.trans (hsw r₂))))
      else
        let hf : ∀ r : Fin n, f r c = L.entry r c := fun r =>
          let hnot1 : ¬ ((r = I.r1 ∧ c = I.c1) ∨ (r = I.r2 ∧ c = I.c2)) :=
            fun h => h.elim (fun a => hc1 a.2) (fun b => hc2 b.2)
          let hnot2 : ¬ ((r = I.r1 ∧ c = I.c2) ∨ (r = I.r2 ∧ c = I.c1)) :=
            fun h => h.elim (fun a => hc2 a.2) (fun b => hc1 b.2)
          (if_neg hnot1).trans (if_neg hnot2)
        (L.col_bijective c).1 ((hf r₁).symm.trans (heq.trans (hf r₂))))

/-- The switched intercalate in `turnIntercalate L I`. -/
def Intercalate.switched {n : ℕ} {L : LatinSquare n} (I : Intercalate L) :
    Intercalate (turnIntercalate L I) where
  r1 := I.r1
  r2 := I.r2
  c1 := I.c1
  c2 := I.c2
  hr := I.hr
  hc := I.hc
  hdiag :=
    let h1 : (I.r1 = I.r1 ∧ I.c1 = I.c1) ∨ (I.r1 = I.r2 ∧ I.c1 = I.c2) := Or.inl ⟨rfl, rfl⟩
    let h2 : (I.r2 = I.r1 ∧ I.c2 = I.c1) ∨ (I.r2 = I.r2 ∧ I.c2 = I.c2) := Or.inr ⟨rfl, rfl⟩
    (if_pos h1).trans (if_pos h2).symm
  hanti :=
    let h12 : ¬ ((I.r1 = I.r1 ∧ I.c2 = I.c1) ∨ (I.r1 = I.r2 ∧ I.c2 = I.c2)) :=
      fun h => h.elim (fun a => I.hc a.2.symm) (fun b => I.hr b.1)
    let h12b : (I.r1 = I.r1 ∧ I.c2 = I.c2) ∨ (I.r1 = I.r2 ∧ I.c2 = I.c1) := Or.inl ⟨rfl, rfl⟩
    let h21 : ¬ ((I.r2 = I.r1 ∧ I.c1 = I.c1) ∨ (I.r2 = I.r2 ∧ I.c1 = I.c2)) :=
      fun h => h.elim (fun a => I.hr a.1.symm) (fun b => I.hc b.2)
    let h21b : (I.r2 = I.r1 ∧ I.c1 = I.c2) ∨ (I.r2 = I.r2 ∧ I.c1 = I.c1) := Or.inr ⟨rfl, rfl⟩
    ((if_neg h12).trans (if_pos h12b)).trans
      ((if_neg h21).trans (if_pos h21b)).symm

/-- Number of cells of intercalate `I` used by permutation `σ` (in `{0, 1, 2}`). -/
def intercalateHitCount {n : ℕ} {L : LatinSquare n} (I : Intercalate L)
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  (if σ I.r1 = I.c1 ∨ σ I.r1 = I.c2 then 1 else 0) +
  (if σ I.r2 = I.c1 ∨ σ I.r2 = I.c2 then 1 else 0)

/-- Transversals of `L` using `0` cells of intercalate `I`. -/
def k0Transversals {n : ℕ} (L : LatinSquare n) (I : Intercalate L) :
    Finset (Equiv.Perm (Fin n)) :=
  (transversalFinset L).filter (fun σ => intercalateHitCount I σ = 0)

/-- Transversals of `L` using `1` cell of intercalate `I`. -/
def k1Transversals {n : ℕ} (L : LatinSquare n) (I : Intercalate L) :
    Finset (Equiv.Perm (Fin n)) :=
  (transversalFinset L).filter (fun σ => intercalateHitCount I σ = 1)

/-- Number of unordered $2 \times 2$ intercalates `{(r₁, r₂), (c₁, c₂)}` (`r₁ < r₂`, `c₁ < c₂`). -/
def intercalateCount {n : ℕ} (L : LatinSquare n) : ℕ :=
  ((Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter (fun q =>
    q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧
    L.entry q.1.1 q.2.1 = L.entry q.1.2 q.2.2 ∧
    L.entry q.1.1 q.2.2 = L.entry q.1.2 q.2.1)).card

/-- Symbol-permutation sign of `σ` if `σ` is a transversal of `L`, else `0`. -/
noncomputable def symSign {n : ℕ} (L : LatinSquare n) (σ : Equiv.Perm (Fin n)) : ℤ :=
  if h : IsTransversal L σ then (Equiv.Perm.sign h.symPerm : ℤ) else 0

/-- Row–column signed transversal sum $S_{rc}(L) = \sum_{\sigma \in \mathcal{T}(L)} \operatorname{sgn}(\sigma)$. -/
def signedSumRC {n : ℕ} (L : LatinSquare n) : ℤ :=
  ∑ σ ∈ transversalFinset L, (Equiv.Perm.sign σ : ℤ)

/-- Row–symbol signed transversal sum $S_{rs}(L) = \sum_{\sigma \in \mathcal{T}(L)} \operatorname{sgn}(\tau_\sigma)$. -/
noncomputable def signedSumRS {n : ℕ} (L : LatinSquare n) : ℤ :=
  ∑ σ ∈ transversalFinset L, symSign L σ

/-- Column–symbol signed transversal sum $S_{cs}(L) = \sum_{\sigma \in \mathcal{T}(L)} \operatorname{sgn}(\sigma)\operatorname{sgn}(\tau_\sigma)$. -/
noncomputable def signedSumCS {n : ℕ} (L : LatinSquare n) : ℤ :=
  ∑ σ ∈ transversalFinset L, (Equiv.Perm.sign σ : ℤ) * symSign L σ

/-- Cell-pinned column–symbol cofactor sum $S_{cs}^{(r_0, c_0)}(L)$ over transversals hitting `(r₀, c₀)`. -/
noncomputable def cofactorCS {n : ℕ} (L : LatinSquare n) (r₀ c₀ : Fin n) : ℤ :=
  ∑ σ ∈ (transversalFinset L).filter (fun σ => σ r₀ = c₀),
    (Equiv.Perm.sign σ : ℤ) * symSign L σ

/-- Vandermonde integer product $V_n = \prod_{0 \le i < j < n} (j - i)$. -/
def vandermonde (n : ℕ) : ℤ :=
  ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    ((p.2.val : ℤ) - (p.1.val : ℤ))

/-- Computable cyclic shift permutation `i ↦ (i + s) % n` on `Fin n`. -/
def cyclicShiftPerm (n : ℕ) (s : Fin n) : Equiv.Perm (Fin n) where
  toFun i := i + s
  invFun i := i - s
  left_inv := Nat.casesOn (motive := fun k => ∀ s i : Fin k, (i + s) - s = i) n
    (fun s => Fin.elim0 s)
    (fun m (s i : ZMod (m + 1)) => add_sub_cancel_right i s) s
  right_inv := Nat.casesOn (motive := fun k => ∀ s i : Fin k, (i - s) + s = i) n
    (fun s => Fin.elim0 s)
    (fun m (s i : ZMod (m + 1)) => sub_add_cancel i s) s

/-- The $\mathbb{Z}_n \times \mathbb{Z}_n$ translation isotopism mapping cell `(r₀, c₀)` to `(0, 0)`
while fixing $\mathbb{Z}_n$:
$\tilde{L}_{i,j} = (L_{(i + r_0) \bmod n,\; (j + c_0) \bmod n} - r_0 - c_0) \bmod n$. -/
def translateCyclic {n : ℕ} (L : LatinSquare n) (r₀ c₀ : Fin n) : LatinSquare n :=
  let shR := cyclicShiftPerm n r₀
  let shC := cyclicShiftPerm n c₀
  let shS := (cyclicShiftPerm n r₀).symm * (cyclicShiftPerm n c₀).symm
  LatinSquare.ofInjective (fun i j => shS (L.entry (shR i) (shC j)))
    (fun i _ _ h => shC.injective ((L.row_bijective (shR i)).1 (shS.injective h)))
    (fun j _ _ h => shR.injective ((L.col_bijective (shC j)).1 (shS.injective h)))

/-- Explicit reduced order-5 witness at Hamming distance `d = 8` from `Z_5` with
`cofactorCS L5_d8 0 0 = 0` (`5 ∣ S_cs^{(0,0)}`). -/
def L5_d8 : LatinSquare 5 :=
  let tbl : Fin 5 → Fin 5 → Fin 5 := fun r c =>
    match r.val, c.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 2
    | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 4 | 2, 3 => 0 | 2, 4 => 1
    | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 1 | 3, 3 => 2 | 3, 4 => 0
    | _, 0 => 4 | _, 1 => 2 | _, 2 => 0 | _, 3 => 1 | _, _ => 3
  LatinSquare.ofInjective tbl
    (fun r c₁ c₂ h =>
      (of_decide_eq_true (p := ∀ r c₁ c₂ : Fin 5, tbl r c₁ = tbl r c₂ → c₁ = c₂) rfl) r c₁ c₂ h)
    (fun c r₁ r₂ h =>
      (of_decide_eq_true (p := ∀ c r₁ r₂ : Fin 5, tbl r₁ c = tbl r₂ c → r₁ = r₂) rfl) c r₁ r₂ h)

/-- Explicit reduced order-7 distance-9 witness `L7_d9_red` (`T = 19`, `S_cs^{(0,0)} = -2`,
internal trade cell `(1, 1)` has `S_cs^{(1,1)} = 0`). -/
def L7_d9_red : LatinSquare 7 :=
  let tbl : Fin 7 → Fin 7 → Fin 7 := fun r c =>
    match r.val, c.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 6 | 1, 6 => 4
    | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 4 | 2, 3 => 5 | 2, 4 => 6 | 2, 5 => 0 | 2, 6 => 1
    | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 6 | 3, 4 => 0 | 3, 5 => 1 | 3, 6 => 2
    | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 0 | 4, 4 => 1 | 4, 5 => 2 | 4, 6 => 3
    | 5, 0 => 5 | 5, 1 => 6 | 5, 2 => 1 | 5, 3 => 4 | 5, 4 => 2 | 5, 5 => 3 | 5, 6 => 0
    | _, 0 => 6 | _, 1 => 2 | _, 2 => 0 | _, 3 => 1 | _, 4 => 3 | _, 5 => 4 | _, _ => 5
  let rinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 6 | 1, 5 => 4 | 1, _ => 5
    | 2, 0 => 5 | 2, 1 => 6 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 3 | 2, _ => 4
    | 3, 0 => 4 | 3, 1 => 5 | 3, 2 => 6 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2 | 3, _ => 3
    | 4, 0 => 3 | 4, 1 => 4 | 4, 2 => 5 | 4, 3 => 6 | 4, 4 => 0 | 4, 5 => 1 | 4, _ => 2
    | 5, 0 => 6 | 5, 1 => 2 | 5, 2 => 4 | 5, 3 => 5 | 5, 4 => 3 | 5, 5 => 0 | 5, _ => 1
    | _, 0 => 2 | _, 1 => 3 | _, 2 => 1 | _, 3 => 4 | _, 4 => 5 | _, 5 => 6 | _, _ => 0
  let cinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 6 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 4 | 1, _ => 5
    | 2, 0 => 6 | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 3 | 2, _ => 4
    | 3, 0 => 4 | 3, 1 => 6 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 5 | 3, 5 => 2 | 3, _ => 3
    | 4, 0 => 3 | 4, 1 => 4 | 4, 2 => 5 | 4, 3 => 6 | 4, 4 => 0 | 4, 5 => 1 | 4, _ => 2
    | 5, 0 => 2 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 5 | 5, 4 => 6 | 5, 5 => 0 | 5, _ => 1
    | _, 0 => 5 | _, 1 => 2 | _, 2 => 3 | _, 3 => 4 | _, 4 => 1 | _, 5 => 6 | _, _ => 0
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

/-- Explicit unreduced / on-trade order-7 witness `L7_d9_unred` at distance `d = 9`,
obtained by translating the internal trade cell `(1, 1)` of `L7_d9_red` to `(0, 0)`. -/
def L7_d9_unred : LatinSquare 7 :=
  translateCyclic L7_d9_red 1 1

/-- Explicit reduced / off-trade order-7 witness `L7_d10_red` at distance `d = 10`
(`T = 23`, `S_cs^{(0,0)} = 0`). -/
def L7_d10_red : LatinSquare 7 :=
  let tbl : Fin 7 → Fin 7 → Fin 7 := fun r c =>
    match r.val, c.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 6 | 1, 6 => 4
    | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 5 | 2, 4 => 6 | 2, 5 => 4 | 2, 6 => 1
    | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 6 | 3, 4 => 0 | 3, 5 => 1 | 3, 6 => 2
    | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 0 | 4, 4 => 1 | 4, 5 => 2 | 4, 6 => 3
    | 5, 0 => 5 | 5, 1 => 6 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 3 | 5, 6 => 0
    | _, 0 => 6 | _, 1 => 2 | _, 2 => 1 | _, 3 => 4 | _, 4 => 3 | _, 5 => 0 | _, _ => 5
  let rinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 6 | 1, 5 => 4 | 1, _ => 5
    | 2, 0 => 2 | 2, 1 => 6 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 5 | 2, 5 => 3 | 2, _ => 4
    | 3, 0 => 4 | 3, 1 => 5 | 3, 2 => 6 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2 | 3, _ => 3
    | 4, 0 => 3 | 4, 1 => 4 | 4, 2 => 5 | 4, 3 => 6 | 4, 4 => 0 | 4, 5 => 1 | 4, _ => 2
    | 5, 0 => 6 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 5 | 5, 4 => 2 | 5, 5 => 0 | 5, _ => 1
    | _, 0 => 5 | _, 1 => 2 | _, 2 => 1 | _, 3 => 4 | _, 4 => 3 | _, 5 => 6 | _, _ => 0
  let cinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 6 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 4 | 1, _ => 5
    | 2, 0 => 2 | 2, 1 => 6 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 5 | 2, 5 => 3 | 2, _ => 4
    | 3, 0 => 4 | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 6 | 3, 5 => 2 | 3, _ => 3
    | 4, 0 => 3 | 4, 1 => 4 | 4, 2 => 5 | 4, 3 => 6 | 4, 4 => 0 | 4, 5 => 1 | 4, _ => 2
    | 5, 0 => 6 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 5 | 5, 4 => 2 | 5, 5 => 0 | 5, _ => 1
    | _, 0 => 5 | _, 1 => 2 | _, 2 => 3 | _, 3 => 4 | _, 4 => 1 | _, 5 => 6 | _, _ => 0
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

/-! ## Best-Wanless 4-Point Identity, n = 7 Total Sign-Nullity Witnesses, Clique-LP Collapse, & Z_4 CG Upper Bounds and Exact Rank-2 Separation -/

/-- Quadrant count $t_{++}(L)$: transversals with $\operatorname{sgn}(\sigma) = +1$, $\operatorname{sgn}(\tau) = +1$. -/
noncomputable def tPP {n : ℕ} (L : LatinSquare n) : ℕ :=
  ((transversalFinset L).filter (fun σ => (Equiv.Perm.sign σ : ℤ) = 1 ∧ symSign L σ = 1)).card

/-- Quadrant count $t_{+-}(L)$: transversals with $\operatorname{sgn}(\sigma) = +1$, $\operatorname{sgn}(\tau) = -1$. -/
noncomputable def tPM {n : ℕ} (L : LatinSquare n) : ℕ :=
  ((transversalFinset L).filter (fun σ => (Equiv.Perm.sign σ : ℤ) = 1 ∧ symSign L σ = -1)).card

/-- Quadrant count $t_{-+}(L)$: transversals with $\operatorname{sgn}(\sigma) = -1$, $\operatorname{sgn}(\tau) = +1$. -/
noncomputable def tMP {n : ℕ} (L : LatinSquare n) : ℕ :=
  ((transversalFinset L).filter (fun σ => (Equiv.Perm.sign σ : ℤ) = -1 ∧ symSign L σ = 1)).card

/-- Quadrant count $t_{--}(L)$: transversals with $\operatorname{sgn}(\sigma) = -1$, $\operatorname{sgn}(\tau) = -1$. -/
noncomputable def tMM {n : ℕ} (L : LatinSquare n) : ℕ :=
  ((transversalFinset L).filter (fun σ => (Equiv.Perm.sign σ : ℤ) = -1 ∧ symSign L σ = -1)).card

/-- Apply an isotopism `(πr, πc, πs)` to a Latin square `L`: `entry r c = πs (L (πr r) (πc c))`. -/
def applyIsotopy {n : ℕ} (L : LatinSquare n) (πr πc πs : Equiv.Perm (Fin n)) : LatinSquare n :=
  LatinSquare.ofInjective (fun r c => πs (L.entry (πr r) (πc c)))
    (fun r _ _ h => πc.injective ((L.row_bijective (πr r)).1 (πs.injective h)))
    (fun c _ _ h => πr.injective ((L.col_bijective (πc c)).1 (πs.injective h)))

/-- Transpose conjugate of `L`: `(L.transpose).entry r c = L.entry c r`. -/
def LatinSquare.transpose {n : ℕ} (L : LatinSquare n) : LatinSquare n :=
  LatinSquare.ofInjective (fun r c => L.entry c r)
    (fun r => (L.col_bijective r).1)
    (fun c => (L.row_bijective c).1)

/-- Row–symbol conjugate of `L`: `L'(s, c) = r ↔ L(r, c) = s`. -/
noncomputable def LatinSquare.rowSymConj {n : ℕ} (L : LatinSquare n) : LatinSquare n :=
  LatinSquare.ofInjective (fun s c => (L.colEquiv c).symm s)
    (fun s c₁ c₂ heq =>
      (L.row_bijective ((L.colEquiv c₂).symm s)).1
        (((congrArg (fun r => L.entry r c₁) heq).symm.trans
            ((L.colEquiv c₁).apply_symm_apply s)).trans
          ((L.colEquiv c₂).apply_symm_apply s).symm))
    (fun c _ _ heq => (L.colEquiv c).symm.injective heq)

/-- Exact bachelor-cell count of `L`. -/
def bachelorCellCount {n : ℕ} (L : LatinSquare n) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => IsBachelorCell L p.1 p.2)).card

/-- Order-7 total sign-nullity main-class witness 1 (`T = 24`, non-bachelor, `15` intercalates,
`S_rc = S_rs = S_cs = 0`, `t = (6, 6, 6, 6)`). -/
def n7TotalNullWit24 : LatinSquare 7 :=
  let tbl : Fin 7 → Fin 7 → Fin 7 := fun r c =>
    match r.val, c.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6
    | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 5 | 1, 5 => 6 | 1, 6 => 0
    | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 5 | 2, 4 => 6 | 2, 5 => 3 | 2, 6 => 4
    | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 6 | 3, 3 => 2 | 3, 4 => 1 | 3, 5 => 0 | 3, 6 => 5
    | 4, 0 => 4 | 4, 1 => 6 | 4, 2 => 5 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 2 | 4, 6 => 3
    | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 0 | 5, 3 => 6 | 5, 4 => 2 | 5, 5 => 4 | 5, 6 => 1
    | _, 0 => 6 | _, 1 => 5 | _, 2 => 4 | _, 3 => 0 | _, 4 => 3 | _, 5 => 1 | _, _ => 2
  let rinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 6 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 4 | 1, _ => 5
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 5 | 2, 4 => 6 | 2, 5 => 3 | 2, _ => 4
    | 3, 0 => 5 | 3, 1 => 4 | 3, 2 => 3 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 6 | 3, _ => 2
    | 4, 0 => 4 | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 6 | 4, 4 => 0 | 4, 5 => 2 | 4, _ => 1
    | 5, 0 => 2 | 5, 1 => 6 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 5 | 5, 5 => 0 | 5, _ => 3
    | _, 0 => 3 | _, 1 => 5 | _, 2 => 6 | _, 3 => 4 | _, 4 => 2 | _, 5 => 1 | _, _ => 0
  let cinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 5 | 1, 4 => 3 | 1, 5 => 6 | 1, _ => 4
    | 2, 0 => 5 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 4 | 2, _ => 3
    | 3, 0 => 6 | 3, 1 => 4 | 3, 2 => 3 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2 | 3, _ => 5
    | 4, 0 => 4 | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 6 | 4, 4 => 0 | 4, 5 => 1 | 4, _ => 2
    | 5, 0 => 3 | 5, 1 => 6 | 5, 2 => 4 | 5, 3 => 2 | 5, 4 => 5 | 5, 5 => 0 | 5, _ => 1
    | _, 0 => 1 | _, 1 => 5 | _, 2 => 6 | _, 3 => 4 | _, 4 => 2 | _, 5 => 3 | _, _ => 0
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

/-- Order-7 total sign-nullity main-class witness 2 (`T = 16`, bachelor with `3` bachelor cells,
`16` intercalates, `S_rc = S_rs = S_cs = 0`, `t = (4, 4, 4, 4)`). -/
def n7TotalNullWit16 : LatinSquare 7 :=
  let tbl : Fin 7 → Fin 7 → Fin 7 := fun r c =>
    match r.val, c.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6
    | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 5 | 1, 5 => 6 | 1, 6 => 0
    | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 5 | 2, 4 => 6 | 2, 5 => 4 | 2, 6 => 3
    | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 4 | 3, 3 => 6 | 3, 4 => 2 | 3, 5 => 0 | 3, 6 => 1
    | 4, 0 => 4 | 4, 1 => 6 | 4, 2 => 0 | 4, 3 => 2 | 4, 4 => 3 | 4, 5 => 1 | 4, 6 => 5
    | 5, 0 => 5 | 5, 1 => 4 | 5, 2 => 6 | 5, 3 => 0 | 5, 4 => 1 | 5, 5 => 3 | 5, 6 => 2
    | _, 0 => 6 | _, 1 => 3 | _, 2 => 5 | _, 3 => 1 | _, 4 => 0 | _, 5 => 2 | _, _ => 4
  let rinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 6 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 4 | 1, _ => 5
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 6 | 2, 4 => 5 | 2, 5 => 3 | 2, _ => 4
    | 3, 0 => 5 | 3, 1 => 6 | 3, 2 => 4 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 1 | 3, _ => 3
    | 4, 0 => 2 | 4, 1 => 5 | 4, 2 => 3 | 4, 3 => 4 | 4, 4 => 0 | 4, 5 => 6 | 4, _ => 1
    | 5, 0 => 3 | 5, 1 => 4 | 5, 2 => 6 | 5, 3 => 5 | 5, 4 => 1 | 5, 5 => 0 | 5, _ => 2
    | _, 0 => 4 | _, 1 => 3 | _, 2 => 5 | _, 3 => 1 | _, 4 => 6 | _, 5 => 2 | _, _ => 0
  let cinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 6 | 1, 4 => 5 | 1, 5 => 3 | 1, _ => 4
    | 2, 0 => 4 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 3 | 2, 5 => 6 | 2, _ => 5
    | 3, 0 => 5 | 3, 1 => 6 | 3, 2 => 4 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2 | 3, _ => 3
    | 4, 0 => 6 | 4, 1 => 5 | 4, 2 => 3 | 4, 3 => 4 | 4, 4 => 0 | 4, 5 => 1 | 4, _ => 2
    | 5, 0 => 3 | 5, 1 => 4 | 5, 2 => 6 | 5, 3 => 5 | 5, 4 => 2 | 5, 5 => 0 | 5, _ => 1
    | _, 0 => 1 | _, 1 => 3 | _, 2 => 5 | _, 3 => 2 | _, 4 => 6 | _, 5 => 4 | _, _ => 0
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

/-- Klein four-group Cayley square $V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2$ (`T = 8`). -/
def kleinFourSquare : LatinSquare 4 :=
  let tbl : Fin 4 → Fin 4 → Fin 4 := fun r c =>
    match r.val, c.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
    | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
    | _, 0 => 3 | _, 1 => 2 | _, 2 => 1 | _, _ => 0
  LatinSquare.ofInjective tbl
    (fun r c₁ c₂ h =>
      (of_decide_eq_true (p := ∀ r c₁ c₂ : Fin 4, tbl r c₁ = tbl r c₂ → c₁ = c₂) rfl) r c₁ c₂ h)
    (fun c r₁ r₂ h =>
      (of_decide_eq_true (p := ∀ c r₁ r₂ : Fin 4, tbl r₁ c = tbl r₂ c → r₁ = r₂) rfl) c r₁ r₂ h)

/-- Wanless's order-7 minimum-transversal witness `LS7mu` (`T = 3`, `36` bachelor cells). -/
def n7LS7mu : LatinSquare 7 :=
  let tbl : Fin 7 → Fin 7 → Fin 7 := fun r c =>
    match r.val, c.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6
    | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 6 | 1, 5 => 3 | 1, 6 => 4
    | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 4 | 2, 4 => 3 | 2, 5 => 6 | 2, 6 => 5
    | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 4 | 3, 3 => 6 | 3, 4 => 1 | 3, 5 => 0 | 3, 6 => 2
    | 4, 0 => 4 | 4, 1 => 6 | 4, 2 => 3 | 4, 3 => 1 | 4, 4 => 5 | 4, 5 => 2 | 4, 6 => 0
    | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 6 | 5, 3 => 0 | 5, 4 => 2 | 5, 5 => 4 | 5, 6 => 1
    | _, 0 => 6 | _, 1 => 4 | _, 2 => 5 | _, 3 => 2 | _, 4 => 0 | _, 5 => 1 | _, _ => 3
  let rinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 5 | 1, 4 => 6 | 1, 5 => 3 | 1, _ => 4
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 4 | 2, 4 => 3 | 2, 5 => 6 | 2, _ => 5
    | 3, 0 => 5 | 3, 1 => 4 | 3, 2 => 6 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 1 | 3, _ => 3
    | 4, 0 => 6 | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 4 | 4, _ => 1
    | 5, 0 => 3 | 5, 1 => 6 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 5 | 5, 5 => 0 | 5, _ => 2
    | _, 0 => 4 | _, 1 => 5 | _, 2 => 3 | _, 3 => 6 | _, 4 => 1 | _, 5 => 2 | _, _ => 0
  let cinv : Fin 7 → Fin 7 → Fin 7 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, _ => 6
    | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 5 | 1, 4 => 6 | 1, 5 => 3 | 1, _ => 4
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 4 | 2, 4 => 3 | 2, 5 => 6 | 2, _ => 5
    | 3, 0 => 5 | 3, 1 => 4 | 3, 2 => 6 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 1 | 3, _ => 3
    | 4, 0 => 6 | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 4 | 4, _ => 1
    | 5, 0 => 3 | 5, 1 => 6 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 5 | 5, 5 => 0 | 5, _ => 2
    | _, 0 => 4 | _, 1 => 5 | _, 2 => 3 | _, 3 => 6 | _, 4 => 1 | _, 5 => 2 | _, _ => 0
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

/-- Intercalate `{1, 2} × {3, 6}` inside `n7LS7mu`. -/
def n7LS7muIntercalate1 : Intercalate n7LS7mu where
  r1 := 1
  r2 := 2
  c1 := 3
  c2 := 6
  hr := of_decide_eq_true (p := (1 : Fin 7) ≠ 2) rfl
  hc := of_decide_eq_true (p := (3 : Fin 7) ≠ 6) rfl
  hdiag := of_decide_eq_true (p := n7LS7mu.entry 1 3 = n7LS7mu.entry 2 6) rfl
  hanti := of_decide_eq_true (p := n7LS7mu.entry 1 6 = n7LS7mu.entry 2 3) rfl

/-- First intercalate turn of `n7LS7mu` (`T = 21`). -/
def n7Flip1 : LatinSquare 7 := turnIntercalate n7LS7mu n7LS7muIntercalate1

/-- Intercalate `{3, 4} × {5, 6}` inside `n7Flip1`. -/
def n7Flip1Intercalate2 : Intercalate n7Flip1 where
  r1 := 3
  r2 := 4
  c1 := 5
  c2 := 6
  hr := of_decide_eq_true (p := (3 : Fin 7) ≠ 4) rfl
  hc := of_decide_eq_true (p := (5 : Fin 7) ≠ 6) rfl
  hdiag := of_decide_eq_true (p := n7Flip1.entry 3 5 = n7Flip1.entry 4 6) rfl
  hanti := of_decide_eq_true (p := n7Flip1.entry 3 6 = n7Flip1.entry 4 5) rfl

/-- Second intercalate turn (`T = 30`, positive even `T` at odd order `n = 7`, refuting
the naive odd-order parity strengthening of Ryser's conjecture). -/
def n7EvenPos : LatinSquare 7 := turnIntercalate n7Flip1 n7Flip1Intercalate2

/-- Two cells conflict in `L` if they share a row, a column, or a symbol. -/
def Conflicts {n : ℕ} (L : LatinSquare n) (p q : Fin n × Fin n) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ L.entry p.1 p.2 = L.entry q.1 q.2

instance instDecidableConflicts {n : ℕ} (L : LatinSquare n) (p q : Fin n × Fin n) :
    Decidable (Conflicts L p q) :=
  inferInstanceAs (Decidable (p.1 = q.1 ∨ p.2 = q.2 ∨ L.entry p.1 p.2 = L.entry q.1 q.2))

/-- `Q` is a clique in the conflict graph $G_{\mathrm{conflict}}(L)$. -/
def IsConflictClique {n : ℕ} (L : LatinSquare n) (Q : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, Conflicts L p q

/-- `Q` is contained in a single line (one row, one column, or one symbol class). -/
def IsLineSubset {n : ℕ} (L : LatinSquare n) (Q : Finset (Fin n × Fin n)) : Prop :=
  (∃ r : Fin n, ∀ p ∈ Q, p.1 = r) ∨
  (∃ c : Fin n, ∀ p ∈ Q, p.2 = c) ∨
  (∃ s : Fin n, ∀ p ∈ Q, L.entry p.1 p.2 = s)

/-- The line-relaxation transversal polytope $P_{\mathrm{line}}(L)$. -/
def InPLine {n : ℕ} (L : LatinSquare n) (x : Fin n × Fin n → ℚ) : Prop :=
  (∀ p, 0 ≤ x p) ∧
  (∀ r : Fin n, ∑ c : Fin n, x (r, c) ≤ 1) ∧
  (∀ c : Fin n, ∑ r : Fin n, x (r, c) ≤ 1) ∧
  (∀ s : Fin n, ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => L.entry p.1 p.2 = s), x p ≤ 1)

/-- The conflict-clique transversal polytope $P_{\mathrm{clique}}(L)$. -/
def InPClique {n : ℕ} (L : LatinSquare n) (x : Fin n × Fin n → ℚ) : Prop :=
  (∀ p, 0 ≤ x p) ∧
  (∀ Q : Finset (Fin n × Fin n), IsConflictClique L Q → ∑ p ∈ Q, x p ≤ 1)

/-- A rational vector `x` is integer-valued if every coordinate is an integer. -/
def IsIntegerPoint {E : Type*} (x : E → ℚ) : Prop :=
  ∀ e, ∃ k : ℤ, x e = (k : ℚ)

/-- The exact Chvátal–Gomory rank-1 closure $P^{(1)}$ (`CG_1(P)`). -/
def InCG1 {E : Type*} [Fintype E] (P : (E → ℚ) → Prop) (x : E → ℚ) : Prop :=
  P x ∧ ∀ (a : E → ℤ) (b : ℚ),
    (∀ y, P y → ∑ e, (a e : ℚ) * y e ≤ b) →
    ∑ e, (a e : ℚ) * x e ≤ (⌊b⌋ : ℚ)

/-- The exact Chvátal–Gomory rank-2 closure $P^{(2)} = (P^{(1)})^{(1)}$. -/
def InCG2 {E : Type*} [Fintype E] (P : (E → ℚ) → Prop) (x : E → ℚ) : Prop :=
  InCG1 (InCG1 P) x

/-- The minimum 9-cell $(0, 1)$-cutting support $S_9$ on $\mathbb{Z}_4$. -/
def z4S9 : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0), (3, 0), (3, 3)}

/-- Half-integral point in $P_{\mathrm{line}}(\mathbb{Z}_4)$ achieving $\sum_{S_9} x = 3$. -/
def z4HalfWitness : Fin 4 × Fin 4 → ℚ := fun p =>
  if p ∈ ({(0, 1), (0, 3), (1, 0), (1, 1), (3, 0), (3, 3)} : Finset (Fin 4 × Fin 4)) then
    (1 : ℚ) / 2
  else 0

/-- Explicit rational witness (`7/26` on the 6-cell support of `z4HalfWitness`,
`2/13` on `{(0,0), (0,2), (2,0)}`, and `0` elsewhere); proved in
`RyserTransversals/SignNullityAndCG1.lean` to lie in $\mathrm{CG}_1(P_{\mathrm{line}}(\mathbb{Z}_4))$
and attain $\sum_{S_9} x = \frac{27}{13} > 2$. -/
def z4S9CG1Witness : Fin 4 × Fin 4 → ℚ := fun p =>
  if p ∈ ({(0, 1), (0, 3), (1, 0), (1, 1), (3, 0), (3, 3)} : Finset (Fin 4 × Fin 4)) then
    (7 : ℚ) / 26
  else if p ∈ ({(0, 0), (0, 2), (2, 0)} : Finset (Fin 4 × Fin 4)) then
    (2 : ℚ) / 13
  else 0

/-- Direct $\{\frac{k}{4}\}$ rank-1 Chvátal–Gomory cut weights on $\mathbb{Z}_4$:
`0` on `{(0,0),(0,1),(1,0)}`, `2` on `(3,3)`, and `1` on the remaining `12` cells (total sum `14`). -/
def z4LineCG1Weight (p : Fin 4 × Fin 4) : ℤ :=
  if p ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 4 × Fin 4)) then 0
  else if p = (3, 3) then 2
  else 1

/-! ## Concrete Order-9 Few-Transversal Witness (`LS9fewtrans`, $T = 68$) -/

/-- Wanless's concrete order-9 few-transversal Latin square `LS9fewtrans` (exact count `T = 68`; class-wide order-9 minimality cited from McKay–McLeod–Wanless 2006, not proved in Lean). -/
def ls9FewTrans : LatinSquare 9 :=
  let tbl : Fin 9 → Fin 9 → Fin 9 := fun r c =>
    match r.val, c.val with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 5 | 0, 4 => 6 | 0, 5 => 7 | 0, 6 => 8 | 0, 7 => 4 | 0, _ => 3
    | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 4 | 1, 4 => 3 | 1, 5 => 8 | 1, 6 => 5 | 1, 7 => 6 | 1, _ => 7
    | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 3 | 2, 4 => 8 | 2, 5 => 4 | 2, 6 => 6 | 2, 7 => 7 | 2, _ => 5
    | 3, 0 => 8 | 3, 1 => 4 | 3, 2 => 3 | 3, 3 => 2 | 3, 4 => 1 | 3, 5 => 0 | 3, 6 => 7 | 3, 7 => 5 | 3, _ => 6
    | 4, 0 => 7 | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 1 | 4, 4 => 4 | 4, 5 => 6 | 4, 6 => 0 | 4, 7 => 8 | 4, _ => 2
    | 5, 0 => 3 | 5, 1 => 6 | 5, 2 => 8 | 5, 3 => 7 | 5, 4 => 2 | 5, 5 => 5 | 5, 6 => 4 | 5, 7 => 0 | 5, _ => 1
    | 6, 0 => 4 | 6, 1 => 7 | 6, 2 => 6 | 6, 3 => 8 | 6, 4 => 5 | 6, 5 => 1 | 6, 6 => 2 | 6, 7 => 3 | 6, _ => 0
    | 7, 0 => 5 | 7, 1 => 8 | 7, 2 => 7 | 7, 3 => 6 | 7, 4 => 0 | 7, 5 => 3 | 7, 6 => 1 | 7, 7 => 2 | 7, _ => 4
    | _, 0 => 6 | _, 1 => 5 | _, 2 => 4 | _, 3 => 0 | _, 4 => 7 | _, 5 => 2 | _, 6 => 3 | _, 7 => 1 | _, _ => 8
  let rinv : Fin 9 → Fin 9 → Fin 9 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 8 | 0, 4 => 7 | 0, 5 => 3 | 0, 6 => 4 | 0, 7 => 5 | 0, _ => 6
    | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 4 | 1, 4 => 3 | 1, 5 => 6 | 1, 6 => 7 | 1, 7 => 8 | 1, _ => 5
    | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 3 | 2, 4 => 5 | 2, 5 => 8 | 2, 6 => 6 | 2, 7 => 7 | 2, _ => 4
    | 3, 0 => 5 | 3, 1 => 4 | 3, 2 => 3 | 3, 3 => 2 | 3, 4 => 1 | 3, 5 => 7 | 3, 6 => 8 | 3, 7 => 6 | 3, _ => 0
    | 4, 0 => 6 | 4, 1 => 3 | 4, 2 => 8 | 4, 3 => 1 | 4, 4 => 4 | 4, 5 => 2 | 4, 6 => 5 | 4, 7 => 0 | 4, _ => 7
    | 5, 0 => 7 | 5, 1 => 8 | 5, 2 => 4 | 5, 3 => 0 | 5, 4 => 6 | 5, 5 => 5 | 5, 6 => 1 | 5, 7 => 3 | 5, _ => 2
    | 6, 0 => 8 | 6, 1 => 5 | 6, 2 => 6 | 6, 3 => 7 | 6, 4 => 0 | 6, 5 => 4 | 6, 6 => 2 | 6, 7 => 1 | 6, _ => 3
    | 7, 0 => 4 | 7, 1 => 6 | 7, 2 => 7 | 7, 3 => 5 | 7, 4 => 8 | 7, 5 => 0 | 7, 6 => 3 | 7, 7 => 2 | 7, _ => 1
    | _, 0 => 3 | _, 1 => 7 | _, 2 => 5 | _, 3 => 6 | _, 4 => 2 | _, 5 => 1 | _, 6 => 0 | _, 7 => 4 | _, _ => 8
  let cinv : Fin 9 → Fin 9 → Fin 9 := fun a b =>
    match a.val, b.val with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 5 | 0, 4 => 6 | 0, 5 => 7 | 0, 6 => 8 | 0, 7 => 4 | 0, _ => 3
    | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 4 | 1, 4 => 3 | 1, 5 => 8 | 1, 6 => 5 | 1, 7 => 6 | 1, _ => 7
    | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 3 | 2, 4 => 8 | 2, 5 => 4 | 2, 6 => 6 | 2, 7 => 7 | 2, _ => 5
    | 3, 0 => 8 | 3, 1 => 4 | 3, 2 => 3 | 3, 3 => 2 | 3, 4 => 1 | 3, 5 => 0 | 3, 6 => 7 | 3, 7 => 5 | 3, _ => 6
    | 4, 0 => 7 | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 1 | 4, 4 => 4 | 4, 5 => 6 | 4, 6 => 0 | 4, 7 => 8 | 4, _ => 2
    | 5, 0 => 3 | 5, 1 => 6 | 5, 2 => 8 | 5, 3 => 7 | 5, 4 => 2 | 5, 5 => 5 | 5, 6 => 4 | 5, 7 => 0 | 5, _ => 1
    | 6, 0 => 4 | 6, 1 => 7 | 6, 2 => 6 | 6, 3 => 8 | 6, 4 => 5 | 6, 5 => 1 | 6, 6 => 2 | 6, 7 => 3 | 6, _ => 0
    | 7, 0 => 5 | 7, 1 => 8 | 7, 2 => 7 | 7, 3 => 6 | 7, 4 => 0 | 7, 5 => 3 | 7, 6 => 1 | 7, 7 => 2 | 7, _ => 4
    | _, 0 => 6 | _, 1 => 5 | _, 2 => 4 | _, 3 => 0 | _, 4 => 7 | _, 5 => 2 | _, 6 => 3 | _, 7 => 1 | _, _ => 8
  let hrow : ∀ r c : Fin 9, rinv r (tbl r c) = c := fun r c =>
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
  let hcol : ∀ c r : Fin 9, cinv c (tbl r c) = r := fun c r =>
    match c with
    | ⟨0, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
    | ⟨1, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
    | ⟨2, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
    | ⟨3, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
    | ⟨4, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
    | ⟨5, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
    | ⟨6, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
    | ⟨7, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
    | ⟨8, _⟩ => match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
    | ⟨k + 9, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 9 k))
  LatinSquare.ofInjective tbl
    (fun r c₁ c₂ h => (hrow r c₁).symm.trans ((congrArg (rinv r) h).trans (hrow r c₂)))
    (fun c r₁ r₂ h => (hcol c r₁).symm.trans ((congrArg (cinv c) h).trans (hcol c r₂)))

end RyserTransversals
