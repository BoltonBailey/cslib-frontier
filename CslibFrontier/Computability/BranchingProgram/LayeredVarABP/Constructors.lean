/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.LayeredVarABP.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Fin

/-!
# Constructors, variable renaming, and width padding for `LayeredVarABP`

Provides variable renaming (`rename`), the width-`1` constructors (`zero`, `singleVar`, `monomial`),
and interior width padding (`padWidth`), with exact measure and evaluation laws.
-/

public section

namespace Cslib.BranchingPrograms.LayeredVarABP

universe u v w

variable {σ : Type u}

private theorem width_of_layerSize_eq_one (A : LayeredVarABP σ) (h : ∀ k, A.layerSize k = 1) :
    A.width = 1 :=
  Nat.le_antisymm ((width_le_iff _).mpr fun k => (h k).le) A.one_le_width

private theorem vertexCount_of_layerSize_eq_one (A : LayeredVarABP σ)
    (h : ∀ k, A.layerSize k = 1) : A.vertexCount = A.length + 1 := by
  simp only [vertexCount_eq, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

private theorem edgeCount_of_all_some (A : LayeredVarABP σ) (h : ∀ k, A.layerSize k = 1)
    (he : ∀ k u v, (A.edgeLabel k u v).isSome) : A.edgeCount = A.length := by
  simp only [edgeCount_eq, he, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h,
    smul_eq_mul, mul_one]

private theorem sum_fin_pad {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b)
    (f : Fin b → M) (hzero : ∀ x : Fin b, ¬ x.val < a → f x = 0) :
    (∑ x : Fin b, f x) = ∑ x : Fin a, f ⟨x.val, Nat.lt_of_lt_of_le x.isLt hab⟩ := by
  have hba : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  rw [Fintype.sum_equiv (finCongr hba) f (fun x => f (x.cast hba.symm)) fun _ => rfl,
    Fin.sum_univ_add]
  have h0 : (∑ y : Fin (b - a), f ((Fin.natAdd a y).cast hba.symm)) = 0 :=
    Finset.sum_eq_zero fun y _ => hzero _ (by
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega)
  rw [h0, add_zero]
  rfl

/-! ### Variable renaming -/

/-- Rename all edge variables along `f : σ → τ`, preserving the underlying layered graph. -/
@[expose]
def rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) : LayeredVarABP τ where
  length := A.length
  layerSize := A.layerSize
  sourceUnit := A.sourceUnit
  sinkUnit := A.sinkUnit
  edgeLabel k u v := (A.edgeLabel k u v).map f

@[simp]
theorem length_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).length = A.length := rfl

@[simp]
theorem layerSize_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).layerSize = A.layerSize := rfl

@[simp]
theorem edgeLabel_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) (k : Fin A.length)
    (u : Fin (A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin (A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) :
    (A.rename f).edgeLabel k u v = (A.edgeLabel k u v).map f := rfl

@[simp]
theorem width_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).width = A.width := by
  simp only [width_eq, rename]

@[simp]
theorem vertexCount_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).vertexCount = A.vertexCount := by
  simp only [vertexCount_eq, rename]

@[simp]
theorem edgeCount_rename {τ : Type w} (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).edgeCount = A.edgeCount := by
  simp only [edgeCount_eq, rename, Option.isSome_map]

@[simp]
theorem rename_id (A : LayeredVarABP σ) : A.rename id = A := by
  cases A
  simp only [rename, Option.map_id_fun, id_eq]

theorem rename_comp {τ : Type v} {υ : Type w} (g : τ → υ) (f : σ → τ) (A : LayeredVarABP σ) :
    (A.rename f).rename g = A.rename (g ∘ f) := by
  cases A
  simp only [rename, Option.map_map]

private theorem prefixVecAt_rename {τ : Type v} {S : Type w} [Semiring S] (f : σ → τ)
    (w : τ → S) (A : LayeredVarABP σ) :
    ∀ (j : ℕ) (hj : j ≤ A.length) (v : Fin (A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      (A.rename f).prefixVecAt w j hj v = A.prefixVecAt (w ∘ f) j hj v
  | 0, _, v => by
      have h0 := prefixVecAt_zero w (A.rename f) v
      rw [h0, prefixVecAt_zero]
  | j + 1, hj, v => by
      have hstep := prefixVecAt_succ w (A.rename f) (j := j) (hj := hj) v
      rw [hstep, prefixVecAt_succ]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [prefixVecAt_rename f w A j (Nat.le_of_succ_le hj) u]
      dsimp only [rename]
      cases A.edgeLabel ⟨j, hj⟩ u v <;>
        simp only [Option.map_none, Option.map_some, Option.elim, Function.comp_apply]

/-- Weighted evaluation of `A.rename f` at `w` equals evaluation of `A` at `w ∘ f`. -/
@[simp]
theorem evalAt_rename {τ : Type v} {S : Type w} [Semiring S] (f : σ → τ) (w : τ → S)
    (A : LayeredVarABP σ) :
    (A.rename f).evalAt w = A.evalAt (w ∘ f) := by
  rw [evalAt_eq_prefixVecAt, evalAt_eq_prefixVecAt]
  exact prefixVecAt_rename f w A A.length le_rfl A.sink

/-- Polynomial evaluation commutes with variable renaming `f : σ → τ`. -/
theorem eval_rename {R : Type v} [CommSemiring R] {τ : Type w} (f : σ → τ)
    (A : LayeredVarABP σ) :
    MvPolynomial.rename f (A.eval (R := R)) = (A.rename f).eval (R := R) := by
  rw [eval_eq_evalAt, eval_eq_evalAt, evalAt_rename]
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def,
    MvPolynomial.rename_X] using
    A.map_evalAt (MvPolynomial.rename f (R := R)).toRingHom (MvPolynomial.X (R := R))

/-! ### Constructors: `zero`, `singleVar`, and `monomial` -/

/-- Width-`1`, length-`L` edgeless layered ABP. Evaluates to `0` for `1 ≤ L` and to `1` for
`L = 0` (the unique empty path). -/
@[expose]
def zero (L : ℕ) : LayeredVarABP σ where
  length := L
  layerSize := fun _ => 1
  sourceUnit := rfl
  sinkUnit := rfl
  edgeLabel := fun _ _ _ => none

@[simp]
theorem length_zero (L : ℕ) : (zero L : LayeredVarABP σ).length = L := rfl

@[simp]
theorem layerSize_zero (L : ℕ) (k : Fin (L + 1)) :
    (zero L : LayeredVarABP σ).layerSize k = 1 := rfl

@[simp]
theorem edgeLabel_zero (L : ℕ) (k : Fin L) (u v : Fin 1) :
    (zero L : LayeredVarABP σ).edgeLabel k u v = none := rfl

@[simp]
theorem width_zero (L : ℕ) : (zero L : LayeredVarABP σ).width = 1 :=
  width_of_layerSize_eq_one (zero L) fun _ => rfl

@[simp]
theorem vertexCount_zero (L : ℕ) : (zero L : LayeredVarABP σ).vertexCount = L + 1 :=
  vertexCount_of_layerSize_eq_one (zero L) fun _ => rfl

@[simp]
theorem edgeCount_zero (L : ℕ) : (zero L : LayeredVarABP σ).edgeCount = 0 := by
  simp only [edgeCount_eq, zero, Option.isSome_none, Bool.false_eq_true, ite_false,
    Finset.sum_const_zero]

/-- For positive length `1 ≤ L`, `zero L` evaluates to `0` under every weight assignment. -/
theorem evalAt_zero {S : Type v} [Semiring S] (w : σ → S) {L : ℕ} (hL : 1 ≤ L) :
    (zero L : LayeredVarABP σ).evalAt w = 0 := by
  cases L with
  | zero => omega
  | succ L =>
      simp only [evalAt_eq_prefixVecAt, zero, prefixVecAt_succ, Option.elim, mul_zero,
        Finset.sum_const_zero]

/-- For positive length `1 ≤ L`, `zero L` computes the zero polynomial. -/
theorem eval_zero {R : Type v} [CommSemiring R] {L : ℕ} (hL : 1 ≤ L) :
    (zero L : LayeredVarABP σ).eval (R := R) = 0 := by
  rw [eval_eq_evalAt]
  exact evalAt_zero MvPolynomial.X hL

/-- Length-`1`, width-`1` layered ABP computing a single variable `x : σ`. -/
@[expose]
def singleVar (x : σ) : LayeredVarABP σ where
  length := 1
  layerSize := fun _ => 1
  sourceUnit := rfl
  sinkUnit := rfl
  edgeLabel := fun _ _ _ => some x

@[simp]
theorem length_singleVar (x : σ) : (singleVar x).length = 1 := rfl

@[simp]
theorem layerSize_singleVar (x : σ) (k : Fin 2) : (singleVar x).layerSize k = 1 := rfl

@[simp]
theorem edgeLabel_singleVar (x : σ) (k : Fin 1) (u v : Fin 1) :
    (singleVar x).edgeLabel k u v = some x := rfl

@[simp]
theorem width_singleVar (x : σ) : (singleVar x).width = 1 :=
  width_of_layerSize_eq_one (singleVar x) fun _ => rfl

@[simp]
theorem vertexCount_singleVar (x : σ) : (singleVar x).vertexCount = 2 :=
  vertexCount_of_layerSize_eq_one (singleVar x) fun _ => rfl

@[simp]
theorem edgeCount_singleVar (x : σ) : (singleVar x).edgeCount = 1 :=
  edgeCount_of_all_some (singleVar x) (fun _ => rfl) (fun _ _ _ => rfl)

@[simp]
theorem evalAt_singleVar {S : Type v} [Semiring S] (w : σ → S) (x : σ) :
    (singleVar x).evalAt w = w x := by
  simpa only [singleVar, Option.elim] using (singleVar x).evalAt_of_length_one w rfl

@[simp]
theorem eval_singleVar {R : Type v} [CommSemiring R] (x : σ) :
    (singleVar x).eval (R := R) = MvPolynomial.X x := by
  rw [eval_eq_evalAt]
  exact evalAt_singleVar MvPolynomial.X x

/-- Width-`1` layered ABP computing the product of the variables in `xs : List σ`. -/
@[expose]
def monomial (xs : List σ) : LayeredVarABP σ where
  length := xs.length
  layerSize := fun _ => 1
  sourceUnit := rfl
  sinkUnit := rfl
  edgeLabel := fun k _ _ => some xs[k]

@[simp]
theorem length_monomial (xs : List σ) : (monomial xs).length = xs.length := rfl

@[simp]
theorem layerSize_monomial (xs : List σ) (k : Fin (xs.length + 1)) :
    (monomial xs).layerSize k = 1 := rfl

@[simp]
theorem edgeLabel_monomial (xs : List σ) (k : Fin xs.length) (u v : Fin 1) :
    (monomial xs).edgeLabel k u v = some xs[k] := rfl

@[simp]
theorem width_monomial (xs : List σ) : (monomial xs).width = 1 :=
  width_of_layerSize_eq_one (monomial xs) fun _ => rfl

@[simp]
theorem vertexCount_monomial (xs : List σ) : (monomial xs).vertexCount = xs.length + 1 :=
  vertexCount_of_layerSize_eq_one (monomial xs) fun _ => rfl

@[simp]
theorem edgeCount_monomial (xs : List σ) : (monomial xs).edgeCount = xs.length :=
  edgeCount_of_all_some (monomial xs) (fun _ => rfl) (fun _ _ _ => rfl)

private theorem prefixVecAt_monomial {S : Type v} [Semiring S] (w : σ → S) (xs : List σ) :
    ∀ (j : ℕ) (hj : j ≤ (monomial xs).length)
      (v : Fin ((monomial xs).layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      (monomial xs).prefixVecAt w j hj v = ((xs.take j).map w).prod
  | 0, _, _ => by
      simp only [prefixVecAt_zero, List.take_zero, List.map_nil, List.prod_nil]
  | j + 1, hj, _ => by
      rw [prefixVecAt_succ]
      simp_rw [prefixVecAt_monomial w xs j (Nat.le_of_succ_le hj)]
      change (∑ _ : Fin 1, ((xs.take j).map w).prod * w xs[j]) = _
      rw [Finset.univ_unique, Finset.sum_singleton, List.take_add_one,
        List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
        List.map_singleton, List.prod_append, List.prod_singleton]

@[simp]
theorem evalAt_monomial {S : Type v} [Semiring S] (w : σ → S) (xs : List σ) :
    (monomial xs).evalAt w = (xs.map w).prod := by
  rw [evalAt_eq_prefixVecAt]
  exact (prefixVecAt_monomial w xs (monomial xs).length le_rfl (monomial xs).sink).trans (by
    simp only [length_monomial, List.take_length])

@[simp]
theorem eval_monomial {R : Type v} [CommSemiring R] (xs : List σ) :
    (monomial xs).eval (R := R) = (xs.map MvPolynomial.X).prod := by
  rw [eval_eq_evalAt]
  exact evalAt_monomial MvPolynomial.X xs

/-! ### Width padding (`padWidth`) -/

/-- Pad every interior layer of `A` to size `max (A.layerSize k) w` by adding isolated vertices,
leaving the source, sink, edges, and evaluation unchanged. -/
@[expose]
def padWidth (A : LayeredVarABP σ) (w : ℕ) : LayeredVarABP σ where
  length := A.length
  layerSize k := if k.val = 0 ∨ k.val = A.length then 1 else max (A.layerSize k) w
  sourceUnit := by simp only [true_or, ite_true]
  sinkUnit := by simp only [or_true, ite_true]
  edgeLabel k u v :=
    if hu : u.val < A.layerSize k.castSucc then
      if hv : v.val < A.layerSize k.succ then
        A.edgeLabel k ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else none
    else none

@[simp]
theorem length_padWidth (A : LayeredVarABP σ) (w : ℕ) : (A.padWidth w).length = A.length := rfl

theorem layerSize_padWidth_interior (A : LayeredVarABP σ) (w : ℕ) (k : Fin (A.length + 1))
    (h0 : k.val ≠ 0) (hL : k.val ≠ A.length) :
    (A.padWidth w).layerSize k = max (A.layerSize k) w := by
  simp only [padWidth, h0, hL, or_self, ite_false]

private theorem layerSize_le_padWidth (A : LayeredVarABP σ) (w : ℕ)
    (k : Fin (A.length + 1)) : A.layerSize k ≤ (A.padWidth w).layerSize k := by
  dsimp only [padWidth]
  split_ifs with h
  · rcases h with h0 | hL
    · rw [show k = ⟨0, Nat.zero_lt_succ A.length⟩ from Fin.ext h0, A.sourceUnit]
    · rw [show k = ⟨A.length, Nat.lt_succ_self A.length⟩ from Fin.ext hL, A.sinkUnit]
  · exact le_max_left _ _

/-- Width of `A.padWidth w` is at most `max A.width w`. -/
theorem width_padWidth_le (A : LayeredVarABP σ) (w : ℕ) :
    (A.padWidth w).width ≤ max A.width w := by
  refine (width_le_iff _).mpr fun k => ?_
  dsimp only [padWidth]
  split_ifs with h
  · exact A.one_le_width.trans (le_max_left _ _)
  · exact max_le_max (A.layerSize_le_width k) le_rfl

/-- For `2 ≤ A.length` and `A.width ≤ w`, `A.padWidth w` has width exactly `w`. -/
theorem width_padWidth_of_le (A : LayeredVarABP σ) {w : ℕ} (h2 : 2 ≤ A.length)
    (hw : A.width ≤ w) : (A.padWidth w).width = w := by
  apply Nat.le_antisymm
  · exact (A.width_padWidth_le w).trans (max_le hw le_rfl)
  · have h := (A.padWidth w).layerSize_le_width (⟨1, by omega⟩ : Fin (A.length + 1))
    rw [layerSize_padWidth_interior A w ⟨1, by omega⟩ (by simp) (by
      dsimp only
      omega)] at h
    exact (le_max_right _ _).trans h

private theorem edgeLabel_padWidth (A : LayeredVarABP σ) (w : ℕ)
    (k : Fin (A.padWidth w).length)
    (u : Fin ((A.padWidth w).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
    (v : Fin ((A.padWidth w).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) :
    (A.padWidth w).edgeLabel k u v =
      if hu : u.val < A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ then
        if hv : v.val < A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ then
          A.edgeLabel k ⟨u.val, hu⟩ ⟨v.val, hv⟩
        else none
      else none := rfl

/-- Width padding adds only isolated vertices and preserves `edgeCount`. -/
@[simp]
theorem edgeCount_padWidth (A : LayeredVarABP σ) (w : ℕ) :
    (A.padWidth w).edgeCount = A.edgeCount := by
  simp only [edgeCount_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : A.layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ ≤
      (A.padWidth w).layerSize ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ :=
    layerSize_le_padWidth A w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  rw [sum_fin_pad h1]
  · refine Finset.sum_congr rfl fun u _ => ?_
    have h2 : A.layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ ≤
        (A.padWidth w).layerSize ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ :=
      layerSize_le_padWidth A w ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    rw [sum_fin_pad h2]
    · exact Finset.sum_congr rfl fun v _ => by
        simp only [edgeLabel_padWidth, u.isLt, v.isLt, dite_true]
    · intro v hv
      simp only [edgeLabel_padWidth, u.isLt, hv, dite_true, dite_false, Option.isSome_none,
        Bool.false_eq_true, ite_false]
  · intro u hu
    exact Finset.sum_eq_zero fun v _ => by
      simp only [edgeLabel_padWidth, hu, dite_false, Option.isSome_none, Bool.false_eq_true,
        ite_false]

private theorem prefixVecAt_padWidth {S : Type v} [Semiring S] (f : σ → S)
    (A : LayeredVarABP σ) (w : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ A.length)
      (v : Fin ((A.padWidth w).layerSize ⟨j, Nat.lt_succ_of_le hj⟩)),
      (A.padWidth w).prefixVecAt f j hj v =
        if hv : v.val < A.layerSize ⟨j, Nat.lt_succ_of_le hj⟩ then
          A.prefixVecAt f j hj ⟨v.val, hv⟩
        else 0
  | 0, _, v => by
      have hv : v.val < A.layerSize ⟨0, Nat.zero_lt_succ A.length⟩ :=
        A.sourceUnit.symm ▸ Nat.lt_of_lt_of_eq v.isLt (A.padWidth w).sourceUnit
      have h0 := prefixVecAt_zero f (A.padWidth w) v
      rw [h0]
      simp only [hv, dite_true, prefixVecAt_zero]
  | j + 1, hj, v => by
      have hstep := prefixVecAt_succ f (A.padWidth w) (j := j) (hj := hj) v
      rw [hstep]
      split_ifs with hv
      · have hle : A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ ≤
            (A.padWidth w).layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ :=
          layerSize_le_padWidth A w ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩
        rw [sum_fin_pad hle, prefixVecAt_succ]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [prefixVecAt_padWidth f A w j (Nat.le_of_succ_le hj), edgeLabel_padWidth A w ⟨j, hj⟩]
          simp only [u.isLt, hv, dite_true]
          rfl
        · intro u hu
          rw [edgeLabel_padWidth A w ⟨j, hj⟩]
          simp only [hu, dite_false, Option.elim, mul_zero]
      · refine Finset.sum_eq_zero fun u _ => ?_
        rw [edgeLabel_padWidth A w ⟨j, hj⟩]
        by_cases hu : u.val < A.layerSize ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ <;>
          simp only [hu, hv, dite_true, dite_false, Option.elim, mul_zero]

/-- Width padding preserves `evalAt`. -/
@[simp]
theorem evalAt_padWidth {S : Type v} [Semiring S] (f : σ → S) (A : LayeredVarABP σ) (w : ℕ) :
    (A.padWidth w).evalAt f = A.evalAt f := by
  rw [evalAt_eq_prefixVecAt]
  exact (prefixVecAt_padWidth f A w A.length le_rfl (A.padWidth w).sink).trans <| by
    have hv : (A.padWidth w).sink.val < A.layerSize ⟨A.length, Nat.lt_succ_self A.length⟩ :=
      A.sinkUnit.symm ▸ Nat.zero_lt_one
    simp only [hv, dite_true, evalAt_eq_prefixVecAt, A.eq_sink]

/-- Width padding preserves `eval`. -/
@[simp]
theorem eval_padWidth {R : Type v} [CommSemiring R] (A : LayeredVarABP σ) (w : ℕ) :
    (A.padWidth w).eval (R := R) = A.eval (R := R) := by
  rw [eval_eq_evalAt, eval_eq_evalAt]
  exact evalAt_padWidth MvPolynomial.X A w

end Cslib.BranchingPrograms.LayeredVarABP
