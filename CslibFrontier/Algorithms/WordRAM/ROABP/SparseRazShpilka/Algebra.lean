/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Defs
import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
import Mathlib.Algebra.Field.ZMod

/-!
# Algebraic core for sparse-exponent ROABP identity testing and Boolean-cube applications

Proves the three algebraic foundations behind sparse-exponent Raz–Shpilka PIT and its Boolean-cube
reductions:

1. **Active-exponent linear independence (`linearIndependent_mul_X_pow_of_notMem`):** multiplying
   linearly independent polynomials supported away from a read-once variable `X j` by distinct
   powers `X j ^ e` preserves linear independence regardless of exponent magnitudes.
2. **Boolean-quotient reduction (`forall_boolEval_eq_zero_iff_roabpProd_boolReduce_eq_zero`,
   `ModSparseROABP.forall_evalBool_eq_zero_iff_boolReduce_toMvPolynomial_eq_zero`):** an ROABP
   vanishes on `{0, 1}^n` if and only if its multilinearized reduction modulo `X^2 - X` is
   identically zero as a formal polynomial.
3. **Exact hypercube `#SAT` sum contraction (`sum_boolCube_eval_roabpProd`):** summing an ROABP
   over `{0, 1}^n` contracts layer-by-layer to the product of entrywise `p(0) + p(1)` matrices
   scaled by `2 ^ (n - l.length)`.

## Main results

* `Cslib.Algorithms.WordRAM.ROABP.linearIndependent_mul_X_pow_of_notMem`
* `Cslib.Algorithms.WordRAM.ROABP.forall_boolEval_eq_zero_iff_roabpProd_boolReduce_eq_zero`
* `Cslib.Algorithms.WordRAM.ROABP.sum_boolCube_eval_roabpProd`
* `Cslib.Algorithms.WordRAM.ROABP.ModSparseROABP.WellFormed.boolReduce`
* `Cslib.Algorithms.WordRAM.ROABP.ModSparseROABP.evalBool` Boolean-quotient equivalence
  (`ModSparseROABP.forall_evalBool_eq_zero_iff_boolReduce_toMvPolynomial_eq_zero`)

## Implementation notes

* `boolReducePoly` and `boolReduceLayers` act uniformly over any commutative ring, while the
  functional vanishing equivalence and hypercube contraction are stated over an arbitrary field `F`
  (covering `ZMod 2` and `ℚ`).
* `ModSparseROABP.toMvPolynomial` is bridged to `Cslib.Circuits.Arithmetic.roabpProd` via
  `modSparseToLayers` and `modSparseVarOrder`, using `ModSparseROABP.WellFormed`'s named fields.
-/

public section

namespace Cslib.Algorithms.WordRAM.ROABP

open Cslib.Circuits.Arithmetic MvPolynomial

/-! ## Active-exponent linear independence -/

section ActiveExponentIndependence

variable {F : Type*} [Field F] {n : ℕ}

private theorem coeff_eq_zero_of_mem_supported_of_notMem {S : Set (Fin n)} {j : Fin n}
    (hj : j ∉ S) {f : MvPolynomial (Fin n) F} (hf : f ∈ supported F S) {μ : Fin n →₀ ℕ}
    (hμ : μ j ≠ 0) : f.coeff μ = 0 := by
  classical
  by_contra hne
  exact hj (mem_supported.1 hf (Finset.mem_coe.2 ((mem_vars_iff_mem_support j).2
    ⟨μ, mem_support_iff.2 hne, Finsupp.mem_support_iff.2 hμ⟩)))

/-- Shifted monomial coefficient extraction for a read-once factor `p * X j ^ e`: evaluating at
`μ + single j e₀` isolates `p.coeff μ` when `e = e₀` and vanishes otherwise. -/
private theorem coeff_mul_X_pow_add_single {S : Set (Fin n)} {j : Fin n} (hj : j ∉ S)
    {p : MvPolynomial (Fin n) F} (hp : p ∈ supported F S) {μ : Fin n →₀ ℕ} (hμj : μ j = 0)
    (e e₀ : ℕ) :
    (p * (X j : MvPolynomial (Fin n) F) ^ e).coeff (μ + Finsupp.single j e₀) =
      if e = e₀ then p.coeff μ else 0 := by
  classical
  have hμ'_j : (μ + Finsupp.single j e₀) j = e₀ := by
    simp [hμj]
  have hμ'_erase : (μ + Finsupp.single j e₀).erase j = μ := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp [hμj]
    · simp [Finsupp.erase_ne hij]
  have haeval : (X j : MvPolynomial (Fin n) F) ^ e =
      Polynomial.aeval (X j : MvPolynomial (Fin n) F) ((Polynomial.X : Polynomial F) ^ e) := by
    simp
  rw [mul_comm p, haeval, coeff_aeval_X_mul_of_mem_supported hj _ hp, hμ'_j, hμ'_erase,
    Polynomial.coeff_X_pow]
  by_cases h : e = e₀
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- Active-exponent linear independence across a read-once layer: multiplying linearly independent
polynomials supported away from variable `j` by distinct powers `X j ^ e` preserves linear
independence regardless of exponent magnitudes. -/
theorem linearIndependent_mul_X_pow_of_notMem {k : ℕ}
    {S : Set (Fin n)} {j : Fin n} (hj : j ∉ S)
    {p : Fin k → MvPolynomial (Fin n) F} (hp_supp : ∀ u, p u ∈ supported F S)
    (hp_ind : LinearIndependent F p) {exps : List ℕ} (hexps : exps.Nodup) :
    LinearIndependent F (fun q : Fin k × Fin exps.length =>
      p (Prod.fst q) * (X j : MvPolynomial (Fin n) F) ^ exps[(Prod.snd q).val]) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨u₀, m₀⟩
  -- Isolate the slice `g = ∑ u, c (u, m₀) • p u` at exponent `exps[m₀]` and show `g = 0`.
  let g : MvPolynomial (Fin n) F := ∑ u : Fin k, c (u, m₀) • p u
  have hg_supp : g ∈ supported F S :=
    Subalgebra.sum_mem _ fun u _ => Subalgebra.smul_mem _ (hp_supp u) _
  have hg_zero : g = 0 := by
    ext μ
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hμj : μ j = 0
    · let μ' : Fin n →₀ ℕ := μ + Finsupp.single j exps[m₀.val]
      have hcoeff0 : (∑ u : Fin k, ∑ m : Fin exps.length,
          (c (u, m) • (p u * (X j : MvPolynomial (Fin n) F) ^ exps[m.val])).coeff μ') = 0 := by
        have h1 := congrArg (fun f => f.coeff μ') hc
        rw [Fintype.sum_prod_type] at h1
        simpa only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero,
          zero_apply] using h1
      have hsum_eq : (∑ u : Fin k, ∑ m : Fin exps.length,
          (c (u, m) • (p u * (X j : MvPolynomial (Fin n) F) ^ exps[m.val])).coeff μ') =
          g.coeff μ := by
        simp only [g, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hterm (m : Fin exps.length) :
            c (u, m) * (p u * (X j : MvPolynomial (Fin n) F) ^ exps[m.val]).coeff μ' =
              if m = m₀ then c (u, m₀) * (p u).coeff μ else 0 := by
          rw [coeff_mul_X_pow_add_single hj (hp_supp u) hμj]
          by_cases hm : m = m₀
          · subst hm
            simp
          · have hne : exps[m.val] ≠ exps[m₀.val] := fun heq =>
              hm (Fin.ext ((List.Nodup.getElem_inj_iff hexps).1 heq))
            simp [hm, hne]
        simp_rw [hterm]
        simp
      exact hsum_eq.symm.trans hcoeff0
    · exact coeff_eq_zero_of_mem_supported_of_notMem hj hg_supp hμj
  exact Fintype.linearIndependent_iff.mp hp_ind (fun u => c (u, m₀)) hg_zero u₀

end ActiveExponentIndependence

/-! ## Boolean-quotient reduction and hypercube `#SAT` sum contraction -/

section BooleanQuotient

private theorem boolReducePoly_eval_zero {R : Type*} [CommRing R] (p : Polynomial R) :
    (boolReducePoly p).eval 0 = p.eval 0 := by
  simp [boolReducePoly]

private theorem boolReducePoly_eval_one {R : Type*} [CommRing R] (p : Polynomial R) :
    (boolReducePoly p).eval 1 = p.eval 1 := by
  simp [boolReducePoly]

private theorem boolReducePoly_coeff_of_two_le {R : Type*} [CommRing R] (p : Polynomial R)
    {e : ℕ} (he : 2 ≤ e) : (boolReducePoly p).coeff e = 0 := by
  rcases e with _ | _ | e
  · omega
  · omega
  · simp [boolReducePoly, Polynomial.coeff_mul_X]

variable {F : Type*} [Field F] {n w : ℕ}

private theorem eval_roabpProd_boolReduceLayers
    (M : Fin n → Matrix (Fin w) (Fin w) (Polynomial F)) (l : List (Fin n)) (s t : Fin w)
    (b : Fin n → Bool) :
    eval (fun i => if b i then (1 : F) else 0) (roabpProd (boolReduceLayers M) l s t) =
      eval (fun i => if b i then (1 : F) else 0) (roabpProd M l s t) := by
  rw [eval_roabpProd, eval_roabpProd]
  have hlist :
      (l.map fun i => (boolReduceLayers M i).map (Polynomial.eval (if b i then (1 : F) else 0))) =
      (l.map fun i => (M i).map (Polynomial.eval (if b i then (1 : F) else 0))) := by
    refine List.map_congr_left fun i _ => ?_
    ext r c
    simp only [boolReduceLayers, Matrix.map_apply]
    cases b i
    · simpa using boolReducePoly_eval_zero (M i r c)
    · simpa using boolReducePoly_eval_one (M i r c)
  rw [hlist]

private theorem roabpProd_boolReduceLayers_multilinear
    (M : Fin n → Matrix (Fin w) (Fin w) (Polynomial F)) {l : List (Fin n)} (hl : l.Nodup)
    (s t : Fin w) (m : Fin n →₀ ℕ)
    (hm : (roabpProd (boolReduceLayers M) l s t).coeff m ≠ 0) (i : Fin n) : m i ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ m i := by omega
  apply hm
  by_cases hi : i ∈ l
  · by_cases hall : ∀ j ∉ l, m j = 0
    · rw [coeff_roabpProd (boolReduceLayers M) hl m hall s t]
      have hzero_mat : layerCoeff (boolReduceLayers M) i (m i) = 0 := by
        ext r c
        simp only [layerCoeff, boolReduceLayers, Matrix.map_apply, Matrix.zero_apply]
        exact boolReducePoly_coeff_of_two_le (M i r c) h2
      have hmem0 : (0 : Matrix (Fin w) (Fin w) F) ∈
          l.map fun j => layerCoeff (boolReduceLayers M) j (m j) :=
        hzero_mat ▸ List.mem_map_of_mem hi
      rw [List.prod_eq_zero hmem0, Matrix.zero_apply]
    · push Not at hall
      obtain ⟨j, hj, hmj⟩ := hall
      exact coeff_roabpProd_eq_zero (boolReduceLayers M) l hj hmj s t
  · exact coeff_roabpProd_eq_zero (boolReduceLayers M) l hi (by omega) s t

/-- Exact Boolean-quotient equivalence over any field (including `ZMod 2`): an ROABP vanishes
on the Boolean cube `{0,1}^n` if and only if its multilinearized layer reduction is identically
zero as a formal polynomial. -/
theorem forall_boolEval_eq_zero_iff_roabpProd_boolReduce_eq_zero
    (M : Fin n → Matrix (Fin w) (Fin w) (Polynomial F)) (l : List (Fin n))
    (hl : l.Nodup) (s t : Fin w) :
    (∀ b : Fin n → Bool,
      eval (fun i => if b i then (1 : F) else 0) (roabpProd M l s t) = 0) ↔
      roabpProd (boolReduceLayers M) l s t = 0 := by
  constructor
  · intro h
    refine Cslib.BitString.eq_zero_of_mem_restrictDegree_of_forall_eval_bitPoint
      ((mem_restrictDegree _ _ _).mpr fun m hm =>
        roabpProd_boolReduceLayers_multilinear M hl s t m (mem_support_iff.mp hm)) fun b => ?_
    have hbp : (Cslib.BitString.bitPoint b : Fin n → F) = fun i => if b i then 1 else 0 := by
      funext i
      cases hb : b i <;> simp [Cslib.BitString.bitPoint, Cslib.BitString.bitVal, hb]
    rw [hbp, eval_roabpProd_boolReduceLayers]
    exact h b
  · intro h b
    rw [← eval_roabpProd_boolReduceLayers M l s t b, h, map_zero]

/-- Split a Boolean assignment on `U` into the value at `i ∈ U` and the residual assignment on
`U.erase i`. -/
private def boolAssignSplitEquiv {U : Finset (Fin n)} {i : Fin n} (hiU : i ∈ U) :
    ({x : Fin n // x ∈ U} → Bool) ≃ Bool × ({x : Fin n // x ∈ U.erase i} → Bool) where
  toFun b := (b ⟨i, hiU⟩, fun x => b ⟨x.val, Finset.mem_of_mem_erase x.property⟩)
  invFun p x :=
    if hx : x.val = i then p.fst
    else p.snd ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩
  left_inv b := by
    funext x
    by_cases hx : x.val = i
    · simp only [hx, ↓reduceDIte]
      congr 1
      exact Subtype.ext hx.symm
    · simp [hx]
  right_inv p := by
    ext
    · simp
    · rename_i x
      have hne : x.val ≠ i := (Finset.mem_erase.mp x.property).left
      simp [hne]

private theorem sum_boolSubcube_matrixProd
    (A : Fin n → Bool → Matrix (Fin w) (Fin w) F) :
    ∀ (l : List (Fin n)) (U : Finset (Fin n)), l.Nodup → (hU : ∀ i ∈ l, i ∈ U) →
      (∑ b : {x : Fin n // x ∈ U} → Bool,
        (l.attach.map fun x => A x.val (b ⟨x.val, hU x.val x.property⟩)).prod) =
        (2 : F) ^ (U.card - l.length) • (l.map fun i => A i false + A i true).prod
  | [], U, _, _ => by
    rw [List.attach_nil, List.map_nil, List.prod_nil, List.length_nil, Nat.sub_zero]
    ext r c
    simp [nsmul_eq_mul]
  | i :: l', U, hl, hU => by
    classical
    obtain ⟨hil', hl'⟩ := List.nodup_cons.mp hl
    have hiU : i ∈ U := hU i List.mem_cons_self
    let U' : Finset (Fin n) := U.erase i
    have hU' : ∀ j ∈ l', j ∈ U' := fun j hj =>
      Finset.mem_erase.mpr ⟨fun hji => hil' (hji ▸ hj), hU j (List.mem_cons_of_mem i hj)⟩
    have hcard : U.card - (i :: l').length = U'.card - l'.length := by
      have hcu : U'.card + 1 = U.card := by
        simpa [U'] using Finset.card_erase_add_one hiU
      simp only [List.length_cons]
      omega
    -- Peel off variable `i` via `boolAssignSplitEquiv` and factor its two Boolean values.
    have hsum :
        (∑ b : {x : Fin n // x ∈ U} → Bool,
          ((i :: l').attach.map fun x => A x.val (b ⟨x.val, hU x.val x.property⟩)).prod) =
        ∑ p : Bool × ({x : Fin n // x ∈ U'} → Bool),
          A i p.fst *
            (l'.attach.map fun x => A x.val (p.snd ⟨x.val, hU' x.val x.property⟩)).prod := by
      refine Fintype.sum_equiv (boolAssignSplitEquiv hiU) _ _ fun b => ?_
      rw [List.attach_cons, List.map_cons, List.prod_cons, List.map_map]
      rfl
    rw [hsum, Fintype.sum_prod_type]
    have hfactor :
        (∑ x : Bool, ∑ b' : {y : Fin n // y ∈ U'} → Bool,
          A i x * (l'.attach.map fun y => A y.val (b' ⟨y.val, hU' y.val y.property⟩)).prod) =
        (∑ x : Bool, A i x) *
          (∑ b' : {y : Fin n // y ∈ U'} → Bool,
            (l'.attach.map fun y => A y.val (b' ⟨y.val, hU' y.val y.property⟩)).prod) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    rw [hfactor, sum_boolSubcube_matrixProd A l' U' hl' hU', hcard]
    have hbool : (∑ x : Bool, A i x) = A i false + A i true := by
      simp [add_comm]
    rw [hbool, List.map_cons, List.prod_cons, Matrix.mul_smul]

/-- Exact hypercube `#SAT` sum contraction for a read-once oblivious ABP over any field. -/
theorem sum_boolCube_eval_roabpProd
    (M : Fin n → Matrix (Fin w) (Fin w) (Polynomial F)) (l : List (Fin n))
    (hl : l.Nodup) (s t : Fin w) :
    (∑ b : Fin n → Bool,
      eval (fun i => if b i then (1 : F) else 0) (roabpProd M l s t)) =
      (2 : F) ^ (n - l.length) *
        ((l.map fun i => (M i).map (fun p => p.eval 0 + p.eval 1)).prod s t) := by
  let A : Fin n → Bool → Matrix (Fin w) (Fin w) F :=
    fun i x => (M i).map (Polynomial.eval (if x then (1 : F) else 0))
  have hEval (b : Fin n → Bool) :
      eval (fun i => if b i then (1 : F) else 0) (roabpProd M l s t) =
        (l.map fun i => A i (b i)).prod s t :=
    eval_roabpProd M l (fun i => if b i then (1 : F) else 0) s t
  simp_rw [hEval]
  rw [← Matrix.sum_apply]
  let e : (Fin n → Bool) ≃ ({x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} → Bool) :=
    { toFun := fun b x => b x.val
      invFun := fun b i => b ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum :
      (∑ b : Fin n → Bool, (l.map fun i => A i (b i)).prod) =
      ∑ b : {x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} → Bool,
        (l.attach.map fun x => A x.val (b ⟨x.val, Finset.mem_univ x.val⟩)).prod := by
    refine Fintype.sum_equiv e _ _ fun b => ?_
    congr 1
    refine List.ext_getElem (by simp) fun k hk1 hk2 => by simp [e]
  rw [hsum, sum_boolSubcube_matrixProd A l Finset.univ hl (fun i _ => Finset.mem_univ i)]
  simp only [Finset.card_univ, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul]
  have hlist :
      (l.map fun i => A i false + A i true) =
      (l.map fun i => (M i).map (fun p => p.eval 0 + p.eval 1)) := by
    refine List.map_congr_left fun i _ => ?_
    ext r c
    simp [A]
  rw [hlist]

end BooleanQuotient

/-! ## Bridge between `ModSparseROABP` and `roabpProd` -/

private theorem boolReducePoly_add {R : Type*} [CommRing R] (a b : Polynomial R) :
    boolReducePoly (a + b) = boolReducePoly a + boolReducePoly b := by
  simp only [boolReducePoly, Polynomial.eval_add, map_add, map_sub]
  ring

private theorem boolReducePoly_monomial_of_ne_zero {R : Type*} [CommRing R] {e : ℕ}
    (he : e ≠ 0) (c : R) :
    boolReducePoly (Polynomial.monomial e c) = Polynomial.monomial 1 c := by
  unfold boolReducePoly
  rw [Polynomial.eval_monomial, Polynomial.eval_monomial, zero_pow he, mul_zero, one_pow, mul_one,
    sub_zero, map_zero, zero_add]
  simpa only [pow_one] using Polynomial.C_mul_X_pow_eq_monomial (n := 1) (a := c)

private theorem evalSparseNatLayer_boolReduce (p w : ℕ) (terms : List SparseNatCellTerm) :
    evalSparseNatLayer p w (terms.map boolReduceNatTerm) =
      (evalSparseNatLayer p w terms).map boolReducePoly := by
  induction terms with
  | nil =>
    refine Matrix.ext fun r c => ?_
    simp [evalSparseNatLayer, boolReducePoly]
  | cons t ts ih =>
    refine Matrix.ext fun r c => ?_
    have ihrc := congrFun (congrFun ih r) c
    simp only [evalSparseNatLayer, Matrix.of_apply, Matrix.map_apply, List.map_cons,
      List.sum_cons, boolReduceNatTerm] at ihrc ⊢
    rw [ihrc, boolReducePoly_add]
    congr 1
    by_cases hrc : t.row = r.val ∧ t.col = c.val
    · simp only [hrc, and_self, ↓reduceIte]
      by_cases he : t.exp = 0
      · simp [he, boolReducePoly, Polynomial.single_eq_monomial]
      · simp only [he, ↓reduceIte]
        exact (boolReducePoly_monomial_of_ne_zero he (t.coeff : ZMod p)).symm
    · simp [hrc, boolReducePoly]

private noncomputable def modSparseToLayers (inst : ModSparseROABP) :
    Fin inst.numVars → Matrix (Fin inst.width) (Fin inst.width) (Polynomial (ZMod inst.modulus)) :=
  fun i =>
    if i.val ∈ inst.order then
      evalSparseNatLayer inst.modulus inst.width (inst.layers.getD (inst.order.idxOf i.val) [])
    else 1

private def modSparseVarOrder (inst : ModSparseROABP) (hwf : inst.WellFormed) :
    List (Fin inst.numVars) :=
  inst.order.attach.map fun x => ⟨x.val, hwf.order_lt x.val x.property⟩

private theorem modSparseVarOrder_nodup (inst : ModSparseROABP) (hwf : inst.WellFormed) :
    (modSparseVarOrder inst hwf).Nodup := by
  unfold modSparseVarOrder
  have h1 : inst.order.attach.Nodup := List.nodup_attach.mpr hwf.order_nodup
  refine List.Nodup.map ?_ h1
  intro a b hab
  exact Subtype.ext (congrArg Fin.val hab)

private theorem list_zip_map_eq_attach_map {α β : Type*} {numVars : ℕ}
    {order : List ℕ} {layers : List α} (hlen : order.length = layers.length)
    (hvars : ∀ v ∈ order, v < numVars)
    (f : ℕ × α → β) (g : Fin numVars → β)
    (hstep : ∀ k (hk : k < order.length),
      f (order[k], layers[k]'(hlen ▸ hk)) = g ⟨order[k], hvars _ (List.getElem_mem hk)⟩) :
    (order.zip layers).map f =
      (order.attach.map fun x => ⟨x.val, hvars x.val x.property⟩).map g := by
  have hlen1 : (order.zip layers).length = order.length := by
    rw [List.length_zip, hlen, Nat.min_self]
  refine List.ext_getElem (by simp [hlen1]) fun k hk1 _ => ?_
  have hk : k < order.length := by simpa [hlen1] using hk1
  simp only [List.getElem_map, List.getElem_zip, List.getElem_attach]
  exact hstep k hk

private theorem toMvPolynomial_eq_roabpProd (inst : ModSparseROABP)
    (hprime : inst.modulus.Prime) (hwf : inst.WellFormed) :
    haveI : Fact inst.modulus.Prime := ⟨hprime⟩
    inst.toMvPolynomial =
      roabpProd (modSparseToLayers inst) (modSparseVarOrder inst hwf)
        ⟨inst.src, hwf.src_lt⟩ ⟨inst.snk, hwf.snk_lt⟩ := by
  have : Fact inst.modulus.Prime := ⟨hprime⟩
  simp only [ModSparseROABP.toMvPolynomial, hwf.src_lt, hwf.snk_lt, and_self, ↓reduceDIte,
    roabpProd, modSparseVarOrder]
  rw [list_zip_map_eq_attach_map hwf.order_length_eq hwf.order_lt
    (fun pair => sparseNatLayerMvMatrix inst.modulus inst.numVars inst.width pair.fst pair.snd)
    (fun i => (modSparseToLayers inst i).map
      (Polynomial.aeval (X i : MvPolynomial (Fin inst.numVars) (ZMod inst.modulus))))
    fun k hk => by
      have hkL : k < inst.layers.length := hwf.order_length_eq ▸ hk
      have hmem : inst.order[k] ∈ inst.order := List.getElem_mem hk
      have hv : inst.order[k] < inst.numVars := hwf.order_lt _ hmem
      have hidx : inst.order.idxOf inst.order[k] = k := hwf.order_nodup.idxOf_getElem k hk
      simp [sparseNatLayerMvMatrix, hv, modSparseToLayers, hmem, hidx,
        List.getD_eq_getElem?_getD, hkL]]

private theorem modSparseToLayers_boolReduce (inst : ModSparseROABP) :
    modSparseToLayers inst.boolReduce = boolReduceLayers (modSparseToLayers inst) := by
  funext i
  dsimp only [modSparseToLayers, ModSparseROABP.boolReduce, boolReduceLayers]
  by_cases h : i.val ∈ inst.order
  · simp only [h, ↓reduceIte]
    by_cases hk : inst.order.idxOf i.val < inst.layers.length
    · have hk' : inst.order.idxOf i.val <
          (inst.layers.map (List.map boolReduceNatTerm)).length := by
        simpa using hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem hk', Option.getD_some, List.getElem_map]
      exact evalSparseNatLayer_boolReduce inst.modulus inst.width
        inst.layers[inst.order.idxOf i.val]
    · have hk' : ¬ inst.order.idxOf i.val <
          (inst.layers.map (List.map boolReduceNatTerm)).length := by
        simpa using hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk),
        List.getElem?_eq_none (Nat.le_of_not_lt hk'), Option.getD_none]
      have hnil := evalSparseNatLayer_boolReduce inst.modulus inst.width []
      rw [List.map_nil] at hnil
      exact hnil
  · simp only [h, ↓reduceIte]
    refine Matrix.ext fun r c => ?_
    change (1 : Matrix (Fin inst.width) (Fin inst.width) (Polynomial (ZMod inst.modulus))) r c =
      boolReducePoly
        ((1 : Matrix (Fin inst.width) (Fin inst.width) (Polynomial (ZMod inst.modulus))) r c)
    rw [Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc
      simp [boolReducePoly]
    · simp [hrc, boolReducePoly]

/-- `ModSparseROABP.boolReduce` preserves structural well-formedness. -/
theorem ModSparseROABP.WellFormed.boolReduce {inst : ModSparseROABP} (hwf : inst.WellFormed) :
    inst.boolReduce.WellFormed where
  src_lt := hwf.src_lt
  snk_lt := hwf.snk_lt
  order_length_eq := by simpa [ModSparseROABP.boolReduce] using hwf.order_length_eq
  order_nodup := hwf.order_nodup
  order_lt := hwf.order_lt
  terms_lt := by
    intro L hL t ht
    simp only [ModSparseROABP.boolReduce, List.mem_map] at hL
    obtain ⟨L₀, hL₀, rfl⟩ := hL
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact hwf.terms_lt L₀ hL₀ t₀ ht₀

/-- Exact Boolean-cube vanishing equivalence for `ModSparseROABP.boolReduce` over prime moduli. -/
theorem ModSparseROABP.forall_evalBool_eq_zero_iff_boolReduce_toMvPolynomial_eq_zero
    (inst : ModSparseROABP) (hprime : inst.modulus.Prime) (hwf : inst.WellFormed) :
    (∀ b : Fin inst.numVars → Bool, inst.evalBool b = 0) ↔
      inst.boolReduce.toMvPolynomial = 0 := by
  have : Fact inst.modulus.Prime := ⟨hprime⟩
  have h1 := toMvPolynomial_eq_roabpProd inst hprime hwf
  have h2 := toMvPolynomial_eq_roabpProd inst.boolReduce hprime hwf.boolReduce
  have horder : modSparseVarOrder inst.boolReduce hwf.boolReduce = modSparseVarOrder inst hwf := rfl
  simp only [ModSparseROABP.evalBool, h1, h2, horder, modSparseToLayers_boolReduce]
  exact forall_boolEval_eq_zero_iff_roabpProd_boolReduce_eq_zero
    (modSparseToLayers inst) (modSparseVarOrder inst hwf)
    (modSparseVarOrder_nodup inst hwf) ⟨inst.src, hwf.src_lt⟩ ⟨inst.snk, hwf.snk_lt⟩

end Cslib.Algorithms.WordRAM.ROABP
