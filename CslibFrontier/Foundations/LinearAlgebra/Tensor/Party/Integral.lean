/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Padding
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Padding
public import Mathlib.Algebra.Ring.Subring.Defs

/-!
# Integral restriction semiring and spectral points of party tensors

Restricting local maps of party tensors (`Cslib.PartyTensor.LocalMap`) to matrices with entries in
a subring `O : Subring K` refines Strassen's restriction preorder to the *integral restriction*
preorder `Cslib.PartyTensor.IntegralLe O`. Up to mutual integral restriction, tensors over a
nonempty finite set `I` of parties form an ordered commutative semiring
`Cslib.PartyTensor.IntegralClass O I` whose addition is block direct sum and whose multiplication
is Kronecker product, with a forgetful homomorphism to the ordinary restriction semiring and a
canonical base-change homomorphism from any subalgebra contained in `O`.

Unlike the ordinary restriction semiring over a field, a nonzero scalar tensor `scalar O I c` need
not dominate `1` when `c⁻¹ ∉ O`. However, every nonzero tensor dominates a nonzero scalar tensor,
and every tensor is dominated by a finite sum of scalar tensors. Adjoining trivial legs at new
parties `U` still satisfies the padding axioms (`Cslib.PartyTensor.IntegralClass.padding_pushInl`),
so the product-test and assisted-cost extension theorems hold for monotone semiring homomorphisms
`Cslib.PartyTensor.IntegralSpectralPoint O I` over any field `K`.

## Main definitions

* `Cslib.PartyTensor.LocalMap.IsIntegral`: a local map whose matrix entries lie in `O`.
* `Cslib.PartyTensor.IntegralLe`: restriction by an `O`-integral local map.
* `Cslib.PartyTensor.scalar`: the one-dimensional tensor with a single scalar entry `c`.
* `Cslib.PartyTensor.IntegralClass`: classes of party tensors under mutual integral restriction.
* `Cslib.PartyTensor.IntegralSpectralPoint`: monotone semiring homomorphisms
  `IntegralClass O I →+* ℝ≥0`.

## Main results

* `Cslib.PartyTensor.IntegralClass.padding_pushInl`: adjoining trivial legs is a padding on
  integral classes.
* `Cslib.PartyTensor.IntegralSpectralPoint.exists_extension_iff`: integral price extension by
  product tests.
* `Cslib.PartyTensor.IntegralSpectralPoint.isLeast_assisted` and
  `Cslib.PartyTensor.IntegralSpectralPoint.exists_extension_iff_assisted`: assisted costs for
  integral spectral points.

## References

* [OpenAI2026MatrixExponentNineFourths], §12 (valued integral restrictions and extensions)
* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, modules
  `OAI.LinearAlgebra.MatrixExponent.Valued.Restriction` and
  `OAI.LinearAlgebra.MatrixExponent.Valued.Extension`
-/

public section

namespace Cslib.PartyTensor

open Finset
open scoped NNReal

/-! ### Integral local maps -/

section LocalMapIntegral

variable {K : Type*} [CommRing K] {I : Type} {X Y : I → Type}

/-- Every matrix entry of the local program belongs to the subring `O`. -/
@[expose] def LocalMap.IsIntegral (O : Subring K) (L : LocalMap K X Y) : Prop :=
  ∀ p y x, L.matrix p y x ∈ O

theorem LocalMap.IsIntegral.select {O : Subring K} [∀ p, DecidableEq (X p)]
    {w : ∀ p, Y p → K} (hw : ∀ p y, w p y ∈ O) (g : ∀ p, Y p → X p) :
    (LocalMap.select w g).IsIntegral O := fun p y x => by
  dsimp only [LocalMap.select, Matrix.of_apply]
  split_ifs
  exacts [hw p y, O.zero_mem]

end LocalMapIntegral

/-! ### Scalar tensors and the integral restriction preorder -/

section IntegralPreorder

variable {K : Type*} [CommRing K] {I J : Type}

/-- The one-dimensional tensor over `I` whose unique entry is the scalar `c`. -/
@[expose] def scalar (K : Type*) (I : Type) (c : K) : PartyTensor K I where
  Index _ := Unit
  entry _ := c

omit [CommRing K] in
@[simp, scoped grind =] theorem scalar_entry (c : K) (x : ∀ p, (scalar K I c).Index p) :
    (scalar K I c).entry x = c := rfl

@[simp, scoped grind =] theorem scalar_one_eq_one : scalar K I (1 : K) = (1 : PartyTensor K I) :=
  rfl

variable [Fintype I] [DecidableEq I]

/-- Integral restriction: `s` is computed from `t` by a local map with entries in `O`. -/
@[expose] def IntegralLe (O : Subring K) (s t : PartyTensor K I) : Prop :=
  ∃ L : LocalMap K t.Index s.Index, L.IsIntegral O ∧ L.Computes t.entry s.entry

theorem IntegralLe.refl (O : Subring K) (t : PartyTensor K I) : IntegralLe O t t :=
  ⟨.select (fun _ _ => 1) (fun _ x => x), .select (fun _ _ => O.one_mem) _,
    funext fun y => (LocalMap.eval_select _ _ _ y).trans (by rw [prod_const_one, one_mul])⟩

theorem IntegralLe.trans {O : Subring K} {r s t : PartyTensor K I}
    (h1 : IntegralLe O r s) (h2 : IntegralLe O s t) : IntegralLe O r t :=
  let ⟨L1, hI1, hC1⟩ := h1
  let ⟨L2, hI2, hC2⟩ := h2
  ⟨L1.comp L2, fun p z x => sum_mem fun y _ => O.mul_mem (hI1 p z y) (hI2 p y x), hC2.comp hC1⟩

instance instIsPreorderIntegralLe (O : Subring K) :
    IsPreorder (PartyTensor K I) (IntegralLe O) where
  refl := IntegralLe.refl O
  trans _ _ _ := IntegralLe.trans

/-- Forgetting integrality yields an ordinary tensor restriction. -/
theorem IntegralLe.le {O : Subring K} {s t : PartyTensor K I} (h : IntegralLe O s t) : s ≤ t :=
  match h with | ⟨L, _, hC⟩ => ⟨L, hC⟩

/-- Over the top subring, integral restriction coincides with ordinary restriction. -/
theorem integralLe_top_iff {s t : PartyTensor K I} : IntegralLe (⊤ : Subring K) s t ↔ s ≤ t :=
  ⟨IntegralLe.le, fun ⟨L, hC⟩ => ⟨L, fun _ _ _ => trivial, hC⟩⟩

/-- Pullback of entries along leg-wise maps with integral weights. -/
theorem IntegralLe.of_map {O : Subring K} {s t : PartyTensor K I}
    (w : ∀ p, s.Index p → K) (hw : ∀ p y, w p y ∈ O) (g : ∀ p, s.Index p → t.Index p)
    (he : ∀ y, s.entry y = (∏ p, w p (y p)) * t.entry (fun p => g p (y p))) :
    IntegralLe O s t :=
  ⟨LocalMap.select w g, LocalMap.IsIntegral.select hw g,
    funext fun y => (LocalMap.eval_select w g t.entry y).trans (he y).symm⟩

/-- Pullback along leg-wise maps without scaling is always integral. -/
theorem IntegralLe.of_entry_eq {O : Subring K} {s t : PartyTensor K I}
    (g : ∀ p, s.Index p → t.Index p) (he : ∀ y, s.entry y = t.entry (fun p => g p (y p))) :
    IntegralLe O s t :=
  IntegralLe.of_map (fun _ _ => 1) (fun _ _ => O.one_mem) g fun y => by simp [he y]

/-- Leg-wise bijections preserving entries give mutual integral restriction. -/
theorem antisymmRel_integral_of_equiv {O : Subring K} {s t : PartyTensor K I}
    (e : ∀ p, s.Index p ≃ t.Index p) (he : ∀ y, s.entry y = t.entry (fun p => e p (y p))) :
    AntisymmRel (IntegralLe O) s t :=
  ⟨IntegralLe.of_entry_eq (fun p => e p) he,
    IntegralLe.of_entry_eq (fun p => (e p).symm) fun y => by
      simpa only [Equiv.apply_symm_apply] using (he (fun p => (e p).symm (y p))).symm⟩

theorem IntegralLe.mul_le_mul {O : Subring K} {s s' t t' : PartyTensor K I}
    (hs : IntegralLe O s s') (ht : IntegralLe O t t') : IntegralLe O (s * t) (s' * t') :=
  let ⟨Ls, hIs, hCs⟩ := hs
  let ⟨Lt, hIt, hCt⟩ := ht
  ⟨Ls.parallel Lt, fun p y x => O.mul_mem (hIs p y.1 x.1) (hIt p y.2 x.2), hCs.parallel hCt⟩

theorem IntegralLe.push_le_push {O : Subring K} [Fintype J] [DecidableEq J] (π : I → J)
    {s t : PartyTensor K I} (h : IntegralLe O s t) : IntegralLe O (push π s) (push π t) :=
  let ⟨L, hI, hC⟩ := h
  ⟨L.push π, fun _ y x => prod_mem fun i _ => hI i.val (y i) (x i),
    funext fun y => (L.eval_push π t.entry y).trans (congrFun hC _)⟩

theorem IntegralLe.mapEntries {E : Type*} [CommRing E] {R : Subring E} {O : Subring K}
    (φ : E →+* K) (hφ : ∀ x ∈ R, φ x ∈ O) {s t : PartyTensor E I} (h : IntegralLe R s t) :
    IntegralLe O (s.mapEntries φ) (t.mapEntries φ) :=
  let ⟨L, hI, hC⟩ := h
  ⟨L.map φ, fun p y x => hφ _ (hI p y x),
    funext fun y => (L.eval_map φ t.entry y).trans (congrArg φ (congrFun hC y))⟩

/-- A tensor is an integral restriction of a block direct sum iff its array splits as a sum of
integral restrictions of the two summands. -/
theorem integralLe_directSum_iff_exists_add {O : Subring K} {u s t : PartyTensor K I} :
    IntegralLe O u (s.directSum t) ↔
      ∃ v w : (∀ p, u.Index p) → K, (∀ x, u.entry x = v x + w x) ∧
        IntegralLe O (u.withEntry v) s ∧ IntegralLe O (u.withEntry w) t :=
  ⟨fun ⟨L, hI, hC⟩ =>
    ⟨_, _, fun x => (congrFun hC.symm x).trans (L.eval_directSum s t x),
      ⟨⟨fun p => (L.matrix p).submatrix id Sum.inl⟩, fun p y a => hI p y (.inl a), rfl⟩,
      ⟨⟨fun p => (L.matrix p).submatrix id Sum.inr⟩, fun p y b => hI p y (.inr b), rfl⟩⟩,
  fun ⟨v, w, hvw, ⟨Ls, hIs, hCs⟩, ⟨Lt, hIt, hCt⟩⟩ =>
    ⟨LocalMap.copair (Z := u.Index) ⟨Ls.matrix⟩ ⟨Lt.matrix⟩,
      fun p y x => match x with
        | .inl a => by simpa only [LocalMap.copair_matrix_inl] using hIs p y a
        | .inr b => by simpa only [LocalMap.copair_matrix_inr] using hIt p y b,
      (LocalMap.eval_copair s t _ _).trans <| funext fun x =>
        (congrArg₂ (· + ·) (congrFun hCs x) (congrFun hCt x)).trans (hvw x).symm⟩⟩

theorem IntegralLe.directSum_le_directSum {O : Subring K} {s s' t t' : PartyTensor K I}
    (hs : IntegralLe O s s') (ht : IntegralLe O t t') :
    IntegralLe O (s.directSum t) (s'.directSum t') := by
  obtain ⟨v, w, hvw, hv, hw⟩ :=
    integralLe_directSum_iff_exists_add.1 (IntegralLe.refl O (s.directSum t))
  exact integralLe_directSum_iff_exists_add.2 ⟨v, w, hvw, hv.trans hs, hw.trans ht⟩

/-- Adding two arrays of the same shape is an integral restriction of their direct sum. -/
theorem integralLe_table_add {O : Subring K} (X : I → Type) [∀ p, Fintype (X p)]
    [∀ p, DecidableEq (X p)] (f g : (∀ p, X p) → K) :
    IntegralLe O ({ Index := X, entry := f + g } : PartyTensor K I)
      (({ Index := X, entry := f } : PartyTensor K I).directSum { Index := X, entry := g }) :=
  integralLe_directSum_iff_exists_add.2
    ⟨f, g, fun _ => rfl, IntegralLe.refl O _, IntegralLe.refl O _⟩

/-- Every entry of `t` is integrally dominated by `t` as a scalar tensor. -/
theorem integralLe_scalar_entry (O : Subring K) (t : PartyTensor K I) (x : ∀ p, t.Index p) :
    IntegralLe O (scalar K I (t.entry x)) t :=
  IntegralLe.of_entry_eq (fun p _ => x p) fun _ => rfl

/-- A single nonzero entry of shape `X` is integrally dominated by its scalar tensor. -/
theorem integralLe_single_scalar (O : Subring K) (X : I → Type) [∀ p, Fintype (X p)]
    [∀ p, DecidableEq (X p)] (c : K) (a : ∀ p, X p) :
    IntegralLe O ({ Index := X, entry := fun x => if x = a then c else 0 } : PartyTensor K I)
      (scalar K I c) :=
  IntegralLe.of_map (fun p y => if y = a p then 1 else 0)
    (fun p y => by by_cases h : y = a p <;> simp [h, O.one_mem, O.zero_mem])
    (fun _ _ => ()) fun _ => by simp [Finset.prod_ite_zero, funext_iff.symm, scalar]

/-- Scaling a tensor by `c` is mutually integrally equivalent to multiplying by `scalar K I c`. -/
theorem antisymmRel_integral_scalar_mul (O : Subring K) (c : K) (t : PartyTensor K I) :
    AntisymmRel (IntegralLe O) (scalar K I c * t) (t.withEntry fun x => c * t.entry x) :=
  antisymmRel_integral_of_equiv (fun p => Equiv.punitProd (t.Index p)) fun _ => rfl

theorem antisymmRel_integral_scalar_mul_scalar (O : Subring K) (c d : K) :
    AntisymmRel (IntegralLe O) (scalar K I (c * d)) (scalar K I c * scalar K I d) :=
  antisymmRel_integral_of_equiv (fun _ => (Equiv.punitProd Unit).symm) fun _ => rfl

theorem antisymmRel_integral_push_scalar (O : Subring K) [Fintype J] [DecidableEq J]
    (π : I → J) (c : K) :
    AntisymmRel (IntegralLe O) (push π (scalar K I c)) (scalar K J c) := by
  have : ∀ q, Unique ((push π (scalar K I c)).Index q) :=
    fun _ => inferInstanceAs (Unique (∀ _ : {i : I // π i = _}, Unit))
  exact antisymmRel_integral_of_equiv (fun _ => Equiv.equivPUnit _) fun _ => rfl

private theorem antisymmRel_integral_directSum_comm (O : Subring K) (s t : PartyTensor K I) :
    AntisymmRel (IntegralLe O) (s.directSum t) (t.directSum s) := by
  have oneWay (a b : PartyTensor K I) : IntegralLe O (a.directSum b) (b.directSum a) := by
    obtain ⟨v, w, h, hv, hw⟩ :=
      integralLe_directSum_iff_exists_add.1 (IntegralLe.refl O (a.directSum b))
    exact integralLe_directSum_iff_exists_add.2 ⟨w, v, fun x => (h x).trans (add_comm _ _), hw, hv⟩
  exact ⟨oneWay s t, oneWay t s⟩

private theorem antisymmRel_integral_directSum_assoc (O : Subring K) (s t u : PartyTensor K I) :
    AntisymmRel (IntegralLe O) ((s.directSum t).directSum u) (s.directSum (t.directSum u)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, w, h, hv, hw⟩ :=
      integralLe_directSum_iff_exists_add.1 (IntegralLe.refl O ((s.directSum t).directSum u))
    obtain ⟨v₁, v₂, h', h₁, h₂⟩ := integralLe_directSum_iff_exists_add.1 hv
    exact integralLe_directSum_iff_exists_add.2 ⟨v₁, fun x => v₂ x + w x,
      fun x => (h x).trans (by rw [show v x = _ from h' x, add_assoc]), h₁,
      integralLe_directSum_iff_exists_add.2 ⟨v₂, w, fun _ => rfl, h₂, hw⟩⟩
  · obtain ⟨v, w, h, hv, hw⟩ :=
      integralLe_directSum_iff_exists_add.1 (IntegralLe.refl O (s.directSum (t.directSum u)))
    obtain ⟨w₁, w₂, h', h₁, h₂⟩ := integralLe_directSum_iff_exists_add.1 hw
    exact integralLe_directSum_iff_exists_add.2 ⟨fun x => v x + w₁ x, w₂,
      fun x => (h x).trans (by rw [show w x = _ from h' x, add_assoc]),
      integralLe_directSum_iff_exists_add.2 ⟨v, w₁, fun _ => rfl, hv, h₁⟩, h₂⟩

private theorem antisymmRel_integral_mul_directSum (O : Subring K) (s t u : PartyTensor K I) :
    AntisymmRel (IntegralLe O) (s * t.directSum u) ((s * t).directSum (s * u)) :=
  antisymmRel_integral_of_equiv (fun _ => Equiv.prodSumDistrib _ _ _)
    (mul_directSum_entry_equiv s t u)

variable [Nonempty I]

/-- A scalar in `O` is integrally dominated by `1`. -/
theorem integralLe_scalar_one {O : Subring K} {c : K} (hc : c ∈ O) :
    IntegralLe O (scalar K I c) 1 :=
  IntegralLe.of_map (fun p _ => if p = Classical.arbitrary I then c else 1)
    (fun p _ => by by_cases h : p = Classical.arbitrary I <;> simp [h, hc, O.one_mem])
    (fun _ _ => ()) fun _ => by simp

/-- A zero array is an integral restriction of every tensor. -/
theorem integralLe_of_entry_eq_zero (O : Subring K) {s : PartyTensor K I}
    (h : ∀ x, s.entry x = 0) (t : PartyTensor K I) : IntegralLe O s t :=
  ⟨⟨fun _ => 0⟩, fun _ _ _ => O.zero_mem, funext fun x => by
    rw [h, LocalMap.eval, sum_eq_zero fun _ _ => by
      rw [prod_eq_zero (mem_univ (Classical.arbitrary I)) rfl, zero_mul]]⟩

theorem integralLe_zero_le (O : Subring K) (t : PartyTensor K I) : IntegralLe O 0 t :=
  integralLe_of_entry_eq_zero O (fun _ => rfl) t

theorem entry_eq_zero_of_integralLe_zero {O : Subring K} {s : PartyTensor K I}
    (h : IntegralLe O s 0) (x : ∀ p, s.Index p) : s.entry x = 0 :=
  entry_eq_zero_of_le_zero h.le x

private theorem antisymmRel_integral_zero_directSum (O : Subring K) (t : PartyTensor K I) :
    AntisymmRel (IntegralLe O) ((0 : PartyTensor K I).directSum t) t := by
  refine ⟨?_, integralLe_directSum_iff_exists_add.2 ⟨fun _ => 0, t.entry,
    fun _ => (zero_add _).symm, integralLe_of_entry_eq_zero O (fun _ => rfl) _, .refl O t⟩⟩
  obtain ⟨v, w, h, hv, hw⟩ :=
    integralLe_directSum_iff_exists_add.1 (IntegralLe.refl O ((0 : PartyTensor K I).directSum t))
  exact (IntegralLe.of_entry_eq (s := (0 : PartyTensor K I).directSum t)
    (t := ((0 : PartyTensor K I).directSum t).withEntry w) (fun _ a => a) fun x =>
      (h x).trans ((congrArg (· + w x) (entry_eq_zero_of_integralLe_zero hv x)).trans
        (zero_add _))).trans hw

end IntegralPreorder

/-! ### The ordered commutative semiring of integral tensor classes -/

section IntegralSemiring

variable {K : Type*} [CommRing K] {I : Type} [Fintype I] [DecidableEq I]

/-- Classes of party tensors over `I` modulo mutual `O`-integral restriction. -/
-- mono-type: `PartyTensor` fixes the party index universe to `Type`.
abbrev IntegralClass (O : Subring K) (I : Type) [Fintype I] [DecidableEq I] :=
  Antisymmetrization (PartyTensor K I) (IntegralLe O)

namespace IntegralClass

/-- The integral restriction class of a party tensor. -/
@[expose] def mk (O : Subring K) (t : PartyTensor K I) : IntegralClass O I :=
  toAntisymmetrization (IntegralLe O) t

instance instPartialOrder (O : Subring K) : PartialOrder (IntegralClass O I) where
  le := Quotient.lift₂ (IntegralLe O) fun _ _ _ _ h1 h2 =>
    propext ⟨fun h => h1.2.trans (h.trans h2.1), fun h => h1.1.trans (h.trans h2.2)⟩
  le_refl x := by
    induction x using Antisymmetrization.ind
    exact IntegralLe.refl O _
  le_trans x y z h1 h2 := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact h1.trans h2
  le_antisymm x y h1 h2 := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    exact (toAntisymmetrization_eq (IntegralLe O) _ _).2 ⟨h1, h2⟩

theorem mk_le_mk_iff {O : Subring K} {s t : PartyTensor K I} :
    mk O s ≤ mk O t ↔ IntegralLe O s t := Iff.rfl

theorem mk_eq_mk_iff {O : Subring K} {s t : PartyTensor K I} :
    mk O s = mk O t ↔ AntisymmRel (IntegralLe O) s t :=
  toAntisymmetrization_eq (IntegralLe O) s t

/-- The class of the one-dimensional scalar tensor `c`. -/
@[expose] def scalar (O : Subring K) (I : Type) [Fintype I] [DecidableEq I] (c : K) :
    IntegralClass O I :=
  mk O (PartyTensor.scalar K I c)

instance (O : Subring K) : Zero (IntegralClass O I) := ⟨mk O 0⟩
instance (O : Subring K) : One (IntegralClass O I) := ⟨mk O 1⟩

instance (O : Subring K) : Add (IntegralClass O I) :=
  ⟨Quotient.map₂ PartyTensor.directSum fun _ _ h _ _ h' =>
    ⟨h.1.directSum_le_directSum h'.1, h.2.directSum_le_directSum h'.2⟩⟩

instance (O : Subring K) : Mul (IntegralClass O I) :=
  ⟨Quotient.map₂ (· * ·) fun _ _ h _ _ h' => ⟨h.1.mul_le_mul h'.1, h.2.mul_le_mul h'.2⟩⟩

@[simp, scoped grind =] theorem mk_zero (O : Subring K) : mk O (0 : PartyTensor K I) = 0 := rfl
@[simp, scoped grind =] theorem mk_one (O : Subring K) : mk O (1 : PartyTensor K I) = 1 := rfl

@[simp, scoped grind =] theorem mk_directSum (O : Subring K) (s t : PartyTensor K I) :
    mk O (s.directSum t) = mk O s + mk O t := rfl

@[simp, scoped grind =] theorem mk_mul (O : Subring K) (s t : PartyTensor K I) :
    mk O (s * t) = mk O s * mk O t := rfl

@[simp, scoped grind =] theorem scalar_one (O : Subring K) : scalar O I 1 = 1 := rfl

@[simp, scoped grind =] theorem scalar_mul (O : Subring K) (c d : K) :
    scalar O I (c * d) = scalar O I c * scalar O I d :=
  mk_eq_mk_iff.2 (antisymmRel_integral_scalar_mul_scalar O c d)

theorem scalar_mul_mk (O : Subring K) (c : K) (t : PartyTensor K I) :
    scalar O I c * mk O t = mk O (t.withEntry fun x => c * t.entry x) :=
  mk_eq_mk_iff.2 (antisymmRel_integral_scalar_mul O c t)

theorem scalar_entry_le (O : Subring K) (t : PartyTensor K I) (x : ∀ p, t.Index p) :
    scalar O I (t.entry x) ≤ mk O t :=
  mk_le_mk_iff.2 (integralLe_scalar_entry O t x)

variable [Nonempty I]

instance instCommSemiring (O : Subring K) : CommSemiring (IntegralClass O I) where
  add_assoc x y z := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 (antisymmRel_integral_directSum_assoc O _ _ _)
  zero_add x := by
    induction x using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 (antisymmRel_integral_zero_directSum O _)
  add_zero x := by
    induction x using Antisymmetrization.ind
    exact mk_eq_mk_iff.2
      ((antisymmRel_integral_directSum_comm O _ _).trans (antisymmRel_integral_zero_directSum O _))
  add_comm x y := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 (antisymmRel_integral_directSum_comm O _ _)
  nsmul := nsmulRec
  mul_assoc x y z := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv (fun _ => Equiv.prodAssoc _ _ _) fun _ =>
      mul_assoc _ _ _)
  one_mul x := by
    induction x using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv (fun _ => Equiv.punitProd _) fun _ =>
      one_mul _)
  mul_one x := by
    induction x using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv (fun _ => Equiv.prodPUnit _) fun _ =>
      mul_one _)
  mul_comm x y := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv (fun _ => Equiv.prodComm _ _) fun _ =>
      mul_comm _ _)
  left_distrib x y z := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 (antisymmRel_integral_mul_directSum O _ _ _)
  right_distrib x y z := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    have hc (a b : PartyTensor K I) : AntisymmRel (IntegralLe O) (a * b) (b * a) :=
      antisymmRel_integral_of_equiv (fun _ => Equiv.prodComm _ _) fun _ => mul_comm _ _
    exact mk_eq_mk_iff.2 <| (hc _ _).trans <| (antisymmRel_integral_mul_directSum O _ _ _).trans
      ⟨(hc _ _).1.directSum_le_directSum (hc _ _).1, (hc _ _).2.directSum_le_directSum (hc _ _).2⟩
  zero_mul x := by
    induction x using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 ⟨integralLe_of_entry_eq_zero O (fun _ => zero_mul _) _,
      integralLe_zero_le O _⟩
  mul_zero x := by
    induction x using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 ⟨integralLe_of_entry_eq_zero O (fun _ => mul_zero _) _,
      integralLe_zero_le O _⟩

instance instIsOrderedRing (O : Subring K) : IsOrderedRing (IntegralClass O I) where
  add_le_add_left x y h z := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact mk_le_mk_iff.2 ((mk_le_mk_iff.1 h).directSum_le_directSum (IntegralLe.refl O _))
  zero_le_one := mk_le_mk_iff.2 (integralLe_zero_le O _)
  mul_le_mul_of_nonneg_left x _ y z h := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact mk_le_mk_iff.2 ((IntegralLe.refl O _).mul_le_mul (mk_le_mk_iff.1 h))
  mul_le_mul_of_nonneg_right x _ y z h := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    induction z using Antisymmetrization.ind
    exact mk_le_mk_iff.2 ((mk_le_mk_iff.1 h).mul_le_mul (IntegralLe.refl O _))

theorem zero_le {O : Subring K} (x : IntegralClass O I) : 0 ≤ x :=
  Quotient.ind (fun _ => mk_le_mk_iff.2 (integralLe_zero_le O _)) x

theorem mk_eq_zero {O : Subring K} {t : PartyTensor K I} :
    mk O t = 0 ↔ ∀ x, t.entry x = 0 :=
  ⟨fun h => entry_eq_zero_of_integralLe_zero (mk_eq_mk_iff.1 h).1,
    fun h => mk_eq_mk_iff.2 ⟨integralLe_of_entry_eq_zero O h 0, integralLe_zero_le O t⟩⟩

@[simp, scoped grind =] theorem scalar_zero (O : Subring K) : scalar O I 0 = 0 :=
  mk_eq_zero.2 fun _ => rfl

@[simp, scoped grind =] theorem scalar_pow (O : Subring K) (c : K) (n : ℕ) :
    scalar O I (c ^ n) = scalar O I c ^ n :=
  ({ toFun := scalar O I, map_one' := scalar_one O, map_mul' := scalar_mul O } :
    K →* IntegralClass O I).map_pow c n

theorem scalar_le_one {O : Subring K} {c : K} (hc : c ∈ O) : scalar O I c ≤ 1 :=
  mk_le_mk_iff.2 (integralLe_scalar_one hc)

@[simp, scoped grind =] theorem mk_prod (O : Subring K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : κ → PartyTensor K I) : mk O (prod b) = ∏ k, mk O (b k) := by
  classical
  have key : ∀ {n} (b : Fin n → PartyTensor K I), mk O (prod b) = ∏ k, mk O (b k) := by
    intro n
    induction n with
    | zero =>
      intro b
      exact mk_eq_mk_iff.2 <| antisymmRel_integral_of_equiv
        (fun p => show (∀ k : Fin 0, (b k).Index p) ≃ Unit from Equiv.equivPUnit _) fun _ => by
          simp [prod_entry]
    | succ n ih =>
      intro b
      rw [Fin.prod_univ_succ, ← ih, ← mk_mul]
      exact mk_eq_mk_iff.2 <| antisymmRel_integral_of_equiv
        (fun p => (Fin.consEquiv fun k => (b k).Index p).symm) fun _ => Fin.prod_univ_succ _
  let e := Fintype.equivFin κ
  rw [← e.symm.prod_comp, ← key]
  exact mk_eq_mk_iff.2 <| antisymmRel_integral_of_equiv
    (fun p => (Equiv.piCongrLeft (fun k => (b k).Index p) e.symm).symm) fun _ =>
      (e.symm.prod_comp _).symm

@[simp, scoped grind =] theorem mk_pow (O : Subring K) (t : PartyTensor K I) (k : ℕ) :
    mk O (t ^ k) = mk O t ^ k := by
  change mk O (prod fun _ : Fin k => t) = _
  rw [mk_prod, prod_const, card_univ, Fintype.card_fin]

/-- Pointwise sum of tables on a fixed shape is bounded by the sum of their integral classes. -/
theorem mk_sum_entries_le (O : Subring K) (X : I → Type) [∀ p, Fintype (X p)]
    [∀ p, DecidableEq (X p)] {ι : Type*} (s : Finset ι) (f : ι → (∀ p, X p) → K) :
    mk O ({ Index := X, entry := fun x => ∑ i ∈ s, f i x } : PartyTensor K I) ≤
      ∑ i ∈ s, mk O ({ Index := X, entry := f i } : PartyTensor K I) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [sum_empty] using (mk_eq_zero.2 fun _ => rfl).le
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (mk_le_mk_iff.2 (integralLe_table_add X (f i) _)).trans (add_le_add_right ih _)

/-- Every tensor class is integrally dominated by the sum of its scalar entries. -/
theorem mk_le_sum_scalars (O : Subring K) (t : PartyTensor K I) :
    mk O t ≤ ∑ x : ∀ p, t.Index p, scalar O I (t.entry x) := by
  have heq : t = t.withEntry (fun y => ∑ x : ∀ p, t.Index p, if y = x then t.entry x else 0) := by
    cases t
    simp [withEntry]
  conv_lhs => rw [heq]
  exact (mk_sum_entries_le O t.Index univ _).trans
    (sum_le_sum fun x _ => mk_le_mk_iff.2 (integralLe_single_scalar O t.Index (t.entry x) x))

/-! ### Functorial homomorphisms between integral and ordinary classes -/

/-- Forget integrality of local maps, landing in the ordinary restriction semiring. -/
@[expose] def forget (O : Subring K) :
    IntegralClass O I →+* Antisymmetrization (PartyTensor K I) (· ≤ ·) where
  toFun := Quotient.map id fun _ _ h => ⟨h.1.le, h.2.le⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    rfl
  map_mul' x y := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    rfl

@[simp, scoped grind =] theorem forget_mk (O : Subring K) (t : PartyTensor K I) :
    forget O (mk O t) = toAntisymmetrization (· ≤ ·) t := rfl

theorem forget_mono (O : Subring K) : Monotone (forget (K := K) (I := I) O) :=
  Quotient.ind₂ fun _ _ h =>
    toAntisymmetrization_le_toAntisymmetrization_iff.2 (mk_le_mk_iff.1 h).le

/-- Embed the ordinary restriction semiring over a base ring `E` into `IntegralClass O I`
whenever the image of `E` lies in `O`. -/
@[expose] def fromBase {E : Type*} [CommRing E] [Algebra E K] {O : Subring K}
    (hO : (algebraMap E K).range ≤ O) :
    Antisymmetrization (PartyTensor E I) (· ≤ ·) →+* IntegralClass O I where
  toFun := Quotient.map (PartyTensor.mapEntries (algebraMap E K)) fun _ _ h =>
    ⟨(integralLe_top_iff.2 h.1).mapEntries (algebraMap E K) (fun x _ => hO ⟨x, rfl⟩),
     (integralLe_top_iff.2 h.2).mapEntries (algebraMap E K) (fun x _ => hO ⟨x, rfl⟩)⟩
  map_zero' := mk_eq_zero.2 fun _ => map_zero _
  map_one' := mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv (fun _ => Equiv.refl _) fun _ =>
    map_one _)
  map_add' x y := by
    induction x using Antisymmetrization.ind with | _ a
    induction y using Antisymmetrization.ind with | _ b
    refine mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv (fun _ => Equiv.refl _) fun z => ?_)
    let f := algebraMap E K
    change f ((if h : ∀ i, (z i).isLeft then a.entry fun i => (z i).getLeft (h i) else 0) +
        if h : ∀ i, (z i).isRight then b.entry fun i => (z i).getRight (h i) else 0) =
      (if h : ∀ i, (z i).isLeft then f (a.entry fun i => (z i).getLeft (h i)) else 0) +
        if h : ∀ i, (z i).isRight then f (b.entry fun i => (z i).getRight (h i)) else 0
    rw [map_add]
    congr 1 <;> split_ifs <;> simp
  map_mul' x y := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv (fun _ => Equiv.refl _) fun z =>
      map_mul _ _ _)

@[simp, scoped grind =] theorem fromBase_mk {E : Type*} [CommRing E] [Algebra E K] {O : Subring K}
    (hO : (algebraMap E K).range ≤ O) (t : PartyTensor E I) :
    fromBase hO (toAntisymmetrization (· ≤ ·) t) = mk O (t.mapEntries (algebraMap E K)) := rfl

theorem fromBase_mono {E : Type*} [CommRing E] [Algebra E K] {O : Subring K}
    (hO : (algebraMap E K).range ≤ O) : Monotone (fromBase (I := I) hO) :=
  Quotient.ind₂ fun _ _ h => mk_le_mk_iff.2 <|
    (integralLe_top_iff.2 (toAntisymmetrization_le_toAntisymmetrization_iff.1 h)).mapEntries _
      fun a _ => hO ⟨a, rfl⟩

end IntegralClass

end IntegralSemiring

/-! ### Padding on integral tensor classes -/

section IntegralPadding

variable {K : Type*} [CommRing K] {I U : Type} [Fintype I] [DecidableEq I]
  [Fintype U] [DecidableEq U]

/-- Integral restrictions to `push Sum.inl s` close the new legs with `O`-valued covectors. -/
theorem integralLe_push_inl_iff {O : Subring K} {s : PartyTensor K I}
    {A : PartyTensor K (I ⊕ U)} :
    IntegralLe O (push Sum.inl s) A ↔
      ∃ v : ∀ u, A.Index (.inr u) → K, (∀ u y, v u y ∈ O) ∧ IntegralLe O s (A.close v) :=
  ⟨fun ⟨L, hI, hC⟩ =>
    let old (i : I) (a : s.Index i) : (push Sum.inl s).Index (.inl i) :=
      fun j => (Sum.inl_injective j.property).symm ▸ a
    let new (u : U) : (push Sum.inl s).Index (.inr u) := fun j => (Sum.inl_ne_inr j.property).elim
    ⟨fun u => L.matrix (.inr u) (new u), fun u => hI (.inr u) (new u),
      ⟨fun i => (L.matrix (.inl i)).submatrix (old i) id⟩, fun i y => hI (.inl i) (old i y),
      funext fun x =>
        let y := (Equiv.sumPiEquivProdPi (push Sum.inl s).Index).symm (fun i => old i (x i), new)
        (L.eval_sum_type A.entry y).symm.trans (congrFun hC y)⟩,
  fun ⟨v, hv, L, hI, hC⟩ =>
    ⟨⟨fun | .inl i => (L.matrix i).submatrix (· ⟨i, rfl⟩) id | .inr u => Matrix.of fun _ => v u⟩,
      fun | .inl i, y => hI i (y ⟨i, rfl⟩) | .inr u, _ => hv u,
      funext fun x => (LocalMap.eval_sum_type _ A.entry x).trans (congrFun hC _)⟩⟩

namespace IntegralClass

/-- Adjoin trivial legs at new parties `U` on integral tensor classes. -/
@[expose] def pushInl (O : Subring K) (U : Type) [Fintype U] [DecidableEq U] :
    IntegralClass O I → IntegralClass O (I ⊕ U) :=
  Quotient.map (push Sum.inl) fun _ _ h => ⟨h.1.push_le_push _, h.2.push_le_push _⟩

@[simp, scoped grind =] theorem pushInl_mk (O : Subring K) (t : PartyTensor K I) :
    pushInl O U (mk O t) = mk O (push Sum.inl t) := rfl

@[simp, scoped grind =] theorem pushInl_scalar (O : Subring K) (c : K) :
    pushInl O U (scalar O I c) = scalar O (I ⊕ U) c :=
  mk_eq_mk_iff.2 (antisymmRel_integral_push_scalar O Sum.inl c)

/-- Every integral tensor class on `I ⊕ U` is dominated by a finite sum of padded scalar
classes. -/
theorem exists_le_sum_pushInl [Nonempty I] (O : Subring K) (x : IntegralClass O (I ⊕ U)) :
    ∃ (n : ℕ) (a : Fin n → IntegralClass O I), x ≤ ∑ k, pushInl O U (a k) := by
  induction x using Antisymmetrization.ind with | _ t
  let e := Fintype.equivFin (∀ q, t.Index q)
  exact ⟨_, fun k => scalar O I (t.entry (e.symm k)), (mk_le_sum_scalars O t).trans_eq <| by
    simpa only [pushInl_scalar] using (e.symm.sum_comp _).symm⟩

/-- `pushInl` is a padding on the ordered integral restriction semirings. -/
theorem padding_pushInl [Nonempty I] (O : Subring K) :
    SemiringSpectrum.Padding (pushInl (K := K) (I := I) O U) where
  apply_zero := mk_eq_zero.2 fun _ => rfl
  apply_one := pushInl_scalar O 1
  le_iff := Quotient.ind₂ fun s t =>
    let π : I ⊕ U → I := Sum.elim id fun _ => Classical.arbitrary I
    ⟨fun h => (IntegralLe.of_entry_eq (t := push π (push Sum.inl s))
        (fun i a q j => cast (congrArg s.Index ((congrArg π j.property).trans q.property).symm) a)
        fun _ => rfl).trans <| (h.push_le_push π).trans <|
          IntegralLe.of_entry_eq (fun i a => a ⟨.inl i, rfl⟩ ⟨i, rfl⟩) fun _ => rfl,
      fun h => h.push_le_push Sum.inl⟩
  apply_mul := Quotient.ind₂ fun _ _ => mk_eq_mk_iff.2 <|
    antisymmRel_integral_of_equiv (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => rfl
  apply_add_le := Quotient.ind₂ fun s t => by
    obtain ⟨v, w, hvw, hv, hw⟩ :=
      integralLe_directSum_iff_exists_add.1 (IntegralLe.refl O (s.directSum t))
    exact integralLe_directSum_iff_exists_add.2
      ⟨_, _, fun _ => hvw _, hv.push_le_push _, hw.push_le_push _⟩
  exists_of_le_add {s x y} h := by
    induction s using Antisymmetrization.ind with | _ s
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    obtain ⟨v, w, hvw, hv, hw⟩ := integralLe_directSum_iff_exists_add.1 h
    let e : (∀ i, s.Index i) ≃ (∀ q : I ⊕ U, (push Sum.inl s).Index q) :=
      Equiv.piCongrFiberwise (f := Sum.inl) fun _ => Equiv.refl _
    exact ⟨mk O (s.withEntry (v ∘ e)), mk O (s.withEntry (w ∘ e)),
      (IntegralLe.of_entry_eq (s := push Sum.inl (s.withEntry (v ∘ e)))
        (t := (push Sum.inl s).withEntry v) (fun _ a => a)
        fun y => congrArg v (e.apply_symm_apply y)).trans hv,
      (IntegralLe.of_entry_eq (s := push Sum.inl (s.withEntry (w ∘ e)))
        (t := (push Sum.inl s).withEntry w) (fun _ a => a)
        fun y => congrArg w (e.apply_symm_apply y)).trans hw,
      integralLe_directSum_iff_exists_add.2
        ⟨v ∘ e, w ∘ e, fun x => hvw (e x), .refl O _, .refl O _⟩⟩
  exists_of_le_mul {s a x} h := by
    induction s using Antisymmetrization.ind
    induction a using Antisymmetrization.ind with | _ a
    induction x using Antisymmetrization.ind with | _ x
    obtain ⟨v, hv, hle⟩ := integralLe_push_inl_iff.1 h
    exact ⟨mk O (x.close fun u b => v u (fun j => (Sum.inl_ne_inr j.property).elim, b)),
      integralLe_push_inl_iff.2 ⟨_, fun u b => hv u (_, b), .refl O _⟩,
      hle.trans (IntegralLe.of_entry_eq (fun i c => (c.1 ⟨i, rfl⟩, c.2))
        (close_push_inl_mul_entry a x v))⟩

end IntegralClass

end IntegralPadding

/-! ### Integral spectral points and general padding extension -/

section IntegralSpectral

variable {K : Type*} [CommRing K] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- A monotone semiring homomorphism on the `O`-integral restriction semiring over `I`. -/
-- mono-type: `PartyTensor` fixes the party index universe to `Type`.
structure IntegralSpectralPoint (O : Subring K) (I : Type) [Fintype I] [DecidableEq I]
    [Nonempty I] where
  /-- The underlying semiring homomorphism on integral classes. -/
  toRingHom : IntegralClass O I →+* ℝ≥0
  /-- Monotonicity under integral restriction. -/
  monotone' : Monotone toRingHom

namespace IntegralSpectralPoint

instance (O : Subring K) : CoeFun (IntegralSpectralPoint O I) (fun _ => PartyTensor K I → ℝ≥0) :=
  ⟨fun F t => F.toRingHom (IntegralClass.mk O t)⟩

theorem apply_eq {O : Subring K} (F : IntegralSpectralPoint O I) (t : PartyTensor K I) :
    F t = F.toRingHom (IntegralClass.mk O t) := rfl

theorem monotone {O : Subring K} (F : IntegralSpectralPoint O I) {s t : PartyTensor K I}
    (h : IntegralLe O s t) : F s ≤ F t :=
  F.monotone' (IntegralClass.mk_le_mk_iff.2 h)

theorem map_zero {O : Subring K} (F : IntegralSpectralPoint O I) : F 0 = 0 :=
  F.toRingHom.map_zero

theorem map_one {O : Subring K} (F : IntegralSpectralPoint O I) : F 1 = 1 :=
  F.toRingHom.map_one

theorem map_directSum {O : Subring K} (F : IntegralSpectralPoint O I)
    (s t : PartyTensor K I) : F (s.directSum t) = F s + F t :=
  F.toRingHom.map_add (IntegralClass.mk O s) (IntegralClass.mk O t)

theorem map_mul {O : Subring K} (F : IntegralSpectralPoint O I)
    (s t : PartyTensor K I) : F (s * t) = F s * F t :=
  F.toRingHom.map_mul (IntegralClass.mk O s) (IntegralClass.mk O t)

theorem map_prod {O : Subring K} (F : IntegralSpectralPoint O I) {κ : Type}
    [Fintype κ] [DecidableEq κ] (b : κ → PartyTensor K I) : F (prod b) = ∏ k, F (b k) := by
  rw [apply_eq, IntegralClass.mk_prod, _root_.map_prod]

theorem map_pow {O : Subring K} (F : IntegralSpectralPoint O I) (t : PartyTensor K I)
    (n : ℕ) : F (t ^ n) = F t ^ n := by
  rw [apply_eq, IntegralClass.mk_pow, _root_.map_pow]

theorem apply_scalar_le_one {O : Subring K} (F : IntegralSpectralPoint O I) {c : K} (hc : c ∈ O) :
    F (PartyTensor.scalar K I c) ≤ 1 := by
  simpa only [map_one] using F.monotone (integralLe_scalar_one hc)

/-- Pull back an integral spectral point to an ordinary additive spectral point over a base
ring whose image lies in `O`. -/
@[expose] def comapBase {E : Type*} [CommRing E] [Algebra E K] {O : Subring K}
    (hO : (algebraMap E K).range ≤ O) (F : IntegralSpectralPoint O I) :
    AdditiveSpectralPoint E I where
  toRingHom := F.toRingHom.comp (IntegralClass.fromBase hO)
  monotone' := F.monotone'.comp (IntegralClass.fromBase_mono hO)

@[simp] theorem comapBase_apply {E : Type*} [CommRing E] [Algebra E K] {O : Subring K}
    (hO : (algebraMap E K).range ≤ O) (F : IntegralSpectralPoint O I) (t : PartyTensor E I) :
    F.comapBase hO t = F (t.mapEntries (algebraMap E K)) := rfl

/-- View an ordinary additive spectral point as an integral spectral point by forgetting
integrality of restrictions. -/
@[expose] def ofAdditive (O : Subring K) (F : AdditiveSpectralPoint K I) :
    IntegralSpectralPoint O I where
  toRingHom := F.toRingHom.comp (IntegralClass.forget O)
  monotone' := F.monotone'.comp (IntegralClass.forget_mono O)

@[simp] theorem ofAdditive_apply (O : Subring K) (F : AdditiveSpectralPoint K I)
    (t : PartyTensor K I) : ofAdditive O F t = F t := rfl

end IntegralSpectralPoint

end IntegralSpectral

/-! ### Extending integral spectral points over a field -/

section IntegralExtension

variable {K : Type*} [Field K] {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype U] [DecidableEq U]

namespace IntegralSpectralPoint

theorem apply_scalar_pos {O : Subring K} (F : IntegralSpectralPoint O I) {c : K} (hc : c ≠ 0) :
    0 < F (PartyTensor.scalar K I c) :=
  pos_iff_ne_zero.2 fun h0 => one_ne_zero (α := ℝ≥0) <| by
    have h1 := congrArg F.toRingHom (IntegralClass.scalar_mul O c c⁻¹)
    rw [mul_inv_cancel₀ hc, IntegralClass.scalar_one, _root_.map_one, _root_.map_mul] at h1
    change (1 : ℝ≥0) = F (PartyTensor.scalar K I c) * _ at h1
    rw [h0, zero_mul] at h1
    exact h1

private theorem exists_lower_bound {O : Subring K} (F : IntegralSpectralPoint O I)
    (x : IntegralClass O (I ⊕ U)) (hx : x ≠ 0) :
    ∃ s : IntegralClass O I, IntegralClass.pushInl O U s ≤ x ∧ 0 < F.toRingHom s := by
  induction x using Antisymmetrization.ind with | _ t
  obtain ⟨a, ha⟩ := not_forall.1 (mt IntegralClass.mk_eq_zero.2 hx)
  exact ⟨IntegralClass.scalar O I (t.entry a),
    (IntegralClass.pushInl_scalar O _).trans_le (IntegralClass.scalar_entry_le O t a),
    F.apply_scalar_pos ha⟩

private theorem extends_iff {O : Subring K} (G : IntegralSpectralPoint O (I ⊕ U))
    (F : IntegralSpectralPoint O I) :
    (∀ s, G (push Sum.inl s) = F s) ↔
      ∀ s, G.toRingHom (IntegralClass.pushInl O U s) = F.toRingHom s :=
  ⟨fun h => Quotient.ind h, fun h s => h (IntegralClass.mk O s)⟩

/-- **Integral price extension test** ([OpenAI2026MatrixExponentNineFourths, §12],
`Valued.Extension`): over a field `K`, an integral spectral point `F` on `I` extends to an
integral spectral point `G` on `I ⊕ U` satisfying `G (X i) ≤ p i` if and only if the bounds pass
all integral product tests. -/
theorem exists_extension_iff {O : Subring K} (F : IntegralSpectralPoint O I) {ι : Type*}
    (X : ι → PartyTensor K (I ⊕ U)) (p : ι → ℝ≥0) :
    (∃ G : IntegralSpectralPoint O (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      ∀ i, G (X i) ≤ p i) ↔
    ∀ (n : ℕ) (w : Fin n → ι) (s : PartyTensor K I),
      IntegralLe O (push Sum.inl s) (prod fun k => X (w k)) → F s ≤ ∏ k, p (w k) := by
  have hcore := (IntegralClass.padding_pushInl (U := U) O).extension_iff_of_bounds
    IntegralClass.zero_le F.toRingHom F.monotone' (F.exists_lower_bound (U := U))
    (IntegralClass.exists_le_sum_pushInl O) (fun i => IntegralClass.mk O (X i)) p
  refine Iff.trans ⟨fun ⟨G, he, hb⟩ => ⟨G.toRingHom, G.monotone', (extends_iff G F).1 he, hb⟩,
    fun ⟨g, hg, he, hb⟩ => ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he, hb⟩⟩ (hcore.trans ⟨?_, ?_⟩)
  · intro h n w s hs
    simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_apply] using
      h (List.ofFn w) (IntegralClass.mk O s) (by
        simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, IntegralClass.pushInl_mk,
          ← IntegralClass.mk_prod] using IntegralClass.mk_le_mk_iff.2 hs)
  · intro h w s hs
    induction s using Antisymmetrization.ind with | _ s
    rw [← List.ofFn_get w, List.map_ofFn, List.prod_ofFn] at hs ⊢
    change IntegralClass.mk O (push Sum.inl s) ≤ ∏ k, IntegralClass.mk O (X (w.get k)) at hs
    rw [← IntegralClass.mk_prod] at hs
    exact h _ _ s (IntegralClass.mk_le_mk_iff.1 hs)

/-- An integral restriction of a `0`-fold product dominates `s` only when `F s ≤ 1`. -/
theorem apply_le_one_of_integralLe_prod_zero {O : Subring K} (F : IntegralSpectralPoint O I)
    {b : Fin 0 → PartyTensor K (I ⊕ U)} {s : PartyTensor K I}
    (hs : IntegralLe O (push Sum.inl s) (prod b)) : F s ≤ 1 :=
  (F.monotone' <| ((IntegralClass.padding_pushInl (U := U) O).le_iff (IntegralClass.mk O s) 1).1 <|
    (IntegralClass.mk_le_mk_iff.2 hs).trans_eq <| by
      rw [IntegralClass.mk_prod, Fin.prod_univ_zero,
        (IntegralClass.padding_pushInl (U := U) O).apply_one]).trans_eq F.map_one

variable (U) in
/-- Every integral spectral point over a field extends to new parties. -/
theorem exists_extension {O : Subring K} (F : IntegralSpectralPoint O I) :
    ∃ G : IntegralSpectralPoint O (I ⊕ U), ∀ s, G (push Sum.inl s) = F s :=
  let ⟨g, hg, he⟩ := (IntegralClass.padding_pushInl (U := U) O).exists_extension_of_bounds
    IntegralClass.zero_le F.toRingHom F.monotone' (F.exists_lower_bound (U := U))
    (IntegralClass.exists_le_sum_pushInl O)
  ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he⟩

/-- The integral assisted cost of `A` relative to `F` over new parties `U`. -/
@[expose] noncomputable def assisted {O : Subring K} (F : IntegralSpectralPoint O I)
    (A : PartyTensor K (I ⊕ U)) : ℝ≥0 :=
  sSup {r | ∃ (m : ℕ) (s : PartyTensor K I), 0 < m ∧
    IntegralLe O (push Sum.inl s) (A ^ m) ∧ r = F s ^ (m : ℝ)⁻¹}

/-- The integral assisted cost is the least value at `A` attained by an integral extension
of `F`. -/
theorem isLeast_assisted {O : Subring K} (F : IntegralSpectralPoint O I)
    (A : PartyTensor K (I ⊕ U)) :
    IsLeast {r | ∃ G : IntegralSpectralPoint O (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      G A = r} (F.assisted A) := by
  have hset : {r | ∃ G : IntegralSpectralPoint O (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      G A = r} = {r | ∃ g : IntegralClass O (I ⊕ U) →+* ℝ≥0,
        Monotone g ∧ (∀ s, g (IntegralClass.pushInl O U s) = F.toRingHom s) ∧
        g (IntegralClass.mk O A) = r} :=
    Set.ext fun _ => ⟨fun ⟨G, he, hA⟩ => ⟨G.toRingHom, G.monotone', (extends_iff G F).1 he, hA⟩,
      fun ⟨g, hg, he, hA⟩ => ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he, hA⟩⟩
  have hass : F.assisted A =
      SemiringSpectrum.assisted (IntegralClass.pushInl O U) F.toRingHom (IntegralClass.mk O A) := by
    refine congrArg sSup <| Set.ext fun _ => ⟨fun ⟨m, s, hm, hs, hr⟩ =>
      ⟨m, IntegralClass.mk O s, hm,
        IntegralClass.mk_pow O A m ▸ IntegralClass.mk_le_mk_iff.2 hs, hr⟩, ?_⟩
    rintro ⟨m, s, hm, hs, hr⟩
    induction s using Antisymmetrization.ind with | _ s
    exact ⟨m, s, hm, IntegralClass.mk_le_mk_iff.1 ((IntegralClass.mk_pow O A m).symm ▸ hs), hr⟩
  simp only [hset, hass]
  exact (IntegralClass.padding_pushInl (U := U) O).isLeast_assisted_of_bounds
    IntegralClass.zero_le F.toRingHom F.monotone' (F.exists_lower_bound (U := U))
    (IntegralClass.exists_le_sum_pushInl O) _

/-- Integral price extension tested by assisted costs of finite products. -/
theorem exists_extension_iff_assisted {O : Subring K} (F : IntegralSpectralPoint O I) {ι : Type*}
    (X : ι → PartyTensor K (I ⊕ U)) (p : ι → ℝ≥0) :
    (∃ G : IntegralSpectralPoint O (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      ∀ i, G (X i) ≤ p i) ↔
    ∀ (n : ℕ) (w : Fin n → ι), F.assisted (prod fun k => X (w k)) ≤ ∏ k, p (w k) := by
  refine ⟨fun ⟨G, he, hb⟩ n w => ((F.isLeast_assisted _).2 ⟨G, he, rfl⟩).trans ?_,
    fun h => (F.exists_extension_iff X p).2 fun n w s hs => ?_⟩
  · rw [G.map_prod]
    exact Finset.prod_le_prod fun k _ => hb (w k)
  · obtain ⟨G, he, hA⟩ := (F.isLeast_assisted (prod fun k => X (w k))).1
    rw [← he]
    exact (G.monotone hs).trans (hA.trans_le (h n w))

end IntegralSpectralPoint

end IntegralExtension

end Cslib.PartyTensor
