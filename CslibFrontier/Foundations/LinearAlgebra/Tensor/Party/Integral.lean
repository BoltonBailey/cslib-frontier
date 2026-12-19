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
    (LocalMap.select w g).IsIntegral O := by
  intro p y x
  change (if x = g p y then w p y else 0) ∈ O
  split_ifs
  · exact hw p y
  · exact O.zero_mem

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

theorem IntegralLe.refl (O : Subring K) (t : PartyTensor K I) : IntegralLe O t t := by
  refine ⟨LocalMap.select (fun _ _ => (1 : K)) (fun _ x => x),
    LocalMap.IsIntegral.select (fun _ _ => O.one_mem) _, funext fun y => ?_⟩
  simp [LocalMap.eval_select]

theorem IntegralLe.trans {O : Subring K} {r s t : PartyTensor K I}
    (h1 : IntegralLe O r s) (h2 : IntegralLe O s t) : IntegralLe O r t := by
  obtain ⟨L1, hI1, hC1⟩ := h1
  obtain ⟨L2, hI2, hC2⟩ := h2
  exact ⟨L1.comp L2, fun p z x => sum_mem fun y _ => O.mul_mem (hI1 p z y) (hI2 p y x),
    hC2.comp hC1⟩

instance instIsPreorderIntegralLe (O : Subring K) :
    IsPreorder (PartyTensor K I) (IntegralLe O) where
  refl := IntegralLe.refl O
  trans _ _ _ := IntegralLe.trans

/-- Forgetting integrality yields an ordinary tensor restriction. -/
theorem IntegralLe.le {O : Subring K} {s t : PartyTensor K I} (h : IntegralLe O s t) : s ≤ t := by
  obtain ⟨L, -, hC⟩ := h
  exact ⟨L, hC⟩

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
    (hs : IntegralLe O s s') (ht : IntegralLe O t t') : IntegralLe O (s * t) (s' * t') := by
  obtain ⟨Ls, hIs, hCs⟩ := hs
  obtain ⟨Lt, hIt, hCt⟩ := ht
  exact ⟨Ls.parallel Lt, fun p y x => O.mul_mem (hIs p y.1 x.1) (hIt p y.2 x.2), funext fun y =>
    (LocalMap.eval_parallel Ls Lt s'.entry t'.entry y).trans
      (congrArg₂ (· * ·) (congrFun hCs _) (congrFun hCt _))⟩

theorem IntegralLe.push_le_push {O : Subring K} [Fintype J] [DecidableEq J] (π : I → J)
    {s t : PartyTensor K I} (h : IntegralLe O s t) : IntegralLe O (push π s) (push π t) := by
  obtain ⟨L, hI, hC⟩ := h
  exact ⟨L.push π, fun _ y x => prod_mem fun i _ => hI i.val (y i) (x i),
    funext fun y => (LocalMap.eval_push π L t.entry y).trans (congrFun hC _)⟩

theorem IntegralLe.mapEntries {E : Type*} [CommRing E] {R : Subring E} {O : Subring K}
    (φ : E →+* K) (hφ : ∀ x ∈ R, φ x ∈ O) {s t : PartyTensor E I} (h : IntegralLe R s t) :
    IntegralLe O (s.mapEntries φ) (t.mapEntries φ) := by
  obtain ⟨L, hI, hC⟩ := h
  exact ⟨L.map φ, fun p y x => hφ _ (hI p y x),
    funext fun y => (LocalMap.eval_map φ L t.entry y).trans (congrArg φ (congrFun hC y))⟩

/-- A tensor is an integral restriction of a block direct sum iff its array splits as a sum of
integral restrictions of the two summands. -/
theorem integralLe_directSum_iff_exists_add {O : Subring K} {u s t : PartyTensor K I} :
    IntegralLe O u (s.directSum t) ↔
      ∃ v w : (∀ p, u.Index p) → K, (∀ x, u.entry x = v x + w x) ∧
        IntegralLe O (u.withEntry v) s ∧ IntegralLe O (u.withEntry w) t := by
  constructor
  · rintro ⟨L, hI, hC⟩
    let Ls : LocalMap K s.Index u.Index := ⟨fun p => (L.matrix p).submatrix id Sum.inl⟩
    let Lt : LocalMap K t.Index u.Index := ⟨fun p => (L.matrix p).submatrix id Sum.inr⟩
    refine ⟨Ls.eval s.entry, Lt.eval t.entry, fun x => ?_,
      ⟨Ls, fun p y a => hI p y (.inl a), rfl⟩, ⟨Lt, fun p y b => hI p y (.inr b), rfl⟩⟩
    rw [← hC, LocalMap.eval_directSum]
    rfl
  · rintro ⟨v, w, hvw, ⟨Ls, hIs, hCs⟩, ⟨Lt, hIt, hCt⟩⟩
    let Ls' : LocalMap K s.Index u.Index := ⟨Ls.matrix⟩
    let Lt' : LocalMap K t.Index u.Index := ⟨Lt.matrix⟩
    refine ⟨Ls'.copair Lt', fun p y x => ?_, (LocalMap.eval_copair s t Ls' Lt').trans ?_⟩
    · cases x with
      | inl a => simpa [Ls'] using hIs p y a
      | inr b => simpa [Lt'] using hIt p y b
    · funext x
      change Ls.eval s.entry x + Lt.eval t.entry x = u.entry x
      rw [hCs, hCt, hvw]
      rfl

theorem IntegralLe.directSum_le_directSum {O : Subring K} {s s' t t' : PartyTensor K I}
    (hs : IntegralLe O s s') (ht : IntegralLe O t t') :
    IntegralLe O (s.directSum t) (s'.directSum t') := by
  obtain ⟨Ls, hIs, hCs⟩ := hs
  obtain ⟨Lt, hIt, hCt⟩ := ht
  let f : LocalMap K s'.Index (s.directSum t).Index :=
    ⟨fun p => Matrix.of fun y x => match y with | .inl a => Ls.matrix p a x | .inr _ => 0⟩
  let g : LocalMap K t'.Index (s.directSum t).Index :=
    ⟨fun p => Matrix.of fun y x => match y with | .inl _ => 0 | .inr b => Lt.matrix p b x⟩
  refine integralLe_directSum_iff_exists_add.2
    ⟨f.eval s'.entry, g.eval t'.entry, fun y => ?_,
      ⟨f, fun p y x => by cases y with | inl a => exact hIs p a x | inr _ => exact O.zero_mem, rfl⟩,
      ⟨g, fun p y x => by cases y with | inl _ => exact O.zero_mem | inr b => exact hIt p b x, rfl⟩⟩
  dsimp only [directSum]
  congr 1
  · by_cases hl : ∀ i, (y i).isLeft
    · rw [dite_eq_left hl, ← hCs]
      dsimp only [LocalMap.eval]
      refine sum_congr rfl fun x _ => congrArg (· * s'.entry x) (prod_congr rfl fun p _ => ?_)
      conv_rhs => rw [← Sum.inl_getLeft (y p) (hl p)]
      rfl
    · rw [dite_eq_right hl]
      symm
      dsimp only [LocalMap.eval]
      obtain ⟨p, hp⟩ := not_forall.mp hl
      refine sum_eq_zero fun x _ => mul_eq_zero_of_left (prod_eq_zero (mem_univ p) ?_) _
      cases hy : y p with
      | inl a => exact absurd (by simp [hy]) hp
      | inr b => rfl
  · by_cases hr : ∀ i, (y i).isRight
    · rw [dite_eq_left hr, ← hCt]
      dsimp only [LocalMap.eval]
      refine sum_congr rfl fun x _ => congrArg (· * t'.entry x) (prod_congr rfl fun p _ => ?_)
      conv_rhs => rw [← Sum.inr_getRight (y p) (hr p)]
      rfl
    · rw [dite_eq_right hr]
      symm
      dsimp only [LocalMap.eval]
      obtain ⟨p, hp⟩ := not_forall.mp hr
      refine sum_eq_zero fun x _ => mul_eq_zero_of_left (prod_eq_zero (mem_univ p) ?_) _
      cases hy : y p with
      | inl a => rfl
      | inr b => exact absurd (by simp [hy]) hp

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
      (scalar K I c) := by
  refine ⟨⟨fun p => Matrix.of fun y _ => if y = a p then 1 else 0⟩, ?_, funext fun x => ?_⟩
  · intro p y _
    change (if y = a p then (1 : K) else 0) ∈ O
    split_ifs
    · exact O.one_mem
    · exact O.zero_mem
  · change ∑ _ : ∀ _ : I, Unit, (∏ p, if x p = a p then (1 : K) else 0) * c =
      if x = a then c else 0
    rw [Fintype.sum_unique]
    by_cases h : x = a
    · simp [h]
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
      rw [ite_eq_right h, prod_eq_zero (mem_univ p) (ite_eq_right hp), zero_mul]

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
  constructor
  · obtain ⟨v, w, h, hv, hw⟩ :=
      integralLe_directSum_iff_exists_add.1 (IntegralLe.refl O ((s.directSum t).directSum u))
    obtain ⟨v₁, v₂, h', h₁, h₂⟩ := integralLe_directSum_iff_exists_add.1 hv
    refine integralLe_directSum_iff_exists_add.2 ⟨v₁, fun x => v₂ x + w x, fun x => ?_, h₁,
      integralLe_directSum_iff_exists_add.2 ⟨v₂, w, fun _ => rfl, h₂, hw⟩⟩
    rw [h x, show v x = v₁ x + v₂ x from h' x, add_assoc]
  · obtain ⟨v, w, h, hv, hw⟩ :=
      integralLe_directSum_iff_exists_add.1 (IntegralLe.refl O (s.directSum (t.directSum u)))
    obtain ⟨w₁, w₂, h', h₁, h₂⟩ := integralLe_directSum_iff_exists_add.1 hw
    refine integralLe_directSum_iff_exists_add.2 ⟨fun x => v x + w₁ x, w₂, fun x => ?_,
      integralLe_directSum_iff_exists_add.2 ⟨v, w₁, fun _ => rfl, hv, h₁⟩, h₂⟩
    rw [h x, show w x = w₁ x + w₂ x from h' x, add_assoc]

private theorem antisymmRel_integral_mul_directSum (O : Subring K) (s t u : PartyTensor K I) :
    AntisymmRel (IntegralLe O) (s * t.directSum u) ((s * t).directSum (s * u)) :=
  antisymmRel_integral_of_equiv (fun _ => Equiv.prodSumDistrib _ _ _)
    (mul_directSum_entry_equiv s t u)

variable [Nonempty I]

/-- A scalar in `O` is integrally dominated by `1`. -/
theorem integralLe_scalar_one {O : Subring K} {c : K} (hc : c ∈ O) :
    IntegralLe O (scalar K I c) 1 := by
  let p₀ : I := Classical.arbitrary I
  refine IntegralLe.of_map (fun p _ => if p = p₀ then c else 1) (fun p _ => ?_) (fun _ _ => ()) ?_
  · split_ifs
    · exact hc
    · exact O.one_mem
  · intro _
    simp [prod_ite_eq']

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
  constructor
  · obtain ⟨v, w, h, hv, hw⟩ :=
      integralLe_directSum_iff_exists_add.1 (IntegralLe.refl O ((0 : PartyTensor K I).directSum t))
    refine (IntegralLe.of_entry_eq (s := (0 : PartyTensor K I).directSum t)
      (t := ((0 : PartyTensor K I).directSum t).withEntry w)
      (fun _ a => a) fun x => ?_).trans hw
    have hv0 : v x = 0 := entry_eq_zero_of_integralLe_zero hv x
    rw [h x, hv0, zero_add]
    rfl
  · exact integralLe_directSum_iff_exists_add.2 ⟨fun _ => 0, t.entry, fun _ => (zero_add _).symm,
      integralLe_of_entry_eq_zero O (fun _ => rfl) _, IntegralLe.refl O t⟩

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

theorem zero_le {O : Subring K} (x : IntegralClass O I) : 0 ≤ x := by
  induction x using Antisymmetrization.ind
  exact mk_le_mk_iff.2 (integralLe_zero_le O _)

theorem mk_eq_zero {O : Subring K} {t : PartyTensor K I} :
    mk O t = 0 ↔ ∀ x, t.entry x = 0 :=
  ⟨fun h => entry_eq_zero_of_integralLe_zero (mk_eq_mk_iff.1 h).1,
    fun h => mk_eq_mk_iff.2 ⟨integralLe_of_entry_eq_zero O h 0, integralLe_zero_le O t⟩⟩

@[simp, scoped grind =] theorem scalar_zero (O : Subring K) : scalar O I 0 = 0 :=
  mk_eq_zero.2 fun _ => rfl

@[simp, scoped grind =] theorem scalar_pow (O : Subring K) (c : K) (n : ℕ) :
    scalar O I (c ^ n) = scalar O I c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, scalar_mul, ih, pow_succ]

theorem scalar_le_one {O : Subring K} {c : K} (hc : c ∈ O) : scalar O I c ≤ 1 :=
  mk_le_mk_iff.2 (integralLe_scalar_one hc)

@[simp, scoped grind =] theorem mk_prod (O : Subring K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : κ → PartyTensor K I) : mk O (prod b) = ∏ k, mk O (b k) := by
  classical
  have key : ∀ (n : ℕ) (b : Fin n → PartyTensor K I), mk O (prod b) = ∏ k, mk O (b k) := by
    intro n
    induction n with
    | zero =>
      intro b
      rw [Fin.prod_univ_zero, ← mk_one]
      have : ∀ p, Unique ((prod b).Index p) := fun _ => inferInstanceAs (Unique (∀ k : Fin 0, _))
      exact mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv (fun p => Equiv.equivPUnit _) fun y =>
        Fin.prod_univ_zero fun k => (b k).entry fun p => y p k)
    | succ n ih =>
      intro b
      rw [Fin.prod_univ_succ, ← ih, ← mk_mul]
      exact mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv
        (fun p => (Fin.consEquiv fun k => (b k).Index p).symm) fun y => by
          change (∏ k, (b k).entry fun p => y p k) = _
          simp only [mul_entry, prod_entry]
          exact Fin.prod_univ_succ fun k => (b k).entry fun p => y p k)
  let e := Fintype.equivFin κ
  rw [← e.symm.prod_comp, ← key]
  let eIdx (p : I) : (prod b).Index p ≃ (prod fun i => b (e.symm i)).Index p :=
    (Equiv.piCongrLeft (fun k => (b k).Index p) e.symm).symm
  exact mk_eq_mk_iff.2 (antisymmRel_integral_of_equiv eIdx fun y => by
    change (∏ k, (b k).entry fun p => y p k) =
      ∏ i, (b (e.symm i)).entry fun p => (eIdx p (y p)) i
    have happly : ∀ (p : I) (i : Fin (Fintype.card κ)), (eIdx p (y p)) i = y p (e.symm i) :=
      fun _ _ => rfl
    simp only [happly]
    exact (e.symm.prod_comp _).symm)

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
  | empty =>
    rw [sum_empty]
    exact le_of_eq (mk_eq_zero.2 fun x => Finset.sum_empty (f := fun i => f i x))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have hadd := integralLe_table_add (O := O) X (f i) (fun x => ∑ j ∈ s, f j x)
    have hsum : ({ Index := X, entry := fun x => ∑ j ∈ insert i s, f j x } : PartyTensor K I) =
        { Index := X, entry := f i + fun x => ∑ j ∈ s, f j x } := by
      congr 1; funext x; exact sum_insert hi
    rw [hsum]
    exact (mk_le_mk_iff.2 hadd).trans (add_le_add_right ih _)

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

theorem forget_mono (O : Subring K) : Monotone (forget (K := K) (I := I) O) := by
  intro x y h
  induction x using Antisymmetrization.ind
  induction y using Antisymmetrization.ind
  exact toAntisymmetrization_le_toAntisymmetrization_iff.2 (mk_le_mk_iff.1 h).le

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
    (hO : (algebraMap E K).range ≤ O) : Monotone (fromBase (I := I) hO) := by
  intro x y h
  induction x using Antisymmetrization.ind
  induction y using Antisymmetrization.ind
  exact mk_le_mk_iff.2 ((integralLe_top_iff.2
    (toAntisymmetrization_le_toAntisymmetrization_iff.1 h)).mapEntries _ fun a _ => hO ⟨a, rfl⟩)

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
      ∃ v : ∀ u, A.Index (.inr u) → K, (∀ u y, v u y ∈ O) ∧ IntegralLe O s (A.close v) := by
  constructor
  · rintro ⟨L, hI, hC⟩
    let old (i : I) (a : s.Index i) : (push Sum.inl s).Index (.inl (β := U) i) :=
      fun j => (Sum.inl_injective j.property).symm ▸ a
    let new (u : U) : (push Sum.inl s).Index (.inr u) :=
      fun j => (Sum.inl_ne_inr j.property).elim
    refine ⟨fun u => L.matrix (.inr u) (new u), fun u y => hI (.inr u) (new u) y,
      ⟨fun i => (L.matrix (.inl i)).submatrix (old i) id⟩,
      fun i y x => hI (.inl i) (old i y) x, funext fun x => ?_⟩
    let y := (Equiv.sumPiEquivProdPi (push Sum.inl s).Index).symm (fun i => old i (x i), new)
    exact (LocalMap.eval_sum_type L A.entry y).symm.trans (congrFun hC y)
  · rintro ⟨v, hv, L, hI, hC⟩
    refine ⟨⟨fun q => match q with
      | .inl i => (L.matrix i).submatrix (fun b => b ⟨i, rfl⟩) id
      | .inr u => Matrix.of fun _ => v u⟩, ?_, funext fun x => ?_⟩
    · intro q y x
      cases q with
      | inl i => exact hI i (y ⟨i, rfl⟩) x
      | inr u => exact hv u x
    · rw [LocalMap.eval_sum_type]
      exact congrFun hC (fun i => x (.inl i) ⟨i, rfl⟩)

omit [DecidableEq I] in
private theorem close_guarded_branch {β γ : I ⊕ U → Type} [∀ q, Fintype (β q)]
    [∀ q, Fintype (γ q)] (v : ∀ u, γ (.inr u) → K) (inc : ∀ q, β q → γ q)
    (hinj : ∀ q, Function.Injective (inc q)) (pred : ∀ q, γ q → Bool)
    (get : ∀ q (c : γ q), pred q c = true → β q)
    (hinc : ∀ q (b : β q), pred q (inc q b) = true)
    (hget : ∀ q (c : γ q) (h : pred q c = true), inc q (get q c h) = c)
    (f : (∀ q, β q) → K) (x : ∀ i, γ (.inl i)) :
    ∑ y : ∀ u, γ (.inr u), (∏ u, v u (y u)) *
        (if h : ∀ q, pred q ((Equiv.sumPiEquivProdPi γ).symm (x, y) q) = true then
          f fun q => get q _ (h q) else 0) =
      if h : ∀ i, pred (.inl i) (x i) = true then
        ∑ y : ∀ u, β (.inr u), (∏ u, v u (inc (.inr u) (y u))) *
          f ((Equiv.sumPiEquivProdPi β).symm (fun i => get (.inl i) (x i) (h i), y))
      else 0 := by
  classical
  by_cases hl : ∀ i, pred (.inl i) (x i) = true
  · rw [dite_eq_left hl]
    symm
    refine sum_of_injOn (fun y u => inc (.inr u) (y u))
      (fun _ _ _ _ h => funext fun u => hinj (.inr u) (congrFun h u))
      (fun _ _ => mem_univ _) (fun y _ hy => ?_) (fun y _ => ?_)
    · split_ifs with h
      · exact (hy ⟨fun u => get (.inr u) (y u) (h (.inr u)), mem_univ _,
          funext fun u => hget (.inr u) (y u) (h (.inr u))⟩).elim
      · exact mul_zero _
    · split_ifs with h
      · congr 2
        funext q
        cases q with
        | inl i => rfl
        | inr u => exact hinj (.inr u) (by rw [hget]; rfl)
      · exact (h fun q => by
          cases q with | inl i => exact hl i | inr u => exact hinc (.inr u) _).elim
  · rw [dite_eq_right hl]
    refine sum_eq_zero fun y _ => ?_
    split_ifs with h
    · exact (hl fun i => h (.inl i)).elim
    · exact mul_zero _

omit [DecidableEq I] in
private theorem close_directSum_entry (A B : PartyTensor K (I ⊕ U))
    (v : ∀ u, (A.directSum B).Index (.inr u) → K)
    (x : ∀ i, (A.directSum B).Index (.inl i)) :
    ((A.directSum B).close v).entry x =
      ((A.close fun u y => v u (.inl y)).directSum
        (B.close fun u y => v u (.inr y))).entry x := by
  dsimp only [close, directSum]
  simp only [mul_add, sum_add_distrib]
  exact congrArg₂ (· + ·)
    (close_guarded_branch v (fun _ => Sum.inl) (fun _ => Sum.inl_injective)
      (fun _ => Sum.isLeft) (fun _ => Sum.getLeft) (fun _ _ => rfl) (fun _ => Sum.inl_getLeft)
      A.entry x)
    (close_guarded_branch v (fun _ => Sum.inr) (fun _ => Sum.inr_injective)
      (fun _ => Sum.isRight) (fun _ => Sum.getRight) (fun _ _ => rfl) (fun _ => Sum.inr_getRight)
      B.entry x)

private theorem integralLe_close_push_inl_mul {O : Subring K} (a : PartyTensor K I)
    (x : PartyTensor K (I ⊕ U)) (v : ∀ u, (push Sum.inl a * x).Index (.inr u) → K)
    (hv : ∀ u y, v u y ∈ O) :
    ∃ w : ∀ u, x.Index (.inr u) → K, (∀ u y, w u y ∈ O) ∧
      IntegralLe O ((push Sum.inl a * x).close v) (a * x.close w) :=
  ⟨fun u b => v u (fun j => (Sum.inl_ne_inr j.property).elim, b), fun u b => hv u (_, b),
    IntegralLe.of_entry_eq (fun i c => (c.1 ⟨i, rfl⟩, c.2)) (close_push_inl_mul_entry a x v)⟩

private theorem antisymmRel_integral_push_push {O : Subring K} {J L : Type}
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (π : J → L) (σ : I → J) (t : PartyTensor K I) :
    AntisymmRel (IntegralLe O) (push π (push σ t)) (push (π ∘ σ) t) := by
  let e (l : L) : (push π (push σ t)).Index l ≃ (push (π ∘ σ) t).Index l :=
    { toFun := fun f i => f ⟨σ i.val, i.property⟩ ⟨i.val, rfl⟩
      invFun := fun g j i => g ⟨i.val, (congrArg π i.property).trans j.property⟩
      left_inv := fun f => funext fun j => funext fun i => by
        rcases j with ⟨j, hj⟩
        rcases i with ⟨i, hi⟩
        dsimp only at hi ⊢
        subst hi
        rfl
      right_inv := fun _ => rfl }
  exact antisymmRel_integral_of_equiv e fun _ => rfl

private theorem antisymmRel_integral_push_id {O : Subring K} (t : PartyTensor K I) :
    AntisymmRel (IntegralLe O) (push id t) t :=
  antisymmRel_integral_of_equiv
    (fun i => Equiv.piUnique fun j : {j : I // j = i} => t.Index j.val) fun _ => rfl

private theorem antisymmRel_integral_push_mul {O : Subring K} {J : Type} [Fintype J] [DecidableEq J]
    (π : I → J) (s t : PartyTensor K I) :
    AntisymmRel (IntegralLe O) (push π (s * t)) (push π s * push π t) :=
  antisymmRel_integral_of_equiv (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => rfl

private theorem integralLe_push_directSum {O : Subring K} {J : Type} [Fintype J] [DecidableEq J]
    (π : I → J) (s t : PartyTensor K I) :
    IntegralLe O (push π (s.directSum t)) ((push π s).directSum (push π t)) := by
  obtain ⟨v, w, hvw, hv, hw⟩ :=
    integralLe_directSum_iff_exists_add.1 (IntegralLe.refl O (s.directSum t))
  refine integralLe_directSum_iff_exists_add.2
    ⟨(push π ((s.directSum t).withEntry v)).entry, (push π ((s.directSum t).withEntry w)).entry,
      fun x => hvw _, hv.push_le_push π, hw.push_le_push π⟩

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
  refine ⟨Fintype.card (∀ q, t.Index q), fun k => scalar O I (t.entry (e.symm k)),
    (mk_le_sum_scalars O t).trans ?_⟩
  rw [← e.symm.sum_comp]
  exact le_of_eq (sum_congr rfl fun k _ => (pushInl_scalar O _).symm)

/-- `pushInl` is a padding on the ordered integral restriction semirings. -/
theorem padding_pushInl [Nonempty I] (O : Subring K) :
    SemiringSpectrum.Padding (pushInl (K := K) (I := I) O U) where
  apply_zero := by
    rw [← mk_zero, pushInl_mk]
    exact mk_eq_zero.2 fun _ => rfl
  apply_one := by
    rw [← mk_one, pushInl_mk]
    exact mk_eq_mk_iff.2 (antisymmRel_integral_push_scalar O Sum.inl 1)
  le_iff s t := by
    induction s using Antisymmetrization.ind
    induction t using Antisymmetrization.ind
    let π : I ⊕ U → I := Sum.elim id fun _ => Classical.arbitrary I
    have retract (a : PartyTensor K I) : AntisymmRel (IntegralLe O) (push π (push Sum.inl a)) a :=
      (antisymmRel_integral_push_push π Sum.inl a).trans (antisymmRel_integral_push_id a)
    exact ⟨fun h => (retract _).2.trans (((mk_le_mk_iff.1 h).push_le_push π).trans (retract _).1),
      fun h => mk_le_mk_iff.2 ((mk_le_mk_iff.1 h).push_le_push Sum.inl)⟩
  apply_mul s t := by
    induction s using Antisymmetrization.ind
    induction t using Antisymmetrization.ind
    exact mk_eq_mk_iff.2 (antisymmRel_integral_push_mul Sum.inl _ _)
  apply_add_le s t := by
    induction s using Antisymmetrization.ind
    induction t using Antisymmetrization.ind
    exact mk_le_mk_iff.2 (integralLe_push_directSum Sum.inl _ _)
  exists_of_le_add {s x y} h := by
    induction s using Antisymmetrization.ind with | _ s
    induction x using Antisymmetrization.ind with | _ A
    induction y using Antisymmetrization.ind with | _ B
    obtain ⟨v, hv, hle⟩ := integralLe_push_inl_iff.1 (mk_le_mk_iff.1 h)
    have hcl : IntegralLe O ((A.directSum B).close v)
        ((A.close fun u y => v u (.inl y)).directSum (B.close fun u y => v u (.inr y))) :=
      IntegralLe.of_entry_eq (fun _ a => a) (close_directSum_entry A B v)
    exact ⟨mk O (A.close fun u y => v u (.inl y)), mk O (B.close fun u y => v u (.inr y)),
      mk_le_mk_iff.2 (integralLe_push_inl_iff.2 ⟨_, fun u y => hv u (.inl y), IntegralLe.refl O _⟩),
      mk_le_mk_iff.2 (integralLe_push_inl_iff.2 ⟨_, fun u y => hv u (.inr y), IntegralLe.refl O _⟩),
      mk_le_mk_iff.2 (hle.trans hcl)⟩
  exists_of_le_mul {s a x} h := by
    induction s using Antisymmetrization.ind with | _ s
    induction a using Antisymmetrization.ind with | _ a
    induction x using Antisymmetrization.ind with | _ x
    obtain ⟨v, hv, hle⟩ := integralLe_push_inl_iff.1 (mk_le_mk_iff.1 h)
    obtain ⟨w, hw, hcl⟩ := integralLe_close_push_inl_mul a x v hv
    exact ⟨mk O (x.close w),
      mk_le_mk_iff.2 (integralLe_push_inl_iff.2 ⟨w, hw, IntegralLe.refl O _⟩),
      mk_le_mk_iff.2 (hle.trans hcl)⟩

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
    0 < F (PartyTensor.scalar K I c) := by
  apply pos_iff_ne_zero.mpr
  intro h0
  have h1 := congrArg F.toRingHom (IntegralClass.scalar_mul O c c⁻¹)
  rw [mul_inv_cancel₀ hc, IntegralClass.scalar_one, _root_.map_one, _root_.map_mul] at h1
  change (1 : ℝ≥0) = F (PartyTensor.scalar K I c) * F (PartyTensor.scalar K I c⁻¹) at h1
  rw [h0, zero_mul] at h1
  exact one_ne_zero h1

private theorem exists_lower_bound {O : Subring K} (F : IntegralSpectralPoint O I)
    (x : IntegralClass O (I ⊕ U)) (hx : x ≠ 0) :
    ∃ s : IntegralClass O I, IntegralClass.pushInl O U s ≤ x ∧ 0 < F.toRingHom s := by
  induction x using Antisymmetrization.ind with | _ t
  obtain ⟨a, ha⟩ := not_forall.1 (mt IntegralClass.mk_eq_zero.2 hx)
  refine ⟨IntegralClass.scalar O I (t.entry a), ?_, F.apply_scalar_pos ha⟩
  rw [IntegralClass.pushInl_scalar]
  exact IntegralClass.scalar_entry_le O t a

private theorem extends_iff {O : Subring K} (G : IntegralSpectralPoint O (I ⊕ U))
    (F : IntegralSpectralPoint O I) :
    (∀ s, G (push Sum.inl s) = F s) ↔
      ∀ s, G.toRingHom (IntegralClass.pushInl O U s) = F.toRingHom s := by
  constructor
  · intro h s
    induction s using Antisymmetrization.ind
    exact h _
  · exact fun h s => h (IntegralClass.mk O s)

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
  have hcore := (IntegralClass.padding_pushInl (K := K) (I := I) (U := U) O).extension_iff_of_bounds
    IntegralClass.zero_le F.toRingHom F.monotone' (F.exists_lower_bound (U := U))
    (IntegralClass.exists_le_sum_pushInl O) (fun i => IntegralClass.mk O (X i)) p
  have htests : (∀ w : List ι, ∀ s, IntegralClass.pushInl O U s ≤
        (w.map fun i => IntegralClass.mk O (X i)).prod → F.toRingHom s ≤ (w.map p).prod) ↔
      ∀ (n : ℕ) (w : Fin n → ι) (s : PartyTensor K I),
        IntegralLe O (push Sum.inl s) (prod fun k => X (w k)) → F s ≤ ∏ k, p (w k) := by
    constructor
    · intro h n w s hs
      have h1 := h (List.ofFn w) (IntegralClass.mk O s) (by
        rw [List.map_ofFn, List.prod_ofFn]
        change IntegralClass.pushInl O U (IntegralClass.mk O s) ≤ ∏ k, IntegralClass.mk O (X (w k))
        rw [← IntegralClass.mk_prod]
        exact IntegralClass.mk_le_mk_iff.2 hs)
      simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_apply] using h1
    · intro h w s hs
      induction s using Antisymmetrization.ind with | _ s
      obtain ⟨n, f, rfl⟩ : ∃ (n : ℕ) (f : Fin n → ι), List.ofFn f = w := ⟨_, _, List.ofFn_get w⟩
      rw [List.map_ofFn, List.prod_ofFn] at hs
      change IntegralClass.pushInl O U (IntegralClass.mk O s) ≤ ∏ k, IntegralClass.mk O (X (f k))
        at hs
      rw [← IntegralClass.mk_prod] at hs
      rw [List.map_ofFn, List.prod_ofFn]
      exact h n f s (IntegralClass.mk_le_mk_iff.1 hs)
  rw [← htests, ← hcore]
  exact ⟨fun ⟨G, he, hb⟩ => ⟨G.toRingHom, G.monotone', (extends_iff G F).1 he, hb⟩,
    fun ⟨g, hg, he, hb⟩ => ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he, hb⟩⟩

/-- An integral restriction of a `0`-fold product dominates `s` only when `F s ≤ 1`. -/
theorem apply_le_one_of_integralLe_prod_zero {O : Subring K} (F : IntegralSpectralPoint O I)
    {b : Fin 0 → PartyTensor K (I ⊕ U)} {s : PartyTensor K I}
    (hs : IntegralLe O (push Sum.inl s) (prod b)) : F s ≤ 1 := by
  have h1 : IntegralLe O (push Sum.inl s) (push Sum.inl (1 : PartyTensor K I)) :=
    hs.trans (IntegralLe.of_entry_eq (fun _ _ _ => ()) fun y =>
      Fin.prod_univ_zero fun k : Fin 0 => (b k).entry fun p => y p k)
  have hle := ((IntegralClass.padding_pushInl (U := U) O).le_iff (IntegralClass.mk O s) 1).1
    (IntegralClass.mk_le_mk_iff.2 h1)
  exact (F.monotone' hle).trans_eq F.toRingHom.map_one

variable (U) in
/-- Every integral spectral point over a field extends to new parties. -/
theorem exists_extension {O : Subring K} (F : IntegralSpectralPoint O I) :
    ∃ G : IntegralSpectralPoint O (I ⊕ U), ∀ s, G (push Sum.inl s) = F s := by
  obtain ⟨g, hg, he⟩ :=
    (IntegralClass.padding_pushInl (K := K) (I := I) (U := U) O).exists_extension_of_bounds
      IntegralClass.zero_le F.toRingHom F.monotone' (F.exists_lower_bound (U := U))
      (IntegralClass.exists_le_sum_pushInl O)
  exact ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he⟩

/-- The integral assisted cost of `A` relative to `F` over new parties `U`. -/
@[expose] noncomputable def assisted {O : Subring K} (F : IntegralSpectralPoint O I)
    (A : PartyTensor K (I ⊕ U)) : ℝ≥0 :=
  sSup {r | ∃ (m : ℕ) (s : PartyTensor K I), 0 < m ∧
    IntegralLe O (push Sum.inl s) (A ^ m) ∧ r = F s ^ (m : ℝ)⁻¹}

private theorem assisted_eq {O : Subring K} (F : IntegralSpectralPoint O I)
    (A : PartyTensor K (I ⊕ U)) :
    F.assisted A =
      SemiringSpectrum.assisted (IntegralClass.pushInl O U) F.toRingHom (IntegralClass.mk O A) := by
  unfold assisted SemiringSpectrum.assisted
  congr 1
  ext r
  constructor
  · rintro ⟨m, s, hm, hs, rfl⟩
    refine ⟨m, IntegralClass.mk O s, hm, ?_, rfl⟩
    rw [IntegralClass.pushInl_mk, ← IntegralClass.mk_pow]
    exact IntegralClass.mk_le_mk_iff.2 hs
  · rintro ⟨m, s, hm, hs, rfl⟩
    induction s using Antisymmetrization.ind with | _ s
    change IntegralClass.pushInl O U (IntegralClass.mk O s) ≤ IntegralClass.mk O A ^ m at hs
    rw [IntegralClass.pushInl_mk, ← IntegralClass.mk_pow, IntegralClass.mk_le_mk_iff] at hs
    exact ⟨m, s, hm, hs, rfl⟩

/-- The integral assisted cost is the least value at `A` attained by an integral extension
of `F`. -/
theorem isLeast_assisted {O : Subring K} (F : IntegralSpectralPoint O I)
    (A : PartyTensor K (I ⊕ U)) :
    IsLeast {r | ∃ G : IntegralSpectralPoint O (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      G A = r} (F.assisted A) := by
  have hset : {r | ∃ G : IntegralSpectralPoint O (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      G A = r} = {r | ∃ g : IntegralClass O (I ⊕ U) →+* ℝ≥0,
        Monotone g ∧ (∀ s, g (IntegralClass.pushInl O U s) = F.toRingHom s) ∧
        g (IntegralClass.mk O A) = r} := by
    ext r
    exact ⟨fun ⟨G, he, hA⟩ => ⟨G.toRingHom, G.monotone', (extends_iff G F).1 he, hA⟩,
      fun ⟨g, hg, he, hA⟩ => ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he, hA⟩⟩
  rw [hset, assisted_eq]
  exact (IntegralClass.padding_pushInl (U := U) O).isLeast_assisted_of_bounds
    IntegralClass.zero_le F.toRingHom F.monotone' (F.exists_lower_bound (U := U))
    (IntegralClass.exists_le_sum_pushInl O) _

/-- Integral price extension tested by assisted costs of finite products. -/
theorem exists_extension_iff_assisted {O : Subring K} (F : IntegralSpectralPoint O I) {ι : Type*}
    (X : ι → PartyTensor K (I ⊕ U)) (p : ι → ℝ≥0) :
    (∃ G : IntegralSpectralPoint O (I ⊕ U), (∀ s, G (push Sum.inl s) = F s) ∧
      ∀ i, G (X i) ≤ p i) ↔
    ∀ (n : ℕ) (w : Fin n → ι), F.assisted (prod fun k => X (w k)) ≤ ∏ k, p (w k) := by
  have hcore := (IntegralClass.padding_pushInl (U := U) O).assisted_extension_iff_of_bounds
    IntegralClass.zero_le F.toRingHom F.monotone' (F.exists_lower_bound (U := U))
    (IntegralClass.exists_le_sum_pushInl O) (fun i => IntegralClass.mk O (X i)) p
  have htests : (∀ w : List ι, SemiringSpectrum.assisted (IntegralClass.pushInl O U) F.toRingHom
        (w.map fun i => IntegralClass.mk O (X i)).prod ≤ (w.map p).prod) ↔
      ∀ (n : ℕ) (w : Fin n → ι), F.assisted (prod fun k => X (w k)) ≤ ∏ k, p (w k) := by
    constructor
    · intro h n w
      simpa only [assisted_eq, IntegralClass.mk_prod, List.map_ofFn, List.prod_ofFn,
        Function.comp_apply] using h (List.ofFn w)
    · intro h w
      obtain ⟨n, f, rfl⟩ : ∃ (n : ℕ) (f : Fin n → ι), List.ofFn f = w := ⟨_, _, List.ofFn_get w⟩
      simpa only [assisted_eq, IntegralClass.mk_prod, List.map_ofFn, List.prod_ofFn,
        Function.comp_apply] using h n f
  rw [← htests, ← hcore]
  exact ⟨fun ⟨G, he, hb⟩ => ⟨G.toRingHom, G.monotone', (extends_iff G F).1 he, hb⟩,
    fun ⟨g, hg, he, hb⟩ => ⟨⟨g, hg⟩, (extends_iff ⟨g, hg⟩ F).2 he, hb⟩⟩

end IntegralSpectralPoint

end IntegralExtension

end Cslib.PartyTensor
