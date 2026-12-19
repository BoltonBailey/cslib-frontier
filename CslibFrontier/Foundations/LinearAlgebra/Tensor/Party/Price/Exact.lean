/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixRank
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Placed

/-!
# Exact wire prices, prices in bits, two-site cuts, and spectral spaces

A binary wire in the spectral spaces of [OpenAI2026EuclideanSpectrum, §2.2] costs exactly the
distance between its endpoints (`HasExactWirePrices`). This extra condition on a priced space puts
its distance in the existing cone of prices. The price in bits (`priceBits`) gives the zero tensor
value `⊥` and converts the natural logarithm used by `PricedSpace.price` to base-two logarithm.

`twoSite` constructs the two-point metric space cut model from
[OpenAI2026EuclideanSpectrum, §§2.1–2.2], pricing a nonzero tensor by site distance times
`log₂ rank`. The same price formula holds on any pair of sites in a space with exact
wire prices (`HasExactWirePrices.priceBits_cut`). We deduce it here from the classification
of two-party points. `Cslib.PartyTensor.SpectralSpace` formalizes the spectral-space axioms of
[OpenAI2026HamiltonianPermanent, Section 2.1] (with cover subadditivity, pseudometric placements,
and real price zero on the zero array) and builds a `PricedSpace` with exact
wire prices (`SpectralSpace.toPricedSpace`).

## Main definitions

* `Cslib.PartyTensor.PricedSpace.HasExactWirePrices`, `Cslib.PartyTensor.PricedSpace.priceBits`
* `Cslib.PartyTensor.PricedSpace.twoSite`
* `Cslib.PartyTensor.SpectralSpace`, `Cslib.PartyTensor.SpectralSpace.toPricedSpace`

## Main results

* `Cslib.PartyTensor.PricedSpace.twoSite_hasExactWirePrices`,
  `Cslib.PartyTensor.PricedSpace.HasExactWirePrices.priceBits_cut`,
  `Cslib.PartyTensor.PricedSpace.twoSite_point_isAdditive_iff`
* `Cslib.PartyTensor.SpectralSpace.toPricedSpace_hasExactWirePrices`,
  `Cslib.PartyTensor.SpectralSpace.delta_mul_log_unit`,
  `Cslib.PartyTensor.SpectralSpace.price_unit_two`
* `Cslib.PartyTensor.SpectralSpace.delta_mono`: the rate increases under inclusion of supports
* `Cslib.PartyTensor.SpectralSpace.delta_image_le_sum_path_dist`: path-length upper bound on
  `S.delta`

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 2.1 and
  Lemma 2.1][OpenAI2026HamiltonianPermanent]
* [OpenAI, *Euclidean spectrum*][OpenAI2026EuclideanSpectrum], §§2.1–2.2
-/

public section

namespace Cslib.PartyTensor.PricedSpace

variable {K : Type*} [Field K] {X : Type*} [PseudoMetricSpace X] (P : PricedSpace K X)
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The scaled exponent of every binary wire equals its distance, including coincident ends. -/
structure HasExactWirePrices : Prop where
  /-- A binary wire costs the distance between its two sites. -/
  wire_eq_dist : ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (a b : I),
    P.scale z * (P.point z).wireExponent a b = dist (z a) (z b)

/-- Exact wire calibration puts the distance itself in the cone of spectral prices. -/
theorem HasExactWirePrices.isPrice_dist {P : PricedSpace K X} (h : P.HasExactWirePrices) :
    IsPrice K (dist : X → X → ℝ) := by
  apply isPrice_of_finset
  intro S
  classical
  let e := Fintype.equivFin S
  let z := Subtype.val ∘ e.symm
  simpa only [h.wire_eq_dist z, z, Function.comp_apply, Equiv.symm_apply_apply] using
    (((isPrice_wireExponent (P.point z)).smul (P.scale_nonneg z)).comp e)

/-- A positive-dimensional wire costs its length times the logarithm of its dimension. -/
theorem HasExactWirePrices.price_wire {P : PricedSpace K X} (h : P.HasExactWirePrices)
    (z : I → X) (a b : I) {n : ℕ} (hn : 0 < n) :
    P.price z (wire K n a b) = dist (z a) (z b) * Real.log n := by
  rw [price, (P.point z).apply_wire a b hn, Real.log_rpow (Nat.cast_pos.mpr hn), ← mul_assoc,
    h.wire_eq_dist z]

open Classical in
/-- Price measured in bits. A zero array has price minus infinity. -/
@[expose] noncomputable def priceBits (z : I → X) (t : PartyTensor K I) : WithBot ℝ :=
  if ∃ x, t.entry x ≠ 0 then ↑(P.price z t / Real.log 2) else ⊥

/-- Precisely the zero array has price minus infinity. This also covers empty index types. -/
theorem priceBits_eq_bot_iff (z : I → X) (t : PartyTensor K I) :
    P.priceBits z t = ⊥ ↔ ∀ x, t.entry x = 0 := by
  classical
  by_cases h : ∃ x, t.entry x ≠ 0
  · obtain ⟨x, hx⟩ := h
    simp [priceBits, show ∃ y, t.entry y ≠ 0 from ⟨x, hx⟩, show ¬ ∀ y, t.entry y = 0 from
      fun h => hx (h x)]
  · simpa [priceBits, h] using not_exists.mp h

/-- Regrouping the legs or adding an unoccupied site preserves the extended price in bits. -/
theorem priceBits_push (z : I → X) (π : J → I) (t : PartyTensor K J) :
    P.priceBits z (push π t) = P.priceBits (z ∘ π) t := by
  classical
  simp only [priceBits, exists_push_entry_ne_zero_iff, P.price_push]

/-- A nonzero tensor all of whose legs are at one site costs zero bits. -/
theorem priceBits_const (a : X) {t : PartyTensor K I} {x : ∀ i, t.Index i} (h : t.entry x ≠ 0) :
    P.priceBits (fun _ => a) t = 0 := by
  classical
  simp [priceBits, P.price_const a h, show ∃ y, t.entry y ≠ 0 from ⟨x, h⟩]

/-- A positive-dimensional wire costs its length times the number of bits in its label. -/
theorem HasExactWirePrices.priceBits_wire {P : PricedSpace K X} (h : P.HasExactWirePrices)
    (z : I → X) (a b : I) {n : ℕ} (hn : 0 < n) :
    P.priceBits z (wire K n a b) = ↑(dist (z a) (z b) * Real.logb 2 n) := by
  classical
  have hw : ∃ x, (wire K n a b).entry x ≠ 0 := by
    refine ⟨fun _ _ => ⟨0, hn⟩, ?_⟩
    change (unit K (Fin 2) n).entry (fun _ => ⟨0, hn⟩) ≠ 0
    simp [unit_entry]
  simp only [priceBits, ite_eq_left hw, h.price_wire z a b hn, Real.logb, mul_div_assoc]

/-- In any space with exact wire prices, placing the legs of a nonzero tensor at two
sites costs their distance times the base-two logarithm of its flattening rank. Both
sites may coincide and either fiber of the cut may be empty. -/
theorem HasExactWirePrices.priceBits_cut {P : PricedSpace K X} (h : P.HasExactWirePrices)
    (z : Fin 2 → X) (π : I → Fin 2) {t : PartyTensor K I} {x : ∀ i, t.Index i}
    (hx : t.entry x ≠ 0) :
    P.priceBits (z ∘ π) t =
      ↑(dist (z 0) (z 1) * Real.logb 2 ((push π t).toMatrix.rank : ℝ)) := by
  classical
  have hn := push_entry_ne_zero π hx
  have hr : 0 < (push π t).toMatrix.rank := by
    apply (Nat.cast_pos (α := ℝ)).mp
    rw [← SpectralPoint.matrixRank_apply]
    exact zero_lt_one.trans_le ((SpectralPoint.matrixRank K).toUpperFunctional.one_le hn)
  rw [← priceBits_push, priceBits, ite_eq_left ⟨_, hn⟩, price, SpectralPoint.apply_two,
    ite_eq_right hr.ne', Real.log_rpow (Nat.cast_pos.mpr hr), ← mul_assoc, h.wire_eq_dist,
    Real.logb, mul_div_assoc]

end Cslib.PartyTensor.PricedSpace

namespace Cslib.PartyTensor.PricedSpace

section TwoSite

variable {K : Type*} [Field K] {X : Type*} [MetricSpace X]

private theorem dist_mul_wireExponent (e : X ≃ Fin 2) (a b : X) :
    dist (e.symm 0) (e.symm 1) * (SpectralPoint.matrixRank K).wireExponent (e a) (e b) =
      dist a b := by
  obtain ⟨i, rfl⟩ := e.symm.surjective a
  obtain ⟨j, rfl⟩ := e.symm.surjective b
  simp only [Equiv.apply_symm_apply, SpectralPoint.matrixRank_wireExponent]
  fin_cases i <;> fin_cases j <;> simp [dist_comm]

/-- Group the legs by their site and evaluate the matrix-rank point at scale equal to the
distance between the two sites. Empty fibers give one-dimensional matrix indices. -/
noncomputable def twoSite (K : Type*) [Field K] (e : X ≃ Fin 2) : PricedSpace K X where
  point z := (SpectralPoint.matrixRank K).pull (e ∘ z)
  scale _ := dist (e.symm 0) (e.symm 1)
  scale_nonneg _ := dist_nonneg
  price_push' z π t := by
    simp only [SpectralPoint.pull_apply, (SpectralPoint.matrixRank K).congr
      (antisymmRel_push_push (e ∘ z) π t)]
    rfl
  wire_le z a b := by
    rw [SpectralPoint.pull_wireExponent]
    exact (dist_mul_wireExponent (K := K) e (z a) (z b)).le

/-- The point attached to a placement in the two-site price model adds on block direct sums
exactly when the placement uses both sites. -/
theorem twoSite_point_isAdditive_iff (e : X ≃ Fin 2) {I : Type} [Fintype I] [DecidableEq I]
    (z : I → X) : ((twoSite K e).point z).IsAdditive ↔ Function.Surjective z :=
  (SpectralPoint.matrixRank_pull_isAdditive_iff (e ∘ z)).trans
    (Function.Surjective.of_comp_iff' e.bijective z)

/-- The metric of the two sites is realized exactly on every finite placement. -/
theorem twoSite_hasExactWirePrices (e : X ≃ Fin 2) : (twoSite K e).HasExactWirePrices := by
  constructor
  intro I _ _ z a b
  change _ * ((SpectralPoint.matrixRank K).pull (e ∘ z)).wireExponent a b = _
  rw [SpectralPoint.pull_wireExponent]
  exact dist_mul_wireExponent (K := K) e (z a) (z b)

end TwoSite

end Cslib.PartyTensor.PricedSpace

namespace Cslib.PartyTensor

open Finset

/-- A *spectral space* after [OpenAI2026HamiltonianPermanent, Section 2.1]: a pseudometric
space with multiplicative upper functionals on finite placements and a rate `δ(A)` for each
finite set. The functionals are normalized on unit tensors whenever the rate is positive.
The price at `z` is `δ(A) log φ_z` for the set `A` of occupied sites. Prices of nonzero arrays
agree after grouping legs or adding one-dimensional slots. The rate of two points is their
distance, and the empty set has rate `0`. -/
structure SpectralSpace (K : Type*) [Field K] (X : Type*) [PseudoMetricSpace X]
    [DecidableEq X] where
  /-- The spectral point on the tensors over a finite family of points. -/
  point : ∀ {I : Type} [Fintype I] [DecidableEq I], (I → X) → SpectralPoint K I
  /-- The rate `δ(A)` of a finite set of points. -/
  delta : Finset X → ℝ
  /-- Rates are nonnegative. -/
  delta_nonneg : ∀ A, 0 ≤ delta A
  /-- The empty placement has rate zero. -/
  delta_empty : delta ∅ = 0
  /-- A wire costs its length: `δ({a, b}) = d(a, b)`. -/
  delta_pair : ∀ a b : X, delta {a, b} = dist a b
  /-- On a support of positive rate the spectral point is normalized on unit tensors. -/
  point_unit : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (z : I → X),
    0 < delta (univ.image z) → ∀ n : ℕ, 1 ≤ n → point z (unit K I n) = n
  /-- Prices agree after grouping legs at their points or adding one-dimensional slots. -/
  price_push : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (z : I → X) (π : J → I) (t : PartyTensor K J) (y : ∀ j, t.Index j), t.entry y ≠ 0 →
    delta (univ.image z) * Real.log (point z (push π t)) =
      delta (univ.image (z ∘ π)) * Real.log (point (z ∘ π) t)

namespace SpectralSpace

variable {K : Type*} [Field K] {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
  (S : SpectralSpace K X)

/-- A single site has diagonal rate zero. -/
theorem delta_singleton (x : X) : S.delta {x} = 0 := by
  simpa using S.delta_pair x x

omit [PseudoMetricSpace X] in
private theorem image_pair (a b : X) : (univ : Finset (Fin 2)).image ![a, b] = {a, b} := by
  ext c
  simp [Fin.exists_fin_two, eq_comm]

/-- The logarithmic price of a unit tensor is its support rate times the logarithm of
the unit size, including supports of zero rate. -/
theorem delta_mul_log_unit {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (n : ℕ)
    (hn : 1 ≤ n) : S.delta (univ.image z) * Real.log (S.point z (unit K I n)) =
      S.delta (univ.image z) * Real.log n := by
  rcases (S.delta_nonneg (univ.image z)).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · have : Nonempty I := by
      by_contra hI
      simp [not_nonempty_iff.mp hI, univ_eq_empty, S.delta_empty] at h
    rw [S.point_unit z h n hn]

private theorem wire_eq_dist {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (p q : I) :
    S.delta (univ.image z) * (S.point z).wireExponent p q = dist (z p) (z q) := by
  have hy : (unit K (Fin 2) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [unit_entry]
  have hw := S.price_push z ![p, q] (unit K (Fin 2) 2) _ hy
  have hsites : z ∘ ![p, q] = ![z p, z q] := by
    funext i
    fin_cases i <;> rfl
  rw [S.delta_mul_log_unit _ 2 one_le_two, hsites, image_pair, S.delta_pair] at hw
  change S.delta _ * Real.log (S.point z (wire K 2 p q)) = _ at hw
  rw [(S.point z).apply_wire_two, Real.log_rpow (by norm_num), ← mul_assoc] at hw
  exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' hw

/-- A spectral space is a priced space with the rate of the occupied sites as its scale. -/
@[expose] noncomputable def toPricedSpace : PricedSpace K X where
  point := S.point
  scale z := S.delta (univ.image z)
  scale_nonneg _ := S.delta_nonneg _
  price_push' z π t := by
    by_cases h : ∃ y, t.entry y ≠ 0
    · obtain ⟨y, hy⟩ := h
      exact S.price_push z π t y hy
    · have ht (y : ∀ j, t.Index j) : t.entry y = 0 := not_not.mp (not_exists.mp h y)
      rw [(S.point z).toUpperFunctional.eq_zero (fun x => (push_entry π t x).trans (ht _)),
        (S.point (z ∘ π)).toUpperFunctional.eq_zero ht, Real.log_zero, mul_zero, mul_zero]
  wire_le z p q := by exact (S.wire_eq_dist z p q).le

/-- The scaled binary wire exponent in a spectral space is exactly the site distance. -/
theorem toPricedSpace_hasExactWirePrices : S.toPricedSpace.HasExactWirePrices :=
  ⟨S.wire_eq_dist⟩

/-- The price of a two-valued diagonal is its support rate times `log 2`. -/
theorem price_unit_two {I : Type} [Fintype I] [DecidableEq I] (z : I → X) :
    S.toPricedSpace.price z (unit K I 2) = S.delta (univ.image z) * Real.log 2 := by
  change S.delta _ * Real.log (S.point z (unit K I 2)) = _
  simpa using S.delta_mul_log_unit z 2 one_le_two

/-- The rate in a spectral space increases under inclusion of supports. -/
theorem delta_mono {A B : Finset X} (hAB : A ⊆ B) : S.delta A ≤ S.delta B := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [S.delta_empty]
    exact S.delta_nonneg B
  have : Nonempty (Fin A.card) := ⟨⟨0, card_pos.mpr hA⟩⟩
  let ι : Fin A.card → Fin B.card := fun i =>
    B.equivFin ⟨A.equivFin.symm i, hAB (A.equivFin.symm i).property⟩
  let z : Fin B.card → X := fun i => B.equivFin.symm i
  have himg (T : Finset X) : univ.image (fun i => (T.equivFin.symm i).val) = T := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (T.equivFin.symm i).property,
      fun hx => ⟨T.equivFin ⟨x, hx⟩, by simp⟩⟩
  have hA' : univ.image (z ∘ ι) = A := by simpa [z, ι, Function.comp_def] using himg A
  have hne : (unit K (Fin A.card) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [unit_entry]
  have h := S.toPricedSpace.price_le_of_le z (push_unit_le_unit ι 2) (push_entry_ne_zero ι hne)
  rw [S.toPricedSpace.price_push, S.price_unit_two, S.price_unit_two, hA', himg B] at h
  exact (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp h

/-- Tensors with no parties have price zero in a spectral space. -/
theorem price_isEmpty {I : Type} [Fintype I] [DecidableEq I] [IsEmpty I] (z : I → X)
    (t : PartyTensor K I) : S.toPricedSpace.price z t = 0 := by
  simp [PricedSpace.price, toPricedSpace, univ_eq_empty, S.delta_empty]

end SpectralSpace

private theorem unit_le_prod_path_wire {K : Type*} [CommSemiring K] (d q : ℕ) :
    unit K (Fin (d + 1)) q ≤ prod fun j : Fin d => wire K q j.castSucc j.succ := by
  refine (antisymmRel_push_id (unit K (Fin (d + 1)) q)).2.trans ?_
  refine push_unit_le_prod_wire q id Fin.castSucc Fin.succ fun f hstep => ?_
  have h0 : ∀ n (hn : n < d + 1), f ⟨n, hn⟩ = f ⟨0, Nat.zero_lt_succ d⟩ := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      exact (hstep ⟨n, Nat.lt_of_succ_lt_succ hn⟩).symm.trans (ih (Nat.lt_of_succ_lt hn))
  intro p p'
  exact (h0 p.val p.isLt).trans (h0 p'.val p'.isLt).symm

namespace SpectralSpace

variable {K : Type*} [Field K] {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
  (S : SpectralSpace K X)

/-- In any spectral space, the diagonal rate `S.delta` of a `Fin (d + 1)`-indexed placement is
bounded above by the sum of distances along the path `z 0 — z 1 — ⋯ — z d`. -/
theorem delta_image_le_sum_path_dist {d : ℕ} (z : Fin (d + 1) → X) :
    S.delta (univ.image z) ≤ ∑ j : Fin d, dist (z j.castSucc) (z j.succ) := by
  have hne : (unit K (Fin (d + 1)) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by
    simp [unit_entry]
  have hle := S.toPricedSpace.price_le_of_le z (unit_le_prod_path_wire (K := K) d 2) hne
  have hwire_ne (j : Fin d) : ∃ y, (wire K 2 j.castSucc j.succ).entry y ≠ 0 :=
    ⟨fun _ _ => (0 : Fin 2), by simp [wire, push, unit_entry]⟩
  rw [S.price_unit_two z, S.toPricedSpace.price_prod z _ hwire_ne] at hle
  simp_rw [S.toPricedSpace_hasExactWirePrices.price_wire z _ _ two_pos] at hle
  rw [← sum_mul] at hle
  exact le_of_mul_le_mul_right hle (Real.log_pos one_lt_two)

end SpectralSpace

end Cslib.PartyTensor
