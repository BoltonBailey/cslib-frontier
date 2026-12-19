/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.FourierBlock
public import CslibFrontier.Computability.Circuit.Linear.FourierSpectralPlane
import CslibFrontier.Foundations.Geometry.BehrendFreeMeanWidth
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.DiagonalCopying
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Rectangle saturation for finite abelian character tables

This module proves the exact rectangle spectral-price saturation law for finite abelian Fourier
transforms directly on canonical `Cslib.PartyTensor` and `Cslib.PartyTensor.SpectralSpace`:
for any infinite field `K`, any homogeneous, jointly convex spectral plane
`S : SpectralSpace K Plane`, any admissible finite abelian group `G`, any character enumeration
`e : G ≃ Character G K`, and `L ≥ 0`,
```
S.toPricedSpace.price (rectangleSites L W) (phaseTensor ((fourierMatrix G K).submatrix e id)) =
  (L + Real.sqrt (L ^ 2 + W ^ 2)) * Real.log (Fintype.card G).
```

The proof follows [OpenAI2026FiniteFourier]:
1. Two applications of a finite abelian character-table controlled phase, interleaved with local
   register basis changes, implement a weighted swap (`twoPhases_characterTable_weightedSwap`).
2. Contracting the two `phaseTensor`s at six planar sites bounds the weighted swap price by the
   sum of the two phase prices.
3. Copying the matched swap labels to the origin via `price_appendLabel_midpoint_le` erases the
   nonzero swap weights at zero extra price, giving `4 * log |G|` on unit diameters.
4. Hahn–Banach force lifting, diameter-disk geometry, and long-move asymptotics saturate the
   common-label upper bound on every rectangle (`fourier_rectanglePrice`).
5. Exact rectangle diagonal width `S.delta (univ.image (rectangleSites L W)) = L + W` follows
   directly from `Cslib.Geometry.add_segment_of_submodular` (`delta_rectangleSites`).

## Main definitions

* `Cslib.Circuits.fin4Tuple`, `Cslib.Circuits.phaseLeg`, `Cslib.Circuits.phaseTensor`: 4-party
  controlled-phase tensor of a matrix.
* `Cslib.Circuits.rectangleSites`: four rectangle corners `(-W/2, L/2), (W/2, L/2), (-W/2, -L/2),
  (W/2, -L/2)` in `Plane`.
* `Cslib.Circuits.TwoPhasesGiveWeightedSwap`: two controlled phases with local basis changes
  implement a unit-weighted swap.

## Main results

* `Cslib.Circuits.exists_phaseTensor_entry_ne_zero_iff`: nonvanishing characterization of
  `phaseTensor`.
* `Cslib.Circuits.plane_dist_xy`: coordinate distance formula on `Plane`.
* `Cslib.Circuits.delta_rectangleSites`: exact rectangle diagonal width `L + W`.
* `Cslib.Circuits.twoPhases_characterTable_weightedSwap`: two character-table phases implement a
  weighted swap.
* `Cslib.Circuits.fourier_rectanglePrice`: exact rectangle saturation for every admissible finite
  abelian character table.

## References

* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Section 2
-/

public section

namespace Cslib.Circuits

open Cslib.PartyTensor Finset Filter
open scoped BigOperators Topology RealInnerProductSpace Pointwise Matrix

/-! ### Four-party phase, operator, and swap tensors -/

section PhaseTensors

/-- Dependent 4-tuple builder on `Fin 4`. -/
@[expose] def fin4Tuple {F : Fin 4 → Sort*} (a : F 0) (b : F 1) (c : F 2) (d : F 3) :
    ∀ i : Fin 4, F i
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- The leg index types `(R, C, R, C)` of a controlled-phase tensor. -/
abbrev phaseLeg (R C : Type) : Fin 4 → Type
  | 0 => R
  | 1 => C
  | 2 => R
  | 3 => C

instance phaseLegFintype (R C : Type) [Fintype R] [Fintype C] :
    ∀ i : Fin 4, Fintype (phaseLeg R C i)
  | 0 => inferInstanceAs (Fintype R)
  | 1 => inferInstanceAs (Fintype C)
  | 2 => inferInstanceAs (Fintype R)
  | 3 => inferInstanceAs (Fintype C)

instance phaseLegDecidableEq (R C : Type) [DecidableEq R] [DecidableEq C] :
    ∀ i : Fin 4, DecidableEq (phaseLeg R C i)
  | 0 => inferInstanceAs (DecidableEq R)
  | 1 => inferInstanceAs (DecidableEq C)
  | 2 => inferInstanceAs (DecidableEq R)
  | 3 => inferInstanceAs (DecidableEq C)

/-- The 4-party controlled-phase tensor of `M : Matrix R C K`: entry `(r₀, c₁, r₂, c₃)` equals
`M r₀ c₁` when `r₀ = r₂ ∧ c₁ = c₃`, and `0` otherwise. -/
@[expose] def phaseTensor {K : Type*} [Zero K] {R C : Type} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (M : Matrix R C K) : PartyTensor K (Fin 4) where
  Index := phaseLeg R C
  entry z := if (z 0 : R) = z 2 ∧ (z 1 : C) = z 3 then M (z 0) (z 1) else 0

/-- The 4-party operator tensor of `W : Matrix (G × G) (G × G) K`: inputs at legs `0, 1`, outputs
at legs `2, 3`. -/
private def operatorTensor {K : Type*} {G : Type} [Fintype G] [DecidableEq G]
    (W : Matrix (G × G) (G × G) K) : PartyTensor K (Fin 4) where
  Index _ := G
  entry z := W (z 2, z 3) (z 0, z 1)

/-- The 4-party weighted swap tensor with weights `w : G × G → K`: swaps legs `(0, 1)` to `(3, 2)`
multiplied by `w (z 2, z 3)`. -/
private def swapTensor {K : Type*} [Zero K] {G : Type} [Fintype G] [DecidableEq G]
    (w : G × G → K) : PartyTensor K (Fin 4) where
  Index _ := G
  entry z := if z 0 = z 3 ∧ z 1 = z 2 then w (z 2, z 3) else 0

/-- A phase tensor has a nonzero entry if and only if its underlying matrix is nonzero. -/
theorem exists_phaseTensor_entry_ne_zero_iff {K : Type*} [Zero K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {M : Matrix R C K} :
    (∃ z, (phaseTensor M).entry z ≠ 0) ↔ M ≠ 0 := by
  constructor
  · rintro ⟨z, hz⟩ rfl
    simp only [phaseTensor, Matrix.zero_apply, ite_self, ne_eq, not_true_eq_false] at hz
  · intro hM
    have ⟨r, c, hrc⟩ : ∃ r c, M r c ≠ 0 := by
      by_contra! h
      exact hM (Matrix.ext h)
    refine ⟨fin4Tuple (F := phaseLeg R C) r c r c, ?_⟩
    simpa [phaseTensor, fin4Tuple] using hrc

/-- Four rectangle corners `(-W/2, L/2), (W/2, L/2), (-W/2, -L/2), (W/2, -L/2)` in `Plane`. -/
@[expose] noncomputable def rectangleSites (L W : ℝ) : Fin 4 → Plane :=
  ![WithLp.toLp 2 ![-W / 2, L / 2], WithLp.toLp 2 ![W / 2, L / 2],
    WithLp.toLp 2 ![-W / 2, -L / 2], WithLp.toLp 2 ![W / 2, -L / 2]]

/-- Euclidean distance between two explicit points in `Plane`. -/
theorem plane_dist_xy (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a, b] : Plane) (WithLp.toLp 2 ![c, d]) =
      Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.dist_eq]

private theorem plane_norm_xy (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : Plane)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  simp [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs]

private theorem rectangle_vertical {L : ℝ} (hL : 0 ≤ L) (W : ℝ) :
    dist (rectangleSites L W 0) (rectangleSites L W 2) = L ∧
    dist (rectangleSites L W 1) (rectangleSites L W 3) = L := by
  constructor <;>
    simp [rectangleSites, plane_dist_xy, show L / 2 - -L / 2 = L by ring, Real.sqrt_sq hL]

private theorem rectangle_cross (L W : ℝ) :
    dist (rectangleSites L W 0) (rectangleSites L W 3) = Real.sqrt (L ^ 2 + W ^ 2) ∧
    dist (rectangleSites L W 1) (rectangleSites L W 2) = Real.sqrt (L ^ 2 + W ^ 2) := by
  constructor
  · change dist (WithLp.toLp 2 ![-W / 2, L / 2] : Plane) (WithLp.toLp 2 ![W / 2, -L / 2]) = _
    exact (plane_dist_xy (-W / 2) (L / 2) (W / 2) (-L / 2)).trans (congrArg Real.sqrt (by ring))
  · change dist (WithLp.toLp 2 ![W / 2, L / 2] : Plane) (WithLp.toLp 2 ![-W / 2, -L / 2]) = _
    exact (plane_dist_xy (W / 2) (L / 2) (-W / 2) (-L / 2)).trans (congrArg Real.sqrt (by ring))

private theorem rectangle_norm (L W : ℝ) (i : Fin 4) :
    ‖rectangleSites L W i‖ = Real.sqrt (L ^ 2 + W ^ 2) / 2 := by
  have hs : Real.sqrt ((L ^ 2 + W ^ 2) / 4) = Real.sqrt (L ^ 2 + W ^ 2) / 2 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← hs]
  fin_cases i
  · exact (plane_norm_xy (-W / 2) (L / 2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_norm_xy (W / 2) (L / 2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_norm_xy (-W / 2) (-L / 2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_norm_xy (W / 2) (-L / 2)).trans (congrArg Real.sqrt (by ring))

/-- **Exact rectangle diagonal width:** on any homogeneous, jointly convex spectral plane over an
infinite field, the four corners `rectangleSites L W` (`L, W ≥ 0`) have diagonal rate `L + W`. -/
theorem delta_rectangleSites {K : Type*} [Field K] [Infinite K]
    (S : SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {L W : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W) :
    S.delta (univ.image (rectangleSites L W)) = L + W := by
  let pA : Plane := WithLp.toLp 2 ![-W / 2, -L / 2]
  let pB : Plane := WithLp.toLp 2 ![W / 2, -L / 2]
  let v : Plane := WithLp.toLp 2 ![0, L]
  have h0 : pA + v = rectangleSites L W 0 := by
    ext k
    fin_cases k
    · simp [pA, v, rectangleSites]
    · simp [pA, v, rectangleSites]
      ring
  have h1 : pB + v = rectangleSites L W 1 := by
    ext k
    fin_cases k
    · simp [pB, v, rectangleSites]
    · simp [pB, v, rectangleSites]
      ring
  have h2 : pA + 0 = rectangleSites L W 2 := by
    ext k
    fin_cases k <;> simp [pA, rectangleSites]
  have h3 : pB + 0 = rectangleSites L W 3 := by
    ext k
    fin_cases k <;> simp [pB, rectangleSites]
  have hcorners : univ.image (rectangleSites L W) = ({pA, pB} : Finset Plane) + {0, v} := by
    ext z
    simp only [mem_image, mem_univ, true_and, Finset.mem_add, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨pA, Or.inl rfl, v, Or.inr rfl, h0⟩
      · exact ⟨pB, Or.inr rfl, v, Or.inr rfl, h1⟩
      · exact ⟨pA, Or.inl rfl, 0, Or.inl rfl, h2⟩
      · exact ⟨pB, Or.inr rfl, 0, Or.inl rfl, h3⟩
    · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
      · exact ⟨2, h2.symm⟩
      · exact ⟨0, h0.symm⟩
      · exact ⟨3, h3.symm⟩
      · exact ⟨1, h1.symm⟩
  rw [hcorners]
  have hseg := Cslib.Geometry.add_segment_of_submodular S.delta
    (delta_translate_of_homogeneous_convex S hhom hconv)
    (fun _ _ _ hsub => S.delta_mono hsub)
    (fun A B _ _ => delta_add_le_of_homogeneous_convex S hhom hconv A B)
    S.delta_pair
    (fun _ _ hinter => S.delta_submod_of_infinite hinter)
    (insert_nonempty pA {pB}) v
  rw [hseg, S.delta_pair]
  have hdist : dist pA pB = W := by
    simp [pA, pB, plane_dist_xy, show -W / 2 - W / 2 = -W by ring, Real.sqrt_sq hW]
  have hnorm : ‖v‖ = L := by
    simp [v, plane_norm_xy, Real.sqrt_sq hL]
  rw [hdist, hnorm, add_comm]

end PhaseTensors

/-! ### Sublinear prices, Euclidean forces, and long-move saturation -/

section Forces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A sublinear price function on a real vector space: positively `1`-homogeneous and
subadditive. -/
private structure SublinearPrice {V : Type*} [AddCommGroup V] [Module ℝ V] (h : V → ℝ) :
    Prop where
  /-- Positive `1`-homogeneity. -/
  hom : ∀ t : ℝ, 0 ≤ t → ∀ x, h (t • x) = t * h x
  /-- Subadditivity. -/
  add_le : ∀ x y, h (x + y) ≤ h x + h y

private theorem SublinearPrice.zero {V : Type*} [AddCommGroup V] [Module ℝ V] {h : V → ℝ}
    (hs : SublinearPrice h) : h 0 = 0 := by
  simpa using hs.hom 0 le_rfl 0

private theorem SublinearPrice.exists_support {V : Type*} [AddCommGroup V] [Module ℝ V]
    {h : V → ℝ} (hs : SublinearPrice h) {u : V} (hu : u ≠ 0) :
    ∃ L : V →ₗ[ℝ] ℝ, L u = h u ∧ ∀ v, L v ≤ h v := by
  let L : V →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton u (h u) hu
  have hbound (v : L.domain) : L v ≤ h v := by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (show (v : V) ∈ ℝ ∙ u from v.property)
    obtain ⟨v, hv⟩ := v
    dsimp only at ht
    subst v
    rw [show L ⟨t • u, hv⟩ = t * h u from LinearPMap.mkSpanSingleton'_apply ..]
    change t * h u ≤ h (t • u)
    rcases le_or_gt 0 t with ht | ht
    · rw [hs.hom _ ht]
    · have hop := hs.add_le u (-u)
      rw [add_neg_cancel, hs.zero] at hop
      rw [show t • u = (-t) • (-u) by simp, hs.hom _ (by linarith)]
      nlinarith [mul_nonneg (neg_nonneg.mpr ht.le) hop]
  obtain ⟨f, hext, hf⟩ := exists_extension_of_le_sublinear L h
    (fun t ht => hs.hom t ht.le) hs.add_le hbound
  exact ⟨f, (hext ⟨u, Submodule.mem_span_singleton_self u⟩).trans
    (LinearPMap.mkSpanSingleton_apply ℝ ℝ hu (h u)), hf⟩

/-- A tuple `g : Fin 4 → E` is a normalized force at scale `m` for `price` when
`m * ∑ i, ⟪g i, x i⟫ ≤ price x` at every placement `x`. -/
private def IsNormalizedForce (m : ℝ) (price : (Fin 4 → E) → ℝ) (g : Fin 4 → E) : Prop :=
  ∀ x, m * (∑ i, ⟪g i, x i⟫) ≤ price x

private theorem exists_inner_tuple [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (L : (ι → E) →ₗ[ℝ] ℝ) :
    ∃ g : ι → E, ∀ x, L x = ∑ i, ⟪g i, x i⟫ := by
  classical
  let f (i : ι) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (L.comp (LinearMap.single ℝ (fun _ : ι => E) i))
  let g i := (InnerProductSpace.toDual ℝ E).symm (f i)
  refine ⟨g, fun x => ?_⟩
  have heq (i : ι) (v : E) : ⟪g i, v⟫ = L (Pi.single i v) := by
    change (InnerProductSpace.toDual ℝ E (g i)) v = _
    rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply]
    rfl
  simp only [heq, ← map_sum, Finset.univ_sum_single]

private theorem exists_attaining_normalized_force [FiniteDimensional ℝ E]
    {h : (Fin 4 → E) → ℝ} (hs : SublinearPrice h) {m : ℝ} (hm : 0 < m)
    (hleg : ∀ (i : Fin 4) (v : E), h (Pi.single i v) ≤ m * ‖v‖)
    {u : Fin 4 → E} (hu : u ≠ 0) :
    ∃ g : Fin 4 → E, (∀ i, ‖g i‖ ≤ 1) ∧
      m * (∑ i, ⟪g i, u i⟫) = h u ∧ IsNormalizedForce m h g := by
  obtain ⟨L, hL, hsup⟩ := hs.exists_support hu
  obtain ⟨a, ha⟩ := exists_inner_tuple L
  let g i := m⁻¹ • a i
  have hg (x : Fin 4 → E) : m * (∑ i, ⟪g i, x i⟫) = L x := by
    rw [ha]
    simp [g, real_inner_smul_left, ← Finset.mul_sum, hm.ne']
  refine ⟨g, fun i => ?_, (hg _).trans hL, fun x => (hg x).le.trans (hsup x)⟩
  have hle := (hg (Pi.single i (g i))).le.trans ((hsup _).trans (hleg _ _))
  have heq : (∑ j, ⟪g j, (Pi.single i (g i) : Fin 4 → E) j⟫) = ‖g i‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  rw [heq] at hle
  have hh := (mul_le_mul_iff_right₀ hm).mp hle
  nlinarith [norm_nonneg (g i)]

private theorem boundary_force_eq_of_saturated {g d : Fin 4 → E}
    (hg : ∀ i, ‖g i‖ ≤ 1) (hd : ∀ i, ‖d i‖ = 1) (hs : 4 ≤ ∑ i, ⟪g i, d i⟫) : g = d := by
  have hle (i : Fin 4) : ⟪g i, d i⟫ ≤ 1 := by
    simpa [hd i] using (real_inner_le_norm (g i) (d i)).trans
      (mul_le_mul_of_nonneg_right (hg i) (norm_nonneg (d i)))
  funext i
  have heq : ⟪g i, d i⟫ = 1 := by
    have hsingle := Finset.single_le_sum (f := fun j => 1 - ⟪g j, d j⟫)
      (fun j _ => sub_nonneg.mpr (hle j)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at hsingle
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one] at hsingle
    linarith [hle i]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real (g i) (d i)
  rw [hd i, heq] at h
  nlinarith [sq_le_sq₀ (norm_nonneg (g i)) zero_le_one |>.mpr (hg i), norm_nonneg (g i - d i)]

/-- Lifting a normalized force across a two-phase sublinear wiring inequality via Hahn–Banach
extension on the glued subspace. -/
private theorem lift_two_phase_force [FiniteDimensional ℝ E] {m : ℝ} (hm : 0 < m)
    {T H D : (Fin 4 → E) → ℝ} (hH : SublinearPrice H) (hD : SublinearPrice D)
    (hwire : ∀ A B U V C F, T ![A, B, C, F] ≤ H ![A, B, U, V] + D ![U, V, C, F])
    {g : Fin 4 → E} (hg : IsNormalizedForce m T g) :
    ∃ a b : E, IsNormalizedForce m H ![g 0, g 1, -a, -b] ∧
      IsNormalizedForce m D ![a, b, g 2, g 3] := by
  let glued : Submodule ℝ ((Fin 4 → E) × (Fin 4 → E)) :=
    { carrier := {x | x.fst 2 = x.snd 0 ∧ x.fst 3 = x.snd 1}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun hx hy => ⟨congrArg₂ (· + ·) hx.left hy.left,
        congrArg₂ (· + ·) hx.right hy.right⟩
      smul_mem' := fun t _ hx => ⟨congrArg (t • ·) hx.left, congrArg (t • ·) hx.right⟩ }
  let bdy (x : (Fin 4 → E) × (Fin 4 → E)) : Fin 4 → E := ![x.fst 0, x.fst 1, x.snd 2, x.snd 3]
  let bdyLin : ((Fin 4 → E) × (Fin 4 → E)) →ₗ[ℝ] ℝ :=
    { toFun := fun x => m * ∑ i, ⟪g i, bdy x i⟫
      map_add' := fun x y => by simp [bdy, Fin.sum_univ_four, inner_add_right]; ring
      map_smul' := fun t x => by simp [bdy, Fin.sum_univ_four, real_inner_smul_right]; ring }
  let L := bdyLin.toPMap glued
  let P := fun z : (Fin 4 → E) × (Fin 4 → E) => H z.fst + D z.snd
  have hsub : SublinearPrice P :=
    ⟨fun t ht x => (congrArg₂ (· + ·) (hH.hom t ht x.fst) (hD.hom t ht x.snd)).trans
      (mul_add ..).symm,
      fun x y => by dsimp [P]; linarith [hH.add_le x.fst y.fst, hD.add_le x.snd y.snd]⟩
  have hdom (z : L.domain) : L z ≤ P z := by
    obtain ⟨⟨u, v⟩, huv⟩ := z
    change u 2 = v 0 ∧ u 3 = v 1 at huv
    have h := (hg (bdy (u, v))).trans (hwire (u 0) (u 1) (u 2) (u 3) (v 2) (v 3))
    have h₁ : ![u 0, u 1, u 2, u 3] = u := by funext i; fin_cases i <;> rfl
    have h₂ : ![u 2, u 3, v 2, v 3] = v := by
      rw [huv.left, huv.right]; funext i; fin_cases i <;> rfl
    simpa only [L, LinearMap.toPMap_apply, bdyLin, LinearMap.coe_mk, AddHom.coe_mk, P, h₁, h₂]
      using h
  obtain ⟨K, hK, hk⟩ := exists_extension_of_le_sublinear L P
    (fun t ht => hsub.hom t ht.le) hsub.add_le hdom
  obtain ⟨l₀, hl₀⟩ := exists_inner_tuple (K.comp (LinearMap.inl ℝ _ _))
  obtain ⟨s₀, hs₀⟩ := exists_inner_tuple (K.comp (LinearMap.inr ℝ _ _))
  let l i := m⁻¹ • l₀ i
  let s i := m⁻¹ • s₀ i
  have hl (x : Fin 4 → E) : K (x, 0) = m * ∑ i, ⟪l i, x i⟫ := by
    change (K.comp (LinearMap.inl ℝ _ _)) x = _
    rw [hl₀]; simp [l, real_inner_smul_left, ← Finset.mul_sum, hm.ne']
  have hs (x : Fin 4 → E) : K (0, x) = m * ∑ i, ⟪s i, x i⟫ := by
    change (K.comp (LinearMap.inr ℝ _ _)) x = _
    rw [hs₀]; simp [s, real_inner_smul_left, ← Finset.mul_sum, hm.ne']
  have hlForce : IsNormalizedForce m H l := fun x => by
    simpa only [P, hD.zero, add_zero, hl] using hk (x, 0)
  have hsForce : IsNormalizedForce m D s := fun x => by
    simpa only [P, hH.zero, zero_add, hs] using hk (0, x)
  have hid (A B U V C F : E) :
      ⟪l 0, A⟫ + ⟪l 1, B⟫ + ⟪l 2, U⟫ + ⟪l 3, V⟫ +
      (⟪s 0, U⟫ + ⟪s 1, V⟫ + ⟪s 2, C⟫ + ⟪s 3, F⟫) =
      ⟪g 0, A⟫ + ⟪g 1, B⟫ + ⟪g 2, C⟫ + ⟪g 3, F⟫ := by
    let u := ![A, B, U, V]
    let v := ![U, V, C, F]
    have h := hK ⟨(u, v), ⟨rfl, rfl⟩⟩
    change K (u, v) = m * ∑ i, ⟪g i, bdy (u, v) i⟫ at h
    rw [show (u, v) = (u, 0) + (0, v) by simp, map_add, hl, hs, ← mul_add] at h
    apply mul_left_cancel₀ hm.ne'
    simpa [u, v, bdy, Fin.sum_univ_four] using h
  have hleq : l = ![g 0, g 1, -s 0, -s 1] := by
    funext i
    fin_cases i
    · exact ext_inner_right ℝ fun t => by simpa using hid t 0 0 0 0 0
    · exact ext_inner_right ℝ fun t => by simpa using hid 0 t 0 0 0 0
    · exact ext_inner_right ℝ fun t => by
        change ⟪l 2, t⟫ = ⟪-s 0, t⟫
        rw [inner_neg_left]; exact eq_neg_of_add_eq_zero_left (by simpa using hid 0 0 t 0 0 0)
    · exact ext_inner_right ℝ fun t => by
        change ⟪l 3, t⟫ = ⟪-s 1, t⟫
        rw [inner_neg_left]; exact eq_neg_of_add_eq_zero_left (by simpa using hid 0 0 0 t 0 0)
  have hseq : s = ![s 0, s 1, g 2, g 3] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact ext_inner_right ℝ fun t => by simpa using hid 0 0 0 0 t 0
    · exact ext_inner_right ℝ fun t => by simpa using hid 0 0 0 0 0 t
  exact ⟨s 0, s 1, hleq ▸ hlForce, hseq ▸ hsForce⟩

private theorem tendsto_norm_longMove_sub (p X : E) (hp : ‖p‖ = 1) :
    Tendsto (fun R : ℝ => ‖R • p - X‖ - R) atTop (𝓝 (-⟪p, X⟫)) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hd : Tendsto (fun R : ℝ => ‖p - R⁻¹ • X‖ + 1) atTop (𝓝 (1 + 1 : ℝ)) := by
    simpa [hp] using ((tendsto_const_nhds.sub (hi.smul_const X)).norm.add_const 1 :
      Tendsto (fun R : ℝ => ‖p - R⁻¹ • X‖ + 1) atTop (𝓝 (‖p - (0 : ℝ) • X‖ + 1)))
  have hn : Tendsto (fun R : ℝ => R⁻¹ * ‖X‖ ^ 2 - 2 * ⟪p, X⟫) atTop (𝓝 (-2 * ⟪p, X⟫)) := by
    simpa using (hi.mul_const (‖X‖ ^ 2)).sub_const (2 * ⟪p, X⟫)
  have hlim := hn.div hd (by norm_num)
  convert hlim.congr' _ using 1
  · simp; ring
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hnorm : ‖p - R⁻¹ • X‖ = R⁻¹ * ‖R • p - X‖ := by
    have hh : p - R⁻¹ • X = R⁻¹ • (R • p - X) := by
      rw [smul_sub, inv_smul_smul₀ hR.ne']
    rw [hh, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hnorm2 := norm_sub_sq_real (R • p) X
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hp, mul_one, real_inner_smul_left] at hnorm2
  have hdpos : 0 < ‖p - R⁻¹ • X‖ + 1 := by positivity
  simp only [Pi.div_apply]
  rw [div_eq_iff hdpos.ne', hnorm]
  field_simp
  nlinarith

private theorem force_mem_diameter_disk_of_semiperimeter (p a : E) (hp : ‖p‖ = 1)
    (h : ∀ (R : ℝ), 0 < R → ∀ v : E, R + ⟪a, v⟫ ≤ (‖R • p + v‖ + ‖v‖ + R) / 2) :
    ‖a - (1 / 2 : ℝ) • p‖ ≤ 1 / 2 := by
  let v := a - (1 / 2 : ℝ) • p
  have hlim := (tendsto_norm_longMove_sub p (-v) hp).add_const ‖v‖
  have hbound := ge_of_tendsto hlim (b := 2 * ⟪a, v⟫) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [sub_neg_eq_add]
    linarith only [h R hR v])
  simp only [inner_neg_right, neg_neg] at hbound
  have hsq : ‖v‖ ^ 2 = ⟪a, v⟫ - (1 / 2 : ℝ) * ⟪p, v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold v
    rw [inner_sub_left, real_inner_smul_left]
  change ‖v‖ ≤ 1 / 2
  nlinarith

private theorem internal_eq_of_grouped_bounds {m : ℝ} (hm : 0 < m) {p r a b : E}
    (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (hfirst : ∀ A U A' : E,
      m * (⟪p, A⟫ + ⟪r, U⟫ + ⟪-a, A'⟫ + ⟪-b, U⟫) ≤ m / 2 * (‖A - A'‖ + ‖A' - U‖ + ‖U - A‖))
    (hsecond : ∀ B U B' : E,
      m * (⟪a, U⟫ + ⟪b, B⟫ + ⟪-r, U⟫ + ⟪-p, B'⟫) ≤ m / 2 * (‖B' - B‖ + ‖B - U‖ + ‖U - B'‖)) :
    a = (1 / 2 : ℝ) • (p + r) ∧ b = (1 / 2 : ℝ) • (p + r) := by
  have hbalance : a + b = p + r := by
    let v := p + r - (a + b)
    have h : ⟪v, v⟫ ≤ 0 := by
      have hh := hfirst v v v
      simp only [sub_self, norm_zero, add_zero, mul_zero, inner_neg_left] at hh
      change ⟪p + r - (a + b), v⟫ ≤ 0
      simp only [inner_sub_left, inner_add_left]
      nlinarith only [hh, hm]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm h real_inner_self_nonneg))).symm
  have ha := force_mem_diameter_disk_of_semiperimeter p a hp fun R hR v => by
    have h := hfirst (R • p) 0 (-v)
    simp only [inner_zero_right, inner_neg_left, inner_neg_right, neg_neg, add_zero,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one, sub_neg_eq_add,
      sub_zero, norm_neg, zero_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h
    nlinarith only [h, hm]
  have hb := force_mem_diameter_disk_of_semiperimeter p b hp fun R hR v => by
    have h := hsecond v 0 (-(R • p))
    rw [show -(R • p) - v = -(R • p + v) by abel] at h
    simp only [inner_zero_right, inner_neg_left, inner_neg_right, neg_neg, zero_add, add_zero,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one, sub_zero,
      norm_neg, zero_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h
    nlinarith only [h, hm]
  have hsum_norm : ‖(a - (1 / 2 : ℝ) • p) + (b - (1 / 2 : ℝ) • p)‖ = 1 := by
    rw [show a - (1 / 2 : ℝ) • p + (b - (1 / 2 : ℝ) • p) = (a + b) - p by module, hbalance]
    simpa using hr
  have htri := norm_add_le (a - (1 / 2 : ℝ) • p) (b - (1 / 2 : ℝ) • p)
  have hab : a - (1 / 2 : ℝ) • p = b - (1 / 2 : ℝ) • p :=
    eq_of_norm_eq_of_norm_add_eq (by linarith) (by linarith)
  have heq : a = b := sub_left_inj.mp hab
  subst b
  have half : a = (1 / 2 : ℝ) • (p + r) := by rw [← hbalance]; module
  exact ⟨half, half⟩

/-- A saturated two-phase swap forces the first phase to support the exact internal force
`-((1 / 2) • (p + r))` on both intermediate legs. -/
private theorem exact_swap_first_phase_force [FiniteDimensional ℝ E] {m : ℝ} (hm : 0 < m)
    {T H : (Fin 4 → E) → ℝ} (hT : SublinearPrice T) (hH : SublinearPrice H)
    (hleg : ∀ i v, T (Pi.single i v) ≤ m * ‖v‖)
    (hwire : ∀ A B U V C F, T ![A, B, C, F] ≤ H ![A, B, U, V] + H ![U, V, C, F])
    (h₁ : ∀ A U A' : E, H ![A, U, A', U] ≤ m / 2 * (‖A - A'‖ + ‖A' - U‖ + ‖U - A‖))
    (h₂ : ∀ B U B' : E, H ![U, B, U, B'] ≤ m / 2 * (‖B' - B‖ + ‖B - U‖ + ‖U - B'‖))
    {p r : E} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) (hswap : 4 * m ≤ T ![p, r, -r, -p]) :
    IsNormalizedForce m H ![p, r, -((1 / 2 : ℝ) • (p + r)), -((1 / 2 : ℝ) • (p + r))] := by
  let u : Fin 4 → E := ![p, r, -r, -p]
  have hne : u ≠ 0 := fun hu => by have hp0 : p = 0 := congrFun hu 0; simp [hp0] at hp
  obtain ⟨g, hg, hv, hf⟩ := exists_attaining_normalized_force hT hm hleg hne
  have hd (i : Fin 4) : ‖u i‖ = 1 := by fin_cases i <;> simp [u, hp, hr]
  have hmatch : g = u := boundary_force_eq_of_saturated hg hd (by
    change 4 * m ≤ T u at hswap
    nlinarith)
  obtain ⟨a, b, hA, hB⟩ := lift_two_phase_force hm hH hH hwire hf
  subst g
  have hfirst (A U A' : E) := (hA ![A, U, A', U]).trans (h₁ A U A')
  have hsecond (B U B' : E) := (hB ![U, B, U, B']).trans (h₂ B U B')
  simp only [Fin.sum_univ_four] at hfirst hsecond
  obtain ⟨ha, hb⟩ := internal_eq_of_grouped_bounds hm hp hr hfirst hsecond
  change IsNormalizedForce m H ![p, r, -a, -b] at hA
  simpa only [ha, hb] using hA

/-- Long-move lower bound: combining exact two-phase internal forces with the triangle copy-move
inequality gives the semiperimeter-plus-diagonal lower bound at every 4-point placement. -/
private theorem fourLeg_lowerBound_of_force_and_copy [Nontrivial E] (m : ℝ)
    (price : (Fin 4 → E) → ℝ) (A B A' B' : E)
    (hforce : ∀ p r : E, ‖p‖ = 1 → ‖r‖ = 1 →
      IsNormalizedForce m price ![p, r, -((1 / 2 : ℝ) • (p + r)), -((1 / 2 : ℝ) • (p + r))])
    (copy : ∀ x y : E, price ![x, y, A', B'] ≤ price ![A, B, A', B'] + m / 2 *
      (‖x - A‖ + ‖x - A'‖ - ‖A - A'‖ + ‖y - B‖ + ‖y - B'‖ - ‖B - B'‖)) :
    m / 2 * (‖A - A'‖ + ‖B - B'‖ + ‖A - B'‖ + ‖B - A'‖) ≤ price ![A, B, A', B'] := by
  have exists_unit (x : E) : ∃ p : E, ‖p‖ = 1 ∧ ⟪p, x⟫ = ‖x‖ := by
    by_cases hx : x = 0
    · obtain ⟨y, hy⟩ := exists_ne (0 : E)
      exact ⟨NormedSpace.normalize y, NormedSpace.norm_normalize hy, by simp [hx]⟩
    · exact ⟨NormedSpace.normalize x, NormedSpace.norm_normalize hx, by
        simp [NormedSpace.normalize, real_inner_smul_left, sq, norm_ne_zero_iff.mpr hx]⟩
  obtain ⟨p, hp, hpX⟩ := exists_unit (A - B')
  obtain ⟨r, hr, hrX⟩ := exists_unit (B - A')
  have hlim : Tendsto (fun R : ℝ =>
      ((‖R • p - A‖ - R) + (‖R • p - A'‖ - R) - ‖A - A'‖ +
        (‖R • r - B‖ - R) + (‖R • r - B'‖ - R) - ‖B - B'‖) * (m / 2) + price ![A, B, A', B'])
      atTop (𝓝 ((-⟪p, A⟫ + -⟪p, A'⟫ - ‖A - A'‖ + -⟪r, B⟫ + -⟪r, B'⟫ - ‖B - B'‖) * (m / 2) +
        price ![A, B, A', B'])) :=
    ((((((tendsto_norm_longMove_sub p A hp).add
      (tendsto_norm_longMove_sub p A' hp)).sub_const _).add
        (tendsto_norm_longMove_sub r B hr)).add
          (tendsto_norm_longMove_sub r B' hr)).sub_const _).mul_const (m / 2) |>.add_const _
  have hh := ge_of_tendsto hlim (b := -(m / 2) * ⟪p + r, A' + B'⟫) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
    have hf := hforce p r hp hr ![R • p, R • r, A', B']
    rw [Fin.sum_univ_four] at hf
    change m * (⟪p, R • p⟫ + ⟪r, R • r⟫ + ⟪-((1 / 2 : ℝ) • (p + r)), A'⟫ +
      ⟪-((1 / 2 : ℝ) • (p + r)), B'⟫) ≤ _ at hf
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hp, hr, one_pow, mul_one,
      inner_neg_left, real_inner_smul_left] at hf
    rw [inner_add_right]
    linarith only [hf, copy (R • p) (R • r)])
  rw [inner_sub_right] at hpX hrX
  simp only [inner_add_left, inner_add_right] at hh
  rw [← hpX, ← hrX]
  linarith only [hh]

end Forces

/-! ### Two character-table phases implement a weighted swap -/

section TwoPhaseSwap

variable {G K : Type*} [Field K]

/-- Apply a linear isomorphism to the first register of a 2-register state. -/
@[expose] def onFirst (Q : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) (p : G × G) : K :=
  Q (fun x => v (x, p.snd)) p.fst

/-- Apply a linear isomorphism to the second register of a 2-register state. -/
@[expose] def onSecond (Q : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) (p : G × G) : K :=
  Q (fun y => v (p.fst, y)) p.snd

/-- Product of independent coordinate changes on the two registers. -/
@[expose] def localProduct (A B : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) : G × G → K :=
  onSecond B (onFirst A v)

/-- Controlled diagonal phase multiplication by the entries of `M`. -/
@[expose] def controlledPhase (M : Matrix G G K) (v : G × G → K) (p : G × G) : K :=
  M p.fst p.snd * v p

/-- Two occurrences of the controlled phase of `M`, interleaved with local coordinate changes on
each register, implement a nonzero-weighted swap. -/
@[expose] def TwoPhasesGiveWeightedSwap (M : Matrix G G K) : Prop :=
  ∃ (A₀ B₀ A₁ B₁ A₂ B₂ : (G → K) ≃ₗ[K] (G → K)) (w : G × G → Kˣ),
    ∀ (v : G × G → K) (p : G × G),
      localProduct A₂ B₂ (controlledPhase M
        (localProduct A₁ B₁ (controlledPhase M (localProduct A₀ B₀ v)))) p =
        (w p : K) * v p.swap

private theorem onSecond_onFirst [Finite G]
    (A B : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) :
    onSecond B (onFirst A v) = onFirst A (onSecond B v) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have applyMat (Q : (G → K) ≃ₗ[K] (G → K)) (u : G → K) (i : G) :
      Q u i = ∑ j, Q.toLinearMap.toMatrix' i j * u j :=
    congrFun (LinearMap.toMatrix'_mulVec Q.toLinearMap u).symm i
  funext p
  simp only [onFirst, onSecond, applyMat A, applyMat B, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem localProduct_trans [Finite G]
    (A B C D : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) :
    localProduct (A.trans C) (B.trans D) v = localProduct C D (localProduct A B v) := by
  unfold localProduct
  rw [← onSecond_onFirst C B (onFirst A v)]
  rfl

private theorem TwoPhasesGiveWeightedSwap.reindex [Finite G] {M : Matrix G G K}
    (hM : TwoPhasesGiveWeightedSwap M) (a b : G ≃ G) :
    TwoPhasesGiveWeightedSwap (M.submatrix a b) := by
  obtain ⟨A₀, B₀, A₁, B₁, A₂, B₂, w, hw⟩ := hM
  let R := LinearEquiv.funCongrLeft K K a
  let S := LinearEquiv.funCongrLeft K K b
  have hconj (v : G × G → K) :
      controlledPhase (M.submatrix a b) (localProduct R S v) =
        localProduct R S (controlledPhase M v) := rfl
  have hinv (v : G × G → K) : localProduct R.symm S.symm (localProduct R S v) = v := by
    funext p
    change v (a (a.symm p.fst), b (b.symm p.snd)) = v p
    simp
  refine ⟨A₀.trans R, B₀.trans S, (R.symm.trans A₁).trans R, (S.symm.trans B₁).trans S,
    R.symm.trans A₂, S.symm.trans B₂, w, fun v p => ?_⟩
  simp only [localProduct_trans, hconj, hinv, hw]

/-- For every admissible finite abelian group `G` and every character enumeration
`e : G ≃ Character G K`, two phases of `(fourierMatrix G K).submatrix e id` implement a weighted
swap. -/
theorem twoPhases_characterTable_weightedSwap [AddCommGroup G] [Fintype G]
    (h : Admissible G K) (e : G ≃ Character G K) :
    TwoPhasesGiveWeightedSwap ((fourierMatrix G K).submatrix e id) := by
  classical
  obtain ⟨c, hsymm⟩ := exists_symmetric_characterEquiv h
  let M := (fourierMatrix G K).submatrix c id
  have hM (x y : G) : M x y = M y x := hsymm x y
  let Q : (G → K) ≃ₗ[K] (G → K) :=
    LinearEquiv.ofLinearMap
      (Matrix.mulVecLin M)
      (Matrix.mulVecLin ((inverseFourierMatrix G K).submatrix id c))
      (by
        have hmul : M * (inverseFourierMatrix G K).submatrix id c = 1 := by
          ext x y
          simp only [M, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
          have := congrFun (congrFun (fourierMatrix_mul_inverseFourierMatrix G K h.1) (c x)) (c y)
          simpa [Matrix.mul_apply, Matrix.one_apply, c.injective.eq_iff] using this
        rw [← Matrix.mulVecLin_mul, hmul, Matrix.mulVecLin_one])
      (by
        have hmul : (inverseFourierMatrix G K).submatrix id c * M = 1 := by
          ext x y
          simp only [M, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
          have := congrFun (congrFun (inverseFourierMatrix_mul_fourierMatrix G K h) x) y
          rw [Equiv.sum_comp c (fun χ => inverseFourierMatrix G K x χ * fourierMatrix G K χ y)]
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        rw [← Matrix.mulVecLin_mul, hmul, Matrix.mulVecLin_one])
  have hQ (s : G) (u : G → K) (y : G) : Q (fun t => u (t - s)) y = M s y * Q u y := by
    change (∑ x : G, M y x * u (x - s)) = M s y * ∑ x : G, M y x * u x
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight s) (fun x => M y x * u (x - s))]
    refine Finset.sum_congr rfl fun x _ => ?_
    change M y (x + s) * u (x + s - s) = M s y * (M y x * u x)
    rw [add_sub_cancel_right, hM s y]
    change (c y (Multiplicative.ofAdd (x + s)) : K) * u x =
      (c y (Multiplicative.ofAdd s) : K) * ((c y (Multiplicative.ofAdd x) : K) * u x)
    rw [ofAdd_add, map_mul, Units.val_mul]
    ring
  have hctrlR (v : G × G → K) :
      onSecond Q.symm (controlledPhase M (onSecond Q v)) = fun p => v (p.fst, p.snd - p.fst) := by
    funext p
    have he := funext (hQ p.fst (fun y => v (p.fst, y)))
    change Q.symm (fun y => M p.fst y * Q _ y) p.snd = _
    rw [← he, Q.symm_apply_apply]
  have hctrlL (v : G × G → K) :
      onFirst Q.symm (controlledPhase M (onFirst Q v)) = fun p => v (p.fst - p.snd, p.snd) := by
    funext p
    have he := funext (hQ p.snd (fun x => v (x, p.snd)))
    change Q.symm (fun x => M x p.snd * Q _ x) p.fst = _
    simp_rw [hM _ p.snd]
    rw [← he, Q.symm_apply_apply]
  have hbase : TwoPhasesGiveWeightedSwap M := by
    let negR := LinearEquiv.funCongrLeft K K (Equiv.neg G)
    refine ⟨Q.symm, Q, negR.trans Q, Q.symm, Q.symm, Q,
      fun p => c p.fst (Multiplicative.ofAdd p.snd), fun v p => ?_⟩
    let u := onFirst Q.symm v
    have hmid (w : G × G → K) :
        localProduct (negR.trans Q) Q.symm w = onFirst Q (onFirst negR (onSecond Q.symm w)) := by
      rw [localProduct, onSecond_onFirst]; rfl
    change onSecond Q (onFirst Q.symm (controlledPhase M
      (localProduct (negR.trans Q) Q.symm (controlledPhase M (onSecond Q u))))) p =
      M p.fst p.snd * v p.swap
    rw [hmid, hctrlR u, hctrlL]
    have hperm : (fun y => (onFirst negR (fun a : G × G => u (a.fst, a.snd - a.fst)))
        (p.fst - y, y)) = fun y => Q.symm (fun x => v (x, p.fst)) (y - p.fst) := by
      funext y
      change u (-(p.fst - y), y - -(p.fst - y)) = Q.symm (fun x => v (x, p.fst)) (y - p.fst)
      rw [neg_sub, sub_sub_cancel]; rfl
    change Q _ p.snd = _
    rw [hperm, hQ, Q.apply_symm_apply]; rfl
  have hre := hbase.reindex (e.trans c.symm) (Equiv.refl G)
  convert hre using 1
  ext i j
  simp [M, Matrix.submatrix_apply]

end TwoPhaseSwap

/-! ### Contracting two phases, copying labels, and exact rectangle saturation -/

section ContractionAndSaturation

private def phaseInputSites : Fin 4 → Fin 6 := ![0, 1, 2, 3]
private def phaseOutputSites : Fin 4 → Fin 6 := ![2, 3, 4, 5]
private def phaseBoundarySites : Fin 4 → Fin 6 := ![0, 1, 4, 5]

/-- Composing two 4-party controlled phases with arbitrary local linear maps between their shared
intermediate legs restricts to the 4-party operator tensor of the composed `G × G` operator. -/
private theorem twoPhase_operatorTensor_le {K : Type*} [Field K] {G : Type}
    [Fintype G] [DecidableEq G] (M A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K)
    (W : Matrix (G × G) (G × G) K)
    (hW : ∀ x y, W x y = ∑ i : G × G, ∑ j : G × G, M j.fst j.snd * M i.fst i.snd *
      A₀ i.fst y.fst * B₀ i.snd y.snd * A₁ j.fst i.fst * B₁ j.snd i.snd *
      A₂ x.fst j.fst * B₂ x.snd j.snd) :
    push (![0, 1, 4, 5] : Fin 4 → Fin 6) (operatorTensor W) ≤
      push (![0, 1, 2, 3] : Fin 4 → Fin 6) (phaseTensor M) *
        push (![2, 3, 4, 5] : Fin 4 → Fin 6) (phaseTensor M) := by
  change push phaseBoundarySites (operatorTensor W) ≤
    push phaseInputSites (phaseTensor M) * push phaseOutputSites (phaseTensor M)
  let L : LocalMap K
      (push phaseInputSites (phaseTensor M) * push phaseOutputSites (phaseTensor M)).Index
      (push phaseBoundarySites (operatorTensor W)).Index :=
    ⟨fun j => Matrix.of <| match j with
      | ⟨0, _⟩ => fun x t => A₀ (t.fst ⟨0, rfl⟩) (x ⟨0, rfl⟩)
      | ⟨1, _⟩ => fun x t => B₀ (t.fst ⟨1, rfl⟩) (x ⟨1, rfl⟩)
      | ⟨2, _⟩ => fun _ t => A₁ (t.snd ⟨0, rfl⟩) (t.fst ⟨2, rfl⟩)
      | ⟨3, _⟩ => fun _ t => B₁ (t.snd ⟨1, rfl⟩) (t.fst ⟨3, rfl⟩)
      | 4 => fun x t => A₂ (x ⟨2, rfl⟩) (t.snd ⟨2, rfl⟩)
      | 5 => fun x t => B₂ (x ⟨3, rfl⟩) (t.snd ⟨3, rfl⟩)⟩
  refine ⟨L, funext fun x => ?_⟩
  let e : ((∀ i : Fin 4, phaseLeg G G i) × (∀ i : Fin 4, phaseLeg G G i)) ≃
      (∀ j : Fin 6,
        (push phaseInputSites (phaseTensor M) * push phaseOutputSites (phaseTensor M)).Index j) :=
    { toFun := fun ab j => (fun k => ab.fst k.val, fun k => ab.snd k.val)
      invFun := fun q => (fun i => (q (phaseInputSites i)).fst ⟨i, rfl⟩,
        fun i => (q (phaseOutputSites i)).snd ⟨i, rfl⟩)
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun q => by
        funext j
        refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_)
        · subst hi; rfl
        · subst hi; rfl }
  have sumPhase (f : (∀ i : Fin 4, phaseLeg G G i) → K) :
      (∑ a, f a * (phaseTensor M).entry a) =
        ∑ p : G × G, f (fin4Tuple (F := phaseLeg G G) p.fst p.snd p.fst p.snd) * M p.fst p.snd := by
    let e4 : (G × G) × (G × G) ≃ (∀ i : Fin 4, phaseLeg G G i) :=
      { toFun := fun pq => fin4Tuple (F := phaseLeg G G) pq.fst.fst pq.fst.snd pq.snd.fst pq.snd.snd
        invFun := fun z => ((z 0, z 1), (z 2, z 3))
        left_inv := fun _ => rfl
        right_inv := fun z => by funext i; fin_cases i <;> rfl }
    rw [← e4.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · change f (fin4Tuple (F := phaseLeg G G) p.fst p.snd p.fst p.snd) *
        (if p.fst = p.fst ∧ p.snd = p.snd then M p.fst p.snd else 0) = _
      simp
    · intro q _ hq
      have hne : ¬ (p.fst = q.fst ∧ p.snd = q.snd) :=
        fun h => hq (Prod.ext h.left.symm h.right.symm)
      change f (fin4Tuple (F := phaseLeg G G) p.fst p.snd q.fst q.snd) *
        (if p.fst = q.fst ∧ p.snd = q.snd then M p.fst p.snd else 0) = 0
      simp [hne]
    · simp
  rw [LocalMap.eval, ← e.sum_comp, Fintype.sum_prod_type]
  let x0 : G := x 0 ⟨0, rfl⟩
  let x1 : G := x 1 ⟨1, rfl⟩
  let x4 : G := x 4 ⟨2, rfl⟩
  let x5 : G := x 5 ⟨3, rfl⟩
  have hterm (a b : ∀ i : Fin 4, phaseLeg G G i) :
      (∏ j : Fin 6, L.matrix j (x j) (e (a, b) j)) *
        (push phaseInputSites (phaseTensor M) * push phaseOutputSites (phaseTensor M)).entry
          (e (a, b)) =
      (A₀ (a 0) x0 * B₀ (a 1) x1 * A₁ (b 0) (a 2) * B₁ (b 1) (a 3) *
        A₂ x4 (b 2) * B₂ x5 (b 3)) *
        ((phaseTensor M).entry a * (phaseTensor M).entry b) := by
    rw [Fin.prod_univ_six]
    rfl
  simp_rw [hterm]
  have hinner (a : ∀ i : Fin 4, phaseLeg G G i) :
      (∑ b, (A₀ (a 0) x0 * B₀ (a 1) x1 *
        A₁ (b 0) (a 2) * B₁ (b 1) (a 3) * A₂ x4 (b 2) * B₂ x5 (b 3)) *
        ((phaseTensor M).entry a * (phaseTensor M).entry b)) =
      (∑ p : G × G, (A₀ (a 0) x0 * B₀ (a 1) x1 *
        A₁ p.fst (a 2) * B₁ p.snd (a 3) * A₂ x4 p.fst * B₂ x5 p.snd) *
        M p.fst p.snd) * (phaseTensor M).entry a := by
    have hmul :
        (∑ b, (A₀ (a 0) x0 * B₀ (a 1) x1 *
          A₁ (b 0) (a 2) * B₁ (b 1) (a 3) * A₂ x4 (b 2) * B₂ x5 (b 3)) *
          ((phaseTensor M).entry a * (phaseTensor M).entry b)) =
        (∑ b, (A₀ (a 0) x0 * B₀ (a 1) x1 *
          A₁ (b 0) (a 2) * B₁ (b 1) (a 3) * A₂ x4 (b 2) * B₂ x5 (b 3)) *
          (phaseTensor M).entry b) * (phaseTensor M).entry a := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    exact hmul.trans (congrArg (· * (phaseTensor M).entry a)
      (sumPhase fun b => A₀ (a 0) x0 * B₀ (a 1) x1 *
        A₁ (b 0) (a 2) * B₁ (b 1) (a 3) * A₂ x4 (b 2) * B₂ x5 (b 3)))
  refine (Finset.sum_congr rfl fun a _ => hinner a).trans ((sumPhase _).trans ?_)
  change (∑ i : G × G, (∑ j : G × G, _) * M i.fst i.snd) = W (x4, x5) (x0, x1)
  rw [hW]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by dsimp only [fin4Tuple]; ring

/-- A `TwoPhasesGiveWeightedSwap` decomposition yields a weighted swap tensor whose spectral price
at any 4-site boundary is bounded by the sum of two phase-tensor prices through any intermediate
sites `U, V`. -/
private theorem TwoPhasesGiveWeightedSwap.exists_price_le {K : Type*} [Field K]
    {G : Type} [Fintype G] [DecidableEq G] (S : SpectralSpace K Plane)
    {M : Matrix G G K} (hM : M ≠ 0) (h : TwoPhasesGiveWeightedSwap M) :
    ∃ w : G × G → Kˣ, ∀ A B U V C F : Plane,
      S.toPricedSpace.price ![A, B, C, F] (swapTensor fun t => (w t : K)) ≤
        S.toPricedSpace.price ![A, B, U, V] (phaseTensor M) +
          S.toPricedSpace.price ![U, V, C, F] (phaseTensor M) := by
  obtain ⟨A₀, B₀, A₁, B₁, A₂, B₂, w, hw⟩ := h
  let mat (Q : (G → K) ≃ₗ[K] (G → K)) : Matrix G G K := Q.toLinearMap.toMatrix'
  let W : Matrix (G × G) (G × G) K :=
    Matrix.of fun x y => if y.fst = x.snd ∧ y.snd = x.fst then (w x : K) else 0
  have hW (x y : G × G) :
      W x y = ∑ i : G × G, ∑ j : G × G, M j.fst j.snd * M i.fst i.snd *
        mat A₀ i.fst y.fst * mat B₀ i.snd y.snd * mat A₁ j.fst i.fst * mat B₁ j.snd i.snd *
        mat A₂ x.fst j.fst * mat B₂ x.snd j.snd := by
    have hval := hw (fun z => if z = y then 1 else 0) x
    have hmat (Q : (G → K) ≃ₗ[K] (G → K)) (u : G → K) (a : G) :
        Q u a = ∑ b, mat Q a b * u b :=
      congrFun (LinearMap.toMatrix'_mulVec Q.toLinearMap u).symm a
    have hprod (P Q : (G → K) ≃ₗ[K] (G → K)) (u : G × G → K) (a : G × G) :
        localProduct P Q u a = ∑ b : G × G, mat P a.fst b.fst * mat Q a.snd b.snd * u b := by
      simp only [localProduct, onSecond, onFirst, hmat P, hmat Q, Finset.mul_sum,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have h0 (a : G × G) : localProduct A₀ B₀ (fun z => if z = y then 1 else 0) a =
        mat A₀ a.fst y.fst * mat B₀ a.snd y.snd := by
      rw [hprod, Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [hprod A₂ B₂] at hval
    simp_rw [controlledPhase, hprod A₁ B₁, controlledPhase, h0, Finset.mul_sum] at hval
    have hswap : (w x : K) * (if x.swap = y then (1 : K) else 0) = W x y := by
      simp only [W, Matrix.of_apply, Prod.swap, Prod.ext_iff, mul_ite, mul_one, mul_zero]
      by_cases h1 : y.fst = x.snd <;> by_cases h2 : y.snd = x.fst <;> simp [h1, h2, Ne.symm]
    rw [← hswap, ← hval, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨w, fun A B U V C F => ?_⟩
  let sites : Fin 6 → Plane := ![A, B, U, V, C, F]
  have hext : sites ∘ phaseBoundarySites = ![A, B, C, F] := by funext i; fin_cases i <;> rfl
  have hin : sites ∘ phaseInputSites = ![A, B, U, V] := by funext i; fin_cases i <;> rfl
  have hout : sites ∘ phaseOutputSites = ![U, V, C, F] := by funext i; fin_cases i <;> rfl
  have hle : push phaseBoundarySites (operatorTensor W) ≤
      push phaseInputSites (phaseTensor M) * push phaseOutputSites (phaseTensor M) :=
    twoPhase_operatorTensor_le M (mat A₀) (mat B₀) (mat A₁) (mat B₁) (mat A₂) (mat B₂) W hW
  obtain ⟨zM, hzM⟩ := exists_phaseTensor_entry_ne_zero_iff.mpr hM
  have : Nonempty G := ⟨zM 0⟩
  have hW_eq : operatorTensor W = swapTensor (fun t => (w t : K)) := rfl
  have hneW : (operatorTensor W).entry (fun _ => Classical.arbitrary G) ≠ 0 := by
    simp [operatorTensor, W]
  have hprice :=
    S.toPricedSpace.price_le_of_le sites hle (push_entry_ne_zero phaseBoundarySites hneW)
  rw [S.toPricedSpace.price_mul sites (push_entry_ne_zero phaseInputSites hzM)
      (push_entry_ne_zero phaseOutputSites hzM),
    S.toPricedSpace.price_push, S.toPricedSpace.price_push, S.toPricedSpace.price_push,
    hext, hin, hout, hW_eq] at hprice
  exact hprice

/-- Exact spectral price of the unweighted 4-party swap tensor at any planar placement `x`. -/
private theorem price_swapTensor_one {K : Type*} [Field K] {G : Type}
    [Fintype G] [DecidableEq G] [Nonempty G] (S : SpectralSpace K Plane) (x : Fin 4 → Plane) :
    S.toPricedSpace.price x (swapTensor (fun _ : G × G => (1 : K))) =
      (dist (x 0) (x 3) + dist (x 1) (x 2)) * Real.log (Fintype.card G) := by
  classical
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  let e : G ≃ Fin n := Fintype.equivFin G
  let prodW : PartyTensor K (Fin 4) := wire K n 0 3 * wire K n 1 2
  have hle1 : swapTensor (fun _ : G × G => (1 : K)) ≤ prodW := by
    refine le_of_entry_eq (fun i g => (fun _ => e g, fun _ => e g)) fun z => ?_
    simp only [swapTensor, prodW, mul_entry, wire, push, unit]
    have h03 : (∀ i j : Fin 2, e (z (![0, 3] i)) = e (z (![0, 3] j))) ↔ z 0 = z 3 :=
      ⟨fun h => e.injective (h 0 1), fun h i j => by fin_cases i <;> fin_cases j <;> simp [h]⟩
    have h12 : (∀ i j : Fin 2, e (z (![1, 2] i)) = e (z (![1, 2] j))) ↔ z 1 = z 2 :=
      ⟨fun h => e.injective (h 0 1), fun h i j => by fin_cases i <;> fin_cases j <;> simp [h]⟩
    by_cases h1 : z 0 = z 3 <;> by_cases h2 : z 1 = z 2
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (h03.mpr h1), ite_eq_left (h12.mpr h2), mul_one]
    · rw [ite_eq_right fun h => h2 h.right, ite_eq_right fun h => h2 (h12.mp h), mul_zero]
    · rw [ite_eq_right fun h => h1 h.left, ite_eq_right fun h => h1 (h03.mp h), zero_mul]
    · rw [ite_eq_right fun h => h1 h.left, ite_eq_right fun h => h1 (h03.mp h), zero_mul]
  have hle2 : prodW ≤ swapTensor (fun _ : G × G => (1 : K)) := by
    let gMap : ∀ i : Fin 4, prodW.Index i → G
      | 0, u => e.symm (u.fst ⟨0, rfl⟩)
      | 1, u => e.symm (u.snd ⟨0, rfl⟩)
      | 2, u => e.symm (u.snd ⟨1, rfl⟩)
      | 3, u => e.symm (u.fst ⟨1, rfl⟩)
    refine le_of_entry_eq gMap fun u => ?_
    rw [mul_entry (wire K n 0 3) (wire K n 1 2)]
    simp only [wire, push, unit, swapTensor, gMap]
    let u0 : Fin n := (u 0).fst ⟨0, rfl⟩
    let u1 : Fin n := (u 1).snd ⟨0, rfl⟩
    let u2 : Fin n := (u 2).snd ⟨1, rfl⟩
    let u3 : Fin n := (u 3).fst ⟨1, rfl⟩
    have h03 : (∀ i j : Fin 2, (u (![0, 3] i)).fst ⟨i, rfl⟩ = (u (![0, 3] j)).fst ⟨j, rfl⟩) ↔
        u0 = u3 :=
      ⟨fun h => h 0 1, fun h i j => by
        fin_cases i <;> fin_cases j
        · rfl
        · exact h
        · exact h.symm
        · rfl⟩
    have h12 : (∀ i j : Fin 2, (u (![1, 2] i)).snd ⟨i, rfl⟩ = (u (![1, 2] j)).snd ⟨j, rfl⟩) ↔
        u1 = u2 :=
      ⟨fun h => h 0 1, fun h i j => by
        fin_cases i <;> fin_cases j
        · rfl
        · exact h
        · exact h.symm
        · rfl⟩
    by_cases h1 : u0 = u3 <;> by_cases h2 : u1 = u2
    · exact (congrArg₂ (· * ·) (ite_eq_left (h03.mpr h1)) (ite_eq_left (h12.mpr h2))).trans
        ((mul_one (1 : K)).trans
          (ite_eq_left ⟨congrArg e.symm h1, congrArg e.symm h2⟩).symm)
    · exact (congrArg (_ * ·) (ite_eq_right fun h => h2 (h12.mp h))).trans
        ((mul_zero _).trans (ite_eq_right fun h => h2 (e.symm.injective h.right)).symm)
    · exact (congrArg (· * _) (ite_eq_right fun h => h1 (h03.mp h))).trans
        ((zero_mul _).trans (ite_eq_right fun h => h1 (e.symm.injective h.left)).symm)
    · exact (congrArg (· * _) (ite_eq_right fun h => h1 (h03.mp h))).trans
        ((zero_mul _).trans (ite_eq_right fun h => h1 (e.symm.injective h.left)).symm)
  have hne1 :
      (swapTensor (fun _ : G × G => (1 : K))).entry (fun _ => Classical.arbitrary G) ≠ 0 := by
    simp [swapTensor]
  have hneW1 : (wire K n (0 : Fin 4) 3).entry (fun _ _ => ⟨0, hn⟩) ≠ 0 := by
    simp [wire, push, unit]
  have hneW2 : (wire K n (1 : Fin 4) 2).entry (fun _ _ => ⟨0, hn⟩) ≠ 0 := by
    simp [wire, push, unit]
  have hneProd : prodW.entry (fun _ => (fun _ => ⟨0, hn⟩, fun _ => ⟨0, hn⟩)) ≠ 0 :=
    mul_ne_zero hneW1 hneW2
  have heq : S.toPricedSpace.price x (swapTensor (fun _ : G × G => (1 : K))) =
      S.toPricedSpace.price x prodW :=
    le_antisymm (S.toPricedSpace.price_le_of_le x hle1 hne1)
      (S.toPricedSpace.price_le_of_le x hle2 hneProd)
  rw [heq, S.toPricedSpace.price_mul x hneW1 hneW2,
    S.toPricedSpace_hasExactWirePrices.price_wire x 0 3 hn,
    S.toPricedSpace_hasExactWirePrices.price_wire x 1 2 hn, add_mul]

private def pushSwapAt {K : Type*} [CommSemiring K] {G : Type} [Fintype G] [DecidableEq G]
    (w : G × G → K) (u : ∀ i, (push some (swapTensor w)).Index i) (k : Fin 4) : G :=
  u (some k) ⟨k, rfl⟩

private def pushPhaseAt {K : Type*} [CommSemiring K] {G : Type} [Fintype G] [DecidableEq G]
    (M : Matrix G G K) (u : ∀ i, (push some (phaseTensor M)).Index i) (k : Fin 4) : G :=
  match k with
  | 0 => u (some 0) ⟨0, rfl⟩
  | 1 => u (some 1) ⟨1, rfl⟩
  | 2 => u (some 2) ⟨2, rfl⟩
  | 3 => u (some 3) ⟨3, rfl⟩

private theorem cancel_copied_swap {K : Type*} [Field K] {G : Type}
    [Fintype G] [DecidableEq G] (w : G × G → Kˣ) (e : G ≃ Fin (Fintype.card G)) :
    let n := Fintype.card G
    let t₀ : PartyTensor K (Option (Fin 4)) := push some (swapTensor fun j => (w j : K))
    let t₁ := appendLabel t₀ none n fun u => e (pushSwapAt (fun j => (w j : K)) u 0)
    let t₂ := appendLabel t₁ none n fun u =>
      e (pushSwapAt (fun j => (w j : K)) (fun i => (u i).fst) 1)
    push some (swapTensor (fun _ : G × G => (1 : K))) ≤ t₂ := by
  classical
  intro n t₀ t₁ t₂
  let L : LocalMap K t₂.Index (push some (swapTensor (fun _ : G × G => (1 : K)))).Index :=
    ⟨fun i => match i with
      | none => fun _ u =>
          ((w (e.symm (Fin.cast (ite_eq_left rfl) u.snd),
            e.symm (Fin.cast (ite_eq_left rfl) u.fst.snd)) : K)⁻¹)
      | some k => fun a b => if b.fst.fst ⟨k, rfl⟩ = a ⟨k, rfl⟩ then 1 else 0⟩
  refine ⟨L, funext fun x => ?_⟩
  rw [LocalMap.eval]
  let y₀ : ∀ i, t₂.Index i := fun i =>
    match i with
    | none => (((fun k => nomatch k.property),
        Fin.cast (ite_eq_left rfl).symm (e (x (some 0) ⟨0, rfl⟩))),
        Fin.cast (ite_eq_left rfl).symm (e (x (some 1) ⟨1, rfl⟩)))
    | some k => ((fun j => x (some k) j, ⟨0, by simp⟩), ⟨0, by simp⟩)
  rw [Finset.sum_eq_single y₀]
  · let x0 : G := x (some 0) ⟨0, rfl⟩
    let x1 : G := x (some 1) ⟨1, rfl⟩
    let x2 : G := x (some 2) ⟨2, rfl⟩
    let x3 : G := x (some 3) ⟨3, rfl⟩
    have hprod : (∏ i : Option (Fin 4), L.matrix i (x i) (y₀ i)) = (w (x1, x0) : K)⁻¹ := by
      rw [Fintype.prod_option,
        show (∏ k : Fin 4, L.matrix (some k) (x (some k)) (y₀ (some k))) = 1 from
          Finset.prod_eq_one fun k _ => ite_eq_left rfl, mul_one]
      exact congrArg (fun p : G × G => (w p : K)⁻¹) (Prod.ext
        (by simpa [L, y₀, x1] using e.symm_apply_apply x1)
        (by simpa [L, y₀, x0] using e.symm_apply_apply x0))
    have hlhs : t₂.entry y₀ = if x0 = x3 ∧ x1 = x2 then (w (x2, x3) : K) else 0 := by
      simp [t₂, t₁, t₀, appendLabel, push, swapTensor, pushSwapAt, y₀, x0, x1, x2, x3]
    rw [hprod, hlhs]
    change (w (x1, x0) : K)⁻¹ * (if x0 = x3 ∧ x1 = x2 then (w (x2, x3) : K) else 0) =
      if x0 = x3 ∧ x1 = x2 then 1 else 0
    by_cases hcond : x0 = x3 ∧ x1 = x2
    · rw [ite_eq_left hcond, ite_eq_left hcond, ← hcond.left, ← hcond.right,
        inv_mul_cancel₀ (Units.ne_zero _)]
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
  · intro b _ hb
    by_cases hsame : ∀ k : Fin 4, b (some k) = y₀ (some k)
    · have hzero : t₂.entry b = 0 := by
        by_contra hne
        have h1 : Fin.cast (ite_eq_left rfl) (b none).snd = e ((b (some 1)).fst.fst ⟨1, rfl⟩) :=
          by_contra fun hc => hne (by dsimp only [t₂, appendLabel]; exact ite_eq_right hc)
        have h2 : Fin.cast (ite_eq_left rfl) (b none).fst.snd =
            e ((b (some 0)).fst.fst ⟨0, rfl⟩) := by_contra fun hc => hne (by
          dsimp only [t₂, t₁, appendLabel, pushSwapAt]
          rw [ite_eq_left h1, ite_eq_right hc])
        refine hb (funext fun i => Option.casesOn i (Prod.ext (Prod.ext
          (funext fun k => nomatch k.property)
          (Fin.ext (by
            simpa [y₀, congrArg (fun u => u.fst.fst ⟨0, rfl⟩) (hsame 0)] using
              congrArg Fin.val h2)))
          (Fin.ext (by
            simpa [y₀, congrArg (fun u => u.fst.fst ⟨1, rfl⟩) (hsame 1)] using
              congrArg Fin.val h1))) hsame)
      rw [hzero, mul_zero]
    · push Not at hsame
      obtain ⟨k, hk⟩ := hsame
      have : Subsingleton (Fin (if some k = none then n else 1)) := by
        rw [ite_eq_right (Option.some_ne_none k)]; infer_instance
      have hneq : (b (some k)).fst.fst ⟨k, rfl⟩ ≠ x (some k) ⟨k, rfl⟩ := fun heq => hk <|
        Prod.ext (Prod.ext (funext fun ⟨j, hj⟩ => by cases Option.some.inj hj; exact heq)
          (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
      rw [Finset.prod_eq_zero (Finset.mem_univ (some k)) (by simp [L, hneq]), zero_mul]
  · simp

/-- Any unit-weighted swap tensor costs at least `4 log |G|` on antipodal unit vectors
`![p, r, -r, -p]`. -/
private theorem weightedSwap_diameter_lower {K : Type*} [Field K] [Infinite K]
    {G : Type} [Fintype G] [DecidableEq G] [Nonempty G]
    (S : SpectralSpace K Plane) (w : G × G → Kˣ)
    {p r : Plane} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) :
    4 * Real.log (Fintype.card G) ≤
      S.toPricedSpace.price ![p, r, -r, -p] (swapTensor fun j => (w j : K)) := by
  classical
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let z : Option (Fin 4) → Plane := Option.elim' 0 ![p, r, -r, -p]
  let t₀ : PartyTensor K (Option (Fin 4)) := push some (swapTensor fun j => (w j : K))
  let t₁ := appendLabel t₀ none (Fintype.card G) fun u => e (pushSwapAt (fun j => (w j : K)) u 0)
  let t₂ := appendLabel t₁ none (Fintype.card G) fun u =>
    e (pushSwapAt (fun j => (w j : K)) (fun i => (u i).fst) 1)
  have hmatch (u : ∀ i, t₀.Index i) (hu : t₀.entry u ≠ 0) :
      u (some 0) ⟨0, rfl⟩ = u (some 3) ⟨3, rfl⟩ ∧ u (some 1) ⟨1, rfl⟩ = u (some 2) ⟨2, rfl⟩ := by
    by_contra h
    exact hu (by dsimp only [t₀, push, swapTensor]; exact ite_eq_right h)
  have hstep₁ : S.toPricedSpace.price z t₁ ≤ S.toPricedSpace.price z t₀ :=
    price_appendLabel_midpoint_le S t₀
      ⟨fun _ _ => Classical.arbitrary G, by simp [t₀, push, swapTensor]⟩
      z (some 0) (some 3) none (fun u => e (u ⟨0, rfl⟩)) (fun u => e (u ⟨3, rfl⟩))
      (fun u hu => congrArg e (hmatch u hu).left) rfl rfl
  have hne₁ : ∃ y, t₁.entry y ≠ 0 :=
    ⟨fun i => (fun _ => Classical.arbitrary G, if hi : i = none then
      Fin.cast (ite_eq_left hi).symm (e (Classical.arbitrary G)) else ⟨0, by simp [hi]⟩),
      by simp [t₁, appendLabel, t₀, push, swapTensor, pushSwapAt]⟩
  have hstep₂ : S.toPricedSpace.price z t₂ ≤ S.toPricedSpace.price z t₁ :=
    price_appendLabel_midpoint_le S t₁ hne₁ z (some 1) (some 2) none
      (fun u => e (u.fst ⟨1, rfl⟩)) (fun u => e (u.fst ⟨2, rfl⟩))
      (fun u hu => congrArg e (hmatch _ fun h0 => hu (by
        dsimp only [t₁, appendLabel]; rw [h0, ite_self])).right) (by simp [z]) rfl
  have hlow := (S.toPricedSpace.price_le_of_le z (cancel_copied_swap w e)
    (y := fun _ _ => Classical.arbitrary G) (by simp [push, swapTensor])).trans
    (hstep₂.trans hstep₁)
  rw [S.toPricedSpace.price_push, S.toPricedSpace.price_push,
    show z ∘ some = ![p, r, -r, -p] from rfl, price_swapTensor_one] at hlow
  have hd (v : Plane) (hv : ‖v‖ = 1) : dist v (-v) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, hv]; norm_num
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hd p hp, hd r hr,
    show (2 : ℝ) + 2 = 4 by norm_num] using hlow

/-- A 4-party phase tensor `phaseTensor M` pushed to sites `0, 1, 2, 3` restricts from the product
of two 3-party unit tensors sharing an auxiliary hub site `4`. -/
private theorem phaseTensor_le_unit_mul_unit {K : Type*} [Field K] {G : Type}
    [Fintype G] [DecidableEq G] (M : Matrix G G K) :
    push (![0, 1, 2, 3] : Fin 4 → Fin 5) (phaseTensor M) ≤
      push (![0, 2, 4] : Fin 3 → Fin 5) (unit K (Fin 3) (Fintype.card G)) *
        push (![1, 3, 4] : Fin 3 → Fin 5) (unit K (Fin 3) (Fintype.card G)) := by
  classical
  let n := Fintype.card G
  let e : G ≃ Fin n := Fintype.equivFin G
  let π₀ : Fin 3 → Fin 5 := ![0, 2, 4]
  let π₁ : Fin 3 → Fin 5 := ![1, 3, 4]
  let πP : Fin 4 → Fin 5 := ![0, 1, 2, 3]
  let L : LocalMap K (push π₀ (unit K (Fin 3) n) * push π₁ (unit K (Fin 3) n)).Index
      (push πP (phaseTensor M)).Index :=
    ⟨fun j => match j with
      | 0 => fun a b => if e (a ⟨0, rfl⟩) = b.fst ⟨0, rfl⟩ then 1 else 0
      | 1 => fun a b => if e (a ⟨1, rfl⟩) = b.snd ⟨0, rfl⟩ then 1 else 0
      | 2 => fun a b => if e (a ⟨2, rfl⟩) = b.fst ⟨1, rfl⟩ then 1 else 0
      | 3 => fun a b => if e (a ⟨3, rfl⟩) = b.snd ⟨1, rfl⟩ then 1 else 0
      | 4 => fun _ b => M (e.symm (b.fst ⟨2, rfl⟩)) (e.symm (b.snd ⟨2, rfl⟩))⟩
  refine ⟨L, funext fun a => ?_⟩
  let eqv : (Fin 3 → Fin n) × (Fin 3 → Fin n) ≃
      (∀ j : Fin 5, (push π₀ (unit K (Fin 3) n) * push π₁ (unit K (Fin 3) n)).Index j) :=
    { toFun := fun uv j => (fun k => uv.fst k.val, fun k => uv.snd k.val)
      invFun := fun b => (fun i => (b (π₀ i)).fst ⟨i, rfl⟩, fun i => (b (π₁ i)).snd ⟨i, rfl⟩)
      left_inv := fun ⟨u, v⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun b => by
        funext j
        refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_)
        · subst hi; rfl
        · subst hi; rfl }
  rw [LocalMap.eval, ← eqv.sum_comp, Fintype.sum_prod_type]
  have sumUnit (f : (Fin 3 → Fin n) → K) :
      (∑ u : Fin 3 → Fin n, f u * (unit K (Fin 3) n).entry u) =
        ∑ r : Fin n, f (fun _ => r) := by
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun r : Fin n => fun _ : Fin 3 => r))]
    · rw [Finset.sum_image (fun r₁ _ r₂ _ h => congrFun h 0)]
      exact Finset.sum_congr rfl fun r _ => by simp [unit_entry]
    · intro u _ hu
      have hnot : ¬ ∀ i j : Fin 3, u i = u j := fun hall =>
        hu (Finset.mem_image.mpr ⟨u 0, Finset.mem_univ _, funext fun i => hall 0 i⟩)
      simp [unit_entry, hnot]
  let a0 : G := a 0 ⟨0, rfl⟩
  let a1 : G := a 1 ⟨1, rfl⟩
  let a2 : G := a 2 ⟨2, rfl⟩
  let a3 : G := a 3 ⟨3, rfl⟩
  have hterm (u v : Fin 3 → Fin n) :
      (∏ j : Fin 5, L.matrix j (a j) (eqv (u, v) j)) *
        (push π₀ (unit K (Fin 3) n) * push π₁ (unit K (Fin 3) n)).entry (eqv (u, v)) =
      ((if e a0 = u 0 then (1 : K) else 0) * (if e a1 = v 0 then 1 else 0) *
        (if e a2 = u 1 then 1 else 0) * (if e a3 = v 1 then 1 else 0) *
        M (e.symm (u 2)) (e.symm (v 2))) *
      ((unit K (Fin 3) n).entry u * (unit K (Fin 3) n).entry v) := by
    rw [Fin.prod_univ_five, mul_entry]
    simp only [L, eqv, push, a0, a1, a2, a3]
    convert rfl
  have hinner (u : Fin 3 → Fin n) :
      (∑ v : Fin 3 → Fin n,
        ((if e a0 = u 0 then (1 : K) else 0) * (if e a1 = v 0 then 1 else 0) *
          (if e a2 = u 1 then 1 else 0) * (if e a3 = v 1 then 1 else 0) *
          M (e.symm (u 2)) (e.symm (v 2))) *
        ((unit K (Fin 3) n).entry u * (unit K (Fin 3) n).entry v)) =
      (∑ s : Fin n,
        (if e a0 = u 0 then (1 : K) else 0) * (if e a1 = s then 1 else 0) *
          (if e a2 = u 1 then 1 else 0) * (if e a3 = s then 1 else 0) *
          M (e.symm (u 2)) (e.symm s)) * (unit K (Fin 3) n).entry u := by
    refine Eq.trans ?_ (congrArg (· * (unit K (Fin 3) n).entry u)
      (sumUnit fun v => (if e a0 = u 0 then (1 : K) else 0) * (if e a1 = v 0 then 1 else 0) *
        (if e a2 = u 1 then 1 else 0) * (if e a3 = v 1 then 1 else 0) *
        M (e.symm (u 2)) (e.symm (v 2))))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  refine (Finset.sum_congr rfl fun u _ =>
    (Finset.sum_congr rfl fun v _ => hterm u v).trans (hinner u)).trans ?_
  rw [sumUnit, Finset.sum_eq_single (e a0)]
  · rw [Finset.sum_eq_single (e a1)]
    · simp only [↓reduceIte, one_mul, e.symm_apply_apply, push, phaseTensor]
      change (if e a2 = e a0 then (1 : K) else 0) * (if e a3 = e a1 then 1 else 0) * M a0 a1 =
        if a0 = a2 ∧ a1 = a3 then M a0 a1 else 0
      by_cases h02 : a0 = a2 <;> by_cases h13 : a1 = a3 <;>
        simp [h02, h13, eq_comm, e.apply_eq_iff_eq]
    · intro s _ hs; simp [Ne.symm hs]
    · simp
  · intro r _ hr; simp [Ne.symm hr]
  · simp

/-- Upper bound on the spectral price of any nonzero `phaseTensor M` via the two matched
common-label triangles through the origin. -/
private theorem phaseTensor_commonLabel_le {K : Type*} [Field K] [Infinite K]
    {G : Type} [Fintype G] [DecidableEq G]
    (S : SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {M : Matrix G G K} (hM : M ≠ 0) (x : Fin 4 → Plane) :
    S.toPricedSpace.price x (phaseTensor M) ≤
      Real.log (Fintype.card G) / 2 *
        (dist (x 0) (x 2) + ‖x 0‖ + ‖x 2‖ + dist (x 1) (x 3) + ‖x 1‖ + ‖x 3‖) := by
  obtain ⟨zM, hzM⟩ := exists_phaseTensor_entry_ne_zero_iff.mpr hM
  have : Nonempty G := ⟨zM 0⟩
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  let π₀ : Fin 3 → Fin 5 := ![0, 2, 4]
  let π₁ : Fin 3 → Fin 5 := ![1, 3, 4]
  let πP : Fin 4 → Fin 5 := ![0, 1, 2, 3]
  let sites : Fin 5 → Plane := ![x 0, x 1, x 2, x 3, 0]
  have hneU : (unit K (Fin 3) n).entry (fun _ => ⟨0, hn⟩) ≠ 0 := by simp [unit_entry]
  have hp := S.toPricedSpace.price_le_of_le sites (phaseTensor_le_unit_mul_unit M)
    (push_entry_ne_zero πP hzM)
  rw [S.toPricedSpace.price_mul sites (push_entry_ne_zero π₀ hneU) (push_entry_ne_zero π₁ hneU),
    S.toPricedSpace.price_push, S.toPricedSpace.price_push, S.toPricedSpace.price_push] at hp
  have hP : sites ∘ πP = x := by funext i; fin_cases i <;> rfl
  have h0 : sites ∘ π₀ = ![x 0, x 2, 0] := by funext i; fin_cases i <;> rfl
  have h1 : sites ∘ π₁ = ![x 1, x 3, 0] := by funext i; fin_cases i <;> rfl
  rw [hP, h0, h1, price_unit_triangle S hhom hconv (x 0) (x 2) 0 hn,
    price_unit_triangle S hhom hconv (x 1) (x 3) 0 hn] at hp
  simp only [dist_zero_right, dist_zero_left] at hp
  linarith

private theorem move_leg0_restriction {K : Type*} [Field K] {G : Type}
    [Fintype G] [DecidableEq G] (M : Matrix G G K) (e : G ≃ Fin (Fintype.card G)) :
    let n := Fintype.card G
    let t₀ : PartyTensor K (Option (Fin 4)) := push some (phaseTensor M)
    let π₁ : Fin 4 → Option (Fin 4) := ![none, some 1, some 2, some 3]
    push π₁ (phaseTensor M) ≤ appendLabel t₀ none n fun u => e (pushPhaseAt M u 0) := by
  classical
  intro n t₀ π₁
  have hπ (k : Fin 4) (hk : k ≠ 0) : π₁ k = some k := by
    fin_cases k <;> simp_all [π₁]
  let L : LocalMap K (appendLabel t₀ none n fun u => e (pushPhaseAt M u 0)).Index
      (push π₁ (phaseTensor M)).Index :=
    ⟨fun i => match i with
      | none => fun a b =>
          if e (a ⟨0, rfl⟩) = Fin.cast (ite_eq_left rfl) b.snd then 1 else 0
      | some k => if hk : k = 0 then fun _ _ => 1 else fun a b =>
          if b.fst ⟨k, rfl⟩ = a ⟨k, hπ k hk⟩ then 1 else 0⟩
  refine ⟨L, funext fun a => ?_⟩
  rw [LocalMap.eval]
  let mkSome (k : Fin 4) (g : (phaseTensor M).Index k) :
      (appendLabel t₀ none n fun u => e (pushPhaseAt M u 0)).Index (some k) :=
    (fun ⟨j, hj⟩ => Option.some.inj hj ▸ g, ⟨0, by simp⟩)
  let y₀ : ∀ i, (appendLabel t₀ none n fun u => e (pushPhaseAt M u 0)).Index i := fun i =>
    match i with
    | none => ((fun k => nomatch k.property),
        Fin.cast (ite_eq_left rfl).symm (e (a none ⟨0, rfl⟩)))
    | some 0 => mkSome 0 (a none ⟨0, rfl⟩)
    | some 1 => mkSome 1 (a (some 1) ⟨1, rfl⟩)
    | some 2 => mkSome 2 (a (some 2) ⟨2, rfl⟩)
    | some 3 => mkSome 3 (a (some 3) ⟨3, rfl⟩)
  rw [Finset.sum_eq_single y₀]
  · rw [show (∏ i : Option (Fin 4), L.matrix i (a i) (y₀ i)) = 1 by
      rw [Fintype.prod_option, Fin.prod_univ_four]
      simp [L, y₀, mkSome], one_mul]
    simp only [appendLabel, t₀, push, phaseTensor, pushPhaseAt, y₀, mkSome, Fin.cast_eq_self,
      ↓reduceIte]
    convert rfl <;> rfl
  · intro b _ hb
    have hsub (k : Fin 4) : Subsingleton (Fin (if some k = none then n else 1)) := by
      rw [ite_eq_right (Option.some_ne_none k)]
      infer_instance
    by_cases hrest : b none = y₀ none ∧ ∀ k : Fin 4, k ≠ 0 → b (some k) = y₀ (some k)
    · have hzero : (appendLabel t₀ none n fun u => e (pushPhaseAt M u 0)).entry b = 0 := by
        simp only [appendLabel, pushPhaseAt]
        by_cases h1 : Fin.cast (ite_eq_left rfl) (b none).snd = e ((b (some 0)).fst ⟨0, rfl⟩)
        · exfalso
          have h0 : (b (some 0)).fst ⟨0, rfl⟩ = a none ⟨0, rfl⟩ :=
            e.injective (h1.symm.trans (by rw [hrest.left]; simp [y₀]))
          refine hb (funext fun i => Option.casesOn i hrest.left fun k => ?_)
          by_cases hk : k = 0
          · subst hk
            exact Prod.ext (funext fun ⟨j, hj⟩ => by cases Option.some.inj hj; exact h0)
              (Subsingleton.elim _ _)
          · exact hrest.right k hk
        · exact ite_eq_right h1
      rw [hzero, mul_zero]
    · have hzero : (∏ i : Option (Fin 4), L.matrix i (a i) (b i)) = 0 := by
        rcases not_and_or.mp hrest with h0 | hsome
        · refine Finset.prod_eq_zero (Finset.mem_univ none) (ite_eq_right fun heq => h0 ?_)
          exact Prod.ext (funext fun k => nomatch k.property)
            (Fin.ext (by simpa [y₀] using congrArg Fin.val heq.symm))
        · push Not at hsome
          obtain ⟨k, hk, hbk⟩ := hsome
          refine Finset.prod_eq_zero (Finset.mem_univ (some k)) ?_
          have hneq : (b (some k)).fst ⟨k, rfl⟩ ≠ a (some k) ⟨k, hπ k hk⟩ := fun heq => hbk <|
            Prod.ext (funext fun ⟨j, hj⟩ => by
              cases Option.some.inj hj
              fin_cases k <;> first | exact absurd rfl hk | exact heq) (Subsingleton.elim _ _)
          simp [L, hk, hneq]
      rw [hzero, zero_mul]
  · simp

/-- Moving leg `0` of `phaseTensor M` to any site `x` increases its spectral price by at most
`(log |G| / 2) * (‖x - A‖ + ‖x - A'‖ - ‖A - A'‖)`. -/
private theorem phaseTensor_move_leg0_le {K : Type*} [Field K] [Infinite K]
    {G : Type} [Fintype G] [DecidableEq G]
    (S : SpectralSpace K Plane) {M : Matrix G G K} (hM : M ≠ 0) (A B A' B' x : Plane) :
    S.toPricedSpace.price ![x, B, A', B'] (phaseTensor M) ≤
      S.toPricedSpace.price ![A, B, A', B'] (phaseTensor M) +
        Real.log (Fintype.card G) / 2 * (‖x - A‖ + ‖x - A'‖ - ‖A - A'‖) := by
  classical
  let n := Fintype.card G
  let e : G ≃ Fin n := Fintype.equivFin G
  let z : Option (Fin 4) → Plane := Option.elim' x ![A, B, A', B']
  let t₀ : PartyTensor K (Option (Fin 4)) := push some (phaseTensor M)
  have hmatch (u : ∀ i, t₀.Index i) (hu : t₀.entry u ≠ 0) :
      e (u (some 0) ⟨0, rfl⟩) = e (u (some 2) ⟨2, rfl⟩) := by
    simp only [t₀, push, phaseTensor] at hu
    split_ifs at hu with hc
    · exact congrArg e hc.left
    · exact absurd rfl hu
  obtain ⟨zM, hzM⟩ := exists_phaseTensor_entry_ne_zero_iff.mpr hM
  have hne₀ : ∃ y, t₀.entry y ≠ 0 := ⟨fun _ j => zM j.val, push_entry_ne_zero some hzM⟩
  have hcopy := S.price_appendLabel_le t₀ hne₀ z (some 0) (some 2) none
    (fun u => e (u ⟨0, rfl⟩)) (fun u => e (u ⟨2, rfl⟩)) hmatch
  let π₁ : Fin 4 → Option (Fin 4) := ![none, some 1, some 2, some 3]
  have hfin := (S.toPricedSpace.price_le_of_le z (move_leg0_restriction M e)
    (push_entry_ne_zero π₁ hzM)).trans hcopy
  rw [S.toPricedSpace.price_push, S.toPricedSpace.price_push] at hfin
  have hz₁ : z ∘ π₁ = ![x, B, A', B'] := by funext i; fin_cases i <;> rfl
  have hz₀ : z ∘ some = ![A, B, A', B'] := by funext i; fin_cases i <;> rfl
  rw [hz₁, hz₀] at hfin
  have hd1 : dist (z (some 0)) (z none) = ‖x - A‖ := by rw [dist_comm, dist_eq_norm]; rfl
  have hd2 : dist (z (some 2)) (z none) = ‖x - A'‖ := by rw [dist_comm, dist_eq_norm]; rfl
  have hd3 : dist (z (some 0)) (z (some 2)) = ‖A - A'‖ := by rw [dist_eq_norm]; rfl
  rw [hd1, hd2, hd3] at hfin
  linarith

private theorem phaseTensor_swap_axes {K : Type*} [CommSemiring K] {G : Type}
    [Fintype G] [DecidableEq G] (M : Matrix G G K) :
    push (![1, 0, 3, 2] : Fin 4 → Fin 4) (phaseTensor M) ≤ phaseTensor Mᵀ ∧
      phaseTensor Mᵀ ≤ push (![1, 0, 3, 2] : Fin 4 → Fin 4) (phaseTensor M) := by
  have hite {p q : Prop} {dp : Decidable p} {dq : Decidable q} {a b : K} (h : p ↔ q) :
      @ite K p dp a b = @ite K q dq a b := by
    by_cases hp : p
    · exact (ite_eq_left hp).trans (ite_eq_left (h.mp hp)).symm
    · exact (ite_eq_right hp).trans (ite_eq_right (mt h.mpr hp)).symm
  constructor
  · refine le_of_entry_eq (fun i => match i with
      | 0 => fun a => a ⟨1, rfl⟩
      | 1 => fun a => a ⟨0, rfl⟩
      | 2 => fun a => a ⟨3, rfl⟩
      | 3 => fun a => a ⟨2, rfl⟩) fun z => ?_
    dsimp only [push, phaseTensor, Matrix.transpose_apply]
    exact hite and_comm
  · refine le_of_entry_eq (fun i => match i with
      | 0 => fun a ⟨j, hj⟩ => by
          have : j = 1 := by fin_cases j <;> simp at hj ⊢
          subst this; exact a
      | 1 => fun a ⟨j, hj⟩ => by
          have : j = 0 := by fin_cases j <;> simp at hj ⊢
          subst this; exact a
      | 2 => fun a ⟨j, hj⟩ => by
          have : j = 3 := by fin_cases j <;> simp at hj ⊢
          subst this; exact a
      | 3 => fun a ⟨j, hj⟩ => by
          have : j = 2 := by fin_cases j <;> simp at hj ⊢
          subst this; exact a) fun z => ?_
    dsimp only [push, phaseTensor, Matrix.transpose_apply]
    exact hite and_comm

/-- Moving both input legs `0, 1` of `phaseTensor M` to arbitrary sites `x, y` increases its
spectral price by at most `(log |G| / 2) * (‖x - A‖ + ‖x - A'‖ - ‖A - A'‖ + ‖y - B‖ + ‖y - B'‖ -
‖B - B'‖)`. -/
private theorem phaseTensor_move_inputs_le {K : Type*} [Field K] [Infinite K]
    {G : Type} [Fintype G] [DecidableEq G]
    (S : SpectralSpace K Plane) {M : Matrix G G K} (hM : M ≠ 0) (A B A' B' x y : Plane) :
    S.toPricedSpace.price ![x, y, A', B'] (phaseTensor M) ≤
      S.toPricedSpace.price ![A, B, A', B'] (phaseTensor M) +
        Real.log (Fintype.card G) / 2 *
          (‖x - A‖ + ‖x - A'‖ - ‖A - A'‖ + ‖y - B‖ + ‖y - B'‖ - ‖B - B'‖) := by
  have h1 := phaseTensor_move_leg0_le S hM A B A' B' x
  have hMt : Mᵀ ≠ 0 := fun h => hM (Matrix.transpose_eq_zero.mp h)
  have h2 := phaseTensor_move_leg0_le S hMt B x B' A' y
  have hswap (u v u' v' : Plane) :
      S.toPricedSpace.price ![u, v, u', v'] (phaseTensor M) =
        S.toPricedSpace.price ![v, u, v', u'] (phaseTensor Mᵀ) := by
    obtain ⟨zM, hzM⟩ := exists_phaseTensor_entry_ne_zero_iff.mpr hM
    obtain ⟨zMt, hzMt⟩ := exists_phaseTensor_entry_ne_zero_iff.mpr hMt
    have ⟨hl, hr⟩ := phaseTensor_swap_axes M
    have heq : S.toPricedSpace.price ![v, u, v', u'] (push ![1, 0, 3, 2] (phaseTensor M)) =
        S.toPricedSpace.price ![v, u, v', u'] (phaseTensor Mᵀ) :=
      le_antisymm (S.toPricedSpace.price_le_of_le _ hl (push_entry_ne_zero _ hzM))
        (S.toPricedSpace.price_le_of_le _ hr hzMt)
    rw [S.toPricedSpace.price_push] at heq
    have hcomp : (![v, u, v', u'] : Fin 4 → Plane) ∘ ![1, 0, 3, 2] = ![u, v, u', v'] := by
      funext i; fin_cases i <;> rfl
    rwa [hcomp] at heq
  rw [← hswap x y A' B', ← hswap x B A' B'] at h2
  linarith

private theorem sublinearPrice_of_spectralPlane {K : Type*} [Field K]
    (S : SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {I : Type} [Fintype I] [DecidableEq I]
    (t : PartyTensor K I) {y : ∀ i, t.Index i} (hy : t.entry y ≠ 0) :
    SublinearPrice (fun z : I → Plane => S.toPricedSpace.price z t) := by
  refine ⟨fun c hc z => ?_, fun x z => price_add_le_of_homogeneous_convex S hhom hconv x z t hy⟩
  rcases hc.eq_or_lt with rfl | hpos
  · simp only [zero_smul, zero_mul]
    exact S.toPricedSpace.price_const (0 : Plane) hy
  · exact hhom z t _ hy c hpos

private theorem price_single_le_log_card {K : Type*} [Field K]
    {I : Type} [Fintype I] [DecidableEq I]
    (S : SpectralSpace K Plane) (t : PartyTensor K I) {y : ∀ i, t.Index i} (hy : t.entry y ≠ 0)
    (i : I) (v : Plane) :
    S.toPricedSpace.price (Pi.single i v) t ≤
      Real.log (Fintype.card (t.Index i)) * ‖v‖ := by
  have ht := S.toPricedSpace.transport (Pi.single i v) (fun _ => (0 : Plane)) t hy
  rw [S.toPricedSpace.price_const (0 : Plane) hy, sub_zero] at ht
  refine (le_abs_self _).trans (ht.trans_eq ?_)
  rw [Finset.sum_eq_single i]
  · simp [dist_zero_right, mul_comm]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- **Exact rectangle saturation for finite abelian character tables:** over any infinite field `K`
and any homogeneous, jointly convex spectral plane `S : SpectralSpace K Plane`, for every
admissible finite abelian group `G`, character enumeration `e : G ≃ Character G K`, and `L ≥ 0`,
```
S.toPricedSpace.price (rectangleSites L W) (phaseTensor ((fourierMatrix G K).submatrix e id)) =
  (L + Real.sqrt (L ^ 2 + W ^ 2)) * Real.log (Fintype.card G).
``` -/
theorem fourier_rectanglePrice {K : Type*} [Field K] [Infinite K]
    (S : SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (had : Admissible G K) (e : G ≃ Character G K) {L : ℝ} (hL : 0 ≤ L) (W : ℝ) :
    S.toPricedSpace.price (rectangleSites L W)
        (phaseTensor ((fourierMatrix G K).submatrix e id)) =
      (L + Real.sqrt (L ^ 2 + W ^ 2)) * Real.log (Fintype.card G) := by
  have : Nonempty G := ⟨0⟩
  let M := (fourierMatrix G K).submatrix e id
  have hM : M ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    exact Units.ne_zero (e 0 (Multiplicative.ofAdd (0 : G))) this
  obtain ⟨zM, hzM⟩ := exists_phaseTensor_entry_ne_zero_iff.mpr hM
  let m : ℝ := Real.log (Fintype.card G)
  have hm : 0 ≤ m := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := G))
  have hupper : S.toPricedSpace.price (rectangleSites L W) (phaseTensor M) ≤
      (L + Real.sqrt (L ^ 2 + W ^ 2)) * m := by
    have hc := phaseTensor_commonLabel_le S hhom hconv hM (rectangleSites L W)
    rw [(rectangle_vertical hL W).left, (rectangle_vertical hL W).right] at hc
    simp only [rectangle_norm] at hc
    exact hc.trans_eq (by ring)
  rcases hm.eq_or_lt with hzero | hpos
  · have htr := S.toPricedSpace.transport (rectangleSites L W) (fun _ => (0 : Plane))
      (phaseTensor M) hzM
    rw [S.toPricedSpace.price_const (0 : Plane) hzM, sub_zero] at htr
    have hcard (i : Fin 4) : Fintype.card ((phaseTensor M).Index i) = Fintype.card G := by
      fin_cases i <;> rfl
    simp only [hcard, show Real.log (Fintype.card G : ℝ) = 0 from hzero.symm, mul_zero,
      Finset.sum_const_zero] at htr
    have h0 := abs_nonpos_iff.mp htr
    rw [h0, show Real.log (Fintype.card G : ℝ) = m from rfl, ← hzero, mul_zero]
  obtain ⟨w, hwire⟩ := (twoPhases_characterTable_weightedSwap had e).exists_price_le S hM
  let sw := swapTensor fun j => (w j : K)
  have hneSw : sw.entry (fun _ => (0 : G)) ≠ 0 := by simp [sw, swapTensor]
  have hsubM := sublinearPrice_of_spectralPlane S hhom hconv (phaseTensor M) hzM
  have hsubSw := sublinearPrice_of_spectralPlane S hhom hconv sw hneSw
  have hcommonCenter (x : Fin 4 → Plane) (U : Plane) :
      S.toPricedSpace.price x (phaseTensor M) ≤ m / 2 *
        (dist (x 0) (x 2) + dist (x 0) U + dist (x 2) U +
          dist (x 1) (x 3) + dist (x 1) U + dist (x 3) U) := by
    let c : Fin 4 → Plane := fun _ => U
    have hshift := price_add_const_of_homogeneous_convex S hhom hconv (x - c) U
      (phaseTensor M) hzM
    have hsubEq : (fun i => (x - c) i + U) = x := by funext i; simp [c]
    rw [hsubEq] at hshift
    rw [hshift]
    simpa [c, dist_eq_norm, sub_sub_sub_cancel_right] using
      phaseTensor_commonLabel_le S hhom hconv hM (x - c)
  have h₁ (A U A' : Plane) :
      S.toPricedSpace.price ![A, U, A', U] (phaseTensor M) ≤
        m / 2 * (‖A - A'‖ + ‖A' - U‖ + ‖U - A‖) := by
    simpa [dist_eq_norm, norm_sub_rev U A, add_comm, add_left_comm, add_assoc] using
      hcommonCenter ![A, U, A', U] U
  have h₂ (B U B' : Plane) :
      S.toPricedSpace.price ![U, B, U, B'] (phaseTensor M) ≤
        m / 2 * (‖B' - B‖ + ‖B - U‖ + ‖U - B'‖) := by
    simpa [dist_eq_norm, norm_sub_rev B' B, norm_sub_rev U B', add_comm, add_left_comm,
      add_assoc] using hcommonCenter ![U, B, U, B'] U
  have hforce (p r : Plane) (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) :
      IsNormalizedForce m (fun x => S.toPricedSpace.price x (phaseTensor M))
        ![p, r, -((1 / 2 : ℝ) • (p + r)), -((1 / 2 : ℝ) • (p + r))] :=
    exact_swap_first_phase_force hpos hsubSw hsubM
      (fun i v => price_single_le_log_card S sw hneSw i v)
      hwire h₁ h₂ hp hr (weightedSwap_diameter_lower S w hp hr)
  have hlow := fourLeg_lowerBound_of_force_and_copy m
    (fun x => S.toPricedSpace.price x (phaseTensor M))
    (rectangleSites L W 0) (rectangleSites L W 1) (rectangleSites L W 2) (rectangleSites L W 3)
    hforce (phaseTensor_move_inputs_le S hM _ _ _ _)
  have hvec : ![rectangleSites L W 0, rectangleSites L W 1, rectangleSites L W 2,
      rectangleSites L W 3] = rectangleSites L W := by
    funext i; fin_cases i <;> rfl
  rw [hvec] at hlow
  simp only [← dist_eq_norm, (rectangle_vertical hL W).left, (rectangle_vertical hL W).right,
    (rectangle_cross L W).left, (rectangle_cross L W).right] at hlow
  exact le_antisymm hupper (le_of_eq_of_le (by ring) hlow)

end ContractionAndSaturation

end Cslib.Circuits

