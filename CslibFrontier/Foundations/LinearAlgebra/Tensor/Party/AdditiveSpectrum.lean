/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Extension
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Semiring
import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Asymptotic
import CslibFrontier.Foundations.Analysis.SpecificLimits.TensorPower

/-!
# Additive spectral points of party tensors

An *additive spectral point* on a nonempty finite set `I` of parties
(`Cslib.PartyTensor.AdditiveSpectralPoint`) is a monotone semiring homomorphism from the
restriction semiring of tensors over `I` (module
`CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Semiring`) to `ℝ≥0`: a nonnegative
function on tensors, monotone under restriction, multiplicative on tensor products and additive
on block direct sums. These are the spectral points of [OpenAI2026EuclideanSpectrum, §2.1,
p. 7], the points of Strassen's asymptotic spectrum, and the points of the spectrum of the
restriction semiring in the sense of `Cslib.SemiringSpectrum.points`
(`Cslib.PartyTensor.AdditiveSpectralPoint.range_eq_points`).

Every additive point is a spectral point in the sense of
`CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Spectrum`
(`Cslib.PartyTensor.AdditiveSpectralPoint.toSpectralPoint`), and the additive points are exactly
the spectral points that add on block direct sums
(`Cslib.PartyTensor.AdditiveSpectralPoint.equivIsAdditive`). Matrix rank on two parties and the
two-site prices on placements that use both sites are additive
(`Cslib.PartyTensor.AdditiveSpectralPoint.matrixRank`,
`Cslib.PartyTensor.AdditiveSpectralPoint.twoSite`).

Over a field, matrix rank is the unique additive point on two parties. Each tensor is mutually
restrictable with a unit tensor, where all additive points agree.

Over a field, the additive points decide asymptotic restriction. This is the party-tensor
instance of the comparison part of Strassen's spectral characterization [Strassen1988, Corollary
2.6, pp. 114–115, and Theorem 3.2, p. 117], expressed by a fixed-`k` power bound and derived here
from strict comparison: if `t` is nonzero, then
`F s ≤ F t` at every additive point exactly when for every `k` some constant `C` makes
`s ^ (k * r)` a restriction of `C * 2 ^ r` copies of `t ^ (k * r)` for every `r`
(`Cslib.PartyTensor.AdditiveSpectralPoint.forall_le_iff_pow_le`). Allowing all spectral points
also covers zero supply, by testing the support point
(`Cslib.PartyTensor.SpectralPoint.forall_le_iff_pow_le`).

## Main definitions

* `Cslib.PartyTensor.AdditiveSpectralPoint`: additive spectral points.
* `Cslib.PartyTensor.AdditiveSpectralPoint.toSpectralPoint`,
  `Cslib.PartyTensor.AdditiveSpectralPoint.ofIsAdditive`: the forgetful map and its inverse on
  additive spectral points.
* `Cslib.PartyTensor.AdditiveSpectralPoint.matrixRank`,
  `Cslib.PartyTensor.AdditiveSpectralPoint.twoSite`: matrix rank and two-site prices.

## Main results

* `Cslib.PartyTensor.AdditiveSpectralPoint.range_eq_points`: the additive points are the
  spectrum of the restriction semiring.
* `Cslib.PartyTensor.AdditiveSpectralPoint.isAdditive`,
  `Cslib.PartyTensor.AdditiveSpectralPoint.equivIsAdditive`: additive points are the additive
  spectral points.
* `Cslib.PartyTensor.SpectralPoint.isAdditive_iff_map_unit`: normalization on positive diagonals
  characterizes additivity. In particular, a spectral space gives additive points at every
  placement of positive rate (`Cslib.PartyTensor.SpectralSpace.point_isAdditive`).
* `Cslib.PartyTensor.AdditiveSpectralPoint.forall_le_iff_pow_le`: the additive points
  characterize asymptotic restriction.
* `Cslib.PartyTensor.AdditiveSpectralPoint.exists_le_apply_iff_pow_le_unit`: one point
  witnesses a lower bound with base greater than one on the ranks of all tensor powers.

## References

* [OpenAI2026EuclideanSpectrum], §2.1, p. 7 (spectral points, matrix rank across a cut) and
  §2.4, Lemma 2.2 (strict comparison)
* [OpenAI2026MatrixExponentNineFourths], §3.2
* [Strassen1988], Corollary 2.6, pp. 114–115, and Theorem 3.2, p. 117
-/

public section

namespace Cslib.PartyTensor

open scoped NNReal

variable {K : Type*} [CommSemiring K] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- An *additive spectral point* on the tensors over the parties `I`: a monotone semiring
homomorphism from the classes of tensors under mutual restriction, with the block direct sum as
addition and the tensor product as multiplication, to `ℝ≥0` [OpenAI2026EuclideanSpectrum, §2.1,
p. 7]. -/
structure AdditiveSpectralPoint (K : Type*) [CommSemiring K] (I : Type) [Fintype I]
    [DecidableEq I] [Nonempty I] where
  /-- The point as a semiring homomorphism on classes of tensors. -/
  toRingHom : Antisymmetrization (PartyTensor K I) (· ≤ ·) →+* ℝ≥0
  monotone' : Monotone toRingHom

namespace AdditiveSpectralPoint

instance : CoeFun (AdditiveSpectralPoint K I) fun _ => PartyTensor K I → ℝ≥0 :=
  ⟨fun F t => F.toRingHom (toAntisymmetrization (· ≤ ·) t)⟩

variable (F : AdditiveSpectralPoint K I)

theorem apply_eq (t : PartyTensor K I) : F t = F.toRingHom (toAntisymmetrization (· ≤ ·) t) :=
  rfl

@[ext] theorem ext {F G : AdditiveSpectralPoint K I} (h : ∀ t, F t = G t) : F = G := by
  obtain ⟨f, _⟩ := F
  obtain ⟨g, _⟩ := G
  congr 1
  exact RingHom.ext (Quotient.ind h)

/-- The additive points are the points of the spectrum of the restriction semiring. -/
theorem range_eq_points :
    Set.range (fun F : AdditiveSpectralPoint K I => ⇑F.toRingHom) =
      SemiringSpectrum.points (Antisymmetrization (PartyTensor K I) (· ≤ ·)) :=
  Set.ext fun _ => ⟨fun ⟨F, hF⟩ => ⟨F.toRingHom, F.monotone', hF⟩, fun ⟨g, hg, hv⟩ => ⟨⟨g, hg⟩, hv⟩⟩

/-- An additive point is monotone under restriction. -/
theorem monotone : Monotone F := fun _ _ h =>
  F.monotone' (toAntisymmetrization_le_toAntisymmetrization_iff.2 h)

/-- An additive point adds values on block direct sums. -/
theorem map_directSum (s t : PartyTensor K I) : F (s.directSum t) = F s + F t :=
  map_add F.toRingHom (toAntisymmetrization (· ≤ ·) s) (toAntisymmetrization (· ≤ ·) t)

@[simp] theorem apply_one : F 1 = 1 := map_one F.toRingHom

/-- An additive point is `n` at the unit tensor of size `n` [OpenAI2026EuclideanSpectrum, §2.1,
p. 7]. -/
theorem map_unit (n : ℕ) : F (unit K I n) = n := by
  rw [apply_eq, toAntisymmetrization_unit, map_natCast]

/-- An additive point at a covered tensor is at most the sum of its values at the members of the
cover. -/
theorem le_sum {κ : Type} [Fintype κ] {s : PartyTensor K I} {b : κ → PartyTensor K I}
    (h : s.CoveredBy b) : F s ≤ ∑ k, F (b k) :=
  (F.monotone' (toAntisymmetrization_le_sum_iff.mpr h)).trans_eq (map_sum F.toRingHom _ _)

/-- An additive point as a spectral point. -/
@[expose] def toSpectralPoint : SpectralPoint K I where
  toFun t := F t
  nonneg t := (F t).coe_nonneg
  map_one := congrArg NNReal.toReal (map_one F.toRingHom)
  map_mul s t := (congrArg NNReal.toReal (map_mul F.toRingHom (toAntisymmetrization (· ≤ ·) s)
    (toAntisymmetrization (· ≤ ·) t))).trans (NNReal.coe_mul _ _)
  le_sum _ _ h := by exact_mod_cast F.le_sum h

@[simp] theorem toSpectralPoint_apply (t : PartyTensor K I) : F.toSpectralPoint t = F t := rfl

/-- A shared bit has exponent one when every party receives a leg. -/
theorem unitExponent_of_surjective {J : Type} [Fintype J] [DecidableEq J] {π : J → I}
    (hπ : Function.Surjective π) : F.toSpectralPoint.unitExponent π = 1 := by
  rw [SpectralPoint.unitExponent, F.toSpectralPoint.congr (antisymmRel_push_unit π hπ 2),
    toSpectralPoint_apply, map_unit, Nat.cast_ofNat, NNReal.coe_ofNat]
  exact Real.logb_self_eq_one one_lt_two

/-- The spectral point of an additive point adds on block direct sums. -/
theorem isAdditive : F.toSpectralPoint.IsAdditive := fun s t => by
  simp [map_directSum]

/-- A spectral point that adds on block direct sums as an additive point. -/
@[expose] def ofIsAdditive (F : SpectralPoint K I) (hF : F.IsAdditive) :
    AdditiveSpectralPoint K I where
  toRingHom :=
    { toFun := Quotient.lift (fun t => (⟨F t, F.nonneg t⟩ : ℝ≥0)) fun _ _ h => NNReal.eq (F.congr h)
      map_one' := NNReal.eq F.map_one
      map_mul' x y := by
        induction x using Antisymmetrization.ind
        induction y using Antisymmetrization.ind
        exact NNReal.eq (F.map_mul _ _)
      map_zero' := NNReal.eq (F.eq_zero fun _ => rfl)
      map_add' x y := by
        induction x using Antisymmetrization.ind
        induction y using Antisymmetrization.ind
        exact NNReal.eq (hF _ _) }
  monotone' x y h := by
    induction x using Antisymmetrization.ind
    induction y using Antisymmetrization.ind
    exact F.monotone (toAntisymmetrization_le_toAntisymmetrization_iff.1 h)

@[simp] theorem coe_ofIsAdditive_apply (F : SpectralPoint K I) (hF : F.IsAdditive)
    (t : PartyTensor K I) : (ofIsAdditive F hF t : ℝ) = F t := rfl

theorem toSpectralPoint_ofIsAdditive (F : SpectralPoint K I) (hF : F.IsAdditive) :
    (ofIsAdditive F hF).toSpectralPoint = F :=
  SpectralPoint.ext fun _ => rfl

/-- The additive points are the spectral points that add on block direct sums. -/
def equivIsAdditive :
    AdditiveSpectralPoint K I ≃ {F : SpectralPoint K I // F.IsAdditive} where
  toFun F := ⟨F.toSpectralPoint, F.isAdditive⟩
  invFun F := ofIsAdditive F.val F.property
  left_inv _ := ext fun _ => NNReal.eq rfl
  right_inv F := Subtype.ext (toSpectralPoint_ofIsAdditive F.val F.property)

/-! ### Matrix rank and two-site prices -/

/-- Matrix rank on two-party tensors as an additive point. -/
noncomputable def matrixRank (K : Type*) [Field K] : AdditiveSpectralPoint K (Fin 2) :=
  ofIsAdditive (SpectralPoint.matrixRank K) SpectralPoint.matrixRank_isAdditive

@[simp] theorem matrixRank_apply {K : Type*} [Field K] (t : PartyTensor K (Fin 2)) :
    matrixRank K t = t.toMatrix.rank :=
  NNReal.eq (by simp [matrixRank])

theorem toSpectralPoint_matrixRank (K : Type*) [Field K] :
    (matrixRank K).toSpectralPoint = SpectralPoint.matrixRank K :=
  toSpectralPoint_ofIsAdditive _ _

/-- Matrix rank is the only additive point on two parties over a field. -/
instance {K : Type*} [Field K] : Subsingleton (AdditiveSpectralPoint K (Fin 2)) where
  allEq F G := ext fun t => by
    rw [apply_eq, G.apply_eq, (toAntisymmetrization_eq _ _ _).mpr (antisymmRel_unit_rank t),
      toAntisymmetrization_unit, map_natCast, map_natCast]

/-- The point of a two-site price model at a placement that uses both sites, as an additive
point: the rank of the matrix across the cut between the two sites. -/
noncomputable def twoSite (K : Type*) [Field K] {X : Type*} [MetricSpace X] (e : X ≃ Fin 2)
    (z : I → X) (hz : Function.Surjective z) : AdditiveSpectralPoint K I :=
  ofIsAdditive ((PricedSpace.twoSite K e).point z)
    ((PricedSpace.twoSite_point_isAdditive_iff e z).2 hz)

theorem toSpectralPoint_twoSite (K : Type*) [Field K] {X : Type*} [MetricSpace X] (e : X ≃ Fin 2)
    (z : I → X) (hz : Function.Surjective z) :
    (twoSite K e z hz).toSpectralPoint = (PricedSpace.twoSite K e).point z :=
  toSpectralPoint_ofIsAdditive _ _

/-! ### Asymptotic restriction -/

/-- **Spectral characterization of asymptotic restriction.** Let `t` be a nonzero tensor over a
field.
Every additive point has `F s ≤ F t` exactly when for every `k` there is a constant `C` such that
`s ^ (k * r)` is a restriction of `C * 2 ^ r` copies of `t ^ (k * r)` for every `r`, so that
`s ^ n` is a restriction of `2 ^ (n / k + O(1))` copies of `t ^ n` along multiples `n` of `k`. -/
theorem forall_le_iff_pow_le {K : Type*} [Field K] {s t : PartyTensor K I}
    (ht : ∃ x, t.entry x ≠ 0) :
    (∀ F : AdditiveSpectralPoint K I, F s ≤ F t) ↔
      ∀ k : ℕ, ∃ C : ℕ, ∀ r : ℕ, s ^ (k * r) ≤ unit K I (C * 2 ^ r) * t ^ (k * r) := by
  have hy : toAntisymmetrization (· ≤ ·) t ≠ 0 := fun h =>
    ht.elim fun x hx => hx (toAntisymmetrization_eq_zero.1 h x)
  have key (n C r : ℕ) : s ^ n ≤ unit K I (C * 2 ^ r) * t ^ n ↔
      toAntisymmetrization (· ≤ ·) s ^ n ≤ C * 2 ^ r * toAntisymmetrization (· ≤ ·) t ^ n := by
    rw [← toAntisymmetrization_le_toAntisymmetrization_iff, toAntisymmetrization_mul,
      toAntisymmetrization_pow, toAntisymmetrization_pow, toAntisymmetrization_unit]
    norm_cast
  simp_rw [key]
  rw [← SemiringSpectrum.forall_le_iff_pow_le_mul_pow zero_le_antisymmetrization
    (fun _ => one_le_antisymmetrization) exists_antisymmetrization_le_natCast hy]
  exact ⟨fun h f hf => h ⟨f, hf⟩, fun h F => h F.toRingHom F.monotone'⟩

/-- A single additive point witnesses an exponential lower bound on the diagonal size
needed to supply every tensor power. -/
theorem exists_le_apply_iff_pow_le_unit {K : Type*} [Field K] {t : PartyTensor K I}
    {a : ℝ≥0} (ha : 1 < a) :
    (∃ F : AdditiveSpectralPoint K I, a ≤ F t) ↔
      ∀ n m : ℕ, t ^ n ≤ unit K I m → a ^ n ≤ m := by
  have key (n m : ℕ) : t ^ n ≤ unit K I m ↔ toAntisymmetrization (· ≤ ·) t ^ n ≤ m := by
    rw [← toAntisymmetrization_le_toAntisymmetrization_iff, toAntisymmetrization_pow,
      toAntisymmetrization_unit]
  simp_rw [key]
  rw [← SemiringSpectrum.exists_le_apply_iff_pow_le (x := toAntisymmetrization (· ≤ ·) t)
    zero_le_antisymmetrization (fun _ => one_le_antisymmetrization)
    exists_antisymmetrization_le_natCast ha]
  exact ⟨fun ⟨F, hF⟩ => ⟨_, F.monotone', hF⟩, fun ⟨f, hf, hF⟩ => ⟨⟨f, hf⟩, hF⟩⟩

end AdditiveSpectralPoint

open Finset in
/-- A spectral point adds on block direct sums exactly when it evaluates each positive
diagonal at its size. This adapts the binomial argument of [OpenAI2026EuclideanSpectrum,
`build/prices.tex`, lines 87–116] to multiplicative upper functionals over commutative
semirings. Cover subadditivity supplies one inequality. For the reverse inequality, each
binomial block restricts from the full power and normalization counts its multiplicity. -/
theorem SpectralPoint.isAdditive_iff_map_unit (F : SpectralPoint K I) :
    F.IsAdditive ↔ ∀ n : ℕ, 1 ≤ n → F (unit K I n) = n := by
  refine ⟨fun h n _ => by
    simpa using congrArg NNReal.toReal ((AdditiveSpectralPoint.ofIsAdditive F h).map_unit n),
    fun h s t => le_antisymm
      (by simpa [Fin.sum_univ_two] using F.le_sum _ _ (le_directSum_iff.mp le_rfl))
      (le_of_forall_pow_le_poly_mul_pow (C := 1) 1 fun n => ?_)⟩
  rw [add_pow]
  refine (sum_le_card_nsmul _ _ (F (s.directSum t) ^ n) fun k hk => ?_).trans_eq (by simp)
  have block : s ^ k * t ^ (n - k) * unit K I (n.choose k) ≤ (s.directSum t) ^ n := by
    rw [← toAntisymmetrization_le_toAntisymmetrization_iff]
    simp only [toAntisymmetrization_mul, toAntisymmetrization_unit, toAntisymmetrization_pow,
      toAntisymmetrization_directSum, add_pow]
    apply single_le_sum (fun _ _ => zero_le_antisymmetrization _) hk
  simpa only [F.map_mul, F.map_pow, h _ (Nat.choose_pos (mem_range_succ_iff.mp hk))]
    using F.toUpperFunctional.monotone block

omit [Nonempty I] in
/-- Every placement of positive rate in a spectral space gives an additive spectral point. -/
theorem SpectralSpace.point_isAdditive {K X : Type*} [Field K] [PseudoMetricSpace X]
    [DecidableEq X] (S : SpectralSpace K X) (z : I → X) (hd : 0 < S.delta (Finset.univ.image z)) :
    (S.point z).IsAdditive := by
  cases isEmpty_or_nonempty I
  · simp [S.delta_empty] at hd
  exact (S.point z).isAdditive_iff_map_unit.mpr (S.point_unit z hd)

/-- All spectral points characterize asymptotic restriction, even with zero supply.
In this original deduction the support point detects zero, which the additive points
alone need not do on a single party. -/
theorem SpectralPoint.forall_le_iff_pow_le {K : Type*} [Field K] {s t : PartyTensor K I} :
    (∀ F : SpectralPoint K I, F s ≤ F t) ↔
      ∀ k : ℕ, ∃ C : ℕ, ∀ r : ℕ, s ^ (k * r) ≤ unit K I (C * 2 ^ r) * t ^ (k * r) := by
  refine ⟨fun h => ?_, fun h F => le_of_forall_pow_le_poly_mul_pow (C := 2) 0 fun k => ?_⟩
  · by_cases ht : ∃ x, t.entry x ≠ 0
    · exact (AdditiveSpectralPoint.forall_le_iff_pow_le ht).mp fun F => h F.toSpectralPoint
    have hs : ∀ x, s.entry x = 0 := by
      by_contra! hs
      exact one_pos.not_ge (by simpa [hs, ht] using h (SpectralPoint.support K I) : (1 : ℝ) ≤ 0)
    refine fun k => ⟨1, fun r => ?_⟩
    rw [← toAntisymmetrization_le_toAntisymmetrization_iff, toAntisymmetrization_mul,
      toAntisymmetrization_pow, toAntisymmetrization_pow, toAntisymmetrization_eq_zero.mpr hs]
    by_cases hn : k * r = 0
    · rw [hn, pow_zero, pow_zero, mul_one, toAntisymmetrization_unit, ← Nat.cast_one]
      exact Nat.mono_cast (Nat.one_le_iff_ne_zero.mpr (by positivity))
    · rw [zero_pow hn]
      exact zero_le_antisymmetrization _
  · obtain ⟨C, hc⟩ := h k
    rw [pow_zero, mul_one]
    refine le_of_forall_pow_le_poly_mul_pow (C := C) 0 fun r => ?_
    have le := (F.toUpperFunctional.monotone (hc r)).trans
      ((F.map_mul _ _).le.trans (mul_le_mul_of_nonneg_right
        (F.toUpperFunctional.le_of_le_unit le_rfl) (F.nonneg _)))
    simpa [F.map_pow, pow_mul, mul_pow, mul_assoc] using le

end Cslib.PartyTensor
