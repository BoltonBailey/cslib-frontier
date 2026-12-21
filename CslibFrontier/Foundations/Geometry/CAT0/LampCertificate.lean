/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Tables
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
import CslibFrontier.Probability.Minimax
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# The binary lamp certificate from barycentric separation

This is the conditional step of [OpenAI2026HamiltonianPermanent, Theorem 7.1], using the
conclusion of Lemma 7.2 as a hypothesis. Barycentric separation for classes without ports
remains open in [#8623](https://github.com/cslib-community/cslib-frontier/issues/8623).

A layout `b : Fin n → Bool` is *balanced* when each bit occurs on at least `n / 4` rows
(`Cslib.CAT0.IsBalanced`).
Write `m = log₂ n`. For a finite nonempty family of `L` balanced layouts,
`Cslib.CAT0.BarycentricSeparation` assumes that each probability vector on the layouts admits
suppliers in a class member. Each pair has distance at most one, the family has diameter
at most `C √(m + log₂ L)`, and the row barycenters have root-mean-square separation at least
`c / √m`.

`Cslib.CAT0.ProductClass.exists_lampCertificate_of_barycentricSeparation` gives a Euclidean
cone in the class with unit centered rows and two suppliers per layout at distance at most
one. Each supplier has norm at most `C √(2m + log₂ L)`, and each layout scores at least
`c n / (4 √m)`. These are explicit bounds in terms of the separation constants. The
manuscript states the corresponding orders of growth with absolute constants.

For each probability vector, the tangent-cone score (`Cslib.CAT0.HadamardClass.exists_score`)
gives a configuration with expected score at least `n s / 2`, where `s = c / √m`. A finite
subcover of the simplex and finite minimax give a mixture with score at least `n s / 4` on
every layout. The product of cones realizes the mixture by dilating each factor by the square
root of its weight. Applying this to all cyclic translates of the layouts gives unit rows,
while preserving centering and each score. The translates add `log₂ n` to the logarithmic
term in the radius.

Both bits of a balanced layout occur on at least a quarter of the alphabet, as in
[OpenAI2026HamiltonianPermanent, Section 7]. The condition is independent of the ambient
geometry and is preserved by cyclic translations of the alphabet.

**[OpenAI2026HamiltonianPermanent, proof of Theorem 7.1, first part].** Let `q` be a distribution
on `L` layouts `b_ℓ : Fin n → Bool`, `z_{ℓ, v}` points of a member `Y` of a class of Hadamard
spaces, and `u_i` the `q`-barycenter of the points `z_{ℓ, b_ℓ(i)}` selected by the row `i`.
If the rows are separated, `n⁻² ∑_{i, i'} d(u_i, u_{i'})² ≥ s² > 0` (the conclusion of
[OpenAI2026HamiltonianPermanent, Lemma 7.2]), then in the tangent cone at the barycenter `p` of the
`u_i`, which is a member of the class, the points `x_i = log_p(u_i) / σ`, `σ² = n⁻¹ ∑ d(p, u_i)²`,
and `Z_{ℓ, v} = log_p(z_{ℓ, v})` satisfy (`Cslib.CAT0.HadamardClass.exists_score`):

* the `x_i` are centered and `∑_i |x_i|² = n`;
* `d(Z_{ℓ, 0}, Z_{ℓ, 1}) ≤ d(z_{ℓ, 0}, z_{ℓ, 1})`, and `|Z_{ℓ, v}| ≤ D` if the `z` have diameter
  at most `D`;
* the expected score is large: `∑_ℓ q_ℓ ∑_i ⟨x_i, Z_{ℓ, b_ℓ(i)}⟩ ≥ n σ ≥ n s / 2`.

The logarithm preserves distances to `p` and contracts pairwise distances. The variance
inequality of the barycenter `u_i` at `p` gives `∑_ℓ q_ℓ ⟨log u_i, log z_{ℓ, b_ℓ(i)}⟩ ≥ d(p, u_i)²`,
and the triangle inequality gives `σ ≥ s / 2`.

## Main definitions

* `Cslib.CAT0.ProductClass`: a Hadamard class closed under finite `ℓ²` products.
* `Cslib.CAT0.BarycentricSeparation`: the separation hypothesis with explicit constants.
* `Cslib.CAT0.IsBalanced`: the quarter-size condition on both fibers.

## Main results

* `Cslib.CAT0.ProductClass.exists_lampCertificate_of_barycentricSeparation`.
* `Cslib.CAT0.IsBalanced.translate`: balance is preserved by a cyclic shift.
* `Cslib.CAT0.HadamardClass.exists_score`: the expected score from separated row barycenters.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Theorem 7.1 and
  Lemma 7.2][OpenAI2026HamiltonianPermanent]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Theorem 7.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

section

open Finset

namespace Cslib.CAT0

/-- A layout of `n` rows is *balanced* if it takes each value on at least `n / 4` rows. -/
@[expose] def IsBalanced {n : ℕ} (b : Fin n → Bool) : Prop :=
  ∀ v, (n : ℝ) / 4 ≤ #{i | b i = v}

/-- A cyclic translate of a balanced layout is balanced. -/
theorem IsBalanced.translate {n : ℕ} [NeZero n] {b : Fin n → Bool} (hb : IsBalanced b)
    (t : Fin n) : IsBalanced fun i => b (i + t) := by
  intro v
  have h : #{i | b (i + t) = v} = #{i | b i = v} :=
    Finset.card_equiv (Equiv.addRight t) fun i => by simp
  rw [h]
  exact hb v

end Cslib.CAT0

end

/-! ### From barycenters to directions -/

section

open Finset

namespace Cslib.CAT0

namespace HadamardClass

variable (M : HadamardClass)

/-- **From barycenters to directions** [OpenAI2026HamiltonianPermanent, proof of Theorem 7.1]:
separated row barycenters give, in the tangent cone at their barycenter, centered rows with
`∑ |x_i|² = n`, suppliers with the same distance and radius bounds, and expected score at least
`n s / 2`. -/
theorem exists_score {Y : Type} [MetricSpace Y] (hY : M.Mem Y) {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] (b : ι → Fin n → Bool) (q : ι → ℝ) (hq : ∀ ℓ, 0 ≤ q ℓ)
    (hq1 : ∑ ℓ, q ℓ = 1)
    (z : ι → Bool → Y) (u : Fin n → Y)
    (hu : ∀ i, IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i))
    {s : ℝ} (hs : 0 < s) (hsep : s ^ 2 ≤ (∑ i, ∑ i', dist (u i) (u i') ^ 2) / (n : ℝ) ^ 2)
    {D : ℝ} (hD : ∀ ℓ v ℓ' v', dist (z ℓ v) (z ℓ' v') ≤ D) :
    ∃ (C : Type) (_ : MetricSpace C) (K : EuclideanCone C) (x : Fin n → C)
      (Z : ι → Bool → C), M.Mem C ∧ K.Centered x ∧ ∑ i, dist K.tip (x i) ^ 2 = n ∧
      (∀ ℓ, dist (Z ℓ false) (Z ℓ true) ≤ dist (z ℓ false) (z ℓ true)) ∧
      (∀ ℓ v, dist K.tip (Z ℓ v) ≤ D) ∧
      n * s / 2 ≤ ∑ ℓ, q ℓ * ∑ i, pairing K.tip (x i) (Z ℓ (b ℓ i)) := by
  have := M.cat0 Y hY
  have : Nonempty Y := ⟨u ⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨p, hp⟩ := exists_isBarycenter (fun _ : Fin n => (1 : ℝ)) (fun _ => zero_le_one) u
  set V := ∑ i, dist p (u i) ^ 2
  -- the spread `σ² = V / n` is at least `s² / 4`
  have hV : (n : ℝ) * s ^ 2 ≤ 4 * V := by
    have hpair : ∑ i, ∑ i', dist (u i) (u i') ^ 2 ≤ 4 * n * V := by
      have h := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun i' (_ : i' ∈ univ) =>
        dist_sq_le_two_mul_add_sq p (u i) (u i')
      simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      linarith
    rw [le_div_iff₀ (by positivity)] at hsep
    nlinarith
  have hVpos : 0 < V := by nlinarith [mul_pos hn' (pow_pos hs 2)]
  set σ := Real.sqrt (V / n)
  have hσ2 : σ ^ 2 = V / n := Real.sq_sqrt (div_nonneg hVpos.le hn'.le)
  have hsσ : s / 2 ≤ σ := (Real.sqrt_sq (half_pos hs).le).symm ▸
    Real.sqrt_le_sqrt ((le_div_iff₀ hn').2 (by nlinarith))
  have hσ : 0 < σ := by linarith
  obtain ⟨T, hC⟩ := M.exists_tangentCone hY p
  let K := T.cone
  let log := T.log
  have hinv : 0 ≤ 1 / σ := by positivity
  refine ⟨T.C, inferInstance, K, fun i => K.dilate (1 / σ) (log (u i)), fun ℓ v => log (z ℓ v),
    hC, fun w => ?_, ?_, fun ℓ => T.dist_log_le _ _, fun ℓ v => ?_, ?_⟩
  · simp only [K.pairing_dilate_right hinv, ← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos hinv (T.centered u hp w)
  · simp only [K.dist_tip_dilate hinv, log, K, T.dist_tip_log, mul_pow, ← mul_sum]
    change (1 / σ) ^ 2 * V = n
    rw [div_pow, one_pow, hσ2]
    field_simp [hVpos.ne']
  · rw [show dist K.tip (log (z ℓ v)) = dist p (z ℓ v) from T.dist_tip_log _, dist_comm]
    exact hp.dist_le (fun _ => zero_le_one) (by simpa using hn') (z ℓ v) fun i =>
      (hu i).dist_le hq (hq1.symm ▸ one_pos) (z ℓ v) fun ℓ' => hD ℓ v ℓ' _
  · have hrow (i : Fin n) : dist p (u i) ^ 2 ≤
        ∑ ℓ, q ℓ * pairing K.tip (log (u i)) (log (z ℓ (b ℓ i))) := by
      have hb := hu i p
      have e : ∑ ℓ, q ℓ * pairing p (u i) (z ℓ (b ℓ i)) =
          (dist p (u i) ^ 2 * ∑ ℓ, q ℓ + ∑ ℓ, q ℓ * dist p (z ℓ (b ℓ i)) ^ 2 -
            ∑ ℓ, q ℓ * dist (u i) (z ℓ (b ℓ i)) ^ 2) / 2 := by
        simp only [pairing]
        sum_ring
      rw [hq1, one_mul] at hb
      rw [hq1, mul_one] at e
      exact (by linarith : dist p (u i) ^ 2 ≤ _).trans <| sum_le_sum fun ℓ _ =>
        mul_le_mul_of_nonneg_left (T.pairing_le_pairing_log (u i) (z ℓ (b ℓ i))) (hq ℓ)
    calc (n : ℝ) * s / 2 ≤ n * σ := by nlinarith
      _ = 1 / σ * V := by
          rw [show V = σ ^ 2 * n from (div_eq_iff hn'.ne').mp hσ2.symm]
          field_simp
      _ ≤ 1 / σ * ∑ i, ∑ ℓ, q ℓ * pairing K.tip (log (u i)) (log (z ℓ (b ℓ i))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hrow i) hinv
      _ = ∑ ℓ, q ℓ * ∑ i, pairing K.tip (K.dilate (1 / σ) (log (u i))) (log (z ℓ (b ℓ i))) := by
          sum_ring [K.pairing_dilate_left hinv]

end HadamardClass

end Cslib.CAT0

end

/-! ### The binary lamp certificate from barycentric separation -/

section

open Finset Real
open Cslib.ForMathlib.PiLp (dist_sq_eq_sum)

namespace Cslib.CAT0

/-! ### The class and the hypothesis -/

/-- A class of Hadamard spaces (`Cslib.CAT0.HadamardClass`) that is also closed under finite `ℓ²`
products, as in [OpenAI2026HamiltonianPermanent, Section 7]. -/
structure ProductClass extends HadamardClass where
  /-- Closure under finite `ℓ²` products, with the factors allowed to differ. -/
  pi : ∀ (κ : Type) [Fintype κ] (Y : κ → Type) [∀ k, MetricSpace (Y k)], (∀ k, Mem (Y k)) →
    Mem (PiLp 2 Y)

/-- **Barycentric separation** [OpenAI2026HamiltonianPermanent, Lemma 7.2], as a proposition
about a class with constants `c` and `C`: for `n ≥ 2` rows, `m = log₂ n`, finitely many balanced
layouts `b_ℓ` and any distribution `q` on them, a member has points `z_{ℓ,0}, z_{ℓ,1}` with
`d(z_{ℓ,0}, z_{ℓ,1}) ≤ 1` and all distances at most `C √(m + log₂ L)`, whose row barycenters
`u_i = bar_q z_{ℓ, b_ℓ(i)}` satisfy `(𝔼_{i,i'} d(u_i, u_{i'})²)^{1/2} ≥ c / √m`. -/
@[expose] def BarycentricSeparation (M : HadamardClass) (c C : ℝ) : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [Nonempty ι], 2 ≤ n → ∀ b : ι → Fin n → Bool,
    (∀ ℓ, IsBalanced (b ℓ)) → ∀ q : ι → ℝ, (∀ ℓ, 0 ≤ q ℓ) → ∑ ℓ, q ℓ = 1 →
    ∃ (Y : Type) (_ : MetricSpace Y) (z : ι → Bool → Y) (u : Fin n → Y), M.Mem Y ∧
      (∀ ℓ, dist (z ℓ false) (z ℓ true) ≤ 1) ∧
      (∀ ℓ v ℓ' v', dist (z ℓ v) (z ℓ' v') ≤ C * √(logb 2 n + logb 2 (Fintype.card ι))) ∧
      (∀ i, IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) ∧
      (c / √(logb 2 n)) ^ 2 ≤ (∑ i, ∑ i', dist (u i) (u i') ^ 2) / (n : ℝ) ^ 2

/-! ### Configurations -/

/-- A *configuration* for `n` rows and the layouts `ι` in a member of a class: a cone with centered
rows of total squared norm `n`, and two suppliers per layout at distance at most one, of norm at
most `D`. -/
private structure LampConfig (M : HadamardClass) (n : ℕ) (ι : Type*) (D : ℝ) where
  /-- The space. -/
  Y : Type
  [inst : MetricSpace Y]
  /-- The cone structure. -/
  K : EuclideanCone Y
  /-- The rows. -/
  x : Fin n → Y
  /-- The two suppliers of each layout. -/
  Z : ι → Bool → Y
  /-- The underlying space is in the class. -/
  mem : M.Mem Y
  /-- The rows are centered at the tip. -/
  centered : K.Centered x
  /-- The total squared norm of the rows. -/
  norm_sq : ∑ i, dist K.tip (x i) ^ 2 = n
  /-- The two suppliers on each layout are at distance at most one. -/
  close : ∀ ℓ, dist (Z ℓ false) (Z ℓ true) ≤ 1
  /-- The norm bound on every supplier. -/
  radius : ∀ ℓ v, dist K.tip (Z ℓ v) ≤ D

attribute [instance] LampConfig.inst

namespace LampConfig

variable {M : HadamardClass} {n : ℕ} {ι : Type*} {D : ℝ}

/-- The score of a configuration at a layout: `∑_i ⟨x_i, Z_{ℓ, b_ℓ(i)}⟩`. -/
private noncomputable def score (c : LampConfig M n ι D) (b : ι → Fin n → Bool) (ℓ : ι) : ℝ :=
  ∑ i, pairing c.K.tip (c.x i) (c.Z ℓ (b ℓ i))

end LampConfig

/-! ### Mixing finitely many configurations -/

/-- **A finite mixture.** If against every distribution on the layouts some configuration has
expected score at least `v`, then for every `v' < v` finitely many configurations, with weights,
have mean score at least `v'` on every layout. The open sets of distributions on which a
configuration scores above `v'` cover the compact simplex; a finite subcover and the minimax
theorem for finite games give the weights. -/
private theorem exists_mix_of_forall {ι : Type*} [Fintype ι] [Nonempty ι] {S : Type*}
    (s : S → ι → ℝ) {v v' : ℝ} (hvv : v' < v)
    (h : ∀ q : Convexity.StdSimplex ℝ ι, ∃ σ, v ≤ ∑ ℓ, q.weights ℓ * s σ ℓ) :
    ∃ (K : ℕ) (σ : Fin K → S) (w : Fin K → ℝ), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      ∀ ℓ, v' ≤ ∑ k, w k * s (σ k) ℓ := by
  classical
  set U : S → Set (Convexity.StdSimplex ℝ ι) := fun σ => {q | v' < ∑ ℓ, q.weights ℓ * s σ ℓ}
  have hw : Continuous fun q : Convexity.StdSimplex ℝ ι => fun ℓ => q.weights ℓ :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
  have hopen (σ : S) : IsOpen (U σ) :=
    isOpen_lt continuous_const (continuous_finsetSum _ fun ℓ _ =>
      ((continuous_apply ℓ).comp hw).mul continuous_const)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen fun q _ =>
    Set.mem_iUnion.2 (let ⟨σ, hσ⟩ := h q; ⟨σ, hvv.trans_le hσ⟩)
  have hmem (q : Convexity.StdSimplex ℝ ι) := Set.mem_iUnion₂.1 (ht (Set.mem_univ q))
  have hne : Nonempty t :=
    let ⟨ℓ₀⟩ := ‹Nonempty ι›
    let ⟨σ, hσ, _⟩ := hmem (.single ℓ₀)
    ⟨⟨σ, hσ⟩⟩
  obtain ⟨p, hp⟩ := Convexity.StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le
    (K := ℝ) (I := t) (J := ι) (fun σ ℓ => -s σ ℓ) (c := -v') fun q => by
      obtain ⟨σ, hσ, hq⟩ := hmem q
      exact ⟨⟨σ, hσ⟩, by simpa only [mul_neg, sum_neg_distrib, neg_le_neg_iff] using hq.le⟩
  let e := Fintype.equivFin t
  refine ⟨Fintype.card t, fun k => (e.symm k).val, fun k => p.weights (e.symm k),
    fun k => p.weights_nonneg _,
    (e.symm.sum_comp fun i => p.weights i).trans
      ((Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans p.total),
    fun ℓ => by
      rw [e.symm.sum_comp fun i => p.weights i * s i.val ℓ]
      simpa only [mul_neg, sum_neg_distrib, neg_le_neg_iff] using hp ℓ⟩

namespace LampConfig

variable {M : ProductClass} {n : ℕ} {ι : Type*} {D : ℝ}

private theorem mix_centered {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (y : PiLp 2 fun k => (c k).Y) :
    ∑ i, pairing (EuclideanCone.piFamily fun k => (c k).K).tip y
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).x i)) ≤ 0 := by
  simp only [EuclideanCone.pairing_piFamily_tip]
  rw [Finset.sum_comm]
  refine Finset.sum_nonpos fun k _ => ?_
  change ∑ i, pairing (c k).K.tip (y k) ((c k).K.dilate (√(w k)) ((c k).x i)) ≤ 0
  simp only [(c k).K.pairing_dilate_right (sqrt_nonneg _), ← Finset.mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) ((c k).centered (y k))

private theorem dist_piLp_dilate_le {κ : Type} [Fintype κ]
    {Y : κ → Type} [∀ k, MetricSpace (Y k)] (K : ∀ k, EuclideanCone (Y k))
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) {R : ℝ} (hR : 0 ≤ R)
    {a b : ∀ k, Y k} (hab : ∀ k, dist (a k) (b k) ≤ R) :
    dist (WithLp.toLp 2 fun k => (K k).dilate (√(w k)) (a k))
      (WithLp.toLp 2 fun k => (K k).dilate (√(w k)) (b k)) ≤ R := by
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [dist_sq_eq_sum]
  calc ∑ k, dist ((K k).dilate (√(w k)) (a k)) ((K k).dilate (√(w k)) (b k)) ^ 2
      = ∑ k, w k * dist (a k) (b k) ^ 2 := Finset.sum_congr rfl fun k _ => by
          rw [(K k).dist_dilate_dilate (sqrt_nonneg _), mul_pow, sq_sqrt (hw k)]
    _ ≤ ∑ k, w k * R ^ 2 := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hab k) 2) (hw k)
    _ = R ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]

private theorem mix_norm_sq {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    ∑ i, dist (EuclideanCone.piFamily fun k => (c k).K).tip
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).x i)) ^ 2 = n := by
  simp only [EuclideanCone.dist_piFamily_tip_sq]
  change ∑ i, ∑ k, dist (c k).K.tip ((c k).K.dilate (√(w k)) ((c k).x i)) ^ 2 = n
  simp only [fun k i => (c k).K.dist_tip_dilate (sqrt_nonneg (w k)) ((c k).x i), mul_pow,
    fun k => sq_sqrt (hw k)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (c _).norm_sq, ← Finset.sum_mul, hw1, one_mul]

private theorem mix_close {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (ℓ : ι) :
    dist (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).Z ℓ false))
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).Z ℓ true)) ≤ 1 :=
  dist_piLp_dilate_le (fun k => (c k).K) hw hw1 zero_le_one fun k => (c k).close ℓ

private theorem mix_radius {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (hD : 0 ≤ D) (ℓ : ι) (v : Bool) :
    dist (EuclideanCone.piFamily fun k => (c k).K).tip
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).Z ℓ v)) ≤ D := by
  have htip : (EuclideanCone.piFamily fun k => (c k).K).tip =
      WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) (c k).K.tip :=
    congrArg (WithLp.toLp 2) <| funext fun k => eq_of_dist_eq_zero <| by
      rw [(c k).K.dist_tip_dilate (sqrt_nonneg _), dist_self, mul_zero]
  exact htip ▸ dist_piLp_dilate_le (fun k => (c k).K) hw hw1 hD fun k => (c k).radius ℓ v

/-- **The weighted product** of finitely many configurations: the `ℓ²` product of their cones,
with the points of the factor `k` dilated by `√w_k`. -/
private noncomputable def mix {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (hD : 0 ≤ D) :
    LampConfig M.toHadamardClass n ι D where
  Y := PiLp 2 fun k => (c k).Y
  K := EuclideanCone.piFamily fun k => (c k).K
  x i := WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).x i)
  Z ℓ v := WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).Z ℓ v)
  mem := M.pi κ _ fun k => (c k).mem
  centered := mix_centered c w
  norm_sq := mix_norm_sq c w hw hw1
  close := mix_close c w hw hw1
  radius := mix_radius c w hw hw1 hD

/-- The scores of the weighted product are the weighted means of the scores. -/
private theorem score_mix {κ : Type} [Fintype κ] (c : κ → LampConfig M.toHadamardClass n ι D)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (hD : 0 ≤ D) (b : ι → Fin n → Bool)
    (ℓ : ι) : (mix c w hw hw1 hD).score b ℓ = ∑ k, w k * (c k).score b ℓ := by
  simp only [score]
  change ∑ i, pairing (EuclideanCone.piFamily fun k => (c k).K).tip
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).x i))
      (WithLp.toLp 2 fun k => (c k).K.dilate (√(w k)) ((c k).Z ℓ (b ℓ i))) = _
  simp only [EuclideanCone.pairing_piFamily_tip]
  change ∑ i, ∑ k, pairing (c k).K.tip ((c k).K.dilate (√(w k)) ((c k).x i))
      ((c k).K.dilate (√(w k)) ((c k).Z ℓ (b ℓ i))) = _
  sum_ring [fun k => (c k).K.pairing_dilate_left (sqrt_nonneg (w k)),
    fun k => (c k).K.pairing_dilate_right (sqrt_nonneg (w k)), ← mul_assoc,
    fun k => mul_self_sqrt (hw k)]

/-- **Symmetrization over the cyclic translates.** A configuration for the translates
`(ℓ, t) ↦ (i ↦ b_ℓ(i + t))` scoring at least `v` on each of them gives, in the product of `n`
copies, unit centered rows `x_i = n^{-1/2} (X_{i+t})_t` and suppliers
`Z_{ℓ,v} = n^{-1/2} (Z_{(ℓ,-t),v})_t` with the same bounds, scoring at least `v` on every layout. -/
private theorem symmetrize [NeZero n] (c : LampConfig M.toHadamardClass n (ι × Fin n) D)
    (hD : 0 ≤ D) (b : ι → Fin n → Bool) {v : ℝ}
    (hv : ∀ ℓ t, v ≤ c.score (fun p i => b p.1 (i + p.2)) (ℓ, t)) :
    ∃ (Y : Type) (_ : MetricSpace Y) (K : EuclideanCone Y) (x : Fin n → Y) (Z : ι → Bool → Y),
      M.Mem Y ∧ (∀ i, dist K.tip (x i) = 1) ∧ K.Centered x ∧
      (∀ ℓ, dist (Z ℓ false) (Z ℓ true) ≤ 1) ∧ (∀ ℓ u, dist K.tip (Z ℓ u) ≤ D) ∧
      ∀ ℓ, v ≤ ∑ i, pairing K.tip (x i) (Z ℓ (b ℓ i)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨PiLp 2 fun _ : Fin n => c.Y, inferInstance, c.K.pi (Fin n),
    fun i => c.K.symmetrize fun t => c.x (i + t), fun ℓ u => c.K.symmetrize fun t => c.Z (ℓ, -t) u,
    M.pi (Fin n) _ fun _ => c.mem, fun i => c.K.symmetrize_unit c.x c.norm_sq i,
    c.K.centered_symmetrize c.x c.centered, fun ℓ => ?_, fun ℓ u => ?_, fun ℓ => ?_⟩
  · simpa only [EuclideanCone.symmetrize, EuclideanCone.pi, EuclideanCone.piFamily,
      ← Real.sqrt_inv] using dist_piLp_dilate_le (fun _ : Fin n => c.K) (w := fun _ => (n : ℝ)⁻¹)
      (fun _ => inv_nonneg.2 hn.le) (by simp [hn.ne']) zero_le_one fun t => c.close (ℓ, -t)
  · exact (pow_le_pow_iff_left₀ dist_nonneg hD two_ne_zero).1 <|
      c.K.symmetrize_norm_sq_le _ fun t => pow_le_pow_left₀ dist_nonneg (c.radius _ u) 2
  · simp only [c.K.pairing_symmetrize, ← Finset.sum_div]
    rw [le_div_iff₀ hn, Finset.sum_comm]
    have ht (t : Fin n) : ∑ i, pairing c.K.tip (c.x (i + t)) (c.Z (ℓ, -t) (b ℓ i)) =
        c.score (fun p i => b p.1 (i + p.2)) (ℓ, -t) := by
      simpa only [score, Equiv.coe_addRight, add_neg_cancel_right] using
        Equiv.sum_comp (Equiv.addRight t)
          fun k => pairing c.K.tip (c.x k) (c.Z (ℓ, -t) (b ℓ (k + -t)))
    simp only [ht]
    exact (by simp [mul_comm] : v * n = ∑ _t : Fin n, v).trans_le <|
      Finset.sum_le_sum fun t _ => hv ℓ (-t)

end LampConfig

/-! ### Theorem 7.1 -/

/-- The conditional certificate step of [OpenAI2026HamiltonianPermanent, Theorem 7.1],
assuming barycentric separation with constants `c` and `C` as in Lemma 7.2.
For `n ≥ 2` rows, `m = log₂ n`, and every finite nonempty list of balanced
layouts `b_ℓ`, some Euclidean cone in the class has unit centered rows `x_i` and suppliers
`Z_{ℓ,0}, Z_{ℓ,1}` with `d(Z_{ℓ,0}, Z_{ℓ,1}) ≤ 1`, `|Z_{ℓ,v}| ≤ C √(2 m + log₂ L)` and
`∑_i ⟨x_i, Z_{ℓ, b_ℓ(i)}⟩ ≥ c n / (4 √m)` for every layout. -/
theorem ProductClass.exists_lampCertificate_of_barycentricSeparation (M : ProductClass)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (h : BarycentricSeparation M.toHadamardClass c C)
    {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι] (b : ι → Fin n → Bool) (hb : ∀ ℓ, IsBalanced (b ℓ)) :
    ∃ (Y : Type) (_ : MetricSpace Y) (K : EuclideanCone Y) (x : Fin n → Y) (Z : ι → Bool → Y),
      M.Mem Y ∧ (∀ i, dist K.tip (x i) = 1) ∧ K.Centered x ∧
      (∀ ℓ, dist (Z ℓ false) (Z ℓ true) ≤ 1) ∧
      (∀ ℓ v, dist K.tip (Z ℓ v) ≤ C * √(2 * logb 2 n + logb 2 (Fintype.card ι))) ∧
      ∀ ℓ, c * n / (4 * √(logb 2 n)) ≤ ∑ i, pairing K.tip (x i) (Z ℓ (b ℓ i)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin (Fintype.card ι)) := ⟨e (Classical.arbitrary ι)⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set m := logb 2 (n : ℝ) with hm
  have hm1 : 1 ≤ m := (Real.le_logb_iff_rpow_le one_lt_two hn0).2 <| by
    simpa using (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  have hm0 : 0 < √m := sqrt_pos.2 (by linarith)
  -- the translates (reindexed onto `Fin (Fintype.card ι) : Type`)
  let b₀ : Fin (Fintype.card ι) → Fin n → Bool := b ∘ e.symm
  set b' : Fin (Fintype.card ι) × Fin n → Fin n → Bool := fun p i => b₀ p.1 (i + p.2)
  set D := C * √(2 * m + logb 2 (Fintype.card ι))
  have hcard : logb 2 (n : ℝ) + logb 2 (Fintype.card (Fin (Fintype.card ι) × Fin n)) =
      2 * m + logb 2 (Fintype.card ι) := by
    have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      Real.logb_mul hι.ne' hn0.ne', ← hm]
    ring
  have hD0 : 0 ≤ D := mul_nonneg hC (sqrt_nonneg _)
  set s := c / √m with hs
  have hs0 : 0 < s := div_pos hc hm0
  -- a configuration for every distribution
  have hcfg (q : Convexity.StdSimplex ℝ (Fin (Fintype.card ι) × Fin n)) :
      ∃ σ : LampConfig M.toHadamardClass n (Fin (Fintype.card ι) × Fin n) D,
        n * s / 2 ≤ ∑ p, q.weights p * σ.score b' p := by
    have hq1 : ∑ p, q.weights p = 1 := (Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans q.total
    obtain ⟨Y, _, z, u, hY, hz1, hzD, hu, hsep⟩ :=
      h n (Fin (Fintype.card ι) × Fin n) hn b' (fun p => (hb (e.symm p.1)).translate p.2)
        (fun p => q.weights p) (fun p => q.weights_nonneg p) hq1
    rw [hcard] at hzD
    obtain ⟨Cn, _, K, x, Z, hCn, hcent, hnorm, hZ1, hZD, hscore⟩ :=
      M.toHadamardClass.exists_score hY (by omega) b' (fun p => q.weights p)
        (fun p => q.weights_nonneg p) hq1 z u hu hs0 hsep hzD
    exact ⟨⟨Cn, K, x, Z, hCn, hcent, hnorm, fun p => (hZ1 p).trans (hz1 p), hZD⟩, hscore⟩
  -- finitely many configurations, mixed
  obtain ⟨k, σ, w, hw, hw1, hmix⟩ := exists_mix_of_forall
    (fun (σ : LampConfig M.toHadamardClass n (Fin (Fintype.card ι) × Fin n) D) p => σ.score b' p)
    (v := n * s / 2) (v' := n * s / 4) (by nlinarith) hcfg
  obtain ⟨Y, _, K, x, Z, hY, hunit, hcent, hclose, hrad, hsc⟩ :=
    (LampConfig.mix σ w hw hw1 hD0).symmetrize hD0 b₀ fun ℓ t =>
      (LampConfig.score_mix σ w hw hw1 hD0 b' (ℓ, t)).symm ▸ hmix (ℓ, t)
  refine ⟨Y, inferInstance, K, x, fun ℓ => Z (e ℓ), hY, hunit, hcent, fun ℓ => hclose (e ℓ),
    fun ℓ => hrad (e ℓ), fun ℓ => ?_⟩
  calc c * n / (4 * √m) = n * s / 4 := by
        rw [hs]
        field_simp
    _ ≤ _ := by simpa [b₀] using hsc (e ℓ)

end Cslib.CAT0

end
