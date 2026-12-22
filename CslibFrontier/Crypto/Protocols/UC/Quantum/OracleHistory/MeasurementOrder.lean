/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.QueryEnergy
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleHistory

/-!
# Moving a measurement through a closed program

Compare a measurement before and after a closed program. The outcome is recorded
but never passed to the program. The score can depend on both outputs. On each
branch at most `q` gates incur a charge. For every vector `φ` of the joint register,
each charged gate has squared commutator sum at most `c² ‖φ‖²`.
All other gates and intermediate outcome projectors commute with each measurement
operator. Sampling and intermediate measurements may change the continuation.

## Main definitions

* `massFirst` scores the histories after measuring the input.
* `massLast` scores the same histories with the measurement applied to their final states.
* `AlmostCommuting` records the gate budget and the commutation conditions.

## Main results

* `AlmostCommuting.bind` adds the budgets of successive programs.

* `AlmostCommuting.abs_massFirst_sub_massLast_le` bounds the change in a score
  between zero and one by `q c ‖φ‖²`.
* `AlmostCommuting.abs_histMass_sub_expect_le` compares a hidden early measurement
  with ordinary execution on a unit vector.

Completeness here means that the measurement operators preserve the sum of
squared norms. Neither idempotence nor orthogonality of their ranges is needed.

## References

The first-hit measurement in [DonFehrMajenzSchaffner2022, Section 3] motivates
this comparison. The argument here works for arbitrary complete operator families.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open Cslib.Quantum Matrix Finset OracleLayout

/-! ### Real inequalities -/

section Real

/-- The triangle inequality for the product with the `ℓ²` norm. -/
private theorem sqrt_sum_norm_add_sq_le {ι E : Type} [Fintype ι] [SeminormedAddCommGroup E]
    (x y : ι → E) :
    √(∑ i, ‖x i + y i‖ ^ 2) ≤ √(∑ i, ‖x i‖ ^ 2) + √(∑ i, ‖y i‖ ^ 2) := by
  simpa only [PiLp.norm_eq_of_L2, PiLp.add_apply, PiLp.toLp_apply] using
    norm_add_le (WithLp.toLp 2 x : PiLp 2 fun _ => E) (WithLp.toLp 2 y)

/-- `|‖a‖² - ‖b‖²| ≤ ‖a - b‖ (‖a‖ + ‖b‖)`. -/
private theorem abs_norm_sq_sub_norm_sq_le {E : Type} [SeminormedAddCommGroup E] (a b : E) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (by positivity)

/-- The `ℓ¹` distance of two families of equal total mass: if `Σ w ‖a‖² = Σ w ‖b‖² = S` and
`√(Σ w ‖a - b‖²) ≤ D`, then `Σ w |‖a‖² - ‖b‖²| ≤ 2 D √S`, by Cauchy–Schwarz. -/
private theorem sum_mul_abs_sq_sub_sq_le {ι E : Type} [Fintype ι] [SeminormedAddCommGroup E]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : ι → E) {S D : ℝ}
    (hD : √(∑ i, w i * ‖a i - b i‖ ^ 2) ≤ D) (ha : ∑ i, w i * ‖a i‖ ^ 2 = S)
    (hb : ∑ i, w i * ‖b i‖ ^ 2 = S) :
    ∑ i, w i * |‖a i‖ ^ 2 - ‖b i‖ ^ 2| ≤ 2 * D * √S := by
  have hD0 : 0 ≤ D := (Real.sqrt_nonneg _).trans hD
  have hsq : ∀ (i : ι) (t : ℝ), (√(w i) * t) ^ 2 = w i * t ^ 2 := fun i t => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  calc ∑ i, w i * |‖a i‖ ^ 2 - ‖b i‖ ^ 2|
      ≤ ∑ i, (√(w i) * ‖a i - b i‖) * (√(w i) * (‖a i‖ + ‖b i‖)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i)]
        exact mul_le_mul_of_nonneg_left (abs_norm_sq_sub_norm_sq_le _ _) (hw i)
    _ ≤ √(∑ i, (√(w i) * ‖a i - b i‖) ^ 2) * √(∑ i, (√(w i) * (‖a i‖ + ‖b i‖)) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ D * √(4 * S) := by
        refine mul_le_mul ?_ (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) hD0
        · simpa only [hsq] using hD
        · calc ∑ i, (√(w i) * (‖a i‖ + ‖b i‖)) ^ 2
              = ∑ i, w i * (‖a i‖ + ‖b i‖) ^ 2 := by simp only [hsq]
            _ ≤ ∑ i, (2 * (w i * ‖a i‖ ^ 2) + 2 * (w i * ‖b i‖ ^ 2)) :=
                Finset.sum_le_sum fun i _ => by
                  nlinarith [mul_nonneg (hw i) (sq_nonneg (‖a i‖ - ‖b i‖))]
            _ = 4 * S := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb]
                ring
    _ = 2 * D * √S := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        ring

/-- A score in `[0, 1]` against two families of equal total mass: the scored masses differ by
at most half the `ℓ¹` distance. -/
private theorem abs_score_sub_le_half_weighted_l1 {ι : Type} [Fintype ι] (w f x y : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (hxy : ∑ i, w i * x i = ∑ i, w i * y i) :
    |∑ i, w i * (f i * x i) - ∑ i, w i * (f i * y i)| ≤ (∑ i, w i * |x i - y i|) / 2 := by
  have h2 : ∑ i, w i * (f i * x i) - ∑ i, w i * (f i * y i) =
      ∑ i, w i * ((f i - 1 / 2) * (x i - y i)) +
        1 / 2 * (∑ i, w i * x i - ∑ i, w i * y i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, hxy, sub_self, mul_zero, add_zero, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hw i)]
  have hf : |f i - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hf0 i], by linarith [hf1 i]⟩
  nlinarith [mul_nonneg (mul_nonneg (hw i) (abs_nonneg (x i - y i))) (sub_nonneg.2 hf)]

end Real

/-! ### The functionals of the two orders -/

section Functionals

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {Ξ : Type} [Fintype Ξ]
  {α : Type}

/-- Measure first: `a_{h,ξ} = K_h (M ξ φ)`. -/
private noncomputable def measureFirst (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (h : History Y) (ξ : Ξ)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : EuclideanSpace ℂ (ClosedDev V Ref) :=
  (placedKraus Ref Y h).toEuclideanLin ((M ξ).toEuclideanLin φ)

/-- Measure last: `b_{h,ξ} = M ξ (K_h φ)`. -/
private noncomputable def measureLast (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (h : History Y) (ξ : Ξ)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : EuclideanSpace ℂ (ClosedDev V Ref) :=
  (M ξ).toEuclideanLin ((placedKraus Ref Y h).toEuclideanLin φ)

/-- The swap functional: `Σ_h weight h Σ_ξ ‖K_h M ξ φ - M ξ K_h φ‖²`, the weighted squared
norm of the commutators `[K_h, M ξ] φ`. -/
private noncomputable def swapMass (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : ℝ :=
  ∑ h : History Y, History.weight Y h *
    ∑ ξ, ‖measureFirst M Y h ξ φ - measureLast M Y h ξ φ‖ ^ 2

/-- Expected score when applying the measurement to the input. The program
receives the post-measurement state. Only the scorer receives the outcome. -/
noncomputable def massFirst (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (φ : EuclideanSpace ℂ (ClosedDev V Ref))
    (f : α → Ξ → ℝ) : ℝ :=
  ∑ h : History Y, History.weight Y h *
    ∑ ξ, f (History.output Y h) ξ * ‖measureFirst M Y h ξ φ‖ ^ 2

/-- Expected score when measuring the state left by each history of the program.
The scorer receives the classical output and the measurement outcome. -/
noncomputable def massLast (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (φ : EuclideanSpace ℂ (ClosedDev V Ref))
    (f : α → Ξ → ℝ) : ℝ :=
  ∑ h : History Y, History.weight Y h *
    ∑ ξ, f (History.output Y h) ξ *
      ‖(M ξ).toEuclideanLin ((placedKraus Ref Y h).toEuclideanLin φ)‖ ^ 2

/-- Expand the late score over histories when the test uses the outcome. -/
theorem massLast_eq_sum (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (φ : EuclideanSpace ℂ (ClosedDev V Ref))
    (f : α → Ξ → ℝ) :
    massLast M Y φ f =
      ∑ h : History Y, History.weight Y h *
        ∑ ξ, f (History.output Y h) ξ *
          ‖(M ξ).toEuclideanLin ((placedKraus Ref Y h).toEuclideanLin φ)‖ ^ 2 := by
  rw [massLast]

/-- The functional the induction carries: `Σ_h weight h Σ_ξ ‖K_h u_ξ - M ξ K_h v‖²`, for a
family `u` and a vector `v`. At `u = (M · φ)`, `v = φ` it gives `swapMass M Y φ`. -/
private noncomputable def swapGap (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref))
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) : ℝ :=
  ∑ h : History Y, History.weight Y h *
    ∑ ξ, ‖(placedKraus Ref Y h).toEuclideanLin (u ξ) -
      (M ξ).toEuclideanLin ((placedKraus Ref Y h).toEuclideanLin v)‖ ^ 2

variable {M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}

/-! #### The step equations of `swapGap` -/

private theorem swapGap_pure (a : α) (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref))
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    swapGap M (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) u v =
      ∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2 := by
  rw [swapGap, History.sum_pure, History.weight_pure, one_mul, placedKraus_pure]
  simp only [Matrix.toLpLin_one, LinearMap.id_apply]

private theorem swapGap_sample (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
    (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref)) (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    swapGap M (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp (ClosedPorts V) α) u v =
      ∑ i, ((k : ℝ) + 1)⁻¹ * swapGap M (cont i) u v := by
  rw [swapGap, History.sum_sample]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [swapGap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.weight_sample, mul_assoc]
  rfl

private theorem swapGap_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref))
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    swapGap M (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) u v =
      swapGap M (cont ()) (fun ξ => (placedGate Ref w U).toEuclideanLin (u ξ))
        ((placedGate Ref w U).toEuclideanLin v) := by
  rw [swapGap, History.sum_unitary, swapGap]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.weight_unitary, placedKraus_unitary]
  simp only [toEuclideanLin_mul_apply]

private theorem swapGap_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
    (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref)) (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    swapGap M (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) u v =
      ∑ x, swapGap M (cont x) (fun ξ => (placedOutcome Ref w x).toEuclideanLin (u ξ))
        ((placedOutcome Ref w x).toEuclideanLin v) := by
  rw [swapGap, History.sum_measure]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [swapGap]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.weight_measure, placedKraus_measure]
  simp only [toEuclideanLin_mul_apply]

/-! #### Total masses -/

/-- Measuring first has total mass `‖φ‖²`, by completeness of both operations. -/
private theorem sum_norm_sq_measureFirst
    (hM : ∀ u, ∑ ξ, ‖(M ξ).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2)
    (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ h : History Y, History.weight Y h * ∑ ξ, ‖measureFirst M Y h ξ φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp only [measureFirst, Finset.mul_sum]
  rw [Finset.sum_comm, ← hM φ]
  exact Finset.sum_congr rfl fun ξ _ => History.sum_weight_mul_norm_sq Y _

/-- Measuring last has total mass `‖φ‖²`, by completeness of both operations. -/
private theorem sum_norm_sq_measureLast
    (hM : ∀ u, ∑ ξ, ‖(M ξ).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2)
    (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ h : History Y, History.weight Y h * ∑ ξ, ‖measureLast M Y h ξ φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp only [measureLast, hM]
  exact History.sum_weight_mul_norm_sq Y φ

/-! #### The runs -/

/-- Measuring first is the path functional from the post-measurement vectors. -/
theorem massFirst_eq_sum_histMass (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (f : α → Ξ → ℝ) :
    massFirst M Y φ f = ∑ ξ, histMass Y ((M ξ).toEuclideanLin φ) fun a => f a ξ := by
  simp only [massFirst, measureFirst, histMass_eq_sum, placedKraus, Finset.mul_sum]
  exact Finset.sum_comm

/-- Measuring last, with a score blind to the outcome, is the path functional of the
program. -/
private theorem massLast_const
    (hM : ∀ u, ∑ ξ, ‖(M ξ).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2)
    (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (f : α → ℝ) :
    massLast M Y φ (fun a _ => f a) = histMass Y φ f := by
  simp only [massLast_eq_sum, histMass_eq_sum, ← Finset.mul_sum, hM, placedKraus]

/-- Measuring last, with a score blind to the outcome, is the expected score of the run from
a unit vector. -/
theorem massLast_const_eq_sum_runWith [Fintype α]
    (hM : ∀ u, ∑ ξ, ‖(M ξ).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2)
    (Y : ProbOracleComp (ClosedPorts V) α) (ψ : EuclideanSpace ℂ (ClosedDev V Ref))
    (hψ : ‖ψ‖ = 1) (f : α → ℝ) :
    massLast M Y ψ (fun a _ => f a) = ∑ b, f b *
      ((ProbOracleComp.runWith (closedHandler V) Y (pureDeviceState ψ hψ)).map Prod.fst
        b).toReal := by
  rw [massLast_const hM, histMass_eq_sum_runWith]

end Functionals

/-! ### Almost-commuting programs -/

section AlmostCommuting

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {Ξ : Type} [Fintype Ξ]
  {α : Type}

/-- Each branch of `Y` has at most `q` gates `G` charged for moving the family
`M` through the program. Each charged gate satisfies
`∑ ξ, ‖(G * M ξ - M ξ * G) φ‖² ≤ c² ‖φ‖²` on every joint vector, including
the reference. All uncharged gates and intermediate outcome projectors must
commute with every `M ξ`. -/
inductive AlmostCommuting (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ) (c : ℝ) :
    ℕ → ProbOracleComp (ClosedPorts V) α → Prop
  /-- A returned value. -/
  | pure {q : ℕ} (a : α) : AlmostCommuting M c q (PFunctor.FreeM.pure a)
  /-- Increase the bound on the number of charged gates. -/
  | mono {q q' : ℕ} {Y : ProbOracleComp (ClosedPorts V) α} (hq : q ≤ q')
      (h : AlmostCommuting M c q Y) : AlmostCommuting M c q' Y
  /-- A uniform sample. -/
  | sample {q : ℕ} (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, AlmostCommuting M c q (cont i)) :
      AlmostCommuting M c q (PFunctor.FreeM.liftBind (Sum.inl k) cont)
  /-- A measurement of the wires `w` whose outcomes commute with `M`. -/
  | measure {q k : ℕ} (w : Fin k ↪ V) (hw : ∀ x ξ, Commute (placedOutcome Ref w x) (M ξ))
      (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, AlmostCommuting M c q (cont x)) :
      AlmostCommuting M c q (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont)
  /-- A gate that commutes with `M`. -/
  | same {q k : ℕ} (w : Fin k ↪ V) (U : Gate k) (hU : ∀ ξ, Commute (placedGate Ref w U) (M ξ))
      (cont : Unit → ProbOracleComp (ClosedPorts V) α) (h : AlmostCommuting M c q (cont ())) :
      AlmostCommuting M c q
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont)
  /-- A gate charged against the budget. -/
  | costly {q k : ℕ} (w : Fin k ↪ V) (U : Gate k)
      (hU : SumSqBound (fun ξ => placedGate Ref w U * M ξ - M ξ * placedGate Ref w U) c)
      (cont : Unit → ProbOracleComp (ClosedPorts V) α) (h : AlmostCommuting M c q (cont ())) :
      AlmostCommuting M c (q + 1)
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont)

/-- The invariant of the forward induction: for every family `u` and vector `v`,
`√(swapGap M Y u v) ≤ √(Σ_ξ ‖u_ξ - M ξ v‖²) + q |c| ‖v‖`. -/
private def SwapBound (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ) (c : ℝ) (q : ℕ)
    (Y : ProbOracleComp (ClosedPorts V) α) : Prop :=
  ∀ (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref)) (v : EuclideanSpace ℂ (ClosedDev V Ref)),
    √(swapGap M Y u v) ≤ √(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + q * |c| * ‖v‖

variable {M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ} {c : ℝ}

/-- Sequential execution adds the charged-gate budgets. The second program
may depend on the classical result of the first. -/
theorem AlmostCommuting.bind {β : Type} {q r : ℕ} {Y : ProbOracleComp (ClosedPorts V) α}
    (h : AlmostCommuting M c q Y) {f : α → ProbOracleComp (ClosedPorts V) β}
    (hf : ∀ a, AlmostCommuting M c r (f a)) : AlmostCommuting M c (q + r) (Y >>= f) := by
  induction h with
  | pure a => exact .mono (Nat.le_add_left r _) (hf a)
  | mono hq _ ih => exact .mono (Nat.add_le_add_right hq r) ih
  | sample k cont _ ih => exact .sample k (fun i => cont i >>= f) ih
  | measure w hw cont _ ih => exact .measure w hw (fun x => cont x >>= f) ih
  | same w U hU cont _ ih => exact .same w U hU (fun x => cont x >>= f) ih
  | costly w U hU cont _ ih =>
    rw [Nat.add_right_comm]
    exact .costly w U hU (fun x => cont x >>= f) ih

private theorem swapBound_pure {q : ℕ} (a : α) :
    SwapBound M c q (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) := by
  intro u v
  rw [swapGap_pure]
  have : 0 ≤ (q : ℝ) * |c| * ‖v‖ := by positivity
  linarith

private theorem swapBound_mono {q q' : ℕ} (hq : q ≤ q') {Y : ProbOracleComp (ClosedPorts V) α}
    (h : SwapBound M c q Y) : SwapBound M c q' Y := fun u v =>
  (h u v).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 hq) (abs_nonneg c)) (norm_nonneg v)))

private theorem swapBound_sample {q : ℕ} (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α) (ih : ∀ i, SwapBound M c q (cont i)) :
    SwapBound M c q (PFunctor.FreeM.liftBind (Sum.inl k) cont) := by
  intro u v
  have hR : 0 ≤ √(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + q * |c| * ‖v‖ := by positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.sqrt_le_left hR, swapGap_sample]
  calc ∑ i, ((k : ℝ) + 1)⁻¹ * swapGap M (cont i) u v
      ≤ ∑ _i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ *
          (√(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + q * |c| * ‖v‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_left hR).1 (ih i u v)) (inv_nonneg.2 hk.le)
    _ = (√(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + q * |c| * ‖v‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        rw [mul_inv_cancel₀ hk.ne', one_mul]

/-- A step that commutes with `M`: an instrument `G r` that splits the functional over its
outcomes keeps the bound, by Minkowski's inequality over the outcomes. -/
private theorem swapBound_of_split {q : ℕ} {R : Type} [Fintype R]
    (G : R → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (hG : ∀ x : EuclideanSpace ℂ (ClosedDev V Ref), ∑ r, ‖(G r).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2)
    (hGM : ∀ r ξ, Commute (G r) (M ξ)) {Y : ProbOracleComp (ClosedPorts V) α}
    {Y' : R → ProbOracleComp (ClosedPorts V) α}
    (hY : ∀ u v, swapGap M Y u v = ∑ r, swapGap M (Y' r)
      (fun ξ => (G r).toEuclideanLin (u ξ)) ((G r).toEuclideanLin v))
    (ih : ∀ r, SwapBound M c q (Y' r)) : SwapBound M c q Y := by
  intro u v
  have he : ∀ r ξ, (G r).toEuclideanLin (u ξ) - (M ξ).toEuclideanLin ((G r).toEuclideanLin v) =
      (G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v) := fun r ξ => by
    rw [map_sub, toEuclideanLin_comm_apply (hGM r ξ)]
  have hstep : ∀ r, swapGap M (Y' r) (fun ξ => (G r).toEuclideanLin (u ξ))
      ((G r).toEuclideanLin v) ≤
      (√(∑ ξ, ‖(G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v)‖ ^ 2) +
        q * |c| * ‖(G r).toEuclideanLin v‖) ^ 2 := by
    intro r
    have h := ih r (fun ξ => (G r).toEuclideanLin (u ξ)) ((G r).toEuclideanLin v)
    simp only [he] at h
    exact (Real.sqrt_le_left (by positivity)).1 h
  have hA : ∑ r, √(∑ ξ, ‖(G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v)‖ ^ 2) ^ 2 =
      ∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun r _ => Real.sq_sqrt (Finset.sum_nonneg fun ξ _ =>
      sq_nonneg ‖(G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v)‖), Finset.sum_comm]
    exact Finset.sum_congr rfl fun ξ _ => hG _
  have hB : ∑ r, ((q : ℝ) * |c| * ‖(G r).toEuclideanLin v‖) ^ 2 = ((q : ℝ) * |c| * ‖v‖) ^ 2 := by
    simp only [mul_pow]
    rw [← Finset.mul_sum, hG]
  rw [hY]
  calc √(∑ r, swapGap M (Y' r) (fun ξ => (G r).toEuclideanLin (u ξ)) ((G r).toEuclideanLin v))
      ≤ √(∑ r, (√(∑ ξ, ‖(G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v)‖ ^ 2) +
          q * |c| * ‖(G r).toEuclideanLin v‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ => hstep r)
    _ ≤ √(∑ r, √(∑ ξ, ‖(G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v)‖ ^ 2) ^ 2) +
          √(∑ r, ((q : ℝ) * |c| * ‖(G r).toEuclideanLin v‖) ^ 2) :=
        by
          simpa only [Real.norm_eq_abs, sq_abs] using sqrt_sum_norm_add_sq_le
            (fun r => √(∑ ξ, ‖(G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v)‖ ^ 2))
            (fun r => (q : ℝ) * |c| * ‖(G r).toEuclideanLin v‖)
    _ = √(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + q * |c| * ‖v‖ := by
        rw [hA, hB, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ q * |c| * ‖v‖)]

/-- A costly gate adds `|c| ‖v‖`: `G u_ξ - M ξ G v = G (u_ξ - M ξ v) + [G, M ξ] v`, and
Minkowski's inequality over `ξ`. -/
private theorem swapBound_costly {q k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (hU : SumSqBound (fun ξ => placedGate Ref w U * M ξ - M ξ * placedGate Ref w U) c)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (ih : SwapBound M c q (cont ())) :
    SwapBound M c (q + 1)
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont) := by
  intro u v
  rw [swapGap_unitary]
  refine (ih _ _).trans ?_
  have hsplit : ∀ ξ, (placedGate Ref w U).toEuclideanLin (u ξ) -
      (M ξ).toEuclideanLin ((placedGate Ref w U).toEuclideanLin v) =
      (placedGate Ref w U).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v) +
        (placedGate Ref w U * M ξ - M ξ * placedGate Ref w U).toEuclideanLin v := fun ξ => by
    rw [map_sub, map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply]
    abel
  have h1 : √(∑ ξ, ‖(placedGate Ref w U).toEuclideanLin (u ξ) -
      (M ξ).toEuclideanLin ((placedGate Ref w U).toEuclideanLin v)‖ ^ 2) ≤
      √(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + |c| * ‖v‖ := by
    simp only [hsplit]
    refine (sqrt_sum_norm_add_sq_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · congr 1
      exact Finset.sum_congr rfl fun ξ _ => congrArg (fun t : ℝ => t ^ 2) (norm_placedGate w U _)
    · rw [Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ |c| * ‖v‖), mul_pow, sq_abs]
      exact hU v
  rw [norm_placedGate]
  push_cast
  have e : ((q : ℝ) + 1) * |c| * ‖v‖ = q * |c| * ‖v‖ + |c| * ‖v‖ := by ring
  rw [e]
  linarith

/-- The invariant holds for every almost-commuting program. -/
private theorem AlmostCommuting.swapBound {q : ℕ} {Y : ProbOracleComp (ClosedPorts V) α}
    (h : AlmostCommuting M c q Y) : SwapBound M c q Y := by
  induction h with
  | pure a => exact swapBound_pure a
  | mono hq _ ih => exact swapBound_mono hq ih
  | sample k cont _ ih => exact swapBound_sample k cont ih
  | measure w hw cont _ ih =>
    exact swapBound_of_split (placedOutcome Ref w) (sum_norm_sq_placedOutcome w) hw
      (fun u v => swapGap_measure w cont u v) ih
  | same w U hU cont _ ih =>
    refine swapBound_of_split (fun _ : Unit => placedGate Ref w U)
      (fun x => by rw [Fintype.sum_unique, norm_placedGate]) (fun _ => hU)
      (Y' := fun _ => cont ()) (fun u v => ?_) fun _ => ih
    rw [swapGap_unitary, Fintype.sum_unique]
  | costly w U hU cont _ ih => exact swapBound_costly w U hU cont ih

private theorem AlmostCommuting.sqrt_swapMass_le {q : ℕ} {Y : ProbOracleComp (ClosedPorts V) α}
    (h : AlmostCommuting M c q Y) (hc : 0 ≤ c) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    √(swapMass M Y φ) ≤ q * c * ‖φ‖ := by
  change √(swapGap M Y (fun ξ => (M ξ).toEuclideanLin φ) φ) ≤ _
  simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, Real.sqrt_zero, zero_add, abs_of_nonneg hc] using
    h.swapBound (fun ξ => (M ξ).toEuclideanLin φ) φ

omit [Wires V] in
/-- A double sum over histories and outcomes, weighted by the histories, as one sum over pairs. -/
private theorem sum_weight_mul_sum (Y : ProbOracleComp (ClosedPorts V) α)
    (g : History Y → Ξ → ℝ) :
    ∑ h : History Y, History.weight Y h * ∑ ξ, g h ξ =
      ∑ p : History Y × Ξ, History.weight Y p.1 * g p.1 p.2 := by
  simp only [Finset.mul_sum]
  exact (Fintype.sum_prod_type' (fun h ξ => History.weight Y h * g h ξ)).symm

/-- The `ℓ¹` form: `Σ_h weight h Σ_ξ |‖a_{h,ξ}‖² - ‖b_{h,ξ}‖²| ≤ 2 q c ‖φ‖²`. -/
private theorem AlmostCommuting.sum_abs_sub_le
    (hM : ∀ u, ∑ ξ, ‖(M ξ).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2) {q : ℕ}
    {Y : ProbOracleComp (ClosedPorts V) α} (h : AlmostCommuting M c q Y) (hc : 0 ≤ c)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ h : History Y, History.weight Y h *
      ∑ ξ, |‖measureFirst M Y h ξ φ‖ ^ 2 - ‖measureLast M Y h ξ φ‖ ^ 2| ≤
      2 * q * c * ‖φ‖ ^ 2 := by
  have hD := h.sqrt_swapMass_le hc φ
  have ha := sum_norm_sq_measureFirst hM Y φ
  have hb := sum_norm_sq_measureLast hM Y φ
  rw [swapMass, sum_weight_mul_sum] at hD
  rw [sum_weight_mul_sum] at ha hb
  rw [sum_weight_mul_sum]
  refine (sum_mul_abs_sq_sub_sq_le (fun p : History Y × Ξ => History.weight Y p.1)
    (fun p => History.weight_nonneg Y p.1) _ _ hD ha hb).trans_eq ?_
  rw [Real.sqrt_sq (norm_nonneg φ)]
  ring

/-- Moving a complete measurement across a closed program changes the expected
score by at most `q c ‖φ‖²`. The score may depend on the outcome. The program
itself has no access to the outcome in either order. -/
theorem AlmostCommuting.abs_massFirst_sub_massLast_le
    (hM : ∀ u, ∑ ξ, ‖(M ξ).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2) {q : ℕ}
    {Y : ProbOracleComp (ClosedPorts V) α} (h : AlmostCommuting M c q Y) (hc : 0 ≤ c)
    (f : α → Ξ → ℝ) (hf0 : ∀ a ξ, 0 ≤ f a ξ) (hf1 : ∀ a ξ, f a ξ ≤ 1)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    |massFirst M Y φ f - massLast M Y φ f| ≤ q * c * ‖φ‖ ^ 2 := by
  have hl1 := h.sum_abs_sub_le hM hc φ
  have ha := sum_norm_sq_measureFirst hM Y φ
  have hb := sum_norm_sq_measureLast hM Y φ
  rw [sum_weight_mul_sum] at hl1 ha hb
  rw [massFirst, massLast_eq_sum, sum_weight_mul_sum, sum_weight_mul_sum]
  refine (abs_score_sub_le_half_weighted_l1 (fun p : History Y × Ξ => History.weight Y p.1)
    (fun p : History Y × Ξ => f (History.output Y p.1) p.2) _ _
    (fun p => History.weight_nonneg Y p.1) (fun p => hf0 _ _) (fun p => hf1 _ _)
    (ha.trans hb.symm)).trans ?_
  linarith

/-- If the measurement outcome is hidden, deferring the measurement leaves the
ordinary output distribution. Compare the early experiment directly to that run. -/
theorem AlmostCommuting.abs_histMass_sub_expect_le [Fintype α]
    (hM : ∀ u, ∑ ξ, ‖(M ξ).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2) {q : ℕ}
    {Y : ProbOracleComp (ClosedPorts V) α} (h : AlmostCommuting M c q Y) (hc : 0 ≤ c)
    (f : α → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1)
    (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) (hψ : ‖ψ‖ = 1) :
    |(∑ ξ, histMass Y ((M ξ).toEuclideanLin ψ) f) - ∑ b, f b *
      ((ProbOracleComp.runWith (closedHandler V) Y (pureDeviceState ψ hψ)).map Prod.fst
        b).toReal| ≤ q * c := by
  have hbound := h.abs_massFirst_sub_massLast_le hM hc (fun a _ => f a)
    (fun a _ => hf0 a) (fun a _ => hf1 a) ψ
  rw [massFirst_eq_sum_histMass, massLast_const_eq_sum_runWith hM Y ψ hψ, hψ, one_pow,
    mul_one] at hbound
  exact hbound

end AlmostCommuting

end Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
