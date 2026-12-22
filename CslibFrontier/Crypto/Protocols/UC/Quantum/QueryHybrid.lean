/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.PureState
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Probability.PMF.EventBind

/-!
# Closed programs whose gates differ until a point

The hybrid step of [Bennett, Bernstein, Brassard, Vazirani][BBBV1997] for closed quantum runs in
which samples and measurements are interleaved with the queries.

The operators `OracleHistory.placedGate` and `OracleHistory.placedOutcome` act on the joint
register `OracleHistory.ClosedDev`. A gate preserves the norm (`OracleHistory.norm_placedGate`).
Measuring preserves the sum of squared norms across outcomes
(`OracleHistory.sum_norm_sq_placedOutcome`).

Two families of closed programs `YA n` and `YB n`, indexed by a nonce `n : N`, have the same shape
until some point, which may lie at a different depth on each branch. Before it they differ only in
some unitaries, the *queries*: side A applies a gate `UA n` that depends on `n`, side B one gate
`UB` that does not. Every other operation before the point, a sample, a measurement or a shared
unitary, is the same on both sides and for every `n`. From the point on, both sides run the same
program, which may depend on `n` and on the history (`GatesDifferUntil`).

If every query satisfies the energy bound `∑ n, ‖(UA n - UB) φ‖² ≤ c² ‖φ‖²` (the gates placed on
the register, next to the reference) and every branch makes at most `q` queries before the point,
then for every event `E` on the output and every initial state,
`∑ n, (Pr[YA n ∈ E] - Pr[YB n ∈ E])² ≤ (q c)²` (`GatesDifferUntil.sum_sq_le`), so the mean gap over
`n` is at most `q c / √|N|` (`GatesDifferUntil.abs_mean_le`). The point at which the programs start
to agree may depend on the history, so the bound needs no cut at a history-dependent trigger.

**Proof.** The proof never matches the histories of `YA n` with those of `YB n`, which are
different types. For a program `Y` and any vector `v`, not necessarily a unit vector, let
`p(Y, v, E) = ∑ h, [output h ∈ E] · weight h · ‖(K_h ⊗ 1) v‖²`, the path form of
`CslibFrontier.Crypto.Protocols.UC.Quantum.PureState`. Its square root is a norm in the weighted
`ℓ²` space of the histories, and `E` and its complement split the norm identity
`History.sum_weight_mul_norm_sq`. With `Δ(Y, a; Y', b)` the squared distance of the pairs
`(√p(Y, a, E), √p(Y, a, Eᶜ))` and `(√p(Y', b, E), √p(Y', b, Eᶜ))`, the invariant, by induction on
the relation, is that for all vectors `a : N → _` and `b`,
`√(∑ n, Δ(YA n, a n; YB n, b)) ≤ √(∑ n, ‖a n - b‖²) + q |c| ‖b‖`.
A shared program contributes at most `‖a n - b‖²` by the reverse triangle inequality; samples,
measurements and shared unitaries split `p` over their outcomes and keep the bound by Minkowski's
inequality; a query adds `|c| ‖b‖` by the energy bound, because the B side applies the same `UB b`
for every `n`. At `a n = b = ψ`, `(Pr[A] - Pr[B])² ≤ Δ` for probabilities, which is why the
invariant carries `E` and its complement together: the constant stays `q c`, not `2 q c`. Mixed
initial states reduce to pure ones by the spectral decomposition
(`map_fst_runWith_closedHandler_eq_bind_pure`) and convexity.

## Main definitions

* `GatesDifferUntil`: two families of closed programs whose gates differ, in at most `q` queries,
  until a point from which they agree.

## Main results

* `GatesDifferUntil.sum_sq_le`: the squared gaps of the probabilities of an event, summed over the
  nonce, are at most `(q c)²`, from every initial state.
* `GatesDifferUntil.abs_mean_le`: the mean gap over the nonce is at most `q c / √|N|`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Matrix
open scoped ENNReal Kronecker

namespace OracleHistory

/-- The register of a closed program on the wires `V`, next to the reference `Ref`. -/
abbrev ClosedDev (V : Type) [Wires V] (Ref : Type) : Type := (Fin (Wires.card V) → Bool) × Ref

section Placed

variable {V : Type} [Wires V]

/-- The unitary `U` on the wires `w`, placed on the register of a closed program and extended by
the identity on the reference, as `closedHandler` applies it. -/
@[expose]
noncomputable def placedGate (Ref : Type) [DecidableEq Ref] {k : ℕ} (w : Fin k ↪ V) (U : Gate k) :
    Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  (place (w.trans (Wires.equiv (W := V)).toEmbedding) U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)

/-- The projector of the outcome `x` of a measurement of the wires `w`, placed as
`closedHandler` applies it. -/
@[expose]
noncomputable def placedOutcome (Ref : Type) [DecidableEq Ref] {k : ℕ} (w : Fin k ↪ V)
    (x : Fin k → Bool) : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  outcomeProjection (fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) x ⊗ₖ
    (1 : Matrix Ref Ref ℂ)

end Placed

end OracleHistory

open OracleHistory

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {N : Type} [Fintype N]
  {α : Type}

/-! ### The relation -/

variable (Ref) in
/-- `GatesDifferUntil Ref c q YA YB`: the closed programs `YA n` and `YB n`, for `n : N`, have the
same shape until a point, from which they run the same program; before it, they differ only in at
most `q` queries along every branch. A query applies a gate `UA n` on side A and one gate `UB` on
side B, which satisfy the energy bound `∑ n, ‖(UA n - UB) φ‖² ≤ c² ‖φ‖²` on the register and the
reference `Ref`. Every operation on side B before the point, and every shared one, is the same for
all `n`; only the continuations are families.

The relation is a proposition about the program trees; its only semantics is through the histories
of `CslibFrontier.Crypto.Protocols.UC.Quantum.PureState`. -/
inductive GatesDifferUntil (c : ℝ) :
    ℕ → (N → ProbOracleComp (ClosedPorts V) α) → (N → ProbOracleComp (ClosedPorts V) α) → Prop
  /-- From the point on, both sides run the same program. -/
  | done {q : ℕ} {YA YB : N → ProbOracleComp (ClosedPorts V) α} (h : ∀ n, YA n = YB n) :
      GatesDifferUntil c q YA YB
  /-- At most `q` queries are at most `q'` queries, for `q ≤ q'`. -/
  | mono {q q' : ℕ} {YA YB : N → ProbOracleComp (ClosedPorts V) α} (hq : q ≤ q')
      (h : GatesDifferUntil c q YA YB) : GatesDifferUntil c q' YA YB
  /-- Both sides sample uniformly from `Fin (k + 1)`, and continue related for every outcome. -/
  | sample {q : ℕ} (k : ℕ) (contA contB : N → Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, GatesDifferUntil c q (fun n => contA n i) (fun n => contB n i)) :
      GatesDifferUntil c q (fun n => PFunctor.FreeM.liftBind (Sum.inl k) (contA n))
        (fun n => PFunctor.FreeM.liftBind (Sum.inl k) (contB n))
  /-- Both sides measure the wires `w`, and continue related for every outcome. -/
  | measure {q k : ℕ} (w : Fin k ↪ V)
      (contA contB : N → (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, GatesDifferUntil c q (fun n => contA n x) (fun n => contB n x)) :
      GatesDifferUntil c q
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (contA n))
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (contB n))
  /-- Both sides apply the same unitary `U` to the wires `w`. -/
  | same {q k : ℕ} (w : Fin k ↪ V) (U : Gate k)
      (contA contB : N → Unit → ProbOracleComp (ClosedPorts V) α)
      (h : GatesDifferUntil c q (fun n => contA n ()) (fun n => contB n ())) :
      GatesDifferUntil c q
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (contA n))
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (contB n))
  /-- A query: side A applies `UA n` to the wires `w`, side B applies `UB`, and the placed gates
  satisfy the energy bound with constant `c`. -/
  | query {q k : ℕ} (w : Fin k ↪ V) (UA : N → Gate k) (UB : Gate k)
      (contA contB : N → Unit → ProbOracleComp (ClosedPorts V) α)
      (hU : ∀ φ : EuclideanSpace ℂ ((Fin (Wires.card V) → Bool) × Ref),
        ∑ n, ‖(((place (w.trans (Wires.equiv (W := V)).toEmbedding) (UA n) :
            Matrix (Fin (Wires.card V) → Bool) (Fin (Wires.card V) → Bool) ℂ) -
          (place (w.trans (Wires.equiv (W := V)).toEmbedding) UB :
            Matrix (Fin (Wires.card V) → Bool) (Fin (Wires.card V) → Bool) ℂ)) ⊗ₖ
            (1 : Matrix Ref Ref ℂ)).toEuclideanLin φ‖ ^ 2 ≤ c ^ 2 * ‖φ‖ ^ 2)
      (h : GatesDifferUntil c q (fun n => contA n ()) (fun n => contB n ())) :
      GatesDifferUntil c (q + 1)
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary (UA n)⟩)) (contA n))
        (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary UB⟩)) (contB n))

/-! ### Real inequalities -/

section Real

/-- The norm of a real Euclidean vector given by its coordinates. -/
theorem norm_toLp_real {ι : Type} [Fintype ι] (g : ι → ℝ) :
    ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ = √(∑ i, g i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp

/-- The reverse triangle inequality in `ℓ²`, for the square roots of nonnegative families. -/
private theorem sq_sqrt_sum_sub_le {ι : Type} [Fintype ι] (s t : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (ht : ∀ i, 0 ≤ t i) :
    (√(∑ i, s i) - √(∑ i, t i)) ^ 2 ≤ ∑ i, (√(s i) - √(t i)) ^ 2 := by
  have h := abs_norm_sub_norm_le (WithLp.toLp 2 (fun i => √(s i)) : EuclideanSpace ℝ ι)
    (WithLp.toLp 2 fun i => √(t i))
  rw [← WithLp.toLp_sub, norm_toLp_real, norm_toLp_real, norm_toLp_real] at h
  simp only [Real.sq_sqrt, hs, ht, Pi.sub_apply] at h
  calc (√(∑ i, s i) - √(∑ i, t i)) ^ 2 = |√(∑ i, s i) - √(∑ i, t i)| ^ 2 := (sq_abs _).symm
    _ ≤ √(∑ i, (√(s i) - √(t i)) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = ∑ i, (√(s i) - √(t i)) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- Minkowski's inequality in the weighted `ℓ²`. -/
private theorem sqrt_sum_mul_add_sq_le {ι : Type} [Fintype ι] (w f g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    √(∑ i, w i * (f i + g i) ^ 2) ≤ √(∑ i, w i * f i ^ 2) + √(∑ i, w i * g i ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 (fun i => √(w i) * f i) : EuclideanSpace ℝ ι)
    (WithLp.toLp 2 fun i => √(w i) * g i)
  rw [← WithLp.toLp_add, norm_toLp_real, norm_toLp_real, norm_toLp_real] at h
  simpa only [Pi.add_apply, ← mul_add, mul_pow, Real.sq_sqrt, hw] using h

/-- The reverse triangle inequality, squared. -/
private theorem sq_norm_sub_norm_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    (‖x‖ - ‖y‖) ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) 2

/-- A weighted version of `sq_norm_sub_norm_le`, with square roots. -/
private theorem sq_sqrt_mul_sub_le {E : Type*} [SeminormedAddCommGroup E] {w : ℝ} (hw : 0 ≤ w)
    (x y : E) : (√(w * ‖x‖ ^ 2) - √(w * ‖y‖ ^ 2)) ^ 2 ≤ w * ‖x - y‖ ^ 2 := by
  rw [Real.sqrt_mul hw, Real.sqrt_mul hw, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), ← mul_sub, mul_pow, Real.sq_sqrt hw]
  exact mul_le_mul_of_nonneg_left (sq_norm_sub_norm_le x y) hw

/-- Two probability vectors `(u², u'²)` and `(v², v'²)` on two points: the squared gap of the first
coordinates is at most the squared distance of the amplitude vectors. -/
private theorem sq_sq_sub_sq_le {u v u' v' : ℝ} (hu : u ^ 2 + u' ^ 2 = 1)
    (hv : v ^ 2 + v' ^ 2 = 1) : (u ^ 2 - v ^ 2) ^ 2 ≤ (u - v) ^ 2 + (u' - v') ^ 2 := by
  have h2 : 2 * (u ^ 2 - v ^ 2) = (u - v) * (u + v) - (u' - v') * (u' + v') := by
    linear_combination hu - hv
  have hcs : ((u - v) * (u + v) - (u' - v') * (u' + v')) ^ 2 ≤
      ((u - v) ^ 2 + (u' - v') ^ 2) * ((u + v) ^ 2 + (u' + v') ^ 2) := by
    nlinarith [sq_nonneg ((u - v) * (u' + v') + (u + v) * (u' - v'))]
  have h4 : (u + v) ^ 2 + (u' + v') ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (u - v), sq_nonneg (u' - v')]
  have hA : 0 ≤ (u - v) ^ 2 + (u' - v') ^ 2 := by positivity
  have : 4 * (u ^ 2 - v ^ 2) ^ 2 ≤ 4 * ((u - v) ^ 2 + (u' - v') ^ 2) :=
    calc 4 * (u ^ 2 - v ^ 2) ^ 2 = (2 * (u ^ 2 - v ^ 2)) ^ 2 := by ring
      _ = ((u - v) * (u + v) - (u' - v') * (u' + v')) ^ 2 := by rw [h2]
      _ ≤ ((u - v) ^ 2 + (u' - v') ^ 2) * ((u + v) ^ 2 + (u' + v') ^ 2) := hcs
      _ ≤ ((u - v) ^ 2 + (u' - v') ^ 2) * 4 := mul_le_mul_of_nonneg_left h4 hA
      _ = 4 * ((u - v) ^ 2 + (u' - v') ^ 2) := mul_comm _ _
  linarith

/-- If the squares of a family add up to at most `B²`, its mean is at most `B / √n`, by
Cauchy–Schwarz. -/
private theorem abs_sum_div_card_le {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {B : ℝ}
    (h : ∑ i, x i ^ 2 ≤ B ^ 2) (hB : 0 ≤ B) :
    |(∑ i, x i) / Fintype.card ι| ≤ B / √(Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hcs : (∑ i, x i) ^ 2 ≤ Fintype.card ι * B ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x fun _ => 1
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [mul_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_left h hn.le)
  have hs : |∑ i, x i| ≤ √(Fintype.card ι) * B := by
    rw [← Real.sqrt_sq hB, ← Real.sqrt_mul hn.le]
    exact Real.abs_le_sqrt hcs
  have hsn : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn
  rw [abs_div, abs_of_pos hn, div_le_div_iff₀ hn hsn]
  calc |∑ i, x i| * √(Fintype.card ι : ℝ) ≤ √(Fintype.card ι : ℝ) * B * √(Fintype.card ι : ℝ) :=
        mul_le_mul_of_nonneg_right hs hsn.le
    _ = B * Fintype.card ι := by
      rw [mul_comm (√(Fintype.card ι : ℝ)) B, mul_assoc, Real.mul_self_sqrt hn.le]

end Real

/-! ### The path form of an event -/

section PathForm

/-- A matrix product on the register acts, next to the reference, factor by factor. -/
theorem toEuclideanLin_mul_kronecker_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (K P : Matrix ι ι ℂ) (v : EuclideanSpace ℂ (ι × Ref)) :
    ((K * P) ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin v =
      (K ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin
        ((P ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin v) := by
  rw [show (K * P) ⊗ₖ (1 : Matrix Ref Ref ℂ) = (K ⊗ₖ 1) * (P ⊗ₖ 1) by
    rw [← mul_kronecker_mul, Matrix.mul_one]]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- The squared norm of the part of `v` whose output has `f`-value `e`: the path form
`∑ h, [f (output h) = e] · weight h · ‖(K_h ⊗ 1) v‖²`, for any vector `v`. -/
private noncomputable def partNormSq (f : α → Bool) (Y : ProbOracleComp (ClosedPorts V) α)
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) (e : Bool) : ℝ :=
  ∑ h : History Y, if f (History.output Y h) = e then
    History.weight Y h * ‖(History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin v‖ ^ 2
  else 0

private theorem partNormSq_nonneg (f : α → Bool) (Y : ProbOracleComp (ClosedPorts V) α)
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) (e : Bool) :
    0 ≤ partNormSq f Y v e :=
  Finset.sum_nonneg fun h _ => by
    split_ifs
    · exact mul_nonneg (History.weight_nonneg Y h) (sq_nonneg _)
    · exact le_rfl

/-- The two parts add up to the squared norm. -/
private theorem sum_partNormSq (f : α → Bool) (Y : ProbOracleComp (ClosedPorts V) α)
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ e, partNormSq f Y v e = ‖v‖ ^ 2 := by
  unfold partNormSq
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact History.sum_weight_mul_norm_sq Y v

private theorem partNormSq_sample (f : α → Bool) (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) (e : Bool) :
    partNormSq f (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp (ClosedPorts V) α) v e =
      ∑ i, ((k : ℝ) + 1)⁻¹ * partNormSq f (cont i) v e := by
  rw [partNormSq, History.sum_sample]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partNormSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_sample, History.weight_sample, History.kraus_sample, mul_ite, mul_zero,
    mul_assoc]

private theorem partNormSq_unitary (f : α → Bool) {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α)
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) (e : Bool) :
    partNormSq f (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) v e =
      partNormSq f (cont ()) ((placedGate Ref w U).toEuclideanLin v) e := by
  rw [partNormSq, History.sum_unitary, partNormSq]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_unitary, History.weight_unitary, History.kraus_unitary,
    toEuclideanLin_mul_kronecker_one, placedGate]

private theorem partNormSq_measure (f : α → Bool) {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) (e : Bool) :
    partNormSq f (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) v e =
      ∑ x, partNormSq f (cont x) ((placedOutcome Ref w x).toEuclideanLin v) e := by
  rw [partNormSq, History.sum_measure]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [partNormSq]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_measure, History.weight_measure, History.kraus_measure,
    toEuclideanLin_mul_kronecker_one, placedOutcome]

/-- A placed unitary preserves norms, next to the reference. -/
theorem OracleHistory.norm_placedGate {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ‖(placedGate Ref w U).toEuclideanLin v‖ = ‖v‖ := by
  refine Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
    (K := placedGate Ref w U) ?_ v
  rw [placedGate, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.mul_one, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem (place _ U).property,
    one_kronecker_one]

/-- The outcome projectors of a measurement split the squared norm. -/
theorem OracleHistory.sum_norm_sq_placedOutcome {k : ℕ} (w : Fin k ↪ V)
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ x, ‖(placedOutcome Ref w x).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [placedOutcome, ← outcomeProjection_comp_fst, outcomeProjection_toEuclideanLin]
  exact sum_sq_norm_projOutcomes_fibers _ v

/-- The squared distance of the amplitude pairs `(√p(Y, v, e))ₑ` and `(√p(Y', v', e))ₑ`. -/
private noncomputable def gap (f : α → Bool) (Y Y' : ProbOracleComp (ClosedPorts V) α)
    (v v' : EuclideanSpace ℂ (ClosedDev V Ref)) : ℝ :=
  ∑ e, (√(partNormSq f Y v e) - √(partNormSq f Y' v' e)) ^ 2

/-- **The same program**: the gap of one program from two vectors is at most the squared distance
of the vectors. -/
private theorem gap_self_le (f : α → Bool) (Y : ProbOracleComp (ClosedPorts V) α)
    (a b : EuclideanSpace ℂ (ClosedDev V Ref)) :
    gap f Y Y a b ≤ ‖a - b‖ ^ 2 := by
  rw [← sum_partNormSq f Y (a - b)]
  refine Finset.sum_le_sum fun e _ => ?_
  refine (sq_sqrt_sum_sub_le _ _ (fun h => ?_) (fun h => ?_)).trans
    (Finset.sum_le_sum fun h _ => ?_)
  · split_ifs
    · exact mul_nonneg (History.weight_nonneg Y h) (sq_nonneg _)
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (History.weight_nonneg Y h) (sq_nonneg _)
    · exact le_rfl
  · split_ifs
    · rw [map_sub]
      exact sq_sqrt_mul_sub_le (History.weight_nonneg Y h) _ _
    · simp

/-- **A node that splits the path form**: if both programs split, over the outcomes `x` of a
common node with weights `w x`, into continuations started from `va x` and `vb x`, the gap is at
most the weighted sum of the gaps of the continuations. -/
private theorem gap_le_of_split {X : Type} [Fintype X] (f : α → Bool) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (YA YB : ProbOracleComp (ClosedPorts V) α)
    (contA contB : X → ProbOracleComp (ClosedPorts V) α)
    (u u' : EuclideanSpace ℂ (ClosedDev V Ref))
    (va vb : X → EuclideanSpace ℂ (ClosedDev V Ref))
    (hA : ∀ e, partNormSq f YA u e = ∑ x, w x * partNormSq f (contA x) (va x) e)
    (hB : ∀ e, partNormSq f YB u' e = ∑ x, w x * partNormSq f (contB x) (vb x) e) :
    gap f YA YB u u' ≤ ∑ x, w x * gap f (contA x) (contB x) (va x) (vb x) := by
  unfold gap
  simp only [hA, hB, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => (sq_sqrt_sum_sub_le _ _
    (fun x => mul_nonneg (hw x) (partNormSq_nonneg f _ _ e))
    (fun x => mul_nonneg (hw x) (partNormSq_nonneg f _ _ e))).trans
      (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [Real.sqrt_mul (hw x), Real.sqrt_mul (hw x), ← mul_sub, mul_pow, Real.sq_sqrt (hw x)]

variable (Ref) in
/-- The invariant of the induction: for all vectors `a n` and `b`,
`√(∑ n, Δ(YA n, a n; YB n, b)) ≤ √(∑ n, ‖a n - b‖²) + q |c| ‖b‖`. -/
private def HybridBound (f : α → Bool) (c : ℝ) (q : ℕ)
    (YA YB : N → ProbOracleComp (ClosedPorts V) α) : Prop :=
  ∀ (a : N → EuclideanSpace ℂ (ClosedDev V Ref))
    (b : EuclideanSpace ℂ (ClosedDev V Ref)),
    √(∑ n, gap f (YA n) (YB n) (a n) b) ≤ √(∑ n, ‖a n - b‖ ^ 2) + q * |c| * ‖b‖

private theorem hybridBound_done (f : α → Bool) {c : ℝ} {q : ℕ}
    {YA YB : N → ProbOracleComp (ClosedPorts V) α} (h : ∀ n, YA n = YB n) :
    HybridBound Ref f c q YA YB := by
  intro a b
  obtain rfl : YA = YB := funext h
  calc √(∑ n, gap f (YA n) (YA n) (a n) b) ≤ √(∑ n, ‖a n - b‖ ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ => gap_self_le f (YA n) (a n) b)
    _ ≤ √(∑ n, ‖a n - b‖ ^ 2) + q * |c| * ‖b‖ := le_add_of_nonneg_right (by positivity)

private theorem hybridBound_mono (f : α → Bool) {c : ℝ} {q q' : ℕ}
    {YA YB : N → ProbOracleComp (ClosedPorts V) α} (hq : q ≤ q')
    (h : HybridBound Ref f c q YA YB) : HybridBound Ref f c q' YA YB := fun a b =>
  (h a b).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hq) (abs_nonneg c)) (norm_nonneg b)))

/-- **Nodes that split the path form**: samples, measurements and shared unitaries keep the
invariant, by Minkowski's inequality over their outcomes. -/
private theorem hybridBound_of_split (f : α → Bool) {c : ℝ} {q : ℕ} {X : Type} [Fintype X]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (P : X → EuclideanSpace ℂ (ClosedDev V Ref) →ₗ[ℂ]
      EuclideanSpace ℂ (ClosedDev V Ref))
    (hP : ∀ v, ∑ x, w x * ‖P x v‖ ^ 2 = ‖v‖ ^ 2)
    {YA YB : N → ProbOracleComp (ClosedPorts V) α}
    (contA contB : N → X → ProbOracleComp (ClosedPorts V) α)
    (hA : ∀ n v e, partNormSq f (YA n) v e = ∑ x, w x * partNormSq f (contA n x) (P x v) e)
    (hB : ∀ n v e, partNormSq f (YB n) v e = ∑ x, w x * partNormSq f (contB n x) (P x v) e)
    (ih : ∀ x, HybridBound Ref f c q (fun n => contA n x) (fun n => contB n x)) :
    HybridBound Ref f c q YA YB := by
  intro a b
  let A (x : X) := √(∑ n, ‖P x (a n) - P x b‖ ^ 2)
  let B (x : X) := q * |c| * ‖P x b‖
  have hD : ∀ x, ∑ n, gap f (contA n x) (contB n x) (P x (a n)) (P x b) ≤ (A x + B x) ^ 2 := by
    intro x
    have hAB : 0 ≤ A x + B x := by
      dsimp only [A, B]
      positivity
    refine (Real.sqrt_le_left hAB).mp ?_
    exact ih x (fun n => P x (a n)) (P x b)
  have h1 : ∑ n, gap f (YA n) (YB n) (a n) b ≤ ∑ x, w x * (A x + B x) ^ 2 :=
    calc ∑ n, gap f (YA n) (YB n) (a n) b
        ≤ ∑ n, ∑ x, w x * gap f (contA n x) (contB n x) (P x (a n)) (P x b) :=
          Finset.sum_le_sum fun n _ => gap_le_of_split f w hw _ _ _ _ _ _ _ _
            (hA n (a n)) (hB n b)
      _ = ∑ x, w x * ∑ n, gap f (contA n x) (contB n x) (P x (a n)) (P x b) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ x, w x * (A x + B x) ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hD x) (hw x)
  have hA2 : ∑ x, w x * A x ^ 2 = ∑ n, ‖a n - b‖ ^ 2 := by
    simp (disch := positivity) only [A, Real.sq_sqrt, Finset.mul_sum, ← map_sub]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => hP (a n - b)
  have hB2 : ∑ x, w x * B x ^ 2 = (q * |c| * ‖b‖) ^ 2 := by
    rw [mul_pow, ← hP b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [B]
    ring
  calc √(∑ n, gap f (YA n) (YB n) (a n) b) ≤ √(∑ x, w x * (A x + B x) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ ≤ √(∑ x, w x * A x ^ 2) + √(∑ x, w x * B x ^ 2) := sqrt_sum_mul_add_sq_le w A B hw
    _ = √(∑ n, ‖a n - b‖ ^ 2) + q * |c| * ‖b‖ := by
      rw [hA2, hB2, Real.sqrt_sq (by positivity)]

/-- **A query** adds `|c| ‖b‖` to the invariant, by the energy bound: side B applies the same
`UB b` for every `n`. -/
private theorem hybridBound_query (f : α → Bool) {c : ℝ} {q k : ℕ} (w : Fin k ↪ V)
    (UA : N → Gate k) (UB : Gate k) (contA contB : N → Unit → ProbOracleComp (ClosedPorts V) α)
    (hU : ∀ φ : EuclideanSpace ℂ (ClosedDev V Ref),
      ∑ n, ‖(((place (w.trans (Wires.equiv (W := V)).toEmbedding) (UA n) :
          Matrix (Fin (Wires.card V) → Bool) (Fin (Wires.card V) → Bool) ℂ) -
        (place (w.trans (Wires.equiv (W := V)).toEmbedding) UB :
          Matrix (Fin (Wires.card V) → Bool) (Fin (Wires.card V) → Bool) ℂ)) ⊗ₖ
          (1 : Matrix Ref Ref ℂ)).toEuclideanLin φ‖ ^ 2 ≤ c ^ 2 * ‖φ‖ ^ 2)
    (ih : HybridBound Ref f c q (fun n => contA n ()) (fun n => contB n ())) :
    HybridBound Ref f c (q + 1)
      (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary (UA n)⟩)) (contA n))
      (fun n => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary UB⟩)) (contB n)) := by
  intro a b
  let T (U : Gate k) := (placedGate Ref w U).toEuclideanLin
  have hT (U : Gate k) (v) : ‖T U v‖ = ‖v‖ := norm_placedGate w U v
  have hgap : ∀ n, gap f
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary (UA n)⟩)) (contA n) :
        ProbOracleComp (ClosedPorts V) α)
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary UB⟩)) (contB n)) (a n) b =
      gap f (contA n ()) (contB n ()) (T (UA n) (a n)) (T UB b) := by
    intro n
    simp only [gap, partNormSq_unitary, T]
  have hstep : ∀ n, ‖T (UA n) (a n) - T UB b‖ ≤ ‖a n - b‖ + ‖T (UA n) b - T UB b‖ := by
    intro n
    calc ‖T (UA n) (a n) - T UB b‖ = ‖T (UA n) (a n - b) + (T (UA n) b - T UB b)‖ := by
          rw [map_sub]
          abel_nf
      _ ≤ ‖T (UA n) (a n - b)‖ + ‖T (UA n) b - T UB b‖ := norm_add_le _ _
      _ = ‖a n - b‖ + ‖T (UA n) b - T UB b‖ := by rw [hT]
  have henergy : √(∑ n, ‖T (UA n) b - T UB b‖ ^ 2) ≤ |c| * ‖b‖ := by
    calc √(∑ n, ‖T (UA n) b - T UB b‖ ^ 2) ≤ √(c ^ 2 * ‖b‖ ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          simpa only [T, placedGate, Matrix.sub_kronecker, map_sub, LinearMap.sub_apply] using hU b
      _ = |c| * ‖b‖ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)]
  have hmink : √(∑ n, ‖T (UA n) (a n) - T UB b‖ ^ 2) ≤ √(∑ n, ‖a n - b‖ ^ 2) + |c| * ‖b‖ :=
    calc √(∑ n, ‖T (UA n) (a n) - T UB b‖ ^ 2)
        ≤ √(∑ n, 1 * (‖a n - b‖ + ‖T (UA n) b - T UB b‖) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ => by
            rw [one_mul]
            exact pow_le_pow_left₀ (norm_nonneg _) (hstep n) 2)
      _ ≤ √(∑ n, 1 * ‖a n - b‖ ^ 2) + √(∑ n, 1 * ‖T (UA n) b - T UB b‖ ^ 2) :=
          sqrt_sum_mul_add_sq_le (fun _ => 1) _ _ fun _ => zero_le_one
      _ ≤ √(∑ n, ‖a n - b‖ ^ 2) + |c| * ‖b‖ := by
          simp only [one_mul]
          exact add_le_add le_rfl henergy
  simp only [hgap]
  calc √(∑ n, gap f (contA n ()) (contB n ()) (T (UA n) (a n)) (T UB b))
      ≤ √(∑ n, ‖T (UA n) (a n) - T UB b‖ ^ 2) + q * |c| * ‖T UB b‖ :=
        ih (fun n => T (UA n) (a n)) (T UB b)
    _ ≤ √(∑ n, ‖a n - b‖ ^ 2) + |c| * ‖b‖ + q * |c| * ‖b‖ := by
        rw [hT]
        exact add_le_add hmink le_rfl
    _ = √(∑ n, ‖a n - b‖ ^ 2) + ((q + 1 : ℕ) : ℝ) * |c| * ‖b‖ := by
        push_cast
        ring

/-- **The invariant** holds along every derivation of the relation. -/
private theorem GatesDifferUntil.hybridBound (f : α → Bool) {c : ℝ} {q : ℕ}
    {YA YB : N → ProbOracleComp (ClosedPorts V) α} (h : GatesDifferUntil Ref c q YA YB) :
    HybridBound Ref f c q YA YB := by
  induction h with
  | done hY => exact hybridBound_done f hY
  | mono hq _ ih => exact hybridBound_mono f hq ih
  | sample k contA contB _ ih =>
    refine hybridBound_of_split f (fun _ => ((k : ℝ) + 1)⁻¹) (fun _ => by positivity)
      (fun _ => LinearMap.id) (fun v => ?_) contA contB
      (fun n v e => partNormSq_sample f k (contA n) v e)
      (fun n v e => partNormSq_sample f k (contB n) v e) ih
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, LinearMap.id_apply,
      ← mul_assoc]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), one_mul]
  | measure w contA contB _ ih =>
    exact hybridBound_of_split f (fun _ => 1) (fun _ => zero_le_one)
      (fun x => (placedOutcome Ref w x).toEuclideanLin)
      (fun v => by simpa only [one_mul] using sum_norm_sq_placedOutcome w v) contA contB
      (fun n v e => by simpa only [one_mul] using partNormSq_measure f w (contA n) v e)
      (fun n v e => by simpa only [one_mul] using partNormSq_measure f w (contB n) v e) ih
  | same w U contA contB _ ih =>
    exact hybridBound_of_split (X := Unit) f (fun _ => 1) (fun _ => zero_le_one)
      (fun _ => (placedGate Ref w U).toEuclideanLin)
      (fun v => by simp only [Fintype.sum_unique, one_mul, norm_placedGate]) contA contB
      (fun n v e => by
        simp only [Fintype.sum_unique, one_mul]
        exact partNormSq_unitary f w U (contA n) v e)
      (fun n v e => by
        simp only [Fintype.sum_unique, one_mul]
        exact partNormSq_unitary f w U (contB n) v e) fun _ => ih
  | query w UA UB contA contB hU _ ih => exact hybridBound_query f w UA UB contA contB hU ih

end PathForm

/-! ### The bounds -/

/-- The probability of an event, from a pure state, is the part of the path form in it. -/
private theorem toReal_toOuterMeasure_pure (E : Set α) [DecidablePred (· ∈ E)]
    (Y : ProbOracleComp (ClosedPorts V) α)
    (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) (hψ : ‖ψ‖ = 1) :
    (((ProbOracleComp.runWith (closedHandler V) Y (pureDeviceState ψ hψ)).map
      Prod.fst).toOuterMeasure E).toReal = partNormSq (fun a => decide (a ∈ E)) Y ψ true := by
  classical
  have hpt : ∀ b, E.indicator
      ((ProbOracleComp.runWith (closedHandler V) Y (pureDeviceState ψ hψ)).map Prod.fst) b =
      ∑ h : History Y, if History.output Y h = b then (if History.output Y h ∈ E then
        ENNReal.ofReal (History.weight Y h *
          ‖(History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin ψ‖ ^ 2) else 0) else 0 := by
    intro b
    rw [Set.indicator_apply, map_fst_runWith_closedHandler_pure_apply]
    split_ifs with hb
    · refine Finset.sum_congr rfl fun h _ => ?_
      by_cases h1 : History.output Y h = b
      · subst h1
        simp [hb]
      · simp [h1]
    · refine (Finset.sum_eq_zero fun h _ => ?_).symm
      by_cases h1 : History.output Y h = b
      · subst h1
        simp [hb]
      · simp [h1]
  rw [PMF.toOuterMeasure_apply]
  simp only [hpt]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp only [tsum_ite_eq']
  rw [ENNReal.toReal_sum (fun h _ => by split_ifs <;> simp), partNormSq]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hE : History.output Y h ∈ E
  · simp [hE, ENNReal.toReal_ofReal (mul_nonneg (History.weight_nonneg Y h) (sq_nonneg _))]
  · simp [hE]

/-- `GatesDifferUntil.sum_sq_le` from a pure state. -/
private theorem GatesDifferUntil.sum_sq_le_pure {c : ℝ} {q : ℕ}
    {YA YB : N → ProbOracleComp (ClosedPorts V) α} (h : GatesDifferUntil Ref c q YA YB)
    (E : Set α) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) (hψ : ‖ψ‖ = 1) :
    ∑ n, ((((ProbOracleComp.runWith (closedHandler V) (YA n) (pureDeviceState ψ hψ)).map
        Prod.fst).toOuterMeasure E).toReal -
      (((ProbOracleComp.runWith (closedHandler V) (YB n) (pureDeviceState ψ hψ)).map
        Prod.fst).toOuterMeasure E).toReal) ^ 2 ≤ (q * c) ^ 2 := by
  classical
  set f : α → Bool := fun a => decide (a ∈ E)
  have hB := h.hybridBound f (fun _ => ψ) ψ
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, Real.sqrt_zero, zero_add, hψ, mul_one] at hB
  have hsum : ∑ n, gap f (YA n) (YB n) ψ ψ ≤ (q * c) ^ 2 := by
    rw [mul_pow, ← sq_abs c, ← mul_pow]
    exact (Real.sqrt_le_left (by positivity)).mp hB
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) hsum
  rw [toReal_toOuterMeasure_pure, toReal_toOuterMeasure_pure]
  have hA := sum_partNormSq f (YA n) ψ
  have hB' := sum_partNormSq f (YB n) ψ
  rw [Fintype.sum_bool, hψ, one_pow] at hA hB'
  have key := sq_sq_sub_sq_le (u := √(partNormSq f (YA n) ψ true))
    (u' := √(partNormSq f (YA n) ψ false)) (v := √(partNormSq f (YB n) ψ true))
    (v' := √(partNormSq f (YB n) ψ false))
    (by rw [Real.sq_sqrt (partNormSq_nonneg ..), Real.sq_sqrt (partNormSq_nonneg ..), hA])
    (by rw [Real.sq_sqrt (partNormSq_nonneg ..), Real.sq_sqrt (partNormSq_nonneg ..), hB'])
  rw [Real.sq_sqrt (partNormSq_nonneg ..), Real.sq_sqrt (partNormSq_nonneg ..)] at key
  rw [gap, Fintype.sum_bool]
  exact key

/-- **The hybrid bound of closed programs whose gates differ until a point.** If `YA` and `YB`
differ, along every branch, in at most `q` queries whose gates satisfy the energy bound with
constant `c` before they agree, then from every initial state `s` the probabilities of every event
`E` on the output satisfy `∑ n, (Pr[YA n ∈ E] - Pr[YB n ∈ E])² ≤ (q c)²`. -/
theorem GatesDifferUntil.sum_sq_le {c : ℝ} {q : ℕ} {YA YB : N → ProbOracleComp (ClosedPorts V) α}
    (h : GatesDifferUntil Ref c q YA YB) (E : Set α) (s : DeviceState (Wires.card V) Ref Unit) :
    ∑ n, ((((ProbOracleComp.runWith (closedHandler V) (YA n) s).map Prod.fst).toOuterMeasure
        E).toReal -
      (((ProbOracleComp.runWith (closedHandler V) (YB n) s).map Prod.fst).toOuterMeasure
        E).toReal) ^ 2 ≤ (q * c) ^ 2 := by
  classical
  obtain ⟨p, φ, hφ, hY⟩ := map_fst_runWith_closedHandler_eq_bind_pure s
  have hpr : ∀ Y : ProbOracleComp (ClosedPorts V) α,
      (((ProbOracleComp.runWith (closedHandler V) Y s).map Prod.fst).toOuterMeasure E).toReal =
        ∑ i, (p i).toReal * (((ProbOracleComp.runWith (closedHandler V) Y
          (pureDeviceState (φ i) (hφ i))).map Prod.fst).toOuterMeasure E).toReal := by
    intro Y
    rw [hY Y, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  have hp0 : ∀ i, 0 ≤ (p i).toReal := fun _ => ENNReal.toReal_nonneg
  have hp1 := Cslib.Probability.PMF.sum_toReal p
  simp only [hpr, ← Finset.sum_sub_distrib, ← mul_sub]
  calc ∑ n, (∑ i, (p i).toReal *
        ((((ProbOracleComp.runWith (closedHandler V) (YA n)
          (pureDeviceState (φ i) (hφ i))).map Prod.fst).toOuterMeasure E).toReal -
        (((ProbOracleComp.runWith (closedHandler V) (YB n)
          (pureDeviceState (φ i) (hφ i))).map Prod.fst).toOuterMeasure E).toReal)) ^ 2
      ≤ ∑ n, ∑ i, (p i).toReal *
        ((((ProbOracleComp.runWith (closedHandler V) (YA n)
          (pureDeviceState (φ i) (hφ i))).map Prod.fst).toOuterMeasure E).toReal -
        (((ProbOracleComp.runWith (closedHandler V) (YB n)
          (pureDeviceState (φ i) (hφ i))).map Prod.fst).toOuterMeasure E).toReal) ^ 2 :=
        Finset.sum_le_sum fun n _ => by
          simpa only [smul_eq_mul] using (Even.convexOn_pow (𝕜 := ℝ) even_two).map_sum_le
            (t := Finset.univ) (fun i _ => hp0 i) hp1 (fun i _ => Set.mem_univ _)
    _ = ∑ i, (p i).toReal * ∑ n,
        ((((ProbOracleComp.runWith (closedHandler V) (YA n)
          (pureDeviceState (φ i) (hφ i))).map Prod.fst).toOuterMeasure E).toReal -
        (((ProbOracleComp.runWith (closedHandler V) (YB n)
          (pureDeviceState (φ i) (hφ i))).map Prod.fst).toOuterMeasure E).toReal) ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ i, (p i).toReal * (q * c) ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (h.sum_sq_le_pure E (φ i) (hφ i)) (hp0 i)
    _ = (q * c) ^ 2 := by rw [← Finset.sum_mul, hp1, one_mul]

/-- **The mean gap over the nonce.** Under `GatesDifferUntil Ref c q YA YB` with `0 ≤ c`, from
every initial state, the probabilities of every event `E` differ on average over `n : N` by at most
`q c / √|N|`, by Cauchy–Schwarz from `GatesDifferUntil.sum_sq_le`. -/
theorem GatesDifferUntil.abs_mean_le [Nonempty N] {c : ℝ} {q : ℕ}
    {YA YB : N → ProbOracleComp (ClosedPorts V) α} (h : GatesDifferUntil Ref c q YA YB)
    (hc : 0 ≤ c) (E : Set α) (s : DeviceState (Wires.card V) Ref Unit) :
    |(∑ n, (((ProbOracleComp.runWith (closedHandler V) (YA n) s).map Prod.fst).toOuterMeasure
        E).toReal -
      ∑ n, (((ProbOracleComp.runWith (closedHandler V) (YB n) s).map Prod.fst).toOuterMeasure
        E).toReal) / Fintype.card N| ≤ q * c / √(Fintype.card N) := by
  rw [← Finset.sum_sub_distrib]
  exact abs_sum_div_card_le (h.sum_sq_le E s) (by positivity)

end Cslib.Crypto.Protocols.UC.Quantum
