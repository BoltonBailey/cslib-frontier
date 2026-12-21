/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Clifford
import CslibFrontier.Computability.PCP.TwoProverGame.RotationStrategy
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Data.ZMod.Neighbors
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# General XOR games, Tsirelson's vector characterization, and the Odd-Cycle game

In a binary nonlocal game (`TwoProverGame X Y Bool Bool`), Alice and Bob each answer one bit; it is
an **XOR game** (`Cslib.PCP.TwoProverGame.IsXORGame`, `Cslib.PCP.TwoProverGame.xorGame`) when the
referee's verdict depends only on `a ^^ b`
([Cleve, Høyer, Toner, Watrous, §5][CleveHoyerTonerWatrous2004], `arXiv:quant-ph/0404076v2`).

This module formalizes:

1. **Tsirelson's vector correspondence** (`Cslib.PCP.tsirelson_vectors_of_observables`,
   `Cslib.PCP.tsirelson_observables_of_vectors`, `Cslib.PCP.tsirelson_iff`,
   [Cirel'son][Cirelson1980];
   [Cleve, Høyer, Toner, Watrous, §5.3, Theorem 4][CleveHoyerTonerWatrous2004]):
   a table `c : S → T → ℝ` arises as `⟨ψ| A_s ⊗ B_t |ψ⟩` for a unit vector `ψ ∈ ℂⁿ ⊗ ℂⁿ` and
   `±1` observables `A_s, B_t` if and only if it arises as real unit-vector inner products
   `⟪u_s, v_t⟫` in `ℝᵐ`, with the quantitative bounds `m = 2n²` and `n = 2^⌈m / 2⌉`
   (`⌈m / 2⌉ = (m + 1) / 2`), plus the general POVM bridge
   `Cslib.PCP.QuantumStrategy.exists_unit_vectors_correlation`.
2. **Exact vector characterization and entanglement bound for XOR games**
   (`Cslib.PCP.TwoProverGame.value_sub_trivialWinProb`,
   `Cslib.PCP.TwoProverGame.exists_max_unit_vectors_xorGame`,
   `Cslib.PCP.TwoProverGame.quantumValue_sub_trivialWinProb`,
   `Cslib.PCP.TwoProverGame.exists_maxEntangled_optimal_strategy`,
   [Cleve, Høyer, Toner, Watrous, §5.3–5.4, Proposition 5 &
   Theorem 10][CleveHoyerTonerWatrous2004]):
   `ω_q(G) - τ(G)` equals half the maximum of `∑_{x,y} π(x,y) (V(0|x,y) - V(1|x,y)) ⟪u_x, v_y⟫`
   over real unit vectors in `ℝ^m` for `m = min(|X|, |Y|)`, and every XOR game on nonempty finite
   question sets attains `quantumValue` using `⌈min(|X|, |Y|) / 2⌉` shared EPR pairs.
3. **The Odd-Cycle XOR game** (`Cslib.PCP.TwoProverGame.oddCycleGame`,
   `Cslib.PCP.TwoProverGame.value_oddCycleGame`,
   `Cslib.PCP.TwoProverGame.quantumWinProb_oddCycleGame_oddCycleStrategy`,
   `Cslib.PCP.TwoProverGame.value_oddCycleGame_lt_quantumValue`,
   [Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]): on an odd cycle of length
   `n ≥ 3`, the classical value is `1 - 1 / (2n)`, whereas the Braunstein–Caves EPR rotation
   strategy wins with probability `cos²(π / (4n)) > 1 - 1 / (2n)`.

## References

* [B. S. Cirel'son, *Quantum generalizations of Bell's inequality*][Cirelson1980]
* [R. Cleve, P. Høyer, B. Toner, J. Watrous, *Consequences and limits of nonlocal
  strategies*][CleveHoyerTonerWatrous2004]
-/

public section

namespace Cslib.PCP

open Matrix Quantum Finset Real
open Cslib.BitString (signVal)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open Cslib.ForMathlib.ZMod (add_one_ne_self)
open scoped Kronecker ComplexOrder

/-! ### Realification of complex `L²` vectors and contraction dilation -/

/-- Split a complex Euclidean vector `w ∈ ℂ^α` into real and imaginary coordinates in
`ℝ^(α × Bool)`. -/
private noncomputable def complexToRealLp {α : Type*} (w : EuclideanSpace ℂ α) :
    EuclideanSpace ℝ (α × Bool) :=
  WithLp.toLp 2 fun ib => bif ib.2 then (w.ofLp ib.1).im else (w.ofLp ib.1).re

private theorem inner_complexToRealLp {α : Type*} [Fintype α]
    (w₁ w₂ : EuclideanSpace ℂ α) :
    inner ℝ (complexToRealLp w₁) (complexToRealLp w₂) = (inner ℂ w₁ w₂).re := by
  simp only [PiLp.inner_apply, Complex.re_sum, Fintype.sum_prod_type, Fintype.sum_bool,
    complexToRealLp, Bool.cond_true, Bool.cond_false,
    RCLike.inner_apply, conj_trivial, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem norm_complexToRealLp {α : Type*} [Fintype α] (w : EuclideanSpace ℂ α) :
    ‖complexToRealLp w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_complexToRealLp]
  simp [sq]

/-! ### Tsirelson's vector correspondence (CHTW §5.3, Theorem 4) -/

private theorem inner_kronecker_one_one_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (ψ : ι × κ → ℂ) :
    inner ℂ (WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ) : EuclideanSpace ℂ (ι × κ))
        (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ B) *ᵥ ψ) : EuclideanSpace ℂ (ι × κ)) =
      star ψ ⬝ᵥ ((A ⊗ₖ B) *ᵥ ψ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker, hA.eq,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Tsirelson's correspondence, `(1) ⇒ (2)`** ([Cirel'son][Cirelson1980];
[Cleve, Høyer, Toner, Watrous, §5.3, Theorem 4][CleveHoyerTonerWatrous2004]): `±1` observables
`A_s, B_t` on `ℂ^ι` and a unit state `ψ ∈ ℂ^(ι × ι)` yield real unit vectors in
`ℝ^(2 |ι|²)` with `⟨ψ| A_s ⊗ B_t |ψ⟩ = ⟪u_s, v_t⟫`. -/
theorem tsirelson_vectors_of_observables {S T ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ (ι × ι)) (hψ : ‖ψ‖ = 1)
    (A : S → Matrix ι ι ℂ) (B : T → Matrix ι ι ℂ)
    (hA_herm : ∀ s, (A s).IsHermitian) (hA_sq : ∀ s, A s * A s = 1)
    (hB_herm : ∀ t, (B t).IsHermitian) (hB_sq : ∀ t, B t * B t = 1) :
    0 < 2 * Fintype.card ι ^ 2 ∧
      ∃ (u : S → EuclideanSpace ℝ (Fin (2 * Fintype.card ι ^ 2)))
        (v : T → EuclideanSpace ℝ (Fin (2 * Fintype.card ι ^ 2))),
        (∀ s, ‖u s‖ = 1) ∧ (∀ t, ‖v t‖ = 1) ∧
        ∀ s t, star ψ.ofLp ⬝ᵥ (((A s) ⊗ₖ (B t)) *ᵥ ψ.ofLp) = (inner ℝ (u s) (v t) : ℂ) := by
  have hcard_pos : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp fun _ => by simp [EuclideanSpace.norm_eq] at hψ)
  let γ (s : S) : EuclideanSpace ℂ (ι × ι) :=
    WithLp.toLp 2 (((A s) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ ψ.ofLp)
  let δ (t : T) : EuclideanSpace ℂ (ι × ι) :=
    WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ (B t)) *ᵥ ψ.ofLp)
  have hγ_norm (s : S) : ‖γ s‖ = 1 :=
    (Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self (by
      rw [conjTranspose_kronecker, (hA_herm s).eq, conjTranspose_one, ← mul_kronecker_mul,
        hA_sq s, Matrix.mul_one, one_kronecker_one]) ψ).trans hψ
  have hδ_norm (t : T) : ‖δ t‖ = 1 :=
    (Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self (by
      rw [conjTranspose_kronecker, conjTranspose_one, (hB_herm t).eq, ← mul_kronecker_mul,
        Matrix.mul_one, hB_sq t, one_kronecker_one]) ψ).trans hψ
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Fintype.equivFinOfCardEq (by
        simp only [Fintype.card_prod, Fintype.card_bool]
        ring) :
      ((ι × ι) × Bool) ≃ Fin (2 * Fintype.card ι ^ 2))
  refine ⟨by positivity, fun s => E (complexToRealLp (γ s)), fun t => E (complexToRealLp (δ t)),
    fun s => (E.norm_map _).trans ((norm_complexToRealLp _).trans (hγ_norm s)),
    fun t => (E.norm_map _).trans ((norm_complexToRealLp _).trans (hδ_norm t)), fun s t => ?_⟩
  rw [E.inner_map_map, inner_complexToRealLp, inner_kronecker_one_one_kronecker (hA_herm s) ψ.ofLp]
  exact Complex.ext rfl <| by
    rw [Complex.ofReal_im, Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp
      (by rw [IsHermitian, conjTranspose_kronecker, (hA_herm s).eq, (hB_herm t).eq])]

namespace QuantumStrategy

private theorem norm_pad_unit {α : Type*} [Fintype α] (v : EuclideanSpace ℝ α) (hv : ‖v‖ ≤ 1)
    (slot : Bool) :
    ‖(WithLp.toLp 2 (Sum.elim v.ofLp fun b : Bool =>
        if b = slot then Real.sqrt (1 - ‖v‖ ^ 2) else 0) : EuclideanSpace ℝ (α ⊕ Bool))‖ = 1 := by
  have hle1 : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    Fintype.sum_bool]
  simp only [Sum.elim_inl, Sum.elim_inr, ← EuclideanSpace.norm_sq_eq]
  cases slot <;> simp [Real.sq_sqrt hle1]

/-- Every quantum strategy with binary answers—even with non-projective POVMs and unequal local
dimensions—has its correlation table realized by real unit vectors. -/
theorem exists_unit_vectors_correlation {S T ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (strat : QuantumStrategy S T Bool Bool ι κ) :
    ∃ (M : ℕ) (_ : 0 < M) (u : S → EuclideanSpace ℝ (Fin M)) (v : T → EuclideanSpace ℝ (Fin M)),
      (∀ s, ‖u s‖ = 1) ∧ (∀ t, ‖v t‖ = 1) ∧
      ∀ s t, inner ℝ (u s) (v t) = strat.correlation s t := by
  let ψ := strat.state
  let γ (s : S) : EuclideanSpace ℂ (ι × κ) :=
    WithLp.toLp 2 (((strat.alice s).observable ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp)
  let δ (t : T) : EuclideanSpace ℂ (ι × κ) :=
    WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ (strat.bob t).observable) *ᵥ ψ.ofLp)
  have hγ_le (s : S) : ‖γ s‖ ≤ 1 :=
    (Matrix.norm_toLp_mulVec_le_of_posSemidef (by
      rw [conjTranspose_kronecker, (POVM.isHermitian_observable _).eq, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.mul_one, ← one_kronecker_one, ← sub_kronecker]
      exact (POVM.posSemidef_one_sub_observable_mul_self _).kronecker Matrix.PosSemidef.one)
      ψ).trans_eq strat.norm_state
  have hδ_le (t : T) : ‖δ t‖ ≤ 1 :=
    (Matrix.norm_toLp_mulVec_le_of_posSemidef (by
      rw [conjTranspose_kronecker, conjTranspose_one, (POVM.isHermitian_observable _).eq,
        ← mul_kronecker_mul, Matrix.mul_one, ← one_kronecker_one, ← kronecker_sub]
      exact Matrix.PosSemidef.one.kronecker (POVM.posSemidef_one_sub_observable_mul_self _))
      ψ).trans_eq strat.norm_state
  let Pad := ((ι × κ) × Bool) ⊕ Bool
  let pad (slot : Bool) (w : EuclideanSpace ℝ ((ι × κ) × Bool)) : EuclideanSpace ℝ Pad :=
    WithLp.toLp 2 (Sum.elim w.ofLp fun b => if b = slot then Real.sqrt (1 - ‖w‖ ^ 2) else 0)
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin Pad)
  refine ⟨Fintype.card Pad, Fintype.card_pos_iff.mpr ⟨Sum.inr false⟩,
    fun s => E (pad false (complexToRealLp (γ s))),
    fun t => E (pad true (complexToRealLp (δ t))),
    fun s =>
      (E.norm_map _).trans (norm_pad_unit _ ((norm_complexToRealLp _).trans_le (hγ_le s)) false),
    fun t =>
      (E.norm_map _).trans (norm_pad_unit _ ((norm_complexToRealLp _).trans_le (hδ_le t)) true),
    fun s t => ?_⟩
  rw [E.inner_map_map, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [pad, Sum.elim_inl, Sum.elim_inr, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
    inner_zero_left, inner_zero_right, add_zero, ← PiLp.inner_apply, inner_complexToRealLp, γ, δ,
    inner_kronecker_one_one_kronecker (POVM.isHermitian_observable (strat.alice s)) ψ.ofLp]
  rfl

/-- Synthesize a projective quantum strategy on `⌈m / 2⌉` shared EPR pairs whose correlations equal
the real inner products `⟪u s, v t⟫`. -/
@[expose] noncomputable def ofUnitVectors {S T : Type*} {m : ℕ}
    (u : S → EuclideanSpace ℝ (Fin m)) (hu : ∀ s, ‖u s‖ = 1)
    (v : T → EuclideanSpace ℝ (Fin m)) (hv : ∀ t, ‖v t‖ = 1) :
    QuantumStrategy S T Bool Bool (Fin ((m + 1) / 2) → Bool) (Fin ((m + 1) / 2) → Bool) where
  state := maxEntangled (Fin ((m + 1) / 2) → Bool)
  norm_state := norm_maxEntangled
  alice s := POVM.ofObservable (cliffordObservable (u s))
    (isHermitian_cliffordObservable (u s)) (cliffordObservable_mul_self (hu s))
  bob t := POVM.ofObservable (cliffordObservable (v t))ᵀ
    (isHermitian_transpose_cliffordObservable (v t)) (transpose_cliffordObservable_mul_self (hv t))

theorem correlation_ofUnitVectors {S T : Type*} {m : ℕ}
    (u : S → EuclideanSpace ℝ (Fin m)) (hu : ∀ s, ‖u s‖ = 1)
    (v : T → EuclideanSpace ℝ (Fin m)) (hv : ∀ t, ‖v t‖ = 1) (s : S) (t : T) :
    (ofUnitVectors u hu v hv).correlation s t = inner ℝ (u s) (v t) := by
  unfold correlation ofUnitVectors
  rw [POVM.observable_ofObservable, POVM.observable_ofObservable,
    star_maxEntangled_cliffordObservable (u s) (v t), Complex.ofReal_re]

end QuantumStrategy

/-- **Tsirelson's correspondence, `(2) ⇒ (1)`** ([Cirel'son][Cirelson1980];
[Cleve, Høyer, Toner, Watrous, §5.3, Theorem 4][CleveHoyerTonerWatrous2004]): real unit vectors in
`ℝ^m` yield `±1` observables in dimension `n = 2^⌈m / 2⌉` (`⌈m / 2⌉ = (m + 1) / 2`) and a
maximally entangled unit state realizing all inner products `⟪u_s, v_t⟫`. -/
theorem tsirelson_observables_of_vectors {S T : Type*} {m : ℕ}
    (u : S → EuclideanSpace ℝ (Fin m)) (hu : ∀ s, ‖u s‖ = 1)
    (v : T → EuclideanSpace ℝ (Fin m)) (hv : ∀ t, ‖v t‖ = 1) :
    let n := 2 ^ ((m + 1) / 2)
    0 < n ∧
      ∃ (ψ : EuclideanSpace ℂ (Fin n × Fin n))
        (A : S → Matrix (Fin n) (Fin n) ℂ) (B : T → Matrix (Fin n) (Fin n) ℂ),
        ‖ψ‖ = 1 ∧
        (∀ s, (A s).IsHermitian ∧ A s * A s = 1) ∧
        (∀ t, (B t).IsHermitian ∧ B t * B t = 1) ∧
        ∀ s t, star ψ.ofLp ⬝ᵥ (((A s) ⊗ₖ (B t)) *ᵥ ψ.ofLp) = (inner ℝ (u s) (v t) : ℂ) := by
  intro n
  let ι := Fin ((m + 1) / 2) → Bool
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq (by simp [ι, n])
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (e.prodCongr e)
  let ψ : EuclideanSpace ℂ (Fin n × Fin n) := E (maxEntangled ι)
  let A (s : S) : Matrix (Fin n) (Fin n) ℂ := submatrix (cliffordObservable (u s)) e.symm e.symm
  let B (t : T) : Matrix (Fin n) (Fin n) ℂ := submatrix (cliffordObservable (v t))ᵀ e.symm e.symm
  refine ⟨by positivity, ψ, A, B, (E.norm_map _).trans norm_maxEntangled,
    fun s => ⟨by rw [IsHermitian, conjTranspose_submatrix, (isHermitian_cliffordObservable _).eq],
      by simp only [A, submatrix_mul_equiv, cliffordObservable_mul_self (hu s),
        submatrix_one_equiv]⟩,
    fun t => ⟨by rw [IsHermitian, conjTranspose_submatrix,
        (isHermitian_transpose_cliffordObservable _).eq],
      by simp only [B, submatrix_mul_equiv, transpose_cliffordObservable_mul_self (hv t),
        submatrix_one_equiv]⟩,
    fun s t => ?_⟩
  exact (star_dotProduct_submatrix_mulVec (e.prodCongr e)
    ((cliffordObservable (u s)) ⊗ₖ (cliffordObservable (v t))ᵀ) (maxEntangled ι).ofLp).trans
    (star_maxEntangled_cliffordObservable (u s) (v t))

/-- **Tsirelson's theorem** ([Cirel'son][Cirelson1980];
[Cleve, Høyer, Toner, Watrous, §5.3, Theorem 4][CleveHoyerTonerWatrous2004]): `c : S → T → ℝ` is
realized by `±1` observables on `ℂⁿ ⊗ ℂⁿ` if and only if it is realized by unit vectors in
`ℝᵐ`. -/
theorem tsirelson_iff {S T : Type*} (c : S → T → ℝ) :
    (∃ (n : ℕ) (_ : 0 < n) (ψ : EuclideanSpace ℂ (Fin n × Fin n))
        (A : S → Matrix (Fin n) (Fin n) ℂ) (B : T → Matrix (Fin n) (Fin n) ℂ),
        ‖ψ‖ = 1 ∧
        (∀ s, (A s).IsHermitian ∧ A s * A s = 1) ∧
        (∀ t, (B t).IsHermitian ∧ B t * B t = 1) ∧
        ∀ s t, star ψ.ofLp ⬝ᵥ (((A s) ⊗ₖ (B t)) *ᵥ ψ.ofLp) = (c s t : ℂ)) ↔
      (∃ (m : ℕ) (_ : 0 < m) (u : S → EuclideanSpace ℝ (Fin m))
        (v : T → EuclideanSpace ℝ (Fin m)),
        (∀ s, ‖u s‖ = 1) ∧ (∀ t, ‖v t‖ = 1) ∧ ∀ s t, inner ℝ (u s) (v t) = c s t) := by
  refine ⟨fun ⟨n, _, ψ, A, B, hψ, hA, hB, hc⟩ => ?_, fun ⟨m, _, u, v, hu, hv, huv⟩ => ?_⟩
  · obtain ⟨hm, u, v, hu, hv, huv⟩ := tsirelson_vectors_of_observables ψ hψ A B
      (fun s => (hA s).1) (fun s => (hA s).2) (fun t => (hB t).1) (fun t => (hB t).2)
    exact ⟨_, hm, u, v, hu, hv, fun s t =>
      Complex.ofReal_injective ((huv s t).symm.trans (hc s t))⟩
  · obtain ⟨hn, ψ, A, B, hψ, hA, hB, hobs⟩ := tsirelson_observables_of_vectors u hu v hv
    exact ⟨_, hn, ψ, A, B, hψ, hA, hB, fun s t => (hobs s t).trans (congrArg _ (huv s t))⟩

/-! ### Subspace projection dimension reduction to `min(|S|, |T|)` -/

private theorem exists_unit_vectors_dim_le_right {S T : Type*} [Fintype S] [Fintype T]
    {m M : ℕ} (hm_pos : 0 < m) (hTm : Fintype.card T ≤ m)
    (W : S → T → ℝ)
    (u : S → EuclideanSpace ℝ (Fin M)) (hu : ∀ s, ‖u s‖ = 1)
    (v : T → EuclideanSpace ℝ (Fin M)) (hv : ∀ t, ‖v t‖ = 1) :
    ∃ (u' : S → EuclideanSpace ℝ (Fin m)) (v' : T → EuclideanSpace ℝ (Fin m)),
      (∀ s, ‖u' s‖ = 1) ∧ (∀ t, ‖v' t‖ = 1) ∧
      ∑ s : S, ∑ t : T, W s t * inner ℝ (u s) (v t) ≤
        ∑ s : S, ∑ t : T, W s t * inner ℝ (u' s) (v' t) := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin M)) := Submodule.span ℝ (Set.range v)
  let r := Module.finrank ℝ K
  have hr : r ≤ m :=
    (finrank_span_le_card (R := ℝ) (Set.range v)).trans
      (Set.toFinset_range v ▸ Finset.card_image_le.trans hTm)
  let e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) := (stdOrthonormalBasis ℝ K).repr
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr)) : Fin r ⊕ Fin (m - r) ≃ Fin m)
  let pad (z : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin m) :=
    E (WithLp.toLp 2 (Sum.elim z.ofLp 0))
  have hpad_inner (z₁ z₂) : inner ℝ (pad z₁) (pad z₂) = inner ℝ z₁ z₂ := by
    rw [E.inner_map_map, PiLp.inner_apply, Fintype.sum_sum_type]
    simp [PiLp.inner_apply]
  let proj (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin m) :=
    pad (e (K.orthogonalProjectionOnto x))
  have hproj_norm_le (x : EuclideanSpace ℝ (Fin M)) : ‖proj x‖ ≤ ‖x‖ := by
    have hpad_norm : ‖proj x‖ = ‖K.orthogonalProjectionOnto x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, hpad_inner,
        real_inner_self_eq_norm_sq, e.norm_map]
    exact hpad_norm.trans_le (K.norm_orthogonalProjectionOnto_apply_le x)
  have hproj_v (x : EuclideanSpace ℝ (Fin M)) (t : T) :
      inner ℝ (proj x) (proj (v t)) = inner ℝ x (v t) := by
    have hvt : v t ∈ K := Submodule.subset_span ⟨t, rfl⟩
    rw [hpad_inner, e.inner_map_map, K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v t, hvt⟩]
    exact K.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨v t, hvt⟩ x
  let v' (t : T) : EuclideanSpace ℝ (Fin m) := proj (v t)
  have hv' (t : T) : ‖v' t‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hproj_v (v t) t,
      real_inner_self_eq_norm_sq, hv t]
  let w (s : S) : EuclideanSpace ℝ (Fin m) := ∑ t : T, W s t • v' t
  let u' (s : S) : EuclideanSpace ℝ (Fin m) :=
    if w s = 0 then EuclideanSpace.single ⟨0, hm_pos⟩ 1 else ‖w s‖⁻¹ • w s
  have hu' (s : S) : ‖u' s‖ = 1 := by
    dsimp only [u']
    split_ifs with hws
    · simp
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hws)]
  refine ⟨u', v', hu', hv', Finset.sum_le_sum fun s _ => ?_⟩
  simp_rw [← hproj_v (u s), ← inner_smul_right, ← inner_sum]
  change inner ℝ (proj (u s)) (w s) ≤ inner ℝ (u' s) (w s)
  dsimp only [u']
  split_ifs with hws
  · simp [hws]
  · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hws), one_mul]
    exact (real_inner_le_norm _ _).trans <|
      mul_le_of_le_one_left (norm_nonneg _) ((hproj_norm_le (u s)).trans_eq (hu s))

private theorem exists_unit_vectors_dim_min {S T : Type*} [Fintype S] [Nonempty S]
    [Fintype T] [Nonempty T] {M : ℕ} (W : S → T → ℝ)
    (u : S → EuclideanSpace ℝ (Fin M)) (hu : ∀ s, ‖u s‖ = 1)
    (v : T → EuclideanSpace ℝ (Fin M)) (hv : ∀ t, ‖v t‖ = 1) :
    let m := min (Fintype.card S) (Fintype.card T)
    ∃ (u' : S → EuclideanSpace ℝ (Fin m)) (v' : T → EuclideanSpace ℝ (Fin m)),
      (∀ s, ‖u' s‖ = 1) ∧ (∀ t, ‖v' t‖ = 1) ∧
      ∑ s : S, ∑ t : T, W s t * inner ℝ (u s) (v t) ≤
        ∑ s : S, ∑ t : T, W s t * inner ℝ (u' s) (v' t) := by
  intro m
  have hm_pos : 0 < m := lt_min Fintype.card_pos Fintype.card_pos
  rcases le_total (Fintype.card T) (Fintype.card S) with hTS | hST
  · exact exists_unit_vectors_dim_le_right hm_pos (le_min hTS le_rfl) W u hu v hv
  · obtain ⟨v', u', hv', hu', hle⟩ :=
      exists_unit_vectors_dim_le_right hm_pos (le_min le_rfl hST) (fun t s => W s t) v hv u hu
    refine ⟨u', v', hu', hv', ?_⟩
    exact ((show (∑ s, ∑ t, W s t * inner ℝ (u s) (v t)) = ∑ t, ∑ s, W s t * inner ℝ (v t) (u s) by
      sum_ring [real_inner_comm]) ▸ hle).trans_eq (by sum_ring [real_inner_comm])

/-! ### General XOR games, Proposition 5, and Theorem 10 (CHTW §5.3–5.4) -/

namespace TwoProverGame

section XOR

variable {X Y : Type*}

/-- A binary game is an **XOR game** when its acceptance predicate depends only on `a ^^ b`
([Cleve, Høyer, Toner, Watrous, §5][CleveHoyerTonerWatrous2004]). -/
@[expose] def IsXORGame (G : TwoProverGame X Y Bool Bool) : Prop :=
  ∀ x y a b, G.accepts x y a b ↔ G.accepts x y (a ^^ b) false

/-- The canonical **XOR game** with question distribution `μ` and target parity `f x y`, accepted
when `(a ^^ b) = f x y`. -/
@[expose] noncomputable def xorGame (μ : PMF (X × Y)) (f : X → Y → Bool) :
    TwoProverGame X Y Bool Bool where
  questions := μ
  accepts x y a b := (a ^^ b) = f x y

instance (μ : PMF (X × Y)) (f : X → Y → Bool) (x : X) (y : Y) (a b : Bool) :
    Decidable ((xorGame μ f).accepts x y a b) :=
  inferInstanceAs (Decidable ((a ^^ b) = f x y))

theorem isXORGame_xorGame (μ : PMF (X × Y)) (f : X → Y → Bool) :
    (xorGame μ f).IsXORGame := by
  intro x y a b
  simp [xorGame]

/-- `chsh` is the uniform `xorGame` for `x && y`. -/
theorem chsh_eq_xorGame :
    chsh = xorGame (uniformOfFintype (Bool × Bool)) (fun x y => x && y) :=
  rfl

/-- The **trivial random winning probability** `τ(G)` when Alice and Bob ignore their questions and
output independent uniform bits
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]). -/
noncomputable def trivialWinProb (G : TwoProverGame X Y Bool Bool) : ℝ :=
  G.answersWinProb (fun _ _ => uniformOfFintype (Bool × Bool))

theorem trivialWinProb_eq (G : TwoProverGame X Y Bool Bool) :
    G.trivialWinProb = G.answersWinProb (fun _ _ => uniformOfFintype (Bool × Bool)) := by
  rfl

/-- The XOR bias coefficient `V(0 | x, y) - V(1 | x, y)` in `{ -1, 0, 1 }`. -/
@[expose]
def xorCoeff (G : TwoProverGame X Y Bool Bool) [∀ x y a b, Decidable (G.accepts x y a b)]
    (x : X) (y : Y) : ℝ :=
  (if G.accepts x y false false then 1 else 0) - (if G.accepts x y true false then 1 else 0)

@[simp] theorem xorCoeff_xorGame (μ : PMF (X × Y)) (f : X → Y → Bool) (x : X) (y : Y) :
    (xorGame μ f).xorCoeff x y = signVal (f x y) := by
  cases h : f x y <;> simp [xorCoeff, xorGame, signVal, h]

section FiniteQuestions

variable [Fintype X] [Fintype Y]

/-- Explicit sum formula for `τ(G)` on an XOR game, matching
`τ(G) = ½ ∑_{c ∈ {0,1}} ∑_{x,y} π(x,y) V(c | x,y)`
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]). -/
theorem trivialWinProb_eq_sum {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsXORGame) :
    G.trivialWinProb = (1 / 2 : ℝ) * ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal *
      ((if G.accepts x y false false then (1 : ℝ) else 0) +
        (if G.accepts x y true false then 1 else 0)) := by
  have hunif (p : Bool × Bool) : ((uniformOfFintype (Bool × Bool)) p).toReal = 1 / 4 := by
    rw [uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool]
    norm_num
  have h01 (x : X) (y : Y) : G.accepts x y false true = G.accepts x y true false :=
    propext (hG x y false true)
  have h11 (x : X) (y : Y) : G.accepts x y true true = G.accepts x y false false :=
    propext (hG x y true true)
  have hite (p : Prop) [Decidable p] :
      (if p then (1 / 4 : ℝ) else 0) = (1 / 4 : ℝ) * if p then 1 else 0 := by split_ifs <;> ring
  sum_ring [trivialWinProb, answersWinProb_eq_sum, Fintype.sum_bool, hunif, h01, h11, hite]

end FiniteQuestions

@[simp] theorem trivialWinProb_xorGame [Finite X] [Finite Y] (μ : PMF (X × Y))
    (f : X → Y → Bool) :
    (xorGame μ f).trivialWinProb = 1 / 2 := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [trivialWinProb_eq_sum (isXORGame_xorGame μ f)]
  simp_rw [show ∀ x y, ((if (xorGame μ f).accepts x y false false then (1 : ℝ) else 0) +
      (if (xorGame μ f).accepts x y true false then 1 else 0)) = 1 from
    fun x y => by cases h : f x y <;> simp [xorGame, h], mul_one]
  rw [show (∑ x : X, ∑ y : Y, ((xorGame μ f).questions (x, y)).toReal) = 1 by
    simpa only [xorGame, Fintype.sum_prod_type] using Cslib.Probability.PMF.sum_toReal μ, mul_one]

section FiniteQuestions2

variable [Fintype X] [Fintype Y]

/-- Quantum advantage over the trivial random strategy in terms of `S.correlation`
([Cleve, Høyer, Toner, Watrous, proof of Proposition 5][CleveHoyerTonerWatrous2004]). -/
theorem quantumWinProb_sub_trivialWinProb {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsXORGame)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y Bool Bool ι κ) :
    G.quantumWinProb S - G.trivialWinProb =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : Y,
        (G.questions (x, y)).toReal * G.xorCoeff x y * S.correlation x y := by
  rw [quantumWinProb_eq_sum, trivialWinProb_eq_sum hG, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsum_p := S.sum_prob x y
  have hcorr := S.correlation_eq x y
  have h01 : G.accepts x y false true = G.accepts x y true false := propext (hG x y false true)
  have h11 : G.accepts x y true true = G.accepts x y false false := propext (hG x y true true)
  simp only [Fintype.sum_bool, ← QuantumStrategy.prob_eq, xorCoeff, h01, h11] at hsum_p ⊢
  by_cases hf : G.accepts x y false false <;> by_cases ht : G.accepts x y true false <;>
    simp only [hf, ht, ↓reduceIte] <;>
    grind

/-- Deterministic advantage over `τ(G)` as a `±1` sign bilinear form. -/
theorem winProb_sub_trivialWinProb {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsXORGame)
    (ha : X → Bool) (hb : Y → Bool) :
    G.winProb ha hb - G.trivialWinProb =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : Y,
        (G.questions (x, y)).toReal * G.xorCoeff x y * (signVal (ha x) * signVal (hb y)) := by
  rw [← G.quantumWinProb_ofDeterministic ha hb, quantumWinProb_sub_trivialWinProb hG]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg _ ?_
  rw [QuantumStrategy.correlation_eq]
  simp only [QuantumStrategy.prob_eq, QuantumStrategy.ofDeterministic, POVM.const]
  cases ha x <;> cases hb y <;> simp [signVal]

/-- **Classical bias characterization of XOR games**
([Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]):
`ω_c(G) - τ(G) = ½ max_{a,b : {±1}} ∑_{x,y} π(x,y) xorCoeff(x,y) a(x) b(y)`. -/
theorem value_sub_trivialWinProb {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsXORGame) :
    G.value - G.trivialWinProb =
      (1 / 2 : ℝ) * ⨆ (ha : X → Bool) (hb : Y → Bool),
        ∑ x : X, ∑ y : Y,
          (G.questions (x, y)).toReal * G.xorCoeff x y * (signVal (ha x) * signVal (hb y)) := by
  let B (ha : X → Bool) (hb : Y → Bool) : ℝ :=
    ∑ x : X, ∑ y : Y,
      (G.questions (x, y)).toReal * G.xorCoeff x y * (signVal (ha x) * signVal (hb y))
  obtain ⟨ha₀, hb₀, hmax⟩ := G.exists_winProb_eq_value
  apply le_antisymm
  · rw [← hmax, winProb_sub_trivialWinProb hG ha₀ hb₀]
    gcongr
    exact (le_ciSup (Set.finite_range (B ha₀)).bddAbove hb₀).trans
      (le_ciSup (Set.finite_range fun ha => ⨆ hb, B ha hb).bddAbove ha₀)
  · have hle : (⨆ ha, ⨆ hb, B ha hb) ≤ 2 * (G.value - G.trivialWinProb) :=
      ciSup_le fun ha => ciSup_le fun hb => by
        linarith [winProb_sub_trivialWinProb hG ha hb, G.winProb_le_value ha hb]
    linarith

/-- **Proposition 5 (attainment form)** of
[Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]: for every XOR game `G` on
nonempty finite question sets and `m = min(|X|, |Y|)`, there exist real unit vectors in `ℝ^m`
maximizing the vector objective across all dimensions and attaining `ω_q(G) - τ(G)`. -/
theorem exists_max_unit_vectors_xorGame
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) :
    let m := min (Fintype.card X) (Fintype.card Y)
    ∃ (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m)),
      (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧
      (∀ {M : ℕ} (u' : X → EuclideanSpace ℝ (Fin M)) (v' : Y → EuclideanSpace ℝ (Fin M)),
        (∀ x, ‖u' x‖ = 1) → (∀ y, ‖v' y‖ = 1) →
        ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u' x) (v' y) ≤
          ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u x) (v y)) ∧
      G.quantumValue - G.trivialWinProb =
        (1 / 2 : ℝ) * ∑ x : X, ∑ y : Y,
          (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u x) (v y) := by
  intro m
  obtain ⟨⟨x₀, y₀⟩, _⟩ := G.questions.support_nonempty
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  have hm_pos : 0 < m := lt_min Fintype.card_pos Fintype.card_pos
  let W (x : X) (y : Y) : ℝ := (G.questions (x, y)).toReal * G.xorCoeff x y
  let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1
  have : Nonempty Sph :=
    ⟨⟨EuclideanSpace.single ⟨0, hm_pos⟩ 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩⟩
  have : CompactSpace Sph := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F (uv : (X → Sph) × (Y → Sph)) : ℝ :=
    ∑ x : X, ∑ y : Y, W x y * inner ℝ (uv.1 x : EuclideanSpace ℝ (Fin m)) (uv.2 y)
  obtain ⟨⟨u₀, v₀⟩, _, hmax_dom⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (by fun_prop : Continuous F).continuousOn
  let u (x : X) : EuclideanSpace ℝ (Fin m) := (u₀ x).val
  let v (y : Y) : EuclideanSpace ℝ (Fin m) := (v₀ y).val
  have hu (x : X) : ‖u x‖ = 1 := mem_sphere_zero_iff_norm.mp (u₀ x).property
  have hv (y : Y) : ‖v y‖ = 1 := mem_sphere_zero_iff_norm.mp (v₀ y).property
  have hmax_all : ∀ {M : ℕ} (u' : X → EuclideanSpace ℝ (Fin M)) (v' : Y → EuclideanSpace ℝ (Fin M)),
      (∀ x, ‖u' x‖ = 1) → (∀ y, ‖v' y‖ = 1) →
      ∑ x : X, ∑ y : Y, W x y * inner ℝ (u' x) (v' y) ≤
        ∑ x : X, ∑ y : Y, W x y * inner ℝ (u x) (v y) := fun u' v' hu' hv' => by
    obtain ⟨u'', v'', hu'', hv'', hle⟩ := exists_unit_vectors_dim_min W u' hu' v' hv'
    exact hle.trans (isMaxOn_iff.mp hmax_dom
      (fun x => ⟨u'' x, mem_sphere_zero_iff_norm.mpr (hu'' x)⟩,
        fun y => ⟨v'' y, mem_sphere_zero_iff_norm.mpr (hv'' y)⟩) (Set.mem_univ _))
  refine ⟨u, v, hu, hv, fun u' v' hu' hv' => hmax_all u' v' hu' hv', ?_⟩
  let S_opt := QuantumStrategy.ofUnitVectors u hu v hv
  have hS_opt := quantumWinProb_sub_trivialWinProb hG S_opt
  simp only [S_opt, QuantumStrategy.correlation_ofUnitVectors] at hS_opt
  have hval_le : G.quantumValue ≤ G.quantumWinProb S_opt :=
    G.quantumValue_le (G.quantumWinProb_nonneg S_opt) fun {ι κ} _ _ _ _ S => by
      obtain ⟨M, _, uS, vS, huS, hvS, hcorrS⟩ := S.exists_unit_vectors_correlation
      have hsubS := quantumWinProb_sub_trivialWinProb hG S
      simp_rw [← hcorrS] at hsubS
      linarith [hmax_all uS vS huS hvS]
  linarith [G.quantumWinProb_le_quantumValue S_opt]

/-- **Proposition 5 (supremum / SDP form)** of
[Cleve, Høyer, Toner, Watrous, §5.3][CleveHoyerTonerWatrous2004]: `ω_q(G) - τ(G)` is half the
supremum over real unit vectors in `ℝ^(min(|X|, |Y|))`. -/
theorem quantumValue_sub_trivialWinProb
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) :
    let m := min (Fintype.card X) (Fintype.card Y)
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1
    G.quantumValue - G.trivialWinProb =
      (1 / 2 : ℝ) * ⨆ (u : X → Sph) (v : Y → Sph),
        ∑ x : X, ∑ y : Y,
          (G.questions (x, y)).toReal * G.xorCoeff x y *
            inner ℝ (u x : EuclideanSpace ℝ (Fin m)) (v y) := by
  intro m Sph
  obtain ⟨u₀, v₀, hu₀, hv₀, hmax, hval⟩ := exists_max_unit_vectors_xorGame hG
  rw [hval]
  congr 1
  let uSph : X → Sph := fun x => ⟨u₀ x, mem_sphere_zero_iff_norm.mpr (hu₀ x)⟩
  let vSph : Y → Sph := fun y => ⟨v₀ y, mem_sphere_zero_iff_norm.mpr (hv₀ y)⟩
  have : Nonempty Sph := ⟨uSph G.questions.support_nonempty.choose.1⟩
  have hub (u : X → Sph) (v : Y → Sph) :
      (∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * G.xorCoeff x y *
        inner ℝ (u x : EuclideanSpace ℝ (Fin m)) (v y)) ≤
      ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u₀ x) (v₀ y) :=
    hmax (fun x => (u x).val) (fun y => (v y).val)
      (fun x => mem_sphere_zero_iff_norm.mp (u x).property)
      (fun y => mem_sphere_zero_iff_norm.mp (v y).property)
  exact le_antisymm
    ((le_ciSup ⟨_, Set.forall_mem_range.mpr (hub uSph)⟩ vSph).trans
      (le_ciSup ⟨_, Set.forall_mem_range.mpr fun u => ciSup_le (hub u)⟩ uSph))
    (ciSup_le fun u => ciSup_le (hub u))

/-- **Theorem 10** of [Cleve, Høyer, Toner, Watrous, §5.4][CleveHoyerTonerWatrous2004]: every XOR
game on finite question sets has an optimal quantum strategy sharing a maximally entangled
state on `⌈min(|X|, |Y|) / 2⌉` qubits. -/
theorem exists_maxEntangled_optimal_strategy
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsXORGame) :
    let k := (min (Fintype.card X) (Fintype.card Y) + 1) / 2
    ∃ S : QuantumStrategy X Y Bool Bool (Fin k → Bool) (Fin k → Bool),
      S.state = maxEntangled (Fin k → Bool) ∧ G.quantumWinProb S = G.quantumValue := by
  classical
  intro k
  obtain ⟨u, v, hu, hv, _, hval⟩ := exists_max_unit_vectors_xorGame hG
  refine ⟨QuantumStrategy.ofUnitVectors u hu v hv, rfl, ?_⟩
  have hsub := quantumWinProb_sub_trivialWinProb hG (QuantumStrategy.ofUnitVectors u hu v hv)
  simp only [QuantumStrategy.correlation_ofUnitVectors] at hsub
  linarith

end FiniteQuestions2

end XOR

/-! ### The Odd-Cycle XOR game (CHTW §3.2) -/

section OddCycle

/-- Question distribution of the `n`-vertex Odd-Cycle game: uniform over
`{(s, t) | s = t ∨ s + 1 = t}` in `ZMod n × ZMod n`
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]). -/
noncomputable def oddCycleQuestions (n : ℕ) [NeZero n] : PMF (ZMod n × ZMod n) :=
  (uniformOfFintype (ZMod n × Bool)).map fun sb => bif sb.2 then (sb.1, sb.1 + 1) else (sb.1, sb.1)

theorem oddCycleQuestions_eq (n : ℕ) [NeZero n] :
    oddCycleQuestions n =
      (uniformOfFintype (ZMod n × Bool)).map
        fun sb => bif sb.2 then (sb.1, sb.1 + 1) else (sb.1, sb.1) := by
  rfl

theorem oddCycleQuestions_one_apply_toReal (s t : ZMod 1) :
    (oddCycleQuestions 1 (s, t)).toReal = 1 := by
  simpa [Fintype.sum_subsingleton _ (s, t)] using
    Cslib.Probability.PMF.sum_toReal (oddCycleQuestions 1)

/-- The **Odd-Cycle XOR game** on `ZMod n`
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]): answers must agree when `s = t`
and differ when `s + 1 = t`. -/
@[expose] noncomputable def oddCycleGame (n : ℕ) [NeZero n] :
    TwoProverGame (ZMod n) (ZMod n) Bool Bool :=
  xorGame (oddCycleQuestions n) (fun s t => decide (s + 1 = t))

instance (n : ℕ) [NeZero n] (x y : ZMod n) (a b : Bool) :
    Decidable ((oddCycleGame n).accepts x y a b) :=
  inferInstanceAs (Decidable ((a ^^ b) = decide (x + 1 = y)))

@[simp] theorem oddCycleGame_questions (n : ℕ) [NeZero n] :
    (oddCycleGame n).questions = oddCycleQuestions n := by rfl

theorem isXORGame_oddCycleGame (n : ℕ) [NeZero n] : (oddCycleGame n).IsXORGame :=
  isXORGame_xorGame _ _

@[simp] theorem xorCoeff_oddCycleGame (n : ℕ) [NeZero n] (s t : ZMod n) :
    (oddCycleGame n).xorCoeff s t = signVal (decide (s + 1 = t)) := by
  by_cases h : s + 1 = t <;> simp [xorCoeff, oddCycleGame, xorGame, signVal, h]

theorem oddCycleQuestions_apply_toReal {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (s t : ZMod n) :
    (oddCycleQuestions n (s, t)).toReal =
      if s = t ∨ s + 1 = t then (2 * (n : ℝ))⁻¹ else 0 := by
  rw [oddCycleQuestions, _root_.PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, Prod.mk.injEq, uniformOfFintype_apply,
    Fintype.card_prod, ZMod.card, Fintype.card_bool]
  rw [Finset.sum_eq_single s (fun x _ hxs => by simp [hxs.symm])
    (fun h => absurd (Finset.mem_univ s) h)]
  have hne := add_one_ne_self hn2 s
  rcases eq_or_ne s t with rfl | hst
  · simp [hne.symm, ENNReal.toReal_inv, mul_comm]
  · rcases eq_or_ne (s + 1) t with rfl | hsucc
    · simp [hne, ENNReal.toReal_inv, mul_comm]
    · simp [hst, hsucc, hst.symm, hsucc.symm]

/-- Explicit winning probability of a deterministic strategy `(ha, hb)` on `oddCycleGame n`. -/
theorem winProb_oddCycleGame {n : ℕ} [NeZero n] (ha hb : ZMod n → Bool) :
    (oddCycleGame n).winProb ha hb =
      ∑ sb : ZMod n × Bool,
        if (ha sb.1 ^^ hb (bif sb.2 then sb.1 + 1 else sb.1)) =
            decide (sb.1 + 1 = bif sb.2 then sb.1 + 1 else sb.1)
        then (2 * (n : ℝ))⁻¹ else 0 := by
  rw [TwoProverGame.winProb, oddCycleGame, xorGame, oddCycleQuestions,
    _root_.PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun ⟨s, b⟩ _ => ?_
  cases b <;> simp [uniformOfFintype_apply, ENNReal.toReal_inv, mul_comm]

/-- The alternating parity coloring `s.val % 2 == 1` wins `oddCycleGame n` with probability
`1 - 1 / (2n)` for odd `n ≥ 3`. -/
theorem winProb_oddCycleGame_parity {n : ℕ} [NeZero n] (hn : Odd n) (hn3 : 3 ≤ n) :
    let color (s : ZMod n) : Bool := decide (s.val % 2 = 1)
    (oddCycleGame n).winProb color color = 1 - 1 / (2 * (n : ℝ)) := by
  intro color
  rw [winProb_oddCycleGame, Fintype.sum_prod_type]
  have hfalse (s : ZMod n) : decide (s + 1 = s) = false :=
    decide_eq_false (add_one_ne_self (by omega) s)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, decide_true, hfalse, Bool.xor_self,
    ↓reduceIte]
  let last : ZMod n := ((n - 1 : ℕ) : ZMod n)
  have hlast_val : last.val = n - 1 := ZMod.val_natCast_of_lt (by omega)
  have hlast_succ : last + 1 = 0 := by
    simp [last, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hn_pos : (0 : ℝ) < n := by positivity
  have : Fact (1 < n) := ⟨by omega⟩
  have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hn
  have hedge (s : ZMod n) : ((color s ^^ color (s + 1)) = true) ↔ s ≠ last := by
    rcases eq_or_ne s last with rfl | hs
    · simp [hlast_succ, color, hlast_val, show (n - 1) % 2 = 0 by omega]
    · have hne_val : s.val ≠ n - 1 := fun h => hs (ZMod.val_injective n (h.trans hlast_val.symm))
      have hsucc_val : (s + 1).val = s.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (lt_of_le_of_ne s.val_lt (by omega))]
      simp only [ne_eq, hs, not_false_eq_true, iff_true, color, hsucc_val]
      grind
  simp_rw [hedge, Finset.sum_add_distrib]
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  field_simp
  ring

/-- **Classical value of the Odd-Cycle game**
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]):
`ω_c(oddCycleGame n) = 1 - 1 / (2n)` for odd `n ≥ 3`. -/
theorem value_oddCycleGame {n : ℕ} [NeZero n] (hn : Odd n) (hn3 : 3 ≤ n) :
    (oddCycleGame n).value = 1 - 1 / (2 * (n : ℝ)) := by
  apply le_antisymm
  · refine ciSup_le fun ha => ciSup_le fun hb => ?_
    have hnot_all : ¬ ∀ sb : ZMod n × Bool,
        (ha sb.1 ^^ hb (bif sb.2 then sb.1 + 1 else sb.1)) =
          decide (sb.1 + 1 = bif sb.2 then sb.1 + 1 else sb.1) := by
      intro hall
      have hsame (s : ZMod n) : ha s = hb s := by
        simpa [add_one_ne_self (by omega) s] using hall (s, false)
      have hflip (s : ZMod n) : ha (s + 1) = !(ha s) :=
        Bool.eq_not_iff.mpr fun h => by simpa [← hsame (s + 1), h] using hall (s, true)
      have hind : ∀ j : ℕ, ha (j : ZMod n) = if j % 2 = 1 then !(ha 0) else ha 0 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Nat.cast_add, Nat.cast_one, hflip, ih]
          grind
      simpa [Nat.odd_iff.mp hn] using hind n
    obtain ⟨sb₀, hsb₀⟩ := not_forall.mp hnot_all
    rw [winProb_oddCycleGame, ← Finset.add_sum_erase _ _ (Finset.mem_univ sb₀),
      ite_eq_right_iff.mpr (fun h => absurd h hsb₀), zero_add]
    have hn_pos : (0 : ℝ) < n := by positivity
    refine (Finset.sum_le_sum fun _ _ =>
      by split_ifs <;> first | exact le_rfl | positivity).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, ZMod.card, Fintype.card_bool, mul_comm n 2, nsmul_eq_mul,
      Nat.cast_sub (by omega)]
    push_cast
    field_simp
  · rw [← winProb_oddCycleGame_parity hn hn3]
    exact (oddCycleGame n).winProb_le_value _ _

/-- Alice's measurement angle `(π/2 - π/(2n)) s - π/(4n)` in the Braunstein–Caves strategy for
`oddCycleGame n`. (Note: [Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004] print
`+ π/(4n)`, which corresponds to the reversed edge orientation `t + 1 ≡ s`; for `s + 1 ≡ t`,
`- π/(4n)` gives `α_s - β_{s+1} = -π/2 + π/(4n)` and `sin²(α_s - β_{s+1}) = cos²(π/(4n))`.) -/
@[expose] noncomputable def oddCycleAliceAngle (n : ℕ) (s : ZMod n) : ℝ :=
  (π / 2 - π / (2 * (n : ℝ))) * (s.val : ℝ) - π / (4 * (n : ℝ))

/-- Bob's measurement angle `(π/2 - π/(2n)) t` in the Braunstein–Caves strategy for
`oddCycleGame n`. -/
@[expose] noncomputable def oddCycleBobAngle (n : ℕ) (t : ZMod n) : ℝ :=
  (π / 2 - π / (2 * (n : ℝ))) * (t.val : ℝ)

/-- The **Braunstein–Caves EPR rotation strategy** for `oddCycleGame n`
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]). -/
noncomputable def oddCycleStrategy (n : ℕ) :
    QuantumStrategy (ZMod n) (ZMod n) Bool Bool Bool Bool where
  state := bell
  norm_state := norm_bell
  alice s := chshRotatedMeasurement (oddCycleAliceAngle n s)
  bob t := chshRotatedMeasurement (oddCycleBobAngle n t)

@[simp] theorem oddCycleStrategy_state (n : ℕ) : (oddCycleStrategy n).state = bell := by
  rfl

theorem oddCycle_angle_diff_self (n : ℕ) (s : ZMod n) :
    2 * (oddCycleAliceAngle n s - oddCycleBobAngle n s) = -(π / (2 * (n : ℝ))) := by
  unfold oddCycleAliceAngle oddCycleBobAngle
  ring

theorem cos_two_mul_oddCycle_succ {n : ℕ} (hn : Odd n) (s : ZMod n) :
    cos (2 * (oddCycleAliceAngle n s - oddCycleBobAngle n (s + 1))) =
      -cos (π / (2 * (n : ℝ))) := by
  obtain ⟨k, hk⟩ := hn
  have : NeZero n := ⟨by omega⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hlt : s.val + 1 < n
  · have : Fact (1 < n) := ⟨by omega⟩
    have hval : (s + 1).val = s.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlt]
    rw [show 2 * (oddCycleAliceAngle n s - oddCycleBobAngle n (s + 1)) =
        -(π - π / (2 * (n : ℝ))) by
      unfold oddCycleAliceAngle oddCycleBobAngle
      rw [hval, Nat.cast_add, Nat.cast_one]
      field_simp
      ring, cos_neg, cos_pi_sub]
  · have hsv : s.val = n - 1 := Nat.eq_sub_of_add_eq (le_antisymm s.val_lt (not_lt.mp hlt))
    have hs0 : s + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val s, hsv, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n),
        ZMod.natCast_self]
    rw [show 2 * (oddCycleAliceAngle n s - oddCycleBobAngle n (s + 1)) =
        -(π - π / (2 * (n : ℝ))) + (k : ℝ) * (2 * π) by
      unfold oddCycleAliceAngle oddCycleBobAngle
      rw [hsv, hs0, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        show (n : ℝ) = 2 * k + 1 by exact_mod_cast hk]
      field_simp
      ring, cos_add_nat_mul_two_pi _ k, cos_neg, cos_pi_sub]

/-- Correlation of the Braunstein–Caves strategy on `oddCycleGame n`. -/
theorem correlation_oddCycleStrategy (n : ℕ) (s t : ZMod n) :
    (oddCycleStrategy n).correlation s t =
      cos (2 * (oddCycleAliceAngle n s - oddCycleBobAngle n t)) := by
  simp only [QuantumStrategy.correlation, oddCycleStrategy, bell_eq_maxEntangled,
    observable_chshRotatedMeasurement, star_maxEntangled_dotProduct_kronecker_mulVec, mul_sub,
    cos_sub, Fintype.sum_bool, Fintype.card_bool, Matrix.of_apply, ite_true, Bool.true_eq_false,
    Bool.false_eq_true, ite_false, Nat.cast_ofNat, Complex.div_ofNat_re, Complex.add_re,
    Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, neg_zero]
  ring

/-- **Braunstein–Caves quantum value lower bound for the Odd-Cycle game**
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]): for odd `n ≥ 3`,
`oddCycleStrategy n` wins `oddCycleGame n` with probability `cos²(π / (4n))`. -/
theorem quantumWinProb_oddCycleGame_oddCycleStrategy {n : ℕ} [NeZero n]
    (hn : Odd n) (hn3 : 3 ≤ n) :
    (oddCycleGame n).quantumWinProb (oddCycleStrategy n) = cos (π / (4 * (n : ℝ))) ^ 2 := by
  have hsub := quantumWinProb_sub_trivialWinProb (isXORGame_oddCycleGame n) (oddCycleStrategy n)
  rw [show (oddCycleGame n).trivialWinProb = 1 / 2 from trivialWinProb_xorGame _ _] at hsub
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : 2 ≤ n := by omega
  have hrow (s : ZMod n) :
      (∑ t : ZMod n, ((oddCycleGame n).questions (s, t)).toReal *
          (oddCycleGame n).xorCoeff s t * (oddCycleStrategy n).correlation s t) =
        (n : ℝ)⁻¹ * cos (π / (2 * (n : ℝ))) := by
    have hne : s + 1 ≠ s := add_one_ne_self hn2 s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
      Finset.sum_eq_zero fun t ht => by
        simp [oddCycleGame_questions, oddCycleQuestions_apply_toReal hn2,
          (Finset.mem_erase.mp ht).1.symm, (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1.symm],
      add_zero]
    simp only [oddCycleGame_questions, oddCycleQuestions_apply_toReal hn2, xorCoeff_oddCycleGame,
      correlation_oddCycleStrategy, oddCycle_angle_diff_self, cos_neg, cos_two_mul_oddCycle_succ hn,
      true_or, or_true, ↓reduceIte, decide_eq_false hne, decide_true, signVal, Bool.false_eq_true,
      mul_inv]
    ring
  simp_rw [hrow] at hsub
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_inv_cancel_left₀ hn_ne] at hsub
  have hhalf : cos (π / (2 * (n : ℝ))) = 2 * cos (π / (4 * (n : ℝ))) ^ 2 - 1 := by
    rw [show π / (2 * (n : ℝ)) = 2 * (π / (4 * (n : ℝ))) by ring, cos_two_mul]
  linarith

/-- Entanglement strictly helps in every Odd-Cycle game (`n ≥ 3` odd):
`ω_c(oddCycleGame n) = 1 - 1 / (2n) < cos²(π / (4n)) ≤ ω_q(oddCycleGame n)`
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]). -/
theorem value_oddCycleGame_lt_quantumValue {n : ℕ} [NeZero n] (hn : Odd n) (hn3 : 3 ≤ n) :
    (oddCycleGame n).value < (oddCycleGame n).quantumValue := by
  rw [value_oddCycleGame hn hn3]
  refine lt_of_lt_of_le ?_ (quantumWinProb_oddCycleGame_oddCycleStrategy hn hn3 ▸
    (oddCycleGame n).quantumWinProb_le_quantumValue (oddCycleStrategy n))
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hpi_sq : (π / (4 * (n : ℝ))) ^ 2 < 1 / (2 * (n : ℝ)) := by
    have h16 : π ^ 2 ≤ 16 := by nlinarith [pi_pos, pi_le_four]
    rw [div_pow, mul_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h16, hn_real]
  linarith [sin_sq_le_sq (x := π / (4 * (n : ℝ))), sin_sq_add_cos_sq (π / (4 * (n : ℝ)))]

end OddCycle

end TwoProverGame

end Cslib.PCP
