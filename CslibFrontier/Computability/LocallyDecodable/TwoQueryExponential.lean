/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LocallyDecodable.Matching
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Foundations.Quantum.DensityMatrix.SubsetQRAC
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

/-!
# Exponential length lower bound for 2-query binary locally decodable codes

This module proves an exponential length lower bound `m ≥ exp(Ω(δ² ε⁴ k))` for binary 2-query
locally decodable codes (after the quantum random-access-code method of [KerenidisDeWolf2004],
[Yekhanin2012]), upgrading the quadratic Katz–Trevisan bound `m = Ω(k²)`
(`CslibFrontier/Computability/LocallyDecodable/LowerBound.lean`, [KatzTrevisan2000]) to an
exponential lower bound matching the Hadamard code `m = 2 ^ k` up to the `(δ, ε)`-dependent
exponent constant. Note that the formalized exponent (`δ² ε⁴ / 32` non-adaptive, `δ² ε⁴ / 512`
adaptive) is strictly weaker in `(δ, ε)` than the tighter published Kerenidis–de Wolf dependence:
here both the Katz–Trevisan matching density `α = δ ε / 4` and the per-edge bias `η = ε / 2` carry
factors of `ε` and are squared together in `2 η² α²`, with an additional `2⁻⁴` factor from
`nonadaptivize` (`ε ↦ ε / 2`).

The proof proceeds in three stages:

1. **Uniform-prior Nayak QRAC bound** (`Cslib.Code.nayak_qrac_sum_le_logb_card`):
   any encoding `x ↦ ρ x` of `ι → Bool` into density matrices on `ℂ^P` whose bits `x i` are
   predicted by two-outcome POVMs `M i : POVM Bool P` with uniform-prior average success
   probabilities `p i = qracProb (PMF.uniformOfFintype (ι → Bool)) ρ M i` satisfies
   `∑ i, (1 - h₂(p i)) ≤ log₂ |P|`, specializing
   `Cslib.Quantum.entropy_sub_sum_binEntropy_le_holevoInformation` (`SubsetQRAC.lean`) to the
   uniform prior.
2. **One-query quantum state & signed-matching POVM** (`Cslib.Code.codewordState`,
   `Cslib.Code.codewordDensity`, `Cslib.Code.matchingPOVM`):
   a binary codeword `y : P → Bool` is encoded into the unit superposition
   `|ψ_y⟩ = |P|⁻¹ᐟ² ∑ u, (-1)^(y u) |u⟩`, and any pairwise-disjoint family `E` of 2-element edges
   with signs `σ : Finset P → ℝ` (`σ e ∈ {±1}`) defines a two-outcome POVM on `ℂ^P` whose
   measurement probability on `|ψ_y⟩⟨ψ_y|` equals
   `1 / 2 + |P|⁻¹ ∑_{e={u,v} ∈ E} σ e · (-1)^b · (-1)^(y u) · (-1)^(y v)`.
3. **Parseval elimination of 1-bit & singleton terms**
   (`Cslib.Code.DecodingMatching.two_mul_sq_le_card_mul_log`,
   `Cslib.Code.DecodingMatching.exp_two_mul_le_card`):
   expanding each 2-bit (or 1-bit singleton) edge predictor in the Walsh–Fourier basis separates
   its linear terms (total contribution at most `|P| √|ι|` by Parseval on single coordinates) from
   its pure-XOR term, producing a family of signed matching POVMs whose biases satisfy
   `∑ i, γ i ≥ 2 η α |ι| - √|ι|`. Combining Nayak's bound with Pinsker's inequality
   `2 γ² ≤ ln 2 - h₂(1 / 2 + γ)` (`SubsetQRAC.lean`) and Cauchy–Schwarz yields
   `Real.exp (2 η² α² |ι|) ≤ |P|` whenever `1 ≤ (η α)² |ι|`. Instantiating with
   `Cslib.Code.IsLocalDecoder.exists_decodingMatching_of_nonadaptivePlan` and
   `Cslib.Code.IsLocalDecoder.exists_decodingMatching` gives
   `Real.exp (δ² ε⁴ / 32 · |ι|) ≤ |P|` (non-adaptive) and
   `Real.exp (δ² ε⁴ / 512 · |ι|) ≤ |P|` (arbitrary adaptive).

## Main definitions

* `Cslib.Code.codewordState`, `Cslib.Code.codewordDensity`: one-query quantum superposition
  `|ψ_y⟩` and pure state `|ψ_y⟩⟨ψ_y|` of a binary codeword `y : P → Bool`.
* `Cslib.Code.matchingPOVM`: two-outcome POVM induced by a pairwise-disjoint 2-edge matching
  with `±1` signs.
* `Cslib.Code.hadamardPOVM`: one-query POVM achieving exact probability `1` on `hadamardCode`.

## Main results

* `Cslib.Code.nayak_qrac_sum_le_logb_card`: uniform-prior Nayak QRAC lower bound
  `∑ i, (1 - h₂(p i)) ≤ log₂ |P|`.
* `Cslib.Code.densityProb_matchingPOVM_codewordDensity`: exact measurement probability of
  `matchingPOVM` on `codewordDensity y`.
* `Cslib.Code.DecodingMatching.two_mul_sq_le_card_mul_log`,
  `Cslib.Code.DecodingMatching.exp_two_mul_le_card`: exponential lower bound
  `exp(2 η² α² |ι|) ≤ |P|` from 2-query binary decoding matchings (including singleton edges).
* `Cslib.Code.IsSmoothDecoder.exp_le_card`, `Cslib.Code.IsSmoothCode.exp_le_card`:
  exponential lower bound for `(2, c, ε)` smooth binary codes.
* `Cslib.Code.IsLocalDecoder.exp_le_card_of_nonadaptivePlan`,
  `Cslib.Code.IsLocallyDecodable.exp_le_card`: exponential length lower bounds (`δ² ε⁴ / 32`
  non-adaptive, `δ² ε⁴ / 512` adaptive) for binary 2-query locally decodable codes (after
  [KerenidisDeWolf2004], [Yekhanin2012], with a weaker `(δ, ε)` exponent than the tighter
  published Kerenidis–de Wolf parameter dependence).
* `Cslib.Code.hadamard_qracProb_eq_one`, `Cslib.Code.hadamard_nayak_qrac_eq`:
  exact tightness of the QRAC bound on the Hadamard code (`∑ i, (1 - h₂(1)) = |ι| = log₂ 2^|ι|`).

## Scope

This module formalizes the binary-alphabet (`Γ = Bool`) 2-query exponential lower bound via the
one-query quantum reduction and Nayak/Holevo QRAC bound, with explicit exponents `δ² ε⁴ / 32`
(non-adaptive) and `δ² ε⁴ / 512` (adaptive) and explicit message-length thresholds
(`|ι| ≥ 64 / (δ² ε⁴)` non-adaptive, `|ι| ≥ 1024 / (δ² ε⁴)` adaptive) arising from Parseval
elimination of degree-1 terms. While this recovers `|P| = exp(Ω_{δ, ε}(|ι|))` for fixed
`δ, ε > 0`, the `δ² ε⁴` exponent is strictly weaker in `(δ, ε)` than the tighter published
Kerenidis–de Wolf bound. Larger alphabets `Γ` and `q ≥ 3` matching-vector bounds are outside the
scope of this file.

## References

* [I. Kerenidis, R. de Wolf, *Exponential lower bound for 2-query locally decodable codes via a
  quantum argument*][KerenidisDeWolf2004]
* [J. Katz, L. Trevisan, *On the efficiency of local decoding procedures for error-correcting
  codes*][KatzTrevisan2000]
* [S. Yekhanin, *Locally decodable codes*][Yekhanin2012]
* [A. Nayak, *Optimal lower bounds for quantum automata and random access codes*][Nayak1999]
* [A. S. Holevo, *Bounds for the quantity of information transmitted by a quantum communication
  channel*][Holevo1973]
-/

public section

open Finset Matrix
open scoped BigOperators ENNReal ComplexOrder

namespace Cslib.Code

open BitString Probability Quantum
open scoped Cslib.Probability.PMF

/-! ### Section 1: Uniform-prior Nayak QRAC bound -/

section NayakQRAC

variable {ι P : Type*}

/-- **Uniform-prior Nayak QRAC lower bound** [Nayak1999], [Holevo1973], [KerenidisDeWolf2004]:
for any quantum encoding `ρ : (ι → Bool) → Matrix P P ℂ` of `|ι|` bits into density matrices on
`ℂ^P` and any family of two-outcome POVMs `M i : POVM Bool P`,
`∑ i, (1 - h₂(p i)) ≤ log₂ |P|` where `p i = qracProb (PMF.uniformOfFintype (ι → Bool)) ρ M i`. -/
theorem nayak_qrac_sum_le_logb_card [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P]
    {ρ : (ι → Bool) → Matrix P P ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (M : ι → POVM Bool P) :
    ∑ i : ι, (1 - Real.binEntropy (qracProb (PMF.uniformOfFintype (ι → Bool)) ρ M i) /
        Real.log 2) ≤
      Real.logb 2 (Fintype.card P) := by
  have h := entropy_sub_sum_binEntropy_le_holevoInformation (PMF.uniformOfFintype (ι → Bool)) hρ M
  have hent : PMF.entropy (PMF.uniformOfFintype (ι → Bool)) = (Fintype.card ι : ℝ) := by
    rw [PMF.entropy_uniform, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [hent] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact h.trans (holevoInformation_le_logb_card _ hρ)

end NayakQRAC

/-! ### Section 2: One-query quantum state and signed-matching POVM -/

section MatchingPOVM

variable {P : Type*}

/-- The one-query uniform superposition `|ψ_y⟩ = |P|⁻¹ᐟ² ∑ u, (-1)^(y u) |u⟩` encoding a binary
codeword `y : P → Bool`. -/
@[expose] noncomputable def codewordState [Fintype P] (y : P → Bool) : EuclideanSpace ℂ P :=
  WithLp.toLp 2 fun u : P =>
    (((Real.sqrt (Fintype.card P))⁻¹ * signVal (y u) : ℝ) : ℂ)

/-- Pure density matrix `|ψ_y⟩⟨ψ_y|` of a binary codeword `y : P → Bool`. -/
noncomputable def codewordDensity [Fintype P] (y : P → Bool) : Matrix P P ℂ :=
  pureState (codewordState y)

/-- The codeword superposition `codewordState y` has unit Euclidean norm. -/
theorem norm_codewordState [Fintype P] [Nonempty P] (y : P → Bool) :
    ‖codewordState y‖ = 1 := by
  have hcard : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖codewordState y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (u : P) : ‖(codewordState y).ofLp u‖ ^ 2 = (Fintype.card P : ℝ)⁻¹ := by
      have hsv : signVal (y u) ^ 2 = 1 := by rw [sq, signVal_mul_self]
      simp only [codewordState, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt hcard.le, hsv, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcard.ne']
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (codewordState y)])

/-- The pure state `codewordDensity y` is a valid density matrix. -/
theorem isDensityMatrix_codewordDensity [Fintype P] [Nonempty P] (y : P → Bool) :
    IsDensityMatrix (codewordDensity y) :=
  isDensityMatrix_pureState (norm_codewordState y)

/-- Rank-one projector `|φ_{u,v,c}⟩⟨φ_{u,v,c}|` for `|φ⟩ = (|u⟩ + c |v⟩) / √2`. -/
private noncomputable def edgeProj [DecidableEq P] (u v : P) (c : ℝ) : Matrix P P ℂ :=
  pureState (WithLp.toLp 2 fun w : P =>
    (((Real.sqrt 2)⁻¹ * ((if w = u then (1 : ℝ) else 0) + if w = v then c else 0) : ℝ) : ℂ))

private theorem edgeProj_add_neg [DecidableEq P] {u v : P} (huv : u ≠ v) {c : ℝ}
    (hc : c ^ 2 = 1) :
    edgeProj u v c + edgeProj u v (-c) =
      Matrix.diagonal fun w : P => if w ∈ ({u, v} : Finset P) then (1 : ℂ) else 0 := by
  ext i j
  simp only [Matrix.add_apply, edgeProj, pureState_apply, Matrix.diagonal_apply,
    Finset.mem_insert, Finset.mem_singleton]
  have hrt : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hreal (x y : ℝ) : (x : ℂ) * star (y : ℂ) = ((x * y : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [hreal, hreal, ← Complex.ofReal_add]
  let a (w : P) : ℝ := if w = u then 1 else 0
  let b (w : P) : ℝ := if w = v then 1 else 0
  have hcb (w : P) (r : ℝ) : (if w = v then r else 0) = r * b w := by
    dsimp only [b]; split_ifs <;> simp
  have halg :
      (Real.sqrt 2)⁻¹ * ((if i = u then (1 : ℝ) else 0) + if i = v then c else 0) *
        ((Real.sqrt 2)⁻¹ * ((if j = u then (1 : ℝ) else 0) + if j = v then c else 0)) +
      (Real.sqrt 2)⁻¹ * ((if i = u then (1 : ℝ) else 0) + if i = v then -c else 0) *
        ((Real.sqrt 2)⁻¹ * ((if j = u then (1 : ℝ) else 0) + if j = v then -c else 0)) =
      a i * a j + b i * b j := by
    rw [hcb i c, hcb j c, hcb i (-c), hcb j (-c)]
    calc (Real.sqrt 2)⁻¹ * (a i + c * b i) * ((Real.sqrt 2)⁻¹ * (a j + c * b j)) +
          (Real.sqrt 2)⁻¹ * (a i + -c * b i) * ((Real.sqrt 2)⁻¹ * (a j + -c * b j))
        = 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (a i * a j + c ^ 2 * (b i * b j)) := by ring
      _ = a i * a j + b i * b j := by rw [hrt, hc]; ring
  rw [halg]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = u
    · subst hi; simp [a, b, huv]
    · by_cases hi' : i = v
      · subst hi'; simp [a, b, huv.symm]
      · simp [a, b, hi, hi']
  · simp only [hij, ↓reduceIte]
    have hzero (w : P) : (if i = w then (1 : ℝ) else 0) * (if j = w then 1 else 0) = 0 := by
      by_cases h1 : i = w
      · rw [ite_eq_left h1, ite_eq_right (fun h2 => hij (h1.trans h2.symm)), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    simp [a, b, hzero u, hzero v]

private theorem trace_edgeProj_mul_codewordDensity [Fintype P] [DecidableEq P] [Nonempty P]
    (u v : P) {c : ℝ} (hc : c ^ 2 = 1) (y : P → Bool) :
    (edgeProj u v c * codewordDensity y).trace.re =
      (Fintype.card P : ℝ)⁻¹ * (1 + c * signVal (y u) * signVal (y v)) := by
  have hcard : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hinner :
      (edgeProj u v c * codewordDensity y).trace =
        (((Real.sqrt 2)⁻¹ * (Real.sqrt (Fintype.card P))⁻¹ *
          (signVal (y u) + c * signVal (y v))) ^ 2 : ℝ) := by
    let α (i : P) : ℝ :=
      (Real.sqrt 2)⁻¹ * ((if i = u then (1 : ℝ) else 0) + if i = v then c else 0)
    let β (i : P) : ℝ := (Real.sqrt (Fintype.card P))⁻¹ * signVal (y i)
    have htr : (edgeProj u v c * codewordDensity y).trace =
        (∑ i : P, ((α i * β i : ℝ) : ℂ)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, edgeProj, codewordDensity,
        pureState_apply, codewordState, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      change α i * α j * (β j * β i) = α i * β i * (α j * β j)
      rw [mul_comm (β j) (β i), mul_mul_mul_comm]
    rw [htr, ← Complex.ofReal_sum, ← Complex.ofReal_pow]
    congr 1
    have hterm (i : P) : α i * β i =
        (Real.sqrt 2)⁻¹ * (Real.sqrt (Fintype.card P))⁻¹ *
          ((if i = u then signVal (y i) else 0) + if i = v then c * signVal (y i) else 0) := by
      simp only [α, β]; split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hinner, Complex.ofReal_re]
  have h1 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have h2 : (Real.sqrt (Fintype.card P))⁻¹ ^ 2 = (Fintype.card P : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hcard.le]
  have h3 : (signVal (y u) + c * signVal (y v)) ^ 2 =
      2 * (1 + c * signVal (y u) * signVal (y v)) := by
    have hsu : signVal (y u) ^ 2 = 1 := by rw [sq, signVal_mul_self]
    have hsv : signVal (y v) ^ 2 = 1 := by rw [sq, signVal_mul_self]
    rw [add_sq, mul_pow, hc, hsu, hsv]
    ring
  rw [mul_pow, mul_pow, h1, h2, h3]
  ring

private theorem sum_edgeProj_pair [DecidableEq P]
    (E : Finset (Finset P)) (hdisj : (E : Set (Finset P)).PairwiseDisjoint id)
    (hcard : ∀ e ∈ E, e.card = 2) (σ : Finset P → ℝ) (hσ : ∀ e ∈ E, σ e ^ 2 = 1) :
    (∑ e ∈ E.attach,
      let h := Finset.card_eq_two.mp (hcard e.val e.property)
      edgeProj h.choose h.choose_spec.choose (signVal true * σ e.val)) +
    (∑ e ∈ E.attach,
      let h := Finset.card_eq_two.mp (hcard e.val e.property)
      edgeProj h.choose h.choose_spec.choose (signVal false * σ e.val)) =
    Matrix.diagonal fun w : P => if w ∈ E.biUnion id then (1 : ℂ) else 0 := by
  rw [← Finset.sum_add_distrib]
  have hterm (e : {e // e ∈ E}) :
      (let h := Finset.card_eq_two.mp (hcard e.val e.property)
       edgeProj h.choose h.choose_spec.choose (signVal true * σ e.val)) +
      (let h := Finset.card_eq_two.mp (hcard e.val e.property)
       edgeProj h.choose h.choose_spec.choose (signVal false * σ e.val)) =
      Matrix.diagonal fun w : P => if w ∈ e.val then (1 : ℂ) else 0 := by
    dsimp only
    set h := Finset.card_eq_two.mp (hcard e.val e.property)
    obtain ⟨hne, heq⟩ := h.choose_spec.choose_spec
    rw [signVal_true, signVal_false, neg_one_mul, one_mul, add_comm,
      edgeProj_add_neg hne (hσ e.val e.property), ← heq]
  simp_rw [hterm]
  ext i j
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
    by_cases hmem : i ∈ E.biUnion id
    · simp only [hmem, ↓reduceIte]
      obtain ⟨e₀, he₀, hi₀⟩ := Finset.mem_biUnion.mp hmem
      dsimp only [id] at hi₀
      rw [Finset.sum_eq_single ⟨e₀, he₀⟩]
      · simp [hi₀]
      · intro e' _ hne
        have hnot : i ∉ e'.val := fun hi' =>
          Finset.disjoint_left.mp (hdisj e'.property he₀ (fun h => hne (Subtype.ext h))) hi' hi₀
        simp [hnot]
      · intro h; exact absurd (Finset.mem_attach E ⟨e₀, he₀⟩) h
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hnot : i ∉ e.val := fun hi => hmem (Finset.mem_biUnion.mpr ⟨e.val, e.property, hi⟩)
      simp [hnot]
  · simp only [Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte, Finset.sum_const_zero]

private theorem matchingPOVM_posSemidef [DecidableEq P]
    (E : Finset (Finset P)) (hcard : ∀ e ∈ E, e.card = 2) (σ : Finset P → ℝ) (b : Bool) :
    ((∑ e ∈ E.attach,
        let h := Finset.card_eq_two.mp (hcard e.val e.property)
        edgeProj h.choose h.choose_spec.choose (signVal b * σ e.val)) +
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.diagonal (fun w : P => if w ∈ E.biUnion id then (0 : ℂ) else 1)).PosSemidef := by
  have hsum_psd : ∀ s : Finset {e // e ∈ E},
      (∑ e ∈ s,
        let h := Finset.card_eq_two.mp (hcard e.val e.property)
        edgeProj h.choose h.choose_spec.choose (signVal b * σ e.val)).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (posSemidef_pureState _).add ih
  have hdiag_psd :
      (((1 / 2 : ℝ) : ℂ) •
        Matrix.diagonal (fun w : P => if w ∈ E.biUnion id then (0 : ℂ) else 1)).PosSemidef := by
    refine Matrix.PosSemidef.smul ?_ (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩)
    rw [Matrix.posSemidef_diagonal_iff]
    intro w
    split_ifs <;> simp
  exact (hsum_psd E.attach).add hdiag_psd

private theorem matchingPOVM_sum_effect [DecidableEq P]
    (E : Finset (Finset P)) (hdisj : (E : Set (Finset P)).PairwiseDisjoint id)
    (hcard : ∀ e ∈ E, e.card = 2) (σ : Finset P → ℝ) (hσ : ∀ e ∈ E, σ e ^ 2 = 1) :
    ∑ b : Bool,
      ((∑ e ∈ E.attach,
          let h := Finset.card_eq_two.mp (hcard e.val e.property)
          edgeProj h.choose h.choose_spec.choose (signVal b * σ e.val)) +
        ((1 / 2 : ℝ) : ℂ) •
          Matrix.diagonal (fun w : P => if w ∈ E.biUnion id then (0 : ℂ) else 1)) = 1 := by
  rw [Fintype.sum_bool]
  have hpair := sum_edgeProj_pair E hdisj hcard σ hσ
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hp := congrFun (congrFun hpair i) j
  simp only [Matrix.add_apply, Matrix.diagonal_apply] at hp
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.diagonal_apply_eq] at hp ⊢
    by_cases hmem : i ∈ E.biUnion id
    · simp only [hmem, ↓reduceIte, mul_zero, add_zero] at hp ⊢
      exact hp
    · simp only [hmem, ↓reduceIte, mul_one] at hp ⊢
      push_cast
      linear_combination hp
  · simp only [hij, ↓reduceIte, Matrix.diagonal_apply_ne _ hij, mul_zero, add_zero] at hp ⊢
    exact hp

/-- Two-outcome POVM on `ℂ^P` induced by a pairwise-disjoint family `E` of 2-element edges with
`±1` signs `σ`. On each edge `e = {u, v} ∈ E`, outcome `false` projects onto
`(|u⟩ + σ e |v⟩) / √2` and outcome `true` onto `(|u⟩ - σ e |v⟩) / √2`; on unmatched vertices both
outcomes receive weight `1 / 2`. -/
noncomputable def matchingPOVM [Fintype P] [DecidableEq P]
    (E : Finset (Finset P))
    (hdisj : (E : Set (Finset P)).PairwiseDisjoint id)
    (hcard : ∀ e ∈ E, e.card = 2)
    (σ : Finset P → ℝ) (hσ : ∀ e ∈ E, σ e ^ 2 = 1) : POVM Bool P where
  effect b :=
    (∑ e ∈ E.attach,
      let h := Finset.card_eq_two.mp (hcard e.val e.property)
      edgeProj h.choose h.choose_spec.choose (signVal b * σ e.val)) +
    ((1 / 2 : ℝ) : ℂ) •
      Matrix.diagonal (fun w : P => if w ∈ E.biUnion id then (0 : ℂ) else 1)
  posSemidef b := matchingPOVM_posSemidef E hcard σ b
  sum_effect := matchingPOVM_sum_effect E hdisj hcard σ hσ

private theorem trace_sum_edgeProj_mul_codewordDensity [Fintype P] [DecidableEq P] [Nonempty P]
    (E : Finset (Finset P)) (hcard : ∀ e ∈ E, e.card = 2)
    (σ : Finset P → ℝ) (hσ : ∀ e ∈ E, σ e ^ 2 = 1) (y : P → Bool) (b : Bool) :
    ((∑ e ∈ E.attach,
        let h := Finset.card_eq_two.mp (hcard e.val e.property)
        edgeProj h.choose h.choose_spec.choose (signVal b * σ e.val)) *
      codewordDensity y).trace.re =
    (Fintype.card P : ℝ)⁻¹ * (E.card : ℝ) +
    (Fintype.card P : ℝ)⁻¹ * signVal b *
      ∑ e ∈ E, σ e * ∏ u ∈ e, signVal (y u) := by
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hterm (e : {e // e ∈ E}) :
      ((let h := Finset.card_eq_two.mp (hcard e.val e.property)
        edgeProj h.choose h.choose_spec.choose (signVal b * σ e.val)) *
        codewordDensity y).trace.re =
      (Fintype.card P : ℝ)⁻¹ +
      (Fintype.card P : ℝ)⁻¹ * signVal b * (σ e.val * ∏ u ∈ e.val, signVal (y u)) := by
    dsimp only
    set h := Finset.card_eq_two.mp (hcard e.val e.property)
    obtain ⟨hne, heq⟩ := h.choose_spec.choose_spec
    have hsq : (signVal b * σ e.val) ^ 2 = 1 := by
      have hsb : signVal b ^ 2 = 1 := by rw [sq, signVal_mul_self]
      rw [mul_pow, hsb, hσ e.val e.property, one_mul]
    have hprod : ∏ u ∈ e.val, signVal (y u) =
        signVal (y h.choose) * signVal (y h.choose_spec.choose) := by
      conv_lhs => rw [heq]
      exact Finset.prod_pair hne
    rw [trace_edgeProj_mul_codewordDensity h.choose h.choose_spec.choose hsq y, hprod]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_attach E fun e => σ e * ∏ u ∈ e, signVal (y u)]
  ring

private theorem trace_unmatched_diag_mul_codewordDensity [Fintype P] [DecidableEq P] [Nonempty P]
    (E : Finset (Finset P)) (hdisj : (E : Set (Finset P)).PairwiseDisjoint id)
    (hcard : ∀ e ∈ E, e.card = 2) (y : P → Bool) :
    ((((1 / 2 : ℝ) : ℂ) •
        Matrix.diagonal (fun w : P => if w ∈ E.biUnion id then (0 : ℂ) else 1)) *
      codewordDensity y).trace.re =
    1 / 2 - (Fintype.card P : ℝ)⁻¹ * (E.card : ℝ) := by
  have hcardP : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have htr :
      (Matrix.diagonal (fun w : P => if w ∈ E.biUnion id then (0 : ℂ) else 1) *
        codewordDensity y).trace.re =
      ((Fintype.card P : ℝ) - 2 * (E.card : ℝ)) * (Fintype.card P : ℝ)⁻¹ := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    have hcard_union : (E.biUnion id).card = 2 * E.card := by
      rw [Finset.card_biUnion (fun a ha b hb hab => hdisj ha hb hab)]
      calc ∑ e ∈ E, (id e).card = ∑ _e ∈ E, 2 := Finset.sum_congr rfl fun e he => hcard e he
        _ = 2 * E.card := by simp [mul_comm]
    have hterm (w : P) :
        ((Matrix.diagonal (fun w : P => if w ∈ E.biUnion id then (0 : ℂ) else 1) *
          codewordDensity y) w w).re =
        if w ∈ E.biUnion id then 0 else (Fintype.card P : ℝ)⁻¹ := by
      rw [Matrix.diagonal_mul]
      by_cases hw : w ∈ E.biUnion id
      · simp [hw]
      · simp only [hw, ↓reduceIte, one_mul, codewordDensity, pureState_apply, codewordState,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hsv := signVal_mul_self (y w)
        have hrt : (Real.sqrt (Fintype.card P))⁻¹ * (Real.sqrt (Fintype.card P))⁻¹ =
            (Fintype.card P : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hcardP.le]
        rw [mul_mul_mul_comm, hrt, hsv, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcompl : (Finset.univ.filter (fun w : P => w ∉ E.biUnion id)).card =
        Fintype.card P - 2 * E.card := by
      rw [← hcard_union, ← Finset.card_univ,
        ← Finset.card_sdiff_of_subset (Finset.subset_univ (E.biUnion id))]
      congr 1; ext w; simp
    have hle : 2 * E.card ≤ Fintype.card P := hcard_union ▸ Finset.card_le_univ _
    rw [hcompl, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  rw [htr, sub_mul, mul_inv_cancel₀ hcardP.ne']
  ring

/-- Exact measurement probability of `matchingPOVM` on `codewordDensity y`:
`1 / 2 + |P|⁻¹ · signVal b · ∑ e ∈ E, σ e · ∏ u ∈ e, signVal (y u)`. -/
theorem densityProb_matchingPOVM_codewordDensity [Fintype P] [DecidableEq P] [Nonempty P]
    (E : Finset (Finset P))
    (hdisj : (E : Set (Finset P)).PairwiseDisjoint id)
    (hcard : ∀ e ∈ E, e.card = 2)
    (σ : Finset P → ℝ) (hσ : ∀ e ∈ E, σ e ^ 2 = 1)
    (y : P → Bool) (b : Bool) :
    (matchingPOVM E hdisj hcard σ hσ).densityProb (codewordDensity y) b =
      1 / 2 + (Fintype.card P : ℝ)⁻¹ * signVal b *
        ∑ e ∈ E, σ e * ∏ u ∈ e, signVal (y u) := by
  simp only [POVM.densityProb, matchingPOVM, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  rw [trace_sum_edgeProj_mul_codewordDensity E hcard σ hσ y b,
    trace_unmatched_diag_mul_codewordDensity E hdisj hcard y]
  ring

end MatchingPOVM

/-! ### Section 3: Parseval elimination and exponential lower bounds (after Kerenidis–de Wolf) -/

section ExponentialBounds

variable {ι P : Type}

private theorem signVal_bounds (b : Bool) : -1 ≤ signVal b ∧ signVal b ≤ 1 := by
  cases b <;> simp [signVal]

/-- Exact Walsh–Fourier bound for any 1-bit Boolean predictor. -/
private theorem abs_expect_signVal_one_bit_le [Fintype ι] [DecidableEq ι]
    (i : ι) (g : (ι → Bool) → Bool) (f : Bool → Bool) :
    𝔼 x : ι → Bool, signVal (x i) * signVal (f (g x)) ≤
      |𝔼 x : ι → Bool, signVal (x i) * signVal (g x)| := by
  let c0 : ℝ := (signVal (f false) + signVal (f true)) / 2
  let c1 : ℝ := (signVal (f false) - signVal (f true)) / 2
  have hf (a : Bool) : signVal (f a) = c0 + c1 * signVal a := by
    cases a <;> simp only [c0, c1, signVal_false, signVal_true] <;> ring
  have hc1 : |c1| ≤ 1 := by
    dsimp only [c1]
    exact abs_le.mpr
      ⟨by linarith [signVal_bounds (f false), signVal_bounds (f true)],
       by linarith [signVal_bounds (f false), signVal_bounds (f true)]⟩
  have hzero : 𝔼 x : ι → Bool, signVal (x i) = 0 := by
    simpa [chi_singleton] using expect_chi (ι := ι) {i}
  have hlin : 𝔼 x : ι → Bool, signVal (x i) * signVal (f (g x)) =
      c1 * (𝔼 x : ι → Bool, signVal (x i) * signVal (g x)) := by
    have hpt (x : ι → Bool) : signVal (x i) * signVal (f (g x)) =
        c0 * signVal (x i) + c1 * (signVal (x i) * signVal (g x)) := by
      rw [hf]; ring
    simp_rw [hpt]
    simp only [Finset.expect_add_distrib, ← Finset.mul_expect, hzero, mul_zero, zero_add]
  rw [hlin]
  exact (le_abs_self _).trans
    ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) hc1))

/-- Exact Walsh–Fourier expansion bound for any 2-bit Boolean predictor:
`signVal (f a b) = c₀ + c₁ signVal a + c₂ signVal b + c₁₂ signVal a signVal b` with
`|c₁|, |c₂|, |c₁₂| ≤ 1`. -/
private theorem abs_expect_signVal_two_bit_le [Fintype ι] [DecidableEq ι]
    (i : ι) (g₁ g₂ : (ι → Bool) → Bool) (f : Bool → Bool → Bool) :
    𝔼 x : ι → Bool, signVal (x i) * signVal (f (g₁ x) (g₂ x)) ≤
      |𝔼 x : ι → Bool, signVal (x i) * signVal (g₁ x)| +
      |𝔼 x : ι → Bool, signVal (x i) * signVal (g₂ x)| +
      |𝔼 x : ι → Bool, signVal (x i) * signVal (g₁ x) * signVal (g₂ x)| := by
  set c0 : ℝ := (signVal (f false false) + signVal (f false true) +
    signVal (f true false) + signVal (f true true)) / 4
  set c1 : ℝ := (signVal (f false false) + signVal (f false true) -
    signVal (f true false) - signVal (f true true)) / 4 with hc1_def
  set c2 : ℝ := (signVal (f false false) - signVal (f false true) +
    signVal (f true false) - signVal (f true true)) / 4 with hc2_def
  set c12 : ℝ := (signVal (f false false) - signVal (f false true) -
    signVal (f true false) + signVal (f true true)) / 4 with hc12_def
  have hexp (a b : Bool) : signVal (f a b) =
      c0 + c1 * signVal a + c2 * signVal b + c12 * (signVal a * signVal b) := by
    cases a <;> cases b <;> simp only [c0, c1, c2, c12, signVal_false, signVal_true] <;> ring
  have h00 := signVal_bounds (f false false)
  have h01 := signVal_bounds (f false true)
  have h10 := signVal_bounds (f true false)
  have h11 := signVal_bounds (f true true)
  have hc1 : |c1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc2 : |c2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc12 : |c12| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hzero : 𝔼 x : ι → Bool, signVal (x i) = 0 := by
    simpa [chi_singleton] using expect_chi (ι := ι) {i}
  have hlin :
      𝔼 x : ι → Bool, signVal (x i) * signVal (f (g₁ x) (g₂ x)) =
        c1 * (𝔼 x : ι → Bool, signVal (x i) * signVal (g₁ x)) +
        c2 * (𝔼 x : ι → Bool, signVal (x i) * signVal (g₂ x)) +
        c12 * (𝔼 x : ι → Bool, signVal (x i) * signVal (g₁ x) * signVal (g₂ x)) := by
    have hterm (x : ι → Bool) :
        signVal (x i) * signVal (f (g₁ x) (g₂ x)) =
          c0 * signVal (x i) +
          c1 * (signVal (x i) * signVal (g₁ x)) +
          c2 * (signVal (x i) * signVal (g₂ x)) +
          c12 * (signVal (x i) * signVal (g₁ x) * signVal (g₂ x)) := by
      rw [hexp, mul_add, mul_add, mul_add, mul_comm (signVal (x i)) c0,
        mul_left_comm (signVal (x i)) c1, mul_left_comm (signVal (x i)) c2,
        mul_left_comm (signVal (x i)) c12, mul_assoc (signVal (x i))]
    simp_rw [hterm]
    simp only [Finset.expect_add_distrib, ← Finset.mul_expect, hzero, mul_zero, zero_add]
  have hbound (c t : ℝ) (hc1 : |c| ≤ 1) : c * t ≤ |t| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) hc1))
  rw [hlin]
  linarith [hbound c1 (𝔼 x, signVal (x i) * signVal (g₁ x)) hc1,
    hbound c2 (𝔼 x, signVal (x i) * signVal (g₂ x)) hc2,
    hbound c12 (𝔼 x, signVal (x i) * signVal (g₁ x) * signVal (g₂ x)) hc12]

/-- Translates `DecodingMatching.correct` (`Pr[g x = x i] ≥ 1 / 2 + η`) into signed correlation
`2 η ≤ 𝔼 x, signVal (x i) * signVal (g x)`. -/
private theorem two_mul_le_expect_signVal_of_correct [Fintype ι] [DecidableEq ι] {i : ι} {η : ℝ}
    {g : (ι → Bool) → Bool}
    (hcorr : 1 / 2 + η ≤ ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure
      {x | g x = x i}).toReal) :
    2 * η ≤ 𝔼 x : ι → Bool, signVal (x i) * signVal (g x) := by
  have hprob : ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | g x = x i}).toReal =
      𝔼 x : ι → Bool, if g x = x i then (1 : ℝ) else 0 := by
    rw [PMF.toOuterMeasure_apply_fintype]
    have hne_top (x : ι → Bool) (_ : x ∈ Finset.univ) :
        ({y : ι → Bool | g y = y i}.indicator (PMF.uniformOfFintype (ι → Bool)) x) ≠ ⊤ := by
      rw [Set.indicator_apply]
      split_ifs
      · exact PMF.apply_ne_top _ _
      · simp
    rw [ENNReal.toReal_sum hne_top, Finset.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Set.indicator_apply]
    by_cases hx : g x = x i
    · simp [hx, PMF.uniformOfFintype_apply, div_eq_inv_mul]
    · simp [hx]
  have hpt (x : ι → Bool) :
      signVal (x i) * signVal (g x) = 2 * (if g x = x i then (1 : ℝ) else 0) + (-1) := by
    cases x i <;> cases g x <;> norm_num [signVal]
  simp_rw [hpt]
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty,
    ← hprob]
  linarith

/-- Parseval bound on the sum of all degree-1 Fourier magnitudes of a binary codeword across all
message bits and codeword positions: `∑ i, ∑ u, |𝔼 x, signVal (x i) * signVal (C x u)| ≤ |P| √|ι|`.
-/
private theorem sum_abs_single_corr_le [Fintype ι] [DecidableEq ι] [Fintype P]
    (C : (ι → Bool) → P → Bool) :
    ∑ i : ι, ∑ u : P, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)| ≤
      (Fintype.card P : ℝ) * Real.sqrt (Fintype.card ι) := by
  rw [Finset.sum_comm]
  calc ∑ u : P, ∑ i : ι, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)|
      ≤ ∑ _u : P, Real.sqrt (Fintype.card ι) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hsq_le : (∑ i : ι, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)|) ^ 2 ≤
            (Fintype.card ι : ℝ) := by
          have hcs : (∑ i : ι, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)|) ^ 2 ≤
              (Fintype.card ι : ℝ) *
                ∑ i : ι, (𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)) ^ 2 := by
            simpa only [Finset.card_univ, sq_abs] using
              (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
                (f := fun i : ι => |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)|))
          have hparseval : ∑ i : ι, (𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)) ^ 2 ≤ 1 := by
            let s : Finset (Finset ι) := Finset.univ.image fun i : ι => ({i} : Finset ι)
            have hle := sum_fourierCoeff_sq_signVal_le_one (fun x => C x u) s
            have hsum_eq : ∑ S ∈ s, fourierCoeff (fun x => signVal (C x u)) S ^ 2 =
                ∑ i : ι, (𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)) ^ 2 := by
              rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [fourierCoeff, chi_singleton, mul_comm]
            linarith
          calc (∑ i : ι, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)|) ^ 2
              ≤ (Fintype.card ι : ℝ) *
                  ∑ i : ι, (𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)) ^ 2 := hcs
            _ ≤ (Fintype.card ι : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hparseval (Nat.cast_nonneg _)
            _ = Fintype.card ι := mul_one _
        exact Real.le_sqrt_of_sq_le hsq_le
    _ = (Fintype.card P : ℝ) * Real.sqrt (Fintype.card ι) := by simp

/-- Pure-XOR correlation `𝔼 x, signVal (x i) * ∏ u ∈ e, signVal (C x u)` of an edge `e`. -/
private noncomputable def pairEdgeCorr [Fintype ι] [DecidableEq ι] (C : (ι → Bool) → P → Bool)
    (i : ι) (e : Finset P) : ℝ :=
  𝔼 x : ι → Bool, signVal (x i) * ∏ u ∈ e, signVal (C x u)

private theorem pairEdgeCorr_pair [Fintype ι] [DecidableEq ι] [DecidableEq P]
    (C : (ι → Bool) → P → Bool)
    (i : ι) {e : Finset P} {u v : P} (huv : u ≠ v) (heq : e = {u, v}) :
    pairEdgeCorr C i e =
      𝔼 x : ι → Bool, signVal (x i) * signVal (C x u) * signVal (C x v) := by
  simp only [pairEdgeCorr, heq, Finset.prod_pair huv, mul_assoc]

private theorem qracProb_matchingPOVM_optSigns [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P] [Nonempty P]
    (C : (ι → Bool) → P → Bool) (i : ι)
    (E : Finset (Finset P)) (hdisj : (E : Set (Finset P)).PairwiseDisjoint id)
    (hcard : ∀ e ∈ E, e.card = 2) :
    let σ : Finset P → ℝ := fun e => if 0 ≤ pairEdgeCorr C i e then 1 else -1
    let hσ : ∀ e ∈ E, σ e ^ 2 = 1 := fun e _ => by simp only [σ]; split_ifs <;> norm_num
    qracProb (PMF.uniformOfFintype (ι → Bool)) (fun x => codewordDensity (C x))
        (fun _ => matchingPOVM E hdisj hcard σ hσ) i =
      1 / 2 + (Fintype.card P : ℝ)⁻¹ * ∑ e ∈ E, |pairEdgeCorr C i e| := by
  intro σ hσ
  have hqrac_eq :
      qracProb (PMF.uniformOfFintype (ι → Bool)) (fun x => codewordDensity (C x))
        (fun _ => matchingPOVM E hdisj hcard σ hσ) i =
      𝔼 x : ι → Bool, (1 / 2 + (Fintype.card P : ℝ)⁻¹ *
        (signVal (x i) * ∑ e ∈ E, σ e * ∏ u ∈ e, signVal (C x u))) := by
    simp only [qracProb, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      densityProb_matchingPOVM_codewordDensity, Finset.expect_eq_sum_div_card, Finset.card_univ,
      div_eq_inv_mul, Finset.mul_sum, mul_assoc]
  rw [hqrac_eq, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect]
  congr 2
  have hrearr (x : ι → Bool) :
      signVal (x i) * ∑ e ∈ E, σ e * ∏ u ∈ e, signVal (C x u) =
        ∑ e ∈ E, σ e * (signVal (x i) * ∏ u ∈ e, signVal (C x u)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _
  simp_rw [hrearr]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_expect]
  change σ e * pairEdgeCorr C i e = |pairEdgeCorr C i e|
  simp only [σ]
  split_ifs with hnn
  · rw [one_mul, abs_of_nonneg hnn]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnn)]

private theorem decodingMatching_edge_corr_bound [Fintype ι] [DecidableEq ι]
    {C : (ι → Bool) → P → Bool} {i : ι} {η : ℝ}
    (M : DecodingMatching C i 2 η) {e : Finset P} (he : e ∈ M.edges) :
    2 * η ≤ (∑ u ∈ e, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)|) +
      if e.card = 2 then |pairEdgeCorr C i e| else 0 := by
  classical
  have hcorr := two_mul_le_expect_signVal_of_correct (M.correct e he)
  have hle2 := M.card_le_of_mem e he
  have hpos : 0 < e.card := Finset.card_pos.mpr (M.nonempty_of_mem e he)
  have hcases : e.card = 1 ∨ e.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton, Finset.card_singleton, OfNat.one_ne_ofNat, ↓reduceIte,
      add_zero]
    let f : Bool → Bool := fun a => M.predict {u} (fun _ => a)
    have hpred (x : ι → Bool) : M.predict {u} (({u} : Finset P).restrict (C x)) = f (C x u) := by
      simp only [f]
      congr 1; ext ⟨w, hw⟩
      have hwu : w = u := Finset.mem_singleton.mp hw
      subst hwu; rfl
    simp_rw [hpred] at hcorr
    exact hcorr.trans (abs_expect_signVal_one_bit_le i (fun x => C x u) f)
  · simp only [h2, ↓reduceIte]
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp h2
    let f : Bool → Bool → Bool := fun a b => M.predict e (fun w => if w.val = u then a else b)
    have hpred (x : ι → Bool) : M.predict e (e.restrict (C x)) = f (C x u) (C x v) := by
      simp only [f]
      congr 1; ext ⟨w, hw_mem⟩
      rw [heq, Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with rfl | rfl
      · simp [Finset.restrict]
      · simp [Finset.restrict, huv.symm]
    simp_rw [hpred] at hcorr
    have hb := abs_expect_signVal_two_bit_le i (fun x => C x u) (fun x => C x v) f
    have hsum_e : (∑ w ∈ e, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x w)|) =
        |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)| +
        |𝔼 x : ι → Bool, signVal (x i) * signVal (C x v)| := by
      rw [heq, Finset.sum_pair huv]
    rw [hsum_e, pairEdgeCorr_pair C i huv heq]
    linarith

private theorem decodingMatching_sum_pairEdgeCorr_ge [Fintype ι] [DecidableEq ι]
    [Fintype P] [Nonempty P] {C : (ι → Bool) → P → Bool} {η α : ℝ}
    (M : ∀ i : ι, DecodingMatching C i 2 η) (hη : 0 ≤ η)
    (hsize : ∀ i, α * Fintype.card P ≤ (M i).edges.card) :
    2 * η * α * Fintype.card ι - Real.sqrt (Fintype.card ι) ≤
      ∑ i : ι, (Fintype.card P : ℝ)⁻¹ *
        ∑ e ∈ (M i).edges.filter (fun e => e.card = 2), |pairEdgeCorr C i e| := by
  classical
  have hcardP : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hper_i (i : ι) :
      2 * η * (α * Fintype.card P) ≤
        (∑ u : P, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)|) +
        ∑ e ∈ (M i).edges.filter (fun e => e.card = 2), |pairEdgeCorr C i e| := by
    calc 2 * η * (α * Fintype.card P)
        ≤ 2 * η * ((M i).edges.card : ℝ) :=
          mul_le_mul_of_nonneg_left (hsize i) (by linarith)
      _ = ∑ _e ∈ (M i).edges, 2 * η := by simp [mul_comm]
      _ ≤ ∑ e ∈ (M i).edges,
            ((∑ u ∈ e, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)|) +
              if e.card = 2 then |pairEdgeCorr C i e| else 0) :=
          Finset.sum_le_sum fun e he => decodingMatching_edge_corr_bound (M i) he
      _ = (∑ e ∈ (M i).edges, ∑ u ∈ e, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)|) +
          ∑ e ∈ (M i).edges.filter (fun e => e.card = 2), |pairEdgeCorr C i e| := by
          rw [Finset.sum_add_distrib, Finset.sum_filter]
      _ ≤ (∑ u : P, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)|) +
          ∑ e ∈ (M i).edges.filter (fun e => e.card = 2), |pairEdgeCorr C i e| := by
          gcongr
          have hbi : ∑ e ∈ (M i).edges,
              ∑ u ∈ e, |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)| =
              ∑ u ∈ (M i).edges.biUnion id,
                |𝔼 x : ι → Bool, signVal (x i) * signVal (C x u)| :=
            (Finset.sum_biUnion fun a ha b hb hab => (M i).pairwiseDisjoint ha hb hab).symm
          rw [hbi]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  have htotal := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper_i i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at htotal
  have hpars := sum_abs_single_corr_le C
  have hmul : (Fintype.card P : ℝ) * (2 * η * α * Fintype.card ι - Real.sqrt (Fintype.card ι)) ≤
      (Fintype.card P : ℝ) * ∑ i : ι, (Fintype.card P : ℝ)⁻¹ *
        ∑ e ∈ (M i).edges.filter (fun e => e.card = 2), |pairEdgeCorr C i e| := by
    have hsum_mul : (Fintype.card P : ℝ) * ∑ i : ι, (Fintype.card P : ℝ)⁻¹ *
          ∑ e ∈ (M i).edges.filter (fun e => e.card = 2), |pairEdgeCorr C i e| =
        ∑ i : ι, ∑ e ∈ (M i).edges.filter (fun e => e.card = 2), |pairEdgeCorr C i e| := by
      simp only [Finset.mul_sum, mul_inv_cancel_left₀ hcardP.ne']
    rw [hsum_mul]
    linarith
  exact le_of_mul_le_mul_left hmul hcardP

/-- **Core matching-to-QRAC inequality** (after [KerenidisDeWolf2004]): given 2-query decoding
matchings `M i` of size at least `α |P|` and accuracy `1 / 2 + η` for every message bit `i`,
`2 · (max 0 (2 η α |ι| - √|ι|))² ≤ |ι| · ln |P|`. Handles both 2-element and singleton edges. -/
theorem DecodingMatching.two_mul_sq_le_card_mul_log [Fintype ι] [DecidableEq ι]
    [Fintype P] [Nonempty P] {C : (ι → Bool) → P → Bool} {η α : ℝ}
    (M : ∀ i : ι, DecodingMatching C i 2 η) (hη : 0 ≤ η)
    (hsize : ∀ i, α * Fintype.card P ≤ (M i).edges.card) :
    2 * (max 0 (2 * η * α * Fintype.card ι - Real.sqrt (Fintype.card ι))) ^ 2 ≤
      (Fintype.card ι : ℝ) * Real.log (Fintype.card P) := by
  classical
  have hcardP : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let E2 (i : ι) : Finset (Finset P) := (M i).edges.filter fun e => e.card = 2
  have hE2_disj (i : ι) : ((E2 i : Set (Finset P))).PairwiseDisjoint id :=
    (M i).pairwiseDisjoint.subset (Finset.filter_subset _ _)
  have hE2_card (i : ι) : ∀ e ∈ E2 i, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  let σ (i : ι) (e : Finset P) : ℝ := if 0 ≤ pairEdgeCorr C i e then 1 else -1
  have hσ_sq (i : ι) (e : Finset P) (_ : e ∈ E2 i) : σ i e ^ 2 = 1 := by
    simp only [σ]; split_ifs <;> norm_num
  let Q (i : ι) : POVM Bool P := matchingPOVM (E2 i) (hE2_disj i) (hE2_card i) (σ i) (hσ_sq i)
  let ρ : (ι → Bool) → Matrix P P ℂ := fun x => codewordDensity (C x)
  have hρ (x : ι → Bool) : IsDensityMatrix (ρ x) := isDensityMatrix_codewordDensity (C x)
  let γ (i : ι) : ℝ := (Fintype.card P : ℝ)⁻¹ * ∑ e ∈ E2 i, |pairEdgeCorr C i e|
  have hγ_nonneg (i : ι) : 0 ≤ γ i :=
    mul_nonneg (inv_nonneg.mpr hcardP.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hprob_eq (i : ι) : qracProb (PMF.uniformOfFintype (ι → Bool)) ρ Q i = 1 / 2 + γ i :=
    qracProb_matchingPOVM_optSigns C i (E2 i) (hE2_disj i) (hE2_card i)
  have hγ_le_half (i : ι) : γ i ≤ 1 / 2 := by
    have hle := qracProb_le_one (PMF.uniformOfFintype (ι → Bool)) hρ Q i
    rw [hprob_eq i] at hle
    linarith
  have hsum_γ : 2 * η * α * Fintype.card ι - Real.sqrt (Fintype.card ι) ≤ ∑ i : ι, γ i :=
    decodingMatching_sum_pairEdgeCorr_ge M hη hsize
  have hnayak := nayak_qrac_sum_le_logb_card hρ Q
  have hsq_sum : 2 * ∑ i : ι, γ i ^ 2 ≤ Real.log (Fintype.card P) := by
    have hmul := mul_le_mul_of_nonneg_right hnayak hlog2.le
    rw [Real.logb, div_mul_cancel₀ _ hlog2.ne', Finset.sum_mul] at hmul
    calc 2 * ∑ i : ι, γ i ^ 2
        = ∑ i : ι, 2 * γ i ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i : ι, (Real.log 2 - Real.binEntropy (1 / 2 + γ i)) :=
          Finset.sum_le_sum fun i _ => by
            have h := two_mul_sub_half_sq_le_log_two_sub_binEntropy
              (p := 1 / 2 + γ i) (by linarith [hγ_nonneg i]) (by linarith [hγ_le_half i])
            rwa [add_sub_cancel_left] at h
      _ = ∑ i : ι, (1 - Real.binEntropy (qracProb (PMF.uniformOfFintype (ι → Bool)) ρ Q i) /
            Real.log 2) * Real.log 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hprob_eq i, sub_mul, one_mul, div_mul_cancel₀ _ hlog2.ne']
      _ ≤ Real.log (Fintype.card P) := hmul
  have hcs : (∑ i : ι, γ i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, γ i ^ 2 := by
    simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := γ)
  have hmax : max 0 (2 * η * α * Fintype.card ι - Real.sqrt (Fintype.card ι)) ≤ ∑ i : ι, γ i :=
    max_le (Finset.sum_nonneg fun i _ => hγ_nonneg i) hsum_γ
  calc 2 * (max 0 (2 * η * α * Fintype.card ι - Real.sqrt (Fintype.card ι))) ^ 2
      ≤ 2 * (∑ i : ι, γ i) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hmax 2) (by norm_num)
    _ ≤ 2 * ((Fintype.card ι : ℝ) * ∑ i : ι, γ i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = (Fintype.card ι : ℝ) * (2 * ∑ i : ι, γ i ^ 2) := by ring
    _ ≤ (Fintype.card ι : ℝ) * Real.log (Fintype.card P) :=
        mul_le_mul_of_nonneg_left hsq_sum (Nat.cast_nonneg _)

/-- **Exponential length lower bound from 2-query decoding matchings** (after
[KerenidisDeWolf2004]): if every message bit `i : ι` admits a 2-query decoding matching of size at
least `α |P|` and accuracy `1 / 2 + η` (`0 < α`, `0 < η`), then whenever `1 ≤ (η α)² |ι|`,
`exp(2 η² α² |ι|) ≤ |P|`. -/
theorem DecodingMatching.exp_two_mul_le_card [Fintype ι] [DecidableEq ι]
    [Fintype P] [Nonempty P] {C : (ι → Bool) → P → Bool} {η α : ℝ}
    (M : ∀ i : ι, DecodingMatching C i 2 η) (hη : 0 < η) (hα : 0 < α)
    (hsize : ∀ i, α * Fintype.card P ≤ (M i).edges.card)
    (hk : 1 ≤ (η * α) ^ 2 * Fintype.card ι) :
    Real.exp (2 * η ^ 2 * α ^ 2 * Fintype.card ι) ≤ Fintype.card P := by
  have hk_pos : (0 : ℝ) < Fintype.card ι := by
    by_contra h
    push Not at h
    have h0 : (Fintype.card ι : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hk
    linarith
  have hηαk_nn : 0 ≤ η * α * Fintype.card ι := mul_nonneg (mul_nonneg hη.le hα.le) hk_pos.le
  have hsqrt_le : Real.sqrt (Fintype.card ι) ≤ η * α * Fintype.card ι := by
    have hsq : (Fintype.card ι : ℝ) ≤ (η * α * Fintype.card ι) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hk hk_pos.le
      rw [one_mul, mul_assoc, ← sq, ← mul_pow] at h1
      exact h1
    exact Real.sqrt_le_iff.mpr ⟨hηαk_nn, hsq⟩
  have hcore := DecodingMatching.two_mul_sq_le_card_mul_log M hη.le hsize
  have hsub : η * α * Fintype.card ι ≤
      max 0 (2 * η * α * Fintype.card ι - Real.sqrt (Fintype.card ι)) :=
    le_trans (by linarith) (le_max_right _ _)
  have hlog : 2 * η ^ 2 * α ^ 2 * Fintype.card ι ≤ Real.log (Fintype.card P) := by
    have h1 : (Fintype.card ι : ℝ) * (2 * η ^ 2 * α ^ 2 * Fintype.card ι) ≤
        (Fintype.card ι : ℝ) * Real.log (Fintype.card P) := by
      calc (Fintype.card ι : ℝ) * (2 * η ^ 2 * α ^ 2 * Fintype.card ι)
          = 2 * (η * α * Fintype.card ι) ^ 2 := by ring
        _ ≤ 2 * (max 0 (2 * η * α * Fintype.card ι - Real.sqrt (Fintype.card ι))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hηαk_nn hsub 2) (by norm_num)
        _ ≤ (Fintype.card ι : ℝ) * Real.log (Fintype.card P) := hcore
    exact le_of_mul_le_mul_left h1 hk_pos
  have hPpos : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  calc Real.exp (2 * η ^ 2 * α ^ 2 * Fintype.card ι)
      ≤ Real.exp (Real.log (Fintype.card P)) := Real.exp_le_exp.mpr hlog
    _ = Fintype.card P := Real.exp_log hPpos

/-- A code with a nonempty message space and positive-advantage decoder cannot have an empty
position set `P`. -/
private theorem nonempty_pos_of_correct [Nonempty ι] {C : (ι → Bool) → P → Bool}
    {A : LocalDecoder ι P Bool} {ε : ℝ} (hε : 0 < ε)
    (hcorr : ∀ x i, 1 / 2 + ε ≤ (decodeLaw (A i) (C x) (x i)).toReal) : Nonempty P := by
  by_contra hP
  have : IsEmpty P := not_nonempty_iff.mp hP
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let x₀ : ι → Bool := fun _ => false
  let x₁ : ι → Bool := fun _ => true
  have hCeq : C x₀ = C x₁ := funext isEmptyElim
  have h0 := hcorr x₀ i₀
  have h1 := hcorr x₁ i₀
  rw [← hCeq] at h1
  have hsum : (decodeLaw (A i₀) (C x₀) false).toReal +
      (decodeLaw (A i₀) (C x₀) true).toReal = 1 := by
    have := PMF.sum_toReal (decodeLaw (A i₀) (C x₀))
    rwa [Fintype.sum_bool, add_comm] at this
  simp only [x₀, x₁] at h0 h1
  linarith

/-- **Exponential length lower bound for `(2, c, ε)` smooth binary decoders** (after
[KerenidisDeWolf2004], [Yekhanin2012], with `ε⁴ / (8 c²)` exponent): whenever `0 < c`, `0 < ε`,
and `16 c² ≤ ε⁴ |ι|`, `exp(ε⁴ / (8 c²) · |ι|) ≤ |P|`. -/
theorem IsSmoothDecoder.exp_le_card [Fintype ι] [Fintype P] [DecidableEq P]
    {C : (ι → Bool) → P → Bool} {c ε : ℝ} {A : LocalDecoder ι P Bool}
    (hA : IsSmoothDecoder C 2 c ε A) (hc : 0 < c) (hε : 0 < ε)
    (hk : 16 * c ^ 2 ≤ ε ^ 4 * Fintype.card ι) :
    Real.exp (ε ^ 4 / (8 * c ^ 2) * Fintype.card ι) ≤ Fintype.card P := by
  classical
  have hk_ne : Fintype.card ι ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, mul_zero] at hk
    linarith [sq_pos_of_pos hc]
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hk_ne)
  have : Nonempty P := nonempty_pos_of_correct hε hA.correct
  have h2c : 0 < 2 * c := mul_pos two_pos hc
  have hM (i : ι) : ∃ M : DecodingMatching C i 2 (ε / 2),
      (ε / (2 * c)) * Fintype.card P ≤ M.edges.card := by
    obtain ⟨M, hle⟩ := hA.exists_decodingMatching hε i
    exact ⟨M, by rw [div_mul_eq_mul_div, div_le_iff₀ h2c]; linarith⟩
  choose M hMsize using hM
  have hcond : 1 ≤ ((ε / 2) * (ε / (2 * c))) ^ 2 * Fintype.card ι := by
    have h1 : ((ε / 2) * (ε / (2 * c))) ^ 2 = ε ^ 4 / (16 * c ^ 2) := by ring
    rw [h1, div_mul_eq_mul_div, one_le_div (mul_pos (by norm_num) (sq_pos_of_pos hc))]
    exact hk
  have hexp := DecodingMatching.exp_two_mul_le_card M (half_pos hε) (div_pos hε h2c) hMsize hcond
  have hcoef : 2 * (ε / 2) ^ 2 * (ε / (2 * c)) ^ 2 * Fintype.card ι =
      ε ^ 4 / (8 * c ^ 2) * Fintype.card ι := by ring
  rwa [hcoef] at hexp

/-- **Exponential length lower bound for `(2, c, ε)` smooth binary codes** (after
[KerenidisDeWolf2004], [Yekhanin2012], with `ε⁴ / (8 c²)` exponent). -/
theorem IsSmoothCode.exp_le_card [Fintype ι] [Fintype P] [DecidableEq P]
    {C : (ι → Bool) → P → Bool} {c ε : ℝ} (hC : IsSmoothCode C 2 c ε)
    (hc : 0 < c) (hε : 0 < ε) (hk : 16 * c ^ 2 ≤ ε ^ 4 * Fintype.card ι) :
    Real.exp (ε ^ 4 / (8 * c ^ 2) * Fintype.card ι) ≤ Fintype.card P := by
  obtain ⟨A, hA⟩ := isSmoothCode_iff.mp hC
  exact hA.exp_le_card hc hε hk

/-- **Exponential length lower bound for non-adaptive binary 2-query locally decodable codes**
(after [KerenidisDeWolf2004], [Yekhanin2012]): every non-adaptive binary `(2, δ, ε)` local decoder
(`0 < δ`, `0 < ε`) satisfies `exp(δ² ε⁴ / 32 · |ι|) ≤ |P|` whenever `64 ≤ δ² ε⁴ |ι|`. The
`δ² ε⁴ / 32` exponent is weaker in `(δ, ε)` than the tighter published Kerenidis–de Wolf bound. -/
theorem IsLocalDecoder.exp_le_card_of_nonadaptivePlan [Fintype ι] [Fintype P]
    {C : (ι → Bool) → P → Bool} {δ ε : ℝ} {planLaw : ι → ProbComp (NonadaptivePlan P Bool 2)}
    (hA : IsLocalDecoder C 2 δ ε fun i => nonadaptivePlan (planLaw i))
    (hδ : 0 < δ) (hε : 0 < ε) (hk : 64 ≤ δ ^ 2 * ε ^ 4 * Fintype.card ι) :
    Real.exp (δ ^ 2 * ε ^ 4 / 32 * Fintype.card ι) ≤ Fintype.card P := by
  classical
  have hsm := isSmoothDecoder_mask_nonadaptivePlan hA hδ (C fun _ => false)
  have hcond : 16 * ((2 : ℝ) / δ) ^ 2 ≤ ε ^ 4 * Fintype.card ι := by
    have h1 : 16 * ((2 : ℝ) / δ) ^ 2 = 64 / δ ^ 2 := by ring
    rw [h1, div_le_iff₀ (sq_pos_of_pos hδ)]
    linarith
  have hexp := hsm.exp_le_card (div_pos two_pos hδ) hε hcond
  simp only [Nat.cast_ofNat] at hexp
  have hcoef : ε ^ 4 / (8 * ((2 : ℝ) / δ) ^ 2) * Fintype.card ι =
      δ ^ 2 * ε ^ 4 / 32 * Fintype.card ι := by
    rw [div_pow, mul_div_assoc', div_div_eq_mul_div]
    ring
  rwa [hcoef] at hexp

/-- **Exponential length lower bound for arbitrary (possibly adaptive) binary 2-query locally
decodable codes** (after [KerenidisDeWolf2004], [Yekhanin2012]): every binary `(2, δ, ε)` locally
decodable code (`0 < δ`, `0 < ε`) satisfies `exp(δ² ε⁴ / 512 · |ι|) ≤ |P|` whenever
`1024 ≤ δ² ε⁴ |ι|`. The `δ² ε⁴ / 512` exponent is weaker in `(δ, ε)` than the tighter published
Kerenidis–de Wolf bound (losing an extra `ε²` via matching-density × bias squaring and `2⁻⁴` via
`nonadaptivize`). -/
theorem IsLocallyDecodable.exp_le_card [Fintype ι] [Fintype P]
    {C : (ι → Bool) → P → Bool} {δ ε : ℝ} (hC : IsLocallyDecodable C 2 δ ε)
    (hδ : 0 < δ) (hε : 0 < ε) (hk : 1024 ≤ δ ^ 2 * ε ^ 4 * Fintype.card ι) :
    Real.exp (δ ^ 2 * ε ^ 4 / 512 * Fintype.card ι) ≤ Fintype.card P := by
  obtain ⟨A, hA⟩ := isLocallyDecodable_iff.mp hC
  have hna := hA.nonadaptivize
  have hcond : 64 ≤ δ ^ 2 * (ε / (Fintype.card Bool : ℝ) ^ (2 - 1)) ^ 4 * Fintype.card ι := by
    simp only [Fintype.card_bool, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linarith
  have hε2 : 0 < ε / (Fintype.card Bool : ℝ) ^ (2 - 1) :=
    div_pos hε (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  have hexp := hna.exp_le_card_of_nonadaptivePlan hδ hε2 hcond
  have hcoef : δ ^ 2 * (ε / (Fintype.card Bool : ℝ) ^ (2 - 1)) ^ 4 / 32 * Fintype.card ι =
      δ ^ 2 * ε ^ 4 / 512 * Fintype.card ι := by
    simp only [Fintype.card_bool, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  rwa [hcoef] at hexp

end ExponentialBounds

/-! ### Section 4: Exact tightness of Nayak's QRAC bound on the Hadamard code -/

section HadamardTightness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Perfect matching on `ι → Bool` pairing each `u` with `u i = false` to `u + eᵢ`. -/
private noncomputable def hadamardMatchingEdges (i : ι) : Finset (Finset (ι → Bool)) :=
  (Finset.univ.filter fun u : ι → Bool => u i = false).image fun u => {u, u + Pi.single i true}

omit [Fintype ι] in
private theorem add_single_true_apply_self (i : ι) {u : ι → Bool} (huf : u i = false) :
    (u + (Pi.single i true : ι → Bool)) i = true := by
  simp only [Pi.add_apply, Pi.single_eq_same, huf]; decide

omit [Fintype ι] in
private theorem ne_add_single_true (i : ι) {u : ι → Bool} (huf : u i = false) :
    u ≠ u + (Pi.single i true : ι → Bool) := fun h => by
  have hi := congrFun h i
  rw [huf, add_single_true_apply_self i huf] at hi
  exact Bool.noConfusion hi

private theorem hadamardMatchingEdges_disjoint (i : ι) :
    ((hadamardMatchingEdges i : Set (Finset (ι → Bool)))).PairwiseDisjoint id := by
  intro e₁ he₁ e₂ he₂ hne
  obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
  obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
  have hu₁f : u₁ i = false := (Finset.mem_filter.mp hu₁).2
  have hu₂f : u₂ i = false := (Finset.mem_filter.mp hu₂).2
  have hne_u : u₁ ≠ u₂ := fun h => hne (by rw [h])
  dsimp only [Function.onFun, id]
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
  rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
  · exact hne_u h
  · have := congrFun h i; rw [hu₁f, add_single_true_apply_self i hu₂f] at this
    exact Bool.noConfusion this
  · have := congrFun h i; rw [add_single_true_apply_self i hu₁f, hu₂f] at this
    exact Bool.noConfusion this
  · exact hne_u (add_right_cancel h)

private theorem hadamardMatchingEdges_card (i : ι) :
    ∀ e ∈ hadamardMatchingEdges i, e.card = 2 := by
  intro e he
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
  exact Finset.card_pair (ne_add_single_true i (Finset.mem_filter.mp hu).2)

/-- One-query quantum POVM recovering bit `i` of `x` from `codewordDensity (hadamardCode x)` with
probability `1`. -/
noncomputable def hadamardPOVM (i : ι) : POVM Bool (ι → Bool) :=
  matchingPOVM (hadamardMatchingEdges i) (hadamardMatchingEdges_disjoint i)
    (hadamardMatchingEdges_card i) (fun _ => 1) (fun _ _ => one_pow 2)

private theorem card_hadamardMatchingEdges_mul_two (i : ι) :
    (hadamardMatchingEdges i).card * 2 = Fintype.card (ι → Bool) := by
  have hinj : Set.InjOn (fun u : ι → Bool => ({u, u + Pi.single i true} : Finset (ι → Bool)))
      (Finset.univ.filter fun u : ι → Bool => u i = false) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    have h1 : u₁ ∈ ({u₂, u₂ + Pi.single i true} : Finset (ι → Bool)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | h1
    · rfl
    · have hi := congrFun h1 i
      have hu₁f : u₁ i = false := (Finset.mem_filter.mp hu₁).2
      have hu₂f : u₂ i = false := (Finset.mem_filter.mp hu₂).2
      simp only [Pi.add_apply, Pi.single_eq_same, hu₁f, hu₂f] at hi
      exact Bool.noConfusion hi
  rw [hadamardMatchingEdges, Finset.card_image_of_injOn hinj]
  simpa only [Pi.evalAddMonoidHom_apply, Fintype.card_bool] using
    AddMonoidHom.card_filter_eq_mul_card_of_surjective (Pi.evalAddMonoidHom (fun _ : ι => Bool) i)
      (fun b => ⟨Pi.single i b, Pi.single_eq_same i b⟩) false

private theorem densityProb_hadamardPOVM_eq_one (i : ι) (x : ι → Bool) :
    (hadamardPOVM i).densityProb (codewordDensity (hadamardCode x)) (x i) = 1 := by
  rw [hadamardPOVM, densityProb_matchingPOVM_codewordDensity]
  have hterm : ∀ e ∈ hadamardMatchingEdges i,
      (1 : ℝ) * ∏ u ∈ e, signVal (hadamardCode x u) = signVal (x i) := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    rw [one_mul, Finset.prod_pair (ne_add_single_true i (Finset.mem_filter.mp hu).2),
      ← signVal_xor, ← hadamardCode_add, ← add_assoc, BitString.add_self, zero_add]
    have hlin : hadamardCode x (Pi.single i true) = x i := by
      simp only [hadamardCode, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same]; cases x i <;> decide
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hlin]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hcast : ((hadamardMatchingEdges i).card : ℝ) * 2 = Fintype.card (ι → Bool) := by
    exact_mod_cast card_hadamardMatchingEdges_mul_two i
  have hhalf : ((hadamardMatchingEdges i).card : ℝ) * (Fintype.card (ι → Bool) : ℝ)⁻¹ = 1 / 2 :=
    (mul_inv_eq_iff_eq_mul₀ hcard_pos.ne').mpr (by linarith)
  calc 1 / 2 + (Fintype.card (ι → Bool) : ℝ)⁻¹ * signVal (x i) *
        (((hadamardMatchingEdges i).card : ℝ) * signVal (x i))
      = 1 / 2 + ((hadamardMatchingEdges i).card : ℝ) * (Fintype.card (ι → Bool) : ℝ)⁻¹ *
          (signVal (x i) * signVal (x i)) := by ring
    _ = 1 := by rw [signVal_mul_self, mul_one, hhalf]; norm_num

/-- On the Hadamard code, `hadamardPOVM i` recovers every bit `x i` with exact probability `1`. -/
theorem hadamard_qracProb_eq_one (i : ι) :
    qracProb (PMF.uniformOfFintype (ι → Bool))
      (fun x : ι → Bool => codewordDensity (hadamardCode x)) hadamardPOVM i = 1 := by
  simp only [qracProb, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    densityProb_hadamardPOVM_eq_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- **Exact tightness of Nayak's QRAC bound on the Hadamard code**: both sides of
`nayak_qrac_sum_le_logb_card` equal `|ι|`. -/
theorem hadamard_nayak_qrac_eq :
    ∑ i : ι,
      (1 - Real.binEntropy
        (qracProb (PMF.uniformOfFintype (ι → Bool))
          (fun x : ι → Bool => codewordDensity (hadamardCode x)) hadamardPOVM i) /
        Real.log 2) =
      Real.logb 2 (Fintype.card (ι → Bool)) := by
  simp only [hadamard_qracProb_eq_one, Real.binEntropy_eq_zero.mpr (Or.inr rfl), zero_div,
    sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]

end HadamardTightness

end Cslib.Code
