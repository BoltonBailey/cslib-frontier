/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Defs
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.PhaseOracle
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Circuit Primitives and Wire Locality for the Subset-Preimage Verifier

Constructs the 4-copy forward-only quantum verifier circuit for the in-place permutation
subset-preimage problem [Fefferman and Kimmel][FeffermanKimmel2018], proves its well-formedness
and polynomial-time uniformity, and establishes the single-copy soundness inequality, classical
subcircuit semantics, Hadamard-tail evaluation, and orthogonal bit-projection wire-locality
machinery used by `CopySemantics.lean` and `QMAUpperBound.lean`.

## Main definitions

* `Cslib.Quantum.subsetState`, `Cslib.Quantum.preimageState`: uniform subset and preimage states.
* `Cslib.Quantum.copyWitnessWires`, `Cslib.Quantum.copyAncBase`:
  wire layout of the `10 * n + 18`-qubit verifier circuit.
* `Cslib.Quantum.copyInstructions`, `Cslib.Quantum.preimageFinalAndCodes`,
  `Cslib.Quantum.preimageVerifierInstructions`, `Cslib.Quantum.preimageVerifierDesc`: circuit
  instructions and uniform description family.
* `Cslib.Quantum.bitProj`, `Cslib.Quantum.InCopyAnc`, `Cslib.Quantum.InCopyBlock`,
  `Cslib.Quantum.AncZero`, `Cslib.Quantum.CopyTrueBranchSupport`: wire-locality and ancilla
  support predicates.
* `Cslib.Quantum.copyWitnessEmb`, `Cslib.Quantum.copyWitnessSlice`, `Cslib.Quantum.copyCoinFin`,
  `Cslib.Quantum.copyOutFin`, `Cslib.Quantum.copyWitnessBaseFin`: per-copy register embeddings and
  qubit indices.

## Main results

* `Cslib.Quantum.singleCopy_soundness_bound`: single-copy operator soundness bound `≤ (3 / 4) ‖ψ‖²`
  on any NO permutation.
* `Cslib.Quantum.preimageVerifierDesc_wellFormed`,
  `Cslib.Quantum.computableInPolyTime_preimageVerifierDesc`: well-formedness and polynomial-time
  computability of the verifier description family.
* `Cslib.Quantum.eval_hadamardTail_zero_apply`: Hadamard tail maps `|targetPrefix n⟩` to `|0^n⟩`.
* `Cslib.Quantum.copyCircuit_comm_bitProj`, `Cslib.Quantum.copyCircuit_preserves_ancZero`:
  disjoint-wire commutation and ancilla preservation across parallel verifier copies.

## Implementation notes

`copyStep12Eval` and `copyStep34Circuit` factor out the repeated subcircuit expressions so
downstream single-copy and four-copy lemmas avoid `let`-bound abbreviations inside theorem
statements. Ancilla range predicates are packaged in `InCopyAnc` and `CopyTrueBranchSupport` to
eliminate nested conjunction projections.

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Uniform subset states and single-copy soundness inequality -/

/-- Uniform superposition `|S⟩ = |S|^{-1/2} ∑_{x ∈ S} |x⟩` over a subset `S ⊆ {0,1}^n`. -/
@[expose] noncomputable def subsetState {n : ℕ} (S : Finset (Fin n → Bool)) : Qubits n :=
  WithLp.toLp 2 fun x => if x ∈ S then (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) else 0

@[simp] theorem subsetState_apply {n : ℕ} (S : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    (subsetState S).ofLp x = if x ∈ S then (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) else 0 :=
  rfl

theorem norm_subsetState {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.Nonempty) :
    ‖subsetState S‖ = 1 := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsq : ‖subsetState S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (x : Fin n → Bool) :
        ‖(subsetState S).ofLp x‖ ^ 2 = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
      simp only [subsetState_apply]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hpos.le]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (subsetState S)]

/-- The uniform preimage witness state `|S_pre(σ)⟩ = 2^{-(n - n/2)/2} ∑_{σ(x) ∈ T} |x⟩`. -/
@[expose] noncomputable def preimageState {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) : Qubits n :=
  subsetState (preimageSet σ)

theorem norm_preimageState {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) :
    ‖preimageState σ‖ = 1 := by
  have hne : (preimageSet σ).Nonempty := Finset.card_pos.mp (by
    rw [card_preimageSet]
    positivity)
  exact norm_subsetState hne

/-- Exact soundness algebra lemma: if `‖u‖² ≤ 1 / 4` and `‖v‖² ≤ 1 - ‖u‖²` with `u ⊥ v` (encoded
via Cauchy–Schwarz norms `a, b, p`), then `(1/2)(a² + (√p·a + √(1-p)·b)²) ≤ (3/4)(a² + b²)`. -/
private theorem half_add_sq_le_three_fourths {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp4 : p ≤ 1 / 4) :
    (1 / 2 : ℝ) * (a ^ 2 + (Real.sqrt p * a + Real.sqrt (1 - p) * b) ^ 2) ≤
      (3 / 4 : ℝ) * (a ^ 2 + b ^ 2) := by
  have hp1 : 0 ≤ 1 - p := by linarith
  have h1 : 0 ≤ 1 / 2 - p := by linarith
  have h2 : 0 ≤ 1 / 2 + p := by linarith
  have hmul : Real.sqrt p * Real.sqrt (1 - p) ≤ Real.sqrt (1 / 2 - p) * Real.sqrt (1 / 2 + p) := by
    rw [← Real.sqrt_mul hp0, ← Real.sqrt_mul h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hcross : 2 * (Real.sqrt p * Real.sqrt (1 - p)) * (a * b) ≤
      2 * (Real.sqrt (1 / 2 - p) * Real.sqrt (1 / 2 + p)) * (a * b) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) (mul_nonneg ha hb)
  nlinarith [Real.sq_sqrt hp0, Real.sq_sqrt hp1, Real.sq_sqrt h1, Real.sq_sqrt h2,
    sq_nonneg (Real.sqrt (1 / 2 - p) * a - Real.sqrt (1 / 2 + p) * b)]

/-- Single-copy operator bound: for any NO permutation `σ` and any (not necessarily unit) vector
`ψ : Qubits n`, `(1/2) ∑_{x ∈ halfZero n} ‖ψ_x‖² + (1/2) |⟨preimageState σ, ψ⟩|² ≤ (3/4) ‖ψ‖²`. -/
theorem singleCopy_soundness_bound {n : ℕ} {σ : Equiv.Perm (Fin n → Bool)}
    (hno : IsNoPreimagePerm σ) (ψ : Qubits n) :
    (1 / 2 : ℝ) * (∑ x ∈ halfZero n, ‖ψ.ofLp x‖ ^ 2) +
      (1 / 2 : ℝ) * ‖inner ℂ (preimageState σ) ψ‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖ψ‖ ^ 2 := by
  let S₀ := halfZero n
  let a : ℝ := Real.sqrt (∑ x ∈ S₀, ‖ψ.ofLp x‖ ^ 2)
  let b : ℝ := Real.sqrt (∑ x ∈ S₀ᶜ, ‖ψ.ofLp x‖ ^ 2)
  have ha2 : a ^ 2 = ∑ x ∈ S₀, ‖ψ.ofLp x‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb2 : b ^ 2 = ∑ x ∈ S₀ᶜ, ‖ψ.ofLp x‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hab2 : a ^ 2 + b ^ 2 = ‖ψ‖ ^ 2 := by
    rw [ha2, hb2, Finset.sum_add_sum_compl, EuclideanSpace.norm_sq_eq]
  let p : ℝ := ∑ x ∈ S₀, ‖(preimageState σ).ofLp x‖ ^ 2
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos_card : (0 : ℝ) < (targetPrefix n).card := by
    rw [card_targetPrefix]
    positivity
  have hp_val : p = ((preimageSet σ ∩ halfZero n).card : ℝ) / ((targetPrefix n).card : ℝ) := by
    have hterm (x : Fin n → Bool) :
        ‖(preimageState σ).ofLp x‖ ^ 2 =
          if x ∈ preimageSet σ then ((targetPrefix n).card : ℝ)⁻¹ else 0 := by
      simp only [preimageState, subsetState_apply, card_preimageSet, card_targetPrefix]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt (by positivity)]
      · simp
    simp only [p, S₀, hterm, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
      Finset.inter_comm]
  have hp4 : p ≤ 1 / 4 := by
    rw [hp_val, div_le_iff₀ hpos_card]
    unfold IsNoPreimagePerm at hno
    cast_linarith
  have h1p : ∑ x ∈ S₀ᶜ, ‖(preimageState σ).ofLp x‖ ^ 2 = 1 - p := by
    have htot : ∑ x ∈ S₀, ‖(preimageState σ).ofLp x‖ ^ 2 +
        ∑ x ∈ S₀ᶜ, ‖(preimageState σ).ofLp x‖ ^ 2 = 1 := by
      rw [Finset.sum_add_sum_compl, ← EuclideanSpace.norm_sq_eq, norm_preimageState, one_pow]
    linarith
  have hcs (A : Finset (Fin n → Bool)) :
      ‖∑ x ∈ A, star ((preimageState σ).ofLp x) * ψ.ofLp x‖ ≤
        Real.sqrt (∑ x ∈ A, ‖(preimageState σ).ofLp x‖ ^ 2) *
          Real.sqrt (∑ x ∈ A, ‖ψ.ofLp x‖ ^ 2) := by
    have h1 : ‖∑ x ∈ A, star ((preimageState σ).ofLp x) * ψ.ofLp x‖ ≤
        ∑ x ∈ A, ‖(preimageState σ).ofLp x‖ * ‖ψ.ofLp x‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by rw [norm_mul, norm_star])
    refine h1.trans ?_
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq A
      (fun x => ‖(preimageState σ).ofLp x‖) (fun x => ‖ψ.ofLp x‖)
    nlinarith [Finset.sum_nonneg (s := A) fun x _ =>
        mul_nonneg (norm_nonneg ((preimageState σ).ofLp x)) (norm_nonneg (ψ.ofLp x)),
      mul_nonneg (Real.sqrt_nonneg (∑ x ∈ A, ‖(preimageState σ).ofLp x‖ ^ 2))
        (Real.sqrt_nonneg (∑ x ∈ A, ‖ψ.ofLp x‖ ^ 2)),
      Real.sq_sqrt (Finset.sum_nonneg (s := A) fun x _ => sq_nonneg ‖(preimageState σ).ofLp x‖),
      Real.sq_sqrt (Finset.sum_nonneg (s := A) fun x _ => sq_nonneg ‖ψ.ofLp x‖),
      mul_pow (Real.sqrt (∑ x ∈ A, ‖(preimageState σ).ofLp x‖ ^ 2))
        (Real.sqrt (∑ x ∈ A, ‖ψ.ofLp x‖ ^ 2)) 2]
  have hinner : ‖inner ℂ (preimageState σ) ψ‖ ≤ Real.sqrt p * a + Real.sqrt (1 - p) * b := by
    rw [PiLp.inner_apply, ← Finset.sum_add_sum_compl S₀]
    simp only [RCLike.inner_apply', ← RCLike.star_def]
    refine (norm_add_le _ _).trans ?_
    linarith [hcs S₀, h1p ▸ hcs S₀ᶜ]
  have hinner_sq := pow_le_pow_left₀ (norm_nonneg _) hinner 2
  have hmain := half_add_sq_le_three_fourths (a := a) (b := b)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hp0 hp4
  change (1 / 2 : ℝ) * (∑ x ∈ S₀, ‖ψ.ofLp x‖ ^ 2) + _ ≤ _
  linarith

/-! ### Circuit building blocks for the 4-copy forward-only verifier -/

/-- Witness wire list `[n + r * n, …, n + r * n + n - 1]` for copy `r ∈ {0, 1, 2, 3}`. -/
@[expose] def copyWitnessWires (n r : ℕ) : List ℕ :=
  (List.range n).map fun i => n + r * n + i

/-- Base ancilla index `6 * n + 1 + r * (n + 3)` for copy `r ∈ {0, 1, 2, 3}`. -/
@[expose] def copyAncBase (n r : ℕ) : ℕ :=
  6 * n + 1 + r * (n + 3)

/-- Gate codes testing `coin = false ∧ w_0 = false` into `out` (restoring `coin` and `w_0`). -/
@[expose] def copyHalfZeroTestCodes (w0 coin out : ℕ) : List GateCode :=
  [⟨false, coin, []⟩, ⟨false, w0, []⟩, ⟨false, out, [coin, w0]⟩,
   ⟨false, w0, []⟩, ⟨false, coin, []⟩]

/-- Gate codes testing `coin = true ∧ (W = 0^n)` into `out` using `zeroTestCodes` on
`zbase .. zbase + n`. -/
@[expose] def copyZeroTestToOutCodes (n r : ℕ) : List GateCode :=
  GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2) ++
    [⟨false, copyAncBase n r + 1, [copyAncBase n r, copyAncBase n r + 2]⟩]

/-- Unitary-oracle instructions for a single copy `r ∈ {0, 1, 2, 3}` (1 uncontrolled forward query):
1. `H` on `coin`,
2. set `out := (coin == false && w_0 == false)`,
3. forward uncontrolled query `P_σ` on `copyWitnessWires n r`,
4. Hadamard layer on the last `n - n / 2` qubits of `copyWitnessWires n r`,
5. test `W = 0^n` into `zbase` and XOR `coin && zflag` into `out`. -/
@[expose] def copyInstructions (n r : ℕ) : UnitaryOracleCircuit :=
  let wBase := n + r * n
  let coin := copyAncBase n r
  let out := copyAncBase n r + 1
  ([ GateCode.mk true coin [] ] ++ copyHalfZeroTestCodes wBase coin out).map
      (fun g => UnitaryOracleGateCode.gate ⟨false, g⟩) ++
    [ UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩ ] ++
    (hadamardCodes (wBase + n / 2) (n - n / 2) ++ copyZeroTestToOutCodes n r).map
      (fun g => UnitaryOracleGateCode.gate ⟨false, g⟩)

/-- Classical suffix computing `x.all id ∧ out(0) ∧ out(1) ∧ out(2) ∧ out(3)` into
`10 * n + 17` and swapping into output qubit `0`. -/
@[expose] def preimageFinalAndCodes (n : ℕ) : List GateCode :=
  let fb := 10 * n + 13
  [ ⟨false, fb, [6 * n, copyAncBase n 0 + 1]⟩,
    ⟨false, fb + 1, [fb, copyAncBase n 1 + 1]⟩,
    ⟨false, fb + 2, [fb + 1, copyAncBase n 2 + 1]⟩,
    ⟨false, fb + 3, [fb + 2, copyAncBase n 3 + 1]⟩ ] ++
    GateCode.swapWireCodes 0 (fb + 3)

/-- Full 4-copy forward-only instruction list for input length `n`. -/
@[expose] def preimageVerifierInstructions (n : ℕ) : UnitaryOracleCircuit :=
  (GateCode.checkAllTrueCodes (5 * n) n).map (fun g => UnitaryOracleGateCode.gate ⟨false, g⟩) ++
    copyInstructions n 0 ++ copyInstructions n 1 ++
    copyInstructions n 2 ++ copyInstructions n 3 ++
    (preimageFinalAndCodes n).map (fun g => UnitaryOracleGateCode.gate ⟨false, g⟩)

/-- Uniform unitary-oracle verifier circuit description for input length `ℓ`. -/
@[expose] def preimageVerifierDesc (ℓ : ℕ) : UnitaryOracleCircuitDescription :=
  if ℓ = 0 then
    { width := 1, witnessLength := 0, instructions := [] }
  else if ℓ < 6 then
    { width := ℓ + 1, witnessLength := 0,
      instructions := (GateCode.swapWireCodes 0 ℓ).map fun g =>
        UnitaryOracleGateCode.gate ⟨false, g⟩ }
  else
    { width := 10 * ℓ + 18, witnessLength := 4 * ℓ,
      instructions := preimageVerifierInstructions ℓ }

/-! ### Classicality, well-formedness, and polynomial-time uniformity -/

theorem isClassical_copyHalfZeroTestCodes {W w0 coin out : ℕ}
    (hw0 : w0 < W) (hcoin : coin < W) (hout : out < W)
    (hne1 : coin ≠ out) (hne2 : w0 ≠ out) (hne3 : coin ≠ w0) :
    GateCode.IsClassical W (copyHalfZeroTestCodes w0 coin out) := by
  intro g hg
  simp only [copyHalfZeroTestCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, by simp, by simp, by simp [hcoin]⟩
  · exact ⟨rfl, by simp, by simp, by simp [hw0]⟩
  · exact ⟨rfl, by simp, by simp [hne1.symm, hne2.symm, hne3], by simp [hout, hcoin, hw0]⟩
  · exact ⟨rfl, by simp, by simp, by simp [hw0]⟩
  · exact ⟨rfl, by simp, by simp, by simp [hcoin]⟩

theorem isClassical_copyZeroTestToOutCodes (n : ℕ) {r : ℕ} (hr : r < 4) :
    GateCode.IsClassical (10 * n + 18) (copyZeroTestToOutCodes n r) := by
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hr2 : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
  refine GateCode.IsClassical.append.mpr ⟨GateCode.isClassical_zeroTestCodes ?_ ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hi
    simp only [copyAncBase]
    omega
  · simp only [copyWitnessWires, List.length_map, List.length_range, copyAncBase]
    omega
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp, by simp, fun q hq => by
      simp only [copyAncBase, List.mem_cons, List.not_mem_nil, or_false] at hq
      omega⟩

theorem isClassical_preimageFinalAndCodes (n : ℕ) :
    GateCode.IsClassical (10 * n + 18) (preimageFinalAndCodes n) := by
  refine GateCode.IsClassical.append.mpr ⟨?_,
    GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega)⟩
  intro g hg
  simp only [copyAncBase, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by simp, by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
          List.nodup_nil, and_true]
        omega,
      fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        omega⟩

private theorem copyInstructions_wellFormed {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4) :
    ∀ g ∈ copyInstructions n r, g.WellFormed (10 * n + 18) := by
  intro g hg
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hr2 : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
  unfold copyInstructions at hg
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with (⟨gc, hgc, rfl⟩ | rfl) | ⟨gc, hgc, rfl⟩
  · rcases hgc with rfl | hgc
    · exact ⟨by simp only [copyAncBase]; omega, rfl⟩
    · exact (isClassical_copyHalfZeroTestCodes (w0 := n + r * n) (coin := copyAncBase n r)
        (out := copyAncBase n r + 1) (by omega) (by simp only [copyAncBase]; omega)
        (by simp only [copyAncBase]; omega) (by omega) (by simp only [copyAncBase]; omega)
        (by simp only [copyAncBase]; omega) gc hgc).2
  · refine ⟨List.nodup_range.map (fun _ _ h => by omega), fun w hw => ?_, fun _ hc => by cases hc⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    rw [List.mem_range] at hi
    omega
  · rcases hgc with hgc | hgc
    · exact wellFormed_hadamardCodes (by omega) gc hgc
    · exact (isClassical_copyZeroTestToOutCodes n hr gc hgc).2

theorem preimageVerifierDesc_wellFormed (ℓ : ℕ) :
    (preimageVerifierDesc ℓ).WellFormed ℓ := by
  unfold preimageVerifierDesc
  split_ifs with h0 hlt
  · subst h0
    exact ⟨by simp, by simp, fun _ h => by cases h⟩
  · refine ⟨by simp, by simp, fun g hg => ?_⟩
    obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
    exact (GateCode.isClassical_swapWireCodes (by omega) (by dsimp; omega)
      (by dsimp; omega) gc hgc).2
  · have h6 : 6 ≤ ℓ := by omega
    refine ⟨by dsimp; omega, by dsimp; omega, fun g hg => ?_⟩
    dsimp only at hg
    unfold preimageVerifierInstructions at hg
    simp only [List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
      exact (GateCode.isClassical_checkAllTrueCodes (by omega) (by dsimp; omega) gc hgc).2
    · exact copyInstructions_wellFormed h6 (by omega) g hg
    · exact copyInstructions_wellFormed h6 (by omega) g hg
    · exact copyInstructions_wellFormed h6 (by omega) g hg
    · exact copyInstructions_wellFormed h6 (by omega) g hg
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
      exact (isClassical_preimageFinalAndCodes ℓ gc hgc).2

private theorem computableInPolyTime_copyInstructions (r : ℕ) :
    ComputableInPolyTime (fun n : ℕ => copyInstructions n r)
      encUnary (encList encUnitaryOracleGateCode) := by
  open scoped UnitaryOracleQueryCode in
  have hdiv2 : ComputableInPolyTime (fun n : ℕ => n / 2) encUnary encUnary := by
    polytime
  have hsub2 : ComputableInPolyTime (fun n : ℕ => n - n / 2) encUnary encUnary :=
    ComputableInPolyTime.unary_sub' (by fun_prop) hdiv2
  have hwires : ComputableInPolyTime (fun n : ℕ => copyWitnessWires n r)
      encUnary (encList encUnary) := by
    unfold copyWitnessWires
    fun_prop
  have hanc : ComputableInPolyTime (fun n : ℕ => copyAncBase n r) encUnary encUnary := by
    unfold copyAncBase
    fun_prop
  have hhz : ComputableInPolyTime
      (fun n : ℕ => copyHalfZeroTestCodes (n + r * n) (copyAncBase n r) (copyAncBase n r + 1))
      encUnary (encList encGateCode) := by
    unfold copyHalfZeroTestCodes
    fun_prop
  have hpart1 : ComputableInPolyTime
      (fun n : ℕ => (⟨true, copyAncBase n r, []⟩ ::
        copyHalfZeroTestCodes (n + r * n) (copyAncBase n r) (copyAncBase n r + 1)).map
          (fun g => UnitaryOracleGateCode.gate ⟨false, g⟩))
      encUnary (encList encUnitaryOracleGateCode) := by fun_prop
  have hpart2 : ComputableInPolyTime
      (fun n : ℕ => [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩])
      encUnary (encList encUnitaryOracleGateCode) := by fun_prop
  have hhad : ComputableInPolyTime
      (fun n : ℕ => hadamardCodes (n + r * n + n / 2) (n - n / 2))
      encUnary (encList encGateCode) :=
    computableInPolyTime_hadamardCodes (by fun_prop) hsub2
  have hzt : ComputableInPolyTime (fun n : ℕ => copyZeroTestToOutCodes n r)
      encUnary (encList encGateCode) := by
    unfold copyZeroTestToOutCodes
    have hz0 : ComputableInPolyTime
        (fun n : ℕ => GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2))
        encUnary (encList encGateCode) :=
      GateCode.computableInPolyTime_zeroTestCodes hwires (by fun_prop)
    fun_prop
  have hpart3 : ComputableInPolyTime
      (fun n : ℕ => (hadamardCodes (n + r * n + n / 2) (n - n / 2) ++
        copyZeroTestToOutCodes n r).map (fun g => UnitaryOracleGateCode.gate ⟨false, g⟩))
      encUnary (encList encUnitaryOracleGateCode) := by fun_prop
  unfold copyInstructions
  dsimp only
  fun_prop

open scoped UnitaryOracleCircuitDescription in
theorem computableInPolyTime_preimageVerifierDesc :
    ComputableInPolyTime preimageVerifierDesc encUnary encUnitaryOracleCircuitDescription := by
  have hcheck : ComputableInPolyTime (fun n => GateCode.checkAllTrueCodes (5 * n) n)
      encUnary (encList encGateCode) := by
    unfold GateCode.checkAllTrueCodes
    fun_prop
  have hfin : ComputableInPolyTime preimageFinalAndCodes encUnary (encList encGateCode) := by
    unfold preimageFinalAndCodes copyAncBase GateCode.swapWireCodes
    fun_prop
  have h0 := computableInPolyTime_copyInstructions 0
  have h1 := computableInPolyTime_copyInstructions 1
  have h2 := computableInPolyTime_copyInstructions 2
  have h3 := computableInPolyTime_copyInstructions 3
  have hinst : ComputableInPolyTime preimageVerifierInstructions
      encUnary (encList encUnitaryOracleGateCode) := by
    polytime [preimageVerifierInstructions]
  polytime [preimageVerifierDesc, GateCode.swapWireCodes]

/-! ### Classical step and Hadamard-layer semantics -/

/-- Reading a bit after a single classical NOT gate `(false, t, [])`. -/
private theorem readBit_classicalStep_not {W t : ℕ} (ht : t < W) (s : Fin W → Bool) (q : ℕ) :
    readBit (GateCode.classicalStep ⟨false, t, []⟩ s) q =
      if q = t then !readBit s q else readBit s q := by
  rw [GateCode.readBit_classicalStep]
  by_cases hq : q = t
  · subst hq
    simp [ht]
  · simp [hq]

/-- Reading a bit after a single Toffoli gate `(false, t, [c1, c2])`. -/
theorem readBit_classicalStep_toffoli {W t c1 c2 : ℕ} (ht : t < W) (s : Fin W → Bool) (q : ℕ) :
    readBit (GateCode.classicalStep ⟨false, t, [c1, c2]⟩ s) q =
      if q = t then readBit s q ^^ (readBit s c1 && readBit s c2) else readBit s q := by
  rw [GateCode.readBit_classicalStep]
  by_cases hq : q = t
  · subst hq
    simp [ht]
  · simp [hq]

/-- Action of `copyHalfZeroTestCodes w0 coin out` on any basis string. -/
theorem readBit_classicalRun_copyHalfZeroTestCodes {W w0 coin out : ℕ}
    (hw0 : w0 < W) (hcoin : coin < W) (hout : out < W)
    (hne1 : coin ≠ out) (hne2 : w0 ≠ out) (hne3 : coin ≠ w0) (z : Fin W → Bool) :
    readBit (GateCode.classicalRun (copyHalfZeroTestCodes w0 coin out) z) out =
        (readBit z out ^^ (!readBit z coin && !readBit z w0)) ∧
      ∀ q, q ≠ out →
        readBit (GateCode.classicalRun (copyHalfZeroTestCodes w0 coin out) z) q = readBit z q := by
  have h1 := readBit_classicalStep_not hcoin
  have h2 := readBit_classicalStep_not hw0
  have h3 := readBit_classicalStep_toffoli (c1 := coin) (c2 := w0) hout
  simp only [copyHalfZeroTestCodes, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
  refine ⟨?_, fun q hq => ?_⟩
  · simp [h1, h2, h3, hne1.symm, hne2.symm, hne3, hne3.symm]
  · by_cases hqc : q = coin
    · subst hqc
      simp [h1, h2, h3, hne1, hne3]
    · by_cases hqw : q = w0
      · subst hqw
        simp [h1, h2, h3, hne2, hne3.symm]
      · simp [h1, h2, h3, hq, hqc, hqw]

/-- Action of `preimageFinalAndCodes n` on output bit `0` when scratch `10*n+13..10*n+16` start
at `false`. -/
theorem readBit_preimageFinalAndCodes_zero {n : ℕ}
    (z : Fin (10 * n + 18) → Bool)
    (hzero : ∀ j < 4, readBit z (10 * n + 13 + j) = false) :
    (GateCode.classicalRun (preimageFinalAndCodes n) z) ⟨0, by omega⟩ =
      (readBit z (6 * n) &&
        readBit z (copyAncBase n 0 + 1) &&
        readBit z (copyAncBase n 1 + 1) &&
        readBit z (copyAncBase n 2 + 1) &&
        readBit z (copyAncBase n 3 + 1)) := by
  let W := 10 * n + 18
  let fb := 10 * n + 13
  rw [preimageFinalAndCodes, GateCode.classicalRun_append]
  set y1 := GateCode.classicalStep ⟨false, fb, [6 * n, copyAncBase n 0 + 1]⟩ z
  set y2 := GateCode.classicalStep ⟨false, fb + 1, [fb, copyAncBase n 1 + 1]⟩ y1
  set y3 := GateCode.classicalStep ⟨false, fb + 2, [fb + 1, copyAncBase n 2 + 1]⟩ y2
  set y4 := GateCode.classicalStep ⟨false, fb + 3, [fb + 2, copyAncBase n 3 + 1]⟩ y3
  have hy_eq : GateCode.classicalRun
      [ ⟨false, fb, [6 * n, copyAncBase n 0 + 1]⟩,
        ⟨false, fb + 1, [fb, copyAncBase n 1 + 1]⟩,
        ⟨false, fb + 2, [fb + 1, copyAncBase n 2 + 1]⟩,
        ⟨false, fb + 3, [fb + 2, copyAncBase n 3 + 1]⟩ ] z = y4 := rfl
  rw [hy_eq]
  have hswap := GateCode.readBit_classicalRun_swapWireCodes (width := W)
    (by omega : 0 ≠ fb + 3) (by omega : 0 < W) (by omega : fb + 3 < W) y4
  rw [readBit_of_lt _ (by omega : 0 < W)] at hswap
  refine hswap.trans ?_
  have hhit {t c1 c2 : ℕ} (ht : t < W) (s : Fin W → Bool) :
      readBit (GateCode.classicalStep ⟨false, t, [c1, c2]⟩ s) t =
        (readBit s t ^^ (readBit s c1 && readBit s c2)) := by
    rw [readBit_classicalStep_toffoli ht, ite_eq_left rfl]
  have hoth {t c1 c2 q : ℕ} (ht : t < W) (hq : q ≠ t) (s : Fin W → Bool) :
      readBit (GateCode.classicalStep ⟨false, t, [c1, c2]⟩ s) q = readBit s q := by
    rw [readBit_classicalStep_toffoli ht, ite_eq_right hq]
  have ha (r : ℕ) (hr : r < 4) : copyAncBase n r + 1 < fb := by
    have : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
    simp only [copyAncBase, fb]
    omega
  have hlt (q : ℕ) (hq : q < fb) :
      readBit y3 q = readBit z q ∧ readBit y2 q = readBit z q ∧ readBit y1 q = readBit z q := by
    have h1 : readBit y1 q = readBit z q := hoth (by omega) (by omega) z
    have h2 : readBit y2 q = readBit z q := (hoth (by omega) (by omega) y1).trans h1
    exact ⟨(hoth (by omega) (by omega) y2).trans h2, h2, h1⟩
  have hy1 : readBit y1 fb = (readBit z (6 * n) && readBit z (copyAncBase n 0 + 1)) := by
    rw [hhit (by omega), hzero 0 (by omega), Bool.false_xor]
  have hy2 : readBit y2 (fb + 1) = (readBit y1 fb && readBit z (copyAncBase n 1 + 1)) := by
    rw [hhit (by omega), hoth (by omega) (by omega), hzero 1 (by omega), Bool.false_xor,
      (hlt _ (ha 1 (by omega))).2.2]
  have hy3 : readBit y3 (fb + 2) = (readBit y2 (fb + 1) && readBit z (copyAncBase n 2 + 1)) := by
    rw [hhit (by omega), hoth (by omega) (by omega), hoth (by omega) (by omega),
      hzero 2 (by omega), Bool.false_xor, (hlt _ (ha 2 (by omega))).2.1]
  rw [hhit (by omega), hoth (by omega) (by omega), hoth (by omega) (by omega),
    hoth (by omega) (by omega), hzero 3 (by omega), Bool.false_xor,
    (hlt _ (ha 3 (by omega))).1, hy3, hy2, hy1]

/-- Single-qubit Hadamard evaluation at a basis string `y` with `y k = false`. -/
theorem eval_singleHadamard_apply_false {W : ℕ} (k : Fin W) (ψ : Qubits W)
    (y : Fin W → Bool) (hyk : y k = false) :
    ((Circuit.ofCodes W [⟨true, k.val, []⟩]).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp y + ψ.ofLp (Function.update y k true)) := by
  set e : Fin 1 ↪ Fin W := ⟨![k], fun i j _ => Subsingleton.elim i j⟩
  have hcode : Circuit.ofCodes W [⟨true, k.val, []⟩] = [⟨1, Gate.hadamard, e⟩] := by
    simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, GateCode.toPlacedGate?,
      dite_eq_left k.isLt]
    rfl
  rw [hcode, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, unitaryEquiv_apply, mulVec,
    dotProduct]
  set y1 := Function.update y k true
  have hne : y ≠ y1 := fun h => by
    have hk := congrFun h k
    simp [y1, hyk] at hk
  have hzero : ∀ x : Fin W → Bool, x ∉ ({y, y1} : Finset (Fin W → Bool)) →
      (PlacedGate.matrix ⟨1, Gate.hadamard, e⟩ : Matrix _ _ ℂ) y x * ψ.ofLp x = 0 := by
    intro x hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    rw [PlacedGate.matrix_apply]
    split_ifs with hoff
    · exfalso
      have hxoff : ∀ j, j ≠ k → x j = y j := fun j hjk =>
        (hoff j fun ⟨i, hi⟩ => hjk (Subsingleton.elim i 0 ▸ hi).symm).symm
      cases hxk : x k
      · exact hx.1 (funext fun j => by by_cases hjk : j = k <;> simp [hjk, hxk, hyk, hxoff])
      · exact hx.2 (funext fun j => by by_cases hjk : j = k <;> simp [y1, hjk, hxk, hxoff])
    · rw [zero_mul]
  have hmat {x' : Fin W → Bool} (hoff : ∀ j, (¬∃ i : Fin 1, e i = j) → y j = x' j) :
      (PlacedGate.matrix ⟨1, Gate.hadamard, e⟩ : Matrix _ _ ℂ) y x' =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [PlacedGate.matrix_apply, ite_eq_left hoff, Gate.hadamard_apply]
    simp [show y (e 0) = false from hyk]
  rw [← Finset.sum_subset (Finset.subset_univ ({y, y1} : Finset _)) (fun x _ hx => hzero x hx),
    Finset.sum_pair hne, hmat (fun _ _ => rfl),
    hmat (fun j hj => by simp [y1, Function.update_of_ne (fun h : j = k => hj ⟨0, h.symm⟩)])]
  ring

/-- Action of `hadamardCodes o p` at any basis string `y` that is `false` on `o .. o + p - 1`. -/
private theorem eval_hadamardCodes_apply_zero {W o p : ℕ} (h : o + p ≤ W) (φ : Qubits W)
    (y : Fin W → Bool) (hy : ∀ i : Fin p, y (blockEmb o h i) = false) :
    (Circuit.eval (Circuit.ofCodes W (hadamardCodes o p)) φ).ofLp y =
      ∑ v : Fin p → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p * φ.ofLp (glue (blockEmb o h) v y) := by
  induction p generalizing y with
  | zero =>
    have hg (v : Fin 0 → Bool) : glue (blockEmb o h) v y = y :=
      funext fun j => by rw [glue_blockEmb_apply, dite_eq_right (by omega)]
    simp [hadamardCodes, hg]
  | succ p ih =>
    have hp : o + p ≤ W := by omega
    have hlt : o + p < W := by omega
    rw [show hadamardCodes o (p + 1) = hadamardCodes o p ++ [⟨true, o + p, []⟩] by
        simp [hadamardCodes, List.range_succ],
      Circuit.ofCodes_append, Circuit.eval_append]
    have hylast : y ⟨o + p, hlt⟩ = false := by
      simpa only [show blockEmb o h (Fin.last p) = ⟨o + p, hlt⟩ from
        Fin.ext (by simp [blockEmb_apply_val]; omega)] using hy (Fin.last p)
    have hy1 (i : Fin p) : y (blockEmb o hp i) = false := by
      simpa only [show blockEmb o h (Fin.castSucc i) = blockEmb o hp i from
        Fin.ext (by simp [blockEmb_apply_val])] using hy (Fin.castSucc i)
    have hy2 (i : Fin p) : (Function.update y ⟨o + p, hlt⟩ true) (blockEmb o hp i) = false := by
      rw [Function.update_of_ne (fun heq => by
        have := congrArg Fin.val heq
        simp only [blockEmb_apply_val] at this
        omega)]
      exact hy1 i
    rw [eval_singleHadamard_apply_false ⟨o + p, hlt⟩ _ y hylast,
      ih hp y hy1, ih hp (Function.update y ⟨o + p, hlt⟩ true) hy2, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    have hupd (r : Fin p → Bool) (c : Bool) :
        glue (blockEmb o hp) r (Function.update y ⟨o + p, hlt⟩ c) =
          glue (blockEmb o h) (Fin.snoc r c) y := by
      funext j
      by_cases hj : j.val = o + p
      · obtain rfl : j = ⟨o + p, hlt⟩ := Fin.ext hj
        rw [glue_blockEmb_apply, glue_blockEmb_apply, dite_eq_right (by omega),
          dite_eq_left (by omega), Function.update_self]
        simp [Fin.snoc]
      · rw [glue_blockEmb_apply, glue_blockEmb_apply]
        by_cases hj' : o ≤ j.val ∧ j.val < o + p
        · have hlt' : j.val - o < p := by omega
          rw [dite_eq_left hj', dite_eq_left ⟨hj'.1, by omega⟩]
          simpa using (Fin.snoc_castSucc (α := fun _ => Bool) c r ⟨j.val - o, hlt'⟩).symm
        · rw [dite_eq_right hj', dite_eq_right (by omega),
            Function.update_of_ne (fun heq => hj (congrArg Fin.val heq))]
    rw [← (Fin.snocEquiv fun _ : Fin (p + 1) => Bool).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool]
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p * φ.ofLp (glue (blockEmb o hp) r y) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p *
            φ.ofLp (glue (blockEmb o hp) r (Function.update y ⟨o + p, hlt⟩ true))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1) * φ.ofLp (glue (blockEmb o h) (Fin.snoc r true) y) +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1) * φ.ofLp (glue (blockEmb o h) (Fin.snoc r false) y)
    have hself : Function.update y ⟨o + p, hlt⟩ false = y :=
      Function.update_eq_self_iff.mpr hylast.symm
    rw [← hupd r true, ← hupd r false, hself]
    ring

/-- Hadamard layer on the last `n - n / 2` qubits of `n` qubits maps `|targetPrefix n⟩` to
`|0^n⟩`. -/
theorem eval_hadamardTail_zero_apply {W n o : ℕ} (ho : o + n ≤ W) (φ : Qubits W)
    (y : Fin W → Bool) (hy_zero : ∀ i : Fin n, y ⟨o + i.val, by omega⟩ = false) :
    (Circuit.eval (Circuit.ofCodes W (hadamardCodes (o + n / 2) (n - n / 2))) φ).ofLp y =
      ∑ v : Fin (n - n / 2) → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - n / 2) *
          φ.ofLp (glue (blockEmb (o + n / 2) (by omega)) v y) := by
  refine eval_hadamardCodes_apply_zero (by omega) φ y fun i => ?_
  have hi : n / 2 + i.val < n := by omega
  have h1 := hy_zero ⟨n / 2 + i.val, hi⟩
  have hfin : (⟨o + (n / 2 + i.val), by omega⟩ : Fin W) = blockEmb (o + n / 2) (by omega) i := by
    apply Fin.ext
    simp only [blockEmb_apply_val]
    omega
  rwa [hfin] at h1

/-! ### Wire locality, orthogonal bit projections, and per-copy register layout -/

/-- Orthogonal projection of a state onto the subspace where qubit `q` equals `b`. -/
@[expose] noncomputable def bitProj {W : ℕ} (q : Fin W) (b : Bool) (φ : Qubits W) : Qubits W :=
  WithLp.toLp 2 fun z => if z q = b then φ.ofLp z else 0

theorem bitProj_apply {W : ℕ} (q : Fin W) (b : Bool) (φ : Qubits W) (z : Fin W → Bool) :
    (bitProj q b φ).ofLp z = if z q = b then φ.ofLp z else 0 :=
  rfl

theorem bitProj_comm {W : ℕ} (q₁ q₂ : Fin W) (b₁ b₂ : Bool) (φ : Qubits W) :
    bitProj q₁ b₁ (bitProj q₂ b₂ φ) = bitProj q₂ b₂ (bitProj q₁ b₁ φ) := by
  ext z
  simp only [bitProj_apply]
  by_cases h1 : z q₁ = b₁ <;> by_cases h2 : z q₂ = b₂ <;> simp [h1, h2]

theorem norm_sq_bitProj_add_compl {W : ℕ} (q : Fin W) (φ : Qubits W) :
    ‖bitProj q true φ‖ ^ 2 + ‖bitProj q false φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases h : z q <;> simp [bitProj_apply, h]

/-- A placed gate whose wires avoid qubit `q` commutes with `bitProj q b`. -/
private theorem placedGate_eval_bitProj {W : ℕ} (g : PlacedGate W) (q : Fin W) (b : Bool)
    (hq : ∀ i, g.wires i ≠ q) (φ : Qubits W) :
    g.eval (bitProj q b φ) = bitProj q b (g.eval φ) := by
  ext y
  have hnot : ¬∃ i, g.wires i = q := fun ⟨i, hi⟩ => hq i hi
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, bitProj_apply]
  by_cases hy : y q = b
  · rw [ite_eq_left hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PlacedGate.matrix_apply]
    split_ifs with hagree hxb
    · rfl
    · exact absurd ((hagree q hnot).symm.trans hy) hxb
    all_goals simp
  · rw [ite_eq_right hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [PlacedGate.matrix_apply]
    split_ifs with hagree hxb
    · exact absurd ((hagree q hnot).trans hxb) hy
    all_goals simp

/-- A circuit whose placed gates all avoid qubit `q` commutes with `bitProj q b`. -/
theorem circuit_eval_bitProj {W : ℕ} (C : Circuit W) (q : Fin W) (b : Bool)
    (hq : ∀ g ∈ C, ∀ i, g.wires i ≠ q) (φ : Qubits W) :
    C.eval (bitProj q b φ) = bitProj q b (C.eval φ) := by
  induction C generalizing φ with
  | nil => simp
  | cons g gs ih =>
    simp only [Circuit.eval_cons]
    rw [placedGate_eval_bitProj g q b (hq g (List.mem_cons_self ..)),
      ih (fun g' hg' => hq g' (List.mem_cons_of_mem _ hg'))]

/-- Wire `q` lies in the ancilla block `[copyAncBase n r, copyAncBase n r + n + 3)` of copy `r`. -/
structure InCopyAnc (n r q : ℕ) : Prop where
  /-- Wire index is at least `copyAncBase n r`. -/
  le_wire : copyAncBase n r ≤ q
  /-- Wire index is strictly below `copyAncBase n r + n + 3`. -/
  wire_lt : q < copyAncBase n r + n + 3

/-- Whether a wire `q` belongs to the wire footprint of copy `r`: witness block
`[n + r * n, n + (r + 1) * n)` or ancilla block `InCopyAnc n r q`. -/
@[expose] def InCopyBlock (n r q : ℕ) : Prop :=
  (n + r * n ≤ q ∧ q < n + r * n + n) ∨ InCopyAnc n r q

/-- If every target and control wire of a `GateCode` satisfies `P`, then every wire of its
placed gate satisfies `P`. -/
private theorem gateCode_toPlacedGate?_wires_mem {W : ℕ} {P : ℕ → Prop} (gc : GateCode)
    (pg : PlacedGate W) (hpg : gc.toPlacedGate? W = some pg)
    (hmem : ∀ w ∈ gc.target :: gc.controls, P w) (i : Fin pg.arity) : P (pg.wires i).val := by
  rcases gc with ⟨_ | _, t, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩
  all_goals simp only [GateCode.toPlacedGate?] at hpg
  all_goals try split_ifs at hpg
  all_goals cases hpg
  all_goals fin_cases i
  all_goals first
    | exact hmem t (List.mem_cons_self ..)
    | exact hmem _ (by simp)

/-- Every wire appearing in `GateCode.andCodes cs w0` belongs either to `cs` or to
`[w0, w0 + cs.length]`. -/
private theorem andCodes_wires_mem {P : ℕ → Prop} (cs : List ℕ) (w0 : ℕ)
    (hcs : ∀ c ∈ cs, P c) :
    ∀ g ∈ GateCode.andCodes cs w0, ∀ u ∈ g.target :: g.controls,
      P u ∨ (w0 ≤ u ∧ u ≤ w0 + cs.length) := by
  induction cs generalizing w0 with
  | nil =>
    intro g hg u hu
    obtain rfl := List.mem_singleton.mp hg
    exact Or.inr (by simp [List.mem_singleton.mp hu])
  | cons c cs ih =>
    intro g hg u hu
    rcases List.mem_append.mp hg with hg | hg
    · exact (ih (w0 + 1) (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) g hg u hu).imp_right
        fun h => by simp only [List.length_cons]; omega
    · obtain rfl := List.mem_singleton.mp hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inr (by simp only [List.length_cons]; omega)
      · exact Or.inl (hcs u (List.mem_cons_self ..))
      · exact Or.inr (by simp only [List.length_cons]; omega)

/-- Every placed gate in `copyInstructions n r` acts strictly inside `InCopyBlock n r`. -/
theorem copyInstructions_wires_in_block {n r : ℕ} (hn : 0 < n)
    (U : UnitaryOracle) :
    ∀ g ∈ UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r),
      ∀ i, InCopyBlock n r (g.wires i).val := by
  set W := 10 * n + 18
  have hgate_mem (l : List GateCode) (pg : PlacedGate W)
      (hpg : pg ∈ UnitaryOracleCircuit.toCircuit W U
        (l.map fun g => UnitaryOracleGateCode.gate ⟨false, g⟩)) :
      ∃ gc ∈ l, gc.toPlacedGate? W = some pg := by
    rwa [UnitaryOracleCircuit.toCircuit_map_gateCode, Circuit.ofCodes, List.mem_filterMap] at hpg
  intro pg hpg i
  unfold copyInstructions at hpg
  rw [UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
    List.mem_append, List.mem_append] at hpg
  rcases hpg with (h1 | h2) | h3
  · obtain ⟨gc, hgc, hpg⟩ := hgate_mem _ pg h1
    refine gateCode_toPlacedGate?_wires_mem gc pg hpg (fun w hw => ?_) i
    simp only [copyHalfZeroTestCodes, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hgc
    rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        all_goals first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩
  · simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?] at h2
    split_ifs at h2 with hwf
    · obtain rfl := List.mem_singleton.mp h2
      have hlen : (copyWitnessWires n r).length = n := by simp [copyWitnessWires]
      have hi : i.val < (copyWitnessWires n r).length := i.isLt
      have hget : (copyWitnessWires n r)[i.val]'hi = n + r * n + i.val := by
        simp only [copyWitnessWires, List.getElem_map, List.getElem_range]
      refine Or.inl ?_
      rw [show (((UnitaryOracleQueryCode.mk false none
        (copyWitnessWires n r)).toPlacedGate U hwf).wires i).val =
          (copyWitnessWires n r)[i.val]'hi from rfl, hget]
      omega
    · cases h2
  · obtain ⟨gc, hgc, hpg⟩ := hgate_mem _ pg h3
    refine gateCode_toPlacedGate?_wires_mem gc pg hpg (fun w hw => ?_) i
    rcases List.mem_append.mp hgc with hgc | hgc
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hgc
      rw [List.mem_range] at hj
      obtain rfl := List.mem_singleton.mp hw
      exact Or.inl (by dsimp only; omega)
    · unfold copyZeroTestToOutCodes at hgc
      rcases List.mem_append.mp hgc with hgc | hgc
      · unfold GateCode.zeroTestCodes at hgc
        rcases List.mem_append.mp hgc with hgc | hgc
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hgc
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hj
          obtain rfl := List.mem_singleton.mp hw
          exact Or.inl (by dsimp only; omega)
        · have hmem := andCodes_wires_mem (P := fun u => n + r * n ≤ u ∧ u < n + r * n + n)
            (copyWitnessWires n r) (copyAncBase n r + 2) (fun c' hc' => by
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc'
              rw [List.mem_range] at hj
              omega) gc hgc w hw
          simp only [copyWitnessWires, List.length_map, List.length_range] at hmem
          exact hmem.imp_right fun h => ⟨by omega, by omega⟩
      · obtain rfl := List.mem_singleton.mp hgc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        all_goals exact Or.inr ⟨by omega, by omega⟩

/-- Copy `r` ancillas `[copyAncBase n r, copyAncBase n r + n + 3)` are all `false` in `φ`. -/
@[expose] def AncZero (n r : ℕ) (φ : Qubits (10 * n + 18)) : Prop :=
  ∀ z : Fin (10 * n + 18) → Bool, ∀ j : Fin (10 * n + 18),
    InCopyAnc n r j.val → z j = true → φ.ofLp z = 0

/-- Copy `r` commutes with `bitProj q b` for every qubit `q` outside `InCopyBlock n r`. -/
theorem copyCircuit_comm_bitProj {n r : ℕ} (hn : 0 < n)
    (U : UnitaryOracle) (q : Fin (10 * n + 18)) (hq : ¬InCopyBlock n r q.val)
    (b : Bool) (φ : Qubits (10 * n + 18)) :
    (UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval
        (bitProj q b φ) =
      bitProj q b
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ) :=
  circuit_eval_bitProj _ q b
    (fun g hg i hi => hq (hi ▸ copyInstructions_wires_in_block hn U g hg i)) φ

/-- When `r ≠ s` and `r < 4`, every wire in copy `s`'s ancilla block lies outside
`InCopyBlock n r`. -/
theorem not_inCopyBlock_of_anc_ne {n r s q : ℕ} (hr : r < 4)
    (hrs : r ≠ s) (hq : InCopyAnc n s q) :
    ¬InCopyBlock n r q := by
  intro hmem
  unfold InCopyBlock at hmem
  have hq1 := hq.le_wire
  have hq2 := hq.wire_lt
  unfold copyAncBase at hq1 hq2
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  rcases hmem with ⟨h1, h2⟩ | hanc
  · omega
  · have h1 := hanc.le_wire
    have h2 := hanc.wire_lt
    unfold copyAncBase at h1 h2
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · have : (r + 1) * (n + 3) ≤ s * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
      have : r * (n + 3) + (n + 3) ≤ s * (n + 3) := by linarith
      omega
    · have : (s + 1) * (n + 3) ≤ r * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
      have : s * (n + 3) + (n + 3) ≤ r * (n + 3) := by linarith
      omega

/-- Copy `r` preserves support on `z j = false` for any qubit `j` outside `InCopyBlock n r`. -/
theorem copyCircuit_preserves_bit_false {n r : ℕ} (hn : 0 < n)
    (U : UnitaryOracle) (j : Fin (10 * n + 18)) (hj : ¬InCopyBlock n r j.val)
    {φ : Qubits (10 * n + 18)} (hφ : ∀ z, z j = true → φ.ofLp z = 0) :
    ∀ z, z j = true →
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ).ofLp z =
        0 := by
  intro z hzj
  have hproj0 : bitProj j true φ = 0 := by
    ext y
    simp only [bitProj_apply, WithLp.ofLp_zero, Pi.zero_apply]
    split_ifs with hy
    · exact hφ y hy
    · rfl
  have hcomm := copyCircuit_comm_bitProj hn U j hj true φ
  rw [hproj0, map_zero] at hcomm
  have hz := congrArg (fun v : Qubits (10 * n + 18) => v.ofLp z) hcomm.symm
  simpa only [bitProj_apply, hzj, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] using hz

/-- Copy `r` preserves `AncZero n s` for every `s ≠ r` (`r < 4`). -/
theorem copyCircuit_preserves_ancZero {n r s : ℕ} (hn : 0 < n) (hr : r < 4)
    (hrs : r ≠ s) (U : UnitaryOracle) {φ : Qubits (10 * n + 18)} (hφ : AncZero n s φ) :
    AncZero n s
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ) :=
  fun z j hj hzj =>
    copyCircuit_preserves_bit_false hn U j (not_inCopyBlock_of_anc_ne hr hrs hj)
      (fun y hy => hφ y j hj hy) z hzj

/-- Embedding of copy `r`'s `n` witness qubits `[n + r * n, n + (r + 1) * n)` into
`10 * n + 18`. -/
@[expose] def copyWitnessEmb (n r : ℕ) (hr : r < 4) : Fin n ↪ Fin (10 * n + 18) :=
  blockEmb (n + r * n) (by
    have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
    omega)

/-- Witness slice of `φ` on copy `r`'s witness register `W_r` for a fixed assignment `ext` to all
remaining qubits. -/
@[expose] noncomputable def copyWitnessSlice {n r : ℕ} (hr : r < 4)
    (φ : Qubits (10 * n + 18))
    (ext : {j : Fin (10 * n + 18) // ¬∃ i, copyWitnessEmb n r hr i = j} → Bool) :
    Qubits n :=
  WithLp.toLp 2 fun x => φ.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm (x, ext))

theorem sum_norm_sq_copyWitnessSlice {n r : ℕ} (hr : r < 4) (φ : Qubits (10 * n + 18)) :
    ∑ ext, ‖copyWitnessSlice hr φ ext‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, copyWitnessSlice]
  rw [← Fintype.sum_prod_type_right
    (f := fun p : (Fin n → Bool) × _ => ‖φ.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm p)‖ ^ 2)]
  exact Fintype.sum_equiv (splitEquiv (copyWitnessEmb n r hr)).symm _ _ fun _ => rfl

/-- Helper `Fin` index for the first witness qubit `n + r * n` of copy `r` (`r < 4`). -/
@[expose] def copyWitnessBaseFin (n r : ℕ) (hr : r < 4) : Fin (10 * n + 18) :=
  ⟨n + r * n, by
    have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
    omega⟩

/-- Helper `Fin` index for `coin` of copy `r` (`r < 4`). -/
@[expose] def copyCoinFin (n r : ℕ) (hr : r < 4) : Fin (10 * n + 18) :=
  ⟨copyAncBase n r, by
    have : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
    simp only [copyAncBase]
    omega⟩

/-- Helper `Fin` index for `out` of copy `r` (`r < 4`). -/
@[expose] def copyOutFin (n r : ℕ) (hr : r < 4) : Fin (10 * n + 18) :=
  ⟨copyAncBase n r + 1, by
    have : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
    simp only [copyAncBase]
    omega⟩

theorem copyCoinFin_inCopyAnc (n r : ℕ) (hr : r < 4) :
    InCopyAnc n r (copyCoinFin n r hr).val :=
  ⟨le_rfl, by
    simp only [copyCoinFin]
    omega⟩

theorem copyOutFin_inCopyAnc (n r : ℕ) (hr : r < 4) :
    InCopyAnc n r (copyOutFin n r hr).val :=
  ⟨by
    simp only [copyOutFin]
    omega, by
    simp only [copyOutFin]
    omega⟩

/-- Evaluation of steps 1–2 (`H` on `coin` followed by `copyHalfZeroTestCodes`) of copy `r`. -/
@[expose] noncomputable def copyStep12Eval (n r : ℕ) (hr : r < 4)
    (φ : Qubits (10 * n + 18)) : Qubits (10 * n + 18) :=
  (Circuit.ofCodes (10 * n + 18)
    (copyHalfZeroTestCodes (n + r * n) (copyCoinFin n r hr).val (copyOutFin n r hr).val)).eval
      ((Circuit.ofCodes (10 * n + 18) [⟨true, (copyCoinFin n r hr).val, []⟩]).eval φ)

/-- Steps 3–4 circuit (uncontrolled forward oracle query followed by Hadamard tail) of copy `r`. -/
@[expose] noncomputable def copyStep34Circuit (n r : ℕ) (U : UnitaryOracle) :
    Circuit (10 * n + 18) :=
  UnitaryOracleCircuit.toCircuit (10 * n + 18) U
      [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩] ++
    Circuit.ofCodes (10 * n + 18) (hadamardCodes (n + r * n + n / 2) (n - n / 2))

/-- Support invariant on the `coin = true` branch after steps 3–4 of copy `r`: the state vanishes
whenever `coin = false` or any post-coin ancilla in `[copyAncBase n r + 1, copyAncBase n r + n + 3)`
is `true`. -/
structure CopyTrueBranchSupport (n r : ℕ) (hr : r < 4) (φ : Qubits (10 * n + 18)) : Prop where
  /-- Amplitudes vanish on basis states with `coin = false`. -/
  coin_false_eq_zero : ∀ z, z (copyCoinFin n r hr) = false → φ.ofLp z = 0
  /-- Amplitudes vanish whenever any post-coin ancilla bit of copy `r` is `true`. -/
  postCoin_anc_eq_zero : ∀ z (j : Fin (10 * n + 18)),
    copyAncBase n r + 1 ≤ j.val → j.val < copyAncBase n r + n + 3 → z j = true → φ.ofLp z = 0

end Cslib.Quantum
