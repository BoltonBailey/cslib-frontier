/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrProofOfKnowledge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Acceptance Game and Attacks for Schnorr Proof of Knowledge

Single-instance acceptance experiments and sharp challenge-guessing / witness-knowing attacks for
`CslibFrontier/Crypto/Computational/SchnorrProofOfKnowledge.lean`:

* `schnorrAcceptGame` specializes `acceptanceGame` for `F.schnorrFamily` against the ideal
  exact-uniform verifier challenge `PMF.uniformOfFintype (ZMod (F.order d))` and canonical-only
  `AcceptsWord` (contrast with the fair-coin `encodeSchnorrVerify`-verified experiment
  `schnorrProbAcceptExperiment`).
* The strict PPT prover `schnorrZeroGuessProver` achieves exact acceptance probability
  `(F.order d : ℝ≥0)⁻¹` on every non-identity statement `u ≠ 0`
  (`succProbability_schnorrAcceptGame_zeroGuess`), strictly positive acceptance
  probability in `schnorrProbImpersonationExperiment`
  (`pos_succProbability_schnorrProbImpersonationExperiment_zeroGuess`), and at least
  `(M : ℝ≥0)⁻¹` in `schnorrProbImpersonationGame` for every security parameter `n`
  (`inv_le_succProbability_schnorrProbImpersonationGame_zeroGuess`).
* `schnorrWitnessProver α₀` achieves exact acceptance probability `1` on `α₀ d • F.generator d`
  in both `schnorrAcceptGame` (`succProbability_schnorrAcceptGame_witness`) and
  `schnorrProbAcceptExperiment` (`succProbability_schnorrProbAcceptExperiment_witness`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrAcceptGame`: ideal-challenge canonical-word
  acceptance game on fixed `(d, u)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrZeroGuessProver`: uniform strict PPT challenge-guessing
  prover for `0`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrWitnessProver`: deterministic zero-nonce
  witness-knowing prover.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_schnorrZeroGuessProver`: uniform strict PPT certificate.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_schnorrAcceptGame_zeroGuess`: exact
  `(F.order d : ℝ≥0)⁻¹` cheating acceptance probability on `u ≠ 0`.
* `PrimeOrderGroupFamily.pos_succProbability_schnorrProbImpersonationExperiment_zeroGuess`,
  `PrimeOrderGroupFamily.inv_le_succProbability_schnorrProbImpersonationGame_zeroGuess`:
  non-vacuity and concrete lower-bound witnesses for `schnorrProbImpersonationExperiment` and
  `schnorrProbImpersonationGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_schnorrAcceptGame_witness`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_schnorrProbAcceptExperiment_witness`: exact
  `1` acceptance probability for witness-knowing provers.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- Ideal-challenge canonical-word acceptance game for Schnorr's protocol on fixed `(d, u)`
(draws challenges from `PMF.uniformOfFintype (ZMod (F.order d))` and decides `AcceptsWord`;
see `schnorrProbAcceptExperiment` for the fair-coin `encodeSchnorrVerify`-verified experiment). -/
@[expose] noncomputable def schnorrAcceptGame (d : F.Desc) (u : F.Carrier d)
    (A : MaliciousProver (ℕ × F.Desc)) (n : ℕ) : Game :=
  acceptanceGame F.schnorrFamily F.schnorrEncoding A (n, d) u
    (PMF.uniformOfFintype (ZMod (F.order d)))

/-- Challenge-guessing cheating prover for Schnorr's protocol guessing challenge `0`: commit to
`F.generator d` (`1 • g`) with empty state and always answer with `1`. -/
@[expose] def schnorrZeroGuessProver : MaliciousProver (ℕ × F.Desc) where
  commit i _ := pure (F.encode i.2 (F.generator i.2), [])
  respond _ _ _ := pure (encNat 1)

/-- `F.schnorrZeroGuessProver` is uniform strict PPT in `(n, d)` and words. -/
theorem isPPT_schnorrZeroGuessProver :
    F.schnorrZeroGuessProver.IsPPT (encProd encUnary F.encDesc) where
  commit := by
    have hcomp : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × List Bool => (F.encode p.1.2 (F.generator p.1.2), ([] : List Bool)))
        (encProd (encProd encUnary F.encDesc) encBits) (encProd encBits encBits) := by
      have hd : ComputableInPolyTime
          (fun p : (ℕ × F.Desc) × List Bool => p.1.2)
          (encProd (encProd encUnary F.encDesc) encBits) F.encDesc := by fun_prop
      exact (F.computableInPolyTime_encode_generator hd).prod (ComputableInPolyTime.const [])
    exact hcomp.isPPTOn
  respond :=
    (ComputableInPolyTime.const (α := (ℕ × F.Desc) × List Bool × List Bool)
      (encNat 1)).isPPTOn

private theorem encScalar_one (d : F.Desc) : F.encScalar d 1 = encNat 1 := by
  simp [encScalar, ZMod.val_one]

private theorem acceptsWord_zeroGuess_iff {i : ℕ × F.Desc} {u : F.Carrier i.2} (hu : u ≠ 0)
    (c : ZMod (F.order i.2)) :
    AcceptsWord F.schnorrFamily F.schnorrEncoding i u
      (F.encode i.2 (F.generator i.2)) c (encNat 1) ↔ c = 0 := by
  constructor
  · rintro ⟨t', z', ht', hz', hacc⟩
    have ht_eq : t' = F.generator i.2 := F.encode_injective i.2 ht'
    have hz_eq : z' = (1 : ZMod (F.order i.2)) :=
      (F.encScalar i.2).injective (hz'.trans (F.encScalar_one i.2).symm)
    subst ht_eq hz_eq
    have hmul : (1 : ZMod (F.order i.2)) • F.generator i.2 = F.generator i.2 + c • u := by
      simpa [schnorrFamily, schnorr_accepts_iff] using hacc
    have hcu : c • u = 0 := by
      rw [one_smul, eq_comm, add_eq_left] at hmul
      exact hmul
    rcases eq_or_ne c 0 with rfl | hc
    · rfl
    · exfalso
      have hzero : u = 0 := by simpa [hc] using congrArg (c⁻¹ • ·) hcu
      exact hu hzero
  · rintro rfl
    refine ⟨F.generator i.2, 1, rfl, F.encScalar_one i.2, ?_⟩
    simp [schnorrFamily, schnorr_accepts_iff]

/-- On any non-identity statement `u ≠ 0`, `F.schnorrZeroGuessProver` achieves exact acceptance
probability `(F.order d : ℝ≥0)⁻¹`. -/
theorem succProbability_schnorrAcceptGame_zeroGuess (d : F.Desc) {u : F.Carrier d} (hu : u ≠ 0)
    (n : ℕ) :
    Game.succProbability (F.schnorrAcceptGame d u F.schnorrZeroGuessProver n) =
      (F.order d : ℝ≥0)⁻¹ := by
  classical
  have hgame :
      F.schnorrAcceptGame d u F.schnorrZeroGuessProver n =
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun c => decide (c = 0) := by
    simp only [schnorrAcceptGame, acceptanceGame, schnorrZeroGuessProver,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun c => ?_)
    exact congrArg PMF.pure (decide_eq_decide.mpr (F.acceptsWord_zeroGuess_iff (i := (n, d)) hu c))
  rw [hgame, Game.succProbability, PMF.map_apply,
    tsum_eq_single (0 : ZMod (F.order d)) fun c hc => by simp [hc]]
  simp [PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv]

private theorem familySampleExp_zero_le_schnorrProbAcceptExperiment_zeroGuess
    (d : F.Desc) (u : F.Carrier d) (n : ℕ) :
    ProbComp.eval (F.familySampleExp n d) 0 ≤
      ProbComp.eval (F.schnorrProbAcceptExperiment F.schnorrZeroGuessProver n d (F.encode d u))
        true := by
  have hacc0 : F.encodeSchnorrVerify d (F.encode d u) (F.encode d (F.generator d))
      (F.encScalar d 0) (encNat 1) = true := by
    rw [F.encodeSchnorrVerify_eq_true_iff]
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, ZMod.val_zero,
      Nat.cast_zero, zero_smul, sub_zero, Nat.cast_one, one_smul]
  simp only [schnorrProbAcceptExperiment, schnorrZeroGuessProver, pmf_norm, PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (0 : ZMod (F.order d)))
  simp only [hacc0, PMF.pure_apply_self, mul_one, le_rfl]

private theorem familySampleExp_zero_le_schnorrProbImpersonationExperiment_zeroGuess
    (d : F.Desc) (n : ℕ) :
    ProbComp.eval (F.familySampleExp n d) 0 ≤
      ProbComp.eval (F.schnorrProbImpersonationExperiment F.schnorrZeroGuessProver n d) true := by
  simp only [schnorrProbImpersonationExperiment, eval_schnorrSigKeyGen, pmf_norm]
  exact Probability.PMF.le_bind_apply_on_support _ fun α _ =>
    F.familySampleExp_zero_le_schnorrProbAcceptExperiment_zeroGuess d
      ((α : ZMod (F.order d)) • F.generator d) n

/-- For every security parameter `n` and group description `d`, `F.schnorrZeroGuessProver`
succeeds in `F.schnorrProbImpersonationExperiment` with strictly positive probability. -/
theorem pos_succProbability_schnorrProbImpersonationExperiment_zeroGuess
    (d : F.Desc) (n : ℕ) :
    0 < Game.succProbability (ProbComp.eval
      (F.schnorrProbImpersonationExperiment F.schnorrZeroGuessProver n d)) := by
  have h0_mem : (0 : ZMod (F.order d)) ∈ (ProbComp.eval (F.familySampleExp n d)).support := by
    simp only [familySampleExp, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨0, F.mem_support_sampleExp_of_lt n d (F.prime_order d).pos, Nat.cast_zero⟩
  have h0_pos : 0 < ProbComp.eval (F.familySampleExp n d) 0 :=
    pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp h0_mem)
  have htrue_pos : 0 < ProbComp.eval
      (F.schnorrProbImpersonationExperiment F.schnorrZeroGuessProver n d) true :=
    h0_pos.trans_le (F.familySampleExp_zero_le_schnorrProbImpersonationExperiment_zeroGuess d n)
  exact ENNReal.toNNReal_pos htrue_pos.ne' (PMF.apply_ne_top _ _)

private theorem inv_order_le_familySampleExp_zero (n : ℕ) (d : F.Desc) :
    (F.order d : ℝ≥0∞)⁻¹ ≤ ProbComp.eval (F.familySampleExp n d) 0 := by
  let q := F.order d
  let M := 2 ^ (n + (encNat q).length)
  have : NeZero M := ⟨pow_ne_zero _ two_ne_zero⟩
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (F.prime_order d).pos
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pow_pos two_pos)
  have hlaw : ProbComp.eval (F.familySampleExp n d) =
      (PMF.uniformOfFintype (Fin M)).map fun x => (x.val : ZMod q) := by
    simp only [familySampleExp, sampleExp, ProbComp.eval_map, ProbComp.eval_sampleModNat,
      PMF.map_comp, Function.comp_def, ZMod.natCast_mod, M, q]
  have hdiv : M = q * (M / q) + M % q := (Nat.div_add_mod M q).symm
  have hreal : (q : ℝ)⁻¹ ≤ (ProbComp.eval (F.familySampleExp n d) 0).toReal := by
    rw [hlaw, Probability.PMF.toReal_map_natCast_apply M q 0, ZMod.val_zero, le_div_iff₀ hMR,
      inv_mul_eq_div, div_le_iff₀ hqR]
    split_ifs with hrem
    · have hlt : M % q < q := Nat.mod_lt M (F.prime_order d).pos
      exact_mod_cast (by nlinarith : M ≤ (M / q + 1) * q)
    · rw [Nat.eq_zero_of_not_pos hrem, add_zero] at hdiv
      simp only [add_zero]
      exact_mod_cast (by nlinarith : M ≤ (M / q) * q)
  change (q : ℝ≥0∞)⁻¹ ≤ ProbComp.eval (F.familySampleExp n d) 0
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← ENNReal.ofReal_natCast q,
    ← ENNReal.ofReal_inv_of_pos hqR]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Across any setup producing groups of order at most `M`, `F.schnorrZeroGuessProver` wins the
fair-coin direct-impersonation game `F.schnorrProbImpersonationGame setup` with probability at
least `(M : ℝ≥0)⁻¹` for every security parameter `n` (including `n = 0`). -/
theorem inv_le_succProbability_schnorrProbImpersonationGame_zeroGuess (setup : ℕ → PMF F.Desc)
    {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (F.schnorrProbImpersonationGame setup F.schnorrZeroGuessProver n) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [schnorrProbImpersonationGame, PMF.monad_bind_eq_bind, ENNReal.coe_natCast]
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
  exact (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))).trans
    ((F.inv_order_le_familySampleExp_zero n d).trans
      (F.familySampleExp_zero_le_schnorrProbImpersonationExperiment_zeroGuess d n))

/-- Deterministic zero-nonce witness-knowing prover for Schnorr's protocol given witness family
`α₀` (committing deterministically to `0`). -/
@[expose] def schnorrWitnessProver (α₀ : ∀ d : F.Desc, ZMod (F.order d)) :
    MaliciousProver (ℕ × F.Desc) where
  commit i _ := pure (F.encode i.2 (0 : F.Carrier i.2), [])
  respond i _ cWord := pure (encNat (((ofBits cWord : ZMod (F.order i.2)) * α₀ i.2).val))

/-- Given the true discrete logarithm `α₀ d` of `α₀ d • F.generator d`, `schnorrWitnessProver α₀`
is accepted with probability `1`. -/
theorem succProbability_schnorrAcceptGame_witness (α₀ : ∀ d : F.Desc, ZMod (F.order d))
    (d : F.Desc) (n : ℕ) :
    Game.succProbability
        (F.schnorrAcceptGame d (α₀ d • F.generator d) (F.schnorrWitnessProver α₀) n) = 1 := by
  classical
  have hgame :
      F.schnorrAcceptGame d (α₀ d • F.generator d) (F.schnorrWitnessProver α₀) n =
        PMF.pure true := by
    simp only [schnorrAcceptGame, acceptanceGame, schnorrWitnessProver,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind]
    have hconst :
        (fun c : ZMod (F.order d) =>
          PMF.pure (decide (AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d)
            (α₀ d • F.generator d) (F.encode d 0) c
            (encNat ((ofBits (F.schnorrEncoding.challenge (n, d) c) : ZMod (F.order d)) *
              α₀ d).val)))) =
          fun _ => PMF.pure true := by
      funext c
      have hchal : (ofBits (F.schnorrEncoding.challenge (n, d) c) : ZMod (F.order d)) = c := by
        simp [schnorrEncoding, encScalar, encNat_apply, ofBits_bits]
      have hacc : AcceptsWord F.schnorrFamily F.schnorrEncoding (n, d) (α₀ d • F.generator d)
          (F.encode d 0) c
          (encNat ((ofBits (F.schnorrEncoding.challenge (n, d) c) : ZMod (F.order d)) *
            α₀ d).val) := by
        refine ⟨0, c * α₀ d, rfl, ?_, ?_⟩
        · rw [hchal]
          rfl
        · simp [schnorrFamily, schnorr_accepts_iff, mul_smul]
      rw [decide_eq_true hacc]
    rw [hconst, PMF.bind_const]
  rw [hgame, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- Given the true discrete logarithm `α₀ d` of `α₀ d • F.generator d`, `schnorrWitnessProver α₀`
is accepted with probability `1` in the fair-coin `encodeSchnorrVerify`-verified experiment
`schnorrProbAcceptExperiment`. -/
theorem succProbability_schnorrProbAcceptExperiment_witness
    (α₀ : ∀ d : F.Desc, ZMod (F.order d)) (d : F.Desc) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (F.schnorrProbAcceptExperiment (F.schnorrWitnessProver α₀) n d
        (F.encode d (α₀ d • F.generator d)))) = 1 := by
  have hgame : ProbComp.eval (F.schnorrProbAcceptExperiment (F.schnorrWitnessProver α₀) n d
      (F.encode d (α₀ d • F.generator d))) = PMF.pure true := by
    simp only [schnorrProbAcceptExperiment, schnorrWitnessProver, pmf_norm]
    have hconst : (fun c : ZMod (F.order d) => PMF.pure
        (F.encodeSchnorrVerify d (F.encode d (α₀ d • F.generator d)) (F.encode d 0)
          (F.encScalar d c)
          (encNat ((ofBits (F.encScalar d c) : ZMod (F.order d)) * α₀ d).val))) =
        fun _ => PMF.pure true := by
      funext c
      have hacc : F.encodeSchnorrVerify d (F.encode d (α₀ d • F.generator d)) (F.encode d 0)
          (F.encScalar d c)
          (encNat ((ofBits (F.encScalar d c) : ZMod (F.order d)) * α₀ d).val) = true := by
        rw [F.encodeSchnorrVerify_eq_true_iff]
        simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
          ZMod.natCast_zmod_val, mul_smul, sub_self]
      rw [hacc]
    rw [hconst, PMF.bind_const]
  rw [hgame, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

end Cslib.Crypto.PrimeOrderGroupFamily
