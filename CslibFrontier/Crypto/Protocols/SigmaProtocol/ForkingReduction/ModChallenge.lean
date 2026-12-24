/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import CslibFrontier.Tactic.UniformRelabel

/-!
# Modular-challenge forking bounds over arbitrary bit widths

When a Fiat–Shamir or general `ForkingReduction` program hashes into `m`-bit challenges
`BitString m` that are interpreted modulo a positive integer `q` (without assuming `2 ^ m ≤ q`),
two distinct `m`-bit fork challenges can still collide modulo `q`. This module packages the
resulting modular collision bound (`uniform_bitString_mod_collision_le`) and the generic
modular-challenge fork extraction bound (`succProbability_fork_isSome_le_of_mod_extract`),
paying `(q : ℝ≥0)⁻¹ + (2 ^ m : ℝ≥0)⁻¹` for the modular collision event via
`Probability.PMF.toReal_map_natCast_apply` and `Probability.Forking.bad_reply_le`.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction.uniform_bitString_mod_collision_le`:
  a uniform `m`-bit string hits any fixed residue in `ZMod q` with probability at most
  `q⁻¹ + (2 ^ m)⁻¹`.
* `ForkingReduction.succProbability_fork_isSome_le_of_mod_extract`:
  general modular-challenge fork extraction bound for `ForkingReduction.program`.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction

open Cslib.Encoding Probability OracleComp ROMSignature Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- A uniform `m`-bit challenge hits any fixed residue `r : ZMod q` with probability at most
`(q : ℝ≥0)⁻¹ + (2 ^ m : ℝ≥0)⁻¹` (requiring no `2 ^ m ≤ q` restriction). -/
theorem uniform_bitString_mod_collision_le (q m : ℕ) [NeZero q] (r : ZMod q) :
    Game.succProbability (PMF.map (fun c' => decide (r = (ofBits (List.ofFn c') : ZMod q)))
      (PMF.uniformOfFintype (BitString m))) ≤ (q : ℝ≥0)⁻¹ + (2 ^ m : ℝ≥0)⁻¹ := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  have heq : (PMF.map (fun c' => decide (r = (ofBits (List.ofFn c') : ZMod q)))
      (PMF.uniformOfFintype (BitString m))) true =
      ((PMF.uniformOfFintype (Fin (2 ^ m))).map fun x => (x.val : ZMod q)) r := by
    trans ((PMF.uniformOfFintype (BitString m)).map fun c' => (ofBits (List.ofFn c') : ZMod q)) r
    · simp only [PMF.map_apply, eq_comm (a := true), decide_eq_true_eq]
      exact tsum_congr fun a => by split_ifs <;> rfl
    · congr 1
      relabel_uniform (BitString.equivFin m) with c'
      simp [ofBits_ofFn]
  rw [← NNReal.coe_le_coe, Game.coe_succProbability, heq,
    Probability.PMF.toReal_map_natCast_apply (2 ^ m) q r]
  have hdiv : ((2 ^ m / q : ℕ) : ℝ) ≤ (2 ^ m : ℝ) / q := by
    simpa using (Nat.cast_div_le : ((2 ^ m / q : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) / q)
  have hite : (if r.val < 2 ^ m % q then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have h2m0 : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m two_ne_zero
  calc ((2 ^ m / q + if r.val < 2 ^ m % q then 1 else 0 : ℕ) : ℝ) / (2 ^ m : ℕ)
      ≤ ((2 ^ m : ℝ) / q + 1) / (2 ^ m : ℝ) := by
        push_cast
        gcongr
    _ = (((q : ℝ≥0)⁻¹ + (2 ^ m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by
        push_cast
        field_simp

/-- General modular-challenge fork extraction bound: for any `ForkingReduction` program over
`m`-bit challenges `BitString m`, if every successful fork whose two challenges differ modulo `q`
satisfies `good`, then the forking success probability is bounded by the success probability of
`good` plus `(q : ℝ≥0)⁻¹ + (2 ^ m : ℝ≥0)⁻¹` (with no `2 ^ m ≤ q` restriction). -/
theorem succProbability_fork_isSome_le_of_mod_extract {Req Reply M T Z Point Log Coins S : Type}
    {m q : ℕ} [NeZero q] [DecidableEq Point]
    (first : PMF Coins)
    (σ : Signer Req Reply Point (BitString m) Log S)
    (κ : Coins → Check M T (BitString m) Z Point Log)
    (hκ : ∀ s, RejectsProgrammed σ (κ s))
    (A : Coins → OracleComp (ForgerSpec Req Point Reply (BitString m)) (M × (T × Z)))
    (samples : Coins → List S) {Q : ℕ} (default : BitString m)
    (good : Option (Fin Q ×
      ((Option ℕ × Outcome M T (BitString m) Z) × List Point) ×
      ((Option ℕ × Outcome M T (BitString m) Z) × List Point)) → Bool)
    (hgood : ∀ r ∈ (Probability.Forking.fork first
        (OracleComp.forkingAlgorithm default Q
          fun s => program σ (κ s) (A s) (samples s))).support,
      ∀ j idx₁ out₁ log₁ idx₂ out₂ log₂,
        r = some (j, ((idx₁, out₁), log₁), ((idx₂, out₂), log₂)) →
        (ofBits (List.ofFn out₁.challenge) : ZMod q) ≠
          (ofBits (List.ofFn out₂.challenge) : ZMod q) →
        good r = true) :
    Game.succProbability ((Probability.Forking.fork first
      (OracleComp.forkingAlgorithm default Q
        fun s => program σ (κ s) (A s) (samples s))).map Option.isSome) ≤
      Game.succProbability ((Probability.Forking.fork first
        (OracleComp.forkingAlgorithm default Q
          fun s => program σ (κ s) (A s) (samples s))).map good) +
        ((q : ℝ≥0)⁻¹ + (2 ^ m : ℝ≥0)⁻¹) := by
  let alg := OracleComp.forkingAlgorithm default Q fun s => program σ (κ s) (A s) (samples s)
  let bad : BitString m → BitString m → Bool := fun c₁ c₂ =>
    decide ((ofBits (List.ofFn c₁) : ZMod q) = (ofBits (List.ofFn c₂) : ZMod q))
  have hnamed : ∀ s h j, (alg s h).1 = some j → (alg s h).2.1.2.challenge = h j := by
    intro s h j hj
    have hv := (OracleComp.validIndex_eq_some hj).1
    have hc := ((runWithAnswers_program default σ (κ s) (hκ s) (A s) (samples s)
      (List.ofFn h) rfl).2 j.val hv).2.1
    simpa only [alg, OracleComp.forkingAlgorithm, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.getD_some, Fin.eta] using hc.symm
  have hbad : (Probability.Forking.fork first alg).map
      (fun r => r.any fun (_, a, b) => bad a.1.2.challenge b.1.2.challenge) true ≤
      (((q : ℝ≥0)⁻¹ + (2 ^ m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (Probability.Forking.bad_reply_le first alg (fun x => x.1.2.challenge) hnamed bad).trans
      (Finset.sup_le fun c _ => (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).symm.trans_le
        (ENNReal.coe_le_coe.mpr
          (uniform_bitString_mod_collision_le q m (ofBits (List.ofFn c) : ZMod q))))
  have hsplit : (Probability.Forking.fork first alg).map Option.isSome true ≤
      (Probability.Forking.fork first alg).map good true +
        (Probability.Forking.fork first alg).map
          (fun r => r.any fun (_, a, b) => bad a.1.2.challenge b.1.2.challenge) true := by
    simp only [PMF.map_apply, ← tsum_add]
    refine tsum_le_tsum fun r => ?_
    by_cases hmem : r ∈ (Probability.Forking.fork first alg).support
    · rcases r with _ | ⟨j, ⟨⟨idx₁, out₁⟩, log₁⟩, ⟨⟨idx₂, out₂⟩, log₂⟩⟩
      · simp
      · by_cases hmod : (ofBits (List.ofFn out₁.challenge) : ZMod q) =
            (ofBits (List.ofFn out₂.challenge) : ZMod q)
        · simp [bad, hmod]
        · simp [hgood _ hmem j idx₁ out₁ log₁ idx₂ out₂ log₂ rfl hmod]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  exact hsplit.trans (add_le_add le_rfl hbad)

end Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
