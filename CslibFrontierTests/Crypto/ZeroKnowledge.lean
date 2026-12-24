/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.IP.Repetition
import CslibFrontier.Crypto.Computational.ZeroKnowledge.Soundness
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-! Tests for Naor's bit commitment scheme and the Goldreich–Micali–Wigderson
computational zero-knowledge interactive proof system for `NP`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ZeroKnowledge

open Cslib Cslib.Crypto Cslib.Complexity Cslib.Probability Cslib.Logic.PL Turing.MultiTapeTM

private noncomputable def silentProver : Prover Unit where
  State := GMW.TwoRoundState
  init := .init
  respond q s := PMF.pure (GMW.twoRoundStep (fun _ => []) (fun _ => []) q.2 s)

private noncomputable def silentInteract (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp (List Bool) :=
  Prod.fst <$> GMW.runTwoRound (fun _ => []) (fun _ => []) prog .init

private theorem eval_silentInteract (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp.eval (silentInteract prog) = (silentProver.run prog silentProver.init).map Prod.fst :=
  (ProbComp.eval_map _ _).trans
    (congrArg (PMF.map Prod.fst)
      (GMW.eval_runTwoRound (fun _ => []) (fun _ => []) prog .init))

private theorem isPPT_silentInteract_aux
    {Vstar : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput encBits) encBits fun ⟨n, a, z⟩ => Vstar n a z) :
    IsPPTOn (encInstanceAuxInput encBits) encBits fun ⟨n, a, z⟩ => silentInteract (Vstar n a z) :=
  (GMW.isPPTOn_runTwoRound hV
    (input := encProd encUnary (encProd encBits encBits))
    (prepare := fun p : ℕ × List Bool × List Bool => p)
    (reply1 := fun _ => []) (reply2 := fun _ => []) (bound := fun _ => 0)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)).map (by fun_prop)

open scoped GMW in
private theorem efficientProver_silentProver :
    EfficientProver encBits (fun _ _ _ => silentProver) := by
  have htwo_len (st : GMW.TwoRoundState) (h1 : st.round ≤ 2) (h2 : st.challenge.length = 3) :
      (GMW.encTwoRoundState st).length ≤ 9 := by
    enc_len [GMW.encTwoRoundState_apply, GMW.encTwoRoundStateFields, h2]
  have hresp : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool × GMW.TwoRoundState =>
        GMW.twoRoundStep (fun _ => []) (fun _ => []) p.2.1 p.2.2)
      (encProverStepInput encBits GMW.encTwoRoundState)
      (encProd encBits GMW.encTwoRoundState) := by
    polytime [GMW.twoRoundStep]
  refine ⟨{
    State := GMW.TwoRoundState
    stateEncoding := GMW.encTwoRoundState
    init := fun _ _ _ => .init
    respond := fun _ _ _ msg s => pure (GMW.twoRoundStep (fun _ => []) (fun _ => []) msg s)
    invariant := fun _ s => s.round ≤ 2 ∧ s.challenge.length = 3
    growth := fun _ _ => 9
    polyTime_init := ComputableInPolyTime.const GMW.TwoRoundState.init
    isPPT_respond := hresp.isPPTOn
    invariant_init := fun _ _ _ => ⟨Nat.zero_le _, rfl⟩
    polyBounded_growth := .const 9
    preserve := fun _ _ _ msg st hinv res hres => ?_
    eval_interact := fun _ _ _ prog => by
      rw [ProbComp.eval_map, ProbOracleComp.eval_runState]; rfl }⟩
  supp_cases hres
  dsimp only [GMW.twoRoundStep]
  split_ifs
  · exact ⟨⟨Nat.le_succ 1, hinv.2⟩,
      (htwo_len ⟨1, st.challenge⟩ (Nat.le_succ 1) hinv.2).trans (Nat.le_add_left _ _)⟩
  · exact ⟨⟨le_rfl, BitString.length_listRow 3 0 msg⟩,
      (htwo_len ⟨2, BitString.listRow 3 0 msg⟩ le_rfl (BitString.length_listRow 3 0 msg)).trans
        (Nat.le_add_left _ _)⟩
  · exact ⟨hinv, Nat.le_add_right _ _⟩

/-- Unconditional non-vacuity instance of `ZKProof` for the empty language `∅`, with soundness
`1 / 3`. -/
noncomputable def emptyZKProof : ZKProof encBits (∅ : Set (List Bool)) (fun _ => 1 / 3) where
  verifier _ _ := pure false
  prover _ _ _ := silentProver
  isWitness _ _ := false
  polyTime_isWitness := by fun_prop
  polyBalanced_isWitness := ⟨fun _ => 0, .const 0, fun _ h => Bool.noConfusion h⟩
  mem_iff_exists_witness a := by simp
  isOraclePPT_verifier := by fun_prop
  efficient_prover := efficientProver_silentProver
  complete _ _ _ hw := Bool.noConfusion hw
  sound _ _ _ P := by simp [acceptProb, Prover.run]
  zero_knowledge {_} _ :=
    ⟨fun _ _ _ => pure [], by fun_prop, fun _ _ _ _ _ _ hw => Bool.noConfusion (hw 0)⟩

/-- Unconditional instance of `ZKProof` for the full language `Set.univ`, in which
the empty word `[]` is the valid witness for every instance. The verifier always accepts, the
prover sends empty replies, and the simulator runs `Vstar` against that same silent prover, so the
zero-knowledge quantifiers range over satisfiable witness families. -/
noncomputable def univZKProof : ZKProof encBits (Set.univ : Set (List Bool)) (fun _ => 1 / 3) where
  verifier _ _ := pure true
  prover _ _ _ := silentProver
  isWitness _ w := decide (w = [])
  polyTime_isWitness := by fun_prop
  polyBalanced_isWitness :=
    ⟨fun _ => 0, .const 0, fun _ h => by simp [of_decide_eq_true h]⟩
  mem_iff_exists_witness a := by simp
  isOraclePPT_verifier := by fun_prop
  efficient_prover := efficientProver_silentProver
  complete _ _ _ _ := by simp [acceptProb, Prover.run]
  sound _ _ ha := absurd (Set.mem_univ _) ha
  zero_knowledge {Vstar} hV := by
    refine ⟨fun n a z => silentInteract (Vstar n a z), isPPT_silentInteract_aux hV,
      fun _ _ _ _ _ _ _ => ?_⟩
    convert ComputationallyIndistinguishable.refl _ using 2 with n
    exact eval_silentInteract _

/-- Unconditional general auxiliary-input zero-knowledge for `univZKProof` across all
arbitrary polynomially bounded valid instance, witness, and auxiliary-input families. -/
theorem univZKProof_auxiliaryInputZeroKnowledge :
    univZKProof.AuxiliaryInputZeroKnowledge := by
  intro Vstar hV
  refine ⟨fun n a z => silentInteract (Vstar n a z), isPPT_silentInteract_aux hV,
    fun a w z _ _ _ _ _ _ _ _ => ?_⟩
  convert negligible_zero using 2 with n
  dsimp only [zkRealView, univZKProof]
  rw [eval_silentInteract, Game.advantage_self]

-- Concrete satisfiable/unsatisfiable 3CNF boundary checks.
private def satFormula : CNF ℕ := [[(0, true), (1, false)]]

example : ThreeSAT.verifier (satFormula, [true, false]) = true := by
  decide

example : ([] :: [] : CNF ℕ) ∉ ThreeSAT := by
  rintro ⟨_, τ, hτ⟩
  cases hτ

-- Sequentially repeating `emptyZKProof`'s verifier `n + 1` times yields a `ZKProof`
-- with soundness `(1 / 3) ^ (n + 1)` and `NegligibleSoundness`.
private noncomputable def amplifiedEmptyZKProof :
    ZKProof encBits (∅ : Set (List Bool)) (fun n => (1 / 3 : ENNReal) ^ (n + 1)) where
  verifier n a := sequentialRepeat (n + 1) (emptyZKProof.verifier n a)
  prover := emptyZKProof.prover
  isWitness := emptyZKProof.isWitness
  polyTime_isWitness := emptyZKProof.polyTime_isWitness
  polyBalanced_isWitness := emptyZKProof.polyBalanced_isWitness
  mem_iff_exists_witness := emptyZKProof.mem_iff_exists_witness
  isOraclePPT_verifier :=
    emptyZKProof.isOraclePPT_verifier.sequentialRepeat_count (by fun_prop)
  efficient_prover := emptyZKProof.efficient_prover
  complete _ _ _ hw := Bool.noConfusion hw
  sound n a ha P :=
    acceptProb_sequentialRepeat_le (emptyZKProof.sound n a ha) (n + 1) P
  zero_knowledge := emptyZKProof.zero_knowledge

example : amplifiedEmptyZKProof.NegligibleSoundness :=
  amplifiedEmptyZKProof.negligibleSoundness_one_third_pow (fun n => Nat.le_succ n)

-- Negative guard: constant `1 / 3` soundness is not `NegligibleSoundness`.
example : ¬ univZKProof.NegligibleSoundness := by
  intro h
  refine not_negligible_const (c := ((1 / 3 : ENNReal).toNNReal)) ?_ h.2
  rw [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat]
  exact div_ne_zero one_ne_zero (show ((3 : ℕ) : NNReal) ≠ 0 from Nat.cast_ne_zero.mpr (by decide))

-- Positive witness: `univZKProof` satisfies `EfficientProver` and derives a single uniform
-- strict-PPT closed interaction program for every `IsOraclePPTOn` verifier.
example :
    EfficientProver encBits univZKProof.prover ∧
    ∃ interact : ℕ → List Bool → List Bool →
        FunctionOracleComp Unit (List Bool) → ProbComp (List Bool),
      (∀ n a w prog,
        ProbComp.eval (interact n a w prog) = zkRealView (univZKProof.prover n a w) prog) ∧
      ∀ Vstar : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool),
        IsOraclePPTOn (encInstanceAuxInput encBits) encBits (fun ⟨n, a, z⟩ => Vstar n a z) →
        IsPPTOn (encInstanceWitnessAuxInput encBits) encBits
          (fun ⟨n, a, w, z⟩ => interact n a w (Vstar n a z)) :=
  ⟨univZKProof.efficient_prover, univZKProof.efficient_prover.exists_interact⟩

/-- Prover replying with `2 ^ n` zeros on every message: its reply length grows exponentially in
the security parameter `n`, so it has no uniform strict-PPT stateful next-message realization. -/
private noncomputable def expReplyProver : ℕ → List Bool → List Bool → Prover Unit :=
  fun n _ _ => Prover.const (List.replicate (2 ^ n) false)

/-- **Negative witness for `EfficientProver`:** a prover emitting `2 ^ n` bits fails
`EfficientProver`. -/
theorem not_efficientProver_expReplyProver :
    ¬ EfficientProver encBits expReplyProver := by
  intro h
  obtain ⟨c, d, hlen⟩ := h.exists_reply_length_le
  have hpoly : PolynomiallyBounded (fun n => c * (2 * n + 3) ^ d) := by fun_prop
  obtain ⟨n, hn⟩ := hpoly.eventually_lt_two_pow.exists
  have hmem : List.replicate (2 ^ n) false ∈
      (zkRealView (expReplyProver n [] []) (ProbOracleComp.query ((), []))).support := by
    simp [zkRealView, expReplyProver, Prover.const, Prover.stateless, Prover.run_query, StateT.run]
  have hbound := hlen n [] [] [] _ hmem
  have hlen_in : (encInstanceAuxInput encBits (n, [], [])).length + ([] : List Bool).length + 1 =
      2 * n + 3 := by
    enc_len [encInstanceAuxInput]
  rw [hlen_in, List.length_replicate] at hbound
  omega

/-- No `ZKProof` can bundle `expReplyProver`: `ZKProof.efficient_prover` rejects provers with
superpolynomial reply lengths. -/
theorem not_exists_zkProof_expReplyProver {soundness : ℕ → ENNReal} :
    ¬ ∃ zk : ZKProof encBits (Set.univ : Set (List Bool)) soundness,
      ∀ n a w, zk.prover n a w = expReplyProver n a w := by
  rintro ⟨zk, hzk⟩
  refine not_efficientProver_expReplyProver ?_
  have heq : zk.prover = expReplyProver := by
    funext n a w
    exact hzk n a w
  exact heq ▸ zk.efficient_prover

end CslibFrontierTests.Crypto.ZeroKnowledge
