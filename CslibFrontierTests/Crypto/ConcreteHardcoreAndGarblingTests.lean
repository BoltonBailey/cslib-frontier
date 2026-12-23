/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Computational.GoldreichLevin.Concrete
import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
import CslibFrontier.Crypto.Computational.OneWay.LiuPass.Concrete
import CslibFrontier.Crypto.Primitives.Garbling.Adaptive
import CslibFrontier.Crypto.Primitives.Garbling.Concrete
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete Goldreich–Levin, garbling, and Liu–Pass boundary tests

Consolidated concrete identity attacks, list-decoding boundaries, finite-control and leaky
garbling refutations, and Liu–Pass behavioral breaks and `CondEPPRG` non-vacuity.
-/

set_option linter.privateModule false

/-! ## ConcreteGoldreichLevin -/

section ConcreteGoldreichLevinSection

namespace Cslib.Tests.ConcreteGoldreichLevin

open Cslib Cslib.Crypto Cslib.Crypto.GoldreichLevin Cslib.Probability BitString
  Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 2. Test-local identity attacks and essential boundary witnesses -/

private def trivialInverter : Inverter := fun _ y => pure y

private theorem isPPT_trivialInverter : IsPPT encBits trivialInverter := by
  unfold trivialInverter
  ppt

private theorem succProbability_inversionGame_id_trivialInverter (n : ℕ) :
    Game.succProbability (ProbComp.eval (inversionGame id trivialInverter n)) = 1 := by
  have heval := eval_inversionGame_of_rightInverse id (fun _ y => y) (fun _ => rfl) n
  unfold trivialInverter
  rw [heval]
  simp [Game.succProbability]

private theorem not_succWithin_inversionGame_id {Resource : Type*}
    (Within : ℕ → Resource → Inverter → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hadm : Within n r trivialInverter) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun I m => ProbComp.eval (inversionGame id I m)) Within ε := by
  intro h
  have hle := h n r trivialInverter hadm
  rw [succProbability_inversionGame_id_trivialInverter] at hle
  exact hlt.not_ge hle

private def idParityPredictor : Distinguisher :=
  fun n y => pure (listDot (y.take n) (y.drop n))

private theorem isPPT_idParityPredictor : IsPPT encBool idParityPredictor := by
  unfold idParityPredictor
  ppt

private theorem eval_parityPredictionGame_id_idParityPredictor (n : ℕ) :
    ProbComp.eval (parityPredictionGame id idParityPredictor n) = PMF.pure true := by
  simp only [parityPredictionGame, idParityPredictor, id_eq, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x hx => ?_).trans
    (PMF.bind_const _ _)
  have hlen : x.length = n := BitString.length_of_mem_support_uniformList hx
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun q _ => ?_).trans
    (PMF.bind_const _ _)
  simp [hlen]

private theorem advantage_parityPredictionGame_id_idParityPredictor (n : ℕ) :
    Game.advantage (ProbComp.eval (parityPredictionGame id idParityPredictor n))
      (PMF.uniformOfFintype Bool) = 1 / 2 := by
  apply NNReal.coe_injective
  rw [eval_parityPredictionGame_id_idParityPredictor, Game.coe_advantage,
    Game.coe_succProbability, Game.coe_succProbability, PMF.pure_apply_self,
    PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

private theorem not_indistinguishableWithin_parityPrediction_id {Resource : Type*}
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hadm : Within n r idParityPredictor) (hlt : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun P m => ProbComp.eval (parityPredictionGame id P m))
        (fun _ _ => PMF.uniformOfFintype Bool) Within ε := by
  intro h
  have hle := h n r idParityPredictor hadm
  rw [advantage_parityPredictionGame_id_idParityPredictor] at hle
  exact hlt.not_ge hle

private def paddedIdDistinguisher : Distinguisher :=
  fun n y => pure (decide (y.drop n == [paddedPredicate (y.take n)]))

private theorem isPPT_paddedIdDistinguisher : IsPPT encBool paddedIdDistinguisher := by
  unfold paddedIdDistinguisher paddedPredicate
  ppt

private theorem paddedFunction_id (seed : List Bool) : paddedFunction id seed = seed := by
  simp [paddedFunction]

private theorem advantage_generator_id_paddedIdDistinguisher (n : ℕ) :
    Game.advantage (ProbComp.eval (prgRealGame (generator id) paddedIdDistinguisher n))
      (distinguishingGame (BitString.uniformList (n + 1)) (paddedIdDistinguisher n)) = 1 / 2 := by
  have hreal :
      ProbComp.eval (prgRealGame (generator id) paddedIdDistinguisher n) = PMF.pure true := by
    rw [eval_prgRealGame, distinguishingGame_eq_bind, generatorEnsemble,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_map]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s hs => ?_).trans
      (PMF.bind_const _ _)
    have hlen : s.length = n := BitString.length_of_mem_support_uniformList hs
    simp [generator, paddedFunction_id, paddedIdDistinguisher, ProbComp.eval_pure, hlen]
  have hideal : Game.succProbability
      (distinguishingGame (BitString.uniformList (n + 1)) (paddedIdDistinguisher n)) = 1 / 2 := by
    rw [distinguishingGame_eq_bind, BitString.uniformList_snoc n,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_bind]
    have hstep : ∀ s ∈ (BitString.uniformList n).support,
        ((PMF.map (fun bit => s ++ [bit]) (PMF.uniformOfFintype Bool)).bind fun word =>
          ProbComp.eval (paddedIdDistinguisher n word)) = PMF.uniformOfFintype Bool := by
      intro s hs
      have hlen : s.length = n := BitString.length_of_mem_support_uniformList hs
      rw [PMF.bind_map]
      ext c
      simp only [Function.comp_def, paddedIdDistinguisher, ProbComp.eval_pure, PMF.bind_apply,
        PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool]
      rw [← hlen, List.take_left, List.drop_left]
      rcases hp : paddedPredicate s with _ | _ <;> cases c <;> simp [hp]
    rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool) hstep,
      PMF.bind_const]
    apply NNReal.coe_injective
    rw [Game.coe_succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num
  apply NNReal.coe_injective
  rw [Game.coe_advantage, hreal, hideal, Game.coe_succProbability, PMF.pure_apply_self]
  simp
  norm_num

private theorem not_indistinguishableWithin_generator_id {Resource : Type*}
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hadm : Within n r paddedIdDistinguisher) (hlt : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun D m => ProbComp.eval (prgRealGame (generator id) D m))
        (fun D m => distinguishingGame (BitString.uniformList (m + 1)) (D m)) Within ε := by
  intro h
  have hle := h n r paddedIdDistinguisher hadm
  rw [advantage_generator_id_paddedIdDistinguisher] at hle
  exact hlt.not_ge hle

private theorem decode_parity_zero_masks_failure {n : ℕ} (hn : 0 < n) :
    let x : BitString n := fun _ => true
    agreement (fun r => x ⬝ᵥ r) x = 1 ∧
      (decode (fun r => x ⬝ᵥ r) 0).toOuterMeasure
        {list : Finset (BitString n) | x ∉ list} = 1 := by
  intro x
  refine ⟨?_, ?_⟩
  · rw [agreement_eq_probability]
    have hmap : (PMF.uniformOfFintype (BitString n)).map (fun r => (x ⬝ᵥ r) == (x ⬝ᵥ r)) =
        PMF.pure true := by
      rw [show (fun r : BitString n => (x ⬝ᵥ r) == (x ⬝ᵥ r)) = Function.const _ true from
        funext fun _ => by simp]
      exact PMF.map_const (PMF.uniformOfFintype (BitString n)) true
    rw [hmap, PMF.pure_apply_self, ENNReal.toReal_one]
  · rw [decode, PMF.toOuterMeasure_map_apply]
    have hsub : ∀ masks : Fin 0 → BitString n,
        x ∉ candidates (fun r => x ⬝ᵥ r) masks := by
      intro masks hmem
      rw [candidates, Finset.mem_image] at hmem
      rcases hmem with ⟨g, _, hg⟩
      have hcoord : candidate (fun r => x ⬝ᵥ r) masks g ⟨0, hn⟩ = x ⟨0, hn⟩ :=
        congrFun hg ⟨0, hn⟩
      have hempty : nonemptySubsets 0 = ∅ := by
        ext s
        simp [nonemptySubsets, Subsingleton.elim s ∅]
      have hfalse : candidate (fun r => x ⬝ᵥ r) masks g ⟨0, hn⟩ = false := by
        simp [candidate, hempty, strictMajorityOn]
      rw [hfalse] at hcoord
      simp [x] at hcoord
    have heq : (candidates fun r => x ⬝ᵥ r) ⁻¹' {list : Finset (BitString n) | x ∉ list} =
        Set.univ := Set.eq_univ_of_forall hsub
    rw [heq, PMF.toOuterMeasure_apply]
    simp

private theorem succProbability_listDecodePrunedFailureGame_precision_zero :
    Game.succProbability
      (listDecodePrunedFailureGame (fun _ => 0) (fun _ _ => false) 1) = 1 := by
  classical
  let B : ∀ n, BitString n → Bool := fun _ _ => false
  have hagree : agreement (B 1) (fun _ => false) = 1 := by
    rw [agreement_eq_probability]
    have hconst : (fun r : BitString 1 => (B 1 r) == ((fun _ => false) ⬝ᵥ r)) =
        Function.const _ true := by
      ext r
      simp only [B, dotProduct]
      cases r 0 <;> rfl
    have hmap : (PMF.uniformOfFintype (BitString 1)).map
        (fun r => (B 1 r) == ((fun _ => false) ⬝ᵥ r)) = PMF.pure true := by
      rw [hconst]
      exact PMF.map_const (PMF.uniformOfFintype (BitString 1)) true
    rw [hmap, PMF.pure_apply_self, ENNReal.toReal_one]
  have hfail : ∀ res : List (List Bool) × Unit,
      ¬ ((∀ x : BitString 1,
          1 / 2 + 1 / ((0 : ℕ) : ℝ) ≤ agreement (B 1) x → List.ofFn x ∈ res.1) ∧
        (∀ x : BitString 1, List.ofFn x ∈ res.1 →
          1 / 2 + 1 / (2 * ((0 : ℕ) : ℝ)) ≤ agreement (B 1) x) ∧
        (∀ w ∈ res.1, w.length = 1) ∧
        res.1.Nodup ∧ res.1.length ≤ (0 : ℕ) ^ 2) := by
    rintro res ⟨hcomp, _, _, _, hlen⟩
    have hmem : List.ofFn (fun _ : Fin 1 => false) ∈ res.1 :=
      hcomp (fun _ => false) (by rw [hagree]; norm_num)
    have hnil : res.1 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa using hlen))
    rw [hnil] at hmem
    simp at hmem
  have hmap : listDecodePrunedFailureGame (fun _ => 0) B 1 = PMF.pure true := by
    refine Eq.trans ?_ (PMF.map_const
      (ProbOracleComp.runWith (bitStringOracle (B 1)) (oracleListDecodePruned ⟨1, 0⟩) ()) true)
    unfold listDecodePrunedFailureGame
    dsimp only
    congr 1
    exact funext fun res => @decide_eq_true _ (Classical.propDecidable _) (hfail res)
  change Game.succProbability (listDecodePrunedFailureGame (fun _ => 0) B 1) = 1
  rw [hmap]
  simp [Game.succProbability]

/-! ### 5. Certified concrete attacks and essential boundary witnesses -/

/-- Certified concrete breaks against `id` and `generator id` at concrete parameter `n = 4` and
target budget `ε = 1 / 4`. -/
private theorem test_concrete_attacks :
    IsPPT encBits trivialInverter ∧
      IsPPT encBool idParityPredictor ∧
      IsPPT encBool paddedIdDistinguisher ∧
      ¬ Game.SuccWithin (fun I m => ProbComp.eval (inversionGame id I m))
          (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 4) ∧
      ¬ Game.IndistinguishableWithin
          (fun P m => ProbComp.eval (parityPredictionGame id P m))
          (fun _ _ => PMF.uniformOfFintype Bool) (fun _ (_ : Unit) _ => True)
          (fun _ _ => 1 / 4) ∧
      ¬ Game.IndistinguishableWithin
          (fun D m => ProbComp.eval (prgRealGame (generator id) D m))
          (fun D m => distinguishingGame (BitString.uniformList (m + 1)) (D m))
          (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 4) := by
  refine ⟨isPPT_trivialInverter, isPPT_idParityPredictor, isPPT_paddedIdDistinguisher,
    not_succWithin_inversionGame_id _ _ 4 () trivial (by norm_num),
    not_indistinguishableWithin_parityPrediction_id _ _ 4 () trivial (by norm_num),
    not_indistinguishableWithin_generator_id _ _ 4 () trivial (by norm_num)⟩

/-- Essential boundary witnesses: `k = 0` in `decode` misses the all-ones string `x` with
probability `1` despite agreement `1`, and `precision = 0` causes `listDecodePrunedFailureGame` to
fail with probability `1`. -/
private theorem test_essential_boundary_witnesses :
    (let x : BitString 4 := fun _ => true;
      agreement (fun r => x ⬝ᵥ r) x = 1 ∧
        (decode (fun r => x ⬝ᵥ r) 0).toOuterMeasure
          {list : Finset (BitString 4) | x ∉ list} = 1) ∧
      Game.succProbability (listDecodePrunedFailureGame (fun _ => 0) (fun _ _ => false) 1) = 1 :=
  ⟨decode_parity_zero_masks_failure (n := 4) (by norm_num),
    succProbability_listDecodePrunedFailureGame_precision_zero⟩

end Cslib.Tests.ConcreteGoldreichLevin

end ConcreteGoldreichLevinSection

/-! ## ConcreteGarbling -/

section ConcreteGarblingSection

namespace CslibFrontierTests.Crypto.ConcreteGarbling

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Finite-control budgets, input-reading witness, and zero-state rejection -/

/-- Input- and parameter-reading `prv.sim` adversary: stage 2 returns `true` on `some v` iff
`k ≤ v.fn.length`, and `false` on `none`. -/
private def viewLenSimAdv : ℕ → PrvSimAdversary Unit Unit := fun k =>
  { choose := fun _ => pure (⟨(), []⟩, ())
    guess := fun _ view => pure (view.elim false fun v => decide (k ≤ v.fn.length)) }

/-- Stage 2 of `viewLenSimAdv` inspects both the security parameter `k` and its input view `v`. -/
private theorem viewLenSimAdv_guess_spec (k : ℕ) :
    (viewLenSimAdv k).guess () none = pure false ∧
      (viewLenSimAdv k).guess () (some ⟨List.replicate k false, [], []⟩) = pure true ∧
      (viewLenSimAdv (k + 1)).guess () (some ⟨List.replicate k false, [], []⟩) = pure false := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [viewLenSimAdv]

/-- `viewLenSimAdv` is uniform strict PPT in both stages across all parameters `k`. -/
private theorem isPPT_viewLenSimAdv :
    TwoStage.IsPPT encUnit (encQuery Unit encUnit) (encSilentOption encPrvView) encBool encUnit
      viewLenSimAdv := by
  refine ⟨by simp only [viewLenSimAdv]; ppt, ?_⟩
  simp only [viewLenSimAdv]
  have hfnLen : ComputableInPolyTime (fun p : (ℕ × Unit × Option PrvView) × PrvView =>
      p.2.fn.length)
      (encProd (encProd encUnary (encProd encUnit (encSilentOption encPrvView))) encPrvView)
      encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.length_bits_comp (by polytime))
  have hk : ComputableInPolyTime (fun p : (ℕ × Unit × Option PrvView) × PrvView => p.1.1)
      (encProd (encProd encUnary (encProd encUnit (encSilentOption encPrvView))) encPrvView)
      encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hdec : ComputableInPolyTime
      (fun p : (ℕ × Unit × Option PrvView) × PrvView => decide (p.1.1 ≤ p.2.fn.length))
      (encProd (encProd encUnary (encProd encUnit (encSilentOption encPrvView))) encPrvView)
      encBool :=
    ComputableInPolyTime.binary_le' hk hfnLen
  have hguess : ComputableInPolyTime
      (fun x : ℕ × Unit × Option PrvView => x.2.2.elim false fun v => decide (x.1 ≤ v.fn.length))
      (encProd encUnary (encProd encUnit (encSilentOption encPrvView))) encBool :=
    (by polytime : ComputableInPolyTime (fun x : ℕ × Unit × Option PrvView => x.2.2)
        (encProd encUnary (encProd encUnit (encSilentOption encPrvView)))
        (encSilentOption encPrvView)).optionElimWithInput
      (ComputableInPolyTime.const false) hdec
  ppt

/-- Extract a polynomial finite-control schedule for `viewLenSimAdv` and check monotonicity on both
`TwoStageControlWithin` and `ComputesInControlTimeOn`. -/
private theorem twoStageControlWithin_viewLenSimAdv :
    ∃ budget : ℕ → TwoStageControlBudget,
      TwoStageControlBudget.IsPolynomial budget ∧
      ∀ k, TwoStageControlWithin encUnit (encQuery Unit encUnit) (encSilentOption encPrvView)
        encBool encUnit k
        ⟨⟨(budget k).choose.tapes + 1, (budget k).choose.states + 1, (budget k).choose.steps + 1⟩,
          ⟨(budget k).guess.tapes, (budget k).guess.states, (budget k).guess.coeff + 1,
            (budget k).guess.degree⟩⟩
        viewLenSimAdv := by
  obtain ⟨budget, hpoly, hwithin⟩ := twoStage_exists_polyControlSchedule isPPT_viewLenSimAdv
  refine ⟨budget, hpoly, fun k => (hwithin k).mono ⟨?_, ?_⟩⟩
  · exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
  · exact ⟨le_rfl, le_rfl, Nat.le_succ _, le_rfl⟩

/-- Non-vacuity check: `TwoStageControlWithin` rejects zero stage-1 and stage-2 control states on
`viewLenSimAdv`, and a `ComputesInControlTimeOn` witness yields `ComputesInTimeOn`. -/
private theorem controlTime_witness_checks (k : ℕ) :
    ¬ TwoStageControlWithin encUnit (encQuery Unit encUnit) (encSilentOption encPrvView)
        encBool encUnit k ⟨⟨2, 0, 100⟩, ⟨2, 4, 1, 1⟩⟩ viewLenSimAdv ∧
      ¬ TwoStageControlWithin encUnit (encQuery Unit encUnit) (encSilentOption encPrvView)
        encBool encUnit k ⟨⟨2, 4, 100⟩, ⟨2, 0, 1, 1⟩⟩ viewLenSimAdv :=
  ⟨not_twoStageControlWithin_choose_zero_states k 2 100 ⟨2, 4, 1, 1⟩ viewLenSimAdv,
    not_twoStageControlWithin_guess_zero_states k ⟨2, 4, 100⟩ 2 1 1 viewLenSimAdv⟩

/-- Boundary two-stage adversary whose stage-2 output length `2 ^ n` is constant (`1`) at `n = 0`
but grows exponentially across `n : ℕ`. -/
private def expGuessTwoStage : ℕ → TwoStage Unit Unit Unit (List Bool) Unit :=
  fun n => ⟨fun _ => pure ((), ()), fun _ _ => pure (List.replicate (2 ^ n) true)⟩

/-- Boundary witness: because `TwoStageControlWithin` bounds stage 2 globally across all `n : ℕ`
(independent of `k`), `expGuessTwoStage` is rejected at `k = 0` for every budget. -/
theorem not_twoStageControlWithin_expGuess_zero (budget : TwoStageControlBudget) :
    ¬ TwoStageControlWithin encUnit encUnit encUnit encBits encUnit 0 budget expGuessTwoStage := by
  rintro ⟨_, ⟨T₂, hT₂, hctrl⟩⟩
  have hpoly : PolynomiallyBounded (fun n =>
      budget.guess.eval (encProd encUnary (encProd encUnit encUnit) (n, (), ())).length) := by
    have hlen : ∀ n,
        (encProd encUnary (encProd encUnit encUnit) (n, (), ())).length = 2 * n + 2 := by
      intro n
      simp only [length_encProd, encUnary_apply, show (encUnit ()).length = 0 from rfl,
        List.length_replicate]
    simp_rw [hlen, PolyControlBudget.eval]
    fun_prop
  obtain ⟨n, hn⟩ := hpoly.eventually_lt_two_pow.exists
  have hsupp : List.replicate (2 ^ n) true ∈
      (ProbComp.eval ((expGuessTwoStage n).guess () ())).support := by
    simp [expGuessTwoStage]
  have hlen_le := hctrl.computesInTimeOn.length_le (n, (), ()) hsupp
  have hle : 2 ^ n ≤
      budget.guess.eval (encProd encUnary (encProd encUnit encUnit) (n, (), ())).length := by
    have hbits : (encBits (List.replicate (2 ^ n) true)).length = 2 ^ n := by simp
    exact hbits ▸ hlen_le.trans (hT₂ (n, (), ()))
  omega

private theorem computesInTimeOn_of_viewLenSimAdv :
    ∃ (states : ℕ) (T : ℕ × Unit × Option PrvView → ℕ),
      ComputesInTimeOn (encProd encUnary (encProd encUnit (encSilentOption encPrvView))) encBool
        T (fun ⟨n, state, view⟩ => (viewLenSimAdv n).guess state view) ∧
      0 < states := by
  obtain ⟨budget, _, hwithin⟩ := twoStageControlWithin_viewLenSimAdv
  obtain ⟨_, ⟨T₂, _, hctrl₂⟩⟩ := hwithin 0
  refine ⟨(budget 0).guess.states, T₂, hctrl₂.computesInTimeOn, ?_⟩
  by_contra hzero
  have h0 : (budget 0).guess.states = 0 := by omega
  rw [h0] at hctrl₂
  exact not_computesInControlTimeOn_zero_states hctrl₂

/-! ### 4. Concrete non-vacuity witness refutations -/

private def testAndCircuit : ValidCircuit :=
  ⟨⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ => (· && ·)⟩, by decide⟩

private def testAndSimAdv : ℕ → PrvSimAdversary ValidCircuit Unit :=
  fun _ => ⟨fun _ => pure (⟨testAndCircuit, [true, false]⟩, ()), fun _ _ => pure false⟩

example :
    ProbOracleComp.IsQueryBounded
      (PointPermute.prvSimReduction (fun key _ => key) testAndSimAdv (fun _ => 3) 5 []) 8 ∧
    (labelReduction
      (PointPermute.prvSimReduction (fun key _ => key) testAndSimAdv (fun _ => 3))
      (5 + 1) []).IsQueryBounded 16 ∧
    Experiment.advantage
        (Garbling.prvSimExperiment (PointPermute.scheme fun key _ => key) phiTopo 5
          (PointPermute.simWord (fun key _ => key) 5) (testAndSimAdv 5) false)
        (Garbling.prvSimExperiment (PointPermute.scheme fun key _ => key) phiTopo 5
          (PointPermute.simWord (fun key _ => key) 5) (testAndSimAdv 5) true) =
      dyadicSize 3 *
        Game.advantage
          (ProbComp.eval (prfRealGame id (fun key _ => key)
            (labelReduction
              (PointPermute.prvSimReduction (fun key _ => key) testAndSimAdv (fun _ => 3)))
            (5 + 1)))
          (ProbComp.eval (prfIdealGame id id
            (labelReduction
              (PointPermute.prvSimReduction (fun key _ => key) testAndSimAdv (fun _ => 3)))
            (5 + 1))) := by
  have hmem_eq :
      ∀ query state, (query, state) ∈ (ProbComp.eval ((testAndSimAdv 5).choose ())).support →
        query = ⟨testAndCircuit, [true, false]⟩ := by
    rintro query state hmem
    simp only [testAndSimAdv, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hmem
    exact hmem.1
  have hgate :
      ∀ query state, (query, state) ∈ (ProbComp.eval ((testAndSimAdv 5).choose ())).support →
        query.input.length = query.fn.val.n → query.fn.val.q ≤ 1 :=
    fun q st hm _ => by rw [hmem_eq q st hm]; decide
  have hP :
      ∀ query state, (query, state) ∈ (ProbComp.eval ((testAndSimAdv 5).choose ())).support →
        query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ 3 :=
    fun q st hm _ => by rw [hmem_eq q st hm]; decide
  exact ⟨PointPermute.isQueryBounded_prvSimReduction_of_gateCap testAndSimAdv (fun _ => 3) 5 1
      hgate,
    PointPermute.isQueryBounded_labelReduction_prvSimReduction_of_gateCap (fun key _ => key)
      testAndSimAdv (fun _ => 3) 5 1 hgate,
    PointPermute.prvSimAdvantage_simWord_eq_dyadicSize_mul_prfAdvantage (fun key _ => key)
      (fun _ _ _ => rfl) testAndSimAdv (fun _ => 3) 5 hP (by norm_num)⟩

private theorem pointPermute_not_autWithin (family : List Bool → List Bool → List Bool) :
    ¬ Game.SuccWithin
      (fun (A : ℕ → AutAdversary ValidCircuit Unit) k =>
        ProbComp.eval (autExperiment (PointPermute.scheme family) k (A k)))
      (fun _ (_ : Unit) A => A 0 = PointPermute.flipForger family)
      (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  PointPermute.not_autWithin_flipForger (k := 0) (r := ()) rfl (by norm_num)

/-- Leaky `1`-bit garbling scheme that exposes the plaintext input inside `encode`. -/
private def leakyZeroScheme : Scheme Unit where
  inLen _ := 1
  outLen _ := 1
  size _ := 0
  ev _ _ := [false]
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode _ x := x
  evalGarbled _ _ := [false]
  decode _ _ := some [false]

/-- Compatible side information for `leakyZeroScheme` (`inLen = 1`). -/
private def leakySideInfo : SideInfo Unit Unit where
  phi _ := ()
  inLen _ := 1
  outLen _ := 1
  size _ := 0

/-- Witness `prv.ind` adversary for `leakyZeroScheme`. -/
private def leakyPrvIndAdv : PrvIndAdversary Unit Unit :=
  { choose := fun _ => pure (⟨⟨(), [false]⟩, ⟨(), [true]⟩⟩, ())
    guess := fun _ v => pure (v == some ⟨[], [true], []⟩) }

/-- Witness `prv.sim` adversary for `leakyZeroScheme`. -/
private def leakyPrvSimAdv : PrvSimAdversary Unit Unit :=
  { choose := fun _ => pure (⟨(), [true]⟩, ())
    guess := fun _ v => pure (v == some ⟨[], [true], []⟩) }

/-- Witness `obv.ind` adversary for `leakyZeroScheme`. -/
private def leakyObvIndAdv : ObvIndAdversary Unit Unit :=
  { choose := fun _ => pure (⟨⟨(), [false]⟩, ⟨(), [true]⟩⟩, ())
    guess := fun _ v => pure (v == some ⟨[], [true]⟩) }

/-- Witness `prv1` adversary for `leakyZeroScheme`. -/
private def leakyPrv1Adv : Prv1Adversary Unit Unit Unit :=
  { chooseFn := pure ((), ())
    chooseInput := fun _ _ => pure ([true], ())
    guess := fun _ v => pure (v == some [true]) }

private def constZeroPrvSim : PrvSimulator Unit := fun _ _ => pure ⟨[], [], []⟩

private def constZeroPrv1Sim : Prv1Simulator Unit Unit :=
  { garble := fun _ => pure (⟨[], []⟩, ())
    input := fun _ _ => pure [] }

private theorem advantage_eq_one_of_pure {g₀ g₁ : Game}
    (h₀ : g₀ = PMF.pure false) (h₁ : g₁ = PMF.pure true) :
    Game.advantage g₀ g₁ = 1 := by
  rw [h₀, h₁, Game.advantage_comm, Game.advantage_pure_false, Game.succProbability]
  simp

private theorem leaky_prvInd_witness :
    Experiment.advantage (prvIndExperiment leakyZeroScheme leakySideInfo 0 leakyPrvIndAdv false)
      (prvIndExperiment leakyZeroScheme leakySideInfo 0 leakyPrvIndAdv true) = 1 :=
  advantage_eq_one_of_pure
    (by
      have hbeq : (({ fn := [], input := [false], decInfo := [] } : PrvView) ==
          { fn := [], input := [true], decInfo := [] }) = false := by decide
      simp [prvIndExperiment, prvIndValid, leakyPrvIndAdv, leakyZeroScheme, leakySideInfo,
        MessagePair.select, Scheme.prvView, Scheme.garble, Scheme.coins, hbeq])
    (by
      simp [prvIndExperiment, prvIndValid, leakyPrvIndAdv, leakyZeroScheme, leakySideInfo,
        MessagePair.select, Scheme.prvView, Scheme.garble, Scheme.coins])

private theorem leaky_prvSim_witness :
    Experiment.advantage
      (prvSimExperiment leakyZeroScheme leakySideInfo 0 constZeroPrvSim leakyPrvSimAdv false)
      (prvSimExperiment leakyZeroScheme leakySideInfo 0 constZeroPrvSim leakyPrvSimAdv true) = 1 :=
  advantage_eq_one_of_pure
    (by
      have hbeq : (({ fn := [], input := [], decInfo := [] } : PrvView) ==
          { fn := [], input := [true], decInfo := [] }) = false := by decide
      simp [prvSimExperiment, leakyPrvSimAdv, leakyZeroScheme, constZeroPrvSim, hbeq])
    (by
      simp [prvSimExperiment, leakyPrvSimAdv, leakyZeroScheme, Scheme.prvView, Scheme.garble,
        Scheme.coins])

private theorem leaky_obvInd_witness :
    Experiment.advantage (obvIndExperiment leakyZeroScheme leakySideInfo 0 leakyObvIndAdv false)
      (obvIndExperiment leakyZeroScheme leakySideInfo 0 leakyObvIndAdv true) = 1 :=
  advantage_eq_one_of_pure
    (by
      have hbeq : (({ fn := [], input := [false] } : ObvView) ==
          { fn := [], input := [true] }) = false := by decide
      simp [obvIndExperiment, obvIndValid, leakyObvIndAdv, leakyZeroScheme, leakySideInfo,
        MessagePair.select, Scheme.obvView, Scheme.garble, Scheme.coins, hbeq])
    (by
      simp [obvIndExperiment, obvIndValid, leakyObvIndAdv, leakyZeroScheme, leakySideInfo,
        MessagePair.select, Scheme.obvView, Scheme.garble, Scheme.coins])

private theorem leaky_prv1_witness :
    Experiment.advantage
      (prv1Experiment leakyZeroScheme leakySideInfo 0 constZeroPrv1Sim leakyPrv1Adv false)
      (prv1Experiment leakyZeroScheme leakySideInfo 0 constZeroPrv1Sim leakyPrv1Adv true) = 1 :=
  advantage_eq_one_of_pure
    (by simp [prv1Experiment, leakyPrv1Adv, leakyZeroScheme, leakySideInfo, constZeroPrv1Sim])
    (by simp [prv1Experiment, leakyPrv1Adv, leakyZeroScheme, Scheme.garble, Scheme.coins])

/-- Checked refutations of concrete `prv.ind`, `prv.sim`, `obv.ind`, and `prv1` security at
bound `1 / 2` on `leakyZeroScheme` using `Game.IndistinguishableWithin.not_of_lt`. -/
private theorem leakyZeroScheme_refutations :
    ¬ Game.IndistinguishableWithin
        (fun A k => ProbComp.eval (prvIndExperiment leakyZeroScheme leakySideInfo k (A k) false))
        (fun A k => ProbComp.eval (prvIndExperiment leakyZeroScheme leakySideInfo k (A k) true))
        (fun _ (_ : Unit) (A : ℕ → PrvIndAdversary Unit Unit) => A 0 = leakyPrvIndAdv)
        (fun _ _ => (2 : ℝ≥0)⁻¹) ∧
      ¬ Game.IndistinguishableWithin
        (prvSimGame leakyZeroScheme leakySideInfo (fun _ => constZeroPrvSim) false)
        (prvSimGame leakyZeroScheme leakySideInfo (fun _ => constZeroPrvSim) true)
        (fun _ (_ : Unit) (B : ℕ → PrvSimAdversary Unit Unit) => B 0 = leakyPrvSimAdv)
        (fun _ _ => (2 : ℝ≥0)⁻¹) ∧
      ¬ Game.IndistinguishableWithin
        (fun A k => ProbComp.eval (obvIndExperiment leakyZeroScheme leakySideInfo k (A k) false))
        (fun A k => ProbComp.eval (obvIndExperiment leakyZeroScheme leakySideInfo k (A k) true))
        (fun _ (_ : Unit) (A : ℕ → ObvIndAdversary Unit Unit) => A 0 = leakyObvIndAdv)
        (fun _ _ => (2 : ℝ≥0)⁻¹) ∧
      ¬ Game.IndistinguishableWithin
        (fun A k => ProbComp.eval
          (prv1Experiment leakyZeroScheme leakySideInfo k constZeroPrv1Sim (A k) false))
        (fun A k => ProbComp.eval
          (prv1Experiment leakyZeroScheme leakySideInfo k constZeroPrv1Sim (A k) true))
        (fun _ (_ : Unit) (A : ℕ → Prv1Adversary Unit Unit Unit) => A 0 = leakyPrv1Adv)
        (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  ⟨Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => leakyPrvIndAdv) rfl
      (by
        change (2 : ℝ≥0)⁻¹ <
          Experiment.advantage
            (prvIndExperiment leakyZeroScheme leakySideInfo 0 leakyPrvIndAdv false)
            (prvIndExperiment leakyZeroScheme leakySideInfo 0 leakyPrvIndAdv true)
        rw [leaky_prvInd_witness]
        norm_num),
    Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => leakyPrvSimAdv) rfl
      (by
        change (2 : ℝ≥0)⁻¹ <
          Experiment.advantage
            (prvSimExperiment leakyZeroScheme leakySideInfo 0 constZeroPrvSim leakyPrvSimAdv false)
            (prvSimExperiment leakyZeroScheme leakySideInfo 0 constZeroPrvSim leakyPrvSimAdv true)
        rw [leaky_prvSim_witness]
        norm_num),
    Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => leakyObvIndAdv) rfl
      (by
        change (2 : ℝ≥0)⁻¹ <
          Experiment.advantage
            (obvIndExperiment leakyZeroScheme leakySideInfo 0 leakyObvIndAdv false)
            (obvIndExperiment leakyZeroScheme leakySideInfo 0 leakyObvIndAdv true)
        rw [leaky_obvInd_witness]
        norm_num),
    Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => leakyPrv1Adv) rfl
      (by
        change (2 : ℝ≥0)⁻¹ <
          Experiment.advantage
            (prv1Experiment leakyZeroScheme leakySideInfo 0 constZeroPrv1Sim leakyPrv1Adv false)
            (prv1Experiment leakyZeroScheme leakySideInfo 0 constZeroPrv1Sim leakyPrv1Adv true)
        rw [leaky_prv1_witness]
        norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteGarbling

end ConcreteGarblingSection

/-! ## ConcreteLiuPass -/

section ConcreteLiuPassSection

namespace CslibFrontierTests.Crypto.ConcreteLiuPass

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Filter Turing.MultiTapeTM
open scoped NNReal ENNReal

private def WithinConstZero (n r : ℕ) (H : List Bool → ProbComp ℕ) : Prop :=
  (∀ x : List Bool, x.length = n → ProbComp.eval (H x) = PMF.pure 0) ∧ 1 ≤ r

private def WithinZeroDecoder (n r : ℕ) (A : Inverter) : Prop :=
  (∀ w : List Bool, ProbComp.eval (A n w) =
    PMF.pure (BitString.binaryWord (LiuPassConverse.lenWidth n)
      (Cslib.Encoding.undelimit w).length)) ∧
  1 ≤ r

private theorem kolmogorov_largeWindow_behavioral_break_test :
    WithinConstZero 2 1 constZeroHeuristic ∧
    ¬ WithinConstZero 2 1 (fun _ => pure 1) ∧
    (Game.succProbability (kolmogorovOneSidedGame (fun m => m + 1)
      LiuPassConverse.maxComplexity constZeroHeuristic 2) = 1) ∧
    (Game.succProbability (kolmogorovApproxGame (fun m => m + 1)
      LiuPassConverse.maxComplexity constZeroHeuristic 2) = 1) ∧
    (¬ Game.SuccWithin (kolmogorovOneSidedGame (fun m => m + 1) LiuPassConverse.maxComplexity)
      WithinConstZero (fun _ _ => (3 / 4 : ℝ≥0))) ∧
    (¬ Game.SuccWithin (kolmogorovApproxGame (fun m => m + 1) LiuPassConverse.maxComplexity)
      WithinConstZero (fun _ _ => (3 / 4 : ℝ≥0))) := by
  have hadm : WithinConstZero 2 1 constZeroHeuristic :=
    ⟨fun _ _ => by simp [constZeroHeuristic], le_rfl⟩
  have hrej : ¬ WithinConstZero 2 1 (fun _ => pure 1) := by
    rintro ⟨h, -⟩
    have h0 := congrFun (congrArg DFunLike.coe (h [false, false] rfl)) 1
    simp at h0
  refine ⟨hadm, hrej,
    succProbability_kolmogorovOneSided_largeWindow_eq_one (by omega) le_rfl,
    succProbability_kolmogorovApprox_largeWindow_eq_one (by omega) le_rfl,
    not_kolmogorovOneSided_largeWindow_succWithin (by omega) le_rfl hadm (by norm_num),
    not_kolmogorovApprox_largeWindow_succWithin (by omega) le_rfl hadm (by norm_num)⟩

/-- Boundary regression witness: at `t = 0`, `timeBounded (fun _ => 0) x = ⊤`, so
`constZeroHeuristic` has success probability `0` (not `1`) across exact, one-sided, and symmetric
prediction games. -/
example :
    Game.succProbability (kolmogorovExactGame (fun _ => 0) constZeroHeuristic 2) = 0 ∧
    Game.succProbability (kolmogorovOneSidedGame (fun _ => 0)
      LiuPassConverse.maxComplexity constZeroHeuristic 2) = 0 ∧
    Game.succProbability (kolmogorovApproxGame (fun _ => 0)
      LiuPassConverse.maxComplexity constZeroHeuristic 2) = 0 :=
  ⟨succProbability_kolmogorovExact_zeroTime_eq_zero rfl constZeroHeuristic,
    succProbability_kolmogorovOneSided_zeroTime_eq_zero rfl constZeroHeuristic,
    succProbability_kolmogorovApprox_zeroTime_eq_zero rfl constZeroHeuristic⟩

private theorem liuPassCore_zeroTime_behavioral_break_test :
    WithinZeroDecoder 2 1 liuPassZeroTimeInverter ∧
    ¬ WithinZeroDecoder 2 1 (fun _ _ => pure []) ∧
    (Game.succProbability (ProbComp.eval (OneWayReindex.familyInversionGame
      LiuPassConverse.inputSchedule (LiuPassConverse.liuPassCore fun _ => 0)
      liuPassZeroTimeInverter 2)) = 1) ∧
    (¬ Game.SuccWithin
      (fun A m => ProbComp.eval (OneWayReindex.familyInversionGame
        LiuPassConverse.inputSchedule (LiuPassConverse.liuPassCore fun _ => 0) A m))
      WithinZeroDecoder (fun _ _ => (1 / 2 : ℝ≥0))) := by
  have hadm : WithinZeroDecoder 2 1 liuPassZeroTimeInverter :=
    ⟨fun _ => by simp [liuPassZeroTimeInverter], le_rfl⟩
  have hrej : ¬ WithinZeroDecoder 2 1 (fun _ _ => pure []) := by
    rintro ⟨h, -⟩
    have h0 : BitString.binaryWord (LiuPassConverse.lenWidth 2) 0 = [] := by
      simpa using congrFun (congrArg DFunLike.coe (h [])) []
    have hlen := congrArg List.length h0
    rw [BitString.length_binaryWord (pow_pos (by norm_num) _), List.length_nil] at hlen
    dsimp [LiuPassConverse.lenWidth] at hlen
    omega
  refine ⟨hadm, hrej,
    succProbability_familyInversionGame_liuPassCore_zeroTime_eq_one (n := 2) rfl,
    not_familyInversion_liuPassCore_zeroTime_succWithin (n := 2) rfl hadm (by norm_num)⟩

/-! ### Non-vacuous `CondEPPRG` test for `mildlyHardOnAverage_of_concrete_generator_within` -/

private def testStretch (n : ℕ) : ℕ := n + 3 * Nat.log 2 n

private def testSeedLen (m : ℕ) : ℕ :=
  Nat.findGreatest (fun k => testStretch k ≤ m) m + 1

private theorem lt_testStretch_testSeedLen (m : ℕ) :
    m < testStretch (testSeedLen m) ∧ testStretch (testSeedLen m) ≤ m + 4 := by
  let n₀ := Nat.findGreatest (fun k => testStretch k ≤ m) m
  have hn₀_le : n₀ ≤ m := Nat.findGreatest_le m
  have hn₀_spec : testStretch n₀ ≤ m :=
    Nat.findGreatest_spec (P := fun k => testStretch k ≤ m) (Nat.zero_le m) (by simp [testStretch])
  have hgt : m < testStretch (n₀ + 1) := by
    rcases hn₀_le.lt_or_eq with hlt | heq
    · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest
        (P := fun k => testStretch k ≤ m) (Nat.lt_succ_self n₀) (by omega))
    · simp only [heq, testStretch]; omega
  have hsucc : testStretch (n₀ + 1) ≤ testStretch n₀ + 4 := by
    dsimp [testStretch]
    linarith [Nat.mul_le_mul_left 3 (Nat.log_add_one_le 2 n₀)]
  exact ⟨hgt, hsucc.trans (by omega)⟩

private theorem tendsto_testSeedLen : Tendsto testSeedLen atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun N => ⟨4 * N, fun m hm => by_contra fun hlt => ?_⟩
  have hgt := (lt_testStretch_testSeedLen m).1
  dsimp [testStretch] at hgt
  nlinarith [Nat.log_le_self 2 (testSeedLen m)]

private theorem testSeedLen_le {m : ℕ} (hm : 2 ≤ m) : testSeedLen m ≤ m := by
  by_contra hlt
  have hfg : Nat.findGreatest (fun k => testStretch k ≤ m) m = m := by
    have hle := Nat.findGreatest_le (P := fun k => testStretch k ≤ m) m
    dsimp [testSeedLen] at hlt; omega
  have hspec := Nat.findGreatest_spec (P := fun k => testStretch k ≤ m) (Nat.zero_le m)
    (by simp [testStretch])
  rw [hfg, testStretch] at hspec
  have hlog : 1 ≤ Nat.log 2 m := Nat.log_pos Nat.one_lt_two hm
  omega

private def testThresholdVal (c n : ℕ) : ℕ :=
  testStretch n - c - (2 * Nat.log 2 n + 3)

private theorem computableInPolyTime_testThresholdVal (c : ℕ) :
    ComputableInPolyTime (testThresholdVal c) encUnary encUnary := by
  unfold testThresholdVal
  have hstr : ComputableInPolyTime testStretch encUnary encUnary :=
    ComputableInPolyTime.unary_add' .id'
      (.unary_mul' (.const 3) ComputableInPolyTime.unary_log_two)
  exact ComputableInPolyTime.unary_sub' (hstr.unary_sub' (.const c))
    (.unary_add' (.unary_mul' (.const 2) ComputableInPolyTime.unary_log_two) (.const 3))

private theorem condEPPRG_satisfies_concrete_generator_within_test
    {G : List Bool → List Bool} {α : ℕ}
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) 3 α) :
    ∃ t : ℕ → ℕ, Cslib.Complexity.MildlyHardOnAverageENat (Kolmogorov.timeBounded t) := by
  obtain ⟨hG_poly, hG_len, E, hE, hG_sec, hG_ent⟩ := hG
  let truncG : ℕ × List Bool → List Bool := fun p => (G p.2).take ((G p.2).length - p.1)
  have htrunc_poly : ComputableInPolyTime truncG (encProd encUnary encBits) encBits := by
    have hGp := hG_poly.comp (ComputableInPolyTime.snd encUnary encBits)
    exact ComputableInPolyTime.bitsTakeWithInput hGp
      (((ComputableInPolyTime.encoding_length encBits).comp hGp).unary_sub' (by fun_prop))
  obtain ⟨p₀, c_sim, hp₀_ge, hp₀_mono, hbound₀⟩ :=
    Kolmogorov.exists_timeBounded_of_computableInPolyTime htrunc_poly
  let t (m : ℕ) : ℕ := p₀.eval (m + 9)
  let pG (m : ℕ) : PMF (BitString m) :=
    (PMF.uniformOfFinset (E (testSeedLen m)) (hE _)).map fun x =>
      BitString.ofList m ((G (List.ofFn x)).take m)
  let k (m : ℕ) : ℕ := 2 * Nat.log 2 (testSeedLen m) + 3
  let c_off (m : ℕ) : ℕ := testStretch (testSeedLen m) - m
  let B (m : ℕ) : ℝ :=
    (testSeedLen m : ℝ) - (α : ℝ) * (Nat.log 2 (testSeedLen m) : ℝ) - (c_off m : ℝ)
  let threshDist (c : ℕ) (H : List Bool → ProbComp ℕ) : Distinguisher := fun n y =>
    (fun v => decide (testThresholdVal c n ≤ v)) <$> H (y.take (testStretch n - c))
  have hthresh_ppt (c : ℕ) {H : List Bool → ProbComp ℕ}
      (hH : IsPPTOn encBits encNat H) : IsPPT encBool (threshDist c H) := by
    have hp1 := ComputableInPolyTime.fst encUnary encBits
    have hstr : ComputableInPolyTime (fun n => testStretch n - c) encUnary encUnary :=
      ComputableInPolyTime.unary_sub' (.unary_add' .id'
        (.unary_mul' (.const 3) ComputableInPolyTime.unary_log_two)) (.const c)
    have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take (testStretch p.1 - c))
        (encProd encUnary encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (.snd encUnary encBits) (hstr.comp hp1)
    have hval : ComputableInPolyTime
        (fun pair : (ℕ × List Bool) × ℕ => testThresholdVal c pair.1.1)
        (encProd (encProd encUnary encBits) encNat) encUnary :=
      (computableInPolyTime_testThresholdVal c).comp (hp1.comp (.fst _ _))
    refine (hH.preprocess hprep).map_with ?_
    simpa [threshDist] using hval.unary_le' (hval.binary_min_unary' (.snd _ _))
  classical
  let thr (H : List Bool → ProbComp ℕ) (hH : IsPPTOn encBits encNat H) : ℕ :=
    (eventually_atTop.mp (eventually_all.mpr fun c : Fin 5 =>
      hG_sec (threshDist c.val H) (hthresh_ppt c.val hH))).choose
  have hthr_spec (H : List Bool → ProbComp ℕ) (hH : IsPPTOn encBits encNat H)
      (n : ℕ) (hn : thr H hH ≤ n) (c : Fin 5) :
      (Game.advantage
        ((((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).bind
          fun y => ProbComp.eval (threshDist c.val H n y))
        ((BitString.uniformList (n + 3 * Nat.log 2 n)).bind
          fun y => ProbComp.eval (threshDist c.val H n y)) : ℝ) ≤ 1 / (n : ℝ) ^ 2 :=
    (eventually_atTop.mp (eventually_all.mpr fun c : Fin 5 =>
      hG_sec (threshDist c.val H) (hthresh_ppt c.val hH))).choose_spec n hn c
  let WithinH (m r : ℕ) (H : List Bool → ProbComp ℕ) : Prop :=
    ∃ hH : IsPPTOn encBits encNat H, thr H hH ≤ r ∧ r ≤ testSeedLen m
  let WithinPRG (m r : ℕ) (D : ℕ → List Bool → ProbComp Bool) : Prop :=
    ∃ (H : List Bool → ProbComp ℕ) (hH : IsPPTOn encBits encNat H),
      thr H hH ≤ r ∧ r ≤ testSeedLen m ∧
        ∀ len y, D len y = ((fun v => decide (len - k m ≤ v)) <$> H y)
  let εPRG (m _ : ℕ) : ℝ≥0 := Real.toNNReal (1 / (testSeedLen m : ℝ) ^ 2)
  have ht_ev : ∀ᶠ m in atTop, m + 1 ≤ t m := .of_forall fun m =>
    (Nat.succ_le_succ (Nat.le_add_right m 9)).trans (hp₀_ge (m + 9))
  have hB3_ev : ∀ᶠ m in atTop, 3 ≤ B m := by
    filter_upwards
      [tendsto_testSeedLen.eventually (Nat.eventually_add_mul_log_le 8 α Nat.one_lt_two)]
      with m hm
    have hc : c_off m ≤ 4 := by
      dsimp [c_off]; have := lt_testStretch_testSeedLen m; omega
    have h1 : (8 : ℝ) + (α : ℝ) * (Nat.log 2 (testSeedLen m) : ℝ) ≤ testSeedLen m := by
      exact_mod_cast hm
    have h2 : (c_off m : ℝ) ≤ 4 := by exact_mod_cast hc
    dsimp [B]; linarith
  have hent_ev : ∀ᶠ m in atTop, B m ≤ entropy (pG m) := by
    filter_upwards [tendsto_testSeedLen.eventually hG_ent] with m hn_ent
    have hm_le : m ≤ testStretch (testSeedLen m) := (lt_testStretch_testSeedLen m).1.le
    have htake := entropy_ofList_take_ge hm_le
      ((PMF.uniformOfFinset (E (testSeedLen m)) (hE _)).map fun x =>
        BitString.ofList (testStretch (testSeedLen m)) (G (List.ofFn x)))
    have hpG_eq :
        ((PMF.uniformOfFinset (E (testSeedLen m)) (hE _)).map fun x =>
            BitString.ofList (testStretch (testSeedLen m)) (G (List.ofFn x))).map
          (fun y => BitString.ofList m ((List.ofFn y).take m)) = pG m := by
      simp only [pG, PMF.map_comp, Function.comp_def]
      congr 1 with x
      rw [BitString.ofFn_ofList (by rw [hG_len, List.length_ofFn]; rfl)]
    rw [hpG_eq] at htake
    have hsub : ((testStretch (testSeedLen m) - m : ℕ) : ℝ) = c_off m := rfl
    dsimp [B, testStretch] at *; linarith [hn_ent, htake, hsub]
  have hlow_ev : ∀ᶠ m in atTop, ∀ x ∈ (pG m).support,
      Kolmogorov.timeBounded t (List.ofFn x) < ((m - k m : ℕ) : ℕ∞) := by
    filter_upwards
      [tendsto_testSeedLen.eventually (Nat.eventually_le_log (c_sim + 17) Nat.one_lt_two),
      eventually_ge_atTop 2] with m hlog hm2 x hx
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    have hm_ge : testSeedLen m ≤ m := testSeedLen_le hm2
    have hc : c_off m ≤ 4 := by
      dsimp [c_off]; have := lt_testStretch_testSeedLen m; omega
    have hm_le : m ≤ (G (List.ofFn s)).length := by
      rw [hG_len, List.length_ofFn]; exact (lt_testStretch_testSeedLen m).1.le
    have htrunc : truncG (c_off m, List.ofFn s) = (G (List.ofFn s)).take m := by
      dsimp [truncG, c_off]; rw [hG_len, List.length_ofFn]; congr 1
      have := (lt_testStretch_testSeedLen m).1.le; dsimp [testStretch] at *; omega
    have hlen_enc : (encProd encUnary encBits (c_off m, List.ofFn s)).length ≤
        testSeedLen m + 9 := by
      rw [length_encProd, encUnary_apply, List.length_replicate, encBits_apply, List.length_ofFn]
      omega
    have htb : Kolmogorov.timeBounded t ((G (List.ofFn s)).take m) ≤
        ((testSeedLen m + 9 + c_sim : ℕ) : ℕ∞) := by
      have hk := hbound₀ (t := t) (c_off m, List.ofFn s) (by
        rw [htrunc, List.length_take_of_le hm_le]
        exact hp₀_mono (hlen_enc.trans (Nat.add_le_add_right hm_ge 9)))
      rw [htrunc] at hk
      exact hk.trans (Nat.cast_le.mpr (Nat.add_le_add_right hlen_enc c_sim))
    rw [BitString.ofFn_ofList (List.length_take_of_le hm_le)]
    refine htb.trans_lt (ENat.natCast_lt_natCast.mpr ?_)
    have hlog_le : Nat.log 2 (testSeedLen m) ≤ testSeedLen m := Nat.log_le_self 2 _
    dsimp [k, testStretch] at *
    have hstr := (lt_testStretch_testSeedLen m).2
    dsimp [testStretch] at hstr
    omega
  have hPRG : Game.IndistinguishableWithin
      (fun D m => (pG m).map List.ofFn |>.bind fun y => ProbComp.eval (D m y))
      (fun D m => (BitString.uniformList m).bind fun y => ProbComp.eval (D m y))
      WithinPRG εPRG := by
    intro m r D ⟨H, hH, hthr, hr_le, hD⟩
    have hc : c_off m < 5 := by
      dsimp [c_off]; have := (lt_testStretch_testSeedLen m).2; omega
    have hm_le_str : m ≤ testStretch (testSeedLen m) := (lt_testStretch_testSeedLen m).1.le
    have hc_eq : testStretch (testSeedLen m) - c_off m = m := by
      dsimp [c_off]; exact Nat.sub_sub_self hm_le_str
    have hth_eq : m - k m = testThresholdVal (c_off m) (testSeedLen m) := by
      dsimp [testThresholdVal, k]; rw [hc_eq]
    have hreal_eq : ((pG m).map List.ofFn |>.bind fun y => ProbComp.eval (D m y)) =
        (((PMF.uniformOfFinset (E (testSeedLen m)) (hE _)).map List.ofFn).map G).bind
          fun y => ProbComp.eval (threshDist (c_off m) H (testSeedLen m) y) := by
      simp only [pG, PMF.map_comp, PMF.bind_map, Function.comp_def, hD, threshDist,
        ProbComp.eval_map]
      refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
      have hm_le : m ≤ (G (List.ofFn s)).length := by
        rw [hG_len, List.length_ofFn]; exact hm_le_str
      rw [BitString.ofFn_ofList (List.length_take_of_le hm_le), hc_eq, hth_eq]
    have hideal_eq : ((BitString.uniformList m).bind fun y => ProbComp.eval (D m y)) =
        (BitString.uniformList (testSeedLen m + 3 * Nat.log 2 (testSeedLen m))).bind
          fun y => ProbComp.eval (threshDist (c_off m) H (testSeedLen m) y) := by
      rw [← BitString.uniformList_take hm_le_str, PMF.bind_map]
      simp only [hD, threshDist, hc_eq, hth_eq, ProbComp.eval_map, Function.comp_def]
      rfl
    have hadv := hthr_spec H hH (testSeedLen m) (hthr.trans hr_le) ⟨c_off m, hc⟩
    dsimp only
    rw [hreal_eq, hideal_eq]
    exact NNReal.coe_le_coe.mp (hadv.trans_eq (Real.coe_toNNReal _ (by positivity)).symm)
  have hwithin : ∀ m r H, WithinH m r H →
      WithinPRG m r fun len y => (fun v => decide (len - k m ≤ v)) <$> H y :=
    fun m r H ⟨hH, hthr, hr_le⟩ => ⟨H, hH, hthr, hr_le, fun _ _ => rfl⟩
  have hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → ℕ, True ∧ ∀ᶠ m in atTop, WithinH m (r m) H := fun H hH =>
    ⟨fun _ => thr H hH, trivial,
      (tendsto_testSeedLen.eventually (eventually_ge_atTop (thr H hH))).mono
        fun _ hm => ⟨hH, le_rfl, hm⟩⟩
  have hpoly : ∃ q : Polynomial ℕ, (∀ m, 0 < q.eval m) ∧ ∀ r : ℕ → ℕ, True →
      ∀ᶠ m in atTop,
        1 / ((q.eval m : ℕ) : ℝ) ≤
          (1 / (m : ℝ) - (2 : ℝ) ^ (-(k m : ℝ)) - (εPRG m (r m) : ℝ)) /
            (1 + (2 : ℝ) ^ ((m : ℝ) - (B m - 3))) := by
    let q : Polynomial ℕ := Polynomial.C 258 * (Polynomial.X + 1) ^ (α + 5)
    refine ⟨q, fun m => by simp [q], fun _ _ => ?_⟩
    filter_upwards [tendsto_testSeedLen.eventually (eventually_ge_atTop 16),
      eventually_ge_atTop 4] with m hn16 hm4
    let n := testSeedLen m
    have hm_le_4n : m ≤ 4 * n := by
      have := (lt_testStretch_testSeedLen m).1
      dsimp [testStretch] at this
      nlinarith [Nat.log_le_self 2 n]
    have hm_le_nsq : 4 * (m : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : 4 * m ≤ n * n := by nlinarith
      exact_mod_cast this.trans_eq (sq n).symm
    have hk_pow : (2 : ℝ) ^ (-(k m : ℝ)) ≤ 1 / (2 * (n : ℝ) ^ 2) := by
      have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
      have hsq : 2 * n ^ 2 ≤ 2 ^ k m := by
        calc
          2 * n ^ 2 = 2 * (n * n) := by ring
          _ ≤ 2 * (2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn_lt.le hn_lt.le)
          _ = 2 ^ k m := by dsimp [k, n]; rw [← pow_add, ← pow_succ']; congr 1; omega
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      exact inv_anti₀ (by positivity) (mod_cast hsq)
    have hnum : 1 / (2 * (m : ℝ)) ≤
        1 / (m : ℝ) - (2 : ℝ) ^ (-(k m : ℝ)) - (εPRG m 0 : ℝ) := by
      have hε : (εPRG m 0 : ℝ) = 1 / (n : ℝ) ^ 2 := by
        dsimp [εPRG, n]; exact Real.coe_toNNReal _ (by positivity)
      have hn_pos : (0 : ℝ) < n := by positivity
      have hm_pos : (0 : ℝ) < m := by positivity
      have h32 : 3 / (2 * (n : ℝ) ^ 2) ≤ 1 / (2 * (m : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hm_le_nsq]
      linarith [hk_pow, hε, h32,
        show (1 : ℝ) / (2 * (n : ℝ) ^ 2) + 1 / (n : ℝ) ^ 2 = 3 / (2 * (n : ℝ) ^ 2) by ring,
        show (1 : ℝ) / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) by ring]
    have hden_le : 1 + (2 : ℝ) ^ ((m : ℝ) - (B m - 3)) ≤ 129 * ((m + 1 : ℕ) : ℝ) ^ (α + 4) := by
      have hexp_le : (m : ℝ) - (B m - 3) ≤ (((α + 3) * Nat.log 2 n + 7 : ℕ) : ℝ) := by
        have hstr : (m : ℝ) ≤ (n : ℝ) + 3 * (Nat.log 2 n : ℝ) := by
          have := (lt_testStretch_testSeedLen m).1.le; dsimp [testStretch] at this
          exact_mod_cast this
        have hc : (c_off m : ℝ) ≤ 4 := by
          have h := (lt_testStretch_testSeedLen m).2
          dsimp [c_off]
          exact_mod_cast (by omega : testStretch (testSeedLen m) - m ≤ 4)
        dsimp [B, n]; push_cast; linarith
      have hlog_pow : 2 ^ Nat.log 2 n ≤ m + 1 := by
        have hn_pos : 0 < n := by omega
        have hn_le_m : n ≤ m := testSeedLen_le (by omega)
        exact (Nat.pow_log_le_self 2 hn_pos.ne').trans (by omega)
      have hpow_nat : 2 ^ ((α + 3) * Nat.log 2 n + 7) ≤ 128 * (m + 1) ^ (α + 4) := by
        calc
          2 ^ ((α + 3) * Nat.log 2 n + 7) = 128 * (2 ^ Nat.log 2 n) ^ (α + 3) := by
            rw [pow_add, mul_comm (α + 3), pow_mul]; ring
          _ ≤ 128 * (m + 1) ^ (α + 3) :=
            Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hlog_pow _)
          _ ≤ 128 * (m + 1) ^ (α + 4) :=
            Nat.mul_le_mul_left 128 (Nat.pow_le_pow_right (Nat.succ_pos m) (by omega))
      have hrp : (2 : ℝ) ^ ((m : ℝ) - (B m - 3)) ≤ 128 * ((m + 1 : ℕ) : ℝ) ^ (α + 4) :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans
          (by rw [Real.rpow_natCast]; exact_mod_cast hpow_nat)
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (α + 4) := by
        exact_mod_cast Nat.succ_le_of_lt (pow_pos (Nat.succ_pos m) (α + 4))
      linarith
    have hq_eval : ((q.eval m : ℕ) : ℝ) = 258 * ((m + 1 : ℕ) : ℝ) ^ (α + 5) := by
      simp [q]
    rw [hq_eval]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiv_num :
        1 / (2 * ((m + 1 : ℕ) : ℝ)) / (129 * ((m + 1 : ℕ) : ℝ) ^ (α + 4)) ≤
          (1 / (m : ℝ) - (2 : ℝ) ^ (-(k m : ℝ)) - (εPRG m 0 : ℝ)) /
            (1 + (2 : ℝ) ^ ((m : ℝ) - (B m - 3))) := by
      have hm_le_m1 : 2 * (m : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hnum' : 1 / (2 * ((m + 1 : ℕ) : ℝ)) ≤
          1 / (m : ℝ) - (2 : ℝ) ^ (-(k m : ℝ)) - (εPRG m 0 : ℝ) :=
        (one_div_le_one_div_of_le (by positivity) hm_le_m1).trans hnum
      have hden_pos : 0 < 1 + (2 : ℝ) ^ ((m : ℝ) - (B m - 3)) := by positivity
      exact div_le_div₀ (le_trans (by positivity) hnum') hnum' hden_pos hden_le
    refine le_trans (le_of_eq ?_) hdiv_num
    rw [pow_succ' ((m + 1 : ℕ) : ℝ) (α + 4)]
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
    field_simp [hm1_ne]
    norm_num
  exact ⟨t, mildlyHardOnAverage_of_concrete_generator_within k pG B (fun _ r => r)
    (fun _ => True) ht_ev hB3_ev hent_ev hlow_ev hPRG hwithin hsched hpoly⟩


end CslibFrontierTests.Crypto.ConcreteLiuPass

end ConcreteLiuPassSection
