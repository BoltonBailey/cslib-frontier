/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.WordRAM.Randomized.Turing
import CslibFrontier.Computability.WordRAM.NativeDegree
import Mathlib.Tactic.NormNum

/-!
# Tests for uniform randomized word-RAM to Turing-machine simulation

Exercises `CslibFrontier.Computability.WordRAM.Randomized.Turing`:

* Exact dyadic fair-coin simulation (`rand(1)` -> uniform bit) via `Basis.additive`
  (`computesInTimeOn_of_dyadic_additive`, `withinTime_of_dyadic`,
  `isPPTOn_of_dyadic_of_polyTime`), including concrete output probabilities `1 / 2`.
* General non-dyadic `unifFin 2` approximate simulation
  (`exists_sim_withinTimeUpTo_and_advantage_le`, `exists_sim_computesInTimeOn_and_closeTo_bits`,
  `exists_sim_isPPTOn_and_closeTo_of_polyTime`, `negligible_game_advantage_of_withinTime_approx`)
  with quantitative `1 / 2 ^ prec` distance and nontrivial distinct-game `Crypto.Game.advantage`
  transfer.
* Negative boundary and direct `runRandSim` witnesses: width overflow (`¬ Fits 3 8`) causing both
  `evalRand` and direct `runRandSim` execution to fault cleanly (`runRandSim_not_fits_faults`),
  and nonzero statistical bias of direct `runRandSim` execution at `prec = 0` (`1 / 2 ≠ 1 / 3` on
  `sampleProg 2`, refuting `CloseTo ... 0` in `runRandSim_zero_prec_biased`).
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Computability.WordRAMRandomizedTuring

open Cslib Cslib.WordRAM Cslib.Probability Cslib.Crypto
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ## Shared toy programs and helpers -/

private def sampleProg (v : ℕ) : Program .additive 1 :=
  [.op (.const 0 v), .rand 0 0, .halt 0]

private theorem runRand_sampleProg_eq {w v : ℕ} (hv : Fits w v) :
    runRand w (sampleProg v) 3 (.running (State.init [])) = (do
      let k ← ProbComp.unifFin v
      pure (.halted k.val ((Data.init []).set 0 k.val))) := by
  have hop : step w (sampleProg v) (State.init []) =
      .next ⟨1, (Data.init []).set 0 v⟩ :=
    step_op (s := State.init []) (o := .const 0 v)
      (by simp [sampleProg, State.init]) (by simp [Op.eval, Data.put, hv]; rfl)
  rw [runRand_succ, stepRand_of_step_eq_next hop, pure_bind]
  rw [runRand_succ, stepRand_rand_of_fits (dst := 0) (src := 0)
    (by simp [sampleProg]) (by simpa [Data.set] using hv)]
  simp only [bind_assoc, pure_bind]
  congr 1 with (k : Fin (v + 1))
  have hlt : step w (sampleProg v) ⟨1 + 1, ((Data.init []).set 0 v).set 0 k.val⟩ =
      .halt k.val := by
    simpa [Data.set] using
      (step_halt (B := .additive) (w := w) (p := sampleProg v)
        (s := ⟨2, ((Data.init []).set 0 v).set 0 k.val⟩) (i := 0) (by simp [sampleProg]))
  rw [runRand_succ, stepRand_of_step_eq_halt hlt, pure_bind, runRand_zero]
  simp [Data.set]

private theorem evalRand_sampleProg_outputD {w v : ℕ} (hv : Fits w v) :
    ProbComp.eval (RandCfg.outputD <$>
        runRand w (sampleProg v) 3 (.running (State.init []))) =
      (PMF.uniformOfFintype (Fin (v + 1))).map Fin.val := by
  rw [runRand_sampleProg_eq hv, ProbComp.eval_map, ProbComp.eval_bind]
  simp only [ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  congr 1 with a
  simp [RandCfg.outputD]

private theorem mod3Prog_bnd_le (n : ℕ) (aux : List Bool) :
    (encProd encUnary encBits (n, aux)).length + (encProd encUnary encBits (n, aux)).length +
      (encProd encUnary encBits (n, aux)).length + (encProd encUnary encBits (n, aux)).length +
      (encProd encUnary encBits (n, aux)).length +
      (3 + 1) * ((0 + 3 + 1) * (2 + 1) + n + 1) ^ max 3 2 ≤
      8800 * (n + 1) ^ 3 + 5 * aux.length + 10 := by
  simp only [length_encProd, encUnary_apply, encBits_apply, List.length_replicate]
  have hmul : n + 13 ≤ 13 * (n + 1) := by omega
  have hpow : (n + 13) ^ 3 ≤ 2197 * (n + 1) ^ 3 := by
    calc (n + 13) ^ 3 ≤ (13 * (n + 1)) ^ 3 := Nat.pow_le_pow_left hmul 3
      _ = 2197 * (n + 1) ^ 3 := by ring
  have hlin : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) (n + 1)
  have hmax : ((0 + 3 + 1) * (2 + 1) + n + 1) ^ max 3 2 = (n + 13) ^ 3 := by
    change (12 + n + 1) ^ 3 = (n + 13) ^ 3
    ring
  rw [hmax]
  omega

/-! ## 1. Exact dyadic `rand(1)` simulation (`Basis.additive`, `IsPPTOn`,
`Game.WithinUnboundedControlTime`) -/

private theorem dyadicCoinProg_dyadic :
    RandDyadicBounds 2 (sampleProg 1) (State.init []) 3 := by
  refine RandDyadicBounds.of_queriesSatisfy_eq isDyadicDraw_one ?_
  rw [runRand_sampleProg_eq (by simp [Fits])]
  dsimp only [ProbComp.unifFin]
  exact (OracleComp.QueriesSatisfy.query (p := fun x => x = 1) rfl).bind fun _ => .pure _

private theorem dyadicCoinProg_prob_zero :
    ProbComp.eval (RandCfg.outputD <$>
        runRand 2 (sampleProg 1) 3 (.running (State.init []))) 0 = 1 / 2 := by
  rw [evalRand_sampleProg_outputD (by simp [Fits]), PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  norm_num [PMF.uniformOfFintype_apply]

private theorem dyadicCoinProg_prob_one :
    ProbComp.eval (RandCfg.outputD <$>
        runRand 2 (sampleProg 1) 3 (.running (State.init []))) 1 = 1 / 2 := by
  rw [evalRand_sampleProg_outputD (by simp [Fits]), PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  norm_num [PMF.uniformOfFintype_apply]

private theorem dyadicCoinProg_computesInTimeOn :
    ∃ C : ℕ, ComputesInTimeOn encUnit encNat
      (fun a => C * ((encUnit a).length + 1 + 1 + 1 + 4 * 2197))
      (fun _ => RandCfg.outputD <$>
        runRand 2 (sampleProg 1) 3 (.running (State.init []))) := by
  obtain ⟨C, hcomp⟩ := computesInTimeOn_of_dyadic_additive (encIn := encUnit) (r := 1)
    (p := sampleProg 1) (words := fun _ => []) (width := fun _ => 2) (steps := fun _ => 3)
    (ComputableInDegree.const 2).inO_one
    (ComputableInDegree.const ([] : List ℕ)).inO_one
    (ComputableInDegree.const 3).inO_one
    (fun _ => ⟨by simp [Fits], fun _ h => by simp at h⟩)
    (fun _ => dyadicCoinProg_dyadic)
    (f := RandCfg.outputD) (ext := FiniteRandCfg.outputD)
    FiniteRandCfg.outputD_denote finiteRandCfg_outputD_degree
  refine ⟨C, hcomp.mono fun a => Nat.mul_le_mul_left C ?_⟩
  have hunit : (encUnit a).length = 0 := by cases a; simp [encUnit]
  simp only [List.length_nil, hunit]
  decide

private theorem dyadicCoinProg_isPPTOn :
    IsPPTOn encUnit encNat
      (fun _ => RandCfg.outputD <$>
        runRand 2 (sampleProg 1) 3 (.running (State.init []))) :=
  isPPTOn_of_dyadic_of_polyTime
    (B := .additive) (Basis.standard.restrict_checkedOp_polyTime _ checkedOp_polyTime)
    (p := sampleProg 1)
    (ComputableInDegree.const 2).inO_one
    (ComputableInDegree.const ([] : List ℕ)).inO_one
    (ComputableInDegree.const 3).inO_one
    PolyBounded.self PolyBounded.self PolyBounded.self (PolyBounded.const 3)
    (fun _ => ⟨by simp [Fits], fun _ h => by simp at h⟩)
    (fun _ => dyadicCoinProg_dyadic)
    FiniteRandCfg.outputD_denote finiteRandCfg_outputD_degree

private theorem dyadicCoinProg_withinTime :
    ∃ C : ℕ, ∀ n, Game.WithinUnboundedControlTime encNat n (C * (8 * n + 10000))
      (fun _ _ => RandCfg.outputD <$>
        runRand 2 (sampleProg 1) 3 (.running (State.init []))) := by
  obtain ⟨C, hwithin⟩ := withinTime_of_dyadic Basis.additive.quadraticPrimitives_hasDegree
    (p := sampleProg 1) (words := fun _ => []) (width := fun _ => 2) (steps := fun _ => 3)
    (ComputableInDegree.const 2).inO_one
    (ComputableInDegree.const ([] : List ℕ)).inO_one
    (ComputableInDegree.const 3).inO_one
    (fun _ => ⟨by simp [Fits], fun _ h => by simp at h⟩)
    (fun _ => dyadicCoinProg_dyadic)
    (f := RandCfg.outputD) (ext := FiniteRandCfg.outputD)
    FiniteRandCfg.outputD_denote finiteRandCfg_outputD_degree
    (fun n m => 8 * n + 4 * m + 10000) (fun n aux => by
      simp only [length_encProd, encUnary_apply, encBits_apply, List.length_replicate,
        List.length_nil]
      have hc : ((0 + 3 + 1) * (2 + 1) + 1) ^ max 3 2 = 2197 := by decide
      rw [hc]
      omega)
  exact ⟨C, fun n => by simpa only [Nat.mul_zero, Nat.add_zero] using hwithin n⟩

/-! ## 2. Non-dyadic `unifFin 2` approximate simulation and security transfer -/

private theorem mod3Prog_calls :
    RandCallsBounded 2 (sampleProg 2) (State.init []) 3 1 := by
  unfold RandCallsBounded
  rw [runRand_sampleProg_eq (by simp [Fits])]
  exact (ProbComp.isQueryBounded_unifFin 2).bind fun k =>
    OracleComp.IsCostBounded.pure (RandCfg.halted k.val ((Data.init []).set 0 k.val)) 0

private theorem mod3Prog_sim_and_advantage :
    ∃ (sim : ℕ → List Bool → ProbComp ℕ) (C : ℕ),
      (∀ n, Game.WithinUnboundedControlTimeUpTo encNat (fun _ => 0) n
        (C * (8800 * (n + 1) ^ 3 + 10)) sim) ∧
      ∀ n aux (ctx : ℕ → Game),
        Game.advantage ((ProbComp.eval (RandCfg.outputD <$>
            runRand 2 (sampleProg 2) 3 (.running (State.init [])))).bind ctx)
          ((ProbComp.eval (sim n aux)).bind ctx) ≤ (1 : ℝ≥0) / 2 ^ n := by
  obtain ⟨sim, C, hwithin, hadv⟩ := exists_sim_withinTimeUpTo_and_advantage_le
    Basis.additive.quadraticPrimitives_hasDegree (r := 1) (p := sampleProg 2)
    (words := fun _ => []) (width := fun _ => 2) (steps := fun _ => 3) (prec := fun a => a.1)
    (R := fun _ => 1)
    (ComputableInDegree.const 2).inO_one
    (ComputableInDegree.const ([] : List ℕ)).inO_one
    (ComputableInDegree.const 3).inO_one
    (ComputableInDegree.fst encUnary encBits).inO_one
    (fun _ => ⟨by simp [Fits], fun _ h => by simp at h⟩)
    (fun _ => mod3Prog_calls)
    (f := RandCfg.outputD) (ext := FiniteRandCfg.outputD)
    FiniteRandCfg.outputD_denote finiteRandCfg_outputD_degree
    (fun _ => 0) (fun n m => 8800 * (n + 1) ^ 3 + 5 * m + 10)
    (fun _ _ _ hm => by dsimp only; omega)
    (fun n aux => le_trans (by simp only [List.length_nil]; omega) (mod3Prog_bnd_le n aux))
  refine ⟨sim, C, fun n => ?_, fun n aux ctx => ?_⟩
  · simpa only [Nat.mul_zero, Nat.add_zero] using hwithin n
  · simpa only [Nat.cast_one] using hadv n aux ctx

private theorem mod3Prog_bits_approx :
    ∃ (sim : List Bool → ProbComp ℕ) (C : ℕ),
      ComputesInTimeOn encBits encNat
        (fun l => C * ((l.length + 1) ^ 2 + l.length + l.length + 4 *
          ((l.length + 4) * (2 * (Nat.size l.length + 1) + 1) + 4 + 1) ^ 3))
        sim ∧
      ∀ l : List Bool, CloseTo
        (ProbComp.eval (RandCfg.outputD <$>
          runRand (2 * (Nat.size l.length + 1)) (sampleProg 2) 3
            (.running (State.init (l.map Bool.toNat)))))
        (ProbComp.eval (sim l)) ((3 : ℝ≥0∞) / 2 ^ 4) := by
  have hsteps : ComputableInOWithOutput (fun _ : List Bool => 3) encBits encNat
      (fun l => l.length) (fun l => l.length) :=
    (ComputableInDegree.const (encIn := encBits) (encMid := encNat) 3).inO_one
  have hprec : ComputableInOWithOutput (fun _ : List Bool => 4) encBits encUnary
      (fun l => l.length) (fun l => l.length) :=
    (ComputableInDegree.const (encIn := encBits) (encMid := encUnary) 4).inO_one
  simpa using exists_sim_computesInTimeOn_and_closeTo_bits
    Basis.additive.quadraticPrimitives_hasDegree (k := 2) (by decide)
    hsteps hprec
    (fun l => runRand_isQueryBounded_steps _ 3 (sampleProg 2) _)
    (f := RandCfg.outputD) (ext := FiniteRandCfg.outputD)
    FiniteRandCfg.outputD_denote finiteRandCfg_outputD_degree

private theorem mod3Prog_isPPTOn :
    ∃ sim : ℕ → ProbComp ℕ,
      IsPPTOn encUnary encNat sim ∧
      ∀ n, CloseTo
        (ProbComp.eval (RandCfg.outputD <$>
          runRand 2 (sampleProg 2) 3 (.running (State.init []))))
        (ProbComp.eval (sim n)) ((1 : ℝ≥0∞) / 2 ^ n) := by
  obtain ⟨sim, hppt, hclose⟩ := exists_sim_isPPTOn_and_closeTo_of_polyTime
    (B := .additive) (Basis.standard.restrict_checkedOp_polyTime _ checkedOp_polyTime)
    (p := sampleProg 2)
    (encIn := encUnary) (words := fun _ => []) (width := fun _ => 2)
    (steps := fun _ => 3) (prec := id) (R := fun _ => 1)
    (ComputableInDegree.const 2).inO_one
    (ComputableInDegree.const ([] : List ℕ)).inO_one
    (ComputableInDegree.const 3).inO_one
    (ComputableInDegree.id' (enc := encUnary)).inO_one
    PolyBounded.self PolyBounded.self PolyBounded.self PolyBounded.self (PolyBounded.const 3)
    (fun _ => ⟨by simp [Fits], fun _ h => by simp at h⟩)
    (fun _ => mod3Prog_calls)
    FiniteRandCfg.outputD_denote finiteRandCfg_outputD_degree
  exact ⟨sim, hppt, fun n => by simpa only [Nat.cast_one, id_eq] using hclose n⟩

private theorem eval_sampleList_all_id (k : ℕ) :
    ((ProbComp.eval (BitString.sampleList k)).bind fun bs => PMF.pure (bs.all id)) true =
      (2 ^ k : ℝ≥0∞)⁻¹ := by
  induction k with
  | zero => simp [BitString.sampleList]
  | succ k ih =>
    rw [BitString.sampleList, ProbComp.eval_bind, PMF.bind_bind]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.bind_bind, PMF.pure_bind, List.all_cons, id_eq]
    have hfalse : ((ProbComp.eval (BitString.sampleList k)).bind
        (fun x => PMF.pure (false && x.all id))) true = 0 := by
      rw [PMF.bind_apply]
      simp [PMF.pure_apply]
    have htrue : ((ProbComp.eval (BitString.sampleList k)).bind
        (fun x => PMF.pure (true && x.all id))) true = (2 ^ k : ℝ≥0∞)⁻¹ := by
      simpa using ih
    rw [htrue, hfalse, mul_zero, add_zero, PMF.uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, pow_succ', ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]

private theorem advantage_pure_xor_allTrue (b : Bool) (n : ℕ) :
    Game.advantage (PMF.pure b)
      ((ProbComp.eval (BitString.sampleList (n + 1))).bind fun bs =>
        PMF.pure (xor b (bs.all id))) ≤ (1 : ℝ≥0) / 2 ^ (n + 1) := by
  have hprob := eval_sampleList_all_id (n + 1)
  have hle1 : (2 ^ (n + 1) : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [Game.succProbability]
  change |((PMF.pure b) true).toReal -
      (((ProbComp.eval (BitString.sampleList (n + 1))).bind fun bs =>
        PMF.pure (xor b (bs.all id))) true).toReal| ≤ _
  have hsplit : ((ProbComp.eval (BitString.sampleList (n + 1))).bind fun bs =>
      PMF.pure (xor b (bs.all id))) true =
      if b then 1 - (2 ^ (n + 1) : ℝ≥0∞)⁻¹ else (2 ^ (n + 1) : ℝ≥0∞)⁻¹ := by
    cases b
    · simpa using hprob
    · have htot : ((ProbComp.eval (BitString.sampleList (n + 1))).bind fun bs =>
          PMF.pure (!(bs.all id))) true +
          ((ProbComp.eval (BitString.sampleList (n + 1))).bind fun bs =>
            PMF.pure (!(bs.all id))) false = 1 := by
        simpa [tsum_fintype] using
          ((ProbComp.eval (BitString.sampleList (n + 1))).bind fun bs =>
            PMF.pure (!(bs.all id))).tsum_coe
      have hfalse : ((ProbComp.eval (BitString.sampleList (n + 1))).bind fun bs =>
          PMF.pure (!(bs.all id))) false = (2 ^ (n + 1) : ℝ≥0∞)⁻¹ := by
        simpa [PMF.bind_apply, PMF.pure_apply, Bool.not_eq_false'] using hprob
      rw [hfalse] at htot
      have hne_top : (2 ^ (n + 1) : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
      simpa using ENNReal.eq_sub_of_add_eq hne_top htot
  have hdiff : ((PMF.pure b) true).toReal -
      (((ProbComp.eval (BitString.sampleList (n + 1))).bind fun bs =>
        PMF.pure (xor b (bs.all id))) true).toReal =
      if b then ((2 ^ (n + 1) : ℝ)⁻¹) else -((2 ^ (n + 1) : ℝ)⁻¹) := by
    rw [hsplit]
    cases b
    · simp
    · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one,
        ENNReal.toReal_sub_of_le hle1 (by simp), ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat]
      ring
  rw [hdiff]
  cases b <;> simp [abs_neg, one_div]

private theorem mod3Prog_negligible_game_transfer :
    let raw : ℕ → List Bool → ProbComp ℕ := fun _ _ =>
      RandCfg.outputD <$> runRand 2 (sampleProg 2) 3 (.running (State.init []))
    let ctx1 : ℕ → ℕ → Game := fun _ v => PMF.pure (decide (v = 0))
    let ctx2 : ℕ → ℕ → Game := fun n v =>
      (ProbComp.eval (BitString.sampleList (n + 1))).bind fun bs =>
        PMF.pure (xor (decide (v = 0)) (bs.all id))
    Negligible (fun n => Game.advantage ((ProbComp.eval (raw n [])).bind (ctx1 n))
      ((ProbComp.eval (raw n [])).bind (ctx2 n))) := by
  intro raw ctx1 ctx2
  refine negligible_game_advantage_of_withinTime_approx
    Basis.additive.quadraticPrimitives_hasDegree
    (game1 := fun adv n => (ProbComp.eval (adv n [])).bind (ctx1 n))
    (game2 := fun adv n => (ProbComp.eval (adv n [])).bind (ctx2 n))
    (ε := fun n _ => (1 : ℝ≥0) / 2 ^ (n + 1))
    (fun n _ adv _ => Game.advantage_bind_le_nnreal _ _ _ fun v => advantage_pure_xor_allTrue _ n)
    (fun _ _ => Crypto.negligible_of_eventually_le
      ((PolynomiallyBounded.const 1).negligible_div_two_pow)
      (Filter.Eventually.of_forall fun n => by
        have hle : (1 : ℝ≥0) / 2 ^ (n + 1) ≤ (1 : ℝ≥0) / 2 ^ n := by
          gcongr
          · exact one_le_two
          · omega
        simpa using hle))
    ctx1 ctx2 (fun _ _ => rfl) (fun _ _ => rfl)
    (ComputableInDegree.const 2).inO_one
    (ComputableInDegree.const ([] : List ℕ)).inO_one
    (ComputableInDegree.const 3).inO_one
    (fun _ => ⟨by simp [Fits], fun _ h => by simp at h⟩)
    (f := RandCfg.outputD) (ext := FiniteRandCfg.outputD)
    FiniteRandCfg.outputD_denote finiteRandCfg_outputD_degree
    (fun n m => 8800 * (n + 1) ^ 3 + 5 * m + 10)
    (fun n aux => by simpa only [List.length_nil] using mod3Prog_bnd_le n aux)
    (by fun_prop)

/-! ## 3. Negative boundary witnesses -/

private theorem width_three_not_fits_eight : ¬ Fits 3 8 := by
  simp [Fits]

private theorem eval_rand_not_fits_faults :
    let prog : Program .additive 1 := [.rand 0 0, .halt 0]
    let s : State 1 := ⟨0, ⟨fun _ => 8, fun _ => 0⟩⟩
    evalRand 3 prog 2 s = PMF.pure .faulted := by
  intro prog s
  simp only [evalRand]
  rw [runRand_succ, stepRand_rand_of_not_fits (dst := 0) (src := 0)
    rfl (by simp [s, Fits]), pure_bind, runRand_faulted, ProbComp.eval_pure]

private theorem runRandSim_not_fits_faults :
    let prog : Program .additive 1 := [.op (.const 0 1), .op (.load 0 0), .rand 0 0, .halt 0]
    (ProbComp.eval (runRandSim 3 0 prog 4 (.running (initState .additive 1 [8])))).map
        FiniteRandCfg.denote =
      PMF.pure .faulted := by
  intro prog
  rw [eval_runRandSim_eq_interpret, FiniteRandCfg.denote_running_initState]
  have hop1 : step 3 prog (State.init [8]) = .next ⟨1, (Data.init [8]).set 0 1⟩ :=
    step_op (s := State.init [8]) (o := .const 0 1)
      (by simp [prog, State.init]) (by simp [Op.eval, Data.put, Fits]; rfl)
  have hop2 : step 3 prog ⟨1, (Data.init [8]).set 0 1⟩ =
      .next ⟨2, ((Data.init [8]).set 0 1).set 0 8⟩ :=
    step_op (s := ⟨1, (Data.init [8]).set 0 1⟩) (o := .load 0 0)
      (by simp [prog]) (by simp [Op.eval, Data.set, Data.init])
  rw [runRand_succ, stepRand_of_step_eq_next hop1, OracleComp.interpret_bind,
    OracleComp.interpret_pure, pure_bind,
    runRand_succ, stepRand_of_step_eq_next hop2, OracleComp.interpret_bind,
    OracleComp.interpret_pure, pure_bind,
    runRand_succ, stepRand_rand_of_not_fits (dst := 0) (src := 0)
      (by simp [prog]) (by simp [Data.set, Fits]),
    OracleComp.interpret_bind, OracleComp.interpret_pure, pure_bind,
    runRand_faulted, OracleComp.interpret_pure, ProbComp.eval_pure]

private theorem sampleModNat_two_three_apply_zero :
    ProbComp.eval (ProbComp.sampleModNat 2 3) 0 = (1 / 2 : ℝ≥0∞) := by
  rw [ProbComp.eval_sampleModNat, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  change (∑ x : Fin 4, if 0 = x.val % 3 then (4 : ℝ≥0∞)⁻¹ else 0) = 1 / 2
  rw [Fin.sum_univ_four, show (1 / 2 : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ + 4⁻¹ by
    rw [one_div]
    simpa using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num : (2 : ℝ≥0)⁻¹ = 4⁻¹ + 4⁻¹)]
  norm_num

private theorem runRandSim_zero_prec_biased :
    ¬ CloseTo
        (ProbComp.eval (FiniteRandCfg.outputD <$>
          runRandSim 2 0 (sampleProg 2) 3 (.running (initState .additive 1 []))))
        (ProbComp.eval (RandCfg.outputD <$>
          runRand 2 (sampleProg 2) 3 (.running (State.init [])))) 0 := by
  intro hclose
  have h0 := hclose ({0} : Set ℕ)
  rw [add_zero, PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h0
  have hsim : ProbComp.eval (FiniteRandCfg.outputD <$>
      runRandSim 2 0 (sampleProg 2) 3 (.running (initState .additive 1 []))) 0 =
      (1 / 2 : ℝ≥0∞) := by
    have hmap : ProbComp.eval (FiniteRandCfg.outputD <$>
        runRandSim 2 0 (sampleProg 2) 3 (.running (initState .additive 1 []))) =
        PMF.map RandCfg.outputD ((ProbComp.eval (runRandSim 2 0 (sampleProg 2) 3
          (.running (initState .additive 1 [])))).map FiniteRandCfg.denote) := by
      rw [ProbComp.eval_map, PMF.map_comp, show RandCfg.outputD ∘ FiniteRandCfg.denote =
        FiniteRandCfg.outputD from funext FiniteRandCfg.outputD_denote]
    rw [hmap, eval_runRandSim_eq_interpret, FiniteRandCfg.denote_running_initState,
      runRand_sampleProg_eq (w := 2) (v := 2) (by simp [Fits]), ProbComp.unifFin,
      OracleComp.interpret_bind, OracleComp.interpret_query]
    simp only [OracleComp.interpret_pure, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, Function.comp_def]
    simpa [show Nat.size 2 + 0 = 2 by decide, ProbComp.eval_sampleModNat, PMF.map_apply,
      RandCfg.outputD] using sampleModNat_two_three_apply_zero
  have hrhs : ProbComp.eval (RandCfg.outputD <$>
      runRand 2 (sampleProg 2) 3 (.running (State.init []))) 0 = (1 / 3 : ℝ≥0∞) := by
    rw [evalRand_sampleProg_outputD (by simp [Fits]), PMF.map_apply, tsum_fintype,
      Fin.sum_univ_three]
    norm_num [PMF.uniformOfFintype_apply]
  rw [hsim, hrhs] at h0
  norm_num at h0

end CslibFrontierTests.Computability.WordRAMRandomizedTuring
