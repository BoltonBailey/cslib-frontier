/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.UniformNat

/-!
# Concrete auxiliary-input bounds and sharpness for computational UC

Concrete `Game.IndistinguishableWithin` auxiliary-input length budgets, quantitative `CloseTo`
transfers, concrete-to-asymptotic lifts (`Close`, `Witness`, `EmulatesOn`), and strict `< 1`
sharpness witnesses for the uniform strict-PPT sampled UC execution model (`UC.Computational`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.WithinAuxLen`: concrete sampler support-length
  budget bounding every emitted auxiliary word `z` at parameter `k` by `len`.

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.withinAuxLen_of_isPPTOn`: extract a polynomially
  bounded `WithinAuxLen` schedule from `IsPPTOn encUnary encBits`.
* `Cslib.Crypto.Protocols.UC.Computational.sampled_eq_eval_empty_of_withinAuxLen_zero`:
  collapse `sampled` to evaluation at `[]` under `WithinAuxLen k 0`.
* `Cslib.Crypto.Protocols.UC.Computational.indistinguishableWithin_sampled_of_closeTo`,
  `Cslib.Crypto.Protocols.UC.Computational.indistinguishableWithin_sampled_auxLen_of_closeTo`:
  quantitative `CloseTo` and `WithinAuxLen` `Game.IndistinguishableWithin` transfer laws for
  `sampled`.
* `Cslib.Crypto.Protocols.UC.Computational.Close.of_indistinguishableWithin_auxLen`,
  `Cslib.Crypto.Protocols.UC.Computational.Witness.of_indistinguishableWithin_auxLen`,
  `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn.of_indistinguishableWithin_auxLen`:
  concrete-to-asymptotic bridges collapsing negligible polynomial-schedule bounds back to
  `UC.Computational.Close`, `Witness`, and `EmulatesOn`.
* `Cslib.Crypto.Protocols.UC.Computational.exists_sampled_exec_sharpness`: parameterized `< 1`
  concrete sharpness witness separating `WithinAuxLen k 0` (`0` error) from `WithinAuxLen k 1`
  (`num / 2 ^ b < 1` advantage attained by a uniform strict-PPT `0`-coin `Sampler`, refuting any
  tighter concrete bound and asymptotic `Close`).

## Model and scope

This module extends the typed, static-corruption, pull-based strict-PPT UC framework of
`UC.Computational` (`#6043`, `#11047`); it makes no claim about ITM UC (`[Canetti2020]`). Because
`WithinAuxLen` bounds the support of the auxiliary-input sampler's output distribution `PMF`
directly, statistical bounds under `WithinAuxLen` and concrete-to-asymptotic collapses back to
`IsPPTOn` do not suffer from machine description-size issues (`#5285`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete auxiliary-input budgets and empty-word collapse -/

/-- Every auxiliary word emitted by `draw k` with positive probability has length at most `len`.
This is a pure distributional length predicate (immune to `#5285` description-size issues). -/
@[expose] def WithinAuxLen (k len : ℕ) (draw : Sampler) : Prop :=
  ∀ z ∈ (draw k).eval.support, z.length ≤ len

/-- Every uniform strict-PPT auxiliary-input sampler admits a polynomially bounded `WithinAuxLen`
schedule across all security parameters. -/
theorem withinAuxLen_of_isPPTOn {draw : Sampler} (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ L : ℕ → ℕ, PolynomiallyBounded L ∧ ∀ k, WithinAuxLen k (L k) draw := by
  obtain ⟨c, d, hlen⟩ := hdraw.length_le
  refine ⟨fun k => c * (k + 1) ^ d, PolynomiallyBounded.of_forall_le c d fun _ => le_rfl, ?_⟩
  intro k z hz
  simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hlen k z hz

/-- A sampler supported only on `[]` (`WithinAuxLen k 0`) collapses `sampled` at `k` to
evaluating `run` at `[]`. -/
theorem sampled_eq_eval_empty_of_withinAuxLen_zero (run : Run) {draw : Sampler} {k : ℕ}
    (h0 : WithinAuxLen k 0 draw) :
    sampled run draw k = (run k []).eval := by
  have hzero : ∀ z ≠ [], (draw k).eval z = 0 := fun z hz =>
    Classical.not_not.mp fun hne => hz (List.eq_nil_of_length_eq_zero
      (Nat.eq_zero_of_le_zero (h0 z hne)))
  have hsingle : (draw k).eval [] = 1 := by
    simpa only [tsum_eq_single [] hzero] using (draw k).eval.tsum_coe
  ext b
  dsimp [sampled]
  rw [tsum_eq_single [] fun z hz => by rw [hzero z hz, zero_mul], hsingle, one_mul]

/-! ### Quantitative `CloseTo` and `Game.IndistinguishableWithin` laws for `sampled` -/

/-- Support-restricted pointwise `CloseTo` on runs yields `Game.IndistinguishableWithin` for
`sampled` under an arbitrary sampler resource predicate `Within`. -/
theorem indistinguishableWithin_sampled_of_closeTo {Resource : Type*}
    {Within : ℕ → Resource → Sampler → Prop} {x y : Run} {ε : ℕ → Resource → ℝ≥0}
    (h : ∀ k r draw, Within k r draw →
      ∀ z ∈ (draw k).eval.support, CloseTo (x k z).eval (y k z).eval (ε k r)) :
    Game.IndistinguishableWithin (sampled x) (sampled y) Within ε :=
  fun k r draw hw => Game.advantage_bind_le_of_support (draw k).eval _ _ fun z hz =>
    Game.closeTo_iff_advantage_le.mp (h k r draw hw z hz)

/-- Length-monotone pointwise `CloseTo` on runs gives concrete `WithinAuxLen` security for
`sampled`. -/
theorem indistinguishableWithin_sampled_auxLen_of_closeTo {x y : Run} {ε : ℕ → ℕ → ℝ≥0}
    (hmono : ∀ k, Monotone (ε k)) (h : ∀ k z, CloseTo (x k z).eval (y k z).eval (ε k z.length)) :
    Game.IndistinguishableWithin (sampled x) (sampled y) WithinAuxLen ε :=
  indistinguishableWithin_sampled_of_closeTo fun k _ _draw hw z hz =>
    (h k z).mono (ENNReal.coe_le_coe.mpr (hmono k (hw z hz)))

/-! ### Concrete-to-asymptotic collapses for `Close`, `Witness`, and `EmulatesOn` -/

/-- A concrete `WithinAuxLen` bound whose error is negligible along every polynomial length
schedule implies asymptotic `Close`. -/
theorem Close.of_indistinguishableWithin_auxLen {x y : Run} {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin (sampled x) (sampled y) WithinAuxLen ε)
    (hneg : ∀ L : ℕ → ℕ, PolynomiallyBounded L → Negligible (fun k => ε k (L k))) :
    Close x y :=
  h.indistinguishable PolynomiallyBounded
    (fun _ hdraw =>
      let ⟨L, hL, hw⟩ := withinAuxLen_of_isPPTOn hdraw
      ⟨L, hL, Filter.Eventually.of_forall hw⟩)
    hneg

/-- Lift a concrete `WithinAuxLen` security guarantee across all admitted testers to an
asymptotic `UC.Computational.Witness`. -/
theorem Witness.of_indistinguishableWithin_auxLen
    {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {ε : Finset (Fin n) → Environment n I O Q R → ℕ → ℕ → ℝ≥0}
    (hsim : t.Eligible control S)
    (hcarry : ∀ C Z, p.Tests party control A C Z → t.Tests party control S C Z)
    (hconc : ∀ C Z, p.Tests party control A C Z →
      Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec F S C Z))
        WithinAuxLen (ε C Z))
    (hneg : ∀ C Z, p.Tests party control A C Z →
      ∀ L : ℕ → ℕ, PolynomiallyBounded L → Negligible (fun k => ε C Z k (L k))) :
    Witness party control p t X F A S :=
  ⟨hsim, hcarry, fun C Z hz =>
    Close.of_indistinguishableWithin_auxLen (hconc C Z hz) (hneg C Z hz)⟩

/-- Lift per-adversary concrete `WithinAuxLen` simulators to asymptotic `EmulatesOn`. -/
theorem EmulatesOn.of_indistinguishableWithin_auxLen
    {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {ε : ExecAdversary n I O N₁ R₁ Q R → Finset (Fin n) → Environment n I O Q R →
      ℕ → ℕ → ℝ≥0}
    (h : ∀ A, p.Eligible control A → ∃ S, t.Eligible control S ∧
      (∀ C Z, p.Tests party control A C Z → t.Tests party control S C Z) ∧
      ∀ C Z, p.Tests party control A C Z →
        Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec F S C Z))
          WithinAuxLen (ε A C Z))
    (hneg : ∀ A, p.Eligible control A → ∀ C Z, p.Tests party control A C Z →
      ∀ L : ℕ → ℕ, PolynomiallyBounded L → Negligible (fun k => ε A C Z k (L k))) :
    EmulatesOn party control p t X F := fun A hA =>
  let ⟨S, hsim, hcarry, hconc⟩ := h A hA
  ⟨S, Witness.of_indistinguishableWithin_auxLen hsim hcarry hconc (hneg A hA)⟩

/-! ### Shared concrete `< 1` sharpness fixture (`UCSharpnessInternal`) -/

namespace UCSharpnessInternal

/-- Unit wire port shared by concrete UC sharpness fixtures and tests. -/
@[expose] def unitPort : WordPort Unit Unit := ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩

/-- Boolean wire port shared by concrete UC sharpness fixtures and tests. -/
@[expose] def boolPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

/-- Single-party Boolean party port shared by concrete UC sharpness fixtures and tests. -/
@[expose] def bitPartyPort : WordPort (Fin 1 × Bool) (Option Bool) := WordPort.party boolPort

/-- Routed single-party Boolean network port shared by concrete UC sharpness fixtures and tests. -/
@[expose] def bitNetPort : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) :=
  WordPort.sum bitPartyPort unitPort

/-- One-party protocol that always answers `some false` on party queries and ignores network
queries. -/
@[expose] def silentCoinProto : Protocol 1 Bool Bool Unit Unit := fun _ _ => {
  State := Unit
  init := pure ()
  handle := fun q s => match q with
    | .inl _ => pure (some false, s)
    | .inr _ => pure ((), s)
}

/-- `num / 2 ^ b`-biased Boolean coin sampled from `b` uniform bits. -/
noncomputable def dyadicCoin (b num : ℕ) : ProbComp Bool :=
  (fun x => decide (x < num)) <$> ProbComp.sampleBinaryNat b

/-- One-party protocol that flips a `num / 2 ^ b`-biased dyadic coin when triggered with `true`,
and otherwise answers `some false`, ignoring network queries. -/
noncomputable def dyadicCoinProto (b num : ℕ) : Protocol 1 Bool Bool Unit Unit :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle := fun q s => match q with
      | .inl (_, trigger) =>
        if trigger then do
          let bit ← ProbOracleComp.sample (dyadicCoin b num)
          pure (some bit, s)
        else pure (some false, s)
      | .inr _ => pure ((), s)
  }

/-- Input-reading environment that returns `false` on `[]` and otherwise queries party `0` with the
head bit of `z` without querying the adversary. -/
@[expose] def headTriggerEnv :
    Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) := fun _ z =>
  match z with
  | [] => pure false
  | bit :: _ => do
    let r ← queryParty (Out := Bool) (AdvQ := RoutedNetQ 1 Bool Unit)
      (AdvR := RoutedNetR Bool Unit) (0 : Fin 1) bit
    pure (r.getD false)

private theorem eval_exec_headTriggerEnv (π : Protocol 1 Bool Bool Unit Unit)
    (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
    (k : ℕ) (s₀ : (π k ∅).State)
    (hinit : (π k ∅).init.eval = PMF.pure s₀)
    (outDist : Bool → ProbComp Bool)
    (hstep : ∀ (bit : Bool) (s : (π k ∅).State),
      Machine.closeEval (((π k ∅).handle (.inl (0, bit))).run s) =
        (outDist bit).eval.map (fun b => (some b, s)))
    (z : List Bool) :
    (exec π A ∅ headTriggerEnv k z).eval =
      match z with
      | [] => PMF.pure false
      | bit :: _ => (outDist bit).eval := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  let pair : (liftAdversary (A k ∅)).State → (execMachine π A k ∅).State := fun sA => (sA, s₀)
  have hMinit : (execMachine π A k ∅).init.eval = ((liftAdversary (A k ∅)).init.eval).map pair := by
    change ((π k ∅).init >>= fun sP =>
      (liftAdversary (A k ∅)).init >>= fun sA => pure (sA, sP)).eval = _
    rw [ProbComp.eval_bind, hinit, PMF.pure_bind]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, pair]
    rfl
  rw [hMinit, PMF.bind_map]
  have hbody : ∀ sA : (liftAdversary (A k ∅)).State,
      (Machine.closeEval ((execMachine π A k ∅).runFrom (headTriggerEnv k z) (pair sA))).map
        Prod.fst =
        match z with
        | [] => PMF.pure false
        | bit :: _ => (outDist bit).eval := fun sA => by
    cases z with
    | nil =>
      dsimp only [headTriggerEnv]
      simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    | cons bit _ =>
      dsimp only [headTriggerEnv, queryParty]
      rw [Machine.runFrom_bind, Machine.runFrom_query,
        execMachine_handle_inl_of_notMem π A k ∅ (by decide),
        Machine.closeEval_bind, PMF.map_bind]
      simp only [Machine.closeEval_map, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map, PMF.bind_map]
      rw [hstep bit s₀, PMF.bind_map]
      exact PMF.bind_pure _
  simp only [Function.comp_def, hbody]
  exact PMF.bind_const _ _

/-- Under `headTriggerEnv` and `C = ∅`, `silentCoinProto` always outputs `false` regardless of the
adversary `A`. -/
theorem eval_exec_silentCoinProto
    (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
    (k : ℕ) (z : List Bool) :
    (exec silentCoinProto A ∅ headTriggerEnv k z).eval = PMF.pure false := by
  have heq := eval_exec_headTriggerEnv silentCoinProto A k () rfl (fun _ => pure false)
    (fun _ s => by
      dsimp only [silentCoinProto, Machine.closeEval, StateT.run]
      simp only [Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]) z
  cases z <;> simpa using heq

/-- Under `headTriggerEnv` and `C = ∅`, `dyadicCoinProto b num` outputs `dyadicCoin b num` on
`true :: _` and `false` otherwise, regardless of the adversary `A`. -/
theorem eval_exec_dyadicCoinProto (b num : ℕ)
    (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
    (k : ℕ) (z : List Bool) :
    (exec (dyadicCoinProto b num) A ∅ headTriggerEnv k z).eval =
      match z with
      | [] => PMF.pure false
      | bit :: _ => if bit then (dyadicCoin b num).eval else PMF.pure false := by
  let outDist : Bool → ProbComp Bool := fun bit =>
    if bit then dyadicCoin b num else pure false
  have heq := eval_exec_headTriggerEnv (dyadicCoinProto b num) A k () rfl outDist
    (fun bit s => by
      cases bit <;> dsimp only [dyadicCoinProto, Machine.closeEval, StateT.run, outDist]
      · simp only [Bool.false_eq_true, ↓reduceIte, Machine.closeProgram_pure, ProbComp.eval_pure,
          PMF.pure_map]
      · simp only [↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_sample,
          Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_pure]
        rfl) z
  cases z with
  | nil => exact heq
  | cons bit rest =>
    rw [heq]
    cases bit <;> simp [outDist]

/-- Exact distinguishing advantage between `PMF.pure false` and `dyadicCoin b num` for
`num < 2 ^ b`. -/
theorem advantage_dyadicCoinProto_lt {b num : ℕ} (hlt : num < 2 ^ b) :
    Game.advantage (PMF.pure false) (dyadicCoin b num).eval =
      (num : ℝ≥0) / (2 : ℝ≥0) ^ b := by
  have : NeZero (2 ^ b) := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩
  have htrue : (dyadicCoin b num).eval true = (num : ℝ≥0∞) / (2 ^ b : ℕ) := by
    rw [dyadicCoin, ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp]
    simpa [Nat.min_eq_right hlt.le, Function.comp_def] using
      uniformFin_decide_lt (2 ^ b) num
  rw [Game.advantage_pure_false_left, Game.succProbability, htrue]
  have hdiv :
      (num : ℝ≥0∞) / (2 ^ b : ℕ) = (((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (pow_ne_zero b two_ne_zero)]
    push_cast
    rfl
  rw [hdiv, ENNReal.toNNReal_coe]

/-- State correspondence and one-activation `CloseTo` bound relating `silentCoinProto` and
`dyadicCoinProto b num` at `(κ, C)` without exposing `dyadicCoinProto`'s internal sampler. -/
theorem exists_stateEquiv_silent_dyadic {b num : ℕ} (hlt : num < 2 ^ b)
    (κ : ℕ) (C : Finset (Fin 1)) :
    ∃ (f : (corruptRouter C (silentCoinProto κ C)).State →
        (corruptRouter C (dyadicCoinProto b num κ C)).State)
      (s₀ : (corruptRouter C (silentCoinProto κ C)).State),
      (corruptRouter C (silentCoinProto κ C)).init.eval = PMF.pure s₀ ∧
      (corruptRouter C (dyadicCoinProto b num κ C)).init.eval = PMF.pure (f s₀) ∧
      ∀ q s,
        CloseTo
          ((Machine.closeEval (((silentCoinProto κ C).handle q).run s)).map (Prod.map id f))
          (Machine.closeEval (((dyadicCoinProto b num κ C).handle q).run (f s)))
          (((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨fun _ => (), (), rfl, rfl, fun q s => ?_⟩
  rcases q with ⟨i, bit⟩ | ⟨⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    cases bit
    · change CloseTo ((Machine.closeEval (pure (some false, s))).map (Prod.map id fun _ => ()))
        (Machine.closeEval (pure (some false, ()))) _
      simp only [Machine.closeEval, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map,
        Prod.map_apply, id_eq]
      exact (CloseTo.refl _).mono zero_le
    · have hbool : CloseTo (PMF.pure false) (dyadicCoin b num).eval
          (((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) : ℝ≥0∞) :=
        Game.closeTo_iff_advantage_le.mpr (advantage_dyadicCoinProto_lt hlt).le
      change CloseTo ((Machine.closeEval (pure (some false, s))).map (Prod.map id fun _ => ()))
        (Machine.closeEval (ProbOracleComp.sample (dyadicCoin b num) >>= fun bit =>
          pure (some bit, ()))) _
      simp only [Machine.closeEval, Machine.closeProgram_pure, Machine.closeProgram_bind,
        Machine.closeProgram_sample, ProbComp.eval_pure, ProbComp.eval_bind, PMF.pure_map,
        Prod.map_apply, id_eq]
      simpa only [PMF.map, PMF.pure_bind, Function.comp_def] using hbool.map (fun x => (some x, ()))
  · change CloseTo ((Machine.closeEval (pure ((), s))).map (Prod.map id fun _ => ()))
      (Machine.closeEval (pure ((), ()))) _
    simp only [Machine.closeEval, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map,
      Prod.map_apply, id_eq]
    exact (CloseTo.refl _).mono zero_le

end UCSharpnessInternal

open UCSharpnessInternal in
/-- **Parameterized concrete `< 1` sharpness witness:** for every binary precision `b` and
numerator `0 < num < 2 ^ b`, there exist UC protocols `X, Y`, adversary `A`, corruption set `C`,
and environment `Z` such that:
1. `exec X A C Z` always outputs `false`, and `(X, Y)` achieve exact `0` error at `WithinAuxLen k 0`
   and tight concrete `(num : ℝ≥0) / 2 ^ b < 1` error under `WithinAuxLen` for all `len ≥ 1`;
2. a deterministic (`0`-coin, `WithinAuxLen k 1`) uniform strict-PPT `Sampler` attains exact
   advantage `(num : ℝ≥0) / 2 ^ b`, refuting every concrete `WithinAuxLen` bound strictly smaller at
   `len = 1` as well as asymptotic `UC.Computational.Close`. -/
theorem exists_sampled_exec_sharpness (b num : ℕ) (hpos : 0 < num) (hlt : num < 2 ^ b) :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (C : Finset (Fin 1))
      (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      (∀ k z, (exec X A C Z k z).eval = PMF.pure false) ∧
      Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ len => if len = 0 then 0 else (num : ℝ≥0) / (2 : ℝ≥0) ^ b) ∧
      (∃ draw : Sampler, IsPPTOn encUnary encBits draw ∧
        (∀ k, WithinAuxLen k 1 draw) ∧
        (∀ k, (draw k).IsQueryBounded 0) ∧
        (∀ k, Game.advantage (sampled (exec X A C Z) draw k)
          (sampled (exec Y A C Z) draw k) = (num : ℝ≥0) / (2 : ℝ≥0) ^ b) ∧
        ((num : ℝ≥0) / (2 : ℝ≥0) ^ b < 1) ∧
        (∀ ε : ℕ → ℕ → ℝ≥0, (∃ k, ε k 1 < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ Game.IndistinguishableWithin (sampled (exec X A C Z))
            (sampled (exec Y A C Z)) WithinAuxLen ε) ∧
        ¬ Close (exec X A C Z) (exec Y A C Z)) := by
  let D := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
  refine ⟨silentCoinProto, dyadicCoinProto b num, D, ∅,
    headTriggerEnv, eval_exec_silentCoinProto D, ?_, ?_⟩
  · intro k len draw hw
    by_cases hlen : len = 0
    · subst hlen
      rw [sampled_eq_eval_empty_of_withinAuxLen_zero _ hw,
        sampled_eq_eval_empty_of_withinAuxLen_zero _ hw,
        eval_exec_silentCoinProto, eval_exec_dyadicCoinProto, Game.advantage_self]
      simp
    · simp only [hlen, ↓reduceIte]
      refine Game.advantage_bind_le_of_support (draw k).eval _ _ fun z _ => ?_
      rw [eval_exec_silentCoinProto, eval_exec_dyadicCoinProto]
      cases z with
      | nil => simp
      | cons bit _ =>
        cases bit
        · simp
        · dsimp only
          simp only [↓reduceIte]
          rw [advantage_dyadicCoinProto_lt hlt]
  · let draw : Sampler := fun _ => pure [true]
    have hppt : IsPPTOn encUnary encBits draw := (ComputableInPolyTime.const [true]).isPPTOn
    have hw : ∀ k, WithinAuxLen k 1 draw := fun _ _ hz => by
      simp only [draw, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      simp [hz]
    have hadv : ∀ k, Game.advantage
        (sampled (exec silentCoinProto D ∅ headTriggerEnv) draw k)
        (sampled (exec (dyadicCoinProto b num) D ∅ headTriggerEnv) draw k) =
        (num : ℝ≥0) / (2 : ℝ≥0) ^ b := fun k => by
      simp only [draw, sampled, ProbComp.eval_pure, PMF.pure_bind, eval_exec_silentCoinProto,
        eval_exec_dyadicCoinProto, ↓reduceIte, advantage_dyadicCoinProto_lt hlt]
    refine ⟨draw, hppt, hw, fun _ => OracleComp.IsCostBounded.pure [true] 0, hadv, ?_, ?_, ?_⟩
    · have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ b := pow_pos two_pos _
      rw [div_lt_one hpow]
      exact_mod_cast hlt
    · rintro ε ⟨k, hk⟩
      exact Game.IndistinguishableWithin.not_of_lt k 1 draw (hw k) (by simpa only [hadv k] using hk)
    · intro hclose
      have hlim := hclose draw hppt 0
      simp only [hadv, pow_zero, one_mul, tendsto_const_nhds_iff] at hlim
      have hpos_frac : (0 : ℝ≥0) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b :=
        div_pos (Nat.cast_pos.mpr hpos) (pow_pos two_pos _)
      exact hpos_frac.ne' hlim

end Cslib.Crypto.Protocols.UC.Computational
