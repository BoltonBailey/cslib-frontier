/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.HDWallet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder -- shake: keep
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString -- shake: keep
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security, Runtime Bounds, and Separations for HD Key Derivation

Complements `CslibFrontier.Crypto.Protocols.HDWallet` with:

1. **Query-model hardened lower bounds and separations (`HardenedROM`)**:
   - Unconditional `0`-query hardened prediction bounds `≤ 1 / q`
     (`succProbability_hardenedPredict_zeroQuery_le`,
     `succProbability_hardenedSiblingPredict_zeroQuery_le`).
   - Exact `= 1 / q` `0`-query witness `constPkHardAdv` (under injective `fun s => s • g`,
     collapsing to `= 1` at `q = 1`), unconditional `Game.SuccWithin` refutation below `1 / q`
     (`not_hardenedPredict_queryBounded_succWithin_of_lt`), noncomputable `1`-query discrete-log
     witness `dlogHardAdv` (`succProbability_hardenedPredict_dlogHardAdv_eq_one` under injective
     `fun s => s • g`), and `1`-query `< 1` refutation
     (`not_hardenedPredict_queryBounded_succWithin_of_lt_one`, using an `xprv`-hardwired
     adversary without injectivity).
2. **Concrete multi-child PRF runtime compilation (`MultiChildConcrete`)**:
   - Adversary-independent halting oracle runtime compilation
     (`exists_computesOracleInTime_hdToPRFDistinguisher`) within
     `overhead (n + m) + ControlTime.stepEnvelope (TA n) (outBound n)`; per `#5285`,
     `ComputesOracleInTime` bounds halting step counts while leaving work-tape count and
     control-state cardinality existential.
3. **Word-level multi-child PPT breaks and separations (`WordSeparations`)**:
   - Total polynomial-time decoder `decHDMultiChildSample`.
   - `hdZeroChainCodeDist`: parameter-independent PPT distinguisher achieving exact advantage
     `1 - ((2 : ℝ≥0) ^ ccLen n)⁻¹` when PRF outputs have all-zero chain code, refuting
     `WithinDistinguisherControl` (for a single hoisted `ControlProfile`) and asymptotic
     `ComputationallyIndistinguishable`.
   - `hdTweakLenZeroDist`: PPT distinguisher breaking insufficient tweak width `tweakLen n = 0` for
     every PRF family with exact advantage `1 - (F.order (desc n) : ℝ≥0)⁻¹`, refuting
     `WithinDistinguisherControl` (for a single hoisted `ControlProfile`) and asymptotic
     `ComputationallyIndistinguishable`.

## Main definitions

* `Cslib.Crypto.Protocols.HDWallet.constPkHardAdv`,
  `Cslib.Crypto.Protocols.HDWallet.dlogHardAdv`.
* `Cslib.Crypto.Protocols.HDWallet.decHDMultiChildSample`,
  `Cslib.Crypto.Protocols.HDWallet.hdZeroChainCodeDist`,
  `Cslib.Crypto.Protocols.HDWallet.hdTweakLenZeroDist`.

## Main results

* `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_zeroQuery_le`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedSiblingPredict_zeroQuery_le`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_constPkHardAdv_eq`,
  `Cslib.Crypto.Protocols.HDWallet.not_hardenedPredict_queryBounded_succWithin_of_lt`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_dlogHardAdv_eq_one`,
  `Cslib.Crypto.Protocols.HDWallet.not_hardenedPredict_queryBounded_succWithin_of_lt_one`.
* `Cslib.Crypto.Protocols.HDWallet.exists_computesOracleInTime_hdToPRFDistinguisher`.
* `Cslib.Crypto.Protocols.HDWallet.advantage_hdZeroChainCodeDist_eq`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_controlWithin_zeroChainCode`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_indistinguishable_zeroChainCode`,
  `Cslib.Crypto.Protocols.HDWallet.advantage_hdTweakLenZeroDist_eq`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_controlWithin_tweakLenZero`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_indistinguishable_tweakLenZero`.

## References

* Original concrete security, runtime bounds, and separation witnesses extending
  `CslibFrontier.Crypto.Protocols.HDWallet`.
-/

public section

namespace Cslib.Crypto.Protocols.HDWallet

open Cslib Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Hardened ROM Concrete Bounds and Query Separations -/

section HardenedSharpness

private theorem succProbability_hitGame_zeroQuery {q : ℕ} {C Idx α : Type} [NeZero q]
    [Finite C] [Finite Idx] [Nonempty C]
    (adv : (HardQuery q C Idx → TweakOut q C) →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) α)
    (h0 : ∀ H, (adv H).IsQueryBounded 0) (target : HardQuery q C Idx) (game : ProbComp Bool)
    (hgame : ∀ [Fintype C] [Fintype Idx],
      open Classical in
      ProbComp.eval game = (PMF.uniformOfFintype (HardQuery q C Idx → TweakOut q C)).bind
        fun H => (ProbComp.eval ((adv H).runLog fun r => pure (H r))).bind
          fun ⟨_, log⟩ => PMF.pure (decide (target ∈ log.map Prod.fst))) :
    Game.succProbability (ProbComp.eval game) = 0 := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : Fintype Idx := Fintype.ofFinite Idx
  rw [Game.succProbability_eq_iff_apply_true_eq, ENNReal.coe_zero, PMF.apply_eq_zero_iff]
  intro hb
  rw [hgame] at hb
  supp_cases hb with ⟨H, _, hH⟩
  rcases hH with ⟨hlog, heq⟩
  have hnil := List.eq_nil_of_length_eq_zero
    (Nat.le_zero.mp ((h0 H).length_runLog_le (fun r => pure (H r)) _ hlog))
  simp [hnil] at heq

private theorem succProbability_hardenedPredictHitGame_zeroQuery {q : ℕ} {G C Idx : Type}
    [NeZero q] [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C)
    (i : Idx)
    (adv : ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : (adv (toExtPubKey g xprv) i).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedPredictHitGame g xprv i adv)) = 0 := by
  let : Nonempty C := ⟨xprv.chainCode⟩
  refine succProbability_hitGame_zeroQuery (fun _ => adv (toExtPubKey g xprv) i) (fun _ => h0)
    ⟨xprv.sk, xprv.chainCode, i⟩ (hardenedPredictHitGame g xprv i adv)
    fun [Fintype C] [Fintype Idx] => ?_
  simp only [hardenedPredictHitGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

/-- **Unconditional `0`-query hardened unpredictability bound:** without querying the hardened
oracle, any adversary (of unbounded local runtime) predicts `(toExtPubKey g (ckdPrivHardened H xprv
i)).pk` with probability at most `1 / q`. -/
theorem succProbability_hardenedPredict_zeroQuery_le {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : (adv (toExtPubKey g xprv) i).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i adv)) ≤ 1 / q := by
  simpa only [succProbability_hardenedPredictHitGame_zeroQuery g xprv i adv h0, zero_add] using
    succProbability_hardenedPredict_le_hit g hg xprv i adv

private theorem succProbability_hardenedSiblingPredictHitGame_zeroQuery {q : ℕ} {G C Idx : Type}
    [NeZero q] [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C)
    (i j : Idx)
    (adv : ExtPubKey G C → Idx → Idx → ExtPrivKey q C →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : ∀ childI, (adv (toExtPubKey g xprv) i j childI).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedSiblingPredictHitGame g xprv i j adv)) = 0 := by
  let : Nonempty C := ⟨xprv.chainCode⟩
  refine succProbability_hitGame_zeroQuery
    (fun H => adv (toExtPubKey g xprv) i j
      (ckdPrivHardened (fun sk cc idx => H ⟨sk, cc, idx⟩) xprv i))
    (fun _ => h0 _) ⟨xprv.sk, xprv.chainCode, j⟩
    (hardenedSiblingPredictHitGame g xprv i j adv)
    fun [Fintype C] [Fintype Idx] => ?_
  simp only [hardenedSiblingPredictHitGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

/-- Even with a leaked hardened sibling `ckdPrivHardened H xprv i` (`i ≠ j`), any `0`-query
adversary succeeds in `hardenedSiblingPredictGame` with probability at most `1 / q`. -/
theorem succProbability_hardenedSiblingPredict_zeroQuery_le {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) {i j : Idx} (hne : i ≠ j)
    (adv : ExtPubKey G C → Idx → Idx → ExtPrivKey q C →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : ∀ childI, (adv (toExtPubKey g xprv) i j childI).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedSiblingPredictGame g xprv i j adv)) ≤ 1 / q := by
  simpa only [succProbability_hardenedSiblingPredictHitGame_zeroQuery g xprv i j adv h0,
    zero_add] using succProbability_hardenedSiblingPredict_le_hit g hg xprv hne adv

/-- Explicit `0`-query witness returning `xpub.pk`, achieving at least `1 / q` success for every
`g` and exact `1 / q` when `fun s => s • g` is injective (collapsing to `1` when `q = 1`). -/
@[expose] def constPkHardAdv {q : ℕ} {G C Idx : Type} :
    ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G :=
  fun xpub _ => pure xpub.pk

/-- `constPkHardAdv` makes `0` external queries. -/
theorem isQueryBounded_constPkHardAdv {q : ℕ} {G C Idx : Type} (xpub : ExtPubKey G C) (i : Idx) :
    (constPkHardAdv (q := q) xpub i).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

private theorem uniform_map_tweakOut_delta (q : ℕ) (C : Type*) [NeZero q] [Fintype C]
    [Nonempty C] :
    (PMF.uniformOfFintype (TweakOut q C)).map TweakOut.delta =
      PMF.uniformOfFintype (ZMod q) := by
  let e : TweakOut q C ≃ ZMod q × C :=
    { toFun := fun v => (v.delta, v.chainCode)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun (_, _) => rfl }
  rw [← PMF.uniformOfFintype_prod_map_fst (α := ZMod q) (β := C)]
  relabel_uniform e

private theorem hardenedPredictGame_constPkHardAdv_eval {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i : Idx) :
    ∀ [Fintype C] [Nonempty C],
    open Classical in
    ProbComp.eval (hardenedPredictGame g xprv i constPkHardAdv) =
      (PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        PMF.pure (decide (xprv.sk • g = (xprv.sk + v.delta) • g)) := by
  intro _ _
  classical
  let : Fintype Idx := Fintype.ofFinite Idx
  rw [← PMF.uniformOfFintype_pi_map_eval
    (π := fun _ : HardQuery q C Idx => TweakOut q C) ⟨xprv.sk, xprv.chainCode, i⟩,
    PMF.bind_map]
  simp only [hardenedPredictGame, constPkHardAdv, toExtPubKey, ckdPrivHardened,
    ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, Function.comp_def]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

private theorem one_div_le_succProbability_hardenedPredict_constPkHardAdv {q : ℕ} {G C Idx : Type}
    [NeZero q] [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (xprv : ExtPrivKey q C) (i : Idx) :
    1 / (q : ℝ≥0) ≤
      Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i constPkHardAdv)) := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : Nonempty C := ⟨xprv.chainCode⟩
  have hdelta :
      ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        PMF.pure (decide (v.delta = 0))) true = (q : ℝ≥0∞)⁻¹ := by
    have hrew :
        ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
          PMF.pure (decide (v.delta = 0))) =
        (PMF.uniformOfFintype (ZMod q)).bind fun d => PMF.pure (decide (d = 0)) := by
      rw [← uniform_map_tweakOut_delta q C, PMF.bind_map]
      rfl
    rw [hrew]
    exact (PMF.bind_pure_decide_eq_apply_true' _ 0).trans (by
      rw [PMF.uniformOfFintype_apply, ZMod.card])
  have hle : (q : ℝ≥0∞)⁻¹ ≤ (ProbComp.eval (hardenedPredictGame g xprv i constPkHardAdv)) true := by
    rw [← hdelta, hardenedPredictGame_constPkHardAdv_eval g xprv i, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun v => mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hv : v.delta = 0 <;> simp [hv]
  rw [one_div]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Sharp `0`-query bound (`= 1 / q`):** `constPkHardAdv` achieves exact success probability
`1 / q` in `hardenedPredictGame` whenever `fun s => s • g` is injective (collapsing to `1` when
`q = 1`). -/
theorem succProbability_hardenedPredict_constPkHardAdv_eq {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i constPkHardAdv)) =
      1 / q := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : Nonempty C := ⟨xprv.chainCode⟩
  rw [one_div, Game.succProbability_eq_iff_apply_true_eq,
    hardenedPredictGame_constPkHardAdv_eval g xprv i]
  have hiff (v : TweakOut q C) : (xprv.sk • g = (xprv.sk + v.delta) • g) ↔ v.delta = 0 := by
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    have h1 : xprv.sk + v.delta = xprv.sk + 0 := by simpa using (hg h).symm
    exact add_left_cancel h1
  have hrew : ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        PMF.pure (decide (xprv.sk • g = (xprv.sk + v.delta) • g))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun d => PMF.pure (decide (d = 0)) := by
    rw [← uniform_map_tweakOut_delta q C, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun v => congrArg PMF.pure (decide_eq_decide.mpr (hiff v)))
  rw [hrew, PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne q)), ENNReal.coe_natCast]

/-- Query-bounded `Game.SuccWithin` refutation below `1 / q`: for every query budget `Q : ℕ` (in
particular `Q = 0`), `constPkHardAdv` achieves success probability at least `1 / q` without any
injectivity assumption on `fun s => s • g`. -/
theorem not_hardenedPredict_queryBounded_succWithin_of_lt {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (xprv : ExtPrivKey q C) (i : Idx) {ε : ℕ → ℕ → ℝ≥0} {n Q : ℕ}
    (hlt : ε n Q < 1 / (q : ℝ≥0)) :
    ¬ Game.SuccWithin
        (fun (A : ℕ → ExtPubKey G C → Idx →
          ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) m =>
          ProbComp.eval (hardenedPredictGame g xprv i (A m)))
        (fun _ bound A => ∀ m xpub idx, (A m xpub idx).IsQueryBounded bound) ε :=
  Game.SuccWithin.not_of_lt n Q (fun _ => constPkHardAdv)
    (fun _ xpub idx => (isQueryBounded_constPkHardAdv xpub idx).mono (Nat.zero_le Q))
    (hlt.trans_le (one_div_le_succProbability_hardenedPredict_constPkHardAdv g xprv i))

/-- Noncomputable `1`-query discrete-log / scalar-multiplication-inversion adversary in the query
ROM: chooses a scalar `s` with `s • g = xpub.pk`, queries `H ⟨s, xpub.chainCode, idx⟩`, and
outputs `(s + out.delta) • g`. -/
@[expose] noncomputable def dlogHardAdv {q : ℕ} {G C Idx : Type} [SMul (ZMod q) G] (g : G) :
    ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G :=
  fun xpub idx =>
    open Classical in
    let s := Classical.epsilon (fun sk : ZMod q => sk • g = xpub.pk)
    do
      let out ← ProbOracleComp.query ⟨s, xpub.chainCode, idx⟩
      return (s + out.delta) • g

/-- `dlogHardAdv g` makes at most `1` external oracle query. -/
theorem isQueryBounded_dlogHardAdv {q : ℕ} {G C Idx : Type} [SMul (ZMod q) G] (g : G)
    (xpub : ExtPubKey G C) (i : Idx) :
    (dlogHardAdv (q := q) (C := C) g xpub i).IsQueryBounded 1 := by
  simpa only [dlogHardAdv, Nat.add_zero] using
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- **Unbounded-time `1`-query discrete-log break (`= 1`):** for `xprv`-independent `dlogHardAdv`,
under injective `fun s => s • g`, `dlogHardAdv g` wins `hardenedPredictGame` with exact probability
`1` for every `q ≥ 1`. -/
theorem succProbability_hardenedPredict_dlogHardAdv_eq_one {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i (dlogHardAdv g))) = 1 := by
  classical
  have hs : Classical.epsilon (fun s : ZMod q => s • g = xprv.sk • g) = xprv.sk :=
    hg (Classical.epsilon_spec (p := fun s : ZMod q => s • g = xprv.sk • g) ⟨xprv.sk, rfl⟩)
  rw [Game.succProbability_eq_one_iff]
  simp only [hardenedPredictGame, dlogHardAdv, toExtPubKey, ckdPrivHardened, hs,
    ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
  simp only [StateT.run, map_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.pure_bind, decide_true, PMF.bind_const]

/-- Query-only ROM bounds allowing `1 ≤ Q` queries cannot give `< 1` hardened prediction
security: because `xprv` is fixed outside `Game.SuccWithin`, an `xprv`-hardwired `1`-query
adversary wins with probability `1` for every `g` and `[SMul (ZMod q) G]` (unlike
`succProbability_hardenedPredict_dlogHardAdv_eq_one`, this `Game.SuccWithin` refutation does not
isolate discrete-log hardness, and uses the inline query-bound predicate rather than
`Game.WithinQueries`). -/
theorem not_hardenedPredict_queryBounded_succWithin_of_lt_one {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (xprv : ExtPrivKey q C) (i : Idx)
    {ε : ℕ → ℕ → ℝ≥0} {n Q : ℕ} (hQ : 1 ≤ Q) (hlt : ε n Q < 1) :
    ¬ Game.SuccWithin
        (fun (A : ℕ → ExtPubKey G C → Idx →
          ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) m =>
          ProbComp.eval (hardenedPredictGame g xprv i (A m)))
        (fun _ bound A => ∀ m xpub idx, (A m xpub idx).IsQueryBounded bound) ε := by
  let adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G :=
    fun xpub idx => do
      let out ← ProbOracleComp.query ⟨xprv.sk, xpub.chainCode, idx⟩
      return (xprv.sk + out.delta) • g
  have hqb : ∀ xpub idx, (adv xpub idx).IsQueryBounded Q := fun xpub idx => by
    simpa only [adv, Nat.add_zero] using
      ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono hQ
  have hwin : Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i adv)) = 1 := by
    classical
    rw [Game.succProbability_eq_one_iff]
    simp only [hardenedPredictGame, adv, toExtPubKey, ckdPrivHardened, ProbOracleComp.runLog,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, map_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.pure_bind, decide_true, PMF.bind_const]
  exact Game.SuccWithin.not_of_lt n Q (fun _ => adv) (fun _ => hqb) (hwin ▸ hlt)

end HardenedSharpness

/-! ### 2. Multi-Child PRF Runtime Compilation -/

section MultiChildConcrete

/-- **Adversary-independent halting runtime compilation:** extracts polynomially bounded
`overhead` and `outBound` (depending only on `F, desc, bound, tweakLen, ccLen, idxLen, ℓ, indices`)
so that every halting closed distinguisher `A` compiles to a halting `hdToPRFDistinguisher`
realization within `overhead (n + m) + stepEnvelope (TA n) (outBound n)`. Per `#5285`,
`ComputesOracleInTime` bounds halting step counts while leaving work-tape count and control-state
cardinality existential. -/
theorem exists_computesOracleInTime_hdToPRFDistinguisher
    (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i))
      encUnary (encList encBits)) :
    ∃ overhead outBound : ℕ → ℕ,
      PolynomiallyBounded overhead ∧ PolynomiallyBounded outBound ∧
        ∀ (A : Crypto.Distinguisher) (TA : ℕ → ℕ → ℕ), ComputesInTime encBool TA A →
          ComputesOracleInTime encBool
            (fun n m => overhead (n + m) + stepEnvelope (TA n) (outBound n))
            (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) := by
  obtain ⟨prefixProg, hprefPPT, hp1, hdecomp⟩ := exists_hdToPRFPrefix_isOraclePPTOn F desc bound
    tweakLen ccLen idxLen ℓ indices hdesc hbound htweak hcc hidx
  obtain ⟨tp₀, htp₀, hcomp⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hprefPPT
  obtain ⟨cp, dp, hlep⟩ := htp₀.exists_le
  have hcomp' : ComputesOracleInTimeOn (Operation := Unit) encUnary (encProd encUnary encBits)
      (gluePoly cp dp) prefixProg :=
    hcomp.mono fun n => by simpa only [gluePoly, encUnary_apply, List.length_replicate] using hlep n
  obtain ⟨tf, _, htf, _, hcompF⟩ := (ComputableInPolyTime.fst encUnary encBits).exists_bounds
  obtain ⟨cf, df, _, _, hlef⟩ := exists_le_gluePoly htf
  let overhead : ℕ → ℕ := fun u => 2 * (2 * gluePoly cf df (2 * u + 3) + gluePoly cp dp u + 4) + 4
  have hover : PolynomiallyBounded overhead := by
    dsimp only [overhead, gluePoly]
    fun_prop
  refine ⟨overhead, gluePoly cp dp, hover, polynomiallyBounded_gluePoly cp dp, fun A TA hA => ?_⟩
  have hcomb := (hcomp'.preprocess hcompF).bind_sample_right hA.on
    (t₂' := fun x : ℕ × List Bool => stepEnvelope (TA x.1) (gluePoly cp dp x.1))
    fun x State oracle s s' p hp => by
      have hp2 : p.2.length ≤ gluePoly cp dp x.1 :=
        (length_le_encProd_right encUnary encBits p).trans (hcomp'.length_le x.1 oracle s s' hp)
      rw [hp1 x.1 State oracle s s' p hp]
      exact le_stepEnvelope (TA x.1) hp2
  refine (hcomb.mono fun x => ?_).congr fun x State oracle s => ?_
  · have hlenX : (encProd encUnary encBits x).length ≤ 2 * (x.1 + x.2.length) + 3 := by enc_len
    have htfX := (hlef _).trans (gluePoly_mono_right cf df hlenX)
    have htpX := gluePoly_mono_right cp dp (Nat.le_add_right x.1 x.2.length)
    dsimp only [overhead]
    omega
  · exact congrArg (fun p => ProbOracleComp.runWith oracle p s) (hdecomp A x.1 x.2).symm

end MultiChildConcrete

/-! ### 3. Word-Level Multi-Child Concrete Breaks and Separations -/

section WordSeparations

private def decHDChildWord : Decoder encHDChildWord :=
  (Decoder.pair Decoder.bits Decoder.bits).map
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.pkWord, c.chainCode))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

/-- Total polynomial-time decoder for `encHDMultiChildSample`. -/
def decHDMultiChildSample : Decoder encHDMultiChildSample :=
  (Decoder.pair Decoder.bits (Decoder.list decHDChildWord)).map
    (fun p => ⟨p.1, p.2⟩) (fun s => (s.parentPk, s.children))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

private theorem isPPT_decodeTest (pred : ℕ → HDMultiChildSample → Bool)
    (hpred : ComputableInPolyTime (fun p : ℕ × HDMultiChildSample => pred p.1 p.2)
      (encProd encUnary encHDMultiChildSample) encBool) :
    IsPPT encBool (fun n w => pure (pred n (decHDMultiChildSample.decode w))) := by
  have hdec : ComputableInPolyTime decHDMultiChildSample.decode encBits encHDMultiChildSample :=
    decHDMultiChildSample.computableInPolyTime
  realize_ppt

/-- Parameter-independent PPT word distinguisher testing whether the first child's chain code is
all-zero (`cc = List.replicate cc.length false`). Breaks zero-chain-code / degenerate PRF families
without any computability assumption on `ccLen`. -/
@[expose] def hdZeroChainCodeDist : Crypto.Distinguisher := fun _ w =>
  pure (let s := decHDMultiChildSample.decode w
    let cc := (s.children.headD ⟨[], []⟩).chainCode
    decide (0 < s.children.length ∧ cc = List.replicate cc.length false))

/-- `hdZeroChainCodeDist` is uniform strict PPT. -/
theorem isPPT_hdZeroChainCodeDist : IsPPT encBool hdZeroChainCodeDist := by
  refine isPPT_decodeTest
    (fun _ s =>
      let cc := (s.children.headD ⟨[], []⟩).chainCode
      decide (0 < s.children.length ∧ cc = List.replicate cc.length false)) ?_
  have hhead : ComputableInPolyTime (fun l : List HDChildWord => l.headD ⟨[], []⟩)
      (encList encHDChildWord) encHDChildWord :=
    ComputableInPolyTime.headD (encA := encHDChildWord) ⟨[], []⟩
  realize_ppt

private theorem headD_ofFn_pos {α : Type*} (d : α) {k : ℕ} (hk : 1 ≤ k) (f : Fin k → α) :
    (List.ofFn f).headD d = f ⟨0, hk⟩ := by
  rcases k with _ | m
  · omega
  · simp [List.ofFn_succ]

private theorem distinguishingGame_hdRealChildren_pure_true (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ) (D : List Bool → ProbComp Bool)
    (hD : ∀ (skNat : ℕ) (cc : List Bool), cc.length = n →
      let d := desc n
      let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
      let xpub : ExtPubKey (F.Carrier d) (List Bool) := ⟨pk, cc⟩
      let children := List.ofFn fun i : Fin (ℓ n) =>
        let ch := ckdPub (F.generator d) (hdPRFTweak F (bound n) (tweakLen n) family d) xpub
          (List.ofFn (indices n i))
        HDChildWord.mk (F.encode d ch.pk) ch.chainCode
      ProbComp.eval (D (encHDMultiChildSample ⟨F.encode d pk, children⟩)) = PMF.pure true) :
    distinguishingGame (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) D =
      PMF.pure true := by
  rw [distinguishingGame_eq_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun w hw => ?_
  supp_cases hw [hdRealChildren] with ⟨skNat, -, cc, hcc, rfl⟩
  rw [BitString.eval_sampleList] at hcc
  exact hD skNat cc (BitString.length_of_mem_support_uniformList hcc)

private theorem distinguishingGame_hdIdealChildren_head_succProbability (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (ccLen ℓ : ℕ → ℕ) (n : ℕ) (hℓ : 1 ≤ ℓ n)
    (D : List Bool → ProbComp Bool) (single : ℕ → HDChildWord → Game) (p : ℝ≥0)
    (hfactor : ∀ (skNat : ℕ) (children : Fin (ℓ n) → HDChildWord),
      ProbComp.eval (D (encHDMultiChildSample
        ⟨F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n)),
          List.ofFn children⟩)) = single skNat (children ⟨0, hℓ⟩))
    (hsingle : ∀ skNat : ℕ,
      (((PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun u =>
        (BitString.uniformList (ccLen n)).map fun randCC =>
          HDChildWord.mk (F.encode (desc n) (u • F.generator (desc n))) randCC).bind
        (single skNat)) true = (p : ℝ≥0∞)) :
    Game.succProbability (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) D) = p := by
  rw [distinguishingGame_eq_bind, hdIdealChildren]
  change Game.succProbability (PMF.bind (PMF.bind _ _) _) = p
  rw [PMF.bind_bind]
  refine Game.succProbability_bind_eq_of_support _ fun skNat _ => ?_
  rw [Game.succProbability_eq_iff_apply_true_eq, PMF.bind_map]
  have hf : ((fun w => ProbComp.eval (D w)) ∘ fun children : Fin (ℓ n) → HDChildWord =>
      encHDMultiChildSample
        ⟨F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n)),
          List.ofFn children⟩) =
      single skNat ∘ fun children => children ⟨0, hℓ⟩ :=
    funext fun children => hfactor skNat children
  rw [hf, ← PMF.bind_map, Probability.PMF.iid_map_eval _ ⟨0, hℓ⟩]
  exact hsingle skNat

private theorem one_half_le_one_sub_inv_of_two_le {x : ℝ≥0} (hx : 2 ≤ x) : 1 / 2 ≤ 1 - x⁻¹ :=
  le_tsub_of_add_le_left
    ((add_le_add_left (by simpa only [one_div] using inv_anti₀ (by norm_num) hx) (1 / 2)).trans_eq
      (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1))

/-- Exact concrete distinguishing advantage of `hdZeroChainCodeDist` against any `family` whose
`tweakLen`-dropped outputs are all-zero (`1 - ((2 : ℝ≥0) ^ ccLen n)⁻¹`). -/
theorem advantage_hdZeroChainCodeDist_eq (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ) (hℓ : 1 ≤ ℓ n)
    (hzero : ∀ key query, key.length = n →
      (family key query).drop (tweakLen n) = List.replicate (ccLen n) false) :
    Game.advantage
      (distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n)
        (hdZeroChainCodeDist n))
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (hdZeroChainCodeDist n)) =
      1 - ((2 : ℝ≥0) ^ ccLen n)⁻¹ := by
  have hreal : distinguishingGame
      (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n)
      (hdZeroChainCodeDist n) = PMF.pure true := by
    refine distinguishingGame_hdRealChildren_pure_true F desc bound tweakLen idxLen ℓ family
      indices n (hdZeroChainCodeDist n) fun skNat cc hccLen => ?_
    simp only [hdZeroChainCodeDist, decHDMultiChildSample.decode_enc, List.length_ofFn,
      headD_ofFn_pos _ hℓ, ckdPub, hdPRFTweak, hzero cc _ hccLen, List.length_replicate,
      ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨lt_of_lt_of_le Nat.zero_lt_one hℓ, trivial⟩)
  have hideal : Game.succProbability
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (hdZeroChainCodeDist n)) =
      ((2 : ℝ≥0) ^ ccLen n)⁻¹ := by
    refine distinguishingGame_hdIdealChildren_head_succProbability F desc ccLen ℓ n hℓ
      (hdZeroChainCodeDist n)
      (fun _ c => PMF.pure (decide (c.chainCode = List.replicate c.chainCode.length false)))
      (((2 : ℝ≥0) ^ ccLen n)⁻¹ : ℝ≥0) (fun skNat children => ?_) (fun skNat => ?_)
    · simp only [hdZeroChainCodeDist, decHDMultiChildSample.decode_enc, List.length_ofFn,
        headD_ofFn_pos _ hℓ, ProbComp.eval_pure, lt_of_lt_of_le Nat.zero_lt_one hℓ, true_and]
    · have hccEq :
          (BitString.uniformList (ccLen n)).map
            (fun randCC => decide (randCC = List.replicate randCC.length false)) =
          (BitString.uniformList (ccLen n)).map
            (fun randCC => decide (randCC = List.replicate (ccLen n) false)) := by
        refine PMF.map_congr_on_support _ _ _ fun randCC hmem => ?_
        rw [BitString.length_of_mem_support_uniformList hmem]
      simp only [pmf_norm]
      rw [show ((PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun _ =>
          (BitString.uniformList (ccLen n)).bind fun randCC =>
            PMF.pure (decide (randCC = List.replicate randCC.length false))) =
          (BitString.uniformList (ccLen n)).map
            fun randCC => decide (randCC = List.replicate randCC.length false) from
        PMF.bind_const _ _]
      rw [hccEq, Probability.PMF.map_decide_eq_apply_true, BitString.uniformList_apply]
      simp only [List.length_replicate, ↓reduceIte]
      push_cast
      rfl
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

/-- Concrete `WithinDistinguisherControl` refutation under a zero-chain-code / degenerate PRF: a
single hoisted `ControlProfile` `B` refutes any bound `< 1 - ((2 : ℝ≥0) ^ ccLen n)⁻¹` without
requiring computability of `ccLen`. -/
theorem not_hdRealChildren_controlWithin_zeroChainCode :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
        (family : List Bool → List Bool → List Bool)
        (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
        {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ},
        1 ≤ ℓ n →
        (∀ key query, key.length = n →
          (family key query).drop (tweakLen n) = List.replicate (ccLen n) false) →
        ε n B < 1 - ((2 : ℝ≥0) ^ ccLen n)⁻¹ →
        ¬ Game.IndistinguishableWithin
            (fun A m => distinguishingGame
              (hdRealChildren F desc bound tweakLen idxLen ℓ family indices m) (A m))
            (fun A m => distinguishingGame (hdIdealChildren F desc ccLen ℓ m) (A m))
            WithinDistinguisherControl ε := by
  obtain ⟨B₀, hB₀, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_hdZeroChainCodeDist
  exact ⟨B₀, hB₀, fun F desc bound tweakLen ccLen idxLen ℓ family indices ε n hℓ hzero hε =>
    Game.IndistinguishableWithin.not_of_lt n B₀ hdZeroChainCodeDist (hw n)
      (hε.trans_eq (advantage_hdZeroChainCodeDist_eq F desc bound tweakLen ccLen idxLen ℓ family
        indices n hℓ hzero).symm)⟩

/-- Asymptotic `ComputationallyIndistinguishable` refutation under zero-chain-code / degenerate
PRF outputs whenever `1 ≤ ℓ n`, `1 ≤ ccLen n`, and all `n`-bit-key outputs have zero chain codes
frequently. -/
theorem not_hdRealChildren_indistinguishable_zeroChainCode (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hfreq : ∃ᶠ n in Filter.atTop, 1 ≤ ℓ n ∧ 1 ≤ ccLen n ∧
      ∀ key query, key.length = n →
        (family key query).drop (tweakLen n) = List.replicate (ccLen n) false) :
    ¬ ComputationallyIndistinguishable
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices)
        (hdIdealChildren F desc ccLen ℓ) := by
  intro hsec
  have hneg := hsec hdZeroChainCodeDist isPPT_hdZeroChainCodeDist
  refine not_negligible_of_frequently_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) ?_ hneg
  refine hfreq.mono fun n ⟨hℓ, hccPos, hzero⟩ => ?_
  rw [advantage_hdZeroChainCodeDist_eq F desc bound tweakLen ccLen idxLen ℓ family indices n hℓ
    hzero]
  exact one_half_le_one_sub_inv_of_two_le (by
    calc (2 : ℝ≥0) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ccLen n := pow_le_pow_right₀ (by norm_num) hccPos)

/-- Explicit PPT distinguisher checking whether the first child public key equals the parent
public key (`s.children[0].pkWord = s.parentPk`). Breaks `tweakLen n = 0` for **every** PRF
family with exact advantage `1 - (F.order (desc n) : ℝ≥0)⁻¹`. -/
@[expose] def hdTweakLenZeroDist : Crypto.Distinguisher := fun _ w =>
  pure (let s := decHDMultiChildSample.decode w
    decide (0 < s.children.length ∧ (s.children.headD ⟨[], []⟩).pkWord = s.parentPk))

/-- `hdTweakLenZeroDist` is uniform strict PPT. -/
theorem isPPT_hdTweakLenZeroDist : IsPPT encBool hdTweakLenZeroDist := by
  refine isPPT_decodeTest
    (fun _ s => decide (0 < s.children.length ∧ (s.children.headD ⟨[], []⟩).pkWord = s.parentPk)) ?_
  have hhead : ComputableInPolyTime (fun l : List HDChildWord => l.headD ⟨[], []⟩)
      (encList encHDChildWord) encHDChildWord :=
    ComputableInPolyTime.headD (encA := encHDChildWord) ⟨[], []⟩
  realize_ppt

/-- **Exact `tweakLen = 0` break for EVERY `family`:** when `tweakLen n = 0` and `1 ≤ ℓ n`,
`hdPRFTweak` adds `0` tweak modulo `F.order (desc n)`, so `hdTweakLenZeroDist` achieves exact
advantage `1 - (F.order (desc n) : ℝ≥0)⁻¹` against every PRF `family`. -/
theorem advantage_hdTweakLenZeroDist_eq (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ)
    (htweak : tweakLen n = 0) (hℓ : 1 ≤ ℓ n) :
    Game.advantage
      (distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n)
        (hdTweakLenZeroDist n))
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (hdTweakLenZeroDist n)) =
      1 - (F.order (desc n) : ℝ≥0)⁻¹ := by
  have hreal : distinguishingGame
      (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n)
      (hdTweakLenZeroDist n) = PMF.pure true := by
    refine distinguishingGame_hdRealChildren_pure_true F desc bound tweakLen idxLen ℓ family
      indices n (hdTweakLenZeroDist n) fun skNat _ _ => ?_
    simp only [hdTweakLenZeroDist, decHDMultiChildSample.decode_enc, List.length_ofFn,
      headD_ofFn_pos _ hℓ, ckdPub, hdPRFTweak, htweak, List.take_zero, ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true
      ⟨lt_of_lt_of_le Nat.zero_lt_one hℓ, by simp [Cslib.BitString.binaryValue]⟩)
  have hideal : Game.succProbability
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (hdTweakLenZeroDist n)) =
      (F.order (desc n) : ℝ≥0)⁻¹ := by
    refine distinguishingGame_hdIdealChildren_head_succProbability F desc ccLen ℓ n hℓ
      (hdTweakLenZeroDist n)
      (fun skNat c => PMF.pure (decide (c.pkWord =
        F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n)))))
      ((F.order (desc n) : ℝ≥0)⁻¹ : ℝ≥0) (fun skNat children => ?_) (fun skNat => ?_)
    · simp only [hdTweakLenZeroDist, decHDMultiChildSample.decode_enc, List.length_ofFn,
        headD_ofFn_pos _ hℓ, ProbComp.eval_pure, lt_of_lt_of_le Nat.zero_lt_one hℓ, true_and]
    · have hdrop : ((PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun u =>
          ((BitString.uniformList (ccLen n)).map fun randCC =>
            HDChildWord.mk (F.encode (desc n) (u • F.generator (desc n))) randCC).bind fun c =>
            PMF.pure (decide (c.pkWord =
              F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n))))) =
          (PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun u =>
            PMF.pure (decide (u = (skNat : ZMod (F.order (desc n))))) := by
        refine congrArg (PMF.bind _) (funext fun u => ?_)
        rw [PMF.bind_map]
        change ((BitString.uniformList (ccLen n)).bind fun _ =>
          PMF.pure (decide (F.encode (desc n) (u • F.generator (desc n)) =
            F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n))))) = _
        rw [PMF.bind_const]
        exact congrArg PMF.pure (decide_eq_decide.mpr
          ⟨fun h => F.smul_generator_injective (desc n) (F.encode_injective (desc n) h),
           fun h => by rw [h]⟩)
      rw [PMF.bind_bind, hdrop, PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply,
        ZMod.card, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order (desc n)).ne_zero),
        ENNReal.coe_natCast]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

/-- Concrete `WithinDistinguisherControl` refutation when `tweakLen n = 0` for any PRF `family`:
a single hoisted `ControlProfile` `B` refutes any bound `< 1 - (F.order (desc n) : ℝ≥0)⁻¹`. -/
theorem not_hdRealChildren_controlWithin_tweakLenZero :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
        (family : List Bool → List Bool → List Bool)
        (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
        {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ},
        tweakLen n = 0 → 1 ≤ ℓ n → ε n B < 1 - (F.order (desc n) : ℝ≥0)⁻¹ →
        ¬ Game.IndistinguishableWithin
            (fun A m => distinguishingGame
              (hdRealChildren F desc bound tweakLen idxLen ℓ family indices m) (A m))
            (fun A m => distinguishingGame (hdIdealChildren F desc ccLen ℓ m) (A m))
            WithinDistinguisherControl ε := by
  obtain ⟨B₀, hB₀, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_hdTweakLenZeroDist
  exact ⟨B₀, hB₀, fun F desc bound tweakLen ccLen idxLen ℓ family indices ε n htweak hℓ hε =>
    Game.IndistinguishableWithin.not_of_lt n B₀ hdTweakLenZeroDist (hw n)
      (hε.trans_eq (advantage_hdTweakLenZeroDist_eq F desc bound tweakLen ccLen idxLen ℓ family
        indices n htweak hℓ).symm)⟩

/-- Asymptotic `ComputationallyIndistinguishable` refutation when `tweakLen n = 0` and `1 ≤ ℓ n`
hold frequently, valid for **every** PRF `family`. -/
theorem not_hdRealChildren_indistinguishable_tweakLenZero (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hfreq : ∃ᶠ n in Filter.atTop, tweakLen n = 0 ∧ 1 ≤ ℓ n) :
    ¬ ComputationallyIndistinguishable
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices)
        (hdIdealChildren F desc ccLen ℓ) := by
  intro hsec
  have hneg := hsec hdTweakLenZeroDist isPPT_hdTweakLenZeroDist
  refine not_negligible_of_frequently_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) ?_ hneg
  refine hfreq.mono fun n ⟨htweak, hℓ⟩ => ?_
  rw [advantage_hdTweakLenZeroDist_eq F desc bound tweakLen ccLen idxLen ℓ family indices n
    htweak hℓ]
  exact one_half_le_one_sub_inv_of_two_le (by exact_mod_cast (F.prime_order (desc n)).two_le)

end WordSeparations

end Cslib.Crypto.Protocols.HDWallet
