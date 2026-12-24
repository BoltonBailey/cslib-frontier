/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingDDH
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingMid
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingFlags
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.UnifFinZMod
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Call-Budgeted Real-vs-Hybrid Agreement and Zero-Pad DDH Lower Bounds for `UCAdaptiveOTPChannel`

Original library formalization in `cslib-frontier`'s statistical, unbounded-local-computation,
snapshot, call-bounded adaptive UC port model (`UC.AdaptiveConcrete`), equipping the Beaver–Haber
erasing DH-OTP channel (`bhOTPChannel`, building on `UCAdaptiveOTPChannel.Core`/`ErasingMid`/
`ErasingDDH` and Karn Seth's zero-pad distinguishing trace) with `Game.IndistinguishableWithin`
adapters (`bhMidWorld`), `0`-error non-empty corruption agreement against `bhMidMachine ... true`,
and parametric `8`-call zero-pad DDH lower bounds (`#11047`, `#4088`).

## Model and scope

* Uses `AdaptiveTest`, `adaptiveWorld`, and `AdaptiveEnvWithin` from `UC.AdaptiveConcrete`
  (`OracleComp.IsQueryBounded` charges `1` per external oracle query and private random sample).
* Proves `0`-error real-vs-`bhMidMachine ... true` agreement
  (`bhOTP_vs_bhMid_indistinguishableWithin_of_nonempty`) whenever `∀ κ, C₀ κ ≠ ∅`; no theorem
  here claims UC emulation of `fsmtGroupAdaptive` or any positive indistinguishability bound when
  `C₀ κ = ∅`.
* Proves parametric `8`-call zero-padding separating advantages `(q - 1) / q ^ 2 ∈ (0, 1)`
  (`q = F.order (d κ)`) together with concrete DDH lower bounds (`bhZeroPadEnv_ddh_lower_bound`)
  and `AdaptiveEnvWithin` refutations (`not_bhOTP_vs_bhMid_indistinguishableWithin_of_lt`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.bhMidWorld`: `AdaptiveTest` / `Game` adapter around `bhMidMachine`.
* `Cslib.Crypto.Protocols.UC.bhZeroPadEnv`: explicit `8`-call zero-padding environment separating
  real `bhOTPChannel` from `bhMidMachine ... true`.

## Main results

* `Cslib.Crypto.Protocols.UC.bhOTP_vs_bhMid_indistinguishableWithin_of_nonempty`: `0`-error
  real-vs-`bhMidMachine ... true` indistinguishability whenever `∀ κ, C₀ κ ≠ ∅`.
* `Cslib.Crypto.Protocols.UC.bhZeroPadEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.bhZeroPadEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.bhZeroPadEnv_real_succProbability`,
  `Cslib.Crypto.Protocols.UC.bhZeroPadEnv_mid_true_succProbability`,
  `Cslib.Crypto.Protocols.UC.bhZeroPadEnv_advantage_eq`,
  `Cslib.Crypto.Protocols.UC.bhZeroPadEnv_advantage_pos_and_lt_one`,
  `Cslib.Crypto.Protocols.UC.bhZeroPadEnv_ddh_lower_bound`,
  `Cslib.Crypto.Protocols.UC.not_bhOTP_vs_bhMid_indistinguishableWithin_of_lt`: `8`-call
  zero-padding bounds `(q - 1) / q ^ 2 ∈ (0, 1)` and concrete DDH lower bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open scoped ENNReal NNReal

/-! ### Hybrid world adapter -/

/-- Concrete `Game` adapter around `bhMidMachine` over `AdaptiveTest`. -/
@[expose] noncomputable def bhMidWorld (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (useRand : Bool) :
    AdaptiveTest 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) → ℕ → Game :=
  fun test κ => ((bhMidMachine F (d κ) (C₀ κ) useRand).run (test.env κ test.aux)).eval

/-! ### Non-empty corruption regime -/

/-- Whenever initial corruptions `C₀ κ` are non-empty, `bhOTPChannel F d` and `bhMidMachine ...
true` are concretely `(Within, 0)`-indistinguishable for every environment class `Within`. -/
theorem bhOTP_vs_bhMid_indistinguishableWithin_of_nonempty
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (hC₀ : ∀ κ, C₀ κ ≠ ∅)
    {Resource : Type*}
    (Within : ℕ → Resource →
      AdaptiveTest 2 SmtInput (List Bool)
        (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) → Prop) :
    Game.IndistinguishableWithin
      (adaptiveWorld .adaptive (bhOTPChannel F d)
        (adaptiveDummyAdversary C₀ BHNetQ BHNetR))
      (bhMidWorld F d C₀ true) Within (fun _ _ => 0) := by
  intro κ _ test _
  dsimp only [adaptiveWorld, bhMidWorld]
  rw [eval_bhReal_eq_bhMid_false F d C₀ test.env κ test.aux,
    bhMid_nonempty_eq F (d κ) (C₀ κ) (hC₀ κ) (test.env κ test.aux), Game.advantage_self]

/-! ### `8`-call zero-padding DDH lower bound (`(q - 1) / q ^ 2 ∈ (0, 1)`) -/

private def bhZeroPadPrefix (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    ProbOracleComp BHDummySpec Unit := do
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 0 (.send (F.encode desc 0))))
  let rA ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakA))
  let wA := match rA with | .net (.leak (some w)) => w | _ => []
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net (.deliverA wA)))
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 1 .recv))
  let rB ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakB))
  let wB := match rB with | .net (.leak (some w)) => w | _ => []
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net (.deliverB wB)))
  pure ()

private def bhZeroPadTail (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    ProbOracleComp BHDummySpec Bool := do
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 0 .recv))
  let rC ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakC))
  return match rC with | .net (.leak (some wC)) => decide (wC = F.encode desc 0) | _ => false

/-- Explicit `8`-call zero-padding environment separating real `bhOTPChannel` (`(2q - 1) / q ^ 2`)
from the random-key hybrid `bhMidMachine ... true` (`1 / q`) with exact advantage `(q - 1) /
q ^ 2`. Unlike `Core.bhHonestEnv`, `bhZeroPadEnv` submits plaintext `0` and terminates at `leakC`
without calling `deliverC` or polling receiver `1`. -/
@[expose] def bhZeroPadEnv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
  fun κ _ => do
    let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 0 (.send (F.encode (d κ) 0))))
    let rA ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakA))
    let wA := match rA with | .net (.leak (some w)) => w | _ => []
    let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net (.deliverA wA)))
    let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 1 .recv))
    let rB ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakB))
    let wB := match rB with | .net (.leak (some w)) => w | _ => []
    let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net (.deliverB wB)))
    let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 0 .recv))
    let rC ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakC))
    return match rC with | .net (.leak (some wC)) => decide (wC = F.encode (d κ) 0) | _ => false

private theorem bhZeroPadEnv_eq_prefix_bind_tail (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (z : List Bool) :
    bhZeroPadEnv F d κ z = bhZeroPadPrefix F (d κ) >>= fun _ => bhZeroPadTail F (d κ) := by
  dsimp only [bhZeroPadEnv, bhZeroPadPrefix, bhZeroPadTail]
  simp only [bind_assoc, pure_bind]
  rfl

/-- `bhZeroPadEnv F d` makes at most `8` oracle queries (`6` in the prefix, `2` in the tail)
at every `(κ, z)`. -/
theorem bhZeroPadEnv_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (bhZeroPadEnv F d κ z) 8 := by
  rw [bhZeroPadEnv_eq_prefix_bind_tail]
  have hp : OracleComp.IsQueryBounded (bhZeroPadPrefix F (d κ)) 6 :=
    (OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 5 fun _ =>
      .liftBind (Sum.inr _) _ 4 fun _ =>
      .liftBind (Sum.inr _) _ 3 fun _ =>
      .liftBind (Sum.inr _) _ 2 fun _ =>
      .liftBind (Sum.inr _) _ 1 fun _ =>
      .liftBind (Sum.inr _) _ 0 fun _ => .pure _ 0).mono (by decide)
  have ht : ∀ _ : Unit, OracleComp.IsQueryBounded (bhZeroPadTail F (d κ)) 2 := fun _ =>
    (OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 1 fun _ =>
      .liftBind (Sum.inr _) _ 0 fun _ => .pure _ 0).mono (by decide)
  exact (OracleComp.IsCostBounded.bind hp ht).mono (by decide)

/-- Uniform polynomial call-budget certificate (`Polynomial.C 8`) for `bhZeroPadEnv`. -/
theorem bhZeroPadEnv_polyBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    (bhZeroPadEnv F d).PolyBounded (Polynomial.C 8) := fun κ z => by
  rw [Polynomial.eval_C]
  exact bhZeroPadEnv_isQueryBounded F d κ z

private theorem encode_smul_eq_encode_zero (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (x : ZMod (F.order desc)) :
    decide (F.encode desc (0 + x • F.generator desc) = F.encode desc 0) = decide (x = 0) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hne : x • F.generator desc ≠ (0 : ZMod (F.order desc)) • F.generator desc :=
      fun h => hx ((F.smul_generator_injective desc) h)
    rw [zero_smul] at hne
    simp [hx, (F.encode_injective desc).ne hne]

private theorem bhZeroPadPrefix_mid_eval (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (k : Unit → ProbOracleComp BHDummySpec Bool) :
    let M := bhMidMachine F desc ∅ useRand
    (Machine.closeEval (M.runFrom (bhZeroPadPrefix F desc >>= k) (bhMidInit ∅))).map Prod.fst =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun b =>
          (Machine.closeEval (M.runFrom (k ())
            { inner := bhHonestStateBDel F desc 0 a.val b.val,
              earlyCorrupt := false, bothHonestAtSend := false })).map Prod.fst := by
  intro M
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let tail (a b : ℕ) : PMF Bool :=
    (Machine.closeEval (M.runFrom (k ())
      { inner := bhHonestStateBDel F desc 0 a b,
        earlyCorrupt := false, bothHonestAtSend := false })).map Prod.fst
  refine Eq.trans ?_ (ProbComp.eval_bind_unifFin_val (F.order desc)
    (fun a => (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun b => tail a b.val))
  uc_norm [bhZeroPadPrefix, M, bhMidMachine, bhMidHandle, StateT.run, bhMidInit, ne_self_iff_false,
    decide_false, Finset.notMem_empty, ↓reduceIte, Option.isNone_none, Bool.not_false,
    Bool.and_self, F.isElem_encode]
  refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  refine Eq.trans ?_ (ProbComp.eval_bind_unifFin_val (F.order desc) (tail a.val))
  have hdelA : bhDeliverA F desc
      (F.encode desc ((a.val : ZMod (F.order desc)) • F.generator desc))
      (bhHonestStateA F desc 0 a.val) = pure (.ack, bhHonestStateADel F desc 0 a.val) :=
    bhDeliverA_honest_fresh F desc 0 a.val
  uc_norm [bhMidFinishSender, bhFinishArgs, bhMidHandle, StateT.run, bhNetStep, hdelA, h10,
    show ({ pubA := some _, senderExp := some a.val,
            pendingMsg := some (F.encode desc 0) } : BHState) = bhHonestStateA F desc 0 a.val
      from rfl,
    show (bhHonestStateA F desc 0 a.val).pubA =
      some (F.encode desc ((a.val : ZMod (F.order desc)) • F.generator desc)) from rfl,
    show (bhHonestStateADel F desc 0 a.val).corrupted = ∅ from rfl,
    Finset.notMem_empty, Bool.not_false, ↓reduceIte, bhRecvStep_honest_afterA]
  refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  uc_norm [tail, bhMidHandle, StateT.run, bhNetStep, bhDeliverB_honest_afterB,
    show (bhHonestStateB F desc 0 a.val b.val).pubB =
      some (F.encode desc ((b.val : ZMod (F.order desc)) • F.generator desc)) from rfl]

private theorem bhZeroPadEnv_mid_false_eval (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (z : List Bool) :
    ((bhMidMachine F desc ∅ false).run (bhZeroPadEnv F (fun _ => desc) κ z)).eval =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun b =>
          PMF.pure (decide (a * b = 0)) := by
  change Machine.closeEval ((bhMidMachine F desc ∅ false).link
    (bhZeroPadEnv F (fun _ => desc) κ z)) = _
  rw [Machine.link, show (bhMidMachine F desc ∅ false).init = pure (bhMidInit ∅) from rfl]
  uc_norm
  rw [bhZeroPadEnv_eq_prefix_bind_tail]
  refine (bhZeroPadPrefix_mid_eval F desc false (fun _ => bhZeroPadTail F desc)).trans ?_
  refine PMF.bind_congr_on_support _ _ _ fun a _ => PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  uc_norm [bhZeroPadTail, bhMidMachine, bhMidHandle, StateT.run, bhMidFinishSender, bhFinishArgs,
    bhHonestStateBDel, bhNetStep, Finset.notMem_empty, F.decode_encode, Bool.not_false, and_self,
    not_false_eq_true, ↓reduceIte, Bool.false_eq_true, ZMod.natCast_zmod_val, smul_smul,
    encode_smul_eq_encode_zero]

private theorem bhZeroPadEnv_mid_true_eval (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (z : List Bool) :
    ((bhMidMachine F desc ∅ true).run (bhZeroPadEnv F (fun _ => desc) κ z)).eval =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun r => PMF.pure (decide (r = 0)) := by
  change Machine.closeEval ((bhMidMachine F desc ∅ true).link
    (bhZeroPadEnv F (fun _ => desc) κ z)) = _
  rw [Machine.link, show (bhMidMachine F desc ∅ true).init = pure (bhMidInit ∅) from rfl]
  uc_norm
  rw [bhZeroPadEnv_eq_prefix_bind_tail]
  refine (bhZeroPadPrefix_mid_eval F desc true (fun _ => bhZeroPadTail F desc)).trans ?_
  refine (PMF.bind_congr_on_support _ _ _ fun a _ =>
    (PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)).trans
    (PMF.bind_const _ _)
  uc_norm [bhZeroPadTail, bhMidMachine, bhMidHandle, StateT.run, bhMidFinishSender, bhFinishArgs,
    bhHonestStateBDel, Finset.notMem_empty, F.decode_encode, Bool.not_false, and_self,
    not_false_eq_true, ↓reduceIte]
  refine (PMF.bind_congr_on_support _ _ _ fun r _ => ?_).trans (by
    simpa only [ZMod.natCast_zmod_val] using ProbComp.eval_bind_unifFin_val (F.order desc)
      (fun n => PMF.pure (decide ((n : ZMod (F.order desc)) = 0))))
  uc_norm [bhMidHandle, StateT.run, bhNetStep, encode_smul_eq_encode_zero]

private theorem prob_unif_mul_eq_zero (q : ℕ) [Fact q.Prime] :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b => PMF.pure (decide (a * b = 0))) true =
      (q : ℝ≥0∞)⁻¹ + ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
  rw [PMF.bind_apply, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  have h0 : ((PMF.uniformOfFintype (ZMod q)).bind fun b =>
      PMF.pure (decide ((0 : ZMod q) * b = 0))) true = 1 := by
    simp [PMF.bind_const]
  have hne : ∀ a ∈ Finset.univ.erase (0 : ZMod q),
      PMF.uniformOfFintype (ZMod q) a *
        ((PMF.uniformOfFintype (ZMod q)).bind fun b => PMF.pure (decide (a * b = 0))) true =
      (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ := by
    intro a ha
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    have hinner : ((PMF.uniformOfFintype (ZMod q)).bind fun b =>
        PMF.pure (decide (a * b = 0))) true = (q : ℝ≥0∞)⁻¹ := by
      rw [show (fun b : ZMod q => PMF.pure (decide (a * b = 0))) =
          fun b => PMF.pure (decide ((0 : ZMod q) = b)) from
          funext fun b => by simp [mul_eq_zero, ha0, eq_comm]]
      simpa only [ZMod.card] using PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
    rw [hinner, PMF.uniformOfFintype_apply, ZMod.card]
  rw [h0, PMF.uniformOfFintype_apply, ZMod.card, mul_one, Finset.sum_congr rfl hne,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card, nsmul_eq_mul]

/-- Exact real acceptance probability `(2 * q - 1) / q ^ 2` (`q = F.order (d κ)`) of
`bhZeroPadEnv F d` against `bhOTPChannel F d`. -/
theorem bhZeroPadEnv_real_succProbability (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (z : List Bool) (κ : ℕ) :
    Game.succProbability
        (adaptiveWorld .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) ⟨bhZeroPadEnv F d, z⟩ κ) =
      ((2 * F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2 := by
  set q := F.order (d κ)
  have hq2 : 2 ≤ q := Nat.Prime.two_le Fact.out
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hE : (adaptiveWorld .adaptive (bhOTPChannel F d)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) ⟨bhZeroPadEnv F d, z⟩ κ) true =
      ↑((q : ℝ≥0)⁻¹ + ((q - 1 : ℕ) : ℝ≥0) * ((q : ℝ≥0)⁻¹ * (q : ℝ≥0)⁻¹)) := by
    rw [adaptiveWorld, eval_bhReal_eq_bhMid_false F d (fun _ => ∅) (bhZeroPadEnv F d) κ z,
      show bhZeroPadEnv F d κ z = bhZeroPadEnv F (fun _ => d κ) κ z from rfl,
      bhZeroPadEnv_mid_false_eval F (d κ) κ z, prob_unif_mul_eq_zero q, ENNReal.coe_add,
      ENNReal.coe_mul, ENNReal.coe_mul,
      ENNReal.coe_inv (by exact_mod_cast (by omega : q ≠ 0) : (q : ℝ≥0) ≠ 0),
      ENNReal.coe_natCast, ENNReal.coe_natCast]
  rw [Game.succProbability, hE, ENNReal.toNNReal_coe]
  apply NNReal.coe_injective
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_div,
    NNReal.coe_pow, NNReal.coe_natCast]
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ 2 * q)]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp [hq0]; ring

/-- Exact random-hybrid acceptance probability `1 / q` (`q = F.order (d κ)`) of `bhZeroPadEnv F d`
against `bhMidMachine ... true`. -/
theorem bhZeroPadEnv_mid_true_succProbability (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (z : List Bool) (κ : ℕ) :
    Game.succProbability (bhMidWorld F d (fun _ => ∅) true ⟨bhZeroPadEnv F d, z⟩ κ) =
      (F.order (d κ) : ℝ≥0)⁻¹ := by
  let q := F.order (d κ)
  have hE : bhMidWorld F d (fun _ => ∅) true ⟨bhZeroPadEnv F d, z⟩ κ true = (q : ℝ≥0∞)⁻¹ := by
    dsimp only [bhMidWorld]
    have heq : bhZeroPadEnv F d κ z = bhZeroPadEnv F (fun _ => d κ) κ z := rfl
    rw [heq, bhZeroPadEnv_mid_true_eval F (d κ) κ z]
    have h0 := PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
    simpa only [@eq_comm (ZMod q) 0 _, ZMod.card] using h0
  rw [Game.succProbability, hE, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Exact distinguishing advantage `(q - 1) / q ^ 2` (`q = F.order (d κ)`) achieved by
`bhZeroPadEnv F d` between `bhOTPChannel F d` and `bhMidMachine ... true`. -/
theorem bhZeroPadEnv_advantage_eq (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (z : List Bool) (κ : ℕ) :
    Game.advantage
        (adaptiveWorld .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) ⟨bhZeroPadEnv F d, z⟩ κ)
        (bhMidWorld F d (fun _ => ∅) true ⟨bhZeroPadEnv F d, z⟩ κ) =
      ((F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2 := by
  set q := F.order (d κ)
  have hq_eq : F.order (d κ) = q := rfl
  have hq2 : 2 ≤ q := Nat.Prime.two_le Fact.out
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  apply NNReal.coe_injective
  rw [Game.coe_advantage, bhZeroPadEnv_real_succProbability F d z κ,
    bhZeroPadEnv_mid_true_succProbability F d z κ, hq_eq]
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast]
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ 2 * q)]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hdiff : (2 * (q : ℝ) - 1) / (q : ℝ) ^ 2 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / (q : ℝ) ^ 2 := by
    field_simp [hq0]; ring
  rw [hdiff, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ q)))
    (sq_nonneg _))]

/-- The exact zero-padding gap of `bhZeroPadEnv F d` lies strictly in `(0, 1)` for every
prime-order group parameter `d κ`. -/
theorem bhZeroPadEnv_advantage_pos_and_lt_one (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (z : List Bool) (κ : ℕ) :
    (0 : ℝ≥0) < Game.advantage
        (adaptiveWorld .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) ⟨bhZeroPadEnv F d, z⟩ κ)
        (bhMidWorld F d (fun _ => ∅) true ⟨bhZeroPadEnv F d, z⟩ κ) ∧
      Game.advantage
        (adaptiveWorld .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) ⟨bhZeroPadEnv F d, z⟩ κ)
        (bhMidWorld F d (fun _ => ∅) true ⟨bhZeroPadEnv F d, z⟩ κ) < 1 := by
  rw [bhZeroPadEnv_advantage_eq]
  let q := F.order (d κ)
  have hq2 : 2 ≤ q := Nat.Prime.two_le Fact.out
  have hden : (0 : ℝ≥0) < (q : ℝ≥0) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
  refine ⟨div_pos (Nat.cast_pos.mpr (by omega)) hden, (div_lt_one hden).mpr ?_⟩
  have hq_sq : q ≤ q * q := Nat.le_mul_self q
  rw [sq]
  exact_mod_cast (by omega : q - 1 < q * q)

/-- Concrete DDH lower bound from `bhZeroPadEnv`: `bhDDHDistinguisher` achieves DDH distinguishing
advantage at least `(F.order (d κ) - 1) / (F.order (d κ)) ^ 2`. -/
theorem bhZeroPadEnv_ddh_lower_bound (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (z : List Bool) (κ : ℕ) :
    ((F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2 ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisher F (fun _ => ∅) (bhZeroPadEnv F d) z) κ)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisher F (fun _ => ∅) (bhZeroPadEnv F d) z) κ) := by
  rw [← bhZeroPadEnv_advantage_eq F d z κ]
  exact advantage_bhReal_bhMid_true_le_ddh F d (fun _ => ∅) (bhZeroPadEnv F d) κ z

/-- Concrete call-bounded refutation: at any call budget `b ≥ 8` and error threshold
`ε κ b < (F.order (d κ) - 1) / (F.order (d κ)) ^ 2`, `bhOTPChannel` is not concretely
`(AdaptiveEnvWithin, ε)`-indistinguishable from `bhMidMachine ... true`. -/
theorem not_bhOTP_vs_bhMid_indistinguishableWithin_of_lt
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {ε : ℕ → ℕ → ℝ≥0} (κ b : ℕ) (hb : 8 ≤ b)
    (hε : ε κ b < ((F.order (d κ) - 1 : ℕ) : ℝ≥0) / (F.order (d κ) : ℝ≥0) ^ 2) :
    ¬ Game.IndistinguishableWithin
        (adaptiveWorld .adaptive (bhOTPChannel F d)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR))
        (bhMidWorld F d (fun _ => ∅) true)
        AdaptiveEnvWithin ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ b ⟨bhZeroPadEnv F d, []⟩
    ((bhZeroPadEnv_isQueryBounded F d κ []).mono hb) ?_
  rwa [bhZeroPadEnv_advantage_eq]

end Cslib.Crypto.Protocols.UC
