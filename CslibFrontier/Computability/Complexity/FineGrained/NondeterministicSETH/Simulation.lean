/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH.Defs
public import CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH.OracleTrace
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH.SimMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Unconditional linear-time simulation of adaptive fine-grained oracle reductions

Internal module for `CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH`.
Assembles the linear-time stream-output trace verifier from `CertStream` and `SimMachine`, proves
its soundness and exponential-time witness bounds, and establishes the four unconditional
constructive `NTIME` / `coNTIME` transfer theorems for adaptive deterministic and single-valued
nondeterministic fine-grained Turing reductions.

## Main results

* `Cslib.Complexity.nondetDecidableInExpTime_of_fineGrainedOracleReduction`,
  `Cslib.Complexity.coNondetDecidableInExpTime_of_fineGrainedOracleReduction`,
  `Cslib.Complexity.nondetDecidableInExpTime_of_singleValuedNondetFineGrainedOracleReduction`,
  `Cslib.Complexity.coNondetDecidableInExpTime_of_singleValuedNondetFineGrainedOracleReduction`:
  unconditional constructive native `MultiTapeTM` `NTIME` / `coNTIME` simulation of adaptive
  deterministic and single-valued nondeterministic (`exists_good_coins`) fine-grained Turing
  reductions.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
open NondeterministicSETH

/-! ### Linear-time trace verifier assembly, soundness, and exponential bounds -/

private noncomputable def traceVerifier {α : Type} (encA : α ↪ List Bool)
    {k kLy kVy kLn kVn : ℕ} {State SLy SVy SLn SVn : Type}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn)
    (p : α × List Bool) : Bool :=
  let stream := undelimit p.2
  let r1 := dropDelimited p.2
  let rawCerts := undelimit r1
  let rem := undelimit (dropDelimited r1)
  let wRev := (streamCheckCerts tmLy tmVy tmLn tmVn (decodeFrames rawCerts)).reverse
  wRev.headD false &&
    decide ((simPTM machine target).runClosedCoins stream (encA p.1) =
      wRev.tail.reverse ++ delimit rem ++ [false])

open ComputableInOWithOutput in
private theorem computableInO_traceVerifier {α : Type} {encA : α ↪ List Bool}
    {k kLy kVy kLn kVn : ℕ} {State SLy SVy SLn SVn : Type}
    [Finite State] [Finite SLy] [Finite SVy] [Finite SLn] [Finite SVn]
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn) :
    ComputableInOWithOutput
      (traceVerifier encA machine target tmLy tmVy tmLn tmVn)
      (encProd encA encBits) encBool
      (fun p => (encProd encA encBits p).length) (fun p => (encProd encA encBits p).length) := by
  have hw := snd encA encBits
  have hr1 := dropDelimited' hw
  have hwRev := (of_linear ComputableInDegree.bitsReverse).comp_linear
    ((computableInO_streamCheckCerts tmLy tmVy tmLn tmVn).comp_linear
      (computableInO_decodeFrames.comp_linear (undelimit' hr1)))
  have hhead :=
    (ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false).inO_one.comp_linear hwRev
  have hlog := (of_linear ComputableInDegree.bitsReverse).comp_linear
    ((ComputableInDegree.tail (enc₁ := encBool) (enc := encBits)).inO_one.comp_linear hwRev)
  have hrhs := linAppend (linAppend hlog (delimit' (undelimit' (dropDelimited' hr1))))
    (const (encIn := encProd encA encBits) (encMid := encBits) [false])
  have hsim := linPair
    (of_linear (MultiTapePTM.computableInDegree_runClosedCoins (simPTM machine target)))
    (undelimit' hw) ((fst encA encBits).of_enc_eq fun _ => rfl)
  exact (hhead.and' (linPair bitsEq hsim hrhs)).mono 2 (fun _ => by omega) (fun _ => by omega)

open Classical in
private theorem traceVerifier_sound {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} {μA : α → ℕ} {T_B : β → ℝ} {δ : ℝ}
    (R : SingleValuedNondetFineGrainedOracleReduction A encA μA B encB T_B δ) (target : Bool)
    (my : HalfCertMachine encB B T_B) (mn : HalfCertMachine encB Bᶜ T_B)
    (a : α) (w : List Bool)
    (hVw : traceVerifier encA R.machine target my.tmL my.tmV mn.tmL mn.tmV (a, w) = true) :
    MultiTapeTM.indicator A a = target := by
  simp only [traceVerifier, streamCheckCerts, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.headD_cons, List.tail_cons, List.reverse_reverse, Bool.and_eq_true,
    decide_eq_true_eq] at hVw
  set stream := undelimit w
  set certs := decodeFrames (undelimit (dropDelimited w))
  set rem := undelimit (dropDelimited (dropDelimited w))
  let qs := certs.filterMap fun e => if e.isEmpty then none else some (certQueryAns e)
  have hsim' : (simPTM R.machine target).runClosedCoins stream (encA a) = encodeLog qs rem := by
    rw [hVw.2, encodeLog, flatMap_certEmit_eq]
  obtain ⟨coins, hhalt, hout⟩ := simPTM_sound R.machine encB (fun w => decide (w ∈ encB '' B))
    target stream qs rem hsim' (fun cs q hq => R.queries_valid_all a cs q hq)
    (fun q ans hmem ⟨y, hy⟩ => by
      obtain ⟨e, he_mem, he_eq⟩ := List.mem_filterMap.mp hmem
      split_ifs at he_eq with hemp
      have hpair := Option.some.inj he_eq
      rw [← hy]
      exact (congrArg Prod.snd hpair).symm.trans (verifyOneCert_sound my mn
        (Bool.eq_false_iff.mpr hemp) (List.all_eq_true.mp hVw.1 e he_mem)
        ((congrArg Prod.fst hpair).trans hy.symm)))
  rw [oracleFinalCfg_eq_interpret_runConfigFromCoins] at hhalt hout
  rw [R.single_valued_sound a coins hhalt] at hout
  exact List.singleton_inj.mp hout

private theorem witness_frame_len_bound
    {simLen certsLen rawLen qSum remLen stepB C_agg C_q c e lenA expV C_tr : ℕ} {δ agg : ℝ}
    (hCagg : C_agg ≤ C_q)
    (hcerts : (certsLen : ℝ) ≤ (C_agg : ℝ) * agg + ((2 * C_q : ℕ) : ℝ) * rawLen + 4 * (qSum : ℝ))
    (hagg : agg ≤ c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c)
    (hstep : (stepB : ℝ) ≤ c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c)
    (hsim : simLen ≤ 4 * stepB + 3) (hraw : rawLen ≤ stepB) (hq : qSum + remLen ≤ stepB)
    (hexp : (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ expV)
    (hCtr : 2 * (3 * C_q + 14) * (2 * c) + 12 ≤ C_tr) :
    (2 * simLen + 1) + (2 * certsLen + 1) + (2 * remLen + 1) ≤
      C_tr * 2 ^ expV * (lenA + 1) ^ e := by
  have h1dom : (1 : ℝ) ≤ (2 : ℝ) ^ expV * ((lenA : ℝ) + 1) ^ e := by
    simpa only [Real.rpow_natCast] using one_le_two_rpow_mul_pow (L := lenA) (e := e)
      (Nat.cast_nonneg expV)
  have hS2 := le_two_mul_mul_of_le_mul_add (c := c) le_rfl
    (mul_le_mul_of_nonneg_right hexp (by positivity)) h1dom
  have hagg' : (C_agg : ℝ) * agg ≤ (C_q : ℝ) * (c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c) :=
    (mul_le_mul_of_nonneg_left hagg (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hCagg) (by positivity))
  have hlen1 : (certsLen : ℝ) + simLen + remLen ≤
      (3 * C_q + 14) * (c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c) + 3 := by cast_nlinarith
  have hR : (((2 * simLen + 1) + (2 * certsLen + 1) + (2 * remLen + 1) : ℕ) : ℝ) ≤
      ((C_tr * 2 ^ expV * (lenA + 1) ^ e : ℕ) : ℝ) := by cast_nlinarith
  exact_mod_cast hR

open Classical in
private theorem simulate_singleValuedNondet {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β} {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary) (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : SingleValuedNondetFineGrainedOracleReduction A encA μA B encB T_B δ) (target : Bool) :
    NondetDecidableInExpTime {a | MultiTapeTM.indicator A a = target} encA μA δ' := by
  have := R.finite_state
  obtain ⟨my⟩ := HalfCertMachine.ofNondetDecidable hB_yes
  obtain ⟨mn⟩ := HalfCertMachine.ofNondetDecidable hB_no
  have := my.finSL
  have := my.finSV
  have := mn.finSL
  have := mn.finSV
  obtain ⟨C_agg, C_q, hCagg, hcerts_ex⟩ := exists_trace_certs my mn
  let C_tr := 2 * (3 * C_q + 14) * (2 * R.c) + 12
  obtain ⟨E_tot, K_tot, ℓ, Tℓ, Sℓ, expFn, hℓO, hexp_ge, hℓ_ge, htime⟩ :=
    exists_exp_witness_len hμ_pt hδ_lt hδ'_nn C_tr R.e
  refine ⟨E_tot, ℓ, traceVerifier encA R.machine target my.tmL my.tmV mn.tmL mn.tmV, Tℓ, Sℓ, _, _,
    K_tot, hℓO, computableInO_traceVerifier R.machine target my.tmL my.tmV mn.tmL mn.tmV,
    fun a w hw => by
      rw [show (encProd encA encBits (a, w)).length = 2 * (encA a).length + 1 + ℓ a by
        rw [length_encProd, encBits_apply, hw]]
      exact htime a,
    fun a => ⟨fun ha => ?_, fun ⟨w, _, hVw⟩ => traceVerifier_sound R target my mn a w hVw⟩⟩
  obtain ⟨coins, hcoins_le, hhalt0, hagg⟩ := R.exists_good_coins a
  let g : List Bool → Bool := fun w => decide (w ∈ encB '' B)
  let qs := oracleQueryLog R.machine g coins (encA a)
  let final := oracleFinalCfg R.machine g coins (R.machine.initialConfig (encA a))
  have hhalt : final.tapes.state = none := by
    simpa only [final, g, oracleFinalCfg_eq_interpret_runConfigFromCoins] using hhalt0
  have hout : final.tapes.output = [target] := by
    simpa only [final, g, oracleFinalCfg_eq_interpret_runConfigFromCoins,
      show MultiTapeTM.indicator A a = target from ha] using R.single_valued_sound a coins hhalt0
  obtain ⟨certs, hcerts_all, hcerts_emit, hcerts_len_R⟩ := hcerts_ex qs fun ⟨q, ans⟩ hqa => by
    obtain ⟨y, hy⟩ := R.queries_valid_all a coins q (List.mem_map.mpr ⟨(q, ans), hqa, rfl⟩)
    refine ⟨y, hy, ?_⟩
    rw [oracleQueryLogFrom_mem_snd R.machine g coins _ hqa]
    simpa only [g, ← hy] using decide_eq_decide.mpr encB.injective.mem_set_image
  have hq_sum : (qs.map fun qa => qa.1.length).sum + (final.channels ()).queryBuffer.length ≤
      R.stepBound a := by
    have h := sum_queryLength_oracleQueryLogFrom_le R.machine g coins
      (R.machine.initialConfig (encA a))
    simp only [MultiTapeMachine.initialConfig, List.length_nil, zero_add] at h
    exact h.trans hcoins_le
  obtain ⟨simCoins, hsim_len, hsim_out⟩ := simPTM_complete R.machine g target coins hhalt hout
  let body := delimit simCoins ++ delimit (encList encBits certs) ++
    delimit (final.channels ()).queryBuffer
  have hbody_le : body.length ≤ ℓ a := by
    have h1 : body.length ≤ (2 * simCoins.length + 1) + (2 * (encList encBits certs).length + 1) +
        (2 * (final.channels ()).queryBuffer.length + 1) := by
      dsimp only [body]
      enc_len
    exact h1.trans ((witness_frame_len_bound hCagg hcerts_len_R hagg (R.stepBound_le a)
      (by omega) ((length_oracleQueryLogFrom_le ..).trans hcoins_le) hq_sum (hexp_ge a)
      le_rfl).trans (hℓ_ge a))
  refine ⟨body ++ List.replicate (ℓ a - body.length) false, by
    simp only [List.length_append, List.length_replicate]
    omega, ?_⟩
  simp only [traceVerifier, body, List.append_assoc, undelimit_delimit_append,
    dropDelimited_delimit_append, decodeFrames_encList, streamCheckCerts_append_nil_nil]
  simp only [streamCheckCerts, hcerts_all, hcerts_emit, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.headD_cons, List.tail_cons,
    List.reverse_reverse, Bool.true_and, decide_eq_true_eq, hsim_out, encodeLog, qs, final,
    List.append_assoc]

open Classical in
private theorem setOf_indicator_eq {α : Type} (A : Set α) :
    {a | MultiTapeTM.indicator A a = true} = A ∧ {a | MultiTapeTM.indicator A a = false} = Aᶜ :=
  ⟨Set.ext fun _ => by simp [MultiTapeTM.indicator],
   Set.ext fun _ => by simp [MultiTapeTM.indicator]⟩

/-- **Unconditional constructive `NTIME` simulation of adaptive single-valued nondeterministic
fine-grained Turing reductions** (motivated by
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], ITCS 2016, Lemma 2): if `A` has an adaptive
single-valued nondeterministic (`(N ∩ coN)TIME^B`) fine-grained Turing reduction to
`B ∈ NTIME(T_B) ∩ coNTIME(T_B)` at rate `δ` (requiring at least one halting coin sequence per
instance within budget, `SingleValuedNondetFineGrainedOracleReduction.exists_good_coins`), then
`A` is in `NondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`).

**Formal differences.** ITCS 2016 Lemma 2 transfers `(N ∩ coN)TIME` savings along deterministic
fine-grained reductions (`≤_FGR`, Definition 1). This theorem formalizes the `NTIME` transfer on
native `MultiTapeTM` / `MultiTapePTM` for a single exponential-rate reduction `δ → δ'` (given a
polynomial-time unary parameter `μA`) under the library's independent saved-choice model
`SingleValuedNondetFineGrainedOracleReduction` (`exists_good_coins`, with no halting-probability
or expected-time bound and no formal Las Vegas / Markov-inequality bridge). -/
theorem nondetDecidableInExpTime_of_singleValuedNondetFineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : SingleValuedNondetFineGrainedOracleReduction A encA μA B encB T_B δ) :
    NondetDecidableInExpTime A encA μA δ' :=
  (setOf_indicator_eq A).1 ▸ simulate_singleValuedNondet hμ_pt hδ_lt hδ'_nn hB_yes hB_no R true

/-- **Unconditional constructive `coNTIME` simulation of adaptive single-valued nondeterministic
fine-grained Turing reductions** (motivated by
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], ITCS 2016, Lemma 2): if `A` has an adaptive
single-valued nondeterministic (`(N ∩ coN)TIME^B`) fine-grained Turing reduction to
`B ∈ NTIME(T_B) ∩ coNTIME(T_B)` at rate `δ` (requiring at least one halting coin sequence per
instance within budget, `SingleValuedNondetFineGrainedOracleReduction.exists_good_coins`), then
`A` is in `CoNondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`).

**Formal differences.** ITCS 2016 Lemma 2 transfers `(N ∩ coN)TIME` savings along deterministic
fine-grained reductions (`≤_FGR`, Definition 1). This theorem formalizes the `coNTIME` transfer on
native `MultiTapeTM` / `MultiTapePTM` for a single exponential-rate reduction `δ → δ'` (given a
polynomial-time unary parameter `μA`) under the library's independent saved-choice model
`SingleValuedNondetFineGrainedOracleReduction` (`exists_good_coins`, with no halting-probability
or expected-time bound and no formal Las Vegas / Markov-inequality bridge). -/
theorem coNondetDecidableInExpTime_of_singleValuedNondetFineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : SingleValuedNondetFineGrainedOracleReduction A encA μA B encB T_B δ) :
    CoNondetDecidableInExpTime A encA μA δ' := by
  change NondetDecidableInExpTime Aᶜ encA μA δ'
  exact (setOf_indicator_eq A).2 ▸
    simulate_singleValuedNondet hμ_pt hδ_lt hδ'_nn hB_yes hB_no R false

/-- **Unconditional constructive `NTIME` simulation of adaptive deterministic fine-grained Turing
reductions** [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Lemma 2, "Fine-grained
reductions transfer savings for `(N ∩ coN)TIME`", used in Theorem 2): if `A` has an adaptive
deterministic fine-grained Turing reduction to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)` at rate `δ`, then
`A` is in `NondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`).

**Formal differences.** Formalizes the constructive `NTIME` half of Lemma 2 directly on native
multi-tape Turing machines (`MultiTapeTM`/`MultiTapePTM`) for a single exponential-rate reduction
`δ → δ'` (given a polynomial-time unary parameter `μA`) rather than general RAM time bounds
`(T_1, T_2)`, with zero polynomial blowup in the step or aggregate query budget. -/
theorem nondetDecidableInExpTime_of_fineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : FineGrainedOracleReduction A encA μA B encB T_B δ) :
    NondetDecidableInExpTime A encA μA δ' :=
  nondetDecidableInExpTime_of_singleValuedNondetFineGrainedOracleReduction hμ_pt hδ_lt hδ'_nn hB_yes
    hB_no (NondeterministicSETH.toSingleValuedNondet R)

/-- **Unconditional constructive `coNTIME` simulation of adaptive deterministic fine-grained Turing
reductions** [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Lemma 2, "Fine-grained
reductions transfer savings for `(N ∩ coN)TIME`", used in Theorem 2): if `A` has an adaptive
deterministic fine-grained Turing reduction to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)` at rate `δ`, then
`A` is in `CoNondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`).

**Formal differences.** Formalizes the constructive `coNTIME` half of Lemma 2 directly on native
multi-tape Turing machines (`MultiTapeTM`/`MultiTapePTM`) for a single exponential-rate reduction
`δ → δ'` (given a polynomial-time unary parameter `μA`) rather than general RAM time bounds
`(T_1, T_2)`, with zero polynomial blowup in the step or aggregate query budget. -/
theorem coNondetDecidableInExpTime_of_fineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : FineGrainedOracleReduction A encA μA B encB T_B δ) :
    CoNondetDecidableInExpTime A encA μA δ' :=
  coNondetDecidableInExpTime_of_singleValuedNondetFineGrainedOracleReduction hμ_pt hδ_lt hδ'_nn
    hB_yes hB_no (NondeterministicSETH.toSingleValuedNondet R)

end Cslib.Complexity
