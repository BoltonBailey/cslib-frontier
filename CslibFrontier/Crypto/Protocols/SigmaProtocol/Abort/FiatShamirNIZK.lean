/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Abort.FiatShamir
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Languages.Probabilistic.RandomOracle.AbortErase
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Programmable-ROM Zero-Knowledge for Aborting Fiat–Shamir NIZK

Extends `CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK` to aborting Sigma protocols
(`AbortSigmaProtocol X Y T C Z := SigmaProtocol X Y T C (Option Z)`), where the prover outputs
`none` on abort and erases its commitment from the published proof.

Unlike the non-aborting Fiat–Shamir NIZK theorem in `FiatShamirNIZK.lean`, a witness-free
simulator that sees only `none` on an aborted prove query cannot program the hidden aborted
commitment in the random-oracle cache. Using the shared two-channel ROM abort-erasure lemmas in
`CslibFrontier.Languages.Probabilistic.RandomOracle.AbortErase`, this module proves:

1. Non-abort completeness (`fiatShamirAbortNIZK_verify_of_prove`,
   `fiatShamirAbortNIZKCompleteGame_eq_map_isSome`, `fiatShamirAbortNIZK_complete_prob_ge`).
2. Adaptive multi-query programmable-ROM real-to-erased closeness
   (`fiatShamirAbortNIZK_real_closeTo_erase`) and statistical/exact zero-knowledge bounds
   (`fiatShamirAbortNIZK_zk_bound_stat`, `fiatShamirAbortNIZK_zk_bound`) with concrete bound
   `Qp * (Qp + Qro) * δ` (plus `Qp * εHvzk` for statistical HVZK).

These concrete bounds fix a single protocol and make no simulator-efficiency claim.

## Main definitions

* `fiatShamirAbortNIZKProve`, `fiatShamirAbortNIZKVerify`, `fiatShamirAbortNIZKCompleteGame`.
* `fiatShamirAbortNIZKRealHandler`, `fiatShamirAbortNIZKProgramStep`,
  `fiatShamirAbortNIZKProgramHandler`.
* `fiatShamirAbortNIZKRealGame`, `fiatShamirAbortNIZKEraseGame`, `fiatShamirAbortNIZKSimGame`.

## Main results

* `fiatShamirAbortNIZK_verify_of_prove`, `fiatShamirAbortNIZKCompleteGame_eq_map_isSome`,
  `fiatShamirAbortNIZK_complete_prob_ge`.
* `fiatShamirAbortNIZK_real_closeTo_erase`, `fiatShamirAbortNIZK_zk_bound_stat`,
  `fiatShamirAbortNIZK_zk_bound`.

## References

* [V. Lyubashevsky, *Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009], ASIACRYPT 2009 (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 19.4 (aborting Sigma protocols), Section 20.3.3 (Fiat–Shamir prover/verifier and
  completeness), and Section 20.3.5 (Attack Game 20.3 and bound (20.9); aborting extension locator
  not verified).
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature Cslib.OracleComp Cslib.RandomOracle
open scoped BigOperators ENNReal NNReal

section AbortingFS
variable {X Y T C Z : Type}

/-- Single-attempt Fiat–Shamir-with-aborts NIZK prover, erasing the commitment to `none` on
abort. -/
@[expose] def fiatShamirAbortNIZKProve (P : AbortSigmaProtocol X Y T C Z) (x : X) (y : Y)
    (coins : T × P.State) : OracleComp (NIZKHashSpec Y T C) (Option (T × Z)) :=
  (fun c => (P.respond x y coins.2 c).map fun z => (coins.1, z)) <$>
    OracleComp.query (spec := NIZKHashSpec Y T C) (y, coins.1)

/-- Fiat–Shamir-with-aborts NIZK verifier for a published non-aborted proof `(t, z)`. -/
@[expose] def fiatShamirAbortNIZKVerify (P : AbortSigmaProtocol X Y T C Z) (y : Y) (prf : T × Z) :
    OracleComp (NIZKHashSpec Y T C) Bool :=
  (fun c => P.verify y prf.1 c (some prf.2)) <$>
    OracleComp.query (spec := NIZKHashSpec Y T C) (y, prf.1)

variable [DecidableEq Y] [DecidableEq T] [Fintype C] [Nonempty C]

/-- Single-attempt honest prove-then-verify game from an empty lazy random-oracle cache. -/
@[expose] noncomputable def fiatShamirAbortNIZKCompleteGame (P : AbortSigmaProtocol X Y T C Z)
    (x : X) (y : Y) : Game :=
  (P.commit x y).bind fun coins =>
    ((interpret (oracle C) (fiatShamirAbortNIZKProve P x y coins)).run []).bind fun (prf?, cs) =>
      match prf? with
      | none => PMF.pure false
      | some prf =>
        ((interpret (oracle C) (fiatShamirAbortNIZKVerify P y prf)).run cs).map Prod.fst

/-- Support-level non-abort completeness of `fiatShamirAbortNIZKProve` from any initial RO cache. -/
theorem fiatShamirAbortNIZK_verify_of_prove {P : AbortSigmaProtocol X Y T C Z} {R : X → Y → Prop}
    (hC : P.NonAbortComplete R) {x : X} {y : Y} (hxy : R x y)
    {coins : T × P.State} (hcoins : coins ∈ (P.commit x y).support)
    (cache : List ((Y × T) × C)) {prf : T × Z} {cache' : List ((Y × T) × C)}
    (hp : (some prf, cache') ∈
      ((interpret (oracle C) (fiatShamirAbortNIZKProve P x y coins)).run cache).support)
    {acc : Bool} {cache'' : List ((Y × T) × C)}
    (hv : (acc, cache'') ∈
      ((interpret (oracle C) (fiatShamirAbortNIZKVerify P y prf)).run cache').support) :
    acc = true := by
  simp only [fiatShamirAbortNIZKProve, fiatShamirAbortNIZKVerify, interpret_map, interpret_query,
    StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hp hv
  obtain ⟨⟨c, c₁⟩, hc₁, heq⟩ := hp
  obtain ⟨hprf, rfl⟩ := Prod.mk.inj heq
  cases hresp : P.respond x y coins.2 c with
  | none => simp only [hresp, Option.map_none, reduceCtorEq] at hprf
  | some z =>
    simp only [hresp, Option.map_some, Option.some.injEq] at hprf
    subst hprf
    obtain ⟨⟨c', c₂⟩, hc₂, hveq⟩ := hv
    dsimp only [oracle, StateT.run] at hc₁ hc₂
    have hl := (RandomOracle.mem_support_memoize_lookup _ _ hc₁).1
    rw [memoize_of_some _ _ _ _ hl, Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hc₂
    obtain ⟨hce, _⟩ := Prod.mk.inj hc₂
    obtain ⟨rfl, _⟩ := Prod.mk.inj hveq
    rw [hce]
    refine hC x y hxy c coins.1 z ?_
    simp only [acceptedTranscript, SigmaProtocol.transcript, PMF.map_comp, PMF.mem_support_map_iff]
    exact ⟨coins, hcoins, by simp only [Function.comp_apply, hresp, Option.map_some]⟩

/-- Exact law of `fiatShamirAbortNIZKCompleteGame`: under `NonAbortComplete`, acceptance coincides
with the non-abort indicator of `P.acceptedConversation x y`. -/
theorem fiatShamirAbortNIZKCompleteGame_eq_map_isSome {P : AbortSigmaProtocol X Y T C Z}
    {R : X → Y → Prop} (hC : P.NonAbortComplete R) {x : X} {y : Y} (hxy : R x y) :
    fiatShamirAbortNIZKCompleteGame P x y = (P.acceptedConversation x y).map Option.isSome := by
  have hs : fiatShamirAbortNIZKCompleteGame P x y = (P.commit x y).bind fun ts =>
      (PMF.uniformOfFintype C).bind fun c => PMF.pure (P.respond x y ts.2 c).isSome := by
    unfold fiatShamirAbortNIZKCompleteGame
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ts hts => ?_
    simp only [fiatShamirAbortNIZKProve, interpret_map, interpret_query, StateT.run_map,
      PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def, oracle]
    change (memoize (fun _ => PMF.uniformOfFintype C) (y, ts.1) []).bind _ = _
    rw [memoize_nil]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun c => ?_)
    cases hr : P.respond x y ts.2 c with
    | none => simp only [Option.map_none, Option.isSome_none]
    | some z =>
      simp only [Option.map_some, Option.isSome_some, fiatShamirAbortNIZKVerify, interpret_map,
        interpret_query, StateT.run_map, PMF.monad_map_eq_map, PMF.map_comp]
      change (memoize (fun _ => PMF.uniformOfFintype C) (y, ts.1) [((y, ts.1), c)]).map _ = _
      rw [memoize_of_some _ _ _ c (by simp only [List.lookup_cons, beq_self_eq_true]),
        Probability.PMF.monad_pure_eq_pure, PMF.pure_map]
      exact congrArg PMF.pure (hC x y hxy c ts.1 z (by
        simp only [acceptedTranscript, SigmaProtocol.transcript, PMF.map_comp,
          PMF.mem_support_map_iff]
        exact ⟨ts, hts, by simp only [Function.comp_apply, hr, Option.map_some]⟩))
  rw [hs, P.acceptedConversation_eq_bind]
  simp only [acceptedTranscript, SigmaProtocol.transcript, pmf_norm]
  pmf_swap with c ts
  cases P.respond x y ts.2 c <;> rfl

/-- Single-attempt ROM completeness from an average-challenge abort bound:
`Pr[fiatShamirAbortNIZKCompleteGame = true] ≥ 1 - εAbort`. -/
theorem fiatShamirAbortNIZK_complete_prob_ge {P : AbortSigmaProtocol X Y T C Z} {R : X → Y → Prop}
    (hC : P.NonAbortComplete R) {x : X} {y : Y} (hxy : R x y) {εAbort : ℝ}
    (hAbort : (P.acceptedConversation x y none).toReal ≤ εAbort) :
    1 - εAbort ≤ ((fiatShamirAbortNIZKCompleteGame P x y) true).toReal := by
  have hsum := congrArg (fun r : ℝ≥0 => (r : ℝ))
    (fiatShamirAbortNIZKCompleteGame P x y).succProbability_add_failProbability
  simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability,
    Game.coe_failProbability] at hsum
  have hf : fiatShamirAbortNIZKCompleteGame P x y false = P.acceptedConversation x y none := by
    rw [fiatShamirAbortNIZKCompleteGame_eq_map_isSome hC hxy, PMF.map_apply, tsum_eq_single none]
    · simp only [Option.isSome_none, ↓reduceIte]
    · rintro (_ | _) hne
      · exact (hne rfl).elim
      · simp only [Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
  rw [hf] at hsum
  linarith [hAbort]

/-- Real adaptive multi-query oracle handler for aborting Fiat–Shamir NIZK. -/
@[expose] noncomputable def fiatShamirAbortNIZKRealHandler (P : AbortSigmaProtocol X Y T C Z)
    (valid : X → Y → Bool) : (q : (X × Y) ⊕ (Y × T)) →
      StateT (List ((Y × T) × C)) PMF (NIZKDistinguisherSpec X Y T C Z q)
  | .inl (x, y) => fun cs => if valid x y then (P.commit x y).bind fun ts =>
      (interpret (oracle C) (fiatShamirAbortNIZKProve P x y ts)).run cs else PMF.pure (none, cs)
  | .inr yt => oracle C yt

/-- Per-query sampling kernel for `fiatShamirAbortNIZKProgramHandler`: programs `((y, t), c)` on
`some (t, z)` and emits no cache entries on `none`. -/
@[expose] noncomputable def fiatShamirAbortNIZKProgramStep
    (sample : X → Y → C → PMF (Option (T × Z))) (valid : X → Y → Bool) :
    X × Y → PMF (Option (T × Z) × List ((Y × T) × C))
  | (x, y) =>
    if valid x y then
      (PMF.uniformOfFintype C).bind fun c =>
        (sample x y c).map fun
          | some (t, z) => (some (t, z), [((y, t), c)])
          | none => (none, [])
    else PMF.pure (none, [])

/-- Overwrite-on-non-abort handler: programs `(y, t) ↦ c` on `some`, keeps cache on `none`. -/
@[expose] noncomputable def fiatShamirAbortNIZKProgramHandler
    (sample : X → Y → C → PMF (Option (T × Z))) (valid : X → Y → Bool) :
    (q : (X × Y) ⊕ (Y × T)) →
      StateT (List ((Y × T) × C)) PMF (NIZKDistinguisherSpec X Y T C Z q) :=
  prependEntriesHandler (fun _ => PMF.uniformOfFintype C)
    (fiatShamirAbortNIZKProgramStep sample valid)

/-- Real adaptive multi-query aborting Fiat–Shamir NIZK game. -/
@[expose] noncomputable def fiatShamirAbortNIZKRealGame (P : AbortSigmaProtocol X Y T C Z)
    (valid : X → Y → Bool) (D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool) : Game :=
  ((interpret (fiatShamirAbortNIZKRealHandler P valid) D).run []).map Prod.fst

/-- Hybrid aborting FS game programming only non-aborted honest `acceptedTranscript` samples. -/
@[expose] noncomputable def fiatShamirAbortNIZKEraseGame (P : AbortSigmaProtocol X Y T C Z)
    (valid : X → Y → Bool) (D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool) : Game :=
  ((interpret (fiatShamirAbortNIZKProgramHandler P.acceptedTranscript valid) D).run []).map Prod.fst

/-- Witness-free programmable-ROM simulated game for aborting Fiat–Shamir NIZK. -/
@[expose] noncomputable def fiatShamirAbortNIZKSimGame
    (simulate : Y → C → PMF (Option (T × Z))) (valid : X → Y → Bool)
    (D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool) : Game :=
  ((interpret (fiatShamirAbortNIZKProgramHandler (fun _ => simulate) valid) D).run []).map Prod.fst

/-- **Real-to-erased adaptive programmable-ROM hop**: replacing the lazy-RO prover with honest
non-abort overwrite programming (`fiatShamirAbortNIZKEraseGame`) shifts output laws by at most
`Qp * (Qp + Qro) * δ` in `CloseTo` (no simulator-efficiency claim). -/
theorem fiatShamirAbortNIZK_real_closeTo_erase {P : AbortSigmaProtocol X Y T C Z}
    {R : X → Y → Prop} {valid : X → Y → Bool} {δ : ℝ≥0}
    (hvalid : ∀ x y, valid x y = true → R x y) (hUnpred : P.UnpredictableCommitments R δ)
    {D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool} {Qp Qro : ℕ}
    (hD : NIZKCallBounded D Qp Qro) :
    CloseTo (fiatShamirAbortNIZKRealGame P valid D) (fiatShamirAbortNIZKEraseGame P valid D)
      ((Qp * (Qp + Qro) : ℕ) * (δ : ℝ≥0∞)) := by
  let raw : X × Y → PMF ((Y × T) × List ((Y × T) × C) × Option (T × Z)) := fun (x, y) =>
    (P.commit x y).bind fun ts => (PMF.uniformOfFintype C).map fun c =>
      ((y, ts.1), [((y, ts.1), c)], (P.respond x y ts.2 c).map fun z => (ts.1, z))
  have hU : ∀ x y, valid x y = true →
      ∀ k : Y × T, ((P.commit x y).map fun ts => (y, ts.1)) k ≤ (δ : ℝ≥0∞) :=
    fun x y hv => RandomOracle.map_comp_apply_le_of_injective (fun _ _ h => (Prod.mk.inj h).2)
      (hUnpred x y (hvalid x y hv))
  have h := closeTo_twoChannel_rom_erase 1 (δ : ℝ≥0∞) (fun _ => PMF.uniformOfFintype C) id
    (fun xy => valid xy.1 xy.2) (fiatShamirAbortNIZKRealHandler P valid)
    (fiatShamirAbortNIZKProgramStep P.acceptedTranscript valid) raw
    (fun _ _ => rfl)
    (fun ⟨x, y⟩ cs r hr => by
      dsimp only [fiatShamirAbortNIZKRealHandler] at hr
      cases hv : valid x y <;> simp only [hv, Bool.false_eq_true, ↓reduceIte,
        fiatShamirAbortNIZKProve, interpret_map, interpret_query, StateT.run_map, oracle] at hr
      · supp_cases hr
        exact Nat.le_succ _
      · supp_cases hr with ⟨_, _, ⟨_, _⟩, hm, rfl⟩
        exact RandomOracle.length_le_of_mem_support_memoize _ _ cs hm)
    (fun ⟨x, y⟩ hv => ⟨fun cs => by simp only [fiatShamirAbortNIZKRealHandler, hv,
        Bool.false_eq_true, ↓reduceIte],
      by simp only [fiatShamirAbortNIZKProgramStep, hv, Bool.false_eq_true, ↓reduceIte]⟩)
    (fun ⟨x, y⟩ hv k => (show (raw (x, y)).map Prod.fst =
        (P.commit x y).map (fun ts : T × P.State => (y, ts.1)) by
      simp only [raw, PMF.map, Function.comp_def, pmf_norm, PMF.bind_const]) ▸ hU x y hv k)
    (fun ⟨x, y⟩ _ k es op hr e he => by
      supp_cases hr [raw]
      exact congrArg Prod.fst (List.mem_singleton.mp he))
    (fun ⟨x, y⟩ hv cs E => by
      simp only [fiatShamirAbortNIZKRealHandler, hv, ↓reduceIte, fiatShamirAbortNIZKProve,
        interpret_map, interpret_query, StateT.run_map, oracle, raw, pmf_norm,
        List.singleton_append]
      have hbad := Probability.PMF.toOuterMeasure_bind_le_add_of_le (P.commit x y)
        (fun ts => (memoize (fun _ => PMF.uniformOfFintype C) (y, ts.1) cs).map fun r =>
          ((P.respond x y ts.2 r.1).map fun z => (ts.1, z), r.2))
        (fun ts => (PMF.uniformOfFintype C).map fun c =>
          ((P.respond x y ts.2 c).map fun z => (ts.1, z), ((y, ts.1), c) :: cs))
        E E {ts | (cs.lookup (y, ts.1)).isSome} 0 fun ts _ hnot => by
          have hl : cs.lookup (y, ts.1) = none := Option.not_isSome_iff_eq_none.mp hnot
          rw [memoize_of_none _ _ _ hl]
          simp only [pmf_norm, PMF.map, Function.comp_def, add_zero]
          exact le_rfl
      refine hbad.trans (by
        rw [add_zero]
        exact add_le_add le_rfl (((P.commit x y).toOuterMeasure.mono fun ts hts => by
          obtain ⟨e, he, hbeq⟩ := List.lookup_isSome_iff.mp hts
          exact ⟨e, he, (eq_of_beq hbeq).symm⟩).trans
          (RandomOracle.toOuterMeasure_exists_mem_fst_eq_le (hU x y hv) cs))))
    (fun ⟨x, y⟩ hv => by
      simp only [fiatShamirAbortNIZKProgramStep, hv, ↓reduceIte, raw, acceptedTranscript,
        SigmaProtocol.transcript]
      pmf_swap with ts c
      cases P.respond x y ts.2 c <;> rfl)
    ⟨hD.1, hD.2⟩
  simpa only [fiatShamirAbortNIZKRealGame, fiatShamirAbortNIZKEraseGame,
    fiatShamirAbortNIZKProgramHandler, one_mul] using h

/-- **Aborting FS programmable-ROM ZK (statistical `εHvzk` form)**: concrete single-protocol bound
`Qp * (Qp + Qro) * δ + Qp * εHvzk` (no simulator-efficiency claim). -/
theorem fiatShamirAbortNIZK_zk_bound_stat {P : AbortSigmaProtocol X Y T C Z}
    {R : X → Y → Prop} {simulate : Y → C → PMF (Option (T × Z))} {valid : X → Y → Bool}
    {δ εHvzk : ℝ≥0} (hvalid : ∀ x y, valid x y = true → R x y)
    (hUnpred : P.UnpredictableCommitments R δ)
    (hSim : ∀ x y, R x y → ∀ c,
      CloseTo (P.acceptedTranscript x y c) (simulate y c) (εHvzk : ℝ≥0∞))
    {D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool} {Qp Qro : ℕ}
    (hD : NIZKCallBounded D Qp Qro) :
    |((fiatShamirAbortNIZKRealGame P valid D) true).toReal -
      ((fiatShamirAbortNIZKSimGame simulate valid D) true).toReal| ≤
      (Qp : ℝ) * ((Qp : ℝ) + Qro) * δ + (Qp : ℝ) * εHvzk := by
  have h2 : CloseTo (fiatShamirAbortNIZKEraseGame P valid D)
      (fiatShamirAbortNIZKSimGame simulate valid D) ((Qp : ℝ≥0∞) * (εHvzk : ℝ≥0∞)) :=
    closeTo_prependEntriesHandler (fun _ => PMF.uniformOfFintype C)
      (fiatShamirAbortNIZKProgramStep P.acceptedTranscript valid)
      (fiatShamirAbortNIZKProgramStep (fun _ => simulate) valid)
      (fun ⟨x, y⟩ => by
        dsimp only [fiatShamirAbortNIZKProgramStep]
        cases hv : valid x y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (CloseTo.refl _).mono zero_le
        · simp only [↓reduceIte]
          exact CloseTo.bind_right _ fun c _ => (hSim x y (hvalid x y hv) c).map _)
      hD.1 []
  have h12 : CloseTo (fiatShamirAbortNIZKRealGame P valid D)
      (fiatShamirAbortNIZKSimGame simulate valid D)
      (((Qp * (Qp + Qro) : ℕ) * δ + (Qp : ℝ≥0) * εHvzk : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using
      (fiatShamirAbortNIZK_real_closeTo_erase hvalid hUnpred hD).trans h2
  have hadv : ((Game.advantage (fiatShamirAbortNIZKRealGame P valid D)
      (fiatShamirAbortNIZKSimGame simulate valid D) : ℝ≥0) : ℝ) ≤
      (((Qp * (Qp + Qro) : ℕ) * δ + (Qp : ℝ≥0) * εHvzk : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp h12)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hadv
  push_cast at hadv
  exact hadv

/-- **Aborting FS programmable-ROM ZK (exact `NonAbortSpecialHVZK` form)**: concrete single-protocol
bound `Qp * (Qp + Qro) * δ` (no simulator-efficiency claim). -/
theorem fiatShamirAbortNIZK_zk_bound {P : AbortSigmaProtocol X Y T C Z}
    {R : X → Y → Prop} {simulate : Y → C → PMF (Option (T × Z))} {valid : X → Y → Bool} {δ : ℝ≥0}
    (hvalid : ∀ x y, valid x y = true → R x y) (hHVZK : P.NonAbortSpecialHVZK R simulate)
    (hUnpred : P.UnpredictableCommitments R δ)
    {D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool} {Qp Qro : ℕ}
    (hD : NIZKCallBounded D Qp Qro) :
    |((fiatShamirAbortNIZKRealGame P valid D) true).toReal -
      ((fiatShamirAbortNIZKSimGame simulate valid D) true).toReal| ≤
      (Qp : ℝ) * ((Qp : ℝ) + Qro) * δ := by
  have h := fiatShamirAbortNIZK_zk_bound_stat (simulate := simulate) (εHvzk := 0)
    hvalid hUnpred
    (fun x y hxy c => by rw [hHVZK.acceptedTranscript_eq x y hxy c]; exact CloseTo.refl _) hD
  simpa only [NNReal.coe_zero, mul_zero, add_zero] using h

end AbortingFS

/-! ## Non-Vacuity Witness -/

/-- Non-vacuity witness for `fiatShamirAbortNIZK_complete_prob_ge` and
`fiatShamirAbortNIZK_zk_bound`: an aborting Sigma protocol with uniform `Bool × Fin 128`
commitments (`|T| = 256`) that aborts whenever `t.1 = false` achieves average abort rate
`1 / 2`, completeness `≥ 1 / 2`, and adaptive ZK advantage `≤ 2 / 256 < 1` for every
`(Qp = 1, Qro = 1)` distinguisher. -/
private example :
    let P : AbortSigmaProtocol Unit Unit (Bool × Fin 128) Bool (Bool × Fin 128) :=
      { State := Bool × Fin 128
        commit := fun _ _ => (PMF.uniformOfFintype (Bool × Fin 128)).map fun t => (t, t)
        respond := fun _ _ t _ => if t.1 then some t else none
        verify := fun _ t _ z? => z? == (if t.1 then some t else none) }
    let sim : Unit → Bool → PMF (Option ((Bool × Fin 128) × (Bool × Fin 128))) :=
      fun _ _ => (PMF.uniformOfFintype (Bool × Fin 128)).map fun t =>
        if t.1 then some (t, t) else none
    (1 : ℝ) / 2 ≤ ((fiatShamirAbortNIZKCompleteGame P () ()) true).toReal ∧
    ∀ (D : OracleComp (NIZKDistinguisherSpec Unit Unit (Bool × Fin 128) Bool
      (Bool × Fin 128)) Bool),
      NIZKCallBounded D 1 1 →
      |((fiatShamirAbortNIZKRealGame P (fun _ _ => true) D) true).toReal -
        ((fiatShamirAbortNIZKSimGame sim (fun _ _ => true) D) true).toReal| ≤ (2 : ℝ) / 256 := by
  intro P sim
  have hC : P.NonAbortComplete (fun _ _ => True) := fun _ _ _ _ t z hmem => by
    simp only [acceptedTranscript, SigmaProtocol.transcript, P, PMF.map_comp,
      PMF.mem_support_map_iff] at hmem
    obtain ⟨t', _, heq⟩ := hmem
    cases hb : t'.1 <;> simp only [Function.comp_apply, hb, ↓reduceIte, Bool.false_eq_true,
      Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [SigmaProtocol.Accepts, P, hb, ↓reduceIte, beq_self_eq_true]
  have hcomp : (1 : ℝ) / 2 ≤ ((fiatShamirAbortNIZKCompleteGame P () ()) true).toReal := by
    have htr (c : Bool) :
        ((P.acceptedTranscript () () c).map fun tz? =>
          tz?.map fun tz => (tz.1, c, tz.2)) none = (2 : ℝ≥0∞)⁻¹ := by
      simp only [acceptedTranscript, SigmaProtocol.transcript, P, PMF.map_comp,
        Function.comp_def, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
        Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.map_none,
        reduceCtorEq, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
        mul_comm (128 : ℝ≥0∞), mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
    have hnone : P.acceptedConversation () () none = (2 : ℝ≥0∞)⁻¹ := by
      rw [P.acceptedConversation_eq_bind]
      change ((PMF.uniformOfFintype Bool).bind fun c =>
        (P.acceptedTranscript () () c).map fun tz? =>
          tz?.map fun tz => (tz.1, c, tz.2)) none = _
      rw [PMF.bind_apply]
      simp_rw [htr]
      rw [ENNReal.tsum_mul_right, (PMF.uniformOfFintype Bool).tsum_coe, one_mul]
    have h := fiatShamirAbortNIZK_complete_prob_ge (P := P) (R := fun _ _ => True)
      (x := ()) (y := ()) (εAbort := 1 / 2) hC trivial (by
        rw [hnone, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num)
    linarith
  have hHVZK : P.NonAbortSpecialHVZK (fun _ _ => True) sim :=
    ⟨fun _ _ t z hmem => by
      simp only [sim, PMF.mem_support_map_iff] at hmem
      obtain ⟨t', _, heq⟩ := hmem
      cases hb : t'.1 <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Option.some.injEq,
        reduceCtorEq] at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp only [SigmaProtocol.Accepts, P, hb, ↓reduceIte, beq_self_eq_true],
     fun _ _ _ _ => by
      simp only [sim, acceptedTranscript, SigmaProtocol.transcript, P, PMF.map_comp,
        Function.comp_def]
      refine congrArg (PMF.map · _) (funext fun t => ?_)
      cases t.1 <;> rfl⟩
  have hU : P.UnpredictableCommitments (fun _ _ => True) (256 : ℝ≥0)⁻¹ := fun _ _ _ t => by
    simp only [P, PMF.map_comp, Function.comp_def]
    change (PMF.uniformOfFintype (Bool × Fin 128)).map id t ≤ _
    rw [PMF.map_id, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, ENNReal.coe_inv (show (256 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat]
    norm_num
  refine ⟨hcomp, fun D hD => ?_⟩
  have hz := fiatShamirAbortNIZK_zk_bound (valid := fun _ _ => true)
    (fun _ _ _ => trivial) hHVZK hU hD
  norm_num at hz ⊢
  exact hz

end Cslib.Crypto.Protocols.SigmaProtocol
