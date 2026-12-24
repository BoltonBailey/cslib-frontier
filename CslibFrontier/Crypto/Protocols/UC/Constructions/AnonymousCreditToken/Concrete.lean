/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Invariant
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Call-Budgeted UC Security and Separations for VOLE-ACT

This module equips the `(n + 1)`-party VOLE-ACT construction `voleACTHybrid` / `voleACTProtocol`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Protocol.lean`) and the
ideal anonymous credit token functionality `fact`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/Core.lean`) with pointwise
and game-based concrete security results in the **statistical, unbounded-local-computation,
fixed-`(n + 1)`-party, static-corruption, pull-only UC port model** (`#6043`, `#11047`):

1. **Pointwise call budgets (`Protocol.lean`):** `voleACTHybrid_isBounded_at` and
   `voleACTProtocol_isBounded_at` (in
   `CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Protocol.lean`) bound
   every activation at a single security parameter `κ` by
   `max (tCk + tKg) (tNf + tOpen + tSign + 1)` (plus `1` for `compose`), without requiring
   polynomial schedules across all `κ`; `voleACTProtocol_polyBounded` is derived from them.
2. **Full-execution state invariant and `(V4)` spend-authorization soundness (`Game.SuccWithin`):**
   `mem_support_execMachine_voleACTProtocol_inv` lifts `VOLEACTState.Inv`, `NIZKState.Inv`, and
   honest-issuer spend witness tracking through arbitrary multi-step `execMachine` executions.
   `voleACT_spendAuthSoundness_succWithin` proves unconditional `0`-error concrete soundness: for
   arbitrary adversaries `A`, corruption sets `C`, and environments, every `.pendingSpend` answer of
   issuer `0` is `VOLEACTSpendAuthorized` in the final state: it comes from the actual pending
   issuer spend entry, satisfies `ctx.length ≤ cfg.ctxBound κ` and `debit < cfg.maxCredit κ`, and
   admits a `witBound`-bounded `(V4)` witness in `actNIZKRel` for the session key `sP.ck` and the
   honest issuer key (hence certified `Conservation.wordTag` opening and balance arithmetic via
   `actNIZKRel_spend_iff`).
3. **Concrete immediate spend-view anonymity (`0`-error `Game.IndistinguishableWithin`) on `fact`:**
   `fact_spendOrderSwap_indistinguishableWithin` shows that, from any state `s₀` with no
   pre-existing `.pending` spends targeting `nid₁` or `nid₂` (`hfresh`), the two submission orders
   of any two spend requests are indistinguishable with error `0` under `FactPollSpendOnly` suffixes
   (`pollPendingSpend`, `spendRefund`, and backdoor `.poll`) via a note-swap state
   bisimulation against arbitrary resource predicates `Within`.
4. **Sharp UC realizability separations (`advantage = 1`, `¬ Game.IndistinguishableWithin`):**
   `advantage_voleACT_vs_fact_immediateIssue_eq_one` and
   `not_voleACT_fact_immediateIssue_indistinguishableWithin_lt` formalize Difference #1 of
   `Protocol.lean` (`actImmediateIssueEnv`, `2` queries): `voleACTProtocol` and `fact` are
   separated with exact advantage `1` against **every** simulator `S` whenever `n ≥ 1`, `0, 1 ∉ C`,
   and `(ctx, amt)` is admissible. `advantage_voleACT_vs_fact_stmtBound_eq_one` and
   `not_voleACT_fact_stmtBound_indistinguishableWithin_lt` formalize Difference #5
   (`actIssueAckEnv`, `1` query) when `cfg.stmtBound κ` rejects an otherwise `fact`-admissible
   issuance commitment statement.
* **Originality:** These concrete call-budget certificates, `(V4)` spend-authorization
  soundness bounds, immediate spend-view anonymity, and UC realizability separations are developed
  here for this library and are not taken from a cited source.

## Main definitions

* `OpenSpendEntryOK`, `VOLEACTFullInv`: per-entry spend-witness tracking and the combined
  `(κ, C)` execution invariant for `voleACTProtocol cfg n`.
* `VOLEACTSpendAuthorized`, `voleACTSpendAuthGame`: `(V4)` spend-authorization predicate and
  soundness experiment.
* `FactPollSpendOnly`, `factSpendOrderGame`: immediate spend-order anonymity game on `fact`.
* `actImmediateIssueEnv`, `actIssueAckEnv`: minimal distinguishing environments separating
  `voleACTProtocol cfg n` and `fact`.

## Main results

* `voleACTProtocol_step_preserves_fullInv`, `mem_support_execMachine_voleACTProtocol_inv`:
  protocol-step and full-execution `VOLEACTFullInv` preservation.
* `VOLEACTFullInv.nextPendingSpend_authorized`: honest-issuer `.pollPendingSpend` answers are
  `VOLEACTSpendAuthorized`.
* `voleACT_spendAuthSoundness_succWithin`: unconditional `0`-error `(V4)` soundness.
* `fact_spendOrderSwap_indistinguishableWithin`: `0`-error concrete spend-order anonymity on
  `fact`.
* `not_voleACT_fact_immediateIssue_indistinguishableWithin_lt`,
  `not_voleACT_fact_stmtBound_indistinguishableWithin_lt`: sharp `advantage = 1` realizability
  separations against arbitrary simulators and resource predicates `Within`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and composition.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token issuance, spending, and `(V4)` range bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Game
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open scoped NNReal

/-! ### Full-execution state invariant and concrete `(V4)` spend-authorization soundness -/

/-- Spend-witness tracking for one issuer spend entry `ph` against commitment key `ck`, issuer
key `pk`, and `fnizk` state `sN`: every open entry (`.verifying`, `.queued`, `.pending`) satisfies
the `(ctxBound, maxCredit)` bounds, and either its issuer-owned `fnizk` verification tracks the
`(V4)` spend statement (`NIZKState.VerifyEntryOK`) or it carries a `witBound`-bounded
`actNIZKRel` witness for that statement. -/
@[expose] def OpenSpendEntryOK (cfg : VOLEACTConfig) {n : ℕ} (κ : ℕ) (ck pk : List Bool)
    (sN : NIZKState n) (ph : IssuerSpendPhase) : Prop :=
  match ph with
  | .verifying hVer d =>
    d.ctx.length ≤ cfg.ctxBound κ ∧ d.debit < cfg.maxCredit κ ∧
    sN.VerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ 0 hVer
      (encActNIZKStmt (ck, .spend ⟨pk, d.ctx, d.nf, d.debit, d.changeCom⟩))
  | .queued d | .pending d =>
    d.ctx.length ≤ cfg.ctxBound κ ∧ d.debit < cfg.maxCredit κ ∧
    ∃ w, w.length ≤ cfg.witBound κ ∧
      actNIZKRel cfg.toVOLEACTRelConfig κ
        (encActNIZKStmt (ck, .spend ⟨pk, d.ctx, d.nf, d.debit, d.changeCom⟩)) w = true
  | .decided _ => True

/-- Combined full-execution invariant for `voleACTProtocol cfg n` at `(κ, C)`: preserves
`VOLEACTState.Inv`, `NIZKState.Inv`, `(κ, C)` capture, and (when `0 ∉ C`) tracks spend witnesses
(`OpenSpendEntryOK`) for every issuer spend entry against the session key `sP.ck` and the honest
issuer key. -/
structure VOLEACTFullInv (cfg : VOLEACTConfig) {n : ℕ} (κ : ℕ) (C : Finset (Fin (n + 1)))
    (sP : VOLEACTState n) (sN : NIZKState n) : Prop where
  /-- The protocol-state invariant `VOLEACTState.Inv`. -/
  inv : sP.Inv cfg
  /-- The protocol state captured security parameter `κ`. -/
  secParam : sP.secParam = κ
  /-- The protocol state captured corruption set `C`. -/
  corrupt : sP.corrupt = C
  /-- The `fnizk` state invariant `NIZKState.Inv` for `actNIZKRel`. -/
  nizkInv : sN.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound
  /-- The `fnizk` state captured security parameter `κ`. -/
  nizkSecParam : sN.secParam = κ
  /-- With an honest issuer, every issuer spend entry is tracked by `OpenSpendEntryOK`. -/
  spends : (0 : Fin (n + 1)) ∉ C → ∃ pk, sP.issuerPK = some pk ∧
    ∀ ph ∈ sP.issuerSpends, OpenSpendEntryOK cfg κ sP.ck pk sN ph

private theorem openSpendEntryOK_step_fnizk {cfg : VOLEACTConfig} {n κ : ℕ}
    {ck pk : List Bool} {sN sN' : NIZKState n}
    (hN : ∀ hVer stmt,
      sN.VerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ 0 hVer stmt →
      sN'.VerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ 0 hVer stmt)
    {sp : List IssuerSpendPhase} (hsp : ∀ ph ∈ sp, OpenSpendEntryOK cfg κ ck pk sN ph) :
    ∀ ph ∈ sp, OpenSpendEntryOK cfg κ ck pk sN' ph := fun ph hm =>
  match ph, hsp ph hm with
  | .verifying hVer _, ⟨hctx, hdeb, hok⟩ => ⟨hctx, hdeb, hN hVer _ hok⟩
  | .queued _, h | .pending _, h | .decided _, h => h

private theorem openSpendEntryOK_set_decided {cfg : VOLEACTConfig} {n κ : ℕ}
    {ck pk : List Bool} {sN : NIZKState n} {sp : List IssuerSpendPhase}
    (hsp : ∀ ph ∈ sp, OpenSpendEntryOK cfg κ ck pk sN ph) (sid : ℕ) (r : Option ℕ) :
    ∀ ph ∈ sp.set sid (.decided r), OpenSpendEntryOK cfg κ ck pk sN ph := fun _ hp =>
  (List.mem_or_eq_of_mem_set hp).elim (hsp _) (fun h => h ▸ trivial)

private theorem openSpendEntryOK_resolveSpent {cfg : VOLEACTConfig} {n κ : ℕ}
    {ck pk : List Bool} {sN : NIZKState n} {rec : SpentRecord} {an : AnonState n}
    {sp : List IssuerSpendPhase} (hsp : ∀ ph ∈ sp, OpenSpendEntryOK cfg κ ck pk sN ph) :
    ∀ ph ∈ (resolveSpentEntries cfg rec an sp).2, OpenSpendEntryOK cfg κ ck pk sN ph := by
  induction sp generalizing an with
  | nil => simp [resolveSpentEntries]
  | cons hd tl ih =>
    intro ph hm
    rcases List.mem_cons.mp (by simpa [resolveSpentEntries] using hm) with rfl | htl
    · have hhd := hsp hd List.mem_cons_self
      cases hd <;> grind [OpenSpendEntryOK, IssuerSpendPhase.openData?]
    · exact ih (fun p hp => hsp p (List.mem_cons_of_mem _ hp)) ph htl

private theorem openSpendEntryOK_resolveRejected {cfg : VOLEACTConfig} {n κ : ℕ}
    {ck pk : List Bool} {sN : NIZKState n} {rej : RejectedSpend} {an : AnonState n}
    {sp : List IssuerSpendPhase} (hsp : ∀ ph ∈ sp, OpenSpendEntryOK cfg κ ck pk sN ph) :
    ∀ ph ∈ (resolveRejectedEntries cfg rej an sp).2, OpenSpendEntryOK cfg κ ck pk sN ph := by
  induction sp generalizing an with
  | nil => simp [resolveRejectedEntries]
  | cons hd tl ih =>
    intro ph hm
    rcases List.mem_cons.mp (by simpa [resolveRejectedEntries] using hm) with rfl | htl
    · have hhd := hsp hd List.mem_cons_self
      cases hd <;> grind [OpenSpendEntryOK, IssuerSpendPhase.openData?]
    · exact ih (fun p hp => hsp p (List.mem_cons_of_mem _ hp)) ph htl

private theorem openSpendEntryOK_promoteQueued {cfg : VOLEACTConfig} {n κ : ℕ}
    {ck pk : List Bool} {sN : NIZKState n} {ctx nf : List Bool}
    {sp : List IssuerSpendPhase} (hsp : ∀ ph ∈ sp, OpenSpendEntryOK cfg κ ck pk sN ph) :
    ∀ ph ∈ promoteQueuedNullifier ctx nf sp, OpenSpendEntryOK cfg κ ck pk sN ph := by
  induction sp with
  | nil => simp [promoteQueuedNullifier]
  | cons hd tl ih =>
    intro ph hm
    cases hd <;> dsimp only [promoteQueuedNullifier] at hm <;> (try split_ifs at hm) <;>
      rcases List.mem_cons.mp hm with rfl | htl <;> first
      | exact hsp _ List.mem_cons_self
      | exact hsp (.queued _) List.mem_cons_self
      | exact hsp _ (List.mem_cons_of_mem _ ‹_›)
      | exact ih (fun p hp => hsp p (List.mem_cons_of_mem _ hp)) _ ‹_›

private abbrev fnizkRouter (cfg : VOLEACTConfig) (n κ : ℕ) (C : Finset (Fin (n + 1))) :=
  corruptRouter C ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
    cfg.proofBound).toProtocol κ C)

private noncomputable def fnizkPartyCloseOracle (cfg : VOLEACTConfig) (n κ : ℕ)
    (C : Finset (Fin (n + 1))) (q : Fin (n + 1) × NIZKInput) (t : NIZKState n) :
    PMF (Option NIZKOutput × NIZKState n) :=
  Machine.closeEval (((fnizkRouter cfg n κ C).handle (.inl q)).run t)

private theorem fnizkPartyCloseOracle_step {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} {q : Fin (n + 1) × NIZKInput} {t t' : NIZKState n}
    {a : Option NIZKOutput}
    (ht : (a, t') ∈ (fnizkPartyCloseOracle cfg n κ C q t).support)
    (hInv : t.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound) (hsec : t.secParam = κ) :
    t'.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound ∧ t'.secParam = κ ∧
      (∀ hVer stmt,
        t.VerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ 0 hVer stmt →
        t'.VerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ 0 hVer stmt) ∧
      (q.1 ∈ C ∧ a = none ∧ t' = t ∨
        q.1 ∉ C ∧ (a, t') = fnizkOnInput (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound
          cfg.witBound cfg.proofBound q.1 q.2 t) := by
  dsimp only [fnizkPartyCloseOracle] at ht
  by_cases hq : q.1 ∈ C
  · uc_norm [corruptRouter_handle_inl_of_mem C _ hq] at ht
    supp_cases ht
    exact ⟨hInv, hsec, fun _ _ h => h, Or.inl ⟨hq, rfl, rfl⟩⟩
  · uc_norm [corruptRouter_handle_inl_of_notMem C _ hq, fnizk, IdealFunctionality.toProtocol,
      StateT.run] at ht
    supp_cases ht
    have hfn : (a, t') = fnizkOnInput (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound
        cfg.witBound cfg.proofBound q.1 q.2 t := by assumption
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hfn
    exact ⟨hInv.onInput (stmtBound := cfg.stmtBound) (proofBound := cfg.proofBound) q.1 q.2,
      (fnizkOnInput_secParam _ _ _ _ q.1 q.2 t).trans hsec,
      fun _ _ h => h.onInput (stmtBound := cfg.stmtBound) (proofBound := cfg.proofBound) q.1 q.2,
      Or.inr ⟨hq, Prod.mk.eta.symm⟩⟩

private theorem runWith_fnizk_preserves {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} {α : Type}
    {prog : ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) α}
    {sN : NIZKState n} (hInvN : sN.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound)
    (hsecN : sN.secParam = κ) {res : α} {sN' : NIZKState n}
    (h : (res, sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C) prog sN).support) :
    res ∈ OracleComp.support prog ∧
      sN'.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound ∧ sN'.secParam = κ ∧
      ∀ hVer stmt,
        sN.VerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ 0 hVer stmt →
        sN'.VerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ 0 hVer stmt :=
  ⟨ProbOracleComp.mem_support_of_mem _ h,
    ProbOracleComp.runWith_invariant (fnizkPartyCloseOracle cfg n κ C)
      (fun t => t.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound ∧ t.secParam = κ ∧
        ∀ hVer stmt,
          sN.VerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ 0 hVer stmt →
          t.VerifyEntryOK (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound κ 0 hVer stmt)
      (fun _ _ ⟨hI, hs, hv⟩ _ _ ht =>
        have ⟨hI', hs', hV', _⟩ := fnizkPartyCloseOracle_step ht hI hs
        ⟨hI', hs', fun hV st hok => hV' hV st (hv hV st hok)⟩)
      prog sN ⟨hInvN, hsecN, fun _ _ h => h⟩ res sN' h⟩

private theorem voleACTInit_fullInv (cfg : VOLEACTConfig) (n κ : ℕ) (C : Finset (Fin (n + 1)))
    {sP : VOLEACTState n} (hsP : sP ∈ (ProbComp.eval (voleACTInit cfg n κ C)).support) :
    VOLEACTFullInv cfg κ C sP { secParam := κ } := by
  have hInv := VOLEACTState.Inv.init cfg n κ C hsP
  dsimp only [voleACTInit] at hsP
  by_cases hC : (0 : Fin (n + 1)) ∈ C <;> simp only [hC, ↓reduceIte] at hsP <;> supp_cases hsP
  · exact ⟨hInv, rfl, rfl, NIZKState.inv_init _ _ κ, rfl, fun h0 => absurd hC h0⟩
  · exact ⟨hInv, rfl, rfl, NIZKState.inv_init _ _ κ, rfl,
      fun _ => ⟨_, rfl, fun _ hm => absurd hm (by simp)⟩⟩

private theorem fnizk_zero_query_step {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} {sN sN' : NIZKState n}
    (hN : sN.Inv (actNIZKRel cfg.toVOLEACTRelConfig) cfg.witBound)
    (hsecN : sN.secParam = κ) (nq : NIZKInput) {α : Type}
    {k : Option NIZKOutput → α} {r : α}
    (hr : (r, sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) (0, nq) >>=
        fun out => pure (k out)) sN).support) :
    ((0 : Fin (n + 1)) ∈ C ∧ r = k none ∧ sN' = sN) ∨
      ((0 : Fin (n + 1)) ∉ C ∧ ∃ out, r = k out ∧
        (out, sN') = fnizkOnInput (actNIZKRel cfg.toVOLEACTRelConfig)
          cfg.stmtBound cfg.witBound cfg.proofBound 0 nq sN) := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure] at hr
  supp_cases hr with ⟨⟨out, stN1⟩, hout, hfin, rfl⟩
  obtain ⟨_, _, _, hbranch⟩ := fnizkPartyCloseOracle_step hout hN hsecN
  rcases hbranch with ⟨hmem, rfl, rfl⟩ | ⟨hnot, hfn⟩
  · exact Or.inl ⟨hmem, hfin, rfl⟩
  · exact Or.inr ⟨hnot, out, hfin, hfn⟩

private structure IssuerInputFieldEq (cfg : VOLEACTConfig) {n : ℕ} (κ : ℕ)
    (C : Finset (Fin (n + 1))) (ck : List Bool) (sN : NIZKState n)
    (sP' : VOLEACTState n) : Prop where
  secParam : sP'.secParam = κ
  corrupt : sP'.corrupt = C
  ck_eq : sP'.ck = ck
  spends : (0 : Fin (n + 1)) ∉ C → ∃ pk, sP'.issuerPK = some pk ∧
    ∀ ph ∈ sP'.issuerSpends, OpenSpendEntryOK cfg κ ck pk sN ph

private theorem voleACTOnInput_issuer_fields {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} {sN : NIZKState n}
    (x : ACTInput) {sP : VOLEACTState n} (hsec : sP.secParam = κ) (hcor : sP.corrupt = C)
    (hsp : (0 : Fin (n + 1)) ∉ C → ∃ pk, sP.issuerPK = some pk ∧
      ∀ ph ∈ sP.issuerSpends, OpenSpendEntryOK cfg κ sP.ck pk sN ph)
    {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg 0 x).run sP)) :
    IssuerInputFieldEq cfg κ C sP.ck sN y.2 := by
  have same {r : Option (ACTOutput n)}
      (h : y ∈ OracleComp.support ((pure (r, sP) :
        ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) _))) :
      IssuerInputFieldEq cfg κ C sP.ck sN y.2 := by
    supp_cases h
    exact ⟨hsec, hcor, rfl, hsp⟩
  cases x <;> dsimp only [voleACTOnInput, StateT.run] at hy <;> simp only [↓reduceIte] at hy
  all_goals try exact same hy
  · repeat' (first | exact same hy | split at hy)
    all_goals supp_cases hy
    all_goals exact ⟨hsec, hcor, rfl, hsp⟩
  · rename_i sid refund?
    repeat' (first | exact same hy | split at hy)
    · supp_cases hy
      exact ⟨hsec, hcor, rfl, fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0
        ⟨pk, hpk, openSpendEntryOK_set_decided hok sid _⟩⟩
    · supp_cases hy
      exact ⟨hsec, hcor, rfl, fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0
        ⟨pk, hpk, openSpendEntryOK_promoteQueued
          (openSpendEntryOK_resolveRejected (openSpendEntryOK_set_decided hok sid none))⟩⟩
    · supp_cases hy
      exact ⟨hsec, hcor, rfl, fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0
        ⟨pk, hpk, openSpendEntryOK_promoteQueued
          (openSpendEntryOK_resolveRejected (openSpendEntryOK_set_decided hok sid none))⟩⟩
    · supp_cases hy
      split_ifs
      · exact ⟨hsec, hcor, rfl, fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0
          ⟨pk, hpk, openSpendEntryOK_resolveSpent (openSpendEntryOK_set_decided hok sid _)⟩⟩
      · exact ⟨hsec, hcor, rfl, hsp⟩

private structure ClientInputFieldEq {n : ℕ} (sP sP' : VOLEACTState n) : Prop where
  secParam : sP'.secParam = sP.secParam
  corrupt : sP'.corrupt = sP.corrupt
  ck_eq : sP'.ck = sP.ck
  issuerPK : sP'.issuerPK = sP.issuerPK
  issuerIssues : sP'.issuerIssues = sP.issuerIssues
  issuerSpends : sP'.issuerSpends = sP.issuerSpends

private theorem voleACTOnInput_client_fields {cfg : VOLEACTConfig} {n : ℕ} {i : Fin (n + 1)}
    (hi : i ≠ 0) (x : ACTInput) {sP : VOLEACTState n}
    {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg i x).run sP)) :
    ClientInputFieldEq sP y.2 := by
  have same {r : Option (ACTOutput n)}
      (h : y ∈ OracleComp.support ((pure (r, sP) :
        ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) _))) :
      ClientInputFieldEq sP y.2 := by
    supp_cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases x <;> dsimp only [voleACTOnInput, StateT.run] at hy <;> simp only [hi, ↓reduceIte] at hy
  all_goals repeat' (first | exact same hy | split at hy)
  all_goals supp_cases hy
  all_goals repeat' (first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | split)

private theorem voleACTOnInput_preserves_fullInv {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} (i : Fin (n + 1)) (x : ACTInput)
    {sP : VOLEACTState n} {sN : NIZKState n} (hfull : VOLEACTFullInv cfg κ C sP sN)
    {r : Option (ACTOutput n) × VOLEACTState n} {sN' : NIZKState n}
    (hr : (r, sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
      ((voleACTOnInput cfg i x).run sP) sN).support) :
    VOLEACTFullInv cfg κ C r.2 sN' := by
  rcases hfull with ⟨hP, hsecP, hcor, hN, hsecN, hsp⟩
  obtain ⟨hsup, hN', hsecN', hV⟩ := runWith_fnizk_preserves hN hsecN hr
  have hP' := voleACTOnInput_preserves_inv cfg i x hP hsup
  by_cases hi : i = 0
  · subst hi
    have hf := voleACTOnInput_issuer_fields x hsecP hcor hsp hsup
    exact ⟨hP', hf.secParam, hf.corrupt, hN', hsecN', fun h0 => let ⟨pk, hpk, hok⟩ := hf.spends h0
      ⟨pk, hpk, fun ph hm => hf.ck_eq ▸ openSpendEntryOK_step_fnizk hV hok ph hm⟩⟩
  · have hf := voleACTOnInput_client_fields hi x hsup
    refine ⟨hP', hf.secParam.trans hsecP, hf.corrupt.trans hcor, hN', hsecN', fun h0 => ?_⟩
    obtain ⟨pk, hpk, hok⟩ := hsp h0
    exact ⟨pk, hf.issuerPK.trans hpk, fun ph hm =>
      hf.ck_eq ▸ openSpendEntryOK_step_fnizk hV hok ph (hf.issuerSpends ▸ hm)⟩

private structure NonSpendNetFieldEq {n : ℕ} (sP sP' : VOLEACTState n) : Prop where
  secParam : sP'.secParam = sP.secParam
  corrupt : sP'.corrupt = sP.corrupt
  ck_eq : sP'.ck = sP.ck
  issuerSpends : sP'.issuerSpends = sP.issuerSpends
  issuerPK : (0 : Fin (n + 1)) ∉ sP.corrupt → sP'.issuerPK = sP.issuerPK

private theorem settleClientIssue_fields {cfg : VOLEACTConfig} {n : ℕ} {sP : VOLEACTState n}
    {reqId : ℕ} {cl : Fin (n + 1)} {ctx : List Bool} {amt : ℕ} {nf o c : List Bool}
    {sg : Option (List Bool)} :
    NonSpendNetFieldEq sP (settleClientIssue cfg sP reqId cl ctx amt nf o c sg) := by
  dsimp only [settleClientIssue]
  cases hpk : sP.issuerPK <;> cases sg <;> dsimp only <;> (try split_ifs) <;>
    exact ⟨rfl, rfl, rfl, rfl, fun _ => hpk.symm⟩

private theorem settleClientSpend_fields {cfg : VOLEACTConfig} {n : ℕ} {sP : VOLEACTState n}
    {an' : AnonState n} {sid : ℕ} {cl : Fin (n + 1)} {nid : ℕ} {ctx newNf : List Bool}
    {newC : ℕ} {newO newCom : List Bool} {rep? : Option (ℕ × List Bool)} :
    NonSpendNetFieldEq sP (settleClientSpend cfg { sP with anon := an' } sid cl nid ctx
      newNf newC newO newCom rep?) := by
  dsimp only [settleClientSpend]
  cases hpk : sP.issuerPK <;> cases rep? <;>
    cases findVOLEACTNoteIdx (sP.wallets cl) nid ctx <;> dsimp only <;> (try split_ifs) <;>
    exact ⟨rfl, rfl, rfl, rfl, fun _ => hpk.symm⟩

private theorem NonSpendNetFieldEq.of_pure {n : ℕ} {sP st : VOLEACTState n}
    (hst : NonSpendNetFieldEq sP st) {r : ACTNetR n} {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((pure (r, st) :
      ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) _))) :
    NonSpendNetFieldEq sP y.2 := by
  supp_cases hy
  exact hst

private theorem NonSpendNetFieldEq.of_query_pure {n : ℕ} {sP : VOLEACTState n}
    {q : Fin (n + 1) × NIZKInput} {f : Option NIZKOutput → ACTNetR n × VOLEACTState n}
    (hf : ∀ o, NonSpendNetFieldEq sP (f o).2) {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support
      ((ProbOracleComp.query q : ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) _) >>=
        fun o => pure (f o))) :
    NonSpendNetFieldEq sP y.2 := by
  supp_cases hy
  exact hf _

private theorem voleACTOnNet_other_preserves_fields {cfg : VOLEACTConfig} {n : ℕ}
    (q : ACTNetQ n) (hq1 : q ≠ .issuerPollSpend)
    (hq2 : ∀ sid, q ≠ .issuerFinishVerifySpend sid)
    {sP : VOLEACTState n} {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg q).run sP)) :
    NonSpendNetFieldEq sP y.2 := by
  have hp : NonSpendNetFieldEq sP sP := ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have hs : ∀ {a ci ii cs sa wl sl}, NonSpendNetFieldEq sP
      { sP with
        anon := a, clientIssues := ci, issuerIssues := ii, clientSpends := cs,
        seenAnonHandles := sa, wallets := wl, spentLedger := sl } :=
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  cases q with
  | issuerPollSpend => exact (hq1 rfl).elim
  | issuerFinishVerifySpend sid => exact (hq2 sid rfl).elim
  | setCorruptPK =>
    supp_cases hy [voleACTOnNet, StateT.run]
    split_ifs with hg
    · exact ⟨rfl, rfl, rfl, rfl, fun h0 => absurd hg.1 h0⟩
    · exact hp
  | deliverIssueReply _ _ _ =>
    supp_cases hy [voleACTOnNet, StateT.run]
    repeat' (first | exact hp | exact settleClientIssue_fields | split)
  | clientFinishSpend _ =>
    supp_cases hy [voleACTOnNet, StateT.run]
    repeat' (first | exact hp | exact hs | exact settleClientSpend_fields | split)
  | getParams | readIssueReply _ | anon _ | clientSendIssue _ | deliverIssueReq _
      | corruptIssueReq _ _ _ _ _ | issuerFinishVerifyIssue _ | clientSendSpend _ =>
    dsimp only [voleACTOnNet, StateT.run] at hy
    repeat' (first
      | exact NonSpendNetFieldEq.of_pure hp hy
      | exact NonSpendNetFieldEq.of_pure hs hy
      | exact NonSpendNetFieldEq.of_query_pure (fun o => by
          repeat' (first | exact hp | exact hs | split)) hy
      | split at hy)

private theorem voleACTOnNet_preserves_fullInv {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} (qAct : ACTNetQ n)
    {sP : VOLEACTState n} {sN : NIZKState n} (hfull : VOLEACTFullInv cfg κ C sP sN)
    {rAct : ACTNetR n × VOLEACTState n} {sN' : NIZKState n}
    (hr : (rAct, sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
      ((voleACTOnNet cfg qAct).run sP) sN).support) :
    VOLEACTFullInv cfg κ C rAct.2 sN' := by
  rcases rAct with ⟨rOut, sP'⟩
  rcases hfull with ⟨hP, hsecP, hcor, hN, hsecN, hsp⟩
  obtain ⟨hsup, hN', hsecN', hV⟩ := runWith_fnizk_preserves hN hsecN hr
  have hP' := voleACTOnNet_preserves_inv cfg qAct hP hsup
  have hsame : (0 : Fin (n + 1)) ∉ C → ∃ pk, sP.issuerPK = some pk ∧
      ∀ ph ∈ sP.issuerSpends, OpenSpendEntryOK cfg κ sP.ck pk sN' ph :=
    fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0
      ⟨pk, hpk, openSpendEntryOK_step_fnizk hV hok⟩
  have hpure {r : ACTNetR n} {st : VOLEACTState n}
      (hp : ((rOut, sP'), sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
        (pure (r, st)) sN).support) (hsec : st.secParam = κ) (hc : st.corrupt = C)
      (hsp' : (0 : Fin (n + 1)) ∉ C → ∃ pk, st.issuerPK = some pk ∧
        ∀ ph ∈ st.issuerSpends, OpenSpendEntryOK cfg κ st.ck pk sN' ph) :
      VOLEACTFullInv cfg κ C sP' sN' := by
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hp
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Prod.mk.inj hp).1
    exact ⟨hP', hsec, hc, hN', hsecN', hsp'⟩
  by_cases hq1 : qAct = .issuerPollSpend
  · subst hq1
    dsimp only [voleACTOnNet, StateT.run] at hr
    by_cases h0 : (0 : Fin (n + 1)) ∉ sP.corrupt
    · obtain ⟨pk, hpk, hok⟩ := hsp (hcor ▸ h0)
      have hsame' : (0 : Fin (n + 1)) ∉ C → ∃ pk', some pk = some pk' ∧
          ∀ ph ∈ sP.issuerSpends, OpenSpendEntryOK cfg κ sP.ck pk' sN' ph :=
        fun _ => ⟨pk, rfl, openSpendEntryOK_step_fnizk hV hok⟩
      simp only [h0, not_false_eq_true, ↓reduceIte, hpk] at hr
      repeat' (first | exact hpure hr hsecP hcor hsame' | split at hr)
      rcases fnizk_zero_query_step hN hsecN _ hr with ⟨hc, _⟩ | ⟨_, _, hfin, hfn⟩
      · exact absurd hc (hcor ▸ h0)
      · dsimp only [fnizkOnInput] at hfn
        split_ifs at hfn with hlen
        all_goals rcases Prod.mk.inj hfn with ⟨rfl, rfl⟩
        all_goals rcases Prod.mk.inj hfin with ⟨_, rfl⟩
        · refine ⟨hP', hsecP, hcor, hN', hsecN', fun _ => ⟨pk, rfl, fun ph hm => ?_⟩⟩
          rcases List.mem_append.mp hm with hmem | hmem
          · exact openSpendEntryOK_step_fnizk hV hok ph hmem
          · rw [List.mem_singleton.mp hmem]
            rcases decide_eq_true_eq.mp ‹_› with ⟨_, hreq, hrep⟩
            exact ⟨hsecP ▸ hreq, hsecP ▸ hrep, _,
              NIZKState.partyVerifyEntries_append_self .., rfl⟩
        · exact ⟨hP', hsecP, hcor, hN', hsecN', hsame'⟩
    · simp only [h0, ↓reduceIte] at hr
      exact hpure hr hsecP hcor hsame
  · by_cases hq2 : ∀ sid, qAct ≠ .issuerFinishVerifySpend sid
    · have hf := voleACTOnNet_other_preserves_fields qAct hq1 hq2 hsup
      exact ⟨hP', hf.secParam.trans hsecP, hf.corrupt.trans hcor, hN', hsecN', fun h0 =>
        let ⟨pk, hpk, hok⟩ := hsp h0
        ⟨pk, (hf.issuerPK (hcor ▸ h0)).trans hpk, fun ph hm =>
          hf.ck_eq ▸ openSpendEntryOK_step_fnizk hV hok ph (hf.issuerSpends ▸ hm)⟩⟩
    · obtain ⟨sid, rfl⟩ := not_forall_not.mp hq2
      dsimp only [voleACTOnNet, StateT.run] at hr
      cases hget : sP.issuerSpends[sid]? <;> simp only [hget] at hr <;>
        try exact hpure hr hsecP hcor hsame
      cases ‹IssuerSpendPhase› <;> try exact hpure hr hsecP hcor hsame
      rename_i hVer d
      rcases fnizk_zero_query_step hN hsecN _ hr with ⟨h0', hfin, _⟩ | ⟨h0, _, hfin, hfn⟩
      · rcases Prod.mk.inj hfin with ⟨_, rfl⟩
        exact ⟨hP', hsecP, hcor, hN', hsecN', fun hc => absurd h0' hc⟩
      · obtain ⟨pk, hpk, hok⟩ := hsp h0
        have hok' := openSpendEntryOK_step_fnizk hV hok
        obtain ⟨hctx, hdeb, ev, hev, hevph⟩ := hok (.verifying hVer d) (List.mem_of_getElem? hget)
        simp only [fnizkOnInput, hev] at hfn
        cases hpe : ev.phase <;> simp only [hpe] at hfn <;> rcases Prod.mk.inj hfn with ⟨rfl, rfl⟩
        · rcases Prod.mk.inj hfin with ⟨_, rfl⟩
          exact ⟨hP', hsecP, hcor, hN', hsecN', fun _ => ⟨pk, hpk, hok'⟩⟩
        · rename_i b
          cases b <;> dsimp only at hfin
          · rcases Prod.mk.inj hfin with ⟨_, rfl⟩
            exact ⟨hP', hsecP, hcor, hN', hsecN',
              fun _ => ⟨pk, hpk, openSpendEntryOK_set_decided hok' sid none⟩⟩
          · cases hrec : sP.findSpentRecord d.ctx d.nf <;> simp only [hrec] at hfin
            · cases hrej : sP.isRejectedSpend d.ctx d.nf d.debit d.changeCom <;>
                simp only [hrej, Bool.false_eq_true, ↓reduceIte] at hfin <;>
                rcases Prod.mk.inj hfin with ⟨_, rfl⟩
              · refine ⟨hP', hsecP, hcor, hN', hsecN', fun _ => ⟨pk, hpk, fun ph' hm' => ?_⟩⟩
                rcases List.mem_or_eq_of_mem_set hm' with hm0 | rfl
                · exact hok' ph' hm0
                · split_ifs <;> exact ⟨hctx, hdeb, by simpa [hpe] using hevph⟩
              · exact ⟨hP', hsecP, hcor, hN', hsecN',
                  fun _ => ⟨pk, hpk, openSpendEntryOK_set_decided hok' sid none⟩⟩
            · rcases Prod.mk.inj hfin with ⟨_, rfl⟩
              exact ⟨hP', hsecP, hcor, hN', hsecN',
                fun _ => ⟨pk, hpk, openSpendEntryOK_set_decided hok' sid _⟩⟩

private theorem closeEval_voleACTProtocol_inl {cfg : VOLEACTConfig} {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (i : Fin (n + 1)) (x : ACTInput)
    (sP : VOLEACTState n) (sN : NIZKState n) (hsec : sP.secParam = κ) :
    Machine.closeEval (((voleACTProtocol cfg n κ C).handle (.inl (i, x))).run (sP, sN)) =
      (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
        ((voleACTOnInput cfg i x).run sP) sN).map
        fun ((r, sP'), sN') => (r, (sP', sN')) := by
  refine (Machine.closeEval_comp_handle (hybridWrap (voleACTHybrid cfg n κ C))
    (fnizkRouter cfg n κ C) (.inl (i, x)) sP sN).trans ?_
  uc_norm [hybridWrap_handle_inl (voleACTHybrid cfg n κ C) (i, x) sP]
  uc_norm [voleACTHybrid, StateT.run, hsec, ↓reduceIte]
  exact (congrArg (PMF.map _) (closeEval_runFrom_liftParty (fnizkRouter cfg n κ C) _ sN)).trans rfl

private theorem closeEval_voleACTProtocol_inr_inl {cfg : VOLEACTConfig} {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (qAct : ACTNetQ n)
    (sP : VOLEACTState n) (sN : NIZKState n) (hsec : sP.secParam = κ) :
    Machine.closeEval (((voleACTProtocol cfg n κ C).handle (.inr (.inl qAct))).run (sP, sN)) =
      (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
        ((voleACTOnNet cfg qAct).run sP) sN).map
        fun ((r, sP'), sN') => (.inl r, (sP', sN')) := by
  refine (Machine.closeEval_comp_handle (hybridWrap (voleACTHybrid cfg n κ C))
    (fnizkRouter cfg n κ C) (.inr (.inl qAct)) sP sN).trans ?_
  uc_norm [hybridWrap_handle_inr_inl (voleACTHybrid cfg n κ C) qAct sP]
  uc_norm [voleACTHybrid, StateT.run, hsec, ↓reduceIte]
  exact (congrArg (PMF.map _) (closeEval_runFrom_liftParty (fnizkRouter cfg n κ C) _ sN)).trans rfl

private theorem closeEval_voleACTProtocol_inr_inr {cfg : VOLEACTConfig} {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (subQ : RoutedNetQ (n + 1) NIZKInput NIZKBackQ)
    (sP : VOLEACTState n) (sN : NIZKState n) :
    Machine.closeEval (((voleACTProtocol cfg n κ C).handle (.inr (.inr subQ))).run (sP, sN)) =
      (Machine.closeEval (((fnizkRouter cfg n κ C).handle (.inr subQ)).run sN)).map
        fun (r, sN') => (.inr r, (sP, sN')) := by
  refine (Machine.closeEval_comp_handle (hybridWrap (voleACTHybrid cfg n κ C))
    (fnizkRouter cfg n κ C) (.inr (.inr subQ)) sP sN).trans ?_
  uc_norm [hybridWrap_handle_inr_inr (voleACTHybrid cfg n κ C) subQ sP]

private theorem voleACTProtocol_step_sub_preserves_fullInv {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} {subQ : RoutedNetQ (n + 1) NIZKInput NIZKBackQ}
    {sP : VOLEACTState n} {sN sN' : NIZKState n} (hs : VOLEACTFullInv cfg κ C sP sN)
    {outN : RoutedNetR NIZKOutput NIZKBackR}
    (hrun : (outN, sN') ∈ (Machine.closeEval
      (((fnizkRouter cfg n κ C).handle (.inr subQ)).run sN)).support) :
    VOLEACTFullInv cfg κ C sP sN' := by
  rcases hs with ⟨hP, hsecP, hcor, hN, hsecN, hsp⟩
  rcases subQ with ⟨j, xN⟩ | bq
  · by_cases hj : j ∈ C
    · uc_norm [corruptRouter_handle_inr_inl_of_mem C _ hj] at hrun
      uc_norm [fnizk, IdealFunctionality.toProtocol, StateT.run] at hrun
      supp_cases hrun
      exact ⟨hP, hsecP, hcor, hN.onInput (stmtBound := cfg.stmtBound)
        (proofBound := cfg.proofBound) j xN,
        (fnizkOnInput_secParam _ _ _ _ j xN _).trans hsecN,
        fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0
          ⟨pk, hpk, openSpendEntryOK_step_fnizk
            (fun _ _ h => h.onInput (stmtBound := cfg.stmtBound) (proofBound := cfg.proofBound)
              j xN) hok⟩⟩
    · uc_norm [corruptRouter_handle_inr_inl_of_notMem C _ hj] at hrun
      supp_cases hrun
      exact ⟨hP, hsecP, hcor, hN, hsecN, hsp⟩
  · uc_norm [corruptRouter_handle_inr_inr] at hrun
    uc_norm [fnizk, IdealFunctionality.toProtocol, StateT.run] at hrun
    supp_cases hrun
    exact ⟨hP, hsecP, hcor, hN.onBackdoor (proofBound := cfg.proofBound) bq,
      (fnizkOnBackdoor_secParam _ _ _ bq _).trans hsecN,
      fun h0 => let ⟨pk, hpk, hok⟩ := hsp h0
        ⟨pk, hpk, openSpendEntryOK_step_fnizk
          (fun _ _ h => h.onBackdoor (proofBound := cfg.proofBound) hN hsecN bq) hok⟩⟩

/-- Combined protocol-step preservation of `VOLEACTFullInv cfg κ C` across party, network, and
`fnizk` subroutine activations. -/
theorem voleACTProtocol_step_preserves_fullInv {cfg : VOLEACTConfig} {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (q₀ : (Fin (n + 1) × ACTInput) ⊕ ACTFullNetQ n)
    (sP : VOLEACTState n) (sN : NIZKState n) (hs : VOLEACTFullInv cfg κ C sP sN)
    (out : protocolSpec (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) q₀)
    (sP' : VOLEACTState n) (sN' : NIZKState n)
    (hr : (out, (sP', sN')) ∈ (Machine.closeEval
      (((voleACTProtocol cfg n κ C).handle q₀).run (sP, sN))).support) :
    VOLEACTFullInv cfg κ C sP' sN' := by
  rcases q₀ with ⟨i, x⟩ | qAct | subQ
  · rw [closeEval_voleACTProtocol_inl C i x sP sN hs.secParam] at hr
    supp_cases hr
    exact voleACTOnInput_preserves_fullInv i x hs ‹_›
  · rw [closeEval_voleACTProtocol_inr_inl C qAct sP sN hs.secParam] at hr
    supp_cases hr
    exact voleACTOnNet_preserves_fullInv qAct hs ‹_›
  · rw [closeEval_voleACTProtocol_inr_inr C subQ sP sN] at hr
    supp_cases hr
    exact voleACTProtocol_step_sub_preserves_fullInv hs ‹_›

private theorem mem_support_voleACTProtocol_init {cfg : VOLEACTConfig} {n κ : ℕ}
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    {C : Finset (Fin (n + 1))} {st₀ : (execMachine (voleACTProtocol cfg n) A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (voleACTProtocol cfg n) A κ C).init.eval.support) :
    let (_, (sP, sN)) := st₀
    VOLEACTFullInv cfg κ C sP sN ∧
      sP.ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support ∧
      sP.issuerIssues = [] ∧ sN = ({ secParam := κ } : NIZKState n) := by
  rcases st₀ with ⟨adv₀, sP, sN⟩
  have hinitP := (mem_support_execMachine_init hst₀).2
  change (sP, sN) ∈ (ProbComp.eval ((pure { secParam := κ } : ProbComp (NIZKState n)) >>=
    fun sN => voleACTInit cfg n κ C >>= fun sP => pure (sP, sN))).support at hinitP
  supp_cases hinitP
  have hsP₀ : sP ∈ (ProbComp.eval (voleACTInit cfg n κ C)).support := by
    clear hst₀
    assumption
  have hinv := voleACTInit_fullInv cfg n κ C hsP₀
  dsimp only [voleACTInit] at hsP₀
  by_cases hC : (0 : Fin (n + 1)) ∈ C <;> simp only [hC, ↓reduceIte] at hsP₀ <;> supp_cases hsP₀
  · exact ⟨hinv, by assumption, rfl, rfl⟩
  · exact ⟨hinv, by assumption, rfl, rfl⟩

/-- **Full-execution state invariant for `voleACTProtocol cfg n`:** starting from `init` under any
adversary `A`, corruption set `C`, and UC program `prog`, every reachable
`(VOLEACTState, NIZKState)` pair satisfies `VOLEACTFullInv cfg κ C`. -/
theorem mem_support_execMachine_voleACTProtocol_inv (cfg : VOLEACTConfig) {n κ : ℕ}
    {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (voleACTProtocol cfg n) A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (voleACTProtocol cfg n) A κ C).init.eval.support)
    {a : α}
    (hx : (a, st₁) ∈
      (Machine.closeEval ((execMachine (voleACTProtocol cfg n) A κ C).runFrom prog st₀)).support) :
    let (_, (sP₁, sN₁)) := st₁
    VOLEACTFullInv cfg κ C sP₁ sN₁ :=
  execMachine_invariant_of_mem_support_runFrom (voleACTProtocol cfg n) A κ C
    (fun s₁ s₂ => VOLEACTFullInv cfg κ C s₁.1 s₁.2 → VOLEACTFullInv cfg κ C s₂.1 s₂.2)
    (fun _ h => h) (fun h1 h2 h => h2 (h1 h))
    (fun q₀ ⟨sP, sN⟩ ⟨out, sP', sN'⟩ hr hs =>
      voleACTProtocol_step_preserves_fullInv C q₀ sP sN hs out sP' sN' hr)
    prog st₀ hx (mem_support_voleACTProtocol_init A hst₀).1

private theorem exec_voleACT_queryParty_support {cfg : VOLEACTConfig} {n κ : ℕ}
    {AdvQ AdvR : Type}
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR}
    {C : Finset (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ∉ C) (x : ACTInput)
    {adv : (liftAdversary (A κ C)).State} {sP : VOLEACTState n} {sN : NIZKState n}
    (hsec : sP.secParam = κ) {out : Option (ACTOutput n)}
    {adv' : (liftAdversary (A κ C)).State} {sP' : VOLEACTState n} {sN' : NIZKState n}
    (hp : (out, (adv', (sP', sN'))) ∈ (Machine.closeEval
      (((execMachine (voleACTProtocol cfg n) A κ C).handle (.inl (i, x))).run
        (adv, (sP, sN)))).support) :
    ((out, sP'), sN') ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
      ((voleACTOnInput cfg i x).run sP) sN).support := by
  have hstep : (Machine.closeEval (((execMachine (voleACTProtocol cfg n) A κ C).handle
      (.inl (i, x))).run (adv, (sP, sN))) :
      PMF (Option (ACTOutput n) × ((liftAdversary (A κ C)).State ×
        (VOLEACTState n × NIZKState n)))) =
      (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
        ((voleACTOnInput cfg i x).run sP) sN).map
        fun ((r, sP₁), sN₁) => (r, (adv, (sP₁, sN₁))) := by
    have h1 := congrArg Machine.closeEval
      (execMachine_handle_inl_of_notMem (voleACTProtocol cfg n) A κ C hi x (adv, (sP, sN)))
    refine h1.trans ?_
    rw [Machine.closeEval_map]
    exact (congrArg (PMF.map _) (closeEval_voleACTProtocol_inl C i x sP sN hsec)).trans
      (PMF.map_comp _ _ _)
  have hp' : (out, (adv', (sP', sN'))) ∈ _ := hstep ▸ hp
  supp_cases hp'
  assumption

private theorem exec_voleACT_queryParty_pure {cfg : VOLEACTConfig} {n κ : ℕ}
    {AdvQ AdvR : Type}
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR}
    {C : Finset (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ∉ C) {x : ACTInput}
    {adv : (liftAdversary (A κ C)).State} {sP : VOLEACTState n} {sN : NIZKState n}
    (hsec : sP.secParam = κ) {r : Option (ACTOutput n) × VOLEACTState n}
    (hpure : (voleACTOnInput cfg i x).run sP = pure r) {out : Option (ACTOutput n)}
    {adv' : (liftAdversary (A κ C)).State} {sP' : VOLEACTState n} {sN' : NIZKState n}
    (hp : (out, (adv', (sP', sN'))) ∈ (Machine.closeEval
      (((execMachine (voleACTProtocol cfg n) A κ C).handle (.inl (i, x))).run
        (adv, (sP, sN)))).support) :
    out = r.1 ∧ sP' = r.2 := by
  have hw := exec_voleACT_queryParty_support hi x hsec hp
  rw [hpure, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hw
  exact Prod.mk.inj (Prod.mk.inj hw).1

private theorem execMachine_voleACT_map_eq_pure_false (cfg : VOLEACTConfig) {n κ : ℕ}
    {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) α)
    (f : α × (execMachine (voleACTProtocol cfg n) A κ C).State → Bool)
    (hcontra : ∀ st₀ r,
      st₀ ∈ (execMachine (voleACTProtocol cfg n) A κ C).init.eval.support →
      r ∈ (Machine.closeEval ((execMachine (voleACTProtocol cfg n) A κ C).runFrom
        prog st₀)).support → f r = false) :
    (Machine.closeProgram (ProbOracleComp.sample (execMachine (voleACTProtocol cfg n) A κ C).init
      >>= fun st₀ => f <$> (execMachine (voleACTProtocol cfg n) A κ C).runFrom prog st₀)).eval =
      PMF.pure false := by
  refine Probability.PMF.ext_bool (((PMF.apply_eq_zero_iff _ true).mpr fun hmem => ?_).trans
    (by simp))
  change true ∈ (Machine.closeEval (ProbOracleComp.sample (execMachine (voleACTProtocol cfg n)
    A κ C).init >>= fun st₀ =>
    f <$> (execMachine (voleACTProtocol cfg n) A κ C).runFrom prog st₀)).support at hmem
  uc_norm at hmem
  supp_cases hmem with ⟨st₀, hst₀, r, hrun, hb⟩
  simp [hcontra st₀ r hst₀ hrun] at hb

private theorem execMachine_voleACT_run_eq_pure_false (cfg : VOLEACTConfig) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) Bool)
    (hcontra : ∀ st₀ stFin,
      st₀ ∈ (execMachine (voleACTProtocol cfg n) A κ C).init.eval.support →
      (true, stFin) ∈ (Machine.closeEval ((execMachine (voleACTProtocol cfg n) A κ C).runFrom
        prog st₀)).support → False) :
    ((execMachine (voleACTProtocol cfg n) A κ C).run prog).eval = PMF.pure false :=
  execMachine_voleACT_map_eq_pure_false cfg A C prog Prod.fst fun st₀ ⟨b, st⟩ h₀ h => by
    cases b
    · rfl
    · exact (hcontra st₀ st h₀ h).elim

/-- Authorization of an issuer `.pollPendingSpend` answer `out` in protocol state `sP`: a
`.pendingSpend sid ctx debit` answer must come from the issuer spend entry
`sP.issuerSpends[sid]? = some (.pending d)` with `(d.ctx, d.debit) = (ctx, debit)`, satisfy the
`(ctxBound, maxCredit)` bounds, and admit a `witBound`-bounded `actNIZKRel` witness for the
`(V4)` statement built from the session commitment key `sP.ck`, the honest issuer key
`sP.issuerPK = some pk`, and the entry's nullifier `d.nf` and change commitment `d.changeCom`.
Every other answer is authorized. -/
@[expose] def VOLEACTSpendAuthorized (cfg : VOLEACTConfig) {n : ℕ} (κ : ℕ)
    (sP : VOLEACTState n) : Option (ACTOutput n) → Prop
  | some (.pendingSpend sid ctx debit) => ∃ pk d, sP.issuerPK = some pk ∧
      sP.issuerSpends[sid]? = some (.pending d) ∧ d.ctx = ctx ∧ d.debit = debit ∧
      ctx.length ≤ cfg.ctxBound κ ∧ debit < cfg.maxCredit κ ∧ ∃ w, w.length ≤ cfg.witBound κ ∧
        actNIZKRel cfg.toVOLEACTRelConfig κ
          (encActNIZKStmt (sP.ck, .spend ⟨pk, ctx, d.nf, debit, d.changeCom⟩)) w = true
  | _ => True

/-- With an honest issuer (`0 ∉ C`), every state satisfying `VOLEACTFullInv` answers
`.pollPendingSpend` with a `VOLEACTSpendAuthorized` output. -/
theorem VOLEACTFullInv.nextPendingSpend_authorized {cfg : VOLEACTConfig} {n κ : ℕ}
    {C : Finset (Fin (n + 1))} {sP : VOLEACTState n} {sN : NIZKState n}
    (hfull : VOLEACTFullInv cfg κ C sP sN) (h0 : (0 : Fin (n + 1)) ∉ C) :
    VOLEACTSpendAuthorized cfg κ sP sP.nextPendingSpend := by
  obtain ⟨pk, hpk, hsp⟩ := hfull.spends h0
  cases hnp : sP.nextPendingSpend with
  | none => trivial
  | some o =>
    cases o with
    | pendingSpend sid ctx debit =>
      dsimp only [VOLEACTState.nextPendingSpend] at hnp
      obtain ⟨l₁, ⟨ph, idx⟩, l₂, hEq, hm', _⟩ := List.findSome?_eq_some_iff.mp hnp
      have hm : (ph, idx) ∈ sP.issuerSpends.zipIdx := by
        rw [hEq]
        simp
      cases ph with
      | verifying _ _ | queued _ | decided _ => cases hm'
      | pending d =>
        simp only [Option.some.injEq, ACTOutput.pendingSpend.injEq] at hm'
        obtain ⟨rfl, rfl, rfl⟩ := hm'
        have hd := hsp (.pending d) (List.fst_mem_of_mem_zipIdx hm)
        exact ⟨pk, d, hpk, List.mem_zipIdx_iff_getElem?.mp hm, rfl, rfl, hd⟩
    | _ => trivial

/-- Concrete `(V4)` spend-authorization soundness experiment for `voleACTProtocol cfg n`: the
environment `env` runs arbitrarily against `A`, then issuer `0` polls `.pollPendingSpend`; the
experiment succeeds (`true`) iff the answer is not `VOLEACTSpendAuthorized` in the final protocol
state, i.e. it is not backed by the actual issuer spend entry, session key `sP.ck`, honest issuer
key, bounds, and `actNIZKRel` witness. When `0 ∈ C`, `corruptRouter` answers the poll with `none`,
so the experiment returns `false`. -/
@[expose] noncomputable def voleACTSpendAuthGame (cfg : VOLEACTConfig) (n : ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (env : ℕ → List Bool → ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) Unit)
    (κ : ℕ) : Game :=
  letI := Classical.propDecidable
  let M := execMachine (voleACTProtocol cfg n) A κ C
  (Machine.closeProgram (ProbOracleComp.sample M.init >>= fun st₀ =>
    (fun r : Option (ACTOutput n) × M.State => match r with
      | (out, _, sP, _) => decide (¬ VOLEACTSpendAuthorized cfg κ sP out))
      <$> M.runFrom (env κ z >>= fun _ => queryParty (0 : Fin (n + 1)) .pollPendingSpend) st₀)).eval

/-- **Unconditional `0`-error `(V4)` spend-authorization soundness (`Game.SuccWithin`):** over
arbitrary adversaries `A`, corruption sets `C`, resource predicates `Within`, and UC environments,
every `.pendingSpend` answer of issuer `0` is `VOLEACTSpendAuthorized` in the final state: it comes
from the actual pending issuer spend entry, satisfies the `(ctxBound, maxCredit)` bounds, and admits
a `witBound`-bounded `(V4)` `actNIZKRel` witness for the session key and honest issuer key (hence a
certified `Conservation.wordTag` opening via `actNIZKRel_spend_iff`). -/
theorem voleACT_spendAuthSoundness_succWithin (cfg : VOLEACTConfig) (n : ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) Unit) →
      Prop) :
    Game.SuccWithin (voleACTSpendAuthGame cfg n A C z) Within (fun _ _ => 0) := by
  intro κ _ env _
  have heq : voleACTSpendAuthGame cfg n A C z env κ = PMF.pure false := by
    refine execMachine_voleACT_map_eq_pure_false cfg A C _ _
      fun st₀ ⟨out, adv₂, sP₂, sN₂⟩ hst₀ hrun => ?_
    uc_norm at hrun
    supp_cases hrun with ⟨⟨_, st₁⟩, h1, hpoll⟩
    rcases st₁ with ⟨adv₁, sP₁, sN₁⟩
    let s1P : VOLEACTState n := sP₁
    have hfull := mem_support_execMachine_voleACTProtocol_inv cfg A C (env κ z) hst₀ h1
    by_cases h0 : (0 : Fin (n + 1)) ∈ C
    · have hmem : Machine.closeEval (((execMachine (voleACTProtocol cfg n) A κ C).handle
          (.inl (0, .pollPendingSpend))).run (adv₁, (sP₁, sN₁))) =
          PMF.pure (none, (adv₁, (sP₁, sN₁))) :=
        (congrArg (fun f => Machine.closeEval (f.run (adv₁, (sP₁, sN₁))))
          (execMachine_handle_inl_of_mem (voleACTProtocol cfg n) A κ C h0 .pollPendingSpend)).trans
          (Machine.closeEval_pure _)
      have hpoll' : (out, (adv₂, (sP₂, sN₂))) ∈ _ := hmem ▸ hpoll
      supp_cases hpoll'
      simp [VOLEACTSpendAuthorized]
    · obtain ⟨hout, hst⟩ := exec_voleACT_queryParty_pure h0 hfull.secParam
        (r := (s1P.nextPendingSpend, s1P)) rfl hpoll
      dsimp only at hst
      subst hst
      simpa [hout] using hfull.nextPendingSpend_authorized h0
  simp [Game.succProbability, heq]

/-! ### Concrete immediate spend-view anonymity (`Game.IndistinguishableWithin`) on `fact` -/

/-- Query predicate restricting an adversary/environment suffix after two honest `spendReq`
submissions to issuer `pollPendingSpend`, issuer `spendRefund`, and backdoor `.poll`. -/
@[expose] def FactPollSpendOnly {n : ℕ} :
    ((Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput ACTBackQ) → Prop
  | .inl (0, .pollPendingSpend) => True
  | .inl (0, .spendRefund _ _) => True
  | .inr (.inr .poll) => True
  | _ => False

/-- One-step reduction for an honest party-port query to `fact` inside `execMachine.runFrom`. -/
theorem runFrom_fact_queryParty_bind (maxCredit ctxBound : ℕ → ℕ) {n κ : ℕ} {AdvQ AdvR α : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    {C : Finset (Fin (n + 1))} {a : Fin (n + 1)} (ha : a ∉ C) (x : ACTInput)
    (sS : (S κ C).State) (sF : ACTState n)
    (cont : Option (ACTOutput n) →
      ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) α) :
    (execMachine (fact n maxCredit ctxBound).toProtocol S κ C).runFrom
        (do let out ← queryParty a x; cont out) (sS, sF) =
      (execMachine (fact n maxCredit ctxBound).toProtocol S κ C).runFrom
        (cont (factOnInput maxCredit ctxBound a x sF).1)
        (sS, (factOnInput maxCredit ctxBound a x sF).2) := by
  have h1 := execMachine_handle_inl_of_notMem (fact n maxCredit ctxBound).toProtocol S κ C ha x
    (sS, sF)
  uc_norm [queryParty, h1]

/-- Two-client spend-order concrete game on `fact` from a state `s₀`: honest clients `i` and `j`
submit matched admissible spends `(nid₁, ctx, debit)` and `(nid₂, ctx, debit)` in order `(i, j)`
(`swapped = false`) or `(j, i)` (`swapped = true`), followed by an arbitrary `FactPollSpendOnly`
distinguishing suffix `prog κ z`. -/
@[expose] noncomputable def factSpendOrderGame (maxCredit ctxBound : ℕ → ℕ) {n : ℕ}
    (C : Finset (Fin (n + 1))) (s₀ : ACTState n) (i j : Fin (n + 1)) (nid₁ nid₂ : ℕ)
    (ctx : List Bool) (debit : ℕ) (swapped : Bool) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp
      (execSpec (n + 1) ACTInput (ACTOutput n)
        (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) Bool)
    (κ : ℕ) : Game :=
  let M := execMachine (fact n maxCredit ctxBound).toProtocol (dummyAdversary (n + 1) _ _) κ C
  (Machine.closeProgram (Prod.fst <$> M.runFrom (do
    if swapped then
      let _ ← queryParty j (.spendReq nid₂ ctx debit)
      let _ ← queryParty i (.spendReq nid₁ ctx debit)
    else
      let _ ← queryParty i (.spendReq nid₁ ctx debit)
      let _ ← queryParty j (.spendReq nid₂ ctx debit)
    prog κ z) (PUnit.unit, s₀))).eval

private def canAcceptSpendAt {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n)
    (cl : Fin (n + 1)) (nid : ℕ) (ctx : List Bool) (d : ℕ) : Bool :=
  match findACTNoteIdx s.notes nid (actOwnerOf s.corrupt cl) ctx with
  | some (old, _) => old.canSpend (maxCredit s.secParam) d
  | none => false

private def SpendSwapEntryRel {n : ℕ} (maxCredit : ℕ → ℕ) (nid₁ nid₂ : ℕ)
    (s₁ s₂ : ACTState n) (e₁ e₂ : Option (ACTSpendEntry n)) : Prop :=
  match e₁, e₂ with
  | some (ACTSpendEntry.mk (.pending u₁ c₁ d₁) cl₁),
    some (ACTSpendEntry.mk (.pending u₂ c₂ d₂) cl₂) =>
    c₁ = c₂ ∧ d₁ = d₂ ∧ u₂ = Equiv.swap nid₁ nid₂ u₁ ∧
    canAcceptSpendAt maxCredit s₁ cl₁ u₁ c₁ d₁ = canAcceptSpendAt maxCredit s₂ cl₂ u₂ c₂ d₂
  | some (ACTSpendEntry.mk (.decided r₁ c₁ d₁) _),
    some (ACTSpendEntry.mk (.decided r₂ c₂ d₂) _) =>
    r₁ = r₂ ∧ c₁ = c₂ ∧ d₁ = d₂
  | some (ACTSpendEntry.mk (.finalized _) _), some (ACTSpendEntry.mk (.finalized _) _) => True
  | none, none => True
  | _, _ => False

private def SpendSwapRel {n : ℕ} (maxCredit : ℕ → ℕ) (nid₁ nid₂ : ℕ)
    (s₁ s₂ : ACTState n) : Prop :=
  s₁.secParam = s₂.secParam ∧ s₁.corrupt = s₂.corrupt ∧
  s₁.issueReqs = s₂.issueReqs ∧ s₁.spendReqs.length = s₂.spendReqs.length ∧
  ∀ k : ℕ, SpendSwapEntryRel maxCredit nid₁ nid₂ s₁ s₂ s₁.spendReqs[k]? s₂.spendReqs[k]?

private theorem find?_zipIdx_set_of_false {α : Type*} (p : α → Bool) (l : List α)
    {idx m : ℕ} {old new : α} (hget : l[idx]? = some old)
    (hpOld : p old = false) (hpNew : p new = false) :
    ((l.set idx new).zipIdx m).find? (fun x => p x.1) =
      (l.zipIdx m).find? (fun x => p x.1) := by
  induction l generalizing idx m with
  | nil => simp at hget
  | cons a tl ih =>
    cases idx with
    | zero =>
      obtain rfl := Option.some.inj hget
      simp [List.zipIdx_cons, hpOld, hpNew]
    | succ k =>
      simp only [List.set_cons_succ, List.zipIdx_cons, List.find?_cons]
      cases p a <;> simp [ih hget]

private theorem findACTNoteIdx_set_undelivered_ne {n : ℕ} {notes : List (ACTNote n)}
    {idx u v : ℕ} {old new : ACTNote n} {own : Option (Fin (n + 1))} {ctx : List Bool}
    (hget : notes[idx]? = some old) (hoid : old.id = u) (hdel : new.delivered = false)
    (hne : v ≠ u) :
    findACTNoteIdx (notes.set idx new) v own ctx = findACTNoteIdx notes v own ctx :=
  find?_zipIdx_set_of_false
    (fun note : ACTNote n =>
      note.delivered && note.id == v && note.owner == own && note.ctx == ctx)
    notes hget (by simp [hoid, beq_false_of_ne (Ne.symm hne)]) (by simp [hdel])

private theorem spendSwapRel_views_eq {n : ℕ} {maxCredit : ℕ → ℕ} {nid₁ nid₂ : ℕ}
    {s₁ s₂ : ACTState n} (hR : SpendSwapRel maxCredit nid₁ nid₂ s₁ s₂) :
    s₁.openSpendViews = s₂.openSpendViews ∧ s₁.nextPendingSpend = s₂.nextPendingSpend := by
  let proj (e : ACTSpendEntry n) : Option (Option (Option ℕ) × List Bool × ℕ) :=
    match e.phase with
    | .pending _ c d => some (none, c, d)
    | .decided r? c d => some (some r?, c, d)
    | .finalized _ => none
  have hmap : s₁.spendReqs.map proj = s₂.spendReqs.map proj := List.ext_getElem? fun k => by
    simp only [List.getElem?_map]
    have hk := hR.2.2.2.2 k
    rcases h1 : s₁.spendReqs[k]? with _ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_⟩, _⟩ <;>
      rcases h2 : s₂.spendReqs[k]? with _ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_⟩, _⟩ <;>
      simp_all [proj, SpendSwapEntryRel]
  have hz := congrArg List.zipIdx hmap
  have hov (s : ACTState n) : s.openSpendViews =
      (s.spendReqs.map proj).zipIdx.filterMap fun p =>
        p.1.map fun ⟨dec, ctx, d⟩ => ⟨p.2, ctx, d, dec⟩ := by
    simp only [ACTState.openSpendViews, List.zipIdx_map, List.filterMap_map]
    exact congrArg (List.filterMap · s.spendReqs.zipIdx)
      (funext fun ⟨⟨ph, _⟩, _⟩ => by cases ph <;> rfl)
  have hnp (s : ACTState n) : s.nextPendingSpend =
      (s.spendReqs.map proj).zipIdx.findSome? fun p =>
        match p.1 with
        | some (none, ctx, d) => some (.pendingSpend p.2 ctx d)
        | _ => none := by
    simp only [ACTState.nextPendingSpend, List.zipIdx_map, List.findSome?_map]
    exact congrArg (List.findSome? · s.spendReqs.zipIdx)
      (funext fun ⟨⟨ph, _⟩, _⟩ => by cases ph <;> rfl)
  exact ⟨by rw [hov s₁, hov s₂, hz], by rw [hnp s₁, hnp s₂, hz]⟩

private theorem spendSwapRel_set_nonPending {n : ℕ} {maxCredit : ℕ → ℕ}
    {nid₁ nid₂ sid : ℕ} {s₁ s₂ : ACTState n} {e₁ e₂ : ACTSpendEntry n}
    (hR : SpendSwapRel maxCredit nid₁ nid₂ s₁ s₂)
    (hlt : sid < s₁.spendReqs.length)
    (hmatch : match e₁, e₂ with
      | ⟨.decided r₁ c₁ d₁, _⟩, ⟨.decided r₂ c₂ d₂, _⟩ => r₁ = r₂ ∧ c₁ = c₂ ∧ d₁ = d₂
      | ⟨.finalized _, _⟩, ⟨.finalized _, _⟩ => True
      | _, _ => False) :
    SpendSwapRel maxCredit nid₁ nid₂
      { s₁ with spendReqs := s₁.spendReqs.set sid e₁ }
      { s₂ with spendReqs := s₂.spendReqs.set sid e₂ } := by
  rcases hR with ⟨hsec, hcor, hiss, hlen, hAt⟩
  refine ⟨hsec, hcor, hiss, by simp [hlen], fun k => ?_⟩
  rcases eq_or_ne k sid with rfl | hne
  · rw [List.getElem?_set_self hlt, List.getElem?_set_self (hlen ▸ hlt)]
    dsimp only [SpendSwapEntryRel]
    rcases e₁ with ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_⟩, _⟩ <;>
      rcases e₂ with ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_⟩, _⟩ <;>
      first | exact hmatch | exact hmatch.elim
  · rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_ne (Ne.symm hne)]
    exact hAt k

private theorem spendSwapRel_resolve_at_ne {n : ℕ} (maxCredit : ℕ → ℕ)
    {nid₁ nid₂ u₁ idx₁ idx₂ : ℕ} {old₁ old₂ new₁ new₂ : ACTNote n}
    {s₁ s₂ : ACTState n} {e₁ e₂ : Option (ACTSpendEntry n)}
    (hg1 : s₁.notes[idx₁]? = some old₁) (hg2 : s₂.notes[idx₂]? = some old₂)
    (hi1 : old₁.id = u₁) (hi2 : old₂.id = Equiv.swap nid₁ nid₂ u₁)
    (hd1 : new₁.delivered = false) (hd2 : new₂.delivered = false)
    (hk : SpendSwapEntryRel maxCredit nid₁ nid₂ s₁ s₂ e₁ e₂) :
    let fn (u : ℕ) (e : ACTSpendEntry n) := match e.phase with
      | .pending nid _ _ => if nid == u then ⟨.finalized none, e.client⟩ else e
      | _ => e
    SpendSwapEntryRel maxCredit nid₁ nid₂
      { s₁ with notes := s₁.notes.set idx₁ new₁ } { s₂ with notes := s₂.notes.set idx₂ new₂ }
      (e₁.map (fn u₁)) (e₂.map (fn (Equiv.swap nid₁ nid₂ u₁))) := by
  rcases e₁ with _ | ⟨⟨v₁, cv, dv⟩ | ⟨_, _, _⟩ | ⟨_⟩, clv₁⟩ <;>
    rcases e₂ with _ | ⟨⟨v₂, cv', dv'⟩ | ⟨_, _, _⟩ | ⟨_⟩, clv₂⟩ <;>
    simp only [SpendSwapEntryRel, Option.map_none, Option.map_some] at hk ⊢ <;>
    try exact hk
  obtain ⟨rfl, rfl, rfl, hck⟩ := hk
  rw [show (Equiv.swap nid₁ nid₂ v₁ == Equiv.swap nid₁ nid₂ u₁) = (v₁ == u₁) by
    by_cases h : v₁ = u₁ <;> simp [h]]
  split_ifs with hvu
  · trivial
  · have hne1 : v₁ ≠ u₁ := fun heq => hvu (beq_iff_eq.2 heq)
    exact ⟨rfl, rfl, rfl, by
      simpa only [canAcceptSpendAt, findACTNoteIdx_set_undelivered_ne hg1 hi1 hd1 hne1,
        findACTNoteIdx_set_undelivered_ne hg2 hi2 hd2 ((Equiv.swap nid₁ nid₂).injective.ne hne1)]
        using hck⟩

private theorem spendSwapRel_acceptSpend {n : ℕ} (maxCredit : ℕ → ℕ)
    {nid₁ nid₂ sid u₁ d : ℕ} {c : List Bool} {cl₁ cl₂ : Fin (n + 1)} {r? : Option ℕ}
    {s₁ s₂ : ACTState n} (hR : SpendSwapRel maxCredit nid₁ nid₂ s₁ s₂)
    (h1 : s₁.spendReqs[sid]? = some ⟨.pending u₁ c d, cl₁⟩)
    (hcanEq : canAcceptSpendAt maxCredit s₁ cl₁ u₁ c d =
      canAcceptSpendAt maxCredit s₂ cl₂ (Equiv.swap nid₁ nid₂ u₁) c d) :
    SpendSwapRel maxCredit nid₁ nid₂
      (s₁.acceptSpend maxCredit sid cl₁ r? u₁ c d)
      (s₂.acceptSpend maxCredit sid cl₂ r? (Equiv.swap nid₁ nid₂ u₁) c d) := by
  have hlt₁ := (List.getElem?_eq_some_iff.1 h1).1
  cases r? with
  | none => exact spendSwapRel_set_nonPending hR hlt₁ ⟨rfl, rfl, rfl⟩
  | some r =>
    have hrej := spendSwapRel_set_nonPending (e₁ := ⟨.finalized none, cl₁⟩)
      (e₂ := ⟨.finalized none, cl₂⟩) hR hlt₁ trivial
    dsimp only [ACTState.acceptSpend]
    rcases hf1 : findACTNoteIdx s₁.notes u₁ (actOwnerOf s₁.corrupt cl₁) c with _ | ⟨old₁, idx₁⟩ <;>
    rcases hf2 : findACTNoteIdx s₂.notes (Equiv.swap nid₁ nid₂ u₁)
        (actOwnerOf s₂.corrupt cl₂) c with _ | ⟨old₂, idx₂⟩ <;>
      simp only [canAcceptSpendAt, hf1, hf2] at hcanEq
    · exact hrej
    · simpa only [← hcanEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hrej
    · simpa only [hcanEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hrej
    · dsimp only
      rw [show (old₁.canSpend (maxCredit s₁.secParam) d && decide (r < maxCredit s₁.secParam)) =
        (old₂.canSpend (maxCredit s₂.secParam) d && decide (r < maxCredit s₂.secParam)) by
          rw [hcanEq, hR.1]]
      split_ifs
      · obtain ⟨hg1, -, hi1, -, -⟩ := findACTNoteIdx_eq_some_spec hf1
        obtain ⟨hg2, -, hi2, -, -⟩ := findACTNoteIdx_eq_some_spec hf2
        refine ⟨hR.1, hR.2.1, hR.2.2.1, by simp [resolveConflictingSpends, hR.2.2.2.1], fun k => ?_⟩
        rcases eq_or_ne k sid with rfl | hne
        · dsimp only [SpendSwapEntryRel]
          rw [resolveConflictingSpends, resolveConflictingSpends, List.getElem?_map,
            List.getElem?_map, List.getElem?_set_self hlt₁,
            List.getElem?_set_self (hR.2.2.2.1 ▸ hlt₁)]
          exact ⟨rfl, rfl, rfl⟩
        · simp only [resolveConflictingSpends, List.getElem?_map,
            List.getElem?_set_ne (Ne.symm hne)]
          exact spendSwapRel_resolve_at_ne maxCredit hg1 hg2 hi1 hi2 rfl rfl (hR.2.2.2.2 k)
      · exact hrej

private theorem spendSwapRel_spendRefund {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {nid₁ nid₂ : ℕ} {s₁ s₂ : ACTState n} (hR : SpendSwapRel maxCredit nid₁ nid₂ s₁ s₂)
    (sid : ℕ) (r? : Option ℕ) :
    SpendSwapRel maxCredit nid₁ nid₂
      (factOnInput maxCredit ctxBound 0 (.spendRefund sid r?) s₁).2
      (factOnInput maxCredit ctxBound 0 (.spendRefund sid r?) s₂).2 := by
  have hAt := hR.2.2.2.2 sid
  rcases h1 : s₁.spendReqs[sid]? with _ | ⟨⟨u₁, c₁, d₁⟩ | ⟨_, _, _⟩ | ⟨_⟩, cl₁⟩ <;>
    rcases h2 : s₂.spendReqs[sid]? with _ | ⟨⟨u₂, c₂, d₂⟩ | ⟨_, _, _⟩ | ⟨_⟩, cl₂⟩ <;>
    simp only [SpendSwapEntryRel, h1, h2] at hAt <;> cases r? <;>
    simp only [factOnInput, ↓reduceIte, h1, h2, hR.1] <;>
    (try split_ifs) <;> try exact hR
  · obtain ⟨rfl, rfl, rfl, hcanEq⟩ := hAt
    exact spendSwapRel_acceptSpend maxCredit hR h1 hcanEq
  · obtain ⟨rfl, rfl, rfl, hcanEq⟩ := hAt
    exact spendSwapRel_acceptSpend maxCredit hR h1 hcanEq

private theorem fact_spendOrder_prog_eq (maxCredit ctxBound : ℕ → ℕ) {n κ : ℕ}
    (C : Finset (Fin (n + 1))) {nid₁ nid₂ : ℕ} (s₁₂ s₂₁ : ACTState n)
    (hrel0 : SpendSwapRel maxCredit nid₁ nid₂ s₁₂ s₂₁)
    (prog : ProbOracleComp
      (execSpec (n + 1) ACTInput (ACTOutput n)
        (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) Bool)
    (hq : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) FactPollSpendOnly) prog) :
    let M := execMachine (fact n maxCredit ctxBound).toProtocol (dummyAdversary (n + 1) _ _) κ C
    Prod.fst <$> M.runFrom prog (PUnit.unit, s₁₂) =
      Prod.fst <$> M.runFrom prog (PUnit.unit, s₂₁) := by
  dsimp only
  simp only [map_eq_pure_bind]
  refine Machine.runFrom_intertwine
    (execMachine (fact n maxCredit ctxBound).toProtocol (dummyAdversary (n + 1) _ _) κ C)
    (execMachine (fact n maxCredit ctxBound).toProtocol (dummyAdversary (n + 1) _ _) κ C)
    FactPollSpendOnly (fun p₁ p₂ => SpendSwapRel maxCredit nid₁ nid₂ p₁.2 p₂.2)
    prog hq (PUnit.unit, s₁₂) (PUnit.unit, s₂₁) hrel0 (fun p => pure p.1) (fun p => pure p.1)
    (fun _ _ _ _ => rfl) fun q p₁ p₂ k₁ k₂ hp hR hcont => ?_
  rcases q with ⟨k, x⟩ | ⟨⟨_, _⟩ | bq⟩
  · cases k using Fin.cases with
    | succ _ => cases hp
    | zero =>
      by_cases h0 : (0 : Fin (n + 1)) ∈ C
      · cases x <;> cases hp
        all_goals
          rw [execMachine_handle_inl_of_mem _ _ κ C h0]
          uc_norm
          exact hcont none _ _ hR
      · cases x <;> cases hp
        · rw [execMachine_handle_inl_of_notMem _ _ κ C h0,
            execMachine_handle_inl_of_notMem _ _ κ C h0]
          uc_norm [fact, IdealFunctionality.toProtocol, StateT.run, factOnInput]
          exact congrArg (fun o => k₁ (o, _)) (spendSwapRel_views_eq hR).2 |>.trans
            (hcont _ _ _ hR)
        · rw [execMachine_handle_inl_of_notMem _ _ κ C h0,
            execMachine_handle_inl_of_notMem _ _ κ C h0]
          uc_norm [fact, IdealFunctionality.toProtocol, StateT.run]
          have hfst (s : ACTState n) (sid : ℕ) (r? : Option ℕ) :
              (factOnInput maxCredit ctxBound 0 (.spendRefund sid r?) s).1 = none := by
            simp only [factOnInput, ↓reduceIte]
            split_ifs
            · rcases s.spendReqs[sid]? with _ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_⟩, _⟩ <;> rfl
            · rfl
          exact (congrArg (fun o => k₁ (o, _)) (hfst p₁.2 _ _)).trans
            ((hcont none _ _ (spendSwapRel_spendRefund maxCredit ctxBound hR _ _)).trans
              (congrArg (fun o => k₂ (o, _)) (hfst p₂.2 _ _)).symm)
  · cases hp
  · cases bq <;> cases hp
    rw [execMachine_handle_inr, execMachine_handle_inr]
    uc_norm [dummyAdversary, Machine.liftRight, Machine.id, liftNet, StateT.lift,
      MonadLift.monadLift, liftM, corruptRouter_handle_inr_inr,
      fact, IdealFunctionality.toProtocol, StateT.run]
    dsimp only [factOnBackdoor]
    have hsnap : ACTBackR.snapshot p₁.2.openIssueViews p₁.2.openSpendViews =
        ACTBackR.snapshot p₂.2.openIssueViews p₂.2.openSpendViews :=
      congrArg₂ ACTBackR.snapshot (by simp [ACTState.openIssueViews, hR.2.2.1])
        (spendSwapRel_views_eq hR).1
    exact (congrArg (fun r => k₁ (.inr r, _)) hsnap).trans (hcont _ _ _ hR)

private theorem factOnInput_spendReq_with (maxCredit ctxBound : ℕ → ℕ) {n : ℕ}
    (s : ACTState n) (a : Fin (n + 1)) (u : ℕ) (ctx : List Bool) (debit : ℕ) :
    ∃ e : Option (ACTSpendEntry n),
      (∀ x ∈ e, x = ⟨.pending u ctx debit, a⟩ ∧
        canAcceptSpendAt maxCredit s a u ctx debit = true) ∧
      ∀ sp, (factOnInput maxCredit ctxBound a (.spendReq u ctx debit)
        { s with spendReqs := sp }).2 = { s with spendReqs := sp ++ e.toList } := by
  by_cases ha : a = 0
  · exact ⟨none, by simp, fun sp => by simp [factOnInput, ha]⟩
  by_cases hctx : ctx.length ≤ ctxBound s.secParam
  swap
  · exact ⟨none, by simp, fun sp => by simp [factOnInput, ha, hctx]⟩
  cases hf : findACTNoteIdx s.notes u (actOwnerOf s.corrupt a) ctx with
  | none =>
    exact ⟨none, by simp, fun sp => by simp [factOnInput, ACTState.noteOf, ha, hctx, hf]⟩
  | some p =>
    rcases p with ⟨note, idx⟩
    by_cases hc : note.canSpend (maxCredit s.secParam) debit = true
    · exact ⟨some ⟨.pending u ctx debit, a⟩,
        by simp [canAcceptSpendAt, hf, hc],
        fun sp => by simp [factOnInput, ACTState.noteOf, ha, hctx, hf, hc]⟩
    · exact ⟨none, by simp, fun sp => by
        simp [factOnInput, ACTState.noteOf, ha, hctx, hf, hc]⟩

private theorem fact_spendReq_runFrom (maxCredit ctxBound : ℕ → ℕ) {n κ : ℕ}
    (C : Finset (Fin (n + 1))) (s : ACTState n) (a : Fin (n + 1)) (u : ℕ) (ctx : List Bool)
    (debit : ℕ) :
    ∃ e : Option (ACTSpendEntry n),
      (∀ x ∈ e, x = ⟨.pending u ctx debit, a⟩ ∧
        canAcceptSpendAt maxCredit s a u ctx debit = true) ∧
      ∀ (sp : List (ACTSpendEntry n)) {α : Type} (cont : ProbOracleComp
        (execSpec (n + 1) ACTInput (ACTOutput n)
          (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) α),
        (execMachine (fact n maxCredit ctxBound).toProtocol (dummyAdversary (n + 1) _ _) κ
          C).runFrom (do let _ ← queryParty a (.spendReq u ctx debit); cont)
            (PUnit.unit, { s with spendReqs := sp }) =
          (execMachine (fact n maxCredit ctxBound).toProtocol (dummyAdversary (n + 1) _ _) κ
            C).runFrom cont (PUnit.unit, { s with spendReqs := sp ++ e.toList }) := by
  by_cases haC : a ∈ C
  · refine ⟨none, by simp, fun sp α cont => ?_⟩
    simp only [Option.toList_none, List.append_nil]
    have h1 := execMachine_handle_inl_of_mem (fact n maxCredit ctxBound).toProtocol
      (dummyAdversary (n + 1) _ _) κ C haC (.spendReq u ctx debit)
    uc_norm [queryParty, h1]
  · obtain ⟨e, he, hstep⟩ := factOnInput_spendReq_with maxCredit ctxBound s a u ctx debit
    refine ⟨e, he, fun sp α cont => ?_⟩
    have h1 := runFrom_fact_queryParty_bind maxCredit ctxBound (κ := κ)
      (dummyAdversary (n + 1) _ _) haC (.spendReq u ctx debit) PUnit.unit
      { s with spendReqs := sp } (fun _ => cont)
    rw [hstep sp] at h1
    exact h1

/-- **Concrete `0`-error immediate spend-view anonymity (`fact`):** from any state `s₀` with no
pre-existing `.pending` spends targeting `nid₁` or `nid₂`, under any corruption set `C`, the two
submission orders of the spend requests `(i, nid₁, ctx, debit)` and `(j, nid₂, ctx, debit)` are
indistinguishable with error `0` by every `FactPollSpendOnly` distinguishing suffix (including
issuer `spendRefund` acceptance and backdoor `.poll`) and resource predicate `Within`. -/
theorem fact_spendOrderSwap_indistinguishableWithin (maxCredit ctxBound : ℕ → ℕ) {n : ℕ}
    (C : Finset (Fin (n + 1))) (s₀ : ACTState n) (i j : Fin (n + 1)) (nid₁ nid₂ : ℕ)
    (ctx : List Bool) (debit : ℕ) (z : List Bool) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → List Bool → ProbOracleComp
      (execSpec (n + 1) ACTInput (ACTOutput n)
        (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) Bool) →
      Prop)
    (honly : ∀ κ r prog, Within κ r prog →
      OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) FactPollSpendOnly) (prog κ z))
    (hfresh : ∀ e ∈ s₀.spendReqs, ∀ u c d, e.phase = .pending u c d → u ≠ nid₁ ∧ u ≠ nid₂) :
    Game.IndistinguishableWithin
      (factSpendOrderGame maxCredit ctxBound C s₀ i j nid₁ nid₂ ctx debit false z)
      (factSpendOrderGame maxCredit ctxBound C s₀ i j nid₁ nid₂ ctx debit true z)
      Within (fun _ _ => 0) := by
  intro κ r prog hw
  obtain ⟨e₁, he₁, h₁⟩ := fact_spendReq_runFrom maxCredit ctxBound (κ := κ) C s₀ i nid₁ ctx debit
  obtain ⟨e₂, he₂, h₂⟩ := fact_spendReq_runFrom maxCredit ctxBound (κ := κ) C s₀ j nid₂ ctx debit
  have heq : factSpendOrderGame maxCredit ctxBound C s₀ i j nid₁ nid₂ ctx debit false z prog κ =
      factSpendOrderGame maxCredit ctxBound C s₀ i j nid₁ nid₂ ctx debit true z prog κ := by
    dsimp only [factSpendOrderGame]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show s₀ = { s₀ with spendReqs := s₀.spendReqs } from rfl, h₁, h₂, h₂, h₁]
    rcases e₁ with _ | x₁ <;> rcases e₂ with _ | x₂
    · rfl
    · simp
    · simp
    · obtain ⟨rfl, hc₁⟩ := he₁ _ rfl
      obtain ⟨rfl, hc₂⟩ := he₂ _ rfl
      refine congrArg (fun p => (Machine.closeProgram p).eval)
        (fact_spendOrder_prog_eq maxCredit ctxBound C (nid₁ := nid₁) (nid₂ := nid₂) _ _ ?_
          (prog κ z) (honly κ r prog hw))
      refine ⟨rfl, rfl, rfl, by simp, fun k => ?_⟩
      dsimp only [SpendSwapEntryRel]
      by_cases hlt : k < s₀.spendReqs.length
      · simp only [List.append_assoc, List.getElem?_append_left hlt]
        rcases hk : s₀.spendReqs[k]? with _ | ⟨⟨u, c, d⟩ | ⟨_, _, _⟩ | ⟨_⟩, cl⟩
        · trivial
        · obtain ⟨hn1, hn2⟩ := hfresh _ (List.mem_of_getElem? hk) u c d rfl
          exact ⟨rfl, rfl, (Equiv.swap_apply_of_ne_of_ne hn1 hn2).symm, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
        · trivial
      · simp only [List.append_assoc, List.getElem?_append_right (Nat.le_of_not_lt hlt)]
        rcases hsub : k - s₀.spendReqs.length with _ | m
        · exact ⟨rfl, rfl, (Equiv.swap_apply_left nid₁ nid₂).symm, hc₁.trans hc₂.symm⟩
        · cases m with
          | zero => exact ⟨rfl, rfl, (Equiv.swap_apply_right nid₁ nid₂).symm, hc₂.trans hc₁.symm⟩
          | succ _ => trivial
  rw [heq, Game.advantage_self]

/-! ### Sharp UC realizability separations (`advantage = 1`, `¬ Game.IndistinguishableWithin`) -/

/-- Minimal `2`-query UC environment separating `voleACTProtocol` and `fact` on Difference #1 of
`Protocol.lean` (immediate vs. adversary-delivered issuer issuance visibility): client `client`
submits `.issueReq ctx amt` and issuer `0` immediately calls `.pollPendingIssue`, without calling
the adversary port (`ucWithinCalls _ 2`). -/
@[expose] def actImmediateIssueEnv (n : ℕ) {AdvQ AdvR : Type} (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) : Environment (n + 1) ACTInput (ACTOutput n) AdvQ AdvR :=
  fun _ _ => do
    let _ ← queryParty client (.issueReq ctx amt)
    let out ← queryParty (0 : Fin (n + 1)) .pollPendingIssue
    return out.isSome

/-- Exact `2`-call concrete budget certificate (`ucWithinCalls`) for `actImmediateIssueEnv`. -/
theorem actImmediateIssueEnv_withinCalls (n : ℕ) {AdvQ AdvR : Type} (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) (C : Finset (Fin (n + 1))) (z : List Bool) (κ : ℕ) :
    ucWithinCalls κ 2
      ⟨C, actImmediateIssueEnv n (AdvQ := AdvQ) (AdvR := AdvR) client ctx amt, z⟩ := by
  dsimp only [ucWithinCalls, actImmediateIssueEnv]
  refine ((OracleComp.IsCostBounded.query (spec := probOracleSpec _)
    (Sum.inr (Sum.inl (client, ACTInput.issueReq ctx amt)))).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := probOracleSpec _)
      (Sum.inr (Sum.inl (0, ACTInput.pollPendingIssue)))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)

/-- Minimal `1`-query UC environment separating `voleACTProtocol` and `fact` on Difference #5 of
`Protocol.lean` (word-length admission bounds): client `client` submits `.issueReq ctx amt` and
returns whether an issue handle was created (`ucWithinCalls _ 1`). -/
@[expose] def actIssueAckEnv (n : ℕ) {AdvQ AdvR : Type} (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) : Environment (n + 1) ACTInput (ACTOutput n) AdvQ AdvR :=
  fun _ _ => do
    let out ← queryParty client (.issueReq ctx amt)
    return out.isSome

/-- Exact `1`-call concrete budget certificate (`ucWithinCalls`) for `actIssueAckEnv`. -/
theorem actIssueAckEnv_withinCalls (n : ℕ) {AdvQ AdvR : Type} (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) (C : Finset (Fin (n + 1))) (z : List Bool) (κ : ℕ) :
    ucWithinCalls κ 1 ⟨C, actIssueAckEnv n (AdvQ := AdvQ) (AdvR := AdvR) client ctx amt, z⟩ := by
  dsimp only [ucWithinCalls, actIssueAckEnv]
  refine ((OracleComp.IsCostBounded.query (spec := probOracleSpec _)
    (Sum.inr (Sum.inl (client, ACTInput.issueReq ctx amt)))).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private theorem eval_exec_fact_partyOnly {maxCredit ctxBound : ℕ → ℕ} {n κ : ℕ}
    {AdvQ AdvR : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) Bool)
    (hrun : ∀ sS : (S κ C).State,
      Machine.closeEval (Prod.fst <$>
        (execMachine (fact n maxCredit ctxBound).toProtocol S κ C).runFrom prog
          (sS, ({ secParam := κ, corrupt := C } : ACTState n))) =
        PMF.pure true) :
    ((execMachine (fact n maxCredit ctxBound).toProtocol S κ C).run prog).eval = PMF.pure true := by
  let M := execMachine (fact n maxCredit ctxBound).toProtocol S κ C
  let sFact : ACTState n := { secParam := κ, corrupt := C }
  change Machine.closeEval (ProbOracleComp.sample M.init >>= fun st =>
    Prod.fst <$> M.runFrom prog st) = PMF.pure true
  rw [Machine.closeEval_bind, Machine.closeEval_sample]
  have hinit : M.init.eval = PMF.map (fun sS : (S κ C).State => ((sS, sFact) : M.State))
      (S κ C).init.eval := by
    dsimp only [M, execMachine, Machine.comp, liftAdversary, corruptRouter,
      IdealFunctionality.toProtocol, fact]
    uc_norm
  rw [hinit]
  uc_norm
  have hconst : (fun sS : (S κ C).State =>
      PMF.map Prod.fst (Machine.closeEval (M.runFrom prog (sS, sFact)))) = fun _ => PMF.pure true :=
    funext fun sS => by
      rw [← Machine.closeEval_map]
      exact hrun sS
  exact (congrArg (PMF.bind (S κ C).init.eval) hconst).trans (PMF.bind_const _ _)

private theorem eval_exec_fact_immediateIssue (maxCredit ctxBound : ℕ → ℕ) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (h0C : (0 : Fin (n + 1)) ∉ C)
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < maxCredit κ)
    (z : List Bool) :
    (exec (fact n maxCredit ctxBound).toProtocol S C
      (actImmediateIssueEnv n client ctx amt) κ z).eval = PMF.pure true :=
  eval_exec_fact_partyOnly S C (actImmediateIssueEnv n client ctx amt κ z) fun sS => by
    dsimp only [actImmediateIssueEnv]
    rw [runFrom_fact_queryParty_bind maxCredit ctxBound S hcC]
    simp only [factOnInput, hc0, ↓reduceIte, hctx, hamt₁, hamt₂, decide_true, List.nil_append]
    rw [runFrom_fact_queryParty_bind maxCredit ctxBound S h0C]
    simp only [factOnInput, ↓reduceIte, ACTState.nextPendingIssue]
    rfl

private theorem eval_exec_voleACT_immediateIssue (cfg : VOLEACTConfig) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (h0C : (0 : Fin (n + 1)) ∉ C)
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    (ctx : List Bool) (amt : ℕ) (z : List Bool) :
    (exec (voleACTProtocol cfg n) A C
      (actImmediateIssueEnv n client ctx amt) κ z).eval = PMF.pure false := by
  refine execMachine_voleACT_run_eq_pure_false cfg A C _ fun st₀ stFin hst₀ hrun => ?_
  rcases st₀ with ⟨adv₀, sP₀, sN₀⟩
  obtain ⟨hfull₀, _, hiss₀, _⟩ := mem_support_voleACTProtocol_init _ hst₀
  dsimp only [actImmediateIssueEnv] at hrun
  uc_norm at hrun
  supp_cases hrun with ⟨⟨_, st₁⟩, hq1, ⟨out2, st₂⟩, hp2, hfin⟩
  rcases st₁ with ⟨adv₁, sP₁, sN₁⟩
  rcases st₂ with ⟨adv₂, sP₂, sN₂⟩
  let s1P : VOLEACTState n := sP₁
  have hf := voleACTOnInput_client_fields hc0 (.issueReq ctx amt) (ProbOracleComp.mem_support_of_mem
    _ (exec_voleACT_queryParty_support hcC (.issueReq ctx amt) hfull₀.secParam hq1))
  have hiss1 : s1P.issuerIssues = [] := hf.issuerIssues.trans hiss₀
  have hout2 : out2 = none := by
    have h1 := (exec_voleACT_queryParty_pure h0C (hf.secParam.trans hfull₀.secParam)
      (r := (s1P.nextPendingIssue, s1P)) rfl hp2).1
    simpa [VOLEACTState.nextPendingIssue, hiss1] using h1
  rw [hout2] at hfin
  simp at hfin

/-- Exact UC distinguishing advantage `1` separating `voleACTProtocol cfg n` and `fact` on the
`2`-query `actImmediateIssueEnv` whenever `0, client ∉ C`, `client ≠ 0`, and `(ctx, amt)` is
admissible under `fact`, for **every** real-world adversary `A` (neither environment calls the
adversary port) and **every** simulator `S`. -/
theorem advantage_voleACT_vs_fact_immediateIssue_eq_one (cfg : VOLEACTConfig) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (h0C : (0 : Fin (n + 1)) ∉ C)
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
    (z : List Bool) :
    Game.advantage
      (ucGame (voleACTProtocol cfg n) A ⟨C, actImmediateIssueEnv n client ctx amt, z⟩ κ)
      (ucGame (fact n cfg.maxCredit cfg.ctxBound).toProtocol S
        ⟨C, actImmediateIssueEnv n client ctx amt, z⟩ κ) = 1 := by
  dsimp only [ucGame]
  rw [eval_exec_voleACT_immediateIssue cfg A C h0C hc0 hcC ctx amt z,
    eval_exec_fact_immediateIssue cfg.maxCredit cfg.ctxBound S C h0C hc0 hcC hctx hamt₁ hamt₂ z]
  exact Game.advantage_pure_of_ne (by decide)

/-- **Sharp UC realizability impossibility (`protocol` vs `fact`, Difference #1):** no simulator
`S` can make `fact` concretely `ε`-indistinguishable from `voleACTProtocol cfg n` under any
resource predicate `Within` admitting `⟨C, actImmediateIssueEnv n client ctx amt, z⟩` whenever
`0, client ∉ C`, `client ≠ 0`, `(ctx, amt)` is admissible under `fact`, and `ε κ r < 1`. -/
theorem not_voleACT_fact_immediateIssue_indistinguishableWithin_lt (cfg : VOLEACTConfig)
    {n κ : ℕ} {Resource : Type*}
    (Within : ℕ → Resource → UCTest (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n)) → Prop)
    (r : Resource)
    (S : Adversary (n + 1)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n))
      (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)))
    (C : Finset (Fin (n + 1))) (h0C : (0 : Fin (n + 1)) ∉ C)
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
    (z : List Bool) (hWithin : Within κ r ⟨C, actImmediateIssueEnv n client ctx amt, z⟩)
    {ε : ℕ → Resource → ℝ≥0} (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (voleACTProtocol cfg n))
      (ucGame (fact n cfg.maxCredit cfg.ctxBound).toProtocol S)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r ⟨C, actImmediateIssueEnv n client ctx amt, z⟩
    hWithin (lt_of_lt_of_eq hε (advantage_voleACT_vs_fact_immediateIssue_eq_one cfg
      (dummyAdversary (n + 1) _ _) S C h0C hc0 hcC hctx hamt₁ hamt₂ z).symm)

private theorem eval_exec_fact_stmtBound (maxCredit ctxBound : ℕ → ℕ) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < maxCredit κ)
    (z : List Bool) :
    (exec (fact n maxCredit ctxBound).toProtocol S C (actIssueAckEnv n client ctx amt) κ z).eval =
      PMF.pure true :=
  eval_exec_fact_partyOnly S C (actIssueAckEnv n client ctx amt κ z) fun sS => by
    dsimp only [actIssueAckEnv]
    rw [runFrom_fact_queryParty_bind maxCredit ctxBound S hcC]
    simp only [factOnInput, hc0, ↓reduceIte, hctx, hamt₁, hamt₂, decide_true]
    uc_norm

private theorem eval_exec_voleACT_stmtBound (cfg : VOLEACTConfig) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1)))
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
    (hstmt : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
      ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
      ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
        cfg.stmtBound κ <
          (encActNIZKStmt (ck, .issue ⟨ctx, actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt r,
            amt⟩)).length)
    (z : List Bool) :
    (exec (voleACTProtocol cfg n) A C
      (actIssueAckEnv n client ctx amt) κ z).eval = PMF.pure false := by
  refine execMachine_voleACT_run_eq_pure_false cfg A C _ fun st₀ stFin hst₀ hrun => ?_
  rcases st₀ with ⟨adv₀, sP₀, sN₀⟩
  let s0P : VOLEACTState n := sP₀
  let s0N : NIZKState n := sN₀
  obtain ⟨hfull₀, hck0, _, _⟩ := mem_support_voleACTProtocol_init _ hst₀
  dsimp only [actIssueAckEnv] at hrun
  uc_norm at hrun
  supp_cases hrun with ⟨⟨out, st₁⟩, hq1, hfin⟩
  rcases st₁ with ⟨adv₁, sP₁, sN₁⟩
  let s1P : VOLEACTState n := sP₁
  let s1N : NIZKState n := sN₁
  have hw : ((out, s1P), s1N) ∈ (ProbOracleComp.runWith (fnizkPartyCloseOracle cfg n κ C)
      ((voleACTOnInput cfg client (.issueReq ctx amt)).run s0P) s0N).support :=
    exec_voleACT_queryParty_support hcC (.issueReq ctx amt) hfull₀.secParam hq1
  have hsec0 : s0P.secParam = κ := hfull₀.secParam
  simp only [voleACTOnInput, StateT.run, hc0, hsec0, hctx, hamt₁, hamt₂, true_and, decide_true,
    Bool.and_self, ↓reduceIte] at hw
  rw [ProbOracleComp.runWith_sample_bind] at hw
  supp_cases hw with ⟨nf, hnf, hw⟩
  rw [ProbOracleComp.runWith_sample_bind] at hw
  supp_cases hw with ⟨hr, hro, hw⟩
  supp_cases hw [runWith_norm] with ⟨⟨outN, stN2⟩, houtN, hfinQ, _⟩
  obtain ⟨_, _, _, hst⟩ := fnizkPartyCloseOracle_step houtN hfull₀.nizkInv hfull₀.nizkSecParam
  rcases hst with ⟨hmem, _⟩ | ⟨_, hfn⟩
  · exact absurd hmem hcC
  · have hnot : ¬ ((encActNIZKStmt (s0P.ck, .issue ⟨ctx,
        actCom cfg.toVOLEACTRelConfig κ s0P.ck nf ctx amt hr, amt⟩)).length ≤
          cfg.stmtBound κ) := Nat.not_le.mpr (hstmt s0P.ck hck0 nf hnf hr hro)
    dsimp only [fnizkOnInput] at hfn
    rw [show s0N.secParam = κ from hfull₀.nizkSecParam, hsec0] at hfn
    simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq] at hfn
    have hout : out = none := by
      rw [hfn.1] at hfinQ
      exact (Prod.mk.inj hfinQ).1
    rw [hout] at hfin
    simp at hfin

/-- Exact UC distinguishing advantage `1` separating `voleACTProtocol cfg n` and `fact` on the
`1`-query `actIssueAckEnv` when `cfg.stmtBound κ` rejects an otherwise `fact`-admissible
issuance commitment statement (Difference #5 of `Protocol.lean`), for **every** real-world
adversary `A` and simulator `S`. -/
theorem advantage_voleACT_vs_fact_stmtBound_eq_one (cfg : VOLEACTConfig) {n κ : ℕ}
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) AdvQ AdvR)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1)))
    {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
    (hstmt : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
      ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
      ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
        cfg.stmtBound κ <
          (encActNIZKStmt (ck, .issue ⟨ctx, actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt r,
            amt⟩)).length)
    (z : List Bool) :
    Game.advantage
      (ucGame (voleACTProtocol cfg n) A ⟨C, actIssueAckEnv n client ctx amt, z⟩ κ)
      (ucGame (fact n cfg.maxCredit cfg.ctxBound).toProtocol S
        ⟨C, actIssueAckEnv n client ctx amt, z⟩ κ) = 1 := by
  dsimp only [ucGame]
  rw [eval_exec_voleACT_stmtBound cfg A C hc0 hcC hctx hamt₁ hamt₂ hstmt z,
    eval_exec_fact_stmtBound cfg.maxCredit cfg.ctxBound S C hc0 hcC hctx hamt₁ hamt₂ z]
  exact Game.advantage_pure_of_ne (by decide)

/-- **Sharp UC realizability impossibility (`protocol` vs `fact`, Difference #5):** no simulator
`S` can make `fact` concretely `ε`-indistinguishable from `voleACTProtocol cfg n` under any
resource predicate `Within` admitting `⟨C, actIssueAckEnv n client ctx amt, z⟩` whenever
`client ≠ 0`, `client ∉ C`, `cfg.stmtBound κ` falls below the honest issuance statement length,
and `ε κ r < 1`. -/
theorem not_voleACT_fact_stmtBound_indistinguishableWithin_lt (cfg : VOLEACTConfig)
    {n κ : ℕ} {Resource : Type*}
    (Within : ℕ → Resource → UCTest (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n)) → Prop)
    (r : Resource)
    (S : Adversary (n + 1)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n))
      (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)))
    (C : Finset (Fin (n + 1))) {client : Fin (n + 1)} (hc0 : client ≠ 0) (hcC : client ∉ C)
    {ctx : List Bool} {amt : ℕ}
    (hctx : ctx.length ≤ cfg.ctxBound κ) (hamt₁ : 1 ≤ amt) (hamt₂ : amt < cfg.maxCredit κ)
    (hstmt : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
      ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
      ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
        cfg.stmtBound κ <
          (encActNIZKStmt (ck, .issue ⟨ctx, actCom cfg.toVOLEACTRelConfig κ ck nf ctx amt r,
            amt⟩)).length)
    (z : List Bool) (hWithin : Within κ r ⟨C, actIssueAckEnv n client ctx amt, z⟩)
    {ε : ℕ → Resource → ℝ≥0} (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (voleACTProtocol cfg n))
      (ucGame (fact n cfg.maxCredit cfg.ctxBound).toProtocol S)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r ⟨C, actIssueAckEnv n client ctx amt, z⟩ hWithin
    (lt_of_lt_of_eq hε (advantage_voleACT_vs_fact_stmtBound_eq_one cfg
      (dummyAdversary (n + 1) _ _) S C hc0 hcC hctx hamt₁ hamt₂ hstmt z).symm)

end Cslib.Crypto.Protocols.UC.VOLEACT
