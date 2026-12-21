/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Defs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.PPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Reduction
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# UC Realization of Symmetric Authenticated Encryption (`faeFixedLen`)

This module proves `UC.Computational.EmulatesOn` for the pre-shared-key symmetric authenticated
encryption protocol `aeProtocol E` realizing the ideal functionality `faeFixedLen` with designated
black-box simulator `compSim (aeSim E) A`, reducing directly to `SymmetricCipher.RealIdealAE`
(#8377, #5293). These are original theorems in this library's static-corruption, single-session,
fixed-party (`Fin 2`), pull-based, uniform strict-PPT word-port UC model (`UC.Computational`),
motivated by [Canetti2020] and built on the library's formalizations of symmetric authenticated
encryption from [KatzLindell2020] (§5.2.1, Definition 5.4 and Theorem 5.5) and [BonehShoup2023]
(Definition 9.2 and Theorem 9.2).

## Scope and modeling choices

* **Word-port UC model (not [Canetti2020] ITM UC)**: `UC.Computational.EmulatesOn` quantifies over
  uniform strict-PPT word-port adversaries, environments, and auxiliary-input samplers
  (`Adversary.IsPPT`, `Environment.IsPPT`, `IsPPTOn encUnary encBits`). No claim is made about
  [Canetti2020]'s cumulative-import ITM model or call-bounded `PolyBounded` predicates (nor any
  implication between `IsPPT` and `PolyBounded`).
* **Profile restrictions (`aeSourceProfile`, `aeTargetProfile`)**:
  - `aeSourceProfile control` requires `A.IsPPT aeRealNetPort control` (`adversary := fun _ =>
    True`) for adversary eligibility, and requires `Z.IsPPT aePartyPort control` together with
    `C = ∅ → Computational.AdversaryCap aePartyPort aeRealNetPort control A C Z` (every strict-PPT
    environment is admitted unconditionally when `C.Nonempty`; when `C = ∅`, a caller-specific
    polynomial-time computable `ReplyCap` on `liftAdversary A` is needed to absorb `A` into a
    strict-PPT environment via `Environment.IsPPT.link_of_reachable`, satisfied automatically for
    every globally reply-bounded adversary such as `dummyAdversary` via `ReplyCap.of_global`).
  - `aeTargetProfile Q R` requires `S.IsPPT aeIdealNetPort control` (`adversary := fun _ => True`)
    and imposes no extra tester restriction (`tester := fun _ _ _ => True`).
* **Fixed `κ`-bit plaintexts and corrupted-mode `validMsg` filter**: every symmetric AE primitive
  in `CslibFrontier` (`SymmetricCipher`, `RealIdealAE`, `AuthenticatedEncryption`,
  `encryptThenMAC`, `prfEncryptThenMAC`) encrypts `κ`-bit plaintexts, so `aeProtocol E` targets
  `faeFixedLen`. In corrupted executions (`C.Nonempty`), `AEState.backdoor` filters injected
  `deliverRecv c m?` plaintexts through `m?.filter (fun m => m.length == s.secParam)`, matching
  `E.decryptChecked κ k c` in `aeProtocol E` and `aeSim E`.
* **Exact corrupted-case equality under key compromise**: `aeProtocol E` models the post-key-
  exchange steady state where `init κ C` draws `k ← E.keyGen κ` and `AENetQ.getKey` exposes
  `some k` iff `C.Nonempty`. For every nonempty static corruption set (`{0}`, `{1}`, `{0, 1}`),
  `eval_exec_aeProtocol_of_nonempty` proves exact `PMF` equality (advantage `0`) with no
  cryptographic assumption and no PPT or reply-cap hypotheses on `A` or `Z`. No claim is made
  about key exchange, forward secrecy, or adaptive corruption.
* **Loss-free `1:1` honest-case reduction (`C = ∅`)**: `advantage_uc_ae_eq_realIdealAE` equates
  the UC distinguishing advantage at `C = ∅` identically (zero hybrid loss) to the
  `SymmetricCipher.RealIdealAE` advantage of `ucToAEAdversary ctBound A Z draw`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.aeSourceProfile`, `Cslib.Crypto.Protocols.UC.aeTargetProfile`:
  source and target computational UC profiles for `aeProtocol E` and `faeFixedLen`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_aeProtocol_of_nonempty`: exact `PMF` equality for all
  nonempty static corruption sets (`{0}`, `{1}`, `{0, 1}`).
* `Cslib.Crypto.Protocols.UC.eval_aeRealGame_ucToAEAdversary`,
  `Cslib.Crypto.Protocols.UC.eval_aeIdealGame_ucToAEAdversary`,
  `Cslib.Crypto.Protocols.UC.advantage_uc_ae_eq_realIdealAE`: real/ideal game bridges and tight
  `1:1` quantitative advantage equality for `C = ∅`.
* `Cslib.Crypto.Protocols.UC.witness_aeProtocol`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_aeProtocol`: designated simulator witness and main
  computational UC realization theorem from `SymmetricCipher.RealIdealAE`.
* `Cslib.Crypto.Protocols.UC.emulatesOn_prfEncryptThenMAC`: concrete end-to-end PRF instantiation
  of `emulatesOn_aeProtocol` via `prfEncryptThenMAC`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Computational UC profiles -/

/-- Source computational UC profile for `aeProtocol E`: admits every uniform strict-PPT adversary
`A` on `(aeRealNetPort, control)` (`adversary := fun _ => True`) and every uniform strict-PPT
environment `Z` unconditionally when `C.Nonempty`, and subject to
`Computational.AdversaryCap aePartyPort aeRealNetPort control A C Z` when `C = ∅`. -/
@[expose] def aeSourceProfile {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 AEInput AEOutput AENetQ AENetR Q R where
  network := aeRealNetPort
  adversary _ := True
  tester A C Z := C = ∅ → Computational.AdversaryCap aePartyPort aeRealNetPort control A C Z

/-- Target computational UC profile for `faeFixedLen.toProtocol`: admits every uniform strict-PPT
ideal adversary/simulator `S` on `(aeIdealNetPort, control)` and every uniform strict-PPT
environment `Z` with no additional tester restriction (`tester := fun _ _ _ => True`). -/
@[expose] def aeTargetProfile (Q R : Type) :
    Computational.Profile 2 AEInput AEOutput AEBackQ AEBackR Q R :=
  Computational.Profile.all aeIdealNetPort

/-! ### Shared machine-activation evaluation helpers -/

private theorem closeEval_real_handle (E : SymmetricCipher) (C : Finset (Fin 2)) (κ : ℕ)
    (q : Fin 2 × AEInput ⊕ RoutedNetQ 2 AEInput AENetQ) (s : RealAEState) :
    Machine.closeEval (((corruptRouter C (aeProtocol E κ C)).handle q).run s) =
      match q with
      | .inl (i, inp) =>
        if i ∈ C then PMF.pure (none, s) else PMF.pure (RealAEState.partyStep E κ i inp s)
      | .inr (.inl (i, inp)) =>
        if i ∈ C then
          let r := RealAEState.partyStep E κ i inp s
          PMF.pure (.inl r.1, r.2)
        else PMF.pure (.inl none, s)
      | .inr (.inr nq) =>
        (RealAEState.netStep E κ C nq s).eval.map fun r => (.inr r.1, r.2) := by
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | nq)
  · by_cases hiC : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hiC, hiC, ↓reduceIte]; rfl
    · simp only [corruptRouter_handle_inl_of_notMem C _ hiC, hiC, ↓reduceIte, aeProtocol]; rfl
  · by_cases hiC : i ∈ C
    · simp only [corruptRouter_handle_inr_inl_of_mem C _ hiC, hiC, ↓reduceIte, aeProtocol]
      exact (Machine.closeEval_map (fun r => (Sum.inl r.1, r.2))
        (pure (RealAEState.partyStep E κ i inp s))).trans
        (by simp only [Machine.closeEval_pure, PMF.pure_map]; rfl)
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hiC, hiC, ↓reduceIte]; rfl
  · simp only [corruptRouter_handle_inr_inr, aeProtocol]
    exact (congrArg Machine.closeEval (StateT.run_map (σ := RealAEState) Sum.inr
      (fun s => ProbOracleComp.sample (RealAEState.netStep E κ C nq s)) s)).trans
      ((Machine.closeEval_map _ _).trans (by simp only [StateT.run, Machine.closeEval_sample]; rfl))

/-! ### Corrupted cases (`C.Nonempty`): exact `PMF` equality -/

private def corruptInv (E : SymmetricCipher) (κ : ℕ) (s : RealAEState) : Prop :=
  s.key.length ≤ keyLenBound E κ ∧ ∀ m, s.pending0 = some m → m.length = κ
private def corruptAEState (E : SymmetricCipher) (κ : ℕ) (s : RealAEState) : AEState :=
  { secParam := κ, anyCorrupt := true, pending0 := s.pending0,
    ready1 := s.ready1.map fun c => .plaintext (E.decryptChecked κ s.key c), table := [] }
private def corruptRep (E : SymmetricCipher) (C : Finset (Fin 2)) (κ : ℕ) (s : RealAEState) :
    (execMachine faeFixedLen.toProtocol (aeSim E) κ C).State := (s.key, corruptAEState E κ s)

private theorem corruptInv_partyStep (E : SymmetricCipher) (κ : ℕ) (i : Fin 2) (inp : AEInput)
    (s : RealAEState) (hs : corruptInv E κ s) :
    corruptInv E κ (RealAEState.partyStep E κ i inp s).2 := by
  dsimp only [RealAEState.partyStep]
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte]
    cases inp with
    | poll => exact hs
    | send m =>
      by_cases hok : (s.pending0.isNone && (m.length == κ)) = true
      · simp only [hok, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨hs.1, fun m' hm' => by cases hm'; exact hok.2⟩
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact hs
  · simp only [hi0, ↓reduceIte]
    cases inp with | send _ => exact hs | poll => cases s.ready1 <;> exact hs

private theorem partyStep_corruptRep (E : SymmetricCipher) (κ : ℕ) (i : Fin 2) (inp : AEInput)
    (s : RealAEState) :
    AEState.input (fun κ m => m.length == κ) i inp (corruptAEState E κ s) =
      ((RealAEState.partyStep E κ i inp s).1,
        corruptAEState E κ (RealAEState.partyStep E κ i inp s).2) ∧
    (RealAEState.partyStep E κ i inp s).2.key = s.key := by
  dsimp only [AEState.input, RealAEState.partyStep, corruptAEState]
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte]
    cases inp with | poll => exact ⟨rfl, rfl⟩ | send _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  · simp only [hi0, ↓reduceIte]
    cases inp with
    | send _ => exact ⟨rfl, rfl⟩
    | poll =>
      cases hr : s.ready1 with
      | none => exact ⟨by simp [hr], rfl⟩ | some _ => simp [AEReady1.resolve]

private theorem corruptStep (E : SymmetricCipher) {C : Finset (Fin 2)} (hC : C.Nonempty) (κ : ℕ)
    (q : Fin 2 × AEInput ⊕ RoutedNetQ 2 AEInput AENetQ) (s : RealAEState) (hs : corruptInv E κ s) :
    (PMF.pure (corruptRep E C κ s)).bind
        (fun s₁ => Machine.closeEval
          (((execMachine faeFixedLen.toProtocol (aeSim E) κ C).handle q).run s₁)) =
      (Machine.closeEval (((corruptRouter C (aeProtocol E κ C)).handle q).run s)).bind
        fun y => (PMF.pure (corruptRep E C κ y.2)).map fun s₁ => (y.1, s₁) := by
  rw [PMF.pure_bind]; simp only [PMF.pure_map]; rw [closeEval_real_handle]
  rcases q with ⟨i, inp⟩ | q
  · refine (closeEval_execMachine_ideal_inl faeFixedLen (aeSim E) κ C i inp
        (corruptRep E C κ s)).trans ?_
    by_cases hiC : i ∈ C
    · simp only [hiC, ↓reduceIte, PMF.pure_bind]
      rfl
    · obtain ⟨hstep, hkey⟩ := partyStep_corruptRep E κ i inp s
      simp only [hiC, ↓reduceIte, corruptRep, faeFixedLen, fae, StateT.run, ProbComp.eval_pure,
        PMF.pure_map, hstep, ← hkey]
      exact (PMF.pure_bind (RealAEState.partyStep E κ i inp s)
        (fun y => PMF.pure (y.1, corruptRep E C κ y.2))).symm
  · refine (closeEval_execMachine_ideal_inr faeFixedLen (aeSim E) κ C q s.key
        (corruptAEState E κ s)).trans ?_
    rcases q with ⟨i, inp⟩ | (⟨⟩ | c | ⟨⟩)
    · by_cases hiC : i ∈ C
      · obtain ⟨hstep, hkey⟩ := partyStep_corruptRep E κ i inp s
        simp only [aeSim, aeSimOf, StateT.run, runWith_norm, idealNetOracle_inl, faeFixedLen, fae,
          ProbComp.eval_pure, hiC, ↓reduceIte, hstep, pmf_norm]
        rw [← hkey]; rfl
      · simp only [aeSim, aeSimOf, StateT.run, runWith_norm, idealNetOracle_inl, faeFixedLen, fae,
          hiC, ↓reduceIte, pmf_norm]; rfl
    · cases hp : s.pending0 with
      | none =>
        simp only [aeSim, aeSimOf, RealAEState.netStep, AEState.backdoor, corruptAEState, hp,
          StateT.run, idealNetOracle_inr, faeFixedLen, fae, ProbComp.eval_pure, Option.map_none,
          runWith_norm, pmf_norm, corruptRep]; rfl
      | some m =>
        have hmlen : (m.length == κ) = true := beq_iff_eq.mpr (hs.2 m hp)
        simp only [aeSim, aeSimOf, RealAEState.netStep, AEState.backdoor, corruptAEState, hp,
          hmlen, hs.1, StateT.run, idealNetOracle_inr, faeFixedLen, fae, ProbComp.eval_pure,
          ↓reduceIte, Option.map_some, runWith_norm, pmf_norm]; rfl
    · simp only [aeSim, aeSimOf, RealAEState.netStep, AEState.backdoor, corruptAEState, hC,
        StateT.run, idealNetOracle_inr, faeFixedLen, fae, ProbComp.eval_pure, ↓reduceIte,
        SymmetricCipher.decryptChecked_filter_length, runWith_norm, pmf_norm]; rfl
    · simp only [aeSim, aeSimOf, RealAEState.netStep, hC, hs.1, StateT.run, faeFixedLen, fae,
        ↓reduceIte, decide_true, Bool.and_self, runWith_norm, pmf_norm]; rfl

/-- Exact `PMF` equality (advantage `0`) whenever either party is statically corrupted
(`C = {0}`, `C = {1}`, or `C = {0, 1}`). Requires no cryptographic assumption on `E` and no PPT
or reply-cap hypotheses on `A` or `Z`. -/
theorem eval_exec_aeProtocol_of_nonempty {Q R : Type} (E : SymmetricCipher)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    (Z : Environment 2 AEInput AEOutput Q R) (κ : ℕ) (z : List Bool) :
    (exec (aeProtocol E) A C Z κ z).eval =
      (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_compSim]
  refine (Machine.eval_run_eq_of_kernel
    (execMachine faeFixedLen.toProtocol (aeSim E) κ C)
    (corruptRouter C (aeProtocol E κ C))
    (corruptInv E κ) (fun s => PMF.pure (corruptRep E C κ s))
    (corruptStep E hC κ) ?_ ?_ ?_ (absorbAdversary C A Z κ z)).symm
  · intro q s hs ⟨y1, y2⟩ hy
    rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | nq)
    · have hy' : (y1, y2) ∈ (if i ∈ C then PMF.pure (none, s)
          else PMF.pure (RealAEState.partyStep E κ i inp s)).support :=
        Eq.mp (congrArg (fun μ => (y1, y2) ∈ μ.support)
          (closeEval_real_handle E C κ (.inl (i, inp)) s)) hy
      supp_cases hy' with ⟨_, _, rfl⟩ | ⟨_, hy'⟩
      · exact hs
      · supp_cases hy' [Prod.ext_iff]
        exact corruptInv_partyStep E κ i inp s hs
    · have hy' : (y1, y2) ∈ (if i ∈ C then PMF.pure (.inl (RealAEState.partyStep E κ i inp s).1,
            (RealAEState.partyStep E κ i inp s).2)
          else PMF.pure (.inl none, s)).support :=
        Eq.mp (congrArg (fun μ => (y1, y2) ∈ μ.support)
          (closeEval_real_handle E C κ (.inr (.inl (i, inp))) s)) hy
      supp_cases hy' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact corruptInv_partyStep E κ i inp s hs
      · exact hs
    · have hy' : (y1, y2) ∈
          ((RealAEState.netStep E κ C nq s).eval.map fun r => (.inr r.1, r.2)).support :=
        Eq.mp (congrArg (fun μ => (y1, y2) ∈ μ.support)
          (closeEval_real_handle E C κ (.inr (.inr nq)) s)) hy
      supp_cases hy' with ⟨⟨_, s'⟩, hs', -, rfl⟩
      cases nq with
      | deliverSend => cases hp : s.pending0 with
        | none =>
          supp_cases hs' [RealAEState.netStep, hp]
          exact hs
        | some m =>
          supp_cases hs' [RealAEState.netStep, hp]
          exact ⟨hs.1, fun _ h => by simp at h⟩
      | _ =>
        supp_cases hs' [RealAEState.netStep]
        exact hs
  · simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, aeSim,
      aeSimOf, aeProtocol, IdealFunctionality.toProtocol, faeFixedLen, fae, corruptRep,
      corruptAEState, hC, pmf_norm]; rfl
  · intro s hs
    supp_cases hs [corruptRouter, aeProtocol] with ⟨k, hk, rfl⟩
    exact ⟨keyLenBound_ge E κ k hk, fun _ h => by simp at h⟩

/-! ### Honest case (`C = ∅`): reply-fit helpers and lowered-oracle simulation -/

private theorem fit_party_none (ctBound : ℕ → ℕ) (κ : ℕ) :
    (aePartyPort.reply none).length ≤ aeReplyCap ctBound κ := by
  change (encSilentOption encAEOutput none).length ≤ ctBound κ + κ + 4; simp

private theorem fit_party_received (ctBound : ℕ → ℕ) (κ : ℕ)
    (m? : Option (List Bool)) (hm : ∀ m, m? = some m → m.length = κ) :
    (aePartyPort.reply (some (.received m?))).length ≤ aeReplyCap ctBound κ := by
  change (encSilentOption encAEOutput (some (.received m?))).length ≤ ctBound κ + κ + 4
  cases m? with
  | none => simp [encAEOutput, encSilentOption]
  | some m => have := hm m rfl; simp [encAEOutput, encSilentOption, this]; omega

private theorem fit_net_none (ctBound : ℕ → ℕ) (κ : ℕ)
    (r : RoutedNetR AEOutput AENetR) (hr : r = .inl none ∨ r = .inr none) :
    (aeRealNetPort.reply r).length ≤ aeReplyCap ctBound κ := by
  rcases hr with rfl | rfl <;>
    enc_len [aeRealNetPort, WordPort.sum, aePartyPort, WordPort.party, aeNetPort, aeReplyCap]

private theorem fit_net_some (ctBound : ℕ → ℕ) (κ : ℕ) (c : List Bool) (hc : c.length ≤ ctBound κ) :
    (aeRealNetPort.reply (.inr (some c))).length ≤ aeReplyCap ctBound κ := by
  enc_len [aeRealNetPort, WordPort.sum, aePartyPort, WordPort.party, aeNetPort, aeReplyCap]

private theorem decode_take_port {Q R : Type} (P : WordPort Q R) {limit : ℕ}
    (r : R) (hfit : (P.reply r).length ≤ limit) :
    P.replyDecoder.decode (List.take limit (P.reply r)) = r := by
  rw [List.take_of_length_le hfit, P.replyDecoder.decode_enc]

private theorem lookup_insertTableIfAbsent_len (κ : ℕ) (table : List (List Bool × List Bool))
    (c m c' m' : List Bool) (hmlen : m.length = κ)
    (htbl : ∀ c m, table.lookup c = some m → m.length = κ)
    (hlu : (insertTableIfAbsent table c m).lookup c' = some m') : m'.length = κ := by
  unfold insertTableIfAbsent at hlu; split_ifs at hlu
  · exact htbl c' m' hlu
  · simp only [List.lookup_cons] at hlu
    cases hcc : (c' == c) <;> simp only [hcc] at hlu
    · exact htbl c' m' hlu
    · cases hlu; exact hmlen

private theorem runWith_lowerQuery {ι State : Type} {spec : ι → Type} (I : WordInterface spec)
    (hw : I.Channel × List Bool → State → PMF (List Bool × State)) (limit : ℕ) (q : ι)
    (s : State) :
    ProbOracleComp.runWith hw (I.lowerQuery limit q) s =
      (hw (I.channel q, I.request q) s).map
        fun p => (I.decodeReply q (List.take limit p.1), p.2) := by
  simp only [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    pmf_norm]; rfl

private theorem aeRed_preserve_party {σ : Type}
    (ora : Bool × List Bool → σ → PMF (List Bool × σ))
    (hora : ∀ c s w s', (w, s') ∈ (ora (true, c) s).support → s' = s)
    (ctBound : ℕ → ℕ) (κ : ℕ) (i : Fin 2) (inp : AEInput) (st : AERedState) (s : σ)
    (hplen : ∀ m, st.pending0 = some m → m.length = κ)
    {w : List Bool} {st' : AERedState} {s' : σ}
    (hmem : (w, st', s') ∈ ((ProbOracleComp.runWith ora
        ((aeReductionHandler κ (ctBound κ) (Sum.inl (), aePartyPort.query (i, inp))).run st) s).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c)).support) :
    (∀ m, st'.pending0 = some m → m.length = κ) ∧ st'.table = st.table ∧ s' = s := by
  simp only [StateT.run, aeReductionHandler, Decoder.decode_enc] at hmem
  by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte] at hmem
  · cases inp with
    | poll =>
      supp_cases hmem [runWith_norm, pmf_norm]
      exact ⟨hplen, rfl, rfl⟩
    | send m =>
      by_cases hc : (st.pending0.isNone && (m.length == κ)) = true <;>
        supp_cases hmem [hc, Bool.false_eq_true, runWith_norm, pmf_norm]
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨fun _ h => by cases h; exact hc.2, rfl, rfl⟩
      · exact ⟨hplen, rfl, rfl⟩
  · cases inp with
    | send _ =>
      supp_cases hmem [runWith_norm, pmf_norm]
      exact ⟨hplen, rfl, rfl⟩
    | poll => cases hr1 : st.ready1 with
      | none =>
        supp_cases hmem [hr1, runWith_norm, pmf_norm]
        exact ⟨hplen, rfl, rfl⟩
      | some c => cases hlu : st.table.lookup c with
        | some m =>
          supp_cases hmem [hr1, hlu, runWith_norm, pmf_norm]
          exact ⟨hplen, rfl, rfl⟩
        | none =>
          supp_cases hmem [hr1, hlu, runWith_norm, pmf_norm] with ⟨⟨w₀, s₀⟩, hq, -, rfl, rfl⟩
          exact ⟨hplen, rfl, hora c s w₀ s' hq⟩

/-! ### Honest case (`C = ∅`): real-world endpoint equality -/

private def realRedRep (k : List Bool) : AERedState × List (List Bool) → RealAEState
  | (st, _) => { key := k, pending0 := st.pending0, ready1 := st.ready1 }

private def realRedInv (E : SymmetricCipher) (κ : ℕ) (k : List Bool) :
    AERedState × List (List Bool) → Prop
  | (st, qs) =>
    (∀ m, st.pending0 = some m → m.length = κ) ∧
    (∀ c, qs.contains c = (st.table.lookup c).isSome) ∧
    (∀ c m, st.table.lookup c = some m → m.length = κ ∧ E.decryptChecked κ k c = some m)

private noncomputable def realRedHw (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (k : List Bool) : aeExecWire.Channel × List Bool →
      AERedState × List (List Bool) → PMF (List Bool × (AERedState × List (List Bool))) :=
  fun q state =>
    (ProbOracleComp.runWith (fun o s => ProbComp.eval (E.aeRealOracle κ k o s))
      ((aeReductionHandler κ (ctBound κ) q).run state.1) state.2).map
      (fun ⟨⟨a, b⟩, c⟩ => (a, b, c))

private theorem realRed_preserve (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (hct : E.CiphertextLengthLE κ (ctBound κ)) (k : List Bool) (hk : k ∈ (E.keyGen κ).eval.support)
    (q : Fin 2 × AEInput ⊕ RoutedNetQ 2 AEInput AENetQ) (s : AERedState × List (List Bool))
    (hs : realRedInv E κ k s)
    (a : execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) q)
    (s' : AERedState × List (List Bool))
    (hmem : (a, s') ∈ (ProbOracleComp.runWith (realRedHw E ctBound κ k)
      (aeExecWire.lowerQuery (aeReplyCap ctBound κ) q) s).support) :
    realRedInv E κ k s' := by
  rcases s with ⟨st, qs⟩; rcases hs with ⟨hplen, hqs, htbl⟩
  supp_cases hmem [runWith_lowerQuery] with ⟨⟨w, st', qs'⟩, hmem', -, rfl⟩
  rcases q with ⟨i, inp⟩ | rq
  · obtain ⟨hplen', htab, rfl⟩ := aeRed_preserve_party (fun o s => (E.aeRealOracle κ k o s).eval)
      (fun c qs w qs' h => by
        supp_cases h [SymmetricCipher.aeRealOracle, apply_ite ProbComp.eval]
        · rfl
        · rfl)
      ctBound κ i inp st qs hplen hmem'
    exact ⟨hplen', fun c => by rw [htab]; exact hqs c, fun c m h => htbl c m (htab ▸ h)⟩
  · simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler, Decoder.decode_enc] at hmem'
    rcases rq with _ | (⟨⟩ | c | ⟨⟩)
    · supp_cases hmem' [runWith_norm, pmf_norm]
      exact ⟨hplen, hqs, htbl⟩
    · cases hp : st.pending0 with
      | none =>
        supp_cases hmem' [hp, runWith_norm, pmf_norm]
        exact ⟨hplen, hqs, htbl⟩
      | some m =>
        have hmlen : m.length = κ := hplen m hp
        supp_cases hmem' [hp, hmlen, beq_self_eq_true, SymmetricCipher.aeRealOracle,
          Bool.false_eq_true, runWith_norm, pmf_norm] with ⟨c, hc, -, rfl, rfl⟩
        rw [List.take_of_length_le (hct k hk m hmlen c hc)]
        refine ⟨fun _ h => by simp at h,
          fun c' => by simp only [List.contains_cons, isSome_lookup_insertTableIfAbsent, hqs c'],
          fun c' m' hlu' => ?_⟩
        unfold insertTableIfAbsent at hlu'; split_ifs at hlu'
        · exact htbl c' m' hlu'
        · simp only [List.lookup_cons] at hlu'; cases hcc : (c' == c) <;> simp only [hcc] at hlu'
          · exact htbl c' m' hlu'
          · cases hlu'; rw [beq_iff_eq.mp hcc]
            exact ⟨hmlen, by
              simp [SymmetricCipher.decryptChecked, E.decrypt_encrypt κ k hk m hmlen c hc, hmlen]⟩
    · supp_cases hmem' [runWith_norm, pmf_norm]
      exact ⟨hplen, hqs, htbl⟩
    · supp_cases hmem' [runWith_norm, pmf_norm]
      exact ⟨hplen, hqs, htbl⟩

private theorem realRed_step_party (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (k : List Bool) (i : Fin 2) (inp : AEInput) (st : AERedState) (qs : List (List Bool))
    (hs : realRedInv E κ k (st, qs)) :
    (ProbOracleComp.runWith (realRedHw E ctBound κ k)
        (aeExecWire.lowerQuery (aeReplyCap ctBound κ) (.inl (i, inp))) (st, qs)).map
        (fun (a, s') => (a, realRedRep k s')) =
      PMF.pure (RealAEState.partyStep E κ i inp (realRedRep k (st, qs))) := by
  rcases hs with ⟨_, hqs, htbl⟩
  rw [runWith_lowerQuery]
  simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
    Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler, Decoder.decode_enc, realRedRep,
    RealAEState.partyStep, pmf_norm]
  by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte]
  · cases inp with
    | poll =>
      simp only [runWith_norm, pmf_norm,
        decode_take_port aePartyPort none (fit_party_none ctBound κ)]
    | send m =>
      by_cases hc : (st.pending0.isNone && (m.length == κ)) = true <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
          decode_take_port aePartyPort none (fit_party_none ctBound κ)]
  · cases inp with
    | send m =>
      simp only [runWith_norm, pmf_norm,
        decode_take_port aePartyPort none (fit_party_none ctBound κ)]
    | poll => cases hr1 : st.ready1 with
      | none =>
        simp only [hr1, runWith_norm, pmf_norm,
          decode_take_port aePartyPort none (fit_party_none ctBound κ)]
      | some c => cases hlu : st.table.lookup c with
        | some m =>
          obtain ⟨hmlen, hdec⟩ := htbl c m hlu
          simp only [hlu, hdec, runWith_norm, pmf_norm,
            decode_take_port aePartyPort (some (.received (some m)))
              (fit_party_received ctBound κ _ fun _ h => by cases h; exact hmlen)]
        | none =>
          have hnc : qs.contains c = false := by rw [hqs c, hlu]; rfl
          have hdec : (E.decrypt κ k c).filter (fun m => m.length == κ) =
              E.decryptChecked κ k c := rfl
          simp only [hlu, hnc, SymmetricCipher.aeRealOracle, Bool.false_eq_true, ↓reduceIte,
            runWith_norm, pmf_norm, decodeFixedLenOpt_take_encOption, hdec,
            decode_take_port aePartyPort (some (.received (E.decryptChecked κ k c)))
              (fit_party_received ctBound κ _ (SymmetricCipher.decryptChecked_length_eq E κ k c))]

private theorem realRed_step (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (hct : E.CiphertextLengthLE κ (ctBound κ)) (k : List Bool) (hk : k ∈ (E.keyGen κ).eval.support)
    (q : Fin 2 × AEInput ⊕ RoutedNetQ 2 AEInput AENetQ) (s : AERedState × List (List Bool))
    (hs : realRedInv E κ k s) :
    (ProbOracleComp.runWith (realRedHw E ctBound κ k)
        (aeExecWire.lowerQuery (aeReplyCap ctBound κ) q) s).map
        (fun (a, s') => (a, realRedRep k s')) =
      Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle q).run (realRedRep k s)) := by
  rcases s with ⟨st, qs⟩
  refine Eq.trans ?_ (closeEval_real_handle E ∅ κ q (realRedRep k (st, qs))).symm
  rcases q with ⟨i, inp⟩ | rq
  · simp only [Finset.notMem_empty, ↓reduceIte]
    exact realRed_step_party E ctBound κ k i inp st qs hs
  · rw [runWith_lowerQuery]
    simp only [realRedHw, aeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler, Decoder.decode_enc, realRedRep,
      pmf_norm]
    rcases rq with ⟨i, inp⟩ | (⟨⟩ | c | ⟨⟩)
    · simp only [Finset.notMem_empty, ↓reduceIte, runWith_norm, pmf_norm,
        decode_take_port aeRealNetPort (.inl none) (fit_net_none ctBound κ _ (Or.inl rfl))]
    · cases hp : st.pending0 with
      | none => simp only [hp, RealAEState.netStep, runWith_norm, pmf_norm,
                  decode_take_port aeRealNetPort (.inr none)
                    (fit_net_none ctBound κ _ (Or.inr rfl))]
      | some m =>
        have hmlen : m.length = κ := hs.1 m hp
        simp only [hmlen, beq_self_eq_true, ↓reduceIte, SymmetricCipher.aeRealOracle,
          Bool.false_eq_true, RealAEState.netStep, runWith_norm, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
        have hclen := hct k hk m hmlen c hc
        simp only [List.take_of_length_le hclen,
          List.take_of_length_le (fit_net_some ctBound κ c hclen), Decoder.decode_enc]; rfl
    · simp only [RealAEState.netStep, runWith_norm, pmf_norm,
        decode_take_port aeRealNetPort (.inr none) (fit_net_none ctBound κ _ (Or.inr rfl))]
    · simp only [RealAEState.netStep, Finset.not_nonempty_empty, ↓reduceIte, runWith_norm,
        pmf_norm,
        decode_take_port aeRealNetPort (.inr none) (fit_net_none ctBound κ _ (Or.inr rfl))]

/-- Real-world endpoint equality: `E.aeRealGame (ucToAEAdversary ctBound A Z draw) κ` has the
exact same distribution as `Computational.sampled (exec (aeProtocol E) A ∅ Z) draw κ`. -/
theorem eval_aeRealGame_ucToAEAdversary {Q R : Type} (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler) (κ : ℕ) :
    (E.aeRealGame (ucToAEAdversary ctBound A Z draw) κ).eval =
      Computational.sampled (exec (aeProtocol E) A ∅ Z) draw κ := by
  simp only [SymmetricCipher.aeRealGame, ucToAEAdversary, Computational.sampled,
    runWith_norm, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun z _ => ?_
  rw [exec_eq_exec_dummy, exec_dummyAdversary, SSP.eval_run_eq_runWith]
  let initS (k : List Bool) : (corruptRouter ∅ (aeProtocol E κ ∅)).State := { key := k }
  have hinit : (corruptRouter ∅ (aeProtocol E κ ∅)).init.eval = (E.keyGen κ).eval.map initS := by
    simp only [corruptRouter, aeProtocol, initS, pmf_norm, PMF.map]
  rw [hinit, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hsim := ProbOracleComp.runWith_map_fst_of_invariant
    (fun q => ProbOracleComp.runWith (realRedHw E ctBound κ k)
      (aeExecWire.lowerQuery (aeReplyCap ctBound κ) q))
    (fun q st => Machine.closeEval (((corruptRouter ∅ (aeProtocol E κ ∅)).handle q).run st))
    (realRedRep k) (realRedInv E κ k)
    (realRed_preserve E ctBound κ (hct κ) k hk) (realRed_step E ctBound κ (hct κ) k hk)
    (absorbAdversary ∅ A Z κ z) ({}, [])
    ⟨fun _ h => by simp at h, fun _ => by simp, fun _ _ h => by simp at h⟩
  rw [← ProbOracleComp.runWith_simulate] at hsim
  exact hsim

/-! ### Honest case (`C = ∅`): ideal-world endpoint equality -/

private def idealRedRep (E : SymmetricCipher) (κ : ℕ) (k : List Bool) :
    AERedState × Unit → (execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).State
  | (st, _) =>
    (k, { secParam := κ, anyCorrupt := false, pending0 := st.pending0,
          ready1 := st.ready1.map AEReady1.tableRef, table := st.table })

private def idealRedInv (κ : ℕ) : AERedState × Unit → Prop
  | (st, _) =>
    (∀ m, st.pending0 = some m → m.length = κ) ∧
    (∀ c m, st.table.lookup c = some m → m.length = κ)

private noncomputable def idealRedHw (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (k : List Bool) : aeExecWire.Channel × List Bool →
      AERedState × Unit → PMF (List Bool × (AERedState × Unit)) :=
  fun q state =>
    (ProbOracleComp.runWith (fun o s => ProbComp.eval (E.aeIdealOracle κ k o s))
      ((aeReductionHandler κ (ctBound κ) q).run state.1) state.2).map
      (fun ⟨⟨a, b⟩, c⟩ => (a, b, c))

private theorem idealRed_preserve (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (hct : E.CiphertextLengthLE κ (ctBound κ)) (k : List Bool) (hk : k ∈ (E.keyGen κ).eval.support)
    (q : Fin 2 × AEInput ⊕ RoutedNetQ 2 AEInput AENetQ) (s : AERedState × Unit)
    (hs : idealRedInv κ s)
    (a : execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) q)
    (s' : AERedState × Unit)
    (hmem : (a, s') ∈ (ProbOracleComp.runWith (idealRedHw E ctBound κ k)
      (aeExecWire.lowerQuery (aeReplyCap ctBound κ) q) s).support) :
    idealRedInv κ s' := by
  rcases s with ⟨st, ⟨⟩⟩; rcases hs with ⟨hplen, htbl⟩
  supp_cases hmem [runWith_lowerQuery] with ⟨⟨w, st', ⟨⟩⟩, hmem', -, rfl⟩
  rcases q with ⟨i, inp⟩ | rq
  · obtain ⟨hplen', htab, _⟩ := aeRed_preserve_party (fun o s => (E.aeIdealOracle κ k o s).eval)
      (fun _ _ _ _ _ => rfl) ctBound κ i inp st () hplen hmem'
    exact ⟨hplen', fun c m h => htbl c m (htab ▸ h)⟩
  · simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler, Decoder.decode_enc] at hmem'
    rcases rq with _ | (⟨⟩ | c | ⟨⟩)
    · supp_cases hmem' [runWith_norm, pmf_norm]
      exact ⟨hplen, htbl⟩
    · cases hp : st.pending0 with
      | none =>
        supp_cases hmem' [hp, runWith_norm, pmf_norm]
        exact ⟨hplen, htbl⟩
      | some m =>
        have hmlen : m.length = κ := hplen m hp
        supp_cases hmem' [hp, hmlen, beq_self_eq_true, SymmetricCipher.aeIdealOracle,
          Bool.false_eq_true, runWith_norm, pmf_norm] with ⟨c, hc, -, rfl, -⟩
        rw [List.take_of_length_le (hct k hk (List.replicate κ false) List.length_replicate c hc)]
        exact ⟨fun _ h => by simp at h,
          fun c' m' hlu => lookup_insertTableIfAbsent_len κ st.table c m c' m' hmlen htbl hlu⟩
    · supp_cases hmem' [runWith_norm, pmf_norm]
      exact ⟨hplen, htbl⟩
    · supp_cases hmem' [runWith_norm, pmf_norm]
      exact ⟨hplen, htbl⟩

private theorem idealRed_step_party (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (k : List Bool) (i : Fin 2) (inp : AEInput) (st : AERedState) (hs : idealRedInv κ (st, ())) :
    (ProbOracleComp.runWith (idealRedHw E ctBound κ k)
        (aeExecWire.lowerQuery (aeReplyCap ctBound κ) (.inl (i, inp))) (st, ())).map
        (fun (a, s') => (a, idealRedRep E κ k s')) =
      Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle
        (.inl (i, inp))).run (idealRedRep E κ k (st, ()))) := by
  rcases hs with ⟨_, htbl⟩
  have hClose :
      Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle
        (.inl (i, inp))).run (idealRedRep E κ k (st, ()))) =
        PMF.pure ((AEState.input (fun κ m => m.length == κ) i inp
          (idealRedRep E κ k (st, ())).2).1, k,
          (AEState.input (fun κ m => m.length == κ) i inp
            (idealRedRep E κ k (st, ())).2).2) := by
    refine (closeEval_execMachine_ideal_inl faeFixedLen (aeSim E) κ ∅ i inp
      (idealRedRep E κ k (st, ()))).trans ?_
    simp only [Finset.notMem_empty, ↓reduceIte, faeFixedLen, fae, StateT.run, ProbComp.eval_pure,
      PMF.pure_map]
    rfl
  refine Eq.trans ?_ hClose.symm
  rw [runWith_lowerQuery]
  simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
    Sum.map_inl, Sum.elim_inl, StateT.run, aeReductionHandler, Decoder.decode_enc, idealRedRep,
    AEState.input, pmf_norm]
  by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte]
  · cases inp with
    | poll =>
      simp only [runWith_norm, pmf_norm,
        decode_take_port aePartyPort none (fit_party_none ctBound κ)]; rfl
    | send m =>
      by_cases hc : (st.pending0.isNone && (m.length == κ)) = true <;>
        (simp only [hc, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
          decode_take_port aePartyPort none (fit_party_none ctBound κ)]; rfl)
  · cases inp with
    | send m =>
      simp only [runWith_norm, pmf_norm,
        decode_take_port aePartyPort none (fit_party_none ctBound κ)]; rfl
    | poll => cases hr1 : st.ready1 with
      | none =>
        simp only [hr1, Option.map_none, runWith_norm, pmf_norm,
          decode_take_port aePartyPort none (fit_party_none ctBound κ)]; rfl
      | some c => cases hlu : st.table.lookup c with
        | some m =>
          simp only [hlu, Option.map_some, AEReady1.resolve, runWith_norm, pmf_norm,
            decode_take_port aePartyPort (some (.received (some m)))
              (fit_party_received ctBound κ _ fun _ h => by cases h; exact htbl c m hlu)]; rfl
        | none =>
          simp only [hlu, Option.map_some, AEReady1.resolve, SymmetricCipher.aeIdealOracle,
            ↓reduceIte, List.take_nil, decodeFixedLenOpt, runWith_norm, pmf_norm,
            decode_take_port aePartyPort (some (.received none))
              (fit_party_received ctBound κ _ fun _ h => by cases h)]; rfl

private theorem idealRed_step (E : SymmetricCipher) (ctBound : ℕ → ℕ) (κ : ℕ)
    (hct : E.CiphertextLengthLE κ (ctBound κ)) (k : List Bool) (hk : k ∈ (E.keyGen κ).eval.support)
    (q : Fin 2 × AEInput ⊕ RoutedNetQ 2 AEInput AENetQ) (s : AERedState × Unit)
    (hs : idealRedInv κ s) :
    (ProbOracleComp.runWith (idealRedHw E ctBound κ k)
        (aeExecWire.lowerQuery (aeReplyCap ctBound κ) q) s).map
        (fun (a, s') => (a, idealRedRep E κ k s')) =
      Machine.closeEval (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle q).run
        (idealRedRep E κ k s)) := by
  rcases s with ⟨st, ⟨⟩⟩
  rcases q with ⟨i, inp⟩ | rq
  · exact idealRed_step_party E ctBound κ k i inp st hs
  · have hk_len : k.length ≤ keyLenBound E κ := keyLenBound_ge E κ k hk
    refine Eq.trans ?_ (closeEval_execMachine_ideal_inr faeFixedLen (aeSim E) κ ∅ rq k _).symm
    rw [runWith_lowerQuery]
    simp only [idealRedHw, aeExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inr, Sum.elim_inr, StateT.run, aeReductionHandler, Decoder.decode_enc, idealRedRep,
      pmf_norm]
    rcases rq with ⟨i, inp⟩ | (⟨⟩ | c | ⟨⟩)
    · simp only [aeSim, aeSimOf, idealNetOracle_inl, faeFixedLen, fae, Finset.notMem_empty,
        ↓reduceIte, runWith_norm, pmf_norm, decode_take_port aeRealNetPort (.inl none)
          (fit_net_none ctBound κ _ (Or.inl rfl))]; rfl
    · cases hp : st.pending0 with
      | none => simp only [hp, aeSim, aeSimOf, AEState.backdoor, Option.map_none, StateT.run,
                  idealNetOracle_inr, faeFixedLen, fae, ProbComp.eval_pure, runWith_norm, pmf_norm,
                  decode_take_port aeRealNetPort (.inr none)
                    (fit_net_none ctBound κ _ (Or.inr rfl))]; rfl
      | some m =>
        have hmlen : m.length = κ := hs.1 m hp
        simp only [hmlen, beq_self_eq_true, ↓reduceIte, SymmetricCipher.aeIdealOracle,
          Bool.false_eq_true, aeSim, aeSimOf, AEState.backdoor, Option.map_some, hk_len,
          StateT.run, idealNetOracle_inr, faeFixedLen, fae, ProbComp.eval_pure, runWith_norm,
          pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
        have hclen := hct k hk (List.replicate κ false) List.length_replicate c hc
        simp only [List.take_of_length_le hclen,
          List.take_of_length_le (fit_net_some ctBound κ c hclen), Decoder.decode_enc]; rfl
    · simp only [aeSim, aeSimOf, AEState.backdoor, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        StateT.run, idealNetOracle_inr, faeFixedLen, fae, ProbComp.eval_pure, runWith_norm,
        pmf_norm, decode_take_port aeRealNetPort (.inr none)
          (fit_net_none ctBound κ _ (Or.inr rfl))]; rfl
    · simp only [aeSim, aeSimOf, Finset.not_nonempty_empty, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, faeFixedLen, fae, runWith_norm, pmf_norm,
        decode_take_port aeRealNetPort (.inr none) (fit_net_none ctBound κ _ (Or.inr rfl))]; rfl

/-- Ideal-world endpoint equality: `E.aeIdealGame (ucToAEAdversary ctBound A Z draw) κ` has the
exact same distribution as
`Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) ∅ Z) draw κ`. -/
theorem eval_aeIdealGame_ucToAEAdversary {Q R : Type} (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler) (κ : ℕ) :
    (E.aeIdealGame (ucToAEAdversary ctBound A Z draw) κ).eval =
      Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) ∅ Z) draw κ := by
  simp only [SymmetricCipher.aeIdealGame, ucToAEAdversary, Computational.sampled,
    runWith_norm, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun z _ => ?_
  rw [exec_compSim]; unfold exec; rw [SSP.eval_run_eq_runWith]
  let initS (k : List Bool) : (execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).State :=
    (k, { secParam := κ, anyCorrupt := false })
  have hinit : (execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).init.eval =
      (E.keyGen κ).eval.map initS := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      aeSim, aeSimOf, IdealFunctionality.toProtocol, faeFixedLen, fae,
      Finset.not_nonempty_empty, decide_false, initS, pmf_norm, PMF.map]
  rw [hinit, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hsim := ProbOracleComp.runWith_map_fst_of_invariant
    (fun q => ProbOracleComp.runWith (idealRedHw E ctBound κ k)
      (aeExecWire.lowerQuery (aeReplyCap ctBound κ) q))
    (fun q st => Machine.closeEval
      (((execMachine faeFixedLen.toProtocol (aeSim E) κ ∅).handle q).run st))
    (idealRedRep E κ k) (idealRedInv κ)
    (idealRed_preserve E ctBound κ (hct κ) k hk) (idealRed_step E ctBound κ (hct κ) k hk)
    (absorbAdversary ∅ A Z κ z) ({}, ())
    ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
  rw [← ProbOracleComp.runWith_simulate] at hsim
  exact hsim

/-! ### Main quantitative and computational UC theorems -/

/-- Tight, loss-free `1:1` quantitative advantage equality for `C = ∅`. -/
theorem advantage_uc_ae_eq_realIdealAE {Q R : Type} (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage (Computational.sampled (exec (aeProtocol E) A ∅ Z) draw κ)
        (Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) ∅ Z) draw κ) =
      Game.advantage
        (ProbComp.eval (E.aeRealGame (ucToAEAdversary ctBound A Z draw) κ))
        (ProbComp.eval (E.aeIdealGame (ucToAEAdversary ctBound A Z draw) κ)) := by
  rw [eval_aeRealGame_ucToAEAdversary E ctBound hct A Z draw κ,
    eval_aeIdealGame_ucToAEAdversary E ctBound hct A Z draw κ]

/-- Designated simulator witness in this library's static-corruption, single-session, pull-based,
uniform strict-PPT word-port UC model: `aeProtocol E` computationally UC-emulates
`faeFixedLen.toProtocol` via `compSim (aeSim E) A` whenever `E.RealIdealAE`. -/
theorem witness_aeProtocol {Q R : Type} (E : SymmetricCipher) (control : WordPort Q R)
    (hAE : E.RealIdealAE)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (hA : (aeSourceProfile control).Eligible control A) :
    Computational.Witness aePartyPort control (aeSourceProfile control) (aeTargetProfile Q R)
      (aeProtocol E) faeFixedLen.toProtocol A (compSim (aeSim E) A) where
  eligible := ⟨compSim_aeSim_isPPT E control A hA.1, trivial⟩
  carry _ _ hZ := ⟨hZ.1, trivial⟩
  close C Z hZ := by
    by_cases hC : C.Nonempty
    · exact Computational.Close.of_eval_eq (eval_exec_aeProtocol_of_nonempty E A hC Z)
    · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      subst hCe
      obtain ⟨ctBound, hctPoly, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
      intro draw hdraw
      have hInd := hAE (ucToAEAdversary ctBound A Z draw)
        (isOraclePPT_ucToAEAdversary control ctBound hctPoly A hA.1 Z hZ.1 (hZ.2 rfl) draw hdraw)
      simpa only [← advantage_uc_ae_eq_realIdealAE E ctBound hct A Z draw] using hInd

/-- Original computational UC realization theorem in this library's static-corruption,
single-session, pull-based, uniform strict-PPT word-port model (not [Canetti2020] ITM UC): any
`SymmetricCipher.RealIdealAE`-secure cipher (`[KatzLindell2020]`, §5.2.1, Definition 5.4) yields
`Computational.EmulatesOn` for `aeProtocol E` realizing `faeFixedLen` on `aeSourceProfile control`
to `aeTargetProfile Q R`. -/
theorem emulatesOn_aeProtocol {Q R : Type} (E : SymmetricCipher) (control : WordPort Q R)
    (hAE : E.RealIdealAE) :
    Computational.EmulatesOn aePartyPort control (aeSourceProfile control) (aeTargetProfile Q R)
      (aeProtocol E) faeFixedLen.toProtocol :=
  fun A hA => ⟨compSim (aeSim E) A, witness_aeProtocol E control hAE A hA⟩

/-- End-to-end non-vacuous PRF instantiation of `emulatesOn_aeProtocol`: combining
`emulatesOn_aeProtocol` with `authenticatedEncryption_prfEncryptThenMAC` (Encrypt-then-MAC AE
security, [BonehShoup2023], Theorem 9.2), any uniform `PseudorandomFunction family` yields a
concrete protocol `aeProtocol (prfEncryptThenMAC ...)` computationally UC-emulating `faeFixedLen`
in this library's word-port UC model. -/
theorem emulatesOn_prfEncryptThenMAC {Q R : Type}
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    (control : WordPort Q R) :
    Computational.EmulatesOn aePartyPort control (aeSourceProfile control) (aeTargetProfile Q R)
      (aeProtocol (prfEncryptThenMAC family hprf.polyTime hprf.length_eq))
      faeFixedLen.toProtocol :=
  emulatesOn_aeProtocol _ control hprf.authenticatedEncryption_prfEncryptThenMAC.realIdealAE

end Cslib.Crypto.Protocols.UC
