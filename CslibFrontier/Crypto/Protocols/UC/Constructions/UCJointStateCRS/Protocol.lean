/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Defs
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Binding
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Joint-State UC Multi-Session Dual-Mode DDH Commitment: Reduction and Completeness

This module proves the execution and completeness properties of `jucCRSProtocol F d m`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCJointStateCRS/Defs.lean`), multiplexing `m`
commitment sessions of one committer `0` and one receiver `1` over a single shared copy of
`fcrs 2 (crsSample F d)` ([CanettiRabin2003], [CanettiFischlin2001], [Canetti2020]):

1. **Per-activation call budgets** (`jucCRSHybridAt_isBounded`, `jucCRSProtocol_isBounded`):
   explicit oracle-call and coin-flip budgets in terms of `κ` and the binary length of
   `F.order (d κ)`, independent of the session count `m`.
2. **Fixed-CRS reduction** (`eval_exec_jucCRSProtocol_eq_fixedCRS`): evaluating
   `corruptRouter C (jucCRSProtocol F d m κ C)` against any environment program is identically
   distributed to drawing one single `crs ← crsSample F d κ` and running
   `jucFixedCRSMachine F (d κ) m crs κ C` across all `m` sessions.
3. **Two-phase multi-session honest completeness** (`honestJucCRSEnv`,
   `eval_exec_jucCRS_honestEnv`): for arbitrary `m : ℕ` and arbitrary bit vector
   `bits : Fin m → Bool`, committing and delivering all `m` sessions first under the single shared
   CRS and then opening and delivering all `m` sessions outputs `true` with probability `1` for the
   specific honest environment `honestJucCRSEnv`, `dummyAdversary`, and empty corruption set
   `C = ∅`.

## Model boundary

Every result here holds in this library's static-corruption, pull-based UC port model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`,
`CslibFrontier/Crypto/Protocols/UC/JointState.lean`, #8377) with a fixed session count `m`, one
committer `0`, one receiver `1`, one static corruption set `C` shared across all `m` sessions,
selected-slot `0 → 1` channel checks matching honest committer `0`'s recorded commitment/opening,
and approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`). Fixing the committer and
corruption set across sessions establishes the scope of the construction, while
`eval_exec_jucCRS_honestEnv` proves certain acceptance only for the specific honest environment
`honestJucCRSEnv`, `dummyAdversary`, and `C = ∅`. Because the underlying commitment is malleable,
neither gives a shared-CRS security result or proves that CRS reuse is safe. No hiding bound,
computational binding probability bound, or `Computational.EmulatesOn` UC realization of
`fcom.multiSession (Fin m)` is proved here; the shared-CRS realization objective remains open
under #8377 and #5293.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JointStateCRS.honestCommitSessions`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.honestOpenSessions`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.honestJucCRSEnv`: two-phase honest multi-session
  environment committing all `m` sessions before opening them.

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSHybridAt_isBounded`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocol_isBounded`: explicit per-activation call
  budgets independent of `m`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.eval_exec_jucCRSProtocol_eq_fixedCRS`: factoring out
  the single shared `crsSample` draw across all `m` sessions.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.eval_exec_jucCRS_honestEnv`: two-phase `m`-session
  honest completeness (`PMF.pure true`).

## References

* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO 2003,
  LNCS 2729: multi-session extensions and universal composition with joint state.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: CRS model
  ($\mathcal{F}_{\mathrm{crs}}$) and Section 2.2, Figure 2 ($\mathcal{F}_{\mathrm{com}}$, p. 10 in
  Cryptology ePrint Archive, Report 2001/055).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC CRSCommitmentInternal

/-! ### Per-activation call-budget bounds -/

/-- `crsSample F d κ` makes three independent `F.sampleExp` draws. -/
private theorem crsSample_isQueryBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (crsSample F d κ).IsQueryBounded
      (3 * (κ + (Turing.MultiTapeTM.encNat (F.order (d κ))).length)) := by
  have hs := F.sampleExp_isQueryBounded κ (d κ)
  unfold crsSample
  exact (hs.bind fun _ => hs.bind fun _ => hs.bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Every activation of `crsCommitHybridAt F desc κ C` makes at most
`κ + |encNat (F.order desc)| + 1` calls (one `fcrs` query plus at most one `F.sampleExp` draw). -/
private theorem crsCommitHybridAt_isBounded (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (crsCommitHybridAt F desc κ C).IsBounded
      (κ + (Turing.MultiTapeTM.encNat (F.order desc)).length + 1) := by
  set w := κ + (Turing.MultiTapeTM.encNat (F.order desc)).length
  have hq1 : ∀ {α : Type} (i : Fin 2)
      (k : (partySpec 2 Unit CRSTriple) (i, ()) → ProbOracleComp (partySpec 2 Unit CRSTriple) α),
      (∀ r, OracleComp.IsQueryBounded (k r) w) →
      OracleComp.IsQueryBounded
        (ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (i, ()) >>= k) (w + 1) :=
    fun i k hk =>
      ((OracleComp.IsCostBounded.query (Sum.inr (i, ()))).bind hk).mono (by omega)
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q st => ?_⟩
  rcases q with ⟨i, inp⟩ | nq
  · dsimp only [crsCommitHybridAt, StateT.run]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · cases inp with
      | commit b =>
        cases st.1 with
        | idle =>
          dsimp only
          refine hq1 0 _ fun r => ?_
          cases r with
          | none => exact OracleComp.IsCostBounded.pure _ _
          | some _ =>
            exact ((Machine.isQueryBounded_sample (F.sampleExp_isQueryBounded κ desc)).bind
              fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | committed _ _ | opened _ _ => exact OracleComp.IsCostBounded.pure _ _
      | openCom => cases st.1 <;> exact OracleComp.IsCostBounded.pure _ _
      | query => exact OracleComp.IsCostBounded.pure _ _
    · cases inp <;> cases st.2 <;> exact OracleComp.IsCostBounded.pure _ _
  · cases nq with
    | readCommit | readOpen =>
      dsimp only [crsCommitHybridAt, StateT.run]
      cases st.1 <;> exact OracleComp.IsCostBounded.pure _ _
    | deliverCommit _ =>
      dsimp only [crsCommitHybridAt, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
      · exact OracleComp.IsCostBounded.pure _ _
      · cases st.2 with
        | waiting =>
          by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
          · exact OracleComp.IsCostBounded.pure _ _
          · cases st.1 <;> first
              | exact OracleComp.IsCostBounded.pure _ _
              | (dsimp only; split_ifs <;> exact OracleComp.IsCostBounded.pure _ _)
        | committed _ | opened _ => exact OracleComp.IsCostBounded.pure _ _
    | deliverOpen o =>
      dsimp only [crsCommitHybridAt, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
      · exact OracleComp.IsCostBounded.pure _ _
      · cases st.2 with
        | waiting | opened _ => exact OracleComp.IsCostBounded.pure _ _
        | committed _ =>
          dsimp only
          split_ifs
          · refine hq1 1 _ fun r => ?_
            cases r with
            | none => exact OracleComp.IsCostBounded.pure _ _
            | some _ => dsimp only; split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
          · exact OracleComp.IsCostBounded.pure _ _

/-- Every activation of `jucCRSHybridAt F desc m κ C` makes at most
`κ + |encNat (F.order desc)| + 1` calls (one `fcrs` query plus at most one `F.sampleExp` draw),
independent of the session count `m`. -/
theorem jucCRSHybridAt_isBounded (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) :
    (jucCRSHybridAt F desc m κ C).IsBounded
      (κ + (Turing.MultiTapeTM.encNat (F.order desc)).length + 1) := by
  have hb := crsCommitHybridAt_isBounded F desc κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q st => ?_⟩
  rcases q with ⟨i, req⟩ | ⟨j, cq⟩
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (hb.2 (.inl (i, req.input)) (st req.ssid).toPair)
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hb.2 (.inr cq) (st j).toPair)

/-- Composing `jucCRSHybrid F d m` with the single shared `fcrs 2 (crsSample F d)` has explicit
per-activation call budget independent of `m`. -/
theorem jucCRSProtocol_isBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) :
    let w := κ + (Turing.MultiTapeTM.encNat (F.order (d κ))).length
    (jucCRSProtocol F d m κ C).IsBounded ((w + 2) * (3 * w + 1) + 3 * w) :=
  (isBounded_hybridWrap (jucCRSHybridAt_isBounded F (d κ) m κ C)).comp
    (isBounded_routeCorrupt C (fcrs_isBounded (crsSample_isQueryBounded F d κ) C))

/-! ### Fixed-CRS multi-session reduction -/

private def jucFixedCRSInv (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (crs₀ : CRSTriple) (st : JucCRSState m × CRSTriple) : Prop :=
  st.2 = crs₀ ∧ ∀ j : Fin m, fixedCRSInv F desc crs₀ ((st.1 j).toPair, crs₀)

private theorem closeEval_jucCRSReal_inl_of_mem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (req : SubSessionInput (Fin m) CommitmentInput) (st : JucCRSState m) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (jucCRSProtocol F d m κ C)).handle
        (.inl (i, req))).run (st, crs)) = PMF.pure (none, (st, crs)) := by
  uc_norm [corruptRouter_handle_inl_of_mem _ _ hi]

private theorem closeEval_jucCRSReal_inr_inl (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (req : SubSessionInput (Fin m) CommitmentInput) (st : JucCRSState m) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (jucCRSProtocol F d m κ C)).handle
        (.inr (.inl (i, req)))).run (st, crs)) = PMF.pure (.inl none, (st, crs)) := by
  by_cases hi : i ∈ C
  · uc_norm [corruptRouter_handle_inr_inl_of_mem C _ hi]
    uc_norm [jucCRSProtocol, compose, Machine.comp, hybridWrap, jucCRSHybrid, jucCRSHybridAt,
      crsCommitHybridAt, JucCRSSlot.toPair, JucCRSSlot.ofPair, hi, ↓reduceIte, StateT.run,
      Function.update_eq_self]
  · uc_norm [corruptRouter_handle_inr_inl_of_notMem C _ hi]

private theorem jucCRSProtocol_init_eval (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (jucCRSProtocol F d m κ C)).init.eval =
      (crsSample F d κ).eval.map fun crs => (JucCRSState.empty m, crs) := by
  uc_norm [corruptRouter, jucCRSProtocol, compose, Machine.comp, hybridWrap, jucCRSHybrid,
    jucCRSHybridAt, fcrs, IdealFunctionality.toProtocol, PMF.map]

private theorem jucFixedCRS_lift_step {α β : Type} {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {m κ : ℕ} {C : Finset (Fin 2)} {crs₀ : CRSTriple}
    {j : Fin m} {st : JucCRSState m}
    (hst : ∀ k, fixedCRSInv F (d κ) crs₀ ((st k).toPair, crs₀))
    (fOut : α → β)
    {p : ProbOracleComp (partySpec 2 Unit CRSTriple)
      (α × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState))}
    {q : ProbOracleComp OracleSpec.empty
      (β × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState))}
    (h : (∀ reply s' crs', ((reply, s'), crs') ∈ (evalFcrs (crsSample F d) κ C p crs₀).support →
        fixedCRSInv F (d κ) crs₀ (s', crs')) ∧
      (evalFcrs (crsSample F d) κ C p crs₀).map (fun x => (fOut x.1.1, x.1.2)) =
        Machine.closeEval q) :
    (∀ a st', (a, st') ∈ ((evalFcrs (crsSample F d) κ C
        ((fun x => (x.1, Function.update st j (JucCRSSlot.ofPair x.2))) <$> p) crs₀).map
          fun ((reply, s'), crs') => (fOut reply, (s', crs'))).support →
      jucFixedCRSInv F (d κ) crs₀ st') ∧
    (((evalFcrs (crsSample F d) κ C
        ((fun x => (x.1, Function.update st j (JucCRSSlot.ofPair x.2))) <$> p) crs₀).map
          fun ((reply, s'), crs') => (fOut reply, (s', crs'))).map
            fun (a, s') => (a, s'.1)) =
      Machine.closeEval
        ((fun x => (x.1, Function.update st j (JucCRSSlot.ofPair x.2))) <$> q) := by
  rw [evalFcrs_map]
  refine ⟨fun _ _ hp => ?_, ?_⟩
  · rw [PMF.map_comp, PMF.mem_support_map_iff] at hp
    rcases hp with ⟨⟨⟨reply, s'⟩, crs'⟩, hs, hEq⟩
    dsimp only [Function.comp_def, Prod.map] at hEq
    cases hEq
    have hs' := h.1 reply s' crs' hs
    refine ⟨hs'.1, fun j' => ?_⟩
    by_cases hjj : j' = j
    · subst hjj; simp only [Function.update_self]; exact ⟨rfl, hs'.2⟩
    · simp only [Function.update_of_ne hjj]; exact hst j'
  · rw [Machine.closeEval_map, ← h.2]
    simp only [PMF.map_comp, Function.comp_def, Prod.map]

private theorem fixedCRS_step_party (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m κ : ℕ)
    (C : Finset (Fin 2)) (x s t : ℕ) (i : Fin 2)
    (req : SubSessionInput (Fin m) CommitmentInput) (st : JucCRSState m)
    (hinv : jucFixedCRSInv F (d κ) (crsOfExponents F (d κ) x s t)
      (st, crsOfExponents F (d κ) x s t)) :
    let crs₀ := crsOfExponents F (d κ) x s t
    let MReal := corruptRouter C (jucCRSProtocol F d m κ C)
    (∀ a st', (a, st') ∈ (Machine.closeEval ((MReal.handle (.inl (i, req))).run (st, crs₀))).support
      → jucFixedCRSInv F (d κ) crs₀ st') ∧
    (Machine.closeEval ((MReal.handle (.inl (i, req))).run (st, crs₀))).map
        (fun (a, st') => (a, st'.1)) =
      Machine.closeEval
        (((jucFixedCRSMachine F (d κ) m crs₀ κ C).handle (.inl (i, req))).run st) := by
  intro crs₀ MReal
  by_cases hi : i ∈ C
  · rw [show Machine.closeEval ((MReal.handle (.inl (i, req))).run (st, crs₀)) = _ from
      closeEval_jucCRSReal_inl_of_mem F d m κ hi req st crs₀]
    simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, hi, ↓reduceIte,
      StateT.run, map_pure, JucCRSSlot.toPair, JucCRSSlot.ofPair, Function.update_eq_self]
    exact Machine.closeEval_pure_step hinv rfl
  · rw [show Machine.closeEval ((MReal.handle (.inl (i, req))).run (st, crs₀)) = _ from
      closeEval_corruptRouter_compose_fcrs_inl_of_notMem (jucCRSHybrid F d m) (crsSample F d) κ hi
        req st crs₀]
    have h := fixedCRS_step_party_notMem F d κ C x s t hi req.input (st req.ssid).toPair
      (hinv.2 req.ssid)
    dsimp only [jucCRSHybridAt, jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachine,
      StateT.run]
    exact jucFixedCRS_lift_step hinv.2 id h

private theorem fixedCRS_step_channel (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m κ : ℕ)
    (C : Finset (Fin 2)) (crs₀ : CRSTriple)
    (hclamp : clampCRS (F.elemLenBound (d κ)) crs₀ = crs₀)
    (nq : JucCRSNetQ m) (st : JucCRSState m)
    (hinv : jucFixedCRSInv F (d κ) crs₀ (st, crs₀)) :
    let MReal := corruptRouter C (jucCRSProtocol F d m κ C)
    (∀ a st', (a, st') ∈ (Machine.closeEval
        ((MReal.handle (.inr (.inr (.inl nq)))).run (st, crs₀))).support →
      jucFixedCRSInv F (d κ) crs₀ st') ∧
    (Machine.closeEval ((MReal.handle (.inr (.inr (.inl nq)))).run (st, crs₀))).map
        (fun (a, st') => (a, st'.1)) =
      Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ C).handle
        (.inr (.inr (.inl nq)))).run st) := by
  intro MReal
  rcases nq with ⟨j, cq⟩
  rw [show Machine.closeEval ((MReal.handle (.inr (.inr (.inl ⟨j, cq⟩)))).run (st, crs₀)) = _ from
    closeEval_corruptRouter_compose_fcrs_net (jucCRSHybrid F d m) (crsSample F d) κ C ⟨j, cq⟩
      st crs₀]
  have h := CRSCommitmentInternal.fixedCRS_step_channel F d κ C crs₀ hclamp cq (st j).toPair
    (hinv.2 j)
  dsimp only [jucCRSHybridAt, jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachine,
    StateT.run]
  exact jucFixedCRS_lift_step hinv.2
    (fun r => (.inr (.inl r) : RoutedNetR CommitmentOutput CRSCommitFullNetR)) h

/-- Evaluating `corruptRouter C (jucCRSProtocol F d m κ C)` against any environment program is
identically distributed to sampling one single shared CRS via `crsSample F d κ` and running
`jucFixedCRSMachine F (d κ) m crs κ C` across all `m` sessions. -/
theorem eval_exec_jucCRSProtocol_eq_fixedCRS {α : Type} (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (JucCRSExecSpec m) α) :
    ((corruptRouter C (jucCRSProtocol F d m κ C)).run prog).eval =
      (crsSample F d κ).eval.bind fun crs =>
        ((jucFixedCRSMachine F (d κ) m crs κ C).run prog).eval := by
  let MReal := corruptRouter C (jucCRSProtocol F d m κ C)
  rw [SSP.eval_run_eq_runWith MReal prog, jucCRSProtocol_init_eval]
  uc_norm
  refine PMF.bind_congr_on_support (crsSample F d κ).eval _ _ fun crs hcrs => ?_
  rcases mem_support_crsSample hcrs with ⟨x, s, t, rfl⟩
  let crs₀ := crsOfExponents F (d κ) x s t
  rw [SSP.eval_run_eq_runWith_of_pure_init (jucFixedCRSMachine F (d κ) m crs₀ κ C)
    (JucCRSState.empty m) (ProbComp.eval_pure _)]
  have hclamp : clampCRS (F.elemLenBound (d κ)) crs₀ = crs₀ := clampCRS_crsOfExponents _ _ x s t
  let f₁ := fun q st => Machine.closeEval ((MReal.handle q).run st)
  let f₂ := fun q st =>
    Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ C).handle q).run st)
  suffices hstep : ∀ q st, jucFixedCRSInv F (d κ) crs₀ st →
      (∀ a st', (a, st') ∈ (f₁ q st).support → jucFixedCRSInv F (d κ) crs₀ st') ∧
      (f₁ q st).map (fun (a, st') => (a, st'.1)) = f₂ q st.1 from
    ProbOracleComp.runWith_map_fst_of_invariant f₁ f₂ Prod.fst (jucFixedCRSInv F (d κ) crs₀)
      (fun q st hs => (hstep q st hs).1) (fun q st hs => (hstep q st hs).2)
      prog (JucCRSState.empty m, crs₀) ⟨rfl, fun _ => ⟨rfl, trivial⟩⟩
  intro q ⟨st, crs'⟩ ⟨hcrs', hst⟩
  subst hcrs'; dsimp only [f₁, f₂, MReal]
  rcases q with ⟨i, req⟩ | ⟨⟨i, req⟩ | ⟨nq | cq⟩⟩
  · exact fixedCRS_step_party F d m κ C x s t i req st ⟨rfl, hst⟩
  · exact (closeEval_jucCRSReal_inr_inl F d m κ C i req st crs₀).symm ▸
      Machine.closeEval_pure_step ⟨rfl, hst⟩ rfl
  · exact fixedCRS_step_channel F d m κ C crs₀ hclamp nq st ⟨rfl, hst⟩
  · refine (closeEval_corruptRouter_compose_fcrs_sub (jucCRSHybrid F d m) (crsSample F d) κ C
      cq st crs₀).symm ▸ ?_
    rcases cq with ⟨i, ⟨⟩⟩ | ⟨⟩
    · by_cases hi : i ∈ C <;>
        (simp only [hi, ↓reduceIte, jucFixedCRSMachine, jucFixedCRSMachineWith, hclamp, StateT.run]
         exact Machine.closeEval_pure_step ⟨rfl, hst⟩ rfl)
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, hclamp, StateT.run]
      exact Machine.closeEval_pure_step ⟨rfl, hst⟩ rfl

/-- Factor out `(x, s, t)` CRS sampling from real `jucCRSProtocol` execution. -/
theorem eval_exec_jucCRSProtocol_eq_bind_exponents {α : Type} (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (JucCRSExecSpec m) α) :
    ((corruptRouter C (jucCRSProtocol F d m κ C)).run prog).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            ((jucFixedCRSMachine F (d κ) m (crsOfExponents F (d κ) x s t) κ C).run prog).eval := by
  uc_norm [eval_exec_jucCRSProtocol_eq_fixedCRS, crsSample, crsOfExponents, F.smul_encode]

/-! ### Two-phase multi-session honest completeness -/

/-- Phase 1 of the two-phase honest multi-session environment: for every session `j` in the input
list, instructs honest committer `0` to commit to `bits j`, reads and delivers the commitment to
receiver `1`, and checks that `1` outputs `some .receipt`. -/
@[expose] def honestCommitSessions {m : ℕ} (bits : Fin m → Bool) :
    List (Fin m) → ProbOracleComp (JucCRSExecSpec m) Bool
  | [] => pure true
  | j :: rest => do
    let _ ← queryParty (0 : Fin 2) ⟨j, .commit (bits j)⟩
    let rCom ← queryAdv (.inr (.inl ⟨j, .readCommit⟩))
    match rCom with
    | .inr (.inl (.commitMsg (some c))) =>
      let _ ← queryAdv (.inr (.inl ⟨j, .deliverCommit c⟩))
      let recOut ← queryParty (1 : Fin 2) ⟨j, .query⟩
      let okRest ← honestCommitSessions bits rest
      return decide (recOut = some .receipt) && okRest
    | _ => return false

/-- Phase 2 of the two-phase honest multi-session environment: for every session `j` in the input
list, instructs honest committer `0` to open session `j`, reads and delivers the opening to receiver
`1`, and checks that `1` outputs `some (.opened (bits j))`. -/
@[expose] def honestOpenSessions {m : ℕ} (bits : Fin m → Bool) :
    List (Fin m) → ProbOracleComp (JucCRSExecSpec m) Bool
  | [] => pure true
  | j :: rest => do
    let _ ← queryParty (0 : Fin 2) ⟨j, .openCom⟩
    let rOpen ← queryAdv (.inr (.inl ⟨j, .readOpen⟩))
    match rOpen with
    | .inr (.inl (.openMsg (some o))) =>
      let _ ← queryAdv (.inr (.inl ⟨j, .deliverOpen o⟩))
      let openOut ← queryParty (1 : Fin 2) ⟨j, .query⟩
      let okRest ← honestOpenSessions bits rest
      return decide (openOut = some (.opened (bits j))) && okRest
    | _ => return false

/-- Two-phase honest multi-session environment for `jucCRSProtocol F d m`: commits and delivers
all `m` sessions `List.finRange m` under the single shared CRS first, then opens and delivers all
`m` sessions, returning `true` iff every session produces `some .receipt` followed by
`some (.opened (bits j))`. -/
@[expose] def honestJucCRSEnv (m : ℕ) (bits : Fin m → Bool) :
    Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR := fun _ _ => do
  let okCommit ← honestCommitSessions bits (List.finRange m)
  let okOpen ← honestOpenSessions bits (List.finRange m)
  return okCommit && okOpen

private def committedSlotOK (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs₀ : CRSTriple)
    (b : Bool) (slot : JucCRSSlot) : Prop :=
  ∃ r : ℕ, r < F.order desc ∧
    let c := dualModeCommit F desc crs₀ b r
    slot = { committer := .committed c { bit := b, rand := r }, receiver := .committed c }

private theorem runWith_honestCommitSessions_cons (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) (x s t : ℕ) (bits : Fin m → Bool) (j : Fin m) (rest : List (Fin m))
    (st : JucCRSState m) (hstj : st j = {}) :
    let crs₀ := crsOfExponents F (d κ) x s t
    let f : ∀ q, JucCRSState m → PMF (JucCRSExecSpec m q × JucCRSState m) :=
      fun q st => Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ ∅).handle q).run st)
    ProbOracleComp.runWith f (honestCommitSessions bits (j :: rest)) st =
      (F.sampleExp κ (d κ)).eval.bind fun r =>
        let r' := r % F.order (d κ)
        let c := dualModeCommit F (d κ) crs₀ (bits j) r'
        ProbOracleComp.runWith f (honestCommitSessions bits rest)
          (Function.update st j
            { committer := .committed c { bit := bits j, rand := r' }
              receiver := .committed c }) := by
  intro crs₀ f
  have hclamp : clampCRS (F.elemLenBound (d κ)) crs₀ = crs₀ := clampCRS_crsOfExponents _ _ x s t
  uc_norm [honestCommitSessions, queryParty, runWith_norm, f, jucFixedCRSMachine,
    jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run, hstj, JucCRSSlot.toPair,
    JucCRSSlot.ofPair, Finset.notMem_empty, ↓reduceIte, hclamp]
  refine congrArg _ (funext fun r => ?_)
  have hlen := length_dualModeCommit_le F (d κ) x s t (bits j) (r % F.order (d κ))
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hc :
      ({ c₁ := clampWord (F.elemLenBound (d κ))
            (dualModeCommit F (d κ) crs₀ (bits j) (r % F.order (d κ))).c₁
         c₂ := clampWord (F.elemLenBound (d κ))
            (dualModeCommit F (d κ) crs₀ (bits j) (r % F.order (d κ))).c₂ } : CRSCommitMsg) =
        dualModeCommit F (d κ) crs₀ (bits j) (r % F.order (d κ)) := by
    rw [clampWord_of_le hlen.1, clampWord_of_le hlen.2]
  uc_norm [queryAdv, queryParty, runWith_norm, f, jucFixedCRSMachine, jucFixedCRSMachineWith,
    fixedCRSMachineWith, StateT.run, Function.update_self, Function.update_idem,
    JucCRSSlot.toPair, JucCRSSlot.ofPair, Finset.notMem_empty, h10, hc, ↓reduceIte,
    decide_true, Bool.true_and, Prod.mk.eta]

private theorem runWith_honestCommitSessions_support (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) (x s t : ℕ) (bits : Fin m → Bool) :
    let crs₀ := crsOfExponents F (d κ) x s t
    let f : ∀ q, JucCRSState m → PMF (JucCRSExecSpec m q × JucCRSState m) :=
      fun q st => Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ ∅).handle q).run st)
    ∀ (js : List (Fin m)), js.Nodup → ∀ (st : JucCRSState m), (∀ j ∈ js, st j = {}) →
      ∀ ok st', (ok, st') ∈ (ProbOracleComp.runWith f (honestCommitSessions bits js) st).support →
        ok = true ∧ (∀ j ∈ js, committedSlotOK F (d κ) crs₀ (bits j) (st' j)) ∧
          (∀ j ∉ js, st' j = st j) := by
  intro crs₀ f js
  induction js with
  | nil =>
    intro _ st _ ok st' hp
    simp only [honestCommitSessions, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨rfl, (fun _ h => by cases h), fun _ _ => rfl⟩
  | cons j rest ih =>
    intro hnod st hempty ok st' hp
    obtain ⟨hjNotMem, hnodRest⟩ := List.nodup_cons.mp hnod
    have hstj : st j = {} := hempty j (List.mem_cons_self ..)
    rw [runWith_honestCommitSessions_cons F d κ x s t bits j rest st hstj,
      PMF.mem_support_bind_iff] at hp
    rcases hp with ⟨r, _, hp⟩
    let r' := r % F.order (d κ)
    let c := dualModeCommit F (d κ) crs₀ (bits j) r'
    let st₁ := Function.update st j
      { committer := .committed c { bit := bits j, rand := r' }, receiver := .committed c }
    have hempty₁ : ∀ k ∈ rest, st₁ k = {} := fun k hk => by
      have hkj : k ≠ j := fun heq => hjNotMem (heq ▸ hk)
      simp only [st₁, Function.update_of_ne hkj]
      exact hempty k (List.mem_cons_of_mem j hk)
    obtain ⟨hokR, hcommRest, hotherRest⟩ := ih hnodRest st₁ hempty₁ ok st' hp
    refine ⟨hokR, fun k hk => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk'
      · rw [hotherRest k hjNotMem]
        exact ⟨r', Nat.mod_lt r (NeZero.pos _), by simp only [st₁, Function.update_self, c]⟩
      · exact hcommRest k hk'
    · have hkj : k ≠ j := fun heq => hk (heq ▸ List.mem_cons_self ..)
      have hkNotRest : k ∉ rest := fun h => hk (List.mem_cons_of_mem j h)
      rw [hotherRest k hkNotRest]; simp only [st₁, Function.update_of_ne hkj]

private theorem runWith_honestOpenSessions_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) (x s t : ℕ) (bits : Fin m → Bool) :
    let crs₀ := crsOfExponents F (d κ) x s t
    let f : ∀ q, JucCRSState m → PMF (JucCRSExecSpec m q × JucCRSState m) :=
      fun q st => Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ ∅).handle q).run st)
    ∀ (js : List (Fin m)), js.Nodup → ∀ (st : JucCRSState m),
      (∀ j ∈ js, committedSlotOK F (d κ) crs₀ (bits j) (st j)) →
      (ProbOracleComp.runWith f (honestOpenSessions bits js) st).map Prod.fst = PMF.pure true := by
  intro crs₀ f js
  have hclamp : clampCRS (F.elemLenBound (d κ)) crs₀ = crs₀ := clampCRS_crsOfExponents _ _ x s t
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  induction js with
  | nil =>
    intro _ st _
    simp only [honestOpenSessions, ProbOracleComp.runWith_pure, PMF.pure_map]
  | cons j rest ih =>
    intro hnod st hcomm
    obtain ⟨hjNotMem, hnodRest⟩ := List.nodup_cons.mp hnod
    obtain ⟨r, hr, hstj⟩ := hcomm j (List.mem_cons_self ..)
    let c := dualModeCommit F (d κ) crs₀ (bits j) r
    have hrmod : r % F.order (d κ) = r := Nat.mod_eq_of_lt hr
    have hver : dualModeVerify F (d κ) crs₀ c { bit := bits j, rand := r } = true :=
      dualModeVerify_dualModeCommit F (d κ) crs₀ (bits j) hr
    let st₁ := Function.update st j
      { committer := .opened c { bit := bits j, rand := r }, receiver := .opened (bits j) }
    have hstep : ProbOracleComp.runWith f (honestOpenSessions bits (j :: rest)) st =
        ProbOracleComp.runWith f (honestOpenSessions bits rest) st₁ := by
      uc_norm [honestOpenSessions, queryParty, queryAdv, runWith_norm, f, jucFixedCRSMachine,
        jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run, hstj, JucCRSSlot.toPair,
        JucCRSSlot.ofPair, Function.update_self, Function.update_idem, hrmod, hclamp, hver,
        Finset.notMem_empty, h10, ↓reduceIte, decide_false, decide_true, Bool.false_or,
        Bool.true_and, Prod.mk.eta, st₁, c]
    have hcomm₁ : ∀ k ∈ rest, committedSlotOK F (d κ) crs₀ (bits k) (st₁ k) := fun k hk => by
      have hkj : k ≠ j := fun heq => hjNotMem (heq ▸ hk)
      simp only [st₁, Function.update_of_ne hkj]
      exact hcomm k (List.mem_cons_of_mem j hk)
    rw [hstep]
    exact ih hnodRest st₁ hcomm₁

/-- Two-phase `m`-session honest completeness: committing and delivering all `m` sessions for
arbitrary `bits : Fin m → Bool` under the single shared `fcrs`, then opening and delivering all `m`
sessions, outputs `true` with probability `1` for `honestJucCRSEnv`, `dummyAdversary`, and
`C = ∅` (certain acceptance for this specific execution, not a shared-CRS security theorem). -/
theorem eval_exec_jucCRS_honestEnv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : ℕ) (bits : Fin m → Bool) (κ : ℕ) (z : List Bool) :
    (exec (jucCRSProtocol F d m) (dummyAdversary 2 _ _) ∅ (honestJucCRSEnv m bits) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, eval_exec_jucCRSProtocol_eq_fixedCRS]
  suffices h : ∀ crs ∈ (crsSample F d κ).eval.support,
      ((jucFixedCRSMachine F (d κ) m crs κ ∅).run (honestJucCRSEnv m bits κ z)).eval =
        PMF.pure true by
    rw [PMF.bind_congr_on_support _ _ _ h, PMF.bind_const]
  intro crs hcrs
  rcases mem_support_crsSample hcrs with ⟨x, s, t, rfl⟩
  let crs₀ := crsOfExponents F (d κ) x s t
  let f : ∀ q, JucCRSState m → PMF (JucCRSExecSpec m q × JucCRSState m) :=
    fun q st => Machine.closeEval (((jucFixedCRSMachine F (d κ) m crs₀ κ ∅).handle q).run st)
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (JucCRSState.empty m) (ProbComp.eval_pure _)]
  change (ProbOracleComp.runWith f (honestJucCRSEnv m bits κ z) (JucCRSState.empty m)).map
      Prod.fst = PMF.pure true
  uc_norm [honestJucCRSEnv, runWith_norm]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨okC, st₁⟩ hp => ?_).trans (PMF.bind_const _ _)
  obtain ⟨rfl, hcomm, _⟩ := runWith_honestCommitSessions_support F d κ x s t bits
    (List.finRange m) (List.nodup_finRange m) (JucCRSState.empty m) (fun _ _ => rfl) okC st₁ hp
  uc_norm [runWith_norm, Bool.true_and, ← PMF.bind_pure_comp]
  exact runWith_honestOpenSessions_eq F d κ x s t bits (List.finRange m)
    (List.nodup_finRange m) st₁ hcomm

end Cslib.Crypto.Protocols.UC.JointStateCRS
