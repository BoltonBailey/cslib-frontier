/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Steps

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Shared Hop 1 Normalization for UC Sigma Zero-Knowledge

Internal proof machinery for `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`:

* Shared Hop 1 (`Real → RealNorm`, exact `0` error): pre-commits the Sigma response using the
  committed challenge stored inside `fcomVal`, yielding `runWith_real_eq_realNorm`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.ZKProverNormState`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.RealNormState`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.ensureProverCommitNormPMF`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.ensureProverRespNormVal`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.realNormStep`.

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.runWith_real_eq_realNorm`.
-/

open Cslib.Crypto.Protocols.UC

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

section Helpers

/-! ### Private commitment-state invariant -/

private def fcomValid {E : Type} : ValComState E → Prop
  | .idle => True
  | .active _ ph => ph.openDelivered = true → ph.opened = true ∧ ph.recDelivered = true

public section

/-! ### Shared Hop 1 (`Real → RealNorm`, exact `0` error for any `C` with `0 ∉ C`) -/

/-- Normalized prover state storing the pre-computed Sigma response `z` instead of internal
commitment randomness `st`. -/
inductive ZKProverNormState (W X T Z : Type) : Type
  /-- No valid `(x, w)` has been received yet. -/
  | idle
  /-- Received a valid `(x, w)` and waiting for the commitment receipt from `fcomVal`. -/
  | ready (x : X) (w : W)
  /-- Generated `(t, z)` for the committed challenge and ready to deliver `(x, t)` and later `z`.
  -/
  | sentCommitNorm (x : X) (t : T) (z : Z)
  /-- Delivered the response `z`. -/
  | sentResp (x : X) (t : T) (z : Z)

/-- Joint state of the normalized real-world oracle `realNormStep`. -/
abbrev RealNormState (W X T E Z : Type) : Type :=
  (ZKProverNormState W X T Z × ZKVerifierState X T E) × ValComState E

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

/-- Normalized prover commitment step sampling `(t, z)` directly from `(cfg.proto κ).transcript`.
-/
@[expose] noncomputable def ensureProverCommitNormPMF (κ : ℕ)
    (p : ZKProverNormState W X T Z) (fc : ValComState E) :
    PMF (Option (X × T) × ZKProverNormState W X T Z) :=
  match p with
  | .ready x w =>
    match fc with
    | .active e ph =>
      if ph.recDelivered then
        ((cfg.proto κ).transcript w x e).map fun tz =>
          (some (x, tz.1), .sentCommitNorm x tz.1 tz.2)
      else PMF.pure (none, .ready x w)
    | .idle => PMF.pure (none, .ready x w)
  | .sentCommitNorm x t z => PMF.pure (some (x, t), .sentCommitNorm x t z)
  | .sentResp x t z => PMF.pure (some (x, t), .sentResp x t z)
  | .idle => PMF.pure (none, .idle)

/-- Normalized prover response step releasing the pre-computed response `z` once `fcomVal` has
delivered its opening. -/
@[expose] def ensureProverRespNormVal (p : ZKProverNormState W X T Z) (fc : ValComState E) :
    Option Z × ZKProverNormState W X T Z :=
  match p with
  | .sentCommitNorm x t z =>
    match fc with
    | .active _ ph =>
      if ph.openDelivered then (some z, .sentResp x t z) else (none, .sentCommitNorm x t z)
    | .idle => (none, .sentCommitNorm x t z)
  | .sentResp x t z => (some z, .sentResp x t z)
  | .idle => (none, .idle)
  | .ready x w => (none, .ready x w)

/-- Normalized real-world oracle kernel replacing `(sampleCommit, respond)` by
`SigmaProtocol.transcript` evaluated at the committed challenge in `fcomVal`. -/
@[expose, sigma_zk_simps]
noncomputable def realNormStep [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (q : ExecQ W X T E Z)
    (s : RealNormState W X T E Z) : PMF (ExecSpec W X T E Z q × RealNormState W X T E Z) :=
  realStepOf cfg (fun | .idle => true | _ => false) .ready
    (ensureProverCommitNormPMF cfg κ) ensureProverRespNormVal κ C q s

end

private def fcomRecDel {E : Type} : ValComState E → Prop
  | .idle => False
  | .active _ ph => ph.recDelivered = true

@[local simp]
private def fcomChallenge {E : Type} (e₀ : E) : ValComState E → E
  | .idle => e₀
  | .active e _ => e

private def fcomStepPres {E : Type} (e₀ : E) (fc fc' : ValComState E) : Prop :=
  (fcomValid fc → fcomValid fc') ∧
  (fcomRecDel fc → fcomRecDel fc' ∧ fcomChallenge e₀ fc' = fcomChallenge e₀ fc)

private theorem fcomStepPres_applyOpen {E : Type} (e₀ : E) (fc : ValComState E) :
    fcomStepPres e₀ fc (ValComState.applyOpen fc) := by
  cases fc with
  | idle => exact ⟨id, False.elim⟩
  | active _ _ => exact ⟨fun h hop => ⟨rfl, (h hop).2⟩, fun h => ⟨h, rfl⟩⟩

private theorem fcomStepPres_stepInput {E : Type} (e₀ : E) (sender i : Fin 2)
    (cx : ValComInput E) (fc : ValComState E) :
    fcomStepPres e₀ fc (ValComState.stepInput sender i cx fc).2 := by
  dsimp only [ValComState.stepInput]
  split_ifs
  · cases cx with
    | commit _ =>
      cases fc with
      | idle => exact ⟨fun _ hop => by simp at hop, False.elim⟩
      | active _ _ => exact ⟨id, fun h => ⟨h, rfl⟩⟩
    | openCom => exact fcomStepPres_applyOpen e₀ fc
    | query => exact ⟨id, fun h => ⟨h, rfl⟩⟩
  · cases cx <;> exact ⟨id, fun h => ⟨h, rfl⟩⟩

private theorem fcomStepPres_stepRouted {E : Type} (e₀ : E) (sender : Fin 2)
    (C : Finset (Fin 2)) (rq : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
    (fc : ValComState E) :
    fcomStepPres e₀ fc (ValComState.stepRouted sender C rq fc).2 := by
  rcases rq with ⟨i, cx⟩ | bq
  · dsimp only [ValComState.stepRouted]
    split_ifs
    · exact fcomStepPres_stepInput e₀ sender i cx fc
    · exact ⟨id, fun h => ⟨h, rfl⟩⟩
  · cases fc with
    | idle => cases bq <;> exact ⟨id, False.elim⟩
    | active _ ph =>
      cases bq with
      | query => exact ⟨id, fun h => ⟨h, rfl⟩⟩
      | deliverCommit => exact ⟨fun h hop => ⟨(h hop).1, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
      | deliverOpen =>
        simp only [ValComState.stepRouted, ValComState.stepBackdoor, ValComState.applyDeliverOpen]
        split_ifs with hbo
        · exact ⟨fun _ _ => (Bool.and_eq_true _ _).mp hbo, fun h => ⟨h, rfl⟩⟩
        · exact ⟨id, fun h => ⟨h, rfl⟩⟩

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

private def normProver (κ : ℕ) (e₀ : E) (fc : ValComState E) :
    ZKProverState W X T (cfg.proto κ).State Z → ZKProverNormState W X T Z
  | .idle => .idle
  | .ready x w => .ready x w
  | .sentCommit x w t st =>
    .sentCommitNorm x t ((cfg.proto κ).respond w x st (fcomChallenge e₀ fc))
  | .sentResp x t z => .sentResp x t z

private def normRealState (κ : ℕ) (e₀ : E) : RealState cfg κ → RealNormState W X T E Z
  | ((p, v), fc) => ((normProver cfg κ e₀ fc p, v), fc)

private def invNormReal {κ : ℕ} : RealState cfg κ → Prop
  | ((p, _), fc) =>
    fcomValid fc ∧
    match p with
    | .sentCommit _ _ _ _ => fcomRecDel fc
    | _ => True

private theorem fcomStepPres_inv_and_norm (κ : ℕ) (e₀ : E) {fc fc' : ValComState E}
    (hstep : fcomStepPres e₀ fc fc') {p : ZKProverState W X T (cfg.proto κ).State Z}
    (v' : ZKVerifierState X T E) (hfc : fcomValid fc)
    (hp : match p with | .sentCommit _ _ _ _ => fcomRecDel fc | _ => True) :
    invNormReal cfg ((p, v'), fc') ∧
    normProver cfg κ e₀ fc' p = normProver cfg κ e₀ fc p := by
  cases p with
  | sentCommit _ _ _ _ =>
    exact ⟨⟨hstep.1 hfc, (hstep.2 hp).1⟩, by simp only [normProver, (hstep.2 hp).2]⟩
  | _ => exact ⟨⟨hstep.1 hfc, trivial⟩, rfl⟩

private theorem simPureStep {α S S' : Type} {inv : S → Prop} {rep : S → S'}
    {a : α} {s' : S} {t' : S'} (hs' : inv s') (hrep : rep s' = t') :
    (∀ x ∈ (PMF.pure (a, s')).support, inv x.2) ∧
    (PMF.pure (a, s')).map (Prod.map id rep) = PMF.pure (a, t') :=
  ⟨fun _ hx => (PMF.mem_support_pure_iff _ _).mp hx ▸ hs', by simp [hrep]⟩

private theorem ensureProverCommitPMF_norm (κ : ℕ) (e₀ : E)
    (hcom : (cfg.proto κ).CommitRealizedBy (cfg.sampleCommit κ))
    (p : ZKProverState W X T (cfg.proto κ).State Z) {fc : ValComState E}
    (hfc : fcomValid fc) :
    (ensureProverCommitPMF cfg κ p fc).map (Prod.map id (normProver cfg κ e₀ fc)) =
      ensureProverCommitNormPMF cfg κ (normProver cfg κ e₀ fc p) fc := by
  cases p with
  | ready x w =>
    cases fc with
    | idle =>
      simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver, ValComState.receiverView]
    | active e ph =>
      rcases ph with ⟨_, _ | _, _ | _⟩
      · simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver,
          ValComState.receiverView]
      · exact (Bool.false_ne_true (hfc rfl).2).elim
      · simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver,
          ValComState.receiverView, PMF.map_comp, Function.comp_def, SigmaProtocol.transcript,
          hcom w x]
      · simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver,
          ValComState.receiverView, PMF.map_comp, Function.comp_def, SigmaProtocol.transcript,
          hcom w x]
  | _ => simp [ensureProverCommitPMF, ensureProverCommitNormPMF, normProver]

private theorem ensureProverCommitPMF_support_inv (κ : ℕ)
    {p : ZKProverState W X T (cfg.proto κ).State Z} {fc : ValComState E}
    (hfc : fcomValid fc)
    (hp : match p with | .sentCommit _ _ _ _ => fcomRecDel fc | _ => True)
    {mp : Option (X × T) × ZKProverState W X T (cfg.proto κ).State Z}
    (hmem : mp ∈ (ensureProverCommitPMF cfg κ p fc).support) :
    match mp.2 with | .sentCommit _ _ _ _ => fcomRecDel fc | _ => True := by
  cases p with
  | ready x w =>
    simp only [ensureProverCommitPMF] at hmem
    cases fc with
    | idle =>
      simp only [ValComState.receiverView, PMF.mem_support_pure_iff] at hmem
      exact hmem ▸ trivial
    | active _ ph =>
      rcases ph with ⟨_, _ | _, _ | _⟩
      · simp only [ValComState.receiverView, Bool.false_eq_true, ↓reduceIte,
          PMF.mem_support_pure_iff] at hmem
        exact hmem ▸ trivial
      · exact (Bool.false_ne_true (hfc rfl).2).elim
      · simp only [ValComState.receiverView, Bool.false_eq_true, ↓reduceIte,
          PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨_, _, rfl⟩
        rfl
      · simp only [ValComState.receiverView, ↓reduceIte, PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨_, _, rfl⟩
        rfl
  | sentCommit _ _ _ _ =>
    simp only [ensureProverCommitPMF, PMF.mem_support_pure_iff] at hmem
    exact hmem ▸ hp
  | _ =>
    simp only [ensureProverCommitPMF, PMF.mem_support_pure_iff] at hmem
    exact hmem ▸ trivial

private theorem ensureProverRespVal_norm (κ : ℕ) (e₀ : E)
    {p : ZKProverState W X T (cfg.proto κ).State Z} {fc : ValComState E} :
    (ensureProverRespVal cfg κ p fc).1 =
      (ensureProverRespNormVal (normProver cfg κ e₀ fc p) fc).1 ∧
    normProver cfg κ e₀ fc (ensureProverRespVal cfg κ p fc).2 =
      (ensureProverRespNormVal (normProver cfg κ e₀ fc p) fc).2 := by
  cases p with
  | sentCommit _ _ _ _ =>
    cases fc with
    | idle =>
      simp [ensureProverRespVal, ensureProverRespNormVal, normProver, ValComState.receiverView]
    | active _ ph =>
      rcases ph with ⟨_, _ | _, _ | _⟩ <;>
        simp [ensureProverRespVal, ensureProverRespNormVal, normProver, ValComState.receiverView]
  | _ => simp [ensureProverRespVal, ensureProverRespNormVal, normProver]

private theorem ensureProverRespVal_inv (κ : ℕ)
    {p : ZKProverState W X T (cfg.proto κ).State Z} {fc : ValComState E}
    (hp : match p with | .sentCommit _ _ _ _ => fcomRecDel fc | _ => True) :
    match (ensureProverRespVal cfg κ p fc).2 with
    | .sentCommit _ _ _ _ => fcomRecDel fc
    | _ => True := by
  cases p with
  | sentCommit _ _ _ _ =>
    simp only [ensureProverRespVal]
    rcases ValComState.receiverView fc with _ | (_ | _) <;> first | exact hp | trivial
  | _ => trivial

/-- Shared Hop 1 (`Real → RealNorm`): for every static corruption set `C` and any fallback
challenge `e₀ : E`, replacing `realStep` with `realNormStep` leaves the program output distribution
unchanged. -/
public theorem runWith_real_eq_realNorm [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (e₀ : E)
    (hcom : (cfg.proto κ).CommitRealizedBy (cfg.sampleCommit κ))
    (prog : ProbOracleComp (ExecSpec W X T E Z) Bool) :
    (ProbOracleComp.runWith (realStep cfg κ C) prog ((.idle, .idle), .idle)).map Prod.fst =
      (ProbOracleComp.runWith (realNormStep cfg κ C) prog ((.idle, .idle), .idle)).map Prod.fst
    := by
  have hsim : ∀ q s, invNormReal cfg s →
      (∀ x ∈ (realStep cfg κ C q s).support, invNormReal cfg x.2) ∧
      (realStep cfg κ C q s).map (Prod.map id (normRealState cfg κ e₀)) =
        realNormStep cfg κ C q (normRealState cfg κ e₀ s) := by
    intro q ⟨⟨p, v⟩, fc⟩ hinv
    rcases hinv with ⟨hfc, hp⟩
    have hstay {α} {a : α} :
        (∀ x ∈ (PMF.pure (a, ((p, v), fc))).support, invNormReal cfg x.2) ∧
        (PMF.pure (a, ((p, v), fc))).map (Prod.map id (normRealState cfg κ e₀)) =
          PMF.pure (a, normRealState cfg κ e₀ ((p, v), fc)) :=
      simPureStep ⟨hfc, hp⟩ rfl
    have hpres {fc'} (hs : fcomStepPres e₀ fc fc') (v') :=
      fcomStepPres_inv_and_norm cfg κ e₀ hs v' hfc hp
    rcases q with ⟨i, inp⟩ | ⟨_, _⟩ | oq | rq
    · dsimp only [realStep, realNormStep, realStepOf, normRealState]
      by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] <;> try exact hstay
      by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte]
      · cases inp <;> try exact hstay
        cases p with
        | idle =>
          simp only [normProver, ↓reduceIte]
          split_ifs
          · exact simPureStep ⟨hfc, trivial⟩ (by simp [normRealState, normProver])
          · exact hstay
        | _ =>
          dsimp only
          exact simPureStep ⟨hfc, hp⟩ (by simp [normRealState, normProver])
      · cases inp <;> try exact hstay
        rcases v with _ | _ | ⟨_, _, _⟩ | (_ | _) <;> exact hstay
    · exact hstay
    · cases oq <;> dsimp only [realStep, realNormStep, realStepOf, normRealState]
      · by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> try exact hstay
        cases v <;> try exact hstay
        refine ⟨fun _ hx => ?_, ?_⟩
        · rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨e, _, rfl⟩
          exact (hpres (fcomStepPres_stepInput e₀ 1 1 (.commit e) fc) (.committed e)).1
        · simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
          refine congrArg _ (funext fun e => ?_)
          simp only [Function.comp_apply, normRealState,
            (hpres (fcomStepPres_stepInput e₀ 1 1 (.commit e) fc) (.committed e)).2]
      · by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] <;> try exact hstay
        refine ⟨fun _ hx => ?_, ?_⟩
        · rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨_, hmp, rfl⟩
          exact ⟨hfc, ensureProverCommitPMF_support_inv cfg κ hfc hp hmp⟩
        · rw [← ensureProverCommitPMF_norm cfg κ e₀ hcom p hfc]
          simp only [normRealState, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
          rfl
      · by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> try exact hstay
        cases v <;> try exact hstay
        rename_i x t e
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
        · have ⟨hi', hn⟩ := hpres (fcomStepPres_applyOpen e₀ fc) (.opened e x t)
          exact simPureStep hi' (by simp [normRealState, hn])
        · refine ⟨fun _ hy => ?_, ?_⟩
          · rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨_, hmp, rfl⟩
            have hmp' := ensureProverCommitPMF_support_inv cfg κ hfc hp hmp
            split_ifs
            · exact (fcomStepPres_inv_and_norm cfg κ e₀ (fcomStepPres_applyOpen e₀ fc)
                (.opened e x t) hfc hmp').1
            · exact ⟨hfc, hmp'⟩
          · rw [← ensureProverCommitPMF_norm cfg κ e₀ hcom p hfc, PMF.map_comp, PMF.map_comp]
            refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ⟨_, _⟩ hmp => ?_
            have hn := (fcomStepPres_inv_and_norm cfg κ e₀ (fcomStepPres_applyOpen e₀ fc)
              (.opened e x t) hfc (ensureProverCommitPMF_support_inv cfg κ hfc hp hmp)).2
            dsimp only [Function.comp_def, Prod.map_apply, id_eq]
            split_ifs <;> simp [normRealState, hn]
      · by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] <;> try exact hstay
        obtain ⟨h1', h2'⟩ := ensureProverRespVal_norm cfg κ e₀ (p := p) (fc := fc)
        rw [h1']
        exact simPureStep ⟨hfc, ensureProverRespVal_inv cfg κ hp⟩ (by simp [normRealState, h2'])
      · by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> try exact hstay
        cases v <;> try exact hstay
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
        · exact simPureStep ⟨hfc, hp⟩ rfl
        · obtain ⟨h1', h2'⟩ := ensureProverRespVal_norm cfg κ e₀ (p := p) (fc := fc)
          rw [h1']
          split_ifs <;>
            exact simPureStep ⟨hfc, ensureProverRespVal_inv cfg κ hp⟩ (by simp [normRealState, h2'])
    · dsimp only [realStep, realNormStep, realStepOf, normRealState]
      have ⟨hi', hn⟩ := hpres (fcomStepPres_stepRouted e₀ 1 C rq fc) v
      exact simPureStep hi' (by simp [normRealState, hn])
  have hmap := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := realStep cfg κ C) (oracle' := realNormStep cfg κ C)
    (represent := normRealState cfg κ e₀) (invariant := invNormReal cfg)
    (fun q s hs a s' h => (hsim q s hs).1 (a, s') h) (fun q s hs => (hsim q s hs).2)
    prog ((.idle, .idle), .idle) ⟨trivial, trivial⟩
  simpa [PMF.map_comp, Function.comp_def, normRealState, normProver] using
    congrArg (PMF.map Prod.fst) hmap

end Helpers

end Cslib.Crypto.Protocols.UC.SigmaZKInternal
