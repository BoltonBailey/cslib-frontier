/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealStep
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine

/-!
# Outer-Network Closed Evaluation Law and All-Corrupt Simulation for `authGMWProtocol`

Proves `closeEval_real_net`, equating `Machine.closeEval` of
`corruptRouter C (authGMWProtocol n cap κ C)` on every outer-network query `.outer q` with the
closed `PMF` semantics `realNetStep` from `AuthGMWRealStep.lean` for arbitrary `n : ℕ` and static
corruption set `C : Finset (Fin n)`. As a first end-to-end consumer, it proves exact simulation
by `authGMWSim n cap` when every party is statically corrupted (`C = Finset.univ`, including
`n = 0`), by exact `PMF.pure` kernel intertwining (`Machine.eval_run_eq_of_kernel`). Corruption
sets with an honest party, and hence `Realizes`, are not handled in this module.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.closeEval_real_net`: closed single-step evaluation of
  `corruptRouter C (authGMWProtocol n cap κ C)` on every outer-network query `.outer q`.
* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW_allCorrupt`: equal real (dummy adversary) and
  ideal (`authGMWSim n cap`) execution output distributions when `∀ i, i ∈ C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

/-! ### `hetSessionRouter` evaluation lemmas and `closeEval_real_net` -/

section RunSub

open MultiHComState (stepInput_queryCommit_snd stepInput_queryOpen_snd)

variable {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))

private abbrev RSub := hetSessionRouter C fun j => authGMWSubFamily n cap j κ C

private def subOf (mh : MultiHComState n) (hm : PairMap n) : (RSub cap κ C).State :=
  packSub cap κ C mh hm

private noncomputable def evalSub {α : Type} (prog : ProbOracleComp (AuthGMWSubSpec n) α)
    (mh : MultiHComState n) (hm : PairMap n) : PMF (α × (RSub cap κ C).State) :=
  Machine.closeEval ((RSub cap κ C).runFrom (liftHetMultiParty prog) (subOf cap κ C mh hm))

private theorem runSub_pure {α : Type} (a : α) (mh : MultiHComState n) (hm : PairMap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (pure a)) (subOf cap κ C mh hm) =
      pure (a, subOf cap κ C mh hm) := by
  have hp : liftHetMultiParty (m := pairCount n + 1) (n := n)
      (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
      (NQ := fun j => RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
      (NR := fun j => RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j))
      (pure a) = pure a := OracleComp.interpret_pure _ a
  rw [hp, Machine.runFrom_pure]

private theorem runSub_bind {α β : Type} (m : ProbOracleComp (AuthGMWSubSpec n) α)
    (k : α → ProbOracleComp (AuthGMWSubSpec n) β) (mh : MultiHComState n) (hm : PairMap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (m >>= k)) (subOf cap κ C mh hm) =
      (RSub cap κ C).runFrom (liftHetMultiParty m) (subOf cap κ C mh hm) >>= fun x =>
        (RSub cap κ C).runFrom (liftHetMultiParty (k x.1)) x.2 := by
  rw [liftHetMultiParty_bind, Machine.runFrom_bind]

private theorem runSub_qMH {i : Fin n} (hi : i ∉ C) (x : MultiHComInput n)
    (mh : MultiHComState n) (hm : PairMap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWQueryMH i x)) (subOf cap κ C mh hm) =
      pure ((mh.stepInput i x).1, subOf cap κ C (mh.stepInput i x).2 hm) := by
  refine (runFrom_authGMWSub_qMH cap κ C i hi x (packSub cap κ C mh hm)).trans ?_
  dsimp only [subOf]
  rw [update_packSub_zero]
  rfl

private theorem runSub_qPair {i j : Fin n} (hne : i ≠ j) (hi : i ∉ C) (x : HComMulInput)
    (mh : MultiHComState n) (hm : PairMap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWQueryPair i j hne x))
        (subOf cap κ C mh hm) =
      pure (pairReply hm i j hne x,
        subOf cap κ C mh (updPair i j hne (fun role => hmStep role x) hm)) := by
  refine (runFrom_authGMWSub_qPair cap κ C i j hne hi x (packSub cap κ C mh hm)).trans ?_
  dsimp only [subOf, pairReply, updPair, hmStep]
  rw [update_packSub_succ]
  rfl

private theorem runSub_sample_bind {α β : Type} (p : ProbComp α)
    (k : α → ProbOracleComp (AuthGMWSubSpec n) β) (mh : MultiHComState n) (hm : PairMap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (ProbOracleComp.sample p >>= k))
        (subOf cap κ C mh hm) =
      ProbOracleComp.sample p >>= fun a =>
        (RSub cap κ C).runFrom (liftHetMultiParty (k a)) (subOf cap κ C mh hm) := by
  rw [runSub_bind, liftHetMultiParty_sample, Machine.runFrom_sample,
    map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]

private theorem runSub_qPair_ro {i j : Fin n} (hne : i ≠ j) (hi : i ∉ C) {x : HComMulInput}
    {mh : MultiHComState n} {hm : PairMap n}
    (hpres : ((hm (findPair i j hne)).stepInput (pairRoleOf i j) x).2 = hm (findPair i j hne)) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWQueryPair i j hne x))
        (subOf cap κ C mh hm) =
      pure (pairReply hm i j hne x, subOf cap κ C mh hm) := by
  rw [runSub_qPair cap κ C hne hi x mh hm]
  have hu : updPair i j hne (fun role => hmStep role x) hm = hm := by
    dsimp only [updPair, hmStep]
    rw [hpres, Function.update_eq_self]
  rw [hu]

private theorem runSub_foldlM_ro {β : Type} (l : List (Fin n))
    (f : β → Fin n → ProbOracleComp (AuthGMWSubSpec n) β) (g : β → Fin n → β)
    (mh : MultiHComState n) (hm : PairMap n)
    (hf : ∀ b j, (RSub cap κ C).runFrom (liftHetMultiParty (f b j)) (subOf cap κ C mh hm) =
      pure (g b j, subOf cap κ C mh hm)) (init : β) :
    (RSub cap κ C).runFrom (liftHetMultiParty (l.foldlM f init)) (subOf cap κ C mh hm) =
      pure (l.foldl g init, subOf cap κ C mh hm) := by
  induction l generalizing init with
  | nil => exact runSub_pure cap κ C init mh hm
  | cons j rest ih =>
    simp only [List.foldlM_cons, List.foldl_cons, runSub_bind, hf, pure_bind, ih]

private theorem runSub_forPeers_mh_pair (i : Fin n)
    (f : (j : Fin n) → i ≠ j → ProbOracleComp (AuthGMWSubSpec n) Unit)
    (gmh : Fin n → MultiHComState n → MultiHComState n)
    (ghm : Fin 2 → Fin n → HComMulState → HComMulState)
    (hf : ∀ j (h : i ≠ j) mh hm,
      (RSub cap κ C).runFrom (liftHetMultiParty (f j h)) (subOf cap κ C mh hm) =
        pure ((), subOf cap κ C (gmh j mh)
          (Function.update hm (findPair i j h) (ghm (pairRoleOf i j) j (hm (findPair i j h))))))
    (mh : MultiHComState n) (hm : PairMap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWForPeers i f)) (subOf cap κ C mh hm) =
      pure ((), subOf cap κ C
        ((List.finRange n).foldl (fun acc j => if i ≠ j then gmh j acc else acc) mh)
        (applyPairPeers i ghm hm)) := by
  have haux : ∀ (l : List (Fin n)) (m : MultiHComState n) (h : PairMap n),
      (RSub cap κ C).runFrom (liftHetMultiParty
        (l.foldlM (fun _ j => if hne : i ≠ j then f j hne else pure ()) ()))
        (subOf cap κ C m h) =
        pure ((), subOf cap κ C
          (l.foldl (fun acc j => if i ≠ j then gmh j acc else acc) m)
          (l.foldl (fun acc j => if hne : i ≠ j then Function.update acc (findPair i j hne)
            (ghm (pairRoleOf i j) j (acc (findPair i j hne))) else acc) h)) := by
    intro l
    induction l with
    | nil => exact fun m h => runSub_pure cap κ C () m h
    | cons j rest ih =>
      intro m h
      simp only [List.foldlM_cons, List.foldl_cons, runSub_bind]
      by_cases hne : i ≠ j
      · simp only [dite_eq_left hne, ite_eq_left hne, hf j hne m h, pure_bind, ih]
      · simp only [dite_eq_right hne, ite_eq_right hne, runSub_pure, pure_bind, ih]
  rw [← foldl_updPair_finRange i ghm hm]
  exact haux (List.finRange n) mh hm

private theorem runSub_forPeers_pair (i : Fin n)
    (f : (j : Fin n) → i ≠ j → ProbOracleComp (AuthGMWSubSpec n) Unit)
    (ghm : Fin 2 → Fin n → HComMulState → HComMulState)
    (hf : ∀ j (h : i ≠ j) mh hm,
      (RSub cap κ C).runFrom (liftHetMultiParty (f j h)) (subOf cap κ C mh hm) =
        pure ((), subOf cap κ C mh
          (Function.update hm (findPair i j h) (ghm (pairRoleOf i j) j (hm (findPair i j h))))))
    (mh : MultiHComState n) (hm : PairMap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWForPeers i f)) (subOf cap κ C mh hm) =
      pure ((), subOf cap κ C mh (applyPairPeers i ghm hm)) := by
  have hid : ∀ (l : List (Fin n)) (m : MultiHComState n),
      l.foldl (fun acc j => if i ≠ j then acc else acc) m = m := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons _ _ ih => exact fun m => by simp
  simpa only [hid] using runSub_forPeers_mh_pair cap κ C i f (fun _ m => m) ghm hf mh hm

private theorem runSub_qPairAllPeers {i : Fin n} (hi : i ∉ C) (x : HComMulInput)
    (mh : MultiHComState n) (hm : PairMap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWQueryPairAllPeers i x))
        (subOf cap κ C mh hm) =
      pure ((), subOf cap κ C mh (applyPairPeers i (fun role _ => hmStep role x) hm)) :=
  runSub_forPeers_pair cap κ C i _ _ (fun j h m hp => by
    rw [runSub_bind, runSub_qPair cap κ C h hi x, pure_bind, runSub_pure]
    rfl) mh hm

private theorem runSub_collectPeerMHOpen {i : Fin n} (hi : i ∉ C) (ids : List ℕ)
    (mh : MultiHComState n) (hm : PairMap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWCollectPeerMultiOpen i ids))
        (subOf cap κ C mh hm) =
      pure (collectPeerMHOpen mh i ids, subOf cap κ C mh hm) := by
  refine runSub_foldlM_ro cap κ C (List.finRange n) _ _ mh hm (fun acc j => ?_) (some false)
  by_cases h : i ≠ j
  · simp only [ite_eq_left h, dite_eq_left h, runSub_bind, runSub_qMH cap κ C hi,
      MultiHComState.stepInput_queryOpen_snd, pure_bind, runSub_pure, mhReply]
    cases acc <;> cases authGMWExtractMultiOpened _ _ _ <;> rfl
  · simp only [ite_eq_right h, dite_eq_right h, runSub_pure]

private theorem runSub_startWire {i : Fin n} (hi : i ∉ C) (w : ℕ) (op : AuthGMWWireOp n)
    (r : RealSnap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWHandleStartWire κ (cap κ) i w op r.st))
        (subOf cap κ C r.mh r.hm) =
      let r' := realStartWire κ (cap κ) i w op r
      pure ((.ack, r'.st), subOf cap κ C r'.mh r'.hm) := by
  dsimp only [authGMWHandleStartWire, realStartWire]
  by_cases hg : (decide (w < cap κ) && !(r.st.party i).aborted && !(r.st.party i).started w &&
      op.deps.all (r.st.party i).ready && decide ((r.st.party i).wireCmd w = some op)) = true
  · rw [ite_eq_left hg, ite_eq_left hg]
    cases op with
    | input owner =>
      dsimp only
      by_cases hz : (r.st.party i).zeroCommitted = true
      · rw [ite_eq_left hz, ite_eq_left hz]
        by_cases hio : i = owner
        · rw [dite_eq_left hio, dite_eq_left hio, runSub_bind, runSub_qPairAllPeers cap κ C hi,
            pure_bind, runSub_pure]
        · rw [dite_eq_right hio, dite_eq_right hio, runSub_bind, runSub_qPair cap κ C hio hi,
            pure_bind, runSub_pure]
      · rw [ite_eq_right hz, ite_eq_right hz]
        exact runSub_pure cap κ C _ _ _
    | gate g =>
      cases g with
      | and w₁ w₂ =>
        dsimp only
        let loc := (r.st.party i).share w₁ && (r.st.party i).share w₂
        rw [runSub_bind, runSub_qMH cap κ C hi, pure_bind, runSub_bind,
          runSub_forPeers_pair cap κ C i _
            (fun role _ h =>
              hmStep role (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂))
                (hmStep role (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂))
                  (hmStep role (.proveAnd (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
                    (mpGMWPairSlot κ w .locAnd))
                    (hmStep role (.commit (mpGMWPairSlot κ w .locAnd) loc) h))))
            (fun j h m hp => by
              simp only [runSub_bind, runSub_qPair cap κ C h hi, pure_bind, runSub_pure,
                updPair, Function.update_self, Function.update_idem, loc]),
          pure_bind, runSub_pure]
        rfl
      | const _ | not _ | xor _ _ =>
        dsimp only [mpGMWGateOpen]
        rw [runSub_bind, runSub_qMH cap κ C hi, pure_bind, runSub_bind,
          runSub_qPairAllPeers cap κ C hi, pure_bind, runSub_bind,
          runSub_qMH cap κ C hi, pure_bind, runSub_pure]
        rfl
  · rw [ite_eq_right hg, ite_eq_right hg]
    exact runSub_pure cap κ C _ _ _

private theorem runSub_finishInput {i : Fin n} (hi : i ∉ C) (w : ℕ) (r : RealSnap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWHandleFinishInput κ (cap κ) i w r.st))
        (subOf cap κ C r.mh r.hm) =
      let r' := realFinishInput κ (cap κ) i w r
      pure ((.ack, r'.st), subOf cap κ C r'.mh r'.hm) := by
  dsimp only [authGMWHandleFinishInput, realFinishInput]
  split_ifs with hg
  · cases (r.st.party i).wireCmd w with
    | none => exact runSub_pure cap κ C _ _ _
    | some op =>
      cases op with
      | gate _ => exact runSub_pure cap κ C _ _ _
      | input owner =>
        dsimp only
        split_ifs with hio
        · rw [runSub_bind, runSub_foldlM_ro cap κ C (List.finRange n) _
            (fun acc j => if h : i ≠ j then
              match acc, authGMWExtractMulShare
                  (pairReply r.hm i j h (.queryMul (mpGMWMulId κ w .input))) with
              | some a, some rv => some (a ^^ rv)
              | _, _ => none
              else acc) r.mh r.hm (fun acc j => by
                by_cases h : i ≠ j
                · simp only [dite_eq_left h, runSub_bind,
                    runSub_qPair_ro cap κ C h hi (HComMulState.stepInput_queryMul_snd _ _ _),
                    pure_bind, runSub_pure]
                  cases acc <;> cases authGMWExtractMulShare _ <;> rfl
                · simp only [dite_eq_right h, runSub_pure]),
            pure_bind]
          change (RSub cap κ C).runFrom (liftHetMultiParty (match collectPeerMul r.hm i _ with
            | some maskXor => _ | none => _)) _ = _
          cases collectPeerMul r.hm i (mpGMWMulId κ w .input) with
          | none => exact runSub_pure cap κ C _ _ _
          | some _ =>
            dsimp only
            rw [runSub_bind, runSub_qMH cap κ C hi, pure_bind, runSub_bind,
              runSub_qPairAllPeers cap κ C hi, pure_bind, runSub_pure]
            rfl
        · rw [runSub_bind,
            runSub_qPair_ro cap κ C hio hi (HComMulState.stepInput_queryMul_snd _ _ _),
            pure_bind]
          cases authGMWExtractMulShare _ with
          | none => exact runSub_pure cap κ C _ _ _
          | some _ =>
            dsimp only
            rw [runSub_bind, runSub_qMH cap κ C hi, pure_bind, runSub_bind,
              runSub_qPairAllPeers cap κ C hi, pure_bind, runSub_bind,
              runSub_qPair cap κ C hio hi, pure_bind, runSub_pure]
            rfl
  · exact runSub_pure cap κ C _ _ _

private theorem runSub_finishAnd {i : Fin n} (hi : i ∉ C) (w : ℕ) (r : RealSnap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWHandleFinishAnd κ (cap κ) i w r.st))
        (subOf cap κ C r.mh r.hm) =
      let r' := realFinishAnd κ (cap κ) i w r
      pure ((.ack, r'.st), subOf cap κ C r'.mh r'.hm) := by
  dsimp only [authGMWHandleFinishAnd, realFinishAnd]
  by_cases hg : (decide (w < cap κ) && !(r.st.party i).aborted && (r.st.party i).started w &&
      !(r.st.party i).shareCommitted w) = true
  · rw [ite_eq_left hg, ite_eq_left hg]
    rcases (r.st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
    all_goals try exact runSub_pure cap κ C _ _ _
    dsimp only
    let g : Bool × (Fin n → Bool) → Fin n → Bool × (Fin n → Bool) := fun acc j =>
      if h : i ≠ j then
        match authGMWExtractMulShare (pairReply r.hm i j h (.queryMul (mpGMWMulId κ w .ab))),
            authGMWExtractMulShare (pairReply r.hm i j h (.queryMul (mpGMWMulId κ w .ba))) with
        | some u1, some u2 => (acc.1, Function.update acc.2 j (u1 ^^ u2))
        | _, _ => (false, acc.2)
      else acc
    have hgEq : (List.finRange n).foldl g (true, fun _ => false) =
        collectPeerCross r.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba) := rfl
    rw [runSub_bind, runSub_foldlM_ro cap κ C (List.finRange n) _ g r.mh r.hm (fun acc j => by
        by_cases h : i ≠ j
        · simp only [g, dite_eq_left h, runSub_bind,
            runSub_qPair_ro cap κ C h hi (HComMulState.stepInput_queryMul_snd _ _ _),
            pure_bind, runSub_pure]
          cases authGMWExtractMulShare _ <;> cases authGMWExtractMulShare _ <;> rfl
        · simp only [g, dite_eq_right h, runSub_pure]),
      hgEq, pure_bind]
    by_cases hok : (collectPeerCross r.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)).1 = true
    · rw [ite_eq_left hok, ite_eq_left hok]
      rw [runSub_bind, runSub_forPeers_mh_pair cap κ C i _
        (fun j m => mhCommit m i (mpGMWMultiSlot n κ w (.cross j))
          ((collectPeerCross r.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)).2 j))
        (fun role j h => hmStep role (.openLin (mpGMWPairLinCross κ w))
          (hmStep role (.commit (mpGMWPairSlot κ w .cross)
            ((collectPeerCross r.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)).2 j)) h))
        (fun j h m hp => by
          simp only [runSub_bind, runSub_qMH cap κ C hi, runSub_qPair cap κ C h hi,
            pure_bind, runSub_pure, mhCommit, updPair, Function.update_self,
            Function.update_idem]),
        pure_bind, runSub_bind, runSub_qMH cap κ C hi, pure_bind, runSub_bind,
        runSub_qPairAllPeers cap κ C hi, pure_bind, runSub_bind,
        runSub_qMH cap κ C hi, pure_bind, runSub_pure]
      rfl
    · rw [ite_eq_right hok, ite_eq_right hok]
      exact runSub_pure cap κ C _ _ _
  · rw [ite_eq_right hg, ite_eq_right hg]
    exact runSub_pure cap κ C _ _ _

private theorem evalSub_of_pure {r : AuthGMWNetR} {snap : RealSnap n}
    {prog : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n)}
    {mh : MultiHComState n} {hm : PairMap n}
    (h : (RSub cap κ C).runFrom (liftHetMultiParty prog) (subOf cap κ C mh hm) =
      pure ((r, snap.st), subOf cap κ C snap.mh snap.hm)) :
    (evalSub cap κ C prog mh hm).map (fun x => (x.1.1, x.1.2, x.2)) =
      (PMF.pure (r, snap)).map fun p => (p.1, p.2.st, subOf cap κ C p.2.mh p.2.hm) := by
  dsimp only [evalSub]
  rw [h, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]

private theorem evalSub_of_sample {f : Bool → AuthGMWNetR × RealSnap n}
    {prog : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n)}
    {mh : MultiHComState n} {hm : PairMap n}
    (h : (RSub cap κ C).runFrom (liftHetMultiParty prog) (subOf cap κ C mh hm) =
      ProbOracleComp.sample unifBool >>= fun b =>
        pure (((f b).1, (f b).2.st), subOf cap κ C (f b).2.mh (f b).2.hm)) :
    (evalSub cap κ C prog mh hm).map (fun x => (x.1.1, x.1.2, x.2)) =
      (unifBool.eval.map f).map fun p => (p.1, p.2.st, subOf cap κ C p.2.mh p.2.hm) := by
  dsimp only [evalSub]
  rw [h, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind, PMF.map_comp]
  simp only [Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem evalSub_sac_pure {snap : RealSnap n}
    {prog : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n)}
    {mh : MultiHComState n} {hm : PairMap n}
    (h : (RSub cap κ C).runFrom (liftHetMultiParty prog) (subOf cap κ C mh hm) =
      pure ((.ack, snap.st), subOf cap κ C snap.mh snap.hm)) :
    (evalSub cap κ C prog mh hm).map (fun x => (x.1.1, x.1.2, x.2)) =
      ((PMF.pure snap).map (.ack, ·)).map fun p => (p.1, p.2.st, subOf cap κ C p.2.mh p.2.hm) := by
  rw [PMF.pure_map]
  exact evalSub_of_pure cap κ C h

private theorem evalSub_sac_sample {f : Bool → RealSnap n}
    {prog : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n)}
    {mh : MultiHComState n} {hm : PairMap n}
    (h : (RSub cap κ C).runFrom (liftHetMultiParty prog) (subOf cap κ C mh hm) =
      ProbOracleComp.sample unifBool >>= fun b =>
        pure ((.ack, (f b).st), subOf cap κ C (f b).mh (f b).hm)) :
    (evalSub cap κ C prog mh hm).map (fun x => (x.1.1, x.1.2, x.2)) =
      ((unifBool.eval.map f).map (.ack, ·)).map
        fun p => (p.1, p.2.st, subOf cap κ C p.2.mh p.2.hm) := by
  have hm' : (unifBool.eval.map f).map (AuthGMWNetR.ack, ·) =
      unifBool.eval.map (fun b => (.ack, f b)) := PMF.map_comp _ _ _
  rw [hm']
  exact evalSub_of_sample cap κ C (f := fun b => (.ack, f b)) h

private theorem evalSub_sacStartProd {i : Fin n} (hi : i ∉ C) (q : AuthGMWNetQ n)
    (hq : (∃ w t, q = .sacStart i w t) ∨ (∃ w t, q = .sacFinishProd i w t)) (r : RealSnap n) :
    (evalSub cap κ C (authGMWHandleSacStartProd κ (cap κ) q r.st) r.mh r.hm).map
        (fun x => (x.1.1, x.1.2, x.2)) =
      ((realSacStep κ (cap κ) q r).map (.ack, ·)).map
        fun p => (p.1, p.2.st, subOf cap κ C p.2.mh p.2.hm) := by
  rcases hq with ⟨w, t, rfl⟩ | ⟨w, t, rfl⟩
  · dsimp only [authGMWHandleSacStartProd, realSacStep]
    split_ifs
    · rcases (r.st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, w₂⟩))
      all_goals try exact evalSub_sac_pure cap κ C (runSub_pure ..)
      dsimp only
      refine evalSub_sac_sample cap κ C ?_
      rw [runSub_sample_bind]
      refine bind_congr fun a => ?_
      rw [runSub_bind, runSub_qMH cap κ C hi, pure_bind, runSub_bind,
        runSub_forPeers_pair cap κ C i _
          (fun role _ h =>
            hmStep role (.reqMul (mpGMWMulId κ w (.sacYA t)) (mpGMWSpecSacYA κ w w₂ t))
              (hmStep role (.reqMul (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t))
                (hmStep role (.commit (mpGMWPairSlot κ w (.sacMask t)) a) h)))
          (fun j h m hp => by
            simp only [runSub_bind, runSub_qPair cap κ C h hi, pure_bind, runSub_pure,
              updPair, Function.update_self, Function.update_idem]),
        pure_bind, runSub_pure]
      rfl
    · exact evalSub_sac_pure cap κ C (runSub_pure ..)
  · dsimp only [authGMWHandleSacStartProd, realSacStep]
    split_ifs
    · rcases (r.st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, w₂⟩))
      all_goals try exact evalSub_sac_pure cap κ C (runSub_pure ..)
      dsimp only [evalSub]
      let g : Option Bool → Fin n → Option Bool := fun acc j =>
        if h : i ≠ j then
          match acc, (match authGMWExtractMulShare
                (pairReply r.hm i j h (.queryMul (mpGMWMulId κ w (.sacAY t)))),
              authGMWExtractMulShare
                (pairReply r.hm i j h (.queryMul (mpGMWMulId κ w (.sacYA t)))) with
            | some u1, some u2 => some (u1 ^^ u2)
            | _, _ => none) with
          | some a, some b => some (a ^^ b)
          | _, _ => none
        else acc
      have hgEq : (List.finRange n).foldl g (some false) =
          collectPeerMulPairXor r.hm i
            (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) := rfl
      rw [runSub_bind, runSub_foldlM_ro cap κ C (List.finRange n) _ g r.mh r.hm (fun acc j => by
          by_cases h : i ≠ j
          · simp only [g, dite_eq_left h, runSub_bind,
              runSub_qPair_ro cap κ C h hi (HComMulState.stepInput_queryMul_snd _ _ _),
              pure_bind, runSub_pure]
            cases acc <;> cases authGMWExtractMulShare _ <;>
              cases authGMWExtractMulShare _ <;> rfl
          · simp only [g, dite_eq_right h, runSub_pure]),
        hgEq, pure_bind]
      cases collectPeerMulPairXor r.hm i
          (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
      | none => exact evalSub_sac_pure cap κ C (runSub_pure ..)
      | some _ =>
        refine evalSub_sac_pure cap κ C ?_
        rw [runSub_bind, runSub_qMH cap κ C hi, pure_bind, runSub_pure]
        rfl
    · exact evalSub_sac_pure cap κ C (runSub_pure ..)

private theorem evalSub_sacCoin {i : Fin n} (hi : i ∉ C) (q : AuthGMWNetQ n)
    (hq : (∃ w t, q = .sacCommitCoin i w t) ∨ (∃ w t, q = .sacOpenCoin i w t)) (r : RealSnap n) :
    (evalSub cap κ C (authGMWHandleSacCoin κ (cap κ) q r.st) r.mh r.hm).map
        (fun x => (x.1.1, x.1.2, x.2)) =
      ((realSacStep κ (cap κ) q r).map (.ack, ·)).map
        fun p => (p.1, p.2.st, subOf cap κ C p.2.mh p.2.hm) := by
  rcases hq with ⟨w, t, rfl⟩ | ⟨w, t, rfl⟩
  · dsimp only [authGMWHandleSacCoin, realSacStep]
    have hfold : (RSub cap κ C).runFrom (liftHetMultiParty ((List.finRange n).foldlM
        (fun ok j => if i ≠ j then do
          let r1 ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w .share))
          let r2 ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w (.sacMask t)))
          let r3 ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w (.sacProd t)))
          pure (ok && authGMWAllSyncVerified κ (r.st.party i) j i (.sacMask t) w &&
            decide (r1 = some (.committed j (mpGMWMultiSlot n κ w .share))) &&
            decide (r2 = some (.committed j (mpGMWMultiSlot n κ w (.sacMask t)))) &&
            decide (r3 = some (.committed j (mpGMWMultiSlot n κ w (.sacProd t)))))
        else pure ok) true)) (subOf cap κ C r.mh r.hm) =
        pure (sacCommitCoinOk κ w t i (r.st.party i) r.mh, subOf cap κ C r.mh r.hm) := by
      refine runSub_foldlM_ro cap κ C (List.finRange n) _ _ r.mh r.hm (fun ok j => ?_) true
      by_cases h : i ≠ j
      · simp only [ite_eq_left h, dite_eq_left h, runSub_bind, runSub_qMH cap κ C hi,
          stepInput_queryCommit_snd, pure_bind, runSub_pure, mhReply, Bool.and_assoc]
        rfl
      · simp only [ite_eq_right h, dite_eq_right h, runSub_pure]
    split_ifs with hg hok
    · rcases (r.st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
      all_goals try exact evalSub_sac_pure cap κ C (runSub_pure ..)
      refine evalSub_sac_sample cap κ C ?_
      rw [runSub_bind, hfold, pure_bind, ite_eq_left hok, runSub_sample_bind]
      refine bind_congr fun eBit => ?_
      rw [runSub_bind, runSub_qMH cap κ C hi, pure_bind, runSub_pure]
      rfl
    · rcases (r.st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
      all_goals try exact evalSub_sac_pure cap κ C (runSub_pure ..)
      refine evalSub_sac_pure cap κ C ?_
      rw [runSub_bind, hfold, pure_bind, ite_eq_right hok, runSub_pure]
    · exact evalSub_sac_pure cap κ C (runSub_pure ..)
  · dsimp only [authGMWHandleSacCoin, realSacStep]
    by_cases hg : (decide (w < cap κ) && decide (t < κ + 1) && !(r.st.party i).aborted &&
        (r.st.party i).sacCoinCommitted (w, t) && !(r.st.party i).sacCoinOpened (w, t)) = true
    · simp only [hg, Bool.true_and, ↓reduceIte]
      have hfold : (RSub cap κ C).runFrom (liftHetMultiParty ((List.finRange n).foldlM
          (fun ok j => if i ≠ j then do
            let rc ← authGMWQueryMH i (.queryCommit j (mpGMWMultiSlot n κ w (.sacCoin t)))
            pure (ok && decide (rc = some (.committed j (mpGMWMultiSlot n κ w (.sacCoin t)))))
          else pure ok) true)) (subOf cap κ C r.mh r.hm) =
          pure (sacOpenCoinOk κ w t i r.mh, subOf cap κ C r.mh r.hm) := by
        refine runSub_foldlM_ro cap κ C (List.finRange n) _ _ r.mh r.hm (fun ok j => ?_) true
        by_cases h : i ≠ j
        · simp only [ite_eq_left h, dite_eq_left h, runSub_bind, runSub_qMH cap κ C hi,
            MultiHComState.stepInput_queryCommit_snd, pure_bind, runSub_pure, mhReply]
          rfl
        · simp only [ite_eq_right h, dite_eq_right h, runSub_pure]
      by_cases hok : sacOpenCoinOk κ w t i r.mh = true
      all_goals
        simp only [hok, Bool.false_eq_true, ↓reduceIte]
        refine evalSub_sac_pure cap κ C ?_
        rw [runSub_bind, hfold, pure_bind]
        simp only [hok, Bool.false_eq_true, ↓reduceIte]
      · rw [runSub_bind, runSub_qMH cap κ C hi, pure_bind, runSub_pure]
      · rw [runSub_pure]
    · simp only [Bool.eq_false_iff.mpr hg, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact evalSub_sac_pure cap κ C (runSub_pure ..)

private theorem evalSub_sacOpenVerify {i : Fin n} (hi : i ∉ C) (q : AuthGMWNetQ n)
    (hq : (∃ w t, q = .sacOpenD i w t) ∨ (∃ w t, q = .sacOpenV i w t) ∨
      (∃ w t, q = .sacVerify i w t)) (r : RealSnap n) :
    (evalSub cap κ C (authGMWHandleSacOpenVerify κ (cap κ) q r.st) r.mh r.hm).map
        (fun x => (x.1.1, x.1.2, x.2)) =
      ((realSacStep κ (cap κ) q r).map (.ack, ·)).map
        fun p => (p.1, p.2.st, subOf cap κ C p.2.mh p.2.hm) := by
  rcases hq with ⟨w, t, rfl⟩ | ⟨w, t, rfl⟩ | ⟨w, t, rfl⟩
  all_goals
    dsimp only [authGMWHandleSacOpenVerify, realSacStep]
    split_ifs
    · rcases (r.st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨w₁, w₂⟩))
      all_goals try with_reducible exact evalSub_sac_pure cap κ C (runSub_pure ..)
      dsimp only
      cases hc : collectPeerMHOpen r.mh i _ with
      | none =>
        refine evalSub_sac_pure cap κ C ?_
        rw [runSub_bind, runSub_collectPeerMHOpen cap κ C hi, hc, pure_bind, runSub_pure]
      | some pv =>
        dsimp only
        first
        | (split_ifs with hv <;> refine evalSub_sac_pure cap κ C ?_ <;>
           rw [runSub_bind, runSub_collectPeerMHOpen cap κ C hi, hc, pure_bind] <;>
           simp only [hv, ↓reduceIte, Bool.false_eq_true, runSub_pure])
        | (refine evalSub_sac_pure cap κ C ?_
           rw [runSub_bind, runSub_collectPeerMHOpen cap κ C hi, hc, pure_bind, runSub_bind,
             runSub_qMH cap κ C hi, pure_bind, runSub_pure])
    · exact evalSub_sac_pure cap κ C (runSub_pure ..)

private theorem evalSub_syncResp (sk : AuthGMWSyncKey n) (zCorrupt : Bool) (r : RealSnap n) :
    (evalSub cap κ C (authGMWHandleSync κ (cap κ) C (.syncRespond sk zCorrupt) r.st) r.mh r.hm).map
        (fun x => (x.1.1, x.1.2, x.2)) =
      (realSyncStep κ (cap κ) C (.syncRespond sk zCorrupt) r).map
        fun p => (p.1, p.2.st, subOf cap κ C p.2.mh p.2.hm) := by
  dsimp only [authGMWHandleSync, realSyncStep]
  cases r.st.pub.syncChallenge sk with
  | none => split_ifs <;> exact evalSub_of_pure cap κ C (runSub_pure ..)
  | some ch =>
    dsimp only
    split_ifs with hne hg hs hr
    all_goals try exact evalSub_of_pure cap κ C (runSub_pure ..)
    refine evalSub_of_pure cap κ C ?_
    rw [runSub_bind, runSub_qMH cap κ C hs, pure_bind, runSub_bind,
      runSub_qPair cap κ C hne hs, pure_bind, runSub_pure]

private theorem evalSub_syncVer (sk : AuthGMWSyncKey n) (r : RealSnap n) :
    (evalSub cap κ C (authGMWHandleSync κ (cap κ) C (.syncVerify sk) r.st) r.mh r.hm).map
        (fun x => (x.1.1, x.1.2, x.2)) =
      (realSyncStep κ (cap κ) C (.syncVerify sk) r).map
        fun p => (p.1, p.2.st, subOf cap κ C p.2.mh p.2.hm) := by
  dsimp only [authGMWHandleSync, realSyncStep]
  split_ifs with hne hg
  all_goals try exact evalSub_of_pure cap κ C (runSub_pure ..)
  have hv : sk.verifier ∉ C := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact hg.1.1
  cases r.st.pub.syncChallenge sk with
  | none => exact evalSub_of_pure cap κ C (runSub_pure ..)
  | some ch =>
    cases r.st.pub.syncResponse sk with
    | none => exact evalSub_of_pure cap κ C (runSub_pure ..)
    | some z =>
      dsimp only
      by_cases hvr : syncVerReady κ sk hne ch z r.mh r.hm = true
      all_goals
        first | rw [ite_eq_left hvr] | rw [ite_eq_right hvr]
        refine evalSub_of_pure cap κ C ?_
        simp only [runSub_bind, runSub_qMH cap κ C hv, MultiHComState.stepInput_queryOpen_snd,
          runSub_qPair_ro cap κ C hne hv (HComMulState.stepInput_queryOpen_snd _ _ _), pure_bind]
        change (RSub cap κ C).runFrom (liftHetMultiParty
          (if syncVerReady κ sk hne ch z r.mh r.hm then _ else _)) _ = _
        first | rw [ite_eq_left hvr, runSub_pure] | rw [ite_eq_right hvr, runSub_pure]

private theorem evalSub_sync (q : AuthGMWNetQ n)
    (hq : (∃ sk, q = .syncCommitMask sk) ∨ (∃ sk c, q = .syncChallenge sk c)) (r : RealSnap n) :
    (evalSub cap κ C (authGMWHandleSync κ (cap κ) C q r.st) r.mh r.hm).map
        (fun x => (x.1.1, x.1.2, x.2)) =
      (realSyncStep κ (cap κ) C q r).map
        fun p => (p.1, p.2.st, subOf cap κ C p.2.mh p.2.hm) := by
  rcases hq with ⟨sk, rfl⟩ | ⟨sk, cCorrupt, rfl⟩
  · dsimp only [authGMWHandleSync, realSyncStep]
    split_ifs with hne hg
    all_goals try exact evalSub_of_pure cap κ C (runSub_pure ..)
    have hs : sk.sender ∉ C := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      exact hg.1.1.1
    refine evalSub_of_sample cap κ C ?_
    rw [runSub_sample_bind]
    refine bind_congr fun mb => ?_
    rw [runSub_bind, runSub_qMH cap κ C hs, pure_bind, runSub_bind,
      runSub_qPair cap κ C hne hs, pure_bind, runSub_pure]
    rfl
  · dsimp only [authGMWHandleSync, realSyncStep]
    split_ifs with hne hg hv hcr
    all_goals try exact evalSub_of_pure cap κ C (runSub_pure ..)
    all_goals
      dsimp only [evalSub]
      simp only [runSub_bind, runSub_qMH cap κ C hv, MultiHComState.stepInput_queryCommit_snd,
        runSub_qPair_ro cap κ C hne hv (HComMulState.stepInput_queryCommit_snd _ _ _), pure_bind]
      change (evalSub cap κ C (if syncChalReady κ sk hne r.mh r.hm then _ else _)
        r.mh r.hm).map _ = _
    · rw [ite_eq_left hcr]
      refine evalSub_of_sample cap κ C ?_
      rw [runSub_sample_bind]
      exact bind_congr fun ch => runSub_pure cap κ C _ _ _
    · rw [ite_eq_right hcr]
      exact evalSub_of_pure cap κ C (runSub_pure ..)

private theorem runSub_checkPeerWire {i j : Fin n} (hne : i ≠ j) (hi : i ∉ C)
    (p : AuthGMWPartyState n) (w : ℕ) (op : AuthGMWWireOp n)
    (mh : MultiHComState n) (hm : PairMap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWCheckPeerWire κ i j hne p w op))
        (subOf cap κ C mh hm) =
      pure (checkPeerWirePure κ i j hne p mh hm w op, subOf cap κ C mh hm) := by
  dsimp only [authGMWCheckPeerWire, checkPeerWirePure]
  by_cases hs : (!authGMWAllSyncVerified κ p j i .share w) = true
  · rw [ite_eq_left hs, ite_eq_left hs]
    exact runSub_pure cap κ C _ _ _
  · rw [ite_eq_right hs, ite_eq_right hs]
    cases op with
    | input owner =>
      dsimp only
      rw [runSub_bind, runSub_qMH cap κ C hi, MultiHComState.stepInput_queryCommit_snd, pure_bind]
      by_cases hio : i = owner
      · rw [ite_eq_left hio, ite_eq_left hio, runSub_bind,
          runSub_qPair_ro cap κ C hne hi (HComMulState.stepInput_queryOpen_snd _ _ _),
          pure_bind, runSub_pure]
        rfl
      · rw [ite_eq_right hio, ite_eq_right hio]
        exact runSub_pure cap κ C _ _ _
    | gate g =>
      cases g with
      | and w₁ w₂ =>
        dsimp only
        by_cases ha : (authGMWAllSyncVerified κ p j i .locAnd w &&
            authGMWAllSyncVerified κ p j i .cross w) = true
        · rw [ite_eq_left ha, ite_eq_left ha]
          simp only [runSub_bind,
            runSub_qPair_ro cap κ C hne hi (HComMulState.stepInput_queryAnd_snd _ _ _ _ _),
            runSub_qPair_ro cap κ C hne hi (HComMulState.stepInput_queryOpen_snd _ _ _),
            runSub_qMH cap κ C hi, MultiHComState.stepInput_queryOpen_snd,
            pure_bind, runSub_pure, mhReply]
          rfl
        · rw [ite_eq_right ha, ite_eq_right ha]
          exact runSub_pure cap κ C _ _ _
      | const _ | not _ | xor _ _ =>
        dsimp only [mpGMWGateOpen]
        rw [runSub_bind, runSub_qMH cap κ C hi, MultiHComState.stepInput_queryOpen_snd,
          pure_bind, runSub_pure]
        rfl

private theorem runSub_canFinalize (w : ℕ) (op : AuthGMWWireOp n) (r : RealSnap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty ((List.finRange n).foldlM (fun ok i => do
        let oki ← authGMWPartyCanFinalize κ (cap κ) C i (r.st.party i) w op
        pure (ok && oki)) true)) (subOf cap κ C r.mh r.hm) =
      pure (canFinalizePure κ (cap κ) C r.st r.mh r.hm w op, subOf cap κ C r.mh r.hm) := by
  refine runSub_foldlM_ro cap κ C (List.finRange n) _ _ r.mh r.hm (fun ok i => ?_) true
  rw [runSub_bind]
  have hp : (RSub cap κ C).runFrom
      (liftHetMultiParty (authGMWPartyCanFinalize κ (cap κ) C i (r.st.party i) w op))
      (subOf cap κ C r.mh r.hm) =
      pure (partyCanFinalizePure κ (cap κ) C i (r.st.party i) r.mh r.hm w op,
        subOf cap κ C r.mh r.hm) := by
    dsimp only [authGMWPartyCanFinalize, partyCanFinalizePure]
    by_cases hi : i ∈ C
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact runSub_pure cap κ C _ _ _
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hfold : (RSub cap κ C).runFrom (liftHetMultiParty ((List.finRange n).foldlM
          (fun ok' j => if h : i ≠ j then do
            let okj ← authGMWCheckPeerWire κ i j h (r.st.party i) w op
            pure (ok' && okj)
          else pure ok') true)) (subOf cap κ C r.mh r.hm) =
          pure (allPeers i (fun j h => checkPeerWirePure κ i j h (r.st.party i) r.mh r.hm w op),
            subOf cap κ C r.mh r.hm) := by
        refine runSub_foldlM_ro cap κ C (List.finRange n) _ _ r.mh r.hm (fun ok' j => ?_) true
        by_cases h : i ≠ j
        · simp only [dite_eq_left h, runSub_bind, runSub_checkPeerWire cap κ C h hi,
            pure_bind, runSub_pure]
        · simp only [dite_eq_right h, runSub_pure]
      rcases op with _ | (_ | _ | _ | ⟨_, _⟩) <;> dsimp only <;> split_ifs <;>
        first | exact hfold | exact runSub_pure cap κ C _ _ _
  rw [hp, pure_bind, runSub_pure]

private theorem runSub_open (q : AuthGMWNetQ n)
    (hq : (∃ i w recp, q = .startOpen i w recp) ∨ (∃ s w recp, q = .sendOpen s w recp) ∨
      (∃ w recp, q = .finalizeOpen w recp)) (r : RealSnap n) :
    (RSub cap κ C).runFrom (liftHetMultiParty (authGMWNetHandle κ (cap κ) C q r.st))
        (subOf cap κ C r.mh r.hm) =
      let r' := realOpenStep κ (cap κ) C q r
      pure ((.ack, r'.st), subOf cap κ C r'.mh r'.hm) := by
  rcases hq with ⟨i, w, recp, rfl⟩ | ⟨sender, w, recp, rfl⟩ | ⟨w, recp, rfl⟩
  · dsimp only [authGMWNetHandle, realOpenStep]
    split_ifs with hi hg hir
    all_goals try exact runSub_pure cap κ C _ _ _
    · rw [runSub_bind, runSub_forPeers_pair cap κ C i _
        (fun role j => hmStep role (.reqMul (mpGMWMulId κ w (.pad (pairRoleOf recp j)))
          (mpGMWSpecPad κ w (pairRoleOf recp j))))
        (fun j h m hp => by
          rw [runSub_bind, runSub_qPair cap κ C h hi, pure_bind, runSub_pure]
          rfl),
        pure_bind, runSub_pure]
    · rw [runSub_bind, runSub_qPair cap κ C hir hi, pure_bind, runSub_pure]
  · dsimp only [authGMWNetHandle, realOpenStep]
    split_ifs with hne hs hg
    all_goals try exact runSub_pure cap κ C _ _ _
    rw [runSub_bind, runSub_qPair_ro cap κ C hne hs (HComMulState.stepInput_queryMul_snd _ _ _),
      pure_bind]
    cases authGMWExtractMulShare _ with
    | none => exact runSub_pure cap κ C _ _ _
    | some _ =>
      dsimp only
      rw [runSub_bind, runSub_qPair cap κ C hne hs, pure_bind, runSub_pure]
  · dsimp only [authGMWNetHandle, realOpenStep]
    split_ifs with hr hg
    all_goals try exact runSub_pure cap κ C _ _ _
    let g : Option Bool → Fin n → Option Bool := fun acc j =>
      if h : recp ≠ j then
        let rRole := pairRoleOf recp j
        match acc, (match authGMWExtractMulShare
              (pairReply r.hm recp j h (.queryMul (mpGMWMulId κ w (.pad rRole)))),
            authGMWExtractPairOpened (mpGMWPairLinOpen κ w rRole)
              (pairReply r.hm recp j h (.queryOpen (mpGMWPairLinOpen κ w rRole))) with
          | some pad, some d => some (d ^^ pad)
          | _, _ => none) with
        | some a, some b => some (a ^^ b)
        | _, _ => none
      else acc
    have hgEq : (List.finRange n).foldl g (some false) = collectPeerOpen κ w r.hm recp := rfl
    rw [runSub_bind, runSub_foldlM_ro cap κ C (List.finRange n) _ g r.mh r.hm (fun acc j => by
        by_cases h : recp ≠ j
        · simp only [g, dite_eq_left h, runSub_bind,
            runSub_qPair_ro cap κ C h hr (HComMulState.stepInput_queryMul_snd _ _ _),
            runSub_qPair_ro cap κ C h hr (HComMulState.stepInput_queryOpen_snd _ _ _),
            pure_bind, runSub_pure]
          cases acc <;> cases authGMWExtractMulShare _ <;>
            cases authGMWExtractPairOpened _ _ <;> rfl
        · simp only [g, dite_eq_right h, runSub_pure]),
      hgEq, pure_bind]
    cases collectPeerOpen κ w r.hm recp <;> exact runSub_pure cap κ C _ _ _

private theorem evalSub_net (q : AuthGMWNetQ n) (r : RealSnap n) :
    (evalSub cap κ C (authGMWNetHandle κ (cap κ) C q r.st) r.mh r.hm).map
        (fun x => (x.1.1, x.1.2, x.2)) =
      (realNetStep κ (cap κ) C q r).map
        fun p => (p.1, p.2.st, subOf cap κ C p.2.mh p.2.hm) := by
  cases q with
  | syncCommitMask sk => exact evalSub_sync cap κ C _ (.inl ⟨sk, rfl⟩) r
  | syncChallenge sk c => exact evalSub_sync cap κ C _ (.inr ⟨sk, c, rfl⟩) r
  | syncRespond sk z => exact evalSub_syncResp cap κ C sk z r
  | syncVerify sk => exact evalSub_syncVer cap κ C sk r
  | finalizeWire w op =>
    dsimp only [authGMWNetHandle, realNetStep]
    refine evalSub_of_pure cap κ C ?_
    rw [runSub_bind, runSub_canFinalize cap κ C w op r, pure_bind, runSub_pure]
    cases canFinalizePure κ (cap κ) C r.st r.mh r.hm w op <;> rfl
  | startOpen i w recp =>
    exact evalSub_of_pure cap κ C (runSub_open cap κ C _ (.inl ⟨i, w, recp, rfl⟩) r)
  | sendOpen s w recp =>
    exact evalSub_of_pure cap κ C (runSub_open cap κ C _ (.inr (.inl ⟨s, w, recp, rfl⟩)) r)
  | finalizeOpen w recp =>
    exact evalSub_of_pure cap κ C (runSub_open cap κ C _ (.inr (.inr ⟨w, recp, rfl⟩)) r)
  | abort => exact evalSub_of_pure cap κ C (runSub_pure ..)
  | initZero i =>
    dsimp only [authGMWNetHandle, realNetStep]
    split_ifs with hi
    all_goals try exact evalSub_of_pure cap κ C (runSub_pure ..)
    refine evalSub_of_pure cap κ C ?_
    rw [runSub_bind, runSub_qPairAllPeers cap κ C hi, pure_bind, runSub_pure]
  | _ =>
    -- The remaining queries are all gated on an honest caller `i ∉ C`.
    dsimp only [authGMWNetHandle, realNetStep]
    split_ifs with hi
    · exact evalSub_of_pure cap κ C (runSub_pure ..)
    with_reducible first
    | exact evalSub_of_pure cap κ C (runSub_startWire cap κ C hi _ _ r)
    | exact evalSub_of_pure cap κ C (runSub_finishInput cap κ C hi _ r)
    | exact evalSub_of_pure cap κ C (runSub_finishAnd cap κ C hi _ r)
    | exact evalSub_sacStartProd cap κ C hi _ (.inl ⟨_, _, rfl⟩) r
    | exact evalSub_sacStartProd cap κ C hi _ (.inr ⟨_, _, rfl⟩) r
    | exact evalSub_sacCoin cap κ C hi _ (.inl ⟨_, _, rfl⟩) r
    | exact evalSub_sacCoin cap κ C hi _ (.inr ⟨_, _, rfl⟩) r
    | exact evalSub_sacOpenVerify cap κ C hi _ (.inl ⟨_, _, rfl⟩) r
    | exact evalSub_sacOpenVerify cap κ C hi _ (.inr (.inl ⟨_, _, rfl⟩)) r
    | exact evalSub_sacOpenVerify cap κ C hi _ (.inr (.inr ⟨_, _, rfl⟩)) r

end RunSub

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on every
outer-network query `.outer q` for arbitrary `n` and `C`. -/
theorem closeEval_real_net {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (r : RealSnap n) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inr (.outer q)))).run (packReal cap κ C r)) =
      (realNetStep κ (cap κ) C q r).map fun p =>
        (.inr (.inl p.1), packReal cap κ C p.2) := by
  refine (closeEval_authGMWReal_net_eq n cap κ C q r.st (packSub cap κ C r.mh r.hm)).trans ?_
  have h := congrArg (PMF.map fun (t : AuthGMWNetR × AuthGMWHybridState n ×
      (RSub cap κ C).State) =>
      ((.inr (.inl t.1) : AuthGMWRealR n),
        ((t.2.1, t.2.2) : (corruptRouter C (authGMWProtocol n cap κ C)).State)))
    (evalSub_net cap κ C q r)
  simp only [PMF.map_comp] at h
  exact h

end Cslib.Crypto.Protocols.UC.AuthGMWSim

namespace Cslib.Crypto.Protocols.UC

open AuthGMWSim

/-! ### All-corrupt exact simulation (`∀ i, i ∈ C`, including `n = 0`) -/

section AllCorrupt

private theorem simPairBackdoor_of_corrupt {n : ℕ} (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (bq : HComMulBackdoor) (hs : HComMulState) (hne : hs.corrupt ≠ ∅) :
    simPairBackdoor κ C e bq hs = hs.stepBackdoor bq ∧
      ∃ res, hs.stepBackdoor bq = pure res ∧ res.2.corrupt = hs.corrupt := by
  cases bq with
  | hcomAnd _ => exact ⟨rfl, _, rfl, rfl⟩
  | computeMul _ _ =>
    refine ⟨?_, ?_⟩
    · dsimp only [simPairBackdoor, HComMulState.stepBackdoor]
      simp only [hne, ↓reduceIte]
      rfl
    · dsimp only [HComMulState.stepBackdoor]
      simp only [hne, ↓reduceIte]
      repeat' (first | exact ⟨_, rfl, rfl⟩ | split)
  | _ =>
    refine ⟨rfl, ?_⟩
    dsimp only [HComMulState.stepBackdoor]
    repeat' (first | exact ⟨_, rfl, rfl⟩ | split)

private theorem simPairRouted_of_corrupt {n : ℕ} (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (hs : HComMulState) (hne : hs.corrupt ≠ ∅) :
    ∃ res, simPairRouted κ C e subQ hs = pure res ∧
      realPairRouted C e subQ hs = pure res ∧ res.2.corrupt = hs.corrupt := by
  rcases subQ with ⟨i, x⟩ | bq
  · dsimp only [simPairRouted, realPairRouted]
    split_ifs
    · cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | none => exact ⟨_, rfl, rfl, rfl⟩
      | some role => exact ⟨_, rfl, rfl, hs.stepInput_corrupt role x⟩
    · exact ⟨_, rfl, rfl, rfl⟩
  · obtain ⟨heq, ⟨r, hs'⟩, hp, hcor⟩ := simPairBackdoor_of_corrupt κ C e bq hs hne
    refine ⟨(.inr r, hs'), ?_, ?_, hcor⟩
    · dsimp only [simPairRouted]
      rw [heq, hp, pure_bind]
    · dsimp only [realPairRouted]
      rw [hp, pure_bind]

private theorem allCorrupt_net {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin n)}
    (hall : ∀ i : Fin n, i ∈ C) (q : AuthGMWNetQ n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) :
    ∃ rep st', realNetStep κ (cap κ) C q ⟨s.st, s.mh, s.hm⟩ = PMF.pure (rep, ⟨st', s.mh, s.hm⟩) ∧
      simRun cap C (simNet κ (cap κ) C q s) sF = PMF.pure ((rep, { s with st := st' }), sF) := by
  have hH : ¬ (Finset.univ \ C).Nonempty := fun ⟨i, hi⟩ => (Finset.mem_sdiff.mp hi).2 (hall i)
  have hpiv : pivot? C = none := by simp [pivot?, hH]
  cases q with
  | initZero i | startWire i _ _ | finishInputShare i _ | finishAndShare i _
  | sacStart i _ _ | sacFinishProd i _ _ | sacCommitCoin i _ _ | sacOpenCoin i _ _
  | sacOpenD i _ _ | sacOpenV i _ _ | sacVerify i _ _ =>
    exact ⟨.ack, s.st, by simp [realNetStep, hall i], by simp [simNet, hall i, simRun_pure]⟩
  | syncCommitMask sk | syncChallenge sk _ | syncRespond sk _ | syncVerify sk =>
    cases hch : s.st.pub.syncChallenge sk <;>
      simp only [realNetStep, realSyncStep, simNet, simSync, hch, hall, not_true_eq_false,
        decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
      repeat' (first | exact ⟨_, _, rfl, simRun_pure ..⟩ | split)
  | finalizeWire w _ =>
    have hsr : setReadyAll C w s.st = s.st :=
      AuthGMWHybridState.ext (funext fun i => by simp [setReadyAll, hall i]) rfl
    exact ⟨.ack, s.st, by simp [realNetStep, hsr], by simp [simNet, hpiv, simRun_pure]⟩
  | startOpen i _ _ | sendOpen i _ _ | finalizeOpen _ i =>
    exact ⟨.ack, s.st, by simp [realNetStep, realOpenStep, hall i],
      by simp [simNet, simOpen, hall i, simRun_pure]⟩
  | abort =>
    have hsa : setAbortAll C s.st = s.st :=
      AuthGMWHybridState.ext (funext fun i => by simp [setAbortAll, hall i]) rfl
    exact ⟨.ack, s.st, by simp [realNetStep, hsa], by simp [simNet, hpiv, simRun_pure]⟩

private theorem allCorrupt_step_det {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin n)}
    (hall : ∀ i : Fin n, i ∈ C) (q : ExecQ n) (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (hcor : ∀ e, (s.hm e).corrupt = edgeCorrupt C e) :
    ∃ (r : ExecSpec n q) (s' : AuthGMWSimState n),
      Machine.closeEval (((RealM cap κ C).handle q).run (packReal cap κ C ⟨s.st, s.mh, s.hm⟩)) =
        PMF.pure (r, packReal cap κ C ⟨s'.st, s'.mh, s'.hm⟩) ∧
      Machine.closeEval (((IdealM cap κ C).handle q).run (s, sF)) = PMF.pure (r, (s', sF)) ∧
      ∀ e, (s'.hm e).corrupt = edgeCorrupt C e := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (oq | ⟨j, subQ⟩))
  · refine ⟨none, s, ?_, ?_, hcor⟩
    · exact (closeEval_authGMWReal_party n cap κ C i x s.st (packSub cap κ C s.mh s.hm)).trans
        (ite_eq_left (hall i))
    · exact (closeEval_ideal_party cap κ C i x s sF).trans (ite_eq_left (hall i))
  · exact ⟨.inl none, s,
      closeEval_authGMWReal_routedParty n cap κ C i x s.st (packSub cap κ C s.mh s.hm),
      closeEval_ideal_routedParty cap κ C i x s sF, hcor⟩
  · obtain ⟨rep, st', hr, hi⟩ := allCorrupt_net cap κ hall oq s sF
    refine ⟨.inr (.inl rep), { s with st := st' }, ?_, ?_, hcor⟩
    · exact (closeEval_real_net cap κ C oq ⟨s.st, s.mh, s.hm⟩).trans
        (by rw [hr, PMF.pure_map])
    · exact (closeEval_ideal_net cap κ C oq s sF).trans (by
        rw [hi, PMF.pure_map]
        rfl)
  · refine Fin.cases (fun subQ => ?_) (fun e subQ => ?_) j subQ
    · let res := routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ s.mh
      refine ⟨.inr (.inr ⟨0, res.1⟩), { s with mh := res.2 }, ?_,
        closeEval_ideal_subNet_mh cap κ C subQ s sF, hcor⟩
      refine (closeEval_authGMWReal_subNet_multiHCom n cap κ C subQ s.st
        (packSub cap κ C s.mh s.hm)).trans ?_
      exact congrArg (fun x => PMF.pure ((.inr (.inr ⟨0, res.1⟩) : AuthGMWRealR n),
        ((s.st, x) : (RealM cap κ C).State))) (update_packSub_zero cap κ C s.mh res.2 s.hm)
    · have hne : (s.hm e).corrupt ≠ ∅ := by
        rw [hcor e]
        exact Finset.ne_empty_of_mem (a := (0 : Fin 2))
          (by simp [edgeCorrupt, pairCorrupt, hall])
      obtain ⟨res, hsim, hreal, hrc⟩ := simPairRouted_of_corrupt κ C e subQ (s.hm e) hne
      refine ⟨.inr (.inr ⟨e.succ, res.1⟩), { s with hm := Function.update s.hm e res.2 },
        ?_, ?_, fun e' => ?_⟩
      · exact (closeEval_real_subNet_pair cap κ C e subQ ⟨s.st, s.mh, s.hm⟩).trans
          (by rw [hreal, ProbComp.eval_pure, PMF.pure_map])
      · refine (closeEval_ideal_subNet_pair cap κ C e subQ s sF).trans ?_
        rw [hsim, ProbComp.eval_pure, PMF.pure_map]
        rfl
      · by_cases he : e' = e <;> simp [he, hrc, hcor]

/-- Exact `0`-error simulation when every party is statically corrupted (`∀ i, i ∈ C`, including
`n = 0`): for every environment `Z`, the dummy-adversary execution of `authGMWProtocol n cap` and
the execution of `fAuthGMW n cap` with simulator `authGMWSim n cap` have equal output
distributions. This covers only the all-corrupt case; corruption sets with an honest party are
not handled here, so this is not a `Realizes` statement. -/
theorem eval_exec_authGMW_allCorrupt {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin n)}
    (hall : ∀ i : Fin n, i ∈ C)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWRealQ n) (AuthGMWRealR n))
    (z : List Bool) :
    (exec (authGMWProtocol n cap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fAuthGMW n cap).toProtocol (authGMWSim n cap) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  let inv : IdealState n → Prop := fun st => ∀ e, (st.1.hm e).corrupt = edgeCorrupt C e
  let μ : IdealState n → PMF (RealM cap κ C).State :=
    fun st => PMF.pure (packReal cap κ C ⟨st.1.st, st.1.mh, st.1.hm⟩)
  refine Machine.eval_run_eq_of_kernel (RealM cap κ C) (IdealM cap κ C) inv μ
    (fun q ⟨s, sF⟩ hs => ?_) (fun q ⟨s, sF⟩ hs y hy => ?_) ?_ (fun st hst => ?_) (Z κ z)
  · obtain ⟨r, s', hr, hi, _⟩ := allCorrupt_step_det cap κ hall q s sF hs
    dsimp only [μ]
    rw [PMF.pure_bind]
    refine hr.trans ?_
    symm
    let g : ExecSpec n q × IdealState n → PMF (ExecSpec n q × (RealM cap κ C).State) :=
      fun y => (PMF.pure (packReal cap κ C ⟨y.2.1.st, y.2.1.mh, y.2.1.hm⟩)).map fun s₁ => (y.1, s₁)
    exact (congrArg (fun d => d.bind g) hi).trans
      ((PMF.pure_bind (r, (s', sF)) g).trans (PMF.pure_map _ _))
  · obtain ⟨r, s', _, hi, hcor'⟩ := allCorrupt_step_det cap κ hall q s sF hs
    have hy' : y = (r, (s', sF)) := (PMF.mem_support_pure_iff _ _).mp (hi ▸ hy)
    subst hy'
    exact hcor'
  · refine (eval_real_init cap κ C).trans ?_
    symm
    exact (congrArg (fun d : PMF (IdealState n) => d.bind μ) (eval_ideal_init cap κ C)).trans
      (PMF.pure_bind _ _)
  · have hst' : st = (initState n κ (cap κ) C, ({ cap := cap κ } : AuthGMWState n)) :=
      (PMF.mem_support_pure_iff _ _).mp (eval_ideal_init cap κ C ▸ hst)
    subst hst'
    exact fun _ => rfl

end AllCorrupt

end Cslib.Crypto.Protocols.UC

end
