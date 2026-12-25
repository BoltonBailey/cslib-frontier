/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Hybrid
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate

/-!
# Exact Simulation and UC Execution Equivalence for `authGMWWordProtocol`

Proves that the association-list word-state definitions in `AuthGMWWordState.Hybrid`
(`authGMWSubFamilyWord`, `authGMWHybridWord`, `authGMWWordProtocol`) are unconditionally
execution-equivalent to `authGMWSubFamily`, `authGMWHybrid`, and `authGMWProtocol` for every party
count `n : ℕ` (including `n = 0` and `n = 1`), adversary, static corruption set, environment,
security parameter, and auxiliary word (#1212).

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.map_netHandleWord`: exact monadic simulation of
  `authGMWNetHandle` by `netHandleWord` along `HybridState.toHybridState c` on every state
  (including off-image decoded states).
* `Cslib.Crypto.Protocols.UC.eval_exec_composeHetFamily_authGMWHybridWord_eq`: exact UC execution
  equivalence replacing `authGMWHybrid n cap` by `authGMWHybridWord n cap` over any subroutine
  family `σ`.
* `Cslib.Crypto.Protocols.UC.eval_exec_authGMWSubFamilyWord_eq`: exact UC execution equivalence for
  every subroutine session `j : Fin (pairCount n + 1)`.
* `Cslib.Crypto.Protocols.UC.eval_exec_authGMWWordProtocol_eq`: exact UC execution equivalence
  between `authGMWWordProtocol n cap` and `authGMWProtocol n cap` for every `n : ℕ`.

## Scope and guarantees

All equivalences hold in this library's fixed-`n`, static-corruption, pull-based UC model
(`Execution.lean`, `HetMultiSession.lean`). No UC realization of `fAuthGMW n cap` and no
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

namespace AuthGMWWordState

/-! ### Association-list update and predicate simulation lemmas -/

private theorem wireCmdAt_cons_upd {n c w : ℕ} {op : AuthGMWWireOp n} (hop : op.inBounds c = true)
    (p : PartyState n) (iv : List (ℕ × Bool)) :
    PartyState.wireCmdAt c
      { p with wire := { p.wire with wireCmd := (w, op) :: p.wire.wireCmd, inputVal := iv } } =
      Function.update (p.wireCmdAt c) w (some op) := by
  funext w'
  dsimp only [PartyState.wireCmdAt]
  by_cases hw : w' = w
  · subst hw; simp [List.lookup_cons_self, hop]
  · simp only [List.lookup_cons_eq_ite, hw, ↓reduceIte, Function.update_of_ne hw]
    rfl

private theorem toHybridState_updParty {n c : ℕ} (st : HybridState n) (i : Fin n)
    (p : PartyState n) :
    (st.updParty i p).toHybridState c = (st.toHybridState c).updParty i (p.toPartyState c) := by
  refine AuthGMWHybridState.ext (funext fun j => ?_) rfl
  by_cases hj : j = i <;>
    simp [HybridState.toHybridState, HybridState.updParty, AuthGMWHybridState.updParty, hj]

private theorem toHybridState_updShare {n c : ℕ} (st : HybridState n) (i : Fin n) (w : ℕ)
    (sh : Bool) :
    (st.updShare i w sh).toHybridState c = authGMWUpdShare (st.toHybridState c) i w sh := by
  dsimp only [HybridState.updShare, HybridState.updWire, authGMWUpdShare]
  rw [toHybridState_updParty]
  congr 1
  apply AuthGMWPartyState.ext <;>
    first
    | rfl
    | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
    | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _

private theorem toHybridState_updSyncCh {n c : ℕ} (st : HybridState n) (sk : AuthGMWSyncKey n)
    (b : Bool) :
    (st.updSyncCh sk b).toHybridState c = authGMWUpdSyncCh (st.toHybridState c) sk b :=
  AuthGMWHybridState.ext rfl
    (AuthGMWPubState.ext (ForMathlib.List.lookup_cons_eq_functionUpdate sk b _) rfl rfl)

private theorem toHybridState_updSyncResp {n c : ℕ} (st : HybridState n) (sk : AuthGMWSyncKey n)
    (b : Bool) :
    (st.updSyncResp sk b).toHybridState c = authGMWUpdSyncResp (st.toHybridState c) sk b :=
  AuthGMWHybridState.ext rfl
    (AuthGMWPubState.ext rfl (ForMathlib.List.lookup_cons_eq_functionUpdate sk b _) rfl)

private theorem toHybridState_updOpenReady {n c : ℕ} (st : HybridState n) (i : Fin n) (w : ℕ)
    (r : Fin n) :
    (st.updOpenReady i w r).toHybridState c = authGMWUpdOpenReady (st.toHybridState c) i w r :=
  AuthGMWHybridState.ext rfl
    (AuthGMWPubState.ext rfl rfl (ForMathlib.List.contains_cons_eq_functionUpdate _ _))

private theorem toHybridState_setReadyAll {n c : ℕ} (C : Finset (Fin n)) (w : ℕ)
    (st : HybridState n) :
    (st.setReadyAll C w).toHybridState c =
      { st.toHybridState c with party := fun i =>
          if i ∈ C then (st.toHybridState c).party i
          else { (st.toHybridState c).party i with
            ready := Function.update ((st.toHybridState c).party i).ready w true } } := by
  refine AuthGMWHybridState.ext (funext fun i => ?_) rfl
  dsimp only [HybridState.toHybridState, HybridState.setReadyAll]
  split_ifs
  · rfl
  · apply AuthGMWPartyState.ext <;>
      first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _

private theorem toHybridState_setAbortAll {n c : ℕ} (C : Finset (Fin n)) (st : HybridState n) :
    (st.setAbortAll C).toHybridState c = authGMWSetAbort C (st.toHybridState c) := by
  dsimp only [HybridState.setAbortAll, authGMWSetAbort]
  split_ifs
  · refine AuthGMWHybridState.ext (funext fun i => ?_) rfl
    dsimp only [HybridState.toHybridState]; split_ifs <;> rfl
  · rfl

private theorem syncSlotReady_eq {n c : ℕ} (p : PartyState n) (w : ℕ) (k : AuthGMWSyncKind) :
    syncSlotReady c p w k = authGMWSyncSlotReady (p.toPartyState c) w k := by
  cases k with
  | share => rfl
  | locAnd | cross | sacMask _ =>
    dsimp only [syncSlotReady, authGMWSyncSlotReady, PartyState.toPartyState]
    rcases p.wireCmdAt c w with _ | (_ | (_ | _ | _ | _)) <;> simp [wireOpAsAnd]

private theorem syncLocalBit_eq {n c : ℕ} (p : PartyState n) (w : ℕ) (v : Fin n)
    (k : AuthGMWSyncKind) :
    syncLocalBit p w v k = authGMWSyncLocalBit (p.toPartyState c) w v k := by
  cases k <;> rfl

private theorem stepInput_toPartyState {n : ℕ} (c : ℕ) (i : Fin n) (x : AuthGMWInput n)
    (p : PartyState n) :
    Prod.map id (PartyState.toPartyState c) (p.stepInput c i x) =
      (p.toPartyState c).onInput c i x := by
  cases x <;> dsimp only [PartyState.stepInput, AuthGMWPartyState.onInput]
  case commitInput w owner b =>
    change _ = if w < c ∧ (p.wireCmdAt c w).isNone then _ else _
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> first | rfl | exact Prod.ext rfl (by apply AuthGMWPartyState.ext <;> first
      | rfl | exact wireCmdAt_cons_upd rfl p _
      | exact ForMathlib.List.lookup_cons_eq_functionUpdate _ _ _)
  case gate w g =>
    change _ = if w < c ∧ g.inBounds c ∧ (p.wireCmdAt c w).isNone then _ else _
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    split_ifs with h <;> first | rfl | exact Prod.ext rfl (by apply AuthGMWPartyState.ext <;>
      first | rfl | exact wireCmdAt_cons_upd (op := .gate g) h.2.1 p _)
  case openTo w r =>
    simp only [decide_eq_true_eq]; split_ifs <;> first | rfl | exact Prod.ext rfl (by
      apply AuthGMWPartyState.ext <;> first | rfl |
        exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)
  all_goals
    simp only [apply_ite (Prod.map id (PartyState.toPartyState c)), Prod.map_apply, id_eq,
      Bool.and_eq_true, decide_eq_true_eq]
    exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl rfl)

/-! ### Monadic simulation helpers and `map_netHandleWord` -/

private theorem map_ite_eq {m : Type → Type} [Functor m] {α β : Type} (f : α → β)
    {P : Prop} [Decidable P] {t e : m α} {t' e' : m β}
    (ht : f <$> t = t') (he : f <$> e = e') :
    f <$> (if P then t else e) = if P then t' else e' := by
  split_ifs <;> assumption

private theorem map_pure_upd {n c : ℕ} (st : HybridState n) (i : Fin n)
    {p' : PartyState n} {q : AuthGMWPartyState n} (hp : p'.toPartyState c = q) :
    Prod.map id (HybridState.toHybridState c) <$>
        (pure (AuthGMWNetR.ack, st.updParty i p') :
          ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)) =
      pure (.ack, (st.toHybridState c).updParty i q) := by
  rw [map_pure]
  dsimp only [Prod.map_apply, id_eq]
  rw [toHybridState_updParty, hp]

private theorem map_bind_opt {n c : ℕ} {α : Type}
    {m₁ m₂ : ProbOracleComp (AuthGMWSubSpec n) (Option α)}
    {k₁ : Option α → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    {k₂ : Option α → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n)}
    (hm : m₁ = m₂)
    (h0 : Prod.map id (HybridState.toHybridState c) <$> k₁ none = k₂ none)
    (h1 : ∀ a, Prod.map id (HybridState.toHybridState c) <$> k₁ (some a) = k₂ (some a)) :
    Prod.map id (HybridState.toHybridState c) <$> (m₁ >>= k₁) = m₂ >>= k₂ := by
  rw [hm, map_bind]
  exact bind_congr fun o => by cases o; exacts [h0, h1 _]

private theorem map_seq_eq {n c : ℕ} {α : Type}
    {a : ProbOracleComp (AuthGMWSubSpec n) α}
    {k₁ : α → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    {k₂ : α → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n)}
    (h : ∀ x, Prod.map id (HybridState.toHybridState c) <$> k₁ x = k₂ x) :
    Prod.map id (HybridState.toHybridState c) <$> (a >>= k₁) = a >>= k₂ := by
  rw [map_bind]; exact bind_congr h

private theorem map_seq_updParty {n c : ℕ} {β : Type} (st : HybridState n) (i : Fin n)
    {a : ProbOracleComp (AuthGMWSubSpec n) β} {p' : PartyState n} {q : AuthGMWPartyState n}
    (hp : p'.toPartyState c = q) :
    Prod.map id (HybridState.toHybridState c) <$>
        (a >>= fun _ => pure (AuthGMWNetR.ack, st.updParty i p')) =
      (a >>= fun _ => pure (.ack, (st.toHybridState c).updParty i q)) :=
  map_seq_eq fun _ => map_pure_upd st i hp

private theorem map_and_guard {n c : ℕ} (cmd : Option (AuthGMWWireOp n)) (st : HybridState n)
    (f : ℕ → ℕ → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n))
    (g : ℕ → ℕ → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n))
    (h : ∀ w₁ w₂, Prod.map id (HybridState.toHybridState c) <$> f w₁ w₂ = g w₁ w₂) :
    Prod.map id (HybridState.toHybridState c) <$>
        (match wireOpAsAnd cmd with | some (w₁, w₂) => f w₁ w₂ | none => pure (.ack, st)) =
      (match cmd with
        | some (.gate (.and w₁ w₂)) => g w₁ w₂
        | _ => pure (.ack, st.toHybridState c)) := by
  rcases cmd with _ | (_ | (_ | _ | _ | ⟨w₁, w₂⟩))
  all_goals first | exact map_pure _ _ | exact h w₁ w₂

private theorem map_and_guard_any {n c : ℕ} (cmd : Option (AuthGMWWireOp n)) (st : HybridState n)
    (f : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n))
    (g : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n))
    (h : Prod.map id (HybridState.toHybridState c) <$> f = g) :
    Prod.map id (HybridState.toHybridState c) <$>
        (match wireOpAsAnd cmd with | some _ => f | none => pure (.ack, st)) =
      (match cmd with
        | some (.gate (.and _ _)) => g
        | _ => pure (.ack, st.toHybridState c)) := by
  rcases cmd with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
  all_goals first | exact map_pure _ _ | exact h

private theorem toPartyState_startLin {n c : ℕ} (p : PartyState n) (w : ℕ) (sh : Bool) :
    ({ p with wire := { p.wire with
        started := w :: p.wire.started
        share := (w, sh) :: p.wire.share } } : PartyState n).toPartyState c =
      { p.toPartyState c with
        started := Function.update (p.toPartyState c).started w true
        shareCommitted := Function.update (p.toPartyState c).shareCommitted w true
        share := Function.update (p.toPartyState c).share w sh } := by
  apply AuthGMWPartyState.ext <;> first
    | rfl
    | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _
    | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
    | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _

private theorem map_netStartWire {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (op : AuthGMWWireOp n) (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netStartWire κ c C i w op st =
      authGMWNetHandle κ c C (.startWire i w op) (st.toHybridState c) := by
  dsimp only [netStartWire, authGMWNetHandle, authGMWHandleStartWire]
  refine map_ite_eq _ (map_pure _ _) ?_
  rw [AuthGMWWireOp.depsReady_eq _ (fun _ => rfl)]; refine map_ite_eq _ ?_ (map_pure _ _)
  cases op with
  | input owner =>
    dsimp only [wireOpAsInput]; refine map_ite_eq _ ?_ (map_pure _ _)
    by_cases hio : i = owner <;>
      [simp only [dite_eq_left hio]; simp only [dite_eq_right hio]] <;>
      exact map_seq_updParty st i (by apply AuthGMWPartyState.ext <;>
        first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)
  | gate g =>
    cases g <;>
      dsimp only [wireOpAsInput, wireOpAsAnd, localShareWord, mpGMWLocalShare, mpGMWGateOpen] <;>
      repeat refine map_seq_eq fun _ => ?_
    all_goals exact map_pure_upd st i (by first | exact toPartyState_startLin _ _ _ |
      (apply AuthGMWPartyState.ext <;> first | rfl |
        exact ForMathlib.List.contains_cons_eq_functionUpdate _ _ |
        exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _))

private theorem map_netFinishInput {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netFinishInput κ c C i w st =
      authGMWNetHandle κ c C (.finishInputShare i w) (st.toHybridState c) := by
  dsimp only [netFinishInput, authGMWNetHandle, authGMWHandleFinishInput]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  change _ = match (st.party i).wireCmdAt c w with | some (.input owner) => _ | _ => _
  rcases (st.party i).wireCmdAt c w with _ | (_ | _) <;>
    dsimp only [wireOpAsInput] <;> try exact map_pure _ _
  rename_i owner
  by_cases hio : i = owner
  · simp only [dite_eq_left hio, map_bind]
    exact bind_congr fun o => by cases o <;> first | exact map_pure _ _ |
      (simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_updShare]; rfl)
  · simp only [dite_eq_right hio, map_bind]
    exact bind_congr fun rm => by cases authGMWExtractMulShare rm <;> first | exact map_pure _ _ |
      simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_updShare]

private theorem map_netFinishAnd {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netFinishAnd κ c C i w st =
      authGMWNetHandle κ c C (.finishAndShare i w) (st.toHybridState c) := by
  dsimp only [netFinishAnd, authGMWNetHandle, authGMWHandleFinishAnd]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard_any ((st.party i).wireCmdAt c w) st _ _
    (map_seq_eq fun _ => map_ite_eq _ ?_ (map_pure _ _))
  repeat refine map_seq_eq fun _ => ?_
  refine map_pure_upd st i (by apply AuthGMWPartyState.ext <;>
    first | rfl | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _ |
      exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _ |
      (funext k; dsimp only [HybridState.toHybridState, PartyState.toPartyState]
       by_cases hk : k.1 = w <;> simp [List.lookup_cons_eq_ite, hk]))

private theorem map_netSacStart {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacStart κ c C i w t st =
      authGMWNetHandle κ c C (.sacStart i w t) (st.toHybridState c) := by
  dsimp only [netSacStart, authGMWNetHandle, authGMWHandleSacStartProd]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard ((st.party i).wireCmdAt c w) st _ _ fun _ _ => ?_
  repeat refine map_seq_eq fun _ => ?_
  exact map_pure_upd st i (by apply AuthGMWPartyState.ext <;>
    first | rfl | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _ |
      exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _)

private theorem map_netSacFinishProd {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacFinishProd κ c C i w t st =
      authGMWNetHandle κ c C (.sacFinishProd i w t) (st.toHybridState c) := by
  dsimp only [netSacFinishProd, authGMWNetHandle, authGMWHandleSacStartProd]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard ((st.party i).wireCmdAt c w) st _ _ fun _ _ =>
    map_bind_opt rfl (map_pure _ _) fun _ => map_seq_updParty st i ?_
  apply AuthGMWPartyState.ext <;>
    first | rfl | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _ |
      exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _

private theorem map_netSacCommitCoin {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacCommitCoin κ c C i w t st =
      authGMWNetHandle κ c C (.sacCommitCoin i w t) (st.toHybridState c) := by
  dsimp only [netSacCommitCoin, authGMWNetHandle, authGMWHandleSacCoin]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard_any ((st.party i).wireCmdAt c w) st _ _
    (map_seq_eq fun _ => map_ite_eq _ ?_ (map_pure _ _))
  repeat refine map_seq_eq fun _ => ?_
  exact map_pure_upd st i (by apply AuthGMWPartyState.ext <;>
    first | rfl | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _ |
      exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _)

private theorem map_netSacOpenCoin {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacOpenCoin κ c C i w t st =
      authGMWNetHandle κ c C (.sacOpenCoin i w t) (st.toHybridState c) := by
  dsimp only [netSacOpenCoin, authGMWNetHandle, authGMWHandleSacCoin]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_seq_eq fun _ => map_ite_eq _ ?_ (map_pure _ _)
  exact map_seq_eq fun _ => map_pure_upd st i (by
    apply AuthGMWPartyState.ext <;>
      first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)

private theorem map_netSacOpenD {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacOpenD κ c C i w t st =
      authGMWNetHandle κ c C (.sacOpenD i w t) (st.toHybridState c) := by
  dsimp only [netSacOpenD, authGMWNetHandle, authGMWHandleSacOpenVerify]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard ((st.party i).wireCmdAt c w) st _ _ fun _ _ =>
    map_bind_opt rfl (map_pure _ _) fun _ => map_seq_updParty st i ?_
  apply AuthGMWPartyState.ext <;>
    first | rfl | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _ |
      exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _

private theorem map_netSacOpenV {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacOpenV κ c C i w t st =
      authGMWNetHandle κ c C (.sacOpenV i w t) (st.toHybridState c) := by
  dsimp only [netSacOpenV, authGMWNetHandle, authGMWHandleSacOpenVerify]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard ((st.party i).wireCmdAt c w) st _ _ fun _ _ =>
    map_bind_opt rfl (map_pure _ _) fun _ => map_seq_updParty st i ?_
  apply AuthGMWPartyState.ext <;>
    first | rfl | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _ |
      exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _

private theorem map_netSacVerify {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacVerify κ c C i w t st =
      authGMWNetHandle κ c C (.sacVerify i w t) (st.toHybridState c) := by
  dsimp only [netSacVerify, authGMWNetHandle, authGMWHandleSacOpenVerify]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard ((st.party i).wireCmdAt c w) st _ _ fun _ _ =>
    map_bind_opt rfl (map_pure _ _) fun _ => map_ite_eq _ (map_pure_upd st i ?_) (map_pure _ _)
  apply AuthGMWPartyState.ext <;>
    first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _

private theorem map_netSyncCommitMask {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSyncCommitMask κ c C sk st =
      authGMWHandleSync κ c C (.syncCommitMask sk) (st.toHybridState c) := by
  dsimp only [netSyncCommitMask, authGMWHandleSync]
  by_cases hne : sk.sender ≠ sk.verifier
  · simp only [dite_eq_left hne, syncSlotReady_eq]
    refine map_ite_eq _ ?_ (map_pure _ _)
    repeat refine map_seq_eq fun _ => ?_
    exact map_pure_upd st sk.sender (by
      apply AuthGMWPartyState.ext <;>
        first
        | rfl
        | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
        | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _)
  · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]

private theorem map_netSyncChallenge {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSyncChallenge κ c C sk b st =
      authGMWHandleSync κ c C (.syncChallenge sk b) (st.toHybridState c) := by
  dsimp only [netSyncChallenge, authGMWHandleSync]
  by_cases hne : sk.verifier ≠ sk.sender
  · simp only [dite_eq_left hne]
    refine map_ite_eq _ (map_ite_eq _ ?_ ?_) (map_pure _ _)
    · simp only [map_pure, Prod.map_apply, id_eq, toHybridState_updSyncCh]
    · repeat refine map_seq_eq fun _ => ?_
      refine map_ite_eq _ ?_ (map_pure _ _)
      simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_updSyncCh]
  · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]

private theorem map_netSyncRespond {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (b : Bool) (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSyncRespond κ c C sk b st =
      authGMWHandleSync κ c C (.syncRespond sk b) (st.toHybridState c) := by
  dsimp only [netSyncRespond, authGMWHandleSync]
  by_cases hne : sk.sender ≠ sk.verifier
  · simp only [dite_eq_left hne]
    have hch : (st.toHybridState c).pub.syncChallenge sk = st.pub.syncChallenge.lookup sk := rfl
    refine map_ite_eq _ ?_ (map_pure _ _); rw [hch]
    cases st.pub.syncChallenge.lookup sk with
    | none => exact map_pure _ _
    | some _ =>
      refine map_ite_eq _
        (by simp only [map_pure, Prod.map_apply, id_eq, toHybridState_updSyncResp])
        (by simp only [syncSlotReady_eq, syncLocalBit_eq (c := c)]
            exact map_ite_eq _ (by simp only [map_bind, map_pure, Prod.map_apply, id_eq,
              toHybridState_updSyncResp]; rfl) (map_pure _ _))
  · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]

private theorem map_netSyncVerify {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSyncVerify κ c C sk st =
      authGMWHandleSync κ c C (.syncVerify sk) (st.toHybridState c) := by
  dsimp only [netSyncVerify, authGMWHandleSync]
  by_cases hne : sk.verifier ≠ sk.sender
  · simp only [dite_eq_left hne]
    have hch : (st.toHybridState c).pub.syncChallenge sk = st.pub.syncChallenge.lookup sk := rfl
    have hrs : (st.toHybridState c).pub.syncResponse sk = st.pub.syncResponse.lookup sk := rfl
    refine map_ite_eq _ ?_ (map_pure _ _)
    rw [hch, hrs]
    cases st.pub.syncChallenge.lookup sk <;> cases st.pub.syncResponse.lookup sk <;>
      dsimp only <;> try exact map_pure _ _
    repeat refine map_seq_eq fun _ => ?_
    refine map_ite_eq _ (map_pure_upd st sk.verifier ?_) (map_pure _ _)
    apply AuthGMWPartyState.ext <;>
      first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _
  · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]

private theorem checkPeerWire_eq {n : ℕ} (κ c : ℕ) (i j : Fin n) (hne : i ≠ j)
    (p : PartyState n) (w : ℕ) (op : AuthGMWWireOp n) :
    checkPeerWire κ i j hne p w op = authGMWCheckPeerWire κ i j hne (p.toPartyState c) w op := by
  dsimp only [checkPeerWire, authGMWCheckPeerWire]
  rcases op with _ | (_ | _ | _ | _) <;> rfl

private theorem partyCanFinalize_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (p : PartyState n) (w : ℕ) (op : AuthGMWWireOp n) :
    partyCanFinalize κ c C i p w op =
      authGMWPartyCanFinalize κ c C i (p.toPartyState c) w op := by
  have hsac : (if (wireOpAsAnd (some op)).isSome then allSacVerified κ p w else true) =
      (match op with
        | .gate (.and _ _) => authGMWAllSacVerified κ (p.toPartyState c) w
        | _ => true) := by
    rcases op with _ | (_ | _ | _ | _) <;> rfl
  dsimp only [partyCanFinalize, authGMWPartyCanFinalize]
  simp only [hsac, checkPeerWire_eq κ c]
  rfl

private theorem map_netStartOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (r : Fin n) (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netStartOpen κ c C i w r st =
      authGMWNetHandle κ c C (.startOpen i w r) (st.toHybridState c) := by
  dsimp only [netStartOpen, authGMWNetHandle]
  refine map_ite_eq _ (map_ite_eq _
      (by simp only [map_pure, Prod.map_apply, id_eq, toHybridState_updOpenReady]) (map_pure _ _))
    (map_ite_eq _ ?_ (map_pure _ _))
  by_cases hir : i = r <;> [simp only [dite_eq_left hir]; simp only [dite_eq_right hir]] <;>
    refine map_seq_eq fun _ => ?_
  all_goals
    simp only [map_pure, Prod.map_apply, id_eq, HybridState.updOpen, toHybridState_updOpenReady,
      toHybridState_updParty]
    refine congrArg pure (Prod.ext rfl (congrArg (authGMWUpdOpenReady · i w r)
      (congrArg ((st.toHybridState c).updParty i) ?_)))
    apply AuthGMWPartyState.ext <;>
      first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _

private theorem map_netSendOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sender : Fin n)
    (w : ℕ) (r : Fin n) (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSendOpen κ c C sender w r st =
      authGMWNetHandle κ c C (.sendOpen sender w r) (st.toHybridState c) := by
  dsimp only [netSendOpen, authGMWNetHandle]
  by_cases hne : sender ≠ r
  · simp only [dite_eq_left hne]
    refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
    refine map_seq_eq fun rm => ?_
    cases authGMWExtractMulShare rm with
    | none => exact map_pure _ _
    | some _ =>
      exact map_seq_eq fun _ => map_pure_upd st sender (by
        apply AuthGMWPartyState.ext <;>
          first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)
  · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]

private theorem map_netFinalizeOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (w : ℕ) (r : Fin n)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netFinalizeOpen κ c C w r st =
      authGMWNetHandle κ c C (.finalizeOpen w r) (st.toHybridState c) := by
  dsimp only [netFinalizeOpen, authGMWNetHandle]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  exact map_bind_opt rfl (map_pure _ _) fun _ => map_pure_upd st r (by
    apply AuthGMWPartyState.ext <;>
      first | rfl | exact ForMathlib.List.lookup_cons_eq_functionUpdate _ _ _)

/-- `netHandleWord` exactly simulates `authGMWNetHandle` along `HybridState.toHybridState c` for
every state `st` (including off-image decoded states). -/
theorem map_netHandleWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netHandleWord κ c C q st =
      authGMWNetHandle κ c C q (st.toHybridState c) := by
  cases q with
  | initZero i =>
    dsimp only [netHandleWord, netInitZero, authGMWNetHandle]
    refine map_ite_eq _ (map_pure _ _) (map_ite_eq _
      (map_seq_eq fun _ => map_pure_upd st i rfl) (map_pure _ _))
  | startWire i w op => exact map_netStartWire κ c C i w op st
  | finishInputShare i w => exact map_netFinishInput κ c C i w st
  | finishAndShare i w => exact map_netFinishAnd κ c C i w st
  | sacStart i w t => exact map_netSacStart κ c C i w t st
  | sacFinishProd i w t => exact map_netSacFinishProd κ c C i w t st
  | sacCommitCoin i w t => exact map_netSacCommitCoin κ c C i w t st
  | sacOpenCoin i w t => exact map_netSacOpenCoin κ c C i w t st
  | sacOpenD i w t => exact map_netSacOpenD κ c C i w t st
  | sacOpenV i w t => exact map_netSacOpenV κ c C i w t st
  | sacVerify i w t => exact map_netSacVerify κ c C i w t st
  | syncCommitMask sk => exact map_netSyncCommitMask κ c C sk st
  | syncChallenge sk b => exact map_netSyncChallenge κ c C sk b st
  | syncRespond sk b => exact map_netSyncRespond κ c C sk b st
  | syncVerify sk => exact map_netSyncVerify κ c C sk st
  | finalizeWire w op =>
    dsimp only [netHandleWord, netFinalizeWire, authGMWNetHandle]
    simp only [partyCanFinalize_eq, map_bind, map_pure, Prod.map_apply, id_eq]
    refine bind_congr fun ok => by cases ok <;> simp [toHybridState_setReadyAll]
  | startOpen i w r => exact map_netStartOpen κ c C i w r st
  | sendOpen s w r => exact map_netSendOpen κ c C s w r st
  | finalizeOpen w r => exact map_netFinalizeOpen κ c C w r st
  | abort =>
    simp only [netHandleWord, authGMWNetHandle, map_pure, Prod.map_apply, id_eq,
      toHybridState_setAbortAll]

end AuthGMWWordState

/-! ### Exact UC execution equivalence -/

private theorem pkgWrap_authGMWHybridWord_handle_map {n : ℕ} (cap : ℕ → ℕ)
    {NQ NR : Fin (pairCount n + 1) → Type} (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × AuthGMWInput n) ⊕ HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n) NQ)
    (s : AuthGMWWordState.HybridState n) :
    let inj := fun (j : Fin (pairCount n + 1)) (r : NR j) =>
      (⟨j, r⟩ : (m : Fin (pairCount n + 1)) × NR m)
    ((pkgMultiHybridWrap (NQ := NQ) inj (authGMWHybrid n cap κ C)).handle q).run
        (s.toHybridState (cap κ)) =
      Prod.map id (AuthGMWWordState.HybridState.toHybridState (cap κ)) <$>
        ((pkgMultiHybridWrap (NQ := NQ) inj (authGMWHybridWord n cap κ C)).handle q).run s := by
  intro inj; rcases q with ⟨i, x⟩ | (nq | ⟨j, sq⟩)
  · dsimp only [pkgMultiHybridWrap, authGMWHybrid, authGMWHybridWord, StateT.run]
    split_ifs <;> try rfl
    have hst := AuthGMWWordState.stepInput_toPartyState (cap κ) i x (s.party i)
    change pure _ =
      pure (_, (s.updParty i ((s.party i).stepInput (cap κ) i x).2).toHybridState (cap κ))
    rw [AuthGMWWordState.toHybridState_updParty]
    exact congrArg pure (Prod.ext (congrArg Prod.fst hst).symm
      (congrArg ((s.toHybridState (cap κ)).updParty i) (congrArg Prod.snd hst).symm))
  · dsimp only [pkgMultiHybridWrap, authGMWHybrid, authGMWHybridWord, Functor.map, StateT.map,
      StateT.run]
    change liftHetMultiParty (_ >>= _) = Prod.map id _ <$> liftHetMultiParty (_ >>= _)
    rw [← AuthGMWWordState.map_netHandleWord κ (cap κ) C nq s, bind_map_left,
      liftHetMultiParty_bind, liftHetMultiParty_bind, map_bind]
    exact bind_congr fun _ => rfl
  · simp only [pkgMultiHybridWrap, authGMWHybrid, authGMWHybridWord, Functor.map, StateT.map,
      StateT.run]; rfl

/-- Exact UC execution equivalence when replacing `authGMWHybrid n cap` by `authGMWHybridWord n cap`
over any heterogeneous subroutine family `σ`, for every `n : ℕ` (including `n = 0` and `n = 1`). -/
theorem eval_exec_composeHetFamily_authGMWHybridWord_eq (n : ℕ) (cap : ℕ → ℕ)
    {NQ NR : Fin (pairCount n + 1) → Type} {AdvQ AdvR : Type}
    (σ : (j : Fin (pairCount n + 1)) →
      Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j) (NQ j) (NR j))
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n)
        fun j => RoutedNetQ n (AuthGMWSubIn n j) (NQ j))
      (AuthGMWNetR ⊕ ((j : Fin (pairCount n + 1)) × RoutedNetR (AuthGMWSubOut n j) (NR j)))
      AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily (authGMWHybridWord n cap) σ) A C Z κ z).eval =
      (exec (composeHetFamily (authGMWHybrid n cap) σ) A C Z κ z).eval := by
  let R := hetSessionRouter C fun j => σ j κ C
  let inj := (hetReplyPkg (pairCount n + 1) (AuthGMWSubOut n) NR).inj
  let W₁ := pkgMultiHybridWrap (NQ := fun j => RoutedNetQ n (AuthGMWSubIn n j) (NQ j))
    inj (authGMWHybridWord n cap κ C)
  let W₂ := pkgMultiHybridWrap (NQ := fun j => RoutedNetQ n (AuthGMWSubIn n j) (NQ j))
    inj (authGMWHybrid n cap κ C)
  let f := fun s : AuthGMWWordState.HybridState n × R.State => (s.1.toHybridState (cap κ), s.2)
  refine eval_exec_eq_of_protocol_represent (composeHetFamily (authGMWHybridWord n cap) σ)
    (composeHetFamily (authGMWHybrid n cap) σ) A C Z κ z f ?_ fun q ⟨sA, sP⟩ => ?_
  · simp only [composeHetFamily, pkgComposeHetFamily, Machine.comp, pkgMultiHybridWrap,
      authGMWHybridWord, authGMWHybrid, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_bind, PMF.pure_map]; rfl
  · have hmap := pkgWrap_authGMWHybridWord_handle_map
      (NQ := fun j => RoutedNetQ n (AuthGMWSubIn n j) (NQ j))
      (NR := fun j => RoutedNetR (AuthGMWSubOut n j) (NR j)) cap κ C q sA
    have hL := (congrArg (PMF.map (Prod.map id f))
      (Machine.closeEval_comp_handle W₁ R q sA sP)).trans (PMF.map_comp _ _ _)
    have hrun := ((congrArg (fun p => Machine.closeEval (R.runFrom p sP)) hmap).trans
      (congrArg Machine.closeEval (Machine.runFrom_map R _ _ sP))).trans
      (Machine.closeEval_map _ _)
    have hR := ((Machine.closeEval_comp_handle W₂ R q (sA.toHybridState (cap κ)) sP).trans
      (congrArg (PMF.map (Equiv.prodAssoc _ W₂.State R.State)) hrun)).trans (PMF.map_comp _ _ _)
    exact hL.trans ((congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)).trans hR.symm)

/-- Exact UC execution equivalence between `authGMWSubFamilyWord n cap j` and
`authGMWSubFamily n cap j` for every session `j : Fin (pairCount n + 1)` and every `n : ℕ`. -/
theorem eval_exec_authGMWSubFamilyWord_eq (n : ℕ) (cap : ℕ → ℕ) (j : Fin (pairCount n + 1))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (AuthGMWSubIn n j) (AuthGMWSubOut n j)
      (AuthGMWSubBackQ n j) (AuthGMWSubBackR n j) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (AuthGMWSubIn n j) (AuthGMWSubOut n j) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWSubFamilyWord n cap j) A C Z κ z).eval =
      (exec (authGMWSubFamily n cap j) A C Z κ z).eval := by
  refine Fin.cases ?_ (fun e => ?_) j A Z
  · intro A Z
    exact eval_exec_fMultiHComWord_eq n (authGMWMultiCap n cap) A C Z κ z
  · intro A Z
    exact eval_exec_embedPair_eq (pair0 e) (pair1 e) (pair0_ne_pair1 e)
      (fun C₂ Z₂ κ' z' => eval_exec_fHComMulWord_eq (authGMWPairCap cap) _ C₂ Z₂ κ' z')
      A C Z κ z

/-- Exact UC execution equivalence between `authGMWWordProtocol n cap` and `authGMWProtocol n cap`
for every party count `n : ℕ` (including `n = 0` and `n = 1`), adversary, static corruption set,
environment, security parameter, and auxiliary word. -/
theorem eval_exec_authGMWWordProtocol_eq (n : ℕ) (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocol n cap) A C Z κ z).eval =
      (exec (authGMWProtocol n cap) A C Z κ z).eval := by
  rw [authGMWWordProtocol, eval_exec_composeHetFamily_authGMWHybridWord_eq, authGMWProtocol,
    exec_eq_exec_dummy (composeHetFamily _ (authGMWSubFamilyWord n cap)),
    exec_eq_exec_dummy (composeHetFamily _ (authGMWSubFamily n cap)),
    exec_composeHetFamily_dummy, exec_composeHetFamily_dummy]
  let real := fun j => corruptRouter C (authGMWSubFamilyWord n cap j κ C)
  let ideal := fun j => corruptRouter C (authGMWSubFamily n cap j κ C)
  let D := absorbHetMultiHybrid C (authGMWHybrid n cap) (absorbAdversary C A Z) κ z
  refine Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp ?_)
  change SSP.advantage D (SSP.parFinDep real) (SSP.parFinDep ideal) ≤ 0
  refine (SSP.advantage_parFinDep_le_sum real ideal D).trans_eq (Finset.sum_eq_zero fun j _ => ?_)
  let Dj := SSP.hybridDistinguisherDep real ideal D j
  refine Game.advantage_eq_zero_iff.mpr ?_
  have hj := eval_exec_authGMWSubFamilyWord_eq n cap j (dummyAdversary n _ _) C
    (fun _ _ => Dj) κ z
  simpa only [exec_dummyAdversary] using hj

/- Boundary `n = 0`: `eval_exec_authGMWWordProtocol_eq` holds with empty party set. -/
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput
      (AuthGMWCompNetQ 0) (AuthGMWCompNetR 0) AdvQ AdvR)
    (Z : Environment 0 (AuthGMWInput 0) AuthGMWOutput AdvQ AdvR) :
    (exec (authGMWWordProtocol 0 fun _ => 0) A ∅ Z 0 []).eval =
      (exec (authGMWProtocol 0 fun _ => 0) A ∅ Z 0 []).eval :=
  eval_exec_authGMWWordProtocol_eq 0 _ A ∅ Z 0 []

end Cslib.Crypto.Protocols.UC

end
