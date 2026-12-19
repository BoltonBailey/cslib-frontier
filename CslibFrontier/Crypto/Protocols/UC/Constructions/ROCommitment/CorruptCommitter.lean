/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Tactic.SuppCases

/-!
# Random-Oracle UC Commitment: Corrupted-Committer Straight-Line Extraction

This module proves the corrupted-committer (`C = {0}`) straight-line extraction bound
`advantage_roCommit_corruptCommitter` for `roCommitProtocol` and `roCommitSim`. The protocol,
the simulator and the single-step evaluation laws of the two executions are in
`CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_roCommit_corruptCommitter`: concrete straight-line
  extraction bound `(pZ.eval κ).choose 2 / 2 ^ outBits κ` for `C = {0}`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal NNReal

/-! ### Case `C = {0}`: corrupted committer (straight-line extraction) -/

private structure C0Base : Type where
  cache : List (ROCommitQuery × ℕ)
  recState : ROReceiverState
  extracted : Option Bool
  deriving DecidableEq

@[local grind =]
private def c0Forbidden (s : C0Base) : List ℕ :=
  (match s.recState, s.extracted with
   | .committed h, none => [h]
   | _, _ => []) ++ s.cache.map Prod.snd

@[local grind =]
private def c0IsBadDigest (s : C0Base) (v : ℕ) : Bool :=
  decide (v ∈ c0Forbidden s)

private noncomputable def c0Eval (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery) (s : C0Base) :
    PMF (ℕ × List (ROCommitQuery × ℕ) × Bool) :=
  match s.cache.lookup q with
  | some v => PMF.pure (v, s.cache, false)
  | none => (dyadicSample outBits κ).eval.map fun v => (v, (q, v) :: s.cache, c0IsBadDigest s v)

private theorem c0Eval_map_fst (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery) (s : C0Base) :
    (c0Eval outBits κ q s).map (fun (v, cache', _) => (v, cache')) =
      memoize (fun _ => (dyadicSample outBits κ).eval) q s.cache := by
  dsimp only [c0Eval, memoize]
  cases s.cache.lookup q with
  | some v => simp [PMF.pure_map]
  | none => simp [PMF.map_comp]; rfl

private noncomputable def c0Step (isReal : Bool) (outBits : ℕ → ℕ) (κ : ℕ) :
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ) →
      C0Base → PMF (ROExecSpec q × (C0Base × Bool))
  | .inl (i, x), s =>
      if i = 0 then PMF.pure (none, (s, false))
      else
        let out : Option CommitmentOutput :=
          match x, s.recState with
          | .query, .committed _ => some .receipt
          | .query, .opened b => some (.opened b)
          | _, _ => none
        PMF.pure (out, (s, false))
  | .inr (.inl _), s => PMF.pure (.inl none, (s, false))
  | .inr (.inr (.inl .readCommit)), s => PMF.pure (.inr (.inl (.commitMsg none)), (s, false))
  | .inr (.inr (.inl .readOpen)), s => PMF.pure (.inr (.inl (.openMsg none)), (s, false))
  | .inr (.inr (.inl (.deliverCommit c))), s =>
      match s.recState with
      | .waiting =>
          PMF.pure (.inr (.inl .ack),
            ({ s with recState := .committed c, extracted := findPreimageBit s.cache c }, false))
      | _ => PMF.pure (.inr (.inl .ack), (s, false))
  | .inr (.inr (.inl (.deliverOpen o))), s =>
      match s.recState with
      | .committed h =>
          (c0Eval outBits κ o s).map fun (v, cache', bad) =>
            let openOk : Bool :=
              if isReal then decide (v = h)
              else decide (v = h ∧ s.extracted = some o.1)
            let rec' := if openOk then .opened o.1 else .committed h
            (.inr (.inl .ack), ({ s with cache := cache', recState := rec' }, bad))
      | _ => PMF.pure (.inr (.inl .ack), (s, false))
  | .inr (.inr (.inr (.inl (i, q)))), s =>
      if i = 0 then
        (c0Eval outBits κ q s).map fun (v, cache', bad) =>
          (.inr (.inr (.inl (some v))), ({ s with cache := cache' }, bad))
      else PMF.pure (.inr (.inr (.inl none)), (s, false))
  | .inr (.inr (.inr (.inr q))), s =>
      (c0Eval outBits κ q s).map fun (v, cache', bad) =>
        (.inr (.inr (.inr v)), ({ s with cache := cache' }, bad))

private def C0Inv (s : C0Base) : Prop :=
  (s.cache.map Prod.snd).Nodup ∧
  (∀ h, s.recState = .committed h → s.extracted = none → h ∉ s.cache.map Prod.snd) ∧
  (∀ h b₀, s.recState = .committed h → s.extracted = some b₀ →
    ∃ e ∈ s.cache, e.2 = h ∧ e.1.1 = b₀)

/-- Every step of `c0Step` either answers purely, leaving the state unchanged or recording a
delivered commitment, or post-processes one evaluation of `c0Eval` by a map that keeps the
evaluation's cache and bad indicator and either keeps the receiver state or opens the commitment
to the sampled digest. -/
private theorem c0Step_cases (isReal : Bool) (outBits : ℕ → ℕ) (κ : ℕ)
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : C0Base) :
    (∃ a s', c0Step isReal outBits κ q s = PMF.pure (a, (s', false)) ∧
      (s' = s ∨ s.recState = .waiting ∧
        ∃ c, s' = { s with recState := .committed c, extracted := findPreimageBit s.cache c })) ∨
    ∃ q₀ f, c0Step isReal outBits κ q s = (c0Eval outBits κ q₀ s).map f ∧ ∀ t,
      (f t).2.2 = t.2.2 ∧ ((f t).2.1 = { s with cache := t.2.1 } ∨
        (f t).2.1 = { s with cache := t.2.1, recState := .opened q₀.1 } ∧
          s.recState = .committed t.1 ∧ (isReal = true ∨ s.extracted = some q₀.1)) := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · by_cases hi : i = 0 <;> simp only [c0Step, hi, ↓reduceIte] <;>
      exact .inl ⟨_, _, rfl, .inl rfl⟩
  · exact .inl ⟨_, _, rfl, .inl rfl⟩
  · obtain ⟨cache, rec, ext⟩ := s
    cases q with
    | readCommit | readOpen => exact .inl ⟨_, _, rfl, .inl rfl⟩
    | deliverCommit c =>
      cases rec
      · exact .inl ⟨_, _, rfl, .inr ⟨rfl, c, rfl⟩⟩
      all_goals exact .inl ⟨_, _, rfl, .inl rfl⟩
    | deliverOpen o =>
      cases rec with
      | committed h =>
        refine .inr ⟨o, _, rfl, fun ⟨v, cache', bad⟩ => ⟨rfl, ?_⟩⟩
        by_cases hv : v = h <;> cases isReal <;> by_cases he : ext = some o.1 <;> simp [hv, he]
      | _ => exact .inl ⟨_, _, rfl, .inl rfl⟩
  · by_cases hi : i = 0 <;> simp only [c0Step, hi, ↓reduceIte]
    · exact .inr ⟨q, _, rfl, fun _ => ⟨rfl, .inl rfl⟩⟩
    · exact .inl ⟨_, _, rfl, .inl rfl⟩
  · exact .inr ⟨q, _, rfl, fun _ => ⟨rfl, .inl rfl⟩⟩

/-- The support form of `c0Step_cases`. -/
private theorem c0Step_support {isReal : Bool} {outBits : ℕ → ℕ} {κ : ℕ}
    {q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ}
    {s s' : C0Base} {a : ROExecSpec q} {b : Bool}
    (h : (a, (s', b)) ∈ (c0Step isReal outBits κ q s).support) :
    (s' = s ∧ b = false) ∨
    (s.recState = .waiting ∧
      ∃ c, s' = { s with recState := .committed c, extracted := findPreimageBit s.cache c }) ∨
    ∃ q₀ v cache', (v, cache', b) ∈ (c0Eval outBits κ q₀ s).support ∧
      (s' = { s with cache := cache' } ∨
        s' = { s with cache := cache', recState := .opened q₀.1 } ∧
          s.recState = .committed v ∧ (isReal = true ∨ s.extracted = some q₀.1)) := by
  rcases c0Step_cases isReal outBits κ q s with ⟨a', s'', he, hs⟩ | ⟨q₀, f, he, hf⟩
  · supp_cases h [he]
    exact hs.elim (fun hs => .inl ⟨hs, rfl⟩) fun hs => .inr (.inl hs)
  · supp_cases h [he] with ⟨⟨v, cache', b'⟩, ht, hft⟩
    obtain ⟨hb, hst⟩ := hf (v, cache', b')
    rw [hft] at hb hst
    dsimp only at hb hst
    subst hb
    exact .inr (.inr ⟨q₀, v, cache', ht, hst⟩)

/-- A fresh `c0Eval` sample that does not raise the bad flag preserves `C0Inv`. -/
private theorem C0Inv.eval {outBits : ℕ → ℕ} {κ : ℕ} {q₀ : ROCommitQuery} {s : C0Base} {v : ℕ}
    {cache' : List (ROCommitQuery × ℕ)} (hinv : C0Inv s)
    (hv : (v, cache', false) ∈ (c0Eval outBits κ q₀ s).support) :
    C0Inv { s with cache := cache' } := by
  obtain ⟨hnd, hnone, hsome⟩ := hinv
  cases hlook : s.cache.lookup q₀ with
  | some v₀ =>
    supp_cases hv [c0Eval, hlook]
    exact ⟨hnd, hnone, hsome⟩
  | none =>
    supp_cases hv [c0Eval, hlook] with ⟨v', -, rfl, rfl, hbd⟩
    have hnotmem : v' ∉ c0Forbidden s := by grind
    refine ⟨List.nodup_cons.mpr ⟨fun hm => hnotmem (List.mem_append_right _ hm), hnd⟩, ?_, ?_⟩
    · intro h (hrec : s.recState = _) (hext : s.extracted = none) hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hnotmem (List.mem_append_left _ (by simp [hrec, hext]))
      · exact hnone h hrec hext hm
    · intro h b₀ hrec hext
      obtain ⟨e, he, he2, he1⟩ := hsome h b₀ hrec hext
      exact ⟨e, List.mem_cons_of_mem _ he, he2, he1⟩

/-- Under `C0Inv`, an unflagged oracle answer on `o` that hits the pending commitment `h` means
the bit of `o` was already extracted. -/
private theorem C0Inv.extracted_eq {outBits : ℕ → ℕ} {κ : ℕ} {o : ROCommitQuery} {s : C0Base}
    {h : ℕ} {cache' : List (ROCommitQuery × ℕ)} (hinv : C0Inv s) (hr : s.recState = .committed h)
    (hv : (h, cache', false) ∈ (c0Eval outBits κ o s).support) : s.extracted = some o.1 := by
  obtain ⟨hnd, hnone, hsome⟩ := hinv
  cases hlook : s.cache.lookup o with
  | some v =>
    supp_cases hv [c0Eval, hlook]
    have hmem : (o, h) ∈ s.cache := List.mem_of_lookup_eq_some hlook
    cases he : s.extracted with
    | none => exact absurd (List.mem_map.mpr ⟨(o, h), hmem, rfl⟩) (hnone h hr he)
    | some b₀ =>
      obtain ⟨e, hemem, he2, he1⟩ := hsome h b₀ hr he
      rw [← he1, ← List.inj_on_of_nodup_map hnd hmem hemem he2.symm]
  | none =>
    supp_cases hv [c0Eval, hlook] with ⟨v', -, rfl, -, hbd⟩
    have hnotmem : v' ∉ c0Forbidden s := by grind
    exfalso
    cases he : s.extracted with
    | none => exact hnotmem (List.mem_append_left _ (by simp [hr, he]))
    | some b₀ =>
      obtain ⟨e, hemem, he2, _⟩ := hsome v' b₀ hr he
      exact hnotmem (List.mem_append_right _ (List.mem_map.mpr ⟨e, hemem, he2⟩))

/-- Opening the commitment preserves `C0Inv`. -/
private theorem C0Inv.opened {s : C0Base} (hinv : C0Inv s) (b : Bool) :
    C0Inv { s with recState := .opened b } :=
  ⟨hinv.1, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩

/-- Delivering a commitment `c`, with the bit extracted from the cache, preserves `C0Inv`. -/
private theorem C0Inv.deliverCommit {s : C0Base} (hinv : C0Inv s) (c : ℕ) :
    C0Inv { s with recState := .committed c, extracted := findPreimageBit s.cache c } := by
  refine ⟨hinv.1, ?_, ?_⟩
  · intro h hrec hext
    obtain rfl := ROReceiverState.committed.inj hrec
    exact (findPreimageBit_eq_none_iff s.cache c).mp hext
  · intro h b₀ hrec hext
    obtain rfl := ROReceiverState.committed.inj hrec
    obtain ⟨r, hr⟩ := exists_mem_of_findPreimageBit_eq_some hext
    exact ⟨((b₀, r), c), hr, rfl, rfl⟩

/-- Dropping the bad flag of the flagged game: its output marginal is that of the unflagged
steps, in the real game (`isReal = true`) and in the ideal game (`isReal = false`) alike. -/
private theorem c0_runWith_map_fst (isReal : Bool) (outBits : ℕ → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp ROExecSpec α) (s : C0Base) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (c0Step isReal outBits κ)) prog
      (s, false)).map Prod.fst =
      (ProbOracleComp.runWith
        (fun q s => (c0Step isReal outBits κ q s).map (Prod.map id Prod.fst)) prog s).map
        Prod.fst := by
  have h := congrArg (PMF.map Prod.fst)
    (ProbOracleComp.runWith_withBadFlag_map_fst (c0Step isReal outBits κ)
      (fun q s => (c0Step isReal outBits κ q s).map (Prod.map id Prod.fst))
      (fun _ _ => rfl) prog s false)
  simp only [PMF.map_comp] at h
  exact h

private theorem c0_real_proj (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)) (z : List Bool) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (c0Step true outBits κ)) (Z κ z)
      ({ cache := [], recState := .waiting, extracted := none }, false)).map Prod.fst =
      (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {0} Z κ z).eval := by
  rw [exec_dummyAdversary,
    SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_real_init saltBits outBits κ {0})]
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  let rep : C0Base → (CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ :=
    fun s => ((.idle, s.recState), { secParam := κ, cache := s.cache })
  refine (c0_runWith_map_fst true outBits κ (Z κ z) _).trans
    (ProbOracleComp.runWith_map_fst_of_represent _ _ rep (fun q s => by
      dsimp only [rep]
      rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [corruptRouter_handle_inl_of_mem _ _ h0]
          uc_norm [c0Step, ↓reduceIte]
        · cases x <;> cases hr : s.recState <;>
          refine Eq.trans ?_
            (closeEval_real_inl_pure saltBits outBits κ {0} h1 _ _ _ _ _ (by exact rfl)).symm <;>
          simp [c0Step, hr, PMF.pure_map]
      · uc_norm [c0Step]
      · cases q <;> cases hr : s.recState
        case deliverOpen.committed o h =>
          refine Eq.trans ?_ (closeEval_real_deliverOpen_query saltBits outBits κ {0} h1 .idle h o
            { secParam := κ, cache := s.cache } rfl (Or.inl h0)).symm
          uc_norm [c0Step, hr, ↓reduceIte, decide_eq_true_eq, ← c0Eval_map_fst outBits κ o s]
        -- Every other network message is a pure step of the receiver.
        all_goals
          refine Eq.trans ?_
            (closeEval_real_plainNet_pure saltBits outBits κ {0} _ _ _ _ _ (by exact rfl)).symm
          simp [c0Step, hr, PMF.pure_map]
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · uc_norm [c0Step, h0, ↓reduceIte, ← c0Eval_map_fst outBits κ q s]
        · uc_norm [c0Step, h1, one_ne_zero, ↓reduceIte]
      · uc_norm [c0Step, ← c0Eval_map_fst outBits κ q s]) (Z κ z) _)

private theorem c0_ideal_proj (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)) (z : List Bool) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (c0Step false outBits κ)) (Z κ z)
      ({ cache := [], recState := .waiting, extracted := none }, false)).map Prod.fst =
      (exec fcom.toProtocol (roCommitSim saltBits outBits) {0} Z κ z).eval := by
  rw [exec, SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_ideal_init saltBits outBits κ {0})]
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  let rep : C0Base → ROCommitSimState × CommitmentState := fun s =>
    ({ cache := s.cache
       recState := match s.recState with
         | .waiting => .waiting
         | .committed h => .committed h
         | .opened _ => .opened
       extracted := s.extracted },
     match s.recState with
     | .waiting => .idle
     | .committed _ =>
         .active (s.extracted.getD false)
           { opened := false, recDelivered := true, openDelivered := false }
     | .opened _ =>
         .active (s.extracted.getD false)
           { opened := true, recDelivered := true, openDelivered := true })
  refine (c0_runWith_map_fst false outBits κ (Z κ z) _).trans
    (ProbOracleComp.runWith_map_fst_of_invariant _ _ rep
      (fun s => ∀ b, s.recState = .opened b → s.extracted = some b)
      ?_ ?_ (Z κ z) { cache := [], recState := .waiting, extracted := none }
      fun _ h => by cases h)
  · intro q s hs a s' hm
    supp_cases hm with ⟨⟨a, s', b⟩, hm', rfl, rfl⟩
    rcases c0Step_support hm' with
      ⟨rfl, -⟩ | ⟨-, c, rfl⟩ | ⟨q₀, v, cache', -, rfl | ⟨rfl, -, h | h⟩⟩
    · exact hs
    · intro b hb; cases hb
    · exact hs
    · cases h
    · intro b hb; cases hb; exact h
  · intro q s hs
    dsimp only [rep]
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · uc_norm [execMachine_handle_inl_of_mem _ _ _ _ h0, c0Step, ↓reduceIte]
      · refine Eq.trans ?_
          (closeEval_ideal_handle_inl_of_notMem saltBits outBits κ {0} h1 x _ _).symm
        obtain ⟨cache, rec, ext⟩ := s
        cases rec
        case' opened b => obtain rfl := hs b rfl
        all_goals cases x <;> simp [c0Step, one_ne_zero, ValComState.stepInput,
          ValComState.receiverView, PMF.pure_map, Prod.map]
    · uc_norm [c0Step]
    · cases q <;> cases hr : s.recState
      case deliverCommit.waiting c =>
        refine Eq.trans ?_ (closeEval_ideal_handle_inr saltBits outBits κ {0} _ _ _).symm
        simp only [roCommitSim, h0, h1, hr, ↓reduceIte, StateT.run, c0Step]
        uc_norm [corruptRouter_handle_inr_inl_of_mem _ _ h0, corruptRouter_handle_inr_inr]
        uc_norm [IdealFunctionality.toProtocol, fcom, fcomVal, ValComState.stepInput,
          ValComState.stepBackdoor, ValComState.applyDeliverCommit, ValComState.committed,
          StateT.run, h0, ↓reduceIte, eq_self]
      case deliverOpen.committed o h =>
        refine Eq.trans ?_ (closeEval_ideal_handle_inr saltBits outBits κ {0} _ _ _).symm
        uc_norm [roCommitSim, simROEval, ProbComp.eval_memoize, h0, h1, hr, ↓reduceIte, StateT.run,
          c0Step, Bool.false_eq_true]
        rw [← c0Eval_map_fst outBits κ o s, PMF.bind_map, PMF.map]
        refine congrArg (PMF.bind _) (funext fun ⟨v, cache', bad⟩ => ?_)
        dsimp only [Function.comp_apply, Prod.map]
        by_cases hcond : v = h ∧ s.extracted = some o.1
        · uc_norm [hcond.1, hcond.2, and_self, decide_true, ↓reduceIte,
            corruptRouter_handle_inr_inl_of_mem _ _ h0, corruptRouter_handle_inr_inr]
          uc_norm [IdealFunctionality.toProtocol, fcom, fcomVal, ValComState.stepInput,
            ValComState.applyOpen, ValComState.stepBackdoor, ValComState.applyDeliverOpen,
            StateT.run, h0, eq_self, Bool.true_and, ↓reduceIte]
        · uc_norm [hcond, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- The remaining network messages leave the simulator idle.
      all_goals
        refine Eq.trans ?_ (closeEval_ideal_handle_inr saltBits outBits κ {0} _ _ _).symm
        uc_norm [roCommitSim, h0, h1, hr, ↓reduceIte, StateT.run, c0Step, Prod.map]
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · uc_norm [c0Step, h0, ↓reduceIte, ← c0Eval_map_fst outBits κ q s]
      · uc_norm [c0Step, h1, one_ne_zero, ↓reduceIte]
    · uc_norm [c0Step, ← c0Eval_map_fst outBits κ q s]

/-- When committer `0` is corrupted (`C = {0}`), `roCommitProtocol` and `fcom` with `roCommitSim`
have distinguishing advantage at most `(pZ.eval κ).choose 2 / 2 ^ outBits κ`. -/
theorem advantage_roCommit_corruptCommitter (saltBits outBits : ℕ → ℕ)
    {Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim saltBits outBits) {0} Z κ z ≤
      ((pZ.eval κ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ := by
  let s₀ : C0Base × Bool := ({ cache := [], recState := .waiting, extracted := none }, false)
  let h₁ := OracleComp.withBadFlag (c0Step true outBits κ)
  let h₂ := OracleComp.withBadFlag (c0Step false outBits κ)
  have hclose : CloseTo (ProbOracleComp.runWith h₁ (Z κ z) s₀)
      (ProbOracleComp.runWith h₂ (Z κ z) s₀)
      ((ProbOracleComp.runWith h₁ (Z κ z) s₀).toOuterMeasure {x | OracleComp.FlagBad x.2}) := by
    refine ProbOracleComp.closeTo_runWith_of_untilBad_inv h₁ h₂ (fun st => C0Inv st.1)
      OracleComp.FlagBad ?_ (OracleComp.isFlagMonotone_withBadFlag _).absorb ?_ (Z κ z)
      ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      (by simp [OracleComp.FlagBad, s₀])
    · rintro q ⟨s, flag⟩ hinv hnf a ⟨s', flag'⟩ hmem hnf'
      obtain rfl := Bool.eq_false_iff.mpr hnf
      obtain rfl := Bool.eq_false_iff.mpr hnf'
      simp only [h₁, OracleComp.withBadFlag_false] at hmem
      rcases c0Step_support hmem with ⟨rfl, -⟩ | ⟨-, c, rfl⟩ | ⟨q₀, v, cache', hv, rfl | ⟨rfl, -⟩⟩
      exacts [hinv, hinv.deliverCommit c, hinv.eval hv, (hinv.eval hv).opened q₀.1]
    · rintro q ⟨s, flag⟩ hinv hnf a ⟨s', flag'⟩ hnf'
      obtain rfl := Bool.eq_false_iff.mpr hnf
      obtain rfl := Bool.eq_false_iff.mpr hnf'
      simp only [h₁, h₂, OracleComp.withBadFlag_false]
      rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
      · rfl
      · cases q with
        | readCommit | readOpen => rfl
        | deliverCommit c => cases s.recState <;> rfl
        | deliverOpen o =>
          cases hr : s.recState with
          | waiting | opened _ => simp [c0Step, hr]
          | committed h =>
            -- The two openings differ only on an unflagged answer `h`, where `C0Inv` has already
            -- extracted the opened bit.
            dsimp only [c0Step]
            rw [hr, PMF.map_apply, PMF.map_apply]
            refine tsum_congr fun ⟨v, cache', bad⟩ => ?_
            by_cases ht : (v, cache', bad) ∈ (c0Eval outBits κ o s).support
            · cases bad
              · by_cases hv : v = h
                · subst hv
                  have he : s.extracted = some o.1 := hinv.extracted_eq hr ht
                  simp [he]
                · simp [hv]
              · simp
            · simp [(PMF.apply_eq_zero_iff _ _).mpr ht]
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
      · rfl
  let size : C0Base × Bool → ℕ := fun st => (c0Forbidden st.1).length
  have hstep_bad : ∀ q st, ¬OracleComp.FlagBad st →
      (h₁ q st).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
        size st * ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
    rintro q ⟨s, flag⟩ hnf
    obtain rfl := Bool.eq_false_iff.mpr hnf
    simp only [h₁, OracleComp.withBadFlag_false]
    rcases c0Step_cases true outBits κ q s with ⟨a, s', he, -⟩ | ⟨q₀, f, he, hf⟩
    · rw [he, PMF.toOuterMeasure_pure_apply]
      simp [OracleComp.FlagBad]
    rw [he]
    dsimp only [c0Eval]
    cases s.cache.lookup q₀ with
    | some v =>
      rw [PMF.pure_map, PMF.toOuterMeasure_pure_apply]
      simp [OracleComp.FlagBad, (hf _).1]
    | none =>
      rw [PMF.map_comp, PMF.toOuterMeasure_map_apply]
      have hset : (f ∘ fun v => (v, (q₀, v) :: s.cache, c0IsBadDigest s v)) ⁻¹'
          {x | OracleComp.FlagBad x.2} = {v | v ∈ c0Forbidden s} := by
        ext v; simp [OracleComp.FlagBad, (hf _).1, c0IsBadDigest]
      rw [hset]
      exact toOuterMeasure_dyadicSample_mem_list_le outBits κ (c0Forbidden s)
  have hgrow : ∀ q st, ¬OracleComp.FlagBad st → ∀ x ∈ (h₁ q st).support,
      ¬OracleComp.FlagBad x.2 → size x.2 ≤ size st + 1 := by
    rintro q ⟨s, flag⟩ hnf ⟨a, ⟨s', flag'⟩⟩ hmem hnf'
    obtain rfl := Bool.eq_false_iff.mpr hnf
    obtain rfl := Bool.eq_false_iff.mpr hnf'
    simp only [h₁, OracleComp.withBadFlag_false] at hmem
    rcases c0Step_support hmem with ⟨rfl, -⟩ | ⟨hr, c, rfl⟩ | ⟨q₀, v, cache', hv, rfl | ⟨rfl, -⟩⟩
    · exact Nat.le_succ _
    · dsimp only [size]
      cases findPreimageBit s.cache c <;> grind
    all_goals
      have hl : cache'.length ≤ s.cache.length + 1 := by
        cases hlook : s.cache.lookup q₀ <;> supp_cases hv [c0Eval, hlook] <;> simp
      dsimp only [size, c0Forbidden]
      cases s.recState <;> cases s.extracted <;> simp <;> omega
  have hbad := ProbOracleComp.toOuterMeasure_bad_choose_two_le size (((2 : ℝ≥0∞) ^ outBits κ)⁻¹)
    hstep_bad hgrow ((hZ κ z).of_le fun | .inl _ => Nat.zero_le 1 | .inr _ => le_rfl)
    (s := s₀) (by simp [OracleComp.FlagBad, s₀])
  rw [show size s₀ = 0 from rfl, mul_zero, zero_add] at hbad
  have hadv := advantage_le_of_closeTo_div_two_pow (hclose.mono hbad)
  rwa [c0_real_proj, c0_ideal_proj] at hadv

end Cslib.Crypto.Protocols.UC

end
