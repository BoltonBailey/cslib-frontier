/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.RandomOracle

/-!
# Lazy initialization equivalence for parallel SSP packages

This module defines `Cslib.Crypto.Protocols.SSP.parFinLazy`, the lazy first-touch parallel package
combinator over an arbitrary `[DecidableEq SID]` (specializing definitionally to
`SSP.sessionSpec m E` at `SID := Fin m`), and proves:

* `Cslib.Crypto.Protocols.SSP.run_parFinLazy_eq_parFin`: over `Fin m`, running lazy `parFinLazy M`
  on any adaptive client program has the same output distribution as running eager `SSP.parFin M`.
* `Cslib.Crypto.Protocols.SSP.touchedSessions_transcript_card_le`,
  `Cslib.Crypto.Protocols.SSP.mem_support_parFinLazy_touched_card_le`, and
  `Cslib.Crypto.Protocols.SSP.mem_support_parFinLazy_init_touched_card_le`: any `b`-query-bounded
  client touches or initializes at most `b` distinct sessions in `SID`.
* `Cslib.Crypto.Protocols.SSP.eval_run_parFinLazy_eq_parFin_alloc`: for a homogeneous family
  `fun _ : SID => M₀` and any `b`-query-bounded program over `dynSessionSpec SID E`, first-touch
  slot allocation (`allocMachine`) reduces `parFinLazy` to eager `SSP.parFin` over `Fin (b + 1)`
  while preserving the exact query bound `b` (`isQueryBounded_link_allocMachine`).

Because `CslibFrontier.Crypto.Protocols.SSP.Basic` supplies `UC.Machine` via
`CslibFrontier.Crypto.Protocols.UC.Linking`, SSP callers can import this bridge without importing
the UC ideal-functionality, execution, or joint-state modules.

## Proof strategy

`RandomOracle.pi_bind_eq_map_fst_of_complete_eq` equates eager upfront sampling with lazy caching
over a finite-domain family of `PMF`s. Because each `(M j).init : ProbComp (M j).State` has
arbitrary state type `(M j).State` rather than a `Finite` instance, we restrict each initializer to
its finite support subtype `EvalSupport (M j).init` and convert `OracleComp.pi` via
`Probability.PMF.pi_fin_succ_dep`, separating the once-sampled initial-state cache from the mutable
per-session execution state. For arbitrary `[DecidableEq SID]`, `allocMachine` assigns each newly
queried `sid : SID` sequentially to slots `0, ..., b - 1` of `Fin (b + 1)`, reducing homogeneous
`parFinLazy` to `Fin (b + 1)` before invoking `run_parFinLazy_eq_parFin`.

## Main definitions

* `Cslib.Crypto.Protocols.SSP.dynSessionSpec`: dynamically indexed session interface over `SID`.
* `Cslib.Crypto.Protocols.SSP.parFinLazy`: lazy first-touch parallel package runner over any
  `[DecidableEq SID]`.
* `Cslib.Crypto.Protocols.SSP.touchedSessions`: `Finset SID` of session identifiers queried along a
  transcript (characterized by `Cslib.Crypto.Protocols.SSP.mem_touchedSessions`).
* `Cslib.Crypto.Protocols.SSP.allocMachine`: first-touch slot allocator reindexing dynamic `SID`
  queries into `SSP.sessionSpec (m + 1) E`.

## Main results

* `Cslib.Crypto.Protocols.SSP.isBounded_parFinLazy`: call-budget bound `2 * t` for `parFinLazy M`,
  independent of session count.
* `Cslib.Crypto.Protocols.SSP.touchedSessions_transcript_card_le`,
  `Cslib.Crypto.Protocols.SSP.mem_support_parFinLazy_touched_card_le`,
  `Cslib.Crypto.Protocols.SSP.mem_support_parFinLazy_init_touched_card_le`: at most `b` distinct
  sessions are queried or initialized along any `b`-bounded execution.
* `Cslib.Crypto.Protocols.SSP.run_parFinLazy_eq_parFin`: lazy first-touch initialization agrees
  in distribution with eager `SSP.parFin` initialization over `Fin m`.
* `Cslib.Crypto.Protocols.SSP.isQueryBounded_link_allocMachine`: linking through `allocMachine`
  preserves the query bound `b`.
* `Cslib.Crypto.Protocols.SSP.eval_run_parFinLazy_eq_parFin_alloc`: finite first-touch reindexing
  and lazy-vs-eager equivalence between `parFinLazy` over `[DecidableEq SID]` and eager
  `SSP.parFin` over `Fin (b + 1)`.
-/

public section

namespace Cslib.Crypto.Protocols.SSP

open UC
open OracleComp (sumHandler)

/-- Interface of dynamically indexed sessions over `SID`: a query pairs a session identifier
`sid : SID` with an `E`-query `q`, answered as `E q`. Specializes definitionally to
`SSP.sessionSpec m E` when `SID := Fin m`. -/
abbrev dynSessionSpec (SID : Type) {ιE : Type} (E : ιE → Type) : SID × ιE → Type :=
  fun q => E q.2

/-- Lazy first-touch parallel composition of a family of closed machines
`M : SID → Machine OracleSpec.empty E` over an arbitrary `[DecidableEq SID]`: each session `sid`
starts uninitialized (`none`) and samples `(M sid).init` on its first query. At `SID := Fin m`
this is the lazy variant of `SSP.parFin`. -/
@[expose] def parFinLazy {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    (M : SID → Machine OracleSpec.empty E) :
    Machine OracleSpec.empty (dynSessionSpec SID E) where
  State := (sid : SID) → Option (M sid).State
  init := pure fun _ => none
  handle
    | (sid, q) => fun s => do
        let st ← match s sid with
          | some st => pure st
          | none => ProbOracleComp.sample (M sid).init
        let (r, st') ← ((M sid).handle q).run st
        return (r, Function.update s sid (some st'))

/-- Every activation of `parFinLazy M` makes at most `2 * t` calls when each `M sid` is
`t`-bounded (at most `t` for first-touch initialization plus `t` for the activation itself). -/
theorem isBounded_parFinLazy {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    {M : SID → Machine OracleSpec.empty E} {t : ℕ} (hM : ∀ sid, (M sid).IsBounded t) :
    (parFinLazy M).IsBounded (2 * t) := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun ⟨sid, q⟩ s => ?_⟩
  dsimp only [parFinLazy, StateT.run]
  cases s sid with
  | none =>
    have hinit : OracleComp.IsQueryBounded
        (ProbOracleComp.sample (spec := OracleSpec.empty) (M sid).init) t :=
      Machine.isQueryBounded_sample (hM sid).1
    refine (hinit.bind fun st =>
      ((hM sid).2 q st).bind fun x =>
        OracleComp.IsCostBounded.pure (x.1, Function.update s sid (some x.2)) 0).mono ?_
    omega
  | some st =>
    simp only [pure_bind]
    exact (((hM sid).2 q st).bind fun x =>
      OracleComp.IsCostBounded.pure (x.1, Function.update s sid (some x.2)) 0).mono (by omega)

/-- The `Finset SID` of session identifiers queried along a transcript over
`probOracleSpec (dynSessionSpec SID E)`. -/
def touchedSessions {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    (t : OracleComp.Transcript (probOracleSpec (dynSessionSpec SID E))) : Finset SID :=
  (t.filterMap fun entry =>
    match entry.fst with
    | .inl _ => none
    | .inr (sid, _) => some sid).toFinset

/-- A session identifier `sid` belongs to `touchedSessions t` if and only if some external query
to `sid` appears in the transcript `t`. -/
@[simp] theorem mem_touchedSessions {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    (t : OracleComp.Transcript (probOracleSpec (dynSessionSpec SID E))) (sid : SID) :
    sid ∈ touchedSessions t ↔
      ∃ (q : ιE) (r : E q), (⟨Sum.inr (sid, q), r⟩ :
        (p : ℕ ⊕ (SID × ιE)) × probOracleSpec (dynSessionSpec SID E) p) ∈ t := by
  simp only [touchedSessions, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k | ⟨sid', q⟩, r⟩, hmem, hsome⟩
    · simp at hsome
    · simp only [Option.some.injEq] at hsome
      subst hsome
      exact ⟨q, r, hmem⟩
  · rintro ⟨q, r, hmem⟩
    exact ⟨⟨Sum.inr (sid, q), r⟩, hmem, rfl⟩

/-- Along any supported run of a `b`-query-bounded program against a stateful oracle over
`probOracleSpec (dynSessionSpec SID E)`, the `Finset SID` of touched session IDs has cardinality at
most `b`. -/
theorem touchedSessions_transcript_card_le {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} {State γ : Type}
    {prog : ProbOracleComp (dynSessionSpec SID E) γ} {b : ℕ}
    (hprog : OracleComp.IsQueryBounded prog b)
    (oracle : (q : ℕ ⊕ (SID × ιE)) → StateT State PMF (probOracleSpec (dynSessionSpec SID E) q))
    {s s' : State} {res : γ}
    {t : OracleComp.Transcript (probOracleSpec (dynSessionSpec SID E))}
    (hmem : (res, s', t) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle) prog).run (s, [])).support) :
    (touchedSessions t).card ≤ b :=
  ((List.toFinset_card_le _).trans (List.length_filterMap_le _ t)).trans
    (hprog.length_transcript_le oracle hmem)

/-- Along any supported run of `parFinLazy M` on a program making at most `b` external calls
(counting private coin samples at cost `0`), at most `b` new sessions become initialized
(`some`). -/
theorem mem_support_parFinLazy_touched_card_le {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} (M : SID → Machine OracleSpec.empty E) {γ : Type}
    {prog : ProbOracleComp (dynSessionSpec SID E) γ} {b : ℕ}
    (hprog : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog b)
    (S₀ : Finset SID) (s₀ : (parFinLazy M).State) (hS₀ : ∀ sid, sid ∉ S₀ → s₀ sid = none)
    {res : γ} {s' : (parFinLazy M).State}
    (hmem : (res, s') ∈ (Machine.closeEval ((parFinLazy M).runFrom prog s₀)).support) :
    ∃ S : Finset SID, S₀ ⊆ S ∧ S.card ≤ S₀.card + b ∧ ∀ sid, sid ∉ S → s' sid = none := by
  induction hprog generalizing S₀ s₀ with
  | pure a n =>
    simp only [Machine.runFrom_pure, Machine.mem_support_closeEval_pure, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact ⟨S₀, Finset.Subset.rfl, Nat.le_add_right _ _, hS₀⟩
  | liftBind q cont n hcont ih =>
    rcases q with k | ⟨sid, e⟩
    · simp only [Sum.elim_inl, Nat.add_zero]
      erw [Machine.runFrom_bind] at hmem
      have hinl : (parFinLazy M).runFrom (OracleComp.query (Sum.inl k)) s₀ =
          (fun a => (a, s₀)) <$> ProbOracleComp.sample (ProbComp.unifFin k) := by
        rw [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample]
      rw [hinl, bind_map_left] at hmem
      rcases Machine.mem_support_closeEval_bind.mp hmem with ⟨a, _, ha⟩
      exact ih a S₀ s₀ hS₀ ha
    · simp only [Sum.elim_inr]
      erw [Machine.runFrom_bind, ← ProbOracleComp.query, Machine.runFrom_query] at hmem
      rcases Machine.mem_support_closeEval_bind.mp hmem with ⟨⟨r, s₁⟩, hs₁, hrest⟩
      have hupd : ∀ x, x ∉ insert sid S₀ → s₁ x = none := by
        intro x hx
        have hxsid : x ≠ sid := fun h => hx (h ▸ Finset.mem_insert_self sid S₀)
        have hxS₀ : x ∉ S₀ := fun h => hx (Finset.mem_insert_of_mem h)
        dsimp only [parFinLazy] at s₀ s₁ hs₁
        have hfinish : ∀ st : (M sid).State,
            (r, s₁) ∈ (Machine.closeEval
              (((M sid).handle e).run st >>= fun x =>
                pure (x.1, Function.update s₀ sid (some x.2)))).support →
            s₁ x = none := by
          intro st hst
          erw [Machine.mem_support_closeEval_bind] at hst
          rcases hst with ⟨⟨r', st'⟩, _, hst⟩
          erw [Machine.mem_support_closeEval_pure, Prod.mk.injEq] at hst
          rcases hst with ⟨_, rfl⟩
          rw [Function.update_of_ne hxsid]
          exact hS₀ x hxS₀
        cases hs0 : s₀ sid with
        | none =>
          simp only [hs0, StateT.run] at hs₁
          erw [Machine.mem_support_closeEval_bind] at hs₁
          rcases hs₁ with ⟨st, _, hs₁⟩
          exact hfinish st hs₁
        | some st =>
          simp only [hs0, StateT.run, pure_bind] at hs₁
          exact hfinish st hs₁
      obtain ⟨S, hsub, hcard, hS⟩ := ih r (insert sid S₀) s₁ hupd hrest
      refine ⟨S, (Finset.subset_insert sid S₀).trans hsub, ?_, hS⟩
      have hle : (insert sid S₀).card ≤ S₀.card + 1 := Finset.card_insert_le sid S₀
      omega

/-- Starting from the initial all-`none` state of `parFinLazy M`, any supported run of a
`b`-query-bounded program leaves at most `b` distinct sessions initialized. -/
theorem mem_support_parFinLazy_init_touched_card_le {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} (M : SID → Machine OracleSpec.empty E) {γ : Type}
    {prog : ProbOracleComp (dynSessionSpec SID E) γ} {b : ℕ}
    (hprog : OracleComp.IsQueryBounded prog b)
    {res : γ} {s' : (parFinLazy M).State}
    (hmem : (res, s') ∈ (Machine.closeEval ((parFinLazy M).runFrom prog (fun _ => none))).support) :
    ∃ S : Finset SID, S.card ≤ b ∧ ∀ sid, (s' sid).isSome → sid ∈ S := by
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog b :=
    hprog.of_le fun q => by cases q <;> simp
  obtain ⟨S, _, hcard, hnone⟩ :=
    mem_support_parFinLazy_touched_card_le M hcost ∅ _ (fun _ _ => rfl) hmem
  refine ⟨S, by simpa using hcard, fun sid hsome => ?_⟩
  by_contra hnot
  simp [hnone sid hnot] at hsome

section LazyBridge

open Probability

private theorem support_finite_probComp {α : Type} (p : ProbComp α) : p.support.Finite := by
  induction p using OracleComp.induction with
  | pure a => simp [OracleComp.support]
  | query_bind k cont ih =>
    rw [OracleComp.support, OracleComp.supportWith_freeMBind, OracleComp.supportWith_query]
    simpa only [Set.biUnion_univ] using Set.finite_iUnion ih

private def EvalSupport {α : Type} (p : ProbComp α) : Type :=
  { a : α // a ∈ p.eval.support }

private instance {α : Type} (p : ProbComp α) : Finite (EvalSupport p) :=
  (ProbComp.support_eval p ▸ support_finite_probComp p).to_subtype

private noncomputable def evalSupportPMF {α : Type} (p : ProbComp α) : PMF (EvalSupport p) :=
  ⟨fun x => p.eval x.val, by
    have hind : Set.indicator p.eval.support (fun a => p.eval a) = fun a => p.eval a := by
      funext a
      by_cases ha : a ∈ p.eval.support
      · simp [Set.indicator_of_mem ha]
      · simp only [Set.indicator_of_notMem ha]
        rw [PMF.mem_support_iff, not_not] at ha
        exact ha.symm
    exact hasSum_subtype_iff_indicator.mpr (hind ▸ p.eval.property)⟩

private theorem evalSupportPMF_map_val {α : Type} (p : ProbComp α) :
    (evalSupportPMF p).map Subtype.val = p.eval := by
  ext a
  erw [PMF.map_apply]
  by_cases ha : a ∈ p.eval.support
  · rw [tsum_eq_single ⟨a, ha⟩]
    · simp only [evalSupportPMF, ↓reduceIte]
      rfl
    · exact fun x hx => ite_eq_right fun hval => hx (Subtype.ext hval.symm)
  · have hzero : p.eval a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp only [evalSupportPMF]
    erw [hzero]
    rw [tsum_eq_zero_iff.mpr]
    exact fun x => ite_eq_right fun (hval : a = x.val) => ha (hval ▸ x.property)

/-- Variant of `ProbComp.eval_pi` without `[∀ j, Finite (α j)]`: restricts each `p j` to its
finite support subtype `EvalSupport (p j)` so `Probability.PMF.pi` applies to arbitrary state
types `α j`. Uses `Probability.PMF.pi_fin_succ_dep` in the step case. -/
private theorem eval_pi_eq_pi_evalSupportPMF :
    ∀ {m : ℕ} {α : Fin m → Type} (p : (j : Fin m) → ProbComp (α j)),
      ProbComp.eval (OracleComp.pi p) =
        (Probability.PMF.pi fun j => evalSupportPMF (p j)).map (fun t j => (t j).val)
  | 0, α, p => by
    ext r
    have hr : r = fun j => j.elim0 := funext fun j => j.elim0
    subst hr
    simp only [OracleComp.pi_zero, ProbComp.eval_pure, PMF.map_apply, Probability.PMF.pi_apply,
      Fin.prod_univ_zero]
    rw [tsum_eq_single (fun j => Fin.elim0 j)]
    · simp only [PMF.pure_apply, ↓reduceIte]
      split_ifs with h
      · rfl
      · exact absurd (funext fun j => j.elim0) h
    · intro b hb
      exact absurd (funext fun j => Fin.elim0 j) hb
  | m + 1, α, p => by
    rw [Probability.PMF.pi_fin_succ_dep, PMF.map_bind, OracleComp.pi_succ, ProbComp.eval_bind]
    simp_rw [ProbComp.eval_map, eval_pi_eq_pi_evalSupportPMF (fun j => p j.succ)]
    rw [← evalSupportPMF_map_val (p 0)]
    erw [PMF.bind_map]
    refine congrArg (evalSupportPMF (p 0)).bind (funext fun x₀ => ?_)
    simp only [Function.comp_def, PMF.map_comp]
    congr 1 with rest : 1
    funext j
    cases j using Fin.cases <;> rfl

/-- Lazy first-touch initialization agrees in distribution with eager `SSP.parFin` initialization
for any adaptive client `program`, via `RandomOracle.pi_bind_eq_map_fst_of_complete_eq`. -/
theorem run_parFinLazy_eq_parFin {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type}
    (M : Fin m → Machine OracleSpec.empty E) (program : ProbOracleComp (sessionSpec m E) α) :
    ((parFinLazy M).run program).eval = ((parFin M).run program).eval := by
  let InitSup := fun j : Fin m => EvalSupport (M j).init
  let initPMF : ∀ j : Fin m, PMF (InitSup j) := fun j => evalSupportPMF (M j).init
  let StateL := ((j : Fin m) → Option (M j).State) × RandomOracle.Cache InitSup
  let StateE := ((j : Fin m) → (M j).State) × ((j : Fin m) → InitSup j)
  let InvL : StateL → Prop := fun s => ∀ j, (s.1 j).isSome ↔ (s.2 j).isSome
  let oracleL : (q : ℕ ⊕ (Fin m × ιE)) →
      StateT StateL PMF (probOracleSpec (sessionSpec m E) q)
    | .inl k, s => (ProbComp.unifFin k).eval.map (·, s)
    | .inr (j, e), (cur, cache) =>
      match cur j, cache j with
      | some st, some _ =>
          ((Machine.closeProgram (((M j).handle e).run st)).eval).map fun (r, st') =>
            (r, (Function.update cur j (some st'), cache))
      | _, _ =>
          (initPMF j).bind fun x₀ =>
            ((Machine.closeProgram (((M j).handle e).run x₀.val)).eval).map fun (r, st') =>
              (r, (Function.update cur j (some st'), Function.update cache j (some x₀)))
  let oracleE : (q : ℕ ⊕ (Fin m × ιE)) →
      StateT StateE PMF (probOracleSpec (sessionSpec m E) q)
    | .inl k, s => (ProbComp.unifFin k).eval.map (·, s)
    | .inr (j, e), (curE, table) =>
        ((Machine.closeProgram (((M j).handle e).run (curE j))).eval).map fun (r, st') =>
          (r, (Function.update curE j st', table))
  let oracleEClean : (q : ℕ ⊕ (Fin m × ιE)) →
      StateT ((j : Fin m) → (M j).State) PMF (probOracleSpec (sessionSpec m E) q) :=
    fun q s => (Machine.closeProgram ((parFin M).handler q s)).eval
  let oracleLClean : (q : ℕ ⊕ (Fin m × ιE)) →
      StateT ((j : Fin m) → Option (M j).State) PMF (probOracleSpec (sessionSpec m E) q) :=
    fun q s => (Machine.closeProgram ((parFinLazy M).handler q s)).eval
  let relate : StateL → PMF StateE := fun (cur, cache) =>
    (RandomOracle.complete initPMF cache).map fun table =>
      (fun j => (cur j).getD (table j).val, table)
  have hInv : ∀ q (s : StateL), InvL s →
      ∀ a (s' : StateL), (a, s') ∈ (oracleL q s).support → InvL s' := by
    rintro (k | ⟨j, e⟩) ⟨cur, cache⟩ hs a ⟨cur', cache'⟩ hmem
    · simp only [oracleL, PMF.mem_support_map_iff] at hmem
      obtain ⟨_, _, ⟨⟩⟩ := hmem
      exact hs
    · cases hcur : cur j with
      | some st =>
        have hcache : (cache j).isSome := (hs j).mp (by simp [hcur])
        obtain ⟨x₀, hx₀⟩ := Option.isSome_iff_exists.mp hcache
        simp only [oracleL, hcur, hx₀, PMF.mem_support_map_iff] at hmem
        obtain ⟨⟨r, st'⟩, _, ⟨⟩⟩ := hmem
        intro i
        by_cases hi : i = j
        · subst hi; simp [hx₀]
        · simpa [Function.update_of_ne hi] using hs i
      | none =>
        have hcache : cache j = none :=
          Option.not_isSome_iff_eq_none.mp (by simpa [hcur] using hs j)
        simp only [oracleL, hcur, hcache, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
        obtain ⟨x₀, _, ⟨r, st'⟩, _, ⟨⟩⟩ := hmem
        intro i
        by_cases hi : i = j
        · subst hi; simp
        · simpa [Function.update_of_ne hi] using hs i
  have hStep : ∀ q (s : StateL), InvL s →
      (oracleL q s).bind (fun (a, s') => (relate s').map (a, ·)) =
        (relate s).bind (oracleE q) := by
    rintro (k | ⟨j, e⟩) ⟨cur, cache⟩ hs
    · simp only [oracleL, oracleE, relate, PMF.bind_map, PMF.map_comp, Function.comp_def]
      simp_rw [← PMF.bind_pure_comp]
      exact PMF.bind_comm _ _ _
    · cases hcur : cur j with
      | some st =>
        have hcache : (cache j).isSome := (hs j).mp (by simp [hcur])
        obtain ⟨x₀, hx₀⟩ := Option.isSome_iff_exists.mp hcache
        simp only [oracleL, oracleE, relate, hcur, hx₀, Option.getD_some, PMF.bind_map,
          PMF.map_comp, Function.comp_def]
        simp_rw [← PMF.bind_pure_comp]
        rw [PMF.bind_comm]
        refine congrArg (RandomOracle.complete initPMF cache).bind (funext fun table => ?_)
        refine congrArg _ (funext fun ⟨r, st'⟩ => ?_)
        refine congrArg (PMF.pure ·) (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
        by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      | none =>
        have hcache : cache j = none :=
          Option.not_isSome_iff_eq_none.mp (by simpa [hcur] using hs j)
        simp only [oracleL, oracleE, relate, hcur, hcache, PMF.bind_bind, PMF.bind_map,
          PMF.map_comp, Function.comp_def]
        have hcomm (x₀ : InitSup j) :
            ((Machine.closeProgram (((M j).handle e).run x₀.val)).eval.bind fun p =>
              (RandomOracle.complete initPMF (Function.update cache j (some x₀))).map fun table =>
                (p.1, (fun i => (Function.update cur j (some p.2) i).getD (table i).val, table))) =
            (RandomOracle.complete initPMF (Function.update cache j (some x₀))).bind fun table =>
              (Machine.closeProgram (((M j).handle e).run x₀.val)).eval.map fun p =>
                (p.1, (Function.update (fun i => (cur i).getD (table i).val) j p.2, table)) := by
          simp_rw [← PMF.bind_pure_comp]
          rw [PMF.bind_comm]
          refine congrArg _ (funext fun table => congrArg _ (funext fun ⟨r, st'⟩ => ?_))
          refine congrArg PMF.pure (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
          by_cases hi : i = j
          · subst hi; simp
          · simp [Function.update_of_ne hi]
        refine (congrArg (initPMF j).bind (funext fun x₀ => hcomm x₀)).trans ?_
        have hpair :
            ((initPMF j).bind fun x₀ =>
              (RandomOracle.complete initPMF (Function.update cache j (some x₀))).bind fun table =>
                (Machine.closeProgram (((M j).handle e).run x₀.val)).eval.map fun p =>
                  (p.1, (Function.update (fun i => (cur i).getD (table i).val) j p.2, table))) =
            ((initPMF j).bind fun x₀ =>
              (RandomOracle.complete initPMF (Function.update cache j (some x₀))).map
                (x₀, ·)).bind fun p =>
              (Machine.closeProgram (((M j).handle e).run p.1.val)).eval.map fun q =>
                (q.1, (Function.update (fun i => (cur i).getD (p.2 i).val) j q.2, p.2)) := by
          simp only [PMF.bind_bind]
          refine congrArg (initPMF j).bind (funext fun x₀ => ?_)
          erw [PMF.bind_map]
          rfl
        rw [hpair]
        have hans := RandomOracle.answer_complete initPMF cache j
        rw [RandomOracle.answer_of_none initPMF cache j hcache] at hans
        simp only [PMF.monad_bind_eq_bind] at hans
        erw [PMF.bind_map] at hans
        simp only [Function.comp_def] at hans
        rw [hans]
        erw [PMF.bind_map]
        refine congrArg (RandomOracle.complete initPMF cache).bind (funext fun table => ?_)
        simp only [Option.getD_none, Function.comp_def]
  have hSim := OracleComp.run_interpret_simulation_of_invariant oracleL oracleE relate InvL
    hInv hStep program (fun _ => none, fun _ => none) (fun _ => by simp)
  have hComplete :
      (((OracleComp.interpret oracleL program).run (fun _ => none, fun _ => none)).map
          (fun x => (x.1, x.2.2))).bind (fun (result, cache') =>
            (RandomOracle.complete initPMF cache').map (result, ·)) =
        (RandomOracle.complete initPMF (fun _ => none)).bind fun table =>
          (((OracleComp.interpret oracleEClean program).run (fun j => (table j).val)).map
            Prod.fst).map (·, table) := by
    have hproj := congrArg (PMF.map fun x : α × StateE => (x.1, x.2.2)) hSim
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hproj
    have hL :
        (((OracleComp.interpret oracleL program).run (fun _ => none, fun _ => none)).bind
            fun x => (relate x.2).map fun y => (x.1, y.2)) =
          (((OracleComp.interpret oracleL program).run (fun _ => none, fun _ => none)).map
              (fun x => (x.1, x.2.2))).bind fun (result, cache') =>
            (RandomOracle.complete initPMF cache').map (result, ·) := by
      rw [PMF.bind_map]
      refine congrArg _ (funext fun ⟨a, ⟨cur', cache'⟩⟩ => ?_)
      simp [relate, PMF.map_comp, Function.comp_def]
    have hEclean : ∀ (table : ∀ j, InitSup j) (curE : ∀ j, (M j).State),
        ((OracleComp.interpret oracleE program).run (curE, table)).map (fun x => (x.1, x.2.2)) =
          (((OracleComp.interpret oracleEClean program).run curE).map Prod.fst).map (·, table) := by
      intro table curE
      have hmap := OracleComp.run_interpret_map_state oracleE oracleEClean Prod.fst
        (by
          rintro (k | ⟨j, e⟩) ⟨curE', t'⟩
          · simp [oracleE, oracleEClean, parFin, Machine.handler, StateT.lift,
              Machine.closeProgram_sample, Machine.closeProgram_map, ProbComp.eval_map,
              PMF.map_comp, Function.comp_def]
          · simp only [oracleE, oracleEClean, parFin, Machine.handler,
              Machine.closeProgram_map, ProbComp.eval_map, PMF.map_comp]
            congr 1 with ⟨r, st'⟩ : 1) program (curE, table)
      have hconst : ∀ x ∈ ((OracleComp.interpret oracleE program).run (curE, table)).support,
          x.2.2 = table := by
        intro x hx
        exact OracleComp.run_interpret_invariant oracleE (fun s => s.2 = table)
          (by
            rintro (k | ⟨j, e⟩) ⟨c, t⟩ ht a ⟨c', t'⟩ hmem
            · simp only [oracleE, PMF.mem_support_map_iff] at hmem
              obtain ⟨_, _, ⟨⟩⟩ := hmem
              exact ht
            · simp only [oracleE, PMF.mem_support_map_iff] at hmem
              obtain ⟨⟨r, st'⟩, _, ⟨⟩⟩ := hmem
              exact ht)
          program (curE, table) rfl x.1 x.2 hx
      calc
        ((OracleComp.interpret oracleE program).run (curE, table)).map (fun x => (x.1, x.2.2))
            = ((OracleComp.interpret oracleE program).run (curE, table)).map
                (fun x => (x.1, table)) := by
              refine Probability.PMF.map_congr_on_support _ _ _ fun x hx => ?_
              rw [hconst x hx]
        _ = (((OracleComp.interpret oracleE program).run (curE, table)).map
              (fun (a, s') => (a, s'.1))).map (fun x => (x.1, table)) := by
              simp [PMF.map_comp, Function.comp_def]
        _ = _ := by
              rw [hmap, PMF.map_comp]
              simp [Function.comp_def]
    rw [← hL, hproj]
    simp only [relate, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun table => ?_)
    exact hEclean table (fun j => (table j).val)
  have hPi := RandomOracle.pi_bind_eq_map_fst_of_complete_eq initPMF hComplete
  have hLazyClean :
      (((OracleComp.interpret oracleL program).run (fun _ => none, fun _ => none)).map
          (fun x => (x.1, x.2.2))).map Prod.fst =
        ((OracleComp.interpret oracleLClean program).run (fun _ => none)).map Prod.fst := by
    have hmap := OracleComp.run_interpret_map_state_of_invariant oracleL oracleLClean Prod.fst
      InvL hInv (by
        rintro (k | ⟨j, e⟩) ⟨cur, cache⟩ hs
        · simp [oracleL, oracleLClean, parFinLazy, Machine.handler, StateT.lift,
            Machine.closeProgram_sample, Machine.closeProgram_map, ProbComp.eval_map,
            PMF.map_comp, Function.comp_def]
        · cases hcur : cur j with
          | some st =>
            have hcache : (cache j).isSome := (hs j).mp (by simp [hcur])
            obtain ⟨x₀, hx₀⟩ := Option.isSome_iff_exists.mp hcache
            simp only [oracleL, oracleLClean, parFinLazy, Machine.handler, sumHandler, hcur, hx₀,
              StateT.run, pure_bind, Machine.closeProgram_bind, Machine.closeProgram_pure,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
              Function.comp_def, ← PMF.bind_pure_comp]
          | none =>
            have hcache : cache j = none :=
              Option.not_isSome_iff_eq_none.mp (by simpa [hcur] using hs j)
            simp only [oracleL, oracleLClean, parFinLazy, Machine.handler, sumHandler, hcur, hcache,
              StateT.run, Machine.closeProgram_bind, Machine.closeProgram_sample,
              Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_pure]
            conv_rhs => rw [← evalSupportPMF_map_val (M j).init]
            erw [PMF.bind_map]
            simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def, ← PMF.bind_pure_comp]
            rfl)
      program (fun _ => none, fun _ => none) (fun _ => by simp)
    have hfst := congrArg (PMF.map Prod.fst) hmap
    simpa [PMF.map_comp, Function.comp_def] using hfst
  have hParFin : ((parFin M).run program).eval =
      (Probability.PMF.pi initPMF).bind fun table =>
        ((OracleComp.interpret oracleEClean program).run
          (fun j => (table j).val)).map Prod.fst := by
    rw [eval_run (parFin M) program]
    change (ProbComp.eval (OracleComp.pi fun j => (M j).init)).bind _ = _
    rw [eval_pi_eq_pi_evalSupportPMF]
    erw [PMF.bind_map]
    rfl
  have hParFinLazy : ((parFinLazy M).run program).eval =
      ((OracleComp.interpret oracleLClean program).run (fun _ => none)).map Prod.fst := by
    rw [eval_run (parFinLazy M) program]
    simp only [parFinLazy, ProbComp.eval_pure, PMF.pure_bind, oracleLClean]
    rfl
  rw [hParFinLazy, hParFin]
  simp only [PMF.monad_bind_eq_bind] at hPi
  rw [hPi]
  exact hLazyClean.symm

end LazyBridge

/-! ### Finite first-touch allocator and lazy-vs-eager equivalence -/

section Allocator

private def allocSlot {SID : Type} [DecidableEq SID] (m : ℕ) (seen : List SID) (sid : SID) :
    Fin (m + 1) × List SID :=
  match seen.idxOf? sid with
  | some k => if hk : k < m + 1 then (⟨k, hk⟩, seen) else (Fin.last m, seen)
  | none =>
    if hlen : seen.length < m then (⟨seen.length, Nat.lt_succ_of_lt hlen⟩, seen ++ [sid])
    else (Fin.last m, seen)

/-- First-touch allocator translating dynamic queries over `dynSessionSpec SID E` into fixed-arity
queries over `SSP.sessionSpec (m + 1) E`. Up to `m` distinct session identifiers receive sequential
indices `0, ..., m - 1`, and `Fin.last m` serves as an unreachable fallback slot. -/
def allocMachine (SID : Type) [DecidableEq SID] (m : ℕ) {ιE : Type} (E : ιE → Type) :
    Machine (sessionSpec (m + 1) E) (dynSessionSpec SID E) where
  State := List SID
  init := pure []
  handle
    | (sid, q) => fun seen => do
        let (j, seen') := allocSlot m seen sid
        let r ← ProbOracleComp.query (spec := sessionSpec (m + 1) E) (j, q)
        return (r, seen')

/-- Linking a `b`-query-bounded program through `allocMachine` preserves the exact query bound `b`,
because `allocMachine` makes no initialization calls and forwards each external query with one
external call. -/
theorem isQueryBounded_link_allocMachine {SID : Type} [DecidableEq SID] (m : ℕ)
    {ιE : Type} (E : ιE → Type) {γ : Type} {prog : ProbOracleComp (dynSessionSpec SID E) γ}
    {b : ℕ} (h : OracleComp.IsQueryBounded prog b) :
    OracleComp.IsQueryBounded ((allocMachine SID m E).link prog) b := by
  have hrun : ∀ (seen : List SID) {α : Type} (p : ProbOracleComp (dynSessionSpec SID E) α)
      {k : ℕ} (hp : OracleComp.IsQueryBounded p k),
      OracleComp.IsQueryBounded (Prod.fst <$> (allocMachine SID m E).runFrom p seen) k := by
    intro seen α p k hp
    induction hp generalizing seen with
    | pure a n =>
      erw [Machine.runFrom_pure, map_pure]
      exact OracleComp.IsCostBounded.pure _ _
    | liftBind q cont n hcont ih =>
      rcases q with r | ⟨sid, e⟩
      · erw [Machine.runFrom_bind]
        have hs : (allocMachine SID m E).runFrom (OracleComp.query (Sum.inl r)) seen =
            (fun a => (a, seen)) <$> ProbOracleComp.sample (ProbComp.unifFin r) := by
          erw [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample]; rfl
        erw [hs, bind_map_left, map_bind]
        rw [ProbOracleComp.sample_unifFin]
        have hbind : OracleComp.IsQueryBounded
            (OracleComp.query (Sum.inl r) >>= fun a =>
              Prod.fst <$> (allocMachine SID m E).runFrom (cont a) seen) (1 + n) :=
          (OracleComp.IsCostBounded.query (cost := fun _ => (1 : ℕ)) (Sum.inl r)).bind fun a => by
            simpa only [ProbComp.unifFin] using ih a seen
        exact hbind.mono (by omega)
      · erw [Machine.runFrom_bind]
        have hq : (allocMachine SID m E).runFrom (OracleComp.query (Sum.inr (sid, e))) seen =
            (fun r => (r, (allocSlot m seen sid).2)) <$>
              ProbOracleComp.query (spec := sessionSpec (m + 1) E)
                ((allocSlot m seen sid).1, e) := by
          erw [← ProbOracleComp.query, Machine.runFrom_query]
          dsimp only [allocMachine, StateT.run]
          rw [bind_pure_comp]
        erw [hq, bind_map_left, map_bind]
        have hbind : OracleComp.IsQueryBounded
            (OracleComp.query (Sum.inr ((allocSlot m seen sid).1, e)) >>= fun a =>
              Prod.fst <$> (allocMachine SID m E).runFrom (cont a) (allocSlot m seen sid).2)
            (1 + n) :=
          (OracleComp.IsCostBounded.query (cost := fun _ => (1 : ℕ))
            (Sum.inr ((allocSlot m seen sid).1, e))).bind fun a => ih a (allocSlot m seen sid).2
        exact hbind.mono (by omega)
  change OracleComp.IsQueryBounded
    (ProbOracleComp.sample (pure ([] : List SID)) >>=
      fun s₀ => Prod.fst <$> (allocMachine SID m E).runFrom prog s₀) b
  rw [ProbOracleComp.sample_pure, pure_bind]
  exact hrun [] prog h

private structure AllocInv {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    (M₀ : Machine OracleSpec.empty E) (m : ℕ) (seen : List SID)
    (sDyn : SID → Option M₀.State) (sFin : Fin (m + 1) → Option M₀.State) : Prop where
  nodup : seen.Nodup
  len_le : seen.length ≤ m
  unseen_none : ∀ sid, sid ∉ seen → sDyn sid = none
  agree : ∀ (k : ℕ) (hk : k < seen.length),
    sFin ⟨k, Nat.lt_of_lt_of_le hk (len_le.trans (Nat.le_succ m))⟩ = sDyn seen[k]
  tail_none : ∀ (k : ℕ) (hk : k < m + 1), seen.length ≤ k → sFin ⟨k, hk⟩ = none

private theorem allocInv_update_existing {SID : Type} [DecidableEq SID] {ιE : Type}
    {E : ιE → Type} {M₀ : Machine OracleSpec.empty E} {m : ℕ} {seen : List SID}
    {sDyn : SID → Option M₀.State} {sFin : Fin (m + 1) → Option M₀.State}
    (hinv : AllocInv M₀ m seen sDyn sFin) {k : ℕ} (hk : k < seen.length) (st' : M₀.State) :
    AllocInv M₀ m seen (Function.update sDyn seen[k] (some st'))
      (Function.update sFin ⟨k, Nat.lt_of_lt_of_le hk (hinv.len_le.trans (Nat.le_succ m))⟩
        (some st')) := by
  refine ⟨hinv.nodup, hinv.len_le, ?_, ?_, ?_⟩
  · intro sid hnot
    have hne : sid ≠ seen[k] := fun h => hnot (h ▸ List.getElem_mem hk)
    rw [Function.update_of_ne hne]
    exact hinv.unseen_none sid hnot
  · intro i hi
    by_cases hik : i = k
    · subst hik; simp
    · have hne_idx :
          (⟨i, Nat.lt_of_lt_of_le hi (hinv.len_le.trans (Nat.le_succ m))⟩ : Fin (m + 1)) ≠
            ⟨k, Nat.lt_of_lt_of_le hk (hinv.len_le.trans (Nat.le_succ m))⟩ :=
        fun h => hik (Fin.mk.inj h)
      have hne_val : seen[i] ≠ seen[k] := by
        intro h
        have hfin : (⟨i, hi⟩ : Fin seen.length) = ⟨k, hk⟩ :=
          (List.nodup_iff_injective_getElem.mp hinv.nodup) h
        exact hik (Fin.mk.inj hfin)
      rw [Function.update_of_ne hne_idx, Function.update_of_ne hne_val]
      exact hinv.agree i hi
  · intro i hi hlen
    have hne_idx :
        (⟨i, hi⟩ : Fin (m + 1)) ≠
          ⟨k, Nat.lt_of_lt_of_le hk (hinv.len_le.trans (Nat.le_succ m))⟩ := by
      intro h
      have := Fin.mk.inj h
      omega
    rw [Function.update_of_ne hne_idx]
    exact hinv.tail_none i hi hlen

private theorem allocInv_insert_fresh {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    {M₀ : Machine OracleSpec.empty E} {m : ℕ} {seen : List SID}
    {sDyn : SID → Option M₀.State} {sFin : Fin (m + 1) → Option M₀.State}
    (hinv : AllocInv M₀ m seen sDyn sFin) {sid : SID} (hnot : sid ∉ seen)
    (hlt : seen.length < m) (st' : M₀.State) :
    AllocInv M₀ m (seen ++ [sid]) (Function.update sDyn sid (some st'))
      (Function.update sFin ⟨seen.length, Nat.lt_succ_of_lt hlt⟩ (some st')) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hinv.nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact fun heq => hnot (heq ▸ ha)
  · simp; omega
  · intro x hx
    simp only [List.mem_append, List.mem_singleton, not_or] at hx
    rw [Function.update_of_ne hx.2]
    exact hinv.unseen_none x hx.1
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < seen.length
    · have hne_idx :
          (⟨i, Nat.lt_of_lt_of_le hi (by have := hinv.len_le; omega)⟩ : Fin (m + 1)) ≠
            ⟨seen.length, Nat.lt_succ_of_lt hlt⟩ := fun h => by
        have := Fin.mk.inj h; omega
      have hget : (seen ++ [sid])[i] = seen[i] := List.getElem_append_left hil
      have hne_val : seen[i] ≠ sid := fun h => hnot (h ▸ List.getElem_mem hil)
      rw [hget, Function.update_of_ne hne_idx, Function.update_of_ne hne_val]
      exact hinv.agree i hil
    · have hieq : i = seen.length := by omega
      subst hieq
      simp
  · intro i hi hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hne_idx : (⟨i, hi⟩ : Fin (m + 1)) ≠ ⟨seen.length, Nat.lt_succ_of_lt hlt⟩ := fun h => by
      have := Fin.mk.inj h; omega
    rw [Function.update_of_ne hne_idx]
    exact hinv.tail_none i hi (by omega)

private theorem parFinLazy_handle_none {I : Type} [DecidableEq I] {ιE : Type} {E : ιE → Type}
    (M₀ : Machine OracleSpec.empty E) (i : I) (e : ιE) (s : I → Option M₀.State)
    (hs : s i = none) :
    ((parFinLazy fun _ : I => M₀).handle (i, e)).run s = (do
      let st ← ProbOracleComp.sample M₀.init
      let __x ← M₀.handle e st
      pure (__x.1, Function.update s i (some __x.2))) := by
  dsimp only [parFinLazy, StateT.run]; rw [hs]

private theorem parFinLazy_handle_some {I : Type} [DecidableEq I] {ιE : Type} {E : ιE → Type}
    (M₀ : Machine OracleSpec.empty E) (i : I) (e : ιE) (s : I → Option M₀.State)
    (st : M₀.State) (hs : s i = some st) :
    ((parFinLazy fun _ : I => M₀).handle (i, e)).run s = (do
      let __x ← M₀.handle e st
      pure (__x.1, Function.update s i (some __x.2))) := by
  dsimp only [parFinLazy, StateT.run]; rw [hs]; simp only [pure_bind]

private theorem closeEval_runFrom_parFinLazy_eq_alloc {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} (M₀ : Machine OracleSpec.empty E) (m : ℕ) {γ : Type}
    {prog : ProbOracleComp (dynSessionSpec SID E) γ} {b : ℕ}
    (hb : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog b)
    (seen : List SID) (sDyn : SID → Option M₀.State) (sFin : Fin (m + 1) → Option M₀.State)
    (hinv : AllocInv M₀ m seen sDyn sFin) (hrem : seen.length + b ≤ m) :
    Machine.closeEval (Prod.fst <$> (parFinLazy fun _ => M₀).runFrom prog sDyn) =
      Machine.closeEval (Prod.fst <$>
        ((allocMachine SID m E).comp (parFinLazy fun _ => M₀)).runFrom prog (seen, sFin)) := by
  induction hb generalizing seen sDyn sFin with
  | pure a n => rfl
  | liftBind q cont n hcont ih =>
    rcases q with k | ⟨sid, e⟩
    · simp only [Sum.elim_inl, Nat.add_zero] at hrem
      erw [Machine.runFrom_bind, Machine.runFrom_bind]
      have hinl₁ : (parFinLazy fun _ => M₀).runFrom (OracleComp.query (Sum.inl k)) sDyn =
          (fun a => (a, sDyn)) <$> ProbOracleComp.sample (ProbComp.unifFin k) := by
        erw [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample]; rfl
      have hinl₂ : ((allocMachine SID m E).comp (parFinLazy fun _ => M₀)).runFrom
          (OracleComp.query (Sum.inl k)) (seen, sFin) =
          (fun a => (a, (seen, sFin))) <$> ProbOracleComp.sample (ProbComp.unifFin k) := by
        erw [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample]; rfl
      erw [hinl₁, hinl₂, bind_map_left, bind_map_left, map_bind, map_bind]
      conv_lhs => erw [Machine.closeEval_bind]
      conv_rhs => erw [Machine.closeEval_bind]
      dsimp only
      refine congrArg _ (funext fun a => ?_)
      exact ih a seen sDyn sFin hinv hrem
    · simp only [Sum.elim_inr] at hrem
      erw [Machine.runFrom_bind, Machine.runFrom_bind,
        ← ProbOracleComp.query, Machine.runFrom_query, Machine.runFrom_query]
      have hslot : ∀ j seen' (hmatch : allocSlot m seen sid = (j, seen')),
          (((allocMachine SID m E).comp (parFinLazy fun _ => M₀)).handle (sid, e)).run
            (seen, sFin) =
          (fun x => (x.1, (seen', x.2))) <$>
            ((parFinLazy fun _ => M₀).handle (j, e)).run sFin := by
        intro j seen' hmatch
        dsimp only [Machine.comp, allocMachine, StateT.run]
        rw [hmatch]
        erw [Machine.runFrom_bind, Machine.runFrom_query]
        erw [map_bind, ← bind_pure_comp]
        rfl
      have hNoneStep : ∀ (j : Fin (m + 1)) (seen' : List SID),
          allocSlot m seen sid = (j, seen') →
          sDyn sid = none → sFin j = none →
          (∀ st', AllocInv M₀ m seen' (Function.update sDyn sid (some st'))
            (Function.update sFin j (some st'))) →
          seen'.length + n ≤ m →
          Machine.closeEval (Prod.fst <$> (((parFinLazy fun _ => M₀).handle (sid, e)).run sDyn >>=
            fun x => (parFinLazy fun _ => M₀).runFrom (cont x.1) x.2)) =
          Machine.closeEval (Prod.fst <$>
            ((((allocMachine SID m E).comp (parFinLazy fun _ => M₀)).handle (sid, e)).run
              (seen, sFin) >>= fun x =>
                ((allocMachine SID m E).comp (parFinLazy fun _ => M₀)).runFrom (cont x.1) x.2)) :=
        fun j seen' halloc hsD hsF hinv' hrem' => by
          erw [hslot j seen' halloc]
          rw [parFinLazy_handle_none M₀ sid e sDyn hsD, parFinLazy_handle_none M₀ j e sFin hsF]
          conv_lhs => erw [map_bind, bind_assoc, Machine.closeEval_bind]
          conv_rhs => erw [map_bind, bind_map_left, bind_assoc, Machine.closeEval_bind]
          refine congrArg _ (funext fun st => ?_)
          conv_lhs => simp only [bind_assoc, pure_bind]; erw [Machine.closeEval_bind]
          conv_rhs => simp only [bind_assoc, pure_bind]; erw [Machine.closeEval_bind]
          refine congrArg _ (funext fun ⟨r, st'⟩ => ?_)
          exact ih r seen' (Function.update sDyn sid (some st'))
            (Function.update sFin j (some st')) (hinv' st') hrem'
      cases hfind : seen.idxOf? sid with
      | some k =>
        obtain ⟨hk, hget, _⟩ := List.idxOf?_eq_some_iff.mp hfind
        have hklt : k < m + 1 := Nat.lt_of_lt_of_le hk (hinv.len_le.trans (Nat.le_succ m))
        let j : Fin (m + 1) := ⟨k, hklt⟩
        have halloc : allocSlot m seen sid = (j, seen) := by
          simp [allocSlot, hfind, hklt, j]
        have heq : sFin j = sDyn sid := hget ▸ hinv.agree k hk
        cases hs : sDyn sid with
        | none =>
          exact hNoneStep j seen halloc hs (heq.trans hs)
            (fun st' => by rw [← hget]; exact allocInv_update_existing hinv hk st') (by omega)
        | some st =>
          erw [hslot j seen halloc]
          rw [parFinLazy_handle_some M₀ sid e sDyn st hs,
            parFinLazy_handle_some M₀ j e sFin st (heq.trans hs)]
          conv_lhs => simp only [bind_assoc, pure_bind]; erw [map_bind, Machine.closeEval_bind]
          conv_rhs =>
            erw [map_bind, bind_map_left]
            simp only [bind_assoc, pure_bind]
            erw [Machine.closeEval_bind]
          refine congrArg _ (funext fun ⟨r, st'⟩ => ?_)
          exact ih r seen (Function.update sDyn sid (some st')) (Function.update sFin j (some st'))
            (by rw [← hget]; exact allocInv_update_existing hinv hk st') (by omega)
      | none =>
        have hnot : sid ∉ seen := List.idxOf?_eq_none_iff.mp hfind
        have hlt : seen.length < m := by omega
        let j : Fin (m + 1) := ⟨seen.length, Nat.lt_succ_of_lt hlt⟩
        have halloc : allocSlot m seen sid = (j, seen ++ [sid]) := by
          simp [allocSlot, hfind, hlt, j]
        exact hNoneStep j (seen ++ [sid]) halloc
          (hinv.unseen_none sid hnot)
          (hinv.tail_none seen.length (Nat.lt_succ_of_lt hlt) le_rfl)
          (fun st' => allocInv_insert_fresh hinv hnot hlt st') (by simp; omega)

/-- **Lazy-vs-eager finite reindexing equivalence:** running `parFinLazy (fun _ => M₀)` on any
`b`-query-bounded dynamic-SID program gives the exact same output distribution as running eager
`SSP.parFin (fun (_ : Fin (b + 1)) => M₀)` on the first-touch reindexed program
`(allocMachine SID b E).link prog`. -/
theorem eval_run_parFinLazy_eq_parFin_alloc {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} (M₀ : Machine OracleSpec.empty E) (b : ℕ) {γ : Type}
    {prog : ProbOracleComp (dynSessionSpec SID E) γ}
    (hprog : OracleComp.IsQueryBounded prog b) :
    ((parFinLazy fun _ : SID => M₀).run prog).eval =
      ((parFin fun _ : Fin (b + 1) => M₀).run ((allocMachine SID b E).link prog)).eval := by
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog b :=
    hprog.of_le fun q => by cases q <;> simp
  have hinit : AllocInv M₀ b ([] : List SID) (fun _ => none) (fun _ => none) :=
    ⟨List.nodup_nil, Nat.zero_le b, fun _ _ => rfl, fun k hk => by simp at hk, fun _ _ _ => rfl⟩
  have hcomp : ((parFinLazy fun _ : SID => M₀).run prog).eval =
      (((allocMachine SID b E).comp (parFinLazy fun _ : Fin (b + 1) => M₀)).run prog).eval := by
    simp only [Machine.run, Machine.link]
    have hL : (parFinLazy fun _ : SID => M₀).init = pure fun _ => none := rfl
    have hR : ((allocMachine SID b E).comp (parFinLazy fun _ : Fin (b + 1) => M₀)).init =
        pure ([], fun _ => none) := by
      simp [Machine.comp, allocMachine, parFinLazy]
    erw [hL, hR, ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
    exact closeEval_runFrom_parFinLazy_eq_alloc M₀ b hcost [] _ _ hinit (by simp)
  rw [hcomp, Machine.run_comp, run_parFinLazy_eq_parFin]

end Allocator

end Cslib.Crypto.Protocols.SSP
