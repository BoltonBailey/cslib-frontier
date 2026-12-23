/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.Exec.Levels
public import CslibFrontier.Algorithms.Lean.CDCL.Exec.Analysis

/-! # CDCL solver states, moves, invariants, and array representation

List-backed specification state (`ExecL`, `ExecL.Inv`), verified moves (backjump and learn, unit
propagation, decide, restart, and clause deletion), and the array-backed executable state (`Exec`)
with read-back representation lemmas lifting invariants and rank decreases from `ExecL`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL Cslib.Logic.PL.CNF
open Cslib.Algorithms.WordRAM.ClauseCode (litCode)

variable {φ : CNF ℕ}

/-! ### The list-backed solver state and invariant -/

/-- **The state of the solver read back**, with the trail as a list of entries: its trail, the
numbered clauses of the database, and the log. The moves are specified, and the invariant stated,
on it; the solver's state `Cslib.Algorithms.Lean.CDCL.Exec` keeps the trail as arrays. -/
structure ExecL (φ : CNF ℕ) where
  /-- The trail. -/
  trail : XTrail
  /-- The numbered clauses of the database. -/
  db : List (ℕ × Clause ℕ)
  /-- The log of the certificate. -/
  log : LRATLog φ

/-- The clauses of the database. -/
def ExecL.clauses (S : ExecL φ) : CNF ℕ := S.db.map Prod.snd

/-- The abstract state of a solver state. -/
def ExecL.state (S : ExecL φ) : State := .run (XTrail.trail S.trail) S.clauses

/-- **The invariant of the solver**: the abstract invariant, the reasons of the trail, the numbers
of the database in the log, no clause of the database false below a decision, the numbered clauses
of `φ` in the database unless the root satisfies them, and the reasons in the database. -/
structure ExecL.Inv (S : ExecL φ) : Prop where
  run : RunInv φ φ.vars (XTrail.trail S.trail) S.clauses
  reasons : Reasons S.log S.trail
  db_log : ∀ e ∈ S.db, S.log.clause? e.1 = some e.2
  below : ∀ N d M₀, XTrail.trail S.trail = N ++ ⟨d, true⟩ :: M₀ →
    ∀ c ∈ S.clauses, ¬ Trail.Falsifies M₀ c
  /-- The numbered clauses of `φ` stay in the database, unless a literal of the root of the trail
  satisfies them. -/
  orig : ∀ e ∈ φ.lratDB,
    e ∈ S.db ∨ ∃ l ∈ e.2, l ∈ Trail.lits (XTrail.trail (XTrail.root S.trail))
  /-- The reasons of the trail are clauses of the database. -/
  reasons_db : ∀ r ∈ XTrail.reasonIds S.trail, ∃ R, (r, R) ∈ S.db

/-- The initial state: the empty trail, the clauses of `φ` with their numbers, and the empty log. -/
def ExecL.init (φ : CNF ℕ) : ExecL φ := ⟨[], φ.lratDB, LRATLog.init φ⟩

/-- In the numbering of `checkLRUP`, each number names its own clause. -/
theorem find?_zipIdx_map {e : ℕ × Clause ℕ} :
    ∀ (φ : CNF ℕ) (n : ℕ), e ∈ (φ.zipIdx n).map (fun p => (p.2 + 1, p.1)) →
      ((φ.zipIdx n).map (fun p => (p.2 + 1, p.1))).find? (·.1 == e.1) = some e
  | [], _, h => by simp at h
  | c :: φ, n, h => by
    simp only [List.zipIdx_cons, List.map_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · simp
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      have := List.le_snd_of_mem_zipIdx hp
      rw [List.find?_cons_of_neg (by simp; omega)]
      exact find?_zipIdx_map φ (n + 1) (List.mem_map.2 ⟨p, hp, rfl⟩)

/-- The clauses of the initial state are those of `φ`. -/
theorem ExecL.clauses_init (φ : CNF ℕ) : (ExecL.init φ).clauses = φ := by
  simp [ExecL.clauses, ExecL.init, lratDB, Function.comp_def]

theorem ExecL.init_inv (φ : CNF ℕ) : (ExecL.init φ).Inv :=
  ⟨by
      rw [ExecL.clauses_init]
      exact (Inv.init fun _ hc l hl => CNF.mem_vars.2 ⟨_, hc, l.2, hl⟩ : RunInv _ _ _ _),
    .nil, fun e he => by
      rw [LRATLog.clause?_eq]
      simp only [ExecL.init, LRATLog.init, lratDB] at he ⊢
      rw [find?_zipIdx_map φ 0 he]
      rfl,
    fun _ _ _ h => by simp [ExecL.init, XTrail.trail] at h,
    fun _ => .inl, fun _ hr => by simp [ExecL.init] at hr⟩

/-! ### Steps of the solver -/

private theorem split_implied_trail {l : Literal ℕ} {K N M₁ : Trail} {d : Literal ℕ}
    (h : ⟨l, false⟩ :: K = N ++ ⟨d, true⟩ :: M₁) :
    ∃ N', K = N' ++ ⟨d, true⟩ :: M₁ := by
  cases N with
  | nil => cases h
  | cons _ N' =>
    cases h
    exact ⟨N', rfl⟩

theorem ExecL.Inv.split_reasons {S : ExecL φ} (hS : S.Inv) {sp : Split}
    (hsp : XTrail.split S.trail = some sp) :
    Reasons S.log (sp.above ++ XEntry.decision sp.decision :: sp.below) :=
  (XTrail.split_eq_some hsp).1 ▸ hS.reasons

theorem ExecL.Inv.split_nodup {S : ExecL φ} (hS : S.Inv) {sp : Split}
    (hsp : XTrail.split S.trail = some sp) :
    (Trail.vars (XTrail.trail (sp.above ++ XEntry.decision sp.decision :: sp.below))).Nodup :=
  (XTrail.split_eq_some hsp).1 ▸ hS.run.nodup

/-- The variables of the current level, from the newest decision up, are distinct. -/
theorem ExecL.Inv.split_level_nodup {S : ExecL φ} (hS : S.Inv) {sp : Split}
    (hsp : XTrail.split S.trail = some sp) :
    (Trail.vars (XTrail.trail sp.above ++ [⟨sp.decision, true⟩])).Nodup :=
  (vars_append .. ▸ trail_level .. ▸ hS.split_nodup hsp).of_append_left

theorem ExecL.Inv.split_cur {S : ExecL φ} (hS : S.Inv) {sp : Split}
    (hsp : XTrail.split S.trail = some sp) {e : ℕ × Clause ℕ} (he : e ∈ S.db)
    (hconf : Trail.Falsifies (XTrail.trail S.trail) e.2) :
    ∃ y ∈ e.2, y.negate ∈ Trail.lits (XTrail.trail sp.above ++ [⟨sp.decision, true⟩]) :=
  exists_cur (XTrail.trail_of_split hsp ▸ hconf)
    (hS.below _ _ _ (XTrail.trail_of_split hsp) e.2 (List.mem_map.2 ⟨e, he, rfl⟩))

/-- A clause learned at a conflict, above and below the newest decision of the split `sp`. -/
abbrev ExecL.LearnedAt (S : ExecL φ) (sp : Split) : Type :=
  Learned S.log (XTrail.trail sp.above ++ [⟨sp.decision, true⟩]) (XTrail.trail sp.below)

/-- **The backjump of a conflict** at the split `sp`, as MiniSat's: the entries undone, the newest
decision level and the levels below it with no `marked` variable, and the trail kept. With the
variables of the learned clause marked, the trail kept is the trail at the second highest level of
the learned clause (`Cslib.Algorithms.Lean.CDCL.ExecL.jump_kept`). The cost is that of reading the
levels undone and the first level kept. -/
def ExecL.jump (_S : ExecL φ) (sp : Split) (marked : ℕ → Bool) : XTrail × XTrail :=
  let r := XTrail.dropLevels marked sp.below
  (sp.above ++ .decision sp.decision :: r.1, r.2)

/-- The entries undone end with a decision, and the learned clause is asserting on the trail
kept. -/
theorem ExecL.jump_spec {S : ExecL φ} {sp : Split} (hsp : XTrail.split S.trail = some sp)
    (L : S.LearnedAt sp) {marked : ℕ → Bool}
    (hmarked : ∀ v ∈ L.clause.map Prod.fst, marked v = true) :
    S.trail = (S.jump sp marked).1 ++ (S.jump sp marked).2 ∧
    (∃ J d, (S.jump sp marked).1 = J ++ [.decision d]) ∧
    (∀ y ∈ L.clause, y ≠ L.lit → y.negate ∈ Trail.lits (XTrail.trail (S.jump sp marked).2)) ∧
    L.lit.1 ∉ Trail.vars (XTrail.trail (S.jump sp marked).2) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := XTrail.dropLevels_spec marked sp.below
  set r := XTrail.dropLevels marked sp.below
  have hbelow : XTrail.trail sp.below = XTrail.trail r.1 ++ XTrail.trail r.2 :=
    congrArg XTrail.trail h₁ ▸ XTrail.trail_append ..
  refine ⟨by rw [(XTrail.split_eq_some hsp).1, h₁]; simp [ExecL.jump, r],
    h₂.elim (fun h => ⟨sp.above, sp.decision, by simp [ExecL.jump, r, h]⟩)
      fun ⟨J, d, h⟩ => ⟨sp.above ++ .decision sp.decision :: J, d, by simp [ExecL.jump, r, h]⟩,
    fun y hy hne => ?_,
    fun h => L.undef ((congrArg Trail.vars hbelow).trans (vars_append ..) ▸
      List.mem_append_right _ h)⟩
  refine (List.mem_append.1 (lits_append .. ▸ hbelow ▸ L.false_below y hy hne)).resolve_left
    fun hU => ?_
  obtain ⟨_, hmem, hel⟩ := List.mem_map.1 hU
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hmem
  have hm := h₃ x hx
  rw [hel] at hm
  simp [Std.Internal.Sat.Literal.negate, hmarked y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)] at hm

/-- **The target of the backjump**: the trail kept is the root, or its newest level has a marked
variable, in an implied entry or in the decision. With exactly the variables of the learned clause
marked, and none in the levels undone (`Cslib.Algorithms.Lean.CDCL.XTrail.dropLevels_spec`), this
is MiniSat's target: the highest level of the learned clause's literals other than the asserting
one, or the root for a unit clause. -/
theorem ExecL.jump_kept {S : ExecL φ} (sp : Split) {marked : ℕ → Bool} :
    (∀ x ∈ (S.jump sp marked).2, x.entry.decision = false) ∨
      ∃ N d M₀, (S.jump sp marked).2 = N ++ .decision d :: M₀ ∧
        (∀ x ∈ N, x.entry.decision = false) ∧
        (marked d.1 = true ∨ ∃ x ∈ N, marked x.entry.lit.1 = true) :=
  (XTrail.dropLevels_spec marked sp.below).2.2.2

/-- The state after Backjump and Learn, back to the trail `K` with the asserting literal implied by
the learned clause, which is added to the log. -/
def ExecL.afterConflictWith {sp : Split} (S : ExecL φ) (L : S.LearnedAt sp) (K : XTrail) :
    ExecL φ :=
  ⟨.implied L.lit L.id :: K, (L.id, L.clause) :: S.db, L.log⟩

/-- The learned clause of a conflict, and the state after Backjump and Learn: back to the trail
kept by `ExecL.jump`, with the asserting literal implied by the learned clause, which is added to
the log as one RUP step. -/
def ExecL.afterConflict (S : ExecL φ) (sp : Split) (L : S.LearnedAt sp) (marked : ℕ → Bool) :
    ExecL φ :=
  S.afterConflictWith L (S.jump sp marked).2

/-- Backjump and Learn keep the invariant and lower the rank. -/
theorem ExecL.afterConflict_spec {S : ExecL φ} (hS : S.Inv) {e : ℕ × Clause ℕ} (he : e ∈ S.db)
    (hconf : Trail.Falsifies (XTrail.trail S.trail) e.2) {sp : Split}
    (hsp : XTrail.split S.trail = some sp) (L : S.LearnedAt sp) {marked : ℕ → Bool}
    (hmarked : ∀ v ∈ L.clause.map Prod.fst, marked v = true) :
    (S.afterConflict sp L marked).Inv ∧
      rank φ.vars (S.afterConflict sp L marked).state < rank φ.vars S.state := by
  obtain ⟨hUK, ⟨J, d', hJ⟩, hfalseK, hundefK⟩ := ExecL.jump_spec hsp L hmarked
  set K := (S.jump sp marked).2
  have hsplitK : XTrail.trail S.trail = XTrail.trail J ++ ⟨d', true⟩ :: XTrail.trail K := by
    rw [hUK, hJ]
    simp
  have hentails : ∀ σ, CNF.eval σ S.clauses = true → L.clause.eval σ = true :=
    fun σ hσ => L.log.eval_of_clause? L.clause?_eq (hS.run.models σ ▸ hσ)
  have hbj : BasicStep (.run (XTrail.trail S.trail) S.clauses)
      (.run (⟨L.lit, false⟩ :: XTrail.trail K) S.clauses) := by
    have hocc : L.lit.1 ∈ Trail.vars (XTrail.trail S.trail) := by
      rw [(XTrail.split_eq_some hsp).1, trail_level, vars_append]
      exact List.mem_append_left _ (Trail.mem_vars_of_negate_mem L.above)
    rw [hsplitK] at hconf hocc ⊢
    exact .backjump (List.mem_map.2 ⟨e, he, rfl⟩) hconf hentails L.mem hfalseK hundefK (.inr hocc)
  have hlearn : Learn (.run (⟨L.lit, false⟩ :: XTrail.trail K) S.clauses)
      (.run (⟨L.lit, false⟩ :: XTrail.trail K) (L.clause :: S.clauses)) :=
    .learn hentails fun l hl => .inr <|
      if hne : l = L.lit then by subst hne; simp [Trail.vars]
      else List.mem_cons_of_mem _ (Trail.mem_vars_of_negate_mem (hfalseK l hl hne))
  have hroot : XTrail.root S.trail = XTrail.root K := by
    rw [hUK, hJ, List.append_assoc, List.singleton_append, XTrail.root_append_decision]
  refine ⟨⟨Step.inv (.inr (.inl hlearn))
      (Step.inv (.inl hbj) (show CDCL.Inv φ φ.vars (.run _ _) from hS.run)),
    .implied L.lit L.id ((hUK ▸ hS.reasons).append_right.mono L.ext) L.clause?_eq L.mem hfalseK,
    fun e' he' => (List.mem_cons.1 he').elim (· ▸ L.clause?_eq) fun h => L.ext _ _ (hS.db_log e' h),
    fun N d M₁ hN c hc' => ?_,
    fun e' he' => (hS.orig e' he').imp (List.mem_cons_of_mem _) fun ⟨l, hl, hlr⟩ =>
      ⟨l, hl, XTrail.lits_root_cons (hroot ▸ hlr)⟩,
    fun r hr => (List.mem_cons.1 hr).elim (· ▸ ⟨L.clause, List.mem_cons_self⟩) fun hr =>
      let ⟨R, hR⟩ := hS.reasons_db r
        (hUK.symm ▸ (XTrail.reasonIds_append ..).symm ▸ List.mem_append_right _ hr)
      ⟨R, List.mem_cons_of_mem _ hR⟩⟩,
    (LearnOrForget.rank_eq (.inl hlearn)).trans_lt (hbj.rank_lt hS.run)⟩
  obtain ⟨N', hN'⟩ := split_implied_trail (K := XTrail.trail K) hN
  rcases List.mem_cons.1 hc' with rfl | hc'
  · exact fun hfalse => hundefK <| hN' ▸ vars_append .. ▸
      List.mem_append_right _ (List.mem_cons_of_mem _
        (Trail.mem_vars_of_negate_mem (hfalse _ L.mem)))
  · exact hS.below (XTrail.trail J ++ ⟨d', true⟩ :: N') d M₁ (by rw [hsplitK, hN']; simp) c hc'

/-- A unit clause of the database under the assignment `A`: a numbered clause with every literal but
one false, that literal being unassigned. -/
def findUnit (A : Assign) (db : List (ℕ × Clause ℕ)) : Option ((ℕ × Clause ℕ) × Literal ℕ) :=
  db.findSome? fun e => (e.2.find? fun l =>
    !A.assigned l.1 && e.2.all fun l' => l' == l || A.holds l'.negate).map (e, ·)

theorem findUnit_spec {A : Assign} {M : Trail} (hA : A.Agrees M) {db : List (ℕ × Clause ℕ)}
    {e : ℕ × Clause ℕ} {l : Literal ℕ} (h : findUnit A db = some (e, l)) :
    e ∈ db ∧ l ∈ e.2 ∧ l.1 ∉ Trail.vars M ∧ ∀ l' ∈ e.2, l' ≠ l → l'.negate ∈ Trail.lits M := by
  obtain ⟨e', he', h'⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨l', hl', hel⟩ := Option.map_eq_some_iff.1 h'
  cases hel
  have hs := List.find?_some hl'
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hs
  exact ⟨he', List.mem_of_find?_eq_some hl',
    fun hv => by rw [(hA.assigned_iff _).2 hv] at hs; exact absurd hs.1 (by decide),
    fun l' hl' hne => (hA.holds_iff _).1 ((hs.2 l' hl').resolve_left hne)⟩

/-- **UnitPropagate**: add the literal of a unit clause, with that clause as its reason. -/
def ExecL.propagate (S : ExecL φ) (e : ℕ × Clause ℕ) (l : Literal ℕ) : ExecL φ :=
  ⟨.implied l e.1 :: S.trail, S.db, S.log⟩

/-- UnitPropagate with a clause of the database keeps the invariant and lowers the rank. -/
theorem ExecL.propagate_spec {S : ExecL φ} (hS : S.Inv) {e : ℕ × Clause ℕ} {l : Literal ℕ}
    (he : e ∈ S.db) (hl : l ∈ e.2) (hundef : l.1 ∉ Trail.vars (XTrail.trail S.trail))
    (hfalse : ∀ l' ∈ e.2, l' ≠ l → l'.negate ∈ Trail.lits (XTrail.trail S.trail)) :
    (S.propagate e l).Inv ∧ rank φ.vars (S.propagate e l).state < rank φ.vars S.state := by
  have hstep : BasicStep (.run (XTrail.trail S.trail) S.clauses)
      (.run (⟨l, false⟩ :: XTrail.trail S.trail) S.clauses) :=
    .unitPropagate (List.mem_map.2 ⟨e, he, rfl⟩) hl hfalse hundef
  refine ⟨⟨Step.inv (.inl hstep) (show CDCL.Inv φ φ.vars (.run _ _) from hS.run),
    .implied l e.1 hS.reasons (hS.db_log e he) hl hfalse, hS.db_log,
    fun N d M₁ hN c hc' =>
      let ⟨N', hN'⟩ := split_implied_trail hN
      hS.below N' d M₁ hN' c hc',
    fun e' he' => (hS.orig e' he').imp id fun ⟨l', hl', hr⟩ => ⟨l', hl', XTrail.lits_root_cons hr⟩,
    fun r hr => (List.mem_cons.1 hr).elim (· ▸ ⟨e.2, he⟩) (hS.reasons_db r)⟩,
    hstep.rank_lt hS.run⟩

/-- **Decide**: add the literal of the variable `x` with polarity `b` as a decision. -/
def ExecL.decide (S : ExecL φ) (x : ℕ) (b : Bool) : ExecL φ :=
  ⟨.decision (x, b) :: S.trail, S.db, S.log⟩

theorem ExecL.decide_spec {S : ExecL φ} (hS : S.Inv)
    (hnoconf : ∀ c ∈ S.clauses, ¬ Trail.Falsifies (XTrail.trail S.trail) c) {x : ℕ}
    (hx : x ∈ S.clauses.vars) (hundef : x ∉ Trail.vars (XTrail.trail S.trail)) (b : Bool) :
    (S.decide x b).Inv ∧ rank φ.vars (S.decide x b).state < rank φ.vars S.state := by
  have hstep : BasicStep (.run (XTrail.trail S.trail) S.clauses)
      (.run (⟨(x, b), true⟩ :: XTrail.trail S.trail) S.clauses) :=
    .decide (l := (x, b)) hundef hx
  refine ⟨⟨Step.inv (.inl hstep) (show CDCL.Inv φ φ.vars (.run _ _) from hS.run),
    .decision _ hS.reasons, hS.db_log, fun N d M₁ hN c hc' => by
      cases N with
      | nil =>
        simp only [ExecL.decide, XTrail.trail_cons, List.nil_append, List.cons.injEq] at hN
        exact hN.2 ▸ hnoconf c hc'
      | cons _ N =>
        simp only [ExecL.decide, XTrail.trail_cons, List.cons_append, List.cons.injEq] at hN
        exact hS.below N d M₁ hN.2 c hc',
    fun e' he' => (hS.orig e' he').imp id fun ⟨l', hl', hr⟩ => ⟨l', hl', XTrail.lits_root_cons hr⟩,
    hS.reasons_db⟩, hstep.rank_lt hS.run⟩

/-! ### Restarts -/

/-- **Restart**: going back to the root of the trail, keeping the database and the log. -/
def ExecL.restart (S : ExecL φ) : ExecL φ := ⟨XTrail.root S.trail, S.db, S.log⟩

/-- Restart keeps the invariant. -/
theorem ExecL.restart_inv {S : ExecL φ} (hS : S.Inv) : S.restart.Inv := by
  obtain ⟨A, hA⟩ := XTrail.root_suffix S.trail
  have hrun := hS.run
  rw [hA, XTrail.trail_append] at hrun
  refine ⟨⟨hrun.models, hrun.pmodels, (vars_append .. ▸ hrun.nodup).of_append_right,
    fun x hx => hrun.subset x (vars_append .. ▸ List.mem_append_right _ hx), hrun.db_vars,
    Trail.entailed_append hrun.entailed⟩,
    (hA ▸ hS.reasons).append_right, hS.db_log, fun N d M₀ hN => ?_,
    fun e' he' => by simpa [ExecL.restart, XTrail.root_root] using hS.orig e' he',
    fun r hr => hS.reasons_db r (XTrail.mem_reasonIds_root hr)⟩
  obtain ⟨x, hx, hxe⟩ := List.mem_map.1 (hN ▸ List.mem_append_right _ List.mem_cons_self :
    (⟨d, true⟩ : Entry) ∈ XTrail.trail (XTrail.root S.trail))
  exact absurd (XTrail.root_no_decision S.trail x hx) (by simp [hxe])

/-! ### Forgetting clauses -/

/-- The numbers of the clauses of `φ` are at most its length. -/
theorem le_length_of_mem_lratDB {e : ℕ × Clause ℕ} (he : e ∈ φ.lratDB) : e.1 ≤ φ.length := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  have := List.snd_lt_add_of_mem_zipIdx hp
  omega

/-- Every clause of `φ` has a number. -/
theorem exists_mem_lratDB {c : Clause ℕ} (hc : c ∈ φ) : ∃ e ∈ φ.lratDB, e.2 = c := by
  rw [← List.zipIdx_map_fst 0 φ] at hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
  exact ⟨(p.2 + 1, p.1), List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩

/-- **Forget**: deleting the clauses numbered `ids` from the database and the log. -/
def ExecL.forget (S : ExecL φ) (ids : List ℕ) : ExecL φ :=
  ⟨S.trail, CNF.LRATLog.eraseIds S.db ids, S.log.delete ids⟩

/-- The database after Forget: the clauses whose number is not deleted. -/
theorem ExecL.mem_forget_db {S : ExecL φ} {ids : List ℕ} {e : ℕ × Clause ℕ} :
    e ∈ (S.forget ids).db ↔ e ∈ S.db ∧ e.1 ∉ ids := by
  simp [ExecL.forget, CNF.LRATLog.eraseIds_eq]

/-- **Forgetting clauses** keeps the invariant, if they are not reasons of the trail, and the
clauses of `φ` among them are satisfied by the root of the trail. The reasons kept entail the root
(`Cslib.Algorithms.Lean.CDCL.Reasons.eval_of_no_decision`), so the remaining clauses still have the
models of `φ`, and their partial models, through the root, satisfy `φ`. This does not show that
each removed clause is partially entailed by the remaining ones, the side condition of the abstract
`Forget` rule; the invariant does not need it. -/
theorem ExecL.forget_inv {S : ExecL φ} (hS : S.Inv) {ids : List ℕ}
    (horig : ∀ e ∈ S.db, e ∈ φ.lratDB → e.1 ∈ ids →
      ∃ l ∈ e.2, l ∈ Trail.lits (XTrail.trail (XTrail.root S.trail)))
    (hreasons : ∀ r ∈ XTrail.reasonIds S.trail, r ∉ ids) :
    (S.forget ids).Inv := by
  have hmem {e} (he : e ∈ (S.forget ids).db) := ExecL.mem_forget_db.1 he
  have hsub : ∀ c ∈ (S.forget ids).clauses, c ∈ S.clauses := fun _ hc =>
    let ⟨e, he, h⟩ := List.mem_map.1 hc
    List.mem_map.2 ⟨e, (hmem he).1, h⟩
  have hkeep : ∀ e ∈ φ.lratDB, e ∈ (S.forget ids).db ∨
      ∃ l ∈ e.2, l ∈ Trail.lits (XTrail.trail (XTrail.root S.trail)) := fun e he =>
    (hS.orig e he).elim (fun h =>
      if hid : e.1 ∈ ids then .inr (horig e h he hid)
      else .inl (ExecL.mem_forget_db.2 ⟨h, hid⟩)) .inr
  have hreasons_db : ∀ r ∈ XTrail.reasonIds S.trail, ∃ R, (r, R) ∈ (S.forget ids).db := fun r hr =>
    let ⟨R, hR⟩ := hS.reasons_db r hr
    ⟨R, ExecL.mem_forget_db.2 ⟨hR, hreasons r hr⟩⟩
  have hpmodels : ∀ ρ, PModels ρ (S.forget ids).clauses → PModels ρ φ := fun ρ hρ c hc => by
    obtain ⟨_, hA⟩ := XTrail.root_suffix S.trail
    have hroot := Reasons.psat_of_no_decision (db := (S.forget ids).db)
      (fun e he => hS.db_log e (hmem he).1)
      (fun e he => hρ e.2 (List.mem_map.2 ⟨e, he, rfl⟩)) (hA ▸ hS.reasons).append_right
      (XTrail.root_no_decision _) (fun r hr => hreasons_db r (XTrail.mem_reasonIds_root hr))
    obtain ⟨e, he, rfl⟩ := exists_mem_lratDB hc
    exact (hkeep e he).elim (fun h' => hρ e.2 (List.mem_map.2 ⟨e, h', rfl⟩))
      fun ⟨l, hl, hlr⟩ => ⟨l, hl, hroot l hlr⟩
  exact ⟨⟨fun σ => Bool.eq_iff_iff.2
      ⟨fun h => (CNF.eval_eq_true_iff σ φ).2 fun c hc =>
          PEntails.eval (fun ρ hρ => hpmodels ρ hρ c hc) σ h,
        fun h => (CNF.eval_eq_true_iff σ _).2 fun c hc =>
          (CNF.eval_eq_true_iff σ S.clauses).1 (hS.run.models σ ▸ h) c (hsub c hc)⟩,
      hpmodels, hS.run.nodup, hS.run.subset, fun c hc => hS.run.db_vars c (hsub c hc),
      hS.run.entailed⟩,
    hS.reasons.delete hreasons,
    fun e he => (LRATLog.clause?_delete (hmem he).2).trans (hS.db_log e (hmem he).1),
    fun N d M₀ hN c hc => hS.below N d M₀ hN c (hsub c hc), hkeep, hreasons_db⟩

/-- Forgetting leaves the trail, hence the rank, unchanged. -/
theorem ExecL.rank_forget (S : ExecL φ) (ids : List ℕ) :
    rank φ.vars (S.forget ids).state = rank φ.vars S.state := rfl

/-! ### The solver state on arrays -/

/-- **The state of the solver**: its trail as arrays (`Cslib.Algorithms.Lean.CDCL.ATrail`), the
numbered clauses of the database, and the log. Its moves and its invariant are those of the state
`ExecL` it reads back as (`Cslib.Algorithms.Lean.CDCL.Exec.toL`): each move has a representation
lemma, through which the invariants carry over. -/
structure Exec (φ : CNF ℕ) where
  /-- The trail, as arrays. -/
  tr : ATrail
  /-- The numbered clauses of the database. -/
  db : List (ℕ × Clause ℕ)
  /-- The log of the certificate. -/
  log : LRATLog φ

namespace Exec

/-- The state read back, with the trail as a list of entries. -/
def toL (S : Exec φ) : ExecL φ := ⟨S.tr.toX, S.db, S.log⟩

/-- The trail read back as a list of entries, newest first. -/
def trail (S : Exec φ) : XTrail := S.tr.toX

/-- The clauses of the database. -/
def clauses (S : Exec φ) : CNF ℕ := S.db.map Prod.snd

/-- The abstract state. -/
def state (S : Exec φ) : State := S.toL.state

@[simp] theorem toL_trail (S : Exec φ) : S.toL.trail = S.trail := rfl

@[simp] theorem toL_db (S : Exec φ) : S.toL.db = S.db := rfl

@[simp] theorem toL_log (S : Exec φ) : S.toL.log = S.log := rfl

@[simp] theorem toL_clauses (S : Exec φ) : S.toL.clauses = S.clauses := rfl

/-- The invariant, `ExecL.Inv` of the state read back. -/
def Inv (S : Exec φ) : Prop := S.toL.Inv

/-- A clause learned at a conflict, above and below the newest decision of the split `sp`: the
type `ExecL.LearnedAt` of the state read back, stated on the log itself, so that compiled code
reading the log of a learned clause does not read the trail back. -/
abbrev LearnedAt (S : Exec φ) (sp : Split) : Type :=
  Learned S.log (XTrail.trail sp.above ++ [⟨sp.decision, true⟩]) (XTrail.trail sp.below)

/-- The initial state: the empty trail, the clauses of `φ` with their numbers, and the empty
log. -/
def init (φ : CNF ℕ) : Exec φ := ⟨ATrail.empty, φ.lratDB, LRATLog.init φ⟩

theorem toL_init (φ : CNF ℕ) : (init φ).toL = ExecL.init φ := rfl

theorem clauses_init (φ : CNF ℕ) : (init φ).clauses = φ := ExecL.clauses_init φ

theorem init_inv (φ : CNF ℕ) : (init φ).Inv := ExecL.init_inv φ

/-- **UnitPropagate**: the literal of a unit clause pushed, with that clause as its reason. -/
def propagate (S : Exec φ) (e : ℕ × Clause ℕ) (l : Literal ℕ) : Exec φ :=
  ⟨S.tr.push (litCode l) (e.1 + 1), S.db, S.log⟩

theorem toL_propagate (S : Exec φ) (e : ℕ × Clause ℕ) (l : Literal ℕ) :
    (S.propagate e l).toL = S.toL.propagate e l :=
  congrArg (ExecL.mk · S.db S.log) (S.tr.toX_push (.implied l e.1))

@[simp] theorem trail_propagate (S : Exec φ) (e : ℕ × Clause ℕ) (l : Literal ℕ) :
    (S.propagate e l).trail = .implied l e.1 :: S.trail :=
  S.tr.toX_push (.implied l e.1)

theorem propagate_spec {S : Exec φ} (hS : S.Inv) {e : ℕ × Clause ℕ} {l : Literal ℕ}
    (he : e ∈ S.db) (hl : l ∈ e.2) (hundef : l.1 ∉ Trail.vars (XTrail.trail S.trail))
    (hfalse : ∀ l' ∈ e.2, l' ≠ l → l'.negate ∈ Trail.lits (XTrail.trail S.trail)) :
    (S.propagate e l).Inv ∧ rank φ.vars (S.propagate e l).state < rank φ.vars S.state := by
  rw [Inv, state, state, toL_propagate]
  exact ExecL.propagate_spec hS he hl hundef hfalse

/-- **Decide**: the literal of the variable `x` with polarity `b` pushed as a decision. -/
def decide (S : Exec φ) (x : ℕ) (b : Bool) : Exec φ := ⟨S.tr.push (litCode (x, b)) 0, S.db, S.log⟩

theorem toL_decide (S : Exec φ) (x : ℕ) (b : Bool) : (S.decide x b).toL = S.toL.decide x b :=
  congrArg (ExecL.mk · S.db S.log) (S.tr.toX_push (.decision (x, b)))

@[simp] theorem trail_decide (S : Exec φ) (x : ℕ) (b : Bool) :
    (S.decide x b).trail = .decision (x, b) :: S.trail :=
  S.tr.toX_push (.decision (x, b))

theorem decide_spec {S : Exec φ} (hS : S.Inv)
    (hnoconf : ∀ c ∈ S.clauses, ¬ Trail.Falsifies (XTrail.trail S.trail) c) {x : ℕ}
    (hx : x ∈ S.clauses.vars) (hundef : x ∉ Trail.vars (XTrail.trail S.trail)) (b : Bool) :
    (S.decide x b).Inv ∧ rank φ.vars (S.decide x b).state < rank φ.vars S.state := by
  rw [Inv, state, state, toL_decide]
  exact ExecL.decide_spec hS hnoconf hx hundef b

/-- **Restart**: popping back to the oldest decision, keeping the root of the trail. -/
def restart (S : Exec φ) : Exec φ := ⟨S.tr.shrink S.tr.rootPos, S.db, S.log⟩

@[simp] theorem trail_restart (S : Exec φ) : S.restart.trail = XTrail.root S.trail := by
  rw [trail, restart, ATrail.toX_shrink _ S.tr.rootPos_le, trail, ATrail.toX,
    ATrail.root_seg, ATrail.rootPos]

theorem toL_restart (S : Exec φ) : S.restart.toL = S.toL.restart :=
  congrArg (ExecL.mk · S.db S.log) S.trail_restart

theorem restart_inv {S : Exec φ} (hS : S.Inv) : S.restart.Inv := by
  rw [Inv, toL_restart]
  exact ExecL.restart_inv hS

/-- **Forget**: deleting the clauses numbered `ids` from the database and the log. -/
def forget (S : Exec φ) (ids : List ℕ) : Exec φ :=
  ⟨S.tr, CNF.LRATLog.eraseIds S.db ids, S.log.delete ids⟩

theorem toL_forget (S : Exec φ) (ids : List ℕ) : (S.forget ids).toL = S.toL.forget ids := rfl

@[simp] theorem trail_forget (S : Exec φ) (ids : List ℕ) : (S.forget ids).trail = S.trail := rfl

theorem mem_forget_db {S : Exec φ} {ids : List ℕ} {e : ℕ × Clause ℕ} :
    e ∈ (S.forget ids).db ↔ e ∈ S.db ∧ e.1 ∉ ids :=
  ExecL.mem_forget_db (S := S.toL)

theorem forget_inv {S : Exec φ} (hS : S.Inv) {ids : List ℕ}
    (horig : ∀ e ∈ S.db, e ∈ φ.lratDB → e.1 ∈ ids →
      ∃ l ∈ e.2, l ∈ Trail.lits (XTrail.trail (XTrail.root S.trail)))
    (hreasons : ∀ r ∈ XTrail.reasonIds S.trail, r ∉ ids) :
    (S.forget ids).Inv :=
  ExecL.forget_inv hS horig hreasons

theorem rank_forget (S : Exec φ) (ids : List ℕ) :
    rank φ.vars (S.forget ids).state = rank φ.vars S.state := rfl

/-- The state after Backjump and Learn: the trail popped down to `q` entries, the asserting
literal pushed with the learned clause as its reason, and the clause added to the log. -/
def afterConflictAt {sp : Split} (S : Exec φ) (L : S.LearnedAt sp) (q : ℕ) : Exec φ :=
  ⟨(S.tr.shrink q).push (litCode L.lit) (L.id + 1), (L.id, L.clause) :: S.db, L.log⟩

theorem toL_afterConflictAt {sp : Split} (S : Exec φ) (L : S.LearnedAt sp) {q : ℕ}
    (hq : q ≤ S.tr.size) :
    (S.afterConflictAt L q).toL = S.toL.afterConflictWith L (S.tr.seg 0 q) :=
  congrArg (ExecL.mk · ((L.id, L.clause) :: S.db) L.log) <|
    ((S.tr.shrink q).toX_push (.implied L.lit L.id)).trans
      (congrArg (XEntry.implied L.lit L.id :: ·) (ATrail.toX_shrink _ hq))

/-- **Backjump and Learn**, at the newest decision `p`: back to the trail kept by `ExecL.jump`,
popping the entries undone, with the asserting literal implied by the learned clause. -/
def afterConflict (S : Exec φ) (p : ℕ) (L : S.LearnedAt (S.tr.splitAt p)) (marked : ℕ → Bool) :
    Exec φ :=
  S.afterConflictAt L (S.tr.cutPos marked p)

/-- **The backjump read back**: the entries undone are those from the backjump point up, and the
trail kept is the one below it. -/
theorem jump_eq (S : Exec φ) {p : ℕ} (hp : S.tr.IsNewest p) (marked : ℕ → Bool) :
    S.toL.jump (S.tr.splitAt p) marked =
      (S.tr.seg (S.tr.cutPos marked p) (S.tr.size - S.tr.cutPos marked p),
        S.tr.seg 0 (S.tr.cutPos marked p)) := by
  obtain ⟨hq, hd⟩ := S.tr.dropLevels_seg marked p
  simp only [ExecL.jump, ATrail.splitAt, hd, Prod.mk.injEq, and_true]
  exact (S.tr.seg_split_decision hq hp.lt hp.decision).symm

theorem cutPos_le {S : Exec φ} {p : ℕ} (hp : S.tr.IsNewest p) (marked : ℕ → Bool) :
    S.tr.cutPos marked p ≤ S.tr.size :=
  (S.tr.dropLevels_seg marked p).1.trans hp.lt.le

theorem toL_afterConflict (S : Exec φ) {p : ℕ} (hp : S.tr.IsNewest p)
    (L : S.LearnedAt (S.tr.splitAt p)) (marked : ℕ → Bool) :
    (S.afterConflict p L marked).toL = S.toL.afterConflict (S.tr.splitAt p) L marked := by
  rw [afterConflict, toL_afterConflictAt _ _ (cutPos_le hp marked)]
  unfold ExecL.afterConflict
  rw [S.jump_eq hp]

/-- Backjump and Learn keep the invariant and lower the rank. -/
theorem afterConflict_spec {S : Exec φ} (hS : S.Inv) {e : ℕ × Clause ℕ} (he : e ∈ S.db)
    (hconf : Trail.Falsifies (XTrail.trail S.trail) e.2) {p : ℕ} (hp : S.tr.IsNewest p)
    (L : S.LearnedAt (S.tr.splitAt p)) {marked : ℕ → Bool}
    (hmarked : ∀ v ∈ L.clause.map Prod.fst, marked v = true) :
    (S.afterConflict p L marked).Inv ∧
      rank φ.vars (S.afterConflict p L marked).state < rank φ.vars S.state := by
  rw [Inv, state, state, S.toL_afterConflict hp]
  exact ExecL.afterConflict_spec hS he hconf hp.split L hmarked

end Exec

end Cslib.Algorithms.Lean.CDCL
