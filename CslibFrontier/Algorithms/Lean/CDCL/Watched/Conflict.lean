/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.Watched.Core

/-! # Conflict backjumping, decisions, and restarts

Trail marking (`ATrail.assignLevelAt`, `clearedMarks`, `jumpMarks`, `jumpMarksFrom`), single-pass
undoing (`ATrail.undoGo`), second-watch placement (`ATrail.topMarked`, `secondOn`), conflict
backjump and learning (`WExec.afterConflict`), short-clause propagation (`WExec.propagateShort`),
VSIDS variable selection and decisions (`WExec.pickVar`, `WExec.decide`), and restarts
(`WExec.restart`).
-/

public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL Cslib.Logic.PL.CNF
open Cslib.Algorithms.WordRAM.ClauseCode (litCode litCode_injective)

variable {φ : CNF ℕ}

/-- A learned clause has no repetitions. -/
theorem Learned.dedupLits_clause {log : LRATLog φ} {A M₀ : Trail} (L : Learned log A M₀) :
    dedupLits L.clause = L.clause :=
  dedupKey_of_nodup litCode_injective L.nodup

/-- The number of a learned clause is a learned number: beyond the clauses of `φ`. -/
theorem Learned.isLearntId_id {log : LRATLog φ} {A M₀ : Trail} (L : Learned log A M₀) :
    isLearntId φ.length L.id = true := by
  simp only [isLearntId, Learned.id]
  exact decide_eq_true log.next_gt

/-- Activities and variable order after bumping distinct variables `vs` when VSIDS is on. -/
@[expose] def bumpOrderWith (o : Options) (A : Activity) (H : VarOrder) (vs : List ℕ) :
    Activity × VarOrder :=
  if o.vsids then VarOrder.bumpDistinct A H vs else (A, H)

/-- The variables of the entries `M`, mapped in one pass. -/
@[expose] def XTrail.vars (M : XTrail) : List ℕ := M.map fun e => e.lit.1

@[simp] theorem XTrail.vars_eq (M : XTrail) : XTrail.vars M = Trail.vars (XTrail.trail M) := by
  simp [XTrail.vars, XTrail.trail, Trail.vars, Function.comp_def, XEntry.var_entry]

/-- **Unassigning the variables of `M`**, folding over them without listing them. -/
@[expose] def Assign.unassignEntries (A : Assign) (M : XTrail) : Assign :=
  M.foldl (fun A e => A.clear e.lit.1) A

theorem Assign.unassignEntries_eq (A : Assign) (M : XTrail) :
    A.unassignEntries M = A.unassign (Trail.vars (XTrail.trail M)) := by
  simp [Assign.unassignEntries, Assign.unassign, Trail.vars, XTrail.trail, List.foldl_map]

/-- **Saving the phases of the literals of `M`**, folding over them in order. -/
@[expose] def Phases.saveEntries (P : Phases) (M : XTrail) : Phases :=
  M.foldl (fun P e => P.set e.lit.1 e.lit.2) P

theorem Phases.saveEntries_eq (P : Phases) (M : XTrail) :
    P.saveEntries M = P.save (XTrail.trail M) := by
  simp [Phases.saveEntries, Phases.save, XTrail.trail, Trail.lits, List.foldl_map]

/-- Variable order after inserting undone entries `U` with activities `A` when VSIDS is on. -/
@[expose] def reorderedWith (o : Options) (H : VarOrder) (A : Activity) (U : XTrail) : VarOrder :=
  if o.vsids then U.foldl (fun H e => H.insert A e.lit.1) H else H

/-- The variables undone are inserted as `VarOrder.addAll` inserts them. -/
theorem reorderedWith_eq (o : Options) (H : VarOrder) (A : Activity) (U : XTrail) :
    reorderedWith o H A U = if o.vsids then H.addAll A (XTrail.vars U) else H := by
  simp only [reorderedWith, VarOrder.addAll, XTrail.vars, List.foldl_map]

private theorem WExec.Inv.agrees_unassignEntries {S : WExec φ} (hS : S.Inv)
    {U : XTrail} {K : Trail} (hM : S.M = XTrail.trail U ++ K) :
    (S.assign.unassignEntries U).Agrees K := by
  rw [Assign.unassignEntries_eq]
  have hnd : (Trail.vars S.M).Nodup := hS.exec.run.nodup
  rw [hM, vars_append] at hnd
  exact (hM ▸ hS.assign).drop fun _ hv => List.disjoint_of_nodup_append hnd hv

private theorem varOrder_inv_reorderedWith {o : Options} {H : VarOrder} {A : Activity}
    {U : XTrail} {K : Trail} {occ : ℕ → Bool} (hv : o.vsids = true)
    (h : H.Inv A φ.vars (XTrail.trail U ++ K) occ) :
    (reorderedWith o H A U).Inv A φ.vars K occ := by
  simp only [reorderedWith_eq, hv, ↓reduceIte, XTrail.vars_eq]
  obtain ⟨hwf₂, hp₂, hs₂, hm₂⟩ := VarOrder.addAll_spec A H (Trail.vars (XTrail.trail U)) h.pos
  refine ⟨hwf₂ h.wf, hp₂, fun v hv' => hs₂ ▸ h.room v hv', fun v hv' hvK hvo => (hm₂ v).2 ?_⟩
  by_cases hvU : v ∈ Trail.vars (XTrail.trail U)
  · exact .inr ⟨hvU, h.room v hv'⟩
  · exact .inl (h.covers v hv' (by simp [hvU, hvK]) hvo)

/-- Phases after saving those of undone entries `U` when phase saving is on. -/
@[expose] def savedWith (o : Options) (P : Phases) (U : XTrail) : Phases :=
  if o.phaseSaving then P.saveEntries U else P

/-- Phases of `S` after undoing `U`. -/
@[expose] def WExec.saved (S : WExec φ) (U : XTrail) : Phases := savedWith S.opts S.phase U

/-- Reduction state of `S` after learning `L`. -/
@[expose] def WExec.reduced (S : WExec φ) {sp : Split} (L : S.exec.LearnedAt sp) (stored : Bool) :
    Reduction :=
  reducedWith S.opts S.red L.used L.id (L.id + 1) stored

/-- **Assigning the current level** on top of `A`, read from the trail arrays. -/
@[expose] def ATrail.assignLevelAt (T : ATrail) (p : ℕ) (A : Assign) : Assign :=
  T.foldUp (fun A c _ => A.assignKey c) p (T.size - p) A

theorem ATrail.assignLevelAt_eq (T : ATrail) {p : ℕ} (A : Assign) (hp : p < T.size) :
    T.assignLevelAt p A = A.assignTrail (T.level p) := by
  rw [assignLevelAt, foldUp_eq, show T.size - p = (T.size - (p + 1)) + 1 by omega,
    seg_succ_bottom, List.foldr_append]
  simp only [Assign.assignKey_eq, List.foldr_cons, List.foldr_nil, litOfKey_litCode, entry_lit,
    ATrail.level]
  induction T.seg (p + 1) (T.size - (p + 1)) with
  | nil => simp [Assign.assignTrail]
  | cons e M ih =>
    rw [List.foldr_cons, ih, XTrail.trail_cons, List.cons_append, Assign.assignTrail_cons,
      XEntry.lit_entry]

/-- Marks after an analysis, with the variables of the current level cleared. -/
@[expose] def clearedMarks {log : LRATLog φ} (sp : Split)
    (L : Learned log (XTrail.trail sp.above ++ [⟨sp.decision, true⟩]) (XTrail.trail sp.below)) :
    {A : Assign // ∀ v, A.value v = none} :=
  ⟨(L.marks.unassignEntries sp.above).clear sp.decision.1, fun v => by
    rw [Assign.value_clear, Assign.unassignEntries_eq, Assign.value_unassign]
    split
    · rfl
    · split
      · rfl
      · exact L.marks_none v (by
          simp only [Trail.vars, List.map_append, List.mem_append, List.map_cons, List.map_nil,
            List.mem_singleton] at *
          exact fun h => h.elim ‹_› ‹_›)⟩

/-- Marks for the backjump: variables of the learned clause marked in `clearedMarks`. -/
@[expose] def jumpMarks {log : LRATLog φ} (sp : Split)
    (L : Learned log (XTrail.trail sp.above ++ [⟨sp.decision, true⟩]) (XTrail.trail sp.below)) :
    Assign :=
  (clearedMarks sp L).val.markLits L.clause

/-- Whether a variable is marked for the backjump. -/
@[expose] def jumpMarked {log : LRATLog φ} (sp : Split)
    (L : Learned log (XTrail.trail sp.above ++ [⟨sp.decision, true⟩]) (XTrail.trail sp.below)) :
    ℕ → Bool :=
  (jumpMarks sp L).assigned

/-- **The marked variables are those of the learned clause**. -/
theorem jumpMarked_iff {log : LRATLog φ} (sp : Split)
    (L : Learned log (XTrail.trail sp.above ++ [⟨sp.decision, true⟩]) (XTrail.trail sp.below))
    (v : ℕ) : jumpMarked sp L v = true ↔ v ∈ L.clause.map Prod.fst := by
  by_cases hv : v ∈ L.clause.map Prod.fst <;>
    simp [jumpMarked, jumpMarks, Assign.markLits_eq, Assign.assigned_eq_isSome, Assign.value_mark,
      hv, (clearedMarks sp L).property v]

theorem jumpMarked_of_mem {log : LRATLog φ} (sp : Split)
    (L : Learned log (XTrail.trail sp.above ++ [⟨sp.decision, true⟩]) (XTrail.trail sp.below)) :
    ∀ v ∈ L.clause.map Prod.fst, jumpMarked sp L v = true := fun v hv =>
  (jumpMarked_iff sp L v).2 hv

/-- **The level kept by the backjump has a variable of the learned clause**. -/
theorem ExecL.jump_kept_learned {S : ExecL φ} (sp : Split) (L : S.LearnedAt sp) :
    (∀ x ∈ (S.jump sp (jumpMarked sp L)).2, x.entry.decision = false) ∨
      ∃ N d M₀, (S.jump sp (jumpMarked sp L)).2 = N ++ .decision d :: M₀ ∧
        (∀ x ∈ N, x.entry.decision = false) ∧
        (d.1 ∈ L.clause.map Prod.fst ∨ ∃ x ∈ N, x.entry.lit.1 ∈ L.clause.map Prod.fst) := by
  refine (ExecL.jump_kept sp).imp id fun ⟨N, d, M₀, h, hN, hm⟩ => ⟨N, d, M₀, h, hN, ?_⟩
  simpa only [jumpMarked_iff] using hm

/-- Marks after the backjump: variables of `C` cleared again, leaving an empty assignment. -/
@[expose] def afterJumpMarks (C : Clause ℕ) (A : Assign)
    (hA : ∀ v, v ∉ C.map Prod.fst → A.value v = none) : {A : Assign // ∀ v, A.value v = none} :=
  ⟨A.unassignLits C, Assign.unassignLits_eq A C ▸ Assign.value_unassign_eq_none hA⟩

/-- State with its conflict scratch arrays replaced by empty arrays for in-place reuse. -/
@[expose] def WExec.dropScratch (S : WExec φ) : WExec φ :=
  { S with marks := WExec.cleanEmpty, seenMarks := WExec.cleanEmpty, memoMarks := WExec.cleanEmpty }

/-! ### The backjump on the arrays of the trail -/

/-- Marks for the backjump read directly from the trail arrays. -/
@[expose] def jumpMarksFrom (T : ATrail) (p : ℕ) (m₀ : Assign) (C : Clause ℕ) : Assign :=
  ((T.foldDown (fun A c _ => A.clear (c / 2)) (p + 1) (T.size - (p + 1)) m₀).clear
    (T.lits.getD p 0 / 2)).markLits C

private theorem jumpMarksFrom_eq {log : LRATLog φ} (T : ATrail) (p : ℕ)
    (L : Learned log (XTrail.trail (T.splitAt p).above ++ [⟨(T.splitAt p).decision, true⟩])
      (XTrail.trail (T.splitAt p).below)) :
    jumpMarksFrom T p L.marks L.clause = jumpMarks (T.splitAt p) L := by
  simp only [jumpMarksFrom, jumpMarks, clearedMarks, ATrail.foldDown_eq, Assign.unassignEntries,
    litCode_div_two]
  rfl

/-- What undoing the entries of a backjump leaves (`ATrail.undoGo`). -/
structure Undone where
  /-- Assignment with undone variables cleared. -/
  assign : Assign
  /-- Variable order with undone variables reinserted. -/
  order : VarOrder
  /-- Phases with undone literal polarities saved. -/
  phase : Phases
  /-- Count of decision entries undone. -/
  decisions : ℕ

/-- **Undoing the `k` entries from position `lo` up**, newest first, in one pass. -/
@[expose] def ATrail.undoGo (T : ATrail) (o : Options) (act : Activity) (lo : ℕ) :
    ℕ → Assign → VarOrder → Phases → ℕ → Undone
  | 0, A, H, P, n => ⟨A, H, P, n⟩
  | k + 1, A, H, P, n =>
    let c := T.lits.getD (lo + k) 0
    T.undoGo o act lo k (A.clear (c / 2)) (if o.vsids then H.insert act (c / 2) else H)
      (if o.phaseSaving then P.set (c / 2) (c % 2 == 1) else P)
      (if T.rsns.getD (lo + k) 0 == 0 then n + 1 else n)

theorem ATrail.undoGo_assign (T : ATrail) (o : Options) (act : Activity) (lo : ℕ) :
    ∀ (k : ℕ) (A : Assign) (H : VarOrder) (P : Phases) (n : ℕ),
      (T.undoGo o act lo k A H P n).assign = A.unassignEntries (T.seg lo k)
  | 0, _, _, _, _ => rfl
  | k + 1, A, H, P, n => by
    rw [undoGo, ATrail.undoGo_assign T o act lo k, seg_succ, Assign.unassignEntries,
      Assign.unassignEntries, List.foldl_cons, entry_lit]
    rfl

theorem ATrail.undoGo_order (T : ATrail) (o : Options) (act : Activity) (lo : ℕ) :
    ∀ (k : ℕ) (A : Assign) (H : VarOrder) (P : Phases) (n : ℕ),
      (T.undoGo o act lo k A H P n).order = reorderedWith o H act (T.seg lo k)
  | 0, _, _, _, _ => by cases hv : o.vsids <;> simp [reorderedWith, hv, undoGo]
  | k + 1, A, H, P, n => by
    rw [undoGo, ATrail.undoGo_order T o act lo k, seg_succ]
    cases hv : o.vsids <;> simp [reorderedWith, hv, entry_lit, ATrail.lit, litOfKey]

theorem ATrail.undoGo_phase (T : ATrail) (o : Options) (act : Activity) (lo : ℕ) :
    ∀ (k : ℕ) (A : Assign) (H : VarOrder) (P : Phases) (n : ℕ),
      (T.undoGo o act lo k A H P n).phase = savedWith o P (T.seg lo k)
  | 0, _, _, _, _ => by
      cases hp : o.phaseSaving <;> simp [savedWith, Phases.saveEntries, hp, undoGo]
  | k + 1, A, H, P, n => by
    rw [undoGo, ATrail.undoGo_phase T o act lo k, seg_succ]
    cases hp : o.phaseSaving <;>
      simp [savedWith, Phases.saveEntries, hp, entry_lit, ATrail.lit, litOfKey]

theorem ATrail.undoGo_decisions (T : ATrail) (o : Options) (act : Activity) (lo : ℕ) :
    ∀ (k : ℕ) (A : Assign) (H : VarOrder) (P : Phases) (n : ℕ),
      (T.undoGo o act lo k A H P n).decisions = n + (T.seg lo k).countP XEntry.isDecision
  | 0, _, _, _, _ => rfl
  | k + 1, A, H, P, n => by
    rw [undoGo, ATrail.undoGo_decisions T o act lo k, seg_succ, List.countP_cons, isDecision_entry]
    split <;> simp_all
    omega

/-- **The variable of the newest marked entry** below position `i`, or `0` if none. -/
@[expose] def ATrail.topMarked (T : ATrail) (marked : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if marked (T.lits.getD i 0 / 2) then T.lits.getD i 0 / 2 else T.topMarked marked i

/-- **The clause `C` with its literal on variable `w` second**, if one occurs after the first. -/
@[expose] def secondOn (w : ℕ) : Clause ℕ → Clause ℕ
  | l :: rest =>
    match rest.find? (fun y => y.1 == w) with
    | some y => l :: y :: rest.erase y
    | none => l :: rest
  | [] => []

/-- Moving a literal second permutes the clause. -/
theorem perm_secondOn (w : ℕ) : ∀ C : Clause ℕ, (secondOn w C).Perm C
  | [] => List.Perm.refl _
  | l :: rest => by
    rw [secondOn]
    split
    · exact ((List.perm_cons_erase (List.mem_of_find?_eq_some ‹_›)).symm).cons l
    · exact List.Perm.refl _

/-- **What `ATrail.topMarked` finds**: newest marked variable below `i`, or `0`. -/
theorem ATrail.topMarked_eq (T : ATrail) (marked : ℕ → Bool) : ∀ i,
    T.topMarked marked i = (((T.seg 0 i).find? fun e => marked e.lit.1).map (·.lit.1)).getD 0
  | 0 => rfl
  | i + 1 => by
    have h : (T.entry i).lit.1 = T.lits.getD i 0 / 2 := congrArg Prod.fst (entry_lit T i)
    simp only [topMarked, seg_succ, List.find?_cons, Nat.zero_add, h,
      ATrail.topMarked_eq T marked i]
    cases marked (T.lits.getD i 0 / 2) <;> simp [h]

/-- If a literal after the first is on variable `w`, `secondOn` places a `w`-literal second. -/
theorem secondOn_var {w : ℕ} {l : Literal ℕ} {rest : Clause ℕ} (h : ∃ y ∈ rest, y.1 = w) :
    ∃ y rest', secondOn w (l :: rest) = l :: y :: rest' ∧ y.1 = w := by
  rw [secondOn]
  split
  · rename_i y hy
    exact ⟨y, _, rfl, by simpa using List.find?_some hy⟩
  · obtain ⟨y, hy, hyw⟩ := h
    exact absurd (List.find?_eq_none.1 ‹_› y hy) (by simp [hyw])

/-- Moving a literal second keeps the first literal. -/
theorem secondOn_cons (w : ℕ) (l : Literal ℕ) (rest : Clause ℕ) :
    ∃ rest', secondOn w (l :: rest) = l :: rest' := by
  rw [secondOn]
  split <;> exact ⟨_, rfl⟩

private theorem queue_inv_singleton {M M₀ : Trail} {Q : List (Literal ℕ)} {l : Literal ℕ} {b : Bool}
    (hM : M = ⟨l, b⟩ :: M₀) (hq : Q = [l]) (hundef : l.1 ∉ Trail.vars M₀) :
    Q.Nodup ∧ (∀ x ∈ Q, x ∈ Trail.lits M) ∧
      (∀ x ∈ Q, ∀ N d M', M = N ++ ⟨d, true⟩ :: M' → x ∉ Trail.lits M') := by
  subst hq hM
  have hl : l ∉ Trail.lits M₀ := fun h => hundef (Trail.mem_vars_of_mem_lits h)
  refine ⟨List.nodup_singleton _, fun x hx => List.mem_singleton.1 hx ▸ List.mem_cons_self,
    fun x hx N d M' hN => List.mem_singleton.1 hx ▸ ?_⟩
  cases N with
  | nil => exact (List.cons.inj hN).2 ▸ hl
  | cons _ N => exact fun h => hl ((List.cons.inj hN).2 ▸ lits_below h)

private theorem varOrder_inv_afterConflict {S : WExec φ} (hS : S.Inv) {U : XTrail} {K : Trail}
    {C : Clause ℕ} {seen : List ℕ} {l : Literal ℕ} (hMUK : S.M = XTrail.trail U ++ K)
    (hseen : seen.Nodup) (hfalse : ∀ y ∈ C, y ≠ l → y.negate ∈ Trail.lits K)
    (hv : S.opts.vsids = true) :
    (reorderedWith S.opts (bumpOrderWith S.opts S.act S.order seen).2
      (bumpOrderWith S.opts S.act S.order seen).1 U).Inv
      (bumpOrderWith S.opts S.act S.order seen).1 φ.vars (⟨l, false⟩ :: K)
      (S.occurs.mark (C.map Prod.fst)).assigned := by
  have hk := VarOrder.bump_spec seen 19 (hS.order hv).wf (hS.order hv).pos
  have hb : (bumpOrderWith S.opts S.act S.order seen).2.Inv
      (bumpOrderWith S.opts S.act S.order seen).1 φ.vars S.M S.occurs.assigned := by
    simp only [bumpOrderWith, hv, ↓reduceIte, VarOrder.bumpDistinct_eq _ _ hseen]
    exact ⟨hk.wf, hk.pos, fun v hv' => hk.size ▸ (hS.order hv).room v hv',
      fun v hv' hvM hvo => (hk.mem v).2 ((hS.order hv).covers v hv' hvM hvo)⟩
  have hr := varOrder_inv_reorderedWith hv (hMUK ▸ hb)
  refine ⟨hr.wf, hr.pos, hr.room, fun v hv' hvM hvo => hr.covers v hv'
    (fun h => hvM (List.mem_cons_of_mem _ h)) (((Assign.assigned_mark ..).1 hvo).resolve_left
      fun hc => let ⟨y, hy, hy'⟩ := List.mem_map.1 hc
        hvM (hy' ▸ if hyl : y = l then hyl ▸ List.mem_cons_self
          else List.mem_cons_of_mem _
            (Trail.mem_vars_of_mem_lits (l := Std.Internal.Sat.Literal.negate y)
              (hfalse y hy hyl))))⟩

private theorem store_addClause_secondOn {F : List (ℕ × Clause ℕ)} {K : Trail} {S : WatchStore}
    {C : Clause ℕ} {id w : ℕ} {l : Literal ℕ}
    (hstore : S.Inv F (⟨l, false⟩ :: K) [l]) (hnodup : (Trail.vars (⟨l, false⟩ :: K)).Nodup)
    (hndC : C.Nodup) (hhead : C.head? = some l) (hlen : 2 ≤ C.length) :
    (S.addClause id (secondOn w C)).Inv ((id, C) :: F) (⟨l, false⟩ :: K) [l] := by
  have hperm := perm_secondOn w C
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hhead
  obtain ⟨rest, hrest⟩ := secondOn_cons w l tail
  have hlen_eq : (l :: rest).length = (l :: tail).length := hrest ▸ hperm.length_eq
  match rest, hrest, hlen_eq, hlen with
  | [], _, heq, hlen =>
    simp only [List.length_cons, List.length_nil] at heq hlen
    omega
  | y :: rest', hrest, _, _ =>
    rw [hrest]
    exact hstore.addClause ((hrest ▸ hperm).nodup_iff.2 hndC) (fun _ => (hrest ▸ hperm).mem_iff)
      fun h => Trail.negate_not_mem hnodup List.mem_cons_self h.1

/-- **Backjump and Learn with watches**, at the newest decision `p` of the trail. -/
@[expose] def WExec.afterConflict : (S : WExec φ) → (p : ℕ) →
    S.exec.LearnedAt (S.exec.tr.splitAt p) → ℕ → WExec φ
  | ⟨exec, assign, occurs, store, _, short, act, order, phase, red, level, simpAssigns,
      opts, stats, vpos, wbuf, _, _, memoMarks⟩, p, L, k₀ =>
    let T := exec.tr
    let m₀ := L.marks
    let seenMarks := L.seenMarks
    let C := L.clause
    let L' : exec.LearnedAt (T.splitAt p) :=
      { L with
        marks := Assign.empty
        marks_none := fun v _ => by simp [Assign.empty, Assign.value]
        seenMarks := WExec.cleanEmpty }
    let marks := jumpMarksFrom T p m₀ C
    have hmarks : ∀ v, v ∉ C.map Prod.fst → marks.value v = none := fun v hv => by
      rw [show marks = jumpMarks (T.splitAt p) L from jumpMarksFrom_eq T p L, jumpMarks,
        Assign.markLits_eq, Assign.value_mark, ite_eq_right_iff.2 fun h => absurd h hv]
      exact (clearedMarks (T.splitAt p) L).property v
    let q := T.cutPos marks.assigned p
    let pr := bumpOrderWith opts act order L'.seen
    let u := T.undoGo opts pr.1 q (T.size - q) assign pr.2 phase 0
    let (store, short, stored) :=
      if 2 ≤ C.length then
        (store.addClause L'.id (secondOn (T.topMarked marks.assigned p) C), short, true)
      else (store, (L'.id, C) :: short, false)
    ⟨exec.afterConflictAt L' q, u.assign.assign L'.lit, occurs.markLits C, store, q, short,
      pr.1, u.order, u.phase, reducedWith opts red L'.used L'.id (L'.id + 1) stored,
      level - u.decisions, simpAssigns, opts, stats.learn k₀ C.length,
      vpos.setIfInBounds L'.lit.1 q, wbuf, afterJumpMarks C marks hmarks, seenMarks, memoMarks⟩

theorem WExec.afterConflict_spec {S : WExec φ} (hS : S.Inv) {e : ℕ × Clause ℕ}
    (he : e ∈ S.exec.db) (hconf : Trail.Falsifies S.M e.2) {p : ℕ} (hp : S.exec.tr.IsNewest p)
    (L : S.exec.LearnedAt (S.exec.tr.splitAt p)) (k₀ : ℕ) :
    (S.afterConflict p L k₀).Inv ∧ (S.afterConflict p L k₀).measure < S.measure := by
  rcases S with ⟨exec, assign, occurs, store, qhead, short, act, order, phase, red, level,
    simpAssigns, opts, stats, vpos, wbuf, marks, seenMarks, memoMarks⟩
  have hsp : XTrail.split exec.toL.trail = some (exec.tr.splitAt p) := hp.split
  have hspec :=
    Exec.afterConflict_spec hS.exec he hconf hp L (jumpMarked_of_mem (exec.tr.splitAt p) L)
  obtain ⟨hUK, ⟨J, d', hJ⟩, hfalseK, hundefK⟩ :=
    ExecL.jump_spec hsp L (jumpMarked_of_mem (exec.tr.splitAt p) L)
  rw [Exec.jump_eq _ hp] at hUK hJ hfalseK hundefK
  have hq := Exec.cutPos_le hp (jumpMarked (exec.tr.splitAt p) L)
  set q := exec.tr.cutPos (jumpMarked (exec.tr.splitAt p) L) p
  set U := exec.tr.seg q (exec.tr.size - q)
  set K := exec.tr.seg 0 q
  set E := exec.afterConflictAt L q
  have hsplit : XTrail.trail exec.trail = XTrail.trail J ++ ⟨d', true⟩ :: XTrail.trail K := by
    simpa [Exec.toL_trail, XTrail.trail_append, XTrail.trail_cons] using
      congrArg XTrail.trail (hUK.trans (congrArg (· ++ K) hJ))
  have hMUK : XTrail.trail exec.trail = XTrail.trail U ++ XTrail.trail K :=
    (congrArg XTrail.trail hUK).trans (XTrail.trail_append U K)
  have hM' : XTrail.trail E.trail = ⟨L.lit, false⟩ :: XTrail.trail K :=
    congrArg (fun x => XTrail.trail x.trail) (Exec.toL_afterConflictAt _ L hq)
  have hnodup' : (Trail.vars (⟨L.lit, false⟩ :: XTrail.trail K)).Nodup := hM' ▸ hspec.1.run.nodup
  have hbelow {x} (hx : Processed (⟨L.lit, false⟩ :: XTrail.trail K) [L.lit] x) :
      x ∈ Trail.lits (XTrail.trail K) := (List.mem_cons.1 hx.1).resolve_left (by simpa using hx.2)
  have hstore := hS.store.weaken
    (fun x hx => ⟨show x ∈ Trail.lits (XTrail.trail exec.trail) from
        hsplit ▸ lits_below (hbelow hx),
      fun hq => hS.queue_above x hq _ _ _ hsplit (hbelow hx)⟩)
    fun _ _ _ h₁ h₂ hs => hs.backjump hsplit (hbelow h₁) (hbelow h₂) _
  have hEq : E.tr.queueFrom q = [L.lit] := by
    have h0 := (exec.tr.shrink q).queueFrom_push_end (.implied L.lit L.id)
    rwa [ATrail.size_shrink, Nat.min_eq_left hq] at h0
  obtain ⟨hqnd, hqtr, hqab⟩ := queue_inv_singleton hM' hEq hundefK
  simp only [WExec.afterConflict, congrArg Assign.assigned (jumpMarksFrom_eq exec.tr p L),
    ATrail.undoGo_assign, ATrail.undoGo_order, Assign.markLits_eq]
  refine ⟨⟨hspec.1, ?_, fun e' he' => ?_, fun e' he' hl => ?_, hqnd, hqtr, hqab,
    fun hv => show VarOrder.Inv _ _ _ (XTrail.trail E.trail) _ from
      hM'.symm ▸ varOrder_inv_afterConflict hS hMUK L.seen_nodup hfalseK hv,
    show Assign.Agrees _ (XTrail.trail E.trail) from
      hM'.symm ▸ (hS.agrees_unassignEntries hMUK).cons (List.nodup_cons.1 hnodup').1 false,
    fun v => by simp [Assign.assigned_mark, hS.occurs v, Exec.afterConflictAt, Exec.clauses,
      CNF.vars]⟩, ?_⟩
  · change WatchStore.Inv E.db (XTrail.trail E.trail) (E.tr.queueFrom q) _
    rw [hM', hEq]
    split
    · exact store_addClause_secondOn hstore hnodup' L.nodup L.head ‹_›
    · exact hstore.consShort (L.id, L.clause)
        (Nat.lt_of_not_ge (by rwa [List.dedup_eq_self.2 L.nodup]))
  · split at he'
    · exact List.mem_cons_of_mem _ (hS.short_mem e' he')
    · exact (List.mem_cons.1 he').elim (fun h => show e' ∈ E.db from h ▸ List.mem_cons_self)
        fun h => List.mem_cons_of_mem _ (hS.short_mem e' h)
  · split
    · exact (List.mem_cons.1 he').elim
        (fun h => absurd (List.dedup_eq_self.2 L.nodup ▸ (h ▸ hl)) (Nat.not_lt.2 ‹_›))
        (hS.short_covers e' · hl)
    · exact (List.mem_cons.1 he').elim (· ▸ List.mem_cons_self)
        fun h => List.mem_cons_of_mem _ (hS.short_covers e' h hl)
  · have hmul := Nat.mul_le_mul_right (nvars φ + 2)
      (show rank φ.vars E.state < rank φ.vars exec.state from hspec.2)
    rw [Nat.add_one_mul] at hmul
    change rank φ.vars E.state * (nvars φ + 2) + (E.tr.queueFrom q).length <
      rank φ.vars exec.state * (nvars φ + 2) + (exec.tr.queueFrom qhead).length
    rw [hEq, List.length_singleton]
    omega

/-- **The count of learned clauses at insertion**. -/
theorem WExec.afterConflict_learnts (S : WExec φ) (p : ℕ)
    (L : S.exec.LearnedAt (S.exec.tr.splitAt p)) (k₀ : ℕ)
    (hred : S.opts.reduce = true) (hk : 2 ≤ (dedupLits L.clause).length) :
    (S.afterConflict p L k₀).red.learnts =
      if isLearntId φ.length L.id then S.red.learnts + 1 else S.red.learnts := by
  cases S
  dsimp only at hred
  simp only [WExec.afterConflict, ite_eq_left (L.dedupLits_clause ▸ hk), L.isLearntId_id,
    reducedWith, hred, ite_true, Reduction.learn]
  split <;> rfl

/-- A conflict counts one. -/
theorem WExec.afterConflict_conflicts (S : WExec φ) (p : ℕ)
    (L : S.exec.LearnedAt (S.exec.tr.splitAt p)) (k₀ : ℕ) :
    (S.afterConflict p L k₀).stats.conflicts = S.stats.conflicts + 1 := by
  cases S
  rfl

/-- Adding a literal over an unassigned variable to the trail and the empty queue. -/
theorem WExec.Inv.push {S S' : WExec φ} (hS : S.Inv) (hq : S.queue = []) {l : Literal ℕ}
    {b : Bool} (hexec : S'.exec.Inv) (hM : S'.M = ⟨l, b⟩ :: S.M) (hq' : S'.queue = [l])
    (hdb : S'.exec.db = S.exec.db) (hstore : S'.store = S.store) (hshort : S'.short = S.short)
    (hundef : l.1 ∉ Trail.vars S.M) (horder : S'.opts.vsids = true → S'.OrderInv)
    (hassign : S'.assign = S.assign.assign l) (hocc : S'.occurs = S.occurs) : S'.Inv :=
  let hproc : ∀ x, Processed S'.M S'.queue x → Processed S.M S.queue x := fun _ ⟨hx, hxq⟩ =>
    ⟨(List.mem_cons.1 (show _ ∈ Trail.lits (⟨l, b⟩ :: S.M) from hM ▸ hx)).resolve_left
      (by simpa [hq'] using hxq), by simp [hq]⟩
  let ⟨hqnd, hqtr, hqab⟩ := queue_inv_singleton hM hq' hundef
  ⟨hexec, hstore ▸ hdb ▸ hS.store.weaken hproc fun _ _ _ _ _ hs => hM ▸ hs.cons _,
    hshort ▸ hdb ▸ hS.short_mem, hshort ▸ hdb ▸ hS.short_covers, hqnd, hqtr, hqab,
    horder, hassign ▸ hM ▸ hS.assign.cons hundef b,
    fun v => by simpa only [hocc, Exec.clauses, hdb] using hS.occurs v⟩

/-- The measure falls when the rank falls and one literal is queued on an empty queue. -/
theorem WExec.measure_push_lt {S S' : WExec φ} (hq : S.queue = []) (hq' : S'.queue.length = 1)
    (hrank : rank φ.vars S'.exec.state < rank φ.vars S.exec.state) : S'.measure < S.measure := by
  have hmul := Nat.mul_le_mul_right (nvars φ + 2) hrank
  rw [Nat.add_one_mul] at hmul
  simp only [WExec.measure, hq, hq', List.length_nil]
  omega

/-- **UnitPropagate from a short clause**, at an empty queue. -/
@[expose] def WExec.propagateShort (S : WExec φ) (e : ℕ × Clause ℕ) (l : Literal ℕ) : WExec φ :=
  let q := S.exec.tr.size
  { S with
    exec := S.exec.propagate e l, assign := S.assign.assign l, qhead := q
    vpos := S.vpos.setIfInBounds l.1 q }

theorem WExec.M_propagateShort (S : WExec φ) (e : ℕ × Clause ℕ) (l : Literal ℕ) :
    (S.propagateShort e l).M = ⟨l, false⟩ :: S.M := by
  simp only [WExec.M, WExec.propagateShort, Exec.trail_propagate, XTrail.trail_cons,
    XEntry.entry_implied]

/-- The polarity of a decision on `x`: its saved phase, or `false` without phase saving. -/
@[expose] def WExec.polarity (S : WExec φ) (x : ℕ) : Bool := S.opts.phaseSaving && S.phase.get x

/-- `pickVar` with the variable order `ord` given apart from the state for in-place popping. -/
@[expose] def WExec.pickVarIn (S : WExec φ) (ord : VarOrder) : VarOrder.Popped :=
  if S.opts.vsids then VarOrder.pop S.act S.assign S.occurs.assigned (ord.heap.size + 1) ord
  else ⟨(Activity.init 0).pick S.assign S.exec.clauses.vars, ord⟩

/-- **The decision variable**, and the variable order after choosing it. -/
@[expose] def WExec.pickVar (S : WExec φ) : VarOrder.Popped := S.pickVarIn S.order

/-- **Decide** the variable `x`, at an empty queue, with the variable order `H`. -/
@[expose] def WExec.decide (S : WExec φ) (x : ℕ) (H : VarOrder) : WExec φ :=
  let q := S.exec.tr.size
  let pol := S.polarity x
  { S with
    exec := S.exec.decide x pol, assign := S.assign.assign (x, pol)
    qhead := q, order := H, level := S.level + 1
    stats := S.stats.decision, vpos := S.vpos.setIfInBounds x q }

theorem WExec.M_decide (S : WExec φ) (x : ℕ) (H : VarOrder) :
    (S.decide x H).M = ⟨(x, S.polarity x), true⟩ :: S.M := by
  simp only [WExec.M, WExec.decide, Exec.trail_decide, XTrail.trail_cons, XEntry.entry_decision]

/-- The variables of the database are variables of `φ`. -/
theorem Exec.Inv.mem_vars_of_clauses {S : Exec φ} (hS : S.Inv) {x : ℕ}
    (hx : x ∈ S.clauses.vars) : x ∈ φ.vars :=
  let ⟨c, hc, b, hb⟩ := CNF.mem_vars.1 hx
  hS.run.db_vars c hc (x, b) hb

/-- **The decision variable** is an unassigned variable of the database. -/
theorem WExec.Inv.pickVar_some {S : WExec φ} (hS : S.Inv) {x : ℕ} {H : VarOrder}
    (h : S.pickVar = ⟨some x, H⟩) :
    x ∈ S.exec.clauses.vars ∧ x ∉ Trail.vars S.M := by
  unfold WExec.pickVar WExec.pickVarIn at h
  split at h
  · rename_i hv
    obtain ⟨-, -, -, hpop, -⟩ := VarOrder.pop_spec (V := φ.vars) hS.assign
      (S.order.heap.size + 1) S.order (hS.order hv).wf (hS.order hv).pos (hS.order hv).covers
    exact let ⟨hxM, hxo, _⟩ := hpop x (by rw [h])
      ⟨(hS.occurs x).1 hxo, hxM⟩
  · exact Activity.pick_some hS.assign (congrArg VarOrder.Popped.var h)

/-- Without a decision variable, every variable of the database is assigned. -/
theorem WExec.Inv.pickVar_none {S : WExec φ} (hS : S.Inv) {H : VarOrder}
    (h : S.pickVar = ⟨none, H⟩) :
    ∀ x ∈ S.exec.clauses.vars, x ∈ Trail.vars S.M := by
  unfold WExec.pickVar WExec.pickVarIn at h
  split at h
  · rename_i hv
    obtain ⟨-, -, -, -, hcov⟩ := VarOrder.pop_spec (V := φ.vars) hS.assign
      (S.order.heap.size + 1) S.order (hS.order hv).wf (hS.order hv).pos (hS.order hv).covers
    have h0 := VarOrder.pop_none S.act S.assign S.occurs.assigned _ S.order
      (Nat.lt_succ_self _) (by rw [h])
    simp only [h] at hcov h0
    intro x hx
    by_contra hxM
    exact absurd (Array.size_pos_of_mem
      (hcov x (hS.exec.mem_vars_of_clauses hx) hxM ((hS.occurs x).2 hx) (by simp))) (by omega)
  · exact Activity.pick_none hS.assign (congrArg VarOrder.Popped.var h)

/-- **With VSIDS, the decision variable has the greatest activity** among unassigned database
variables. -/
theorem WExec.Inv.pickVar_max {S : WExec φ} (hS : S.Inv) (hv : S.opts.vsids = true) {x : ℕ}
    {H : VarOrder} (h : S.pickVar = ⟨some x, H⟩) :
    ∀ y ∈ S.exec.clauses.vars, y ∉ Trail.vars S.M → S.act.get y ≤ S.act.get x := by
  unfold WExec.pickVar WExec.pickVarIn at h
  simp only [hv, ↓reduceIte] at h
  obtain ⟨-, -, -, hpop, -⟩ := VarOrder.pop_spec (V := φ.vars) hS.assign
    (S.order.heap.size + 1) S.order (hS.order hv).wf (hS.order hv).pos (hS.order hv).covers
  exact fun z hz hzM => (hpop x (by rw [h])).2.2 z (hS.exec.mem_vars_of_clauses hz) hzM
    ((hS.occurs z).2 hz)

/-- After deciding the decision variable, the variable order keeps its invariant. -/
theorem WExec.Inv.pickVar_order {S : WExec φ} (hS : S.Inv) {x : ℕ} {H : VarOrder}
    (h : S.pickVar = ⟨some x, H⟩) (hv : (S.decide x H).opts.vsids = true) :
    (S.decide x H).OrderInv := by
  obtain ⟨hwf, hp, hs, -, hcov⟩ := VarOrder.pop_spec (V := φ.vars) hS.assign
    (S.order.heap.size + 1) S.order (hS.order hv).wf (hS.order hv).pos (hS.order hv).covers
  unfold WExec.pickVar WExec.pickVarIn at h
  simp only [show S.opts.vsids = true from hv, ↓reduceIte] at h
  simp only [h] at hwf hp hs hcov
  refine ⟨hwf, hp, fun v hv' => hs ▸ (hS.order hv).room v hv', fun v hv' hvM hvo => ?_⟩
  simp only [WExec.M_decide, Trail.vars, List.map_cons, List.mem_cons, not_or] at hvM
  exact hcov v hv' hvM.2 hvo (by simpa using Ne.symm hvM.1)

/-- **Restart**, at an empty queue: back to the root of the trail in one pass (`ATrail.undoGo`). -/
@[expose] def WExec.restart (S : WExec φ) : WExec φ :=
  let ⟨exec, assign, occurs, store, _, short, act, order, phase, red, _, simpAssigns,
    opts, stats, vpos, wbuf, marks, seenMarks, memoMarks⟩ := S
  let r0 := exec.tr.rootPos
  let u := exec.tr.undoGo opts act r0 (exec.tr.size - r0) assign order phase 0
  let e : Exec φ := ⟨exec.tr.shrink r0, exec.db, exec.log⟩
  ⟨e, u.assign, occurs, store, e.tr.size, short, act, u.order,
    u.phase, red, 0, simpAssigns, opts, { stats with restarts := stats.restarts + 1 },
    vpos, wbuf, marks, seenMarks, memoMarks⟩

theorem WExec.M_restart (S : WExec φ) : S.restart.M = XTrail.trail (XTrail.root S.exec.trail) :=
  congrArg XTrail.trail S.exec.trail_restart

/-- Restart keeps the invariant. -/
theorem WExec.Inv.restart {S : WExec φ} (hS : S.Inv) (hq : S.queue = []) : S.restart.Inv := by
  let r0 := S.exec.tr.rootPos
  let U := S.exec.tr.seg r0 (S.exec.tr.size - r0)
  have hseg : S.exec.trail = U ++ S.restart.exec.trail := by
    change S.exec.tr.seg 0 S.exec.tr.size = U ++ (S.exec.tr.shrink r0).toX
    rw [ATrail.toX_shrink _ S.exec.tr.rootPos_le,
      ← Nat.add_sub_of_le S.exec.tr.rootPos_le, S.exec.tr.seg_add 0 r0, Nat.zero_add]
  have hM : S.M = XTrail.trail U ++ S.restart.M :=
    (congrArg XTrail.trail hseg).trans (XTrail.trail_append _ _)
  have hrq : S.restart.queue = [] := WExec.queue_of_le le_rfl
  exact ⟨Exec.restart_inv hS.exec,
    hS.store.weaken
      (fun _ ⟨hx, _⟩ =>
        ⟨hM.symm ▸ (lits_append ..).symm ▸ List.mem_append_right _ hx, by simp [hq]⟩)
      fun _ _ _ h₁ h₂ hs => (XTrail.root_split S.exec.trail).elim
        (fun h => (show S.restart.M = S.M from (WExec.M_restart S).trans (congrArg _ h)) ▸ hs)
        fun ⟨_, _, hN⟩ => hs.truncate (WExec.M_restart S ▸ hN) h₁.1 h₂.1,
    hS.short_mem, hS.short_covers, hrq ▸ List.nodup_nil, by simp [hrq], by simp [hrq],
    fun hv => by
      simpa only [WExec.OrderInv, WExec.restart, ATrail.undoGo_order] using
        varOrder_inv_reorderedWith hv (hM ▸ hS.order hv),
    by simpa only [WExec.restart, ATrail.undoGo_assign] using hS.agrees_unassignEntries hM,
    hS.occurs⟩

end Cslib.Algorithms.Lean.CDCL
