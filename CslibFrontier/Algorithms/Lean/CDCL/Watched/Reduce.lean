/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.Watched.Core
public import CslibFrontier.Foundations.Data.List.SortBy
import CslibFrontier.Foundations.Data.List.Fold

/-! # Learned-clause reduction and root simplification

Selecting learned clauses to forget (`chooseIds`, `WExec.reduceIds`), rebuilding watches and
variable marks after deletion (`ATrail.positions`, `markDbVars`, `WExec.forgetRebuilt`),
MiniSat-style `reduceDB` (`WExec.reduce`, `WExec.maybeReduce`), and certified root-level clause
deletion (`WExec.simplify`, `WExec.maybeSimplify`).
-/

public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL Cslib.Logic.PL.CNF

variable {φ : CNF ℕ}

/-- **The numbers of `cand` to delete**: learned IDs (`isLearntId n`) not in `locked`,
deduplicated via `1024`-bucket tables. -/
@[expose] def chooseIds (n : ℕ) (locked cand : List ℕ) : List ℕ :=
  let kept := LRATLog.idBuckets locked
  LRATLog.dedupIds <| cand.filter fun i => isLearntId n i && !LRATLog.inBuckets kept i

/-- **The numbers chosen** are the learned ones of `cand` not in `locked`. -/
theorem mem_chooseIds {n : ℕ} {locked cand : List ℕ} {i : ℕ} :
    i ∈ chooseIds n locked cand ↔ i ∈ cand ∧ n < i ∧ i ∉ locked := by
  simp [chooseIds, LRATLog.mem_dedupIds, LRATLog.inBuckets_idBuckets, isLearntId]

/-- Each number is chosen once. -/
theorem nodup_chooseIds (n : ℕ) (locked cand : List ℕ) : (chooseIds n locked cand).Nodup :=
  LRATLog.nodup_dedupIds _

/-- **The learned clauses to forget**, refining MiniSat's `reduceDB` with three size tiers and
size-weighted activity ordering while keeping binary, input, locked, and short clauses. -/
@[expose] def WExec.reduceIds (S : WExec φ) : List ℕ :=
  let act := S.red.act
  let n := φ.length
  let learnts := S.store.codes.foldr (fun a acc =>
    if isLearntId n (clauseId a) then (clauseId a, a.size - 1) :: acc else acc) []
  let tier (k : ℕ) : ℕ := if k ≤ 2 then 2 else if k == 3 then 1 else 0
  let sorted := List.sortBy (fun a b =>
    let ta := tier a.2
    let tb := tier b.2
    if ta == tb then (act.get a.1 >>> 10) * b.2 ≤ (act.get b.1 >>> 10) * a.2 else ta < tb) learnts
  let len := sorted.length
  let thresh := if len == 0 then 0 else act.inc / len
  let chosen := (sorted.take (len / 2)).filter (2 < ·.2) ++
    (sorted.drop (len / 2)).filter fun e => 3 < e.2 && act.get e.1 < thresh
  chooseIds n (S.exec.tr.reasonIds ++ S.short.map Prod.fst) (chosen.map Prod.fst)

/-- The number of learned clauses in the store, those numbered above `n` (`isLearntId`). -/
@[expose] def WatchStore.learntCount (S : WatchStore) (n : ℕ) : ℕ :=
  S.codes.foldl (fun k a => if isLearntId n (clauseId a) then k + 1 else k) 0

/-- Adding a clause of two or more literals increments `learntCount` iff its ID is learned. -/
theorem WatchStore.learntCount_addClause (S : WatchStore) (n id : ℕ) (w₁ w₂ : Literal ℕ)
    (rest : Clause ℕ) :
    (S.addClause id (w₁ :: w₂ :: rest)).learntCount n =
      if isLearntId n id then S.learntCount n + 1 else S.learntCount n := by
  simp only [WatchStore.addClause, WatchStore.learntCount, Array.foldl_push, clauseId_push]

/-- **The positions of variables on the trail**, one past each (`0` if absent), in `n` slots. -/
@[expose] def ATrail.positions (T : ATrail) (n : ℕ) : Array ℕ :=
  go 0 T.size (Array.replicate n 0)
where
  /-- Positions of variables of the `k` entries from `i` up, written into `P`. -/
  go : ℕ → ℕ → Array ℕ → Array ℕ
  | _, 0, P => P
  | i, k + 1, P => go (i + 1) k (P.setIfInBounds (T.lits.getD i 0 / 2) (i + 1))

private theorem ATrail.positions_go_of_ne (T : ATrail) {v : ℕ} : ∀ (i k : ℕ) (P : Array ℕ),
    (∀ j, i ≤ j → j < i + k → (T.lit j).1 ≠ v) → (ATrail.positions.go T i k P).getD v 0 = P.getD v 0
  | _, 0, _, _ => rfl
  | i, k + 1, P, h => by
    rw [ATrail.positions.go,
      ATrail.positions_go_of_ne T (i + 1) k _ fun j _ _ => h j (by omega) (by omega)]
    have hi : T.lits.getD i 0 / 2 ≠ v := h i le_rfl (by omega)
    generalize T.lits.getD i 0 / 2 = u at hi ⊢
    simp [Array.getD_eq_getD_getElem?, hi]

private theorem ATrail.positions_go_eq (T : ATrail) {v j : ℕ} : ∀ (i k : ℕ) (P : Array ℕ),
    i ≤ j → j < i + k → (T.lit j).1 = v → v < P.size →
    (∀ j', i ≤ j' → j' < i + k → (T.lit j').1 = v → j' = j) →
    (ATrail.positions.go T i k P).getD v 0 = j + 1
  | _, 0, _, _, h₂, _, _, _ => absurd h₂ (by omega)
  | i, k + 1, P, h₁, h₂, hj, hv, hu => by
    rw [ATrail.positions.go]
    by_cases hij : i = j
    · subst hij
      rw [ATrail.positions_go_of_ne T (i + 1) k _ fun j' _ _ he =>
        absurd (hu j' (by omega) (by omega) he) (by omega)]
      have hj' : T.lits.getD i 0 / 2 = v := hj
      rw [hj']
      simp [Array.getD_eq_getD_getElem?, hv]
    · exact ATrail.positions_go_eq T (i + 1) k _ (by omega) (by omega) hj (by simpa using hv)
        fun j' _ _ he => hu j' (by omega) (by omega) he

/-- On a duplicate-free trail, variable `(T.lit j).1 < n` gets `j + 1`. -/
theorem ATrail.positions_lit {T : ATrail} {n j : ℕ} (hj : j < T.size)
    (hnd : ∀ i < T.size, (T.lit i).1 = (T.lit j).1 → i = j) (hn : (T.lit j).1 < n) :
    (T.positions n).getD (T.lit j).1 0 = j + 1 :=
  ATrail.positions_go_eq T 0 T.size _ (Nat.zero_le _) (by omega) rfl (by simpa using hn)
    fun j' _ h₂ => hnd j' (by omega)

/-- A variable not on the trail gets `0`. -/
theorem ATrail.positions_of_not_mem {T : ATrail} {n v : ℕ}
    (hv : ∀ j < T.size, (T.lit j).1 ≠ v) : (T.positions n).getD v 0 = 0 := by
  rw [ATrail.positions, ATrail.positions_go_of_ne T 0 T.size _ fun j _ h => hv j (by omega)]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- Marking the variables of `db` in a fresh assignment of `slots` slots. -/
@[expose] def markDbVars (db : List (ℕ × Clause ℕ)) (slots : ℕ) : Assign :=
  db.foldl (fun A e => A.markLits e.2) ⟨Array.replicate slots 0⟩

private theorem assigned_markDbVars (db : List (ℕ × Clause ℕ)) (slots v : ℕ) :
    (markDbVars db slots).assigned v = true ↔ v ∈ CNF.vars (db.map Prod.snd) := by
  suffices ∀ (es : List (ℕ × Clause ℕ)) (A : Assign),
      (es.foldl (fun A e => A.markLits e.2) A).assigned v = true ↔
        v ∈ CNF.vars (es.map Prod.snd) ∨ A.assigned v = true by
    simpa [markDbVars, Assign.assigned_eq_isSome, Assign.value_replicate] using
      this db ⟨Array.replicate slots 0⟩
  intro es
  induction es with
  | nil => simp [CNF.vars]
  | cons e es ih =>
    intro A
    rw [List.foldl_cons, ih, Assign.markLits_eq, Assign.assigned_mark]
    simp only [List.map_cons, CNF.vars, List.flatten_cons, List.map_append, List.mem_append,
      or_assoc, or_left_comm]

/-- **Forgetting clauses**: forget `ids` and rebuild the watch store, short clauses, and variable
occurrence marks. -/
@[expose] def WExec.forgetRebuilt (S : WExec φ) (ids : List ℕ) : WExec φ :=
  let exec := S.exec.forget ids
  { S with
    exec := exec
    occurs := markDbVars exec.db S.occurs.vals.size
    store := WatchStore.build (S.exec.tr.positions S.assign.vals.size) S.assign exec.db
    short := S.short.filter fun e => !ids.contains e.1 }

/-- Forgetting clauses at an empty queue with no false clause preserves `WExec.Inv`,
conflict-freeness, and measure. -/
theorem WExec.Inv.forgetRebuilt {S : WExec φ} (hS : S.Inv) (hq : S.queue = [])
    (hnoconf : ∀ c ∈ S.exec.clauses, ¬ Trail.Falsifies S.M c) {ids : List ℕ}
    (hexec : (S.exec.forget ids).Inv) :
    (S.forgetRebuilt ids).Inv ∧
      (∀ c ∈ (S.forgetRebuilt ids).exec.clauses, ¬ Trail.Falsifies (S.forgetRebuilt ids).M c) ∧
      (S.forgetRebuilt ids).measure = S.measure := by
  have hsub : ∀ c ∈ (S.forgetRebuilt ids).exec.clauses, c ∈ S.exec.clauses := fun c hc =>
    let ⟨e, he, h⟩ := List.mem_map.1 hc
    List.mem_map.2 ⟨e, (Exec.mem_forget_db.1 he).1, h⟩
  refine ⟨⟨hexec, ?_,
    fun e he => let ⟨he, hid⟩ := List.mem_filter.1 he
      Exec.mem_forget_db.2 ⟨hS.short_mem e he, by simpa using hid⟩,
    fun e he hlen => let ⟨he', hid⟩ := Exec.mem_forget_db.1 he
      List.mem_filter.2 ⟨hS.short_covers e he' hlen, by simpa using hid⟩,
    hS.queue_nodup, hS.queue_trail, hS.queue_above,
    fun hv => (hS.order hv).restrict rfl rfl rfl fun v hv' => (hS.occurs v).2 (by
      obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.1 ((assigned_markDbVars _ _ v).1 hv')
      exact CNF.mem_vars.2 ⟨c, hsub c hc, b, hb⟩),
    hS.assign, fun v => assigned_markDbVars _ _ v⟩, fun c hc => hnoconf c (hsub c hc), rfl⟩
  exact hq.symm ▸ WatchStore.build_inv _ hS.assign _ fun e he _ =>
    hnoconf e.2 (List.mem_map.2 ⟨e, (Exec.mem_forget_db.1 he).1, rfl⟩)

private theorem WExec.Inv.maybe_spec {S : WExec φ} (hS : S.Inv) (hq : S.queue = [])
    (hnoconf : ∀ c ∈ S.exec.clauses, ¬ Trail.Falsifies S.M c) {c : Bool} {f : WExec φ → WExec φ}
    (hf : (f S).Inv ∧ (∀ cl ∈ (f S).exec.clauses, ¬ Trail.Falsifies (f S).M cl) ∧
      (f S).measure = S.measure) (hfq : (f S).queue = []) :
    (if c then f S else S).Inv ∧ (if c then f S else S).queue = [] ∧
      (∀ cl ∈ (if c then f S else S).exec.clauses,
        ¬ Trail.Falsifies (if c then f S else S).M cl) ∧
      (if c then f S else S).measure = S.measure :=
  match c with
  | false => ⟨hS, hq, hnoconf, rfl⟩
  | true => ⟨hf.1, hfq, hf.2.1, hf.2.2⟩

/-- Forgetting learned clauses `ids` and rebuilding the watch store on the current trail. -/
@[expose] def WExec.forgetChosen (S : WExec φ) (ids : List ℕ) : WExec φ :=
  let T := S.forgetRebuilt ids
  { T with
    red := { S.red with learnts := T.store.learntCount φ.length }
    stats := { S.stats with removed := S.stats.removed + ids.length } }

/-- **Reducing the learned clauses**, at an empty queue. -/
@[expose] def WExec.reduce (S : WExec φ) : WExec φ :=
  let ids := S.reduceIds
  if ids.isEmpty then S else S.forgetChosen ids

theorem WExec.mem_reduceIds {S : WExec φ} {i : ℕ} (h : i ∈ S.reduceIds) :
    φ.length < i ∧ i ∉ XTrail.reasonIds S.exec.trail ∧ ∀ e ∈ S.short, e.1 ≠ i := by
  obtain ⟨-, hlt, hnot⟩ := mem_chooseIds.1 h
  rw [ATrail.reasonIds_eq] at hnot
  simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at hnot
  exact ⟨hlt, hnot.1, fun e he => hnot.2 e he⟩

/-- Reducing at an empty queue with no false clause keeps the invariant and the measure. -/
theorem WExec.Inv.reduce {S : WExec φ} (hS : S.Inv) (hq : S.queue = [])
    (hnoconf : ∀ c ∈ S.exec.clauses, ¬ Trail.Falsifies S.M c) :
    S.reduce.Inv ∧ (∀ c ∈ S.reduce.exec.clauses, ¬ Trail.Falsifies S.reduce.M c) ∧
      S.reduce.measure = S.measure := by
  simp only [WExec.reduce]
  split
  · exact ⟨hS, hnoconf, rfl⟩
  · have ⟨h₁, h₂, h₃⟩ := hS.forgetRebuilt hq hnoconf (Exec.forget_inv hS.exec (fun e _ he hi =>
      absurd (le_length_of_mem_lratDB he) (Nat.not_le.2 (WExec.mem_reduceIds hi).1))
      fun _ hr hi => (WExec.mem_reduceIds hi).2.1 hr)
    exact ⟨h₁.withBookkeeping _ _ _, h₂, h₃⟩

/-- **Reducing the learned clauses, when due** (MiniSat's `reduceDB` trigger). -/
@[expose] def WExec.maybeReduce (S : WExec φ) : WExec φ :=
  if S.opts.reduce && S.red.max ≤ 1000 * S.red.learnts &&
      S.red.max + 1000 * S.exec.tr.size ≤ 1000 * S.red.learnts then S.reduce
  else S

theorem WExec.Inv.maybeReduce {S : WExec φ} (hS : S.Inv) (hq : S.queue = [])
    (hnoconf : ∀ c ∈ S.exec.clauses, ¬ Trail.Falsifies S.M c) :
    S.maybeReduce.Inv ∧ S.maybeReduce.queue = [] ∧
      (∀ c ∈ S.maybeReduce.exec.clauses, ¬ Trail.Falsifies S.maybeReduce.M c) ∧
      S.maybeReduce.measure = S.measure :=
  hS.maybe_spec hq hnoconf (hS.reduce hq hnoconf) (by
    simp only [WExec.reduce]
    split <;> exact hq)

theorem WExec.maybeReduce_conflicts (S : WExec φ) :
    S.maybeReduce.stats.conflicts = S.stats.conflicts := by
  simp only [WExec.maybeReduce, WExec.reduce]
  split <;> (try split) <;> rfl

/-! ### Simplifying at the root -/

/-- **The clauses to delete at the root** (MiniSat's `removeSatisfied`): clauses satisfied by the
root of the trail, except trail reasons. -/
@[expose] def WExec.simplifyIds (S : WExec φ) : List ℕ :=
  let root := Assign.ofTrail (XTrail.trail (XTrail.root S.exec.trail))
  let locked := LRATLog.idBuckets S.exec.tr.reasonIds
  LRATLog.dedupIds <| (S.exec.db.filter fun e =>
    (S.opts.removeSatisfied || φ.length < e.1) && e.2.any root.holds &&
      !LRATLog.inBuckets locked e.1).map Prod.fst

theorem WExec.mem_simplifyIds {S : WExec φ} (hS : S.Inv) {i : ℕ} (h : i ∈ S.simplifyIds) :
    i ∉ XTrail.reasonIds S.exec.trail ∧ ∃ e ∈ S.exec.db, e.1 = i ∧
      ∃ l ∈ e.2, l ∈ Trail.lits (XTrail.trail (XTrail.root S.exec.trail)) := by
  have h := LRATLog.mem_dedupIds.1 h
  rw [ATrail.reasonIds_eq, ← Exec.trail] at h
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, List.any_eq_true,
    Bool.not_eq_true', LRATLog.inBuckets_idBuckets] at h
  obtain ⟨e, ⟨he, ⟨-, l, hl, hroot⟩, hlock⟩, rfl⟩ := h
  have hnd : (Trail.vars (XTrail.trail (XTrail.root S.exec.trail))).Nodup :=
    Exec.trail_restart S.exec ▸ Exec.toL_trail S.exec.restart ▸ (Exec.restart_inv hS.exec).run.nodup
  exact ⟨fun hr => Bool.false_ne_true (hlock.symm.trans (List.contains_iff_mem.2 hr)),
    e, he, rfl, l, hl, ((Assign.agrees_ofTrail _ hnd).holds_iff l).1 hroot⟩

/-- **Simplifying at the root** (MiniSat's `simplify`): forget root-satisfied clauses and rebuild
the watch store and occurrence marks. -/
@[expose] def WExec.simplify (S : WExec φ) : WExec φ :=
  let ids := S.simplifyIds
  if ids.isEmpty then { S with simpAssigns := S.exec.tr.size }
  else
    let T := S.forgetRebuilt ids
    { T with
      red := { S.red with learnts := T.store.learntCount φ.length }
      simpAssigns := S.exec.tr.size
      stats := { S.stats with simplified := S.stats.simplified + ids.length } }

/-- Simplifying at an empty queue with no false clause keeps the invariant and the measure. -/
theorem WExec.Inv.simplify {S : WExec φ} (hS : S.Inv) (hq : S.queue = [])
    (hnoconf : ∀ c ∈ S.exec.clauses, ¬ Trail.Falsifies S.M c) :
    S.simplify.Inv ∧ (∀ c ∈ S.simplify.exec.clauses, ¬ Trail.Falsifies S.simplify.M c) ∧
      S.simplify.measure = S.measure := by
  simp only [WExec.simplify]
  split
  · exact ⟨hS.withBookkeeping _ _ _, hnoconf, rfl⟩
  · have ⟨h₁, h₂, h₃⟩ := hS.forgetRebuilt hq hnoconf (Exec.forget_inv hS.exec (fun e he _ hi => by
      obtain ⟨-, e', he', hid, hsat⟩ := WExec.mem_simplifyIds hS hi
      exact Option.some.inj ((hS.exec.db_log e' he').symm.trans (hid ▸ hS.exec.db_log e he)) ▸ hsat)
      fun _ hr hi => (WExec.mem_simplifyIds hS hi).1 hr)
    exact ⟨h₁.withBookkeeping _ _ _, h₂, h₃⟩

/-- **MiniSat's `simplify`, when due**: at decision level `0`, if the trail grew since the last
simplification. -/
@[expose] def WExec.maybeSimplify (S : WExec φ) : WExec φ :=
  if S.level == 0 && S.simpAssigns != S.exec.tr.size &&
      S.exec.tr.foldDown (fun b _ r => b && r != 0) 0 S.exec.tr.size true then S.simplify else S

/-- **Simplification happens at the root**: either nothing happens, or the trail has no decision. -/
theorem WExec.maybeSimplify_root (S : WExec φ) :
    S.maybeSimplify = S ∨ ∀ x ∈ S.exec.trail, x.entry.decision = false := by
  unfold WExec.maybeSimplify
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have hall := h.2
    rw [ATrail.foldDown_eq, foldl_and_eq_and_all] at hall
    simp only [Bool.true_and, List.all_eq_true, bne_iff_ne, ne_eq] at hall
    exact .inr fun x hx => match x, hall x hx with | .implied _ _, _ => rfl
  · exact .inl rfl

theorem WExec.Inv.maybeSimplify {S : WExec φ} (hS : S.Inv) (hq : S.queue = [])
    (hnoconf : ∀ c ∈ S.exec.clauses, ¬ Trail.Falsifies S.M c) :
    S.maybeSimplify.Inv ∧ S.maybeSimplify.queue = [] ∧
      (∀ c ∈ S.maybeSimplify.exec.clauses, ¬ Trail.Falsifies S.maybeSimplify.M c) ∧
      S.maybeSimplify.measure = S.measure :=
  hS.maybe_spec hq hnoconf (hS.simplify hq hnoconf) (by
    simp only [WExec.simplify]
    split <;> exact hq)

theorem WExec.maybeSimplify_conflicts (S : WExec φ) :
    S.maybeSimplify.stats.conflicts = S.stats.conflicts := by
  simp only [WExec.maybeSimplify, WExec.simplify]
  split <;> (try split) <;> rfl

end Cslib.Algorithms.Lean.CDCL
