/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.Exec.Trail

/-! # First-UIP conflict analysis, learned clauses, and root-level refutation

MiniSat-style first-UIP conflict analysis (`Marks`, `Learned`, `analyzeGo`, `analyze`) producing
asserting clauses with certified RUP hints, and decision-free refutation (`Refutation`, `refuteGo`,
`refute`).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL Cslib.Logic.PL.CNF

variable {φ : CNF ℕ}

private theorem negate_eq_iff {y l : Literal ℕ} : y.negate = l ↔ y = l.negate :=
  ⟨fun h => by subst h; simp, fun h => by subst h; simp⟩

private theorem assigned_of_value_none {s : Assign} (hs : ∀ v, s.value v = none) (v : ℕ) :
    s.assigned v = false := by
  rw [Assign.assigned_eq_isSome, hs v]
  rfl

/-! ### Conflict analysis with marks -/

/-- **The state of conflict analysis**, as MiniSat keeps it: the array of the variables `seen`, the
literals `out` of the analysed clause false below the current level, the number `path` of seen
variables of the current level not yet passed, and the variables seen, newest first. -/
structure Marks where
  /-- The variables seen, as an array. -/
  seen : Assign
  /-- The literals of the analysed clause false below the current level. -/
  out : Clause ℕ
  /-- The seen variables of the current level not yet passed. -/
  path : ℕ
  /-- The variables seen, newest first. -/
  vars : List ℕ

/-- Nothing seen, in a cleared assignment array `seen`. -/
def Marks.ofClean (seen : Assign) : Marks := ⟨seen, [], 0, []⟩

/-- **The analysed clause** of the state `m`, with the entries `Cur` of the current level still to
pass: the literals of `out`, and the negations of the literals of `Cur` whose variables are seen.
It is never built; the hints of the learned clause refute it (`Cslib.Logic.PL.CNF.RupHints`). -/
def Marks.clause (m : Marks) (Cur : Trail) (y : Literal ℕ) : Prop :=
  y ∈ m.out ∨ (m.seen.assigned y.1 = true ∧ y.negate ∈ Trail.lits Cur)

/-- The loop of `Marks.absorb`, with the four parts of the state as arguments, so that compiled
code builds no state per literal. -/
def Marks.absorbGo (cur : Assign) (seen : Assign) (out : Clause ℕ) (path : ℕ) (vars : List ℕ) :
    Clause ℕ → Marks
  | [] => ⟨seen, out, path, vars⟩
  | y :: R =>
    if seen.assigned y.1 then Marks.absorbGo cur seen out path vars R
    else if cur.isFalse y then
      Marks.absorbGo cur (seen.set y.1 (some true)) out (path + 1) (y.1 :: vars) R
    else Marks.absorbGo cur (seen.set y.1 (some true)) (y :: out) path (y.1 :: vars) R

/-- **Adding the literals of a clause** to the analysis: each literal on a variable not yet seen is
seen; it counts on the path if it is false on the current level, whose literals `cur` holds, and
goes to `out` otherwise. -/
def Marks.absorb (cur : Assign) (m : Marks) (R : Clause ℕ) : Marks :=
  Marks.absorbGo cur m.seen m.out m.path m.vars R

theorem Marks.absorb_nil (cur : Assign) (m : Marks) : m.absorb cur [] = m := rfl

theorem Marks.absorb_cons (cur : Assign) (m : Marks) (y : Literal ℕ) (R : Clause ℕ) :
    m.absorb cur (y :: R) =
      if m.seen.assigned y.1 then m.absorb cur R
      else if cur.isFalse y then
        Marks.absorb cur ⟨m.seen.set y.1 (some true), m.out, m.path + 1, y.1 :: m.vars⟩ R
      else Marks.absorb cur ⟨m.seen.set y.1 (some true), y :: m.out, m.path, y.1 :: m.vars⟩ R :=
  rfl

/-- The invariant of the analysis, with the entries `Cur` of the current level still to pass, the
trail `M₀` below it, and the variables `V` of the formula: the literals of `out` are false below the
current level, and are those of the seen variables there; `path` counts the seen variables of
`Cur`; and `vars` lists the seen variables, of `V`. -/
structure Marks.Inv (m : Marks) (Cur M₀ : Trail) (V : List ℕ) : Prop where
  out_below : ∀ y ∈ m.out, y.negate ∈ Trail.lits M₀
  out_seen : ∀ y ∈ m.out, m.seen.assigned y.1 = true
  below_out : ∀ y, y.negate ∈ Trail.lits M₀ → m.seen.assigned y.1 = true → y ∈ m.out
  path_eq : m.path = Cur.countP fun e => m.seen.assigned e.lit.1
  seen_iff : ∀ v, m.seen.assigned v = true ↔ v ∈ m.vars
  vars_mem : ∀ v ∈ m.vars, v ∈ V
  vars_nodup : m.vars.Nodup
  out_nodup : m.out.Nodup

theorem Marks.inv_ofClean {seen : Assign} (hseen : ∀ v, seen.value v = none)
    (Cur M₀ : Trail) (V : List ℕ) : (Marks.ofClean seen).Inv Cur M₀ V := by
  constructor <;> simp [Marks.ofClean, assigned_of_value_none hseen]

/-- Seeing the variable `v` adds one to the count of the seen variables of a trail assigning each
variable once, if it is one of its variables. -/
private theorem countP_set_seen {s : Assign} {v : ℕ} (hv : s.assigned v = false) :
    ∀ {Cur : Trail}, (Trail.vars Cur).Nodup →
      (Cur.countP fun e => (s.set v (some true)).assigned e.lit.1) =
        (Cur.countP fun e => s.assigned e.lit.1) + if v ∈ Trail.vars Cur then 1 else 0
  | [], _ => by simp [Trail.vars]
  | e :: Cur, hnd => by
    simp only [Trail.vars, List.map_cons, List.nodup_cons] at hnd
    rw [List.countP_cons, List.countP_cons, countP_set_seen hv hnd.2, Assign.assigned_set]
    by_cases he : e.lit.1 = v
    · subst he
      simp [Trail.vars, hnd.1, hv]
    · simp only [he, ↓reduceIte, Trail.vars, List.map_cons, List.mem_cons, Ne.symm he, false_or]
      grind

theorem Marks.Inv.clause_of_seen {m : Marks} {Cur M₀ : Trail} {V : List ℕ} (hm : m.Inv Cur M₀ V)
    {y : Literal ℕ} (hs : m.seen.assigned y.1 = true)
    (hy : y.negate ∈ Trail.lits Cur ∨ y.negate ∈ Trail.lits M₀) : m.clause Cur y :=
  hy.elim (fun h => .inr ⟨hs, h⟩) fun h => .inl (hm.below_out y h hs)

/-- One-literal marking step of `Marks.absorb`. -/
private def Marks.addLit (cur : Assign) (m : Marks) (y : Literal ℕ) : Marks :=
  if cur.isFalse y then ⟨m.seen.set y.1 (some true), m.out, m.path + 1, y.1 :: m.vars⟩
  else ⟨m.seen.set y.1 (some true), y :: m.out, m.path, y.1 :: m.vars⟩

/-- Marking a single unseen literal preserves `Marks.Inv`, marks `y.1`, and is monotone on `seen`
and `out`. -/
private theorem Marks.Inv.addLit {cur : Assign} {Cur M₀ : Trail} {V : List ℕ}
    (hcur : cur.Agrees Cur) (hnd : (Trail.vars (Cur ++ M₀)).Nodup)
    {m : Marks} (hm : m.Inv Cur M₀ V) {y : Literal ℕ} (hVy : y.1 ∈ V)
    (hs : m.seen.assigned y.1 = false)
    (hy : y.negate ∈ Trail.lits Cur ∨ y.negate ∈ Trail.lits M₀) :
    (m.addLit cur y).Inv Cur M₀ V ∧
      (∀ v, m.seen.assigned v = true → (m.addLit cur y).seen.assigned v = true) ∧
      (m.addLit cur y).seen.assigned y.1 = true ∧ (∀ z ∈ m.out, z ∈ (m.addLit cur y).out) := by
  rw [vars_append] at hnd
  have hdisj := List.disjoint_of_nodup_append hnd
  have hmono : ∀ v, m.seen.assigned v = true → (m.seen.set y.1 (some true)).assigned v = true :=
    fun v hv => by rw [Assign.assigned_set]; split <;> simp [hv]
  have hseen_y : (m.seen.set y.1 (some true)).assigned y.1 = true := by simp [Assign.assigned_set]
  have hseen_iff : ∀ v, (m.seen.set y.1 (some true)).assigned v = true ↔ v ∈ y.1 :: m.vars :=
    fun v => by
      rw [Assign.assigned_set, List.mem_cons, ← hm.seen_iff]
      by_cases hv : v = y.1 <;> simp [hv]
  have hvars : ∀ v ∈ y.1 :: m.vars, v ∈ V :=
    fun v hv => (List.mem_cons.1 hv).elim (· ▸ hVy) (hm.vars_mem v)
  have hvnd : (y.1 :: m.vars).Nodup :=
    List.nodup_cons.2 ⟨fun h => by rw [← hm.seen_iff, hs] at h; exact absurd h (by decide),
      hm.vars_nodup⟩
  have hpath := hm.path_eq ▸ countP_set_seen hs hnd.of_append_left
  unfold Marks.addLit
  split
  · rename_i hc
    have hyv := Trail.mem_vars_of_negate_mem ((hcur.isFalse_iff _).1 hc)
    refine ⟨⟨hm.out_below, fun z hz => hmono _ (hm.out_seen z hz), fun z hz hzs => ?_,
      by simpa [hyv] using hpath.symm, hseen_iff, hvars, hvnd, hm.out_nodup⟩,
      hmono, hseen_y, fun _ h => h⟩
    rw [Assign.assigned_set] at hzs
    split at hzs
    · rename_i hzy
      exact absurd (hzy ▸ Trail.mem_vars_of_negate_mem hz) (hdisj hyv)
    · exact hm.below_out z hz hzs
  · rename_i hc
    have hyM : y.negate ∈ Trail.lits M₀ := hy.resolve_left fun h => hc ((hcur.isFalse_iff _).2 h)
    have hyv : y.1 ∉ Trail.vars Cur := fun h => hdisj h (Trail.mem_vars_of_negate_mem hyM)
    refine ⟨⟨fun z hz => (List.mem_cons.1 hz).elim (· ▸ hyM) (hm.out_below z),
      fun z hz => (List.mem_cons.1 hz).elim (· ▸ hseen_y) fun h => hmono _ (hm.out_seen z h),
      fun z hz hzs => ?_, by simpa [hyv] using hpath.symm, hseen_iff, hvars, hvnd,
      List.nodup_cons.2 ⟨fun h => by rw [hm.out_seen y h] at hs; exact absurd hs (by decide),
        hm.out_nodup⟩⟩,
      hmono, hseen_y, fun _ h => List.mem_cons_of_mem _ h⟩
    rw [Assign.assigned_set] at hzs
    split at hzs
    · rename_i hzy
      exact negate_inj (eq_of_mem_lits hnd.of_append_right hz hyM hzy) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hm.below_out z hz hzs)

/-- **Adding a clause** keeps the invariant, if the literals of the clause on variables not yet
seen are false on the current level or below; every variable of the clause is seen afterwards,
and nothing seen or in `out` is lost. -/
theorem Marks.absorb_spec {cur : Assign} {Cur M₀ : Trail} {V : List ℕ} (hcur : cur.Agrees Cur)
    (hnd : (Trail.vars (Cur ++ M₀)).Nodup) :
    ∀ (m : Marks) (R : Clause ℕ), m.Inv Cur M₀ V → (∀ y ∈ R, y.1 ∈ V) →
      (∀ y ∈ R, m.seen.assigned y.1 = false →
        y.negate ∈ Trail.lits Cur ∨ y.negate ∈ Trail.lits M₀) →
      (m.absorb cur R).Inv Cur M₀ V ∧ (∀ y ∈ R, (m.absorb cur R).seen.assigned y.1 = true) ∧
      (∀ v, m.seen.assigned v = true → (m.absorb cur R).seen.assigned v = true) ∧
      (∀ y ∈ m.out, y ∈ (m.absorb cur R).out)
  | m, [], hm, _, _ => ⟨hm, by simp [absorb_nil], fun _ h => h, fun _ h => h⟩
  | m, y :: R, hm, hV, hR => by
    have hV' : ∀ z ∈ R, z.1 ∈ V := fun z hz => hV z (List.mem_cons_of_mem _ hz)
    rw [Marks.absorb_cons]
    split
    · rename_i hs
      obtain ⟨h₁, h₂, h₃, h₄⟩ :=
        Marks.absorb_spec hcur hnd m R hm hV' fun z hz => hR z (List.mem_cons_of_mem _ hz)
      exact ⟨h₁, fun z hz => (List.mem_cons.1 hz).elim (· ▸ h₃ _ hs) (h₂ z), h₃, h₄⟩
    · rename_i hs
      have hs' : m.seen.assigned y.1 = false := Bool.eq_false_iff.2 hs
      obtain ⟨hm', hmono, hsy, hout⟩ :=
        hm.addLit hcur hnd (hV y List.mem_cons_self) hs' (hR y List.mem_cons_self hs')
      rw [show (if cur.isFalse y then
            Marks.absorb cur ⟨m.seen.set y.1 (some true), m.out, m.path + 1, y.1 :: m.vars⟩ R
          else Marks.absorb cur ⟨m.seen.set y.1 (some true), y :: m.out, m.path, y.1 :: m.vars⟩ R) =
            (m.addLit cur y).absorb cur R by
        unfold Marks.addLit
        split <;> rfl]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := Marks.absorb_spec hcur hnd _ R hm' hV' fun z hz hz' =>
        hR z (List.mem_cons_of_mem _ hz) (Bool.eq_false_iff.2 fun h => by
          rw [hmono _ h] at hz'
          exact absurd hz' (by decide))
      exact ⟨h₁, fun z hz => (List.mem_cons.1 hz).elim (· ▸ h₃ _ hsy) (h₂ z),
        fun v hv => h₃ v (hmono v hv), fun z hz => h₄ z (hout z hz)⟩

/-- Passing an entry of the current level: if its variable is not seen, nothing changes. -/
theorem Marks.Inv.pass {m : Marks} {e : Entry} {Cur M₀ : Trail} {V : List ℕ}
    (hm : m.Inv (e :: Cur) M₀ V) (he : m.seen.assigned e.lit.1 = false) : m.Inv Cur M₀ V :=
  { hm with
    path_eq := by
      rw [hm.path_eq, List.countP_cons, he]
      rfl }

/-- Passing an entry of the current level whose variable is seen takes one off the path. -/
theorem Marks.Inv.resolve {m : Marks} {e : Entry} {Cur M₀ : Trail} {V : List ℕ}
    (hm : m.Inv (e :: Cur) M₀ V) (he : m.seen.assigned e.lit.1 = true) :
    (⟨m.seen, m.out, m.path - 1, m.vars⟩ : Marks).Inv Cur M₀ V :=
  { hm with
    path_eq := by
      have hp := hm.path_eq
      rw [List.countP_cons, he] at hp
      simp only [↓reduceIte] at hp ⊢
      omega }

private theorem Marks.Inv.singleton_path {m : Marks} {e : Entry} {M₀ : Trail} {V : List ℕ}
    (hm : m.Inv [e] M₀ V) (hpath : 1 ≤ m.path) :
    m.seen.assigned e.lit.1 = true ∧ m.path = 1 := by
  have hp := hm.path_eq
  cases h : m.seen.assigned e.lit.1 <;>
    simp only [List.countP_singleton, h, ↓reduceIte, Bool.false_eq_true] at hp
  · omega
  · exact ⟨rfl, hp⟩

private theorem Marks.Inv.path_pos_of_mono {m m' : Marks} {Cur M₀ : Trail} {V : List ℕ}
    (hm : m.Inv Cur M₀ V) (hm' : m'.Inv Cur M₀ V) (hp : 1 ≤ m.path)
    (hmono : ∀ v, m.seen.assigned v = true → m'.seen.assigned v = true) : 1 ≤ m'.path := by
  rw [hm'.path_eq]
  exact hp.trans (hm.path_eq ▸ List.countP_mono_left fun e _ he => hmono _ he)

private theorem agrees_clear_head {cur : Assign} {e : Entry} {Cur : Trail}
    (h : cur.Agrees (e :: Cur)) (hl : e.lit.1 ∉ Trail.vars Cur) :
    (cur.clear e.lit.1).Agrees Cur :=
  Assign.Agrees.drop (N := [e]) h fun v hv =>
    (by simpa [Trail.vars] using hv : v = e.lit.1) ▸ hl

private theorem rupHints_pass_marks {log : LRATLog φ} {m : Marks} {e : Entry} {Cur : Trail}
    {hints : List ℕ} (hh : RupHints log.db (m.clause (e :: Cur)) hints)
    (hs : m.seen.assigned e.lit.1 = false) :
    RupHints log.db (m.clause Cur) hints :=
  hh.mono fun y hy => hy.imp id fun ⟨hys, hy⟩ =>
    ⟨hys, (mem_lits_cons.1 hy).resolve_left fun h => by
      obtain rfl := negate_eq_iff.1 h
      simp [Std.Internal.Sat.Literal.negate, hs] at hys⟩

private theorem rupHints_resolve_marks {log : LRATLog φ} {m m' : Marks} {l : Literal ℕ}
    {b : Bool} {Cur M₀ : Trail} {hints : List ℕ} {r : ℕ} {R : Clause ℕ}
    (hh : RupHints log.db (m.clause (⟨l, b⟩ :: Cur)) hints) (hR : log.clause? r = some R)
    (hRfalse : ∀ y ∈ R, y ≠ l → y.negate ∈ Trail.lits Cur ∨ y.negate ∈ Trail.lits M₀)
    (habs : m'.Inv Cur M₀ φ.vars ∧ (∀ y ∈ R, m'.seen.assigned y.1 = true) ∧
      (∀ v, m.seen.assigned v = true → m'.seen.assigned v = true) ∧ ∀ y ∈ m.out, y ∈ m'.out) :
    RupHints log.db (m'.clause Cur) (r :: hints) :=
  hh.resolve (LRATLog.find?_of_clause? hR)
    (fun y hy hne => habs.1.clause_of_seen (habs.2.1 y hy) (hRfalse y hy hne))
    fun y hy => hy.elim (fun h => .inr (.inl (habs.2.2.2 y h))) fun ⟨hys, hy⟩ =>
      (mem_lits_cons.1 hy).elim (fun h => .inl (negate_eq_iff.1 h))
        fun h => .inr (.inr ⟨habs.2.2.1 _ hys, h⟩)

/-! ### Learned clauses and first-UIP conflict analysis -/

/-- A learned clause: a clause all of whose literals but `lit` are false in the trail `M₀`, where
`lit` is undefined, and whose negation is among the literals `A` above `M₀`, with hints along which
unit propagation in the log refutes it. Adding it to the log
(`Cslib.Algorithms.Lean.CDCL.Learned.log`) is one RUP step. -/
structure Learned (log : LRATLog φ) (A M₀ : Trail) where
  /-- The learned clause. -/
  clause : Clause ℕ
  /-- The asserting literal. -/
  lit : Literal ℕ
  /-- The hints of the RUP step: the reasons resolved, oldest first, and the conflict clause. -/
  hints : List ℕ
  /-- The variables met by the analysis: those of the conflict clause and of the reasons resolved.
  Branching heuristics bump them. -/
  seen : List ℕ
  /-- The numbers of the clauses met by the analysis: the conflict clause and the reasons resolved.
  Clause activities bump them. -/
  used : List ℕ
  seen_mem : ∀ v ∈ seen, v ∈ φ.vars
  rup : propagateHints log.db (clause.map Std.Internal.Sat.Literal.negate) hints = true
  vars_mem : ∀ l ∈ clause, l.1 ∈ φ.vars
  mem : lit ∈ clause
  false_below : ∀ y ∈ clause, y ≠ lit → y.negate ∈ Trail.lits M₀
  undef : lit.1 ∉ Trail.vars M₀
  above : lit.negate ∈ Trail.lits A
  /-- The assignment array the analysis was reading when it stopped, returned so that the solver
  can clear it and use it again: it has values only for variables of `A`. -/
  marks : Assign
  marks_none : ∀ v, v ∉ Trail.vars A → marks.value v = none
  /-- The `seen` array of the analysis, cleared of its marked variables so that minimization and
  later conflicts reuse it without allocating. -/
  seenMarks : {A : Assign // ∀ v, A.value v = none}
  /-- The learned clause has no repeated literal, so that the solver need not remove repetitions. -/
  nodup : clause.Nodup
  /-- The asserting literal comes first, the literal the watch store watches first. -/
  head : clause.head? = some lit
  /-- The variables met are listed once each, so that bumping them need not remove repetitions. -/
  seen_nodup : seen.Nodup

namespace Learned

variable {log₀ : LRATLog φ} {A M₀ : Trail}

/-- The log with the learned clause added, as one RUP step. -/
def log (L : Learned log₀ A M₀) : LRATLog φ := log₀.addRup L.clause L.hints L.rup L.vars_mem

/-- The number of the learned clause in `L.log`. -/
def id (_L : Learned log₀ A M₀) : ℕ := log₀.next

theorem clause?_eq (L : Learned log₀ A M₀) : L.log.clause? L.id = some L.clause :=
  LRATLog.clause?_addRup

theorem ext (L : Learned log₀ A M₀) : log₀.Extends L.log := LRATLog.extends_addRup

end Learned

/-- **The learned clause at the first unique implication point** `l`, the entry of the current
level `⟨l, b⟩ :: Cur` whose variable is the only one seen there: the negation of `l` and the
literals `out`. -/
def Marks.learned (log : LRATLog φ) {A M₀ Cur : Trail} (m : Marks) (l : Literal ℕ) (b : Bool)
    (hm : m.Inv (⟨l, b⟩ :: Cur) M₀ φ.vars) (hl : m.seen.assigned l.1 = true) (hp : m.path = 1)
    (hints : List ℕ) (hh : RupHints log.db (m.clause (⟨l, b⟩ :: Cur)) hints)
    (hlA : l ∈ Trail.lits A) (hlM : l.1 ∉ Trail.vars M₀) (cur : Assign)
    (hcur : ∀ v, v ∉ Trail.vars A → cur.value v = none) : Learned log A M₀ where
  clause := l.negate :: m.out
  lit := l.negate
  hints := hints
  seen := m.vars
  used := hints
  seen_mem := hm.vars_mem
  rup := hh.propagateHints_eq fun y hy =>
    hy.elim (List.mem_cons_of_mem _) fun ⟨hs, hy⟩ =>
      (mem_lits_cons.1 hy).elim (fun h => by simp [negate_eq_iff.1 h]) fun hy => by
        have h0 : (Cur.countP fun e => m.seen.assigned e.lit.1) = 0 := by
          have hp' := hm.path_eq
          rw [List.countP_cons, hl] at hp'
          simp only [↓reduceIte] at hp'
          omega
        obtain ⟨e, he, hey⟩ := List.mem_map.1 hy
        exact absurd hs (by
          simpa [hey, Std.Internal.Sat.Literal.negate] using List.countP_eq_zero.1 h0 e he)
  vars_mem y hy := (List.mem_cons.1 hy).elim
    (fun h => h ▸ hm.vars_mem _ ((hm.seen_iff _).1 hl))
    fun h => hm.vars_mem _ ((hm.seen_iff _).1 (hm.out_seen y h))
  mem := List.mem_cons_self
  false_below y hy hne := hm.out_below y ((List.mem_cons.1 hy).resolve_left hne)
  undef := by simpa [Std.Internal.Sat.Literal.negate] using hlM
  above := by simpa using hlA
  marks := cur
  marks_none := hcur
  seenMarks := ⟨m.seen.unassign m.vars, Assign.value_unassign_eq_none fun v hv => by
    cases h : m.seen.value v with
    | none => rfl
    | some _ => exact absurd ((hm.seen_iff v).1 (by rw [Assign.assigned_eq_isSome, h]; rfl)) hv⟩
  nodup := List.nodup_cons.2 ⟨fun h => hlM (by
      simpa [Std.Internal.Sat.Literal.negate] using
        Trail.mem_vars_of_negate_mem (hm.out_below _ h)),
    hm.out_nodup⟩
  head := rfl
  seen_nodup := hm.vars_nodup

/-- An assignment agreeing with the current level has values only on the literals above. -/
private theorem value_eq_none_of_agrees {cur : Assign} {Cur A : Trail} (h : cur.Agrees Cur)
    (hA : Trail.lits Cur ⊆ Trail.lits A) : ∀ v, v ∉ Trail.vars A → cur.value v = none :=
  fun v hv => by
    cases hc : cur.value v with
    | none => rfl
    | some b => exact absurd (Trail.mem_vars_of_mem_lits (hA ((h v b).1 hc))) hv

private theorem nodup_vars_level_cons {e : XEntry} {N M₀ : XTrail} {d : Literal ℕ}
    (hnd : (Trail.vars (XTrail.trail (e :: N ++ XEntry.decision d :: M₀))).Nodup) :
    (Trail.vars (XTrail.trail (N ++ XEntry.decision d :: M₀))).Nodup ∧
      e.lit.1 ∉ Trail.vars (XTrail.trail N ++ [⟨d, true⟩]) ∧
      e.lit.1 ∉ Trail.vars (XTrail.trail M₀) := by
  simp only [List.cons_append, XTrail.trail_cons, Trail.vars, List.map_cons,
    List.nodup_cons, XEntry.var_entry] at hnd
  refine ⟨hnd.2, fun h => hnd.1 ?_, fun h => hnd.1 ?_⟩
  · rw [trail_level, List.map_append]
    exact List.mem_append_left _ h
  · rw [trail_level, List.map_append]
    exact List.mem_append_right _ h

private theorem mem_lits_split_level {N M₀ : XTrail} {d : Literal ℕ} {l : Literal ℕ}
    (h : l ∈ Trail.lits (XTrail.trail (N ++ XEntry.decision d :: M₀))) :
    l ∈ Trail.lits (XTrail.trail N ++ [⟨d, true⟩]) ∨ l ∈ Trail.lits (XTrail.trail M₀) := by
  rwa [trail_level, lits_append, List.mem_append] at h

/-- **First-UIP conflict analysis**, as MiniSat's, on the trail `T` with its newest decision at
position `p`: with the `k` implied literals over it still to pass, at positions `p + 1` to `p + k`,
and the trail below it, the state `m` marks the analysed clause, which the hints refute. At an entry
whose variable is seen, the analysis stops if it is the only seen variable left on the level, its
first unique implication point, and otherwise adds its reason, whose number it prepends to the
hints; entries whose variables are not seen are passed. The entries are read from the arrays of
the trail, position by position, so no list is built; the entries read back (`ATrail.seg`) appear
only in the invariant. The literals of the current level are read from the assignment `cur`, which
agrees with them; passing an implied literal unassigns its variable. -/
def analyzeGo (log : LRATLog φ) (T : ATrail) (p : ℕ) :
    (k : ℕ) → Trail.lits (XTrail.trail (T.seg (p + 1) k) ++ [⟨T.lit p, true⟩]) ⊆
      Trail.lits (T.level p) →
    (cur : Assign) → cur.Agrees (XTrail.trail (T.seg (p + 1) k) ++ [⟨T.lit p, true⟩]) →
    (m : Marks) →
    m.Inv (XTrail.trail (T.seg (p + 1) k) ++ [⟨T.lit p, true⟩]) (XTrail.trail (T.seg 0 p)) φ.vars →
    1 ≤ m.path → (hints : List ℕ) →
    RupHints log.db (m.clause (XTrail.trail (T.seg (p + 1) k) ++ [⟨T.lit p, true⟩])) hints →
    Reasons log (T.seg (p + 1) k ++ XEntry.decision (T.lit p) :: T.seg 0 p) →
    (∀ x ∈ T.seg (p + 1) k, x.entry.decision = false) →
    (Trail.vars (XTrail.trail (T.seg (p + 1) k ++ XEntry.decision (T.lit p) :: T.seg 0 p))).Nodup →
    Learned log (T.level p) (XTrail.trail (T.seg 0 p))
  | 0, hA, cur, hcurA, m, hm, hpath, hints, hh, _, _, hnd =>
    have hdp : m.seen.assigned (T.lit p).1 = true ∧ m.path = 1 := by exact hm.singleton_path hpath
    m.learned log (T.lit p) true hm hdp.1 hdp.2 hints hh (hA (by simp [Trail.lits]))
      (List.nodup_cons.1 hnd).1 cur (by exact value_eq_none_of_agrees hcurA hA)
  | k + 1, hA, cur, hcurA, m, hm, hpath, hints, hh, hreasons, hdec, hnd =>
    match hr : T.rsns.getD (p + 1 + k) 0 with
    | 0 => False.elim <| absurd
        (hdec (T.entry (p + 1 + k)) (by rw [ATrail.seg_succ]; exact List.mem_cons_self))
        (by rw [ATrail.entry_of_rsn_zero hr]; simp)
    | r + 1 =>
    let v := T.lits.getD (p + 1 + k) 0 / 2
    have hN : T.seg (p + 1) (k + 1) = .implied (T.lit (p + 1 + k)) r :: T.seg (p + 1) k := by
      rw [ATrail.seg_succ, ATrail.entry_of_rsn_succ hr]
    have hA := hN ▸ hA
    have hcurA := hN ▸ hcurA
    have hm : m.Inv (XTrail.trail (.implied (T.lit (p + 1 + k)) r :: T.seg (p + 1) k) ++
        [⟨T.lit p, true⟩]) (XTrail.trail (T.seg 0 p)) φ.vars := hN ▸ hm
    have hh : RupHints log.db (m.clause (XTrail.trail (.implied (T.lit (p + 1 + k)) r ::
        T.seg (p + 1) k) ++ [⟨T.lit p, true⟩])) hints := hN ▸ hh
    have hreasons := hN ▸ hreasons
    have hnd := hN ▸ hnd
    have hA' : Trail.lits (XTrail.trail (T.seg (p + 1) k) ++ [⟨T.lit p, true⟩]) ⊆
        Trail.lits (T.level p) := fun _ hx => hA (mem_lits_cons.2 (.inr hx))
    have hdec' : ∀ x ∈ T.seg (p + 1) k, x.entry.decision = false :=
      fun x hx => hdec x (hN.symm ▸ List.mem_cons_of_mem _ hx)
    have hfresh : (Trail.vars (XTrail.trail (T.seg (p + 1) k ++
        XEntry.decision (T.lit p) :: T.seg 0 p))).Nodup ∧
        (T.lit (p + 1 + k)).1 ∉ Trail.vars (XTrail.trail (T.seg (p + 1) k) ++ [⟨T.lit p, true⟩]) ∧
        (T.lit (p + 1 + k)).1 ∉ Trail.vars (XTrail.trail (T.seg 0 p)) := by
      exact nodup_vars_level_cons hnd
    have hcurA' : (cur.clear (T.lit (p + 1 + k)).1).Agrees
        (XTrail.trail (T.seg (p + 1) k) ++ [⟨T.lit p, true⟩]) := by
      exact agrees_clear_head hcurA hfresh.2.1
    if hs₀ : m.seen.assigned v = true then
      have hs : m.seen.assigned (T.lit (p + 1 + k)).1 = true := hs₀
      if hp : m.path = 1 then
        m.learned log (T.lit (p + 1 + k)) false hm hs hp hints hh
          (hA (mem_lits_cons.2 (.inl rfl))) hfresh.2.2 cur
          (by exact value_eq_none_of_agrees hcurA hA)
      else
        match hR : log.clause? r with
        | none => absurd hreasons.isSome (by simp [hR])
        | some R =>
          have hRfalse := (hreasons.reason hR).2
          have hm₀ := hm.resolve (e := ⟨T.lit (p + 1 + k), false⟩) hs
          have hspec := Marks.absorb_spec hcurA' (trail_level .. ▸ hfresh.1)
            ⟨m.seen, m.out, m.path - 1, m.vars⟩ R hm₀ (LRATLog.vars_mem_of_clause? hR)
            fun y hy hys => by
              exact mem_lits_split_level (hRfalse y hy fun h => by simp_all)
          analyzeGo log T p k hA' (cur.clear v) hcurA'
            (Marks.absorbGo (cur.clear v) m.seen m.out (m.path - 1) m.vars R)
            hspec.1
            (by exact hm₀.path_pos_of_mono hspec.1 (by dsimp; omega) hspec.2.2.1)
            (r :: hints)
            (by
              exact rupHints_resolve_marks hh hR
                (fun y hy hne => mem_lits_split_level (hRfalse y hy hne)) hspec)
            hreasons.tail hdec' hfresh.1
    else
      have hs : m.seen.assigned (T.lit (p + 1 + k)).1 = false := Bool.eq_false_iff.2 hs₀
      analyzeGo log T p k hA' (cur.clear v) hcurA' m
        (hm.pass (e := ⟨T.lit (p + 1 + k), false⟩) hs) hpath hints
        (by exact rupHints_pass_marks hh hs) hreasons.tail hdec' hfresh.1

/-- **First-UIP conflict analysis** on the trail `T`, whose newest decision is at position `p`:
with `N`, the implied literals over it, and `M₀`, the trail below it, read back
(`ATrail.seg`), the clause numbered `i` is false and has a literal false at the current level. Its
literals are marked (`Cslib.Algorithms.Lean.CDCL.Marks.absorb`), and the analysis walks down the
level, adding the reasons of the entries whose variables are seen, until one seen variable is left
on the level, its first unique implication point, which is reached at the latest at the decision.
The learned clause is never false at the current level elsewhere, and the hints, the reasons
added, oldest first, and then the clause `i`, refute it by unit propagation. The variables seen are
marked in the cleared scratch array `seen`, which is cleared again and returned in
`Learned.seenMarks`. -/
def analyze (log : LRATLog φ) (T : ATrail) (p : ℕ) (cur : Assign)
    (hcurA : cur.Agrees (T.level p)) (seen : {A : Assign // ∀ v, A.value v = none})
    (i : ℕ) (C : Clause ℕ)
    (hC : log.clause? i = some C)
    (hreasons : Reasons log
      (T.seg (p + 1) (T.size - (p + 1)) ++ XEntry.decision (T.lit p) :: T.seg 0 p))
    (hdec : ∀ x ∈ T.seg (p + 1) (T.size - (p + 1)), x.entry.decision = false)
    (hfalse : ∀ y ∈ C, y.negate ∈ Trail.lits (XTrail.trail
      (T.seg (p + 1) (T.size - (p + 1)) ++ XEntry.decision (T.lit p) :: T.seg 0 p)))
    (hcur : ∃ y ∈ C, y.negate ∈ Trail.lits (T.level p))
    (hnd : (Trail.vars (XTrail.trail
      (T.seg (p + 1) (T.size - (p + 1)) ++ XEntry.decision (T.lit p) :: T.seg 0 p))).Nodup) :
    Learned log (T.level p) (XTrail.trail (T.seg 0 p)) :=
  have hfalse' : ∀ y ∈ C, y.negate ∈ Trail.lits (T.level p) ∨
      y.negate ∈ Trail.lits (XTrail.trail (T.seg 0 p)) := fun y hy => by
    exact mem_lits_split_level (hfalse y hy)
  have hspec := Marks.absorb_spec hcurA (by rw [ATrail.level, ← trail_level]; exact hnd)
    (Marks.ofClean seen.val) C (Marks.inv_ofClean seen.property _ _ _)
    (LRATLog.vars_mem_of_clause? hC) fun y hy _ => hfalse' y hy
  analyzeGo log T p (T.size - (p + 1)) (fun _ h => h) cur hcurA
    ((Marks.ofClean seen.val).absorb cur C)
    hspec.1
    (by
      obtain ⟨y, hy, hyc⟩ := hcur
      obtain ⟨e, he, hey⟩ := List.mem_map.1 hyc
      exact hspec.1.path_eq ▸ List.countP_pos_iff.2 ⟨e, he, by
        simpa [hey, Std.Internal.Sat.Literal.negate] using hspec.2.1 y hy⟩)
    [i] (RupHints.single (LRATLog.find?_of_clause? hC) fun y hy =>
      hspec.1.clause_of_seen (hspec.2.1 y hy) (hfalse' y hy))
    hreasons hdec hnd

/-! ### Decision-free refutation -/

/-- A refutation in the log: hints along which unit propagation in the log reaches a conflict from
no assumption. -/
structure Refutation (φ : CNF ℕ) where
  /-- The log. -/
  log : LRATLog φ
  /-- The hints of the empty-clause step. -/
  hints : List ℕ
  rup : propagateHints log.db [] hints = true

/-- The certificate of a refutation: its log closed with an empty-clause step. -/
def Refutation.cert (r : Refutation φ) : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  r.log.finish r.hints

/-- The hints refuting a conflict with no decision, the trail `T` still to pass: at an implied
literal whose variable is seen, its reason is hinted, first, and its variables are seen. -/
def refuteGo (log : LRATLog φ) : (T : XTrail) → (seen : Assign) → (hints : List ℕ) →
    RupHints log.db (fun y => seen.assigned y.1 = true ∧ y.negate ∈ Trail.lits (XTrail.trail T))
      hints →
    Reasons log T → (∀ x ∈ T, x.entry.decision = false) → Refutation φ
  | [], _, hints, h, _, _ => ⟨log, hints, h [] fun _ hy => by simp [Trail.lits] at hy⟩
  | .implied l r :: T, seen, hints, h, hreasons, hdec =>
    have hdec' := fun x hx => hdec x (List.mem_cons_of_mem _ hx)
    if hl : seen.assigned l.1 = true then
      match hR : log.clause? r with
      | some R =>
        refuteGo log T (seen.mark (R.map Prod.fst)) (r :: hints)
          (h.resolve (LRATLog.find?_of_clause? hR)
            (fun y hy hne => ⟨(Assign.assigned_mark _ _ _).2 (.inl (List.mem_map.2 ⟨y, hy, rfl⟩)),
              (hreasons.reason hR).2 y hy hne⟩)
            fun y ⟨hs, hy⟩ => by
              exact (mem_lits_cons.1 hy).imp negate_eq_iff.1 fun hy =>
                ⟨(Assign.assigned_mark _ _ _).2 (.inr hs), hy⟩)
          hreasons.tail hdec'
      | none => absurd hreasons.isSome (by simp [hR])
    else
      refuteGo log T seen hints
        (h.mono fun y ⟨hs, hy⟩ =>
          ⟨hs, (mem_lits_cons.1 hy).resolve_left fun hy => by
            obtain rfl := negate_eq_iff.1 hy
            exact absurd (by simpa [Std.Internal.Sat.Literal.negate] using hs) hl⟩)
        hreasons.tail hdec'
  | .decision _ :: _, _, _, _, _, hdec => absurd (hdec _ List.mem_cons_self) (by simp)

/-- **Refuting a conflict with no decision**: the clause numbered `i`, falsified by a trail of
implied literals, is hinted last, after the reasons of the entries of the trail whose variables
it or a reason hinted contains, oldest first. -/
def refute (T : XTrail) (log : LRATLog φ) (i : ℕ) (C : Clause ℕ) (hC : log.clause? i = some C)
    (hreasons : Reasons log T) (hdec : ∀ x ∈ T, x.entry.decision = false)
    (hfalse : ∀ y ∈ C, y.negate ∈ Trail.lits (XTrail.trail T)) : Refutation φ :=
  refuteGo log T (Assign.marks (C.map Prod.fst)) [i]
    (RupHints.single (LRATLog.find?_of_clause? hC) fun y hy =>
      ⟨(Assign.assigned_marks _ _).2 (List.mem_map.2 ⟨y, hy, rfl⟩), hfalse y hy⟩)
    hreasons hdec

end Cslib.Algorithms.Lean.CDCL
