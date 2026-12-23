/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.System
public import CslibFrontier.Algorithms.Lean.CDCL.Assign
public import CslibFrontier.Logics.Propositional.Resolution.LRATLog

/-! # CDCL trail representation, array segments, and reason invariants

Concrete trail entries (`XEntry`, `XTrail`), the dual-array unboxed trail (`ATrail`) with segment
algebra (`ATrail.seg`, `ATrail.seg_split_decision`) and read-back lemmas, and the trail reason
invariant (`Reasons`) with partial- and total-model root entailment.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL Cslib.Logic.PL.CNF
open Cslib.Algorithms.WordRAM.ClauseCode (litCode)

variable {φ : CNF ℕ}

/-- An entry of the solver's trail: a decision, or an implied literal with the number of its
reason clause in the log. -/
inductive XEntry
  /-- A decision. -/
  | decision (l : Literal ℕ)
  /-- An implied literal and the number of its reason. -/
  | implied (l : Literal ℕ) (reason : ℕ)

/-- The entry of the abstract trail. -/
def XEntry.entry : XEntry → Entry
  | .decision l => ⟨l, true⟩
  | .implied l _ => ⟨l, false⟩

@[simp] theorem XEntry.entry_decision (l : Literal ℕ) : (XEntry.decision l).entry = ⟨l, true⟩ :=
  rfl

@[simp] theorem XEntry.entry_implied (l : Literal ℕ) (r : ℕ) :
    (XEntry.implied l r).entry = ⟨l, false⟩ := rfl

/-- The solver's trail, newest first. -/
abbrev XTrail := List XEntry

/-- The abstract trail of the solver's trail. -/
def XTrail.trail (M : XTrail) : Trail := M.map XEntry.entry

@[simp] theorem XTrail.trail_nil : XTrail.trail [] = [] := rfl

@[simp] theorem XTrail.trail_cons (x : XEntry) (M : XTrail) :
    XTrail.trail (x :: M) = x.entry :: XTrail.trail M := rfl

@[simp] theorem XTrail.trail_append (M N : XTrail) :
    XTrail.trail (M ++ N) = XTrail.trail M ++ XTrail.trail N := List.map_append ..

/-- The literal of an entry of the solver's trail. -/
def XEntry.lit : XEntry → Literal ℕ
  | .decision l => l
  | .implied l _ => l

@[simp] theorem XEntry.lit_entry (e : XEntry) : e.entry.lit = e.lit := by cases e <;> rfl

@[simp] theorem XEntry.var_entry (e : XEntry) : e.entry.var = e.lit.1 := by cases e <;> rfl

/-- Whether an entry is a decision, read on the entry. -/
def XEntry.isDecision : XEntry → Bool
  | .decision _ => true
  | .implied _ _ => false

@[simp] theorem XEntry.isDecision_eq (e : XEntry) : e.isDecision = e.entry.decision := by
  cases e <;> rfl

/-- The code of the reason of an entry: `0` for a decision, and `r + 1` for an implied literal
whose reason is numbered `r`. -/
def XEntry.rsnCode : XEntry → ℕ
  | .decision _ => 0
  | .implied _ r => r + 1

/-- The number of the reason of an entry, if it is implied. -/
def XEntry.reason? : XEntry → Option ℕ
  | .decision _ => none
  | .implied _ r => some r

/-- The numbers of the reasons of a trail, MiniSat's *locked* clauses. -/
def XTrail.reasonIds (M : XTrail) : List ℕ := M.filterMap XEntry.reason?

@[simp] theorem XTrail.reasonIds_nil : XTrail.reasonIds [] = [] := rfl

@[simp] theorem XTrail.reasonIds_decision (l : Literal ℕ) (M : XTrail) :
    XTrail.reasonIds (.decision l :: M) = XTrail.reasonIds M := rfl

@[simp] theorem XTrail.reasonIds_implied (l : Literal ℕ) (r : ℕ) (M : XTrail) :
    XTrail.reasonIds (.implied l r :: M) = r :: XTrail.reasonIds M := rfl

theorem XTrail.reasonIds_append (M N : XTrail) :
    XTrail.reasonIds (M ++ N) = XTrail.reasonIds M ++ XTrail.reasonIds N :=
  List.filterMap_append

/-- The negation is injective. -/
theorem negate_inj {l l' : Literal ℕ} (h : l.negate = l'.negate) : l = l' := by
  simpa using congrArg Std.Internal.Sat.Literal.negate h

theorem mem_lits_cons {e : Entry} {M : Trail} {y : Literal ℕ} :
    y ∈ Trail.lits (e :: M) ↔ y = e.lit ∨ y ∈ Trail.lits M := by
  simp [Trail.lits]

/-- If the negation of a literal is on the trail, its variable occurs in the trail. -/
theorem Trail.mem_vars_of_negate_mem {M : Trail} {l : Literal ℕ}
    (h : l.negate ∈ Trail.lits M) : l.1 ∈ Trail.vars M := by
  simpa [Std.Internal.Sat.Literal.negate] using Trail.mem_vars_of_mem_lits h

/-- On a trail assigning each variable once, a literal is determined by its variable. -/
theorem eq_of_mem_lits {M : Trail} (hM : (Trail.vars M).Nodup) {a b : Literal ℕ}
    (ha : a ∈ Trail.lits M) (hb : b ∈ Trail.lits M) (h : a.1 = b.1) : a = b :=
  List.inj_on_of_nodup_map (by
    simpa only [Trail.lits, Trail.vars, List.map_map, Function.comp_def, Entry.var] using hM)
    ha hb h

/-- The trail split at a decision, the current level first. -/
theorem trail_level (N M₀ : XTrail) (d : Literal ℕ) :
    XTrail.trail (N ++ XEntry.decision d :: M₀) =
      (XTrail.trail N ++ [⟨d, true⟩]) ++ XTrail.trail M₀ := by
  simp

/-! ### The trail as arrays -/

/-- The variable of a literal is its key halved. -/
theorem litCode_div_two (l : Literal ℕ) : litCode l / 2 = l.1 :=
  congrArg Prod.fst (litOfKey_litCode l)

/-- **The solver's trail as two arrays**, oldest first: the code of each literal (`litCode`), and
the code of the reason of each entry (`Cslib.Algorithms.Lean.CDCL.XEntry.rsnCode`). Codes in the
scalar range of Lean's runtime are unboxed, so an entry makes no object; `push` and `shrink` write
the arrays in place when they are not shared (and `push` has room), and grow or copy them
otherwise. Backjumping pops the entries undone. The trail read back as a list of entries, newest
first, is `Cslib.Algorithms.Lean.CDCL.ATrail.toX`, on which the invariants are stated. -/
structure ATrail where
  /-- The codes of the literals, oldest first. -/
  lits : Array ℕ
  /-- The codes of the reasons, oldest first. -/
  rsns : Array ℕ
  size_eq : lits.size = rsns.size

namespace ATrail

/-- The number of entries. -/
def size (T : ATrail) : ℕ := T.lits.size

/-- The empty trail. -/
def empty : ATrail := ⟨#[], #[], rfl⟩

/-- The literal at position `i`. -/
@[inline] def lit (T : ATrail) (i : ℕ) : Literal ℕ := litOfKey (T.lits.getD i 0)

/-- The entry at position `i`. -/
def entry (T : ATrail) (i : ℕ) : XEntry :=
  match T.rsns.getD i 0 with
  | 0 => .decision (T.lit i)
  | r + 1 => .implied (T.lit i) r

/-- **The entries at positions `lo` to `lo + k - 1`**, newest first. -/
def seg (T : ATrail) (lo : ℕ) : ℕ → XTrail
  | 0 => []
  | k + 1 => T.entry (lo + k) :: T.seg lo k

/-- **The trail read back** as a list of entries, newest first. -/
def toX (T : ATrail) : XTrail := T.seg 0 T.size

/-- Adding an entry, given by the code of its literal and of its reason. -/
@[inline] def push (T : ATrail) (c r : ℕ) : ATrail :=
  ⟨T.lits.push c, T.rsns.push r, by simp [T.size_eq]⟩

/-- Popping `k` elements, in place if the array is not shared. Unlike `Array.shrink`, whose body is
not exposed, the kernel can unfold it, so that `decide +kernel` runs the solver. -/
def popN {α : Type} : ℕ → Array α → Array α
  | 0, a => a
  | k + 1, a => popN k a.pop

theorem size_popN {α : Type} : ∀ (k : ℕ) (a : Array α), (popN k a).size = a.size - k
  | 0, _ => rfl
  | k + 1, a => by
    rw [popN, size_popN k, Array.size_pop]
    omega

private theorem getD_popN : ∀ (k : ℕ) (a : Array ℕ) {i : ℕ}, i < a.size - k →
    (popN k a).getD i 0 = a.getD i 0
  | 0, _, _, _ => rfl
  | k + 1, a, i, h => by
    rw [popN, getD_popN k a.pop (by simp; omega), Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, Array.getElem?_pop]
    simp [show i < a.size - 1 by omega]

theorem popN_size {α : Type} (a : Array α) : popN a.size a = #[] :=
  Array.ext (by simp [size_popN]) fun _ h₁ _ => by simp [size_popN] at h₁

/-- Keeping the first `q` entries, by popping the others, in place if the arrays are not
shared. -/
@[inline] def shrink (T : ATrail) (q : ℕ) : ATrail :=
  ⟨popN (T.lits.size - q) T.lits, popN (T.lits.size - q) T.rsns, by
    simp only [size_popN, T.size_eq]⟩

/-- **A loop down the positions** `lo + k - 1` to `lo`, newest first, reading the codes of each
entry: the fold of the entries `T.seg lo k` (`ATrail.foldDown_eq`). -/
@[specialize] def foldDown {β : Type} (T : ATrail) (f : β → ℕ → ℕ → β) (lo : ℕ) : ℕ → β → β
  | 0, b => b
  | k + 1, b => T.foldDown f lo k (f b (T.lits.getD (lo + k) 0) (T.rsns.getD (lo + k) 0))

/-- **A loop up the positions** `lo` to `lo + k - 1`, oldest first, reading the codes of each entry:
the right fold of the entries `T.seg lo k` (`ATrail.foldUp_eq`). -/
@[specialize] def foldUp {β : Type} (T : ATrail) (f : β → ℕ → ℕ → β) : ℕ → ℕ → β → β
  | _, 0, b => b
  | lo, k + 1, b => T.foldUp f (lo + 1) k (f b (T.lits.getD lo 0) (T.rsns.getD lo 0))

theorem entry_lit (T : ATrail) (i : ℕ) : (T.entry i).lit = T.lit i := by
  cases h : T.rsns.getD i 0 <;> simp [entry, h, XEntry.lit]

theorem litCode_entry_lit (T : ATrail) (i : ℕ) : litCode (T.entry i).lit = T.lits.getD i 0 := by
  rw [entry_lit, lit, litCode_litOfKey]

theorem rsnCode_entry (T : ATrail) (i : ℕ) : (T.entry i).rsnCode = T.rsns.getD i 0 := by
  cases h : T.rsns.getD i 0 <;> simp [entry, h, XEntry.rsnCode]

theorem entry_of_rsn_zero {T : ATrail} {i : ℕ} (h : T.rsns.getD i 0 = 0) :
    T.entry i = .decision (T.lit i) := by simp [entry, h]

theorem entry_of_rsn_succ {T : ATrail} {i r : ℕ} (h : T.rsns.getD i 0 = r + 1) :
    T.entry i = .implied (T.lit i) r := by simp [entry, h]

theorem isDecision_entry (T : ATrail) (i : ℕ) :
    (T.entry i).isDecision = (T.rsns.getD i 0 == 0) := by
  cases h : T.rsns.getD i 0 <;> simp [entry, h, XEntry.isDecision]

/-- The entry at a position holding the codes of `e` is `e`. -/
theorem entry_eq_of {T : ATrail} {i : ℕ} {e : XEntry} (hl : T.lits.getD i 0 = litCode e.lit)
    (hr : T.rsns.getD i 0 = e.rsnCode) : T.entry i = e := by
  cases e <;> simp only [entry, lit, hl, hr, XEntry.rsnCode, XEntry.lit, litOfKey_litCode]

/-- Two trails with the same codes at a position have the same entry there. -/
theorem entry_congr {T T' : ATrail} {i : ℕ} (hl : T'.lits.getD i 0 = T.lits.getD i 0)
    (hr : T'.rsns.getD i 0 = T.rsns.getD i 0) : T'.entry i = T.entry i := by
  simp only [entry, lit, hl, hr]

@[simp] theorem seg_zero (T : ATrail) (lo : ℕ) : T.seg lo 0 = [] := rfl

theorem seg_succ (T : ATrail) (lo k : ℕ) : T.seg lo (k + 1) = T.entry (lo + k) :: T.seg lo k :=
  rfl

@[simp] theorem length_seg (T : ATrail) (lo : ℕ) : ∀ k, (T.seg lo k).length = k
  | 0 => rfl
  | k + 1 => by simp [seg_succ, length_seg T lo k]

/-- **Cutting a segment**: the newer `b` entries, then the older `a`. -/
theorem seg_add (T : ATrail) (lo a : ℕ) : ∀ b, T.seg lo (a + b) = T.seg (lo + a) b ++ T.seg lo a
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc, seg_succ, seg_add T lo a b, seg_succ, Nat.add_assoc, List.cons_append]

theorem seg_succ_bottom (T : ATrail) (lo k : ℕ) :
    T.seg lo (k + 1) = T.seg (lo + 1) k ++ [T.entry lo] :=
  Nat.add_comm 1 k ▸ T.seg_add lo 1 k

/-- Splitting the half-open segment `[lo, hi)` at a decision entry at index `p`. -/
theorem seg_split_decision (T : ATrail) {lo p hi : ℕ} (h₁ : lo ≤ p) (h₂ : p < hi)
    (hd : T.rsns.getD p 0 = 0) :
    T.seg lo (hi - lo) =
      T.seg (p + 1) (hi - (p + 1)) ++ .decision (T.lit p) :: T.seg lo (p - lo) := by
  have hsplit := T.seg_add lo (p + 1 - lo) (hi - (p + 1))
  rw [Nat.add_sub_cancel' (by omega : lo ≤ p + 1),
    show p + 1 - lo + (hi - (p + 1)) = hi - lo by omega,
    show p + 1 - lo = (p - lo) + 1 by omega, seg_succ, Nat.add_sub_cancel' h₁,
    entry_of_rsn_zero hd] at hsplit
  exact hsplit

theorem mem_seg {T : ATrail} {lo k : ℕ} {x : XEntry} :
    x ∈ T.seg lo k ↔ ∃ i, lo ≤ i ∧ i < lo + k ∧ T.entry i = x := by
  induction k with
  | zero =>
    simp only [seg_zero, List.not_mem_nil, false_iff, not_exists]
    omega
  | succ k ih =>
    rw [seg_succ, List.mem_cons, ih]
    grind

/-- Segments of two trails agreeing on their positions are equal. -/
theorem seg_congr {T T' : ATrail} {lo : ℕ} : ∀ {k : ℕ},
    (∀ i, lo ≤ i → i < lo + k → T'.entry i = T.entry i) → T'.seg lo k = T.seg lo k
  | 0, _ => rfl
  | k + 1, h => by
    rw [seg_succ, seg_succ, h _ (by omega) (by omega), seg_congr fun i h₁ h₂ => h i h₁ (by omega)]

theorem foldDown_eq {β : Type} (T : ATrail) (f : β → ℕ → ℕ → β) (lo : ℕ) :
    ∀ (k : ℕ) (b : β),
      T.foldDown f lo k b = (T.seg lo k).foldl (fun b e => f b (litCode e.lit) e.rsnCode) b
  | 0, _ => rfl
  | k + 1, b => by
    rw [foldDown, foldDown_eq T f lo k, seg_succ, List.foldl_cons, litCode_entry_lit,
      rsnCode_entry]

theorem foldUp_eq {β : Type} (T : ATrail) (f : β → ℕ → ℕ → β) :
    ∀ (lo k : ℕ) (b : β),
      T.foldUp f lo k b = (T.seg lo k).foldr (fun e b => f b (litCode e.lit) e.rsnCode) b
  | _, 0, _ => rfl
  | lo, k + 1, b => by
    rw [foldUp, foldUp_eq T f (lo + 1) k, seg_succ_bottom, List.foldr_append, List.foldr_cons,
      List.foldr_nil, litCode_entry_lit, rsnCode_entry]

@[simp] theorem size_push (T : ATrail) (c r : ℕ) : (T.push c r).size = T.size + 1 :=
  Array.size_push ..

theorem entry_push_lt (T : ATrail) {c r i : ℕ} (h : i < T.size) :
    (T.push c r).entry i = T.entry i := by
  have hl : i < T.lits.size := h
  have hr : i < T.rsns.size := T.size_eq ▸ h
  refine entry_congr ?_ ?_ <;>
    simp [push, Array.getD_eq_getD_getElem?, Array.getElem?_push, hl, hr, Nat.ne_of_lt]

theorem entry_push_size (T : ATrail) (e : XEntry) :
    (T.push (litCode e.lit) e.rsnCode).entry T.size = e :=
  entry_eq_of (by simp [push, size]) (by simp [push, size, T.size_eq])

/-- **Pushing an entry** puts it at the head of the trail read back. -/
theorem toX_push (T : ATrail) (e : XEntry) :
    (T.push (litCode e.lit) e.rsnCode).toX = e :: T.toX := by
  rw [toX, size_push, seg_succ, Nat.zero_add, entry_push_size, toX]
  exact congrArg _ (seg_congr fun i _ h => T.entry_push_lt (by omega))

@[simp] theorem size_shrink (T : ATrail) (q : ℕ) : (T.shrink q).size = min q T.size := by
  simp only [shrink, size, size_popN]
  omega

/-- **Popping down to `q` entries** keeps the oldest `q`. -/
theorem toX_shrink (T : ATrail) {q : ℕ} (h : q ≤ T.size) : (T.shrink q).toX = T.seg 0 q := by
  rw [toX, size_shrink, Nat.min_eq_left h]
  refine seg_congr fun i _ hi =>
    entry_congr (getD_popN _ _ (by simp only [size] at h; omega)) ?_
  dsimp only [shrink]
  exact getD_popN _ _ (by simp only [size, T.size_eq] at h ⊢; omega)

@[simp] theorem length_toX (T : ATrail) : T.toX.length = T.size := length_seg ..

@[simp] theorem toX_empty : ATrail.empty.toX = [] := rfl

theorem mem_toX {T : ATrail} {x : XEntry} : x ∈ T.toX ↔ ∃ i < T.size, T.entry i = x := by
  simpa [toX] using mem_seg (T := T) (lo := 0) (k := T.size) (x := x)

/-- The reason code (`0` or `r + 1`) of `v` among the entries below position `p`, looked up in
constant time through the hint array `vpos` (`vpos[v]` giving a candidate position). Whatever
`vpos` holds, a non-zero answer `r + 1` certifies an implied entry on `v` with reason `r` in
`T.seg 0 p` (`ATrail.mem_seg_of_reasonAt`). -/
@[inline] def reasonAt (T : ATrail) (vpos : Array ℕ) (p v : ℕ) : ℕ :=
  let i := vpos.getD v 0
  if i < p && T.lits.getD i 0 / 2 == v then T.rsns.getD i 0 else 0

theorem mem_seg_of_reasonAt (T : ATrail) (vpos : Array ℕ) {p v r : ℕ}
    (h : T.reasonAt vpos p v = r + 1) : ∃ b, XEntry.implied (v, b) r ∈ T.seg 0 p := by
  simp only [reasonAt] at h
  split at h
  · rename_i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    exact ⟨(T.lit (vpos.getD v 0)).2, mem_seg.2 ⟨vpos.getD v 0, Nat.zero_le _, by omega,
      (entry_of_rsn_succ h).trans (congrArg (XEntry.implied · r) (Prod.ext hi.2 rfl))⟩⟩
  · simp at h

/-- `XTrail.reasonIds` read directly from the `rsns` array of the trail without allocating an
`XTrail` list (`ATrail.reasonIds_eq`). -/
def reasonIds (T : ATrail) : List ℕ :=
  T.foldUp (fun acc _ r => if r == 0 then acc else (r - 1) :: acc) 0 T.size []

theorem reasonIds_eq (T : ATrail) : T.reasonIds = XTrail.reasonIds T.toX := by
  rw [reasonIds, foldUp_eq, toX]
  generalize T.seg 0 T.size = M
  induction M with
  | nil => rfl
  | cons e M ih =>
    rw [List.foldr_cons, ih]
    cases e <;> simp [XEntry.rsnCode]

/-- **The current level read back**: the entries above position `p`, then the decision at `p`. -/
def level (T : ATrail) (p : ℕ) : Trail :=
  XTrail.trail (T.seg (p + 1) (T.size - (p + 1))) ++ [⟨T.lit p, true⟩]

end ATrail

/-! ### Reason invariants and root entailment -/

/-- Every implied literal of the trail has a reason clause in the log, containing it, whose other
literals are false further down the trail; decisions have no reason. -/
inductive Reasons (log : LRATLog φ) : XTrail → Prop
  | nil : Reasons log []
  | decision {M : XTrail} (l : Literal ℕ) : Reasons log M → Reasons log (.decision l :: M)
  | implied {M : XTrail} (l : Literal ℕ) (r : ℕ) {R : Clause ℕ} : Reasons log M →
      log.clause? r = some R → l ∈ R →
      (∀ l' ∈ R, l' ≠ l → l'.negate ∈ Trail.lits (XTrail.trail M)) →
      Reasons log (.implied l r :: M)

theorem Reasons.mono {log log' : LRATLog φ} (hext : log.Extends log') :
    ∀ {M : XTrail}, Reasons log M → Reasons log' M
  | _, .nil => .nil
  | _, .decision l h => .decision l (h.mono hext)
  | _, .implied l r h hr hl hfalse => .implied l r (h.mono hext) (hext _ _ hr) hl hfalse

theorem Reasons.tail {log : LRATLog φ} {x : XEntry} {M : XTrail} :
    Reasons log (x :: M) → Reasons log M
  | .decision _ h | .implied _ _ h _ _ _ => h

/-- The reason of an implied literal at the head of a trail. -/
theorem Reasons.reason {log : LRATLog φ} {l : Literal ℕ} {r : ℕ} {M : XTrail} {R : Clause ℕ} :
    Reasons log (.implied l r :: M) → log.clause? r = some R →
      l ∈ R ∧ ∀ l' ∈ R, l' ≠ l → l'.negate ∈ Trail.lits (XTrail.trail M)
  | .implied _ _ _ hr hl hfalse, hR => by
    cases hR.symm.trans hr
    exact ⟨hl, hfalse⟩

/-- An implied literal at the head of a trail has a reason. -/
theorem Reasons.isSome {log : LRATLog φ} {l : Literal ℕ} {r : ℕ} {M : XTrail} :
    Reasons log (.implied l r :: M) → (log.clause? r).isSome
  | .implied _ _ _ hr _ _ => by simp [hr]

theorem Reasons.append_right {log : LRATLog φ} :
    ∀ {N M : XTrail}, Reasons log (N ++ M) → Reasons log M
  | [], _, h => h
  | _ :: _, _, h => h.tail.append_right

/-- The reasons of a trail are numbers of the log, so below its next number. -/
theorem Reasons.lt_next {log : LRATLog φ} :
    ∀ {M : XTrail}, Reasons log M → ∀ r ∈ XTrail.reasonIds M, r < log.next
  | _, .nil, _, hr => by simp at hr
  | _, .decision _ h, r, hr => h.lt_next r hr
  | _, .implied _ _ h hr _ _, r', hr' =>
    (List.mem_cons.1 hr').elim (· ▸ LRATLog.lt_next_of_clause? hr) (h.lt_next r')

/-- Deleting clauses other than the reasons keeps the reasons. -/
theorem Reasons.delete {log : LRATLog φ} {ids : List ℕ} :
    ∀ {M : XTrail}, Reasons log M → (∀ r ∈ XTrail.reasonIds M, r ∉ ids) →
      Reasons (log.delete ids) M
  | _, .nil, _ => .nil
  | _, .decision l h, hids => .decision l (h.delete hids)
  | _, .implied l r h hr hl hfalse, hids =>
    .implied l r (h.delete fun r' h' => hids r' (by simp [h']))
      ((LRATLog.clause?_delete (hids r (by simp))).trans hr) hl hfalse

/-- **The reasons make the root true in partial models**: on a trail without decisions, every
partial model of numbered clauses containing the reasons makes every literal of the trail true. -/
theorem Reasons.psat_of_no_decision {log : LRATLog φ} {db : List (ℕ × Clause ℕ)}
    (hdb : ∀ e ∈ db, log.clause? e.1 = some e.2) {ρ : ℕ → Option Bool}
    (hρ : ∀ e ∈ db, PSat ρ e.2) {M : XTrail} (h : Reasons log M)
    (hnodec : ∀ x ∈ M, x.entry.decision = false)
    (hR : ∀ r ∈ XTrail.reasonIds M, ∃ R, (r, R) ∈ db) :
    ∀ l ∈ Trail.lits (XTrail.trail M), ρ l.1 = some l.2 := by
  induction h with
  | nil => simp [Trail.lits]
  | decision _ _ _ => exact absurd (hnodec _ List.mem_cons_self) (by simp)
  | @implied M l r R _ hr _ hfalse ih =>
    have ih' := ih (fun x hx => hnodec x (List.mem_cons_of_mem _ hx))
      fun r' hr' => hR r' (by simp [hr'])
    intro l' hl'
    rcases mem_lits_cons.1 hl' with rfl | hl'
    · obtain ⟨R', hR'⟩ := hR r (by simp)
      cases (hdb _ hR').symm.trans hr
      obtain ⟨z, hz, hzρ⟩ := hρ _ hR'
      exact by_contra fun hne => by
        simpa [Std.Internal.Sat.Literal.negate, hzρ] using
          ih' _ (hfalse z hz fun h => hne (h ▸ hzρ))
    · exact ih' l' hl'

/-- **The reasons entail the root**: on a trail without decisions, in every model of numbered
clauses containing the reasons, every literal holds. The total assignment `σ` is the partial
assignment `fun v => some (σ v)`, so this is `Reasons.psat_of_no_decision`. -/
theorem Reasons.eval_of_no_decision {log : LRATLog φ} {db : List (ℕ × Clause ℕ)}
    (hdb : ∀ e ∈ db, log.clause? e.1 = some e.2) {σ : ℕ → Bool}
    (hσ : ∀ e ∈ db, e.2.eval σ = true) {M : XTrail} (h : Reasons log M)
    (hnodec : ∀ x ∈ M, x.entry.decision = false)
    (hR : ∀ r ∈ XTrail.reasonIds M, ∃ R, (r, R) ∈ db) :
    ∀ l ∈ Trail.lits (XTrail.trail M), Literal.eval σ l = true := fun l hl => by
  simpa using Reasons.psat_of_no_decision (ρ := fun v => some (σ v)) hdb (fun e he =>
    let ⟨z, hz, hzσ⟩ := (Clause.eval_eq_true_iff σ e.2).1 (hσ e he)
    ⟨z, hz, by simp [hzσ]⟩) h hnodec hR l hl

end Cslib.Algorithms.Lean.CDCL
