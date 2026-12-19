/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.Exec.Trail

/-! # Decision-level navigation: roots, splits, and backjump cuts

Root-level extraction (`XTrail.root`, `ATrail.rootPos`), newest-decision trail splitting (`Split`,
`XTrail.split`, `ATrail.newestDecision`, `ATrail.IsNewest`, `ATrail.splitAt`), and unmarked-level
backjump dropping (`XTrail.dropLevels`, `ATrail.cutPos`) with array read-back lemmas.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL

private theorem ATrail.seg_no_decision {T : ATrail} {lo k : ℕ}
    (h : ∀ j, lo ≤ j → j < lo + k → T.rsns.getD j 0 ≠ 0) :
    ∀ x ∈ T.seg lo k, x.entry.decision = false := by
  intro x hx
  obtain ⟨j, hj₁, hj₂, rfl⟩ := ATrail.mem_seg.1 hx
  rw [← XEntry.isDecision_eq, ATrail.isDecision_entry]
  exact beq_false_of_ne (h j hj₁ hj₂)

private theorem ATrail.seg_zero_split_decision (T : ATrail) {p hi : ℕ} (h : p < hi)
    (hd : T.rsns.getD p 0 = 0) :
    T.seg 0 hi = T.seg (p + 1) (hi - (p + 1)) ++ .decision (T.lit p) :: T.seg 0 p := by
  simpa using T.seg_split_decision (Nat.zero_le p) h hd

/-! ### Trail root -/

/-- The root of a trail, in one tail-recursive pass from the newest entry: `acc` is the part below
the oldest decision seen so far, or the whole trail if there is none. -/
def XTrail.rootGo : XTrail → XTrail → XTrail
  | acc, [] => acc
  | acc, x :: M => XTrail.rootGo (if x.entry.decision then M else acc) M

/-- **The root of a trail**: the part below its oldest decision, the literals implied without any
decision. It is found in one tail-recursive pass over the trail. -/
def XTrail.root (M : XTrail) : XTrail := XTrail.rootGo M M

theorem XTrail.rootGo_eq : ∀ (M acc : XTrail),
    XTrail.rootGo acc M = if M.any (·.entry.decision) then XTrail.root M else acc
  | [], _ => rfl
  | x :: M, acc => by
    have h : XTrail.root (x :: M) =
        XTrail.rootGo (if x.entry.decision then M else x :: M) M := rfl
    rw [rootGo, h, XTrail.rootGo_eq M, XTrail.rootGo_eq M]
    by_cases hM : M.any (·.entry.decision) <;> by_cases hx : x.entry.decision <;> simp [hM, hx]

theorem XTrail.root_cons (x : XEntry) (M : XTrail) :
    XTrail.root (x :: M) = if M.any (·.entry.decision) then XTrail.root M
      else if x.entry.decision then M else x :: M := by
  rw [root, rootGo, XTrail.rootGo_eq]

private theorem XTrail.root_spec (M : XTrail) :
    (∀ x ∈ XTrail.root M, x.entry.decision = false) ∧
    (XTrail.root M = M ∨ ∃ N d, M = N ++ .decision d :: XTrail.root M) := by
  induction M with
  | nil => exact ⟨by simp [root, rootGo], .inl rfl⟩
  | cons x M ih =>
    rw [root_cons]
    split
    · rename_i hM
      refine ⟨ih.1, .inr ?_⟩
      rcases ih.2 with h | ⟨N, d, hN⟩
      · obtain ⟨y, hy, hyd⟩ := List.any_eq_true.1 hM
        exact absurd (ih.1 y (h.symm ▸ hy)) (by simp [hyd])
      · exact ⟨x :: N, d, by rw [List.cons_append, ← hN]⟩
    · rename_i hM
      have hM' : ∀ y ∈ M, y.entry.decision = false := by
        simpa [List.any_eq_false] using hM
      cases x with
      | decision d => exact ⟨hM', .inr ⟨[], d, rfl⟩⟩
      | implied _ _ =>
        exact ⟨fun y hy => (List.mem_cons.1 hy).elim (· ▸ rfl) (hM' y), .inl rfl⟩

theorem XTrail.root_no_decision (M : XTrail) : ∀ x ∈ XTrail.root M, x.entry.decision = false :=
  (XTrail.root_spec M).1

theorem XTrail.root_suffix (M : XTrail) : ∃ A, M = A ++ XTrail.root M :=
  (XTrail.root_spec M).2.elim (fun h => ⟨[], h.symm⟩) fun ⟨N, d, h⟩ =>
    ⟨N ++ [.decision d], by simpa using h⟩

/-- The root is the whole trail, or the part below a decision. -/
theorem XTrail.root_split (M : XTrail) : XTrail.root M = M ∨
    ∃ N d, XTrail.trail M = N ++ ⟨d, true⟩ :: XTrail.trail (XTrail.root M) :=
  (XTrail.root_spec M).2.imp id fun ⟨N, d, h⟩ =>
    ⟨XTrail.trail N, d, by conv_lhs => rw [h]; simp⟩

theorem XTrail.root_of_no_decision (M : XTrail) (h : ∀ x ∈ M, x.entry.decision = false) :
    XTrail.root M = M :=
  (XTrail.root_spec M).2.resolve_right fun ⟨_, _, hM⟩ =>
    absurd (h _ (hM ▸ List.mem_append_right _ List.mem_cons_self)) (by simp)

theorem XTrail.root_root (M : XTrail) : XTrail.root (XTrail.root M) = XTrail.root M :=
  XTrail.root_of_no_decision _ (XTrail.root_no_decision M)

/-- Below a decision, the root is that of the trail below it. -/
theorem XTrail.root_append_decision (d : Literal ℕ) (K : XTrail) :
    ∀ J : XTrail, XTrail.root (J ++ .decision d :: K) = XTrail.root K
  | [] => by
    rw [List.nil_append, XTrail.root_cons]
    split
    · rfl
    · rename_i hK
      simpa using (XTrail.root_of_no_decision K (by simpa [List.any_eq_false] using hK)).symm
  | x :: J => by
    rw [List.cons_append, XTrail.root_cons, ite_eq_left_iff.2 fun h => absurd (by simp) h]
    exact XTrail.root_append_decision d K J

/-- The root only grows when an entry is added. -/
theorem XTrail.lits_root_cons {x : XEntry} {M : XTrail} {l : Literal ℕ}
    (h : l ∈ Trail.lits (XTrail.trail (XTrail.root M))) :
    l ∈ Trail.lits (XTrail.trail (XTrail.root (x :: M))) := by
  rw [XTrail.root_cons]
  split
  · exact h
  · rename_i hM
    rw [XTrail.root_of_no_decision M (by simpa [List.any_eq_false] using hM)] at h
    split
    · exact h
    · exact mem_lits_cons.2 (.inr h)

theorem XTrail.mem_reasonIds_root {M : XTrail} {r : ℕ} (h : r ∈ XTrail.reasonIds (XTrail.root M)) :
    r ∈ XTrail.reasonIds M := by
  obtain ⟨A, hA⟩ := XTrail.root_suffix M
  rw [hA, XTrail.reasonIds_append]
  exact List.mem_append_right _ h

namespace ATrail

/-- Scanning up from position `i`, through `k` positions: the first decision, or `i + k` if there
is none. -/
def firstDecGo (T : ATrail) : ℕ → ℕ → ℕ
  | i, 0 => i
  | i, k + 1 => if T.rsns.getD i 0 == 0 then i else T.firstDecGo (i + 1) k

/-- **The position of the oldest decision**, or the size of the trail if there is none: the
entries below it are the root of the trail (`ATrail.root_seg`). -/
def rootPos (T : ATrail) : ℕ := T.firstDecGo 0 T.size

theorem firstDecGo_spec (T : ATrail) : ∀ i k, i ≤ T.firstDecGo i k ∧ T.firstDecGo i k ≤ i + k ∧
    (∀ j, i ≤ j → j < T.firstDecGo i k → T.rsns.getD j 0 ≠ 0) ∧
    (T.firstDecGo i k < i + k → T.rsns.getD (T.firstDecGo i k) 0 = 0)
  | i, 0 => ⟨le_rfl, le_rfl, fun _ h₁ h₂ => absurd h₂ (Nat.not_lt.2 h₁),
      fun h => absurd h (Nat.lt_irrefl _)⟩
  | i, k + 1 => by
    unfold firstDecGo
    split
    · rename_i h
      exact ⟨le_rfl, by omega, fun _ _ _ => by omega, fun _ => by simpa using h⟩
    · rename_i h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := T.firstDecGo_spec (i + 1) k
      exact ⟨by omega, by omega,
        fun j hj₁ hj₂ => if hji : j = i then by simpa [hji] using h else h₃ j (by omega) hj₂,
        fun hl => h₄ (by omega)⟩

/-- **The root of the trail read back** is the part below the oldest decision. -/
theorem root_seg (T : ATrail) (k : ℕ) : XTrail.root (T.seg 0 k) = T.seg 0 (T.firstDecGo 0 k) := by
  obtain ⟨-, h₂, h₃, h₄⟩ := T.firstDecGo_spec 0 k
  set p := T.firstDecGo 0 k
  have hroot : XTrail.root (T.seg 0 p) = T.seg 0 p :=
    XTrail.root_of_no_decision _ (ATrail.seg_no_decision fun j hj₁ hj₂ => h₃ j hj₁ (by omega))
  by_cases hlt : p < k
  · rw [T.seg_zero_split_decision hlt (h₄ (by omega)), XTrail.root_append_decision, hroot]
  · have heq : k = p := by omega
    rwa [heq]

theorem rootPos_le (T : ATrail) : T.rootPos ≤ T.size :=
  Nat.zero_add T.size ▸ (T.firstDecGo_spec 0 T.size).2.1

end ATrail

/-! ### Splitting at the newest decision -/

/-- A trail split at its newest decision: the implied literals above it, the decision, and the
trail below it. -/
structure Split where
  /-- The implied literals above the decision. -/
  above : XTrail
  /-- The decision literal. -/
  decision : Literal ℕ
  /-- The trail below the decision. -/
  below : XTrail

/-- The split of a trail at its newest decision, if it has one. -/
def XTrail.split : XTrail → Option Split
  | [] => none
  | .decision l :: M => some ⟨[], l, M⟩
  | .implied l r :: M =>
    (XTrail.split M).map fun s => ⟨.implied l r :: s.above, s.decision, s.below⟩

theorem XTrail.split_eq_none :
    ∀ {M : XTrail}, XTrail.split M = none → ∀ x ∈ M, x.entry.decision = false
  | [], _, _, hx => by simp at hx
  | .decision _ :: _, h, _, _ => by simp [XTrail.split] at h
  | .implied _ _ :: _, h, _, hx =>
    (List.mem_cons.1 hx).elim (· ▸ rfl)
      (XTrail.split_eq_none (by simpa [XTrail.split] using h) _)

theorem XTrail.split_eq_some : ∀ {M : XTrail} {s : Split}, XTrail.split M = some s →
    M = s.above ++ .decision s.decision :: s.below ∧ ∀ x ∈ s.above, x.entry.decision = false
  | [], _, h => by simp [XTrail.split] at h
  | .decision _ :: _, _, h => by
    cases h
    exact ⟨rfl, by simp⟩
  | .implied _ _ :: _, _, h => by
    obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hM, habove⟩ := XTrail.split_eq_some hs'
    exact ⟨by simp [hM], fun y hy => (List.mem_cons.1 hy).elim (· ▸ rfl) (habove y)⟩

private theorem XTrail.split_of_no_decision :
    ∀ {M : XTrail}, (∀ x ∈ M, x.entry.decision = false) → XTrail.split M = none
  | [], _ => rfl
  | .decision _ :: _, h => absurd (h _ List.mem_cons_self) (by simp)
  | .implied _ _ :: _, h => by
    simp [XTrail.split, XTrail.split_of_no_decision fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem XTrail.split_append_decision {M : XTrail} {d : Literal ℕ} :
    ∀ {N : XTrail}, (∀ x ∈ N, x.entry.decision = false) →
      XTrail.split (N ++ .decision d :: M) = some ⟨N, d, M⟩
  | [], _ => rfl
  | .decision _ :: _, h => absurd (h _ List.mem_cons_self) (by simp)
  | .implied _ _ :: _, h => by
    simp [XTrail.split, XTrail.split_append_decision fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem XTrail.trail_of_split {M : XTrail} {sp : Split} (hsp : XTrail.split M = some sp) :
    XTrail.trail M = XTrail.trail sp.above ++ ⟨sp.decision, true⟩ :: XTrail.trail sp.below := by
  rw [(XTrail.split_eq_some hsp).1]
  simp

theorem XTrail.falsifies_of_split {M : XTrail} {sp : Split} (hsp : XTrail.split M = some sp)
    {c : Clause ℕ} (hconf : Trail.Falsifies (XTrail.trail M) c) :
    Trail.Falsifies (XTrail.trail (sp.above ++ XEntry.decision sp.decision :: sp.below)) c := by
  rwa [← (XTrail.split_eq_some hsp).1]

/-- A clause false on the trail but not below its newest decision has a literal false at the
current level. -/
theorem exists_cur {A B : Trail} {d : Literal ℕ} {c : Clause ℕ}
    (hconf : Trail.Falsifies (A ++ ⟨d, true⟩ :: B) c) (hnb : ¬ Trail.Falsifies B c) :
    ∃ y ∈ c, y.negate ∈ Trail.lits (A ++ [⟨d, true⟩]) := by
  by_contra hne
  push Not at hne
  exact hnb fun y hy => (List.mem_append.1 (lits_append .. ▸
    (show A ++ ⟨d, true⟩ :: B = (A ++ [⟨d, true⟩]) ++ B by simp) ▸ hconf y hy)).resolve_left
    (hne y hy)

namespace ATrail

/-- **The newest decision** among the first `k` positions, found by scanning down from `k - 1`. -/
def newestDecision (T : ATrail) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => if T.rsns.getD k 0 == 0 then some k else T.newestDecision k

/-- Position `p` holds the newest decision of the trail. -/
structure IsNewest (T : ATrail) (p : ℕ) : Prop where
  lt : p < T.size
  decision : T.rsns.getD p 0 = 0
  above : ∀ j, p < j → j < T.size → T.rsns.getD j 0 ≠ 0

/-- The split of the trail at the position `p` of its newest decision, read back. It appears only
in statements: the solver reads the arrays. -/
def splitAt (T : ATrail) (p : ℕ) : Split := ⟨T.seg (p + 1) (T.size - (p + 1)), T.lit p, T.seg 0 p⟩

private theorem newestDecision_spec (T : ATrail) : ∀ k,
    match T.newestDecision k with
    | none => ∀ j < k, T.rsns.getD j 0 ≠ 0
    | some p => p < k ∧ T.rsns.getD p 0 = 0 ∧ ∀ j, p < j → j < k → T.rsns.getD j 0 ≠ 0
  | 0 => fun _ hj => absurd hj (Nat.not_lt_zero _)
  | k + 1 => by
    by_cases hk : T.rsns.getD k 0 = 0
    · simp only [newestDecision, hk, beq_self_eq_true, ↓reduceIte]
      exact ⟨by omega, trivial, fun _ _ _ => by omega⟩
    · simp only [newestDecision, beq_iff_eq, hk, ↓reduceIte]
      have ih := T.newestDecision_spec k
      cases h : T.newestDecision k with
      | none =>
        rw [h] at ih
        exact fun j hj => if hjk : j = k then hjk ▸ hk else ih j (by omega)
      | some p =>
        rw [h] at ih
        exact ⟨by omega, ih.2.1,
          fun j h₁ h₂ => if hjk : j = k then hjk ▸ hk else ih.2.2 j h₁ (by omega)⟩

theorem isNewest_of_newestDecision {T : ATrail} {p : ℕ} (h : T.newestDecision T.size = some p) :
    T.IsNewest p := by
  have hs := T.newestDecision_spec T.size
  rw [h] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2⟩

theorem IsNewest.split {T : ATrail} {p : ℕ} (h : T.IsNewest p) :
    XTrail.split T.toX = some (T.splitAt p) := by
  rw [toX, T.seg_zero_split_decision h.lt h.decision]
  exact XTrail.split_append_decision (ATrail.seg_no_decision fun j hj₁ hj₂ =>
    h.above j (by omega) (by omega))

theorem split_toX_none {T : ATrail} (h : T.newestDecision T.size = none) :
    XTrail.split T.toX = none := by
  have hs := T.newestDecision_spec T.size
  rw [h] at hs
  exact XTrail.split_of_no_decision (ATrail.seg_no_decision fun j _ hj₂ => hs j (by omega))

end ATrail

/-! ### Dropping unmarked levels for backjumping -/

/-- Walking down the trail for `XTrail.dropLevels`: `acc` holds the entries of the current level
seen so far, newest last, and `hit` whether one of them is marked. At a decision, the level is
dropped if neither it nor its entries are marked, and otherwise kept with everything below; at the
bottom, the entries left are the root level, which is kept. -/
def XTrail.dropLevelsGo (marked : ℕ → Bool) : XTrail → Bool → XTrail → XTrail × XTrail
  | acc, _, [] => ([], acc.reverse)
  | acc, hit, x :: M =>
    match x with
    | .decision d =>
      if hit || marked d.1 then ([], acc.reverse ++ .decision d :: M)
      else
        let r := XTrail.dropLevelsGo marked [] false M
        (acc.reverse ++ .decision d :: r.1, r.2)
    | .implied l i => XTrail.dropLevelsGo marked (.implied l i :: acc) (hit || marked l.1) M

/-- **Dropping the newest levels** of the trail `M` none of whose variables is `marked`: the entries
dropped, and the trail kept. It reads the levels dropped and the first level kept, entry by
entry. -/
def XTrail.dropLevels (marked : ℕ → Bool) (M : XTrail) : XTrail × XTrail :=
  XTrail.dropLevelsGo marked [] false M

theorem XTrail.dropLevelsGo_spec (marked : ℕ → Bool) : ∀ (acc : XTrail) (hit : Bool) (M : XTrail),
    (∀ x ∈ acc, x.entry.decision = false) →
    hit = acc.any (fun x => marked x.entry.lit.1) →
    acc.reverse ++ M = (XTrail.dropLevelsGo marked acc hit M).1 ++
      (XTrail.dropLevelsGo marked acc hit M).2 ∧
    ((XTrail.dropLevelsGo marked acc hit M).1 = [] ∨
      ∃ J d, (XTrail.dropLevelsGo marked acc hit M).1 = J ++ [.decision d]) ∧
    (∀ x ∈ (XTrail.dropLevelsGo marked acc hit M).1, marked x.entry.lit.1 = false) ∧
    ((∀ x ∈ (XTrail.dropLevelsGo marked acc hit M).2, x.entry.decision = false) ∨
      ∃ N d M₀, (XTrail.dropLevelsGo marked acc hit M).2 = N ++ .decision d :: M₀ ∧
        (∀ x ∈ N, x.entry.decision = false) ∧
        (marked d.1 = true ∨ ∃ x ∈ N, marked x.entry.lit.1 = true))
  | acc, _, [], hacc, _ =>
    ⟨by simp [dropLevelsGo], .inl rfl, by simp [dropLevelsGo],
      .inl (by simpa [dropLevelsGo] using hacc)⟩
  | acc, hit, .decision d :: M, hacc, hhit => by
    simp only [dropLevelsGo]
    split
    · rename_i hm
      refine ⟨by simp, .inl rfl, by simp, .inr ⟨acc.reverse, d, M, rfl, by simpa using hacc, ?_⟩⟩
      exact (Bool.or_eq_true_iff.1 hm).elim (fun h =>
        let ⟨x, hx, hxm⟩ := List.any_eq_true.1 (hhit ▸ h)
        .inr ⟨x, List.mem_reverse.2 hx, hxm⟩) .inl
    · rename_i hm
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hm
      obtain ⟨ih₁, ih₂, ih₃, ih₄⟩ :=
        XTrail.dropLevelsGo_spec marked [] false M (by simp) (by simp)
      refine ⟨by simpa [List.append_assoc] using congrArg (acc.reverse ++ .decision d :: ·) ih₁,
        .inr (ih₂.elim (fun h => ⟨acc.reverse, d, by simp [h]⟩)
          fun ⟨J, d', h⟩ => ⟨acc.reverse ++ .decision d :: J, d', by simp [h]⟩),
        fun y hy => by
          rcases List.mem_append.1 hy with hy | hy
          · simpa only [Bool.not_eq_true] using
              List.any_eq_false.1 (hhit ▸ hm.1) y (List.mem_reverse.1 hy)
          · exact (List.mem_cons.1 hy).elim (· ▸ hm.2) (ih₃ y),
        ih₄⟩
  | acc, hit, .implied l i :: M, hacc, hhit => by
    simpa [dropLevelsGo] using XTrail.dropLevelsGo_spec marked (.implied l i :: acc)
      (hit || marked l.1) M
      (fun y hy => (List.mem_cons.1 hy).elim (· ▸ rfl) (hacc y))
      (by subst hhit; simp [XEntry.lit, Bool.or_comm])

/-- The entries dropped and the trail kept make up the trail; the entries dropped end with a
decision, if any, and none of their variables is marked; and the trail kept is the root, or its
newest level has a marked variable, in an implied entry or in the decision. -/
theorem XTrail.dropLevels_spec (marked : ℕ → Bool) (M : XTrail) :
    M = (XTrail.dropLevels marked M).1 ++ (XTrail.dropLevels marked M).2 ∧
    ((XTrail.dropLevels marked M).1 = [] ∨
      ∃ J d, (XTrail.dropLevels marked M).1 = J ++ [.decision d]) ∧
    (∀ x ∈ (XTrail.dropLevels marked M).1, marked x.entry.lit.1 = false) ∧
    ((∀ x ∈ (XTrail.dropLevels marked M).2, x.entry.decision = false) ∨
      ∃ N d M₀, (XTrail.dropLevels marked M).2 = N ++ .decision d :: M₀ ∧
        (∀ x ∈ N, x.entry.decision = false) ∧
        (marked d.1 = true ∨ ∃ x ∈ N, marked x.entry.lit.1 = true)) := by
  simpa [XTrail.dropLevels] using XTrail.dropLevelsGo_spec marked [] false M (by simp) (by simp)

namespace ATrail

/-- Scanning down for the backjump from position `i` (exclusive): `cut` is the lowest position of
the levels dropped so far, and `hit` whether the level being read has a `marked` variable. At a
decision, the scan stops if the level has a marked variable, its decision's included, and otherwise
the level is dropped. -/
def cutGo (T : ATrail) (marked : ℕ → Bool) : ℕ → ℕ → Bool → ℕ
  | 0, cut, _ => cut
  | i + 1, cut, hit =>
    if T.rsns.getD i 0 == 0 then
      if hit || marked (T.lits.getD i 0 / 2) then cut else T.cutGo marked i i false
    else T.cutGo marked i cut (hit || marked (T.lits.getD i 0 / 2))

/-- **The backjump point** below the decision at position `p`: the entries from it up are undone.
It is what `XTrail.dropLevels` finds on the trail below `p` read back
(`ATrail.dropLevels_seg`). -/
def cutPos (T : ATrail) (marked : ℕ → Bool) (p : ℕ) : ℕ := T.cutGo marked p p false

private theorem dropLevelsGo_seg (T : ATrail) (marked : ℕ → Bool) :
    ∀ (i cut : ℕ) (hit : Bool), i ≤ cut →
    T.cutGo marked i cut hit ≤ cut ∧
    XTrail.dropLevelsGo marked (T.seg i (cut - i)).reverse hit (T.seg 0 i) =
      (T.seg (T.cutGo marked i cut hit) (cut - T.cutGo marked i cut hit),
        T.seg 0 (T.cutGo marked i cut hit))
  | 0, cut, hit, _ => by simp [cutGo, XTrail.dropLevelsGo]
  | i + 1, cut, hit, hic => by
    have hv : (T.lit i).1 = T.lits.getD i 0 / 2 := rfl
    by_cases hd : T.rsns.getD i 0 = 0
    · rw [seg_succ, Nat.zero_add, entry_of_rsn_zero hd, XTrail.dropLevelsGo]
      simp only [cutGo, hd, beq_self_eq_true, ↓reduceIte, hv]
      by_cases hm : (hit || marked (T.lits.getD i 0 / 2)) = true
      · simp only [hm, ↓reduceIte, Nat.sub_self, seg_zero, List.reverse_reverse, le_rfl, true_and]
        rw [T.seg_zero_split_decision hic hd]
      · obtain ⟨h₁, h₂⟩ := T.dropLevelsGo_seg marked i i false le_rfl
        simp only [Nat.sub_self, seg_zero, List.reverse_nil] at h₂
        simp only [hm, Bool.false_eq_true, ↓reduceIte, h₂, List.reverse_reverse]
        exact ⟨by omega, by rw [T.seg_split_decision h₁ hic hd]⟩
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hd
      have hup : T.seg i (cut - i) = T.seg (i + 1) (cut - (i + 1)) ++ [T.entry i] := by
        rw [show cut - i = cut - (i + 1) + 1 by omega, seg_succ_bottom]
      rw [seg_succ, Nat.zero_add, entry_of_rsn_succ hr, XTrail.dropLevelsGo]
      simp only [cutGo, beq_iff_eq, hd, ↓reduceIte, hv]
      have := T.dropLevelsGo_seg marked i cut (hit || marked (T.lits.getD i 0 / 2)) (by omega)
      rw [hup, List.reverse_append, entry_of_rsn_succ hr] at this
      simpa [hv] using this

/-- **The backjump point read back**: `XTrail.dropLevels` on the trail below `p` drops the entries
from the backjump point to `p`, and keeps those below it. -/
theorem dropLevels_seg (T : ATrail) (marked : ℕ → Bool) (p : ℕ) :
    T.cutPos marked p ≤ p ∧ XTrail.dropLevels marked (T.seg 0 p) =
      (T.seg (T.cutPos marked p) (p - T.cutPos marked p), T.seg 0 (T.cutPos marked p)) := by
  simpa [XTrail.dropLevels, cutPos] using T.dropLevelsGo_seg marked p p false le_rfl

end ATrail

end Cslib.Algorithms.Lean.CDCL
