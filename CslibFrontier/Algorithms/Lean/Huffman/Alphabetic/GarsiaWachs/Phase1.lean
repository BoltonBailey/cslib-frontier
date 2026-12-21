/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.Basic

/-!
# Pure-List Phase 1 of the Garsia–Wachs Algorithm

This module implements the pure-list Phase 1 combine-and-reinsert loop (`gwPhase1`), linear-pass
depth extraction (`gwDepths`), and end-to-end two-phase entry point (`garsiaWachs`) toward `#9320`
(after [GarsiaWachs1977], [Kingston1988], and [Filliatre2008]), together with exact merge counts
(`gwPhase1Merges_eq`), quadratic pure-list comparison bounds (`gwPhase1Comparisons_le`), and the
single-step structural invariant (`GarsiaWachs.gwPhase1_step_spec`).

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.gwPhase1`: Phase 1 combine-and-reinsert merge loop.
* `Cslib.Algorithms.Lean.Huffman.gwPhase1Merges`,
  `Cslib.Algorithms.Lean.Huffman.gwPhase1Comparisons`: exact merge and weight-comparison counts
  of pure-list Phase 1.
* `Cslib.Algorithms.Lean.Huffman.gwDepths`: Phase 1 per-leaf depth assignment for `(w, xs)`.
* `Cslib.Algorithms.Lean.Huffman.garsiaWachs`: end-to-end pure-list two-phase Garsia–Wachs
  algorithm.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.StepSpec`: bundled invariants of one Phase 1
  combine-and-reinsert decomposition.

## Main results

* `Cslib.Algorithms.Lean.Huffman.gwPhase1Merges_eq`: exact `F.length - 1` merges on nonempty `F`.
* `Cslib.Algorithms.Lean.Huffman.gwPhase1Comparisons_le`: at most `(F.length - 1) * (F.length - 2)`
  weight comparisons in pure-list Phase 1.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.gwPhase1_step_spec`: existence of a `StepSpec`
  decomposition for every forest of length `≥ 2`.
* `Cslib.Algorithms.Lean.Huffman.gwDepths_eq_some_of_perm`: `gwDepths` recovers `xs.zip ds`
  whenever Phase 1's leaf-depth list permutes `(List.range xs.length).zip ds`.

## Implementation notes

Phase 1 runs a fuel-indexed loop (`gwPhase1Fuel`) initialized with `F.length`; fuel-independence
(`gwPhase1Fuel_congr`) shows that each `gwStep` reduces forest length by `1` without exhausting
fuel. Internal scan and reinsertion results use private named-field structures (`FindResult`,
`ReinsertResult`) rather than nested tuples, keeping all scanning, fuel, and array-backed depth
extraction plumbing private while exposing clean mathematical interface lemmas
(`gwPhase1_step_spec`, `gwDepths_eq_some_of_perm`, `garsiaWachs_eq_bind`) for the optimality proof.

## References

* [GarsiaWachs1977] Adriano M. Garsia and Michelle L. Wachs, *A New Algorithm for Minimum Cost
  Binary Trees*, SIAM Journal on Computing 6(4), pp. 622–642, 1977.
* [Kingston1988] Jeffrey H. Kingston, *A New Proof of the Garsia–Wachs Algorithm*, Journal of
  Algorithms 9(1), pp. 129–136, 1988.
* [Filliatre2008] Jean-Christophe Filliâtre, *A Functional Implementation of the Garsia–Wachs
  Algorithm (Functional Pearl)*, ACM SIGPLAN Workshop on ML, pp. 91–96, 2008.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman

/-! ## Phase 1 algorithm definitions -/

/-- Result of scanning a forest for the leftmost locally minimal adjacent pair `(left, right)`. -/
private structure FindResult (γ β : Type*) where
  revPre : List (WeightedTree γ β)
  left : WeightedTree γ β
  right : WeightedTree γ β
  suffix : List (WeightedTree γ β)

/-- Result of reinserting a combined tree leftward into a reversed prefix. -/
private structure ReinsertResult (γ β : Type*) where
  leftPrefix : List (WeightedTree γ β)
  skipped : List (WeightedTree γ β)

section Phase1Defs

variable {γ β : Type*} [LE β] [DecidableRel (· ≤ · : β → β → Prop)]

/-- Scan `rest` left-to-right for the leftmost locally minimal adjacent pair `(x, y)` (the first
index where `rest = [x, y]` or `x.wt ≤ z.wt` for the element `z` immediately after `y`). -/
private def gwFind :
    List (WeightedTree γ β) → List (WeightedTree γ β) → Option (FindResult γ β)
  | acc, [x, y] => some ⟨acc, x, y, []⟩
  | acc, x :: y :: z :: rest =>
    if x.wt ≤ z.wt then
      some ⟨acc, x, y, z :: rest⟩
    else
      gwFind (x :: acc) (y :: z :: rest)
  | _, _ => none

/-- Scan leftward through reversed prefix `revPre` to reinsert `m` immediately after the rightmost
element with weight `≥ m.wt`. -/
private def gwReinsert (m : WeightedTree γ β) :
    List (WeightedTree γ β) → List (WeightedTree γ β) → ReinsertResult γ β
  | [], skipped => ⟨[], skipped⟩
  | u :: revPre, skipped =>
    if m.wt ≤ u.wt then
      ⟨(u :: revPre).reverse, skipped⟩
    else
      gwReinsert m revPre (u :: skipped)

/-- Exact number of `≤` weight comparisons performed by `gwFind`. -/
private def gwFindComps : List (WeightedTree γ β) → ℕ
  | x :: y :: z :: rest =>
    if x.wt ≤ z.wt then 1 else 1 + gwFindComps (y :: z :: rest)
  | _ => 0

/-- Exact number of `≤` weight comparisons performed by `gwReinsert`. -/
private def gwReinsertComps (m : WeightedTree γ β) : List (WeightedTree γ β) → ℕ
  | [] => 0
  | u :: revPre => if m.wt ≤ u.wt then 1 else 1 + gwReinsertComps m revPre

variable [Add β]

/-- One Phase 1 combine-and-reinsert step of Garsia–Wachs on a forest `F` of length `≥ 2`. -/
private def gwStep (F : List (WeightedTree γ β)) : Option (List (WeightedTree γ β)) :=
  match gwFind [] F with
  | none => none
  | some r =>
    let m : WeightedTree γ β := ⟨.branch r.left.tree r.right.tree, r.left.wt + r.right.wt⟩
    let res := gwReinsert m r.revPre []
    some (res.leftPrefix ++ m :: res.skipped ++ r.suffix)

/-- Fuel-driven Phase 1 loop of Garsia–Wachs. -/
private def gwPhase1Fuel : ℕ → List (WeightedTree γ β) → Option (CodeTree γ)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [e] => some e.tree
  | fuel + 1, F@(_ :: _ :: _) =>
    match gwStep F with
    | none => none
    | some F' => gwPhase1Fuel fuel F'

/-- Phase 1 of Garsia–Wachs: repeatedly combine the leftmost locally minimal pair and reinsert
until a single `CodeTree γ` remains. -/
def gwPhase1 (F : List (WeightedTree γ β)) : Option (CodeTree γ) :=
  gwPhase1Fuel F.length F

/-- Exact number of `≤` weight comparisons performed by a single `gwStep F`. -/
private def gwStepComps (F : List (WeightedTree γ β)) : ℕ :=
  match gwFind [] F with
  | none => 0
  | some r =>
    let m : WeightedTree γ β := ⟨.branch r.left.tree r.right.tree, r.left.wt + r.right.wt⟩
    gwFindComps F + gwReinsertComps m r.revPre

private def gwPhase1MergesFuel : ℕ → List (WeightedTree γ β) → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, [_] => 0
  | fuel + 1, F@(_ :: _ :: _) =>
    match gwStep F with
    | none => 0
    | some F' => 1 + gwPhase1MergesFuel fuel F'

/-- Exact number of combine-and-reinsert merges performed by `gwPhase1 F`. -/
def gwPhase1Merges (F : List (WeightedTree γ β)) : ℕ :=
  gwPhase1MergesFuel F.length F

private def gwPhase1CompsFuel : ℕ → List (WeightedTree γ β) → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, [_] => 0
  | fuel + 1, F@(_ :: _ :: _) =>
    match gwStep F with
    | none => 0
    | some F' => gwStepComps F + gwPhase1CompsFuel fuel F'

/-- Exact number of `≤` weight comparisons performed by pure-list `gwPhase1 F`. -/
def gwPhase1Comparisons (F : List (WeightedTree γ β)) : ℕ :=
  gwPhase1CompsFuel F.length F

end Phase1Defs

/-- Extract per-index leaf depths `[d_0, ..., d_{n-1}]` from a Phase 1 `CodeTree ℕ` in a single
linear pass over `t.leafDepths`. -/
private def extractDepths (n : ℕ) (t : CodeTree ℕ) : List ℕ :=
  (t.leafDepths.foldl (fun arr p => arr.setIfInBounds p.1 p.2) (Array.replicate n 0)).toList

/-- Phase 1 depth assignment of the pure-list Garsia–Wachs algorithm for symbol list `xs` and
weight function `w`: pairs each symbol `xs[i]` with the depth of leaf `i` in the Phase 1 tree. -/
def gwDepths {α β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (w : α → β) (xs : List α) : Option (List (α × ℕ)) :=
  (gwPhase1 (xs.mapIdx fun i a => ⟨.leaf i, w a⟩)).map fun t₁ =>
    xs.zip (extractDepths xs.length t₁)

/-- Pure-list two-phase Garsia–Wachs algorithm (step toward `#9320`, after [GarsiaWachs1977] and
[Filliatre2008]): runs Phase 1 on indexed leaves, extracts per-leaf depths in one linear pass, and
reconstructs the unique alphabetic `CodeTree α` via Phase 2 (`buildFromDepths`). -/
def garsiaWachs {α β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (w : α → β) (xs : List α) : Option (CodeTree α) :=
  (gwDepths w xs).bind buildFromDepths

/-- `gwPhase1` returns `none` on the empty forest. -/
@[simp]
theorem gwPhase1_nil {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)] :
    gwPhase1 ([] : List (WeightedTree γ β)) = none := by
  rfl

/-- `gwPhase1` returns the sole tree on a singleton forest. -/
@[simp]
theorem gwPhase1_singleton {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (e : WeightedTree γ β) :
    gwPhase1 [e] = some e.tree := by
  rfl

/-- `garsiaWachs` returns `none` on the empty symbol list. -/
@[simp]
theorem garsiaWachs_nil {α β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (w : α → β) :
    garsiaWachs w ([] : List α) = none := by
  rfl

/-- Unfolding equation for `garsiaWachs` in terms of `gwDepths` and `buildFromDepths`. -/
theorem garsiaWachs_eq_bind {α β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (w : α → β) (xs : List α) :
    garsiaWachs w xs = (gwDepths w xs).bind buildFromDepths := by
  rfl

/-! ## Phase 1 structural invariants and operation bounds -/

section Phase1Lemmas

variable {γ β : Type*}

section OrderRel

variable [LE β] [DecidableRel (· ≤ · : β → β → Prop)]

private theorem gwFind_acc (acc rest : List (WeightedTree γ β)) :
    gwFind acc rest =
      (gwFind [] rest).map fun r => ⟨r.revPre ++ acc, r.left, r.right, r.suffix⟩ := by
  induction rest generalizing acc with
  | nil => rfl
  | cons a t ih =>
    rcases t with _ | ⟨b, _ | ⟨c, cs⟩⟩ <;> simp only [gwFind]
    · rfl
    · simp
    · split_ifs
      · simp
      · simp [ih (a :: acc), ih [a], Option.map_map, Function.comp_def, List.append_assoc]

private theorem gwFind_length_eq {acc rest : List (WeightedTree γ β)} {r : FindResult γ β}
    (h : gwFind acc rest = some r) :
    r.revPre.length + 2 + r.suffix.length = acc.length + rest.length := by
  fun_induction gwFind acc rest <;> grind

private theorem gwReinsert_length_eq (m : WeightedTree γ β)
    (revPre skipped : List (WeightedTree γ β)) :
    (gwReinsert m revPre skipped).leftPrefix.length +
        (gwReinsert m revPre skipped).skipped.length =
      revPre.length + skipped.length := by
  fun_induction gwReinsert m revPre skipped <;> grind

private theorem gwFindComps_le (F : List (WeightedTree γ β)) :
    gwFindComps F ≤ F.length - 2 := by
  fun_induction gwFindComps F <;> grind

private theorem gwReinsertComps_le (m : WeightedTree γ β) (revPre : List (WeightedTree γ β)) :
    gwReinsertComps m revPre ≤ revPre.length := by
  fun_induction gwReinsertComps m revPre <;> grind

variable [Add β]

private theorem gwStep_length {F F' : List (WeightedTree γ β)} (h : gwStep F = some F') :
    F'.length + 1 = F.length := by
  unfold gwStep at h
  split at h
  · cases h
  · next r hfind =>
    have := gwFind_length_eq hfind
    have := gwReinsert_length_eq ⟨.branch r.left.tree r.right.tree, r.left.wt + r.right.wt⟩
      r.revPre []
    grind

private theorem gwStepComps_le (F : List (WeightedTree γ β)) :
    gwStepComps F ≤ 2 * (F.length - 2) := by
  unfold gwStepComps
  split
  · exact Nat.zero_le _
  · next r hfind =>
    have := gwFind_length_eq hfind
    have := gwFindComps_le F
    have := gwReinsertComps_le ⟨.branch r.left.tree r.right.tree, r.left.wt + r.right.wt⟩ r.revPre
    grind

private theorem gwPhase1Fuel_congr (f₁ f₂ : ℕ) (F : List (WeightedTree γ β))
    (h₁ : F.length ≤ f₁) (h₂ : F.length ≤ f₂) :
    gwPhase1Fuel f₁ F = gwPhase1Fuel f₂ F := by
  fun_induction gwPhase1Fuel f₁ F generalizing f₂
  all_goals try solve | (cases f₂ <;> simp_all [gwPhase1Fuel])
  · rename_i F' hs ih
    cases f₂ with
    | zero => simp at h₂
    | succ f₂ =>
      have := gwStep_length hs
      simp only [gwPhase1Fuel, hs]
      exact ih f₂ (by grind) (by grind)

private theorem gwPhase1_step {F F' : List (WeightedTree γ β)} (hs : gwStep F = some F') :
    gwPhase1 F = gwPhase1 F' := by
  rcases F with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [gwStep, gwFind] at hs
  · simp [gwStep, gwFind] at hs
  · have := gwStep_length hs
    simpa [gwPhase1, gwPhase1Fuel, hs] using
      gwPhase1Fuel_congr (rest.length + 1) F'.length F' (by grind) le_rfl

/-- Honest comparison bound for pure-list Phase 1: on any forest `F`, `gwPhase1` performs at most
`(F.length - 1) * (F.length - 2)` weight comparisons (quadratic in the worst case for plain lists;
see module docstring). -/
theorem gwPhase1Comparisons_le (F : List (WeightedTree γ β)) :
    gwPhase1Comparisons F ≤ (F.length - 1) * (F.length - 2) := by
  suffices ∀ fuel (G : List (WeightedTree γ β)),
      gwPhase1CompsFuel fuel G ≤ (G.length - 1) * (G.length - 2) from this _ _
  intro fuel G
  fun_induction gwPhase1CompsFuel fuel G <;> try exact Nat.zero_le _
  next fuel a b rest F' hs ih =>
  have hlen := gwStep_length hs
  have hstep := gwStepComps_le (a :: b :: rest)
  rw [show F'.length = rest.length + 1 by grind] at ih
  rcases hk : rest.length with _ | m
  · simp only [List.length_cons, hk] at hstep ih ⊢; omega
  · rw [show (a :: b :: rest).length - 2 = m + 1 by grind] at hstep ⊢
    rw [show rest.length + 1 - 1 = m + 1 by omega, show rest.length + 1 - 2 = m by omega] at ih
    rw [show (a :: b :: rest).length - 1 = m + 2 by grind]
    nlinarith

end OrderRel

section LinearOrderSpec

variable [LinearOrder β]

/-- Invariants of `gwFind` returning `r` on a forest `F`. -/
private structure FindSpec (F : List (WeightedTree γ β)) (r : FindResult γ β) : Prop where
  find_eq : gwFind [] F = some r
  concat_eq : r.revPre.reverse ++ r.left :: r.right :: r.suffix = F
  twoDec : ∀ i (hi : i + 2 < (r.revPre.reverse ++ [r.left, r.right]).length),
    ((r.revPre.reverse ++ [r.left, r.right])[i + 2]'hi).wt <
      ((r.revPre.reverse ++ [r.left, r.right])[i]'(by omega)).wt
  le_suffix : ∀ z zs, r.suffix = z :: zs → r.left.wt ≤ z.wt

/-- Invariants of `gwReinsert m revPre skipped` returning `res`. -/
private structure ReinsertSpec (m : WeightedTree γ β)
    (revPre skipped : List (WeightedTree γ β)) (res : ReinsertResult γ β) : Prop where
  concat_eq : res.leftPrefix ++ res.skipped = revPre.reverse ++ skipped
  le_last_left : ∀ ha : res.leftPrefix ≠ [], m.wt ≤ (res.leftPrefix.getLast ha).wt
  skipped_lt : ∀ b ∈ res.skipped, b.wt < m.wt

private theorem gwFind_spec (F : List (WeightedTree γ β)) (h2 : 2 ≤ F.length) :
    ∃ r : FindResult γ β, FindSpec F r := by
  induction F with
  | nil => simp at h2
  | cons a t ih =>
    rcases t with _ | ⟨b, _ | ⟨c, cs⟩⟩
    · simp at h2
    · exact ⟨⟨[], a, b, []⟩, rfl, rfl, fun _ hi => by simp at hi, fun _ _ h => nomatch h⟩
    · by_cases hle : a.wt ≤ c.wt
      · exact ⟨⟨[], a, b, c :: cs⟩, by simp [gwFind, hle], rfl, fun _ hi => by simp at hi,
          fun _ _ h => (List.cons.inj h).1 ▸ hle⟩
      · obtain ⟨r, hspec⟩ := ih (by simp)
        have hhead : (r.revPre.reverse ++ [r.left, r.right])[1]'(by simp) = c := by
          have h := congrArg (·[1]?) (show (r.revPre.reverse ++ [r.left, r.right]) ++ r.suffix =
            b :: c :: cs by simpa [List.append_assoc] using hspec.concat_eq)
          rw [List.getElem?_append_left (by simp)] at h
          simpa using h
        refine ⟨⟨r.revPre ++ [a], r.left, r.right, r.suffix⟩, ?_,
          by simp [hspec.concat_eq], fun
            | 0, _ => by simpa [hhead] using lt_of_not_ge hle
            | j + 1, hi => by simpa using hspec.twoDec j (by simpa using hi),
          hspec.le_suffix⟩
        rw [gwFind, ite_eq_right hle, gwFind_acc, hspec.find_eq]
        rfl

private theorem gwReinsert_spec (m : WeightedTree γ β)
    (revPre skipped : List (WeightedTree γ β))
    (hskip : ∀ b ∈ skipped, b.wt < m.wt) :
    ReinsertSpec m revPre skipped (gwReinsert m revPre skipped) := by
  fun_induction gwReinsert m revPre skipped with
  | case1 => exact ⟨by simp, fun h => absurd rfl h, hskip⟩
  | case2 _ _ _ hle => exact ⟨by simp [List.append_assoc], fun _ => by simpa using hle, hskip⟩
  | case3 _ _ _ hle ih =>
    obtain ⟨hcat, hlast, hlt⟩ := ih (List.forall_mem_cons.mpr ⟨lt_of_not_ge hle, hskip⟩)
    exact ⟨by simpa [List.append_assoc] using hcat, hlast, hlt⟩

variable [Add β]

/-- Bundled invariants of one Phase 1 combine-and-reinsert step on `F = A ++ B ++ [x, y] ++ suf`,
which combines `(x, y)` into `m = ⟨.branch x.tree y.tree, x.wt + y.wt⟩` and reinserts `m` between
`A` and `B`. -/
structure GarsiaWachs.StepSpec (F A B suf : List (WeightedTree γ β))
    (x y : WeightedTree γ β) : Prop where
  /-- Exact decomposition of the forest before the step. -/
  eq_append : F = A ++ B ++ [x, y] ++ suf
  /-- Phase 1 evaluates identically before and after combining `(x, y)` and reinserting between
  `A` and `B`. -/
  phase1_eq : gwPhase1 F = gwPhase1 (A ++ ⟨.branch x.tree y.tree, x.wt + y.wt⟩ :: B ++ suf)
  /-- The prefix `A ++ B ++ [x, y]` is strictly 2-decreasing in weight. -/
  twoDec : ∀ i (hi : i + 2 < (A ++ B ++ [x, y]).length),
    ((A ++ B ++ [x, y])[i + 2]'hi).wt < ((A ++ B ++ [x, y])[i]'(by omega)).wt
  /-- If `suf` is nonempty, `x` is no heavier than its head. -/
  le_suffix : ∀ z zs, suf = z :: zs → x.wt ≤ z.wt
  /-- If `A` is nonempty, its last element has weight `≥ x.wt + y.wt`. -/
  le_last_left : ∀ ha : A ≠ [], x.wt + y.wt ≤ (A.getLast ha).wt
  /-- Every skipped element in `B` has weight `< x.wt + y.wt`. -/
  right_lt : ∀ b ∈ B, b.wt < x.wt + y.wt

private theorem gwStep_spec {F : List (WeightedTree γ β)} (h2 : 2 ≤ F.length) :
    ∃ A B suf x y,
      gwStep F = some (A ++ ⟨.branch x.tree y.tree, x.wt + y.wt⟩ :: B ++ suf) ∧
      GarsiaWachs.StepSpec F A B suf x y := by
  obtain ⟨r, hfind⟩ := gwFind_spec F h2
  let m : WeightedTree γ β := ⟨.branch r.left.tree r.right.tree, r.left.wt + r.right.wt⟩
  have hre := gwReinsert_spec m r.revPre [] (by simp)
  have hAB : (gwReinsert m r.revPre []).leftPrefix ++ (gwReinsert m r.revPre []).skipped =
      r.revPre.reverse := by simpa using hre.concat_eq
  have hstep : gwStep F = some ((gwReinsert m r.revPre []).leftPrefix ++
      m :: (gwReinsert m r.revPre []).skipped ++ r.suffix) := by
    simp [gwStep, hfind.find_eq, m]
  exact ⟨_, _, r.suffix, r.left, r.right, hstep,
    by simpa [hAB, List.append_assoc] using hfind.concat_eq.symm,
    gwPhase1_step hstep, by simpa [hAB] using hfind.twoDec,
    hfind.le_suffix, hre.le_last_left, hre.skipped_lt⟩

/-- Every forest `F` of length `≥ 2` admits a Phase 1 combine-and-reinsert decomposition satisfying
`GarsiaWachs.StepSpec`. -/
theorem GarsiaWachs.gwPhase1_step_spec {F : List (WeightedTree γ β)} (h2 : 2 ≤ F.length) :
    ∃ A B suf x y, GarsiaWachs.StepSpec F A B suf x y := by
  obtain ⟨A, B, suf, x, y, _, hspec⟩ := gwStep_spec h2
  exact ⟨A, B, suf, x, y, hspec⟩

/-- Exact merge count of Phase 1: on any nonempty forest `F`, `gwPhase1` performs exact
`F.length - 1` combine-and-reinsert merges. -/
theorem gwPhase1Merges_eq {F : List (WeightedTree γ β)} (hne : F ≠ []) :
    gwPhase1Merges F = F.length - 1 := by
  suffices ∀ fuel (G : List (WeightedTree γ β)),
      G ≠ [] → G.length ≤ fuel → gwPhase1MergesFuel fuel G = G.length - 1 from
    this F.length F hne le_rfl
  intro fuel G hne hle
  fun_induction gwPhase1MergesFuel fuel G with
  | case1 | case2 => grind
  | case3 => rfl
  | case4 _ a b rest hnone =>
    obtain ⟨_, _, _, _, _, hstep, _⟩ := gwStep_spec (F := a :: b :: rest) (by simp)
    simp [hstep] at hnone
  | case5 _ _ _ _ _ hstep ih =>
    have := gwStep_length hstep
    rw [ih (List.ne_nil_of_length_pos (by grind)) (by grind)]
    grind

end LinearOrderSpec

end Phase1Lemmas

/-! ## Depth extraction specification -/

private theorem size_foldl_setIfInBounds (L : List (ℕ × ℕ)) (arr : Array ℕ) :
    (L.foldl (fun a p => a.setIfInBounds p.1 p.2) arr).size = arr.size := by
  induction L generalizing arr <;> simp_all

private theorem getElem?_foldl_setIfInBounds_of_notMem {L : List (ℕ × ℕ)} {arr : Array ℕ} {i : ℕ}
    (hnot : i ∉ L.map Prod.fst) :
    (L.foldl (fun a p => a.setIfInBounds p.1 p.2) arr)[i]? = arr[i]? := by
  induction L generalizing arr with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    rw [List.foldl_cons, ih hnot.2]
    grind

private theorem getElem?_foldl_setIfInBounds {L : List (ℕ × ℕ)} {arr : Array ℕ} {i d : ℕ}
    (hnd : (L.map Prod.fst).Nodup) (hmem : (i, d) ∈ L) (hi : i < arr.size) :
    (L.foldl (fun a p => a.setIfInBounds p.1 p.2) arr)[i]? = some d := by
  induction L generalizing arr with
  | nil => cases hmem
  | cons p L ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hmem
    rcases hmem with rfl | hm
    · rw [List.foldl_cons, getElem?_foldl_setIfInBounds_of_notMem hnd.1]
      grind
    · exact ih hnd.2 hm (by simpa using hi)

/-- If Phase 1 produces `t₁` whose `(index, depth)` list is a permutation of
`(List.range xs.length).zip ds`, then `gwDepths w xs` recovers `xs.zip ds`. -/
theorem gwDepths_eq_some_of_perm {α β : Type*} [Add β] [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] {w : α → β} {xs : List α} {t₁ : CodeTree ℕ}
    {ds : List ℕ}
    (hp1 : gwPhase1 (xs.mapIdx fun i a => ⟨.leaf i, w a⟩) = some t₁)
    (hlen : ds.length = xs.length)
    (hperm : t₁.leafDepths.Perm ((List.range xs.length).zip ds)) :
    gwDepths w xs = some (xs.zip ds) := by
  have hnd : (t₁.leafDepths.map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr (by
      rw [List.map_fst_zip (by simp [hlen])]
      exact List.nodup_range)
  have hdepths : extractDepths xs.length t₁ = ds := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < ds.length
    · have hmem : (i, ds[i]) ∈ (List.range xs.length).zip ds :=
        List.mem_iff_getElem.mpr ⟨i, by simp [← hlen, hi], by simp⟩
      have hget := getElem?_foldl_setIfInBounds hnd (hperm.symm.subset hmem)
        (arr := Array.replicate xs.length 0) (by simp [← hlen, hi])
      simp only [extractDepths, Array.getElem?_toList, hget, List.getElem?_eq_getElem hi]
    · simp [extractDepths, size_foldl_setIfInBounds, ← hlen, Nat.le_of_not_lt hi]
  simp [gwDepths, hp1, hdepths]

end Cslib.Algorithms.Lean.Huffman
