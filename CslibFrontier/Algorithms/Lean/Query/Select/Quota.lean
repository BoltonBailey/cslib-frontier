/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.Lean.Query.Select.Cost
import CslibFrontier.Algorithms.Lean.Query.FreeM.LiftM
import CslibFrontier.Algorithms.Lean.Query.FreeM.CostHom
import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
import CslibFrontier.Foundations.Data.Finset.Lowest
import CslibFrontier.Foundations.Data.List.Perm
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Quota selection with admissibility tests

Items `xs : List α` are partitioned into groups by `g : α → γ`. Each item has a hidden weight
`w : α → W`, injective into a linear order, and is either admissible or not, for a hidden
predicate `adm`. The representative of a group with an admissible item is its lightest admissible
item (`Cslib.Query.IsGroupRepresentative`). Quota selection finds the `k` lightest representatives,
or all of them if there are fewer than `k`, learning weights only by comparisons and admissibility
only by tests. This is the selection step of the batch procedure in the deterministic
linear-comparison minimum spanning forest algorithm of [KhannaPuttermanSong2026], stated there as
Lemma 3.3 (§3.2, p. 16), and a step in the proof of their Theorem 4.1, proved as
`Cslib.Query.exists_msf_program_countQueries_le`.

Programs are `FreeM (CmpTestQuery α)` values, where `CmpTestQuery α` is the sum
(`Cslib.Query.SumQuery`) of comparison queries `LEQuery α` and test queries `TestQuery α`. The
oracle `CmpTestQuery.oracleOf w adm` answers both. The three counts are separate:
comparisons are `SumQuery.countInl`, and tests answered `true` and `false` are
`FreeM.cost oracle (CmpTestQuery.passWeight oracle)` and `FreeM.cost oracle
(CmpTestQuery.failWeight oracle)`. When a failed test of `a` costs `c a`, the failed tests cost
`FreeM.cost oracle (CmpTestQuery.failCost oracle c)`.

The algorithm (`Cslib.Query.quotaSelect`) follows the proof of Lemma 3.3. It splits the items at
the median with the deterministic selection `Cslib.Query.select`. It scans the lower half,
testing items until `k` groups have passed. If they have, it recurses on the lower half.
Otherwise it runs a quota-one search for each passing group on that group's items in the lower
half, and recurses with the remaining quota on the upper half, without the passing groups.

## Source mapping

[KhannaPuttermanSong2026], §3.2, Lemma 3.3, p. 16: "Given an integer `k ≥ 0`, we can select the
`k` lightest representatives, or all representatives if there are fewer than `k`, using
`O(k log(m + 1))` successful admissibility tests and `O(m)` additional weight comparisons."

* Selection: `Cslib.Query.mem_selected_quotaSelect` (an item is selected iff it is a
  representative with fewer than `k` lighter representatives), with
  `Cslib.Query.length_selected_quotaSelect` (`min k` the number of groups with an admissible item)
  and `Cslib.Query.nodup_selected_quotaSelect`. These assume an injective `w` and a
  duplicate-free input.
* Comparisons: `Cslib.Query.countInl_quotaSelect_le`, at most `204 m` for every oracle.
* Successful tests: `Cslib.Query.cost_passWeight_quotaSelect_le`, at most `k (⌈log₂ m⌉ + 1)` for
  every oracle.
* Failed tests, which the source charges separately (p. 15: a failure is stored and reused):
  `Cslib.Query.cost_failCost_quotaSelect` (exactly one failed test per reported failed item, and
  no other, for every oracle, with any cost `c a` per failed test of `a`),
  `Cslib.Query.cost_failWeight_quotaSelect` (its unit-cost case),
  `Cslib.Query.failed_quotaSelect` (the reported items are distinct and inadmissible) and
  `Cslib.Query.cost_failWeight_quotaSelect_le` (at most the number of inadmissible items).
* The property the proof of Lemma 3.2 (p. 15) uses: `Cslib.Query.quotaSelect_guarantee`. The
  source argues its second half by saying that an untested edge could be made admissible without
  changing the run. Here it is proved directly by induction along the recursion: in the branch
  where fewer than `k` groups pass the scan, every untested item of the lower half is in a passing
  group.

Deviations from the proof of Lemma 3.3, none affecting the statement:

* The base case is a list of at most one item, rather than `m ≤ k`.
* The scan runs over the lower half from its end to its front.
* A failed item is not stored and looked up: it is dropped from every list passed to a recursive
  call, so it is never tested again.
* Groups are given by an arbitrary map `g`, and the input is a list; the batch procedure groups
  the edges at a vertex by their other endpoint.
-/

public section

namespace Cslib.Query

/-! ## Test queries -/

/-- Test query: asks whether the item `a` passes a hidden test, returning a `Bool`.

It has the same shape as `Cslib.Query.ProbeQuery` (a Boolean probe at an index `m : ℕ`, so that
`TestQuery ℕ` is `ProbeQuery`) and `Cslib.Query.IndepQuery` (a Boolean test of a finite set).
Neither fits directly: the tested objects here are items of an arbitrary type `α`. -/
inductive TestQuery (α : Type) : Type → Type where
  /-- Ask whether `a` passes the test. -/
  | test (a : α) : TestQuery α Bool

/-- Build a `TestQuery α` oracle from a Boolean predicate. -/
@[expose] def TestQuery.oracleOf {α : Type} (t : α → Bool) :
    {ι : Type} → TestQuery α ι → ι
  | _, .test a => t a

@[simp] theorem TestQuery.oracleOf_test {α : Type} (t : α → Bool) (a : α) :
    TestQuery.oracleOf t (.test a) = t a := rfl

/-- Comparison queries and test queries on the same items. -/
abbrev CmpTestQuery (α : Type) : Type → Type := SumQuery (LEQuery α) (TestQuery α)

namespace CmpTestQuery

variable {α W : Type}

/-- The oracle answering a comparison `a ≤ b` by `w a ≤ w b` and a test of `a` by `adm a`. -/
@[expose] def oracleOf [LinearOrder W] (w : α → W) (adm : α → Prop) [DecidablePred adm] :
    {ι : Type} → CmpTestQuery α ι → ι :=
  SumQuery.combine (LEQuery.oracleOf fun a b => decide (w a ≤ w b))
    (TestQuery.oracleOf fun a => decide (adm a))

/-- Unit weight on the tests that `oracle` answers `true`. -/
@[expose] def passWeight (oracle : {ι : Type} → CmpTestQuery α ι → ι) :
    {ι : Type} → CmpTestQuery α ι → ℕ
  | _, .inl _ => 0
  | _, .inr (.test a) => if oracle (.inr (.test a)) then 1 else 0

/-- Unit weight on the tests that `oracle` answers `false`. -/
@[expose] def failWeight (oracle : {ι : Type} → CmpTestQuery α ι → ι) :
    {ι : Type} → CmpTestQuery α ι → ℕ
  | _, .inl _ => 0
  | _, .inr (.test a) => if oracle (.inr (.test a)) then 0 else 1

/-- Weight `c a` on a test of `a` that `oracle` answers `false`: the cost of a failed test may
depend on the item. -/
@[expose] def failCost (oracle : {ι : Type} → CmpTestQuery α ι → ι) (c : α → ℕ) :
    {ι : Type} → CmpTestQuery α ι → ℕ
  | _, .inl _ => 0
  | _, .inr (.test a) => if oracle (.inr (.test a)) then 0 else c a

end CmpTestQuery

/-! ## The program -/

/-- The result of quota selection: the selected representatives and the items whose test
failed. -/
structure QuotaSelection (α : Type) where
  /-- The selected representatives. -/
  selected : List α
  /-- The items whose admissibility test failed. -/
  failed : List α

variable {α γ : Type} [DecidableEq α] [DecidableEq γ]

/-- Split `xs` around its element `p` of rank `⌊m / 2⌋`, for `m = xs.length`, found by
`Cslib.Query.select`: the elements below `p`, and the others (`p` and the elements above it). -/
private def medianSplit (xs : List α) : FreeM (LEQuery α) (Option (List α × List α)) := do
  match ← select (xs.length / 2) xs with
  | none => return none
  | some p =>
    let (L, E, G) ← partition3 p xs
    return some (L, E ++ G)

/-- Scan `xs` from its last element to its first, testing items until `k` groups have passed a
test. Items of a group that has already passed are skipped. Returns the groups that passed and
the items that failed. -/
private def scanTests (g : α → γ) (k : ℕ) :
    List α → FreeM (CmpTestQuery α) (List γ × List α)
  | [] => return ([], [])
  | x :: xs => do
    let (P, F) ← scanTests g k xs
    if k ≤ P.length ∨ g x ∈ P then return (P, F)
    else if ← SumQuery.liftInr (.test x) then return (g x :: P, F)
    else return (P, x :: F)

/-- **Quota selection with admissibility tests** ([KhannaPuttermanSong2026], §3.2, proof of
Lemma 3.3, p. 16). Among the groups `g x` of the items `xs`, each group with an admissible item
has a representative, its lightest admissible item; `quotaSelect g k xs` selects the `k`
lightest representatives (all of them if there are fewer than `k`).

With `k ≥ 1` and at least two items, it splits `xs` at the median into a lower half `L` and an
upper half `H`, and scans `L`, testing items until `k` groups have passed. If `k` groups pass, all
`k` desired representatives lie in `L`, and it recurses on `L`. Otherwise the groups that passed
are exactly the groups with an admissible item in `L`; it finds the representative of each with a
quota-one search on its items in `L`, and recurses with the remaining quota on the items of `H`
in the other groups. Items whose test failed are dropped before recursing, so no item fails
twice.

The run returns nothing if the median split does not have the sizes `⌊m / 2⌋` and `⌈m / 2⌉`.
This never happens for comparisons by an injective weight on a list without duplicates; the
check makes the recursion well founded and the query bounds hold for every oracle. -/
def quotaSelect (g : α → γ) (k : ℕ) (xs : List α) :
    FreeM (CmpTestQuery α) (QuotaSelection α) :=
  if k = 0 then return ⟨[], []⟩ else
  match _hxs : xs with
  | [] => return ⟨[], []⟩
  | [x] => do
    if ← SumQuery.liftInr (.test x) then return ⟨[x], []⟩ else return ⟨[], [x]⟩
  | _ :: _ :: _ => do
    let some (L, H) ← (medianSplit xs).liftM SumQuery.liftInl | return ⟨[], []⟩
    if L.length ≤ xs.length / 2 ∧ H.length ≤ xs.length - xs.length / 2 then
      let (P, F) ← scanTests g k L
      let L' := L.filter (· ∉ F)
      if k ≤ P.length then
        let r ← quotaSelect g k L'
        return ⟨r.selected, F ++ r.failed⟩
      else
        let rs ← P.mapM fun c => quotaSelect g 1 (L'.filter (g · = c))
        let r ← quotaSelect g (k - P.length) (H.filter (g · ∉ P))
        return ⟨rs.flatMap (·.selected) ++ r.selected, F ++ rs.flatMap (·.failed) ++ r.failed⟩
    else return ⟨[], []⟩
termination_by xs.length
decreasing_by
  all_goals
    rw [← _hxs]
    have : 2 ≤ xs.length := by simp [_hxs]
    first
    | (apply Nat.lt_of_le_of_lt (List.length_filter_le _ _); omega)
    | (apply Nat.lt_of_le_of_lt ((List.length_filter_le _ _).trans (List.length_filter_le _ _))
       omega)

/-! ## The scan -/

/-- Specification of `scanTests g k xs` against `oracle` and failure cost `c`. -/
private structure ScanSpec (oracle : {ι : Type} → CmpTestQuery α ι → ι) (g : α → γ)
    (c : α → ℕ) (k : ℕ) (xs : List α) (P : List γ) (F : List α) : Prop where
  countInl : SumQuery.countInl oracle (scanTests g k xs) = 0
  passCost : (scanTests g k xs).cost oracle (CmpTestQuery.passWeight oracle) = P.length
  failCost : (scanTests g k xs).cost oracle (CmpTestQuery.failCost oracle c) = (F.map c).sum
  len_le : P.length ≤ k
  nodup : P.Nodup
  sublist : F.Sublist xs
  passed : ∀ b ∈ P, ∃ x ∈ xs, oracle (.inr (.test x)) = true ∧ g x = b
  failed : ∀ x ∈ F, oracle (.inr (.test x)) = false
  exhaust : P.length < k → ∀ x ∈ xs, g x ∈ P ∨ x ∈ F

omit [DecidableEq α] in
private theorem scanTests_spec (oracle : {ι : Type} → CmpTestQuery α ι → ι) (g : α → γ)
    (c : α → ℕ) (k : ℕ) (xs : List α) {P : List γ} {F : List α}
    (h : (scanTests g k xs).eval oracle = (P, F)) :
    ScanSpec oracle g c k xs P F := by
  induction xs generalizing P F with
  | nil =>
    simp only [scanTests, FreeM.eval_pure, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, Nat.zero_le _, List.nodup_nil, .slnil, by simp, by simp, by simp⟩
  | cons x xs ih =>
    rcases hxs : (scanTests g k xs).eval oracle with ⟨P₀, F₀⟩
    obtain ⟨hcinl, hpass, hfail, hlen, hnd, hsub, hpassed, hfailed, hexhaust⟩ := ih hxs
    simp only [scanTests, FreeM.eval_bind, hxs] at h
    by_cases hstop : k ≤ P₀.length ∨ g x ∈ P₀
    · simp only [hstop, ite_true, FreeM.eval_pure, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simpa [scanTests, hxs, hstop, SumQuery.countInl] using hcinl,
        by simp [scanTests, hxs, hstop, hpass], by simp [scanTests, hxs, hstop, hfail],
        hlen, hnd, hsub.cons x, by grind, hfailed, by grind⟩
    · have hstep (wt : {ι : Type} → CmpTestQuery α ι → ℕ) :
          (scanTests g k (x :: xs)).cost oracle wt =
            (scanTests g k xs).cost oracle wt + wt (.inr (.test x)) := by
        simp only [scanTests, FreeM.cost_bind, hxs, hstop, ite_false, SumQuery.liftInr,
          FreeM.cost_lift, FreeM.eval_lift]
        split_ifs <;> simp [*]
      simp only [hstop, ite_false, FreeM.eval_bind, SumQuery.liftInr, FreeM.eval_lift] at h
      rcases hb : oracle (.inr (.test x)) with _ | _ <;>
        simp only [hb, Bool.false_eq_true, ite_true, ite_false, FreeM.eval_pure,
          Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl⟩
      · exact ⟨(hstep _).trans hcinl,
          by simp [hstep, CmpTestQuery.passWeight, hb, hpass],
          by simp [hstep, CmpTestQuery.failCost, hb, hfail, Nat.add_comm],
          hlen, hnd, hsub.cons_cons x, by grind, by grind, by grind⟩
      · exact ⟨(hstep _).trans hcinl,
          by simp [hstep, CmpTestQuery.passWeight, hb, hpass],
          by simp [hstep, CmpTestQuery.failCost, hb, hfail],
          by grind, List.nodup_cons.mpr ⟨by grind, hnd⟩, hsub.cons x, by grind, hfailed, by grind⟩

/-! ## The median split -/

omit [DecidableEq α] in
private theorem medianSplit_countQueries_le (oracle : {ι : Type} → LEQuery α ι → ι)
    (xs : List α) : (medianSplit xs).countQueries oracle ≤ 34 * xs.length := by
  have h1 := select_countQueries_le oracle (xs.length / 2) xs
  simp only [medianSplit, FreeM.countQueries_bind]
  cases (select (xs.length / 2) xs).eval oracle with
  | none => simp only [FreeM.countQueries_pure]; omega
  | some p =>
    have h2 := partition3_countQueries_le oracle p xs
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure]; omega

/-- A weight-ordered split of `xs` into a lower part `L` and an upper part `H`, where every item
of `L` is strictly lighter than every item of `H`. -/
private structure WeightSplit {W : Type} [LinearOrder W] (w : α → W) (xs L H : List α) : Prop where
  mem_L : ∀ x ∈ L, x ∈ xs
  mem_H : ∀ x ∈ H, x ∈ xs
  cover : ∀ x ∈ xs, x ∈ L ∨ x ∈ H
  lt : ∀ x ∈ L, ∀ y ∈ H, w x < w y

omit [DecidableEq α] in
private theorem WeightSplit.not_mem_H {W : Type} [LinearOrder W] {w : α → W} {xs L H : List α}
    (hs : WeightSplit w xs L H) {x : α} (hx : x ∈ L) : x ∉ H :=
  fun hH => lt_irrefl _ (hs.lt x hx x hH)

omit [DecidableEq α] in
private theorem WeightSplit.down_L {W : Type} [LinearOrder W] {w : α → W} {xs L H : List α}
    (hs : WeightSplit w xs L H) {x y : α} (hy : y ∈ xs) (hx : x ∈ L) (hle : w y ≤ w x) :
    y ∈ L :=
  (hs.cover y hy).resolve_right fun hyH => (hs.lt x hx y hyH).not_ge hle

omit [DecidableEq α] in
/-- Against an oracle comparing by an injective weight, the median split of a nonempty list
without duplicates returns a weight-ordered split into `⌊m / 2⌋` lighter elements and `m - ⌊m / 2⌋`
heavier elements. -/
private theorem eval_medianSplit {W : Type} [LinearOrder W] (w : α → W)
    (hw : Function.Injective w) (oracle : {ι : Type} → LEQuery α ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (w a ≤ w b)) {xs : List α} (hxs : xs.Nodup)
    (hne : xs ≠ []) :
    ∃ L H, (medianSplit xs).eval oracle = some (L, H) ∧ L.length = xs.length / 2 ∧
      H.length = xs.length - xs.length / 2 ∧ WeightSplit w xs L H ∧ L.Nodup ∧ H.Nodup := by
  let r : α → α → Prop := fun a b => w a ≤ w b
  have : Std.Total r := ⟨fun a b => le_total (w a) (w b)⟩
  have : IsTrans α r := ⟨fun _ _ _ => le_trans⟩
  have hlen : xs.length / 2 < xs.length := Nat.div_lt_self (List.length_pos_iff.mpr hne) one_lt_two
  obtain ⟨p, hp, hpos⟩ := select_isOrderStatistic r oracle horacle hlen
  have hpart := eval_partition3_of_total r oracle horacle p xs
  set L := xs.filter (fun x => ¬ r p x) with hL
  set H := xs.filter (fun x => r x p ∧ r p x) ++ xs.filter (fun x => ¬ r x p) with hH
  have memL (x : α) : x ∈ L ↔ x ∈ xs ∧ w x < w p := by simp [hL, r]
  have memH (x : α) : x ∈ H ↔ x ∈ xs ∧ w p ≤ w x := by
    simp only [hH, List.mem_append, List.mem_filter, decide_eq_true_eq, r]
    grind
  have nodupL : L.Nodup := hxs.filter _
  have nodupH : H.Nodup := (hxs.filter _).append (hxs.filter _) fun a ha hb => by grind
  have hperm : (L ++ H).Perm xs :=
    (List.perm_ext_iff_of_nodup (nodupL.append nodupH fun a ha hb => by grind) hxs).mpr
      fun x => by grind
  have hsum : L.length + H.length = xs.length := (List.length_append ..).symm.trans hperm.length_eq
  have hle : L.length ≤ xs.length / 2 := List.countP_eq_length_filter .. ▸ hpos.countP_lt_le
  have h1 : xs.length / 2 < (xs.filter (fun x => decide (r x p))).length :=
    List.countP_eq_length_filter .. ▸ hpos.lt_countP_le
  have h2 := ((hxs.filter (fun x => decide (r x p))).subperm (l₂ := p :: L) fun x hx => by
    simp only [List.mem_filter, decide_eq_true_eq, r, List.mem_cons, memL] at hx ⊢
    exact (eq_or_lt_of_le hx.2).imp (hw ·) (⟨hx.1, ·⟩)).length_le
  exact ⟨L, H, by simp [medianSplit, hp, hpart, hH], by grind, by grind,
    ⟨by grind, by grind, by grind, fun x hx y hy => ((memL x).mp hx).2.trans_le ((memH y).mp hy).2⟩,
    nodupL, nodupH⟩

/-! ## Query bounds -/

private theorem clog_add_one_le {l m : ℕ} (hm : 2 ≤ m) (hl : l ≤ m - m / 2) :
    Nat.clog 2 l + 1 ≤ Nat.clog 2 m := by
  rw [Nat.clog_of_two_le one_lt_two hm]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1

omit [DecidableEq α] in
private theorem sum_length_filter_le (g : α → γ) {P : List γ} (hP : P.Nodup) (l : List α) :
    (P.map fun c => (l.filter (g · = c)).length).sum ≤ l.length := by
  have hbucket (c) (hc : c ∈ P) : l.filter (g · = c) = (l.filter (g · ∈ P)).filter (g · = c) := by
    rw [List.filter_filter]
    exact List.filter_congr fun x _ => by grind
  rw [← List.length_flatMap, List.flatMap_congr hbucket]
  exact (List.flatMap_filter_key_perm g hP fun _ hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2).length_eq.le.trans (List.length_filter_le _ _)

/-- Query-cost invariant for a program `p` with quota `k` on an input of length `m`. -/
private structure CostSpec (oracle : {ι : Type} → CmpTestQuery α ι → ι) (c : α → ℕ)
    (k m : ℕ) (p : FreeM (CmpTestQuery α) (QuotaSelection α)) : Prop where
  countInl : SumQuery.countInl oracle p ≤ (if k ≤ 1 then 102 else 204) * m
  passCost : p.cost oracle (CmpTestQuery.passWeight oracle) ≤ k * (Nat.clog 2 m + 1)
  failCost : p.cost oracle (CmpTestQuery.failCost oracle c) = ((p.eval oracle).failed.map c).sum

private theorem quotaSelect_cost (oracle : {ι : Type} → CmpTestQuery α ι → ι) (g : α → γ)
    (c : α → ℕ) (n : ℕ) : ∀ (k : ℕ) (xs : List α), xs.length = n →
      CostSpec oracle c k xs.length (quotaSelect g k xs) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rintro k xs rfl
  by_cases hk : k = 0
  · rw [quotaSelect.eq_def]
    constructor <;> simp [hk, SumQuery.countInl]
  rcases xs with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · rw [quotaSelect]
    constructor <;> simp [hk, SumQuery.countInl]
  · rw [quotaSelect]
    cases hb : oracle (.inr (.test x)) <;>
      constructor <;>
      simp [hk, hb, SumQuery.countInl, SumQuery.weightInl, CmpTestQuery.passWeight,
        CmpTestQuery.failCost, Nat.one_le_iff_ne_zero]
  · rw [quotaSelect]
    simp only [hk, ite_false]
    have hlen : 2 ≤ (x :: y :: zs).length := by simp
    generalize x :: y :: zs = xs at *
    have hmk {cont} : let p := cont ((medianSplit xs).eval fun q => oracle (.inl q))
        (34 * xs.length + SumQuery.countInl oracle p ≤ (if k ≤ 1 then 102 else 204) * xs.length ∧
          p.cost oracle (CmpTestQuery.passWeight oracle) ≤ k * (Nat.clog 2 xs.length + 1) ∧
          p.cost oracle (CmpTestQuery.failCost oracle c) = ((p.eval oracle).failed.map c).sum) →
        CostSpec oracle c k xs.length ((medianSplit xs).liftM SumQuery.liftInl >>= cont) :=
      fun ⟨h1, h2, h3⟩ =>
      ⟨by simpa [SumQuery.countInl, SumQuery.weightInl, FreeM.countQueries, FreeM.cost_bind,
            FreeM.cost_liftM, FreeM.eval_liftM, SumQuery.liftInl] using
            (Nat.add_le_add_right (medianSplit_countQueries_le _ xs) _).trans h1,
       by simpa [FreeM.cost_bind, FreeM.cost_liftM, FreeM.eval_liftM, SumQuery.liftInl,
         CmpTestQuery.passWeight] using h2,
       by simpa [FreeM.cost_bind, FreeM.eval_bind, FreeM.cost_liftM, FreeM.eval_liftM,
         SumQuery.liftInl, CmpTestQuery.failCost] using h3⟩
    apply hmk
    rcases hms : (medianSplit xs).eval fun q => oracle (.inl q) with _ | ⟨L, H⟩
    · exact ⟨by simp only [SumQuery.countInl_pure, add_zero]; grind, by simp, by simp⟩
    by_cases hLH : L.length ≤ xs.length / 2 ∧ H.length ≤ xs.length - xs.length / 2
    swap
    · exact ⟨by simp only [hLH, ite_false, SumQuery.countInl_pure, add_zero]; grind,
        by simp [hLH], by simp [hLH]⟩
    obtain ⟨hLlen, hHlen⟩ := hLH
    simp only [hLlen, hHlen, and_self, ite_true]
    rcases hsc : (scanTests g k L).eval oracle with ⟨P, F⟩
    have sc := scanTests_spec oracle g c k L hsc
    simp only [SumQuery.countInl_bind, FreeM.cost_bind, FreeM.eval_bind, hsc, sc.countInl,
      sc.passCost, sc.failCost, zero_add]
    set L' := L.filter (· ∉ F)
    have hL'len : L'.length ≤ xs.length / 2 := (List.length_filter_le _ _).trans hLlen
    by_cases hkP : k ≤ P.length
    · have hc := ih L'.length (by omega) k L' rfl
      simp only [hkP, ite_true, SumQuery.countInl_bind, FreeM.cost_bind, FreeM.eval_bind,
        SumQuery.countInl_pure, FreeM.cost_pure, FreeM.eval_pure, add_zero, List.map_append,
        List.sum_append]
      exact ⟨by grind [hc.countInl],
        by grind [hc.passCost.trans (Nat.mul_le_mul_left k (clog_add_one_le hlen (by omega))),
          sc.len_le],
        by rw [hc.failCost]⟩
    · set H' := H.filter (g · ∉ P)
      have hH'len : H'.length ≤ xs.length - xs.length / 2 := (List.length_filter_le _ _).trans hHlen
      have hrec (b) := ih _ ((List.length_filter_le _ _).trans_lt (by omega)) 1
        (L'.filter (g · = b)) rfl
      have hd := ih H'.length (by omega) (k - P.length) H' rfl
      simp only [hkP, ite_false, SumQuery.countInl, FreeM.cost_bind, FreeM.eval_bind,
        FreeM.cost_pure, FreeM.eval_pure, add_zero, FreeM.cost_mapM, FreeM.eval_mapM,
        List.map_append, List.sum_append, List.flatMap_def, List.map_flatten, List.sum_flatten,
        List.map_map, Function.comp_def, Nat.add_assoc]
      refine ⟨?_, ?_, by simp [hd.failCost, fun b => (hrec b).failCost]⟩
      · by_cases hk1 : k ≤ 1
        · obtain rfl : P = [] := List.length_eq_zero_iff.mp (by omega)
          simp only [List.map_nil, List.sum_nil, zero_add, List.length_nil, Nat.sub_zero]
          grind [hd.countInl, SumQuery.countInl]
        · have hsum : (P.map fun b => (quotaSelect g 1 (L'.filter (g · = b))).cost oracle
              SumQuery.weightInl).sum ≤ 102 * L'.length :=
            ((List.sum_le_sum fun b _ => (hrec b).countInl).trans_eq
              (List.sum_map_mul_left ..)).trans
              (Nat.mul_le_mul_left _ (sum_length_filter_le g sc.nodup L'))
          grind [hd.countInl, SumQuery.countInl]
      · have h1 := (List.sum_le_sum fun b (_ : b ∈ P) =>
          ((hrec b).passCost.trans_eq (Nat.one_mul _)).trans
            (clog_add_one_le hlen ((List.length_filter_le _ _).trans (by omega)))).trans_eq
          (by rw [List.map_const', List.sum_const_nat])
        have h2 := hd.passCost.trans (Nat.mul_le_mul_left _ (clog_add_one_le hlen hH'len))
        have := congrArg (· * Nat.clog 2 xs.length) (Nat.add_sub_cancel' sc.len_le)
        grind [sc.len_le]

/-! ## Correctness -/

section Representatives

variable {W : Type} [LinearOrder W] (g : α → γ) (w : α → W) (adm : α → Prop)
  [DecidablePred adm]

omit [DecidableEq α] [DecidableEq γ] in
/-- `r` is the representative of its group among `xs`: an admissible item of `xs` whose weight is
at most that of every admissible item of `xs` in the same group ([KhannaPuttermanSong2026], §3.2,
p. 14). -/
@[expose] def IsGroupRepresentative (xs : List α) (r : α) : Prop :=
  r ∈ xs ∧ adm r ∧ ∀ y ∈ xs, adm y → g y = g r → w r ≤ w y

omit [DecidableEq α] in
instance (xs : List α) : DecidablePred (IsGroupRepresentative g w adm xs) := fun _ => by
  unfold IsGroupRepresentative
  infer_instance

omit [DecidableEq α] in
/-- The groups of the items of `xs` that contain an admissible item. -/
def admissibleGroups (xs : List α) : Finset γ := ((xs.filter adm).map g).toFinset

omit [DecidableEq α] in
@[simp] theorem mem_admissibleGroups {xs : List α} {c : γ} :
    c ∈ admissibleGroups g adm xs ↔ ∃ x ∈ xs, adm x ∧ g x = c := by
  simp [admissibleGroups, and_assoc]

variable {g w adm}

omit [DecidableEq α] [DecidableEq γ] [DecidablePred adm] in
/-- With distinct weights, each group has at most one representative. -/
theorem IsGroupRepresentative.eq (hw : Function.Injective w) {xs : List α} {x y : α}
    (hx : IsGroupRepresentative g w adm xs x) (hy : IsGroupRepresentative g w adm xs y)
    (hg : g x = g y) : x = y :=
  hw (le_antisymm (hx.2.2 y hy.1 hy.2.1 hg.symm) (hy.2.2 x hx.1 hx.2.1 hg))

omit [DecidableEq α] [DecidableEq γ] [DecidablePred adm] in
/-- Every admissible item's group has a representative, and it is no heavier than the item. -/
theorem exists_isGroupRepresentative {xs : List α} {x : α} (hx : x ∈ xs) (ha : adm x) :
    ∃ r, IsGroupRepresentative g w adm xs r ∧ g r = g x ∧ w r ≤ w x := by
  classical
  obtain ⟨r, hr, hmin⟩ :=
    Finset.exists_min_image (xs.toFinset.filter fun y => adm y ∧ g y = g x) w
      ⟨x, by simp [hx, ha]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hr hmin
  refine ⟨r, ⟨hr.1, hr.2.1, fun y hy hay hgy => hmin y ⟨hy, hay, hgy.trans hr.2.2⟩⟩,
    hr.2.2,
    hmin x ⟨hx, ha, rfl⟩⟩

omit [DecidableEq α] [DecidableEq γ] [DecidablePred adm] in
/-- Filtering a list by a predicate depending only on the group preserves group representatives in
kept groups. -/
private theorem IsGroupRepresentative.iff_filter_group {s : List α} {q : γ → Prop}
    [DecidablePred q] {r : α} :
    IsGroupRepresentative g w adm (s.filter fun x => decide (q (g x))) r ↔
      q (g r) ∧ IsGroupRepresentative g w adm s r := by
  simp only [IsGroupRepresentative, List.mem_filter, decide_eq_true_eq]
  grind

omit [DecidableEq α] [DecidableEq γ] [DecidablePred adm] in
/-- For a list `t` of items of `s` that keeps every admissible item of `s` lighter than one of its
items in the same group, an item of `t` represents its group in `s` exactly when it does in `t`. -/
private theorem IsGroupRepresentative.iff_of_closed {s t : List α} (hts : ∀ y ∈ t, y ∈ s)
    (hcl : ∀ x ∈ t, ∀ y ∈ s, adm y → g y = g x → w y < w x → y ∈ t) {x : α} (hx : x ∈ t) :
    IsGroupRepresentative g w adm s x ↔ IsGroupRepresentative g w adm t x := by
  unfold IsGroupRepresentative
  grind

variable (g w adm) in
/-- The representatives of the groups of `s`. -/
private def reps (s : List α) : Finset α := s.toFinset.filter (IsGroupRepresentative g w adm s)

variable (g w adm) in
/-- The number of representatives of `s` lighter than `r`. -/
private def rank (s : List α) (r : α) : ℕ := ((reps g w adm s).filter (w · < w r)).card

private theorem mem_reps {s : List α} {r : α} :
    r ∈ reps g w adm s ↔ IsGroupRepresentative g w adm s r := by
  simp only [reps, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  exact fun h => h.1

/-- Each group with an admissible item has exactly one representative. -/
private theorem card_reps (hw : Function.Injective w) (s : List α) :
    (reps g w adm s).card = (admissibleGroups g adm s).card := by
  have himg : (reps g w adm s).image g = admissibleGroups g adm s := Finset.ext fun c => by
    simp only [Finset.mem_image, mem_reps, mem_admissibleGroups]
    exact ⟨fun ⟨r, hr, hgr⟩ => ⟨r, hr.1, hr.2.1, hgr⟩, fun ⟨x, hx, ha, hgx⟩ =>
      let ⟨r, hr, hgr, _⟩ := exists_isGroupRepresentative (g := g) (w := w) hx ha
      ⟨r, hr, hgr.trans hgx⟩⟩
  rw [← himg, Finset.card_image_of_injOn]
  exact fun a ha b hb hab => (mem_reps.mp ha).eq hw (mem_reps.mp hb) hab

/-- In a list of a single group, no representative is lighter than another. -/
private theorem rank_eq_zero (hw : Function.Injective w) {s : List α} {r : α}
    (hr : IsGroupRepresentative g w adm s r) (hs : ∀ y ∈ s, g y = g r) :
    rank g w adm s r = 0 :=
  Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun y hy hlt =>
    hlt.ne (congrArg w ((mem_reps.mp hy).eq hw hr (hs y (mem_reps.mp hy).1)))

/-- The quota selection invariant: the output of `quotaSelect g k xs` for comparisons by `w` and
tests by `adm`. -/
private structure Spec (k : ℕ) (xs : List α) (res : QuotaSelection α) : Prop where
  mem_selected : ∀ r, r ∈ res.selected ↔ IsGroupRepresentative g w adm xs r ∧
    rank g w adm xs r < k
  nodup_selected : res.selected.Nodup
  nodup_failed : res.failed.Nodup
  failed : ∀ x ∈ res.failed, x ∈ xs ∧ ¬ adm x
  guarantee : ∀ e ∈ xs, e ∉ res.failed →
    (∀ r ∈ res.selected, g r = g e → w r ≤ w e) ∧
    ((∀ r ∈ res.selected, g r ≠ g e) →
      res.selected.length = k ∧ ∀ r ∈ res.selected, w r < w e)

/-- The selected weights form the initial subset of the representative weights. -/
private theorem Spec.length_selected {k : ℕ} {xs : List α} {res : QuotaSelection α}
    (h : Spec (g := g) (w := w) (adm := adm) k xs res) (hw : Function.Injective w) :
    res.selected.length = min k (admissibleGroups g adm xs).card := by
  have hweights : res.selected.toFinset.image w = ((reps g w adm xs).image w).lowest k := by
    ext a
    simp only [Finset.mem_lowest, Finset.filter_image, Finset.card_image_of_injective _ hw,
      Finset.mem_image, List.mem_toFinset, h.mem_selected, mem_reps, rank]
    exact ⟨fun ⟨r, ⟨hr, hk⟩, hwa⟩ => ⟨⟨r, hr, hwa⟩, hwa ▸ hk⟩,
      fun ⟨⟨r, hr, hwa⟩, hk⟩ => ⟨r, ⟨hr, hwa.symm ▸ hk⟩, hwa⟩⟩
  rw [← List.toFinset_card_of_nodup h.nodup_selected, ← Finset.card_image_of_injective _ hw,
    hweights, Finset.card_lowest, Finset.card_image_of_injective _ hw, card_reps hw]

/-- The invariant for an empty selection, when the quota is `0` or every item failed. -/
private theorem spec_nil {k : ℕ} {xs fl : List α} (h : k = 0 ∨ ∀ x ∈ xs, x ∈ fl)
    (hfl : fl.Nodup) (hfail : ∀ x ∈ fl, x ∈ xs ∧ ¬ adm x) :
    Spec (g := g) (w := w) (adm := adm) k xs ⟨[], fl⟩ :=
  ⟨fun r => by grind [IsGroupRepresentative], List.nodup_nil, hfl, hfail,
    fun e he hef => ⟨by simp, fun _ => ⟨by grind, by simp⟩⟩⟩

/-- Every representative has strictly fewer lighter representatives than the total count. -/
private theorem rank_lt_card_reps {s : List α} {r : α} (hr : IsGroupRepresentative g w adm s r) :
    rank g w adm s r < (reps g w adm s).card :=
  Finset.card_lt_card <|
    (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨r, mem_reps.mpr hr, by simp⟩

/-- Dropping known inadmissible items from `s` preserves `Spec`, prepending them to `failed`. -/
private theorem Spec.of_filter_inadm {k : ℕ} {s F : List α} {res : QuotaSelection α}
    (hF_nodup : F.Nodup) (hF_sub : ∀ x ∈ F, x ∈ s) (hF : ∀ x ∈ F, ¬ adm x)
    (h : Spec (g := g) (w := w) (adm := adm) k (s.filter (· ∉ F)) res) :
    Spec (g := g) (w := w) (adm := adm) k s ⟨res.selected, F ++ res.failed⟩ := by
  have hrep (r : α) : IsGroupRepresentative g w adm s r ↔
      IsGroupRepresentative g w adm (s.filter (· ∉ F)) r := by
    simp only [IsGroupRepresentative, List.mem_filter, decide_eq_true_eq]
    grind
  have hreps : reps g w adm s = reps g w adm (s.filter (· ∉ F)) :=
    Finset.ext fun r => by simp only [mem_reps, hrep]
  refine ⟨fun r => by simp only [h.mem_selected, hrep, rank, hreps], h.nodup_selected,
    hF_nodup.append h.nodup_failed fun a ha hb => by grind [h.failed a hb],
    fun z hz => (List.mem_append.mp hz).elim (fun h => ⟨hF_sub z h, hF z h⟩)
      fun hz => by grind [h.failed z hz],
    fun e he hef => ?_⟩
  simp only [List.mem_append, not_or] at hef
  exact h.guarantee e (List.mem_filter.mpr ⟨he, decide_eq_true hef.1⟩) hef.2

/-- Solving quota-`1` selection independently on each group bucket of a duplicate-free group cover
`P` of `s` yields a quota-`P.length` selection on `s`. -/
private theorem Spec.of_groupMap (hw : Function.Injective w) {s : List α} {P : List γ}
    (hP : P.Nodup) (hcover : ∀ x ∈ s, g x ∈ P) {f : γ → QuotaSelection α}
    (hf : ∀ c ∈ P, Spec (g := g) (w := w) (adm := adm) 1 (s.filter (g · = c)) (f c)) :
    Spec (g := g) (w := w) (adm := adm) P.length s
      ⟨P.flatMap fun c => (f c).selected, P.flatMap fun c => (f c).failed⟩ := by
  have hsel {c} (hc : c ∈ P) (r : α) : r ∈ (f c).selected ↔
      g r = c ∧ IsGroupRepresentative g w adm s r := by
    rw [(hf c hc).mem_selected, IsGroupRepresentative.iff_filter_group (q := (· = c))]
    exact ⟨And.left, fun h => ⟨h, (rank_eq_zero hw
      ((IsGroupRepresentative.iff_filter_group (q := (· = c))).mpr h) (by simp [h.1])).symm ▸
        Nat.zero_lt_one⟩⟩
  have hfail {c} (hc : c ∈ P) {x} (hx : x ∈ (f c).failed) : x ∈ s ∧ g x = c ∧ ¬ adm x := by
    grind [(hf c hc).failed x hx]
  have hnodup (sel : QuotaSelection α → List α)
      (h : ∀ c ∈ P, (sel (f c)).Nodup ∧ ∀ x ∈ sel (f c), g x = c) :=
    List.nodup_flatMap.mpr ⟨fun c hc => (h c hc).1,
      hP.pairwise_of_forall_ne fun a ha b hb hab x hxa hxb =>
        hab (((h a ha).2 x hxa).symm.trans ((h b hb).2 x hxb))⟩
  have hcard : (reps g w adm s).card ≤ P.length := by
    rw [card_reps hw, ← List.toFinset_card_of_nodup hP]
    exact Finset.card_le_card fun c hc => by
      simp only [mem_admissibleGroups, List.mem_toFinset] at hc ⊢; grind
  refine ⟨fun r => ?_,
    hnodup (·.selected) fun c hc => ⟨(hf c hc).nodup_selected, fun x hx => ((hsel hc x).mp hx).1⟩,
    hnodup (·.failed) fun c hc => ⟨(hf c hc).nodup_failed, fun x hx => (hfail hc hx).2.1⟩,
    fun x hx => by simp only [List.mem_flatMap] at hx; grind,
    fun e he hef => ?_⟩
  · simp only [List.mem_flatMap]
    exact ⟨fun ⟨_, hc, hr⟩ => ⟨((hsel hc r).mp hr).2,
        (rank_lt_card_reps ((hsel hc r).mp hr).2).trans_le hcard⟩,
      fun ⟨hr, _⟩ => ⟨g r, hcover r hr.1, (hsel (hcover r hr.1) r).mpr ⟨rfl, hr⟩⟩⟩
  · have hgP := hcover e he
    obtain ⟨hg1, hg2⟩ := (hf (g e) hgP).guarantee e
      (List.mem_filter.mpr ⟨he, decide_eq_true rfl⟩) (by grind)
    refine ⟨fun r hr hgr => ?_, fun hnone => ?_⟩
    · obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.mp hr
      exact hg1 r (((hsel hc r).mp hrc).1.symm.trans hgr ▸ hrc) hgr
    · obtain ⟨r, hr⟩ := List.length_pos_iff_exists_mem.mp
        ((hg2 fun r hr => hnone r (List.mem_flatMap.mpr ⟨g e, hgP, hr⟩)).1.symm ▸ Nat.zero_lt_one)
      exact (hnone r (List.mem_flatMap.mpr ⟨g e, hgP, hr⟩) ((hsel hgP r).mp hr).1).elim

omit [DecidableEq α] [DecidableEq γ] [DecidablePred adm] in
private theorem WeightSplit.rep_L_iff {xs L H : List α} (hs : WeightSplit w xs L H) {x : α}
    (hx : x ∈ L) : IsGroupRepresentative g w adm xs x ↔ IsGroupRepresentative g w adm L x :=
  IsGroupRepresentative.iff_of_closed hs.mem_L
    (fun _ hx' _ hy _ _ hlt => hs.down_L hy hx' hlt.le) hx

private theorem WeightSplit.rank_L {xs L H : List α} (hs : WeightSplit w xs L H) {r : α}
    (hr : r ∈ L) : rank g w adm xs r = rank g w adm L r :=
  congrArg Finset.card <| Finset.ext fun y => by
    simp only [Finset.mem_filter, mem_reps]
    exact ⟨fun h => ⟨(hs.rep_L_iff (hs.down_L h.1.1 hr h.2.le)).mp h.1, h.2⟩,
      fun h => ⟨(hs.rep_L_iff h.1.1).mpr h.1, h.2⟩⟩

/-- Lifting a quota-`k` selection from the lower half `L` to `xs` when `L` already contains at
least `k` admissible groups. -/
private theorem WeightSplit.spec_left {xs L H : List α} (hs : WeightSplit w xs L H)
    (hw : Function.Injective w) {k : ℕ} {res : QuotaSelection α}
    (hkL : k ≤ (admissibleGroups g adm L).card)
    (hL : Spec (g := g) (w := w) (adm := adm) k L res) :
    Spec (g := g) (w := w) (adm := adm) k xs res := by
  have hlen : res.selected.length = k := (hL.length_selected hw).trans (min_eq_left hkL)
  have hSL : ∀ r ∈ res.selected, r ∈ L := fun r hr => ((hL.mem_selected r).mp hr).1.1
  refine ⟨fun r => ?_, hL.nodup_selected, hL.nodup_failed,
    fun x hx => ⟨hs.mem_L x (hL.failed x hx).1, (hL.failed x hx).2⟩, fun e he hef => ?_⟩
  · rw [hL.mem_selected]
    refine ⟨fun ⟨hr, hrk⟩ => ⟨(hs.rep_L_iff hr.1).mpr hr, by rwa [hs.rank_L hr.1]⟩,
      fun ⟨hr, hrk⟩ => (hs.cover r hr.1).elim
        (fun hrL => ⟨(hs.rep_L_iff hrL).mp hr, by rwa [← hs.rank_L hrL]⟩)
        fun hrH => absurd hrk (not_lt.mpr <|
          (hkL.trans_eq (card_reps hw L).symm).trans <| Finset.card_le_card fun y hy =>
            Finset.mem_filter.mpr
              ⟨mem_reps.mpr ((hs.rep_L_iff (mem_reps.mp hy).1).mpr (mem_reps.mp hy)),
                hs.lt y (mem_reps.mp hy).1 r hrH⟩)⟩
  · exact (hs.cover e he).elim (fun heL => hL.guarantee e heL hef)
      fun heH => ⟨fun r hr _ => (hs.lt r (hSL r hr) e heH).le,
        fun _ => ⟨hlen, fun r hr => hs.lt r (hSL r hr) e heH⟩⟩

/-- Combining a full representative selection on the lower half `L` (whose admissible groups are
exactly `P`, with `P.length ≤ k`) and a quota-`(k - P.length)` selection on the remaining groups
of `H` yields a quota-`k` selection on `xs`. -/
private theorem WeightSplit.spec_split {xs L H : List α} (hs : WeightSplit w xs L H)
    (hw : Function.Injective w) {k : ℕ} {P : List γ} (hP : P.Nodup) (hPk : P.length ≤ k)
    (hGL : admissibleGroups g adm L = P.toFinset) {rL rH : QuotaSelection α}
    (hL : Spec (g := g) (w := w) (adm := adm) P.length L rL)
    (hH : Spec (g := g) (w := w) (adm := adm) (k - P.length) (H.filter (g · ∉ P)) rH)
    (hcovL : ∀ x ∈ L, g x ∈ P ∨ x ∈ rL.failed) :
    Spec (g := g) (w := w) (adm := adm) k xs
      ⟨rL.selected ++ rH.selected, rL.failed ++ rH.failed⟩ := by
  set H' := H.filter (g · ∉ P)
  have memH' (x : α) : x ∈ H' ↔ x ∈ H ∧ g x ∉ P := by simp [H']
  have hGL' (c : γ) : c ∈ P ↔ ∃ x ∈ L, adm x ∧ g x = c :=
    List.mem_toFinset.symm.trans (hGL ▸ mem_admissibleGroups g adm)
  have hrepsL : (reps g w adm L).card = P.length :=
    (card_reps hw L).trans (hGL ▸ List.toFinset_card_of_nodup hP)
  have repH {x} (hx : x ∈ H') := IsGroupRepresentative.iff_of_closed (g := g) (w := w)
    (adm := adm) (fun _ h => hs.mem_H _ ((memH' _).mp h).1)
    (fun x hx y hy ha hg _ => let hgx := hg ▸ ((memH' x).mp hx).2
      (memH' y).mpr ⟨(hs.cover y hy).resolve_left fun h => hgx ((hGL' _).mpr ⟨y, h, ha, rfl⟩),
        hgx⟩) hx
  have toH' {x} (hx : x ∈ H) (h : IsGroupRepresentative g w adm xs x) : x ∈ H' :=
    (memH' x).mpr ⟨hx, fun hgP => let ⟨z, hz, haz, hgz⟩ := (hGL' _).mp hgP
      (h.2.2 z (hs.mem_L z hz) haz hgz).not_gt (hs.lt z hz x hx)⟩
  have rankH {r} (hr : r ∈ H) : rank g w adm xs r = P.length + rank g w adm H' r := by
    rw [rank, rank, ← hrepsL, ← Finset.card_union_of_disjoint <| Finset.disjoint_left.2 fun y a b =>
      hs.not_mem_H (mem_reps.mp a).1 ((memH' y).mp (mem_reps.mp (Finset.mem_filter.mp b).1).1).1]
    exact congrArg Finset.card <| Finset.ext fun y => by
      simp only [Finset.mem_filter, Finset.mem_union, mem_reps]
      exact ⟨fun ⟨hy, hlt⟩ => (hs.cover y hy.1).imp (fun hyL => (hs.rep_L_iff hyL).mp hy)
        fun hyH => ⟨(repH (toH' hyH hy)).mp hy, hlt⟩,
        fun h => h.elim (fun hy => ⟨(hs.rep_L_iff hy.1).mpr hy, hs.lt y hy.1 r hr⟩)
          fun ⟨hy, hlt⟩ => ⟨(repH hy.1).mpr hy, hlt⟩⟩
  have selL_iff (r : α) : r ∈ rL.selected ↔ IsGroupRepresentative g w adm L r :=
    (hL.mem_selected r).trans ⟨And.left, fun hr => ⟨hr, hrepsL ▸ rank_lt_card_reps hr⟩⟩
  have selL_sub {r} (hr : r ∈ rL.selected) : r ∈ L := ((selL_iff r).mp hr).1
  have selH_sub {r} (hr : r ∈ rH.selected) := (memH' r).mp ((hH.mem_selected r).mp hr).1.1
  refine ⟨fun r => ?_,
    hL.nodup_selected.append hH.nodup_selected fun _ ha hb =>
      hs.not_mem_H (selL_sub ha) (selH_sub hb).1,
    hL.nodup_failed.append hH.nodup_failed fun a ha hb =>
      hs.not_mem_H (hL.failed a ha).1 ((memH' a).mp (hH.failed a hb).1).1,
    List.forall_mem_append.mpr ⟨fun z hz => ⟨hs.mem_L z (hL.failed z hz).1, (hL.failed z hz).2⟩,
      fun z hz => ⟨hs.mem_H z ((memH' z).mp (hH.failed z hz).1).1, (hH.failed z hz).2⟩⟩,
    fun e he hef => ?_⟩
  · rw [List.mem_append, selL_iff, hH.mem_selected]
    refine ⟨fun h => h.elim
      (fun hr => ⟨(hs.rep_L_iff hr.1).mpr hr, by grind [hs.rank_L hr.1, rank_lt_card_reps hr]⟩)
      (fun ⟨hr, hrk⟩ => ⟨(repH hr.1).mpr hr, by grind [rankH ((memH' r).mp hr.1).1]⟩),
      fun ⟨hr, hrk⟩ => (hs.cover r hr.1).imp (fun hrL => (hs.rep_L_iff hrL).mp hr) fun hrH =>
        ⟨(repH (toH' hrH hr)).mp hr, by grind [rankH hrH]⟩⟩
  · simp only [List.mem_append, not_or] at hef
    simp only [List.forall_mem_append]
    by_cases hgP : g e ∈ P
    · obtain ⟨x, hx, ha, hgx⟩ := (hGL' _).mp hgP
      obtain ⟨r₀, hr₀, hgr₀, -⟩ := exists_isGroupRepresentative (g := g) (w := w) hx ha
      exact ⟨⟨fun r hr hgr => (hs.cover e he).elim (fun h => (hL.guarantee e h hef.1).1 r hr hgr)
          fun h => (hs.lt r (selL_sub hr) e h).le,
        fun r hr hgr => ((selH_sub hr).2 (hgr ▸ hgP)).elim⟩,
        fun h => absurd (hgr₀.trans hgx) (h.1 r₀ ((selL_iff r₀).mpr hr₀))⟩
    · have heH : e ∈ H := (hs.cover e he).resolve_left fun heL => (hcovL e heL).elim hgP hef.1
      obtain ⟨IHa, IHb⟩ := hH.guarantee e ((memH' e).mpr ⟨heH, hgP⟩) hef.2
      exact ⟨⟨fun r hr hgr => (hgP (hgr ▸ (hGL' _).mpr
            ⟨r, selL_sub hr, ((selL_iff r).mp hr).2.1, rfl⟩)).elim, IHa⟩,
        fun h => let ⟨hlenH, hltH⟩ := IHb h.2
          ⟨by simp only [List.length_append, hL.length_selected hw, ← card_reps hw, hrepsL,
                min_self, hlenH]; omega,
           fun r hr => hs.lt r (selL_sub hr) e heH, hltH⟩⟩

private theorem quotaSelect_spec (hw : Function.Injective w)
    (oracle : {ι : Type} → CmpTestQuery α ι → ι)
    (hcmp : ∀ a b, oracle (.inl (.le a b)) = decide (w a ≤ w b))
    (htest : ∀ a, oracle (.inr (.test a)) = decide (adm a)) (n : ℕ) :
    ∀ (k : ℕ) (xs : List α), xs.length = n → xs.Nodup →
      Spec (g := g) (w := w) (adm := adm) k xs ((quotaSelect g k xs).eval oracle) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rintro k xs rfl hxs
  by_cases hk : k = 0
  · rw [quotaSelect.eq_def]
    simpa only [hk, ite_true, FreeM.eval_pure] using
      spec_nil (Or.inl rfl) List.nodup_nil (by simp)
  rcases xs with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · simpa only [quotaSelect, hk, ite_false, FreeM.eval_pure] using
      spec_nil (Or.inr (by simp)) List.nodup_nil (by simp)
  · rw [quotaSelect]
    simp only [hk, ite_false, FreeM.eval_bind, SumQuery.liftInr, FreeM.eval_lift, htest]
    by_cases hx : adm x
    · simp only [hx, decide_true, ite_true, FreeM.eval_pure]
      have hrep : IsGroupRepresentative g w adm [x] x := by simp [IsGroupRepresentative, hx]
      refine ⟨fun r => by grind [rank_eq_zero hw hrep (by simp), IsGroupRepresentative],
        List.nodup_singleton x, List.nodup_nil, by simp, by simp⟩
    · simp only [hx, decide_false, Bool.false_eq_true, ite_false, FreeM.eval_pure]
      exact spec_nil (Or.inr (by simp)) (List.nodup_singleton x) (by simp [hx])
  · rw [quotaSelect]
    simp only [hk, ite_false]
    have hlen : 2 ≤ (x :: y :: zs).length := by simp
    generalize x :: y :: zs = xs at *
    obtain ⟨L, H, hms, hLlen, hHlen, hs, nodupL, nodupH⟩ :=
      eval_medianSplit w hw (fun q => oracle (.inl q)) hcmp hxs
        (List.ne_nil_of_length_pos (by omega))
    rcases hsc : (scanTests g k L).eval oracle with ⟨P, F⟩
    have sc := scanTests_spec oracle g (fun _ => 0) k L hsc
    simp only [FreeM.eval_bind, FreeM.eval_liftM, SumQuery.liftInl, FreeM.eval_lift, hms, hLlen.le,
      hHlen.le, and_self, ite_true, hsc]
    have hP : ∀ c ∈ P, ∃ x ∈ L, adm x ∧ g x = c := by simpa [htest] using sc.passed
    have hF : ∀ x ∈ F, ¬ adm x := by simpa [htest] using sc.failed
    have hL'len : (L.filter (· ∉ F)).length ≤ L.length := List.length_filter_le _ _
    by_cases hkP : k ≤ P.length
    · simp only [hkP, ite_true, FreeM.eval_bind, FreeM.eval_pure]
      have hkL : k ≤ (admissibleGroups g adm L).card := hkP.trans <|
        (List.toFinset_card_of_nodup sc.nodup).ge.trans <| Finset.card_le_card fun c hc => by
          simp only [mem_admissibleGroups, List.mem_toFinset] at hc ⊢; grind
      exact hs.spec_left hw hkL <|
        (ih (L.filter (· ∉ F)).length (by omega) k _ rfl (nodupL.filter _)).of_filter_inadm
          (sc.sublist.nodup nodupL) sc.sublist.subset hF
    · simp only [hkP, ite_false, FreeM.eval_bind, FreeM.eval_mapM, List.flatMap_map,
        FreeM.eval_pure]
      have hPk : P.length < k := by omega
      have hGL : admissibleGroups g adm L = P.toFinset := Finset.ext fun c => by
        simp only [mem_admissibleGroups, List.mem_toFinset]; grind [sc.exhaust hPk]
      have hL := (Spec.of_groupMap hw sc.nodup (fun x hx => by grind [sc.exhaust hPk x])
        fun c _ => ih _ ((List.length_filter_le _ _).trans_lt (by omega)) 1 _ rfl
          ((nodupL.filter _).filter _)).of_filter_inadm
        (sc.sublist.nodup nodupL) sc.sublist.subset hF
      have hH := ih _ ((List.length_filter_le _ _).trans_lt (by omega)) (k - P.length)
        (H.filter (g · ∉ P)) rfl (nodupH.filter _)
      exact hs.spec_split hw sc.nodup sc.len_le hGL hL hH fun x hx => by grind [sc.exhaust hPk x]

/-! ## Main results -/

variable (g) {k : ℕ} {xs : List α}

private theorem quotaSelect_spec_oracleOf (hw : Function.Injective w) (hxs : xs.Nodup) :
    Spec (g := g) (w := w) (adm := adm) k xs
      ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)) :=
  quotaSelect_spec hw _ (fun _ _ => rfl) (fun _ => rfl) _ k xs rfl hxs

/-- **Quota selection is correct**, a step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026]
(the paper's Lemma 3.3, §3.2, p. 16). Against comparisons by an injective weight `w` and tests by
`adm`, `quotaSelect g k xs` selects exactly the representatives with fewer than `k` lighter
representatives: the `k` lightest representatives, or all of them if there are fewer than `k`. -/
theorem mem_selected_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) (r : α) :
    r ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected ↔
      IsGroupRepresentative g w adm xs r ∧
        (xs.toFinset.filter fun y => IsGroupRepresentative g w adm xs y ∧ w y < w r).card < k := by
  simpa only [rank, reps, Finset.filter_filter] using
    (quotaSelect_spec_oracleOf g hw hxs).mem_selected r

/-- Quota selection selects no item twice. -/
theorem nodup_selected_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) :
    ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected.Nodup :=
  (quotaSelect_spec_oracleOf g hw hxs).nodup_selected

/-- Quota selection selects `min k c` items, where `c` is the number of groups with an admissible
item. -/
theorem length_selected_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) :
    ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected.length =
      min k (admissibleGroups g adm xs).card :=
  (quotaSelect_spec_oracleOf g hw hxs).length_selected hw

/-- The items reported as failed are distinct inadmissible items of the input. -/
theorem failed_quotaSelect (hw : Function.Injective w) (hxs : xs.Nodup) :
    ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).failed.Nodup ∧
      ∀ x ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).failed, x ∈ xs ∧ ¬ adm x :=
  let h := quotaSelect_spec_oracleOf g hw hxs
  ⟨h.nodup_failed, h.failed⟩

/-- **The guarantee of quota selection used by the batch procedure** ([KhannaPuttermanSong2026],
§3.2, proof of Lemma 3.2, p. 15). Let `R'` be the items whose test failed. For every input item
`e ∉ R'`, admissible or not: a selected item in the group of `e` weighs at most `w e`; and if no
item of its group is selected, then exactly `k` items are selected, all lighter than `e`.

The source argues the second part by noting that an untested item could be made admissible
without changing the run; here it is proved directly, by induction along the recursion. -/
theorem quotaSelect_guarantee (hw : Function.Injective w) (hxs : xs.Nodup) {e : α} (he : e ∈ xs)
    (hef : e ∉ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).failed) :
    (∀ r ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected,
        g r = g e → w r ≤ w e) ∧
      ((∀ r ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected, g r ≠ g e) →
        ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected.length = k ∧
          ∀ r ∈ ((quotaSelect g k xs).eval (CmpTestQuery.oracleOf w adm)).selected, w r < w e) :=
  (quotaSelect_spec_oracleOf g hw hxs).guarantee e he hef

end Representatives

variable (g : α → γ) (k : ℕ) (xs : List α)

/-- **Comparison bound for quota selection**, a step in the proof of Theorem 4.1 of
[KhannaPuttermanSong2026] (the paper's Lemma 3.3, §3.2, p. 16). For every oracle,
`quotaSelect g k xs` makes at most `204 * xs.length` comparisons. -/
theorem countInl_quotaSelect_le (oracle : {ι : Type} → CmpTestQuery α ι → ι) :
    SumQuery.countInl oracle (quotaSelect g k xs) ≤ 204 * xs.length := by
  have h := (quotaSelect_cost oracle g (fun _ => 0) _ k xs rfl).countInl
  split_ifs at h <;> omega

/-- **Successful-test bound for quota selection**, a step in the proof of Theorem 4.1 of
[KhannaPuttermanSong2026] (the paper's Lemma 3.3, §3.2, p. 16). For every oracle,
`quotaSelect g k xs` makes at most `k * (⌈log₂ m⌉ + 1)` tests answered `true`, where
`m = xs.length`. -/
theorem cost_passWeight_quotaSelect_le (oracle : {ι : Type} → CmpTestQuery α ι → ι) :
    (quotaSelect g k xs).cost oracle (CmpTestQuery.passWeight oracle) ≤
      k * (Nat.clog 2 xs.length + 1) :=
  (quotaSelect_cost oracle g (fun _ => 0) _ k xs rfl).passCost

/-- For every oracle and every cost `c` of a failed test, the failed tests of `quotaSelect g k xs`
cost `∑ c x` over the items `x` it reports as failed: each reported item failed exactly one test,
and no other test failed. -/
theorem cost_failCost_quotaSelect (oracle : {ι : Type} → CmpTestQuery α ι → ι) (c : α → ℕ) :
    (quotaSelect g k xs).cost oracle (CmpTestQuery.failCost oracle c) =
      (((quotaSelect g k xs).eval oracle).failed.map c).sum :=
  (quotaSelect_cost oracle g c _ k xs rfl).failCost

/-- For every oracle, the tests of `quotaSelect g k xs` answered `false` are as many as the items
it reports as failed. -/
theorem cost_failWeight_quotaSelect (oracle : {ι : Type} → CmpTestQuery α ι → ι) :
    (quotaSelect g k xs).cost oracle (CmpTestQuery.failWeight oracle) =
      ((quotaSelect g k xs).eval oracle).failed.length := by
  have h : (fun {ι} (q : CmpTestQuery α ι) => CmpTestQuery.failWeight oracle q) =
      fun {ι} q => CmpTestQuery.failCost oracle (fun _ => 1) q := by
    funext ι q
    rcases q with q | ⟨a⟩ <;> rfl
  simpa [h] using cost_failCost_quotaSelect g k xs oracle (fun _ => 1)

/-- **Failed tests of quota selection**: no item fails twice. Against comparisons by an injective
weight and tests by `adm`, the tests answered `false` are at most the inadmissible items of the
input. -/
theorem cost_failWeight_quotaSelect_le {W : Type} [LinearOrder W] {w : α → W}
    (hw : Function.Injective w) {adm : α → Prop} [DecidablePred adm] {xs : List α}
    (hxs : xs.Nodup) :
    (quotaSelect g k xs).cost (CmpTestQuery.oracleOf w adm)
        (CmpTestQuery.failWeight (CmpTestQuery.oracleOf w adm)) ≤
      (xs.toFinset.filter fun x => ¬ adm x).card := by
  obtain ⟨hnd, hmem⟩ := failed_quotaSelect (k := k) (adm := adm) g hw hxs
  rw [cost_failWeight_quotaSelect, ← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card fun x hx => by simpa using hmem x (List.mem_toFinset.mp hx)

end Cslib.Query
