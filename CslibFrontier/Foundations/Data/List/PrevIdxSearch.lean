/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.PrevIdx
import CslibFrontier.Foundations.Data.Option

/-!
# Budgeted searches for the last match before a cutoff

A budgeted search for `listPrevIdx?` answers with a `PrevResult`: a hit, a certified miss, or
`unknown` when its budget runs out. `PrevResult.Sound` relates an answer to the exact search, so
`unknown` is always sound, and `PrevResult.sound_pred_append` combines the searches of the two
parts of a concatenation with a budgeted fallback into the left part. A search for a key whose
occurrences lie in one part shifts that part's answer (`PrevResult.shift`), and a search for
several keys takes the maximum of their answers (`PrevResult.max`, `PrevResult.maxList`). The
budget lemmas bound how much of the budget such combinations spend when the parts never answer
`unknown`.

`replicatePrevSearch` searches a concatenation of `m` equal-length blocks whose matches lie in a
stride-`n` interval `[lo, hi)`, such as the copies of a replicated circuit. It clips the blocks to
the interval and to the cutoff, then runs `replicatePrevLoop`, which calls a search inside each
block, given as a callback, from the last block downward while its budget lasts.

## Main definitions

* `PrevResult`, `PrevResult.Sound`: the three-valued answer of a budgeted search and its meaning.
* `PrevResult.shift`, `PrevResult.max`, `PrevResult.maxList`: translating and combining answers.
* `replicatePrevLoop`, `replicatePrevSearch`: the budgeted search over equal-length blocks.

## Main results

* `PrevResult.sound_pred_append`: a budgeted search of a concatenation is sound if the searches
  of its parts are.
* `PrevResult.sound_append_right`, `PrevResult.sound_append_fallback`: the same for a key that
  occurs only in the right part, and for a key that the right part reads only as itself.
* `PrevResult.sound_maxList`: searching every key soundly is sound for the maximum answer.
* `PrevResult.budget_maxList`: if each search started with at least `C` budget answers and spends
  at most `C`, then their maximum over `l` keys, started with at least `l * C` budget, answers and
  spends at most `l * C`.
* `PrevResult.budget_fallback`: if a search answers leaving at least `r`, and its fallback started
  with at least `r` answers leaving at least `target`, then the combined search answers leaving at
  least `target`.
* `listPrevIdx?_eq_none_of_support`: a predicate supported in an empty interval has no match.
* `replicatePrevLoop_sound`, `replicatePrevSearch_sound`: the search over blocks is sound if each
  block's search is.
-/

@[expose] public section

namespace Cslib

variable {α : Type*}

/-! ### Sound three-valued previous-index result -/

/-- Result of a budgeted previous-consumer search: exact match `hit j`, certified absence `miss`,
or `unknown` when a budget was exhausted. -/
inductive PrevResult where
  /-- The search found the index `j`. -/
  | hit (j : ℕ)
  /-- The search certified that there is no index. -/
  | miss
  /-- The search ran out of budget. -/
  | unknown
  deriving DecidableEq

namespace PrevResult

/-- Convert an exact `Option ℕ` to a `PrevResult`. -/
def ofOption : Option ℕ → PrevResult
  | some j => hit j
  | none => miss

/-- A `PrevResult` is sound for `target : Option ℕ` if `hit j` means `target = some j` and `miss`
means `target = none`. -/
def Sound (r : PrevResult) (target : Option ℕ) : Prop :=
  match r with
  | hit j => target = some j
  | miss => target = none
  | unknown => True

/-- An exact answer is sound for itself. -/
theorem sound_ofOption (x : Option ℕ) : Sound (ofOption x) x := by
  cases x <;> rfl

/-- Search a concatenation with a cutoff. Either the right part is pruned
(the cutoff lies in the left part, or the predicate misses on the right),
or a right miss gives the left part one less unit of fallback budget. -/
theorem sound_pred_append {off budget k : ℕ} {l r : List α} {P : α → Bool}
    {left right : PrevResult} {skipRight skipLeft : Prop}
    [Decidable skipRight] [Decidable skipLeft] {fallback : ℕ → PrevResult}
    (hlen : l.length = off) (hshort : k ≤ off → skipRight)
    (hprune : skipRight → off < k → listPrevIdx? r P (k - off) = none)
    (hl : skipRight → left.Sound (listPrevIdx? l P k))
    (hr : right.Sound (listPrevIdx? r P (k - off)))
    (hs : skipLeft → listPrevIdx? l P off = none)
    (hf : ∀ b, (fallback b).Sound (listPrevIdx? l P off)) :
    (if skipRight then left else
      match (generalizing := false) right with
      | hit j => hit (off + j)
      | unknown => unknown
      | miss => if skipLeft then miss else match budget with
        | 0 => unknown
        | b + 1 => fallback b).Sound (listPrevIdx? (l ++ r) P k) := by
  rw [listPrevIdx?_append, hlen]
  by_cases hk : k ≤ off
  · rw [ite_eq_left hk, ite_eq_left (hshort hk)]
    exact hl (hshort hk)
  rw [ite_eq_right hk]
  by_cases h : skipRight
  · rw [ite_eq_left h, hprune h (lt_of_not_ge hk)]
    simpa only [listPrevIdx?_of_length_le (l := l) (k := k) (by omega), hlen] using hl h
  rw [ite_eq_right h]
  cases right <;> simp only [Sound] at hr
  · rw [hr]
    rfl
  · rw [hr]
    dsimp only
    split
    · exact hs ‹_›
    · cases budget with | zero => trivial | succ b => exact hf b
  · trivial

/-! ### Combining results -/

/-- Shift a hit index right by `off`. -/
def shift (off : ℕ) : PrevResult → PrevResult
  | hit j => hit (off + j)
  | miss => miss
  | unknown => unknown

/-- Maximum of two results; `unknown` propagates. -/
def max : PrevResult → PrevResult → PrevResult
  | hit a, hit b => hit (Nat.max a b)
  | hit a, miss => hit a
  | miss, hit b => hit b
  | miss, miss => miss
  | _, _ => unknown

/-- Shifting a sound result is sound for the shifted answer. -/
theorem sound_shift {r : PrevResult} {x : Option ℕ} (off : ℕ) (h : r.Sound x) :
    (r.shift off).Sound (x.map (off + ·)) := by
  cases r <;> simp_all [Sound, shift]

/-- The maximum of two sound results is sound for the maximum of the answers. -/
theorem sound_max {r₁ r₂ : PrevResult} {x₁ x₂ : Option ℕ}
    (h₁ : r₁.Sound x₁) (h₂ : r₂.Sound x₂) : (r₁.max r₂).Sound (Max.max x₁ x₂) := by
  cases r₁ <;> cases r₂ <;> simp_all [Sound, max]

/-- `PrevResult.max` is associative. -/
theorem max_assoc (a b c : PrevResult) : (a.max b).max c = a.max (b.max c) := by
  cases a <;> cases b <;> cases c <;> simp [max, Nat.max_assoc]

/-- A miss is a left identity of `PrevResult.max`. -/
theorem miss_max (a : PrevResult) : miss.max a = a := by
  cases a <;> rfl

/-- Searching the right part first either produces a translated hit, exhausts the
budget, or passes the remaining budget to the left part. -/
theorem sound_fallback {off : ℕ} {r : PrevResult × ℕ} {x y : Option ℕ}
    {fallback : ℕ → PrevResult × ℕ} (hr : r.1.Sound y)
    (hf : ∀ b, (fallback b).1.Sound x) :
    (match r with
     | (.hit j, b) => (hit (off + j), b)
     | (.unknown, b) => (unknown, b)
     | (.miss, b) => fallback b).1.Sound
      (match (generalizing := false) y with | some j => some (off + j) | none => x) := by
  obtain ⟨r, b⟩ := r
  cases r <;> simp only [Sound] at hr
  · rw [hr]
    rfl
  · rw [hr]
    exact hf b
  · trivial

/-- If the key does not occur in the left part and has the single preimage `u` in the right
part, a search of the right part for `u`, shifted by the length of the left part, is sound for
the concatenation. This also handles a cutoff inside the left part. -/
theorem sound_append_right [BEq α] [LawfulBEq α] {β : Type*} [BEq β] [LawfulBEq β]
    {l : List α} {r : List β} {f : β → α} {w : α} {u : β} {off k b : ℕ} {res : PrevResult × ℕ}
    (hlen : l.length = off) (hl : w ∉ l) (hr : ∀ x ∈ r, f x = w ↔ x = u)
    (hs : res.1.Sound (listPrevIdx? r (· == u) (k - off))) :
    (if k ≤ off then (miss, b) else (res.1.shift off, res.2)).1.Sound
      (listPrevIdx? (l ++ r.map f) (· == w) k) := by
  simp only [listPrevIdx?_append, hlen, listPrevIdx?_map_beq hr, listPrevIdx?_beq_eq_none hl]
  split
  · rfl
  · have h := sound_shift off hs
    cases e : listPrevIdx? r (· == u) (k - off) <;> rw [e] at h <;> exact h

/-- If the right part reads the key `w` only as itself, searching the right part first and, on a
miss, the whole left part with the remaining budget is sound for the concatenation. A cutoff
inside the left part searches only the left part. -/
theorem sound_append_fallback [BEq α] [LawfulBEq α] {l r : List α} {f : α → α} {w : α}
    {off k b : ℕ} {left : ℕ → ℕ → PrevResult × ℕ} {right : PrevResult × ℕ}
    (hlen : l.length = off) (hf : ∀ x ∈ r, f x = w ↔ x = w)
    (hl : ∀ b j, (left b j).1.Sound (listPrevIdx? l (· == w) j))
    (hr : right.1.Sound (listPrevIdx? r (· == w) (k - off))) :
    (if k ≤ off then left b k else
      match (generalizing := false) right with
      | (.hit j, b') => (hit (off + j), b')
      | (.unknown, b') => (unknown, b')
      | (.miss, b') => left b' off).1.Sound (listPrevIdx? (l ++ r.map f) (· == w) k) := by
  rw [listPrevIdx?_append, hlen]
  split
  · exact hl b k
  · rw [listPrevIdx?_map_beq hf]
    exact sound_fallback hr fun b' => hl b' off

/-- Run a budgeted search `f` for every key in `os`, passing the remaining budget along, and take
the `PrevResult.max` of the results. -/
def maxList {β : Type*} (f : ℕ → β → PrevResult × ℕ) : ℕ → List β → PrevResult × ℕ
  | rem, [] => (miss, rem)
  | rem, o :: os =>
    let r₁ := f rem o
    let r₂ := maxList f r₁.2 os
    (r₁.1.max r₂.1, r₂.2)

/-- Searching every key soundly is sound for the maximum of the answers. -/
theorem sound_maxList {β : Type*} {f : ℕ → β → PrevResult × ℕ} {g : β → Option ℕ}
    (hf : ∀ rem o, (f rem o).1.Sound (g o)) :
    ∀ rem os, (maxList f rem os).1.Sound ((os.map g).foldr Max.max none)
  | _, [] => rfl
  | rem, o :: os => sound_max (hf rem o) (sound_maxList hf (f rem o).2 os)

/-! ### Budgets -/

/-- An exact answer is never `unknown`. -/
@[simp] theorem ofOption_ne_unknown (x : Option ℕ) : ofOption x ≠ unknown := by
  cases x <;> simp [ofOption]

/-- Shifting keeps a known answer known. -/
theorem shift_ne_unknown {r : PrevResult} (off : ℕ) (h : r ≠ unknown) : r.shift off ≠ unknown := by
  cases r <;> simp_all [shift]

/-- If every search of a key in `os` that starts with at least `C` budget answers and spends at
most `C`, then `maxList` over `os`, started with at least `os.length * C` budget, answers and
spends at most `os.length * C`. -/
theorem budget_maxList {β : Type*} {f : ℕ → β → PrevResult × ℕ} {C : ℕ} :
    ∀ (os : List β) (rem : ℕ),
      (∀ r o, o ∈ os → C ≤ r → (f r o).1 ≠ unknown ∧ r - C ≤ (f r o).2) →
      os.length * C ≤ rem →
      (maxList f rem os).1 ≠ unknown ∧ rem - os.length * C ≤ (maxList f rem os).2
  | [], _, _, _ => by simp [maxList]
  | o :: os, rem, hf, hrem => by
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hrem ⊢
    obtain ⟨ho, hcost⟩ := hf rem o List.mem_cons_self (by omega)
    obtain ⟨hos, hrest⟩ := budget_maxList os (f rem o).2
      (fun r x hx => hf r x (List.mem_cons_of_mem _ hx)) (by omega)
    have hmax {a b : PrevResult} (ha : a ≠ unknown) (hb : b ≠ unknown) : a.max b ≠ unknown := by
      cases a <;> cases b <;> simp_all [max]
    exact ⟨hmax ho hos, le_trans (by omega) hrest⟩

/-- Budget form of `sound_fallback`: if the first search answers with at least `r` budget left,
and the fallback answers with at least `target ≤ r` left whenever it starts with at least `r`,
then the combined search answers with at least `target` left. -/
theorem budget_fallback {off r target : ℕ} {p : PrevResult × ℕ} {fallback : ℕ → PrevResult × ℕ}
    (hp : p.1 ≠ unknown ∧ r ≤ p.2) (ht : target ≤ r)
    (hf : ∀ b, r ≤ b → (fallback b).1 ≠ unknown ∧ target ≤ (fallback b).2) :
    let res : PrevResult × ℕ := match (generalizing := false) p with
      | (.hit j, b) => (hit (off + j), b)
      | (.unknown, b) => (unknown, b)
      | (.miss, b) => fallback b
    res.1 ≠ unknown ∧ target ≤ res.2 := by
  obtain ⟨res, b⟩ := p
  cases res with
  | hit j => exact ⟨by simp, ht.trans hp.2⟩
  | miss => exact hf b hp.2
  | unknown => exact absurd rfl hp.1

end PrevResult

/-- A predicate whose matches below `N` lie in an empty interval has no match. -/
theorem listPrevIdx?_eq_none_of_support {l : List ℕ} {P : ℕ → Bool} {N lo hi : ℕ}
    (support : ∀ u < N, P u = true → lo ≤ u ∧ u < hi) (empty : hi ≤ lo) (k : ℕ) :
    listPrevIdx? l (fun u => decide (u < N) && P u) k = none := by
  refine listPrevIdx?_eq_none_of_forall fun u _ => Bool.eq_false_iff.mpr fun hit => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
  have := support u hit.1 hit.2
  omega

/-! ### Budgeted search over equal-length blocks -/

/-- Budgeted downward loop across blocks `q, q - 1, …, qLo`, such as the copies of a replicated
circuit. -/
def replicatePrevLoop (n Ac lo hi qLo : ℕ)
    (search : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult) : ℕ → ℕ → ℕ → PrevResult
  | budget, q, lim =>
    let lo' := if q = qLo then lo - q * n else 0
    let hi' := min n (hi - q * n)
    match search budget q lo' hi' lim with
    | .hit j => .hit (q * Ac + j)
    | .unknown => .unknown
    | .miss =>
      if q ≤ qLo then .miss
      else match budget with
        | 0 => .unknown
        | b' + 1 => replicatePrevLoop n Ac lo hi qLo search b' (q - 1) Ac

/-- The loop over blocks is sound when the search inside each block is sound and the blocks
below `qLo` contain no match. -/
theorem replicatePrevLoop_sound {n Ac lo hi qLo qBound : ℕ} {B : ℕ → List α} {Q : α → Bool}
    (hLen : ∀ q, (B q).length = Ac)
    (hlow : ∀ q < qLo, ∀ x ∈ B q, Q x = false)
    {search : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult}
    (hsearch : ∀ b q lim, qLo ≤ q → q ≤ qBound → 0 < lim → lim ≤ Ac →
      (search b q (if q = qLo then lo - q * n else 0) (min n (hi - q * n)) lim).Sound
        (listPrevIdx? (B q) Q lim)) :
    ∀ budget q lim, qLo ≤ q → q ≤ qBound → 0 < lim → lim ≤ Ac →
      (replicatePrevLoop n Ac lo hi qLo search budget q lim).Sound
        (listPrevIdx? ((List.range (q + 1)).flatMap B) Q (q * Ac + lim))
  | budget, q, lim, hqLo, hqHi, hlim0, hlimLe => by
    unfold replicatePrevLoop
    dsimp only
    have hstep := hsearch budget q lim hqLo hqHi hlim0 hlimLe
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, listPrevIdx?_append,
      show ((List.range q).flatMap B).length = q * Ac by simp [List.length_flatMap, hLen],
      ite_eq_right (not_le_of_gt (Nat.lt_add_of_pos_right hlim0)), Nat.add_sub_cancel_left]
    cases hr : search budget q (if q = qLo then lo - q * n else 0) (min n (hi - q * n)) lim with
    | unknown => trivial
    | hit j =>
      rw [hr] at hstep
      change _ = some j at hstep
      rw [hstep]
      rfl
    | miss =>
      rw [hr] at hstep
      simp only [PrevResult.Sound] at hstep
      rw [hstep]
      by_cases hle : q ≤ qLo
      · rw [ite_eq_left hle]
        exact listPrevIdx?_flatMap_range B _ Q _ [] fun s hs _ => hlow s (hs.trans_le hle)
      rw [ite_eq_right hle]
      cases budget with
      | zero => trivial
      | succ b =>
        cases q with
        | zero => omega
        | succ q =>
          rw [Nat.succ_mul]
          exact replicatePrevLoop_sound hLen hlow hsearch b q Ac (by omega) (by omega)
            (hlim0.trans_le hlimLe) le_rfl

/-- Budgeted search for the last match before the cutoff `k` in `m` blocks of length `Ac`, whose
matches lie in the stride-`n` support `[lo, hi)`: block `q` can only match when
`[q * n, (q + 1) * n)` meets `[lo, hi)`. The search clips the blocks to this support and to the
cutoff, then runs `replicatePrevLoop` downward from the last block left. Cutoff `0` is a miss. -/
def replicatePrevSearch (n m Ac lo hi : ℕ) (search : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult)
    (budget k : ℕ) : PrevResult :=
  if k = 0 ∨ Ac = 0 ∨ m = 0 ∨ n = 0 then .miss
  else
    let qLo := lo / n
    let qHi := min m ((hi + n - 1) / n)
    if qHi ≤ qLo then .miss
    else
      let qMax := min (qHi - 1) ((k - 1) / Ac)
      if qMax < qLo then .miss
      else replicatePrevLoop n Ac lo hi qLo search budget qMax (min Ac (k - qMax * Ac))

/-- The search over blocks is sound when each block's search is sound and every block `q < m`
with a match has `[q * n, (q + 1) * n)` meeting `[lo, hi)`. -/
theorem replicatePrevSearch_sound {n m Ac lo hi : ℕ} {B : ℕ → List α} {Q : α → Bool}
    (hLen : ∀ q, (B q).length = Ac)
    (hout : ∀ q < m, ∀ x ∈ B q, Q x = true → lo < (q + 1) * n ∧ q * n < hi)
    {search : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult}
    (hsearch : ∀ b q lim, q < m → 0 < lim → lim ≤ Ac →
      (search b q (if q = lo / n then lo - q * n else 0) (min n (hi - q * n)) lim).Sound
        (listPrevIdx? (B q) Q lim))
    (budget k : ℕ) :
    (replicatePrevSearch n m Ac lo hi search budget k).Sound
      (listPrevIdx? ((List.range m).flatMap B) Q k) := by
  unfold replicatePrevSearch
  by_cases hdeg : k = 0 ∨ Ac = 0 ∨ m = 0 ∨ n = 0
  · rw [ite_eq_left hdeg]
    rcases hdeg with rfl | hdeg
    · exact listPrevIdx?_zero _ _
    refine listPrevIdx?_eq_none_of_forall fun x hx => Bool.eq_false_iff.mpr fun hQ => ?_
    obtain ⟨q, hqm, hxq⟩ := List.mem_flatMap.mp hx
    have hqm := List.mem_range.mp hqm
    have hq := hout q hqm x hxq hQ
    rcases hdeg with h | h | h
    · simp [List.length_eq_zero_iff.mp ((hLen q).trans h)] at hxq
    · omega
    · simp [h] at hq
  rw [ite_eq_right hdeg]
  have hAc : 0 < Ac := by omega
  have hn : 0 < n := by omega
  dsimp only
  set qLo := lo / n
  set qHi := min m ((hi + n - 1) / n)
  have hqHi : qHi ≤ m := Nat.min_le_left ..
  have outside (q) (hqm : q < m) (hq : q < qLo ∨ qHi ≤ q) (x) (hx : x ∈ B q) : Q x = false := by
    refine Bool.eq_false_iff.mpr fun hQ => ?_
    obtain ⟨hlo, hhi⟩ := hout q hqm x hx hQ
    have hL := (Nat.div_lt_iff_lt_mul hn).2 hlo
    have hR := (Nat.le_div_iff_mul_le hn).2 (show (q + 1) * n ≤ hi + n - 1 by
      rw [Nat.add_mul, Nat.one_mul]
      omega)
    omega
  -- Clip the blocks at the support and at the cutoff.
  have clip : listPrevIdx? ((List.range m).flatMap B) Q k =
      listPrevIdx? ((List.range (min qHi ((k - 1) / Ac + 1))).flatMap B) Q k := by
    refine ForMathlib.Option.eq_of_exists_mem_ge_iff fun a => ?_
    rw [exists_mem_listPrevIdx?_flatMap_range_iff, exists_mem_listPrevIdx?_flatMap_range_iff]
    refine exists_congr fun q => ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    obtain ⟨hqm, i, hi', _⟩ := h
    have hk : q * Ac < k := by
      by_contra hle
      simp [List.length_flatMap, hLen, Nat.sub_eq_zero_of_le (not_lt.mp hle)] at hi'
    refine lt_min (lt_of_not_ge fun hq => ?_)
      (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hAc).2 (by omega)))
    rw [listPrevIdx?_eq_none_of_forall (outside q hqm (.inr hq))] at hi'
    cases hi'
  rw [clip]
  have empty (h : min qHi ((k - 1) / Ac + 1) ≤ qLo) :
      listPrevIdx? ((List.range (min qHi ((k - 1) / Ac + 1))).flatMap B) Q k = none :=
    listPrevIdx?_flatMap_range B _ Q k [] fun q hq _ => outside q (by omega) (.inl (by omega))
  by_cases hqEmpty : qHi ≤ qLo
  · rw [ite_eq_left hqEmpty]
    exact empty (by omega)
  rw [ite_eq_right hqEmpty]
  set qMax := min (qHi - 1) ((k - 1) / Ac)
  by_cases hqSmall : qMax < qLo
  · rw [ite_eq_left hqSmall]
    exact empty (by omega)
  rw [ite_eq_right hqSmall]
  set lim := min Ac (k - qMax * Ac)
  have hqMaxMul : qMax * Ac < k := by
    have := (Nat.le_div_iff_mul_le hAc).1 (show qMax ≤ (k - 1) / Ac from Nat.min_le_right ..)
    omega
  rw [show min qHi ((k - 1) / Ac + 1) = qMax + 1 by
      rw [← Nat.add_min_add_right,
        Nat.sub_add_cancel ((Nat.zero_le qLo).trans_lt (lt_of_not_ge hqEmpty))],
    ← listPrevIdx?_min_length,
    show min ((List.range (qMax + 1)).flatMap B).length k = qMax * Ac + lim by
      simp [List.length_flatMap, hLen, Nat.succ_mul]
      omega]
  exact replicatePrevLoop_sound (qBound := qMax) hLen (fun q hq => outside q (by omega) (.inl hq))
    (fun b q lim' _ hqLe => hsearch b q lim' (by omega)) budget qMax lim (by omega) le_rfl
    (by omega) (Nat.min_le_left _ _)

end Cslib
