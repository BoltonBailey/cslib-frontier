/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Algorithms.Lean.EditDistance.Unit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Tactic.PolyTime

/-!
# Exact Isometric Embedding of Hamming Space into Edit-Distance Space

This module constructs an explicit zero-distortion isometric embedding of any fixed-length
Hamming cube `(Σ^d, Δ)` into the unit-cost Levenshtein edit-distance space `(Σ^{d(d+1)}, ED)`,
using the unit-cost metric axioms imported from
`CslibFrontier.Algorithms.Lean.EditDistance.Unit`.

Given any alphabet `α` with a distinguished separator symbol `sep : α`, padding each symbol
of a length-`d` word `x` with `d` trailing copies of `sep` produces a word of length
`d * (d + 1)` whose active positions `i * (d + 1)` are spaced `d + 1` apart. Any edit script
of cost at most `d` shifts coordinates by at most `d` positions, preventing any non-separator
symbol at active position `i * (d + 1)` from matching a different active position
`j * (d + 1)`. Every mismatching coordinate `x_i ≠ y_i` therefore incurs its own distinct
unit-cost operation, yielding the exact identity `ED(f(x), f(y)) = Δ(x, y)`.

## Main definitions

* `Cslib.Algorithms.Lean.EditDistance.listHammingDist`: Hamming distance between
  equal-length lists over `α`.
* `Cslib.Algorithms.Lean.EditDistance.padEditEmbed`: separator-padded embedding
  `List α → List α` of output length `d * (d + 1)` for inputs of length `d`.
* `Cslib.Algorithms.Lean.EditDistance.padEditEmbedFin`: typed `Fin d → α` specialization
  of `padEditEmbed`.

## Main results

* `Cslib.Algorithms.Lean.EditDistance.editDist_padEditEmbed_eq`: exact isometry
  `editDist Costs.unit (padEditEmbed sep x) (padEditEmbed sep y) = listHammingDist x y` for all
  lists `x, y : List α` with `x.length = y.length`.
* `Cslib.Algorithms.Lean.EditDistance.editDist_padEditEmbedFin_eq_hammingDist`: exact
  isometry from `hammingDist` on `Fin d → α` into unit-cost edit distance on `List α`.
* `Cslib.Algorithms.Lean.EditDistance.padEditEmbed_injective`: injectivity of
  `padEditEmbed sep` on lists.
* `Cslib.Algorithms.Lean.EditDistance.computableInPolyTime_padEditEmbed_bool`: multi-tape
  Turing machine polynomial-time computability of `padEditEmbed false` on bitstrings.
-/

public section

namespace Cslib.Algorithms.Lean.EditDistance

open Turing.MultiTapeTM

section Metric

variable {α : Type*} [DecidableEq α]

/-- Common-prefix mismatch count between two lists: counts positions `i < min x.length y.length`
where `x[i] ≠ y[i]`, ignoring any unmatched suffix (so e.g. `listHammingDist [] [true] = 0`).
Agrees with standard Hamming distance on equal-length lists, which is the domain of the
isometry theorems below. -/
@[expose] def listHammingDist : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => (if a = b then 0 else 1) + listHammingDist xs ys

/-- Hamming distance with the empty list on the left is zero. -/
@[simp]
theorem listHammingDist_nil_left (y : List α) : listHammingDist [] y = 0 := rfl

/-- Hamming distance with the empty list on the right is zero. -/
@[simp]
theorem listHammingDist_nil_right (x : List α) : listHammingDist x [] = 0 := by
  cases x <;> rfl

/-- Single-step recurrence for `listHammingDist` on non-empty lists. -/
@[simp]
theorem listHammingDist_cons_cons (a b : α) (xs ys : List α) :
    listHammingDist (a :: xs) (b :: ys) = (if a = b then 0 else 1) + listHammingDist xs ys :=
  rfl

/-- `listHammingDist` on `List.ofFn` agrees identically with Mathlib's `hammingDist`. -/
theorem listHammingDist_ofFn {d : ℕ} (x y : Fin d → α) :
    listHammingDist (List.ofFn x) (List.ofFn y) = hammingDist x y := by
  simp only [hammingDist, Finset.card_filter]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.ofFn_succ, listHammingDist_cons_cons, ih, Fin.sum_univ_succ]
    by_cases h : x 0 = y 0 <;> simp [h]

/-- Equal-length lists have `listHammingDist` equal to the cardinality of mismatching indices. -/
theorem listHammingDist_eq_card_filter {d : ℕ} {x y : List α}
    (hx : x.length = d) (hy : y.length = d) :
    listHammingDist x y =
      ((Finset.univ : Finset (Fin d)).filter fun i ↦
        x[i.val]'(hx ▸ i.isLt) ≠ y[i.val]'(hy ▸ i.isLt)).card := by
  have hof {z : List α} (hz : z.length = d) :
      List.ofFn (fun i : Fin d ↦ z[i.val]'(hz ▸ i.isLt)) = z :=
    List.ext_getElem (by simp [hz]) fun _ _ _ ↦ by simp
  simpa only [hof hx, hof hy, hammingDist] using listHammingDist_ofFn
    (fun i : Fin d ↦ x[i.val]'(hx ▸ i.isLt)) (fun i : Fin d ↦ y[i.val]'(hy ▸ i.isLt))

/-- Unit-cost edit distance is always at most `listHammingDist` on equal-length lists. -/
theorem editDist_unit_le_listHammingDist {x y : List α} (h : x.length = y.length) :
    editDist Costs.unit x y ≤ listHammingDist x y := by
  match x, y with
  | [], [] => simp
  | [], _ :: _ | _ :: _, [] => simp at h
  | a :: xs, b :: ys =>
    have := editDist_cons_cons_le Costs.unit a b xs ys
    have := editDist_unit_le_listHammingDist (Nat.succ.inj h)
    simp only [listHammingDist_cons_cons, Costs.unit_sub] at *; omega

/-- `listHammingDist x y` is bounded by `x.length`. -/
theorem listHammingDist_le_length (x y : List α) : listHammingDist x y ≤ x.length := by
  match x, y with
  | [], _ | _, [] => simp
  | _ :: xs, _ :: ys =>
    have := listHammingDist_le_length xs ys
    simp only [listHammingDist_cons_cons, List.length_cons]
    split_ifs <;> omega

/-- `listHammingDist` on equal-length lists vanishes iff the lists are equal. -/
theorem listHammingDist_eq_zero_iff {x y : List α} (h : x.length = y.length) :
    listHammingDist x y = 0 ↔ x = y := by
  match x, y with
  | [], [] => simp
  | [], _ :: _ | _ :: _, [] => simp at h
  | a :: xs, b :: ys =>
    by_cases hab : a = b <;> simp [hab, listHammingDist_eq_zero_iff (Nat.succ.inj h)]

end Metric

section Embedding

/-- Separator-padded block `a :: sep^k` for a single symbol `a` and stride `k`. -/
private def padWithStride {α : Type*} (sep : α) (k : ℕ) (x : List α) : List α :=
  x.flatMap fun a ↦ a :: List.replicate k sep

/-- Separator-padded embedding of a length-`d` word `x : List α` into a word of length
`d * (d + 1)`, inserting `d` copies of `sep` after each character of `x`. -/
def padEditEmbed {α : Type*} (sep : α) (x : List α) : List α :=
  padWithStride sep x.length x

/-- Typed `Fin d → α` version of `padEditEmbed`. -/
def padEditEmbedFin {α : Type*} (sep : α) {d : ℕ} (x : Fin d → α) : List α :=
  padEditEmbed sep (List.ofFn x)

private lemma length_padWithStride {α : Type*} (sep : α) (k : ℕ) (x : List α) :
    (padWithStride sep k x).length = x.length * (k + 1) := by
  induction x with
  | nil => simp [padWithStride]
  | cons _ _ ih =>
    simp only [padWithStride, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, Nat.succ_mul] at ih ⊢
    rw [ih, Nat.add_comm]

/-- The padded word `padEditEmbed sep x` has length `x.length * (x.length + 1)`. -/
@[simp]
theorem length_padEditEmbed {α : Type*} (sep : α) (x : List α) :
    (padEditEmbed sep x).length = x.length * (x.length + 1) :=
  length_padWithStride sep x.length x

/-- The padded word `padEditEmbedFin sep x` has length `d * (d + 1)`. -/
@[simp]
theorem length_padEditEmbedFin {α : Type*} (sep : α) {d : ℕ} (x : Fin d → α) :
    (padEditEmbedFin sep x).length = d * (d + 1) := by
  simp [padEditEmbedFin]

private lemma getElem_padWithStride {α : Type*} (sep : α) (k : ℕ) (x : List α)
    {p : ℕ} (hp : p < (padWithStride sep k x).length) :
    (padWithStride sep k x)[p] =
      if p % (k + 1) = 0 then
        x[p / (k + 1)]'(Nat.div_lt_of_lt_mul (by
          rw [length_padWithStride, Nat.mul_comm] at hp
          exact hp))
      else sep := by
  induction x generalizing p with
  | nil => simp [padWithStride] at hp
  | cons a xs ih =>
    simp only [padWithStride, List.flatMap_cons] at hp ⊢
    rcases lt_or_ge p (k + 1) with hlt | hge
    · rw [List.getElem_append_left (by simp; omega)]
      cases p <;> simp [Nat.mod_eq_of_lt hlt]
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hge
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_cons, List.length_replicate, Nat.add_sub_cancel, Nat.add_mod_right,
        Nat.add_div_right _ (Nat.succ_pos k), List.getElem_cons_succ]
      exact ih (by simp [padWithStride] at hp ⊢; omega)

/-- At active index `i * (x.length + 1)`, `padEditEmbed sep x` recovers `x[i]`. -/
theorem getElem_padEditEmbed_mul {α : Type*} (sep : α) (x : List α) {i : ℕ}
    (hi : i < x.length) :
    (padEditEmbed sep x)[i * (x.length + 1)]'(by
      rw [length_padEditEmbed]
      exact Nat.mul_lt_mul_of_pos_right hi (Nat.succ_pos _)) = x[i] := by
  simpa [padEditEmbed, Nat.mul_div_cancel i (Nat.succ_pos _)] using
    getElem_padWithStride sep x.length x (p := i * (x.length + 1)) (by
      rw [length_padWithStride]
      exact Nat.mul_lt_mul_of_pos_right hi (Nat.succ_pos _))

/-- Off the active multiples of `x.length + 1`, `padEditEmbed sep x` equals `sep`. -/
theorem getElem_padEditEmbed_of_mod_ne_zero {α : Type*} (sep : α) (x : List α) {p : ℕ}
    (hp : p < x.length * (x.length + 1)) (hm : p % (x.length + 1) ≠ 0) :
    (padEditEmbed sep x)[p]'(by rwa [length_padEditEmbed]) = sep := by
  simpa [padEditEmbed, hm] using
    getElem_padWithStride sep x.length x (p := p) (by rwa [length_padWithStride])

/-- `padEditEmbed sep` is injective on all lists over `α`. -/
theorem padEditEmbed_injective {α : Type*} (sep : α) :
    Function.Injective (padEditEmbed sep : List α → List α) := fun x y hxy ↦ by
  have hlen : x.length = y.length :=
    StrictMono.injective (f := fun n : ℕ ↦ n * (n + 1))
      (fun _ _ h ↦ Nat.mul_lt_mul'' h (Nat.add_lt_add_right h 1))
      (by simpa only [length_padEditEmbed] using congrArg List.length hxy)
  refine List.ext_getElem hlen fun i hix hiy ↦ ?_
  rw [← getElem_padEditEmbed_mul sep x hix, ← getElem_padEditEmbed_mul sep y hiy]
  simp [hxy, hlen]

/-- `padEditEmbedFin sep` is injective on `Fin d → α`. -/
theorem padEditEmbedFin_injective {α : Type*} (sep : α) (d : ℕ) :
    Function.Injective (padEditEmbedFin sep : (Fin d → α) → List α) :=
  fun _ _ h ↦ List.ofFn_injective (padEditEmbed_injective sep h)

private lemma padEditEmbedFin_eq_of_drift {α : Type*} (sep : α) {d : ℕ}
    {u v : Fin d → α} {p q : ℕ} {i : Fin d} {a : α}
    (hpq : p ≤ q + d ∧ q ≤ p + d)
    (hp : (padEditEmbedFin sep u)[p]? = some a)
    (hq : (padEditEmbedFin sep v)[q]? = some a)
    (hpi : p = i.val * (d + 1)) (hu : u i ≠ sep) : u i = v i := by
  have hua : u i = a := by
    have hlt : i.val * (d + 1) < (padEditEmbedFin sep u).length := by
      simpa only [length_padEditEmbedFin] using Nat.mul_lt_mul_of_pos_right i.isLt (by omega)
    simpa [padEditEmbedFin, padEditEmbed, getElem_padWithStride,
      Nat.mul_div_cancel _ (by omega : 0 < d + 1)] using
      Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans (hpi ▸ hp))
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hq
  simp only [padEditEmbedFin, padEditEmbed, List.length_ofFn, getElem_padWithStride] at heq
  split_ifs at heq with hm
  · have hmul : q / (d + 1) * (d + 1) = q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
    have hle {x y : ℕ} (h : x * (d + 1) ≤ y * (d + 1) + d) : x ≤ y :=
      Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right (by omega : 0 < d + 1)).mp
        (by simp only [Nat.succ_mul]; omega))
    have hi : q / (d + 1) = i.val := le_antisymm (hle (by omega)) (hle (by omega))
    simpa [hua, hi] using heq.symm
  · exact absurd (hua.trans heq.symm) hu

section LowerBound

variable {α : Type*} [DecidableEq α]

private lemma length_src_tgt_drift (s : EditScript α) :
    s.src.length ≤ s.tgt.length + s.cost Costs.unit ∧
      s.tgt.length ≤ s.src.length + s.cost Costs.unit := by
  induction s with
  | nil => simp
  | cons o s ih =>
    cases o <;> simp [EditOp.src, EditOp.tgt, EditOp.cost] <;> omega

private lemma listHammingDist_append_self_left (w r₁ r₂ : List α) :
    listHammingDist (w ++ r₁) (w ++ r₂) = listHammingDist r₁ r₂ := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma listHammingDist_padWithStride (sep : α) (k : ℕ) :
    ∀ {u v : List α}, u.length = v.length →
      listHammingDist (padWithStride sep k u) (padWithStride sep k v) = listHammingDist u v
  | [], [], _ => by simp [padWithStride]
  | a :: us, b :: vs, hv => by
    simp only [padWithStride, List.flatMap_cons, List.cons_append, listHammingDist_cons_cons,
      listHammingDist_append_self_left]
    exact congrArg _ (listHammingDist_padWithStride sep k (Nat.succ.inj hv))

private lemma editDist_padEditEmbedFin_le (sep : α) {d : ℕ} (x y : Fin d → α) :
    editDist Costs.unit (padEditEmbedFin sep x) (padEditEmbedFin sep y) ≤ hammingDist x y :=
  (editDist_unit_le_listHammingDist (by simp)).trans_eq <| by
    simpa only [padEditEmbedFin, padEditEmbed, List.length_ofFn, listHammingDist_ofFn] using
      listHammingDist_padWithStride sep d (u := List.ofFn x) (v := List.ofFn y) (by simp)

/-- Exact isometry theorem on `Fin d → α`: `padEditEmbedFin sep` embeds `(Fin d → α, hammingDist)`
isometrically into `(List α, editDist Costs.unit)` with output length `d * (d + 1)`. -/
theorem editDist_padEditEmbedFin_eq_hammingDist (sep : α) {d : ℕ} (x y : Fin d → α) :
    editDist Costs.unit (padEditEmbedFin sep x) (padEditEmbedFin sep y) = hammingDist x y := by
  refine le_antisymm (editDist_padEditEmbedFin_le sep x y) ?_
  let X := padEditEmbedFin sep x
  let Y := padEditEmbedFin sep y
  have hle {i j : ℕ} (h : i * (d + 1) ≤ j * (d + 1) + d) : i ≤ j :=
    Nat.lt_succ_iff.1 <| (Nat.mul_lt_mul_right (Nat.add_one_pos d)).1 <|
      h.trans_lt (Nat.succ_mul j (d + 1) ▸ Nat.add_lt_add_left (Nat.lt_succ_self d) _)
  let active (s : EditScript α) : Finset (Fin d) := Finset.univ.filter fun i ↦
    x i ≠ y i ∧ if x i ≠ sep then d * (d + 1) - s.src.length ≤ i.val * (d + 1)
      else d * (d + 1) - s.tgt.length ≤ i.val * (d + 1)
  have hbound (s : EditScript α) (hs : s.src <:+ X) (ht : s.tgt <:+ Y)
      (hcost : s.cost Costs.unit ≤ d) : (active s).card ≤ s.cost Costs.unit := by
    induction s with
    | nil =>
      exact (Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun i _ h ↦ by
        have := Nat.mul_lt_mul_of_pos_right i.isLt (by omega : 0 < d + 1)
        simp only [EditScript.src_nil, EditScript.tgt_nil, List.length_nil, Nat.sub_zero] at h
        split_ifs at h <;> omega).trans_le (Nat.zero_le _)
    | cons o s ih =>
      have hs_le := length_padEditEmbedFin sep x ▸ hs.length_le
      have ht_le := length_padEditEmbedFin sep y ▸ ht.length_le
      set p := d * (d + 1) - (EditScript.src (o :: s)).length
      set q := d * (d + 1) - (EditScript.tgt (o :: s)).length
      have hpq : p ≤ q + d ∧ q ≤ p + d := by
        have := length_src_tgt_drift (o :: s)
        omega
      have hih := ih ((List.suffix_append ..).trans (by simpa using hs))
        ((List.suffix_append ..).trans (by simpa using ht)) (by simp at hcost; omega)
      let D := active (o :: s) \ active s
      have hpos {i : Fin d} (hi : i ∈ D) :
          (p = i.val * (d + 1) ∧ x i ≠ sep) ∨ (q = i.val * (d + 1) ∧ y i ≠ sep) := by
        have : o.src.length ≤ 1 ∧ o.tgt.length ≤ 1 := by cases o <;> simp [EditOp.src, EditOp.tgt]
        simp only [D, Finset.mem_sdiff, active, Finset.mem_filter, Finset.mem_univ, true_and,
          p, q, EditScript.src_cons, EditScript.tgt_cons, List.length_append] at hs_le ht_le hi ⊢
        have ⟨h1, h2⟩ := And.intro hi.1.2 (not_and.mp hi.2 hi.1.1)
        split_ifs at h1 h2 with hxs
        · exact .inl ⟨by omega, hxs⟩
        · exact .inr ⟨by omega, fun hy ↦ hi.1.1 (by simp_all)⟩
      have hD_card : D.card ≤ o.cost Costs.unit := by
        rcases eq_or_ne (o.cost Costs.unit) 0 with h0 | h0
        · cases o with
          | ins _ | del _ => simp [EditOp.cost] at h0
          | sub a b =>
            obtain rfl : a = b := by simpa [EditOp.cost, Costs.unit] using h0
            have hXp : X[p]? = some a := by simpa [X, p, List.head?_drop, EditOp.src] using
              (congrArg List.head? (List.suffix_iff_eq_drop.mp hs)).symm
            have hYq : Y[q]? = some a := by simpa [Y, q, List.head?_drop, EditOp.tgt] using
              (congrArg List.head? (List.suffix_iff_eq_drop.mp ht)).symm
            have hD : D = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi ↦
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.1 <| (hpos hi).elim
                (fun ⟨h1, h2⟩ ↦ padEditEmbedFin_eq_of_drift sep hpq hXp hYq h1 h2)
                (fun ⟨h1, h2⟩ ↦ (padEditEmbedFin_eq_of_drift sep hpq.symm hYq hXp h1 h2).symm)
            simp [hD]
        · exact (Finset.card_le_one.mpr fun i hi j hj ↦ Fin.ext <| by
            rcases hpos hi with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hpos hj with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
              exact le_antisymm (hle (by omega)) (hle (by omega))).trans (Nat.pos_of_ne_zero h0)
      exact Finset.card_le_card_sdiff_add_card.trans
        (by simpa only [EditScript.cost_cons] using Nat.add_le_add hD_card hih)
  simpa [active, hammingDist, X, Y, cost_optScript] using hbound (optScript Costs.unit X Y)
    (by simp [X]) (by simp [Y]) (by simpa [X, Y, cost_optScript] using
      (editDist_padEditEmbedFin_le sep x y).trans hammingDist_le_card_fintype)

/-- Exact isometry theorem on lists: padding each character of equal-length words `x, y` with
`x.length` copies of any separator symbol `sep` makes their unit-cost Levenshtein edit distance
identically equal to their Hamming distance. -/
theorem editDist_padEditEmbed_eq (sep : α) {x y : List α} (hlen : x.length = y.length) :
    editDist Costs.unit (padEditEmbed sep x) (padEditEmbed sep y) = listHammingDist x y := by
  have hy : List.ofFn (fun i : Fin x.length ↦ y[i.val]'(hlen ▸ i.isLt)) = y :=
    List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
  simpa only [padEditEmbedFin, List.ofFn_getElem, hy, ← listHammingDist_ofFn] using
    editDist_padEditEmbedFin_eq_hammingDist sep
      (fun i : Fin x.length ↦ x[i.val]) (fun i : Fin x.length ↦ y[i.val]'(hlen ▸ i.isLt))

end LowerBound

/-- The binary separator-padded isometric embedding `padEditEmbed false : List Bool → List Bool`
is computable in polynomial time on a deterministic multi-tape Turing machine. -/
theorem computableInPolyTime_padEditEmbed_bool :
    ComputableInPolyTime (padEditEmbed false) encBits encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput ComputableInPolyTime.bitsToList (by polytime)

-- Non-vacuity witness on non-degenerate 4-bit strings with Hamming distance 2.
example :
    let x : Fin 4 → Bool := ![true, false, true, false]
    let y : Fin 4 → Bool := ![true, true, false, false]
    (padEditEmbedFin false x).length = 20 ∧
      editDist Costs.unit (padEditEmbedFin false x) (padEditEmbedFin false y) = 2 ∧
      hammingDist x y = 2 := by
  refine ⟨by simp, ?_, by decide⟩
  rw [editDist_padEditEmbedFin_eq_hammingDist]
  decide

end Embedding

end Cslib.Algorithms.Lean.EditDistance
