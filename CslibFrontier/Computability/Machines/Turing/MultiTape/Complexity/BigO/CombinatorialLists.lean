/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial list enumerators and `linearPolyBox` combinators

Reusable deterministic multi-tape Turing machine (`ComputableInOWithOutput` / `linearPolyBox`)
combinators for combinatorial list operations:

* `nodup_allMasks`: duplicate-freeness of `allMasks`;
* `sublistsOfLen`: iterative `k`-sublist enumeration via `sublistsStep` matching Mathlib's
  `List.sublistsLen` (with both outer and inner list orders reversed), with exact length,
  duplicate-freeness, predicate-count, and `linearPolyBox` certificates;
* `allBaseTuples`: iterative enumeration of all `len`-tuples over `{0, …, base - 1}`;
* `computableInO_cartProd_box`, `computableInO_listFoldl_box`, `computableInO_pickIndexed_box`:
  `linearPolyBox` mapped Cartesian product, left fold, and indexed selection.

## Main definitions

* `Turing.MultiTapeTM.sublistsStep`, `Turing.MultiTapeTM.sublistsOfLen`: iterative `k`-sublist
  step and enumerator (`sublistsStep` is exposed for iterated `flatMap` callers that extend
  accumulated sublists directly).
* `Turing.MultiTapeTM.allBaseTuples`: all `len`-tuples over `{0, …, base - 1}`.

## Main results

* `Turing.MultiTapeTM.ComputableInOWithOutput.weaken_linearPolyBox_width`,
  `Turing.MultiTapeTM.ComputableInOWithOutput.collapse_linearPolyBox_pow_width`: width monotonicity
  and power-width collapsing for `linearPolyBox` certificates.
* `Turing.MultiTapeTM.nodup_allMasks`: `(allMasks b).Nodup`.
* `Turing.MultiTapeTM.sublistsStep_iter_eq_sublistsLen`,
  `Turing.MultiTapeTM.sublistsOfLen_eq_sublistsLen`,
  `Turing.MultiTapeTM.sublistsStep_iter_map_append`,
  `Turing.MultiTapeTM.sublistsStep_iter_extra`,
  `Turing.MultiTapeTM.length_sublistsOfLen`, `Turing.MultiTapeTM.mem_sublistsOfLen_spec`,
  `Turing.MultiTapeTM.nodup_sublistsOfLen_toFinset`, `Turing.MultiTapeTM.countP_all_sublistsOfLen`,
  `Turing.MultiTapeTM.computableInO_sublistsOfLen_box`: Mathlib `List.sublistsLen` bridge,
  combinatorial properties, and `linearPolyBox` certificate for `sublistsOfLen` and `sublistsStep`.
* `Turing.MultiTapeTM.length_allBaseTuples`, `Turing.MultiTapeTM.mem_allBaseTuples_iff`,
  `Turing.MultiTapeTM.nodup_allBaseTuples`, `Turing.MultiTapeTM.computableInO_allBaseTuples_box`:
  correctness and `linearPolyBox` certificate for `allBaseTuples`.
* `Turing.MultiTapeTM.computableInO_cartProd_box`,
  `Turing.MultiTapeTM.computableInO_listFoldl_box`,
  `Turing.MultiTapeTM.computableInO_pickIndexed_box`,
  `Turing.MultiTapeTM.computableInO_of_polyTime_box`,
  `Turing.MultiTapeTM.computableInO_allMasks_box`,
  `Turing.MultiTapeTM.linearPolyBox_comp_weaken`,
  `Turing.MultiTapeTM.linearPolyBox_pow_width_add_weaken`: `linearPolyBox` streaming list
  combinators and composition/width weakenings.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.BitString ComputableInPolyTime

/-! ### 1. General `linearPolyBox` and mask helpers -/

/-- Monotonicity of a symmetric `linearPolyBox` certificate in its width parameter `W`. -/
theorem ComputableInOWithOutput.weaken_linearPolyBox_width {ι α : Type}
    {encIn : ι ↪ List Bool} {encOut : α ↪ List Bool}
    {f : ι → α} {E N W₁ W₂ : ι → ℕ} {d : ℕ}
    (hf : ComputableInOWithOutput f encIn encOut
      (fun q => linearPolyBox (E q) (N q) (W₁ q) d)
      (fun q => linearPolyBox (E q) (N q) (W₁ q) d))
    (hW : ∀ q, W₁ q ≤ W₂ q) :
    ComputableInOWithOutput f encIn encOut
      (fun q => linearPolyBox (E q) (N q) (W₂ q) d)
      (fun q => linearPolyBox (E q) (N q) (W₂ q) d) :=
  hf.weaken
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW q) le_rfl)
    (BigOLe.of_le fun q => linearPolyBox_mono le_rfl le_rfl (hW q) le_rfl)

/-- Collapse a `linearPolyBox` certificate whose width parameter is `(W x + 1) ^ k` back down to
width `W x` with exponent `k * d`. -/
theorem ComputableInOWithOutput.collapse_linearPolyBox_pow_width {α β : Type}
    {f : α → β} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {E N W : α → ℕ} {k d : ℕ}
    (hf : ComputableInOWithOutput f encA encB
      (fun x => linearPolyBox (E x) (N x) ((W x + 1) ^ k) d)
      (fun x => linearPolyBox (E x) (N x) ((W x + 1) ^ k) d)) :
    ComputableInOWithOutput f encA encB
      (fun x => linearPolyBox (E x) (N x) (W x) (k * d))
      (fun x => linearPolyBox (E x) (N x) (W x) (k * d)) := by
  have hcol := BigOLe.linearPolyBox_of_pow_width
    (E₁ := E) (E₂ := E) (N₁ := N) (N₂ := N)
    (W₁ := fun x => (W x + 1) ^ k) (W₂ := W) (k := k) (d := d) (D := k * d)
    BigOLe.linearPolyBox_base (BigOLe.refl N) (BigOLe.refl _) le_rfl
  exact hf.weaken hcol hcol

/-- `allMasks b` is duplicate-free. -/
theorem nodup_allMasks (b : ℕ) : (allMasks b).Nodup := by
  rw [allMasks_eq]
  exact List.nodup_range.map_on fun _ ha _ hc hab =>
    lowBits_injective_of_lt (List.mem_range.mp ha) (List.mem_range.mp hc) hab

private theorem flatMap_iterate_append {α : Type*} (f : α → List α) (k : ℕ) (l₁ l₂ : List α) :
    (fun L : List α => L.flatMap f)^[k] (l₁ ++ l₂) =
      ((fun L : List α => L.flatMap f)^[k] l₁) ++ ((fun L : List α => L.flatMap f)^[k] l₂) := by
  induction k generalizing l₁ l₂ with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, List.flatMap_append]
    exact ih _ _

private theorem flatMap_iterate_nil {α : Type*} (f : α → List α) (k : ℕ) :
    (fun L : List α => L.flatMap f)^[k] [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply, ih]

/-! ### 2. Iterative `k`-sublist enumeration (`sublistsOfLen`) -/

/-- One `flatMap` step of iterative `k`-sublist generation on `(remaining, tail, picked)`. -/
@[expose] def sublistsStep : ℕ × List ℕ × List ℕ → List (ℕ × List ℕ × List ℕ)
  | (0, _, picked) => [(0, [], picked)]
  | (r + 1, tail, picked) =>
    (List.range tail.length).map fun idx =>
      (r, tail.drop (idx + 1), tail.getD idx 0 :: picked)

/-- Iterative `k`-sublist enumeration matching `(xs.sublistsLen k).reverse.map List.reverse`
(both the outer list order and each inner sublist's element order are reversed relative to Mathlib's
`List.sublistsLen k xs`), designed for direct `linearPolyBox` `MultiTapeTM` certification. -/
@[expose] def sublistsOfLen (k : ℕ) (xs : List ℕ) : List (List ℕ) :=
  ((fun L : List (ℕ × List ℕ × List ℕ) => L.flatMap sublistsStep)^[k] [(k, xs, [])]).map
    fun (_, _, picked) => picked

private theorem sublistsStep_iter_zero (k : ℕ) (xs mon : List ℕ) :
    ((fun L => L.flatMap sublistsStep)^[k] [(0, xs, mon)]).map (·.2.2) = [mon] := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sublistsStep]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa [sublistsStep] using ih

private theorem sublistsStep_iter_succ_cons (k d a : ℕ) (rest mon : List ℕ) :
    (fun L => L.flatMap sublistsStep)^[k + 1] [(d + 1, a :: rest, mon)] =
      ((fun L => L.flatMap sublistsStep)^[k] [(d, rest, a :: mon)]) ++
        ((fun L => L.flatMap sublistsStep)^[k + 1] [(d + 1, rest, mon)]) := by
  rw [Function.iterate_succ_apply (n := k), Function.iterate_succ_apply (n := k)]
  have h1 : [(d + 1, a :: rest, mon)].flatMap sublistsStep =
      [(d, rest, a :: mon)] ++ [(d + 1, rest, mon)].flatMap sublistsStep := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sublistsStep,
      List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ,
      List.singleton_append]
  rw [h1, flatMap_iterate_append]

private theorem sublistsStep_iter_succ_nil (k d : ℕ) (mon : List ℕ) :
    (fun L => L.flatMap sublistsStep)^[k + 1] [(d + 1, [], mon)] = [] := by
  rw [Function.iterate_succ_apply]
  simpa [sublistsStep] using flatMap_iterate_nil sublistsStep k

/-- Exact correspondence between `sublistsStep` iteration and Mathlib's `List.sublistsLen`: for
any `d ≤ m` and suffix `mon`, iterating `sublistsStep` `m` times from `[(d, xs, mon)]` produces
`(xs.sublistsLen d).reverse.map (fun s => s.reverse ++ mon)`. -/
theorem sublistsStep_iter_eq_sublistsLen (xs : List ℕ) :
    ∀ (m d : ℕ) (mon : List ℕ), d ≤ m →
      ((fun L => L.flatMap sublistsStep)^[m] [(d, xs, mon)]).map (fun (_, _, picked) => picked) =
        ((xs.sublistsLen d).reverse.map fun s => s.reverse ++ mon) := by
  induction xs with
  | nil =>
    intro m d mon hdm
    cases d with
    | zero => simpa [List.sublistsLen_zero] using sublistsStep_iter_zero m [] mon
    | succ d =>
      cases m with
      | zero => omega
      | succ m => simp [sublistsStep_iter_succ_nil, List.sublistsLen_succ_nil]
  | cons a rest ih =>
    intro m d mon hdm
    cases d with
    | zero => simpa [List.sublistsLen_zero] using sublistsStep_iter_zero m (a :: rest) mon
    | succ d =>
      cases m with
      | zero => omega
      | succ m =>
        rw [sublistsStep_iter_succ_cons, List.map_append, ih m d (a :: mon) (by omega),
          ih (m + 1) (d + 1) mon hdm, List.sublistsLen_succ_cons, List.reverse_append,
          List.map_append]
        congr 1
        rw [← List.map_reverse, List.map_map]
        exact List.map_congr_left fun s _ => by simp [List.append_assoc]

/-- Exact identity relating `sublistsOfLen k xs` to Mathlib's `List.sublistsLen k xs`. -/
theorem sublistsOfLen_eq_sublistsLen (k : ℕ) (xs : List ℕ) :
    sublistsOfLen k xs = (xs.sublistsLen k).reverse.map List.reverse := by
  simpa [sublistsOfLen] using sublistsStep_iter_eq_sublistsLen xs k k [] le_rfl

/-- Iterating `sublistsStep` from any suffix `mon` appends `mon` to every picked sublist. -/
theorem sublistsStep_iter_map_append (xs : List ℕ) (k d : ℕ) (mon : List ℕ) (hdk : d ≤ k) :
    ((fun L => L.flatMap sublistsStep)^[k] [(d, xs, mon)]).map (fun (_, _, picked) => picked) =
      (((fun L => L.flatMap sublistsStep)^[k] [(d, xs, [])]).map
        (fun (_, _, picked) => picked)).map (· ++ mon) := by
  rw [sublistsStep_iter_eq_sublistsLen xs k d mon hdk,
    sublistsStep_iter_eq_sublistsLen xs k d [] hdk, List.map_map]
  exact List.map_congr_left fun s _ => by simp

/-- Running `sublistsStep` for `m ≥ d` steps produces the same picked lists as `sublistsOfLen d`. -/
theorem sublistsStep_iter_extra (xs : List ℕ) (m d : ℕ) (hdm : d ≤ m) :
    ((fun L => L.flatMap sublistsStep)^[m] [(d, xs, [])]).map (fun (_, _, picked) => picked) =
      sublistsOfLen d xs := by
  rw [sublistsStep_iter_eq_sublistsLen xs m d [] hdm, sublistsOfLen_eq_sublistsLen]
  exact List.map_congr_left fun _ _ => by simp

private theorem sublistsStep_iter_length (xs : List ℕ) :
    ∀ (r : ℕ) (mon : List ℕ) (t : ℕ), t ≤ r →
      ((fun L => L.flatMap sublistsStep)^[t] [(r, xs, mon)]).length = xs.length.choose t := by
  induction xs with
  | nil =>
    intro r mon t ht
    cases t with
    | zero => simp
    | succ t =>
      cases r with
      | zero => omega
      | succ r => simp [sublistsStep_iter_succ_nil]
  | cons a rest ih =>
    intro r mon t ht
    cases t with
    | zero => simp
    | succ t =>
      cases r with
      | zero => omega
      | succ r =>
        rw [sublistsStep_iter_succ_cons, List.length_append, ih r (a :: mon) t (by omega),
          ih (r + 1) mon (t + 1) ht, List.length_cons, Nat.choose_succ_succ]

/-- Exact number of `k`-sublists produced by `sublistsOfLen k xs`: `xs.length.choose k`. -/
@[simp, scoped grind =]
theorem length_sublistsOfLen (k : ℕ) (xs : List ℕ) :
    (sublistsOfLen k xs).length = xs.length.choose k := by
  simp [sublistsOfLen_eq_sublistsLen]

/-- Every sublist in `sublistsOfLen k xs` has length `k` and elements drawn from `xs`. -/
theorem mem_sublistsOfLen_spec {k : ℕ} {xs s : List ℕ} (hs : s ∈ sublistsOfLen k xs) :
    s.length = k ∧ ∀ i ∈ s, i ∈ xs := by
  rw [sublistsOfLen_eq_sublistsLen, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp (List.mem_reverse.mp ht)
  exact ⟨by simpa using hlen, fun i hi => hsub.subset (List.mem_reverse.mp hi)⟩

private theorem sublist_eq_of_toFinset_eq {α : Type*} [DecidableEq α] :
    ∀ {xs s₁ s₂ : List α}, xs.Nodup → s₁.Sublist xs → s₂.Sublist xs →
      s₁.toFinset = s₂.toFinset → s₁ = s₂
  | [], _, _, _, h1, h2, _ => (List.sublist_nil.mp h1).trans (List.sublist_nil.mp h2).symm
  | a :: rest, s₁, s₂, hnd, h1, h2, heq => by
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    cases h1 with
    | cons _ h1' =>
      cases h2 with
      | cons _ h2' => exact sublist_eq_of_toFinset_eq hnd' h1' h2' heq
      | cons_cons _ h2' =>
        have : a ∈ s₁ := List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr List.mem_cons_self)
        exact absurd (h1'.subset this) ha
    | cons_cons _ h1' =>
      cases h2 with
      | cons _ h2' =>
        have : a ∈ s₂ :=
          List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
        exact absurd (h2'.subset this) ha
      | cons_cons _ h2' =>
        have heq' : _ = _ := congrArg (fun S => S.erase a) heq
        have h1a : a ∉ _ := fun h => ha (h1'.subset (List.mem_toFinset.mp h))
        have h2a : a ∉ _ := fun h => ha (h2'.subset (List.mem_toFinset.mp h))
        simp only [List.toFinset_cons, Finset.erase_insert h1a, Finset.erase_insert h2a] at heq'
        exact congrArg (a :: ·) (sublist_eq_of_toFinset_eq hnd' h1' h2' heq')

/-- If `xs` has no duplicates, then every sublist in `sublistsOfLen k xs` is duplicate-free, and
distinct entries have distinct `Finset` images. -/
theorem nodup_sublistsOfLen_toFinset {k : ℕ} {xs : List ℕ} (hnd : xs.Nodup) :
    (∀ s ∈ sublistsOfLen k xs, s.Nodup) ∧ ((sublistsOfLen k xs).map List.toFinset).Nodup := by
  rw [sublistsOfLen_eq_sublistsLen]
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact List.nodup_reverse.mpr (hnd.sublist (List.mem_sublistsLen.mp (List.mem_reverse.mp ht)).1)
  · rw [List.map_map,
      show (List.toFinset ∘ List.reverse : List ℕ → Finset ℕ) = List.toFinset by
        funext t; simp]
    exact (List.nodup_reverse.mpr (List.nodup_sublistsLen k hnd)).map_on fun s₁ h1 s₂ h2 heq =>
      sublist_eq_of_toFinset_eq hnd
        (List.mem_sublistsLen.mp (List.mem_reverse.mp h1)).1
        (List.mem_sublistsLen.mp (List.mem_reverse.mp h2)).1 heq

/-- The number of `k`-sublists of `xs` whose elements all satisfy `p` equals
`(xs.countP p).choose k`. -/
theorem countP_all_sublistsOfLen (p : ℕ → Bool) (k : ℕ) (xs : List ℕ) :
    ((sublistsOfLen k xs).countP (fun s => s.all p)) = (xs.countP p).choose k := by
  rw [sublistsOfLen_eq_sublistsLen, List.countP_map, List.countP_reverse]
  have hfn : ((fun s : List ℕ => s.all p) ∘ List.reverse) = fun s => s.all p := by
    funext s; simp
  rw [hfn]
  induction xs generalizing k with
  | nil => cases k <;> simp [List.sublistsLen_zero, List.sublistsLen_succ_nil]
  | cons a rest ih =>
    cases k with
    | zero => simp [List.sublistsLen_zero]
    | succ k =>
      rw [List.sublistsLen_succ_cons, List.countP_append, List.countP_map, List.countP_cons,
        ih (k + 1)]
      cases ha : p a
      · simp [Function.comp_def, ha]
      · simp only [Function.comp_def, List.all_cons, ha, Bool.true_and, ↓reduceIte]
        rw [ih k, Nat.add_comm, Nat.choose_succ_succ]

private theorem sublistsStep_iter_sublist (xs : List ℕ) (k : ℕ) :
    ∀ j ≤ k, ∀ st ∈ (fun M => M.flatMap sublistsStep)^[j] [(k, xs, [])],
      st.1 = k - j ∧ (st.2.2.reverse ++ st.2.1).Sublist xs := by
  intro j
  induction j with
  | zero =>
    intro _ st hst
    simp only [Function.iterate_zero_apply, List.mem_singleton] at hst
    subst hst
    exact ⟨by omega, by simp⟩
  | succ j ih =>
    intro hj st hst
    rw [Function.iterate_succ_apply'] at hst
    obtain ⟨⟨rp, ptl, ppicked⟩, hprev, hst'⟩ := List.mem_flatMap.mp hst
    obtain ⟨hp1, hsub⟩ := ih (by omega) (rp, ptl, ppicked) hprev
    have hpos : rp = (k - j - 1) + 1 := by omega
    subst hpos
    simp only [sublistsStep, List.mem_map, List.mem_range] at hst'
    rcases hst' with ⟨idx, hidx, rfl⟩
    have hget : ptl.getD idx 0 = ptl[idx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    have hdrop : (ptl[idx] :: ptl.drop (idx + 1)).Sublist ptl :=
      (List.drop_eq_getElem_cons hidx).symm ▸ List.drop_sublist idx ptl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget]
    exact ⟨by omega, (List.Sublist.append_left hdrop ppicked.reverse).trans hsub⟩

/-- `linearPolyBox` `MultiTapeTM` certificate for `sublistsOfLen`. -/
theorem computableInO_sublistsOfLen_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dK dX : ℕ} {kFn : ι → ℕ} {xsFn : ι → List ℕ}
    (hk : ComputableInOWithOutput kFn encIn encNat
      (fun q => linearPolyBox (E q) (N q) (W q) dK)
      (fun q => linearPolyBox (E q) (N q) (W q) dK))
    (hxs : ComputableInOWithOutput xsFn encIn (encList encNat)
      (fun q => linearPolyBox (E q) (N q) (W q) dX)
      (fun q => linearPolyBox (E q) (N q) (W q) dX))
    (hk_le : kFn ≼ W)
    (hxs_sz : (fun q => (encList encNat (xsFn q)).length) ≼ W)
    (hN_bound : ∃ c, ∀ q j, j ≤ kFn q → (xsFn q).length.choose j ≤ c * (N q + 1)) :
    ∃ d, ComputableInOWithOutput (fun q => sublistsOfLen (kFn q) (xsFn q))
      encIn (encList (encList encNat))
      (fun q => linearPolyBox (E q) (N q) (W q) d)
      (fun q => linearPolyBox (E q) (N q) (W q) d) := by
  let encSt : (ℕ × List ℕ × List ℕ) ↪ List Bool :=
    encProd encNat (encProd (encList encNat) (encList encNat))
  have hstep : ComputableInPolyTime sublistsStep encSt (encList encSt) := by
    have hraw : ComputableInPolyTime
        (fun st : ℕ × List ℕ × List ℕ =>
          if decide (st.1 = 0) then [(0, ([] : List ℕ), st.2.2)]
          else (List.range st.2.1.length).map fun idx =>
            (st.1 - 1, st.2.1.drop (idx + 1), st.2.1.getD idx 0 :: st.2.2))
        encSt (encList encSt) := by polytime
    exact hraw.of_enc_eq fun ⟨r, tl, picked⟩ => by cases r <;> simp [sublistsStep]
  have hpair_sz : (fun q => (encProd encNat (encList encNat) (kFn q, xsFn q)).length) ≼ W := by
    have hksz := (BigOLe.of_le fun q => length_encNat_le_self (kFn q)).trans hk_le
    exact (BigOLe.of_le fun q => by enc_len).trans
      ((hksz.const_mul 2).add (hxs_sz.add (BigOLe.const 1 W)))
  obtain ⟨_, hinit⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hk hxs)
    (by polytime : ComputableInPolyTime (fun p : ℕ × List ℕ => [(p.1, p.2, ([] : List ℕ))])
      (encProd encNat (encList encNat)) (encList encSt)) hpair_sz
  obtain ⟨cN, hcN⟩ := hN_bound
  have ⟨cK, hcK⟩ := hk_le
  obtain ⟨cX, hcX⟩ := hxs_sz
  have hlen_j (q : ι) (j : ℕ) (hj : j ≤ kFn q) :
      ((fun M => M.flatMap sublistsStep)^[j] [(kFn q, xsFn q, [])]).length ≤ cN * (N q + 1) :=
    (sublistsStep_iter_length (xsFn q) (kFn q) [] j hj).le.trans (hcN q j hj)
  have hbound_st : ∀ (q : ι) (j : ℕ), j ≤ kFn q →
      ∀ st ∈ (fun M => M.flatMap sublistsStep)^[j] [(kFn q, xsFn q, [])],
        (encSt st).length ≤ (2 * cK + 3 * cX + 4) * (W q + 1) := by
    intro q j hj st hst
    obtain ⟨hs1, hsub⟩ := sublistsStep_iter_sublist (xsFn q) (kFn q) j hj st hst
    have h1 : (encNat st.1).length ≤ kFn q := (length_encNat_le_self _).trans (by omega)
    have h2 := length_encList_sublist encNat ((List.sublist_append_right _ _).trans hsub)
    have h3 : (encList encNat st.2.2).length ≤ (encList encNat (xsFn q)).length :=
      (length_encList_reverse encNat st.2.2).symm ▸
        length_encList_sublist encNat ((List.sublist_append_left _ _).trans hsub)
    have hlen : (encSt st).length ≤ 2 * (encNat st.1).length + 2 * (encList encNat st.2.1).length +
        (encList encNat st.2.2).length + 2 := by enc_len [encSt]
    nlinarith [hcK q, hcX q]
  obtain ⟨_, hiter⟩ := computableInO_iterFlatMap_box hk hinit hstep hk_le
    ⟨max cN (2 * cK + 3 * cX + 4), fun q j hj =>
      ⟨(hlen_j q j hj).trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
        fun st hst => (hbound_st q j hj st hst).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩⟩
  exact computableInO_streamMap_box hiter
    (by polytime : ComputableInPolyTime (fun st : ℕ × List ℕ × List ℕ => st.2.2)
      encSt (encList encNat))
    ⟨cN, fun q => hlen_j q (kFn q) le_rfl⟩
    ⟨2 * cK + 3 * cX + 4, fun q st hst => hbound_st q (kFn q) le_rfl st hst⟩

/-! ### 3. Base-`b` tuple enumeration (`allBaseTuples`) -/

private def baseTupleStep (st : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  (List.range st.1).map fun d => (st.1, d :: st.2)

/-- All `len`-tuples over `{0, …, base - 1}`, generated via `iterFlatMap` for direct `linearPolyBox`
certification. -/
def allBaseTuples (len base : ℕ) : List (List ℕ) :=
  ((fun L => L.flatMap baseTupleStep)^[len] [(base, [])]).map Prod.snd

/-- Exact number of `len`-tuples over `{0, …, base - 1}`: `base ^ len`. -/
@[simp, scoped grind =]
theorem length_allBaseTuples (len base : ℕ) : (allBaseTuples len base).length = base ^ len := by
  have hgen : ∀ k (L : List (ℕ × List ℕ)), (∀ p ∈ L, p.1 = base) →
      ((fun M => M.flatMap baseTupleStep)^[k] L).length = L.length * base ^ k := by
    intro k
    induction k with
    | zero => intro L _; simp
    | succ k ih =>
      intro L hL
      rw [Function.iterate_succ_apply, ih (L.flatMap baseTupleStep) (by
          intro q hq
          obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
          simp only [baseTupleStep, List.mem_map, List.mem_range] at hqp
          rcases hqp with ⟨_, _, rfl⟩
          exact hL p hp),
        List.length_flatMap]
      have hmap : L.map (fun p => (baseTupleStep p).length) = L.map (fun _ => base) :=
        List.map_congr_left fun p hp => by simp [baseTupleStep, hL p hp]
      rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul, pow_succ', Nat.mul_assoc]
  simpa [allBaseTuples] using hgen len [(base, [])] (by simp)

private theorem baseTupleStep_iter_mem (base : ℕ) :
    ∀ k st, st ∈ (fun L => L.flatMap baseTupleStep)^[k] [(base, [])] ↔
      st.1 = base ∧ st.2.length = k ∧ ∀ d ∈ st.2, d < base := by
  intro k
  induction k with
  | zero =>
    intro ⟨b, xs⟩
    simp only [Function.iterate_zero_apply, List.mem_singleton, Prod.mk.injEq,
      List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, by simp⟩
    · rintro ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro ⟨b, xs⟩
    rw [Function.iterate_succ_apply', List.mem_flatMap]
    constructor
    · rintro ⟨prev, hprev, hst⟩
      obtain ⟨hb, hl, hlt⟩ := (ih prev).mp hprev
      simp only [baseTupleStep, List.mem_map, List.mem_range] at hst
      rcases hst with ⟨d, hd, hst⟩
      rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
      exact ⟨hb, by simp [hl], fun u hu =>
        (List.mem_cons.mp hu).elim (fun h => h ▸ hb ▸ hd) (hlt u)⟩
    · rintro ⟨rfl, hlen, hlt⟩
      cases xs with
      | nil => simp at hlen
      | cons d rest =>
        refine ⟨(b, rest), (ih (b, rest)).mpr ⟨rfl, by simpa using hlen, fun u hu =>
          hlt u (List.mem_cons_of_mem d hu)⟩, ?_⟩
        simp only [baseTupleStep, List.mem_map, List.mem_range]
        exact ⟨d, hlt d List.mem_cons_self, rfl⟩

/-- Exact membership characterization of `allBaseTuples`. -/
@[simp, scoped grind =]
theorem mem_allBaseTuples_iff {len base : ℕ} {xs : List ℕ} :
    xs ∈ allBaseTuples len base ↔ xs.length = len ∧ ∀ d ∈ xs, d < base := by
  simp only [allBaseTuples, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨b, t, hmem, rfl⟩
    exact ((baseTupleStep_iter_mem base len (b, t)).mp hmem).2
  · rintro ⟨hlen, hlt⟩
    exact ⟨base, xs, (baseTupleStep_iter_mem base len (base, xs)).mpr ⟨rfl, hlen, hlt⟩, rfl⟩

/-- `allBaseTuples len base` is duplicate-free. -/
theorem nodup_allBaseTuples (len base : ℕ) : (allBaseTuples len base).Nodup := by
  have hgen : ∀ k, ((fun L => L.flatMap baseTupleStep)^[k] [(base, [])]).Nodup ∧
      ∀ p ∈ (fun L => L.flatMap baseTupleStep)^[k] [(base, [])], p.1 = base := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨List.nodup_flatMap.mpr ⟨fun p _ => List.nodup_range.map fun _ _ h => by simpa using h,
        ih.1.imp_of_mem fun _ _ hne x h1 h2 => ?_⟩, fun q hq => ?_⟩
      · simp only [baseTupleStep, List.mem_map, List.mem_range] at h1 h2
        rcases h1 with ⟨d₁, _, rfl⟩
        rcases h2 with ⟨d₂, _, h2⟩
        rcases Prod.mk.inj h2 with ⟨hb, hl⟩
        exact hne (Prod.ext hb.symm (List.cons.inj hl).2.symm)
      · obtain ⟨prev, hprev, hqp⟩ := List.mem_flatMap.mp hq
        simp only [baseTupleStep, List.mem_map] at hqp
        rcases hqp with ⟨_, _, rfl⟩
        exact ih.2 prev hprev
  exact (hgen len).1.map_on fun st₁ h1 st₂ h2 heq =>
    Prod.ext (((hgen len).2 st₁ h1).trans ((hgen len).2 st₂ h2).symm) heq

/-- Native `MultiTapeTM` `linearPolyBox` certificate for `allBaseTuples` (`hlen` outputs binary
`encNat`, while `hbase` outputs unary `encUnary`). -/
theorem computableInO_allBaseTuples_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dL dB : ℕ} {lenFn baseFn : ι → ℕ}
    (hlen : ComputableInOWithOutput lenFn encIn encNat
      (fun q => linearPolyBox (E q) (N q) (W q) dL)
      (fun q => linearPolyBox (E q) (N q) (W q) dL))
    (hbase : ComputableInOWithOutput baseFn encIn encUnary
      (fun q => linearPolyBox (E q) (N q) (W q) dB)
      (fun q => linearPolyBox (E q) (N q) (W q) dB))
    (hlen_le : lenFn ≼ W) (hbase_le : baseFn ≼ W)
    (hN_bound : (fun q => (baseFn q) ^ (lenFn q)) ≼ N) :
    ∃ d, ComputableInOWithOutput (fun q => allBaseTuples (lenFn q) (baseFn q))
      encIn (encList (encList encNat))
      (fun q => linearPolyBox (E q) (N q) (W q) d)
      (fun q => linearPolyBox (E q) (N q) (W q) d) := by
  let encSt := encProd encUnary (encList encNat)
  have hstep : ComputableInPolyTime baseTupleStep encSt (encList encSt) := by
    have hrange : ComputableInPolyTime (fun st : ℕ × List ℕ => List.range st.1)
        encSt (encList encNat) :=
      ((ComputableInPolyTime.map unary_to_binary).comp
        (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ =>
          congrArg (encList encNat) (by simp)
    exact ComputableInPolyTime.mapWithInput hrange (by polytime)
  obtain ⟨_, hinit⟩ := computableInO_comp_polyTime_box hbase
    (by polytime : ComputableInPolyTime (fun b : ℕ => [(b, ([] : List ℕ))])
      encUnary (encList encSt))
    (by simpa [encUnary_apply] using hbase_le)
  obtain ⟨cN, hcN⟩ := hN_bound
  have ⟨cL, hcL⟩ := hlen_le
  obtain ⟨cB, hcB⟩ := hbase_le
  have hW_le (q : ι) : W q ≤ (W q + 1) ^ 2 := by nlinarith
  have hst_bound : ∀ q k, k ≤ lenFn q →
      ∀ st ∈ (fun L => L.flatMap baseTupleStep)^[k] [(baseFn q, [])],
        (encSt st).length ≤ 16 * (cL + cB + 1) ^ 2 * (W q + 1) ^ 2 := by
    intro q k hk st hst
    have hmem := (baseTupleStep_iter_mem (baseFn q) k st).mp hst
    have hl2 : (encList encNat st.2).length ≤ lenFn q * (2 * baseFn q + 1) :=
      length_encList_le_mul encNat (by omega) fun d hd =>
        (length_encNat_le_self d).trans (hmem.2.2 d hd).le
    have hlen_st : (encSt st).length ≤ 2 * baseFn q + 1 + (encList encNat st.2).length := by
      have hm1 := hmem.1
      enc_len [encSt]
    have hL : lenFn q ≤ (cL + cB + 1) * (W q + 1) :=
      (hcL q).trans (Nat.mul_le_mul_right _ (by omega))
    have hB : baseFn q ≤ (cL + cB + 1) * (W q + 1) :=
      (hcB q).trans (Nat.mul_le_mul_right _ (by omega))
    have h1 : 1 ≤ (cL + cB + 1) * (W q + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    nlinarith [show ((cL + cB + 1) * (W q + 1)) * ((cL + cB + 1) * (W q + 1)) =
      (cL + cB + 1) ^ 2 * (W q + 1) ^ 2 by ring]
  have hlen_k (q : ι) (k : ℕ) :
      ((fun L => L.flatMap baseTupleStep)^[k] [(baseFn q, [])]).length = (baseFn q) ^ k := by
    simpa [allBaseTuples] using length_allBaseTuples k (baseFn q)
  have hpow_le (q : ι) (k : ℕ) (hk : k ≤ lenFn q) :
      (baseFn q) ^ k ≤ max 1 ((baseFn q) ^ (lenFn q)) := by
    rcases Nat.eq_zero_or_pos (baseFn q) with h0 | hpos
    · cases k <;> simp [h0]
    · exact (Nat.pow_le_pow_right hpos hk).trans (le_max_right _ _)
  obtain ⟨_, hiter⟩ := computableInO_iterFlatMap_box (hlen.weaken_linearPolyBox_width hW_le)
    (hinit.weaken_linearPolyBox_width hW_le) hstep (hlen_le.trans (BigOLe.of_le hW_le))
    ⟨max (cN + 1) (16 * (cL + cB + 1) ^ 2), fun q k hk =>
      ⟨(hlen_k q k).le.trans ((hpow_le q k hk).trans
        ((max_le (by nlinarith) ((hcN q).trans (Nat.mul_le_mul_right _ (by omega)))).trans
          (Nat.mul_le_mul_right _ (le_max_left _ _)))),
        fun st hst => (hst_bound q k hk st hst).trans
          (Nat.mul_le_mul (le_max_right _ _) (Nat.le_succ _))⟩⟩
  obtain ⟨dM, hmap⟩ := computableInO_streamMap_box hiter (ComputableInPolyTime.snd encUnary _)
    ⟨cN, fun q => (hlen_k q (lenFn q)).le.trans (hcN q)⟩
    ⟨16 * (cL + cB + 1) ^ 2, fun q st hst =>
      (hst_bound q (lenFn q) le_rfl st hst).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  exact ⟨2 * dM, hmap.collapse_linearPolyBox_pow_width⟩

/-! ### 4. Cartesian product, left fold, and generic `linearPolyBox` combinators -/

private theorem cartProd_box_nonempty {ι α β γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {N W : ι → ℕ} {d1 d2 : ℕ} (dfltA : α) (dfltB : β)
    {L1 : ι → List α} {L2 : ι → List β} {f : α × β → γ}
    (h1 : ComputableInOWithOutput L1 encIn (encList encA)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d1)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d1))
    (h2 : ComputableInOWithOutput L2 encIn (encList encB)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d2)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d2))
    (hf : ComputableInPolyTime f (encProd encA encB) encC)
    (hNsz : (fun x => (N x).size) ≼ W)
    (h1_len : (fun x => (L1 x).length) ≼ N) (h2_len : (fun x => (L2 x).length) ≼ N)
    (hprod_len : (fun x => (L1 x).length * (L2 x).length) ≼ N)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (W x + 1))
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => (L1 x).flatMap fun a => (L2 x).map fun b => f (a, b))
      encIn (encList encC)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  have hn1 := (ComputableInOWithOutput.listLengthBin encA).comp_linear h1
  have hn2 := (ComputableInOWithOutput.listLengthBin encB).comp_linear h2
  have hsz_of {g : ι → ℕ} (hg : g ≼ N) : (fun x => (encNat (g x)).length) ≼ W :=
    (BigOLe.of_le fun x => by rw [length_encNat_eq_size]).trans (BigOLe.size_of_le_bound hg hNsz)
  have h2_sz := hsz_of h2_len
  have hprod_sz := hsz_of hprod_len
  have hp_sz : (fun x => (encProd encNat encNat ((L1 x).length, (L2 x).length)).length) ≼ W :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((hsz_of h1_len).const_mul 2).add (h2_sz.add (BigOLe.const 1 W)))
  obtain ⟨_, hmul⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hn1 hn2)
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
      (encProd encNat encNat) encNat) hp_sz
  obtain ⟨_, hrange⟩ := computableInO_listRange_box hmul hprod_len hprod_sz
  obtain ⟨cP, hcP⟩ := hprod_sz
  have hidx_le (x : ι) (idx : ℕ) (hidx : idx < (L1 x).length * (L2 x).length) :
      (encNat idx).length ≤ cP * (W x + 1) := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size hidx.le).trans ((length_encNat_eq_size _).symm.le.trans (hcP x))
  have hmap_mem {op : ι → ℕ → ℕ} (hop : ∀ x idx, op x idx ≤ idx) :
      ∃ c, ∀ x, ∀ q ∈ (List.range ((L1 x).length * (L2 x).length)).map (op x),
        (encNat q).length ≤ c * (W x + 1) :=
    ⟨cP, fun x _ h => by
      obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp h
      exact hidx_le x _ ((hop x idx).trans_lt (List.mem_range.mp hi))⟩
  have hdivmod {op : ℕ × ℕ → ℕ} (hop : ComputableInPolyTime op (encProd encNat encNat) encNat) :=
    computableInO_streamMapWith_box hn2 hrange
      (hop.comp (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2, p.1))
        (encProd encNat encNat) (encProd encNat encNat)))
      h2_sz (by simpa using hprod_len) ⟨cP, fun x idx h => hidx_le x idx (List.mem_range.mp h)⟩
  obtain ⟨_, hq1⟩ := hdivmod binary_div
  obtain ⟨_, hq2⟩ := hdivmod binary_mod
  obtain ⟨_, hg1⟩ := computableInO_listMap_getD_box dfltA h1 hq1 hNsz h1_len h1_mem
    (by simpa using hprod_len) (hmap_mem fun _ _ => Nat.div_le_self _ _)
  obtain ⟨_, hg2⟩ := computableInO_listMap_getD_box dfltB h2 hq2 hNsz h2_len h2_mem
    (by simpa using hprod_len) (hmap_mem fun _ _ => Nat.mod_le _ _)
  obtain ⟨dz, hzip⟩ := computableInO_listZipWith_box hg1 hg2 hf hNsz
    (by simpa using hprod_len) (mem_map_getD_len_le encA dfltA h1_mem)
    (by simpa using hprod_len) (mem_map_getD_len_le encB dfltB h2_mem)
  refine ⟨dz, hzip.of_enc_eq fun x => congrArg (encList encC) ?_⟩
  refine List.ext_getElem (by simp [List.length_flatMap]) fun idx h1' h2' => ?_
  have hidx : idx < (L1 x).length * (L2 x).length := by simpa using h1'
  have hn2_pos : 0 < (L2 x).length := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
  have hdiv_lt : idx / (L2 x).length < (L1 x).length := (Nat.div_lt_iff_lt_mul hn2_pos).mpr hidx
  have hmod_lt : idx % (L2 x).length < (L2 x).length := Nat.mod_lt idx hn2_pos
  have hflat := List.getElem?_flatMap_mul_add (L1 x) (fun a => (L2 x).map fun b => f (a, b))
    (L2 x).length (fun _ _ => List.length_map ..) hdiv_lt hmod_lt
  rw [Nat.div_add_mod', List.getElem?_eq_getElem h1',
    List.getElem?_eq_getElem (by simpa using hmod_lt), List.getElem_map] at hflat
  simp [Option.some.inj hflat, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hdiv_lt, List.getElem?_eq_getElem hmod_lt]

/-- Native `MultiTapeTM` `linearPolyBox` certificate for mapped Cartesian products of lists. -/
theorem computableInO_cartProd_box {ι α β γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {N W : ι → ℕ} {d1 d2 : ℕ}
    {L1 : ι → List α} {L2 : ι → List β} {f : α × β → γ}
    (h1 : ComputableInOWithOutput L1 encIn (encList encA)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d1)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d1))
    (h2 : ComputableInOWithOutput L2 encIn (encList encB)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d2)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d2))
    (hf : ComputableInPolyTime f (encProd encA encB) encC)
    (hNsz : (fun x => (N x).size) ≼ W)
    (hprod_len : (fun x => (L1 x).length * (L2 x).length) ≼ N)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (W x + 1))
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => (L1 x).flatMap fun a => (L2 x).map fun b => f (a, b))
      encIn (encList encC)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  by_cases hne : Nonempty α ∧ Nonempty β
  · obtain ⟨⟨dfltA⟩, ⟨dfltB⟩⟩ := hne
    have hite_weaken {δ : Type} {encD : δ ↪ List Bool} {c : ι → Bool} {g : ι → List δ} {dc dg : ℕ}
        (hc : ComputableInOWithOutput c encIn encBool
          (fun x => linearPolyBox (encIn x).length (N x) (W x) dc)
          (fun x => linearPolyBox (encIn x).length (N x) (W x) dc))
        (hg : ComputableInOWithOutput g encIn (encList encD)
          (fun x => linearPolyBox (encIn x).length (N x) (W x) dg)
          (fun x => linearPolyBox (encIn x).length (N x) (W x) dg)) := by
      have hm (d : ℕ) (hd : d ≤ max dc dg) :
          (fun x => linearPolyBox (encIn x).length (N x) (W x) d) ≼
            fun x => linearPolyBox (encIn x).length (N x) (W x) (max dc dg) :=
        BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd
      have hbw := (hm dc (le_max_left _ _)).add
        (BigOLe.ite (fun x => c x = true) (hm 0 (Nat.zero_le _)) (hm dg (le_max_right _ _)))
      exact (hc.ite (computableInO_const_box (encIn := encIn) (encA := encList encD)
        (N := N) (W := W) 0 []) hg).weaken hbw hbw
    have hguard {δ : Type} {c : ι → Bool} {L : ι → List δ} {x : ι} {u : δ}
        (h : u ∈ if c x = true then [] else L x) : u ∈ L x := by
      by_cases hc : c x = true <;> simp_all
    obtain ⟨c1, hc1⟩ := h1_mem
    obtain ⟨c2, hc2⟩ := h2_mem
    obtain ⟨d, hres⟩ := cartProd_box_nonempty dfltA dfltB
      (hite_weaken ((ComputableInDegree.listIsEmpty encB).inO_one.comp_linear h2) h1)
      (hite_weaken ((ComputableInDegree.listIsEmpty encA).inO_one.comp_linear h1) h2) hf hNsz
      ((BigOLe.of_le fun x => by
        cases h : L2 x
        · simp [h]
        · simpa [h] using Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hprod_len)
      ((BigOLe.of_le fun x => by
        cases h : L1 x
        · simp [h]
        · simpa [h] using Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hprod_len)
      ((BigOLe.of_le fun x => by
        cases h1 : L1 x <;> cases h2 : L2 x <;> simp [h1, h2]).trans hprod_len)
      ⟨c1, fun x a ha => hc1 x a (hguard ha)⟩ ⟨c2, fun x b hb => hc2 x b (hguard hb)⟩
    exact ⟨d, hres.of_enc_eq fun x => congrArg (encList encC) (by
      cases h1 : L1 x <;> cases h2 : L2 x <;> simp [h1, h2])⟩
  · exact ⟨0, (computableInO_const_box (encIn := encIn) (encA := encList encC) (N := N) (W := W)
      0 []).of_enc_eq fun x => congrArg (encList encC) (by
        cases L1 x with
        | nil => rfl
        | cons a _ =>
          cases L2 x with
          | nil => simp
          | cons b _ => exact absurd ⟨⟨a⟩, ⟨b⟩⟩ hne)⟩

/-- Lift `ComputableInOWithOutput.streamFold_pair_final` into a `linearPolyBox` `MultiTapeTM`
certificate for `List.foldl`. -/
theorem computableInO_listFoldl_box {ι σ α : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encA : α ↪ List Bool}
    {E N W : ι → ℕ} {dI dL : ℕ} {initFn : ι → σ} {LFn : ι → List α} {step : σ × α → σ}
    (hinit : ComputableInOWithOutput initFn encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) dI)
      (fun x => linearPolyBox (E x) (N x) (W x) dI))
    (hL : ComputableInOWithOutput LFn encIn (encList encA)
      (fun x => linearPolyBox (E x) (N x) (W x) dL)
      (fun x => linearPolyBox (E x) (N x) (W x) dL))
    (hstep : ComputableInPolyTime step (encProd encS encA) encS)
    (hL_len : (fun x => (LFn x).length) ≼ N)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (W x + 1))
    (hS_pref : ∃ c, ∀ x j, j ≤ (LFn x).length →
      (encS (((LFn x).take j).foldl (fun s a => step (s, a)) (initFn x))).length ≤
        c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => (LFn x).foldl (fun s a => step (s, a)) (initFn x))
      encIn encS
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨cA, hcA⟩ := hL_mem
  obtain ⟨cS, hcS⟩ := hS_pref
  let lMax (q : σ × List α) : ℕ :=
    listMax (fun j => (encS (streamState q.1 step q.2 j)).length) (List.range (q.2.length + 1)) +
      listMax (fun a => (encA a).length) q.2
  obtain ⟨ds, hsf⟩ := ComputableInOWithOutput.streamFold_pair_final (encA := encA) (encS := encS)
    (encOut := encS) (lMax := lMax) hstep ComputableInPolyTime.id'
    (fun q j hj => (le_listMax (f := fun k => (encS (streamState q.1 step q.2 k)).length)
      (List.mem_range.mpr (by omega))).trans (Nat.le_add_right _ _))
    (fun q j hj => (le_listMax (f := fun a => (encA a).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  exact computableInO_streamFold_box (Wst := lMax)
    (hsf.weaken (BigOLe.of_le fun _ => Nat.le_add_left _ _)
      (BigOLe.of_le fun _ => Nat.le_add_right _ _))
    hinit hL
    ⟨cS, fun x => by simpa only [List.take_zero, List.foldl_nil] using hcS x 0 (Nat.zero_le _)⟩
    hL_len ⟨cA, hcA⟩
    (BigOLe.add
      (u := fun x => listMax (fun j => (encS (streamState (initFn x) step (LFn x) j)).length)
        (List.range ((LFn x).length + 1)))
      ⟨cS, fun x => listMax_le fun j hj => by
        simpa only [streamState] using hcS x j (by have := List.mem_range.mp hj; omega)⟩
      (BigOLe.listMax_of_mem_le hcA))

/-- Generic weakening for composing two `linearPolyBox` computations when the intermediate input
size and width are `≼ W`. -/
theorem linearPolyBox_comp_weaken {ι : Type*} {E₁ E₂ N₁ N₂ N W₁ W₂ W : ι → ℕ} {d₁ d₂ : ℕ}
    (hN₁ : ∀ x, N₁ x ≤ N x) (hN₂ : ∀ x, N₂ x ≤ N x) (hW₁ : ∀ x, W₁ x ≤ W x)
    (hE₂ : E₂ ≼ W) (hW₂ : W₂ ≼ W) :
    (fun x => linearPolyBox (E₁ x) (N₁ x) (W₁ x) d₁ + linearPolyBox (E₂ x) (N₂ x) (W₂ x) d₂) ≼
      fun x => linearPolyBox (E₁ x) (N x) (W x) (max (max d₁ d₂) 1) := by
  let D := max (max d₁ d₂) 1
  have h1 : (fun x => linearPolyBox (E₁ x) (N₁ x) (W₁ x) d₁) ≼
      fun x => linearPolyBox (E₁ x) (N x) (W x) D :=
    BigOLe.of_le fun x => linearPolyBox_mono le_rfl (hN₁ x) (hW₁ x) (by dsimp only [D]; omega)
  have h2 : (fun x => linearPolyBox (E₂ x) (N₂ x) (W₂ x) d₂) ≼
      fun x => linearPolyBox (E₁ x) (N x) (W x) D :=
    BigOLe.linearPolyBox_of_pow_width (k := 1)
      (BigOLe.width_linearPolyBox hE₂ (by dsimp only [D]; omega))
      (BigOLe.of_le hN₂)
      (hW₂.trans (BigOLe.of_le fun x => by rw [pow_one]; exact Nat.le_succ _))
      (by dsimp only [D]; omega)
  exact h1.add h2

/-- Lift a `ComputableInPolyTime` function directly into a `linearPolyBox` certificate when the
encoded input length is `O(W + 1)`. -/
theorem computableInO_of_polyTime_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encOut : α ↪ List Bool}
    {E N W : ι → ℕ} {f : ι → α}
    (hf : ComputableInPolyTime f encIn encOut)
    (hE : (fun x => (encIn x).length) ≼ W) :
    ∃ d, ComputableInOWithOutput f encIn encOut
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dp, hfp⟩ := hf.exists_computableInO_pow
  exact ⟨dp, hfp.weaken
    (BigOLe.pow_linearPolyBox (hE.add (BigOLe.const 1 W)) le_rfl)
    (BigOLe.pow_linearPolyBox (hE.add (BigOLe.const 1 W)) le_rfl)⟩

/-- Lift `computableInO_allMasks` into a `linearPolyBox` `MultiTapeTM` certificate. -/
theorem computableInO_allMasks_box {ι : Type} {encIn : ι ↪ List Bool}
    {E N W : ι → ℕ} {dk : ℕ} {kFn : ι → ℕ}
    (hk : ComputableInOWithOutput kFn encIn encNat
      (fun x => linearPolyBox (E x) (N x) (W x) dk)
      (fun x => linearPolyBox (E x) (N x) (W x) dk))
    (h2k : (fun x => 2 ^ kFn x) ≼ N) (hk_le : kFn ≼ W) :
    ∃ d, ComputableInOWithOutput (fun x => allMasks (kFn x)) encIn (encList encBits)
      (fun x => linearPolyBox (E x) (N x) (W x) d)
      (fun x => linearPolyBox (E x) (N x) (W x) d) := by
  obtain ⟨dm, hm⟩ := computableInO_allMasks
  let D := max (max dk dm) 1
  have hstep : (fun x => linearPolyBox (E x) (N x) (W x) dk +
      2 ^ kFn x * (kFn x + 1) ^ dm) ≼ fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (BigOLe.mul_pow_linearPolyBox h2k (hk_le.add (BigOLe.const 1 W)) (by omega))
  exact ⟨D, (hm.comp hk).weaken hstep hstep⟩

/-- Select the last element paired with target index `idx x` from an indexed stream `xs x`
(falling back to `dflt` if `idx x` does not occur) in `linearPolyBox` time and space. -/
theorem computableInO_pickIndexed_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool}
    {N W : ι → ℕ} {d₁ d₂ : ℕ}
    {idx : ι → ℕ} {xs : ι → List (α × ℕ)} (dflt : α)
    (hidx : ComputableInOWithOutput idx encIn encNat
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₁)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₁))
    (hxs : ComputableInOWithOutput xs encIn (encList (encProd encA encNat))
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₂)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d₂))
    (hidx_sz : (fun x => (encNat (idx x)).length) ≼ W)
    (hxs_len : (fun x => (xs x).length) ≼ N)
    (hxs_mem : ∃ c, ∀ x, ∀ p ∈ xs x, (encProd encA encNat p).length ≤ c * (W x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => (xs x).foldl (fun acc p => if p.2 = idx x then p.1 else acc) dflt)
      encIn encA
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) d) := by
  let encQ := encProd (encProd encNat encA) (encProd encA encNat)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × α) × (α × ℕ) => (q.1.1, if q.2.2 = q.1.1 then q.2.1 else q.1.2))
      encQ (encProd encNat encA) := by
    have hb : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.1.1) encQ encNat := by polytime
    have hacc : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.1.2) encQ encA := by polytime
    have hI : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.2.1) encQ encA := by polytime
    have hi : ComputableInPolyTime (fun q : (ℕ × α) × (α × ℕ) => q.2.2) encQ encNat := by polytime
    exact hb.prod ((ComputableInPolyTime.ite (hi.beq hb) hI hacc).of_enc_eq fun q =>
      congrArg encA (by simp [beq_iff_eq]))
  have hinv (b : ℕ) (l : List (α × ℕ)) (acc : α) :
      l.foldl (fun s p => (s.1, if p.2 = s.1 then p.1 else s.2)) (b, acc) =
      (b, l.foldl (fun a p => if p.2 = b then p.1 else a) acc) := by
    induction l generalizing acc with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldl_cons, ih]
  have hmem (b : ℕ) (l : List (α × ℕ)) (acc : α) :
      let r := l.foldl (fun a p => if p.2 = b then p.1 else a) acc
      r = acc ∨ ∃ p ∈ l, r = p.1 := by
    induction l generalizing acc with
    | nil => exact Or.inl rfl
    | cons x _ ih =>
      rcases ih (if x.2 = b then x.1 else acc) with h | ⟨p, hp, hr⟩
      · by_cases hx : x.2 = b
        · exact Or.inr ⟨x, List.mem_cons_self, by simpa [hx] using h⟩
        · exact Or.inl (by simpa [hx] using h)
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hr⟩
  obtain ⟨cI, hcI⟩ := hidx_sz
  obtain ⟨cM, hcM⟩ := hxs_mem
  let C := 2 * cI + cM + (encA dflt).length + 4
  have hbound (x : ι) (l : List (α × ℕ)) (hl : ∀ p ∈ l, p ∈ xs x) :
      (encProd encNat encA
        (l.foldl (fun s p => (s.1, if p.2 = s.1 then p.1 else s.2)) (idx x, dflt))).length ≤
        C * (W x + 1) := by
    rw [hinv]
    have hi := hcI x
    rcases hmem (idx x) l dflt with h0 | ⟨p, hp, hr⟩
    · rw [h0, length_encProd]
      dsimp only [C]
      nlinarith
    · rw [hr]
      have hm := hcM x p (hl p hp)
      rw [length_encProd] at hm ⊢
      dsimp only [C]
      nlinarith
  obtain ⟨_, hpick⟩ := computableInO_listFoldl_box
    (computableInO_prod_box hidx (computableInO_const_box (encIn := encIn) (encA := encA)
      (N := N) (W := W) 0 dflt))
    hxs hstep hxs_len ⟨cM, hcM⟩
    ⟨C, fun x j _ => hbound x ((xs x).take j) fun _ h => List.mem_of_mem_take h⟩
  obtain ⟨d, hfin⟩ := computableInO_comp_polyTime_box hpick (ComputableInPolyTime.snd encNat encA)
    ⟨C, fun x => hbound x (xs x) fun _ h => h⟩
  exact ⟨d, hfin.of_enc_eq fun x => congrArg encA (by rw [hinv])⟩

/-- Collapse a `linearPolyBox` envelope with polynomial-power width `(W x + 1) ^ k` and an additive
extra term `B₁ x` into `linearPolyBox (E x) (N₂ x) (W x) D + B₂ x`. -/
theorem linearPolyBox_pow_width_add_weaken {ι : Type*} {E N₁ N₂ W B₁ B₂ : ι → ℕ}
    {d₁ d₂ k D : ℕ}
    (hN : ∀ x, N₁ x ≤ N₂ x) (hB : ∀ x, B₁ x ≤ B₂ x) (hd₁ : d₁ ≤ D) (hd₂ : k * d₂ ≤ D) :
    (fun x => linearPolyBox (linearPolyBox (E x) (N₁ x) (W x) d₁ + B₁ x) (N₂ x)
        ((W x + 1) ^ k) d₂) ≼
      fun x => linearPolyBox (E x) (N₂ x) (W x) D + B₂ x :=
  (BigOLe.of_le fun x => by
    have := linearPolyBox_mono (e₁ := E x) (w₁ := W x) le_rfl (hN x) le_rfl hd₁
    have := hB x
    omega).add
    ((BigOLe.of_le fun x => by simp only [linearPolyBox, zero_add]; exact le_rfl).trans
      ((BigOLe.linearPolyBox_of_pow_width (E₁ := fun _ => 0) (E₂ := E) (N₁ := N₂) (N₂ := N₂)
        (W₁ := fun x => (W x + 1) ^ k) (W₂ := W) (k := k) (d := d₂) (D := D)
        (BigOLe.of_le fun _ => Nat.zero_le _) (BigOLe.refl N₂) (BigOLe.refl _) hd₂).trans
        (BigOLe.of_le fun _ => Nat.le_add_right _ _)))

/-- Checked concrete witness for `sublistsOfLen` (exact double-reversed order relative to
`List.sublistsLen`) and `allBaseTuples`. -/
private example :
    sublistsOfLen 2 [0, 1, 2] = [[1, 0], [2, 0], [2, 1]] ∧
    allBaseTuples 2 2 = [[0, 0], [1, 0], [0, 1], [1, 1]] := by
  decide

end Turing.MultiTapeTM
