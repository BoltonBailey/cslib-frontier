/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# 3-Regular Exact Cover by 3-Sets (`3XC-3`): Variable Gadgets

Uniform cyclic variable gadgets for any occurrence list `O`: true/false branch covers
(`gadgetTrue`, `gadgetFalse`), the combined `7 * O.length`-triple gadget (`varGadget`),
polynomial-time computability (`computableInPolyTime_varGadget`), exact `3`-regularity on internal
elements (`countP_varGadget_internal`), and the forcing lemma (`varGadget_forcing`).

For `d = O.length` and `n = 2 * d`, the internal universe `[base, base + 6 * d)` splits into `n`
cycle pairs `(a_m, b_m) = (base + 2 * m, base + 2 * m + 1)` and `n` tail elements
`t_m = base + 2 * n + m` (`m < n`):

- `T_r = [3 * O[r / 3] + r % 3, base + 2 * r, base + 2 * r + 1]` (`r < 3 * d`, `gadgetTrue`),
- `F_m = [a_m, b_{(m - 1) mod n}, t_m]` (`m < n`, `gadgetFalse`),
- `G_m = [a_m, b_{(m + 1) mod n}, t_{(m + 1) mod n}]` (`m < n`, private `gadgetAux`).

Each internal element appears in one `T`-, one `F`-, and one `G`-triple; any exact cover of the
internal elements drawn from `varGadget base O` selects either all `T`-triples or none of them.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace ThreeExactCoverRegular

private def cycPrev (n m : ℕ) : ℕ :=
  if m == 0 then n - 1 else m - 1

private def cycNext (n m : ℕ) : ℕ :=
  if m + 1 == n then 0 else m + 1

private def gadgetT (base : ℕ) (O : List ℕ) (r : ℕ) : List ℕ :=
  [3 * O.getD (r / 3) 0 + r % 3, base + 2 * r, base + 2 * r + 1]

private def cyclicTriple (f g : ℕ → ℕ → ℕ) (base n m : ℕ) : List ℕ :=
  [base + 2 * m, base + 2 * f n m + 1, base + 2 * n + g n m]

private abbrev gadgetF := cyclicTriple cycPrev (fun _ m ↦ m)
private abbrev gadgetG := cyclicTriple cycNext cycNext

/-- True-branch exact cover of a variable gadget (`3 * O.length` `T`-sets). -/
def gadgetTrue (base : ℕ) (O : List ℕ) : List (List ℕ) :=
  O.zipIdx.flatMap fun p ↦
    [[3 * p.1, base + 6 * p.2, base + 6 * p.2 + 1],
     [3 * p.1 + 1, base + 6 * p.2 + 2, base + 6 * p.2 + 3],
     [3 * p.1 + 2, base + 6 * p.2 + 4, base + 6 * p.2 + 5]]

/-- False-branch exact cover of a variable gadget (`2 * O.length` `F`-sets). -/
def gadgetFalse (base : ℕ) (O : List ℕ) : List (List ℕ) :=
  (List.range (2 * O.length)).map (gadgetF base (2 * O.length))

private def gadgetAux (base : ℕ) (O : List ℕ) : List (List ℕ) :=
  (List.range (2 * O.length)).map (gadgetG base (2 * O.length))

/-- Uniform variable gadget for occurrence list `O`: `3 * O.length` `T`-sets, `2 * O.length`
`F`-sets, and `2 * O.length` auxiliary `G`-sets. -/
def varGadget (base : ℕ) (O : List ℕ) : List (List ℕ) :=
  gadgetTrue base O ++ gadgetFalse base O ++ gadgetAux base O

/-! ### Polynomial-time computability of `varGadget` -/

private theorem computableInPolyTime_gadgetTrue :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ gadgetTrue p.1 p.2)
      (encProd encNat (encList encNat)) encNatSetList := by
  unfold gadgetTrue
  refine ComputableInPolyTime.flatMapWithInput
    ((ComputableInPolyTime.zipIdx encNat).comp (by polytime)) ?_
  have h2 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × ℕ) ↦ q.2.2)
      (encProd (encProd encNat (encList encNat)) (encProd encNat encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  polytime

private theorem computableInPolyTime_cyclic {f g : ℕ → ℕ → ℕ}
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ ↦ f p.1 p.2) (encProd encUnary encUnary) encUnary)
    (hg : ComputableInPolyTime (fun p : ℕ × ℕ ↦ g p.1 p.2) (encProd encUnary encUnary) encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ ↦
        (List.range (2 * p.2.length)).map (cyclicTriple f g p.1 (2 * p.2.length)))
      (encProd encNat (encList encNat)) encNatSetList := by
  unfold cyclicTriple
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  let encQ := encProd (encProd encNat (encList encNat)) encUnary
  have hm : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ ↦ q.2) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hf_b : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ ↦ f (2 * q.1.2.length) q.2)
      encQ encNat := ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have h3 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦ q.1.1 + 2 * (2 * q.1.2.length) + g (2 * q.1.2.length) q.2)
      encQ encNat :=
    (ComputableInPolyTime.binary_add' (by polytime)
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))).binary_add'
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  polytime

private theorem computableInPolyTime_cycPrev :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ cycPrev p.1 p.2)
      (encProd encUnary encUnary) encUnary := by polytime [cycPrev]

private theorem computableInPolyTime_cycNext :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ cycNext p.1 p.2)
      (encProd encUnary encUnary) encUnary := by polytime [cycNext]

/-- The variable gadget `varGadget` is computable in polynomial time. -/
theorem computableInPolyTime_varGadget :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ varGadget p.1 p.2)
      (encProd encNat (encList encNat)) encNatSetList := by
  have hT := computableInPolyTime_gadgetTrue
  have hF := computableInPolyTime_cyclic (g := fun _ m ↦ m) computableInPolyTime_cycPrev
    (by polytime)
  have hG := computableInPolyTime_cyclic computableInPolyTime_cycNext computableInPolyTime_cycNext
  polytime [varGadget, gadgetFalse, gadgetAux]

/-! ### Cyclic index and range-counting helpers -/

private lemma cycPrev_lt {n m : ℕ} (hm : m < n) : cycPrev n m < n := by
  simp only [cycPrev, beq_iff_eq]
  split_ifs <;> omega

private lemma cycNext_lt {n m : ℕ} (hm : m < n) : cycNext n m < n := by
  simp only [cycNext, beq_iff_eq]
  split_ifs <;> omega

private lemma cycNext_cycPrev {n m : ℕ} (hm : m < n) : cycNext n (cycPrev n m) = m := by
  simp only [cycNext, cycPrev, beq_iff_eq]
  split_ifs <;> omega

private lemma cycPrev_cycNext {n m : ℕ} : cycPrev n (cycNext n m) = m := by
  by_cases h : m + 1 = n
  · simp [cycPrev, cycNext, h]; omega
  · simp [cycPrev, cycNext, h]

private lemma cycNext_ne_self {n : ℕ} (hn : 2 ≤ n) (m : ℕ) : cycNext n m ≠ m := by
  simp only [cycNext, beq_iff_eq]
  split_ifs <;> omega

private lemma countP_map_range_eq_one {α : Type*} {n m : ℕ} {f : ℕ → α} {p : α → Bool}
    (hm : m < n) (hpm : p (f m) = true) (huniq : ∀ i < n, p (f i) = true → i = m) :
    ((List.range n).map f).countP p = 1 := by
  rw [List.countP_map, ← List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hm),
    List.count_eq_countP]
  exact List.countP_congr fun i hi ↦ by
    simp only [Function.comp_def, beq_iff_eq]
    exact ⟨huniq i (List.mem_range.mp hi), fun h ↦ h ▸ hpm⟩

private lemma gadgetTrue_aux_eq (base : ℕ) (O : List ℕ) (k : ℕ) :
    ((O.zipIdx k).flatMap fun p ↦
      [[3 * p.1, base + 6 * p.2, base + 6 * p.2 + 1],
       [3 * p.1 + 1, base + 6 * p.2 + 2, base + 6 * p.2 + 3],
       [3 * p.1 + 2, base + 6 * p.2 + 4, base + 6 * p.2 + 5]]) =
    (List.range (3 * O.length)).map fun r ↦
      [3 * O.getD (r / 3) 0 + r % 3, base + 2 * (3 * k + r), base + 2 * (3 * k + r) + 1] := by
  induction O generalizing k with
  | nil => simp
  | cons a L ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, ih (k + 1),
      show 3 * (a :: L).length = 3 + 3 * L.length by simp [Nat.mul_add, Nat.add_comm],
      List.range_add, List.map_append, List.map_map]
    congr 1
    · change _ = ([0, 1, 2] : List ℕ).map _
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> exact ⟨rfl, by omega, by omega⟩
    · refine List.map_congr_left fun r _ ↦ ?_
      simp only [Function.comp_def, show (3 + r) / 3 = r / 3 + 1 by omega,
        show (3 + r) % 3 = r % 3 by omega, List.getD_cons_succ, List.cons.injEq, true_and, and_true]
      exact ⟨by omega, by omega⟩

private lemma gadgetTrue_eq_map_range (base : ℕ) (O : List ℕ) :
    gadgetTrue base O = (List.range (3 * O.length)).map (gadgetT base O) := by
  rw [gadgetTrue, gadgetTrue_aux_eq]
  exact List.map_congr_left fun _ _ ↦ by simp [gadgetT]

private lemma gadgetT_head_lt {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {r : ℕ} (hr : r < 3 * O.length) :
    3 * O.getD (r / 3) 0 + r % 3 < base := by
  have := hO_lt O[r / 3] (List.getElem_mem (by omega))
  rw [List.getD_eq_getElem O 0 (by omega)]
  omega

private lemma mem_gadgetT_clause_iff {base : ℕ} {O : List ℕ}
    (hO_nd : O.Nodup) (hO_lt : ∀ j ∈ O, 3 * j + 2 < base)
    {j c r : ℕ} (hj : j ∈ O) (hc : c < 3) (hr : r < 3 * O.length) :
    3 * j + c ∈ gadgetT base O r ↔ r = 3 * O.idxOf j + c := by
  have := hO_lt j hj
  have hidx := List.idxOf_lt_length_iff.mpr hj
  simp only [gadgetT, List.mem_cons, List.not_mem_nil, or_false,
    List.getD_eq_getElem O 0 (by omega : r / 3 < O.length)]
  refine ⟨fun hmem ↦ ?_, fun h ↦ by
    subst h
    simp [show (3 * O.idxOf j + c) / 3 = O.idxOf j by omega,
      show (3 * O.idxOf j + c) % 3 = c by omega, List.getElem_idxOf]⟩
  have hidx_eq := hO_nd.idxOf_getElem (r / 3) (by omega)
  rw [show O[r / 3]'(by omega) = j by omega] at hidx_eq
  omega

/-! ### Generic invariants for cyclic triple families (`gadgetFalse` and `gadgetAux`) -/

private lemma nodup_cyclic (f g : ℕ → ℕ → ℕ) (base n : ℕ) :
    ((List.range n).map (cyclicTriple f g base n)).Nodup :=
  List.nodup_range.map fun m₁ m₂ h ↦ by
    simp only [cyclicTriple, List.cons.injEq] at h
    omega

private lemma cyclicTriple_mem_bounds {f g : ℕ → ℕ → ℕ} {base n m x : ℕ}
    (hm : m < n) (hf : f n m < n) (hg : g n m < n) (hx : x ∈ cyclicTriple f g base n m) :
    base ≤ x ∧ x < base + 3 * n := by
  simp only [cyclicTriple, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> omega

private lemma cyclicTriple_isTriple {f g : ℕ → ℕ → ℕ} {base n m : ℕ}
    (hm : m < n) (hf : f n m < n) :
    (cyclicTriple f g base n m).length = 3 ∧ (cyclicTriple f g base n m).Nodup := by
  simp only [cyclicTriple, List.length_cons, List.length_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, true_and]
  exact ⟨⟨by omega, by omega⟩, by omega⟩

private lemma countP_cyclic_internal {f fInv g gInv : ℕ → ℕ → ℕ} {base n t : ℕ}
    (hf : ∀ i < n, f n i < n) (hg : ∀ i < n, g n i < n)
    (hfInv : ∀ i < n, fInv n i < n) (hgInv : ∀ i < n, gInv n i < n)
    (hff : ∀ i < n, f n (fInv n i) = i) (hff' : ∀ i < n, fInv n (f n i) = i)
    (hgg : ∀ i < n, g n (gInv n i) = i) (hgg' : ∀ i < n, gInv n (g n i) = i)
    (ht : t < 3 * n) :
    ((List.range n).map (cyclicTriple f g base n)).countP (fun S ↦ decide (base + t ∈ S)) = 1 := by
  let m := if t < 2 * n then if t % 2 = 0 then t / 2 else fInv n (t / 2) else gInv n (t - 2 * n)
  have hm : m < n := by
    dsimp only [m]
    split_ifs
    exacts [by omega, hfInv _ (by omega), hgInv _ (by omega)]
  have hmem (i : ℕ) (hi : i < n) : base + t ∈ cyclicTriple f g base n i ↔ i = m := by
    have ⟨_, _⟩ : f n i < n ∧ g n i < n := ⟨hf i hi, hg i hi⟩
    simp only [cyclicTriple, List.mem_cons, List.not_mem_nil, or_false, m]
    split_ifs with h1 h2
    · omega
    · exact ⟨fun h ↦ (hff' i hi).symm ▸ congrArg (fInv n) (show f n i = t / 2 by omega),
        fun h ↦ Or.inr (Or.inl (h ▸ (show base + t = base + 2 * (t / 2) + 1 by omega).trans
          (congrArg (fun x ↦ base + 2 * x + 1) (hff (t / 2) (by omega)).symm)))⟩
    · exact ⟨fun h ↦ (hgg' i hi).symm ▸ congrArg (gInv n) (show g n i = t - 2 * n by omega),
        fun h ↦ Or.inr (Or.inr (h ▸ (show base + t = base + 2 * n + (t - 2 * n) by omega).trans
          (congrArg (fun x ↦ base + 2 * n + x) (hgg (t - 2 * n) (by omega)).symm)))⟩
  exact countP_map_range_eq_one hm (decide_eq_true ((hmem m hm).mpr rfl))
    fun i hi h ↦ (hmem i hi).mp (of_decide_eq_true h)

private lemma countP_cyclic_outside {f g : ℕ → ℕ → ℕ} {base n u : ℕ}
    (hf : ∀ i < n, f n i < n) (hg : ∀ i < n, g n i < n)
    (hu : u < base ∨ base + 3 * n ≤ u) :
    ((List.range n).map (cyclicTriple f g base n)).countP (fun S ↦ decide (u ∈ S)) = 0 :=
  List.countP_eq_zero.mpr fun _ hS huS ↦ by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hS
    have hm' := List.mem_range.mp hm
    exact absurd (cyclicTriple_mem_bounds hm' (hf m hm') (hg m hm') (of_decide_eq_true huS))
      (by omega)

/-! ### Structural invariants of `gadgetTrue`, `gadgetFalse`, and `varGadget` -/

/-- Every triple of `gadgetTrue base O` belongs to `varGadget base O`. -/
theorem gadgetTrue_subset {base : ℕ} {O : List ℕ} {S : List ℕ}
    (hS : S ∈ gadgetTrue base O) : S ∈ varGadget base O := by
  simp [varGadget, hS]

/-- Every triple of `gadgetFalse base O` belongs to `varGadget base O`. -/
theorem gadgetFalse_subset {base : ℕ} {O : List ℕ} {S : List ℕ}
    (hS : S ∈ gadgetFalse base O) : S ∈ varGadget base O := by
  simp [varGadget, hS]

/-- `gadgetTrue base O` has no duplicate triples. -/
theorem nodup_gadgetTrue (base : ℕ) (O : List ℕ) : (gadgetTrue base O).Nodup := by
  rw [gadgetTrue_eq_map_range]
  exact List.nodup_range.map fun r₁ r₂ h ↦ by
    simp only [gadgetT, List.cons.injEq] at h; omega

/-- `gadgetFalse base O` has no duplicate triples. -/
theorem nodup_gadgetFalse (base : ℕ) (O : List ℕ) : (gadgetFalse base O).Nodup :=
  nodup_cyclic _ _ base (2 * O.length)

/-- `gadgetTrue base O` covers each internal element `base + t` (`t < 6 * O.length`) once. -/
theorem countP_gadgetTrue_internal {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {t : ℕ} (ht : t < 6 * O.length) :
    (gadgetTrue base O).countP (fun S ↦ decide (base + t ∈ S)) = 1 := by
  rw [gadgetTrue_eq_map_range]
  refine countP_map_range_eq_one (m := t / 2) (by omega) ?_ fun i hi hmem ↦ ?_
  · simp only [gadgetT, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]; omega
  · have hhd := gadgetT_head_lt hO_lt hi
    simp only [gadgetT, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega

/-- `gadgetTrue base O` covers each clause copy `3 * j + c` (`j ∈ O`, `c < 3`) once. -/
theorem countP_gadgetTrue_clause {base : ℕ} {O : List ℕ}
    (hO_nd : O.Nodup) (hO_lt : ∀ j ∈ O, 3 * j + 2 < base)
    {j : ℕ} (hj : j ∈ O) {c : ℕ} (hc : c < 3) :
    (gadgetTrue base O).countP (fun S ↦ decide (3 * j + c ∈ S)) = 1 := by
  rw [gadgetTrue_eq_map_range]
  have hidx : O.idxOf j < O.length := List.idxOf_lt_length_iff.mpr hj
  refine countP_map_range_eq_one (m := 3 * O.idxOf j + c) (by omega)
    (decide_eq_true ((mem_gadgetT_clause_iff hO_nd hO_lt hj hc (by omega)).mpr rfl))
    fun i hi hmem ↦ (mem_gadgetT_clause_iff hO_nd hO_lt hj hc hi).mp (of_decide_eq_true hmem)

/-- Elements `< base` that are not clause copies of `O` do not appear in `gadgetTrue base O`. -/
theorem countP_gadgetTrue_lt {base : ℕ} {O : List ℕ} {u : ℕ}
    (hu : u < base) (hne : ∀ j ∈ O, ∀ c < 3, u ≠ 3 * j + c) :
    (gadgetTrue base O).countP (fun S ↦ decide (u ∈ S)) = 0 :=
  gadgetTrue_eq_map_range base O ▸ List.countP_eq_zero.mpr fun _ hS huS ↦ by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hS
    have hr' := List.mem_range.mp hr
    simp only [gadgetT, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at huS
    rcases huS with h | h | h <;> try omega
    exact hne O[r / 3] (List.getElem_mem (by omega)) (r % 3) (by omega)
      (List.getD_eq_getElem O 0 (n := r / 3) (by omega) ▸ h)

private lemma countP_gadgetTrue_ge {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {u : ℕ} (hu : base + 6 * O.length ≤ u) :
    (gadgetTrue base O).countP (fun S ↦ decide (u ∈ S)) = 0 :=
  gadgetTrue_eq_map_range base O ▸ List.countP_eq_zero.mpr fun _ hS huS ↦ by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hS
    have hr' := List.mem_range.mp hr
    have := gadgetT_head_lt hO_lt hr'
    simp only [gadgetT, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at huS
    omega

/-- `gadgetFalse base O` covers each internal element `base + t` (`t < 6 * O.length`) once. -/
theorem countP_gadgetFalse_internal {base : ℕ} {O : List ℕ} {t : ℕ} (ht : t < 6 * O.length) :
    (gadgetFalse base O).countP (fun S ↦ decide (base + t ∈ S)) = 1 :=
  countP_cyclic_internal (f := cycPrev) (fInv := cycNext) (g := fun _ m ↦ m) (gInv := fun _ m ↦ m)
    (fun _ ↦ cycPrev_lt) (fun _ h ↦ h) (fun _ ↦ cycNext_lt) (fun _ h ↦ h)
    (fun _ _ ↦ cycPrev_cycNext) (fun _ ↦ cycNext_cycPrev) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by omega)

private lemma countP_gadgetAux_internal {base : ℕ} {O : List ℕ} {t : ℕ} (ht : t < 6 * O.length) :
    (gadgetAux base O).countP (fun S ↦ decide (base + t ∈ S)) = 1 :=
  countP_cyclic_internal (f := cycNext) (fInv := cycPrev) (g := cycNext) (gInv := cycPrev)
    (fun _ ↦ cycNext_lt) (fun _ ↦ cycNext_lt) (fun _ ↦ cycPrev_lt) (fun _ ↦ cycPrev_lt)
    (fun _ ↦ cycNext_cycPrev) (fun _ _ ↦ cycPrev_cycNext)
    (fun _ ↦ cycNext_cycPrev) (fun _ _ ↦ cycPrev_cycNext) (by omega)

private lemma countP_gadgetFalse_outside {base : ℕ} {O : List ℕ} {u : ℕ}
    (hu : u < base ∨ base + 6 * O.length ≤ u) :
    (gadgetFalse base O).countP (fun S ↦ decide (u ∈ S)) = 0 :=
  countP_cyclic_outside (fun _ ↦ cycPrev_lt) (fun _ h ↦ h) (hu.imp id fun h ↦ by omega)

/-- No element `< base` belongs to any triple of `gadgetFalse base O`. -/
theorem countP_gadgetFalse_lt {base : ℕ} {O : List ℕ} {u : ℕ} (hu : u < base) :
    (gadgetFalse base O).countP (fun S ↦ decide (u ∈ S)) = 0 :=
  countP_gadgetFalse_outside (Or.inl hu)

private lemma countP_gadgetAux_outside {base : ℕ} {O : List ℕ} {u : ℕ}
    (hu : u < base ∨ base + 6 * O.length ≤ u) :
    (gadgetAux base O).countP (fun S ↦ decide (u ∈ S)) = 0 :=
  countP_cyclic_outside (fun _ ↦ cycNext_lt) (fun _ ↦ cycNext_lt) (hu.imp id fun h ↦ by omega)

private lemma gadgetT_ne_cyclic {f g : ℕ → ℕ → ℕ} {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {r n m : ℕ} (hr : r < 3 * O.length) :
    gadgetT base O r ≠ cyclicTriple f g base n m := fun h ↦ by
  have := gadgetT_head_lt hO_lt hr
  simp only [gadgetT, cyclicTriple, List.cons.injEq] at h
  omega

private lemma gadgetF_ne_gadgetG {base n m₁ m₂ : ℕ} (hn : 2 ≤ n) :
    gadgetF base n m₁ ≠ gadgetG base n m₂ := fun h ↦ by
  simp only [gadgetF, gadgetG, cyclicTriple, List.cons.injEq] at h
  rw [show m₂ = m₁ by omega] at h
  exact cycNext_ne_self hn m₁ (by omega)

/-- `varGadget base O` has no duplicate triples. -/
theorem nodup_varGadget {base : ℕ} {O : List ℕ} (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) :
    (varGadget base O).Nodup := by
  rw [varGadget, List.append_assoc, List.nodup_append, List.nodup_append]
  refine ⟨nodup_gadgetTrue base O, ⟨nodup_gadgetFalse base O, nodup_cyclic _ _ base (2 * O.length),
    fun _ hS _ hT ↦ by
      obtain ⟨m₁, hm₁, rfl⟩ := List.mem_map.mp hS
      obtain ⟨m₂, _, rfl⟩ := List.mem_map.mp hT
      have := List.mem_range.mp hm₁
      exact gadgetF_ne_gadgetG (by omega)⟩, fun _ hS _ hT ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (gadgetTrue_eq_map_range base O ▸ hS)
  rcases List.mem_append.mp hT with hT | hT <;>
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hT
      exact gadgetT_ne_cyclic hO_lt (List.mem_range.mp hr)

/-- `varGadget base O` contains exactly `7 * O.length` triples. -/
theorem length_varGadget (base : ℕ) (O : List ℕ) :
    (varGadget base O).length = 7 * O.length := by
  simp only [varGadget, gadgetTrue_eq_map_range, gadgetFalse, gadgetAux, List.length_append,
    List.length_map, List.length_range]
  omega

/-- Every entry of `varGadget base O` is a duplicate-free triple. -/
theorem isTriple_of_mem_varGadget {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {S : List ℕ} (hS : S ∈ varGadget base O) :
    S.length = 3 ∧ S.Nodup := by
  simp only [varGadget, List.mem_append, gadgetTrue_eq_map_range, gadgetFalse, gadgetAux,
    List.mem_map, List.mem_range] at hS
  rcases hS with (⟨r, hr, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
  · have := gadgetT_head_lt hO_lt hr
    simp only [gadgetT, List.length_cons, List.length_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, true_and]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · exact cyclicTriple_isTriple hm (cycPrev_lt hm)
  · exact cyclicTriple_isTriple hm (cycNext_lt hm)

/-- Every internal element `base + t` (`t < 6 * O.length`) occurs in exactly `3` triples of
`varGadget base O`. -/
theorem countP_varGadget_internal {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {t : ℕ} (ht : t < 6 * O.length) :
    (varGadget base O).countP (fun S ↦ decide (base + t ∈ S)) = 3 := by
  simp only [varGadget, List.countP_append, countP_gadgetTrue_internal hO_lt ht,
    countP_gadgetFalse_internal ht, countP_gadgetAux_internal ht]

/-- Every element occurring in `varGadget base O` is either a clause copy `3 * j + c` (`j ∈ O`,
`c < 3`) or an internal element in `[base, base + 6 * O.length)`. -/
theorem mem_flatten_varGadget {base : ℕ} {O : List ℕ} {u : ℕ}
    (hu : u ∈ (varGadget base O).flatten) :
    (∃ j ∈ O, ∃ c < 3, u = 3 * j + c) ∨ (base ≤ u ∧ u < base + 6 * O.length) := by
  obtain ⟨S, hS, huS⟩ := List.mem_flatten.mp hu
  simp only [varGadget, List.mem_append, gadgetTrue_eq_map_range, gadgetFalse, gadgetAux,
    List.mem_map, List.mem_range] at hS
  rcases hS with (⟨r, hr, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
  · simp only [gadgetT, List.mem_cons, List.not_mem_nil, or_false] at huS
    rcases huS with rfl | rfl | rfl
    · exact Or.inl ⟨O[r / 3]'(by omega), List.getElem_mem (by omega), r % 3, by omega,
        by rw [List.getD_eq_getElem O 0 (by omega)]⟩
    exacts [Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩]
  · exact Or.inr ((cyclicTriple_mem_bounds hm (cycPrev_lt hm) hm huS).imp_right fun h ↦ by omega)
  · exact Or.inr
      ((cyclicTriple_mem_bounds hm (cycNext_lt hm) (cycNext_lt hm) huS).imp_right fun h ↦ by omega)

/-- Each clause copy `3 * j + c` (`j ∈ O`, `c < 3`) occurs in exactly `1` triple of
`varGadget base O`. -/
theorem countP_varGadget_clause {base : ℕ} {O : List ℕ}
    (hO_nd : O.Nodup) (hO_lt : ∀ j ∈ O, 3 * j + 2 < base)
    {j : ℕ} (hj : j ∈ O) {c : ℕ} (hc : c < 3) :
    (varGadget base O).countP (fun S ↦ decide (3 * j + c ∈ S)) = 1 := by
  have hlt : 3 * j + c < base := by have := hO_lt j hj; omega
  simp only [varGadget, List.countP_append, countP_gadgetTrue_clause hO_nd hO_lt hj hc,
    countP_gadgetFalse_outside (Or.inl hlt), countP_gadgetAux_outside (Or.inl hlt)]

/-- Elements `< base` that are not clause copies of `O` do not occur in `varGadget base O`. -/
theorem countP_varGadget_lt {base : ℕ} {O : List ℕ} {u : ℕ}
    (hu : u < base) (hne : ∀ j ∈ O, ∀ c < 3, u ≠ 3 * j + c) :
    (varGadget base O).countP (fun S ↦ decide (u ∈ S)) = 0 := by
  simp only [varGadget, List.countP_append, countP_gadgetTrue_lt hu hne,
    countP_gadgetFalse_outside (Or.inl hu), countP_gadgetAux_outside (Or.inl hu)]

/-- Elements `≥ base + 6 * O.length` do not occur in `varGadget base O`. -/
theorem countP_varGadget_ge {base : ℕ} {O : List ℕ}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) {u : ℕ} (hu : base + 6 * O.length ≤ u) :
    (varGadget base O).countP (fun S ↦ decide (u ∈ S)) = 0 := by
  simp only [varGadget, List.countP_append, countP_gadgetTrue_ge hO_lt hu,
    countP_gadgetFalse_outside (Or.inr hu), countP_gadgetAux_outside (Or.inr hu)]

/-- Every triple `[x0, x1, x2]` in `varGadget base O` satisfies `base ≤ x1`. -/
theorem second_ge_of_mem_varGadget {base : ℕ} {O : List ℕ} {x0 x1 x2 : ℕ}
    (hmem : [x0, x1, x2] ∈ varGadget base O) : base ≤ x1 := by
  simp only [varGadget, List.mem_append, gadgetTrue_eq_map_range, gadgetFalse, gadgetAux,
    List.mem_map, List.mem_range] at hmem
  rcases hmem with (⟨r, _, h⟩ | ⟨m, _, h⟩) | ⟨m, _, h⟩ <;>
    simp only [gadgetT, gadgetF, gadgetG, cyclicTriple, List.cons.injEq] at h <;> omega

/-! ### Cyclic forcing lemma for `varGadget` -/

private lemma varGadget_oneOf_internal {base : ℕ} {O : List ℕ} {Dg : Finset (List ℕ)}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) (hsub : ∀ S ∈ Dg, S ∈ varGadget base O)
    (hD : ∀ t < 6 * O.length, (Dg.filter (base + t ∈ ·)).card = 1)
    {t r i j : ℕ} (ht : t < 6 * O.length) (hr : r < 3 * O.length)
    (hi : i < 2 * O.length) (hj : j < 2 * O.length)
    (hTr : base + t ∈ gadgetT base O r) (hFi : base + t ∈ gadgetF base (2 * O.length) i)
    (hGj : base + t ∈ gadgetG base (2 * O.length) j) :
    (gadgetT base O r ∈ Dg →
      gadgetF base (2 * O.length) i ∉ Dg ∧ gadgetG base (2 * O.length) j ∉ Dg) ∧
    (gadgetF base (2 * O.length) i ∈ Dg → gadgetG base (2 * O.length) j ∉ Dg) ∧
    (gadgetG base (2 * O.length) j ∉ Dg →
      gadgetT base O r ∈ Dg ∨ gadgetF base (2 * O.length) i ∈ Dg) := by
  have huniq {l : List (List ℕ)} {A B : List ℕ} (h1 : l.countP (fun S ↦ decide (base + t ∈ S)) = 1)
      (hA : A ∈ l) (htA : base + t ∈ A) (hB : B ∈ l) (htB : base + t ∈ B) : A = B :=
    let ⟨_, hC⟩ := List.length_eq_one_iff.mp (List.countP_eq_length_filter.symm.trans h1)
    (List.mem_singleton.mp (hC ▸ List.mem_filter.mpr ⟨hA, decide_eq_true htA⟩)).trans
      (List.mem_singleton.mp (hC ▸ List.mem_filter.mpr ⟨hB, decide_eq_true htB⟩)).symm
  obtain ⟨S₀, hS₀⟩ := Finset.card_eq_one.mp (hD t ht)
  have hmem {S : List ℕ} (htS : base + t ∈ S) : S ∈ Dg ↔ S = S₀ := by
    simp only [← Finset.mem_singleton, ← hS₀, Finset.mem_filter, htS, and_true]
  obtain ⟨hS₀D, hS₀t⟩ := Finset.mem_filter.mp (hS₀ ▸ Finset.mem_singleton_self S₀)
  have hcases : S₀ = gadgetT base O r ∨ S₀ = gadgetF base (2 * O.length) i ∨
      S₀ = gadgetG base (2 * O.length) j := by
    rcases List.mem_append.mp (hsub S₀ hS₀D) with hSF | hS
    · rcases List.mem_append.mp hSF with hS | hS
      · exact Or.inl <| huniq (countP_gadgetTrue_internal hO_lt ht) hS hS₀t
          (gadgetTrue_eq_map_range base O ▸ List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩) hTr
      · exact Or.inr <| Or.inl <| huniq (countP_gadgetFalse_internal ht) hS hS₀t
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) hFi
    · exact Or.inr <| Or.inr <| huniq (countP_gadgetAux_internal ht) hS hS₀t
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) hGj
  rw [hmem hTr, hmem hFi, hmem hGj]
  have hTF := gadgetT_ne_cyclic hO_lt hr
    (f := cycPrev) (g := fun _ m ↦ m) (n := 2 * O.length) (m := i)
  have hTG := gadgetT_ne_cyclic hO_lt hr (f := cycNext) (g := cycNext) (n := 2 * O.length) (m := j)
  have hFG := gadgetF_ne_gadgetG (base := base) (n := 2 * O.length) (m₁ := i) (m₂ := j) (by omega)
  rcases hcases with rfl | rfl | rfl
  exacts [⟨fun _ ↦ ⟨hTF.symm, hTG.symm⟩, fun h ↦ absurd h hTF.symm, fun _ ↦ Or.inl rfl⟩,
    ⟨fun h ↦ absurd h hTF, fun _ ↦ hFG.symm, fun _ ↦ Or.inr rfl⟩,
    ⟨fun h ↦ absurd h hTG, fun h ↦ absurd h hFG, fun h ↦ absurd rfl h⟩]

private lemma varGadget_forcing_T_all_or_none {base : ℕ} {O : List ℕ} {Dg : Finset (List ℕ)}
    (hO_lt : ∀ j ∈ O, 3 * j + 2 < base) (hpos : 1 ≤ O.length)
    (hsub : ∀ S ∈ Dg, S ∈ varGadget base O)
    (hD : ∀ t < 6 * O.length, (Dg.filter (base + t ∈ ·)).card = 1) :
    (∀ r < 3 * O.length, gadgetT base O r ∈ Dg) ∨
      (∀ r < 3 * O.length, gadgetT base O r ∉ Dg) := by
  set n := 2 * O.length
  have ha {m : ℕ} (hm : m < n) := varGadget_oneOf_internal hO_lt hsub hD (t := 2 * m) (r := m)
    (i := m) (j := m) (by omega) (by omega) hm hm
    (by simp [gadgetT]) (by simp [cyclicTriple]) (by simp [cyclicTriple])
  have hb {m : ℕ} (hm : m < n) := varGadget_oneOf_internal hO_lt hsub hD (t := 2 * m + 1) (r := m)
    (i := cycNext n m) (j := cycPrev n m) (by omega) (by omega) (cycNext_lt hm) (cycPrev_lt hm)
    (by simp [gadgetT, Nat.add_assoc])
    (by simp [cyclicTriple, n, cycPrev_cycNext, Nat.add_assoc])
    (by simp [cyclicTriple, n, cycNext_cycPrev hm, Nat.add_assoc])
  have ht {m : ℕ} (hm : m < n) := varGadget_oneOf_internal hO_lt hsub hD (t := 2 * n + m)
    (r := n + m / 2) (i := m) (j := cycPrev n m) (by omega) (by omega) hm (cycPrev_lt hm)
    (by simp only [gadgetT, List.mem_cons, List.not_mem_nil, or_false]; omega)
    (by simp [cyclicTriple, n, Nat.add_assoc])
    (by simp [cyclicTriple, n, cycNext_cycPrev hm, Nat.add_assoc])
  have hstep {m : ℕ} (hm : m < n) (hTm : gadgetT base O m ∈ Dg) :
      gadgetT base O (cycNext n m) ∈ Dg := by
    have hm₁ := cycNext_lt hm
    have h4 := hb hm₁
    have h5 := ht (cycNext_lt hm₁)
    rw [cycPrev_cycNext] at h4 h5
    exact (h4.2.2 ((ha hm).1 hTm).2).elim id fun hFm₂ ↦
      ((ha hm₁).2.2 (h5.2.1 hFm₂)).resolve_right ((hb hm).1 hTm).1
  have hreach (d m : ℕ) (hm : m < n) (hT : gadgetT base O m ∈ Dg) :
      gadgetT base O ((m + d) % n) ∈ Dg := by
    induction d with
    | zero => simpa [Nat.mod_eq_of_lt hm] using hT
    | succ d ih =>
      have hlt := Nat.mod_lt (m + d) (by omega : 0 < n)
      have h := hstep hlt ih
      have hcyc : cycNext n ((m + d) % n) = ((m + d) % n + 1) % n := by
        simp only [cycNext, beq_iff_eq]
        split_ifs with heq
        · simp [heq]
        · exact (Nat.mod_eq_of_lt (by omega)).symm
      rwa [hcyc, Nat.mod_add_mod, Nat.add_assoc] at h
  have hcyc_iff {m : ℕ} (hm : m < n) : gadgetT base O m ∈ Dg ↔ gadgetT base O 0 ∈ Dg :=
    ⟨fun h ↦ by
      simpa [Nat.add_sub_cancel' (by omega : m ≤ n), Nat.mod_self] using hreach (n - m) m hm h,
     fun h ↦ by simpa [Nat.mod_eq_of_lt hm] using hreach m 0 (by omega) h⟩
  have hiff {r : ℕ} (hr : r < 3 * O.length) : gadgetT base O r ∈ Dg ↔ gadgetT base O 0 ∈ Dg := by
    if hrn : r < n then exact hcyc_iff hrn
    else
      have hk : 2 * (r - n) < n := by omega
      have h1 := ht hk
      have h2 := ht (show 2 * (r - n) + 1 < n by omega)
      rw [show n + 2 * (r - n) / 2 = r by omega] at h1
      rw [show n + (2 * (r - n) + 1) / 2 = r by omega,
        show cycPrev n (2 * (r - n) + 1) = 2 * (r - n) by simp [cycPrev]] at h2
      exact ⟨fun hTr ↦ (hcyc_iff hk).mp (((ha hk).2.2 (h2.1 hTr).2).resolve_right (h1.1 hTr).1),
        fun hT0 ↦ (h1.2.2
            ((ha (cycPrev_lt hk)).1 ((hcyc_iff (cycPrev_lt hk)).mpr hT0)).2).resolve_right
          ((ha hk).1 ((hcyc_iff hk).mpr hT0)).1⟩
  exact if hT0 : gadgetT base O 0 ∈ Dg then Or.inl fun _ hr ↦ (hiff hr).mpr hT0
    else Or.inr fun _ hr h ↦ hT0 ((hiff hr).mp h)

/-- Core forcing lemma for a single variable gadget: if `D` covers each internal element
`base + t` (`t < 6 * O.length`) exactly once using triples from `varGadget base O`, then either
every clause copy `3 * j + c` (`j ∈ O`, `c < 3`) is covered once by `D ∩ varGadget base O` or none
of them is covered. -/
theorem varGadget_forcing {base : ℕ} {O : List ℕ} {D : Finset (List ℕ)}
    (hO_nd : O.Nodup) (hO_lt : ∀ j ∈ O, 3 * j + 2 < base)
    (hD : ∀ t < 6 * O.length,
      ((D.filter fun S ↦ S ∈ varGadget base O).filter (base + t ∈ ·)).card = 1) :
    (∀ j ∈ O, ∀ c < 3,
      ((D.filter fun S ↦ S ∈ varGadget base O).filter (3 * j + c ∈ ·)).card = 1) ∨
    (∀ j ∈ O, ∀ c < 3,
      ((D.filter fun S ↦ S ∈ varGadget base O).filter (3 * j + c ∈ ·)).card = 0) := by
  by_cases hO : O.length = 0
  · exact Or.inl fun j hj ↦ absurd hj (by simp [List.eq_nil_of_length_eq_zero hO])
  set Dg := D.filter fun S ↦ S ∈ varGadget base O
  have hsub : ∀ S ∈ Dg, S ∈ varGadget base O := fun S hS ↦ (Finset.mem_filter.mp hS).2
  have hlt_T {S : List ℕ} (hS : S ∈ Dg) {x : ℕ} (hx : x < base) (hxS : x ∈ S) :
      ∃ r < 3 * O.length, S = gadgetT base O r := by
    have hmem := hsub S hS
    simp only [varGadget, List.mem_append, gadgetTrue_eq_map_range, gadgetFalse, gadgetAux,
      List.mem_map, List.mem_range] at hmem
    rcases hmem with (⟨r, hr, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
    · exact ⟨r, hr, rfl⟩
    · exact absurd (cyclicTriple_mem_bounds hm (cycPrev_lt hm) hm hxS).1 (by omega)
    · exact absurd (cyclicTriple_mem_bounds hm (cycNext_lt hm) (cycNext_lt hm) hxS).1 (by omega)
  rcases varGadget_forcing_T_all_or_none hO_lt (by omega) hsub hD with hall | hnone
  · refine Or.inl fun j hj c hc ↦ Finset.card_eq_one.mpr
      ⟨gadgetT base O (3 * O.idxOf j + c), Finset.ext fun S ↦ ?_⟩
    have hidx : O.idxOf j < O.length := List.idxOf_lt_length_iff.mpr hj
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hSD, hxS⟩ ↦
        let ⟨r, hr, hSr⟩ := hlt_T hSD (Nat.lt_of_le_of_lt (by omega) (hO_lt j hj)) hxS
        hSr.trans (congrArg (gadgetT base O)
          ((mem_gadgetT_clause_iff hO_nd hO_lt hj hc hr).mp (hSr ▸ hxS))),
      fun h ↦ h ▸ ⟨hall _ (by omega),
        (mem_gadgetT_clause_iff hO_nd hO_lt hj hc (by omega)).mpr rfl⟩⟩
  · exact Or.inr fun j hj c hc ↦ Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr
      fun S hSD hxS ↦
        let ⟨r, hr, hSr⟩ := hlt_T hSD (Nat.lt_of_le_of_lt (by omega) (hO_lt j hj)) hxS
        hnone r hr (hSr ▸ hSD)

private def CyclicShape (b x y z : ℕ) :=
  x < z ∧ y < z ∧ b ≤ y ∧ (b ≤ x → (x - b) % 2 = 0 ∧ (y - b) % 2 = 1)

/-- The last coordinate is largest. The first two are distinguished by
the external address range, or by parity within the cycle. -/
private theorem shape {b : ℕ} {O t : List ℕ} (h : ∀ j ∈ O, 3 * j + 2 < b)
    (ht : t ∈ varGadget b O) : ∃ x y z, t = [x, y, z] ∧ CyclicShape b x y z := by
  simp only [varGadget, List.mem_append, gadgetTrue_eq_map_range, gadgetFalse, gadgetAux,
    List.mem_map, List.mem_range] at ht
  rcases ht with ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩)
  · have := gadgetT_head_lt h hm
    exact ⟨_, _, _, rfl, ⟨by omega, by omega, by omega, fun _ ↦ by omega⟩⟩
  · have := cycPrev_lt hm
    exact ⟨_, _, _, rfl, ⟨by omega, by omega, by omega, fun _ ↦ by omega⟩⟩
  · have := cycNext_lt hm
    exact ⟨_, _, _, rfl, ⟨by omega, by omega, by omega, fun _ ↦ by omega⟩⟩

/-- Two triples of one variable gadget agree if their underlying sets agree. -/
theorem varGadget_ext {b : ℕ} {O s t : List ℕ} (h : ∀ j ∈ O, 3 * j + 2 < b)
    (hs : s ∈ varGadget b O) (ht : t ∈ varGadget b O)
    (he : ∀ u, u ∈ s ↔ u ∈ t) : s = t := by
  obtain ⟨x, y, z, rfl, hx, hy, hby, hp₁⟩ := shape h hs
  obtain ⟨a, c, d, rfl, ha, hc, hbc, hp₂⟩ := shape h ht
  have h1 : z ∈ [a, c, d] := (he z).mp (by simp)
  have h2 : d ∈ [x, y, z] := (he d).mpr (by simp)
  have h3 : x ∈ [a, c, d] := (he x).mp (by simp)
  have h4 : y ∈ [a, c, d] := (he y).mp (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3 h4
  rcases h3 with rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl <;> try omega
  exact congrArg ([x, y, ·]) (by omega)

end ThreeExactCoverRegular

end Cslib.Complexity
