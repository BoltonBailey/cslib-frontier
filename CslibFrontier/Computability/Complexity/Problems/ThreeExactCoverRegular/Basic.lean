/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.ThreeExactCoverRegular.Gadgets
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sigma

/-!
# 3-Regular Exact Cover by 3-Sets (`3XC-3`)

Formalizes `ThreeExactCoverRegular` in the ordered-list occurrence model (a list `C` of `3`-element
lists with `C.Nodup`, where every element of `C.flatten` occurs in exactly `3` entries of `C`) and
proves `ThreeExactCoverRegular_npComplete` via a polynomial-time reduction from
`PositiveOneInExactThreeSATThree` that is linear in triple count (`C.length = 21 * φ.length`).

Because `C.Nodup` compares ordered lists rather than underlying sets, distinct permutations of the
same `3`-element set count as distinct entries of `C` (for example,
`[[0, 1, 2], [1, 2, 0], [2, 0, 1]] ∈ ThreeExactCoverRegular`). Every simple `3`-regular exact-cover
instance embeds into this model by fixing an ordering of each triple.

## Main definitions

- `Cslib.Complexity.ThreeExactCoverRegular`: `3`-regular exact cover by `3`-sets (ordered-list
  occurrence model).
- `Cslib.Complexity.ThreeExactCoverRegular.reduce3Reg`: polynomial-time reduction linear in triple
  count (`21 * φ.length` triples for nonempty syntactically valid inputs).

## Main results

- `Cslib.Complexity.ThreeExactCoverRegular_mem_NP`: membership in `NP` under `encNatSetList`.
- `Cslib.Complexity.ThreeExactCoverRegular.reduce3Reg_regular`: exact `3`-regularity and exact
  `21 * φ.length` triple count on nonempty syntactically valid inputs.
- `Cslib.Complexity.ThreeExactCoverRegular.reduce3Reg_always_regular`: exact `3`-regularity on all
  inputs.
- `Cslib.Complexity.ThreeExactCoverRegular.reduce3Reg_mem_iff`: correctness of the reduction.
- `Cslib.Complexity.ThreeExactCoverRegular_npComplete`: `NP`-completeness under `encNatSetList`.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- **3-regular Exact Cover by 3-sets** (`3XC-3`, ordered-list occurrence model): a list `C` of
distinct `3`-element lists (`C.Nodup`, each `S ∈ C` having `S.length = 3` and `S.Nodup`) such that
every element of `C.flatten` occurs in exactly `3` entries of `C`, admitting an exact cover
`D ⊆ C`. Because `C.Nodup` is list equality, distinct permutations of the same `3`-element set
count as distinct entries; simple `3`-regular exact cover further requires
`(C.map List.toFinset).Nodup`. -/
@[expose] def ThreeExactCoverRegular : Set (List (List ℕ)) :=
  {C | C.Nodup ∧ (∀ S ∈ C, S.length = 3 ∧ S.Nodup) ∧
    (∀ u ∈ C.flatten, C.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
    ∃ D : Finset (List ℕ), IsExactCover C D}

namespace ThreeExactCoverRegular

/-- A fixed `9`-element, `9`-set, `3`-regular YES-instance (`3 × 3` grid rows, columns, and
cyclic diagonals). -/
private def yesInstance : List (List ℕ) :=
  [[0, 1, 2], [3, 4, 5], [6, 7, 8],
   [0, 3, 6], [1, 4, 7], [2, 5, 8],
   [0, 4, 8], [1, 5, 6], [2, 3, 7]]

/-- A fixed `6`-element, `6`-set, `3`-regular NO-instance (no two sets are disjoint). -/
private def noInstance : List (List ℕ) :=
  [[0, 1, 3], [0, 1, 4], [0, 2, 5], [1, 2, 5], [2, 3, 4], [3, 4, 5]]

/-- Exact variable-gadget offset `base` for the `idx`-th distinct variable of `φ`:
`3 * φ.length + 6 * ∑_{r < idx} (occ φ v_r).length`. -/
private def varBase (φ : CNF ℕ) (idx : ℕ) : ℕ :=
  3 * φ.length +
    6 * ((φ.distinctVars.take idx).flatMap (ThreeExactCover.occ φ)).length

/-- Polynomial-time reduction from `PositiveOneInExactThreeSATThree` to `ThreeExactCoverRegular`,
linear in triple count (`21 * φ.length` triples for nonempty valid inputs). -/
def reduce3Reg (φ : CNF ℕ) : List (List ℕ) :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    if φ.isEmpty then yesInstance
    else φ.distinctVars.zipIdx.flatMap fun p ↦
      varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)
  else noInstance

/-! ### Polynomial-time computability of `reduce3Reg` -/

attribute [local fun_prop] ThreeExactCover.computableInPolyTime_occ
  ThreeExactCover.computableInPolyTime_isTriple computableInPolyTime_varGadget

private theorem computableInPolyTime_varBase :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ varBase p.1 p.2)
      (encProd encCNF encUnary) encUnary := by
  have hflat := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : CNF ℕ × ℕ) v ↦ ThreeExactCover.occ p.1 v)
    (by polytime : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.1.distinctVars.take p.2)
      (encProd encCNF encUnary) (encList encNat))
    (by polytime)
  polytime [varBase, encCNF]

/-- The triple-count-linear reduction `reduce3Reg` is computable in polynomial time. -/
theorem computableInPolyTime_reduce3Reg :
    ComputableInPolyTime reduce3Reg encCNF encNatSetList := by
  have hbase : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) ↦ varBase p.1 p.2.2)
      (encProd encCNF (encProd encNat encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_varBase.comp (g := fun p : CNF ℕ × (ℕ × ℕ) ↦ (p.1, p.2.2))
        (by polytime))
  have hflat : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.zipIdx.flatMap fun p ↦
      varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)) encCNF encNatSetList :=
    ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.zipIdx encNat).comp SAT.computableInPolyTime_distinctVars)
      (by polytime)
  have hsyn := PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck
  polytime [reduce3Reg, encCNF]

/-! ### Verifier check for `NP` membership -/

private def check3Reg (x : List (List ℕ) × List (List ℕ)) : Bool :=
  (x.1.all fun S ↦ decide (x.1.count S == 1)) &&
    x.1.all ThreeExactCover.isTriple &&
    (x.1.flatten.all fun u ↦ decide (x.1.countP (fun S ↦ decide (u ∈ S)) == 3)) &&
    (x.1.flatten.all fun u ↦ decide ((x.2.filter fun S ↦ decide (u ∈ S)).length == 1))

private lemma check3Reg_iff (C l : List (List ℕ)) (hl : l.Nodup) :
    check3Reg (C, l) = true ↔
      C.Nodup ∧ (∀ S ∈ C, S.length = 3 ∧ S.Nodup) ∧
      (∀ u ∈ C.flatten, C.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
      ∀ u ∈ C.flatten, (l.toFinset.filter (u ∈ ·)).card = 1 := by
  simp only [check3Reg, Bool.and_eq_true, List.all_eq_true, ThreeExactCover.isTriple_iff,
    decide_eq_true_eq, beq_iff_eq, and_assoc]
  have hnd : (∀ S ∈ C, C.count S = 1) ↔ C.Nodup :=
    ⟨fun h ↦ List.nodup_iff_count_le_one.mpr fun S ↦
        if hS : S ∈ C then (h S hS).le else by simp [List.count_eq_zero.mpr hS],
      fun h S hS ↦ List.count_eq_one_of_mem h hS⟩
  refine and_congr hnd (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun u _ ↦ ?_)))
  simp [← List.toFinset_card_of_nodup (hl.filter fun S ↦ decide (u ∈ S)), List.toFinset_filter]

private theorem computableInPolyTime_check3Reg :
    ComputableInPolyTime check3Reg (encProd encNatSetList encNatSetList) encBool := by
  unfold check3Reg
  fun_prop

/-! ### Exact-cover properties of fixed boundary instances -/

private theorem yesInstance_mem : yesInstance ∈ ThreeExactCoverRegular :=
  ⟨by decide, by decide, by decide,
    {([0, 1, 2] : List ℕ), [3, 4, 5], [6, 7, 8]}, by decide, by decide⟩

private theorem noInstance_notMem : noInstance ∉ ThreeExactCoverRegular := by
  rintro ⟨-, -, -, D, hDC, hD⟩
  have hpow : ∀ E ∈ noInstance.toFinset.powerset,
      ¬ ∀ u ∈ noInstance.flatten, (E.filter (u ∈ ·)).card = 1 := by decide
  exact hpow D (Finset.mem_powerset.mpr fun S hS ↦ List.mem_toFinset.mpr (hDC S hS)) hD

private theorem noInstance_regular :
    noInstance.Nodup ∧ (∀ S ∈ noInstance, S.length = 3 ∧ S.Nodup) ∧
    (∀ u ∈ noInstance.flatten, noInstance.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
    (∀ u, u ∈ noInstance.flatten ↔ u < 6) ∧ noInstance.length = 6 :=
  ⟨by decide, by decide, by decide, fun u ↦ by
    rw [← List.mem_toFinset, show noInstance.flatten.toFinset = Finset.range 6 by decide,
      Finset.mem_range], by decide⟩

private theorem yesInstance_regular :
    yesInstance.Nodup ∧ (∀ S ∈ yesInstance, S.length = 3 ∧ S.Nodup) ∧
    (∀ u ∈ yesInstance.flatten, yesInstance.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
    (∀ u, u ∈ yesInstance.flatten ↔ u < 9) ∧ yesInstance.length = 9 :=
  ⟨by decide, by decide, by decide, fun u ↦ by
    rw [← List.mem_toFinset, show yesInstance.flatten.toFinset = Finset.range 9 by decide,
      Finset.mem_range], by decide⟩

/-! ### Shared structural lemmas for `varBase`, `zipIdx`, and variable gadgets -/

private theorem length_occ_eq_count_vars {φ : CNF ℕ}
    (hnd : ∀ c ∈ φ, (c.map Prod.fst).Nodup) (v : ℕ) :
    (ThreeExactCover.occ φ v).length = φ.vars.count v := by
  rw [ThreeExactCover.occ, List.length_filter_range_getD φ [] (fun c ↦ decide (v ∈ c.map Prod.fst)),
    List.length_filter_eq_sum, CNF.vars, List.map_flatten, List.count_flatten, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun c hc ↦ ?_)
  by_cases hv : v ∈ c.map Prod.fst
  · simp [hv, List.count_eq_one_of_mem (hnd c hc) hv]
  · simp [hv, List.count_eq_zero.mpr hv]

private theorem sum_length_occ_eq (φ : CNF ℕ)
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) :
    (φ.distinctVars.flatMap (ThreeExactCover.occ φ)).length = 3 * φ.length := by
  have hsyn := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  rw [List.length_flatMap,
    List.map_congr_left fun v _ ↦ length_occ_eq_count_vars (fun c hc ↦ (hsyn.1 c hc).2) v,
    ← List.sum_toFinset _ (CNF.nodup_distinctVars φ), CNF.distinctVars_toFinset,
    List.sum_toFinset_count_eq_length, CNF.vars, List.length_map, List.length_flatten,
    List.map_congr_left fun c hc ↦ (hsyn.1 c hc).1]
  simp [List.map_const', Nat.mul_comm]

private theorem varBase_succ {φ : CNF ℕ} {idx : ℕ} (hidx : idx < φ.distinctVars.length) :
    varBase φ (idx + 1) =
      varBase φ idx + 6 * (ThreeExactCover.occ φ φ.distinctVars[idx]).length := by
  simp only [varBase, List.take_succ_eq_append_getElem hidx, List.flatMap_append,
    List.flatMap_singleton, List.length_append]
  omega

private theorem varBase_mono {φ : CNF ℕ} {i j : ℕ} (hij : i ≤ j) : varBase φ i ≤ varBase φ j := by
  have h := ((List.take_prefix i (φ.distinctVars.take j)).flatMap (ThreeExactCover.occ φ)).length_le
  simp only [varBase, List.take_take, Nat.min_eq_left hij] at h ⊢
  omega

private theorem varBase_eq_total {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) :
    varBase φ φ.distinctVars.length = 21 * φ.length := by
  simp only [varBase, List.take_length, sum_length_occ_eq φ hs]
  omega

private lemma mem_zipIdx_distinctVars {φ : CNF ℕ} {p : ℕ × ℕ}
    (hp : p ∈ φ.distinctVars.zipIdx) :
    p.2 < φ.distinctVars.length ∧ φ.distinctVars[p.2]? = some p.1 ∧ p.1 ∈ φ.distinctVars := by
  rw [List.mem_zipIdx_iff_getElem?] at hp
  exact ⟨(List.getElem?_eq_some_iff.mp hp).choose, hp, List.mem_of_getElem? hp⟩

private lemma snd_ne_of_ne_mem_zipIdx {α : Type*} {l : List α} {p q : α × ℕ}
    (hp : p ∈ l.zipIdx) (hq : q ∈ l.zipIdx) (hne : p ≠ q) : p.2 ≠ q.2 := fun heq ↦
  hne (Prod.ext (Option.some.inj
    ((heq ▸ List.mem_zipIdx_iff_getElem?.mp hp).symm.trans (List.mem_zipIdx_iff_getElem?.mp hq)))
    heq)

private lemma occ_gadget_hyps {φ : CNF ℕ} {p : ℕ × ℕ} (hp : p ∈ φ.distinctVars.zipIdx) :
    (ThreeExactCover.occ φ p.1).Nodup ∧
    (∀ j ∈ ThreeExactCover.occ φ p.1, 3 * j + 2 < varBase φ p.2) ∧
    varBase φ (p.2 + 1) = varBase φ p.2 + 6 * (ThreeExactCover.occ φ p.1).length := by
  rcases mem_zipIdx_distinctVars hp with ⟨hlt, hget, _⟩
  refine ⟨ThreeExactCover.nodup_occ φ p.1, fun j hj ↦ by
      have := (ThreeExactCover.mem_occ.mp hj).1
      simp only [varBase]
      omega,
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget) ▸ varBase_succ hlt⟩

private lemma exists_varBase_interval {φ : CNF ℕ} {n u : ℕ}
    (hlo : varBase φ 0 ≤ u) (hhi : u < varBase φ n) :
    ∃ idx < n, varBase φ idx ≤ u ∧ u < varBase φ (idx + 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    if h : varBase φ k ≤ u then exact ⟨k, Nat.lt_succ_self k, h, hhi⟩
    else exact (ih (by omega)).imp fun _ ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩

private lemma mem_varGadget_bounds {φ : CNF ℕ} {p : ℕ × ℕ}
    (hp : p ∈ φ.distinctVars.zipIdx) {S : List ℕ}
    (hS : S ∈ varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)) {z : ℕ} (hz : z ∈ S) :
    z < 3 * φ.length ∨ (varBase φ p.2 ≤ z ∧ z < varBase φ (p.2 + 1)) := by
  obtain ⟨_, _, hsucc⟩ := occ_gadget_hyps hp
  rcases mem_flatten_varGadget (List.mem_flatten.mpr ⟨S, hS, hz⟩) with ⟨j, hj, c, hc, rfl⟩ | h
  · exact Or.inl (by have := (ThreeExactCover.mem_occ.mp hj).1; omega)
  · exact Or.inr ⟨h.1, hsucc ▸ h.2⟩

private lemma disjoint_varGadget {φ : CNF ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ φ.distinctVars.zipIdx) (hq : q ∈ φ.distinctVars.zipIdx) (hpq : p ≠ q)
    {S : List ℕ} (hSp : S ∈ varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)) :
    S ∉ varGadget (varBase φ q.2) (ThreeExactCover.occ φ q.1) := fun hSq ↦ by
  rcases List.length_eq_three.mp (isTriple_of_mem_varGadget (occ_gadget_hyps hp).2.1 hSp).1 with
    ⟨x0, x1, x2, rfl⟩
  have hge_x1 : 3 * φ.length ≤ x1 :=
    (show 3 * φ.length ≤ varBase φ p.2 by simp [varBase]).trans (second_ge_of_mem_varGadget hSp)
  have hp_int := (mem_varGadget_bounds hp hSp (z := x1) (by simp)).resolve_left (by omega)
  have hq_int := (mem_varGadget_bounds hq hSq (z := x1) (by simp)).resolve_left (by omega)
  rcases Nat.lt_or_gt_of_ne (snd_ne_of_ne_mem_zipIdx hp hq hpq) with hlt | hgt
  exacts [absurd hp_int.2 (not_lt.mpr
      ((varBase_mono (show p.2 + 1 ≤ q.2 by omega)).trans hq_int.1)),
    absurd hq_int.2 (not_lt.mpr ((varBase_mono (show q.2 + 1 ≤ p.2 by omega)).trans hp_int.1))]

private lemma countP_varGadget_other_eq_zero {φ : CNF ℕ} {p q : ℕ × ℕ} {u : ℕ}
    (hp : p ∈ φ.distinctVars.zipIdx) (hq : q ∈ φ.distinctVars.zipIdx) (hne : q ≠ p)
    (hlo : varBase φ p.2 ≤ u) (hhi : u < varBase φ (p.2 + 1)) :
    (varGadget (varBase φ q.2) (ThreeExactCover.occ φ q.1)).countP
      (fun S ↦ decide (u ∈ S)) = 0 := by
  obtain ⟨_, hlt_q, hsucc_q⟩ := occ_gadget_hyps hq
  rcases Nat.lt_or_gt_of_ne (snd_ne_of_ne_mem_zipIdx hq hp hne) with hlt | hgt
  · exact countP_varGadget_ge hlt_q
      (hsucc_q ▸ (varBase_mono (show q.2 + 1 ≤ p.2 by omega)).trans hlo)
  · refine countP_varGadget_lt (hhi.trans_le (varBase_mono (show p.2 + 1 ≤ q.2 by omega)))
      fun j hj _ _ ↦ by
        have := (ThreeExactCover.mem_occ.mp hj).1
        have : 3 * φ.length ≤ varBase φ p.2 := by simp [varBase]
        omega

private lemma countP_flatMap_zipIdx_internal {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (F : ℕ × ℕ → List (List ℕ))
    (hsub : ∀ p ∈ φ.distinctVars.zipIdx, ∀ S ∈ F p,
      S ∈ varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1))
    {k u : ℕ} (hlo3 : 3 * φ.length ≤ u) (hhi21 : u < 21 * φ.length)
    (hval : ∀ p ∈ φ.distinctVars.zipIdx, ∀ t < 6 * (ThreeExactCover.occ φ p.1).length,
      (F p).countP (fun S ↦ decide (varBase φ p.2 + t ∈ S)) = k) :
    (φ.distinctVars.zipIdx.flatMap F).countP (fun S ↦ decide (u ∈ S)) = k := by
  classical
  obtain ⟨idx, hidx, hlo, hhi⟩ := exists_varBase_interval (φ := φ) (n := φ.distinctVars.length)
    (by simp [varBase]; omega) (by rw [varBase_eq_total hs]; omega)
  have hp_L : (φ.distinctVars[idx], idx) ∈ φ.distinctVars.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hidx])
  rw [List.countP_flatMap, Function.comp_def,
    ← List.sum_toFinset _ (List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd _)),
    Finset.sum_eq_single (φ.distinctVars[idx], idx)]
  · obtain ⟨_, _, hsucc⟩ := occ_gadget_hyps hp_L
    simpa [Nat.add_sub_cancel' hlo] using hval _ hp_L (u - varBase φ idx) (by
      dsimp only at hsucc ⊢
      omega)
  · exact fun q hq hne ↦ List.countP_eq_zero.mpr fun S hS ↦
      List.countP_eq_zero.mp
        (countP_varGadget_other_eq_zero hp_L (List.mem_toFinset.mp hq) hne hlo hhi)
        S (hsub q (List.mem_toFinset.mp hq) S hS)
  · exact fun hnot ↦ absurd (List.mem_toFinset.mpr hp_L) hnot

private lemma countP_flatMap_zipIdx_clause {φ : CNF ℕ} {j u : ℕ} (hj : j < φ.length)
    (hcl : (φ[j].map Prod.fst).Nodup) (P : ℕ → Bool) (F : ℕ × ℕ → List (List ℕ))
    (hF : ∀ p ∈ φ.distinctVars.zipIdx,
      (F p).countP (fun S ↦ decide (u ∈ S)) =
        if decide (j ∈ ThreeExactCover.occ φ p.1) && P p.1 then 1 else 0) :
    (φ.distinctVars.zipIdx.flatMap F).countP (fun S ↦ decide (u ∈ S)) =
      (φ[j].map Prod.fst).countP P := by
  rw [List.countP_flatMap, Function.comp_def, List.map_congr_left hF,
    show (fun p : ℕ × ℕ ↦ if decide (j ∈ ThreeExactCover.occ φ p.1) && P p.1 then 1 else 0) =
      (fun v ↦ if decide (j ∈ ThreeExactCover.occ φ v) && P v then 1 else 0) ∘ Prod.fst from rfl,
    ← List.map_map, List.zipIdx_map_fst 0, ← List.length_filter_eq_sum,
    List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((CNF.nodup_distinctVars φ).filter _),
    ← List.toFinset_card_of_nodup (hcl.filter P)]
  refine congrArg Finset.card (Finset.ext fun v ↦ ?_)
  simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    CNF.mem_distinctVars, ThreeExactCover.mem_occ, hj, true_and, List.getD_eq_getElem _ _ hj]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
    let ⟨l, hl, hlv⟩ := List.mem_map.mp h1
    ⟨CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, l.2, by rwa [← hlv]⟩, h1, h2⟩⟩

/-! ### Structural invariants & exact-cover equivalence for `reduce3Reg` -/

/-- Structural regularity of `reduce3Reg φ` for every syntactically valid nonempty formula `φ`:
`C.Nodup`, `3`-uniform, `3`-regular, contiguous universe `0, …, 21 * φ.length - 1`, and
`C.length = 21 * φ.length`. -/
theorem reduce3Reg_regular {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) (hne : φ.isEmpty = false) :
    let C := reduce3Reg φ
    C.Nodup ∧ (∀ S ∈ C, S.length = 3 ∧ S.Nodup) ∧
    (∀ u ∈ C.flatten, C.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
    (∀ u, u ∈ C.flatten ↔ u < 21 * φ.length) ∧ C.length = 21 * φ.length := by
  have hsyn := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  rw [show reduce3Reg φ = φ.distinctVars.zipIdx.flatMap fun p ↦
      varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1) by simp [reduce3Reg, hs, hne]]
  set L := φ.distinctVars.zipIdx
  let Gf := fun p : ℕ × ℕ ↦ varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)
  have h3reg_lt : ∀ u < 21 * φ.length, (L.flatMap Gf).countP (fun S ↦ decide (u ∈ S)) = 3 := by
    intro u hlt21
    by_cases hlt3 : u < 3 * φ.length
    · have hj : u / 3 < φ.length := by omega
      have hcl := hsyn.1 φ[u / 3] (List.getElem_mem hj)
      refine (countP_flatMap_zipIdx_clause hj hcl.2 (fun _ ↦ true) Gf fun p hp ↦ ?_).trans
        (by simp [hcl.1])
      obtain ⟨hnd, hlt_b, _⟩ := occ_gadget_hyps hp
      simp only [Bool.and_true, decide_eq_true_eq]
      split_ifs with hocc
      · simpa [show 3 * (u / 3) + u % 3 = u by omega] using
          countP_varGadget_clause hnd hlt_b hocc (c := u % 3) (by omega)
      · exact countP_varGadget_lt (by simp [varBase]; omega) fun j hj' c hc heq ↦
          hocc ((show j = u / 3 by omega) ▸ hj')
    · exact countP_flatMap_zipIdx_internal hs Gf (fun _ _ _ h ↦ h) (by omega) hlt21
        fun p hp _ ht ↦ countP_varGadget_internal (occ_gadget_hyps hp).2.1 ht
  have hmem_flat : ∀ u, u ∈ (L.flatMap Gf).flatten ↔ u < 21 * φ.length := fun u ↦
    ⟨fun hu ↦
      let ⟨S, hS, huS⟩ := List.mem_flatten.mp hu
      let ⟨p, hp, hSp⟩ := List.mem_flatMap.mp hS
      (mem_varGadget_bounds hp hSp huS).elim (by omega) fun h ↦
        h.2.trans_le ((varBase_mono (show p.2 + 1 ≤ φ.distinctVars.length from
          (mem_zipIdx_distinctVars hp).1)).trans_eq (varBase_eq_total hs)),
    fun hu ↦
      let ⟨S, hS, huS⟩ := List.countP_pos_iff.mp ((h3reg_lt u hu).symm ▸ by decide)
      List.mem_flatten.mpr ⟨S, hS, of_decide_eq_true huS⟩⟩
  refine ⟨List.nodup_flatMap.mpr ⟨fun p hp ↦ nodup_varGadget (occ_gadget_hyps hp).2.1,
      (List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd _)).imp_of_mem
        fun hp hq hpq S hSp ↦ disjoint_varGadget hp hq hpq hSp⟩,
    fun S hS ↦
      let ⟨p, hp, hSp⟩ := List.mem_flatMap.mp hS
      isTriple_of_mem_varGadget (occ_gadget_hyps hp).2.1 hSp,
    fun u hu ↦ h3reg_lt u ((hmem_flat u).mp hu), hmem_flat, ?_⟩
  rw [List.length_flatMap, List.map_congr_left fun p _ ↦ length_varGadget _ _,
    show (fun p : ℕ × ℕ ↦ 7 * (ThreeExactCover.occ φ p.1).length) =
      (fun v ↦ 7 * (ThreeExactCover.occ φ v).length) ∘ Prod.fst from rfl,
    ← List.map_map, List.zipIdx_map_fst 0, List.sum_map_mul_left, ← List.length_flatMap,
    sum_length_occ_eq φ hs]
  omega

/-- Forward soundness: if `reduce3Reg φ ∈ ThreeExactCoverRegular` for syntactically valid `φ`,
then `φ.OneSatisfiable`. -/
private theorem oneSatisfiable_of_mem {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (h : reduce3Reg φ ∈ ThreeExactCoverRegular) : φ.OneSatisfiable := by
  by_cases hne : φ.isEmpty = true
  · exact ⟨fun _ ↦ false, by simp [List.isEmpty_iff.mp hne, CNF.evalOne]⟩
  have hne' : φ.isEmpty = false := Bool.eq_false_iff.mpr hne
  have hsyn := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  have hC : reduce3Reg φ = φ.distinctVars.zipIdx.flatMap fun p ↦
      varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1) := by simp [reduce3Reg, hs, hne']
  rcases h with ⟨_, _, _, D, hDC, hD⟩
  obtain ⟨_, _, _, hflat, _⟩ := reduce3Reg_regular hs hne'
  rw [hC] at hDC hD hflat
  set L := φ.distinctVars.zipIdx
  let Gf := fun p : ℕ × ℕ ↦ varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)
  let τ : ℕ → Bool := fun v ↦
    decide (∃ p ∈ L, p.1 = v ∧ ∃ j ∈ ThreeExactCover.occ φ v, ∃ S ∈ D, S ∈ Gf p ∧ 3 * j ∈ S)
  refine ⟨τ, List.all_eq_true.mpr fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [Clause.evalOne, beq_iff_eq,
    OneSAT.countP_eval_eq ((OneSAT.positiveCheck_iff φ).mp hsyn.2.1 _ hc)]
  obtain ⟨S₀, hS₀⟩ := Finset.card_eq_one.mp (hD (3 * j) ((hflat _).mpr (by omega)))
  obtain ⟨hS₀D, hS₀j⟩ := Finset.mem_filter.mp (hS₀ ▸ Finset.mem_singleton_self S₀)
  obtain ⟨p₀, hp₀, hS₀p⟩ := List.mem_flatMap.mp (hDC S₀ hS₀D)
  have hj₀ : j ∈ ThreeExactCover.occ φ p₀.1 := by_contra fun hnot ↦
    absurd (decide_eq_true hS₀j) <| List.countP_eq_zero.mp
      (countP_varGadget_lt (u := 3 * j) (by simp [varBase]; omega)
        fun j' hj' c hc heq ↦ hnot ((show j' = j by omega) ▸ hj')) S₀ hS₀p
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((hsyn.1 φ[j] (List.getElem_mem hj)).2.filter _)]
  refine Finset.card_eq_one.mpr ⟨p₀.1, Finset.ext fun v ↦ ?_⟩
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hv_cl, hτv⟩ ↦ ?_, fun h ↦ h ▸
    ⟨by simpa [ThreeExactCover.mem_occ, hj, List.getD_eq_getElem _ _ hj] using hj₀,
      decide_eq_true ⟨p₀, hp₀, rfl, j, hj₀, S₀, hS₀D, hS₀p, hS₀j⟩⟩⟩
  obtain ⟨p, hp, rfl, j', hj', S', hS'D, hS'p, hS'j'⟩ := of_decide_eq_true hτv
  obtain ⟨hnd, hlt_b, hsucc⟩ := occ_gadget_hyps hp
  have hforce := varGadget_forcing hnd hlt_b fun t ht ↦ by
    have hle := (varBase_mono (φ := φ)
      (show p.2 + 1 ≤ φ.distinctVars.length from (mem_zipIdx_distinctVars hp).1)).trans_eq
      (varBase_eq_total hs)
    refine (congrArg Finset.card (Finset.ext fun S ↦ ?_)).trans
      (hD (varBase φ p.2 + t) ((hflat _).mpr (by omega)))
    simp only [Finset.mem_filter, and_assoc]
    refine ⟨fun ⟨hSD, _, huS⟩ ↦ ⟨hSD, huS⟩, fun ⟨hSD, huS⟩ ↦ ⟨hSD, ?_, huS⟩⟩
    obtain ⟨q, hq, hSq⟩ := List.mem_flatMap.mp (hDC S hSD)
    exact by_contra fun hne_p ↦ absurd (decide_eq_true huS) <| List.countP_eq_zero.mp
      (countP_varGadget_other_eq_zero hp hq (fun h ↦ hne_p (h ▸ hSq)) (by omega) (by omega)) S hSq
  rcases hforce with hT | hF
  · obtain ⟨S, hS⟩ := Finset.card_eq_one.mp
      (hT j (ThreeExactCover.mem_occ.mpr ⟨hj, by rwa [List.getD_eq_getElem _ _ hj]⟩) 0 (by omega))
    obtain ⟨hSm1, hSm2⟩ := Finset.mem_filter.mp (hS ▸ Finset.mem_singleton_self S)
    obtain ⟨hSD, hSp⟩ := Finset.mem_filter.mp hSm1
    exact by_contra fun hne_v ↦ disjoint_varGadget hp hp₀ (fun h ↦ hne_v (congrArg Prod.fst h))
      hSp (Finset.mem_singleton.mp (hS₀ ▸ Finset.mem_filter.mpr ⟨hSD, by simpa using hSm2⟩) ▸ hS₀p)
  · exact False.elim <| Finset.eq_empty_iff_forall_notMem.mp
      (Finset.card_eq_zero.mp (hF j' hj' 0 (by omega))) S'
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS'D, hS'p⟩, by simpa using hS'j'⟩)

/-- Reverse soundness: if `φ` is syntactically valid and `φ.OneSatisfiable`, then
`reduce3Reg φ ∈ ThreeExactCoverRegular`. -/
private theorem mem_of_oneSatisfiable {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (h : φ.OneSatisfiable) : reduce3Reg φ ∈ ThreeExactCoverRegular := by
  by_cases hne : φ.isEmpty = true
  · simpa [reduce3Reg, hs, hne] using yesInstance_mem
  have hne' : φ.isEmpty = false := Bool.eq_false_iff.mpr hne
  have hsyn := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  obtain ⟨hndC, h3uC, h3rC, hflatC, _⟩ := reduce3Reg_regular hs hne'
  have hC : reduce3Reg φ = φ.distinctVars.zipIdx.flatMap fun p ↦
      varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1) := by simp [reduce3Reg, hs, hne']
  rcases h with ⟨τ, hτ⟩
  set L := φ.distinctVars.zipIdx
  let Df := fun p : ℕ × ℕ ↦
    if τ p.1 then gadgetTrue (varBase φ p.2) (ThreeExactCover.occ φ p.1)
    else gadgetFalse (varBase φ p.2) (ThreeExactCover.occ φ p.1)
  let DList := L.flatMap Df
  have hDf_sub : ∀ p ∈ L, ∀ S ∈ Df p,
      S ∈ varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1) := fun p _ S hSp ↦ by
    dsimp only [Df] at hSp
    split_ifs at hSp
    exacts [gadgetTrue_subset hSp, gadgetFalse_subset hSp]
  have hD_nd : DList.Nodup := List.nodup_flatMap.mpr
    ⟨fun p _ ↦ by
        dsimp only [Df]
        split_ifs
        exacts [nodup_gadgetTrue _ _, nodup_gadgetFalse _ _],
      (List.nodup_flatMap.mp (hC ▸ hndC)).2.imp_of_mem fun hp hq hdisj S hSp hSq ↦
        hdisj (hDf_sub _ hp S hSp) (hDf_sub _ hq S hSq)⟩
  refine ⟨hndC, h3uC, h3rC, DList.toFinset,
    fun S hS ↦
      let ⟨p, hp, hSp⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hS)
      hC.symm ▸ List.mem_flatMap.mpr ⟨p, hp, hDf_sub p hp S hSp⟩,
    fun u hu ↦ ?_⟩
  rw [show DList.toFinset.filter (u ∈ ·) = (DList.filter fun S ↦ decide (u ∈ S)).toFinset by
      simp [List.toFinset_filter],
    List.toFinset_card_of_nodup (hD_nd.filter _), ← List.countP_eq_length_filter]
  by_cases hlt3 : u < 3 * φ.length
  · have hj : u / 3 < φ.length := by omega
    refine (countP_flatMap_zipIdx_clause hj (hsyn.1 φ[u / 3] (List.getElem_mem hj)).2 τ Df
        fun p hp ↦ ?_).trans ?_
    · obtain ⟨hnd, hlt_b, _⟩ := occ_gadget_hyps hp
      dsimp only [Df]
      by_cases hτp : τ p.1 = true
      · simp only [hτp, ↓reduceIte, Bool.and_true, decide_eq_true_eq]
        split_ifs with hcond
        · simpa [show 3 * (u / 3) + u % 3 = u by omega] using
            countP_gadgetTrue_clause hnd hlt_b hcond (c := u % 3) (by omega)
        · exact countP_gadgetTrue_lt (by simp [varBase]; omega) fun j hj' c hc heq ↦
            hcond ((show j = u / 3 by omega) ▸ hj')
      · simp only [Bool.eq_false_iff.mpr hτp, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        exact countP_gadgetFalse_lt (by simp [varBase]; omega)
    · rw [← OneSAT.countP_eval_eq
        ((OneSAT.positiveCheck_iff φ).mp hsyn.2.1 _ (List.getElem_mem hj))]
      simpa [Clause.evalOne] using List.all_eq_true.mp hτ _ (List.getElem_mem hj)
  · refine countP_flatMap_zipIdx_internal hs Df hDf_sub (by omega) ((hflatC u).mp hu)
      fun p hp t ht ↦ ?_
    dsimp only [Df]
    split_ifs
    exacts [countP_gadgetTrue_internal (occ_gadget_hyps hp).2.1 ht, countP_gadgetFalse_internal ht]

/-- Exact correctness of `reduce3Reg`: `reduce3Reg φ ∈ ThreeExactCoverRegular ↔
φ ∈ PositiveOneInExactThreeSATThree`. -/
theorem reduce3Reg_mem_iff (φ : CNF ℕ) :
    reduce3Reg φ ∈ ThreeExactCoverRegular ↔ φ ∈ PositiveOneInExactThreeSATThree := by
  rw [PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck]
  by_cases hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · exact ⟨fun h ↦ ⟨hs, oneSatisfiable_of_mem hs h⟩, fun h ↦ mem_of_oneSatisfiable hs h.2⟩
  · simpa [reduce3Reg, hs] using noInstance_notMem

/-- Structural regularity for ALL outputs of `reduce3Reg φ`: `3`-uniform, `3`-regular, contiguous
universe `[0, n')`, `m' = n'`, and `3 ∣ n'` with `n' ≥ 6`. -/
theorem reduce3Reg_always_regular (φ : CNF ℕ) :
    let C := reduce3Reg φ
    C.Nodup ∧ (∀ S ∈ C, S.length = 3 ∧ S.Nodup) ∧
    (∀ u ∈ C.flatten, C.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
    (∀ u, u ∈ C.flatten ↔ u < C.length) ∧ 3 ∣ C.length ∧ 6 ≤ C.length := by
  unfold reduce3Reg
  split_ifs with hs hne
  · obtain ⟨h1, h2, h3, h4, h5⟩ := yesInstance_regular
    exact ⟨h1, h2, h3, fun u ↦ h5 ▸ h4 u, by omega, by omega⟩
  · have hne' := Bool.eq_false_iff.mpr hne
    obtain ⟨h1, h2, h3, h4, h5⟩ := reduce3Reg_regular hs hne'
    simp only [reduce3Reg, hs, hne', ↓reduceIte, Bool.false_eq_true] at h1 h2 h3 h4 h5
    have hpos := List.length_pos_iff_ne_nil.mpr (by simpa [List.isEmpty_iff] using hne)
    exact ⟨h1, h2, h3, fun u ↦ h5 ▸ h4 u, ⟨7 * φ.length, by omega⟩, by omega⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := noInstance_regular
    exact ⟨h1, h2, h3, fun u ↦ h5 ▸ h4 u, by omega, by omega⟩

end ThreeExactCoverRegular

open ThreeExactCoverRegular in
/-- `ThreeExactCoverRegular` belongs to `NP`. -/
theorem ThreeExactCoverRegular_mem_NP : ThreeExactCoverRegular ∈ NP encNatSetList := by
  convert mem_NP_of_subsetWitness (enc := encNatSetList) (encγ := encList encNat)
    (vs := fun C ↦ C) (check := check3Reg)
    (P := fun C D ↦ C.Nodup ∧ (∀ S ∈ C, S.length = 3 ∧ S.Nodup) ∧
      (∀ u ∈ C.flatten, C.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
      ∀ u ∈ C.flatten, (D.filter (u ∈ ·)).card = 1)
    (by fun_prop) computableInPolyTime_check3Reg (fun C l hl _ ↦ check3Reg_iff C l hl) using 1
  ext C
  simp only [ThreeExactCoverRegular, IsExactCover, Set.mem_ofPred_eq]
  tauto

/-- `PositiveOneInExactThreeSATThree` reduces in polynomial time to `ThreeExactCoverRegular`. -/
theorem polyTimeReducible_PositiveOneInExactThreeSATThree_ThreeExactCoverRegular :
    PolyTimeReducible encCNF encNatSetList
      PositiveOneInExactThreeSATThree ThreeExactCoverRegular :=
  ⟨ThreeExactCoverRegular.reduce3Reg, ThreeExactCoverRegular.computableInPolyTime_reduce3Reg,
    fun φ ↦ (ThreeExactCoverRegular.reduce3Reg_mem_iff φ).symm⟩

/-- `ThreeExactCoverRegular` is `NP`-hard. -/
theorem ThreeExactCoverRegular_npHard : NPHard encNatSetList ThreeExactCoverRegular :=
  PositiveOneInExactThreeSATThree_npHard.trans
    polyTimeReducible_PositiveOneInExactThreeSATThree_ThreeExactCoverRegular

/-- **3-regular Exact Cover by 3-sets (`3XC-3`) is `NP`-complete.** -/
theorem ThreeExactCoverRegular_npComplete : NPComplete encNatSetList ThreeExactCoverRegular :=
  ⟨ThreeExactCoverRegular_mem_NP, ThreeExactCoverRegular_npHard⟩

end Cslib.Complexity
