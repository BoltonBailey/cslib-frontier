/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceEntry
public import CslibFrontier.Foundations.BooleanAnalysis.SparseIncidence
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius.Fibers
import CslibFrontier.Foundations.Data.List.NodupFlatMap
import CslibFrontier.Computability.PolyTime.GaloisRingSeries
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Values of the incidence network entries

Lemma D.2 of [OpenAI2026ETH] (p. 56) evaluates each test's subset sum and multiplies the
answers for its row. The executable `rowSum` instead streams signed parity-factor products
over subsets of all selected incidences in the row. These two computations agree in
the truncated ring. The row entry masks invalid ranks, so its column may evaluate any
rank and the whole term still has the required value.

* `val_incEntry_rowVertex` evaluates the actual row descriptor of a canonical sparse system.
  On valid indices its value is the product of the incidence coefficients
  `Cslib.BitString.parityCoeff` on the variable sets selected for each test. An invalid index
  gives zero. The local positions of the tests and the residue classes of the variables
  distinguish all pairs, so every subset in the row transform is counted exactly once.
* `val_incEntry_colVertex` gives the product of one or two over the column's variable group,
  with two for a variable selected by no incidence in its column.

These are the vertex factors in the graph contraction. Connecting both ends of the block
indices and summing over the edge assignments is tracked in #1538.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.Complexity GaloisRingArith Cslib.BitString Polynomial Finset Cslib.ForMathlib.Finset

/-- The executable coefficient list represents the image of the integer parity-factor
polynomial in the truncated ring, including at precision or truncation order zero. -/
theorem val_factorCoeffs (P ℓ x : ℕ) :
    val P (truncFl ℓ) (factorCoeffs P ℓ x) = truncRingHom P ℓ (parityFactor ℓ (x : ℤ)) := by
  rw [← truncNatHom_ofCoeffList]
  rw [truncNatHom_apply, truncRingHom_eq_iff]
  intro j hj
  rw [coeff_map, coeff_ofCoeffList, List.getD_eq_getElem _ _
    (by simpa using hj)]
  simp only [factorCoeffs, List.getElem_map, List.getElem_range, Nat.coe_castRingHom,
    getD_parityLinearCoeffs_eq_parityBaseDigit, coeff_parityFactor, ite_eq_left hj, evalInt_hPoly]
  have hx : ((x * (x - 1) : ℕ) : ℤ) = (x : ℤ) ^ 2 - x := by
    cases x <;> simp
    ring
  have hlinear := congrArg (eval (x : ℤ)) (parityBaseDigit_eq_C_add_C_mul_X ℓ j)
  simp only [eval_add, eval_C, eval_mul, eval_X] at hlinear
  rw [evalInt_int, hlinear, Int.natCast_emod, Int.natCast_mul, Int.natCast_pow (x * (x - 1)), hx,
    Int.natCast_add, Int.natCast_mul, Nat.cast_pow, Nat.cast_ofNat]
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (2 : ℤ) ^ P ≠ 0))]
  exact (Int.mod_modEq _ _).trans
    (((Int.mod_modEq _ _).add ((Int.mod_modEq _ _).mul_right _)).mul_right _)

/-- The product of the group's parity factors on the chosen (test, variable) pairs. Each
test contributes at its integer count of monomials contained in its slice of the assignment. -/
noncomputable def rowPolynomial (ℓ : ℕ) (tests : List (List (List ℕ)))
    (T : Finset (ℕ × ℕ)) : ℤ[X] :=
  ∏ t ∈ range tests.length, parityFactor ℓ
    (((tests.getD t []).countP fun M => M.all fun v => decide ((t, v) ∈ T)) : ℤ)

/-- The product computed for one subset of incidences is the image of its integer polynomial. -/
theorem val_rowTerm (P ℓ : ℕ) (tests : List (List (List ℕ))) (chosen : List (ℕ × ℕ)) :
    val P (truncFl ℓ) (rowTerm P ℓ tests chosen) =
      truncRingHom P ℓ (rowPolynomial ℓ tests chosen.toFinset) := by
  let f (t : ℕ) := parityFactor ℓ (monomialsIn (tests.getD t []) t chosen : ℤ)
  have h (acc : List ℕ) (t : ℕ) : val P (truncFl ℓ) acc * truncRingHom P ℓ (f t) =
      val P (truncFl ℓ) (mul P (truncFl ℓ) acc
        (factorCoeffs P ℓ (monomialsIn (tests.getD t []) t chosen))) := by
    rw [val_mul, val_factorCoeffs]
  rw [rowTerm, ← List.foldl_hom (val P (truncFl ℓ))
    (g₂ := fun z t => z * truncRingHom P ℓ (f t)) h, val_one, ← List.foldl_map,
    ← List.prod_eq_foldl]
  have hr : (List.range tests.length).toFinset = range tests.length := by ext; simp
  simp [rowPolynomial, f, monomialsIn, ← List.prod_toFinset _ List.nodup_range, hr]

private theorem sum_chosenBy {M : Type*} [AddCommMonoid M] (sel : List (ℕ × ℕ))
    (hsel : sel.Nodup) (f : ℕ → Finset (ℕ × ℕ) → M) :
    ((enumList sel.length).map fun w => f (w.count true) (chosenBy sel w).toFinset).sum =
      ∑ T ∈ sel.toFinset.powerset, f T.card T := by
  induction sel generalizing f with
  | nil => simp [chosenBy]
  | cons a sel ih =>
    obtain ⟨ha, hsel⟩ := List.nodup_cons.mp hsel
    have hT {T : Finset (ℕ × ℕ)} (hT : T ∈ sel.toFinset.powerset) : a ∉ T :=
      fun haT => ha (List.mem_toFinset.mp (mem_powerset.mp hT haT))
    rw [List.length_cons, enumList_succ, List.map_flatMap, List.flatMap_def, List.sum_flatten,
      List.map_map, List.toFinset_cons, sum_powerset_insert (by simpa using ha), ← sum_add_distrib]
    simpa [Function.comp_def, chosenBy, List.count_cons] using
      (ih hsel (fun k T => f k T + f (k + 1) (insert a T))).trans (by
        apply sum_congr rfl
        intro T h
        rw [card_insert_of_notMem (hT h)])

/-- The row's subset enumeration computes the subset Möbius transform of its parity-factor
product on distinct selected incidences. -/
theorem val_rowSum (P ℓ : ℕ) (tests : List (List (List ℕ))) (sel : List (ℕ × ℕ))
    (hsel : sel.Nodup) :
    val P (truncFl ℓ) (rowSum ⟨P, ℓ, tests, sel⟩) =
      truncRingHom P ℓ (subsetMobius (rowPolynomial ℓ tests) sel.toFinset) := by
  let term (w : List Bool) := (-1 : ℤ) ^ (sel.length - w.count true) •
    rowPolynomial ℓ tests (chosenBy sel w).toFinset
  have fold (ws : List (List Bool)) (acc : List ℕ) :
      val P (truncFl ℓ) ((ws.foldl (fun st w => rowBody ⟨⟨sel.length, w⟩, st⟩)
        (⟨P, ℓ, tests, sel⟩, acc)).2) =
      val P (truncFl ℓ) acc + truncRingHom P ℓ (ws.map term).sum := by
    induction ws generalizing acc with
    | nil => simp
    | cons w ws ih =>
      rw [List.foldl_cons, show rowBody ⟨⟨sel.length, w⟩, ⟨P, ℓ, tests, sel⟩, acc⟩ =
        (⟨P, ℓ, tests, sel⟩, _) from rfl, ih]
      simp only [List.map_cons, List.sum_cons, map_add]
      by_cases h : (sel.length - w.count true) % 2 = 0 <;>
        simp [term, neg_one_pow_eq_ite, Nat.even_iff, h, val_add, val_sub, val_rowTerm,
          sub_eq_add_neg, add_assoc]
  rw [rowSum, fold, val_zero, zero_add]
  congr 1
  rw [subsetMobius, List.toFinset_card_of_nodup hsel]
  exact sum_chosenBy sel hsel fun k T => (-1 : ℤ) ^ (sel.length - k) • rowPolynomial ℓ tests T

private theorem countP_monomials_eq_card (eq : List (List ℕ)) (h : (eq.map List.toFinset).Nodup)
    (t : ℕ) (T : Finset (ℕ × ℕ)) :
    (eq.countP fun M => M.all fun v => decide ((t, v) ∈ T)) =
      #((eq.map List.toFinset).toFinset.filter fun M => M ⊆ prodFiber T t) := by
  rw [h.card_eq_countP, List.countP_map]
  congr 1
  funext M
  apply Bool.eq_iff_iff.mpr
  simp [subset_iff, prodFiber]

/-- A row with valid block indices contributes the product of the incidence coefficients of
its tests. The hypotheses express distinct chosen incidences, in-range test coordinates,
and distinct monomials for each sparse equation. -/
theorem val_rowEntry_of_valid (P ℓ : ℕ) (tests : List (List (List ℕ))) (blocks : List Block)
    (bs : List Bool) (hv : validIndices blocks (blockIndices blocks bs))
    (hd : (selected blocks (blockIndices blocks bs)).Nodup)
    (ht : ∀ p ∈ selected blocks (blockIndices blocks bs), p.1 < tests.length)
    (heq : ∀ eq ∈ tests, (eq.map List.toFinset).Nodup) :
    val P (truncFl ℓ) (rowEntry ⟨P, ℓ, tests, blocks⟩ bs) =
      truncRingHom P ℓ (∏ t ∈ range tests.length,
        parityCoeff ℓ (((tests.getD t []).map List.toFinset).toFinset)
          (prodFiber (selected blocks (blockIndices blocks bs)).toFinset t)) := by
  rw [rowEntry, ite_eq_left hv, rowContext, val_rowSum _ _ _ _ hd]
  congr 1
  let f (t : ℕ) (U : Finset ℕ) :=
    parityFactor ℓ (#(((tests.getD t []).map List.toFinset).toFinset.filter (· ⊆ U)) : ℤ)
  have hr (T : Finset (ℕ × ℕ)) : rowPolynomial ℓ tests T =
      ∏ t ∈ range tests.length, f t (prodFiber T t) := by
    refine prod_congr rfl fun t h => ?_
    have hm : tests.getD t [] ∈ tests := by
      rw [List.getD_eq_getElem _ _ (mem_range.mp h)]
      exact List.getElem_mem _
    rw [countP_monomials_eq_card _ (heq _ hm)]
  rw [funext hr]
  exact subsetMobius_prod_fibers _ f _ fun p h => mem_range.mpr (ht p (List.mem_toFinset.mp h))

private theorem pairInc_coords {J g h : ℕ} {sys : List (List (List ℕ))} {p : ℕ × ℕ}
    (hp : p ∈ pairInc J sys g h) :
    p.1 < (List.residueClass J sys.length g).length ∧ p.2 % J = h := by
  obtain ⟨q, hq, hv⟩ := List.mem_flatMap.mp hp
  obtain ⟨v, h, rfl⟩ := List.mem_map.mp hv
  exact ⟨by simpa using List.snd_lt_of_mem_zipIdx hq, by simpa using (List.mem_filter.mp h).2⟩

/-- Each test position and variable appears at most once in its incidence block. -/
theorem nodup_pairInc (J g h : ℕ) (sys : List (List (List ℕ))) : (pairInc J sys g h).Nodup := by
  unfold pairInc
  apply List.nodup_flatMap_zipIdx_map (f := fun i =>
    (equationVars (sys.getD i [])).filter (· % J = h))
  intro i _
  exact List.Nodup.filter _ (nodup_sortDedup _)

private theorem rowBlocks_nodup (J g : ℕ) (sys : List (List (List ℕ))) (d : List ℕ) :
    ((rowBlocks J sys d g).flatMap Block.incidences).Nodup := by
  rw [rowBlocks, List.flatMap_map]
  apply List.nodup_flatMap.mpr
  constructor
  · intro h _
    exact nodup_pairInc _ _ _ _
  · apply List.nodup_range.imp_of_mem
    intro h i _ _ hne
    exact List.disjoint_left.mpr fun p hp hq =>
      hne ((pairInc_coords hp).2.symm.trans (pairInc_coords hq).2)

/-- The entry of the actual row vertex of a canonical system, as a product of incidence
coefficients. Any invalid combination index makes the entry zero. -/
theorem val_incEntry_rowVertex (P ℓ J g : ℕ) (sys : List (List (List ℕ))) (d : List ℕ)
    (bs : List Bool) (hcan : ∀ eq ∈ sys, IsCanonicalEquation eq) :
    let group := List.residueClass J sys.length g
    let tests := group.map (sys.getD · [])
    let blocks := rowBlocks J sys d g
    let idx := blockIndices blocks bs
    val P (truncFl ℓ) (incEntry (rowVertex P ℓ J sys d g).2 bs) =
      if validIndices blocks idx then
        truncRingHom P ℓ (∏ t ∈ range group.length,
          parityCoeff ℓ (((tests.getD t []).map List.toFinset).toFinset)
            (prodFiber (selected blocks idx).toFinset t))
      else 0 := by
  intro group tests blocks idx
  change val P (truncFl ℓ) (rowEntry ⟨P, ℓ, tests, blocks⟩ bs) = _
  split_ifs with hv
  · have hs := selected_sublist blocks idx
    rw [val_rowEntry_of_valid _ _ _ _ _ hv (hs.nodup (rowBlocks_nodup _ _ _ _))]
    · simp [tests, idx]
    · intro p hp
      obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp (hs.subset hp)
      obtain ⟨h, _, rfl⟩ := List.mem_map.mp hb
      simpa [tests, group] using (pairInc_coords hp).1
    · intro eq heq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp heq
      have hlt := List.mem_range.mp (List.mem_filter.mp hi).1
      rw [List.getD_eq_getElem _ _ hlt]
      exact (hcan _ (List.getElem_mem _)).nodup_map_toFinset
  · rw [rowEntry_of_not_valid (by simpa using hv), ← truncNatHom_ofCoeffList]
    simp

/-- A column contributes a factor of two for each unselected variable, reduced in the
same truncated ring as the rows. -/
theorem val_colEntry (P ℓ : ℕ) (vars : List ℕ) (blocks : List Block) (bs : List Bool) :
    val P (truncFl ℓ) (colEntry ⟨P, vars, blocks⟩ bs) =
      (2 : Ring P (truncFl ℓ)) ^
        unselectedCount vars (selected blocks (blockIndices blocks bs)) := by
  rw [colEntry, val_singleton, natCast_mod_two_pow, Nat.cast_pow, Nat.cast_ofNat]

/-- The actual column vertex supplies the incidence weight on its variable group: a variable
has weight one if some selected pair uses it and two otherwise. -/
theorem val_incEntry_colVertex (P ℓ J n h : ℕ) (sys : List (List (List ℕ))) (d : List ℕ)
    (bs : List Bool) :
    let vars := List.residueClass J n h
    let blocks := colBlocks J sys d h
    let sel := selected blocks (blockIndices blocks bs)
    val P (truncFl ℓ) (incEntry (colVertex P J n sys d h).2 bs) =
      ∏ v ∈ vars.toFinset, if v ∈ sel.map Prod.snd then 1 else 2 := by
  intro vars blocks sel
  rw [colVertex, incEntry_inr_inl, val_colEntry]
  have hv : vars.Nodup := List.nodup_range.filter _
  change (2 : Ring P (truncFl ℓ)) ^ unselectedCount vars sel = _
  rw [unselectedCount, ← hv.card_eq_countP (P := (· ∉ sel.map Prod.snd))]
  rw [← prod_const (b := (2 : Ring P (truncFl ℓ))), prod_filter]
  simp

end Cslib.Circuits.Frontier.IncidenceNetwork
