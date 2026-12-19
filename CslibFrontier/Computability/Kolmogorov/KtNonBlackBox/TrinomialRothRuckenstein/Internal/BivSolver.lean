/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein.BivWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FlatMapRange
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Internal correctness and polynomial-time bridge for word-level Roth–Ruckenstein

Privately imported proof bridge establishing algebraic equivalence, word-width/length bounds, and
`ComputableInPolyTime` certificates for `stripXWord`, `shiftYWord`, `rrStepWord`, `rrLevelsWord`,
and `rrRootsWord`.
-/

public section

namespace Cslib.Kolmogorov.KtNonBlackBox.Internal

open Cslib Cslib.Code.RothRuckenstein Cslib.Kolmogorov.KtNonBlackBox
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Word-masking and row-length helpers -/

private theorem mask_lt (r_tr v : ℕ) : v &&& (2 ^ (2 * r_tr) - 1) < 2 ^ (2 * r_tr) :=
  Nat.and_two_pow_sub_one_eq_mod v (2 * r_tr) ▸ Nat.mod_lt v (Nat.two_pow_pos _)

private theorem mask_eq_of_lt {r_tr v : ℕ} (hv : v < 2 ^ (2 * r_tr)) :
    v &&& (2 ^ (2 * r_tr) - 1) = v := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]

private theorem length_getD_le_maxRowLen (Q : List (List ℕ)) (j : ℕ) :
    (Q.getD j []).length ≤ maxRowLen Q := by
  by_cases hj : j < Q.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact le_maxRowLen_of_mem (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    exact Nat.zero_le _

private theorem row_len_le_encList_len (Q : List (List ℕ)) {row : List ℕ} (hrow : row ∈ Q) :
    row.length ≤ (encList (encList encNat) Q).length :=
  (show row.length ≤ (encList encNat row).length from SizedListEncoding.length_le encNat row).trans
    (SizedListEncoding.length_elem_le Q row hrow)

@[local fun_prop]
private theorem computableInPolyTime_maxRowLen :
    ComputableInPolyTime maxRowLen (encList (encList encNat)) encUnary := by
  have hfold := foldl' (encA := encList encNat) (encL := encList (encList encNat))
    (encB := encUnary) (list := id) (init := fun _ => 0) (step := fun acc row => max acc row.length)
    (by polytime) (by polytime) (by polytime)
    (B := fun Q => (encList (encList encNat) Q).length)
    .self (fun Q i _ => by
      simp only [encUnary_apply, List.length_replicate]
      exact maxRowLen_le fun row hrow =>
        row_len_le_encList_len Q (List.mem_of_mem_take hrow))
  exact hfold.of_enc_eq fun _ => rfl

attribute [local fun_prop] computableInPolyTime_trinomialMul

/-! ### 2. Algebraic lift of rows and bivariate coefficient tables -/

/-- `fieldOfWord t 0 = 0`. -/
theorem fieldOfWord_zero (t : ℕ) : fieldOfWord t 0 = 0 := by
  apply (TrinomialField.equivFin t).injective
  apply Fin.ext
  simp [fieldOfWord, equivFin_zero_trinomial]

private theorem val_equivFin_fieldOfWord (t : ℕ) {v : ℕ} (hv : v < 2 ^ (2 * 3 ^ t)) :
    (TrinomialField.equivFin t (fieldOfWord t v)).val = v := by
  simp only [fieldOfWord, Equiv.apply_symm_apply, mask_eq_of_lt hv]

private theorem fieldOfWord_mask (t v : ℕ) :
    fieldOfWord t (v &&& (2 ^ (2 * 3 ^ t) - 1)) = fieldOfWord t v := by
  apply (TrinomialField.equivFin t).injective
  apply Fin.ext
  simp only [fieldOfWord, Equiv.apply_symm_apply, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem fieldOfWord_eq_zero_iff_mask (t v : ℕ) :
    fieldOfWord t v = 0 ↔ v &&& (2 ^ (2 * 3 ^ t) - 1) = 0 := by
  constructor
  · intro h
    have hval := congrArg (fun x => (TrinomialField.equivFin t x).val) h
    simpa [fieldOfWord, equivFin_zero_trinomial] using hval
  · intro h
    rw [← fieldOfWord_mask, h, fieldOfWord_zero]

private theorem polyOfRowWord_nil (t : ℕ) : polyOfRowWord t [] = 0 := by
  simp [polyOfRowWord, polyOfCoeffs_nil]

private theorem polyOfBivWord_nil (t : ℕ) : polyOfBivWord t [] = 0 := by
  simp [polyOfBivWord, polyOfCoeffs_nil]

private theorem polyOfBivWord_cons (t : ℕ) (c : List ℕ) (cs : List (List ℕ)) :
    polyOfBivWord t (c :: cs) =
      Polynomial.C (polyOfRowWord t c) + Polynomial.X * polyOfBivWord t cs := by
  rw [polyOfBivWord, List.map_cons, polyOfCoeffs_cons]
  rfl

/-- Coefficient `i` of `polyOfRowWord t row` is `fieldOfWord t (row.getD i 0)`. -/
theorem coeff_polyOfRowWord (t : ℕ) (row : List ℕ) (i : ℕ) :
    (polyOfRowWord t row).coeff i = fieldOfWord t (row.getD i 0) := by
  rw [polyOfRowWord, coeff_polyOfCoeffs, ← fieldOfWord_zero t, List.getD_map]

/-- Coefficient `j` of `polyOfBivWord t Q` is `polyOfRowWord t (Q.getD j [])`. -/
theorem coeff_polyOfBivWord (t : ℕ) (Q : List (List ℕ)) (j : ℕ) :
    (polyOfBivWord t Q).coeff j = polyOfRowWord t (Q.getD j []) := by
  rw [polyOfBivWord, coeff_polyOfCoeffs, ← polyOfRowWord_nil t, List.getD_map]

private theorem natDegree_polyOfBivWord_le (t : ℕ) (Q : List (List ℕ)) :
    (polyOfBivWord t Q).natDegree ≤ Q.length := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [coeff_polyOfBivWord, List.getD_eq_default _ _ hj.le, polyOfRowWord_nil]

private theorem evalPolyGFWord_polyOfRowWord (t : ℕ) (row : List ℕ) (α : TrinomialField t) :
    evalPolyGFWord (3 ^ t) row (TrinomialField.equivFin t α).val =
      (TrinomialField.equivFin t ((polyOfRowWord t row).eval α)).val := by
  have hfold (l : List ℕ) (acc : ℕ) :
      (l.map fun v => v &&& (2 ^ (2 * 3 ^ t) - 1)).foldl
        (fun a c => gfAddWord (c &&& (2 ^ (2 * 3 ^ t) - 1))
          (trinomialMul (3 ^ t) (TrinomialField.equivFin t α).val a)) acc =
      l.foldl
        (fun a c => gfAddWord (c &&& (2 ^ (2 * 3 ^ t) - 1))
          (trinomialMul (3 ^ t) (TrinomialField.equivFin t α).val a)) acc := by
    rw [List.foldl_map]
    congr 1
    funext a c
    simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have hmap :
      (row.map (fieldOfWord t)).map (fun c => (TrinomialField.equivFin t c).val) =
        row.map fun v => v &&& (2 ^ (2 * 3 ^ t) - 1) := by
    rw [List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_def, fieldOfWord, Equiv.apply_symm_apply]
  have hev := evalPolyGFWord_equivFin t (row.map (fieldOfWord t)) α
  rw [hmap, evalPolyGFWord, ← List.map_reverse, hfold] at hev
  exact hev

/-- `polyOfRowWord t row = 0` iff `rowIsZeroWord (3 ^ t) row = true`. -/
theorem polyOfRowWord_eq_zero_iff (t : ℕ) (row : List ℕ) :
    polyOfRowWord t row = 0 ↔ rowIsZeroWord (3 ^ t) row = true := by
  rw [rowIsZeroWord, List.all_eq_true]
  constructor
  · intro h v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hi' := congrArg (fun p : Polynomial (TrinomialField t) => p.coeff i) h
    rw [coeff_polyOfRowWord, List.getD_eq_getElem _ _ hi, Polynomial.coeff_zero,
      fieldOfWord_eq_zero_iff_mask] at hi'
    exact beq_iff_eq.mpr hi'
  · intro h
    ext i
    rw [coeff_polyOfRowWord, Polynomial.coeff_zero, fieldOfWord_eq_zero_iff_mask]
    by_cases hi : i < row.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact beq_iff_eq.mp (h row[i] (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      simp

private theorem polyOfBivWord_eq_zero_iff (t : ℕ) (Q : List (List ℕ)) :
    polyOfBivWord t Q = 0 ↔ bivIsZeroWord (3 ^ t) Q = true := by
  rw [bivIsZeroWord, List.all_eq_true]
  constructor
  · intro h row hrow
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrow
    have hj' := congrArg (fun p : Polynomial (Polynomial (TrinomialField t)) => p.coeff j) h
    rw [coeff_polyOfBivWord, List.getD_eq_getElem _ _ hj, Polynomial.coeff_zero] at hj'
    exact (polyOfRowWord_eq_zero_iff t _).mp hj'
  · intro h
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
    rw [coeff_polyOfBivWord, Polynomial.coeff_zero]
    by_cases hj : j < Q.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (polyOfRowWord_eq_zero_iff t _).mpr (h Q[j] (List.getElem_mem hj))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj), polyOfRowWord_nil]

private theorem encNat_length_le_of_lt {r_tr v : ℕ} (hv : v < 2 ^ (2 * r_tr)) :
    (encNat v).length ≤ 2 * r_tr := by
  have hvs : v.size ≤ 2 * r_tr := Nat.size_le.2 hv
  simpa [encNat_apply, Nat.size_eq_bits_len] using hvs

private theorem length_encList_row_le_of_word {B W : ℕ} {row : List ℕ}
    (hR : ∀ v ∈ row, (encNat v).length ≤ B) (hW : row.length ≤ W) :
    (encList encNat row).length ≤ W * (2 * B + 1) :=
  (length_encList_le encNat row hR).trans (Nat.mul_le_mul_right _ hW)

private theorem length_encList_biv_le_of_word {B L W : ℕ} {Q : List (List ℕ)}
    (hB : ∀ row ∈ Q, ∀ v ∈ row, (encNat v).length ≤ B)
    (hL : Q.length ≤ L) (hW : maxRowLen Q ≤ W) :
    (encList (encList encNat) Q).length ≤ L * (2 * (W * (2 * B + 1)) + 1) :=
  (length_encList_le (encList encNat) Q (b := W * (2 * B + 1)) fun row hrow =>
    length_encList_row_le_of_word (hB row hrow) ((le_maxRowLen_of_mem hrow).trans hW)).trans
    (Nat.mul_le_mul_right _ hL)

@[local fun_prop]
private theorem computableInPolyTime_rowIsZeroWord {γ : Type} {enc : γ ↪ List Bool}
    {r : γ → ℕ} {row : γ → List ℕ}
    (hr : ComputableInPolyTime r enc encUnary)
    (hrow : ComputableInPolyTime row enc (encList encNat)) :
    ComputableInPolyTime (fun x => rowIsZeroWord (r x) (row x)) enc encBool := by
  polytime [rowIsZeroWord]

@[local fun_prop]
private theorem computableInPolyTime_bivIsZeroWord {γ : Type} {enc : γ ↪ List Bool}
    {r : γ → ℕ} {Q : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r enc encUnary)
    (hQ : ComputableInPolyTime Q enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x => bivIsZeroWord (r x) (Q x)) enc encBool := by
  polytime [bivIsZeroWord]

/-! ### 3. `evalZeroPolyWord`, `xValWord`, and `stripXWord` -/

private theorem evalZeroPolyWord_equiv (t : ℕ) (Q : List (List ℕ)) :
    polyOfRowWord t (evalZeroPolyWord Q) = evalZeroPoly (polyOfBivWord t Q) := by
  ext j
  rw [coeff_evalZeroPoly, coeff_polyOfRowWord, coeff_polyOfBivWord, coeff_polyOfRowWord,
    evalZeroPolyWord]
  exact congrArg (fieldOfWord t)
    (List.getD_map (l := Q) (n := j) (d := []) (f := fun row : List ℕ => row.getD 0 0))

private theorem computableInPolyTime_xValWord :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => xValWord p.1 p.2)
      (encProd encUnary (encList (encList encNat))) encUnary := by
  let encIn := encProd encUnary (encList (encList encNat))
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => (List.range (maxRowLen p.2)).filter fun i =>
        decide (p.2.any fun row => (row.getD i 0 &&& (2 ^ (2 * p.1) - 1)) != 0))
      encIn (encList encUnary) := by
    refine filterWithInput (by polytime) ?_
    simp_rw [Bool.decide_eq_true]
    polytime
  polytime [xValWord]

private theorem bivBounded_stripXWord {r_tr : ℕ} {Q : List (List ℕ)} (hQ : BivBounded r_tr Q) :
    BivBounded r_tr (stripXWord r_tr Q) := by
  dsimp only [stripXWord]
  split_ifs
  · intro _ h
    exact absurd h List.not_mem_nil
  · intro row hrow v hv
    obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hrow
    exact hQ row' hrow' v (List.mem_of_mem_drop hv)

private theorem length_stripXWord_le (r_tr : ℕ) (Q : List (List ℕ)) :
    (stripXWord r_tr Q).length ≤ Q.length := by
  dsimp only [stripXWord]
  split_ifs <;> simp

private theorem maxRowLen_stripXWord_le (r_tr : ℕ) (Q : List (List ℕ)) :
    maxRowLen (stripXWord r_tr Q) ≤ maxRowLen Q := by
  dsimp only [stripXWord]
  split_ifs
  · simp [maxRowLen]
  · refine maxRowLen_le fun row hrow => ?_
    obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hrow
    exact List.length_drop.trans_le ((Nat.sub_le _ _).trans (le_maxRowLen_of_mem hrow'))

private theorem xValWord_eq_xVal (t : ℕ) {Q : List (List ℕ)}
    (hne : bivIsZeroWord (3 ^ t) Q = false) :
    xValWord (3 ^ t) Q = xVal (polyOfBivWord t Q) := by
  set m := 2 ^ (2 * 3 ^ t) - 1
  set P := polyOfBivWord t Q
  have hPne : P ≠ 0 := fun h0 =>
    Bool.false_ne_true (hne.symm.trans ((polyOfBivWord_eq_zero_iff t Q).mp h0))
  have hany_iff (i : ℕ) :
      (Q.any fun row => (row.getD i 0 &&& m) != 0) = true ↔ ∃ j, (P.coeff j).coeff i ≠ 0 := by
    simp only [List.any_eq_true, bne_iff_ne, ne_eq, List.mem_iff_getElem]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, hnz⟩
      exact ⟨j, by
        rw [coeff_polyOfBivWord, coeff_polyOfRowWord, List.getD_eq_getElem _ _ hj,
          fieldOfWord_eq_zero_iff_mask]
        exact hnz⟩
    · rintro ⟨j, hnz⟩
      rw [coeff_polyOfBivWord, coeff_polyOfRowWord, fieldOfWord_eq_zero_iff_mask] at hnz
      have hj : j < Q.length := by
        by_contra hge
        rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge), List.getD_nil] at hnz
        exact hnz (by simp)
      exact ⟨Q[j], ⟨j, hj, rfl⟩, by rwa [List.getD_eq_getElem _ _ hj] at hnz⟩
  have hex_x : ∃ j, (P.coeff j).coeff (xVal P) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply evalZeroPoly_stripX_ne_zero hPne
    ext j
    rw [coeff_evalZeroPoly, coeff_coeff_stripX, zero_add, Polynomial.coeff_zero]
    exact hall j
  obtain ⟨j0, hj0⟩ := hex_x
  have hx_lt_W : xVal P < maxRowLen Q := by
    have hnz : ((Q.getD j0 []).getD (xVal P) 0 &&& m) ≠ 0 := by
      rwa [coeff_polyOfBivWord, coeff_polyOfRowWord, ne_eq, fieldOfWord_eq_zero_iff_mask] at hj0
    have hlt : xVal P < (Q.getD j0 []).length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hnz
      exact hnz (by simp)
    exact hlt.trans_le (length_getD_le_maxRowLen Q j0)
  exact headD_filter_range_eq (fun i => decide (Q.any fun row => (row.getD i 0 &&& m) != 0))
    (xVal P) hx_lt_W
    (decide_eq_true ((hany_iff (xVal P)).mpr ⟨j0, hj0⟩))
    fun i hi => decide_eq_false fun h => by
      obtain ⟨j, hj⟩ := (hany_iff i).mp h
      exact hj (coeff_coeff_eq_zero_of_lt_xVal j hi)

private theorem getD_drop_zero (row : List ℕ) (k i : ℕ) :
    (row.drop k).getD i 0 = row.getD (i + k) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

private theorem stripXWord_equiv (t : ℕ) (Q : List (List ℕ)) :
    polyOfBivWord t (stripXWord (3 ^ t) Q) = stripX (polyOfBivWord t Q) := by
  dsimp only [stripXWord]
  by_cases hz : bivIsZeroWord (3 ^ t) Q = true
  · simp only [hz, ite_true, polyOfBivWord_nil]
    rw [(polyOfBivWord_eq_zero_iff t Q).mpr hz]
    ext j i
    simp [coeff_coeff_stripX]
  · have hfalse : bivIsZeroWord (3 ^ t) Q = false := Bool.eq_false_iff.mpr hz
    simp only [hfalse, Bool.false_eq_true, ite_false]
    rw [xValWord_eq_xVal t hfalse]
    ext j i
    rw [coeff_coeff_stripX, coeff_polyOfBivWord, coeff_polyOfBivWord, coeff_polyOfRowWord,
      coeff_polyOfRowWord]
    have hmap : (Q.map fun row => row.drop (xVal (polyOfBivWord t Q))).getD j [] =
        (Q.getD j []).drop (xVal (polyOfBivWord t Q)) := by
      simpa only [List.drop_nil] using
        List.getD_map (l := Q) (n := j) (d := [])
          (f := fun row : List ℕ => row.drop (xVal (polyOfBivWord t Q)))
    rw [hmap, getD_drop_zero]

@[local fun_prop]
private theorem computableInPolyTime_stripXWord {γ : Type} {enc : γ ↪ List Bool}
    {r : γ → ℕ} {Q : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r enc encUnary)
    (hQ : ComputableInPolyTime Q enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x => stripXWord (r x) (Q x)) enc (encList (encList encNat)) := by
  have hxval : ∀ {δ : Type} {e : δ ↪ List Bool} {r' : δ → ℕ} {Q' : δ → List (List ℕ)},
      ComputableInPolyTime r' e encUnary →
      ComputableInPolyTime Q' e (encList (encList encNat)) →
      ComputableInPolyTime (fun x => xValWord (r' x) (Q' x)) e encUnary :=
    fun hr' hQ' => computableInPolyTime_xValWord.comp (hr'.prod hQ')
  polytime [stripXWord]

/-! ### 4. `shiftYWord` bounds, algebraic correspondence, and polynomial-time certificate -/

private theorem rowBounded_addRowWord (r_tr : ℕ) (u v : List ℕ) :
    RowBounded r_tr (addRowWord r_tr u v) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.xor_lt_two_pow (mask_lt r_tr _) (mask_lt r_tr _)

private theorem bivBounded_shiftYStepWord (r_tr β : ℕ) (c : List ℕ) (R : List (List ℕ)) :
    BivBounded r_tr (shiftYStepWord r_tr β c R) := by
  intro row hrow
  rcases List.mem_cons.mp hrow with rfl | htail
  · exact rowBounded_addRowWord _ _ _
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htail
    exact rowBounded_addRowWord _ _ _

private theorem bivBounded_shiftYWord (r_tr : ℕ) (Q : List (List ℕ)) (β : ℕ) :
    BivBounded r_tr (shiftYWord r_tr Q β) := by
  have hfold : ∀ (l R : List (List ℕ)), BivBounded r_tr R →
      BivBounded r_tr (l.foldl (fun R c => shiftYStepWord r_tr β c R) R) := by
    intro l
    induction l with
    | nil => exact fun _ hR => hR
    | cons x xs ih => exact fun _ _ => ih _ (bivBounded_shiftYStepWord _ _ _ _)
  exact hfold Q.reverse [] fun _ h => absurd h List.not_mem_nil

private theorem maxRowLen_shiftYStepWord (r_tr β : ℕ) (c : List ℕ) (R : List (List ℕ)) :
    maxRowLen (shiftYStepWord r_tr β c R) ≤ max c.length (maxRowLen R + 1) := by
  refine maxRowLen_le fun row hrow => ?_
  rcases List.mem_cons.mp hrow with rfl | htail
  · have h0 := length_getD_le_maxRowLen R 0
    simp only [addRowWord, scaleRowWord, List.length_map, List.length_range]
    omega
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htail
    have hj := length_getD_le_maxRowLen R j
    have hj1 := length_getD_le_maxRowLen R (j + 1)
    simp only [addRowWord, scaleRowWord, maskRowWord, List.length_map, List.length_range,
      List.length_cons]
    omega

private theorem shiftYWord_bounds (r_tr : ℕ) (Q : List (List ℕ)) (β : ℕ) :
    (shiftYWord r_tr Q β).length = Q.length ∧
      maxRowLen (shiftYWord r_tr Q β) ≤ maxRowLen Q + Q.length := by
  have hgen : ∀ (l R : List (List ℕ)),
      (∀ c ∈ l, c.length ≤ maxRowLen Q) →
      (l.foldl (fun R c => shiftYStepWord r_tr β c R) R).length = R.length + l.length ∧
        maxRowLen (l.foldl (fun R c => shiftYStepWord r_tr β c R) R) ≤
          max (maxRowLen Q) (maxRowLen R) + l.length := by
    intro l
    induction l with
    | nil => exact fun _ _ => by simp
    | cons c cs ih =>
      intro R hc
      rw [List.foldl_cons, List.length_cons]
      have hc0 := hc c List.mem_cons_self
      have hsub := ih (shiftYStepWord r_tr β c R) fun x hx => hc x (List.mem_cons_of_mem _ hx)
      have hlen : (shiftYStepWord r_tr β c R).length = R.length + 1 := by simp [shiftYStepWord]
      have hstep := maxRowLen_shiftYStepWord r_tr β c R
      omega
  simpa [shiftYWord, maxRowLen] using
    hgen Q.reverse [] fun c hc => le_maxRowLen_of_mem (List.mem_reverse.mp hc)

private theorem polyOfRowWord_maskRow (t : ℕ) (row : List ℕ) :
    polyOfRowWord t (maskRowWord (3 ^ t) row) = polyOfRowWord t row := by
  ext i
  rw [coeff_polyOfRowWord, coeff_polyOfRowWord, maskRowWord]
  have h0 : 0 &&& (2 ^ (2 * 3 ^ t) - 1) = 0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.zero_mod]
  have hmap := List.getD_map (l := row) (n := i) (d := 0)
    (f := fun v => v &&& (2 ^ (2 * 3 ^ t) - 1))
  rw [h0] at hmap
  rw [hmap, fieldOfWord_mask]

private theorem polyOfRowWord_addRow (t : ℕ) (u v : List ℕ) :
    polyOfRowWord t (addRowWord (3 ^ t) u v) = polyOfRowWord t u + polyOfRowWord t v := by
  ext i
  rw [Polynomial.coeff_add, coeff_polyOfRowWord, coeff_polyOfRowWord, coeff_polyOfRowWord,
    addRowWord]
  by_cases hi : i < max u.length v.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    rw [TrinomialField.val_equivFin_add, gfAddWord,
      val_equivFin_fieldOfWord t (Nat.xor_lt_two_pow (mask_lt _ _) (mask_lt _ _)),
      ← fieldOfWord_mask t (u.getD i 0), ← fieldOfWord_mask t (v.getD i 0),
      val_equivFin_fieldOfWord t (mask_lt _ _), val_equivFin_fieldOfWord t (mask_lt _ _)]
  · have hge : ((List.range (max u.length v.length)).map fun i =>
        gfAddWord (u.getD i 0 &&& (2 ^ (2 * 3 ^ t) - 1))
          (v.getD i 0 &&& (2 ^ (2 * 3 ^ t) - 1))).length ≤ i := by
      simp only [List.length_map, List.length_range]
      omega
    rw [List.getD_eq_default _ _ hge,
      List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega),
      fieldOfWord_zero, add_zero]

private theorem polyOfRowWord_scaleRow (t : ℕ) (β : TrinomialField t) (row : List ℕ) :
    polyOfRowWord t (scaleRowWord (3 ^ t) (TrinomialField.equivFin t β).val row) =
      Polynomial.C β * polyOfRowWord t row := by
  ext i
  rw [Polynomial.coeff_C_mul, coeff_polyOfRowWord, coeff_polyOfRowWord, scaleRowWord]
  have hmul0 : trinomialMul (3 ^ t) (TrinomialField.equivFin t β).val 0 = 0 := by
    rw [← equivFin_zero_trinomial t, trinomialMul_equivFin, mul_zero, equivFin_zero_trinomial]
  have hmap : (row.map fun v => trinomialMul (3 ^ t) (TrinomialField.equivFin t β).val v).getD i 0 =
      trinomialMul (3 ^ t) (TrinomialField.equivFin t β).val (row.getD i 0) := by
    simpa only [hmul0] using
      List.getD_map (l := row) (n := i) (d := 0)
        (f := fun v => trinomialMul (3 ^ t) (TrinomialField.equivFin t β).val v)
  rw [hmap]
  apply (TrinomialField.equivFin t).injective
  apply Fin.ext
  rw [val_equivFin_fieldOfWord t (trinomialMul_lt _ _ _)]
  have hfield :
      trinomialMul (3 ^ t) (TrinomialField.equivFin t β).val (row.getD i 0) =
        trinomialMul (3 ^ t) (TrinomialField.equivFin t β).val
          (TrinomialField.equivFin t (fieldOfWord t (row.getD i 0))).val := by
    simp only [trinomialMul, fieldOfWord, Equiv.apply_symm_apply, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod]
  rw [hfield, trinomialMul_equivFin]

private theorem polyOfBivWord_shiftYStep (t : ℕ) (β : TrinomialField t)
    (c : List ℕ) (R : List (List ℕ)) :
    polyOfBivWord t (shiftYStepWord (3 ^ t) (TrinomialField.equivFin t β).val c R) =
      Polynomial.C (polyOfRowWord t c) +
        (Polynomial.C (Polynomial.C β) + Polynomial.C Polynomial.X * Polynomial.X) *
          polyOfBivWord t R := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  rw [coeff_polyOfBivWord, shiftYStepWord, Polynomial.coeff_add, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
    simp only [List.getD_cons_zero, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
      mul_zero, add_zero]
    rw [polyOfRowWord_addRow, polyOfRowWord_scaleRow, coeff_polyOfBivWord]
  | succ k =>
    simp only [Polynomial.coeff_C_succ, zero_add, List.getD_cons_succ, Polynomial.coeff_X_mul]
    by_cases hk : k < R.length
    · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range,
        polyOfRowWord_addRow, polyOfRowWord_scaleRow, coeff_polyOfBivWord, coeff_polyOfBivWord]
      congr 1
      rw [polyOfRowWord, List.map_cons, polyOfCoeffs_cons, fieldOfWord_zero, Polynomial.C_0,
        zero_add]
      exact congrArg (Polynomial.X * ·) (polyOfRowWord_maskRow t _)
    · have hge : ((List.range R.length).map fun j =>
          addRowWord (3 ^ t) (scaleRowWord (3 ^ t) (TrinomialField.equivFin t β).val
            (R.getD (j + 1) [])) (0 :: maskRowWord (3 ^ t) (R.getD j []))).length ≤ k := by
        simp only [List.length_map, List.length_range]
        omega
      rw [List.getD_eq_default _ _ hge, polyOfRowWord_nil, coeff_polyOfBivWord,
        coeff_polyOfBivWord, List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by omega), polyOfRowWord_nil, mul_zero, mul_zero, add_zero]

private theorem shiftYWord_equiv (t : ℕ) (Q : List (List ℕ)) (β : TrinomialField t) :
    polyOfBivWord t (shiftYWord (3 ^ t) Q (TrinomialField.equivFin t β).val) =
      shiftY (polyOfBivWord t Q) β := by
  have hinf : Infinite (Polynomial (TrinomialField t)) :=
    Infinite.of_injective (fun n : ℕ => (Polynomial.X : Polynomial (TrinomialField t)) ^ n)
      fun m n h => by
        simpa using congrArg (fun p : Polynomial (TrinomialField t) => p.natDegree) h
  dsimp only [shiftYWord]
  induction Q with
  | nil =>
    rw [List.reverse_nil, List.foldl_nil, polyOfBivWord_nil]
    refine Polynomial.funext fun P => ?_
    rw [eval_shiftY, Polynomial.eval_zero, Polynomial.eval_zero]
  | cons c cs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      polyOfBivWord_shiftYStep, ih, polyOfBivWord_cons]
    refine Polynomial.funext fun P => ?_
    simp only [eval_shiftY, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]

@[local fun_prop]
private theorem computableInPolyTime_scaleRowWord {γ : Type} {enc : γ ↪ List Bool}
    {r α : γ → ℕ} {row : γ → List ℕ}
    (hr : ComputableInPolyTime r enc encUnary)
    (hα : ComputableInPolyTime α enc encNat)
    (hrow : ComputableInPolyTime row enc (encList encNat)) :
    ComputableInPolyTime (fun x => scaleRowWord (r x) (α x) (row x)) enc (encList encNat) := by
  polytime [scaleRowWord]

@[local fun_prop]
private theorem computableInPolyTime_maskRowWord {γ : Type} {enc : γ ↪ List Bool}
    {r : γ → ℕ} {row : γ → List ℕ}
    (hr : ComputableInPolyTime r enc encUnary)
    (hrow : ComputableInPolyTime row enc (encList encNat)) :
    ComputableInPolyTime (fun x => maskRowWord (r x) (row x)) enc (encList encNat) := by
  polytime [maskRowWord]

@[local fun_prop]
private theorem computableInPolyTime_addRowWord {γ : Type} {enc : γ ↪ List Bool}
    {r : γ → ℕ} {u v : γ → List ℕ}
    (hr : ComputableInPolyTime r enc encUnary)
    (hu : ComputableInPolyTime u enc (encList encNat))
    (hv : ComputableInPolyTime v enc (encList encNat)) :
    ComputableInPolyTime (fun x => addRowWord (r x) (u x) (v x)) enc (encList encNat) := by
  polytime [addRowWord, gfAddWord]

private theorem computableInPolyTime_shiftYStepWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℕ)) × List ℕ => shiftYStepWord p.1.1.1 p.1.1.2 p.2 p.1.2)
      (encProd (encProd (encProd encUnary encNat) (encList (encList encNat))) (encList encNat))
      (encList (encList encNat)) := by
  polytime [shiftYStepWord]

private theorem computableInPolyTime_shiftYWord :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ℕ => shiftYWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList (encList encNat))) encNat)
      (encList (encList encNat)) := by
  let encIn := encProd (encProd encUnary (encList (encList encNat))) encNat
  have hmax : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × ℕ => maxRowLen p.1.2)
      encIn encUnary := by
    polytime
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encList encNat)
    (encB := encList (encList encNat)) (encL := encList (encList encNat))
    (encP := encProd encUnary encNat)
    (par := fun p => (p.1.1, p.2)) (list := fun p => p.1.2.reverse)
    (init := fun _ => []) (step := fun rb R c => shiftYStepWord rb.1 rb.2 c R)
    (by polytime) (by polytime) (by polytime) computableInPolyTime_shiftYStepWord
    (fun p l st =>
      BivBounded p.1.1 st ∧ st.length = l.length ∧
        maxRowLen st ≤ maxRowLen p.1.2 + l.length)
    (fun _ => ⟨fun _ h => absurd h List.not_mem_nil, rfl, by simp [maxRowLen]⟩)
    (fun p l st c hc_mem hinv => by
      obtain ⟨tl, htl⟩ := hc_mem
      have hc_le : c.length ≤ maxRowLen p.1.2 :=
        le_maxRowLen_of_mem (List.mem_reverse.mp (htl ▸ by simp))
      have hstep := maxRowLen_shiftYStepWord p.1.1 p.2 c st
      refine ⟨bivBounded_shiftYStepWord _ _ _ _, by simp [shiftYStepWord, hinv.2.1], ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega)
    (size := fun p =>
      p.1.2.length * (2 * ((maxRowLen p.1.2 + p.1.2.length) * (2 * (2 * p.1.1) + 1)) + 1))
    (by growth_poly)
    (fun p l st hpref hinv => by
      have hlen_l : l.length ≤ p.1.2.length := by simpa using hpref.length_le
      exact length_encList_biv_le_of_word
        (fun row hrow v hv => encNat_length_le_of_lt (hinv.1 row hrow v hv))
        (hinv.2.1 ▸ hlen_l)
        (hinv.2.2.trans (Nat.add_le_add_left hlen_l _)))).1
  exact hfold.of_enc_eq fun _ => rfl

/-! ### 5. Roth–Ruckenstein word frontier (`rrStepWord`, `rrLevelsWord`, `rrRootsWord`) -/

private theorem rrStepWord_eq_flatMap (r_tr Qsize : ℕ)
    (L : List (List ℕ × List (List ℕ))) :
    rrStepWord r_tr Qsize L =
      L.flatMap fun p =>
        ((List.range Qsize).filter fun β =>
          evalPolyGFWord r_tr (evalZeroPolyWord p.2) (β &&& (2 ^ (2 * r_tr) - 1)) == 0).map
            fun β =>
              let mβ := β &&& (2 ^ (2 * r_tr) - 1)
              (p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ)) := by
  have h1 := Cslib.ForMathlib.List.foldl_range_mul_eq L.length Qsize
    (fun i β =>
      evalPolyGFWord r_tr (evalZeroPolyWord (L.getD i ([], [])).2)
        (β &&& (2 ^ (2 * r_tr) - 1)) == 0)
    (fun i β =>
      let p := L.getD i ([], [])
      let mβ := β &&& (2 ^ (2 * r_tr) - 1)
      (p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ))) []
  have hof : L = (List.range L.length).map fun i => L.getD i ([], []) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact (List.getD_eq_getElem L ([], []) (by simpa using hi)).symm
  conv_rhs => rw [hof, List.flatMap_map]
  simpa only [rrStepWord, List.nil_append] using h1

private theorem evalPolyGFWord_evalZeroPolyWord_beq_zero_iff (t : ℕ) (Q : List (List ℕ))
    {β : ℕ} (hβ : β < 2 ^ (2 * 3 ^ t)) :
    (evalPolyGFWord (3 ^ t) (evalZeroPolyWord Q) (β &&& (2 ^ (2 * 3 ^ t) - 1)) == 0) = true ↔
      (evalZeroPoly (polyOfBivWord t Q)).eval (fieldOfWord t β) = 0 := by
  rw [mask_eq_of_lt hβ, beq_iff_eq]
  have hev : evalPolyGFWord (3 ^ t) (evalZeroPolyWord Q) β =
      (TrinomialField.equivFin t
        ((evalZeroPoly (polyOfBivWord t Q)).eval (fieldOfWord t β))).val := by
    conv_lhs => rw [← val_equivFin_fieldOfWord t hβ]
    rw [evalPolyGFWord_polyOfRowWord t, evalZeroPolyWord_equiv]
  rw [hev]
  exact ⟨fun h0 =>
      (TrinomialField.equivFin t).injective (Fin.ext (by rw [h0, equivFin_zero_trinomial])),
    fun h0 => by rw [h0, equivFin_zero_trinomial]⟩

private theorem polyOfBivWord_stripXWord_shiftYWord (t : ℕ) (Q : List (List ℕ)) {β : ℕ}
    (hβ : β < 2 ^ (2 * 3 ^ t)) :
    polyOfBivWord t
        (stripXWord (3 ^ t) (shiftYWord (3 ^ t) Q (β &&& (2 ^ (2 * 3 ^ t) - 1)))) =
      stripX (shiftY (polyOfBivWord t Q) (fieldOfWord t β)) := by
  rw [mask_eq_of_lt hβ, stripXWord_equiv]
  conv_lhs => rw [← val_equivFin_fieldOfWord t hβ]
  rw [shiftYWord_equiv]

private theorem rrLevelsWord_rowBounds (r_tr Qsize : ℕ) (Q : List (List ℕ)) (s : ℕ) :
    ∀ p ∈ rrLevelsWord r_tr Qsize s Q,
      RowBounded r_tr p.1 ∧
      (∀ row ∈ p.2, ∀ v ∈ row,
        (encNat v).length ≤ 2 * r_tr + (encList (encList encNat) Q).length) ∧
      p.1.length = s ∧
      p.2.length ≤ Q.length ∧
      maxRowLen p.2 ≤ maxRowLen Q + s * Q.length := by
  induction s with
  | zero =>
    intro p hp
    rw [rrLevelsWord, Function.iterate_zero, id_eq] at hp
    by_cases hz : bivIsZeroWord r_tr Q = true
    · simp [hz] at hp
    · simp only [hz, Bool.false_eq_true, ite_false, List.mem_singleton] at hp
      subst hp
      refine ⟨fun _ h => absurd h List.not_mem_nil, fun row hrow v hv => ?_, rfl,
        length_stripXWord_le r_tr Q, (maxRowLen_stripXWord_le r_tr Q).trans (by simp)⟩
      rw [stripXWord, ite_eq_right hz] at hrow
      obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hrow
      exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) row' v
          (List.mem_of_mem_drop hv)).trans
        ((SizedListEncoding.length_elem_le (encA := encList encNat)
          (encL := encList (encList encNat)) Q row' hrow').trans (Nat.le_add_left _ _))
  | succ s ih =>
    intro p hp
    rw [rrLevelsWord, Function.iterate_succ_apply', ← rrLevelsWord, rrStepWord_eq_flatMap] at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hp
    obtain ⟨q, hq, β, _, rfl⟩ := hp
    obtain ⟨hq1, _, hq1_len, hq2_len, hq2_cols⟩ := ih q hq
    refine ⟨fun v hv => ?_,
      fun row hrow v hv =>
        (encNat_length_le_of_lt
          (bivBounded_stripXWord (bivBounded_shiftYWord _ _ _) row hrow v hv)).trans
          (Nat.le_add_right _ _),
      by simp [hq1_len],
      (length_stripXWord_le _ _).trans ((shiftYWord_bounds _ _ _).1.le.trans hq2_len), ?_⟩
    · rcases List.mem_append.mp hv with h1 | h2
      · exact hq1 v h1
      · rw [List.mem_singleton.mp h2]
        exact mask_lt r_tr β
    · dsimp only
      have h1 := (maxRowLen_stripXWord_le r_tr _).trans
        (shiftYWord_bounds r_tr q.2 (β &&& (2 ^ (2 * r_tr) - 1))).2
      rw [Nat.succ_mul s]
      omega

/-- Mapping `rrLevelsWord` through `fieldOfWord` and `polyOfBivWord` equals `rrLevels`. -/
theorem rrLevelsWord_equiv (t : ℕ) (Q : List (List ℕ)) (s : ℕ) :
    (rrLevelsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) s Q).map
        (fun p => (p.1.map (fieldOfWord t), polyOfBivWord t p.2)) =
      rrLevels (enumTrinomialField t) (polyOfBivWord t Q) s := by
  induction s with
  | zero =>
    rw [rrLevelsWord, Function.iterate_zero, id_eq, rrLevels_zero]
    by_cases hz : bivIsZeroWord (3 ^ t) Q = true
    · rw [ite_eq_left hz, ite_eq_left ((polyOfBivWord_eq_zero_iff t Q).mpr hz)]
      rfl
    · have hne : polyOfBivWord t Q ≠ 0 := fun h0 => hz ((polyOfBivWord_eq_zero_iff t Q).mp h0)
      rw [ite_eq_right hz, ite_eq_right hne]
      simp [stripXWord_equiv]
  | succ s ih =>
    rw [rrLevelsWord, Function.iterate_succ_apply', ← rrLevelsWord, rrStepWord_eq_flatMap,
      rrLevels_succ, ← ih, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun p _ => ?_
    dsimp only [enumTrinomialField]
    rw [List.filter_map, List.map_map, List.map_map]
    refine congrArg (List.map _) (List.filter_congr fun β hβ => ?_) |>.trans
      (List.map_congr_left fun β hβ => ?_)
    · have hβ_lt : β < 2 ^ (2 * 3 ^ t) := List.mem_range.mp hβ
      dsimp only [Function.comp_def]
      rw [dite_eq_left hβ_lt, Bool.eq_iff_iff, decide_eq_true_eq,
        evalPolyGFWord_evalZeroPolyWord_beq_zero_iff t p.2 hβ_lt]
      simp only [fieldOfWord, mask_eq_of_lt hβ_lt]
    · have hβ_lt : β < 2 ^ (2 * 3 ^ t) := List.mem_range.mp (List.mem_filter.mp hβ).1
      dsimp only [Function.comp_def]
      rw [dite_eq_left hβ_lt, List.map_append, List.map_singleton,
        polyOfBivWord_stripXWord_shiftYWord t p.2 hβ_lt]
      simp only [fieldOfWord, mask_eq_of_lt hβ_lt]

private theorem computableInPolyTime_rrStepWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ × List (List ℕ)) => rrStepWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary)
        (encList (encProd (encList encNat) (encList (encList encNat)))))
      (encList (encProd (encList encNat) (encList (encList encNat)))) := by
  simp_rw [rrStepWord_eq_flatMap]
  let encPairItem := encProd (encList encNat) (encList (encList encNat))
  let encIn := encProd (encProd encUnary encUnary) (encList encPairItem)
  let InnerIn := (((ℕ × ℕ) × List (List ℕ × List (List ℕ))) × (List ℕ × List (List ℕ))) × ℕ
  let encInner : InnerIn ↪ List Bool := encProd (encProd encIn encPairItem) encUnary
  have hmβ : ComputableInPolyTime
      (fun q : InnerIn => q.2 &&& (2 ^ (2 * q.1.1.1.1) - 1)) encInner encNat :=
    binary_and' (unary_to_binary.comp (g := fun q : InnerIn => q.2) (by polytime)) (by polytime)
  have hsh : ComputableInPolyTime
      (fun q : InnerIn => shiftYWord q.1.1.1.1 q.1.2.2 (q.2 &&& (2 ^ (2 * q.1.1.1.1) - 1)))
      encInner (encList (encList encNat)) :=
    computableInPolyTime_shiftYWord.comp
      (g := fun q : InnerIn => ((q.1.1.1.1, q.1.2.2), q.2 &&& (2 ^ (2 * q.1.1.1.1) - 1)))
      (by polytime)
  polytime [evalZeroPolyWord]

private theorem computableInPolyTime_rrLevelsWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr Qsize k_rs : γ → ℕ} {Q : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hQsize : ComputableInPolyTime Qsize encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encList (encList encNat)))
    (ht : ∀ a, ∃ t, r_tr a = 3 ^ t ∧ Qsize a = 2 ^ (2 * 3 ^ t)) :
    ComputableInPolyTime (fun a => rrLevelsWord (r_tr a) (Qsize a) (k_rs a) (Q a))
      encIn (encList (encProd (encList encNat) (encList (encList encNat)))) := by
  let encPairItem := encProd (encList encNat) (encList (encList encNat))
  let E : γ → ℕ := fun a => (encList (encList encNat) (Q a)).length
  let itemBound : γ → ℕ := fun a =>
    2 * (k_rs a * (2 * (2 * r_tr a) + 1)) +
      (E a * (2 * ((E a + k_rs a * E a) * (2 * (2 * r_tr a + E a) + 1)) + 1)) + 2
  have hiter := (iterateWith_spec (encIn := encIn) (encPar := encProd encUnary encUnary)
    (encState := encList encPairItem) (par := fun a => (r_tr a, Qsize a)) (count := k_rs)
    (init := fun a => if bivIsZeroWord (r_tr a) (Q a) then []
      else [([], stripXWord (r_tr a) (Q a))])
    (step := fun rq L => rrStepWord rq.1 rq.2 L)
    (by polytime) hk (by polytime) computableInPolyTime_rrStepWord
    (fun a i L => L = rrLevelsWord (r_tr a) (Qsize a) i (Q a))
    (fun a => by simp [rrLevelsWord])
    (fun a i L _ hL => by
      subst hL
      simp [rrLevelsWord, Function.iterate_succ_apply'])
    (size := fun a => (E a + 1) * (2 * itemBound a + 1))
    (by growth_poly)
    (fun a i L hi hL => by
      subst hL
      obtain ⟨t, ht_r, ht_Q⟩ := ht a
      have hlen : (rrLevelsWord (r_tr a) (Qsize a) i (Q a)).length ≤ (Q a).length + 1 := by
        rw [ht_r, ht_Q]
        cases i with
        | zero =>
          rw [rrLevelsWord, Function.iterate_zero, id_eq]
          split_ifs <;> simp
        | succ i =>
          have heq := congrArg List.length (rrLevelsWord_equiv t (Q a) (i + 1))
          rw [List.length_map] at heq
          rw [heq]
          exact (length_rrLevels_le (nodup_enumTrinomialField t) (polyOfBivWord t (Q a))
            (Nat.succ_pos i)).trans ((natDegree_polyOfBivWord_le t (Q a)).trans (Nat.le_succ _))
      have hN_len : (Q a).length ≤ E a := SizedListEncoding.length_le (encList encNat) (Q a)
      have hM_len : maxRowLen (Q a) ≤ E a :=
        maxRowLen_le fun row hrow => row_len_le_encList_len (Q a) hrow
      have hsz := length_encList_le encPairItem (rrLevelsWord (r_tr a) (Qsize a) i (Q a))
        (b := itemBound a) fun item hitem => by
          obtain ⟨h1, h2, h3, h4, h5⟩ :=
            rrLevelsWord_rowBounds (r_tr a) (Qsize a) (Q a) i item hitem
          have hi1 : (encList encNat item.1).length ≤ k_rs a * (2 * (2 * r_tr a) + 1) :=
            length_encList_row_le_of_word (fun v hv => encNat_length_le_of_lt (h1 v hv)) (h3 ▸ hi)
          have hi2 : (encList (encList encNat) item.2).length ≤
              E a * (2 * ((E a + k_rs a * E a) * (2 * (2 * r_tr a + E a) + 1)) + 1) :=
            length_encList_biv_le_of_word h2 (h4.trans hN_len)
              (h5.trans (Nat.add_le_add hM_len (Nat.mul_le_mul hi hN_len)))
          enc_len [encPairItem, itemBound]
      exact hsz.trans (Nat.mul_le_mul_right _ (hlen.trans (Nat.add_le_add_right hN_len 1))))).1
  exact hiter.of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for `rrRootsWord` when
`(r_tr, Qsize) = (3 ^ t, 2 ^ (2 * 3 ^ t))`. -/
theorem computableInPolyTime_rrRootsWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr Qsize k_rs : γ → ℕ} {Q : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hQsize : ComputableInPolyTime Qsize encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encList (encList encNat)))
    (ht : ∀ a, ∃ t, r_tr a = 3 ^ t ∧ Qsize a = 2 ^ (2 * 3 ^ t)) :
    ComputableInPolyTime (fun a => rrRootsWord (r_tr a) (Qsize a) (k_rs a) (Q a))
      encIn (encList (encList encNat)) := by
  have hlev := computableInPolyTime_rrLevelsWord hr hQsize hk hQ ht
  polytime [rrRootsWord]

end Cslib.Kolmogorov.KtNonBlackBox.Internal
