/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.GroupAndDuality.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Group

/-!
# Universal interior-exterior duality and TI-centralizer lower bounds for group `ANDₙ`

This module proves the general group branching-program lower bounds for `ANDₙ` over any finite or
infinite group `G`:

1. **Lemma 1 (`one_le_readCount_of_separatesSubgroup_andFn`, `subgroup_readOne_unique`):**
   if `u` separates `ANDₘ` via `H ≤ G`, every variable is read at least once and at most one
   variable is read exactly once.
2. **Lemma 2 (`DualityDecomposition`, `interior_exterior_duality`):**
   if `P` weakly decides `AND_{m+1}` (`m ≥ 1`) and `readCount P i₀ = 2`, both the interior `u₂`
   and exterior `u₁⁻¹ * u₃⁻¹` separate `ANDₘ` via `Subgroup.centralizer {a}` for some `a ≠ 1`,
   with read counts summing to `readCount P`.
3. **Theorem W4a (gated on [CookMertz2022]):**
   `two_le_readCount_of_weakDecides_andFn`, `card_readCount_eq_two_le_two`,
   `four_mul_sub_four_le_length_of_readCount_eq_two`, `three_mul_le_length_of_weakDecides_andFn`,
   `eight_le_length_of_weakDecides_and3`, `twelve_le_length_of_weakDecides_and4`.
4. **Lemma W4-TI & Theorem W4b (`IsTISubgroup`, `IsTICentralizerGroup`, `IsCAGroup`):**
   every CA-group is a TI-centralizer group (`IsCAGroup.isTICentralizerGroup`), bidirectional
   infinite-group TI normalizer step (`IsTISubgroup.mem_normalizer_of_conj`), the `(1, 2, 2)`
   obstruction (`not_separatesSubgroup_and3_of_ti_profile_122`,
   `not_eq_branches_of_separatesSubgroup_and3_profile_122`), and the `6n - 10`, `4n - 2`, and
   `14` TI-centralizer length lower bounds.

## Main definitions

* `Cslib.BranchingPrograms.GroupAndDuality.DualityDecomposition`: interior-exterior duality
  decomposition record for a read-2 coordinate.
* `Cslib.BranchingPrograms.GroupAndDuality.IsTISubgroup`: trivial-intersection subgroup predicate.
* `Cslib.BranchingPrograms.GroupAndDuality.IsTICentralizerGroup`: TI-centralizer group predicate.
* `Cslib.BranchingPrograms.GroupAndDuality.IsCAGroup`: centralizer-abelian group predicate.

## Main results

* `Cslib.BranchingPrograms.GroupAndDuality.subgroup_readOne_unique`: at most one read-1 variable
  in a subgroup-separating `ANDₘ` program.
* `Cslib.BranchingPrograms.GroupAndDuality.interior_exterior_duality`: universal interior-exterior
  duality for weak-decision `AND_{m+1}` programs.
* `Cslib.BranchingPrograms.GroupAndDuality.two_le_readCount_of_weakDecides_andFn`: every variable
  is read at least twice for `n ≥ 2`.
* `Cslib.BranchingPrograms.GroupAndDuality.four_mul_sub_four_le_length_of_readCount_eq_two`:
  `|P| ≥ 4n - 4` whenever some variable has read count `2`.
* `Cslib.BranchingPrograms.GroupAndDuality.three_mul_le_length_of_weakDecides_andFn`:
  `|P| ≥ 3n` for all `n ≥ 4`.
* `Cslib.BranchingPrograms.GroupAndDuality.IsCAGroup.isTICentralizerGroup`: CA-groups are
  TI-centralizer groups.
* `Cslib.BranchingPrograms.GroupAndDuality.not_separatesSubgroup_and3_of_ti_profile_122`:
  `(1, 2, 2)` TI-subgroup separation impossibility for `AND₃`.
* `Cslib.BranchingPrograms.GroupAndDuality.six_mul_sub_ten_le_length_of_ti_q_eq_two`:
  `|P| ≥ 6n - 10` when two variables have read count `2` in a TI-centralizer group.
* `Cslib.BranchingPrograms.GroupAndDuality.four_mul_sub_two_le_length_of_ti_readCount_eq_two`:
  `|P| ≥ 4n - 2` when some variable has read count `2` in a TI-centralizer group.

## References

* [J. Cook and I. Mertz, *Trading Time and Space in Catalytic Branching Programs*][CookMertz2022]
-/

@[expose] public section

namespace Cslib.BranchingPrograms.GroupAndDuality

open Finset Cslib.BranchingPrograms
open scoped commutatorElement

/-! ### Shared normalization and coordinate-splitting helpers -/

private theorem eval_allFalse_mem_of_separatesSubgroup {n : ℕ} {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} {H : Subgroup G}
    (hP : SeparatesSubgroup P H (andFn n)) (i0 : Fin n) :
    P.eval (fun _ => false) ∈ H := by
  rw [hP]
  simp only [andFn, decide_eq_false_iff_not, not_forall]
  exact ⟨i0, by decide⟩

private theorem separatesSubgroup_normalize {n : ℕ} {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} {H : Subgroup G}
    (hP : SeparatesSubgroup P H (andFn n)) (i0 : Fin n) :
    SeparatesSubgroup (normalize P) H (andFn n) := fun x => by
  have hx := hP x
  rw [eval_eq_eval_normalize_mul P x,
    H.mul_mem_cancel_right (eval_allFalse_mem_of_separatesSubgroup hP i0)] at hx
  exact hx

private theorem eval_eq_normalize_of_weakDecides {n : ℕ} {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n)) (i0 : Fin n)
    (x : Fin n → Bool) : P.eval x = (normalize P).eval x := by
  have hpi : P.eval (fun _ => false) = 1 :=
    Subgroup.mem_bot.mp <|
      eval_allFalse_mem_of_separatesSubgroup
        ((weakDecides_iff_separatesSubgroup_bot P (andFn n)).mp hP) i0
  rw [eval_eq_eval_normalize_mul P x, hpi, mul_one]

private theorem andFn_insertNth_true {m : ℕ} (i0 : Fin (m + 1)) (y : Fin m → Bool) :
    andFn (m + 1) (i0.insertNth true y) = andFn m y := by
  simp only [andFn, decide_eq_decide]
  refine ⟨fun h j => by simpa using h (i0.succAbove j), fun h i => ?_⟩
  by_cases hi : i = i0
  · subst hi
    simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simpa using h j

private theorem eval_instruction_insertNth {m : ℕ} {G : Type*} [Monoid G]
    {i0 : Fin (m + 1)} {I : Instruction (Fin (m + 1)) Bool G}
    (hI : I.var = i0) (hIf : I.select false = 1) (bit : Bool) (y : Fin m → Bool) :
    I.eval (i0.insertNth bit y) = if bit then I.select true else 1 := by
  simp only [Instruction.eval, hI, Fin.insertNth_apply_same]
  cases bit <;> simp [hIf]

private theorem eval_insertNth_eq_restrictEmbed {m : ℕ} {G : Type*} [Group G]
    {P : MonoidProgram (Fin (m + 1)) Bool G} {i0 : Fin (m + 1)}
    (hN : IsNormalized P) (hc : readCount P i0 = 0) (bit : Bool) (y : Fin m → Bool) :
    P.eval (i0.insertNth bit y) = (restrictEmbed i0.succAbove P).eval y := by
  have hcongr : P.eval (i0.insertNth bit y) = P.eval (extendTrue i0.succAbove y) :=
    eval_congr_of_readCount_zero fun i hi => by
      have hne : i ≠ i0 := fun h => hi (h ▸ hc)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [Fin.insertNth_apply_succAbove, extendTrue_apply i0.succAbove_right_injective]
  have h0 : P.eval (extendTrue i0.succAbove (fun _ => false)) = 1 := by
    rw [← eval_allFalse_of_isNormalized hN]
    refine eval_congr_of_readCount_zero fun i hi => ?_
    have hne : i ≠ i0 := fun h => hi (h ▸ hc)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    exact extendTrue_apply i0.succAbove_right_injective _ j
  rw [hcongr, eval_restrictEmbed i0.succAbove_right_injective P y, h0, mul_one]

/-- Split a list at the first occurrence of a coordinate `i` when its count is `k + 1`. -/
private theorem split_list_count_succ {ι α M : Type*} [DecidableEq ι] {k : ℕ}
    (l : List (Instruction ι α M)) (i : ι) (hc : (l.map Instruction.var).count i = k + 1) :
    ∃ l1 I l2, l = l1 ++ I :: l2 ∧ I.var = i ∧
      (l1.map Instruction.var).count i = 0 ∧ (l2.map Instruction.var).count i = k := by
  induction l with
  | nil => simp at hc
  | cons a rest ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq] at hc
    by_cases ha : a.var = i
    · simp only [ha, ↓reduceIte] at hc
      exact ⟨[], a, rest, rfl, ha, rfl, by omega⟩
    · simp only [ha, ↓reduceIte, Nat.add_zero] at hc
      obtain ⟨l1, I, l2, rfl, hI, h1, h2⟩ := ih hc
      exact ⟨a :: l1, I, l2, rfl, hI, by simp [ha, h1], h2⟩

/-- Split a normalized program at the first occurrence of a variable of read count `k + 1`,
yielding a normalized prefix over the remaining `m` coordinates and a normalized remainder with
read count `k` at `i0`. -/
private theorem splitNormalizedFirst {m k : ℕ} {G : Type*} [Group G]
    {N : MonoidProgram (Fin (m + 1)) Bool G} {i0 : Fin (m + 1)}
    (hN : IsNormalized N) (hc : readCount N i0 = k + 1) :
    ∃ (u : MonoidProgram (Fin m) Bool G) (a : G) (R : MonoidProgram (Fin (m + 1)) Bool G),
      IsNormalized u ∧ IsNormalized R ∧ readCount R i0 = k ∧
      (∀ (bit : Bool) (y : Fin m → Bool),
        N.eval (i0.insertNth bit y) =
          u.eval y * (if bit then a else 1) * R.eval (i0.insertNth bit y)) ∧
      (∀ j : Fin m,
        readCount u j + readCount R (i0.succAbove j) = readCount N (i0.succAbove j)) := by
  obtain ⟨l1, I1, l2, hsplit, hI1, hc1, hc2⟩ := split_list_count_succ N.toList i0 hc
  let P1 : MonoidProgram (Fin (m + 1)) Bool G := FreeMonoid.ofList l1
  let R : MonoidProgram (Fin (m + 1)) Bool G := FreeMonoid.ofList l2
  have hN1 : IsNormalized P1 := fun I hI => hN I (hsplit.symm ▸ List.mem_append_left _ hI)
  have hNR : IsNormalized R :=
    fun I hI => hN I (hsplit.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hI))
  have hI1f : I1.select false = 1 := hN I1 (by simp [hsplit])
  refine ⟨restrictEmbed i0.succAbove P1, I1.select true, R,
    isNormalized_restrictEmbed _ _, hNR, hc2, ?_, ?_⟩
  · intro bit y
    have h1 := eval_insertNth_eq_restrictEmbed hN1 hc1 bit y
    rw [MonoidProgram.eval_eq_prod] at h1
    conv_lhs => rw [MonoidProgram.eval_eq_prod, hsplit]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      eval_instruction_insertNth hI1 hI1f bit y]
    rw [h1, ← MonoidProgram.eval_eq_prod (P := R)]
    group
  · intro j
    rw [readCount_restrictEmbed i0.succAbove_right_injective]
    have hne : i0.succAbove j ≠ i0 := Fin.succAbove_ne i0 j
    simp only [readCount, P1, R, hsplit, List.map_append, List.map_cons, List.count_append,
      List.count_cons, beq_iff_eq, hI1, ite_eq_right hne.symm]
    omega

/-- Split a normalized program at a variable of read count `1`, yielding normalized prefix and
suffix subprograms over the remaining `m` coordinates. -/
private theorem splitNormalizedReadOne {m : ℕ} {G : Type*} [Group G]
    {N : MonoidProgram (Fin (m + 1)) Bool G} {i0 : Fin (m + 1)}
    (hN : IsNormalized N) (hc : readCount N i0 = 1) :
    ∃ (p q : MonoidProgram (Fin m) Bool G) (b : G),
      IsNormalized p ∧ IsNormalized q ∧
      (∀ (bit : Bool) (y : Fin m → Bool),
        N.eval (i0.insertNth bit y) = p.eval y * (if bit then b else 1) * q.eval y) ∧
      (∀ j : Fin m, readCount p j + readCount q j = readCount N (i0.succAbove j)) := by
  obtain ⟨p, b, R, hpN, hRN, hR0, heval, hrc⟩ := splitNormalizedFirst hN hc
  refine ⟨p, restrictEmbed i0.succAbove R, b, hpN, isNormalized_restrictEmbed _ _,
    fun bit y => by rw [heval, eval_insertNth_eq_restrictEmbed hRN hR0],
    fun j => by rw [readCount_restrictEmbed i0.succAbove_right_injective, hrc]⟩

/-! ### Lemma 1 (Subgroup read-1 uniqueness) & Lemma 2 (Interior-Exterior Duality) -/

/-- **Lemma 1(i):** if `u` separates `ANDₘ` via a subgroup `H ≤ G`, every coordinate has
`readCount u j ≥ 1`. -/
theorem one_le_readCount_of_separatesSubgroup_andFn {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m)) (j : Fin m) : 1 ≤ readCount u j := by
  by_contra hlt
  have h0 : readCount u j = 0 := by omega
  let x1 : Fin m → Bool := fun _ => true
  let x0 : Fin m → Bool := Function.update x1 j false
  have heq : u.eval x1 = u.eval x0 := eval_congr_of_readCount_zero fun i hi => by
    have hij : i ≠ j := fun h => hi (h ▸ h0)
    simp [x0, hij]
  have hmem : u.eval x0 ∈ H := (hu x0).mpr <| by
    simp only [andFn, decide_eq_false_iff_not, not_forall]
    exact ⟨j, by simp [x0]⟩
  rw [← heq, hu] at hmem
  simp [andFn, x1] at hmem

/-- Helper: in a normalized program on `Fin 2` with read counts `(1, 1)`, `p(1, 1)` equals
either `p(1, 0) * p(0, 1)` or `p(0, 1) * p(1, 0)`. -/
private theorem eval_11_of_isNormalized_count_one_one {G : Type*} [Group G]
    {p : MonoidProgram (Fin 2) Bool G} (hpN : IsNormalized p)
    (hc0 : readCount p 0 = 1) (hc1 : readCount p 1 = 1) :
    p.eval ![true, true] = p.eval ![true, false] * p.eval ![false, true] ∨
    p.eval ![true, true] = p.eval ![false, true] * p.eval ![true, false] := by
  have hlen : p.toList.length = 2 := by
    rw [← sum_readCount_eq_length, Fin.sum_univ_two, hc0, hc1]
  match hpl : p.toList with
  | [I0, I1] =>
    have hf0 : I0.select false = 1 := hpN I0 (hpl.symm ▸ List.mem_cons_self)
    have hf1 : I1.select false = 1 := hpN I1 (hpl.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hne : I0.var ≠ I1.var := by
      intro h
      simp only [readCount, hpl, List.map_cons, List.map_nil, h, List.count_cons, List.count_nil,
        beq_iff_eq] at hc0
      split_ifs at hc0
      omega
    simp only [MonoidProgram.eval_eq_prod, hpl, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Instruction.eval]
    match h0 : I0.var, h1 : I1.var with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (h0.trans h1.symm) hne
    | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl (by simp [hf0, hf1])
    | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr (by simp [hf0, hf1])
  | [] | [_] | _ :: _ :: _ :: _ => simp [hpl] at hlen

/-- **Lemma 1(ii) (Subgroup Read-1 Uniqueness):** if `u` separates `ANDₘ` (`m ≥ 2`) via a subgroup
`H ≤ G`, then at most one variable has `readCount u j = 1`. -/
theorem subgroup_readOne_unique {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m)) {i j : Fin m}
    (hi : readCount u i = 1) (hj : readCount u j = 1) : i = j := by
  by_contra hij
  let e : Fin 2 → Fin m := ![i, j]
  have he : Function.Injective e := fun a b hab => by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hij | exact absurd hab.symm hij
  let Q := restrictEmbed e u
  have hQsep := separatesSubgroup_restrictEmbed_andFn (by decide) he hu
  have hc0 : readCount Q 0 = 1 := by simpa [Q, e] using (readCount_restrictEmbed he u 0).trans hi
  have hc1 : readCount Q 1 = 1 := by simpa [Q, e] using (readCount_restrictEmbed he u 1).trans hj
  have h10 : Q.eval ![true, false] ∈ H := (hQsep _).mpr (by decide)
  have h01 : Q.eval ![false, true] ∈ H := (hQsep _).mpr (by decide)
  have h11 : Q.eval ![true, true] ∉ H := fun h => by
    have hfalse := (hQsep _).mp h
    simp [andFn] at hfalse
  rcases eval_11_of_isNormalized_count_one_one (isNormalized_restrictEmbed e u) hc0 hc1 with h | h
  · exact h11 (h ▸ H.mul_mem h10 h01)
  · exact h11 (h ▸ H.mul_mem h01 h10)

/-- Cardinality form of Lemma 1: at most one variable has read count `1`. -/
theorem card_readCount_eq_one_le_one {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m)) :
    (Finset.univ.filter fun j : Fin m => readCount u j = 1).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact subgroup_readOne_unique hu hi hj

/-- Output record of Lemma 2 (Universal Interior-Exterior Duality). -/
structure DualityDecomposition {m : ℕ} {G : Type*} [Group G]
    (P : MonoidProgram (Fin (m + 1)) Bool G) (i0 : Fin (m + 1)) where
  /-- Non-identity normalized element read at the first occurrence of `i0` (second is `a⁻¹`). -/
  a : G
  /-- Interior subprogram strictly between the two reads of `i0`. -/
  interior : MonoidProgram (Fin m) Bool G
  /-- Exterior subprogram `u₁⁻¹ * u₃⁻¹`. -/
  exterior : MonoidProgram (Fin m) Bool G
  /-- `a ≠ 1`. -/
  a_ne_one : a ≠ 1
  /-- Pointwise duality identity `u₂(y) = u_out(y)`. -/
  eval_eq : ∀ y, interior.eval y = exterior.eval y
  /-- Interior separates `ANDₘ` via `C_G(a)`. -/
  interior_sep : SeparatesSubgroup interior (Subgroup.centralizer {a}) (andFn m)
  /-- Exterior separates `ANDₘ` via `C_G(a)`. -/
  exterior_sep : SeparatesSubgroup exterior (Subgroup.centralizer {a}) (andFn m)
  /-- Read-count conservation on every remaining variable `i0.succAbove j`. -/
  readCount_add : ∀ j : Fin m,
    readCount interior j + readCount exterior j = readCount P (i0.succAbove j)

private theorem DualityDecomposition.length_eq {m : ℕ} {G : Type*} [Group G]
    {P : MonoidProgram (Fin (m + 1)) Bool G} {i0 : Fin (m + 1)}
    (D : DualityDecomposition P i0) (hr0 : readCount P i0 = 2) :
    P.toList.length =
      2 + (∑ j : Fin m, readCount D.interior j) + (∑ j : Fin m, readCount D.exterior j) := by
  rw [← sum_readCount_eq_length, Fin.sum_univ_succAbove _ i0, hr0]
  have hadd : ∀ j : Fin m, readCount P (i0.succAbove j) =
      readCount D.interior j + readCount D.exterior j := fun j => (D.readCount_add j).symm
  simp_rw [hadd]
  rw [Finset.sum_add_distrib]
  omega

/-- **Lemma 2 (Universal Interior-Exterior Duality):** valid for weak decision over every finite
or infinite group `G` and arbitrary distinct two-branch instructions `(i, gₜ, hₜ)`. If `P` weakly
decides `AND_{m+1}` (`m ≥ 1`) and `readCount P i0 = 2`, then both the interior `u₂` and exterior
`u_out = u₁⁻¹ * u₃⁻¹` separate `ANDₘ` via `C_G(a)` for a non-identity `a ∈ G`. -/
theorem interior_exterior_duality {m : ℕ} (hm : 1 ≤ m) {G : Type*} [Group G]
    {P : MonoidProgram (Fin (m + 1)) Bool G} (hP : WeakDecides P (andFn (m + 1)))
    {i0 : Fin (m + 1)} (hr0 : readCount P i0 = 2) :
    Nonempty (DualityDecomposition P i0) := by
  have hNeval := eval_eq_normalize_of_weakDecides hP i0
  obtain ⟨u1, a, R, hu1N, hRN, hR1, heval1, hrc1⟩ :=
    splitNormalizedFirst (k := 1) (isNormalized_normalize P) ((readCount_normalize P i0).trans hr0)
  obtain ⟨u2, u3, b, hu2N, hu3N, heval2, hrc2⟩ := splitNormalizedReadOne hRN hR1
  have heval_ins (bit : Bool) (y : Fin m → Bool) :
      (normalize P).eval (i0.insertNth bit y) =
        u1.eval y * (if bit then a else 1) * u2.eval y * (if bit then b else 1) * u3.eval y := by
    rw [heval1, heval2]
    group
  have hb : b = a⁻¹ := by
    have h10 : P.eval (i0.insertNth true (fun _ => false)) = 1 := (hP _).mpr <| by
      simp only [andFn, decide_eq_false_iff_not, not_forall]
      exact ⟨i0.succAbove ⟨0, hm⟩, by simp⟩
    rw [hNeval, heval_ins, eval_allFalse_of_isNormalized hu1N, eval_allFalse_of_isNormalized hu2N,
      eval_allFalse_of_isNormalized hu3N] at h10
    exact eq_inv_of_mul_eq_one_right (by simpa only [↓reduceIte, one_mul, mul_one] using h10)
  have hprod0 (y : Fin m → Bool) : u1.eval y * u2.eval y * u3.eval y = 1 := by
    have h0y : P.eval (i0.insertNth false y) = 1 := (hP _).mpr <| by
      simp only [andFn, decide_eq_false_iff_not, not_forall]
      exact ⟨i0, by simp⟩
    rw [hNeval, heval_ins] at h0y
    simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using h0y
  let uOut : MonoidProgram (Fin m) Bool G := u1.inv * u3.inv
  have heval_eq (y : Fin m → Bool) : u2.eval y = uOut.eval y := by
    simp only [uOut, MonoidProgram.eval_mul, MonoidProgram.eval_inv]
    calc u2.eval y
        = (u1.eval y)⁻¹ * (u1.eval y * u2.eval y * u3.eval y) * (u3.eval y)⁻¹ := by group
      _ = (u1.eval y)⁻¹ * (u3.eval y)⁻¹ := by rw [hprod0 y, mul_one]
  have hconj (y : Fin m → Bool) :
      P.eval (i0.insertNth true y) = u1.eval y * ⁅a, u2.eval y⁆ * (u1.eval y)⁻¹ := by
    rw [hNeval, heval_ins, hb, commutatorElement_def]
    simp only [↓reduceIte]
    calc u1.eval y * a * u2.eval y * a⁻¹ * u3.eval y
        = u1.eval y * (a * u2.eval y * a⁻¹ * (u2.eval y)⁻¹) * (u1.eval y)⁻¹ *
            (u1.eval y * u2.eval y * u3.eval y) := by group
      _ = u1.eval y * (a * u2.eval y * a⁻¹ * (u2.eval y)⁻¹) * (u1.eval y)⁻¹ := by
          rw [hprod0 y, mul_one]
  have hsep2 : SeparatesSubgroup u2 (Subgroup.centralizer {a}) (andFn m) := fun y => by
    have h1y := hP (i0.insertNth true y)
    rw [hconj y, andFn_insertNth_true i0 y, ← MulAut.conj_apply,
      (MulAut.conj (u1.eval y)).map_eq_one_iff, commutatorElement_def, mul_inv_eq_one,
      mul_inv_eq_iff_eq_mul] at h1y
    rw [Subgroup.mem_centralizer_singleton_iff, Commute.symm_iff, Commute, SemiconjBy]
    exact h1y
  have ha_ne : a ≠ 1 := by
    rintro rfl
    have hfalse := (hsep2 (fun _ => true)).mp (Subgroup.mem_centralizer_singleton_iff.mpr
      (Commute.one_right _))
    simp [andFn] at hfalse
  have hrc (j : Fin m) : readCount u2 j + readCount uOut j = readCount P (i0.succAbove j) := by
    have h1 := hrc1 j
    have h2 := hrc2 j
    rw [readCount_normalize] at h1
    simp only [uOut, readCount_mul, readCount_inv]
    omega
  exact ⟨⟨a, u2, uOut, ha_ne, heval_eq, hsep2, fun y => heval_eq y ▸ hsep2 y, hrc⟩⟩

/-! ### Theorem W4a (gated on Cook & Mertz CCC 2022) -/

/-- **Theorem W4a(1) (gated on [CookMertz2022]):** if `P` weakly decides `ANDₙ` (`n ≥ 2`) over
any (finite or infinite) group `G`, every variable is read at least twice. -/
theorem two_le_readCount_of_weakDecides_andFn {n : ℕ} (hn : 2 ≤ n) {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n)) (i0 : Fin n) :
    2 ≤ readCount P i0 := by
  have h1 : 1 ≤ readCount P i0 :=
    one_le_readCount_of_separatesSubgroup_andFn
      ((weakDecides_iff_separatesSubgroup_bot P (andFn n)).mp hP) i0
  by_contra hlt
  have hr1 : readCount P i0 = 1 := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hNeval := eval_eq_normalize_of_weakDecides hP i0
  obtain ⟨p, q, b, hpN, hqN, heval_ins, _⟩ :=
    splitNormalizedReadOne (isNormalized_normalize P) ((readCount_normalize P i0).trans hr1)
  have hb1 : b = 1 := by
    have h10 : P.eval (i0.insertNth true (fun _ => false)) = 1 := (hP _).mpr <| by
      simp only [andFn, decide_eq_false_iff_not, not_forall]
      exact ⟨i0.succAbove ⟨0, by omega⟩, by simp⟩
    rw [hNeval, heval_ins, eval_allFalse_of_isNormalized hpN,
      eval_allFalse_of_isNormalized hqN] at h10
    simpa only [↓reduceIte, one_mul, mul_one] using h10
  have h01 : P.eval (i0.insertNth false (fun _ => true)) = 1 := (hP _).mpr <| by
    simp only [andFn, decide_eq_false_iff_not, not_forall]
    exact ⟨i0, by simp⟩
  have h11 : P.eval (i0.insertNth true (fun _ => true)) = 1 := by
    rw [hNeval, heval_ins, hb1] at h01 ⊢
    simpa only [↓reduceIte, Bool.false_eq_true] using h01
  rw [hP, andFn_insertNth_true] at h11
  simp [andFn] at h11

/-- Helper: sum lower bound `2 * m ≤ (∑ j : Fin m, readCount u j) + 1` from Lemma 1. -/
private theorem two_mul_sub_one_le_sum_readCount {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m)) :
    2 * m ≤ (∑ j : Fin m, readCount u j) + 1 := by
  have hcard := card_readCount_eq_one_le_one hu
  have hpt : ∀ j : Fin m, 2 ≤ readCount u j + if readCount u j = 1 then 1 else 0 := fun j => by
    have := one_le_readCount_of_separatesSubgroup_andFn hu j
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun j _ => hpt j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
    Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
    add_zero, smul_eq_mul, mul_one] at hsum
  omega

/-- At most `2` variables have read count `2` in any weak-decision program for `ANDₙ` (`n ≥ 2`). -/
theorem card_readCount_eq_two_le_two {n : ℕ} (hn : 2 ≤ n) {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n)) :
    (Finset.univ.filter fun i : Fin n => readCount P i = 2).card ≤ 2 := by
  by_cases h2 : n = 2
  · subst h2
    exact (Finset.card_filter_le _ _).trans (by simp)
  · by_cases hex : ∃ i0 : Fin n, readCount P i0 = 2
    · obtain ⟨i0, hr0⟩ := hex
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨D⟩ := interior_exterior_duality (by omega) hP hr0
      let S := (Finset.univ.filter fun j : Fin m => readCount D.interior j = 1).image i0.succAbove
      have hsub : (Finset.univ.filter fun i : Fin (m + 1) => readCount P i = 2) ⊆ insert i0 S := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hii : i = i0
        · exact Finset.mem_insert.mpr (Or.inl hii)
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hii
          refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := D.readCount_add j
          have := one_le_readCount_of_separatesSubgroup_andFn D.interior_sep j
          have := one_le_readCount_of_separatesSubgroup_andFn D.exterior_sep j
          omega
      have hcard1 := card_readCount_eq_one_le_one D.interior_sep
      finset_card [hsub, hcard1]
    · have hempty : (Finset.univ.filter fun i : Fin n => readCount P i = 2) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ hi => hex ⟨i, hi⟩
      rw [hempty, Finset.card_empty]
      omega

/-- **Theorem W4a(2) (Dichotomy, gated on [CookMertz2022]):** for all `n ≥ 2` and any finite or
infinite group `G`, if `P` weakly decides `ANDₙ` and reads some variable twice, then
`4 * n - 4 ≤ P.toList.length`. -/
theorem four_mul_sub_four_le_length_of_readCount_eq_two {n : ℕ} (hn : 2 ≤ n)
    {G : Type*} [Group G] {P : MonoidProgram (Fin n) Bool G}
    (hP : WeakDecides P (andFn n)) (h2 : ∃ i : Fin n, readCount P i = 2) :
    4 * n - 4 ≤ P.toList.length := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [← sum_readCount_eq_length, Fin.sum_univ_two]
    have h0 := two_le_readCount_of_weakDecides_andFn (by decide) hP 0
    have h1 := two_le_readCount_of_weakDecides_andFn (by decide) hP 1
    omega
  · obtain ⟨i0, hr0⟩ := h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨D⟩ := interior_exterior_duality (by omega) hP hr0
    have hc := two_mul_sub_one_le_sum_readCount D.interior_sep
    have ho := two_mul_sub_one_le_sum_readCount D.exterior_sep
    have hsum := D.length_eq hr0
    omega

private theorem three_mul_le_length_of_no_readCount_eq_two {n : ℕ} (hn : 2 ≤ n)
    {G : Type*} [Group G] {P : MonoidProgram (Fin n) Bool G}
    (hP : WeakDecides P (andFn n)) (hno : ∀ i : Fin n, readCount P i ≠ 2) :
    3 * n ≤ P.toList.length := by
  rw [← sum_readCount_eq_length]
  have hge : ∀ i : Fin n, 3 ≤ readCount P i := fun i => by
    have := two_le_readCount_of_weakDecides_andFn hn hP i
    have := hno i
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hge i
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum

/-- **Theorem W4a(3a) (gated on [CookMertz2022]):** every group program weakly deciding `AND₃`
has length at least `8`. -/
theorem eight_le_length_of_weakDecides_and3 {G : Type*} [Group G]
    {P : MonoidProgram (Fin 3) Bool G} (hP : WeakDecides P (andFn 3)) :
    8 ≤ P.toList.length := by
  by_cases h2 : ∃ i : Fin 3, readCount P i = 2
  · exact four_mul_sub_four_le_length_of_readCount_eq_two (by decide) hP h2
  · push Not at h2
    have := three_mul_le_length_of_no_readCount_eq_two (by decide) hP h2
    omega

/-- **Theorem W4a(4) (Universal linear bound, gated on [CookMertz2022]):** for all `n ≥ 4` and any
finite or infinite group `G`, every program weakly deciding `ANDₙ` has length at least `3 * n`. -/
theorem three_mul_le_length_of_weakDecides_andFn {n : ℕ} (hn : 4 ≤ n)
    {G : Type*} [Group G] {P : MonoidProgram (Fin n) Bool G}
    (hP : WeakDecides P (andFn n)) :
    3 * n ≤ P.toList.length := by
  by_cases h2 : ∃ i : Fin n, readCount P i = 2
  · have := four_mul_sub_four_le_length_of_readCount_eq_two (by omega) hP h2
    omega
  · push Not at h2
    exact three_mul_le_length_of_no_readCount_eq_two (by omega) hP h2

/-- **Theorem W4a(3b) (gated on [CookMertz2022]):** `L_G^{weak}(AND₄) ≥ 12` over every finite or
infinite group `G` (ruling out length `11` universally). -/
theorem twelve_le_length_of_weakDecides_and4 {G : Type*} [Group G]
    {P : MonoidProgram (Fin 4) Bool G} (hP : WeakDecides P (andFn 4)) :
    12 ≤ P.toList.length :=
  three_mul_le_length_of_weakDecides_andFn (by decide) hP

/-! ### Lemma W4-TI & Theorem W4b (TI-centralizer upgrade, finite or infinite `G`) -/

/-- A subgroup `H ≤ G` is *trivial-intersection (TI)* if `g H g⁻¹ ∩ H ∈ {⊥, H}` for every
`g ∈ G`. -/
def IsTISubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : G,
    Subgroup.map (MulAut.conj g).toMonoidHom H ⊓ H = ⊥ ∨
    Subgroup.map (MulAut.conj g).toMonoidHom H ⊓ H = H

/-- A group `G` is a *TI-centralizer group* if `C_G(a)` is TI for every `a ≠ 1`. -/
def IsTICentralizerGroup (G : Type*) [Group G] : Prop :=
  ∀ a : G, a ≠ 1 → IsTISubgroup (Subgroup.centralizer {a})

/-- A group `G` is a *CA-group* (centralizer-abelian) if `C_G(a)` is abelian for every `a ≠ 1`. -/
def IsCAGroup (G : Type*) [Group G] : Prop :=
  ∀ a : G, a ≠ 1 →
    ∀ x ∈ Subgroup.centralizer ({a} : Set G), ∀ y ∈ Subgroup.centralizer ({a} : Set G),
      x * y = y * x

private theorem map_conj_centralizer {G : Type*} [Group G] (g a : G) :
    Subgroup.map (MulAut.conj g).toMonoidHom (Subgroup.centralizer ({a} : Set G)) =
      Subgroup.centralizer ({g * a * g⁻¹} : Set G) := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, MulAut.conj_symm_apply]
  change (g⁻¹ * x * g) * a = a * (g⁻¹ * x * g) ↔ x * (g * a * g⁻¹) = (g * a * g⁻¹) * x
  constructor <;> intro h
  · calc x * (g * a * g⁻¹) = g * ((g⁻¹ * x * g) * a) * g⁻¹ := by group
      _ = g * (a * (g⁻¹ * x * g)) * g⁻¹ := by rw [h]
      _ = (g * a * g⁻¹) * x := by group
  · calc (g⁻¹ * x * g) * a = g⁻¹ * (x * (g * a * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * a * g⁻¹) * x) * g := by rw [h]
      _ = a * (g⁻¹ * x * g) := by group

/-- **CA-group implies TI-centralizer (valid for all finite and infinite groups):**
if `1 ≠ x ∈ g C_G(a) g⁻¹ ∩ C_G(a) = C_G(g a g⁻¹) ∩ C_G(a)`, then
`C_G(a) = C_G(x) = C_G(g a g⁻¹)`. -/
theorem IsCAGroup.isTICentralizerGroup {G : Type*} [Group G] (hCA : IsCAGroup G) :
    IsTICentralizerGroup G := by
  have hle {u v : G} (hu : u ≠ 1) (hv : v ∈ Subgroup.centralizer ({u} : Set G)) :
      Subgroup.centralizer ({u} : Set G) ≤ Subgroup.centralizer ({v} : Set G) := fun z hz =>
    Subgroup.mem_centralizer_singleton_iff.mpr (hCA u hu z hz v hv)
  intro a ha g
  rw [map_conj_centralizer]
  rcases (Subgroup.centralizer ({g * a * g⁻¹} : Set G) ⊓
      Subgroup.centralizer ({a} : Set G)).bot_or_exists_ne_one with hbot | ⟨x, ⟨hxb, hxa⟩, hxne⟩
  · exact Or.inl hbot
  · right
    have hbx : g * a * g⁻¹ ∈ Subgroup.centralizer ({x} : Set G) :=
      Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_singleton_iff.mp hxb).symm
    exact inf_eq_right.mpr ((hle ha hxa).trans (hle hxne hbx))

private theorem IsTISubgroup.le_map_conj_of_ne_one {G : Type*} [Group G] {H : Subgroup G}
    (hTI : IsTISubgroup H) {g x : G} (hx : x ∈ Subgroup.map (MulAut.conj g).toMonoidHom H ⊓ H)
    (hxne : x ≠ 1) : H ≤ Subgroup.map (MulAut.conj g).toMonoidHom H := by
  rcases hTI g with hbot | heq
  · rw [hbot, Subgroup.mem_bot] at hx
    exact absurd hx hxne
  · exact inf_eq_right.mp heq

/-- **Bidirectional infinite-group TI normalizer step:** applying `IsTISubgroup H` at **both**
`g` and `g⁻¹` proves `g ∈ Subgroup.normalizer (H : Set G)` (aligned directly with Mathlib's
`Subgroup.normalizer`) without any finiteness assumption on `G` or `H`. -/
theorem IsTISubgroup.mem_normalizer_of_conj {G : Type*} [Group G] {H : Subgroup G}
    (hTI : IsTISubgroup H) {b g : G} (hb : b ∈ H) (hbne : b ≠ 1) (hgb : g * b * g⁻¹ ∈ H) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  have hxne : g * b * g⁻¹ ≠ 1 := fun hx =>
    hbne ((MulAut.conj g).map_eq_one_iff.mp hx)
  have hle_g := hTI.le_map_conj_of_ne_one (g := g)
    ⟨Subgroup.mem_map.mpr ⟨b, hb, rfl⟩, hgb⟩ hxne
  have hle_ginv := hTI.le_map_conj_of_ne_one (g := g⁻¹)
    ⟨Subgroup.mem_map_equiv.mpr (by simpa only [MulAut.conj_symm_apply, inv_inv] using hgb), hb⟩
    hbne
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have := Subgroup.mem_map_equiv.mp (hle_ginv hh)
    simpa only [SetLike.mem_coe, MulAut.conj_symm_apply, inv_inv] using this
  · intro hgh
    have := Subgroup.mem_map_equiv.mp (hle_g hgh)
    rw [MulAut.conj_symm_apply] at this
    simpa only [SetLike.mem_coe, show g⁻¹ * (g * h * g⁻¹) * g = h by group] using this

/-- **Lemma W4-TI (`m2-rd2` precision note):** in a `(1, 2, 2)` program separating `AND₃` via a
subgroup `H ≤ G`, no instruction of `y₁, y₂, y₃` itself can be constant (`gₜ = hₜ`), because
dropping such an own-variable step strictly lowers its read count (`0` for `y₁` or `≤ 1` for
`y₂, y₃`), immediately contradicting Lemma 1. (By contrast, dropping constant instructions coming
from *restricted external* variables preserves `(1, 2, 2)`.) -/
theorem not_eq_branches_of_separatesSubgroup_and3_profile_122 {G : Type*} [Group G]
    {w : MonoidProgram (Fin 3) Bool G} {H : Subgroup G}
    (hw : SeparatesSubgroup w H (andFn 3))
    (hc0 : readCount w 0 = 1) (hc1 : readCount w 1 = 2) (hc2 : readCount w 2 = 2) :
    ∀ I ∈ w.toList, I.select true ≠ I.select false := by
  intro I hI hconst
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hI
  let h : G := I.select false
  have hIeval (x : Fin 3 → Bool) : I.eval x = h := by
    cases hx : x I.var <;> simp [Instruction.eval, hx, h, hconst]
  let w' : MonoidProgram (Fin 3) Bool G :=
    FreeMonoid.ofList l1 * MonoidProgram.map (MulAut.conj h).toMonoidHom (FreeMonoid.ofList l2)
  have hweq (x : Fin 3 → Bool) : w.eval x = w'.eval x * h := by
    conv_lhs => rw [MonoidProgram.eval_eq_prod, hsplit]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hIeval, w',
      MonoidProgram.eval_mul, MonoidProgram.eval_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    simp only [MonoidProgram.eval_eq_prod]
    group
  have hw'_sep : SeparatesSubgroup (normalize w') H (andFn 3) := fun x => by
    have h1 := eval_eq_eval_normalize_mul w x
    rw [hweq x, hweq (fun _ => false), eval_eq_eval_normalize_mul w' x] at h1
    have hnorm : (normalize w').eval x = (normalize w).eval x :=
      mul_right_cancel (by simpa only [mul_assoc] using h1)
    rw [hnorm]
    exact separatesSubgroup_normalize hw 0 x
  have hrc (j : Fin 3) : readCount (normalize w') j + (if I.var = j then 1 else 0) =
      readCount w j := by
    rw [readCount_normalize, readCount_mul, readCount_map]
    simp only [readCount, hsplit, List.map_append, List.map_cons,
      List.count_append, List.count_cons, beq_iff_eq]
    omega
  have hr0 := hrc 0
  by_cases hv0 : I.var = 0
  · have := one_le_readCount_of_separatesSubgroup_andFn hw'_sep 0
    simp only [hv0, ↓reduceIte, hc0] at hr0
    omega
  · simp only [ite_eq_right hv0, hc0] at hr0
    have hvi : readCount (normalize w') I.var = 1 := by
      have hri := hrc I.var
      have hci : readCount w I.var = 2 := by
        match h : I.var with
        | 0 => exact absurd h hv0
        | 1 => exact hc1
        | 2 => exact hc2
      simp only [↓reduceIte, hci] at hri
      omega
    exact hv0 (subgroup_readOne_unique hw'_sep (by omega) hvi).symm

/-- Helper for Lemma W4-TI: once `p(1, 0), p(0, 1) ∈ N_G(H)` and `p(y) * q(y) ∈ H` for all `y`
with read-count totals `(2, 2)`, every split `(readCount p 0, readCount p 1) ∈ {0, 1, 2}²` forces
`p(1, 1) ∈ N_G(H)`. -/
private theorem eval_11_mem_normalizer_of_count_le_two {G : Type*} [Group G] {H : Subgroup G}
    {p q : MonoidProgram (Fin 2) Bool G} (hpN : IsNormalized p)
    (ha_sum : readCount p 0 + readCount q 0 = 2) (hb_sum : readCount p 1 + readCount q 1 = 2)
    (hpq_mem : ∀ y : Fin 2 → Bool, p.eval y * q.eval y ∈ H)
    (hnorm10 : p.eval ![true, false] ∈ Subgroup.normalizer (H : Set G))
    (hnorm01 : p.eval ![false, true] ∈ Subgroup.normalizer (H : Set G)) :
    p.eval ![true, true] ∈ Subgroup.normalizer (H : Set G) := by
  let NH := Subgroup.normalizer (H : Set G)
  have hH_le : ∀ h ∈ H, h ∈ NH := fun _ hh => Subgroup.le_normalizer hh
  have hfrom_q (y : Fin 2 → Bool) (hyN : p.eval y ∈ NH)
      (hqeq : q.eval ![true, true] = q.eval y) : p.eval ![true, true] ∈ NH :=
    (NH.mul_mem_cancel_right (hqeq ▸ (NH.mul_mem_cancel_left hyN).mp (hH_le _ (hpq_mem y)))).mp
      (hH_le _ (hpq_mem ![true, true]))
  have hcongr0 {r : MonoidProgram (Fin 2) Bool G} (h : readCount r 0 = 0) :
      r.eval ![true, true] = r.eval ![false, true] :=
    eval_congr_of_readCount_zero fun i hi => by fin_cases i <;> simp_all
  have hcongr1 {r : MonoidProgram (Fin 2) Bool G} (h : readCount r 1 = 0) :
      r.eval ![true, true] = r.eval ![true, false] :=
    eval_congr_of_readCount_zero fun i hi => by fin_cases i <;> simp_all
  by_cases ha0 : readCount p 0 = 0
  · exact hcongr0 ha0 ▸ hnorm01
  · by_cases hb0 : readCount p 1 = 0
    · exact hcongr1 hb0 ▸ hnorm10
    · by_cases hqa0 : readCount q 0 = 0
      · exact hfrom_q ![false, true] hnorm01 (hcongr0 hqa0)
      · by_cases hqb0 : readCount q 1 = 0
        · exact hfrom_q ![true, false] hnorm10 (hcongr1 hqb0)
        · rcases eval_11_of_isNormalized_count_one_one hpN (by omega) (by omega) with heq | heq
          · exact heq ▸ mul_mem hnorm10 hnorm01
          · exact heq ▸ mul_mem hnorm01 hnorm10

/-- **Lemma W4-TI (General `(1, 2, 2)` obstruction, finite or infinite `G`):** no `G`-program
with read-count profile `(1, 2, 2)` separates `AND₃` via a trivial-intersection subgroup `H ≤ G`
(any variable interleaving, any two-branch instructions, no finiteness assumption). -/
theorem not_separatesSubgroup_and3_of_ti_profile_122 {G : Type*} [Group G]
    {H : Subgroup G} (hTI : IsTISubgroup H)
    {w : MonoidProgram (Fin 3) Bool G} (hw : SeparatesSubgroup w H (andFn 3))
    (hc0 : readCount w 0 = 1) (hc1 : readCount w 1 = 2) (hc2 : readCount w 2 = 2) : False := by
  have hw0_sep := separatesSubgroup_normalize hw 0
  obtain ⟨p, q, b, hpN, _, heval_ins, hsum_rc⟩ :=
    splitNormalizedReadOne (isNormalized_normalize w) ((readCount_normalize w 0).trans hc0)
  have hpq_mem (y : Fin 2 → Bool) : p.eval y * q.eval y ∈ H := by
    have h0 := (hw0_sep ((0 : Fin 3).insertNth false y)).mpr <| by
      simp only [andFn, decide_eq_false_iff_not, not_forall]
      exact ⟨0, by simp⟩
    rw [heval_ins false y] at h0
    simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using h0
  have hconj_iff (y : Fin 2 → Bool) :
      p.eval y * b * (p.eval y)⁻¹ ∈ H ↔ andFn 2 y = false := by
    have h1 := hw0_sep ((0 : Fin 3).insertNth true y)
    have hrew : (normalize w).eval ((0 : Fin 3).insertNth true y) =
        (p.eval y * b * (p.eval y)⁻¹) * (p.eval y * q.eval y) := by
      rw [heval_ins true y]
      simp only [↓reduceIte]
      group
    rw [hrew, H.mul_mem_cancel_right (hpq_mem y), andFn_insertNth_true 0 y] at h1
    exact h1
  have hp00 : p.eval ![false, false] = 1 := by
    have heq : (![false, false] : Fin 2 → Bool) = fun _ => false :=
      funext fun i => by fin_cases i <;> rfl
    rw [heq]
    exact eval_allFalse_of_isNormalized hpN
  have hbH : b ∈ H := by
    simpa only [hp00, one_mul, inv_one, mul_one] using (hconj_iff ![false, false]).mpr (by decide)
  have h11_not : p.eval ![true, true] * b * (p.eval ![true, true])⁻¹ ∉ H := fun h => by
    have hfalse := (hconj_iff ![true, true]).mp h
    simp [andFn] at hfalse
  have hbne : b ≠ 1 := by
    intro hb1
    apply h11_not
    rw [hb1, mul_one, mul_inv_cancel]
    exact H.one_mem
  have ha_sum : readCount p 0 + readCount q 0 = 2 := by
    have h := hsum_rc 0
    rw [readCount_normalize] at h
    simpa using h.trans hc1
  have hb_sum : readCount p 1 + readCount q 1 = 2 := by
    have h := hsum_rc 1
    rw [readCount_normalize] at h
    simpa using h.trans hc2
  have hp11_norm := eval_11_mem_normalizer_of_count_le_two hpN ha_sum hb_sum hpq_mem
    (hTI.mem_normalizer_of_conj hbH hbne ((hconj_iff ![true, false]).mpr (by decide)))
    (hTI.mem_normalizer_of_conj hbH hbne ((hconj_iff ![false, true]).mpr (by decide)))
  exact h11_not ((Subgroup.mem_normalizer_iff.mp hp11_norm b).mp hbH)

/-- Consequence of Lemma W4-TI: if `u` separates `ANDₘ` via a TI subgroup `H ≤ G` and has some
variable of read count `1`, then at most one variable has read count `2`. -/
theorem ti_readTwo_unique_of_readOne {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hTI : IsTISubgroup H) (hu : SeparatesSubgroup u H (andFn m))
    {i1 i2 i3 : Fin m} (h1 : readCount u i1 = 1) (h2 : readCount u i2 = 2)
    (h3 : readCount u i3 = 2) : i2 = i3 := by
  by_contra h23
  have h12 : i1 ≠ i2 := fun h => by
    rw [h] at h1
    omega
  have h13 : i1 ≠ i3 := fun h => by
    rw [h] at h1
    omega
  let e : Fin 3 → Fin m := ![i1, i2, i3]
  have he : Function.Injective e := fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab h12 | exact absurd hab.symm h12
            | exact absurd hab h13 | exact absurd hab.symm h13
            | exact absurd hab h23 | exact absurd hab.symm h23
  let Q := restrictEmbed e u
  have hQsep := separatesSubgroup_restrictEmbed_andFn (by decide) he hu
  have hc0 : readCount Q 0 = 1 := by simpa [Q, e] using (readCount_restrictEmbed he u 0).trans h1
  have hc1 : readCount Q 1 = 2 := by simpa [Q, e] using (readCount_restrictEmbed he u 1).trans h2
  have hc2 : readCount Q 2 = 2 := by simpa [Q, e] using (readCount_restrictEmbed he u 2).trans h3
  exact not_separatesSubgroup_and3_of_ti_profile_122 hTI hQsep hc0 hc1 hc2

/-- Sum bound when a TI-separating program has a read-1 variable: `3 * m ≤ ∑ readCount + 3`. -/
private theorem ti_sum_readCount_of_exists_one {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hTI : IsTISubgroup H) (hu : SeparatesSubgroup u H (andFn m))
    (hex : ∃ j : Fin m, readCount u j = 1) :
    3 * m ≤ (∑ j : Fin m, readCount u j) + 3 := by
  obtain ⟨j1, hj1⟩ := hex
  have hcard1 := card_readCount_eq_one_le_one hu
  have hcard2 : (Finset.univ.filter fun j : Fin m => readCount u j = 2).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact ti_readTwo_unique_of_readOne hTI hu hj1 ha hb
  have hpt : ∀ j : Fin m,
      3 ≤ readCount u j +
        (if readCount u j = 1 then 2 else 0) +
        (if readCount u j = 2 then 1 else 0) := fun j => by
    have := one_le_readCount_of_separatesSubgroup_andFn hu j
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun j _ => hpt j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    at hsum
  omega

/-- Sum bound when a separating program has no read-1 variable: `2 * m ≤ ∑ readCount`. -/
private theorem sum_readCount_of_no_one {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m))
    (hno : ∀ j : Fin m, readCount u j ≠ 1) :
    2 * m ≤ ∑ j : Fin m, readCount u j := by
  have hpt : ∀ j : Fin m, 2 ≤ readCount u j := fun j => by
    have := one_le_readCount_of_separatesSubgroup_andFn hu j
    have := hno j
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun j _ => hpt j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum

/-- **Theorem W4b(1) (`q = 2 ⇒ |P| ≥ 6n - 10`):** in any (finite or infinite) TI-centralizer
group `G`, if `P` weakly decides `ANDₙ` (`n ≥ 4`) and has `2` variables of read count `2`, then
`6 * n - 10 ≤ P.toList.length`. -/
theorem six_mul_sub_ten_le_length_of_ti_q_eq_two {n : ℕ} (hn : 4 ≤ n)
    {G : Type*} [Group G] (hTI : IsTICentralizerGroup G)
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n))
    (hq : (Finset.univ.filter fun i : Fin n => readCount P i = 2).card = 2) :
    6 * n - 10 ≤ P.toList.length := by
  have hlt : 1 < (Finset.univ.filter fun i : Fin n => readCount P i = 2).card := by omega
  obtain ⟨i0, hi0, i1, hi1, hne⟩ := Finset.one_lt_card.mp hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hi1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨D⟩ := interior_exterior_duality (by omega) hP hi0
  obtain ⟨j1, hj1⟩ := Fin.exists_succAbove_eq hne.symm
  have hadd1 := D.readCount_add j1
  rw [hj1, hi1] at hadd1
  have hc1 : readCount D.interior j1 = 1 := by
    have := one_le_readCount_of_separatesSubgroup_andFn D.interior_sep j1
    have := one_le_readCount_of_separatesSubgroup_andFn D.exterior_sep j1
    omega
  have ho1 : readCount D.exterior j1 = 1 := by omega
  have hTIa := hTI D.a D.a_ne_one
  have hsc := ti_sum_readCount_of_exists_one hTIa D.interior_sep ⟨j1, hc1⟩
  have hso := ti_sum_readCount_of_exists_one hTIa D.exterior_sep ⟨j1, ho1⟩
  have hlen := D.length_eq hi0
  omega

/-- **Theorem W4b(2) (`q = 1 ⇒ |P| ≥ 4n - 2`):** in any (finite or infinite) TI-centralizer
group `G`, if `P` weakly decides `ANDₙ` (`n ≥ 4`) and reads some variable twice, then
`4 * n - 2 ≤ P.toList.length` (the `q = 1` lower bound from this case split, proved tight at
`n = 4` in `exact_min_length_and4_read2_a5`; note `4n - 2 ≤ 5n - 6 ≤ 6n - 10` for all `n ≥ 4`). -/
theorem four_mul_sub_two_le_length_of_ti_readCount_eq_two {n : ℕ} (hn : 4 ≤ n)
    {G : Type*} [Group G] (hTI : IsTICentralizerGroup G)
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n))
    (h2 : ∃ i : Fin n, readCount P i = 2) :
    4 * n - 2 ≤ P.toList.length := by
  obtain ⟨i0, hr0⟩ := h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨D⟩ := interior_exterior_duality (by omega) hP hr0
  have hTIa := hTI D.a D.a_ne_one
  have hlen := D.length_eq hr0
  have htwo (u : MonoidProgram (Fin m) Bool G)
      (hu : SeparatesSubgroup u (Subgroup.centralizer {D.a}) (andFn m)) :
      2 * m ≤ ∑ j : Fin m, readCount u j := by
    by_cases hex : ∃ j : Fin m, readCount u j = 1
    · have := ti_sum_readCount_of_exists_one hTIa hu hex
      omega
    · push Not at hex
      exact sum_readCount_of_no_one hu hex
  have hsc := htwo D.interior D.interior_sep
  have hso := htwo D.exterior D.exterior_sep
  omega

/-- Explicit `q = 1` corollary phrasing of Theorem W4b(2). -/
theorem four_mul_sub_two_le_length_of_ti_q_eq_one {n : ℕ} (hn : 4 ≤ n)
    {G : Type*} [Group G] (hTI : IsTICentralizerGroup G)
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n))
    (hq : (Finset.univ.filter fun i : Fin n => readCount P i = 2).card = 1) :
    4 * n - 2 ≤ P.toList.length := by
  have hpos : 0 < (Finset.univ.filter fun i : Fin n => readCount P i = 2).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact four_mul_sub_two_le_length_of_ti_readCount_eq_two hn hTI hP ⟨i, hi⟩

/-- **Theorem W4b(3) (`n = 4`, `min_i r_i = 2 ⇒ |P| ≥ 14`):** in every TI-centralizer group `G`,
no weak-decision `AND₄` program reading some variable twice has length below `14`. -/
theorem fourteen_le_length_of_ti_and4_readCount_eq_two {G : Type*} [Group G]
    (hTI : IsTICentralizerGroup G) {P : MonoidProgram (Fin 4) Bool G}
    (hP : WeakDecides P (andFn 4)) (h2 : ∃ i : Fin 4, readCount P i = 2) :
    14 ≤ P.toList.length :=
  four_mul_sub_two_le_length_of_ti_readCount_eq_two (by decide) hTI hP h2

end Cslib.BranchingPrograms.GroupAndDuality
