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

private theorem andFn_eq_false {n : ℕ} {x : Fin n → Bool} (i : Fin n) (hi : x i = false) :
    andFn n x = false :=
  decide_eq_false fun h => Bool.false_ne_true (hi.symm.trans (h i))

private theorem eval_allFalse_mem_of_separatesSubgroup {n : ℕ} {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} {H : Subgroup G}
    (hP : SeparatesSubgroup P H (andFn n)) (i0 : Fin n) :
    P.eval (fun _ => false) ∈ H :=
  (hP _).mpr (andFn_eq_false i0 rfl)

private theorem separatesSubgroup_normalize {n : ℕ} {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} {H : Subgroup G}
    (hP : SeparatesSubgroup P H (andFn n)) (i0 : Fin n) :
    SeparatesSubgroup (normalize P) H (andFn n) := fun x => by
  rw [← H.mul_mem_cancel_right (eval_allFalse_mem_of_separatesSubgroup hP i0),
    ← eval_eq_eval_normalize_mul, hP]

private theorem eval_eq_normalize_of_weakDecides {n : ℕ} {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n)) (i0 : Fin n)
    (x : Fin n → Bool) : P.eval x = (normalize P).eval x := by
  rw [eval_eq_eval_normalize_mul P x,
    Subgroup.mem_bot.mp (eval_allFalse_mem_of_separatesSubgroup
      ((weakDecides_iff_separatesSubgroup_bot P (andFn n)).mp hP) i0), mul_one]

private theorem andFn_insertNth_true {m : ℕ} (i0 : Fin (m + 1)) (y : Fin m → Bool) :
    andFn (m + 1) (i0.insertNth true y) = andFn m y := by
  simp only [andFn, decide_eq_decide]
  exact ⟨fun h j => by simpa using h (i0.succAbove j),
    fun h => i0.succAboveCases (by simp) fun j => by simpa using h j⟩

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
  have hcongr (z : Fin m → Bool) (b : Bool) :
      P.eval (i0.insertNth b z) = P.eval (extendTrue i0.succAbove z) :=
    eval_congr_of_readCount_zero fun i hi => by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ i0 from fun h => hi (h ▸ hc))
      rw [Fin.insertNth_apply_succAbove, extendTrue_apply i0.succAbove_right_injective]
  rw [hcongr y bit, eval_restrictEmbed i0.succAbove_right_injective P y,
    ← hcongr (fun _ => false) false,
    show i0.insertNth false (fun _ => false) = fun _ => false from
      funext (i0.succAboveCases (by simp) fun _ => by simp),
    eval_allFalse_of_isNormalized hN, mul_one]

/-- Split a list at the first occurrence of a coordinate `i` when its count is `k + 1`. -/
private theorem split_list_count_succ {ι α M : Type*} [DecidableEq ι] {k : ℕ}
    (l : List (Instruction ι α M)) (i : ι) (hc : (l.map Instruction.var).count i = k + 1) :
    ∃ l1 I l2, l = l1 ++ I :: l2 ∧ I.var = i ∧
      (l1.map Instruction.var).count i = 0 ∧ (l2.map Instruction.var).count i = k := by
  induction l with
  | nil => simp at hc
  | cons a rest ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq] at hc
    split_ifs at hc with ha
    · exact ⟨[], a, rest, rfl, ha, rfl, by omega⟩
    · obtain ⟨l1, I, l2, rfl, hI, h1, h2⟩ := ih hc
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
  refine ⟨restrictEmbed i0.succAbove P1, I1.select true, R,
    isNormalized_restrictEmbed _ _, hNR, hc2, fun bit y => ?_, fun j => ?_⟩
  · rw [MonoidProgram.eval_eq_prod, hsplit, List.map_append, List.map_cons, List.prod_append,
      List.prod_cons, ← MonoidProgram.eval_eq_prod (P := P1), ← MonoidProgram.eval_eq_prod (P := R),
      eval_insertNth_eq_restrictEmbed hN1 hc1,
      eval_instruction_insertNth hI1 (hN I1 (by simp [hsplit]))]
    group
  · rw [readCount_restrictEmbed i0.succAbove_right_injective]
    simp only [readCount, P1, R, hsplit, List.map_append, List.map_cons, List.count_append,
      List.count_cons, beq_iff_eq, hI1, ite_eq_right (Fin.succAbove_ne i0 j).symm]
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
  have heq : u.eval (fun _ => true) = u.eval (Function.update (fun _ => true) j false) :=
    eval_congr_of_readCount_zero fun i hi => by
      simp [show i ≠ j from fun h => hi (h ▸ (by omega : readCount u j = 0))]
  have hfalse := (hu (fun _ => true)).mp (heq.symm ▸ (hu _).mpr (andFn_eq_false j (by simp)))
  simp [andFn] at hfalse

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
    have hf0 : I0.select false = 1 := hpN I0 (hpl ▸ List.mem_cons_self)
    have hf1 : I1.select false = 1 := hpN I1 (hpl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [MonoidProgram.eval_eq_prod, hpl, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Instruction.eval]
    match h0 : I0.var, h1 : I1.var with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => simp [readCount, hpl, h0, h1] at hc0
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
  have he : Function.Injective ![i, j] := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all
  have hQsep := separatesSubgroup_restrictEmbed_andFn (by decide) he hu
  have h11 : (restrictEmbed ![i, j] u).eval ![true, true] ∉ H := fun h => by
    simpa [andFn] using (hQsep _).mp h
  exact (eval_11_of_isNormalized_count_one_one (isNormalized_restrictEmbed _ u)
    (by simpa using (readCount_restrictEmbed he u 0).trans hi)
    (by simpa using (readCount_restrictEmbed he u 1).trans hj)).elim
    (fun h => h11 (h ▸ H.mul_mem ((hQsep _).mpr (by decide)) ((hQsep _).mpr (by decide))))
    (fun h => h11 (h ▸ H.mul_mem ((hQsep _).mpr (by decide)) ((hQsep _).mpr (by decide))))

/-- Cardinality form of Lemma 1: at most one variable has read count `1`. -/
theorem card_readCount_eq_one_le_one {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m)) :
    (Finset.univ.filter fun j : Fin m => readCount u j = 1).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ hi _ hj =>
    subgroup_readOne_unique hu (mem_filter.mp hi).2 (mem_filter.mp hj).2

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
  rw [← sum_readCount_eq_length, Fin.sum_univ_succAbove _ i0, hr0, add_assoc,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => (D.readCount_add j).symm]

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
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right <| by
    simpa only [hNeval, heval_ins, eval_allFalse_of_isNormalized hu1N,
      eval_allFalse_of_isNormalized hu2N, eval_allFalse_of_isNormalized hu3N,
      ↓reduceIte, one_mul, mul_one] using
      (hP (i0.insertNth true (fun _ => false))).mpr
        (andFn_eq_false (i0.succAbove ⟨0, hm⟩) (by simp))
  have hprod0 (y : Fin m → Bool) : u1.eval y * u2.eval y * u3.eval y = 1 := by
    simpa only [hNeval, heval_ins, Bool.false_eq_true, ↓reduceIte, mul_one] using
      (hP (i0.insertNth false y)).mpr (andFn_eq_false i0 (by simp))
  let uOut : MonoidProgram (Fin m) Bool G := u1.inv * u3.inv
  have heval_eq (y : Fin m → Bool) : u2.eval y = uOut.eval y := by
    simp only [uOut, MonoidProgram.eval_mul, MonoidProgram.eval_inv, eq_mul_inv_iff_mul_eq]
    exact eq_inv_of_mul_eq_one_right ((mul_assoc _ _ _).symm.trans (hprod0 y))
  have hsep2 : SeparatesSubgroup u2 (Subgroup.centralizer {a}) (andFn m) := fun y => by
    have h1y := hP (i0.insertNth true y)
    rw [show P.eval (i0.insertNth true y) = u1.eval y * ⁅a, u2.eval y⁆ * (u1.eval y)⁻¹ by
        rw [hNeval, heval_ins, hb,
          show u3.eval y = (u2.eval y)⁻¹ * (u1.eval y)⁻¹ from
            (eq_inv_of_mul_eq_one_right (hprod0 y)).trans (mul_inv_rev _ _),
          commutatorElement_def]
        simp only [↓reduceIte]
        group,
      andFn_insertNth_true, ← MulAut.conj_apply, (MulAut.conj (u1.eval y)).map_eq_one_iff,
      commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1y
    simpa only [Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy] using
      eq_comm.trans h1y
  have ha_ne : a ≠ 1 := fun h => by
    simpa [andFn] using (hsep2 (fun _ => true)).mp
      (h ▸ Subgroup.mem_centralizer_singleton_iff.mpr (Commute.one_right _))
  refine ⟨⟨a, u2, uOut, ha_ne, heval_eq, hsep2, fun y => heval_eq y ▸ hsep2 y, fun j => ?_⟩⟩
  have := (readCount_normalize P _).symm.trans (hrc1 j).symm
  have := hrc2 j
  simp only [uOut, readCount_mul, readCount_inv]
  omega

/-! ### Theorem W4a (gated on Cook & Mertz CCC 2022) -/

/-- **Theorem W4a(1) (gated on [CookMertz2022]):** if `P` weakly decides `ANDₙ` (`n ≥ 2`) over
any (finite or infinite) group `G`, every variable is read at least twice. -/
theorem two_le_readCount_of_weakDecides_andFn {n : ℕ} (hn : 2 ≤ n) {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n)) (i0 : Fin n) :
    2 ≤ readCount P i0 := by
  have h1 := one_le_readCount_of_separatesSubgroup_andFn
    ((weakDecides_iff_separatesSubgroup_bot P (andFn n)).mp hP) i0
  by_contra hlt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hNeval := eval_eq_normalize_of_weakDecides hP i0
  obtain ⟨p, q, b, hpN, hqN, heval_ins, _⟩ := splitNormalizedReadOne (isNormalized_normalize P)
    ((readCount_normalize P i0).trans (by omega : readCount P i0 = 1))
  have hb1 : b = 1 := by
    simpa only [hNeval, heval_ins, eval_allFalse_of_isNormalized hpN,
      eval_allFalse_of_isNormalized hqN, ↓reduceIte, one_mul, mul_one] using
      (hP (i0.insertNth true (fun _ => false))).mpr
        (andFn_eq_false (i0.succAbove ⟨0, by omega⟩) (by simp))
  have h11 : P.eval (i0.insertNth true (fun _ => true)) = 1 := by
    simpa only [hNeval, heval_ins, hb1, ↓reduceIte, Bool.false_eq_true] using
      (hP (i0.insertNth false (fun _ => true))).mpr (andFn_eq_false i0 (by simp))
  have hf := (andFn_insertNth_true i0 _).symm.trans ((hP _).mp h11)
  simp [andFn] at hf

/-- Helper: sum lower bound `2 * m ≤ (∑ j : Fin m, readCount u j) + 1` from Lemma 1. -/
private theorem two_mul_sub_one_le_sum_readCount {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m)) :
    2 * m ≤ (∑ j : Fin m, readCount u j) + 1 := by
  have hcard := card_readCount_eq_one_le_one hu
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun j _ =>
    show 2 ≤ readCount u j + if readCount u j = 1 then 1 else 0 by
      have := one_le_readCount_of_separatesSubgroup_andFn hu j
      split_ifs <;> omega
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib, sum_ite,
    mul_one] at hsum
  omega

/-- At most `2` variables have read count `2` in any weak-decision program for `ANDₙ` (`n ≥ 2`). -/
theorem card_readCount_eq_two_le_two {n : ℕ} (hn : 2 ≤ n) {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n)) :
    (Finset.univ.filter fun i : Fin n => readCount P i = 2).card ≤ 2 := by
  by_cases h2 : n = 2
  · exact h2 ▸ (Finset.card_filter_le _ _).trans (by simp)
  · by_cases hex : ∃ i0 : Fin n, readCount P i0 = 2
    · obtain ⟨i0, hr0⟩ := hex
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨D⟩ := interior_exterior_duality (by omega) hP hr0
      let S := (univ.filter fun j : Fin m => readCount D.interior j = 1).image i0.succAbove
      have hsub : (univ.filter fun i : Fin (m + 1) => readCount P i = 2) ⊆ insert i0 S :=
        fun i => i0.succAboveCases (fun _ => mem_insert_self _ _) (fun j hi =>
          mem_insert_of_mem <| mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by
            have := (mem_filter.mp hi).2
            have := D.readCount_add j
            have := one_le_readCount_of_separatesSubgroup_andFn D.interior_sep j
            have := one_le_readCount_of_separatesSubgroup_andFn D.exterior_sep j
            omega⟩, rfl⟩) i
      have hcard1 := card_readCount_eq_one_le_one D.interior_sep
      finset_card [hsub, hcard1]
    · simp [Finset.filter_eq_empty_iff.mpr fun i _ hi => hex ⟨i, hi⟩]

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
    have := two_le_readCount_of_weakDecides_andFn (by decide) hP 0
    have := two_le_readCount_of_weakDecides_andFn (by decide) hP 1
    omega
  · obtain ⟨i0, hr0⟩ := h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨D⟩ := interior_exterior_duality (by omega) hP hr0
    have := two_mul_sub_one_le_sum_readCount D.interior_sep
    have := two_mul_sub_one_le_sum_readCount D.exterior_sep
    have := D.length_eq hr0
    omega

private theorem three_mul_le_length_of_no_readCount_eq_two {n : ℕ} (hn : 2 ≤ n)
    {G : Type*} [Group G] {P : MonoidProgram (Fin n) Bool G}
    (hP : WeakDecides P (andFn n)) (hno : ∀ i : Fin n, readCount P i ≠ 2) :
    3 * n ≤ P.toList.length := by
  rw [← sum_readCount_eq_length]
  simpa [mul_comm] using Finset.card_nsmul_le_sum (s := (univ : Finset (Fin n)))
    (f := readCount P) 3 fun i _ =>
      Nat.lt_of_le_of_ne (two_le_readCount_of_weakDecides_andFn hn hP i) (hno i).symm

/-- **Theorem W4a(3a) (gated on [CookMertz2022]):** every group program weakly deciding `AND₃`
has length at least `8`. -/
theorem eight_le_length_of_weakDecides_and3 {G : Type*} [Group G]
    {P : MonoidProgram (Fin 3) Bool G} (hP : WeakDecides P (andFn 3)) :
    8 ≤ P.toList.length := by
  by_cases h2 : ∃ i : Fin 3, readCount P i = 2
  · exact four_mul_sub_four_le_length_of_readCount_eq_two (by decide) hP h2
  · exact Nat.le_of_succ_le
      (three_mul_le_length_of_no_readCount_eq_two (by decide) hP (not_exists.mp h2))

/-- **Theorem W4a(4) (Universal linear bound, gated on [CookMertz2022]):** for all `n ≥ 4` and any
finite or infinite group `G`, every program weakly deciding `ANDₙ` has length at least `3 * n`. -/
theorem three_mul_le_length_of_weakDecides_andFn {n : ℕ} (hn : 4 ≤ n)
    {G : Type*} [Group G] {P : MonoidProgram (Fin n) Bool G}
    (hP : WeakDecides P (andFn n)) :
    3 * n ≤ P.toList.length := by
  by_cases h2 : ∃ i : Fin n, readCount P i = 2
  · have := four_mul_sub_four_le_length_of_readCount_eq_two (by omega) hP h2
    omega
  · exact three_mul_le_length_of_no_readCount_eq_two (by omega) hP (not_exists.mp h2)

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
    Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy, Commute, SemiconjBy,
    ← (MulAut.conj g).injective.eq_iff, map_mul, map_mul, MulEquiv.apply_symm_apply]
  rfl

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
  · exact Or.inr <| inf_eq_right.mpr <| (hle ha hxa).trans <| hle hxne <|
      Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_singleton_iff.mp hxb).symm

private theorem IsTISubgroup.le_map_conj_of_ne_one {G : Type*} [Group G] {H : Subgroup G}
    (hTI : IsTISubgroup H) {g x : G} (hx : x ∈ Subgroup.map (MulAut.conj g).toMonoidHom H ⊓ H)
    (hxne : x ≠ 1) : H ≤ Subgroup.map (MulAut.conj g).toMonoidHom H :=
  (hTI g).elim (fun hbot => absurd (Subgroup.mem_bot.mp (hbot ▸ hx)) hxne) inf_eq_right.mp

/-- **Bidirectional infinite-group TI normalizer step:** applying `IsTISubgroup H` at **both**
`g` and `g⁻¹` proves `g ∈ Subgroup.normalizer (H : Set G)` (aligned directly with Mathlib's
`Subgroup.normalizer`) without any finiteness assumption on `G` or `H`. -/
theorem IsTISubgroup.mem_normalizer_of_conj {G : Type*} [Group G] {H : Subgroup G}
    (hTI : IsTISubgroup H) {b g : G} (hb : b ∈ H) (hbne : b ≠ 1) (hgb : g * b * g⁻¹ ∈ H) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  have hle_g := hTI.le_map_conj_of_ne_one (g := g) ⟨Subgroup.mem_map.mpr ⟨b, hb, rfl⟩, hgb⟩
    fun hx => hbne ((MulAut.conj g).map_eq_one_iff.mp hx)
  have hle_ginv := hTI.le_map_conj_of_ne_one (g := g⁻¹)
    ⟨Subgroup.mem_map_equiv.mpr (by simpa only [MulAut.conj_symm_apply, inv_inv] using hgb), hb⟩
    hbne
  refine Subgroup.mem_normalizer_iff.mpr fun h => ⟨fun hh => ?_, fun hgh => ?_⟩
  · simpa only [SetLike.mem_coe, MulAut.conj_symm_apply, inv_inv] using
      Subgroup.mem_map_equiv.mp (hle_ginv hh)
  · simpa only [SetLike.mem_coe, MulAut.conj_symm_apply, mul_assoc, inv_mul_cancel_left,
      inv_mul_cancel, mul_one] using Subgroup.mem_map_equiv.mp (hle_g hgh)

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
  let w' : MonoidProgram (Fin 3) Bool G :=
    FreeMonoid.ofList l1 * MonoidProgram.map (MulAut.conj h).toMonoidHom (FreeMonoid.ofList l2)
  have hweq (x : Fin 3 → Bool) : w.eval x = w'.eval x * h := by
    conv_lhs => rw [MonoidProgram.eval_eq_prod, hsplit]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      show I.eval x = h by cases hx : x I.var <;> simp [Instruction.eval, hx, h, hconst], w',
      MonoidProgram.eval_mul, MonoidProgram.eval_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    simp only [MonoidProgram.eval_eq_prod]
    group
  have hw'_sep : SeparatesSubgroup (normalize w') H (andFn 3) := fun x => by
    have h1 := eval_eq_eval_normalize_mul w x
    rw [hweq x, hweq (fun _ => false), eval_eq_eval_normalize_mul w' x, mul_assoc] at h1
    exact mul_right_cancel h1 ▸ separatesSubgroup_normalize hw 0 x
  have hrc (j : Fin 3) : readCount (normalize w') j + (if I.var = j then 1 else 0) =
      readCount w j := by
    rw [readCount_normalize, readCount_mul, readCount_map]
    simp only [readCount, hsplit, List.map_append, List.map_cons,
      List.count_append, List.count_cons, beq_iff_eq]
    omega
  have hr0 := hrc 0
  have hge0 := one_le_readCount_of_separatesSubgroup_andFn hw'_sep 0
  by_cases hv0 : I.var = 0
  · simp only [hv0, ↓reduceIte, hc0] at hr0
    omega
  · have hri := hrc I.var
    have hci : readCount w I.var = 2 := by
      rcases (show I.var = 1 ∨ I.var = 2 by grind) with h | h <;> simp [h, hc1, hc2]
    simp only [ite_eq_right hv0, hc0, ↓reduceIte, hci] at hr0 hri
    exact hv0 (subgroup_readOne_unique hw'_sep (by omega) (by omega)).symm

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
  have hfrom_q (y : Fin 2 → Bool) (hyN : p.eval y ∈ NH)
      (hqeq : q.eval ![true, true] = q.eval y) : p.eval ![true, true] ∈ NH :=
    (NH.mul_mem_cancel_right (hqeq ▸ (NH.mul_mem_cancel_left hyN).mp
      (Subgroup.le_normalizer (hpq_mem y)))).mp (Subgroup.le_normalizer (hpq_mem ![true, true]))
  have hcongr (j : Fin 2) {r : MonoidProgram (Fin 2) Bool G} (h : readCount r j = 0)
      (y : Fin 2 → Bool) (hy : ∀ i, i ≠ j → y i = true) : r.eval ![true, true] = r.eval y :=
    eval_congr_of_readCount_zero fun i hi => by
      rw [hy i fun h' => hi (h' ▸ h)]
      fin_cases i <;> rfl
  by_cases ha0 : readCount p 0 = 0
  · exact hcongr 0 ha0 ![false, true] (by decide) ▸ hnorm01
  · by_cases hb0 : readCount p 1 = 0
    · exact hcongr 1 hb0 ![true, false] (by decide) ▸ hnorm10
    · by_cases hqa0 : readCount q 0 = 0
      · exact hfrom_q ![false, true] hnorm01 (hcongr 0 hqa0 ![false, true] (by decide))
      · by_cases hqb0 : readCount q 1 = 0
        · exact hfrom_q ![true, false] hnorm10 (hcongr 1 hqb0 ![true, false] (by decide))
        · exact (eval_11_of_isNormalized_count_one_one hpN (by omega) (by omega)).elim
            (· ▸ mul_mem hnorm10 hnorm01) (· ▸ mul_mem hnorm01 hnorm10)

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
    simpa only [heval_ins false y, Bool.false_eq_true, ↓reduceIte, mul_one] using
      (hw0_sep ((0 : Fin 3).insertNth false y)).mpr (andFn_eq_false 0 (by simp))
  have hconj_iff (y : Fin 2 → Bool) :
      p.eval y * b * (p.eval y)⁻¹ ∈ H ↔ andFn 2 y = false := by
    have h1 := hw0_sep ((0 : Fin 3).insertNth true y)
    rwa [show (normalize w).eval ((0 : Fin 3).insertNth true y) =
        (p.eval y * b * (p.eval y)⁻¹) * (p.eval y * q.eval y) by
        rw [heval_ins true y, ite_eq_left rfl]
        group,
      H.mul_mem_cancel_right (hpq_mem y), andFn_insertNth_true] at h1
  have hbH : b ∈ H := by
    simpa only [show p.eval ![false, false] = 1 from
      (congrArg p.eval (funext fun i => by fin_cases i <;> rfl)).trans
        (eval_allFalse_of_isNormalized hpN), one_mul, inv_one, mul_one] using
      (hconj_iff ![false, false]).mpr (by decide)
  have h11_not : p.eval ![true, true] * b * (p.eval ![true, true])⁻¹ ∉ H := fun h => by
    simpa [andFn] using (hconj_iff ![true, true]).mp h
  have hbne : b ≠ 1 := fun hb1 =>
    h11_not (by simpa only [hb1, mul_one, mul_inv_cancel] using H.one_mem)
  simp only [readCount_normalize] at hsum_rc
  exact h11_not ((Subgroup.mem_normalizer_iff.mp
    (eval_11_mem_normalizer_of_count_le_two hpN ((hsum_rc 0).trans hc1) ((hsum_rc 1).trans hc2)
      hpq_mem
      (hTI.mem_normalizer_of_conj hbH hbne ((hconj_iff ![true, false]).mpr (by decide)))
      (hTI.mem_normalizer_of_conj hbH hbne ((hconj_iff ![false, true]).mpr (by decide)))) b).mp hbH)

/-- Consequence of Lemma W4-TI: if `u` separates `ANDₘ` via a TI subgroup `H ≤ G` and has some
variable of read count `1`, then at most one variable has read count `2`. -/
theorem ti_readTwo_unique_of_readOne {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hTI : IsTISubgroup H) (hu : SeparatesSubgroup u H (andFn m))
    {i1 i2 i3 : Fin m} (h1 : readCount u i1 = 1) (h2 : readCount u i2 = 2)
    (h3 : readCount u i3 = 2) : i2 = i3 := by
  by_contra h23
  have he : Function.Injective ![i1, i2, i3] := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all
  exact not_separatesSubgroup_and3_of_ti_profile_122 hTI
    (separatesSubgroup_restrictEmbed_andFn (by decide) he hu)
    (by simpa using (readCount_restrictEmbed he u 0).trans h1)
    (by simpa using (readCount_restrictEmbed he u 1).trans h2)
    (by simpa using (readCount_restrictEmbed he u 2).trans h3)

/-- Sum bound when a TI-separating program has a read-1 variable: `3 * m ≤ ∑ readCount + 3`. -/
private theorem ti_sum_readCount_of_exists_one {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hTI : IsTISubgroup H) (hu : SeparatesSubgroup u H (andFn m))
    (hex : ∃ j : Fin m, readCount u j = 1) :
    3 * m ≤ (∑ j : Fin m, readCount u j) + 3 := by
  obtain ⟨j1, hj1⟩ := hex
  have hcard1 := card_readCount_eq_one_le_one hu
  have hcard2 : (univ.filter fun j : Fin m => readCount u j = 2).card ≤ 1 :=
    card_le_one.mpr fun _ ha _ hb =>
      ti_readTwo_unique_of_readOne hTI hu hj1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hsum := sum_le_sum (s := (univ : Finset (Fin m))) fun j _ =>
    show 3 ≤ readCount u j + (if readCount u j = 1 then 2 else 0) +
      (if readCount u j = 2 then 1 else 0) by
      have := one_le_readCount_of_separatesSubgroup_andFn hu j
      split_ifs <;> omega
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib, sum_ite,
    mul_one] at hsum
  omega

/-- Sum bound when a separating program has no read-1 variable: `2 * m ≤ ∑ readCount`. -/
private theorem sum_readCount_of_no_one {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m))
    (hno : ∀ j : Fin m, readCount u j ≠ 1) :
    2 * m ≤ ∑ j : Fin m, readCount u j := by
  simpa [mul_comm] using Finset.card_nsmul_le_sum (s := (univ : Finset (Fin m)))
    (f := readCount u) 2 fun j _ =>
      Nat.lt_of_le_of_ne (one_le_readCount_of_separatesSubgroup_andFn hu j) (hno j).symm

/-- **Theorem W4b(1) (`q = 2 ⇒ |P| ≥ 6n - 10`):** in any (finite or infinite) TI-centralizer
group `G`, if `P` weakly decides `ANDₙ` (`n ≥ 4`) and has `2` variables of read count `2`, then
`6 * n - 10 ≤ P.toList.length`. -/
theorem six_mul_sub_ten_le_length_of_ti_q_eq_two {n : ℕ} (hn : 4 ≤ n)
    {G : Type*} [Group G] (hTI : IsTICentralizerGroup G)
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n))
    (hq : (Finset.univ.filter fun i : Fin n => readCount P i = 2).card = 2) :
    6 * n - 10 ≤ P.toList.length := by
  obtain ⟨i0, hi0, i1, hi1, hne⟩ := Finset.one_lt_card.mp (hq.symm ▸ (by decide : 1 < 2))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨D⟩ := interior_exterior_duality (by omega) hP (mem_filter.mp hi0).2
  obtain ⟨j1, hj1⟩ := Fin.exists_succAbove_eq hne.symm
  have hadd1 := (D.readCount_add j1).trans (hj1 ▸ (mem_filter.mp hi1).2)
  have := one_le_readCount_of_separatesSubgroup_andFn D.interior_sep j1
  have := one_le_readCount_of_separatesSubgroup_andFn D.exterior_sep j1
  have := ti_sum_readCount_of_exists_one (hTI D.a D.a_ne_one) D.interior_sep ⟨j1, by omega⟩
  have := ti_sum_readCount_of_exists_one (hTI D.a D.a_ne_one) D.exterior_sep ⟨j1, by omega⟩
  have := D.length_eq (mem_filter.mp hi0).2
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
  have htwo (u : MonoidProgram (Fin m) Bool G)
      (hu : SeparatesSubgroup u (Subgroup.centralizer {D.a}) (andFn m)) :
      2 * m ≤ ∑ j : Fin m, readCount u j := by
    by_cases hex : ∃ j : Fin m, readCount u j = 1
    · have := ti_sum_readCount_of_exists_one (hTI D.a D.a_ne_one) hu hex
      omega
    · exact sum_readCount_of_no_one hu (not_exists.mp hex)
  have := htwo D.interior D.interior_sep
  have := htwo D.exterior D.exterior_sep
  have := D.length_eq hr0
  omega

/-- Explicit `q = 1` corollary phrasing of Theorem W4b(2). -/
theorem four_mul_sub_two_le_length_of_ti_q_eq_one {n : ℕ} (hn : 4 ≤ n)
    {G : Type*} [Group G] (hTI : IsTICentralizerGroup G)
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n))
    (hq : (Finset.univ.filter fun i : Fin n => readCount P i = 2).card = 1) :
    4 * n - 2 ≤ P.toList.length := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (hq.symm ▸ (by decide : 0 < 1))
  exact four_mul_sub_two_le_length_of_ti_readCount_eq_two hn hTI hP ⟨i, (mem_filter.mp hi).2⟩

/-- **Theorem W4b(3) (`n = 4`, `min_i r_i = 2 ⇒ |P| ≥ 14`):** in every TI-centralizer group `G`,
no weak-decision `AND₄` program reading some variable twice has length below `14`. -/
theorem fourteen_le_length_of_ti_and4_readCount_eq_two {G : Type*} [Group G]
    (hTI : IsTICentralizerGroup G) {P : MonoidProgram (Fin 4) Bool G}
    (hP : WeakDecides P (andFn 4)) (h2 : ∃ i : Fin 4, readCount P i = 2) :
    14 ≤ P.toList.length :=
  four_mul_sub_two_le_length_of_ti_readCount_eq_two (by decide) hTI hP h2

end Cslib.BranchingPrograms.GroupAndDuality
