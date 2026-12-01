/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.PCR
public import CslibFrontier.Logics.Propositional.Pigeonhole.Variants
public import Mathlib.Data.Set.Card

import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Axioms
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
import Mathlib.Data.Fintype.Sum

/-!
# Row axioms used in functional pigeonhole refutations

For both twin-variable encodings of functional PHP, a polynomial calculus refutation
contains row axioms for more pigeons than there are holes. Otherwise one can inject just
those pigeons into the holes, leaving every other row empty. This assignment satisfies all
inputs occurring in the proof.

Placing every pigeon in one fixed hole also forces a collision axiom from that column
to occur. For positive `n`, the used rows and one collision per column are distinct nonzero
lines, so their supports contribute at least `2 * n + 1` monomials to `PC.size`. For zero
holes, every row polynomial equals `1`, and its occurrence contributes one monomial.
These bounds are original to this development.

## Main results

* `lt_card_usedRows_of_isProof_functionalPigeonhole` and
  `lt_card_usedRows_of_isProof_algFPHPWithTwins` count the pigeons whose row axioms appear in a
  refutation.
* `two_mul_add_one_le_size_of_isProof_functionalPigeonhole` and
  `two_mul_add_one_le_size_of_isProof_algFPHPWithTwins` bound the total monomial count.
-/

namespace Cslib.Logic.PL.Algebraic

open MvPolynomial

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- Place each pigeon in its specified hole, leaving its entire row false for `none`. -/
private def placementBits (f : Fin m → Option (Fin n)) (v : Fin m × Fin n) : Bool :=
  decide (f v.1 = some v.2)

private noncomputable def placementEval (f : Fin m → Option (Fin n)) :
    MvPolynomial (Literal (Fin m × Fin n)) R →+* R :=
  eval (Literal.toPolyAssignment R (placementBits f))

private theorem placementEval_pos (f : Fin m → Option (Fin n)) (i : Fin m) (j : Fin n) :
    placementEval (R := R) f (X ((i, j), true)) = if f i = some j then 1 else 0 := by
  by_cases h : f i = some j <;> simp [placementEval, placementBits, h]

private theorem placementEval_neg (f : Fin m → Option (Fin n)) (i : Fin m) (j : Fin n) :
    placementEval (R := R) f (X ((i, j), false)) = if f i = some j then 0 else 1 := by
  by_cases h : f i = some j <;> simp [placementEval, placementBits, h]

private theorem placementEval_prod (f : Fin m → Option (Fin n)) (i : Fin m) :
    placementEval (R := R) f (∏ j : Fin n, X ((i, j), false)) =
      if f i = none then 1 else 0 := by
  rw [map_prod]
  simp only [placementEval_neg]
  cases hi : f i with
  | none => simp
  | some k => exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

private theorem placementEval_linear (f : Fin m → Option (Fin n)) (i : Fin m) :
    placementEval (R := R) f (sumEqOnePoly Finset.univ (fun j : Fin n => ((i, j), true))) =
      if f i = none then 1 else 0 := by
  cases hi : f i <;> simp [placementEval, Literal.toPolyAssignment, placementBits, hi]

private theorem placementEval_collision_ne_zero_iff [Nontrivial R]
    (f : Fin m → Option (Fin n)) (i k : Fin m) (j l : Fin n) :
    placementEval (R := R) f (X ((i, j), true) * X ((k, l), true)) ≠ 0 ↔
      f i = some j ∧ f k = some l := by
  by_cases hi : f i = some j <;> by_cases hk : f k = some l <;> simp [placementEval_pos, *]

/-- Each distinct nonzero line contributes at least one supported monomial. -/
private theorem card_le_size_of_injective {ι V K : Type*} [Fintype ι] [CommSemiring K]
    {ps : List (MvPolynomial V K)} {line : ι → MvPolynomial V K} (hinj : Function.Injective line)
    (hmem : ∀ i, line i ∈ ps) (hne : ∀ i, line i ≠ 0) : Fintype.card ι ≤ PC.size ps := by
  classical
  let e : ι ↪ MvPolynomial V K := ⟨line, hinj⟩
  calc
    Fintype.card ι = ∑ _ : ι, 1 := by simp
    _ ≤ ∑ i : ι, (line i).support.card := Finset.sum_le_sum fun i _ =>
      Finset.one_le_card.mpr (support_nonempty.mpr (hne i))
    _ = ∑ p ∈ Finset.univ.map e, p.support.card := by simp [e]
    _ ≤ PC.size ps := PC.sum_support_card_le_size _ fun p hp => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
      exact hmem i

variable [Nontrivial R] {F ls : List (MvPolynomial (Literal (Fin m × Fin n)) R)}
  {row : Fin m → MvPolynomial (Literal (Fin m × Fin n)) R}

section Rows

variable (hF : ∀ {p}, p ∈ F → (∃ i, p = row i) ∨ IsFPHPSharedAxiom m n R p)
  (hrow : ∀ (f : Fin m → Option (Fin n)) (i : Fin m),
    placementEval (R := R) f (row i) = if f i = none then 1 else 0)
  (h : PC.IsProof F ls) (h1 : 1 ∈ ls)

include hF hrow h h1

/-- A partial placement violates a used row axiom or a used collision in an occupied column. -/
private theorem unplaced_or_collision (f : Fin m → Option (Fin n)) :
    (∃ i, row i ∈ ls ∧ f i = none) ∨
      ∃ i k j, i < k ∧ f i = some j ∧ f k = some j ∧
        X ((i, j), true) * X ((k, j), true) ∈ ls := by
  obtain ⟨p, hp, hmem, hbad⟩ := h.exists_mem_input_eval_ne_zero h1
    (Literal.toPolyAssignment R (placementBits f))
  change placementEval f p ≠ 0 at hbad
  rcases hF hp with ⟨i, rfl⟩ | hshared
  · refine .inl ⟨i, hmem, ?_⟩
    by_contra hsome
    exact hbad (by simp [hrow, hsome])
  rcases hshared with ⟨i, j, k, hjk, rfl⟩ | ⟨i, k, j, hik, rfl⟩ | hpcr
  · obtain ⟨hj, hk⟩ := (placementEval_collision_ne_zero_iff f i i j k).mp hbad
    exact (hjk.ne (Option.some.inj (hj.symm.trans hk))).elim
  · obtain ⟨hi, hk⟩ := (placementEval_collision_ne_zero_iff f i k j j).mp hbad
    exact .inr ⟨i, k, j, hik, hi, hk, hmem⟩
  · exact (hbad (PCR.eval_eq_zero_of_mem_axioms (placementBits f) hpcr)).elim

private theorem lt_card_usedRows : n < {i : Fin m | row i ∈ ls}.ncard := by
  classical
  let rows : Set (Fin m) := {i | row i ∈ ls}
  let _ := Fintype.ofFinite ↥rows
  by_contra! hcard
  obtain ⟨e⟩ : Nonempty (↥rows ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [rows] using hcard)
  let f (i : Fin m) := if hi : i ∈ rows then some (e ⟨i, hi⟩) else none
  rcases unplaced_or_collision hF hrow h h1 f with ⟨i, hi, hf⟩ | ⟨i, k, j, hik, hi, hk, _⟩
  · have him : i ∈ rows := hi
    simp [f, him] at hf
  · by_cases him : i ∈ rows
    · by_cases hkm : k ∈ rows
      · exact hik.ne (by simpa [f, him, hkm] using hi.trans hk.symm)
      · simp [f, hkm] at hk
    · simp [f, him] at hi

private theorem two_mul_add_one_le_size : 2 * n + 1 ≤ PC.size ls := by
  classical
  by_cases hn : n = 0
  · simpa [hn, support_one] using
      PC.sum_support_card_le_size (ls := ls) {1} (by simpa using h1)
  let rows : Set (Fin m) := {i | row i ∈ ls}
  let _ := Fintype.ofFinite ↥rows
  have hcount : n < rows.ncard := lt_card_usedRows hF hrow h h1
  let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hinj : Function.Injective row := by
    intro i k heq
    by_contra hik
    let f (a : Fin m) := if a = i then some j₀ else none
    have he := congrArg (placementEval (R := R) f) heq
    simp [hrow, f, Ne.symm hik] at he
  have hne (i : Fin m) : row i ≠ 0 := by
    intro heq
    have he := hrow (fun _ => none) i
    simp [heq] at he
  -- Sending every pigeon to j forces a used collision in that column.
  have hcols (j : Fin n) : ∃ i k : Fin m, X ((i, j), true) * X ((k, j), true) ∈ ls := by
    rcases unplaced_or_collision hF hrow h h1 (fun _ => some j) with
      ⟨_, _, hnone⟩ | ⟨i, k, l, _, hl, _, hmem⟩
    · contradiction
    · cases Option.some.inj hl
      exact ⟨i, k, hmem⟩
  choose a b hcol using hcols
  let col (j : Fin n) : MvPolynomial (Literal (Fin m × Fin n)) R :=
    X ((a j, j), true) * X ((b j, j), true)
  have heval (j k : Fin n) :
      placementEval (R := R) (fun _ => some j) (col k) = if j = k then 1 else 0 := by
    by_cases hjk : j = k <;> simp [col, placementEval_pos, hjk]
  have hcinj : Function.Injective col := by
    intro j k heq
    by_contra hjk
    have he := congrArg (placementEval (R := R) (fun _ => some j)) heq
    simp [heval, hjk] at he
  have hsep (i : rows) (j : Fin n) : row i ≠ col j := by
    intro heq
    have he := congrArg (placementEval (R := R) (fun _ => some j)) heq
    simp [hrow, heval] at he
  have hcne (j : Fin n) : col j ≠ 0 := by
    intro heq
    have he := heval j j
    simp [heq] at he
  have hs : rows.ncard + n ≤ PC.size ls := by
    simpa using card_le_size_of_injective
      ((hinj.comp (Subtype.val_injective (p := fun i => i ∈ rows))).sumElim hcinj hsep)
      (by rintro (i | j); exacts [i.property, hcol j])
      (by rintro (i | j); exacts [hne i.val, hcne j])
  omega

end Rows

/-- More than `n` pigeon indices have their negative row product in a PCR refutation
of the functional pigeonhole CNF. -/
public theorem lt_card_usedRows_of_isProof_functionalPigeonhole
    (h : PC.IsProof ((CNF.functionalPigeonhole m n).toPCRPolys R) ls) (h1 : 1 ∈ ls) :
    n < {i : Fin m | (∏ j : Fin n, X ((i, j), false)) ∈ ls}.ncard :=
  lt_card_usedRows (fun hp => mem_functionalPigeonhole_toPCRPolys_iff.mp hp) placementEval_prod h h1

/-- More than `n` pigeon indices have their linear row equation in a refutation
of the algebraic functional pigeonhole system on twin variables. -/
public theorem lt_card_usedRows_of_isProof_algFPHPWithTwins
    (h : PC.IsProof (algFPHPWithTwins m n R) ls) (h1 : 1 ∈ ls) :
    n < {i : Fin m | sumEqOnePoly Finset.univ (fun j : Fin n => ((i, j), true)) ∈ ls}.ncard :=
  lt_card_usedRows (fun hp => mem_algFPHPWithTwins_iff.mp hp) placementEval_linear h h1

/-- A PCR refutation of the functional pigeonhole CNF has at least `2 * n + 1` monomials,
counted with multiplicity across proof lines. -/
public theorem two_mul_add_one_le_size_of_isProof_functionalPigeonhole
    (h : PC.IsProof ((CNF.functionalPigeonhole m n).toPCRPolys R) ls) (h1 : 1 ∈ ls) :
    2 * n + 1 ≤ PC.size ls :=
  two_mul_add_one_le_size (fun hp => mem_functionalPigeonhole_toPCRPolys_iff.mp hp)
    placementEval_prod h h1

/-- A PCR refutation of the algebraic functional pigeonhole system on twin variables
has at least `2 * n + 1` monomials, counted with multiplicity across proof lines. -/
public theorem two_mul_add_one_le_size_of_isProof_algFPHPWithTwins
    (h : PC.IsProof (algFPHPWithTwins m n R) ls) (h1 : 1 ∈ ls) : 2 * n + 1 ≤ PC.size ls :=
  two_mul_add_one_le_size (fun hp => mem_algFPHPWithTwins_iff.mp hp) placementEval_linear h h1

end Cslib.Logic.PL.Algebraic
