/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution

/-!
# Condensed `LOP_n` and Universal `PC`/`PCR` Degree Lower Bounds

This module defines the condensed linear-ordering principle `CNF.lopCondensed n` on unordered
pairs `OrderedPair n`, proves degree-bounded `PC` soundness, and establishes universal `PC`/`PCR`
degree lower bounds over every nontrivial commutative ring `R`:

* `n - 1 ≤ d` for `n ≥ 4`, witnessed by the acyclic tournament `i → j` (`i < j`).
* `3 ≤ d` at the boundary `n = 3`, witnessed by the cyclic tournament `0 → 1 → 2 → 0`.

## Main definitions

* `Cslib.Logic.PL.OrderedPair`: canonical unordered pair `{lo, hi}` on `Fin n` with `lo < hi`.
* `Cslib.Logic.PL.lopEdgeLit`: oriented edge literal representing "`i` beats `j`".
* `Cslib.Logic.PL.lopNominClause`: no-source clause for vertex `i`.
* `Cslib.Logic.PL.lopCycClause`: directed 3-cycle forbidding clause.
* `Cslib.Logic.PL.CNF.lopCondensed`: condensed `LOP_n` CNF on `OrderedPair n`.

## Main results

* `Cslib.Logic.PL.PC.not_refutableInDegree_of_eval_zero`: degree-bounded `PC` soundness.
* `Cslib.Logic.PL.CNF.lopCondensed_pcr_degree_ge`: `n - 1 ≤ d` for `PCR` on `CNF.lopCondensed n`.
* `Cslib.Logic.PL.CNF.lopCondensed_pc_degree_ge`: `n - 1 ≤ d` for `PC` on `CNF.lopCondensed n`.
* `Cslib.Logic.PL.CNF.lopCondensed_three_pcr_degree_ge`: `3 ≤ d` for `PCR` at `n = 3`.
* `Cslib.Logic.PL.CNF.lopCondensed_three_pc_degree_ge`: `3 ≤ d` for `PC` at `n = 3`.

## Implementation notes

`lopCondensed_degree_ge_of_eval` unifies both `PC` and `PCR` lower bounds across the `n ≥ 4` and
`n = 3` regimes: an assignment satisfying all clauses of degree `< D` and all extra axioms rules
out any refutation of degree `< D` by `PC.not_refutableInDegree_of_eval_zero`. Exact clause
degrees are obtained via `totalDegree_toPCRPoly_eq_length` and `totalDegree_toBoolPoly_eq_length`.
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Algebraic Cslib.BitString

/-! ### Degree-bounded `PC` soundness -/

/-- Degree-bounded `PC` soundness: if an assignment `z : W → R` kills every input axiom of total
degree at most `d`, then `F` has no `PC` refutation of degree at most `d` over nontrivial `R`. -/
theorem PC.not_refutableInDegree_of_eval_zero {W R : Type*} [CommRing R] [Nontrivial R]
    {F : List (MvPolynomial W R)} {d : ℕ} (z : W → R)
    (hz : ∀ p ∈ F, p.totalDegree ≤ d → MvPolynomial.eval z p = 0) :
    ¬ PC.RefutableInDegree F d := by
  rintro ⟨ls, hpf, h1, hdeg⟩
  have hzero : ∀ p ∈ ls, MvPolynomial.eval z p = 0 := by
    clear h1
    induction hpf with
    | nil => simp
    | mem _ hf ih =>
      rw [PC.degree_cons, max_le_iff] at hdeg
      exact List.forall_mem_cons.2 ⟨hz _ hf hdeg.1, ih hdeg.2⟩
    | linear _ _ _ hp₁ hp₂ ih =>
      rw [PC.degree_cons, max_le_iff] at hdeg
      exact List.forall_mem_cons.2 ⟨by simp [ih hdeg.2 _ hp₁, ih hdeg.2 _ hp₂], ih hdeg.2⟩
    | mulVar _ _ hq ih =>
      rw [PC.degree_cons, max_le_iff] at hdeg
      exact List.forall_mem_cons.2 ⟨by simp [ih hdeg.2 _ hq], ih hdeg.2⟩
  exact one_ne_zero (by simpa only [map_one] using hzero 1 h1)

/-! ### `OrderedPair` and `CNF.lopCondensed` -/

/-- Canonical unordered pair `{lo, hi}` on `Fin n` with `lo < hi`. -/
structure OrderedPair (n : ℕ) where
  /-- Smaller endpoint of the unordered pair. -/
  lo : Fin n
  /-- Larger endpoint of the unordered pair. -/
  hi : Fin n
  /-- Strict ordering `lo < hi`. -/
  lt : lo < hi
  deriving DecidableEq

instance instFintypeOrderedPair (n : ℕ) : Fintype (OrderedPair n) :=
  Fintype.ofEquiv { p : Fin n × Fin n // p.1 < p.2 }
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun e => ⟨(e.lo, e.hi), e.lt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

section LOPDefinitions

variable {n : ℕ}

/-- Directed edge literal representing "`i` beats `j`" (`x_{ij}`): positive `(⟨i, j, _⟩, true)`
when `i < j`, and negative `(⟨j, i, _⟩, false)` when `j < i`. -/
@[expose] def lopEdgeLit (i j : Fin n) (hij : i ≠ j) : Literal (OrderedPair n) :=
  if h : i < j then (⟨i, j, h⟩, true)
  else (⟨j, i, lt_of_le_of_ne (not_lt.mp h) hij.symm⟩, false)

/-- Negating the edge literal `i → j` yields the opposite orientation `j → i`. -/
theorem lopEdgeLit_negate {i j : Fin n} (hij : i ≠ j) :
    (lopEdgeLit i j hij).negate = lopEdgeLit j i hij.symm := by
  unfold lopEdgeLit
  by_cases h : i < j
  · simp [h, not_lt.mpr h.le, Std.Internal.Sat.Literal.negate]
  · simp [h, lt_of_le_of_ne (not_lt.mp h) hij.symm, Std.Internal.Sat.Literal.negate]

/-- No-source (no-minimum) clause for vertex `i`: some `j ≠ i` beats `i`. -/
@[expose] def lopNominClause (n : ℕ) (i : Fin n) : Clause (OrderedPair n) :=
  ((List.finRange n).filter (· != i)).pmap (fun j hj => lopEdgeLit j i hj)
    (fun _ hj => bne_iff_ne.mp (List.mem_filter.mp hj).2)

/-- Directed 3-cycle forbidding clause `¬(a → b ∧ b → c ∧ c → a)` for pairwise distinct
`a, b, c`. -/
@[expose] def lopCycClause (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Clause (OrderedPair n) :=
  [lopEdgeLit b a hab.symm, lopEdgeLit c b hbc.symm, lopEdgeLit a c hca.symm]

/-- Condensed linear-ordering principle `CNF.lopCondensed n` on `OrderedPair n`: `n` no-source
clauses of width `n - 1` plus `2 * C(n, 3)` directed 3-cycle clauses of width `3`. -/
@[expose] def CNF.lopCondensed (n : ℕ) : CNF (OrderedPair n) :=
  (List.finRange n).map (lopNominClause n) ++
  (List.finRange n).flatMap fun a =>
    ((List.finRange n).filter (a < ·)).flatMap fun b =>
      ((List.finRange n).filter (b < ·)).pmap (fun c _hc =>
        if h : a < b ∧ b < c then
          [lopCycClause a b c h.1.ne h.2.ne (h.1.trans h.2).ne',
           lopCycClause a c b (h.1.trans h.2).ne h.2.ne' h.1.ne']
        else []) (fun _ h => h) |>.flatten

/-- Membership characterization of clauses in `CNF.lopCondensed n`. -/
theorem mem_lopCondensed_iff {cl : Clause (OrderedPair n)} :
    cl ∈ CNF.lopCondensed n ↔
      (∃ i : Fin n, cl = lopNominClause n i) ∨
      (∃ (a b c : Fin n) (hab : a < b) (hbc : b < c),
        cl = lopCycClause a b c hab.ne hbc.ne (hab.trans hbc).ne' ∨
        cl = lopCycClause a c b (hab.trans hbc).ne hbc.ne' hab.ne') := by
  simp only [CNF.lopCondensed, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, List.mem_flatten, List.mem_pmap]
  refine ⟨?_, ?_⟩
  · rintro (⟨i, rfl⟩ | ⟨a, b, hab, ls, ⟨c, hbc, rfl⟩, hcl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · simp only [hab, hbc, and_self, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hcl
      exact Or.inr ⟨a, b, c, hab, hbc, hcl⟩
  · rintro (⟨i, rfl⟩ | ⟨a, b, c, hab, hbc, hcl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨a, b, hab, _, ⟨c, hbc, rfl⟩, by simp [hab, hbc, hcl]⟩

end LOPDefinitions

/-! ### Exact clause degrees and universal lower bounds -/

section ClauseDegreesAndLowerBounds

/-- The product of distinct variables over `s : Finset W` has exact total degree `s.card`. -/
theorem PC.BlockExclusion.totalDegree_finsetProd_X_eq_card {W R : Type*} [CommRing R] [Nontrivial R]
    (s : Finset W) :
    (∏ w ∈ s, (X w : MvPolynomial W R)).totalDegree = s.card := by
  refine le_antisymm ((totalDegree_finsetProd _ _).trans <|
    (Finset.sum_le_sum fun w _ => totalDegree_X_le w).trans (by simp)) ?_
  simpa [map_prod] using natDegree_aeval_le_mul (g := fun _ : W => (Polynomial.X : Polynomial R))
    (fun _ => Polynomial.natDegree_X_le) (∏ w ∈ s, (X w : MvPolynomial W R))

private theorem totalDegree_toBoolPoly_eq_length {V R : Type*} [CommRing R] [Nontrivial R]
    (c : Clause V) : (c.toBoolPoly R).totalDegree = c.length := by
  let ev := aeval (R := R) (fun _ : V => (Polynomial.X : Polynomial R))
  have h : ∃ u : R, (Polynomial.C u * ev (c.toBoolPoly R)).Monic ∧
      (Polynomial.C u * ev (c.toBoolPoly R)).natDegree = c.length := by
    induction c with
    | nil => exact ⟨1, by simp [ev], by simp [ev]⟩
    | cons l cs ih =>
      obtain ⟨u, hm, hd⟩ := ih
      refine ⟨(if l.2 then -1 else 1) * u, ?_⟩
      have h1 : Polynomial.C ((if l.2 then -1 else 1) * u) * ev (Clause.toBoolPoly R (l :: cs)) =
          (Polynomial.X - Polynomial.C (if l.2 then (1 : R) else 0)) *
            (Polynomial.C u * ev (Clause.toBoolPoly R cs)) := by
        cases hb : l.2 <;>
          simp only [Clause.toBoolPoly_cons, Literal.truthPoly, hb, ↓reduceIte, Bool.false_eq_true,
            sub_sub_cancel, map_mul, map_sub, map_one, map_zero, map_neg, ev, aeval_X] <;> ring
      exact h1 ▸ ⟨(Polynomial.monic_X_sub_C _).mul hm, by
        rw [(Polynomial.monic_X_sub_C _).natDegree_mul hm, Polynomial.natDegree_X_sub_C, hd,
          Nat.add_comm, List.length_cons]⟩
  obtain ⟨u, -, hdeg⟩ := h
  exact le_antisymm (Clause.totalDegree_toBoolPoly_le c) <| hdeg.symm.trans_le
    ((Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, zero_add])).trans
      ((natDegree_aeval_le_mul (fun _ => Polynomial.natDegree_X_le) _).trans_eq (Nat.mul_one _)))

private theorem totalDegree_toPCRPoly_eq_length {V R : Type*} [CommRing R] [Nontrivial R]
    [DecidableEq V] (c : Clause V) (hnd : (c.map Prod.fst).Nodup) :
    (c.toPCRPoly R).totalDegree = c.length := by
  have hcard := List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hnd)
  rw [Clause.toPCRPoly_eq_prod]
  refine le_antisymm ((totalDegree_finsetProd _ _).trans <|
    (Finset.sum_le_sum fun _ _ => totalDegree_X_le _).trans (by simp [hcard])) ?_
  simpa [map_prod, hcard] using
    natDegree_aeval_le_mul (g := fun _ => (Polynomial.X : Polynomial R))
      (fun _ => Polynomial.natDegree_X_le) (∏ l ∈ c.toFinset, (X l.negate : MvPolynomial _ R))

private theorem lopEdgeLit_fst_inj {n : ℕ} {i j₁ j₂ : Fin n} (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i)
    (heq : (lopEdgeLit j₁ i h₁).1 = (lopEdgeLit j₂ i h₂).1) : j₁ = j₂ := by
  unfold lopEdgeLit at heq
  split_ifs at heq
  · exact congrArg OrderedPair.lo heq
  · exact absurd (congrArg OrderedPair.lo heq) h₁
  · exact absurd (congrArg OrderedPair.lo heq).symm h₂
  · exact congrArg OrderedPair.hi heq

/-- The literals of `lopNominClause n i` use pairwise distinct underlying edge variables. -/
theorem lopNominClause_vars_nodup (n : ℕ) (i : Fin n) :
    ((lopNominClause n i).map Prod.fst).Nodup := by
  rw [lopNominClause, List.map_pmap]
  exact List.Nodup.pmap (fun _ _ _ _ => lopEdgeLit_fst_inj _ _) ((List.nodup_finRange n).filter _)

private theorem lopNominClause_length (n : ℕ) (i : Fin n) :
    (lopNominClause n i).length = n - 1 := by
  rw [lopNominClause, List.length_pmap,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  have hfin : ((List.finRange n).filter (· != i)).toFinset = Finset.univ.erase i := by
    ext j
    simp
  simp [hfin]

/-- The three literals of `lopCycClause a b c` use pairwise distinct underlying edge variables. -/
theorem PC.BlockExclusion.lopCycClause_vars_nodup {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ((lopCycClause a b c hab hbc hca).map Prod.fst).Nodup := by
  have hfst {x y : Fin n} (h : x ≠ y) : (lopEdgeLit x y h).1 = (lopEdgeLit y x h.symm).1 :=
    show (lopEdgeLit x y h).negate.1 = _ from congrArg Prod.fst (lopEdgeLit_negate h)
  simp only [lopCycClause, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨fun h => hca (lopEdgeLit_fst_inj (i := b) hab hbc.symm ((hfst hab).trans h)).symm,
      fun h => hbc (lopEdgeLit_fst_inj (i := a) hab.symm hca (h.trans (hfst hca.symm)))⟩,
    fun h => hab (lopEdgeLit_fst_inj (i := c) hbc hca.symm ((hfst hbc).trans h)).symm⟩

private theorem eval_lopCyc_acyc {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    (lopCycClause a b c hab.ne hbc.ne (hab.trans hbc).ne').eval
        (fun _ : OrderedPair n => true) = true ∧
    (lopCycClause a c b (hab.trans hbc).ne hbc.ne' hab.ne').eval
        (fun _ : OrderedPair n => true) = true := by
  have hev {i j : Fin n} (hij : i ≠ j) : (lopEdgeLit i j hij).2 = decide (i < j) := by
    unfold lopEdgeLit
    split_ifs with h <;> simp [h]
  exact ⟨(Clause.eval_eq_true_iff _ _).2 ⟨lopEdgeLit a c (hab.trans hbc).ne,
      by simp [lopCycClause], by simp [hev, hab.trans hbc]⟩,
    (Clause.eval_eq_true_iff _ _).2 ⟨lopEdgeLit b c hbc.ne,
      by simp [lopCycClause], by simp [hev, hbc]⟩⟩

private theorem lopCondensed_degree_ge_of_eval {W R : Type*} [CommRing R] [Nontrivial R]
    {n d D : ℕ} {toPoly : Clause (OrderedPair n) → MvPolynomial W R}
    {extra : List (MvPolynomial W R)} (z : W → R)
    (hax : ∀ p ∈ extra, MvPolynomial.eval z p = 0)
    (hnom : ∀ i : Fin n, D ≤ (toPoly (lopNominClause n i)).totalDegree ∨
      MvPolynomial.eval z (toPoly (lopNominClause n i)) = 0)
    (hcyc : ∀ (a b c : Fin n) (hab : a < b) (hbc : b < c),
      (D ≤ (toPoly (lopCycClause a b c hab.ne hbc.ne (hab.trans hbc).ne')).totalDegree ∨
        MvPolynomial.eval z (toPoly (lopCycClause a b c hab.ne hbc.ne (hab.trans hbc).ne')) = 0) ∧
      (D ≤ (toPoly (lopCycClause a c b (hab.trans hbc).ne hbc.ne' hab.ne')).totalDegree ∨
        MvPolynomial.eval z (toPoly (lopCycClause a c b (hab.trans hbc).ne hbc.ne' hab.ne')) = 0))
    (h : PC.RefutableInDegree ((CNF.lopCondensed n).map toPoly ++ extra) d) : D ≤ d := by
  by_contra hlt
  refine PC.not_refutableInDegree_of_eval_zero z (fun p hp hpd => ?_) h
  rcases List.mem_append.mp hp with hfC | hfA
  · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hfC
    rcases mem_lopCondensed_iff.mp hcl with ⟨i, rfl⟩ | ⟨a, b, c, hab, hbc, rfl | rfl⟩
    · exact (hnom i).resolve_left (by omega)
    · exact (hcyc a b c hab hbc).1.resolve_left (by omega)
    · exact (hcyc a b c hab hbc).2.resolve_left (by omega)
  · exact hax p hfA

/-- **`PCR` degree lower bound on `CNF.lopCondensed n`:** for every `n ≥ 4` and every nontrivial
commutative ring `R`, every `PCR` refutation of `(CNF.lopCondensed n).toPCRPolys R` has degree at
least `n - 1`. -/
theorem CNF.lopCondensed_pcr_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {n d : ℕ} (hn : 4 ≤ n)
    (h : PC.RefutableInDegree ((CNF.lopCondensed n).toPCRPolys R) d) :
    n - 1 ≤ d := by
  have _ := hn
  exact lopCondensed_degree_ge_of_eval (Literal.toPolyAssignment R (fun _ : OrderedPair n => true))
    (fun _ => PCR.eval_eq_zero_of_mem_axioms _)
    (fun i => Or.inl (by
      rw [totalDegree_toPCRPoly_eq_length _ (lopNominClause_vars_nodup n i),
        lopNominClause_length]))
    (fun _ _ _ hab hbc =>
      ⟨Or.inr (by simp [Clause.eval_toPCRPoly, (eval_lopCyc_acyc hab hbc).1]),
       Or.inr (by simp [Clause.eval_toPCRPoly, (eval_lopCyc_acyc hab hbc).2])⟩) h

/-- **`PC` degree lower bound on `CNF.lopCondensed n`:** for every `n ≥ 4` and every nontrivial
commutative ring `R`, every single-variable `PC` refutation of `(CNF.lopCondensed n).toBoolPolys R
++ boolAxioms (OrderedPair n) R` has degree at least `n - 1`. -/
theorem CNF.lopCondensed_pc_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {n d : ℕ} (hn : 4 ≤ n)
    (h : PC.RefutableInDegree
      ((CNF.lopCondensed n).toBoolPolys R ++ boolAxioms (OrderedPair n) R) d) :
    n - 1 ≤ d := by
  have _ := hn
  exact lopCondensed_degree_ge_of_eval (bitPoint (R := R) (fun _ : OrderedPair n => true))
    (fun _ hfA => by
      obtain ⟨e, rfl⟩ := mem_boolAxioms.mp hfA
      simp [boolAxiom, bitPoint, bitVal])
    (fun i => Or.inl (by rw [totalDegree_toBoolPoly_eq_length, lopNominClause_length]))
    (fun _ _ _ hab hbc =>
      ⟨Or.inr (by simp [Clause.eval_toBoolPoly, (eval_lopCyc_acyc hab hbc).1]),
       Or.inr (by simp [Clause.eval_toBoolPoly, (eval_lopCyc_acyc hab hbc).2])⟩) h

private def cyc3Assign : OrderedPair 3 → Bool := fun e => decide ((e.hi.val - e.lo.val) = 1)

private theorem eval_lopNomin3_cyc (i : Fin 3) :
    (lopNominClause 3 i).eval cyc3Assign = true := by
  fin_cases i <;> decide

/-- **Boundary `n = 3` `PCR` lower bound:** `d_PCR(lopCondensed 3) ≥ 3` over every nontrivial
commutative ring `R`. -/
theorem CNF.lopCondensed_three_pcr_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {d : ℕ}
    (h : PC.RefutableInDegree ((CNF.lopCondensed 3).toPCRPolys R) d) :
    3 ≤ d :=
  lopCondensed_degree_ge_of_eval (toPoly := fun c => c.toPCRPoly R)
    (extra := PCR.axioms (OrderedPair 3) R) (Literal.toPolyAssignment R cyc3Assign)
    (fun _ => PCR.eval_eq_zero_of_mem_axioms cyc3Assign)
    (fun i => Or.inr (by simp [Clause.eval_toPCRPoly, eval_lopNomin3_cyc i]))
    (fun _ _ _ hab hbc =>
      ⟨Or.inl (totalDegree_toPCRPoly_eq_length _
        (PC.BlockExclusion.lopCycClause_vars_nodup hab.ne hbc.ne (hab.trans hbc).ne')).ge,
       Or.inl (totalDegree_toPCRPoly_eq_length _
        (PC.BlockExclusion.lopCycClause_vars_nodup (hab.trans hbc).ne hbc.ne' hab.ne')).ge⟩) h

/-- **Boundary `n = 3` `PC` lower bound:** `d_PC(lopCondensed 3) ≥ 3` over every nontrivial
commutative ring `R`. -/
theorem CNF.lopCondensed_three_pc_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {d : ℕ}
    (h : PC.RefutableInDegree
      ((CNF.lopCondensed 3).toBoolPolys R ++ boolAxioms (OrderedPair 3) R) d) :
    3 ≤ d :=
  lopCondensed_degree_ge_of_eval (toPoly := fun c => c.toBoolPoly R)
    (extra := boolAxioms (OrderedPair 3) R) (bitPoint (R := R) cyc3Assign)
    (fun _ hfA => by
      obtain ⟨e, rfl⟩ := mem_boolAxioms.mp hfA
      cases hc : cyc3Assign e <;> simp [boolAxiom, bitPoint, bitVal, hc])
    (fun i => Or.inr (by simp [Clause.eval_toBoolPoly, eval_lopNomin3_cyc i]))
    (fun _ _ _ hab hbc =>
      ⟨Or.inl (totalDegree_toBoolPoly_eq_length
        (lopCycClause _ _ _ hab.ne hbc.ne (hab.trans hbc).ne')).ge,
       Or.inl (totalDegree_toBoolPoly_eq_length
        (lopCycClause _ _ _ (hab.trans hbc).ne hbc.ne' hab.ne')).ge⟩) h

end ClauseDegreesAndLowerBounds

end Cslib.Logic.PL
