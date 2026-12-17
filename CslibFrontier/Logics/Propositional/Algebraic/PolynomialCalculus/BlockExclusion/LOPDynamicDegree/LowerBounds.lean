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
  -- Every line in a degree-`≤ d` proof vanishes at `z`.
  have hzero : ∀ p ∈ ls, MvPolynomial.eval z p = 0 := by
    clear h1
    induction hpf with
    | nil =>
      intro p hp
      cases hp
    | mem _ hf ih =>
      rw [PC.degree_cons, max_le_iff] at hdeg
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hz p hf hdeg.1
      · exact ih hdeg.2 p hmem
    | @linear ls' p₁ p₂ a b _ hp₁ hp₂ ih =>
      rw [PC.degree_cons, max_le_iff] at hdeg
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · simp [ih hdeg.2 p₁ hp₁, ih hdeg.2 p₂ hp₂]
      · exact ih hdeg.2 p hmem
    | @mulVar ls' q v _ hq ih =>
      rw [PC.degree_cons, max_le_iff] at hdeg
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · simp [ih hdeg.2 q hq]
      · exact ih hdeg.2 p hmem
  have h10 : (1 : R) = 0 := by
    simpa only [map_one] using hzero 1 h1
  exact one_ne_zero h10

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
  · have hji : ¬ (j < i) := not_lt.mpr h.le
    simp [h, hji, Std.Sat.Literal.negate]
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp h) hij.symm
    simp [h, hji, Std.Sat.Literal.negate]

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
  simp only [CNF.lopCondensed, List.mem_append, List.mem_map, List.mem_flatMap]
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_flatten,
    List.mem_pmap]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨a, b, hab, ls, ⟨c, hbc, rfl⟩, hcl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · simp only [hab, hbc, and_self, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hcl
      exact Or.inr ⟨a, b, c, hab, hbc, hcl⟩
  · rintro (⟨i, rfl⟩ | ⟨a, b, c, hab, hbc, hcl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · refine Or.inr ⟨a, b, hab, _, ⟨c, hbc, rfl⟩, ?_⟩
      simp [hab, hbc, hcl]

end LOPDefinitions

/-! ### Exact clause degrees and universal lower bounds -/

section ClauseDegreesAndLowerBounds

/-- Total degree of a sum of unit exponent vectors `Finsupp.single (f x) 1` equals `s.card`. -/
private theorem finsupp_sum_single_one_eq_card {α V : Type*}
    (s : Finset α) (f : α → V) :
    (∑ x ∈ s, Finsupp.single (f x) 1).sum (fun _ e => e) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, ih]
    omega

/-- The product of distinct variables over `s : Finset W` has exact total degree `s.card`. -/
theorem PC.BlockExclusion.totalDegree_finsetProd_X_eq_card {W R : Type*} [CommRing R] [Nontrivial R]
    (s : Finset W) :
    (∏ w ∈ s, (X w : MvPolynomial W R)).totalDegree = s.card := by
  classical
  have hle : (∏ w ∈ s, (X w : MvPolynomial W R)).totalDegree ≤ s.card :=
    (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun w _ => totalDegree_X_le w).trans (by simp))
  apply le_antisymm hle
  -- Express the product as a single unit monomial of degree `s.card`.
  have hprod : (∏ w ∈ s, (X w : MvPolynomial W R)) = monomial (∑ w ∈ s, Finsupp.single w 1) 1 := by
    clear hle
    induction s using Finset.induction_on with
    | empty => simp
    | insert w s hw ih =>
      rw [Finset.prod_insert hw, ih, Finset.sum_insert hw]
      simp only [X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hmem : (∑ w ∈ s, Finsupp.single w 1) ∈ (∏ w ∈ s, (X w : MvPolynomial W R)).support := by
    rw [hprod, mem_support_iff, coeff_monomial]
    simp only [↓reduceIte]
    exact one_ne_zero
  exact finsupp_sum_single_one_eq_card s id ▸ le_totalDegree hmem

/-- Variables outside `c.map Prod.fst` do not appear in any monomial of `Clause.toBoolPoly R c`. -/
private theorem coeff_toBoolPoly_var_zero {V R : Type*} [CommRing R]
    {c : Clause V} {v : V} (hv : v ∉ c.map Prod.fst) :
    ∀ ν ∈ (Clause.toBoolPoly R c).support, ν v = 0 := by
  classical
  induction c with
  | nil =>
    intro ν hν
    simp only [Clause.toBoolPoly_nil, mem_support_iff, coeff_one] at hν
    split_ifs at hν with h
    · subst h
      simp
    · exact absurd rfl hν
  | cons l' cs ih =>
    intro ν hν
    have hl'_ne : l'.1 ≠ v := fun h => hv (List.mem_map.mpr ⟨l', List.mem_cons_self, h⟩)
    have hnot' : v ∉ cs.map Prod.fst := fun h => hv (List.mem_cons_of_mem _ h)
    rw [Clause.toBoolPoly_cons] at hν
    rcases Finset.mem_add.mp (support_mul _ _ hν) with ⟨α, hα, β, hβ, rfl⟩
    have hβ0 := ih hnot' β hβ
    have hα0 : α v = 0 := by
      by_contra hne
      have h0 : (0 : V →₀ ℕ) ≠ α := fun h => hne (h ▸ rfl)
      have h1' : Finsupp.single l'.1 1 ≠ α := fun h =>
        hne (by
          rw [← h]
          exact Finsupp.single_eq_of_ne hl'_ne.symm)
      apply mem_support_iff.mp hα
      cases hb' : l'.2
      · have h1 : 1 - l'.truthPoly R = X l'.1 := by simp [Literal.truthPoly, hb']
        rw [h1, coeff_X]
        simp [h1'.symm]
      · have h1 : 1 - l'.truthPoly R = 1 - X l'.1 := by simp [Literal.truthPoly, hb']
        rw [h1, AddMonoidAlgebra.coeff_sub, sub_apply]
        change (1 : MvPolynomial V R).coeff α - (X l'.1 : MvPolynomial V R).coeff α = 0
        rw [coeff_one, coeff_X]
        simp [h0.symm, h1'.symm]
    simp [hα0, hβ0]

private theorem coeff_toBoolPoly_top {V R : Type*} [CommRing R] [DecidableEq V]
    (c : Clause V) (hnd : (c.map Prod.fst).Nodup) :
    ∃ u : Rˣ, (Clause.toBoolPoly R c).coeff (∑ l ∈ c.toFinset, Finsupp.single l.1 1) = u := by
  induction c with
  | nil => exact ⟨1, by simp⟩
  | cons l c ih =>
    have hnd_c : (c.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hl_not : l.1 ∉ c.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hl_not_c : l ∉ c := fun h => hl_not (List.mem_map.mpr ⟨l, h, rfl⟩)
    obtain ⟨u, hu⟩ := ih hnd_c
    have hnot_fin : l ∉ c.toFinset := by rwa [List.mem_toFinset]
    let μ : V →₀ ℕ := ∑ l' ∈ c.toFinset, Finsupp.single l'.1 1
    have htop_eq : (∑ l' ∈ (l :: c).toFinset, Finsupp.single l'.1 1) =
        Finsupp.single l.1 1 + μ := by
      rw [List.toFinset_cons, Finset.sum_insert hnot_fin]
    have hcoeff_zero : (Clause.toBoolPoly R c).coeff (Finsupp.single l.1 1 + μ) = 0 :=
      notMem_support_iff.mp fun h => by
        have h0 := coeff_toBoolPoly_var_zero hl_not _ h
        simp at h0
    -- Split on the polarity of `l`: `1 - truthPoly` contributes `+X l.1` or `1 - X l.1`.
    rw [htop_eq, Clause.toBoolPoly_cons]
    cases hb : l.2
    · refine ⟨u, ?_⟩
      have h1 : 1 - l.truthPoly R = X l.1 := by simp [Literal.truthPoly, hb]
      rw [h1, mul_comm, coeff_mul_X', ite_eq_left_iff.mpr fun h => absurd (by simp) h,
        add_tsub_cancel_left]
      exact hu
    · refine ⟨-u, ?_⟩
      have h1 : 1 - l.truthPoly R = 1 - X l.1 := by simp [Literal.truthPoly, hb]
      rw [h1, sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, sub_apply]
      change (Clause.toBoolPoly R c).coeff (Finsupp.single l.1 1 + μ) -
        (X l.1 * Clause.toBoolPoly R c).coeff (Finsupp.single l.1 1 + μ) = ↑(-u)
      rw [hcoeff_zero, zero_sub, mul_comm, coeff_mul_X',
        ite_eq_left_iff.mpr fun h => absurd (by simp) h, add_tsub_cancel_left, hu]
      rfl

private theorem totalDegree_toBoolPoly_eq_length {V R : Type*} [CommRing R] [Nontrivial R]
    (c : Clause V) (hnd : (c.map Prod.fst).Nodup) :
    (c.toBoolPoly R).totalDegree = c.length := by
  classical
  apply le_antisymm (Clause.totalDegree_toBoolPoly_le c)
  obtain ⟨u, hu⟩ := coeff_toBoolPoly_top (R := R) c hnd
  let μ : V →₀ ℕ := ∑ l ∈ c.toFinset, Finsupp.single l.1 1
  have hmem : μ ∈ (c.toBoolPoly R).support := by
    rw [mem_support_iff, hu]
    exact u.ne_zero
  have hdeg : μ.sum (fun _ e => e) = c.length := by
    rw [finsupp_sum_single_one_eq_card c.toFinset Prod.fst,
      List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hnd)]
  exact hdeg ▸ le_totalDegree hmem

private theorem totalDegree_toPCRPoly_eq_length {V R : Type*} [CommRing R] [Nontrivial R]
    [DecidableEq V] (c : Clause V) (hnd : (c.map Prod.fst).Nodup) :
    (c.toPCRPoly R).totalDegree = c.length := by
  rw [Clause.toPCRPoly_eq_prod]
  have hnd_c : c.Nodup := List.Nodup.of_map Prod.fst hnd
  have hinj : Function.Injective (Std.Sat.Literal.negate (α := V)) := by
    intro a b h
    cases a
    cases b
    simp only [Std.Sat.Literal.negate, Prod.mk.injEq, Bool.not_inj_iff] at h
    exact Prod.ext h.1 h.2
  rw [← Finset.prod_image (f := fun l : Literal V => (X l : MvPolynomial _ R))
      (g := Std.Sat.Literal.negate) (fun _ _ _ _ h => hinj h),
    PC.BlockExclusion.totalDegree_finsetProd_X_eq_card,
    Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hnd_c]

private theorem lopEdgeLit_fst_inj {n : ℕ} {i j₁ j₂ : Fin n} (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i)
    (heq : (lopEdgeLit j₁ i h₁).1 = (lopEdgeLit j₂ i h₂).1) : j₁ = j₂ := by
  unfold lopEdgeLit at heq
  split_ifs at heq with ha hb hb
  · exact congrArg OrderedPair.lo heq
  · have hlo := congrArg OrderedPair.lo heq
    exact absurd hlo h₁
  · have hlo := congrArg OrderedPair.lo heq
    exact absurd hlo.symm h₂
  · exact congrArg OrderedPair.hi heq

/-- The literals of `lopNominClause n i` use pairwise distinct underlying edge variables. -/
theorem lopNominClause_vars_nodup (n : ℕ) (i : Fin n) :
    ((lopNominClause n i).map Prod.fst).Nodup := by
  unfold lopNominClause
  rw [List.map_pmap]
  exact List.Nodup.pmap (fun _ _ _ _ h => lopEdgeLit_fst_inj _ _ h)
    ((List.nodup_finRange n).filter _)

private theorem lopNominClause_length (n : ℕ) (i : Fin n) :
    (lopNominClause n i).length = n - 1 := by
  unfold lopNominClause
  rw [List.length_pmap, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  have hfin : ((List.finRange n).filter (· != i)).toFinset = Finset.univ.erase i := by
    ext j
    simp
  rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private theorem totalDegree_lopNomin_pcr {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (i : Fin n) : ((lopNominClause n i).toPCRPoly R).totalDegree = n - 1 := by
  rw [totalDegree_toPCRPoly_eq_length _ (lopNominClause_vars_nodup n i), lopNominClause_length]

private theorem totalDegree_lopNomin_bool {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (i : Fin n) : ((lopNominClause n i).toBoolPoly R).totalDegree = n - 1 := by
  rw [totalDegree_toBoolPoly_eq_length _ (lopNominClause_vars_nodup n i), lopNominClause_length]

/-- The three literals of `lopCycClause a b c` use pairwise distinct underlying edge variables. -/
theorem PC.BlockExclusion.lopCycClause_vars_nodup {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ((lopCycClause a b c hab hbc hca).map Prod.fst).Nodup := by
  have hfst : ∀ {x y : Fin n} (h : x ≠ y), (lopEdgeLit x y h).1 = (lopEdgeLit y x h.symm).1 := by
    intro x y h
    rw [← lopEdgeLit_negate h]
    rfl
  simp only [lopCycClause, List.map_cons, List.map_nil]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨fun h => hca (lopEdgeLit_fst_inj (i := b) hab hbc.symm
      ((hfst hab).trans h)).symm,
    fun h => hbc (lopEdgeLit_fst_inj (i := a) hab.symm hca
      (h.trans (hfst hca.symm)))⟩,
    fun h => hab (lopEdgeLit_fst_inj (i := c) hbc hca.symm
      ((hfst hbc).trans h)).symm⟩

private theorem totalDegree_lopCyc_pcr {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ((lopCycClause a b c hab hbc hca).toPCRPoly R).totalDegree = 3 := by
  rw [totalDegree_toPCRPoly_eq_length _ (PC.BlockExclusion.lopCycClause_vars_nodup hab hbc hca)]
  rfl

private theorem totalDegree_lopCyc_bool {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ((lopCycClause a b c hab hbc hca).toBoolPoly R).totalDegree = 3 := by
  rw [totalDegree_toBoolPoly_eq_length _ (PC.BlockExclusion.lopCycClause_vars_nodup hab hbc hca)]
  rfl

private theorem eval_lopCyc_acyc {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    (lopCycClause a b c hab.ne hbc.ne (hab.trans hbc).ne').eval
        (fun _ : OrderedPair n => true) = true ∧
    (lopCycClause a c b (hab.trans hbc).ne hbc.ne' hab.ne').eval
        (fun _ : OrderedPair n => true) = true := by
  have hev : ∀ {i j : Fin n} (hij : i ≠ j),
      (lopEdgeLit i j hij).2 = decide (i < j) := by
    intro i j hij
    unfold lopEdgeLit
    split_ifs with h <;> simp [h]
  refine ⟨(Clause.eval_eq_true_iff _ _).mpr ⟨lopEdgeLit a c (hab.trans hbc).ne,
      by simp [lopCycClause], by simp only [hev, hab.trans hbc, decide_true]⟩,
    (Clause.eval_eq_true_iff _ _).mpr ⟨lopEdgeLit b c hbc.ne,
      by simp [lopCycClause], by simp only [hev, hbc, decide_true]⟩⟩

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
  push Not at hlt
  refine PC.not_refutableInDegree_of_eval_zero z (fun p hp hpd => ?_) h
  rcases List.mem_append.mp hp with hfC | hfA
  · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hfC
    rcases mem_lopCondensed_iff.mp hcl with ⟨i, rfl⟩ | ⟨a, b, c, hab, hbc, rfl | rfl⟩
    · rcases hnom i with hdeg | hev
      · omega
      · exact hev
    · rcases (hcyc a b c hab hbc).1 with hdeg | hev
      · omega
      · exact hev
    · rcases (hcyc a b c hab hbc).2 with hdeg | hev
      · omega
      · exact hev
  · exact hax p hfA

/-- **`PCR` degree lower bound on `CNF.lopCondensed n`:** for every `n ≥ 4` and every nontrivial
commutative ring `R`, every `PCR` refutation of `(CNF.lopCondensed n).toPCRPolys R` has degree at
least `n - 1`. -/
theorem CNF.lopCondensed_pcr_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {n d : ℕ} (hn : 4 ≤ n)
    (h : PC.RefutableInDegree ((CNF.lopCondensed n).toPCRPolys R) d) :
    n - 1 ≤ d := by
  have _ := hn
  rw [CNF.toPCRPolys] at h
  exact lopCondensed_degree_ge_of_eval (Literal.toPolyAssignment R (fun _ : OrderedPair n => true))
    (fun _ hfA => PCR.eval_eq_zero_of_mem_axioms _ hfA)
    (fun i => Or.inl (totalDegree_lopNomin_pcr (R := R) i).ge)
    (fun _ _ _ hab hbc =>
      ⟨Or.inr (by
          rw [Clause.eval_toPCRPoly, (eval_lopCyc_acyc hab hbc).1]
          simp),
       Or.inr (by
          rw [Clause.eval_toPCRPoly, (eval_lopCyc_acyc hab hbc).2]
          simp)⟩) h

/-- **`PC` degree lower bound on `CNF.lopCondensed n`:** for every `n ≥ 4` and every nontrivial
commutative ring `R`, every single-variable `PC` refutation of `(CNF.lopCondensed n).toBoolPolys R
++ boolAxioms (OrderedPair n) R` has degree at least `n - 1`. -/
theorem CNF.lopCondensed_pc_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {n d : ℕ} (hn : 4 ≤ n)
    (h : PC.RefutableInDegree
      ((CNF.lopCondensed n).toBoolPolys R ++ boolAxioms (OrderedPair n) R) d) :
    n - 1 ≤ d := by
  have _ := hn
  rw [CNF.toBoolPolys] at h
  exact lopCondensed_degree_ge_of_eval (bitPoint (R := R) (fun _ : OrderedPair n => true))
    (fun _ hfA => by
      obtain ⟨e, rfl⟩ := mem_boolAxioms.mp hfA
      simp [boolAxiom, bitPoint, bitVal])
    (fun i => Or.inl (totalDegree_lopNomin_bool (R := R) i).ge)
    (fun _ _ _ hab hbc =>
      ⟨Or.inr (by
          rw [Clause.eval_toBoolPoly, (eval_lopCyc_acyc hab hbc).1]
          simp),
       Or.inr (by
          rw [Clause.eval_toBoolPoly, (eval_lopCyc_acyc hab hbc).2]
          simp)⟩) h

private def cyc3Assign : OrderedPair 3 → Bool := fun e => decide ((e.hi.val - e.lo.val) = 1)

private theorem eval_lopNomin3_cyc (i : Fin 3) :
    (lopNominClause 3 i).eval cyc3Assign = true := by
  rw [Clause.eval_eq_true_iff]
  fin_cases i
  · exact ⟨lopEdgeLit 2 0 (by decide),
      (by
        simp only [lopNominClause, List.mem_pmap]
        exact ⟨2, by decide, rfl⟩),
      by decide⟩
  · exact ⟨lopEdgeLit 0 1 (by decide),
      (by
        simp only [lopNominClause, List.mem_pmap]
        exact ⟨0, by decide, rfl⟩),
      by decide⟩
  · exact ⟨lopEdgeLit 1 2 (by decide),
      (by
        simp only [lopNominClause, List.mem_pmap]
        exact ⟨1, by decide, rfl⟩),
      by decide⟩

/-- **Boundary `n = 3` `PCR` lower bound:** `d_PCR(lopCondensed 3) ≥ 3` over every nontrivial
commutative ring `R`. -/
theorem CNF.lopCondensed_three_pcr_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {d : ℕ}
    (h : PC.RefutableInDegree ((CNF.lopCondensed 3).toPCRPolys R) d) :
    3 ≤ d := by
  rw [CNF.toPCRPolys] at h
  exact lopCondensed_degree_ge_of_eval (toPoly := fun c => c.toPCRPoly R)
    (extra := PCR.axioms (OrderedPair 3) R) (Literal.toPolyAssignment R cyc3Assign)
    (fun _ hfA => PCR.eval_eq_zero_of_mem_axioms cyc3Assign hfA)
    (fun i => Or.inr (by
      rw [Clause.eval_toPCRPoly, eval_lopNomin3_cyc i]
      simp))
    (fun _ _ _ hab hbc =>
      ⟨Or.inl (totalDegree_lopCyc_pcr (R := R) hab.ne hbc.ne (hab.trans hbc).ne').ge,
       Or.inl (totalDegree_lopCyc_pcr (R := R) (hab.trans hbc).ne hbc.ne' hab.ne').ge⟩) h

/-- **Boundary `n = 3` `PC` lower bound:** `d_PC(lopCondensed 3) ≥ 3` over every nontrivial
commutative ring `R`. -/
theorem CNF.lopCondensed_three_pc_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {d : ℕ}
    (h : PC.RefutableInDegree
      ((CNF.lopCondensed 3).toBoolPolys R ++ boolAxioms (OrderedPair 3) R) d) :
    3 ≤ d := by
  rw [CNF.toBoolPolys] at h
  exact lopCondensed_degree_ge_of_eval (toPoly := fun c => c.toBoolPoly R)
    (extra := boolAxioms (OrderedPair 3) R) (bitPoint (R := R) cyc3Assign)
    (fun _ hfA => by
      obtain ⟨e, rfl⟩ := mem_boolAxioms.mp hfA
      cases hc : cyc3Assign e <;> simp [boolAxiom, bitPoint, bitVal, hc])
    (fun i => Or.inr (by
      rw [Clause.eval_toBoolPoly, eval_lopNomin3_cyc i]
      simp))
    (fun _ _ _ hab hbc =>
      ⟨Or.inl (totalDegree_lopCyc_bool (R := R) hab.ne hbc.ne (hab.trans hbc).ne').ge,
       Or.inl (totalDegree_lopCyc_bool (R := R) (hab.trans hbc).ne hbc.ne' hab.ne').ge⟩) h

end ClauseDegreesAndLowerBounds

end Cslib.Logic.PL
