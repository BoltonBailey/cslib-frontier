/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ExactThree
public import CslibFrontier.Logics.Propositional.Resolution.BoundaryExpansion
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random `3`-CNF resolution width, exponential size, and clause/variable/total space bounds

This module formalizes the uniform random exact `3`-CNF model `F(n, 6n)` and proves that with
high probability (`→ 1` as `n → ∞`), a random exact `3`-CNF on `n` variables with `6n` clauses is
unsatisfiable and simultaneously achieves optimal lower bounds across all six canonical resolution
complexity measures [Chvátal and Szemerédi, Theorem 1][ChvatalSzemeredi1988]
[Ben-Sasson and Wigderson, Section 4.3, Theorem 4.19][BenSassonWigderson2001]
[Ben-Sasson and Galesi, Theorem 5.2][BenSassonGalesi2003]:

1. **Exact `3`-CNF random model** (`Cslib.Logic.PL.CNF.Exact3Clause`,
   `Cslib.Logic.PL.CNF.random3CNF`, `Cslib.Logic.PL.CNF.random3CNFFrac`):
   Each clause is sampled uniformly from `(Fin 3 ↪ Fin n) × (Fin 3 → Bool)` (three distinct
   variables with independent polarity signs), giving a formula satisfying
   `CNF.IsExactThreeDistinct` with `m` independent clauses.
2. **Exponential unsatisfiability** (`Cslib.Logic.PL.CNF.random3CNFFrac_satisfiable_le`,
   `Cslib.Logic.PL.CNF.random3CNFFrac_satisfiable_six_mul_le`):
   For any fixed assignment `σ`, exactly `7 / 8` of all exact `3`-clauses satisfy `σ`. By a union
   bound over all `2 ^ n` assignments, at density `m = 6 * n`,
   `Pr[Satisfiable] ≤ (117649 / 131072) ^ n → 0`.
3. **Linear boundary expansion w.h.p.**
   (`Cslib.Logic.PL.CNF.random3CNFFrac_not_isBoundaryExpander_le`):
   A first-moment union bound over clause subsets `I` of size `2 ≤ s ≤ n / 2 ^ 25` shows that every
   `S ⊆ φ.toFinset` with `#S ≤ n / 2 ^ 25` satisfies `8 * #S ≤ 5 * #(configVars S)` (hence
   `(n / 2 ^ 25, 1 / 5)`-boundary expansion via `isBoundaryExpander_of_vertexExpansion`) with
   failure probability at most `C₀ / n + (1 / 2) ^ ⌊√n⌋ → 0`.
4. **Simultaneous resolution hardness w.h.p. and existence**
   (`Cslib.Logic.PL.CNF.IsHard3CNF`, `Cslib.Logic.PL.CNF.tendsto_random3CNFFrac_isHard3CNF`,
   `Cslib.Logic.PL.CNF.exists_isHard3CNF_eventually`):
   With probability tending to `1` as `n → ∞`, `random3CNF ω` (`m = 6 * n`) is an unsatisfiable
   exact `3`-CNF requiring simultaneously:
   * resolution width `≥ n / 2 ^ 29` (`Ω(n)`, [Ben-Sasson and Wigderson, Section 4.3,
     Theorem 4.19][BenSassonWigderson2001]);
   * general (DAG-like) resolution size `≥ exp (n / 2 ^ 63)` (`2 ^ Ω(n)`, [Chvátal and Szemerédi,
     Theorem 1][ChvatalSzemeredi1988]);
   * clause space `≥ n / 2 ^ 29` (`Ω(n)`, [Ben-Sasson and Galesi,
     Theorem 5.2][BenSassonGalesi2003]);
   * variable space `≥ n / 2 ^ 29 + 1` (`Ω(n)`);
   * total space `≥ (n / 2 ^ 29) ^ 2 / 8` (`Ω(n²)`, [Bonacina2016]
     [GalesiKolodziejczykThapen2025]);
   * tree-like resolution size `≥ 2 ^ (n / 2 ^ 29 - 1) - 1` (`2 ^ Ω(n)`, [EstebanToran2001]).

## Main definitions

* `Cslib.Logic.PL.CNF.Exact3Clause`, `Cslib.Logic.PL.CNF.Exact3Clause.toClause`: an exact `3`-clause
  on `Fin n` with three distinct variables and polarity signs.
* `Cslib.Logic.PL.CNF.random3CNF`: the `m`-clause exact `3`-CNF assembled from a sample
  `ω : Fin m → Exact3Clause n`.
* `Cslib.Logic.PL.CNF.random3CNFFrac`: sample fraction, extended by zero on empty spaces.
* `Cslib.Logic.PL.CNF.IsHard3CNF`: simultaneous unsatisfiability and all six resolution lower
  bounds (`Ω(n)` width, `exp(Ω(n))` DAG size, `Ω(n)` clause & variable space, `Ω(n²)` total space,
  and `2 ^ Ω(n)` tree-like size).

## Main results

* `Cslib.Logic.PL.CNF.width_toClause_eq_three`: every `Exact3Clause` has exact width `3`.
* `Cslib.Logic.PL.CNF.random3CNFFrac_eq`: explicit counting formula for `random3CNFFrac` under any
  `[DecidablePred P]`.
* `Cslib.Logic.PL.CNF.random3CNFFrac_satisfiable_six_mul_le`: `Pr[Satisfiable] ≤ (117649/131072)^n`.
* `Cslib.Logic.PL.CNF.random3CNFFrac_not_isBoundaryExpander_le`: `O(1 / n) + 2 ^ (-⌊√n⌋)` failure
  bound for `(n / 2 ^ 25, 1 / 5)`-boundary expansion.
* `Cslib.Logic.PL.CNF.tendsto_random3CNFFrac_isHard3CNF`: `Pr[IsHard3CNF n (random3CNF ω)] → 1` as
  `n → ∞`.
* `Cslib.Logic.PL.CNF.exists_isHard3CNF_eventually`: deterministic existence of hard `6n`-clause
  exact `3`-CNFs for all sufficiently large `n`.

## References

* [V. Chvátal, E. Szemerédi, *Many hard examples for resolution*][ChvatalSzemeredi1988]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [E. Ben-Sasson, N. Galesi, *Space complexity of random formulae in
  resolution*][BenSassonGalesi2003]
* [I. Bonacina, *Total space in resolution is at least width squared*][Bonacina2016]
* [J. L. Esteban, J. Torán, *Space bounds for resolution*][EstebanToran2001]
* [N. Galesi, L. A. Kołodziejczyk, N. Thapen, *Polynomial calculus space and resolution
  width*][GalesiKolodziejczykThapen2025]
-/

public section

namespace Cslib.Logic.PL

open Finset Filter
open scoped Topology

namespace CNF

/-! ### The uniform exact `3`-CNF model -/

/-- An exact `3`-clause on `Fin n`: an injection choosing `3` distinct variables together with
their polarity signs. -/
abbrev Exact3Clause (n : ℕ) : Type := (Fin 3 ↪ Fin n) × (Fin 3 → Bool)

/-- Convert an `Exact3Clause n` to a `Clause (Fin n)`. -/
@[expose] def Exact3Clause.toClause {n : ℕ} (cl : Exact3Clause n) : Clause (Fin n) :=
  (List.finRange 3).map fun j => (cl.1 j, cl.2 j)

/-- Assemble `m` sampled exact `3`-clauses into a `CNF (Fin n)`. -/
@[expose] def random3CNF {n m : ℕ} (ω : Fin m → Exact3Clause n) : CNF (Fin n) :=
  (List.finRange m).map fun i => (ω i).toClause

/-- Fraction of samples satisfying `P`, extended by zero on empty sample spaces to allow
sequences indexed by all natural numbers. -/
@[expose] noncomputable def random3CNFFrac (n m : ℕ) (P : (Fin m → Exact3Clause n) → Prop) : ℝ :=
  open Classical in
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Fin m → Exact3Clause n) : ℝ)

/-- Simultaneous hardness predicate for an exact `3`-CNF `φ` on `Fin n`: unsatisfiable, with
`Ω(n)` width, `exp(Ω(n))` DAG resolution size, `Ω(n)` clause and variable space, `Ω(n²)` total
space, and `2 ^ Ω(n)` tree-like resolution size. -/
@[expose] def IsHard3CNF (n : ℕ) (φ : CNF (Fin n)) : Prop :=
  φ.IsExactThreeDistinct ∧
    ¬ φ.Satisfiable ∧
    (∀ w, φ.RefutableInWidth w → n / 2 ^ 29 ≤ w) ∧
    (∀ s, φ.RefutableInSize s → Real.exp ((n : ℝ) / 2 ^ 63) ≤ s) ∧
    (∀ s, φ.RefutableInSpace s → n / 2 ^ 29 ≤ s) ∧
    (∀ s, φ.RefutableInVarSpace s → n / 2 ^ 29 + 1 ≤ s) ∧
    (∀ t, φ.RefutableInTotalSpace t → (n / 2 ^ 29) ^ 2 ≤ 8 * t) ∧
    (∀ T : φ.Derivation [], 2 ^ (n / 2 ^ 29 - 1) ≤ T.size + 1)

/-! ### Basic properties of `Exact3Clause` and `random3CNFFrac` -/

/-- Every `Exact3Clause n` has exact variable set `{cl.1 0, cl.1 1, cl.1 2}` of cardinality `3`. -/
private theorem clauseVars_toClause {n : ℕ} (cl : Exact3Clause n) :
    clauseVars cl.toClause = Finset.univ.image cl.1 := by
  ext v
  simp [clauseVars, Exact3Clause.toClause]

/-- Every `Exact3Clause n` has exact width `3`. -/
theorem width_toClause_eq_three {n : ℕ} (cl : Exact3Clause n) : cl.toClause.width = 3 := by
  have hnodup : cl.toClause.Nodup := by
    refine List.Nodup.of_map Prod.fst ?_
    rw [Exact3Clause.toClause, List.map_map]
    exact (List.nodup_finRange 3).map cl.1.injective
  simpa [Clause.width, Exact3Clause.toClause] using List.toFinset_card_of_nodup hnodup

/-- Every sampled clause has three slots and three distinct underlying variables. -/
theorem isExactThreeDistinct_random3CNF {n m : ℕ} (ω : Fin m → Exact3Clause n) :
    (random3CNF ω).IsExactThreeDistinct := by
  intro c hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
  refine ⟨by simp [Exact3Clause.toClause], ?_⟩
  rw [Exact3Clause.toClause, List.map_map]
  exact (List.nodup_finRange 3).map (ω i).1.injective

/-- Resolution width three follows from the exact syntax of each hard clause. -/
theorem IsHard3CNF.width_eq_three {n : ℕ} {φ : CNF (Fin n)} (h : IsHard3CNF n φ)
    {c : Clause (Fin n)} (hc : c ∈ φ) : c.width = 3 :=
  (List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst (h.1 c hc).2)).trans (h.1 c hc).1

private theorem card_exact3Clause (n : ℕ) :
    Fintype.card (Exact3Clause n) = n.descFactorial 3 * 8 := by
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin]
  norm_num

private theorem card_exact3Clause_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < Fintype.card (Exact3Clause n) := by
  rw [card_exact3Clause]
  exact Nat.mul_pos (Nat.descFactorial_pos.2 hn) (by decide)

/-- Counting formula for `random3CNFFrac` under an explicit `[DecidablePred P]` instance. -/
theorem random3CNFFrac_eq {n m : ℕ} (P : (Fin m → Exact3Clause n) → Prop)
    [DecidablePred P] :
    random3CNFFrac n m P =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Fin m → Exact3Clause n) : ℝ) := by
  unfold random3CNFFrac
  congr 3
  ext ω
  simp

private theorem random3CNFFrac_le_one (n m : ℕ) (P : (Fin m → Exact3Clause n) → Prop) :
    random3CNFFrac n m P ≤ 1 := by
  classical
  rw [random3CNFFrac_eq]
  exact div_le_one_of_le₀
    (by exact_mod_cast (Finset.card_filter_le Finset.univ P).trans_eq Finset.card_univ)
    (by positivity)

private theorem random3CNFFrac_mono {n m : ℕ} {P Q : (Fin m → Exact3Clause n) → Prop}
    (h : ∀ ω, P ω → Q ω) :
    random3CNFFrac n m P ≤ random3CNFFrac n m Q := by
  classical
  rw [random3CNFFrac_eq, random3CNFFrac_eq]
  gcongr
  exact h _

private theorem random3CNFFrac_compl {n m : ℕ} (hn : 3 ≤ n)
    (P : (Fin m → Exact3Clause n) → Prop) :
    random3CNFFrac n m (fun ω => ¬ P ω) = 1 - random3CNFFrac n m P := by
  classical
  rw [random3CNFFrac_eq, random3CNFFrac_eq]
  have hpos : (0 : ℝ) < Fintype.card (Fin m → Exact3Clause n) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast pow_pos (card_exact3Clause_pos hn) m
  have hsum : (Finset.univ.filter P).card + (Finset.univ.filter fun ω => ¬ P ω).card =
      Fintype.card (Fin m → Exact3Clause n) := by
    simpa [Finset.card_univ] using Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  field_simp [hpos.ne']
  cast_linarith

private theorem random3CNFFrac_or_le {n m : ℕ} (P Q : (Fin m → Exact3Clause n) → Prop) :
    random3CNFFrac n m (fun ω => P ω ∨ Q ω) ≤
      random3CNFFrac n m P + random3CNFFrac n m Q := by
  classical
  rw [random3CNFFrac_eq, random3CNFFrac_eq, random3CNFFrac_eq, ← add_div]
  gcongr
  exact_mod_cast Finset.card_filter_le_add Finset.univ fun _ _ h => h

private theorem random3CNFFrac_exists_le {n m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → (Fin m → Exact3Clause n) → Prop) :
    random3CNFFrac n m (fun ω => ∃ i ∈ s, P i ω) ≤
      ∑ i ∈ s, random3CNFFrac n m (P i) := by
  classical
  simp only [random3CNFFrac_eq, ← Finset.sum_div]
  gcongr
  exact_mod_cast (Finset.card_le_card (t := s.biUnion fun i => Finset.univ.filter (P i))
    fun _ hω => by simpa using hω).trans Finset.card_biUnion_le

/-! ### Exponential unsatisfiability of random `3`-CNFs -/

/-- Exact fraction of `Exact3Clause n` satisfying a fixed assignment `σ`: `7 / 8`. -/
private theorem card_exact3Clause_sat {n : ℕ} (σ : Fin n → Bool) :
    (Finset.univ.filter fun cl : Exact3Clause n => cl.toClause.eval σ = true).card =
      Fintype.card (Fin 3 ↪ Fin n) * 7 := by
  classical
  have hiff (cl : Exact3Clause n) :
      cl.toClause.eval σ = true ↔ ¬ cl.2 = fun j => !σ (cl.1 j) := by
    simp only [Exact3Clause.toClause, Clause.eval_eq_true_iff, List.mem_map, List.mem_finRange,
      true_and, funext_iff, not_forall, exists_exists_eq_and]
    grind [Literal.eval]
  have hbad : (Finset.univ.filter fun cl : Exact3Clause n => cl.2 = fun j => !σ (cl.1 j)) =
      Finset.univ.image (fun e : Fin 3 ↪ Fin n => (e, fun j => !σ (e j))) := by
    ext ⟨e, b⟩
    simp [eq_comm]
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun cl : Exact3Clause n => cl.2 = fun j => !σ (cl.1 j)
  rw [Finset.filter_congr fun cl _ => hiff cl]
  rw [hbad, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h,
    Finset.card_univ, Finset.card_univ, card_exact3Clause] at hsum
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at hsum ⊢
  omega

/-- **Unsatisfiability union bound for random exact `3`-CNFs**:
`Pr[(random3CNF ω).Satisfiable] ≤ 2 ^ n * (7 / 8) ^ m`. -/
theorem random3CNFFrac_satisfiable_le {n m : ℕ} :
    random3CNFFrac n m (fun ω => (random3CNF ω).Satisfiable) ≤
      (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ m := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card (Fin 3 ↪ Fin n)) with h0 | hpos
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine (random3CNFFrac_le_one n 0 _).trans ?_
      rw [pow_zero, mul_one]
      exact one_le_pow₀ (by norm_num)
    · have hcard0 : Fintype.card (Fin m → Exact3Clause n) = 0 := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, h0, zero_mul, zero_pow hm.ne']
      rw [random3CNFFrac_eq, hcard0, Nat.cast_zero, div_zero]
      positivity
  have h1 : random3CNFFrac n m (fun ω => (random3CNF ω).Satisfiable) ≤
      ∑ σ : Fin n → Bool, random3CNFFrac n m (fun ω => (random3CNF ω).eval σ = true) :=
    (random3CNFFrac_mono fun _ ⟨σ, hσ⟩ => ⟨σ, Finset.mem_univ σ, hσ⟩).trans
      (random3CNFFrac_exists_le _ _)
  have heach (σ : Fin n → Bool) :
      random3CNFFrac n m (fun ω => (random3CNF ω).eval σ = true) = (7 / 8 : ℝ) ^ m := by
    rw [random3CNFFrac_eq]
    have hfilt : Finset.univ.filter (fun ω : Fin m → Exact3Clause n =>
        (random3CNF ω).eval σ = true) =
        Fintype.piFinset fun _ : Fin m =>
          Finset.univ.filter fun cl : Exact3Clause n => cl.toClause.eval σ = true := by
      ext ω
      simp [Fintype.mem_piFinset, random3CNF, CNF.eval_eq_true_iff]
    rw [hfilt, Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin,
      card_exact3Clause_sat, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    have hposR : (0 : ℝ) < Fintype.card (Fin 3 ↪ Fin n) := by exact_mod_cast hpos
    push_cast
    rw [← div_pow]
    congr 1
    field_simp [hposR.ne']
  exact h1.trans_eq (by simp [heach, Fintype.card_bool, Fintype.card_fin])

/-- At clause density `m = 6 * n`, `Pr[(random3CNF ω).Satisfiable] ≤ (117649 / 131072) ^ n`. -/
theorem random3CNFFrac_satisfiable_six_mul_le {n : ℕ} :
    random3CNFFrac n (6 * n) (fun ω => (random3CNF ω).Satisfiable) ≤
      (117649 / 131072 : ℝ) ^ n := by
  calc random3CNFFrac n (6 * n) (fun ω => (random3CNF ω).Satisfiable)
      ≤ (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (6 * n) := random3CNFFrac_satisfiable_le
    _ = (2 * (7 / 8 : ℝ) ^ 6) ^ n := by rw [pow_mul, ← mul_pow]
    _ = (117649 / 131072 : ℝ) ^ n := by norm_num

/-! ### Elementary combinatorial estimates for the first-moment expansion bound -/

/-- Falling-factorial ratio bound: `(u.descFactorial 3 : ℝ) / n.descFactorial 3 ≤ (u / n) ^ 3`
for `3 ≤ n` and `u ≤ n`. -/
private theorem descFactorial_three_div_le {u n : ℕ} (hn : 3 ≤ n) (hun : u ≤ n) :
    (u.descFactorial 3 : ℝ) / (n.descFactorial 3 : ℝ) ≤ ((u : ℝ) / (n : ℝ)) ^ 3 := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num)]
  exact Nat.choose_div_choose_le_pow hun (by omega) 3 hn

/-- Partial geometric sum bound `∑ i ∈ Icc a b, (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2 : ℝ) ^ a`. -/
private theorem sum_Icc_half_pow_le (a b : ℕ) :
    ∑ i ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2 : ℝ) ^ a := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h1 : ((1 / 2 : ℝ) ^ (b + 1 - a) - 1) / (1 / 2 - 1) =
      2 * (1 - (1 / 2 : ℝ) ^ (b + 1 - a)) := by ring
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b + 1 - a) := by positivity
  have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
  nlinarith

/-! ### First-moment boundary-expansion bound for random `3`-CNFs -/

/-- Exact probability that every clause indexed by `I` lands entirely inside `U`:
`((#U).descFactorial 3 / n.descFactorial 3) ^ #I`. -/
private theorem random3CNFFrac_clauses_in_subset {n m : ℕ} (hn : 3 ≤ n)
    (I : Finset (Fin m)) (U : Finset (Fin n)) :
    random3CNFFrac n m (fun ω => ∀ i ∈ I, ∀ j : Fin 3, (ω i).1 j ∈ U) ≤
      ((U.card : ℝ) / (n : ℝ)) ^ (3 * I.card) := by
  classical
  let B : Finset (Exact3Clause n) :=
    Finset.univ.filter fun cl : Exact3Clause n => ∀ j : Fin 3, cl.1 j ∈ U
  have hBcard : B.card = U.card.descFactorial 3 * 8 := by
    have hcard : B.card = Fintype.card ((Fin 3 ↪ ↥U) × (Fin 3 → Bool)) :=
      (Fintype.card_coe B).symm.trans <| Fintype.card_congr
        ⟨fun ⟨⟨f, b⟩, hf⟩ => (f.codRestrict (U : Set (Fin n)) (Finset.mem_filter.1 hf).2, b),
         fun ⟨g, b⟩ => ⟨(g.trans (Function.Embedding.subtype _), b),
           Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => (g j).property⟩⟩,
         fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [hcard, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_coe,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hfilt : Finset.univ.filter (fun ω : Fin m → Exact3Clause n =>
      ∀ i ∈ I, ∀ j : Fin 3, (ω i).1 j ∈ U) =
      Fintype.piFinset fun i : Fin m => if i ∈ I then B else Finset.univ := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, B]
    refine forall_congr' fun i => ?_
    split_ifs <;> simp_all
  have hprod : ∏ i : Fin m, (if i ∈ I then B else Finset.univ).card =
      B.card ^ I.card * (Fintype.card (Exact3Clause n)) ^ (Iᶜ).card := by
    have hc : Finset.univ.filter (· ∉ I) = Iᶜ := by
      ext i
      simp
    simp [apply_ite Finset.card, Finset.prod_ite, hc]
  rw [random3CNFFrac_eq, hfilt, Fintype.card_piFinset, hprod, Fintype.card_fun,
    ← Finset.card_add_card_compl I, pow_add]
  have hCpos : (0 : ℝ) < Fintype.card (Exact3Clause n) := by
    exact_mod_cast card_exact3Clause_pos hn
  push_cast
  rw [mul_div_mul_right _ _ (by positivity), ← div_pow, hBcard, card_exact3Clause]
  push_cast
  rw [mul_div_mul_right _ _ (by norm_num), pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (descFactorial_three_div_le hn ((Finset.card_le_univ U).trans_eq (Fintype.card_fin n))) _

/-- Single-size `s` term bound in the first-moment union bound for `(r, 1, 5)`-boundary
expansion. -/
private theorem single_size_expansion_term_le {n s : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s) :
    let u := (8 * s - 1) / 5
    ((6 * n).choose s : ℝ) * (n.choose u : ℝ) * ((u : ℝ) / (n : ℝ)) ^ (3 * s) ≤
      (324 : ℝ) ^ s * (2 * (s : ℝ) / (n : ℝ)) ^ (2 * s - u) := by
  intro u
  have hu1 : 1 ≤ u := by omega
  have hu2s : u ≤ 2 * s := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu1
  have hch1 : ((6 * n).choose s : ℝ) ≤ (18 * (n : ℝ) / s) ^ s := by
    simpa [← mul_assoc, show (3 : ℝ) * 6 = 18 by norm_num] using
      Nat.choose_le_three_mul_div_pow (6 * n) s
  have hch2 : (n.choose u : ℝ) ≤ (3 * (n : ℝ) / u) ^ u := Nat.choose_le_three_mul_div_pow n u
  calc ((6 * n).choose s : ℝ) * (n.choose u : ℝ) * ((u : ℝ) / n) ^ (3 * s)
      ≤ (18 * (n : ℝ) / s) ^ s * (3 * (n : ℝ) / u) ^ u * ((u : ℝ) / n) ^ (3 * s) := by gcongr
    _ = (18 : ℝ) ^ s * (3 : ℝ) ^ u * ((u : ℝ) / s) ^ s * ((u : ℝ) / n) ^ (2 * s - u) := by
        have hpow (x : ℝ) : x ^ (3 * s) = x ^ s * x ^ u * x ^ (2 * s - u) := by
          rw [← pow_add, ← pow_add, show s + u + (2 * s - u) = 3 * s by omega]
        simp only [div_pow, mul_pow, hpow]
        field_simp
    _ ≤ (18 : ℝ) ^ s * ((3 : ℝ) ^ 2) ^ s * (2 : ℝ) ^ s * (2 * (s : ℝ) / n) ^ (2 * s - u) := by
        rw [← pow_mul]
        gcongr
        · norm_num
        · exact (div_le_iff₀ hs_pos).2 (by exact_mod_cast hu2s)
        · exact_mod_cast hu2s
    _ = (324 : ℝ) ^ s * (2 * (s : ℝ) / n) ^ (2 * s - u) := by
        rw [← mul_pow, ← mul_pow]
        norm_num

/-- Deterministic reduction from failure of `(r, 1, 5)`-boundary expansion on a `6n`-clause exact
`3`-CNF to a clause-index subset `I` of size `s ∈ [2, r]` whose variables all lie inside a subset
`U ⊆ Fin n` of size `(8 * s - 1) / 5`. -/
private theorem exists_dense_subset_of_not_isBoundaryExpander {n r : ℕ}
    (hr : (8 * r - 1) / 5 ≤ n) (ω : Fin (6 * n) → Exact3Clause n)
    (hnot : ¬ (random3CNF ω).IsBoundaryExpander r 1 5) :
    ∃ s ∈ Finset.Icc 2 r,
      ∃ I ∈ (Finset.univ : Finset (Fin (6 * n))).powersetCard s,
        ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard ((8 * s - 1) / 5),
          ∀ i ∈ I, ∀ j : Fin 3, (ω i).1 j ∈ U := by
  classical
  have hnotv : ¬ ∀ S ⊆ (random3CNF ω).toFinset, S.card ≤ r →
      (5 * 3 + 1) * S.card ≤ 2 * 5 * (configVars S).card := fun hv =>
    hnot (isBoundaryExpander_of_vertexExpansion
      (fun _ hA => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hA
        exact (width_toClause_eq_three (ω i)).le) hv)
  push Not at hnotv
  obtain ⟨S, hSsub, hSr, hSlt⟩ := hnotv
  have hS2 : 2 ≤ S.card := by
    by_contra hlt2
    rcases Nat.eq_zero_or_pos S.card with h0 | h1
    · omega
    obtain ⟨A, rfl⟩ := Finset.card_eq_one.1 (by omega : S.card = 1)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (hSsub (Finset.mem_singleton_self A)))
    simp [configVars, clauseVars_toClause,
      Finset.card_image_of_injective _ (ω i).1.injective] at hSlt
  choose idx hidx using fun A (hA : A ∈ S) => show ∃ i : Fin (6 * n), (ω i).toClause = A by
    simpa [random3CNF] using List.mem_toFinset.1 (hSsub hA)
  let I : Finset (Fin (6 * n)) := S.attach.image fun a => idx a.val a.property
  have hIcard : I.card = S.card := by
    rw [Finset.card_image_of_injective _ fun a b hab =>
        Subtype.ext (by rw [← hidx a.val a.property, ← hidx b.val b.property, hab]),
      Finset.card_attach]
  obtain ⟨U, hUsub, hUeq⟩ := Finset.exists_superset_card_eq
    (s := configVars S) (n := (8 * S.card - 1) / 5) (by omega)
    (by simpa only [Finset.card_univ, Fintype.card_fin] using
      show (8 * S.card - 1) / 5 ≤ n by omega)
  refine ⟨S.card, Finset.mem_Icc.2 ⟨hS2, hSr⟩,
    I, Finset.mem_powersetCard.2 ⟨Finset.subset_univ I, hIcard⟩,
    U, Finset.mem_powersetCard.2 ⟨Finset.subset_univ U, hUeq⟩, fun i hi j => ?_⟩
  obtain ⟨⟨A, hAS⟩, -, rfl⟩ := Finset.mem_image.1 hi
  have hmem : (ω (idx A hAS)).1 j ∈ clauseVars (ω (idx A hAS)).toClause := by
    rw [clauseVars_toClause]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [hidx A hAS] at hmem
  exact hUsub (mem_configVars.2 ⟨A, hAS, hmem⟩)

/-- Shared 5th-power tail bound for a single term of the first-moment expansion sum: for `5 * k ≤ s`
and `0 ≤ t ≤ (1 / 2) ^ 5`, if `2 * s / n ≤ 1` and `324 ^ 5 * (2 * s / n) ^ 2 ≤ t`, then the `s`-th
term is at most `(32 * t) ^ k * (1 / 2) ^ s`. -/
private theorem expansion_term_le_of_pow5 {n s k : ℕ} {t : ℝ}
    (hks : 5 * k ≤ s) (ht0 : 0 ≤ t) (ht : t ≤ (1 / 2 : ℝ) ^ 5)
    (hq1 : 2 * (s : ℝ) / (n : ℝ) ≤ 1)
    (hbase : (324 : ℝ) ^ 5 * (2 * (s : ℝ) / (n : ℝ)) ^ 2 ≤ t) :
    (324 : ℝ) ^ s * (2 * (s : ℝ) / (n : ℝ)) ^ (2 * s - (8 * s - 1) / 5) ≤
      (32 * t) ^ k * (1 / 2 : ℝ) ^ s := by
  have hshift : (32 * t) ^ k * (1 / 2 : ℝ) ^ s = t ^ k * (1 / 2 : ℝ) ^ (s - 5 * k) := by
    have hpow : (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) ^ (5 * k) * (1 / 2 : ℝ) ^ (s - 5 * k) := by
      rw [← pow_add, Nat.add_sub_of_le hks]
    rw [hpow, ← mul_assoc, pow_mul, ← mul_pow, show 32 * t * (1 / 2 : ℝ) ^ 5 = t by ring]
  rw [hshift]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).1 ?_
  calc ((324 : ℝ) ^ s * (2 * (s : ℝ) / n) ^ (2 * s - (8 * s - 1) / 5)) ^ 5
      = (324 : ℝ) ^ (5 * s) * (2 * (s : ℝ) / n) ^ (5 * (2 * s - (8 * s - 1) / 5)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s 5, mul_comm _ 5]
    _ ≤ (324 : ℝ) ^ (5 * s) * (2 * (s : ℝ) / n) ^ (2 * s) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hq1 (by omega))
          (by positivity)
    _ = ((324 : ℝ) ^ 5 * (2 * (s : ℝ) / n) ^ 2) ^ s := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ t ^ s := by gcongr
    _ = t ^ (5 * k) * t ^ (s - 5 * k) := by rw [← pow_add, Nat.add_sub_of_le hks]
    _ ≤ t ^ (5 * k) * ((1 / 2 : ℝ) ^ 5) ^ (s - 5 * k) := by gcongr
    _ = (t ^ k * (1 / 2 : ℝ) ^ (s - 5 * k)) ^ 5 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k 5, mul_comm 5 (s - 5 * k)]

/-- Analytic bound on the first-moment sum over `2 ≤ s ≤ n / 2 ^ 25`, splitting into
`{2, 3, 4}`, `[5, ⌊√n⌋]`, and `[⌊√n⌋ + 1, n / 2 ^ 25]`. -/
private theorem sum_Icc_expansion_terms_le {n : ℕ} (hn : 2 ^ 51 ≤ n) :
    ∑ s ∈ Finset.Icc (2 : ℕ) (n / 2 ^ 25),
        (324 : ℝ) ^ s * (2 * (s : ℝ) / (n : ℝ)) ^ (2 * s - (8 * s - 1) / 5) ≤
      (324 ^ 2 * 4 + 324 ^ 3 * 36 + 324 ^ 4 * 64 + 8 * 324 ^ 5 : ℝ) / (n : ℝ) +
        (1 / 2 : ℝ) ^ Nat.sqrt n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let r : ℕ := n / 2 ^ 25
  let f : ℕ → ℝ := fun s => (324 : ℝ) ^ s * (2 * (s : ℝ) / (n : ℝ)) ^ (2 * s - (8 * s - 1) / 5)
  have hsqrt_ge : 5 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hsqrt_le_r : Nat.sqrt n ≤ r := by
    have : 2 ^ 25 + 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
    have : (2 ^ 25 + 1) * Nat.sqrt n ≤ n := by nlinarith [Nat.sqrt_le n]
    omega
  have hsplit : ∑ s ∈ Finset.Icc 2 r, f s =
      (f 2 + f 3 + f 4) + (∑ s ∈ Finset.Icc 5 (Nat.sqrt n), f s) +
        (∑ s ∈ Finset.Icc (Nat.sqrt n + 1) r, f s) := by
    simp only [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
    rw [← Finset.sum_Ico_consecutive f (by omega : 2 ≤ 5) (by omega : 5 ≤ r + 1),
      ← Finset.sum_Ico_consecutive f (by omega : 5 ≤ Nat.sqrt n + 1) (by omega),
      show Finset.Ico 2 5 = {2, 3, 4} by decide]
    simp [add_assoc]
  have hsmall : f 2 + f 3 + f 4 ≤ (324 ^ 2 * 4 + 324 ^ 3 * 36 + 324 ^ 4 * 64 : ℝ) / n := by
    have h1 : (n : ℝ)⁻¹ ^ 2 ≤ (n : ℝ)⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ hn_pos (by cast_nlinarith)
    simp only [f, Nat.cast_ofNat]
    ring_nf
    linarith
  have hmid : ∑ s ∈ Finset.Icc 5 (Nat.sqrt n), f s ≤ (8 * 324 ^ 5 : ℝ) / n := by
    have hBn : (4 * 324 ^ 5 : ℝ) / n ≤ (1 / 2 : ℝ) ^ 5 :=
      (div_le_iff₀ hn_pos).2 (by cast_linarith)
    have hterm : ∀ s ∈ Finset.Icc 5 (Nat.sqrt n),
        f s ≤ 32 * ((4 * 324 ^ 5 : ℝ) / n) * (1 / 2 : ℝ) ^ s := by
      intro s hs
      simp only [Finset.mem_Icc] at hs
      have hsq : (2 * (s : ℝ) / n) ^ 2 ≤ 4 / n := by
        have : s ^ 2 ≤ n := (sq s ▸ Nat.mul_le_mul hs.2 hs.2).trans (Nat.sqrt_le n)
        rw [div_pow, div_le_div_iff₀ (by positivity) hn_pos]
        cast_nlinarith
      simpa only [pow_one] using expansion_term_le_of_pow5 (k := 1) (by omega) (by positivity) hBn
        ((div_le_one hn_pos).2 (by cast_linarith [show 2 * s ≤ n by omega]))
        ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))
    refine ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm).trans ?_
    exact (mul_le_mul_of_nonneg_left (sum_Icc_half_pow_le 5 (Nat.sqrt n)) (by positivity)).trans_eq
      (by ring)
  have htail : ∑ s ∈ Finset.Icc (Nat.sqrt n + 1) r, f s ≤ (1 / 2 : ℝ) ^ Nat.sqrt n := by
    refine ((Finset.sum_le_sum fun s hs => ?_).trans (sum_Icc_half_pow_le _ _)).trans_eq (by ring)
    simp only [Finset.mem_Icc] at hs
    have hq : 2 * (s : ℝ) / n ≤ 1 / (2 ^ 24 : ℝ) :=
      (div_le_div_iff₀ hn_pos (by positivity)).2
        (by cast_linarith [show 2 * s * 2 ^ 24 ≤ n by omega])
    simpa only [pow_zero, one_mul] using expansion_term_le_of_pow5 (k := 0) (by omega)
      (by positivity) le_rfl (hq.trans (by norm_num))
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) (by positivity)).trans
        (by norm_num))
  change ∑ s ∈ Finset.Icc 2 r, f s ≤ _
  rw [add_div]
  linarith

/-- **First-moment boundary-expansion theorem for random `3`-CNFs**:
for `n ≥ 2 ^ 51`, a random `6n`-clause exact `3`-CNF fails to be an
`(n / 2 ^ 25, 1 / 5)`-boundary expander with probability at most `C₀ / n + (1 / 2) ^ ⌊√n⌋`. -/
theorem random3CNFFrac_not_isBoundaryExpander_le {n : ℕ} (hn : 2 ^ 51 ≤ n) :
    random3CNFFrac n (6 * n) (fun ω => ¬ (random3CNF ω).IsBoundaryExpander (n / 2 ^ 25) 1 5) ≤
      (324 ^ 2 * 4 + 324 ^ 3 * 36 + 324 ^ 4 * 64 + 8 * 324 ^ 5 : ℝ) / (n : ℝ) +
        (1 / 2 : ℝ) ^ Nat.sqrt n := by
  classical
  have hn3 : 3 ≤ n := by omega
  let r : ℕ := n / 2 ^ 25
  refine (random3CNFFrac_mono
    (exists_dense_subset_of_not_isBoundaryExpander (r := r) (by omega))).trans ?_
  refine (random3CNFFrac_exists_le _ _).trans ((Finset.sum_le_sum fun s hs => ?_).trans
    (sum_Icc_expansion_terms_le hn))
  simp only [Finset.mem_Icc] at hs
  refine (random3CNFFrac_exists_le _ _).trans ?_
  refine (Finset.sum_le_sum fun I hI => (random3CNFFrac_exists_le _ _).trans <|
    Finset.sum_le_sum (g := fun _ => ((((8 * s - 1) / 5 : ℕ) : ℝ) / n) ^ (3 * s))
      fun U hU => ?_).trans ?_
  · simpa only [(Finset.mem_powersetCard.1 hI).2, (Finset.mem_powersetCard.1 hU).2] using
      random3CNFFrac_clauses_in_subset hn3 I U
  · simpa only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc] using single_size_expansion_term_le hn3 hs.1

/-! ### Simultaneous hardness from unsatisfiability + boundary expansion -/

/-- Any unsatisfiable `(n / 2 ^ 25, 1 / 5)`-boundary-expanding sample `ω` (`n ≥ 12 * 2 ^ 29`)
satisfies all six resolution lower bounds simultaneously (`IsHard3CNF`). -/
theorem isHard3CNF_of_random3CNF {n : ℕ} (hn : 12 * 2 ^ 29 ≤ n)
    {ω : Fin (6 * n) → Exact3Clause n}
    (hunsat : ¬ (random3CNF ω).Satisfiable)
    (hexp : (random3CNF ω).IsBoundaryExpander (n / 2 ^ 25) 1 5) :
    IsHard3CNF n (random3CNF ω) := by
  have hk3 : ∀ A ∈ random3CNF ω, A.width ≤ 3 := fun _ hA => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hA
    exact (width_toClause_eq_three (ω i)).le
  have hvars : (random3CNF ω).vars.toFinset.card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  let r : ℕ := n / 2 ^ 25
  let W : ℕ := n / 2 ^ 29
  have hr1 : 1 ≤ r := by omega
  have h5W : 5 * W ≤ 1 * (r / 2 + 1) := by omega
  refine ⟨isExactThreeDistinct_random3CNF ω, hunsat,
    fun _ hw => Nat.le_of_mul_le_mul_left
      (h5W.trans (width_lower_of_isBoundaryExpander hr1 hexp hw)) (by decide),
    ?_, ?_, ?_,
    fun _ => totalSpace_lower_of_isBoundaryExpander hr1 (by decide)
      hk3 hexp h5W (by omega),
    fun T => by
      simpa only [show W + 2 - 3 = W - 1 by omega] using
        treeLikeSize_lower_of_isBoundaryExpander hr1 (by decide)
          hk3 hexp h5W (by omega) (by omega) T⟩
  · intro s hs
    have hexp_bound := exp_le_of_refutableInSize_of_isBoundaryExpander hr1
      (by decide) hk3 hvars hexp h5W (by omega) hs
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsq := pow_le_pow_left₀ (by positivity)
      (by cast_linarith [show n ≤ (W + 1) * 2 ^ 29 by omega, show 12 ≤ W by omega] :
        (n : ℝ) / 2 ^ 30 ≤ (W : ℝ) - 3 - 2) 2
    refine (Real.exp_le_exp.2 ?_).trans hexp_bound
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    cast_nlinarith
  · intro s hs
    have := clauseSpace_lower_of_isBoundaryExpander hr1 hk3 hexp hs
    omega
  · intro s hs
    have := varSpace_lower_of_isBoundaryExpander hr1 hk3 hexp hs
    omega

/-! ### Headline w.h.p. convergence and deterministic existence theorems -/

/-- **Chvátal–Szemerédi, Ben-Sasson–Wigderson, and Ben-Sasson–Galesi resolution hardness of random
`3`-CNFs w.h.p.** [Chvátal and Szemerédi, Theorem 1][ChvatalSzemeredi1988]
[Ben-Sasson and Wigderson, Section 4.3, Theorem 4.19][BenSassonWigderson2001]
[Ben-Sasson and Galesi, Theorem 5.2][BenSassonGalesi2003]: as `n → ∞`, a uniformly random
`6n`-clause exact `3`-CNF on `Fin n` satisfies `IsHard3CNF` (unsatisfiable, `Ω(n)` width,
`exp(Ω(n))` DAG size, `Ω(n)` clause and variable space, `Ω(n²)` total space, and `2 ^ Ω(n)`
tree-like size) with probability tending to `1`. -/
theorem tendsto_random3CNFFrac_isHard3CNF :
    Tendsto (fun n => random3CNFFrac n (6 * n) (fun ω => IsHard3CNF n (random3CNF ω)))
      atTop (𝓝 1) := by
  let C₀ : ℝ := 324 ^ 2 * 4 + 324 ^ 3 * 36 + 324 ^ 4 * 64 + 8 * 324 ^ 5
  let err : ℕ → ℝ := fun n =>
    (117649 / 131072 : ℝ) ^ n + (C₀ / (n : ℝ) + (1 / 2 : ℝ) ^ Nat.sqrt n)
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 117649 / 131072)
      (by norm_num)
    have h2 : Tendsto (fun n : ℕ => C₀ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp
      (tendsto_atTop_atTop.2 fun N => ⟨N ^ 2, fun n hn => Nat.le_sqrt.2 (by simpa [sq] using hn)⟩)
    simpa only [err, Function.comp_def, add_zero] using h1.add (h2.add h3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using tendsto_const_nhds.sub herr_tend) tendsto_const_nhds ?_
    (Eventually.of_forall fun n => random3CNFFrac_le_one n (6 * n) _)
  filter_upwards [eventually_ge_atTop (2 ^ 51)] with n hn
  have hsub : random3CNFFrac n (6 * n) (fun ω => ¬ IsHard3CNF n (random3CNF ω)) ≤
      random3CNFFrac n (6 * n) (fun ω => (random3CNF ω).Satisfiable ∨
        ¬ (random3CNF ω).IsBoundaryExpander (n / 2 ^ 25) 1 5) :=
    random3CNFFrac_mono fun _ hnot => by
      by_contra hboth
      push Not at hboth
      exact hnot (isHard3CNF_of_random3CNF (by omega) hboth.1 hboth.2)
  have hfail := hsub.trans ((random3CNFFrac_or_le _ _).trans
    (add_le_add random3CNFFrac_satisfiable_six_mul_le
      (random3CNFFrac_not_isBoundaryExpander_le hn)))
  have hcompl := random3CNFFrac_compl (m := 6 * n) (by omega) fun ω => IsHard3CNF n (random3CNF ω)
  dsimp only [err, C₀]
  linarith

/-- **Deterministic existence of hard `6n`-clause exact `3`-CNFs**: for all sufficiently large `n`,
there exists an unsatisfiable exact `3`-CNF `φ` on `Fin n` with `6 * n` clauses simultaneously
satisfying `Ω(n)` width, `exp(Ω(n))` DAG size, `Ω(n)` clause and variable space, `Ω(n²)` total
space, and `2 ^ Ω(n)` tree-like size lower bounds. -/
theorem exists_isHard3CNF_eventually :
    ∀ᶠ n in atTop, ∃ φ : CNF (Fin n), φ.length = 6 * n ∧ IsHard3CNF n φ := by
  filter_upwards [tendsto_random3CNFFrac_isHard3CNF.eventually (lt_mem_nhds zero_lt_one)] with n hn
  classical
  have hcard : 0 < (Finset.univ.filter fun ω : Fin (6 * n) → Exact3Clause n =>
      IsHard3CNF n (random3CNF ω)).card := by
    by_contra h0
    simp [random3CNFFrac, Nat.eq_zero_of_not_pos h0] at hn
  obtain ⟨ω, hω⟩ := Finset.card_pos.1 hcard
  exact ⟨random3CNF ω, by simp [random3CNF], (Finset.mem_filter.1 hω).2⟩

end CNF

end Cslib.Logic.PL
