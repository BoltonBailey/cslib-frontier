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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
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
  simp only [clauseVars, Exact3Clause.toClause, Finset.mem_image, List.mem_toFinset,
    List.mem_map, List.mem_finRange, true_and, Finset.mem_univ]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(cl.1 j, cl.2 j), ⟨j, rfl⟩, rfl⟩

/-- Every `Exact3Clause n` has exact width `3`. -/
theorem width_toClause_eq_three {n : ℕ} (cl : Exact3Clause n) : cl.toClause.width = 3 := by
  have hle : cl.toClause.width ≤ 3 :=
    (List.toFinset_card_le _).trans (by simp [Exact3Clause.toClause])
  have hge : 3 ≤ cl.toClause.width := by
    calc 3 = (Finset.univ : Finset (Fin 3)).card := by simp
      _ = (Finset.univ.image cl.1).card := (Finset.card_image_of_injective _ cl.1.injective).symm
      _ = (clauseVars cl.toClause).card := by rw [clauseVars_toClause]
      _ ≤ cl.toClause.width := card_clauseVars_le_width cl.toClause
  omega

/-- Every sampled clause has three slots and three distinct underlying variables. -/
theorem isExactThreeDistinct_random3CNF {n m : ℕ} (ω : Fin m → Exact3Clause n) :
    (random3CNF ω).IsExactThreeDistinct := by
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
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

private theorem descFactorial_three_pos {n : ℕ} (hn : 3 ≤ n) : 0 < n.descFactorial 3 := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
  have : 0 < n := by omega
  have : 0 < n - 1 := by omega
  have : 0 < n - 2 := by omega
  positivity

private theorem card_exact3Clause_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < Fintype.card (Exact3Clause n) := by
  rw [card_exact3Clause]
  have h1 := descFactorial_three_pos hn
  positivity

private theorem card_sample_pos {n m : ℕ} (hn : 3 ≤ n) :
    0 < Fintype.card (Fin m → Exact3Clause n) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact pow_pos (card_exact3Clause_pos hn) m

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
  rcases Nat.eq_zero_or_pos (Fintype.card (Fin m → Exact3Clause n)) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast (Finset.card_filter_le Finset.univ P).trans_eq (Finset.card_univ)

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
  have hpos : (0 : ℝ) < (Fintype.card (Fin m → Exact3Clause n) : ℝ) :=
    by exact_mod_cast card_sample_pos (m := m) hn
  have hdisj : Disjoint (Finset.univ.filter fun ω => ¬ P ω) (Finset.univ.filter P) :=
    Finset.disjoint_left.2 fun ω h1 h2 => (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hunion : (Finset.univ.filter fun ω => ¬ P ω) ∪ (Finset.univ.filter P) = Finset.univ := by
    ext ω; by_cases hP : P ω <;> simp [hP]
  have hsum : (Finset.univ.filter (fun ω => ¬ P ω)).card + (Finset.univ.filter P).card =
      Fintype.card (Fin m → Exact3Clause n) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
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
  simp only [random3CNFFrac_eq]
  rw [← Finset.sum_div]
  gcongr
  have hsub : Finset.univ.filter (fun ω => ∃ i ∈ s, P i ω) ⊆
      s.biUnion (fun i => Finset.univ.filter (P i)) := fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hω ⊢
    exact hω
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-! ### Exponential unsatisfiability of random `3`-CNFs -/

/-- Exact fraction of `Exact3Clause n` satisfying a fixed assignment `σ`: `7 / 8`. -/
private theorem card_exact3Clause_sat {n : ℕ} (σ : Fin n → Bool) :
    (Finset.univ.filter fun cl : Exact3Clause n => cl.toClause.eval σ = true).card =
      Fintype.card (Fin 3 ↪ Fin n) * 7 := by
  classical
  have hiff : ∀ cl : Exact3Clause n,
      cl.toClause.eval σ = true ↔ cl.2 ≠ fun j => !σ (cl.1 j) := by
    intro cl
    simp only [Exact3Clause.toClause, Clause.eval_eq_true_iff, List.mem_map, List.mem_finRange,
      true_and, ne_eq, funext_iff, not_forall]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hj⟩
      refine ⟨j, ?_⟩
      cases hσ : σ (cl.1 j) <;> cases hb : cl.2 j <;> simp_all
    · rintro ⟨j, hj⟩
      refine ⟨(cl.1 j, cl.2 j), ⟨j, rfl⟩, ?_⟩
      cases hσ : σ (cl.1 j) <;> cases hb : cl.2 j <;> simp_all
  let eSat : { cl : Exact3Clause n // cl.toClause.eval σ = true } ≃
      Σ e : Fin 3 ↪ Fin n, { b : Fin 3 → Bool // b ≠ fun j => !σ (e j) } :=
    { toFun := fun ⟨⟨e, b⟩, h⟩ => ⟨e, ⟨b, (hiff (e, b)).1 h⟩⟩
      invFun := fun ⟨e, ⟨b, hb⟩⟩ => ⟨(e, b), (hiff (e, b)).2 hb⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have hcard1 : (Finset.univ.filter fun cl : Exact3Clause n => cl.toClause.eval σ = true).card =
      Fintype.card { cl : Exact3Clause n // cl.toClause.eval σ = true } :=
    (Fintype.card_subtype _).symm
  rw [hcard1, Fintype.card_congr eSat, Fintype.card_sigma]
  have hfiber : ∀ e : Fin 3 ↪ Fin n,
      Fintype.card { b : Fin 3 → Bool // b ≠ fun j => !σ (e j) } = 7 := fun e => by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    norm_num
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Unsatisfiability union bound for random exact `3`-CNFs**:
`Pr[(random3CNF ω).Satisfiable] ≤ 2 ^ n * (7 / 8) ^ m`. -/
theorem random3CNFFrac_satisfiable_le {n m : ℕ} (hn : 3 ≤ n) :
    random3CNFFrac n m (fun ω => (random3CNF ω).Satisfiable) ≤
      (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ m := by
  classical
  have h1 : random3CNFFrac n m (fun ω => (random3CNF ω).Satisfiable) ≤
      ∑ σ : Fin n → Bool, random3CNFFrac n m (fun ω => (random3CNF ω).eval σ = true) := by
    have hrew := random3CNFFrac_exists_le (n := n) (m := m)
      (Finset.univ : Finset (Fin n → Bool)) (fun σ ω => (random3CNF ω).eval σ = true)
    refine (random3CNFFrac_mono fun ω hω => ?_).trans hrew
    obtain ⟨σ, hσ⟩ := hω
    exact ⟨σ, Finset.mem_univ σ, hσ⟩
  have heach : ∀ σ : Fin n → Bool,
      random3CNFFrac n m (fun ω => (random3CNF ω).eval σ = true) = (7 / 8 : ℝ) ^ m := by
    intro σ
    rw [random3CNFFrac_eq]
    let A : Finset (Exact3Clause n) :=
      Finset.univ.filter fun cl : Exact3Clause n => cl.toClause.eval σ = true
    have hfilt : Finset.univ.filter (fun ω : Fin m → Exact3Clause n =>
        (random3CNF ω).eval σ = true) = Fintype.piFinset (fun _ : Fin m => A) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A,
        random3CNF, CNF.eval_eq_true_iff, List.mem_map, List.mem_finRange, true_and]
      constructor
      · intro h i
        exact h _ ⟨i, rfl⟩
      · rintro h _ ⟨i, rfl⟩
        exact h i
    rw [hfilt, Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin,
      card_exact3Clause_sat, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    have hpos : (0 : ℝ) < (Fintype.card (Fin 3 ↪ Fin n) : ℝ) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast descFactorial_three_pos hn
    push_cast
    rw [← div_pow]
    congr 1
    field_simp [hpos.ne']
  calc random3CNFFrac n m (fun ω => (random3CNF ω).Satisfiable)
      ≤ ∑ σ : Fin n → Bool, random3CNFFrac n m (fun ω => (random3CNF ω).eval σ = true) := h1
    _ = ∑ _σ : Fin n → Bool, (7 / 8 : ℝ) ^ m := Finset.sum_congr rfl fun σ _ => heach σ
    _ = (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ m := by
      simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]

/-- At clause density `m = 6 * n`, `Pr[(random3CNF ω).Satisfiable] ≤ (117649 / 131072) ^ n`. -/
theorem random3CNFFrac_satisfiable_six_mul_le {n : ℕ} (hn : 3 ≤ n) :
    random3CNFFrac n (6 * n) (fun ω => (random3CNF ω).Satisfiable) ≤
      (117649 / 131072 : ℝ) ^ n := by
  calc random3CNFFrac n (6 * n) (fun ω => (random3CNF ω).Satisfiable)
      ≤ (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (6 * n) := random3CNFFrac_satisfiable_le hn
    _ = (2 * (7 / 8 : ℝ) ^ 6) ^ n := by rw [pow_mul, ← mul_pow]
    _ = (117649 / 131072 : ℝ) ^ n := by norm_num

/-! ### Elementary combinatorial estimates for the first-moment expansion bound -/

/-- Falling-factorial ratio bound: `(u.descFactorial 3 : ℝ) / n.descFactorial 3 ≤ (u / n) ^ 3`
for `3 ≤ n` and `u ≤ n`. -/
private theorem descFactorial_three_div_le {u n : ℕ} (hn : 3 ≤ n) (hun : u ≤ n) :
    (u.descFactorial 3 : ℝ) / (n.descFactorial 3 : ℝ) ≤ ((u : ℝ) / (n : ℝ)) ^ 3 := by
  have h1 : n * (u - 1) ≤ u * (n - 1) := by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp
    · zify [hu, show 1 ≤ n by omega]
      nlinarith
  have h2 : n * (u - 2) ≤ u * (n - 2) := by
    by_cases hu2 : 2 ≤ u
    · zify [hu2, show 2 ≤ n by omega]
      nlinarith
    · have : u - 2 = 0 := by omega
      simp [this]
  have hnat : u.descFactorial 3 * n ^ 3 ≤ u ^ 3 * n.descFactorial 3 := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    calc (u - 2) * ((u - 1) * u) * n ^ 3
        = u * (n * (u - 1)) * (n * (u - 2)) * n := by ring
      _ ≤ u * (u * (n - 1)) * (u * (n - 2)) * n := by
          exact Nat.mul_le_mul_right n
            (Nat.mul_le_mul (Nat.mul_le_mul_left u h1) h2)
      _ = u ^ 3 * ((n - 2) * ((n - 1) * n)) := by ring
  have hnd_pos : (0 : ℝ) < (n.descFactorial 3 : ℝ) := by
    exact_mod_cast descFactorial_three_pos hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_pow, div_le_div_iff₀ hnd_pos (pow_pos hn_pos 3)]
  exact_mod_cast hnat

/-- Partial geometric sum bound `∑ i ∈ Icc a b, (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2 : ℝ) ^ a`. -/
private theorem sum_Icc_half_pow_le (a b : ℕ) :
    ∑ i ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have hshift : ∑ i ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ i =
        (1 / 2 : ℝ) ^ a * ∑ j ∈ Finset.range (b - a + 1), (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => i - a) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        simp only [Finset.mem_range]
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_Icc] at hi₁ hi₂
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨a + j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        rw [← pow_add, Nat.add_sub_of_le hi.1]
    rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b - a + 1) := by positivity
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
    have hfrac : ((1 / 2 : ℝ) ^ (b - a + 1) - 1) / (1 / 2 - 1) ≤ 2 := by
      have : ((1 / 2 : ℝ) ^ (b - a + 1) - 1) / (1 / 2 - 1) =
          2 * (1 - (1 / 2 : ℝ) ^ (b - a + 1)) := by ring
      linarith
    exact mul_le_mul_of_nonneg_left hfrac hpow |>.trans_eq (mul_comm _ _)
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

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
    let eB : { cl : Exact3Clause n // cl ∈ B } ≃ (Fin 3 ↪ ↥U) × (Fin 3 → Bool) :=
      { toFun := fun ⟨⟨f, b⟩, hf⟩ =>
          (⟨fun j => ⟨f j, (Finset.mem_filter.1 hf).2 j⟩,
            fun j₁ j₂ h => f.injective (congrArg Subtype.val h)⟩, b)
        invFun := fun ⟨g, b⟩ =>
          ⟨(⟨fun j => (g j).val, fun j₁ j₂ h => g.injective (Subtype.ext h)⟩, b),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => (g j).property⟩⟩
        left_inv := fun ⟨⟨f, b⟩, _⟩ => by ext <;> rfl
        right_inv := fun ⟨g, b⟩ => by ext <;> rfl }
    have h1 : B.card = Fintype.card { cl : Exact3Clause n // cl ∈ B } := (Fintype.card_coe B).symm
    rw [h1, Fintype.card_congr eB, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_coe,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  rw [random3CNFFrac_eq]
  have hfilt : Finset.univ.filter (fun ω : Fin m → Exact3Clause n =>
      ∀ i ∈ I, ∀ j : Fin 3, (ω i).1 j ∈ U) =
      Fintype.piFinset (fun i : Fin m => if i ∈ I then B else Finset.univ) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, B]
    constructor
    · intro h i
      split_ifs with hi
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h i hi⟩
      · exact Finset.mem_univ _
    · intro h i hi
      have := h i
      rw [ite_eq_left hi] at this
      exact (Finset.mem_filter.1 this).2
  rw [hfilt, Fintype.card_piFinset]
  have hprod : ∏ i : Fin m, (if i ∈ I then B else Finset.univ).card =
      B.card ^ I.card * (Fintype.card (Exact3Clause n)) ^ (m - I.card) := by
    have hrew : (fun i : Fin m => (if i ∈ I then B else Finset.univ).card) =
        fun i : Fin m => if i ∈ I then B.card else Fintype.card (Exact3Clause n) := by
      ext i; split_ifs <;> simp
    rw [hrew, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (· ∈ I)) = I := by ext i; simp
    have h2 : (Finset.univ.filter (· ∉ I)).card = m - I.card := by
      have : Finset.univ.filter (· ∉ I) = Iᶜ := by ext i; simp
      rw [this, Finset.card_compl, Fintype.card_fin]
    rw [h1, h2]
  rw [hprod, Fintype.card_fun, Fintype.card_fin]
  have hI_le : I.card ≤ m := (Finset.card_le_univ I).trans_eq (Fintype.card_fin m)
  have hCpos : (0 : ℝ) < (Fintype.card (Exact3Clause n) : ℝ) :=
    by exact_mod_cast card_exact3Clause_pos hn
  have hratio : ((B.card ^ I.card * Fintype.card (Exact3Clause n) ^ (m - I.card) : ℕ) : ℝ) /
      ((Fintype.card (Exact3Clause n) ^ m : ℕ) : ℝ) =
      ((B.card : ℝ) / (Fintype.card (Exact3Clause n) : ℝ)) ^ I.card := by
    push_cast
    have hsplit : (Fintype.card (Exact3Clause n) : ℝ) ^ m =
        (Fintype.card (Exact3Clause n) : ℝ) ^ I.card *
          (Fintype.card (Exact3Clause n) : ℝ) ^ (m - I.card) := by
      rw [← pow_add, Nat.add_sub_of_le hI_le]
    rw [hsplit, div_pow]
    field_simp [hCpos.ne']
  rw [hratio, hBcard, card_exact3Clause]
  have h8 : ((U.card.descFactorial 3 * 8 : ℕ) : ℝ) / ((n.descFactorial 3 * 8 : ℕ) : ℝ) =
      (U.card.descFactorial 3 : ℝ) / (n.descFactorial 3 : ℝ) := by
    push_cast
    ring
  rw [h8, show 3 * I.card = 3 * I.card from rfl, pow_mul]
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
  have hs1 : 1 ≤ s := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu1
  have hch1 : ((6 * n).choose s : ℝ) ≤ (3 * ((6 * n : ℕ) : ℝ) / (s : ℝ)) ^ s :=
    Nat.choose_le_three_mul_div_pow _ _
  have hch2 : (n.choose u : ℝ) ≤ (3 * (n : ℝ) / (u : ℝ)) ^ u :=
    Nat.choose_le_three_mul_div_pow _ _
  have hprod : ((6 * n).choose s : ℝ) * (n.choose u : ℝ) * ((u : ℝ) / (n : ℝ)) ^ (3 * s) ≤
      (18 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (u : ℝ)) ^ u *
        ((u : ℝ) / (n : ℝ)) ^ (3 * s) := by
    have h18 : 3 * ((6 * n : ℕ) : ℝ) / (s : ℝ) = 18 * (n : ℝ) / (s : ℝ) := by push_cast; ring
    rw [← h18]
    gcongr
  have hsimp : (18 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (u : ℝ)) ^ u *
      ((u : ℝ) / (n : ℝ)) ^ (3 * s) =
      (18 : ℝ) ^ s * (3 : ℝ) ^ u * ((u : ℝ) / (s : ℝ)) ^ s *
        ((u : ℝ) / (n : ℝ)) ^ (2 * s - u) := by
    have hexp_u : 3 * s = u + s + (2 * s - u) := by omega
    have hexp_n : 3 * s = s + u + (2 * s - u) := by omega
    rw [div_pow, div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow]
    have hsplit_u : (u : ℝ) ^ (3 * s) = (u : ℝ) ^ u * (u : ℝ) ^ s * (u : ℝ) ^ (2 * s - u) := by
      conv_lhs => rw [hexp_u, pow_add, pow_add]
    have hsplit_n : (n : ℝ) ^ (3 * s) = (n : ℝ) ^ s * (n : ℝ) ^ u * (n : ℝ) ^ (2 * s - u) := by
      conv_lhs => rw [hexp_n, pow_add, pow_add]
    rw [hsplit_u, hsplit_n]
    field_simp [hn_pos.ne', hs_pos.ne', hu_pos.ne']
  have h3u : (3 : ℝ) ^ u ≤ (9 : ℝ) ^ s := by
    calc (3 : ℝ) ^ u ≤ (3 : ℝ) ^ (2 * s) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hu2s
      _ = (9 : ℝ) ^ s := by rw [pow_mul]; norm_num
  have hus : ((u : ℝ) / (s : ℝ)) ^ s ≤ (2 : ℝ) ^ s := by
    refine pow_le_pow_left₀ (by positivity) ?_ s
    rw [div_le_iff₀ hs_pos]
    exact_mod_cast hu2s
  have hun_s : ((u : ℝ) / (n : ℝ)) ^ (2 * s - u) ≤ (2 * (s : ℝ) / (n : ℝ)) ^ (2 * s - u) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    gcongr
    exact_mod_cast hu2s
  calc ((6 * n).choose s : ℝ) * (n.choose u : ℝ) * ((u : ℝ) / (n : ℝ)) ^ (3 * s)
      ≤ (18 : ℝ) ^ s * (3 : ℝ) ^ u * ((u : ℝ) / (s : ℝ)) ^ s *
          ((u : ℝ) / (n : ℝ)) ^ (2 * s - u) := hprod.trans_eq hsimp
    _ ≤ (18 : ℝ) ^ s * (9 : ℝ) ^ s * (2 : ℝ) ^ s * (2 * (s : ℝ) / (n : ℝ)) ^ (2 * s - u) := by
        gcongr
    _ = (324 : ℝ) ^ s * (2 * (s : ℝ) / (n : ℝ)) ^ (2 * s - u) := by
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
      (fun A hA => by
        simp only [random3CNF, List.mem_map, List.mem_finRange, true_and] at hA
        obtain ⟨i, rfl⟩ := hA
        exact (width_toClause_eq_three (ω i)).le)
      hv)
  push Not at hnotv
  obtain ⟨S, hSsub, hSr, hSlt⟩ := hnotv
  have hS2 : 2 ≤ S.card := by
    by_contra hlt2
    rcases Nat.eq_zero_or_pos S.card with h0 | h1
    · omega
    · have h1' : S.card = 1 := by omega
      obtain ⟨A, rfl⟩ := Finset.card_eq_one.1 h1'
      have hAmem : A ∈ random3CNF ω := List.mem_toFinset.1 (hSsub (Finset.mem_singleton_self A))
      simp only [random3CNF, List.mem_map, List.mem_finRange, true_and] at hAmem
      obtain ⟨i, rfl⟩ := hAmem
      have hcv : (configVars {(ω i).toClause}).card = 3 := by
        simp only [configVars, Finset.singleton_biUnion, clauseVars_toClause,
          Finset.card_image_of_injective _ (ω i).1.injective, Finset.card_univ, Fintype.card_fin]
      simp only [Finset.card_singleton, hcv] at hSlt
      omega
  have hex_idx : ∀ A ∈ S, ∃ i : Fin (6 * n), (ω i).toClause = A := fun A hA => by
    have hAmem : A ∈ random3CNF ω := List.mem_toFinset.1 (hSsub hA)
    simpa only [random3CNF, List.mem_map, List.mem_finRange, true_and] using hAmem
  choose idx hidx using hex_idx
  let I : Finset (Fin (6 * n)) := S.attach.image fun a => idx a.val a.property
  have hIcard : I.card = S.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b hab
    apply Subtype.ext
    have ha := hidx a.val a.property
    have hb := hidx b.val b.property
    dsimp only at hab
    rw [← ha, ← hb, hab]
  let u : ℕ := (8 * S.card - 1) / 5
  have hUcard : (configVars S).card ≤ u := by omega
  have hu_le : u ≤ n := by omega
  have hcompl : u - (configVars S).card ≤ (configVars S)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq hcompl
  let U : Finset (Fin n) := configVars S ∪ V
  have hdisj : Disjoint (configVars S) V :=
    Finset.disjoint_left.2 fun x hx hV => (Finset.mem_compl.1 (hVsub hV)) hx
  have hUeq : U.card = u := by
    rw [Finset.card_union_of_disjoint hdisj, hVcard]
    omega
  refine ⟨S.card, Finset.mem_Icc.2 ⟨hS2, hSr⟩,
    I, Finset.mem_powersetCard.2 ⟨Finset.subset_univ I, hIcard⟩,
    U, Finset.mem_powersetCard.2 ⟨Finset.subset_univ U, hUeq⟩, ?_⟩
  intro i hi j
  obtain ⟨⟨A, hAS⟩, -, rfl⟩ := Finset.mem_image.1 hi
  have hmem : (ω (idx A hAS)).1 j ∈ clauseVars (ω (idx A hAS)).toClause := by
    rw [clauseVars_toClause]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [hidx A hAS] at hmem
  exact Finset.mem_union_left V (mem_configVars.2 ⟨A, hAS, hmem⟩)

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
    have h32 : (32 : ℝ) ^ k * (1 / 2 : ℝ) ^ (5 * k) = 1 := by
      rw [pow_mul, ← mul_pow]
      norm_num
    rw [mul_pow, hpow]
    linear_combination t ^ k * (1 / 2 : ℝ) ^ (s - 5 * k) * h32
  rw [hshift]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).1 ?_
  have hexp5 : 2 * s ≤ 5 * (2 * s - (8 * s - 1) / 5) := by omega
  calc ((324 : ℝ) ^ s * (2 * (s : ℝ) / n) ^ (2 * s - (8 * s - 1) / 5)) ^ 5
      = (324 : ℝ) ^ (5 * s) * (2 * (s : ℝ) / n) ^ (5 * (2 * s - (8 * s - 1) / 5)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s 5, mul_comm _ 5]
    _ ≤ (324 : ℝ) ^ (5 * s) * (2 * (s : ℝ) / n) ^ (2 * s) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) hq1 hexp5) (by positivity)
    _ = ((324 : ℝ) ^ 5 * (2 * (s : ℝ) / n) ^ 2) ^ s := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ t ^ s := pow_le_pow_left₀ (by positivity) hbase s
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
  let B : ℝ := 4 * 324 ^ 5
  have hsqrt_ge : 5 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hsqrt_le_r : Nat.sqrt n ≤ r := by
    have h1 : 2 ^ 25 + 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
    have h2 : (2 ^ 25 + 1) * Nat.sqrt n ≤ n := by nlinarith [Nat.sqrt_le n]
    omega
  have hsplit : ∑ s ∈ Finset.Icc 2 r, f s =
      (f 2 + f 3 + f 4) + (∑ s ∈ Finset.Icc 5 (Nat.sqrt n), f s) +
        (∑ s ∈ Finset.Icc (Nat.sqrt n + 1) r, f s) := by
    rw [← Finset.Ico_succ_right_eq_Icc 2 r, ← Finset.Ico_succ_right_eq_Icc 5 (Nat.sqrt n),
      ← Finset.Ico_succ_right_eq_Icc (Nat.sqrt n + 1) r, Order.succ_eq_add_one,
      Order.succ_eq_add_one,
      ← Finset.sum_Ico_consecutive f (by omega : 2 ≤ 5) (by omega : 5 ≤ r + 1),
      ← Finset.sum_Ico_consecutive f (by omega : 5 ≤ Nat.sqrt n + 1) (by omega),
      show Finset.Ico 2 5 = {2, 3, 4} by decide]
    simp [add_assoc]
  have hdiv_sq (c : ℝ) : (c / (n : ℝ)) ^ 2 ≤ c ^ 2 / (n : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]
    exact mul_le_mul_of_nonneg_left (by cast_nlinarith [show 1 ≤ n by omega]) (sq_nonneg c)
  have hf2 : f 2 = (324 ^ 2 * 4 : ℝ) / (n : ℝ) := by
    dsimp only [f]
    norm_num
    ring
  have hf3 : f 3 ≤ (324 ^ 3 * 36 : ℝ) / (n : ℝ) := by
    dsimp only [f]
    norm_num
    exact (mul_le_mul_of_nonneg_left (hdiv_sq 6) (by positivity)).trans_eq (by ring)
  have hf4 : f 4 ≤ (324 ^ 4 * 64 : ℝ) / (n : ℝ) := by
    dsimp only [f]
    norm_num
    exact (mul_le_mul_of_nonneg_left (hdiv_sq 8) (by positivity)).trans_eq (by ring)
  have hmid : ∑ s ∈ Finset.Icc 5 (Nat.sqrt n), f s ≤ (8 * 324 ^ 5 : ℝ) / (n : ℝ) := by
    have hBn : B / (n : ℝ) ≤ (1 / 2 : ℝ) ^ 5 := by
      dsimp only [B]
      rw [div_le_iff₀ hn_pos]
      norm_num
      cast_linarith
    have hterm : ∀ s ∈ Finset.Icc 5 (Nat.sqrt n),
        f s ≤ (32 * (B / (n : ℝ))) * (1 / 2 : ℝ) ^ s := fun s hs => by
      simp only [Finset.mem_Icc] at hs
      have hq1 : 2 * (s : ℝ) / n ≤ 1 :=
        (div_le_one hn_pos).2 (by cast_linarith [show 2 * s ≤ n by omega])
      have hsq : (2 * (s : ℝ) / n) ^ 2 ≤ 4 / (n : ℝ) := by
        have hs2 : s ^ 2 ≤ n := (sq s ▸ Nat.mul_le_mul hs.2 hs.2).trans (Nat.sqrt_le n)
        rw [div_pow, div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]
        cast_nlinarith
      have hbase : (324 : ℝ) ^ 5 * (2 * (s : ℝ) / n) ^ 2 ≤ B / n :=
        (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by dsimp only [B]; ring)
      simpa only [pow_one] using
        expansion_term_le_of_pow5 (k := 1) (by omega) (by positivity) hBn hq1 hbase
    calc ∑ s ∈ Finset.Icc 5 (Nat.sqrt n), f s
        ≤ ∑ s ∈ Finset.Icc 5 (Nat.sqrt n), (32 * (B / (n : ℝ))) * (1 / 2 : ℝ) ^ s :=
          Finset.sum_le_sum hterm
      _ = (32 * (B / (n : ℝ))) * ∑ s ∈ Finset.Icc 5 (Nat.sqrt n), (1 / 2 : ℝ) ^ s :=
          (Finset.mul_sum ..).symm
      _ ≤ (32 * (B / (n : ℝ))) * (2 * (1 / 2 : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left (sum_Icc_half_pow_le 5 (Nat.sqrt n)) (by positivity)
      _ = (8 * 324 ^ 5 : ℝ) / (n : ℝ) := by
          dsimp only [B]
          ring
  have htail : ∑ s ∈ Finset.Icc (Nat.sqrt n + 1) r, f s ≤ (1 / 2 : ℝ) ^ Nat.sqrt n := by
    have hterm : ∀ s ∈ Finset.Icc (Nat.sqrt n + 1) r, f s ≤ (1 / 2 : ℝ) ^ s := fun s hs => by
      simp only [Finset.mem_Icc] at hs
      have hq : 2 * (s : ℝ) / n ≤ 1 / (2 ^ 24 : ℝ) := by
        rw [div_le_div_iff₀ hn_pos (by positivity)]
        have h2s : 2 * s * 2 ^ 24 ≤ n := by
          have h1 : s * 2 ^ 25 ≤ n := (Nat.mul_le_mul_right _ hs.2).trans (Nat.div_mul_le_self n _)
          linarith [show 2 * s * 2 ^ 24 = s * 2 ^ 25 by ring]
        cast_linarith
      have hbase : (324 : ℝ) ^ 5 * (2 * (s : ℝ) / n) ^ 2 ≤ (1 / 2 : ℝ) ^ 5 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2)
          (by positivity)).trans (by norm_num)
      simpa only [pow_zero, one_mul] using
        expansion_term_le_of_pow5 (k := 0) (by omega) (by positivity) le_rfl
          (hq.trans (by norm_num)) hbase
    calc ∑ s ∈ Finset.Icc (Nat.sqrt n + 1) r, f s
        ≤ ∑ s ∈ Finset.Icc (Nat.sqrt n + 1) r, (1 / 2 : ℝ) ^ s := Finset.sum_le_sum hterm
      _ ≤ 2 * (1 / 2 : ℝ) ^ (Nat.sqrt n + 1) := sum_Icc_half_pow_le _ _
      _ = (1 / 2 : ℝ) ^ Nat.sqrt n := by
          rw [pow_succ']
          ring
  have hrew : (324 ^ 2 * 4 : ℝ) / n + (324 ^ 3 * 36 : ℝ) / n + (324 ^ 4 * 64 : ℝ) / n +
      (8 * 324 ^ 5 : ℝ) / n =
      (324 ^ 2 * 4 + 324 ^ 3 * 36 + 324 ^ 4 * 64 + 8 * 324 ^ 5 : ℝ) / (n : ℝ) := by
    ring
  change ∑ s ∈ Finset.Icc 2 r, f s ≤ _
  linarith [hsplit, hf2, hf3, hf4, hmid, htail, hrew]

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
  have hr : (8 * r - 1) / 5 ≤ n := by omega
  have hunion : random3CNFFrac n (6 * n) (fun ω => ¬ (random3CNF ω).IsBoundaryExpander r 1 5) ≤
      ∑ s ∈ Finset.Icc 2 r,
        (324 : ℝ) ^ s * (2 * (s : ℝ) / (n : ℝ)) ^ (2 * s - (8 * s - 1) / 5) := by
    calc random3CNFFrac n (6 * n) (fun ω => ¬ (random3CNF ω).IsBoundaryExpander r 1 5)
        ≤ random3CNFFrac n (6 * n) (fun ω => ∃ s ∈ Finset.Icc 2 r,
            ∃ I ∈ (Finset.univ : Finset (Fin (6 * n))).powersetCard s,
              ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard ((8 * s - 1) / 5),
                ∀ i ∈ I, ∀ j : Fin 3, (ω i).1 j ∈ U) :=
          random3CNFFrac_mono (exists_dense_subset_of_not_isBoundaryExpander hr)
      _ ≤ ∑ s ∈ Finset.Icc 2 r,
            random3CNFFrac n (6 * n) (fun ω =>
              ∃ I ∈ (Finset.univ : Finset (Fin (6 * n))).powersetCard s,
                ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard ((8 * s - 1) / 5),
                  ∀ i ∈ I, ∀ j : Fin 3, (ω i).1 j ∈ U) :=
          random3CNFFrac_exists_le _ _
      _ ≤ ∑ s ∈ Finset.Icc 2 r,
            (324 : ℝ) ^ s * (2 * (s : ℝ) / (n : ℝ)) ^ (2 * s - (8 * s - 1) / 5) := by
          refine Finset.sum_le_sum fun s hs => ?_
          simp only [Finset.mem_Icc] at hs
          calc random3CNFFrac n (6 * n) (fun ω =>
                  ∃ I ∈ (Finset.univ : Finset (Fin (6 * n))).powersetCard s,
                    ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard ((8 * s - 1) / 5),
                      ∀ i ∈ I, ∀ j : Fin 3, (ω i).1 j ∈ U)
              ≤ ∑ I ∈ (Finset.univ : Finset (Fin (6 * n))).powersetCard s,
                  ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard ((8 * s - 1) / 5),
                    random3CNFFrac n (6 * n) (fun ω => ∀ i ∈ I, ∀ j : Fin 3, (ω i).1 j ∈ U) :=
                (random3CNFFrac_exists_le _ _).trans
                  (Finset.sum_le_sum fun _ _ => random3CNFFrac_exists_le _ _)
            _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin (6 * n))).powersetCard s,
                  ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard ((8 * s - 1) / 5),
                    (((8 * s - 1) / 5 : ℕ) : ℝ) ^ (3 * s) / (n : ℝ) ^ (3 * s) := by
                refine Finset.sum_le_sum fun I hI => Finset.sum_le_sum fun U hU => ?_
                have hIcard := (Finset.mem_powersetCard.1 hI).2
                have hUcard := (Finset.mem_powersetCard.1 hU).2
                simpa only [hIcard, hUcard, div_pow] using
                  random3CNFFrac_clauses_in_subset hn3 I U
            _ = ((6 * n).choose s : ℝ) * (n.choose ((8 * s - 1) / 5) : ℝ) *
                  ((((8 * s - 1) / 5 : ℕ) : ℝ) / (n : ℝ)) ^ (3 * s) := by
                simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, div_pow]
                ring
            _ ≤ (324 : ℝ) ^ s * (2 * (s : ℝ) / (n : ℝ)) ^ (2 * s - (8 * s - 1) / 5) :=
                single_size_expansion_term_le hn3 hs.1
  exact hunion.trans (sum_Icc_expansion_terms_le hn)

/-! ### Simultaneous hardness from unsatisfiability + boundary expansion -/

/-- Any unsatisfiable `(n / 2 ^ 25, 1 / 5)`-boundary-expanding sample `ω` (`n ≥ 12 * 2 ^ 29`)
satisfies all six resolution lower bounds simultaneously (`IsHard3CNF`). -/
theorem isHard3CNF_of_random3CNF {n : ℕ} (hn : 12 * 2 ^ 29 ≤ n)
    {ω : Fin (6 * n) → Exact3Clause n}
    (hunsat : ¬ (random3CNF ω).Satisfiable)
    (hexp : (random3CNF ω).IsBoundaryExpander (n / 2 ^ 25) 1 5) :
    IsHard3CNF n (random3CNF ω) := by
  have hwidth3 : ∀ A ∈ random3CNF ω, A.width = 3 := by
    intro A hA
    simp only [random3CNF, List.mem_map, List.mem_finRange, true_and] at hA
    obtain ⟨i, rfl⟩ := hA
    exact width_toClause_eq_three (ω i)
  have hk3 : ∀ A ∈ random3CNF ω, A.width ≤ 3 := fun A hA => (hwidth3 A hA).le
  have hvars : (random3CNF ω).vars.toFinset.card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  let r : ℕ := n / 2 ^ 25
  let W : ℕ := n / 2 ^ 29
  have hr1 : 1 ≤ r := by omega
  have hW12 : 12 ≤ W := by omega
  have h5W : 5 * W ≤ 1 * (r / 2 + 1) := by omega
  refine ⟨isExactThreeDistinct_random3CNF ω, hunsat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have h1 := width_lower_of_isBoundaryExpander hr1 (by decide : 0 < 1) hexp hw
    omega
  · intro s hs
    have hexp_bound := exp_le_of_refutableInSize_of_isBoundaryExpander hr1 (by decide : 0 < 1)
      (by decide : 0 < 5) hk3 hvars hexp h5W (by omega : 3 + 2 ≤ W) hs
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hW_lower : (n : ℝ) / (2 ^ 30 : ℝ) ≤ (W : ℝ) - 3 - 2 := by
      have hdiv : n ≤ (W + 1) * 2 ^ 29 := by
        have := Nat.lt_div_mul_add (a := n) (b := 2 ^ 29) (by positivity)
        omega
      cast_nlinarith
    have harg : (n : ℝ) / 2 ^ 63 ≤ (((W : ℝ) - 3 - 2) ^ 2 / (8 * (n : ℝ))) := by
      have hsq : ((n : ℝ) / 2 ^ 30) ^ 2 ≤ ((W : ℝ) - 3 - 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hW_lower 2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact (Real.exp_le_exp.2 harg).trans hexp_bound
  · intro s hs
    have h1 := clauseSpace_lower_of_isBoundaryExpander hr1 (by decide : 0 < 1) hk3 hexp hs
    omega
  · intro s hs
    have h1 := varSpace_lower_of_isBoundaryExpander hr1 (by decide : 0 < 1) hk3 hexp hs
    have : 5 * max (s - 1) 3 ≥ 5 * W := by omega
    have : W ≤ max (s - 1) 3 := by omega
    omega
  · intro t ht
    exact totalSpace_lower_of_isBoundaryExpander hr1 (by decide : 0 < 1) (by decide : 0 < 5)
      hk3 hexp h5W (by omega : 4 * 3 ≤ W) ht
  · intro T
    have hT := treeLikeSize_lower_of_isBoundaryExpander hr1 (by decide : 0 < 1) (by decide : 0 < 5)
      hk3 hexp h5W (by omega : 1 ≤ W) (by omega : 3 ≤ W) T
    have hsub : W + 2 - 3 = W - 1 := by omega
    rwa [hsub] at hT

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
    have h1 : Tendsto (fun n : ℕ => (117649 / 131072 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun n : ℕ => C₀ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsqrt_top : Tendsto Nat.sqrt atTop atTop :=
      tendsto_atTop_atTop.2 fun N => ⟨N ^ 2, fun n hn => Nat.le_sqrt.2 (by simpa [sq] using hn)⟩
    have h3 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ Nat.sqrt n) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hsqrt_top
    simpa only [err, add_zero] using h1.add (h2.add h3)
  have hlow_tend : Tendsto (fun n => 1 - err n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub herr_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_
    (Eventually.of_forall fun n => random3CNFFrac_le_one n (6 * n) _)
  filter_upwards [eventually_ge_atTop (2 ^ 51)] with n hn
  have hn3 : 3 ≤ n := by omega
  have hn12 : 12 * 2 ^ 29 ≤ n := by omega
  have hfail : random3CNFFrac n (6 * n) (fun ω => ¬ IsHard3CNF n (random3CNF ω)) ≤ err n := by
    have hsub : random3CNFFrac n (6 * n) (fun ω => ¬ IsHard3CNF n (random3CNF ω)) ≤
        random3CNFFrac n (6 * n) (fun ω =>
          (random3CNF ω).Satisfiable ∨
            ¬ (random3CNF ω).IsBoundaryExpander (n / 2 ^ 25) 1 5) :=
      random3CNFFrac_mono fun ω hnot => by
        by_contra hboth
        push Not at hboth
        exact hnot (isHard3CNF_of_random3CNF hn12 hboth.1 hboth.2)
    have hor := random3CNFFrac_or_le (n := n) (m := 6 * n)
      (fun ω => (random3CNF ω).Satisfiable)
      (fun ω => ¬ (random3CNF ω).IsBoundaryExpander (n / 2 ^ 25) 1 5)
    have hunsat := random3CNFFrac_satisfiable_six_mul_le hn3
    have hexp := random3CNFFrac_not_isBoundaryExpander_le hn
    exact hsub.trans (hor.trans (add_le_add hunsat hexp))
  have hcompl := random3CNFFrac_compl (m := 6 * n) hn3 (fun ω => IsHard3CNF n (random3CNF ω))
  linarith

/-- **Deterministic existence of hard `6n`-clause exact `3`-CNFs**: for all sufficiently large `n`,
there exists an unsatisfiable exact `3`-CNF `φ` on `Fin n` with `6 * n` clauses simultaneously
satisfying `Ω(n)` width, `exp(Ω(n))` DAG size, `Ω(n)` clause and variable space, `Ω(n²)` total
space, and `2 ^ Ω(n)` tree-like size lower bounds. -/
theorem exists_isHard3CNF_eventually :
    ∀ᶠ n in atTop, ∃ φ : CNF (Fin n), φ.length = 6 * n ∧ IsHard3CNF n φ := by
  have hpos : ∀ᶠ n in atTop,
      0 < random3CNFFrac n (6 * n) (fun ω => IsHard3CNF n (random3CNF ω)) :=
    tendsto_random3CNFFrac_isHard3CNF.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [hpos] with n hn
  classical
  unfold random3CNFFrac at hn
  have hcard : 0 < (Finset.univ.filter fun ω : Fin (6 * n) → Exact3Clause n =>
      IsHard3CNF n (random3CNF ω)).card := by
    by_contra h0
    simp only [Nat.not_lt, Nat.le_zero] at h0
    simp [h0] at hn
  obtain ⟨ω, hω⟩ := Finset.card_pos.1 hcard
  exact ⟨random3CNF ω, by simp [random3CNF], (Finset.mem_filter.1 hω).2⟩

end CNF

end Cslib.Logic.PL
