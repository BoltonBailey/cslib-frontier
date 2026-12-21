/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Parity
public import CslibFrontier.Logics.Propositional.CNF.Parity
public import CslibFrontier.Logics.Propositional.CNF.XorCNF
import CslibFrontier.Foundations.Data.BitString.Parity.Boundary
import CslibFrontier.Foundations.Data.Finset.SymmDiff
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Logics.Propositional.Algebraic.CNF.Parity
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.UnitSum
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Positivity

/-!
# Schoenebeck's linear Sum-of-Squares lower bound on expander 3-XOR and `NS(𝔽₂)`/`PC(𝔽₂)` separation

This module formalizes Schoenebeck's (2008) linear `Ω(n)` Sum-of-Squares degree lower bound on
unsatisfiable 3-uniform boundary-expander `3-XOR` systems — closing the `3-XOR` gap noted in
`CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin` — and pairs it with a
constant-degree linear-size `NS(𝔽₂)` / polynomial-size `PC(𝔽₂)` refutation of the exact same
`3-CNF` family:

1. **Hypergraph `3-XOR` parity systems and `3-CNF` expansions (`xorParitySystem`, `xorCNF`)**:
   an `m`-equation hypergraph `H : Fin m → Finset (Fin n)` with right-hand sides `b : Fin m → Bool`
   defines both `xorParitySystem H b : ParitySystem (Fin n)` and its canonical `CNF` expansion
   `xorCNF H b` via `CNF.parityOnEq`. When every equation has `#(H e) = 3`, `xorCNF H b` has
   length `4 * m` with every clause of length `3`, and is satisfiable iff `xorParitySystem H b`
   is satisfiable (`eval_xorCNF_eq_true_iff`, `length_xorCNF_eq_four_mul`).
2. **Probabilistic existence of 3-uniform boundary expanders (`exists_threeXOR_boundaryExpander`)**:
   by counting `H : Fin (n + 1) → {t : Finset (Fin n) // #t = 3}`, for every `n ≥ 2 ^ 48` there
   exists a 3-uniform hypergraph with `n + 1` equations on `n` variables whose unique boundary
   satisfies `#S ≤ 2 * #(uniqueBoundary H S)` for all `1 ≤ #S ≤ n / 2 ^ 44`.
3. **Unsatisfiable RHS and `ZMod 2` kernel certificate (`exists_unsat_rhs_of_lt`)**:
   whenever `n < m`, rank-nullity on the transpose incidence map over `ZMod 2` yields a nonzero
   kernel vector `s : Fin m → ZMod 2` and a right-hand side `b : Fin m → Bool` making
   `xorParitySystem H b` unsatisfiable while `s` linearly certifies `0 = 1`.
4. **Linear `±1` `SOS` and `0/1` `SOS.Psatz` degree lower bounds**:
   boundary expansion keeps every width-`d` derivation (`4 * d ≤ r`) supported on `≤ 2 * d`
   equations, ruling out `0 = 1` (`not_derives_xorParitySystem_empty_true`). Schoenebeck's lemma
   (`ParitySystem.not_sos_refutableInDegree_toPolys`) immediately rules out degree-`d` `±1` `SOS`
   refutations over every strictly ordered ring (`not_sos_refutableInDegree_xorParitySystem`).
   Under the affine change `X v ↦ (1 - X v) / 2`, every clause inequality of `xorCNF H b` becomes a
   weighted square `(1 / 8) * (1 + ∑ σᵢ Xᵢ) ^ 2` modulo degree-`≤ 4` multiples of the `±1` parity
   and hypercube equations, lifting any degree-`(2 * d + 2)` `±1` pseudo-expectation to a degree-`d`
   `0/1` `SOS.Psatz` pseudo-expectation over every strictly ordered field
   (`not_psatz_refutableInDegree_xorCNF`).
5. **Constant-degree `NS(char = 2)` / `PC(char = 2)` upper bounds and master separation**:
   summing `CNF.sum_toBoolPolys_parityOnEq` over `{e | s e = 1}` yields an `NS` refutation of
   `xorCNF H b` of degree `≤ 3` and linear monomial size `≤ 32 * m` over every `[CharP R 2]` ring
   (`exists_ns_refutation_xorCNF_of_charP_two`), transferring to `PC` via
   `PC.exists_refutation_of_ns`. Combining all ingredients yields
   `exists_threeXOR_ns_pc_vs_sos_separation`.

## Main definitions

* `Cslib.Logic.PL.xorParitySystem`: parity system of a hypergraph `H : Fin m → Finset (Fin n)`.
* `Cslib.Logic.PL.xorCNF`: canonical `CNF` expansion of `(H, b)` via `CNF.parityOnEq`.
* `Cslib.Logic.PL.uniqueBoundary`: variables occurring in exactly one equation of `S`.
* `Cslib.Logic.PL.IsBoundaryExpander`: `(r, 1/2)` unique-boundary expansion predicate.

## Main results

* `Cslib.Logic.PL.eval_xorCNF_eq_true_iff`, `Cslib.Logic.PL.length_xorCNF_eq_four_mul`.
* `Cslib.Logic.PL.exists_threeXOR_boundaryExpander`: existence of `(n + 1, n)` 3-uniform boundary
  expanders with `r = n / 2 ^ 44` for `n ≥ 2 ^ 48`.
* `Cslib.Logic.PL.exists_unsat_rhs_of_lt`: unsatisfiable RHS and `ZMod 2` kernel witness for
  `n < m`.
* `Cslib.Logic.PL.not_derives_xorParitySystem_empty_true`,
  `Cslib.Logic.PL.not_sos_refutableInDegree_xorParitySystem`,
  `Cslib.Logic.PL.not_psatz_refutableInDegree_xorCNF`.
* `Cslib.Logic.PL.exists_ns_refutation_xorCNF_of_charP_two`.
* `Cslib.Logic.PL.exists_threeXOR_ns_pc_vs_sos_separation`: master separation between degree-`3`,
  linear-size `NS(char = 2)` / polynomial-size `PC(char = 2)` and linear `Ω(n)` `±1` `SOS` & `0/1`
  `SOS.Psatz` degree on unsatisfiable 3-CNFs.

## References

* [G. Schoenebeck, *Linear level Lasserre lower bounds for certain k-CSPs*, FOCS 2008]
  [Schoenebeck2008]
* [D. Grigoriev, *Linear lower bound on degrees of Positivstellensatz calculus proofs for the
  parity*][Grigoriev2001]
* [B. Barak, D. Steurer, *Proofs, beliefs, and algorithms through the lens of sum-of-squares*,
  lecture notes][BarakSteurer2016]
* [D. Grigoriev, E. A. Hirsch, D. V. Pasechnik, *Complexity of semialgebraic proofs*]
  [GrigorievHirschPasechnik2002]
* [S. F. de Rezende, M. Göös, J. Nordström, T. Pitassi, R. Robere, D. Sokolov,
  *Automating Algebraic Proof Systems Is NP-Hard*, STOC 2021][DeRezendeEtAl2021]
-/

public section

namespace Cslib.Logic.PL

universe u

open Finset MvPolynomial Cslib.Logic.PL.Algebraic
open scoped symmDiff

/-! ### 1. Hypergraph `3-XOR` parity systems and `3-CNF` expansions -/

/-- The parity system of an `m`-equation hypergraph `H : Fin m → Finset (Fin n)` with right-hand
sides `b : Fin m → Bool`. -/
@[expose] def xorParitySystem {m n : ℕ} (H : Fin m → Finset (Fin n)) (b : Fin m → Bool) :
    ParitySystem (Fin n) :=
  List.ofFn fun e => ⟨H e, b e⟩

/-- An assignment satisfies `xorCNF H b` iff it satisfies `xorParitySystem H b`. -/
theorem eval_xorCNF_eq_true_iff {m n : ℕ} (H : Fin m → Finset (Fin n)) (b : Fin m → Bool)
    (a : Fin n → Bool) :
    (xorCNF H b).eval a = true ↔ (xorParitySystem H b).Holds a := by
  simp only [xorCNF, xorParitySystem, ParitySystem.Holds, CNF.eval_eq_true_iff, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  simp_rw [← CNF.eval_parityOnEq_eq_true_iff, CNF.eval_eq_true_iff]
  exact ⟨fun h e c hc => h c e hc, fun h c e hc => h e c hc⟩

/-! ### 2. Boundary expansion and probabilistic existence of 3-uniform expanders -/

/-- The unique boundary `∂₁(S)` of an equation subset `S`: variables occurring in exactly one
equation of `S`. -/
@[expose] def uniqueBoundary {m n : ℕ} (H : Fin m → Finset (Fin n)) (S : Finset (Fin m)) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => #{e ∈ S | v ∈ H e} = 1

/-- A hypergraph `H` is an **`(r, 1/2)` unique-boundary expander** when every nonempty set `S` of
at most `r` equations has `#S ≤ 2 * #(uniqueBoundary H S)`. -/
@[expose] def IsBoundaryExpander {m n : ℕ} (H : Fin m → Finset (Fin n)) (r : ℕ) : Prop :=
  ∀ S : Finset (Fin m), 1 ≤ #S → #S ≤ r → #S ≤ 2 * #(uniqueBoundary H S)

private lemma two_mul_card_biUnion_le {m n : ℕ} {H : Fin m → Finset (Fin n)}
    (hk : ∀ e, #(H e) = 3) (S : Finset (Fin m)) :
    2 * #(S.biUnion H) ≤ 3 * #S + #(uniqueBoundary H S) := by
  have hsum : ∑ v ∈ S.biUnion H, 2 ≤
      ∑ v ∈ S.biUnion H, (#{e ∈ S | v ∈ H e} + if v ∈ uniqueBoundary H S then 1 else 0) :=
    Finset.sum_le_sum fun v hv => by
      obtain ⟨e, heS, hve⟩ := mem_biUnion.1 hv
      have hpos : 1 ≤ #{e ∈ S | v ∈ H e} := Finset.card_pos.2 ⟨e, mem_filter.2 ⟨heS, hve⟩⟩
      by_cases h1 : #{e ∈ S | v ∈ H e} = 1
      · simp [uniqueBoundary, h1]
      · omega
  rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_add_distrib, ← Finset.card_filter,
    Finset.filter_mem_eq_inter,
    show ∑ v ∈ S.biUnion H, #{e ∈ S | v ∈ H e} = 3 * #S by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun e he => by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 (subset_biUnion_of_mem H he), hk e]]
      simp [mul_comm]] at hsum
  exact hsum.trans (Nat.add_le_add_left (Finset.card_le_card inter_subset_right) _)

private lemma choose_three_div_le {u n : ℕ} (hn : 6 ≤ n) :
    (u.choose 3 : ℝ) / (n.choose 3 : ℝ) ≤ 2 * ((u : ℝ) / (n : ℝ)) ^ 3 := by
  have h6 (a : ℕ) : 6 * a.choose 3 = a * (a - 1) * (a - 2) := by
    simpa [Nat.factorial, Nat.descFactorial_succ, mul_comm, mul_left_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose a 3).symm
  have hu_le : (6 * u.choose 3 : ℝ) ≤ (u : ℝ) ^ 3 := by
    exact_mod_cast (h6 u).trans_le <|
      (Nat.mul_le_mul (Nat.mul_le_mul_left u (Nat.sub_le u 1)) (Nat.sub_le u 2)).trans_eq (by ring)
  have hn_ge : (n : ℝ) ^ 3 ≤ 2 * (6 * n.choose 3 : ℝ) := by
    have h6n : (6 * n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] using
        congrArg (Nat.cast (R := ℝ)) (h6 n)
    have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [div_pow, mul_div_assoc',
    div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n)) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) (u.choose 3), Nat.cast_nonneg (α := ℝ) (n.choose 3)]

private lemma card_badThreeXORPair (n : ℕ) (S : Finset (Fin (n + 1))) (U : Finset (Fin n)) :
    #(Finset.univ.filter fun H : Fin (n + 1) → {t : Finset (Fin n) // #t = 3} =>
        ∀ e ∈ S, (H e).val ⊆ U) =
      ((#U).choose 3) ^ #S * (n.choose 3) ^ (n + 1 - #S) := by
  classical
  let Tri := {t : Finset (Fin n) // #t = 3}
  have hsub (A : Finset (Fin n)) : #(univ.filter fun t : Tri => t.val ⊆ A) = (#A).choose 3 :=
    (card_powersetCard 3 A).symm ▸ Finset.card_nbij Subtype.val
      (fun t ht => mem_powersetCard.2 ⟨(mem_filter.1 ht).2, t.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      fun t ht => ⟨⟨t, (mem_powersetCard.1 ht).2⟩,
        mem_filter.2 ⟨mem_univ _, (mem_powersetCard.1 ht).1⟩, rfl⟩
  rw [show (univ.filter fun H : Fin (n + 1) → Tri => ∀ e ∈ S, (H e).val ⊆ U) =
      Fintype.piFinset fun e =>
        if e ∈ S then univ.filter (fun t : Tri => t.val ⊆ U) else univ from by
        ext H
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        exact ⟨fun h a => by split_ifs with ha <;> simp [h, ha],
          fun h e he => by simpa [he] using h e⟩,
    Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card]
  rw [prod_ite, prod_const, prod_const, hsub U,
    show #(univ : Finset Tri) = n.choose 3 by
      simpa only [subset_univ, filter_true, card_univ, Fintype.card_fin] using hsub univ,
    filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
    card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]

private lemma threeXOR_unionBound_term_le {n s : ℕ} (hn : 2 ^ 48 ≤ n) (hs2 : 2 ≤ s)
    (hsr : s ≤ n / 2 ^ 44) :
    ((n + 1).choose s : ℝ) * (n.choose ((7 * s - 1) / 4) : ℝ) *
      (((7 * s - 1) / 4).choose 3 / (n.choose 3 : ℝ)) ^ s ≤ (1 / 2 : ℝ) ^ s := by
  set u := (7 * s - 1) / 4
  set x : ℝ := (s : ℝ) / n
  have hx : 0 < x := by positivity
  have hprod : ((n + 1).choose s : ℝ) * (n.choose u : ℝ) *
      ((u.choose 3 : ℝ) / (n.choose 3 : ℝ)) ^ s ≤
      ((2 : ℝ) ^ 10) ^ s * x ^ (2 * s - u) :=
    calc _ ≤ (4 * x⁻¹) ^ s * (3 * x⁻¹) ^ u * (16 * x ^ 3) ^ s := by
          rw [inv_div, ← mul_div_assoc, ← mul_div_assoc]
          gcongr
          · exact (Nat.choose_le_three_mul_div_pow (n + 1) s).trans <|
              pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right
                  (by exact_mod_cast (by omega : 3 * (n + 1) ≤ 4 * n)) (by positivity)) s
          · exact (Nat.choose_le_three_mul_div_pow n u).trans <| pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_left (by positivity) (by positivity)
                (by exact_mod_cast (by omega : s ≤ u))) u
          · exact (choose_three_div_le (by omega)).trans <| (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity)
                ((div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u ≤ 2 * s))
                  (by positivity)).trans_eq (mul_div_assoc (2 : ℝ) s n)) 3)
              (by norm_num)).trans_eq (by ring)
      _ = 64 ^ s * 3 ^ u * x ^ (2 * s - u) := by
          simp only [mul_pow, inv_pow, ← pow_mul]
          rw [show x ^ (3 * s) = x ^ s * x ^ u * x ^ (2 * s - u) by
            rw [← pow_add, ← pow_add, show s + u + (2 * s - u) = 3 * s by omega]]
          field_simp
          rw [← mul_pow]
          norm_num
      _ ≤ ((2 : ℝ) ^ 10) ^ s * x ^ (2 * s - u) := by
          have : (64 : ℝ) ^ s * 3 ^ u ≤ ((2 : ℝ) ^ 10) ^ s :=
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : u ≤ 2 * s))
              (by positivity)).trans <| by
                rw [pow_mul, ← mul_pow]
                exact pow_le_pow_left₀ (by positivity) (by norm_num) s
          gcongr
  refine hprod.trans (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) ?_)
  calc (((2 : ℝ) ^ 10) ^ s * x ^ (2 * s - u)) ^ 4
      = (((2 : ℝ) ^ 10) ^ 4) ^ s * x ^ (4 * (2 * s - u)) := by
        simp only [mul_pow, ← pow_mul, mul_comm _ 4, mul_assoc]
    _ ≤ (((2 : ℝ) ^ 10) ^ 4) ^ s * (1 / (2 : ℝ) ^ 44) ^ s := by
        gcongr
        exact (pow_le_pow_left₀ hx.le ((div_le_div_iff₀ (by positivity) (by positivity)).2 <| by
          rw [one_mul]
          exact_mod_cast (Nat.mul_le_mul_right _ hsr).trans (Nat.div_mul_le_self n _)) _).trans
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
    _ = ((1 / 2 : ℝ) ^ s) ^ 4 := by
        rw [← mul_pow, show ((2 : ℝ) ^ 10) ^ 4 * (1 / (2 : ℝ) ^ 44) = (1 / 2 : ℝ) ^ 4 by norm_num,
          ← pow_mul, ← pow_mul, mul_comm]

private lemma sum_half_pow_Icc_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.Icc 2 k, (1 / 2 : ℝ) ^ s ≤ 1 / 2 - (1 / 2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty_of_lt (by decide : 1 < 2), sum_empty]
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ']
    linarith

private lemma isBoundaryExpander_of_not_contained {n r : ℕ} (hr : (7 * r - 1) / 4 ≤ n)
    (H : Fin (n + 1) → Finset (Fin n)) (hk : ∀ e, #(H e) = 3)
    (havoid : ∀ s ∈ Finset.Icc 2 r, ∀ S : Finset (Fin (n + 1)), #S = s →
      ∀ U : Finset (Fin n), #U = (7 * s - 1) / 4 → ¬ ∀ e ∈ S, H e ⊆ U) :
    IsBoundaryExpander H r := by
  classical
  intro S hS1 hSr
  by_contra hlt
  push Not at hlt
  have hS2 : 2 ≤ #S := by_contra fun h1 => by
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 (by omega : #S = 1)
    have hub : uniqueBoundary H {e} = H e := by
      ext v
      simp only [uniqueBoundary, mem_filter, mem_univ, true_and, Finset.filter_singleton]
      split_ifs with hv <;> simp [hv]
    linarith [hk e, card_singleton e, hub ▸ hlt]
  have hbi := two_mul_card_biUnion_le hk S
  obtain ⟨U, hsubU, hcardU⟩ :=
    Finset.exists_superset_card_eq (by omega : #(S.biUnion H) ≤ (7 * #S - 1) / 4)
      (by simpa only [card_univ, Fintype.card_fin] using (by omega : (7 * #S - 1) / 4 ≤ n))
  exact havoid #S (mem_Icc.2 ⟨hS2, hSr⟩) S rfl U hcardU
    fun e he => (subset_biUnion_of_mem _ he).trans hsubU

/-- **Probabilistic existence of 3-uniform boundary expanders**: for every `n ≥ 2 ^ 48`, there
exists a 3-uniform hypergraph `H` of `n + 1` equations on `n` variables that is an
`(n / 2 ^ 44, 1/2)` unique-boundary expander. -/
theorem exists_threeXOR_boundaryExpander (n : ℕ) (hn : 2 ^ 48 ≤ n) :
    ∃ H : Fin (n + 1) → Finset (Fin n),
      (∀ e, #(H e) = 3) ∧ IsBoundaryExpander H (n / 2 ^ 44) := by
  classical
  set r := n / 2 ^ 44
  let Ω := Fin (n + 1) → {t : Finset (Fin n) // #t = 3}
  let uFn (s : ℕ) : ℕ := (7 * s - 1) / 4
  let Ps (s : ℕ) := (univ : Finset (Fin (n + 1))).powersetCard s
  let Pu (s : ℕ) := (univ : Finset (Fin n)).powersetCard (uFn s)
  let badAll : Finset Ω :=
    (Icc 2 r).biUnion fun s => (Ps s).biUnion fun S => (Pu s).biUnion fun U =>
      univ.filter fun H => ∀ e ∈ S, (H e).val ⊆ U
  have hnc : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n)
  have hlt : (#badAll : ℝ) < (Fintype.card Ω : ℝ) := by
    calc (#badAll : ℝ)
        ≤ ∑ s ∈ Icc 2 r, ((n + 1).choose s : ℝ) * (n.choose (uFn s) : ℝ) *
            (((uFn s).choose 3 : ℝ) ^ s * (n.choose 3 : ℝ) ^ (n + 1 - s)) := by
          exact_mod_cast (card_biUnion_le.trans <| sum_le_sum fun s _ =>
            card_biUnion_le.trans <| (sum_le_sum fun _ _ => card_biUnion_le).trans_eq <| by
              rw [sum_congr rfl fun S hS => sum_congr rfl fun U hU => by
                rw [card_badThreeXORPair n S U,
                  (mem_powersetCard.1 hS).2, (mem_powersetCard.1 hU).2]]
              simp [Ps, Pu, mul_assoc] :
            #badAll ≤ ∑ s ∈ Icc 2 r, (n + 1).choose s * n.choose (uFn s) *
              (((uFn s).choose 3) ^ s * (n.choose 3) ^ (n + 1 - s)))
      _ = (n.choose 3 : ℝ) ^ (n + 1) * ∑ s ∈ Icc 2 r, ((n + 1).choose s : ℝ) *
            (n.choose (uFn s) : ℝ) * ((uFn s).choose 3 / (n.choose 3 : ℝ)) ^ s := by
          rw [mul_sum]
          refine sum_congr rfl fun s hs => ?_
          rw [div_pow, show (n.choose 3 : ℝ) ^ (n + 1) =
              (n.choose 3 : ℝ) ^ s * (n.choose 3 : ℝ) ^ (n + 1 - s) by
            rw [← pow_add, Nat.add_sub_cancel' ((mem_Icc.1 hs).2.trans (by omega))]]
          field_simp
      _ ≤ (n.choose 3 : ℝ) ^ (n + 1) * ∑ s ∈ Icc 2 r, (1 / 2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun s hs =>
            threeXOR_unionBound_term_le hn (mem_Icc.1 hs).1 (mem_Icc.1 hs).2) (by positivity)
      _ < (Fintype.card Ω : ℝ) := by
          have hΩ : Fintype.card Ω = (n.choose 3) ^ (n + 1) := by
            simpa only [notMem_empty, IsEmpty.forall_iff, implies_true, filter_true, card_univ,
              card_empty, pow_zero, one_mul, Nat.sub_zero] using card_badThreeXORPair n ∅ ∅
          simpa only [hΩ, Nat.cast_pow] using mul_lt_of_lt_one_right (pow_pos hnc (n + 1))
            (by linarith [sum_half_pow_Icc_le (k := r) (by omega),
              pow_pos (by norm_num : (0 : ℝ) < 1 / 2) r])
  obtain ⟨H, -, hH⟩ := exists_mem_notMem_of_card_lt_card
    ((card_univ (α := Ω)).symm ▸ Nat.cast_lt (α := ℝ).1 hlt : #badAll < #(univ : Finset Ω))
  exact ⟨fun e => (H e).val, fun e => (H e).property,
    isBoundaryExpander_of_not_contained (by omega) _ (fun e => (H e).property)
      fun s hs S hS U hU hsub => hH <| by
        simpa only [badAll, Ps, Pu, mem_biUnion, mem_powersetCard, subset_univ, true_and,
          mem_filter, mem_univ] using ⟨s, hs, S, hS, U, hU, hsub⟩⟩

/-! ### 3. Unsatisfiable right-hand side and `ZMod 2` dual kernel witness -/

private lemma parityOn_toZMod2 {ι : Type*} (S : Finset ι) (a : ι → Bool) :
    (if parityOn S a then (1 : ZMod 2) else 0) = ∑ i ∈ S, if a i then (1 : ZMod 2) else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [parityOn_empty]
  | insert i S hi ih =>
    rw [parityOn_insert hi, sum_insert hi, ← ih]
    cases a i <;> cases parityOn S a <;> decide

/-- Whenever there are strictly more equations than variables (`n < m`), pigeonhole on the
transpose incidence map over `ZMod 2` produces a right-hand side `b : Fin m → Bool` and a kernel
certificate `s : Fin m → ZMod 2` making `xorParitySystem H b` unsatisfiable while `A_Hᵀ s = 0` and
`⟨b, s⟩ = 1`. -/
theorem exists_unsat_rhs_of_lt {m n : ℕ} (hmn : n < m) (H : Fin m → Finset (Fin n)) :
    ∃ (b : Fin m → Bool) (s : Fin m → ZMod 2),
      (¬ ∃ a : Fin n → Bool, (xorParitySystem H b).Holds a) ∧
      (∀ v : Fin n, ∑ e : Fin m, (if v ∈ H e then s e else 0) = 0) ∧
      ∑ e : Fin m, (if b e then s e else 0) = 1 := by
  let AT (s : Fin m → ZMod 2) (v : Fin n) : ZMod 2 := ∑ e : Fin m, if v ∈ H e then s e else 0
  obtain ⟨s₁, s₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt AT <| by
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      Nat.pow_lt_pow_right (by decide) hmn
  let s : Fin m → ZMod 2 := s₁ - s₂
  obtain ⟨e₀, he₀⟩ := Function.ne_iff.1 (sub_ne_zero.2 hne)
  let b : Fin m → Bool := fun e => decide (e = e₀)
  have hAT (v : Fin n) : ∑ e : Fin m, (if v ∈ H e then s e else 0) = 0 := by
    rw [show (∑ e : Fin m, if v ∈ H e then s e else 0) = AT s₁ v - AT s₂ v from by
      simpa only [AT, s, Pi.sub_apply, ← sum_sub_distrib] using
        sum_congr rfl fun e _ => by split_ifs <;> simp, congrFun heq v, sub_self]
  have hbs : ∑ e : Fin m, (if b e then s e else 0) = 1 := by
    simpa only [b, decide_eq_true_eq, sum_ite_eq', mem_univ, ↓reduceIte] using
      Cslib.ForMathlib.ZMod.ne_zero_iff_eq_one.1 he₀
  refine ⟨b, s, fun ⟨a, ha⟩ => one_ne_zero <| hbs.symm.trans ?_, hAT, hbs⟩
  calc ∑ e : Fin m, (if b e then s e else 0)
      = ∑ e : Fin m, ∑ v : Fin n,
          (if v ∈ H e then s e else 0) * (if a v then (1 : ZMod 2) else 0) :=
        sum_congr rfl fun e _ => by
          rw [show (if b e then s e else 0) = s e * (if b e then (1 : ZMod 2) else 0) by
              cases b e <;> simp,
            ← (show parityOn (H e) a = b e from ha ⟨H e, b e⟩ (List.mem_ofFn.2 ⟨e, rfl⟩)),
            parityOn_toZMod2, mul_sum]
          conv_lhs => rw [← univ_inter (H e), ← sum_ite_mem]
          exact sum_congr rfl fun v _ => by split_ifs <;> simp
    _ = ∑ v : Fin n,
          (∑ e : Fin m, if v ∈ H e then s e else 0) * (if a v then (1 : ZMod 2) else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun v _ => (sum_mul _ _ _).symm
    _ = 0 := by simp [hAT]

/-! ### 4. Width lower bound and linear `±1` `SOS` & `0/1` `SOS.Psatz` degree lower bounds -/

private lemma uniqueBoundary_subset_parityBoundary {m n : ℕ} (H : Fin m → Finset (Fin n))
    (S : Finset (Fin m)) :
    uniqueBoundary H S ⊆ parityBoundary H S := fun _ hv => by
  rw [mem_parityBoundary, (mem_filter.1 hv).2]

/-- **Width lower bound from boundary expansion**: if `H` is an `(r, 1/2)` unique-boundary expander
with `1 ≤ r` and `4 * d ≤ r`, then width-`d` parity derivations from `xorParitySystem H b` never
reach `0 = 1`. -/
theorem not_derives_xorParitySystem_empty_true {m n r d : ℕ} {H : Fin m → Finset (Fin n)}
    (hExp : IsBoundaryExpander H r) (hr : 1 ≤ r) (hd : 4 * d ≤ r) (b : Fin m → Bool) :
    ¬ (xorParitySystem H b).Derives d ∅ true := by
  have hbound (S : Finset (Fin m)) (hSr : #S ≤ r) : #S ≤ 2 * #(parityBoundary H S) :=
    (Nat.eq_zero_or_pos #S).elim (fun h0 => by omega) fun hpos =>
      (hExp S hpos hSr).trans
        (Nat.mul_le_mul_left 2 (card_le_card (uniqueBoundary_subset_parityBoundary H S)))
  have hinv {T : Finset (Fin n)} {c : Bool} (h : (xorParitySystem H b).Derives d T c) :
      ∃ S : Finset (Fin m), parityBoundary H S = T ∧ parityOn S b = c ∧ #S ≤ 2 * d := by
    induction h with
    | empty => exact ⟨∅, parityBoundary_empty H, parityOn_empty b, by simp⟩
    | mem he hT =>
      obtain ⟨e, hEq⟩ := List.mem_ofFn.1 he
      obtain ⟨rfl, rfl⟩ := ParityEquation.mk.inj hEq
      exact ⟨{e}, parityBoundary_singleton H e, parityOn_singleton e b, by
        linarith [parityBoundary_singleton H e ▸ hbound {e} (by simpa using hr)]⟩
    | symmDiff _ _ hST ih₁ ih₂ =>
      obtain ⟨S₁, rfl, rfl, h₁⟩ := ih₁
      obtain ⟨S₂, rfl, rfl, h₂⟩ := ih₂
      exact ⟨S₁ ∆ S₂, parityBoundary_symmDiff H S₁ S₂, parityOn_symmDiff S₁ S₂ b, by
        linarith [parityBoundary_symmDiff H S₁ S₂ ▸
          hbound (S₁ ∆ S₂) ((card_symmDiff_le S₁ S₂).trans (by omega))]⟩
  intro hder
  obtain ⟨S, hvars, hpar, hcard⟩ := hinv hder
  exact Bool.false_ne_true <|
    (card_eq_zero.1 (by linarith [hvars ▸ hbound S (by omega), card_empty (α := Fin n)]) ▸
      parityOn_empty b : parityOn S b = false).symm.trans hpar

/-- **Schoenebeck's `±1` Sum-of-Squares degree lower bound for boundary-expander XOR systems**:
over every strictly ordered commutative ring `R`, if `H` is an `(r, 1/2)` unique-boundary expander
with `1 ≤ r` and `4 * d ≤ r`, then `(xorParitySystem H b).toPolys R` has no `SOS` refutation of
degree at most `d`. -/
theorem not_sos_refutableInDegree_xorParitySystem {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n r d : ℕ} {H : Fin m → Finset (Fin n)}
    (hExp : IsBoundaryExpander H r) (hr : 1 ≤ r) (hd : 4 * d ≤ r) (b : Fin m → Bool) :
    ¬ SOS.RefutableInDegree ((xorParitySystem H b).toPolys R) d :=
  ParitySystem.not_sos_refutableInDegree_toPolys
    (not_derives_xorParitySystem_empty_true hExp hr hd b)

/-! #### Exact `0/1` `SOS.Psatz` lift from `±1` `SOS` pseudo-expectations on `3-XOR` CNFs -/

section PsatzLift

variable {R : Type*} [Field R]

private noncomputable def affineSub (n : ℕ) (R : Type*) [Field R] :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun v : Fin n => C (1 / 2 : R) * (1 - X v)

private lemma affineSub_X {n : ℕ} (v : Fin n) :
    affineSub n R (X v) = C (1 / 2 : R) * (1 - X v) := by
  simp only [affineSub, aeval_X]

private lemma totalDegree_affineSub_le {n : ℕ} (p : MvPolynomial (Fin n) R) :
    (affineSub n R p).totalDegree ≤ p.totalDegree := by
  total_degree [affineSub]

private lemma totalDegree_eq_one_of_mem_cnfIneqs {m n : ℕ} {H : Fin m → Finset (Fin n)}
    (hk : ∀ e, #(H e) = 3) (b : Fin m → Bool) :
    ∀ f ∈ (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin n) R)), f.totalDegree = 1 := by
  refine SOS.Psatz.forall_mem_cnfIneqs_iff.2
    ⟨fun c hc => le_antisymm c.toIneq.totalDegree_toPoly_le ?_,
      totalDegree_X, totalDegree_one_sub_X⟩
  obtain ⟨e, -, he⟩ := List.mem_flatMap.1 hc
  obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq he
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.1 (hk e ▸ Nat.zero_lt_succ 2 : 0 < #(H e))
  refine SOS.Psatz.one_le_totalDegree_of_coeff_single_ne_zero (v := v₀) ?_
  rw [Clause.toPoly_toIneq, ← lcoeff_apply, map_sub, map_sum, lcoeff_apply, coeff_one,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero, Finset.sum_eq_single (v₀, !y v₀)]
  · cases y v₀ <;> simp [map_sub, coeff_one]
  · intro l hl hne
    have hvne : l.1 ≠ v₀ := fun hv => hne <|
      Prod.ext hv ((Clause.mem_exclude.1 (List.mem_toFinset.1 hl)).2.trans (by rw [hv]))
    cases l.2 <;> simp [map_sub, coeff_one, coeff_X, Finsupp.single_left_inj one_ne_zero, hvne.symm]
  · exact fun h => absurd (List.mem_toFinset.2 (Clause.mem_exclude.2 ⟨hv₀, rfl⟩)) h

private lemma C_mul_natCast_eq {n : ℕ} {a b : R} {k : ℕ} (h : a * (k : R) = b) :
    (C a : MvPolynomial (Fin n) R) * (k : MvPolynomial (Fin n) R) = C b := by
  rw [← map_natCast C k, ← map_mul, h]

private lemma affineSub_xorClause_eq [CharZero R] {n : ℕ} {v₁ v₂ v₃ : Fin n} (h12 : v₁ ≠ v₂)
    (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (A : Finset (Fin n)) :
    affineSub n R ((Clause.exclude {v₁, v₂, v₃} fun i => decide (i ∈ A)).toIneq.toPoly) =
      C (1 / 2 : R) * (1 + C (if v₁ ∈ A then (1 : R) else -1) * X v₁ +
        C (if v₂ ∈ A then (1 : R) else -1) * X v₂ +
        C (if v₃ ∈ A then (1 : R) else -1) * X v₃) := by
  have hfin : (Clause.exclude ({v₁, v₂, v₃} : Finset (Fin n)) fun i => decide (i ∈ A)).toFinset =
      {(v₁, !decide (v₁ ∈ A)), (v₂, !decide (v₂ ∈ A)), (v₃, !decide (v₃ ∈ A))} := by
    ext ⟨v, pol⟩
    simp only [List.mem_toFinset, Clause.mem_exclude, mem_insert, mem_singleton, Prod.mk.injEq]
    grind
  have h2 : (C (1 / 2 : R) : MvPolynomial (Fin n) R) * 2 = 1 :=
    (C_mul_natCast_eq (k := 2) (b := (1 : R)) (by norm_num)).trans C_1
  have hlit (v : Fin n) :
      affineSub n R (bif !decide (v ∈ A) then X v else 1 - X v) =
        C (1 / 2 : R) * (1 + C (if v ∈ A then (1 : R) else -1) * X v) := by
    by_cases hv : v ∈ A <;>
      simp only [hv, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.cond_false,
        Bool.cond_true, ↓reduceIte, map_sub, map_one, map_neg, affineSub_X, one_mul, neg_mul]
    · linear_combination -h2
    · ring
  rw [Clause.toPoly_toIneq, map_sub, map_sum, map_one, hfin,
    sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton,
    hlit v₁, hlit v₂, hlit v₃]
  linear_combination h2

private lemma signed_prod_sub_one_eq_parityPoly {n : ℕ} {v₁ v₂ v₃ : Fin n} (h12 : v₁ ≠ v₂)
    (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (A : Finset (Fin n)) (c : Bool)
    (hA_par : parityOn {v₁, v₂, v₃} (fun i => decide (i ∈ A)) ≠ c) :
    (C (if v₁ ∈ A then (1 : R) else -1) * X v₁) * (C (if v₂ ∈ A then (1 : R) else -1) * X v₂) *
        (C (if v₃ ∈ A then (1 : R) else -1) * X v₃) - 1 =
      C ((-1 : R) ^ c.toNat) * ParitySystem.parityPoly R {v₁, v₂, v₃} c := by
  let σ (v : Fin n) : R := if v ∈ A then 1 else -1
  have h123 : v₁ ∉ ({v₂, v₃} : Finset _) := by simp [h12, h13]
  have h23' : v₂ ∉ ({v₃} : Finset _) := by simp [h23]
  have hσ_prod : σ v₁ * σ v₂ * σ v₃ = (-1 : R) ^ c.toNat := by
    rw [parityOn_insert h123, parityOn_insert h23', parityOn_singleton] at hA_par
    dsimp only [σ]
    by_cases h1 : v₁ ∈ A <;> by_cases h2 : v₂ ∈ A <;> by_cases h3 : v₃ ∈ A <;> cases c <;>
      simp only [h1, h2, h3, decide_true, decide_false, ↓reduceIte, Bool.toNat_true,
        Bool.toNat_false, pow_zero, pow_one] at hA_par ⊢ <;>
      first | exact False.elim (hA_par (by decide)) | norm_num
  rw [ParitySystem.parityPoly, prod_insert h123, prod_insert h23', prod_singleton]
  linear_combination (X v₁ * X v₂ * X v₃) *
      (by rw [← map_mul, ← map_mul, hσ_prod] :
        C (σ v₁) * C (σ v₂) * C (σ v₃) = (C ((-1 : R) ^ c.toNat) : MvPolynomial (Fin n) R)) +
    (by rw [← map_pow, show ((-1 : R) ^ c.toNat) ^ 2 = 1 by cases c <;> norm_num, map_one] :
      (C ((-1 : R) ^ c.toNat) : MvPolynomial (Fin n) R) ^ 2 = 1)

variable [LinearOrder R] [IsStrictOrderedRing R]

private lemma exists_sq_mod_ideal_box {m n : ℕ} {H : Fin m → Finset (Fin n)} (b : Fin m → Bool)
    (v : Fin n) (σ : R) (hσ : σ ^ 2 = 1) :
    ∃ (c : R) (u : MvPolynomial (Fin n) R),
      0 ≤ c ∧ u.totalDegree ≤ 1 ∧
      C (1 / 2 : R) * (1 + C σ * X v) - C c * u ^ 2 ∈
        SOS.Psatz.eqIdeal {g | g ∈ (xorParitySystem H b).toPolys R} 4 := by
  refine ⟨1, C (1 / 2 : R) * (1 + C σ * X v), zero_le_one, by total_degree, ?_⟩
  convert SOS.Psatz.mul_mem_eqIdeal_of_mem (E := {g | g ∈ (xorParitySystem H b).toPolys R})
    (h := C (-1 / 4 : R)) (d := 4)
    (ParitySystem.X_sq_sub_one_mem_toPolys (R := R) (xorParitySystem H b) v)
    (by total_degree) using 1
  rw [map_one, one_mul, neg_div, map_neg, mul_pow, ← map_pow,
    show (1 / 2 : R) ^ 2 = 1 / 4 by norm_num]
  linear_combination -(1 + C σ * X v) *
      C_mul_natCast_eq (n := n) (a := (1 / 4 : R)) (b := (1 / 2 : R)) (k := 2) (by norm_num) -
    C (1 / 4 : R) * X v ^ 2 *
      (by rw [← map_pow, hσ, map_one] : (C σ : MvPolynomial (Fin n) R) ^ 2 = 1)

private lemma exists_sq_mod_ideal_xorClause {m n : ℕ} {H : Fin m → Finset (Fin n)}
    (hk : ∀ e, #(H e) = 3) (b : Fin m → Bool) {e : Fin m} {A : Finset (Fin n)}
    (hA_par : parityOn (H e) (fun i => decide (i ∈ A)) ≠ b e) :
    ∃ (c : R) (u : MvPolynomial (Fin n) R),
      0 ≤ c ∧ u.totalDegree ≤ 1 ∧
      affineSub n R ((Clause.exclude (H e) fun i => decide (i ∈ A)).toIneq.toPoly) - C c * u ^ 2 ∈
        SOS.Psatz.eqIdeal {g | g ∈ (xorParitySystem H b).toPolys R} 4 := by
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hHe⟩ := Finset.card_eq_three.1 (hk e)
  let Z (v : Fin n) : MvPolynomial (Fin n) R := C (if v ∈ A then (1 : R) else -1) * X v
  have hZ_sq (v : Fin n) : Z v ^ 2 - 1 = X v ^ 2 - 1 := by
    simp only [Z, mul_pow, ← map_pow,
      show (if v ∈ A then (1 : R) else -1) ^ 2 = 1 by split_ifs <;> norm_num, map_one, one_mul]
  refine ⟨(1 / 8 : R), 1 + Z v₁ + Z v₂ + Z v₃, by norm_num, by total_degree, ?_⟩
  have hterm (x y z : Fin n) :
      (C (-1 / 8 : R) + C (1 / 4 : R) * (Z x * Z y)) * (X z ^ 2 - 1) ∈
        SOS.Psatz.eqIdeal {g | g ∈ (xorParitySystem H b).toPolys R} 4 :=
    SOS.Psatz.mul_mem_eqIdeal_of_mem (ParitySystem.X_sq_sub_one_mem_toPolys _ z) (by total_degree)
  convert add_mem (add_mem (add_mem (hterm v₂ v₃ v₁) (hterm v₁ v₃ v₂)) (hterm v₁ v₂ v₃))
    (SOS.Psatz.mul_mem_eqIdeal_of_mem
      (h := C (-1 / 4 : R) * C ((-1 : R) ^ (b e).toNat) * (Z v₁ + Z v₂ + Z v₃))
      (ParitySystem.parityPoly_mem_toPolys (List.mem_ofFn.2 ⟨e, rfl⟩))
      (by total_degree [ParitySystem.totalDegree_parityPoly_le, hk e])) using 1
  rw [hHe, affineSub_xorClause_eq h12 h13 h23 A, neg_div, map_neg, neg_div, map_neg,
    ← hZ_sq v₁, ← hZ_sq v₂, ← hZ_sq v₃]
  linear_combination -(1 + Z v₁ + Z v₂ + Z v₃) *
      C_mul_natCast_eq (n := n) (a := (1 / 8 : R)) (b := (1 / 2 : R)) (k := 4) (by norm_num) -
    (Z v₁ * Z v₂ + Z v₁ * Z v₃ + Z v₂ * Z v₃ - Z v₁ - Z v₂ - Z v₃) *
      C_mul_natCast_eq (n := n) (a := (1 / 8 : R)) (b := (1 / 4 : R)) (k := 2) (by norm_num) -
    C (1 / 4 : R) * (Z v₁ + Z v₂ + Z v₃) *
      signed_prod_sub_one_eq_parityPoly (R := R) h12 h13 h23 A (b e) (hHe ▸ hA_par)

/-- Every inequality `f ∈ cnfIneqs (xorCNF H b)` transforms under `X v ↦ (1 - X v) / 2` into a
nonnegative multiple of a degree-`≤ 1` square modulo degree-`≤ 4` multiples of equations in
`(xorParitySystem H b).toPolys R`. -/
private lemma exists_sq_mod_ideal_of_mem_cnfIneqs {m n : ℕ} {H : Fin m → Finset (Fin n)}
    (hk : ∀ e, #(H e) = 3) (b : Fin m → Bool) :
    ∀ f ∈ (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin n) R)),
    ∃ (c : R) (u : MvPolynomial (Fin n) R),
      0 ≤ c ∧ u.totalDegree ≤ 1 ∧
      affineSub n R f - C c * u ^ 2 ∈
        SOS.Psatz.eqIdeal {g | g ∈ (xorParitySystem H b).toPolys R} 4 := by
  refine SOS.Psatz.forall_mem_cnfIneqs_iff.2 ⟨fun _ hcl => ?_, fun v => ?_, fun v => ?_⟩
  · obtain ⟨_, -, hcl⟩ := List.mem_flatMap.1 hcl
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hcl
    exact exists_sq_mod_ideal_xorClause hk b (mem_filter.1 (mem_toList.1 hA)).2
  · rw [affineSub_X, show (1 - X v : MvPolynomial (Fin n) R) = 1 + C (-1 : R) * X v by
      simp [sub_eq_add_neg]]
    exact exists_sq_mod_ideal_box b v (-1) (by norm_num)
  · rw [map_sub, map_one, affineSub_X,
      show (1 - C (1 / 2 : R) * (1 - X v) : MvPolynomial (Fin n) R) =
        C (1 / 2 : R) * (1 + C (1 : R) * X v) by
        rw [map_one, one_mul]
        linear_combination
          -(C_mul_natCast_eq (n := n) (a := (1 / 2 : R)) (b := (1 : R)) (k := 2)
            (by norm_num)).trans C_1]
    exact exists_sq_mod_ideal_box b v 1 (by norm_num)

private theorem psatzPseudoExpectationOfSOS_map_mul_eq_zero {m n d : ℕ}
    {H : Fin m → Finset (Fin n)} (b : Fin m → Bool)
    (E : SOS.PseudoExpectation ((xorParitySystem H b).toPolys R) (2 * d + 2))
    {g q : MvPolynomial (Fin n) R} (hg : g ∈ SOS.Psatz.booleanAxioms (Fin n) R)
    (hq : (q * g).totalDegree ≤ d) :
    (E.toLinearMap.comp (affineSub n R).toLinearMap) (q * g) = 0 := by
  obtain ⟨v, rfl⟩ := SOS.Psatz.mem_booleanAxioms.1 hg
  have hmul : affineSub n R (q * (X v ^ 2 - X v)) =
      (C (1 / 4 : R) * affineSub n R q) * (X v ^ 2 - 1) := by
    rw [map_mul, map_sub, map_pow, affineSub_X, mul_pow, ← map_pow,
      show (1 / 2 : R) ^ 2 = 1 / 4 by norm_num]
    linear_combination affineSub n R q * (1 - X v) *
      C_mul_natCast_eq (n := n) (a := (1 / 4 : R)) (b := (1 / 2 : R)) (k := 2) (by norm_num)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hmul]
  exact E.map_mul_eq_zero (X v ^ 2 - 1)
    (ParitySystem.X_sq_sub_one_mem_toPolys (xorParitySystem H b) v) _
    (hmul ▸ (totalDegree_affineSub_le _).trans (hq.trans (by omega)))

private theorem psatzPseudoExpectationOfSOS_map_sq_mul_prod_nonneg {m n d : ℕ}
    {H : Fin m → Finset (Fin n)} (hk : ∀ e, #(H e) = 3) (b : Fin m → Bool)
    (E : SOS.PseudoExpectation ((xorParitySystem H b).toPolys R) (2 * d + 2))
    (S : Finset (MvPolynomial (Fin n) R)) (s : MvPolynomial (Fin n) R)
    (hS : (S : Set (MvPolynomial (Fin n) R)) ⊆ SOS.Psatz.cnfIneqs (xorCNF H b))
    (hdeg : 2 * s.totalDegree + ∑ f ∈ S, f.totalDegree ≤ d) :
    0 ≤ (E.toLinearMap.comp (affineSub n R).toLinearMap) (s ^ 2 * ∏ f ∈ S, f) := by
  classical
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_pow, map_prod]
  have ht0 : 2 * (affineSub n R s).totalDegree + 2 * #S ≤ 2 * d := by
    have : ∑ f ∈ S, f.totalDegree = #S := by
      simpa using Finset.sum_congr rfl fun f hf => totalDegree_eq_one_of_mem_cnfIneqs hk b f (hS hf)
    linarith [totalDegree_affineSub_le s]
  generalize affineSub n R s = t at ht0 ⊢
  clear s hdeg
  induction S using Finset.induction_on generalizing t with
  | empty =>
    simp only [prod_empty, mul_one, card_empty, mul_zero, add_zero] at ht0 ⊢
    exact E.map_sq_nonneg t (by omega)
  | insert f T hfT ih =>
    have hT_in := Set.Subset.trans (Finset.coe_subset.2 (Finset.subset_insert f T)) hS
    obtain ⟨c, u, hc0, hu_deg, hdiff⟩ :=
      exists_sq_mod_ideal_of_mem_cnfIneqs (R := R) hk b f (hS (mem_insert_self f T))
    rw [card_insert_of_notMem hfT] at ht0
    have herr_deg : (t ^ 2 * ∏ g ∈ T, affineSub n R g).totalDegree ≤ 2 * t.totalDegree + #T := by
      total_degree [(totalDegree_finsetProd_le_card_mul fun g hg =>
        (totalDegree_affineSub_le g).trans
          (totalDegree_eq_one_of_mem_cnfIneqs hk b g (hT_in hg)).le).trans_eq (mul_one _)]
    rw [prod_insert hfT, show t ^ 2 * (affineSub n R f * ∏ g ∈ T, affineSub n R g) =
        C c * ((t * u) ^ 2 * ∏ g ∈ T, affineSub n R g) +
          (t ^ 2 * ∏ g ∈ T, affineSub n R g) * (affineSub n R f - C c * u ^ 2) by ring,
      map_add, C_mul', map_smul, smul_eq_mul,
      show E.toLinearMap
          ((t ^ 2 * ∏ g ∈ T, affineSub n R g) * (affineSub n R f - C c * u ^ 2)) = 0 by
        simpa using E.psatz.map_eq_zero_of_mem_eqIdeal
          (SOS.Psatz.eqIdeal_mono Set.Subset.rfl (by omega) (SOS.Psatz.mul_mem_eqIdeal _ hdiff)),
      add_zero]
    exact mul_nonneg hc0 (ih hT_in (t * u)
      (by linarith [(totalDegree_mul t u).trans (Nat.add_le_add_left hu_deg _)]))

/-- **Lifting a `±1` `SOS` pseudo-expectation to `0/1` `SOS.Psatz` on `xorCNF`**: over any strictly
ordered field `R`, any degree-`(2 * d + 2)` `±1` pseudo-expectation for `xorParitySystem H b`
(with `#(H e) = 3`) induces a degree-`d` `0/1` `SOS.Psatz` pseudo-expectation on `xorCNF H b`. -/
private noncomputable def psatzPseudoExpectationOfSOS {m n d : ℕ} {H : Fin m → Finset (Fin n)}
    (hk : ∀ e, #(H e) = 3) (b : Fin m → Bool)
    (E : SOS.PseudoExpectation ((xorParitySystem H b).toPolys R) (2 * d + 2)) :
    SOS.Psatz.PseudoExpectation (SOS.Psatz.cnfIneqs (xorCNF H b))
      (SOS.Psatz.booleanAxioms (Fin n) R) d where
  toLinearMap := E.toLinearMap.comp (affineSub n R).toLinearMap
  map_one := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, E.map_one]
  map_mul_eq_zero _ hg _ hq := psatzPseudoExpectationOfSOS_map_mul_eq_zero b E hg hq
  map_sq_mul_prod_nonneg := psatzPseudoExpectationOfSOS_map_sq_mul_prod_nonneg hk b E

/-- **Schoenebeck's `0/1` `CNF` `SOS.Psatz` degree lower bound for 3-uniform boundary expanders**:
over every strictly ordered field `R`, if `H` is a 3-uniform `(r, 1/2)` unique-boundary expander
with `4 * (2 * d + 2) ≤ r`, then `xorCNF H b` has no `SOS.Psatz` refutation of degree at most `d`.
-/
theorem not_psatz_refutableInDegree_xorCNF {m n r d : ℕ} {H : Fin m → Finset (Fin n)}
    (hk : ∀ e, #(H e) = 3) (hExp : IsBoundaryExpander H r)
    (hd : 4 * (2 * d + 2) ≤ r) (b : Fin m → Bool) :
    ¬ SOS.Psatz.RefutableInDegree
        (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin n) R))
        (SOS.Psatz.booleanAxioms (Fin n) R) d := by
  have hE : SOS.PseudoExpectation ((xorParitySystem H b).toPolys R) (2 * d + 2) :=
    ParitySystem.pseudoExpectation (not_derives_xorParitySystem_empty_true hExp (by omega) hd b)
  exact (psatzPseudoExpectationOfSOS hk b hE).not_refutableInDegree

end PsatzLift

/-! ### 5. Constant-degree linear-size `NS(char = 2)` / `PC(char = 2)` upper bounds & separation -/

/-- **Characteristic-2 Nullstellensatz refutation of unsatisfiable 3-XOR CNFs**: over every
commutative ring `R` of characteristic `2`, any kernel vector `s : Fin m → ZMod 2` certifying
`0 = 1` for `(H, b)` (with `#(H e) = 3`) produces a Nullstellensatz refutation of
`(xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R` of degree `≤ 3` and linear monomial size
`≤ 32 * m` (without using Boolean axioms). -/
theorem exists_ns_refutation_xorCNF_of_charP_two {m n : ℕ} {R : Type*} [CommRing R] [CharP R 2]
    {H : Fin m → Finset (Fin n)} (hk : ∀ e, #(H e) = 3) {b : Fin m → Bool} {s : Fin m → ZMod 2}
    (hAT : ∀ v : Fin n, ∑ e : Fin m, (if v ∈ H e then s e else 0) = 0)
    (hbs : ∑ e : Fin m, (if b e then s e else 0) = 1) :
    ∃ P, NS.IsProof ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) P 1 ∧
      NS.size ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) P ≤ 32 * m ∧
      NS.degree ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) P ≤ 3 := by
  classical
  let S₁ : Finset (Fin m) := Finset.univ.filter fun e => s e = 1
  let idxSet : Finset (Σ _ : Fin m, Finset (Fin n)) := S₁.sigma fun e =>
    {A ∈ (H e).powerset | parityOn (H e) (fun i => decide (i ∈ A)) ≠ b e}
  let polyOf (p : Σ _ : Fin m, Finset (Fin n)) : MvPolynomial (Fin n) R :=
    (Clause.exclude (H p.1) fun i => decide (i ∈ p.2)).toBoolPoly R
  obtain ⟨P₀, hP₀_proof, hP₀_sz, hP₀_deg⟩ :=
    NS.exists_isProof_of_unit_sum (F := (xorCNF H b).toBoolPolys R) idxSet polyOf
      (fun p hp => by
        simp only [CNF.toBoolPolys, xorCNF, List.mem_map, List.mem_flatMap,
          List.mem_finRange, true_and]
        exact ⟨_, ⟨p.1, List.mem_map.2 ⟨p.2, mem_toList.2 (mem_sigma.1 hp).2, rfl⟩⟩, rfl⟩)
      (fun p _ => (Clause.totalDegree_toBoolPoly_le _).trans
        ((Clause.length_exclude _ _).trans_le (hk p.1).le))
  have hcount (P : Fin m → Prop) [DecidablePred P] (z : ZMod 2)
      (hz : ∑ e : Fin m, (if P e then s e else 0) = z) :
      (#{e ∈ S₁ | P e} : MvPolynomial (Fin n) R) = (z.val : MvPolynomial (Fin n) R) := by
    rw [CharP.cast_eq_mod (R := MvPolynomial (Fin n) R) (p := 2), ← ZMod.val_natCast,
      show (#{e ∈ S₁ | P e} : ZMod 2) = z by
        rw [← hz, ← Finset.sum_filter, Cslib.ForMathlib.sum_zmodTwo_eq_card_filter]
        simp only [S₁, Finset.filter_filter, Cslib.ForMathlib.ZMod.ne_zero_iff_eq_one, and_comm]]
  obtain ⟨P, hP_proof, hP_sz, hP_deg⟩ :=
    NS.exists_isProof_append_right (G := boolAxioms (Fin n) R) <|
    (by
      rw [Finset.sum_sigma,
        Finset.sum_congr rfl fun e _ => CNF.sum_toBoolPoly_exclude_parityOn_ne (R := R) (H e) (b e),
        Finset.sum_add_distrib, Finset.sum_boole, hcount (fun e => b e = true) 1 hbs, ZMod.val_one,
        Nat.cast_one,
        show ∑ e ∈ S₁, ∑ v ∈ H e, (X v : MvPolynomial (Fin n) R) = 0 by
          rw [Finset.sum_congr rfl fun e _ => by rw [← univ_inter (H e), ← Finset.sum_ite_mem],
            Finset.sum_comm]
          exact Finset.sum_eq_zero fun v _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              hcount (fun e => v ∈ H e) 0 (hAT v), ZMod.val_zero, Nat.cast_zero, zero_mul],
        add_zero] : ∑ p ∈ idxSet, polyOf p = (1 : MvPolynomial (Fin n) R)) ▸ hP₀_proof
  refine ⟨P, hP_proof, hP_sz.symm ▸ hP₀_sz.trans <|
    (Finset.sum_le_sum (g := fun _ : Fin ((xorCNF H b).toBoolPolys R).length => 8) fun i _ =>
      let ⟨c, hc, hci⟩ := List.mem_map.1 (List.get_mem _ i)
      hci ▸ (Clause.card_support_toBoolPoly_le c).trans
        (by simp [length_of_mem_xorCNF hk b hc])).trans_eq <| by
      rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, CNF.toBoolPolys,
        List.length_map, length_xorCNF_eq_four_mul hk b]
      ring, hP_deg.symm ▸ hP₀_deg⟩

/-- **Master Schoenebeck (2008) `3-XOR` separation (`NS(char = 2)` / `PC(char = 2)` vs. `SOS` and
`SOS.Psatz`)**: for every `n ≥ 2 ^ 48`, there exists an unsatisfiable 3-uniform `3-XOR` instance
`(H, b)` of `n + 1` equations on `Fin n` whose coupled parity system `xorParitySystem H b` and
`4 * (n + 1)`-clause `3-CNF` expansion `xorCNF H b` simultaneously satisfy:
1. Over every commutative ring `R` of characteristic `2`, `xorCNF H b` has a Nullstellensatz
   refutation of degree `≤ 3` and linear monomial size `≤ 32 * (n + 1)` (and over every nontrivial
   `[CharP R 2]` ring, a Polynomial Calculus refutation of degree `≤ 3` and quadratic monomial size
   `≤ (32 * (n + 1)) ^ 2 + 4 * (32 * (n + 1))`).
2. Over every strictly ordered commutative ring `R`, `(xorParitySystem H b).toPolys R` has no
   Sum-of-Squares refutation of degree at most `n / 2 ^ 46`.
3. Over every strictly ordered field `R`, the `0/1` CNF encoding
   `(SOS.Psatz.cnfIneqs (xorCNF H b), SOS.Psatz.booleanAxioms)` has no `SOS.Psatz` refutation of
   degree at most `n / 2 ^ 48`. -/
theorem exists_threeXOR_ns_pc_vs_sos_separation (n : ℕ) (hn : 2 ^ 48 ≤ n) :
    ∃ (H : Fin (n + 1) → Finset (Fin n)) (b : Fin (n + 1) → Bool),
      (∀ e, #(H e) = 3) ∧
      (xorCNF H b).length = 4 * (n + 1) ∧
      (∀ c ∈ xorCNF H b, c.length = 3) ∧
      ¬ (xorCNF H b).Satisfiable ∧
      (¬ ∃ a : Fin n → Bool, (xorParitySystem H b).Holds a) ∧
      (∀ (R : Type u) [CommRing R] [CharP R 2],
        ∃ P, NS.IsProof ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) P 1 ∧
          NS.degree ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) P ≤ 3 ∧
          NS.size ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) P ≤ 32 * (n + 1)) ∧
      (∀ (R : Type u) [CommRing R] [Nontrivial R] [CharP R 2],
        ∃ ls, PC.IsProof ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) ls ∧
          1 ∈ ls ∧ PC.degree ls ≤ 3 ∧
          PC.size ls ≤ (32 * (n + 1)) ^ 2 + 4 * (32 * (n + 1))) ∧
      (∀ (R : Type u) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R],
        ¬ SOS.RefutableInDegree ((xorParitySystem H b).toPolys R) (n / 2 ^ 46)) ∧
      (∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R],
        ¬ SOS.Psatz.RefutableInDegree
            (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin n) R))
            (SOS.Psatz.booleanAxioms (Fin n) R) (n / 2 ^ 48)) := by
  obtain ⟨H, hk, hExp⟩ := exists_threeXOR_boundaryExpander n hn
  obtain ⟨b, s, hunsat, hAT, hbs⟩ := exists_unsat_rhs_of_lt (Nat.lt_succ_self n) H
  exact ⟨H, b, hk, length_xorCNF_eq_four_mul hk b, fun c hc => length_of_mem_xorCNF hk b hc,
    fun ⟨a, ha⟩ => hunsat ⟨a, (eval_xorCNF_eq_true_iff H b a).1 ha⟩, hunsat,
    fun R _ _ => (exists_ns_refutation_xorCNF_of_charP_two (R := R) hk hAT hbs).imp
      fun _ ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩,
    fun R _ _ _ => (exists_ns_refutation_xorCNF_of_charP_two (R := R) hk hAT hbs).elim
      fun _ ⟨hQ, hsz, hdeg⟩ => (PC.exists_refutation_of_ns hQ hsz hdeg).imp
        fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩,
    fun R _ _ _ => not_sos_refutableInDegree_xorParitySystem hExp (by omega) (by omega) b,
    fun R _ _ _ => not_psatz_refutableInDegree_xorCNF hk hExp (by omega) b⟩

end Cslib.Logic.PL
