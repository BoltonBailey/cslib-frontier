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
import CslibFrontier.Foundations.Data.Finset.SymmDiff
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Logics.Propositional.Algebraic.CNF.Parity
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.UnitSum
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Nullstellensatz
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
    List.mem_finRange, true_and, List.mem_ofFn]
  constructor
  · rintro h _ ⟨e, rfl⟩
    exact (CNF.eval_parityOnEq_eq_true_iff (H e) (b e) a).1
      ((CNF.eval_eq_true_iff a _).2 fun c hc => h c ⟨e, hc⟩)
  · rintro h c ⟨e, hc⟩
    exact (CNF.eval_eq_true_iff a _).1
      ((CNF.eval_parityOnEq_eq_true_iff (H e) (b e) a).2 (h _ ⟨e, rfl⟩)) c hc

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
  have hdouble : ∑ v ∈ S.biUnion H, #{e ∈ S | v ∈ H e} = 3 * #S := by
    calc ∑ v ∈ S.biUnion H, #{e ∈ S | v ∈ H e}
        = ∑ v ∈ S.biUnion H, ∑ e ∈ S, if v ∈ H e then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
      _ = ∑ e ∈ S, ∑ v ∈ S.biUnion H, if v ∈ H e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ S, #(H e) := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [← Finset.card_filter]
          congr 1
          ext v
          simp only [mem_filter, mem_biUnion]
          exact ⟨fun h => h.2, fun hv => ⟨⟨e, he, hv⟩, hv⟩⟩
      _ = 3 * #S := by
          simp only [hk, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub : uniqueBoundary H S ⊆ S.biUnion H := by
    intro v hv
    have h1 : #{e ∈ S | v ∈ H e} = 1 := (mem_filter.1 hv).2
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < #{e ∈ S | v ∈ H e})
    exact mem_biUnion.2 ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2⟩
  have hlow : ∑ v ∈ S.biUnion H, (if v ∈ uniqueBoundary H S then 1 else 2) ≤
      ∑ v ∈ S.biUnion H, #{e ∈ S | v ∈ H e} := by
    refine Finset.sum_le_sum fun v hv => ?_
    split_ifs with hvb
    · have h1 : #{e ∈ S | v ∈ H e} = 1 := (mem_filter.1 hvb).2
      omega
    · obtain ⟨e, heS, hve⟩ := mem_biUnion.1 hv
      have hpos : 1 ≤ #{e ∈ S | v ∈ H e} :=
        Finset.card_pos.2 ⟨e, mem_filter.2 ⟨heS, hve⟩⟩
      have hne1 : #{e ∈ S | v ∈ H e} ≠ 1 := fun h1 =>
        hvb (mem_filter.2 ⟨mem_univ v, h1⟩)
      omega
  have hsplit : ∑ v ∈ S.biUnion H, (if v ∈ uniqueBoundary H S then 1 else 2) +
      #(uniqueBoundary H S) = 2 * #(S.biUnion H) := by
    have h1 : ∑ v ∈ S.biUnion H, (if v ∈ uniqueBoundary H S then 1 else 2) +
        ∑ v ∈ S.biUnion H, (if v ∈ uniqueBoundary H S then 1 else 0) =
        ∑ _ ∈ S.biUnion H, 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
    have h2 : ∑ v ∈ S.biUnion H, (if v ∈ uniqueBoundary H S then 1 else 0) =
        #(uniqueBoundary H S) := by
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun hv => ⟨hsub hv, hv⟩⟩
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    exact h1
  omega

private lemma choose_three_div_le {u n : ℕ} (hn : 6 ≤ n) :
    (u.choose 3 : ℝ) / (n.choose 3 : ℝ) ≤ 2 * ((u : ℝ) / (n : ℝ)) ^ 3 := by
  have hchoose6 (a : ℕ) : 6 * a.choose 3 = a * (a - 1) * (a - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose a 3
    have hfac : Nat.factorial 3 = 6 := rfl
    rw [hfac, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Nat.sub_zero, mul_one] at h
    rw [← h]; ring
  have hu_le : (6 * u.choose 3 : ℝ) ≤ (u : ℝ) ^ 3 := by
    have hnat : 6 * u.choose 3 ≤ u ^ 3 := by
      rw [hchoose6]
      calc u * (u - 1) * (u - 2) ≤ u * u * u :=
            Nat.mul_le_mul (Nat.mul_le_mul_left u (Nat.sub_le u 1)) (Nat.sub_le u 2)
        _ = u ^ 3 := by ring
    exact_mod_cast hnat
  have hn_ge : (n : ℝ) ^ 3 ≤ 2 * (6 * n.choose 3 : ℝ) := by
    have hnat : n ^ 3 ≤ 2 * (6 * n.choose 3) := by
      rw [hchoose6]
      have h1 : 2 * (n - 1) * (n - 2) ≥ n * n := by
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
        nlinarith
      calc n ^ 3 = n * (n * n) := by ring
        _ ≤ n * (2 * (n - 1) * (n - 2)) := Nat.mul_le_mul_left n h1
        _ = 2 * (n * (n - 1) * (n - 2)) := by ring
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnc_pos : (0 : ℝ) < (n.choose 3 : ℝ) := by
    have : 0 < n.choose 3 := Nat.choose_pos (by omega)
    exact_mod_cast this
  rw [div_pow, div_le_iff₀ hnc_pos]
  have hmul : (u.choose 3 : ℝ) * (n : ℝ) ^ 3 ≤
      2 * (u : ℝ) ^ 3 * (n.choose 3 : ℝ) := by
    nlinarith
  have hdiv : (u.choose 3 : ℝ) ≤ 2 * (u : ℝ) ^ 3 * (n.choose 3 : ℝ) / (n : ℝ) ^ 3 :=
    (le_div_iff₀ (pow_pos hn_pos 3)).2 hmul
  linarith [show 2 * ((u : ℝ) ^ 3 / (n : ℝ) ^ 3) * (n.choose 3 : ℝ) =
    2 * (u : ℝ) ^ 3 * (n.choose 3 : ℝ) / (n : ℝ) ^ 3 by ring]

private lemma card_badThreeXORPair (n : ℕ) (S : Finset (Fin (n + 1))) (U : Finset (Fin n)) :
    #(Finset.univ.filter fun H : Fin (n + 1) → {t : Finset (Fin n) // #t = 3} =>
        ∀ e ∈ S, (H e).val ⊆ U) =
      ((#U).choose 3) ^ #S * (n.choose 3) ^ (n + 1 - #S) := by
  classical
  let Tri := {t : Finset (Fin n) // #t = 3}
  let TriU := {t : Finset (Fin n) // t ⊆ U ∧ #t = 3}
  have hTri_card : Fintype.card Tri = n.choose 3 := by
    have heq : Fintype.card Tri = #((Finset.univ : Finset (Fin n)).powersetCard 3) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun t => ⟨t.val, mem_powersetCard.2 ⟨subset_univ _, t.property⟩⟩
          invFun := fun t => ⟨t.val, (mem_powersetCard.1 t.property).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, card_powersetCard, card_univ, Fintype.card_fin]
  have hTriU_card : Fintype.card TriU = (#U).choose 3 := by
    have heq : Fintype.card TriU = #(U.powersetCard 3) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun t => ⟨t.val, mem_powersetCard.2 t.property⟩
          invFun := fun t => ⟨t.val, mem_powersetCard.1 t.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, card_powersetCard]
  have hbij : #(Finset.univ.filter fun H : Fin (n + 1) → Tri => ∀ e ∈ S, (H e).val ⊆ U) =
      Fintype.card ((S → TriU) × (({e | e ∉ S} : Finset _) → Tri)) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun H =>
          (fun e => ⟨(H.val e.val).val, (mem_filter.1 H.property).2 e.val e.property,
              (H.val e.val).property⟩,
           fun e => H.val e.val)
        invFun := fun p =>
          ⟨fun e => if he : e ∈ S then ⟨(p.1 ⟨e, he⟩).val, (p.1 ⟨e, he⟩).property.2⟩
            else p.2 ⟨e, mem_filter.2 ⟨mem_univ e, he⟩⟩,
           mem_filter.2 ⟨mem_univ _, fun e he => by
             simp only [he, ↓reduceDIte]
             exact (p.1 ⟨e, he⟩).property.1⟩⟩
        left_inv := fun H => by
          ext e
          by_cases he : e ∈ S <;> simp only [he, ↓reduceDIte]
        right_inv := fun p => by
          ext e
          · simp only [e.property, ↓reduceDIte]
          · have hne : e.val ∉ S := (mem_filter.1 e.property).2
            simp only [hne, ↓reduceDIte] }
  rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_coe, hTriU_card, hTri_card]
  congr 2
  have hcomp : #{e : Fin (n + 1) | e ∉ S} = #Sᶜ := by
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_compl]
  rw [hcomp, card_compl, Fintype.card_fin]

private lemma threeXOR_unionBound_term_le {n s : ℕ} (hn : 2 ^ 48 ≤ n) (hs2 : 2 ≤ s)
    (hsr : s ≤ n / 2 ^ 44) :
    ((n + 1).choose s : ℝ) * (n.choose ((7 * s - 1) / 4) : ℝ) *
      (((7 * s - 1) / 4).choose 3 / (n.choose 3 : ℝ)) ^ s ≤ (1 / 2 : ℝ) ^ s := by
  set u := (7 * s - 1) / 4
  have hu_ge1 : 1 ≤ u := by omega
  have hu_le_2s : u ≤ 2 * s := by omega
  have h4_exp : s ≤ 4 * (2 * s - u) := by omega
  have hs_pos : (0 : ℝ) < s := by positivity
  have hu_pos : (0 : ℝ) < u := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : ((n + 1).choose s : ℝ) ≤ (4 * (n : ℝ) / (s : ℝ)) ^ s := by
    refine (Nat.choose_le_three_mul_div_pow (n + 1) s).trans (pow_le_pow_left₀ (by positivity) ?_ s)
    have h3n : 3 ≤ n := by omega
    exact div_le_div_of_nonneg_right (by cast_linarith [h3n]) (by positivity)
  have h2 : (n.choose u : ℝ) ≤ (3 * (n : ℝ) / (u : ℝ)) ^ u :=
    Nat.choose_le_three_mul_div_pow n u
  have h3 : ((u.choose 3 : ℝ) / (n.choose 3 : ℝ)) ^ s ≤ (2 * ((u : ℝ) / (n : ℝ)) ^ 3) ^ s :=
    pow_le_pow_left₀ (by positivity) (choose_three_div_le (by omega)) s
  have hrearr : (4 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (u : ℝ)) ^ u *
      (2 * ((u : ℝ) / (n : ℝ)) ^ 3) ^ s =
      (8 : ℝ) ^ s * (3 : ℝ) ^ u *
        ((u : ℝ) ^ (3 * s - u) / ((s : ℝ) ^ s * (n : ℝ) ^ (2 * s - u))) := by
    have hu_split : (u : ℝ) ^ (3 * s) = (u : ℝ) ^ u * (u : ℝ) ^ (3 * s - u) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hn_split : (n : ℝ) ^ (3 * s) = (n : ℝ) ^ s * (n : ℝ) ^ u * (n : ℝ) ^ (2 * s - u) := by
      rw [← pow_add, ← pow_add, show s + u + (2 * s - u) = 3 * s by omega]
    rw [div_pow, mul_pow, div_pow, mul_pow, mul_pow, div_pow, div_pow, ← pow_mul, ← pow_mul,
      hu_split, hn_split]
    field_simp
    have h8 : (4 : ℝ) ^ s * (2 : ℝ) ^ s = (8 : ℝ) ^ s := by
      rw [← mul_pow]
      norm_num
    linarith [show (4 : ℝ) ^ s * (3 : ℝ) ^ u * (2 : ℝ) ^ s = (8 : ℝ) ^ s * (3 : ℝ) ^ u by
      rw [← h8]
      ring]
  have h3u : (3 : ℝ) ^ u ≤ (9 : ℝ) ^ s := by
    calc (3 : ℝ) ^ u ≤ (3 : ℝ) ^ (2 * s) := pow_le_pow_right₀ (by norm_num) hu_le_2s
      _ = (9 : ℝ) ^ s := by rw [pow_mul]; norm_num
  have hu_pow : (u : ℝ) ^ (3 * s - u) ≤ (8 : ℝ) ^ s * (s : ℝ) ^ (3 * s - u) := by
    have hu2s : (u : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hu_le_2s
    calc (u : ℝ) ^ (3 * s - u) ≤ (2 * (s : ℝ)) ^ (3 * s - u) :=
          pow_le_pow_left₀ (by positivity) hu2s _
      _ = (2 : ℝ) ^ (3 * s - u) * (s : ℝ) ^ (3 * s - u) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (3 * s) * (s : ℝ) ^ (3 * s - u) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)
      _ = (8 : ℝ) ^ s * (s : ℝ) ^ (3 * s - u) := by rw [pow_mul]; norm_num
  have hs_ratio : (u : ℝ) ^ (3 * s - u) / ((s : ℝ) ^ s * (n : ℝ) ^ (2 * s - u)) ≤
      (8 : ℝ) ^ s * ((s : ℝ) / (n : ℝ)) ^ (2 * s - u) := by
    have hss : (s : ℝ) ^ (3 * s - u) = (s : ℝ) ^ s * (s : ℝ) ^ (2 * s - u) := by
      rw [← pow_add, show s + (2 * s - u) = 3 * s - u by omega]
    rw [div_pow]
    calc (u : ℝ) ^ (3 * s - u) / ((s : ℝ) ^ s * (n : ℝ) ^ (2 * s - u))
        ≤ ((8 : ℝ) ^ s * (s : ℝ) ^ (3 * s - u)) / ((s : ℝ) ^ s * (n : ℝ) ^ (2 * s - u)) :=
          div_le_div_of_nonneg_right hu_pow (by positivity)
      _ = (8 : ℝ) ^ s * ((s : ℝ) ^ (2 * s - u) / (n : ℝ) ^ (2 * s - u)) := by rw [hss]; field_simp
  have hprod : ((n + 1).choose s : ℝ) * (n.choose u : ℝ) *
      ((u.choose 3 : ℝ) / (n.choose 3 : ℝ)) ^ s ≤
      (1024 : ℝ) ^ s * ((s : ℝ) / (n : ℝ)) ^ (2 * s - u) := by
    calc ((n + 1).choose s : ℝ) * (n.choose u : ℝ) * ((u.choose 3 : ℝ) / (n.choose 3 : ℝ)) ^ s
        ≤ (4 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (u : ℝ)) ^ u *
            (2 * ((u : ℝ) / (n : ℝ)) ^ 3) ^ s :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
      _ = (8 : ℝ) ^ s * (3 : ℝ) ^ u *
            ((u : ℝ) ^ (3 * s - u) / ((s : ℝ) ^ s * (n : ℝ) ^ (2 * s - u))) := hrearr
      _ ≤ (8 : ℝ) ^ s * (9 : ℝ) ^ s * ((8 : ℝ) ^ s * ((s : ℝ) / (n : ℝ)) ^ (2 * s - u)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3u (by positivity)) hs_ratio
            (by positivity) (by positivity)
      _ = (576 : ℝ) ^ s * ((s : ℝ) / (n : ℝ)) ^ (2 * s - u) := by
          rw [← mul_assoc, show (8 : ℝ) ^ s * (9 : ℝ) ^ s * (8 : ℝ) ^ s = (576 : ℝ) ^ s by
            rw [← mul_pow, ← mul_pow]; norm_num]
      _ ≤ (1024 : ℝ) ^ s * ((s : ℝ) / (n : ℝ)) ^ (2 * s - u) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) s)
            (by positivity)
  refine hprod.trans (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) ?_)
  have hsn : (s : ℝ) / (n : ℝ) ≤ 1 / (2 ^ 44 : ℝ) := by
    have hsr' : s * 2 ^ 44 ≤ n := by have := Nat.div_mul_le_self n (2 ^ 44); nlinarith
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    cast_linarith [hsr']
  calc ((1024 : ℝ) ^ s * ((s : ℝ) / (n : ℝ)) ^ (2 * s - u)) ^ 4
      = ((1024 : ℝ) ^ 4) ^ s * ((s : ℝ) / (n : ℝ)) ^ (4 * (2 * s - u)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s 4, pow_mul, mul_comm (2 * s - u) 4]
    _ ≤ ((1024 : ℝ) ^ 4) ^ s * (1 / (2 ^ 44 : ℝ)) ^ (4 * (2 * s - u)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsn _) (by positivity)
    _ ≤ ((1024 : ℝ) ^ 4) ^ s * (1 / (2 ^ 44 : ℝ)) ^ s :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (by norm_num) h4_exp) (by positivity)
    _ = ((1024 : ℝ) ^ 4 * (1 / (2 ^ 44 : ℝ))) ^ s := (mul_pow _ _ s).symm
    _ = ((1 / 2 : ℝ) ^ 4) ^ s := by norm_num
    _ = ((1 / 2 : ℝ) ^ s) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]

private lemma sum_half_pow_Icc_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.Icc 2 k, (1 / 2 : ℝ) ^ s ≤ 1 / 2 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [Finset.Icc_eq_empty_of_lt (by decide : 1 < 2), sum_empty]
      norm_num
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [Finset.Icc_self, sum_singleton]
        norm_num
      · have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext x
          simp only [mem_Icc, mem_insert]
          omega
        rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
        have hih := ih (by omega)
        have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * (1 / 2 : ℝ) ^ k := pow_succ' _ _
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
  have hS2 : 2 ≤ #S := by
    by_contra h1
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 (by omega : #S = 1)
    have hub : uniqueBoundary H {e} = H e := by
      ext v
      simp only [uniqueBoundary, mem_filter, mem_univ, true_and]
      by_cases hv : v ∈ H e
      · have hfilt : ({e' ∈ ({e} : Finset _) | v ∈ H e'}) = {e} := by
          ext e'
          simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]
          rintro rfl
          exact hv
        simp only [hfilt, card_singleton, hv]
      · have hfilt : ({e' ∈ ({e} : Finset _) | v ∈ H e'}) = ∅ := by
          ext e'
          simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
          rintro rfl
          exact hv
        simp only [hfilt, card_empty, zero_ne_one, hv]
    rw [hub, hk e, card_singleton] at hlt
    omega
  have hbi := two_mul_card_biUnion_le hk S
  have hbi_le : #(S.biUnion H) ≤ (7 * #S - 1) / 4 := by omega
  have hu_le_n : (7 * #S - 1) / 4 ≤ n := by omega
  obtain ⟨U, hsubU, hcardU⟩ := Finset.exists_superset_card_eq hbi_le
    (by simpa only [card_univ, Fintype.card_fin] using hu_le_n)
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
  let Tri := {t : Finset (Fin n) // #t = 3}
  let Ω := Fin (n + 1) → Tri
  have hΩ_card : Fintype.card Ω = (n.choose 3) ^ (n + 1) := by
    have h0 := card_badThreeXORPair n ∅ ∅
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, filter_true, card_univ, card_empty,
      pow_zero, one_mul, Nat.sub_zero] at h0
    exact h0
  have hnc_pos : 0 < n.choose 3 := Nat.choose_pos (by omega)
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    rw [hΩ_card]
    positivity
  let uFn (s : ℕ) : ℕ := (7 * s - 1) / 4
  let badPair (S : Finset (Fin (n + 1))) (U : Finset (Fin n)) : Finset Ω :=
    Finset.univ.filter fun H => ∀ e ∈ S, (H e).val ⊆ U
  let badAll : Finset Ω :=
    (Finset.Icc 2 r).biUnion fun s =>
      ((Finset.univ : Finset (Fin (n + 1))).powersetCard s).biUnion fun S =>
        ((Finset.univ : Finset (Fin n)).powersetCard (uFn s)).biUnion fun U =>
          badPair S U
  have hnat : #badAll ≤ ∑ s ∈ Finset.Icc 2 r,
      (n + 1).choose s * n.choose (uFn s) *
        (((uFn s).choose 3) ^ s * (n.choose 3) ^ (n + 1 - s)) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard s,
          #(((Finset.univ : Finset (Fin n)).powersetCard (uFn s)).biUnion (badPair S))
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard s,
            ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard (uFn s), #(badPair S U) :=
          Finset.sum_le_sum fun S _ => Finset.card_biUnion_le
      _ = ∑ _S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard s,
            ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard (uFn s),
              (((uFn s).choose 3) ^ s * (n.choose 3) ^ (n + 1 - s)) := by
          refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun U hU => ?_
          rw [card_badThreeXORPair n S U, (mem_powersetCard.1 hS).2, (mem_powersetCard.1 hU).2]
      _ = (n + 1).choose s * n.choose (uFn s) *
            (((uFn s).choose 3) ^ s * (n.choose 3) ^ (n + 1 - s)) := by
          simp only [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin,
            smul_eq_mul, mul_assoc]
  have hdiv : (#badAll : ℝ) / (Fintype.card Ω : ℝ) < 1 := by
    calc (#badAll : ℝ) / (Fintype.card Ω : ℝ)
        ≤ (∑ s ∈ Finset.Icc 2 r,
            ((n + 1).choose s : ℝ) * (n.choose (uFn s) : ℝ) *
              (((uFn s).choose 3 : ℝ) ^ s * (n.choose 3 : ℝ) ^ (n + 1 - s))) /
            ((n.choose 3 : ℝ) ^ (n + 1)) := by
          rw [hΩ_card, Nat.cast_pow]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      _ = ∑ s ∈ Finset.Icc 2 r,
            ((n + 1).choose s : ℝ) * (n.choose (uFn s) : ℝ) *
              ((uFn s).choose 3 / (n.choose 3 : ℝ)) ^ s := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsl : s ≤ n + 1 := by have := (mem_Icc.1 hs).2; omega
          have hpow_split : (n.choose 3 : ℝ) ^ (n + 1) =
              (n.choose 3 : ℝ) ^ s * (n.choose 3 : ℝ) ^ (n + 1 - s) := by
            rw [← pow_add, Nat.add_sub_cancel' hsl]
          have hnc_r : (0 : ℝ) < (n.choose 3 : ℝ) := by positivity
          rw [hpow_split, mul_pow, inv_pow, mul_inv]
          field_simp
      _ ≤ ∑ s ∈ Finset.Icc 2 r, (1 / 2 : ℝ) ^ s :=
          Finset.sum_le_sum fun s hs =>
            threeXOR_unionBound_term_le hn (mem_Icc.1 hs).1 (mem_Icc.1 hs).2
      _ < 1 := by
          have := sum_half_pow_Icc_le (k := r) (by omega)
          have : (0 : ℝ) < (1 / 2 : ℝ) ^ r := by positivity
          linarith
  have hbad_lt : #badAll < #(Finset.univ : Finset Ω) := by
    rw [card_univ]
    exact_mod_cast (div_lt_one hΩ_pos).1 hdiv
  obtain ⟨H, -, hH⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨fun e => (H e).val, fun e => (H e).property,
    isBoundaryExpander_of_not_contained (by omega) _ (fun e => (H e).property)
      fun s hs S hS U hU hsub => hH ?_⟩
  exact mem_biUnion.2 ⟨s, hs,
    mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hS⟩,
      mem_biUnion.2 ⟨U, mem_powersetCard.2 ⟨subset_univ _, hU⟩,
        mem_filter.2 ⟨mem_univ _, hsub⟩⟩⟩⟩

/-! ### 3. Unsatisfiable right-hand side and `ZMod 2` dual kernel witness -/

private lemma parityOn_toZMod2 {ι : Type*} (S : Finset ι) (a : ι → Bool) :
    (if parityOn S a then (1 : ZMod 2) else 0) = ∑ i ∈ S, if a i then (1 : ZMod 2) else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [parityOn_empty, Bool.false_eq_true, ↓reduceIte, sum_empty]
  | insert i S hi ih =>
    rw [parityOn_insert hi, sum_insert hi]
    cases a i <;> cases h : parityOn S a
    · simp only [h, Bool.false_xor, Bool.false_eq_true, ↓reduceIte, zero_add] at ih ⊢; exact ih
    · simp only [h, Bool.false_xor, Bool.false_eq_true, ↓reduceIte, zero_add] at ih ⊢; exact ih
    · simp only [h, Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [← ih, add_zero]
    · simp only [h, Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [← ih]; rfl

/-- Whenever there are strictly more equations than variables (`n < m`), pigeonhole on the
transpose incidence map over `ZMod 2` produces a right-hand side `b : Fin m → Bool` and a kernel
certificate `s : Fin m → ZMod 2` making `xorParitySystem H b` unsatisfiable while `A_Hᵀ s = 0` and
`⟨b, s⟩ = 1`. -/
theorem exists_unsat_rhs_of_lt {m n : ℕ} (hmn : n < m) (H : Fin m → Finset (Fin n)) :
    ∃ (b : Fin m → Bool) (s : Fin m → ZMod 2),
      (¬ ∃ a : Fin n → Bool, (xorParitySystem H b).Holds a) ∧
      (∀ v : Fin n, ∑ e : Fin m, (if v ∈ H e then s e else 0) = 0) ∧
      ∑ e : Fin m, (if b e then s e else 0) = 1 := by
  let AT (s : Fin m → ZMod 2) (v : Fin n) : ZMod 2 :=
    ∑ e : Fin m, if v ∈ H e then s e else 0
  have hcard_lt : Fintype.card (Fin n → ZMod 2) < Fintype.card (Fin m → ZMod 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_lt_pow_right (by decide) hmn
  obtain ⟨s₁, s₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt AT hcard_lt
  let s : Fin m → ZMod 2 := s₁ - s₂
  have hs_ne0 : s ≠ 0 := sub_ne_zero.2 hne
  have hex_e0 : ∃ e₀ : Fin m, s e₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs_ne0 (funext hall)
  obtain ⟨e₀, he₀⟩ := hex_e0
  have hse₀ : s e₀ = 1 := by
    match h : s e₀ with
    | ⟨0, _⟩ => exact absurd h he₀
    | ⟨1, _⟩ => rfl
  let b : Fin m → Bool := fun e => decide (e = e₀)
  have hAT : ∀ v : Fin n, ∑ e : Fin m, (if v ∈ H e then s e else 0) = 0 := fun v => by
    have hv : AT s₁ v = AT s₂ v := congrFun heq v
    have hsub : AT s v = AT s₁ v - AT s₂ v := by
      simp only [AT, s, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp only [sub_zero]
    rw [← show AT s v = ∑ e : Fin m, if v ∈ H e then s e else 0 from rfl, hsub, hv, sub_self]
  have hbs : ∑ e : Fin m, (if b e then s e else 0) = 1 := by
    have h1 : (∑ e : Fin m, if b e then s e else 0) = s e₀ := by
      simp only [b, decide_eq_true_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, hse₀]
  refine ⟨b, s, ?_, hAT, hbs⟩
  rintro ⟨a, ha⟩
  have h1 : ∑ e : Fin m, s e * (if b e then (1 : ZMod 2) else 0) = 1 := by
    conv_rhs => rw [← hbs]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases b e
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    · simp only [↓reduceIte, mul_one]
  have h2 : ∑ e : Fin m, s e * (if b e then (1 : ZMod 2) else 0) = 0 := by
    have hsub : ∀ e : Fin m, (if b e then (1 : ZMod 2) else 0) =
        ∑ v ∈ H e, if a v then (1 : ZMod 2) else 0 := fun e => by
      have hhe : parityOn (H e) a = b e := ha ⟨H e, b e⟩ (List.mem_ofFn.2 ⟨e, rfl⟩)
      rw [← hhe, parityOn_toZMod2]
    calc ∑ e : Fin m, s e * (if b e then (1 : ZMod 2) else 0)
        = ∑ e : Fin m, ∑ v : Fin n,
            (if v ∈ H e then s e else 0) * (if a v then (1 : ZMod 2) else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hsub e, Finset.mul_sum]
          symm
          calc ∑ v : Fin n, (if v ∈ H e then s e else 0) * (if a v then (1 : ZMod 2) else 0)
              = ∑ v : Fin n, if v ∈ H e then s e * (if a v then (1 : ZMod 2) else 0) else 0 :=
                Finset.sum_congr rfl fun v _ => by
                  by_cases hv : v ∈ H e <;> simp only [hv, ↓reduceIte, zero_mul]
            _ = ∑ v ∈ H e, s e * (if a v then (1 : ZMod 2) else 0) := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ v : Fin n, (∑ e : Fin m, if v ∈ H e then s e else 0) *
            (if a v then (1 : ZMod 2) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
      _ = 0 := by
          simp only [hAT, zero_mul, Finset.sum_const_zero]
  rw [h2] at h1
  exact zero_ne_one h1

/-! ### 4. Width lower bound and linear `±1` `SOS` & `0/1` `SOS.Psatz` degree lower bounds -/

private def xorVars {m n : ℕ} (H : Fin m → Finset (Fin n)) (S : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun v => parityOn S (fun e => decide (v ∈ H e)) = true

private lemma xorVars_empty {m n : ℕ} (H : Fin m → Finset (Fin n)) : xorVars H ∅ = ∅ := by
  ext v; simp only [xorVars, mem_filter, mem_univ, true_and, parityOn_empty, Bool.false_eq_true,
    notMem_empty]

private lemma xorVars_singleton {m n : ℕ} (H : Fin m → Finset (Fin n)) (e : Fin m) :
    xorVars H {e} = H e := by
  ext v
  simp only [xorVars, mem_filter, mem_univ, true_and, parityOn_singleton, decide_eq_true_eq]

private lemma xorVars_symmDiff {m n : ℕ} (H : Fin m → Finset (Fin n)) (S₁ S₂ : Finset (Fin m)) :
    xorVars H (S₁ ∆ S₂) = xorVars H S₁ ∆ xorVars H S₂ := by
  ext v
  simp only [xorVars, mem_symmDiff, mem_filter, mem_univ, true_and, parityOn_symmDiff]
  cases parityOn S₁ (fun e => decide (v ∈ H e)) <;>
    cases parityOn S₂ (fun e => decide (v ∈ H e)) <;> decide

private lemma uniqueBoundary_subset_xorVars {m n : ℕ} (H : Fin m → Finset (Fin n))
    (S : Finset (Fin m)) :
    uniqueBoundary H S ⊆ xorVars H S := by
  intro v hv
  have h1 : #{e ∈ S | v ∈ H e} = 1 := (mem_filter.1 hv).2
  simp only [xorVars, mem_filter, mem_univ, true_and, parityOn, decide_eq_true_eq]
  rw [h1]

/-- **Width lower bound from boundary expansion**: if `H` is an `(r, 1/2)` unique-boundary expander
with `1 ≤ r` and `4 * d ≤ r`, then width-`d` parity derivations from `xorParitySystem H b` never
reach `0 = 1`. -/
theorem not_derives_xorParitySystem_empty_true {m n r d : ℕ} {H : Fin m → Finset (Fin n)}
    (hExp : IsBoundaryExpander H r) (hr : 1 ≤ r) (hd : 4 * d ≤ r) (b : Fin m → Bool) :
    ¬ (xorParitySystem H b).Derives d ∅ true := by
  have hinv : ∀ {T : Finset (Fin n)} {c : Bool}, (xorParitySystem H b).Derives d T c →
      ∃ S : Finset (Fin m), xorVars H S = T ∧ parityOn S b = c ∧ #S ≤ 2 * d := by
    intro T c h
    induction h with
    | empty =>
      exact ⟨∅, xorVars_empty H, parityOn_empty b, by simp only [card_empty, Nat.zero_le]⟩
    | mem he hT =>
      obtain ⟨e, hEq⟩ := List.mem_ofFn.1 he
      obtain ⟨rfl, rfl⟩ := ParityEquation.mk.inj hEq
      refine ⟨{e}, xorVars_singleton H e, parityOn_singleton e b, ?_⟩
      have h1 := hExp {e} (by rw [card_singleton]) (by rw [card_singleton]; exact hr)
      have hsub := Finset.card_le_card (uniqueBoundary_subset_xorVars H {e})
      rw [xorVars_singleton] at hsub
      omega
    | symmDiff _ _ hST ih₁ ih₂ =>
      obtain ⟨S₁, rfl, rfl, h₁⟩ := ih₁
      obtain ⟨S₂, rfl, rfl, h₂⟩ := ih₂
      refine ⟨S₁ ∆ S₂, xorVars_symmDiff H S₁ S₂, parityOn_symmDiff S₁ S₂ b, ?_⟩
      have hle_r : #(S₁ ∆ S₂) ≤ r := (card_symmDiff_le S₁ S₂).trans (by omega)
      rcases Nat.eq_zero_or_pos #(S₁ ∆ S₂) with h0 | hpos
      · omega
      · have hex := hExp (S₁ ∆ S₂) hpos hle_r
        have hsub := Finset.card_le_card (uniqueBoundary_subset_xorVars H (S₁ ∆ S₂))
        rw [xorVars_symmDiff] at hsub
        omega
  intro hder
  obtain ⟨S, hvars, hpar, hcard⟩ := hinv hder
  rcases Nat.eq_zero_or_pos #S with h0 | hpos
  · rw [Finset.card_eq_zero.1 h0, parityOn_empty] at hpar
    exact Bool.false_ne_true hpar
  · have hex := hExp S hpos (by omega)
    have hsub := Finset.card_le_card (uniqueBoundary_subset_xorVars H S)
    rw [hvars, card_empty] at hsub
    omega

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
  refine SOS.Psatz.forall_mem_cnfIneqs_iff.2 ⟨?_, ?_, ?_⟩
  · intro c hc
    refine le_antisymm c.toIneq.totalDegree_toPoly_le ?_
    simp only [xorCNF, List.mem_flatMap, List.mem_finRange, true_and] at hc
    obtain ⟨e, he⟩ := hc
    obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq he
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.1 (by rw [hk e]; decide : 0 < #(H e))
    have hcoeff :
        ((Clause.exclude (H e) y).toIneq.toPoly : MvPolynomial (Fin n) R).coeff
          (Finsupp.single v₀ 1) ≠ 0 := by
      rw [Clause.toPoly_toIneq, AddMonoidAlgebra.coeff_sub_apply, coeff_one]
      have h0 : Finsupp.single v₀ 1 ≠ (0 : Fin n →₀ ℕ) := Finsupp.single_ne_zero.2 one_ne_zero
      rw [ite_eq_right h0, sub_zero, coeff_sum]
      have hmem_fin : (v₀, !y v₀) ∈ (Clause.exclude (H e) y).toFinset :=
        List.mem_toFinset.2 (Clause.mem_exclude.2 ⟨hv₀, rfl⟩)
      rw [Finset.sum_eq_single (v₀, !y v₀)]
      · cases hy : y v₀ <;> simp only [Bool.not_false, Bool.not_true, Bool.cond_true,
          Bool.cond_false, coeff_X, AddMonoidAlgebra.coeff_sub_apply, coeff_one,
          ite_eq_right h0, ↓reduceIte, zero_sub, ne_eq, one_ne_zero, neg_eq_zero,
          not_false_eq_true]
      · intro l hl hne
        have hl' := Clause.mem_exclude.1 (List.mem_toFinset.1 hl)
        have hvne : l.1 ≠ v₀ := fun hv => hne (Prod.ext hv (hl'.2.trans (by rw [hv])))
        have hsing : Finsupp.single l.1 1 ≠ Finsupp.single v₀ 1 := fun hs =>
          hvne ((Finsupp.single_left_inj one_ne_zero).1 hs)
        cases l.2 <;> simp only [Bool.cond_false, Bool.cond_true, AddMonoidAlgebra.coeff_sub_apply,
          coeff_one, coeff_X, ite_eq_right h0, ite_eq_right hsing.symm, sub_zero]
      · intro hnot; exact absurd hmem_fin hnot
    have hdeg := le_totalDegree (mem_support_iff.2 hcoeff)
    simpa only [Finsupp.sum_single_index] using hdeg
  · intro v
    exact totalDegree_X v
  · intro v
    exact totalDegree_one_sub_X v

private lemma C_mul_natCast_eq {n : ℕ} {a b : R} {k : ℕ} (h : a * (k : R) = b) :
    (C a : MvPolynomial (Fin n) R) * (k : MvPolynomial (Fin n) R) = C b := by
  rw [← map_natCast C k, ← map_mul, h]

private lemma affineSub_xorClause_eq [CharZero R] {n : ℕ} {v₁ v₂ v₃ : Fin n} (h12 : v₁ ≠ v₂)
    (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (A : Finset (Fin n)) :
    affineSub n R ((Clause.exclude {v₁, v₂, v₃} fun i => decide (i ∈ A)).toIneq.toPoly) =
      C (1 / 2 : R) * (1 + C (if v₁ ∈ A then (1 : R) else -1) * X v₁ +
        C (if v₂ ∈ A then (1 : R) else -1) * X v₂ +
        C (if v₃ ∈ A then (1 : R) else -1) * X v₃) := by
  rw [Clause.toPoly_toIneq, map_sub, map_sum, map_one]
  have hfin : (Clause.exclude ({v₁, v₂, v₃} : Finset (Fin n)) fun i => decide (i ∈ A)).toFinset =
      {(v₁, !decide (v₁ ∈ A)), (v₂, !decide (v₂ ∈ A)), (v₃, !decide (v₃ ∈ A))} := by
    ext ⟨v, pol⟩
    simp only [List.mem_toFinset, Clause.mem_exclude, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl | rfl, hpol⟩
      · exact Or.inl ⟨rfl, hpol⟩
      · exact Or.inr (Or.inl ⟨rfl, hpol⟩)
      · exact Or.inr (Or.inr ⟨rfl, hpol⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp only [true_or, or_true, and_self]
  have hnot1 : (v₁, !decide (v₁ ∈ A)) ∉
      ({(v₂, !decide (v₂ ∈ A)), (v₃, !decide (v₃ ∈ A))} : Finset _) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => h12 h.1, fun h => h13 h.1⟩
  have hnot2 : (v₂, !decide (v₂ ∈ A)) ∉ ({(v₃, !decide (v₃ ∈ A))} : Finset _) := by
    simp only [mem_singleton, Prod.mk.injEq]
    exact fun h => h23 h.1
  rw [hfin, sum_insert hnot1, sum_insert hnot2, sum_singleton]
  have h2 : (C (1 / 2 : R) : MvPolynomial (Fin n) R) + C (1 / 2 : R) = 1 := by
    rw [← map_add]
    norm_num
  have hlit (v : Fin n) :
      affineSub n R (bif !decide (v ∈ A) then X v else 1 - X v) =
        C (1 / 2 : R) * (1 + C (if v ∈ A then (1 : R) else -1) * X v) := by
    by_cases hv : v ∈ A
    · simp only [hv, decide_true, Bool.not_true, Bool.cond_false, ↓reduceIte, map_sub, map_one,
        affineSub_X, one_mul]
      linear_combination (1 : MvPolynomial (Fin n) R) * h2.symm
    · simp only [hv, decide_false, Bool.not_false, Bool.cond_true, ↓reduceIte, affineSub_X,
        map_neg, map_one, neg_mul, one_mul]
      ring
  rw [hlit v₁, hlit v₂, hlit v₃]
  linear_combination (1 : MvPolynomial (Fin n) R) * h2

private lemma signed_prod_sub_one_eq_parityPoly {n : ℕ} {v₁ v₂ v₃ : Fin n} (h12 : v₁ ≠ v₂)
    (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (A : Finset (Fin n)) (c : Bool)
    (hA_par : parityOn {v₁, v₂, v₃} (fun i => decide (i ∈ A)) ≠ c) :
    (C (if v₁ ∈ A then (1 : R) else -1) * X v₁) * (C (if v₂ ∈ A then (1 : R) else -1) * X v₂) *
        (C (if v₃ ∈ A then (1 : R) else -1) * X v₃) - 1 =
      C ((-1 : R) ^ c.toNat) * ParitySystem.parityPoly R {v₁, v₂, v₃} c := by
  let σ (v : Fin n) : R := if v ∈ A then 1 else -1
  have hσ_prod : σ v₁ * σ v₂ * σ v₃ = (-1 : R) ^ c.toNat := by
    have hp1 : parityOn ({v₁, v₂, v₃} : Finset (Fin n)) (fun i => decide (i ∈ A)) =
        (decide (v₁ ∈ A) ^^ decide (v₂ ∈ A) ^^ decide (v₃ ∈ A)) := by
      rw [parityOn_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12, h13⟩),
        parityOn_insert (by simp only [mem_singleton]; exact h23), parityOn_singleton,
        Bool.xor_assoc]
    rw [hp1] at hA_par
    dsimp only [σ]
    by_cases h1 : v₁ ∈ A <;> by_cases h2 : v₂ ∈ A <;> by_cases h3 : v₃ ∈ A <;> cases c <;>
      simp only [h1, h2, h3, decide_true, decide_false, ↓reduceIte, Bool.toNat_true,
        Bool.toNat_false, pow_zero, pow_one] at hA_par ⊢ <;>
      first | (norm_num; done) | exact False.elim (hA_par (by decide))
  have hpar : ParitySystem.parityPoly R ({v₁, v₂, v₃} : Finset (Fin n)) c =
      X v₁ * X v₂ * X v₃ - C ((-1 : R) ^ c.toNat) := by
    rw [ParitySystem.parityPoly,
      prod_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12, h13⟩),
      prod_insert (by simp only [mem_singleton]; exact h23), prod_singleton, mul_assoc]
  rw [hpar]
  have hsq1 : ((-1 : R) ^ c.toNat) ^ 2 = 1 := by cases c <;> norm_num
  have hprod' : C (σ v₁) * C (σ v₂) * C (σ v₃) =
      (C ((-1 : R) ^ c.toNat) : MvPolynomial (Fin n) R) := by
    rw [← map_mul, ← map_mul, hσ_prod]
  have hsqC : (C ((-1 : R) ^ c.toNat) : MvPolynomial (Fin n) R) * C ((-1 : R) ^ c.toNat) = 1 := by
    rw [← map_mul, ← sq, hsq1, map_one]
  calc C (σ v₁) * X v₁ * (C (σ v₂) * X v₂) * (C (σ v₃) * X v₃) - 1
      = (C (σ v₁) * C (σ v₂) * C (σ v₃)) * (X v₁ * X v₂ * X v₃) - 1 := by ring
    _ = C ((-1 : R) ^ c.toNat) * (X v₁ * X v₂ * X v₃) -
          C ((-1 : R) ^ c.toNat) * C ((-1 : R) ^ c.toNat) := by rw [hprod', hsqC]
    _ = C ((-1 : R) ^ c.toNat) * (X v₁ * X v₂ * X v₃ - C ((-1 : R) ^ c.toNat)) := by ring

variable [LinearOrder R] [IsStrictOrderedRing R]

private lemma exists_sq_mod_ideal_box {m n : ℕ} {H : Fin m → Finset (Fin n)} (b : Fin m → Bool)
    (v : Fin n) (σ : R) (hσ : σ ^ 2 = 1) :
    ∃ (c : R) (u : MvPolynomial (Fin n) R)
      (errs : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R)),
      0 ≤ c ∧ u.totalDegree ≤ 1 ∧
      (∀ p ∈ errs, p.2 ∈ (xorParitySystem H b).toPolys R ∧ (p.1 * p.2).totalDegree ≤ 4) ∧
      C (1 / 2 : R) * (1 + C σ * X v) = C c * u ^ 2 + (errs.map fun p => p.1 * p.2).sum := by
  refine ⟨1, C (1 / 2 : R) * (1 + C σ * X v), [(C (-1 / 4 : R), X v ^ 2 - 1)], by norm_num,
    by total_degree, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨ParitySystem.X_sq_sub_one_mem_toPolys (xorParitySystem H b) v, ?_⟩
    dsimp only
    total_degree
  · simp only [List.map_singleton, List.sum_singleton, map_one, one_mul]
    have h14 : (C (1 / 2 : R) : MvPolynomial (Fin n) R) ^ 2 = C (1 / 4 : R) := by
      rw [← map_pow]
      norm_num
    have h24 : (C (1 / 4 : R) : MvPolynomial (Fin n) R) * 2 = C (1 / 2 : R) :=
      C_mul_natCast_eq (k := 2) (by norm_num)
    have hσC : (C σ : MvPolynomial (Fin n) R) ^ 2 = 1 := by rw [← map_pow, hσ, map_one]
    rw [neg_div, map_neg, mul_pow, h14]
    linear_combination (1 + C σ * X v) * h24.symm - C (1 / 4 : R) * X v ^ 2 * hσC

private lemma exists_sq_mod_ideal_xorClause {m n : ℕ} {H : Fin m → Finset (Fin n)}
    (hk : ∀ e, #(H e) = 3) (b : Fin m → Bool) {e : Fin m} {A : Finset (Fin n)}
    (hA_par : parityOn (H e) (fun i => decide (i ∈ A)) ≠ b e) :
    ∃ (c : R) (u : MvPolynomial (Fin n) R)
      (errs : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R)),
      0 ≤ c ∧ u.totalDegree ≤ 1 ∧
      (∀ p ∈ errs, p.2 ∈ (xorParitySystem H b).toPolys R ∧ (p.1 * p.2).totalDegree ≤ 4) ∧
      affineSub n R ((Clause.exclude (H e) fun i => decide (i ∈ A)).toIneq.toPoly) =
        C c * u ^ 2 + (errs.map fun p => p.1 * p.2).sum := by
  let P := xorParitySystem H b
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hHe⟩ := Finset.card_eq_three.1 (hk e)
  let σ (v : Fin n) : R := if v ∈ A then 1 else -1
  let Z (v : Fin n) : MvPolynomial (Fin n) R := C (σ v) * X v
  have hZ_sq (v : Fin n) : Z v ^ 2 - 1 = X v ^ 2 - 1 := by
    have hσ : σ v ^ 2 = 1 := by
      dsimp only [σ]
      split_ifs <;> norm_num
    dsimp only [Z]
    rw [mul_pow, ← map_pow, hσ, map_one, one_mul]
  let pPar := ParitySystem.parityPoly R (H e) (b e)
  have hZ_par : Z v₁ * Z v₂ * Z v₃ - 1 = C ((-1 : R) ^ (b e).toNat) * pPar := by
    simpa only [pPar, hHe] using signed_prod_sub_one_eq_parityPoly h12 h13 h23 A (b e)
      (hHe ▸ hA_par)
  let errs : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R) := [
    (C (-1 / 8 : R) + C (1 / 4 : R) * (Z v₂ * Z v₃), X v₁ ^ 2 - 1),
    (C (-1 / 8 : R) + C (1 / 4 : R) * (Z v₁ * Z v₃), X v₂ ^ 2 - 1),
    (C (-1 / 8 : R) + C (1 / 4 : R) * (Z v₁ * Z v₂), X v₃ ^ 2 - 1),
    (C (-1 / 4 : R) * C ((-1 : R) ^ (b e).toNat) * (Z v₁ + Z v₂ + Z v₃), pPar)
  ]
  have hZ_err (a b c : Fin n) :
      ((C (-1 / 8 : R) + C (1 / 4 : R) * (Z a * Z b)) * (X c ^ 2 - 1)).totalDegree ≤ 4 := by
    total_degree
  refine ⟨(1 / 8 : R), 1 + Z v₁ + Z v₂ + Z v₃, errs, by norm_num, by total_degree, ?_, ?_⟩
  · intro p hp
    simp only [errs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨ParitySystem.X_sq_sub_one_mem_toPolys P v₁, hZ_err v₂ v₃ v₁⟩
    · exact ⟨ParitySystem.X_sq_sub_one_mem_toPolys P v₂, hZ_err v₁ v₃ v₂⟩
    · exact ⟨ParitySystem.X_sq_sub_one_mem_toPolys P v₃, hZ_err v₁ v₂ v₃⟩
    · refine ⟨ParitySystem.parityPoly_mem_toPolys (List.mem_ofFn.2 ⟨e, rfl⟩), ?_⟩
      total_degree [ParitySystem.totalDegree_parityPoly_le, hk e]
  · rw [hHe, affineSub_xorClause_eq h12 h13 h23 A]
    simp only [errs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h18 : (C (1 / 8 : R) : MvPolynomial (Fin n) R) * 4 = C (1 / 2 : R) :=
      C_mul_natCast_eq (k := 4) (by norm_num)
    have h28 : (C (1 / 8 : R) : MvPolynomial (Fin n) R) * 2 = C (1 / 4 : R) :=
      C_mul_natCast_eq (k := 2) (by norm_num)
    rw [neg_div, map_neg, neg_div, map_neg, ← hZ_sq v₁, ← hZ_sq v₂, ← hZ_sq v₃]
    have hpar_rew : -C (1 / 4 : R) * C ((-1 : R) ^ (b e).toNat) * (Z v₁ + Z v₂ + Z v₃) * pPar =
        -C (1 / 4 : R) * (Z v₁ + Z v₂ + Z v₃) * (Z v₁ * Z v₂ * Z v₃ - 1) := by
      rw [hZ_par]
      ring
    rw [hpar_rew]
    linear_combination (1 + Z v₁ + Z v₂ + Z v₃) * h18.symm +
      (Z v₁ * Z v₂ + Z v₁ * Z v₃ + Z v₂ * Z v₃ - Z v₁ - Z v₂ - Z v₃) * h28.symm

/-- Every inequality `f ∈ cnfIneqs (xorCNF H b)` transforms under `X v ↦ (1 - X v) / 2` into a
nonnegative multiple of a degree-`≤ 1` square plus a sum of degree-`≤ 4` multiples of equations in
`(xorParitySystem H b).toPolys R`. -/
private lemma exists_sq_mod_ideal_of_mem_cnfIneqs {m n : ℕ} {H : Fin m → Finset (Fin n)}
    (hk : ∀ e, #(H e) = 3) (b : Fin m → Bool) :
    ∀ f ∈ (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin n) R)),
    ∃ (c : R) (u : MvPolynomial (Fin n) R)
      (errs : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R)),
      0 ≤ c ∧ u.totalDegree ≤ 1 ∧
      (∀ p ∈ errs, p.2 ∈ (xorParitySystem H b).toPolys R ∧ (p.1 * p.2).totalDegree ≤ 4) ∧
      affineSub n R f = C c * u ^ 2 + (errs.map fun p => p.1 * p.2).sum := by
  refine SOS.Psatz.forall_mem_cnfIneqs_iff.2 ⟨?_, ?_, ?_⟩
  · intro cl hcl
    simp only [xorCNF, List.mem_flatMap, List.mem_finRange, true_and] at hcl
    obtain ⟨e, he⟩ := hcl
    rw [CNF.parityOnEq, List.mem_map] at he
    obtain ⟨A, hA_mem, rfl⟩ := he
    exact exists_sq_mod_ideal_xorClause hk b (mem_filter.1 (mem_toList.1 hA_mem)).2
  · intro v
    rw [affineSub_X, show (1 - X v : MvPolynomial (Fin n) R) = 1 + C (-1 : R) * X v by
      rw [map_neg, map_one]
      ring]
    exact exists_sq_mod_ideal_box b v (-1) (by norm_num)
  · intro v
    have h12 : (C (1 / 2 : R) : MvPolynomial (Fin n) R) * 2 = 1 :=
      (C_mul_natCast_eq (k := 2) (b := (1 : R)) (by norm_num)).trans C_1
    rw [map_sub, map_one, affineSub_X,
      show (1 - C (1 / 2 : R) * (1 - X v) : MvPolynomial (Fin n) R) =
        C (1 / 2 : R) * (1 + C (1 : R) * X v) by
        rw [map_one, one_mul]
        linear_combination h12.symm]
    exact exists_sq_mod_ideal_box b v 1 (by norm_num)

private theorem psatzPseudoExpectationOfSOS_map_mul_eq_zero {m n d : ℕ}
    {H : Fin m → Finset (Fin n)} (b : Fin m → Bool)
    (E : SOS.PseudoExpectation ((xorParitySystem H b).toPolys R) (2 * d + 2))
    {g q : MvPolynomial (Fin n) R} (hg : g ∈ SOS.Psatz.booleanAxioms (Fin n) R)
    (hq : (q * g).totalDegree ≤ d) :
    (E.toLinearMap.comp (affineSub n R).toLinearMap) (q * g) = 0 := by
  obtain ⟨v, rfl⟩ := SOS.Psatz.mem_booleanAxioms.1 hg
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  have hbool : affineSub n R (X v ^ 2 - X v) = C (1 / 4 : R) * (X v ^ 2 - 1) := by
    rw [map_sub, map_pow, affineSub_X]
    have h14 : (C (1 / 2 : R) : MvPolynomial (Fin n) R) ^ 2 = C (1 / 4 : R) := by
      rw [← map_pow]
      norm_num
    have h24 : (C (1 / 4 : R) : MvPolynomial (Fin n) R) * 2 = C (1 / 2 : R) := by
      rw [show (2 : MvPolynomial (Fin n) R) = C 2 from rfl, ← map_mul]
      norm_num
    rw [mul_pow, h14]
    linear_combination (-(1 - X v)) * h24.symm
  have hmul : affineSub n R (q * (X v ^ 2 - X v)) =
      (C (1 / 4 : R) * affineSub n R q) * (X v ^ 2 - 1) := by
    rw [map_mul, hbool]
    ring
  rw [hmul]
  refine E.map_mul_eq_zero (X v ^ 2 - 1)
    (ParitySystem.X_sq_sub_one_mem_toPolys (xorParitySystem H b) v) _ ?_
  rw [← hmul]
  exact (totalDegree_affineSub_le _).trans (hq.trans (by omega))

omit [IsStrictOrderedRing R] in
private theorem psatzPseudoExpectationOfSOS_err_sum_eq_zero {m n d : ℕ}
    {H : Fin m → Finset (Fin n)} (hk : ∀ e, #(H e) = 3) (b : Fin m → Bool)
    (E : SOS.PseudoExpectation ((xorParitySystem H b).toPolys R) (2 * d + 2))
    {T : Finset (MvPolynomial (Fin n) R)} {t : MvPolynomial (Fin n) R}
    {errs : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R)}
    (hT_in : (T : Set (MvPolynomial (Fin n) R)) ⊆ SOS.Psatz.cnfIneqs (xorCNF H b))
    (herrs : ∀ p ∈ errs, p.2 ∈ (xorParitySystem H b).toPolys R ∧ (p.1 * p.2).totalDegree ≤ 4)
    (ht : 2 * t.totalDegree + 2 * (#T + 1) ≤ 2 * d) :
    E.toLinearMap (t ^ 2 * ((errs.map fun p => p.1 * p.2).sum *
      ∏ g ∈ T, affineSub n R g)) = 0 := by
  have hprod_deg : (∏ g ∈ T, affineSub n R g).totalDegree ≤ #T := by
    have h1 : ∀ g ∈ T, (affineSub n R g).totalDegree ≤ 1 := fun g hg =>
      (totalDegree_affineSub_le g).trans
        (totalDegree_eq_one_of_mem_cnfIneqs hk b g (hT_in hg)).le
    total_degree
  have hrew_aux : ∀ (L : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R))
      (a b : MvPolynomial (Fin n) R),
      a * ((L.map fun p => p.1 * p.2).sum * b) =
        (L.map fun p => (a * b * p.1) * p.2).sum := by
    intro L a b
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, zero_mul, mul_zero]
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, mul_add, ih]
      ring
  rw [hrew_aux errs (t ^ 2) (∏ g ∈ T, affineSub n R g), map_list_sum, List.map_map]
  refine List.sum_eq_zero (List.forall_mem_map.2 fun p hp => ?_)
  dsimp only [Function.comp_def]
  obtain ⟨hp_mem, hp_deg⟩ := herrs p hp
  refine E.map_mul_eq_zero p.2 hp_mem _ ?_
  have hassoc : t ^ 2 * (∏ g ∈ T, affineSub n R g) * p.1 * p.2 =
      t ^ 2 * (∏ g ∈ T, affineSub n R g) * (p.1 * p.2) := by ring
  rw [hassoc]
  have hd_all : (t ^ 2 * (∏ g ∈ T, affineSub n R g) * (p.1 * p.2)).totalDegree ≤
      2 * t.totalDegree + #T + 4 := by total_degree
  omega

private theorem psatzPseudoExpectationOfSOS_map_sq_mul_prod_nonneg {m n d : ℕ}
    {H : Fin m → Finset (Fin n)} (hk : ∀ e, #(H e) = 3) (b : Fin m → Bool)
    (E : SOS.PseudoExpectation ((xorParitySystem H b).toPolys R) (2 * d + 2))
    (S : Finset (MvPolynomial (Fin n) R)) (s : MvPolynomial (Fin n) R)
    (hS : (S : Set (MvPolynomial (Fin n) R)) ⊆ SOS.Psatz.cnfIneqs (xorCNF H b))
    (hdeg : 2 * s.totalDegree + ∑ f ∈ S, f.totalDegree ≤ d) :
    0 ≤ (E.toLinearMap.comp (affineSub n R).toLinearMap) (s ^ 2 * ∏ f ∈ S, f) := by
  classical
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_pow, map_prod]
  have hcardS : ∑ f ∈ S, f.totalDegree = #S := by
    calc ∑ f ∈ S, f.totalDegree = ∑ _ ∈ S, 1 :=
          Finset.sum_congr rfl fun f hf => totalDegree_eq_one_of_mem_cnfIneqs hk b f (hS hf)
      _ = #S := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcardS] at hdeg
  have hprod_nonneg : ∀ (T : Finset (MvPolynomial (Fin n) R)) (t : MvPolynomial (Fin n) R),
      (T : Set (MvPolynomial (Fin n) R)) ⊆ SOS.Psatz.cnfIneqs (xorCNF H b) →
      2 * t.totalDegree + 2 * #T ≤ 2 * d →
      0 ≤ E.toLinearMap (t ^ 2 * ∏ f ∈ T, affineSub n R f) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro t _ ht
      rw [prod_empty, mul_one]
      refine E.map_sq_nonneg t ?_
      simp only [card_empty, mul_zero, add_zero] at ht
      omega
    | insert f T hfT ih =>
      intro t hTsub ht
      have hf_in : f ∈ (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin n) R)) :=
        hTsub (mem_insert_self f T)
      have hT_in : (T : Set (MvPolynomial (Fin n) R)) ⊆ SOS.Psatz.cnfIneqs (xorCNF H b) :=
        fun g hg => hTsub (mem_insert_of_mem hg)
      obtain ⟨c, u, errs, hc0, hu_deg, herrs, hf_eq⟩ :=
        exists_sq_mod_ideal_of_mem_cnfIneqs (R := R) hk b f hf_in
      rw [prod_insert hfT, hf_eq, add_mul, mul_add]
      have hleft : t ^ 2 * (C c * u ^ 2 * ∏ g ∈ T, affineSub n R g) =
          C c * ((t * u) ^ 2 * ∏ g ∈ T, affineSub n R g) := by ring
      rw [map_add, hleft, C_mul', map_smul, smul_eq_mul]
      rw [card_insert_of_notMem hfT] at ht
      have h1 : 0 ≤ c * E.toLinearMap ((t * u) ^ 2 * ∏ g ∈ T, affineSub n R g) := by
        refine mul_nonneg hc0 (ih (t * u) hT_in ?_)
        have htu : (t * u).totalDegree ≤ t.totalDegree + 1 := by total_degree
        omega
      have h2 := psatzPseudoExpectationOfSOS_err_sum_eq_zero hk b E hT_in herrs ht
      linarith
  exact hprod_nonneg S (affineSub n R s) hS (by
    have := totalDegree_affineSub_le s
    omega)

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
  have hs_eq_one (e : Fin m) : s e = if e ∈ S₁ then 1 else 0 := by
    simp only [S₁, mem_filter, mem_univ, true_and]
    by_cases h1 : s e = 1
    · rw [ite_eq_left h1, h1]
    · rw [ite_eq_right h1]
      have hz2 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
      exact hz2 (s e) h1
  let idxSet : Finset (Σ _ : Fin m, Finset (Fin n)) := S₁.sigma fun e =>
    {A ∈ (H e).powerset | parityOn (H e) (fun i => decide (i ∈ A)) ≠ b e}
  let polyOf (p : Σ _ : Fin m, Finset (Fin n)) : MvPolynomial (Fin n) R :=
    (Clause.exclude (H p.1) fun i => decide (i ∈ p.2)).toBoolPoly R
  have hmem (p : Σ _ : Fin m, Finset (Fin n)) (hp : p ∈ idxSet) :
      polyOf p ∈ (xorCNF H b).toBoolPolys R := by
    refine List.mem_map.2 ⟨Clause.exclude (H p.1) fun i => decide (i ∈ p.2), ?_, rfl⟩
    simp only [xorCNF, List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨p.1, List.mem_map.2 ⟨p.2, ?_, rfl⟩⟩
    exact mem_toList.2 (mem_sigma.1 hp).2
  have hdeg (p : Σ _ : Fin m, Finset (Fin n)) (_ : p ∈ idxSet) :
      (polyOf p).totalDegree ≤ 3 := by
    exact (Clause.totalDegree_toBoolPoly_le _).trans
      ((Clause.length_exclude _ _).trans_le (hk p.1).le)
  have hsum_eq_one : ∑ p ∈ idxSet, polyOf p = (1 : MvPolynomial (Fin n) R) := by
    have hcount_cast (P : Fin m → Prop) [DecidablePred P] (z : ZMod 2)
        (hz_sum : ∑ e : Fin m, (if P e then s e else 0) = z) :
        (#{e ∈ S₁ | P e} : MvPolynomial (Fin n) R) = (z.val : MvPolynomial (Fin n) R) := by
      have hz : (#{e ∈ S₁ | P e} : ZMod 2) = z := by
        rw [← hz_sum]
        calc (#{e ∈ S₁ | P e} : ZMod 2)
            = ∑ e ∈ S₁, if P e then (1 : ZMod 2) else 0 := by rw [Finset.sum_boole]
          _ = ∑ e : Fin m, if e ∈ S₁ then (if P e then (1 : ZMod 2) else 0) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ e : Fin m, if P e then s e else 0 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [hs_eq_one e]
              by_cases he : e ∈ S₁ <;> by_cases hP : P e <;> simp only [he, hP, ↓reduceIte]
      have hmod : #{e ∈ S₁ | P e} % 2 = z.val := by
        simpa only [ZMod.val_natCast] using congrArg ZMod.val hz
      rw [CharP.cast_eq_mod (R := MvPolynomial (Fin n) R) (p := 2), hmod]
    have hcharge : ∑ e ∈ S₁, (if b e then (1 : MvPolynomial (Fin n) R) else 0) = 1 := by
      rw [Finset.sum_boole, hcount_cast (fun e => b e = true) 1 hbs, ZMod.val_one, Nat.cast_one]
    have hvars : ∑ e ∈ S₁, ∑ v ∈ H e, (X v : MvPolynomial (Fin n) R) = 0 := by
      have hswap : ∑ e ∈ S₁, ∑ v ∈ H e, (X v : MvPolynomial (Fin n) R) =
          ∑ v : Fin n, (#{e ∈ S₁ | v ∈ H e} : MvPolynomial (Fin n) R) * X v := by
        calc ∑ e ∈ S₁, ∑ v ∈ H e, (X v : MvPolynomial (Fin n) R)
            = ∑ e ∈ S₁, ∑ v : Fin n, if v ∈ H e then (X v : MvPolynomial (Fin n) R) else 0 :=
              Finset.sum_congr rfl fun e _ => by rw [Finset.sum_ite_mem, univ_inter]
          _ = ∑ v : Fin n, ∑ e ∈ S₁, if v ∈ H e then (X v : MvPolynomial (Fin n) R) else 0 :=
              Finset.sum_comm
          _ = ∑ v : Fin n, (#{e ∈ S₁ | v ∈ H e} : MvPolynomial (Fin n) R) * X v := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [hcount_cast (fun e => v ∈ H e) 0 (hAT v), ZMod.val_zero, Nat.cast_zero, zero_mul]
    rw [Finset.sum_sigma,
      Finset.sum_congr rfl fun e _ => CNF.sum_toBoolPoly_exclude_parityOn_ne (R := R) (H e) (b e),
      Finset.sum_add_distrib, hcharge, hvars, add_zero]
  obtain ⟨P₀, hP₀_proof, hP₀_sz, hP₀_deg⟩ :=
    NS.exists_isProof_of_unit_sum (F := (xorCNF H b).toBoolPolys R) idxSet polyOf hmem hdeg
  rw [hsum_eq_one] at hP₀_proof
  have hsz_le : NS.size ((xorCNF H b).toBoolPolys R) P₀ ≤ 32 * m := by
    refine hP₀_sz.trans ?_
    calc ∑ i : Fin ((xorCNF H b).toBoolPolys R).length,
            (((xorCNF H b).toBoolPolys R).get i).support.card
        ≤ ∑ _ : Fin ((xorCNF H b).toBoolPolys R).length, 8 := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨c, hc, hci⟩ := List.mem_map.1 (List.get_mem _ i)
          rw [← hci]
          exact (Clause.card_support_toBoolPoly_le c).trans
            (by rw [length_of_mem_xorCNF hk b hc]; decide)
      _ = ((xorCNF H b).toBoolPolys R).length * 8 := by
          simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ = 32 * m := by
          rw [CNF.toBoolPolys, List.length_map, length_xorCNF_eq_four_mul hk b]; ring
  obtain ⟨P, hP_proof, hP_sz, hP_deg⟩ :=
    NS.exists_isProof_append_right (G := boolAxioms (Fin n) R) hP₀_proof
  exact ⟨P, hP_proof, hP_sz.symm ▸ hsz_le, hP_deg.symm ▸ hP₀_deg⟩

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
  refine ⟨H, b, hk, length_xorCNF_eq_four_mul hk b,
    fun c hc => length_of_mem_xorCNF hk b hc, ?_, hunsat, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    exact hunsat ⟨a, (eval_xorCNF_eq_true_iff H b a).1 ha⟩
  · intro R _ _
    obtain ⟨Q, hQ, hsz, hdeg⟩ := exists_ns_refutation_xorCNF_of_charP_two (R := R) hk hAT hbs
    exact ⟨Q, hQ, hdeg, hsz⟩
  · intro R _ _ _
    obtain ⟨Q, hQ, hsz, hdeg⟩ := exists_ns_refutation_xorCNF_of_charP_two (R := R) hk hAT hbs
    obtain ⟨ls, hls, h1, hls_sz, hls_deg⟩ := PC.exists_refutation_of_ns hQ hsz hdeg
    exact ⟨ls, hls, h1, hls_deg, hls_sz⟩
  · intro R _ _ _
    have hr1 : 1 ≤ n / 2 ^ 44 := by omega
    have hd1 : 4 * (n / 2 ^ 46) ≤ n / 2 ^ 44 := by omega
    exact not_sos_refutableInDegree_xorParitySystem hExp hr1 hd1 b
  · intro R _ _ _
    have hd2 : 4 * (2 * (n / 2 ^ 48) + 2) ≤ n / 2 ^ 44 := by omega
    exact not_psatz_refutableInDegree_xorCNF hk hExp hd2 b

end Cslib.Logic.PL
