/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.Hastad.Reduction.Definition
public import CslibFrontier.Computability.PCP.Approximation.Hastad
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Håstad's folded Long Code reduction from Label Cover to MAX-E3LIN-2

This module constructs the explicit polynomial-time reduction turning a Label Cover instance
`g : Graph (β → γ)` into an unweighted system of three-variable parity equations over distinct
variables (`CSP Bool ℕ` under `Cslib.Logic.PL.CSP.paritySem`), realizing Håstad's noisy 3-bit
linear test at rational noise rate `δ = 1 / m` (`2 ≤ m`) [Håstad, Section 5, proof of Theorem 5.4,
author PDF pp. 27–28 / JACM pp. 821–822][Hastad2001].

1. **Folding (`foldArg`, `decodeRight`)**: fixing a coordinate `y₀ : γ`, each right query `f` is
   folded to its canonical representative `foldArg y₀ f` with bit `false` at `y₀`, while the bit
   `f y₀` is absorbed into the equation's right-hand side. Every Boolean assignment `σ : ℕ → Bool`
   therefore decodes to folded (odd) right tables `decodeRight T σ` (`isOdd_decodeRight`) and
   left tables `decodeLeft T σ`, and every pair of folded right tables and arbitrary left tables
   arises from some assignment.
2. **Unweighted rational noise (`noiseMask`)**: sampling `r : β → Fin m` uniformly and setting
   `noiseMask r x := decide ((r x : ℕ) = 0)` realizes `bernoulliAverage (1 / m)` as a uniform
   finite average, eliminating equation weights concretely by unweighted enumeration.
3. **Distinct variables (`scopes_reduce`)**: right variables are even (`rightVar`) and left
   variables are odd (`leftVar`), so a collision occurs only when the two left queries coincide,
   i.e., `f ∘ π = noiseMask r`. Dropping these degenerate triples leaves strictly three distinct
   variables in every equation (`c.scope.length = 3 ∧ c.scope.Nodup`), discarding at most a
   fraction `w = (1 - 1 / m) ^ |β|` of the equations per edge. For nonempty `β` and `2 ≤ m`,
   `w < 1`, so the reduction is always nonempty (`length_reduce_pos`).
4. **Value transfer**: on graphs with at least one edge, completeness loses at most `w`
   (`exists_countSat_reduce_ge`) and soundness inflates by at most `1 / (1 - w)`
   (`countSat_reduce_div_length_le`) relative to `graphLinearProb g (1 / m)`. Edgeless graphs map
   to a single trivially satisfiable distinct-variable equation `trivialEq`.
5. **Polynomial-time computability (`isPolyTime_reduce`)**: for fixed finite label sets `β, γ`
   and fixed noise denominator `m`, the projection-to-template table depends only on the finite
   projection `π : β → γ` (certified by `ComputableInPolyTime.of_finite`), and combining each
   template with the unary edge endpoints and converting to binary `encNat` runs in native
   multi-tape polynomial time.

## Submodules

* `CslibFrontier.Computability.PCP.Approximation.Hastad.Reduction.Definition` (re-exported via
  `public import`): `Tables`, `Tables.Valid`, `foldArg`, `noiseMask`, `rightVar`, `leftVar`,
  `tripleConstraint`, `edgeEquations`, `trivialEq`, `reduce`, `scopes_reduce`, `decodeRight`,
  `decodeLeft`, `encodeTables`, and table-decoding round-trips.

## Main definitions

* `Cslib.PCP.Hastad.Reduction.Tables`, `Cslib.PCP.Hastad.Reduction.Tables.Valid`: explicit
  folding pivot, variable indexers, and complete duplicate-free query/noise enumerations.
* `Cslib.PCP.Hastad.Reduction.foldArg`, `Cslib.PCP.Hastad.Reduction.noiseMask`: folding
  representative and `1 / m`-rate noise mask.
* `Cslib.PCP.Hastad.Reduction.rightVar`, `Cslib.PCP.Hastad.Reduction.leftVar`: disjoint variable
  numbering for right and left Long Code tables.
* `Cslib.PCP.Hastad.Reduction.edgeEquations`, `Cslib.PCP.Hastad.Reduction.reduce`: the reduction
  from Label Cover to distinct three-variable parity equations.
* `Cslib.PCP.Hastad.Reduction.decodeRight`, `Cslib.PCP.Hastad.Reduction.decodeLeft`: decoding an
  assignment into folded right tables and left tables.

## Main results

* `Cslib.PCP.Hastad.Reduction.scopes_reduce`: every emitted equation has three distinct variables.
* `Cslib.PCP.Hastad.Reduction.length_reduce_pos`: the output system is nonempty.
* `Cslib.PCP.Hastad.Reduction.exists_countSat_reduce_ge`: completeness transfer with loss at most
  `(1 - 1 / m) ^ |β|`.
* `Cslib.PCP.Hastad.Reduction.countSat_reduce_div_length_le`: soundness transfer with factor at
  most `1 / (1 - (1 - 1 / m) ^ |β|)`.
* `Cslib.PCP.Hastad.Reduction.isPolyTime_reduce`: native polynomial-time certificate under
  `Graph.encoding (encPi encG)` and `encCSP encBool encNat`.

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Section 5, proof of
  Theorem 5.4 (author PDF pp. 27–28 / JACM pp. 821–822).
-/

public section

namespace Cslib.PCP.Hastad.Reduction

open Finset Cslib.BitString Cslib.Logic.PL Cslib.PCP.Encoded Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-- Evaluating an emitted constraint against `σ` is identical to Håstad's 3-bit linear test on
the decoded tables `(decodeRight T σ, decodeLeft T σ)`. -/
private theorem eval_emitted_eq {β γ : Type} {m : ℕ}
    (T : Tables β γ m) (σ : ℕ → Bool) (d : Edge (β → γ)) (f : γ → Bool)
    (r : β → Fin m) (g' : β → Bool) :
    Constraint.eval CSP.paritySem σ (tripleConstraint T d f r g') =
      decide ((decodeRight T σ d.dst f ^^ decodeLeft T σ d.src g' ^^
        decodeLeft T σ d.src ((f ∘ d.constraint) + g' + noiseMask r)) = false) := by
  simp only [tripleConstraint, Constraint.eval, List.map_cons, List.map_nil, CSP.paritySem_three,
    decodeRight, decodeLeft, foldTable, foldArg]
  cases f T.pivot <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    cases σ (rightVar d.dst _) <;> cases σ (leftVar d.src (T.leftIdx g')) <;>
    cases σ (leftVar d.src (T.leftIdx ((f ∘ d.constraint) + g' + noiseMask r))) <;> rfl

/-! ### Unweighted counting of rational-rate Bernoulli noise and degenerate drops -/

section Counting

variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Uniform expectation over `r : β → Fin m` of `F (noiseMask r)` equals
`bernoulliAverage (1 / m) F`. -/
private theorem expect_noiseMask_eq_bernoulliAverage {m : ℕ} (hm : 0 < m)
    (F : (β → Bool) → ℝ) :
    (𝔼 r : β → Fin m, F (noiseMask r)) = bernoulliAverage (1 / (m : ℝ)) F := by
  rw [← Nat.cast_one (R := ℝ), ← expect_fin_lt_eq_bernoulliAverage hm hm F]
  exact expect_congr rfl fun r _ => congrArg F (funext fun x => by simp [noiseMask])

/-- For `2 ≤ m`, every single mask has Bernoulli weight at most `(1 - 1 / m) ^ |β|`. -/
private theorem bernoulliWeight_inv_le {β : Type} [Fintype β] {m : ℕ} (hm : 2 ≤ m)
    (P : β → Bool) :
    bernoulliWeight (1 / (m : ℝ)) P ≤ (1 - 1 / (m : ℝ)) ^ Fintype.card β := by
  have hinv : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  exact (prod_le_prod₀ (g := fun _ => 1 - 1 / (m : ℝ))
    (fun _ _ => by split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / m by positivity])
    fun _ _ => by split_ifs <;> linarith).trans_eq (by simp)

/-- Total number of unfiltered `(f, r, g)` triples per edge. -/
private def triplesPerEdge (β γ : Type) [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (m : ℕ) : ℕ :=
  Fintype.card (γ → Bool) * Fintype.card (β → Fin m) * Fintype.card (β → Bool)

private theorem triplesPerEdge_pos {m : ℕ} (hm : 0 < m) : 0 < triplesPerEdge β γ m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) Fintype.card_pos

/-- Number of unfiltered triples on edge `d` satisfied by `(B, A)`. -/
private def edgeAllSat (d : Edge (β → γ)) (m : ℕ)
    (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) : ℕ :=
  ∑ f : γ → Bool, ∑ r : β → Fin m, ∑ g' : β → Bool,
    if (B f ^^ A g' ^^ A ((f ∘ d.constraint) + g' + noiseMask r)) = false then 1 else 0

/-- The unfiltered satisfied count on edge `d` equals `triplesPerEdge * linearProb`. -/
private theorem edgeAllSat_eq_mul_linearProb {m : ℕ} (hm : 0 < m) (d : Edge (β → γ))
    (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) :
    (edgeAllSat d m B A : ℝ) =
      (triplesPerEdge β γ m : ℝ) * linearProb d.constraint (1 / (m : ℝ)) B A := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [show linearProb d.constraint (1 / (m : ℝ)) B A =
      𝔼 f : γ → Bool, 𝔼 r : β → Fin m, 𝔼 g' : β → Bool,
        if (B f ^^ A g' ^^ A ((f ∘ d.constraint) + g' + noiseMask r)) = false then (1 : ℝ)
        else 0 from expect_congr rfl fun f _ => by
          simp_rw [← expect_noiseMask_eq_bernoulliAverage hm]
          rw [expect_comm]]
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, div_div, edgeAllSat, triplesPerEdge,
    Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  field_simp

/-- Number of degenerate triples dropped on edge `d`. -/
private def edgeDropped (d : Edge (β → γ)) (m : ℕ) : ℕ :=
  ∑ f : γ → Bool,
    (∑ r : β → Fin m, if f ∘ d.constraint = noiseMask r then 1 else 0) *
      Fintype.card (β → Bool)

/-- Per-edge identity: filtered equation count plus dropped count equals `triplesPerEdge`. -/
private theorem length_edgeEquations_add_dropped {m : ℕ} {T : Tables β γ m} (hT : T.Valid)
    (d : Edge (β → γ)) :
    (edgeEquations T d).length + edgeDropped d m = triplesPerEdge β γ m := by
  have hlen : (edgeEquations T d).length =
      ∑ f : γ → Bool,
        (∑ r : β → Fin m, if f ∘ d.constraint ≠ noiseMask r then 1 else 0) *
          Fintype.card (β → Bool) := by
    simp only [edgeEquations, List.length_flatMap, List.length_map,
      hT.leftQueries_nodup.length_eq_card_of_forall_mem hT.mem_leftQueries,
      hT.rightQueries_nodup.sum_map_eq_sum_of_mem_iff fun x =>
        iff_of_true (hT.mem_rightQueries x) (mem_univ x)]
    refine sum_congr rfl fun f _ => ?_
    simp only [List.sum_map_filter,
      hT.noiseDigits_nodup.sum_map_eq_sum_of_mem_iff fun x =>
        iff_of_true (hT.mem_noiseDigits x) (mem_univ x),
      sum_mul, decide_eq_true_eq, ite_mul, one_mul, zero_mul]
  rw [hlen, edgeDropped, ← sum_add_distrib]
  simp only [← Nat.add_mul, ← sum_add_distrib,
    show ∀ (p : Prop) [Decidable p], (if ¬p then 1 else 0) + (if p then 1 else 0) = 1 from
      fun p _ => by by_cases h : p <;> simp [h],
    sum_const, card_univ, smul_eq_mul, mul_one, triplesPerEdge, mul_assoc]

/-- At most a fraction `(1 - 1 / m) ^ |β|` of the triples on any edge are dropped. -/
private theorem edgeDropped_le {m : ℕ} (hm : 2 ≤ m) (d : Edge (β → γ)) :
    (edgeDropped d m : ℝ) ≤
      (1 - 1 / (m : ℝ)) ^ Fintype.card β * (triplesPerEdge β γ m : ℝ) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hterm (f : γ → Bool) :
      (∑ r : β → Fin m, if f ∘ d.constraint = noiseMask r then (1 : ℝ) else 0) ≤
        (1 - 1 / (m : ℝ)) ^ Fintype.card β * (Fintype.card (β → Fin m) : ℝ) := by
    have hexp := expect_noiseMask_eq_bernoulliAverage (by omega : 0 < m)
      (fun P => if f ∘ d.constraint = P then (1 : ℝ) else 0)
    rw [Fintype.expect_eq_sum_div_card,
      div_eq_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at hexp
    rw [hexp, bernoulliAverage]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    gcongr
    exact bernoulliWeight_inv_le hm _
  simp only [edgeDropped, triplesPerEdge, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  refine (sum_le_sum fun f _ => mul_le_mul_of_nonneg_right (hterm f) (by positivity)).trans_eq ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- Per-edge satisfaction counts on the filtered equations sandwich `edgeAllSat` within
`edgeDropped`. -/
private theorem countSat_edgeEquations_bounds {m : ℕ} {T : Tables β γ m} (hT : T.Valid)
    (σ : ℕ → Bool) (d : Edge (β → γ)) :
    (edgeEquations T d).countP (Constraint.eval CSP.paritySem σ) ≤
        edgeAllSat d m (decodeRight T σ d.dst) (decodeLeft T σ d.src) ∧
      edgeAllSat d m (decodeRight T σ d.dst) (decodeLeft T σ d.src) ≤
        (edgeEquations T d).countP (Constraint.eval CSP.paritySem σ) + edgeDropped d m := by
  let P (f : γ → Bool) (r : β → Fin m) (g' : β → Bool) : Prop :=
    (decodeRight T σ d.dst f ^^ decodeLeft T σ d.src g' ^^
      decodeLeft T σ d.src ((f ∘ d.constraint) + g' + noiseMask r)) = false
  have hcount :
      (edgeEquations T d).countP (Constraint.eval CSP.paritySem σ) =
      ∑ f : γ → Bool, ∑ r : β → Fin m,
        if f ∘ d.constraint ≠ noiseMask r then ∑ g' : β → Bool, if P f r g' then 1 else 0
        else 0 := by
    simp only [edgeEquations, List.countP_flatMap, Function.comp_def,
      hT.rightQueries_nodup.sum_map_eq_sum_of_mem_iff fun x =>
        iff_of_true (hT.mem_rightQueries x) (mem_univ x)]
    refine sum_congr rfl fun f _ => ?_
    simp only [List.sum_map_filter,
      hT.noiseDigits_nodup.sum_map_eq_sum_of_mem_iff fun x =>
        iff_of_true (hT.mem_noiseDigits x) (mem_univ x),
      decide_eq_true_eq]
    refine sum_congr rfl fun r _ => ?_
    split_ifs
    · simp only [← List.sum_map_eq_countP (fun _ _ => rfl), List.map_map,
        hT.leftQueries_nodup.sum_map_eq_sum_of_mem_iff fun x =>
          iff_of_true (hT.mem_leftQueries x) (mem_univ x),
        Function.comp_apply, eval_emitted_eq, decide_eq_true_eq, P]
    · rfl
  rw [hcount, edgeAllSat, edgeDropped]
  refine ⟨sum_le_sum fun f _ => sum_le_sum fun r _ => by split_ifs <;> simp [P], ?_⟩
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun f _ => sum_le_sum fun r _ => ?_
  by_cases h : f ∘ d.constraint = noiseMask r
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, one_mul]
    exact (sum_le_sum (g := fun _ => 1) fun _ _ => by split_ifs <;> omega).trans_eq (by simp)
  · simp [h, P]

omit [DecidableEq β] in
private theorem pow_one_sub_inv_lt_one [Nonempty β] {m : ℕ} (hm : 2 ≤ m) :
    (1 - 1 / (m : ℝ)) ^ Fintype.card β < 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  exact pow_lt_one₀ (sub_nonneg.2 ((div_le_one (by positivity)).2 hm1))
    (sub_lt_self _ (by positivity)) Fintype.card_ne_zero

/-- The output of `reduce` is always nonempty when `2 ≤ m` and `β` is nonempty. -/
theorem length_reduce_pos {β γ : Type} [Fintype β] [Nonempty β] [Finite γ]
    {m : ℕ} (hm : 2 ≤ m) {T : Tables β γ m} (hT : T.Valid)
    (g : Graph (β → γ)) : 0 < (reduce T g).length := by
  classical
  let _ := Fintype.ofFinite γ
  rcases eq_or_ne g.edges [] with hg | hg
  · simp [reduce_of_edges_nil T hg]
  · obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hg
    rw [reduce_of_edges_ne_nil T hg, hds, List.flatMap_cons, List.length_append]
    have hnat : edgeDropped d m < triplesPerEdge β γ m := Nat.cast_lt.1 <|
      (edgeDropped_le hm d).trans_lt <| mul_lt_of_lt_one_left
        (Nat.cast_pos.2 (triplesPerEdge_pos (by omega))) (pow_one_sub_inv_lt_one hm)
    have := length_edgeEquations_add_dropped hT d
    omega

/-- Multi-edge aggregation of filtered counts vs `graphLinearProb`. -/
private theorem total_counts_bounds {m : ℕ} (hm : 2 ≤ m) {T : Tables β γ m}
    (hT : T.Valid) {g : Graph (β → γ)} (hg : g.edges ≠ []) (σ : ℕ → Bool) :
    let w : ℝ := (1 - 1 / (m : ℝ)) ^ Fintype.card β
    let N : ℝ := (g.edges.length : ℝ) * (triplesPerEdge β γ m : ℝ)
    let p : ℝ := graphLinearProb g (1 / (m : ℝ)) (decodeRight T σ) (decodeLeft T σ)
    (1 - w) * N ≤ ((reduce T g).length : ℝ) ∧
      ((reduce T g).length : ℝ) ≤ N ∧
      ((reduce T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) ≤ N * p ∧
      N * p - w * N ≤ ((reduce T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) := by
  intro w N p
  have hred := reduce_of_edges_ne_nil T hg
  let totalDrop : ℕ := (g.edges.map fun d => edgeDropped d m).sum
  let totalAllSat : ℕ := (g.edges.map fun d =>
    edgeAllSat d m (decodeRight T σ d.dst) (decodeLeft T σ d.src)).sum
  have hlen_eq : ((reduce T g).length : ℝ) + (totalDrop : ℝ) = N := by
    have hnat : (reduce T g).length + totalDrop = g.edges.length * triplesPerEdge β γ m := by
      rw [hred, List.length_flatMap]
      simp only [totalDrop, ← List.sum_map_add, length_edgeEquations_add_dropped hT,
        List.map_const', List.sum_replicate, smul_eq_mul]
    simpa only [N, Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hnat
  have hdrop_le : (totalDrop : ℝ) ≤ w * N := by
    rw [Nat.cast_list_sum, List.map_map]
    refine (List.sum_le_sum fun d _ => edgeDropped_le hm d).trans_eq ?_
    simp only [N, List.map_const', List.sum_replicate, nsmul_eq_mul]
    ring
  have hallSat_eq : (totalAllSat : ℝ) = N * p := by
    dsimp only [totalAllSat, N, p, graphLinearProb]
    rw [← Fin.sum_univ_fun_getElem, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_sum]
    have hge : (g.edges.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hg).ne'
    simp only [List.get_eq_getElem, edgeAllSat_eq_mul_linearProb (by omega : 0 < m), ← mul_sum]
    field_simp
  have hsat_bounds :
      ((reduce T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) ≤ totalAllSat ∧
      (totalAllSat : ℝ) ≤
        ((reduce T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) + totalDrop := by
    rw [hred, List.countP_flatMap]
    dsimp only [totalAllSat, totalDrop]
    exact ⟨Nat.cast_le.2 (List.sum_le_sum fun d _ => (countSat_edgeEquations_bounds hT σ d).1), by
      rw [← Nat.cast_add]
      exact Nat.cast_le.2 ((List.sum_le_sum fun d _ =>
        (countSat_edgeEquations_bounds hT σ d).2).trans_eq (List.sum_map_add ..))⟩
  exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) totalDrop], by linarith, by linarith⟩

private theorem totalAll_pos {m : ℕ} (hm : 2 ≤ m) {g : Graph (β → γ)} (hg : g.edges ≠ []) :
    (0 : ℝ) < (g.edges.length : ℝ) * (triplesPerEdge β γ m : ℝ) :=
  mul_pos (Nat.cast_pos.2 (List.length_pos_of_ne_nil hg))
    (Nat.cast_pos.2 (triplesPerEdge_pos (by omega)))

/-- **Soundness transfer of the folded Long Code reduction**: for every assignment `σ`, the
fraction of equations in `reduce T g` that `σ` satisfies is at most
`graphLinearProb g (1 / m) (decodeRight T σ) (decodeLeft T σ) / (1 - (1 - 1 / m) ^ |β|)`. -/
theorem countSat_reduce_div_length_le [Nonempty β] {m : ℕ} (hm : 2 ≤ m) {T : Tables β γ m}
    (hT : T.Valid) {g : Graph (β → γ)} (hg : g.edges ≠ []) (σ : ℕ → Bool) :
    ((reduce T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) / (reduce T g).length ≤
      graphLinearProb g (1 / (m : ℝ)) (decodeRight T σ) (decodeLeft T σ) /
        (1 - (1 - 1 / (m : ℝ)) ^ Fintype.card β) := by
  have h1w : 0 < 1 - (1 - 1 / (m : ℝ)) ^ Fintype.card β := sub_pos.2 (pow_one_sub_inv_lt_one hm)
  have hN := totalAll_pos (β := β) (γ := γ) hm hg
  obtain ⟨hlen_ge, _, hsat_le, _⟩ := total_counts_bounds hm hT hg σ
  have hp0 : 0 ≤ graphLinearProb g (1 / (m : ℝ)) (decodeRight T σ) (decodeLeft T σ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) ((reduce T g).countP (Constraint.eval CSP.paritySem σ))]
  rw [div_le_div_iff₀ (Nat.cast_pos.2 (length_reduce_pos hm hT g)) h1w]
  nlinarith [mul_le_mul_of_nonneg_right hsat_le h1w.le, mul_le_mul_of_nonneg_left hlen_ge hp0]

/-- **Completeness transfer of the folded Long Code reduction**: for any folded right tables `B`
and arbitrary left tables `A`, some assignment `σ` satisfies at least a fraction
`graphLinearProb g (1 / m) B A - (1 - 1 / m) ^ |β|` of the equations of `reduce T g`. -/
theorem exists_countSat_reduce_ge [Nonempty β] {m : ℕ} (hm : 2 ≤ m) {T : Tables β γ m}
    (hT : T.Valid) {g : Graph (β → γ)} (hg : g.edges ≠ [])
    {B : ℕ → (γ → Bool) → Bool} (hB : ∀ w, IsOdd (B w)) (A : ℕ → (β → Bool) → Bool) :
    ∃ σ : ℕ → Bool,
      graphLinearProb g (1 / (m : ℝ)) B A - (1 - 1 / (m : ℝ)) ^ Fintype.card β ≤
        ((reduce T g).countP (Constraint.eval CSP.paritySem σ) : ℝ) / (reduce T g).length := by
  let σ := encodeTables T B A
  obtain ⟨_, hlen_le, _, hsat_ge⟩ := total_counts_bounds hm hT hg σ
  rw [show decodeRight T σ = B from funext (decodeRight_encodeTables hT hB A),
    show decodeLeft T σ = A from funext (decodeLeft_encodeTables hT B A)] at hsat_ge
  exact ⟨σ, ((le_div_iff₀ (totalAll_pos (β := β) (γ := γ) hm hg)).2 (by linarith)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.2 (length_reduce_pos hm hT g)) hlen_le)⟩

end Counting

/-! ### Polynomial-time computability -/

section PolyTime

/-- Edge-local equation template, depending only on the finite projection `π : β → γ`. -/
private structure EqTemplate where
  rhs : Bool
  rightIdx : ℕ
  leftIdx₁ : ℕ
  leftIdx₂ : ℕ

private enc_structure encEqTemplate : EqTemplate where
  rhs : encBool, rightIdx : encUnary, leftIdx₁ : encUnary, leftIdx₂ : encUnary

/-- Non-degenerate templates generated for a projection `π : β → γ`. -/
private def edgeTemplates {β γ : Type} [Fintype β] {m : ℕ}
    (T : Tables β γ m) (π : β → γ) : List EqTemplate :=
  T.rightQueries.flatMap fun f =>
    (T.noiseDigits.filter fun r => decide (f ∘ π ≠ noiseMask r)).flatMap fun r =>
      T.leftQueries.map fun g =>
        ⟨f T.pivot, T.rightIdx (foldArg T.pivot f), T.leftIdx g,
          T.leftIdx ((f ∘ π) + g + noiseMask r)⟩

/-- Instantiate a template on an edge `d` into a three-variable parity constraint. -/
private def instantiateTemplate {C : Type} (d : Edge C) (t : EqTemplate) :
    Constraint Bool ℕ :=
  ⟨t.rhs, [rightVar d.dst t.rightIdx, leftVar d.src t.leftIdx₁, leftVar d.src t.leftIdx₂]⟩

private theorem edgeEquations_eq_map_templates {β γ : Type} [Fintype β] {m : ℕ}
    (T : Tables β γ m) (d : Edge (β → γ)) :
    edgeEquations T d = (edgeTemplates T d.constraint).map (instantiateTemplate d) := by
  simp only [edgeEquations, tripleConstraint, edgeTemplates, instantiateTemplate, List.map_flatMap,
    List.map_map, Function.comp_def]

/-- Computing `rightVar` from unary vertex and query indices to a binary variable number is
polynomial-time. -/
@[fun_prop]
theorem isPolyTime_rightVar :
    ComputableInPolyTime (fun p : ℕ × ℕ => rightVar p.1 p.2)
      (encProd encUnary encUnary) encNat :=
  ComputableInPolyTime.unary_to_binary.comp (by polytime)

/-- Computing `leftVar` from unary vertex and query indices to a binary variable number is
polynomial-time. -/
@[fun_prop]
theorem isPolyTime_leftVar :
    ComputableInPolyTime (fun p : ℕ × ℕ => leftVar p.1 p.2)
      (encProd encUnary encUnary) encNat :=
  ComputableInPolyTime.unary_to_binary.comp (by polytime)

/-- **Håstad's folded Long Code reduction is polynomial-time** for fixed finite label sets `β, γ`,
fixed noise denominator `m`, and fixed finite tables `T`, from `Graph.encoding (encPi encG)`
(unary endpoints, complete projection tables) to `encCSP encBool encNat` (binary variable
indices). -/
@[fun_prop]
theorem isPolyTime_reduce {β γ : Type} [Fintype β] [Finite γ]
    {m : ℕ} (T : Tables β γ m) (encG : γ ↪ List Bool) :
    ComputableInPolyTime (reduce T)
      (Graph.encoding (encPi encG)) (encCSP encBool encNat) := by
  have htpl : ComputableInPolyTime (edgeTemplates T) (encPi encG) (encList encEqTemplate) :=
    .of_finite _
  have hedge : ComputableInPolyTime (edgeEquations T)
      (Edge.encoding (encPi encG)) (encCSP encBool encNat) := by
    rw [show edgeEquations T = fun d => (edgeTemplates T d.constraint).map (instantiateTemplate d)
      from funext (edgeEquations_eq_map_templates T)]
    polytime [instantiateTemplate]
  exact ComputableInPolyTime.ite ((ComputableInPolyTime.listIsEmpty' _).comp (by polytime))
    (.const [trivialEq]) (by polytime)

end PolyTime

end Cslib.PCP.Hastad.Reduction
