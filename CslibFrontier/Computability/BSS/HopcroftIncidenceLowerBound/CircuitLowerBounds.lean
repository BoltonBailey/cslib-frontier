/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Monotone.MatrixMult.Basic
public import CslibFrontier.Computability.Circuit.SumOfTerms.Basic
public import CslibFrontier.Computability.Circuit.SumOfTerms.Coverage
public import CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.IncidenceGeometry
import CslibFrontier.Tactic.SumRing
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Positivity

/-!
# Semigroup Range-Searching Tradeoffs and Monotone OR-Circuit Incidence Lower Bounds

Transfers the pure-mathematics incidence geometry of
`CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.IncidenceGeometry` to two canonical
circuit models:

1. **Point-on-hyperplane and point-on-line incidence semigroup space–query tradeoffs on
   `Cslib.Circuits.SumOfTerms` (`hyperplaneSemigroupRange_tradeoff_of_incidenceBound`,
   `lineSemigroupRange_tradeoff_r2`):** converts any `SatisfiesIncidenceBound` premise in `ℝ^d`
   into a space–query lower bound under `SumOfTerms.supportInterpretation` (distinct from
   orthogonal range searching), yielding unconditional `s * q ^ 3 = Ω(n ^ 2)` in `ℝ²` (with
   `n`-point configuration `P : Fin n ↪ ℝ × ℝ` and `m`-line family `L : Fin m ↪ AffineLineR2`
   chosen after `(n, q)`, `m ≤ n ^ 2`, and every line meeting `P`).
2. **Unbounded-depth `Cslib.Circuits.Monotone` OR-circuit lower bounds (`andCost = 0`):**
   `monotone_orCost_ge_of_k22Free`, `monotone_orCost_ge_incidence_sub_lines`, and
   `monotone_orCost_ge_elekes` show that every AND-free (rectifier) monotone circuit computing a
   `K_{2,2}`-free disjunction system requires at least `I - m` OR gates (`k ^ 4 - k ^ 3 =
   Ω(n ^ (4 / 3))` on `elekesLattice`; [Nechiporuk1970]; [JuknaSergeev2013], §3.3, Theorem 3.9).

## Main results

* `Cslib.Incidence.hyperplaneSemigroupRange_tradeoff_of_incidenceBound`: general `d`-dimensional
  `SumOfTerms.supportInterpretation` space–query tradeoff from `SatisfiesIncidenceBound`.
* `Cslib.Incidence.lineSemigroupRange_tradeoff_r2`: unconditional `s * q ^ 3 = Ω(n ^ 2)`
  point-on-line incidence semigroup tradeoff in `ℝ²`.
* `Cslib.Incidence.monotone_orCost_ge_of_k22Free`: `I - m` OR-gate lower bound for `K_{2,2}`-free
  disjunctions on AND-free monotone circuits.
* `Cslib.Incidence.monotone_orCost_ge_incidence_sub_lines` and
  `Cslib.Incidence.monotone_orCost_ge_elekes`: planar point–line and Elekes lattice specializations.

## Implementation notes

* `elekesRectPointsEmb` and `elekesRectLinesEmb` factor the shared injective `finProdFinEquiv`
  enumerations of `elekesRectPoints` / `elekesRectLines` used in both
  `lineSemigroupRange_tradeoff_r2` and `monotone_orCost_ge_elekes`.
* For `Monotone` circuits with `andCost = 0`, `bigOrGates` collects all reachable `.or` gates of
  singleton-support size `≥ 2`; `gateEdge` assigns at most one edge per gate, and
  `card_sub_one_le_of_connected` extracts a spanning tree via
  `SimpleGraph.Connected.exists_isTree_le` to charge at least `|N_j| - 1` disjoint gates to each
  output `j`.

## References

* [B. Chazelle, *Lower bounds for orthogonal range searching: Part II. The arithmetic
  model*][Chazelle1990]; [B. Chazelle, *Lower bounds for off-line range searching*][Chazelle1997].
* [G. Elekes, *On the number of sums and products*][Elekes1997].
* [S. Jukna and I. Sergeev, *Complexity of Linear Boolean Operators*][JuknaSergeev2013], §3.3
  (Theorem 3.9, pp. 32–33).
* [E. I. Nechiporuk, *On the Topological Principles of Self-Correction*][Nechiporuk1970].
-/

open scoped BigOperators

public section

namespace Cslib.Incidence

open Cslib.Circuits

/-! ### Shared Elekes rectangular-lattice embeddings -/

/-- Injective enumeration of `elekesRectPoints a b` via `finProdFinEquiv`. -/
private noncomputable def elekesRectPointsEmb (a b : ℕ) : Fin (2 * a ^ 2 * b) ↪ ℝ × ℝ :=
  ⟨fun i =>
      let xy := finProdFinEquiv.symm (i.cast (by ring : 2 * a ^ 2 * b = a * (2 * a * b)))
      ((xy.fst.val : ℝ), (xy.snd.val : ℝ)),
    by
      intro i₁ i₂ heq
      rcases Prod.ext_iff.mp heq with ⟨hx, hy⟩
      have hpair :
          finProdFinEquiv.symm (i₁.cast (by ring : 2 * a ^ 2 * b = a * (2 * a * b))) =
          finProdFinEquiv.symm (i₂.cast (by ring : 2 * a ^ 2 * b = a * (2 * a * b))) :=
        Prod.ext (Fin.ext (Nat.cast_injective hx)) (Fin.ext (Nat.cast_injective hy))
      have happ := congrArg (fun p => (finProdFinEquiv p).val) hpair
      simp only [Equiv.apply_symm_apply, Fin.val_cast] at happ
      exact Fin.ext happ⟩

/-- Injective enumeration of `elekesRectLines a b` via `finProdFinEquiv`. -/
private noncomputable def elekesRectLinesEmb (a b : ℕ) : Fin (a * b ^ 2) ↪ AffineLineR2 :=
  ⟨fun j =>
      let uv := finProdFinEquiv.symm (j.cast (by ring : a * b ^ 2 = b * (a * b)))
      AffineLineR2.nonvert (uv.fst.val : ℝ) (uv.snd.val : ℝ),
    by
      intro j₁ j₂ heq
      simp only [AffineLineR2.nonvert.injEq] at heq
      have hpair :
          finProdFinEquiv.symm (j₁.cast (by ring : a * b ^ 2 = b * (a * b))) =
          finProdFinEquiv.symm (j₂.cast (by ring : a * b ^ 2 = b * (a * b))) :=
        Prod.ext (Fin.ext (Nat.cast_injective heq.left)) (Fin.ext (Nat.cast_injective heq.right))
      have happ := congrArg (fun p => (finProdFinEquiv p).val) hpair
      simp only [Equiv.apply_symm_apply, Fin.val_cast] at happ
      exact Fin.ext happ⟩

private theorem map_elekesRectPointsEmb (a b : ℕ) :
    Finset.univ.map (elekesRectPointsEmb a b) = elekesRectPoints a b := by
  ext p
  rw [Finset.mem_map, elekesRectPoints, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    set xy := finProdFinEquiv.symm (i.cast (by ring : 2 * a ^ 2 * b = a * (2 * a * b)))
    exact ⟨(xy.fst.val, xy.snd.val),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr xy.fst.isLt, Finset.mem_range.mpr xy.snd.isLt⟩,
      rfl⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rw [Finset.mem_range] at hx hy
    let i : Fin (2 * a ^ 2 * b) :=
      (finProdFinEquiv (⟨x, hx⟩, ⟨y, hy⟩)).cast (by ring : a * (2 * a * b) = 2 * a ^ 2 * b)
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have hcast : i.cast (by ring : 2 * a ^ 2 * b = a * (2 * a * b)) =
        finProdFinEquiv (⟨x, hx⟩, ⟨y, hy⟩) := by
      apply Fin.ext
      simp [i]
    change (((finProdFinEquiv.symm
          (i.cast (by ring : 2 * a ^ 2 * b = a * (2 * a * b)))).fst.val : ℝ),
        ((finProdFinEquiv.symm
          (i.cast (by ring : 2 * a ^ 2 * b = a * (2 * a * b)))).snd.val : ℝ)) =
      ((x : ℝ), (y : ℝ))
    rw [hcast, Equiv.symm_apply_apply]

private theorem map_elekesRectLinesEmb (a b : ℕ) :
    Finset.univ.map (elekesRectLinesEmb a b) = elekesRectLines a b := by
  classical
  ext ℓ
  rw [Finset.mem_map, elekesRectLines, Finset.mem_image]
  constructor
  · rintro ⟨j, _, rfl⟩
    set uv := finProdFinEquiv.symm (j.cast (by ring : a * b ^ 2 = b * (a * b)))
    exact ⟨(uv.fst.val, uv.snd.val),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr uv.fst.isLt, Finset.mem_range.mpr uv.snd.isLt⟩,
      rfl⟩
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    rw [Finset.mem_range] at hu hv
    let j : Fin (a * b ^ 2) :=
      (finProdFinEquiv (⟨u, hu⟩, ⟨v, hv⟩)).cast (by ring : b * (a * b) = a * b ^ 2)
    refine ⟨j, Finset.mem_univ j, ?_⟩
    have hcast : j.cast (by ring : a * b ^ 2 = b * (a * b)) =
        finProdFinEquiv (⟨u, hu⟩, ⟨v, hv⟩) := by
      apply Fin.ext
      simp [j]
    change AffineLineR2.nonvert
        ((finProdFinEquiv.symm (j.cast (by ring : a * b ^ 2 = b * (a * b)))).fst.val : ℝ)
        ((finProdFinEquiv.symm (j.cast (by ring : a * b ^ 2 = b * (a * b)))).snd.val : ℝ) =
      AffineLineR2.nonvert (u : ℝ) (v : ℝ)
    rw [hcast, Equiv.symm_apply_apply]

/-! ### Section 1: Hyperplane and line incidence `SumOfTerms` semigroup tradeoffs -/

section SemigroupRange

variable {s : ℕ}

/-- The finite set of dictionary terms (`Fin s`) reachable from wire `w` in a `SumOfTerms`
program `p` with `0` inputs. -/
private def wireTerms {g : ℕ} :
    Program (SumOfTerms.signature (Fin s)) 0 g → Wire 0 g → Finset (Fin s)
  | .empty, .input i => Fin.elim0 i
  | .empty, .gate k => Fin.elim0 k
  | .gate _ _, .input i => Fin.elim0 i
  | .gate p line, .gate k =>
      Fin.lastCases
        (match line.op, line.wires with
          | .term t, _ => {t}
          | .add, wires => wireTerms p (wires 0) ∪ wireTerms p (wires 1))
        (fun k' => wireTerms p (.gate k'))
        k

/-- All dictionary terms appearing as `.term t` gates in a `SumOfTerms` program `p`. -/
private def programTerms {g : ℕ} :
    Program (SumOfTerms.signature (Fin s)) 0 g → Finset (Fin s)
  | .empty => ∅
  | .gate p line =>
      match line.op with
      | .term t => insert t (programTerms p)
      | .add => programTerms p

variable {g : ℕ}

private theorem wireTerms_subset_programTerms
    (p : Program (SumOfTerms.signature (Fin s)) 0 g) (w : Wire 0 g) :
    wireTerms p w ⊆ programTerms p := by
  induction p with
  | empty =>
    cases w with
    | input i => exact Fin.elim0 i
    | gate k => exact Fin.elim0 k
  | gate p line ih =>
    cases w with
    | input i => exact Fin.elim0 i
    | gate k =>
      cases k using Fin.lastCases with
      | last =>
        simp only [wireTerms, programTerms, Fin.lastCases_last]
        cases line with
        | mk op wires =>
          cases op with
          | term t =>
            intro x hx
            rw [Finset.mem_singleton.mp hx]
            exact Finset.mem_insert_self t _
          | add =>
            exact Finset.union_subset (ih _) (ih _)
      | cast k' =>
        simp only [wireTerms, programTerms, Fin.lastCases_castSucc]
        have hsub := ih (.gate k')
        cases line.op with
        | term t => exact hsub.trans (Finset.subset_insert t _)
        | add => exact hsub

private theorem card_programTerms_le_termCost
    (p : Program (SumOfTerms.signature (Fin s)) 0 g) :
    (programTerms p).card ≤ p.cost SumOfTerms.termCost := by
  induction p with
  | empty => simp [programTerms]
  | gate p line ih =>
    rw [Program.cost_gate]
    simp only [programTerms]
    cases line.op with
    | term t =>
      simp only [SumOfTerms.termCost, SumOfTerms.dictionaryCost_term]
      exact (Finset.card_insert_le t _).trans (Nat.add_le_add_right ih 1)
    | add =>
      simp only [SumOfTerms.termCost, SumOfTerms.dictionaryCost_add, add_zero]
      exact ih

private theorem trace_supportInterpretation_eq_biUnion_wireTerms {n : ℕ}
    (cells : Fin s → Finset (Fin n))
    (p : Program (SumOfTerms.signature (Fin s)) 0 g) (w : Wire 0 g) :
    p.trace (SumOfTerms.supportInterpretation cells) Fin.elim0 w =
      (wireTerms p w).biUnion cells := by
  induction p with
  | empty =>
    cases w with
    | input i => exact Fin.elim0 i
    | gate k => exact Fin.elim0 k
  | gate p line ih =>
    cases w with
    | input i => exact Fin.elim0 i
    | gate k =>
      cases k using Fin.lastCases with
      | last =>
        rw [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval]
        simp only [wireTerms, Fin.lastCases_last]
        cases line with
        | mk op wires =>
          cases op with
          | term t =>
            simp [SumOfTerms.supportInterpretation]
          | add =>
            simp only [SumOfTerms.supportInterpretation, Function.comp_apply]
            have h0 := ih (wires 0)
            have h1 := ih (wires 1)
            simp only [Program.trace] at h0 h1
            rw [h0, h1, Finset.union_biUnion]
      | cast k' =>
        simp only [wireTerms, Fin.lastCases_castSucc]
        have h0 := ih (.gate k')
        simpa [Program.trace] using h0

end SemigroupRange

/-- **General `(α, β)` Pure-Math Incidence `=>` Point-on-Hyperplane Semigroup Space–Query
Tradeoff on Canonical `SumOfTerms` Circuits:**
if injective `(P, H)` in `ℝ^d` satisfies `SatisfiesIncidenceBound` (`α < 1`, `β < 1`, `0 < C₀`)
and every hyperplane contains at most `B` points of `P`, then for any `s` precomputed storage
cells `cells : Fin s → Finset (Fin n)` and canonical `SumOfTerms` query circuits
`queries : Fin m → Circuit (SumOfTerms.signature (Fin s)) 0 1` faithfully computing each
hyperplane's incident point set under `SumOfTerms.supportInterpretation cells` (point-on-hyperplane
incidence queries, distinct from orthogonal range searching):
`I(P, H) ≤ 4 * C₀ * B * s + max (4 * C₀) ((2 * C₀)^(1 / (1 - α))) * ∑ j, termCost (queries j)`. -/
theorem hyperplaneSemigroupRange_tradeoff_of_incidenceBound {d n m s B : ℕ}
    {P : Fin n ↪ Fin d → ℝ} {H : Fin m ↪ AffineHyperplane d} {α β C₀ : ℝ}
    (hα : α < 1) (hβ : β < 1) (hC₀ : 0 < C₀)
    (hinc : SatisfiesIncidenceBound (Finset.univ.map P) (Finset.univ.map H) α β C₀)
    (hB : ∀ j : Fin m, (open scoped Classical in
      (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)).card) ≤ B)
    (cells : Fin s → Finset (Fin n))
    (queries : Fin m → Circuit (SumOfTerms.signature (Fin s)) 0 1)
    (hcomp : ∀ j : Fin m,
      (queries j).Computes (SumOfTerms.supportInterpretation cells)
        (fun _ _ => open scoped Classical in
          Finset.univ.filter fun i : Fin n => (H j).Contains (P i))) :
    (incidenceIdxCount P H : ℝ) ≤
      4 * C₀ * (B : ℝ) * (s : ℝ) +
        max (4 * C₀) ((2 * C₀) ^ (1 / (1 - α))) *
          ((∑ j : Fin m, (queries j).program.cost SumOfTerms.termCost : ℕ) : ℝ) := by
  classical
  set M := max (4 * C₀) ((2 * C₀) ^ (1 / (1 - α)))
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  let Q : Fin m → Finset (Fin s) := fun j => wireTerms (queries j).program ((queries j).outputs 0)
  let V : Fin s → Finset (Fin m) := fun k => Finset.univ.filter fun j : Fin m => k ∈ Q j
  have hQ_biUnion : ∀ j : Fin m,
      (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)) = (Q j).biUnion cells := by
    intro j
    have hev := congrFun (hcomp j Fin.elim0) 0
    rw [Circuit.eval, Function.comp_apply, trace_supportInterpretation_eq_biUnion_wireTerms] at hev
    exact hev.symm
  have hQ_card : ∀ j : Fin m, (Q j).card ≤ (queries j).program.cost SumOfTerms.termCost := fun j =>
    (Finset.card_le_card (wireTerms_subset_programTerms _ _)).trans
      (card_programTerms_le_termCost _)
  -- Phase 1: Double-count incidences across storage cells `k : Fin s`
  have hinc_le_sum : incidenceIdxCount P H ≤ ∑ k : Fin s, (cells k).card * (V k).card := by
    have hsum_j : incidenceIdxCount P H =
        ∑ j : Fin m, (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)).card := by
      sum_ring [incidenceIdxCount, Finset.card_filter, Finset.sum_product]
    rw [hsum_j]
    have hstep1 : ∑ j : Fin m,
        (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)).card ≤
        ∑ j : Fin m, ∑ k ∈ Q j, (cells k).card := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hQ_biUnion j]
      exact Finset.card_biUnion_le
    refine hstep1.trans_eq ?_
    have hmem (j : Fin m) : ∑ k ∈ Q j, (cells k).card =
        ∑ k : Fin s, if k ∈ Q j then (cells k).card else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    sum_ring [hmem, V, Finset.card_filter, mul_ite, mul_one, mul_zero]
  -- Phase 2: Bound each cell's biclique contribution via the incidence dichotomy
  have hcell_bound : ∀ k : Fin s,
      ((cells k).card : ℝ) * ((V k).card : ℝ) ≤ 4 * C₀ * (B : ℝ) + M * ((V k).card : ℝ) := by
    intro k
    have hbic : ∀ p ∈ (cells k).map P, ∀ h ∈ (V k).map H, h.Contains p := by
      intro p hp h hh
      rcases Finset.mem_map.mp hp with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hh with ⟨j, hj, rfl⟩
      have hkQ : k ∈ Q j := (Finset.mem_filter.mp hj).right
      have hi_mem : i ∈ (Q j).biUnion cells := Finset.mem_biUnion.mpr ⟨k, hkQ, hi⟩
      rw [← hQ_biUnion j] at hi_mem
      exact (Finset.mem_filter.mp hi_mem).right
    have htri := biclique_card_le_of_satisfiesIncidenceBound hα hβ hC₀ hinc
      (Finset.map_subset_map.mpr (Finset.subset_univ _))
      (Finset.map_subset_map.mpr (Finset.subset_univ _)) hbic
    rw [Finset.card_map, Finset.card_map] at htri
    rcases htri with hu | hv
    · have h1 : ((cells k).card : ℝ) * ((V k).card : ℝ) ≤ M * ((V k).card : ℝ) :=
        mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
      have h2 : (0 : ℝ) ≤ 4 * C₀ * (B : ℝ) := by positivity
      linarith
    · by_cases hV0 : V k = ∅
      · rw [hV0, Finset.card_empty, Nat.cast_zero, mul_zero, mul_zero, add_zero]
        positivity
      · obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp hV0
        have hkQ : k ∈ Q j₀ := (Finset.mem_filter.mp hj₀).right
        have hsub : cells k ⊆ Finset.univ.filter fun i : Fin n => (H j₀).Contains (P i) := by
          rw [hQ_biUnion j₀]
          exact Finset.subset_biUnion_of_mem cells hkQ
        have hU_le_B : ((cells k).card : ℝ) ≤ (B : ℝ) :=
          Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (hB j₀))
        have h1 : ((cells k).card : ℝ) * ((V k).card : ℝ) ≤ (B : ℝ) * (4 * C₀) :=
          mul_le_mul hU_le_B hv (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h2 : (0 : ℝ) ≤ M * ((V k).card : ℝ) := mul_nonneg hM_nn (Nat.cast_nonneg _)
        linarith
  -- Phase 3: Sum over all `s` cells and bound `∑ |V k|` by total query `termCost`
  have hsum_V : ∑ k : Fin s, (V k).card ≤
      ∑ j : Fin m, (queries j).program.cost SumOfTerms.termCost := by
    have h1 : ∑ k : Fin s, (V k).card = ∑ j : Fin m, (Q j).card := by
      have hQ (j : Fin m) : (Q j).card = ∑ k : Fin s, if k ∈ Q j then 1 else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
      sum_ring [V, Finset.card_filter, hQ]
    rw [h1]
    exact Finset.sum_le_sum fun j _ => hQ_card j
  have hreal_inc : (incidenceIdxCount P H : ℝ) ≤
      ∑ k : Fin s, ((cells k).card : ℝ) * ((V k).card : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hinc_le_sum
    simpa only [Nat.cast_sum, Nat.cast_mul] using h
  calc (incidenceIdxCount P H : ℝ)
      ≤ ∑ k : Fin s, ((cells k).card : ℝ) * ((V k).card : ℝ) := hreal_inc
    _ ≤ ∑ k : Fin s, (4 * C₀ * (B : ℝ) + M * ((V k).card : ℝ)) :=
        Finset.sum_le_sum fun k _ => hcell_bound k
    _ = 4 * C₀ * (B : ℝ) * (s : ℝ) + M * ((∑ k : Fin s, (V k).card : ℕ) : ℝ) := by
        sum_ring [Fintype.card_fin, Nat.cast_sum]
    _ ≤ 4 * C₀ * (B : ℝ) * (s : ℝ) +
          M * ((∑ j : Fin m, (queries j).program.cost SumOfTerms.termCost : ℕ) : ℝ) := by
        gcongr

/-- **Unconditional `s * q ^ 3 = Ω(n ^ 2)` Point-on-Line Incidence Semigroup Space–Query Tradeoff
in `ℝ²`:** for every `n, q : ℕ` with `1 ≤ q` and `2 * (1024 * q) ^ 2 ≤ n`, there exists an
explicit `n`-point configuration `P : Fin n ↪ ℝ × ℝ` and `m`-line family `L : Fin m ↪ AffineLineR2`
(genuine, geometrically distinct planar lines, chosen after `(n, q)`) satisfying `m ≤ n ^ 2` and
non-empty point incidence `∀ j, ∃ i, (L j).Contains (P i)` such that every faithful `s`-cell,
`q`-query `SumOfTerms.supportInterpretation` scheme computing each line's incident point set
(point-on-line incidence queries, not orthogonal range searching) satisfies
`n ^ 2 ≤ 512 * 1024 ^ 3 * s * q ^ 3`. -/
theorem lineSemigroupRange_tradeoff_r2 {n q : ℕ} (hq : 1 ≤ q) (hn : 2 * (1024 * q) ^ 2 ≤ n) :
    ∃ (P : Fin n ↪ ℝ × ℝ) (m : ℕ) (L : Fin m ↪ AffineLineR2),
      m ≤ n ^ 2 ∧
      (∀ j : Fin m, ∃ i : Fin n, (L j).Contains (P i)) ∧
      ∀ (s : ℕ) (cells : Fin s → Finset (Fin n))
        (queries : Fin m → Circuit (SumOfTerms.signature (Fin s)) 0 1),
        (∀ j : Fin m, (queries j).program.cost SumOfTerms.termCost ≤ q) →
        (∀ j : Fin m,
          (queries j).Computes (SumOfTerms.supportInterpretation cells)
            (fun _ _ => open scoped Classical in
              Finset.univ.filter fun i : Fin n => (L j).Contains (P i))) →
        n ^ 2 ≤ 512 * 1024 ^ 3 * s * q ^ 3 := by
  classical
  set a := 1024 * q
  set b := n / (2 * a ^ 2)
  have ha_pos : 1 ≤ a := by omega
  have ha2_pos : 0 < 2 * a ^ 2 := by positivity
  have hb_pos : 1 ≤ b := Nat.div_pos hn ha2_pos
  have hcore_le : 2 * a ^ 2 * b ≤ n := Nat.mul_div_le n (2 * a ^ 2)
  have hn_le : n ≤ 4 * a ^ 2 * b := by
    have hlt : n < 2 * a ^ 2 * (b + 1) := by
      simpa only [mul_comm (n / (2 * a ^ 2) + 1)] using Nat.lt_mul_div_succ n ha2_pos
    have hb1 : b + 1 ≤ 2 * b := by omega
    nlinarith
  let ptR2 : Fin n → ℝ × ℝ := fun i =>
    if hi : i.val < 2 * a ^ 2 * b then elekesRectPointsEmb a b ⟨i.val, hi⟩
    else ((-1 : ℝ), ((a * b + (i.val - 2 * a ^ 2 * b) : ℕ) : ℝ))
  have hptR2_inj : Function.Injective ptR2 := by
    intro i₁ i₂ heq
    dsimp only [ptR2] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (Fin.mk.inj ((elekesRectPointsEmb a b).injective heq))
    · have hx := (Prod.ext_iff.mp heq).left
      have hnn : (0 : ℝ) ≤ (elekesRectPointsEmb a b ⟨i₁.val, h1⟩).fst := Nat.cast_nonneg _
      linarith
    · have hx := (Prod.ext_iff.mp heq).left
      have hnn : (0 : ℝ) ≤ (elekesRectPointsEmb a b ⟨i₂.val, h2⟩).fst := Nat.cast_nonneg _
      linarith
    · have hy' := Nat.cast_injective (Prod.ext_iff.mp heq).right
      exact Fin.ext (by omega)
  let ptEmb : Fin n ↪ ℝ × ℝ := ⟨ptR2, hptR2_inj⟩
  let lineR2 : Fin (a * b ^ 2) ↪ AffineLineR2 := elekesRectLinesEmb a b
  have hpad_miss : ∀ (i : Fin n) (j : Fin (a * b ^ 2)), ¬ (i.val < 2 * a ^ 2 * b) →
      ¬ (lineR2 j).Contains (ptR2 i) := by
    intro i j hi hcont
    dsimp only [ptR2] at hcont
    rw [dite_eq_right_of_eq_false (eq_false hi)] at hcont
    set uv := finProdFinEquiv.symm (j.cast (by ring : a * b ^ 2 = b * (a * b)))
    change (AffineLineR2.nonvert (uv.fst.val : ℝ) (uv.snd.val : ℝ)).Contains _ at hcont
    rw [AffineLineR2.contains_nonvert_iff] at hcont
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (uv.fst.val : ℝ)),
      (Nat.cast_lt.mpr uv.snd.isLt : (uv.snd.val : ℝ) < ((a * b : ℕ) : ℝ)),
      (Nat.cast_le.mpr (Nat.le_add_right _ _) :
        ((a * b : ℕ) : ℝ) ≤ ((a * b + (i.val - 2 * a ^ 2 * b) : ℕ) : ℝ))]
  have hline_card_eq : ∀ j : Fin (a * b ^ 2),
      (Finset.univ.filter fun i : Fin n => (lineR2 j).Contains (ptEmb i)).card = a := by
    intro j
    have hbij : (Finset.univ.filter fun i : Fin n => (lineR2 j).Contains (ptR2 i)).card =
        ((elekesRectPoints a b).filter fun p => (lineR2 j).Contains p).card := by
      refine Finset.card_bij (fun i _ => ptR2 i) ?_ (fun _ _ _ _ h => hptR2_inj h) ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        have hlt : i.val < 2 * a ^ 2 * b := by
          by_contra hge
          exact hpad_miss i j hge hi.right
        refine ⟨?_, hi.right⟩
        rw [← map_elekesRectPointsEmb a b]
        dsimp only [ptR2]
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        exact Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩
      · intro p hp
        rw [Finset.mem_filter, ← map_elekesRectPointsEmb a b] at hp
        rcases Finset.mem_map.mp hp.left with ⟨idx, _, rfl⟩
        let i : Fin n := ⟨idx.val, lt_of_lt_of_le idx.isLt hcore_le⟩
        have hpt : ptR2 i = elekesRectPointsEmb a b idx := by
          dsimp only [ptR2, i]
          rw [dite_eq_left_of_eq_true (eq_true idx.isLt)]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt.symm ▸ hp.right⟩, hpt⟩
    exact hbij.trans (elekesRect_line_card a b <| by
      rw [← map_elekesRectLinesEmb a b]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hm_le : a * b ^ 2 ≤ n ^ 2 :=
    calc a * b ^ 2 = 1 * (a * b ^ 2) := (one_mul _).symm
      _ ≤ 4 * a ^ 3 * (a * b ^ 2) :=
        Nat.mul_le_mul_right _ (by have := Nat.one_le_pow 3 a ha_pos; omega)
      _ = (2 * a ^ 2 * b) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hcore_le 2
  have hnonempty : ∀ j : Fin (a * b ^ 2), ∃ i : Fin n, (lineR2 j).Contains (ptEmb i) := fun j =>
    let ⟨i, hi⟩ := Finset.card_pos.mp
      ((hline_card_eq j).symm ▸ Nat.lt_of_lt_of_le Nat.zero_lt_one ha_pos)
    ⟨i, (Finset.mem_filter.mp hi).2⟩
  refine ⟨ptEmb, a * b ^ 2, lineR2, hm_le, hnonempty, ?_⟩
  intro s cells queries hq_bound hcomp
  let P : Fin n ↪ Fin 2 → ℝ := ⟨fun i => toR2Vec (ptR2 i), toR2Vec_injective.comp hptR2_inj⟩
  let H : Fin (a * b ^ 2) ↪ AffineHyperplane 2 :=
    ⟨fun j => (lineR2 j).toHyperplane, AffineLineR2.toHyperplane_injective.comp lineR2.injective⟩
  have hcontains : ∀ (j : Fin (a * b ^ 2)) (i : Fin n),
      (H j).Contains (P i) ↔ (lineR2 j).Contains (ptEmb i) :=
    fun j i => AffineLineR2.toHyperplane_contains_iff (lineR2 j) (ptR2 i)
  have hinc_bound : SatisfiesIncidenceBound (Finset.univ.map P) (Finset.univ.map H)
      (2 / 3 : ℝ) (2 / 3 : ℝ) 4 := by
    have hP_img : Finset.univ.map P = (Finset.univ.image ptR2).image toR2Vec := by
      rw [Finset.image_image, Finset.map_eq_image]
      rfl
    have hH_img : Finset.univ.map H =
        (Finset.univ.image lineR2).image AffineLineR2.toHyperplane := by
      rw [Finset.image_image, Finset.map_eq_image]
      rfl
    rw [hP_img, hH_img]
    exact satisfiesIncidenceBound_r2_of_szemerediTrotter _ _
  have hline_card_H : ∀ j : Fin (a * b ^ 2),
      (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)).card = a := fun j => by
    simpa only [hcontains] using hline_card_eq j
  have hinc_eq : incidenceIdxCount P H = a ^ 2 * b ^ 2 := by
    unfold incidenceIdxCount
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    have h1 : ∑ j : Fin (a * b ^ 2), ∑ i : Fin n, (if (H j).Contains (P i) then 1 else 0) =
        ∑ _j : Fin (a * b ^ 2), a :=
      Finset.sum_congr rfl fun j _ => by rw [← Finset.card_filter, hline_card_H j]
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have htrade := hyperplaneSemigroupRange_tradeoff_of_incidenceBound (B := a)
    (by norm_num : (2 / 3 : ℝ) < 1) (by norm_num : (2 / 3 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) hinc_bound (fun j => (hline_card_H j).le) cells queries
    (fun j => by simpa only [hcontains] using hcomp j)
  rw [hinc_eq] at htrade
  have hmax : max (4 * (4 : ℝ)) ((2 * (4 : ℝ)) ^ (1 / (1 - (2 / 3 : ℝ)))) = 512 := by
    rw [show (1 / (1 - (2 / 3 : ℝ))) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hmax] at htrade
  have hsum_q : ∑ j : Fin (a * b ^ 2), (queries j).program.cost SumOfTerms.termCost ≤
      a * b ^ 2 * q :=
    (Finset.sum_le_sum fun j _ => hq_bound j).trans (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have hineq_nat : a ^ 2 * b ^ 2 ≤ 16 * a * s + 512 * (a * b ^ 2 * q) := by
    exact_mod_cast (by linarith [Nat.cast_le (α := ℝ).mpr hsum_q] :
      ((a ^ 2 * b ^ 2 : ℕ) : ℝ) ≤ 16 * (a : ℝ) * (s : ℝ) + 512 * ((a * b ^ 2 * q : ℕ) : ℝ))
  have hhalf : 512 * (a * b ^ 2 * q) * 2 = a ^ 2 * b ^ 2 :=
    show 512 * (1024 * q * b ^ 2 * q) * 2 = (1024 * q) ^ 2 * b ^ 2 by ring
  have hab2_le : a * b ^ 2 ≤ 32 * s :=
    Nat.le_of_mul_le_mul_left (by nlinarith : a * (a * b ^ 2) ≤ a * (32 * s)) (by omega)
  calc n ^ 2 ≤ (4 * a ^ 2 * b) ^ 2 := Nat.pow_le_pow_left hn_le 2
    _ = 16 * a ^ 3 * (a * b ^ 2) := by ring
    _ ≤ 16 * a ^ 3 * (32 * s) := Nat.mul_le_mul_left _ hab2_le
    _ = 512 * 1024 ^ 3 * s * q ^ 3 :=
      show 16 * (1024 * q) ^ 3 * (32 * s) = 512 * 1024 ^ 3 * s * q ^ 3 by ring

/-! ### Section 2: Unbounded-depth canonical `Monotone` OR-circuit lower bound (`andCost = 0`) -/

/-- Any connected edge set `E` on a finite set `V` satisfies `V.card - 1 ≤ E.card`, proved via
Mathlib's spanning-tree extraction (`SimpleGraph.Connected.exists_isTree_le` and
`SimpleGraph.IsTree.card_edgeFinset`). -/
private theorem card_sub_one_le_of_connected {α : Type*}
    (V : Finset α) (E : Finset (α × α))
    (hconn : ∀ x ∈ V, ∀ y ∈ V, Relation.EqvGen (fun a b => (a, b) ∈ E) x y) :
    V.card - 1 ≤ E.card := by
  classical
  by_cases hV : V = ∅
  · simp [hV]
  · obtain ⟨x₀, hx₀⟩ := Finset.ne_empty_iff_nonempty.mp hV
    let W : Finset α := V ∪ E.image Prod.fst ∪ E.image Prod.snd
    have hV_sub_W : V ⊆ W := Finset.subset_union_left.trans Finset.subset_union_left
    have hfst_W : ∀ {a b : α}, (a, b) ∈ E → a ∈ W := fun {a b} h =>
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), h, rfl⟩))
    have hsnd_W : ∀ {a b : α}, (a, b) ∈ E → b ∈ W := fun {a b} h =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), h, rfl⟩)
    have hEqv_W : ∀ {a b : α}, Relation.EqvGen (fun u v => (u, v) ∈ E) a b →
        a = b ∨ (a ∈ W ∧ b ∈ W) := by
      intro a b h
      induction h with
      | rel u v huv => exact Or.inr ⟨hfst_W huv, hsnd_W huv⟩
      | refl _ => exact Or.inl rfl
      | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
      | trans _ _ _ _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨ha, hb⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨_, hc⟩
          · exact Or.inr ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hc⟩
    -- Build the induced simple graph on `W` and extract a spanning tree of `x₀`'s component
    let G : SimpleGraph ↥W := SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ E
    have hreach : ∀ {a b : α}, Relation.EqvGen (fun u v => (u, v) ∈ E) a b →
        ∀ (ha : a ∈ W) (hb : b ∈ W), G.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b h
      induction h with
      | rel u v huv =>
        intro hu hv
        by_cases heq : u = v
        · subst heq
          exact SimpleGraph.Reachable.rfl
        · exact SimpleGraph.Adj.reachable ⟨fun hsub => heq (congrArg Subtype.val hsub), Or.inl huv⟩
      | refl _ =>
        intro _ _
        exact SimpleGraph.Reachable.rfl
      | symm _ _ _ ih =>
        intro hu hv
        exact (ih hv hu).symm
      | trans _ v _ h1 _ ih1 ih2 =>
        intro hu hw
        have hv : v ∈ W := by
          rcases hEqv_W h1 with rfl | ⟨_, hv⟩
          · exact hu
          · exact hv
        exact (ih1 hu hv).trans (ih2 hv hw)
    let comp := G.connectedComponentMk ⟨x₀, hV_sub_W hx₀⟩
    obtain ⟨T, hTG, hT⟩ := comp.connected_toSimpleGraph.exists_isTree_le
    have hV_le_comp : V.card ≤ Fintype.card ↥comp := by
      have hinj : Function.Injective (fun y : ↥V =>
          (⟨⟨y.val, hV_sub_W y.prop⟩,
            SimpleGraph.ConnectedComponent.sound (hreach (hconn x₀ hx₀ y.val y.prop)
              (hV_sub_W hx₀) (hV_sub_W y.prop)).symm⟩ : ↥comp)) := fun _ _ h =>
        Subtype.ext (congrArg (fun z : ↥comp => z.val.val) h)
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
    have hT_le_E : T.edgeFinset.card ≤ E.card := by
      let f : Sym2 ↥comp → Sym2 α := Sym2.map fun u => u.val.val
      have hf_inj : Function.Injective f :=
        Sym2.map.injective (Subtype.val_injective.comp Subtype.val_injective)
      have hsub : T.edgeFinset.image f ⊆ E.image fun ab => s(ab.fst, ab.snd) := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e, heT, rfl⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadjG : G.Adj u.val v.val := hTG (SimpleGraph.mem_edgeFinset.mp heT)
          rcases hadjG.right with huv | hvu
          · exact Finset.mem_image.mpr ⟨(u.val.val, v.val.val), huv, rfl⟩
          · exact Finset.mem_image.mpr ⟨(v.val.val, u.val.val), hvu, Sym2.eq_swap⟩
      calc T.edgeFinset.card
          = (T.edgeFinset.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (E.image fun ab => s(ab.fst, ab.snd)).card := Finset.card_le_card hsub
        _ ≤ E.card := Finset.card_image_le
    have htree_card := hT.card_edgeFinset
    omega

section MonotoneOr

variable {n : ℕ}

/-- Singleton support of wire `w` in a monotone program `p`: inputs `i` that make `w` true on
basis vector `e_i`. -/
private def wireSupport {g : ℕ} (p : Program Monotone.signature n g) (w : Wire n g) :
    Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n =>
    p.trace Monotone.interpretation (fun i' => decide (i' = i)) w = true

/-- Set of `.or` gates of support size `≥ 2` reachable from wire `w` in an AND-free monotone
program `p`. -/
private def bigOrGates {g : ℕ} :
    (p : Program Monotone.signature n g) → Wire n g → Finset (Fin g)
  | .empty, .input _ => ∅
  | .empty, .gate k => Fin.elim0 k
  | .gate _ _, .input _ => ∅
  | .gate p line, .gate k =>
      Fin.lastCases
        (match line.op, line.wires with
          | .or, wires =>
              if 2 ≤ (wireSupport (p.gate line) (.gate (Fin.last _))).card then
                insert (Fin.last _)
                  ((bigOrGates p (wires 0)).image Fin.castSucc ∪
                    (bigOrGates p (wires 1)).image Fin.castSucc)
              else ∅
          | _, _ => ∅)
        (fun k' => (bigOrGates p (.gate k')).image Fin.castSucc)
        k

variable {g : ℕ}

private theorem wireSupport_input (p : Program Monotone.signature n g) (i : Fin n) :
    wireSupport p (.input i) = {i} := by
  ext x
  simp [wireSupport, Program.trace_input, eq_comm]

private theorem wireSupport_gate_castSucc (p : Program Monotone.signature n g)
    (line : Line Monotone.signature n g) (w : Wire n g) :
    wireSupport (p.gate line) w.castSucc = wireSupport p w := by
  ext i
  simp [wireSupport, Program.trace_gate_castSucc]

private theorem wireSupport_gate_castSucc_idx (p : Program Monotone.signature n g)
    (line : Line Monotone.signature n g) (k : Fin g) :
    wireSupport (p.gate line) (.gate k.castSucc) = wireSupport p (.gate k) :=
  wireSupport_gate_castSucc p line (.gate k)

private theorem trace_zero_false_and_support_or (p : Program Monotone.signature n g)
    (line : Line Monotone.signature n g) (hop : line.op = .or)
    (hzero : (p.gate line).trace Monotone.interpretation (fun _ => false)
        (.gate (Fin.last g)) = false) :
    p.trace Monotone.interpretation (fun _ => false) (line.wires (hop ▸ 0)) = false ∧
    p.trace Monotone.interpretation (fun _ => false) (line.wires (hop ▸ 1)) = false ∧
    wireSupport (p.gate line) (.gate (Fin.last g)) =
      wireSupport p (line.wires (hop ▸ 0)) ∪ wireSupport p (line.wires (hop ▸ 1)) := by
  cases line with
  | mk op wires =>
    dsimp only at hop hzero ⊢
    subst hop
    rw [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval] at hzero
    simp only [Monotone.interpretation_or, Function.comp_apply, Bool.or_eq_false_iff] at hzero
    refine ⟨hzero.left, hzero.right, ?_⟩
    ext i
    simp only [Finset.mem_union, wireSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval]
    simp [Monotone.interpretation_or, Program.trace]

/-- Global edge assignment for each gate `k : Fin g` of a monotone program `p`: if gate `k` is an
`.or` gate whose two input wires both have nonempty singleton support, assign one connecting edge
between them; otherwise `∅`. -/
private noncomputable def gateEdge (p : Program Monotone.signature n g) (k : Fin g) :
    Finset (Fin n × Fin n) :=
  open scoped Classical in
  match (p.lines k).op, (p.lines k).wires with
  | .or, wires =>
      if h0 : (wireSupport p (wires 0)).Nonempty then
        if h1 : (wireSupport p (wires 1)).Nonempty then
          {(h0.choose, h1.choose)}
        else ∅
      else ∅
  | _, _ => ∅

private theorem card_gateEdge_le_one (p : Program Monotone.signature n g) (k : Fin g) :
    (gateEdge p k).card ≤ 1 := by
  classical
  unfold gateEdge
  cases hL : p.lines k with
  | mk op wires =>
    cases op with
    | const _ | and => exact Nat.zero_le _
    | or =>
      dsimp only
      split_ifs <;> simp

private theorem gateEdge_gate_last_or (p : Program Monotone.signature n g)
    (wires : Fin 2 → Wire n g)
    (h0 : (wireSupport p (wires 0)).Nonempty)
    (h1 : (wireSupport p (wires 1)).Nonempty) :
    ∃ x ∈ wireSupport p (wires 0), ∃ y ∈ wireSupport p (wires 1),
      (x, y) ∈ gateEdge (p.gate ⟨.or, wires⟩) (Fin.last g) := by
  classical
  unfold gateEdge
  have hline : (p.gate ⟨.or, wires⟩).lines (Fin.last g) =
      (⟨Monotone.Op.or, wires⟩ : Line Monotone.signature n g).mapWires Wire.castSucc :=
    Program.lines_gate_last p ⟨.or, wires⟩
  rw [hline]
  dsimp only [Line.mapWires, Function.comp_apply]
  have h0' : (wireSupport (p.gate ⟨.or, wires⟩) (wires 0).castSucc).Nonempty := by
    rwa [wireSupport_gate_castSucc]
  have h1' : (wireSupport (p.gate ⟨.or, wires⟩) (wires 1).castSucc).Nonempty := by
    rwa [wireSupport_gate_castSucc]
  rw [dite_eq_left_of_eq_true (eq_true h0'), dite_eq_left_of_eq_true (eq_true h1')]
  refine ⟨h0'.choose, ?_, h1'.choose, ?_, Finset.mem_singleton_self _⟩
  · rw [← wireSupport_gate_castSucc p ⟨.or, wires⟩]
    exact h0'.choose_spec
  · rw [← wireSupport_gate_castSucc p ⟨.or, wires⟩]
    exact h1'.choose_spec

private theorem gateEdge_gate_castSucc (p : Program Monotone.signature n g)
    (line : Line Monotone.signature n g) (k : Fin g) :
    gateEdge (p.gate line) k.castSucc = gateEdge p k := by
  classical
  unfold gateEdge
  have hline : (p.gate line).lines k.castSucc = (p.lines k).mapWires Wire.castSucc :=
    Program.lines_gate_castSucc p line k
  cases hL : p.lines k with
  | mk op wires =>
    rw [hline, hL]
    dsimp only [Line.mapWires]
    cases op with
    | const _ | and => rfl
    | or =>
      simp only [Function.comp_apply, wireSupport_gate_castSucc]

private theorem eqvGen_mono_finset {α : Type*} {E₁ E₂ : Finset (α × α)} (hsub : E₁ ⊆ E₂)
    {x y : α} (h : Relation.EqvGen (fun a b => (a, b) ∈ E₁) x y) :
    Relation.EqvGen (fun a b => (a, b) ∈ E₂) x y :=
  Relation.EqvGen.mono (fun _ _ hab => hsub hab) _ _ h

/-- Key structural invariant of `bigOrGates` for any AND-free monotone program `p` and any wire
`w` evaluating to `false` on the all-`false` input:
1. Every gate `k ∈ bigOrGates p w` is an `.or` gate with `2 ≤ (wireSupport p (.gate k)).card`
   and `wireSupport p (.gate k) ⊆ wireSupport p w`.
2. `wireSupport p w` is connected under the global edge set `(bigOrGates p w).biUnion (gateEdge p)`
   (which has cardinality at most `(bigOrGates p w).card`). -/
private theorem bigOrGates_spec (p : Program Monotone.signature n g)
    (hand : p.cost Monotone.andCost = 0) :
    ∀ (w : Wire n g),
      p.trace Monotone.interpretation (fun _ => false) w = false →
      (∀ k ∈ bigOrGates p w,
        (p.lines k).op = .or ∧
        2 ≤ (wireSupport p (.gate k)).card ∧
        wireSupport p (.gate k) ⊆ wireSupport p w) ∧
      ∀ x ∈ wireSupport p w, ∀ y ∈ wireSupport p w,
        Relation.EqvGen (fun a b => (a, b) ∈ (bigOrGates p w).biUnion (gateEdge p)) x y := by
  induction p with
  | empty =>
    intro w _
    cases w with
    | input i =>
      refine ⟨fun k hk => absurd hk (Finset.notMem_empty k), ?_⟩
      intro x hx y hy
      rw [wireSupport_input, Finset.mem_singleton] at hx hy
      rw [hx, hy]
      exact Relation.EqvGen.refl _
    | gate k => exact Fin.elim0 k
  | gate p line ih =>
    rw [Program.cost_gate] at hand
    have hand_p : p.cost Monotone.andCost = 0 := by omega
    have hand_line : Monotone.andCost line.op = 0 := by omega
    intro w hzero
    cases w with
    | input i =>
      refine ⟨fun k hk => absurd hk (Finset.notMem_empty k), ?_⟩
      intro x hx y hy
      rw [wireSupport_input, Finset.mem_singleton] at hx hy
      rw [hx, hy]
      exact Relation.EqvGen.refl _
    | gate k =>
      cases k using Fin.lastCases with
      | cast k' =>
        have hzero' : p.trace Monotone.interpretation (fun _ => false) (.gate k') = false := by
          simpa [Program.trace_gate_castSucc] using hzero
        obtain ⟨hspec, hconn⟩ := ih hand_p (.gate k') hzero'
        have hws := wireSupport_gate_castSucc_idx p line k'
        have hbiU : (bigOrGates (p.gate line) (.gate k'.castSucc)).biUnion
              (gateEdge (p.gate line)) =
            (bigOrGates p (.gate k')).biUnion (gateEdge p) := by
          ext e
          simp [bigOrGates, gateEdge_gate_castSucc]
        refine ⟨?_, ?_⟩
        · intro idx hidx
          simp only [bigOrGates, Fin.lastCases_castSucc, Finset.mem_image] at hidx
          rcases hidx with ⟨j, hj, rfl⟩
          obtain ⟨hop, h2, hsub⟩ := hspec j hj
          refine ⟨by simpa [Program.lines_gate_castSucc] using hop,
            by rwa [wireSupport_gate_castSucc_idx p line j], ?_⟩
          rw [hws, wireSupport_gate_castSucc_idx p line j]
          exact hsub
        · rw [hws, hbiU]
          exact hconn
      | last =>
        cases line with
        | mk op wires =>
          cases op with
          | and =>
            simp [Monotone.andCost_and] at hand_line
          | const b =>
            cases b with
            | true =>
              simp [Program.trace, Program.eval_gate_last, Line.eval] at hzero
            | false =>
              have hws0 : wireSupport (p.gate ⟨.const false, wires⟩) (.gate (Fin.last _)) = ∅ := by
                ext i
                simp [wireSupport, Program.trace, Program.eval_gate_last, Line.eval]
              refine ⟨fun k hk => by simp [bigOrGates] at hk, ?_⟩
              intro x hx
              rw [hws0] at hx
              exact absurd hx (Finset.notMem_empty x)
          | or =>
            obtain ⟨hz0, hz1, hws_eq⟩ :=
              trace_zero_false_and_support_or p ⟨.or, wires⟩ rfl hzero
            by_cases hbig : 2 ≤ (wireSupport (p.gate ⟨.or, wires⟩) (.gate (Fin.last _))).card
            · obtain ⟨hspec0, hconn0⟩ := ih hand_p (wires 0) hz0
              obtain ⟨hspec1, hconn1⟩ := ih hand_p (wires 1) hz1
              have hbig_eq : bigOrGates (p.gate ⟨.or, wires⟩) (.gate (Fin.last _)) =
                  insert (Fin.last _)
                    ((bigOrGates p (wires 0)).image Fin.castSucc ∪
                      (bigOrGates p (wires 1)).image Fin.castSucc) := by
                simp [bigOrGates, hbig]
              refine ⟨?_, ?_⟩
              · -- Gate specification for the new `.or` gate and both sub-cones
                intro idx hidx
                rw [hbig_eq, Finset.mem_insert] at hidx
                rcases hidx with rfl | hmem
                · refine ⟨by simp [Program.lines_gate_last], hbig, Finset.Subset.rfl⟩
                · rcases Finset.mem_union.mp hmem with h0 | h1
                  · rcases Finset.mem_image.mp h0 with ⟨j, hj, rfl⟩
                    obtain ⟨hop, h2, hsub⟩ := hspec0 j hj
                    refine ⟨by simpa [Program.lines_gate_castSucc] using hop,
                      by rwa [wireSupport_gate_castSucc_idx p _ j], ?_⟩
                    rw [wireSupport_gate_castSucc_idx p _ j, hws_eq]
                    exact hsub.trans Finset.subset_union_left
                  · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
                    obtain ⟨hop, h2, hsub⟩ := hspec1 j hj
                    refine ⟨by simpa [Program.lines_gate_castSucc] using hop,
                      by rwa [wireSupport_gate_castSucc_idx p _ j], ?_⟩
                    rw [wireSupport_gate_castSucc_idx p _ j, hws_eq]
                    exact hsub.trans Finset.subset_union_right
              · -- Connectivity across the two child supports bridged by `gateEdge` at `Fin.last _`
                classical
                set E := (bigOrGates (p.gate ⟨.or, wires⟩) (.gate (Fin.last _))).biUnion
                  (gateEdge (p.gate ⟨.or, wires⟩))
                have hE0_sub : (bigOrGates p (wires 0)).biUnion (gateEdge p) ⊆ E := by
                  intro e he
                  rcases Finset.mem_biUnion.mp he with ⟨j, hj, hej⟩
                  refine Finset.mem_biUnion.mpr ⟨j.castSucc, ?_, ?_⟩
                  · rw [hbig_eq]
                    exact Finset.mem_insert_of_mem
                      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
                  · rwa [gateEdge_gate_castSucc]
                have hE1_sub : (bigOrGates p (wires 1)).biUnion (gateEdge p) ⊆ E := by
                  intro e he
                  rcases Finset.mem_biUnion.mp he with ⟨j, hj, hej⟩
                  refine Finset.mem_biUnion.mpr ⟨j.castSucc, ?_, ?_⟩
                  · rw [hbig_eq]
                    exact Finset.mem_insert_of_mem
                      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
                  · rwa [gateEdge_gate_castSucc]
                have hElast_sub : gateEdge (p.gate ⟨.or, wires⟩) (Fin.last _) ⊆ E := fun _ he =>
                  Finset.mem_biUnion.mpr ⟨Fin.last _, hbig_eq ▸ Finset.mem_insert_self _ _, he⟩
                intro x hx y hy
                rw [hws_eq, Finset.mem_union] at hx hy
                rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
                · exact eqvGen_mono_finset hE0_sub (hconn0 x hx0 y hy0)
                · obtain ⟨c0, hc0, c1, hc1, hce⟩ :=
                    gateEdge_gate_last_or p wires ⟨x, hx0⟩ ⟨y, hy1⟩
                  exact Relation.EqvGen.trans _ _ _
                    (eqvGen_mono_finset hE0_sub (hconn0 x hx0 c0 hc0))
                    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (hElast_sub hce))
                      (eqvGen_mono_finset hE1_sub (hconn1 c1 hc1 y hy1)))
                · obtain ⟨c0, hc0, c1, hc1, hce⟩ :=
                    gateEdge_gate_last_or p wires ⟨y, hy0⟩ ⟨x, hx1⟩
                  exact Relation.EqvGen.trans _ _ _
                    (eqvGen_mono_finset hE1_sub (hconn1 x hx1 c1 hc1))
                    (Relation.EqvGen.trans _ _ _
                      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hElast_sub hce)))
                      (eqvGen_mono_finset hE0_sub (hconn0 c0 hc0 y hy0)))
                · exact eqvGen_mono_finset hE1_sub (hconn1 x hx1 y hy1)
            · have hle1 : (wireSupport (p.gate ⟨.or, wires⟩) (.gate (Fin.last _))).card ≤ 1 := by
                omega
              refine ⟨fun k hk => by simp [bigOrGates, hbig] at hk, ?_⟩
              intro x hx y hy
              rw [Finset.card_le_one.mp hle1 x hx y hy]
              exact Relation.EqvGen.refl _

end MonotoneOr

/-- **Unbounded-Depth `Monotone` OR-Circuit Lower Bound for any `K_{2,2}`-Free Matrix**
(`andCost = 0`): for any `K_{2,2}`-free Boolean matrix `A : Fin n → Fin m → Prop` (no two distinct
outputs share two distinct inputs), every unbounded-depth canonical monotone circuit
`c : Circuit Monotone.signature n m` with `c.program.cost Monotone.andCost = 0` computing
`x ↦ (⋁_{i : A i j} x i)` satisfies
`(∑ j, |{i | A i j}|) - m ≤ c.program.cost Monotone.orCost`.
The `andCost = 0` hypothesis restricts to OR-only (rectifier) monotone circuits in the
Nechiporuk–Jukna framework ([Nechiporuk1970]; [JuknaSergeev2013], §3.3, Theorem 3.9, pp. 32–33;
see also `CslibFrontier/Computability/Circuit/Rectifier/Basic.lean` for rectifier-circuit `OR(A)`
lower bounds). -/
theorem monotone_orCost_ge_of_k22Free {n m : ℕ} (A : Fin n → Fin m → Prop)
    (hK22 : ∀ i₁ i₂ : Fin n, ∀ j₁ j₂ : Fin m,
      i₁ ≠ i₂ → j₁ ≠ j₂ → A i₁ j₁ → A i₁ j₂ → A i₂ j₁ → ¬ A i₂ j₂)
    (c : Circuit Monotone.signature n m)
    (hand : c.program.cost Monotone.andCost = 0)
    (hcomp : c.Computes Monotone.interpretation
      (fun x j => open scoped Classical in decide (∃ i : Fin n, A i j ∧ x i = true))) :
    (open scoped Classical in ∑ j : Fin m, (Finset.univ.filter fun i : Fin n => A i j).card) - m ≤
      c.program.cost Monotone.orCost := by
  classical
  let N : Fin m → Finset (Fin n) := fun j => Finset.univ.filter fun i : Fin n => A i j
  have hzero : ∀ j : Fin m,
      c.program.trace Monotone.interpretation (fun _ => false) (c.outputs j) = false := by
    intro j
    have hev := congrFun (hcomp (fun _ => false)) j
    simpa [Circuit.eval] using hev
  have hsup : ∀ j : Fin m, wireSupport c.program (c.outputs j) = N j := by
    intro j
    ext i
    simp only [wireSupport, N, Finset.mem_filter, Finset.mem_univ, true_and]
    have hev := congrFun (hcomp (fun i' => decide (i' = i))) j
    simp only [Circuit.eval, Function.comp_apply] at hev
    rw [hev, decide_eq_true_eq]
    constructor
    · rintro ⟨i', hA, hi'⟩
      rw [decide_eq_true_eq] at hi'
      subst hi'
      exact hA
    · intro hA
      exact ⟨i, hA, by simp⟩
  -- Phase 1: Each output `j` requires at least `|N j| - 1` big OR gates
  have hcard_j : ∀ j : Fin m, (N j).card - 1 ≤ (bigOrGates c.program (c.outputs j)).card := by
    intro j
    obtain ⟨_, hEconn⟩ := bigOrGates_spec c.program hand (c.outputs j) (hzero j)
    rw [hsup j] at hEconn
    have hEcard : ((bigOrGates c.program (c.outputs j)).biUnion (gateEdge c.program)).card ≤
        (bigOrGates c.program (c.outputs j)).card := by
      calc ((bigOrGates c.program (c.outputs j)).biUnion (gateEdge c.program)).card
          ≤ ∑ k ∈ bigOrGates c.program (c.outputs j), (gateEdge c.program k).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ bigOrGates c.program (c.outputs j), 1 :=
            Finset.sum_le_sum fun k _ => card_gateEdge_le_one c.program k
        _ = (bigOrGates c.program (c.outputs j)).card := by simp
    exact (card_sub_one_le_of_connected (N j) _ hEconn).trans hEcard
  -- Phase 2: `K_{2,2}`-freeness makes big OR cones pairwise disjoint across outputs `j₁ ≠ j₂`
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun j => bigOrGates c.program (c.outputs j)) := by
    intro j₁ _ j₂ _ hjne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨_, h2, hsub1⟩ := (bigOrGates_spec c.program hand (c.outputs j₁) (hzero j₁)).left k hk1
    obtain ⟨_, _, hsub2⟩ := (bigOrGates_spec c.program hand (c.outputs j₂) (hzero j₂)).left k hk2
    rw [hsup j₁] at hsub1
    rw [hsup j₂] at hsub2
    obtain ⟨i₁, hi₁, i₂, hi₂, hine⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (wireSupport c.program (.gate k)).card)
    exact hK22 i₁ i₂ j₁ j₂ hine hjne
      (Finset.mem_filter.mp (hsub1 hi₁)).right
      (Finset.mem_filter.mp (hsub2 hi₁)).right
      (Finset.mem_filter.mp (hsub1 hi₂)).right
      (Finset.mem_filter.mp (hsub2 hi₂)).right
  have hsub_or : (Finset.univ.biUnion fun j : Fin m => bigOrGates c.program (c.outputs j)) ⊆
      Finset.univ.filter fun k : Fin c.size => (c.program.lines k).op = .or := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨j, _, hkj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
      ((bigOrGates_spec c.program hand (c.outputs j) (hzero j)).left k hkj).left⟩
  have hor_eq : (Finset.univ.filter fun k : Fin c.size => (c.program.lines k).op = .or).card =
      c.program.cost Monotone.orCost := by
    rw [Program.cost_eq_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases (c.program.lines k).op <;> simp
  have hsum_sub : (∑ j : Fin m, (N j).card) - m ≤ ∑ j : Fin m, ((N j).card - 1) := by
    rw [Nat.sub_le_iff_le_add]
    calc ∑ j : Fin m, (N j).card
        ≤ ∑ j : Fin m, (((N j).card - 1) + 1) := Finset.sum_le_sum fun j _ => by omega
      _ = (∑ j : Fin m, ((N j).card - 1)) + m := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
  calc (∑ j : Fin m, (N j).card) - m
      ≤ ∑ j : Fin m, ((N j).card - 1) := hsum_sub
    _ ≤ ∑ j : Fin m, (bigOrGates c.program (c.outputs j)).card :=
        Finset.sum_le_sum fun j _ => hcard_j j
    _ = (Finset.univ.biUnion fun j : Fin m => bigOrGates c.program (c.outputs j)).card :=
        (Finset.card_biUnion (by simpa using hdisj)).symm
    _ ≤ (Finset.univ.filter fun k : Fin c.size => (c.program.lines k).op = .or).card :=
        Finset.card_le_card hsub_or
    _ = c.program.cost Monotone.orCost := hor_eq

/-- **Unbounded-Depth Canonical `Monotone` OR-Circuit Lower Bound for Point–Line Incidences**
(`andCost = 0`): for every injective point set `P : Fin n ↪ ℝ × ℝ` and line set
`L : Fin m ↪ AffineLineR2`, every AND-free monotone circuit computing the point–line incidence
disjunctions uses at least `incidenceCount (univ.map P) (univ.map L) - m` OR gates. -/
theorem monotone_orCost_ge_incidence_sub_lines {n m : ℕ}
    (P : Fin n ↪ ℝ × ℝ) (L : Fin m ↪ AffineLineR2)
    (c : Circuit Monotone.signature n m)
    (hand : c.program.cost Monotone.andCost = 0)
    (hcomp : c.Computes Monotone.interpretation
      (fun x j => open scoped Classical in
        decide (∃ i : Fin n, (L j).Contains (P i) ∧ x i = true))) :
    incidenceCount (Finset.univ.map P) (Finset.univ.map L) - m ≤
      c.program.cost Monotone.orCost := by
  classical
  have hK22 : ∀ i₁ i₂ : Fin n, ∀ j₁ j₂ : Fin m,
      i₁ ≠ i₂ → j₁ ≠ j₂ → (L j₁).Contains (P i₁) → (L j₂).Contains (P i₁) →
      (L j₁).Contains (P i₂) → ¬ (L j₂).Contains (P i₂) := by
    intro i₁ i₂ j₁ j₂ hine hjne h11 h12 h21 h22
    have hpne : P i₁ ≠ P i₂ := fun h => hine (P.injective h)
    have hleq := affineLineR2_eq_of_contains_two hpne h11 h21 h12 h22
    exact hjne (L.injective hleq)
  have hlb := monotone_orCost_ge_of_k22Free (fun i j => (L j).Contains (P i)) hK22 c hand hcomp
  have hinc_eq : incidenceCount (Finset.univ.map P) (Finset.univ.map L) =
      ∑ j : Fin m, (Finset.univ.filter fun i : Fin n => (L j).Contains (P i)).card := by
    rw [incidenceCount_eq_sum_lines, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm
    refine Finset.card_bij (fun i _ => P i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi.right⟩
    · intro _ _ _ _ h
      exact P.injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases Finset.mem_map.mp hp.left with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp.right⟩, rfl⟩
  rwa [hinc_eq]

/-- **Unconditional `Ω(n^(4/3))` Unbounded-Depth `Monotone` OR-Circuit Lower Bound** on
`elekesLattice` (`n = 2 * k ^ 3`, `m = k ^ 3`, `k ^ 4 - k ^ 3 ≤ orCost`). -/
theorem monotone_orCost_ge_elekes (k : ℕ) :
    ∃ (P : Fin (2 * k ^ 3) ↪ ℝ × ℝ) (L : Fin (k ^ 3) ↪ AffineLineR2),
      Finset.univ.map P = elekesLatticePoints k ∧
      Finset.univ.map L = elekesLatticeLines k ∧
      ∀ (c : Circuit Monotone.signature (2 * k ^ 3) (k ^ 3)),
        c.program.cost Monotone.andCost = 0 →
        c.Computes Monotone.interpretation
          (fun x j => open scoped Classical in
            decide (∃ i : Fin (2 * k ^ 3), (L j).Contains (P i) ∧ x i = true)) →
        k ^ 4 - k ^ 3 ≤ c.program.cost Monotone.orCost := by
  let eP : Fin (2 * k ^ 3) ≃ Fin (2 * k ^ 2 * k) := finCongr (by ring)
  let eL : Fin (k ^ 3) ≃ Fin (k * k ^ 2) := finCongr (by ring)
  let P : Fin (2 * k ^ 3) ↪ ℝ × ℝ := eP.toEmbedding.trans (elekesRectPointsEmb k k)
  let L : Fin (k ^ 3) ↪ AffineLineR2 := eL.toEmbedding.trans (elekesRectLinesEmb k k)
  have hPmap : Finset.univ.map P = elekesLatticePoints k := by
    rw [elekesLatticePoints, ← map_elekesRectPointsEmb k k]
    ext p
    simp [P, eP.exists_congr_left]
  have hLmap : Finset.univ.map L = elekesLatticeLines k := by
    rw [elekesLatticeLines, ← map_elekesRectLinesEmb k k]
    ext ℓ
    simp [L, eL.exists_congr_left]
  refine ⟨P, L, hPmap, hLmap, fun c hand hcomp => ?_⟩
  have hlb := monotone_orCost_ge_incidence_sub_lines P L c hand hcomp
  rw [hPmap, hLmap, (elekesLattice_incidenceCount_eq k).left] at hlb
  exact hlb

end Cslib.Incidence
