/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.RealProtocol
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Lifting.ComparisonSplit
import CslibFrontier.Computability.Communication.Lifting.PromiseBudget
import CslibFrontier.Computability.Communication.Lifting.Representatives
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import CslibFrontier.Computability.Communication.Announce

/-!
# Simulating comparisons by bits for index lifting

Each four-bit index is represented by an eight-bit word. In every pair of bits, one
bit recovers the corresponding original bit after a fixed XOR shift. The other bit
can be chosen freely, so Alice may discard some representatives of her input to
settle a comparison. Bob translates each table using the same selector and shift.

The original simulation below first implements this choice for a general Boolean
cube with paired coordinates. The length of the initial message grows only
logarithmically in the number of pairs.

## Main result

* `exists_index_protocol` converts a comparison tree on 256-entry tables to a bit
  protocol on 16-entry tables. For each input the result comes from some run on
  the larger tables with exactly the same string of lookup bits.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.Logic.PL.StabbingPlanes

variable {ι Y I : Type*} [Fintype ι]

private theorem exists_pair_protocol (p : RealProtocol (ι × Bool → Bool) Y I) :
    ∃ q : Protocol (ι → Bool) ((ι → Bool) → (ι × Bool → Bool) → Y) I,
      q.depth ≤ Nat.clog 2 (Fintype.card ι + 1) + 768 * p.depth ∧
      ∀ b y, ∃ (s : ι → Bool) (x a : ι × Bool → Bool),
        (∀ i, a (i, s i) = (x (i, s i) ^^ b i)) ∧ p.run a (y s x) = q.run b y := by
  classical
  by_cases h : p.depth = 0
  · obtain ⟨z, rfl⟩ : ∃ z, p = .output z := by
      cases p with
      | output z => exact ⟨z, rfl⟩
      | query => simp [RealProtocol.depth] at h
    exact ⟨.output z, Nat.zero_le _, fun b _ =>
      ⟨fun _ => false, fun _ => false, fun p => b p.1, by simp, rfl⟩⟩
  let c := p.depth
  let j := 384 * c
  let X := (ι × Bool → Bool) × Fin (2 ^ j)
  let P := p.comap (fun a : X => a.1) id
  have hc : P.depth ≤ c := (p.depth_comap _ _).trans_le le_rfl
  have hj : 2 ^ j ∣ #(univ : Finset X) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.dvd_mul_left _ _
  obtain ⟨L, q, hsize, hL, hdepth, hrun⟩ := exists_comparison_split P hc univ hj
  simp only [card_univ] at hL
  have hbudget := seed_budget (c := c) (Nat.pos_of_ne_zero h) hsize
  have hhalf := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 4 by norm_num)
      (show 0 ≤ (L.card : ℝ) by positivity)) (by positivity)).trans hbudget
  obtain ⟨s, x, hseed⟩ := exists_representatives L hL (by positivity) hhalf
  choose i hi using hseed
  let Q (r : Fin (Fintype.card ι + 1)) :=
    q.comap (fun b => reps (s r) (x r) b j)
      (fun y : (ι → Bool) → (ι × Bool → Bool) → Y => y (s r) (x r))
  obtain ⟨R, hR, hr⟩ := Protocol.exists_aliceSelect i Q (d := 2 * j)
    (fun _ => by simpa only [Q, Protocol.depth_comap] using hdepth)
  refine ⟨R, ?_, fun b y => ?_⟩
  · simpa only [Fintype.card_fin, j, c, ← Nat.mul_assoc] using hR
  · obtain ⟨T, _, _, hT, ht⟩ := hrun _ (subset_univ _) (hi b).1 (hi b).2
      (y (s (i b)) (x (i b)))
    obtain ⟨a, ha⟩ := card_pos.mp hT
    obtain ⟨hrep, hmem⟩ := mem_inter.mp ha
    refine ⟨s (i b), x (i b), a.1, (mem_filter.mp hrep).2, ?_⟩
    rw [hr]
    simpa only [Q, Protocol.run_comap, P, RealProtocol.run_comap, id_eq] using ht a hmem


/-- Eight-bit table address, grouped as four pairs of bits. -/
abbrev IndexAddress := Fin 4 × Bool → Bool

/-- A depth-`c` comparison protocol on 256-entry tables can be simulated on 16-entry
tables by a bit protocol using at most `768 * c` bits plus a selector index.
The bit protocol reports an answer from a run with the same logical lookup bits. -/
theorem exists_index_protocol
    (p : RealProtocol (ι → IndexAddress) (ι → IndexAddress → Bool) I) :
    ∃ q : Protocol (ι → Fin 16) (ι → Fin 16 → Bool) I,
      q.depth ≤ Nat.clog 2 (4 * Fintype.card ι + 1) + 768 * p.depth ∧
      ∀ x y, ∃ (a : ι → IndexAddress) (b : ι → IndexAddress → Bool),
        (∀ i, b i (a i) = y i (x i)) ∧ p.run a b = q.run x y := by
  let e : (Fin 4 → Bool) ≃ Fin 16 := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; decide)
  let pack (a : (ι × Fin 4) × Bool → Bool) (i : ι) : IndexAddress :=
    fun r => a ((i, r.1), r.2)
  let bits (x : ι → Fin 16) (v : ι × Fin 4) := e.symm (x v.1) v.2
  let table (y : ι → Fin 16 → Bool) (s : ι × Fin 4 → Bool)
      (w : (ι × Fin 4) × Bool → Bool) (i : ι) (v : IndexAddress) :=
    y i (e fun j => w ((i, j), s (i, j)) ^^ v (j, s (i, j)))
  obtain ⟨q, hd, hq⟩ := exists_pair_protocol (p.comap pack id)
  refine ⟨q.comap bits table, ?_, fun x y => ?_⟩
  · rw [Protocol.depth_comap]
    rwa [RealProtocol.depth_comap, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] at hd
  · obtain ⟨s, w, a, ha, hr⟩ := hq (bits x) (table y)
    refine ⟨pack a, table y s w, fun i => ?_, ?_⟩
    · have h : (fun j => w ((i, j), s (i, j)) ^^ pack a i (j, s (i, j))) =
          e.symm (x i) := by
        funext j
        simp [pack, ha, bits]
      unfold table
      rw [h, e.apply_symm_apply]
    · simpa only [Protocol.run_comap, RealProtocol.run_comap, id_eq] using hr

end Cslib.Communication.Lifting
