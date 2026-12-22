/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.ComparisonSimulation
import CslibFrontier.Computability.Communication.Lifting.ClauseSupport

/-!
# Simulating real protocols for subcube search

An answer to a clause search fixes the bits in its support. Among the leaf labels of a
depth-`c` real protocol one can retain at most `c * 2 ^ c` coordinates, assigning constants
elsewhere that preclude every answer with support extending outside these coordinates.
This removes the input-length term in the simulation, independently of clause width.
Empty answer sets are allowed, as for tautological clauses.
-/

public section

namespace Cslib.Communication.Lifting

open Cslib.Logic.PL.StabbingPlanes

private theorem seed_index_cost {n c : ℕ} (h : n ≤ c * 2 ^ c) :
    Nat.clog 2 (4 * n + 1) ≤ 7 * c := by
  apply Nat.clog_le_of_le_pow
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul, Nat.le_zero] at h
    simp [h]
  have hlt : c * 2 ^ c < 2 ^ (c + c) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
  have hle : 2 ^ (2 + (c + c)) ≤ 2 ^ (7 * c) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at hle
  omega

/-- For any relation whose answer sets are subcubes, a comparison protocol for
eight-bit indexing gives a bit protocol for four-bit indexing. Here `S i` is the set
of bits determined by a valid answer `i`. Neither width nor input length occurs in
the cost. -/
theorem exists_protocol_of_subcube_search {ι I : Type*} [Finite ι]
    (r : (ι → Bool) → I → Prop) (S : I → Finset ι)
    (hr : ∀ i z z', r z i → (r z' i ↔ ∀ j ∈ S i, z' j = z j))
    (p : RealProtocol (ι → IndexAddress) (ι → IndexAddress → Bool) I)
    (hp : ∀ x y, r (fun j => y j (x j)) (p.run x y)) :
    ∃ q : Protocol (ι → Fin 16) (ι → Fin 16 → Bool) I,
      q.depth ≤ 775 * p.depth ∧ ∀ x y, r (fun j => y j (x j)) (q.run x y) := by
  classical
  let pat (i : I) := Classical.epsilon fun z => r z i
  obtain ⟨T, w, hT, hw⟩ := exists_small_support p.leafSet p.card_leafSet_le_two_pow_depth S pat
  let left (a : T → IndexAddress) (j : ι) := if h : j ∈ T then a ⟨j, h⟩ else fun _ => false
  let right (b : T → IndexAddress → Bool) (j : ι) :=
    if h : j ∈ T then b ⟨j, h⟩ else fun _ => w j
  obtain ⟨q, hq, hruns⟩ := exists_index_protocol (p.comap left right)
  let restrict {α : Type} (x : ι → α) (j : T) := x j
  refine ⟨q.comap restrict restrict, ?_, ?_⟩
  · rw [Protocol.depth_comap]
    rw [RealProtocol.depth_comap, Fintype.card_coe] at hq
    have := seed_index_cost hT
    omega
  intro x y
  rw [Protocol.run_comap]
  obtain ⟨a, b, hab, he⟩ := hruns (restrict x) (restrict y)
  rw [RealProtocol.run_comap] at he
  rw [← he]
  have hv := hp (left a) (right b)
  let i := p.run (left a) (right b)
  have hpat : r (pat i) i := Classical.epsilon_spec (show ∃ z, r z i from ⟨_, hv⟩)
  have hs : S i ⊆ T := by
    refine hw i (p.run_mem_leafSet _ _) fun j hj hnot => ?_
    have h := (hr i _ _ hpat).mp hv j hj
    simpa only [right, dite_eq_right hnot] using h
  refine (hr i _ _ hv).mpr fun j hj => ?_
  have hjT := hs hj
  simpa only [left, right, dite_eq_left hjT] using (hab ⟨j, hjT⟩).symm

end Cslib.Communication.Lifting
