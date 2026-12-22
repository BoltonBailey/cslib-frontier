/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.ComparisonSimulation
public import CslibFrontier.Computability.Communication.Lifting.Multilinear
public import Mathlib.Algebra.Field.Defs
import CslibFrontier.Computability.Communication.Lifting.DegreeDuality
import CslibFrontier.Computability.Communication.Lifting.DegreePower
import CslibFrontier.Computability.Communication.Lifting.ProtocolPower
import CslibFrontier.Computability.Communication.Lifting.ProtocolRank
import CslibFrontier.Computability.Communication.Lifting.RankGap

/-!
# Constant-size lifting of Boolean-cube Nullstellensatz degree to real communication

A comparison tree for index lifting with 256-entry tables gives a polynomial partition
of unity over **any field**. For clause search the degree of such a partition is exactly
the functional Nullstellensatz degree on the Boolean cube.

The comparison simulation has a logarithmic overhead in the number of variables. We pay
it only once by simulating many independent copies at the same time. The full-degree
witness and its local restrictions multiply across copies. This avoids a direct-sum
assumption on communication complexity. No coefficient or clause-width bound is used.
-/

public section

namespace Cslib.Communication.Lifting

open Cslib.Logic.PL.StabbingPlanes

variable {ι I : Type*} [Fintype ι]

/-- Over any field, a gap of `d` between a full-degree polynomial and its local
representatives forces at least `d / 3072` comparisons. -/
theorem le_real_depth_of_degree_gap {F : Type*} [Field F] {d : ℕ}
    (r : (ι → Bool) → I → Prop) (c : Finset ι → F) (e : I → Finset ι → F)
    (hc : c Finset.univ ≠ 0) (he : ∀ i S, Fintype.card ι < S.card + d → e i S = 0)
    (hr : ∀ z i, r z i → evalMultilinear c z = evalMultilinear (e i) z)
    (p : RealProtocol (ι → IndexAddress) (ι → IndexAddress → Bool) I)
    (hp : ∀ x y, r (fun j => y j (x j)) (p.run x y)) : d ≤ 3072 * p.depth := by
  classical
  apply le_mul_of_repeated_bound (n := Fintype.card ι)
  intro k
  obtain ⟨q, hq, hv⟩ := exists_repeated_protocol r p hp k
  obtain ⟨P, hP, hrun⟩ := exists_index_protocol q
  obtain ⟨c', e', hc', he', hr'⟩ := exists_degree_gap_power k c e r hc he hr
  obtain ⟨A, hA, x, y, M, N, t, hMN, hN, hgap⟩ := exists_rank_gap c' e' hc' he'
  have hle : M.rank ≤ P.leafCount * t := by
    apply P.rank_le_leafCount_mul x y M N _ hN
    intro a b
    apply hMN
    apply hr'
    obtain ⟨u, v, heq, hres⟩ := hrun (x a) (y b)
    rw [← hres]
    intro l
    simpa only [heq] using hv u v l
  have hpow : 2 ^ (k * d / 4) ≤ 2 ^ (3 + P.depth) := by
    rw [pow_add]
    exact (hgap _ hle).trans (Nat.mul_le_mul (by decide) P.leafCount_le_two_pow_depth)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  rw [Fintype.card_prod, Fintype.card_fin] at hP
  omega

/-- A real comparison protocol for the lookup lift of a relation gives one polynomial
per answer, supported on its valid inputs. Their sum is one everywhere and the degrees
are bounded by `3072` times the depth. Encode a promise by allowing all answers outside it. -/
theorem exists_partition_of_real_protocol (F : Type*) [Field F] [Fintype I]
    (r : (ι → Bool) → I → Prop)
    (p : RealProtocol (ι → IndexAddress) (ι → IndexAddress → Bool) I)
    (hp : ∀ x y, r (fun j => y j (x j)) (p.run x y)) :
    ∃ e : I → Finset ι → F, (∀ i S, 3072 * p.depth < S.card → e i S = 0) ∧
      (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  by_contra h
  obtain ⟨c, e, hc, he, hr⟩ :=
    exists_degree_gap_of_no_partition (d := 3072 * p.depth + 1) (r := r) (F := F) h
  exact Nat.not_succ_le_self _ (le_real_depth_of_degree_gap r c e hc he hr p hp)

end Cslib.Communication.Lifting
