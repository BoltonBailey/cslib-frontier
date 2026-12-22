/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Pebbling.Clause
public import CslibFrontier.Computability.Pebbling.Reversible
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Communication.Lifting.ProtocolRank
import CslibFrontier.Computability.Communication.Lifting.RankGap
import CslibFrontier.Computability.Pebbling.DegreeGap

/-!
# Lifting the reversible pebbling price

The table gadget uses one of sixteen indices at each vertex. The same rank bound applies
to protocols and to span programs. Complementing the table locally switches the polynomial
basis to the complemented variables used in the pebbling degree gap.
-/

public section

namespace Cslib.Pebbling

open Communication Communication.Lifting

universe u

variable {V : Type u} [Finite V] [DecidableEq V] {G : Digraph V} {t : V} {d : ℕ}

/-- A rank witness over every field for lifted pebbling clause search. The two maps
repeat rows and columns, and each clause has its own low-rank completion. -/
theorem exists_pebbling_rank_gap (F : Type*) [Field F]
    (hne : ¬ ReversiblePebblable G (d - 1) t) :
    ∃ (A : Type u) (_ : Fintype A) (x : A → V → Fin 16) (y : A → V → Fin 16 → Bool)
      (M : Matrix A A F) (N : Option V → Matrix A A F) (r : ℕ),
      (∀ a b i, PebblingClause G t (fun v => y b v (x a v)) i → M a b = N i a b) ∧
      (∀ i, (N i).rank ≤ r) ∧ ∀ k : ℕ, M.rank ≤ k * r → 2 ^ (d / 4) ≤ 6 * k := by
  let := Fintype.ofFinite V
  obtain ⟨c, e, hc, he, hv⟩ := exists_pebblingClause_degree_gap F hne
  obtain ⟨A, hA, x, y, M, N, r, hm, hn, hgap⟩ := exists_rank_gap c e hc he
  refine ⟨A, hA, x, fun b v u => !(y b v u), M, N, r, ?_, hn, hgap⟩
  intro a b i hi
  apply hm
  simpa only [evalMultilinear, show ∀ z : Bool, (if !z then (0 : F) else 1) =
    (if z then 1 else 0) by intro z; cases z <;> rfl] using
    hv (fun v => !(y b v (x a v))) i hi

/-- A deterministic protocol for pebbling with a four-bit index and a sixteen-bit
table needs depth linear in the reversible visiting price. -/
theorem le_depth_of_pebblingClause (hne : ¬ ReversiblePebblable G (d - 1) t)
    (p : Protocol (V → Fin 16) (V → Fin 16 → Bool) (Option V))
    (hp : ∀ x y, PebblingClause G t (fun v => y v (x v)) (p.run x y)) :
    d ≤ 4 * p.depth + 15 := by
  obtain ⟨A, hA, x, y, M, N, r, hm, hn, hgap⟩ := exists_pebbling_rank_gap ℚ hne
  have h := hgap p.leafCount
    (p.rank_le_leafCount_mul x y M N (fun a b => hm a b _ (hp _ _)) hn)
  have hpow : 2 ^ (d / 4) ≤ 2 ^ (3 + p.depth) := by
    rw [pow_add]
    exact h.trans (Nat.mul_le_mul (by decide) p.leafCount_le_two_pow_depth)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

end Cslib.Pebbling
