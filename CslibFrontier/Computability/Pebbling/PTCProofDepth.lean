/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Pebbling.LiftedCNF
public import CslibFrontier.Computability.Pebbling.PaulTarjanCeloni
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Computability.Pebbling.Resolution
import CslibFrontier.Computability.Pebbling.ReversiblePTC
import Mathlib.Tactic.Ring

/-!
# Proof depth on the Paul–Tarjan–Celoni family

The index lift of the pebbling clauses has eight address bits and 256 table bits
per vertex. Since in-degree is at most two, each lifted clause has at most 27
literals. Both the number of clauses and the length of a Resolution refutation
are bounded linearly in the number of variables.

For parameter `k ≥ 32` the real communication depth, Stabbing Planes depth and
binary semantic Cutting Planes depth all satisfy `N ≤ 2^37 * ⌊log₂ N⌋ * depth`,
where `N` is the size of the variable type. The bound absorbs the cost of finding
a false clause at a Stabbing Planes leaf. The graphs are the noncomputably chosen
family from `PaulTarjanCeloni`.
-/

public section

namespace Cslib.Pebbling

open Communication.Lifting Logic.PL Logic.PL.StabbingPlanes

/-- The binary index lift of the pebbling clauses of the distinguished-target graph. -/
@[expose] noncomputable def ptcLiftedCNF (k : ℕ) : CNF (liftedVar (ptcSize k) 8) :=
  liftedCNF (pebblingCNF (ptcSinkDAG k) (ptcSink k) (Equiv.refl _)) 8

/-- There are exactly 264 variables per vertex. -/
theorem card_ptcLiftedVar (k : ℕ) :
    Fintype.card (liftedVar (ptcSize k) 8) = ptcSize k * 264 := by
  simp [liftedVar, ← Nat.mul_add]

/-- The lifted formulas are unsatisfiable, with linear length and constant width. -/
theorem ptcLiftedCNF_bounds (k : ℕ) :
    ¬(ptcLiftedCNF k).Satisfiable ∧
    (ptcLiftedCNF k).length ≤ (ptcSize k + 1) * 2 ^ 24 ∧
    ∀ c ∈ ptcLiftedCNF k, c.length ≤ 27 := by
  refine ⟨not_satisfiable_lifted_pebblingCNF _ _ _ (wellFounded_ptcSinkDAG k) 8,
    length_lifted_pebblingCNF_le _ _ _ (ncard_pred_ptcSinkDAG_le_two k) 8, ?_⟩
  exact fun _ hc => length_mem_lifted_pebblingCNF_le _ _ _ (ncard_pred_ptcSinkDAG_le_two k) hc

/-- Local Resolution derives a contradiction in a linear number of lines. -/
theorem refutableInSize_ptcLiftedCNF (k : ℕ) :
    (ptcLiftedCNF k).RefutableInSize ((ptcSize k + 1) * 2 ^ 793) := by
  rw [show 793 = (2 + 1) * (8 + 2 ^ 8) + 1 by decide]
  exact refutableInSize_lifted_pebblingCNF _ _ _ (wellFounded_ptcSinkDAG k)
    (ncard_pred_ptcSinkDAG_le_two k) 8

private theorem ptc_clog {k : ℕ} (hk : 8 ≤ k) :
    Nat.clog 2 (ptcLiftedCNF k).length ≤ 9 + k + k + 24 := by
  apply Nat.clog_le_of_le_pow
  refine (ptcLiftedCNF_bounds k).2.1.trans ?_
  have hs : ptcSize k + 1 ≤ 488 * k * 2 ^ k := ptcSize_lt hk
  rw [pow_add 2 (9 + k + k), pow_add 2 (9 + k), pow_add 2 9]
  exact Nat.mul_le_mul_right _ (hs.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (by decide : 488 ≤ 2 ^ 9) Nat.lt_two_pow_self.le)))

private theorem ptc_clog_le_pow {k : ℕ} (hk : 32 ≤ k) :
    Nat.clog 2 (ptcLiftedCNF k).length ≤ 2 ^ (k - 22) := by
  refine (ptc_clog (by omega : 8 ≤ k)).trans ?_
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [show k + 1 - 22 = k - 22 + 1 by omega, pow_succ]
    omega

private theorem ptc_depth_bound {k h : ℕ} (hk : 32 ≤ k)
    (hb : 2 ^ (k - 8) ≤ 3100 * (h + Nat.clog 2 (ptcLiftedCNF k).length) + 15) :
    Fintype.card (liftedVar (ptcSize k) 8) ≤
      2 ^ 37 * Nat.log 2 (Fintype.card (liftedVar (ptcSize k) 8)) * h := by
  have hk₀ : 8 ≤ k := by omega
  have hd : 2 ^ (k - 20) ≤ h := by
    have hc := ptc_clog_le_pow hk
    rw [show k - 8 = k - 22 + 14 by omega, pow_add] at hb
    rw [show k - 20 = k - 22 + 2 by omega, pow_add]
    omega
  rw [card_ptcLiftedVar]
  have hl : k ≤ Nat.log 2 (ptcSize k * 264) :=
    Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_right (by decide) (by omega : k ≤ k + 8)).trans
        ((two_pow_add_eight_le_ptcSize hk₀).trans (Nat.le_mul_of_pos_right _ (by decide))))
  have hp : 2 ^ k = 2 ^ (k - 20) * 2 ^ 20 := by rw [← pow_add, show k - 20 + 20 = k by omega]
  calc
    ptcSize k * 264 ≤ 488 * k * 2 ^ k * 264 := Nat.mul_le_mul_right _ (ptcSize_lt hk₀).le
    _ = (488 * 264 * 2 ^ 20) * k * 2 ^ (k - 20) := by rw [hp]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by decide) hl) hd

variable {k : ℕ}

/-- Real communication depth for clause search with the address/table partition. -/
theorem le_real_depth_ptcLiftedCNF (hk : 32 ≤ k)
    (p : RealProtocol (Fin (ptcSize k) × Fin 8 → Bool) (Fin (ptcSize k) × Fin (2 ^ 8) → Bool)
      (Clause (liftedVar (ptcSize k) 8)))
    (hp : p.Solves (SearchCNF (ptcLiftedCNF k)) Set.univ Set.univ) :
    Fintype.card (liftedVar (ptcSize k) 8) ≤
      2 ^ 37 * Nat.log 2 (Fintype.card (liftedVar (ptcSize k) 8)) * p.depth := by
  apply ptc_depth_bound hk
  have := le_real_depth_of_lifted_pebblingCNF (d := 2 ^ (k - 8)) (e := Equiv.refl _)
    (not_reversiblePebblable_ptcSink (by omega : 8 ≤ k)) p hp
  omega

/-- Stabbing Planes depth on the lifted family, absorbing the leaf search cost. -/
theorem le_sp_depth_ptcLiftedCNF (hk : 32 ≤ k) (T : StabbingPlanes.Tree (ptcLiftedCNF k) []) :
    Fintype.card (liftedVar (ptcSize k) 8) ≤
      2 ^ 37 * Nat.log 2 (Fintype.card (liftedVar (ptcSize k) 8)) * T.depth := by
  apply ptc_depth_bound hk
  exact le_sp_depth_of_lifted_pebblingCNF (d := 2 ^ (k - 8)) (e := Equiv.refl _)
    (not_reversiblePebblable_ptcSink (by omega : 8 ≤ k)) T

/-- Binary semantic Cutting Planes depth on the lifted family, for unbounded weights. -/
theorem le_semanticCP_depth_ptcLiftedCNF (hk : 32 ≤ k)
    {s : ℕ} {D : Fin s → Set (liftedVar (ptcSize k) 8 → Bool)}
    {depth : Fin s → ℕ} {j : Fin s}
    (h : IsSemanticDerivationAtDepth
      ((fun J : Ineq (liftedVar (ptcSize k) 8) => {σ | J.Holds σ}) ''
        (ptcLiftedCNF k).toIneqs) D depth)
    (he : ∀ i, ∃ J : Ineq (liftedVar (ptcSize k) 8), D i = {σ | J.Holds σ}) (hj : D j = ∅) :
    Fintype.card (liftedVar (ptcSize k) 8) ≤
      2 ^ 37 * Nat.log 2 (Fintype.card (liftedVar (ptcSize k) 8)) * depth j := by
  apply ptc_depth_bound hk
  have := le_semanticCP_depth_of_lifted_pebblingCNF (d := 2 ^ (k - 8)) (e := Equiv.refl _)
    (not_reversiblePebblable_ptcSink (by omega : 8 ≤ k)) h he hj
  omega

end Cslib.Pebbling
