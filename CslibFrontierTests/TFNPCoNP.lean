/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.TFNP.CoNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Client tests for `CslibFrontier.Computability.Complexity.Classes.TFNP.CoNP`

Verifies non-vacuous instantiations of `AdaptiveSearchReduction` and the `TFNP` → `NP ∩ coNP` /
`NP = coNP` barrier theorems on concrete total search relations.
-/

public section

namespace CslibFrontierTests.TFNPCoNP

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

-- Concrete total search relation accepting the 1-bit copy `[b]` of a Boolean input `b`.
def echoTotalRel (b : Bool) (w : List Bool) : Prop :=
  w = [b]

theorem echoTotalRel_mem_TFNP : echoTotalRel ∈ TFNP encBool := by
  refine ⟨mem_FNP.mpr ⟨⟨Polynomial.C 1, fun _ _ h => by simp [echoTotalRel] at h; simp [h]⟩,
    fun p => decide (p.2 = [p.1]), ?_, fun _ _ => by simp [echoTotalRel]⟩,
    fun b => ⟨[b], rfl⟩⟩
  fun_prop

-- Concrete non-vacuous 2-step `AdaptiveSearchReduction` deciding `{true} : Set Bool` using
-- `echoTotalRel`, verifying that `AdaptiveSearchReduction` is satisfiable with nontrivial rounds.
noncomputable def twoStepBoolReduction :
    AdaptiveSearchReduction encBool encBool ({true} : Set Bool) echoTotalRel where
  steps := Polynomial.C 2
  stateBound := Polynomial.C 2
  init := fun _ => []
  query := fun p => p.1
  update := fun p => p.1.2.take 1 ++ p.2.take 1
  finish := fun p => p.2.headD false
  init_polyTime := const []
  query_polyTime := fst encBool encBits
  update_polyTime := by fun_prop
  finish_polyTime := by fun_prop
  init_length_le := fun _ => by simp
  update_length_le := fun _ _ _ _ _ => by simp; omega
  correct := fun a ws hlen htr => by
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hlen
    have h0 : w0 = [a] := by simpa [echoTotalRel] using htr 0 (by simp)
    have h1 : w1 = [a] := by simpa [echoTotalRel] using htr 1 (by simp)
    subst h0 h1
    cases a <;> simp [replayState]

theorem test_adaptive_twoStep :
    ({true} : Set Bool) ∈ NP encBool ∧ ({true} : Set Bool) ∈ coNP encBool :=
  twoStepBoolReduction.mem_NP_inter_coNP echoTotalRel_mem_TFNP

theorem test_single_query :
    ({true} : Set Bool) ∈ NP encBool ∧ ({true} : Set Bool) ∈ coNP encBool :=
  mem_NP_inter_coNP_of_total_search_decides echoTotalRel_mem_TFNP
    ComputableInPolyTime.id'
    (by fun_prop : ComputableInPolyTime (fun p : Bool × List Bool => p.2.headD false)
      (encPair encBool encBits) encBool)
    (fun a w hw => by
      have hw' : w = [a] := hw
      subst hw'
      cases a <;> simp)

theorem test_forall_rel : ({true} : Set Bool) ∈ coNP encBool :=
  mem_coNP_of_forall_rel_iff echoTotalRel_mem_TFNP.1
    ComputableInPolyTime.id'
    (by fun_prop : ComputableInPolyTime (fun p : Bool × List Bool => p.2.headD false)
      (encPair encBool encBits) encBool)
    (fun a => by
      constructor
      · intro ha w hw
        have hw' : w = [a] := hw
        subst hw'
        cases a <;> simp at ha ⊢
      · intro h
        have := h [a] rfl
        cases a <;> simp at this ⊢)

end CslibFrontierTests.TFNPCoNP
