/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.RangeAvoidance
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation

/-!
# Uniform stretching-family characterization of `APEPP`

Every uniform polynomial-time stretching family `F : α × List Bool → List Bool` mapping
`{0, 1} ^ (n a)` into `{0, 1} ^ (m a)` with unary-computable widths `n a < m a` compiles via
`Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily_exact` into admitted
`Cslib.Complexity.RangeAvoidanceInstance` values in polynomial time, preserving exact input/output
widths `n a` and `m a` and carrying an explicit polynomial circuit-size bound `p(|enc a|)`.

Consequently, every uniform polynomial-time stretching family `avoidRel n m F` search-reduces
(preserving witnesses identically) to `RangeAvoidance` and therefore belongs to `APEPP`. Conversely,
pulling `RangeAvoidance` back along a search reduction via `SearchReducible.exists_reindex` yields a
uniform polynomial-time stretching family on the same instance type `α`, giving an exact
characterization of `APEPP` (`Cslib.Complexity.mem_APEPP_iff_exists_uniformStretchingFamily`).

## Main results

* `Cslib.Complexity.exists_uniformRangeAvoidanceInstances`: polynomial-time compilation of uniform
  stretching families into admitted `RangeAvoidanceInstance` values with exact widths `n a`, `m a`,
  an explicit polynomial gate-count bound, and exact evaluation agreement on `{0, 1} ^ (n a)`.
* `Cslib.Complexity.avoidRel_searchReducible_RangeAvoidance`: witness-preserving search reduction
  from any uniform polynomial-time stretching family `avoidRel n m F` to `RangeAvoidance`.
* `Cslib.Complexity.avoidRel_mem_APEPP`: every uniform polynomial-time stretching family belongs to
  `APEPP`.
* `Cslib.Complexity.mem_APEPP_iff_exists_uniformStretchingFamily`: exact characterization of `APEPP`
  as search problems search-reducible on the same instance type to uniform polynomial-time
  stretching families.

## References

* [R. Kleinberg, O. Korten, D. Mitropolsky, C. Papadimitriou, *Total Functions in the Polynomial
  Hierarchy*][KleinbergKortenMitropolskyPapadimitriou2021]
* [O. Korten, *The Hardest Explicit Construction*, Section 2][Korten2021]
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-- Compile a uniform polynomial-time stretching family `F : {0, 1} ^ (n a) → {0, 1} ^ (m a)`
(with `n a < m a` and exact output width `m a`) into admitted `RangeAvoidanceInstance` values in
polynomial time, preserving exact input/output widths `n a` and `m a`, admitting an explicit
polynomial circuit-size bound `p(|enc a|)`, and agreeing with `F` on every `n a`-bit input. -/
theorem exists_uniformRangeAvoidanceInstances {n m : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hstretch : ∀ a, n a < m a)
    (hlen : ∀ a u, u.length = n a → (F (a, u)).length = m a) :
    ∃ (f : α → RangeAvoidanceInstance) (p : Polynomial ℕ),
      ComputableInPolyTime f enc encRangeAvoidance ∧
      (∀ a, (f a).val.inputLen = n a) ∧
      (∀ a, (f a).val.outputLen = m a) ∧
      (∀ a, (f a).toCircuit.size ≤ p.eval (enc a).length) ∧
      ∀ a u, u.length = n a →
        evalCircuitCode (f a).val.outputLen (f a).val.code u = F (a, u) := by
  obtain ⟨circuits, p, hcode, hsize, hsem⟩ :=
    CircuitValue.exists_uniformCircuitFamily_exact hn hm hF hlen
  let f : α → RangeAvoidanceInstance := fun a =>
    RangeAvoidanceInstance.ofCircuit (hstretch a) (circuits a)
  have hdata : ComputableInPolyTime
      (fun a => RangeAvoidanceData.mk (n a) (m a) (circuits a).code)
      enc encRangeAvoidanceData := by
    fun_prop
  have hf : ComputableInPolyTime f enc encRangeAvoidance :=
    hdata.of_enc_eq fun _ => rfl
  refine ⟨f, p, hf, fun _ => rfl, fun _ => rfl, fun a => ?_, fun a u hu => ?_⟩
  · simpa only [f, RangeAvoidanceInstance.toCircuit_ofCircuit] using hsize a
  · change evalCircuitCode (m a) (circuits a).code u = F (a, u)
    rw [evalCircuitCode, hsem a u hu, padBits_of_length_eq (hlen a u hu)]

/-- Every uniform polynomial-time stretching family `avoidRel n m F` search-reduces to
`RangeAvoidance`, preserving witnesses identically. -/
theorem avoidRel_searchReducible_RangeAvoidance {n m : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hstretch : ∀ a, n a < m a)
    (hlen : ∀ a u, u.length = n a → (F (a, u)).length = m a) :
    SearchReducible enc encRangeAvoidance (avoidRel n m F) RangeAvoidance := by
  obtain ⟨f, _, hf, hin, hout, -, hsem⟩ :=
    exists_uniformRangeAvoidanceInstances hn hm hF hstretch hlen
  refine SearchReducible.of_isTotalSearch isTotalSearch_RangeAvoidance hf (.snd enc encBits)
    fun a y hy => ?_
  dsimp only [RangeAvoidance, avoidRel] at hy
  refine ⟨hout a ▸ hy.1, fun u hu => ?_⟩
  have hne := hy.2 u (hin a ▸ hu)
  rwa [hsem a u hu] at hne

/-- Every uniform polynomial-time stretching family belongs to `APEPP`. -/
theorem avoidRel_mem_APEPP {n m : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hstretch : ∀ a, n a < m a)
    (hlen : ∀ a u, u.length = n a → (F (a, u)).length = m a) :
    avoidRel n m F ∈ APEPP enc :=
  avoidRel_searchReducible_RangeAvoidance hn hm hF hstretch hlen

/-- **Uniform stretching-family characterization of `APEPP`**: a search problem `R` on `(α, enc)`
belongs to `APEPP enc` if and only if it polynomial-time search-reduces (on the same instance type
`α`) to `avoidRel n m F` for some uniform polynomial-time stretching family
`F : α × List Bool → List Bool` with unary-computable widths `n a < m a` and exact output length
`m a` on `{0, 1} ^ (n a)`. -/
theorem mem_APEPP_iff_exists_uniformStretchingFamily {R : α → List Bool → Prop} :
    R ∈ APEPP enc ↔
      ∃ (n m : α → ℕ) (F : α × List Bool → List Bool),
        ComputableInPolyTime n enc encUnary ∧
        ComputableInPolyTime m enc encUnary ∧
        ComputableInPolyTime F (encPair enc encBits) encBits ∧
        (∀ a, n a < m a) ∧
        (∀ a u, u.length = n a → (F (a, u)).length = m a) ∧
        SearchReducible enc enc R (avoidRel n m F) := by
  constructor
  · intro hR
    obtain ⟨f, hf, hred⟩ := hR.exists_reindex
    refine ⟨fun a => (f a).val.inputLen, fun a => (f a).val.outputLen,
      fun p => evalCircuitCode (f p.1).val.outputLen (f p.1).val.code p.2,
      by fun_prop, by fun_prop, by fun_prop, fun a => (f a).property.1,
      fun a _ _ => length_evalCircuitCode _ _ _, hred⟩
  · rintro ⟨n, m, F, hn, hm, hF, hstretch, hlen, hred⟩
    exact hred.trans (avoidRel_searchReducible_RangeAvoidance hn hm hF hstretch hlen)

end Cslib.Complexity
