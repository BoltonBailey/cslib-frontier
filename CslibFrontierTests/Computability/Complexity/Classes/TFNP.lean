/-
Copyright (c) 2026 Edward Lockhart, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TFNP.FactoringPPA
import CslibFrontier.Computability.Complexity.Classes.TFNP.FactoringPPP
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Lonely
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker

/-!
# TFNP Subclasses and Factoring Concrete Witnesses

Consolidated concrete witnesses for Factoring in PPA/PPP, Lonely, and Octahedral Tucker.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.FactoringPPA

open Cslib.Complexity Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.Classes.TFNP.FactoringPPA

/-- End-to-end check exercising `SqrtNegOneOrFactor ∈ PPA`, its totality on the Blum modulus
`21 = 3 * 7` (guaranteeing a witness encoding `3` or `7`) and on the prime `17 ≡ 1 [MOD 4]`
(guaranteeing `x < 17` with `(x ^ 2 + 1) % 17 = 0`), and the Levin reduction from
`NontrivialFactorRel` to `SqCongruenceRel`. -/
example :
    SqrtNegOneOrFactor ∈ PPA encNat ∧
      (∃ w, SqrtNegOneOrFactor 21 w ∧ (w = encNat 3 ∨ w = encNat 7)) ∧
      (∃ x : ℕ, x < 17 ∧ (x ^ 2 + 1) % 17 = 0) ∧
      SearchReducible encNat encNat NontrivialFactorRel SqCongruenceRel := by
  refine ⟨SqrtNegOneOrFactor_mem_PPA, ?_,
    exists_sq_add_one_mod_eq_zero_of_prime_mod_four_eq_one (by decide) rfl,
    NontrivialFactorRel_searchReducible_SqCongruenceRel⟩
  obtain ⟨w, hw⟩ := (PPA_subset_TFNP SqrtNegOneOrFactor_mem_PPA).2 (3 * 7)
  exact ⟨w, hw, SqrtNegOneOrFactor_factor_of_blum (by decide) (by decide) rfl rfl hw⟩

end CslibFrontierTests.Computability.Complexity.Classes.TFNP.FactoringPPA

end CslibFrontierTests.FactoringPPA

namespace CslibFrontierTests.FactoringPPP

open Cslib.Complexity Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.Classes.TFNP.FactoringPPP

/-- End-to-end check exercising `FactorOrOrderWitness ∈ PPP` on both residue classes modulo `4`:
* Blum modulus `21 = 3 * 7 ≡ 1 [MOD 4]` with base `g = 2` (`jacobiSym 2 21 = -1`), guaranteeing a
  `PPP` solution encoding `⟨true, 3⟩` or `⟨true, 7⟩`;
* good composite `15 = 3 * 5 ≡ 3 [MOD 4]` with base `g = 2` (`jacobiSym 2 15 = 1 ≠ -1 =
  jacobiSym (-1) 15`, `¬ IsSquare (2 : ZMod 15)`), guaranteeing a `PPP` solution encoding a proper
  divisor of `15`. -/
example :
    OrderMultipleOrFactor ∈ PPP encFactoringInstance ∧
      FactorOrOrderWitness ∈ PPP encFactoringInstance ∧
      (∃ w, FactorOrOrderWitness ⟨21, 2⟩ w ∧
        (w = encFactorOrderWitness ⟨true, 3⟩ ∨ w = encFactorOrderWitness ⟨true, 7⟩)) ∧
      (∃ w d, FactorOrOrderWitness ⟨15, 2⟩ w ∧
        w = encFactorOrderWitness ⟨true, d⟩ ∧ 1 < d ∧ d < 15 ∧ d ∣ 15) := by
  refine ⟨OrderMultipleOrFactor_mem_PPP, FactorOrOrderWitness_mem_PPP, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (PPP_subset_TFNP FactorOrOrderWitness_mem_PPP).2 ⟨3 * 7, 2⟩
    have hJ : jacobiSym (2 : ℤ) (3 * 7) = -1 := by
      rw [jacobiSym.mul_right, jacobiSym.at_two (by decide), jacobiSym.at_two (by decide)]; rfl
    exact ⟨w, hw, FactorOrOrderWitness_factor_of_blum_jacobi (by decide) (by decide) rfl rfl
      (by decide) (by decide) hJ hw⟩
  · obtain ⟨w, hw⟩ := (PPP_subset_TFNP FactorOrOrderWitness_mem_PPP).2 ⟨15, 2⟩
    have hJ : jacobiSym (2 : ℤ) 15 ≠ jacobiSym (-1 : ℤ) 15 := by
      rw [jacobiSym.at_two (by decide), jacobiSym.at_neg_one (by decide)]; decide
    obtain ⟨d, hd⟩ := FactorOrOrderWitness_factor_of_not_isSquare_neg_one
      (by decide) (by decide) (by decide) (by decide) hJ hw
    exact ⟨w, d, hw, hd⟩

/-- Boundary witnesses for `OrderMultipleOrFactor` and `FactorOrOrderWitness`:
* `OrderMultipleOrFactor ⟨7, 2⟩ (encNat 6)` accepts the non-minimal order multiple `6` (the exact
  order of `2` modulo `7` is `3`);
* `FactorOrOrderWitness ⟨21, 5⟩ (encFactorOrderWitness ⟨false, 3⟩)` admits a non-factor exponent
  witness (`5 ^ 3 ≡ -1 [MOD 21]`) even though both `-1` and `5` are quadratic nonresidues modulo
  `21`, because `jacobiSym 5 21 = 1 = jacobiSym (-1) 21` violates the Jacobi-inequality hypothesis
  of `FactorOrOrderWitness_factor_of_not_isSquare_neg_one`. -/
example :
    OrderMultipleOrFactor ⟨7, 2⟩ (encNat 6) ∧
      powMod 7 2 3 = 1 ∧
      FactorOrOrderWitness ⟨21, 5⟩ (encFactorOrderWitness ⟨false, 3⟩) ∧
      ¬ IsSquare (-1 : ZMod 21) ∧
      ¬ IsSquare (5 : ZMod 21) ∧
      jacobiSym ((5 : ℕ) : ℤ) 21 = jacobiSym (-1 : ℤ) 21 := by
  refine ⟨?_, by decide, ?_, by decide, by decide, ?_⟩
  · refine ⟨6, rfl, .inr ⟨by decide, by decide, by decide⟩⟩
  · refine ⟨⟨false, 3⟩, rfl, by decide, by decide, .inr (by decide)⟩
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide) (by decide),
      jacobiSym.mod_left, show ((21 : ℕ) : ℤ) % (5 : ℕ) = 1 by decide, jacobiSym.one_left,
      jacobiSym.at_neg_one (by decide)]
    rfl

end CslibFrontierTests.Computability.Complexity.Classes.TFNP.FactoringPPP

end CslibFrontierTests.FactoringPPP

namespace CslibFrontierTests.Lonely

open Cslib.Complexity

namespace CslibFrontierTests.Computability.Complexity.Classes.TFNP.Subclasses.Lonely

/-- End-to-end check exercising `Lonely_searchComplete`, `isTotalSearch_Lonely`, and `exists_lonely`
on the concrete `2`-bit coordinate-swap involution `[b₀, b₁] ↦ [b₁, b₀]` (which fixes `[false,
false]` and pairs `[false, true] ↔ [true, false]`, leaving `[true, true]` as the unique non-zero
lonely fixed point). -/
example :
    SearchComplete @PPA encLonely Lonely ∧ IsTotalSearch Lonely ∧
      ∃ u : List Bool, u = [true, true] ∧
        lonelyRel (fun _ : Unit => 2) (fun (_, v) => v.reverse) () u := by
  refine ⟨Lonely_searchComplete, isTotalSearch_Lonely, ?_⟩
  obtain ⟨u, hlen, hlon⟩ := exists_lonely (α := Unit) (n := fun _ => 2)
    (I := fun (_, v) => v.reverse) (a := ()) (by decide) (fun _ hv => by simp [hv])
  refine ⟨u, ?_, hlen, hlon⟩
  match u, hlen with
  | [b₀, b₁], _ =>
    cases b₀ <;> cases b₁
    · simp [isLonelyPartner, zeroVertex] at hlon
    · simp [isLonelyPartner, zeroVertex] at hlon
    · simp [isLonelyPartner, zeroVertex] at hlon
    · rfl

end CslibFrontierTests.Computability.Complexity.Classes.TFNP.Subclasses.Lonely

end CslibFrontierTests.Lonely

namespace CslibFrontierTests.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker

open Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

-- `encOctahedralTucker` preserves the encoded words of `encProd encUnary encCode`.
example (inst : OctahedralTuckerInstance) :
    encOctahedralTucker inst = encProd encUnary encCode (inst.dim, inst.circuit) :=
  rfl

-- Concrete sign-vector encoding, round-trip decoding, antipodality, and `label` on `dim = 0`.
example :
    let inst : OctahedralTuckerInstance := ⟨0, ([], [])⟩
    let vecPos : Fin 2 → Option Bool := ![some true, none]
    let vecNeg : Fin 2 → Option Bool := ![none, some false]
    let vecPosFlip : Fin 2 → Option Bool := ![some false, none]
    let vecBoth : Fin 2 → Option Bool := ![some true, some false]
    encodeSignVec 2 vecNeg = [false, false, true, false] ∧
      decodeSignVec 2 (encodeSignVec 2 vecBoth) 1 = some false ∧
      inst.label vecPos = 1 ∧
      inst.label vecPosFlip = -1 ∧
      inst.label vecNeg = -1 ∧
      inst.label vecBoth = 1 := by
  intro inst vecPos vecNeg vecPosFlip vecBoth
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [encodeSignVec_eq]
    decide
  · rw [congrFun (decodeSignVec_encodeSignVec 2 vecBoth) 1]
    rfl
  · simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq]
    decide
  · simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq]
    decide
  · simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq]
    decide
  · simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq]
    decide

private def dim0Inst : OctahedralTuckerInstance := ⟨0, ([], [])⟩
private def vecPos : Fin 2 → Option Bool := ![some true, none]
private def vecNeg : Fin 2 → Option Bool := ![none, some false]
private def vecBoth : Fin 2 → Option Bool := ![some true, some false]

private theorem decode_vecPos : decodeSignVec 2 [true, true, false, false] = vecPos := by
  funext i
  rw [decodeSignVec_eq]
  fin_cases i <;> decide

private theorem decode_vecNeg : decodeSignVec 2 [false, false, true, false] = vecNeg := by
  funext i
  rw [decodeSignVec_eq]
  fin_cases i <;> decide

private theorem decode_vecBoth : decodeSignVec 2 [true, true, true, false] = vecBoth := by
  funext i
  rw [decodeSignVec_eq]
  fin_cases i <;> decide

private theorem label_vecPos : dim0Inst.label vecPos = 1 := by
  simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq, dim0Inst, vecPos]
  decide

private theorem label_vecNeg : dim0Inst.label vecNeg = -1 := by
  simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq, dim0Inst, vecNeg]
  decide

private theorem label_vecBoth : dim0Inst.label vecBoth = 1 := by
  simp only [OctahedralTuckerInstance.label_eq, encodeSignVec_eq, dim0Inst, vecBoth]
  decide

-- Concrete valid solution (`vecNeg ≼ vecBoth`, labels `-1` and `1`).
example : OctahedralTucker dim0Inst [false, false, true, false, true, true, true, false] := by
  refine
    { length_eq := rfl
      fst_ne_zero := ?_
      snd_ne_zero := ?_
      fst_le_snd := ?_
      label_add_eq_zero := ?_ }
  · intro h
    have h1 := congrFun h 1
    change decodeSignVec 2 [false, false, true, false] 1 = none at h1
    rw [decode_vecNeg] at h1
    cases h1
  · intro h
    have h0 := congrFun h 0
    change decodeSignVec 2 [true, true, true, false] 0 = none at h0
    rw [decode_vecBoth] at h0
    cases h0
  · intro i hi
    change decodeSignVec 2 [false, false, true, false] i ≠ none at hi
    change decodeSignVec 2 [false, false, true, false] i =
      decodeSignVec 2 [true, true, true, false] i
    rw [decode_vecNeg] at hi ⊢
    rw [decode_vecBoth]
    fin_cases i
    · exact absurd rfl hi
    · rfl
  · change dim0Inst.label (decodeSignVec 2 [false, false, true, false]) +
      dim0Inst.label (decodeSignVec 2 [true, true, true, false]) = 0
    rw [decode_vecNeg, decode_vecBoth, label_vecNeg, label_vecBoth]
    rfl

-- Concrete non-solution (`1 + 1 ≠ 0`), non-comparable pair (`vecPos ⋠ vecNeg`), and wrong-length
-- rejection.
example :
    ¬ OctahedralTucker dim0Inst [true, true, false, false, true, true, true, false] ∧
      ¬ OctahedralTucker dim0Inst [true, true, false, false, false, false, true, false] ∧
      ¬ OctahedralTucker dim0Inst [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hsum := h.label_add_eq_zero
    change dim0Inst.label (decodeSignVec 2 [true, true, false, false]) +
      dim0Inst.label (decodeSignVec 2 [true, true, true, false]) = 0 at hsum
    rw [decode_vecPos, decode_vecBoth, label_vecPos, label_vecBoth] at hsum
    exact absurd hsum (by decide)
  · intro h
    have h0 := h.fst_le_snd 0 (by
      change decodeSignVec 2 [true, true, false, false] 0 ≠ none
      rw [decode_vecPos]
      decide)
    change decodeSignVec 2 [true, true, false, false] 0 =
      decodeSignVec 2 [false, false, true, false] 0 at h0
    rw [decode_vecPos, decode_vecNeg] at h0
    cases h0
  · intro h
    exact absurd h.length_eq (by decide)

end CslibFrontierTests.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker
