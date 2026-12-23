/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Braverman.PolyHash

/-!
# Tests for Braverman polynomial-hash generator

Concrete evaluations, polynomial-time composition checks, output-length/stretch checks, and
concrete circuit instantiations of `polyHashPRG_fools` and `one_div_two_pow_ac0ParamQ_le` for
`CslibFrontier.Computability.Circuit.Boolean.Braverman.PolyHash`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.Braverman.PolyHash

open _root_.Turing.MultiTapeTM Finset
open Cslib Cslib.BitString Cslib.BinaryField Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Braverman

/-- Concrete parameter values and seed slicing on small inputs. -/
example :
    ac0ParamQ 1 2 = 4 ∧
    ac0FieldWidth 2 = 2 ∧
    seedCoeffs 2 2 [true, false, false, true] = [[true, false], [false, true]] := by
  refine ⟨?_, ?_, rfl⟩ <;> decide

/-- Evaluating `1 + X · t` over `GF(4)` via `hornerPolyBits` and `polyHashBits` on `t = 0, 1, 2, 3`
recovers the constant-term bits `[true, true, false, false]`. -/
example :
    hornerPolyBits (fieldTable 2) 2 [[true, false], [false, true]] [false, true] = [false, true] ∧
    polyHashBits (fieldTable 2) 4 2 [[true, false], [false, true]] =
      [true, true, false, false] := by
  decide

/-- Composing the public `ComputableInPolyTime` certificates yields polynomial-time evaluation of
`polyHashBits` with Braverman parameters from `(tab, m, seed)`. -/
example :
    ComputableInPolyTime
      (fun q : (List (List (List Bool)) × ℕ) × List Bool =>
        polyHashBits q.1.1 q.1.2 (ac0FieldWidth q.1.2)
          (seedCoeffs (ac0Independence 1 1 q.1.2) (ac0FieldWidth q.1.2) q.2))
      (encProd (encProd encTable encUnary) encBits) encBits := by
  open ComputableInPolyTime in
  let encIn := encProd (encProd encTable encUnary) encBits
  have htab : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × ℕ) × List Bool => q.1.1) encIn encTable :=
    (fst encTable encUnary).comp (fst (encProd encTable encUnary) encBits)
  have hm : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × ℕ) × List Bool => q.1.2) encIn encUnary :=
    (snd encTable encUnary).comp (fst (encProd encTable encUnary) encBits)
  have hseed : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × ℕ) × List Bool => q.2) encIn encBits :=
    snd (encProd encTable encUnary) encBits
  have hk := (computableInPolyTime_ac0Independence 1 1).comp hm
  have hw := computableInPolyTime_ac0FieldWidth.comp hm
  exact computableInPolyTime_polyHashBits' htab hm hw
    (computableInPolyTime_seedCoeffs' hk hw hseed)

/-- Non-vacuous client check of `polyHashPRG_fools` on a 2-input AND circuit of size 1 and
depth 1, with no fan-in hypothesis. -/
example :
    let c : Circuit Unbounded.signature 2 1 := Circuit.oneGate (Unbounded.Op.and 2) id
    |(#{z : BitString (seedLen 1 1 2) |
        c.eval Unbounded.interpretation
          (BitString.ofList 2 (polyHashPRG 1 1 2 (List.ofFn z))) 0 = true} : ℝ) /
        (2 : ℝ) ^ seedLen 1 1 2 -
      (c.satCount Unbounded.interpretation : ℝ) / (2 : ℝ) ^ 2| ≤
      1 / (2 : ℝ) ^ ac0ParamQ 1 2 := by
  intro c
  have hsize : c.size ≤ (2 + 1) ^ 1 := by decide
  have hdepth : c.depth ≤ 1 := by decide
  exact polyHashPRG_fools (d := 1) (Δ := 1) (m := 2) c hsize hdepth

/-- Boundary check at `d = 0`: `polyHashPRG_fools` and `one_div_two_pow_ac0ParamQ_le` apply to a
single 4-input AND gate even though its fan-in `4` exceeds `(4 + 1) ^ 0 = 1`. -/
example :
    let c : Circuit Unbounded.signature 4 1 := Circuit.oneGate (Unbounded.Op.and 4) id
    |(#{z : BitString (seedLen 0 1 4) |
        c.eval Unbounded.interpretation
          (BitString.ofList 4 (polyHashPRG 0 1 4 (List.ofFn z))) 0 = true} : ℝ) /
        (2 : ℝ) ^ seedLen 0 1 4 -
      (c.satCount Unbounded.interpretation : ℝ) / (2 : ℝ) ^ 4| ≤ 1 / 12 := by
  intro c
  have hsize : c.size ≤ (4 + 1) ^ 0 := by decide
  have hdepth : c.depth ≤ 1 := by decide
  exact (polyHashPRG_fools (d := 0) (Δ := 1) (m := 4) c hsize hdepth).trans
    ((one_div_two_pow_ac0ParamQ_le 0 4).trans ((min_le_left _ _).trans (by norm_num)))

/-- Exact output length and eventual nontrivial stretch of `polyHashPRG`. -/
example (seed : List Bool) :
    (polyHashPRG 1 1 4 seed).length = 4 ∧
      (∀ᶠ m in Filter.atTop, seedLen 1 1 m < m) :=
  ⟨length_polyHashPRG 1 1 4 seed, eventually_seedLen_lt 1 1⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Braverman.PolyHash
