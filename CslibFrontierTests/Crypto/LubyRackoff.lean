/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
import CslibFrontier.Probability.HashFamily.Uniform
import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Protocols.Cipher.EvenMansour
import CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks
import CslibFrontier.Crypto.Protocols.Cipher.LaiMassey
import CslibFrontier.Crypto.Protocols.Cipher.LinearCryptanalysis
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Block-Cipher Protocol Tests (Luby–Rackoff, Even–Mansour, Feistel, Lai–Massey)

Consolidated concrete, attack, and choice-free axiom-guard regression tests for symmetric
block-cipher constructions and linear cryptanalysis.
-/

set_option linter.privateModule false

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.LubyRackoff

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.LubyRackoff
open scoped ENNReal

/-- Toy first round function over `ZMod 7`: `f₁(x) = 2x + 1`. -/
def f₁ (x : ZMod 7) : ZMod 7 := 2 * x + 1

/-- Toy second round function over `ZMod 7`: `f₂(x) = 3x + 4`. -/
def f₂ (x : ZMod 7) : ZMod 7 := 3 * x + 4

/-- Toy third round function over `ZMod 7`: `f₃(x) = x + 5`. -/
def f₃ (x : ZMod 7) : ZMod 7 := x + 5

/-- Toy fourth round function over `ZMod 7`: `f₄(x) = 4x + 2`. -/
def f₄ (x : ZMod 7) : ZMod 7 := 4 * x + 2

-- Concrete single-round evaluation and inversion over `ZMod 7`:
-- `feistelRound f₁ (3, 5) = (5, 3 + (2*5 + 1)) = (5, 0) (mod 7)`.
example : feistelRound f₁ (3, 5) = (5, 0) := by decide

example : feistelInvRound f₁ (5, 0) = (3, 5) := by decide

-- Concrete 3-round evaluation and inversion over `ZMod 7`:
-- Round 1: `(3, 5) ↦ (5, 3 + f₁ 5) = (5, 0)`
-- Round 2: `(5, 0) ↦ (0, 5 + f₂ 0) = (0, 2)`
-- Round 3: `(0, 2) ↦ (2, 0 + f₃ 2) = (2, 0)`
example : feistel3 f₁ f₂ f₃ (3, 5) = (2, 0) := by decide

example : (feistel3 f₁ f₂ f₃).symm (2, 0) = (3, 5) := by decide

-- Concrete 4-round evaluation and inversion over `ZMod 7`:
-- Round 4: `(2, 0) ↦ (0, 2 + f₄ 0) = (0, 4)`
example : feistel4 f₁ f₂ f₃ f₄ (3, 5) = (0, 4) := by decide

example : (feistel4 f₁ f₂ f₃ f₄).symm (0, 4) = (3, 5) := by decide

-- Concrete swap-reversal conjugation and 3-round inversion on `BitString 4`:
-- `(feistelNetwork [g₁, g₂, g₃]).symm = swap ∘ feistelNetwork [g₁, g₂, g₃].reverse ∘ swap`.
example (g₁ g₂ g₃ : BitString 4 → BitString 4) (p : BitString 4 × BitString 4) :
    (Equiv.prodComm (BitString 4) (BitString 4)).trans
      ((feistelNetwork [g₁, g₂, g₃].reverse).trans (Equiv.prodComm (BitString 4) (BitString 4))) =
      (feistelNetwork [g₁, g₂, g₃]).symm ∧
    (feistel3 g₁ g₂ g₃).symm (feistel3 g₁ g₂ g₃ p) = p :=
  ⟨prodComm_trans_feistelNetwork_reverse_trans_prodComm
    (fun x => funext fun i => BooleanRing.neg_eq (x i)) [g₁, g₂, g₃],
   (feistel3 g₁ g₂ g₃).symm_apply_apply p⟩

/-- Concrete two-query adaptive distinguisher over `ZMod 7 × ZMod 7`: queries `(0, 1)`, then
adaptively queries the returned pair `vw₁`, and outputs whether the two right outputs agree. -/
def sampleDistinguisher : OracleComp (fun _ : ZMod 7 × ZMod 7 => ZMod 7 × ZMod 7) Bool := do
  let vw₁ ← OracleComp.query (spec := fun _ : ZMod 7 × ZMod 7 => ZMod 7 × ZMod 7) (0, 1)
  let vw₂ ← OracleComp.query (spec := fun _ : ZMod 7 × ZMod 7 => ZMod 7 × ZMod 7) vw₁
  return decide (vw₁.2 = vw₂.2)

theorem isQueryBounded_sampleDistinguisher :
    OracleComp.IsQueryBounded sampleDistinguisher 2 := by
  refine ((OracleComp.IsCostBounded.query (0, 1)).bind fun vw₁ =>
    (OracleComp.IsCostBounded.query vw₁).bind fun vw₂ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

-- Concrete instantiation of the 3-round Luby–Rackoff random-round PRF and PRP security bounds
-- over `ZMod 7` for `sampleDistinguisher` (`Q = 2`, `Q.choose 2 = 1`).
example :
    (Game.advantage (feistel3RandomRoundsGame sampleDistinguisher)
      (randomFunctionGame sampleDistinguisher) : ℝ) ≤
      2 * ((2 : ℕ).choose 2 : ℝ) * (Fintype.card (ZMod 7) : ℝ)⁻¹ ∧
    (Game.advantage (feistel3RandomRoundsGame sampleDistinguisher)
      (idealPermGame sampleDistinguisher) : ℝ) ≤
      2 * ((2 : ℕ).choose 2 : ℝ) * (Fintype.card (ZMod 7) : ℝ)⁻¹ +
        ((2 : ℕ).choose 2 : ℝ) * ((Fintype.card (ZMod 7) : ℝ)⁻¹) ^ 2 :=
  ⟨advantage_feistel3RandomRoundsGame_randomFunctionGame_le isQueryBounded_sampleDistinguisher,
   advantage_feistel3RandomRoundsGame_idealPermGame_le isQueryBounded_sampleDistinguisher⟩

-- Concrete instantiation of the Δ-universal Round-1 Luby–Rackoff bound over `ZMod 7`.
example :
    (Game.advantage
      (feistel3HashIdealGame (PMF.uniformOfFintype (ZMod 7 → ZMod 7)) id sampleDistinguisher)
      (randomFunctionGame sampleDistinguisher) : ℝ) ≤
      ((2 : ℕ).choose 2 : ℝ) * ((Fintype.card (ZMod 7) : ℝ≥0∞)⁻¹).toReal +
        ((2 : ℕ).choose 2 : ℝ) * (Fintype.card (ZMod 7) : ℝ)⁻¹ := by
  refine advantage_feistel3HashIdealGame_randomFunctionGame_le
    isDeltaUniversalHash_uniformOfFintype ?_ isQueryBounded_sampleDistinguisher
  exact ENNReal.inv_ne_top.mpr (by simp)

/-- A randomized two-query adversary over `ZMod 7 × ZMod 7`: it draws a private uniform `r`, queries
`(0, r)`, then adaptively queries the reply, and outputs whether the two right halves agree. -/
noncomputable def sampleAdversary :
    ProbOracleComp (fun _ : ZMod 7 × ZMod 7 => ZMod 7 × ZMod 7) Bool := do
  let r ← ProbOracleComp.sample (ProbComp.uniform (ZMod 7))
  let (v₁, w₁) ← ProbOracleComp.query (spec := fun _ : ZMod 7 × ZMod 7 => ZMod 7 × ZMod 7) (0, r)
  let (_, w₂) ← ProbOracleComp.query (spec := fun _ : ZMod 7 × ZMod 7 => ZMod 7 × ZMod 7) (v₁, w₁)
  return decide (w₁ = w₂)

theorem isQueryBounded_sampleAdversary : sampleAdversary.IsQueryBounded 2 := by
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind fun r =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun vw₁ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun vw₂ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)

-- The keyed three-round Luby–Rackoff theorem over `ZMod 7` for `sampleAdversary` (`Q = 2`): the
-- PRF terms are the advantages of three explicit hybrid reductions, each making at most `6`
-- queries, and the multi-key PRF hybrid bounds the keyed rounds against random ones.
example (F : ZMod 7 → ZMod 7 → ZMod 7) :
    (PRF.advantage (fun keys => ⇑(feistel3Cipher F keys)) sampleAdversary : ℝ) ≤
      ∑ j ∈ Finset.range 3, (PRF.advantage F (feistel3Reduction F j sampleAdversary) : ℝ) +
        2 * ((2 : ℕ).choose 2 : ℝ) * (Fintype.card (ZMod 7) : ℝ)⁻¹ ∧
    (PRP.advantage (feistel3Cipher F) sampleAdversary : ℝ) ≤
      ∑ j ∈ Finset.range 3, (PRF.advantage F (feistel3Reduction F j sampleAdversary) : ℝ) +
        (2 * ((2 : ℕ).choose 2 : ℝ) * (Fintype.card (ZMod 7) : ℝ)⁻¹ +
          ((2 : ℕ).choose 2 : ℝ) * ((Fintype.card (ZMod 7) : ℝ)⁻¹) ^ 2) ∧
    (∀ j, (feistel3Reduction F j sampleAdversary).IsQueryBounded (3 * 2)) ∧
    Game.advantage
        (ProbComp.eval (PRF.multiKeyRealExperiment F (feistel3MultiKeyAdversary sampleAdversary)))
        (ProbComp.eval (PRF.multiKeyIdealExperiment (feistel3MultiKeyAdversary sampleAdversary))) ≤
      ∑ j ∈ Finset.range 3, PRF.advantage F (feistel3Reduction F j sampleAdversary) :=
  ⟨prfAdvantage_feistel3Cipher_le F isQueryBounded_sampleAdversary,
   prpAdvantage_feistel3Cipher_le F isQueryBounded_sampleAdversary,
   fun j => isQueryBounded_feistel3Reduction F j isQueryBounded_sampleAdversary,
   PRF.multiKeyAdvantage_le_sum F (feistel3MultiKeyAdversary sampleAdversary)⟩

-- Concrete instantiation of the 3-round and 4-round bit-string specializations on `BitString 4`.
example
    (D₃ : OracleComp (fun _ : BitString 4 × BitString 4 => BitString 4 × BitString 4) Bool)
    (hQ₃ : OracleComp.IsQueryBounded D₃ 2)
    (D₄ : OracleComp (fun _ : Bool × (BitString 4 × BitString 4) => BitString 4 × BitString 4) Bool)
    (hQ₄ : OracleComp.IsQueryBounded D₄ 2) :
    (Game.advantage (feistel3RandomRoundsGame D₃) (randomFunctionGame D₃) : ℝ) ≤
      2 * ((2 : ℕ).choose 2 : ℝ) * ((2 : ℝ) ^ 4)⁻¹ ∧
    (Game.advantage (feistel4StrongRandomRoundsGame D₄) (idealStrongGame D₄) : ℝ) ≤
      2 * ((2 : ℕ).choose 2 : ℝ) * ((2 : ℝ) ^ 4)⁻¹ +
        2 * ((2 : ℕ).choose 2 : ℝ) * (((2 : ℝ) ^ 4)⁻¹) ^ 2 :=
  ⟨advantage_feistel3RandomRoundsGame_bitString_le 4 hQ₃,
   advantage_feistel4StrongRandomRoundsGame_bitString_le 4 hQ₄⟩

-- Concrete instantiation of the 3-round CCA attack (`l₀ = 0`, `l₁ = 1`, `r₀ = 2`) and equal-input
-- (`l₀ = l₁ = 0`) sanity check over `ZMod 7`.
example :
    OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
      (feistel3CCAAttack (0 : ZMod 7) 1 2) = PMF.pure true ∧
    idealStrongGame (feistel3CCAAttack (0 : ZMod 7) 0 2) = PMF.pure true ∧
    Game.advantage
      (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
        (feistel3CCAAttack (0 : ZMod 7) 0 2))
      (idealStrongGame (feistel3CCAAttack (0 : ZMod 7) 0 2)) = 0 :=
  ⟨eval_feistel3_feistel3CCAAttack f₁ f₂ f₃ 0 1 2,
   idealStrongGame_feistel3CCAAttack_self 0 2,
   advantage_feistel3CCAAttack_self f₁ f₂ f₃ 0 2⟩

-- Separation against the true bidirectional random-permutation game `idealStrongGame` over
-- `ZMod 7` (`l₀ = 0, l₁ = 1, l₂ = 2, r₀ = 2`).
example :
    (Fintype.card (Equiv.Perm (ZMod 7 × ZMod 7)) : ℝ)⁻¹ ≤
      (Game.advantage
        (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
          (feistel3CCAAttack (0 : ZMod 7) 1 2))
        (idealStrongGame (feistel3CCAAttack (0 : ZMod 7) 1 2)) : ℝ) :=
  le_advantage_feistel3CCAAttack_idealStrongGame f₁ f₂ f₃
    (l₂ := (2 : ZMod 7)) (by decide) (by decide) (by decide)

example :
    0 < (Game.advantage
      (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
        (feistel3CCAAttack (0 : ZMod 7) 1 2))
      (idealStrongGame (feistel3CCAAttack (0 : ZMod 7) 1 2)) : ℝ) :=
  advantage_feistel3CCAAttack_idealStrongGame_pos f₁ f₂ f₃
    (l₂ := (2 : ZMod 7)) (by decide) (by decide) (by decide)

-- Quantitative nonnegligible lower bound `1 - 1 / |G| - 4 / |G|²` against `idealStrongGame`
-- and separation against `independentTableStrongGame` over `ZMod 7`.
example :
    1 - (Fintype.card (ZMod 7) : ℝ)⁻¹ - 4 * ((Fintype.card (ZMod 7) : ℝ)⁻¹) ^ 2 ≤
      (Game.advantage
        (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
          (feistel3CCAAttack (0 : ZMod 7) 1 2))
        (idealStrongGame (feistel3CCAAttack (0 : ZMod 7) 1 2)) : ℝ) ∧
    independentTableStrongGame (feistel3CCAAttack (0 : ZMod 7) 1 2) true =
      (Fintype.card (ZMod 7) : ℝ≥0∞)⁻¹ ∧
    (Game.advantage
      (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
        (feistel3CCAAttack (0 : ZMod 7) 1 2))
      (independentTableStrongGame (feistel3CCAAttack (0 : ZMod 7) 1 2)) : ℝ) =
      1 - (Fintype.card (ZMod 7) : ℝ)⁻¹ :=
  ⟨le_advantage_feistel3CCAAttack_idealStrongGame_of_ne f₁ f₂ f₃ (by decide),
   eval_independentTableStrongGame_feistel3CCAAttack 0 1 2,
   advantage_feistel3CCAAttack_independentTable f₁ f₂ f₃ 0 1 2⟩

-- Concrete `Fin 3` instance for `RandomPermutation.uniform_interpret_eq_lazy` and
-- `RandomPermutation.abs_sub_uniformPerm_forgetful_le`.
example (program : OracleComp (RandomPermutation.PermOracleSpec (Fin 3)) Bool)
    (hQ : OracleComp.IsQueryBounded program 2) :
    (do
      let π ← PMF.uniformOfFintype (Equiv.Perm (Fin 3))
      OracleComp.interpret (fun q => PMF.pure (RandomPermutation.evalPerm π q)) program) =
    (((OracleComp.interpret RandomPermutation.answer program).run []).map Prod.fst) ∧
    |(((do
        let π ← PMF.uniformOfFintype (Equiv.Perm (Fin 3))
        OracleComp.interpret (fun q => PMF.pure (RandomPermutation.evalPerm π q)) program).bind
          PMF.pure) true).toReal -
      (((((OracleComp.interpret RandomPermutation.forgetfulAnswer program).run []).map
        Prod.fst).bind PMF.pure) true).toReal| ≤
      ((2 : ℕ).choose 2 : ℝ) * (Fintype.card (Fin 3) : ℝ)⁻¹ :=
  ⟨RandomPermutation.uniform_interpret_eq_lazy program,
   RandomPermutation.abs_sub_uniformPerm_forgetful_le hQ PMF.pure true⟩

/-- The three-round chosen-ciphertext attack (`l₀ = 0`, `l₁ = 1`, `r₀ = 2`) as an adversary of the
finite strong PRP experiments over `ZMod 7 × ZMod 7`. -/
def ccaAdversary : ProbOracleComp (RandomPermutation.PermOracleSpec (ZMod 7 × ZMod 7)) Bool :=
  OracleComp.interpret
    (fun q => ProbOracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod 7 × ZMod 7)) q)
    (RandomPermutation.liftBoolProd (feistel3CCAAttack (0 : ZMod 7) 1 2))

theorem isQueryBounded_ccaAdversary : ccaAdversary.IsQueryBounded 3 :=
  (RandomPermutation.isQueryBounded_liftBoolProd
    (isQueryBounded_feistel3CCAAttack (0 : ZMod 7) 1 2)).probOracleComp

-- The random-round collision bound (`Q = 3`) and the keyed four-round strong Luby–Rackoff theorem
-- over `ZMod 7`: the PRF terms are the advantages of four explicit hybrid reductions, each making
-- at most `12` queries.
example (F : ZMod 7 → ZMod 7 → ZMod 7) :
    (Game.advantage
      (feistel4StrongRandomRoundsGame (feistel3CCAAttack (0 : ZMod 7) 1 2))
      (idealStrongGame (feistel3CCAAttack (0 : ZMod 7) 1 2)) : ℝ) ≤
      2 * ((3 : ℕ).choose 2 : ℝ) * (Fintype.card (ZMod 7) : ℝ)⁻¹ +
        2 * ((3 : ℕ).choose 2 : ℝ) * ((Fintype.card (ZMod 7) : ℝ)⁻¹) ^ 2 ∧
    (PRP.strongAdvantage (feistel4Cipher F) ccaAdversary : ℝ) ≤
      ∑ j ∈ Finset.range 4, (PRF.advantage F (feistel4StrongReduction F j ccaAdversary) : ℝ) +
        (2 * ((3 : ℕ).choose 2 : ℝ) * (Fintype.card (ZMod 7) : ℝ)⁻¹ +
          2 * ((3 : ℕ).choose 2 : ℝ) * ((Fintype.card (ZMod 7) : ℝ)⁻¹) ^ 2) ∧
    ∀ j, (feistel4StrongReduction F j ccaAdversary).IsQueryBounded (4 * 3) :=
  ⟨advantage_feistel4StrongRandomRoundsGame_idealStrongGame_le
     (isQueryBounded_feistel3CCAAttack 0 1 2),
   strongAdvantage_feistel4Cipher_le F isQueryBounded_ccaAdversary,
   fun j => isQueryBounded_feistel4StrongReduction F j isQueryBounded_ccaAdversary⟩

-- Concrete 3-round vs. 4-round CCA separation on `BitString 4`: for the 3-query attack
-- `feistel3CCAAttack 0 (fun _ => true) 0`, 4-round random-round Feistel has strong-PRP advantage
-- strictly below `1 / 2` (`51 / 128`), whereas every 3-round Feistel network `feistel3 f₁ f₂ f₃`
-- has CCA advantage strictly above `1 / 2` (`59 / 64`).
example (f₁ f₂ f₃ : BitString 4 → BitString 4) :
    (Game.advantage
      (feistel4StrongRandomRoundsGame
        (feistel3CCAAttack (0 : BitString 4) (fun _ => true) 0))
      (idealStrongGame
        (feistel3CCAAttack (0 : BitString 4) (fun _ => true) 0)) : ℝ) <
    (Game.advantage
      (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
        (feistel3CCAAttack (0 : BitString 4) (fun _ => true) 0))
      (idealStrongGame
        (feistel3CCAAttack (0 : BitString 4) (fun _ => true) 0)) : ℝ) := by
  have hne : (0 : BitString 4) ≠ (fun _ => true) := by
    intro h
    have := congrFun h 0
    revert this
    decide
  have h4 := advantage_feistel4StrongRandomRoundsGame_bitString_le 4
    (isQueryBounded_feistel3CCAAttack (0 : BitString 4) (fun _ => true) 0)
  have h3 := le_advantage_feistel3CCAAttack_idealStrongGame_of_ne f₁ f₂ f₃ (r₀ := (0 : BitString 4))
    hne
  simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat] at h3
  have hchoose : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
  rw [hchoose] at h4
  linarith

section
set_option linter.hashCommand false

/--
info: 'Cslib.Crypto.LubyRackoff.prodComm_trans_feistelNetwork_reverse_trans_prodComm' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.LubyRackoff.prodComm_trans_feistelNetwork_reverse_trans_prodComm

end

end CslibFrontierTests.Crypto.LubyRackoff

end

section

namespace Cslib.Crypto.EvenMansour.Tests

open Cslib.Crypto Cslib.Crypto.EvenMansour Cslib.OracleComp Cslib.Probability

/- ### Concrete algebraic and attack checks over `ZMod 7` and `BitString 4` -/

/-- Sample permutation on `ZMod 7` used for concrete Even–Mansour checks. -/
def samplePermZMod7 : Equiv.Perm (ZMod 7) :=
  Equiv.swap (1 : ZMod 7) 4 * Equiv.addRight 2

example (x : ZMod 7) :
    (evenMansourEquiv samplePermZMod7 3 5).symm (evenMansourEquiv samplePermZMod7 3 5 x) = x := by
  decide +revert

example (x : ZMod 7) :
    (evenMansourEquiv samplePermZMod7 3 5).symm x =
      evenMansourEquiv samplePermZMod7.symm (-5) (-3) x := by
  decide +revert

example :
    evalTwoPerms (preWhitenEquiv samplePermZMod7 4) samplePermZMod7
      (preWhitenKeyRecoveryAttack (2 : ZMod 7)) = 4 := by
  decide

example :
    evalTwoPerms (postWhitenEquiv samplePermZMod7 6) samplePermZMod7
      (postWhitenKeyRecoveryAttack (2 : ZMod 7)) = 6 := by
  decide

example :
    isBadEvenMansourKey (G := ZMod 7) [(2, 5)] [(6, 1)] (4, 0) = true := by
  decide

example :
    isBadEvenMansourKey (G := ZMod 7) [(2, 5)] [(6, 1)] (1, 1) = false := by
  decide

private def samplePermBits4 : Equiv.Perm (BitString 4) :=
  Equiv.swap (Fin.repeat 2 ![true, false]) (Fin.repeat 2 ![false, true])

example :
    let k₀ : BitString 4 := Fin.repeat 2 ![true, false]
    let k₁ : BitString 4 := Fin.repeat 2 ![true, true]
    (evenMansourEquiv samplePermBits4 k₀ k₁).symm =
      evenMansourEquiv samplePermBits4.symm k₁ k₀ :=
  evenMansourEquiv_symm_bitString samplePermBits4 _ _

/- ### Concrete theorem instantiations -/

example :
    (Game.advantage (preWhitenKeyRecoveryRealGame (0 : ZMod 7))
        (preWhitenKeyRecoveryIdealGame (0 : ZMod 7)) : ℝ) =
      1 - (Fintype.card (ZMod 7) : ℝ)⁻¹ ∧
    (Game.advantage (postWhitenKeyRecoveryRealGame (0 : BitString 4))
        (postWhitenKeyRecoveryIdealGame (0 : BitString 4)) : ℝ) =
      1 - (Fintype.card (BitString 4) : ℝ)⁻¹ :=
  ⟨advantage_preWhitenKeyRecoveryGame_eq 0, advantage_postWhitenKeyRecoveryGame_eq 0⟩

example :
    ((PMF.uniformOfFintype (BitString 4 × BitString 4)).toOuterMeasure
      {k | isBadEvenMansourKey [(0, 0)] [(0, 0)] k = true}).toReal ≤
      2 * ([(0 : BitString 4 × BitString 4)].length : ℝ) *
        ([(0 : BitString 4 × BitString 4)].length : ℝ) / (Fintype.card (BitString 4) : ℝ) ∧
    ((PMF.uniformOfFintype (BitString 4)).toOuterMeasure
      {k | isBadSingleKeyEvenMansour [(0, 0)] [(0, 0)] k = true}).toReal ≤
      2 * ([(0 : BitString 4 × BitString 4)].length : ℝ) *
        ([(0 : BitString 4 × BitString 4)].length : ℝ) / (Fintype.card (BitString 4) : ℝ) :=
  ⟨toOuterMeasure_isBadEvenMansourKey_toReal_le [(0, 0)] [(0, 0)],
   toOuterMeasure_isBadSingleKeyEvenMansour_toReal_le [(0, 0)] [(0, 0)]⟩

/-- A concrete two-sided distinguisher making `1` cipher query and `1` primitive query on
`ZMod 7`. -/
def sampleTwoSidedDistinguisher : OracleComp (EvenMansourSpec (ZMod 7)) Bool := do
  let y ← queryCipherForward (0 : ZMod 7)
  let u ← queryPermInverse y
  return decide (u = 0)

theorem isCallBounded_sampleTwoSidedDistinguisher :
    IsCallBounded sampleTwoSidedDistinguisher 1 1 := by
  constructor
  · simpa [sampleTwoSidedDistinguisher] using
      (isCallBounded_queryCipherForward (0 : ZMod 7)).1.bind fun y =>
        (isCallBounded_queryPermInverse y).1.bind fun u => IsCostBounded.pure _ 0
  · simpa [sampleTwoSidedDistinguisher] using
      (isCallBounded_queryCipherForward (0 : ZMod 7)).2.bind fun y =>
        (isCallBounded_queryPermInverse y).2.bind fun u => IsCostBounded.pure _ 0

example :
    evenMansourIdealGame sampleTwoSidedDistinguisher =
      (((OracleComp.interpret idealLazyHandler sampleTwoSidedDistinguisher).run ([], [])).map
        Prod.fst : PMF Bool) ∧
    (PMF.uniformOfFintype (Equiv.Perm (ZMod 7))).bind
        (fun π => PMF.pure (evalEvenMansour π 3 5 sampleTwoSidedDistinguisher)) =
      (((OracleComp.interpret (realLazyHandler (3, 5)) sampleTwoSidedDistinguisher).run []).map
        Prod.fst : PMF Bool) ∧
    (Game.advantage (evenMansourRealGame sampleTwoSidedDistinguisher)
      (evenMansourIdealGame sampleTwoSidedDistinguisher) : ℝ) ≤
      2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (Fintype.card (ZMod 7) : ℝ) ∧
    (Game.advantage (singleKeyEvenMansourRealGame sampleTwoSidedDistinguisher)
      (evenMansourIdealGame sampleTwoSidedDistinguisher) : ℝ) ≤
      2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (Fintype.card (ZMod 7) : ℝ) :=
  ⟨evenMansourIdealGame_eq_lazy sampleTwoSidedDistinguisher,
   realGameForKey_eq_lazy (3, 5) sampleTwoSidedDistinguisher,
   advantage_evenMansourRealGame_evenMansourIdealGame_le isCallBounded_sampleTwoSidedDistinguisher,
   advantage_singleKeyEvenMansourRealGame_evenMansourIdealGame_le
    isCallBounded_sampleTwoSidedDistinguisher⟩

/-- A concrete randomized (`ProbOracleComp`) two-sided distinguisher on `ZMod 7` that flips a
private coin before querying the cipher and primitive permutation oracles. -/
noncomputable def sampleProbTwoSidedDistinguisher :
    ProbOracleComp (EvenMansourSpec (ZMod 7)) Bool := do
  let x ← ProbOracleComp.sample (ProbComp.uniform (ZMod 7))
  let y ← ProbOracleComp.query (spec := EvenMansourSpec (ZMod 7)) (Sum.inl (.forward x))
  let u ← ProbOracleComp.query (spec := EvenMansourSpec (ZMod 7)) (Sum.inr (.inverse y))
  return decide (u = x)

theorem isProbCallBounded_sampleProbTwoSidedDistinguisher :
    IsProbCallBounded sampleProbTwoSidedDistinguisher 1 1 := by
  constructor
  · simpa [sampleProbTwoSidedDistinguisher, cipherCost] using
      (ProbOracleComp.isCostBounded_sample cipherCost (ProbComp.uniform (ZMod 7))).bind fun x =>
        (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (ZMod 7)) cipherCost
          (Sum.inl (.forward x))).bind fun (y : ZMod 7) =>
          (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (ZMod 7)) cipherCost
            (Sum.inr (.inverse y))).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0
  · simpa [sampleProbTwoSidedDistinguisher, permCost] using
      (ProbOracleComp.isCostBounded_sample permCost (ProbComp.uniform (ZMod 7))).bind fun x =>
        (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (ZMod 7)) permCost
          (Sum.inl (.forward x))).bind fun (y : ZMod 7) =>
          (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (ZMod 7)) permCost
            (Sum.inr (.inverse y))).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0

example :
    (Game.advantage (evenMansourProbRealGame sampleProbTwoSidedDistinguisher)
      (evenMansourProbIdealGame sampleProbTwoSidedDistinguisher) : ℝ) ≤
      2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (Fintype.card (ZMod 7) : ℝ) ∧
    (Game.advantage (singleKeyEvenMansourProbRealGame sampleProbTwoSidedDistinguisher)
      (evenMansourProbIdealGame sampleProbTwoSidedDistinguisher) : ℝ) ≤
      2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (Fintype.card (ZMod 7) : ℝ) :=
  ⟨advantage_evenMansourProbRealGame_evenMansourProbIdealGame_le
     isProbCallBounded_sampleProbTwoSidedDistinguisher,
   advantage_singleKeyEvenMansourProbRealGame_evenMansourProbIdealGame_le
     isProbCallBounded_sampleProbTwoSidedDistinguisher⟩

/- ### Axiom guards for headline results -/

section
set_option linter.hashCommand false

/--
info: 'Cslib.Crypto.EvenMansour.evenMansourEquiv_symm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms evenMansourEquiv_symm

/--
info: 'Cslib.Crypto.EvenMansour.evenMansourEquiv_symm_bitString' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms evenMansourEquiv_symm_bitString

/--
info: 'Cslib.Crypto.EvenMansour.disjoint_of_isBadEvenMansourKey_eq_false' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms disjoint_of_isBadEvenMansourKey_eq_false

/--
info: 'Cslib.Crypto.EvenMansour.isBadEvenMansourKey_eq_isBadInputKey_of_evenMansourEquiv' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBadEvenMansourKey_eq_isBadInputKey_of_evenMansourEquiv

end

end Cslib.Crypto.EvenMansour.Tests

end

section

namespace CslibFrontierTests.Crypto.FeistelNetworks

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.SPN Cslib.Crypto.LubyRackoff
open scoped ENNReal

-- Concrete 2-sub-block SPN evaluation, inversion, and bijectivity over `ZMod 7`.
example (k₁ k₂ kFinal state : SPNState 2 (ZMod 7)) :
    let sboxes : Fin 2 → Equiv.Perm (ZMod 7) :=
      ![Equiv.addRight (1 : ZMod 7), Equiv.addRight (3 : ZMod 7)]
    let mix := spnPermuteEquiv (G := ZMod 7) (Equiv.swap (0 : Fin 2) 1)
    (spnNetworkEquiv sboxes mix [k₁, k₂] kFinal).symm
      (spnNetworkEquiv sboxes mix [k₁, k₂] kFinal state) = state ∧
    Function.Bijective (spnNetworkEquiv sboxes mix [k₁, k₂] kFinal) :=
  ⟨(spnNetworkEquiv _ _ [k₁, k₂] kFinal).symm_apply_apply state,
   bijective_spnNetworkEquiv _ _ [k₁, k₂] kFinal⟩

-- Concrete wire-level bit-permutation layer on `SPNState 2 (BitString 3)` swapping `(0, 0)` and
-- `(1, 2)`.
example (state : SPNState 2 (BitString 3)) :
    let mix := spnBitPermuteEquiv (Equiv.swap ((0 : Fin 2), (0 : Fin 3)) (1, 2))
    mix (mix state) = state := by
  dsimp; ext i j; simp

-- Concrete 4-round unbalanced Feistel network on `ZMod 5 × ZMod 7` and odd block length
-- `BitString 5`.
example (f₁ f₃ : ZMod 7 → ZMod 5) (f₂ f₄ : ZMod 5 → ZMod 7) (p : ZMod 5 × ZMod 7)
    (g₁ g₃ : BitString 3 → BitString 2) (g₂ g₄ : BitString 2 → BitString 3) (x : BitString 5) :
    (unbalancedFeistel4 f₁ f₂ f₃ f₄).symm (unbalancedFeistel4 f₁ f₂ f₃ f₄ p) = p ∧
    (unbalancedFeistel4BitString 5 g₁ g₂ g₃ g₄).symm
      (unbalancedFeistel4BitString 5 g₁ g₂ g₃ g₄ x) = x :=
  ⟨(unbalancedFeistel4 f₁ f₂ f₃ f₄).symm_apply_apply p,
   (unbalancedFeistel4BitString 5 g₁ g₂ g₃ g₄).symm_apply_apply x⟩

-- Concrete periodicity of zero Feistel rounds over `ZMod 7`: 5 rounds swap halves and 6 rounds act
-- as the identity.
example :
    feistelNetwork (List.replicate 5 (0 : ZMod 7 → ZMod 7)) (3, 5) = (5, 3) ∧
    feistelNetwork (List.replicate 6 (0 : ZMod 7 → ZMod 7)) (3, 5) = (3, 5) := by
  rw [feistelNetwork_replicate_zero 5, feistelNetwork_replicate_zero 6]; decide

-- Concrete period-3 law for identity Feistel rounds on `BitString 4`.
example (l r : BitString 4) :
    feistelNetwork (List.replicate 9 (id : BitString 4 → BitString 4)) (l, r) = (l, r) ∧
    feistelNetwork (List.replicate 11 (id : BitString 4 → BitString 4)) (l, r) = (l + r, l) := by
  have hneg : ∀ a : BitString 4, -a = a := fun a => funext fun i => BooleanRing.neg_eq (a i)
  rw [feistelNetwork_replicate_id hneg 9, feistelNetwork_replicate_id hneg 11]
  exact ⟨rfl, rfl⟩

-- Concrete 1-round CPA distinguisher advantage `6 / 7` over `ZMod 7`.
example (f : ZMod 7 → ZMod 7) :
    (Game.advantage
      (OracleComp.interpret (fun p => PMF.pure (feistelRoundEquiv f p))
        (feistel1CPAAttack (0 : ZMod 7) 1))
      (randomFunctionGame (feistel1CPAAttack (0 : ZMod 7) 1)) : ℝ) = 6 / 7 ∧
    6 / 7 ≤
      (Game.advantage
        (OracleComp.interpret (fun p => PMF.pure (feistelRoundEquiv f p))
          (feistel1CPAAttack (0 : ZMod 7) 1))
        (idealPermGame (feistel1CPAAttack (0 : ZMod 7) 1)) : ℝ) := by
  have hrf := advantage_feistel1CPAAttack_randomFunctionGame f (0 : ZMod 7) 1
  have hprp := le_advantage_feistel1CPAAttack_idealPermGame f (0 : ZMod 7) 1
  simp only [ZMod.card 7, Nat.cast_ofNat] at hrf hprp
  exact ⟨by linarith, by linarith⟩

-- Concrete 2-round CPA distinguisher advantage `41 / 48` over `ZMod 7`.
example (f₁ f₂ : ZMod 7 → ZMod 7) :
    41 / 48 ≤
      (Game.advantage
        (OracleComp.interpret (fun p => PMF.pure (feistelNetwork [f₁, f₂] p))
          (feistel2CPAAttack (0 : ZMod 7) 1 2))
        (idealPermGame (feistel2CPAAttack (0 : ZMod 7) 1 2)) : ℝ) := by
  have h := le_advantage_feistel2CPAAttack_idealPermGame f₁ f₂ (l₀ := (0 : ZMod 7)) (l₁ := 1) 2
    (by decide) (by decide)
  simp only [ZMod.card 7, Nat.cast_ofNat] at h; linarith

-- Concrete 3-round repeated-key (`[f, f, f]`) CPA distinguisher advantage `127 / 128` on
-- `BitString 4`.
example (f : BitString 4 → BitString 4) :
    127 / 128 ≤
      (Game.advantage
        (OracleComp.interpret (fun p => PMF.pure (feistel3 f f f p))
          (feistel3RepeatedKeyCPAAttack (0 : BitString 4)))
        (idealPermGame (feistel3RepeatedKeyCPAAttack (0 : BitString 4))) : ℝ) := by
  have hneg : ∀ a : BitString 4, -a = a := fun a => funext fun i => BooleanRing.neg_eq (a i)
  have h := le_advantage_feistel3RepeatedKeyCPAAttack_idealPermGame hneg f (0 : BitString 4)
    (by decide)
  have hcard : (Fintype.card (BitString 4) : ℝ) = 16 := by simp [Fintype.card_pi, Fintype.card_fin]
  rw [hcard] at h; linarith

-- Concrete sharper 3-round CCA distinguisher advantage `5 / 6` over `ZMod 7`.
example (f₁ f₂ f₃ : ZMod 7 → ZMod 7) :
    5 / 6 ≤
      (Game.advantage
        (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
          (feistel3CCAAttack (0 : ZMod 7) 1 2))
        (idealStrongGame (feistel3CCAAttack (0 : ZMod 7) 1 2)) : ℝ) := by
  have h := le_advantage_feistel3CCAAttack_idealStrongGame_of_two_le_card f₁ f₂ f₃
    (l₀ := (0 : ZMod 7)) (l₁ := 1) 2 (by decide) (by decide)
  simp only [ZMod.card 7, Nat.cast_ofNat] at h; linarith

end CslibFrontierTests.Crypto.FeistelNetworks

end

section

namespace CslibFrontierTests.Crypto.LaiMassey

open Cslib.Crypto.Protocols.Cipher.LaiMassey
open Cslib.Probability
open scoped ENNReal

private def f7Round0 (x : ZMod 7) : ZMod 7 := x ^ 2 + 1
private def f7Round1 (x : ZMod 7) : ZMod 7 := 3 * x ^ 3 + 2
private def f7Round2 (x : ZMod 7) : ZMod 7 := x ^ 2 + 4 * x + 5
private def f7Round3 (_x : ZMod 7) : ZMod 7 := 4
private def fs7 : List (ZMod 7 → ZMod 7) := [f7Round0, f7Round1, f7Round2, f7Round3]
private def b7 : Block (ZMod 7) := ⟨3, 1⟩

/-- Concrete witness over `ZMod 7` that plain (`σ = id`) preserves `L - R` while `σ = 2 * ·`
breaks the difference invariant. -/
example :
    (lmCipher fs7 b7).left - (lmCipher fs7 b7).right = b7.left - b7.right ∧
      (lmOrthoCipher (2 * ·) fs7 b7).left - (lmOrthoCipher (2 * ·) fs7 b7).right ≠
        b7.left - b7.right := by
  decide

/-- Exhaustive kernel-checked `ZMod 7` verification across all 49 input blocks `⟨l, r⟩`:
4-round plain (`σ = id`) and orthomorphism-hardened (`σ = 2 * ·`, inverse `4 * ·`) round-trips
(including constant round `f7Round3`) and plain difference invariance. -/
example :
    ∀ l r : ZMod 7,
      lmOrthoCipherInv id fs7 (lmCipher fs7 ⟨l, r⟩) = ⟨l, r⟩ ∧
      lmCipher fs7 (lmOrthoCipherInv id fs7 ⟨l, r⟩) = ⟨l, r⟩ ∧
      (lmCipher fs7 ⟨l, r⟩).left - (lmCipher fs7 ⟨l, r⟩).right = l - r ∧
      lmOrthoCipherInv (4 * ·) fs7 (lmOrthoCipher (2 * ·) fs7 ⟨l, r⟩) = ⟨l, r⟩ ∧
      lmOrthoCipher (2 * ·) fs7 (lmOrthoCipherInv (4 * ·) fs7 ⟨l, r⟩) = ⟨l, r⟩ := by
  decide +kernel

/-- Concrete 1-round `PMF` contrast over `ZMod 7` (`σ = 2 * ·` yields uniform `(7 : ℝ≥0∞)⁻¹`,
while `σ = id` collapses onto `b.left - b.right` for `b = ⟨3, 1⟩`) and orthomorphism nonexistence
over `ZMod 2` and `ZMod 4`. -/
theorem laiMassey_pmf_contrast_and_impossibility :
    let b : Block (ZMod 7) := ⟨3, 1⟩
    ((PMF.uniformOfFintype (ZMod 7)).map
        (fun t => (lmOrthoRound (2 * ·) (fun _ => t) b).left -
          (lmOrthoRound (2 * ·) (fun _ => t) b).right)) 5 = (7 : ℝ≥0∞)⁻¹ ∧
      ((PMF.uniformOfFintype (ZMod 7)).map
        (fun t => (lmRound (fun _ => t) b).left -
          (lmRound (fun _ => t) b).right)) (b.left - b.right) = 1 ∧
      ((PMF.uniformOfFintype (ZMod 7)).map
        (fun t => (lmRound (fun _ => t) b).left -
          (lmRound (fun _ => t) b).right)) 0 = 0 ∧
      (¬ ∃ σ : ZMod 2 → ZMod 2, IsOrthomorphism σ) ∧
      (¬ ∃ σ : ZMod 4 → ZMod 4, IsOrthomorphism σ) := by
  intro b
  have ho7 : Function.Bijective (fun x : ZMod 7 => 2 * x - x) :=
    (isOrthomorphism_twoMul (by decide : Odd 7)).right
  have hu7 := map_lmOrthoRound_diff_uniform ho7 b
  have hplain :
      (PMF.uniformOfFintype (ZMod 7)).map
          (fun t => (lmRound (fun _ => t) b).left - (lmRound (fun _ => t) b).right) =
        PMF.pure (b.left - b.right) := by
    simp only [lmRound_diff]
    exact PMF.map_const _ _
  have hne : (0 : ZMod 7) ≠ b.left - b.right := by decide
  refine ⟨?_, ?_, ?_, no_orthomorphism_of_sum_ne_zero (by decide),
    no_orthomorphism_of_sum_ne_zero (by decide)⟩
  · rw [hu7, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num
  · rw [hplain, PMF.pure_apply]
    simp
  · rw [hplain, PMF.pure_apply]
    simp [hne]

end CslibFrontierTests.Crypto.LaiMassey

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.LinearCryptanalysis

open Cslib Cslib.Crypto.LinearCryptanalysis Cslib.Probability.PMF

/- ### Concrete Majority and Plurality Tie Checks -/

-- Boneh–Shoup `t = 3` examples: `[0, 0, 1] ↦ 0` and `[0, 1, 1] ↦ 1`.
example :
    linearKeyBitEstimate ({0} : Finset (Fin 1)) ∅
      (fun i : Fin 3 => (fun _ => decide (i.val = 2), fun _ => false)) = false := by
  decide

example :
    linearKeyBitEstimate ({0} : Finset (Fin 1)) ∅
      (fun i : Fin 3 => (fun _ => decide (i.val ≠ 0), fun _ => false)) = true := by
  decide

-- `ProbComp.plurality false` tie-breaking: earliest maximal vote wins; `t = 0` yields `false`.
example :
    linearKeyBitEstimate ({0} : Finset (Fin 1)) ∅
      (fun i : Fin 2 => (fun _ => decide (i.val = 0), fun _ => false)) = true := by
  decide

example :
    linearKeyBitEstimate ({0} : Finset (Fin 1)) ∅
      (fun i : Fin 2 => (fun _ => decide (i.val = 1), fun _ => false)) = false := by
  decide

example :
    linearKeyBitEstimate ({0} : Finset (Fin 1)) ∅
      (fun i : Fin 0 => Fin.elim0 i) = false := by
  decide

/- ### Keyed Permutation (`ε = 1 / 2`) and Biased Cipher (`ε = 1 / 4`) -/

/-- Exact linear cipher given by XORing a 1-bit key via `Equiv.addRight`. -/
def addRightCipher (k m : BitString 1) : BitString 1 := Equiv.addRight k m

theorem hasLinearRelation_addRightCipher :
    HasLinearRelation addRightCipher {0} {0} {0} (1 / 2) := by
  intro k
  rw [toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have hcard :
      (Finset.univ.filter fun m : BitString 1 =>
        (parityOn {0} m ^^ parityOn {0} (addRightCipher k m)) = parityOn {0} k).card = 2 := by
    revert k
    decide
  rw [hcard]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one, Nat.cast_ofNat]
  norm_num

/-- Biased 2-bit cipher with 1-bit key: `m 0 ^^ E k m 0 = k 0` on `3 / 4` of plaintexts. -/
def biasedCipher (k : BitString 1) (m : BitString 2) : BitString 2 :=
  fun i => if i.val = 0 then if !m 0 && !m 1 then !(m 0 ^^ k 0) else m 0 ^^ k 0 else m 1

theorem hasLinearRelation_biasedCipher :
    HasLinearRelation biasedCipher {0} {0} {0} (1 / 4) := by
  intro k
  rw [toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have hcard :
      (Finset.univ.filter fun m : BitString 2 =>
        (parityOn {0} m ^^ parityOn {0} (biasedCipher k m)) = parityOn {0} k).card = 3 := by
    revert k
    decide
  rw [hcard]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

example (k : BitString 1) (t : ℕ) :
    1 - Real.exp (-2 * t * (1 / 4 : ℝ) ^ 2) ≤
      ((uniformOfFintype (Fin t → BitString 2)).toOuterMeasure
        {m : Fin t → BitString 2 |
          linearKeyBitEstimate {0} {0} (fun i => (m i, biasedCipher k (m i))) =
            parityOn {0} k}).toReal :=
  hasLinearRelation_biasedCipher.prob_linearKeyBitEstimate_ge (by norm_num) k t

-- Under `ProbComp.plurality false`, `(G, B)` ties resolve to `G` and `(B, G)` ties resolve to `B`,
-- so `biasedCipher` at `t = 2` has exact recovery probability `(9 + 3) / 16 = 3 / 4`.
example (k : BitString 1) :
    ((uniformOfFintype (Fin 2 → BitString 2)).toOuterMeasure
      {m : Fin 2 → BitString 2 |
        linearKeyBitEstimate {0} {0} (fun i => (m i, biasedCipher k (m i))) =
          parityOn {0} k}).toReal = 3 / 4 := by
  rw [toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have hcard :
      (Finset.univ.filter fun m : Fin 2 → BitString 2 =>
        linearKeyBitEstimate {0} {0} (fun i => (m i, biasedCipher k (m i))) =
          parityOn {0} k).card = 12 := by
    revert k
    decide
  rw [hcard]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/- ### Printed Eq. (4.15), 86% Remark, and Negative-Bias Counterexample -/

/-- The printed Boneh–Shoup bound (4.15), implied by `prob_linearKeyBitEstimate_ge`. -/
example {h n : ℕ}
    {E : BitString h → BitString n → BitString n} {S₀ S₁ : Finset (Fin n)}
    {S₂ : Finset (Fin h)} {ε : ℝ} (hrel : HasLinearRelation E S₀ S₁ S₂ ε) (hε : 0 ≤ ε)
    (k : BitString h) (t : ℕ) :
    1 - Real.exp (-((t : ℝ) * ε ^ 2 / 2)) ≤
      ((uniformOfFintype (Fin t → BitString n)).toOuterMeasure
        {m : Fin t → BitString n |
          linearKeyBitEstimate S₀ S₁ (fun i => (m i, E k (m i))) = parityOn S₂ k}).toReal := by
  refine le_trans ?_ (hrel.prob_linearKeyBitEstimate_ge hε k t)
  have hte : 0 ≤ (t : ℝ) * ε ^ 2 := by positivity
  have hexp : Real.exp (-2 * t * ε ^ 2) ≤ Real.exp (-((t : ℝ) * ε ^ 2 / 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Boneh–Shoup remark after Lemma 4.3: more than `4 / ε ^ 2` pairs give probability
`> 86 / 100`. -/
example {h n : ℕ}
    {E : BitString h → BitString n → BitString n} {S₀ S₁ : Finset (Fin n)}
    {S₂ : Finset (Fin h)} {ε : ℝ} (hrel : HasLinearRelation E S₀ S₁ S₂ ε) (hε : 0 < ε)
    (k : BitString h) {t : ℕ} (ht : 4 / ε ^ 2 < t) :
    (86 / 100 : ℝ) <
      ((uniformOfFintype (Fin t → BitString n)).toOuterMeasure
        {m : Fin t → BitString n |
          linearKeyBitEstimate S₀ S₁ (fun i => (m i, E k (m i))) = parityOn S₂ k}).toReal := by
  have hbound := hrel.prob_linearKeyBitEstimate_ge hε.le k t
  have h4 : 4 < (t : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp ht
  have hexp_lt : Real.exp (-2 * t * ε ^ 2) < Real.exp (-2) := by
    rw [Real.exp_lt_exp]
    linarith
  have hm2 : Real.exp (-2) < 14 / 100 := by
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2), hexp2]
    nlinarith
  linarith

-- Omitting `0 ≤ ε` falsifies both the `2 * t * ε ^ 2` bound and the printed (4.15) bound.
example :
    let E : BitString 1 → BitString 1 → BitString 1 := fun k m _ => !(m 0 ^^ k 0)
    HasLinearRelation E {0} {0} {0} (-1 / 2) ∧
      ((uniformOfFintype (Fin 1 → BitString 1)).toOuterMeasure
        {m : Fin 1 → BitString 1 |
          linearKeyBitEstimate {0} {0} (fun i => (m i, E (fun _ => false) (m i))) =
            parityOn {0} (fun _ : Fin 1 => false)}).toReal = 0 ∧
      (0 : ℝ) < 1 - Real.exp (-2 * (1 : ℕ) * (-1 / 2 : ℝ) ^ 2) ∧
      (0 : ℝ) < 1 - Real.exp (-(((1 : ℕ) : ℝ) * (-1 / 2 : ℝ) ^ 2 / 2)) := by
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩
  · have hzero : (1 / 2 : ℝ) + (-1 / 2) = 0 := by norm_num
    rw [hzero]
    exact ENNReal.toReal_nonneg
  · rw [toOuterMeasure_uniformOfFintype_toReal]
    simp only [Set.mem_ofPred_eq]
    have hcard :
        (Finset.univ.filter fun m : Fin 1 → BitString 1 =>
          linearKeyBitEstimate {0} {0}
            (fun i => (m i, (fun _ : Fin 1 => !(m i 0 ^^ false)))) =
              parityOn {0} (fun _ : Fin 1 => false)).card = 0 := by
      decide
    rw [hcard]
    simp
  · have : Real.exp (-2 * ((1 : ℕ) : ℝ) * (-1 / 2 : ℝ) ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · have : Real.exp (-(((1 : ℕ) : ℝ) * (-1 / 2 : ℝ) ^ 2 / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

end CslibFrontierTests.Crypto.LinearCryptanalysis

end
