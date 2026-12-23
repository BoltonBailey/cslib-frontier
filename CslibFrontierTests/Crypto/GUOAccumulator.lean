/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GUOAccumulator
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Crypto.Computational.GUOAccumulator.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.Accumulator.Concrete
import CslibFrontierTests.Crypto.Pairing

/-!
# GUO Accumulator and Strong-RSA Security Tests

Consolidated concrete accumulator checks and Strong-RSA security counterexamples.
-/

set_option linter.privateModule false

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GUOAccumulator

open Cslib.Crypto Turing.MultiTapeTM

/-- The hash of the examples: `0 ↦ 3`, `1 ↦ 5`, and every other element to `7`. -/
def testH : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | _ => 7

/- ### Commitment, membership proofs and the update -/

example : guoExponent testH {0, 1} = 15 := by decide

example : guoCommit 35 2 testH {0, 1} = 8 := by decide

/-- The membership proofs `π_0 = 2 ^ 5 = 32` and `π_1 = 2 ^ 3 = 8`. -/
example : guoSubsetWitness 35 2 testH {0, 1} {0} = 32 ∧
    guoSubsetWitness 35 2 testH {0, 1} {1} = 8 := by decide

example : guoVerifySubset 35 8 3 32 = true ∧ guoVerifySubset 35 8 5 8 = true := by decide

example : guoVerifySubset 35 (guoCommit 35 2 testH {0, 1}) (testH 0)
    (guoSubsetWitness 35 2 testH {0, 1} {0}) = true :=
  guoVerifySubset_singleton 35 2 testH (by decide)

/-- Inserting `2` raises the commitment to the power `7`: `8 ^ 7 ≡ 22`. -/
example : guoCommit 35 2 testH (insert 2 {0, 1}) = powMod 35 (guoCommit 35 2 testH {0, 1}) 7 :=
  guoCommit_insert 35 2 testH (by decide)

example : powMod 35 8 7 = 22 ∧ guoCommit 35 2 testH {0, 1, 2} = 22 := by decide

/- ### The commitment from a list -/

/-- Alice computes the commitment to `{0, 1}` from the list `[0, 1]` as `2 ^ (3 * 5) ≡ 8`; for a
list without duplicates the exponents agree by `List.prod_toFinset`. -/
example : guoCommit 35 2 testH [0, 1].toFinset = powMod 35 2 ([0, 1].map testH).prod :=
  congrArg (powMod 35 2) (List.prod_toFinset testH (by decide))

example : powMod 35 2 ([0, 1].map testH).prod = 8 := by decide

/-- Duplicates are erased before multiplying: `[0, 0]` lists the set `{0}`, whose commitment is
`2 ^ 3 = 8`, but the product along the list gives `2 ^ 9 ≡ 22`. -/
example : guoCommit 35 2 testH [0, 0].toFinset = 8 ∧ powMod 35 2 ([0, 0].map testH).prod = 22 := by
  decide

/- ### Non-membership proofs -/

/-- Alice's proof for `2`: `-γ = 6`, the inverse of `-15 ≡ 6` modulo `7`, and
`β = (6 * 15 + 1) / 7 = 13`, so `b = 2 ^ 13 ≡ 2`. -/
example : guoNonMemCoeff 7 15 = 6 ∧ guoNonMemWitness 35 2 7 15 = 2 := by
  unfold guoNonMemWitness guoNonMemCoeff BinaryGcd.modInv
  decide

/-- Bob's check: `2 ^ 7 ≡ 23 ≡ 2 * 8 ^ 6`. -/
example : guoVerifyNonMem 35 2 8 7 2 (-6) = true := by decide

example : guoVerifyNonMem 35 2 (guoCommit 35 2 testH {0, 1}) (testH 2)
    (guoNonMemWitness 35 2 (testH 2) (guoExponent testH {0, 1}))
    (-(guoNonMemCoeff (testH 2) (guoExponent testH {0, 1}) : ℤ)) = true :=
  guoVerifyNonMem_guoCommit 35 2 (by decide) (by norm_num [testH])
    (by simp [testH]; norm_num) (by simp [testH])

example : guoNonMemCoeff 7 15 < 7 := guoNonMemCoeff_lt (by norm_num) 15

/-- Alice's attempt for the member `0`, whose hash `3` divides `E = 15`, does not verify. -/
example : guoVerifyNonMem 35 2 8 3 (guoNonMemWitness 35 2 3 15)
    (-(guoNonMemCoeff 3 15 : ℤ)) = false := by
  unfold guoNonMemWitness guoNonMemCoeff BinaryGcd.modInv
  decide

/- ### Aggregation -/

/-- The membership proofs of `0` and `1` against the commitment `22` to `{0, 1, 2}`. -/
example : guoSubsetWitness 35 2 testH {0, 1, 2} {0} = 18 ∧
    guoSubsetWitness 35 2 testH {0, 1, 2} {1} = 22 := by decide

/-- Shamir's trick returns `23 = 2 ^ 7`, the aggregate proof of `{0, 1}`. -/
example : commonRoot 35 3 5 18 22 = 23 ∧ guoSubsetWitness 35 2 testH {0, 1, 2} {0, 1} = 23 := by
  unfold commonRoot BinaryGcd.modInv
  decide

example : guoVerifySubset 35 22 (3 * 5) (commonRoot 35 3 5 18 22) = true :=
  guoVerifySubset_commonRoot (by decide) (by decide) (by decide) (by decide)

example : guoVerifySubset 35 (guoCommit 35 2 testH {0, 1, 2}) (testH 0 * testH 1)
    (guoSubsetWitness 35 2 testH {0, 1, 2} {0, 1}) = true :=
  guoVerifySubset_pair 35 2 testH (by decide) (by decide) (by decide)

example : guoVerifySubset 35 (guoCommit 35 2 testH {0, 1, 2}) (guoExponent testH {0, 1})
    (guoSubsetWitness 35 2 testH {0, 1, 2} {0, 1}) = true :=
  guoVerifySubset_subsetWitness 35 2 testH (by decide)

/-- The aggregate splits: `23 ^ 5 ≡ 18`, the membership proof of `0`. -/
example : powMod 35 23 5 = 18 ∧ guoVerifySubset 35 22 3 (powMod 35 23 5) = true :=
  ⟨by decide, guoVerifySubset_split (f := 5) (by decide)⟩

/- ### The hypotheses are needed -/

/-- Aggregation needs a unit commitment: modulo `6`, `2` passes Bob's check against `c = 2`, which
is not a unit, with the exponents `3` and `5`, but Shamir's trick returns `4`, which fails with
`15`. -/
example : guoVerifySubset 6 2 3 2 = true ∧ guoVerifySubset 6 2 5 2 = true ∧
    commonRoot 6 3 5 2 2 = 4 ∧ guoVerifySubset 6 2 15 (commonRoot 6 3 5 2 2) = false := by
  unfold commonRoot BinaryGcd.modInv
  decide

/-- Alice's non-membership proof needs a unit base: for `(N, g, h, E) = (15, 3, 5, 6)` the
commitment `3 ^ 6 ≡ 9` is not a unit. -/
example : guoVerifyNonMem 15 3 (powMod 15 3 6) 5 (guoNonMemWitness 15 3 5 6)
    (-(guoNonMemCoeff 5 6 : ℤ)) = false := by
  unfold guoNonMemWitness guoNonMemCoeff BinaryGcd.modInv
  decide

/-- `guoVerifyNonMem_witness` needs `0 < h`: even though `Nat.Coprime 0 1` holds for
`(N, g, h, E) = (3, 2, 0, 1)`, Alice's executable formula
`(guoNonMemWitness 3 2 0 1, -(guoNonMemCoeff 0 1 : ℤ))` fails via `ℕ` junk defaults at `h = 0`
(`1 % 0 = 1`, truncating `0 - 1 = 0`, `BinaryGcd.modInv 0 0 = 0`, and `_ / 0 = 0`, returning
`(b, γ) = (1, 0)`). -/
example : guoNonMemCoeff 0 1 = 0 ∧ guoNonMemWitness 3 2 0 1 = 1 ∧
    guoVerifyNonMem 3 2 (powMod 3 2 1) 0 (guoNonMemWitness 3 2 0 1)
      (-(guoNonMemCoeff 0 1 : ℤ)) = false := by
  unfold guoNonMemWitness guoNonMemCoeff BinaryGcd.modInv
  decide

/-- By contrast, valid non-membership witnesses for `(N, g, h, E) = (3, 2, 0, 1)` (with
`c = powMod 3 2 1 = 2`) pass `guoVerifyNonMem`: both `(b, γ) = (1, 1)` (`1 * 2 % 3 = 2 % 3`) and
`(b, γ) = (1, -1)` (`1 = 2 * 2 % 3`). -/
example : Nat.Coprime 0 1 ∧
    guoVerifyNonMem 3 2 (powMod 3 2 1) 0 1 1 = true ∧
    guoVerifyNonMem 3 2 (powMod 3 2 1) 0 1 (-1) = true := by
  decide

/-- `guoVerifyNonMem_witness` holds for `h = 1`, so its hypothesis is `0 < h`, not `1 < h`. -/
example : guoVerifyNonMem 35 2 (powMod 35 2 15) 1 (guoNonMemWitness 35 2 1 15)
    (-(guoNonMemCoeff 1 15 : ℤ)) = true :=
  guoVerifyNonMem_witness (by decide) (by norm_num) (by decide)

/-- Primality: the hashes `4` and `2` are distinct and not coprime, in either order. -/
example : ¬ Nat.Coprime 4 (guoExponent (fun _ : ℕ => 2) {0}) ∧
    ¬ Nat.Coprime 2 (guoExponent (fun _ : ℕ => 4) {0}) := by decide

/-- With a collision, `gcd(H x, E) ≠ 1` exhibits it. -/
example : ∃ y ∈ ({0} : Finset ℕ), y ≠ 1 ∧ (fun _ : ℕ => 3) y = (fun _ : ℕ => 3) 1 :=
  exists_collision_of_not_coprime_guoExponent (by norm_num) (by simp; norm_num) (by decide)
    (by decide)

example : Nat.Coprime (testH 2) (guoExponent testH {0, 1}) :=
  coprime_guoExponent (by norm_num [testH]) (by simp [testH]; norm_num) (by simp [testH])

/-- The unit check on `c` is needed: `(c, a, b, γ) = (0, 0, 0, -1)` passes the membership check
and the equation of the non-membership check modulo `35`, for the hash `3`, but `0` is not a unit,
so `guoVerifyNonMem` rejects it. -/
example : guoVerifySubset 35 0 3 0 = true ∧ (powMod 35 0 3 == 2 * powMod 35 0 1 % 35) = true ∧
    guoVerifyNonMem 35 2 0 3 0 (-1) = false := by decide

/- ### The root from a membership and a non-membership proof -/

/-- Modulo `15` with `g = 2` and the hash `3`, `a = 2` is a membership proof against `c = 8`, and
`(b, γ) = (8, 0)` a non-membership proof, since `8 ^ 3 ≡ 2`. The root is `8`. -/
example : guoVerifySubset 15 8 3 2 = true ∧ guoVerifyNonMem 15 2 8 3 8 0 = true ∧
    guoForgeryRoot 15 2 8 0 = 8 := by decide

example : powMod 15 (guoForgeryRoot 15 2 8 0) 3 = 2 % 15 :=
  powMod_guoForgeryRoot (c := 8) (by decide) (by decide)

/-- With `γ = -1`: modulo `35` with `g = 32 = 2 ^ 5` and the hash `5`, `a = 3` proves membership
against `c = 3 ^ 5 ≡ 33`, and `(b, γ) = (6, -1)` non-membership, since `6 ^ 5 ≡ 6 ≡ 32 * 33`. The
root is `6 * 3⁻¹ ≡ 6 * 12 ≡ 2`. -/
example : guoVerifySubset 35 33 5 3 = true ∧ guoVerifyNonMem 35 32 33 5 6 (-1) = true ∧
    guoForgeryRoot 35 3 6 (-1) = 2 := by
  unfold guoForgeryRoot BinaryGcd.modInv
  decide

example : powMod 35 (guoForgeryRoot 35 3 6 (-1)) 5 = 32 % 35 :=
  powMod_guoForgeryRoot (c := 33) (by decide) (by decide)

/- ### Polynomial time -/

/-- `computableInPolyTime_guoVerifySubset` on all four inputs, read as nested pairs on `encNat`. -/
example : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => guoVerifySubset p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encNat (encProd encNat (encProd encNat encNat))) encBool :=
  computableInPolyTime_guoVerifySubset (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoVerifyNonMem` for `N = 35`, `g = 2`, `c = 8`, `h = 7`, with `b` read
from `encNat` and `γ` from `encIntBin`. -/
example : ComputableInPolyTime (fun p : ℕ × ℤ => guoVerifyNonMem 35 2 8 7 p.1 p.2)
    (encProd encNat encIntBin) encBool :=
  computableInPolyTime_guoVerifyNonMem (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoNonMemCoeff` on `(h, E)`, read as a pair on `encNat`: the natural
number `-γ`. -/
example : ComputableInPolyTime (fun p : ℕ × ℕ => guoNonMemCoeff p.1 p.2) (encProd encNat encNat)
    encNat :=
  computableInPolyTime_guoNonMemCoeff (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_neg_guoNonMemCoeff` for `h = 7`, with `E` read from `encNat`: Alice's `γ`
on `encIntBin`, the encoding in which `computableInPolyTime_guoVerifyNonMem` reads it. -/
example : ComputableInPolyTime (fun E : ℕ => -(guoNonMemCoeff 7 E : ℤ)) encNat encIntBin :=
  computableInPolyTime_neg_guoNonMemCoeff (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoNonMemWitness` on `(N, g, h, E)`, read as nested pairs on `encNat`. -/
example : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℕ × ℕ => guoNonMemWitness p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encNat (encProd encNat (encProd encNat encNat))) encNat :=
  computableInPolyTime_guoNonMemWitness (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoForgeryRoot` for `N = 35`, with `a`, `b` read from `encNat` and `γ`
from `encIntBin`. -/
example : ComputableInPolyTime (fun p : ℕ × ℕ × ℤ => guoForgeryRoot 35 p.1 p.2.1 p.2.2)
    (encProd encNat (encProd encNat encIntBin)) encNat :=
  computableInPolyTime_guoForgeryRoot (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `computableInPolyTime_guoCommit_toFinset` where Alice reads the modulus, the base and a list of
words, which may repeat, for a hash `H` on words computable in polynomial time. -/
example (H : List Bool → ℕ) (hH : ComputableInPolyTime H encBits encNat) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) => guoCommit p.1.1 p.1.2 H p.2.toFinset)
      (encProd (encProd encNat encNat) (encList encBits)) encNat :=
  computableInPolyTime_guoCommit_toFinset (by fun_prop) (by fun_prop) (by fun_prop) hH

/-- `computableInPolyTime_guoExponent_toFinset` supplies `E` for a list of words to the certificate
of Alice's non-membership proof. -/
example (H : List Bool → ℕ) (hH : ComputableInPolyTime H encBits encNat) :
    ComputableInPolyTime
      (fun l : List (List Bool) => guoNonMemWitness 35 2 7 (guoExponent H l.toFinset))
      (encList encBits) encNat :=
  computableInPolyTime_guoNonMemWitness (by fun_prop) (by fun_prop) (by fun_prop)
    (computableInPolyTime_guoExponent_toFinset (by fun_prop) hH)

end CslibFrontierTests.Crypto.GUOAccumulator

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GUOAccumulatorSecurity

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/- ### A forgery when the order is known -/

example : GUOForgery.isValid (fun _ => 3) ⟨15, 2⟩ ⟨8, [], 2, 8, 0⟩ = true := by decide

/-- The constant forgery `(c, x, a, (b, γ)) = (8, [], 2, (8, 0))` wins with probability `1` at
`(N, g) = (15, 2)` with `H = 3`. -/
theorem guoAccumulatorGame_const (n : ℕ) :
    guoAccumulatorGame (fun _ => PMF.pure ⟨15, 2⟩) (fun _ => 3)
      (fun _ _ => pure ⟨8, [], 2, 8, 0⟩) n = PMF.pure true := by
  have h : GUOForgery.isValid (fun _ => 3) ⟨15, 2⟩ ⟨8, [], 2, 8, 0⟩ = true := by decide
  simp [guoAccumulatorGame, h]

/-- The security theorem, applied to the constant forger above, shows that the strong RSA
assumption does not hold for the constant setup `(15, 2)`. -/
example : ¬ StrongRSA fun _ => PMF.pure ⟨15, 2⟩ := by
  intro hS
  have hA : GUOForger.IsPPT fun _ _ => pure ⟨8, [], 2, 8, 0⟩ :=
    (ComputableInPolyTime.const _).isPPTOn
  have hneg := hS.negligible_guoAccumulatorGame (H := fun _ => 3) (by simp)
    (ComputableInPolyTime.const _) hA
  simp only [guoAccumulatorGame_const] at hneg
  exact not_negligible_const (by simp [Game.succProbability]) hneg

/- ### `H x ≠ 1` is needed -/

/-- With `H = 1`, the forgery `(c, x, a, (b, γ)) = (1, [], 1, (2, 0))` wins with probability `1` at
`(N, g) = (4, 2)`, where the strong RSA assumption holds (`strongRSA_const_four_two` in
`CslibFrontierTests/Crypto/StrongRSA.lean`). -/
example (n : ℕ) :
    guoAccumulatorGame (fun _ => PMF.pure ⟨4, 2⟩) (fun _ => 1)
      (fun _ _ => pure ⟨1, [], 1, 2, 0⟩) n = PMF.pure true := by
  have h : GUOForgery.isValid (fun _ => 1) ⟨4, 2⟩ ⟨1, [], 1, 2, 0⟩ = true := by decide
  simp [guoAccumulatorGame, h]

end CslibFrontierTests.Crypto.GUOAccumulatorSecurity

namespace CslibFrontierTests.Crypto.AccumulatorConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Primitives.Accumulator Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.CatalanoFioreVC Cslib.Crypto.Protocols.KZG
open scoped NNReal ENNReal

private theorem three_pow_mod_four (m : ℕ) : 3 ^ m % 4 = 1 ∨ 3 ^ m % 4 = 3 := by
  induction m with
  | zero => left; decide
  | succ k ih =>
    rcases ih with h | h <;> simp [pow_succ, Nat.mul_mod, h]

private theorem isStrongRSASolution_four_two_false (x e : ℕ) :
    isStrongRSASolution ⟨4, 2⟩ (x, e) = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [isStrongRSASolution, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨hpow, he⟩
  rw [powMod_of_ne_zero (by decide), Nat.pow_mod] at hpow
  rcases e with _ | _ | k
  · simp at hpow
  · exact he rfl
  · have hlt : x % 4 < 4 := Nat.mod_lt x (by decide)
    rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
      rw [h] at hpow
    · simp [pow_succ] at hpow
    · simp at hpow
    · have h2 : 2 ^ (k + 2) % 4 = 0 := by
        have : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
        rw [this, Nat.mul_mod_right]
      simp [h2] at hpow
    · rcases three_pow_mod_four (k + 2) with h3 | h3 <;> simp [h3] at hpow

private theorem strongRSA_succWithin_four_two {Resource : Type*}
    (Within : ℕ → Resource → StrongRSAAdversary → Prop) :
    Game.SuccWithin (strongRSAGame fun _ => PMF.pure ⟨4, 2⟩) Within (fun _ _ => 0) := by
  intro n _ adv _
  have h0 :
      Game.succProbability
          (Game.witnessSearch (PMF.pure (⟨4, 2⟩ : GUOParams)) id isStrongRSASolution (adv n)) =
        0 :=
    Game.succProbability_witnessSearch_eq_zero
      (fun p hp w => by
        rw [PMF.mem_support_pure_iff] at hp
        subst hp
        exact isStrongRSASolution_four_two_false w.1 w.2)
      (adv n)
  simpa [strongRSAGame, Game.withSetup, Game.witnessSearch] using h0.le

private noncomputable def guoFourTwoSetup : ℕ → PMF GUOParams := fun _ => PMF.pure ⟨4, 2⟩

private noncomputable def exactFinsetAcc :
    UniversalAccumulator Unit ℕ (Finset ℕ) Unit Unit where
  setup := PMF.pure ()
  eval _ S := S
  add _ _ acc y := insert y acc
  delete _ _ acc y := acc.erase y
  proveMem _ _ _ := ()
  verifyMem _ acc x _ := decide (x ∈ acc)
  updateMemOnAdd _ _ _ _ _ _ := ()
  updateMemOnDelete _ _ _ _ _ _ _ := ()
  proveNonMem _ _ _ := ()
  verifyNonMem _ acc x _ := decide (x ∉ acc)
  updateNonMemOnAdd _ _ _ _ _ _ := ()
  updateNonMemOnDelete _ _ _ _ _ _ _ := ()

private noncomputable def trivialAcc : UniversalAccumulator Unit ℕ Unit Unit Unit where
  setup := PMF.pure ()
  eval _ _ := ()
  add _ _ _ _ := ()
  delete _ _ _ _ := ()
  proveMem _ _ _ := ()
  verifyMem _ _ _ _ := true
  updateMemOnAdd _ _ _ _ _ _ := ()
  updateMemOnDelete _ _ _ _ _ _ _ := ()
  proveNonMem _ _ _ := ()
  verifyNonMem _ _ _ _ := true
  updateNonMemOnAdd _ _ _ _ _ _ := ()
  updateNonMemOnDelete _ _ _ _ _ _ _ := ()

private noncomputable def exactHomogVC : VectorCommitment Unit 1 Bool Bool Unit Unit where
  setup := PMF.pure ()
  commit _ m := m 0
  openAt _ _ _ := ()
  verify _ C _ mi _ := decide (C = mi)
  updateCommit _ _ _ _ _ newMsg := newMsg
  updateOpen _ _ _ _ _ _ _ := ()

private noncomputable def exactVecTopVC :
    VectorCommitment Unit 2 Bool (Fin 2 → Bool) Unit Unit where
  setup := PMF.pure ()
  commit _ m := m
  openAt _ _ _ := ()
  verify _ C i mi _ := decide (C i = mi)
  updateCommit _ C _ j _ newMsg := Function.update C j newMsg
  updateOpen _ _ _ _ _ _ _ := ()

private noncomputable def exactSubVC :
    SubvectorCommitment Unit 2 Bool (Fin 2 → Bool) Unit Unit Unit where
  toVectorCommitment := exactVecTopVC
  openSubvector _ _ _ := ()
  verifySubvector _ C I vals _ := decide (∀ i ∈ I, C i = vals i)

private noncomputable def trivialBitVC : VectorCommitment Unit 2 Bool Unit Unit Unit where
  setup := PMF.pure ()
  commit _ _ := ()
  openAt _ _ _ := ()
  verify _ _ _ _ _ := true
  updateCommit _ _ _ _ _ _ := ()
  updateOpen _ _ _ _ _ _ _ := ()

-- Unconditional Strong-RSA concrete bounds and `H = 1` / collision separations on `(4, 2)`.
example :
    let Hprime : ℕ → Bool → ℕ := fun _ b => if b then 3 else 5
    Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (UniversalForgery Bool ℕ ℕ GUONonMemProof)) n =>
          (guoUniversalAccumulator (guoFourTwoSetup n) (Hprime n)).universalSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (NonMemForgery Bool GUONonMemProof)) n =>
          (guoUniversalAccumulator (guoFourTwoSetup n) (Hprime n)).nonMemSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro Hprime
  refine ⟨?_, ?_⟩
  · exact succWithin_guoUniversalAccumulator_universalSoundness_of_strongRSA
      guoFourTwoSetup Hprime (fun _ b => by cases b <;> decide)
      (strongRSA_succWithin_four_two fun _ _ _ => True)
  · exact succWithin_guoUniversalAccumulator_nonMemSoundness_of_strongRSA
      guoFourTwoSetup Hprime (fun _ b => by cases b <;> decide)
      (strongRSA_succWithin_four_two fun _ _ _ => True)

example :
    let Hone : ℕ → Bool → ℕ := fun _ b => if b then 3 else 1
    ¬ Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (UniversalForgery Bool ℕ ℕ GUONonMemProof)) n =>
          (guoUniversalAccumulator (guoFourTwoSetup n) (Hone n)).universalSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro Hone
  refine not_succWithin_guoUniversalAccumulator_universalSoundness_of_hash_one
    guoFourTwoSetup Hone (fun _ _ _ => True) (fun _ _ => (1 : ℝ≥0) / 2)
    (n₀ := 0) (r₀ := ()) false rfl
    (fun p hp => by
      rw [guoFourTwoSetup, PMF.mem_support_pure_iff] at hp
      subst hp
      decide)
    (fun _ p => pure ⟨1, false, 1, ⟨p.base % p.modulus, 0⟩⟩)
    (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)

example :
    let Hcol : ℕ → Bool → ℕ := fun _ _ => 3
    Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (NonMemForgery Bool GUONonMemProof)) n =>
          (guoUniversalAccumulator (guoFourTwoSetup n) (Hcol n)).nonMemSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ¬ Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (MemForgery Bool ℕ)) n =>
          (guoUniversalAccumulator (guoFourTwoSetup n)
            (Hcol n)).toDynamicAccumulator.memSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro Hcol
  refine ⟨?_, ?_⟩
  · exact succWithin_guoUniversalAccumulator_nonMemSoundness_of_strongRSA
      guoFourTwoSetup Hcol (fun _ _ => by decide)
      (strongRSA_succWithin_four_two fun _ _ _ => True)
  · exact not_succWithin_guoUniversalAccumulator_memSoundness_of_hash_collision
      guoFourTwoSetup Hcol (fun _ _ _ => True) (fun _ _ => (1 : ℝ≥0) / 2)
      (n₀ := 0) (r₀ := ()) (by decide : (false : Bool) ≠ true) rfl
      (fun _ p => pure ⟨{false}, true, p.base⟩)
      (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)

-- Known-order universal and non-membership probability-1 breaks at `(N, g) = (15, 2)`.
example :
    let setup : ℕ → PMF GUOParams := fun _ => PMF.pure ⟨15, 2⟩
    let H : ℕ → Unit → ℕ := fun _ _ => 3
    ¬ Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (UniversalForgery Unit ℕ ℕ GUONonMemProof)) n =>
          (guoUniversalAccumulator (setup n) (H n)).universalSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ Game.SuccWithin
        (fun (adv : ℕ → GUOParams → ProbComp (NonMemForgery Unit GUONonMemProof)) n =>
          (guoUniversalAccumulator (setup n) (H n)).nonMemSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro setup H
  let u : GUOParams → ℕ := fun _ => 4
  have hord : ∀ p ∈ (setup 0).support,
      1 < p.modulus ∧ 0 < u p ∧ p.base ^ u p ≡ 1 [MOD p.modulus] ∧
        Nat.Coprime (H 0 ()) (u p) := by
    intro p hp
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    refine ⟨by decide, by decide, ?_, by decide⟩
    decide
  refine ⟨?_, ?_⟩
  · exact not_succWithin_guoUniversalAccumulator_universalSoundness_of_knownOrder
      setup H (fun _ _ _ => True) (fun _ _ => (1 : ℝ≥0) / 2) (n₀ := 0) (r₀ := ()) () u hord
      (fun _ p => pure ⟨1, (), 1, ⟨knownOrderRoot p.modulus (u p) (H 0 ()) p.base, 0⟩⟩)
      (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)
  · exact not_succWithin_guoUniversalAccumulator_nonMemSoundness_of_knownOrder
      setup H (fun _ _ _ => True) (fun _ _ => (1 : ℝ≥0) / 2) (n₀ := 0) (r₀ := ()) () u hord
      (fun _ p => pure ⟨{()}, (), ⟨knownOrderRoot p.modulus (u p) (H 0 ()) p.base, 0⟩⟩)
      (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)

-- Non-vacuous exact (`ε = 0`) vs trivial (`= 1`) accumulator and VC / Verkle separations.
example :
    Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (UniversalForgery ℕ (Finset ℕ) Unit Unit)) n =>
          exactFinsetAcc.universalSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (MemForgery ℕ Unit)) n =>
          exactFinsetAcc.toDynamicAccumulator.memSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (NonMemForgery ℕ Unit)) n =>
          exactFinsetAcc.nonMemSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ¬ Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (MemForgery ℕ Unit)) n =>
          trivialAcc.toDynamicAccumulator.memSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  have huniv : Game.SuccWithin
      (fun (adv : ℕ → Unit → ProbComp (UniversalForgery ℕ (Finset ℕ) Unit Unit)) n =>
        exactFinsetAcc.universalSoundnessGame (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun n _ adv _ => (UniversalAccumulator.succProbability_universalSoundnessGame_eq_zero
      (A := exactFinsetAcc) (fun _ _ f ⟨hm, hn⟩ => by
        simp only [exactFinsetAcc, decide_eq_true_eq] at hm hn
        exact hn hm) (adv n)).le
  refine ⟨huniv, ?_, ?_, ?_⟩
  · exact UniversalAccumulator.succWithin_memSoundnessGame_of_universalSoundness
      (fun _ => exactFinsetAcc)
      (fun _ _ _ _ _ _ _ hx => by simp [exactFinsetAcc, hx]) huniv
  · exact UniversalAccumulator.succWithin_nonMemSoundnessGame_of_universalSoundness
      (fun _ => exactFinsetAcc)
      (fun _ _ _ _ _ _ hx => by simp [exactFinsetAcc, hx]) huniv
  · exact not_succWithin_memSoundnessGame_of_forger (fun _ => trivialAcc.toDynamicAccumulator)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2)
      (n₀ := 0) (r₀ := ()) (fun _ => ⟨∅, 0, ()⟩) (fun _ _ => ⟨Finset.notMem_empty 0, rfl⟩)
      (fun _ _ => pure ⟨∅, 0, ()⟩) (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)

example :
    let vtHet : VerkleTree Unit 2 1 Bool (Fin 2 → Bool) Bool Unit Unit Unit Unit :=
      ⟨exactVecTopVC, exactHomogVC, rfl⟩
    Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (PositionEquivocation 2 Bool (Fin 2 → Bool) Unit)) n =>
          exactSubVC.toVectorCommitment.positionBindingGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (VerkleEquivocation 1 1 Bool Bool Bool Unit Unit)) n =>
          (VerkleTree.homogeneous exactHomogVC).positionBindingGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → Unit →
            ProbComp (VerkleEquivocation 2 1 Bool (Fin 2 → Bool) Bool Unit Unit)) n =>
          vtHet.positionBindingGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ¬ Game.SuccWithin
        (fun (adv : ℕ → Unit → ProbComp (PositionEquivocation 2 Bool Unit Unit)) n =>
          trivialBitVC.positionBindingGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro vtHet
  have hsub : Game.SuccWithin
      (fun (adv : ℕ → Unit → ProbComp (SubvectorEquivocation 2 Bool (Fin 2 → Bool) Unit)) n =>
        exactSubVC.subvectorBindingGame (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun n _ adv _ => (SubvectorCommitment.succProbability_subvectorBindingGame_eq_zero
      (svc := exactSubVC) (fun _ _ eqv ⟨⟨i, hi, hne⟩, hv₁, hv₂⟩ => by
        simp only [exactSubVC, exactVecTopVC, decide_eq_true_eq] at hv₁ hv₂
        exact hne ((hv₁ i hi).symm.trans (hv₂ i hi))) (adv n)).le
  have hhomog : Game.SuccWithin
      (fun (adv : ℕ → Unit → ProbComp (PositionEquivocation 1 Bool Bool Unit)) n =>
        exactHomogVC.positionBindingGame (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun n _ adv _ => (VectorCommitment.succProbability_positionBindingGame_eq_zero
      (vc := exactHomogVC) (fun _ _ eqv ⟨hne, hv₁, hv₂⟩ => by
        simp only [exactHomogVC, decide_eq_true_eq] at hv₁ hv₂
        exact hne (hv₁.symm.trans hv₂)) (adv n)).le
  have htop : Game.SuccWithin
      (fun (adv : ℕ → Unit → ProbComp (PositionEquivocation 2 Bool (Fin 2 → Bool) Unit)) n =>
        exactVecTopVC.positionBindingGame (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun n _ adv _ => (VectorCommitment.succProbability_positionBindingGame_eq_zero
      (vc := exactVecTopVC) (fun _ _ eqv ⟨hne, hv₁, hv₂⟩ => by
        simp only [exactVecTopVC, decide_eq_true_eq] at hv₁ hv₂
        exact hne (hv₁.symm.trans hv₂)) (adv n)).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact SubvectorCommitment.succWithin_positionBindingGame_of_subvectorBinding
      (fun _ => exactSubVC)
      (fun _ _ _ C i vals _ => by
        rcases i with ⟨_ | _ | _, hi⟩ <;> simp [exactSubVC, exactVecTopVC]
        omega)
      hsub
  · exact VerkleTree.succWithin_positionBindingGame_homogeneous (fun _ => exactHomogVC) hhomog
  · have hv := VerkleTree.succWithin_positionBindingGame (fun _ => vtHet) htop hhomog
    exact fun n _ adv _ => by simpa using hv n ((), ()) adv ⟨trivial, trivial⟩
  · exact not_succWithin_positionBindingGame_of_equivocator (fun _ => trivialBitVC)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2)
      (n₀ := 0) (r₀ := ()) (fun _ => ⟨(), 0, false, true, (), ()⟩)
      (fun _ _ => ⟨by decide, rfl, rfl⟩)
      (fun _ _ => pure ⟨(), 0, false, true, (), ()⟩) (fun _ _ => ProbComp.eval_pure _)
      trivial (by norm_num)

-- Colliding-hash probability-1 sharpness on `merkleDynamicAccumulator` and `merkleVC`.
example :
    let keyDist : ℕ → PMF (List Bool) := fun _ => PMF.pure []
    let Hconst : List Bool → List Bool → List Bool := fun _ _ => []
    let enc : ∀ _ : ℕ, Bool ↪ List Bool := fun _ => ⟨fun b => [b], fun _ _ h => by simpa using h⟩
    ¬ Game.SuccWithin
        (fun (adv : ℕ → List Bool → ProbComp (MemForgery Bool MerkleMemWitness)) n =>
          (merkleDynamicAccumulator (keyDist n) Hconst (enc n)).memSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ Game.SuccWithin
        (fun (adv : ℕ → List Bool →
            ProbComp (PositionEquivocation 1 (List Bool) (List Bool) (List (List Bool)))) n =>
          (merkleVC (keyDist n) Hconst 1).positionBindingGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro keyDist Hconst enc
  refine ⟨?_, ?_⟩
  · exact not_succWithin_merkleDynamicAccumulator_memSoundness_of_collision keyDist Hconst enc
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2)
      (n₀ := 0) (r₀ := ()) (by decide : (false : Bool) ≠ true) (fun _ _ => rfl)
      (fun _ _ => pure ⟨{false}, true, ⟨0, []⟩⟩)
      (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)
  · exact not_succWithin_merkleVC_positionBinding_of_collision keyDist Hconst (fun _ => 1)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2)
      (n₀ := 0) (r₀ := ()) rfl (by decide : ([] : List Bool) ≠ [true]) (fun _ _ => rfl)
      (fun _ k => pure ⟨Hconst k [], 0, [], [true], [], []⟩)
      (fun _ _ => ProbComp.eval_pure _) trivial (by norm_num)

-- Non-vacuous Merkle concrete `Game.SuccWithin` with injective `H k x = x`.
example :
    let keyDist : ℕ → PMF (List Bool) := fun _ => PMF.pure []
    let Hinj : List Bool → List Bool → List Bool := fun _ x => x
    let enc : ∀ _ : ℕ, Bool ↪ List Bool := fun _ => ⟨fun b => [b], fun _ _ h => by simpa using h⟩
    Game.SuccWithin
        (fun (adv : ℕ → List Bool → ProbComp (MemForgery Bool MerkleMemWitness)) n =>
          (merkleDynamicAccumulator (keyDist n) Hinj (enc n)).memSoundnessGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun (adv : ℕ → List Bool →
            ProbComp (PositionEquivocation 2 (List Bool) (List Bool) (List (List Bool)))) n =>
          (merkleVC (keyDist n) Hinj 2).positionBindingGame (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro keyDist Hinj enc
  have hCR : Game.SuccWithin (collisionGameFor keyDist Hinj (fun _ _ _ => true))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
    intro n _ adv _
    have h0 :
        Game.succProbability (collisionGameFor keyDist Hinj (fun _ _ _ => true) adv n) = 0 := by
      simp only [collisionGameFor, Game.withSetup, collisionExperiment]
      exact Game.succProbability_witnessSearch_eq_zero
        (fun k _ pair => Bool.eq_false_iff.mpr fun h => by
          simp [isCollisionFor, Hinj] at h)
        (adv n)
    exact h0.le
  exact ⟨succWithin_merkleDynamicAccumulator_memSoundness_of_collision keyDist Hinj enc hCR,
    succWithin_merkleVC_positionBinding_of_collision keyDist Hinj (fun _ => 2) hCR⟩

-- Non-vacuous Catalano–Fiore concrete `Game.SuccWithin` over `ℤˣ` (`-1` has no square root).
example :
    let pp₀ : CFParams ℤˣ 1 := ⟨-1, fun _ => 2⟩
    let setup : ℕ → PMF (CFParams ℤˣ 1) := fun _ => PMF.pure pp₀
    Game.SuccWithin
      (fun (adv : ℕ → CFParams ℤˣ 1 → ProbComp (PositionEquivocation 1 ℤ ℤˣ ℤˣ)) n =>
        (catalanoFioreVC (setup n)).positionBindingGame (adv n))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro pp₀ setup
  refine succWithin_catalanoFioreVC_positionBinding_of_rootExtraction setup
    (Within := fun (_ : ℕ) (_ : Unit) _ => True) (ε := fun _ _ => 0)
    (fun _ pp hp => by
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by norm_num⟩)
    fun n _ solver _ => ?_
  have h0 : Game.succProbability
      (Game.witnessSearch (setup n) id
        (fun pp w => decide (w.root ^ pp.exponents w.index = pp.base)) (solver n)) = 0 :=
    Game.succProbability_witnessSearch_eq_zero
      (fun pp hp w => by
        rw [PMF.mem_support_pure_iff] at hp
        subst hp
        rcases Int.units_eq_one_or w.root with h | h <;> simp [pp₀, h])
      (solver n)
  exact h0.le

-- Non-vacuous `kzgTrapdoorGame` break (fixed `τ = 2`) and `SuccWithin` transfer (`kzgSubvectorVC`).
example :
    let desc5 : PrimeFieldGroups.PrimeDesc := ⟨5, by norm_num⟩
    let d : ℕ → ℕ := fun _ => 1
    let τPure : ℕ → PMF (ZMod (Pairing.primePairing.G₀.order desc5)) := fun _ => PMF.pure 2
    let τUnif : ℕ → PMF (ZMod (Pairing.primePairing.G₀.order desc5)) :=
      fun _ => PMF.uniformOfFintype (ZMod 5)
    let ω : ∀ _ : ℕ, Fin 2 → ZMod (Pairing.primePairing.G₀.order desc5) :=
      fun _ i => (i : ZMod 5)
    ¬ Game.SuccWithin (kzgTrapdoorGame Pairing.primePairing (fun _ => desc5) d τPure)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) ∧
      Game.SuccWithin
        (fun (adv : ℕ → KZGSRS Pairing.primePairing desc5 1 →
            ProbComp (PositionEquivocation 2 (ZMod (Pairing.primePairing.G₀.order desc5))
              (Pairing.primePairing.G₀.Carrier desc5)
              (Pairing.primePairing.G₀.Carrier desc5))) n =>
          (kzgSubvectorVC Pairing.primePairing desc5 1 (τUnif n)
            (ω n)).toVectorCommitment.positionBindingGame (adv n))
        (fun n (_ : Unit) adv => ∃ w, ∀ srs,
          ProbComp.eval (kzgVCExtractTrapdoor (ω n) <$> adv n srs) = PMF.pure w)
        (fun _ _ => (1 : ℝ≥0) / 5) := by
  intro desc5 d τPure τUnif ω
  have hbreak :
      ¬ Game.SuccWithin (kzgTrapdoorGame Pairing.primePairing (fun _ => desc5) d τPure)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
    let solver : ∀ _ : ℕ, KZGSRS Pairing.primePairing desc5 1 →
        ProbComp (KZGTrapdoorWitness Pairing.primePairing desc5) :=
      fun _ _ => pure ⟨1, (1 : ZMod 5)⟩
    have hg : kzgTrapdoorGame Pairing.primePairing (fun _ => desc5) d τPure solver 0 =
        PMF.pure true :=
      Game.witnessSearch_eq_pure_true (fun _ => ⟨1, (1 : ZMod 5)⟩)
        (fun τ hτ => by
          rw [PMF.mem_support_pure_iff] at hτ
          subst hτ
          have hgen : Pairing.primePairing.G₀.generator desc5 = (1 : ZMod 5) := rfl
          simp only [decide_eq_true_eq]
          refine ⟨by decide, ?_⟩
          change (1 : ZMod 5) = ((2 : ZMod 5) - 1)⁻¹ • Pairing.primePairing.G₀.generator desc5
          rw [hgen, show (2 : ZMod 5) - 1 = 1 by decide]
          simp)
        (fun _ _ => ProbComp.eval_pure _)
    exact Game.SuccWithin.not_of_lt 0 () solver trivial
      (by simpa [hg, Game.succProbability] using (by norm_num : (1 : ℝ≥0) / 2 < 1))
  refine ⟨hbreak, ?_⟩
  refine succWithin_kzgSubvectorVC_positionBinding_of_trapdoorSearch (d := d)
    (Within := fun n (_ : Unit) solver => ∃ w, ∀ srs, ProbComp.eval (solver n srs) = PMF.pure w)
    (ε := fun _ _ => (1 : ℝ≥0) / 5) τUnif ω ?_
  intro n _ solver ⟨w, hw⟩
  rw [kzgTrapdoorGame, Game.witnessSearch, Game.withSetup, Game.succProbability]
  simp_rw [ProbComp.eval_bind, ProbComp.eval_pure, hw, PMF.pure_bind]
  rw [PMF.bind_apply]
  classical
  simp only [PMF.pure_apply, mul_ite, mul_one, mul_zero, eq_comm (a := true), decide_eq_true_eq]
  have : Fact (Nat.Prime 5) := ⟨desc5.property⟩
  have hle :
      ∑' τ : ZMod 5, (if τ ≠ w.point ∧
          w.witness = (τ - w.point)⁻¹ • Pairing.primePairing.G₀.generator desc5
        then τUnif n τ else 0) ≤ (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞) := by
    have huniq : ∀ τ : ZMod 5,
        τ ≠ w.point ∧ w.witness = (τ - w.point)⁻¹ • Pairing.primePairing.G₀.generator desc5 →
        τ = w.point + w.witness⁻¹ := by
      intro τ h
      have hgen : Pairing.primePairing.G₀.generator desc5 = (1 : ZMod 5) := rfl
      have hw' : w.witness = (τ - w.point)⁻¹ := by simpa [hgen] using h.2
      calc τ = w.point + (τ - w.point) := by ring
        _ = w.point + ((τ - w.point)⁻¹)⁻¹ := by rw [inv_inv]
        _ = w.point + w.witness⁻¹ := by rw [hw']
    calc ∑' τ : ZMod 5, (if τ ≠ w.point ∧
            w.witness = (τ - w.point)⁻¹ • Pairing.primePairing.G₀.generator desc5
          then τUnif n τ else 0)
        ≤ ∑' τ : ZMod 5, (if τ = w.point + w.witness⁻¹ then (5 : ℝ≥0∞)⁻¹ else 0) := by
          refine tsum_le_tsum fun τ => ?_
          split_ifs with h1 h2 h2
          · dsimp only [τUnif]
            rw [PMF.uniformOfFintype_apply, ZMod.card]
            norm_num
          · exact absurd (huniq τ h1) h2
          · exact zero_le
          · rfl
      _ = (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ≥0∞) := by simp
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)

-- Positive boundary witness: honest full-vector KZG subvector opening at `d = 2, q = 2` accepts.
example (τ : ZMod 5) :
    let desc5 : PrimeFieldGroups.PrimeDesc := ⟨5, by norm_num⟩
    let ω : Fin 2 → ZMod (Pairing.primePairing.G₀.order desc5) := fun i => (i : ZMod 5)
    let vc := kzgSubvectorVC Pairing.primePairing desc5 2 (PMF.pure τ) ω
    let srs := KZGSRS.setup Pairing.primePairing desc5 2 τ
    let m : Fin 2 → ZMod (Pairing.primePairing.G₀.order desc5) := ![3, 1]
    vc.verifySubvector srs (vc.commit srs m) Finset.univ m
      (vc.openSubvector srs m Finset.univ) = true := by
  intro desc5 ω vc srs m
  have hω : Function.Injective ω := by decide
  exact kzgSubvectorVC_subvectorCorrect (PMF.pure τ) hω le_rfl srs ⟨τ, rfl⟩ m
    (fun _ => trivial) Finset.univ

-- Negative in-regime witness: at `d = 2, q = 2` (`τ = 2`), a false subvector opening `![0, 1]`
-- with proof `0` against commitment `0` is rejected.
example :
    let desc5 : PrimeFieldGroups.PrimeDesc := ⟨5, by norm_num⟩
    let ω : Fin 2 → ZMod (Pairing.primePairing.G₀.order desc5) := fun i => (i : ZMod 5)
    let vc := kzgSubvectorVC Pairing.primePairing desc5 2 (PMF.pure 2) ω
    let srs := KZGSRS.setup Pairing.primePairing desc5 2 2
    vc.verifySubvector srs 0 Finset.univ ![0, 1] 0 = false := by
  intro desc5 ω vc srs
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨desc5.property⟩
  have hω : Function.Injective ω := by decide
  have hinterp : _root_.Lagrange.interpolate (Finset.univ.image ω) id
      (Function.extend ω (![0, 1] : Fin 2 → ZMod 5) (fun _ => 0)) = Polynomial.X := by
    have hdeg : (Polynomial.X : Polynomial (ZMod 5)).degree < (Finset.univ.image ω).card := by
      rw [Polynomial.degree_X, Finset.card_image_of_injective _ hω, Finset.card_univ,
        Fintype.card_fin]
      exact_mod_cast (by decide : 1 < 2)
    have heq := (_root_.Lagrange.eq_interpolate (f := (Polynomial.X : Polynomial (ZMod 5)))
      (s := Finset.univ.image ω) (v := id) Function.injective_id.injOn hdeg).symm
    refine (_root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun z hz => ?_).trans heq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [hω.extend_apply, Polynomial.eval_X]
    rcases i with ⟨_ | _ | _, hi⟩
    · rfl
    · rfl
    · omega
  rw [Bool.eq_false_iff]
  intro hv
  dsimp only [vc, kzgSubvectorVC] at hv
  rw [kzgVerifyMulti_eq_true_iff, hinterp,
    kzgCommit_setup (P := Pairing.primePairing) (desc := desc5) (d := 2)
      (by simp : (Polynomial.X : Polynomial (ZMod 5)).natDegree ≤ 2)] at hv
  have hpair := hv.2
  rw [Polynomial.eval_X, zero_sub, map_neg, LinearMap.neg_apply, map_zero, LinearMap.zero_apply,
    ← one_smul (ZMod (Pairing.primePairing.G₀.order desc5))
      (Pairing.primePairing.G₁.generator desc5),
    Pairing.primePairing.pair_smul_generator_smul_generator, mul_one, neg_eq_zero] at hpair
  have hgt : Pairing.primePairing.GT.generator desc5 = (1 : ZMod 5) := rfl
  rw [hgt, smul_eq_mul, mul_one] at hpair
  exact h2ne hpair

-- Negative boundary witness: the forged `q = d + 1` subvector equivocation
-- `⟨0, univ, ![0, 0], ![0, 1], 0, g₀⟩` is rejected for every `τ` and wins with probability `0`.
example (τDist : PMF (ZMod 5)) (τ : ZMod 5) :
    let desc5 : PrimeFieldGroups.PrimeDesc := ⟨5, by norm_num⟩
    let ω : Fin 2 → ZMod (Pairing.primePairing.G₀.order desc5) := fun i => (i : ZMod 5)
    let vc := kzgSubvectorVC Pairing.primePairing desc5 1 τDist ω
    let srs := KZGSRS.setup Pairing.primePairing desc5 1 τ
    let eqv : SubvectorEquivocation 2 (ZMod (Pairing.primePairing.G₀.order desc5))
        (Pairing.primePairing.G₀.Carrier desc5) (Pairing.primePairing.G₀.Carrier desc5) :=
      ⟨0, Finset.univ, ![0, 0], ![0, 1], 0, Pairing.primePairing.G₀.generator desc5⟩
    vc.verifySubvector srs 0 Finset.univ ![0, 1] (Pairing.primePairing.G₀.generator desc5) = false ∧
      Game.succProbability (vc.subvectorBindingGame (fun _ => pure eqv)) = 0 := by
  intro desc5 ω vc srs eqv
  have hcard : ¬ (Finset.univ.image ω).card ≤ 1 := by
    have hω : Function.Injective ω := by decide
    rw [Finset.card_image_of_injective _ hω, Finset.card_univ, Fintype.card_fin]
    omega
  have hrej (τ' : ZMod 5) :
      vc.verifySubvector (KZGSRS.setup Pairing.primePairing desc5 1 τ') 0 Finset.univ ![0, 1]
        (Pairing.primePairing.G₀.generator desc5) = false := by
    rw [Bool.eq_false_iff]
    intro hv
    dsimp only [vc, kzgSubvectorVC] at hv
    exact hcard ((kzgVerifyMulti_eq_true_iff ..).mp hv).1
  refine ⟨hrej τ, ?_⟩
  have hgame : vc.subvectorBindingGame (fun _ => pure eqv) = PMF.pure false := by
    have hfalse (τ' : ZMod 5) :
        vc.isSubvectorEquivocation (KZGSRS.setup Pairing.primePairing desc5 1 τ') eqv = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [vc.isSubvectorEquivocation_eq_true_iff] at h
      exact Bool.false_ne_true ((hrej τ').symm.trans h.2.2)
    simp only [SubvectorCommitment.subvectorBindingGame, Game.witnessSearch, Game.withSetup,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [show vc.setup = τDist.map (KZGSRS.setup Pairing.primePairing desc5 1) from rfl,
      PMF.bind_map]
    simp only [Function.comp_def, hfalse, PMF.bind_const]
  simp [hgame, Game.succProbability]

-- Negative boundary witness: at `|S| = d + 2` (`d = 1, q = 3` over `ZMod 5`), `m = ![0, 1, 4]`
-- (interpolating `X ^ 2`) commits to `0`, yet `verifySubvector` rejects `(C = 0, π = 0)`.
example (τ : ZMod 5) :
    let desc5 : PrimeFieldGroups.PrimeDesc := ⟨5, by norm_num⟩
    let ω : Fin 3 → ZMod (Pairing.primePairing.G₀.order desc5) := fun i => (i : ZMod 5)
    let vc := kzgSubvectorVC Pairing.primePairing desc5 1 (PMF.pure τ) ω
    let srs := KZGSRS.setup Pairing.primePairing desc5 1 τ
    let m : Fin 3 → ZMod (Pairing.primePairing.G₀.order desc5) := ![0, 1, 4]
    vc.commit srs m = 0 ∧ vc.verifySubvector srs 0 Finset.univ m 0 = false := by
  intro desc5 ω vc srs m
  have : Fact (Nat.Prime 5) := ⟨desc5.property⟩
  have hω : Function.Injective ω := by decide
  have hinterp : _root_.Lagrange.interpolate Finset.univ ω m = Polynomial.X ^ 2 := by
    have hdeg : (Polynomial.X ^ 2 : Polynomial (ZMod 5)).degree <
        (Finset.univ : Finset (Fin 3)).card := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (by decide : 2 < 3)
    have heq := (_root_.Lagrange.eq_interpolate (f := (Polynomial.X ^ 2 : Polynomial (ZMod 5)))
      (s := Finset.univ) (v := ω) hω.injOn hdeg).symm
    refine (_root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun i _ => ?_).trans heq
    rw [Polynomial.eval_pow, Polynomial.eval_X]
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · rfl
    · rfl
    · change (4 : ZMod 5) = (2 : ZMod 5) ^ 2
      norm_num
    · omega
  have hcomm : vc.commit srs m = 0 := by
    dsimp only [vc, kzgSubvectorVC]
    rw [hinterp]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i.val ≠ 2 := by omega
    simp [Polynomial.coeff_X_pow, hi]
  refine ⟨hcomm, Bool.eq_false_iff.mpr fun hv => ?_⟩
  dsimp only [vc, kzgSubvectorVC] at hv
  have hcard : (Finset.univ.image ω).card = 3 := by
    rw [Finset.card_image_of_injective _ hω, Finset.card_univ, Fintype.card_fin]
  have hle := ((kzgVerifyMulti_eq_true_iff ..).mp hv).1
  omega

end CslibFrontierTests.Crypto.AccumulatorConcrete

end
