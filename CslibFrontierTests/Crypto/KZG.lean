/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.KZG
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Protocols.KZG.Concrete
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete and Boundary Tests for KZG Polynomial Commitments

Concrete `ZMod 11` pairing tests reusing `CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields`:
1. Single-point concrete `kzgVerifySingle` evaluation via `decide`
   (`kzgVerifySingle_concrete_decide`).
2. Equivocation `1`-SDH witness extraction (`extractTrapdoor_of_equivocation`, tested by
   `kzgExtractTrapdoor_equivocation_zmod11`) recovering `(7 - 4)⁻¹ = 4 : ZMod 11`.
3. Negative and boundary checks for wrong evaluation (`kzgVerifySingle_wrong_value_false`),
   wrong proof (`kzgVerifySingle_wrong_proof_false`), and degree-bound overflow
   (`kzgCommit_degree_overflow_mismatch` with `f.natDegree > d`).
4. Multi-point algebraic (`kzgVerifyMulti`) and word-level (`kzgVerifyMultiWord`) positive batch
   witnesses (`|S| = deg`), wrong-value rejection, oversized-batch rejection (`|S| = deg + 1` and
   `|S| = deg + 2`), mismatched SRS table length rejection, and duplicate/congruent-mod-`q` point
   rejection.
-/

public section

namespace CslibFrontierTests.Crypto.KZG

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.KZG Polynomial Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

/-- Encoded multiplication modulo `p` on binary representations. -/
def kzgPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Toy prime-order symmetric pairing over `ZMod p` for concrete KZG tests. -/
abbrev testPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, self])
    kzgPairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [kzgPairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Test prime group parameter `p = 11`. -/
abbrev d11 : PrimeDesc := ⟨11, by norm_num⟩

local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

/-- Honest degree-3 SRS over `ZMod 11` with trapdoor `τ = 7`. -/
noncomputable def srs11 : KZGSRS testPairing d11 3 :=
  KZGSRS.setup testPairing d11 3 7

/-- Explicit concrete SRS over `ZMod 11` matching `τ = 7`. -/
def srs11Concrete : KZGSRS testPairing d11 3 where
  g0Pow := ![1, 7, 5, 2]
  g1Tau := 7
  g1Pow := ![1, 7, 5, 2]

theorem kzgVerifySingle_concrete_decide :
    kzgVerifySingle srs11Concrete 3 4 5 3 = true := by
  rw [kzgVerifySingle_eq_true_iff]
  simp only [srs11Concrete, testPairing, PairingGroupFamily.ofSmulGenerator,
    bilinearOfSmulGenerator_apply, primeFields, self, smul_eq_mul, mul_one]
  decide

theorem kzgExtractTrapdoor_equivocation_zmod11 :
    let w := kzgExtractTrapdoor (P := testPairing) (desc := d11) 5 3 8 2
    (7 : ZMod 11) ≠ 4 ∧ w = (7 - 4 : ZMod 11)⁻¹ ∧ w = 4 ∧
      testPairing.pair d11 w (srs11.g1Tau - (4 : ZMod 11) • testPairing.G₁.generator d11) =
        testPairing.GT.generator d11 := by
  have hv1 : kzgVerifySingle srs11 3 4 5 3 = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp only [srs11, KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
      bilinearOfSmulGenerator_apply, primeFields, self, smul_eq_mul, mul_one]
    decide
  have hv2 : kzgVerifySingle srs11 3 4 8 2 = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp only [srs11, KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
      bilinearOfSmulGenerator_apply, primeFields, self, smul_eq_mul, mul_one]
    decide
  obtain ⟨hne, hw, hpair⟩ :=
    extractTrapdoor_of_equivocation (P := testPairing) (desc := d11) (d := 3) 7 3 4 5 3 8 2
      (by decide) hv1 hv2
  have hw4 : kzgExtractTrapdoor (P := testPairing) (desc := d11) 5 3 8 2 = 4 := by
    have hmul : (7 - 4 : ZMod 11) * 4 = 1 := by decide
    have hinv : (7 - 4 : ZMod 11)⁻¹ = 4 := inv_eq_of_mul_eq_one_right hmul
    simpa [testPairing, primeFields, hinv] using hw
  exact ⟨hne, by simpa [testPairing, primeFields] using hw, hw4, hpair⟩

theorem kzgVerifySingle_wrong_value_false :
    kzgVerifySingle srs11Concrete 3 4 6 3 = false := by
  simp only [kzgVerifySingle, decide_eq_false_iff_not, srs11Concrete, testPairing,
    PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply, primeFields, self,
    smul_eq_mul, mul_one]
  decide

theorem kzgVerifySingle_wrong_proof_false :
    kzgVerifySingle srs11Concrete 3 4 5 4 = false := by
  simp only [kzgVerifySingle, decide_eq_false_iff_not, srs11Concrete, testPairing,
    PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply, primeFields, self,
    smul_eq_mul, mul_one]
  decide

theorem kzgCommit_degree_overflow_mismatch :
    let srs2 := KZGSRS.setup testPairing d11 2 7
    kzgCommit srs2 (X ^ 3 : Polynomial (ZMod 11)) ≠
      ((X ^ 3 : Polynomial (ZMod 11)).eval 7) • testPairing.G₀.generator d11 := by
  intro srs2 h
  have hc : kzgCommit srs2 (X ^ 3 : Polynomial (ZMod 11)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i.val ≠ 3 := by omega
    simp [coeff_X_pow, hi]
  have he : ((X ^ 3 : Polynomial (ZMod 11)).eval 7) • testPairing.G₀.generator d11 =
      (2 : ZMod 11) := by
    simp only [eval_pow, eval_X, smul_eq_mul, mul_one]
    decide
  rw [hc, he] at h
  exact (by decide : (0 : ZMod 11) ≠ 2) h

section ConcreteKzgTests

open Cslib.Crypto.BonehBoyenSig Cslib.Crypto.Protocols
open NNReal

private theorem kzgVerifySingle_srs11 (y π : ZMod 11)
    (hdec : (3 - y) = π * (7 - 4)) :
    kzgVerifySingle srs11 3 4 y π = true := by
  rw [kzgVerifySingle_eq_true_iff]
  simp only [srs11, KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
    bilinearOfSmulGenerator_apply, PrimeFieldGroups.primeFields, PrimeOrderGroupFamily.self,
    smul_eq_mul, mul_one]
  exact hdec

/-- Concrete single-point KZG equivocation on `testPairing` (`d11`, `τ = 7`, `comm = 3`,
`point = 4`, `(5, 3)` vs `(8, 2)`). -/
private theorem kzg_testPairing_singleSrs_equivocation_d11 :
    let b : testPairing.EvalEquivocation d11 := ⟨3, 4, 5, 3, 8, 2⟩
    isEvalEquivocation testPairing d11 3 7 b = true := by
  intro b
  have hne : (5 : ZMod (testPairing.G₀.order d11)) ≠ 8 := by decide
  simp only [isEvalEquivocation, b, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hne, kzgVerifySingle_srs11 5 3 (by decide)⟩, kzgVerifySingle_srs11 8 2 (by decide)⟩

/-- Non-trivial input-reading KZG binding adversary on `testPairing` that reads the first encoded
power `inp.powers.getD 0 []` from `QSDHInput` and targets `τ = 0`. -/
private def kzgSrsReaderAttacker : KzgBindAdversary testPairing :=
  fun _ inp => pure ⟨0, 1, 0, 0, 1, (ofBits (inp.powers.getD 0 []) : ZMod inp.desc.val)⟩

private theorem computableInPolyTime_kzgSrsReaderAttacker :
    ComputableInPolyTime
      (fun x : ℕ × QSDHInput testPairing =>
        PairingGroupFamily.EvalEquivocation.encode x.2.desc ⟨0, 1, 0, 0, 1,
          (ofBits (x.2.powers.getD 0 []) : ZMod x.2.desc.val)⟩)
      (encProd encUnary (encQSDHInput testPairing))
      PairingGroupFamily.encEvalEquivocationWord := by
  have hd : ComputableInPolyTime (fun x : ℕ × QSDHInput testPairing => x.2.desc)
      (encProd encUnary (encQSDHInput testPairing)) testPairing.G₀.encDesc := by fun_prop
  have hpow : ComputableInPolyTime (fun x : ℕ × QSDHInput testPairing => x.2.powers)
      (encProd encUnary (encQSDHInput testPairing)) (encList encBits) := by fun_prop
  have hhead : ComputableInPolyTime
      (fun x : ℕ × QSDHInput testPairing => x.2.powers.getD 0 [])
      (encProd encUnary (encQSDHInput testPairing)) encBits :=
    ComputableInPolyTime.listGetDWithInput hpow (ComputableInPolyTime.const 0) []
  have hg0 : ComputableInPolyTime
      (fun x : ℕ × QSDHInput testPairing =>
        testPairing.G₀.encode x.2.desc (ofBits (x.2.powers.getD 0 []) : ZMod x.2.desc.val))
      (encProd encUnary (encQSDHInput testPairing)) encBits := by
    have hmod : ComputableInPolyTime
        (fun x : ℕ × QSDHInput testPairing =>
          (ofBits (x.2.powers.getD 0 []) % x.2.desc.val).bits)
        (encProd encUnary (encQSDHInput testPairing)) encBits :=
      (ComputableInPolyTime.binary_mod'
        (Decoder.nat.computableInPolyTime.comp hhead)
        (computableInPolyTime_val.comp hd)).encoding_comp
    exact hmod.of_enc_eq fun x => by
      have : NeZero x.2.desc.val := ⟨x.2.desc.property.ne_zero⟩
      simp [testPairing, primeFields, ZMod.val_natCast]
  have h0 : ComputableInPolyTime
      (fun x : ℕ × QSDHInput testPairing => testPairing.G₀.encode x.2.desc 0)
      (encProd encUnary (encQSDHInput testPairing)) encBits :=
    (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).of_enc_eq fun x => by
      have : NeZero x.2.desc.val := ⟨x.2.desc.property.ne_zero⟩
      simp [testPairing, primeFields]
  have h1 : ComputableInPolyTime (fun _ : ℕ × QSDHInput testPairing => (1 : ℕ))
      (encProd encUnary (encQSDHInput testPairing)) encNat := ComputableInPolyTime.const 1
  have hz : ComputableInPolyTime (fun _ : ℕ × QSDHInput testPairing => (0 : ℕ))
      (encProd encUnary (encQSDHInput testPairing)) encNat := ComputableInPolyTime.const 0
  have h1val : ComputableInPolyTime
      (fun x : ℕ × QSDHInput testPairing => (1 : ZMod (testPairing.G₀.order x.2.desc)).val)
      (encProd encUnary (encQSDHInput testPairing)) encNat := by
    refine h1.of_enc_eq fun x => ?_
    have : Fact (1 < testPairing.G₀.order x.2.desc) := ⟨(testPairing.G₀.prime_order _).one_lt⟩
    exact congrArg encNat (ZMod.val_one (testPairing.G₀.order x.2.desc))
  refine (PairingGroupFamily.encEvalEquivocationWord_mk_polyTime h0 h1val hz h0 h1val hg0).of_enc_eq
    fun x => ?_
  have : NeZero (testPairing.G₀.order x.2.desc) := ⟨(testPairing.G₀.prime_order _).ne_zero⟩
  simp only [PairingGroupFamily.EvalEquivocation.encode, ZMod.val_zero]

/-- `kzgSrsReaderAttacker` is strict PPT, reads `inp.powers.getD 0 []`, and breaks both
`kzgEvalBindingGame` and the reduced `BonehBoyenSig.qsdhGame` on `testPairing` at `d11` with
probability at least `1 / 11`. -/
private theorem kzg_srsReader_d11_nonVacuity (d : ℕ → ℕ) (n : ℕ) :
    kzgSrsReaderAttacker.IsPPT ∧
      (kzgBindToQsdhAdversary kzgSrsReaderAttacker).IsPPT ∧
      (1 : ℝ≥0) / 11 ≤ Game.succProbability (kzgEvalBindingGame testPairing
        (fun _ => PMF.pure d11) d kzgSrsReaderAttacker n) ∧
      (1 : ℝ≥0) / 11 ≤ Game.succProbability (qsdhGame testPairing d
        (fun _ => PMF.pure d11) (kzgBindToQsdhAdversary kzgSrsReaderAttacker) n) := by
  have hppt : kzgSrsReaderAttacker.IsPPT := by
    refine computableInPolyTime_kzgSrsReaderAttacker.isPPTOn.congr fun x => ?_
    dsimp only [kzgSrsReaderAttacker]
    simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  have heq : kzgEvalBindingGame testPairing (fun _ => PMF.pure d11) d
        kzgSrsReaderAttacker n =
      kzgEvalBindingGame testPairing (fun _ => PMF.pure d11) d
        (kzgZeroTauAttacker testPairing) n := by
    simp only [kzgEvalBindingGame]
    refine congrArg ((PMF.pure d11).bind) (funext fun desc => ?_)
    refine congrArg _ (funext fun τ => ?_)
    have : Fact (1 < desc.val) := ⟨desc.property.one_lt⟩
    dsimp only [kzgSrsReaderAttacker, kzgZeroTauAttacker]
    have hg0 : ((testPairing.G₀.powerTable desc (d n) τ).getD 0 []) =
        testPairing.G₀.encode desc (testPairing.G₀.generator desc) := by
      simp [PrimeOrderGroupFamily.powerTable]
    rw [hg0]
    have hval1 : ((ofBits (testPairing.G₀.encode desc (testPairing.G₀.generator desc)) : ℕ) :
        ZMod desc.val) = testPairing.G₀.generator desc := by
      simp [ZMod.val_one, ofBits]
    rw [hval1]
  have hlow : (1 : ℝ≥0) / 11 ≤ Game.succProbability (kzgEvalBindingGame testPairing
      (fun _ => PMF.pure d11) d kzgSrsReaderAttacker n) := by
    rw [heq]
    simpa [d11] using succProbability_kzgZeroTauAttacker_ge testPairing d11 d n
  exact ⟨hppt, isPPT_kzgBindToQsdhAdversary hppt, hlow,
    hlow.trans (succProbability_kzgEvalBindingGame_le testPairing (fun _ => PMF.pure d11) d
      kzgSrsReaderAttacker n)⟩

end ConcreteKzgTests

section MultiPointTests

open Cslib.Crypto.PairingGroupFamily

/-- Positive algebraic multi-point witness at the boundary `|S| = deg = 2` on `testPairing`/`d11`.
-/
private example :
    let srs := KZGSRS.setup testPairing d11 2 7
    let f : Polynomial (ZMod 11) := C 3 + C 2 * X + X ^ 2
    let S : Finset (ZMod 11) := {1, 2}
    kzgVerifyMulti srs (kzgCommit srs f) S (fun z => f.eval z) (kzgOpenMulti srs f S) = true := by
  have hf : (C (3 : ZMod 11) + C 2 * X + X ^ 2).natDegree ≤ 2 := by
    compute_degree!
  have hS : ({1, 2} : Finset (ZMod 11)).card ≤ 2 := by decide
  exact kzgVerifyMulti_openMulti (P := testPairing) (desc := d11) (d := 2) 7 hf hS

/-- Negative algebraic witness rejecting `|S| = deg + 1` (`S = {1, 2}` at `deg = 1`) for every
trapdoor `τ`, blocking the vanishing-polynomial truncation forgery `Z_S = X^2 - 3X + 2`. -/
private example (τ : ZMod 11) :
    kzgVerifyMulti (KZGSRS.setup testPairing d11 1 τ) 0 ({1, 2} : Finset (ZMod 11))
      (fun z => z ^ 2) 1 = false := by
  rw [Bool.eq_false_iff, ne_eq, kzgVerifyMulti_eq_true_iff]
  rintro ⟨hcard, _⟩
  exact (by decide : ¬ (({1, 2} : Finset (ZMod 11)).card ≤ 1)) hcard

/-- Negative algebraic witness rejecting `|S| = deg + 2` (`S = {0, 1, 2}` at `deg = 1`) for every
trapdoor `τ`, blocking the interpolant truncation forgery `I_S = X^2`. -/
private example (τ : ZMod 11) :
    kzgVerifyMulti (KZGSRS.setup testPairing d11 1 τ) 0 ({0, 1, 2} : Finset (ZMod 11))
      (fun z => z ^ 2) 0 = false := by
  rw [Bool.eq_false_iff, ne_eq, kzgVerifyMulti_eq_true_iff]
  rintro ⟨hcard, _⟩
  exact (by decide : ¬ (({0, 1, 2} : Finset (ZMod 11)).card ≤ 1)) hcard

/-- Positive word-level distinct-point batch witness at the boundary `|S| = deg = 2` on
`testPairing`/`d11`. -/
private example :
    let srsW := kzgSetupWord testPairing d11 2 7
    let coeffs := [3, 2, 1]
    let comm := kzgCommitWord testPairing d11 srsW coeffs
    let ptsYs := ([1, 2] : List ℕ).map fun z => (z, Polynomial.evalCoeffListMod 11 z coeffs)
    let pi := kzgOpenMultiWord testPairing d11 srsW [1, 2] coeffs
    kzgVerifyMultiWord testPairing d11 srsW comm ptsYs pi = true :=
  kzgVerifyMultiWord_openMultiWord testPairing d11 2 7 (by decide) (by decide) (by decide)

/-- Negative word-level witness on a valid distinct-point batch (`|S| = 2 ≤ deg = 2`) with a false
claimed value `f(1) = 1` for `f = 0`. -/
private example :
    let srsW := kzgSetupWord testPairing d11 2 7
    let comm := testPairing.G₀.encode d11 0
    let pi := testPairing.G₀.encode d11 0
    kzgVerifyMultiWord testPairing d11 srsW comm [(1, 1), (2, 0)] pi = false := by
  dsimp only
  have hy : ∀ p ∈ ([(1, 1), (2, 0)] : List (ℕ × ℕ)),
      (C (2 : ZMod 11) - X).eval (p.1 : ZMod 11) = (p.2 : ZMod 11) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      eval_sub, eval_C, eval_X]
    exact ⟨by decide, by decide⟩
  rw [kzgSetupWord_eq_toWord,
    kzgVerifyMultiWord_eq testPairing d11 2 _ 0 (by decide)
      (fun z => (C (2 : ZMod 11) - X).eval z) hy 0,
    Bool.eq_false_iff, ne_eq, kzgVerifyMulti_eq_true_iff]
  rintro ⟨_, heq⟩
  have hS : (([(1, 1), (2, 0)].map fun p : ℕ × ℕ => (p.1 : ZMod 11)).toFinset : Finset (ZMod 11)) =
      {1, 2} := by decide
  have hcard : ({1, 2} : Finset (ZMod 11)).card = 2 := by decide
  have hdeg : (C (2 : ZMod 11) - X).degree < (({1, 2} : Finset (ZMod 11)).card : WithBot ℕ) := by
    rw [hcard]
    exact (degree_sub_le _ _).trans_lt (max_lt (degree_C_le.trans_lt (by decide))
      (degree_X_le.trans_lt (by decide)))
  have hI : _root_.Lagrange.interpolate ({1, 2} : Finset (ZMod 11)) id
      (fun z => (C (2 : ZMod 11) - X).eval z) = C 2 - X :=
    (_root_.Lagrange.eq_interpolate (s := {1, 2}) (v := id)
      Function.injective_id.injOn hdeg).symm
  have hnat : (C (2 : ZMod (testPairing.G₀.order d11)) - X).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (by simp)
  rw [hS, hI, kzgCommit_setup (P := testPairing) (desc := d11) (d := 2) hnat] at heq
  simp only [testPairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply,
    primeFields, self, eval_sub, eval_C, eval_X, Nat.cast_ofNat, smul_eq_mul, mul_one, zero_sub,
    zero_mul] at heq
  exact (by decide : -((2 : ZMod 11) - 7) ≠ 0) heq

/-- Negative word-level witness rejecting `|S| = deg + 1` (`[(1, 1), (2, 4)]` at `deg = 1`) for
every trapdoor `τ`. -/
private example (τ : ℕ) :
    let srsW := kzgSetupWord testPairing d11 1 τ
    let comm := testPairing.G₀.encode d11 0
    let pi := testPairing.G₀.encode d11 (testPairing.G₀.generator d11)
    kzgVerifyMultiWord testPairing d11 srsW comm [(1, 1), (2, 4)] pi = false :=
  kzgVerifyMultiWord_eq_false_of_g1Pow_length_le testPairing d11 _ _ _ _ (by simp [kzgSetupWord])

/-- Negative word-level witness rejecting `|S| = deg + 2` (`[(0, 0), (1, 1), (2, 4)]` at `deg = 1`)
for every trapdoor `τ`. -/
private example (τ : ℕ) :
    let srsW := kzgSetupWord testPairing d11 1 τ
    let comm := testPairing.G₀.encode d11 0
    let pi := testPairing.G₀.encode d11 0
    kzgVerifyMultiWord testPairing d11 srsW comm [(0, 0), (1, 1), (2, 4)] pi = false :=
  kzgVerifyMultiWord_eq_false_of_g1Pow_length_le testPairing d11 _ _ _ _ (by simp [kzgSetupWord])

/-- Negative word-level witness rejecting an SRS word with mismatched `g0Pow` and `g1Pow` lengths.
-/
private example :
    let srsW : KZGSRSWord := ⟨[[], []], [], [[], [], []]⟩
    kzgVerifyMultiWord testPairing d11 srsW [] [(0, 0)] [] = false :=
  kzgVerifyMultiWord_eq_false_of_srs_length_ne testPairing d11 _ _ _ _ (by decide)

/-- Negative word-level witness rejecting contradictory duplicate points `[(0, 1), (0, 10)]` on
`f = 0` at `deg = 2` for every trapdoor `τ`. -/
private example (τ : ℕ) :
    let srsW := kzgSetupWord testPairing d11 2 τ
    let comm := testPairing.G₀.encode d11 0
    let pi := testPairing.G₀.encode d11 0
    kzgVerifyMultiWord testPairing d11 srsW comm [(0, 1), (0, 10)] pi = false :=
  kzgVerifyMultiWord_eq_false_of_not_nodup testPairing d11 _ _ _ _ (by decide)

/-- Negative word-level witness rejecting duplicate points `[(0, 1), (0, 1)]` falsely opening
`f = 2` at `deg = 2` for every trapdoor `τ`. -/
private example (τ : ℕ) :
    let srsW := kzgSetupWord testPairing d11 2 τ
    let comm := testPairing.G₀.encode d11 2
    let pi := testPairing.G₀.encode d11 0
    kzgVerifyMultiWord testPairing d11 srsW comm [(0, 1), (0, 1)] pi = false :=
  kzgVerifyMultiWord_eq_false_of_not_nodup testPairing d11 _ _ _ _ (by decide)

/-- Negative word-level witness rejecting `ℕ`-distinct points congruent modulo `11`
(`[(0, 1), (11, 10)]`) on `f = 0` at `deg = 2` for every trapdoor `τ`. -/
private example (τ : ℕ) :
    let srsW := kzgSetupWord testPairing d11 2 τ
    let comm := testPairing.G₀.encode d11 0
    let pi := testPairing.G₀.encode d11 0
    kzgVerifyMultiWord testPairing d11 srsW comm [(0, 1), (11, 10)] pi = false :=
  kzgVerifyMultiWord_eq_false_of_not_nodup testPairing d11 _ _ _ _ (by decide)

end MultiPointTests

end CslibFrontierTests.Crypto.KZG
