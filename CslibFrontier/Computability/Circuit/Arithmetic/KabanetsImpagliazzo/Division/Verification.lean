/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division.BitSize
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.Check
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division.AffineLine
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division.Laplace
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.CoRP
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.ChainCode
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Rpow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Permanent verification for encoded-bit-size rational circuits with division

Cleared-denominator Laplace-expansion and affine-line 0/1 permanent verification steps for
division-valid rational circuits of polynomial or subexponential encoded bit size
(`HasPolyBitSizeRatDivCircuits`, `HasSubexpBitSizeRatDivCircuits`), after
[KabanetsImpagliazzo2004], [Strassen1973b], [AKS2004], and [AroraBarak07]. Internal helpers live
in `Division.Laplace` and `Division.AffineLine` (privately imported here and not re-exported).

## Main results

* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NP_of_ratDiv`
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_coNP_of_ratDiv`
* `Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_zeroOnePermanent_subset_of_ratDiv`
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP`
* `Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP`
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv`
* `Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv`

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b]
* [M. Agrawal, N. Kayal, N. Saxena, *PRIMES is in P*][AKS2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity MvPolynomial _root_.Turing.MultiTapeTM ComputableInPolyTime
open DivisionInternal ChainCode

/-! ### Candidate `(N, D)` chains, verifier guard, and polynomial-time certificates -/

private structure RatWitness where
  nums : List IntArithCode
  dens : List IntArithCode
  nonzero : List Bool
  line : LineCert

private enc_structure encRatWitness : RatWitness where
  nums : (encList encIntArithCode),
  dens : (encList encIntArithCode),
  nonzero : encBits,
  line : encLineCert

private abbrev encPermInst : (List (List Bool) × ℕ) ↪ List Bool :=
  encProd encBoolTable encNat
private abbrev encNzInst : (ℕ × List IntArithCode) ↪ List Bool :=
  encProd encUnary (encList encIntArithCode)

private def fallbackZero : Σ n, Circuit (arithSignature ℤ) n 1 :=
  ⟨0, Circuit.oneGate (σ := arithSignature ℤ) (.const 0) Fin.elim0⟩

private def decodeOrZero (n : ℕ) (code : IntArithCode) : Σ m, Circuit (arithSignature ℤ) m 1 :=
  match Circuit.ofCode (σ := arithSignature ℤ) n 1 code with
  | some c => ⟨n, c⟩
  | none => fallbackZero

private theorem decodeOrZero_code {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    decodeOrZero n c.code = ⟨n, c⟩ := by
  simp [decodeOrZero, Circuit.ofCode_code]

private def denQuery (dens : List IntArithCode) (k : ℕ) :
    Σ n, Circuit (arithSignature ℤ) n 1 :=
  decodeOrZero (k * k) (dens.getD k ([], []))

private def denNonzero : Set (ℕ × List IntArithCode) :=
  {y | ∀ k < y.1 + 1, denQuery y.2 k ∈ IntPITᶜ}

private def ratQueryCode (nums dens : List IntArithCode) (k : ℕ) : IntArithCode :=
  if k = 0 then subCode 0 (nums.getD 0 ([], [])) (dens.getD 0 ([], []))
  else ratLaplaceStepCode (k - 1)
    (nums.getD (k - 1) ([], [])) (dens.getD (k - 1) ([], []))
    (nums.getD k ([], [])) (dens.getD k ([], []))

private def ratQuery (nums dens : List IntArithCode) (k : ℕ) :
    Σ n, Circuit (arithSignature ℤ) n 1 :=
  decodeOrZero (k * k) (ratQueryCode nums dens k)

private def ratGuard (isPrime : ℕ → Bool) (qNz : Polynomial ℕ)
    (vNz : (ℕ × List IntArithCode) × List Bool → Bool) (b : Bool)
    (y : (List (List Bool) × ℕ) × RatWitness) : Bool :=
  let m := y.1.1.length
  chainValid m y.2.nums && chainValid m y.2.dens &&
  decide (y.2.nonzero.length = qNz.eval (encNzInst (m, y.2.dens)).length) &&
  vNz ((m, y.2.dens), y.2.nonzero) &&
  lineCheck isPrime b y.1.1 y.1.2 (y.2.nums.getD m ([], [])) (y.2.dens.getD m ([], [])) y.2.line

private def ratChecksHold : Set ((List (List Bool) × ℕ) × RatWitness) :=
  {y | ∀ k < y.1.1.length + 1, ratQuery y.2.nums y.2.dens k ∈ IntPIT}

private def ratCertified (isPrime : ℕ → Bool) (qNz : Polynomial ℕ)
    (vNz : (ℕ × List IntArithCode) × List Bool → Bool) (b : Bool) :
    Set ((List (List Bool) × ℕ) × RatWitness) :=
  {y | ratGuard isPrime qNz vNz b y = true ∧ y ∈ ratChecksHold}

attribute [local fun_prop] computableInPolyTime_subCode cpt_ratLaplaceStepCode
  computableInPolyTime_chainValid

private theorem cpt_decodeOrZero {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {code : γ → IntArithCode}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hcode : ComputableInPolyTime code encIn encIntArithCode) :
    ComputableInPolyTime (fun a => decodeOrZero (n a) (code a)) encIn (encIntArithCircuit 1) := by
  have hraw : ComputableInPolyTime
      (fun a => if (Circuit.ofCode (σ := arithSignature ℤ) (n a) 1 (code a)).isSome
        then (n a, code a) else (0, ([(.const 0, [])], [0])))
      encIn (encProd encUnary encIntArithCode) := by polytime
  exact hraw.of_enc_eq fun a => by
    rw [Circuit.encCircuit_apply]; congr 1
    dsimp only [decodeOrZero]
    match h : Circuit.ofCode (σ := arithSignature ℤ) (n a) 1 (code a) with
    | none => simp [fallbackZero, Circuit.code_oneGate]
    | some c => simp [Circuit.code_of_ofCode_eq_some h]

private theorem denNonzero_mem_NP : denNonzero ∈ NP encNzInst :=
  PolyTimeCTTReducible.mem_NP
    ⟨fun y => y.1 + 1, fun p => denQuery p.1.2 p.2,
      ⟨by polytime, cpt_decodeOrZero (by polytime) (by polytime)⟩, fun _ => Iff.rfl⟩
    (RP_subset_NP IntPIT_mem_coRP)

private theorem ratChecksHold_ctt :
    PolyTimeCTTReducible (encProd encPermInst encRatWitness) (encIntArithCircuit 1)
      ratChecksHold IntPIT := by
  have _ := (encRatWitness_nums_polyTime (snd encPermInst encRatWitness)).comp
    (fst (encProd encPermInst encRatWitness) encUnary)
  have _ := (encRatWitness_dens_polyTime (snd encPermInst encRatWitness)).comp
    (fst (encProd encPermInst encRatWitness) encUnary)
  exact ⟨fun y => y.1.1.length + 1, fun p => ratQuery p.1.2.nums p.1.2.dens p.2,
    ⟨by polytime, cpt_decodeOrZero (by polytime) (by polytime [ratQueryCode])⟩, fun _ => Iff.rfl⟩

private theorem cpt_ratGuard {isPrime : ℕ → Bool}
    (hPrime : ComputableInPolyTime isPrime encNat encBool)
    (qNz : Polynomial ℕ) {vNz : (ℕ × List IntArithCode) × List Bool → Bool}
    (hvNz : ComputableInPolyTime vNz (encProd encNzInst encBits) encBool) (b : Bool) :
    ComputableInPolyTime (ratGuard isPrime qNz vNz b)
      (encProd encPermInst encRatWitness) encBool := by
  let encIn := encProd encPermInst encRatWitness
  have hnums := encRatWitness_nums_polyTime (snd encPermInst encRatWitness)
  have hdens := encRatWitness_dens_polyTime (snd encPermInst encRatWitness)
  have hu := encRatWitness_nonzero_polyTime (snd encPermInst encRatWitness)
  have hline := encRatWitness_line_polyTime (snd encPermInst encRatWitness)
  have _ : ComputableInPolyTime (fun y : (List (List Bool) × ℕ) × RatWitness =>
      (encNzInst (y.1.1.length, y.2.dens)).length) encIn encUnary :=
    (encoding_length encNzInst).comp (by polytime)
  have _ : ComputableInPolyTime (fun y : (List (List Bool) × ℕ) × RatWitness =>
      y.2.nonzero.length) encIn encUnary := (encoding_length encBits).comp hu
  have _ := hvNz.comp (by polytime : ComputableInPolyTime
    (fun y : (List (List Bool) × ℕ) × RatWitness => ((y.1.1.length, y.2.dens), y.2.nonzero))
    encIn (encProd encNzInst encBits))
  have hm : ComputableInPolyTime (fun y : (List (List Bool) × ℕ) × RatWitness => y.1.1.length)
      encIn encUnary := by polytime
  have _ := cpt_lineCheck hPrime b
    (A := fun y : (List (List Bool) × ℕ) × RatWitness => y.1.1)
    (i := fun y : (List (List Bool) × ℕ) × RatWitness => y.1.2)
    (by polytime) (by polytime)
    (listGetDWithInput hnums hm ([], []))
    (listGetDWithInput hdens hm ([], [])) hline
  polytime [ratGuard]

private def decoderRatWitness : Decoder encRatWitness :=
  Decoder.map
    (Decoder.pair (Decoder.list intCodeDecoder)
      (Decoder.pair (Decoder.list intCodeDecoder) (Decoder.pair Decoder.bits decoderLineCert)))
    (fun (nums, dens, nonzero, line) => { nums, dens, nonzero, line })
    (fun w => (w.nums, w.dens, w.nonzero, w.line))
    (fun _ => rfl) (fun (_, _, _, _) => rfl)

/-! ### Soundness, completeness, and witness-length bounds -/

private theorem intNumDen_eq_mul_of_ratDiv {n : ℕ} {N D P : MvPolynomial (Fin n) ℤ} (hD : D ≠ 0)
    (hrat :
      ((algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp
        (MvPolynomial.map (Int.castRingHom ℚ))) N /
      ((algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp
        (MvPolynomial.map (Int.castRingHom ℚ))) D =
      algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) P)) :
    N = P * D := by
  let φ := (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp
    (MvPolynomial.map (Int.castRingHom ℚ))
  have hinj : Function.Injective φ :=
    (IsFractionRing.injective (MvPolynomial (Fin n) ℚ)
      (FractionRing (MvPolynomial (Fin n) ℚ))).comp
      (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
  exact hinj (by rw [map_mul]; exact (div_eq_iff fun h0 => hD (hinj (by rwa [map_zero]))).mp hrat)

section Verifier

variable {isPrime : ℕ → Bool} {qNz : Polynomial ℕ}
  {vNz : (ℕ × List IntArithCode) × List Bool → Bool}

private theorem ratCertified_sound (hPrime : ∀ q, q.Prime ↔ isPrime q = true)
    (hvSpec : ∀ y, y ∈ denNonzero ↔ ∃ u, u.length = qNz.eval (encNzInst y).length ∧
      vNz (y, u) = true)
    {b : Bool} {x : List (List Bool) × ℕ} {w : RatWitness}
    (h : (x, w) ∈ ratCertified isPrime qNz vNz b) :
    (ZeroOnePermanent x.1).testBit x.2 = b := by
  rcases x with ⟨A, i⟩
  rcases w with ⟨nums, dens, u, lc⟩
  obtain ⟨hguard, hchecks⟩ := h
  simp only [ratGuard, Bool.and_eq_true, decide_eq_true_eq] at hguard
  obtain ⟨⟨⟨⟨hvalidN, hvalidD⟩, hulen⟩, hvu⟩, hlc⟩ := hguard
  have hvN := chainValid_eq_true_iff.mp hvalidN
  have hvD := chainValid_eq_true_iff.mp hvalidD
  have hnz := (hvSpec (A.length, dens)).mpr ⟨u, hulen, hvu⟩
  have hden_ne (k : ℕ) (hk : k < A.length + 1) (D : Circuit (arithSignature ℤ) (k * k) 1)
      (hD : chainCircuit dens k = some D) : D.polynomial 0 ≠ 0 := by
    have h0 := hnz k hk
    rwa [denQuery, ← Circuit.code_of_ofCode_eq_some hD, decodeOrZero_code,
      Set.mem_compl_iff, mem_IntPIT] at h0
  have hchain : ∀ k ≤ A.length, ∀ N D, chainCircuit nums k = some N → chainCircuit dens k = some D →
      D.polynomial 0 ≠ 0 ∧ N.polynomial 0 = D.polynomial 0 * (genericMatrix ℤ k).permanent := by
    intro k
    induction k with
    | zero =>
      intro _ N D hN hD
      have hchk := hchecks 0 (Nat.succ_pos _)
      rw [ratQuery, ratQueryCode, ite_eq_left rfl, ← Circuit.code_of_ofCode_eq_some hN,
        ← Circuit.code_of_ofCode_eq_some hD, ← code_subCircuit, decodeOrZero_code, mem_IntPIT,
        polynomial_subCircuit, sub_eq_zero] at hchk
      exact ⟨hden_ne 0 (Nat.succ_pos _) D hD, by rw [hchk, Matrix.permanent_isEmpty, mul_one]⟩
    | succ k ih =>
      intro hk N' D' hN' hD'
      obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp (hvN k (by omega))
      obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp (hvD k (by omega))
      obtain ⟨hDne, hND⟩ := ih (by omega) N D hN hD
      have hchk := hchecks (k + 1) (Nat.lt_succ_of_le hk)
      rw [ratQuery, ratQueryCode, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
        ← Circuit.code_of_ofCode_eq_some hN, ← Circuit.code_of_ofCode_eq_some hD,
        ← Circuit.code_of_ofCode_eq_some hN', ← Circuit.code_of_ofCode_eq_some hD',
        ← code_ratLaplaceStep, decodeOrZero_code, mem_IntPIT] at hchk
      exact ⟨hden_ne (k + 1) (by omega) D' hD',
        (polynomial_ratLaplaceStep_eq_zero_iff hDne hND N' D').mp hchk⟩
  obtain ⟨Nm, hNm⟩ := Option.isSome_iff_exists.mp (hvN A.length (Nat.lt_succ_self _))
  obtain ⟨Dm, hDm⟩ := Option.isSome_iff_exists.mp (hvD A.length (Nat.lt_succ_self _))
  rw [← Circuit.code_of_ofCode_eq_some hNm, ← Circuit.code_of_ofCode_eq_some hDm] at hlc
  exact lineCheck_sound hPrime (hchain A.length le_rfl Nm Dm hNm hDm).2 hlc

private def ratWitnessBound (qNz : Polynomial ℕ) (T : ℕ) : ℕ :=
  let Bc := T * (2 * (512 * T ^ 2) + 1)
  let BK := 2 * (T ^ 2 + 512 * T ^ 2 + 2) + 4 * (512 * T ^ 2) + 12
  2 * Bc + 1 + (2 * Bc + 1 + (2 * qNz.eval (2 * T + 1 + Bc) + 1 + 6 * T ^ 2 * (2 * BK + 1)))

private theorem length_encRatWitness_le (qNz : Polynomial ℕ) {m T LD : ℕ}
    (hm1 : m + 1 ≤ T) (hLD : LD ≤ 512 * T ^ 2) {nums dens : List IntArithCode}
    (hnl : nums.length ≤ m + 1) (hne : ∀ e ∈ nums, (encIntArithCode e).length ≤ 512 * T ^ 2)
    (hdl : dens.length ≤ m + 1) (hde : ∀ e ∈ dens, (encIntArithCode e).length ≤ 512 * T ^ 2)
    {u : List Bool} (hulen : u.length = qNz.eval (encNzInst (m, dens)).length)
    {lc : LineCert}
    (hlc : (encLineCert lc).length ≤
      6 * (m + 1) ^ 2 * (2 * (2 * (m * m + LD + 2) + 4 * LD + 12) + 1)) :
    (encRatWitness ⟨nums, dens, u, lc⟩).length ≤ ratWitnessBound qNz T := by
  have hnums := (length_encList_le_mul encIntArithCode hnl hne).trans (Nat.mul_le_mul_right _ hm1)
  have hdens := (length_encList_le_mul encIntArithCode hdl hde).trans (Nat.mul_le_mul_right _ hm1)
  have hnz : (encNzInst (m, dens)).length ≤ 2 * T + 1 + T * (2 * (512 * T ^ 2) + 1) := by
    dsimp only [encNzInst]; enc_len
  have hu : u.length ≤ qNz.eval (2 * T + 1 + T * (2 * (512 * T ^ 2) + 1)) := by
    rw [hulen, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]; gcongr
  have hline : (encLineCert lc).length ≤
      6 * T ^ 2 * (2 * (2 * (T ^ 2 + 512 * T ^ 2 + 2) + 4 * (512 * T ^ 2) + 12) + 1) :=
    hlc.trans (by gcongr; nlinarith)
  have hw : (encRatWitness ⟨nums, dens, u, lc⟩).length =
      2 * (encList encIntArithCode nums).length + 1 +
        (2 * (encList encIntArithCode dens).length + 1 +
          (2 * u.length + 1 + (encLineCert lc).length)) := by
    rw [encRatWitness_apply, encRatWitnessFields]; enc_len
  dsimp only [ratWitnessBound]; omega

private theorem exists_ratWitness_polyBound (hPrime : ∀ q, q.Prime ↔ isPrime q = true)
    (hvSpec : ∀ y, y ∈ denNonzero ↔ ∃ u, u.length = qNz.eval (encNzInst y).length ∧
      vNz (y, u) = true) :
    ∃ Cw dw : ℕ, ∀ {b : Bool} {c : ∀ k, Circuit (arithDivSignature ℚ) (k * k) 1},
      (∀ k, (c k).IsDivisionValid) →
      (∀ k, (c k).rationalFunction 0 =
        algebraMap (MvPolynomial (Fin (k * k)) ℚ) (FractionRing (MvPolynomial (Fin (k * k)) ℚ))
          (genericMatrix ℚ k).permanent) →
      ∀ {x : List (List Bool) × ℕ} {L : ℕ},
        (∀ k ≤ x.1.length, (encRatDivArithCircuit 1 ⟨k * k, c k⟩).length ≤ L) →
        (ZeroOnePermanent x.1).testBit x.2 = b →
        ∃ w : RatWitness, (x, w) ∈ ratCertified isPrime qNz vNz b ∧
          (encRatWitness w).length ≤ Cw * (x.1.length + L + 1) ^ dw := by
  obtain ⟨Cw, dw, hCw⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded (ratWitnessBound qNz) by
      have _ := (PolynomiallyBounded.polynomial_eval qNz).comp
        (show PolynomiallyBounded fun T => 2 * T + 1 + T * (2 * (512 * T ^ 2) + 1) by fun_prop)
      unfold ratWitnessBound
      dsimp only
      fun_prop)
  refine ⟨Cw * 2 ^ dw, dw, fun {b c} hv hc {x L} hL hx => ?_⟩
  rcases x with ⟨A, i⟩
  set m := A.length
  set T := m + L + 1
  choose N D _ _ hNlen hDlen hDne hrat _ _ using fun k => (c k).exists_intNumDen_of_ratDiv (hv k)
  have hND (k : ℕ) : (N k).polynomial 0 = (D k).polynomial 0 * (genericMatrix ℤ k).permanent :=
    (intNumDen_eq_mul_of_ratDiv (hDne k) ((hrat k).trans ((hc k).trans
      (by rw [← map_permanent_genericMatrix (Int.castRingHom ℚ)])))).trans (mul_comm _ _)
  let nums := (List.range (m + 1)).map fun k => (N k).code
  let dens := (List.range (m + 1)).map fun k => (D k).code
  have hget (f : ℕ → IntArithCode) (k : ℕ) (hk : k < m + 1) :
      ((List.range (m + 1)).map f).getD k ([], []) = f k := by
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
  obtain ⟨u, hulen, hvu⟩ := (hvSpec (m, dens)).mp fun k hk => by
    simpa only [denQuery, dens, hget _ k hk, decodeOrZero_code, Set.mem_compl_iff, mem_IntPIT] using
      hDne k
  obtain ⟨lc, hlc, hlc_len⟩ := exists_lineCert hPrime A i hx (hDne m) (hND m)
  refine ⟨⟨nums, dens, u, lc⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [ratGuard, Bool.and_eq_true, decide_eq_true_eq, chainValid_eq_true_iff]
    refine ⟨⟨⟨⟨fun k hk => by
        simp only [chainCircuit, nums, hget _ k hk, Circuit.ofCode_code, Option.isSome_some],
      fun k hk => by
        simp only [chainCircuit, dens, hget _ k hk, Circuit.ofCode_code, Option.isSome_some]⟩,
      hulen⟩, hvu⟩, ?_⟩
    rwa [show A.length = m from rfl, hget _ m (Nat.lt_succ_self m), hget _ m (Nat.lt_succ_self m)]
  · intro k hk
    cases k with
    | zero =>
      rw [ratQuery, ratQueryCode, ite_eq_left rfl, hget _ 0 hk, hget _ 0 hk, ← code_subCircuit,
        decodeOrZero_code]
      simp [polynomial_subCircuit, hND 0, Matrix.permanent_isEmpty]
    | succ k =>
      have hk' : k < m + 1 := Nat.lt_trans (Nat.lt_succ_self k) hk
      rw [ratQuery, ratQueryCode, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
        hget _ k hk', hget _ k hk', hget _ (k + 1) hk, hget _ (k + 1) hk, ← code_ratLaplaceStep,
        decodeOrZero_code, mem_IntPIT]
      exact (polynomial_ratLaplaceStep_eq_zero_iff (hDne k) (hND k) _ _).mpr (hND (k + 1))
  · have hbound (k : ℕ) (hk : k ≤ m) :
        (encIntArithCode (N k).code).length ≤ 512 * T ^ 2 ∧
          (encIntArithCode (D k).code).length ≤ 512 * T ^ 2 :=
      have hLk : (encRatDivArithCircuit 1 ⟨k * k, c k⟩).length + 1 ≤ T :=
        (Nat.add_le_add_right (hL k hk) 1).trans (by omega)
      ⟨(hNlen k).trans (by gcongr), (hDlen k).trans (by gcongr)⟩
    calc (encRatWitness ⟨nums, dens, u, lc⟩).length
        ≤ ratWitnessBound qNz T := length_encRatWitness_le qNz (by omega) (hbound m le_rfl).2
          (by simp) (List.forall_mem_map.mpr fun k hk => (hbound k (by simpa using hk)).1)
          (by simp) (List.forall_mem_map.mpr fun k hk => (hbound k (by simpa using hk)).2)
          hulen hlc_len
      _ ≤ Cw * (T + 1) ^ dw := hCw T
      _ ≤ Cw * 2 ^ dw * T ^ dw := by
          rw [mul_assoc, ← mul_pow]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private theorem length_fst_le_encPermInst (x : List (List Bool) × ℕ) :
    x.1.length ≤ (encPermInst x).length :=
  (length_le_length_encList (encList encBool) x.1).trans (by enc_len [encPermInst, encBoolTable])

private theorem setOf_testBit_eq_exists_ratCertified (hPrime : ∀ q, q.Prime ↔ isPrime q = true)
    (hvSpec : ∀ y, y ∈ denNonzero ↔ ∃ u, u.length = qNz.eval (encNzInst y).length ∧
      vNz (y, u) = true)
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) (b : Bool) :
    ∃ P : Polynomial ℕ,
      {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} =
        {x | ∃ w : RatWitness, (encRatWitness w).length ≤ P.eval (encPermInst x).length ∧
          (x, w) ∈ ratCertified isPrime qNz vNz b} := by
  obtain ⟨c, hbound, hv, hc⟩ := hperm
  obtain ⟨B, d, hB⟩ := polynomiallyBounded_iff_le.mp hbound
  obtain ⟨Cw, dw, hW⟩ := exists_ratWitness_polyBound hPrime hvSpec
  refine ⟨Polynomial.C Cw * (Polynomial.X + Polynomial.C B * (Polynomial.X + 1) ^ d + 1) ^ dw,
    Set.ext fun x => ⟨fun hx => ?_, fun ⟨_, _, hw⟩ => ratCertified_sound hPrime hvSpec hw⟩⟩
  obtain ⟨w, hw, hlen⟩ := hW hv hc (fun k hk =>
    (hB k).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) d))) hx
  refine ⟨w, hlen.trans ?_, hw⟩
  have hm := length_fst_le_encPermInst x
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  gcongr

end Verifier

/-! ### Permanent verification theorems for rational circuits with division -/

private theorem setOf_testBit_mem_NP_of_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NP encPermInst := by
  obtain ⟨isPrime, hIsPrime, hPrime⟩ := mem_P.mp primes_mem_P
  obtain ⟨qNz, vNz, hvNz, hvSpec⟩ := mem_NP.mp denNonzero_mem_NP
  obtain ⟨P, hP⟩ := setOf_testBit_eq_exists_ratCertified hPrime hvSpec hperm b
  rw [hP]
  exact mem_NP_setOf_exists_mem decoderRatWitness
    (mem_NP_of_guard (cpt_ratGuard hIsPrime qNz hvNz b) (ratChecksHold_ctt.mem_NP hPIT)
      fun _ => Iff.rfl) P

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (`NP` side): under `IntPIT ∈ NP` and `(permFamily ℚ).HasPolyBitSizeRatDivCircuits`,
`bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits` (#16470, #891 remain open). -/
theorem bitGraph_zeroOnePermanent_mem_NP_of_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits :=
  mem_NP_image decoderBoolTableNat (setOf_testBit_mem_NP_of_ratDiv hPIT hperm true)

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (`coNP` side): under `IntPIT ∈ NP` and
`(permFamily ℚ).HasPolyBitSizeRatDivCircuits`, `bitGraph encBoolTable ZeroOnePermanent ∈ coNP
encBits` (#16470, #891 remain open). -/
theorem bitGraph_zeroOnePermanent_mem_coNP_of_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ coNP encBits :=
  bitGraph_zeroOnePermanent_mem_coNP_of_false_mem_NP
    (setOf_testBit_mem_NP_of_ratDiv hPIT hperm false)

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (0/1 permanent oracle collapse): under `IntPIT ∈ NP` and
`(permFamily ℚ).HasPolyBitSizeRatDivCircuits`, `PWithOracle (bitGraph encBoolTable
ZeroOnePermanent) enc ⊆ NP enc ∩ coNP enc` (#16470, #891 remain open). -/
theorem PWithOracle_bitGraph_zeroOnePermanent_subset_of_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc ⊆ NP enc ∩ coNP enc :=
  PWithOracle_subset_NP_inter_coNP (bitGraph_zeroOnePermanent_mem_NP_of_ratDiv hPIT hperm)
    (bitGraph_zeroOnePermanent_mem_coNP_of_ratDiv hPIT hperm)

private theorem compl_bitGraph_mem_NSUBEXP_of_false
    (hfalse : {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = false} ∈
      NSUBEXP encPermInst) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits := by
  refine compl_image_mem_NSUBEXP decoderBoolTableNat ?_
  convert hfalse using 1; ext x; simp

private theorem setOf_testBit_mem_NSUBEXP_of_ratDiv_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NSUBEXP encPermInst := by
  obtain ⟨isPrime, hIsPrime, hPrime⟩ := mem_P.mp primes_mem_P
  obtain ⟨qNz, vNz, hvNz, hvSpec⟩ := mem_NP.mp denNonzero_mem_NP
  obtain ⟨P, hP⟩ := setOf_testBit_eq_exists_ratCertified hPrime hvSpec hperm b
  rw [hP]
  exact mem_NSUBEXP_setOf_exists_mem decoderRatWitness
    (mem_NSUBEXP_of_guard (cpt_ratGuard hIsPrime qNz hvNz b) (ratChecksHold_ctt.mem_NSUBEXP hPIT)
      fun _ => Iff.rfl) P

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (subexponential `IntPIT` regime, positive side): under `IntPIT ∈ NSUBEXP` and
`(permFamily ℚ).HasPolyBitSizeRatDivCircuits`, `bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP
encBits` (#16470, #891 remain open). -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderBoolTableNat
    (setOf_testBit_mem_NSUBEXP_of_ratDiv_NSUBEXP hPIT hperm true)

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (subexponential `IntPIT` regime, complement side): under `IntPIT ∈ NSUBEXP` and
`(permFamily ℚ).HasPolyBitSizeRatDivCircuits`, `(bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP
encBits` (#16470, #891 remain open). -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits :=
  compl_bitGraph_mem_NSUBEXP_of_false
    (setOf_testBit_mem_NSUBEXP_of_ratDiv_NSUBEXP hPIT hperm false)

private theorem setOf_testBit_mem_NSUBEXP_of_hasSubexpRatDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasSubexpBitSizeRatDivCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NSUBEXP encPermInst := by
  obtain ⟨isPrime, hIsPrime, hPrime⟩ := mem_P.mp primes_mem_P
  obtain ⟨qNz, vNz, hvNz, hvSpec⟩ := mem_NP.mp denNonzero_mem_NP
  obtain ⟨Cw, dw, hW⟩ := exists_ratWitness_polyBound hPrime hvSpec
  obtain ⟨c, hsubexp, hv, hc⟩ := hperm
  have hcert : ratCertified isPrime qNz vNz b ∈ NP (encProd encPermInst encRatWitness) :=
    mem_NP_of_guard (cpt_ratGuard hIsPrime qNz hvNz b) (ratChecksHold_ctt.mem_NP hPIT)
      fun _ => Iff.rfl
  refine mem_NSUBEXP_of_NP_subexp_witness decoderRatWitness hcert
    (fun _ _ => ratCertified_sound hPrime hvSpec) fun δ hδ => ?_
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hsubexp (δ / 2) (half_pos hδ))
  let len (k : ℕ) := (encRatDivArithCircuit 1 ⟨k * k, c k⟩).length
  let B₀ : ℕ := (Finset.range K₀).sup len
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((show PolynomiallyBounded fun n => n + B₀ + 1 by
        fun_prop).eventually_le_two_pow_ceil_rpow (half_pos hδ)).and
      (eventually_mul_ceil_rpow_add_le_ceil_rpow (half_lt_self hδ) hδ dw (Cw + dw)))
  refine ⟨N₀, fun x hx hbig => ?_⟩
  set E := ⌈((encPermInst x).length : ℝ) ^ (δ / 2)⌉₊
  obtain ⟨hdom, hexp⟩ := hN₀ (encPermInst x).length hbig
  have hL : ∀ k ≤ x.1.length, len k ≤ B₀ + 2 ^ E := fun k hk => by
    rcases lt_or_ge k K₀ with hlt | hge
    · exact (Finset.le_sup (f := len) (Finset.mem_range.mpr hlt)).trans (Nat.le_add_right _ _)
    · exact ((hK₀ k hge).trans (Nat.pow_le_pow_right two_pos (Nat.ceil_mono
        (Real.rpow_le_rpow k.cast_nonneg
          (by exact_mod_cast hk.trans (length_fst_le_encPermInst x)) (half_pos hδ).le)))).trans
        (Nat.le_add_left _ _)
  obtain ⟨w, hw, hlen⟩ := hW hv hc hL hx
  have hbase : x.1.length + (B₀ + 2 ^ E) + 1 ≤ 2 ^ (E + 1) := by
    have := length_fst_le_encPermInst x
    change (encPermInst x).length + B₀ + 1 ≤ 2 ^ E at hdom
    rw [pow_succ]; omega
  refine ⟨w, hw, hlen.trans ?_⟩
  calc Cw * (x.1.length + (B₀ + 2 ^ E) + 1) ^ dw
      ≤ 2 ^ Cw * (2 ^ (E + 1)) ^ dw :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hbase dw)
    _ = 2 ^ (dw * E + (Cw + dw)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ ⌈((encPermInst x).length : ℝ) ^ δ⌉₊ := Nat.pow_le_pow_right two_pos hexp

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (subexponential circuit regime, positive side): under `IntPIT ∈ NP` and
`(permFamily ℚ).HasSubexpBitSizeRatDivCircuits`, `bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP
encBits` (#16470, #891 remain open). -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasSubexpBitSizeRatDivCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderBoolTableNat
    (setOf_testBit_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm true)

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (subexponential circuit regime, complement side): under `IntPIT ∈ NP` and
`(permFamily ℚ).HasSubexpBitSizeRatDivCircuits`, `(bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈
NSUBEXP encBits` (#16470, #891 remain open). -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasSubexpBitSizeRatDivCircuits) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits :=
  compl_bitGraph_mem_NSUBEXP_of_false
    (setOf_testBit_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm false)

end Cslib.Circuits.Arithmetic
