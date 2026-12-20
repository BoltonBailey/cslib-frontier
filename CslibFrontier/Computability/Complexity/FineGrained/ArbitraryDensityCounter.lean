/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.SharpCountingExponent
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Computability.Complexity.FineGrained.CountingSparsificationUniform
import CslibFrontier.Computability.PolyTime.CNF.SparseCNFLeafCounter
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparseIncidenceEndpoint
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparsePolyCounter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingParametersPolyTime
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Arbitrary-density declared counting

A declared `k`-CNF counter whose time is polynomial in `n + m` times
`2 ^ (C · sharpCountingExponent n)`. This is the arbitrary-density bound stated in Appendix D.3
of [OpenAI2026ETH] (p. 57), as a step toward Theorem 1.1 and not that theorem.
`ContractionCounting.exists_modelCounter` already gives the fixed-density half `m ≤ D · n`
on `CNF.numVars`. The declared-variable linear-density lift and one machine that meets both
halves are `Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`, which proves
Theorem 1.1. The search schedule is the uniform declared search
at inverse budget `heavyIncidenceCutoff 1 n`, and each sparse leaf is the Lemma D.2 counter.

## Main results

* `Cslib.Complexity.ArbitraryDensityCounter.exists_arbitraryDensityCounter`
* `Cslib.Complexity.ArbitraryDensityCounter.enc_declared_le`

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.3 (p. 57)
  and Lemma D.2 (pp. 54–56).
-/

public section

namespace Cslib.Complexity.ArbitraryDensityCounter

open Cslib.Logic.PL Cslib.Logic.PL.CNF
open Cslib.Logic.PL.CNF.Sparsification
open Cslib.Logic.PL.ClauseSet.Sparsification
open Cslib.Complexity.SubexponentialSAT
open Cslib.Complexity.SubexponentialSAT.ParameterCheck
open Cslib.Complexity.CountingSparsify
open Sparsify (rounds)
open Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
open Cslib.Complexity.SubexponentialSAT.IncidenceBranching
open Cslib.Circuits.Frontier.IncidenceNetwork
open Cslib.GenericRAM.HeavyBranchFold
open Cslib.BitString
open Cslib.Complexity.SparseCNFLeafCounter
open Cslib.GenericRAM Cslib.GenericRAM.ExhaustiveCountFallback
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem two_le_clog_add_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ Nat.clog 2 (n + 2) :=
  (Nat.log_le_clog 2 (n + 2)).trans'
    (Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 2 ≤ n + 2))

private theorem lam_pow_le_two_mul (lam k : ℕ) : lam ^ k ≤ 2 ^ (lam * k) := by
  calc
    lam ^ k ≤ (2 ^ lam) ^ k := Nat.pow_le_pow_left lam.lt_two_pow_self.le _
    _ = 2 ^ (lam * k) := by rw [← Nat.pow_mul]

/-- Lemma 6.1 row weight of a polylog-dense formula sits in `⌈log₂ n⌉ ^ (2k + 4)` once
`n` exceeds an explicit constant depending only on `k`. -/
private theorem weight_le_clog_pow (k : ℕ) {n B m : ℕ}
    (hn : 2 ^ (320000 * 2 ^ (3 * k) * (k + 2) ^ 3) ≤ n)
    (hB : B ≤ Nat.clog 2 (n + 2) ^ k) (hm : m ≤ B * n) :
    320000 * B ^ 2 * (Nat.log 2 m + 1) ^ 3 * 2 ^ k ≤ Nat.clog 2 n ^ (2 * k + 4) := by
  set lam := Nat.clog 2 n
  let weightK := 320000 * 2 ^ (3 * k) * (k + 2) ^ 3
  have hpow : weightK ≤ lam :=
    (Nat.log_le_clog 2 n).trans' (Nat.le_log_of_pow_le one_lt_two hn)
  have h2pow : 1 ≤ 2 ^ (3 * k) := Nat.one_le_two_pow
  have hcub : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by decide) _
  have hconst : max 2 (k + 1) ≤ weightK := by
    dsimp [weightK]; exact max_le (by nlinarith) (by nlinarith)
  have hlam : k + 1 ≤ lam := (le_max_right ..).trans (hconst.trans hpow)
  have hB2 : Nat.clog 2 (n + 2) ≤ 2 * lam := by
    have hn4 : 4 ≤ n :=
      ((Nat.pow_le_pow_right (by decide : 0 < 2) ((le_max_left ..).trans hconst)).trans hn)
    have hclog2 : Nat.clog 2 (n + 2) ≤ lam + 1 := Nat.clog_le_of_le_pow <| by
      have : n ≤ 2 ^ lam := Nat.le_pow_clog one_lt_two n
      rw [Nat.pow_succ]
      omega
    omega
  have hBpow : B ≤ (2 * lam) ^ k := hB.trans (Nat.pow_le_pow_left hB2 k)
  have hmle : m ≤ 2 ^ (k + lam * (k + 1)) := calc
    m ≤ B * n := hm
    _ ≤ (2 * lam) ^ k * 2 ^ lam := Nat.mul_le_mul hBpow (Nat.le_pow_clog one_lt_two n)
    _ = 2 ^ k * lam ^ k * 2 ^ lam := by rw [Nat.mul_pow]
    _ ≤ 2 ^ k * 2 ^ (lam * k) * 2 ^ lam :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lam_pow_le_two_mul lam k))
    _ = 2 ^ (k + lam * (k + 1)) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hlog : Nat.log 2 m + 1 ≤ lam * (k + 2) := by
    have hlogE : Nat.log 2 m ≤ k + lam * (k + 1) :=
      (Nat.log_mono_right hmle).trans_eq (Nat.log_pow one_lt_two _)
    nlinarith
  have hsq : B ^ 2 ≤ 2 ^ (2 * k) * lam ^ (2 * k) := calc
    B ^ 2 ≤ ((2 * lam) ^ k) ^ 2 := by gcongr
    _ = 2 ^ (2 * k) * lam ^ (2 * k) := by rw [← Nat.pow_mul, Nat.mul_comm k, Nat.mul_pow]
  have hcube : (Nat.log 2 m + 1) ^ 3 ≤ (k + 2) ^ 3 * lam ^ 3 := calc
    (Nat.log 2 m + 1) ^ 3 ≤ (lam * (k + 2)) ^ 3 := by gcongr
    _ = (k + 2) ^ 3 * lam ^ 3 := by rw [Nat.mul_pow, Nat.mul_comm]
  calc 320000 * B ^ 2 * (Nat.log 2 m + 1) ^ 3 * 2 ^ k
      ≤ 320000 * (2 ^ (2 * k) * lam ^ (2 * k)) * ((k + 2) ^ 3 * lam ^ 3) * 2 ^ k := by gcongr
    _ = weightK * lam ^ (2 * k + 3) := by dsimp [weightK]; ring
    _ ≤ lam * lam ^ (2 * k + 3) := by gcongr
    _ = lam ^ (2 * k + 4) := by rw [← Nat.pow_succ']

private def numericSparse (k c : ℕ) (x : ℕ × List (List (List ℕ))) : Bool :=
  checkVarsLt x.1 x.2 && decide (x.2.length ≤ c * x.1) &&
    x.2.all (fun eq => decide (eq.length ≤ Nat.clog 2 x.1 ^ c)) &&
    x.2.all (fun eq => eq.all (fun m => decide (m.length ≤ k)))

private theorem numericSparse_eq_true_iff {k c : ℕ} {x : ℕ × List (List (List ℕ))} :
    numericSparse k c x = true ↔
      (∀ eq ∈ x.2, ∀ m ∈ eq, ∀ v ∈ m, v < x.1) ∧ x.2.length ≤ c * x.1 ∧
        (∀ eq ∈ x.2, eq.length ≤ Nat.clog 2 x.1 ^ c) ∧
        (∀ eq ∈ x.2, ∀ m ∈ eq, m.length ≤ k) := by
  simp only [numericSparse, Bool.and_eq_true, checkVarsLt_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

private theorem computableInPolyTime_numericSparse (k c : ℕ) :
    ComputableInPolyTime (numericSparse k c) (encProd encUnary encSparseSystem) encBool := by
  unfold numericSparse
  fun_prop

private theorem polyBounded_numericBranch_space {k c : ℕ}
    {f : ℕ × List (List (List ℕ)) → ℕ}
    (hok : ComputableInPolyTime (numericSparse k c) (encProd encUnary encSparseSystem) encBool)
    (cs : NativeCertificate f (encProd encUnary encSparseSystem) encNat) {A : ℕ}
    (hfast : ∀ x, numericSparse k c x = true → cs.space x ≤ A * (x.1 + 1) ^ A) :
    PolyBounded (fun x => (encProd encUnary encSparseSystem x).length)
      (NativeCertificate.branch (NativeCertificate.ofPolyTime hok) cs
        countSystemExhaustiveCertificate).space := by
  let len (x : ℕ × List (List (List ℕ))) := (encProd encUnary encSparseSystem x).length
  refine ((NativeCertificate.ofPolyTime_isPolynomial hok).2.add
    (((by growth_poly : PolyBounded len (fun x => A * (len x + 1) ^ A))).add
      polyBounded_countSystemExhaustive_space)).mono fun x => ?_
  have hn : x.1 ≤ len x := by enc_len [len]
  simp only [NativeCertificate.branch_space]
  split
  · next h =>
      calc
        _ ≤ _ + A * (len x + 1) ^ A := Nat.add_le_add_left
          ((hfast x h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))) _
        _ ≤ _ := by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _
  · exact Nat.add_le_add_left (Nat.le_add_left _ _) _

/-- For `n ≥ 20`, the Lemma D.2 size exponent is at most `16 A` times `sharpCountingExponent`. -/
private theorem two_pow_sizeParam_le_sharp (A n : ℕ) (hn : 20 ≤ n) :
    ((2 ^ (A * (n * Nat.clog 2 (Nat.clog 2 n)) / (Nat.log 2 n).sqrt) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * sharpCountingExponent n) := by
  have hquot := div_mul_clog_le_sharpCountingExponent (n := n) (by omega)
  have hexp : ((A * (n * Nat.clog 2 (Nat.clog 2 n)) / (Nat.log 2 n).sqrt : ℕ) : ℝ) ≤
      ((16 * A : ℕ) : ℝ) * sharpCountingExponent n := calc
    _ ≤ ((A * (n * Nat.clog 2 (Nat.clog 2 n)) : ℕ) : ℝ) / ↑(Nat.log 2 n).sqrt := Nat.cast_div_le
    _ = (A : ℝ) * (((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / ↑(Nat.log 2 n).sqrt) := by
        rw [Nat.cast_mul]; ring
    _ ≤ (A : ℝ) * (16 * sharpCountingExponent n) := by gcongr
    _ = ((16 * A : ℕ) : ℝ) * sharpCountingExponent n := by rw [Nat.cast_mul]; ring
  simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp

/-- One more than a block of candidate tuples is a power of two in the row length. -/
private theorem candidateTuple_le_two_pow (m P : ℕ) :
    (2 * m) ^ P + 1 ≤ 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1) + 1) := by
  by_cases hm : m = 0
  · subst hm; cases P <;> simp [Nat.one_le_two_pow]
  · have hbase : 2 * m ≤ 2 ^ (Nat.clog 2 (2 * (m + 1)) + 1) :=
      (Nat.le_pow_clog one_lt_two (2 * (m + 1))).trans' (by omega) |>.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have hpow : (2 * m) ^ P ≤ 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1)) := by
      simpa only [← Nat.pow_mul, Nat.mul_comm] using Nat.pow_le_pow_left hbase P
    have h1 : 1 ≤ (2 * m) ^ P := Nat.one_le_pow _ _ (by omega)
    rw [Nat.pow_succ]
    omega

/-- Degree of the fast-path polylogarithm lifted through `sharpCountingExponent`. -/
private def fastPolylogDegree (k cQ dQ : ℕ) : ℕ :=
  k * dQ + cQ * (k + 4) ^ dQ + (2 * k + 3 + 20000 * (k + 3) ^ 2 * (k + 4))

private theorem add_two_le_two_pow_fast {k n m : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hm : m ≤ Nat.clog 2 (n + 2) ^ k * n) :
    m + 2 ≤ 2 ^ (1 + (k + 1) * Nat.clog 2 (n + 2)) := by
  set lam := Nat.clog 2 (n + 2)
  have hlam : 2 ≤ lam := two_le_clog_add_two hn
  have hself : lam ≤ lam ^ k := Nat.le_self_pow (by omega) _
  have hmul : m + 2 ≤ 2 * lam ^ k * n := by nlinarith
  have hnPow : n ≤ 2 ^ lam := (Nat.le_add_right n 2).trans (Nat.le_pow_clog one_lt_two (n + 2))
  calc m + 2 ≤ 2 * lam ^ k * n := hmul
    _ ≤ 2 * 2 ^ (lam * k) * 2 ^ lam :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (lam_pow_le_two_mul lam k)) hnPow
    _ = 2 ^ (1 + (k + 1) * lam) := by rw [← Nat.pow_one 2, ← pow_add, ← pow_add]; congr 1; ring

/-- The fast leaf's initialization and tuple length are powers of `⌈log₂ (n + 2)⌉`. -/
private theorem fastPolylog_le_clogPow {k cQ dQ n m : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hm : m ≤ Nat.clog 2 (n + 2) ^ k * n) {qInit : ℕ → ℕ}
    (hq : ∀ t, qInit t ≤ cQ * (t + 1) ^ dQ) :
    let lam := Nat.clog 2 (n + 2)
    let D := k * dQ + cQ * (k + 4) ^ dQ + (2 * k + 3 + 20000 * (k + 3) ^ 2 * (k + 4))
    qInit (lam ^ k + Nat.log 2 (m + 2)) ≤ lam ^ D ∧
      20000 * (lam ^ k) ^ 2 * (Nat.log 2 m + 1) ^ 2 *
        (Nat.clog 2 (2 * (m + 1)) + 1) ≤ lam ^ D := by
  set lam := Nat.clog 2 (n + 2)
  set D := k * dQ + cQ * (k + 4) ^ dQ + (2 * k + 3 + 20000 * (k + 3) ^ 2 * (k + 4))
  have hlam : 2 ≤ lam := two_le_clog_add_two hn
  have hpowm := add_two_le_two_pow_fast hk hn hm
  have hlog : Nat.log 2 (m + 2) ≤ 1 + (k + 1) * lam :=
    (Nat.log_mono_right hpowm).trans_eq (Nat.log_pow one_lt_two _)
  have hself : lam ≤ lam ^ k := Nat.le_self_pow (by omega) lam
  have harg : lam ^ k + Nat.log 2 (m + 2) + 1 ≤ (k + 4) * lam ^ k := by nlinarith
  have hqle : qInit (lam ^ k + Nat.log 2 (m + 2)) ≤ lam ^ D := calc
    qInit _ ≤ cQ * (lam ^ k + Nat.log 2 (m + 2) + 1) ^ dQ := hq _
    _ ≤ cQ * ((k + 4) * lam ^ k) ^ dQ := by gcongr
    _ = (cQ * (k + 4) ^ dQ) * lam ^ (k * dQ) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k, Nat.mul_assoc]
    _ ≤ lam ^ (cQ * (k + 4) ^ dQ + k * dQ) := Nat.mul_pow_le_pow_of_add_le hlam le_rfl
    _ ≤ lam ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
  have htup : greedyRowListLength (lam ^ k) m * (Nat.clog 2 (2 * (m + 1)) + 1) ≤ lam ^ D := by
    let Cconst := 20000 * (k + 3) ^ 2 * (k + 4)
    have hlogs : Nat.log 2 m + 1 ≤ (k + 3) * lam := by
      have : Nat.log 2 m ≤ Nat.log 2 (m + 2) := Nat.log_mono_right (by omega)
      nlinarith
    have hclog : Nat.clog 2 (2 * (m + 1)) + 1 ≤ (k + 4) * lam := by
      have h2m : 2 * (m + 1) ≤ 2 ^ (2 + (k + 1) * lam) := calc
        2 * (m + 1) ≤ 2 * (m + 2) := by omega
        _ ≤ 2 * 2 ^ (1 + (k + 1) * lam) := by gcongr
        _ = 2 ^ (2 + (k + 1) * lam) := by rw [← Nat.pow_succ']; congr 1; omega
      have := Nat.clog_le_of_le_pow h2m
      nlinarith
    calc 20000 * (lam ^ k) ^ 2 * (Nat.log 2 m + 1) ^ 2 * (Nat.clog 2 (2 * (m + 1)) + 1)
        ≤ 20000 * lam ^ (2 * k) * ((k + 3) * lam) ^ 2 * ((k + 4) * lam) := by
          rw [← Nat.pow_mul, Nat.mul_comm k 2]; gcongr
      _ = Cconst * lam ^ (2 * k + 3) := by dsimp [Cconst]; ring
      _ ≤ lam ^ (Cconst + (2 * k + 3)) := Nat.mul_pow_le_pow_of_add_le hlam le_rfl
      _ ≤ lam ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D, Cconst]; omega)
  exact ⟨hqle, htup⟩

private theorem two_mul_pow_le_succ {lam D e : ℕ} (hlam : 2 ≤ lam) (he : e ≤ lam ^ D) :
    e + 1 ≤ lam ^ (D + 1) := by
  have : 1 ≤ lam ^ D := Nat.one_le_pow D lam (by omega)
  rw [Nat.pow_succ']
  nlinarith

/-- A fast-path polylogarithm lifts to `2 ^ (C (sharpCountingExponent n + 1))`. -/
private theorem exists_fastPolylog_rpow (k cQ dQ : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ {n m : ℕ} {qInit : ℕ → ℕ}, 2 ≤ n →
      m ≤ Nat.clog 2 (n + 2) ^ k * n → (∀ t, qInit t ≤ cQ * (t + 1) ^ dQ) →
      ((2 ^ qInit (Nat.clog 2 (n + 2) ^ k + Nat.log 2 (m + 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((C : ℝ) * (sharpCountingExponent n + 1)) ∧
      ((2 ^ (20000 * (Nat.clog 2 (n + 2) ^ k) ^ 2 * (Nat.log 2 m + 1) ^ 2 *
          (Nat.clog 2 (2 * (m + 1)) + 1) + 1) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((C : ℝ) * (sharpCountingExponent n + 1)) := by
  let D := fastPolylogDegree k cQ dQ
  obtain ⟨Craw, hraw⟩ := exists_clogPow_le_sharpCountingExponent (D + 1)
  refine ⟨Craw, fun {n m qInit} hn hm hq => ?_⟩
  obtain ⟨hqle, htup⟩ := fastPolylog_le_clogPow hk hn hm hq
  have hlift (e : ℕ) (he : e ≤ Nat.clog 2 (n + 2) ^ (D + 1)) :
      ((2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Craw : ℝ) * (sharpCountingExponent n + 1)) := by
    have hcast : (e : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) ^ (D + 1) := by exact_mod_cast he
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (hcast.trans (hraw n))
  have hlam : 2 ≤ Nat.clog 2 (n + 2) := two_le_clog_add_two hn
  exact ⟨hlift _ (hqle.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))),
    hlift _ (two_mul_pow_le_succ hlam htup)⟩

/-- The fast leaf's candidate-tuple product is absorbed by the polynomial degree and the
size-exponent power of two. -/
private theorem sharpLeafFastNat_le
    (n L polyV polySysV residual tup exp cP dP cTest dTest cS dS A : ℕ)
    (hL : n + 1 ≤ L + 1) (hL2 : 2 ≤ L + 1)
    (hpolyPow : polyV ≤ (L + 1) ^ (cP + dP))
    (hSb : polySysV ≤ cS * (L + 1) ^ dS)
    (hres : residual =
      cTest * (polySysV + 1) ^ dTest + A * (n + 1) ^ A * 2 ^ exp) :
    (3 * n + 1) * (tup + 1) * (polyV + residual) ≤
      (L + 1) ^ (cP + (cTest * (cS + 1) ^ dTest + A + 1) + (A + dS * dTest) + dP + 3) *
        (tup + 1) * 2 ^ exp := by
  let Cextra := cTest * (cS + 1) ^ dTest + A + 1
  let deg := A + dS * dTest
  have h3 : 3 * n + 1 ≤ (L + 1) ^ 2 := by nlinarith
  have hR : residual ≤ Cextra * (L + 1) ^ deg * 2 ^ exp := by
    have hterm : cTest * (polySysV + 1) ^ dTest ≤
        cTest * ((cS + 1) ^ dTest * (L + 1) ^ (dS * dTest)) := by
      simpa only [Nat.succ_eq_add_one] using Nat.mul_le_mul_left cTest
        (Nat.add_one_pow_le_of_le_mul_pow (Nat.succ_pos _) hSb dTest)
    have hdeg1 : (L + 1) ^ (dS * dTest) ≤ (L + 1) ^ deg :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hdeg2 : (n + 1) ^ A ≤ (L + 1) ^ deg :=
      (Nat.pow_le_pow_left hL _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have h1 := Nat.one_le_two_pow (n := exp)
    have hterm' : cTest * (polySysV + 1) ^ dTest ≤
        cTest * (cS + 1) ^ dTest * (L + 1) ^ deg * 2 ^ exp := by
      refine (hterm.trans ?_).trans (Nat.le_mul_of_pos_right _ h1)
      rw [Nat.mul_assoc]
      gcongr
    have hA' : A * (n + 1) ^ A * 2 ^ exp ≤ A * (L + 1) ^ deg * 2 ^ exp := by gcongr
    have hsum' : (cTest * (cS + 1) ^ dTest + A) * (L + 1) ^ deg * 2 ^ exp ≤
        Cextra * (L + 1) ^ deg * 2 ^ exp :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    rw [Nat.add_mul, Nat.add_mul] at hsum'
    rw [hres]
    linarith
  have hsumPow : polyV + residual ≤ (L + 1) ^ (cP + Cextra + deg + dP + 1) * 2 ^ exp := by
    have hpolyE : polyV ≤ (L + 1) ^ (cP + deg + dP) * 2 ^ exp :=
      (hpolyPow.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))).trans
        (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    have hRE : residual ≤ Cextra * (L + 1) ^ (cP + deg + dP) * 2 ^ exp :=
      hR.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
    have hcoeff : (Cextra + 1) * (L + 1) ^ (cP + deg + dP) ≤
        (L + 1) ^ (cP + Cextra + deg + dP + 1) :=
      Nat.mul_pow_le_pow_of_add_le hL2 (by omega)
    calc polyV + residual
        ≤ (Cextra + 1) * (L + 1) ^ (cP + deg + dP) * 2 ^ exp := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          linarith
      _ ≤ (L + 1) ^ (cP + Cextra + deg + dP + 1) * 2 ^ exp := by gcongr
  calc (3 * n + 1) * (tup + 1) * (polyV + residual)
      ≤ (L + 1) ^ 2 * (tup + 1) * ((L + 1) ^ (cP + Cextra + deg + dP + 1) * 2 ^ exp) := by gcongr
    _ = (L + 1) ^ (cP + Cextra + deg + dP + 3) * (tup + 1) * 2 ^ exp := by
        rw [show cP + Cextra + deg + dP + 3 = 2 + (cP + Cextra + deg + dP + 1) by omega,
          Nat.pow_add]
        ring

/-- On the fast path the Lemma D.2 leaf runs in
`(encoding + 1) ^ e · 2 ^ (C · (sharpCountingExponent n + 1))`. -/
private theorem sharpLeafFast_le
    {k A cP dP cQ dQ cS dS cTest dTest Cpoly eBig Cbig : ℕ}
    {B poly qInit polySys : ℕ → ℕ} {R : ℕ × CNF ℕ → ℕ}
    (hPb : ∀ n, poly n ≤ cP * (n + 1) ^ dP)
    (hQb : ∀ t, qInit t ≤ cQ * (t + 1) ^ dQ)
    (hSb : ∀ n, polySys n ≤ cS * (n + 1) ^ dS)
    (hCpoly : ∀ {n m : ℕ} {q : ℕ → ℕ}, 2 ≤ n → m ≤ Nat.clog 2 (n + 2) ^ k * n →
      (∀ t, q t ≤ cQ * (t + 1) ^ dQ) →
      ((2 ^ q (Nat.clog 2 (n + 2) ^ k + Nat.log 2 (m + 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((Cpoly : ℝ) * (sharpCountingExponent n + 1)) ∧
      ((2 ^ (20000 * (Nat.clog 2 (n + 2) ^ k) ^ 2 * (Nat.log 2 m + 1) ^ 2 *
          (Nat.clog 2 (2 * (m + 1)) + 1) + 1) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((Cpoly : ℝ) * (sharpCountingExponent n + 1)))
    (hR : ∀ y : ℕ × CNF ℕ, R y =
      cTest * (polySys (((encProd encUnary encCNF) y).length) + 1) ^ dTest +
        A * (y.1 + 1) ^ A * 2 ^ (A * (y.1 * Nat.clog 2 (Nat.clog 2 y.1)) /
          (Nat.log 2 y.1).sqrt))
    (hBform : ∀ n, B n = Nat.clog 2 (n + 2) ^ k)
    (heBig : eBig =
      cP + (cTest * (cS + 1) ^ dTest + A + 1) + (A + dS * dTest) + dP + 3)
    (hCbig : Cpoly + 16 * A + 1 ≤ Cbig)
    (x : ℕ × CNF ℕ) (h20 : 20 ≤ x.1) (hmLen : x.2.length ≤ B x.1 * x.1) (T : ℕ)
    (hT : T = poly (((encProd encUnary encCNF) x).length) +
      2 ^ qInit (B x.1 + Nat.log 2 (x.2.length + 2)) +
      (3 * x.1 + 1) * ((2 * x.2.length) ^
        (20000 * (B x.1) ^ 2 * (Nat.log 2 x.2.length + 1) ^ 2) + 1) *
        (poly (((encProd encUnary encCNF) x).length) + R x)) :
    (T : ℝ) ≤
      (((encProd encUnary encCNF) x).length + 1 : ℝ) ^ eBig *
        (2 : ℝ) ^ ((Cbig : ℝ) * (sharpCountingExponent x.1 + 1)) := by
  let L := ((encProd encUnary encCNF) x).length
  set s := sharpCountingExponent x.1
  have hL : x.1 + 1 ≤ L + 1 := Nat.add_le_add_right (by enc_len [L]) 1
  obtain ⟨hqPow, hlistPow⟩ := hCpoly (by omega : 2 ≤ x.1) (by simpa only [hBform] using hmLen) hQb
  set m := x.2.length
  set P := greedyRowListLength (B x.1) m
  set exp := A * sizeParam x.1 / (Nat.log 2 x.1).sqrt
  have hpolyPow : poly L ≤ (L + 1) ^ (cP + dP) :=
    (hPb L).trans (Nat.mul_pow_le_pow_of_add_le (by omega) le_rfl)
  have hmul := sharpLeafFastNat_le x.1 L (poly L) (polySys L) (R x)
    (candidateTupleCount m P) exp cP dP cTest dTest cS dS A hL (by omega) hpolyPow (hSb L)
    (by simpa only [L, exp, sizeParam] using hR x)
  let piece : ℕ := Cpoly + 16 * A
  have hs1 : (1 : ℝ) ≤ s := one_le_sharpCountingExponent (by omega)
  have hthree : (3 : ℝ) ≤ (2 : ℝ) ^ (s + 1) :=
    (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have htup : (candidateTupleCount m P + 1 : ℝ) ≤ (2 : ℝ) ^ ((Cpoly : ℝ) * (s + 1)) := by
    have hcast : (candidateTupleCount m P + 1 : ℝ) ≤
        ((2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1) + 1) : ℕ) : ℝ) := by
      exact_mod_cast candidateTuple_le_two_pow m P
    exact hcast.trans (by simpa only [P, greedyRowListLength, hBform, s] using hlistPow)
  have hexpR : ((2 ^ exp : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * (s + 1)) :=
    (two_pow_sizeParam_le_sharp A x.1 h20).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))
  have hprodR : ((3 * x.1 + 1) * (candidateTupleCount m P + 1) * (poly L + R x) : ℝ) ≤
      (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := calc
    _ ≤ (L + 1 : ℝ) ^ eBig * (candidateTupleCount m P + 1 : ℝ) * ((2 ^ exp : ℕ) : ℝ) := by
        rw [heBig]
        exact_mod_cast hmul
    _ ≤ (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((Cpoly : ℝ) * (s + 1)) *
          (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * (s + 1)) := by gcongr
    _ = (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2
        dsimp only [piece]
        push_cast
        ring
  have hpolyR : (poly L : ℝ) ≤ (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    exact (show (poly L : ℝ) ≤ (L + 1 : ℝ) ^ eBig by exact_mod_cast
      (hpolyPow.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))).trans
      (le_mul_of_one_le_right (by positivity) h1)
  have hqR : ((2 ^ qInit (B x.1 + Nat.log 2 (m + 2)) : ℕ) : ℝ) ≤
      (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
    have h1 : (1 : ℝ) ≤ (L + 1 : ℝ) ^ eBig :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
    have hq0 : ((2 ^ qInit (B x.1 + Nat.log 2 (m + 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((Cpoly : ℝ) * (s + 1)) := by simpa only [hBform, s] using hqPow
    have hq' : ((2 ^ qInit (B x.1 + Nat.log 2 (m + 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) :=
      hq0.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)))
    exact hq'.trans (le_mul_of_one_le_left (by positivity) h1)
  have hsplit : (T : ℝ) = (poly L : ℝ) + ((2 ^ qInit (B x.1 + Nat.log 2 (m + 2)) : ℕ) : ℝ) +
      ((3 * x.1 + 1) * (candidateTupleCount m P + 1) * (poly L + R x) : ℝ) := by
    rw [hT]
    push_cast [L, m, P, candidateTupleCount, greedyRowListLength]
    rfl
  calc (T : ℝ) ≤ 3 * (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by linarith
    _ ≤ (2 : ℝ) ^ (s + 1) * (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by gcongr
    _ = (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece + 1 : ℕ) * (s + 1)) := by
        rw [mul_comm ((2 : ℝ) ^ (s + 1)), mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2
        push_cast
        ring
    _ ≤ (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((Cbig : ℝ) * (s + 1)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr))
          (by positivity)

/-- Off the fast path the leaf is the polynomial counter, still inside the same envelope. -/
private theorem sharpLeafSlow_le {cP dP eBig Cbig : ℕ} {poly : ℕ → ℕ}
    (hPb : ∀ n, poly n ≤ cP * (n + 1) ^ dP)
    (heBig : cP + dP ≤ eBig) (x : ℕ × CNF ℕ) (T : ℕ)
    (hT : T = poly (((encProd encUnary encCNF) x).length)) :
    (T : ℝ) ≤
      (((encProd encUnary encCNF) x).length + 1 : ℝ) ^ eBig *
        (2 : ℝ) ^ ((Cbig : ℝ) * (sharpCountingExponent x.1 + 1)) := by
  let L := ((encProd encUnary encCNF) x).length
  let s := sharpCountingExponent x.1
  have hL1 : 1 ≤ L := by
    unfold L
    enc_len
  have hexp1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((Cbig : ℝ) * (s + 1)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (sharpCountingExponent_nonneg _) zero_le_one))
  have hle : poly L ≤ (L + 1) ^ eBig :=
    (hPb L).trans (Nat.mul_pow_le_pow_of_add_le (by omega : 2 ≤ L + 1) heBig)
  calc
    (T : ℝ) = (poly L : ℝ) := by rw [hT]
    _ ≤ (L + 1 : ℝ) ^ eBig := by exact_mod_cast hle
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hexp1

/-- **Lemma D.2 leaf at a caller-chosen exhaustive threshold.** Total on declared `k`-CNF inputs.
Exact below `n₀` and on clause lists of length at most `⌈log₂ (n + 2)⌉ ^ k` per variable.
Time is a polynomial in the encoding length times `2 ^ (C · (sharpCountingExponent n + 1))`. -/
private theorem exists_sharpLeafMachine (k : ℕ) (hk : 2 ≤ k) (n₀ : ℕ) :
    ∃ (g : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (C e a b : ℕ),
      ComputableInOWithOutput g (encProd encUnary encCNF) encNat T S ∧
      (∀ n ψ, (∀ c ∈ ψ, c.length ≤ k) → ψ.vars.toFinset ⊆ Finset.range n →
        (n < n₀ ∨ ψ.length ≤ Nat.clog 2 (n + 2) ^ k * n) →
          g (n, ψ) = CNF.modelCount ψ) ∧
      (∀ x, (T x : ℝ) ≤ (((encProd encUnary encCNF) x).length + 1 : ℝ) ^ e *
        (2 : ℝ) ^ ((C : ℝ) * (sharpCountingExponent x.1 + 1))) ∧
      (∀ x, S x ≤ a * (((encProd encUnary encCNF) x).length + 1) ^ b) ∧
      (∀ x, g x ≤ 2 ^ x.2.numVars) := by
  let weightK := 320000 * 2 ^ (3 * k) * (k + 2) ^ 3
  let c := 2 * k + 4
  let Ncut := max (max n₀ 20) (2 ^ weightK)
  let B : ℕ → ℕ := fun n => Nat.clog 2 (n + 2) ^ k
  obtain ⟨f, fast, A, hf⟩ := exists_sparsePolynomialCounter k c
  have hok := computableInPolyTime_numericSparse k c
  have hSpace := polyBounded_numericBranch_space hok fast fun x hx => by
    obtain ⟨hv, hl, hm, hd⟩ := numericSparse_eq_true_iff.mp hx
    exact (hf x.1 x.2 hv hl hm hd).2.2
  let guarded := NativeCertificate.branch (NativeCertificate.ofPolyTime hok) fast
    countSystemExhaustiveCertificate
  let polyCounter : ℕ × List (List (List ℕ)) → ℕ :=
    fun y => if numericSparse k c y then f y else countSystemExhaustive y
  have hN : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := by fun_prop
  have hB : ComputableInPolyTime B encUnary encUnary := by unfold B; fun_prop
  obtain ⟨poly, qInit, polySys, hpoly, hqInit, hpolySys, hO⟩ :=
    computableInO_sparseCNFLeafCounter (NOf := id) (BOf := B) k Ncut hN hB guarded hSpace
  obtain ⟨cTest, dTest, hTest⟩ := (NativeCertificate.ofPolyTime_isPolynomial hok).1.exists_le
  let R : ℕ × CNF ℕ → ℕ := fun x =>
    cTest * (polySys (((encProd encUnary encCNF) x).length) + 1) ^ dTest +
      A * (x.1 + 1) ^ A * 2 ^ (A * sizeParam x.1 / (Nat.log 2 x.1).sqrt)
  have hValid : ValidPolyTimeBound encUnary id B k Ncut guarded polySys R := by
    intro x hent sys hsys hlen
    obtain ⟨_, _, _, hge0, hlen0⟩ := entersSparseFastPath_eq_true_iff.mp hent
    have hge : 2 ^ weightK ≤ x.1 := (Nat.le_max_right _ _).trans hge0
    have hv := fun eq heq m hm v hv => ((hsys.2 eq heq).2.2 m hm).2 v hv
    have hl := hsys.1.trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ c))
    have hm := fun eq heq => ((hsys.2 eq heq).2.1).trans
      (by simpa [initialRowWeightBound] using weight_le_clog_pow k hge (by simp [B]) hlen0)
    have hd := fun eq heq m hm => ((hsys.2 eq heq).2.2 m hm).1
    have hnum : numericSparse k c (x.1, sys) = true :=
      numericSparse_eq_true_iff.mpr ⟨hv, hl, hm, hd⟩
    simp only [guarded, NativeCertificate.branch_time, id_eq, hnum, R]
    exact Nat.add_le_add ((hTest (x.1, sys)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) _))) (hf x.1 sys hv hl hm hd).2.1
  have hcomp := hO R hValid
  obtain ⟨cP, dP, hPb⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
  obtain ⟨cQ, dQ, hQb⟩ := Cslib.polynomiallyBounded_iff_le.mp hqInit
  obtain ⟨cS, dS, hSb⟩ := Cslib.polynomiallyBounded_iff_le.mp hpolySys
  obtain ⟨Cpoly, hCpoly⟩ := exists_fastPolylog_rpow k cQ dQ (by omega)
  refine ⟨sparseCNFLeafCounter id B k Ncut polyCounter,
      sparseCNFTimeBound encUnary id B k Ncut poly qInit R,
      fun x => poly (((encProd encUnary encCNF) x).length),
      Cpoly + 16 * A + 1,
      cP + (cTest * (cS + 1) ^ dTest + A + 1) + (A + dS * dTest) + dP + 3,
      cP, dP, by simpa [polyCounter, guarded] using hcomp, ?_, ?_, fun x => hPb _,
      fun x => sparseCNFLeafCounter_le_two_pow_numVars id B k Ncut polyCounter x⟩
  · intro n ψ hw hsub hdom
    have hdom' : ψ.length ≤ B n * n ∨ ψ = [] ∨ [] ∈ ψ ∨ n < Ncut := hdom.elim
      (fun hlt => Or.inr <| Or.inr <| Or.inr <|
        lt_of_lt_of_le hlt ((Nat.le_max_left n₀ 20).trans (Nat.le_max_left _ _)))
      (fun hlen => Or.inl (by simpa [B] using hlen))
    refine sparseCNFLeafCounter_eq_modelCount (NOf := id) (BOf := B) (p := n)
      hw hsub hdom' fun _ sys hsys => ?_
    by_cases hnum : numericSparse k c (n, sys) = true
    · obtain ⟨hv, hl, hm, hd⟩ := numericSparse_eq_true_iff.mp hnum
      simp only [polyCounter, hnum, id]
      exact (hf n sys hv hl hm hd).1.trans
        (rootCount_eq_commonZeroCount (fun eq heq => (hsys.2 eq heq).1)
          (fun eq heq m hm v hv => ((hsys.2 eq heq).2.2 m hm).2 v hv))
    · simp only [polyCounter, hnum, id_eq]
      exact countSystemExhaustive_eq_commonZeroCount fun eq heq =>
        ⟨(hsys.2 eq heq).1, fun m hm v hv => ((hsys.2 eq heq).2.2 m hm).2 v hv⟩
  · intro x
    by_cases hent : entersSparseFastPath k Ncut x.1 (B x.1) x.2 = true
    · obtain ⟨_, _, _, hNge, hmLen⟩ := entersSparseFastPath_eq_true_iff.mp hent
      exact sharpLeafFast_le (A := A) (cTest := cTest) (dTest := dTest) (R := R)
        (hR := fun _ => rfl) (hBform := fun _ => rfl)
        (heBig := rfl) (hCbig := le_rfl) hPb hQb hSb hCpoly x
        (((Nat.le_max_right n₀ 20).trans (Nat.le_max_left _ _)).trans hNge) hmLen _
        (by simp [sparseCNFTimeBound, hent, candidateTupleCount, greedyRowListLength, B])
    · exact sharpLeafSlow_le hPb (by omega) x _ (by simp [sparseCNFTimeBound,
        show entersSparseFastPath k Ncut x.1 (B x.1) x.2 = false by simpa using hent])

/-- Inverse group budget `max 1 ⌈√⌈log₂ n⌉⌉`, the `M = 1` heavy-incidence cutoff. -/
private def budget (n : ℕ) : ℕ := max 1 (heavyIncidenceCutoff 1 n)

private theorem budget_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Nat.sqrt (Nat.clog 2 n) ≤ budget n ∧ budget n ≤ Nat.sqrt (Nat.clog 2 n) + 1 := by
  have hdiv : ⌈((1 : ℕ) : ℝ) / (n : ℝ)⌉₊ = 1 := (Nat.ceil_eq_iff (by decide)).mpr
    ⟨by push_cast; positivity, by rw [Nat.cast_one, div_le_one (by positivity)]; exact_mod_cast hn⟩
  have hcut := heavyIncidenceCutoff_eq_ceil_mul (M := 1) hn
  rw [hdiv, Nat.one_mul] at hcut
  rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt, budget, hcut]
  exact ⟨(Nat.floor_le_ceil _).trans (Nat.le_max_right _ _),
    Nat.max_le.mpr ⟨by omega, Nat.ceil_le_floor_add_one _⟩⟩

private theorem computableInPolyTime_budget :
    ComputableInPolyTime budget encUnary encNat := by
  have hconst : ComputableInPolyTime (fun _ : ℕ => (1 : ℕ)) encUnary encNat := by fun_prop
  exact ComputableInPolyTime.binary_max' hconst
    (ParameterCheck.computableInPolyTime_heavyIncidenceCutoff_apply hconst
      ComputableInPolyTime.unary_to_binary)

/-- The occurrence bound of a threshold base at most `(2A) t²`, with `t ≤ 2 √λ`,
is at most `k (2A)^(k-1) 2^(2k-1) λ^(k-1)`. -/
private theorem occBound_le_scaled (k : ℕ) (hk : 2 ≤ k) (A t lam : ℕ) (ht1 : 1 ≤ t)
    (hts : t ≤ 2 * Nat.sqrt lam) (base : ℕ → ℕ)
    (hA : ∀ B, 1 ≤ B → base B ≤ A * B * (Nat.clog 2 B + 1))
    (hpos : 2 ≤ base t) :
    occBound k (base t) ≤
      k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1) * lam ^ (k - 1) := by
  set M := base t
  have hM : M ≤ (2 * A) * t ^ 2 := calc
    M ≤ A * t * (Nat.clog 2 t + 1) := hA t ht1
    _ ≤ A * t * (2 * t) := by
      gcongr
      have := Nat.clog_le_self 2 t
      omega
    _ = (2 * A) * t ^ 2 := by ring
  have hsum : ∑ j ∈ Finset.range k, M ^ j ≤ k * M ^ (k - 1) := by
    calc ∑ j ∈ Finset.range k, M ^ j ≤ ∑ _j ∈ Finset.range k, M ^ (k - 1) :=
          Finset.sum_le_sum fun j hj =>
            Nat.pow_le_pow_right (by omega) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
      _ = k * M ^ (k - 1) := by simp [Finset.sum_const, Finset.card_range]
  have hpow : M ^ (k - 1) ≤ (2 * A) ^ (k - 1) * (2 ^ (2 * (k - 1)) * lam ^ (k - 1)) := calc
    M ^ (k - 1) ≤ ((2 * A) * t ^ 2) ^ (k - 1) := by gcongr
    _ = (2 * A) ^ (k - 1) * t ^ (2 * (k - 1)) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ (2 * A) ^ (k - 1) * (2 * Nat.sqrt lam) ^ (2 * (k - 1)) := by gcongr
    _ = (2 * A) ^ (k - 1) * (2 ^ (2 * (k - 1)) * (Nat.sqrt lam ^ 2) ^ (k - 1)) := by
        congr 1
        rw [Nat.mul_pow, Nat.pow_mul (Nat.sqrt lam)]
    _ ≤ (2 * A) ^ (k - 1) * (2 ^ (2 * (k - 1)) * lam ^ (k - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sqrt_le' lam) _))
  calc occBound k M = 2 * ∑ j ∈ Finset.range k, M ^ j := by simp [occBound, countingThreshold]
    _ ≤ 2 * (k * M ^ (k - 1)) := by gcongr
    _ ≤ 2 * (k * ((2 * A) ^ (k - 1) * (2 ^ (2 * (k - 1)) * lam ^ (k - 1)))) := by gcongr
    _ = k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1) * lam ^ (k - 1) := by
        rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, Nat.pow_succ]
        ring

/-- Past an explicit logarithmic threshold, one more than the occurrence bound of the
`⌈√⌈log₂ n⌉⌉` schedule fits in `⌈log₂ (n + 2)⌉ ^ k`. -/
private theorem occBound_add_one_le_clog_pow (k : ℕ) (hk : 2 ≤ k) (A : ℕ) (base : ℕ → ℕ)
    (hA : ∀ B, 1 ≤ B → base B ≤ A * B * (Nat.clog 2 B + 1))
    (hpos : ∀ B, 1 ≤ B → 2 ≤ base B) {n : ℕ}
    (hn : k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1) + 1 ≤ Nat.clog 2 n) :
    occBound k (base (budget n)) + 1 ≤ Nat.clog 2 (n + 2) ^ k := by
  set lam := Nat.clog 2 n
  set D := k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1)
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp [lam] at hn
  have hts : budget n ≤ 2 * Nat.sqrt lam := by
    have : budget n ≤ Nat.sqrt lam + 1 := (budget_sqrt hn1).2
    have : 1 ≤ Nat.sqrt lam := Nat.sqrt_pos.mpr (by omega)
    omega
  have hocc : occBound k (base (budget n)) ≤ D * lam ^ (k - 1) :=
    occBound_le_scaled k hk A (budget n) lam (le_max_left _ _) hts base hA
      (hpos _ (le_max_left _ _))
  have hone : 1 ≤ lam ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  calc occBound k (base (budget n)) + 1 ≤ (D + 1) * lam ^ (k - 1) := by nlinarith
    _ ≤ lam * lam ^ (k - 1) := by gcongr
    _ = lam ^ k := by rw [← Nat.pow_succ']; congr 1; omega
    _ ≤ Nat.clog 2 (n + 2) ^ k := by gcongr; exact Nat.clog_mono_right _ (Nat.le_add_right _ _)

private theorem computableInPolyTime_threshold (k : ℕ) :
    ComputableInPolyTime
      (fun (n, j, count) =>
        decide (countingThreshold (countingThresholdBase k (budget n)) j ≤ count))
      (encProd encUnary (encProd encUnary encUnary)) encBool :=
  computableInPolyTime_countingThreshold_le_binary.comp
    ((((computableInPolyTime_countingThresholdBase k).comp computableInPolyTime_budget).comp
        (by polytime : ComputableInPolyTime (fun (n, _j, _count) => n)
          (encProd encUnary (encProd encUnary encUnary)) encUnary)).prod
      (snd encUnary (encProd encUnary encUnary)))

/-- Depth of the `⌈√⌈log₂ n⌉⌉` schedule is polynomial in the encoding length. -/
private theorem polyBounded_depth (k : ℕ) (hk : 2 ≤ k) :
    PolyBounded (fun x : (ℕ × CNF ℕ) => ((encProd encUnary encCNF) x).length)
      (fun x => countingDepthCoeff k (countingThresholdBase k (budget x.1))) := by
  obtain ⟨A, hA⟩ := exists_countingThresholdBase_le_mul_clog hk
  refine PolyBounded.of_forall_le (countingBChoiceCoeff k * (2 * A + 2) ^ k) (2 * k) fun x => ?_
  set n := x.1
  have hbudget : budget n ≤ n + 2 := by
    cases n with
    | zero => simp [budget, show heavyIncidenceCutoff 1 0 = 0 by decide]
    | succ n =>
      have := (budget_sqrt (by omega : 1 ≤ n + 1)).2
      have := Nat.sqrt_le_self (Nat.clog 2 (n + 1))
      have := Nat.clog_le_self 2 (n + 1)
      omega
  have hM : countingThresholdBase k (budget n) ≤ (2 * A + 2) * (n + 2) ^ 2 := calc
    countingThresholdBase k (budget n) ≤ A * budget n * (Nat.clog 2 (budget n) + 1) :=
      hA (budget n) (le_max_left _ _)
    _ ≤ A * (n + 2) * (2 * (n + 2)) := by
      gcongr
      have := Nat.clog_le_self 2 (budget n)
      omega
    _ = 2 * A * (n + 2) ^ 2 := by ring
    _ ≤ (2 * A + 2) * (n + 2) ^ 2 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hdepth := countingDepthCoeff_le_mul_pow (k := k)
    (M := countingThresholdBase k (budget n))
    ((by decide : 1 ≤ 2).trans (two_le_countingThresholdBase k (budget n)))
  have hn : n + 2 ≤ ((encProd encUnary encCNF) x).length + 1 := by
    simpa only [n] using (by enc_len : x.1 + 2 ≤ ((encProd encUnary encCNF) x).length + 1)
  have hpow : countingThresholdBase k (budget n) ^ (k - 2) ≤
      (2 * A + 2) ^ k * (n + 2) ^ (2 * k) := calc
    _ ≤ ((2 * A + 2) * (n + 2) ^ 2) ^ (k - 2) := by gcongr
    _ = (2 * A + 2) ^ (k - 2) * (n + 2) ^ (2 * (k - 2)) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ (2 * A + 2) ^ k * (n + 2) ^ (2 * k) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
  calc countingDepthCoeff k _ ≤ countingBChoiceCoeff k * ((2 * A + 2) ^ k * (n + 2) ^ (2 * k)) :=
        hdepth.trans (by gcongr)
    _ ≤ countingBChoiceCoeff k * (2 * A + 2) ^ k *
          (((encProd encUnary encCNF) x).length + 1) ^ (2 * k) := by
        rw [Nat.mul_assoc]
        gcongr

/-- A valid declared input's encoding is polynomial in `n + m`. `n` is the unary declared count. -/
theorem enc_declared_le {k n : ℕ} {ψ : CNF ℕ} (hv : validDeclaredInput k n ψ = true) :
    ((encProd encUnary encCNF) (n, ψ)).length + 1 ≤ (n + ψ.length + 2) ^ (10 * k + 14) := by
  have ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
  have hlit (c : Clause ℕ) (hc : c ∈ ψ) (lit : ℕ × Bool) (hl : lit ∈ c) :
      (encProd encNat encBool lit).length ≤ 2 * n + 4 := by
    rw [length_encProd]
    have hvlt : lit.1 < n :=
      Finset.mem_range.mp (hsub (List.mem_toFinset.mpr (CNF.mem_vars.2 ⟨c, hc, lit.2, hl⟩)))
    have hsize : (encNat lit.1).length ≤ lit.1 := by
      change (Nat.bits lit.1).length ≤ lit.1
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr lit.1.lt_two_pow_self
    have hbool : (encBool lit.2).length ≤ 1 := by simp [encBool]
    omega
  have hclause (c : Clause ℕ) (hc : c ∈ ψ) :
      (encList (encProd encNat encBool) c).length ≤ (k + 1) * (4 * n + 9) :=
    (length_encList_le _ _ (hlit c hc)).trans (by nlinarith [hw c hc])
  have hcnf : (encCNF ψ).length ≤ ψ.length * (2 * ((k + 1) * (4 * n + 9)) + 1) :=
    length_encList_le _ ψ hclause
  let B := n + ψ.length + 2
  have hpair : ((encProd encUnary encCNF) (n, ψ)).length + 1 = 2 * n + 2 + (encCNF ψ).length := by
    rw [length_encProd]; enc_len
  have hquad : ((encProd encUnary encCNF) (n, ψ)).length + 1 ≤ (10 * k + 12) * B ^ 2 := by
    have hwide : 2 * ((k + 1) * (4 * n + 9)) + 1 ≤ (10 * (k + 1) + 1) * B := by dsimp [B]; nlinarith
    have hmul : ψ.length * (2 * ((k + 1) * (4 * n + 9)) + 1) ≤ (10 * (k + 1) + 1) * B ^ 2 := by
      calc _ ≤ ψ.length * ((10 * (k + 1) + 1) * B) := by gcongr
        _ ≤ B * ((10 * (k + 1) + 1) * B) := by gcongr; dsimp [B]; omega
        _ = (10 * (k + 1) + 1) * B ^ 2 := by ring
    rw [hpair]; dsimp [B] at hmul ⊢; nlinarith
  exact hquad.trans (Nat.mul_pow_le_pow_of_add_le (by dsimp [B]; omega) (by omega))

/-- `(2 : ℝ) ^ (C · (s + 1)) = 2 ^ C · (2 : ℝ) ^ (C · s)`. -/
private theorem leafExponent_shift {Tg : (ℕ × CNF ℕ) → ℕ} {Cg eg : ℕ}
    (htime : ∀ y, (Tg y : ℝ) ≤ ((((encProd encUnary encCNF) y).length : ℝ) + 1) ^ eg *
      (2 : ℝ) ^ ((Cg : ℝ) * (sharpCountingExponent y.1 + 1))) (y : (ℕ × CNF ℕ)) :
    (Tg y : ℝ) ≤ ((2 ^ Cg : ℕ) : ℝ) * ((((encProd encUnary encCNF) y).length : ℝ) + 1) ^ eg *
      (2 : ℝ) ^ ((Cg : ℝ) * sharpCountingExponent y.1) := by
  have hpow : (2 : ℝ) ^ ((Cg : ℝ) * (sharpCountingExponent y.1 + 1)) =
      ((2 ^ Cg : ℕ) : ℝ) * (2 : ℝ) ^ ((Cg : ℝ) * sharpCountingExponent y.1) := by
    rw [mul_add, mul_one, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm,
      Real.rpow_natCast, Nat.cast_pow, Nat.cast_two]
  have := htime y
  rw [hpow] at this
  linarith

/-- One more than the round count of the `⌈√⌈log₂ n⌉⌉` schedule is
`2 ^ (19 · sharpCountingExponent n)`, up to the constant `2 ^ 22`. -/
private theorem rounds_add_one_le_sharp {k : ℕ} {x : ℕ × CNF ℕ}
    (hv : validDeclaredInput k x.1 x.2 = true) :
    ((2 ^ (x.2.distinctVars.length / budget x.1 + 2) + 1 : ℕ) : ℝ) ≤
      ((2 ^ 22 : ℕ) : ℝ) * (2 : ℝ) ^ ((19 : ℝ) * sharpCountingExponent x.1) := by
  have hvars : x.2.distinctVars.length ≤ x.1 := by
    simpa only [CNF.length_distinctVars] using schedule_numVars_le hv
  have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ ((19 : ℝ) * sharpCountingExponent x.1) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) (sharpCountingExponent_nonneg _))
  by_cases h20 : 20 ≤ x.1
  · have hs := one_le_sharpCountingExponent (n := x.1) (by omega)
    have hdiv := div_mul_clog_le_sharpCountingExponent (n := x.1) (by omega)
    have hsqrt : 1 ≤ Nat.sqrt (Nat.clog 2 x.1) :=
      Nat.sqrt_pos.mpr (Nat.clog_pos (by decide) (by omega))
    have hquot : x.1 / budget x.1 ≤ x.1 / Nat.sqrt (Nat.clog 2 x.1) :=
      Nat.div_le_div_left (budget_sqrt (by omega)).1 hsqrt
    have hclog : 1 ≤ Nat.clog 2 (Nat.clog 2 x.1) := Nat.clog_pos (by decide) <| by
      by_contra h; have := (Nat.clog_le_iff_le_pow (by decide)).mp (Nat.not_lt.mp h); omega
    have hlog : (Nat.sqrt (Nat.log 2 x.1) : ℝ) ≤
        (Nat.sqrt (Nat.clog 2 x.1) : ℝ) * (Nat.clog 2 (Nat.clog 2 x.1) : ℝ) := by
      exact_mod_cast
        (Nat.sqrt_le_sqrt (Nat.log_le_clog _ _)).trans (Nat.le_mul_of_pos_right _ hclog)
    have hreal : ((x.1 / budget x.1 : ℕ) : ℝ) ≤ 16 * sharpCountingExponent x.1 := by
      have hrpos : (0 : ℝ) < Nat.sqrt (Nat.log 2 x.1) :=
        Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (Nat.log_pos (by decide) (by omega)))
      have hcross : (x.1 : ℝ) / Nat.sqrt (Nat.clog 2 x.1) ≤
          ((x.1 * Nat.clog 2 (Nat.clog 2 x.1) : ℕ) : ℝ) / Nat.sqrt (Nat.log 2 x.1) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hsqrt) hrpos, Nat.cast_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) x.1]
      exact (Nat.cast_le.mpr hquot).trans (Nat.cast_div_le.trans (hcross.trans hdiv))
    have hpow :
        2 ^ (x.2.distinctVars.length / budget x.1 + 2) + 1 ≤ 2 ^ (x.1 / budget x.1 + 3) := by
      have h1 : 1 ≤ 2 ^ (x.2.distinctVars.length / budget x.1 + 2) := Nat.one_le_two_pow
      have h2 : 2 ^ (x.2.distinctVars.length / budget x.1 + 2) * 2 =
          2 ^ (x.2.distinctVars.length / budget x.1 + 3) := (Nat.pow_succ ..).symm
      have h3 : 2 ^ (x.2.distinctVars.length / budget x.1 + 3) ≤ 2 ^ (x.1 / budget x.1 + 3) :=
        Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.div_le_div_right hvars) _)
      omega
    have hexp : ((x.1 / budget x.1 + 3 : ℕ) : ℝ) ≤ 19 * sharpCountingExponent x.1 := by
      push_cast; linarith
    calc ((2 ^ (x.2.distinctVars.length / budget x.1 + 2) + 1 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((x.1 / budget x.1 + 3 : ℕ) : ℝ) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using
            (Nat.cast_le (α := ℝ)).mpr hpow
      _ ≤ (2 : ℝ) ^ (19 * sharpCountingExponent x.1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ ((2 ^ 22 : ℕ) : ℝ) * (2 : ℝ) ^ ((19 : ℝ) * sharpCountingExponent x.1) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
  · have hdiv : x.2.distinctVars.length / budget x.1 + 2 ≤ 21 := by
      have := Nat.div_le_self x.2.distinctVars.length (budget x.1); omega
    have hsmall : 2 ^ (x.2.distinctVars.length / budget x.1 + 2) + 1 ≤ 2 ^ 22 :=
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hdiv) 1).trans (by decide)
    exact ((Nat.cast_le (α := ℝ)).mpr hsmall).trans (le_mul_of_one_le_right (by positivity) hpos)

/-- The schedule counter's encoding-length time bound is polynomial in `n + m` times
`2 ^ ((A + 1) · sharpCountingExponent n)`. -/
private theorem arbitraryDensityTime_le {k : ℕ} {T : ℕ × CNF ℕ → ℕ} {Aj c e : ℕ}
    (hTenc : ∀ x : ℕ × CNF ℕ, (T x : ℝ) ≤
      c * ((2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
        ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ e) + c)
    {x : ℕ × CNF ℕ} (hn : 20 ≤ x.1) (hv : validDeclaredInput k x.1 x.2 = true) :
    (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ (c + 2 * (10 * k + 14) * e) *
      (2 : ℝ) ^ (((Aj + 1 : ℕ) : ℝ) * sharpCountingExponent x.1) := by
  let E := 10 * k + 14
  set B := x.1 + x.2.length + 1
  have hB : 2 ≤ B := by omega
  set s : ℝ := sharpCountingExponent x.1
  have hs : (1 : ℝ) ≤ s := one_le_sharpCountingExponent (n := x.1) (by omega)
  have hsize : ((encProd encUnary encCNF) x).length + 1 ≤ (2 * B) ^ E :=
    (enc_declared_le hv).trans (Nat.pow_le_pow_left (by omega) _)
  have hpolyR : ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ e ≤ (B : ℝ) ^ (2 * E * e) := by
    exact_mod_cast (calc
      (((encProd encUnary encCNF) x).length + 1) ^ e ≤ ((2 * B) ^ E) ^ e := by gcongr
      _ = 2 ^ (E * e) * B ^ (E * e) := by rw [← Nat.pow_mul, Nat.mul_pow]
      _ ≤ B ^ (E * e) * B ^ (E * e) := by gcongr
      _ = B ^ (2 * E * e) := by rw [← Nat.pow_add]; ring)
  have hc : (c : ℝ) ≤ (B : ℝ) ^ c := by
    exact_mod_cast (by simpa only [Nat.pow_zero, Nat.mul_one] using
      Nat.mul_pow_le_pow_of_add_le hB (show c + 0 ≤ c by omega))
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((Aj : ℝ) * s) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hBpow : (1 : ℝ) ≤ (B : ℝ) ^ (2 * E * e) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
  have hmul : (c : ℝ) * ((2 : ℝ) ^ ((Aj : ℝ) * s) *
      ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ e) ≤
      (c : ℝ) * ((2 : ℝ) ^ ((Aj : ℝ) * s) * (B : ℝ) ^ (2 * E * e)) := by gcongr
  have hc1 : (c : ℝ) ≤ (c : ℝ) * ((2 : ℝ) ^ ((Aj : ℝ) * s) * (B : ℝ) ^ (2 * E * e)) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le h2 hBpow)
  have hT' : (T x : ℝ) ≤ 2 * ((c : ℝ) * ((2 : ℝ) ^ ((Aj : ℝ) * s) * (B : ℝ) ^ (2 * E * e))) := by
    linarith [hTenc x]
  calc (T x : ℝ)
      ≤ 2 * ((B : ℝ) ^ c * ((2 : ℝ) ^ ((Aj : ℝ) * s) * (B : ℝ) ^ (2 * E * e))) :=
        hT'.trans (by gcongr)
    _ = (B : ℝ) ^ (c + 2 * E * e) * (2 : ℝ) ^ ((Aj : ℝ) * s + 1) := by
        rw [pow_add, Real.rpow_add_one (by norm_num)]; ring
    _ ≤ (B : ℝ) ^ (c + 2 * E * e) * (2 : ℝ) ^ (((Aj + 1 : ℕ) : ℝ) * s) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith))
          (by positivity)

/-- **Arbitrary-density bound of Appendix D.3, as a step.** Not Theorem 1.1.
`ContractionCounting.exists_modelCounter` already gives the fixed-density half on `CNF.numVars`.
The declared-variable linear-density lift and one machine that meets both halves are
`Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`, which proves Theorem 1.1.
For every `k` there is a total declared counter, built at width `max 2 k`.
On a valid input it returns the model count over the declared variables, in time polynomial in
`n + m` times `2 ^ (C · sharpCountingExponent n)` once `n ≥ 20`, and in polynomial workspace. -/
theorem exists_arbitraryDensityCounter (k : ℕ) :
    ∃ (count : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (C e a b : ℕ),
      ComputableInOWithOutput count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        CNF.modelCountOn x.2 (Finset.range x.1) else 0) ∧
      (∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
        (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1)) ∧
      (∀ x, validDeclaredInput k x.1 x.2 = true →
        S x ≤ a * (x.1 + x.2.length + 1) ^ b) := by
  let K := max 2 k
  obtain ⟨A, hA⟩ := exists_countingThresholdBase_le_mul_clog (Nat.le_max_left 2 k)
  let Dcap := K * (2 * A) ^ (K - 1) * 2 ^ (2 * K - 1)
  obtain ⟨g, Tg, Sg, Cg, eg, ag, bg, hg, hcorrect, htime, hspace, hcap⟩ :=
    exists_sharpLeafMachine K (Nat.le_max_left 2 k) (2 ^ (Dcap + 1))
  let MOf (n : ℕ) := countingThresholdBase K (budget n)
  obtain ⟨count, T, S, Aj, c, e, a, b, hcomp, hcorr, hTenc, hSenc⟩ :=
    exists_declaredCounterOfSchedule k budget MOf (fun n => countingDepthCoeff K (MOf n)) K
      sharpCountingExponent computableInPolyTime_budget (computableInPolyTime_threshold K)
      (by omega : 1 ≤ K) (fun n => two_le_countingThresholdBase K (budget n)) (Nat.le_max_right 2 k)
      (fun _ => countingTreeBound_countingThresholdBase (by omega : 1 ≤ K) (le_max_left _ _))
      (polyBounded_depth K (Nat.le_max_left 2 k)) sharpCountingExponent_nonneg hg
      (fun n ψ hw hsub hlen => by
        refine hcorrect n ψ (fun cl hmem => (hw cl hmem).trans (Nat.le_max_right 2 k)) hsub ?_
        by_cases hlt : n < 2 ^ (Dcap + 1)
        · exact Or.inl hlt
        · have hn0 : 2 ^ (Dcap + 1) ≤ n := not_lt.mp hlt
          have hclog : Dcap + 1 ≤ Nat.clog 2 n :=
            (Nat.clog_pow 2 (Dcap + 1) one_lt_two).symm.trans_le (Nat.clog_mono_right _ hn0)
          have hocc := occBound_add_one_le_clog_pow K (Nat.le_max_left 2 k) A
            (countingThresholdBase K) hA (fun _ _ => two_le_countingThresholdBase K _) hclog
          have hn1 : 1 ≤ n := Nat.one_le_two_pow.trans hn0
          exact Or.inr (by nlinarith))
      hcap (PolyBounded.of_forall_le ag bg hspace)
      (2 ^ Cg) eg Cg 19 (2 ^ 22) (fun y _ => leafExponent_shift htime y)
      (fun x hv => by simpa [rounds] using rounds_add_one_le_sharp (k := k) (x := x) hv)
  let E := 10 * k + 14
  refine ⟨count, T, S, Aj + 1, c + 2 * E * e, a * 2 ^ (E * b), E * b, hcomp, hcorr,
    fun x hn hv => arbitraryDensityTime_le hTenc hn hv, fun x hv => ?_⟩
  set B := x.1 + x.2.length + 1
  have hsize := (enc_declared_le hv).trans
    (Nat.pow_le_pow_left (by omega : x.1 + x.2.length + 2 ≤ 2 * B) E)
  calc S x ≤ a * (((encProd encUnary encCNF) x).length + 1) ^ b := hSenc x
    _ ≤ a * ((2 * B) ^ E) ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
    _ = a * 2 ^ (E * b) * B ^ (E * b) := by rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_assoc]

/-- Concrete counts: `2 ^ 20` models of the empty formula, none of an empty clause, and zero on an
input the declared guard rejects. The `ComputableInOWithOutput` conjunct is the machine, not only
the
values. -/
private example :
    ∃ count T S, ComputableInOWithOutput count (encProd encUnary encCNF) encNat T S ∧
      count (20, []) = 2 ^ 20 ∧ count (20, [[]]) = 0 ∧
        count (20, [[(20, true)]]) = 0 := by
  obtain ⟨count, T, S, _, _, _, _, hcomp, hcount, _, _⟩ :=
    exists_arbitraryDensityCounter 2
  refine ⟨count, T, S, hcomp, ?_, ?_, ?_⟩
  · have hv : validDeclaredInput 2 20 ([] : CNF ℕ) = true := by decide
    rw [hcount (20, [])]
    simp [hv, modelCountOn_nil, Finset.card_range]
  · have hv : validDeclaredInput 2 20 ([[]] : CNF ℕ) = true := by decide
    rw [hcount (20, [[]])]
    simp [hv, modelCountOn_eq_zero_of_nil_mem (by simp : [] ∈ ([[]] : CNF ℕ))]
  · have hv : validDeclaredInput 2 20 ([[(20, true)]] : CNF ℕ) = false := by decide
    rw [hcount (20, [[(20, true)]])]
    simp [hv]

end Cslib.Complexity.ArbitraryDensityCounter
