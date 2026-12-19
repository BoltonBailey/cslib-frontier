/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.CAPPEquivalence.Defs
public import CslibFrontier.Computability.Complexity.Classes.EXP

import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.AmplifiedMACircuit
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Problems.NEXPBoundedAcceptance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Advice diagonalization and bucketed two-query `CAPP` sufficiency engine

Constructs the almost-everywhere `EXP` advice-diagonalizing predicate, bundles the amplified-`MA`
circuit family and bucket bounds under `NEXP ⊆ P/poly` (`MABucketSetup`), and proves the
basis-parametric two-query sufficiency engine (`MABucketSetup.false_of_rawCertPair`) shared across
`P/poly`, `NCᵏ`, and `TC⁰`.
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

open Filter Finset
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.AlgorithmsToLowerBounds

/-! ### Advice diagonalization in `EXP` -/

private def adviceDiagonal (a₀ : ℕ) (x : List Bool) : Bool :=
  Diagonal.verdict (Universal.universal
    (Universal.decodeDesc (undelimit x),
      (encProd encBits encBits (undelimit (dropDelimited x), x)).map Universal.eBit,
      2 ^ (x.length + 1) ^ (a₀ + 2)))

private theorem setOf_adviceDiagonal_mem_EXP (a₀ : ℕ) :
    {x : List Bool | adviceDiagonal a₀ x = true} ∈ EXP encBits := by
  have _ := Universal.computableInPolyTime_map_eBit
  have _ : ComputableInPolyTime Diagonal.verdict Universal.eOut encBool :=
    Diagonal.computableInO_verdict.computableInPolyTime
      (PolyBounded.of_forall_le 1 2 fun _ => by simp)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
  have _ := ComputableInPolyTime.encoding_comp
    (show ComputableInPolyTime (fun p : List Bool × ℕ => (undelimit (dropDelimited p.1), p.1))
      (encProd encBits encUnary) (encProd encBits encBits) by polytime)
  have _ : ComputableInPolyTime
      (fun p : List Bool × ℕ => (Universal.decodeDesc (undelimit p.1),
        (encProd encBits encBits (undelimit (dropDelimited p.1), p.1)).map Universal.eBit, p.2))
      (encProd encBits encUnary) Universal.eInUnary := by
    polytime [Universal.eInUnary]
  exact setOf_mem_EXP_of_computableInPolyTime_pad
    (show ComputableInPolyTime
      (fun p : List Bool × ℕ => Diagonal.verdict (Universal.universal
        (Universal.decodeDesc (undelimit p.1),
          (encProd encBits encBits (undelimit (dropDelimited p.1), p.1)).map Universal.eBit, p.2)))
      (encProd encBits encUnary) encBool by polytime)
    (show ComputableInPolyTime (fun x : List Bool => (x.length + 1) ^ (a₀ + 2))
      encBits encUnary by polytime)

private theorem adviceDiagonal_delimit_eq {a₀ k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) (adv pad x : List Bool) (b : Bool)
    (hx : x = (delimit (Universal.eDesc (Universal.desc eS Universal.eBit tm)) ++ delimit adv) ++
      pad)
    (hrun : (tm.runFrom (tm.initCfg (encProd encBits encBits (adv, x)))
        (2 ^ (x.length + 1) ^ (a₀ + 2))).Halted ∧
      (tm.runFrom (tm.initCfg (encProd encBits encBits (adv, x)))
        (2 ^ (x.length + 1) ^ (a₀ + 2))).output = encBool b) :
    adviceDiagonal a₀ x = !b := by
  subst hx
  unfold adviceDiagonal
  rw [List.append_assoc, undelimit_delimit_append, dropDelimited_delimit_append,
    undelimit_delimit_append, ← List.append_assoc, Universal.decodeDesc_eDesc,
    Universal.universal_desc, hrun.2]
  have hh : (tm.runFrom _ _).Halted := hrun.1
  simp only [Cfg.Halted] at hh ⊢
  rw [hh]
  cases b <;> simp [Diagonal.verdict, encBool_apply, Universal.eBit.injective.eq_iff]

private theorem eventually_diag_time_bound (c_g C_g d_g L_lin a₀ : ℕ) :
    ∀ᶠ n in atTop, c_g * (C_g * (3 * n + 2) ^ d_g + 2 ^ (L_lin * (n + 1)) ^ a₀ + 1) ≤
      2 ^ (n + 1) ^ (a₀ + 2) := by
  filter_upwards [eventually_ge_atTop (L_lin ^ a₀ + c_g + 4),
      PolynomiallyBounded.eventually_lt_two_pow
        (f := fun n => c_g * (C_g * (3 * n + 2) ^ d_g) + 2 * c_g + 1) (by fun_prop)]
    with n hn_ge hp
  have hLpow : (L_lin * (n + 1)) ^ a₀ + (n + 1) + 2 ≤ (n + 1) ^ (a₀ + 2) := by
    rw [mul_pow, show (n + 1) ^ (a₀ + 2) = ((n + 1) * (n + 1)) * (n + 1) ^ a₀ by ring]
    nlinarith only [Nat.mul_le_mul_right ((n + 1) ^ a₀)
      (by nlinarith only [hn_ge] : L_lin ^ a₀ + (n + 3) ≤ (n + 1) * (n + 1)),
      Nat.one_le_pow a₀ (n + 1) (Nat.succ_pos n)]
  have hpow := Nat.pow_le_pow_right Nat.two_pos hLpow
  rw [pow_add, pow_add, show 2 ^ 2 = 4 by decide] at hpow
  nlinarith only [hp, hpow,
    Nat.mul_le_mul_left (2 ^ (L_lin * (n + 1)) ^ a₀)
      ((by omega : c_g + 2 ≤ n + 1).trans Nat.lt_two_pow_self.le),
    Nat.mul_le_mul_right (2 ^ (n + 1)) (Nat.one_le_two_pow (n := (L_lin * (n + 1)) ^ a₀)),
    Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right n 1),
    Nat.one_le_two_pow (n := (L_lin * (n + 1)) ^ a₀)]

private theorem false_of_io_nondet_advice_decider_adviceDiagonal {a₀ : ℕ}
    (hNBA : NEXPBoundedAcceptance ∈ DTIME encNEXPBoundedAcceptanceInstance fun L => 2 ^ L ^ a₀)
    {check : (List Bool × List Bool) × List Bool → Bool}
    {T_chk S_chk : (List Bool × List Bool) × List Bool → ℕ}
    (hchkO :
      ComputableInOWithOutput check (encProd (encProd encBits encBits) encBits) encBool T_chk S_chk)
    (β : ℕ → List Bool) (hβ : ∀ᶠ n in atTop, (β n).length ≤ n / 4) (C_step : ℕ)
    (hfreq : ∃ᶠ n in atTop, ∀ x : List Bool, x.length = n →
      (adviceDiagonal a₀ x = true →
        ∃ cert : List Bool, cert.length ≤ 2 ^ (n + C_step) ∧
          T_chk ((β n, x), cert) ≤ 2 ^ (n + C_step) ∧ check ((β n, x), cert) = true) ∧
      (∀ cert : List Bool, check ((β n, x), cert) = true → adviceDiagonal a₀ x = true)) :
    False := by
  obtain ⟨c_chk, ⟨_, State_c, _, tm_c, htm_c⟩, _⟩ := hchkO
  have := Fintype.ofFinite State_c
  let eSc : State_c ↪ ℕ := (Fintype.equivFin State_c).toEmbedding.trans Fin.valEmbedding
  let d_c : Universal.Desc := Universal.desc eSc Universal.eBit tm_c
  let C_tm : ℕ := C_step + (c_chk + 2).size + 2
  let mkInstG (p : List Bool × List Bool) : NEXPBoundedAcceptanceInstance :=
    ⟨d_c, encProd encBits encBits (p.1.take p.2.length, p.2), 2 ^ (p.2.length + C_tm)⟩
  have hmkG_pt : ComputableInPolyTime mkInstG (encProd encBits encBits)
      encNEXPBoundedAcceptanceInstance := by
    have _ := ComputableInPolyTime.encoding_comp
      (show ComputableInPolyTime (fun p : List Bool × List Bool => (p.1.take p.2.length, p.2))
        (encProd encBits encBits) (encProd encBits encBits) by polytime)
    have _ := ComputableInPolyTime.binary_two_pow.comp
      (show ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length + C_tm)
        (encProd encBits encBits) encUnary by polytime)
    polytime [mkInstG]
  obtain ⟨T_g, _, hTg_pb, _, hmkGO⟩ := hmkG_pt.exists_computableInO
  obtain ⟨c_g, ⟨_, State_g, _, tm_g, htm_g⟩, _⟩ :=
    (computableInO_indicator_of_mem_DTIME hNBA).comp hmkGO
  obtain ⟨C_g, d_g, hCg⟩ := hTg_pb.exists_le
  let L_lin : ℕ := 2 * (Universal.eDesc d_c).length + 2 * C_tm + 16
  have hlen_instG (p : List Bool × List Bool) :
      (encNEXPBoundedAcceptanceInstance (mkInstG p)).length ≤ L_lin * (p.2.length + 1) := by
    have hsz : (encNat (2 ^ (p.2.length + C_tm))).length ≤ p.2.length + C_tm + 1 :=
      length_encNat_eq_size _ ▸ Nat.size_le.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
    simp only [encNEXPBoundedAcceptanceInstance_apply, encNEXPBoundedAcceptanceInstanceFields,
      length_encProd, encBits_apply, mkInstG]
    dsimp only [L_lin]
    nlinarith only [List.length_take_le p.2.length p.1, hsz]
  have := Fintype.ofFinite State_g
  let eSg : State_g ↪ ℕ := (Fintype.equivFin State_g).toEmbedding.trans Fin.valEmbedding
  let code : List Bool := Universal.eDesc (Universal.desc eSg Universal.eBit tm_g)
  obtain ⟨n, hn_spec, hβn, hn_len, ht_le⟩ := (hfreq.and_eventually
    (hβ.and ((eventually_ge_atTop (4 * code.length + 8)).and
      (eventually_diag_time_bound c_g C_g d_g L_lin a₀)))).exists
  let pref : List Bool := delimit code ++ delimit (β n)
  have hpref_len : pref.length ≤ n := by enc_len [pref]
  let x : List Bool := pref ++ List.replicate (n - pref.length) false
  have hx_len : x.length = n := by enc_len [x]
  have hmkG_eq : mkInstG (β n, x) = ⟨d_c, encProd encBits encBits (β n, x), 2 ^ (n + C_tm)⟩ := by
    simp only [mkInstG, hx_len, List.take_of_length_le (by omega : (β n).length ≤ n)]
  have hiff : mkInstG (β n, x) ∈ NEXPBoundedAcceptance ↔ adviceDiagonal a₀ x = true := by
    rw [hmkG_eq, NEXPBoundedAcceptance.mem_iff]
    refine ⟨fun ⟨cert, _, hacc⟩ => ?_, fun hdiag_true => ?_⟩
    · obtain ⟨hhalt_c, hout_c⟩ := (NEXPBoundedAcceptanceInstance.accepts_desc_iff eSc tm_c
        (encProd encBits encBits (β n, x)) (2 ^ (n + C_tm)) cert).1 hacc
      let T_run := c_chk * (T_chk ((β n, x), cert) + 1)
      have hrun_eq := tm_c.runFrom_eq_of_halt _ (Nat.le_max_left (2 ^ (n + C_tm)) T_run) hhalt_c
      obtain ⟨-, hout_c'⟩ := (htm_c ((β n, x), cert)).runFrom_of_le
        (Nat.le_max_right (2 ^ (n + C_tm)) T_run)
      exact (hn_spec x hx_len).2 cert (List.cons.inj (hout_c.symm.trans
        ((congrArg Cfg.output hrun_eq).symm.trans (hout_c'.trans (by rw [encBool_apply]))))).1.symm
    · obtain ⟨cert, hcert_len, hTchk, hchk_true⟩ := (hn_spec x hx_len).1 hdiag_true
      have hstep_ge : c_chk * (T_chk ((β n, x), cert) + 1) ≤ 2 ^ (n + C_tm) := by
        rw [show n + C_tm = n + C_step + (c_chk + 2).size + 2 from by omega,
          pow_add, pow_add, show 2 ^ 2 = 4 by decide]
        nlinarith only [hTchk, (Nat.lt_size_self (c_chk + 2)).le,
          Nat.one_le_two_pow (n := n + C_step)]
      have hcomp_c := (htm_c ((β n, x), cert)).runFrom_of_le hstep_ge
      rw [encBool_apply, hchk_true] at hcomp_c
      exact ⟨cert, hcert_len.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)),
        (NEXPBoundedAcceptanceInstance.accepts_desc_iff eSc tm_c
          (encProd encBits encBits (β n, x)) (2 ^ (n + C_tm)) cert).2 hcomp_c⟩
  have ht_g_le : c_g * (T_g (β n, x) +
      2 ^ (encNEXPBoundedAcceptanceInstance (mkInstG (β n, x))).length ^ a₀ + 1) ≤
      2 ^ (x.length + 1) ^ (a₀ + 2) :=
    hx_len.symm ▸ (Nat.mul_le_mul_left c_g (Nat.add_le_add_right (Nat.add_le_add
      ((hCg (β n, x)).trans (Nat.mul_le_mul_left C_g
        (Nat.pow_le_pow_left (by enc_len [hx_len]) d_g)))
      (Nat.pow_le_pow_right Nat.two_pos
        (Nat.pow_le_pow_left (by simpa only [hx_len] using hlen_instG (β n, x)) a₀))) 1)).trans
      ht_le
  have hg_iff : indicator NEXPBoundedAcceptance (mkInstG (β n, x)) = true ↔
      adviceDiagonal a₀ x = true := indicator_eq_true_iff.trans hiff
  rw [adviceDiagonal_delimit_eq (a₀ := a₀) eSg tm_g (β n) (List.replicate (n - pref.length) false)
    x _ rfl ((htm_g (β n, x)).runFrom_of_le ht_g_le)] at hg_iff
  cases indicator NEXPBoundedAcceptance (mkInstG (β n, x)) <;> simp at hg_iff

/-! ### Bundled amplified-`MA` bucket setup -/

/-- Bundled amplified-`MA` circuit family, bucket bounds, and advice-diagonalization engine
constructed by `exists_ma_bucket_setup_of_NEXP_subset_PPoly` under `NEXP ⊆ P/poly`. -/
structure MABucketSetup where
  /-- Target advice-diagonalizing Boolean predicate in `EXP`. -/
  diag : List Bool → Bool
  /-- Leading constant of the bucket polynomial `bucketConst * (n + 1) ^ bucketDeg`. -/
  bucketConst : ℕ
  /-- Degree of the bucket polynomial `bucketConst * (n + 1) ^ bucketDeg`. -/
  bucketDeg : ℕ
  /-- Leading constant bounding the `MA` circuit size `sizeConst * (n + 1) ^ sizeDeg`. -/
  sizeConst : ℕ
  /-- Degree bounding the `MA` circuit size `sizeConst * (n + 1) ^ sizeDeg`. -/
  sizeDeg : ℕ
  /-- `MA` witness length polynomial. -/
  witnessPoly : Polynomial ℕ
  /-- `MA` randomness length polynomial. -/
  randPoly : Polynomial ℕ
  /-- Uniform `(7/8, 1/8)`-amplified De Morgan `MA` circuit family for `diag`. -/
  maCircuit : ∀ u : List Bool,
    Circuit Boolean.signature (randPoly.eval (undelimit u).length + (undelimit u).length + 1) 1
  /-- Positivity of `bucketConst`. -/
  hBucketConstPos : 1 ≤ bucketConst
  /-- Positivity of `bucketDeg`. -/
  hBucketDegPos : 1 ≤ bucketDeg
  /-- Impossibility of an i.o. `2 ^ (n + C)`-time nondeterministic decider for `diag` with
  `≤ n / 4` bits of advice. -/
  hNoDec : ∀ {check : (List Bool × List Bool) × List Bool → Bool}
    {T_chk S_chk : (List Bool × List Bool) × List Bool → ℕ},
    ComputableInOWithOutput check (encProd (encProd encBits encBits) encBits) encBool T_chk S_chk →
    ∀ (β : ℕ → List Bool), (∀ᶠ n in atTop, (β n).length ≤ n / 4) → ∀ C_step : ℕ,
    (∃ᶠ n in atTop, ∀ x : List Bool, x.length = n →
      (diag x = true → ∃ cert : List Bool, cert.length ≤ 2 ^ (n + C_step) ∧
        T_chk ((β n, x), cert) ≤ 2 ^ (n + C_step) ∧ check ((β n, x), cert) = true) ∧
      (∀ cert : List Bool, check ((β n, x), cert) = true → diag x = true)) →
    False
  /-- Polynomial-time computability of `maCircuit` circuit codes. -/
  hCircuitCode : ComputableInPolyTime (fun u => (maCircuit u).code) encBits Boolean.encCode
  /-- Bucket-polynomial upper bound on the `MA` randomness arity. -/
  hArityBound : ∀ n, randPoly.eval n + n + 1 ≤ bucketConst * (n + 1) ^ bucketDeg
  /-- Uniform polynomial gate-count bound for `maCircuit (delimit x ++ y)`. -/
  hCircuitSize : ∀ {n : ℕ} {x y : List Bool}, x.length = n → y.length = witnessPoly.eval n →
    (maCircuit (delimit x ++ y)).size ≤ sizeConst * (n + 1) ^ sizeDeg
  /-- `(7/8, 1/8)` completeness/soundness gap of `maCircuit` for `diag`. -/
  hGap : ∀ x : List Bool,
    let Q := witnessPoly.eval x.length
    let P := randPoly.eval x.length + x.length + 1
    (diag x = true → ∃ y : List Bool, y.length = Q ∧
      (7 : ℚ) / 8 ≤
        ((maCircuit (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P) ∧
    (diag x ≠ true → ∀ y : List Bool, y.length = Q →
      ((maCircuit (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P ≤
        (1 : ℚ) / 8)

namespace MABucketSetup

/-- Input arity of `S.maCircuit u`. -/
abbrev maArity (S : MABucketSetup) (u : List Bool) : ℕ :=
  S.randPoly.eval (undelimit u).length + (undelimit u).length + 1

/-- Bucket lower bound `S.bucketConst * (n + 1) ^ S.bucketDeg` at input length `n`. -/
abbrev arityBound (S : MABucketSetup) (n : ℕ) : ℕ :=
  S.bucketConst * (n + 1) ^ S.bucketDeg

/-- Uniform polynomial gate-count bound `S.sizeConst * (n + 1) ^ S.sizeDeg` on
`S.maCircuit (delimit x ++ y)`. -/
abbrev sizeBound (S : MABucketSetup) (n : ℕ) : ℕ :=
  S.sizeConst * (n + 1) ^ S.sizeDeg

@[simp]
theorem maArity_delimit (S : MABucketSetup) (x y : List Bool) :
    S.maArity (delimit x ++ y) = S.randPoly.eval x.length + x.length + 1 := by
  simp only [maArity, undelimit_delimit_append]

/-- The `MA` circuit arity on `delimit x ++ y` is bounded by `S.arityBound x.length`. -/
theorem maArity_delimit_le (S : MABucketSetup) (x y : List Bool) :
    S.maArity (delimit x ++ y) ≤ S.arityBound x.length := by
  rw [maArity_delimit]
  exact S.hArityBound x.length

end MABucketSetup

/-- Under `NEXP encBits ⊆ PPolyOn encBits`, construct an `MABucketSetup`. -/
theorem exists_ma_bucket_setup_of_NEXP_subset_PPoly
    (hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits) : Nonempty MABucketSetup := by
  have hNBA_EXP : NEXPBoundedAcceptance ∈ EXP encNEXPBoundedAcceptanceInstance := by
    rw [← NEXP_eq_EXP_of_NEXP_subset_PPoly
      (fun L hL => mem_PPolyOn_encBits_iff.mp (hNEXP_PPoly hL)) encNEXPBoundedAcceptanceInstance]
    exact NEXPBoundedAcceptance.mem_NEXP
  obtain ⟨a₀, hNBA⟩ := mem_EXP_iff.1 hNBA_EXP
  obtain ⟨q_ma, p_ma, C_ma, C_v, hC_code, hC_sz, hC_gap⟩ :=
    exists_amplified_MA_circuit_of_mem_NEXP hNEXP_PPoly
      (EXP_subset_NEXP (setOf_adviceDiagonal_mem_EXP a₀))
  obtain ⟨C_p0, d_p0, hCp0⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded fun n => p_ma.eval n + n + 1)
  obtain ⟨C_s, d_s, hCs⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded fun n => C_v * (2 * n + 1 + q_ma.eval n + 1) ^ C_v + C_v)
  refine ⟨⟨adviceDiagonal a₀, max C_p0 1, max d_p0 1, C_s, d_s, q_ma, p_ma, C_ma,
    le_max_right _ _, le_max_right _ _,
    fun hO β hβ C_step hfreq => false_of_io_nondet_advice_decider_adviceDiagonal hNBA hO β hβ
      C_step hfreq,
    hC_code, fun n => (hCp0 n).trans (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))),
    fun {n x y} hx hy => (hC_sz (delimit x ++ y)).trans ((?_ : _ ≤ _).trans (hCs n)),
    fun x => by simpa only [Set.mem_ofPred_eq] using hC_gap x⟩⟩
  have hlen : (delimit x ++ y).length ≤ 2 * n + 1 + q_ma.eval n := by enc_len [hx, hy]
  gcongr

/-! ### Padding, bucketing, and two-query `CAPP` verifier -/

private def padCircuit {σ : Signature} {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) :
    Circuit σ m 1 :=
  c.comp (Circuit.wiring σ (Fin.castLE hqm))

@[local grind =]
private theorem size_padCircuit {σ : Signature} {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) :
    (padCircuit c hqm).size = c.size := by
  simp only [padCircuit, Circuit.size_comp, Circuit.size_wiring, zero_add]

private theorem depth_padCircuit_le {σ : Signature} {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) :
    (padCircuit c hqm).depth ≤ c.depth := by
  circuit_bound [padCircuit]

local grind_pattern depth_padCircuit_le => (padCircuit c hqm).depth

private theorem fanInAtMost_padCircuit {σ : Signature} {q m K : ℕ} (c : Circuit σ q 1)
    (hqm : q ≤ m) (hfan : c.FanInAtMost K) : (padCircuit c hqm).FanInAtMost K :=
  hfan.comp (Circuit.fanInAtMost_wiring _ _)

private theorem satCount_padCircuit_div {σ : Signature} (I : Interpretation σ Bool) {q m : ℕ}
    (c : Circuit σ q 1) (hqm : q ≤ m) :
    ((padCircuit c hqm).satCount I : ℚ) / (2 : ℚ) ^ m =
      (c.satCount I : ℚ) / (2 : ℚ) ^ q := by
  let e : BitString m ≃ BitString q × BitString (m - q) :=
    (Equiv.piCongrLeft' (fun _ => Bool) (finCongr (Nat.add_sub_of_le hqm).symm)).trans
      (Fin.appendEquiv q (m - q)).symm
  have hcard : (padCircuit c hqm).satCount I = c.satCount I * 2 ^ (m - q) := by
    unfold Circuit.satCount
    have hbij : #{r : BitString m | (padCircuit c hqm).eval I r 0 = true} =
        #((Finset.univ.filter fun r₀ : BitString q => c.eval I r₀ 0 = true) ×ˢ
          (Finset.univ : Finset (BitString (m - q)))) :=
      Finset.card_equiv e fun r => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
          padCircuit, Circuit.eval_comp, Circuit.eval_wiring]
        rfl
    rw [hbij, Finset.card_product, Finset.card_univ, BitString.card]
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℚ) ^ m = (2 : ℚ) ^ q * (2 : ℚ) ^ (m - q) by rw [← pow_add, Nat.add_sub_of_le hqm],
    mul_div_mul_right _ _ (by positivity : (2 : ℚ) ^ (m - q) ≠ 0)]

private theorem satCount_padCircuit_eq_zero {σ : Signature} (I : Interpretation σ Bool)
    {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) (h0 : c.satCount I = 0) :
    (padCircuit c hqm).satCount I = 0 := by
  have hsc := satCount_padCircuit_div I c hqm
  rw [h0, Nat.cast_zero, zero_div] at hsc
  exact_mod_cast (div_eq_zero_iff.1 hsc).resolve_right (by positivity : (2 : ℚ) ^ m ≠ 0)

private theorem frequently_bucket_of_frequently {C_p d_p : ℕ} (hCp : 1 ≤ C_p) (hdp : 1 ≤ d_p)
    {P : ℕ → Prop} (hP : ∃ᶠ m : ℕ in atTop, P m) :
    ∃ᶠ n : ℕ in atTop, ∃ m : ℕ, C_p * (n + 1) ^ d_p ≤ m ∧ m < C_p * (n + 2) ^ d_p ∧ P m := by
  rw [frequently_atTop] at hP ⊢
  intro N₀
  obtain ⟨m, hm_ge, hmP⟩ := hP (max (C_p * 2 ^ d_p) (C_p * (N₀ + 2) ^ d_p))
  let k := Nat.nthRoot d_p (m / C_p)
  have h2_le : 2 ≤ k := (Nat.le_nthRoot_iff (by omega)).2
    ((Nat.le_div_iff_mul_le (by omega)).2 (mul_comm C_p (2 ^ d_p) ▸ (le_max_left _ _).trans hm_ge))
  have hlo : C_p * k ^ d_p ≤ m :=
    (Nat.mul_le_mul_left C_p (Nat.pow_nthRoot_le (Or.inl (by omega)))).trans (Nat.mul_div_le m C_p)
  have hhi : m < C_p * (k + 1) ^ d_p := by
    nlinarith only [Nat.lt_pow_nthRoot_add_one (by omega : d_p ≠ 0) (m / C_p),
      Nat.div_add_mod m C_p, Nat.mod_lt m (by omega : 0 < C_p), hCp]
  have hn_ge : N₀ ≤ k - 1 := by
    by_contra! hlt
    have := Nat.mul_le_mul_left C_p (Nat.pow_le_pow_left (by omega : k + 1 ≤ N₀ + 2) d_p)
    have := (le_max_right (C_p * 2 ^ d_p) _).trans hm_ge
    omega
  exact ⟨k - 1, hn_ge, m, by rwa [Nat.sub_add_cancel (by omega)],
    by rwa [show k - 1 + 2 = k + 1 by omega], hmP⟩

private theorem eventually_bucket_advice_and_root_le (C_p d_p K_div : ℕ)
    (hdp : 1 ≤ d_p) (hK : 1 ≤ K_div) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      C_p * (n + 1) ^ d_p ≤ m → m < C_p * (n + 2) ^ d_p →
      K_div * Nat.nthRoot (4 * d_p + 4) m ≤ n / 4 ∧
      2 * (encNat (m - C_p * (n + 1) ^ d_p)).length + 1 + Nat.nthRoot (4 * d_p + 4) m ≤ n / 4 := by
  let r := 4 * d_p + 4
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      2 * (C_p.size + d_p * (Nat.log 2 (n + 2) + 1)) + 1 ≤ n / 8 := by
    filter_upwards [Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 1 2 1
        (K := (16 * (C_p.size + d_p + 4) : ℝ)) (by positivity) (by norm_num : (0 : ℝ) < 1),
      eventually_ge_atTop 16] with n hn _
    simp only [Real.rpow_one, pow_one] at hn
    have hnat : 16 * (C_p.size + d_p + 4) * (Nat.log 2 (n + 1) + 2) ≤ n := by exact_mod_cast hn
    nlinarith only [hnat, Nat.log_add_one_le 2 (n + 1), Nat.succ_pos (Nat.log 2 (n + 2)),
      Nat.div_add_mod n 8, Nat.mod_lt n (by decide : 0 < 8)]
  filter_upwards [hlog_ev, eventually_ge_atTop (max 2 ((8 * K_div) ^ r * C_p * 2 ^ d_p))]
    with n hlog hbig m hm_lo hm_hi
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hbig
  set a := Nat.nthRoot r m
  have hpow : (8 * K_div * a) ^ r ≤ n ^ r :=
    calc (8 * K_div * a) ^ r = (8 * K_div) ^ r * a ^ r := mul_pow _ _ _
      _ ≤ (8 * K_div) ^ r * (C_p * (2 * n) ^ d_p) :=
          Nat.mul_le_mul_left _ ((Nat.pow_nthRoot_le (Or.inl (by omega))).trans
            (hm_hi.le.trans (Nat.mul_le_mul_left C_p (Nat.pow_le_pow_left (by omega) d_p))))
      _ = ((8 * K_div) ^ r * C_p * 2 ^ d_p) * n ^ d_p := by
          rw [mul_pow]
          ring
      _ ≤ n * n ^ d_p := Nat.mul_le_mul_right _ ((le_max_right _ _).trans hbig)
      _ ≤ n ^ r := (pow_succ' n d_p).symm ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have h8Ka : 8 * (K_div * a) ≤ n :=
    mul_assoc 8 K_div a ▸ (Nat.pow_le_pow_iff_left (by omega : r ≠ 0)).1 hpow
  have ha8 : a ≤ n / 8 := (Nat.le_mul_of_pos_left a hK).trans (by omega)
  have hδ_len : (encNat (m - C_p * (n + 1) ^ d_p)).length ≤
      C_p.size + d_p * (Nat.log 2 (n + 2) + 1) := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.2 ((by omega : m - C_p * (n + 1) ^ d_p < C_p * (n + 2) ^ d_p).trans_le
      (Nat.mul_pow_succ_le_two_pow C_p d_p (n + 1)))
  exact ⟨by omega, by omega⟩

private def bucketParseM (C_p d_p : ℕ) (p : List Bool × List Bool) : ℕ :=
  C_p * (p.2.length + 1) ^ d_p +
    min (Decoder.nat.decode (undelimit p.1)) (C_p * (p.2.length + 2) ^ d_p)

private theorem computableInPolyTime_bucketParseM (C_p d_p : ℕ) :
    ComputableInPolyTime (bucketParseM C_p d_p) (encProd encBits encBits) encUnary := by
  have _ := Decoder.nat.computableInPolyTime
  have _ : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        min (C_p * (p.2.length + 2) ^ d_p) (Decoder.nat.decode (undelimit p.1)))
      (encProd encBits encBits) encUnary :=
    ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)
  exact (show ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        C_p * (p.2.length + 1) ^ d_p +
          min (C_p * (p.2.length + 2) ^ d_p) (Decoder.nat.decode (undelimit p.1)))
      (encProd encBits encBits) encUnary by polytime).of_enc_eq fun p =>
    congrArg encUnary (by simp only [bucketParseM, Nat.min_comm])

private theorem bucketParseM_eq {C_p d_p n m : ℕ} {adv x : List Bool}
    (hx : x.length = n) (hm_lo : C_p * (n + 1) ^ d_p ≤ m) (hm_hi : m < C_p * (n + 2) ^ d_p)
    (hadv : undelimit adv = encNat (m - C_p * (n + 1) ^ d_p)) :
    bucketParseM C_p d_p (adv, x) = m := by
  simp only [bucketParseM, hx, hadv, Decoder.nat.decode_enc]
  rw [Nat.min_eq_left (by omega)]
  omega

private def maBucketPad {σ : Signature} (S : MABucketSetup)
    (raw : ∀ (x y : List Bool), List Bool → Circuit σ (S.maArity (delimit x ++ y)) 1)
    (fallback : ∀ k, Circuit σ k 1) :
    (List Bool × List Bool) × List Bool → Σ m, Circuit σ m 1
  | ((adv, x), yG) =>
    let m := bucketParseM S.bucketConst S.bucketDeg (adv, x)
    if hle : S.maArity (delimit x ++ undelimit yG) ≤ m then
      ⟨m, padCircuit (raw x (undelimit yG) (dropDelimited yG)) hle⟩
    else ⟨m, fallback m⟩

private theorem maBucketPad_eq_sigma {σ : Signature} {S : MABucketSetup}
    {raw : ∀ (x y : List Bool), List Bool → Circuit σ (S.maArity (delimit x ++ y)) 1}
    {fallback : ∀ k, Circuit σ k 1} {m : ℕ} {adv x yG y g : List Bool}
    (hparse : bucketParseM S.bucketConst S.bucketDeg (adv, x) = m)
    (hy : undelimit yG = y) (hg : dropDelimited yG = g)
    (hle : S.maArity (delimit x ++ y) ≤ m) :
    maBucketPad S raw fallback ((adv, x), yG) = ⟨m, padCircuit (raw x y g) hle⟩ := by
  unfold maBucketPad
  dsimp only
  cases hparse
  cases hy
  cases hg
  exact dite_eq_left hle

private theorem computableInPolyTime_maBucketPad {σ : Signature} {encOp : σ.Op ↪ List Bool}
    (S : MABucketSetup)
    (raw : ∀ (x y : List Bool), List Bool → Circuit σ (S.maArity (delimit x ++ y)) 1)
    (op₀ : σ.Op) (fallback : ∀ k, Circuit σ k 1)
    (hfb : ∀ k, (fallback k).code = ([(op₀, ([] : List ℕ))], [k]))
    (hRaw : ComputableInPolyTime
      (fun ((x, y), g) =>
        (⟨S.maArity (delimit x ++ y), raw x y g⟩ : Σ n, Circuit σ n 1))
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1)) :
    ComputableInPolyTime (maBucketPad S raw fallback)
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1) := by
  let encQ := encProd (encProd encBits encBits) encBits
  let encC := Circuit.encCode encOp
  let pm := bucketParseM S.bucketConst S.bucketDeg
  have hrawQ := (Circuit.computableInPolyTime_arity_code (σ := σ) encOp 1).comp (hRaw.comp
    (show ComputableInPolyTime (fun ((_, x), yG) => ((x, undelimit yG), dropDelimited yG))
      encQ encQ by polytime))
  have _ := (computableInPolyTime_bucketParseM S.bucketConst S.bucketDeg).comp
    (ComputableInPolyTime.fst (encProd encBits encBits) encBits)
  have _ : ComputableInPolyTime (fun ((_, x), yG) =>
      List.range (S.maArity (delimit x ++ undelimit yG))) encQ (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hrawQ.fst'
  have _ := Circuit.computableInPolyTime_compCode (encOp := encOp)
    (show ComputableInPolyTime (fun (p, _) => pm p) encQ encNat by polytime)
    hrawQ.snd' (show ComputableInPolyTime (fun ((_, x), yG) =>
      (([] : List (σ.Op × List ℕ)), List.range (S.maArity (delimit x ++ undelimit yG))))
      encQ encC by polytime)
  refine (show ComputableInPolyTime (fun ((adv, x), yG) =>
      (pm (adv, x),
        if decide (S.maArity (delimit x ++ undelimit yG) ≤ pm (adv, x))
        then Circuit.compCode (pm (adv, x))
          (raw x (undelimit yG) (dropDelimited yG)).code
          ([], List.range (S.maArity (delimit x ++ undelimit yG)))
        else ([(op₀, ([] : List ℕ))], [pm (adv, x)])))
      encQ (encProd encUnary encC) by polytime).of_enc_eq fun ((adv, x), yG) => ?_
  dsimp only [maBucketPad, pm]
  by_cases hle :
      S.maArity (delimit x ++ undelimit yG) ≤ bucketParseM S.bucketConst S.bucketDeg (adv, x)
  · have hw : (Circuit.wiring σ (Fin.castLE hle)).code =
        ([], List.range (S.maArity (delimit x ++ undelimit yG))) := by
      simpa using Circuit.code_wiring_eq_map (σ := σ) (f := Fin.castLE hle) (g := id) fun _ => rfl
    simp only [encC, hle, ↓reduceDIte, decide_true, ↓reduceIte, Circuit.encCircuit_apply,
      padCircuit, Circuit.code_comp, hw]
  · simp only [encC, hle, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte,
      Circuit.encCircuit_apply, hfb]

private def cmpTwo (p : Option ℚ × Option ℚ) : Bool :=
  p.1.isSome && decide (p.1.getD 1 ≤ (1 : ℚ) / 12) &&
    p.2.isSome && decide ((5 : ℚ) / 8 ≤ p.2.getD 0)

private theorem cmpTwo_eq_true_iff (o₁ o₂ : Option ℚ) :
    cmpTwo (o₁, o₂) = true ↔
      ∃ μ₁ μ₂ : ℚ, o₁ = some μ₁ ∧ o₂ = some μ₂ ∧ μ₁ ≤ 1 / 12 ∧ 5 / 8 ≤ μ₂ := by
  cases o₁ <;> cases o₂ <;> simp [cmpTwo]

private def checkPreTwoQuery (S : MABucketSetup) : (List Bool × List Bool) × List Bool → Bool
  | ((adv, x), cert) =>
    let r := 4 * S.bucketDeg + 4
    let m := bucketParseM S.bucketConst S.bucketDeg (adv, x)
    decide ((undelimit (undelimit cert)).length = S.witnessPoly.eval x.length) &&
      decide ((undelimit (dropDelimited cert)).length ≤ 2 ^ Nat.nthRoot r m) &&
      decide ((dropDelimited (dropDelimited cert)).length ≤ 2 ^ Nat.nthRoot r m)

@[local simp]
private theorem checkPreTwoQuery_eq_true_iff (S : MABucketSetup) (adv x cert : List Bool) :
    checkPreTwoQuery S ((adv, x), cert) = true ↔
      (undelimit (undelimit cert)).length = S.witnessPoly.eval x.length ∧
      (undelimit (dropDelimited cert)).length ≤
        2 ^ Nat.nthRoot (4 * S.bucketDeg + 4) (bucketParseM S.bucketConst S.bucketDeg (adv, x)) ∧
      (dropDelimited (dropDelimited cert)).length ≤
        2 ^ Nat.nthRoot (4 * S.bucketDeg + 4)
          (bucketParseM S.bucketConst S.bucketDeg (adv, x)) := by
  simp only [checkPreTwoQuery, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private def twoQueryCert (y G πB πO : List Bool) : List Bool :=
  delimit (delimit y ++ G) ++ (delimit πB ++ πO)

@[local simp]
private theorem undelimit_undelimit_twoQueryCert (y G πB πO : List Bool) :
    undelimit (undelimit (twoQueryCert y G πB πO)) = y := by
  simp only [twoQueryCert, undelimit_delimit_append]

@[local simp]
private theorem dropDelimited_undelimit_twoQueryCert (y G πB πO : List Bool) :
    dropDelimited (undelimit (twoQueryCert y G πB πO)) = G := by
  simp only [twoQueryCert, undelimit_delimit_append, dropDelimited_delimit_append]

@[local simp]
private theorem undelimit_dropDelimited_twoQueryCert (y G πB πO : List Bool) :
    undelimit (dropDelimited (twoQueryCert y G πB πO)) = πB := by
  simp only [twoQueryCert, dropDelimited_delimit_append, undelimit_delimit_append]

@[local simp]
private theorem dropDelimited_dropDelimited_twoQueryCert (y G πB πO : List Bool) :
    dropDelimited (dropDelimited (twoQueryCert y G πB πO)) = πO := by
  simp only [twoQueryCert, dropDelimited_delimit_append]

private def twoQueryInp {σ : Signature} (S : MABucketSetup)
    (f : (List Bool × List Bool) × List Bool → Σ m, Circuit σ m 1)
    (wit : List Bool → List Bool) : (List Bool × List Bool) × List Bool → NondetCAPPInput σ
  | ((adv, x), cert) =>
    ⟨bucketParseM S.bucketConst S.bucketDeg (adv, x), dropDelimited adv,
      f ((adv, x), undelimit cert), wit (dropDelimited cert)⟩

private theorem twoQueryInp_maBucketPad {σ : Signature} {S : MABucketSetup}
    {raw : ∀ (x y : List Bool), List Bool → Circuit σ (S.maArity (delimit x ++ y)) 1}
    {fallback : ∀ k, Circuit σ k 1} {wit : List Bool → List Bool}
    {m : ℕ} {adv x cert α y g w : List Bool}
    (hparse : bucketParseM S.bucketConst S.bucketDeg (adv, x) = m) (hadv : dropDelimited adv = α)
    (hy : undelimit (undelimit cert) = y) (hg : dropDelimited (undelimit cert) = g)
    (hw : wit (dropDelimited cert) = w) (hle : S.maArity (delimit x ++ y) ≤ m) :
    twoQueryInp S (maBucketPad S raw fallback) wit ((adv, x), cert) =
      ⟨m, α, ⟨m, padCircuit (raw x y g) hle⟩, w⟩ := by
  simp only [twoQueryInp, hparse, hadv, hw, maBucketPad_eq_sigma hparse hy hg hle]

private def twoQueryCheck {σ : Signature} (S : MABucketSetup) (V : NondetCAPPInput σ → Option ℚ)
    (mkBad mkOut : (List Bool × List Bool) × List Bool → Σ m, Circuit σ m 1)
    (q : (List Bool × List Bool) × List Bool) : Bool :=
  if checkPreTwoQuery S q then
    cmpTwo (V (twoQueryInp S mkBad undelimit q), V (twoQueryInp S mkOut dropDelimited q))
  else false

private theorem computableInO_twoQueryCheck {σ : Signature} {encOp : σ.Op ↪ List Bool}
    (S : MABucketSetup) {V : NondetCAPPInput σ → Option ℚ} {T_V S_V : NondetCAPPInput σ → ℕ}
    (hVO : ComputableInOWithOutput V (encNondetCAPPInput σ encOp) (encOption encRat) T_V S_V)
    {mkBad mkOut : (List Bool × List Bool) × List Bool → Σ m, Circuit σ m 1}
    (hmkBad_pt : ComputableInPolyTime mkBad
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1))
    (hmkOut_pt : ComputableInPolyTime mkOut
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1))
    (C₀ : ℕ) :
    ∃ (check : (List Bool × List Bool) × List Bool → Bool)
      (T_chk S_chk : (List Bool × List Bool) × List Bool → ℕ) (D BigC : ℕ),
      1 ≤ D ∧
      ComputableInOWithOutput check (encProd (encProd encBits encBits) encBits) encBool
        T_chk S_chk ∧
      (∀ q, check q = twoQueryCheck S V mkBad mkOut q) ∧
      ∀ (q : (List Bool × List Bool) × List Bool) (nr h2 : ℕ),
        checkPreTwoQuery S q = true →
        ((encProd (encProd encBits encBits) encBits q).length + 1) ^ D ≤ 2 ^ h2 →
        (2 ^ nr) ^ D ≤ 2 ^ h2 →
        T_V (twoQueryInp S mkBad undelimit q) ≤ C₀ * 2 ^ nr + C₀ →
        T_V (twoQueryInp S mkOut dropDelimited q) ≤ C₀ * 2 ^ nr + C₀ →
        T_chk q ≤ BigC * 2 ^ h2 := by
  open ComputableInPolyTime in
  have hmU := (computableInPolyTime_bucketParseM S.bucketConst S.bucketDeg).comp
    (fst (encProd encBits encBits) encBits)
  have hcheckPre_pt : ComputableInPolyTime (checkPreTwoQuery S)
      (encProd (encProd encBits encBits) encBits) encBool := by
    have h2r := binary_two_pow.comp (binary_to_unary_bounded
      (binary_nthRoot' (.const (4 * S.bucketDeg + 4)) (unary_to_binary.comp hmU)) hmU fun _ =>
      Nat.nthRoot_le_self (by omega) _)
    have hlen (f : List Bool → List Bool) (hf : ComputableInPolyTime f encBits encBits) :=
      (length encBool).comp (hf.comp (snd (encProd encBits encBits) encBits))
    exact (bool_and' (bool_and'
        (decide_eq' (hlen _ (undelimit.comp undelimit))
          (show ComputableInPolyTime (fun ((_, x), _) => S.witnessPoly.eval x.length) _ encUnary by
            polytime))
        (binary_le' (unary_to_binary.comp (hlen _ (undelimit.comp dropDelimited))) h2r))
      (binary_le' (unary_to_binary.comp (hlen _ (dropDelimited.comp dropDelimited))) h2r)
      ).of_enc_eq fun ((_, _), _) => rfl
  have hmkInp (f : (List Bool × List Bool) × List Bool → Σ m, Circuit σ m 1)
      (hf : ComputableInPolyTime f (encProd (encProd encBits encBits) encBits)
        (Circuit.encCircuit encOp 1))
      (wit : List Bool → List Bool) (hw : ComputableInPolyTime wit encBits encBits) :
      ComputableInPolyTime (twoQueryInp S f wit)
        (encProd (encProd encBits encBits) encBits) (encNondetCAPPInput σ encOp) :=
    (encNondetCAPPInput_mk_polyTime σ encOp hmU
      (dropDelimited.comp ((fst encBits encBits).comp (fst _ _)))
      (hf.comp ((fst _ _).prod (undelimit.comp (snd _ _))))
      (hw.comp (dropDelimited.comp (snd _ _)))).of_enc_eq fun ((_, _), _) => rfl
  have hmkPair_pt := (hmkInp mkBad hmkBad_pt undelimit undelimit).prod
    (hmkInp mkOut hmkOut_pt dropDelimited dropDelimited)
  obtain ⟨T_pre, _, hTpre_pb, _, hpreO⟩ := hcheckPre_pt.exists_computableInO
  obtain ⟨T_mk, _, hTmk_pb, _, hmkO⟩ := hmkPair_pt.exists_computableInO
  obtain ⟨T_cmp, _, hTcmp_pb, _, hcmpO⟩ :=
    (show ComputableInPolyTime cmpTwo (encProd (encOption encRat) (encOption encRat)) encBool by
      polytime [cmpTwo]).exists_computableInO
  obtain ⟨C_1, d_1, hC1⟩ := (by growth_poly [hmkPair_pt.polyBounded_length] :
    PolyBounded (fun q => (encProd (encProd encBits encBits) encBits q).length)
      (fun q => T_pre q + T_mk q + (encProd (encNondetCAPPInput σ encOp)
        (encNondetCAPPInput σ encOp)
        (twoQueryInp S mkBad undelimit q, twoQueryInp S mkOut dropDelimited q)).length)).exists_le
  obtain ⟨C_cmp, d_cmp, hCcmp⟩ := hTcmp_pb.exists_le
  obtain ⟨C_Vlen, hCVlen⟩ := hVO.length_le_time
  have hchkO := hpreO.ite (hcmpO.comp
    (((hVO.comp (ComputableInOWithOutput.fst _ _)).prod
      (hVO.comp (ComputableInOWithOutput.snd _ _))).comp hmkO))
    (ComputableInOWithOutput.const false)
  let D : ℕ := max d_1 d_cmp + 1
  let B_V : ℕ := 8 * C_Vlen * (C₀ + 1) + 4
  let BigC : ℕ := 2 * C_1 + C_cmp * B_V ^ D + 4 * C₀ + 6
  refine ⟨?check, ?T_chk, ?S_chk, D, BigC, by omega, ?hO, ?heq, ?hbd⟩
  case hO => exact hchkO
  case heq => exact fun _ => rfl
  case hbd =>
    intro q nr h2 hpre hM_pow h2nrD hTVB hTVO
    simp only [hpre, ↓reduceIte, Function.comp_apply]
    have hcomb_le := (hC1 q).trans (Nat.mul_le_mul_left C_1
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : d_1 ≤ D)).trans hM_pow))
    have hq_le : (encProd (encProd encBits encBits) encBits q).length ≤ 2 ^ h2 :=
      (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) _).trans hM_pow)
    have h2nr2 : 2 ^ nr ≤ 2 ^ h2 := (Nat.le_self_pow (by omega) _).trans h2nrD
    have h1nr : 1 ≤ 2 ^ nr := Nat.one_le_two_pow
    have hV_bd (inp : NondetCAPPInput σ) (hT : T_V inp ≤ C₀ * 2 ^ nr + C₀) :
        T_V inp ≤ 2 * C₀ * 2 ^ h2 ∧
        (encOption encRat (V inp)).length ≤ 2 * C_Vlen * (C₀ + 1) * 2 ^ nr :=
      ⟨by nlinarith only [hT, h2nr2, h1nr],
        (hCVlen inp).trans ((Nat.mul_le_mul_left C_Vlen
          (by nlinarith only [hT, h1nr] : T_V inp + 1 ≤ 2 * (C₀ + 1) * 2 ^ nr)).trans_eq
          (by ring))⟩
    obtain ⟨hTVB_le, hlenB⟩ := hV_bd _ hTVB
    obtain ⟨hTVO_le, hlenO⟩ := hV_bd _ hTVO
    have hlen_p : (encProd (encOption encRat) (encOption encRat)
        (V (twoQueryInp S mkBad undelimit q), V (twoQueryInp S mkOut dropDelimited q))).length + 1 ≤
        B_V * 2 ^ nr := by
      rw [length_encProd]
      dsimp only [B_V]
      nlinarith only [hlenB, hlenO, h1nr]
    have hTcmp_le : T_cmp _ ≤ C_cmp * B_V ^ D * 2 ^ h2 :=
      ((hCcmp _).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (Nat.succ_pos _)
        (by omega : d_cmp ≤ D)).trans (Nat.pow_le_pow_left hlen_p D)))).trans
        ((by rw [mul_pow, ← mul_assoc] : C_cmp * (B_V * 2 ^ nr) ^ D = _).le.trans
          (Nat.mul_le_mul_left _ h2nrD))
    dsimp only [BigC]
    nlinarith only [hcomb_le, hTVB_le, hTVO_le, hTcmp_le, Nat.one_le_two_pow (n := h2), hq_le]

private theorem twoQuery_length_pow_le {D n nr y_bd G_bd : ℕ} {adv x y G πB πO : List Bool}
    (hD1 : 1 ≤ D) (hx : x.length = n) (hadv : adv.length ≤ n / 4) (hK : (2 * D + 2) * nr ≤ n / 4)
    (hy : y.length ≤ y_bd) (hG : G.length ≤ G_bd)
    (hPn : (4 * n + 8 * y_bd + 4 * G_bd + 28) ^ D ≤ 2 ^ (n / 4))
    (hπB : πB.length ≤ 2 ^ nr) (hπO : πO.length ≤ 2 ^ nr) :
    (2 ^ nr) ^ D ≤ 2 ^ (n / 4) ∧
    ((encProd (encProd encBits encBits) encBits ((adv, x), twoQueryCert y G πB πO)).length + 1) ^
      D ≤ 2 ^ (n / 2) ∧ (twoQueryCert y G πB πO).length ≤ 2 ^ (n / 2) := by
  have h2nrD : (2 ^ nr) ^ D ≤ 2 ^ (n / 4) :=
    (pow_mul 2 nr D).symm ▸ mul_comm nr D ▸ Nat.pow_le_pow_right Nat.two_pos
      ((Nat.mul_le_mul_right nr (by omega)).trans hK)
  have hq_len : (encProd (encProd encBits encBits) encBits
      ((adv, x), twoQueryCert y G πB πO)).length + 1 ≤
      (4 * n + 8 * y_bd + 4 * G_bd + 28) * 2 ^ nr := by
    simp only [length_encProd, encBits_apply, twoQueryCert, List.length_append, length_delimit, hx]
    nlinarith [Nat.one_le_two_pow (n := nr), show 4 * adv.length ≤ n by omega]
  have hM : ((encProd (encProd encBits encBits) encBits
      ((adv, x), twoQueryCert y G πB πO)).length + 1) ^ D ≤ 2 ^ (n / 2) :=
    ((Nat.pow_le_pow_left hq_len D).trans_eq (mul_pow _ _ D)).trans
      ((Nat.mul_le_mul hPn h2nrD).trans
        ((pow_add 2 (n / 4) (n / 4)).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))))
  exact ⟨h2nrD, hM, (by enc_len : (twoQueryCert y G πB πO).length ≤ _).trans
    ((Nat.le_succ _).trans ((Nat.le_self_pow (by omega) _).trans hM))⟩

private theorem cmpTwo_of_gap {q m cO cM : ℕ} {μB μO : ℚ}
    (hBerr : |μB - (0 : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12)
    (hOerr : |μO - (cO : ℚ) / (2 : ℚ) ^ q| ≤ 1 / 12)
    (hout : cO = cM) (hgap : 7 / 8 ≤ (cM : ℚ) / (2 : ℚ) ^ q) :
    cmpTwo (some μB, some μO) = true := by
  subst hout
  have h1 := (abs_le.1 hBerr).2
  have h2 := (abs_le.1 hOerr).1
  rw [zero_div, sub_zero] at h1
  exact (cmpTwo_eq_true_iff _ _).2 ⟨μB, μO, rfl, rfl, by linarith, by linarith⟩

private theorem twoQuery_gap_false {q cB cO cM : ℕ} {μB μO : ℚ}
    (hBle : μB ≤ 1 / 12) (hOge : 5 / 8 ≤ μO)
    (hBerr : |μB - (cB : ℚ) / (2 : ℚ) ^ q| ≤ 1 / 12)
    (hOerr : |μO - (cO : ℚ) / (2 : ℚ) ^ q| ≤ 1 / 12)
    (hsand : cO ≤ cM + cB) (hgap : (cM : ℚ) / (2 : ℚ) ^ q ≤ 1 / 8) : False := by
  have h1 := (abs_le.1 hBerr).1
  have h2 := (abs_le.1 hOerr).2
  have h3 : (cO : ℚ) / (2 : ℚ) ^ q ≤ (cM : ℚ) / (2 : ℚ) ^ q + (cB : ℚ) / (2 : ℚ) ^ q := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsand) (by positivity)
  linarith

private noncomputable def bucketAdvice (S : MABucketSetup) (α : ℕ → List Bool)
    (Pgood : ℕ → Prop) (n : ℕ) : List Bool :=
  open Classical in
  if h : ∃ m, S.arityBound n ≤ m ∧ m < S.bucketConst * (n + 2) ^ S.bucketDeg ∧ Pgood m then
    delimit (encNat (Classical.choose h - S.arityBound n)) ++ α (Classical.choose h)
  else []

private theorem eventually_bucketAdvice_le {S : MABucketSetup} {α : ℕ → List Bool}
    {Pgood : ℕ → Prop} {K_div : ℕ}
    (hα : ∀ m, (α m).length ≤ Nat.nthRoot (4 * S.bucketDeg + 4) m)
    (hev : ∀ᶠ n in atTop, ∀ m, S.arityBound n ≤ m → m < S.bucketConst * (n + 2) ^ S.bucketDeg →
      K_div * Nat.nthRoot (4 * S.bucketDeg + 4) m ≤ n / 4 ∧
      2 * (encNat (m - S.arityBound n)).length + 1 + Nat.nthRoot (4 * S.bucketDeg + 4) m ≤ n / 4) :
    ∀ᶠ n in atTop, (bucketAdvice S α Pgood n).length ≤ n / 4 :=
  hev.mono fun n hn => by
    unfold bucketAdvice
    split_ifs with h
    · obtain ⟨hlo, hhi, _⟩ := Classical.choose_spec h
      have := (hn _ hlo hhi).2
      have := hα (Classical.choose h)
      enc_len
    · simp

/-- **Basis-parametric two-query sufficiency engine** (shared across `P/poly`, `NCᵏ`, and `TC⁰`):
given an `MABucketSetup`, a class-level `HasIOSubexpNondetCAPPAt I encOp P_adm`, and polynomial-time
raw certificate compilers `badRaw, outRaw` satisfying admissibility (preserved under input padding),
the Williams Lemma 3.1 sandwich inequality, and completeness on all bucketed arities
`m ∈ [S.arityBound n, S.bucketConst * (n + 2) ^ S.bucketDeg)`, derives `False`. -/
theorem MABucketSetup.false_of_rawCertPair
    (S : MABucketSetup)
    {σ : Signature} {I : Interpretation σ Bool} {encOp : σ.Op ↪ List Bool}
    {P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop}
    (hCAPP : HasIOSubexpNondetCAPPAt I encOp P_adm)
    (badRaw outRaw : ∀ (x y : List Bool), List Bool → Circuit σ (S.maArity (delimit x ++ y)) 1)
    (op₀ : σ.Op) (fallback : ∀ k, Circuit σ k 1)
    (hfb : ∀ k, (fallback k).code = ([(op₀, ([] : List ℕ))], [k]))
    (hbad_pt : ComputableInPolyTime
      (fun ((x, y), g) =>
        (⟨S.maArity (delimit x ++ y), badRaw x y g⟩ : Σ n, Circuit σ n 1))
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1))
    (hout_pt : ComputableInPolyTime
      (fun ((x, y), g) =>
        (⟨S.maArity (delimit x ++ y), outRaw x y g⟩ : Σ n, Circuit σ n 1))
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1))
    {P_raw : ℕ → ∀ q : ℕ, Circuit σ q 1 → Prop}
    (hPadAdm : ∀ {q m : ℕ} (c : Circuit σ q 1) (c' : Circuit σ m 1),
      c'.size = c.size → c'.depth ≤ c.depth → (∀ K, c.FanInAtMost K → c'.FanInAtMost K) →
      P_raw m q c → P_adm m c')
    {P_G : ℕ → ℕ} (hPG_pb : PolynomiallyBounded P_G)
    (hSpec : ∀ (n m : ℕ) (x y : List Bool),
      4 ≤ n → x.length = n → y.length = S.witnessPoly.eval n →
      S.arityBound n ≤ m → m < S.bucketConst * (n + 2) ^ S.bucketDeg →
      (∀ g : List Bool,
        P_raw m _ (badRaw x y g) ∧ P_raw m _ (outRaw x y g) ∧
        (outRaw x y g).satCount I ≤
          (S.maCircuit (delimit x ++ y)).satCount Boolean.interpretation +
            (badRaw x y g).satCount I) ∧
      (∃ g : List Bool, g.length ≤ P_G n ∧
        (badRaw x y g).satCount I = 0 ∧
        (outRaw x y g).satCount I =
          (S.maCircuit (delimit x ++ y)).satCount Boolean.interpretation)) :
    False := by
  classical
  let r := 4 * S.bucketDeg + 4
  obtain ⟨V, T_V, S_V, α, C₀, hVO, hα, hfreq⟩ := hCAPP r (by omega)
  obtain ⟨check, T_chk, S_chk, D, BigC, hD1, hchkO, hchk_eq, hTchk_bd⟩ :=
    computableInO_twoQueryCheck S hVO
      (computableInPolyTime_maBucketPad S badRaw op₀ fallback hfb hbad_pt)
      (computableInPolyTime_maBucketPad S outRaw op₀ fallback hfb hout_pt) C₀
  let Pgood (m : ℕ) : Prop := ∀ c : Circuit σ m 1, P_adm m c →
    (∃ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m ∧ (V ⟨m, α m, ⟨m, c⟩, π⟩).isSome) ∧
    ∀ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m →
      T_V ⟨m, α m, ⟨m, c⟩, π⟩ ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀ ∧
      ∀ μ : ℚ, V ⟨m, α m, ⟨m, c⟩, π⟩ = some μ → |μ - (c.satCount I : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12
  let β := bucketAdvice S α Pgood
  have hev_b := eventually_bucket_advice_and_root_le S.bucketConst S.bucketDeg (2 * D + 2)
    S.hBucketDegPos (by omega)
  have hβ_ev : ∀ᶠ n in atTop, (β n).length ≤ n / 4 := eventually_bucketAdvice_le hα hev_b
  let P_n (n : ℕ) : ℕ := 4 * n + 8 * S.witnessPoly.eval n + 4 * P_G n + 28
  refine S.hNoDec hchkO β hβ_ev (BigC.size + 4) <|
    ((frequently_bucket_of_frequently S.hBucketConstPos S.hBucketDegPos (P := Pgood) hfreq)
      |>.and_eventually (hev_b.and (hβ_ev.and ((((by fun_prop :
        PolynomiallyBounded fun n => P_n n ^ D).eventually_lt_two_pow_div (m := 4)
          (by decide)).mono fun _ => le_of_lt).and (eventually_ge_atTop 16))))).mono
      fun n ⟨hgood_n, hbn, hβ4, hPn, hn_big⟩ x hx_len => ?_
  set m := Classical.choose hgood_n
  obtain ⟨hm_lo, hm_hi, hm_good⟩ :
      S.arityBound n ≤ m ∧ m < S.bucketConst * (n + 2) ^ S.bucketDeg ∧ Pgood m :=
    Classical.choose_spec hgood_n
  have hβ_eq : β n = delimit (encNat (m - S.arityBound n)) ++ α m := by
    unfold β bucketAdvice
    exact dite_eq_left hgood_n
  have hβ_drop : dropDelimited (β n) = α m := hβ_eq ▸ dropDelimited_delimit_append _ _
  have hparse := bucketParseM_eq hx_len hm_lo hm_hi (hβ_eq ▸ undelimit_delimit_append _ _)
  have hle_m (y : List Bool) : S.maArity (delimit x ++ y) ≤ m :=
    (S.maArity_delimit_le x y).trans (hx_len.symm ▸ hm_lo)
  have hPad {y g : List Bool} (hy : y.length = S.witnessPoly.eval n) :
      P_adm m (padCircuit (badRaw x y g) (hle_m y)) ∧
      P_adm m (padCircuit (outRaw x y g) (hle_m y)) :=
    let ⟨hB, hO, _⟩ := (hSpec n m x y (by omega) hx_len hy hm_lo hm_hi).1 g
    ⟨hPadAdm _ _ (by grind) (by grind) (fun _ => fanInAtMost_padCircuit _ _) hB,
     hPadAdm _ _ (by grind) (by grind) (fun _ => fanInAtMost_padCircuit _ _) hO⟩
  constructor
  · intro hxH
    obtain ⟨y, hy_len, hgap⟩ := (S.hGap x).1 hxH
    rw [hx_len] at hy_len
    obtain ⟨G, hG_len, hbad0, hout_eq⟩ := (hSpec n m x y (by omega) hx_len hy_len hm_lo hm_hi).2
    obtain ⟨⟨πB, hπB_len, hπB_s⟩, hallB⟩ := hm_good _ (hPad (g := G) hy_len).1
    obtain ⟨⟨πO, hπO_len, hπO_s⟩, hallO⟩ := hm_good _ (hPad (g := G) hy_len).2
    obtain ⟨μB, hVB_eq⟩ := Option.isSome_iff_exists.1 hπB_s
    obtain ⟨μO, hVO_eq⟩ := Option.isSome_iff_exists.1 hπO_s
    let cert := twoQueryCert y G πB πO
    obtain ⟨h2nrD, hM_pow, hcert_le⟩ := twoQuery_length_pow_le hD1 hx_len hβ4
      (hbn m hm_lo hm_hi).1 hy_len.le hG_len hPn hπB_len hπO_len
    have hpre_true : checkPreTwoQuery S ((β n, x), cert) = true := by
      simp [hparse, cert, hx_len, hy_len, hπB_len, hπO_len, r]
    have hmkB_c := twoQueryInp_maBucketPad (raw := badRaw) (fallback := fallback) (wit := undelimit)
      (cert := cert) (y := y) (g := G) (w := πB) hparse hβ_drop (by simp [cert]) (by simp [cert])
      (by simp [cert]) (hle_m y)
    have hmkO_c := twoQueryInp_maBucketPad (raw := outRaw) (fallback := fallback)
      (wit := dropDelimited) (cert := cert) (y := y) (g := G) (w := πO) hparse hβ_drop
      (by simp [cert]) (by simp [cert]) (by simp [cert]) (hle_m y)
    refine ⟨cert, hcert_le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)),
      (hTchk_bd ((β n, x), cert) (Nat.nthRoot r m) (n / 2) hpre_true hM_pow
        (h2nrD.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
        (hmkB_c ▸ (hallB πB hπB_len).1) (hmkO_c ▸ (hallO πO hπO_len).1)).trans
        (((Nat.mul_le_mul_right _ (Nat.lt_size_self BigC).le).trans_eq
          (pow_add 2 _ _).symm).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))), ?_⟩
    simp only [hchk_eq, twoQueryCheck, hpre_true, ↓reduceIte, hmkB_c, hmkO_c, hVB_eq, hVO_eq]
    have hBerr := (hallB πB hπB_len).2 μB hVB_eq
    have hOerr := (hallO πO hπO_len).2 μO hVO_eq
    rw [satCount_padCircuit_eq_zero I _ (hle_m y) hbad0, Nat.cast_zero] at hBerr
    rw [satCount_padCircuit_div I _ (hle_m y)] at hOerr
    exact cmpTwo_of_gap hBerr hOerr hout_eq (by simpa only [← S.maArity_delimit x y] using hgap)
  · intro cert hchk
    by_contra hxnot
    rw [hchk_eq] at hchk
    dsimp only [twoQueryCheck] at hchk
    split_ifs at hchk with hpre
    obtain ⟨hy_len, hπB_len, hπO_len⟩ := (checkPreTwoQuery_eq_true_iff S ..).1 hpre
    rw [hparse] at hπB_len hπO_len
    let y' := undelimit (undelimit cert)
    let g' := dropDelimited (undelimit cert)
    rw [twoQueryInp_maBucketPad hparse hβ_drop rfl rfl rfl (hle_m y'),
      twoQueryInp_maBucketPad hparse hβ_drop rfl rfl rfl (hle_m y'), cmpTwo_eq_true_iff] at hchk
    obtain ⟨μB, μO, hVB, hVO, hBle, hOge⟩ := hchk
    have hBerr := ((hm_good _ (hPad (g := g') (hx_len ▸ hy_len)).1).2 _ hπB_len).2 μB hVB
    have hOerr := ((hm_good _ (hPad (g := g') (hx_len ▸ hy_len)).2).2 _ hπO_len).2 μO hVO
    rw [satCount_padCircuit_div I _ (hle_m y')] at hBerr hOerr
    exact twoQuery_gap_false hBle hOge hBerr hOerr
      ((hSpec n m x y' (by omega) hx_len (hx_len ▸ hy_len) hm_lo hm_hi).1 g').2.2
      (by simpa only [← S.maArity_delimit x y'] using (S.hGap x).2 hxnot y' hy_len)

end Cslib.Complexity
