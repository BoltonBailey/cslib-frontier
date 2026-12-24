/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.BoundedDensityExponent
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Computability.Complexity.FineGrained.ArbitraryDensityCounter
import CslibFrontier.Computability.Complexity.FineGrained.ContractionCounting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.PolyTime.CNF.DeclaredInput
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.PolyTime

/-!
# Both resource bounds of Theorem 1.1

Theorem 1.1 of [OpenAI2026ETH] (`main_full_version.tex`, lines 73–85, at `7ef5c0cc5c`) gives one
deterministic counter two running times. On every `k`-CNF with `n ≥ 20` declared variables and
`m` clauses the time is `(n + m) ^ O_k(1) · 2 ^ O_k(n log log n / √log n)`. For each fixed
`D`, on the inputs with `m ≤ D n` the same counter runs in
`(n + m) ^ O_{k,D}(1) · 2 ^ O_{k,D}(n / √log n)`. The last paragraph of
`quantitative-reduction.tex` (lines 363–369) obtains both bounds from one branch: use the clause
network when `m ≤ n ⌈log₂ ⌈log₂ n⌉⌉`, and parity queries otherwise. For each fixed `D` and all
large `n`, every `m ≤ D n` takes the clause-network branch, whose size is `O_D(n)`. If
`m ≤ D n` but that test fails, then `⌈log₂ ⌈log₂ n⌉⌉ < D`, so `n ≤ 2 ^ (2 ^ (D - 1))` and the
parity-query exponent is at most a `D`-dependent multiple of `n / √log n`.

`exists_theorem11Counter_boundedDensity` is that branch. The clause-network arm is
`ContractionCounting.exists_modelCounter_occurrences`, multiplied by `2 ^ (n - numVars)` so the
result counts declared variables. The other arm is
`ArbitraryDensityCounter.exists_arbitraryDensityCounter`.
`boundedDensityExponent` is the shifted `n / √log n`, with defining equation
`boundedDensityExponent_mul_sqrt_eq`.

To our knowledge this is a formalization of OpenAI's argument. Together with that
arbitrary-density counter it is the Appendix D.3 bound of Theorem 1.1.

The statement differs from the paper in ways the `O_{k,D}` absorbs, and in the following ways it
does not hide: `n` is encoded in unary (`encUnary`); an input that fails
`validDeclaredInput` returns `0`; logarithms are
natural and shifted by sixteen; the machine is a multi-tape Turing machine, as in
`exists_arbitraryDensityCounter`, rather than a bit-operation RAM; the clause network is the library
contraction (truncation `ℓ = 1`, modulus `2 ^ (3 N)`, exponent in the number of literal
occurrences), not a re-proof of Theorem D.1 at truncation `ℓ = n + 1`. The polynomial degree
does not depend on `D`.

## Main results

* `Cslib.Complexity.Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem 1.1 and the last
  paragraph of Appendix D.3 (`quantitative-reduction.tex`, lines 363–369, at `7ef5c0cc5c`).
-/

public section

namespace Cslib.Complexity.Theorem11BoundedDensity

open Cslib.Logic.PL Cslib.Logic.PL.CNF Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime SubexponentialSAT ContractionCounting

/-- Clause-network test of the single algorithm: a valid declared `k`-CNF with at most
`n ⌈log₂ ⌈log₂ n⌉⌉` clauses. -/
private def clauseNetworkBranch (k : ℕ) (x : ℕ × CNF ℕ) : Bool :=
  validDeclaredInput k x.1 x.2 &&
    decide (x.2.length ≤ x.1 * Nat.clog 2 (Nat.clog 2 x.1))

private theorem computableInPolyTime_clauseNetworkBranch (k : ℕ) :
    ComputableInPolyTime (clauseNetworkBranch k) (encProd encUnary encCNF) encBool :=
  (computableInPolyTime_validDeclaredInput (P := ℕ) (encP := encUnary) k
    (id' (α := ℕ) (encIn := encUnary))).bool_and' (by fun_prop)

/-- `2 ^ (n - numVars φ)`, the factor from unused declared variables. -/
private def declaredShift (x : ℕ × CNF ℕ) : ℕ :=
  2 ^ (x.1 - x.2.numVars)

private theorem computableInPolyTime_declaredShift :
    ComputableInPolyTime declaredShift (encProd encUnary encCNF) encNat :=
  binary_two_pow.comp (unary_sub' (by polytime)
    (SAT.computableInPolyTime_numVars.comp (snd encUnary encCNF)))

private theorem cast_two_pow_le {e : ℕ} {r : ℝ} (hr : (e : ℝ) ≤ r) :
    ((2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr

/-- `(guardLen) ^ d ≤ (n + m + 1) ^ encDeg` for a valid declared input with `n ≥ 20`. -/
private abbrev encDeg (k d : ℕ) : ℕ := 2 * ((10 * k + 14) * d)

/-- Length of a declared pair encoding, plus one. -/
private abbrev guardLen (x : ℕ × CNF ℕ) : ℕ :=
  (encProd encUnary encCNF x).length + 1

/-- Clause-network time, after the branch guard. -/
private abbrev clauseTimeExpr (AC eC dS dM : ℕ) (raw : ℕ × CNF ℕ → ℕ)
    (x : ℕ × CNF ℕ) : ℕ :=
  guardLen x ^ dS +
    ((encProd encUnary encCNF x).length +
      2 ^ (AC * (x.2.vars.length + 1) / Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) *
        ((encCNF x.2).length + 1) ^ eC) +
    ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM

/-- Clause-network workspace, after the branch guard. -/
private abbrev clauseSpaceExpr (dS bC dM : ℕ) (raw : ℕ × CNF ℕ → ℕ)
    (x : ℕ × CNF ℕ) : ℕ :=
  guardLen x ^ dS +
    ((encProd encUnary encCNF x).length + ((encCNF x.2).length + 1) ^ bC) +
    ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM

private theorem encPow_le {k d n : ℕ} {φ : CNF ℕ} (hL : 2 ≤ n + φ.length + 1)
    (hv : validDeclaredInput k n φ = true) :
    guardLen (n, φ) ^ d ≤ (n + φ.length + 1) ^ encDeg k d := by
  have henc := (ArbitraryDensityCounter.enc_declared_le hv).trans
    (Nat.pow_le_pow_left (by nlinarith : n + φ.length + 2 ≤ (n + φ.length + 1) ^ 2) _)
  simpa only [encDeg, ← Nat.pow_mul, Nat.mul_assoc] using Nat.pow_le_pow_left henc d

private theorem nat_time_le_rpow {T L E e : ℕ} {r : ℝ} (hT : T ≤ L ^ E * 2 ^ e)
    (hpow : ((2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ r) :
    (T : ℝ) ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ r := by
  calc (T : ℝ) ≤ (L : ℝ) ^ E * ((2 ^ e : ℕ) : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_pow] using Nat.cast_le (α := ℝ).mpr hT
    _ ≤ (L : ℝ) ^ E * (2 : ℝ) ^ r := by gcongr

/-- Polynomial degree budget, independent of the density `D`. -/
private abbrev room (k dG dS eC bC dM e11 a11 b11 : ℕ) : ℕ :=
  encDeg k 1 + encDeg k dG + encDeg k dS + encDeg k eC + encDeg k bC +
    (5 ^ dM + dM) + e11 + a11 + b11 + 1

/-- Encoding length, clause encoding, and the `(shift, count)` pair are polynomial in `n + m`. -/
private theorem clausePieces_le {k n dG dS dC dM E0 : ℕ} {φ : CNF ℕ} {raw : ℕ}
    (hsize : 2 ≤ n + φ.length + 1) (hv : validDeclaredInput k n φ = true)
    (hraw : raw = φ.modelCount)
    (hG : encDeg k dG ≤ E0) (hS : encDeg k dS ≤ E0) (h1 : encDeg k 1 ≤ E0)
    (hC : encDeg k dC ≤ E0) (hP : 5 ^ dM + dM ≤ E0) :
    guardLen (n, φ) ^ dG ≤ (n + φ.length + 1) ^ E0 ∧
      guardLen (n, φ) ^ dS ≤ (n + φ.length + 1) ^ E0 ∧
      (encProd encUnary encCNF (n, φ)).length ≤ (n + φ.length + 1) ^ E0 ∧
      ((encCNF φ).length + 1) ^ dC ≤ (n + φ.length + 1) ^ E0 ∧
      ((encProd encNat encNat (declaredShift (n, φ), raw)).length + 1) ^ dM ≤
        (n + φ.length + 1) ^ E0 := by
  set L := n + φ.length + 1
  have lift {d : ℕ} (hd : encDeg k d ≤ E0) : guardLen (n, φ) ^ d ≤ L ^ E0 :=
    (encPow_le (d := d) hsize hv).trans (Nat.pow_le_pow_right (by omega) hd)
  have hlen : (encProd encUnary encCNF (n, φ)).length ≤ L ^ E0 :=
    (Nat.le_succ _).trans (by simpa only [Nat.pow_one] using lift h1)
  have hc : ((encCNF φ).length + 1) ^ dC ≤ L ^ E0 := by
    have hle : (encCNF φ).length + 1 ≤ guardLen (n, φ) :=
      Nat.add_le_add_right (length_le_encProd_right encUnary encCNF (n, φ)) 1
    exact (Nat.pow_le_pow_left hle dC).trans (lift hC)
  have hnum : φ.numVars ≤ n := by
    simpa only [CNF.numVars, Finset.card_range] using
      Finset.card_le_card (validDeclaredInput_eq_true_iff.mp hv).2
  have hshiftLen : (encNat (declaredShift (n, φ))).length ≤ n + 1 :=
    length_encNat_le_of_le_two_pow (Nat.pow_le_pow_right (by decide) (Nat.sub_le n φ.numVars))
  have hrawLen : (encNat raw).length ≤ n + 1 :=
    length_encNat_le_of_le_two_pow <| hraw ▸
      φ.modelCount_le_two_pow_numVars.trans (Nat.pow_le_pow_right (by decide) hnum)
  have hpair : (encProd encNat encNat (declaredShift (n, φ), raw)).length + 1 ≤ 5 * L := by
    rw [length_encProd]; dsimp only; omega
  have hpairE : ((encProd encNat encNat (declaredShift (n, φ), raw)).length + 1) ^ dM ≤ L ^ E0 :=
    ((Nat.pow_le_pow_left hpair dM).trans_eq (Nat.mul_pow ..)).trans
      (Nat.mul_pow_le_pow_of_add_le hsize hP)
  exact ⟨lift hG, lift hS, hlen, hc, hpairE⟩

/-- Five polynomial pieces, one of them multiplied by `2 ^ e`, fit in `L ^ E · 2 ^ e`. -/
private theorem fiveClock_le {L E0 E e a b c d f : ℕ} (hL : 2 ≤ L) (h5 : 5 + E0 ≤ E)
    (ha : a ≤ L ^ E0) (hb : b ≤ L ^ E0) (hc : c ≤ L ^ E0) (hd : d ≤ L ^ E0)
    (hf : f ≤ L ^ E0) : a + (b + (c + 2 ^ e * d) + f) ≤ L ^ E * 2 ^ e := by
  nlinarith [Nat.two_pow_pos e, Nat.mul_pow_le_pow_of_add_le hL h5]

/-- The occurrence-machine exponent is at most `C` times the supplied scale. -/
private theorem clauseBranchTime_le {k AC eC dG dS dM E0 E C K : ℕ} {x : ℕ × CNF ℕ}
    {raw : ℕ × CNF ℕ → ℕ} {T : ℕ × CNF ℕ → ℕ} {scale : ℝ}
    (hn : 20 ≤ x.1) (hv : validDeclaredInput k x.1 x.2 = true) (hraw : raw x = x.2.modelCount)
    (hT : T x = guardLen x ^ dG + clauseTimeExpr AC eC dS dM raw x)
    (hG : encDeg k dG ≤ E0) (hS : encDeg k dS ≤ E0) (h1 : encDeg k 1 ≤ E0)
    (hCe : encDeg k eC ≤ E0) (hP : 5 ^ dM + dM ≤ E0) (h5 : 5 + E0 ≤ E)
    (hquot : ((x.2.vars.length + 1 : ℕ) : ℝ) /
        ↑(Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) ≤ ((K : ℕ) : ℝ) * scale)
    (hone : (1 : ℝ) ≤ scale) (hC : AC * (K + 1) ≤ C) :
    (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ E *
      (2 : ℝ) ^ ((C : ℝ) * scale) := by
  set N := x.2.vars.length
  set s := Nat.sqrt (Nat.log 2 (N + 2))
  obtain ⟨ha, hb, hc, hd, hf⟩ :=
    clausePieces_le (raw := raw x) (by omega) hv hraw hG hS h1 hCe hP
  have hTnat : T x ≤ (x.1 + x.2.length + 1) ^ E * 2 ^ (AC * (N + 1) / s) := by
    rw [hT, clauseTimeExpr, guardLen]
    exact fiveClock_le (by omega) h5 ha hb hc hd hf
  have hExp : ((AC * (N + 1) / s : ℕ) : ℝ) ≤ (C : ℝ) * scale := by
    have hdiv : ((AC * (N + 1) / s : ℕ) : ℝ) ≤ (AC : ℝ) * ((N + 1) / s : ℕ) + AC := by
      exact_mod_cast Nat.mul_div_le_mul_div_add AC (N + 1) s
    have hq : (((N + 1) / s : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / s := Nat.cast_div_le
    have hC' : (AC : ℝ) * ((K : ℝ) + 1) ≤ C := by exact_mod_cast hC
    nlinarith [Nat.cast_nonneg (α := ℝ) AC, mul_le_mul_of_nonneg_left (hq.trans hquot)
      (Nat.cast_nonneg (α := ℝ) AC)]
  exact nat_time_le_rpow hTnat (cast_two_pow_le hExp)

/-- Turn a `2 ^ (C₁₁ · sharp)` bound into `2 ^ (C · scale)` once the exponent has room for `+ 1`. -/
private theorem parityBranchTime_le {k dG E0 E e11 C11 C : ℕ} {x : ℕ × CNF ℕ}
    {T T11 : ℕ × CNF ℕ → ℕ} {sharp scale : ℝ}
    (hn : 20 ≤ x.1) (hv : validDeclaredInput k x.1 x.2 = true)
    (hT : T x = guardLen x ^ dG + T11 x)
    (hT11 : (T11 x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e11 *
      (2 : ℝ) ^ ((C11 : ℝ) * sharp))
    (hG : encDeg k dG ≤ E0) (hEle : E0 ≤ E) (he11 : e11 ≤ E)
    (hexp : (C11 : ℝ) * sharp + 1 ≤ (C : ℝ) * scale) (hnn : 0 ≤ sharp) :
    (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C : ℝ) * scale) := by
  set L : ℕ := x.1 + x.2.length + 1
  have hguard : ((guardLen x ^ dG : ℕ) : ℝ) ≤ (L : ℝ) ^ E := by
    exact_mod_cast ((encPow_le (d := dG) (by omega) hv).trans
      (Nat.pow_le_pow_right (by omega) (hG.trans hEle)))
  have h11b : (T11 x : ℝ) ≤ (L : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharp) := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    exact hT11.trans (by gcongr)
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ ((C11 : ℝ) * sharp) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hadd : (2 : ℝ) ^ ((C11 : ℝ) * sharp + 1) = (2 : ℝ) ^ ((C11 : ℝ) * sharp) * 2 :=
    Real.rpow_add_one (by norm_num) _
  calc (T x : ℝ) = ((guardLen x ^ dG : ℕ) : ℝ) + (T11 x : ℝ) := by rw [hT, Nat.cast_add]
    _ ≤ (L : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharp + 1) := by
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) L) E]
    _ ≤ (L : ℝ) ^ E * (2 : ℝ) ^ ((C : ℝ) * scale) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
          (by positivity)

private theorem sharpParityExp {C11 C : ℕ} {sharp : ℝ} (hone : (1 : ℝ) ≤ sharp)
    (hC : C11 + 1 ≤ C) :
    (C11 : ℝ) * sharp + 1 ≤ (C : ℝ) * sharp := by
  have : (C11 : ℝ) + 1 ≤ C := by exact_mod_cast hC
  nlinarith

private theorem boundedParityExp {C11 C' D n : ℕ} (hn : 20 ≤ n)
    (hν : Nat.clog 2 (Nat.clog 2 n) < D) (hC : C11 * (D + 3) + 1 ≤ C') :
    (C11 : ℝ) * sharpCountingExponent n + 1 ≤ (C' : ℝ) * boundedDensityExponent n := by
  have hsharp := sharpCountingExponent_le_mul_boundedDensityExponent (D := D - 1)
    (le_two_pow_of_clog_clog_lt hν)
  have hsum : ((D - 1 : ℕ) : ℝ) + 4 = (D : ℝ) + 3 := by
    exact_mod_cast (by omega : D - 1 + 4 = D + 3)
  rw [hsum] at hsharp
  have hC' : (C11 : ℝ) * ((D : ℝ) + 3) + 1 ≤ C' := by exact_mod_cast hC
  nlinarith [one_le_boundedDensityExponent hn, boundedDensityExponent_nonneg n]

private theorem branchCount_eq {k : ℕ} {count count11 : ℕ × CNF ℕ → ℕ} {countC : CNF ℕ → ℕ}
    {raw : ℕ × CNF ℕ → ℕ}
    (hcount : ∀ x, count x =
      if clauseNetworkBranch k x then declaredShift x * raw x else count11 x)
    (hraw : ∀ x, raw x = countC x.2)
    (hval11 : ∀ x, count11 x = if validDeclaredInput k x.1 x.2 then
      x.2.modelCountOn (Finset.range x.1) else 0)
    (hcountC : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → countC φ = φ.modelCount) :
    ∀ x, count x = if validDeclaredInput k x.1 x.2 then
      x.2.modelCountOn (Finset.range x.1) else 0 := by
  intro x
  rw [hcount]
  by_cases hbr : clauseNetworkBranch k x = true
  · have hv : validDeclaredInput k x.1 x.2 = true := (Bool.and_eq_true_iff.mp hbr).1
    obtain ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
    rw [ite_eq_left hbr, ite_eq_left hv, declaredShift, hraw, hcountC x.2 hw,
      x.2.modelCountOn_eq_mul_modelCount (Finset.range x.1) hsub, Finset.card_range]
  · rw [ite_eq_right hbr]
    exact hval11 x

private theorem sharpClauseQuot {k : ℕ} {x : ℕ × CNF ℕ} (hn : 20 ≤ x.1)
    (hv : validDeclaredInput k x.1 x.2 = true) (hbr : clauseNetworkBranch k x = true) :
    ((x.2.vars.length + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) ≤
      ((128 * (k + 1) : ℕ) : ℝ) * sharpCountingExponent x.1 :=
  occurrences_div_le_sharpCountingExponent (B := k) hn (by
    simpa only [Nat.mul_assoc] using (CNF.length_vars_le_mul_length
      (validDeclaredInput_eq_true_iff.mp hv).1).trans
        (Nat.mul_le_mul_left k (by simpa only [clauseNetworkBranch, hv, Bool.true_and,
          decide_eq_true_eq] using hbr)))

private theorem boundedClauseQuot {k D : ℕ} {x : ℕ × CNF ℕ} (hn : 20 ≤ x.1)
    (hv : validDeclaredInput k x.1 x.2 = true) (hden : x.2.length ≤ D * x.1) :
    ((x.2.vars.length + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) ≤
      ((128 * (k * D + 1) : ℕ) : ℝ) * boundedDensityExponent x.1 :=
  occurrences_div_le_boundedDensityExponent hn
    (by nlinarith [CNF.length_vars_le_mul_length (validDeclaredInput_eq_true_iff.mp hv).1])

private theorem clog_clog_lt_of_dense {k D : ℕ} {x : ℕ × CNF ℕ}
    (hv : validDeclaredInput k x.1 x.2 = true) (hden : x.2.length ≤ D * x.1)
    (hbr : clauseNetworkBranch k x = false) : Nat.clog 2 (Nat.clog 2 x.1) < D := by
  have hlt : x.1 * Nat.clog 2 (Nat.clog 2 x.1) < x.2.length := by
    by_contra hle
    simp [clauseNetworkBranch, hv, Nat.le_of_not_lt hle] at hbr
  exact Nat.lt_of_mul_lt_mul_left (hlt.trans_le (hden.trans_eq (Nat.mul_comm D x.1)))

/-- The time bound of the combined counter on the inputs selected by `P`, for a scale on which
the occurrence quotient is at most `K` times the scale and the parity arm fits in `C`. -/
private theorem branchTime_le {k AC eC dG dS dM bC E0 E C K C11 e11 a11 b11 : ℕ}
    {T T11 : ℕ × CNF ℕ → ℕ} {raw : ℕ × CNF ℕ → ℕ} {countC : CNF ℕ → ℕ}
    {scale : ℕ → ℝ} {P : ℕ × CNF ℕ → Prop}
    (hT : ∀ x, T x = guardLen x ^ dG +
      if clauseNetworkBranch k x then clauseTimeExpr AC eC dS dM raw x else T11 x)
    (hraw : ∀ x, raw x = countC x.2)
    (hcountC : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → countC φ = φ.modelCount)
    (htime11 : ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
      (T11 x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e11 *
        (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1))
    (hE0 : E0 = room k dG dS eC bC dM e11 a11 b11) (hE : E = E0 + 8)
    (hone : ∀ n, 20 ≤ n → (1 : ℝ) ≤ scale n)
    (hquot : ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true → P x →
      clauseNetworkBranch k x = true →
      ((x.2.vars.length + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) ≤
        ((K : ℕ) : ℝ) * scale x.1)
    (hpar : ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true → P x →
      clauseNetworkBranch k x = false →
      (C11 : ℝ) * sharpCountingExponent x.1 + 1 ≤ (C : ℝ) * scale x.1)
    (hCclause : AC * (K + 1) ≤ C) :
    ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true → P x →
      (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C : ℝ) * scale x.1) := by
  have hroom : E0 = encDeg k 1 + encDeg k dG + encDeg k dS + encDeg k eC + encDeg k bC +
    (5 ^ dM + dM) + e11 + a11 + b11 + 1 := hE0
  have hpow : 0 < 5 ^ dM := by positivity
  have hEle : E0 ≤ E := by omega
  have h5 : 5 + E0 ≤ E := by omega
  intro x hn hv hP
  by_cases hbr : clauseNetworkBranch k x = true
  · obtain ⟨hw, _⟩ := validDeclaredInput_eq_true_iff.mp hv
    exact clauseBranchTime_le hn hv ((hraw x).trans (hcountC x.2 hw))
      (show T x = guardLen x ^ dG + clauseTimeExpr AC eC dS dM raw x from by simp [hT, hbr])
      (by omega) (by omega) (by omega) (by omega) (by omega) h5
      (hquot x hn hv hP hbr) (hone _ hn) hCclause
  · exact parityBranchTime_le hn hv
      (show T x = guardLen x ^ dG + T11 x from by simp [hT, hbr]) (htime11 x hn hv)
      (by omega) hEle (by omega) (hpar x hn hv hP (Bool.eq_false_iff.mpr hbr))
      (sharpCountingExponent_nonneg _)

private theorem paritySpace_le {k dG E0 E a11 b11 : ℕ} {x : ℕ × CNF ℕ} {S11 : ℕ × CNF ℕ → ℕ}
    (hL : 2 ≤ x.1 + x.2.length + 1) (hv : validDeclaredInput k x.1 x.2 = true)
    (hS : S11 x ≤ a11 * (x.1 + x.2.length + 1) ^ b11) (hG : encDeg k dG ≤ E0)
    (hab : a11 + b11 ≤ E0) (h2 : 2 + E0 ≤ E) :
    guardLen x ^ dG + S11 x ≤ (x.1 + x.2.length + 1) ^ E := by
  rcases x with ⟨n, φ⟩
  set L : ℕ := n + φ.length + 1
  have hguard : guardLen (n, φ) ^ dG ≤ L ^ E0 :=
    (encPow_le (d := dG) hL hv).trans (Nat.pow_le_pow_right (by omega) hG)
  have h11 : S11 (n, φ) ≤ L ^ E0 := (hS.trans (Nat.mul_pow_le_pow_of_add_le hL le_rfl)).trans
    (Nat.pow_le_pow_right (by omega) hab)
  have htwo := Nat.mul_pow_le_pow_of_add_le hL h2
  omega

private theorem branchSpace_le {k dG dS eC dM bC E0 E e11 a11 b11 : ℕ}
    {S S11 : ℕ × CNF ℕ → ℕ} {raw : ℕ × CNF ℕ → ℕ} {countC : CNF ℕ → ℕ}
    (hS : ∀ x, S x = guardLen x ^ dG +
      if clauseNetworkBranch k x then clauseSpaceExpr dS bC dM raw x else S11 x)
    (hraw : ∀ x, raw x = countC x.2)
    (hcountC : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → countC φ = φ.modelCount)
    (hspace11 : ∀ x, validDeclaredInput k x.1 x.2 = true →
      S11 x ≤ a11 * (x.1 + x.2.length + 1) ^ b11)
    (hE0 : E0 = room k dG dS eC bC dM e11 a11 b11) (hE : E = E0 + 8) :
    ∀ x, validDeclaredInput k x.1 x.2 = true → 2 ≤ x.1 + x.2.length + 1 →
      S x ≤ (x.1 + x.2.length + 1) ^ E := by
  have hroom : E0 = encDeg k 1 + encDeg k dG + encDeg k dS + encDeg k eC + encDeg k bC +
    (5 ^ dM + dM) + e11 + a11 + b11 + 1 := hE0
  have hpow : 0 < 5 ^ dM := by positivity
  have h2 : 2 + E0 ≤ E := by omega
  intro x hv hL
  by_cases hbr : clauseNetworkBranch k x = true
  · obtain ⟨hw, _⟩ := validDeclaredInput_eq_true_iff.mp hv
    obtain ⟨ha, hb, hc, hd, hf⟩ := clausePieces_le (n := x.1) (φ := x.2) (raw := raw x)
      (dC := bC) (dG := dG) (dS := dS) (dM := dM) (E0 := E0) hL hv
      ((hraw x).trans (hcountC x.2 hw)) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show S x = guardLen x ^ dG + clauseSpaceExpr dS bC dM raw x from by simp [hS, hbr]]
    simpa [clauseSpaceExpr, Nat.pow_zero, Nat.one_mul, Nat.mul_one] using
      fiveClock_le (e := 0) hL (by omega) ha hb hc hd hf
  · rw [show S x = guardLen x ^ dG + S11 x from by simp [hS, hbr]]
    exact paritySpace_le (E0 := E0) hL hv (hspace11 x hv) (by omega) (by omega) h2

private theorem eq_zero_nil_of_length_eq_one {x : ℕ × CNF ℕ} (h : x.1 + x.2.length + 1 = 1) :
    x = (0, []) := by
  rcases x with ⟨n, φ⟩
  cases φ <;> simp_all

/-- **Theorem 1.1, both densities.** The declared count `n` is encoded in unary (`encUnary`).
One machine returns `modelCountOn (Finset.range n)` on a
valid declared `k`-CNF and `0` otherwise. For `n ≥ 20` its time is
`(n + m) ^ O_k(1) · 2 ^ O_k(sharpCountingExponent n)` and its space is `(n + m) ^ O_k(1)`.
For each `D`, on `m ≤ D n` the same time is
`(n + m) ^ O_k(1) · 2 ^ O_{k,D}(boundedDensityExponent n)`. The degree does not depend on `D`. -/
theorem exists_theorem11Counter_boundedDensity (k : ℕ) :
    ∃ (count : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (C e a b : ℕ),
      ComputableInOWithOutput count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        x.2.modelCountOn (Finset.range x.1) else 0) ∧
      (∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
        (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1)) ∧
      (∀ D : ℕ, ∃ C' : ℕ, ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
        x.2.length ≤ D * x.1 →
        (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C' : ℝ) * boundedDensityExponent x.1)) ∧
      (∀ x, validDeclaredInput k x.1 x.2 = true →
        S x ≤ a * (x.1 + x.2.length + 1) ^ b) := by
  obtain ⟨count11, T11, S11, C11, e11, a11, b11, h11, hval11, htime11, hspace11⟩ :=
    ArbitraryDensityCounter.exists_arbitraryDensityCounter k
  obtain ⟨countC, AC, eC, bC, hcountC, hC⟩ := exists_modelCounter_occurrences k
  obtain ⟨dG, _, hG⟩ := (computableInPolyTime_clauseNetworkBranch k).exists_degree
  obtain ⟨dS, _, hS⟩ := computableInPolyTime_declaredShift.exists_degree
  obtain ⟨dM, _, hM⟩ := binary_mul.exists_degree
  let encIn := encProd encUnary encCNF
  let raw (x : ℕ × CNF ℕ) : ℕ := countC x.2
  have hraw : ComputableInOWithOutput raw encIn encNat
      (fun x => (encIn x).length +
        2 ^ (AC * (x.2.vars.length + 1) / Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) *
          ((encCNF x.2).length + 1) ^ eC)
      (fun x => (encIn x).length + ((encCNF x.2).length + 1) ^ bC) :=
    hC.comp (ComputableInOWithOutput.snd encUnary encCNF)
  let clause (x : ℕ × CNF ℕ) : ℕ := declaredShift x * raw x
  have hpair := hS.inO.prod hraw
  have hclause : ComputableInOWithOutput clause encIn encNat
      (fun x => clauseTimeExpr AC eC dS dM raw x)
      (fun x => clauseSpaceExpr dS bC dM raw x) := by
    simpa only [clause, clauseTimeExpr, clauseSpaceExpr, guardLen, encIn,
      Function.comp_def] using hM.inO.comp hpair
  let count (x : ℕ × CNF ℕ) : ℕ :=
    if clauseNetworkBranch k x then clause x else count11 x
  let T (x : ℕ × CNF ℕ) : ℕ :=
    guardLen x ^ dG + if clauseNetworkBranch k x then clauseTimeExpr AC eC dS dM raw x else T11 x
  let S (x : ℕ × CNF ℕ) : ℕ :=
    guardLen x ^ dG + if clauseNetworkBranch k x then clauseSpaceExpr dS bC dM raw x else S11 x
  have hcomp : ComputableInOWithOutput count encIn encNat T S := by
    simpa only [count, T, S, guardLen, clauseTimeExpr, clauseSpaceExpr, encIn,
      Function.comp_def] using (hG.inO).ite hclause h11
  let E0 : ℕ := room k dG dS eC bC dM e11 a11 b11
  let E : ℕ := E0 + 8
  let C : ℕ := max (AC * (128 * (k + 1) + 1)) (C11 + 1)
  let aS := S (0, [])
  have haS : 1 ≤ aS :=
    (Nat.one_le_pow dG _ (by simp [guardLen] : 1 ≤ guardLen (0, []))).trans (Nat.le_add_right _ _)
  refine ⟨count, T, S, C, E, aS, E, hcomp,
    branchCount_eq (fun _ => rfl) (fun _ => rfl) hval11 hcountC,
    fun x hn hv => branchTime_le (P := fun _ => True) (K := 128 * (k + 1))
      (scale := sharpCountingExponent) (fun _ => rfl) (fun _ => rfl) hcountC htime11 rfl rfl
      (fun _ hn => one_le_sharpCountingExponent (by omega))
      (fun _ hn hv _ hbr => sharpClauseQuot hn hv hbr)
      (fun _ hn _ _ _ => sharpParityExp (one_le_sharpCountingExponent (by omega))
        (le_max_right _ _ : C11 + 1 ≤ C))
      (le_max_left _ _) x hn hv trivial,
    fun D => ⟨max (AC * (128 * (k * D + 1) + 1)) (C11 * (D + 3) + 1), fun x hn hv hden =>
      branchTime_le (P := fun x => x.2.length ≤ D * x.1) (K := 128 * (k * D + 1))
        (scale := boundedDensityExponent) (fun _ => rfl) (fun _ => rfl) hcountC htime11 rfl rfl
        (fun _ hn => one_le_boundedDensityExponent hn)
        (fun _ hn hv hden _ => boundedClauseQuot hn hv hden)
        (fun _ hn hv hden hbr => boundedParityExp hn (clog_clog_lt_of_dense hv hden hbr)
          (le_max_right _ _)) (le_max_left _ _) x hn hv hden⟩,
    fun x hv => by
      set L := x.1 + x.2.length + 1
      by_cases h1 : L = 1
      · simp [eq_zero_nil_of_length_eq_one h1, h1, aS]
      · have h2 : 2 ≤ L := by omega
        exact (branchSpace_le (fun _ => rfl) (fun _ => rfl) hcountC hspace11 rfl rfl x hv h2).trans
          (le_mul_of_one_le_left (Nat.zero_le _) haS)⟩

/-- Concrete counts, and the `D = 1` time bound on a one-clause formula. The
`ComputableInOWithOutput`
conjunct is the machine. `n` is the unary declared count. -/
private example :
    ∃ count T S, ComputableInOWithOutput count (encProd encUnary encCNF) encNat T S ∧
      count (20, []) = 2 ^ 20 ∧ count (20, [[]]) = 0 ∧
        count (20, [[(20, true)]]) = 0 ∧
        ∃ e C', (T (20, [[(0, true)]]) : ℝ) ≤ ((20 + 1 + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C' : ℝ) * ((20 : ℝ) / Real.sqrt (Real.log (20 : ℝ)))) := by
  obtain ⟨count, T, S, _, e, _, _, hcomp, hcount, _, hdense, _⟩ :=
    exists_theorem11Counter_boundedDensity 2
  obtain ⟨C', hC'⟩ := hdense 1
  refine ⟨count, T, S, hcomp, ?_, ?_, ?_, e, C', ?_⟩
  · have hv : validDeclaredInput 2 20 ([] : CNF ℕ) = true := by decide
    rw [hcount (20, [])]
    simp [hv, modelCountOn_nil, Finset.card_range]
  · have hv : validDeclaredInput 2 20 ([[]] : CNF ℕ) = true := by decide
    rw [hcount (20, [[]])]
    simp [hv, modelCountOn_eq_zero_of_nil_mem (by simp : [] ∈ ([[]] : CNF ℕ))]
  · have hv : validDeclaredInput 2 20 ([[(20, true)]] : CNF ℕ) = false := by decide
    rw [hcount (20, [[(20, true)]])]
    simp [hv]
  · have hv : validDeclaredInput 2 20 ([[(0, true)]] : CNF ℕ) = true := by decide
    have hden := hC' (20, [[(0, true)]]) (by decide) hv (by decide)
    dsimp only [List.length_cons, List.length_nil] at hden
    have hcmp := (div_sqrt_log_le_two_mul_boundedDensityExponent (by decide : 20 ≤ 20)).1
    push_cast at hcmp
    exact hden.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)) (by positivity)

end Cslib.Complexity.Theorem11BoundedDensity
