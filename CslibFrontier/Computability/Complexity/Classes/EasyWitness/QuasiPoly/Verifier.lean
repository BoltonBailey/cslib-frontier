/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.ExactLengthVerifier
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicTime
import CslibFrontier.Computability.Complexity.Problems.NEXPBoundedAcceptance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Verifiers with quasi-polynomially long witnesses: membership in `NQuasiP`

A verifier for a language in `NQuasiP = ⋃ₖ NTIME (2 ^ (log₂ n + 1) ^ k)`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`) is a verifier with witnesses of an exact
computable length (`Cslib.Complexity.EasyWitness.ExactLengthVerifier`) whose witness length is at
most `2 ^ O((log |x|) ^ k)` and which runs in time `2 ^ O((log |x|) ^ k)` on witnesses of the
right length. Its language is in `NQuasiP`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier.language_mem_NQuasiP`). This is the
quasi-polynomial analogue of `Cslib.Complexity.EasyWitness.NEVerifier` [MurrayWilliams2018].
We also record the canonical inclusion `NQuasiP ⊆ NE` for arbitrary encodings and the strict
separations `NP ⊊ NQuasiP ⊊ NE` on bit strings [AroraBarak09], [Zak1983].

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPolyVerifier`: a verifier with its bounds.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPolyVerifier.language_mem_NQuasiP`: the language
  is in `NQuasiP`.
* `Cslib.Complexity.EasyWitness.time_le_of_polyTime`: a polynomial time bound is quasi-polynomial
  on witnesses of quasi-polynomial length.
* `Cslib.Complexity.EasyWitness.mem_NQuasiP_of_polyTime`,
  `Cslib.Complexity.EasyWitness.mem_NQuasiP_of_polyTime_mul`: a polynomial-time check of witnesses
  of a polynomial-time computable, quasi-polynomially bounded length defines a language in
  `NQuasiP`.
* `Cslib.Complexity.NQuasiP_subset_NE`: `NQuasiP enc ⊆ NE enc` for every injective binary
  encoding.
* `Cslib.Complexity.NQuasiP_ssubset_NE`, `Cslib.Complexity.NP_ssubset_NQuasiP`: strict
  separations `NP ⊊ NQuasiP ⊊ NE` on bit strings.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [S. Žák, *A Turing machine time hierarchy*][Zak1983]
-/

open Turing Turing.MultiTapeTM

public section

namespace Cslib.Complexity.EasyWitness

/-- **A verifier for a language in `NQuasiP`.** A verifier with witnesses of an exact computable
length, with `witnessLen x < 2 ^ (log₂ |x| + 1) ^ B` for some `B` and
`time (x, y) ≤ C 2 ^ (log₂ |x| + 1) ^ k` on the witnesses `y` of length `witnessLen x`, for some `C`
and `k`. -/
structure QuasiPolyVerifier extends ExactLengthVerifier where
  /-- The witnesses are quasi-polynomially long. -/
  witnessLen_lt : ∃ B, ∀ x, witnessLen x + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) ^ B
  /-- The verifier runs in quasi-polynomial time on witnesses of the right length. -/
  time_le : ∃ C k, ∀ x y, y.length = witnessLen x →
    time (x, y) ≤ C * 2 ^ (Nat.log 2 x.length + 1) ^ k

/-- Guess and verify in time `2 ^ O((log n) ^ k)` when the witness length is within a constant
multiple `C₀` of `2 ^ (log₂ |x| + 1) ^ B`. -/
private theorem language_mem_NQuasiP_of_mul (V : ExactLengthVerifier) {C₀ B C₂ k₂ : ℕ}
    (hB : ∀ x, V.witnessLen x + 1 ≤ C₀ * 2 ^ (Nat.log 2 x.length + 1) ^ B)
    (hT : ∀ x y, y.length = V.witnessLen x →
      V.time (x, y) ≤ C₂ * 2 ^ (Nat.log 2 x.length + 1) ^ k₂) :
    V.language ∈ NQuasiP encBits := by
  obtain ⟨dC, hNTIME⟩ := V.exists_language_mem_NTIME
  refine mem_NQuasiP_iff.mpr ⟨dC + B + k₂ + 1, hNTIME _ (1 + 2 ^ dC + C₀ + C₂) fun w c hc => ?_⟩
  set n := w.length
  set L := Nat.log 2 n + 1
  set P := 2 ^ L ^ (dC + B + k₂ + 1)
  have hL1 : 0 < L := Nat.succ_pos _
  have hk : ∀ e, e ≤ dC + B + k₂ + 1 → 2 ^ L ^ e ≤ P := fun e he =>
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right hL1 he)
  have e1 : n ≤ P :=
    (Nat.lt_pow_succ_log_self one_lt_two n).le.trans <| by
      simpa only [pow_one] using hk 1 (by omega)
  have e2 : (n + 1) ^ dC ≤ 2 ^ dC * P :=
    (pow_succ_le_mul_two_pow_log dC n).trans (Nat.mul_le_mul_left _ (hk (dC + 1) (by omega)))
  have e3 : V.witnessLen w ≤ C₀ * P := by
    have hBw : V.witnessLen w + 1 ≤ C₀ * 2 ^ L ^ B := hB w
    have hmul := Nat.mul_le_mul_left C₀ (hk B (by omega))
    omega
  have e4 : V.time (w, c) ≤ C₂ * P :=
    (hT w c hc).trans (Nat.mul_le_mul_left _ (hk k₂ (by omega)))
  change n + ((n + 1) ^ dC + V.witnessLen w) + V.time (w, c) ≤
    (1 + 2 ^ dC + C₀ + C₂) * P + (1 + 2 ^ dC + C₀ + C₂)
  clear_value P
  calc n + ((n + 1) ^ dC + V.witnessLen w) + V.time (w, c)
      ≤ P + (2 ^ dC * P + C₀ * P) + C₂ * P := by omega
    _ = (1 + 2 ^ dC + C₀ + C₂) * P := by ring
    _ ≤ _ := Nat.le_add_right _ _

namespace QuasiPolyVerifier

variable (V : QuasiPolyVerifier)

/-- **Guess and verify in time `2 ^ O((log n) ^ k)`**: the language of a verifier is in
`NQuasiP`. -/
theorem language_mem_NQuasiP : V.language ∈ NQuasiP encBits := by
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  obtain ⟨C₂, k₂, hT⟩ := V.time_le
  exact language_mem_NQuasiP_of_mul V.toExactLengthVerifier (C₀ := 1)
    (fun x => by simpa only [one_mul] using hB x) hT

end QuasiPolyVerifier

/-- `d L ^ m ≤ L ^ (m + d) + d` for `L ≥ 1`: a constant factor in an exponent `L ^ m` costs a
larger exponent and a constant factor in front. -/
private theorem mul_pow_le_pow_add {L : ℕ} (hL : 1 ≤ L) (d m : ℕ) :
    d * L ^ m ≤ L ^ (m + d) + d := by
  rcases hL.eq_or_lt with rfl | hL
  · simp
  · have : d ≤ L ^ d := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hL d)
    rw [pow_add]
    nlinarith [Nat.one_le_pow m L (by omega)]

/-- A polynomial time bound is quasi-polynomial on witnesses of length within `C₀` times
`2 ^ (log₂ |x| + 1) ^ B`. -/
private theorem time_le_of_polyTime_mul {witnessLen : List Bool → ℕ} {C₀ B : ℕ}
    (hB : ∀ x, witnessLen x + 1 ≤ C₀ * 2 ^ (Nat.log 2 x.length + 1) ^ B)
    {T : List Bool × List Bool → ℕ} {C d : ℕ}
    (hT : ∀ a, T a ≤ C * ((encProd encBits encBits a).length + 1) ^ d) {x y : List Bool}
    (hy : y.length = witnessLen x) :
    T (x, y) ≤ C * (2 * (2 + C₀)) ^ d * 2 ^ (Nat.log 2 x.length + 1) ^ (B + 1 + d) := by
  set L := Nat.log 2 x.length + 1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  set M := 2 ^ L ^ (B + 1)
  have hx : x.length + 1 ≤ M :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two _).trans_le
      (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) L))
  have hy' : y.length + 1 ≤ C₀ * M := by
    rw [hy]
    exact (hB x).trans
      (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right hL (by omega))))
  have hlen : (encProd encBits encBits (x, y)).length + 1 ≤ (2 + C₀) * M := by
    have hsum : (encProd encBits encBits (x, y)).length + 1 ≤ 2 * M + C₀ * M := by enc_len
    rwa [← Nat.add_mul] at hsum
  have hM : M ^ d ≤ 2 ^ d * 2 ^ L ^ (B + 1 + d) := by
    rw [← pow_mul, ← pow_add, mul_comm]
    exact Nat.pow_le_pow_right two_pos ((mul_pow_le_pow_add hL d _).trans (by omega))
  calc T (x, y) ≤ C * ((encProd encBits encBits (x, y)).length + 1) ^ d := hT _
    _ ≤ C * ((2 + C₀) * M) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen d)
    _ = C * (2 + C₀) ^ d * M ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ C * (2 + C₀) ^ d * (2 ^ d * 2 ^ L ^ (B + 1 + d)) := Nat.mul_le_mul_left _ hM
    _ = C * (2 * (2 + C₀)) ^ d * 2 ^ L ^ (B + 1 + d) := by rw [mul_pow]; ring

/-- **A polynomial time bound is quasi-polynomial on quasi-polynomially long witnesses.** If
`T (x, y) ≤ C (|⟨x, y⟩| + 1) ^ d` and `witnessLen x < 2 ^ (log₂ |x| + 1) ^ B`, then
`T (x, y) ≤ C 6 ^ d 2 ^ (log₂ |x| + 1) ^ (B + 1 + d)` on the witnesses `y` of length
`witnessLen x`. -/
theorem time_le_of_polyTime {witnessLen : List Bool → ℕ} {B : ℕ}
    (hB : ∀ x, witnessLen x + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) ^ B)
    {T : List Bool × List Bool → ℕ} {C d : ℕ}
    (hT : ∀ a, T a ≤ C * ((encProd encBits encBits a).length + 1) ^ d) {x y : List Bool}
    (hy : y.length = witnessLen x) :
    T (x, y) ≤ C * 6 ^ d * 2 ^ (Nat.log 2 x.length + 1) ^ (B + 1 + d) :=
  time_le_of_polyTime_mul (C₀ := 1) (fun x => by simpa only [one_mul] using hB x) hT hy

/-- **Polynomial-time checks of quasi-polynomially long witnesses (with constant factor `C₀`).**
The words `x` with a witness of length `witnessLen x` accepted by `verify` form a language in
`NQuasiP` when `witnessLen` and `verify` are polynomial-time and
`witnessLen x + 1 ≤ C₀ * 2 ^ (log₂ |x| + 1) ^ B`. -/
theorem mem_NQuasiP_of_polyTime_mul {witnessLen : List Bool → ℕ}
    {verify : List Bool × List Bool → Bool} (hℓ : ComputableInPolyTime witnessLen encBits encNat)
    (hv : ComputableInPolyTime verify (encProd encBits encBits) encBool) {C₀ B : ℕ}
    (hB : ∀ x, witnessLen x + 1 ≤ C₀ * 2 ^ (Nat.log 2 x.length + 1) ^ B) :
    {x | ∃ y : List Bool, y.length = witnessLen x ∧ verify (x, y) = true} ∈ NQuasiP encBits := by
  obtain ⟨T, S, hTp, -, hO⟩ := hv.exists_computableInO
  obtain ⟨C, d, hT⟩ := hTp.exists_le
  let V : ExactLengthVerifier := ⟨witnessLen, verify, T, S, hℓ, hO⟩
  have hmem := language_mem_NQuasiP_of_mul V hB (fun _ _ => time_le_of_polyTime_mul hB hT)
  convert hmem using 1
  ext x
  exact (V.mem_language_iff x).symm

/-- **Polynomial-time checks of quasi-polynomially long witnesses.** The words `x` with a witness
of length `witnessLen x` accepted by `verify` form a language in `NQuasiP` when `witnessLen` and
`verify` are polynomial-time and `witnessLen x < 2 ^ (log₂ |x| + 1) ^ B` for some `B`. -/
theorem mem_NQuasiP_of_polyTime {witnessLen : List Bool → ℕ}
    {verify : List Bool × List Bool → Bool} (hℓ : ComputableInPolyTime witnessLen encBits encNat)
    (hv : ComputableInPolyTime verify (encProd encBits encBits) encBool) {B : ℕ}
    (hB : ∀ x, witnessLen x + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) ^ B) :
    {x | ∃ y : List Bool, y.length = witnessLen x ∧ verify (x, y) = true} ∈ NQuasiP encBits :=
  mem_NQuasiP_of_polyTime_mul hℓ hv (C₀ := 1) (fun x => by simpa only [one_mul] using hB x)

end Cslib.Complexity.EasyWitness

namespace Cslib.Complexity

open Filter _root_.Turing.MultiTapeTM.Universal

/-! ### `NQuasiP` inclusion in `NE` and separations `NP ⊊ NQuasiP ⊊ NE` -/

private theorem NQuasiP_subset_NTIME_two_pow {α : Type*} {enc : α ↪ List Bool} :
    NQuasiP enc ⊆ NTIME enc fun n => 2 ^ (1 * n) := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_NQuasiP_iff.mp hA
  refine NTIME_mono_of_eventually_le ?_ hk
  filter_upwards [(Nat.tendsto_log_atTop one_lt_two).eventually
      (Nat.eventually_mul_add_one_pow_le_pow 1 k one_lt_two),
    eventually_ge_atTop 1] with n hn h1
  rw [one_mul] at hn ⊢
  exact Nat.pow_le_pow_right two_pos (hn.trans (Nat.pow_log_le_self 2 (by omega)))

/-- **`NQuasiP ⊆ NE`**: every quasi-polynomial exponent `(log₂ n + 1) ^ k` is eventually linear,
so nondeterministic quasi-polynomial time is contained in `NE`. -/
theorem NQuasiP_subset_NE {α : Type*} {enc : α ↪ List Bool} : NQuasiP enc ⊆ NE enc := fun _ hA =>
  mem_NE_iff.mpr ⟨1, NQuasiP_subset_NTIME_two_pow hA⟩

/-- **`NQuasiP ⊊ NE`**: nondeterministic quasi-polynomial time is strictly contained in
nondeterministic linear exponential time on bit strings, since `NQuasiP ⊆ NTIME (2 ^ (1 * n))`
while `Cslib.Complexity.exists_mem_NE_notMem_NTIME_two_pow` separates `NE` from
`NTIME (2 ^ (1 * n))`. -/
theorem NQuasiP_ssubset_NE : NQuasiP encBits ⊂ NE encBits :=
  NQuasiP_subset_NE.ssubset_of_ne fun h => by
    obtain ⟨H, hH_NE, hH_not⟩ := exists_mem_NE_notMem_NTIME_two_pow 1
    exact hH_not (NQuasiP_subset_NTIME_two_pow (h.symm.subset hH_NE))

/-- Degree-uniform fixed-prefix pullback of `NP` into polynomial `NTIME`: for any `U ∈ NP`, a
single exponent `E` depending only on `U` puts `(pre ++ ·) ⁻¹' U` into `NTIME ((n + 1) ^ E)` for
every fixed prefix `pre : List Bool`. -/
private theorem exists_degree_preimage_append_mem_NTIME {U : Set (List Bool)}
    (hU : U ∈ NP encBits) :
    ∃ E : ℕ, ∀ pre : List Bool,
      (fun x : List Bool => pre ++ x) ⁻¹' U ∈ NTIME encBits fun n => (n + 1) ^ E := by
  obtain ⟨p, V, hV, hVer⟩ := mem_NP.mp hU
  obtain ⟨dV, _, hV_deg⟩ := hV.exists_degree
  obtain ⟨dP, _, hP_deg⟩ := (ComputableInPolyTime.unary_eval p).exists_degree
  obtain ⟨Cp, dp, hCp⟩ := (PolyBounded.of_polynomiallyBounded id (.polynomial_eval p)).exists_le
  set E := dP + (dV + 2) * (dp + 1) + 2 with hE
  refine ⟨E, fun pre => ?_⟩
  set K := (pre.length + 1) ^ dP + Cp * (pre.length + 1) ^ dp + 2 * pre.length + 4 with hK
  convert setOf_exists_mem_NTIME
    (hP_deg.inO.comp (.bitsLengthUnary' (.bitsAppend' (.const pre) (.of_eq fun _ => rfl))))
    (hV_deg.inO.comp ((ComputableInOWithOutput.bitsAppend' (.const pre) (.fst ..)).prod (.snd ..)))
    (C := 12 + 5 * K + (2 * K) ^ dV) (fun x w hw => ?_) using 1
  · exact Set.ext fun x => hVer (pre ++ x)
  set n := x.length with hn
  set P := (n + 1) ^ (dp + 1)
  set M := (n + 1) ^ E with hM
  have hpow {a b} (h : a ≤ b) : (n + 1) ^ a ≤ (n + 1) ^ b := Nat.pow_le_pow_right (Nat.succ_pos n) h
  have hpow_pre (d) : ((pre ++ x).length + 1) ^ d ≤ (pre.length + 1) ^ d * (n + 1) ^ d :=
    (Nat.pow_le_pow_left (by nlinarith [@List.length_append _ pre x]) d).trans_eq (mul_pow ..)
  have hℓ_bd : ((pre ++ x).length + 1) ^ dP ≤ K * M :=
    (hpow_pre dP).trans (Nat.mul_le_mul (by omega) (hpow (by omega)))
  have hw_P : w.length ≤ K * P :=
    ((hw.trans_le ((hCp _).trans (Nat.mul_le_mul_left _ (hpow_pre dp)))).trans_eq
      (mul_assoc ..).symm).trans (Nat.mul_le_mul (by omega) (hpow (Nat.le_succ dp)))
  have hpreP : 2 * pre.length + 2 * n + 2 ≤ K * P := by
    nlinarith [show 2 * pre.length + 2 ≤ K by omega,
      show n + 1 ≤ P from Nat.le_self_pow (Nat.succ_ne_zero dp) _]
  have hpair : (encProd encBits encBits (pre ++ x, w)).length + 1 ≤ 2 * (K * P) := by
    enc_len [List.length_append]
  have hVdV : ((encProd encBits encBits (pre ++ x, w)).length + 1) ^ dV ≤ (2 * K) ^ dV * M :=
    (Nat.pow_le_pow_left (hpair.trans_eq (mul_assoc ..).symm) dV).trans <| (mul_pow ..).le.trans <|
      Nat.mul_le_mul_left _ ((pow_mul ..).symm.le.trans (hpow (by nlinarith)))
  have hwM : w.length ≤ K * M := hw_P.trans (Nat.mul_le_mul_left _ (hpow (by nlinarith)))
  have hnM : n + 1 ≤ M := Nat.le_self_pow (by omega) _
  simp only [encUnary_apply, List.length_replicate, length_encProd, encBits_apply, ← hn, ← hM,
    Nat.add_mul, Nat.mul_assoc] at hVdV ⊢
  omega

private abbrev encQPUniv : (Desc × ℕ) × List Bool ↪ List Bool :=
  encProd (encProd eDesc encUnary) encBits

private def qpUnivDecoder : Decoder encQPUniv :=
  Decoder.pair (Decoder.pair descDecoder .unary) .bits

private def qpUnivExp (z : List Bool) : ℕ :=
  Nat.size (min (qpUnivDecoder.decode z).1.2 z.length) +
    Nat.size (min (qpUnivDecoder.decode z).2.length z.length) ^ 2

private def qpUnivInstance (z : List Bool) : NEXPBoundedAcceptanceInstance :=
  ⟨(qpUnivDecoder.decode z).1.1, (qpUnivDecoder.decode z).2, 2 ^ qpUnivExp z⟩

private def qpUniv : Set (List Bool) :=
  qpUnivInstance ⁻¹' NEXPBoundedAcceptance

/-- **`NP ⊊ NQuasiP`**: nondeterministic polynomial time is strictly contained in
nondeterministic quasi-polynomial time on bit strings. If `NQuasiP ⊆ NP`, then a universal
quasi-polynomial language in `NQuasiP` has a single polynomial-time verifier of fixed degree `E`,
pulling `lazyDiagonal E` down into `NTIME ((n + 1) ^ E)` and contradicting
`Cslib.Complexity.lazyDiagonal_notMem_NTIME`. -/
theorem NP_ssubset_NQuasiP : NP encBits ⊂ NQuasiP encBits := by
  refine NP_subset_NQuasiP.ssubset_of_ne fun h => ?_
  have hqp : qpUniv ∈ NQuasiP encBits := by
    have _ := qpUnivDecoder.computableInPolyTime
    have hsz {f : List Bool → ℕ} (hf : ComputableInPolyTime f encBits encUnary) :
        ComputableInPolyTime (fun z => Nat.size (min (f z) z.length)) encBits encUnary :=
      .comp .binary_size (.comp .unary_to_binary (.comp .unary_min (hf.prod (by polytime))))
    have _ := hsz (f := fun z => (qpUnivDecoder.decode z).1.2) (by polytime)
    have _ := hsz (f := fun z => (qpUnivDecoder.decode z).2.length) (by polytime)
    have _ : ComputableInPolyTime qpUnivInstance encBits encNEXPBoundedAcceptanceInstance :=
      encNEXPBoundedAcceptanceInstance_mk_polyTime (by polytime) (by polytime)
        (.comp .binary_two_pow (by polytime [qpUnivExp]))
    convert EasyWitness.mem_NQuasiP_of_polyTime_mul
      (witnessLen := fun z => 2 * (qpUnivInstance z).steps + 1)
      (verify := fun q => NEXPBoundedAcceptance.verifier (qpUnivInstance q.1, q.2))
      (by fun_prop) (NEXPBoundedAcceptance.computableInPolyTime_verifier.comp (by polytime))
      (C₀ := 6) (B := 3) (fun z => ?_) using 1
    · exact Set.ext fun z => NEXPBoundedAcceptance.mem_iff_exists_verifier _
    set L := Nat.log 2 z.length + 1
    have hszL (a : ℕ) : Nat.size (min a z.length) ≤ L :=
      Nat.size_le.mpr ((Nat.min_le_right a _).trans_lt (Nat.lt_pow_succ_log_self one_lt_two _))
    have hexp_le : qpUnivExp z ≤ L ^ 3 + 1 := by
      have : qpUnivExp z ≤ L + L ^ 2 := Nat.add_le_add (hszL _) (Nat.pow_le_pow_left (hszL _) 2)
      rcases (show 1 ≤ L from Nat.succ_pos _).eq_or_lt with hL | hL <;> nlinarith
    linarith [show (qpUnivInstance z).steps ≤ 2 * 2 ^ L ^ 3 from
      (Nat.pow_le_pow_right two_pos hexp_le).trans_eq (pow_succ' 2 _),
      Nat.one_le_two_pow (n := L ^ 3)]
  obtain ⟨E, hE⟩ := exists_degree_preimage_append_mem_NTIME (h.symm.subset hqp)
  obtain ⟨m, C, hm⟩ := NEXPBoundedAcceptance.exists_desc_of_mem_NTIME (lazyDiagonal_mem_NTIME E)
  let D : ℕ := 6 * E + 14
  let K : ℕ := 2 ^ (C + 1 + (D + 1) ^ 2)
  have hKsz : C + 1 + (D + 1) ^ 2 ≤ Nat.size K := Nat.le_of_lt (Nat.lt_size.mpr le_rfl)
  let pre : List Bool := encQPUniv ((m, K), [])
  refine lazyDiagonal_notMem_NTIME E ((?_ : lazyDiagonal E = _) ▸ hE pre)
  ext x
  have hpre : pre ++ x = encQPUniv ((m, K), x) := by
    simp only [pre, encQPUniv, encProd_apply, encBits_apply, List.append_nil]
  have hK_le : K ≤ (encQPUniv ((m, K), x)).length := by enc_len [encQPUniv]
  have hx_le : x.length ≤ (encQPUniv ((m, K), x)).length := by enc_len [encQPUniv]
  rw [Set.mem_preimage, hpre, qpUniv, Set.mem_preimage, qpUnivInstance, qpUnivExp,
    qpUnivDecoder.decode_enc, Nat.min_eq_left hK_le, Nat.min_eq_left hx_le]
  refine hm x _ ?_
  set s := Nat.size x.length
  calc C * ((x.length + 1) ^ D + x.length + 1)
      ≤ 2 * C * (x.length + 1) ^ (D + 1) := by
        have := Nat.pow_le_pow_right (show 0 < x.length + 1 by omega) (show D ≤ D + 1 by omega)
        have := Nat.le_self_pow (show D + 1 ≠ 0 by omega) (x.length + 1)
        nlinarith
    _ ≤ 2 ^ (C + 1) * (2 ^ s) ^ (D + 1) := Nat.mul_le_mul
        ((Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le).trans_eq (pow_succ' 2 C).symm)
        (Nat.pow_le_pow_left (Nat.lt_size_self x.length) (D + 1))
    _ = 2 ^ (C + 1 + (D + 1) * s) := by rw [← pow_mul, ← pow_add, mul_comm s (D + 1)]
    _ ≤ 2 ^ (Nat.size K + s ^ 2) := Nat.pow_le_pow_right two_pos
        (by rcases le_total (D + 1) s with hle | hle <;> nlinarith)

end Cslib.Complexity
