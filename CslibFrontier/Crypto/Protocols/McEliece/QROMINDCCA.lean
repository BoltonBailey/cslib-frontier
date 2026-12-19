/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight
public import CslibFrontier.Crypto.Protocols.McEliece.FiniteOW
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Semi-Classical FO-QROM IND-CCA Bridge Step for Finite McEliece (`δ = 0`)

This module records a **concrete finite, uncertified query-complexity bridge step** wrapping any
fixed dual binary code package `code : FiniteCode k r n` (`code.t ≤ n`) into a perfectly correct
(`δ = 0`) `ExplicitCoinPKE` and applying the semi-classical O2H `FO-notbot` QROM IND-CCA bound from
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`, after
[HofheinzHoevelmannsKiltz2017] and [AHU2019].

Because bounded-distance decoding of `code` inverts every fixed-weight error vector
`e ∈ {e : Fin n → ZMod 2 // hammingNorm e = code.t}` with certainty (`mcElieceDecrypt_encrypt`),
the decryption-failure parameter is identically `δ = 0` (`deltaCorrect_mcEliecePKE_zero`), so the
`8 · q · √δ` correctness-loss term vanishes identically in the QROM IND-CCA bound
(`mcEliece_foQrom_advantage_le_semiclassical`).

## Scope and model notes

* **Intermediate uncertified bridge step**: This file is not a full certified Classic McEliece
  endpoint (tracking `#5293`, `#4987`, `#5280`, `#5281`, `#5290`). It models fixed-code key
  masking `(S, P) ← GL(k, F₂) × Sₙ`, public key `S · code.G · P`, deterministic encryption
  `m ᵥ* pk + e` using fixed-weight error coins `hammingNorm e = code.t`, and bounded-distance
  decryption `mcElieceDecrypt S.val P code.decode` (without Goppa-code sampling, Niederreiter
  encodings, or asymptotic syndrome-decoding hardness).
* **Adversary model**: As in `FujisakiOkamoto.QROMTight`, `A : FOQromAdversary` is a
  query-bounded sequential unitary QROM algorithm with coherent post-challenge access to
  `(G, H, Decaps_≠c*)`. Every theorem is an exact concrete finite inequality in canonical
  `Game.advantage` (`ℝ≥0`) spelling with no PPT or quantum-circuit runtime certificate.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.McElieceError`: fixed-weight binary error-vector coin space.
* `Cslib.Crypto.Protocols.McEliece.mcEliecePKE`: explicit-coin McEliece PKE over `FiniteCode`.
* `Cslib.Crypto.Protocols.McEliece.mcElieceFOScheme`: implicit-rejection `FO-notbot` KEM over
  `mcEliecePKE`.

## Main results

* `Cslib.Crypto.Protocols.McEliece.deltaCorrect_mcEliecePKE_zero`: exact zero-failure correctness
  (`DeltaCorrect 0`).
* `Cslib.Crypto.Protocols.McEliece.mcEliece_foQrom_advantage_le_semiclassical`: zero-failure
  FO-QROM IND-CCA bound `Adv ≤ 4 · q / √(2^k) + 2 · √(q · foQromFindProb)`.
* `Cslib.Crypto.Protocols.McEliece.mcEliece_foQrom_advantage_le_keylessCpa`: concrete exact
  keyless IND-CPA bridge step.

## References

* After [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], §§3.1–3.2.2.
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM Cslib.Probability
open scoped NNReal

/-- Fixed-weight binary error vectors `{e : Fin n → ZMod 2 // hammingNorm e = t}` serving as the
explicit encryption coin space for Classic McEliece. -/
abbrev McElieceError (n t : ℕ) : Type :=
  {e : Fin n → ZMod 2 // hammingNorm e = t}

/-- Explicit canonical weight-`t` error vector whenever `t ≤ n`, witnessing `Nonempty`. -/
theorem nonempty_mcElieceError {n t : ℕ} (ht : t ≤ n) : Nonempty (McElieceError n t) := by
  refine ⟨⟨fun i => if i.val < t then 1 else 0, ?_⟩⟩
  have hcard : (Finset.univ.filter fun i : Fin n => i.val < t).card = t := by
    have hbij : (Finset.univ.filter fun i : Fin n => i.val < t).card = (Finset.range t).card :=
      Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (by simpa using hi))
        (fun _ _ _ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, (Finset.mem_range.mp hj).trans_le ht⟩,
          by simp [Finset.mem_range.mp hj], rfl⟩)
    simpa using hbij
  have hnorm : hammingNorm (fun i : Fin n => if i.val < t then (1 : ZMod 2) else 0) =
      (Finset.univ.filter fun i : Fin n => i.val < t).card := by
    simp only [hammingNorm]
    congr 1
    ext i
    by_cases hi : i.val < t <;> simp [hi]
  rw [hnorm, hcard]

/-- Public key type for finite McEliece: masked generator matrix `G' : F₂^{k × n}`. -/
abbrev McEliecePK (k n : ℕ) : Type := Matrix (Fin k) (Fin n) (ZMod 2)

/-- Secret key type for finite McEliece: invertible scrambler and coordinate permutation
`(S, P) : GL(k, F₂) × Sₙ`. -/
abbrev McElieceSK (k n : ℕ) : Type := GL (Fin k) (ZMod 2) × Equiv.Perm (Fin n)

/-- Explicit-coin Classic McEliece PKE instantiated over `code : FiniteCode k r n`
(`code.t ≤ n`). -/
@[expose] noncomputable def mcEliecePKE {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) :
    ExplicitCoinPKE (McEliecePK k n) (McElieceSK k n) (Fin k → ZMod 2)
      (McElieceError n code.t) (Fin n → ZMod 2) where
  keyGen :=
    letI : Nonempty (McElieceSK k n) := ⟨(1, 1)⟩
    do
      let sk ← ProbComp.uniform (McElieceSK k n)
      return (mcEliecePubKey sk.1.val code.G sk.2, sk)
  sampleCoins :=
    letI : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
    ProbComp.uniform (McElieceError n code.t)
  encDet pk m e := mcElieceEncrypt pk m e.val
  dec sk c := mcElieceDecrypt sk.1.val sk.2 code.decode c

/-- Implicit-rejection `FO-notbot` KEM over `mcEliecePKE code ht` with uniform messages
`Fin k → ZMod 2` and uniform shared keys `K`. -/
@[expose] noncomputable def mcElieceFOScheme {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (McEliecePK k n) (McElieceSK k n) (Fin k → ZMod 2)
      (McElieceError n code.t) (Fin n → ZMod 2) K where
  pke := mcEliecePKE code ht
  sampleMsg := ProbComp.uniform (Fin k → ZMod 2)
  sampleKey := ProbComp.uniform K

/-- **Perfect (`δ = 0`) correctness of `mcEliecePKE`**: every supported key pair `(pk, (S, P))`,
message `m`, and fixed-weight error coin `e` decrypts deterministically to `some m`, yielding
`ExplicitCoinPKE.DeltaCorrect 0`. -/
theorem deltaCorrect_mcEliecePKE_zero {k r n : ℕ} (code : FiniteCode k r n) (ht : code.t ≤ n) :
    (mcEliecePKE code ht).DeltaCorrect 0 := by
  refine ExplicitCoinPKE.deltaCorrect_zero_of_perfect (mcEliecePKE code ht)
    fun pk sk hsupp m e _ => ?_
  dsimp only [mcEliecePKE] at hsupp ⊢
  supp_cases hsupp
  exact mcElieceDecrypt_encrypt ((Matrix.isUnit_iff_isUnit_det sk.1.val).mp sk.1.isUnit)
    code.hdec e.property.le

/-- **Concrete Finite McEliece FO-QROM IND-CCA Bridge Step (zero decryption-failure loss)**
(after [HofheinzHoevelmannsKiltz2017], [AHU2019]; uncertified fixed-code step, tracking `#5293`):
for any `code : FiniteCode k r n` (`code.t ≤ n`), any `q`-query quantum IND-CCA adversary `A` with
coherent `(G, H, Decaps_≠c*)` oracle access satisfies
`Adv^{FO-QROM}(A) ≤ 4 · q / √(2^k) + 2 · √(q · foQromFindProb)` with **zero** `δ`-correctness
penalty. -/
theorem mcEliece_foQrom_advantage_le_semiclassical {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (McElieceError n code.t) K →
      (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (McEliecePK k n) (Fin k → ZMod 2) (Fin n → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (mcElieceFOScheme code ht K) step A)
      (foQromIdealGame (mcElieceFOScheme code ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ k) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (mcElieceFOScheme code ht K) step A) := by
  have hbound := advantage_foQrom_le_semiclassical (mcElieceFOScheme code ht K)
    (by simp [mcElieceFOScheme]) (deltaCorrect_mcEliecePKE_zero code ht) step A
  simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.sqrt_zero, mul_zero, add_zero] using hbound

/-- **Classic McEliece FO-QROM IND-CCA bound via exact keyless IND-CPA game** (`δ = 0`, zero
discretization loss). -/
theorem mcEliece_foQrom_advantage_le_keylessCpa {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (McElieceError n code.t) K →
      (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (McEliecePK k n) (Fin k → ZMod 2) (Fin n → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (mcElieceFOScheme code ht K) step A)
      (foQromIdealGame (mcElieceFOScheme code ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ k) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          (Game.advantage
            (foQromKeylessCpaGame (mcElieceFOScheme code ht K) step A true)
            (foQromKeylessCpaGame (mcElieceFOScheme code ht K) step A false) : ℝ) +
          4 * (A.queryBound : ℝ) / ((2 : ℝ) ^ k))) := by
  have hfo := mcEliece_foQrom_advantage_le_semiclassical code ht step A
  have hcpa := foQromFindProb_le_keylessCpaGame_advantage (mcElieceFOScheme code ht K)
    (by simp [mcElieceFOScheme]) step A
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hcpa
  refine hfo.trans ?_
  gcongr

private def repetitionCode3 : FiniteCode 1 2 3 where
  G := !![1, 1, 1]
  H := !![1, 1, 0; 1, 0, 1]
  t := 1
  decode v := some (fun _ => if 2 ≤ hammingNorm v then 1 else 0)
  synDecode s :=
    if s = ![0, 0] then some ![0, 0, 0]
    else if s = ![1, 1] then some ![1, 0, 0]
    else if s = ![1, 0] then some ![0, 1, 0]
    else if s = ![0, 1] then some ![0, 0, 1]
    else none
  orth := by decide
  rankH := by
    have hli :
        LinearIndependent (ZMod 2) (fun i : Fin 2 => (!![(1 : ZMod 2), 1, 0; 1, 0, 1]) i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 : c 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hc 1
      have h2 : c 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hc 2
      intro i; fin_cases i <;> assumption
    simpa using hli.rank_matrix
  dim_add := rfl
  hdec := by
    intro m e he
    have : ∀ (m : Fin 1 → ZMod 2) (e : Fin 3 → ZMod 2), hammingNorm e ≤ 1 →
        (some fun _ : Fin 1 =>
          if 2 ≤ hammingNorm (Matrix.vecMul m !![(1 : ZMod 2), 1, 1] + e) then (1 : ZMod 2)
          else 0) = some m := by decide
    exact this m e he
  hsyn := by
    intro e he
    have he' : e = ![e 0, e 1, e 2] := by ext i; fin_cases i <;> rfl
    rw [he'] at he ⊢
    generalize e 0 = a at he ⊢; generalize e 1 = b at he ⊢; generalize e 2 = c at he ⊢
    rw [Cslib.Code.syndrome_eq]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> revert he <;> decide

/-- Inline `q = 1` non-vacuity check instantiating `mcEliece_foQrom_advantage_le_keylessCpa`
(`δ = 0`) on the `[3, 1, 3]` binary repetition code `repetitionCode3`. -/
private example :
    let step : FOQromResp (McElieceError 3 repetitionCode3.t) Bool →
        (EuclideanSpace ℂ Unit ≃ₗᵢ[ℂ] EuclideanSpace ℂ Unit) :=
      fun _ => LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Unit)
    let A : FOQromAdversary (McEliecePK 1 3) (Fin 1 → ZMod 2) (Fin 3 → ZMod 2) Unit Unit Bool :=
      { alg := fun _ =>
          { queries := 1
            init := ket (FOQromQuery.hashG 0, (), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun _ => {(FOQromQuery.hashG 0, (), ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    (Game.advantage
      (foQromRealGame (mcElieceFOScheme repetitionCode3 (by decide) Bool) step A)
      (foQromIdealGame (mcElieceFOScheme repetitionCode3 (by decide) Bool) step A) : ℝ) ≤
      4 * (1 : ℝ) / Real.sqrt ((2 : ℝ) ^ (1 : ℕ)) +
        2 * Real.sqrt ((1 : ℝ) * (
          (Game.advantage
            (foQromKeylessCpaGame (mcElieceFOScheme repetitionCode3 (by decide) Bool) step A true)
            (foQromKeylessCpaGame (mcElieceFOScheme repetitionCode3 (by decide) Bool) step A
              false) : ℝ) +
          4 * (1 : ℝ) / ((2 : ℝ) ^ (1 : ℕ)))) := by
  intro step A
  simpa only [A, Nat.cast_one] using
    mcEliece_foQrom_advantage_le_keylessCpa repetitionCode3 (by decide) step A

end Cslib.Crypto.Protocols.McEliece
