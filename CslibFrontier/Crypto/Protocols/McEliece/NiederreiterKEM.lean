/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight
public import CslibFrontier.Crypto.Protocols.McEliece.Goppa.FiniteCode
public import CslibFrontier.Crypto.Protocols.McEliece.QROMINDCCA
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Semi-Classical FO-QROM IND-CCA Bridge Step for Finite Niederreiter (`δ = 0`)

This module records a **concrete finite, uncertified query-complexity bridge step** wrapping any
fixed dual binary code package `code : FiniteCode k r n` (`code.t ≤ n`) into the deterministic
zero-failure Niederreiter `ExplicitCoinPKE` (`e ↦ H' *ᵥ e` over `McElieceError n code.t`) and
applying the semi-classical O2H `FO-notbot` QROM IND-CCA bound from
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`, after
[HofheinzHoevelmannsKiltz2017] and [AHU2019]:

1. **Exact message-space cardinality (`card_mcElieceError`)**: `Fintype.card (McElieceError n t) =
   n.choose t` (via `Cslib.Code.card_filter_hammingDist_eq_choose_mul_pow`).
2. **Deterministic Niederreiter `ExplicitCoinPKE` and `δ = 0` correctness (`niederreiterPKE`,
   `niederreiterFOScheme`, `deltaCorrect_niederreiterPKE_zero`)**: every supported masked key pair
   `(M * H * P, (M, P))` and fixed-weight error `e : McElieceError n code.t` decrypts
   deterministically to `some e` via `niederreiterDecrypt_isSyndromeDecoder`, giving
   `ExplicitCoinPKE.DeltaCorrect 0`.
3. **Concrete finite FO-QROM IND-CCA bridge steps (`niederreiter_foQrom_advantage_le_semiclassical`,
   `niederreiter_foQrom_advantage_le_keylessCpa`, `goppaNiederreiterFOScheme`,
   `goppaNiederreiter_foQrom_advantage_le_semiclassical`)**: applies
   `FujisakiOkamoto.QROM.advantage_foQrom_le_semiclassical` with `δ = 0`, yielding
   `Adv^{FO-QROM}(A) ≤ 4 * q / √(n.choose t) + 2 * √(q * foQromFindProb)` with zero
   decryption-failure penalty, and instantiates it directly on any binary irreducible Goppa code
   `(L, g)` over a perfect characteristic-`2` field.
4. **Defensive attack witnesses (`niederreiter_unmasked_inversion`,
   `niederreiterPKE_indCpa_advantage_one`)**: an unmasked parity-check matrix `pk = code.H` is
   deterministically inverted by `code.synDecode` on every weight-`t` error, and deterministic
   `niederreiterPKE` has IND-CPA advantage `1` whenever two distinct weight-`t` errors exist
   (confirming that FO randomization is load-bearing for IND-CCA security).

## Scope and model notes

* **Intermediate uncertified bridge step** (tracking `#5293`, `#4987`, `#5280`): as in
  `CslibFrontier.Crypto.Protocols.McEliece.QROMINDCCA`, `niederreiterPKE` masks a fixed
  `FiniteCode` with `(M, P)` rather than sampling a fresh secret Goppa code per key; `A` is a
  query-bounded sequential unitary QROM algorithm with no quantum-circuit or PPT runtime
  certificate; and no asymptotic syndrome-decoding or Goppa-indistinguishability hardness
  assumption is invoked.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.NiederreiterPK`, `.NiederreiterSK`: masked parity-check public
  and secret key types.
* `Cslib.Crypto.Protocols.McEliece.niederreiterPKE`: deterministic explicit-coin Niederreiter PKE.
* `Cslib.Crypto.Protocols.McEliece.niederreiterFOScheme`: implicit-rejection `FO-notbot` KEM over
  `niederreiterPKE`.
* `Cslib.Crypto.Protocols.McEliece.goppaNiederreiterFOScheme`: `niederreiterFOScheme` instantiated
  directly from any binary irreducible Goppa code `(L, g)`.

## Main results

* `Cslib.Crypto.Protocols.McEliece.card_mcElieceError`:
  `Fintype.card (McElieceError n t) = n.choose t`.
* `Cslib.Crypto.Protocols.McEliece.deltaCorrect_niederreiterPKE_zero`: exact `DeltaCorrect 0`.
* `Cslib.Crypto.Protocols.McEliece.niederreiter_foQrom_advantage_le_semiclassical`,
  `.niederreiter_foQrom_advantage_le_keylessCpa`: concrete finite zero-failure FO-QROM IND-CCA
  bridge steps.
* `Cslib.Crypto.Protocols.McEliece.goppaNiederreiter_foQrom_advantage_le_semiclassical`:
  concrete finite binary irreducible Goppa Niederreiter FO-QROM bridge step.
* `Cslib.Crypto.Protocols.McEliece.niederreiter_unmasked_inversion`,
  `.niederreiterPKE_indCpa_advantage_one`: unmasked-syndrome and deterministic-PKE attack witnesses.

## References

* After [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], §§3.1–3.2.2.
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM Cslib.Crypto.QROM Cslib.Probability
open Cslib.Crypto.Protocols.McEliece.Goppa
open scoped NNReal

/-! ### 1. Exact cardinality of fixed-weight binary error vectors -/

/-- The message space `McElieceError n t` has exact cardinality `n.choose t`. -/
@[simp]
theorem card_mcElieceError (n t : ℕ) : Fintype.card (McElieceError n t) = n.choose t := by
  have h := Cslib.Code.card_filter_hammingDist_eq_choose_mul_pow
    (β := fun _ : Fin n => ZMod 2) (q := 2) (fun _ => ZMod.card 2) 0 t
  simp only [hammingDist_zero_left, Fintype.card_fin, Nat.add_one_sub_one, one_pow, mul_one] at h
  rw [Fintype.card_subtype, h]

/-! ### 2. Deterministic Niederreiter `ExplicitCoinPKE` and `FO-notbot` KEM -/

/-- Public key type for finite Niederreiter: masked parity-check matrix `H' : F₂^{r × n}`. -/
abbrev NiederreiterPK (r n : ℕ) : Type := Matrix (Fin r) (Fin n) (ZMod 2)

/-- Secret key type for finite Niederreiter: invertible syndrome scrambler and coordinate
permutation `(M, P) : GL(r, F₂) × Sₙ`. -/
abbrev NiederreiterSK (r n : ℕ) : Type := GL (Fin r) (ZMod 2) × Equiv.Perm (Fin n)

/-- Deterministic explicit-coin Niederreiter PKE over `code : FiniteCode k r n`.
Encryption maps a fixed-weight error vector `e : McElieceError n code.t` deterministically to its
syndrome `Cslib.Code.syndrome pk e.val`, and decryption verifies exact weight `code.t`. -/
@[expose] noncomputable def niederreiterPKE {k r n : ℕ} (code : FiniteCode k r n) :
    ExplicitCoinPKE (NiederreiterPK r n) (NiederreiterSK r n) (McElieceError n code.t)
      Unit (Fin r → ZMod 2) where
  keyGen :=
    letI : Nonempty (NiederreiterSK r n) := ⟨(1, 1)⟩
    do
      let sk ← ProbComp.uniform (NiederreiterSK r n)
      return (niederreiterPubKey sk.fst.val code.H sk.snd, sk)
  sampleCoins := pure ()
  encDet pk e _ := Cslib.Code.syndrome pk e.val
  dec sk s :=
    (niederreiterDecrypt sk.fst.val sk.snd code.synDecode s).bind fun e =>
      if h : hammingNorm e = code.t then some ⟨e, h⟩ else none

/-- Implicit-rejection `FO-notbot` KEM over `niederreiterPKE code` with uniform weight-`t`
messages `McElieceError n code.t` and uniform shared keys `K`. -/
@[expose] noncomputable def niederreiterFOScheme {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (NiederreiterPK r n) (NiederreiterSK r n) (McElieceError n code.t)
      Unit (Fin r → ZMod 2) K where
  pke := niederreiterPKE code
  sampleMsg :=
    letI : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
    ProbComp.uniform (McElieceError n code.t)
  sampleKey := ProbComp.uniform K

/-- Perfect (`δ = 0`) correctness of `niederreiterPKE`: every supported masked parity-check key
pair `(M * H * P, (M, P))` and weight-`t` plaintext `e` decrypts deterministically to `some e`,
giving `ExplicitCoinPKE.DeltaCorrect 0`. -/
theorem deltaCorrect_niederreiterPKE_zero {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) :
    letI : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
    (niederreiterPKE code).DeltaCorrect 0 := by
  let : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
  refine ExplicitCoinPKE.deltaCorrect_zero_of_perfect (niederreiterPKE code)
    fun pk sk hsupp e _ _ => ?_
  dsimp only [niederreiterPKE] at hsupp ⊢
  supp_cases hsupp
  have hM : IsUnit sk.fst.val.det := (Matrix.isUnit_iff_isUnit_det sk.fst.val).mp sk.fst.isUnit
  have hdec := niederreiterDecrypt_isSyndromeDecoder (P := sk.snd) hM code.hsyn e.val e.property.le
  rw [hdec, Option.bind_some, dite_eq_left e.property]

/-- Concrete finite Niederreiter FO-QROM IND-CCA bridge step (zero decryption-failure loss;
uncertified fixed-code query-complexity step, after [HofheinzHoevelmannsKiltz2017] and [AHU2019];
tracking `#5293`): for any `code : FiniteCode k r n` (`code.t ≤ n`), any `q`-query quantum
IND-CCA adversary `A` with coherent `(G, H, Decaps_≠c*)` oracle access satisfies
`Adv^{FO-QROM}(A) ≤ 4 * q / √(n.choose code.t) + 2 * √(q * foQromFindProb)`. -/
theorem niederreiter_foQrom_advantage_le_semiclassical {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp Unit K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (NiederreiterPK r n) (McElieceError n code.t) (Fin r → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (niederreiterFOScheme code ht K) step A)
      (foQromIdealGame (niederreiterFOScheme code ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (n.choose code.t : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (niederreiterFOScheme code ht K) step A) := by
  let : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
  have hbound := advantage_foQrom_le_semiclassical (niederreiterFOScheme code ht K)
    (by simp only [niederreiterFOScheme, ProbComp.eval_uniform])
    (deltaCorrect_niederreiterPKE_zero code ht) step A
  simpa only [card_mcElieceError, Real.sqrt_zero, mul_zero, add_zero] using hbound

/-- Concrete finite Niederreiter FO-QROM IND-CCA bridge step via the exact keyless IND-CPA game
(`δ = 0`, zero discretization loss; uncertified fixed-code step, tracking `#5293`). -/
theorem niederreiter_foQrom_advantage_le_keylessCpa {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp Unit K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (NiederreiterPK r n) (McElieceError n code.t) (Fin r → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (niederreiterFOScheme code ht K) step A)
      (foQromIdealGame (niederreiterFOScheme code ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (n.choose code.t : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          (Game.advantage
            (foQromKeylessCpaGame (niederreiterFOScheme code ht K) step A true)
            (foQromKeylessCpaGame (niederreiterFOScheme code ht K) step A false) : ℝ) +
          4 * (A.queryBound : ℝ) / (n.choose code.t : ℝ))) := by
  let : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
  have hfo := niederreiter_foQrom_advantage_le_semiclassical code ht step A
  have hcpa := foQromFindProb_le_keylessCpaGame_advantage (niederreiterFOScheme code ht K)
    (by simp only [niederreiterFOScheme, ProbComp.eval_uniform]) step A
  rw [card_mcElieceError] at hcpa
  refine hfo.trans ?_
  gcongr

/-! ### 3. Binary irreducible Goppa instantiation -/

/-- Implicit-rejection `FO-notbot` Niederreiter KEM instantiated directly from a binary
irreducible Goppa code `(L, g)` over a perfect characteristic-`2` field `F`. -/
@[expose] noncomputable def goppaNiederreiterFOScheme {F : Type*} [Field F] [PerfectField F]
    [CharP F 2] {n : ℕ} (P : GoppaParams F n) (hirr : Irreducible P.poly)
    (ht : P.poly.natDegree ≤ n) (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (NiederreiterPK (goppaCodim P) n) (NiederreiterSK (goppaCodim P) n)
      (McElieceError n P.poly.natDegree) Unit (Fin (goppaCodim P) → ZMod 2) K :=
  niederreiterFOScheme (goppaFiniteCodeOfIrreducible P hirr) ht K

/-- Concrete finite binary irreducible Goppa Niederreiter FO-QROM IND-CCA bridge step (`δ = 0`;
uncertified fixed-code query-complexity step, tracking `#5293`): every binary irreducible Goppa
code `(L, g)` over a perfect characteristic-`2` field yields a zero-failure `FO-notbot` KEM
satisfying the semi-classical QROM bound. -/
theorem goppaNiederreiter_foQrom_advantage_le_semiclassical {F : Type*} [Field F] [PerfectField F]
    [CharP F 2] {n : ℕ} (P : GoppaParams F n) (hirr : Irreducible P.poly)
    (ht : P.poly.natDegree ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp Unit K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (NiederreiterPK (goppaCodim P) n) (McElieceError n P.poly.natDegree)
      (Fin (goppaCodim P) → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (goppaNiederreiterFOScheme P hirr ht K) step A)
      (foQromIdealGame (goppaNiederreiterFOScheme P hirr ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (n.choose P.poly.natDegree : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (goppaNiederreiterFOScheme P hirr ht K) step A) :=
  niederreiter_foQrom_advantage_le_semiclassical (goppaFiniteCodeOfIrreducible P hirr) ht step A

/-! ### 4. Defensive attack witnesses (unmasked syndrome & deterministic PKE) -/

/-- **Defensive unmasked-syndrome attack witness**: if the parity-check matrix is published without
scrambling or permutation (`M = 1, P = 1`), `code.synDecode` deterministically recovers every
weight-`t` plaintext `e` from its public syndrome `Cslib.Code.syndrome code.H e.val`. -/
theorem niederreiter_unmasked_inversion {k r n : ℕ} (code : FiniteCode k r n)
    (e : McElieceError n code.t) :
    code.synDecode (Cslib.Code.syndrome (niederreiterPubKey 1 code.H 1) e.val) = some e.val := by
  have hpub : niederreiterPubKey (1 : Matrix (Fin r) (Fin r) (ZMod 2)) code.H 1 = code.H := by
    simp [niederreiterPubKey]
  rw [hpub]
  exact code.hsyn e.val e.property.le

/-- **Defensive deterministic-PKE IND-CPA attack witness**: because `niederreiterPKE code` encrypts
deterministically (`Coins = Unit`) and `Cslib.Code.syndrome pk` is injective on weight-`t` errors
for every supported key `(pk, sk)`, any two distinct messages `e₀ ≠ e₁` are distinguished in the
IND-CPA experiment with exact `Experiment.advantage = 1` (showing FO randomization is
load-bearing). -/
theorem niederreiterPKE_indCpa_advantage_one {k r n : ℕ} (code : FiniteCode k r n)
    (e₀ e₁ : McElieceError n code.t) (hne : e₀ ≠ e₁) :
    let B : TwoStage (NiederreiterPK r n) (MessagePair (McElieceError n code.t))
        (Fin r → ZMod 2) Bool (NiederreiterPK r n) :=
      { choose pk := pure (⟨e₀, e₁⟩, pk)
        guess pk s := pure (decide (s = Cslib.Code.syndrome pk e₁.val)) }
    Experiment.advantage
      ((niederreiterPKE code).toPKE.cpaExperiment (fun _ _ _ => true) B false)
      ((niederreiterPKE code).toPKE.cpaExperiment (fun _ _ _ => true) B true) = 1 := by
  intro B
  have hsyn_ne : ∀ sk : NiederreiterSK r n,
      Cslib.Code.syndrome (niederreiterPubKey sk.fst.val code.H sk.snd) e₀.val ≠
        Cslib.Code.syndrome (niederreiterPubKey sk.fst.val code.H sk.snd) e₁.val := by
    intro sk h
    apply hne
    have hM : IsUnit sk.fst.val.det := (Matrix.isUnit_iff_isUnit_det sk.fst.val).mp sk.fst.isUnit
    have h0 := niederreiterDecrypt_isSyndromeDecoder (P := sk.snd) hM code.hsyn e₀.val
      e₀.property.le
    have h1 := niederreiterDecrypt_isSyndromeDecoder (P := sk.snd) hM code.hsyn e₁.val
      e₁.property.le
    rw [h] at h0
    exact Subtype.ext (Option.some.inj (h0.symm.trans h1))
  have htrue : Pr[(niederreiterPKE code).toPKE.cpaExperiment (fun _ _ _ => true) B true] = 1 := by
    simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      niederreiterPKE, B, MessagePair.select, cond_eq_ite, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Cslib.Probability.PMF.bind_apply_toReal,
      decide_true, PMF.pure_apply_self, ENNReal.toReal_one, mul_one,
      Cslib.Probability.PMF.sum_toReal]
  have hfalse :
      Pr[(niederreiterPKE code).toPKE.cpaExperiment (fun _ _ _ => true) B false] = 0 := by
    simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      niederreiterPKE, B, MessagePair.select, cond_eq_ite, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      Cslib.Probability.PMF.bind_apply_toReal]
    refine Finset.sum_eq_zero fun sk _ => ?_
    have hdec : decide (Cslib.Code.syndrome (niederreiterPubKey sk.fst.val code.H sk.snd) e₀.val =
        Cslib.Code.syndrome (niederreiterPubKey sk.fst.val code.H sk.snd) e₁.val) = false :=
      decide_eq_false (hsyn_ne sk)
    rw [hdec, PMF.pure_apply_of_ne _ _ (by decide), ENNReal.toReal_zero, mul_zero]
  apply NNReal.coe_injective
  rw [Experiment.advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    htrue, hfalse]
  norm_num

/-! ### 5. Inline full-RHS `< 1` non-vacuity witness -/

private def trivIdCode8 : FiniteCode 0 8 8 where
  G := Matrix.of fun i _ => Fin.elim0 i
  H := 1
  t := 2
  decode _ := some Fin.elim0
  synDecode s := some s
  orth := by
    ext i _
    exact Fin.elim0 i
  rankH := by
    rw [Matrix.rank_one, Fintype.card_fin]
  dim_add := rfl
  hdec m _ _ := by
    change some Fin.elim0 = some m
    congr 1
    funext i
    exact Fin.elim0 i
  hsyn e _ := by
    rw [Cslib.Code.syndrome_eq, Matrix.one_mulVec]

/-- Inline `q = 1` non-vacuity witness for `niederreiter_foQrom_advantage_le_semiclassical`: on
`trivIdCode8` (`n = 8, t = 2`, `8.choose 2 = 28`) with a `1`-query adversary querying only
`FOQromQuery.decaps 0` (so `foQromFindProb = 0`), the full QROM RHS equals `4 / √28 < 1`. -/
private example :
    let S := niederreiterFOScheme trivIdCode8 (by decide) Bool
    let step : FOQromResp Unit Bool → (EuclideanSpace ℂ Unit ≃ₗᵢ[ℂ] EuclideanSpace ℂ Unit) :=
      fun _ => LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Unit)
    let A : FOQromAdversary (NiederreiterPK 8 8) (McElieceError 8 trivIdCode8.t) (Fin 8 → ZMod 2)
        Unit Unit Bool :=
      { alg := fun _ =>
          { queries := 1
            init := ket (FOQromQuery.decaps (0 : Fin 8 → ZMod 2), (), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun _ => ∅
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    let rhs :=
      4 * (A.queryBound : ℝ) / Real.sqrt ((8 : ℕ).choose trivIdCode8.t : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A)
    (Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤ rhs ∧
      rhs = 4 / Real.sqrt 28 ∧ rhs < 1 := by
  intro S step A rhs
  have hle := niederreiter_foQrom_advantage_le_semiclassical trivIdCode8 (by decide) step A
  have hsc (ch : KEM.Challenge (NiederreiterPK 8 8) (Fin 8 → ZMod 2) Bool)
      (O : FOQromQuery (McElieceError 8 trivIdCode8.t) (Fin 8 → ZMod 2) → FOQromResp Unit Bool)
      (e : McElieceError 8 trivIdCode8.t) :
      semiClassicalFindProb step (A.alg ch) O (foTargetSet e) = 0 := by
    rw [semiClassicalFindProb, Finset.range_one, Finset.sum_singleton]
    dsimp only [A, runPunctured, LinearIsometry.id_apply]
    rw [norm_sq_setQueryProj_eq_measureProb, measureProb_ket]
    simp
  have hfind : foQromFindProb S step A = 0 := by
    unfold foQromFindProb foQromKeylessFindProbAt
    simp_rw [hsc]
    simp only [mul_zero, Finset.sum_const_zero]
  have hchoose : (8 : ℕ).choose trivIdCode8.t = 28 := by decide
  have hrhs : rhs = 4 / Real.sqrt 28 := by
    dsimp only [rhs]
    rw [hfind, hchoose]
    dsimp only [A]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one, mul_zero, Real.sqrt_zero, add_zero]
  have hlt : 4 / Real.sqrt 28 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hle, hrhs, hrhs ▸ hlt⟩

end Cslib.Crypto.Protocols.McEliece
