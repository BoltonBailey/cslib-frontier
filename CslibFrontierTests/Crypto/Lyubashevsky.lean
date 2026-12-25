/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.Efficient

/-!
# Lyubashevsky Identification, Signatures, Native Extraction, and Signing Tests

Consolidated concrete, encoding-preservation (`encLyubashevskyExtractInput`,
`encLyubashevskySignInput`), box rejection sampling, signature, and parameter tests.
-/

section

namespace CslibFrontierTests.Crypto.Lyubashevsky

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.Protocols
  SigmaProtocol Turing.MultiTapeTM
open scoped ENNReal

/- ### Short integer solutions -/

/-- `(1, 1, -1)` is a short solution for the row `(1, 2, 3)` modulo `7`. -/
example : SIS.IsSolution !![(1 : ZMod 7), 2, 3] 1 ![1, 1, -1] := by decide

/-- The zero vector is never a solution, and the bound is enforced. -/
example : ¬SIS.IsSolution !![(1 : ZMod 7), 2, 3] 1 0 := by decide
example : ¬SIS.IsSolution !![(1 : ZMod 7), 2, 3] 1 ![2, -1, 0] := by decide
example : SIS.IsSolution !![(1 : ZMod 7), 2, 3] 2 ![2, -1, 0] := by decide

/- ### Lyubashevsky's protocol

The statement is `A = (1, 2)` and `T = A S = (6)` for the witness `S = (1, -1)ᵀ`. With the
commitment randomness `y = (0, 1)` the commitment is `w = A y = 2`. The challenge `0` gets the
answer `y = (0, 1)` and the challenge `1` gets `y + S = (1, 0)`; both lie in the inner box
`[-1, 1]²`. -/

/-- The public matrix. -/
abbrev A : Matrix (Fin 1) (Fin 2) (ZMod 7) := !![1, 2]

/-- The witness. -/
abbrev S : Matrix (Fin 2) (Fin 1) ℤ := !![1; -1]

/-- The image `T = A S`. -/
abbrev T : Matrix (Fin 1) (Fin 1) (ZMod 7) := !![6]

/-- The protocol with `γ = 2` and `β = 1`. -/
noncomputable abbrev P := lyubashevsky 1 2 1 7 2 1

example : lyubashevskyRelation 1 S (A, T) := by decide

/-- The honest prover's answers to both challenges, for the randomness `(0, 1)`. -/
example : P.respond S (A, T) ![0, 1] ![false] = some ![0, 1] := by decide
example : P.respond S (A, T) ![0, 1] ![true] = some ![1, 0] := by decide

/-- For the randomness `(1, 0)` the challenge `1` would give `(2, -1)`, so the prover aborts. -/
example : P.respond S (A, T) ![1, 0] ![true] = none := by decide

/-- The commitment `2` for the randomness `(0, 1)` is a possible honest commitment. -/
example : ((![2] : Fin 1 → ZMod 7), (![0, 1] : Fin 2 → ℤ)) ∈ (P.commit S (A, T)).support :=
  (PMF.mem_support_map_iff _ _ _).mpr
    ⟨![0, 1], (mem_support_uniformOfFinset_iff _ _).mpr (by decide), by decide⟩

example : P.Accepts (A, T) ![2] ![false] (some ![0, 1]) := by decide
example : P.Accepts (A, T) ![2] ![true] (some ![1, 0]) := by decide
example : ¬P.Accepts (A, T) ![2] ![true] (some ![0, 1]) := by decide
example : ¬P.Accepts (A, T) ![2] ![true] none := by decide

/-- The extractor returns `(-1, 1, 1)`, and `[A | T] (-1, 1, 1) = -1 + 2 + 6 = 0` modulo `7`. -/
example : lyubashevskyExtract 1 2 1 7 (A, T) ![2] ![false] (some ![0, 1]) ![true]
    (some ![1, 0]) = Sum.elim ![-1, 1] ![1] := by
  decide

example : SIS.IsSolution (Matrix.fromCols A T) 2
    (lyubashevskyExtract 1 2 1 7 (A, T) ![2] ![false] (some ![0, 1]) ![true] (some ![1, 0])) :=
  lyubashevsky_specialSoundness (γ := 2) (β := 1) _ _ _ _ _ _ (by decide) (by decide) (by decide)

/-- At the challenge `1`, the prover aborts with probability `1 - (3 / 5) ^ 2 = 16 / 25`. -/
example : P.acceptedTranscript S (A, T) ![true] none = 1 - (3 / 5) ^ 2 := by
  rw [lyubashevsky_acceptedTranscript_none (η := 1) (by norm_num) (by norm_num) (by decide)]
  norm_num

/-- The simulator and the honest prover publish `(w, z) = (2, (1, 0))` at the challenge `1` with
probability `1 / 25`: the answer `(1, 0)` comes from one of the `25` points of `[-2, 2]²`. -/
theorem simulate_apply :
    lyubashevskySimulate 1 2 1 7 2 1 (A, T) ![true] (some (![2], ![1, 0])) = 25⁻¹ := by
  rw [lyubashevskySimulate, PMF.map_apply, tsum_eq_single (some ![1, 0])]
  · rw [ite_eq_left (by decide)]
    simp only [boxReject, show (1 : ℕ) ≤ 2 by decide, ↓reduceIte]
    rw [shiftReject_apply_some (fun _ hz => by
      rw [sub_zero]
      exact intBox_mono (by norm_num) hz), card_intBox, ite_eq_left (by decide)]
    norm_num
  · rintro (_ | z) hz
    · simp
    · rw [ite_eq_right]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, not_and]
      exact fun _ h => hz (congrArg some h.symm)

example : P.acceptedTranscript S (A, T) ![true] (some (![2], ![1, 0])) = 25⁻¹ := by
  have h := (lyubashevsky_nonAbortSpecialHVZK (n := 1) (m := 2) (k := 1) (q := 7) (γ := 2)
    (β := 1) (η := 1) (by norm_num) (by norm_num)).acceptedTranscript_eq S (A, T) (by decide)
    ![true]
  rw [← h]
  exact simulate_apply

/- ### Strict-PPT integer-box samplers and Lyubashevsky efficiency certificates -/

/-- `sampleIntBoxCoins` maps fair coin bits into `[-B, B]`. -/
example : sampleIntBoxCoins 2 [] = -2 := by decide
example : sampleIntBoxCoins 2 [true, true] = 1 := by decide

/-- Dyadic centered box sampler maps `3` coin bits into `[-4, 3]`, `0` bits to `{0}`, `1` bit
into `{-1, 0}`, and truncates oversized coin strings to `width` bits. -/
example : sampleDyadicIntBoxCoins 3 [] = -4 := by decide
example : sampleDyadicIntBoxCoins 3 [true, true, true] = 3 := by decide
example : sampleDyadicIntBoxCoins 0 [] = 0 := by decide
example : sampleDyadicIntBoxCoins 0 [true, true, true] = 0 := by decide
example : sampleDyadicIntBoxCoins 1 [false] = -1 := by decide
example : sampleDyadicIntBoxCoins 1 [true] = 0 := by decide
example : sampleDyadicIntBoxCoins 1 [true, true] = 0 := by decide
example : sampleDyadicIntBoxCoins 2 [true, true, true] = 1 := by decide

example : ProbComp.eval (sampleDyadicIntBox 0) = PMF.pure 0 := by
  rw [eval_sampleDyadicIntBox_eq_coins, BitString.uniformList_zero]
  simp only [PMF.map, PMF.pure_bind, Function.comp_apply]
  rfl

example : uniformDyadicIntBox 0 = PMF.pure 0 := by
  rw [← eval_sampleDyadicIntBox, eval_sampleDyadicIntBox_eq_coins, BitString.uniformList_zero]
  simp only [PMF.map, PMF.pure_bind, Function.comp_apply]
  rfl

example : (-1 : ℤ) ∈ (uniformDyadicIntBox 1).support ∧ (0 : ℤ) ∈ (uniformDyadicIntBox 1).support ∧
    (1 : ℤ) ∉ (uniformDyadicIntBox 1).support := by
  refine ⟨?_, ?_, ?_⟩
  · exact (PMF.mem_support_map_iff _ _ _).mpr ⟨⟨0, by decide⟩, by simp, by decide⟩
  · exact (PMF.mem_support_map_iff _ _ _).mpr ⟨⟨1, by decide⟩, by simp, by decide⟩
  · intro h
    obtain ⟨u, -, hu⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    omega

/-- Runtime parameters `(n, m, k, width) = (1, 2, 1, 4)` and `(q, γ, β) = (7, 2, 1)`. -/
abbrev params : LyubashevskyParams :=
  { n := 1, m := 2, k := 1, width := 4, q := 7, γ := 2, β := 1 }

/-- `(S, (A, T))` satisfies `lyubashevskyFamilyRelation (fun _ => 1) params` (`β ≤ γ` and
`k * 1 ≤ β`). -/
example : lyubashevskyFamilyRelation (fun _ => 1) params S (A, T) := by decide

/-- The serialized verifier accepts the encoded accepting conversation `((A, T), ![2], ![true],
some ![1, 0])` and rejects `none`. -/
example :
    lyubashevskyVerifyWord
      (params,
        lyubashevskyEncoding.statement params (A, T),
        lyubashevskyEncoding.commitment params ![2],
        lyubashevskyEncoding.challenge params ![true],
        lyubashevskyEncoding.response params (some ![1, 0])) = true := by
  rw [verifierRealizedBy_lyubashevskyVerifyWord]
  decide

example :
    lyubashevskyVerifyWord
      (params,
        lyubashevskyEncoding.statement params (A, T),
        lyubashevskyEncoding.commitment params ![2],
        lyubashevskyEncoding.challenge params ![true],
        lyubashevskyEncoding.response params none) = false := by
  rw [verifierRealizedBy_lyubashevskyVerifyWord]
  decide

/-- Positive `AcceptsWord` decision witness on a canonical valid transcript. -/
example :
    AcceptsWord lyubashevskyFamily lyubashevskyEncoding params (A, T)
      (lyubashevskyEncoding.commitment params ![2]) ![true]
      (lyubashevskyEncoding.response params (some ![1, 0])) := by
  rw [← lyubashevskyVerifyWord_eq_true_iff_acceptsWord]
  decide +kernel

/-- Negative canonical-encoding witnesses for `lyubashevskyVerifyWord` and `AcceptsWord`:
(1) unreduced commitment `[7]` (congruent to `0` mod `7`, outside `[0, 7)`),
(2) short response `some []` (length `0 ≠ 2`),
(3) oversized responses `some [0, 1, 999]` and `some [1, 0, 999]` with out-of-box trailing entry,
(4) wrong-length challenge words `[]` and `[true, false]`, and
(5) non-canonical commitment framing (`++ [false]` and negative-zero `[[true]]`). -/
example :
    lyubashevskyVerifyWord
      (params, lyubashevskyEncoding.statement params (A, T),
        encList encIntBin [7], lyubashevskyEncoding.challenge params ![false],
        lyubashevskyEncoding.response params (some ![0, 0])) = false ∧
    ¬ AcceptsWord lyubashevskyFamily lyubashevskyEncoding params (A, T)
      (encList encIntBin [7]) ![false]
      (lyubashevskyEncoding.response params (some ![0, 0])) ∧
    lyubashevskyVerifyWord
      (params, lyubashevskyEncoding.statement params (A, T),
        lyubashevskyEncoding.commitment params ![0],
        lyubashevskyEncoding.challenge params ![false],
        encSilentOption (encList encIntBin) (some [])) = false ∧
    ¬ AcceptsWord lyubashevskyFamily lyubashevskyEncoding params (A, T)
      (lyubashevskyEncoding.commitment params ![0]) ![false]
      (encSilentOption (encList encIntBin) (some [])) ∧
    lyubashevskyVerifyWord
      (params, lyubashevskyEncoding.statement params (A, T),
        lyubashevskyEncoding.commitment params ![2],
        lyubashevskyEncoding.challenge params ![false],
        encSilentOption (encList encIntBin) (some [0, 1, 999])) = false ∧
    lyubashevskyVerifyWord
      (params, lyubashevskyEncoding.statement params (A, T),
        lyubashevskyEncoding.commitment params ![2],
        lyubashevskyEncoding.challenge params ![true],
        encSilentOption (encList encIntBin) (some [1, 0, 999])) = false ∧
    ¬ AcceptsWord lyubashevskyFamily lyubashevskyEncoding params (A, T)
      (lyubashevskyEncoding.commitment params ![2]) ![false]
      (encSilentOption (encList encIntBin) (some [0, 1, 999])) ∧
    lyubashevskyVerifyWord
      (params, lyubashevskyEncoding.statement params (A, T),
        lyubashevskyEncoding.commitment params ![0], [],
        lyubashevskyEncoding.response params (some ![0, 0])) = false ∧
    lyubashevskyVerifyWord
      (params, lyubashevskyEncoding.statement params (A, T),
        lyubashevskyEncoding.commitment params ![2], [true, false],
        lyubashevskyEncoding.response params (some ![1, 0])) = false ∧
    lyubashevskyVerifyWord
      (params, lyubashevskyEncoding.statement params (A, T),
        lyubashevskyEncoding.commitment params ![2] ++ [false],
        lyubashevskyEncoding.challenge params ![true],
        lyubashevskyEncoding.response params (some ![1, 0])) = false ∧
    lyubashevskyVerifyWord
      (params, lyubashevskyEncoding.statement params (A, T),
        encList encBits [[true]],
        lyubashevskyEncoding.challenge params ![false],
        lyubashevskyEncoding.response params (some ![0, 0])) = false := by
  simp only [← lyubashevskyVerifyWord_eq_true_iff_acceptsWord]
  decide +kernel

/-- On coin bits `[false, false, true, true] ++ [false, false, true, false]` (which decode via
`sampleIntBoxListCoins 2 2 4` to `z = [1, 0] ∈ [-1, 1]²`), `lyubashevskySimulateCoins` outputs the
encoded accepting transcript `(w, some z) = (![2], some ![1, 0])` for challenge `![true]`. -/
example :
    lyubashevskySimulateCoins
      ((params,
        lyubashevskyEncoding.statement params (A, T),
        lyubashevskyEncoding.challenge params ![true]),
        [false, false, true, true, false, false, true, false]) =
      some (lyubashevskyEncoding.commitment params ![2],
        lyubashevskyEncoding.response params (some ![1, 0])) := by
  have hcoins :
      sampleIntBoxListCoins params.γ params.m params.width
        [false, false, true, true, false, false, true, false] =
      List.ofFn (![1, 0] : Fin params.m → ℤ) := by decide
  rw [lyubashevskySimulateCoins, hcoins, lyubashevskySimulatePostprocess_ofFn,
    ite_eq_left (by decide)]
  congr 2

/-- On all-false coin bits (which decode to `z = [-2, -2] ∉ [-1, 1]²`), `lyubashevskySimulateCoins`
aborts with `none`. -/
example :
    lyubashevskySimulateCoins
      ((params,
        lyubashevskyEncoding.statement params (A, T),
        lyubashevskyEncoding.challenge params ![true]),
        List.replicate 8 false) = none := by
  decide

/-! ### Boundary contrast: `β ≤ γ` versus `γ < β` -/

private abbrev boundaryParams : LyubashevskyParams :=
  { n := 1, m := 2, k := 1, width := 4, q := 7, γ := 1, β := 1 }

private abbrev invertedParams : LyubashevskyParams :=
  { n := 1, m := 2, k := 1, width := 4, q := 7, γ := 1, β := 2 }

/-- At `γ = β = 1`, `z = 0` lies in `[0, 0]²`, so prover and verifier accept `some 0`. -/
example : (lyubashevsky 1 2 1 7 1 1).respond S (A, T) ![0, 0] ![false] = some ![0, 0] ∧
    (lyubashevsky 1 2 1 7 1 1).Accepts (A, T) 0 ![false] (some 0) ∧
    lyubashevskyVerifyWord
      (boundaryParams,
        lyubashevskyEncoding.statement boundaryParams (A, T),
        lyubashevskyEncoding.commitment boundaryParams 0,
        lyubashevskyEncoding.challenge boundaryParams ![false],
        lyubashevskyEncoding.response boundaryParams (some 0)) = true := by
  refine ⟨by decide, by decide, ?_⟩
  rw [verifierRealizedBy_lyubashevskyVerifyWord]
  decide

/-- When `γ = 1 < 2 = β`, the inner acceptance box is empty: prover, simulator, typed verifier,
serialized verifier, and coin simulator all reject or abort even on `z = 0`. -/
example : (lyubashevsky 1 2 1 7 1 2).respond S (A, T) ![0, 0] ![false] = none ∧
    ¬(lyubashevsky 1 2 1 7 1 2).Accepts (A, T) 0 ![false] (some 0) ∧
    lyubashevskySimulate 1 2 1 7 1 2 (A, T) ![false] = PMF.pure none ∧
    lyubashevskyVerifyWord
      (invertedParams,
        lyubashevskyEncoding.statement invertedParams (A, T),
        lyubashevskyEncoding.commitment invertedParams 0,
        lyubashevskyEncoding.challenge invertedParams ![false],
        lyubashevskyEncoding.response invertedParams (some 0)) = false ∧
    lyubashevskySimulateCoins
      ((invertedParams,
        lyubashevskyEncoding.statement invertedParams (A, T),
        lyubashevskyEncoding.challenge invertedParams ![false]),
        [false, false, false, true, false, false, false, true]) = none := by
  refine ⟨by decide, lyubashevsky_not_accepts_of_lt (by decide),
    lyubashevskySimulate_of_lt (by decide) _ _, ?_, by decide⟩
  rw [verifierRealizedBy_lyubashevskyVerifyWord]
  decide

example {p q : LyubashevskyParams} (hn : p.n = q.n) (hm : p.m = q.m) (hk : p.k = q.k)
    (hw : p.width = q.width) (hq : p.q = q.q) (hγ : p.γ = q.γ) (hβ : p.β = q.β) : p = q := by
  ext <;> assumption

section PolyTimeOpened

open ComputableInPolyTime

example : ComputableInPolyTime
    (fun x : ℕ × ℕ =>
      ({ n := x.1, m := x.1, k := x.1, width := x.1, q := x.2, γ := x.2, β := x.2 } :
        LyubashevskyParams))
    (encProd encUnary encNat) encLyubashevskyParams := by
  fun_prop

end PolyTimeOpened

end CslibFrontierTests.Crypto.Lyubashevsky

namespace CslibFrontierTests.Crypto.LyubashevskyUnopened

open Cslib.Crypto.Protocols.SigmaProtocol (LyubashevskyParams encLyubashevskyParams)
open Turing.MultiTapeTM (ComputableInPolyTime encNat encUnary)
open Cslib.Encoding (encProd)

example : ComputableInPolyTime
    (fun p : LyubashevskyParams =>
      ({ n := p.n, m := p.m, k := p.k, width := p.width, q := p.q, γ := p.γ, β := p.β } :
        LyubashevskyParams))
    encLyubashevskyParams encLyubashevskyParams := by
  fun_prop

end CslibFrontierTests.Crypto.LyubashevskyUnopened

end

section

namespace CslibFrontierTests.Crypto.LyubashevskySignature

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.Protocols
  SigmaProtocol
open scoped ENNReal

/-- Public matrix `A = (1, 2)` over `ZMod 7`. -/
abbrev A : Matrix (Fin 1) (Fin 2) (ZMod 7) := !![1, 2]

/-- Honest secret witness `S = (1, -1)ᵀ` with entries in `[-1, 1]`. -/
abbrev S : Matrix (Fin 2) (Fin 1) ℤ := !![1; -1]

/-- Public image `T = A S = (6)` modulo `7`. -/
abbrev T : Matrix (Fin 1) (Fin 1) (ZMod 7) := !![6]

/-- Lyubashevsky protocol instance with `γ = 2` and `β = 1`. -/
noncomputable abbrev P := lyubashevsky 1 2 1 7 2 1

/- ### 1. Scalar-challenge SIS collision reductions -/

/-- Two distinct short vectors `v = (-1, 0)` and `s = (1, -1)` with `A v = A s = (6)` yield the
short kernel vector `v - s = (-2, 1)` of `A` with bound `1 + 1 = 2`. -/
example : SIS.IsSolution A 2 (![-1, 0] - ![1, -1]) :=
  isSISSolution_sub_secret (B := 1) (η := 1) (t := ![6])
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Scalar challenge difference `Δc = 2`: `v = (-2, 0)` satisfies `A v = 2 • (6) = (5)` and
`v ≠ 2 • s`, so `v - 2 • s = (-4, 2)` is a short integer solution for `A` with bound `2 + 2 = 4`. -/
example : SIS.IsSolution A (2 + (2 : ℤ).natAbs * 1) (![-2, 0] - (2 : ℤ) • ![1, -1]) :=
  isSISSolution_sub_smul_secret (B := 2) (η := 1) (t := ![6]) (Δc := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/- ### 2. Homogeneous SIS extraction from two transcripts -/

/-- At commitment `w = (1)`, both `(c₁ = [true], z₁ = (0, 0))` and `(c₂ = [false], z₂ = (1, 0))`
are accepting conversations for `(A, T)`, and their response difference `(-1, 0)` differs from
`S (ĉ₁ - ĉ₂) = (1, -1)`. Folding through `S` extracts `(-2, 1)`, a short integer solution for `A`
with bound `2 (γ - β) + k η = 3`. -/
example : extractSISFromTwoTranscripts S ![true] (some ![0, 0]) ![false] (some ![1, 0]) =
    ![-2, 1] := by
  decide

example : SIS.IsSolution A 3
    (extractSISFromTwoTranscripts S ![true] (some ![0, 0]) ![false] (some ![1, 0])) :=
  lyubashevskyForkToSIS (n := 1) (m := 2) (k := 1) (q := 7) (γ := 2) (β := 1) (η := 1)
    (y := (A, T)) (w := ![1]) (by decide) (by decide) (by decide) (by decide)

/- ### 3. Fiat–Shamir with aborts: signing, verification, retry law, and forking -/

/-- Constant hash oracle returning challenge `[true]`. -/
def hTrue : Bool × (Fin 1 → ZMod 7) → BitString 1 := fun _ => ![true]

/-- Constant hash oracle returning challenge `[false]`. -/
def hFalse : Bool × (Fin 1 → ZMod 7) → BitString 1 := fun _ => ![false]

/-- For commitment randomness `r = (0, 1)` (commitment `w = (2)`), the deterministic signing step
succeeds with signature `((2), (1, 0))`; for `r = (1, 0)` it aborts (`none`). -/
example : fsAbortSignStep P hTrue S (A, T) true (![2], ![0, 1]) = some (![2], ![1, 0]) := by
  decide

example : fsAbortSignStep P hTrue S (A, T) true (![1], ![1, 0]) = none := by
  decide

/-- The produced signature `((2), (1, 0))` is in the support of both single-attempt and 2-attempt
signing, and passes `lyubashevskyVerifySig`. -/
theorem mem_support_signAttempt_example :
    some ((![2] : Fin 1 → ZMod 7), (![1, 0] : Fin 2 → ℤ)) ∈
      (lyubashevskySignAttempt 1 2 1 7 2 1 hTrue S (A, T) true).support := by
  have hcomm : ((![2] : Fin 1 → ZMod 7), (![0, 1] : Fin 2 → ℤ)) ∈ (P.commit S (A, T)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr
      ⟨![0, 1], (mem_support_uniformOfFinset_iff _ _).mpr (by decide), by decide⟩
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(![2], ![0, 1]), hcomm, by decide⟩

example : lyubashevskyVerifySig 1 2 1 7 2 1 hTrue (A, T) true (![2], ![1, 0]) = true :=
  lyubashevskyVerifySig_of_lyubashevskySignAttempt_eq_some (S := S) hTrue (by decide)
    mem_support_signAttempt_example

example : lyubashevskyVerifySig 1 2 1 7 2 1 hTrue (A, T) true (![2], ![1, 0]) = true := by
  refine lyubashevskyVerifySig_of_lyubashevskySignBounded_eq_some (S := S) (K := 2) hTrue
    (by decide) ?_
  simp only [lyubashevskySignBounded, fsAbortSignBounded, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff]
  exact ⟨some (![2], ![1, 0]), mem_support_signAttempt_example, by simp⟩

/-- With constant challenge `[true]`, a single signing attempt has the exact abort probability
`1 - (3 / 5) ^ 2` of `acceptedTranscript`, so 2 independent attempts abort with probability
`(1 - (3 / 5) ^ 2) ^ 2`. -/
example : lyubashevskySignBounded 1 2 1 7 2 1 hTrue 2 S (A, T) true none =
    (1 - (3 / 5) ^ 2) ^ 2 := by
  rw [lyubashevskySignBounded_apply_none]
  have hattempt : lyubashevskySignAttempt 1 2 1 7 2 1 hTrue S (A, T) true =
      P.acceptedTranscript S (A, T) ![true] := by
    simp only [lyubashevskySignAttempt, fsAbortSignAttempt, acceptedTranscript,
      transcript, PMF.map_comp]
    rfl
  rw [hattempt,
    lyubashevsky_acceptedTranscript_none (η := 1) (by norm_num) (by norm_num) (by decide)]
  norm_num

/-- Two valid signatures `((1), (0, 0))` under `hTrue` and `((1), (1, 0))` under `hFalse` share
commitment `w = (1)` at distinct challenges and yield both a relaxed `[A | T]` solution and a
homogeneous `A` solution via `lyubashevskySignatureForkToRelaxedSIS` and
`lyubashevskySignatureForkToSIS`. -/
example : SIS.IsSolution (Matrix.fromCols A T) 2
    (lyubashevskyExtract 1 2 1 7 (A, T) ![1] (hTrue (true, ![1])) (some ![0, 0])
      (hFalse (true, ![1])) (some ![1, 0])) :=
  lyubashevskySignatureForkToRelaxedSIS (γ := 2) (β := 1) (y := (A, T))
    (by decide) (by decide) (by decide)

example : SIS.IsSolution A 3
    (extractSISFromTwoTranscripts S (hTrue (true, ![1])) (some ![0, 0])
      (hFalse (true, ![1])) (some ![1, 0])) :=
  lyubashevskySignatureForkToSIS (γ := 2) (β := 1) (η := 1) (y := (A, T))
    (by decide) (by decide) (by decide) (by decide)

end CslibFrontierTests.Crypto.LyubashevskySignature

end

namespace CslibFrontierTests.Crypto.Merged.LyubashevskyNative

open Turing.MultiTapeTM Cslib.Crypto.Protocols.SigmaProtocol

example : lyubashevskyExtractList
    ⟨⟨2, 1⟩, ⟨[false], some [0, 1]⟩, ⟨[true], some [1, 0]⟩⟩ = [-1, 1, 1] := by
  decide +kernel

example : lyubashevskyExtractList
    ⟨⟨1, 1⟩, ⟨[true], some [-2]⟩, ⟨[false], some [3]⟩⟩ = [-5, -1] := by
  decide +kernel

-- Missing coordinates default to zero/false, while extra coordinates are ignored.
example : lyubashevskyExtractList
    ⟨⟨3, 2⟩, ⟨[true, false, true], none⟩, ⟨[], some [7]⟩⟩ = [-7, 0, 0, -1, 0] := by
  decide +kernel

example : lyubashevskyExtractList ⟨⟨0, 0⟩, ⟨[true], some [7]⟩, ⟨[], none⟩⟩ = [] := by
  decide +kernel

example : lyubashevskyExtractList ⟨⟨0, 2⟩, ⟨[], none⟩, ⟨[true], none⟩⟩ = [1, 0] := by
  decide +kernel

example : lyubashevskyExtractList ⟨⟨2, 0⟩, ⟨[], none⟩, ⟨[], none⟩⟩ = [0, 0] := by
  decide +kernel

example : lyubashevskyExtractWord [] = encList encIntBin [] := by decide +kernel

-- Round-trip encoding and polynomial-time projection composition on a concrete input.
example :
    lyubashevskyExtractWord (encLyubashevskyExtractInput
      ⟨⟨1, 1⟩, ⟨[true], some [-2]⟩, ⟨[false], some [3]⟩⟩) =
      encList encIntBin (lyubashevskyExtractList
        ⟨⟨1, 1⟩, ⟨[true], some [-2]⟩, ⟨[false], some [3]⟩⟩) ∧
    ComputableInPolyTime (lyubashevskyExtractWord ∘ fun p : List Bool × List Bool => p.1)
      (encProd encBits encBits) encBits :=
  ⟨lyubashevskyExtractWord_enc ⟨⟨1, 1⟩, ⟨[true], some [-2]⟩, ⟨[false], some [3]⟩⟩,
   computableInPolyTime_lyubashevskyExtractWord.comp (by polytime)⟩

-- The record encoding keeps the words of the former tuple encoding.
example (input : LyubashevskyExtractInput) :
    encLyubashevskyExtractInput input =
      encProd (encProd encUnary encUnary)
        (encProd (encProd encBits (encSilentOption (encList encIntBin)))
          (encProd encBits (encSilentOption (encList encIntBin))))
        ((input.dims.m, input.dims.k), ((input.first.challenge, input.first.response),
          (input.second.challenge, input.second.response))) := rfl

-- The actual typed protocol extractor has the same negative response / positive challenge tail.
example : List.ofFn (fun i : Fin 3 =>
    lyubashevskyExtract 1 2 1 7 (0, 0) 0 (fun _ => false)
      (some fun i => (i.val : ℤ)) (fun _ => true) (some fun i => 1 - (i.val : ℤ))
      (finSumFinEquiv.symm i)) = [-1, 1, 1] := by
  decide +kernel

-- The named bridge applies even with no response coordinates or challenge coordinates.
example (q : ℕ) :
    lyubashevskyExtractWord (encLyubashevskyExtractInput
      ⟨⟨0, 0⟩, ⟨[], none⟩, ⟨[], none⟩⟩) =
      encList encIntBin (List.ofFn (fun i : Fin 0 =>
        lyubashevskyExtract 0 0 0 q (0, 0) 0 (fun _ => false) none
          (fun _ => false) none (finSumFinEquiv.symm i))) := by
  simpa using lyubashevskyExtractWord_eq_extract 0 0 0 q (0, 0) 0
    (fun _ => false) none (fun _ => false) none

end CslibFrontierTests.Crypto.Merged.LyubashevskyNative

section

namespace CslibFrontierTests.Crypto.LyubashevskySigning

open Cslib Cslib.Probability Cslib.Crypto.Protocols.SigmaProtocol
open Turing.MultiTapeTM Cslib.Interactive
open scoped ENNReal

abbrev params : LyubashevskyParams :=
  { n := 1, m := 1, k := 1, width := 6, q := 7, γ := 2, β := 1 }
abbrev input : LyubashevskySignInput := ⟨params, [[1]], [[1]], []⟩
def hashTrue : List Bool × List Bool → List Bool := fun _ => [true]

/-- Randomness zero yields commitment zero and response one. -/
example : lyubashevskySignPostprocess hashTrue (input, [0]) =
    some (encList encIntBin [0], encList encIntBin [1]) := by decide

/-- Randomness one would give response two, outside the inner box. -/
example : lyubashevskySignPostprocess hashTrue (input, [1]) = none := by decide

/-- Negative randomness remains an accepted signature after modular commitment reduction. -/
example : lyubashevskySignPostprocess hashTrue (input, [-2]) =
    some (encList encIntBin [5], encList encIntBin [-1]) := by decide

/-- The corresponding typed signature passes the existing exact verifier. -/
example : lyubashevskyVerifySig 1 1 1 7 2 1
    (lyubashevskyNativeHash hashTrue params) (!![1], !![1]) [] (![5], ![-1]) = true := by
  decide

/-- Missing secret/public rows and randomness coordinates use the documented zero defaults. -/
example : lyubashevskySignPostprocess hashTrue (⟨params, [], [], []⟩, []) =
    some (encList encIntBin [0], encList encIntBin [0]) := by decide

/-- Only the configured challenge prefix is used. -/
example : lyubashevskySignPostprocess (fun _ => [true, false, true]) (input, [0]) =
    lyubashevskySignPostprocess hashTrue (input, [0]) := by decide

/-- An empty challenge word represents challenge zero. -/
example : lyubashevskySignPostprocess (fun _ => []) (input, [1]) =
    some (encList encIntBin [1], encList encIntBin [1]) := by decide

/-- Boundary contrast on native signing postprocessing: `γ = β = 1` accepts `z = [0]`, while
`γ = 1 < 2 = β` rejects `z = [0]` unconditionally. -/
private abbrev boundarySignParams : LyubashevskyParams :=
  { n := 1, m := 1, k := 1, width := 6, q := 7, γ := 1, β := 1 }

private abbrev invertedSignParams : LyubashevskyParams :=
  { n := 1, m := 1, k := 1, width := 6, q := 7, γ := 1, β := 2 }

example : lyubashevskySignPostprocess (fun _ => [false])
      (⟨boundarySignParams, [[1]], [[1]], []⟩, [0]) =
    some (encList encIntBin [0], encList encIntBin [0]) ∧
    lyubashevskySignPostprocess (fun _ => [false])
      (⟨invertedSignParams, [[1]], [[1]], []⟩, [0]) = none := by decide

/-- No attempt produces an explicit abort with probability one. -/
example : ProbComp.eval (lyubashevskySignBoundedNative hashTrue (input, 0)) = PMF.pure none := by
  simp [lyubashevskySignBoundedNative]

/-- At width six, the two-attempt distance is at most `10/64`, below one. -/
example : CloseTo
    ((lyubashevskySignBounded 1 1 1 7 2 1 (lyubashevskyNativeHash hashTrue params) 2
      !![1] (!![1], !![1]) []).map (lyubashevskySignatureWords params))
    (ProbComp.eval (lyubashevskySignBoundedNative hashTrue (input, 2)))
    (10 / 64 : ℝ≥0∞) := by
  have h := closeTo_lyubashevskySignBoundedNative hashTrue params !![1] (!![1], !![1]) [] 2
  have hi : lyubashevskySignInput params !![1] !![1] [] = input := by decide
  rw [hi] at h
  convert h using 1
  norm_num [params]
  rw [← mul_div_assoc]
  norm_num

-- `encLyubashevskySignInput` agrees bit-for-bit with the former right-nested tuple encoding.
example (x : LyubashevskySignInput) :
    encLyubashevskySignInput x =
      encProd encLyubashevskyParams
        (encProd (encList (encList encIntBin)) (encProd (encList (encList encIntBin)) encBits))
        (x.params, x.secret, x.matrix, x.msg) := rfl

end CslibFrontierTests.Crypto.LyubashevskySigning

end

section

namespace CslibFrontierTests.Crypto.LyubashevskySigningParameters

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol
open Turing.MultiTapeTM
open scoped ENNReal NNReal

example : lyubashevskySigningParams 0 =
    { n := 1, m := 14, k := 1, width := 15, q := 223, γ := 56, β := 1 } := by
  decide +kernel

example : lyubashevskySigningParams 1 =
    { n := 2, m := 56, k := 2, width := 22, q := 7159, γ := 448, β := 2 } := by
  have hq : bertrandPrime 3584 = 7159 := by
    rw [bertrandPrime, show 2 * 3584 = 7168 from rfl, Nat.findGreatest_eq_iff]
    refine ⟨by decide, fun _ => by norm_num, fun k hk1 hk2 => ?_⟩
    interval_cases k <;> norm_num
  dsimp only [lyubashevskySigningParams]
  rw [show 2 * (4 * (14 * (1 + 1) * (Nat.log 2 (1 + 1) + 1)) * (1 + 1)) * (1 + 1) ^ 2 = 3584 by
    decide, hq]
  decide

/-- Concrete primality, commitment-injectivity (`2 * γ < q`), quadratic extracted-SIS separation
(`(2 * (γ - β) + k) * (λ + 1)^2 < q`), full single-coordinate box coverage
(`2 * γ + 1 < 2 ^ width`), and exponential `2^(λ+1) * q^n ≤ 3^m` witnesses at `λ = 0` and
`λ = 1`. -/
example :
    (lyubashevskySigningParams 0).q.Prime ∧
    2 * (lyubashevskySigningParams 0).γ < (lyubashevskySigningParams 0).q ∧
    (2 * ((lyubashevskySigningParams 0).γ - (lyubashevskySigningParams 0).β) +
      (lyubashevskySigningParams 0).k) * (0 + 1) ^ 2 < (lyubashevskySigningParams 0).q ∧
    2 * (lyubashevskySigningParams 0).γ + 1 < 2 ^ (lyubashevskySigningParams 0).width ∧
    2 ^ (0 + 1) * (lyubashevskySigningParams 0).q ^ (lyubashevskySigningParams 0).n ≤
      3 ^ (lyubashevskySigningParams 0).m ∧
    (lyubashevskySigningParams 1).q.Prime ∧
    2 * (lyubashevskySigningParams 1).γ < (lyubashevskySigningParams 1).q ∧
    (2 * ((lyubashevskySigningParams 1).γ - (lyubashevskySigningParams 1).β) +
      (lyubashevskySigningParams 1).k) * (1 + 1) ^ 2 < (lyubashevskySigningParams 1).q ∧
    2 * (lyubashevskySigningParams 1).γ + 1 < 2 ^ (lyubashevskySigningParams 1).width ∧
    2 ^ (1 + 1) * (lyubashevskySigningParams 1).q ^ (lyubashevskySigningParams 1).n ≤
      3 ^ (lyubashevskySigningParams 1).m :=
  ⟨prime_q_lyubashevskySigningParams 0, two_mul_γ_lt_q_lyubashevskySigningParams 0,
    extracted_sis_bound_mul_sq_lt_q_lyubashevskySigningParams 0,
    box_card_lt_two_pow_width_lyubashevskySigningParams 0,
    two_pow_mul_q_pow_le_three_pow_m_lyubashevskySigningParams 0,
    prime_q_lyubashevskySigningParams 1, two_mul_γ_lt_q_lyubashevskySigningParams 1,
    extracted_sis_bound_mul_sq_lt_q_lyubashevskySigningParams 1,
    box_card_lt_two_pow_width_lyubashevskySigningParams 1,
    two_pow_mul_q_pow_le_three_pow_m_lyubashevskySigningParams 1⟩

/-- A nonzero bounded secret and zero randomness yield a non-aborted response at `λ = 0`. -/
example : lyubashevskySignPostprocess (fun _ => [true])
    (⟨lyubashevskySigningParams 0,
      [[1], [-1], [0], [1], [0], [-1], [1], [1], [-1], [0], [1], [0], [-1], [1]],
      [[1, 2, 3, 4, 5, 6, 7, 1, 2, 3, 4, 5, 6, 7]], []⟩, List.replicate 14 0) =
    some (encList encIntBin [0],
      encList encIntBin [1, -1, 0, 1, 0, -1, 1, 1, -1, 0, 1, 0, -1, 1]) := by
  decide +kernel

section
attribute [local irreducible] bertrandPrime

/-- At `λ = 0`, `lyubashevskySigningParams 0` instantiates `closeTo_lyubashevskySign_program`
directly via synthesized `[Fact q.Prime]` and `2 * γ < q`, with concrete collision error below
`1 / 100`. -/
example :
    let p := lyubashevskySigningParams 0
    CloseTo
      (do
        let A ← PMF.uniformOfFintype (Matrix (Fin p.n) (Fin p.m) (ZMod p.q))
        let h ← PMF.pure ()
        let out ← (Cslib.Probability.PMF.iid
            ((lyubashevsky p.n p.m p.k p.q p.γ p.β).commit 0 (A, 0)) 1).bind fun coins =>
          (Cslib.OracleComp.interpret (Cslib.Crypto.Protocols.ROMSignature.oracle (BitString p.k))
            (fiatShamirAbortSign
              (lyubashevsky p.n p.m p.k p.q p.γ p.β) (0, (A, 0)) () 1 coins)).run []
        return (A, h, out))
      (do
        let A ← PMF.uniformOfFintype (Matrix (Fin p.n) (Fin p.m) (ZMod p.q))
        let h ← PMF.pure ()
        let out ← (Cslib.Probability.PMF.iid
            ((lyubashevsky p.n p.m p.k p.q p.γ p.β).commit 0 (A, 0)) 1).bind fun coins =>
          (Cslib.OracleComp.interpret
            (m := StateT (List ((Unit × (Fin p.n → ZMod p.q)) × BitString p.k)) PMF)
            (fun point curCache => (PMF.uniformOfFintype (BitString p.k)).map
              (fun c => (c, (point, c) :: curCache)))
            (fiatShamirAbortSign
              (lyubashevsky p.n p.m p.k p.q p.γ p.β) (0, (A, 0)) () 1 coins)).run []
        return (A, h, out))
      (1 / 100) := by
  dsimp only
  refine (closeTo_lyubashevskySign_program
    (lyubashevskySigningParams 0).n (lyubashevskySigningParams 0).m
    (lyubashevskySigningParams 0).k (lyubashevskySigningParams 0).q
    (lyubashevskySigningParams 0).γ (lyubashevskySigningParams 0).β 1 0
    (two_mul_γ_lt_q_lyubashevskySigningParams 0) (fun _ => PMF.pure ())
    (fun _ => 0) (fun _ _ => 0) (fun _ => ()) (fun _ => []) (fun _ _ _ => Nat.zero_le _)).mono ?_
  have hn : (lyubashevskySigningParams 0).n = 1 := rfl
  have hm : (lyubashevskySigningParams 0).m = 14 := by decide +kernel
  have hγ : (lyubashevskySigningParams 0).γ = 56 := by decide +kernel
  have hq : ((lyubashevskySigningParams 0).q : ℝ) ≤ 224 := by
    have h4 := q_le_four_mul_γ_mul_sq_lyubashevskySigningParams 0
    rw [hγ] at h4
    exact_mod_cast h4
  simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, ENNReal.zero_div, hn, hm, hγ,
    pow_one]
  have hs : Real.sqrt (((lyubashevskySigningParams 0).q : ℝ) / ((2 * 56 + 1 : ℕ) : ℝ) ^ 14) / 2 ≤
      1 / 100 := by
    have hle : ((lyubashevskySigningParams 0).q : ℝ) / ((2 * 56 + 1 : ℕ) : ℝ) ^ 14 ≤
        224 / ((2 * 56 + 1 : ℕ) : ℝ) ^ 14 := div_le_div_of_nonneg_right hq (by positivity)
    have ht : Real.sqrt (((lyubashevskySigningParams 0).q : ℝ) / ((2 * 56 + 1 : ℕ) : ℝ) ^ 14) ≤
        1 / 50 :=
      (Real.sqrt_le_sqrt hle).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    linarith
  refine (ENNReal.ofReal_le_ofReal hs).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

end

/-- Boundary witness: with zero sampling width (`width = 0`), secret `[[-1], ...]` and challenge one
deterministically sample `[-56, ...]` and abort on one attempt. -/
example : ProbComp.eval (lyubashevskySignBoundedNative (fun _ => [true])
    (⟨{ (lyubashevskySigningParams 0) with width := 0 },
      List.replicate 14 [-1], [List.replicate 14 1], []⟩, 1)) =
    PMF.pure none := by
  have hp : lyubashevskySignPostprocess (fun _ => [true])
      (⟨{ n := 1, m := 14, k := 1, width := 0, q := 223, γ := 56, β := 1 },
        List.replicate 14 [-1], [List.replicate 14 1], []⟩,
        List.replicate 14 (-56)) = none := by
    decide +kernel
  dsimp only [List.replicate] at hp
  have h0 : { (lyubashevskySigningParams 0) with width := 0 } =
      ({ n := 1, m := 14, k := 1, width := 0, q := 223, γ := 56, β := 1 } :
        LyubashevskyParams) := by
    decide +kernel
  rw [h0]
  dsimp only [List.replicate]
  simp [lyubashevskySignBoundedNative, lyubashevskySignAttemptNative,
    sampleIntBoxList, sampleIntBox, ProbComp.sampleModNat, OracleComp.replicate, boxShift, hp]

private theorem eq_of_abs_le_one_zmod4 {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : (a : ZMod 4) = (b : ZMod 4)) : a = b := by
  have hsub : ((a - b : ℤ) : ZMod 4) = 0 := by rw [Int.cast_sub, h, sub_self]
  have hdvd : (4 : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 4).mp hsub
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  omega

/-- Negative witness against power-of-two square toy schedules (`q = 2^(λ+1)`, `γ = 4(λ+1)^2`):
`q.Prime ∧ 2 * γ < q` holds for zero values of `λ`, and at `λ = 1` (`q = 4`) an invertible `2 × 2`
matrix `A = !![1, 2; 0, 1]` over `ZMod 4` (`A * A = 1`) uniquely determines any ternary secret `S`
from `T = A * S.map Int.cast`. -/
example :
    (∀ security : ℕ, ¬ ((2 ^ (security + 1)).Prime ∧
      2 * (4 * (security + 1) ^ 2) < 2 ^ (security + 1))) ∧
    ∀ S₁ S₂ : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i j, |S₁ i j| ≤ 1) → (∀ i j, |S₂ i j| ≤ 1) →
      (!![(1 : ZMod 4), 2; 0, 1] * S₁.map Int.cast =
        !![(1 : ZMod 4), 2; 0, 1] * S₂.map Int.cast) →
      S₁ = S₂ := by
  refine ⟨fun security ⟨hprime, hlt⟩ => ?_, fun S₁ S₂ h₁ h₂ hmul => ?_⟩
  · rcases security with _ | s
    · omega
    · have h2 : 2 ∣ 2 ^ (s + 2) := dvd_pow_self 2 (by omega)
      have heq := (Nat.dvd_prime hprime).mp h2
      have : 2 ^ 2 ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · have hinv : !![(1 : ZMod 4), 2; 0, 1] * !![(1 : ZMod 4), 2; 0, 1] = 1 := by decide
    have hmap : S₁.map (Int.cast : ℤ → ZMod 4) = S₂.map (Int.cast : ℤ → ZMod 4) := by
      have h := congrArg (!![(1 : ZMod 4), 2; 0, 1] * ·) hmul
      simpa only [← Matrix.mul_assoc, hinv, Matrix.one_mul] using h
    ext i j
    have hij : (S₁ i j : ZMod 4) = (S₂ i j : ZMod 4) := by
      simpa only [Matrix.map_apply] using congrFun (congrFun hmap i) j
    exact eq_of_abs_le_one_zmod4 (h₁ i j) (h₂ i j) hij

/-- A typed hash genuinely selects its challenge from the commitment. -/
def hashZero : Unit × (Fin 1 → ZMod 2) → BitString 1 :=
  fun (_, commitment) => ![decide (commitment 0 = 0)]

example : hashZero ((), ![0]) = ![true] ∧ hashZero ((), ![1]) = ![false] := by decide

/-- The abort bound accepts this commitment-dependent hash without a fixed-challenge premise. -/
example : lyubashevskySignAttempt 1 1 1 2 4 1 hashZero !![1] (!![1], !![1]) () none ≤
    (4 / 9 : ℝ≥0∞) := by
  simpa [show (2 * 4 + 1 : ℝ≥0∞) = 9 by norm_num] using
    lyubashevskySignAttempt_none_le (η := 1) (by decide : 2 * 1 ≤ 4)
    (by decide : 1 * 1 ≤ 1) (by decide : ∀ i j, |(!![1] : Matrix (Fin 1) (Fin 1) ℤ) i j| ≤ 1)
    (!![1], !![1]) hashZero ()

/-- The same machine certificate charges unary security and the full raw inputs. -/
example : IsPPTOn
    (encProd encUnary
      (encProd (encList (encList encIntBin)) (encProd (encList (encList encIntBin)) encBits)))
    (encSilentOption (encProd encBits encBits))
    (fun input : ℕ × List (List ℤ) × List (List ℤ) × List Bool =>
      let (security, secret, matrix, msg) := input
      lyubashevskySignBoundedNative (fun _ => [true])
        (⟨lyubashevskySigningParams security, secret, matrix, msg⟩, security + 1)) :=
  isPPTOn_lyubashevskySigningParams (ComputableInPolyTime.const [true])

/-- General-schedule witness with custom abort ratio `c = 2 / 3 < 1` and `K λ = λ + 2`. -/
private def customSchedule (security : ℕ) : LyubashevskyParams :=
  { n := 1, m := 1, k := 1, width := security + 4, q := 17, γ := 3, β := 1 }

example :
    IsPPTOn
      (encProd encUnary
        (encProd (encList (encList encIntBin)) (encProd (encList (encList encIntBin)) encBits)))
      (encSilentOption (encProd encBits encBits))
      (fun input : ℕ × List (List ℤ) × List (List ℤ) × List Bool =>
        let (security, secret, matrix, msg) := input
        lyubashevskySignBoundedNative (fun _ => [true])
          (⟨customSchedule security, secret, matrix, msg⟩, security + 2)) ∧
    Negligible (fun security =>
      (ProbComp.eval (lyubashevskySignBoundedNative (fun _ => [true])
        (lyubashevskySignInput (customSchedule security)
          (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) [], security + 2)) none).toNNReal) := by
  refine ⟨isPPTOn_lyubashevskySignSchedule (p := customSchedule) (K := fun s => s + 2)
    (by unfold customSchedule; fun_prop) (by fun_prop)
    (ComputableInPolyTime.const [true]), ?_⟩
  exact negligible_lyubashevskySignSchedule_failure (p := customSchedule)
    (K := fun s => s + 2) (η := fun _ => 1) (c := 2 / 3)
    (by norm_num)
    (fun _ => by dsimp only [customSchedule]; decide)
    (fun _ => by dsimp only [customSchedule]; decide)
    (fun _ => by dsimp only [customSchedule]; rw [← NNReal.coe_le_coe]; push_cast; norm_num)
    (fun s => by omega)
    (by dsimp only [customSchedule]; negligible)
    (fun _ => Matrix.of fun _ _ => 1) (fun _ _ _ => by simp only [Matrix.of_apply]; norm_num)
    (fun _ => Matrix.of fun _ _ => 1) (fun _ => [true]) (fun _ => [])

/-- At `λ = 0`, the explicit native failure upper bound is strictly below `1`, and by `λ = 6`
(`t = 7`) it is already below `1 / 100`. -/
example :
    ((1 / 2 : ℝ≥0) ^ (0 + 1) +
      (0 + 1 : ℝ≥0) * (lyubashevskySigningParams 0).m *
        (2 * (lyubashevskySigningParams 0).γ + 1) /
          2 ^ (lyubashevskySigningParams 0).width < 1) ∧
    ((1 / 2 : ℝ≥0) ^ (6 + 1) +
      (6 + 1 : ℝ≥0) * (lyubashevskySigningParams 6).m *
        (2 * (lyubashevskySigningParams 6).γ + 1) /
          2 ^ (lyubashevskySigningParams 6).width ≤ 1 / 100) := by
  have hm0 : (lyubashevskySigningParams 0).m = 14 := by decide +kernel
  have hγ0 : (lyubashevskySigningParams 0).γ = 56 := by decide +kernel
  have hw0 : (lyubashevskySigningParams 0).width = 15 := by decide +kernel
  have hm6 : (lyubashevskySigningParams 6).m = 294 := by decide +kernel
  have hγ6 : (lyubashevskySigningParams 6).γ = 8232 := by decide +kernel
  have hw6 : (lyubashevskySigningParams 6).width = 36 := by decide +kernel
  rw [hm0, hγ0, hw0, hm6, hγ6, hw6]
  refine ⟨by norm_num, ?_⟩
  norm_num
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_num

end CslibFrontierTests.Crypto.LyubashevskySigningParameters

end
