/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnly
public import CslibFrontier.Crypto.Computational.SIS.Hermite
public import CslibFrontier.Crypto.Computational.SIS.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Distinct responses to the same ML-DSA challenge

Section 6.2.2 of [CRYSTALS-Dilithium v3.1][BaiEtAl2021Dilithium] treats the case where two
different responses to one challenge recover the same commitment. Subtracting the two
verification equations cancels the public-key term and produces a short nonzero vector in
the kernel of `[I | A]`. The two blocks have the joint bound of equation (8).

The second half of this module provides canonical binary encodings and total decoders for
`ResponsePair`, a direct uniform strict-PPT certificate `isPPT_responseCollisionSolver` for
`responseCollisionSolver` over any polynomial-time parameter family `ResponseBindingFamily`
(realized by a total polynomial-time word-level extractor agreeing with
`ModuleSIS.encodeVec ∘ responseDifference` on arbitrary, including malformed, pair words), and the
resulting asymptotic Hermite normal form Module-SIS security step
`negligible_responseCollisionGame_of_hermiteModuleSIS` in the decoded-signature model.

## Main definitions

* `Cslib.Crypto.MLDSA.CompressedSignature.recover`, `Cslib.Crypto.MLDSA.responseDifference`:
  recovered high bits and the equation (8) integer kernel witness.
* `Cslib.Crypto.MLDSA.ResponsePair`, `Cslib.Crypto.MLDSA.responseCollisionGame`,
  `Cslib.Crypto.MLDSA.responseCollisionSolver`: the fixed-instance collision game and solver.
* `Cslib.Crypto.MLDSA.ResponsePair.encHint`, `Cslib.Crypto.MLDSA.ResponsePair.encSig`,
  `Cslib.Crypto.MLDSA.ResponsePair.encWord`, `Cslib.Crypto.MLDSA.ResponsePair.sigDecoder`,
  `Cslib.Crypto.MLDSA.ResponsePair.wordDecoder`, `Cslib.Crypto.MLDSA.ResponsePair.encode`,
  `Cslib.Crypto.MLDSA.ResponsePair.decode`: canonical word layout, encoding, and total decoder for
  `ResponsePair`.
* `Cslib.Crypto.MLDSA.ResponseBindingFamily`, `Cslib.Crypto.MLDSA.ResponseBindingFamily.IsPolyTime`,
  `Cslib.Crypto.MLDSA.ResponseBindingFamily.Finder`,
  `Cslib.Crypto.MLDSA.ResponseBindingFamily.Finder.IsPPT`,
  `Cslib.Crypto.MLDSA.ResponseBindingFamily.Finder.ofWord`: asymptotic parameter families,
  efficient schedules, and typed/word-level collision finders.

## Main results

* `Cslib.Crypto.MLDSA.isSolution_responseDifference`: distinct decoded responses with the same
  challenge and recovered commitment yield a Hermite Module-SIS solution at equation (8)'s radius.
* `Cslib.Crypto.MLDSA.succProbability_responseCollisionGame_le_hermite`: concrete MSIS bound.
* `Cslib.Crypto.MLDSA.ResponseBindingFamily.Finder.isPPT_ofWord`: raw word-level strict-PPT
  finders induce strict-PPT typed finders via `ResponsePair.decode`.
* `Cslib.Crypto.MLDSA.isPPT_responseCollisionSolver`: direct uniform strict-PPT certificate for
  `responseCollisionSolver`.
* `Cslib.Crypto.MLDSA.negligible_responseCollisionGame_of_hermiteModuleSIS`: asymptotic same-
  challenge response-binding step under `HermiteModuleSIS`.

## References

* [S. Bai et al., *CRYSTALS-Dilithium: Algorithm Specifications and Supporting
  Documentation*, Version 3.1][BaiEtAl2021Dilithium]
* [L. Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature
  Scheme*][DucasEtAl2018]
-/

public section

namespace Cslib.Crypto.MLDSA

open Cslib.Probability

variable {P : Params}

/-- The high bits recovered by the compressed verifier from a decoded signature. -/
@[expose] def CompressedSignature.recover (σ : CompressedSignature P) (d : ℕ) (pk : PublicKey P) :
    Fin P.k → Fin P.n → ℤ :=
  fun i => useHintVec P.q P.γ₂ (σ.h i) (compressedVerifierCommitment P d pk σ.z σ.c i)

private def residual (d : ℕ) (pk : PublicKey P) (σ : CompressedSignature P) :
    Fin P.k → Fin P.n → ZMod P.q :=
  fun i j => hintResidual P.q P.γ₂ (σ.h i j) (compressedVerifierCommitment P d pk σ.z σ.c i j)

private def difference {a n q : ℕ} (x y : Fin a → Fin n → ZMod q) : Fin a → Fin n → ℤ :=
  fun i j => (x i j).valMinAbs - (y i j).valMinAbs

/-- Equation (8)'s integer witness, with the difference of the two hint residuals in the
identity block and the difference of the two responses in the matrix block. -/
def responseDifference (d : ℕ) (pk : PublicKey P) (σ σ' : CompressedSignature P) :
    Fin (P.k + P.ℓ) → Fin P.n → ℤ :=
  Fin.append (difference (residual d pk σ) (residual d pk σ')) (difference σ.z σ'.z)

/-- The same-challenge case of Dilithium v3.1 §6.2.2. Distinct decoded responses recovering
the same commitment yield an integer MSIS solution at the source radius. -/
theorem isSolution_responseDifference (hP : P.Valid) (hγq : 4 * P.γ₂ < P.q)
    (d : ℕ) (pk : PublicKey P) {σ σ' : CompressedSignature P} (hne : σ ≠ σ')
    (hc : σ.c = σ'.c) (hw : σ.recover d pk = σ'.recover d pk)
    (hz : ResponseShort P σ.z) (hz' : ResponseShort P σ'.z) :
    ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix pk.A)
      (max (2 * (P.γ₁ - P.β)) (4 * P.γ₂ + 2)) (responseDifference d pk σ σ') := by
  let : NeZero P.q := ⟨by have := hP.one_lt_q; omega⟩
  let u := residual d pk σ
  let v := residual d pk σ'
  refine ⟨fun he => ?_, ?_, ?_⟩
  · have hzz : σ.z = σ'.z := funext fun i => funext fun j => ZMod.injective_valMinAbs <| by
      simpa only [responseDifference, Fin.append_right, difference, Pi.zero_apply, sub_eq_zero]
        using congrFun (congrFun he (Fin.natAdd P.k i)) j
    exact hne (CompressedSignature.ext hzz (funext fun i => funext fun j =>
      useHint_injective hP.γ₂_pos hP.two_mul_γ₂_dvd hγq _
        (by simpa only [CompressedSignature.recover, useHintVec, hzz, hc] using
          congrFun (congrFun hw i) j)) hc)
  · refine Fin.addCases (fun i j => ?_) (fun i j => ?_)
    · simp only [responseDifference, Fin.append_left, difference, residual]
      have h := abs_hintResidual_valMinAbs_le hP.γ₂_pos hP.two_mul_γ₂_dvd hγq
      have h₁ := h (σ.h i j) (compressedVerifierCommitment P d pk σ.z σ.c i j)
      have h₂ := h (σ'.h i j) (compressedVerifierCommitment P d pk σ'.z σ'.c i j)
      have hmax := Nat.le_max_right (2 * (P.γ₁ - P.β)) (4 * P.γ₂ + 2)
      exact (abs_sub _ _).trans (by omega)
    · simp only [responseDifference, Fin.append_right, difference]
      have h₁ := hz i j
      have h₂ := hz' i j
      have hmax := Nat.le_max_left (2 * (P.γ₁ - P.β)) (4 * P.γ₂ + 2)
      exact (abs_sub _ _).trans (by omega)
  · have hcast : (fun i j => ((responseDifference d pk σ σ' i j : ℤ) : ZMod P.q)) =
        Fin.append (u - v) (σ.z - σ'.z) := funext fun i =>
      Fin.addCases (fun a => funext fun j => by
          simp only [responseDifference, Fin.append_left, difference, Int.cast_sub,
            ZMod.coe_valMinAbs, Pi.sub_apply, u, v])
        (fun b => funext fun j => by
          simp only [responseDifference, Fin.append_right, difference, Int.cast_sub,
            ZMod.coe_valMinAbs, Pi.sub_apply]) i
    have hlinear : moduleSISMap pk.A (σ.z - σ'.z) =
        moduleSISMap pk.A σ.z - moduleSISMap pk.A σ'.z :=
      eq_sub_iff_add_eq.mpr (by rw [← moduleSISMap_add, sub_add_cancel])
    rw [hcast, ModuleSIS.moduleSISMap_hermiteMatrix, hlinear]
    funext i j
    have h := congrArg (fun w : Fin P.k → Fin P.n → ℤ =>
      ((w i j * (2 * P.γ₂ : ℕ) : ℤ) : ZMod P.q)) hw
    simp only [CompressedSignature.recover, useHintVec, useHint_mul_eq_add_hintResidual,
      compressedVerifierCommitment, hc, Pi.sub_apply] at h
    simp only [u, v, residual, compressedVerifierCommitment, hc, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply]
    linear_combination h

/-- A collision finder sees the public matrix and can choose the public vector along with
both decoded signatures. -/
structure ResponsePair (P : Params) where
  /-- Full vector from which the verifier computes the rounded public term. -/
  t : Fin P.k → Fin P.n → ZMod P.q
  /-- First decoded signature. -/
  first : CompressedSignature P
  /-- Second decoded signature. -/
  second : CompressedSignature P

variable (find : Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q) → ProbComp (ResponsePair P))

open Classical in
/-- Draw a uniform matrix. The finder wins by returning distinct short responses to a common
challenge that recover the same commitment under its chosen public vector. -/
@[expose] noncomputable def responseCollisionGame [NeZero P.q] (d : ℕ) : Game :=
  (PMF.uniformOfFintype _).bind fun A => (find A).eval.map fun p =>
    let pk : PublicKey P := ⟨A, p.t⟩
    decide (p.first ≠ p.second ∧ p.first.c = p.second.c ∧
      p.first.recover d pk = p.second.recover d pk ∧ ResponseShort P p.first.z ∧
      ResponseShort P p.second.z)

/-- Run the finder once on the challenge matrix and return its response difference. -/
def responseCollisionSolver (d : ℕ)
    (A : Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q)) :
    ProbComp (Fin (P.k + P.ℓ) → Fin P.n → ℤ) :=
  (fun (p : ResponsePair P) => responseDifference d ⟨A, p.t⟩ p.first p.second) <$> find A

/-- Concrete MSIS bound for the same-challenge, same-commitment case of §6.2.2. -/
theorem succProbability_responseCollisionGame_le_hermite [NeZero P.q] (hP : P.Valid)
    (hγq : 4 * P.γ₂ < P.q) (d : ℕ) :
    (responseCollisionGame find d).succProbability ≤
      Game.succProbability (ModuleSIS.hermiteExperiment (max (2 * (P.γ₁ - P.β)) (4 * P.γ₂ + 2))
        (responseCollisionSolver find d)).eval := by
  classical
  refine Game.succProbability_mono ?_
  simp only [responseCollisionGame, ModuleSIS.hermiteExperiment, ProbComp.eval_bind,
    ProbComp.eval_uniform, responseCollisionSolver, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun A _ =>
    Probability.PMF.map_true_mono _ fun p _ hw => ?_
  obtain ⟨hne, hc, he, hz, hz'⟩ := of_decide_eq_true hw
  exact decide_eq_true (isSolution_responseDifference hP hγq d ⟨A, p.t⟩ hne hc he hz hz')

/-! ### Word-level encodings, native extractor and asymptotic MSIS security -/

section WordLevel

open Turing.MultiTapeTM

private abbrev HintWord := List (List Bool)
private abbrev SigWord := List (List ℕ) × HintWord × List ℕ
private abbrev PairWord := List (List ℕ) × SigWord × SigWord

/-- Canonical encoding of an ML-DSA hint bit-matrix: a framed list of framed Boolean lists. -/
abbrev ResponsePair.encHint : List (List Bool) ↪ List Bool :=
  encList (encList encBool)

/-- Canonical encoding of a decoded compressed signature `(z, h, c)`: framed residue lists of
`z` (`encPolyVecResidues`), framed hint bit-matrix `h` (`ResponsePair.encHint`), and binary
residue list of `c`. -/
abbrev ResponsePair.encSig : List (List ℕ) × List (List Bool) × List ℕ ↪ List Bool :=
  encProd encPolyVecResidues (encProd ResponsePair.encHint (encList encNat))

/-- Canonical encoding of a `ResponsePair` word `(t, (z₁, h₁, c₁), (z₂, h₂, c₂))`: framed
residue lists of `t` (`encPolyVecResidues`), framed first signature word, and second signature
word (`ResponsePair.encSig`). -/
abbrev ResponsePair.encWord :
    List (List ℕ) × (List (List ℕ) × List (List Bool) × List ℕ) ×
      (List (List ℕ) × List (List Bool) × List ℕ) ↪ List Bool :=
  encProd encPolyVecResidues (encProd ResponsePair.encSig ResponsePair.encSig)

private def matRowsDecoder : Decoder encPolyVecResidues :=
  Decoder.list (Decoder.list Decoder.nat)

/-- Total decoder for `ResponsePair.encSig`. -/
@[expose] def ResponsePair.sigDecoder : Decoder ResponsePair.encSig :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.pair (Decoder.list (Decoder.list Decoder.bool)) (Decoder.list Decoder.nat))

/-- Total decoder for `ResponsePair.encWord`. -/
@[expose] def ResponsePair.wordDecoder : Decoder ResponsePair.encWord :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.pair ResponsePair.sigDecoder ResponsePair.sigDecoder)

private def decodePoly (n q : ℕ) (p : List ℕ) : Fin n → ZMod q :=
  fun j => (p.getD j.val 0 : ZMod q)

private def decodePolyVec (k n q : ℕ) (v : List (List ℕ)) : Fin k → Fin n → ZMod q :=
  fun i => decodePoly n q (v.getD i.val [])

private def decodeBoolVec (k n : ℕ) (v : HintWord) : Fin k → Fin n → Bool :=
  fun i j => (v.getD i.val []).getD j.val false

private def decodeSig (P : Params) (s : SigWord) : CompressedSignature P :=
  let (z, h, c) := s
  ⟨decodePolyVec P.ℓ P.n P.q z, decodeBoolVec P.k P.n h, decodePoly P.n P.q c⟩

/-- Canonical binary encoding of a `ResponsePair`: the framed public-vector residue lists
`t` followed by the framed first and second `CompressedSignature` words, each encoding `(z, h, c)`
with `z` and `c` as framed binary canonical residues in `[0, q)` and `h` as a framed list of
framed Boolean lists (`ResponsePair.encWord`). -/
@[expose] def ResponsePair.encode {P : Params} (p : ResponsePair P) : List Bool :=
  ResponsePair.encWord
    (polyVecResidues p.t,
      (polyVecResidues p.first.z, List.ofFn fun i => List.ofFn fun j => p.first.h i j,
        polyResidues p.first.c),
      (polyVecResidues p.second.z, List.ofFn fun i => List.ofFn fun j => p.second.h i j,
        polyResidues p.second.c))

/-- Total decoder for `ResponsePair.encode`: decodes via `ResponsePair.wordDecoder`, defaults
missing entries to `0` (or `false`), ignores excess entries, and reduces natural residues modulo
`P.q`. -/
@[expose] def ResponsePair.decode (P : Params) (w : List Bool) : ResponsePair P :=
  let (t, (z₁, h₁, c₁), (z₂, h₂, c₂)) := ResponsePair.wordDecoder.decode w
  ⟨fun i j => ((t.getD i.val []).getD j.val 0 : ZMod P.q),
    ⟨fun i j => ((z₁.getD i.val []).getD j.val 0 : ZMod P.q),
      fun i j => (h₁.getD i.val []).getD j.val false,
      fun j => (c₁.getD j.val 0 : ZMod P.q)⟩,
    ⟨fun i j => ((z₂.getD i.val []).getD j.val 0 : ZMod P.q),
      fun i j => (h₂.getD i.val []).getD j.val false,
      fun j => (c₂.getD j.val 0 : ZMod P.q)⟩⟩

private theorem decodePoly_polyResidues {n q : ℕ} [NeZero q] (f : Fin n → ZMod q) :
    decodePoly n q (polyResidues f) = f := by
  funext j
  simp [decodePoly, polyResidues, List.getD_eq_getElem?_getD]

private theorem decodePolyVec_polyVecResidues {k n q : ℕ} [NeZero q]
    (v : Fin k → Fin n → ZMod q) :
    decodePolyVec k n q (polyVecResidues v) = v := by
  funext i
  simpa [decodePolyVec, polyVecResidues, List.getD_eq_getElem?_getD] using
    decodePoly_polyResidues (v i)

/-- Decoding inverts `ResponsePair.encode` for every nonzero modulus. -/
@[simp] theorem ResponsePair.decode_encode {P : Params} [NeZero P.q] (p : ResponsePair P) :
    ResponsePair.decode P (ResponsePair.encode p) = p := by
  rcases p with ⟨t, ⟨z₁, h₁, c₁⟩, ⟨z₂, h₂, c₂⟩⟩
  have hhint {k n : ℕ} (h : Fin k → Fin n → Bool) :
      (fun i j => ((List.ofFn fun i' : Fin k => List.ofFn fun j' : Fin n => h i' j').getD i.val
        []).getD j.val false) = h :=
    funext fun i => funext fun j => by simp only [List.getD_ofFn]
  simp only [ResponsePair.decode, ResponsePair.encode, ResponsePair.wordDecoder.decode_enc,
    ResponsePair.mk.injEq]
  exact ⟨decodePolyVec_polyVecResidues t,
    CompressedSignature.ext (decodePolyVec_polyVecResidues z₁) (hhint h₁)
      (decodePoly_polyResidues c₁),
    CompressedSignature.ext (decodePolyVec_polyVecResidues z₂) (hhint h₂)
      (decodePoly_polyResidues c₂)⟩

/-- `ResponsePair.encode` is injective for every nonzero modulus. -/
theorem ResponsePair.encode_injective {P : Params} [NeZero P.q] :
    Function.Injective (ResponsePair.encode (P := P)) :=
  Function.LeftInverse.injective (ResponsePair.decode_encode (P := P))

/-! #### Native scalar and polynomial operations -/

private def power2RoundHighRes (q d r : ℕ) : ℕ :=
  let r' := r % q
  let r₀ := valMinAbsResidue (2 ^ min (q.size + 1) d) r'
  (((r' : ℤ) - r₀) % (q : ℤ)).toNat

private def decomposeNat (q γ₂ r : ℕ) : ℤ × ℤ :=
  let r' := r % q
  let α := 2 * γ₂
  let r₀ := valMinAbsResidue α r'
  if (r' : ℤ) - r₀ = (q : ℤ) - 1 then (0, r₀ - 1)
  else (((((r' : ℤ) - r₀).toNat / α : ℕ) : ℤ), r₀)

private def useHintNat (q γ₂ : ℕ) (h : Bool) (r : ℕ) : ℤ :=
  let m := (q - 1) / (2 * γ₂)
  let p := decomposeNat q γ₂ r
  if h then
    (((if 0 < p.2 then p.1 + 1 else p.1 - 1) % (m : ℤ)).toNat : ℤ)
  else p.1

private def hintResidualCentered (q γ₂ : ℕ) (h : Bool) (r : ℕ) : ℤ :=
  valMinAbsResidue q (((useHintNat q γ₂ h r * (2 * γ₂ : ℕ) - ((r % q : ℕ) : ℤ)) % (q : ℤ)).toNat)

private def padPoly (n q : ℕ) (p : List ℕ) : List ℕ :=
  (List.range n).map fun j => p.getD j 0 % q

private def padPolyVec (k n q : ℕ) (v : List (List ℕ)) : List (List ℕ) :=
  (List.range k).map fun i => padPoly n q (v.getD i [])

private def padBoolVec (k n : ℕ) (v : HintWord) : HintWord :=
  (List.range k).map fun i => (List.range n).map fun j => (v.getD i []).getD j false

private def normalizePairWord (n q k ℓ : ℕ) (w : List Bool) : List Bool :=
  let (t, (z₁, h₁, c₁), (z₂, h₂, c₂)) := ResponsePair.wordDecoder.decode w
  ResponsePair.encWord (padPolyVec k n q t,
    (padPolyVec ℓ n q z₁, padBoolVec k n h₁, padPoly n q c₁),
    (padPolyVec ℓ n q z₂, padBoolVec k n h₂, padPoly n q c₂))

private def sigResiduals (n q k ℓ γ₂ : ℕ) (aRows : List (List (List ℕ)))
    (tHigh : List (List ℕ)) (s : SigWord) : List (List ℤ) :=
  let (z, h, c) := s
  let z' := padPolyVec ℓ n q z
  let c' := padPoly n q c
  (List.range k).map fun i =>
    let r := subResidues q (negacyclicInnerResidues n q (aRows.getD i []) z')
      (negacyclicMulResidues n q c' (tHigh.getD i []))
    (List.range n).map fun j =>
      hintResidualCentered q γ₂ ((h.getD i []).getD j false) (r.getD j 0)

private def responseDifferenceFlat (n q k ℓ γ₂ d : ℕ) (aRows : List (List (List ℕ)))
    (pw : PairWord) : List ℤ :=
  let (t, s₁, s₂) := pw
  let tHigh := (List.range k).map fun i =>
    (List.range n).map fun j => power2RoundHighRes q d ((t.getD i []).getD j 0)
  let u := sigResiduals n q k ℓ γ₂ aRows tHigh s₁
  let v := sigResiduals n q k ℓ γ₂ aRows tHigh s₂
  let left := (List.range k).map fun i =>
    (List.range n).map fun j => (u.getD i []).getD j 0 - (v.getD i []).getD j 0
  let right := (List.range ℓ).map fun i =>
    (List.range n).map fun j =>
      valMinAbsResidue q ((s₁.1.getD i []).getD j 0) -
        valMinAbsResidue q ((s₂.1.getD i []).getD j 0)
  (left ++ right).flatten

/-- Total word-level equation (8) extractor: reads the expanded `k × ℓ` module matrix from
`matrixWord` and the pair `(t, σ, σ')` from `pairWord` via total decoders, and writes the
`ModuleSIS.encodeVec` representation of `responseDifference`. -/
private def responseDifferenceWord (n q k ℓ γ₂ d : ℕ) (matrixWord pairWord : List Bool) :
    List Bool :=
  let aRows := ModuleLWE.entryResidues k ℓ n (matRowsDecoder.decode matrixWord)
  encList encIntBin
    (responseDifferenceFlat n q k ℓ γ₂ d aRows (ResponsePair.wordDecoder.decode pairWord))

/-! #### Exact agreement with typed `responseDifference` -/

private theorem valMinAbs_pow_min {q d r : ℕ} (hr : r < q) :
    ((r : ℤ) : ZMod (2 ^ min (q.size + 1) d)).valMinAbs = ((r : ℤ) : ZMod (2 ^ d)).valMinAbs := by
  rcases le_total d (q.size + 1) with hle | hge
  · rw [min_eq_right hle]
  · rw [min_eq_left hge]
    have hpow : q < 2 ^ q.size := Nat.lt_size_self q
    have eval (m : ℕ) (hm : q.size + 1 ≤ m) : ((r : ℤ) : ZMod (2 ^ m)).valMinAbs = (r : ℤ) := by
      have hle' : 2 ^ q.size ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
      rw [← valMinAbsResidue_eq]
      dsimp only [valMinAbsResidue]
      rw [ite_eq_right (by positivity), Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
    rw [eval (q.size + 1) le_rfl, eval d hge]

private theorem power2RoundHighRes_eq {q : ℕ} [NeZero q] (d r : ℕ) :
    power2RoundHighRes q d r =
      ((((power2Round q d (r : ZMod q)).1 * (2 ^ d : ℕ) : ℤ) : ZMod q)).val := by
  have hval : (r : ZMod q).val = r % q := ZMod.val_natCast q r
  have hr₀ : valMinAbsResidue (2 ^ min (q.size + 1) d) (r % q) =
      (power2Round q d (r : ZMod q)).2 := by
    rw [valMinAbsResidue_eq, valMinAbs_pow_min (Nat.mod_lt r (NeZero.pos q)), ← hval]
    rfl
  have hrec := power2Round_high_mul_add_low (d := d) (r : ZMod q)
  dsimp only [power2RoundHighRes]
  rw [hr₀, ← hval]
  have hsub : ((r : ZMod q).val : ℤ) - (power2Round q d (r : ZMod q)).2 =
      (power2Round q d (r : ZMod q)).1 * (2 ^ d : ℕ) := by omega
  rw [hsub, ← ZMod.val_intCast, Int.toNat_natCast]

private theorem decomposeNat_eq {q γ₂ : ℕ} (hγ : 0 < γ₂) (r : ℕ) :
    decomposeNat q γ₂ r = decompose q γ₂ (r : ZMod q) := by
  have hval : (r : ZMod q).val = r % q := ZMod.val_natCast q r
  have hr₀ : valMinAbsResidue (2 * γ₂) (r % q) =
      (((r : ZMod q).val : ℤ) : ZMod (2 * γ₂)).valMinAbs := by
    rw [valMinAbsResidue_eq, hval]
  have hnonneg : 0 ≤ ((r % q : ℕ) : ℤ) - valMinAbsResidue (2 * γ₂) (r % q) := by
    dsimp only [valMinAbsResidue]
    rw [ite_eq_right (by omega)]
    have hlt := Nat.mod_lt (r % q) (by omega : 0 < 2 * γ₂)
    by_cases hsmall : r % q ≤ γ₂
    · have hmod : r % q % (2 * γ₂) = r % q := Nat.mod_eq_of_lt (by omega)
      rw [hmod, ite_eq_left (by omega)]
      omega
    · split_ifs <;> omega
  dsimp only [decomposeNat, decompose]
  rw [hr₀, hval]
  split_ifs with hw
  · rfl
  · congr 1
    rw [Int.natCast_ediv, Int.toNat_of_nonneg (by rw [← hval, ← hr₀, hval]; exact hnonneg)]

private theorem useHintNat_eq {q γ₂ : ℕ} (hγ : 0 < γ₂) (hγq : 4 * γ₂ < q)
    (h : Bool) (r : ℕ) :
    useHintNat q γ₂ h r = useHint q γ₂ h (r : ZMod q) := by
  have hm : (0 : ℤ) < ((q - 1) / (2 * γ₂) : ℕ) := by
    exact_mod_cast Nat.div_pos (by omega) (by omega)
  cases h <;> simp only [useHintNat, useHint, decomposeNat_eq hγ, highBits, lowBits,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hpos : 0 < (decompose q γ₂ (r : ZMod q)).2 <;>
    simp only [hpos, ↓reduceIte] <;>
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')

private theorem hintResidualCentered_eq {q γ₂ : ℕ} [NeZero q] (hγ : 0 < γ₂) (hγq : 4 * γ₂ < q)
    (h : Bool) (r : ℕ) :
    hintResidualCentered q γ₂ h r = (hintResidual q γ₂ h (r : ZMod q)).valMinAbs := by
  rw [hintResidualCentered, useHintNat_eq hγ hγq, valMinAbsResidue_eq, Int.cast_natCast]
  congr 1
  have hcast :
      (((useHint q γ₂ h (r : ZMod q) * (2 * γ₂ : ℕ) - ((r % q : ℕ) : ℤ)) % (q : ℤ)).toNat :
        ZMod q) =
      (((useHint q γ₂ h (r : ZMod q) * (2 * γ₂ : ℕ) - ((r % q : ℕ) : ℤ)) : ℤ) : ZMod q) := by
    rw [← ZMod.val_intCast, Int.toNat_natCast, ZMod.natCast_zmod_val]
  rw [hcast, hintResidual, Int.cast_sub, Int.cast_natCast, ZMod.natCast_mod]

private theorem padPoly_eq_polyResidues {n q : ℕ} (p : List ℕ) :
    padPoly n q p = polyResidues (decodePoly n q p) := by
  simp only [padPoly, polyResidues, decodePoly, List.map_range_eq_ofFn, ZMod.val_natCast]

private theorem padPolyVec_eq_polyVecResidues {k n q : ℕ} (v : List (List ℕ)) :
    padPolyVec k n q v = polyVecResidues (decodePolyVec k n q v) := by
  simp only [padPolyVec, polyVecResidues, decodePolyVec, List.map_range_eq_ofFn,
    padPoly_eq_polyResidues]

private theorem padBoolVec_eq_ofFn (k n : ℕ) (v : HintWord) :
    padBoolVec k n v = List.ofFn fun i : Fin k => List.ofFn fun j : Fin n =>
      (v.getD i.val []).getD j.val false := by
  simp only [padBoolVec, List.map_range_eq_ofFn]

private theorem normalizePairWord_eq {P : Params} (w : List Bool) :
    normalizePairWord P.n P.q P.k P.ℓ w = ResponsePair.encode (ResponsePair.decode P w) := by
  rcases hdec : ResponsePair.wordDecoder.decode w with ⟨t, ⟨z₁, h₁, c₁⟩, ⟨z₂, h₂, c₂⟩⟩
  simp only [normalizePairWord, ResponsePair.encode, ResponsePair.decode, hdec,
    padPolyVec_eq_polyVecResidues, padBoolVec_eq_ofFn, padPoly_eq_polyResidues]
  rfl

private theorem list_ofFn_flattenPolyVec {m n : ℕ} (z : Fin m → Fin n → ℤ) :
    List.ofFn (flattenPolyVec z) =
      (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => z i j).flatten := by
  rw [List.ofFn_mul]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    congrArg List.ofFn (funext fun j => ?_)))
  have hp : (⟨i.val * n + j.val, by nlinarith [i.isLt, j.isLt]⟩ : Fin (m * n)) =
      finProdFinEquiv (i, j) :=
    Fin.ext (by simp only [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm])
  rw [hp, flattenPolyVec_apply]

private theorem sigResiduals_eq {P : Params} (hP : P.Valid) (hγq : 4 * P.γ₂ < P.q) (d : ℕ)
    (A : Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q)) (t : List (List ℕ)) (s : SigWord) :
    let : NeZero P.q := ⟨by have := hP.one_lt_q; omega⟩
    let pk : PublicKey P := ⟨A, decodePolyVec P.k P.n P.q t⟩
    let tHigh := (List.range P.k).map fun i =>
      (List.range P.n).map fun j => power2RoundHighRes P.q d ((t.getD i []).getD j 0)
    sigResiduals P.n P.q P.k P.ℓ P.γ₂ (List.ofFn fun i => polyVecResidues (A i)) tHigh s =
      List.ofFn fun i : Fin P.k => List.ofFn fun j : Fin P.n =>
        (residual d pk (decodeSig P s) i j).valMinAbs := by
  let : NeZero P.q := ⟨by have := hP.one_lt_q; omega⟩
  let pk : PublicKey P := ⟨A, decodePolyVec P.k P.n P.q t⟩
  rcases s with ⟨z, h, c⟩
  simp only [sigResiduals, List.map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  have hr : subResidues P.q
      (negacyclicInnerResidues P.n P.q ((List.ofFn fun i' => polyVecResidues (A i')).getD i.val [])
        (padPolyVec P.ℓ P.n P.q z))
      (negacyclicMulResidues P.n P.q (padPoly P.n P.q c)
        ((List.ofFn fun i' : Fin P.k => List.ofFn fun j : Fin P.n =>
          power2RoundHighRes P.q d ((t.getD i'.val []).getD j.val 0)).getD i.val [])) =
      polyResidues (compressedVerifierCommitment P d pk (decodePolyVec P.ℓ P.n P.q z)
        (decodePoly P.n P.q c) i) := by
    simp only [padPolyVec_eq_polyVecResidues, padPoly_eq_polyResidues,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some,
      Fin.eta, power2RoundHighRes_eq, negacyclicInnerResidues_polyVecResidues]
    exact (congrArg (subResidues P.q _)
      (negacyclicMulResidues_ofFn (NeZero.pos P.q) (decodePoly P.n P.q c)
        (publicKeyHighTerm P d pk i))).trans (subResidues_polyResidues _ _)
  rw [hr]
  refine congrArg List.ofFn (funext fun j => ?_)
  simp only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dite_true,
    Option.getD_some, hintResidualCentered_eq hP.γ₂_pos hγq, ZMod.natCast_zmod_val, residual,
    decodeSig, decodeBoolVec, pk]

private theorem responseDifferenceWord_eq {P : Params} (hP : P.Valid) (hγq : 4 * P.γ₂ < P.q) (d : ℕ)
    (A : Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q)) (pairWord : List Bool) :
    responseDifferenceWord P.n P.q P.k P.ℓ P.γ₂ d (ModuleSIS.encodeMatrix A) pairWord =
      ModuleSIS.encodeVec (responseDifference d ⟨A, (ResponsePair.decode P pairWord).t⟩
        (ResponsePair.decode P pairWord).first (ResponsePair.decode P pairWord).second) := by
  let : NeZero P.q := ⟨by have := hP.one_lt_q; omega⟩
  rw [responseDifferenceWord, matRowsDecoder, ModuleLWE.entryResidues_encodeMatrix,
    ModuleSIS.encodeVec, SIS.encodeVec, list_ofFn_flattenPolyVec]
  rcases hdec : ResponsePair.wordDecoder.decode pairWord with ⟨t, ⟨z₁, h₁, c₁⟩, ⟨z₂, h₂, c₂⟩⟩
  refine congrArg (encList encIntBin) (congrArg List.flatten ?_)
  have hdp : ResponsePair.decode P pairWord =
      ⟨decodePolyVec P.k P.n P.q t, decodeSig P (z₁, h₁, c₁), decodeSig P (z₂, h₂, c₂)⟩ := by
    simp only [ResponsePair.decode, hdec]
    rfl
  rw [hdp]
  have hu := sigResiduals_eq hP hγq d A t (z₁, h₁, c₁)
  have hv := sigResiduals_eq hP hγq d A t (z₂, h₂, c₂)
  dsimp only [responseDifferenceFlat]
  rw [hu, hv]
  clear hu hv
  simp only [List.map_range_eq_ofFn, ← List.ofFn_fin_append]
  refine congrArg List.ofFn (funext fun i => ?_)
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left, responseDifference, difference, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, a.isLt, dite_true, Option.getD_some]
    refine congrArg List.ofFn (funext fun j => ?_)
    simp only [j.isLt, dite_true, Option.getD_some]
  · simp only [Fin.append_right, responseDifference, difference, decodeSig, decodePolyVec,
      decodePoly, valMinAbsResidue_eq, Int.cast_natCast]

/-! #### Polynomial-time certificates -/

section PolyTime

open ComputableInPolyTime

private theorem cpt_getD2 {α β : Type} {input : α ↪ List Bool} {encB : β ↪ List Bool}
    {v : α → List (List β)} {i j : α → ℕ}
    (hv : ComputableInPolyTime v input (encList (encList encB)))
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (d : β) :
    ComputableInPolyTime (fun x => ((v x).getD (i x) []).getD (j x) d) input encB :=
  listGetDWithInput (listGetDWithInput hv hi []) hj d

private theorem cpt_tab2 {α β : Type} {input : α ↪ List Bool} {encB : β ↪ List Bool}
    {k n : α → ℕ} {g : (α × ℕ) × ℕ → β} (hk : ComputableInPolyTime k input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hg : ComputableInPolyTime g (encProd (encProd input encUnary) encUnary) encB) :
    ComputableInPolyTime (fun x => (List.range (k x)).map fun i =>
      (List.range (n x)).map fun j => g ((x, i), j)) input (encList (encList encB)) :=
  listTabulate hk (listTabulate (hn.comp (fst input encUnary)) hg)

private theorem cpt_power2RoundHighRes {α : Type} {input : α ↪ List Bool} {q d r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hd : ComputableInPolyTime d input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => power2RoundHighRes (q x) (d x) (r x)) input encNat :=
  let hcap := unary_add' (binary_size.comp hq) (const 1)
  let hr' := binary_mod' hr hq
  let hr₀ := ComputableInPolyTime.valMinAbsResidue
    (binary_two_pow.comp (binary_min_unary' hcap hd)) hr'
  intBin_emodNat' (intBin_sub' (intBin_natCast.comp hr') hr₀) hq

private theorem cpt_decomposeNat {α : Type} {input : α ↪ List Bool} {q γ₂ r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hγ₂ : ComputableInPolyTime γ₂ input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => decomposeNat (q x) (γ₂ x) (r x)) input
      (encProd encIntBin encIntBin) := by
  have hα := binary_mul' (const 2) hγ₂
  have hr₀ := ComputableInPolyTime.valMinAbsResidue hα (binary_mod' hr hq)
  have hdiff := intBin_sub' (intBin_natCast.comp (binary_mod' hr hq)) hr₀
  have hcond : ComputableInPolyTime (fun x =>
      decide (((r x % q x : ℕ) : ℤ) - valMinAbsResidue (2 * γ₂ x) (r x % q x) = (q x : ℤ) - 1))
      input encBool :=
    (intBin_isZero.comp (intBin_sub' hdiff
      (intBin_sub' (intBin_natCast.comp hq) (const 1)))).of_enc_eq
      fun _ => congrArg encBool (by simp only [Function.comp_apply, sub_eq_zero])
  have hwrap := (const (encOut := encIntBin) (0 : ℤ)).prod (intBin_sub' hr₀ (const 1))
  have hdiv := intBin_natCast.comp (binary_div' (intBin_toNat.comp hdiff) hα)
  exact (hcond.ite' hwrap (hdiv.prod hr₀)).of_enc_eq fun _ =>
    congrArg (encProd encIntBin encIntBin) (by
      simp only [decomposeNat, Function.comp_apply, decide_eq_true_eq])

private theorem cpt_hintResidualCentered {α : Type} {input : α ↪ List Bool} {q γ₂ r : α → ℕ}
    {h : α → Bool} (hq : ComputableInPolyTime q input encNat)
    (hγ₂ : ComputableInPolyTime γ₂ input encNat) (hh : ComputableInPolyTime h input encBool)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => hintResidualCentered (q x) (γ₂ x) (h x) (r x)) input
      encIntBin := by
  have hdec := cpt_decomposeNat hq hγ₂ hr
  have hα := binary_mul' (const 2) hγ₂
  have hm := binary_div' (binary_sub' hq (const 1)) hα
  have hstep : ComputableInPolyTime (fun x =>
      if 0 < (decomposeNat (q x) (γ₂ x) (r x)).2
      then (decomposeNat (q x) (γ₂ x) (r x)).1 + 1
      else (decomposeNat (q x) (γ₂ x) (r x)).1 - 1) input encIntBin :=
    ((intBin_lt' (const 0) hdec.snd').ite' (intBin_add' hdec.fst' (const 1))
      (intBin_sub' hdec.fst' (const 1))).of_enc_eq fun _ =>
      congrArg encIntBin (by simp only [decide_eq_true_eq])
  have huse : ComputableInPolyTime (fun x => useHintNat (q x) (γ₂ x) (h x) (r x)) input
      encIntBin :=
    (hh.ite' (intBin_natCast.comp (intBin_emodNat' hstep hm)) hdec.fst').of_enc_eq fun _ =>
      congrArg encIntBin (by simp only [useHintNat, Function.comp_apply])
  exact ComputableInPolyTime.valMinAbsResidue hq (intBin_emodNat' (intBin_sub'
    (intBin_mul' huse (intBin_natCast.comp hα))
    (intBin_natCast.comp (binary_mod' hr hq))) hq)

private theorem cpt_padPoly {α : Type} {input : α ↪ List Bool} {n q : α → ℕ} {p : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hq : ComputableInPolyTime q input encNat)
    (hp : ComputableInPolyTime p input (encList encNat)) :
    ComputableInPolyTime (fun x => padPoly (n x) (q x) (p x)) input (encList encNat) :=
  listTabulate hn <| binary_mod'
    (listGetDWithInput (hp.comp (fst input encUnary)) (snd input encUnary) 0)
    (hq.comp (fst input encUnary))

private theorem cpt_padPolyVec {α : Type} {input : α ↪ List Bool} {k n q : α → ℕ}
    {v : α → List (List ℕ)} (hk : ComputableInPolyTime k input encUnary)
    (hn : ComputableInPolyTime n input encUnary) (hq : ComputableInPolyTime q input encNat)
    (hv : ComputableInPolyTime v input encPolyVecResidues) :
    ComputableInPolyTime (fun x => padPolyVec (k x) (n x) (q x) (v x)) input
      encPolyVecResidues :=
  listTabulate hk <| cpt_padPoly (hn.comp (fst input encUnary)) (hq.comp (fst input encUnary))
    (listGetDWithInput (hv.comp (fst input encUnary)) (snd input encUnary) [])

private theorem cpt_padBoolVec {α : Type} {input : α ↪ List Bool} {k n : α → ℕ}
    {v : α → HintWord} (hk : ComputableInPolyTime k input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hv : ComputableInPolyTime v input ResponsePair.encHint) :
    ComputableInPolyTime (fun x => padBoolVec (k x) (n x) (v x)) input ResponsePair.encHint :=
  let hf2 := fst (encProd input encUnary) encUnary
  cpt_tab2 hk hn <| cpt_getD2 (hv.comp ((fst input encUnary).comp hf2))
    ((snd input encUnary).comp hf2) (snd (encProd input encUnary) encUnary) false

private theorem cpt_sigResiduals {α : Type} {input : α ↪ List Bool} {n q k ℓ γ₂ : α → ℕ}
    {aRows : α → List (List (List ℕ))} {tHigh : α → List (List ℕ)} {s : α → SigWord}
    (hn : ComputableInPolyTime n input encUnary) (hq : ComputableInPolyTime q input encNat)
    (hk : ComputableInPolyTime k input encUnary) (hℓ : ComputableInPolyTime ℓ input encUnary)
    (hγ₂ : ComputableInPolyTime γ₂ input encNat)
    (ha : ComputableInPolyTime aRows input (encList encPolyVecResidues))
    (ht : ComputableInPolyTime tHigh input encPolyVecResidues)
    (hs : ComputableInPolyTime s input ResponsePair.encSig) :
    ComputableInPolyTime
      (fun x => sigResiduals (n x) (q x) (k x) (ℓ x) (γ₂ x) (aRows x) (tHigh x) (s x))
      input (encList (encList encIntBin)) := by
  have hf1 := fst input encUnary
  have hs1 := snd input encUnary
  have hf2 := fst (encProd input encUnary) encUnary
  have hs2 := snd (encProd input encUnary) encUnary
  have hr := ComputableInPolyTime.subResidues (hq.comp hf1)
    (ComputableInPolyTime.negacyclicInnerResidues (hn.comp hf1) (hq.comp hf1)
      (listGetDWithInput (ha.comp hf1) hs1 []) ((cpt_padPolyVec hℓ hn hq hs.fst').comp hf1))
    (Cslib.computableInPolyTime_negacyclicMulResidues.comp
      (((hn.comp hf1).prod (hq.comp hf1)).prod
        (((cpt_padPoly hn hq hs.snd'.snd').comp hf1).prod
          (listGetDWithInput (ht.comp hf1) hs1 []))))
  exact cpt_tab2 hk hn <| cpt_hintResidualCentered
    (hq.comp (hf1.comp hf2)) (hγ₂.comp (hf1.comp hf2))
    (cpt_getD2 (hs.snd'.fst'.comp (hf1.comp hf2)) (hs1.comp hf2) hs2 false)
    (listGetDWithInput (hr.comp hf2) hs2 0)

private theorem computableInPolyTime_responseDifferenceWord {α : Type} {input : α ↪ List Bool}
    {n q k ℓ γ₂ d : α → ℕ} {matrixWord pairWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hq : ComputableInPolyTime q input encNat)
    (hk : ComputableInPolyTime k input encUnary) (hℓ : ComputableInPolyTime ℓ input encUnary)
    (hγ₂ : ComputableInPolyTime γ₂ input encNat) (hd : ComputableInPolyTime d input encNat)
    (hmat : ComputableInPolyTime matrixWord input encBits)
    (hpair : ComputableInPolyTime pairWord input encBits) :
    ComputableInPolyTime
      (fun x => responseDifferenceWord (n x) (q x) (k x) (ℓ x) (γ₂ x) (d x)
        (matrixWord x) (pairWord x))
      input encBits := by
  have ha := entryResidues hk hℓ hn (matRowsDecoder.computableInPolyTime.comp hmat)
  have hpw := ResponsePair.wordDecoder.computableInPolyTime.comp hpair
  have hf1 := fst input encUnary
  have hs1 := snd input encUnary
  have hf2 := fst (encProd input encUnary) encUnary
  have hs2 := snd (encProd input encUnary) encUnary
  have hctx := hf1.comp hf2
  have htHigh := cpt_tab2 hk hn <| cpt_power2RoundHighRes (hq.comp hctx) (hd.comp hctx)
    (cpt_getD2 (hpw.fst'.comp hctx) (hs1.comp hf2) hs2 0)
  have hleft := cpt_tab2 hk hn <| intBin_sub'
    (cpt_getD2 ((cpt_sigResiduals hn hq hk hℓ hγ₂ ha htHigh hpw.snd'.fst').comp hctx)
      (hs1.comp hf2) hs2 0)
    (cpt_getD2 ((cpt_sigResiduals hn hq hk hℓ hγ₂ ha htHigh hpw.snd'.snd').comp hctx)
      (hs1.comp hf2) hs2 0)
  have hright := cpt_tab2 hℓ hn <| intBin_sub'
    (ComputableInPolyTime.valMinAbsResidue (hq.comp hctx)
      (cpt_getD2 (hpw.snd'.fst'.fst'.comp hctx) (hs1.comp hf2) hs2 0))
    (ComputableInPolyTime.valMinAbsResidue (hq.comp hctx)
      (cpt_getD2 (hpw.snd'.snd'.fst'.comp hctx) (hs1.comp hf2) hs2 0))
  exact ((flatten encIntBin).comp ((listAppend (encList encIntBin)).comp
    (hleft.prod hright))).of_enc_eq fun _ => rfl

end PolyTime

/-! #### Asymptotic family and Hermite Module-SIS security -/

/-- An asymptotic family of ML-DSA parameters for the same-challenge response-binding game,
equipped with the validity and `4 γ₂ < q` side conditions of Dilithium v3.1 §6.2.2 at every
security parameter. -/
structure ResponseBindingFamily where
  /-- ML-DSA parameter set at each security parameter. -/
  params : ℕ → Params
  /-- Dropped low-order public-key bits `d` at each security parameter. -/
  d : ℕ → ℕ
  /-- Validity side conditions at every security parameter. -/
  valid : ∀ κ, (params κ).Valid
  /-- Bucket separation `4 γ₂ < q` at every security parameter. -/
  four_mul_γ₂_lt_q : ∀ κ, 4 * (params κ).γ₂ < (params κ).q

namespace ResponseBindingFamily

variable (F : ResponseBindingFamily)

/-- Every parameter set in `F` has a nonzero modulus. -/
instance hq (κ : ℕ) : NeZero (F.params κ).q :=
  ⟨by have := (F.valid κ).one_lt_q; omega⟩

/-- The induced Hermite normal form Module-SIS parameter family at equation (8)'s radius
`max (2 * (γ₁ - β)) (4 * γ₂ + 2)`. -/
@[expose] def msisParams : ModuleSISParams where
  n κ := (F.params κ).n
  d κ := (F.params κ).k
  k κ := (F.params κ).ℓ
  q κ := (F.params κ).q
  β κ := max (2 * ((F.params κ).γ₁ - (F.params κ).β)) (4 * (F.params κ).γ₂ + 2)
  hq := F.hq

/-- Polynomial-time computability of the six parameter schedules needed by the response-binding
MSIS reduction: unary dimensions `(n, k, ℓ)` and binary arithmetic parameters `(q, γ₂, d)`. -/
structure IsPolyTime : Prop where
  /-- Ring degree `n` is computable in unary. -/
  n : ComputableInPolyTime (fun κ => (F.params κ).n) encUnary encUnary
  /-- Matrix row count `k` is computable in unary. -/
  k : ComputableInPolyTime (fun κ => (F.params κ).k) encUnary encUnary
  /-- Matrix column count `ℓ` is computable in unary. -/
  ℓ : ComputableInPolyTime (fun κ => (F.params κ).ℓ) encUnary encUnary
  /-- Modulus `q` is computable in binary. -/
  q : ComputableInPolyTime (fun κ => (F.params κ).q) encUnary encNat
  /-- Low-order rounding range `γ₂` is computable in binary. -/
  γ₂ : ComputableInPolyTime (fun κ => (F.params κ).γ₂) encUnary encNat
  /-- Dropped low-order bit count `d` is computable in binary. -/
  d : ComputableInPolyTime F.d encUnary encNat

/-- A family of typed response-collision finders for `F`. -/
abbrev Finder : Type :=
  (κ : ℕ) →
    Matrix (Fin (F.params κ).k) (Fin (F.params κ).ℓ) (Fin (F.params κ).n → ZMod (F.params κ).q) →
    ProbComp (ResponsePair (F.params κ))

/-- A finder family is uniform strict PPT when one strict-PPT machine reads `F.msisParams.encInput`
and writes `ResponsePair.encode` of its returned pair. -/
@[expose] def Finder.IsPPT {F : ResponseBindingFamily} (find : F.Finder) : Prop :=
  IsPPTOn F.msisParams.encInput encBits fun x =>
    ResponsePair.encode <$> find x.secParam x.matrix

/-- Turn a raw word-level finder (which may output malformed bitstrings) into a typed `F.Finder`
using `ModuleSIS.encodeMatrix` and the total decoder `ResponsePair.decode`. -/
@[expose] def Finder.ofWord (findWord : ℕ → List Bool → ProbComp (List Bool)) : F.Finder :=
  fun κ A => ResponsePair.decode (F.params κ) <$> findWord κ (ModuleSIS.encodeMatrix A)

private theorem cpt_inputWords {F : ResponseBindingFamily} :
    ComputableInPolyTime (ModuleSISParams.Input.words (M := F.msisParams))
      F.msisParams.encInput (encProd encUnary encBits) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem cpt_inputSecParam {F : ResponseBindingFamily} :
    ComputableInPolyTime (fun p : F.msisParams.Input × List Bool => p.1.secParam)
      (encProd F.msisParams.encInput encBits) encUnary :=
  (cpt_inputWords (F := F)).fst'.comp (ComputableInPolyTime.fst F.msisParams.encInput encBits)

/-- A uniform strict-PPT raw word finder induces a uniform strict-PPT typed `F.Finder`. -/
theorem Finder.isPPT_ofWord {F : ResponseBindingFamily} (hF : F.IsPolyTime)
    {findWord : ℕ → List Bool → ProbComp (List Bool)}
    (hfind : IsPPTOn (encProd encUnary encBits) encBits fun p => findWord p.1 p.2) :
    (Finder.ofWord F findWord).IsPPT := by
  have hκ := cpt_inputSecParam (F := F)
  have hdec := ResponsePair.wordDecoder.computableInPolyTime.comp
    (ComputableInPolyTime.snd F.msisParams.encInput encBits)
  let padSig {f : F.msisParams.Input × List Bool → SigWord}
      (hs : ComputableInPolyTime f (encProd F.msisParams.encInput encBits) ResponsePair.encSig) :=
    (cpt_padPolyVec (hF.ℓ.comp hκ) (hF.n.comp hκ) (hF.q.comp hκ) hs.fst').prod
      ((cpt_padBoolVec (hF.k.comp hκ) (hF.n.comp hκ) hs.snd'.fst').prod
        (cpt_padPoly (hF.n.comp hκ) (hF.q.comp hκ) hs.snd'.snd'))
  refine ((hfind.preprocess (cpt_inputWords (F := F))).map_with
    (f := fun (x : F.msisParams.Input) w => normalizePairWord (F.params x.secParam).n
      (F.params x.secParam).q (F.params x.secParam).k (F.params x.secParam).ℓ w)
    (((cpt_padPolyVec (hF.k.comp hκ) (hF.n.comp hκ) (hF.q.comp hκ) hdec.fst').prod
      ((padSig hdec.snd'.fst').prod (padSig hdec.snd'.snd'))).of_enc_eq fun _ => rfl)).congr
    fun x => ?_
  dsimp only [Finder.ofWord, ModuleSISParams.Input.words, ResponseBindingFamily.msisParams]
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, normalizePairWord_eq]

end ResponseBindingFamily

/-- **Direct uniform strict-PPT certificate for `responseCollisionSolver`.** When the parameter
schedules of `F` are computable in polynomial time and `find` is uniform strict PPT, the
equation (8) solver family `fun κ => responseCollisionSolver (find κ) (F.d κ)` is a uniform
strict-PPT Hermite normal form Module-SIS solver. -/
theorem isPPT_responseCollisionSolver {F : ResponseBindingFamily} (hF : F.IsPolyTime)
    {find : F.Finder} (hfind : find.IsPPT) :
    ModuleSISParams.HermiteSolver.IsPPT (M := F.msisParams)
      (fun κ => responseCollisionSolver (find κ) (F.d κ)) := by
  have hκ := ResponseBindingFamily.cpt_inputSecParam (F := F)
  refine (IsPPTOn.map_with
    (f := fun (x : F.msisParams.Input) w => responseDifferenceWord (F.params x.secParam).n
      (F.params x.secParam).q (F.params x.secParam).k (F.params x.secParam).ℓ
      (F.params x.secParam).γ₂ (F.d x.secParam) (ModuleSIS.encodeMatrix x.matrix) w)
    hfind ((computableInPolyTime_responseDifferenceWord
      (hF.n.comp hκ) (hF.q.comp hκ) (hF.k.comp hκ) (hF.ℓ.comp hκ) (hF.γ₂.comp hκ) (hF.d.comp hκ)
      ((ResponseBindingFamily.cpt_inputWords (F := F)).snd'.comp
        (ComputableInPolyTime.fst F.msisParams.encInput encBits))
      (ComputableInPolyTime.snd F.msisParams.encInput encBits)).of_enc_eq fun _ => rfl)).congr
    fun x => ?_
  simp only [responseCollisionSolver, ResponseBindingFamily.msisParams, ProbComp.eval_map,
    PMF.map_comp, Function.comp_def]
  exact congrArg (PMF.map · _) (funext fun p =>
    (responseDifferenceWord_eq (F.valid x.secParam) (F.four_mul_γ₂_lt_q x.secParam)
      (F.d x.secParam) x.matrix (ResponsePair.encode p)).trans (by rw [ResponsePair.decode_encode]))

/-- Asymptotic same-challenge response-binding step of [BaiEtAl2021Dilithium], Section 6.2.2
(equation (8)), in the decoded-signature model: for any polynomial-time `ResponseBindingFamily`
`F`, if `HermiteModuleSIS F.msisParams` holds, then every uniform strict-PPT finder has negligible
success probability in `responseCollisionGame`.

This is a standalone step for the same-challenge, same-commitment case on decoded semantic
signatures with a caller-chosen public vector `t`; it does not cover the SHAKE256 collision branch
or FIPS 204 byte codecs (see `CslibFrontier.Crypto.Computational.MLDSA.FIPS204ResponseBinding`),
signing queries, or the full EUF-CMA/SUF-CMA theorem. Unlike the source's fixed-parameter concrete
bound, the statement is asymptotic over `F` against uniform classical strict-PPT adversaries. -/
theorem negligible_responseCollisionGame_of_hermiteModuleSIS {F : ResponseBindingFamily}
    (hF : F.IsPolyTime) (hMSIS : HermiteModuleSIS F.msisParams) {find : F.Finder}
    (hfind : find.IsPPT) :
    Negligible fun κ => (responseCollisionGame (find κ) (F.d κ)).succProbability :=
  negligible_of_le (hMSIS _ (isPPT_responseCollisionSolver hF hfind)) fun κ =>
    succProbability_responseCollisionGame_le_hermite (find κ)
      (F.valid κ) (F.four_mul_γ₂_lt_q κ) (F.d κ)

end WordLevel

end Cslib.Crypto.MLDSA
