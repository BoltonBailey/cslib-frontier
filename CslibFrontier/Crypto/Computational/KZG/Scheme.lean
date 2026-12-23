/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KZG
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Word-Level KZG Polynomial Commitments and Uniform Strict-PPT Certificates

Word-level realization of the Kate–Zaverucha–Goldberg (KZG) polynomial commitment scheme
([KateZaveruchaGoldberg2010]) over any `P : Cslib.Crypto.PairingGroupFamily`, bridging the
algebraic operations of `CslibFrontier/Crypto/Protocols/KZG.lean`:

1. **SRS encodings, setup, and instance bundling (`KZGSRSWord`, `kzgSRSToWord`, `encKZGSRS`,
   `KZGInstance`, `KZGOpeningWord`, `kzgSetupWord`, `kzgSampleInstance`):** bit-string encodings
   via `dec_structure`/`enc_structure`, `decodeKZGSRSWord`, deterministic polynomial-time SRS
   generation (`computableInPolyTime_kzgSetupWord`), and approximate uniform `sampleExp`-based PPT
   setup within statistical distance `1 / 2 ^ n` (`closeTo_kzgSampleInstance`).
2. **Word-level commitments (`kzgCommitWord`, `kzgCommitG1Word`):**
   computes commitments in `G₀` and `G₁` via `PrimeOrderGroupFamily.groupMsmWord` over
   `Polynomial.ofNatCoeffList` with `ComputableInPolyTime` certificates.
3. **Word-level opening, verification, completeness, and homomorphism (`kzgOpenSingleWord`,
   `kzgVerifySingleWord`, `kzgOpenMultiWord`, `kzgVerifyMultiWord`):** reuses
   `BonehBoyenSig.polyProd`, `BonehBoyenSig.polyDivLinear`, `Polynomial.evalCoeffListMod`,
   `PrimeOrderGroupFamily.negModNat`, and `PrimeOrderGroupFamily.invModNat` for exact encoding
   bridges to `kzgCommit`, `kzgOpenSingle`, `kzgVerifySingle`, `kzgOpenMulti`, and
   `kzgVerifyMulti` (with `kzgVerifyMultiWord` enforcing matching SRS power-table lengths,
   `ptsYs.length < srsW.g1Pow.length`, and pairwise distinct evaluation points modulo
   `P.G₀.order d`), word-level additive/scalar commitment and opening homomorphisms, single- and
   multi-point completeness (`kzgVerifySingleWord_openSingleWord`,
   `kzgVerifyMultiWord_openMultiWord`), and singleton batch agreement
   (`kzgVerifyMultiWord_singleton`).

## References

* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010].
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open Probability Protocols Protocols.KZG Polynomial Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

section Encodings

/-- Raw word representation of a KZG structured reference string: lists of bit-string group
elements for `[τ ^ i]₀` and `[τ ^ i]₁`, plus `[τ]₁`. -/
@[ext] structure KZGSRSWord where
  /-- Encoded `G₀` powers `[τ ^ i]₀` for `0 ≤ i ≤ deg`. -/
  g0Pow : List (List Bool)
  /-- Encoded `G₁` trapdoor point `[τ]₁`. -/
  g1Tau : List Bool
  /-- Encoded `G₁` powers `[τ ^ i]₁` for `0 ≤ i ≤ deg`. -/
  g1Pow : List (List Bool)
  deriving DecidableEq

/-- Framed bit-string encoding of `KZGSRSWord` and its total decoder. -/
dec_structure encKZGSRSWord kzgSRSWordDecoder : KZGSRSWord where
  g0Pow : (Decoder.list Decoder.bits),
  g1Tau : Decoder.bits,
  g1Pow : (Decoder.list Decoder.bits)

/-- Word-level opening record `(value, proof)` with natural residue `value` and encoded `G₀`
proof word. -/
@[ext] structure KZGOpeningWord where
  /-- Claimed evaluation residue modulo `P.G₀.order desc`. -/
  value : ℕ
  /-- Encoded proof group element in `P.G₀`. -/
  proof : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `KZGOpeningWord`: binary value followed by proof bit string. -/
enc_structure encKZGOpeningWord : KZGOpeningWord where
  value : encNat,
  proof : encBits

/-- Convert a typed `KZGSRS P desc d` to its canonical `KZGSRSWord`. -/
@[expose] def kzgSRSToWord {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (srs : KZGSRS P desc d) : KZGSRSWord where
  g0Pow := List.ofFn fun i => P.G₀.encode desc (srs.g0Pow i)
  g1Tau := P.G₁.encode desc srs.g1Tau
  g1Pow := List.ofFn fun i => P.G₁.encode desc (srs.g1Pow i)

theorem kzgSRSToWord_injective (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) :
    Function.Injective (kzgSRSToWord (P := P) (desc := desc) (d := d)) := by
  rintro ⟨a0, at1, a1⟩ ⟨b0, bt1, b1⟩ h
  simp only [kzgSRSToWord, KZGSRSWord.mk.injEq] at h
  congr 1
  · exact funext fun i => P.G₀.encode_injective desc (congrFun (List.ofFn_injective h.1) i)
  · exact P.G₁.encode_injective desc h.2.1
  · exact funext fun i => P.G₁.encode_injective desc (congrFun (List.ofFn_injective h.2.2) i)

/-- Canonical injective bit-string encoding of `KZGSRS P desc d`. -/
@[expose] def encKZGSRS (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) :
    KZGSRS P desc d ↪ List Bool where
  toFun srs := encKZGSRSWord (kzgSRSToWord srs)
  inj' := encKZGSRSWord.injective.comp (kzgSRSToWord_injective P desc d)

/-- Decode any bit string into a `KZGSRSWord`, inverting `encKZGSRSWord`. -/
@[expose] def decodeKZGSRSWord (w : List Bool) : KZGSRSWord :=
  kzgSRSWordDecoder.decode w

theorem decodeKZGSRSWord_encKZGSRSWord (srsW : KZGSRSWord) :
    decodeKZGSRSWord (encKZGSRSWord srsW) = srsW :=
  kzgSRSWordDecoder.decode_enc srsW

@[simp] theorem decodeKZGSRSWord_encKZGSRS (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (srs : KZGSRS P desc d) :
    decodeKZGSRSWord (encKZGSRS P desc d srs) = kzgSRSToWord srs :=
  decodeKZGSRSWord_encKZGSRSWord (kzgSRSToWord srs)

/-- Decoding a bit string to `KZGSRSWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_decodeKZGSRSWord :
    ComputableInPolyTime decodeKZGSRSWord encBits encKZGSRSWord :=
  kzgSRSWordDecoder.computableInPolyTime

/-- Bundled public KZG parameters: group parameters `desc`, max degree `degree`, and SRS. -/
structure KZGInstance (P : PairingGroupFamily) where
  /-- Public pairing-group parameters. -/
  desc : P.G₀.Desc
  /-- Supported maximum polynomial degree `d`. -/
  degree : ℕ
  /-- Structured reference string for degree `d`. -/
  srs : KZGSRS P desc degree

/-- Encoding of a `KZGInstance`: `P.G₀.encDesc`, unary `degree`, and `encKZGSRS`. -/
enc_structure encKZGInstance (P : PairingGroupFamily) : KZGInstance P where
  desc : P.G₀.encDesc,
  degree : encUnary,
  srs : (encKZGSRS P desc degree) using (encKZGSRS P desc degree).injective

/-- Encoding of a `KZGInstance` paired with a natural-number list (polynomial coefficients or
evaluation points). -/
abbrev encKZGNatListInput (P : PairingGroupFamily) :
    (KZGInstance P × List ℕ) ↪ List Bool :=
  encProd (encKZGInstance P) (encList encNat)

end Encodings

section SRSSetup

/-- Deterministic word-level SRS generation from group description `d`, unary degree bound `deg`,
and natural trapdoor `τ`. -/
@[expose] def kzgSetupWord (P : PairingGroupFamily) (d : P.G₀.Desc) (deg τ : ℕ) : KZGSRSWord :=
  let q := P.G₀.order d
  let g0 := P.G₀.encode d (P.G₀.generator d)
  let g1 := P.G₁.encode d (P.G₁.generator d)
  { g0Pow := (List.range (deg + 1)).map fun i => P.G₀.smul (d, powMod q τ i, g0)
    g1Tau := P.G₁.smul (d, τ, g1)
    g1Pow := (List.range (deg + 1)).map fun i => P.G₁.smul (d, powMod q τ i, g1) }

theorem kzgSetupWord_eq_toWord (P : PairingGroupFamily) (d : P.G₀.Desc) (deg τ : ℕ) :
    kzgSetupWord P d deg τ =
      kzgSRSToWord (KZGSRS.setup P d deg (τ : ZMod (P.G₀.order d))) := by
  have hpow (i : ℕ) :
      ((powMod (P.G₀.order d) τ i : ℕ) : ZMod (P.G₀.order d)) = (τ : ZMod (P.G₀.order d)) ^ i := by
    rw [powMod_of_ne_zero (P.G₀.prime_order d).ne_zero, ZMod.natCast_mod, Nat.cast_pow]
  refine KZGSRSWord.ext ?_ (by simp [kzgSetupWord, kzgSRSToWord, KZGSRS.setup, P.G₁.smul_encode])
    ?_ <;>
    exact List.ext_getElem (by simp [kzgSetupWord, kzgSRSToWord]) fun i _ _ => by
      simp only [kzgSetupWord, kzgSRSToWord, KZGSRS.setup, List.getElem_map, List.getElem_range,
        List.getElem_ofFn, P.G₀.smul_encode, P.G₁.smul_encode, hpow]

private theorem computableInPolyTime_kzgSetupPow (P : PairingGroupFamily)
    (G : P.G₀.Companion) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ =>
        (List.range (p.2.1 + 1)).map fun i =>
          G.smul (p.1, powMod (P.G₀.order p.1) p.2.2 i, G.encode p.1 (G.generator p.1)))
      (encProd P.G₀.encDesc (encProd encUnary encNat)) (encList encBits) := by
  let E := encProd P.G₀.encDesc (encProd encUnary encNat)
  refine ComputableInPolyTime.mapWith (encP := E) (encA := encUnary) (encB := encBits)
    (f := fun q : (P.G₀.Desc × ℕ × ℕ) × ℕ =>
      G.smul (q.1.1, powMod (P.G₀.order q.1.1) q.1.2.2 q.2, G.encode q.1.1 (G.generator q.1.1)))
    ?_ .id' (by realize_ppt)
  have hqd : ComputableInPolyTime (fun q : (P.G₀.Desc × ℕ × ℕ) × ℕ => q.1.1)
      (encProd E encUnary) P.G₀.encDesc := by fun_prop
  exact G.computableInPolyTime_smul.comp
    (hqd.prod ((computableInPolyTime_powMod (P.G₀.computableInPolyTime_order.comp hqd) (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))).prod
      (G.computableInPolyTime_encode_generator hqd)))

/-- Word-level KZG SRS setup is computable in polynomial time in `(d, deg, τ)` with `deg` in
unary and `τ` in binary. -/
@[fun_prop] theorem computableInPolyTime_kzgSetupWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × ℕ × ℕ => kzgSetupWord P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encUnary encNat)) encKZGSRSWord := by
  have _ := P.G₁.computableInPolyTime_smul
  have _ := P.G₁.computableInPolyTime_generator
  exact (encKZGSRSWord_mk_polyTime (computableInPolyTime_kzgSetupPow P P.G₀.self) (by realize_ppt)
    (computableInPolyTime_kzgSetupPow P P.G₁)).of_enc_eq fun _ => rfl

/-- Fair-coin PPT `KZGInstance` sampler drawing `τ ← P.G₀.sampleExp n d`. -/
@[expose] noncomputable def kzgSampleInstance (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (deg : ℕ) : ProbComp (KZGInstance P) := do
  let τ ← P.G₀.sampleExp n d
  return ⟨d, deg, KZGSRS.setup P d deg (τ : ZMod (P.G₀.order d))⟩

/-- `kzgSampleInstance` is uniformly strict PPT in `(1^n, d, 1^deg)`. -/
theorem isPPTOn_kzgSampleInstance (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encUnary)) (encKZGInstance P)
      fun p => kzgSampleInstance P p.1 p.2.1 p.2.2 := by
  unfold kzgSampleInstance
  refine (P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).bind_with ?_
  refine (encKZGInstance_mk_polyTime P (by fun_prop) (by fun_prop) ?_).isPPTOn
  exact ((ComputableInPolyTime.of_enc_eq .id' fun _ => rfl).comp
    (by realize_ppt : ComputableInPolyTime (fun q : (ℕ × P.G₀.Desc × ℕ) × ℕ =>
      kzgSetupWord P q.1.2.1 q.1.2.2 q.2) _ encKZGSRSWord)).of_enc_eq fun q => by
    simp [encKZGSRS, kzgSetupWord_eq_toWord]

/-- Statistical closeness of `kzgSampleInstance P n d deg` to the ideal uniform-trapdoor
`KZGInstance` distribution within `1 / 2 ^ n`. -/
theorem closeTo_kzgSampleInstance (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (deg : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map
        fun τ => ⟨d, deg, KZGSRS.setup P d deg τ⟩)
      (ProbComp.eval (kzgSampleInstance P n d deg)) (1 / 2 ^ n : ℝ≥0) := by
  have h := (P.G₀.closeTo_uniform_sampleExp n d).map fun τ =>
    (⟨d, deg, KZGSRS.setup P d deg τ⟩ : KZGInstance P)
  rw [PMF.map_comp] at h
  simpa only [kzgSampleInstance, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp,
    Function.comp_def] using h

end SRSSetup

section Commitments

private theorem groupMsmWord_ofNatCoeffList {F : PrimeOrderGroupFamily} (d : F.Desc) (k : ℕ)
    (coeffs : List ℕ) (G : Fin (k + 1) → F.Carrier d) :
    F.groupMsmWord d coeffs (List.ofFn fun i => F.encode d (G i)) =
      F.encode d (∑ i : Fin (k + 1), (ofNatCoeffList (F.order d) coeffs).coeff i.val • G i) := by
  rw [F.groupMsmWord_ofFn_nat]
  exact congrArg (F.encode d) <| Finset.sum_congr rfl fun _ _ => by
    simp only [ofNatCoeffList, coeff_ofCoeffList, ← Nat.cast_zero (R := ZMod (F.order d)),
      List.getD_map]

/-- Word-level KZG commitment in `G₀`. -/
def kzgCommitWord (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (coeffs : List ℕ) : List Bool :=
  P.G₀.groupMsmWord d coeffs srsW.g0Pow

/-- Word-level auxiliary KZG commitment in `G₁`. -/
def kzgCommitG1Word (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (coeffs : List ℕ) : List Bool :=
  P.G₁.toFamily.groupMsmWord d coeffs srsW.g1Pow

theorem kzgCommitWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (coeffs : List ℕ) :
    kzgCommitWord P d (kzgSRSToWord srs) coeffs =
      P.G₀.encode d (kzgCommit srs (ofNatCoeffList (P.G₀.order d) coeffs)) :=
  groupMsmWord_ofNatCoeffList d deg coeffs srs.g0Pow

theorem kzgCommitG1Word_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (coeffs : List ℕ) :
    kzgCommitG1Word P d (kzgSRSToWord srs) coeffs =
      P.G₁.encode d (kzgCommitG1 srs (ofNatCoeffList (P.G₀.order d) coeffs)) :=
  groupMsmWord_ofNatCoeffList (F := P.G₁.toFamily) d deg coeffs srs.g1Pow

@[local fun_prop]
private theorem computableInPolyTime_kzgSRSToWord (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {inst : α → KZGInstance P}
    (hinst : ComputableInPolyTime inst enc (encKZGInstance P)) :
    ComputableInPolyTime (fun a => kzgSRSToWord (inst a).srs) enc encKZGSRSWord :=
  (computableInPolyTime_decodeKZGSRSWord.comp (encKZGInstance_srs_polyTime P hinst)).of_enc_eq
    fun _ => by simp only [Function.comp_apply, decodeKZGSRSWord_encKZGSRS]

/-- `kzgCommitWord` on a `KZGInstance` and binary coefficient list is computable in polynomial time.
-/
@[fun_prop] theorem computableInPolyTime_kzgCommitWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : KZGInstance P × List ℕ => kzgCommitWord P p.1.desc (kzgSRSToWord p.1.srs) p.2)
      (encKZGNatListInput P) encBits :=
  P.G₀.computableInPolyTime_groupMsmWord_on (by realize_ppt) (by realize_ppt) (by realize_ppt)
    fun _ _ he => (List.mem_ofFn.mp he).elim fun _ hi => ⟨_, hi⟩

/-- `kzgCommitG1Word` on a `KZGInstance` and binary coefficient list is computable in polynomial
time. -/
@[fun_prop] theorem computableInPolyTime_kzgCommitG1Word (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : KZGInstance P × List ℕ => kzgCommitG1Word P p.1.desc (kzgSRSToWord p.1.srs) p.2)
      (encKZGNatListInput P) encBits :=
  P.G₁.toFamily.computableInPolyTime_groupMsmWord_on (by realize_ppt) (by realize_ppt)
    (by realize_ppt) fun _ _ he => (List.mem_ofFn.mp he).elim fun _ hi => ⟨_, hi⟩

end Commitments

section ModularPoly

private theorem ofNatCoeffList_polyProd_negModNat (q : ℕ) [NeZero q] (pts : List ℕ) :
    ofNatCoeffList q (BonehBoyenSig.polyProd q 1 (pts.map (PrimeOrderGroupFamily.negModNat q))) =
      (pts.map fun z : ℕ => X - C (z : ZMod q)).prod := by
  simp only [BonehBoyenSig.polyProd, NeZero.ne q, ↓reduceIte, ofNatCoeffList,
    PrimeOrderGroupFamily.ofCoeffList_foldl_polyMulLinear, List.map_cons, List.map_nil,
    ZMod.natCast_mod, Nat.cast_one, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil,
    map_one, mul_zero, add_zero, mul_one, List.map_map, Function.comp_def,
    PrimeOrderGroupFamily.negModNat_natCast, map_neg, sub_eq_add_neg]

/-- Synthetic-division specification for `BonehBoyenSig.polyDivLinear` at
`PrimeOrderGroupFamily.negModNat q z`: when `q` is prime, the quotient represents `kzgQuotient`
at `(z : ZMod q)` and the remainder casts to the evaluation at `(z : ZMod q)`. -/
theorem polyDivLinear_negModNat_spec {q : ℕ} [Fact (Nat.Prime q)] (z : ℕ)
    (coeffs : List ℕ) :
    let res := BonehBoyenSig.polyDivLinear q (PrimeOrderGroupFamily.negModNat q z) coeffs
    ofNatCoeffList q res.1 = kzgQuotient (ofNatCoeffList q coeffs) (z : ZMod q) ∧
      (res.2 : ZMod q) = (ofNatCoeffList q coeffs).eval (z : ZMod q) := by
  have hpoly := BonehBoyenSig.ofCoeffList_polyDivLinear
    (m := PrimeOrderGroupFamily.negModNat q z) (Fact.out : Nat.Prime q).pos coeffs
  rw [PrimeOrderGroupFamily.negModNat_natCast, map_neg, ← sub_eq_add_neg] at hpoly
  have heval : ((BonehBoyenSig.polyDivLinear q (PrimeOrderGroupFamily.negModNat q z) coeffs).2 :
      ZMod q) = (ofNatCoeffList q coeffs).eval (z : ZMod q) := by
    simpa [ofNatCoeffList] using (congrArg (Polynomial.eval (z : ZMod q)) hpoly).symm
  refine ⟨mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero (z : ZMod q)) ?_, heval⟩
  rw [kzgQuotient_mul_X_sub_C, ← heval]
  simpa [ofNatCoeffList, mul_comm] using eq_sub_of_add_eq hpoly.symm

/-- Encoding of a list of `(point, value)` pairs for modular Lagrange interpolation and multi-point
KZG verification. -/
abbrev encEvalPointList : List (ℕ × ℕ) ↪ List Bool :=
  encList (encProd encNat encNat)

private def lagrangeTermMod (q : ℕ) (pts : List ℕ) (zy : ℕ × ℕ) : List ℕ :=
  let others := pts.filter fun w => !(w % q == zy.1 % q)
  let numPoly := BonehBoyenSig.polyProd q 1 (others.map (PrimeOrderGroupFamily.negModNat q))
  let coeff :=
    zy.2 * PrimeOrderGroupFamily.invModNat q (Polynomial.evalCoeffListMod q zy.1 numPoly) % q
  scaleCoeffListMod q coeff numPoly

private def interpPolyMod (q : ℕ) (ptsYs : List (ℕ × ℕ)) : List ℕ :=
  let pts := ptsYs.map Prod.fst
  ptsYs.foldl (fun acc zy => addCoeffListMod q acc (lagrangeTermMod q pts zy)) []

private theorem lagrangeTermMod_inv (q : ℕ) (pts : List ℕ) (zy : ℕ × ℕ) :
    (lagrangeTermMod q pts zy).length ≤ pts.length + 1 ∧
      ∀ a ∈ lagrangeTermMod q pts zy, a < max q 1 :=
  ⟨by simpa [lagrangeTermMod, scaleCoeffListMod_length] using
      (BonehBoyenSig.polyProd_length_le q 1 _).trans
        (Nat.add_le_add_right (by simpa using List.length_filter_le _ pts) 1),
    fun _ => scaleCoeffListMod_lt _ _ _⟩

private theorem ofNatCoeffList_lagrangeTermMod {q : ℕ} [Fact (Nat.Prime q)] {pts : List ℕ}
    (hnodup : (pts.map (Nat.cast : ℕ → ZMod q)).Nodup) {z y : ℕ} :
    ofNatCoeffList q (lagrangeTermMod q pts (z, y)) =
      C (y : ZMod q) *
        _root_.Lagrange.basis (pts.map (Nat.cast : ℕ → ZMod q)).toFinset id (z : ZMod q) := by
  let S := (pts.map (Nat.cast : ℕ → ZMod q)).toFinset
  let others := pts.filter fun w => !(w % q == z % q)
  let numPoly := BonehBoyenSig.polyProd q 1 (others.map (PrimeOrderGroupFamily.negModNat q))
  have htoFinset : (others.map (Nat.cast : ℕ → ZMod q)).toFinset = S.erase (z : ZMod q) := by
    ext x
    simp only [others, S, List.mem_toFinset, List.mem_map, List.mem_filter, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, ← ZMod.natCast_eq_natCast_iff', Finset.mem_erase]
    grind
  have hnum : ofNatCoeffList q numPoly = ∏ w ∈ S.erase (z : ZMod q), (X - C w) := by
    rw [ofNatCoeffList_polyProd_negModNat, ← htoFinset,
      List.prod_toFinset _ (hnodup.sublist (List.filter_sublist.map _)), List.map_map]
    rfl
  have hdenom : (Polynomial.evalCoeffListMod q z numPoly : ZMod q) =
      ∏ w ∈ S.erase (z : ZMod q), ((z : ZMod q) - w) := by
    simpa [ofNatCoeffList, Polynomial.natCast_evalCoeffListMod, eval_prod] using
      congrArg (eval (z : ZMod q)) hnum
  have hne0 : (Polynomial.evalCoeffListMod q z numPoly : ZMod q) ≠ 0 :=
    hdenom ▸ Finset.prod_ne_zero_iff.mpr fun w hw =>
      sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm
  dsimp only [lagrangeTermMod]
  rw [ofNatCoeffList_scaleCoeffListMod, smul_eq_C_mul, ZMod.natCast_mod, Nat.cast_mul,
    PrimeOrderGroupFamily.invModNat_cast hne0, hdenom, hnum, map_mul, mul_assoc,
    ← Finset.prod_inv_distrib, map_prod, ← Finset.prod_mul_distrib, _root_.Lagrange.basis]
  rfl

private theorem ofNatCoeffList_interpPolyMod {q : ℕ} [Fact (Nat.Prime q)] {ptsYs : List (ℕ × ℕ)}
    (hnodup : (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod q)).Nodup)
    (y : ZMod q → ZMod q) (hy : ∀ p ∈ ptsYs, y (p.1 : ZMod q) = (p.2 : ZMod q)) :
    ofNatCoeffList q (interpPolyMod q ptsYs) =
      _root_.Lagrange.interpolate (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod q)).toFinset id y := by
  have hfold (init : List ℕ) (l : List (ℕ × ℕ)) :
      ofNatCoeffList q (l.foldl (fun acc zy =>
          addCoeffListMod q acc (lagrangeTermMod q (ptsYs.map Prod.fst) zy)) init) =
        ofNatCoeffList q init +
          (l.map fun zy => ofNatCoeffList q (lagrangeTermMod q (ptsYs.map Prod.fst) zy)).sum := by
    induction l generalizing init with
    | nil => simp
    | cons _ _ ih => simp [ih, ofNatCoeffList_addCoeffListMod, add_assoc]
  rw [interpPolyMod, hfold, show ofNatCoeffList q [] = 0 by simp [ofNatCoeffList], zero_add,
    _root_.Lagrange.interpolate_apply, List.sum_toFinset _ hnodup, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  simpa only [Function.comp_def, List.map_map, hy p hp] using
    ofNatCoeffList_lagrangeTermMod (pts := ptsYs.map Prod.fst)
      (by simpa only [List.map_map, Function.comp_def] using hnodup)

@[local fun_prop]
private theorem computableInPolyTime_lagrangeTermMod (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {pts : α → List ℕ} {zy : α → ℕ × ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hzy : ComputableInPolyTime zy enc (encProd encNat encNat)) :
    ComputableInPolyTime (fun a => lagrangeTermMod (P.G₀.order (d a)) (pts a) (zy a)) enc
      (encList encNat) := by
  realize_ppt [lagrangeTermMod]

@[local fun_prop]
private theorem computableInPolyTime_interpPolyMod (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {ptsYs : α → List (ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hptsYs : ComputableInPolyTime ptsYs enc encEvalPointList) :
    ComputableInPolyTime (fun a => interpPolyMod (P.G₀.order (d a)) (ptsYs a)) enc
      (encList encNat) :=
  ComputableInPolyTime.foldlWith_inv
    (par := fun a => (d a, (ptsYs a).map Prod.fst)) (init := fun _ => ([] : List ℕ))
    (step := fun p acc zy =>
      addCoeffListMod (P.G₀.order p.1) acc (lagrangeTermMod (P.G₀.order p.1) p.2 zy))
    (by realize_ppt) hptsYs (by realize_ppt) (by realize_ppt)
    (fun a acc => acc.length ≤ (ptsYs a).length + 1 ∧ ∀ x ∈ acc, x < P.G₀.order (d a))
    (fun _ => ⟨by simp, by simp⟩)
    (fun a _ zy _ ⟨hacc1, _⟩ =>
      ⟨addCoeffListMod_length .. ▸ max_le hacc1
        (by simpa using (lagrangeTermMod_inv (P.G₀.order (d a)) ((ptsYs a).map Prod.fst) zy).1),
      fun _ hx => by simpa [max_eq_left (P.G₀.prime_order (d a)).one_lt.le] using
        addCoeffListMod_lt _ _ _ hx⟩)
    (size := fun a => ((ptsYs a).length + 1) * (2 * (encNat (P.G₀.order (d a))).length + 1))
    (by growth_poly [P.G₀.computableInPolyTime_order.comp hd])
    (fun _ _ ⟨h1, h2⟩ =>
      length_encList_le_mul encNat h1 fun x hx => length_encNat_mono (h2 x hx).le)

private def multiQuotientMod (q : ℕ) (pts coeffs : List ℕ) : List ℕ :=
  pts.foldl
    (fun cur z => (BonehBoyenSig.polyDivLinear q (PrimeOrderGroupFamily.negModNat q z) cur).1)
    coeffs

private theorem ofNatCoeffList_multiQuotientMod {q : ℕ} [Fact (Nat.Prime q)] {pts : List ℕ}
    (hnodup : (pts.map fun z : ℕ => (z : ZMod q)).Nodup) (coeffs : List ℕ) :
    ofNatCoeffList q (multiQuotientMod q pts coeffs) =
      kzgMultiQuotient (ofNatCoeffList q coeffs)
        (pts.map fun z : ℕ => (z : ZMod q)).toFinset := by
  unfold multiQuotientMod
  induction pts generalizing coeffs with
  | nil => simp [kzgMultiQuotient_empty]
  | cons z zs ih =>
    obtain ⟨hz, hzs⟩ := List.nodup_cons.mp hnodup
    rw [List.foldl_cons, ih hzs, (polyDivLinear_negModNat_spec z coeffs).1]
    simpa only [List.map_cons, List.toFinset_cons] using
      kzgMultiQuotient_kzgQuotient _ (by simpa using hz)

@[local fun_prop]
private theorem computableInPolyTime_multiQuotientMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {pts coeffs : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hcoeffs : ComputableInPolyTime coeffs enc (encList encNat)) :
    ComputableInPolyTime (fun a => multiQuotientMod (q a) (pts a) (coeffs a)) enc
      (encList encNat) :=
  ComputableInPolyTime.foldlWith_inv (encA := encNat)
    (step := fun q' cur z =>
      (BonehBoyenSig.polyDivLinear q' (PrimeOrderGroupFamily.negModNat q' z) cur).1)
    hq hpts hcoeffs (by realize_ppt)
    (fun a acc => acc = coeffs a ∨ (acc.length ≤ (coeffs a).length ∧ ∀ x ∈ acc, x < q a))
    (fun _ => Or.inl rfl)
    (fun _ _ _ _ hacc =>
      Or.inr ⟨hacc.elim (fun h => h ▸ BonehBoyenSig.polyDivLinear_quot_length_le _)
      fun h => (BonehBoyenSig.polyDivLinear_quot_length_le _).trans h.1,
      fun _ => BonehBoyenSig.mem_polyDivLinear_quot_lt⟩)
    (size := fun a => (encList encNat (coeffs a)).length +
      (coeffs a).length * (2 * (encNat (q a)).length + 1))
    (by growth_poly)
    (fun _ _ hacc => hacc.elim (fun h => h ▸ Nat.le_add_right _ _) fun ⟨hl, hlt⟩ =>
      (length_encList_le_mul encNat hl fun x hx =>
        length_encNat_mono (hlt x hx).le).trans (Nat.le_add_left _ _))

end ModularPoly

section OpeningAndVerify

/-- Word-level single-point KZG opening: computes evaluation and commitment `kzgCommitWord` to the
synthetic-division quotient `(f - f(z)) / (X - z)` in one pass via `BonehBoyenSig.polyDivLinear`.
-/
def kzgOpenSingleWord (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (coeffs : List ℕ) (z : ℕ) : KZGOpeningWord :=
  let q := P.G₀.order d
  let res := BonehBoyenSig.polyDivLinear q (PrimeOrderGroupFamily.negModNat q z) coeffs
  ⟨res.2, kzgCommitWord P d srsW res.1⟩

/-- Word-level single-point KZG verification: checks `e(C - y • g₀, g₁) = e(π, [τ]₁ - z • g₁)`
on bit-string encodings. -/
@[expose] def kzgVerifySingleWord (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (comm : List Bool) (z y : ℕ) (pi : List Bool) : Bool :=
  let q := P.G₀.order d
  let g0 := P.G₀.encode d (P.G₀.generator d)
  let g1 := P.G₁.encode d (P.G₁.generator d)
  let lhs₀ := P.G₀.add (d, comm, P.G₀.smul (d, q - y % q, g0))
  let lhs := P.pairEncoded (d, lhs₀, g1)
  let rhs₁ := P.G₁.add (d, srsW.g1Tau, P.G₁.smul (d, q - z % q, g1))
  let rhs := P.pairEncoded (d, pi, rhs₁)
  decide (lhs = rhs)

/-- Word-level multi-point KZG opening proof `kzgCommitWord` to `multiQuotientMod`. -/
def kzgOpenMultiWord (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (pts coeffs : List ℕ) : List Bool :=
  kzgCommitWord P d srsW (multiQuotientMod (P.G₀.order d) pts coeffs)

/-- Word-level multi-point KZG verification: checks matching SRS power-table lengths
(`srsW.g0Pow.length = srsW.g1Pow.length`), batch degree bound (`ptsYs.length < srsW.g1Pow.length`),
pairwise distinctness of evaluation points modulo `P.G₀.order d`, and the pairing equation
`e(C - [I_S]₀, g₁) = e(π, [Z_S]₁)` on paired point/value lists `ptsYs` using `interpPolyMod` and
`BonehBoyenSig.polyProd`. -/
def kzgVerifyMultiWord (P : PairingGroupFamily) (d : P.G₀.Desc) (srsW : KZGSRSWord)
    (comm : List Bool) (ptsYs : List (ℕ × ℕ)) (pi : List Bool) : Bool :=
  let q := P.G₀.order d
  let g1 := P.G₁.encode d (P.G₁.generator d)
  let cInterp := kzgCommitWord P d srsW (interpPolyMod q ptsYs)
  let lhs₀ := P.G₀.add (d, comm, P.G₀.smul (d, q - 1, cInterp))
  let lhs := P.pairEncoded (d, lhs₀, g1)
  let zS := kzgCommitG1Word P d srsW
    (BonehBoyenSig.polyProd q 1 ((ptsYs.map Prod.fst).map (PrimeOrderGroupFamily.negModNat q)))
  let rhs := P.pairEncoded (d, pi, zS)
  (srsW.g0Pow.length == srsW.g1Pow.length) &&
    decide (ptsYs.length < srsW.g1Pow.length) &&
    decide ((ptsYs.map fun p => p.1 % q).Nodup) &&
    decide (lhs = rhs)

/-- `kzgVerifyMultiWord` rejects any SRS word whose `G₀` and `G₁` power tables have different
lengths. -/
theorem kzgVerifyMultiWord_eq_false_of_srs_length_ne (P : PairingGroupFamily) (d : P.G₀.Desc)
    (srsW : KZGSRSWord) (comm : List Bool) (ptsYs : List (ℕ × ℕ)) (pi : List Bool)
    (hne : srsW.g0Pow.length ≠ srsW.g1Pow.length) :
    kzgVerifyMultiWord P d srsW comm ptsYs pi = false := by
  simp [kzgVerifyMultiWord, hne]

/-- `kzgVerifyMultiWord` rejects any batch whose length is at least `srsW.g1Pow.length`
(i.e. `deg < ptsYs.length` for a degree-`deg` SRS). -/
theorem kzgVerifyMultiWord_eq_false_of_g1Pow_length_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    (srsW : KZGSRSWord) (comm : List Bool) (ptsYs : List (ℕ × ℕ)) (pi : List Bool)
    (hlen : srsW.g1Pow.length ≤ ptsYs.length) :
    kzgVerifyMultiWord P d srsW comm ptsYs pi = false := by
  simp [kzgVerifyMultiWord, Nat.not_lt.mpr hlen]

/-- `kzgVerifyMultiWord` rejects any batch whose evaluation points are not pairwise distinct modulo
`P.G₀.order d`. -/
theorem kzgVerifyMultiWord_eq_false_of_not_nodup (P : PairingGroupFamily) (d : P.G₀.Desc)
    (srsW : KZGSRSWord) (comm : List Bool) (ptsYs : List (ℕ × ℕ)) (pi : List Bool)
    (hdup : ¬ (ptsYs.map fun p => p.1 % P.G₀.order d).Nodup) :
    kzgVerifyMultiWord P d srsW comm ptsYs pi = false := by
  simp [kzgVerifyMultiWord, hdup]

theorem kzgOpenSingleWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (coeffs : List ℕ) (z : ℕ) :
    let q := P.G₀.order d
    let openT := kzgOpenSingle srs (ofNatCoeffList q coeffs) (z : ZMod q)
    (kzgOpenSingleWord P d (kzgSRSToWord srs) coeffs z).value = openT.value.val ∧
      (kzgOpenSingleWord P d (kzgSRSToWord srs) coeffs z).proof = P.G₀.encode d openT.proof := by
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  have ⟨hquot, heval⟩ := polyDivLinear_negModNat_spec (q := P.G₀.order d) z coeffs
  exact ⟨by simp only [kzgOpenSingleWord, kzgOpenSingle, ← heval,
      ZMod.val_natCast_of_lt (BonehBoyenSig.polyDivLinear_rem_lt (P.G₀.prime_order d).pos coeffs)],
    by simp only [kzgOpenSingleWord, kzgOpenSingle, kzgCommitWord_eq, hquot]⟩

theorem kzgVerifySingleWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (comm : P.G₀.Carrier d) (z y : ℕ) (pi : P.G₀.Carrier d) :
    kzgVerifySingleWord P d (kzgSRSToWord srs) (P.G₀.encode d comm) z y (P.G₀.encode d pi) =
      kzgVerifySingle srs comm (z : ZMod (P.G₀.order d)) (y : ZMod (P.G₀.order d)) pi := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  simp only [kzgVerifySingleWord, kzgVerifySingle, kzgSRSToWord, P.G₀.smul_encode,
    P.G₁.smul_encode, ZMod.natCast_sub_mod_eq_neg, neg_smul, P.G₀.add_encode, P.G₁.add_encode,
    ← sub_eq_add_neg, P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff]

theorem kzgOpenMultiWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) {pts : List ℕ}
    (hnodup : (pts.map fun z : ℕ => (z : ZMod (P.G₀.order d))).Nodup) (coeffs : List ℕ) :
    kzgOpenMultiWord P d (kzgSRSToWord srs) pts coeffs =
      P.G₀.encode d
        (kzgOpenMulti srs (ofNatCoeffList (P.G₀.order d) coeffs)
          (pts.map fun z : ℕ => (z : ZMod (P.G₀.order d))).toFinset) := by
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  simp only [kzgOpenMultiWord, kzgOpenMulti, kzgCommitWord_eq,
    ofNatCoeffList_multiQuotientMod hnodup]

theorem kzgVerifyMultiWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (comm : P.G₀.Carrier d) {ptsYs : List (ℕ × ℕ)}
    (hnodup : (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod (P.G₀.order d))).Nodup)
    (y : ZMod (P.G₀.order d) → ZMod (P.G₀.order d))
    (hy : ∀ p ∈ ptsYs, y (p.1 : ZMod (P.G₀.order d)) = (p.2 : ZMod (P.G₀.order d)))
    (pi : P.G₀.Carrier d) :
    kzgVerifyMultiWord P d (kzgSRSToWord srs) (P.G₀.encode d comm) ptsYs (P.G₀.encode d pi) =
      kzgVerifyMulti srs comm
        (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod (P.G₀.order d))).toFinset y pi := by
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  have hnodupMod : (ptsYs.map fun p => p.1 % P.G₀.order d).Nodup := by
    simpa only [List.Nodup, List.pairwise_map, ne_eq, ZMod.natCast_eq_natCast_iff'] using hnodup
  have hcard : (ptsYs.map fun p : ℕ × ℕ => (p.1 : ZMod (P.G₀.order d))).toFinset.card =
      ptsYs.length := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  rw [Bool.eq_iff_iff, kzgVerifyMulti_eq_true_iff]
  dsimp only [kzgVerifyMultiWord]
  rw [kzgCommitWord_eq, ofNatCoeffList_interpPolyMod hnodup y hy, kzgCommitG1Word_eq,
    ofNatCoeffList_polyProd_negModNat]
  simp only [kzgSRSToWord, List.length_ofFn, beq_self_eq_true, Bool.true_and, hnodupMod,
    decide_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_succ_iff, hcard,
    P.G₀.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul, P.G₀.add_encode, ← sub_eq_add_neg,
    P.pairEncoded_encode, _root_.Lagrange.nodal, List.prod_toFinset _ hnodup, List.map_map,
    Function.comp_def, id_eq, (P.GT.encode_injective d).eq_iff]

/-- Word-level single-point KZG completeness: an opening produced by `kzgOpenSingleWord` on a
polynomial of length `≤ deg + 1` verifies under `kzgVerifySingleWord` for `KZGSRS.setup`. -/
theorem kzgVerifySingleWord_openSingleWord (P : PairingGroupFamily) (d : P.G₀.Desc) (deg τ : ℕ)
    {coeffs : List ℕ} (hlen : coeffs.length ≤ deg + 1) (z : ℕ) :
    let srsW := kzgSetupWord P d deg τ
    let comm := kzgCommitWord P d srsW coeffs
    let op := kzgOpenSingleWord P d srsW coeffs z
    kzgVerifySingleWord P d srsW comm z op.value op.proof = true := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have ⟨hval, hproof⟩ :=
    kzgOpenSingleWord_eq P d deg (KZGSRS.setup P d deg (τ : ZMod (P.G₀.order d))) coeffs z
  have hdeg : (ofNatCoeffList (P.G₀.order d) coeffs).natDegree ≤ deg :=
    (Polynomial.natDegree_ofCoeffList_le _).trans (by simpa using Nat.sub_le_of_le_add hlen)
  simpa only [kzgSetupWord_eq_toWord, kzgCommitWord_eq, hval, hproof, kzgVerifySingleWord_eq,
    kzgOpenSingle, ZMod.natCast_zmod_val] using
    kzgVerifySingle_openSingle (P := P) (desc := d) (d := deg) (τ : ZMod (P.G₀.order d)) hdeg
      (z : ZMod (P.G₀.order d))

/-- Word-level batch multi-point KZG completeness under `KZGSRS.setup`
(`coeffs.length ≤ deg + 1`, `pts.length ≤ deg`). -/
theorem kzgVerifyMultiWord_openMultiWord (P : PairingGroupFamily) (d : P.G₀.Desc) (deg τ : ℕ)
    {coeffs : List ℕ} (hlen : coeffs.length ≤ deg + 1)
    {pts : List ℕ} (hpts : pts.length ≤ deg)
    (hnodup : (pts.map fun z : ℕ => (z : ZMod (P.G₀.order d))).Nodup) :
    let q := P.G₀.order d
    let srsW := kzgSetupWord P d deg τ
    let comm := kzgCommitWord P d srsW coeffs
    let ptsYs := pts.map fun z => (z, Polynomial.evalCoeffListMod q z coeffs)
    let pi := kzgOpenMultiWord P d srsW pts coeffs
    kzgVerifyMultiWord P d srsW comm ptsYs pi = true := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hdeg : (ofNatCoeffList (P.G₀.order d) coeffs).natDegree ≤ deg :=
    (Polynomial.natDegree_ofCoeffList_le _).trans (by simpa using Nat.sub_le_of_le_add hlen)
  have hS : (pts.map fun z : ℕ => (z : ZMod (P.G₀.order d))).toFinset.card ≤ deg :=
    (List.toFinset_card_le _).trans (by simpa only [List.length_map] using hpts)
  dsimp only
  rw [kzgSetupWord_eq_toWord, kzgCommitWord_eq, kzgOpenMultiWord_eq P d deg _ hnodup,
    kzgVerifyMultiWord_eq P d deg _ _ (by simpa only [List.map_map, Function.comp_def] using hnodup)
      (ofNatCoeffList (P.G₀.order d) coeffs).eval
      (by simp [ofNatCoeffList, Polynomial.natCast_evalCoeffListMod])]
  simpa only [List.map_map, Function.comp_def] using
    kzgVerifyMulti_openMulti (P := P) (desc := d) (d := deg) (τ : ZMod (P.G₀.order d)) hdeg hS

/-- Singleton batch verification agreement at the word level (`1 ≤ deg`). -/
theorem kzgVerifyMultiWord_singleton (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (hd : 1 ≤ deg) (τ : ℕ) (comm : P.G₀.Carrier d) (z y : ℕ) (pi : P.G₀.Carrier d) :
    let srsW := kzgSetupWord P d deg τ
    kzgVerifyMultiWord P d srsW (P.G₀.encode d comm) [(z, y)] (P.G₀.encode d pi) =
      kzgVerifySingleWord P d srsW (P.G₀.encode d comm) z y (P.G₀.encode d pi) := by
  dsimp only
  rw [kzgSetupWord_eq_toWord, kzgVerifySingleWord_eq,
    kzgVerifyMultiWord_eq P d deg _ comm (by simp) (fun _ => (y : ZMod (P.G₀.order d))) (by simp)]
  simpa using kzgVerifyMulti_singleton (P := P) (desc := d) (d := deg)
    (τ : ZMod (P.G₀.order d)) hd comm (z : ZMod (P.G₀.order d))
    (fun _ => (y : ZMod (P.G₀.order d))) pi

@[fun_prop] theorem computableInPolyTime_kzgOpenSingleWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (KZGInstance P × List ℕ) × ℕ =>
        kzgOpenSingleWord P p.1.1.desc (kzgSRSToWord p.1.1.srs) p.1.2 p.2)
      (encProd (encKZGNatListInput P) encNat) encKZGOpeningWord :=
  encKZGOpeningWord_mk_polyTime (by realize_ppt)
    ((computableInPolyTime_kzgCommitWord P).comp
      (by realize_ppt : ComputableInPolyTime
        (fun p : (KZGInstance P × List ℕ) × ℕ =>
          (p.1.1, (BonehBoyenSig.polyDivLinear (P.G₀.order p.1.1.desc)
            (PrimeOrderGroupFamily.negModNat (P.G₀.order p.1.1.desc) p.2) p.1.2).1)) _ _))

@[fun_prop] theorem computableInPolyTime_kzgVerifySingleWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun ((((d, srsW), comm), (z, y)), pi) => kzgVerifySingleWord P d srsW comm z y pi)
      (encProd (encProd (encProd (encProd P.G₀.encDesc encKZGSRSWord) encBits)
        (encProd encNat encNat)) encBits)
      encBool := by
  have _ := P.G₁.computableInPolyTime_generator
  have _ := P.G₁.computableInPolyTime_add
  have _ := P.G₁.computableInPolyTime_smul
  have _ := P.computableInPolyTime_pairEncoded
  realize_ppt [kzgVerifySingleWord]

@[fun_prop] theorem computableInPolyTime_kzgOpenMultiWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun ((inst, pts), coeffs) =>
        kzgOpenMultiWord P inst.desc (kzgSRSToWord inst.srs) pts coeffs)
      (encProd (encKZGNatListInput P) (encList encNat)) encBits :=
  (computableInPolyTime_kzgCommitWord P).comp
    ((by realize_ppt : ComputableInPolyTime (fun p : (KZGInstance P × List ℕ) × List ℕ => p.1.1)
      _ _).prod (computableInPolyTime_multiQuotientMod (by realize_ppt) (by realize_ppt)
      (by realize_ppt)))

@[fun_prop] theorem computableInPolyTime_kzgVerifyMultiWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun (((inst, comm), ptsYs), pi) =>
        kzgVerifyMultiWord P inst.desc (kzgSRSToWord inst.srs) comm ptsYs pi)
      (encProd (encProd (encProd (encKZGInstance P) encBits) encEvalPointList) encBits)
      encBool := by
  have _ := P.G₁.computableInPolyTime_generator
  have _ := P.computableInPolyTime_pairEncoded
  let E := encProd (encProd (encProd (encKZGInstance P) encBits) encEvalPointList) encBits
  have hinst : ComputableInPolyTime (fun p => p.1.1.1) E (encKZGInstance P) := by fun_prop
  have _ := computableInPolyTime_kzgSRSToWord P hinst
  have _ := (computableInPolyTime_kzgCommitWord P).comp
    (hinst.prod
      (computableInPolyTime_interpPolyMod P (enc := E)
        (d := fun p => p.1.1.1.desc) (ptsYs := fun p => p.1.2) (by realize_ppt) (by realize_ppt)))
  have _ := (computableInPolyTime_kzgCommitG1Word P).comp
    (by realize_ppt : ComputableInPolyTime
      (fun p => (p.1.1.1, BonehBoyenSig.polyProd (P.G₀.order p.1.1.1.desc) 1
        ((p.1.2.map Prod.fst).map (PrimeOrderGroupFamily.negModNat (P.G₀.order p.1.1.1.desc)))))
      E (encKZGNatListInput P))
  have _ := ComputableInPolyTime.decide_nodup
    (by realize_ppt : ComputableInPolyTime
      (fun p => p.1.2.map fun x => x.1 % P.G₀.order p.1.1.1.desc) E (encList encNat))
  dsimp only [kzgVerifyMultiWord]
  realize_ppt

/-- Word-level additive commitment homomorphism: committing to `addCoeffListMod q c₁ c₂` adds the
encoded commitments in `P.G₀`. -/
theorem kzgCommitWord_addCoeffListMod (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (c₁ c₂ : List ℕ) :
    kzgCommitWord P d (kzgSRSToWord srs) (addCoeffListMod (P.G₀.order d) c₁ c₂) =
      P.G₀.add (d, kzgCommitWord P d (kzgSRSToWord srs) c₁,
        kzgCommitWord P d (kzgSRSToWord srs) c₂) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [kzgCommitWord_eq, kzgCommitWord_eq, kzgCommitWord_eq, ofNatCoeffList_addCoeffListMod,
    kzgCommit_add, P.G₀.add_encode]

/-- Word-level scalar commitment homomorphism: committing to `scaleCoeffListMod q c coeffs` scales
the encoded commitment by `c` in `P.G₀`. -/
theorem kzgCommitWord_scaleCoeffListMod (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (c : ℕ) (coeffs : List ℕ) :
    kzgCommitWord P d (kzgSRSToWord srs) (scaleCoeffListMod (P.G₀.order d) c coeffs) =
      P.G₀.smul (d, c, kzgCommitWord P d (kzgSRSToWord srs) coeffs) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [kzgCommitWord_eq, kzgCommitWord_eq, ofNatCoeffList_scaleCoeffListMod, kzgCommit_smul,
    P.G₀.smul_encode]

/-- Word-level additive opening-proof homomorphism at point `z`. -/
theorem kzgOpenSingleWord_addCoeffListMod_proof (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (srs : KZGSRS P d deg) (c₁ c₂ : List ℕ) (z : ℕ) :
    (kzgOpenSingleWord P d (kzgSRSToWord srs) (addCoeffListMod (P.G₀.order d) c₁ c₂) z).proof =
      P.G₀.add (d, (kzgOpenSingleWord P d (kzgSRSToWord srs) c₁ z).proof,
        (kzgOpenSingleWord P d (kzgSRSToWord srs) c₂ z).proof) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [(kzgOpenSingleWord_eq P d deg srs _ z).2, (kzgOpenSingleWord_eq P d deg srs c₁ z).2,
    (kzgOpenSingleWord_eq P d deg srs c₂ z).2, ofNatCoeffList_addCoeffListMod,
    kzgOpenSingle_add_proof, P.G₀.add_encode]

/-- Word-level scalar opening-proof homomorphism at point `z`. -/
theorem kzgOpenSingleWord_scaleCoeffListMod_proof (P : PairingGroupFamily) (d : P.G₀.Desc)
    (deg : ℕ) (srs : KZGSRS P d deg) (c : ℕ) (coeffs : List ℕ) (z : ℕ) :
    (kzgOpenSingleWord P d (kzgSRSToWord srs) (scaleCoeffListMod (P.G₀.order d) c coeffs) z).proof =
      P.G₀.smul (d, c, (kzgOpenSingleWord P d (kzgSRSToWord srs) coeffs z).proof) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [(kzgOpenSingleWord_eq P d deg srs _ z).2, (kzgOpenSingleWord_eq P d deg srs coeffs z).2,
    ofNatCoeffList_scaleCoeffListMod, kzgOpenSingle_smul_proof, P.G₀.smul_encode]

end OpeningAndVerify

end Cslib.Crypto.PairingGroupFamily
