/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.MCSP.AntiChecker.Oracle
import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Tactic.PolyTime

/-!
# The anti-checker oracle has polynomial-size circuits on its queries if NP does

Under `NP ⊆ P/poly`, the yes-queries of the anti-checker oracle
(`Cslib.MCSP.AntiChecker.smallSet`) lie in `P/poly` for their encoding
(`Cslib.MCSP.AntiChecker.smallSet_mem_PPolyOn`), so some language in `P/poly` agrees with the
anti-checker oracle on every query
(`Cslib.MCSP.AntiChecker.exists_mem_PPoly_agrees_antiCheckerOracle`).

A query is a no-query when the power of the consistent descriptions is large: there are `u + 1`
affine hash seeds, packed into one word `σ`, such that every target `z` of `u` bits has a tuple
`x` of `ℓ` certificates, each valid and agreeing with the samples, that one of the seeds sends to
`z`. This is an `∃ σ ∀ z ∃ x` statement over words of lengths polynomial in the unary parameters,
about a polynomial-time test built from the sample verifier `Cslib.MCSP.checkCertificateOn` and
the word affine hash `Cslib.BitString.LinearHash.wordAffineHash`. Nonuniform quantifier
elimination under `NP ⊆ P/poly`
(`Cslib.Complexity.PPolyOn.exists_of_computableInPolyTime_length`,
`Cslib.Complexity.PPolyOn.forall_of_computableInPolyTime_length`), from the proof of the
Karp–Lipton theorem [Karp and Lipton, Section 3][KarpLipton1980], removes the three quantifiers,
and closure under complement gives the yes-queries.

## Main results

* `Cslib.MCSP.AntiChecker.smallSet_mem_PPolyOn`: the yes-queries have polynomial-size circuits.
* `Cslib.MCSP.AntiChecker.exists_mem_PPoly_agrees_antiCheckerOracle`: a language in `P/poly`
  agrees with the anti-checker oracle on every query.

## References

* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
-/

public section

namespace Cslib.MCSP.AntiChecker

open Finset Circuits Circuits.Boolean Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### The covering test -/

/-- Every row of `x`, read as `ℓ` certificates of length `certLength n s`, is a valid certificate
agreeing with the samples `P`. -/
private def rowsConsistent (n s ℓ : ℕ) (P : List (List Bool × Bool)) (x : List Bool) : Bool :=
  (BitString.listRows ℓ (certLength n s) x).all fun w =>
    checkCertificateOn P (·.1) (fun p out => out == p.2) n s w

/-- Some seed among rows `0, …, u` of `σ`, each a packed affine hash to `u` bits, sends `x` to
`z`. -/
private def hashesTo (u N : ℕ) (σ z x : List Bool) : Bool :=
  (List.range (u + 1)).any fun i =>
    decide (BitString.LinearHash.wordAffineHash u (BitString.listRow (u * N + u) i σ) x = z)

/-- Full input to the covering test: query, packed seeds `σ`, target `z`, and certificate tuple
`x`. -/
private structure CoverWitness where
  /-- Anti-checker query parameters and samples. -/
  query : Query
  /-- Packed affine hash seeds `σ`. -/
  seeds : List Bool
  /-- Target bit string `z`. -/
  target : List Bool
  /-- Packed tuple `x` of `ℓ` certificates. -/
  witness : List Bool

/-- Purely private right-nested `encProd` layout of `CoverWitness`:
`(query, (seeds, (target, witness)))` encoded with `encQuery`, `encBits`, `encBits`, `encBits`. -/
private enc_structure encCoverWitness : CoverWitness where
  query : encQuery, seeds : encBits, target : encBits, witness : encBits

/-- Structured covering test on `CoverWitness`. -/
private def coverTestStruct (r : CoverWitness) : Bool :=
  rowsConsistent r.query.arity r.query.size r.query.power r.query.samples r.witness &&
    hashesTo r.query.threshold (r.query.power * certLength r.query.arity r.query.size)
      r.seeds r.target r.witness

/-- The test of the covering certificate of a query `q`, with packed seeds `σ`, target `z` and
tuple `x`. -/
private def coverTest : ((Query × List Bool) × List Bool) × List Bool → Bool
  | (((q, σ), z), x) => coverTestStruct ⟨q, σ, z, x⟩

/-! ### The covering certificate -/

section Certificate

variable {n s ℓ u : ℕ} {P : List (List Bool × Bool)}

private theorem rowsConsistent_ofFn (x : BitString (ℓ * certLength n s)) :
    rowsConsistent n s ℓ P (List.ofFn x) = true ↔
      x ∈ BitString.blockPower (consistent (validCertificates n s)
        (fun w y => evalCertificate n s (List.ofFn w) y) P) ℓ := by
  rw [rowsConsistent, BitString.listRows_ofFn, List.all_eq_true, BitString.mem_blockPower]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, mem_consistent,
    mem_validCertificates, checkCertificateOn, validCertificate, evalCertificate, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq]

private theorem hashesTo_ofFn {N : ℕ} (σ : List Bool) (y : BitString u) (x : BitString N) :
    hashesTo u N σ (List.ofFn y) (List.ofFn x) = true ↔
      ∃ i < u + 1, BitString.LinearHash.affineHash
        (BitString.LinearHash.unpackAffineSeed u N (BitString.listRow (u * N + u) i σ)) x = y := by
  simp only [hashesTo, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    BitString.LinearHash.wordAffineHash_eq_ofFn, List.ofFn_inj]

/-- **The covering certificate**: the power of the consistent descriptions is large exactly when
some packed seeds `σ` cover every target `z` by a consistent tuple `x`. -/
private theorem isLarge_iff_exists :
    IsLarge u (BitString.blockPower (consistent (validCertificates n s)
        (fun w y => evalCertificate n s (List.ofFn w) y) P) ℓ) ↔
      ∃ σ : List Bool, σ.length = (u + 1) * (u * (ℓ * certLength n s) + u) ∧
        ∀ z : List Bool, z.length = u → ∃ x : List Bool, x.length = ℓ * certLength n s ∧
          (rowsConsistent n s ℓ P x && hashesTo u (ℓ * certLength n s) σ z x) = true := by
  constructor
  · rintro ⟨seeds, hc⟩
    have hlen : ∀ w ∈ List.ofFn fun i => BitString.LinearHash.packAffineSeed (seeds i),
        w.length = u * (ℓ * certLength n s) + u := by
      simp [List.mem_ofFn]
    refine ⟨(List.ofFn fun i => BitString.LinearHash.packAffineSeed (seeds i)).flatten, ?_,
      fun z hz => ?_⟩
    · simp [List.length_flatten, List.sum_replicate, Function.comp_def]
      ring
    obtain ⟨i, hi⟩ := hc (BitString.ofList u z)
    obtain ⟨x, hx, hxz⟩ := mem_image.1 hi
    refine ⟨List.ofFn x, List.length_ofFn, ?_⟩
    rw [← BitString.ofFn_ofList hz, Bool.and_eq_true, rowsConsistent_ofFn, hashesTo_ofFn]
    refine ⟨hx, i, i.isLt, ?_⟩
    rw [BitString.listRow_flatten hlen (by rw [List.length_ofFn]; exact i.isLt),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
      Option.getD_some, List.getElem_ofFn]
    simpa using hxz
  · rintro ⟨σ, -, hσ⟩
    refine ⟨fun i => BitString.LinearHash.unpackAffineSeed u (ℓ * certLength n s)
      (BitString.listRow (u * (ℓ * certLength n s) + u) i σ), fun y => ?_⟩
    obtain ⟨x, hxlen, hx⟩ := hσ (List.ofFn y) List.length_ofFn
    rw [← BitString.ofFn_ofList hxlen, Bool.and_eq_true, rowsConsistent_ofFn, hashesTo_ofFn] at hx
    obtain ⟨hmem, i, hi, hhash⟩ := hx
    exact ⟨⟨i, hi⟩, mem_image.2 ⟨_, hmem, hhash⟩⟩

end Certificate

/-! ### Polynomial time -/

/-- The structured covering test is polynomial-time. -/
private theorem computableInPolyTime_coverTest_struct :
    ComputableInPolyTime coverTestStruct encCoverWitness encBool := by
  have := encQuery_arity_deg.computableInPolyTime
  have := encQuery_size_deg.computableInPolyTime
  have := encQuery_power_deg.computableInPolyTime
  have := encQuery_threshold_deg.computableInPolyTime
  have := encQuery_samples_deg.computableInPolyTime
  have hcheck : ComputableInPolyTime
      (fun p : CoverWitness × List Bool =>
        checkCertificateOn p.1.query.samples (·.1) (fun q out => out == q.2)
          p.1.query.arity p.1.query.size p.2)
      (encProd encCoverWitness encBits) encBool :=
    computableInPolyTime_checkCertificateOn (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime)
  have hrows : ComputableInPolyTime (fun r : CoverWitness =>
      rowsConsistent r.query.arity r.query.size r.query.power r.query.samples r.witness)
      encCoverWitness encBool := by
    polytime [rowsConsistent, certLength]
  have hhash : ComputableInPolyTime (fun r : CoverWitness =>
      hashesTo r.query.threshold (r.query.power * certLength r.query.arity r.query.size)
        r.seeds r.target r.witness) encCoverWitness encBool := by
    have htest : ComputableInPolyTime
        (fun p : CoverWitness × ℕ =>
          decide (BitString.LinearHash.wordAffineHash p.1.query.threshold
            (BitString.listRow
              (p.1.query.threshold * (p.1.query.power *
                certLength p.1.query.arity p.1.query.size) + p.1.query.threshold)
              p.2 p.1.seeds)
            p.1.witness = p.1.target)) (encProd encCoverWitness encUnary) encBool :=
      decide_eq' (BitString.LinearHash.computableInPolyTime_wordAffineHash
        (by polytime) (by polytime [certLength]) (by polytime)) (by polytime)
    polytime [hashesTo]
  polytime [coverTestStruct]

/-- The covering test is polynomial-time. -/
private theorem computableInPolyTime_coverTest :
    ComputableInPolyTime coverTest
      (encProd (encProd (encProd encQuery encBits) encBits) encBits) encBool :=
  computableInPolyTime_coverTest_struct.comp
    (by polytime : ComputableInPolyTime
      (fun (((q, σ), z), x) => (⟨q, σ, z, x⟩ : CoverWitness))
      (encProd (encProd (encProd encQuery encBits) encBits) encBits) encCoverWitness)

/-! ### Quantifier elimination -/

/-- **Under `NP ⊆ P/poly`, the yes-queries of the anti-checker oracle have polynomial-size
circuits.** -/
theorem smallSet_mem_PPolyOn (hNP : NP encBits ⊆ PPolyOn encBits) :
    smallSet ∈ PPolyOn encQuery := by
  let e1 := encProd encQuery encBits
  let e2 := encProd e1 encBits
  have hn := encQuery_arity_deg.computableInPolyTime
  have hs := encQuery_size_deg.computableInPolyTime
  have hℓ := encQuery_power_deg.computableInPolyTime
  have hthr := encQuery_threshold_deg.computableInPolyTime
  have hN : ComputableInPolyTime (fun r : (Query × List Bool) × List Bool =>
      r.1.1.power * certLength r.1.1.arity r.1.1.size) e2 encUnary := by
    unfold certLength
    fun_prop
  have hW : ComputableInPolyTime (fun q : Query => (q.threshold + 1) *
      (q.threshold * (q.power * certLength q.arity q.size) + q.threshold)) encQuery encUnary := by
    unfold certLength
    fun_prop
  have h2 := PPolyOn.exists_of_computableInPolyTime_length hNP hN
    (P := fun r x => coverTest (r, x) = true)
    (PPolyOn.of_computableInPolyTime computableInPolyTime_coverTest)
  have h1 := PPolyOn.forall_of_computableInPolyTime_length hNP (hthr.comp (fst encQuery encBits))
    (P := fun r z => ∃ x : List Bool, x.length = r.1.power * certLength r.1.arity r.1.size ∧
      coverTest ((r, z), x) = true) h2
  have h0 := PPolyOn.exists_of_computableInPolyTime_length hNP hW
    (P := fun q σ => ∀ z : List Bool, z.length = q.threshold →
      ∃ x : List Bool, x.length = q.power * certLength q.arity q.size ∧
        coverTest (((q, σ), z), x) = true) h1
  convert PPolyOn.compl h0 using 1
  ext q
  rw [mem_smallSet, hashOracle_eq_true, isLarge_iff_exists]
  rfl

/-- **Under `NP ⊆ P/poly`, a language in `P/poly` agrees with the anti-checker oracle on every
query.** -/
theorem exists_mem_PPoly_agrees_antiCheckerOracle (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ O ∈ PPoly, ∀ q : Query, encQuery q ∈ O ↔ encQuery q ∈ antiCheckerOracle := by
  obtain ⟨O, hO, h⟩ := smallSet_mem_PPolyOn hNP
  exact ⟨O, hO, fun q => by rw [encQuery_mem_antiCheckerOracle, h]⟩

end Cslib.MCSP.AntiChecker
