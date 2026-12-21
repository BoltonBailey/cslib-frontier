/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Module
public import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue

/-!
# Native structured module matrices

Private total implementations realize the existing `ModuleSIS.encodeMatrix` representation for
arbitrary positive binary moduli and sample its exact structured uniform law for power-of-two
moduli `2 ^ w`. Dimensions and sampling width are unary; coefficient lists and the deterministic
modulus are binary. Every input entry and output frame is charged. Polynomial coefficients are
sampled independently before rotation-block expansion; expanded scalar entries are not independent.
This is original implementation and sampling algebra.

## Main results

* `exists_computableInPolyTime_encodeModuleMatrix`: canonical native rectangular expansion.
* `exists_isPPTOn_sampleEncodedModuleMatrix`: exact sampling of the encoded structured matrix law
  for power-of-two moduli `2 ^ w`.

The canonical expansion identity requires a positive modulus, including one. Zero dimensions
and width are permitted. Exact sampling here is restricted to moduli `2 ^ w`; see
`CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling` for arbitrary positive binary
moduli. These results supply no seed compression, rejection policy or security claim, and do not
implement the entire randomized encryption scheme.
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM Probability ProbComp

private abbrev MatrixCoefficients := List (List (List ℕ))

private abbrev matrixCoefficientEncoding : MatrixCoefficients ↪ List Bool :=
  encList (encList (encList encNat))

private abbrev SamplerParams := ℕ × ℕ × ℕ × ℕ

private abbrev encSamplerParams : SamplerParams ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary encUnary))

private abbrev ExpandInput := ℕ × ℕ × ℕ × ℕ × MatrixCoefficients

private abbrev encExpandInput : ExpandInput ↪ List Bool :=
  encProd encUnary
    (encProd encUnary (encProd encUnary (encProd encNat matrixCoefficientEncoding)))

private def rotationResidue (n q : ℕ) (a : List ℕ) (r s : ℕ) : ℕ :=
  let value : ℤ := (a.getD (if s ≤ r then r - s else n + r - s) 0 : ℕ)
  ((if s ≤ r then value else -value) % (q : ℤ)).toNat

private def expandedRows (d k n q : ℕ) (a : MatrixCoefficients) : List (List ℕ) :=
  (List.range (d * n)).map fun i => (List.range (k * n)).map fun j =>
    rotationResidue n q ((a.getD (i / n) []).getD (j / n) []) (i % n) (j % n)

private theorem expandedRows_polyTime :
    ComputableInPolyTime
      (fun a : ExpandInput => expandedRows a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      encExpandInput (encList (encList encNat)) := by
  open ComputableInPolyTime in
  let encM := encProd encNat matrixCoefficientEncoding
  let encNM := encProd encUnary encM
  let encKNM := encProd encUnary encNM
  let encI := encProd encExpandInput encUnary
  let encIJ := encProd encI encUnary
  have ht1 := snd encUnary encKNM
  have ht2 := (snd encUnary encNM).comp ht1
  have ht3 := (snd encUnary encM).comp ht2
  have hd := fst encUnary encKNM
  have hk := (fst encUnary encNM).comp ht1
  have hn := (fst encUnary encM).comp ht2
  have ha0 := (fst encExpandInput encUnary).comp (fst encI encUnary)
  have hdeg := hn.comp ha0
  have hmod := ((fst encNat matrixCoefficientEncoding).comp ht3).comp ha0
  have hcoeffs := ((snd encNat matrixCoefficientEncoding).comp ht3).comp ha0
  have hi := (snd encExpandInput encUnary).comp (fst encI encUnary)
  have hj := snd encI encUnary
  have hr := unary_mod' hi hdeg
  have hs := unary_mod' hj hdeg
  have hrow := listGetDWithInput (encA := encList encNat)
    (listGetDWithInput (encA := encList (encList encNat)) hcoeffs (unary_div' hi hdeg) [])
    (unary_div' hj hdeg) []
  have hle := unary_le' hs hr
  have hval := intBin_natCast.comp (listGetDWithInput (encA := encNat) hrow
    (ite_decide hle (unary_sub' hr hs) (unary_sub' (unary_add' hdeg hr) hs)) 0)
  have hcell : ComputableInPolyTime (fun p : (ExpandInput × ℕ) × ℕ =>
      rotationResidue p.1.1.2.2.1 p.1.1.2.2.2.1
        ((p.1.1.2.2.2.2.getD (p.1.2 / p.1.1.2.2.1) []).getD (p.2 / p.1.1.2.2.1) [])
        (p.1.2 % p.1.1.2.2.1) (p.2 % p.1.1.2.2.1)) encIJ encNat :=
    intBin_emodNat' (ite_decide hle hval (intBin_neg.comp hval)) hmod
  exact mapWithInput (encIn := encExpandInput)
    (f := fun (a : ExpandInput) i => (List.range (a.2.1 * a.2.2.1)).map fun j =>
      rotationResidue a.2.2.1 a.2.2.2.1
        ((a.2.2.2.2.getD (i / a.2.2.1) []).getD (j / a.2.2.1) []) (i % a.2.2.1) (j % a.2.2.1))
    (unary_range' (unary_mul' hd hn))
    (mapWithInput (encIn := encI)
      (f := fun (q : ExpandInput × ℕ) j => rotationResidue q.1.2.2.1 q.1.2.2.2.1
        ((q.1.2.2.2.2.getD (q.2 / q.1.2.2.1) []).getD (j / q.1.2.2.1) [])
        (q.2 % q.1.2.2.1) (j % q.1.2.2.1))
      (unary_range' (unary_mul' (hk.comp (fst encExpandInput encUnary))
        (hn.comp (fst encExpandInput encUnary)))) hcell)

private def expandedWord (a : ExpandInput) : List Bool :=
  encList (encList encNat) (expandedRows a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)

private theorem expandedWord_polyTime :
    ComputableInPolyTime expandedWord encExpandInput encBits :=
  expandedRows_polyTime.of_enc_eq fun _ => rfl

private theorem rotationResidue_ofFn {n q : ℕ} (hq : 0 < q)
    (a : Fin n → ZMod q) (r s : Fin n) :
    rotationResidue n q (List.ofFn fun i => (a i).val) r.val s.val =
      (rotMatrix a r s).val := by
  let : NeZero q := ⟨hq.ne'⟩
  unfold rotationResidue rotMatrix
  simp only [Matrix.of_apply]
  split_ifs with h <;> rw [List.getD_ofFn_of_lt _ (by omega)]
  · simpa only [Int.toNat_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] using
      (congrArg Int.toNat (ZMod.val_intCast (n := q) ((a ⟨r.val - s.val, by omega⟩).val : ℤ))).symm
  · simpa only [Int.toNat_natCast, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] using
      (congrArg Int.toNat
        (ZMod.val_intCast (n := q) (-((a ⟨n + r.val - s.val, by omega⟩).val : ℤ)))).symm

private theorem expandedWord_ofFn {d k n q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q)) :
    expandedWord (d, k, n, q,
      List.ofFn fun i => List.ofFn fun j => List.ofFn fun l => (A i j l).val) =
      ModuleSIS.encodeMatrix A := by
  unfold expandedWord expandedRows ModuleSIS.encodeMatrix SIS.encodeMatrix
  simp only [List.map_range_eq_ofFn]
  refine congrArg (encList (encList encNat)) (congrArg List.ofFn (funext fun i =>
    congrArg List.ofFn (funext fun j => ?_)))
  change rotationResidue n q (((List.ofFn _).getD i.divNat.val []).getD j.divNat.val [])
    i.modNat.val j.modNat.val = _
  simp only [List.getD_ofFn]
  exact rotationResidue_ofFn hq _ _ _

/-- One total native implementation of the existing rectangular structured-matrix codec.
The modulus and all coefficients are binary, the three dimensions unary, and the runtime
charges the complete nested input. Positivity is only a canonical-interpretation hypothesis. -/
theorem exists_computableInPolyTime_encodeModuleMatrix :
    ∃ expand : ((((ℕ × ℕ) × ℕ) × ℕ) × List (List (List ℕ))) → List Bool,
      ComputableInPolyTime expand
        (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encNat)
          (encList (encList (encList encNat)))) encBits ∧
      ∀ (d k n q : ℕ) (_hq : 0 < q)
        (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q)),
        expand ((((d, k), n), q),
          List.ofFn fun i => List.ofFn fun j => List.ofFn fun l => (A i j l).val) =
          ModuleSIS.encodeMatrix A := by
  open ComputableInPolyTime in
  let encDK := encProd encUnary encUnary
  let encDKN := encProd encDK encUnary
  let encDKNQ := encProd encDKN encNat
  have hq0 := fst encDKNQ matrixCoefficientEncoding
  have hdn := (fst encDKN encNat).comp hq0
  have hdk := (fst encDK encUnary).comp hdn
  exact ⟨fun p => expandedWord (p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2),
    expandedWord_polyTime.comp
      (((fst encUnary encUnary).comp hdk).prod
        (((snd encUnary encUnary).comp hdk).prod
          (((snd encDK encUnary).comp hdn).prod
            (((snd encDKN encNat).comp hq0).prod (snd encDKNQ matrixCoefficientEncoding))))),
    fun _ _ _ _ hq A => expandedWord_ofFn hq A⟩

private noncomputable def sampledMatrixWord (a : SamplerParams) : ProbComp (List Bool) :=
  (fun coefficients => expandedWord (a.1, a.2.1, a.2.2.1, 2 ^ a.2.2.2, coefficients)) <$>
    OracleComp.replicate a.1
      (OracleComp.replicate a.2.1 (OracleComp.replicate a.2.2.1 (sampleBinaryNat a.2.2.2)))

private theorem sampledMatrixWord_ppt :
    IsPPTOn encSamplerParams encBits sampledMatrixWord := by
  open ComputableInPolyTime in
  let encNW := encProd encUnary encUnary
  let encKNW := encProd encUnary encNW
  have ht1 := snd encUnary encKNW
  have ht2 := (snd encUnary encNW).comp ht1
  have hd := fst encUnary encKNW
  have hk := (fst encUnary encNW).comp ht1
  have hn := (fst encUnary encUnary).comp ht2
  have hw := (snd encUnary encUnary).comp ht2
  have ha := fst encSamplerParams matrixCoefficientEncoding
  exact ((((isPPTOn_sampleBinaryNat.preprocess hw).replicate hn).replicate hk).replicate hd)
    |>.map_with
    (expandedWord_polyTime.comp <|
      (hd.comp ha).prod <| (hk.comp ha).prod <| (hn.comp ha).prod <|
        (binary_two_pow.comp (hw.comp ha)).prod (snd encSamplerParams matrixCoefficientEncoding))

private theorem eval_matrixCoefficients (d k n w : ℕ) :
    ProbComp.eval (OracleComp.replicate d
      (OracleComp.replicate k (OracleComp.replicate n (sampleBinaryNat w)))) =
      (PMF.uniformOfFintype (Matrix (Fin d) (Fin k) (Fin n → ZMod (2 ^ w)))).map
        (fun A => List.ofFn fun i => List.ofFn fun j => List.ofFn fun l => (A i j l).val) :=
  eval_replicate_of_uniform d _ _ (eval_replicate_replicate_sampleBinaryNat k n w)

private theorem sampledMatrixWord_eval (d k n w : ℕ) :
    ProbComp.eval (sampledMatrixWord (d, k, n, w)) =
      (PMF.uniformOfFintype (Matrix (Fin d) (Fin k) (Fin n → ZMod (2 ^ w)))).map
        ModuleSIS.encodeMatrix := by
  rw [sampledMatrixWord, ProbComp.eval_map, eval_matrixCoefficients, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun A => expandedWord_ofFn (Nat.two_pow_pos w) A)

/-- An exact strict-PPT sampler for the existing structured module-matrix encoding at power-of-two
moduli `2 ^ w` (for arbitrary positive binary moduli, see
`CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling`). All three dimensions and the
bit width `w` are unary runtime inputs. The `d*k*n` independent coefficients are expanded into
rotation blocks; the expanded scalar entries are not independent. -/
theorem exists_isPPTOn_sampleEncodedModuleMatrix :
    ∃ sample : (((ℕ × ℕ) × ℕ) × ℕ) → ProbComp (List Bool),
      IsPPTOn (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encBits sample ∧
      ∀ (d k n w : ℕ),
        ProbComp.eval (sample (((d, k), n), w)) =
          (PMF.uniformOfFintype (Matrix (Fin d) (Fin k) (Fin n → ZMod (2 ^ w)))).map
            ModuleSIS.encodeMatrix := by
  open ComputableInPolyTime in
  let encDK := encProd encUnary encUnary
  let encDKN := encProd encDK encUnary
  have hdn := fst encDKN encUnary
  have hdk := (fst encDK encUnary).comp hdn
  exact ⟨fun p => sampledMatrixWord (p.1.1.1, p.1.1.2, p.1.2, p.2),
    sampledMatrixWord_ppt.preprocess
      (((fst encUnary encUnary).comp hdk).prod
        (((snd encUnary encUnary).comp hdk).prod
          (((snd encDK encUnary).comp hdn).prod (snd encDKN encUnary)))),
    sampledMatrixWord_eval⟩

end Cslib.Crypto
