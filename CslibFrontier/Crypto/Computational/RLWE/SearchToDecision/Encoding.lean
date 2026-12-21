/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Native
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Word Encodings, Search Game, and Residue Bridges for RLWE Search-to-Decision

Defines the canonical bitstring batch encoding `encodeRLWEBatch`, the word-level `rlweSearchGame`
and novel asymptotic `SearchRLWE` assumption, correctness bridges from the native residue arithmetic
in `CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Native` to `Negacyclic`,
`Ciphertext`, and `rlweSlotShiftDet`, and block slicing along `rlweBlockEquiv` used by
`CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Efficient`.

## Main definitions

* `Cslib.Crypto.RLWE.encodeRLWEBatch`: canonical word encoding of an `n_samp`-sample RLWE batch
  reusing `ModuleLWE.encodeSample`.
* `Cslib.Crypto.RLWE.rlweSearchGame`, `Cslib.Crypto.RLWE.SearchRLWE`: word-level Search-RLWE
  game and asymptotic assumption (novel to this library).

## Main results

* `Cslib.Crypto.RLWE.encodeRLWEBatch_injective`: injectivity of `encodeRLWEBatch` for `q ≠ 0`.
* `Cslib.Crypto.RLWE.encodeRLWEBatchResidues_polyResidues`,
  `Cslib.Crypto.RLWE.decodeRLWEBatchResidues_encodeRLWEBatch`,
  `Cslib.Crypto.RLWE.rlweTrialTransformResidues_eq`: residue-to-ring correctness bridges.
* `Cslib.Crypto.RLWE.slice_list_ofFn_rlweBlock`: block slicing along `rlweBlockEquiv`.

## References

Background references (metadata verified; primary PDFs were not inspected locally):

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2013], Journal of the ACM 60(6), 2013.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability Probability Turing.MultiTapeTM
open scoped BigOperators NNReal _root_.Matrix

/-! ### Encoded RLWE Batches and Search-RLWE Game -/

/-- Canonical word-level encoding of an `n_samp`-sample RLWE ciphertext batch via
`ModuleLWE.encodeSample` and `rlweBatchEquivModuleLWE`. -/
@[expose] def encodeRLWEBatch {d q n_samp : ℕ} (B : Fin n_samp → Ciphertext d q) : List Bool :=
  ModuleLWE.encodeSample (rlweBatchEquivModuleLWE.symm B)

/-- `encodeRLWEBatch` is injective on fixed-shape RLWE batches when `q ≠ 0`. -/
theorem encodeRLWEBatch_injective {d q n_samp : ℕ} [NeZero q] :
    Function.Injective (encodeRLWEBatch (d := d) (q := q) (n_samp := n_samp)) :=
  ModuleLWE.encodeSample_injective.comp rlweBatchEquivModuleLWE.symm.injective

/-- Word-level Search-RLWE game with uniform secret `s : Negacyclic (ZMod q) d` and `n_samp`
encoded samples `encodeRLWEBatch P` from `rlweBatchLaw n_samp χ s`. -/
@[expose] noncomputable def rlweSearchGame (d n_samp q : ℕ) [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d))
    (adversary : List Bool → ProbComp (List Bool)) : Game := do
  let s ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let P ← rlweBatchLaw n_samp χ s
  let guessWord ← ProbComp.eval (adversary (encodeRLWEBatch P))
  return guessWord = PrimeLWE.encZModVec d q s.coeffs

/-- Asymptotic word-level Search-RLWE assumption at sample schedule `n_samp`, **novel to this
library** relative to `[LyubashevskyPeikertRegev2010]` and `[LyubashevskyPeikertRegev2013]`
(metadata-only references; primary PDFs were not inspected for internal locators).

Deviations from textbook Ring-LWE formulations:
1. Draws the secret `s` uniformly at random from `Negacyclic (ZMod (q κ)) (d κ)` instead of
   quantifying over worst-case secrets or structured non-power-of-two cyclotomics;
2. Requires every solver's success probability to be `Negligible` rather than ruling out algorithms
   succeeding with constant or inverse-polynomial probability;
3. Fixes arbitrary `[NeZero (q κ)]`, arbitrary degree `d κ`, fixed batch size `n_samp κ` encoded
   via `encodeRLWEBatch`, arbitrary noise law `χ κ`, and uniform classical strict PPT word solvers
   (`IsPPT encBits`).

Relation and plausibility: at a single schedule `n_samp`, `SearchRLWE d n_samp q χ` constrains only
uniform strict PPT solvers receiving `n_samp κ` samples, and is meaningful only when
`(d κ, n_samp κ, q κ, χ κ)` grow nondegenerately (for instance, `n_samp κ = 0` holds trivially
whenever `(q κ) ^ (d κ)` is superpolynomial even for zero noise, since an adversary sees an empty
batch and guesses `s` with probability at most `(q κ) ^ (-d κ)`; conversely, constant small
`(d, q)` falsifies `SearchRLWE` via `not_searchRLWE_const`). Quantified over all unary
polynomial-time sample schedules `M` in growing power-of-two prime-splitting regimes with
Galois-invariant noise `χ`, `SearchRLWE` implies rank-`1` `DecisionModuleLWE`
(`decisionModuleLWE_of_searchRLWE`), analogous in shape to `PrimeLWE.PrimeSearchLWE` (converses
such as worst-to-average-case or decision-to-search are not proved in this library). It is plausible
for standard nondegenerate cyclotomic RLWE parameter families with discrete Gaussian or small
bounded error distributions, where no polynomial-time recovery algorithm is known. -/
@[expose] def SearchRLWE (d n_samp q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (χ : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))) : Prop :=
  ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
    IsPPT encBits adversary →
      Negligible fun κ =>
        Game.succProbability (rlweSearchGame (d κ) (n_samp κ) (q κ) (χ κ) (adversary κ))

/-! ### Native Polynomial, Batch Encoding, and Block-Slicing Bridges -/

private theorem rotMatrixResidues_polyResidues {d q : ℕ} [NeZero q] (a : Fin d → ZMod q) :
    rotMatrixResidues d q (polyResidues a) =
      List.ofFn fun i : Fin d => List.ofFn fun j : Fin d => (Cslib.rotMatrix a i j).val := by
  simp only [rotMatrixResidues, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun i => congrArg List.ofFn <| funext fun j => ?_
  simp only [Cslib.rotMatrix, Matrix.of_apply, polyResidues]
  split_ifs with hij
  · rw [List.getD_ofFn_of_lt _ (by omega : i.val - j.val < d), Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · rw [List.getD_ofFn_of_lt _ (by omega : d + i.val - j.val < d),
      Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.neg_val]
    split_ifs with hz
    · simp [hz]
    · exact Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos q) (ZMod.val_pos.mpr hz))

private theorem flatten_map_rotMatrixResidues {d q n_samp : ℕ} [NeZero q]
    (B : Fin n_samp → Ciphertext d q) :
    ((List.ofFn fun t : Fin n_samp => polyResidues (B t).mask.coeffs).map
        (rotMatrixResidues d q)).flatten =
      List.ofFn fun p : Fin (n_samp * d) =>
        List.ofFn fun c : Fin (1 * d) =>
          (expandModuleMatrix (rlweBatchEquivModuleLWE.symm B).1 p c).val := by
  rw [List.map_ofFn, List.ofFn_eq_map, ← List.flatMap_def]
  simp only [Function.comp_def, rotMatrixResidues_polyResidues]
  rw [List.flatMap_ofFn_prod]
  refine congrArg List.ofFn <| funext fun p => List.ext_getElem (by simp) fun c hc _ => ?_
  simp only [List.getElem_ofFn]
  have hcd : c < 1 * d := by simpa using hc
  have hc_eq : (⟨c, hcd⟩ : Fin (1 * d)) = finProdFinEquiv ((0 : Fin 1), ⟨c, by omega⟩) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  have hexp : expandModuleMatrix (rlweBatchEquivModuleLWE.symm B).1 p ⟨c, hcd⟩ =
      Cslib.rotMatrix (B (finProdFinEquiv.symm p).1).mask.coeffs (finProdFinEquiv.symm p).2
        ⟨c, by omega⟩ := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply p, hc_eq, expandModuleMatrix_apply]
    rfl
  exact congrArg ZMod.val hexp.symm

private theorem flatten_polyVecResidues_body {d q n_samp : ℕ}
    (B : Fin n_samp → Ciphertext d q) :
    (List.ofFn fun t : Fin n_samp => polyResidues (B t).body.coeffs).flatten =
      List.ofFn fun c : Fin (n_samp * d) =>
        (flattenPolyVec (rlweBatchEquivModuleLWE.symm B).2 c).val := by
  rw [List.ofFn_eq_map, ← List.flatMap_def]
  simp only [polyResidues, List.flatMap_ofFn_prod, flattenPolyVec, Function.comp_apply]
  rfl

/-- `encodeRLWEBatchResidues` on canonical coefficient residue lists produces `encodeRLWEBatch`. -/
theorem encodeRLWEBatchResidues_polyResidues {d q n_samp : ℕ} [NeZero q]
    (B : Fin n_samp → Ciphertext d q) :
    encodeRLWEBatchResidues d q
      (List.ofFn fun t : Fin n_samp => polyResidues (B t).mask.coeffs)
      (List.ofFn fun t : Fin n_samp => polyResidues (B t).body.coeffs) = encodeRLWEBatch B := by
  simp only [encodeRLWEBatchResidues, encodeRLWEBatch, ModuleLWE.encodeSample,
    ModuleSIS.encodeMatrix, SIS.encodeMatrix, flatten_map_rotMatrixResidues,
    flatten_polyVecResidues_body]

/-- `decodeRLWEBatchResidues` recovers the canonical mask and body residue lists of an encoded
RLWE batch. -/
theorem decodeRLWEBatchResidues_encodeRLWEBatch {d q n_samp : ℕ}
    (B : Fin n_samp → Ciphertext d q) :
    decodeRLWEBatchResidues n_samp d (encodeRLWEBatch B) =
      (List.ofFn fun t : Fin n_samp => polyResidues (B t).mask.coeffs,
        List.ofFn fun t : Fin n_samp => polyResidues (B t).body.coeffs) := by
  simp only [decodeRLWEBatchResidues, encodeRLWEBatch, ModuleLWE.encodeSample, Decoder.decode_enc,
    ModuleLWE.entryResidues_encodeMatrix, ModuleLWE.chunkResidues_flattenPolyVec, List.map_ofFn,
    polyVecResidues, rlweBatchEquivModuleLWE, Function.comp_def, List.ofFn_succ, List.ofFn_zero,
    List.headD_cons]
  rfl

/-- `rlweTrialTransformResidues` computes the `encodeRLWEBatch` word of one `rlweS2DTrial`
transformed batch. -/
theorem rlweTrialTransformResidues_eq {m q n_samp : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (i₀ : Fin (2 ^ m)) {k : ℕ} (hk : Odd k) (g : ZMod q)
    (s' : Negacyclic (ZMod q) (2 ^ m)) (r : Fin n_samp → ZMod q)
    (u : Fin n_samp → Fin (2 ^ m) → ZMod q) (B : Fin n_samp → Ciphertext (2 ^ m) q) :
    rlweTrialTransformResidues (2 ^ m) q ζ.val i₀.val k g.val
        (polyResidues s'.coeffs) (List.ofFn fun t => (r t).val)
        (List.ofFn fun t => polyResidues (u t)).flatten
        (List.ofFn fun t => polyResidues (B t).mask.coeffs)
        (List.ofFn fun t => polyResidues (B t).body.coeffs) =
      encodeRLWEBatch fun t =>
        rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
          (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))) := by
  have hg' : (g.val + crtEvalSlot (2 ^ m) q ζ.val i₀.val (polyResidues s'.coeffs)) % q =
      (g + negacyclicCRTEquiv ζ hprim s' i₀).val := by
    rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_zmod_val, natCast_crtEvalSlot]
  have huSlice : ∀ t : Fin n_samp,
      ((List.ofFn fun t' => polyResidues (u t')).flatten.drop (t.val * 2 ^ m)).take (2 ^ m) =
        polyResidues (u t) :=
    (List.sliceBlocks_iff_eq_flatten (fun t' => polyResidues (u t'))
      (fun _ => by simp [polyResidues])
      (by simp [List.length_flatten, List.map_ofFn, Function.comp_def, polyResidues])).mpr rfl
  rw [rlweTrialTransformResidues, ← encodeRLWEBatchResidues_polyResidues]
  simp only [List.length_ofFn, List.map_range_eq_ofFn, List.map_ofFn, Function.comp_def,
    List.getD_ofFn, hg', huSlice, galoisAutomorphResidues_polyResidues k hk,
    show ∀ t, galoisAutomorph k hk (B t).mask = (Ciphertext.mapAut k hk (B t)).mask from
      fun _ => rfl,
    show ∀ t, galoisAutomorph k hk (B t).body = (Ciphertext.mapAut k hk (B t)).body from
      fun _ => rfl,
    rlweRerandomizeResidues_eq, rlweSlotShiftDetResidues_eq ζ hprim]

/-- Slice of `List.ofFn f` corresponding to block `(j, g, rep)` under `rlweBlockEquiv`. -/
theorem slice_list_ofFn_rlweBlock {α : Type*} {d q N n_samp : ℕ}
    (f : Fin (rlweS2DSamples d q N n_samp) → α)
    (j : Fin d) (g : Fin q) (rep : Fin N) :
    ((List.ofFn f).drop (((j.val * q + g.val) * N + rep.val) * n_samp)).take n_samp =
      List.ofFn fun t : Fin n_samp => f (rlweBlockEquiv d q N n_samp (j, g, rep, t)) := by
  have hidx : (j.val * q + g.val) * N + rep.val < d * q * N := by
    have hlt := (finProdFinEquiv (finProdFinEquiv (j, g), rep)).isLt
    simp only [finProdFinEquiv_apply_val] at hlt
    nlinarith
  have hbound : ((j.val * q + g.val) * N + rep.val) * n_samp + n_samp ≤
      rlweS2DSamples d q N n_samp := by
    simpa [rlweS2DSamples, Nat.succ_mul] using Nat.mul_le_mul_right n_samp hidx
  refine List.ext_getElem (by simp [Nat.min_eq_left (Nat.le_sub_of_add_le' hbound)])
    fun t _ ht => ?_
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  exact congrArg f (Fin.ext (rlweBlockEquiv_val d q N n_samp j g rep ⟨t, by simpa using ht⟩).symm)

end Cslib.Crypto.RLWE
