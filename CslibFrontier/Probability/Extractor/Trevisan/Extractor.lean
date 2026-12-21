/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.Extractor.Trevisan.RSHadamard
public import CslibFrontier.Probability.Extractor.Trevisan.WeakDesign
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
public import Mathlib.Data.Nat.Log
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Tactic.LinarithCast

/-!
# Trevisan's seeded randomness extractor and closed-form parameter instantiation

This module combines the column-partitioned RRV weak design (`rrvWeakDesign`) and the executable
`TrinomialField` Reed–Solomon ∘ Hadamard list-decodable code (`rsHadamardEncode`) into Trevisan's
seeded randomness extractor ([Trevisan2001], [RazReingoldVadhan2002], [Vadhan2012]):

* `trevisanExtractor` applies the Nisan–Wigderson design `rrvWeakDesign (2 * q) m_out`
  (`q = 2 * 3 ^ t`) to `rsHadamardEncode`, and `trevisanExtractorBits` provides a bit-for-bit equal
  executable `List Bool` implementation (`trevisanExtractorBits_eq`).
* Counting `NisanWigderson.Reconstruction` objects via `card_reconstruction_eq` and bounding bad
  source inputs via a finite hybrid/hardwiring reconstruction yields
  `isExtractor_trevisanExtractor`: `IsExtractor (trevisanExtractor t m_X m_out) k_ent ε` whenever
  `k_ent ≥ 3 * m_out + log₂ (2 * m_out * L / ε)` and
  `(rsCoeffCount t m_X : ℝ) / (2 * 2 ^ q) ≤ (ε / (4 * m_out)) ^ 2`.
* `trevisanMinEntReq` and `trevisanRsTrinStep` provide explicit closed-form parameter choices for
  arbitrary output length `extOutLen ≥ 1` and inverse error `extInvEps ≥ 1`
  (`isExtractor_trevisanExtractor_of_params`).

## Main definitions

* `Cslib.Probability.trevisanBlockSize`, `Cslib.Probability.trevisanSeedLength`: codeword block
  size `4 * 3 ^ t` and seed length `(4 * 3 ^ t) * (8 * 3 ^ t)`.
* `Cslib.Probability.trevisanExtractor`, `Cslib.Probability.trevisanExtractorBits`: Trevisan's
  seeded randomness extractor on typed bit strings and raw `List Bool`.
* `Cslib.Probability.trevisanMinEntReq`, `Cslib.Probability.trevisanRsTrinStep`: closed-form
  min-entropy threshold and trinomial field step for downstream extractor consumers.

## Main results

* `Cslib.Probability.trevisanExtractorBits_eq`: bit-for-bit agreement between
  `trevisanExtractorBits` and `trevisanExtractor`.
* `Cslib.Probability.isExtractor_trevisanExtractor`: Trevisan's extractor theorem.
* `Cslib.Probability.isExtractor_trevisanExtractor_of_params`: closed-form parameter instantiation
  of `isExtractor_trevisanExtractor`.

## Implementation notes

* The private `trevisanDesign` abbreviation and `nwTestAdvantage` helper centralize the weak-design
  instance and real-vs-ideal distinguisher advantage shared across the averaging, reconstruction
  counting, and min-entropy contradiction steps.
* Acceptance probabilities of deterministic Boolean distinguishers reuse `PMF.map_apply_toReal`,
  avoiding duplicated `PMF.bind` expansions.

## References

* [R. Raz, O. Reingold, S. Vadhan, *Extracting All the Randomness and Reducing the Error in
  Trevisan's Extractors*][RazReingoldVadhan2002]
* [L. Trevisan, *Extractors and Pseudorandom Generators*][Trevisan2001]
* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012]
-/

public section

namespace Cslib.Probability

open Finset Fintype Cslib.Crypto.PRG
open scoped BigOperators Cslib.Probability.PMF

/-! ### Construction and bit-level agreement -/

section Construction

/-- Codeword coordinate bit-length `2 * (2 * 3 ^ t)` for `rsHadamardEncode t`. -/
abbrev trevisanBlockSize (t : ℕ) : ℕ :=
  2 * (2 * 3 ^ t)

/-- Seed length `(4 * 3 ^ t) * (8 * 3 ^ t)` of `trevisanExtractor t m_X m_out`. -/
abbrev trevisanSeedLength (t : ℕ) : ℕ :=
  trevisanBlockSize t * (2 * trevisanBlockSize t)

/-- `trevisanBlockSize t` is always at least `1`. -/
private theorem one_le_trevisanBlockSize (t : ℕ) : 1 ≤ trevisanBlockSize t := by
  have : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
  dsimp only [trevisanBlockSize]
  omega

/-- The RRV weak design specialized to `trevisanExtractor t m_X m_out`. -/
private abbrev trevisanDesign (t m_out : ℕ) :
    NisanWigderson.Design (trevisanSeedLength t) (trevisanBlockSize t)
      (trevisanBlockSize t) m_out :=
  rrvWeakDesign (trevisanBlockSize t) m_out (one_le_trevisanBlockSize t)

variable (t m_X m_out : ℕ)

/-- **Trevisan's seeded randomness extractor** ([Trevisan2001], [RazReingoldVadhan2002],
[Vadhan2012]) on typed bit strings: evaluates `rsHadamardEncode t m_X x` on the blocks of the RRV
weak design `rrvWeakDesign (trevisanBlockSize t) m_out`. -/
noncomputable def trevisanExtractor
    (x : BitString m_X) (y : BitString (trevisanSeedLength t)) : BitString m_out :=
  fun i => rsHadamardEncode t m_X x ((trevisanDesign t m_out).restrict i y)

/-- Executable word-level Trevisan extractor matching `trevisanExtractor` bit-for-bit. -/
@[expose] def trevisanExtractorBits (xBits yBits : List Bool) : List Bool :=
  let n_code := trevisanBlockSize t
  let rows := rrvDesignRows n_code m_out
  rows.map fun row =>
    let abBits := (List.range n_code).map fun u =>
      yBits.getD (u * (2 * n_code) + row.getD u (2 * n_code)) false
    rsHadamardBit t m_X xBits abBits

/-- `trevisanExtractorBits` agrees identically with `trevisanExtractor`. -/
theorem trevisanExtractorBits_eq
    (x : BitString m_X) (y : BitString (trevisanSeedLength t)) :
    trevisanExtractorBits t m_X m_out (List.ofFn x) (List.ofFn y) =
      List.ofFn (trevisanExtractor t m_X m_out x y) := by
  refine List.ext_getElem (by simp [trevisanExtractorBits, length_rrvDesignRows])
    fun i hi₁ hi₂ => ?_
  have hi : i < m_out := by simpa using hi₂
  simp only [trevisanExtractorBits, List.getElem_map, List.getElem_ofFn]
  dsimp only [trevisanExtractor, trevisanDesign]
  rw [rrvDesignRows_restrict_eq (trevisanBlockSize t) m_out (one_le_trevisanBlockSize t)
      ⟨i, hi⟩ y,
    rsHadamardBit_eq_rsHadamardEncode]

end Construction

/-! ### Reconstruction counting and extractor soundness -/

private def reconstructionEquiv {ℓ n a m : ℕ} (D : NisanWigderson.Design ℓ n a m) :
    (Σ pos : Fin m,
      ((j : Fin pos) → (D.overlap pos (Fin.castLE pos.isLt.le j) → Bool) → Bool) ×
      Bool × ({j : Fin m // pos < j} → Bool)) ≃ NisanWigderson.Reconstruction D where
  toFun := fun ⟨pos, table, bit, tail⟩ => ⟨pos, table, bit, tail⟩
  invFun := fun R => ⟨R.pos, R.table, R.bit, R.tail⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

/-- Exact cardinality of `NisanWigderson.Reconstruction D` equals
`∑ i : Fin m, 2 ^ reconstructionBits D i`. -/
private theorem card_reconstruction_eq {ℓ n a m : ℕ} (D : NisanWigderson.Design ℓ n a m)
    [Fintype (NisanWigderson.Reconstruction D)] :
    Fintype.card (NisanWigderson.Reconstruction D) =
      ∑ i : Fin m, 2 ^ NisanWigderson.reconstructionBits D i := by
  classical
  rw [Fintype.card_congr (reconstructionEquiv D).symm, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_bool]
  -- Count truth tables over each earlier block's overlap with `i`.
  have hpi : (∏ j : Fin i, Fintype.card ((D.overlap i (Fin.castLE i.isLt.le j) → Bool) → Bool)) =
      2 ^ (∑ j : Fin i, 2 ^ #(D.overlap i (Fin.castLE i.isLt.le j))) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  -- Count the `m - i - 1` tail padding positions strictly after `i`.
  have htail_card : Fintype.card {j : Fin m // i < j} = m - (i : ℕ) - 1 := by
    have hbij : Fintype.card {j : Fin m // i < j} = #(Finset.Ioo (i : ℕ) m) := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun j _ => (j : ℕ))
        (fun j hj => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, (Finset.mem_Ioo.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hk).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ioo]
  rw [hpi, htail_card, NisanWigderson.reconstructionBits, pow_add]
  have hi_lt : (i : ℕ) < m := i.isLt
  have h1 : 2 * 2 ^ (m - (i : ℕ) - 1) = 2 ^ (m - (i : ℕ)) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [h1]

section Soundness

/-- Distinguisher advantage of a deterministic Boolean test on the Nisan–Wigderson block
evaluation of `D` and `f` versus the uniform distribution. -/
private noncomputable def nwTestAdvantage {ℓ n a m_out : ℕ}
    (D : NisanWigderson.Design ℓ n a m_out) (f : BitString n → Bool)
    (test : BitString m_out → Bool) : ℝ :=
  ((((PMF.uniformOfFintype (BitString ℓ)).map fun y i => f (D.restrict i y)).map test)
      true).toReal -
    (((PMF.uniformOfFintype (BitString m_out)).map test) true).toReal

private theorem nwTestAdvantage_le_one {ℓ n a m_out : ℕ}
    (D : NisanWigderson.Design ℓ n a m_out) (f : BitString n → Bool)
    (test : BitString m_out → Bool) :
    nwTestAdvantage D f test ≤ 1 := by
  dsimp only [nwTestAdvantage]
  have hreal_le :
      ((((PMF.uniformOfFintype (BitString ℓ)).map fun y i => f (D.restrict i y)).map test)
          true).toReal ≤ 1 := by
    have hcoe := PMF.coe_le_one
      (((PMF.uniformOfFintype (BitString ℓ)).map fun y i => f (D.restrict i y)).map test) true
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hcoe)
  have hideal_nonneg :
      0 ≤ (((PMF.uniformOfFintype (BitString m_out)).map test) true).toReal :=
    ENNReal.toReal_nonneg
  linarith

private theorem trevisan_real_ideal_avg_gt {ℓ n a m_X m_out L : ℕ}
    (D : NisanWigderson.Design ℓ n a m_out)
    (C : ListCode (BitString m_X) (BitString n) Bool L)
    (source : PMF (BitString m_X)) {ε : ℝ}
    (hgt : ε < dist
      (source.bind fun x => (PMF.uniformOfFintype (BitString ℓ)).map
        fun y i => C.encode x (D.restrict i y))
      (PMF.uniformOfFintype (BitString m_out))) :
    ∃ test : BitString m_out → Bool,
      ε < ∑ x : BitString m_X, (source x).toReal * nwTestAdvantage D (C.encode x) test := by
  classical
  set P_out : PMF (BitString m_out) :=
    source.bind fun x => (PMF.uniformOfFintype (BitString ℓ)).map
      fun y i => C.encode x (D.restrict i y)
  set U_out : PMF (BitString m_out) := PMF.uniformOfFintype (BitString m_out)
  -- Take the optimal statistical-distance test `{u | U_out u < P_out u}`.
  set test : BitString m_out → Bool := fun u => decide ((U_out u).toReal < (P_out u).toReal)
  refine ⟨test, ?_⟩
  have hgap : ε < ∑ u : BitString m_out,
      if test u then (P_out u).toReal - (U_out u).toReal else 0 := by
    rw [PMF.dist_eq_sum_filter_lt] at hgt
    simpa only [Finset.sum_filter, test, decide_eq_true_eq] using hgt
  have hP_sum (u : BitString m_out) :
      (P_out u).toReal =
        ∑ x : BitString m_X, (source x).toReal *
          (((PMF.uniformOfFintype (BitString ℓ)).map
            fun y i => C.encode x (D.restrict i y)) u).toReal :=
    PMF.bind_apply_toReal source _ u
  -- Swap the order of summation from output strings `u` to source samples `x`.
  refine hgap.trans_eq ?_
  calc ∑ u : BitString m_out, (if test u then (P_out u).toReal - (U_out u).toReal else 0)
      = ∑ u : BitString m_out, ∑ x : BitString m_X, (source x).toReal *
          (if test u then
            (((PMF.uniformOfFintype (BitString ℓ)).map
              fun y i => C.encode x (D.restrict i y)) u).toReal - (U_out u).toReal
          else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases ht : test u
        · simp only [ht, ↓reduceIte, hP_sum u, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            PMF.sum_toReal, one_mul]
        · simp [ht]
    _ = ∑ x : BitString m_X, ∑ u : BitString m_out, (source x).toReal *
          (if test u then
            (((PMF.uniformOfFintype (BitString ℓ)).map
              fun y i => C.encode x (D.restrict i y)) u).toReal - (U_out u).toReal
          else 0) := Finset.sum_comm
    _ = ∑ x : BitString m_X, (source x).toReal * nwTestAdvantage D (C.encode x) test := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        dsimp only [nwTestAdvantage, U_out]
        rw [PMF.map_apply_toReal, PMF.map_apply_toReal, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by cases test u <;> simp

/-- Reverse Markov averaging: if `E[adv] > ε` with `adv ≤ 1`, then `Pr[adv ≥ ε / 2] > ε / 2`. -/
private theorem bad_mass_gt_half {α : Type*} [Fintype α] (source : PMF α) (adv : α → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hadv_le : ∀ x, adv x ≤ 1) (havg : ε < ∑ x, (source x).toReal * adv x) :
    ε / 2 < ∑ x ∈ Finset.univ.filter (fun x => ε / 2 ≤ adv x), (source x).toReal := by
  classical
  set Bad : Finset α := Finset.univ.filter fun x => ε / 2 ≤ adv x
  have hsplit : ∑ x, (source x).toReal * adv x =
      (∑ x ∈ Bad, (source x).toReal * adv x) +
        (∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal * adv x) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => ε / 2 ≤ adv x) _).symm
  have h1 : ∑ x ∈ Bad, (source x).toReal * adv x ≤ ∑ x ∈ Bad, (source x).toReal :=
    Finset.sum_le_sum fun x _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hadv_le x)
  have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal * adv x ≤
      ε / 2 :=
    calc ∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal * adv x
        ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal * (ε / 2) :=
          Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (le_of_not_ge (Finset.mem_filter.mp hx).2)
              ENNReal.toReal_nonneg
      _ = (∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal) * (ε / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (ε / 2) := by
          gcongr
          calc ∑ x ∈ Finset.univ.filter (fun x => ¬ ε / 2 ≤ adv x), (source x).toReal
              ≤ ∑ x, (source x).toReal :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
            _ = 1 := PMF.sum_toReal source
      _ = ε / 2 := one_mul _
  linarith

variable {t m_X m_out : ℕ}

private theorem card_reconstruction_trevisanDesign_le
    [Fintype (NisanWigderson.Reconstruction (trevisanDesign t m_out))] :
    Fintype.card (NisanWigderson.Reconstruction (trevisanDesign t m_out)) ≤
      m_out * 2 ^ (3 * m_out) := by
  rw [card_reconstruction_eq (trevisanDesign t m_out)]
  calc ∑ i : Fin m_out, 2 ^ NisanWigderson.reconstructionBits (trevisanDesign t m_out) i
      ≤ ∑ _i : Fin m_out, 2 ^ (3 * m_out) :=
        Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right two_pos
          (rrvWeakDesign_reconstructionBits_le (trevisanBlockSize t) m_out
            (one_le_trevisanBlockSize t) i)
    _ = m_out * 2 ^ (3 * m_out) := by simp

private theorem card_bad_le_recon_mul {L : ℕ} (hm : 1 ≤ m_out)
    (C : ListCode (BitString m_X) (BitString (trevisanBlockSize t)) Bool L)
    {ε : ℝ} (hε : 0 < ε) (hC_dec : C.ListDecodes (1 / 2 - ε / (4 * (m_out : ℝ))))
    (test : BitString m_out → Bool) :
    #(Finset.univ.filter fun x : BitString m_X =>
        ε / 2 ≤ nwTestAdvantage (trevisanDesign t m_out) (C.encode x) test) ≤
      m_out * 2 ^ (3 * m_out) * L := by
  classical
  set D := trevisanDesign t m_out
  set Bad := Finset.univ.filter fun x : BitString m_X =>
    ε / 2 ≤ nwTestAdvantage D (C.encode x) test
  have : Fintype (NisanWigderson.Reconstruction D) := Fintype.ofEquiv _ (reconstructionEquiv D)
  -- Every bad source string `x` is recovered by list-decoding some reconstruction's guess.
  have hbad_sub : Bad ⊆ Finset.univ.biUnion fun R : NisanWigderson.Reconstruction D =>
      C.candidates (R.guess test) := by
    intro x hx
    obtain ⟨R, hR⟩ := D.exists_reconstruction_agreement_ge (C.encode x) test
      hm (Finset.mem_filter.mp hx).2
    refine Finset.mem_biUnion.mpr ⟨R, Finset.mem_univ _, ?_⟩
    have hm_pos : (0 : ℝ) < (m_out : ℝ) := by exact_mod_cast hm
    have hδ_le_half : ε / (4 * (m_out : ℝ)) ≤ (ε / 2) / (m_out : ℝ) :=
      (div_div ε 2 (m_out : ℝ)) ▸
        div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
    have hR' : 1 / 2 + ε / (4 * (m_out : ℝ)) ≤
        (dens {z : BitString (trevisanBlockSize t) | R.guess test z = C.encode x z} : ℝ) := by
      linarith
    exact hC_dec.mem_candidates_of_half_add_le (by simpa only [eq_comm] using hR')
  -- Union-bound the bad set by `#(Reconstruction D) * L ≤ m_out * 2 ^ (3 * m_out) * L`.
  calc #Bad ≤ #(Finset.univ.biUnion fun R : NisanWigderson.Reconstruction D =>
          C.candidates (R.guess test)) := Finset.card_le_card hbad_sub
    _ ≤ ∑ _R : NisanWigderson.Reconstruction D, L :=
          (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun R _ => C.card_candidates_le _)
    _ = Fintype.card (NisanWigderson.Reconstruction D) * L := by simp
    _ ≤ m_out * 2 ^ (3 * m_out) * L :=
          Nat.mul_le_mul_right L card_reconstruction_trevisanDesign_le

private theorem mass_bad_le_half {α : Type*} (source : PMF α) (Bad : Finset α)
    {L : ℕ} (hm : 1 ≤ m_out) (hL : 1 ≤ L) {k_ent ε : ℝ} (hε : 0 < ε)
    (hsource : k_ent ≤ PMF.minEntropy source) (hcard_bad : #Bad ≤ m_out * 2 ^ (3 * m_out) * L)
    (hk : (3 * m_out : ℝ) + Real.logb 2 (2 * (m_out : ℝ) * (L : ℝ) / ε) ≤ k_ent) :
    ∑ x ∈ Bad, (source x).toReal ≤ ε / 2 := by
  have hm_pos : (0 : ℝ) < (m_out : ℝ) := by exact_mod_cast hm
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpow_le : (2 : ℝ) ^ (3 * m_out : ℝ) * (2 * (m_out : ℝ) * (L : ℝ) / ε) ≤
      (2 : ℝ) ^ k_ent :=
    calc (2 : ℝ) ^ (3 * m_out : ℝ) * (2 * (m_out : ℝ) * (L : ℝ) / ε)
        = (2 : ℝ) ^ (3 * m_out : ℝ) *
            (2 : ℝ) ^ (Real.logb 2 (2 * (m_out : ℝ) * (L : ℝ) / ε)) := by
          rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity)]
      _ = (2 : ℝ) ^ ((3 * m_out : ℝ) + Real.logb 2 (2 * (m_out : ℝ) * (L : ℝ) / ε)) := by
          rw [← Real.rpow_add zero_lt_two]
      _ ≤ (2 : ℝ) ^ k_ent := Real.rpow_le_rpow_of_exponent_le one_le_two hk
  -- Combine the per-point min-entropy bound `(source x).toReal ≤ 2 ^ (-k_ent)` with `#Bad`.
  calc ∑ x ∈ Bad, (source x).toReal
      ≤ ∑ _x ∈ Bad, (2 : ℝ) ^ (-k_ent) :=
        Finset.sum_le_sum fun x _ => (PMF.le_minEntropy_iff source).mp hsource x
    _ = (#Bad : ℝ) * (2 : ℝ) ^ (-k_ent) := by simp
    _ ≤ ((m_out * 2 ^ (3 * m_out) * L : ℕ) : ℝ) * ((2 : ℝ) ^ k_ent)⁻¹ := by
        rw [Real.rpow_neg zero_le_two]
        gcongr
    _ = (m_out : ℝ) * (2 : ℝ) ^ (3 * m_out : ℝ) * (L : ℝ) * ((2 : ℝ) ^ k_ent)⁻¹ := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← Real.rpow_natCast 2 (3 * m_out), Nat.cast_mul, Nat.cast_ofNat]
    _ ≤ ε / 2 := by
        rw [mul_inv_le_iff₀ (by positivity)]
        have hmul : (m_out : ℝ) * (2 : ℝ) ^ (3 * m_out : ℝ) * (L : ℝ) =
            (ε / 2) * ((2 : ℝ) ^ (3 * m_out : ℝ) * (2 * (m_out : ℝ) * (L : ℝ) / ε)) := by
          field_simp [hε.ne']
        rw [hmul]
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- **Trevisan's extractor theorem** ([Trevisan2001], [RazReingoldVadhan2002], [Vadhan2012]):
for `1 ≤ m_out`, `0 < ε ≤ 1`, and field parameter `t` satisfying
`(rsCoeffCount t m_X : ℝ) / (2 * 2 ^ (2 * 3 ^ t)) ≤ (ε / (4 * m_out)) ^ 2`,
`trevisanExtractor t m_X m_out` is a `(k_ent, ε)`-extractor whenever
`3 * m_out + Real.logb 2 (2 * m_out * (⌊1 / (2 * (ε / (4 * m_out)) ^ 2)⌋₊ + 1) / ε) ≤ k_ent`. -/
theorem isExtractor_trevisanExtractor (hm : 1 ≤ m_out)
    {k_ent ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (hcode : (rsCoeffCount t m_X : ℝ) / (2 * (2 ^ (2 * 3 ^ t) : ℝ)) ≤
      (ε / (4 * (m_out : ℝ))) ^ 2)
    (hk : (3 * m_out : ℝ) +
      Real.logb 2 (2 * (m_out : ℝ) *
        ((Nat.floor (1 / (2 * (ε / (4 * (m_out : ℝ))) ^ 2)) + 1 : ℕ) : ℝ) / ε) ≤ k_ent) :
    IsExtractor (trevisanExtractor t m_X m_out) k_ent ε := by
  classical
  set D := trevisanDesign t m_out
  set δ : ℝ := ε / (4 * (m_out : ℝ))
  have hm_pos : (0 : ℝ) < (m_out : ℝ) := by exact_mod_cast hm
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by cast_linarith [hm, hε_le])
  -- Phase 1: obtain the Johnson list-decodable code for `rsHadamardEncode t m_X`.
  obtain ⟨C, hC_enc, hC_dec⟩ := exists_rsHadamard_listCode t m_X hδ_pos hδ_le hcode
  intro source hsource
  by_contra hgt
  push Not at hgt
  have hgt' : ε < dist
      (source.bind fun x => (PMF.uniformOfFintype (BitString (trevisanSeedLength t))).map
        fun y i => C.encode x (D.restrict i y))
      (PMF.uniformOfFintype (BitString m_out)) := by
    rw [hC_enc]
    exact hgt
  -- Phase 2: extract a deterministic test whose average advantage exceeds `ε`, then isolate the
  -- heavy set of bad source strings (`adv ≥ ε / 2`).
  obtain ⟨test, havg⟩ := trevisan_real_ideal_avg_gt D C source hgt'
  have hbad_mass := bad_mass_gt_half source (fun x => nwTestAdvantage D (C.encode x) test)
    hε.le (fun x => nwTestAdvantage_le_one D (C.encode x) test) havg
  -- Phase 3: compare the lower bound `> ε / 2` with the reconstruction-counting upper bound.
  have hcard_bad := card_bad_le_recon_mul hm C hε hC_dec test
  have hmass_upper := mass_bad_le_half source
    (Finset.univ.filter fun x => ε / 2 ≤ nwTestAdvantage D (C.encode x) test)
    hm (Nat.succ_pos _) hε hsource hcard_bad hk
  linarith

end Soundness

/-! ### Closed-form parameter instantiation -/

/-- Required min-entropy `k_ent` for `trevisanExtractor` with output length `extOutLen` and inverse
error `extInvEps`. -/
abbrev trevisanMinEntReq (extOutLen extInvEps : ℕ) : ℕ :=
  3 * extOutLen + 3 * (Nat.log 2 (extInvEps * extOutLen + 2) + 1) + 6

/-- Trinomial field step for the Reed–Solomon ∘ Hadamard code inside `trevisanExtractor`. -/
abbrev trevisanRsTrinStep (extOutLen extInvEps sourceLen : ℕ) : ℕ :=
  trinomialStep (16 * (sourceLen + 1) * extInvEps ^ 2 * extOutLen ^ 2) 1

private theorem trevisanMinEntReq_ge_logb {extOutLen extInvEps : ℕ}
    (hExtOut : 1 ≤ extOutLen) (hInvEps : 1 ≤ extInvEps) :
    (3 * (extOutLen : ℝ)) +
      Real.logb 2 (2 * (extOutLen : ℝ) *
        ((Nat.floor (1 / (2 * ((1 / (extInvEps : ℝ)) / (4 * (extOutLen : ℝ))) ^ 2)) + 1 : ℕ) :
          ℝ) / (1 / (extInvEps : ℝ))) ≤
      (trevisanMinEntReq extOutLen extInvEps : ℝ) := by
  set p := extInvEps * extOutLen
  have hinv_pos : (0 : ℝ) < (extInvEps : ℝ) := by exact_mod_cast hInvEps
  have hm_pos : (0 : ℝ) < (extOutLen : ℝ) := by exact_mod_cast hExtOut
  -- Simplify the exact integer list size `⌊8 * p ^ 2⌋₊ + 1 = 8 * p ^ 2 + 1`.
  have hval : 1 / (2 * ((1 / (extInvEps : ℝ)) / (4 * (extOutLen : ℝ))) ^ 2) =
      ((8 * p ^ 2 : ℕ) : ℝ) := by
    simp only [p, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  rw [hval, Nat.floor_natCast]
  -- Upper-bound the logarithm argument by a power of two using `Nat.lt_pow_succ_log_self`.
  have harg_eq :
      2 * (extOutLen : ℝ) * ((8 * p ^ 2 + 1 : ℕ) : ℝ) / (1 / (extInvEps : ℝ)) =
        ((2 * p * (8 * p ^ 2 + 1) : ℕ) : ℝ) := by
    simp only [p, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    field_simp
  have hp : 1 ≤ p := Nat.mul_pos hInvEps hExtOut
  have hlt_pow := Nat.lt_pow_succ_log_self one_lt_two (p + 2)
  have hnat_le : 2 * p * (8 * p ^ 2 + 1) ≤ 2 ^ (3 * (Nat.log 2 (p + 2) + 1) + 6) :=
    calc 2 * p * (8 * p ^ 2 + 1)
        ≤ 64 * p ^ 3 := by nlinarith
      _ ≤ 64 * (2 ^ (Nat.log 2 (p + 2) + 1)) ^ 3 :=
          Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 3)
      _ = 2 ^ (3 * (Nat.log 2 (p + 2) + 1) + 6) := by
          rw [← pow_mul, mul_comm _ 3, pow_add]
          norm_num
          ring
  have harg_le : 2 * (extOutLen : ℝ) * ((8 * p ^ 2 + 1 : ℕ) : ℝ) / (1 / (extInvEps : ℝ)) ≤
      (2 : ℝ) ^ (3 * (Nat.log 2 (p + 2) + 1) + 6 : ℕ) := by
    rw [harg_eq]
    exact_mod_cast hnat_le
  have hlog_le := Real.logb_le_logb_of_le one_lt_two (by positivity) harg_le
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog_le
  dsimp only [trevisanMinEntReq]
  cast_linarith [hlog_le]

/-- `trevisanExtractor` at `trevisanRsTrinStep` and `trevisanMinEntReq` is a
`(trevisanMinEntReq extOutLen extInvEps, 1 / extInvEps)`-extractor whenever `1 ≤ extOutLen` and
`1 ≤ extInvEps`. -/
theorem isExtractor_trevisanExtractor_of_params {sourceLen extOutLen extInvEps : ℕ}
    (hExtOut : 1 ≤ extOutLen) (hInvEps : 1 ≤ extInvEps) :
    IsExtractor
      (trevisanExtractor (trevisanRsTrinStep extOutLen extInvEps sourceLen) sourceLen extOutLen)
      (trevisanMinEntReq extOutLen extInvEps : ℝ) (1 / (extInvEps : ℝ)) := by
  set t := trevisanRsTrinStep extOutLen extInvEps sourceLen
  have hinv_pos : (0 : ℝ) < (extInvEps : ℝ) := by exact_mod_cast hInvEps
  have hm_pos : (0 : ℝ) < (extOutLen : ℝ) := by exact_mod_cast hExtOut
  -- Verify the Reed–Solomon ∘ Hadamard code-rate condition from `le_two_pow_trinomialDeg`.
  have hcode : (rsCoeffCount t sourceLen : ℝ) / (2 * (2 ^ (2 * 3 ^ t) : ℝ)) ≤
      ((1 / (extInvEps : ℝ)) / (4 * (extOutLen : ℝ))) ^ 2 := by
    have hrhs : ((1 / (extInvEps : ℝ)) / (4 * (extOutLen : ℝ))) ^ 2 =
        1 / (16 * (extInvEps : ℝ) ^ 2 * (extOutLen : ℝ) ^ 2) := by
      field_simp
      ring
    rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hnat : rsCoeffCount t sourceLen * (16 * extInvEps ^ 2 * extOutLen ^ 2) ≤
        2 * 2 ^ (2 * 3 ^ t) :=
      calc rsCoeffCount t sourceLen * (16 * extInvEps ^ 2 * extOutLen ^ 2)
          ≤ (sourceLen + 1) * (16 * extInvEps ^ 2 * extOutLen ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_self _ _) 1)
        _ = 16 * (sourceLen + 1) * extInvEps ^ 2 * extOutLen ^ 2 := by ring
        _ ≤ 2 ^ (2 * 3 ^ t) := le_two_pow_trinomialDeg _ 1
        _ ≤ 2 * 2 ^ (2 * 3 ^ t) := Nat.le_mul_of_pos_left _ (by decide)
    exact_mod_cast hnat
  exact isExtractor_trevisanExtractor hExtOut (by positivity)
    (div_le_one_of_le₀ (Nat.one_le_cast.mpr hInvEps) (Nat.cast_nonneg _)) hcode
    (trevisanMinEntReq_ge_logb hExtOut hInvEps)

end Cslib.Probability
