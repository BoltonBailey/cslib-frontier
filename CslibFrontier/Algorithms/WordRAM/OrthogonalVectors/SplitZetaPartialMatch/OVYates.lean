/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Radix
import CslibFrontier.Algorithms.WordRAM.Yates
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Tactic.ValidProg

/-!
# Native `Basis.standard` Word-RAM `#OV` solver via binary Yates zeta transform

Constructs a width-blind, random-free `Basis.standard` Word-RAM program
(`exists_sharpOV_zeta_program`) computing exact per-query orthogonal-vector counts `sharpOV` on
`encodeOVFlat` in `O(|A| (d + 1) + (d + 1) 2 ^ d + |B| (d + 1))` instructions, reusing the in-place
binary Yates subset-zeta butterfly `Cslib.Algorithms.WordRAM.Yates.natZetaAtProg`.

## Main results

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpOV_zeta_program`: width-blind
  deterministic `Program .standard` computing `sharpOV` on `encodeOVFlat` under `OVFitsWidth`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.sharpOV_zeta_time_le_rpow`: explicit
  `O((d + 1) · N ^ max 1 c)` subquadratic bound for `#OV` whenever `c < 2`.

## Implementation notes

* The solver executes three phases in flat memory: (1) scatter `A` into a zero-initialized `2 ^ d`
  frequency table (`ovScatterBody`), (2) apply `Yates.natZetaAtProg` in place to obtain subset sums
  over all submasks, and (3) for each `b ∈ B`, look up the complement `(2 ^ d - 1) - mask(b)`
  (`ovQueryBody`).
* All intermediate safety invariants (`OVScatterBodySafe`, `OVQueryBodySafe`, `OVZetaSafe`) are
  modeled as `Prop`-valued `structure`s with named fields so realization goals resolve directly by
  field name.

## References

* [A. Björklund, T. Husfeldt, M. Koivisto, *Set Partitioning via
  Inclusion–Exclusion*][BjorklundHusfeldtKoivisto2009]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Algorithms.WordRAM.OrthogonalVectors

open Cslib.Complexity Cslib.WordRAM Turing.MultiTapeTM

section OVYatesImpl

open Cslib.BitString Cslib.DataStructure Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.FramedLoop
open Cslib.Algorithms.Lean.Yates (maskSet maskIndex maskSet_maskIndex maskIndex_maskSet mem_maskSet)
open Cslib.Algorithms.WordRAM
open Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal

attribute [local wram_arith] ovZetaWordBound

private def ovVecMask (d : ℕ) (a : List Bool) : ℕ :=
  packRadix 2 d fun k => (a.getD k false).toNat

private theorem ovVecMask_lt (d : ℕ) (a : List Bool) : ovVecMask d a < 2 ^ d :=
  packRadix_lt _ fun k _ => by cases a.getD k false <;> decide

private def ovFreq (A : List (List Bool)) (d : ℕ) (k : Fin (2 ^ d)) : ℕ :=
  A.countP fun a => decide (ovVecMask d a = k.val)

private theorem sum_ovFreq (A : List (List Bool)) (d : ℕ) :
    ∑ k : Fin (2 ^ d), ovFreq A d k = A.length := by
  induction A with
  | nil => simp [ovFreq]
  | cons a rest ih =>
    simp only [ovFreq] at ih ⊢
    have h1 (k : Fin (2 ^ d)) :
        (ovVecMask d a = k.val) ↔ (⟨ovVecMask d a, ovVecMask_lt d a⟩ : Fin (2 ^ d)) = k := by
      simp [Fin.ext_iff]
    simp [List.countP_cons, Finset.sum_add_distrib, ih, h1]

private theorem sum_powerset_ovFreq (A : List (List Bool)) (d : ℕ) (k : Fin (2 ^ d)) :
    ∑ S ∈ (maskSet d k.val).powerset, ovFreq A d (maskIndex S) =
      A.countP fun a => decide (maskSet d (ovVecMask d a) ⊆ maskSet d k.val) := by
  induction A with
  | nil => simp [ovFreq]
  | cons a rest ih =>
    simp only [ovFreq] at ih ⊢
    have heq (S : Finset (Fin d)) :
        ovVecMask d a = (maskIndex S).val ↔ maskSet d (ovVecMask d a) = S :=
      ⟨fun h => by rw [h, maskSet_maskIndex], fun h => by
        simpa [h] using congrArg Fin.val (maskIndex_maskSet ⟨ovVecMask d a, ovVecMask_lt d a⟩).symm⟩
    simp [List.countP_cons, Finset.sum_add_distrib, ih, heq]

/-! ### Scatter, Yates, and complement-lookup `Memory.Prog` subroutines -/

private structure OVScatterEnv where
  d : ℕ
  baseF : ℕ

private word_enc_structure encOVScatterEnv : OVScatterEnv where
  d : wordWords, baseF : wordWords

private instance : WordEncoding OVScatterEnv := ⟨2, encOVScatterEnv⟩

private def ovScatterBody (x : OVScatterEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let i := Prod.snd x
  let _ ← Memory.read 0
  let mask ← radixEncodeProg ⟨2, env.d, 4 + i * env.d⟩
  let cell := env.baseF + mask
  let cur ← Memory.read cell
  Memory.write cell (cur + 1)

private structure OVScatterBodySafe (w : ℕ) (x : OVScatterEnv × ℕ) (s : Memory.State) : Prop where
  fitsTwo : Fits w 2
  vecBaseFits : Fits w (4 + x.2 * x.1.d)
  radixSafe : RadixEncodeSafe w ⟨2, x.1.d, 4 + x.2 * x.1.d⟩ s
  cellFits : Fits w (x.1.baseF +
    (Memory.spec 0).clientResult s (radixEncodeProg ⟨2, x.1.d, 4 + x.2 * x.1.d⟩))
  incFits : Fits w (((Memory.spec 0).clientState s
    (radixEncodeProg ⟨2, x.1.d, 4 + x.2 * x.1.d⟩)).mem (x.1.baseF +
      (Memory.spec 0).clientResult s (radixEncodeProg ⟨2, x.1.d, 4 + x.2 * x.1.d⟩)) + 1)

private theorem ovScatterBody_realizes :
    Realizes .exact ovScatterBody WordEncoding.encode WordEncoding.encode
      OVScatterBodySafe (fun _ _ => 0) := by
  unfold ovScatterBody
  realize [radixEncodeProg_realizes]
  all_goals first
    | exact h.fitsTwo | exact h.vecBaseFits | exact h.radixSafe | exact h.cellFits | exact h.incFits

private structure OVQueryEnv where
  d : ℕ
  qBase : ℕ
  twoPowD : ℕ
  baseF : ℕ
  outBase : ℕ

private word_enc_structure encOVQueryEnv : OVQueryEnv where
  d : wordWords, qBase : wordWords, twoPowD : wordWords, baseF : wordWords, outBase : wordWords

private instance : WordEncoding OVQueryEnv := ⟨5, encOVQueryEnv⟩

private def ovQueryBody (x : OVQueryEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let j := Prod.snd x
  let _ ← Memory.read 0
  let maskB ← radixEncodeProg ⟨2, env.d, env.qBase + j * env.d⟩
  let compB := (env.twoPowD - 1) - maskB
  let ans ← Memory.read (env.baseF + compB)
  Memory.write (env.outBase + 1 + j) ans

private structure OVQueryBodySafe (w : ℕ) (x : OVQueryEnv × ℕ) (s : Memory.State) : Prop where
  fitsTwo : Fits w 2
  vecBaseFits : Fits w (x.1.qBase + x.2 * x.1.d)
  radixSafe : RadixEncodeSafe w ⟨2, x.1.d, x.1.qBase + x.2 * x.1.d⟩ s
  twoPowPos : 1 ≤ x.1.twoPowD
  maskLe : (Memory.spec 0).clientResult s (radixEncodeProg ⟨2, x.1.d, x.1.qBase + x.2 * x.1.d⟩) ≤
    x.1.twoPowD - 1
  cellFits : Fits w (x.1.baseF +
    ((x.1.twoPowD - 1) -
      (Memory.spec 0).clientResult s (radixEncodeProg ⟨2, x.1.d, x.1.qBase + x.2 * x.1.d⟩)))
  outAddrFits : Fits w (x.1.outBase + 1 + x.2)

private theorem ovQueryBody_realizes :
    Realizes .exact ovQueryBody WordEncoding.encode WordEncoding.encode
      OVQueryBodySafe (fun _ _ => 0) := by
  unfold ovQueryBody
  realize [radixEncodeProg_realizes]
  all_goals first
    | exact h.fitsTwo | exact h.vecBaseFits | exact h.radixSafe | exact h.twoPowPos
    | exact h.maskLe | exact h.cellFits | exact h.outAddrFits

private def ovZetaProg (hdr : OVHeader) : Memory.Prog ℕ := do
  let twoPowD ← Yates.pow2Prog hdr.d
  let baseF ← Memory.alloc twoPowD
  forRangeProg ovScatterBody ⟨hdr.d, baseF⟩ hdr.nA
  let half ← pure (twoPowD / 2)
  let _ ← Yates.natZetaAtProg ⟨baseF, hdr.d, half⟩
  let outLen ← pure (hdr.nB + 1)
  let outBase ← Memory.allocDirty outLen
  Memory.write outBase hdr.nB
  let qBase ← pure (4 + hdr.nA * hdr.d)
  forRangeProg ovQueryBody ⟨hdr.d, qBase, twoPowD, baseF, outBase⟩ hdr.nB
  pure outBase

private abbrev ovZetaTwoPow (hdr : OVHeader) (s : Memory.State) : ℕ :=
  (Memory.spec 0).clientResult s (Yates.pow2Prog hdr.d)

private abbrev ovZetaS1 (hdr : OVHeader) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s (Yates.pow2Prog hdr.d)

private abbrev ovZetaS2 (hdr : OVHeader) (s : Memory.State) : Memory.State :=
  ⟨clear (ovZetaS1 hdr s).mem (ovZetaS1 hdr s).frontier (ovZetaTwoPow hdr s),
    (ovZetaS1 hdr s).frontier + ovZetaTwoPow hdr s⟩

private abbrev ovZetaS3 (hdr : OVHeader) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (ovZetaS2 hdr s)
    (forRangeProg ovScatterBody ⟨hdr.d, (ovZetaS1 hdr s).frontier⟩ hdr.nA)

private abbrev ovZetaS4 (hdr : OVHeader) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (ovZetaS3 hdr s)
    (Yates.natZetaAtProg ⟨(ovZetaS1 hdr s).frontier, hdr.d, ovZetaTwoPow hdr s / 2⟩)

private abbrev ovZetaS6 (hdr : OVHeader) (s : Memory.State) : Memory.State :=
  ⟨Function.update (ovZetaS4 hdr s).mem (ovZetaS4 hdr s).frontier hdr.nB,
    (ovZetaS4 hdr s).frontier + (hdr.nB + 1)⟩

private structure OVZetaSafe (w : ℕ) (hdr : OVHeader) (s : Memory.State) : Prop where
  fitsFour : Fits w 4
  pow2Safe : Yates.Pow2ProgSafe w hdr.d s
  scatterSafe : forRangeSafe ovScatterBody OVScatterBodySafe w
    ⟨hdr.d, (ovZetaS1 hdr s).frontier⟩ hdr.nA (ovZetaS2 hdr s)
  yatesSafe : Yates.NatZetaAtSafe w
    ⟨(ovZetaS1 hdr s).frontier, hdr.d, ovZetaTwoPow hdr s / 2⟩ (ovZetaS3 hdr s)
  outLenFits : Fits w (hdr.nB + 1)
  qBaseFits : Fits w (4 + hdr.nA * hdr.d)
  querySafe : forRangeSafe ovQueryBody OVQueryBodySafe w
    ⟨hdr.d, 4 + hdr.nA * hdr.d, ovZetaTwoPow hdr s, (ovZetaS1 hdr s).frontier,
      (ovZetaS4 hdr s).frontier⟩ hdr.nB (ovZetaS6 hdr s)

private theorem ovZetaProg_realizes :
    Realizes .exact ovZetaProg encOVHeader wordWords OVZetaSafe (fun hdr _ => 2 * hdr.d) := by
  unfold ovZetaProg
  realize [Yates.pow2Prog_realizes,
    realizes_forRangeProg ovScatterBody_realizes (fun _ _ => by prog_cost [ovScatterBody]),
    Yates.natZetaAtProg_realizes,
    realizes_forRangeProg ovQueryBody_realizes (fun _ _ => by prog_cost [ovQueryBody])]
  all_goals first
    | exact h.fitsFour.of_le (by omega) | exact h.pow2Safe | exact h.scatterSafe
    | omega | exact h.yatesSafe | exact h.outLenFits | exact h.qBaseFits | exact h.querySafe

/-! ### Bit-complement arithmetic and `FramedTriple` specifications -/

private theorem geom_sum_two_pow (d : ℕ) :
    packRadix 2 d (fun _ => 1) = 2 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [packRadix, Finset.sum_range_succ, ← packRadix, ih, one_mul, pow_succ']
    have := Nat.one_le_two_pow (n := d); omega

private theorem comp_vecBitMask_eq (d : ℕ) (b : List Bool) :
    (2 ^ d - 1) - ovVecMask d b = packRadix 2 d (fun k => (!b.getD k false).toNat) := by
  suffices ovVecMask d b + packRadix 2 d (fun k => (!b.getD k false).toNat) = 2 ^ d - 1 by omega
  rw [← geom_sum_two_pow d, ovVecMask, packRadix, packRadix, packRadix, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by cases b.getD k false <;> simp

private theorem ovScatter_spec (A : List (List Bool)) (d baseF : ℕ) {w : ℕ} (s₂ : Memory.State)
    (hs₂_fr : s₂.frontier = baseF + 2 ^ d)
    (hbaseF_ge : 4 + A.length * d ≤ baseF)
    (hs₂_zero : ∀ m < 2 ^ d, s₂.mem (baseF + m) = 0)
    (hmemA : ∀ i (hi : i < A.length), ∀ k < d,
      s₂.mem (4 + i * d + k) = (A[i].getD k false).toNat)
    (hfit_baseF : Fits w (baseF + 2 ^ d)) (hfit_nA : Fits w (A.length + 2)) :
    forRangeSafe ovScatterBody OVScatterBodySafe w ⟨d, baseF⟩ A.length s₂ ∧
      Memory.FramedTriple w s₂ (forRangeProg ovScatterBody ⟨d, baseF⟩ A.length)
        ((d + 3) * A.length) (Set.Ico baseF (baseF + 2 ^ d)) fun _ t =>
          t.frontier = s₂.frontier ∧
          ∀ k : Fin (2 ^ d), t.mem (baseF + k.val) = ovFreq A d k := by
  have hpow2_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine forRangeProg_framed
    (fun i t => t.frontier = s₂.frontier ∧
      ∀ k : Fin (2 ^ d), t.mem (baseF + k.val) = ovFreq (A.take i) d k)
    ⟨rfl, fun k => by simp [ovFreq, hs₂_zero k.val k.isLt]⟩
    (fun i hi t ⟨ht_fr, ht_arr⟩ ⟨_, hframe⟩ => ?_)
    fun t ⟨ht_fr, harr⟩ _ =>
      ⟨ht_fr, fun k => by rw [harr k, List.take_of_length_le le_rfl]⟩
  have hi_mul : i * d + d ≤ A.length * d := Nat.succ_mul i d ▸ Nat.mul_le_mul_right d hi
  have hvec_mem : ∀ k < d, t.mem (4 + i * d + k) = (A[i].getD k false).toNat := fun k hk =>
    (hframe (4 + i * d + k) (by omega) (by region_omega)).trans (hmemA i hi k hk)
  obtain ⟨hr_safe, hr_ft', hr_res, hr_st⟩ := radixEncode_from_mem (w := w) (mult := 2)
    (len := d) (base := 4 + i * d) (fun k => (A[i].getD k false).toNat) t Nat.zero_lt_two (by omega)
    hvec_mem (fun k _ => by cases A[i].getD k false <;> decide)
    (hfit_baseF.of_le (by omega)) (by fits)
  let mask := ovVecMask d A[i]
  change Memory.FramedTriple w t (radixEncodeProg ⟨2, d, 4 + i * d⟩) d ∅
    (fun r t' => r = mask ∧ t' = t) at hr_ft'
  have hmask_lt : mask < 2 ^ d := ovVecMask_lt d A[i]
  have hcur_le : t.mem (baseF + mask) ≤ i :=
    (ht_arr ⟨mask, hmask_lt⟩).symm ▸ List.countP_le_length.trans (by simp [hi.le])
  refine ⟨⟨by fits, hfit_baseF.of_le (by dsimp only; omega), hr_safe,
    hr_res.symm ▸ (by fits : Fits w (baseF + mask)), ?_⟩, ?_⟩
  · dsimp only
    rw [hr_res, hr_st]
    change Fits w (t.mem (baseF + mask) + 1)
    fits
  unfold ovScatterBody
  framed_walk
  refine ⟨ht_fr, fun k => ?_⟩
  dsimp only [ovFreq]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.countP_append,
    List.countP_singleton]
  by_cases hm_eq : k.val = mask
  · simp [hm_eq, ht_arr ⟨mask, hmask_lt⟩, ovFreq, mask]
  · simp [Function.update_of_ne (by omega : baseF + k.val ≠ baseF + mask), ht_arr k,
      ovFreq, mask, Ne.symm hm_eq]

private theorem maskSet_subset_comp_countP_eq (p : OVInstance)
    {j : ℕ} (hj : j < p.right.length) :
    (p.left.countP fun a => decide (maskSet (OV.dim p) (ovVecMask (OV.dim p) a) ⊆
        maskSet (OV.dim p) ((2 ^ OV.dim p - 1) - ovVecMask (OV.dim p) p.right[j]))) =
      (sharpOV p).getD j 0 := by
  set d := OV.dim p
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [sharpOV, hj])]
  simp only [Option.getD_some, sharpOV, List.getElem_map]
  refine List.countP_congr fun a ha => ?_
  simp only [decide_eq_true_eq]
  have ha_len : a.length ≤ d := le_listMax (f := List.length) (List.mem_append_left _ ha)
  have hbit (f : ℕ → Bool) {r} (hr : r < d) :
      (packRadix 2 d fun k => (f k).toNat).testBit r = f r := by
    have ht := (Nat.toNat_testBit _ r).trans <|
      packRadix_field (base := 2) (fun k => (f k).toNat) (fun k _ => by cases f k <;> decide) hr
    cases h1 : (packRadix 2 d fun k => (f k).toNat).testBit r <;> cases h2 : f r <;> simp_all
  rw [Finset.subset_iff, OV.orthogonal_iff_forall_lt]
  refine ⟨fun h r hr => ?_, fun h r hr_mem => ?_⟩
  · have hr_d : r < d := lt_of_lt_of_le hr ha_len
    cases ha_r : a.getD r false with
    | false => exact Or.inl rfl
    | true =>
      have := h (show (⟨r, hr_d⟩ : Fin d) ∈ maskSet d (ovVecMask d a) from
        mem_maskSet.mpr ((hbit _ hr_d).trans ha_r))
      rw [mem_maskSet, comp_vecBitMask_eq, hbit _ hr_d, Bool.not_eq_true'] at this
      exact Or.inr this
  · have ha1 : a.getD r.val false = true :=
      (hbit (fun k => a.getD k false) r.isLt).symm.trans (mem_maskSet.mp hr_mem)
    have hr_a : r.val < a.length := by
      by_contra hge
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ha1
    rw [mem_maskSet, comp_vecBitMask_eq, hbit _ r.isLt, Bool.not_eq_true']
    exact (h r.val hr_a).resolve_left (by rw [ha1]; decide)

private theorem ovQuery_spec (p : OVInstance) (baseF outBase : ℕ) {w : ℕ}
    (s₆ : Memory.State)
    (hout_eq : outBase = baseF + 2 ^ OV.dim p)
    (hs₆_fr : s₆.frontier = outBase + (p.right.length + 1))
    (hs₆_out0 : s₆.mem outBase = p.right.length)
    (hbaseF_ge : 4 + (p.left.length + p.right.length) * OV.dim p ≤ baseF)
    (hs₆_memB : ∀ j (hj : j < p.right.length), ∀ k < OV.dim p,
      s₆.mem (4 + p.left.length * OV.dim p + j * OV.dim p + k) =
        (p.right[j].getD k false).toNat)
    (hs₆_freq : ∀ k : Fin (2 ^ OV.dim p),
      s₆.mem (baseF + k.val) =
        p.left.countP fun a => decide (maskSet (OV.dim p) (ovVecMask (OV.dim p) a) ⊆
          maskSet (OV.dim p) k.val))
    (hfit_out : Fits w (outBase + (p.right.length + 1))) (hfit_nA : Fits w p.left.length) :
    forRangeSafe ovQueryBody OVQueryBodySafe w
      ⟨OV.dim p, 4 + p.left.length * OV.dim p, 2 ^ OV.dim p, baseF, outBase⟩ p.right.length s₆ ∧
      Memory.FramedTriple w s₆
        (forRangeProg ovQueryBody
          ⟨OV.dim p, 4 + p.left.length * OV.dim p, 2 ^ OV.dim p, baseF, outBase⟩ p.right.length)
        ((OV.dim p + 3) * p.right.length) (Set.Ico (outBase + 1) (outBase + 1 + p.right.length))
        fun _ t =>
          t.mem outBase = p.right.length ∧
          ∀ j, j < p.right.length → t.mem (outBase + 1 + j) = (sharpOV p).getD j 0 := by
  set d := OV.dim p
  have hpow2_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine forRangeProg_framed
    (fun j t => t.frontier = s₆.frontier ∧ t.mem outBase = p.right.length ∧
      ∀ r, r < j → t.mem (outBase + 1 + r) = (sharpOV p).getD r 0)
    ⟨rfl, hs₆_out0, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    (fun j hj t ⟨ht_fr, ht_out0, ht_prev⟩ ⟨_, hframe⟩ => ?_)
    fun t ⟨_, ht_out0, ht_prev⟩ _ => ⟨ht_out0, ht_prev⟩
  have hmul_split := Nat.add_mul p.left.length p.right.length d
  have hj_end : j * d + d ≤ p.right.length * d := Nat.succ_mul j d ▸ Nat.mul_le_mul_right d hj
  have hvecB : ∀ k < d,
      t.mem (4 + p.left.length * d + j * d + k) = (p.right[j].getD k false).toNat := fun k hk =>
    (hframe _ (by omega) (by region_omega)).trans (hs₆_memB j hj k hk)
  obtain ⟨hr_safe, hr_ft', hr_res, _⟩ := radixEncode_from_mem (w := w) (mult := 2)
    (len := d) (base := 4 + p.left.length * d + j * d)
    (fun k => (p.right[j].getD k false).toNat) t Nat.zero_lt_two (by omega) hvecB
    (fun k _ => by cases p.right[j].getD k false <;> decide)
    (hfit_out.of_le (by omega)) (hfit_out.of_le (by omega))
  let maskB := ovVecMask d p.right[j]
  change Memory.FramedTriple w t (radixEncodeProg ⟨2, d, 4 + p.left.length * d + j * d⟩) d ∅
    (fun r t' => r = maskB ∧ t' = t) at hr_ft'
  have hmask_lt : maskB < 2 ^ d := ovVecMask_lt d p.right[j]
  let compB := (2 ^ d - 1) - maskB
  have hfreq_val : t.mem (baseF + compB) =
      p.left.countP fun a => decide (maskSet d (ovVecMask d a) ⊆ maskSet d compB) :=
    (hframe (baseF + compB) (by omega) (by region_omega)).trans (hs₆_freq ⟨compB, by omega⟩)
  refine ⟨⟨hfit_out.of_le (by omega), hfit_out.of_le (by dsimp only; omega), hr_safe,
    hpow2_pos, hr_res.symm ▸ (by omega : maskB ≤ 2 ^ d - 1),
    hr_res.symm ▸ hfit_out.of_le (by omega : baseF + compB ≤ outBase + (p.right.length + 1)),
    hfit_out.of_le (by dsimp only; omega)⟩, ?_⟩
  have hfit_ans : Fits w (t.mem (baseF + compB)) :=
    hfit_nA.of_le (hfreq_val ▸ List.countP_le_length)
  unfold ovQueryBody
  framed_walk
  refine ⟨ht_fr, by simpa only [Function.update_of_ne (by omega : outBase ≠ outBase + 1 + j)] using
    ht_out0, fun r hr => ?_⟩
  dsimp only
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
  · rw [Function.update_of_ne (by omega)]
    exact ht_prev r hlt
  · rw [Function.update_self, hfreq_val, maskSet_subset_comp_countP_eq p hj]

private theorem ovZetaProg_spec (p : OVInstance) {w : ℕ}
    (hfit : OVFitsWidth p w) :
    OVZetaSafe w ⟨OV.dim p, p.left.length, p.right.length⟩ (Memory.State.init (encodeOVFlat p)) ∧
      Memory.FramedTriple w (Memory.State.init (encodeOVFlat p))
        (ovZetaProg ⟨OV.dim p, p.left.length, p.right.length⟩)
        (5 * (p.left.length * (OV.dim p + 1) + (OV.dim p + 1) * 2 ^ OV.dim p +
          p.right.length * (OV.dim p + 1) + 1))
        Set.univ fun r t =>
          outputList t.mem r = sharpOV p ∧ Fits w (r + (sharpOV p).length) := by
  set d := OV.dim p
  set hdr : OVHeader := ⟨d, p.left.length, p.right.length⟩
  set s₀ := Memory.State.init (encodeOVFlat p)
  have hpow2_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hmul_split := Nat.add_mul p.left.length p.right.length d
  have hfr0 : s₀.frontier = 4 + (p.left.length + p.right.length) * d := by
    have hlen : (encodeOVFlat p).length = 3 + (p.left.length + p.right.length) * d :=
      length_encodeOVFlat p
    simp only [s₀, Memory.State.init, hlen]; omega
  let baseF := s₀.frontier
  have hbaseF : baseF = 4 + (p.left.length + p.right.length) * d := hfr0
  let s₂ : Memory.State := ⟨clear s₀.mem baseF (2 ^ d), baseF + 2 ^ d⟩
  have hwb_exp : (p.left.length + p.right.length + 1) * (d + 2) =
      p.left.length * d + p.right.length * d + 2 * p.left.length +
        2 * p.right.length + d + 2 := by ring
  have hfit_raw : Fits w (8 * (2 ^ d + (p.left.length + p.right.length + 1) * (d + 2) + 32)) := hfit
  have hfit_allocF : Fits w (baseF + 2 ^ d) := hfit_raw.of_le (by omega)
  obtain ⟨hmemA, hmemB⟩ := init_mem_flatBlock [d, p.left.length, p.right.length] p.left p.right d
    (fun a r => (a.getD r false).toNat) (fun b r => (b.getD r false).toNat)
  obtain ⟨hp_safe, hp⟩ := Yates.pow2Prog_spec (w := w) d s₀ (by fits)
  have hp_post := clientResult_width _ _ _ ▸ clientState_width _ _ _ ▸ hp.post
  obtain ⟨hsc_safe, hsc⟩ := ovScatter_spec p.left d baseF s₂ rfl (by omega)
    (fun m hm => clear_of_owns (by wram_omega))
    (fun i hi k hk => by
      have := Nat.succ_mul i d ▸ Nat.mul_le_mul_right d hi
      exact (clear_of_not_owns (by wram_omega)).trans (hmemA i hi k hk))
    hfit_allocF (by fits)
  obtain ⟨_, s₃, -, hs₃_eq, hsc_eq, hsc_mod, hs₃_fr, hs₃_freq⟩ := hsc.exists_eq
  obtain ⟨hyt_safe, hyt⟩ := Yates.natZetaAtProg_spec (w := w) baseF d p.left.length
    (ovFreq p.left d) (sum_ovFreq p.left d).le s₃ (by rw [hs₃_fr]) hfit_allocF
    (hfit_raw.of_le (by omega)) hs₃_freq
  obtain ⟨_, s₄, -, hs₄_eq, hyt_eq, hyt_mod, hs₄_fr, hs₄_freq⟩ := hyt.exists_eq
  let outBase := s₄.frontier
  have houtBase_eq : outBase = baseF + 2 ^ d := hs₄_fr.trans hs₃_fr
  let s₆ : Memory.State :=
    ⟨Function.update s₄.mem outBase p.right.length, outBase + (p.right.length + 1)⟩
  have hfit_allocOut : Fits w (outBase + (p.right.length + 1)) := hfit_raw.of_le (by omega)
  obtain ⟨hq_safe, hq_ft⟩ := ovQuery_spec p baseF outBase s₆ houtBase_eq rfl
    (Function.update_self _ _ _) hbaseF.ge
    (fun j hj k hk => by
      have hk_d : k < d := hk
      have := Nat.succ_mul j d ▸ Nat.mul_le_mul_right d hj
      have hlt : 4 + p.left.length * OV.dim p + j * OV.dim p + k < baseF := by
        change 4 + p.left.length * d + j * d + k < baseF
        omega
      exact ((Function.update_of_ne (by omega) _ _).trans
        ((hyt_mod.2 _ (by region_omega) (by region_omega)).trans
          (hsc_mod.2 _ (by region_omega) (by region_omega)))).trans
        ((clear_of_not_owns (by wram_omega)).trans (hmemB j hj k hk)))
    (fun k => (Function.update_of_ne (by region_omega) _ _).trans
      ((hs₄_freq k).trans (sum_powerset_ovFreq p.left d k)))
    hfit_allocOut (by fits)
  obtain ⟨_, t_end, -, -, hq_eq, -, ht_out0, ht_elem⟩ := hq_ft.exists_eq
  refine ⟨by
    refine ⟨by fits, hp_safe, ?_, ?_, by fits, by fits, ?_⟩
    all_goals
      dsimp -failIfUnchanged only [ovZetaS6, ovZetaS4, ovZetaS3, ovZetaS2, ovZetaS1,
        ovZetaTwoPow, hdr]
      rw [hp_post.1, hp_post.2]
    · exact hsc_safe
    · exact hs₃_eq ▸ hyt_safe
    · rw [hs₃_eq, hs₄_eq]
      exact hq_safe, ?_⟩
  simp only [ovZetaProg, pure_bind]
  refine Memory.FramedTriple.mono
    (c := (2 ^ d + 1) + (d + 3) * p.left.length +
      3 * 2 ^ (d - 1) * d + 2 + (d + 3) * p.right.length)
    (hQ := fun _ _ => id) ?_ (by
      have := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le d 1))
      nlinarith)
  dsimp only [hdr, d] at hsc_eq hyt_eq hq_eq hp ⊢
  framed_walk
  exact ⟨outputList_eq_of_mem_getD (by simpa [sharpOV, outBase] using ht_out0)
      (fun j hj => ht_elem j (by simpa [sharpOV] using hj)),
    by simp only [sharpOV, List.length_map]; fits⟩

end OVYatesImpl

/-- **Native width-blind deterministic `Basis.standard` Word-RAM `#OV` solver** via frequency
scatter, reusable binary Yates fast zeta passes (`Algorithms/WordRAM/Yates`), and complement lookup
(`O(|A|(d + 1) + (d + 1) 2^d + |B|(d + 1))` instructions, subquadratic for
`d ≤ (2 - ε) log_2 N`). -/
theorem exists_sharpOV_zeta_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ p => encodeOVFlat p)
        (fun p _ =>
          C * (p.left.length * (OV.dim p + 1) + (OV.dim p + 1) * 2 ^ OV.dim p +
            p.right.length * (OV.dim p + 1) + 1))
        OVFitsWidth
        sharpOV := by
  obtain ⟨r, C₀, prog, hnw, hrf, hcomp⟩ := Internal.exists_standard_list_program_of_realizes
    ovZetaProg_realizes (fun p : OVInstance => ⟨OV.dim p, p.left.length, p.right.length⟩)
    encodeOVFlat OVFitsWidth
    (fun p => 5 * (p.left.length * (OV.dim p + 1) + (OV.dim p + 1) * 2 ^ OV.dim p +
      p.right.length * (OV.dim p + 1) + 1))
    sharpOV (fun _ j => by fin_cases j <;> rfl) (fun _ => by simp)
    (fun p {w} hfit => hfit.of_le (by
      rw [length_encodeOVFlat, Nat.add_mul]; unfold ovZetaWordBound
      nlinarith [Nat.one_le_two_pow (n := OV.dim p)]))
    (fun _ => by omega)
    (fun p => by dsimp only; nlinarith [Nat.one_le_two_pow (n := OV.dim p)])
    (fun p {w} {_} hfit hS => hS ▸ ovZetaProg_spec p hfit)
  exact ⟨r, 5 * C₀, prog, hnw, hrf,
    hcomp.mono (fun _ _ => by rw [mul_left_comm, ← mul_assoc]) (fun _ _ h => h)⟩

/-- **Quantitative subquadratic `#OV` bound (`c < 2`):** whenever
`(OV.dim p : ℝ) ≤ c * Real.logb 2 ((p.left.length + p.right.length + 2 : ℕ) : ℝ)`, the Yates `#OV`
work factor is at most `3 * (OV.dim p + 1) * ⌈N ^ max 1 c⌉₊` where `N = |A| + |B| + 2` (and
`max 1 c < 2` whenever `c < 2`). -/
theorem sharpOV_zeta_time_le_rpow (p : OVInstance) {c : ℝ}
    (hd : (OV.dim p : ℝ) ≤ c * Real.logb 2 ((p.left.length + p.right.length + 2 : ℕ) : ℝ)) :
    p.left.length * (OV.dim p + 1) + (OV.dim p + 1) * 2 ^ OV.dim p +
        p.right.length * (OV.dim p + 1) + 1 ≤
      3 * (OV.dim p + 1) * ⌈((p.left.length + p.right.length + 2 : ℕ) : ℝ) ^ max (1 : ℝ) c⌉₊ := by
  set d := OV.dim p; set N := p.left.length + p.right.length + 2
  set M : ℕ := ⌈(N : ℝ) ^ max (1 : ℝ) c⌉₊
  have hN_le_M : N ≤ M := Internal.nat_le_ceil_rpow_of_one_le (by omega) (le_max_left _ _)
  have h2d_le_M : 2 ^ d ≤ M := Nat.cast_le.mp <|
    ((Internal.two_pow_le_rpow_of_le_logb (by omega) hd).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
        (le_max_right _ _))).trans
      (Nat.le_ceil _)
  dsimp only [N] at hN_le_M
  nlinarith [Nat.mul_le_mul_left (d + 1) h2d_le_M, Nat.mul_le_mul_right (d + 1) hN_le_M]

end Cslib.Algorithms.WordRAM.OrthogonalVectors
