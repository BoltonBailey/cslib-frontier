/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.Instance

import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic update-prefix chronogram lower bounds

Extends `CslibFrontier/DataStructure/PrefixSums/CellProbe/LowerBound.lean` with **update-prefix
variants** of the chronogram lower bound (crediting the chronogram method of [FredmanSaks1989] and
the partial-sums exposition of [PatrascuDemaine2006], §3.1) for deterministic step-indexed schemes
`D : Cslib.CellProbe.IndexedScheme Op Result S w`. Unlike [FredmanSaks1989] (STOC 1989, Section 4,
Theorem 3' and Eq. (2), which lower-bounds work over alternating updates and queries, counts writes
across that mixed history, and gives `log (b w log n)` in the denominator) and
[PatrascuDemaine2006] (Section 3.1, in the regime where word width is at least `log n`), these
theorems use bit-reversed update-only prefixes (`fsUpdates` / `fsPrefix`), count update probes, and
give a separate single-query conclusion.

The hypotheses allow reads and writes during queries and bound **actual query probes** (summed in
`card_fs_mul_le_sum_probes` with no query-budget premise, and bounded pointwise in
`le_mul_of_amortized`, `log_le_of_amortized`, and `log_le_of_amortized_word`), so an amortized query
charge alone does not give the required probe bound.

## Main results

* `Cslib.DataStructure.PrefixSums.CellProbe.card_fs_mul_le_sum_probes`: sum-form deterministic
  update-prefix chronogram lower bound on `(X, t, q)` (no query-budget premise).
* `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_of_amortized`: probe-depth deterministic
  update-prefix chronogram lower bound assuming a pointwise actual single-query probe bound.
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_amortized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_amortized_word`: logarithmic deterministic
  update-prefix chronogram lower bounds on `Op n`.

## References

* [M. L. Fredman and M. E. Saks, *The cell probe complexity of dynamic data
  structures*][FredmanSaks1989]
* [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe
  Model*][PatrascuDemaine2006]
-/

public section

namespace Cslib.DataStructure.PrefixSums.CellProbe

open Finset Cslib.CellProbe Cslib.Radix

/-! ### Base-`β` digit decomposition and segment geometry -/

private abbrev baseDigit (β L t k : ℕ) : ℕ := Cslib.Radix.digit β t (L - 1 - k)
private def segStartIdx (β L t k : ℕ) : ℕ := (t / β ^ (L - k)) * β ^ (L - k)
private def segLen (β L t k : ℕ) : ℕ := baseDigit β L t k * β ^ (L - 1 - k)
private abbrev inSeg (β L t k s : ℕ) : Prop :=
  segStartIdx β L t k ≤ s ∧ s < segStartIdx β L t (k + 1)
private def spreadDigit (β c u : ℕ) : ℕ := (u / c) * β + u % c
private def segRevPos (β L t k idx : ℕ) : ℕ :=
  spreadDigit β (baseDigit β L t k) idx * β ^ k + rev β k (t / β ^ (L - k))

private theorem pos_of_lt_mul_right {a b m : ℕ} (h : m < a * b) : 0 < a :=
  Nat.pos_of_ne_zero fun h0 => by simp [h0] at h

@[local simp]
private theorem segStartIdx_eq_self {β L t : ℕ} : segStartIdx β L t L = t := by
  simp [segStartIdx]

private theorem segStartIdx_succ {β L t k : ℕ} (hk : k < L) :
    segStartIdx β L t (k + 1) = segStartIdx β L t k + segLen β L t k := by
  unfold segStartIdx segLen
  rw [baseDigit, Cslib.Radix.digit_eq_div_pow_mod, show L - (k + 1) = L - 1 - k by omega,
    show L - k = (L - 1 - k) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
  have hdm := Nat.div_add_mod (t / β ^ (L - 1 - k)) β
  conv_lhs => rw [← hdm]
  ring

private theorem segStartIdx_mono {β L t k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ L) :
    segStartIdx β L t k₁ ≤ segStartIdx β L t k₂ := by
  induction hk₁ with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact (ih (by omega)).trans ((Nat.le_add_right _ _).trans_eq (segStartIdx_succ (by omega)).symm)

private theorem segStartIdx_le {β L t k : ℕ} (hk : k ≤ L) : segStartIdx β L t k ≤ t := by
  simpa using segStartIdx_mono hk le_rfl

private theorem segStartIdx_add_lt {β L t : ℕ} (k : Fin L) {m : ℕ} (hm : m < segLen β L t k.val) :
    segStartIdx β L t k.val + m < segStartIdx β L t (k.val + 1) :=
  (Nat.add_lt_add_left hm _).trans_eq (segStartIdx_succ k.isLt).symm

private theorem pow_eq_mul_mul {β L : ℕ} (k : Fin L) :
    β ^ L = β ^ (L - 1 - k.val) * β * β ^ k.val := by
  rw [← pow_succ, ← pow_add, show L - 1 - k.val + 1 + k.val = L by omega]

/-! ### Epoch segmentation and child-block probe accounting -/

section Encoding

variable {β L n S w : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (D : IndexedScheme (Op n) Result S w)

private def fsSeg (X : FSInput β L) (t : Fin (β ^ L)) (k : ℕ) : List (Op n) :=
  if k < L then
    ((fsUpdates hβ hn X).drop (segStartIdx β L t.val k)).take (segLen β L t.val k)
  else []

private theorem flatMap_fsSeg_take_eq (X : FSInput β L) (t : Fin (β ^ L)) {k' : ℕ} (hk' : k' ≤ L) :
    (List.range k').flatMap (fsSeg hβ hn X t) =
      (fsUpdates hβ hn X).take (segStartIdx β L t.val k') := by
  induction k' with
  | zero => simp [segStartIdx, Nat.div_eq_of_lt t.isLt]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
    unfold fsSeg
    rw [ite_eq_left (show k < L by omega), ← List.take_add, ← segStartIdx_succ (by omega)]

private theorem flatMap_fsSeg_eq_fsPrefix (X : FSInput β L) (t : Fin (β ^ L)) :
    (List.range L).flatMap (fsSeg hβ hn X t) = fsPrefix hβ hn X t := by
  simpa [fsPrefix] using flatMap_fsSeg_take_eq hβ hn X t le_rfl

private def childProbes (ops : List (Op n)) (b len : ℕ) : ℕ :=
  D.probesInterval (b * len) (D.runInterval 0 D.init (ops.take (b * len))).2
    ((ops.drop (b * len)).take len)

private theorem sum_childProbes_eq_seqProbes (ops : List (Op n)) {m len : ℕ}
    (hlen : ops.length = m * len) :
    ∑ b ∈ range m, childProbes D ops b len = D.seqProbes ops := by
  have hgen : ∀ r ≤ m, ∑ b ∈ range r, childProbes D ops b len =
      D.probesInterval 0 D.init (ops.take (r * len)) := fun r => by
    induction r with
    | zero => exact fun _ => by simp
    | succ r ih =>
      intro hr
      rw [sum_range_succ, ih (by omega), Nat.succ_mul]
      conv_rhs => rw [List.take_add]
      rw [D.probesInterval_append, zero_add, List.length_take, hlen,
        Nat.min_eq_left (Nat.mul_le_mul_right len (by omega))]
      rfl
  rw [hgen m le_rfl, ← hlen, List.take_length]
  rfl

private theorem sum_div_childProbes_eq {a : ℕ} (ha : 0 < a) (m : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ range (m * a), f (t / a) = a * ∑ b ∈ range m, f b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_congr rfl fun i hi => by
      rw [add_comm, Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt (mem_range.mp hi), zero_add],
      sum_const, card_range, smul_eq_mul]

private theorem probesInterval_flatMap_range (seg : ℕ → List (Op n)) (t₀ : ℕ) (m₀ : Mem S w)
    (M : ℕ) :
    D.probesInterval t₀ m₀ ((List.range M).flatMap seg) =
      ∑ j ∈ range M,
        D.probesInterval (IndexedScheme.segStart seg t₀ j) (D.segMem seg t₀ m₀ j) (seg j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hrun := D.runInterval_flatMap_range seg t₀ m₀ M
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, D.probesInterval_append,
      hrun.1, hrun.2, ih, sum_range_succ]

private theorem card_laterCells_fsSeg_le (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L) :
    #(D.laterCells (fsSeg hβ hn X t) 0 D.init L k.val) ≤
      childProbes D (fsUpdates hβ hn X) (t.val / β ^ (L - 1 - k.val)) (β ^ (L - 1 - k.val)) := by
  set h := L - 1 - k.val
  set s₀ := segStartIdx β L t.val (k.val + 1)
  have hs₀ : s₀ = (t.val / β ^ h) * β ^ h := by
    simp [s₀, segStartIdx, show L - (k.val + 1) = h by omega]
  have hs₀_le : s₀ ≤ t.val := segStartIdx_le k.isLt
  let seg := fsSeg hβ hn X t
  let p : ℕ → ℕ := fun j =>
    D.probesInterval (IndexedScheme.segStart seg 0 j) (D.segMem seg 0 D.init j) (seg j)
  have h1 : ∑ j ∈ range (k.val + 1), p j + ∑ j ∈ Ioo k.val L, p j =
      D.probesInterval 0 D.init ((fsUpdates hβ hn X).take t.val) := by
    rw [← Ico_add_one_left_eq_Ioo, sum_range_add_sum_Ico p (show k.val + 1 ≤ L by omega),
      ← probesInterval_flatMap_range, flatMap_fsSeg_eq_fsPrefix]
    rfl
  rw [← probesInterval_flatMap_range, flatMap_fsSeg_take_eq hβ hn X t k.isLt] at h1
  conv_rhs at h1 => rw [← Nat.add_sub_cancel' hs₀_le, List.take_add]
  rw [D.probesInterval_append, zero_add, List.length_take, length_fsUpdates,
    Nat.min_eq_left (hs₀_le.trans t.isLt.le)] at h1
  have hlt : t.val - s₀ ≤ β ^ h := by
    rw [hs₀]
    stride_omega [pow_pos hβ h]
  refine (card_biUnion_le.trans (sum_le_sum fun _ _ =>
    D.card_probedCellsInterval_le_probesInterval _ _ _)).trans
    ((Nat.add_left_cancel h1).trans_le ?_)
  unfold childProbes
  rw [← hs₀]
  conv_rhs => rw [← List.take_append_drop (t.val - s₀) (((fsUpdates hβ hn X).drop s₀).take (β ^ h))]
  rw [List.take_take, Nat.min_eq_left hlt, D.probesInterval_append]
  exact Nat.le_add_right _ _

end Encoding

/-! ### Unified epoch reindexing bijection (`segPos` / `segPosInv`) -/

section SegEdit

variable {β L : ℕ} (hβ : 0 < β)

private def segIdx (β h c m : ℕ) : ℕ := rev β h (m % β ^ h) * c + m / β ^ h
private def segOffset (β h c idx : ℕ) : ℕ := (idx % c) * β ^ h + rev β h (idx / c)

private theorem segIdx_lt {β h c m : ℕ} (hβ : 0 < β) (hm : m < c * β ^ h) :
    segIdx β h c m < c * β ^ h := by
  unfold segIdx
  have hdiv : m / β ^ h < c := by stride_omega [pow_pos hβ h]
  stride_omega [pow_pos hβ h, rev_lt hβ h (m % β ^ h)]

private theorem segOffset_lt {β h c idx : ℕ} (hβ : 0 < β) (hc : 0 < c) :
    segOffset β h c idx < c * β ^ h := by
  unfold segOffset
  stride_omega [pow_pos hβ h, rev_lt hβ h (idx / c)]

private theorem segOffset_segIdx {β h c m : ℕ} (hβ : 0 < β) (hm : m < c * β ^ h) :
    segOffset β h c (segIdx β h c m) = m := by
  unfold segOffset segIdx
  have hdiv : m / β ^ h < c := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  rw [mul_comm (rev β h (m % β ^ h)) c, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv,
    Nat.mul_add_div (pos_of_lt_mul_right hm), Nat.div_eq_of_lt hdiv, add_zero,
    rev_involutive hβ (Nat.mod_lt m (pow_pos hβ h)), Nat.div_add_mod' m (β ^ h)]

private theorem segIdx_segOffset {β h c idx : ℕ} (hβ : 0 < β) (hidx : idx < c * β ^ h) :
    segIdx β h c (segOffset β h c idx) = idx := by
  unfold segIdx segOffset
  have hrev : rev β h (idx / c) < β ^ h := rev_lt hβ h _
  rw [mul_comm (idx % c) (β ^ h), Nat.mul_add_mod, Nat.mod_eq_of_lt hrev,
    Nat.mul_add_div (pow_pos hβ h), Nat.div_eq_of_lt hrev, add_zero,
    rev_involutive hβ (Nat.div_lt_of_lt_mul hidx), Nat.div_add_mod']

private def segPos (t : Fin (β ^ L)) (k : Fin L)
    (idx : Fin (segLen β L t.val k.val)) : Fin (β ^ L) :=
  ⟨segStartIdx β L t.val k.val +
      segOffset β (L - 1 - k.val) (baseDigit β L t.val k.val) idx.val,
    (segStartIdx_add_lt k (segOffset_lt hβ (pos_of_lt_mul_right idx.isLt))).trans_le
      ((segStartIdx_le k.isLt).trans_lt t.isLt).le⟩

private def segPosInv (t : Fin (β ^ L)) (k : Fin L) (s : Fin (β ^ L))
    (hs : inSeg β L t.val k.val s.val) : Fin (segLen β L t.val k.val) :=
  ⟨segIdx β (L - 1 - k.val) (baseDigit β L t.val k.val) (s.val - segStartIdx β L t.val k.val),
    segIdx_lt hβ (by
      have := segStartIdx_succ k.isLt (β := β) (t := t.val)
      unfold segLen at this
      rcases hs with ⟨_, _⟩
      omega)⟩

private theorem inSeg_segPos (t : Fin (β ^ L)) (k : Fin L)
    (idx : Fin (segLen β L t.val k.val)) :
    inSeg β L t.val k.val (segPos hβ t k idx).val :=
  ⟨Nat.le_add_right _ _, segStartIdx_add_lt k (segOffset_lt hβ (pos_of_lt_mul_right idx.isLt))⟩

private theorem segPos_segPosInv (t : Fin (β ^ L)) (k : Fin L) (s : Fin (β ^ L))
    (hs : inSeg β L t.val k.val s.val) :
    segPos hβ t k (segPosInv hβ t k s hs) = s := by
  have hsuc := segStartIdx_succ k.isLt (β := β) (t := t.val)
  unfold segLen at hsuc
  rcases hs with ⟨hs1, hs2⟩
  apply Fin.ext
  dsimp only [segPos, segPosInv]
  rw [segOffset_segIdx hβ (by omega)]
  omega

private theorem segPosInv_segPos (t : Fin (β ^ L)) (k : Fin L)
    (idx : Fin (segLen β L t.val k.val)) :
    segPosInv hβ t k (segPos hβ t k idx) (inSeg_segPos hβ t k idx) = idx := by
  apply Fin.ext
  dsimp only [segPos, segPosInv]
  rw [Nat.add_sub_cancel_left, segIdx_segOffset hβ idx.isLt]

private def replaceSeg (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L)
    (y : Fin (segLen β L t.val k.val) → ZMod 2) : FSInput β L :=
  fun s => if hs : inSeg β L t.val k.val s.val then y (segPosInv hβ t k s hs) else X s

private def extractSeg (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L) :
    Fin (segLen β L t.val k.val) → ZMod 2 :=
  fun idx => X (segPos hβ t k idx)

private theorem sum_replaceSeg (g : FSInput β L → ℕ) (t : Fin (β ^ L)) (k : Fin L) :
    ∑ X : FSInput β L, ∑ y : Fin (segLen β L t.val k.val) → ZMod 2, g (replaceSeg hβ X t k y) =
      2 ^ segLen β L t.val k.val * ∑ X : FSInput β L, g X := by
  set K := segLen β L t.val k.val
  let swapFun : FSInput β L × (Fin K → ZMod 2) → FSInput β L × (Fin K → ZMod 2) :=
    fun p => (replaceSeg hβ p.1 t k p.2, extractSeg hβ p.1 t k)
  have hinv : Function.Involutive swapFun := fun ⟨_, _⟩ => by
    ext s
    · dsimp only [swapFun, replaceSeg, extractSeg]
      split_ifs <;> simp [segPos_segPosInv]
    · simp only [swapFun, replaceSeg, extractSeg, dite_eq_left (inSeg_segPos hβ t k s),
        segPosInv_segPos]
  calc ∑ X : FSInput β L, ∑ y : Fin K → ZMod 2, g (replaceSeg hβ X t k y)
      = ∑ p : FSInput β L × (Fin K → ZMod 2), g (replaceSeg hβ p.1 t k p.2) :=
        (Fintype.sum_prod_type' _).symm
    _ = ∑ p : FSInput β L × (Fin K → ZMod 2), g p.1 :=
        Fintype.sum_equiv ⟨swapFun, swapFun, hinv, hinv⟩ _ _ fun _ => rfl
    _ = 2 ^ K * ∑ X : FSInput β L, g X := by
        rw [Fintype.sum_prod_type]
        simp [ZMod.card, mul_sum]

private theorem rev_segPos (t : Fin (β ^ L)) (k : Fin L) (idx : Fin (segLen β L t.val k.val)) :
    rev β L (segPos hβ t k idx).val = segRevPos β L t.val k.val idx.val := by
  let h := L - 1 - k.val
  let c := baseDigit β L t.val k.val
  have hc0 : 0 < c := pos_of_lt_mul_right idx.isLt
  have hoff : segOffset β h c idx.val < β ^ (h + 1) :=
    (segOffset_lt hβ hc0).trans_le
      ((Nat.mul_le_mul_right _ (digit_lt hβ _ _).le).trans_eq (pow_succ' β h).symm)
  dsimp only [segPos, segRevPos, spreadDigit]
  rw [segStartIdx, show L - k.val = h + 1 by omega]
  have hrev :=
    rev_add_mul_pow hβ k.val (h + 1) (t.val / β ^ (h + 1)) (segOffset β h c idx.val) hoff
  rw [show h + 1 + k.val = L by omega] at hrev
  rw [hrev]
  congr 1
  unfold segOffset
  rw [rev_add_mul_pow hβ 1 h _ _ (rev_lt hβ h _),
    rev_involutive hβ (Nat.div_lt_of_lt_mul idx.isLt), pow_one]
  simp only [rev_succ, rev_zero, pow_zero, mul_one, add_zero,
    Nat.mod_eq_of_lt ((Nat.mod_lt idx.val hc0).trans (digit_lt hβ _ _))]
  rfl

private theorem fsAnswer_replaceSeg (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L)
    (y : Fin (segLen β L t.val k.val) → ZMod 2) (q : Fin (β ^ L)) :
    fsAnswer t (replaceSeg hβ X t k y) q =
      (∑ idx : Fin (segLen β L t.val k.val),
        if segRevPos β L t.val k.val idx.val ≤ q.val then y idx else 0) +
      (∑ s : Fin (β ^ L),
        if ¬ inSeg β L t.val k.val s.val ∧ s.val < t.val ∧ rev β L s.val ≤ q.val then
          X s
        else 0) := by
  let P : Fin (β ^ L) → Prop := fun s => inSeg β L t.val k.val s.val
  rw [fsAnswer, ← sum_filter_add_sum_filter_not (univ : Finset (Fin (β ^ L))) P]
  congr 1
  · refine sum_bij (fun s hs => segPosInv hβ t k s (mem_filter.mp hs).2) (fun _ _ => mem_univ _)
      (fun s₁ hs₁ s₂ hs₂ heq => by
        rw [← segPos_segPosInv hβ t k s₁ (mem_filter.mp hs₁).2,
          ← segPos_segPosInv hβ t k s₂ (mem_filter.mp hs₂).2, heq])
      (fun idx _ => ⟨segPos hβ t k idx,
        mem_filter.mpr ⟨mem_univ _, inSeg_segPos hβ t k idx⟩, segPosInv_segPos hβ t k idx⟩)
      (fun s hs => by
        have hPs : inSeg β L t.val k.val s.val := (mem_filter.mp hs).2
        have hrev : rev β L s.val =
            segRevPos β L t.val k.val (segPosInv hβ t k s hPs).val := by
          conv_lhs => rw [← segPos_segPosInv hβ t k s hPs]
          exact rev_segPos hβ t k _
        simp only [lt_of_lt_of_le hPs.2 (segStartIdx_le k.isLt), true_and, replaceSeg,
          dite_eq_left hPs, hrev])
  · rw [sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases hPs : inSeg β L t.val k.val s.val <;> simp [P, hPs, replaceSeg]

end SegEdit

/-! ### Query-replay encoding and Hamming distance bound -/

section QueryMap

private theorem mul_add_lt_mul_add {u a u' a' b : ℕ} (ha : a < b) (hu : u < u') :
    u * b + a < u' * b + a' := by
  have : (u + 1) * b ≤ u' * b := Nat.mul_le_mul_right b hu
  rw [add_mul, one_mul] at this
  omega

private theorem mul_add_le_mul_add_iff {a b M v d : ℕ} (hv : v < M) (hd : d < M) :
    a * M + v ≤ b * M + d ↔ if v ≤ d then a ≤ b else a < b := by
  split_ifs with hvd
  · exact ⟨fun hle => not_lt.mp fun hgt => not_le_of_gt (mul_add_lt_mul_add hd hgt) hle,
      fun hle => Nat.add_le_add (Nat.mul_le_mul_right M hle) hvd⟩
  · exact ⟨fun hle => not_le.mp fun hge => by
        have := Nat.mul_le_mul_right M hge
        omega,
      fun hlt => (mul_add_lt_mul_add hv hlt).le⟩

private theorem spreadDigit_strictMono {c β : ℕ} (hc0 : 0 < c) (hcβ : c ≤ β) :
    StrictMono (spreadDigit β c) := fun u u' hu => by
  unfold spreadDigit
  rcases lt_trichotomy (u / c) (u' / c) with hlt | heq | hgt
  · exact mul_add_lt_mul_add ((Nat.mod_lt u hc0).trans_le hcβ) hlt
  · have h1 := Nat.div_add_mod' u c
    have h2 := Nat.div_add_mod' u' c
    rw [heq] at h1 ⊢
    omega
  · exact absurd (mul_add_lt_mul_add (Nat.mod_lt u' hc0) hgt) (by
      rw [Nat.div_add_mod', Nat.div_add_mod']
      omega)

private def initVec {K : ℕ} (z : Fin K → ZMod 2) : Fin (K - 1) → ZMod 2 :=
  fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le K 1)⟩

private def fsDset (M v' : ℕ) : Finset (Fin M) :=
  if v' ≤ M / 2 then univ.filter (fun d : Fin M => v' ≤ d.val)
  else univ.filter (fun d : Fin M => d.val < v')

private theorem card_fsDset_ge {M v' : ℕ} (hv' : v' < M) : (M + 1) / 2 ≤ #(fsDset M v') := by
  have hlt : #(univ.filter fun d : Fin M => d.val < v') = v' := by
    rw [show (univ.filter fun d : Fin M => d.val < v') = Iio ⟨v', hv'⟩ by
      ext d
      simp [Fin.lt_def], Fin.card_Iio]
  unfold fsDset
  split_ifs with hv
  · have hcomp := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
      (fun d : Fin M => v' ≤ d.val)
    simp only [not_le, hlt, card_univ, Fintype.card_fin] at hcomp
    omega
  · rw [hlt]
    omega

private abbrev fsShift (β L t k : ℕ) : ℕ :=
  if rev β k (t / β ^ (L - k)) ≤ β ^ k / 2 then 0 else 1

private theorem fsQMap_lt {β L : ℕ} (hβ : 0 < β) (t : Fin (β ^ L)) (k : Fin L)
    (hc : 2 ≤ baseDigit β L t.val k.val)
    (p : Fin (segLen β L t.val k.val - 1) × Fin (β ^ k.val)) :
    spreadDigit β (baseDigit β L t.val k.val) (p.1.val + fsShift β L t.val k.val) * β ^ k.val +
      p.2.val < β ^ L := by
  let h := L - 1 - k.val
  let c := baseDigit β L t.val k.val
  let idx' := p.1.val + fsShift β L t.val k.val
  have hK1 : 1 ≤ c * β ^ h := Nat.mul_pos (by omega) (pow_pos hβ h)
  have hidx' : idx' < c * β ^ h := by
    have hp1 : p.1.val < c * β ^ h - 1 := p.1.isLt
    dsimp only [idx', fsShift]
    split_ifs <;> omega
  have htop : spreadDigit β c idx' < β ^ h * β := by
    have hdiv : idx' / c < β ^ h := Nat.div_lt_of_lt_mul (mul_comm c (β ^ h) ▸ hidx')
    have hmod : idx' % c < β := (Nat.mod_lt _ (by omega)).trans_le (digit_lt hβ _ _).le
    simpa [spreadDigit] using mul_add_lt_mul_add (a' := 0) hmod hdiv
  exact lt_of_lt_of_eq (by simpa only [add_zero] using mul_add_lt_mul_add (a' := 0) p.2.isLt htop)
    (pow_eq_mul_mul k).symm

private def fsQMap {β L : ℕ} (hβ : 0 < β) (t : Fin (β ^ L)) (k : Fin L)
    (hc : 2 ≤ baseDigit β L t.val k.val)
    (p : Fin (segLen β L t.val k.val - 1) × Fin (β ^ k.val)) : Fin (β ^ L) :=
  ⟨spreadDigit β (baseDigit β L t.val k.val) (p.1.val + fsShift β L t.val k.val) * β ^ k.val +
    p.2.val, fsQMap_lt hβ t k hc p⟩

private theorem fsQMap_injective {β L : ℕ} (hβ : 0 < β) (t : Fin (β ^ L)) (k : Fin L)
    (hc : 2 ≤ baseDigit β L t.val k.val) :
    Function.Injective (fsQMap hβ t k hc) := by
  rintro ⟨i₁, d₁⟩ ⟨i₂, d₂⟩ hq
  have hval := congrArg Fin.val hq
  dsimp only [fsQMap] at hval
  have hd : d₁ = d₂ := Fin.ext (by stride_omega)
  have htop := Nat.mul_right_cancel (pow_pos hβ k.val)
    (Nat.add_right_cancel (congrArg Fin.val hd ▸ hval))
  have hidx := (spreadDigit_strictMono (Nat.zero_lt_two.trans_le hc)
    (digit_lt hβ t.val (L - 1 - k.val)).le).injective htop
  exact Prod.ext (Fin.ext (Nat.add_right_cancel hidx)) hd

private theorem sum_le_fsQMap_eq_initVec {β L : ℕ} (hβ : 0 < β) (t : Fin (β ^ L)) (k : Fin L)
    (hc : 2 ≤ baseDigit β L t.val k.val)
    (z : Fin (segLen β L t.val k.val) → ZMod 2)
    (i : Fin (segLen β L t.val k.val - 1)) (d : Fin (β ^ k.val))
    (hd : d ∈ fsDset (β ^ k.val) (rev β k.val (t.val / β ^ (L - k.val)))) :
    (∑ idx : Fin (segLen β L t.val k.val),
      if segRevPos β L t.val k.val idx.val ≤ (fsQMap hβ t k hc (i, d)).val then z idx else 0) =
      initVec (prefixParity z) i := by
  let c := baseDigit β L t.val k.val
  let M := β ^ k.val
  let v' := rev β k.val (t.val / β ^ (L - k.val))
  have hmono := spreadDigit_strictMono (c := c) (β := β) (by omega) (digit_lt hβ _ _).le
  rw [initVec, prefixParity, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext idx
  simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
  change spreadDigit β c idx.val * M + v' ≤
    spreadDigit β c (i.val + fsShift β L t.val k.val) * M + d.val ↔ idx.val ≤ i.val
  rw [mul_add_le_mul_add_iff (rev_lt hβ k.val _) d.isLt]
  unfold fsShift
  by_cases hv : v' ≤ M / 2
  · have hdv : v' ≤ d.val := by
      simpa only [fsDset, M, v', hv, ↓reduceIte, mem_filter, mem_univ, true_and] using hd
    rw [ite_eq_left hdv, ite_eq_left hv, Nat.add_zero, hmono.le_iff_le]
  · have hdv : d.val < v' := by
      simpa only [fsDset, M, v', hv, ↓reduceIte, mem_filter, mem_univ, true_and] using hd
    rw [ite_eq_right (not_le_of_gt hdv), ite_eq_right hv, hmono.lt_iff_lt]
    omega

private theorem card_fiber_init_prefixParity_le {K r : ℕ} (hK : 1 ≤ K) (z₀ : Fin K → ZMod 2) :
    #{y : Fin K → ZMod 2 |
      hammingDist (initVec (prefixParity y)) (initVec (prefixParity z₀)) ≤ r} ≤
      2 * ∑ i ∈ range (r + 1), K.choose i := by
  let φ : (Fin K → ZMod 2) → (Fin (K - 1) → ZMod 2) × ZMod 2 :=
    fun y => (initVec (prefixParity y), (prefixParity y) ⟨K - 1, by omega⟩)
  have hφ_inj : Function.Injective φ := fun y₁ y₂ heq => prefixParity_injective <| by
    funext i
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt i.isLt) with hi | hi
    · simpa [φ, initVec] using congrArg (fun p => p.1 ⟨i.val, hi⟩) heq
    · rw [show i = ⟨K - 1, by omega⟩ from Fin.ext hi]
      exact congrArg Prod.snd heq
  have hball : #{w : Fin (K - 1) → ZMod 2 | hammingDist w (initVec (prefixParity z₀)) ≤ r} =
      ∑ i ∈ range (r + 1), (K - 1).choose i := by
    simp_rw [hammingDist_comm _ (initVec (prefixParity z₀))]
    rw [Code.card_filter_hammingDist_le_eq_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Code.card_filter_hammingDist_eq_choose_mul_pow (q := 2) (fun _ => ZMod.card 2)]
    simp
  calc #{y : Fin K → ZMod 2 |
        hammingDist (initVec (prefixParity y)) (initVec (prefixParity z₀)) ≤ r}
      ≤ #(({w : Fin (K - 1) → ZMod 2 |
          hammingDist w (initVec (prefixParity z₀)) ≤ r} : Finset _) ×ˢ
          (univ : Finset (ZMod 2))) :=
        card_le_card_of_injOn φ (fun _ hy => by
          simpa only [mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true, φ] using hy)
          hφ_inj.injOn
    _ = 2 * ∑ i ∈ range (r + 1), (K - 1).choose i := by
        rw [card_product, card_univ, ZMod.card, hball, mul_comm]
    _ ≤ 2 * ∑ i ∈ range (r + 1), K.choose i :=
        Nat.mul_le_mul_left 2 (sum_le_sum fun i _ => Nat.choose_le_choose i (Nat.sub_le K 1))

private theorem pow_le_two_mul_card_goodDigit {β L : ℕ} (hβ2 : 2 ∣ β) (k : Fin L) :
    β ^ L ≤ 2 * #{t : Fin (β ^ L) | β / 2 ≤ baseDigit β L t.val k.val} := by
  let idx : Fin L := ⟨L - 1 - k.val, by omega⟩
  let g : Fin (β ^ L) → Fin (β ^ L) := fun t =>
    finFunctionFinEquiv (Function.update (finFunctionFinEquiv.symm t) idx
      (finFunctionFinEquiv.symm t idx).rev)
  have hg_inv : Function.Involutive g := fun t => by
    simp only [g, Equiv.symm_apply_apply, Function.update_self, Function.update_idem, Fin.rev_rev,
      Function.update_eq_self, Equiv.apply_symm_apply]
  have hle : #{t : Fin (β ^ L) | ¬ β / 2 ≤ baseDigit β L t.val k.val} ≤
      #{t : Fin (β ^ L) | β / 2 ≤ baseDigit β L t.val k.val} :=
    card_le_card_of_injOn g (fun t ht => by
      have hd2 := Cslib.Radix.digit_finFunctionFinEquiv (finFunctionFinEquiv.symm t) idx
      rw [Equiv.apply_symm_apply] at hd2
      have hnot := (mem_filter.mp ht).2
      have hm2 : 2 * (β / 2) = β := Nat.mul_div_cancel' hβ2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change β / 2 ≤ Cslib.Radix.digit β (g t).val idx.val
      rw [Cslib.Radix.digit_finFunctionFinEquiv, Function.update_self, Fin.val_rev, ← hd2]
      change β / 2 ≤ β - (baseDigit β L t.val k.val + 1)
      omega) hg_inv.injective.injOn
  have hcomp := card_filter_add_card_filter_not (s := (univ : Finset (Fin (β ^ L))))
    (fun t : Fin (β ^ L) => β / 2 ≤ baseDigit β L t.val k.val)
  rw [card_univ, Fintype.card_fin] at hcomp
  omega

end QueryMap

/-! ### Amortized chronogram lower bound on `Op n` -/

section AmortizedLowerBound

variable {β L n S w : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (D : IndexedScheme (Op n) Result S w)

private def fsMem (X : FSInput β L) (t : Fin (β ^ L)) (j : ℕ) : Mem S w :=
  D.segMem (fsSeg hβ hn X t) 0 D.init j

private def fsQuery (t q : Fin (β ^ L)) : ProbeTree S w (ZMod 2) :=
  D.step t.val (.query (fsQueryIdx hn q))

private def fsOverlay (X : FSInput β L) (t : Fin (β ^ L)) (j : ℕ) : Mem S w :=
  D.overlayMem (fsSeg hβ hn X t) 0 D.init L j

private abbrev fsLater (X : FSInput β L) (t : Fin (β ^ L)) (j : ℕ) : Finset (Fin S) :=
  D.laterCells (fsSeg hβ hn X t) 0 D.init L j

private def fsBadSet (X : FSInput β L) (t : Fin (β ^ L)) (j : ℕ) : Finset (Fin (β ^ L)) :=
  {q | ((fsQuery hn D t q).probedCells (fsMem hβ hn D X t L) ∩
    D.lastCells (fsSeg hβ hn X t) 0 D.init L j).Nonempty}

private theorem runSeq_fsPrefix (X : FSInput β L) (t : Fin (β ^ L)) :
    (D.runSeq (fsPrefix hβ hn X t)).2 = fsMem hβ hn D X t L := by
  unfold IndexedScheme.runSeq fsMem
  rw [← flatMap_fsSeg_eq_fsPrefix hβ hn X t]
  exact (D.runInterval_flatMap_range (fsSeg hβ hn X t) 0 D.init L).1

private theorem run_fsOverlay (X : FSInput β L) (t : Fin (β ^ L))
    (hD : ∀ q, FSAnswersOn hβ hn D t X q) {j : ℕ} (hj : j < L) {q : Fin (β ^ L)}
    (hq : q ∉ fsBadSet hβ hn D X t j) :
    ((fsQuery hn D t q).run (fsOverlay hβ hn D X t j)).1 = fsAnswer t X q := by
  have hq' := hD q
  rw [FSAnswersOn, runSeq_fsPrefix] at hq'
  rw [← hq']
  refine (D.run_overlayMem_eq _ 0 D.init hj _ ?_).1
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  exact fun hne => hq (mem_filter.mpr ⟨mem_univ _, hne⟩)

private theorem fsSeg_replaceSeg_of_lt (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L)
    (y : Fin (segLen β L t.val k.val) → ZMod 2) {m : ℕ} (hm : m < k.val) :
    fsSeg hβ hn (replaceSeg hβ X t k y) t m = fsSeg hβ hn X t m := by
  have hmL : m < L := hm.trans k.isLt
  simp only [fsSeg, hmL, ↓reduceIte]
  refine List.ext_getElem (by simp [length_fsUpdates]) fun i hi₁ _ => ?_
  simp only [List.getElem_take, List.getElem_drop, fsUpdates, List.getElem_ofFn]
  have hi_lt : i < segLen β L t.val m := by
    rw [List.length_take, List.length_drop, length_fsUpdates] at hi₁
    exact hi₁.trans_le (Nat.min_le_left _ _)
  have h1 := segStartIdx_succ hmL (β := β) (t := t.val)
  have h2 := segStartIdx_mono (β := β) (t := t.val) (show m + 1 ≤ k.val by omega) k.isLt.le
  have hne : ¬ inSeg β L t.val k.val (segStartIdx β L t.val m + i) := fun h => by
    have := h.1
    omega
  simp [replaceSeg, hne]

private theorem hammingDist_fs_mul_le (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L)
    (hc : 2 ≤ baseDigit β L t.val k.val)
    (y y' : Fin (segLen β L t.val k.val) → ZMod 2)
    (hD : ∀ q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y) q)
    (hD' : ∀ q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y') q)
    (hov : fsOverlay hβ hn D (replaceSeg hβ X t k y) t k.val =
      fsOverlay hβ hn D (replaceSeg hβ X t k y') t k.val) :
    hammingDist (initVec (prefixParity y)) (initVec (prefixParity y')) * ((β ^ k.val + 1) / 2) ≤
      #(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val) +
        #(fsBadSet hβ hn D (replaceSeg hβ X t k y') t k.val) := by
  let M := β ^ k.val
  let v' := rev β k.val (t.val / β ^ (L - k.val))
  have hle_mul :
      hammingDist (initVec (prefixParity y)) (initVec (prefixParity y')) * #(fsDset M v') ≤
        #(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val ∪
          fsBadSet hβ hn D (replaceSeg hβ X t k y') t k.val) := by
    change #(({i : Fin (segLen β L t.val k.val - 1) |
        initVec (prefixParity y) i ≠ initVec (prefixParity y') i} : Finset _)) *
        #(fsDset M v') ≤ _
    rw [← card_product]
    refine card_le_card_of_injOn (fsQMap hβ t k hc) (fun p hp => ?_)
      (fsQMap_injective hβ t k hc).injOn
    obtain ⟨⟨_, hp_ne⟩, hp_mem⟩ := by simpa only [mem_coe, mem_product, mem_filter] using hp
    by_contra hnot
    rw [mem_coe, mem_union, not_or] at hnot
    apply hp_ne
    have h1 := run_fsOverlay hβ hn D (replaceSeg hβ X t k y) t hD k.isLt hnot.1
    have h2 := run_fsOverlay hβ hn D (replaceSeg hβ X t k y') t hD' k.isLt hnot.2
    rw [hov, h2, fsAnswer_replaceSeg, fsAnswer_replaceSeg] at h1
    have hov_eq := (add_right_cancel h1).symm
    rwa [sum_le_fsQMap_eq_initVec hβ t k hc y p.1 p.2 hp_mem,
      sum_le_fsQMap_eq_initVec hβ t k hc y' p.1 p.2 hp_mem] at hov_eq
  exact (Nat.mul_le_mul_left _ (card_fsDset_ge (rev_lt hβ k.val _))).trans
    (hle_mul.trans (card_union_le _ _))

private theorem hammingDist_le_div_sixteen_of_fsOverlay_eq (hβ32 : 32 ≤ β) (hβ_even : 2 ∣ β)
    (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L) (hc : β / 2 ≤ baseDigit β L t.val k.val)
    {y y' : Fin (segLen β L t.val k.val) → ZMod 2}
    (hD : ∀ q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y) q)
    (hD' : ∀ q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y') q)
    (hb : 128 * #(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val) < β ^ L)
    (hb' : 128 * #(fsBadSet hβ hn D (replaceSeg hβ X t k y') t k.val) < β ^ L)
    (hov : fsOverlay hβ hn D (replaceSeg hβ X t k y) t k.val =
      fsOverlay hβ hn D (replaceSeg hβ X t k y') t k.val) :
    hammingDist (initVec (prefixParity y)) (initVec (prefixParity y')) ≤
      segLen β L t.val k.val / 16 := by
  let h := L - 1 - k.val
  have hmul := hammingDist_fs_mul_le hβ hn D X t k (by omega) y y' hD hD' hov
  have hM : β ^ L ≤ 4 * segLen β L t.val k.val * ((β ^ k.val + 1) / 2) := by
    have hβ2 : β ≤ 2 * baseDigit β L t.val k.val := by
      have := Nat.mul_div_cancel' hβ_even
      omega
    calc β ^ L = β ^ h * β * β ^ k.val := pow_eq_mul_mul k
      _ ≤ β ^ h * (2 * baseDigit β L t.val k.val) * (2 * ((β ^ k.val + 1) / 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hβ2) (by omega)
      _ = 4 * segLen β L t.val k.val * ((β ^ k.val + 1) / 2) := by
          simp only [segLen, h]
          ring
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  exact (Nat.lt_of_mul_lt_mul_right (a := (β ^ k.val + 1) / 2) (by nlinarith [hmul, hM])).le

private theorem four_mul_card_good_le (hβ32 : 32 ≤ β) (hβ_even : 2 ∣ β) (tu : ℕ)
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2))
    (X : FSInput β L) (t : Fin (β ^ L)) (k : Fin L) (hc : β / 2 ≤ baseDigit β L t.val k.val)
    (hD : ∀ y q, FSAnswersOn hβ hn D t (replaceSeg hβ X t k y) q) :
    4 * #{y : Fin (segLen β L t.val k.val) → ZMod 2 |
      128 * #(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val) < β ^ L ∧
      #(fsLater hβ hn D (replaceSeg hβ X t k y) t k.val) ≤ 4 * tu * β ^ (L - 1 - k.val)} ≤
      2 ^ segLen β L t.val k.val := by
  let h := L - 1 - k.val
  let K := segLen β L t.val k.val
  let R := 4 * tu * β ^ h
  have hK16 : 16 ≤ K :=
    (show 16 ≤ baseDigit β L t.val k.val by omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hβ h))
  let G : Finset (Fin K → ZMod 2) :=
    {y | 128 * #(fsBadSet hβ hn D (replaceSeg hβ X t k y) t k.val) < β ^ L ∧
      #(fsLater hβ hn D (replaceSeg hβ X t k y) t k.val) ≤ R}
  let ov : (Fin K → ZMod 2) → Mem S w := fun y =>
    fsOverlay hβ hn D (replaceSeg hβ X t k y) t k.val
  have himage : #(G.image ov) ≤ (S * 2 ^ w + 1) ^ R := by
    refine (card_le_card (t := ({m : Mem S w | hammingDist (fsMem hβ hn D X t k.val) m ≤ R}))
      fun m hm => ?_).trans ((card_filter_hammingDist_le_le_pow _ R).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left S (Nat.sub_le _ 1)) 1) R))
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [fsMem, ← D.segMem_congr 0 D.init fun _ hm' => fsSeg_replaceSeg_of_lt hβ hn X t k y hm']
    exact (D.hammingDist_overlayMem_le _ 0 D.init L k.val).trans (mem_filter.mp hy).2.2
  have hfibre : ∀ m ∈ G.image ov, #{y ∈ G | ov y = m} ≤
      2 * ∑ i ∈ range (K / 16 + 1), K.choose i := fun m hm => by
    obtain ⟨y₀, hy₀, rfl⟩ := mem_image.mp hm
    refine (card_le_card fun y hy => ?_).trans (card_fiber_init_prefixParity_le (by omega) y₀)
    have hy' := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _, hammingDist_le_div_sixteen_of_fsOverlay_eq hβ hn D hβ32
      hβ_even X t k hc (hD y) (hD y₀) (mem_filter.mp hy'.1).2.1 (mem_filter.mp hy₀).2.1 hy'.2⟩
  have hN : ((S * 2 ^ w + 1) ^ R) ^ 4 ≤ 2 ^ K := by
    rw [← pow_mul, show (4 * tu * β ^ h) * 4 = 16 * tu * β ^ h by ring, pow_mul]
    exact (Nat.pow_le_pow_left hH _).trans
      ((pow_mul ..).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hc)))
  calc 4 * #G ≤ 8 * ((∑ i ∈ range (K / 16 + 1), K.choose i) * #(G.image ov)) := by
        have := card_le_mul_card_image G _ hfibre
        linarith
    _ ≤ 8 * ((∑ i ∈ range (K / 16 + 1), K.choose i) * (S * 2 ^ w + 1) ^ R) := by gcongr
    _ ≤ 2 ^ K := Code.c_mul_sum_choose_mul_le
        ((show 8 ^ 4 = 2 ^ 12 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        hN

private theorem sum_laterCells_fsSeg_le (X : FSInput β L) (k : Fin L) :
    ∑ t : Fin (β ^ L), #(fsLater hβ hn D X t k.val) ≤
      β ^ (L - 1 - k.val) * D.seqProbes (fsUpdates hβ hn X) := by
  let h := L - 1 - k.val
  have hpow : β ^ L = β ^ (k.val + 1) * β ^ h := by
    rw [← pow_add, show k.val + 1 + h = L by omega]
  calc ∑ t : Fin (β ^ L), #(fsLater hβ hn D X t k.val)
      ≤ ∑ t : Fin (β ^ L), childProbes D (fsUpdates hβ hn X) (t.val / β ^ h) (β ^ h) :=
        sum_le_sum fun t _ => card_laterCells_fsSeg_le hβ hn D X t k
    _ = ∑ t ∈ range (β ^ (k.val + 1) * β ^ h),
          childProbes D (fsUpdates hβ hn X) (t / β ^ h) (β ^ h) := by
        rw [← hpow, Fin.sum_univ_eq_sum_range (fun t =>
          childProbes D (fsUpdates hβ hn X) (t / β ^ h) (β ^ h))]
    _ = β ^ h * ∑ b ∈ range (β ^ (k.val + 1)), childProbes D (fsUpdates hβ hn X) b (β ^ h) :=
        sum_div_childProbes_eq (pow_pos hβ h) (β ^ (k.val + 1))
          (fun b => childProbes D (fsUpdates hβ hn X) b (β ^ h))
    _ = β ^ h * D.seqProbes (fsUpdates hβ hn X) := by
        rw [sum_childProbes_eq_seqProbes D (fsUpdates hβ hn X) (by rw [length_fsUpdates, hpow])]

private theorem three_mul_card_le_bad_add_heavy {tu : ℕ} (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (hD : ∀ t X q, FSAnswersOn hβ hn D t X q)
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2))
    (k : Fin L) (t : Fin (β ^ L)) (hct : β / 2 ≤ baseDigit β L t.val k.val) :
    3 * Fintype.card (FSInput β L) ≤
      4 * #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)} +
      4 * #{X : FSInput β L | 4 * tu * β ^ (L - 1 - k.val) < #(fsLater hβ hn D X t k.val)} := by
  let U := Fintype.card (FSInput β L)
  let h := L - 1 - k.val
  let K := segLen β L t.val k.val
  let P_good : FSInput β L → Prop := fun X =>
    128 * #(fsBadSet hβ hn D X t k.val) < β ^ L ∧ #(fsLater hβ hn D X t k.val) ≤ 4 * tu * β ^ h
  have hleU : 4 * #{X : FSInput β L | P_good X} ≤ U := by
    have hstep := sum_le_sum fun X (_ : X ∈ (univ : Finset (FSInput β L))) =>
      four_mul_card_good_le hβ hn D hβ32 hβ2 tu hH X t k hct (fun y q => hD t _ q)
    rw [← mul_sum, sum_const, card_univ, smul_eq_mul] at hstep
    simp_rw [card_filter] at hstep ⊢
    rw [sum_replaceSeg hβ (fun X => if P_good X then 1 else 0) t k] at hstep
    exact Nat.le_of_mul_le_mul_right (by linarith) (pow_pos (by norm_num : 0 < 2) K)
  have hcover :
      U ≤ #{X : FSInput β L | P_good X} +
        #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)} +
        #{X : FSInput β L | 4 * tu * β ^ h < #(fsLater hβ hn D X t k.val)} := by
    simp only [U, Fintype.card, card_filter, ← sum_add_distrib]
    rw [card_eq_sum_ones]
    exact sum_le_sum fun X _ => by
      dsimp only [P_good]
      split_ifs <;> omega
  dsimp only [U, h] at hleU hcover
  omega

private theorem eight_mul_sum_heavy_later_le {tu : ℕ}
    (htu : ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) ≤
      Fintype.card (FSInput β L) * (β ^ L * tu)) (k : Fin L) :
    8 * ∑ t : Fin (β ^ L), #{X : FSInput β L |
        4 * tu * β ^ (L - 1 - k.val) < #(fsLater hβ hn D X t k.val)} ≤
      2 * Fintype.card (FSInput β L) * β ^ L := by
  let U := Fintype.card (FSInput β L)
  let h := L - 1 - k.val
  rcases Nat.eq_zero_or_pos tu with rfl | htu_pos
  · have hzero : ∀ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) = 0 := by simpa using htu
    have hl0 : ∀ X t, fsLater hβ hn D X t k.val = ∅ := fun X => by
      simpa [hzero X] using sum_laterCells_fsSeg_le hβ hn D X k
    simp [hl0]
  · have hmarkov :
        (tu * β ^ h) * (4 * ∑ t : Fin (β ^ L), #{X : FSInput β L |
            4 * tu * β ^ h < #(fsLater hβ hn D X t k.val)}) ≤
          (tu * β ^ h) * (U * β ^ L) :=
      calc _ = ∑ t : Fin (β ^ L), (4 * tu * β ^ h) * #{X : FSInput β L |
              4 * tu * β ^ h < #(fsLater hβ hn D X t k.val)} := by
            rw [← mul_assoc, mul_sum]
            exact sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ t : Fin (β ^ L), ∑ X : FSInput β L, #(fsLater hβ hn D X t k.val) :=
            sum_le_sum fun _ _ => Finset.mul_card_filter_le_sum _ _ _ fun _ _ => le_of_lt
        _ = ∑ X : FSInput β L, ∑ t : Fin (β ^ L), #(fsLater hβ hn D X t k.val) := sum_comm
        _ ≤ ∑ X : FSInput β L, β ^ h * D.seqProbes (fsUpdates hβ hn X) :=
            sum_le_sum fun X _ => sum_laterCells_fsSeg_le hβ hn D X k
        _ = β ^ h * ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) := (mul_sum ..).symm
        _ ≤ β ^ h * (U * (β ^ L * tu)) := Nat.mul_le_mul_left _ htu
        _ = (tu * β ^ h) * (U * β ^ L) := by ring
    have hdiv4 := Nat.le_of_mul_le_mul_left hmarkov (Nat.mul_pos htu_pos (pow_pos hβ h))
    linarith

private theorem card_fs_mul_le_sum_fsBadSet_epoch {tu : ℕ} (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (hD : ∀ t X q, FSAnswersOn hβ hn D t X q)
    (htu : ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) ≤
      Fintype.card (FSInput β L) * (β ^ L * tu))
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2)) (k : Fin L) :
    Fintype.card (FSInput β L) * (β ^ L) ^ 2 ≤
      1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L), #(fsBadSet hβ hn D X t k.val) := by
  let U := Fintype.card (FSInput β L)
  let h := L - 1 - k.val
  let GoodT : Finset (Fin (β ^ L)) := univ.filter fun t => β / 2 ≤ baseDigit β L t.val k.val
  have hbad_single : U * β ^ L ≤
      8 * ∑ t : Fin (β ^ L), #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)} := by
    have hsumT : 3 * U * #GoodT ≤
        4 * ∑ t : Fin (β ^ L), #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)} +
        4 * ∑ t : Fin (β ^ L),
          #{X : FSInput β L | 4 * tu * β ^ h < #(fsLater hβ hn D X t k.val)} := by
      have h2 := sum_le_sum fun t (ht : t ∈ GoodT) =>
        three_mul_card_le_bad_add_heavy hβ hn D hβ32 hβ2 hD hH k t (mem_filter.mp ht).2
      rw [sum_const, smul_eq_mul, mul_comm #GoodT, sum_add_distrib, ← mul_sum, ← mul_sum] at h2
      exact h2.trans (add_le_add (Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (subset_univ _)))
        (Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (subset_univ _))))
    have hlat := eight_mul_sum_heavy_later_le hβ hn D htu k
    have hmul : 3 * U * β ^ L ≤ 2 * (3 * U * #GoodT) :=
      (Nat.mul_le_mul_left (3 * U) (pow_le_two_mul_card_goodDigit hβ2 k)).trans_eq (by ring)
    linarith
  calc U * (β ^ L) ^ 2 = β ^ L * (U * β ^ L) := by ring
    _ ≤ 8 * ∑ t : Fin (β ^ L),
          β ^ L * #{X : FSInput β L | β ^ L ≤ 128 * #(fsBadSet hβ hn D X t k.val)} :=
        (Nat.mul_le_mul_left _ hbad_single).trans_eq (by rw [mul_left_comm, mul_sum])
    _ ≤ 8 * ∑ t : Fin (β ^ L), ∑ X : FSInput β L, 128 * #(fsBadSet hβ hn D X t k.val) :=
        Nat.mul_le_mul_left 8 (sum_le_sum fun _ _ =>
          Finset.mul_card_filter_le_sum _ _ _ fun _ _ => id)
    _ = 1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L), #(fsBadSet hβ hn D X t k.val) := by
        rw [sum_comm]
        simp only [← mul_sum]
        ring

private theorem sum_card_fsBadSet_le_sum_probes (X : FSInput β L) (t : Fin (β ^ L)) :
    ∑ k : Fin L, #(fsBadSet hβ hn D X t k.val) ≤
      ∑ q : Fin (β ^ L),
        (D.step t.val (.query (fsQueryIdx hn q))).probes (D.runSeq (fsPrefix hβ hn X t)).2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => #(fsBadSet hβ hn D X t k))]
  calc ∑ k ∈ range L, #(fsBadSet hβ hn D X t k)
      = ∑ q : Fin (β ^ L), #{k ∈ range L | ((fsQuery hn D t q).probedCells
          (fsMem hβ hn D X t L) ∩ D.lastCells (fsSeg hβ hn X t) 0 D.init L k).Nonempty} := by
        simp only [fsBadSet, card_filter]
        exact sum_comm
    _ ≤ ∑ q : Fin (β ^ L), (fsQuery hn D t q).probes (fsMem hβ hn D X t L) :=
        sum_le_sum fun q _ => (D.card_filter_lastCells_le _ 0 D.init L _).trans
          ((fsQuery hn D t q).card_probedCells_le_probes _)
    _ = ∑ q : Fin (β ^ L),
          (D.step t.val (.query (fsQueryIdx hn q))).probes (D.runSeq (fsPrefix hβ hn X t)).2 :=
        sum_congr rfl fun _ _ => by
          rw [runSeq_fsPrefix]
          rfl

/-- **Deterministic update-prefix chronogram lower bound (sum form):** for radix `β` and depth `L`
with `32 ≤ β`, `2 ∣ β`, `β ^ L ≤ n`, and parameter coupling
`hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2)` (coupling radix, update budget, and cell
space/width), if a deterministic `IndexedScheme` answers all `(t, X, q)` instances of the
bit-reversed update-prefix chronogram with average update probes `≤ β ^ L * tu` on `fsUpdates`
(`htu`), then `#FSInput * (β ^ L) ^ 2 * L ≤ 1024 * ∑ X, ∑ t, ∑ q, queryProbes`, where each
`queryProbes` counts actual probes (allowing reads and writes during queries) of a single
post-prefix query after `fsPrefix` (no query-budget premise is assumed). -/
theorem card_fs_mul_le_sum_probes {tu : ℕ} (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (hD : ∀ t X q, FSAnswersOn hβ hn D t X q)
    (htu : ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) ≤
      Fintype.card (FSInput β L) * (β ^ L * tu))
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2)) :
    Fintype.card (FSInput β L) * (β ^ L) ^ 2 * L ≤
      1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
        (D.step t.val (.query (fsQueryIdx hn q))).probes (D.runSeq (fsPrefix hβ hn X t)).2 := by
  calc Fintype.card (FSInput β L) * (β ^ L) ^ 2 * L
      = ∑ _k : Fin L, Fintype.card (FSInput β L) * (β ^ L) ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    _ ≤ ∑ k : Fin L, 1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L),
          #(fsBadSet hβ hn D X t k.val) :=
        sum_le_sum fun k _ => card_fs_mul_le_sum_fsBadSet_epoch hβ hn D hβ32 hβ2 hD htu hH k
    _ = 1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ k : Fin L,
        #(fsBadSet hβ hn D X t k.val) := by
        rw [← mul_sum, sum_comm]
        exact congrArg (1024 * ·) (sum_congr rfl fun _ _ => sum_comm)
    _ ≤ 1024 * ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
          (D.step t.val (.query (fsQueryIdx hn q))).probes (D.runSeq (fsPrefix hβ hn X t)).2 :=
        Nat.mul_le_mul_left 1024 (sum_le_sum fun X _ => sum_le_sum fun t _ =>
          sum_card_fsBadSet_le_sum_probes hβ hn D X t)

end AmortizedLowerBound

/-! ### Shared parameter-selection and depth-bound helpers -/

namespace FredmanSaksInternal

/-- Depth-form deterministic update-prefix chronogram lower bound assuming pointwise `FSAnswersOn`
correctness, the parameter coupling condition `hH`, and a pointwise bound `htq` on actual
single-query probes. -/
theorem le_mul_of_query_probe_bound {β L n S w tu tq : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (D : IndexedScheme (Op n) Result S w) (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (hD : ∀ t X q, FSAnswersOn hβ hn D t X q)
    (htu : ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) ≤
      Fintype.card (FSInput β L) * (β ^ L * tu))
    (htq : ∀ X t q, (D.step t.val (.query (fsQueryIdx hn q))).probes
      (D.runSeq (fsPrefix hβ hn X t)).2 ≤ tq)
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2)) :
    L ≤ 1024 * tq := by
  have hq : ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
        (D.step t.val (.query (fsQueryIdx hn q))).probes (D.runSeq (fsPrefix hβ hn X t)).2 ≤
      Fintype.card (FSInput β L) * (β ^ L) ^ 2 * tq :=
    (sum_le_sum fun X _ => sum_le_sum fun t _ => sum_le_sum fun q _ => htq X t q).trans_eq (by
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring)
  exact Nat.le_of_mul_le_mul_left
    ((card_fs_mul_le_sum_probes hβ hn D hβ32 hβ2 hD htu hH).trans
      ((Nat.mul_le_mul_left 1024 hq).trans_eq (by ring)))
    (Nat.mul_pos Fintype.card_pos (pow_pos (pow_pos hβ L) 2))

/-- Choose the radix `β = max 32 (2 * k * Tu * ((c + 1) * w + 1))` and `L = Nat.log β n` for an
update-prefix chronogram lower bound. -/
theorem log_le_of_fs_params {n S c w k Tu rhs : ℕ} (hS : S ≤ 2 ^ (c * w))
    (hstep : ∀ {β L : ℕ}, 0 < β → β ^ L ≤ n →
      32 ≤ β → 2 ∣ β → (S * 2 ^ w + 1) ^ (k * Tu) ≤ 2 ^ (β / 2) → L ≤ rhs) :
    Nat.log (max 32 (2 * k * Tu * ((c + 1) * w + 1))) n ≤ rhs := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.log_zero_right, Nat.zero_le]
  let β := max 32 (2 * k * Tu * ((c + 1) * w + 1))
  have hβ2 : 2 ∣ β := by
    rcases max_cases 32 (2 * k * Tu * ((c + 1) * w + 1)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [show β = 32 from h]
      exact ⟨16, rfl⟩
    · rw [show β = 2 * k * Tu * ((c + 1) * w + 1) from h]
      exact dvd_mul_of_dvd_left ⟨k * Tu, mul_assoc 2 k Tu⟩ _
  have hH : (S * 2 ^ w + 1) ^ (k * Tu) ≤ 2 ^ (β / 2) := by
    have h1 : S * 2 ^ w + 1 ≤ 2 ^ ((c + 1) * w + 1) :=
      (Nat.add_le_add ((Nat.mul_le_mul_right _ hS).trans_eq
          (show 2 ^ (c * w) * 2 ^ w = 2 ^ ((c + 1) * w) by rw [← pow_add, add_mul, one_mul]))
        (Nat.one_le_pow ((c + 1) * w) 2 (by norm_num))).trans_eq (by rw [pow_succ, mul_two])
    have hk' : 2 * (k * Tu * ((c + 1) * w + 1)) ≤ β :=
      (show 2 * (k * Tu * ((c + 1) * w + 1)) = 2 * k * Tu * ((c + 1) * w + 1) by
        simp only [mul_assoc]).trans_le (le_max_right _ _)
    calc (S * 2 ^ w + 1) ^ (k * Tu) ≤ (2 ^ ((c + 1) * w + 1)) ^ (k * Tu) :=
          Nat.pow_le_pow_left h1 _
      _ = 2 ^ (k * Tu * ((c + 1) * w + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (β / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact hstep (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    (Nat.pow_log_le_self β hn0.ne') (le_max_left _ _) hβ2 hH

/-- Fold an additive initial potential into the per-step amortized update budget. -/
theorem initPot_add_pow_mul_le {β L initPot tu : ℕ} (hβ : 0 < β) :
    initPot + β ^ L * tu ≤ β ^ L * (initPot + tu) := by
  have := Nat.le_mul_of_pos_left initPot (Nat.one_le_pow L β hβ)
  linarith

end FredmanSaksInternal

/-! ### Public amortized lower bounds -/

section PublicAmortized

variable {β L n S w : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (D : IndexedScheme (Op n) Result S w)

/-- **Deterministic update-prefix chronogram lower bound (probe-depth form):** for `32 ≤ β`,
`2 ∣ β`, `β ^ L ≤ n`, and parameter coupling `hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2)`
(coupling radix, update budget, and cell space/width), amortizes update probes over `fsUpdates`
(`htu`) and assumes a pointwise bound (`htq`) on actual single-query probes (allowing reads and
writes during queries) on post-prefix memories, so an amortized query charge alone does not give
`htq` (public name preserved for API stability). -/
theorem le_mul_of_amortized {tu tq : ℕ} (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (hD : AnswersQueries D)
    (htu : ∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) ≤
      Fintype.card (FSInput β L) * (β ^ L * tu))
    (htq : ∀ X t q, (D.step t.val (.query (fsQueryIdx hn q))).probes
      (D.runSeq (fsPrefix hβ hn X t)).2 ≤ tq)
    (hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2)) :
    L ≤ 1024 * tq :=
  FredmanSaksInternal.le_mul_of_query_probe_bound hβ hn D hβ32 hβ2
    (fun t X q => hD.fsAnswersOn hβ hn D t X q) htu htq hH

end PublicAmortized

/-- **Deterministic update-prefix chronogram lower bound** (update-prefix variant of the chronogram
method of [FredmanSaks1989] and [PatrascuDemaine2006], §3.1): any deterministic step-indexed scheme
with `S ≤ 2 ^ (c * w)` cells of `w` bits answering prefix parity queries with amortized update
probes `≤ initPot + ops.length * tu` on update-only sequences and actual single-query probes
`(D.step ops.length (.query i)).probes (D.runSeq ops).2 ≤ tq` on reachable post-update memories
satisfies `Nat.log (max 32 (32 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 1024 * tq`. Reads and
writes are allowed during queries, and `htq` bounds actual query probes, so an amortized query
charge alone does not give `htq`; the public name is preserved for API stability. -/
theorem log_le_of_amortized {n S c w initPot tu tq : ℕ}
    (D : IndexedScheme (Op n) Result S w) (hD : AnswersQueries D)
    (hS : S ≤ 2 ^ (c * w))
    (htu : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ i b, o = .update i b) →
      D.seqProbes ops ≤ initPot + ops.length * tu)
    (htq : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ j b, o = .update j b) →
      ∀ i, (D.step ops.length (.query i)).probes (D.runSeq ops).2 ≤ tq) :
    Nat.log (max 32 (32 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 1024 * tq :=
  FredmanSaksInternal.log_le_of_fs_params (k := 16) (Tu := initPot + tu) hS
    fun {β L} hβ hn hβ32 hβ2 hH =>
      le_mul_of_amortized hβ hn D hβ32 hβ2 hD
        ((sum_le_sum (s := univ) (f := fun X => D.seqProbes (fsUpdates hβ hn X))
          (g := fun _ => β ^ L * (initPot + tu)) fun X _ => by
            have hseq := htu (fsUpdates hβ hn X) fun _ ho => mem_fsUpdates_isUpdate hβ hn X ho
            rw [length_fsUpdates] at hseq
            exact hseq.trans (FredmanSaksInternal.initPot_add_pow_mul_le hβ)).trans_eq
          (by rw [sum_const, card_univ, smul_eq_mul]))
        (fun X t q => by
          simpa only [length_fsPrefix] using
            htq (fsPrefix hβ hn X t) (fun _ ho => mem_fsPrefix_isUpdate hβ hn X t ho)
              (fsQueryIdx hn q))
        hH

/-- Word-sized (`S ≤ 2 ^ w`, zero initial potential) specialization of `log_le_of_amortized`, an
update-prefix chronogram lower bound assuming a pointwise bound `htq` on actual single-query probes
`(D.step ops.length (.query i)).probes (D.runSeq ops).2 ≤ tq` (allowing reads and writes during
queries) on reachable post-update memories (public name preserved for API stability). -/
theorem log_le_of_amortized_word {n S w tu tq : ℕ}
    (D : IndexedScheme (Op n) Result S w) (hD : AnswersQueries D)
    (hS : S ≤ 2 ^ w)
    (htu : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ i b, o = .update i b) →
      D.seqProbes ops ≤ ops.length * tu)
    (htq : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ j b, o = .update j b) →
      ∀ i, (D.step ops.length (.query i)).probes (D.runSeq ops).2 ≤ tq) :
    Nat.log (max 32 (32 * tu * (2 * w + 1))) n ≤ 1024 * tq := by
  simpa only [zero_add, one_mul] using
    log_le_of_amortized (c := 1) (initPot := 0) D hD (by simpa only [one_mul] using hS)
      (fun ops hops => by simpa only [zero_add] using htu ops hops) htq

end Cslib.DataStructure.PrefixSums.CellProbe
