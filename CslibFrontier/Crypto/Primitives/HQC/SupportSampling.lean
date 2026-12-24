/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.PMF.UniformCollisionInsert
public import CslibFrontier.Probability.PMF.MultiplyHigh
public import CslibFrontier.Probability.PMF.DensityBounds
public import CslibFrontier.Foundations.Data.List.CollisionReplace
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Order.Interval.Finset.Nat

/-!
# HQC support sampling

`SampleSupport2` first draws independent fixed-width words, scales each word by multiply-high
into a shrinking interval, then processes the candidates in descending index order. A candidate
already present among the corrected later entries is replaced by its index.

The word source here consists of independent fair bits. Relating an XOF to that ideal source is
a separate cryptographic obligation. This module does not analyze decryption failure or security.

## Main definitions

* `Cslib.Crypto.HQC.resolveSupport`: the descending collision-replacement pass.
* `Cslib.Crypto.HQC.scanSupport`: the descending array scan, backed in compiled code by
  `Cslib.Crypto.HQC.scanSupportImpl`.
* `Cslib.Crypto.HQC.sampleSupportFrom`: draw every candidate before resolving collisions.
* `Cslib.Crypto.HQC.sampleSupport2`: the finite-bit algorithm, with a generalized word width.

## Main results

* `Cslib.Crypto.HQC.toFinset_scanSupport`: the source array pass agrees with the set resolver.
* `Cslib.Crypto.HQC.sampleSupport2_mem_powersetCard`: actual outputs have exactly the given weight.
* `Cslib.Crypto.HQC.eval_idealSupport`: ideal interval draws give uniform fixed-weight supports.
* `Cslib.Crypto.HQC.eval_sampleSupport2`: the exact actual law as a map of uniform word arrays.

## References

* [HQC specification, version 5.1][HQC2026], `SampleSupport2`, p. 19, and §6.2.3,
  Proposition 6.2.1, p. 65. The expression on algorithm line 5 is multiply-high, despite the
  accompanying comment mentioning reduction modulo the interval length.
-/

public section

namespace Cslib.Crypto.HQC

open Finset Probability Cslib.ForMathlib.Finset
open Cslib.ForMathlib.Nat (mul_div_lt_of_lt)
open Cslib.ForMathlib.List (foldl_replaceOnCollision)
open scoped ENNReal

/-- Process candidates in descending index order. The recursive tail contains the already
corrected later entries when the current candidate is tested for collision. -/
@[expose] def resolveSupport (offset : ℕ) : {count : ℕ} → (Fin count → ℕ) → Finset ℕ
  | 0, _ => ∅
  | _ + 1, candidates =>
    collisionInsert (resolveSupport (offset + 1) (Fin.tail candidates)) offset (candidates 0)

/-- The source array pass, including the complete increasing scan through corrected later
entries. This retains the ordered array, whereas `resolveSupport` retains its support set. -/
@[expose] def scanSupport (offset : ℕ) : {count : ℕ} → (Fin count → ℕ) → (Fin count → ℕ)
  | 0, _ => Fin.elim0
  | _ + 1, candidates =>
    let later := scanSupport (offset + 1) (Fin.tail candidates)
    Fin.cons ((List.ofFn later).foldl
      (fun current x => if current = x then offset else current) (candidates 0)) later

/-- The source's nested array scan and membership-based descending resolver have exactly
the same output support, even for candidates outside the sampling range. -/
theorem toFinset_scanSupport {offset count : ℕ} (candidates : Fin count → ℕ) :
    (List.ofFn (scanSupport offset candidates)).toFinset = resolveSupport offset candidates := by
  induction count generalizing offset with
  | zero => simp [scanSupport, resolveSupport]
  | succ count ih =>
    simp only [scanSupport, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.toFinset_cons,
      foldl_replaceOnCollision]
    simp only [← List.mem_toFinset, ih]
    rfl

private def scanSupportAtAux (offset : ℕ) {count : ℕ} (candidates : Fin count → ℕ)
    (target : ℕ) (seen : Std.HashSet ℕ) : (rem : ℕ) → rem ≤ count → ℕ
  | 0, _ => 0
  | rem + 1, h =>
    let c := candidates ⟨rem, h⟩
    let v := if seen.contains c then offset + rem else c
    if rem = target then v
    else scanSupportAtAux offset candidates target (seen.insert v) rem (Nat.le_of_succ_le h)

private theorem scanSupport_shift (offset : ℕ) {count : ℕ} (candidates : Fin count → ℕ)
    (rem k : ℕ) (hk : rem + k = count) (j : Fin k) :
    scanSupport offset candidates ⟨rem + j.val, by omega⟩ =
      scanSupport (offset + rem) (fun t : Fin k => candidates ⟨rem + t.val, by omega⟩) j := by
  induction rem generalizing offset count with
  | zero =>
    obtain rfl : k = count := by omega
    simp
  | succ rem ih =>
    obtain ⟨count', rfl⟩ : ∃ count', count = count' + 1 := ⟨rem + k, by omega⟩
    have hidx : (⟨rem + 1 + j.val, by omega⟩ : Fin (count' + 1)) =
        (⟨rem + j.val, by omega⟩ : Fin count').succ := Fin.ext (by simp; omega)
    rw [hidx, scanSupport, Fin.cons_succ, ih (offset + 1) (Fin.tail candidates) (by omega)]
    have htail : (fun t : Fin k => Fin.tail candidates ⟨rem + t.val, by omega⟩) =
        fun t : Fin k => candidates ⟨rem + 1 + t.val, by omega⟩ :=
      funext fun t => congrArg candidates (Fin.ext (by dsimp [Fin.tail]; omega))
    rw [show offset + 1 + rem = offset + (rem + 1) by omega, htail]

private theorem scanSupportAtAux_eq (offset : ℕ) {count : ℕ} (candidates : Fin count → ℕ)
    (i : Fin count) (rem k : ℕ) (hk : rem + k = count) (hi : i.val < rem)
    (seen : Std.HashSet ℕ)
    (hseen : ∀ x, x ∈ seen ↔ x ∈ List.ofFn (scanSupport (offset + rem)
      (fun j : Fin k => candidates ⟨rem + j.val, by omega⟩))) :
    scanSupportAtAux offset candidates i.val seen rem (by omega) =
      scanSupport offset candidates i := by
  induction rem generalizing k seen with
  | zero => omega
  | succ rem ih =>
    have htail : Fin.tail (fun j : Fin (k + 1) => candidates ⟨rem + j.val, by omega⟩) =
        fun j : Fin k => candidates ⟨rem + 1 + j.val, by omega⟩ :=
      funext fun j => congrArg candidates (Fin.ext (by dsimp [Fin.tail]; omega))
    have hhead : (if seen.contains (candidates ⟨rem, by omega⟩) then offset + rem
        else candidates ⟨rem, by omega⟩) =
        scanSupport (offset + rem)
          (fun j : Fin (k + 1) => candidates ⟨rem + j.val, by omega⟩) 0 := by
      simp only [scanSupport, Fin.cons_zero, foldl_replaceOnCollision, htail,
        show offset + rem + 1 = offset + (rem + 1) by omega,
        Std.HashSet.contains_iff_mem, hseen]
      rfl
    unfold scanSupportAtAux
    dsimp only
    by_cases hEq : rem = i.val
    · rw [ite_eq_left hEq, hhead, ← scanSupport_shift offset candidates rem (k + 1) (by omega) 0]
      congr 1
      exact Fin.ext (by simp [hEq])
    · rw [ite_eq_right hEq]
      refine ih (k + 1) (by omega) (by omega) _ fun x => ?_
      simp only [Std.HashSet.mem_insert, beq_iff_eq, hhead, scanSupport, List.ofFn_succ,
        Fin.cons_zero, Fin.cons_succ, List.mem_cons, foldl_replaceOnCollision, htail,
        show offset + rem + 1 = offset + (rem + 1) by omega, hseen]
      exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

/-- Array-backed hash-set compiler implementation of `scanSupport`. Scanning descending from
`count - 1` down to `i` avoids re-evaluating nested `Fin.cons` closures (`O(count - i)` per index,
so materializing all `count` entries takes `O(count²)` time). -/
def scanSupportImpl (offset : ℕ) {count : ℕ} (candidates : Fin count → ℕ) (i : Fin count) : ℕ :=
  scanSupportAtAux offset candidates i.val
    (Std.HashSet.emptyWithCapacity (count - i.val)) count le_rfl

/-- Proved compiler replacement of `scanSupport` by `scanSupportImpl`. -/
@[csimp] theorem scanSupport_eq_scanSupportImpl : @scanSupport = @scanSupportImpl := by
  funext offset count candidates i
  exact (scanSupportAtAux_eq offset candidates i count 0 (Nat.add_zero count) i.isLt
    (Std.HashSet.emptyWithCapacity (count - i.val)) (by simp [scanSupport])).symm

/-- In-range candidates produce exactly `count` distinct positions in the interval. -/
theorem resolveSupport_mem_powersetCard {n offset count : ℕ} (candidates : Fin count → ℕ)
    (h : ∀ j, offset + j.val ≤ candidates j ∧ candidates j < n) :
    resolveSupport offset candidates ∈ (Ico offset n).powersetCard count := by
  induction count generalizing offset with
  | zero => simp [resolveSupport]
  | succ count ih =>
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp <| ih (Fin.tail candidates) (offset := offset + 1)
      fun j => by
        simpa only [Fin.tail, Fin.val_succ, Nat.add_right_comm, Nat.add_assoc] using h j.succ
    have h0 : offset ≤ candidates 0 ∧ candidates 0 < n := by simpa using h 0
    refine mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
    · have hx' := collisionInsert_subset hsub offset
        (by simp only [mem_insert, mem_Ico]; omega) hx
      simp only [mem_insert, mem_Ico] at hx' ⊢
      omega
    · rw [resolveSupport,
        card_collisionInsert (fun hm => by have := (mem_Ico.mp (hsub hm)).1; omega), hcard]

/-- Draw the whole candidate array in increasing order, then resolve collisions in reverse.
The offset form permits induction on a suffix of the source array. -/
@[expose] def sampleSupportFrom (draw : ℕ → ProbComp ℕ) (offset count : ℕ) :
    ProbComp (Finset ℕ) :=
  resolveSupport offset <$> OracleComp.pi (fun j : Fin count => draw (offset + j.val))

/-- One step of the candidate array followed by the recursive suffix and reverse resolution. -/
theorem eval_sampleSupportFrom_succ (draw : ℕ → ProbComp ℕ) (offset count : ℕ) :
    ProbComp.eval (sampleSupportFrom draw offset (count + 1)) =
      (ProbComp.eval (draw offset)).bind fun r =>
        (ProbComp.eval (sampleSupportFrom draw (offset + 1) count)).map
          fun tail => collisionInsert tail offset r := by
  simp only [sampleSupportFrom, ProbComp.eval_map, OracleComp.pi_succ,
    ProbComp.eval_bind, Fin.val_zero, Nat.add_zero,
    PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1 with r : 1
  have hdraw : (fun j : Fin count => draw (offset + j.succ.val)) =
      fun j => draw (offset + 1 + j.val) :=
    funext fun j => congrArg draw (by simp only [Fin.val_succ, Nat.add_right_comm, Nat.add_assoc])
  rw [hdraw]
  rfl

/-- The source's line 5, using independent fair bits in place of the XOF words. -/
@[expose] noncomputable def sampleCandidate (width n offset : ℕ) : ProbComp ℕ := do
  let word ← ProbComp.sampleBinaryNat width
  return offset + word * (n - offset) / 2 ^ width

/-- `SampleSupport2` with `count` output positions. HQC uses `width = 32`. -/
@[expose] noncomputable def sampleSupport2 (width n count : ℕ) : ProbComp (Finset ℕ) :=
  sampleSupportFrom (sampleCandidate width n) 0 count

/-- Ideal uniform selection from the shrinking interval. The value outside a nonempty interval
is only a totality convention; all uniformity theorems require `offset + count ≤ n`. -/
@[expose] noncomputable def idealCandidate (n offset : ℕ) : ProbComp ℕ :=
  if h : offset < n then
    letI : NeZero (n - offset) := ⟨by omega⟩
    (fun j : Fin (n - offset) => offset + j.val) <$> ProbComp.uniform (Fin (n - offset))
  else pure offset

/-- The ideal candidate is uniform on the complete shrinking interval. -/
theorem eval_idealCandidate {n offset : ℕ} (h : offset < n) :
    ProbComp.eval (idealCandidate n offset) =
      PMF.uniformOfFinset (Ico offset n) (by exact ⟨offset, mem_Ico.mpr ⟨le_rfl, h⟩⟩) := by
  let : NeZero (n - offset) := ⟨by omega⟩
  let : Nonempty ↥(Ico offset n) := ⟨⟨offset, mem_Ico.mpr ⟨le_rfl, h⟩⟩⟩
  simp only [idealCandidate, dite_eq_left h, ProbComp.eval_map, ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_finset_map_val]
  relabel_uniform (fun j : Fin (n - offset) =>
    (⟨offset + j.val, mem_Ico.mpr ⟨by omega, by omega⟩⟩ : ↥(Ico offset n)))
  simp

/-- Independent exact uniform candidates give an exact uniform fixed-cardinality support. -/
theorem eval_idealSupport {n offset count : ℕ} (h : offset + count ≤ n) :
    ProbComp.eval (sampleSupportFrom (idealCandidate n) offset count) =
      PMF.uniformOfFinset ((Ico offset n).powersetCard count)
        (powersetCard_nonempty.mpr (by rw [Nat.card_Ico]; omega)) := by
  induction count generalizing offset with
  | zero =>
    ext S
    simp [sampleSupportFrom, resolveSupport, PMF.uniformOfFinset_apply, PMF.pure_apply]
  | succ count ih =>
    have hrange : insert offset (Ico (offset + 1) n) = Ico offset n := by
      ext
      simp only [mem_insert, mem_Ico]; omega
    rw [eval_sampleSupportFrom_succ, ih (by omega), eval_idealCandidate (by omega)]
    change ((PMF.uniformOfFinset (Ico offset n) _).bind fun r =>
      (PMF.uniformOfFinset ((Ico (offset + 1) n).powersetCard count) _).bind
        fun U => _root_.PMF.pure (collisionInsert U offset r)) = _
    rw [_root_.PMF.bind_comm]
    simpa only [hrange, PMF.map, Function.comp_def] using
      PMF.uniformOfFinset_collisionInsert (S := Ico (offset + 1) n) (p := offset) (k := count)
        (by simp) (by rw [Nat.card_Ico]; omega)

/-- A word consists of exactly `width` fair bits, and line 5 uses multiply-high. -/
theorem eval_sampleCandidate (width n offset : ℕ) :
    ProbComp.eval (sampleCandidate width n offset) =
      (PMF.uniformOfFintype (Fin (2 ^ width))).map
        (fun u => offset + u.val * (n - offset) / 2 ^ width) := by
  simp only [sampleCandidate, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_sampleBinaryNat, PMF.bind_map]
  rfl

/-- Every actual candidate is in its shrinking interval. -/
theorem sampleCandidate_mem_Ico {width n offset r : ℕ} (h : offset < n)
    (hr : r ∈ (ProbComp.eval (sampleCandidate width n offset)).support) :
    r ∈ Ico offset n := by
  rw [eval_sampleCandidate, PMF.mem_support_map_iff] at hr
  obtain ⟨u, _, rfl⟩ := hr
  have := mul_div_lt_of_lt (M := 2 ^ width) (d := n - offset)
    (by omega) u.isLt
  exact mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩

/-- The actual finite-bit sampler always returns exactly the requested number of positions. -/
theorem sampleSupport2_mem_powersetCard {width n count : ℕ} (h : count ≤ n)
    {S : Finset ℕ} (hS : S ∈ (ProbComp.eval (sampleSupport2 width n count)).support) :
    S ∈ (range n).powersetCard count := by
  rw [sampleSupport2, sampleSupportFrom, ProbComp.eval_map, PMF.mem_support_map_iff] at hS
  obtain ⟨candidates, hc, rfl⟩ := hS
  rw [ProbComp.mem_support_pi_iff] at hc
  simpa only [Nat.Ico_zero_eq_range] using
    resolveSupport_mem_powersetCard (n := n) (offset := 0) candidates fun j => by
      simpa only [Nat.zero_add, mem_Ico] using
        sampleCandidate_mem_Ico (by have := j.isLt; omega) (hc j)

/-- The deterministic output from a fixed array of bounded words. This is the formula on
line 5 followed by the descending collision pass, without any distributional idealization. -/
@[expose] def supportFromWords (width n : ℕ) {count : ℕ}
    (words : Fin count → Fin (2 ^ width)) : Finset ℕ :=
  resolveSupport 0 (fun j => j.val + (words j).val * (n - j.val) / 2 ^ width)

/-- Correctness holds for every bounded word array, independently of its distribution. -/
theorem supportFromWords_mem_powersetCard {width n count : ℕ} (h : count ≤ n)
    (words : Fin count → Fin (2 ^ width)) :
    supportFromWords width n words ∈ (range n).powersetCard count := by
  simpa only [supportFromWords, Nat.Ico_zero_eq_range] using
    resolveSupport_mem_powersetCard (n := n) (offset := 0) _ fun j => by
      have hj := j.isLt.trans_le h
      have := mul_div_lt_of_lt (M := 2 ^ width) (d := n - j.val)
        (by omega) (words j).isLt
      exact ⟨by simp, by omega⟩

/-- At full weight every word array produces the entire support. -/
theorem supportFromWords_full (width n : ℕ) (words : Fin n → Fin (2 ^ width)) :
    supportFromWords width n words = range n := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (supportFromWords_mem_powersetCard le_rfl words)
  exact eq_of_subset_of_card_le hsub (by simpa only [card_range, hcard] using (le_refl n))

/-- At weight zero the program makes no random choices and returns the empty support. -/
theorem sampleSupport2_zero (width n : ℕ) :
    sampleSupport2 width n 0 = pure ∅ := by
  simp [sampleSupport2, sampleSupportFrom, resolveSupport]

/-- The actual algorithm is exactly its deterministic word-array map under independent
uniform words. In particular, this law retains the multiply-high bias. -/
theorem eval_sampleSupport2 (width n count : ℕ) :
    ProbComp.eval (sampleSupport2 width n count) =
      (PMF.uniformOfFintype (Fin count → Fin (2 ^ width))).map (supportFromWords width n) := by
  have hc := ProbComp.eval_pi_congr fun j : Fin count =>
    show ProbComp.eval (sampleCandidate width n (0 + j.val)) =
      ProbComp.eval ((fun u : Fin (2 ^ width) => j.val + u.val * (n - j.val) / 2 ^ width) <$>
        ProbComp.uniform (Fin (2 ^ width))) by
      simp only [eval_sampleCandidate, ProbComp.eval_map, ProbComp.eval_uniform, Nat.zero_add]
  rw [sampleSupport2, sampleSupportFrom, ProbComp.eval_map, hc,
    ProbComp.eval_pi_map, ProbComp.eval_pi_uniform, PMF.map_comp]
  rfl

end Cslib.Crypto.HQC
