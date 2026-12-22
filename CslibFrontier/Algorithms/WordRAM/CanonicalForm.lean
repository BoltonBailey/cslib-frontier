/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Foundations.BooleanAnalysis.Deg1CanonicalForm
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Algorithms.WordRAM.CountingSort
import CslibFrontier.Algorithms.WordRAM.Yates
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Fourier-Lexicographic Canonical Form on the Word RAM

Checked standard-basis word-RAM (`Cslib.WordRAM.Basis.standard`) implementation of O'Donnell's
`Õ(2^n)` canonical-form algorithm for Boolean functions with pairwise distinct degree-1 Fourier
coefficients [O'Donnell, Exercise 1.30(d)][ODonnell2014], running in `O((n + 1) · 2^n)`
instructions.

The pure canonical-permutation specification (`Cslib.BitString.DistinctDeg1`,
`deg1CanonicalPerm`, `deg1CanonicalFun`, uniqueness `existsUnique_max_deg1_perm`, and permutation
invariance `deg1CanonicalFun_eq_of_perm`) lives in
`CslibFrontier.Foundations.BooleanAnalysis.Deg1CanonicalForm`.

The algorithm operates on the flat truth-table input `I.encode = I.n :: truthTable I.f` (defined
on every Boolean-function instance `I`, with `DistinctDeg1 I.f` as a precondition of correctness)
in three unsigned passes without signed integers, floats, or bitwise primitives:

1. **Degree-1 agreement counts (`O(n · 2^n)`):** For each coordinate `i = 0, …, n - 1` with
   `step = 2^i`, scan all `k < 2^n`, test bit `i` via `(k / step) % 2`, and accumulate
   `agreeCount f i = #{x | f x = x i}`. Since
   `f̂({i}) = 1 - 2 · hammingDist f (parityOn {i}) / 2^n` and
   `2^n - agreeCount f i = hammingDist f (parityOn {i})`, sorting
   `(2^n - agreeCount f i, 2^i)` by ascending key orders coordinates by strictly decreasing
   `f̂({i})`.
2. **Stable linear counting sort (`O(2^n + n)`):** Call `Cslib.Algorithms.WordRAM.countingSortProg`
   on the `n` stride-2 records with key range `2^n + 1`, placing `weight[j] = 2^(π⁻¹(j))` at word
   `2 * j + 1` of the sorted block (here `π⁻¹` maps sorted output coordinates back to original
   coordinates).
3. **Truth-table permutation (`O(n · 2^n)`):** For each `x < 2^n`, decompose `x` in binary via
   `t % 2` and `t / 2` to assemble `y = ∑_j (bit_j(x) · weight[j]) = equivFin n (x ∘ π)`, and write
   `out[1 + x] := in[y]`.

The word-size predicate `I.FitsWidth w` is `8 * (2^n + n + 16) < 2^w`: `O(n + 1)` bits suffice
(for example `w = n + 8` always fits), and all larger widths are admitted.

## Main definitions

* `Cslib.Algorithms.WordRAM.CanonicalForm.truthTable`: `0`/`1`-encoded truth table of a Boolean
  function in `BitString.equivFin` order.
* `Cslib.Algorithms.WordRAM.CanonicalForm.Instance`: general Boolean function instance `(n, f)`,
  with unconditional `encode`, `wordBound`, `FitsWidth`, and `canonicalTable`.

## Main results

* `Cslib.Algorithms.WordRAM.CanonicalForm.exists_canonicalForm_program`: uniform width-blind
  deterministic standard-basis Word-RAM program (`Program .standard r`, `¬prog.ReadsWidth`,
  `prog.IsRandFree`) computing `I.canonicalTable` on input `I.encode` in
  `C * ((I.n + 1) * 2 ^ I.n)` instructions (`Program.ComputesListInTime`) for every instance with
  `DistinctDeg1 I.f` at every width `w` satisfying `I.FitsWidth w`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 1.30(d)
-/

namespace Cslib.Algorithms.WordRAM.CanonicalForm

open Cslib.Algorithms.WordRAM
open Cslib.Algorithms.WordRAM.Yates
open Cslib.BitString
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Finset

/-! ## Truth tables, degree-1 counts, and canonical-form uniqueness -/

public section

/-- `0`/`1`-encoded truth table of `f : BitString n → Bool` in `BitString.equivFin` order:
entry `k < 2^n` is `1` if `f ((BitString.equivFin n).symm k) = true` and `0` otherwise. -/
def truthTable {n : ℕ} (f : BitString n → Bool) : List ℕ :=
  List.ofFn fun k : Fin (2 ^ n) => if f ((BitString.equivFin n).symm k) then 1 else 0

/-- Evaluation formula for `truthTable`. -/
theorem truthTable_eq_ofFn {n : ℕ} (f : BitString n → Bool) :
    truthTable f =
      List.ofFn fun k : Fin (2 ^ n) => if f ((BitString.equivFin n).symm k) then 1 else 0 := by
  rfl

@[simp] theorem length_truthTable {n : ℕ} (f : BitString n → Bool) :
    (truthTable f).length = 2 ^ n := by
  simp [truthTable]

end

private def agreeCount {n : ℕ} (f : BitString n → Bool) (i : Fin n) : ℕ :=
  #{x : BitString n | f x = x i}

private theorem agreeCount_le {n : ℕ} (f : BitString n → Bool) (i : Fin n) :
    agreeCount f i ≤ 2 ^ n := by
  have h := Finset.card_le_univ (univ.filter fun x : BitString n => f x = x i)
  simpa [agreeCount] using h

private theorem sub_agreeCount_eq_hammingDist {n : ℕ} (f : BitString n → Bool) (i : Fin n) :
    2 ^ n - agreeCount f i = hammingDist f (parityOn {i}) := by
  have h := card_filter_eq_add_hammingDist f (parityOn {i})
  simp only [parityOn_singleton, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [agreeCount]
  omega

public section

/-- A Boolean function on `BitString n` [O'Donnell, Exercise 1.30(d)][ODonnell2014]. The flat
encoding `encode` and width envelope `FitsWidth` depend only on `(n, f)`; distinctness of degree-1
Fourier coefficients (`Cslib.BitString.DistinctDeg1 I.f`) is a precondition of correctness. -/
structure Instance where
  /-- Number of coordinates `n`. -/
  n : ℕ
  /-- Boolean function `f : BitString n → Bool`. -/
  f : BitString n → Bool

namespace Instance

/-- Flat Word-RAM input `I.n :: truthTable I.f`. -/
@[expose] def encode (I : Instance) : List ℕ :=
  I.n :: truthTable I.f

/-- Word-size envelope covering indices, addresses, counts, powers of 2, and counting-sort buffers.
`Fits w I.wordBound` is `8 * (2^n + n + 16) < 2^w`: `O(n + 1)` bits suffice (for example
`w = n + 8` always fits), and every larger width is admitted. -/
@[expose] def wordBound (I : Instance) : ℕ :=
  8 * (2 ^ I.n + I.n + 16)

/-- Width admissibility predicate for `Instance`: `8 * (2^n + n + 16) < 2^w`, admitting all
widths `w` large enough for `I.wordBound` (`O(n + 1)` bits suffice). -/
abbrev FitsWidth (I : Instance) (w : ℕ) : Prop :=
  Fits w I.wordBound

@[simp] theorem length_encode (I : Instance) : I.encode.length = 2 ^ I.n + 1 := by
  simp [encode]

/-- Every width satisfying `I.FitsWidth w` admits the flat input `I.encode`. -/
theorem inputFits (I : Instance) {w : ℕ} (hfit : I.FitsWidth w) : InputFits w I.encode := by
  have hpow2 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  unfold FitsWidth wordBound at hfit
  refine ⟨by simp only [length_encode]; fits, ?_⟩
  intro x hx
  simp only [encode, List.mem_cons, truthTable, List.mem_ofFn] at hx
  rcases hx with rfl | ⟨k, rfl⟩
  · fits
  · split_ifs <;> fits

/-- Expected Word-RAM output list: `truthTable (deg1CanonicalFun I.f)`. -/
noncomputable def canonicalTable (I : Instance) : List ℕ :=
  truthTable (deg1CanonicalFun I.f)

/-- Defining equation for `canonicalTable`. -/
theorem canonicalTable_eq (I : Instance) :
    I.canonicalTable = truthTable (deg1CanonicalFun I.f) := by
  rfl

end Instance

end

/-! ## Pure counting-sort and bit-permutation bridge -/

private def recRow {n : ℕ} (f : BitString n → Bool) (i : Fin n) : Fin 2 → ℕ :=
  ![2 ^ n - agreeCount f i, 2 ^ i.val]

private theorem recRow_key_lt {n : ℕ} (f : BitString n → Bool) {r : Fin 2 → ℕ}
    (hr : r ∈ List.ofFn (recRow f)) : r 0 < 2 ^ n + 1 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact Nat.lt_succ_of_le (Nat.sub_le (2 ^ n) (agreeCount f i))

private theorem sortedRows_length (I : Instance) :
    (countingSortPure (2 ^ I.n + 1) (fun r : Fin 2 → ℕ => r 0) (List.ofFn (recRow I.f))).length =
      I.n := by
  have hperm := countingSortPure_perm (2 ^ I.n + 1) (fun r : Fin 2 → ℕ => r 0)
    (List.ofFn (recRow I.f)) (fun _ => recRow_key_lt I.f)
  rw [hperm.length_eq, List.length_ofFn]

private theorem sortedRows_getElem_one (I : Instance) (hdist : DistinctDeg1 I.f) (j : Fin I.n) :
    ((countingSortPure (2 ^ I.n + 1) (fun r : Fin 2 → ℕ => r 0)
      (List.ofFn (recRow I.f)))[j.val]'(by rw [sortedRows_length]; exact j.isLt)) 1 =
      2 ^ ((deg1CanonicalPerm I.f).symm j).val := by
  let rows := List.ofFn (recRow I.f)
  let sorted := countingSortPure (2 ^ I.n + 1) (fun r : Fin 2 → ℕ => r 0) rows
  let target := List.ofFn (recRow I.f ∘ (deg1CanonicalPerm I.f).symm)
  have hperm_rows : sorted.Perm rows :=
    countingSortPure_perm (2 ^ I.n + 1) (fun r => r 0) rows (fun _ => recRow_key_lt I.f)
  have hperm : sorted.Perm target :=
    hperm_rows.trans (Equiv.Perm.ofFn_comp_perm (deg1CanonicalPerm I.f).symm (recRow I.f)).symm
  have hpair_s : sorted.Pairwise (fun a b => a 0 ≤ b 0) :=
    countingSortPure_pairwise_key (2 ^ I.n + 1) (fun r => r 0) rows
  have hpair_t : target.Pairwise (fun a b => a 0 ≤ b 0) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [target, List.length_ofFn] at ha hb
    simp only [target, List.getElem_ofFn, Function.comp_apply, recRow, Matrix.cons_val_zero,
      sub_agreeCount_eq_hammingDist]
    have hlt := deg1CanonicalPerm_strictAnti I.f hdist
      (show (⟨a, ha⟩ : Fin I.n) < ⟨b, hb⟩ from hab)
    have htr (k : Fin I.n) :
        fourierCoeff (fun x => signVal (I.f (x ∘ deg1CanonicalPerm I.f))) {k} =
          fourierCoeff (fun x => signVal (I.f x)) {(deg1CanonicalPerm I.f).symm k} := by
      simpa [Function.comp_def] using
        fourierCoeff_comp_arrowCongr (deg1CanonicalPerm I.f).symm
          (fun x : BitString I.n => signVal (I.f x)) {k}
    dsimp only at hlt
    rw [htr, htr, fourierCoeff_signVal_lt_iff] at hlt
    exact le_of_lt hlt
  have hsorted_eq : sorted = target := by
    refine hperm.eq_of_pairwise (fun x y hx hy hxy hyx => ?_) hpair_s hpair_t
    obtain ⟨i₁, rfl⟩ := List.mem_ofFn.mp (hperm_rows.mem_iff.mp hx)
    obtain ⟨i₂, rfl⟩ := List.mem_ofFn.mp (hperm_rows.mem_iff.mp (hperm.mem_iff.mpr hy))
    have hkey : hammingDist I.f (parityOn {i₁}) = hammingDist I.f (parityOn {i₂}) := by
      simp only [recRow, Matrix.cons_val_zero, sub_agreeCount_eq_hammingDist] at hxy hyx
      omega
    have hfc : fourierCoeff (fun x => signVal (I.f x)) {i₁} =
        fourierCoeff (fun x => signVal (I.f x)) {i₂} := by
      rw [fourierCoeff_signVal, fourierCoeff_signVal, hkey]
    rw [hdist hfc]
  have hget : sorted[j.val]'(by rw [sortedRows_length]; exact j.isLt) =
      target[j.val]'(by simp [target]) := by
    congr 1
  change (sorted[j.val]'(by rw [sortedRows_length]; exact j.isLt)) 1 =
    2 ^ ((deg1CanonicalPerm I.f).symm j).val
  rw [hget]
  simp [target, recRow]

private theorem equivFin_comp_perm {n : ℕ} (x : Fin (2 ^ n)) (π : Equiv.Perm (Fin n)) :
    (BitString.equivFin n (fun i : Fin n => (BitString.equivFin n).symm x (π i))).val =
      ∑ j : Fin n, if x.val.testBit j.val then 2 ^ (π.symm j).val else 0 := by
  rw [BitString.val_equivFin_eq_sum]
  refine Fintype.sum_equiv π
    (fun i => ((BitString.equivFin n).symm x (π i)).toNat * 2 ^ i.val)
    (fun j => if x.val.testBit j.val then 2 ^ (π.symm j).val else 0) fun i => ?_
  simp only [BitString.equivFin_symm_apply, Equiv.symm_apply_apply]
  cases x.val.testBit (π i).val <;> simp

private theorem bit_agree_val (b v : Bool) :
    let bb : ℕ := if b then 1 else 0
    let vv : ℕ := if v then 1 else 0
    bb * vv + (1 - bb) * (1 - vv) = if v = b then 1 else 0 := by
  cases b <;> cases v <;> decide

private theorem sum_bit_agree_eq_agreeCount {n : ℕ} (f : BitString n → Bool) (i : Fin n) :
    (∑ k : Fin (2 ^ n),
      let bb := (k.val / 2 ^ i.val) % 2
      let vv := if f ((BitString.equivFin n).symm k) then 1 else 0
      bb * vv + (1 - bb) * (1 - vv)) =
      agreeCount f i := by
  have hstep : ∀ k : Fin (2 ^ n),
      (let bb := (k.val / 2 ^ i.val) % 2
       let vv := if f ((BitString.equivFin n).symm k) then 1 else 0
       bb * vv + (1 - bb) * (1 - vv)) =
        if f ((BitString.equivFin n).symm k) = (BitString.equivFin n).symm k i then 1 else 0 := by
    intro k
    have hbb : (k.val / 2 ^ i.val) % 2 = if k.val.testBit i.val then 1 else 0 := by
      rw [← Nat.toNat_testBit]
      cases k.val.testBit i.val <;> rfl
    dsimp only
    rw [BitString.equivFin_symm_apply, hbb]
    exact bit_agree_val (k.val.testBit i.val) (f ((BitString.equivFin n).symm k))
  simp only [hstep]
  rw [Fintype.sum_equiv (BitString.equivFin n).symm
    (fun k => if f ((BitString.equivFin n).symm k) = (BitString.equivFin n).symm k i then 1 else 0)
    (fun x => if f x = x i then 1 else 0) (fun _ => rfl)]
  simp [agreeCount]

/-! ## `Memory.Prog` implementation and `Realizes .exact` certificates -/

private def countAgreeBody (x : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((inBase, step), k), acc) := x
  let v ← Memory.read (inBase + k)
  let bit := (k / step) % 2
  pure (acc + (bit * v + (1 - bit) * (1 - v)))

private abbrev CountAgreeBodySafe (w : ℕ) (x : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let (((inBase, step), k), acc) := x
  let v := s.mem (inBase + k)
  let bit := (k / step) % 2
  step ≠ 0 ∧ Fits w 2 ∧ Fits w (inBase + k) ∧ Fits w (acc + 1) ∧ v ≤ 1 ∧ bit ≤ 1

private theorem countAgreeBody_realizes :
    Realizes .exact countAgreeBody WordEncoding.encode WordEncoding.encode
      CountAgreeBodySafe (fun _ _ => 0) := by
  unfold countAgreeBody
  realize
  all_goals
    rcases d with ⟨⟨⟨inBase, step⟩, k⟩, acc⟩
    obtain ⟨hstep, h2, haddr, hacc, hv, hbit⟩ := h
    try dsimp only at *
    have hsum : (k / step) % 2 * s.mem (inBase + k) +
        (1 - (k / step) % 2) * (1 - s.mem (inBase + k)) ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit with hb | hb <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with hvv | hvv <;>
        simp [hb, hvv]
    first | exact hstep | exact h2 | exact haddr | exact hbit | exact hv | decide | fits

private structure BuildRecArgs where
  inBase : ℕ
  sz : ℕ
  recsBase : ℕ

private word_enc_structure encBuildRecArgs : BuildRecArgs where
  inBase : wordWords, sz : wordWords, recsBase : wordWords

private instance : WordEncoding BuildRecArgs := ⟨3, encBuildRecArgs⟩

private def buildRecStep (x : BuildRecArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (env, (i, step)) := x
  let acc ← forRangeFoldProg countAgreeBody (env.inBase, step) env.sz 0
  Memory.write (env.recsBase + 2 * i) (env.sz - acc)
  Memory.write (env.recsBase + 2 * i + 1) step
  pure (i + 1, step + step)

private abbrev BuildRecStepSafe (w : ℕ) (x : BuildRecArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (env, (i, step)) := x
  let acc := (Memory.spec 0).clientResult s
    (forRangeFoldProg countAgreeBody (env.inBase, step) env.sz 0)
  forRangeFoldSafe countAgreeBody CountAgreeBodySafe w (env.inBase, step) env.sz 0 s ∧
    Fits w 2 ∧ Fits w (env.recsBase + 2 * i + 1) ∧ Fits w (i + 1) ∧ Fits w (step + step) ∧
    acc ≤ env.sz

private theorem buildRecStep_realizes :
    Realizes .exact buildRecStep (appendWords encBuildRecArgs WordEncoding.encode)
      WordEncoding.encode BuildRecStepSafe (fun _ _ => 0) := by
  unfold buildRecStep
  realize [realizes_forRangeFoldProg countAgreeBody_realizes
    (fun _ _ => by prog_cost [countAgreeBody])]
  all_goals
    rcases d with ⟨env, ⟨i, step⟩⟩
    obtain ⟨hfold, _, hrec, hi, hstep, hacc⟩ := h
    dsimp only at *
    first | exact hfold | exact hrec | exact hi | exact hstep | exact hacc | fits

private def mapIdxBody (x : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((sortedBase, j), (t, y)) := x
  let wj ← Memory.read (sortedBase + 2 * j + 1)
  let bit := t % 2
  let t' := t / 2
  pure (t', y + bit * wj)

private abbrev MapIdxBodySafe (w : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((sortedBase, j), (t, y)) := x
  let wj := s.mem (sortedBase + 2 * j + 1)
  Fits w 2 ∧ Fits w (sortedBase + 2 * j + 1) ∧ Fits w (y + (t % 2) * wj)

private theorem mapIdxBody_realizes :
    Realizes .exact mapIdxBody WordEncoding.encode WordEncoding.encode
      MapIdxBodySafe (fun _ _ => 0) := by
  unfold mapIdxBody
  realize
  all_goals
    rcases d with ⟨⟨sortedBase, j⟩, ⟨t, y⟩⟩
    obtain ⟨h2, haddr, hy⟩ := h
    first | exact h2 | exact haddr | exact hy | decide

private structure PermuteArgs where
  inBase : ℕ
  n : ℕ
  sortedBase : ℕ
  outDataBase : ℕ

private word_enc_structure encPermuteArgs : PermuteArgs where
  inBase : wordWords, n : wordWords, sortedBase : wordWords, outDataBase : wordWords

private instance : WordEncoding PermuteArgs := ⟨4, encPermuteArgs⟩

private def permuteBody (x : PermuteArgs × ℕ) : Memory.Prog Unit := do
  let (env, k) := x
  let res ← forRangeFoldProg mapIdxBody env.sortedBase env.n (k, 0)
  let val ← Memory.read (env.inBase + res.2)
  Memory.write (env.outDataBase + k) val

private abbrev PermuteBodySafe (w : ℕ) (x : PermuteArgs × ℕ) (s : Memory.State) : Prop :=
  let (env, k) := x
  let res :=
    (Memory.spec 0).clientResult s (forRangeFoldProg mapIdxBody env.sortedBase env.n (k, 0))
  forRangeFoldSafe mapIdxBody MapIdxBodySafe w env.sortedBase env.n (k, 0) s ∧
    Fits w (env.inBase + res.2) ∧ Fits w (env.outDataBase + k)

private theorem permuteBody_realizes :
    Realizes .exact permuteBody WordEncoding.encode WordEncoding.encode
      PermuteBodySafe (fun _ _ => 0) := by
  unfold permuteBody
  realize [realizes_forRangeFoldProg mapIdxBody_realizes
    (fun _ _ => by prog_cost [mapIdxBody])]
  all_goals
    rcases d with ⟨env, k⟩
    obtain ⟨hfold, hin, hout⟩ := h
    first | exact hfold | exact hin | exact hout

private def canonicalFormProg (n : ℕ) : Memory.Prog ℕ := do
  let sz ← Yates.pow2Prog n
  let recs ← Memory.allocBlockDirty (2 * n)
  let _ ← iterate buildRecStep ⟨2, sz, recs.base⟩ n (0, 1)
  let sorted ← countingSortProg ⟨sz + 1, n, 2, 0, recs.base⟩
  let out ← Memory.allocBlockDirty (sz + 1)
  Memory.write out.base sz
  forRangeProg permuteBody ⟨2, n, sorted.base, out.base + 1⟩ sz
  pure out.base

private abbrev CanonicalFormSafe (w n : ℕ) (s : Memory.State) : Prop :=
  let sz := (Memory.spec 0).clientResult s (Yates.pow2Prog n)
  let s₁ := (Memory.spec 0).clientState s (Yates.pow2Prog n)
  let recs := (Memory.spec 0).clientResult s₁ (Memory.allocBlockDirty (2 * n))
  let s₂ := (Memory.spec 0).clientState s₁ (Memory.allocBlockDirty (2 * n))
  let s₃ := (Memory.spec 0).clientState s₂ (iterate buildRecStep ⟨2, sz, recs.base⟩ n (0, 1))
  let sorted := (Memory.spec 0).clientResult s₃ (countingSortProg ⟨sz + 1, n, 2, 0, recs.base⟩)
  let s₄ := (Memory.spec 0).clientState s₃ (countingSortProg ⟨sz + 1, n, 2, 0, recs.base⟩)
  let out := (Memory.spec 0).clientResult s₄ (Memory.allocBlockDirty (sz + 1))
  let s₅ := (Memory.spec 0).clientState s₄ (Memory.allocBlockDirty (sz + 1))
  let s₆ : Memory.State := ⟨Function.update s₅.mem out.base sz, s₅.frontier⟩
  Fits w 2 ∧ Fits w (2 * n) ∧ Fits w (sz + 1) ∧ Fits w (out.base + 1) ∧
    Yates.Pow2ProgSafe w n s ∧
    iterationSafe buildRecStep BuildRecStepSafe w ⟨2, sz, recs.base⟩ n (0, 1) s₂ ∧
    (0 < 2 ∧ recs.base + 2 * n ≤ s₃.frontier ∧
      Fits w (s₃.frontier + (sz + 1) + 2 * n) ∧
      ∀ i < n, s₃.mem (recs.base + 2 * i + 0) < sz + 1) ∧
    forRangeSafe permuteBody PermuteBodySafe w ⟨2, n, sorted.base, out.base + 1⟩ sz s₆

private theorem canonicalFormProg_realizes :
    Realizes .exact canonicalFormProg wordWords wordWords
      CanonicalFormSafe (fun n _ => 2 * n) := by
  unfold canonicalFormProg
  set_option realize.stageLoopEnv true in
  realize [Yates.pow2Prog_realizes, realizes_allocBlockDirty, buildRecStep_realizes,
    realizes_countingSortProg,
    realizes_forRangeProg permuteBody_realizes (fun _ _ => by prog_cost [permuteBody])]
  all_goals
    obtain ⟨h2, h2n, hsz1, hout1, hpow, hbuild, hcsort, hperm⟩ := h
    first
    | exact h2
    | exact h2n
    | exact hsz1
    | exact hout1
    | exact hpow
    | exact hbuild
    | exact hperm
    | fits
    | trivial
    | (obtain ⟨_, hfr_le, _, hlt⟩ := hcsort
       first
       | exact hfr_le
       | (intro i hi; simpa only [add_zero] using hlt i hi))
    | omega

/-! ## Framed triple specifications for all three passes -/

private theorem init_mem_spec (I : Instance) {w : ℕ} (hfit : I.FitsWidth w) :
    let s₀ := Memory.State.init I.encode
    Memory.WellFormed w s₀ ∧
      s₀.frontier = 2 ^ I.n + 2 ∧
      ∀ k : Fin (2 ^ I.n),
        s₀.mem (2 + k.val) = if I.f ((BitString.equivFin I.n).symm k) then 1 else 0 := by
  intro s₀
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hfr : s₀.frontier = 2 ^ I.n + 2 := by
    simp [s₀, Memory.State.init, Instance.length_encode]
  unfold Instance.FitsWidth Instance.wordBound at hfit
  have hwf : Memory.WellFormed w s₀ :=
    Memory.wellFormed_init (I.inputFits hfit) (by simp only [Instance.length_encode]; fits)
  refine ⟨hwf, hfr, fun k => ?_⟩
  have hidx : 2 + k.val = (k.val + 1) + 1 := by omega
  rw [hidx]
  change I.encode.getD (k.val + 1) 0 = _
  simp [Instance.encode, truthTable]

private theorem countAgree_spec (I : Instance) {w : ℕ} (hfit : I.FitsWidth w)
    (i : Fin I.n) (s : Memory.State)
    (hfr : 2 + 2 ^ I.n ≤ s.frontier)
    (htab : ∀ k : Fin (2 ^ I.n),
      s.mem (2 + k.val) = if I.f ((BitString.equivFin I.n).symm k) then 1 else 0) :
    forRangeFoldSafe countAgreeBody CountAgreeBodySafe w (2, 2 ^ i.val) (2 ^ I.n) 0 s ∧
      Memory.FramedTriple w s
        (forRangeFoldProg countAgreeBody (2, 2 ^ i.val) (2 ^ I.n) 0) (2 ^ I.n) ∅
        fun r t => r = agreeCount I.f i ∧ t = s := by
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  unfold Instance.FitsWidth Instance.wordBound at hfit
  let term : ℕ → ℕ := fun k =>
    if hk : k < 2 ^ I.n then
      let bit := (k / 2 ^ i.val) % 2
      let v := if I.f ((BitString.equivFin I.n).symm ⟨k, hk⟩) then 1 else 0
      bit * v + (1 - bit) * (1 - v)
    else 0
  have hterm_le : ∀ k, term k ≤ 1 := fun k => by
    by_cases hk : k < 2 ^ I.n
    · simp only [term, hk, ↓reduceDIte]
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i.val) with hb | hb <;>
        cases I.f ((BitString.equivFin I.n).symm ⟨k, hk⟩) <;>
        simp [hb]
    · simp only [term, hk, ↓reduceDIte]
      exact Nat.zero_le 1
  have hsum_le : ∀ m ≤ 2 ^ I.n, ∑ k ∈ Finset.range m, term k ≤ m := fun m _ =>
    (Finset.sum_le_sum fun k _ => hterm_le k).trans (by simp)
  obtain ⟨hsafe, hft⟩ := forRangeFoldProg_framed (body := countAgreeBody)
    (bodySafe := CountAgreeBodySafe) (w := w) (c := 1) (S := ∅)
    (env := (2, 2 ^ i.val)) (n := 2 ^ I.n) (init := 0) (s := s)
    (Q := fun r t => r = agreeCount I.f i ∧ t = s)
    (fun m acc t => acc = ∑ k ∈ Finset.range m, term k ∧ t = s)
    ⟨by simp, rfl⟩
    (fun k hk acc t ⟨hacc, ht⟩ _ => by
      subst hacc t
      have hread := htab ⟨k, hk⟩
      have hacc_le := hsum_le k hk.le
      refine ⟨⟨Nat.ne_of_gt (Nat.two_pow_pos i.val), by fits, by fits, by fits,
        by rw [hread]; split_ifs <;> omega,
        Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))⟩, ?_⟩
      unfold countAgreeBody
      framed_triple
      refine ⟨?_, rfl⟩
      rw [Finset.sum_range_succ, hread]
      simp [term, hk])
    (fun acc t ⟨hacc, ht⟩ _ => by
      refine ⟨?_, ht⟩
      rw [hacc, ← Fin.sum_univ_eq_sum_range]
      simpa [term] using sum_bit_agree_eq_agreeCount I.f i)
  exact ⟨hsafe, hft.mono (by simp) fun _ _ => id⟩

private theorem buildRecLoop_spec (I : Instance) {w : ℕ} (hfit : I.FitsWidth w)
    (recsBase : ℕ) (s₀ : Memory.State)
    (hwf₀ : Memory.WellFormed w s₀)
    (hfr_in : 2 + 2 ^ I.n ≤ recsBase)
    (hfr_recs : recsBase + 2 * I.n ≤ s₀.frontier)
    (hfit_recs : Fits w (recsBase + 2 * I.n))
    (htab : ∀ k : Fin (2 ^ I.n),
      s₀.mem (2 + k.val) = if I.f ((BitString.equivFin I.n).symm k) then 1 else 0) :
    iterationSafe buildRecStep BuildRecStepSafe w ⟨2, 2 ^ I.n, recsBase⟩ I.n (0, 1) s₀ ∧
      Memory.FramedTriple w s₀
        (iterate buildRecStep ⟨2, 2 ^ I.n, recsBase⟩ I.n (0, 1))
        (I.n * 2 ^ I.n + 2 * I.n) (Set.Ico recsBase (recsBase + 2 * I.n))
        fun _ t =>
          t.frontier = s₀.frontier ∧
          Memory.WellFormed w t ∧
          HoldsRecords 2 recsBase (List.ofFn (recRow I.f)) t.mem := by
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hfitW : Fits w (8 * (2 ^ I.n + I.n + 16)) := hfit
  let inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun m st t =>
    st = (m, 2 ^ m) ∧
    t.frontier = s₀.frontier ∧
    Memory.WellFormed w t ∧
    ∀ j < m, ∀ hj : j < I.n,
      t.mem (recsBase + 2 * j) = 2 ^ I.n - agreeCount I.f ⟨j, hj⟩ ∧
      t.mem (recsBase + 2 * j + 1) = 2 ^ j
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (body := buildRecStep)
    (safe := BuildRecStepSafe) (w := w) (s := s₀) (c := 2 ^ I.n + 2)
    (S := Set.Ico recsBase (recsBase + 2 * I.n)) (d := ⟨2, 2 ^ I.n, recsBase⟩)
    (n := I.n) (a₀ := (0, 1))
    (Q := fun _ t =>
      t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        HoldsRecords 2 recsBase (List.ofFn (recRow I.f)) t.mem)
    inv ⟨rfl, rfl, hwf₀, fun _ hj => by omega⟩
    (fun m hm st t ⟨hst, hfr, hwf, hprev⟩ hmod => by
      subst hst
      have htab_t : ∀ k : Fin (2 ^ I.n),
          t.mem (2 + k.val) = if I.f ((BitString.equivFin I.n).symm k) then 1 else 0 := fun k =>
        (hmod.2 (2 + k.val) (by omega) (by simp only [Set.mem_Ico]; omega)).trans (htab k)
      obtain ⟨hca_safe, hca_ft⟩ := countAgree_spec I hfit ⟨m, hm⟩ t (by omega) htab_t
      obtain ⟨_, t', hr₀, _, hca_eq, _, ⟨rfl, ht'⟩⟩ := hca_ft.exists_eq
      rw [ht'] at hca_eq
      have hstep_le : 2 ^ m + 2 ^ m ≤ 2 ^ I.n := by
        rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hm
      refine ⟨⟨hca_safe, by fits, by dsimp only; fits, by fits, by fits,
        hr₀.symm ▸ agreeCount_le I.f ⟨m, hm⟩⟩, ?_⟩
      unfold buildRecStep
      refine (Memory.FramedTriple.call (c₂ := 2) hca_eq (Set.empty_subset _) ?_).mono
        (by omega) fun _ _ => id
      rintro r₁ t₁ ⟨hr₁, ht₁⟩ _
      rw [hr₁, ht₁]
      have hwf₁ : Memory.WellFormed w
          ⟨Function.update t.mem (recsBase + 2 * m) (2 ^ I.n - agreeCount I.f ⟨m, hm⟩),
           t.frontier⟩ :=
        hwf.step (o := .write (recsBase + 2 * m) (2 ^ I.n - agreeCount I.f ⟨m, hm⟩))
          ⟨by rw [hfr]; omega, by fits⟩
      have hwf₂ : Memory.WellFormed w
          ⟨Function.update
            (Function.update t.mem (recsBase + 2 * m) (2 ^ I.n - agreeCount I.f ⟨m, hm⟩))
            (recsBase + 2 * m + 1) (2 ^ m), t.frontier⟩ :=
        hwf₁.step (o := .write (recsBase + 2 * m + 1) (2 ^ m))
          ⟨by rw [hfr]; omega, by fits⟩
      have hfr_m0 : recsBase + 2 * m < t.frontier := by rw [hfr]; omega
      have hfr_m1 : recsBase + 2 * m + 1 < t.frontier := by rw [hfr]; omega
      framed_triple
      refine ⟨by rw [pow_succ', two_mul], hfr, hwf₂, fun j hj hjn => ?_⟩
      by_cases hjm : j = m
      · subst hjm
        exact ⟨by update_simp, by update_simp⟩
      · exact ⟨by update_simp using (hprev j (by omega) hjn).1,
          by update_simp using (hprev j (by omega) hjn).2⟩)
    (fun _ t ⟨_, hfr, hwf, hprev⟩ _ => by
      refine ⟨hfr, hwf, fun j hj c => ?_⟩
      simp only [List.length_ofFn] at hj
      obtain ⟨h0, h1⟩ := hprev j hj hj
      fin_cases c
      · simpa [recRow] using h0
      · simpa [recRow] using h1)
  exact ⟨hsafe, hft.mono (by ring_nf; omega) fun _ _ => id⟩

private theorem mapIdx_spec (I : Instance) {w : ℕ} (hfit : I.FitsWidth w)
    (sortedBase : ℕ) (x : Fin (2 ^ I.n)) (s : Memory.State)
    (hfr : sortedBase + 2 * I.n ≤ s.frontier)
    (hfit_s : Fits w (sortedBase + 2 * I.n))
    (hweights : ∀ j : Fin I.n,
      s.mem (sortedBase + 2 * j.val + 1) = 2 ^ ((deg1CanonicalPerm I.f).symm j).val) :
    forRangeFoldSafe mapIdxBody MapIdxBodySafe w sortedBase I.n (x.val, 0) s ∧
      Memory.FramedTriple w s (forRangeFoldProg mapIdxBody sortedBase I.n (x.val, 0)) I.n ∅
        fun r t =>
          r.2 = (BitString.equivFin I.n
            (fun i : Fin I.n => (BitString.equivFin I.n).symm x (deg1CanonicalPerm I.f i))).val ∧
          t = s := by
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  unfold Instance.FitsWidth Instance.wordBound at hfit
  let partSum : ℕ → ℕ := fun m =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin I.n => j.val < m),
      if x.val.testBit j.val then 2 ^ ((deg1CanonicalPerm I.f).symm j).val else 0
  have hpart_le : ∀ m, partSum m < 2 ^ I.n := fun m =>
    calc partSum m
        ≤ ∑ j : Fin I.n,
            if x.val.testBit j.val then 2 ^ ((deg1CanonicalPerm I.f).symm j).val else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = (BitString.equivFin I.n
            (fun i : Fin I.n => (BitString.equivFin I.n).symm x (deg1CanonicalPerm I.f i))).val :=
          (equivFin_comp_perm x (deg1CanonicalPerm I.f)).symm
      _ < 2 ^ I.n := (BitString.equivFin I.n _).isLt
  obtain ⟨hsafe, hft⟩ := forRangeFoldProg_framed (body := mapIdxBody) (bodySafe := MapIdxBodySafe)
    (w := w) (c := 1) (S := ∅) (env := sortedBase) (n := I.n) (init := (x.val, 0)) (s := s)
    (Q := fun r t =>
      r.2 = (BitString.equivFin I.n
        (fun i : Fin I.n => (BitString.equivFin I.n).symm x (deg1CanonicalPerm I.f i))).val ∧
        t = s)
    (fun m acc t => acc = (x.val / 2 ^ m, partSum m) ∧ t = s)
    ⟨by simp [partSum], rfl⟩
    (fun j hj acc t ⟨hacc, ht⟩ _ => by
      subst hacc t
      have hread := hweights ⟨j, hj⟩
      have hbit : (x.val / 2 ^ j) % 2 = if x.val.testBit j then 1 else 0 := by
        rw [← Nat.toNat_testBit]
        cases x.val.testBit j <;> rfl
      have hpart_succ : partSum (j + 1) =
          partSum j + (if x.val.testBit j then 1 else 0) *
            2 ^ ((deg1CanonicalPerm I.f).symm ⟨j, hj⟩).val := by
        dsimp only [partSum]
        have hfilt : (univ.filter fun u : Fin I.n => u.val < j + 1) =
            insert ⟨j, hj⟩ (univ.filter fun u : Fin I.n => u.val < j) := by
          ext u
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp)]
        split_ifs <;> simp [Nat.add_comm]
      have hlt_next := hpart_le (j + 1)
      refine ⟨⟨by fits, by fits, by rw [hread, hbit, ← hpart_succ]; fits⟩, ?_⟩
      unfold mapIdxBody
      framed_triple
      refine ⟨Prod.ext ?_ ?_, rfl⟩
      · rw [Nat.div_div_eq_div_mul, ← pow_succ]
      · rw [hread, hbit, ← hpart_succ])
    (fun acc t ⟨hacc, ht⟩ _ => by
      refine ⟨?_, ht⟩
      rw [hacc]
      have hall : partSum I.n =
          ∑ j : Fin I.n,
            if x.val.testBit j.val then 2 ^ ((deg1CanonicalPerm I.f).symm j).val else 0 := by
        dsimp only [partSum]
        have hfilt : (univ.filter fun j : Fin I.n => j.val < I.n) = univ := by
          ext j
          simp
        rw [hfilt]
      rw [hall, ← equivFin_comp_perm x (deg1CanonicalPerm I.f)])
  exact ⟨hsafe, hft.mono (by simp) fun _ _ => id⟩

private theorem permuteLoop_spec (I : Instance) {w : ℕ} (hfit : I.FitsWidth w)
    (sortedBase outBase : ℕ) (s₀ : Memory.State)
    (hfr_in : 2 + 2 ^ I.n ≤ outBase)
    (hfr_sort : sortedBase + 2 * I.n ≤ outBase)
    (hfr_out : outBase + 1 + 2 ^ I.n ≤ s₀.frontier)
    (hfit_sort : Fits w (sortedBase + 2 * I.n))
    (hfit_out : Fits w (outBase + 1 + 2 ^ I.n))
    (htab : ∀ k : Fin (2 ^ I.n),
      s₀.mem (2 + k.val) = if I.f ((BitString.equivFin I.n).symm k) then 1 else 0)
    (hweights : ∀ j : Fin I.n,
      s₀.mem (sortedBase + 2 * j.val + 1) = 2 ^ ((deg1CanonicalPerm I.f).symm j).val)
    (hout_len : s₀.mem outBase = 2 ^ I.n) :
    forRangeSafe permuteBody PermuteBodySafe w ⟨2, I.n, sortedBase, outBase + 1⟩ (2 ^ I.n) s₀ ∧
      Memory.FramedTriple w s₀
        (forRangeProg permuteBody ⟨2, I.n, sortedBase, outBase + 1⟩ (2 ^ I.n))
        (I.n * 2 ^ I.n + 2 * 2 ^ I.n) (Set.Ico (outBase + 1) (outBase + 1 + 2 ^ I.n))
        fun () t =>
          outputList t.mem outBase = I.canonicalTable ∧
            Fits w (outBase + I.canonicalTable.length) := by
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hfitW : Fits w (8 * (2 ^ I.n + I.n + 16)) := hfit
  let inv : ℕ → Memory.State → Prop := fun m t =>
    t.frontier = s₀.frontier ∧
    ∀ k < m, ∀ hk : k < 2 ^ I.n,
      t.mem (outBase + 1 + k) =
        if deg1CanonicalFun I.f ((BitString.equivFin I.n).symm ⟨k, hk⟩) then 1 else 0
  obtain ⟨hsafe, hft⟩ := forRangeProg_framed (body := permuteBody) (bodySafe := PermuteBodySafe)
    (w := w) (c := I.n + 2) (S := Set.Ico (outBase + 1) (outBase + 1 + 2 ^ I.n))
    (env := ⟨2, I.n, sortedBase, outBase + 1⟩) (n := 2 ^ I.n) (s := s₀)
    (Q := fun t =>
      outputList t.mem outBase = I.canonicalTable ∧ Fits w (outBase + I.canonicalTable.length))
    inv ⟨rfl, fun _ hk => by omega⟩
    (fun k hk t ⟨hfr, hprev⟩ hmod => by
      have hwt_t : ∀ j : Fin I.n,
          t.mem (sortedBase + 2 * j.val + 1) = 2 ^ ((deg1CanonicalPerm I.f).symm j).val := fun j =>
        (hmod.2 (sortedBase + 2 * j.val + 1) (by omega)
          (by simp only [Set.mem_Ico]; omega)).trans (hweights j)
      have htab_t : ∀ u : Fin (2 ^ I.n),
          t.mem (2 + u.val) = if I.f ((BitString.equivFin I.n).symm u) then 1 else 0 := fun u =>
        (hmod.2 (2 + u.val) (by omega) (by simp only [Set.mem_Ico]; omega)).trans (htab u)
      obtain ⟨hmi_safe, hmi_ft⟩ :=
        mapIdx_spec I hfit sortedBase ⟨k, hk⟩ t (by omega) hfit_sort hwt_t
      let yFin : Fin (2 ^ I.n) := BitString.equivFin I.n
        (fun i : Fin I.n => (BitString.equivFin I.n).symm ⟨k, hk⟩ (deg1CanonicalPerm I.f i))
      obtain ⟨r₀, t', hr₀, _, hmi_eq, _, ⟨hr₀_val, ht'⟩⟩ := hmi_ft.exists_eq
      rw [ht'] at hmi_eq
      refine ⟨⟨hmi_safe,
        by dsimp only; rw [hr₀, hr₀_val]; have := yFin.isLt; fits,
        by dsimp only; fits⟩, ?_⟩
      unfold permuteBody
      refine (Memory.FramedTriple.call (c₂ := 2) hmi_eq (Set.empty_subset _) ?_).mono
        (by omega) fun _ _ => id
      rintro r₁ t₁ ⟨hr₁, ht₁⟩ _
      rw [hr₁, ht₁]
      have hread : t.mem (2 + r₀.2) =
          if deg1CanonicalFun I.f ((BitString.equivFin I.n).symm ⟨k, hk⟩) then 1 else 0 := by
        rw [hr₀_val, htab_t yFin]
        simp only [yFin, Equiv.symm_apply_apply, deg1CanonicalFun_apply, Function.comp_def]
      have hval_fit : Fits w (t.mem (2 + r₀.2)) := by
        rw [hread]
        split_ifs <;> fits
      have hread_lt : 2 + r₀.2 < t.frontier := by rw [hr₀_val, hfr]; have := yFin.isLt; omega
      have hwrite_lt : outBase + 1 + k < t.frontier := by rw [hfr]; omega
      framed_triple
      refine ⟨hfr, fun m hm hmn => ?_⟩
      dsimp only
      by_cases hmk : m = k
      · subst hmk
        simp [hread]
      · rw [Function.update_of_ne (by omega : outBase + 1 + m ≠ outBase + 1 + k)]
        exact hprev m (by omega) hmn)
    (fun t ⟨_, hprev⟩ hmod => by
      have hlen_t : t.mem outBase = 2 ^ I.n :=
        (hmod.2 outBase (by omega) (by simp only [Set.mem_Ico]; omega)).trans hout_len
      refine ⟨outputList_eq_iff.2 ⟨by simpa [Instance.canonicalTable] using hlen_t, fun k => ?_⟩,
        by simp only [Instance.canonicalTable, length_truthTable]; fits⟩
      have hk : k.val < 2 ^ I.n := by simpa [Instance.canonicalTable] using k.isLt
      change t.mem (outBase + 1 + k.val) = (List.ofFn fun u : Fin (2 ^ I.n) =>
        if deg1CanonicalFun I.f ((BitString.equivFin I.n).symm u) then 1 else 0)[k.val]'(by
          simp [hk])
      rw [List.getElem_ofFn]
      exact hprev k.val hk hk)
  exact ⟨hsafe, hft.mono (by ring_nf; omega) fun _ _ => id⟩

private theorem canonicalFormProg_spec (I : Instance) (hdist : DistinctDeg1 I.f) {w : ℕ}
    (hfit : I.FitsWidth w) :
    let s₀ := Memory.State.init I.encode
    CanonicalFormSafe w I.n s₀ ∧
      Memory.FramedTriple w s₀ (canonicalFormProg I.n)
        (2 * (I.n * 2 ^ I.n) + 5 * 2 ^ I.n + 12 * I.n + 8) {x | 1 ≤ x}
        fun r t =>
          outputList t.mem r = I.canonicalTable ∧ Fits w (r + I.canonicalTable.length) := by
  intro s₀
  have hpow : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hfitW : Fits w (8 * (2 ^ I.n + I.n + 16)) := hfit
  obtain ⟨hwf₀, hfr₀, htab₀⟩ := init_mem_spec I hfit
  have hfr₀ : s₀.frontier = 2 ^ I.n + 2 := hfr₀
  obtain ⟨hpow_safe, hpow_ft⟩ := Yates.pow2Prog_spec (w := w) I.n s₀ (by fits)
  obtain ⟨_, _, hpow_res, hpow_st, hpow_eq, _, ⟨rfl, rfl⟩⟩ := hpow_ft.exists_eq
  let s₂ : Memory.State := ⟨s₀.mem, s₀.frontier + 2 * I.n⟩
  have hfit_a1 : Fits w (s₀.frontier + 2 * I.n) := by fits
  have hwf₂ : Memory.WellFormed w s₂ := hwf₀.step (o := .allocDirty (2 * I.n)) hfit_a1
  have hs₂_fr : s₂.frontier = 2 ^ I.n + 2 + 2 * I.n := by
    change s₀.frontier + 2 * I.n = 2 ^ I.n + 2 + 2 * I.n
    omega
  obtain ⟨hbr_safe, hbr_ft⟩ := buildRecLoop_spec I hfit s₀.frontier s₂ hwf₂
    (by omega) (by omega) (by fits) htab₀
  obtain ⟨_, s₃, _, hs₃_st, hbr_eq, hbr_mod, ⟨hs₃_fr', hwf₃, hrows₃⟩⟩ := hbr_ft.exists_eq
  have hs₃_fr : s₃.frontier = 2 ^ I.n + 2 + 2 * I.n := hs₃_fr'.trans hs₂_fr
  have hkeys₃ : ∀ i < I.n, s₃.mem (s₀.frontier + 2 * i + 0) < 2 ^ I.n + 1 := fun i hi => by
    have h0 := hrows₃ i (by simpa using hi) 0
    simp only [Fin.val_zero, List.getElem_ofFn, recRow, Matrix.cons_val_zero] at h0
    rw [h0]
    exact Nat.lt_succ_of_le (Nat.sub_le (2 ^ I.n) (agreeCount I.f ⟨i, hi⟩))
  have hcs_ft := countingSortProg_spec (w := w) (numKeys := 2 ^ I.n + 1) (stride := 2)
    (keyOff := 0) (inBase := s₀.frontier) hwf₃ hrows₃
    (by rw [List.length_ofFn]; omega) (by decide) (fun _ => recRow_key_lt I.f)
    (by rw [List.length_ofFn]; fits)
  simp only [List.length_ofFn] at hcs_ft
  obtain ⟨sorted, s₄, hsorted_res, hs₄_st, hcs_eq, hcs_mod,
    ⟨hsorted_eq, _, hs₄_fr', _, hsorted_rows⟩⟩ := hcs_ft.exists_eq
  have hs₄_fr : s₄.frontier = 2 * 2 ^ I.n + 3 + 4 * I.n := by omega
  have hsb : sorted.base = s₃.frontier + (2 ^ I.n + 1) := congrArg Block.base hsorted_eq
  have hfit_a2 : Fits w (s₄.frontier + (2 ^ I.n + 1)) := by fits
  let s₆ : Memory.State :=
    ⟨Function.update s₄.mem s₄.frontier (2 ^ I.n), s₄.frontier + (2 ^ I.n + 1)⟩
  obtain ⟨hp_safe, hp_ft⟩ := permuteLoop_spec I hfit sorted.base s₄.frontier s₆
    (by omega) (by omega) (show s₄.frontier + 1 + 2 ^ I.n ≤ s₄.frontier + (2 ^ I.n + 1) by omega)
    (by fits) (by fits)
    (fun k => by
      have hk := k.isLt
      have ht3 := (hbr_mod.2 (2 + k.val) (by omega)
        (fun h => by have := h.1; omega)).trans (htab₀ k)
      have ht4 := (hcs_mod.2 (2 + k.val) (by omega) (by simp)).trans ht3
      change Function.update s₄.mem s₄.frontier (2 ^ I.n) (2 + k.val) = _
      rw [Function.update_of_ne (by omega)]
      exact ht4)
    (fun j => by
      have hj := j.isLt
      have hlen_s :
          (countingSortPure (2 ^ I.n + 1) (fun r : Fin 2 → ℕ => r ⟨0, by decide⟩)
            (List.ofFn (recRow I.f))).length = I.n := sortedRows_length I
      have hw4 := (hsorted_rows j.val (by omega) 1).trans (sortedRows_getElem_one I hdist j)
      change Function.update s₄.mem s₄.frontier (2 ^ I.n) (sorted.base + 2 * j.val + 1) = _
      rw [Function.update_of_ne (by omega)]
      simpa only [Fin.val_one] using hw4)
    (by simp [s₆])
  obtain ⟨_, s₇, _, _, hp_eq, _, hp_post⟩ := hp_ft.exists_eq
  have ha1_res : (Memory.spec 0).clientResult s₀ (Memory.allocBlockDirty (2 * I.n)) =
      ⟨s₀.frontier, 2 * I.n⟩ := rfl
  have ha1_st : (Memory.spec 0).clientState s₀ (Memory.allocBlockDirty (2 * I.n)) = s₂ := rfl
  have ha2_res : (Memory.spec 0).clientResult s₄ (Memory.allocBlockDirty (2 ^ I.n + 1)) =
      ⟨s₄.frontier, 2 ^ I.n + 1⟩ := rfl
  have ha2_st : (Memory.spec 0).clientState s₄ (Memory.allocBlockDirty (2 ^ I.n + 1)) =
      ⟨s₄.mem, s₄.frontier + (2 ^ I.n + 1)⟩ := rfl
  have hsafe : CanonicalFormSafe w I.n s₀ := by
    simp only [CanonicalFormSafe, hpow_res, hpow_st, ha1_res, ha1_st, hs₃_st, hsorted_res, hs₄_st,
      ha2_res, ha2_st]
    exact ⟨by fits, by fits, by fits, by fits, hpow_safe, hbr_safe,
      ⟨by decide, by omega, by fits, hkeys₃⟩, hp_safe⟩
  refine ⟨hsafe, ?_⟩
  have hfit_pow : Fits w (2 ^ I.n) := by fits
  unfold canonicalFormProg
  framed_walk
  · exact hp_post

/-! ## Public Word-RAM theorem -/

public section

/-- **O'Donnell Exercise 1.30(d) on the standard-basis Word RAM (`O((n + 1) · 2^n)`).**
There is a uniform width-blind deterministic standard-basis program (`Program .standard r`,
`¬prog.ReadsWidth`, `prog.IsRandFree`) that, given the flat truth-table encoding
`I.encode = I.n :: truthTable I.f` of any Boolean-function instance `I` with pairwise distinct
degree-1 Fourier coefficients (`DistinctDeg1 I.f`), computes the truth table `I.canonicalTable` of
its canonical form `deg1CanonicalFun I.f` in at most `C * ((I.n + 1) * 2 ^ I.n)` instructions
(`Program.ComputesListInTime`) at every word width `w` satisfying `I.FitsWidth w` (`O(n + 1)` bits
suffice, and every larger width is admitted). -/
theorem exists_canonicalForm_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => I.encode) (fun I _ => C * ((I.n + 1) * 2 ^ I.n))
        (fun I w => DistinctDeg1 I.f ∧ I.FitsWidth w) Instance.canonicalTable := by
  obtain ⟨r, C₁, pc, prog₀, hnw₀, frontier, _, he⟩ :=
    canonicalFormProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, 20 * C₁ + 1, stripRand prog₀, not_readsWidth_stripRand hnw₀,
    isRandFree_stripRand prog₀, fun I w ⟨hdist, hfw⟩ hin_fits => ?_⟩
  have hs := canonicalFormProg_spec I hdist hfw
  have hfit_len : Fits w (I.encode.length + 1) := by
    have := Nat.one_le_two_pow (n := I.n)
    unfold Instance.FitsWidth Instance.wordBound at hfw
    simp only [Instance.length_encode]
    fits
  obtain ⟨y, m, hruns, hhalt, hmem, _, hsteps⟩ :=
    he w I.n I.encode
      (by rintro ⟨_ | _, hj⟩; exacts [rfl, by omega])
      (by simp [Instance.encode]) hfit_len hin_fits hs.1 hs.2.validHistory
  dsimp only [wordWords] at hhalt
  have hymem : y.mem = ((Memory.spec w).clientState (Memory.State.init I.encode)
      (canonicalFormProg I.n)).mem := congrArg Memory.State.mem hmem
  refine ⟨m + 1, ⟨⟨pc, y⟩, m, _, runs_stripRand hruns, step_stripRand_of_halt hhalt,
    hymem ▸ hs.2.post.1, hs.2.post.2, rfl⟩, ?_⟩
  have hmc := (framedTriple_iff_realization.mp hs.2).2.1
  have hpow1 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hn_le : I.n ≤ I.n * 2 ^ I.n := Nat.le_mul_of_pos_right _ hpow1
  have hpos : 1 ≤ (I.n + 1) * 2 ^ I.n := by nlinarith
  have hbudget :
      memoryCost (canonicalFormProg I.n) (Memory.State.init I.encode) + 2 * I.n + 1 ≤
        20 * ((I.n + 1) * 2 ^ I.n) := by
    nlinarith [hmc, hpow1, hn_le]
  have hmul :
      C₁ * (memoryCost (canonicalFormProg I.n) (Memory.State.init I.encode) + 2 * I.n + 1) ≤
        C₁ * (20 * ((I.n + 1) * 2 ^ I.n)) :=
    Nat.mul_le_mul_left C₁ hbudget
  have hring : C₁ * (20 * ((I.n + 1) * 2 ^ I.n)) + (I.n + 1) * 2 ^ I.n =
      (20 * C₁ + 1) * ((I.n + 1) * 2 ^ I.n) := by ring
  linarith only [hsteps, hmul, hpos, hring]

end

end Cslib.Algorithms.WordRAM.CanonicalForm
