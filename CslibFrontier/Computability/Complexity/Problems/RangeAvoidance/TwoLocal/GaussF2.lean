/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Zero-Growth Augmented `𝔽₂` Gaussian Elimination

Formalizes `𝔽₂` Boolean list dot products (`xorDot`) and zero-growth augmented Gaussian elimination
(`AugRow`, `augStep`, `initAugRows`, `findLinDep`) finding a nonzero left kernel vector `λ`
(`λᵀ A = 0`) for any `m × n` Boolean matrix with `n < m` (builds independently of `Cone` and
`QuadLock`).

## Main definitions

* `Cslib.Complexity.xorDot`: `𝔽₂` dot product of two Boolean lists.
* `Cslib.Complexity.AugRow`, `encAugRow`: augmented elimination row and structure encoding.
* `Cslib.Complexity.augClear`, `augStep`, `initAugRows`, `findLinDep`: column-elimination step,
  initialization, and nonzero left-kernel extractor.

## Main results

* `Cslib.Complexity.xorDot_comm`, `xorDot_xor_left`, `xorDot_eq_of_all_false`,
  `xorDot_eq_of_single_nonzero`: `𝔽₂` linearity and single-nonzero extraction for `xorDot`.
* `Cslib.Complexity.length_encList_encAugRow_step_le`: `augStep` never increases encoded length.
* `Cslib.Complexity.findLinDep_spec`: for `n < m`, `findLinDep` returns a nonzero left kernel
  vector of length `m`.

## References

* [V. Guruswami, X. Lyu, X. Wang, *Range Avoidance for Low-Depth Circuits and Connections to
  Pseudorandomness*][GuruswamiLyuWang2022]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### `𝔽₂` dot product on Boolean lists -/

/-- Dot product over `𝔽₂` of two Boolean lists. -/
@[expose] def xorDot : List Bool → List Bool → Bool
  | b :: bs, x :: xs => xor (b && x) (xorDot bs xs)
  | _, _ => false

/-- `xorDot` is commutative. -/
theorem xorDot_comm (v w : List Bool) : xorDot v w = xorDot w v := by
  match v, w with
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: as, b :: bs => simp [xorDot, Bool.and_comm, xorDot_comm as bs]

/-- Left linearity of `xorDot` with respect to pointwise `Bool.xor`. -/
theorem xorDot_xor_left {v w : List Bool} (h : v.length = w.length) (x : List Bool) :
    xorDot (v.zipWith Bool.xor w) x = xor (xorDot v x) (xorDot w x) := by
  match v, w, x with
  | [], [], _ | _ :: _, _ :: _, [] => rfl
  | [], _ :: _, _ | _ :: _, [], _ => simp at h
  | b :: bs, c :: cs, a :: xs =>
    simp only [List.zipWith_cons_cons, xorDot, xorDot_xor_left (by simpa using h)]
    grind

/-- If every entry of `v` is `false`, then `xorDot v x = false`. -/
theorem xorDot_eq_of_all_false {v : List Bool} (hv : ∀ b ∈ v, b = false) (x : List Bool) :
    xorDot v x = false := by
  match v, x with
  | [], _ | _ :: _, [] => rfl
  | b :: bs, a :: xs =>
    rw [xorDot, hv b List.mem_cons_self, Bool.false_and, Bool.false_xor]
    exact xorDot_eq_of_all_false (fun c hc => hv c (List.mem_cons_of_mem b hc)) xs

/-- If `l₁` vanishes at every index other than `k < l₁.length` and `l₁.length = l₂.length`, then
`xorDot l₁ l₂ = l₁.getD k false && l₂.getD k false`. -/
theorem xorDot_eq_of_single_nonzero {l₁ l₂ : List Bool} {k : ℕ}
    (hlen : l₁.length = l₂.length) (hk : k < l₁.length)
    (hother : ∀ r < l₁.length, r ≠ k → l₁.getD r false = false) :
    xorDot l₁ l₂ = (l₁.getD k false && l₂.getD k false) := by
  match l₁, l₂, k with
  | [], _, _ | _ :: _, [], _ => simp at hk hlen
  | a :: as, b :: bs, 0 =>
    have has : ∀ c ∈ as, c = false := fun c hc => by
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
      simpa only [List.getD_cons_succ, List.getD_eq_getElem _ _ hr] using
        hother (r + 1) (Nat.succ_lt_succ hr) (by omega)
    simp [xorDot, xorDot_eq_of_all_false has bs]
  | a :: as, b :: bs, k + 1 =>
    have ha : a = false := by simpa using hother 0 (Nat.zero_lt_succ _) (by omega)
    have ih := xorDot_eq_of_single_nonzero (l₁ := as) (l₂ := bs) (k := k)
      (by simpa using hlen) (by simpa using hk) fun r hr hrk => by
        simpa using hother (r + 1) (Nat.succ_lt_succ hr) (by omega)
    simp [xorDot, ha, ih]

/-! ### Augmented `𝔽₂` Gaussian elimination (`growth = 0`) -/

/-- One row of augmented `𝔽₂` Gaussian elimination: remaining coefficient columns `coeffs`,
row-combination vector `comb` of length `m_rem`, and pivot flag `used`. -/
@[ext] structure AugRow where
  /-- Remaining active columns of this row (length decreases by 1 each step). -/
  coeffs : List Bool
  /-- Combination of original rows producing `coeffs` (fixed length `m_rem`). -/
  comb : List Bool
  /-- `true` once this row has been chosen as a pivot. -/
  used : Bool
  deriving DecidableEq

/-- Binary encoding of `AugRow`: `coeffs` and `comb` via `encBits`, followed by `used` via
`encBool`. -/
enc_structure encAugRow : AugRow where
  coeffs : encBits, comb : encBits, used : encBool

/-- Clear column 0 of row `e` using pivot `p`, leaving already-used rows unchanged in `comb`. -/
@[expose] def augClear (p e : AugRow) : AugRow :=
  if e.used then ⟨e.coeffs.tail, e.comb, true⟩
  else if e.coeffs.headD false then
    ⟨e.coeffs.tail.zipWith Bool.xor p.coeffs.tail, e.comb.zipWith Bool.xor p.comb, false⟩
  else ⟨e.coeffs.tail, e.comb, false⟩

/-- One column step of augmented `𝔽₂` Gaussian elimination. -/
@[expose] def augStep (R : List AugRow) : List AugRow :=
  let pIdx := R.findIdx fun e => (!e.used) && e.coeffs.headD false
  if pIdx < R.length then
    let p := R.getD pIdx ⟨[], [], true⟩
    (R.zipIdx).map fun q =>
      if q.2 == pIdx then ⟨q.1.coeffs.tail, q.1.comb, true⟩ else augClear p q.1
  else
    R.map fun e => ⟨e.coeffs.tail, e.comb, e.used⟩

private theorem length_encList_encAugRow_map_le {α : Type*} (f g : α → AugRow) (L : List α)
    (hf : ∀ x ∈ L, (f x).coeffs.length ≤ (g x).coeffs.length ∧
      (f x).comb.length ≤ (g x).comb.length) :
    (encList encAugRow (L.map f)).length ≤ (encList encAugRow (L.map g)).length := by
  induction L with
  | nil => exact le_rfl
  | cons q qs ih =>
    obtain ⟨h1, h2⟩ := hf q List.mem_cons_self
    have hih := ih fun z hz => hf z (List.mem_cons_of_mem q hz)
    enc_len [encAugRow_apply, List.map_cons, encList_cons, List.length_singleton] at *

/-- `augStep` does not increase the encoded length of the row list (`growth = 0`). -/
theorem length_encList_encAugRow_step_le (R : List AugRow) :
    (encList encAugRow (augStep R)).length ≤ (encList encAugRow R).length := by
  unfold augStep
  dsimp only
  split_ifs
  · simpa only [List.zipIdx_map_fst] using
      length_encList_encAugRow_map_le _ Prod.fst R.zipIdx fun q _ => by
        grind [augClear]
  · simpa only [List.map_id] using
      length_encList_encAugRow_map_le (fun e => ⟨e.coeffs.tail, e.comb, e.used⟩) id R
        fun e _ => ⟨by simp, le_rfl⟩

/-- Invariant for augmented `𝔽₂` Gaussian elimination after `col` steps on an `m × n` matrix `A`. -/
private structure AugInv (n m col : ℕ) (A : List (List Bool)) (R : List AugRow) : Prop where
  len_R : R.length = m
  len_coeffs : ∀ r ∈ R, r.coeffs.length = n - col
  len_comb : ∀ r ∈ R, r.comb.length = m
  used_le : R.countP (·.used) ≤ col
  diag : ∀ (r : ℕ) (hr : r < R.length) (r' : ℕ) (hr' : r' < R.length)
      (hrc : r' < R[r].comb.length),
    R[r].used = false → R[r'].used = false → R[r].comb[r'] = decide (r = r')
  sem : ∀ (r : ℕ) (hr : r < R.length), R[r].used = false →
    ∀ x : List Bool, x.length = n →
      xorDot R[r].comb (A.map fun row => xorDot row x) =
        xorDot R[r].coeffs (x.drop col)

private theorem xorDot_eq_headD_tail {v x : List Bool} (hx : 0 < x.length) :
    xorDot v x = xor (v.headD false && x[0]) (xorDot v.tail x.tail) := by
  match v, x with
  | _, [] => simp at hx
  | [], _ :: _ | _ :: _, _ :: _ => rfl

private theorem augStep_used_count (R : List AugRow) {pIdx : ℕ} (hp : pIdx < R.length)
    (p : AugRow) (hp_unused : R[pIdx].used = false) :
    ((R.zipIdx).map fun q =>
      if q.2 == pIdx then ⟨q.1.coeffs.tail, q.1.comb, true⟩ else augClear p q.1).countP (·.used) =
      R.countP (·.used) + 1 := by
  suffices ∀ (L : List AugRow) (off : ℕ),
      (∀ j (hj : j < L.length), j + off = pIdx → L[j].used = false) →
      ((L.zipIdx off).map fun q =>
        if q.2 == pIdx then ⟨q.1.coeffs.tail, q.1.comb, true⟩ else augClear p q.1).countP (·.used) =
        L.countP (·.used) + if off ≤ pIdx ∧ pIdx < off + L.length then 1 else 0 by
    simpa [hp] using this R 0 fun j _ hEq => by
      subst hEq
      exact hp_unused
  intro L
  induction L with
  | nil => simp
  | cons e es ih =>
    intro off hzero
    simp only [List.zipIdx_cons, List.map_cons, List.countP_cons,
      ih (off + 1) fun j hj hEq => hzero (j + 1) (Nat.succ_lt_succ hj) (by omega),
      List.length_cons]
    have h0 : off = pIdx → e.used = false := fun h => hzero 0 (by simp) (by omega)
    grind [augClear]

private theorem augInv_sem_drop {n m col : ℕ} {A : List (List Bool)} {R : List AugRow}
    (hcol : col < n) (hinv : AugInv n m col A R) {k : ℕ} (hk : k < R.length)
    (hu : R[k].used = false) {x : List Bool} (hx : x.length = n) :
    xorDot R[k].comb (A.map fun row => xorDot row x) =
      xor (R[k].coeffs.headD false && (x.drop col)[0]'(by simp [hx]; omega))
        (xorDot R[k].coeffs.tail (x.drop (col + 1))) := by
  simpa only [List.tail_drop] using
    (hinv.sem k hk hu x hx).trans (xorDot_eq_headD_tail (by simp [hx]; omega))

private theorem augInv_step {n m col : ℕ} {A : List (List Bool)} {R : List AugRow}
    (hcol : col < n) (hinv : AugInv n m col A R) :
    AugInv n m (col + 1) A (augStep R) := by
  unfold augStep
  set pIdx := R.findIdx fun e => (!e.used) && e.coeffs.headD false
  by_cases hp : pIdx < R.length
  · simp only [hp, ↓reduceIte, List.getD_eq_getElem _ _ hp]
    obtain ⟨hp_unused, hp_head⟩ : R[pIdx].used = false ∧ R[pIdx].coeffs.headD false = true := by
      grind [List.findIdx_getElem (p := fun e : AugRow => (!e.used) && e.coeffs.headD false)
        (xs := R) (w := hp)]
    have hp_coeffs : R[pIdx].coeffs.length = n - col := hinv.len_coeffs _ (List.getElem_mem hp)
    have hp_comb : R[pIdx].comb.length = m := hinv.len_comb _ (List.getElem_mem hp)
    have hlenR := hinv.len_R
    exact
      { len_R := by simp [hlenR]
        len_coeffs := by grind [augClear, hinv.len_coeffs, List.fst_mem_of_mem_zipIdx]
        len_comb := by grind [augClear, hinv.len_comb, List.fst_mem_of_mem_zipIdx]
        used_le := (augStep_used_count R hp R[pIdx] hp_unused).trans_le
          (Nat.add_le_add_right hinv.used_le 1)
        diag := fun r hr r' hr' hrc hu hu' => by
          simp only [List.length_map, List.length_zipIdx, List.getElem_map, List.getElem_zipIdx,
            Nat.zero_add] at hr hr' hu hu' hrc ⊢
          have hu0 : R[r].used = false ∧ R[r'].used = false ∧ r ≠ pIdx ∧ r' ≠ pIdx := by
            grind [augClear]
          have := hinv.len_comb _ (List.getElem_mem hr)
          grind [augClear, hinv.diag r hr r' hr' (by omega) hu0.1 hu0.2.1,
            hinv.diag pIdx hp r' hr' (by omega) hp_unused hu0.2.1]
        sem := fun r hr hu x hx => by
          simp only [List.length_map, List.length_zipIdx, List.getElem_map, List.getElem_zipIdx,
            Nat.zero_add] at hr hu ⊢
          have hu0 : R[r].used = false ∧ r ≠ pIdx := by grind [augClear]
          have hc_r := hinv.len_coeffs _ (List.getElem_mem hr)
          have hcomb_r := hinv.len_comb _ (List.getElem_mem hr)
          simp only [beq_false_of_ne hu0.2, Bool.false_eq_true, ↓reduceIte, augClear, hu0.1]
          split_ifs with hhead
          · rw [xorDot_xor_left (by omega), augInv_sem_drop hcol hinv hr hu0.1 hx,
              augInv_sem_drop hcol hinv hp hp_unused hx,
              xorDot_xor_left (by simp [hc_r, hp_coeffs]), hhead, hp_head]
            cases (x.drop col)[0]'(by simp [hx]; omega) <;> simp
          · simpa only [Bool.eq_false_of_not_eq_true hhead, Bool.false_and, Bool.false_xor] using
              augInv_sem_drop hcol hinv hr hu0.1 hx }
  · simp only [hp, ↓reduceIte]
    exact
      { len_R := by simp [hinv.len_R]
        len_coeffs := by grind [hinv.len_coeffs]
        len_comb := by grind [hinv.len_comb]
        used_le := (List.countP_map ..).trans_le (hinv.used_le.trans (Nat.le_succ _))
        diag := fun r hr r' hr' hrc hu hu' => by
          simp only [List.length_map, List.getElem_map] at hr hr' hu hu' hrc ⊢
          exact hinv.diag r hr r' hr' hrc hu hu'
        sem := fun r hr hu x hx => by
          simp only [List.length_map, List.getElem_map] at hr hu ⊢
          have hne : R[r].coeffs.headD false = false := Bool.eq_false_iff.mpr fun h =>
            hp (List.findIdx_lt_length.mpr ⟨R[r], List.getElem_mem hr, by grind⟩)
          simpa only [hne, Bool.false_and, Bool.false_xor] using
            augInv_sem_drop hcol hinv hr hu hx }

/-- Initial augmented matrix for an `m × n` `𝔽₂` matrix `A`. -/
@[expose] def initAugRows (m : ℕ) (A : List (List Bool)) : List AugRow :=
  (A.zipIdx).map fun q =>
    ⟨q.1, (List.range m).map fun k => decide (k = q.2), false⟩

private theorem augInv_init {n m : ℕ} {A : List (List Bool)}
    (hA_len : A.length = m) (hA_width : ∀ r ∈ A, r.length = n) :
    AugInv n m 0 A (initAugRows m A) :=
  { len_R := by simp [initAugRows, hA_len]
    len_coeffs := by grind [initAugRows, List.fst_mem_of_mem_zipIdx]
    len_comb := by grind [initAugRows]
    used_le := by simp [initAugRows, List.countP_map]
    diag := fun r hr r' hr' hrc _ _ => by
      simp only [initAugRows, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
        List.getElem_range]
      grind
    sem := fun r hr _ x _ => by
      have hr1 : r < A.length := by simpa [initAugRows] using hr
      simp only [initAugRows, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.drop_zero]
      rw [xorDot_eq_of_single_nonzero (k := r) (by simp [hA_len]) (by simp; omega)]
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp [hr1])]
        simp
      · intro k hk hkr
        rw [List.getD_eq_getElem _ _ hk]
        simp [hkr] }

/-- Extract a nonzero linear dependence `λ : List Bool` from an `m × n` `𝔽₂` matrix with `n < m`. -/
@[expose] def findLinDep (n m : ℕ) (A : List (List Bool)) : List Bool :=
  let finalR := augStep^[n] (initAugRows m A)
  let r0 := finalR.findIdx fun row => !row.used
  (finalR.getD r0 ⟨[], [], true⟩).comb

/-- Soundness of `findLinDep`: for any `m × n` Boolean matrix with `n < m`, returns a nonzero
vector `λ` of length `m` in the left `𝔽₂`-kernel of `A`. -/
theorem findLinDep_spec {n m : ℕ} {A : List (List Bool)}
    (hnm : n < m) (hA_len : A.length = m) (hA_width : ∀ r ∈ A, r.length = n) :
    let lam := findLinDep n m A
    lam.length = m ∧
    (∃ r < m, lam.getD r false = true) ∧
    ∀ x : List Bool, x.length = n → xorDot lam (A.map fun row => xorDot row x) = false := by
  have hiter (k : ℕ) (hk : k ≤ n) : AugInv n m k A (augStep^[k] (initAugRows m A)) := by
    induction k with
    | zero => exact augInv_init hA_len hA_width
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact augInv_step (by omega) (ih (by omega))
  have hinv := hiter n le_rfl
  set finalR := augStep^[n] (initAugRows m A)
  set r0 := finalR.findIdx fun row => !row.used
  have hr0_lt : r0 < finalR.length := List.findIdx_lt_length.mpr <| by
    by_contra hall
    have hcnt : finalR.countP (·.used) = finalR.length :=
      List.countP_eq_length.mpr fun row hrow => by grind
    grind [hinv.used_le, hinv.len_R]
  have hr0_unused : finalR[r0].used = false := by
    grind [List.findIdx_getElem (p := fun row : AugRow => !row.used) (xs := finalR) (w := hr0_lt)]
  have hlen := hinv.len_R
  have hcomb : finalR[r0].comb.length = m := hinv.len_comb _ (List.getElem_mem hr0_lt)
  have hcoeffs_len : finalR[r0].coeffs.length = 0 := by
    grind [hinv.len_coeffs _ (List.getElem_mem hr0_lt)]
  dsimp only [findLinDep]
  rw [List.getD_eq_getElem _ _ hr0_lt]
  refine ⟨hcomb, ⟨r0, hlen ▸ hr0_lt, ?_⟩, fun x hx => ?_⟩
  · rw [List.getD_eq_getElem _ _ (by omega)]
    simpa using hinv.diag r0 hr0_lt r0 hr0_lt (by omega) hr0_unused hr0_unused
  · simp [hinv.sem r0 hr0_lt hr0_unused x hx, List.eq_nil_of_length_eq_zero hcoeffs_len, xorDot]

end Cslib.Complexity
