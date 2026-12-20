/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant.Algebra
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.STCON
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Problems.STCON.Header
import CslibFrontier.Computability.Complexity.Problems.STCON.Layered
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Tactic.Ring

/-!
# `NL`-hardness of integer matrix singularity via layered adjugate cofactor

Reduces `STCONᶜ` (and every language in `NL`) in deterministic logarithmic space to
`intMatDetZero` by encoding the rank-1 cofactor matrix `stconToDetMatrix I` of the layered DAG
adjacency matrix `layeredAdjMat I` via a six-register `CounterProgram` [Sipser2013].
-/

public section

namespace Cslib.Circuits.Boolean.Berkowitz

open Cslib.Complexity Matrix
open Cslib.ForMathlib.Relation (LayeredVertex)
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.CounterProgram
  _root_.Turing.CounterProgram.Instr _root_.Turing.CounterProgram.Expr

/-! ### Layered DAG adjacency matrix and rank-1 cofactor identity -/

/-- Adjacency matrix of the `I.n`-layer DAG of an `STCONInstance` `I` on `I.n * I.n` vertices,
indexed by `r = ℓ * I.n + u` (`0 ≤ ℓ < I.n`, `0 ≤ u < I.n`). Edges advance one layer and either
wait (`u = v`) or follow a directed arc `I.adj u v = true`. -/
@[expose] def layeredAdjMat (I : STCONInstance) :
    Matrix (Fin (I.n * I.n)) (Fin (I.n * I.n)) ℤ :=
  Matrix.of fun r c =>
    if c.val / I.n = r.val / I.n + 1 ∧
      (r.val % I.n = c.val % I.n ∨
        I.adj ⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩ ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ = true)
    then 1 else 0

/-- Source index `(0, I.s)` lies within `I.n * I.n`. -/
theorem layeredSrc_lt (I : STCONInstance) : I.s.val < I.n * I.n :=
  Nat.lt_of_lt_of_le I.s.isLt (Nat.le_mul_of_pos_left I.n I.n_pos)

/-- Target index `(I.n - 1, I.t)` lies within `I.n * I.n`. -/
theorem layeredTgt_lt (I : STCONInstance) : (I.n - 1) * I.n + I.t.val < I.n * I.n :=
  List.mul_add_lt_sq (Nat.sub_lt I.n_pos Nat.one_pos) I.t.isLt

/-- **Rank-1 cofactor matrix for `STCON`**: replaces the target row `(I.n - 1, I.t)` of
`1 - layeredAdjMat I` with the source unit row `Pi.single (0, I.s) 1`. Its entries lie in
`{-1, 0, 1}` and its determinant equals the number of directed walks from `(0, I.s)` to
`(I.n - 1, I.t)` in the layered DAG, hence `det = 0 ↔ I ∉ STCON`. -/
@[expose] def stconToDetMatrix (I : STCONInstance) :
    Matrix (Fin (I.n * I.n)) (Fin (I.n * I.n)) ℤ :=
  Matrix.updateRow (1 - layeredAdjMat I)
    ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩
    (Pi.single ⟨I.s.val, layeredSrc_lt I⟩ 1)

private def layeredCoord (I : STCONInstance) (r : Fin (I.n * I.n)) : Fin I.n :=
  ⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩

private def layeredIdx (I : STCONInstance) (ℓ : ℕ) (v : Fin I.n) (hℓ : ℓ < I.n) :
    Fin (I.n * I.n) :=
  ⟨ℓ * I.n + v.val, List.mul_add_lt_sq hℓ v.isLt⟩

@[local simp] private theorem layeredIdx_div (I : STCONInstance) (ℓ : ℕ) (v : Fin I.n)
    (hℓ : ℓ < I.n) : (layeredIdx I ℓ v hℓ).val / I.n = ℓ :=
  Nat.mul_add_div_of_lt _ v.isLt

@[local simp] private theorem layeredCoord_layeredIdx (I : STCONInstance) (ℓ : ℕ) (v : Fin I.n)
    (hℓ : ℓ < I.n) : layeredCoord I (layeredIdx I ℓ v hℓ) = v :=
  Fin.ext (Nat.mul_add_mod_of_lt v.isLt)

private theorem layeredAdjMat_nonneg (I : STCONInstance) (r c : Fin (I.n * I.n)) :
    0 ≤ layeredAdjMat I r c := by
  dsimp only [layeredAdjMat, Matrix.of_apply]
  split_ifs <;> norm_num

private theorem layeredAdjMat_pow_nonneg (I : STCONInstance) :
    ∀ d (r c : Fin (I.n * I.n)), 0 ≤ (layeredAdjMat I ^ d) r c
  | 0, r, c => by by_cases h : r = c <;> simp [h]
  | d + 1, r, c => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (layeredAdjMat_pow_nonneg I d r k) (layeredAdjMat_nonneg I k c)

private theorem layeredAdjMat_pos_iff (I : STCONInstance) (r c : Fin (I.n * I.n)) :
    0 < layeredAdjMat I r c ↔
      c.val / I.n = r.val / I.n + 1 ∧
        Relation.ReflGen I.Adj (layeredCoord I r) (layeredCoord I c) := by
  dsimp only [layeredAdjMat, Matrix.of_apply, layeredCoord]
  rw [Relation.reflGen_iff, Fin.ext_iff, eq_comm (a := c.val % I.n)]
  split_ifs with h
  · simp [h, STCONInstance.Adj]
  · simp only [lt_self_iff_false, false_iff, STCONInstance.Adj]
    exact h

private theorem layeredAdjMat_pow_pos_iff (I : STCONInstance) :
    ∀ d (r c : Fin (I.n * I.n)),
      0 < (layeredAdjMat I ^ d) r c ↔
        c.val / I.n = r.val / I.n + d ∧
        Relation.RelatesInSteps (Relation.ReflGen I.Adj)
          (layeredCoord I r) (layeredCoord I c) d := fun d => by
  induction d with
  | zero =>
    intro r c
    simp only [pow_zero, Nat.add_zero]
    refine ⟨fun hpos => ?_, fun ⟨hdiv, hrel⟩ => ?_⟩
    · rcases eq_or_ne r c with rfl | hrc
      · exact ⟨rfl, .refl _⟩
      · simp [Matrix.one_apply_ne hrc] at hpos
    · have hce : layeredCoord I r = layeredCoord I c := by
        generalize layeredCoord I r = a at hrel
        generalize layeredCoord I c = b at hrel
        cases hrel
        rfl
      have hrc : r = c := Fin.ext <| by
        rw [← Nat.div_add_mod r.val I.n, ← Nat.div_add_mod c.val I.n, hdiv,
          show r.val % I.n = c.val % I.n from congrArg Fin.val hce]
      subst hrc
      simp
  | succ d ih =>
    intro r c
    rw [pow_succ, Matrix.mul_apply, Relation.RelatesInSteps.succ_iff]
    have hnn (k : Fin (I.n * I.n)) : 0 ≤ (layeredAdjMat I ^ d) r k * layeredAdjMat I k c :=
      mul_nonneg (layeredAdjMat_pow_nonneg I d r k) (layeredAdjMat_nonneg I k c)
    refine ⟨fun hsum => ?_, fun ⟨hdiv, b, hrel1, hstep⟩ => ?_⟩
    · obtain ⟨k, _, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum)
      have hpos := lt_of_le_of_ne (hnn k) hkne.symm
      obtain ⟨_, hrel1⟩ := (ih r k).mp (pos_of_mul_pos_left hpos (layeredAdjMat_nonneg I k c))
      obtain ⟨_, hstep⟩ := (layeredAdjMat_pos_iff I k c).mp
        (pos_of_mul_pos_right hpos (layeredAdjMat_pow_nonneg I d r k))
      exact ⟨by omega, layeredCoord I k, hrel1, hstep⟩
    · have hc_div : c.val / I.n < I.n := Nat.div_lt_of_lt_mul c.isLt
      let k := layeredIdx I (r.val / I.n + d) b (by omega)
      exact lt_of_lt_of_le
        (mul_pos ((ih r k).mpr (by simp [k, hrel1]))
          ((layeredAdjMat_pos_iff I k c).mpr
            (by simpa only [k, layeredIdx_div, layeredCoord_layeredIdx] using ⟨by omega, hstep⟩)))
        (Finset.single_le_sum (fun m _ => hnn m) (Finset.mem_univ k))

private theorem layeredAdjMat_pow_layer (I : STCONInstance) (d : ℕ) (r c : Fin (I.n * I.n))
    (hne : (layeredAdjMat I ^ d) r c ≠ 0) : c.val / I.n = r.val / I.n + d :=
  ((layeredAdjMat_pow_pos_iff I d r c).mp
    (lt_of_le_of_ne (layeredAdjMat_pow_nonneg I d r c) hne.symm)).1

private theorem layeredAdjMat_pow_n_eq_zero (I : STCONInstance) : layeredAdjMat I ^ I.n = 0 :=
  Matrix.ext fun r c => by
    simp only [Matrix.zero_apply]
    by_contra hne
    have hl := layeredAdjMat_pow_layer I I.n r c hne
    exact (Nat.le_add_left I.n (r.val / I.n)).not_gt (hl ▸ Nat.div_lt_of_lt_mul c.isLt)

private theorem det_one_sub_layeredAdjMat (I : STCONInstance) :
    (1 - layeredAdjMat I).det = 1 := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin (I.n * I.n)))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, layeredAdjMat, Matrix.of_apply]
    rw [ite_eq_right (by omega), sub_zero]
  · intro σ _ hne
    have hex : ∃ i : Fin (I.n * I.n), i.val < (σ i).val := by
      by_contra hall
      push Not at hall
      have heq := (Finset.sum_eq_sum_iff_of_le (fun i _ => hall i)).mp (Equiv.sum_comp σ Fin.val)
      exact hne (Equiv.ext fun i => Fin.ext (heq i (Finset.mem_univ i)))
    obtain ⟨i, hi⟩ := hex
    have hzero : (1 - layeredAdjMat I) (σ i) i = 0 := by
      have hne_i : σ i ≠ i := fun h => lt_irrefl _ (h ▸ hi)
      have := Nat.div_le_div_right (c := I.n) hi.le
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hne_i, layeredAdjMat, Matrix.of_apply]
      rw [ite_eq_right (by omega), sub_zero]
    rw [Finset.prod_eq_zero (f := fun j => (1 - layeredAdjMat I) (σ j) j) (Finset.mem_univ i) hzero,
      smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **Exact layered path-count determinant identity**: `(stconToDetMatrix I).det` equals the
`(0, I.s) → (I.n - 1, I.t)` entry of `(layeredAdjMat I) ^ (I.n - 1)`. -/
theorem det_stconToDetMatrix_eq (I : STCONInstance) :
    (stconToDetMatrix I).det =
      ((layeredAdjMat I) ^ (I.n - 1))
        ⟨I.s.val, layeredSrc_lt I⟩ ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩ := by
  let B := layeredAdjMat I
  let S : Matrix (Fin (I.n * I.n)) (Fin (I.n * I.n)) ℤ := ∑ d ∈ Finset.range I.n, B ^ d
  have hS_mul : S * (1 - B) = 1 := by
    dsimp only [S]
    rw [mul_sub, mul_one, Finset.sum_mul,
      Finset.sum_congr rfl fun d _ => (pow_succ B d).symm, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun d => B ^ d) I.n, pow_zero, layeredAdjMat_pow_n_eq_zero I, sub_zero]
  have hadj : Matrix.adjugate (1 - B) = S := by
    calc Matrix.adjugate (1 - B)
        = (S * (1 - B)) * Matrix.adjugate (1 - B) := by rw [hS_mul, Matrix.one_mul]
      _ = S * ((1 - B).det • (1 : Matrix _ _ ℤ)) := by rw [Matrix.mul_assoc, Matrix.mul_adjugate]
      _ = S := by rw [det_one_sub_layeredAdjMat I, one_smul, Matrix.mul_one]
  let src : Fin (I.n * I.n) := ⟨I.s.val, layeredSrc_lt I⟩
  let tgt : Fin (I.n * I.n) := ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩
  rw [show (stconToDetMatrix I).det = S src tgt by
    rw [← hadj, Matrix.adjugate_apply]
    rfl]
  dsimp only [S]
  rw [Matrix.sum_apply, Finset.sum_eq_single (I.n - 1)]
  · intro d _ hne
    by_contra h0
    have hl := layeredAdjMat_pow_layer I d src tgt h0
    have : src.val / I.n = 0 := Nat.div_eq_of_lt I.s.isLt
    have : tgt.val / I.n = I.n - 1 := Nat.mul_add_div_of_lt _ I.t.isLt
    omega
  · exact fun hmem => absurd (Finset.mem_range.mpr (by have := I.n_pos; omega)) hmem

/-- **Exact singularity equivalence for `stconToDetMatrix`**: `(stconToDetMatrix I).det = 0` iff
`I ∉ STCON` (equivalently, `I ∈ STCONᶜ`). -/
theorem det_stconToDetMatrix_eq_zero_iff (I : STCONInstance) :
    (stconToDetMatrix I).det = 0 ↔ I ∉ STCON := by
  let src := layeredIdx I 0 I.s I.n_pos
  let tgt := layeredIdx I (I.n - 1) I.t (Nat.sub_lt I.n_pos Nat.one_pos)
  have hsrc : (⟨I.s.val, layeredSrc_lt I⟩ : Fin (I.n * I.n)) = src :=
    Fin.ext (by simp [src, layeredIdx])
  rw [det_stconToDetMatrix_eq I, hsrc,
    show (⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩ : Fin (I.n * I.n)) = tgt from rfl]
  have hnn := layeredAdjMat_pow_nonneg I (I.n - 1) src tgt
  rw [show ((layeredAdjMat I) ^ (I.n - 1)) src tgt = 0 ↔
        ¬ 0 < ((layeredAdjMat I) ^ (I.n - 1)) src tgt by omega,
    layeredAdjMat_pow_pos_iff]
  simp only [src, tgt, layeredIdx_div, layeredCoord_layeredIdx, zero_add, true_and]
  rw [← Relation.relatesWithinSteps_iff_relatesInSteps_reflGen,
    ← LayeredVertex.reachable_iff (T := I.n - 1)]
  change ¬ Relation.ReflTransGen (LayeredVertex.Step I.Adj (I.n - 1))
    (STCON.layeredStart I).val (STCON.layeredTarget I).val ↔ I ∉ STCON
  rw [← LayeredVertex.bounded_reachable_iff (a := STCON.layeredStart I)
    (b := STCON.layeredTarget I)]
  exact (STCON.layered_reachable_iff I).not

/-! ### Two's-complement bitstring encoding of `stconToDetMatrix` & logspace emitter -/

/-- Bit `l` of the `(N + 1)`-bit two's-complement entry `(r, c)` of `stconToDetMatrix I`
(`0` → all `false`, `+1` → `decide (l = 0)`, `-1` → all `true`). -/
@[expose] def stconDetBit (I : STCONInstance) (r c l : ℕ) : Bool :=
  if r = (I.n - 1) * I.n + I.t.val then
    if c = I.s.val then decide (l = 0) else false
  else if r = c then
    decide (l = 0)
  else if c / I.n = r / I.n + 1 ∧
      (r % I.n = c % I.n ∨
        I.adj ⟨r % I.n, Nat.mod_lt _ I.n_pos⟩ ⟨c % I.n, Nat.mod_lt _ I.n_pos⟩ = true) then
    true
  else false

/-- Row-major `(N + 1)`-bit two's-complement bitstring encoding of `stconToDetMatrix I`
(`N = I.n * I.n`, total length `N * N * (N + 1)`). -/
@[expose] def stconToDetBits (I : STCONInstance) : List Bool :=
  let N := I.n * I.n
  (List.range N).flatMap fun r =>
    (List.range N).flatMap fun c =>
      (List.range (N + 1)).map (stconDetBit I r c)

private theorem length_stconToDetBits (I : STCONInstance) :
    (stconToDetBits I).length = (I.n * I.n) * (I.n * I.n) * (I.n * I.n + 1) := by
  dsimp only [stconToDetBits]
  rw [List.length_flatMap_of_forall_length_eq (k := (I.n * I.n) * (I.n * I.n + 1)) (fun _ _ => by
    rw [List.length_flatMap_of_forall_length_eq (k := I.n * I.n + 1) (fun _ _ => by simp),
      List.length_range]),
    List.length_range]
  ring

private theorem getD_stconToDetBits (I : STCONInstance) {r c l : ℕ}
    (hr : r < I.n * I.n) (hc : c < I.n * I.n) (hl : l < I.n * I.n + 1) :
    (stconToDetBits I).getD ((r * (I.n * I.n) + c) * (I.n * I.n + 1) + l) false =
      stconDetBit I r c l := by
  let N := I.n * I.n
  rw [List.getD_eq_getElem?_getD,
    show (r * N + c) * (N + 1) + l = r * (N * (N + 1)) + (c * (N + 1) + l) by ring]
  dsimp only [stconToDetBits]
  rw [List.getElem?_flatMap_mul_add _ _ (N * (N + 1)) (fun _ _ => by
      rw [List.length_flatMap_of_forall_length_eq (k := N + 1) (fun _ _ => by simp [N]),
        List.length_range]) (by simpa [N] using hr)
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hc hl),
    List.getElem_range,
    List.getElem?_flatMap_mul_add _ _ (N + 1) (fun _ _ => by simp [N])
      (by simpa [N] using hc) hl,
    List.getElem_range, List.getElem?_map, List.getElem?_range hl]
  rfl

private theorem decodeSignedMat_stconToDetBits (I : STCONInstance) :
    decodeSignedMat (I.n * I.n) (I.n * I.n) (stconToDetBits I) = stconToDetMatrix I := by
  set N := I.n * I.n
  have hN2 : 2 ≤ N + 1 := Nat.succ_le_succ (Nat.mul_pos I.n_pos I.n_pos)
  let tgt : Fin N := ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩
  let src : Fin N := ⟨I.s.val, layeredSrc_lt I⟩
  refine Matrix.ext fun r c => ?_
  rw [decodeSignedMat_apply, signedVal_congr fun l hl => getD_stconToDetBits I r.isLt c.isLt hl]
  dsimp only [stconDetBit, stconToDetMatrix]
  by_cases hrt : r.val = (I.n - 1) * I.n + I.t.val
  · simp only [hrt, ↓reduceIte]
    rw [(Fin.ext hrt : r = tgt), Matrix.updateRow_self]
    by_cases hcs : c.val = I.s.val
    · simp only [hcs, ↓reduceIte]
      rw [(Fin.ext hcs : c = src), Pi.single_eq_same, signedVal_one_at_zero hN2]
    · simp only [hcs, ↓reduceIte]
      rw [Pi.single_eq_of_ne (fun h => hcs (congrArg Fin.val h))]
      simp
  · simp only [hrt, ↓reduceIte]
    rw [Matrix.updateRow_ne (fun h => hrt (congrArg Fin.val h)), Matrix.sub_apply]
    by_cases hrc : r.val = c.val
    · simp only [hrc, ↓reduceIte]
      rw [(Fin.ext hrc : r = c), Matrix.one_apply_eq]
      dsimp only [layeredAdjMat, Matrix.of_apply]
      rw [ite_eq_right (by omega), sub_zero, signedVal_one_at_zero hN2]
    · simp only [hrc, ↓reduceIte]
      rw [Matrix.one_apply_ne (fun h => hrc (congrArg Fin.val h)), zero_sub]
      dsimp only [layeredAdjMat, Matrix.of_apply]
      split_ifs
      · exact signedVal_true (Nat.succ_pos N)
      · simp

private theorem stconToDetBits_mem_iff (I : STCONInstance) :
    stconToDetBits I ∈ intMatDetZero ↔ I ∈ STCONᶜ := by
  have hlen := length_stconToDetBits I
  have hdim : intMatDim (stconToDetBits I).length = I.n * I.n := hlen ▸ intMatDim_exact (I.n * I.n)
  have hmem (w : List Bool) (M : ℕ) (hM : intMatDim w.length = M) :
      w ∈ intMatDetZero ↔ M * M * (M + 1) = w.length ∧ (decodeSignedMat M M w).det = 0 := by
    subst hM
    exact Iff.rfl
  rw [hmem _ _ hdim, hlen, decodeSignedMat_stconToDetBits I]
  simp only [true_and, det_stconToDetMatrix_eq_zero_iff I, Set.mem_compl_iff]

/-! ### Deterministic logarithmic-space `CounterProgram` emitter for `stconToDetBits` -/

private def stconDetTgtExpr : Expr :=
  add (mul (sub (reg 0) (const 1)) (reg 0)) (reg 2)

private def stconDetAdjPos : Expr :=
  add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3))
    (add (mul (mod (reg 3) (reg 0)) (reg 0)) (mod (reg 4) (reg 0)))

/-- Six-register `CounterProgram` emitting `stconToDetBits I` directly from `encSTCON I`.
Registers `[n, s, t, r, c, l]` stay at most `I.encode.length`. -/
private def stconToDetProgram : CounterProgram where
  code := List.flatten [
    STCONInstance.headerCode 0,
    forCode 6 3 (mul (reg 0) (reg 0)) 9 24,
    forCode 9 4 (mul (reg 0) (reg 0)) 12 8,
    forCode 12 5 (add (mul (reg 0) (reg 0)) (const 1)) 15 11,
    [lt (const 0) (eqB (reg 3) stconDetTgtExpr) 16 18,
     lt (const 0) (eqB (reg 4) (reg 1)) 17 22,
     lt (const 0) (eqB (reg 5) (const 0)) 23 22,
     lt (const 0) (eqB (reg 3) (reg 4)) 17 19,
     lt (const 0) (eqB (div (reg 4) (reg 0)) (add (div (reg 3) (reg 0)) (const 1))) 20 22,
     lt (const 0) (eqB (mod (reg 3) (reg 0)) (mod (reg 4) (reg 0))) 23 21,
     read stconDetAdjPos 23 22 22,
     emit false 14,
     emit true 14,
     halt []]]
  registers := 6

private theorem stconDetRegs_le (I : STCONInstance) {B r c l : ℕ}
    (hB : I.n * I.n + 1 ≤ B) (hr : r ≤ I.n * I.n) (hc : c ≤ I.n * I.n) (hl : l ≤ I.n * I.n + 1) :
    ∀ x ∈ [I.n, (I.s : ℕ), (I.t : ℕ), r, c, l], x ≤ B := by
  have := I.s.isLt
  have := I.t.isLt
  have := Nat.le_mul_of_pos_right I.n I.n_pos
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem reachesOut_eqB_branch {P : CounterProgram} {w : List Bool} {B pc lT lF pc' : ℕ}
    {rs rs' : List ℕ} {e₁ e₂ : Expr} {out : List Bool} {p : Prop}
    (hinstr : P.instr pc = lt (Expr.const 0) (eqB e₁ e₂) lT lF)
    (hb : ∀ x ∈ rs, x ≤ B) (hp : e₁.eval rs = e₂.eval rs ↔ p)
    (hT : p → P.ReachesOut w (P.Active B) ⟨lT, rs⟩ ⟨pc', rs'⟩ out)
    (hF : ¬ p → P.ReachesOut w (P.Active B) ⟨lF, rs⟩ ⟨pc', rs'⟩ out) :
    P.ReachesOut w (P.Active B) ⟨pc, rs⟩ ⟨pc', rs'⟩ out := by
  apply ReachesOut.lt hinstr hb
  by_cases h : p
  · rw [ite_eq_left (by simp [hp.mpr h])]
    exact hT h
  · rw [ite_eq_right (by simp [mt hp.mp h])]
    exact hF h

private theorem stconToDetProgram_bit (I : STCONInstance) {B r c l : ℕ}
    (hB : I.n * I.n + 1 ≤ B) (hr : r < I.n * I.n) (hc : c < I.n * I.n) (hl : l < I.n * I.n + 1) :
    stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      ⟨15, [I.n, I.s, I.t, r, c, l]⟩ ⟨14, [I.n, I.s, I.t, r, c, l]⟩ [stconDetBit I r c l] := by
  let rs : List ℕ := [I.n, I.s, I.t, r, c, l]
  have hb := stconDetRegs_le I hB hr.le hc.le hl.le
  have hF : stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      ⟨22, rs⟩ ⟨14, rs⟩ [false] :=
    ReachesOut.emit (show stconToDetProgram.instr 22 = _ from rfl) hb (ReachesOut.refl _)
  have hT : stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      ⟨23, rs⟩ ⟨14, rs⟩ [true] :=
    ReachesOut.emit (show stconToDetProgram.instr 23 = _ from rfl) hb (ReachesOut.refl _)
  have hl0 : stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      ⟨17, rs⟩ ⟨14, rs⟩ [decide (l = 0)] :=
    reachesOut_eqB_branch (p := l = 0) (show stconToDetProgram.instr 17 = _ from rfl) hb Iff.rfl
      (fun h => by simpa [h] using hT) (fun h => by simpa [h] using hF)
  refine reachesOut_eqB_branch (p := r = (I.n - 1) * I.n + I.t.val)
    (show stconToDetProgram.instr 15 = _ from rfl) hb Iff.rfl (fun hrt => ?_) (fun hrt => ?_)
  · rw [stconDetBit, ite_eq_left hrt]
    exact reachesOut_eqB_branch (p := c = I.s.val) (show stconToDetProgram.instr 16 = _ from rfl)
      hb Iff.rfl (fun hcs => ite_eq_left hcs ▸ hl0) (fun hcs => ite_eq_right hcs ▸ hF)
  · rw [stconDetBit, ite_eq_right hrt]
    refine reachesOut_eqB_branch (p := r = c) (show stconToDetProgram.instr 18 = _ from rfl) hb
      Iff.rfl (fun hrc => ite_eq_left hrc ▸ hl0) (fun hrc => ?_)
    rw [ite_eq_right hrc]
    refine reachesOut_eqB_branch (p := c / I.n = r / I.n + 1)
      (show stconToDetProgram.instr 19 = _ from rfl) hb Iff.rfl
      (fun hlay => ?_) (fun hlay => by simpa [hlay] using hF)
    refine reachesOut_eqB_branch (p := r % I.n = c % I.n)
      (show stconToDetProgram.instr 20 = _ from rfl) hb Iff.rfl
      (fun hmod => by
        rw [ite_eq_left ⟨hlay, Or.inl hmod⟩]
        exact hT)
      (fun hmod => ?_)
    apply ReachesOut.read (show stconToDetProgram.instr 21 = _ from rfl) hb
    rw [show stconDetAdjPos.eval rs =
        I.n + I.s.val + I.t.val + 3 + (r % I.n * I.n + c % I.n) by rfl,
      I.getElem?_encode_matrix (Nat.mod_lt r I.n_pos) (Nat.mod_lt c I.n_pos)]
    cases I.adj ⟨r % I.n, Nat.mod_lt r I.n_pos⟩ ⟨c % I.n, Nat.mod_lt c I.n_pos⟩
    · rw [readLabel, ite_eq_right (by simp [hmod])]
      exact hF
    · rw [readLabel, ite_eq_left ⟨hlay, Or.inr rfl⟩]
      exact hT

/-- **Logarithmic-space computability of `stconToDetBits`**: `stconToDetProgram` emits the
exact two's-complement matrix string in deterministic logarithmic space. -/
theorem computableInLogSpace_stconToDetBits :
    ComputableInLogSpace stconToDetBits encSTCON encBits := by
  refine stconToDetProgram.computableInLogSpace_of_reachesOut 1 fun I => ?_
  let N := I.n * I.n
  set B := (I.encode.length + 1) ^ 1
  have hB : N + 1 ≤ B := by
    have := I.length_encode
    simp only [B, N, pow_one]
    omega
  have hNB : N ≤ B := by omega
  have hreg {r c l} (hr : r ≤ N) (hc : c ≤ N) (hl : l ≤ N + 1) := stconDetRegs_le I hB hr hc hl
  have h1 := I.reachesOut_headerCode (P := stconToDetProgram) (B := B)
    (show stconToDetProgram.CodeAt 0 (STCONInstance.headerCode 0) from codeAt_of_prefix ⟨_, rfl⟩)
    ((Nat.le_mul_of_pos_right I.n I.n_pos).trans hNB) (rest := [0, 0, 0]) (by simp)
  obtain ⟨_, hloop, c_end, l_end, rfl, _, hc_end, hl_end⟩ := reachesOut_forCode (w := I.encode)
    (B := B) (N := N)
    (o := fun r => (List.range N).flatMap fun c => (List.range (N + 1)).map (stconDetBit I r c))
    (show stconToDetProgram.CodeAt 6 (forCode 6 3 (mul (reg 0) (reg 0)) 9 24) from
      codeAt_of_prefix ⟨_, rfl⟩)
    (fun r rs => ∃ c l, rs = [I.n, I.s, I.t, r, c, l] ∧ r ≤ N ∧ c ≤ N ∧ l ≤ N + 1) hNB
    (fun _ _ ⟨_, _, h, hr, hc, hl⟩ => h ▸ ⟨rfl, rfl, by simp, hreg hr hc hl⟩)
    (fun r hr _ ⟨c, l, h, _, hc, hl⟩ => by
      subst h
      obtain ⟨_, hmid, l₁, rfl, _, hl₁⟩ := reachesOut_forCode (w := I.encode) (B := B) (N := N)
        (o := fun c => (List.range (N + 1)).map (stconDetBit I r c))
        (show stconToDetProgram.CodeAt 9 (forCode 9 4 (mul (reg 0) (reg 0)) 12 8) from
          codeAt_of_prefix ⟨_, rfl⟩)
        (fun c rs => ∃ l, rs = [I.n, I.s, I.t, r, c, l] ∧ c ≤ N ∧ l ≤ N + 1) hNB
        (fun _ _ ⟨_, h', hc', hl'⟩ => h' ▸ ⟨rfl, rfl, by simp, hreg hr.le hc' hl'⟩)
        (fun c hc' _ ⟨l, h', _, hl'⟩ => by
          subst h'
          obtain ⟨_, hinner, rfl, _⟩ := reachesOut_forCode (w := I.encode) (B := B) (N := N + 1)
            (o := fun l => [stconDetBit I r c l])
            (show stconToDetProgram.CodeAt 12
                (forCode 12 5 (add (mul (reg 0) (reg 0)) (const 1)) 15 11) from
              codeAt_of_prefix ⟨_, rfl⟩)
            (fun l rs => rs = [I.n, I.s, I.t, r, c, l] ∧ l ≤ N + 1) hB
            (fun _ _ ⟨h'', hl''⟩ => h'' ▸ ⟨rfl, rfl, by simp, hreg hr.le hc'.le hl''⟩)
            (fun _ hl'' _ ⟨h'', _⟩ => h'' ▸ ⟨_, stconToDetProgram_bit I hB hr hc' hl'', rfl,
              hreg hr.le hc'.le hl''.le, by simp, by omega⟩)
            _ (hreg hr.le hc'.le hl') ⟨by simp, Nat.zero_le _⟩
          exact ⟨_, by simpa only [← List.map_eq_flatMap] using hinner, rfl,
            hreg hr.le hc'.le le_rfl, N + 1, by simp [N], by omega, le_rfl⟩)
        _ (hreg hr.le hc hl) ⟨l, by simp, Nat.zero_le _, hl⟩
      exact ⟨_, hmid, rfl, hreg hr.le le_rfl hl₁, N, l₁, by simp, by omega, le_rfl, hl₁⟩)
    _ (hreg (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ⟨0, 0, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  refine ⟨⟨24, [I.n, I.s, I.t, N, c_end, l_end]⟩, _, [], (h1.trans hloop).of_eq rfl, rfl, ?_,
    hreg le_rfl hc_end hl_end⟩
  simp [encBits_apply, stconToDetBits, N]

/-- **Directed `s`–`t` non-connectivity reduces in deterministic logarithmic space to integer
matrix singularity**: `STCONᶜ ≤_L intMatDetZero`. -/
theorem STCON_compl_logSpaceReducible_intMatDetZero :
    LogSpaceReducible encSTCON encBits STCONᶜ intMatDetZero :=
  ⟨stconToDetBits, computableInLogSpace_stconToDetBits, fun I => (stconToDetBits_mem_iff I).symm⟩

/-- **Integer matrix singularity is `NL`-hard under deterministic logspace many-one reductions**:
every problem in `NL` reduces in logarithmic space to `intMatDetZero`. Combined with
`intMatDetZero_mem_LogspaceUniformNC_two` and `intMatDetZero_mem_DSPACE_log2_sq`, `intMatDetZero` is
`NL`-hard under `LogSpaceReducible` and lies in `LogspaceUniformNC 2 ⊆ DSPACE((log₂ n)²)`. -/
theorem logSpaceReducible_intMatDetZero_of_mem_NL {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hA : A ∈ NL enc) :
    LogSpaceReducible enc encBits A intMatDetZero :=
  (STCON.compl_logSpaceComplete.2 enc A hA).trans STCON_compl_logSpaceReducible_intMatDetZero

end Cslib.Circuits.Boolean.Berkowitz
