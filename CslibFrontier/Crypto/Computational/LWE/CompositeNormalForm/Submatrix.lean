/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.ZMod.Multiples
import CslibFrontier.Foundations.NumberTheory.TotientPrimeFactors
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Invertible Submatrix Extraction over `ZMod q` (after BLPRS13 Claim 2.13)

This module implements the greedy unimodular row-reduction selector `extractInvertibleSubmatrix`
and proves its correctness and adaptive two-phase Chernoff failure bound as deterministic and
distributional intermediate steps toward `#16720`, after
[BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13 (pp. 8–9). It does not formalize a
polynomial-time execution certificate (`IsPPT`, Word-RAM, or Turing-machine runtime bound) for
`extractInvertibleSubmatrix` or modular matrix inversion (tracked in `#16720`).

Given a stream of `m₀` vectors in `(ZMod q)ⁿ`, `extractInvertibleSubmatrix` maintains `k ≤ n`
selected row indices, their matrix `rows`, and an integer unimodular matrix `U ∈ GLₙ(ℤ)`
(`U.det = 1`) such that the first `k` rows of `rows * U` are lower triangular with units in
`ZMod q` on the diagonal. When a candidate row `v` transforms to `w = v ᵥ* U`:
* In Phase 1 (`k < n - 1`), it accepts `v` whenever `gcd(w_k, w_{k+1}, q) = 1` (probability
  `≥ ∏ p ∣ q, (1 - p⁻²) ≥ 6 / π² > 3 / 5`), applies a `2 × 2` Bézout rotation on columns
  `(k, k + 1)` followed by integer shear operations eliminating columns `k + 1 .. n - 1`.
* In Phase 2 (`k = n - 1`), it accepts `v` whenever `gcd(w_{n-1}, q) = 1` (probability
  `φ(q) / q ≥ 1 / (4 ln ln q)` for `q ≥ 25`).

## Main definitions

* `Cslib.Crypto.LWE.CompositeNormalForm.extractInvertibleSubmatrix`: deterministic row selector
  returning `Option (Fin n → Fin m₀)`.

## Main results

* `Cslib.Crypto.LWE.CompositeNormalForm.extractInvertibleSubmatrix_zero`: for `n = 0`,
  `extractInvertibleSubmatrix` vacuously succeeds and returns `some Fin.elim0`.
* `Cslib.Crypto.LWE.CompositeNormalForm.isUnit_det_of_extractInvertibleSubmatrix`: if
  `extractInvertibleSubmatrix m₀ n q A = some idx`, then `idx` is strictly monotone (hence
  injective) and the extracted `n × n` submatrix `Matrix.of (fun i ↦ A (idx i))` has unit
  determinant over `ZMod q`.
* `Cslib.Crypto.LWE.CompositeNormalForm.prob_extractInvertibleSubmatrix_fail_le`: for `q ≥ 25`,
  `t₁ ≥ 4`, and `m₀ ≥ m₁ + m₂` with `m₁ ≥ t₁ n` and `m₂ ≥ t₂ ln ln q`, failure probability is at
  most `exp (-t₁ n / 16) + exp (-t₂ / 4)`.

## References

* [BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13 (pp. 8–9).
-/

namespace Cslib.Crypto.LWE.CompositeNormalForm

open Matrix Cslib.Probability Cslib.ForMathlib.NumberTheory
open scoped BigOperators ENNReal

section UnimodularPrimitives

private def elemMat2 {n : ℕ} (i₀ i₁ : Fin n) (a b c d : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦
    if i = i₀ ∧ j = i₀ then a
    else if i = i₀ ∧ j = i₁ then b
    else if i = i₁ ∧ j = i₀ then c
    else if i = i₁ ∧ j = i₁ then d
    else if i = j then 1
    else 0

private lemma vecMul_elemMat2_apply {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ) (r : Fin n → R) (j : Fin n) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) j =
      if j = i₀ then r i₀ * (a : R) + r i₁ * (c : R)
      else if j = i₁ then r i₀ * (b : R) + r i₁ * (d : R)
      else r j := by
  classical
  rw [Matrix.vecMul_apply_eq_sum]
  by_cases hj : j = i₀ ∨ j = i₁
  · rw [Finset.sum_eq_add i₀ i₁ hne (fun x _ hx ↦ by
      rcases hj with rfl | rfl <;> simp [elemMat2, hx.1, hx.2]) (by simp) (by simp)]
    rcases hj with rfl | rfl <;> simp [elemMat2, hne, hne.symm]
  · push Not at hj
    rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [elemMat2, hj.1, hj.2, hxj]) (by simp)]
    simp [elemMat2, hj.1, hj.2]

private lemma vecMul_mul_elemMat2_of_zero {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (U : Matrix (Fin n) (Fin n) ℤ) (a b c d : ℤ)
    (r : Fin n → R)
    (h0 : (r ᵥ* U.map (Int.castRingHom R)) i₀ = 0)
    (h1 : (r ᵥ* U.map (Int.castRingHom R)) i₁ = 0) :
    r ᵥ* (U * elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R) =
      r ᵥ* U.map (Int.castRingHom R) := by
  rw [Matrix.map_mul, ← Matrix.vecMul_vecMul]
  funext l
  rw [vecMul_elemMat2_apply hne]
  split_ifs with hl0 hl1
  · simp only [hl0, h0, h1, zero_mul, add_zero]
  · simp only [hl1, h0, h1, zero_mul, add_zero]
  · rfl

private def splitPairEquiv {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    Fin n ≃ Fin 2 ⊕ {j : Fin n // j ≠ i₀ ∧ j ≠ i₁} where
  toFun j := if h0 : j = i₀ then .inl 0 else if h1 : j = i₁ then .inl 1 else .inr ⟨j, h0, h1⟩
  invFun := Sum.elim ![i₀, i₁] Subtype.val
  left_inv j := by
    dsimp only
    split_ifs <;> simp [*]
  right_inv
    | .inl 0 => by simp
    | .inl 1 => by simp [hne.symm]
    | .inr ⟨_, h0, h1⟩ => by simp [h0, h1]

private lemma det_elemMat2 {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ) :
    (elemMat2 i₀ i₁ a b c d).det = a * d - b * c := by
  rw [← Matrix.det_reindex_self (splitPairEquiv hne),
    show Matrix.reindex (splitPairEquiv hne) (splitPairEquiv hne) (elemMat2 i₀ i₁ a b c d) =
        Matrix.fromBlocks !![a, b; c, d] 0 0 1 by
      ext (x | ⟨x, hx0, hx1⟩) (y | ⟨y, hy0, hy1⟩)
      · fin_cases x <;> fin_cases y <;> simp [elemMat2, splitPairEquiv, hne, hne.symm]
      · fin_cases x <;> simp [elemMat2, splitPairEquiv, hy0, hy1, hy0.symm, hy1.symm]
      · fin_cases y <;> simp [elemMat2, splitPairEquiv, hx0, hx1]
      · by_cases h : x = y <;> simp [elemMat2, splitPairEquiv, hx0, hx1, hy0, hy1, h],
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two_of, Matrix.det_one, mul_one]

private def bezout2x2 (x y : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let g := Nat.gcd x y
  if g = 0 then (1, 0, 0, 1)
  else (Nat.gcdA x y, -((y / g : ℕ) : ℤ), Nat.gcdB x y, ((x / g : ℕ) : ℤ))

private lemma bezout2x2_det (x y : ℕ) :
    let t := bezout2x2 x y
    t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 := by
  dsimp only [bezout2x2]
  split_ifs with hg
  · norm_num
  refine mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg) ?_
  have hx : ((x / Nat.gcd x y : ℕ) : ℤ) * Nat.gcd x y = x := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hy : ((y / Nat.gcd x y : ℕ) : ℤ) * Nat.gcd x y = y := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  linear_combination Nat.gcdA x y * hx + Nat.gcdB x y * hy - Nat.gcd_eq_gcd_ab x y

private lemma bezout2x2_action_zmod {q : ℕ} [NeZero q] (x y : ZMod q) :
    let t := bezout2x2 x.val y.val
    x * (t.1 : ZMod q) + y * (t.2.2.1 : ZMod q) = ((Nat.gcd x.val y.val : ℕ) : ZMod q) := by
  dsimp only [bezout2x2]
  split_ifs with hg
  · obtain ⟨hx0, hy0⟩ := Nat.gcd_eq_zero_iff.mp hg
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hx0, hy0]
    simp
  · simpa only [eq_intCast, Int.cast_natCast, Int.cast_add, Int.cast_mul,
      ZMod.natCast_zmod_val] using
      (congrArg (Int.castRingHom (ZMod q)) (Nat.gcd_eq_gcd_ab x.val y.val)).symm

end UnimodularPrimitives

section GreedyAlgorithm

private structure ExtractState (n q : ℕ) where
  k : ℕ
  rowIdx : Fin n → ℕ
  rows : Matrix (Fin n) (Fin n) (ZMod q)
  U : Matrix (Fin n) (Fin n) ℤ

private def initExtractState (n q : ℕ) : ExtractState n q :=
  ⟨0, fun _ ↦ 0, 0, 1⟩

private def elimTailStep {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (j : Fin n) (U : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  if k < j.val then
    let w := v ᵥ* U.map (Int.castRingHom (ZMod q))
    U * elemMat2 ⟨k, hk⟩ j 1 (-((w j * g_inv).val : ℤ)) 0 1
  else U

private def elimTailAux {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ) : ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0 => U
  | m + 1 =>
      let U' := elimTailAux k hk g_inv v U m
      if hm : m < n then elimTailStep k hk g_inv v ⟨m, hm⟩ U' else U'

private abbrev phase1Good {n q : ℕ} (st : ExtractState n q) (hk1 : st.k + 1 < n)
    (v : Fin n → ZMod q) : Prop :=
  let w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
  Nat.Coprime (Nat.gcd (w ⟨st.k, by omega⟩).val (w ⟨st.k + 1, hk1⟩).val) q

private abbrev phase2Good {n q : ℕ} (st : ExtractState n q) (hk : st.k < n)
    (v : Fin n → ZMod q) : Prop :=
  let w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
  Nat.Coprime (w ⟨st.k, hk⟩).val q

private def bezoutElemMat {n : ℕ} (i0 i1 : Fin n) :
    ℤ × ℤ × ℤ × ℤ → Matrix (Fin n) (Fin n) ℤ
  | (a, b, c, d) => elemMat2 i0 i1 a b c d

private def extractStep {n q : ℕ} (st : ExtractState n q) (idx : ℕ)
    (v : Fin n → ZMod q) : ExtractState n q :=
  if hk1 : st.k + 1 < n then
    if phase1Good st hk1 v then
      let w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
      let i0 : Fin n := ⟨st.k, by omega⟩
      let i1 : Fin n := ⟨st.k + 1, hk1⟩
      let U1 := st.U * bezoutElemMat i0 i1 (bezout2x2 (w i0).val (w i1).val)
      let g := Nat.gcd (w i0).val (w i1).val
      { k := st.k + 1
        rowIdx := Function.update st.rowIdx i0 idx
        rows := Function.update st.rows i0 v
        U := elimTailAux st.k (by omega) ((g : ZMod q)⁻¹) v U1 n }
    else st
  else if hk : st.k < n then
    if phase2Good st hk v then
      let i0 : Fin n := ⟨st.k, hk⟩
      { k := st.k + 1
        rowIdx := Function.update st.rowIdx i0 idx
        rows := Function.update st.rows i0 v
        U := st.U }
    else st
  else st

private def extractFoldAux (n q start : ℕ) :
    ∀ m, (Fin m → Fin n → ZMod q) → ExtractState n q → ExtractState n q
  | 0, _, st => st
  | m + 1, A, st => extractFoldAux n q (start + 1) m (fun i ↦ A i.succ) (extractStep st start (A 0))

private lemma elimTailAux_ind {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) ℤ → Prop)
    (h0 : P U)
    (hstep : ∀ U' (j : Fin n), k < j.val → ∀ c : ℤ, P U' → P (U' * elemMat2 ⟨k, hk⟩ j 1 c 0 1)) :
    ∀ m, P (elimTailAux k hk g_inv v U m)
  | 0 => h0
  | m + 1 => by
      dsimp only [elimTailAux, elimTailStep]
      split_ifs with hm hkm
      · exact hstep _ _ hkm _ (elimTailAux_ind k hk g_inv v U P h0 hstep m)
      all_goals exact elimTailAux_ind k hk g_inv v U P h0 hstep m

private lemma elimTailAux_det {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) :
    (elimTailAux k hk g_inv v U m).det = U.det :=
  elimTailAux_ind k hk g_inv v U (fun M ↦ M.det = U.det) rfl
    (fun _ _ hkj _ ih ↦ by
      rw [Matrix.det_mul, det_elemMat2 (Fin.ne_of_lt hkj), ih]
      ring) m

private lemma extractStep_k_mono {n q : ℕ} (st : ExtractState n q) (idx : ℕ) (v : Fin n → ZMod q) :
    st.k ≤ (extractStep st idx v).k := by
  dsimp only [extractStep]
  split_ifs <;> simp

private lemma extractStep_det_one {n q : ℕ} (st : ExtractState n q) (idx : ℕ) (v : Fin n → ZMod q)
    (hdet : st.U.det = 1) : (extractStep st idx v).U.det = 1 := by
  dsimp only [extractStep]
  split_ifs
  · rw [elimTailAux_det, Matrix.det_mul, hdet, bezoutElemMat,
      det_elemMat2 (Fin.ne_of_lt (by simp)), bezout2x2_det, one_mul]
  all_goals exact hdet

private lemma extractFoldAux_congr {n q start : ℕ} :
    ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (A₁ : Fin m₁ → Fin n → ZMod q)
      (A₂ : Fin m₂ → Fin n → ZMod q), (∀ i : Fin m₁, A₁ i = A₂ (Fin.cast hm i)) →
      ∀ st : ExtractState n q,
        extractFoldAux n q start m₁ A₁ st = extractFoldAux n q start m₂ A₂ st
  | _, _, rfl, _, _, hA, _ => congrArg (extractFoldAux n q start _ · _) (funext hA)

private lemma extractFoldAux_k_mono {n q start : ℕ} :
    ∀ (m : ℕ) (A : Fin m → Fin n → ZMod q) (st : ExtractState n q),
      st.k ≤ (extractFoldAux n q start m A st).k
  | 0, _, _ => le_rfl
  | m + 1, A, st =>
      (extractStep_k_mono st start (A 0)).trans (extractFoldAux_k_mono m _ _)

private lemma extractFoldAux_append {n q start : ℕ} :
    ∀ (m₁ m₂ : ℕ) (A₁ : Fin m₁ → Fin n → ZMod q) (A₂ : Fin m₂ → Fin n → ZMod q)
      (st : ExtractState n q),
      extractFoldAux n q start (m₁ + m₂) (Fin.append A₁ A₂) st =
        extractFoldAux n q (start + m₁) m₂ A₂ (extractFoldAux n q start m₁ A₁ st)
  | 0, m₂, A₁, A₂, st => by
      rw [Subsingleton.elim A₁ Fin.elim0, Fin.elim0_append]
      exact extractFoldAux_congr (Nat.zero_add m₂) _ A₂ (fun _ ↦ rfl) st
  | m₁ + 1, m₂, A₁, A₂, st => by
      rw [← Fin.cons_self_tail A₁, Fin.append_cons,
        extractFoldAux_congr (Nat.add_right_comm m₁ 1 m₂)
          (Fin.cons (A₁ 0) (Fin.append (Fin.tail A₁) A₂) ∘ Fin.cast _) _ (fun _ ↦ rfl)]
      simp only [extractFoldAux, Fin.cons_zero, Fin.cons_succ, extractFoldAux_append,
        Nat.add_assoc, Nat.add_comm 1 m₁]

private lemma elimTailAux_v_spec {n q : ℕ} [NeZero q] (k : ℕ) (hk : k < n) (g : ℕ)
    (hg : Nat.Coprime g q) (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ)
    (hwk : (v ᵥ* U.map (Int.castRingHom (ZMod q))) ⟨k, hk⟩ = (g : ZMod q)) :
    ∀ m,
      (v ᵥ* (elimTailAux k hk ((g : ZMod q)⁻¹) v U m).map (Int.castRingHom (ZMod q))) ⟨k, hk⟩ =
          (g : ZMod q) ∧
        ∀ l : Fin n, k < l.val → l.val < m →
          (v ᵥ* (elimTailAux k hk ((g : ZMod q)⁻¹) v U m).map (Int.castRingHom (ZMod q))) l = 0
  | 0 => ⟨hwk, fun _ _ hl ↦ absurd hl (Nat.not_lt_zero _)⟩
  | m + 1 => by
      obtain ⟨ihk, ihl⟩ := elimTailAux_v_spec k hk g hg v U hwk m
      dsimp only [elimTailAux, elimTailStep]
      split_ifs with hm_lt hkm
      · have hne : (⟨k, hk⟩ : Fin n) ≠ ⟨m, hm_lt⟩ := Fin.ne_of_lt hkm
        rw [Matrix.map_mul, ← Matrix.vecMul_vecMul]
        refine ⟨by simp only [vecMul_elemMat2_apply hne, ↓reduceIte, ihk, Int.cast_one,
            Int.cast_zero, mul_one, mul_zero, add_zero], fun l hkl hlm ↦ ?_⟩
        rw [vecMul_elemMat2_apply hne]
        split_ifs with hlk hlm_eq
        · grind
        · rw [ihk, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one, mul_one,
            mul_neg, ← mul_assoc, mul_comm (g : ZMod q), mul_assoc,
            ZMod.coe_mul_inv_eq_one g hg, mul_one, neg_add_cancel]
        · exact ihl l hkl (by grind)
      all_goals exact ⟨ihk, fun l hkl hlm ↦ ihl l hkl (by omega)⟩

private def StateInv {n q : ℕ} (m₀ start : ℕ) (A : Fin m₀ → Fin n → ZMod q)
    (st : ExtractState n q) : Prop :=
  st.k ≤ n ∧
  st.U.det = 1 ∧
  (∀ i : Fin n, i.val < st.k →
    ∃ hi : st.rowIdx i < m₀, st.rowIdx i < start ∧
      (∀ l : Fin n, i.val < l.val →
        (A ⟨st.rowIdx i, hi⟩ ᵥ* st.U.map (Int.castRingHom (ZMod q))) l = 0) ∧
      IsUnit ((A ⟨st.rowIdx i, hi⟩ ᵥ* st.U.map (Int.castRingHom (ZMod q))) i)) ∧
  (∀ i j : Fin n, i.val < j.val → j.val < st.k → st.rowIdx i < st.rowIdx j)

private lemma StateInv.mono_start {n q m₀ start : ℕ} {A : Fin m₀ → Fin n → ZMod q}
    {st : ExtractState n q} (hinv : StateInv m₀ start A st) :
    StateInv m₀ (start + 1) A st := by
  rcases hinv with ⟨hk, hdet, hrows, hmono⟩
  exact ⟨hk, hdet, fun i hi ↦ (hrows i hi).imp fun _ h ↦ ⟨by omega, h.2⟩, hmono⟩

private lemma StateInv.push_row {n q m₀ start : ℕ} {A : Fin m₀ → Fin n → ZMod q}
    {st : ExtractState n q} (hinv : StateInv m₀ start A st) (hstart : start < m₀) (hk : st.k < n)
    (U' : Matrix (Fin n) (Fin n) ℤ) (hdet' : U'.det = 1)
    (hpres : ∀ r : Fin n → ZMod q,
      (∀ l : Fin n, st.k ≤ l.val → (r ᵥ* st.U.map (Int.castRingHom (ZMod q))) l = 0) →
      r ᵥ* U'.map (Int.castRingHom (ZMod q)) = r ᵥ* st.U.map (Int.castRingHom (ZMod q)))
    (hv_tri : ∀ l : Fin n, st.k < l.val →
      (A ⟨start, hstart⟩ ᵥ* U'.map (Int.castRingHom (ZMod q))) l = 0)
    (hv_diag : IsUnit ((A ⟨start, hstart⟩ ᵥ* U'.map (Int.castRingHom (ZMod q))) ⟨st.k, hk⟩)) :
    StateInv m₀ (start + 1) A
      ⟨st.k + 1, Function.update st.rowIdx ⟨st.k, hk⟩ start,
        Function.update st.rows ⟨st.k, hk⟩ (A ⟨start, hstart⟩), U'⟩ := by
  rcases hinv with ⟨_, _, hrows, hmono⟩
  dsimp only [StateInv]
  refine ⟨by omega, hdet', fun i hi ↦ ?_, fun i j hij hj ↦ ?_⟩
  · simp only [Function.update_apply]
    split_ifs with hie
    · subst hie
      exact ⟨hstart, by omega, hv_tri, hv_diag⟩
    · obtain ⟨h0, h1, htri, hdiag⟩ := hrows i (by grind)
      have hU := hpres _ fun l hl ↦ htri l (by grind)
      exact ⟨h0, by omega, fun l hil ↦ (congrFun hU l).trans (htri l hil), hU ▸ hdiag⟩
  · rw [Function.update_of_ne (by grind), Function.update_apply]
    split_ifs with hj0
    · exact (hrows i (by grind)).choose_spec.1
    · exact hmono i j hij (by grind)

private lemma extractStep_preserves_inv {n q m₀ start : ℕ} [NeZero q]
    (hstart : start < m₀) (A : Fin m₀ → Fin n → ZMod q) {st : ExtractState n q}
    (hinv : StateInv m₀ start A st) :
    StateInv m₀ (start + 1) A (extractStep st start (A ⟨start, hstart⟩)) := by
  dsimp only [extractStep]
  split_ifs with hk1 hgood1 hk hgood2
  · set v := A ⟨start, hstart⟩
    set w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
    set b := bezout2x2 (w ⟨st.k, by omega⟩).val (w ⟨st.k + 1, hk1⟩).val
    set U1 := st.U * bezoutElemMat ⟨st.k, by omega⟩ ⟨st.k + 1, hk1⟩ b
    have hne : (⟨st.k, by omega⟩ : Fin n) ≠ ⟨st.k + 1, hk1⟩ := Fin.ne_of_lt (by simp)
    have hw1_k : (v ᵥ* U1.map (Int.castRingHom (ZMod q))) ⟨st.k, by omega⟩ =
        (Nat.gcd (w ⟨st.k, by omega⟩).val (w ⟨st.k + 1, hk1⟩).val : ZMod q) := by
      simp only [U1, Matrix.map_mul, ← Matrix.vecMul_vecMul, bezoutElemMat,
        vecMul_elemMat2_apply hne, ↓reduceIte]
      exact bezout2x2_action_zmod (w ⟨st.k, by omega⟩) (w ⟨st.k + 1, hk1⟩)
    have hv := elimTailAux_v_spec st.k (by omega) _ hgood1 v U1 hw1_k n
    exact hinv.push_row hstart (by omega) _
      (by rw [elimTailAux_det, Matrix.det_mul, hinv.2.1, bezoutElemMat, det_elemMat2 hne,
        bezout2x2_det, one_mul])
      (fun r hr ↦ elimTailAux_ind st.k (by omega) _ v U1
        (fun M ↦ r ᵥ* M.map (Int.castRingHom (ZMod q)) = r ᵥ* st.U.map (Int.castRingHom (ZMod q)))
        (vecMul_mul_elemMat2_of_zero hne st.U b.1 b.2.1 b.2.2.1 b.2.2.2 r
          (hr _ le_rfl) (hr _ (by simp)))
        (fun _ _ hkj _ ih ↦ (vecMul_mul_elemMat2_of_zero (Fin.ne_of_lt hkj) _ _ _ _ _ r
          (ih ▸ hr _ le_rfl) (ih ▸ hr _ hkj.le)).trans ih) n)
      (fun l hil ↦ hv.2 l hil l.isLt) (hv.1 ▸ (ZMod.isUnit_iff_coprime _ q).mpr hgood1)
  · exact hinv.mono_start
  · exact hinv.push_row hstart hk st.U hinv.2.1 (fun _ _ ↦ rfl) (fun _ hil ↦ by omega)
      (ZMod.natCast_zmod_val ((A ⟨start, hstart⟩ ᵥ* st.U.map (Int.castRingHom (ZMod q))) _) ▸
        (ZMod.isUnit_iff_coprime _ q).mpr hgood2)
  all_goals exact hinv.mono_start

private lemma extractFoldAux_preserves_inv {n q m₀ : ℕ} [NeZero q] :
    ∀ (m start : ℕ) (hsm : start + m ≤ m₀) (A : Fin m₀ → Fin n → ZMod q) (st : ExtractState n q),
      StateInv m₀ start A st →
      StateInv m₀ (start + m) A
        (extractFoldAux n q start m (fun i ↦ A ⟨start + i.val, by omega⟩) st)
  | 0, _, _, _, _, hinv => hinv
  | m + 1, start, hsm, A, st, hinv => by
      simp only [extractFoldAux, Fin.val_zero, add_zero]
      rw [show start + (m + 1) = start + 1 + m by omega,
        extractFoldAux_congr rfl _ (fun i ↦ A ⟨start + 1 + i.val, by omega⟩)
          fun i ↦ congrArg A (Fin.ext (by grind))]
      exact extractFoldAux_preserves_inv m (start + 1) (by omega) A _
        (extractStep_preserves_inv (by omega) A hinv)

private lemma extractFoldAux_preserves_inv_zero {n q m₀ : ℕ} [NeZero q]
    (A : Fin m₀ → Fin n → ZMod q) :
    StateInv m₀ m₀ A (extractFoldAux n q 0 m₀ A (initExtractState n q)) := by
  have hres := extractFoldAux_preserves_inv m₀ 0 (by omega) A (initExtractState n q)
    ⟨Nat.zero_le n, Matrix.det_one, by simp [initExtractState], by simp [initExtractState]⟩
  rw [extractFoldAux_congr rfl _ A fun i ↦ congrArg A (Fin.ext (Nat.zero_add _))] at hres
  simpa only [Nat.zero_add] using hres

/-- Deterministic greedy extraction of an invertible `n × n` submatrix of rows of `A`
(after [BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13, p. 8). Returns an injective row
selector `Fin n → Fin m₀` when `k = n` is reached, and `none` otherwise. -/
public def extractInvertibleSubmatrix (m₀ n q : ℕ) (A : Fin m₀ → Fin n → ZMod q) :
    Option (Fin n → Fin m₀) :=
  let st := extractFoldAux n q 0 m₀ A (initExtractState n q)
  if _hk : st.k = n then
    if hidx : ∀ i : Fin n, st.rowIdx i < m₀ then some (fun i ↦ ⟨st.rowIdx i, hidx i⟩)
    else none
  else none

private lemma extractFoldAux_zero_k :
    ∀ (m start q : ℕ) (A : Fin m → Fin 0 → ZMod q) (st : ExtractState 0 q),
      (extractFoldAux 0 q start m A st).k = st.k
  | 0, _, _, _, _ => rfl
  | m + 1, start, q, A, st => by
      simpa [extractFoldAux, extractStep] using
        extractFoldAux_zero_k m (start + 1) q (fun i ↦ A i.succ) st

/-- For `n = 0`, `extractInvertibleSubmatrix` vacuously succeeds and returns `some Fin.elim0`. -/
public theorem extractInvertibleSubmatrix_zero (m₀ q : ℕ) (A : Fin m₀ → Fin 0 → ZMod q) :
    extractInvertibleSubmatrix m₀ 0 q A = some Fin.elim0 := by
  simp only [extractInvertibleSubmatrix, extractFoldAux_zero_k, initExtractState, ↓reduceDIte,
    IsEmpty.forall_iff]
  exact congrArg some (funext fun i ↦ i.elim0)

/-- If `extractInvertibleSubmatrix m₀ n q A = some idx`, then `idx` is strictly monotone (hence
injective) and `Matrix.of (fun i ↦ A (idx i))` has unit determinant over `ZMod q`. -/
public theorem isUnit_det_of_extractInvertibleSubmatrix {m₀ n q : ℕ} [NeZero q]
    (A : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A = some idx) :
    StrictMono idx ∧ Function.Injective idx ∧
      IsUnit (Matrix.of (fun i ↦ A (idx i))).det := by
  obtain ⟨_, hdet, hrows, hmono⟩ := extractFoldAux_preserves_inv_zero A
  set st := extractFoldAux n q 0 m₀ A (initExtractState n q)
  obtain ⟨hk_eq, hlt, rfl⟩ : st.k = n ∧ ∃ h : ∀ i, st.rowIdx i < m₀,
      (fun i ↦ ⟨st.rowIdx i, h i⟩) = idx := by simpa [extractInvertibleSubmatrix] using hsome
  have hstrict : StrictMono (fun i ↦ (⟨st.rowIdx i, hlt i⟩ : Fin m₀)) :=
    fun i j hij ↦ hmono i j hij (by omega)
  refine ⟨hstrict, hstrict.injective, ?_⟩
  let M := Matrix.of (fun i : Fin n ↦ A ⟨st.rowIdx i, hlt i⟩)
  have hU : (st.U.map (Int.castRingHom (ZMod q))).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_one]
  rw [← mul_one M.det, ← hU, ← Matrix.det_mul, ← Matrix.det_transpose,
    Matrix.det_of_isUpperTriangular]
  · exact IsUnit.prod_univ_iff.mpr fun i ↦ (hrows i (by omega)).choose_spec.2.2
  · exact fun i j hij ↦ (hrows j (by omega)).choose_spec.2.1 i hij

end GreedyAlgorithm

section UniformCounting

private instance primeFactorPow_neZero {q : ℕ} (p : q.primeFactors) :
    NeZero (p.val ^ q.factorization p.val) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩

private lemma dvd_primeFactorPow {q : ℕ} (hq : q ≠ 0) (p : q.primeFactors) :
    p.val ∣ p.val ^ q.factorization p.val :=
  dvd_pow_self _ ((Nat.prime_of_mem_primeFactors p.property).factorization_pos_of_dvd hq
    (Nat.dvd_of_mem_primeFactors p.property)).ne'

private lemma dvd_zmodEquivPi_iff {q : ℕ} (hq : q ≠ 0) (x : ZMod q) (p : q.primeFactors) :
    p.val ∣ (ZMod.equivPi q hq x p).val ↔ p.val ∣ x.val := by
  have : NeZero q := ⟨hq⟩
  have heq : ZMod.equivPi q hq x p = (x.val : ZMod (p.val ^ q.factorization p.val)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rfl
  rw [heq, ZMod.val_natCast, Nat.dvd_mod_iff (dvd_primeFactorPow hq p)]

private lemma coprime_gcd_pair_iff_primeFactors {q : ℕ} (hq : q ≠ 0) (x y : ZMod q) :
    Nat.Coprime (Nat.gcd x.val y.val) q ↔
      ∀ p : q.primeFactors,
        ¬ (p.val ∣ (ZMod.equivPi q hq x p).val ∧ p.val ∣ (ZMod.equivPi q hq y p).val) := by
  rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
  simp [dvd_zmodEquivPi_iff hq, ← Nat.dvd_gcd_iff, Nat.mem_primeFactors, hq, Nat.gcd_comm q]

private lemma prob_pair_not_both_dvd {p m : ℕ} [NeZero m] (hp : p ≠ 0) (hdvd : p ∣ m) :
    ((Finset.univ.filter fun ab : ZMod m × ZMod m ↦
      ¬ (p ∣ ab.1.val ∧ p ∣ ab.2.val)).card : ℝ) / (m : ℝ) ^ 2 =
      1 - (p : ℝ)⁻¹ ^ 2 := by
  have hcard : (Finset.univ.filter fun ab : ZMod m × ZMod m ↦
      ¬ (p ∣ ab.1.val ∧ p ∣ ab.2.val)).card = m ^ 2 - (m / p) ^ 2 := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      show Finset.univ.filter (fun ab : ZMod m × ZMod m ↦ p ∣ ab.1.val ∧ p ∣ ab.2.val) =
        (Finset.univ.filter fun u : ZMod m ↦ p ∣ u.val) ×ˢ
          (Finset.univ.filter fun v : ZMod m ↦ p ∣ v.val) from Finset.ext fun _ ↦ by simp,
      Finset.card_product, ZMod.card_filter_dvd_val hdvd]
    simp [ZMod.card, sq]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [hcard, Nat.cast_sub (Nat.pow_le_pow_left (Nat.div_le_self _ _) 2)]
  simp only [Nat.cast_pow, Nat.cast_div hdvd hp_ne]
  field_simp

private lemma card_filter_equiv_pi {β ι : Type*} [Fintype β] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (e : β ≃ ∀ i, α i)
    (Q : β → Prop) (P : ∀ i, α i → Prop) [DecidablePred Q] [∀ i, DecidablePred (P i)]
    (hiff : ∀ x, Q x ↔ ∀ i, P i (e x i)) :
    (Finset.univ.filter Q).card = ∏ i, (Finset.univ.filter fun a : α i ↦ P i a).card := by
  classical
  rw [← Fintype.card_subtype,
    Fintype.card_congr ((Equiv.subtypeEquiv e hiff).trans (Equiv.subtypePiEquivPi (p := P))),
    Fintype.card_pi]
  simp only [Fintype.card_subtype]

private lemma prob_gcd_pair_coprime_eq (q : ℕ) [NeZero q] :
    ((Finset.univ.filter fun uv : ZMod q × ZMod q ↦
        Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q).card : ℝ) / (q : ℝ) ^ 2 =
      ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2) := by
  classical
  have hq : q ≠ 0 := NeZero.ne q
  let m (p : ℕ) := p ^ q.factorization p
  let e : (ZMod q × ZMod q) ≃ ∀ p : q.primeFactors, ZMod (m p) × ZMod (m p) :=
    (Equiv.prodCongr (ZMod.equivPi q hq).toEquiv (ZMod.equivPi q hq).toEquiv).trans
      (Equiv.arrowProdEquivProdArrow q.primeFactors _ _).symm
  have hcard := card_filter_equiv_pi e
    (fun uv : ZMod q × ZMod q ↦ Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q)
    (fun (p : q.primeFactors) (ab : ZMod (m p) × ZMod (m p)) ↦
      ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val))
    fun uv ↦ coprime_gcd_pair_iff_primeFactors hq uv.1 uv.2
  have hq_prod : ∏ p : q.primeFactors, (m p : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
    rw [Finset.prod_coe_sort q.primeFactors (fun p ↦ (m p : ℝ) ^ 2), Finset.prod_pow,
      ← Nat.cast_prod,
      show ∏ i ∈ q.primeFactors, m i = q from Nat.prod_factorization_pow_eq_self hq]
  rw [hcard, Nat.cast_prod, ← hq_prod, ← Finset.prod_div_distrib,
    Finset.prod_congr rfl fun p _ ↦
      prob_pair_not_both_dvd (Nat.prime_of_mem_primeFactors p.property).ne_zero
        (dvd_primeFactorPow hq p)]
  exact Finset.prod_coe_sort q.primeFactors (fun p ↦ 1 - (p : ℝ)⁻¹ ^ 2)

private noncomputable def vecMulEquiv {n q : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hdet : U.det = 1) :
    (Fin n → ZMod q) ≃ (Fin n → ZMod q) :=
  let M := U.map (Int.castRingHom (ZMod q))
  have hM : IsUnit M.det := by
    dsimp only [M]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_one]
    exact isUnit_one
  { toFun := fun v ↦ v ᵥ* M
    invFun := fun w ↦ w ᵥ* M⁻¹
    left_inv := fun v ↦ by
      dsimp only
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM, Matrix.vecMul_one]
    right_inv := fun w ↦ by
      dsimp only
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hM, Matrix.vecMul_one] }

private def coordPairEquiv {n q : ℕ} (k₁ k₂ : Fin n) (hne : k₁ ≠ k₂) :
    (Fin n → ZMod q) ≃ (ZMod q × ZMod q) × ({j : Fin n // j ≠ k₁ ∧ j ≠ k₂} → ZMod q) :=
  ((Equiv.arrowCongr (splitPairEquiv hne) (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (finTwoArrowEquiv (ZMod q)) (Equiv.refl _))

private lemma card_phase1_good_ge {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hk1 : st.k + 1 < n) (hdet : st.U.det = 1) :
    (3 / 5 : ℝ) ≤
      ((Finset.univ.filter fun v : Fin n → ZMod q ↦ phase1Good st hk1 v).card : ℝ) /
        (Fintype.card (Fin n → ZMod q) : ℝ) := by
  classical
  let e := (vecMulEquiv st.U hdet (q := q)).trans
    (coordPairEquiv ⟨st.k, by omega⟩ ⟨st.k + 1, hk1⟩ (Fin.ne_of_lt (by simp)))
  have hfst := congrArg ENNReal.toReal <|
    PMF.toOuterMeasure_uniformOfFintype_fst e
      fun ab : ZMod q × ZMod q ↦ Nat.Coprime (Nat.gcd ab.1.val ab.2.val) q
  simp only [PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq,
    Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow] at hfst
  convert (three_fifths_lt_six_div_pi_sq.le.trans (prod_primeFactors_one_sub_sq_inv_ge q)).trans_eq
    ((prob_gcd_pair_coprime_eq q).symm.trans hfst.symm)
  all_goals rfl

private lemma toOuterMeasure_phase2_bad_eq {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hk : st.k < n) (hdet : st.U.det = 1) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
      {v | ¬ phase2Good st hk v} = ENNReal.ofReal (1 - (Nat.totient q : ℝ) / q) := by
  classical
  let e := (vecMulEquiv st.U hdet (q := q)).trans (Equiv.piSplitAt ⟨st.k, hk⟩ fun _ ↦ ZMod q)
  refine (PMF.toOuterMeasure_uniformOfFintype_fst e fun x : ZMod q ↦ ¬ Nat.Coprime x.val q).trans ?_
  rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
  congr 1
  have hcompl := PMF.toOuterMeasure_toReal_add_compl (PMF.uniformOfFintype (ZMod q))
    {x : ZMod q | Nat.Coprime x.val q}
  rw [Set.compl_ofPred, PMF.toOuterMeasure_uniformOfFintype_toReal, ZMod.card] at hcompl
  simp only [Set.mem_ofPred_eq] at hcompl
  rw [← Fintype.card_subtype, Fintype.card_congr ZMod.unitsEquivCoprime.symm,
    ZMod.card_units_eq_totient] at hcompl
  linarith

end UniformCounting

section AdaptiveChernoff

private def phase1StepInd {n q : ℕ} (st : ExtractState n q) (v : Fin n → ZMod q) : ℕ :=
  if hk1 : st.k + 1 < n then if phase1Good st hk1 v then 1 else 0 else 1

private def countPhase1 (n q start : ℕ) :
    ∀ m, (Fin m → Fin n → ZMod q) → ExtractState n q → ℕ
  | 0, _, _ => 0
  | m + 1, A, st => phase1StepInd st (A 0) +
      countPhase1 n q (start + 1) m (fun i ↦ A i.succ) (extractStep st start (A 0))

private lemma countPhase1_add_k_eq {n q : ℕ} :
    ∀ (m start : ℕ) (A : Fin m → Fin n → ZMod q) (st : ExtractState n q),
      (extractFoldAux n q start m A st).k + 1 < n →
      countPhase1 n q start m A st + st.k = (extractFoldAux n q start m A st).k
  | 0, _, _, _, _ => by simp [countPhase1, extractFoldAux]
  | m + 1, start, A, st, hfin => by
      have hlt_st : st.k + 1 < n := by
        linarith [extractFoldAux_k_mono (start := start) (m + 1) A st]
      have hstep : (extractStep st start (A 0)).k = st.k + phase1StepInd st (A 0) := by
        simp only [extractStep, phase1StepInd, hlt_st, ↓reduceDIte]
        split_ifs <;> rfl
      dsimp only [countPhase1, extractFoldAux] at hfin ⊢
      linarith [countPhase1_add_k_eq m (start + 1) (fun i ↦ A i.succ)
        (extractStep st start (A 0)) hfin]

private lemma phase1_one_step_exp_le {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hdet : st.U.det = 1) :
    ∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ)) ≤
      (5 / 8 : ℝ) * Fintype.card (Fin n → ZMod q) := by
  have hexp1 : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  by_cases hk1 : st.k + 1 < n
  · have hpg := (le_div_iff₀ (by positivity)).mp (card_phase1_good_ge st hk1 hdet)
    have hsum : ∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ)) ≤
        ∑ v : Fin n → ZMod q, (1 - if phase1Good st hk1 v then (5 / 8 : ℝ) else 0) :=
      Finset.sum_le_sum fun v _ ↦ by
        simp only [phase1StepInd, hk1, ↓reduceDIte]
        split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero, neg_zero, Real.exp_zero] <;> linarith
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Finset.sum_ite] at hsum
    linarith
  · simp only [phase1StepInd, hk1, ↓reduceDIte, Nat.cast_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    nlinarith

private lemma phase1_exp_moment_le {n q : ℕ} [NeZero q] :
    ∀ (m start : ℕ) (st : ExtractState n q), st.U.det = 1 →
      ∑ A : Fin m → Fin n → ZMod q, Real.exp (-(countPhase1 n q start m A st : ℝ)) ≤
        ((5 / 8 : ℝ) * Fintype.card (Fin n → ZMod q)) ^ m
  | 0, _, _, _ => by simp [countPhase1]
  | m + 1, start, st, hdet => by
      let V := Fin n → ZMod q
      rw [← (Fin.consEquiv fun _ ↦ V).sum_comp, Fintype.sum_prod_type, pow_succ']
      simp only [Fin.consEquiv_apply, countPhase1, Fin.cons_zero, Fin.cons_succ, Nat.cast_add,
        neg_add, Real.exp_add, ← Finset.mul_sum]
      refine (Finset.sum_le_sum fun v₀ _ ↦ mul_le_mul_of_nonneg_left
        (phase1_exp_moment_le m (start + 1) _ (extractStep_det_one st start v₀ hdet))
        (Real.exp_pos _).le).trans ?_
      rw [← Finset.sum_mul]
      gcongr
      exact phase1_one_step_exp_le st hdet

private lemma phase1_fail_prob_le {n q m₁ : ℕ} [NeZero q] {t₁ : ℝ} (ht₁ : 4 ≤ t₁)
    (hm₁ : t₁ * n ≤ m₁) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin m₁ → Fin n → ZMod q)).toOuterMeasure
      {A | (extractFoldAux n q 0 m₁ A (initExtractState n q)).k + 1 < n} ≤
      ENNReal.ofReal (Real.exp (-t₁ * n / 16)) := by
  classical
  let V := Fin n → ZMod q
  let B := Finset.univ.filter fun A : Fin m₁ → V ↦
    (extractFoldAux n q 0 m₁ A (initExtractState n q)).k + 1 < n
  rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _),
    PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr <|
    le_of_mul_le_mul_right ?_ (Real.exp_pos (-(n : ℝ))))
  calc (B.card : ℝ) * Real.exp (-(n : ℝ))
      ≤ ∑ A : Fin m₁ → V, Real.exp (-(countPhase1 n q 0 m₁ A (initExtractState n q) : ℝ)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine (Finset.sum_le_sum fun A hA ↦ Real.exp_le_exp.mpr ?_).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le)
        have hk := (Finset.mem_filter.mp hA).2
        have hcnt := countPhase1_add_k_eq m₁ 0 A _ hk
        cast_linarith
    _ ≤ ((5 / 8 : ℝ) * Fintype.card V) ^ m₁ :=
        phase1_exp_moment_le m₁ 0 (initExtractState n q) Matrix.det_one
    _ ≤ Real.exp (-t₁ * n / 16) * (Fintype.card V : ℝ) ^ m₁ * Real.exp (-(n : ℝ)) := by
        rw [mul_pow, mul_right_comm, ← Real.exp_add]
        gcongr
        simpa [show (1 - 3 / 8 : ℝ) = 5 / 8 by norm_num, neg_add, neg_div, add_comm] using
          Real.one_sub_pow_le_exp (p := (3 / 8 : ℝ)) (c := (n : ℝ) + t₁ * n / 16) (R := m₁)
            (by norm_num) (by nlinarith)

private lemma phase2_fail_prob_ind {n q : ℕ} [NeZero q] (m start : ℕ) (st : ExtractState n q)
    (hdet : st.U.det = 1) (hk : n ≤ st.k + 1) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toOuterMeasure
      {A | (extractFoldAux n q start m A st).k < n} ≤
      (ENNReal.ofReal (1 - (Nat.totient q : ℝ) / q)) ^ m := by
  classical
  by_cases hkn : st.k < n
  · have hnot1 : ¬ st.k + 1 < n := by omega
    have hall : ∀ {m start} {A : Fin m → Fin n → ZMod q},
        (extractFoldAux n q start m A st).k < n → ∀ i, ¬ phase2Good st hkn (A i) := by
      intro m
      induction m with
      | zero => exact fun _ i ↦ i.elim0
      | succ m ih =>
        intro start A hlt
        by_cases hgood : phase2Good st hkn (A 0)
        · refine absurd (le_trans ?_ (extractFoldAux_k_mono m _ _)) (not_le.mpr hlt)
          simp only [extractStep, hnot1, ↓reduceDIte, hkn,
            ite_eq_left_iff.mpr fun h ↦ absurd hgood h]
          exact hk
        · exact Fin.cases hgood (ih (by
            rwa [extractFoldAux, show extractStep st start (A 0) = st by
              simp [extractStep, hnot1, hkn, hgood]] at hlt))
    refine (MeasureTheory.measure_mono (t := {A | ∀ i : Fin m, ¬ phase2Good st hkn (A i)})
        fun A hA ↦ hall (A := A) hA).trans_eq ?_
    rw [PMF.toOuterMeasure_uniformOfFintype, ← toOuterMeasure_phase2_bad_eq st hkn hdet,
      PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      ENNReal.inv_pow, mul_pow, ← Nat.cast_pow]
    congr 2
    rw [card_filter_equiv_pi (Equiv.refl _) (· ∈ {A | ∀ i : Fin m, ¬ phase2Good st hkn (A i)})
      (fun (_ : Fin m) v ↦ v ∈ {v | ¬ phase2Good st hkn v}) fun _ ↦ Iff.rfl,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [(_root_.PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr (Set.disjoint_left.mpr fun A _ hA ↦
      not_lt.mpr ((not_lt.mp hkn).trans (extractFoldAux_k_mono m A st)) hA)]
    exact zero_le

private def extractPrefixEquiv (n q m₁ m₂ m₀ : ℕ) (hm₀ : m₁ + m₂ ≤ m₀) :
    (Fin m₀ → Fin n → ZMod q) ≃
      ((Fin m₁ → Fin n → ZMod q) × (Fin m₂ → Fin n → ZMod q)) ×
        (Fin (m₀ - (m₁ + m₂)) → Fin n → ZMod q) :=
  ((Equiv.piCongrLeft' (fun _ ↦ Fin n → ZMod q) (finCongr (Nat.add_sub_of_le hm₀).symm)).trans
    (Fin.appendEquiv (m₁ + m₂) (m₀ - (m₁ + m₂))).symm).trans
    (Equiv.prodCongr (Fin.appendEquiv m₁ m₂).symm (Equiv.refl _))

private lemma extractFoldAux_prefix_lt_of_lt {n q m₁ m₂ m₀ : ℕ} (hm₀ : m₁ + m₂ ≤ m₀)
    (A : Fin m₀ → Fin n → ZMod q)
    (hA : (extractFoldAux n q 0 m₀ A (initExtractState n q)).k < n) :
    (extractFoldAux n q m₁ m₂ (extractPrefixEquiv n q m₁ m₂ m₀ hm₀ A).1.2
      (extractFoldAux n q 0 m₁ (extractPrefixEquiv n q m₁ m₂ m₀ hm₀ A).1.1
        (initExtractState n q))).k < n := by
  let eTot := extractPrefixEquiv n q m₁ m₂ m₀ hm₀
  rw [extractFoldAux_congr (Nat.add_sub_of_le hm₀).symm A
      (Fin.append (Fin.append (eTot A).1.1 (eTot A).1.2) (eTot A).2)
      (fun i ↦ by
        simpa [eTot, extractPrefixEquiv, Fin.appendEquiv] using
          (congrFun (eTot.symm_apply_apply A) i).symm) _,
    extractFoldAux_append, zero_add, extractFoldAux_append, zero_add] at hA
  exact lt_of_le_of_lt (extractFoldAux_k_mono _ _ _) hA

private lemma one_sub_totient_pow_le_exp {q m₂ : ℕ} [NeZero q] (hq : 25 ≤ q) {t₂ : ℝ}
    (hm₂ : t₂ * Real.log (Real.log q) ≤ m₂) :
    (ENNReal.ofReal (1 - (Nat.totient q : ℝ) / q)) ^ m₂ ≤
      ENNReal.ofReal (Real.exp (-t₂ / 4)) := by
  have htot_le : (Nat.totient q : ℝ) / q ≤ 1 :=
    (div_le_one (by exact_mod_cast NeZero.pos q)).mpr (by exact_mod_cast Nat.totient_le q)
  have hll := log_log_pos_of_three_le (by omega : 3 ≤ q)
  have hphi := (div_le_iff₀ (by positivity)).mp (inv_four_log_log_le_totient_div hq)
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr htot_le), neg_div]
  exact ENNReal.ofReal_le_ofReal (Real.one_sub_pow_le_exp htot_le (by nlinarith))

/-- Adaptive failure bound for `extractInvertibleSubmatrix`
(after [BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13, p. 8): for `q ≥ 25`, `t₁ ≥ 4`, and
`m₀ ≥ m₁ + m₂` with `m₁ ≥ t₁ n` and `m₂ ≥ t₂ ln ln q`, `extractInvertibleSubmatrix` returns `none`
with probability at most `exp (-t₁ n / 16) + exp (-t₂ / 4)`. -/
public theorem prob_extractInvertibleSubmatrix_fail_le {q n m₁ m₂ m₀ : ℕ} [NeZero q]
    (hq : 25 ≤ q) {t₁ t₂ : ℝ} (ht₁ : 4 ≤ t₁)
    (hm₁ : t₁ * n ≤ m₁) (hm₂ : t₂ * Real.log (Real.log q) ≤ m₂) (hm₀ : m₁ + m₂ ≤ m₀) :
    ((PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
      {A | extractInvertibleSubmatrix m₀ n q A = none}).toReal ≤
      Real.exp (-t₁ * n / 16) + Real.exp (-t₂ / 4) := by
  classical
  let eTot := extractPrefixEquiv n q m₁ m₂ m₀ hm₀
  let bad (A₁ : Fin m₁ → Fin n → ZMod q) (A₂ : Fin m₂ → Fin n → ZMod q) : Prop :=
    (extractFoldAux n q m₁ m₂ A₂ (extractFoldAux n q 0 m₁ A₁ (initExtractState n q))).k < n
  have hsub : {A : Fin m₀ → Fin n → ZMod q | extractInvertibleSubmatrix m₀ n q A = none} ⊆
      {A | bad (eTot A).1.1 (eTot A).1.2} := fun A hA ↦
    extractFoldAux_prefix_lt_of_lt hm₀ A <| by
      obtain ⟨hk_le, _, hrows, _⟩ := extractFoldAux_preserves_inv_zero A
      simp only [Set.mem_ofPred_eq, extractInvertibleSubmatrix] at hA
      split_ifs at hA with hk hidx
      · exact absurd (fun i ↦ (hrows i (by omega)).1) hidx
      · omega
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact (MeasureTheory.measure_mono hsub).trans <|
    (PMF.toOuterMeasure_uniformOfFintype_fst eTot _).trans_le <|
      PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
        (fun A₁ ↦ ¬ (extractFoldAux n q 0 m₁ A₁ (initExtractState n q)).k + 1 < n)
        (fun p ↦ bad p.1 p.2)
        (by simpa only [not_not] using phase1_fail_prob_le (q := q) ht₁ hm₁) fun A₁ hA₁ ↦
          (phase2_fail_prob_ind m₂ m₁ _ (extractFoldAux_preserves_inv_zero A₁).2.1
            (not_lt.mp hA₁)).trans (one_sub_totient_pow_le_exp hq hm₂)

end AdaptiveChernoff

end Cslib.Crypto.LWE.CompositeNormalForm
