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

private lemma vecMul_elemMat2_pair {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ j : Fin n} (hne : i₀ ≠ i₁) (hj : j = i₀ ∨ j = i₁) (a b c d : ℤ) (r : Fin n → R) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) j =
      if j = i₀ then r i₀ * (a : R) + r i₁ * (c : R) else r i₀ * (b : R) + r i₁ * (d : R) := by
  classical
  rw [Matrix.vecMul_apply_eq_sum, Finset.sum_eq_add i₀ i₁ hne]
  · rcases hj with rfl | rfl <;> simp [elemMat2, hne, hne.symm]
  · intro x _ hx
    simp [elemMat2, hx.1, hx.2, show x ≠ j by rcases hj with rfl | rfl <;> simp [hx.1, hx.2]]
  · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  · exact fun h ↦ absurd (Finset.mem_univ i₁) h

private lemma vecMul_elemMat2_fst {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ) (r : Fin n → R) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) i₀ =
      r i₀ * (a : R) + r i₁ * (c : R) := by
  simpa using vecMul_elemMat2_pair hne (Or.inl rfl) a b c d r

private lemma vecMul_elemMat2_snd {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ) (r : Fin n → R) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) i₁ =
      r i₀ * (b : R) + r i₁ * (d : R) := by
  simpa [hne.symm] using vecMul_elemMat2_pair hne (Or.inr rfl) a b c d r

private lemma vecMul_elemMat2_other {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ j : Fin n} (hj₀ : j ≠ i₀) (hj₁ : j ≠ i₁) (a b c d : ℤ) (r : Fin n → R) :
    (r ᵥ* (elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R)) j = r j := by
  rw [Matrix.vecMul_apply_eq_sum, Finset.sum_eq_single j]
  · simp [elemMat2, hj₀, hj₁]
  · intro x _ hxj
    simp [elemMat2, hj₀, hj₁, hxj]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

private lemma vecMul_mul_elemMat2_of_zero {n : ℕ} {R : Type*} [CommRing R]
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (U : Matrix (Fin n) (Fin n) ℤ) (a b c d : ℤ)
    (r : Fin n → R)
    (h0 : (r ᵥ* U.map (Int.castRingHom R)) i₀ = 0)
    (h1 : (r ᵥ* U.map (Int.castRingHom R)) i₁ = 0) :
    r ᵥ* (U * elemMat2 i₀ i₁ a b c d).map (Int.castRingHom R) =
      r ᵥ* U.map (Int.castRingHom R) := by
  rw [Matrix.map_mul, ← Matrix.vecMul_vecMul]
  funext l
  by_cases hl0 : l = i₀
  · subst hl0
    rw [vecMul_elemMat2_fst hne, h0, h1]
    ring
  by_cases hl1 : l = i₁
  · subst hl1
    rw [vecMul_elemMat2_snd hne, h0, h1]
    ring
  exact vecMul_elemMat2_other hl0 hl1 a b c d _

private lemma prod_eq_mul_pair {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (f : Fin n → ℤ)
    (hf : ∀ i, i ≠ i₀ → i ≠ i₁ → f i = 1) : ∏ i : Fin n, f i = f i₀ * f i₁ := by
  rw [Finset.prod_eq_mul i₀ i₁ hne (fun i _ h ↦ hf i h.1 h.2)
    (fun h ↦ absurd (Finset.mem_univ i₀) h) (fun h ↦ absurd (Finset.mem_univ i₁) h)]

private lemma det_elemMat2_support {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ)
    (σ : Equiv.Perm (Fin n)) (hmem : σ ∉ ({1, Equiv.swap i₀ i₁} : Finset (Equiv.Perm (Fin n)))) :
    ∏ i, elemMat2 i₀ i₁ a b c d (σ i) i = 0 := by
  by_contra hprod
  have hfix (i : Fin n) (hi0 : i ≠ i₀) (hi1 : i ≠ i₁) : σ i = i := by
    by_contra hne'
    have := (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
    simp [elemMat2, hi0, hi1, hne'] at this
  have hmem_pair (x : Fin n) : σ x = i₀ ∨ σ x = i₁ ∨ σ x = x := by
    by_cases h0 : σ x = i₀
    · exact Or.inl h0
    by_cases h1 : σ x = i₁
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr (σ.injective (hfix (σ x) h0 h1)))
  apply hmem
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have h0 : σ i₀ = i₀ ∨ σ i₀ = i₁ := by rcases hmem_pair i₀ with h | h | h <;> simp [h]
  have h1 : σ i₁ = i₀ ∨ σ i₁ = i₁ := by rcases hmem_pair i₁ with h | h | h <;> simp [h]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (σ.injective (h0.trans h1.symm)) hne
  · left
    ext i
    by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;> simp [*]
  · right; ext i
    by_cases hi0 : i = i₀
    · simp [hi0, h0]
    by_cases hi1 : i = i₁
    · simp [hi1, h1]
    simp [hfix i hi0 hi1, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  · exact absurd (σ.injective (h0.trans h1.symm)) hne

private lemma det_elemMat2 {n : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (a b c d : ℤ) :
    (elemMat2 i₀ i₁ a b c d).det = a * d - b * c := by
  classical
  let M := elemMat2 i₀ i₁ a b c d
  rw [Matrix.det_apply, ← Finset.sum_subset (Finset.subset_univ {1, Equiv.swap i₀ i₁})
    (fun σ _ hm ↦ by rw [det_elemMat2_support hne a b c d σ hm, smul_zero])]
  have hsw : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap i₀ i₁ := fun h ↦ by
    have := Equiv.Perm.congr_fun h i₀
    simp [hne] at this
  rw [Finset.sum_pair hsw, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hne]
  have hp1 : ∏ i : Fin n, M i i = a * d := by
    rw [prod_eq_mul_pair hne _ fun i h₀ h₁ ↦ by simp [M, elemMat2, h₀, h₁]]
    simp [M, elemMat2, hne.symm]
  have hp2 : ∏ i : Fin n, M (Equiv.swap i₀ i₁ i) i = c * b := by
    rw [prod_eq_mul_pair hne _ fun i h₀ h₁ ↦ by
      simp [M, elemMat2, Equiv.swap_apply_of_ne_of_ne h₀ h₁, h₀, h₁]]
    simp [M, elemMat2, hne.symm]
  simp only [Equiv.Perm.one_apply, Units.smul_def, Units.val_one, Units.val_neg, one_smul,
    neg_smul, show ∀ i, elemMat2 i₀ i₁ a b c d i i = M i i from fun _ ↦ rfl,
    show ∀ i, elemMat2 i₀ i₁ a b c d (Equiv.swap i₀ i₁ i) i = M (Equiv.swap i₀ i₁ i) i from
      fun _ ↦ rfl, hp1, hp2]
  ring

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
  set g := Nat.gcd x y
  have hx : ((x / g : ℕ) : ℤ) * g = x := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hy : ((y / g : ℕ) : ℤ) * g = y := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  refine mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg) ?_
  calc (Nat.gcdA x y * ((x / g : ℕ) : ℤ) - -((y / g : ℕ) : ℤ) * Nat.gcdB x y) * (g : ℤ)
      = (x : ℤ) * Nat.gcdA x y + (y : ℤ) * Nat.gcdB x y := by
          linear_combination Nat.gcdA x y * hx + Nat.gcdB x y * hy
    _ = 1 * g := by rw [← Nat.gcd_eq_gcd_ab x y, one_mul]

private lemma bezout2x2_action_zmod {q : ℕ} [NeZero q] (x y : ZMod q) :
    let t := bezout2x2 x.val y.val
    x * (t.1 : ZMod q) + y * (t.2.2.1 : ZMod q) = ((Nat.gcd x.val y.val : ℕ) : ZMod q) := by
  dsimp only [bezout2x2]
  split_ifs with hg
  · obtain ⟨hx0, hy0⟩ := Nat.gcd_eq_zero_iff.mp hg
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hx0, hy0]
    simp
  have h := congrArg (Int.castRingHom (ZMod q)) (Nat.gcd_eq_gcd_ab x.val y.val)
  simpa only [eq_intCast, Int.cast_natCast, Int.cast_add, Int.cast_mul,
    ZMod.natCast_zmod_val] using h.symm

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

private lemma elimTailStep_det {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (j : Fin n) (U : Matrix (Fin n) (Fin n) ℤ) :
    (elimTailStep k hk g_inv v j U).det = U.det := by
  dsimp only [elimTailStep]
  split_ifs with hkj
  · rw [Matrix.det_mul, det_elemMat2 (Fin.ne_of_lt hkj)]
    ring
  · rfl

private lemma elimTailAux_det {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ) :
    ∀ m, (elimTailAux k hk g_inv v U m).det = U.det
  | 0 => rfl
  | m + 1 => by
      dsimp only [elimTailAux]
      split_ifs
      · rw [elimTailStep_det, elimTailAux_det k hk g_inv v U m]
      · exact elimTailAux_det k hk g_inv v U m

private lemma extractStep_k_mono {n q : ℕ} (st : ExtractState n q) (idx : ℕ) (v : Fin n → ZMod q) :
    st.k ≤ (extractStep st idx v).k := by
  dsimp only [extractStep]
  split_ifs <;> simp

private lemma extractStep_det_one {n q : ℕ} (st : ExtractState n q) (idx : ℕ) (v : Fin n → ZMod q)
    (hdet : st.U.det = 1) : (extractStep st idx v).U.det = 1 := by
  dsimp only [extractStep]
  split_ifs with hk1
  · rw [elimTailAux_det, Matrix.det_mul, hdet, bezoutElemMat,
      det_elemMat2 (Fin.ne_of_lt (by simp)), bezout2x2_det, one_mul]
  all_goals exact hdet

private lemma extractFoldAux_congr {n q start : ℕ} :
    ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (A₁ : Fin m₁ → Fin n → ZMod q)
      (A₂ : Fin m₂ → Fin n → ZMod q), (∀ i : Fin m₁, A₁ i = A₂ (Fin.cast hm i)) →
      ∀ st : ExtractState n q,
        extractFoldAux n q start m₁ A₁ st = extractFoldAux n q start m₂ A₂ st
  | _, _, rfl, _, _, hA, _ => by
      congr 1
      exact funext hA

private lemma extractFoldAux_k_mono {n q start : ℕ} :
    ∀ (m : ℕ) (A : Fin m → Fin n → ZMod q) (st : ExtractState n q),
      st.k ≤ (extractFoldAux n q start m A st).k
  | 0, _, _ => le_rfl
  | m + 1, A, st =>
      (extractStep_k_mono st start (A 0)).trans (extractFoldAux_k_mono m _ _)

private lemma extractFoldAux_det_one {n q start : ℕ} :
    ∀ (m : ℕ) (A : Fin m → Fin n → ZMod q) (st : ExtractState n q),
      st.U.det = 1 → (extractFoldAux n q start m A st).U.det = 1
  | 0, _, _, h => h
  | m + 1, A, st, h => extractFoldAux_det_one m _ _ (extractStep_det_one st start (A 0) h)

private lemma extractFoldAux_append {n q start : ℕ} :
    ∀ (m₁ m₂ : ℕ) (A₁ : Fin m₁ → Fin n → ZMod q) (A₂ : Fin m₂ → Fin n → ZMod q)
      (st : ExtractState n q),
      extractFoldAux n q start (m₁ + m₂) (Fin.append A₁ A₂) st =
        extractFoldAux n q (start + m₁) m₂ A₂ (extractFoldAux n q start m₁ A₁ st)
  | 0, m₂, A₁, A₂, st => by
      simp only [add_zero, extractFoldAux]
      refine extractFoldAux_congr (Nat.zero_add m₂) _ A₂ (fun i ↦ ?_) st
      simpa using (Fin.append_right A₁ A₂ (Fin.cast (Nat.zero_add m₂) i))
  | m₁ + 1, m₂, A₁, A₂, st => by
      have hcomm : m₁ + 1 + m₂ = m₁ + m₂ + 1 := Nat.add_right_comm m₁ 1 m₂
      rw [extractFoldAux_congr (start := start) hcomm (Fin.append A₁ A₂)
        (Fin.cons (A₁ 0) (Fin.append (fun i ↦ A₁ i.succ) A₂)) (Fin.addCases
          (Fin.cases
            (by rw [show Fin.cast hcomm (Fin.castAdd m₂ (0 : Fin (m₁ + 1))) = 0 from Fin.ext rfl]
                simp)
            (fun j ↦ by
              rw [show Fin.cast hcomm (Fin.castAdd m₂ j.succ) = (Fin.castAdd m₂ j).succ from
                Fin.ext rfl]
              simp))
          (fun i₂ ↦ by
            rw [show Fin.cast hcomm (Fin.natAdd (m₁ + 1) i₂) = (Fin.natAdd m₁ i₂).succ from
              Fin.ext (by simp; omega)]
            simp)) st]
      dsimp only [extractFoldAux]
      simp only [Fin.cons_zero, Fin.cons_succ, extractFoldAux_append, Nat.add_assoc,
        Nat.add_comm 1 m₁]

private lemma elimTailAux_preserves_lt {n q : ℕ} (k : ℕ) (hk : k < n) (g_inv : ZMod q)
    (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ) (r : Fin n → ZMod q)
    (hr : ∀ l : Fin n, k ≤ l.val → (r ᵥ* U.map (Int.castRingHom (ZMod q))) l = 0) :
    ∀ m, r ᵥ* (elimTailAux k hk g_inv v U m).map (Int.castRingHom (ZMod q)) =
      r ᵥ* U.map (Int.castRingHom (ZMod q))
  | 0 => rfl
  | m + 1 => by
      have ih := elimTailAux_preserves_lt k hk g_inv v U r hr m
      dsimp only [elimTailAux, elimTailStep]
      split_ifs with hm hkm
      · exact (vecMul_mul_elemMat2_of_zero (Fin.ne_of_lt hkm) _ _ _ _ _ r
          (by rw [ih]; exact hr _ le_rfl)
          (by rw [ih]; exact hr _ (by dsimp only at hkm ⊢; omega))).trans ih
      · exact ih
      · exact ih

private lemma elimTailAux_v_spec {n q : ℕ} [NeZero q] (k : ℕ) (hk : k < n) (g : ℕ)
    (hg : Nat.Coprime g q) (v : Fin n → ZMod q) (U : Matrix (Fin n) (Fin n) ℤ)
    (hwk : (v ᵥ* U.map (Int.castRingHom (ZMod q))) ⟨k, hk⟩ = (g : ZMod q)) :
    ∀ m ≤ n,
      (v ᵥ* (elimTailAux k hk ((g : ZMod q)⁻¹) v U m).map (Int.castRingHom (ZMod q))) ⟨k, hk⟩ =
          (g : ZMod q) ∧
        ∀ l : Fin n, k < l.val → l.val < m →
          (v ᵥ* (elimTailAux k hk ((g : ZMod q)⁻¹) v U m).map (Int.castRingHom (ZMod q))) l = 0
  | 0, _ => ⟨hwk, fun _ _ hl ↦ absurd hl (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
      have ih := elimTailAux_v_spec k hk g hg v U hwk m (by omega)
      have hm_lt : m < n := by omega
      set U' := elimTailAux k hk ((g : ZMod q)⁻¹) v U m
      dsimp only [elimTailAux]
      simp only [hm_lt, ↓reduceDIte]
      dsimp only [elimTailStep]
      split_ifs with hkm
      · have hne : (⟨k, hk⟩ : Fin n) ≠ ⟨m, hm_lt⟩ := Fin.ne_of_lt hkm
        change (v ᵥ* (U' * elemMat2 ⟨k, hk⟩ ⟨m, hm_lt⟩ 1 _ 0 1).map (Int.castRingHom (ZMod q)))
            ⟨k, hk⟩ = _ ∧ _
        rw [Matrix.map_mul, ← Matrix.vecMul_vecMul]
        refine ⟨by rw [vecMul_elemMat2_fst hne, ih.1]; simp, fun l hkl hlm ↦ ?_⟩
        by_cases hlm_eq : l.val = m
        · obtain rfl : l = ⟨m, hm_lt⟩ := Fin.ext hlm_eq
          rw [vecMul_elemMat2_snd hne, ih.1, Int.cast_neg, Int.cast_natCast,
            ZMod.natCast_zmod_val, Int.cast_one, mul_one, mul_neg, ← mul_assoc,
            mul_comm (g : ZMod q), mul_assoc, ZMod.coe_mul_inv_eq_one g hg, mul_one,
            neg_add_cancel]
        · rw [vecMul_elemMat2_other (fun h ↦ by simp [h] at hkl) (fun h ↦ hlm_eq (congrArg _ h))]
          exact ih.2 l hkl (by omega)
      · exact ⟨ih.1, fun l hkl hlm ↦ ih.2 l hkl (by omega)⟩

private def StateInv {n q : ℕ} (m₀ start : ℕ) (A : Fin m₀ → Fin n → ZMod q)
    (st : ExtractState n q) : Prop :=
  st.k ≤ n ∧
  st.U.det = 1 ∧
  (∀ i : Fin n, i.val < st.k →
    ∃ hi : st.rowIdx i < m₀, st.rowIdx i < start ∧ st.rows i = A ⟨st.rowIdx i, hi⟩) ∧
  (∀ i j : Fin n, i.val < j.val → j.val < st.k → st.rowIdx i < st.rowIdx j) ∧
  (∀ i l : Fin n, i.val < st.k → i.val < l.val →
    (st.rows i ᵥ* st.U.map (Int.castRingHom (ZMod q))) l = 0) ∧
  (∀ i : Fin n, i.val < st.k → IsUnit ((st.rows i ᵥ* st.U.map (Int.castRingHom (ZMod q))) i))

private lemma StateInv.mono_start {n q m₀ start : ℕ} {A : Fin m₀ → Fin n → ZMod q}
    {st : ExtractState n q} (hinv : StateInv m₀ start A st) :
    StateInv m₀ (start + 1) A st := by
  rcases hinv with ⟨hk, hdet, hrows, hmono, htri, hdiag⟩
  exact ⟨hk, hdet, fun i hi ↦ let ⟨h0, h1, h2⟩ := hrows i hi; ⟨h0, by omega, h2⟩,
    hmono, htri, hdiag⟩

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
  rcases hinv with ⟨_, _, hrows, hmono, htri, hdiag⟩
  let i0 : Fin n := ⟨st.k, hk⟩
  have hrow0 : Function.update st.rows i0 (A ⟨start, hstart⟩) i0 = A ⟨start, hstart⟩ :=
    Function.update_self (f := st.rows) i0 _
  have hrow_ne {i} (h : i ≠ i0) : Function.update st.rows i0 (A ⟨start, hstart⟩) i = st.rows i :=
    Function.update_of_ne h _ _
  have hidx_ne {i} (h : i ≠ i0) : Function.update st.rowIdx i0 start i = st.rowIdx i :=
    Function.update_of_ne h _ _
  have hlt_of_ne {i : Fin n} (hi : i.val < st.k + 1) (h : i ≠ i0) : i.val < st.k := by
    have : i.val ≠ st.k := fun he ↦ h (Fin.ext he)
    omega
  dsimp only [StateInv]
  refine ⟨by omega, hdet', fun i hi ↦ ?_, fun i j hij hj ↦ ?_, fun i l hi hil ↦ ?_,
    fun i hi ↦ ?_⟩
  · by_cases hie : i = i0
    · subst hie
      exact ⟨by simpa [i0] using hstart, by simp [i0], by simpa [i0] using hrow0⟩
    · obtain ⟨h0, h1, h2⟩ := hrows i (hlt_of_ne hi hie)
      exact ⟨by simpa [i0, hidx_ne hie] using h0, by simpa [i0, hidx_ne hie] using by omega,
        by simpa [i0, hidx_ne hie, hrow_ne hie] using h2⟩
  · by_cases hje : j = i0
    · subst hje
      simpa [i0, hidx_ne (Fin.ne_of_lt hij)] using (hrows i hij).2.1
    · have hj' := hlt_of_ne hj hje
      have hi0 : i ≠ i0 := fun h ↦ by have : i.val = st.k := congrArg Fin.val h; omega
      simpa [i0, hidx_ne hi0, hidx_ne hje] using hmono i j hij hj'
  · by_cases hie : i = i0
    · subst hie
      simpa only [i0, hrow0] using hv_tri l hil
    · have hi' := hlt_of_ne hi hie
      rw [show Function.update st.rows ⟨st.k, hk⟩ _ i = st.rows i from hrow_ne hie,
        hpres _ fun l' hl' ↦ htri i l' hi' (by omega)]
      exact htri i l hi' hil
  · by_cases hie : i = i0
    · subst hie
      simpa only [i0, hrow0] using hv_diag
    · have hi' := hlt_of_ne hi hie
      rw [show Function.update st.rows ⟨st.k, hk⟩ _ i = st.rows i from hrow_ne hie,
        hpres _ fun l' hl' ↦ htri i l' hi' (by omega)]
      exact hdiag i hi'

private lemma extractStep_preserves_inv {n q m₀ start : ℕ} [NeZero q]
    (hstart : start < m₀) (A : Fin m₀ → Fin n → ZMod q) {st : ExtractState n q}
    (hinv : StateInv m₀ start A st) :
    StateInv m₀ (start + 1) A (extractStep st start (A ⟨start, hstart⟩)) := by
  dsimp only [extractStep]
  split_ifs with hk1 hgood1 hk hgood2
  · set v := A ⟨start, hstart⟩
    let i0 : Fin n := ⟨st.k, by omega⟩
    let i1 : Fin n := ⟨st.k + 1, hk1⟩
    set w := v ᵥ* st.U.map (Int.castRingHom (ZMod q))
    set b := bezout2x2 (w i0).val (w i1).val
    set U1 := st.U * bezoutElemMat i0 i1 b
    set g := Nat.gcd (w i0).val (w i1).val
    have hne : i0 ≠ i1 := Fin.ne_of_lt (by simp [i0, i1])
    have hU1_det : U1.det = 1 := by
      rw [Matrix.det_mul, hinv.2.1, bezoutElemMat, det_elemMat2 hne, bezout2x2_det, one_mul]
    have hw1_k : (v ᵥ* U1.map (Int.castRingHom (ZMod q))) i0 = (g : ZMod q) := by
      rw [Matrix.map_mul, ← Matrix.vecMul_vecMul, bezoutElemMat, vecMul_elemMat2_fst hne]
      exact bezout2x2_action_zmod (w i0) (w i1)
    have hpres1 (r : Fin n → ZMod q)
        (hr : ∀ l : Fin n, st.k ≤ l.val → (r ᵥ* st.U.map (Int.castRingHom (ZMod q))) l = 0) :
        r ᵥ* U1.map (Int.castRingHom (ZMod q)) = r ᵥ* st.U.map (Int.castRingHom (ZMod q)) :=
      vecMul_mul_elemMat2_of_zero hne st.U b.1 b.2.1 b.2.2.1 b.2.2.2 r (hr i0 le_rfl)
        (hr i1 (by dsimp [i1]; omega))
    have hv := elimTailAux_v_spec st.k (by omega) g hgood1 v U1 hw1_k n le_rfl
    exact hinv.push_row hstart (by omega) _ (by rw [elimTailAux_det, hU1_det])
      (fun r hr ↦ (elimTailAux_preserves_lt st.k (by omega) _ v U1 r
        (fun l hl ↦ (congrFun (hpres1 r hr) l).trans (hr l hl)) n).trans (hpres1 r hr))
      (fun l hil ↦ hv.2 l hil l.isLt)
      (hv.1 ▸ (ZMod.isUnit_iff_coprime g q).mpr hgood1)
  · exact hinv.mono_start
  · refine hinv.push_row hstart hk st.U hinv.2.1 (fun _ _ ↦ rfl) (fun l hil ↦ by omega) ?_
    rw [← ZMod.natCast_zmod_val ((A ⟨start, hstart⟩ ᵥ* st.U.map (Int.castRingHom (ZMod q))) _)]
    exact (ZMod.isUnit_iff_coprime _ q).mpr hgood2
  · exact hinv.mono_start
  · exact hinv.mono_start

private lemma extractFoldAux_preserves_inv {n q m₀ : ℕ} [NeZero q] :
    ∀ (m start : ℕ) (hsm : start + m ≤ m₀) (A : Fin m₀ → Fin n → ZMod q) (st : ExtractState n q),
      StateInv m₀ start A st →
      StateInv m₀ (start + m) A
        (extractFoldAux n q start m (fun i ↦ A ⟨start + i.val, by omega⟩) st)
  | 0, _, _, _, _, hinv => by simpa [extractFoldAux] using hinv
  | m + 1, start, hsm, A, st, hinv => by
      have h2 := extractFoldAux_preserves_inv m (start + 1) (by omega) A _
        (extractStep_preserves_inv (by omega) A hinv)
      have heq_sub : (fun i : Fin m ↦ A ⟨start + 1 + i.val, by omega⟩) =
          fun i ↦ A ⟨start + i.succ.val, by omega⟩ :=
        funext fun i ↦ congrArg A (Fin.ext (by simp; omega))
      have heq_sum : start + 1 + m = start + (m + 1) := by omega
      rw [extractFoldAux, ← heq_sub, ← heq_sum]
      exact h2

private lemma extractFoldAux_preserves_inv_zero {n q m₀ : ℕ} [NeZero q]
    (A : Fin m₀ → Fin n → ZMod q) :
    StateInv m₀ m₀ A (extractFoldAux n q 0 m₀ A (initExtractState n q)) := by
  have h0 : StateInv m₀ 0 A (initExtractState n q) :=
    ⟨Nat.zero_le n, Matrix.det_one, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  have hres := extractFoldAux_preserves_inv m₀ 0 (by omega) A (initExtractState n q) h0
  have hcongr := extractFoldAux_congr (n := n) (q := q) (start := 0) rfl A
    (fun i : Fin m₀ ↦ A ⟨0 + i.val, by omega⟩)
    (fun i ↦ congrArg A (Fin.ext (by simp))) (initExtractState n q)
  rw [← hcongr] at hres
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
      have hstep : extractStep st start (A 0) = st := by
        dsimp only [extractStep]
        simp
      dsimp only [extractFoldAux]
      rw [hstep, extractFoldAux_zero_k]

/-- For `n = 0`, `extractInvertibleSubmatrix` vacuously succeeds and returns `some Fin.elim0`. -/
public theorem extractInvertibleSubmatrix_zero (m₀ q : ℕ) (A : Fin m₀ → Fin 0 → ZMod q) :
    extractInvertibleSubmatrix m₀ 0 q A = some Fin.elim0 := by
  have hk : (extractFoldAux 0 q 0 m₀ A (initExtractState 0 q)).k = 0 :=
    extractFoldAux_zero_k m₀ 0 q A (initExtractState 0 q)
  simp only [extractInvertibleSubmatrix, hk, ↓reduceDIte, IsEmpty.forall_iff]
  exact congrArg some (funext fun i ↦ i.elim0)

private lemma extractInvertibleSubmatrix_ne_none_iff {m₀ n q : ℕ} [NeZero q]
    (A : Fin m₀ → Fin n → ZMod q) :
    extractInvertibleSubmatrix m₀ n q A ≠ none ↔
      (extractFoldAux n q 0 m₀ A (initExtractState n q)).k = n := by
  obtain ⟨_, _, hrows, _, _, _⟩ := extractFoldAux_preserves_inv_zero A
  dsimp only [extractInvertibleSubmatrix]
  split_ifs with hk hidx
  · simp [hk]
  · exact absurd (fun i ↦ (hrows i (by omega)).1) hidx
  · simp [hk]

/-- If `extractInvertibleSubmatrix m₀ n q A = some idx`, then `idx` is strictly monotone (hence
injective) and `Matrix.of (fun i ↦ A (idx i))` has unit determinant over `ZMod q`. -/
public theorem isUnit_det_of_extractInvertibleSubmatrix {m₀ n q : ℕ} [NeZero q]
    (A : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A = some idx) :
    StrictMono idx ∧ Function.Injective idx ∧
      IsUnit (Matrix.of (fun i ↦ A (idx i))).det := by
  obtain ⟨_, hdet, hrows, hmono, htri, hdiag⟩ := extractFoldAux_preserves_inv_zero A
  set st := extractFoldAux n q 0 m₀ A (initExtractState n q)
  have hk_eq : st.k = n := (extractInvertibleSubmatrix_ne_none_iff A).mp (by simp [hsome])
  have hidx_eq (i : Fin n) : (idx i : ℕ) = st.rowIdx i := by
    obtain ⟨_, _, hfun⟩ : st.k = n ∧ ∃ h : ∀ i, st.rowIdx i < m₀,
        (fun i ↦ ⟨st.rowIdx i, h i⟩) = idx := by simpa [extractInvertibleSubmatrix] using hsome
    exact congrArg Fin.val (congrFun hfun.symm i)
  have hstrict : StrictMono idx := fun i j hij ↦ by
    change (idx i : ℕ) < (idx j : ℕ)
    rw [hidx_eq i, hidx_eq j]
    exact hmono i j hij (by omega)
  have hrows_match : st.rows = Matrix.of (fun i ↦ A (idx i)) := by
    ext i j
    obtain ⟨hi, _, hrow⟩ := hrows i (by omega)
    rw [congrFun hrow j, show (⟨st.rowIdx i, hi⟩ : Fin m₀) = idx i from Fin.ext (hidx_eq i).symm]
    rfl
  let Umod := st.U.map (Int.castRingHom (ZMod q))
  have hT_det : (st.rows * Umod).det = ∏ i : Fin n, (st.rows * Umod) i i := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
    · simp [Matrix.transpose_apply]
    · intro i j hij
      exact htri j i (by omega) hij
  have hUmod_det : Umod.det = 1 := by
    have h := (Int.castRingHom (ZMod q)).map_det st.U
    change (Int.castRingHom (ZMod q)) st.U.det = Umod.det at h
    rw [← h, hdet, map_one]
  refine ⟨hstrict, hstrict.injective, ?_⟩
  rw [← hrows_match, ← mul_one st.rows.det, ← hUmod_det, ← Matrix.det_mul, hT_det]
  exact IsUnit.prod_univ_iff.mpr fun i ↦ hdiag i (by omega)

end GreedyAlgorithm

section UniformCounting

private instance primeFactorPow_neZero {q : ℕ} (p : q.primeFactors) :
    NeZero (p.val ^ q.factorization p.val) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩

private lemma dvd_zmodEquivPi_iff {q : ℕ} (hq : q ≠ 0) (x : ZMod q) (p : q.primeFactors) :
    p.val ∣ (ZMod.equivPi q hq x p).val ↔ p.val ∣ x.val := by
  have : NeZero q := ⟨hq⟩
  have hpm : p.val ∣ p.val ^ q.factorization p.val := dvd_pow_self _
    (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors p.property) hq
      (Nat.dvd_of_mem_primeFactors p.property)).ne'
  have heq : ZMod.equivPi q hq x p = ((x.val : ℕ) : ZMod (p.val ^ q.factorization p.val)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rfl
  rw [heq, ZMod.val_natCast, Nat.dvd_mod_iff hpm]

private lemma coprime_gcd_pair_iff_primeFactors {q : ℕ} (hq : q ≠ 0) (x y : ZMod q) :
    Nat.Coprime (Nat.gcd x.val y.val) q ↔
      ∀ p : q.primeFactors,
        ¬ (p.val ∣ (ZMod.equivPi q hq x p).val ∧ p.val ∣ (ZMod.equivPi q hq y p).val) := by
  simp_rw [dvd_zmodEquivPi_iff hq]
  constructor
  · intro hcop p ⟨hx, hy⟩
    exact (Nat.prime_of_mem_primeFactors p.property).not_dvd_one
      (hcop ▸ Nat.dvd_gcd (Nat.dvd_gcd hx hy) (Nat.dvd_of_mem_primeFactors p.property))
  · intro h
    by_contra hnot
    obtain ⟨p, hp, hpg, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    exact h ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, hq⟩⟩
      ⟨hpg.trans (Nat.gcd_dvd_left _ _), hpg.trans (Nat.gcd_dvd_right _ _)⟩

private lemma prob_pair_not_both_dvd_factor (q : ℕ) [NeZero q] (p : q.primeFactors) :
    ((Finset.univ.filter fun ab : ZMod (p.val ^ q.factorization p.val) ×
        ZMod (p.val ^ q.factorization p.val) ↦
      ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val)).card : ℝ) /
      ((p.val ^ q.factorization p.val : ℕ) : ℝ) ^ 2 =
      1 - (p.val : ℝ)⁻¹ ^ 2 := by
  have hp_pr := Nat.prime_of_mem_primeFactors p.property
  set m := p.val ^ q.factorization p.val
  have hm_dvd : p.val ∣ m := dvd_pow_self _
    (hp_pr.factorization_pos_of_dvd (NeZero.ne q) (Nat.dvd_of_mem_primeFactors p.property)).ne'
  have hm_pos : 0 < m := pow_pos hp_pr.pos _
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hcard : (Finset.univ.filter fun ab : ZMod m × ZMod m ↦
      ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val)).card = m * m - (m / p.val) * (m / p.val) := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      show Finset.univ.filter (fun ab : ZMod m × ZMod m ↦ p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val) =
        (Finset.univ.filter fun u : ZMod m ↦ p.val ∣ u.val) ×ˢ
          (Finset.univ.filter fun v : ZMod m ↦ p.val ∣ v.val) by ext; simp,
      Finset.card_product, ZMod.card_filter_dvd_val hm_dvd]
    simp [ZMod.card]
  have hdiv : ((m / p.val : ℕ) : ℝ) = (m : ℝ) / p.val :=
    (eq_div_iff (by exact_mod_cast hp_pr.pos.ne')).mpr (by exact_mod_cast Nat.div_mul_cancel hm_dvd)
  rw [hcard, Nat.cast_sub (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _))]
  push_cast [hdiv]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hp_ne : (p.val : ℝ) ≠ 0 := by exact_mod_cast hp_pr.pos.ne'
  field_simp
  dsimp only [m]
  push_cast
  ring

private lemma prob_gcd_pair_coprime_eq (q : ℕ) [NeZero q] :
    ((Finset.univ.filter fun uv : ZMod q × ZMod q ↦
        Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q).card : ℝ) / (q : ℝ) ^ 2 =
      ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2) := by
  classical
  have hq : q ≠ 0 := NeZero.ne q
  let e : (ZMod q × ZMod q) ≃ ∀ p : q.primeFactors,
      ZMod (p.val ^ q.factorization p.val) × ZMod (p.val ^ q.factorization p.val) :=
    (Equiv.prodCongr (ZMod.equivPi q hq).toEquiv (ZMod.equivPi q hq).toEquiv).trans
      (Equiv.arrowProdEquivProdArrow q.primeFactors _ _).symm
  have hcard : (Finset.univ.filter fun uv : ZMod q × ZMod q ↦
        Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q).card =
      ∏ p : q.primeFactors, (Finset.univ.filter fun ab : ZMod (p.val ^ q.factorization p.val) ×
          ZMod (p.val ^ q.factorization p.val) ↦
        ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val)).card := by
    let e2 := Equiv.subtypePiEquivPi (p := fun (p : q.primeFactors)
        (ab : ZMod (p.val ^ q.factorization p.val) × ZMod (p.val ^ q.factorization p.val)) ↦
      ¬ (p.val ∣ ab.1.val ∧ p.val ∣ ab.2.val))
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.subtypeEquiv e (fun uv ↦
        coprime_gcd_pair_iff_primeFactors hq uv.1 uv.2)).trans e2),
      Fintype.card_pi]
    exact Finset.prod_congr rfl fun _ _ ↦ Fintype.card_subtype _
  have hq_prod :
      ∏ p : q.primeFactors, ((p.val ^ q.factorization p.val : ℕ) : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
    rw [Finset.prod_coe_sort q.primeFactors (fun p ↦ ((p ^ q.factorization p : ℕ) : ℝ) ^ 2),
      Finset.prod_pow, ← Nat.cast_prod,
      show ∏ i ∈ q.primeFactors, i ^ q.factorization i = q from
        Nat.prod_factorization_pow_eq_self hq]
  rw [hcard, Nat.cast_prod, ← hq_prod, ← Finset.prod_div_distrib,
    Finset.prod_congr rfl fun p _ ↦ prob_pair_not_both_dvd_factor q p]
  exact Finset.prod_coe_sort q.primeFactors (fun p ↦ 1 - (p : ℝ)⁻¹ ^ 2)

private lemma three_fifths_le_prob_gcd_pair_coprime (q : ℕ) [NeZero q] :
    (3 / 5 : ℝ) ≤
      ((Finset.univ.filter fun uv : ZMod q × ZMod q ↦
        Nat.Coprime (Nat.gcd uv.1.val uv.2.val) q).card : ℝ) / (q : ℝ) ^ 2 := by
  rw [prob_gcd_pair_coprime_eq q]
  exact three_fifths_lt_six_div_pi_sq.le.trans (prod_primeFactors_one_sub_sq_inv_ge q)

private lemma toOuterMeasure_not_coprime_zmod_eq (q : ℕ) [NeZero q] :
    (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toOuterMeasure
      {x : ZMod q | ¬ Nat.Coprime x.val q} =
      ENNReal.ofReal (1 - (Nat.totient q : ℝ) / q) := by
  classical
  have hcop : (Finset.univ.filter fun x : ZMod q ↦ Nat.Coprime x.val q).card = Nat.totient q := by
    rw [← ZMod.card_units_eq_totient, ← Fintype.card_subtype]
    exact Fintype.card_congr ZMod.unitsEquivCoprime.symm
  have hadd : (Finset.univ.filter fun x : ZMod q ↦ ¬ Nat.Coprime x.val q).card +
      Nat.totient q = q := by
    rw [← hcop, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hsub : ((Finset.univ.filter fun x : ZMod q ↦ ¬ Nat.Coprime x.val q).card : ℝ) =
      q - Nat.totient q := by
    have : ((Finset.univ.filter fun x : ZMod q ↦ ¬ Nat.Coprime x.val q).card : ℝ) +
        Nat.totient q = q := by exact_mod_cast hadd
    linarith
  have hne : (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).toOuterMeasure
      {x : ZMod q | ¬ Nat.Coprime x.val q} ≠ ⊤ := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [← ENNReal.ofReal_toReal hne,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  congr 1
  simp only [Set.mem_ofPred_eq, ZMod.card, hsub, sub_div, div_self hq0]

private noncomputable def vecMulEquiv {n q : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hdet : U.det = 1) :
    (Fin n → ZMod q) ≃ (Fin n → ZMod q) :=
  let M := U.map (Int.castRingHom (ZMod q))
  have hM : IsUnit M.det := by
    have h := (Int.castRingHom (ZMod q)).map_det U
    change (Int.castRingHom (ZMod q)) U.det = M.det at h
    rw [← h, hdet, map_one]
    exact isUnit_one
  { toFun := fun v ↦ v ᵥ* M
    invFun := fun w ↦ w ᵥ* M⁻¹
    left_inv := fun v ↦ by dsimp only; rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM]; simp
    right_inv := fun w ↦ by
      dsimp only
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hM]
      simp }

private def coordPairEquiv {n q : ℕ} (k₁ k₂ : Fin n) (hne : k₁ ≠ k₂) :
    (Fin n → ZMod q) ≃ (ZMod q × ZMod q) × ({j : Fin n // j ≠ k₁ ∧ j ≠ k₂} → ZMod q) where
  toFun v := ((v k₁, v k₂), fun j ↦ v j.val)
  invFun p j := if h1 : j = k₁ then p.1.1 else if h2 : j = k₂ then p.1.2 else p.2 ⟨j, h1, h2⟩
  left_inv v := funext fun j ↦ by dsimp only; split_ifs <;> subst_vars <;> rfl
  right_inv p := Prod.ext (Prod.ext (by simp) (by simp [hne.symm]))
    (funext fun j ↦ by simp [j.property.1, j.property.2])

private lemma card_phase1_good_ge {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hk1 : st.k + 1 < n) (hdet : st.U.det = 1) :
    (3 / 5 : ℝ) ≤
      ((Finset.univ.filter fun v : Fin n → ZMod q ↦ phase1Good st hk1 v).card : ℝ) /
        (Fintype.card (Fin n → ZMod q) : ℝ) := by
  classical
  let e := (vecMulEquiv st.U hdet (q := q)).trans
    (coordPairEquiv ⟨st.k, by omega⟩ ⟨st.k + 1, hk1⟩ (Fin.ne_of_lt (by simp)))
  have hfst := congrArg ENNReal.toReal <|
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e
      fun ab : ZMod q × ZMod q ↦ Nat.Coprime (Nat.gcd ab.1.val ab.2.val) q
  simp only [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq,
    Fintype.card_prod, ZMod.card, Nat.cast_mul] at hfst
  rw [← sq] at hfst
  have hcard_eq : (Finset.univ.filter fun v ↦ phase1Good st hk1 v).card =
      (Finset.univ.filter fun x ↦ Nat.Coprime (Nat.gcd (e x).1.1.val (e x).1.2.val) q).card :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
  rw [hcard_eq]
  convert (three_fifths_le_prob_gcd_pair_coprime q).trans_eq hfst.symm

private lemma toOuterMeasure_phase2_bad_eq {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hk : st.k < n) (hdet : st.U.det = 1) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toOuterMeasure
      {v | ¬ phase2Good st hk v} = ENNReal.ofReal (1 - (Nat.totient q : ℝ) / q) := by
  classical
  let e := (vecMulEquiv st.U hdet (q := q)).trans
    (Equiv.piSplitAt ⟨st.k, hk⟩ fun _ ↦ ZMod q)
  exact (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e
    fun x : ZMod q ↦ ¬ Nat.Coprime x.val q).trans (toOuterMeasure_not_coprime_zmod_eq q)

end UniformCounting

section AdaptiveChernoff

private def phase1StepInd {n q : ℕ} (st : ExtractState n q) (v : Fin n → ZMod q) : ℕ :=
  if hk1 : st.k + 1 < n then if phase1Good st hk1 v then 1 else 0 else 1

private def countPhase1 (n q start : ℕ) :
    ∀ m, (Fin m → Fin n → ZMod q) → ExtractState n q → ℕ
  | 0, _, _ => 0
  | m + 1, A, st => phase1StepInd st (A 0) +
      countPhase1 n q (start + 1) m (fun i ↦ A i.succ) (extractStep st start (A 0))

private lemma countPhase1_eq_diff_of_lt {n q : ℕ} :
    ∀ (m start : ℕ) (A : Fin m → Fin n → ZMod q) (st : ExtractState n q),
      (extractFoldAux n q start m A st).k + 1 < n →
      countPhase1 n q start m A st = (extractFoldAux n q start m A st).k - st.k
  | 0, _, _, _, _ => by simp [countPhase1, extractFoldAux]
  | m + 1, start, A, st, hfin => by
      have hk_tail :
          (extractStep st start (A 0)).k ≤ (extractFoldAux n q start (m + 1) A st).k :=
        extractFoldAux_k_mono m _ _
      have hlt_st : st.k + 1 < n := by have := extractStep_k_mono st start (A 0); omega
      have hih := countPhase1_eq_diff_of_lt m (start + 1) (fun i ↦ A i.succ)
        (extractStep st start (A 0)) hfin
      change phase1StepInd st (A 0) + _ = _
      rw [hih]
      change _ = (extractFoldAux n q (start + 1) m (fun i ↦ A i.succ)
        (extractStep st start (A 0))).k - st.k
      change (extractStep st start (A 0)).k ≤ (extractFoldAux n q (start + 1) m (fun i ↦ A i.succ)
        (extractStep st start (A 0))).k at hk_tail
      by_cases hgood : phase1Good st hlt_st (A 0)
      · have hs : (extractStep st start (A 0)).k = st.k + 1 := by
          dsimp only [extractStep]
          simp only [hlt_st, ↓reduceDIte]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hgood h]
        have hi : phase1StepInd st (A 0) = 1 := by
          dsimp only [phase1StepInd]
          simp only [hlt_st, ↓reduceDIte]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hgood h]
        omega
      · have hs : (extractStep st start (A 0)).k = st.k := by
          dsimp only [extractStep]
          simp [hlt_st, hgood]
        have hi : phase1StepInd st (A 0) = 0 := by
          dsimp only [phase1StepInd]
          simp [hlt_st, hgood]
        omega

private lemma phase1_one_step_exp_le {n q : ℕ} [NeZero q] (st : ExtractState n q)
    (hdet : st.U.det = 1) :
    (∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ))) /
        (Fintype.card (Fin n → ZMod q) : ℝ) ≤
      5 / 8 := by
  have hexp1 : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_gt_d9])
  have hden : (0 : ℝ) < Fintype.card (Fin n → ZMod q) := by exact_mod_cast Fintype.card_pos
  by_cases hk1 : st.k + 1 < n
  · set g := Finset.univ.filter fun v : Fin n → ZMod q ↦ phase1Good st hk1 v
    have hsum : (∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ))) =
        (g.card : ℝ) * Real.exp (-1) +
          ((Finset.univ.filter fun v : Fin n → ZMod q ↦ ¬ phase1Good st hk1 v).card : ℝ) := by
      have hite : ∀ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ)) =
          if phase1Good st hk1 v then Real.exp (-1) else 1 := fun v ↦ by
        simp only [phase1StepInd, hk1, ↓reduceDIte]
        split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, g]
    have htot : (g.card : ℝ) +
        ((Finset.univ.filter fun v : Fin n → ZMod q ↦ ¬ phase1Good st hk1 v).card : ℝ) =
        (Fintype.card (Fin n → ZMod q) : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (fun v ↦ phase1Good st hk1 v)
    have hpg : (3 / 5 : ℝ) * Fintype.card (Fin n → ZMod q) ≤ g.card :=
      (le_div_iff₀ hden).mp (card_phase1_good_ge st hk1 hdet)
    rw [div_le_iff₀ hden]
    nlinarith
  · have hsum : (∑ v : Fin n → ZMod q, Real.exp (-(phase1StepInd st v : ℝ))) =
        (Fintype.card (Fin n → ZMod q) : ℝ) * Real.exp (-1) := by
      simp [phase1StepInd, hk1]
    rw [hsum, mul_div_cancel_left₀ _ hden.ne']
    linarith

private lemma phase1_exp_moment_le {n q : ℕ} [NeZero q] :
    ∀ (m start : ℕ) (st : ExtractState n q), st.U.det = 1 →
      (∑ A : Fin m → Fin n → ZMod q, Real.exp (-(countPhase1 n q start m A st : ℝ))) /
          (Fintype.card (Fin n → ZMod q) : ℝ) ^ m ≤
        (5 / 8 : ℝ) ^ m
  | 0, _, _, _ => by simp [countPhase1]
  | m + 1, start, st, hdet => by
      let V := Fin n → ZMod q
      have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      have hsum :
          ∑ A : Fin (m + 1) → V, Real.exp (-(countPhase1 n q start (m + 1) A st : ℝ)) =
            ∑ v₀ : V, Real.exp (-(phase1StepInd st v₀ : ℝ)) *
              ∑ As : Fin m → V,
                Real.exp (-(countPhase1 n q (start + 1) m As (extractStep st start v₀) : ℝ)) := by
        rw [← (Fin.consEquiv fun _ ↦ V).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun As _ ↦ ?_
        simp [countPhase1, Real.exp_add, mul_comm]
      rw [hsum, pow_succ, ← div_div, div_le_iff₀ hcard]
      calc (∑ v₀ : V, Real.exp (-(phase1StepInd st v₀ : ℝ)) *
              ∑ As : Fin m → V,
                Real.exp (-(countPhase1 n q (start + 1) m As (extractStep st start v₀) : ℝ))) /
              (Fintype.card V : ℝ) ^ m
          ≤ (∑ v₀ : V, Real.exp (-(phase1StepInd st v₀ : ℝ)) *
              ((5 / 8 : ℝ) ^ m * (Fintype.card V : ℝ) ^ m)) / (Fintype.card V : ℝ) ^ m := by
            gcongr with v₀
            exact (div_le_iff₀ (pow_pos hcard m)).mp
              (phase1_exp_moment_le m (start + 1) _ (extractStep_det_one st start v₀ hdet))
        _ = (∑ v₀ : V, Real.exp (-(phase1StepInd st v₀ : ℝ))) * (5 / 8 : ℝ) ^ m := by
            rw [← Finset.sum_mul, ← mul_assoc, mul_div_cancel_right₀ _ (pow_pos hcard m).ne']
        _ ≤ (5 / 8 : ℝ) ^ (m + 1) * Fintype.card V := by
            have := (div_le_iff₀ hcard).mp (phase1_one_step_exp_le st hdet)
            rw [pow_succ']
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 8) m]

private lemma phase1_fail_prob_le {n q m₁ : ℕ} [NeZero q] {t₁ : ℝ} (ht₁ : 4 ≤ t₁)
    (hm₁ : t₁ * n ≤ m₁) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin m₁ → Fin n → ZMod q)).toOuterMeasure
      {A | (extractFoldAux n q 0 m₁ A (initExtractState n q)).k + 1 < n} ≤
      ENNReal.ofReal (Real.exp (-t₁ * n / 16)) := by
  classical
  let V := Fin n → ZMod q
  let B := Finset.univ.filter fun A : Fin m₁ → V ↦
    (extractFoldAux n q 0 m₁ A (initExtractState n q)).k + 1 < n
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hmarkov : (B.card : ℝ) * Real.exp (-(n : ℝ)) ≤
      (5 / 8 : ℝ) ^ m₁ * (Fintype.card V : ℝ) ^ m₁ :=
    calc (B.card : ℝ) * Real.exp (-(n : ℝ))
        = ∑ _A ∈ B, Real.exp (-(n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ B, Real.exp (-(countPhase1 n q 0 m₁ A (initExtractState n q) : ℝ)) :=
          Finset.sum_le_sum fun A hA ↦ by
            have hk := (Finset.mem_filter.mp hA).2
            rw [countPhase1_eq_diff_of_lt m₁ 0 A _ hk,
              show (initExtractState n q).k = 0 from rfl, Nat.sub_zero]
            exact Real.exp_le_exp.mpr (by cast_linarith)
      _ ≤ ∑ A : Fin m₁ → V, Real.exp (-(countPhase1 n q 0 m₁ A (initExtractState n q) : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
      _ ≤ (5 / 8 : ℝ) ^ m₁ * (Fintype.card V : ℝ) ^ m₁ :=
          (div_le_iff₀ (pow_pos hcard m₁)).mp
            (phase1_exp_moment_le m₁ 0 (initExtractState n q) Matrix.det_one)
  have hexp : (5 / 8 : ℝ) ^ m₁ * Real.exp n ≤ Real.exp (-t₁ * n / 16) :=
    calc (5 / 8 : ℝ) ^ m₁ * Real.exp n
        ≤ Real.exp (-(5 / 16 : ℝ)) ^ m₁ * Real.exp n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (-(5 / 16 : ℝ))]) m₁) (Real.exp_pos n).le
      _ = Real.exp ((m₁ : ℝ) * -(5 / 16 : ℝ) + n) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]
      _ ≤ Real.exp (-t₁ * n / 16) := Real.exp_le_exp.mpr (by nlinarith)
  rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow,
    show (Finset.univ.filter (· ∈ {A : Fin m₁ → Fin n → ZMod q |
        (extractFoldAux n q 0 m₁ A (initExtractState n q)).k + 1 < n})).card = B.card from by
      convert congrArg Finset.card (Finset.filter_congr (s := Finset.univ) fun _ _ ↦ Iff.rfl)]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pow_pos hcard m₁)).mpr ?_)
  have hmul := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos n).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  nlinarith [pow_pos hcard m₁]

private lemma phase2_fail_prob_ind {n q : ℕ} [NeZero q] :
    ∀ (m start : ℕ) (st : ExtractState n q), st.U.det = 1 → n ≤ st.k + 1 →
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toOuterMeasure
        {A | (extractFoldAux n q start m A st).k < n} ≤
        (ENNReal.ofReal (1 - (Nat.totient q : ℝ) / q)) ^ m
  | 0, start, st, _, _ => by
      by_cases hkn : st.k < n <;> simp [extractFoldAux, hkn]
  | m + 1, start, st, hdet, hk => by
      classical
      let V := Fin n → ZMod q
      by_cases hfull : n ≤ st.k
      · rw [show {A : Fin (m + 1) → Fin n → ZMod q |
          (extractFoldAux n q start (m + 1) A st).k < n} = ∅ from
          Set.eq_empty_of_forall_notMem fun A hA ↦
            not_lt.mpr (hfull.trans (extractFoldAux_k_mono _ A st)) hA]
        simp
      have hkn : st.k < n := by omega
      have hnot1 : ¬ st.k + 1 < n := by omega
      let e : V × (Fin m → V) ≃ (Fin (m + 1) → V) := Fin.consEquiv fun _ ↦ V
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.toOuterMeasure_map_apply,
        ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.toOuterMeasure_bind_apply]
      simp_rw [PMF.toOuterMeasure_map_apply]
      let C := (ENNReal.ofReal (1 - (Nat.totient q : ℝ) / q)) ^ m
      have hpt (v₀ : V) :
          Cslib.Probability.PMF.uniformOfFintype V v₀ *
            (Cslib.Probability.PMF.uniformOfFintype (Fin m → V)).toOuterMeasure
              ((fun As ↦ (v₀, As)) ⁻¹' (e ⁻¹'
                {A | (extractFoldAux n q start (m + 1) A st).k < n})) ≤
            (if ¬ phase2Good st hkn v₀ then Cslib.Probability.PMF.uniformOfFintype V v₀ else 0) *
              C := by
        rw [show (fun As ↦ (v₀, As)) ⁻¹' (e ⁻¹'
            {A | (extractFoldAux n q start (m + 1) A st).k < n}) =
            {As | (extractFoldAux n q (start + 1) m As (extractStep st start v₀)).k < n} from by
          ext As
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, extractFoldAux,
            Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
          rfl]
        by_cases hgood : phase2Good st hkn v₀
        · have hs : (extractStep st start v₀).k = n := by
            dsimp only [extractStep]
            split_ifs
            dsimp only
            omega
          rw [show {As : Fin m → V | (extractFoldAux n q (start + 1) m As
              (extractStep st start v₀)).k < n} = ∅ from
            Set.eq_empty_of_forall_notMem fun As hAs ↦
              not_lt.mpr (hs.ge.trans (extractFoldAux_k_mono m As _)) hAs]
          simp
        · have hstep : extractStep st start v₀ = st := by simp [extractStep, hnot1, hkn, hgood]
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hgood hn, hstep]
          exact mul_le_mul_of_nonneg_left (phase2_fail_prob_ind m (start + 1) st hdet hk) zero_le
      calc ∑' v₀ : V, _
          ≤ ∑' v₀ : V,
              (if ¬ phase2Good st hkn v₀ then Cslib.Probability.PMF.uniformOfFintype V v₀ else 0) *
                C := tsum_le_tsum hpt
        _ = (Cslib.Probability.PMF.uniformOfFintype V).toOuterMeasure
              {v | ¬ phase2Good st hkn v} * C := by
            rw [ENNReal.tsum_mul_right, PMF.toOuterMeasure_apply]
            congr 1
            exact tsum_congr fun v ↦ by
              by_cases hv : ((v ᵥ* st.U.map Int.cast) ⟨st.k, hkn⟩).val.gcd q = 1 <;>
                simp [phase2Good, hv]
        _ = (ENNReal.ofReal (1 - (Nat.totient q : ℝ) / q)) ^ (m + 1) := by
            rw [toOuterMeasure_phase2_bad_eq st hkn hdet, pow_succ']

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
  let eCast := Equiv.piCongrLeft' (fun _ ↦ Fin n → ZMod q) (finCongr (Nat.add_sub_of_le hm₀).symm)
  let eTot := extractPrefixEquiv n q m₁ m₂ m₀ hm₀
  have heq : eCast A = Fin.append (Fin.append (eTot A).1.1 (eTot A).1.2) (eTot A).2 := by
    have h1 := (Fin.appendEquiv (m₁ + m₂) (m₀ - (m₁ + m₂))).apply_symm_apply (eCast A)
    have h2 := (Fin.appendEquiv m₁ m₂).apply_symm_apply
      ((Fin.appendEquiv (m₁ + m₂) (m₀ - (m₁ + m₂))).symm (eCast A)).1
    exact h1.symm.trans (congrArg (Fin.append · _) h2.symm)
  rw [extractFoldAux_congr (Nat.add_sub_of_le hm₀).symm A (eCast A)
      (fun i ↦ by simp [eCast, Equiv.piCongrLeft']) _,
    heq, extractFoldAux_append, zero_add, extractFoldAux_append, zero_add] at hA
  exact lt_of_le_of_lt (extractFoldAux_k_mono _ _ _) hA

private lemma one_sub_totient_pow_le_exp {q m₂ : ℕ} [NeZero q] (hq : 25 ≤ q) {t₂ : ℝ}
    (hm₂ : t₂ * Real.log (Real.log q) ≤ m₂) :
    (ENNReal.ofReal (1 - (Nat.totient q : ℝ) / q)) ^ m₂ ≤
      ENNReal.ofReal (Real.exp (-t₂ / 4)) := by
  have htot_le : (Nat.totient q : ℝ) / q ≤ 1 :=
    (div_le_one (by exact_mod_cast NeZero.pos q)).mpr (by exact_mod_cast Nat.totient_le q)
  have hll := log_log_pos_of_three_le (by omega : 3 ≤ q)
  have hmul : t₂ / 4 ≤ (m₂ : ℝ) * ((Nat.totient q : ℝ) / q) := by
    rcases le_or_gt 0 t₂ with ht₂ | ht₂
    · rw [mul_comm (m₂ : ℝ)]
      exact (mul_le_mul (inv_four_log_log_le_totient_div hq) hm₂ (by positivity)
        (by positivity)).trans' (le_of_eq <| by field_simp [hll.ne'])
    · exact (by linarith : t₂ / 4 ≤ 0).trans (by positivity)
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr htot_le), neg_div]
  exact ENNReal.ofReal_le_ofReal <| Real.one_sub_pow_le_exp htot_le hmul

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
      have hk_le := (extractFoldAux_preserves_inv_zero A).1
      have hlt := (extractInvertibleSubmatrix_ne_none_iff A).not.mp (not_not.mpr hA)
      omega
  have hbot A₁ (hA₁ : ¬ (extractFoldAux n q 0 m₁ A₁ (initExtractState n q)).k + 1 < n) :=
    (phase2_fail_prob_ind m₂ m₁ _ (extractFoldAux_det_one m₁ A₁ _ Matrix.det_one)
      (not_lt.mp hA₁)).trans (one_sub_totient_pow_le_exp hq hm₂)
  refine (ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) <|
    (MeasureTheory.measure_mono hsub).trans <|
      (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst eTot _).trans_le <|
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
          (fun A₁ ↦ ¬ (extractFoldAux n q 0 m₁ A₁ (initExtractState n q)).k + 1 < n)
          (fun p ↦ bad p.1 p.2)
          (by simpa only [not_not] using phase1_fail_prob_le (q := q) ht₁ hm₁) hbot).trans_eq ?_
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end AdaptiveChernoff

end Cslib.Crypto.LWE.CompositeNormalForm
