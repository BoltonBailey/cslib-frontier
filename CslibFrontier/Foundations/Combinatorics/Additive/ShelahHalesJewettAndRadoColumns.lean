/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-!
# Shelah's Primitive-Recursive Hales–Jewett Theorem and Rado's Columns Condition

Self-contained, purely finitary, zero-`Real` / zero-`Complex` formalization of Shelah's
primitive-recursive cube-string proof [Shelah1988] of the Hales–Jewett combinatorial lines theorem
[HalesJewett1963], its quantitative applications to van der Waerden's theorem [VanDerWaerden1927],
the Gallai–Witt theorem [Witt1952], Deuber's `(m, p, c)`-sets [Deuber1973], Brauer's
common-difference arithmetic progressions [Brauer1928], and the Folkman–Rado–Sanders / Schur
finite-sums theorems [Schur1916], culminating in Rado's complete columns-condition characterization
(`iff`) of partition-regular homogeneous linear systems over the positive integers [Rado1933].

Unlike Mathlib's qualitative `Mathlib.Combinatorics.HalesJewett` (which is not imported here),
every Ramsey threshold (`shelahHJ`, `shelahVDW`, `deuberBound`) is an explicit computable
primitive-recursive function on `ℕ`, with zero ultrafilters and zero real/complex analysis.

In Rado's partition regularity (`IsNatPosPartitionRegular`), solution coordinates `x_j` may repeat
(so `!![1, 1, -2]` and the 4-AP system `!![1, -2, 1, 0; 0, 1, -2, 1]` already satisfy the columns
condition with a single block `q = 1`, whereas Schur's `!![1, 1, -1]` requires `q = 2`).
Non-constant arithmetic progressions (`1 ≤ d`) are proved separately in `van_der_waerden_ap` and
`brauer_common_diff_ap`.

## Main definitions

* `Cslib.Combinatorics.RamseyAdditive.IsCombLine`, `shelahSuffixSum`, `shelahHJ`: combinatorial
  lines and Shelah's primitive-recursive Hales–Jewett threshold (`shelahHJ k 1 = 1`,
  `shelahHJ 2 r = r`).
* `Cslib.Combinatorics.RamseyAdditive.shelahVDW`, `deuberBoundStep`, `deuberBound`: explicit
  primitive-recursive thresholds for van der Waerden's theorem and Deuber's `(m, p, c)`-sets.
* `Cslib.Combinatorics.RamseyAdditive.IsNatPosPartitionRegular`, `SatisfiesRadoColumns`,
  `lastNonzeroBaseDigit`: finite positive-integer partition regularity, Rado's rational columns
  condition, and the computable prime-adic Rado coloring.

## Main results

* `Cslib.Combinatorics.RamseyAdditive.hales_jewett_combLine`, `hales_jewett_exact_sharpness`:
  Shelah's primitive-recursive Hales–Jewett theorem and exact sharpness at `r = 1` and `k = 2`.
* `Cslib.Combinatorics.RamseyAdditive.van_der_waerden_ap`, `gallai_witt_multidim`,
  `deuber_mpc_monochromatic`, `brauer_common_diff_ap`, `folkman_rado_sanders_and_schur`:
  primitive-recursive additive Ramsey hierarchy and exact Schur threshold `S(2) = 5` vs. `4`.
* `Cslib.Combinatorics.RamseyAdditive.exists_prime_radoColoring_no_mono_solution`,
  `rado_partitionRegular_iff_columns`, `rado_singleEquation_iff`:
  single-prime Rado obstruction and complete matrix and single-equation `iff` theorems.

## References

* [A. Brauer, *Über Sequenzen von Potenzresten*][Brauer1928]
* [W. Deuber, *Partitionen und lineare Gleichungssysteme*][Deuber1973]
* [A. W. Hales, R. I. Jewett, *Regularity and positional games*][HalesJewett1963]
* [R. Rado, *Studien zur Kombinatorik*][Rado1933]
* [I. Schur, *Über die Kongruenz `x^m + y^m ≡ z^m (mod p)`*][Schur1916]
* [S. Shelah, *Primitive recursive bounds for van der Waerden numbers*][Shelah1988]
* [B. L. van der Waerden, *Beweis einer Baudetschen Vermutung*][VanDerWaerden1927]
* [E. Witt, *Ein kombinatorischer Satz der Elementargeometrie*][Witt1952]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.RamseyAdditive

open Finset
open scoped BigOperators

/-! ### 1. Shelah's primitive-recursive Hales–Jewett theorem & sharpness -/

/-- A combinatorial line `L : Fin k → (Fin N → Fin k)` in the cube `[k]^N`: determined by a
nonempty active wildcard set `W ⊆ Fin N` (`L a i = a` on `W`) and fixed background coordinates
`f i` outside `W`. -/
@[expose] def IsCombLine {N k : ℕ} (L : Fin k → Fin N → Fin k) : Prop :=
  ∃ (W : Finset (Fin N)) (f : Fin N → Fin k),
    W.Nonempty ∧ ∀ (a : Fin k) (i : Fin N), L a i = if i ∈ W then a else f i

/-- Backward cumulative block lengths in Shelah's cube-string step from alphabet size `k` to
`k + 1`, defined by pure structural primitive recursion ([Shelah1988]). -/
@[expose] def shelahSuffixSum (k r M : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let s := shelahSuffixSum k r M j
    s + r ^ ((k + 1) ^ (M - 1 - j + s))

/-- Shelah's explicit primitive-recursive Hales–Jewett bound `shelahHJ k r : ℕ` ([Shelah1988]),
hitting `shelahHJ k 1 = 1` for all `k ≥ 1` and `shelahHJ 2 r = r` for all `r ≥ 1` exactly (proved
in `hales_jewett_exact_sharpness`). -/
@[expose] def shelahHJ : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, r =>
    let M := shelahHJ (k + 1) r
    shelahSuffixSum (k + 1) r M M

private theorem shelahSuffixSum_mono (k r M : ℕ) :
    ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → shelahSuffixSum k r M j₁ ≤ shelahSuffixSum k r M j₂ := by
  intro j₁ j₂ hle
  induction hle with
  | refl => exact le_rfl
  | @step j _ ih =>
    conv_rhs => unfold shelahSuffixSum
    exact ih.trans (Nat.le_add_right _ _)

private theorem shelahSuffixSum_pos (k r M j : ℕ) (hr : 1 ≤ r) (hj : 1 ≤ j) :
    1 ≤ shelahSuffixSum k r M j := by
  cases j with
  | zero => omega
  | succ j' =>
    dsimp only [shelahSuffixSum]
    have hp : 1 ≤ r ^ ((k + 1) ^ (M - 1 - j' + shelahSuffixSum k r M j')) :=
      Nat.one_le_pow _ _ hr
    exact hp.trans (Nat.le_add_left _ _)

private def appendFin {a b : ℕ} {α : Type*} (u : Fin a → α) (v : Fin b → α) :
    Fin (a + b) → α :=
  fun i => if h : i.val < a then u ⟨i.val, h⟩ else v ⟨i.val - a, by omega⟩

private theorem appendFin_castAdd {a b : ℕ} {α : Type*} (u : Fin a → α) (v : Fin b → α)
    (i : Fin a) : appendFin u v (Fin.castAdd b i) = u i := by
  simp [appendFin, i.isLt]

private theorem appendFin_natAdd {a b : ℕ} {α : Type*} (u : Fin a → α) (v : Fin b → α)
    (j : Fin b) : appendFin u v (Fin.natAdd a j) = v j := by
  have hnot : ¬ a + j.val < a := by omega
  simp [appendFin, hnot]

private theorem appendFin_assoc {a b c : ℕ} {α : Type*} (u : Fin a → α) (v : Fin b → α)
    (w : Fin c → α) (i : Fin (a + b + c)) :
    appendFin (appendFin u v) w i =
      appendFin u (appendFin v w) (Fin.cast (Nat.add_assoc a b c) i) := by
  unfold appendFin
  by_cases h1 : i.val < a
  · have h2 : i.val < a + b := by omega
    simp [h1, h2]
  · by_cases h2 : i.val < a + b
    · have h3 : i.val - a < b := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ i.val - a < b := by omega
      simp only [h1, h2, h3, ↓reduceDIte, Fin.val_cast]
      congr 1
      apply Fin.ext
      dsimp only
      omega

private def shelahStepEmbL {p n p1 : ℕ} (h : p1 = p + n) : Fin p ↪ Fin p1 :=
  ⟨fun i => Fin.cast h.symm (Fin.castAdd n i),
    fun _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq)⟩

private def shelahStepEmbR {p n p1 : ℕ} (h : p1 = p + n) : Fin n ↪ Fin p1 :=
  ⟨fun j => Fin.cast h.symm (Fin.natAdd p j), by fin_index⟩

private theorem shelahStepEmbL_val {p n p1 : ℕ} (h : p1 = p + n) (i : Fin p) :
    (shelahStepEmbL h i).val = i.val := rfl

private theorem shelahStepEmbR_val {p n p1 : ℕ} (h : p1 = p + n) (j : Fin n) :
    (shelahStepEmbR h j).val = p + j.val := rfl

private theorem shelah_cube_step_pigeonhole {k' r m p s N : ℕ}
    (c : (Fin N → Fin (k' + 1)) → Fin r)
    (G : (Fin m → Fin (k' + 1)) → (Fin p → Fin (k' + 1)))
    (hN : N = p + r ^ ((k' + 1) ^ (m + s)) + s) (prevSym lastSym : Fin (k' + 1)) :
    let n_m := r ^ ((k' + 1) ^ (m + s))
    let σ (a : Fin (n_m + 1)) : Fin n_m → Fin (k' + 1) :=
      fun idx => if idx.val < a.val then prevSym else lastSym
    let join (u : Fin p → Fin (k' + 1)) (v : Fin n_m → Fin (k' + 1))
        (t : Fin s → Fin (k' + 1)) : Fin N → Fin (k' + 1) :=
      fun idx => appendFin (appendFin u v) t (Fin.cast hN idx)
    ∃ a b : Fin (n_m + 1), a.val < b.val ∧
      ∀ (γ : Fin m → Fin (k' + 1)) (t : Fin s → Fin (k' + 1)),
        c (join (G γ) (σ a) t) = c (join (G γ) (σ b) t) := by
  intro n_m σ join
  let prof (a : Fin (n_m + 1)) :
      ((Fin m → Fin (k' + 1)) × (Fin s → Fin (k' + 1))) → Fin r :=
    fun ps => c (join (G ps.fst) (σ a) ps.snd)
  have hcard :
      Fintype.card (((Fin m → Fin (k' + 1)) × (Fin s → Fin (k' + 1))) → Fin r) <
        Fintype.card (Fin (n_m + 1)) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      ← pow_add, Fintype.card_fin]
    exact Nat.lt_succ_self n_m
  obtain ⟨a₀, b₀, hab_ne, hprof_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt prof hcard
  rcases lt_or_gt_of_ne (fun h => hab_ne (Fin.ext h)) with hlt | hgt
  · exact ⟨a₀, b₀, hlt, fun γ t => congrFun hprof_eq (γ, t)⟩
  · exact ⟨b₀, a₀, hgt, fun γ t => congrFun hprof_eq.symm (γ, t)⟩

private theorem shelah_cube_step_disjoint {m p n p1 : ℕ} (hpref : p1 = p + n)
    {W : Fin m → Finset (Fin p)} (hWdisj : Pairwise fun t₁ t₂ => Disjoint (W t₁) (W t₂))
    (Wlast : Finset (Fin n)) :
    let W' (t : Fin (m + 1)) : Finset (Fin p1) :=
      if ht : t.val < m then (W ⟨t.val, ht⟩).map (shelahStepEmbL hpref)
      else Wlast.map (shelahStepEmbR hpref)
    Pairwise fun t₁ t₂ => Disjoint (W' t₁) (W' t₂) := by
  intro W' t₁ t₂ hne
  dsimp only [W']
  by_cases h1 : t₁.val < m <;> by_cases h2 : t₂.val < m
  · simp only [h1, h2, ↓reduceDIte]
    have hne' : (⟨t₁.val, h1⟩ : Fin m) ≠ ⟨t₂.val, h2⟩ :=
      fun h => hne (Fin.ext (congrArg (fun x : Fin m => x.val) h))
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨i₂, hi₂, heq⟩
    have hi : i₂ = i₁ := (shelahStepEmbL hpref).injective heq
    subst hi
    exact Finset.disjoint_left.mp (hWdisj hne') hi₁ hi₂
  · simp only [h1, h2, ↓reduceDIte]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨i₁, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨j₂, _, heq⟩
    fin_index [shelahStepEmbL_val, shelahStepEmbR_val]
  · simp only [h1, h2, ↓reduceDIte]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨i₂, _, heq⟩
    fin_index [shelahStepEmbL_val, shelahStepEmbR_val]
  · exact absurd (Fin.ext (by omega)) hne

private theorem shelah_cube_step_line_left {k' m p n p1 : ℕ} (hpref : p1 = p + n)
    {G : (Fin m → Fin (k' + 1)) → (Fin p → Fin (k' + 1))}
    {W : Fin m → Finset (Fin p)} (Wlast : Finset (Fin n))
    (g_m : Fin (k' + 1) → Fin n → Fin (k' + 1))
    (hGline : ∀ i : Fin p,
      (∀ t : Fin m, i ∈ W t → ∀ γ, G γ i = γ t) ∧
      ((∀ t : Fin m, i ∉ W t) → ∃ val : Fin (k' + 1), ∀ γ, G γ i = val))
    {i : Fin p1} (hi : i.val < p) :
    let G' (γ : Fin (m + 1) → Fin (k' + 1)) : Fin p1 → Fin (k' + 1) :=
      fun idx => appendFin (G fun t => γ t.castSucc) (g_m (γ (Fin.last m))) (Fin.cast hpref idx)
    let W' (t : Fin (m + 1)) : Finset (Fin p1) :=
      if ht : t.val < m then (W ⟨t.val, ht⟩).map (shelahStepEmbL hpref)
      else Wlast.map (shelahStepEmbR hpref)
    (∀ t : Fin (m + 1), i ∈ W' t → ∀ γ, G' γ i = γ t) ∧
    ((∀ t : Fin (m + 1), i ∉ W' t) → ∃ val : Fin (k' + 1), ∀ γ, G' γ i = val) := by
  intro G' W'
  let i₀ : Fin p := ⟨i.val, hi⟩
  have hi_eq : i = shelahStepEmbL hpref i₀ := Fin.ext rfl
  have hG'_val : ∀ γ, G' γ i = G (fun t => γ t.castSucc) i₀ := fun γ => by
    dsimp only [G']
    have hcast : Fin.cast hpref i = Fin.castAdd n i₀ := Fin.ext rfl
    rw [hcast, appendFin_castAdd]
  refine ⟨fun t ht γ => ?_, fun hnot => ?_⟩
  · dsimp only [W'] at ht
    by_cases htm : t.val < m
    · simp only [htm, ↓reduceDIte] at ht
      rcases Finset.mem_map.mp ht with ⟨i₁, hi₁, heq⟩
      have hi_eq' : i₁ = i₀ := (shelahStepEmbL hpref).injective (heq.trans hi_eq)
      subst hi_eq'
      rw [hG'_val γ, (hGline i₀).left ⟨t.val, htm⟩ hi₁]
      congr 1
    · simp only [htm, ↓reduceDIte] at ht
      rcases Finset.mem_map.mp ht with ⟨j, _, heq⟩
      fin_index [shelahStepEmbR_val]
  · have hnot0 : ∀ t : Fin m, i₀ ∉ W t := fun t ht => by
      have hmem : i ∈ W' t.castSucc := by
        dsimp only [W']
        rw [dite_eq_left (show t.castSucc.val < m from t.isLt)]
        exact Finset.mem_map.mpr ⟨i₀, ht, hi_eq.symm⟩
      exact hnot t.castSucc hmem
    obtain ⟨val, hval⟩ := (hGline i₀).right hnot0
    exact ⟨val, fun γ => (hG'_val γ).trans (hval _)⟩

private theorem shelah_cube_step_line_right {k' m p n p1 : ℕ} (hpref : p1 = p + n)
    {G : (Fin m → Fin (k' + 1)) → (Fin p → Fin (k' + 1))}
    {W : Fin m → Finset (Fin p)} {a b : Fin (n + 1)} (prevSym lastSym : Fin (k' + 1))
    {i : Fin p1} (hi : ¬ i.val < p) :
    let g_m (α : Fin (k' + 1)) : Fin n → Fin (k' + 1) :=
      fun idx => if idx.val < a.val then prevSym else if idx.val < b.val then α else lastSym
    let Wlast : Finset (Fin n) :=
      univ.filter fun idx : Fin n => a.val ≤ idx.val ∧ idx.val < b.val
    let G' (γ : Fin (m + 1) → Fin (k' + 1)) : Fin p1 → Fin (k' + 1) :=
      fun idx => appendFin (G fun t => γ t.castSucc) (g_m (γ (Fin.last m))) (Fin.cast hpref idx)
    let W' (t : Fin (m + 1)) : Finset (Fin p1) :=
      if ht : t.val < m then (W ⟨t.val, ht⟩).map (shelahStepEmbL hpref)
      else Wlast.map (shelahStepEmbR hpref)
    (∀ t : Fin (m + 1), i ∈ W' t → ∀ γ, G' γ i = γ t) ∧
    ((∀ t : Fin (m + 1), i ∉ W' t) → ∃ val : Fin (k' + 1), ∀ γ, G' γ i = val) := by
  intro g_m Wlast G' W'
  have hi_lt : i.val < p1 := i.isLt
  let j₀ : Fin n := ⟨i.val - p, by omega⟩
  have hi_eq : i = shelahStepEmbR hpref j₀ := by fin_index [shelahStepEmbR_val, j₀]
  have hG'_val : ∀ γ, G' γ i = g_m (γ (Fin.last m)) j₀ := fun γ => by
    dsimp only [G']
    have hcast : Fin.cast hpref i = Fin.natAdd p j₀ := by fin_index [j₀]
    rw [hcast, appendFin_natAdd]
  refine ⟨fun t ht γ => ?_, fun hnot => ?_⟩
  · dsimp only [W'] at ht
    by_cases htm : t.val < m
    · simp only [htm, ↓reduceDIte] at ht
      rcases Finset.mem_map.mp ht with ⟨i₁, _, heq⟩
      fin_index [shelahStepEmbL_val]
    · simp only [htm, ↓reduceDIte] at ht
      rcases Finset.mem_map.mp ht with ⟨j₁, hj₁, heq⟩
      have hj_eq : j₁ = j₀ := (shelahStepEmbR hpref).injective (heq.trans hi_eq)
      subst hj_eq
      have hfilt := (Finset.mem_filter.mp hj₁).right
      have ht_last : t = Fin.last m := by fin_index
      rw [hG'_val γ, ht_last]
      dsimp only [g_m]
      rw [ite_eq_right (by omega), ite_eq_left hfilt.right]
  · have hj_not : j₀ ∉ Wlast := fun hj => by
      have hmem : i ∈ W' (Fin.last m) := by
        dsimp only [W']
        rw [dite_eq_right (show ¬ (Fin.last m).val < m by simp)]
        exact Finset.mem_map.mpr ⟨j₀, hj, hi_eq.symm⟩
      exact hnot (Fin.last m) hmem
    have hcond : ¬ (a.val ≤ j₀.val ∧ j₀.val < b.val) := by
      simpa only [Wlast, mem_filter, mem_univ, true_and] using hj_not
    by_cases hja : j₀.val < a.val
    · exact ⟨prevSym, fun γ => by
        rw [hG'_val γ]
        simp [g_m, hja]⟩
    · have hjb : ¬ j₀.val < b.val := by omega
      exact ⟨lastSym, fun γ => by
        rw [hG'_val γ]
        simp [g_m, hja, hjb]⟩

private theorem appendFin_ext_cast {α : Type*} {p n p1 s N : ℕ}
    (hpref : p1 = p + n) (hps_m1 : p1 + s = N)
    (v : Fin p → α) (w : Fin n → α) (u : Fin s → α) :
    (fun idx : Fin N =>
        appendFin (fun i : Fin p1 => appendFin v w (Fin.cast hpref i)) u
          (Fin.cast hps_m1.symm idx)) =
      fun idx => appendFin (appendFin v w) u (Fin.cast (by omega : N = p + n + s) idx) := by
  funext idx
  dsimp only [appendFin]
  by_cases h1 : idx.val < p1
  · have h2 : idx.val < p + n := by omega
    simp only [Fin.val_cast, h1, h2, ↓reduceDIte]
  · have h2 : ¬ idx.val < p + n := by omega
    simp only [Fin.val_cast, h1, h2, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    omega

private theorem shelah_cube_step_ins {k' r m p n p1 s s0 N : ℕ} (hk' : 1 ≤ k')
    (hpref : p1 = p + n) (hps_m : p + s0 = N) (hps_m1 : p1 + s = N) (hs0 : s0 = n + s)
    (c : (Fin N → Fin (k' + 1)) → Fin r)
    {G : (Fin m → Fin (k' + 1)) → (Fin p → Fin (k' + 1))}
    (hGins : ∀ (t : Fin m) (γ : Fin m → Fin (k' + 1)) (u : Fin s0 → Fin (k' + 1)),
      c (fun idx => appendFin (G (Function.update γ t ⟨k', Nat.lt_succ_self k'⟩)) u
          (Fin.cast hps_m.symm idx)) =
      c (fun idx => appendFin (G (Function.update γ t ⟨k' - 1, by omega⟩)) u
          (Fin.cast hps_m.symm idx)))
    {g_m : Fin (k' + 1) → Fin n → Fin (k' + 1)}
    (hprof : ∀ (γ : Fin m → Fin (k' + 1)) (u : Fin s → Fin (k' + 1)),
      c (fun idx => appendFin (appendFin (G γ) (g_m ⟨k', Nat.lt_succ_self k'⟩)) u
          (Fin.cast (by omega : N = p + n + s) idx)) =
      c (fun idx => appendFin (appendFin (G γ) (g_m ⟨k' - 1, by omega⟩)) u
          (Fin.cast (by omega : N = p + n + s) idx))) :
    let G' (γ : Fin (m + 1) → Fin (k' + 1)) : Fin p1 → Fin (k' + 1) :=
      fun idx => appendFin (G fun t => γ t.castSucc) (g_m (γ (Fin.last m))) (Fin.cast hpref idx)
    ∀ (t : Fin (m + 1)) (γ : Fin (m + 1) → Fin (k' + 1)) (u : Fin s → Fin (k' + 1)),
      c (fun idx => appendFin (G' (Function.update γ t ⟨k', Nat.lt_succ_self k'⟩)) u
          (Fin.cast hps_m1.symm idx)) =
      c (fun idx => appendFin (G' (Function.update γ t ⟨k' - 1, by omega⟩)) u
          (Fin.cast hps_m1.symm idx)) := by
  intro G' t γ u
  let lastSym : Fin (k' + 1) := ⟨k', Nat.lt_succ_self k'⟩
  let prevSym : Fin (k' + 1) := ⟨k' - 1, by omega⟩
  rw [appendFin_ext_cast hpref hps_m1, appendFin_ext_cast hpref hps_m1]
  by_cases htm : t.val < m
  · let t₀ : Fin m := ⟨t.val, htm⟩
    have hlast_ne : Fin.last m ≠ t := by fin_index
    have hpref_upd : ∀ sym : Fin (k' + 1),
        (fun v : Fin m => Function.update γ t sym v.castSucc) =
          Function.update (fun v : Fin m => γ v.castSucc) t₀ sym := fun sym => by
      funext v
      by_cases hv : v = t₀
      · subst hv
        have : t₀.castSucc = t := Fin.ext rfl
        simp [this]
      · have hne' : v.castSucc ≠ t := by fin_index [t₀]
        simp [Function.update_of_ne hne', Function.update_of_ne hv]
    rw [Function.update_of_ne hlast_ne, Function.update_of_ne hlast_ne,
      hpref_upd lastSym, hpref_upd prevSym]
    let u' : Fin s0 → Fin (k' + 1) :=
      fun i => appendFin (g_m (γ (Fin.last m))) u (Fin.cast hs0 i)
    have hassoc : ∀ w : Fin p → Fin (k' + 1),
        (fun idx : Fin N => appendFin (appendFin w (g_m (γ (Fin.last m)))) u
            (Fin.cast (by omega : N = p + n + s) idx)) =
          fun idx => appendFin w u' (Fin.cast hps_m.symm idx) := fun w => by
      funext idx
      dsimp only [u']
      rw [appendFin_assoc]
      unfold appendFin
      by_cases h1 : idx.val < p
      · simp [h1]
      · simp only [Fin.val_cast, h1, ↓reduceDIte]
    rw [hassoc, hassoc]
    exact hGins t₀ (fun v => γ v.castSucc) u'
  · have ht_last : t = Fin.last m := by fin_index
    subst ht_last
    have hpref_eq : ∀ sym : Fin (k' + 1),
        (fun v : Fin m => Function.update γ (Fin.last m) sym v.castSucc) =
          fun v : Fin m => γ v.castSucc := fun sym =>
      funext fun v => Function.update_of_ne (Fin.castSucc_ne_last v) sym γ
    rw [hpref_eq lastSym, hpref_eq prevSym, Function.update_self, Function.update_self]
    exact hprof (fun v => γ v.castSucc) u

private theorem shelah_cube_induction {k' r M : ℕ} (hk' : 1 ≤ k')
    (c : (Fin (shelahSuffixSum k' r M M) → Fin (k' + 1)) → Fin r) :
    let N := shelahSuffixSum k' r M M
    let suf (m : ℕ) := shelahSuffixSum k' r M (M - m)
    let pref (m : ℕ) := N - suf m
    ∀ (m : ℕ), m ≤ M →
      ∃ (G : (Fin m → Fin (k' + 1)) → (Fin (pref m) → Fin (k' + 1)))
        (W : Fin m → Finset (Fin (pref m))),
        (∀ t : Fin m, (W t).Nonempty) ∧
        Pairwise (fun t₁ t₂ => Disjoint (W t₁) (W t₂)) ∧
        (∀ i : Fin (pref m),
          (∀ t : Fin m, i ∈ W t → ∀ γ, G γ i = γ t) ∧
          ((∀ t : Fin m, i ∉ W t) → ∃ val : Fin (k' + 1), ∀ γ, G γ i = val)) ∧
        (∀ (t : Fin m) (γ : Fin m → Fin (k' + 1)) (s : Fin (suf m) → Fin (k' + 1)),
          have hps : pref m + suf m = N :=
            Nat.sub_add_cancel (shelahSuffixSum_mono k' r M (Nat.sub_le M m))
          c (fun idx => appendFin (G (Function.update γ t ⟨k', Nat.lt_succ_self k'⟩)) s
              (Fin.cast hps.symm idx)) =
          c (fun idx => appendFin (G (Function.update γ t ⟨k' - 1, by omega⟩)) s
              (Fin.cast hps.symm idx))) := by
  intro N suf pref m
  induction m with
  | zero =>
    intro _
    have hp0 : pref 0 = 0 := by simp [pref, suf, N]
    exact ⟨fun _ i => Fin.elim0 (hp0 ▸ i), fun t => Fin.elim0 t,
      fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun i => Fin.elim0 (hp0 ▸ i), fun t => Fin.elim0 t⟩
  | succ m ih =>
    intro hm
    obtain ⟨G, W, hWne, hWdisj, hGline, hGins⟩ := ih (Nat.le_of_succ_le hm)
    have hsuf_eq : suf m = suf (m + 1) + r ^ ((k' + 1) ^ (m + suf (m + 1))) := by
      have hsub : M - m = (M - (m + 1)) + 1 := by omega
      have hidx : M - 1 - (M - (m + 1)) = m := by omega
      dsimp only [suf]
      rw [hsub, shelahSuffixSum, hidx]
    set n_m : ℕ := r ^ ((k' + 1) ^ (m + suf (m + 1)))
    have hps_m : pref m + suf m = N :=
      Nat.sub_add_cancel (shelahSuffixSum_mono k' r M (Nat.sub_le M m))
    have hps_m1 : pref (m + 1) + suf (m + 1) = N :=
      Nat.sub_add_cancel (shelahSuffixSum_mono k' r M (Nat.sub_le M (m + 1)))
    have hpref_eq : pref (m + 1) = pref m + n_m := by omega
    let prevSym : Fin (k' + 1) := ⟨k' - 1, by omega⟩
    let lastSym : Fin (k' + 1) := ⟨k', Nat.lt_succ_self k'⟩
    obtain ⟨a, b, hab, hprof⟩ :=
      shelah_cube_step_pigeonhole c G (by omega : N = pref m + n_m + suf (m + 1)) prevSym lastSym
    let g_m (α : Fin (k' + 1)) : Fin n_m → Fin (k' + 1) :=
      fun idx => if idx.val < a.val then prevSym else if idx.val < b.val then α else lastSym
    have hgm_prev : g_m prevSym = fun idx => if idx.val < b.val then prevSym else lastSym := by
      funext idx
      simp only [g_m]
      split_ifs <;> first | rfl | omega
    have hgm_last : g_m lastSym = fun idx => if idx.val < a.val then prevSym else lastSym := by
      funext idx
      simp only [g_m]
      split_ifs <;> rfl
    let Wlast : Finset (Fin n_m) :=
      univ.filter fun idx : Fin n_m => a.val ≤ idx.val ∧ idx.val < b.val
    let G' (γ : Fin (m + 1) → Fin (k' + 1)) : Fin (pref (m + 1)) → Fin (k' + 1) :=
      fun i =>
        appendFin (G fun t => γ t.castSucc) (g_m (γ (Fin.last m))) (Fin.cast hpref_eq i)
    let W' (t : Fin (m + 1)) : Finset (Fin (pref (m + 1))) :=
      if ht : t.val < m then (W ⟨t.val, ht⟩).map (shelahStepEmbL hpref_eq)
      else Wlast.map (shelahStepEmbR hpref_eq)
    refine ⟨G', W', fun t => ?_, shelah_cube_step_disjoint hpref_eq hWdisj Wlast, fun i => ?_, ?_⟩
    · dsimp only [W']
      split_ifs with ht
      · exact (hWne ⟨t.val, ht⟩).map
      · exact Finset.Nonempty.map (⟨⟨a.val, by omega⟩, by
          simp only [Wlast, mem_filter, mem_univ, true_and]
          exact ⟨le_rfl, hab⟩⟩ : Wlast.Nonempty)
    · by_cases hi : i.val < pref m
      · exact shelah_cube_step_line_left hpref_eq Wlast g_m hGline hi
      · exact shelah_cube_step_line_right hpref_eq prevSym lastSym hi
    · exact shelah_cube_step_ins hk' hpref_eq hps_m hps_m1 (by omega) c hGins
        (fun γ u => by
          rw [hgm_last, hgm_prev]
          exact hprof γ u)

private theorem hales_jewett_lift_cube {k' r M : ℕ} (hk' : 1 ≤ k')
    (c : (Fin (shelahSuffixSum k' r M M) → Fin (k' + 1)) → Fin r) :
    let N := shelahSuffixSum k' r M M
    ∃ (G : (Fin M → Fin (k' + 1)) → (Fin N → Fin (k' + 1))) (W : Fin M → Finset (Fin N)),
      (∀ t : Fin M, (W t).Nonempty) ∧
      (∀ i : Fin N,
        (∀ t : Fin M, i ∈ W t → ∀ γ, G γ i = γ t) ∧
        ((∀ t : Fin M, i ∉ W t) → ∃ val : Fin (k' + 1), ∀ γ, G γ i = val)) ∧
      (∀ (t : Fin M) (γ : Fin M → Fin (k' + 1)),
        c (G (Function.update γ t ⟨k', Nat.lt_succ_self k'⟩)) =
          c (G (Function.update γ t ⟨k' - 1, by omega⟩))) := by
  intro N
  obtain ⟨G₀, W₀, hW₀ne, _, hG₀line, hG₀ins⟩ := shelah_cube_induction hk' c M le_rfl
  have hsufM : shelahSuffixSum k' r M (M - M) = 0 := by simp [shelahSuffixSum]
  have hprefM : N - shelahSuffixSum k' r M (M - M) = N := by omega
  let G : (Fin M → Fin (k' + 1)) → (Fin N → Fin (k' + 1)) :=
    fun γ i => G₀ γ (Fin.cast hprefM.symm i)
  let embM : Fin (N - shelahSuffixSum k' r M (M - M)) ↪ Fin N :=
    ⟨Fin.cast hprefM, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hembM_val : ∀ x, (embM x).val = x.val := fun _ => rfl
  refine ⟨G, fun t => (W₀ t).map embM, fun t => (hW₀ne t).map, fun i => ?_, fun t γ => ?_⟩
  · let i₀ : Fin (N - shelahSuffixSum k' r M (M - M)) := Fin.cast hprefM.symm i
    refine ⟨fun t ht γ => ?_, fun hnot => ?_⟩
    · rcases Finset.mem_map.mp ht with ⟨i₁, hi₁, heq⟩
      have hi₁_eq : i₁ = i₀ := Fin.ext <| by
        simpa only [hembM_val, i₀, Fin.val_cast] using congrArg Fin.val heq
      subst hi₁_eq
      exact (hG₀line i₀).left t hi₁ γ
    · exact (hG₀line i₀).right fun t ht =>
        hnot t (Finset.mem_map.mpr ⟨i₀, ht, Fin.ext rfl⟩)
  · let s0 : Fin (shelahSuffixSum k' r M (M - M)) → Fin (k' + 1) :=
      fun i => Fin.elim0 (hsufM ▸ i)
    have hstep := hG₀ins t γ s0
    dsimp only at hstep
    have heq_app : ∀ γ' (h : N - shelahSuffixSum k' r M (M - M) +
          shelahSuffixSum k' r M (M - M) = N),
        (fun idx : Fin N => appendFin (G₀ γ') s0 (Fin.cast h.symm idx)) = G γ' := fun γ' h => by
      funext idx
      dsimp only [appendFin, G]
      have hlt : (Fin.cast h.symm idx).val < N - shelahSuffixSum k' r M (M - M) := by fin_index
      rw [dite_eq_left hlt]
      rfl
    rw [heq_app _ (Nat.sub_add_cancel (shelahSuffixSum_mono k' r M (Nat.sub_le M M))),
      heq_app _ (Nat.sub_add_cancel (shelahSuffixSum_mono k' r M (Nat.sub_le M M)))] at hstep
    exact hstep

private theorem hales_jewett_step_isCombLine {k' M N : ℕ}
    {G : (Fin M → Fin (k' + 1)) → (Fin N → Fin (k' + 1))} {W : Fin M → Finset (Fin N)}
    (hWne : ∀ t : Fin M, (W t).Nonempty)
    (hGline : ∀ i : Fin N,
      (∀ t : Fin M, i ∈ W t → ∀ γ, G γ i = γ t) ∧
      ((∀ t : Fin M, i ∉ W t) → ∃ val : Fin (k' + 1), ∀ γ, G γ i = val))
    {S : Finset (Fin M)} (hSne : S.Nonempty) (f₀ : Fin M → Fin k') :
    IsCombLine fun (a : Fin (k' + 1)) => G fun t => if t ∈ S then a else (f₀ t).castSucc := by
  let L_ext (a : Fin (k' + 1)) (t : Fin M) : Fin (k' + 1) :=
    if t ∈ S then a else (f₀ t).castSucc
  have hWline_ne : (S.biUnion W).Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hSne
    obtain ⟨i₀, hi₀⟩ := hWne t₀
    exact ⟨i₀, Finset.mem_biUnion.mpr ⟨t₀, ht₀, hi₀⟩⟩
  refine ⟨S.biUnion W, fun i => G (L_ext 0) i, hWline_ne, fun a i => ?_⟩
  dsimp only
  by_cases hi : i ∈ S.biUnion W
  · rw [ite_eq_left hi]
    rcases Finset.mem_biUnion.mp hi with ⟨t, htS, hit⟩
    change G (L_ext a) i = a
    rw [(hGline i).left t hit (L_ext a)]
    simp [L_ext, htS]
  · rw [ite_eq_right hi]
    by_cases hex : ∃ t : Fin M, i ∈ W t
    · rcases hex with ⟨t, hit⟩
      have ht_notS : t ∉ S := fun htS => hi (Finset.mem_biUnion.mpr ⟨t, htS, hit⟩)
      change G (L_ext a) i = G (L_ext 0) i
      rw [(hGline i).left t hit (L_ext a), (hGline i).left t hit (L_ext 0)]
      simp [L_ext, ht_notS]
    · push Not at hex
      obtain ⟨val, hval⟩ := (hGline i).right hex
      change G (L_ext a) i = G (L_ext 0) i
      rw [hval (L_ext a), hval (L_ext 0)]

private theorem hales_jewett_step_flip {k' r M N : ℕ} (hk' : 1 ≤ k')
    (c : (Fin N → Fin (k' + 1)) → Fin r)
    (G : (Fin M → Fin (k' + 1)) → (Fin N → Fin (k' + 1)))
    (hGins : ∀ (t : Fin M) (γ : Fin M → Fin (k' + 1)),
      c (G (Function.update γ t ⟨k', Nat.lt_succ_self k'⟩)) =
        c (G (Function.update γ t ⟨k' - 1, by omega⟩)))
    (S : Finset (Fin M)) (f₀ : Fin M → Fin k') :
    ∀ T : Finset (Fin M), T ⊆ S →
      c (G fun t => if t ∈ T then ⟨k', Nat.lt_succ_self k'⟩
        else if t ∈ S then ⟨k' - 1, by omega⟩ else (f₀ t).castSucc) =
      c (G fun t => if t ∈ S then ⟨k' - 1, by omega⟩ else (f₀ t).castSucc) := by
  intro T
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert t₀ T' ht₀ ihT =>
    intro hsub
    have ht₀S : t₀ ∈ S := hsub (Finset.mem_insert_self t₀ T')
    have hT'sub : T' ⊆ S := fun t ht => hsub (Finset.mem_insert_of_mem ht)
    let γ : Fin M → Fin (k' + 1) := fun t =>
      if t ∈ T' then ⟨k', Nat.lt_succ_self k'⟩
      else if t ∈ S then ⟨k' - 1, by omega⟩ else (f₀ t).castSucc
    have h1 : (fun t => if t ∈ insert t₀ T' then ⟨k', Nat.lt_succ_self k'⟩
        else if t ∈ S then ⟨k' - 1, by omega⟩ else (f₀ t).castSucc) =
        Function.update γ t₀ ⟨k', Nat.lt_succ_self k'⟩ := by
      funext t
      by_cases hteq : t = t₀
      · subst hteq
        simp
      · simp [γ, hteq]
    have h2 : γ = Function.update γ t₀ ⟨k' - 1, by omega⟩ := by
      funext t
      by_cases hteq : t = t₀
      · subst hteq
        simp [γ, ht₀, ht₀S]
      · simp [Function.update_of_ne hteq]
    rw [h1, hGins t₀ γ, ← h2]
    exact ihT hT'sub

private theorem hales_jewett_step_mono {k' r M N : ℕ} (hk' : 1 ≤ k')
    (c : (Fin N → Fin (k' + 1)) → Fin r)
    (G : (Fin M → Fin (k' + 1)) → Fin N → Fin (k' + 1))
    (hGins : ∀ (t : Fin M) (γ : Fin M → Fin (k' + 1)),
      c (G (Function.update γ t ⟨k', Nat.lt_succ_self k'⟩)) =
      c (G (Function.update γ t ⟨k' - 1, by omega⟩)))
    {col : Fin r} {L₀ : Fin k' → Fin M → Fin k'} {S : Finset (Fin M)} {f₀ : Fin M → Fin k'}
    (hL₀ : ∀ (a : Fin k') (t : Fin M), L₀ a t = if t ∈ S then a else f₀ t)
    (hmono₀ : ∀ a : Fin k', c (G fun t => (L₀ a t).castSucc) = col) (a : Fin (k' + 1)) :
    c (G fun t => if t ∈ S then a else (f₀ t).castSucc) = col := by
  by_cases ha : a.val < k'
  · let a₀ : Fin k' := ⟨a.val, ha⟩
    have hL_eq : (fun t => if t ∈ S then a else (f₀ t).castSucc) =
        fun t => (L₀ a₀ t).castSucc := by
      funext t
      rw [hL₀ a₀ t]
      split_ifs
      · exact Fin.ext rfl
      · rfl
    rw [hL_eq]
    exact hmono₀ a₀
  · have ha_eq : a = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext <| by
      have ha_lt : a.val < k' + 1 := a.isLt
      dsimp only
      omega
    subst ha_eq
    have h1 : (fun t => if t ∈ S then (⟨k', Nat.lt_succ_self k'⟩ : Fin (k' + 1))
          else (f₀ t).castSucc) =
        fun t => if t ∈ S then ⟨k', Nat.lt_succ_self k'⟩
          else if t ∈ S then ⟨k' - 1, by omega⟩ else (f₀ t).castSucc := by
      funext t
      split_ifs <;> rfl
    have h2 : (fun t => if t ∈ S then (⟨k' - 1, by omega⟩ : Fin (k' + 1))
          else (f₀ t).castSucc) =
        fun t => (L₀ ⟨k' - 1, by omega⟩ t).castSucc := by
      funext t
      rw [hL₀ ⟨k' - 1, by omega⟩ t]
      split_ifs
      · exact Fin.ext rfl
      · rfl
    rw [h1, hales_jewett_step_flip hk' c G hGins S f₀ S Subset.rfl, h2]
    exact hmono₀ ⟨k' - 1, by omega⟩

/-- Shelah's primitive-recursive proof [Shelah1988] of the Hales–Jewett combinatorial lines theorem
[HalesJewett1963]: for every alphabet size `1 ≤ k` and color count `1 ≤ r`, `1 ≤ shelahHJ k r` and
every `r`-coloring of `Fin (shelahHJ k r) → Fin k` admits a monochromatic combinatorial line. -/
theorem hales_jewett_combLine {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    1 ≤ shelahHJ k r ∧
    ∀ c : (Fin (shelahHJ k r) → Fin k) → Fin r,
      ∃ (col : Fin r) (L : Fin k → Fin (shelahHJ k r) → Fin k),
        IsCombLine L ∧ ∀ a : Fin k, c (L a) = col := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨le_rfl, fun c => ?_⟩
      let L : Fin 1 → Fin 1 → Fin 1 := fun _ _ => 0
      refine ⟨c (L 0), L, ⟨univ, fun _ => 0, ⟨⟨0, Nat.zero_lt_one⟩, mem_univ _⟩,
        fun a i => by
          fin_cases a
          fin_cases i
          rfl⟩,
        fun a => by
          fin_cases a
          rfl⟩
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      obtain ⟨hMpos, ih_c⟩ := ih hk1
      set k' := k + 1
      set M := shelahHJ k' r
      refine ⟨shelahSuffixSum_pos k' r M M hr hMpos, fun c => ?_⟩
      obtain ⟨G, W, hWne, hGline, hGins⟩ := hales_jewett_lift_cube hk1 c
      obtain ⟨col, L₀, ⟨S, f₀, hSne, hL₀⟩, hmono₀⟩ :=
        ih_c fun w => c (G fun t => (w t).castSucc)
      let L (a : Fin (k' + 1)) : Fin (shelahHJ (k' + 1) r) → Fin (k' + 1) :=
        G fun t => if t ∈ S then a else (f₀ t).castSucc
      exact ⟨col, L, hales_jewett_step_isCombLine hWne hGline hSne f₀,
        hales_jewett_step_mono hk1 c G hGins hL₀ hmono₀⟩

/-- Exact Hales–Jewett sharpness: `shelahHJ k 1 = 1` for all `k ≥ 1` (with `N = 0` admitting no
combinatorial line) and `shelahHJ 2 r = r` for all `r ≥ 1`, while `Fin (r - 1) → Fin 2` admits an
explicit Hamming-weight `r`-coloring with zero monochromatic combinatorial lines. -/
theorem hales_jewett_exact_sharpness :
    (∀ k : ℕ, 1 ≤ k → shelahHJ k 1 = 1 ∧ ¬ ∃ L : Fin k → Fin 0 → Fin k, IsCombLine L) ∧
    (∀ r : ℕ, 1 ≤ r →
      shelahHJ 2 r = r ∧
      ∃ c : (Fin (r - 1) → Fin 2) → Fin r,
        ∀ L : Fin 2 → Fin (r - 1) → Fin 2, IsCombLine L → c (L 0) ≠ c (L 1)) := by
  refine ⟨fun k hk => ⟨?_, ?_⟩, fun r hr => ⟨?_, ?_⟩⟩
  · induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => rfl
      | succ m' =>
        have hM : shelahHJ (m' + 1) 1 = 1 := ih (Nat.succ_pos m')
        simp [shelahHJ, hM, shelahSuffixSum]
  · rintro ⟨L, W, _, ⟨i, _⟩, _⟩
    exact Fin.elim0 i
  · simp [shelahHJ, shelahSuffixSum]
  · refine ⟨fun w => ⟨∑ i : Fin (r - 1), (w i).val, by
      calc (∑ i : Fin (r - 1), (w i).val)
          ≤ ∑ _ : Fin (r - 1), 1 := Finset.sum_le_sum fun i _ => by
            have := (w i).isLt
            omega
        _ = r - 1 := by simp
        _ < r := by omega⟩, fun L hL heq => ?_⟩
    rcases hL with ⟨W, f, hWne, hL⟩
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hsum : ∀ a : Fin 2, (∑ i : Fin (r - 1), (L a i).val) =
        (∑ _ ∈ W, a.val) + ∑ i ∈ univ \ W, (f i).val := fun a => by
      rw [← Finset.sum_add_sum_compl W fun i => (L a i).val]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by rw [hL a i, ite_eq_left hi]
      · exact Finset.sum_congr rfl fun i hi => by
          rw [hL a i, ite_eq_right (Finset.mem_sdiff.mp hi).right]
    have hsum1 := hsum 1
    have hsum0 := hsum 0
    have hpos : 0 < W.card := Finset.Nonempty.card_pos hWne
    simp only [Finset.sum_const, smul_eq_mul, Fin.val_one, Fin.val_zero, mul_one, mul_zero,
      zero_add] at hsum1 hsum0
    omega

/-! ### 2. van der Waerden, Gallai–Witt, Deuber, Brauer, & Schur / Folkman–Rado–Sanders -/

/-- Explicit primitive-recursive van der Waerden bound derived from `shelahHJ` ([Shelah1988]). -/
@[expose] def shelahVDW (k r : ℕ) : ℕ := (k - 1) * shelahHJ k r + 1

/-- van der Waerden's arithmetic progression theorem ([VanDerWaerden1927]) with explicit
primitive-recursive bound `shelahVDW k r` ([Shelah1988]): every `r`-coloring of
`Fin (shelahVDW k r)` contains a monochromatic `k`-term arithmetic progression with common
difference `1 ≤ d`. -/
theorem van_der_waerden_ap {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (c : Fin (shelahVDW k r) → Fin r) :
    ∃ (col : Fin r) (a d : ℕ) (hb : ∀ j : Fin k, a + j.val * d < shelahVDW k r),
      1 ≤ d ∧ ∀ j : Fin k, c ⟨a + j.val * d, hb j⟩ = col := by
  set N := shelahHJ k r
  let φ : (Fin N → Fin k) → Fin (shelahVDW k r) := fun w =>
    ⟨∑ i : Fin N, (w i).val, by
      calc (∑ i : Fin N, (w i).val)
          ≤ ∑ _ : Fin N, (k - 1) := Finset.sum_le_sum fun i _ => by
            have := (w i).isLt
            omega
        _ = N * (k - 1) := by simp
        _ < (k - 1) * N + 1 := by
            rw [Nat.mul_comm]
            exact Nat.lt_succ_self _⟩
  obtain ⟨_, hHJ⟩ := hales_jewett_combLine hk hr
  obtain ⟨col, L, ⟨W, f, hWne, hL⟩, hmono⟩ := hHJ (c ∘ φ)
  let a : ℕ := ∑ i ∈ univ \ W, (f i).val
  let d : ℕ := W.card
  have hsum : ∀ j : Fin k, (∑ i : Fin N, (L j i).val) = a + j.val * d := fun j => by
    rw [← Finset.sum_add_sum_compl W fun i => (L j i).val, Nat.add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        rw [hL j i, ite_eq_right (Finset.mem_sdiff.mp hi).right]
    · calc (∑ i ∈ W, (L j i).val) = ∑ _ ∈ W, j.val :=
            Finset.sum_congr rfl fun i hi => by rw [hL j i, ite_eq_left hi]
        _ = d * j.val := by simp [d]
        _ = j.val * d := Nat.mul_comm d j.val
  have hb : ∀ j : Fin k, a + j.val * d < shelahVDW k r := fun j => by
    rw [← hsum j]
    exact (φ (L j)).isLt
  refine ⟨col, a, d, hb, Finset.Nonempty.card_pos hWne, fun j => ?_⟩
  have heq : (⟨a + j.val * d, hb j⟩ : Fin (shelahVDW k r)) = φ (L j) := Fin.ext (hsum j).symm
  rw [heq]
  exact hmono j

/-- Gallai–Witt multidimensional homothetic-copy theorem ([Witt1952]): for every `m : ℕ`, every
nonempty finite pattern `F : Finset (Fin m → ℕ)`, and every `1 ≤ r`, there exists `N ≥ 1` such
that every `r`-coloring of `[N]^m` contains a monochromatic positive homothet `a + d • F`
(`1 ≤ d`). -/
theorem gallai_witt_multidim {m r : ℕ} (hr : 1 ≤ r) (F : Finset (Fin m → ℕ)) (hF : F.Nonempty) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : (Fin m → Fin N) → Fin r,
      ∃ (col : Fin r) (a : Fin m → ℕ) (d : ℕ)
        (hb : ∀ v ∈ F, ∀ j : Fin m, a j + d * v j < N),
        1 ≤ d ∧ ∀ v (hv : v ∈ F), c (fun j => ⟨a j + d * v j, hb v hv j⟩) = col := by
  let k := F.card
  have hk : 1 ≤ k := Finset.Nonempty.card_pos hF
  have e : Fin k ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let B : ℕ := univ.sup fun p : Fin k × Fin m => (e p.fst).val p.snd
  let H := shelahHJ k r
  let N := B * H + 1
  refine ⟨N, Nat.succ_pos _, fun c => ?_⟩
  let Φ : (Fin H → Fin k) → (Fin m → Fin N) := fun w j =>
    ⟨∑ i : Fin H, (e (w i)).val j, by
      calc (∑ i : Fin H, (e (w i)).val j)
          ≤ ∑ _ : Fin H, B := Finset.sum_le_sum fun i _ =>
            Finset.le_sup (f := fun p : Fin k × Fin m => (e p.fst).val p.snd)
              (mem_univ (w i, j))
        _ = H * B := by simp
        _ < B * H + 1 := by
            rw [Nat.mul_comm]
            exact Nat.lt_succ_self _⟩
  obtain ⟨_, hHJ⟩ := hales_jewett_combLine hk hr
  obtain ⟨col, L, ⟨W, f, hWne, hL⟩, hmono⟩ := hHJ (c ∘ Φ)
  let a : Fin m → ℕ := fun j => ∑ i ∈ univ \ W, (e (f i)).val j
  let d : ℕ := W.card
  have hsum : ∀ (t : Fin k) (j : Fin m),
      (∑ i : Fin H, (e (L t i)).val j) = a j + d * (e t).val j := fun t j => by
    rw [← Finset.sum_add_sum_compl W fun i => (e (L t i)).val j, Nat.add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        rw [hL t i, ite_eq_right (Finset.mem_sdiff.mp hi).right]
    · calc (∑ i ∈ W, (e (L t i)).val j) = ∑ _ ∈ W, (e t).val j :=
            Finset.sum_congr rfl fun i hi => by rw [hL t i, ite_eq_left hi]
        _ = d * (e t).val j := by simp [d]
  have hb : ∀ v ∈ F, ∀ j : Fin m, a j + d * v j < N := fun v hv j => by
    let t := e.symm ⟨v, hv⟩
    have het : (e t).val = v := by simp [t]
    rw [← het, ← hsum t j]
    exact (Φ (L t) j).isLt
  refine ⟨col, a, d, hb, Finset.Nonempty.card_pos hWne, fun v hv => ?_⟩
  let t := e.symm ⟨v, hv⟩
  have het : (e t).val = v := by simp [t]
  have hpt : (fun j : Fin m => (⟨a j + d * v j, hb v hv j⟩ : Fin N)) = Φ (L t) := by
    funext j
    apply Fin.ext
    dsimp only [Φ]
    rw [hsum t j, het]
  rw [hpt]
  exact hmono t

/-- Inner color-induction step for Deuber's primitive-recursive `(m, p, c)`-sets bound
([Deuber1973]). -/
@[expose] def deuberBoundStep (m' p c : ℕ) (prev : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => (c + p) * (p + 1) ^ (m' + 2)
  | r' + 2 =>
    let M' := deuberBoundStep m' p c prev (r' + 1)
    let K := max p c * M'
    let L := prev (r' + 2)
    let Q := L.factorial
    let W := shelahVDW (2 * K * Q + 1) ((r' + 2) ^ L)
    c * L * W

/-- Explicit primitive-recursive bound `deuberBound m p c r ≥ 1` for monochromatic `(m, p, c)`-sets
in `{1, …, N}` ([Deuber1973]). -/
@[expose] def deuberBound : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, c, _ => max 1 c
  | m' + 1, p, c, r => deuberBoundStep m' p c (deuberBound m' p c) r

private theorem deuberBoundStep_pos {m' p c : ℕ} {prev : ℕ → ℕ}
    (hc : 1 ≤ c) (hprev : ∀ r, 1 ≤ r → 1 ≤ prev r) :
    ∀ r, 1 ≤ r → 1 ≤ deuberBoundStep m' p c prev r
  | 0, hr => by omega
  | 1, _ => by
    unfold deuberBoundStep
    exact Nat.mul_pos (by omega) (Nat.pow_pos (Nat.succ_pos p))
  | r' + 2, _ => by
    unfold deuberBoundStep
    have hL : 1 ≤ prev (r' + 2) := hprev (r' + 2) (by omega)
    have hW : 1 ≤ shelahVDW (2 * (max p c * deuberBoundStep m' p c prev (r' + 1)) *
        (prev (r' + 2)).factorial + 1) ((r' + 2) ^ prev (r' + 2)) := by
      unfold shelahVDW
      omega
    exact Nat.mul_pos (Nat.mul_pos hc hL) hW

private theorem deuberBound_pos (m : ℕ) {p c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) :
    1 ≤ deuberBound m p c r := by
  induction m generalizing r with
  | zero => simp [deuberBound]
  | succ m' ih => exact deuberBoundStep_pos hc (fun r' hr' => ih hr') r hr

private theorem geom_sum_tail (p : ℕ) :
    ∀ (k : ℕ), p * ∑ j : Fin k, (p + 1) ^ j.val + 1 = (p + 1) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih := geom_sum_tail p k
    have h1 : p * (p + 1) ^ k + (p + 1) ^ k = (p + 1) ^ (k + 1) := by
      rw [pow_succ]
      ring
    omega

private theorem deuber_mpc_one_color_tail (m' p : ℕ) (i : Fin (m' + 2))
    (lam : Fin (m' + 2) → ℤ) (hzero : ∀ j : Fin (m' + 2), j ≤ i → lam j = 0)
    (hlam : ∀ j : Fin (m' + 2), (lam j).natAbs ≤ p) :
    let x : Fin (m' + 2) → ℕ := fun j => (p + 1) ^ (m' + 1 - j.val)
    (∑ j : Fin (m' + 2), lam j * (x j : ℤ)).natAbs ≤ x i - 1 := by
  intro x
  have htail_sum : (∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), x j) =
      ∑ t : Fin (m' + 1 - i.val), (p + 1) ^ t.val := by
    refine Finset.sum_bij (fun j hj =>
        ⟨m' + 1 - j.val, by
          have hlt := (Finset.mem_filter.mp hj).right
          have hjlt := j.isLt
          omega⟩)
      (fun _ _ => mem_univ _)
      (fun j₁ _ j₂ _ h => by
        have h1 := j₁.isLt
        have h2 := j₂.isLt
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun t _ => ⟨⟨m' + 1 - t.val, by omega⟩,
        by
          simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
          omega,
        by
          apply Fin.ext
          dsimp only
          omega⟩)
      (fun _ _ => rfl)
  have hmul : p * ∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), x j = x i - 1 := by
    have hg := geom_sum_tail p (m' + 1 - i.val)
    rw [htail_sum]
    dsimp only [x]
    omega
  have hsplit : (∑ j : Fin (m' + 2), lam j * (x j : ℤ)) =
      ∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), lam j * (x j : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ fun j => i < j]
    have h0 : (∑ j ∈ univ.filter (fun j : Fin (m' + 2) => ¬ i < j), lam j * (x j : ℤ)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hzero j (not_lt.mp (Finset.mem_filter.mp hj).right), zero_mul]
    rw [h0, add_zero]
  rw [hsplit]
  calc (∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), lam j * (x j : ℤ)).natAbs
      ≤ ∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), (lam j * (x j : ℤ)).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), p * x j :=
        Finset.sum_le_sum fun j _ => by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_right (x j) (hlam j)
    _ = p * ∑ j ∈ univ.filter (fun j : Fin (m' + 2) => i < j), x j := (Finset.mul_sum _ _ _).symm
    _ = x i - 1 := hmul

private theorem deuber_mpc_one_color (m' : ℕ) {p c : ℕ} (hp : 1 ≤ p) (hc : 1 ≤ c)
    (col : Fin (deuberBound (m' + 1) p c 1) → Fin 1) :
    ∃ (col₀ : Fin 1) (x : Fin (m' + 2) → ℕ),
      (∀ i : Fin (m' + 2), 1 ≤ x i) ∧
      ∀ (i : Fin (m' + 2)) (lam : Fin (m' + 2) → ℤ),
        (∀ j : Fin (m' + 2), j ≤ i → lam j = 0) →
        (∀ j : Fin (m' + 2), (lam j).natAbs ≤ p) →
        let val : ℤ := (c : ℤ) * (x i : ℤ) + ∑ j : Fin (m' + 2), lam j * (x j : ℤ)
        ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound (m' + 1) p c 1),
          0 < val ∧ col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := by
  let x : Fin (m' + 2) → ℕ := fun i => (p + 1) ^ (m' + 1 - i.val)
  refine ⟨0, x, fun i => Nat.one_le_pow _ _ (Nat.succ_pos p), fun i lam hzero hlam => ?_⟩
  dsimp only
  set S : ℤ := ∑ j : Fin (m' + 2), lam j * (x j : ℤ)
  have htail : S.natAbs ≤ x i - 1 := deuber_mpc_one_color_tail m' p i lam hzero hlam
  have hxi_pos : 1 ≤ x i := Nat.one_le_pow _ _ (Nat.succ_pos p)
  have hxi_le : x i ≤ (p + 1) ^ (m' + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos p) (Nat.sub_le _ _)
  have hS_lo : -((x i - 1 : ℕ) : ℤ) ≤ S := by
    rcases Int.natAbs_eq S with h | h <;> omega
  have hS_hi : S ≤ ((x i - 1 : ℕ) : ℤ) := by
    rcases Int.natAbs_eq S with h | h <;> omega
  have hval_pos : 0 < (c : ℤ) * (x i : ℤ) + S := by
    have : (x i : ℤ) ≤ (c : ℤ) * (x i : ℤ) := by nlinarith
    omega
  have hval_le : ((c : ℤ) * (x i : ℤ) + S).toNat ≤ deuberBound (m' + 1) p c 1 := by
    have h1 : ((c : ℤ) * (x i : ℤ) + S).toNat ≤ (c + 1) * x i := by
      have hle_xi : ((x i - 1 : ℕ) : ℤ) ≤ (x i : ℤ) := by omega
      have : (c : ℤ) * (x i : ℤ) + S ≤ ((c + 1) * x i : ℕ) := by
        push_cast
        linarith
      omega
    have h2 : (c + 1) * x i ≤ (c + p) * (p + 1) ^ (m' + 2) := by
      have hp1 : (p + 1) ^ (m' + 1) ≤ (p + 1) ^ (m' + 2) :=
        Nat.pow_le_pow_right (Nat.succ_pos p) (Nat.le_succ _)
      exact Nat.mul_le_mul (by omega) (hxi_le.trans hp1)
    exact h1.trans h2
  refine ⟨by omega, hval_le, hval_pos, Fin.ext (by omega)⟩

private theorem deuber_ap_eval_color {m' p c r'' a₀ d L K W : ℕ} (hc : 1 ≤ c)
    (col : Fin (deuberBound (m' + 1) p c (r'' + 2)) → Fin (r'' + 2))
    (hN_eq : deuberBound (m' + 1) p c (r'' + 2) = c * L * W)
    (ha'W : (a₀ + 1) + 2 * K * L.factorial * d ≤ W)
    {ψ : Fin L → Fin (r'' + 2)}
    (hvdw : ∀ (i : Fin (2 * K * L.factorial + 1)) (y : Fin L),
      col ⟨c * (y.val + 1) * ((a₀ + i.val * d) + 1) - 1, Nat.sub_one_lt_of_le
        (Nat.mul_pos (Nat.mul_pos hc (Nat.succ_pos _)) (Nat.succ_pos _))
        (by
          rw [hN_eq]
          have hi : a₀ + i.val * d + 1 ≤ W := by
            have := Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp i.isLt)
            omega
          exact Nat.mul_le_mul (Nat.mul_le_mul_left c y.isLt) hi)⟩ = ψ y)
    {y : ℕ} (hy1 : 1 ≤ y) (hyL : y ≤ L) {w : ℤ} (hw : w.natAbs ≤ K) :
    let d₀ : ℕ := (a₀ + 1) + K * L.factorial * d
    let d₁ : ℕ := L.factorial * d
    let val : ℤ := (c : ℤ) * ((y : ℤ) * (d₀ : ℤ) + w * (d₁ : ℤ))
    ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound (m' + 1) p c (r'' + 2)),
      0 < val ∧
      col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ =
        ψ ⟨y - 1, Nat.sub_one_lt_of_le hy1 hyL⟩ := by
  intro d₀ d₁ val
  let Q := L.factorial
  obtain ⟨qy, hQeq⟩ := Nat.dvd_factorial hy1 hyL
  have hqy_le : qy ≤ Q := by
    have : 1 * qy ≤ y * qy := Nat.mul_le_mul_right qy hy1
    omega
  set sZ : ℤ := (K * Q : ℕ) + w * (qy : ℤ)
  have hws : (w * (qy : ℤ)).natAbs ≤ K * Q := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul hw hqy_le
  have hsZ_nn : 0 ≤ sZ := by
    rcases Int.natAbs_eq (w * (qy : ℤ)) with h | h <;> omega
  have hs_le : sZ.toNat ≤ 2 * K * Q := by
    have h2KQ : ((2 * K * Q : ℕ) : ℤ) = (K * Q : ℕ) + (K * Q : ℕ) := by
      push_cast
      ring
    have : sZ ≤ (2 * K * Q : ℕ) := by
      rw [h2KQ]
      rcases Int.natAbs_eq (w * (qy : ℤ)) with h | h <;> omega
    omega
  have hval_eq : val = ((c * y * ((a₀ + 1) + sZ.toNat * d) : ℕ) : ℤ) := by
    have hs_cast : (sZ.toNat : ℤ) = sZ := Int.toNat_of_nonneg hsZ_nn
    have hQ_cast : (Q : ℤ) = (y : ℤ) * (qy : ℤ) := by exact_mod_cast hQeq
    dsimp only [val, d₀, d₁]
    push_cast
    rw [hs_cast]
    dsimp only [sZ]
    push_cast
    rw [hQ_cast]
    ring
  have h1 : 1 ≤ c * y * ((a₀ + 1) + sZ.toNat * d) := Nat.mul_pos (Nat.mul_pos hc hy1) (by omega)
  have h2 : c * y * ((a₀ + 1) + sZ.toNat * d) ≤ deuberBound (m' + 1) p c (r'' + 2) := by
    rw [hN_eq]
    have hle : (a₀ + 1) + sZ.toNat * d ≤ W := by
      have := Nat.mul_le_mul_right d hs_le
      dsimp only [Q] at this
      omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left c hyL) hle
  rw [hval_eq, Int.toNat_natCast]
  refine ⟨h1, h2, by positivity, ?_⟩
  have heqy := hvdw ⟨sZ.toNat, Nat.lt_succ_of_le hs_le⟩ ⟨y - 1, Nat.sub_one_lt_of_le hy1 hyL⟩
  have hidx_eq : a₀ + sZ.toNat * d + 1 = (a₀ + 1) + sZ.toNat * d := by omega
  have hy_eq : y - 1 + 1 = y := by omega
  simpa only [hidx_eq, hy_eq] using heqy

private theorem deuber_ap_product_coloring {m' p c r'' : ℕ} (hc : 1 ≤ c)
    (col : Fin (deuberBound (m' + 1) p c (r'' + 2)) → Fin (r'' + 2)) :
    let M' := deuberBound (m' + 1) p c (r'' + 1)
    let K := max p c * M'
    let L := deuberBound m' p c (r'' + 2)
    let N := deuberBound (m' + 1) p c (r'' + 2)
    ∃ (ψ : Fin L → Fin (r'' + 2)) (d₀ d₁ : ℕ),
      1 ≤ d₀ ∧ 1 ≤ d₁ ∧
      (∀ t : Fin M', 1 ≤ c ^ 2 * (t.val + 1) * d₁ ∧ c ^ 2 * (t.val + 1) * d₁ ≤ N) ∧
      (∀ (y : ℕ) (hy1 : 1 ≤ y) (hyL : y ≤ L) (w : ℤ), w.natAbs ≤ K →
        let val : ℤ := (c : ℤ) * ((y : ℤ) * (d₀ : ℤ) + w * (d₁ : ℤ))
        ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ N),
          0 < val ∧
          col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ =
            ψ ⟨y - 1, Nat.sub_one_lt_of_le hy1 hyL⟩) := by
  intro M' K L N
  let Q := L.factorial
  let W := shelahVDW (2 * K * Q + 1) ((r'' + 2) ^ L)
  have hN_eq : N = c * L * W := rfl
  have hL_pos : 1 ≤ L := deuberBound_pos m' hc (by omega)
  have hQ_pos : 1 ≤ Q := Nat.factorial_pos L
  have heq_pow : Fintype.card (Fin L → Fin (r'' + 2)) = (r'' + 2) ^ L := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let eCol : (Fin L → Fin (r'' + 2)) ≃ Fin ((r'' + 2) ^ L) := Fintype.equivFinOfCardEq heq_pow
  let prodCol : Fin W → Fin ((r'' + 2) ^ L) := fun u =>
    eCol fun y : Fin L =>
      col ⟨c * (y.val + 1) * (u.val + 1) - 1, Nat.sub_one_lt_of_le
        (Nat.mul_pos (Nat.mul_pos hc (Nat.succ_pos _)) (Nat.succ_pos _))
        (Nat.mul_le_mul (Nat.mul_le_mul_left c y.isLt) u.isLt)⟩
  obtain ⟨ψ_idx, a₀, d, hbW, hd_pos, hvdw⟩ :=
    van_der_waerden_ap (k := 2 * K * Q + 1) (r := (r'' + 2) ^ L)
      (Nat.succ_pos _) (Nat.one_le_pow _ _ (by omega)) prodCol
  let ψ : Fin L → Fin (r'' + 2) := eCol.symm ψ_idx
  have ha'W : (a₀ + 1) + 2 * K * Q * d ≤ W := by
    have h := hbW ⟨2 * K * Q, Nat.lt_succ_self _⟩
    dsimp only at h
    omega
  let d₀ : ℕ := (a₀ + 1) + K * Q * d
  let d₁ : ℕ := Q * d
  have hd₀_pos : 1 ≤ d₀ := Nat.le_add_right_of_le (Nat.succ_pos a₀)
  have hd₁_pos : 1 ≤ d₁ := Nat.mul_pos hQ_pos hd_pos
  have hKd₁_lt : K * d₁ < d₀ := by
    have : K * d₁ = K * Q * d := by
      dsimp only [d₁]
      ring
    dsimp only [d₀]
    omega
  have hvdw_pt : ∀ (i : Fin (2 * K * Q + 1)) (y : Fin L),
      col ⟨c * (y.val + 1) * ((a₀ + i.val * d) + 1) - 1, _⟩ = ψ y := fun i y => by
    have hv := congrArg eCol.symm (hvdw i)
    rw [Equiv.symm_apply_apply] at hv
    exact congrFun hv y
  refine ⟨ψ, d₀, d₁, hd₀_pos, hd₁_pos, fun t => ?_,
    fun y hy1 hyL w hw => deuber_ap_eval_color hc col hN_eq ha'W hvdw_pt hy1 hyL hw⟩
  have h2 : c ^ 2 * (t.val + 1) * d₁ ≤ c * K * d₁ := by
    have hle : c * (t.val + 1) ≤ max p c * M' := Nat.mul_le_mul (le_max_right p c) t.isLt
    calc c ^ 2 * (t.val + 1) * d₁ = c * (c * (t.val + 1)) * d₁ := by ring
      _ ≤ c * (max p c * M') * d₁ := Nat.mul_le_mul_right d₁ (Nat.mul_le_mul_left c hle)
  have h3 : c * K * d₁ ≤ c * d₀ := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left c hKd₁_lt.le
  have h4 : c * d₀ ≤ N := by
    rw [hN_eq]
    have hd0W : d₀ ≤ W := by
      dsimp only [d₀]
      have : K * Q * d ≤ 2 * K * Q * d :=
        Nat.mul_le_mul_right d (Nat.mul_le_mul_right Q (Nat.le_mul_of_pos_left K (by decide)))
      omega
    have hle1 : c * d₀ ≤ c * L * d₀ := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left d₀ hL_pos)
    exact hle1.trans (Nat.mul_le_mul_left (c * L) hd0W)
  exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hc) (Nat.succ_pos _)) hd₁_pos,
    h2.trans (h3.trans h4)⟩

private theorem deuber_mpc_step_hit {m' p c r'' d₀ d₁ : ℕ} (hc : 1 ≤ c)
    (hd₀_pos : 1 ≤ d₀) (hd₁_pos : 1 ≤ d₁)
    (col : Fin (deuberBound (m' + 1) p c (r'' + 2)) → Fin (r'' + 2))
    {ψ : Fin (deuberBound m' p c (r'' + 2)) → Fin (r'' + 2)} {col₀ : Fin (r'' + 2)}
    {z : Fin (m' + 1) → ℕ} (hz_pos : ∀ i : Fin (m' + 1), 1 ≤ z i)
    (hz_mpc : ∀ (i : Fin (m' + 1)) (lam : Fin (m' + 1) → ℤ),
      (∀ j : Fin (m' + 1), j ≤ i → lam j = 0) →
      (∀ j : Fin (m' + 1), (lam j).natAbs ≤ p) →
      let val : ℤ := (c : ℤ) * (z i : ℤ) + ∑ j : Fin (m' + 1), lam j * (z j : ℤ)
      ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound m' p c (r'' + 2)),
        0 < val ∧ ψ ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀)
    (hkey : ∀ (y : ℕ) (hy1 : 1 ≤ y) (hyL : y ≤ deuberBound m' p c (r'' + 2)) (w : ℤ)
      (_ : w.natAbs ≤ max p c * deuberBound (m' + 1) p c (r'' + 1)),
      let val : ℤ := (c : ℤ) * ((y : ℤ) * (d₀ : ℤ) + w * (d₁ : ℤ))
      ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound (m' + 1) p c (r'' + 2)),
        0 < val ∧
        col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ =
          ψ ⟨y - 1, Nat.sub_one_lt_of_le hy1 hyL⟩)
    {t : Fin (deuberBound (m' + 1) p c (r'' + 1))}
    (ht_bound : 1 ≤ c ^ 2 * (t.val + 1) * d₁ ∧
      c ^ 2 * (t.val + 1) * d₁ ≤ deuberBound (m' + 1) p c (r'' + 2))
    (ht_col : col ⟨c ^ 2 * (t.val + 1) * d₁ - 1,
      Nat.sub_one_lt_of_le ht_bound.left ht_bound.right⟩ = col₀) :
    ∃ (x : Fin (m' + 2) → ℕ),
      (∀ i : Fin (m' + 2), 1 ≤ x i) ∧
      ∀ (i : Fin (m' + 2)) (lam : Fin (m' + 2) → ℤ),
        (∀ j : Fin (m' + 2), j ≤ i → lam j = 0) →
        (∀ j : Fin (m' + 2), (lam j).natAbs ≤ p) →
        let val : ℤ := (c : ℤ) * (x i : ℤ) + ∑ j : Fin (m' + 2), lam j * (x j : ℤ)
        ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound (m' + 1) p c (r'' + 2)),
          0 < val ∧ col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := by
  let x : Fin (m' + 2) → ℕ :=
    Fin.snoc (fun i : Fin (m' + 1) => c * z i * d₀) (c * (t.val + 1) * d₁)
  have hx_pos : ∀ i : Fin (m' + 2), 1 ≤ x i := fun i => by
    refine Fin.lastCases ?_ (fun i₀ => ?_) i
    · simp only [x, Fin.snoc_last]
      exact Nat.mul_pos (Nat.mul_pos hc (Nat.succ_pos _)) hd₁_pos
    · simp only [x, Fin.snoc_castSucc]
      exact Nat.mul_pos (Nat.mul_pos hc (hz_pos i₀)) hd₀_pos
  refine ⟨x, hx_pos, fun i lam hzero hlam => ?_⟩
  revert hzero
  refine Fin.lastCases (fun hzero => ?_) (fun i₀ hzero => ?_) i
  · have hsum0 : (∑ j : Fin (m' + 2), lam j * (x j : ℤ)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hzero j (Fin.le_last j), zero_mul]
    dsimp only
    rw [hsum0, add_zero]
    have hxlast : x (Fin.last (m' + 1)) = c * (t.val + 1) * d₁ := by simp [x]
    rw [hxlast]
    have heq_sq : (c : ℤ) * ((c * (t.val + 1) * d₁ : ℕ) : ℤ) =
        ((c ^ 2 * (t.val + 1) * d₁ : ℕ) : ℤ) := by
      push_cast
      ring
    rw [heq_sq, Int.toNat_natCast]
    exact ⟨ht_bound.left, ht_bound.right, by positivity, ht_col⟩
  · let lam₀ : Fin (m' + 1) → ℤ := fun j => lam j.castSucc
    obtain ⟨hy_pos, hy_ub, hy_gt, hy_col⟩ :=
      hz_mpc i₀ lam₀ (fun j hj => hzero j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hj))
        (fun j => hlam j.castSucc)
    set yZ : ℤ := (c : ℤ) * (z i₀ : ℤ) + ∑ j : Fin (m' + 1), lam₀ j * (z j : ℤ)
    have hy_cast : (yZ.toNat : ℤ) = yZ := Int.toNat_of_nonneg hy_gt.le
    let w : ℤ := lam (Fin.last (m' + 1)) * ((t.val + 1 : ℕ) : ℤ)
    have hw_le : w.natAbs ≤ max p c * deuberBound (m' + 1) p c (r'' + 1) := by
      dsimp only [w]
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul ((hlam _).trans (le_max_left p c)) t.isLt
    obtain ⟨hv_pos, hv_ub, hv_gt, hv_col⟩ := hkey yZ.toNat hy_pos hy_ub w hw_le
    have hval_eq : (c : ℤ) * (x i₀.castSucc : ℤ) + ∑ j : Fin (m' + 2), lam j * (x j : ℤ) =
        (c : ℤ) * ((yZ.toNat : ℤ) * (d₀ : ℤ) + w * (d₁ : ℤ)) := by
      rw [Fin.sum_univ_castSucc, hy_cast]
      simp only [x, Fin.snoc_castSucc, Fin.snoc_last, yZ, lam₀, w]
      push_cast
      sum_ring
    dsimp only
    rw [hval_eq]
    exact ⟨hv_pos, hv_ub, hv_gt, hv_col.trans hy_col⟩

private theorem deuber_mpc_step_miss {m' p c r'' d₁ : ℕ} (hc : 1 ≤ c) (hd₁_pos : 1 ≤ d₁)
    (col : Fin (deuberBound (m' + 1) p c (r'' + 2)) → Fin (r'' + 2))
    (col₀ : Fin (r'' + 2))
    (ht_bound : ∀ t : Fin (deuberBound (m' + 1) p c (r'' + 1)),
      1 ≤ c ^ 2 * (t.val + 1) * d₁ ∧
      c ^ 2 * (t.val + 1) * d₁ ≤ deuberBound (m' + 1) p c (r'' + 2))
    (hcase : ∀ t : Fin (deuberBound (m' + 1) p c (r'' + 1)),
      col ⟨c ^ 2 * (t.val + 1) * d₁ - 1,
        Nat.sub_one_lt_of_le (ht_bound t).left (ht_bound t).right⟩ ≠ col₀)
    (ih_r : ∀ col' : Fin (deuberBound (m' + 1) p c (r'' + 1)) → Fin (r'' + 1),
      ∃ (col₁ : Fin (r'' + 1)) (x' : Fin (m' + 2) → ℕ),
        (∀ i : Fin (m' + 2), 1 ≤ x' i) ∧
        ∀ (i : Fin (m' + 2)) (lam : Fin (m' + 2) → ℤ),
          (∀ j : Fin (m' + 2), j ≤ i → lam j = 0) →
          (∀ j : Fin (m' + 2), (lam j).natAbs ≤ p) →
          let val : ℤ := (c : ℤ) * (x' i : ℤ) + ∑ j : Fin (m' + 2), lam j * (x' j : ℤ)
          ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound (m' + 1) p c (r'' + 1)),
            0 < val ∧ col' ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₁) :
    ∃ (colStar : Fin (r'' + 2)) (x : Fin (m' + 2) → ℕ),
      (∀ i : Fin (m' + 2), 1 ≤ x i) ∧
      ∀ (i : Fin (m' + 2)) (lam : Fin (m' + 2) → ℤ),
        (∀ j : Fin (m' + 2), j ≤ i → lam j = 0) →
        (∀ j : Fin (m' + 2), (lam j).natAbs ≤ p) →
        let val : ℤ := (c : ℤ) * (x i : ℤ) + ∑ j : Fin (m' + 2), lam j * (x j : ℤ)
        ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound (m' + 1) p c (r'' + 2)),
          0 < val ∧ col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = colStar := by
  let shrink (u : Fin (r'' + 2)) (hu : u ≠ col₀) : Fin (r'' + 1) :=
    if hlt : u.val < col₀.val then ⟨u.val, by omega⟩ else ⟨u.val - 1, by omega⟩
  have hshrink_inj : ∀ u₁ u₂ (h₁ : u₁ ≠ col₀) (h₂ : u₂ ≠ col₀),
      shrink u₁ h₁ = shrink u₂ h₂ → u₁ = u₂ := fun u₁ u₂ h₁ h₂ heq => by
    have hv := congrArg Fin.val heq
    have hne1 : u₁.val ≠ col₀.val := fun h => h₁ (Fin.ext h)
    have hne2 : u₂.val ≠ col₀.val := fun h => h₂ (Fin.ext h)
    dsimp only [shrink] at hv
    by_cases hlt1 : u₁.val < col₀.val <;> by_cases hlt2 : u₂.val < col₀.val <;>
      simp only [hlt1, hlt2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)
  let col' : Fin (deuberBound (m' + 1) p c (r'' + 1)) → Fin (r'' + 1) := fun t =>
    shrink (col ⟨c ^ 2 * (t.val + 1) * d₁ - 1,
      Nat.sub_one_lt_of_le (ht_bound t).left (ht_bound t).right⟩) (hcase t)
  obtain ⟨col₁, x', hx'_pos, hx'_mpc⟩ := ih_r col'
  let x : Fin (m' + 2) → ℕ := fun i => c ^ 2 * d₁ * x' i
  obtain ⟨h0_pos, h0_ub, _, h0_col⟩ :=
    hx'_mpc (Fin.last (m' + 1)) (fun _ => 0) (fun _ _ => rfl) (fun _ => by simp)
  let t₀ : Fin (deuberBound (m' + 1) p c (r'' + 1)) :=
    ⟨((c : ℤ) * (x' (Fin.last (m' + 1)) : ℤ) +
        ∑ j : Fin (m' + 2), (0 : ℤ) * (x' j : ℤ)).toNat - 1,
      Nat.sub_one_lt_of_le h0_pos h0_ub⟩
  refine ⟨col ⟨c ^ 2 * (t₀.val + 1) * d₁ - 1,
      Nat.sub_one_lt_of_le (ht_bound t₀).left (ht_bound t₀).right⟩,
    x, fun i => Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hc) hd₁_pos) (hx'_pos i),
    fun i lam hzero hlam => ?_⟩
  obtain ⟨hv'_pos, hv'_ub, hv'_gt, hv'_col⟩ := hx'_mpc i lam hzero hlam
  set v' : ℤ := (c : ℤ) * (x' i : ℤ) + ∑ j : Fin (m' + 2), lam j * (x' j : ℤ)
  let t : Fin (deuberBound (m' + 1) p c (r'' + 1)) :=
    ⟨v'.toNat - 1, Nat.sub_one_lt_of_le hv'_pos hv'_ub⟩
  have ht_val : t.val + 1 = v'.toNat := by
    dsimp only [t]
    omega
  have hval_eq : (c : ℤ) * (x i : ℤ) + ∑ j : Fin (m' + 2), lam j * (x j : ℤ) =
      ((c ^ 2 * (t.val + 1) * d₁ : ℕ) : ℤ) := by
    have hv'_cast : (v'.toNat : ℤ) = v' := Int.toNat_of_nonneg hv'_gt.le
    have hrhs : ((c ^ 2 * (t.val + 1) * d₁ : ℕ) : ℤ) = (c : ℤ) ^ 2 * (d₁ : ℤ) * v' := by
      rw [ht_val]
      push_cast
      rw [hv'_cast]
      ring
    rw [hrhs]
    dsimp only [v', x]
    push_cast
    sum_ring
  dsimp only
  rw [hval_eq, Int.toNat_natCast]
  refine ⟨(ht_bound t).left, (ht_bound t).right, by positivity, ?_⟩
  exact hshrink_inj _ _ (hcase t) (hcase t₀) (hv'_col.trans h0_col.symm)

/-- Deuber's `(m, p, c)`-sets theorem ([Deuber1973]) with explicit primitive-recursive bound
`deuberBound m p c r`: every `r`-coloring of `{1, …, deuberBound m p c r}` admits a positive tuple
`x : Fin (m + 1) → ℕ` whose entire `(m, p, c)`-set lies in `{1, …, deuberBound m p c r}` and is
monochromatic. -/
theorem deuber_mpc_monochromatic (m : ℕ) {p c r : ℕ} (hp : 1 ≤ p) (hc : 1 ≤ c) (hr : 1 ≤ r)
    (col : Fin (deuberBound m p c r) → Fin r) :
    ∃ (col₀ : Fin r) (x : Fin (m + 1) → ℕ),
      (∀ i : Fin (m + 1), 1 ≤ x i) ∧
      ∀ (i : Fin (m + 1)) (lam : Fin (m + 1) → ℤ),
        (∀ j : Fin (m + 1), j ≤ i → lam j = 0) →
        (∀ j : Fin (m + 1), (lam j).natAbs ≤ p) →
        let val : ℤ := (c : ℤ) * (x i : ℤ) + ∑ j : Fin (m + 1), lam j * (x j : ℤ)
        ∃ (hpos : 1 ≤ val.toNat) (hub : val.toNat ≤ deuberBound m p c r),
          0 < val ∧ col ⟨val.toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := by
  revert col
  induction m generalizing r with
  | zero =>
    intro col
    have hdb : deuberBound 0 p c r = c := by simp [deuberBound, max_eq_right hc]
    refine ⟨col ⟨c - 1, by omega⟩, fun _ => 1, fun _ => le_rfl, fun i lam hzero _ => ?_⟩
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    have hsum0 : (∑ j : Fin 1, lam j * (1 : ℤ)) = 0 := by simp [hzero 0 (by rw [hi0])]
    dsimp only
    rw [Nat.cast_one, hsum0, mul_one, add_zero]
    exact ⟨by omega, by omega, by omega, rfl⟩
  | succ m' ih_m =>
    induction r with
    | zero => omega
    | succ r' ih_r =>
      cases r' with
      | zero => exact deuber_mpc_one_color m' hp hc
      | succ r'' =>
        intro col
        obtain ⟨ψ, d₀, d₁, hd₀_pos, hd₁_pos, ht_bound, hkey⟩ := deuber_ap_product_coloring hc col
        obtain ⟨col₀, z, hz_pos, hz_mpc⟩ := ih_m (by omega : 1 ≤ r'' + 2) ψ
        by_cases hcase : ∃ t : Fin (deuberBound (m' + 1) p c (r'' + 1)),
            col ⟨c ^ 2 * (t.val + 1) * d₁ - 1,
              Nat.sub_one_lt_of_le (ht_bound t).left (ht_bound t).right⟩ = col₀
        · rcases hcase with ⟨t, ht_col⟩
          obtain ⟨x, hx_pos, hx_mpc⟩ :=
            deuber_mpc_step_hit hc hd₀_pos hd₁_pos col hz_pos hz_mpc hkey (ht_bound t) ht_col
          exact ⟨col₀, x, hx_pos, hx_mpc⟩
        · push Not at hcase
          exact deuber_mpc_step_miss hc hd₁_pos col col₀ ht_bound hcase (ih_r (Nat.succ_pos r''))

/-- Brauer's strengthened common-difference arithmetic progression theorem ([Brauer1928]): every
`r`-coloring of `Fin (deuberBound 1 k 1 r + 1)` admits `1 ≤ a, 1 ≤ d` with `a + k * d < N` such
that `d, a, a + d, …, a + k * d` all share a single color. -/
theorem brauer_common_diff_ap {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    let N := deuberBound 1 k 1 r + 1
    ∀ c : Fin N → Fin r,
      ∃ (col : Fin r) (a d : ℕ) (hd : d < N) (hb : a + k * d < N),
        1 ≤ a ∧ 1 ≤ d ∧ c ⟨d, hd⟩ = col ∧
        ∀ (j : ℕ) (hj : j ≤ k),
          c ⟨a + j * d,
            lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d hj) a) hb⟩ = col := by
  intro N c
  let col : Fin (deuberBound 1 k 1 r) → Fin r := fun u => c ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩
  obtain ⟨col₀, x, hx_pos, hx_mpc⟩ := deuber_mpc_monochromatic 1 hk le_rfl hr col
  let a := x 0
  let d := x 1
  obtain ⟨_, hd_ub, _, hd_col⟩ := hx_mpc 1 (fun _ => 0) (fun _ _ => rfl) (fun _ => by simp)
  have hd_val : ((1 : ℕ) : ℤ) * (x 1 : ℤ) + ∑ j : Fin 2, (0 : ℤ) * (x j : ℤ) = (d : ℤ) := by
    simp [d]
  have hd_lt : d < N := Nat.lt_succ_of_le (by simpa [hd_val] using hd_ub)
  have hterm : ∀ j ≤ k,
      ∃ hub : a + j * d ≤ deuberBound 1 k 1 r,
        c ⟨a + j * d, Nat.lt_succ_of_le hub⟩ = col₀ := fun j hj => by
    let lam : Fin 2 → ℤ := fun t => if t = 1 then (j : ℤ) else 0
    have hzero : ∀ t : Fin 2, t ≤ 0 → lam t = 0 := fun t ht => by
      have ht0 : t = 0 := Fin.ext (Nat.le_zero.mp ht)
      subst ht0
      rfl
    have hlam : ∀ t : Fin 2, (lam t).natAbs ≤ k := fun t => by
      fin_cases t
      · simp [lam]
      · simpa [lam] using hj
    obtain ⟨hpos, hub, _, hcol⟩ := hx_mpc 0 lam hzero hlam
    have hval : ((1 : ℕ) : ℤ) * (x 0 : ℤ) + ∑ t : Fin 2, lam t * (x t : ℤ) =
        ((a + j * d : ℕ) : ℤ) := by
      simp [lam, a, d]
    have hpos' : 1 ≤ a + j * d := by simpa only [hval, Int.toNat_natCast] using hpos
    have hub' : a + j * d ≤ deuberBound 1 k 1 r := by simpa only [hval, Int.toNat_natCast] using hub
    refine ⟨hub', ?_⟩
    dsimp only [col] at hcol
    rw [← hcol]
    congr 1
    apply Fin.ext
    dsimp only
    rw [hval, Int.toNat_natCast]
    omega
  obtain ⟨hbk_le, _⟩ := hterm k le_rfl
  refine ⟨col₀, a, d, hd_lt, Nat.lt_succ_of_le hbk_le, hx_pos 0, hx_pos 1, ?_, fun j hj => ?_⟩
  · dsimp only [col] at hd_col
    rw [← hd_col]
    congr 1
    apply Fin.ext
    dsimp only
    rw [hd_val, Int.toNat_natCast]
    have := hx_pos 1
    dsimp only [d]
    omega
  · exact (hterm j hj).2

private theorem folkman_rado_sanders {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ col : Fin N → Fin r,
      ∃ (col₀ : Fin r) (x : Fin m → ℕ),
        (∀ i : Fin m, 1 ≤ x i) ∧
        StrictAnti x ∧
        (∑ i : Fin m, x i ≤ N) ∧
        ∀ S : Finset (Fin m), S.Nonempty →
          ∃ (hpos : 1 ≤ ∑ i ∈ S, x i) (hub : ∑ i ∈ S, x i ≤ N),
            col ⟨(∑ i ∈ S, x i) - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := by
  cases m with
  | zero => omega
  | succ m' =>
    refine ⟨deuberBound m' 1 1 r, deuberBound_pos m' le_rfl hr, fun col => ?_⟩
    obtain ⟨col₀, x, hx_pos, hx_mpc⟩ := deuber_mpc_monochromatic m' le_rfl le_rfl hr col
    have hx_anti : StrictAnti x := fun i j hij => by
      let lam : Fin (m' + 1) → ℤ := fun k => if k = j then -1 else 0
      obtain ⟨_, _, hval_pos, _⟩ := hx_mpc i lam
        (fun k hk => by simp [lam, ne_of_lt (lt_of_le_of_lt hk hij)])
        (fun k => by
          dsimp only [lam]
          split_ifs <;> decide)
      have hsum : (∑ k : Fin (m' + 1), lam k * (x k : ℤ)) = -(x j : ℤ) := by
        rw [Finset.sum_eq_single j]
        · simp [lam]
        · intro k _ hkj
          simp [lam, hkj]
        · intro h
          exact absurd (mem_univ j) h
      rw [hsum, Nat.cast_one, one_mul] at hval_pos
      omega
    have hS_col : ∀ S : Finset (Fin (m' + 1)), S.Nonempty →
        ∃ (hpos : 1 ≤ ∑ i ∈ S, x i) (hub : ∑ i ∈ S, x i ≤ deuberBound m' 1 1 r),
          col ⟨(∑ i ∈ S, x i) - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := fun S hS => by
      let i₀ := S.min' hS
      let lam : Fin (m' + 1) → ℤ := fun j => if i₀ < j ∧ j ∈ S then 1 else 0
      obtain ⟨hpos, hub, _, hcol⟩ := hx_mpc i₀ lam
        (fun j hj => by
          dsimp only [lam]
          rw [ite_eq_right fun h => not_lt.mpr hj h.left])
        (fun j => by
          dsimp only [lam]
          split_ifs <;> decide)
      have hval : ((1 : ℕ) : ℤ) * (x i₀ : ℤ) + ∑ j : Fin (m' + 1), lam j * (x j : ℤ) =
          ((∑ j ∈ S, x j : ℕ) : ℤ) := by
        rw [Nat.cast_one, one_mul, Nat.cast_sum,
          ← Finset.add_sum_erase S (fun j => (x j : ℤ)) (S.min'_mem hS)]
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ (S.erase i₀))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).left
          have hjS : j ∈ S := (Finset.mem_erase.mp hj).right
          have hlt : i₀ < j := lt_of_le_of_ne (S.min'_le j hjS) hne.symm
          simp [lam, hlt, hjS]
        · intro j _ hj_not
          have : ¬ (i₀ < j ∧ j ∈ S) := fun ⟨hlt, hjS⟩ =>
            hj_not (Finset.mem_erase.mpr ⟨ne_of_gt hlt, hjS⟩)
          simp [lam, this]
      refine ⟨by simpa only [hval, Int.toNat_natCast] using hpos,
        by simpa only [hval, Int.toNat_natCast] using hub, ?_⟩
      rw [← hcol]
      congr 1
      apply Fin.ext
      dsimp only
      rw [hval, Int.toNat_natCast]
    obtain ⟨_, huniv_ub, _⟩ := hS_col univ ⟨⟨0, Nat.succ_pos m'⟩, mem_univ _⟩
    exact ⟨col₀, x, hx_pos, hx_anti, huniv_ub, hS_col⟩

private theorem schur_of_frs {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ col : Fin N → Fin r,
      ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ N),
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨x + y - 1, Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩ := by
  obtain ⟨N, hN, hcol⟩ := folkman_rado_sanders (m := 2) (by decide) hr
  refine ⟨N, hN, fun col => ?_⟩
  obtain ⟨col₀, x, hx_pos, _, _, hS⟩ := hcol col
  obtain ⟨_, _, hc0⟩ := hS {0} (Finset.singleton_nonempty 0)
  obtain ⟨_, _, hc1⟩ := hS {1} (Finset.singleton_nonempty 1)
  obtain ⟨_, h01u, hc01⟩ := hS {0, 1} ⟨0, by simp⟩
  have hsum01 : (∑ i ∈ ({0, 1} : Finset (Fin 2)), x i) = x 0 + x 1 := by
    rw [Finset.sum_pair (by decide)]
  have h01_ub : x 0 + x 1 ≤ N := hsum01 ▸ h01u
  have hc0' : col ⟨x 0 - 1, Nat.sub_one_lt_of_le (hx_pos 0)
      (Nat.le_trans (Nat.le_add_right (x 0) (x 1)) h01_ub)⟩ = col₀ := by
    rw [← hc0]
    congr 1
  have hc1' : col ⟨x 1 - 1, Nat.sub_one_lt_of_le (hx_pos 1)
      (Nat.le_trans (Nat.le_add_left (x 1) (x 0)) h01_ub)⟩ = col₀ := by
    rw [← hc1]
    congr 1
  have hc01' : col ⟨x 0 + x 1 - 1, Nat.sub_one_lt_of_le
      (Nat.le_trans (hx_pos 0) (Nat.le_add_right (x 0) (x 1))) h01_ub⟩ = col₀ := by
    rw [← hc01]
    congr 1
  exact ⟨x 0, x 1, hx_pos 0, hx_pos 1, h01_ub, hc0'.trans hc1'.symm, hc0'.trans hc01'.symm⟩

private theorem schur_two_color_five (col : Fin 5 → Fin 2) :
    ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ 5),
      col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
        col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
      col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
        col ⟨x + y - 1, Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩ := by
  have hcase : ∀ (c0 c1 : Fin 2), c0 ≠ c1 → col 0 = c0 →
      ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ 5),
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨x + y - 1, Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩ := by
    intro c0 c1 hne hc0
    have hdich : ∀ z : Fin 2, z = c0 ∨ z = c1 := fun z => by
      fin_cases c0 <;> fin_cases c1 <;> fin_cases z <;> simp_all
    rcases hdich (col 1) with hc1 | hc1
    · exact ⟨1, 1, by decide, by decide, by decide, rfl, hc0.trans hc1.symm⟩
    · rcases hdich (col 3) with hc3 | hc3
      · rcases hdich (col 2) with hc2 | hc2
        · exact ⟨1, 3, by decide, by decide, by decide, hc0.trans hc2.symm, hc0.trans hc3.symm⟩
        · rcases hdich (col 4) with hc4 | hc4
          · exact ⟨1, 4, by decide, by decide, by decide, hc0.trans hc3.symm, hc0.trans hc4.symm⟩
          · exact ⟨2, 3, by decide, by decide, by decide, hc1.trans hc2.symm, hc1.trans hc4.symm⟩
      · exact ⟨2, 2, by decide, by decide, by decide, rfl, hc1.trans hc3.symm⟩
  have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by
    fin_cases a <;> simp
  rcases h01 (col 0) with h | h
  · exact hcase 0 1 (by decide) h
  · exact hcase 1 0 (by decide) h

private theorem schur_two_color_four :
    ∃ col : Fin 4 → Fin 2, ∀ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ 4),
      ¬ (col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨x + y - 1,
            Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩) := by
  refine ⟨![0, 1, 1, 0], fun x y hx hy hxy => ?_⟩
  have hcases : (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
      (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) ∨ (x = 2 ∧ y = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide +revert

/-- Folkman–Rado–Sanders finite-sums theorem (with strictly decreasing, hence distinct, positive
generators `StrictAnti x`) and Schur's theorem ([Schur1916]), together with the exact two-color
Schur threshold `S(2) = 5` versus the monochromatic-sum-free coloring on `{1, …, 4}`. -/
theorem folkman_rado_sanders_and_schur :
    (∀ {m r : ℕ}, 1 ≤ m → 1 ≤ r →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ col : Fin N → Fin r,
        ∃ (col₀ : Fin r) (x : Fin m → ℕ),
          (∀ i : Fin m, 1 ≤ x i) ∧
          StrictAnti x ∧
          (∑ i : Fin m, x i ≤ N) ∧
          ∀ S : Finset (Fin m), S.Nonempty →
            ∃ (hpos : 1 ≤ ∑ i ∈ S, x i) (hub : ∑ i ∈ S, x i ≤ N),
              col ⟨(∑ i ∈ S, x i) - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∃ N : ℕ, 1 ≤ N ∧ ∀ col : Fin N → Fin r,
      ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ N),
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨x + y - 1, Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩) ∧
    ((∀ col : Fin 5 → Fin 2, ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ 5),
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
        col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
          col ⟨x + y - 1, Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩) ∧
      ∃ col : Fin 4 → Fin 2, ∀ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x + y ≤ 4),
        ¬ (col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
            col ⟨y - 1, Nat.sub_one_lt_of_le hy (Nat.le_trans (Nat.le_add_left y x) hxy)⟩ ∧
          col ⟨x - 1, Nat.sub_one_lt_of_le hx (Nat.le_trans (Nat.le_add_right x y) hxy)⟩ =
            col ⟨x + y - 1,
              Nat.sub_one_lt_of_le (Nat.le_trans hx (Nat.le_add_right x y)) hxy⟩)) :=
  ⟨@folkman_rado_sanders, @schur_of_frs, schur_two_color_five, schur_two_color_four⟩

/-! ### 3. Rado's complete partition-regularity `iff` columns-condition theorem -/

/-- Finite positive-integer partition regularity of a homogeneous linear system `A x = 0`
(`A : Matrix (Fin s) (Fin t) ℤ`, [Rado1933]): for every `r ≥ 1` there exists `N ≥ 1` such that
every `r`-coloring of `{1, …, N}` contains a monochromatic solution `x ∈ {1, …, N}^t` of
`A x = 0`. -/
@[expose] def IsNatPosPartitionRegular {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℤ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, 1 ≤ N ∧ ∀ col : Fin N → Fin r,
    ∃ (x : Fin t → ℕ) (hx : ∀ j : Fin t, 1 ≤ x j ∧ x j ≤ N),
      A.mulVec (fun j => (x j : ℤ)) = 0 ∧
      ∀ j₁ j₂ : Fin t,
        col ⟨x j₁ - 1, Nat.sub_one_lt_of_le (hx j₁).left (hx j₁).right⟩ =
          col ⟨x j₂ - 1, Nat.sub_one_lt_of_le (hx j₂).left (hx j₂).right⟩

/-- Rado's columns condition ([Rado1933]): `Fin t` admits an ordered partition into nonempty blocks
`P_0, …, P_{q-1}` with `∑_{j ∈ P_0} A_j = 0` and, for every `u ≥ 1`, `∑_{j ∈ P_u} A_j` lying in
the `ℚ`-linear span of `{A_j | j ∈ ⋃_{v < u} P_v}`. -/
@[expose] def SatisfiesRadoColumns {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℤ) : Prop :=
  ∃ (q : ℕ) (P : Fin q → Finset (Fin t)),
    (∀ u : Fin q, (P u).Nonempty) ∧
    Pairwise (fun u v => Disjoint (P u) (P v)) ∧
    univ.biUnion P = univ ∧
    (∀ (u : Fin q), u.val = 0 → ∀ i : Fin s, ∑ j ∈ P u, A i j = 0) ∧
    (∀ (u : Fin q), 1 ≤ u.val →
      (fun i : Fin s => ∑ j ∈ P u, (A i j : ℚ)) ∈
        Submodule.span ℚ
          { w : Fin s → ℚ |
            ∃ j ∈ (univ.filter (fun v : Fin q => v < u)).biUnion P,
              w = fun i : Fin s => (A i j : ℚ) })

/-- Computable last nonzero base-`p` digit `(n / p^{v_p(n)}) mod p` of a positive integer `n`. -/
@[expose] def lastNonzeroBaseDigit (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if h : 2 ≤ p ∧ p ∣ (n + 1) then
      lastNonzeroBaseDigit p ((n + 1) / p)
    else
      (n + 1) % p
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) h.left

private theorem prime_strip {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ e m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧ n = p ^ e * m ∧ lastNonzeroBaseDigit p n = m % p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ n' =>
      by_cases hdvd : p ∣ n' + 1
      · have hlt : (n' + 1) / p < n' + 1 := Nat.div_lt_self (Nat.succ_pos n') hp.two_le
        have hpos : 1 ≤ (n' + 1) / p := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n') hdvd) hp.pos
        obtain ⟨e, m, hm_pos, hm_ndvd, hdiv_eq, hdig⟩ := ih _ hlt hpos
        refine ⟨e + 1, m, hm_pos, hm_ndvd, ?_, ?_⟩
        · have hmul := Nat.mul_div_cancel' hdvd
          rw [hdiv_eq] at hmul
          calc n' + 1 = p * (p ^ e * m) := hmul.symm
            _ = p ^ (e + 1) * m := by
                rw [pow_succ']
                ring
        · rw [lastNonzeroBaseDigit, dite_eq_left ⟨hp.two_le, hdvd⟩]
          exact hdig
      · refine ⟨0, n' + 1, Nat.succ_pos n', hdvd, by simp, ?_⟩
        rw [lastNonzeroBaseDigit, dite_eq_right fun h => hdvd h.right]

private theorem lastNonzeroBaseDigit_bounds {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    1 ≤ lastNonzeroBaseDigit p n ∧ lastNonzeroBaseDigit p n < p := by
  obtain ⟨_, m, _, hm_ndvd, _, hdig⟩ := prime_strip hp n hn
  rw [hdig]
  have hlt : m % p < p := Nat.mod_lt m hp.pos
  have hne : m % p ≠ 0 := fun h => hm_ndvd (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem rat_clear_den_cast {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    ((((D / q.den : ℕ) : ℤ) * q.num : ℤ) : ℚ) = (D : ℚ) * q := by
  push_cast
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hnum_eq : q * (q.den : ℚ) = (q.num : ℚ) := by
    conv_lhs =>
      arg 1
      rw [← Rat.num_div_den q]
    exact div_mul_cancel₀ _ hden_ne
  calc ((D / q.den : ℕ) : ℚ) * (q.num : ℚ)
      = ((D / q.den : ℕ) : ℚ) * (q * (q.den : ℚ)) := by rw [hnum_eq]
    _ = (((D / q.den : ℕ) : ℚ) * (q.den : ℚ)) * q := by ring
    _ = (D : ℚ) * q := by rw [hmul]

private theorem exists_int_orth_of_not_mem_span {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℤ)
    (S : Finset (Fin t)) (v : Fin s → ℚ)
    (hv : v ∉ Submodule.span ℚ
      { w : Fin s → ℚ | ∃ j ∈ S, w = fun i : Fin s => (A i j : ℚ) }) :
    ∃ α : Fin s → ℤ,
      (∀ j ∈ S, ∑ i : Fin s, α i * A i j = 0) ∧
      (∑ i : Fin s, (α i : ℚ) * v i) ≠ 0 := by
  classical
  set W : Submodule ℚ (Fin s → ℚ) :=
    Submodule.span ℚ { w : Fin s → ℚ | ∃ j ∈ S, w = fun i : Fin s => (A i j : ℚ) }
  have hq_ne : W.mkQ v ≠ 0 := fun h0 => hv ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let b := Module.Basis.ofVectorSpace ℚ ((Fin s → ℚ) ⧸ W)
  have hex_coord : ∃ idx, (b.coord idx) (W.mkQ v) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hrepr0 : b.repr (W.mkQ v) = 0 := by
      ext idx
      exact hall idx
    exact hq_ne (b.repr.injective (hrepr0.trans (map_zero b.repr).symm))
  rcases hex_coord with ⟨idx, hidx⟩
  let f : (Fin s → ℚ) →ₗ[ℚ] ℚ := (b.coord idx).comp W.mkQ
  let φ : Fin s → ℚ := fun i => f (Pi.single i 1)
  have hf_eq : ∀ w : Fin s → ℚ, (∑ i : Fin s, φ i * w i) = f w := fun w => by
    have hdecomp : w = ∑ i : Fin s, w i • Pi.single i (1 : ℚ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let D : ℕ := ∏ i : Fin s, (φ i).den
  have hD_pos : 1 ≤ D := Finset.one_le_prod fun i _ => (φ i).den_pos
  let α : Fin s → ℤ := fun i => ((D / (φ i).den : ℕ) : ℤ) * (φ i).num
  have hα_dot : ∀ w : Fin s → ℚ, (∑ i : Fin s, (α i : ℚ) * w i) = (D : ℚ) * f w := fun w => by
    calc (∑ i : Fin s, (α i : ℚ) * w i)
        = ∑ i : Fin s, (D : ℚ) * (φ i * w i) := Finset.sum_congr rfl fun i _ => by
            rw [rat_clear_den_cast (Finset.dvd_prod_of_mem (fun k => (φ k).den) (mem_univ i)),
              mul_assoc]
      _ = (D : ℚ) * ∑ i : Fin s, φ i * w i := (Finset.mul_sum _ _ _).symm
      _ = (D : ℚ) * f w := by rw [hf_eq]
  refine ⟨α, fun j hj => ?_, ?_⟩
  · apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hα_dot]
    have hmem : (fun i : Fin s => (A i j : ℚ)) ∈ W := Submodule.subset_span ⟨j, hj, rfl⟩
    have hf0 : f (fun i : Fin s => (A i j : ℚ)) = 0 := by
      dsimp only [f]
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hmem,
        map_zero]
    rw [hf0, mul_zero]
  · rw [hα_dot]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hidx

private abbrev OrdPart (t : ℕ) : Type :=
  Σ q : Fin (t + 1),
    { P : Fin q.val → Finset (Fin t) //
      (∀ u : Fin q.val, (P u).Nonempty) ∧
      Pairwise (fun u v => Disjoint (P u) (P v)) ∧
      univ.biUnion P = univ }

private theorem rado_ordPart_witness {s t : ℕ} {A : Matrix (Fin s) (Fin t) ℤ}
    (hnot : ¬ SatisfiesRadoColumns A) (π : OrdPart t) :
    ∃ (u : Fin π.fst.val) (α : Fin s → ℤ),
      (∀ v : Fin π.fst.val, v < u → ∀ j ∈ π.snd.val v, ∑ i : Fin s, α i * A i j = 0) ∧
      (∑ j ∈ π.snd.val u, ∑ i : Fin s, α i * A i j) ≠ 0 := by
  rcases π with ⟨q, ⟨P, hPne, hPdisj, hPcov⟩⟩
  have hfail : ¬ ((∀ (u : Fin q.val), u.val = 0 → ∀ i : Fin s, ∑ j ∈ P u, A i j = 0) ∧
      (∀ (u : Fin q.val), 1 ≤ u.val →
        (fun i : Fin s => ∑ j ∈ P u, (A i j : ℚ)) ∈
          Submodule.span ℚ
            { w : Fin s → ℚ |
              ∃ j ∈ (univ.filter (fun v : Fin q.val => v < u)).biUnion P,
                w = fun i : Fin s => (A i j : ℚ) })) := fun hok =>
    hnot ⟨q.val, P, hPne, hPdisj, hPcov, hok.left, hok.right⟩
  by_cases h0 : ∀ (u : Fin q.val), u.val = 0 → ∀ i : Fin s, ∑ j ∈ P u, A i j = 0
  · have h1 : ¬ ∀ (u : Fin q.val), 1 ≤ u.val →
        (fun i : Fin s => ∑ j ∈ P u, (A i j : ℚ)) ∈
          Submodule.span ℚ
            { w : Fin s → ℚ |
              ∃ j ∈ (univ.filter (fun v : Fin q.val => v < u)).biUnion P,
                w = fun i : Fin s => (A i j : ℚ) } := fun h => hfail ⟨h0, h⟩
    push Not at h1
    rcases h1 with ⟨u, _, hu_not⟩
    obtain ⟨α, hα_orth, hα_ne⟩ := exists_int_orth_of_not_mem_span A
      ((univ.filter (fun v : Fin q.val => v < u)).biUnion P)
      (fun i => ∑ j ∈ P u, (A i j : ℚ)) hu_not
    refine ⟨u, α, fun v hv j hj =>
      hα_orth j (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨mem_univ v, hv⟩, hj⟩), ?_⟩
    intro hzero
    apply hα_ne
    have hcast : ((∑ j ∈ P u, ∑ i : Fin s, α i * A i j : ℤ) : ℚ) = 0 := by
      rw [hzero, Int.cast_zero]
    rw [← hcast]
    push_cast
    sum_ring
  · push Not at h0
    rcases h0 with ⟨u, hu0, i₀, hi₀⟩
    refine ⟨u, Pi.single (M := fun _ => ℤ) i₀ (1 : ℤ), fun v hv _ _ => by
      exfalso
      have : v.val < u.val := hv
      omega, ?_⟩
    have hpt : ∀ j ∈ P u,
        (∑ i : Fin s, Pi.single (M := fun _ => ℤ) i₀ (1 : ℤ) i * A i j) = A i₀ j := fun j _ => by
      rw [Finset.sum_eq_single i₀]
      · rw [Pi.single_eq_same, one_mul]
      · intro i _ hne
        rw [Pi.single_eq_of_ne hne, zero_mul]
      · intro h
        exact absurd (mem_univ i₀) h
    rw [Finset.sum_congr rfl hpt]
    exact hi₀

private theorem rado_ordPart_of_exponents {t : ℕ} (e : Fin t → ℕ) :
    ∃ (π : OrdPart t) (val : Fin π.fst.val → ℕ),
      StrictMono val ∧ ∀ u : Fin π.fst.val, ∀ j : Fin t, j ∈ π.snd.val u ↔ e j = val u := by
  classical
  let E : Finset ℕ := univ.image e
  let L : List ℕ := E.sort (· ≤ ·)
  have hL_len_le : L.length ≤ t := by
    rw [Finset.length_sort]
    exact (Finset.card_image_le).trans (by simp)
  have hL_nodup : L.Nodup := Finset.sort_nodup E (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have hs := Finset.pairwise_sort E (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hs i j hi hj hij) fun heq => by
        have hfin := (List.nodup_iff_injective_getElem.mp hL_nodup)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
        have hv : i = j := congrArg Fin.val hfin
        omega
  let q : Fin (t + 1) := ⟨L.length, Nat.lt_succ_of_le hL_len_le⟩
  let P : Fin q.val → Finset (Fin t) :=
    fun u => univ.filter fun j : Fin t => e j = L[u.val]'u.isLt
  have hPne : ∀ u : Fin q.val, (P u).Nonempty := fun u => by
    have hmemE : L[u.val]'u.isLt ∈ E :=
      (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem u.isLt)
    rcases Finset.mem_image.mp hmemE with ⟨j, _, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  have hPdisj : Pairwise fun u v => Disjoint (P u) (P v) := fun u v hne => by
    dsimp only
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have heq : L[u.val]'u.isLt = L[v.val]'v.isLt :=
      (Finset.mem_filter.mp hj1).right.symm.trans (Finset.mem_filter.mp hj2).right
    have hu_eq : (⟨u.val, u.isLt⟩ : Fin L.length) = ⟨v.val, v.isLt⟩ :=
      (List.nodup_iff_injective_getElem.mp hL_nodup) heq
    exact hne (Fin.ext (congrArg Fin.val hu_eq))
  have hPcov : univ.biUnion P = univ := by
    ext j
    simp only [Finset.mem_biUnion, mem_univ, true_and, iff_true]
    have hmemL : e j ∈ L :=
      (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_image_of_mem e (mem_univ j))
    rcases List.getElem_of_mem hmemL with ⟨idx, hidx, heq⟩
    exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨mem_univ j, heq.symm⟩⟩
  refine ⟨⟨q, ⟨P, hPne, hPdisj, hPcov⟩⟩, fun u => L[u.val]'u.isLt,
    fun u v huv => List.pairwise_iff_getElem.mp hL_sorted u.val v.val u.isLt v.isLt huv,
    fun u j => by simp [P]⟩

private theorem rado_prime_pow_dvd_block {s t p : ℕ}
    {A : Matrix (Fin s) (Fin t) ℤ} {x e m : Fin t → ℕ}
    (hx_eq : ∀ j, x j = p ^ e j * m j)
    (hAx : A.mulVec (fun j => (x j : ℤ)) = 0)
    (π : OrdPart t) (val : Fin π.fst.val → ℕ) (hval_mono : StrictMono val)
    (hP_iff : ∀ u : Fin π.fst.val, ∀ j : Fin t, j ∈ π.snd.val u ↔ e j = val u)
    (u₀ : Fin π.fst.val) (α : Fin s → ℤ)
    (hα_kill : ∀ v : Fin π.fst.val, v < u₀ → ∀ j ∈ π.snd.val v, ∑ i : Fin s, α i * A i j = 0) :
    ((p : ℤ) ^ (val u₀ + 1)) ∣
      ∑ j ∈ π.snd.val u₀, (∑ i : Fin s, α i * A i j) * (x j : ℤ) := by
  let P := π.snd.val
  let coeff (j : Fin t) : ℤ := ∑ i : Fin s, α i * A i j
  have hpart_sum : (∑ u : Fin π.fst.val, ∑ j ∈ P u, coeff j * (x j : ℤ)) = 0 := by
    rw [← Finset.sum_biUnion (fun u _ v _ hne => π.snd.property.2.1 hne), π.snd.property.2.2]
    have h0 : (∑ i : Fin s, α i * (A.mulVec fun j => (x j : ℤ)) i) = 0 := by
      rw [hAx]
      simp
    rw [← h0]
    sum_ring [Matrix.mulVec, dotProduct, coeff]
  have hdvd_hi : ((p : ℤ) ^ (val u₀ + 1)) ∣
      ∑ u ∈ univ.filter (fun u : Fin π.fst.val => u₀ < u), ∑ j ∈ P u, coeff j * (x j : ℤ) :=
    Finset.dvd_sum fun u hu => Finset.dvd_sum fun j hj => by
      have he_lt : val u₀ < e j := (hP_iff u j).1 hj ▸ hval_mono (Finset.mem_filter.mp hu).right
      have hpow : p ^ (val u₀ + 1) ∣ x j :=
        hx_eq j ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow p he_lt) (m j)
      exact dvd_mul_of_dvd_right (by exact_mod_cast hpow) (coeff j)
  have hsum_split : (∑ j ∈ P u₀, coeff j * (x j : ℤ)) +
      ∑ u ∈ univ.filter (fun u : Fin π.fst.val => u₀ < u), ∑ j ∈ P u, coeff j * (x j : ℤ) = 0 := by
    rw [← hpart_sum, ← Finset.add_sum_erase univ
      (fun u : Fin π.fst.val => ∑ j ∈ P u, coeff j * (x j : ℤ)) (mem_univ u₀)]
    congr 1
    rw [← Finset.sum_subset (show univ.filter (fun u : Fin π.fst.val => u₀ < u) ⊆ univ.erase u₀ from
      fun u hu => Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hu).right, mem_univ u⟩)]
    intro u hu hnot_gt
    have hlt : u < u₀ := lt_of_le_of_ne
      (not_lt.mp fun h => hnot_gt (Finset.mem_filter.mpr ⟨mem_univ u, h⟩))
      (Finset.mem_erase.mp hu).left
    exact Finset.sum_eq_zero fun j hj => by
      dsimp only [coeff]
      rw [hα_kill u hlt j hj, zero_mul]
  rw [show (∑ j ∈ P u₀, coeff j * (x j : ℤ)) =
    -(∑ u ∈ univ.filter (fun u : Fin π.fst.val => u₀ < u), ∑ j ∈ P u, coeff j * (x j : ℤ)) by
      omega]
  exact dvd_neg.mpr hdvd_hi

private theorem rado_prime_divides_block_sum {s t p d : ℕ} (hp : p.Prime)
    {A : Matrix (Fin s) (Fin t) ℤ} {x e m : Fin t → ℕ}
    (hx_eq : ∀ j, x j = p ^ e j * m j) (hm_mod : ∀ j, m j % p = d)
    (hAx : A.mulVec (fun j => (x j : ℤ)) = 0)
    (π : OrdPart t) (val : Fin π.fst.val → ℕ) (hval_mono : StrictMono val)
    (hP_iff : ∀ u : Fin π.fst.val, ∀ j : Fin t, j ∈ π.snd.val u ↔ e j = val u)
    (u₀ : Fin π.fst.val) (α : Fin s → ℤ)
    (hα_kill : ∀ v : Fin π.fst.val, v < u₀ → ∀ j ∈ π.snd.val v, ∑ i : Fin s, α i * A i j = 0) :
    p ∣ d * (∑ j ∈ π.snd.val u₀, ∑ i : Fin s, α i * A i j).natAbs := by
  let P := π.snd.val
  let coeff (j : Fin t) : ℤ := ∑ i : Fin s, α i * A i j
  have hdvd_u0 : ((p : ℤ) ^ (val u₀ + 1)) ∣ ∑ j ∈ P u₀, coeff j * (x j : ℤ) :=
    rado_prime_pow_dvd_block hx_eq hAx π val hval_mono hP_iff u₀ α hα_kill
  have hfactor : (∑ j ∈ P u₀, coeff j * (x j : ℤ)) =
      (p : ℤ) ^ val u₀ * ∑ j ∈ P u₀, coeff j * (m j : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [hx_eq j, (hP_iff u₀ j).1 hj]
      push_cast
      ring
  rw [hfactor, pow_succ] at hdvd_u0
  have hp_dvd_m : (p : ℤ) ∣ ∑ j ∈ P u₀, coeff j * (m j : ℤ) :=
    (mul_dvd_mul_iff_left (pow_ne_zero (val u₀) (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hdvd_u0
  have hp_dvd_diff : (p : ℤ) ∣
      (∑ j ∈ P u₀, coeff j * (m j : ℤ)) - (d : ℤ) * ∑ j ∈ P u₀, coeff j := by
    rw [show (∑ j ∈ P u₀, coeff j * (m j : ℤ)) - (d : ℤ) * ∑ j ∈ P u₀, coeff j =
        ∑ j ∈ P u₀, coeff j * ((m j : ℤ) - (d : ℤ)) by sum_ring]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right
      ⟨((m j / p : ℕ) : ℤ), by
        have hdiv := Nat.div_add_mod (m j) p
        rw [hm_mod j] at hdiv
        omega⟩ (coeff j)
  have hp_dvd_dS : (p : ℤ) ∣ (d : ℤ) * ∑ j ∈ P u₀, coeff j := by
    simpa only [sub_sub_cancel] using dvd_sub hp_dvd_m hp_dvd_diff
  refine Int.ofNat_dvd.mp ?_
  rw [Nat.cast_mul]
  rcases Int.natAbs_eq (∑ j ∈ P u₀, coeff j) with hS | hS
  · exact hS ▸ hp_dvd_dS
  · have : (d : ℤ) * ((∑ j ∈ P u₀, coeff j).natAbs : ℤ) = -((d : ℤ) * ∑ j ∈ P u₀, coeff j) := by
      conv_rhs => rw [hS]
      ring
    rw [this]
    exact dvd_neg.mpr hp_dvd_dS

/-- Rado's prime-adic obstruction lemma ([Rado1933]): if `A` (`1 ≤ t`) fails
`SatisfiesRadoColumns A`, there exists a single prime `p` whose `(p - 1)`-coloring
`lastNonzeroBaseDigit p` admits zero monochromatic positive-integer solutions to `A x = 0`. -/
theorem exists_prime_radoColoring_no_mono_solution {s t : ℕ} (ht : 1 ≤ t)
    {A : Matrix (Fin s) (Fin t) ℤ} (hnot : ¬ SatisfiesRadoColumns A) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : Fin t → ℕ, (∀ j : Fin t, 1 ≤ x j) →
      A.mulVec (fun j => (x j : ℤ)) = 0 →
      ∃ j₁ j₂ : Fin t, lastNonzeroBaseDigit p (x j₁) ≠ lastNonzeroBaseDigit p (x j₂) := by
  classical
  choose uWit αWit hα_kill hα_ne using rado_ordPart_witness hnot
  let Sval (π : OrdPart t) : ℤ := ∑ j ∈ π.snd.val (uWit π), ∑ i : Fin s, αWit π i * A i j
  let M : ℕ := univ.sup fun π : OrdPart t => (Sval π).natAbs
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (M + 1)
  refine ⟨p, hp, fun x hx_pos hAx => ?_⟩
  by_contra hall_eq
  push Not at hall_eq
  let j₀ : Fin t := ⟨0, ht⟩
  let d : ℕ := lastNonzeroBaseDigit p (x j₀)
  have hd_bounds := lastNonzeroBaseDigit_bounds hp (hx_pos j₀)
  choose e m _ _ hx_eq hdig using fun j => prime_strip hp (x j) (hx_pos j)
  obtain ⟨π, val, hval_mono, hP_iff⟩ := rado_ordPart_of_exponents e
  have hp_dvd_nat := rado_prime_divides_block_sum hp hx_eq
    (fun j => (hdig j).symm.trans (hall_eq j j₀)) hAx π val hval_mono hP_iff
    (uWit π) (αWit π) (hα_kill π)
  rcases hp.dvd_mul.mp hp_dvd_nat with hd_dvd | hS_dvd
  · have := Nat.le_of_dvd hd_bounds.left hd_dvd
    omega
  · have hS_pos : 0 < (Sval π).natAbs := Int.natAbs_pos.mpr (hα_ne π)
    have hle_S : p ≤ (Sval π).natAbs := Nat.le_of_dvd hS_pos hS_dvd
    have hS_le_M : (Sval π).natAbs ≤ M :=
      Finset.le_sup (f := fun π' : OrdPart t => (Sval π').natAbs) (mem_univ π)
    omega

private theorem rado_columns_of_partitionRegular {s t : ℕ} (ht : 1 ≤ t)
    {A : Matrix (Fin s) (Fin t) ℤ} (hPR : IsNatPosPartitionRegular A) :
    SatisfiesRadoColumns A := by
  by_contra hnot
  obtain ⟨p, hp, hkill⟩ := exists_prime_radoColoring_no_mono_solution ht hnot
  have hr : 1 ≤ p - 1 := by
    have := hp.two_le
    omega
  obtain ⟨N, _, hN⟩ := hPR (p - 1) hr
  let col : Fin N → Fin (p - 1) := fun k =>
    ⟨lastNonzeroBaseDigit p (k.val + 1) - 1, by
      have hb := lastNonzeroBaseDigit_bounds hp (by omega : 1 ≤ k.val + 1)
      omega⟩
  obtain ⟨x, hx, hAx, hmono⟩ := hN col
  obtain ⟨j₁, j₂, hne⟩ := hkill x (fun j => (hx j).left) hAx
  have heq := congrArg Fin.val (hmono j₁ j₂)
  dsimp only [col] at heq
  rw [Nat.sub_add_cancel (hx j₁).left, Nat.sub_add_cancel (hx j₂).left] at heq
  have hb1 := lastNonzeroBaseDigit_bounds hp (hx j₁).left
  have hb2 := lastNonzeroBaseDigit_bounds hp (hx j₂).left
  omega

private theorem rado_span_coeffs_of_columns {s t m : ℕ} {A : Matrix (Fin s) (Fin t) ℤ}
    {P : Fin (m + 1) → Finset (Fin t)} {blk : Fin t → Fin (m + 1)}
    (hblk_eq : ∀ {k : Fin t} {u : Fin (m + 1)}, k ∈ P u → blk k = u)
    (hPspan : ∀ u : Fin (m + 1), 1 ≤ u.val →
      (fun i : Fin s => ∑ j ∈ P u, (A i j : ℚ)) ∈
        Submodule.span ℚ
          { w : Fin s → ℚ |
            ∃ j ∈ (univ.filter (fun v : Fin (m + 1) => v < u)).biUnion P,
              w = fun i : Fin s => (A i j : ℚ) })
    (u : Fin (m + 1)) :
    ∃ ρ : Fin t → ℚ,
      (∀ k : Fin t, u ≤ blk k → ρ k = 0) ∧
      (1 ≤ u.val → ∀ i : Fin s,
        (∑ j ∈ P u, (A i j : ℚ)) + ∑ k : Fin t, ρ k * (A i k : ℚ) = 0) := by
  classical
  by_cases hu : 1 ≤ u.val
  · set S : Finset (Fin t) := (univ.filter (fun v : Fin (m + 1) => v < u)).biUnion P
    have hmem_neg : -(fun i : Fin s => ∑ j ∈ P u, (A i j : ℚ)) ∈
        Submodule.span ℚ { w : Fin s → ℚ | ∃ j ∈ S, w = fun i : Fin s => (A i j : ℚ) } :=
      Submodule.neg_mem _ (hPspan u hu)
    have hset_eq : { w : Fin s → ℚ | ∃ j ∈ S, w = fun i : Fin s => (A i j : ℚ) } =
        Set.range (fun j : S => fun i : Fin s => (A i j.val : ℚ)) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
      exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩
    rw [hset_eq, Submodule.mem_span_range_iff_exists_fun] at hmem_neg
    rcases hmem_neg with ⟨g, hg⟩
    let ρ : Fin t → ℚ := fun k => if hk : k ∈ S then g ⟨k, hk⟩ else 0
    refine ⟨ρ, fun k hle => ?_, fun _ i => ?_⟩
    · have hk_not : k ∉ S := fun hkS => by
        rcases Finset.mem_biUnion.mp hkS with ⟨v, hv, hkv⟩
        rw [hblk_eq hkv] at hle
        exact not_lt.mpr hle (Finset.mem_filter.mp hv).right
      simp [ρ, hk_not]
    · have hgi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hgi
      have hsum_eq : (∑ k : Fin t, ρ k * (A i k : ℚ)) = ∑ k : S, g k * (A i k.val : ℚ) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [← Finset.sum_coe_sort S]
          exact Finset.sum_congr rfl fun k _ => by simp [ρ, k.property]
        · intro k _ hk_not
          simp [ρ, hk_not]
      rw [hsum_eq, hgi, add_neg_cancel]
  · exact ⟨fun _ => 0, fun _ _ => rfl, fun h => absurd h hu⟩

private theorem rado_mulVec_zero_of_mpc {s t m c : ℕ} {A : Matrix (Fin s) (Fin t) ℤ}
    {P : Fin (m + 1) → Finset (Fin t)} (hPdisj : Pairwise fun u v => Disjoint (P u) (P v))
    (hPcov : univ.biUnion P = univ)
    (hP0 : ∀ u : Fin (m + 1), u.val = 0 → ∀ i : Fin s, ∑ j ∈ P u, A i j = 0)
    {blk : Fin t → Fin (m + 1)} (hblk_eq : ∀ {k : Fin t} {u : Fin (m + 1)}, k ∈ P u → blk k = u)
    {ρ : Fin (m + 1) → Fin t → ℚ}
    (hρ_zero : ∀ u k, u ≤ blk k → ρ u k = 0)
    (hρ_eq : ∀ u, 1 ≤ u.val → ∀ i : Fin s,
      (∑ j ∈ P u, (A i j : ℚ)) + ∑ k : Fin t, ρ u k * (A i k : ℚ) = 0)
    {b : Fin t → Fin (m + 1) → ℤ} (hb_cast : ∀ k u, (b k u : ℚ) = (c : ℚ) * ρ u k)
    {y : Fin (m + 1) → ℕ} {x : Fin t → ℕ}
    (hx_cast : ∀ k : Fin t,
      (x k : ℤ) = (c : ℤ) * (y (blk k) : ℤ) + ∑ u : Fin (m + 1), b k u * (y u : ℤ)) :
    A.mulVec (fun j => (x j : ℤ)) = 0 := by
  ext i
  apply Int.cast_injective (α := ℚ)
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Int.cast_zero, Int.cast_sum, Int.cast_mul]
  have hstep1 : (∑ k : Fin t, (A i k : ℚ) * ((x k : ℤ) : ℚ)) =
      (∑ u : Fin (m + 1), (c : ℚ) * (y u : ℚ) * ∑ j ∈ P u, (A i j : ℚ)) +
      (∑ u : Fin (m + 1), (c : ℚ) * (y u : ℚ) * ∑ k : Fin t, ρ u k * (A i k : ℚ)) := by
    have hexp : ∀ k : Fin t, (A i k : ℚ) * ((x k : ℤ) : ℚ) =
        (A i k : ℚ) * ((c : ℚ) * (y (blk k) : ℚ)) +
        ∑ u : Fin (m + 1), (c : ℚ) * (y u : ℚ) * (ρ u k * (A i k : ℚ)) := fun k => by
      rw [hx_cast k]
      push_cast
      sum_ring [hb_cast k]
    rw [Finset.sum_congr rfl fun k _ => hexp k, Finset.sum_add_distrib]
    congr 1
    · rw [← hPcov, Finset.sum_biUnion fun u _ v _ hne => hPdisj hne]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by
        rw [hblk_eq hj]
        ring
    · sum_ring
  rw [hstep1, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← mul_add]
  by_cases hu0 : u.val = 0
  · have h1 : (∑ j ∈ P u, (A i j : ℚ)) = 0 := by exact_mod_cast hP0 u hu0 i
    have h2 : (∑ k : Fin t, ρ u k * (A i k : ℚ)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hle : u ≤ blk k := Fin.le_def.mpr (by omega)
        rw [hρ_zero u k hle, zero_mul]
    rw [h1, h2, add_zero, mul_zero]
  · rw [hρ_eq u (by omega) i, mul_zero]

private theorem rado_partitionRegular_of_columns {s t : ℕ} (ht : 1 ≤ t)
    {A : Matrix (Fin s) (Fin t) ℤ} (hcol : SatisfiesRadoColumns A) :
    IsNatPosPartitionRegular A := by
  classical
  rcases hcol with ⟨q, P, _, hPdisj, hPcov, hP0, hPspan⟩
  have hq_pos : 1 ≤ q := by
    have hmem : (⟨0, ht⟩ : Fin t) ∈ univ.biUnion P := by
      rw [hPcov]
      exact mem_univ _
    rcases Finset.mem_biUnion.mp hmem with ⟨u, _, _⟩
    exact Nat.pos_of_ne_zero fun h => by
      subst h
      exact Fin.elim0 u
  cases q with
  | zero => omega
  | succ m =>
    have hblk_ex : ∀ k : Fin t, ∃ u : Fin (m + 1), k ∈ P u := fun k => by
      have hmem : k ∈ univ.biUnion P := by
        rw [hPcov]
        exact mem_univ k
      rcases Finset.mem_biUnion.mp hmem with ⟨u, _, hu⟩
      exact ⟨u, hu⟩
    choose blk hblk_mem using hblk_ex
    have hblk_eq : ∀ {k : Fin t} {u : Fin (m + 1)}, k ∈ P u → blk k = u := fun hk => by
      by_contra hne
      exact Finset.disjoint_left.mp (hPdisj hne) (hblk_mem _) hk
    choose ρ hρ_zero hρ_eq using rado_span_coeffs_of_columns hblk_eq hPspan
    let c : ℕ := ∏ u : Fin (m + 1), ∏ k : Fin t, (ρ u k).den
    have hc_pos : 1 ≤ c :=
      Finset.one_le_prod fun u _ => Finset.one_le_prod fun k _ => (ρ u k).den_pos
    have hdvd_c : ∀ u k, (ρ u k).den ∣ c := fun u k =>
      dvd_trans (Finset.dvd_prod_of_mem (fun k' => (ρ u k').den) (mem_univ k))
        (Finset.dvd_prod_of_mem (fun u' => ∏ k' : Fin t, (ρ u' k').den) (mem_univ u))
    let b (k : Fin t) (u : Fin (m + 1)) : ℤ := ((c / (ρ u k).den : ℕ) : ℤ) * (ρ u k).num
    let p : ℕ := max 1 (univ.sup fun ku : Fin t × Fin (m + 1) => (b ku.fst ku.snd).natAbs)
    intro r hr
    refine ⟨deuberBound m p c r, deuberBound_pos m hc_pos hr, fun col => ?_⟩
    obtain ⟨col₀, y, _, hy_mpc⟩ := deuber_mpc_monochromatic m (le_max_left 1 _) hc_pos hr col
    let xZ (k : Fin t) : ℤ := (c : ℤ) * (y (blk k) : ℤ) + ∑ u : Fin (m + 1), b k u * (y u : ℤ)
    have hx_prop : ∀ k : Fin t,
        ∃ (hpos : 1 ≤ (xZ k).toNat) (hub : (xZ k).toNat ≤ deuberBound m p c r),
          0 < xZ k ∧ col ⟨(xZ k).toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := fun k =>
      hy_mpc (blk k) (b k)
        (fun u hu => by
          dsimp only [b]
          rw [hρ_zero u k hu]
          simp)
        (fun u => (Finset.le_sup (f := fun ku : Fin t × Fin (m + 1) => (b ku.fst ku.snd).natAbs)
          (mem_univ (k, u))).trans (le_max_right 1 _))
    refine ⟨fun k => (xZ k).toNat, fun k => ⟨(hx_prop k).1, (hx_prop k).2.1⟩,
      rado_mulVec_zero_of_mpc hPdisj hPcov hP0 hblk_eq hρ_zero hρ_eq
        (fun k u => rat_clear_den_cast (hdvd_c u k))
        (fun k => Int.toNat_of_nonneg (hx_prop k).2.2.1.le),
      fun j₁ j₂ => (hx_prop j₁).2.2.2.trans (hx_prop j₂).2.2.2.symm⟩

/-- Rado's complete partition-regularity theorem ([Rado1933]): for every integer matrix
`A : Matrix (Fin s) (Fin t) ℤ` with `1 ≤ t` (including `s = 0`), `A x = 0` is partition regular
over the positive integers if and only if `A` satisfies Rado's columns condition. -/
theorem rado_partitionRegular_iff_columns {s t : ℕ} (ht : 1 ≤ t)
    (A : Matrix (Fin s) (Fin t) ℤ) :
    IsNatPosPartitionRegular A ↔ SatisfiesRadoColumns A :=
  ⟨rado_columns_of_partitionRegular ht, rado_partitionRegular_of_columns ht⟩

private theorem rado_singleEquation_mp {t : ℕ} {a : Fin t → ℤ}
    (hcol : SatisfiesRadoColumns (Matrix.of fun (_ : Fin 1) (j : Fin t) => a j)) :
    (∀ j : Fin t, a j = 0) ∨ (∃ S : Finset (Fin t), (∃ j ∈ S, a j ≠ 0) ∧ ∑ j ∈ S, a j = 0) := by
  classical
  rcases hcol with ⟨q, P, _, _, hPcov, hP0, hPspan⟩
  by_cases hall0 : ∀ j : Fin t, a j = 0
  · exact Or.inl hall0
  · right
    push Not at hall0
    rcases hall0 with ⟨jStar, hjStar⟩
    let U : Finset (Fin q) := univ.filter fun u : Fin q => ∃ j ∈ P u, a j ≠ 0
    have hUne : U.Nonempty := by
      have hmem : jStar ∈ univ.biUnion P := by
        rw [hPcov]
        exact mem_univ jStar
      rcases Finset.mem_biUnion.mp hmem with ⟨u, _, hu⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨mem_univ u, jStar, hu, hjStar⟩⟩
    let uMin : Fin q := U.min' hUne
    refine ⟨P uMin, (Finset.mem_filter.mp (U.min'_mem hUne)).right, ?_⟩
    by_cases hu0 : uMin.val = 0
    · exact hP0 uMin hu0 0
    · have hspan := hPspan uMin (by omega)
      set gens : Set (Fin 1 → ℚ) := { w : Fin 1 → ℚ |
        ∃ j ∈ (univ.filter (fun v : Fin q => v < uMin)).biUnion P,
          w = fun i : Fin 1 => ((Matrix.of (fun (_ : Fin 1) (k : Fin t) => a k) i j : ℤ) : ℚ) }
      have hprev0 : ∀ w ∈ gens, w = 0 := by
        rintro w ⟨j, hj, rfl⟩
        rcases Finset.mem_biUnion.mp hj with ⟨v, hv, hjv⟩
        have hv_lt : v < uMin := (Finset.mem_filter.mp hv).right
        have haj0 : a j = 0 := by
          by_contra hne
          exact not_le.mpr hv_lt
            (U.min'_le v (Finset.mem_filter.mpr ⟨mem_univ v, j, hjv, hne⟩))
        ext i
        fin_cases i
        simp [haj0]
      have hbot : Submodule.span ℚ gens = ⊥ := Submodule.span_eq_bot.mpr hprev0
      change (fun i => ∑ j ∈ P uMin,
          ((Matrix.of (fun (_ : Fin 1) (k : Fin t) => a k) i j : ℤ) : ℚ)) ∈
        Submodule.span ℚ gens at hspan
      rw [hbot, Submodule.mem_bot] at hspan
      apply Int.cast_injective (α := ℚ)
      simpa only [Matrix.of_apply, Pi.zero_apply, Int.cast_sum, Int.cast_zero] using
        congrFun hspan 0

private theorem rado_singleEquation_one_block {t : ℕ} (ht : 1 ≤ t) {a : Fin t → ℤ}
    (hsum : ∑ j : Fin t, a j = 0) :
    SatisfiesRadoColumns (Matrix.of fun (_ : Fin 1) (j : Fin t) => a j) :=
  ⟨1, fun _ => univ, fun _ => ⟨⟨0, ht⟩, mem_univ _⟩,
    fun u v hne => absurd (Subsingleton.elim u v) hne, by simp,
    fun _ _ i => by
      fin_cases i
      exact hsum,
    fun u hu => by
      have := u.isLt
      omega⟩

private theorem rado_singleEquation_mpr {t : ℕ} (ht : 1 ≤ t) {a : Fin t → ℤ}
    (h : (∀ j : Fin t, a j = 0) ∨
      (∃ S : Finset (Fin t), (∃ j ∈ S, a j ≠ 0) ∧ ∑ j ∈ S, a j = 0)) :
    SatisfiesRadoColumns (Matrix.of fun (_ : Fin 1) (j : Fin t) => a j) := by
  classical
  let A : Matrix (Fin 1) (Fin t) ℤ := Matrix.of fun _ j => a j
  rcases h with hall0 | ⟨S, ⟨j₀, hj₀S, haj₀⟩, hSsum⟩
  · exact rado_singleEquation_one_block ht (Finset.sum_eq_zero fun j _ => hall0 j)
  · by_cases hSuniv : S = univ
    · exact rado_singleEquation_one_block ht (hSuniv ▸ hSsum)
    · have hcomp_ne : (univ \ S).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hempty
        apply hSuniv
        ext j
        simp only [mem_univ, iff_true]
        by_contra hj
        have hmem : j ∈ univ \ S := Finset.mem_sdiff.mpr ⟨mem_univ j, hj⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty j hmem
      let P : Fin 2 → Finset (Fin t) := fun u => if u = 0 then S else univ \ S
      refine ⟨2, P, fun u => by
          fin_cases u
          · exact ⟨j₀, hj₀S⟩
          · exact hcomp_ne,
        fun u v hne => by
          fin_cases u <;> fin_cases v
          · exact absurd rfl hne
          · simp [P, disjoint_sdiff_self_right]
          · simp [P, disjoint_sdiff_self_left]
          · exact absurd rfl hne,
        by
          ext j
          simp only [Finset.mem_biUnion, mem_univ, true_and, iff_true]
          by_cases hj : j ∈ S
          · exact ⟨0, by simp [P, hj]⟩
          · exact ⟨1, by simp [P, hj]⟩,
        fun u hu0 i => by
          fin_cases u
          · fin_cases i
            simpa [P, A] using hSsum
          · simp at hu0,
        fun u hu1 => ?_⟩
      have hu_eq : u = 1 := Fin.ext <| by
        have := u.isLt
        omega
      subst hu_eq
      have hj₀_mem : (fun i : Fin 1 => (A i j₀ : ℚ)) ∈
          Submodule.span ℚ
            { w : Fin 1 → ℚ |
              ∃ j ∈ (univ.filter (fun v : Fin 2 => v < 1)).biUnion P,
                w = fun i : Fin 1 => (A i j : ℚ) } :=
        Submodule.subset_span ⟨j₀, Finset.mem_biUnion.mpr
          ⟨0, Finset.mem_filter.mpr ⟨mem_univ 0, by decide⟩, by simp [P, hj₀S]⟩, rfl⟩
      let coeffQ : ℚ := (∑ j ∈ P 1, (A 0 j : ℚ)) / (a j₀ : ℚ)
      have hsmul : coeffQ • (fun i : Fin 1 => (A i j₀ : ℚ)) =
          fun i : Fin 1 => ∑ j ∈ P 1, (A i j : ℚ) := by
        ext i
        fin_cases i
        simp only [Pi.smul_apply, smul_eq_mul, coeffQ, A, Matrix.of_apply]
        exact div_mul_cancel₀ _ (Int.cast_ne_zero.mpr haj₀)
      rw [← hsmul]
      exact Submodule.smul_mem _ coeffQ hj₀_mem

/-- Rado's single-equation theorem ([Rado1933], including zero coefficients): for every
`a : Fin t → ℤ` (`1 ≤ t`), `∑_j a_j x_j = 0` is partition regular iff either `a = 0` or some
subset `S ⊆ Fin t` containing at least one nonzero coefficient sums to `0`. -/
theorem rado_singleEquation_iff {t : ℕ} (ht : 1 ≤ t) (a : Fin t → ℤ) :
    IsNatPosPartitionRegular (Matrix.of fun (_ : Fin 1) (j : Fin t) => a j) ↔
      (∀ j : Fin t, a j = 0) ∨ (∃ S : Finset (Fin t), (∃ j ∈ S, a j ≠ 0) ∧ ∑ j ∈ S, a j = 0) :=
  (rado_partitionRegular_iff_columns ht _).trans
    ⟨rado_singleEquation_mp, rado_singleEquation_mpr ht⟩

end Cslib.Combinatorics.RamseyAdditive
