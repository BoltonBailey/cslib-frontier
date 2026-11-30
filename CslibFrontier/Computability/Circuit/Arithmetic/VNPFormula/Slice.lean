/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Interval-Split Parse-Tree Sum Identity

Combinatorial unique-decomposition induction for interval-split encodings of binary parse trees
with `b - a + 1` leaves. Summing local root-indicator and bilinear node-weight products over all
in-bounds `SliceCfg W a b` configurations recovers any graded family `H : W → ℕ → P` satisfying
an algebraic bilinear recurrence.

## Main definitions

* `Cslib.Circuits.Arithmetic.intervalRootInd`: root indicator on `[a, b]` for wire `w`.
* `Cslib.Circuits.Arithmetic.intervalNodeWeight`: local bilinear node weight at split `m`.
* `Cslib.Circuits.Arithmetic.SliceCfg`: bounded interval-split configuration on `[a, b]`.
* `Cslib.Circuits.Arithmetic.SliceCfg.weight`: weighted contribution of a bounded slice
  configuration.

## Main results

* `Cslib.Circuits.Arithmetic.sum_sliceCfg_eq_homog`: summing over all in-bounds `SliceCfg W a b`
  equals `H w (b - a + 1)`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset

section ParseTreeSlice

variable {K : Type*} [CommRing K]

/-- Unique-decomposition lemma for interval-split binary trees: if every internal split `m` in
`[a, b)` satisfies `l m ≤ m < r m` and has valid left/right child splits whenever its left/right
sub-interval has length `≥ 2`, and some `m₀ ∈ [a, b)` spans `[a, b]`, then every `m ∈ [a, b)`
stays inside `[a, b]`, every `m < m₀` has `r m ≤ m₀`, and every `m > m₀` has `m₀ + 1 ≤ l m`. -/
private theorem interval_split_unique_decomp (l r : ℕ → ℕ) :
    ∀ (len a b : ℕ), b - a = len → a < b →
      (∀ m, a ≤ m → m < b → l m ≤ m ∧ m < r m) →
      (∀ m, a ≤ m → m < b → l m < m →
        ∃ mL, l m ≤ mL ∧ mL < m ∧ l mL = l m ∧ r mL = m) →
      (∀ m, a ≤ m → m < b → m + 1 < r m →
        ∃ mR, m + 1 ≤ mR ∧ mR < r m ∧ l mR = m + 1 ∧ r mR = r m) →
      ∀ m₀, a ≤ m₀ → m₀ < b → l m₀ = a → r m₀ = b →
        (∀ m, a ≤ m → m < b → a ≤ l m ∧ r m ≤ b) ∧
        (∀ m, a ≤ m → m < m₀ → a ≤ l m ∧ r m ≤ m₀) ∧
        (∀ m, m₀ + 1 ≤ m → m < b → m₀ + 1 ≤ l m ∧ r m ≤ b) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro a b hlen hab hbounds hL hR m₀ ham₀ hm₀b hlm₀ hrm₀
    have hLeft : ∀ m, a ≤ m → m < m₀ → a ≤ l m ∧ r m ≤ m₀ := by
      by_cases hlt : a < m₀
      · obtain ⟨mL, hmLa, hmLm, hlL, hrL⟩ := hL m₀ ham₀ hm₀b (by omega)
        rw [hlm₀] at hmLa hlL
        have hsub := ih (m₀ - a) (by omega) a m₀ rfl hlt
          (fun m h1 h2 => hbounds m h1 (by omega))
          (fun m h1 h2 => hL m h1 (by omega))
          (fun m h1 h2 => hR m h1 (by omega))
          mL hmLa hmLm hlL hrL
        exact hsub.1
      · intro m h1 h2; omega
    have hRight : ∀ m, m₀ + 1 ≤ m → m < b → m₀ + 1 ≤ l m ∧ r m ≤ b := by
      by_cases hlt : m₀ + 1 < b
      · obtain ⟨mR, hmRm, hmRb, hlR, hrR⟩ := hR m₀ ham₀ hm₀b (by omega)
        rw [hrm₀] at hmRb hrR
        have hsub := ih (b - (m₀ + 1)) (by omega) (m₀ + 1) b rfl hlt
          (fun m h1 h2 => hbounds m (by omega) h2)
          (fun m h1 h2 => hL m (by omega) h2)
          (fun m h1 h2 => hR m (by omega) h2)
          mR hmRm hmRb hlR hrR
        exact hsub.1
      · intro m h1 h2; omega
    refine ⟨?_, hLeft, hRight⟩
    intro m h1 h2
    rcases lt_trichotomy m m₀ with hlt | rfl | hgt
    · have h := hLeft m h1 hlt; omega
    · omega
    · have h := hRight m (by omega) h2; omega

/-- Root-interval indicator on `[a, b]` inside a slice `(l, r, Wint, Wleaf)`. -/
@[expose] noncomputable def intervalRootInd {W : Type*} [DecidableEq W]
    (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W) (a b : ℕ) (w : W) : K :=
  if a = b then
    if Wleaf a = w then 1 else 0
  else
    ∑ m ∈ Finset.Ico a b, if l m = a ∧ r m = b ∧ Wint m = w then 1 else 0

/-- Local node weight at split `m` given `(l, r, Wint, Wleaf)` and bilinear table `β`. -/
@[expose] noncomputable def intervalNodeWeight {W : Type*} [Fintype W] [DecidableEq W]
    (β : W → ℕ → ℕ → W → W → K) (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W) (m : ℕ) : K :=
  ∑ u : W, ∑ v : W,
    β (Wint m) (r m - l m + 1) (m - l m + 1) u v *
      intervalRootInd l r Wint Wleaf (l m) m u *
      intervalRootInd l r Wint Wleaf (m + 1) (r m) v

theorem intervalRootInd_self {W : Type*} [DecidableEq W]
    (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W) (a : ℕ) (w : W) :
    intervalRootInd (K := K) l r Wint Wleaf a a w = if Wleaf a = w then 1 else 0 := by
  simp [intervalRootInd]

theorem intervalRootInd_of_ne {W : Type*} [DecidableEq W]
    (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W) {a b : ℕ} (hab : a ≠ b) (w : W) :
    intervalRootInd (K := K) l r Wint Wleaf a b w =
      ∑ m ∈ Finset.Ico a b, if l m = a ∧ r m = b ∧ Wint m = w then 1 else 0 := by
  simp [intervalRootInd, hab]

/-- Bounded interval-split configurations on `[a, b]` (`a ≤ b`): functions `l, r, Wint` on
`Fin (b - a)` (representing splits `a + j` with `a ≤ l ≤ a + j < r ≤ b`) and `Wleaf` on
`Fin (b - a + 1)` (representing leaves `a + i`). -/
@[ext]
structure SliceCfg (W : Type*) (a b : ℕ) where
  /-- Left endpoint offset for each internal split `a + j`. -/
  lOff : Fin (b - a) → Fin (b - a + 1)
  /-- Right endpoint offset for each internal split `a + j`. -/
  rOff : Fin (b - a) → Fin (b - a + 1)
  /-- Wire label for each internal split `a + j`. -/
  wInt : Fin (b - a) → W
  /-- Wire label for each leaf `a + i`. -/
  wLeaf : Fin (b - a + 1) → W

instance SliceCfg.instFintype {W : Type*} [Fintype W] (a b : ℕ) : Fintype (SliceCfg W a b) :=
  Fintype.ofEquiv
    ((Fin (b - a) → Fin (b - a + 1)) × (Fin (b - a) → Fin (b - a + 1)) ×
      (Fin (b - a) → W) × (Fin (b - a + 1) → W))
    { toFun := fun ⟨lOff, rOff, wInt, wLeaf⟩ => ⟨lOff, rOff, wInt, wLeaf⟩
      invFun := fun c => (c.lOff, c.rOff, c.wInt, c.wLeaf)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Left endpoint function `l : ℕ → ℕ` induced by a bounded slice configuration. -/
@[expose] def SliceCfg.l {W : Type*} {a b : ℕ} (c : SliceCfg W a b) (m : ℕ) : ℕ :=
  if h : a ≤ m ∧ m < b then a + (c.lOff ⟨m - a, by omega⟩).val else a

/-- Right endpoint function `r : ℕ → ℕ` induced by a bounded slice configuration. -/
@[expose] def SliceCfg.r {W : Type*} {a b : ℕ} (c : SliceCfg W a b) (m : ℕ) : ℕ :=
  if h : a ≤ m ∧ m < b then a + (c.rOff ⟨m - a, by omega⟩).val else b

/-- Internal-node wire label function `Wint : ℕ → W` induced by a bounded slice configuration. -/
@[expose] noncomputable def SliceCfg.Wint {W : Type*} [Nonempty W] {a b : ℕ}
    (c : SliceCfg W a b) (m : ℕ) : W :=
  if h : a ≤ m ∧ m < b then c.wInt ⟨m - a, by omega⟩ else Classical.arbitrary W

/-- Leaf wire label function `Wleaf : ℕ → W` induced by a bounded slice configuration. -/
@[expose] noncomputable def SliceCfg.Wleaf {W : Type*} [Nonempty W] {a b : ℕ}
    (c : SliceCfg W a b) (i : ℕ) : W :=
  if h : a ≤ i ∧ i ≤ b then c.wLeaf ⟨i - a, by omega⟩ else Classical.arbitrary W

theorem SliceCfg.l_apply_of_mem {W : Type*} {a b m : ℕ} (c : SliceCfg W a b)
    (ha : a ≤ m) (hb : m < b) :
    c.l m = a + (c.lOff ⟨m - a, by omega⟩).val := by
  simp [SliceCfg.l, ha, hb]

theorem SliceCfg.r_apply_of_mem {W : Type*} {a b m : ℕ} (c : SliceCfg W a b)
    (ha : a ≤ m) (hb : m < b) :
    c.r m = a + (c.rOff ⟨m - a, by omega⟩).val := by
  simp [SliceCfg.r, ha, hb]

theorem SliceCfg.Wint_apply_of_mem {W : Type*} [Nonempty W] {a b m : ℕ} (c : SliceCfg W a b)
    (ha : a ≤ m) (hb : m < b) :
    c.Wint m = c.wInt ⟨m - a, by omega⟩ := by
  simp [SliceCfg.Wint, ha, hb]

theorem SliceCfg.Wleaf_apply_of_mem {W : Type*} [Nonempty W] {a b i : ℕ} (c : SliceCfg W a b)
    (ha : a ≤ i) (hb : i ≤ b) :
    c.Wleaf i = c.wLeaf ⟨i - a, by omega⟩ := by
  simp [SliceCfg.Wleaf, ha, hb]

/-- Predicate asserting that every internal split `j` satisfies `lOff j ≤ j < rOff j`. -/
@[expose] def SliceCfg.inBounds {W : Type*} {a b : ℕ} (c : SliceCfg W a b) : Prop :=
  ∀ j : Fin (b - a), (c.lOff j).val ≤ j.val ∧ j.val < (c.rOff j).val

instance SliceCfg.instDecidableInBounds {W : Type*} {a b : ℕ} (c : SliceCfg W a b) :
    Decidable c.inBounds :=
  Fintype.decidableForallFintype

/-- Weighted contribution of a single interval parse-tree configuration `c : SliceCfg W a b`
for root wire `w`, bilinear coefficients `β`, and leaf values `H · 1` (zero when out of bounds). -/
@[expose] noncomputable def SliceCfg.weight {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {P : Type*} [CommRing P] [Algebra K P]
    (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K) {a b : ℕ}
    (w : W) (c : SliceCfg W a b) : P :=
  open scoped Classical in
  if c.inBounds then
    algebraMap K P (intervalRootInd c.l c.r c.Wint c.Wleaf a b w *
      ∏ m ∈ Finset.Ico a b, intervalNodeWeight β c.l c.r c.Wint c.Wleaf m) *
    ∏ i ∈ Finset.Icc a b, H (c.Wleaf i) 1
  else 0

/-- Main interval-parse-tree sum identity: summing `c.weight H β w` over all `c : SliceCfg W a b`
equals `H w (b - a + 1)`. -/
theorem sum_sliceCfg_eq_homog {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {P : Type*} [CommRing P] [Algebra K P]
    (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K)
    (hrec : ∀ (w : W) {d : ℕ}, 2 ≤ d →
      H w d = ∑ k ∈ Finset.Ico 1 d, ∑ u : W, ∑ v : W,
        algebraMap K P (β w d k u v) * H u k * H v (d - k))
    {a b : ℕ} (hab : a ≤ b) (w : W) :
    (∑ c : SliceCfg W a b, c.weight H β w) = H w (b - a + 1) := by
  classical
  suffices ∀ (len a b : ℕ), b - a = len → a ≤ b → ∀ w : W,
      (∑ c : SliceCfg W a b, c.weight H β w) = H w (b - a + 1) from
    this (b - a) a b rfl hab w
  clear hab w a b
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro a b hlen hab w
    by_cases hEq : a = b
    · subst hEq
      have h0 : a - a = 0 := Nat.sub_self a
      let e : SliceCfg W a a ≃ W :=
        { toFun := fun c => c.wLeaf ⟨0, by omega⟩
          invFun := fun w₀ =>
            ⟨fun j => (j.cast h0).elim0, fun j => (j.cast h0).elim0,
              fun j => (j.cast h0).elim0, fun _ => w₀⟩
          left_inv := fun c => by
            cases c with | mk lO rO wI wL =>
              dsimp only
              congr 1
              · funext j; exact (j.cast h0).elim0
              · funext j; exact (j.cast h0).elim0
              · funext j; exact (j.cast h0).elim0
              · funext i; congr 1; ext; have := i.isLt; omega
          right_inv := fun _ => rfl }
      rw [← e.symm.sum_comp, Finset.sum_eq_single w]
      · have hB : (e.symm w).inBounds := fun j => (j.cast h0).elim0
        rw [SliceCfg.weight, ite_eq_left_iff.2 fun h => absurd hB h]
        simp only [Nat.sub_self, Finset.Ico_self, Finset.prod_empty, mul_one,
          Finset.Icc_self, Finset.prod_singleton, intervalRootInd, SliceCfg.Wleaf, le_rfl,
          and_self, ↓reduceIte, ↓reduceDIte, e, Equiv.coe_fn_symm_mk, map_one, one_mul]
      · intro w' _ hne
        have hB : (e.symm w').inBounds := fun j => (j.cast h0).elim0
        rw [SliceCfg.weight, ite_eq_left_iff.2 fun h => absurd hB h]
        simp only [Finset.Ico_self, Finset.prod_empty, mul_one,
          intervalRootInd, SliceCfg.Wleaf, le_rfl, and_self, ↓reduceIte, ↓reduceDIte, e,
          Equiv.coe_fn_symm_mk, hne, map_zero, zero_mul]
      · intro h; exact absurd (mem_univ w) h
    · have hab' : a < b := lt_of_le_of_ne hab hEq
      let Good (c : SliceCfg W a b) : Prop :=
        c.inBounds ∧
        (∃ m₀ ∈ Finset.Ico a b, c.l m₀ = a ∧ c.r m₀ = b ∧ c.Wint m₀ = w) ∧
        (∀ m ∈ Finset.Ico a b, c.l m < m →
          ∃ mL, c.l m ≤ mL ∧ mL < m ∧ c.l mL = c.l m ∧ c.r mL = m) ∧
        (∀ m ∈ Finset.Ico a b, m + 1 < c.r m →
          ∃ mR, m + 1 ≤ mR ∧ mR < c.r m ∧ c.l mR = m + 1 ∧ c.r mR = c.r m)
      have hterm_zero_of_not_good (c : SliceCfg W a b) (hng : ¬Good c) :
          c.weight H β w = 0 := by
        dsimp only [SliceCfg.weight]
        have hri_zero {x y : ℕ} (hxy : x ≠ y) (u : W)
            (hno : ∀ k, x ≤ k → k < y → c.l k = x → c.r k = y → c.Wint k ≠ u) :
            intervalRootInd (K := K) c.l c.r c.Wint c.Wleaf x y u = 0 := by
          simp only [intervalRootInd, hxy, ↓reduceIte]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk' := Finset.mem_Ico.1 hk
          have hne : ¬(c.l k = x ∧ c.r k = y ∧ c.Wint k = u) := fun h =>
            hno k hk'.1 hk'.2 h.1 h.2.1 h.2.2
          simp [hne]
        by_cases hB : c.inBounds
        · rw [ite_eq_left_iff.2 fun h => absurd hB h]
          by_cases hroot : ∃ m₀ ∈ Finset.Ico a b, c.l m₀ = a ∧ c.r m₀ = b ∧ c.Wint m₀ = w
          · by_cases hL : ∀ m ∈ Finset.Ico a b, c.l m < m →
                ∃ mL, c.l m ≤ mL ∧ mL < m ∧ c.l mL = c.l m ∧ c.r mL = m
            · have hnotR : ¬∀ m ∈ Finset.Ico a b, m + 1 < c.r m →
                  ∃ mR, m + 1 ≤ mR ∧ mR < c.r m ∧ c.l mR = m + 1 ∧ c.r mR = c.r m :=
                fun hR => hng ⟨hB, hroot, hL, hR⟩
              push Not at hnotR
              obtain ⟨m, hm, hlt, hno⟩ := hnotR
              have hnw : intervalNodeWeight β c.l c.r c.Wint c.Wleaf m = 0 :=
                Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun v _ => by
                  rw [hri_zero (by omega) v fun k h1 h2 hl hr _ => hno k h1 h2 hl hr, mul_zero]
              rw [Finset.prod_eq_zero hm hnw, mul_zero, map_zero, zero_mul]
            · push Not at hL
              obtain ⟨m, hm, hlt, hno⟩ := hL
              have hnw : intervalNodeWeight β c.l c.r c.Wint c.Wleaf m = 0 :=
                Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun _ _ => by
                  rw [hri_zero (by omega) u fun k h1 h2 hl hr _ => hno k h1 h2 hl hr,
                    mul_zero, zero_mul]
              rw [Finset.prod_eq_zero hm hnw, mul_zero, map_zero, zero_mul]
          · rw [hri_zero hEq w fun k h1 h2 hl hr hw =>
                hroot ⟨k, Finset.mem_Ico.2 ⟨h1, h2⟩, hl, hr, hw⟩,
              zero_mul, map_zero, zero_mul]
        · rw [ite_eq_right_iff.2 fun h => absurd h hB]
      have hgood_decomp (c : SliceCfg W a b) (hG : Good c) :
          ∃! m₀ ∈ Finset.Ico a b, c.l m₀ = a ∧ c.r m₀ = b ∧ c.Wint m₀ = w := by
        obtain ⟨hB, ⟨m₀, hm₀, hlm₀, hrm₀, hwm₀⟩, hL, hR⟩ := hG
        have hbounds : ∀ m, a ≤ m → m < b → c.l m ≤ m ∧ m < c.r m := fun m h1 h2 => by
          have hb := hB ⟨m - a, by omega⟩
          dsimp only at hb
          simp only [SliceCfg.l, SliceCfg.r, h1, h2, and_self, ↓reduceDIte]
          omega
        have hdec := interval_split_unique_decomp c.l c.r (b - a) a b rfl hab' hbounds
          (fun m h1 h2 => hL m (Finset.mem_Ico.2 ⟨h1, h2⟩))
          (fun m h1 h2 => hR m (Finset.mem_Ico.2 ⟨h1, h2⟩))
          m₀ (Finset.mem_Ico.1 hm₀).1 (Finset.mem_Ico.1 hm₀).2 hlm₀ hrm₀
        refine ⟨m₀, ⟨hm₀, hlm₀, hrm₀, hwm₀⟩, ?_⟩
        rintro m₁ ⟨hm₁, hlm₁, hrm₁, -⟩
        rcases lt_trichotomy m₁ m₀ with hlt | rfl | hgt
        · have := hdec.2.1 m₁ (Finset.mem_Ico.1 hm₁).1 hlt
          have := (Finset.mem_Ico.1 hm₀).2
          omega
        · rfl
        · have := hdec.2.2 m₁ (by omega) (Finset.mem_Ico.1 hm₁).2
          have := (Finset.mem_Ico.1 hm₀).1
          omega
      let F (a' b' : ℕ) (w' : W) (c : SliceCfg W a' b') : P := c.weight H β w'
      change ∑ c : SliceCfg W a b, F a b w c = H w (b - a + 1)
      have hsplit_sum :
          ∑ c : SliceCfg W a b, F a b w c =
            ∑ m₀ ∈ Finset.Ico a b,
              ∑ p : SliceCfg W a m₀ × SliceCfg W (m₀ + 1) b,
                ∑ u : W, ∑ v : W,
                  algebraMap K P (β w (b - a + 1) (m₀ - a + 1) u v) *
                    F a m₀ u p.1 * F (m₀ + 1) b v p.2 := by
        let glueOff (m₀ : ℕ) (hm₀ : m₀ ∈ Finset.Ico a b) (mid : Fin (b - a + 1))
            (fL : Fin (m₀ - a) → Fin (m₀ - a + 1))
            (fR : Fin (b - (m₀ + 1)) → Fin (b - (m₀ + 1) + 1)) :
            Fin (b - a) → Fin (b - a + 1) :=
          fun j =>
            if hlt : a + j.val < m₀ then
              ⟨(fL ⟨j.val, by have := (Finset.mem_Ico.1 hm₀).1; omega⟩).val, by
                have := (fL ⟨j.val, by omega⟩).isLt
                have := (Finset.mem_Ico.1 hm₀).2; omega⟩
            else if heq : a + j.val = m₀ then mid
            else
              ⟨(m₀ + 1 - a) + (fR ⟨a + j.val - (m₀ + 1), by have := j.isLt; omega⟩).val, by
                have := (fR ⟨a + j.val - (m₀ + 1), by have := j.isLt; omega⟩).isLt
                have := (Finset.mem_Ico.1 hm₀).1; omega⟩
        let glue (m₀ : ℕ) (hm₀ : m₀ ∈ Finset.Ico a b)
            (cL : SliceCfg W a m₀) (cR : SliceCfg W (m₀ + 1) b) : SliceCfg W a b :=
          { lOff := glueOff m₀ hm₀ ⟨0, by omega⟩ cL.lOff cR.lOff
            rOff := glueOff m₀ hm₀ ⟨b - a, by omega⟩ cL.rOff cR.rOff
            wInt := fun j =>
              if hlt : a + j.val < m₀ then cL.wInt ⟨j.val, by omega⟩
              else if heq : a + j.val = m₀ then w
              else cR.wInt ⟨a + j.val - (m₀ + 1), by have := j.isLt; omega⟩
            wLeaf := fun i =>
              if hle : a + i.val ≤ m₀ then cL.wLeaf ⟨i.val, by omega⟩
              else cR.wLeaf ⟨a + i.val - (m₀ + 1), by have := i.isLt; omega⟩ }
        have hglue_endpt (m₀ : ℕ) (hm₀ : m₀ ∈ Finset.Ico a b) (mid : Fin (b - a + 1))
            (midVal : ℕ) (hmid : a + mid.val = midVal)
            (f : ∀ {a' b'}, SliceCfg W a' b' → ℕ → ℕ)
            (off : ∀ {a' b'}, SliceCfg W a' b' → Fin (b' - a') → Fin (b' - a' + 1))
            (hf : ∀ {a' b'} (c : SliceCfg W a' b') {m} (_ha' : a' ≤ m) (_hb' : m < b'),
              f c m = a' + (off c ⟨m - a', by omega⟩).val)
            (cL : SliceCfg W a m₀) (cR : SliceCfg W (m₀ + 1) b) (c : SliceCfg W a b)
            (hoff : off c = glueOff m₀ hm₀ mid (off cL) (off cR))
            (m : ℕ) (h1 : a ≤ m) (h2 : m < b) :
            f c m = if m < m₀ then f cL m else if m = m₀ then midVal else f cR m := by
          have hm0 := Finset.mem_Ico.1 hm₀
          rw [hf c h1 h2, hoff]
          have hsub : a + (m - a) = m := by omega
          dsimp only [glueOff]
          simp only [hsub]
          by_cases hlt : m < m₀
          · simp only [hlt, ↓reduceDIte, ↓reduceIte, hf cL h1 hlt]
          · by_cases heq : m = m₀
            · subst heq; simp only [lt_irrefl, ↓reduceIte, ↓reduceDIte, hmid]
            · simp only [hlt, heq, ↓reduceIte, ↓reduceDIte, hf cR (by omega) h2]
              omega
        have hglue_lr (m₀ : ℕ) (hm₀ : m₀ ∈ Finset.Ico a b)
            (cL : SliceCfg W a m₀) (cR : SliceCfg W (m₀ + 1) b) (m : ℕ)
            (h1 : a ≤ m) (h2 : m < b) :
            ((glue m₀ hm₀ cL cR).l m =
              if m < m₀ then cL.l m else if m = m₀ then a else cR.l m) ∧
            ((glue m₀ hm₀ cL cR).r m =
              if m < m₀ then cL.r m else if m = m₀ then b else cR.r m) :=
          ⟨hglue_endpt m₀ hm₀ ⟨0, by omega⟩ a (by simp) (fun c => c.l) (fun c => c.lOff)
              (fun {_ _} c {_} h1 h2 => c.l_apply_of_mem h1 h2) cL cR (glue m₀ hm₀ cL cR) rfl
              m h1 h2,
            hglue_endpt m₀ hm₀ ⟨b - a, by omega⟩ b (by dsimp only; omega) (fun c => c.r)
              (fun c => c.rOff) (fun {_ _} c {_} h1 h2 => c.r_apply_of_mem h1 h2) cL cR
              (glue m₀ hm₀ cL cR) rfl m h1 h2⟩
        have hglue_wInt (m₀ : ℕ) (hm₀ : m₀ ∈ Finset.Ico a b)
            (cL : SliceCfg W a m₀) (cR : SliceCfg W (m₀ + 1) b) (m : ℕ)
            (h1 : a ≤ m) (h2 : m < b) :
            (glue m₀ hm₀ cL cR).Wint m =
              if m < m₀ then cL.Wint m else if m = m₀ then w else cR.Wint m := by
          have hsub : a + (m - a) = m := by omega
          simp only [SliceCfg.Wint, glue, h1, h2, and_self, ↓reduceDIte, hsub]
          by_cases hlt : m < m₀
          · simp [hlt]
          · by_cases heq : m = m₀
            · subst heq; simp
            · have hm1 : m₀ + 1 ≤ m := by omega
              simp [hlt, heq, hm1]
        have hglue_wLeaf (m₀ : ℕ) (hm₀ : m₀ ∈ Finset.Ico a b)
            (cL : SliceCfg W a m₀) (cR : SliceCfg W (m₀ + 1) b) (i : ℕ)
            (h1 : a ≤ i) (h2 : i ≤ b) :
            (glue m₀ hm₀ cL cR).Wleaf i = if i ≤ m₀ then cL.Wleaf i else cR.Wleaf i := by
          have hsub : a + (i - a) = i := by omega
          simp only [SliceCfg.Wleaf, glue, h1, h2, and_self, ↓reduceDIte, hsub]
          by_cases hle : i ≤ m₀
          · simp [hle]
          · have hi1 : m₀ + 1 ≤ i := by omega
            simp [hle, hi1]
        have hglue_inBounds (m₀ : ℕ) (hm₀ : m₀ ∈ Finset.Ico a b)
            (cL : SliceCfg W a m₀) (cR : SliceCfg W (m₀ + 1) b) :
            (glue m₀ hm₀ cL cR).inBounds ↔ cL.inBounds ∧ cR.inBounds := by
          have hm0 := Finset.mem_Ico.1 hm₀
          constructor
          · intro hB
            refine ⟨fun j => ?_, fun j => ?_⟩
            · have hj := hB ⟨j.val, by omega⟩
              have hlt : a + j.val < m₀ := by omega
              simpa [glue, glueOff, hlt] using hj
            · have hj := hB ⟨m₀ + 1 - a + j.val, by omega⟩
              have hnot1 : ¬(a + (m₀ + 1 - a + j.val) < m₀) := by omega
              have hnot2 : ¬(a + (m₀ + 1 - a + j.val) = m₀) := by omega
              have heq : a + (m₀ + 1 - a + j.val) - (m₀ + 1) = j.val := by omega
              simp only [glue, glueOff, hnot1, hnot2, ↓reduceDIte] at hj
              have hfin : (⟨a + (m₀ + 1 - a + j.val) - (m₀ + 1), by omega⟩ :
                  Fin (b - (m₀ + 1))) = j := Fin.ext heq
              rw [hfin] at hj
              omega
          · rintro ⟨hBL, hBR⟩ j
            dsimp only [glue, glueOff]
            by_cases hlt : a + j.val < m₀
            · simp only [hlt, ↓reduceDIte]
              exact hBL ⟨j.val, by omega⟩
            · by_cases heq : a + j.val = m₀
              · simp only [heq, lt_irrefl, ↓reduceDIte]
                omega
              · simp only [hlt, heq, ↓reduceDIte]
                have hbr := hBR ⟨a + j.val - (m₀ + 1), by omega⟩
                dsimp only at hbr
                omega
        have hroot_congr {a' b' : ℕ} (c₁ : SliceCfg W a b) (c₂ : SliceCfg W a' b')
            (hL_eq : ∀ m, a' ≤ m → m < b' → c₁.l m = c₂.l m)
            (hR_eq : ∀ m, a' ≤ m → m < b' → c₁.r m = c₂.r m)
            (hW_eq : ∀ m, a' ≤ m → m < b' → c₁.Wint m = c₂.Wint m)
            (hLeaf_eq : ∀ i, a' ≤ i → i ≤ b' → c₁.Wleaf i = c₂.Wleaf i)
            {x y : ℕ} (hx : a' ≤ x) (hxy : x ≤ y) (hy : y ≤ b') (u : W) :
            intervalRootInd (K := K) c₁.l c₁.r c₁.Wint c₁.Wleaf x y u =
              intervalRootInd c₂.l c₂.r c₂.Wint c₂.Wleaf x y u := by
          unfold intervalRootInd
          by_cases hxy' : x = y
          · subst hxy'
            simp only [↓reduceIte, hLeaf_eq x hx hy]
          · simp only [hxy', ↓reduceIte]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm' := Finset.mem_Ico.1 hm
            rw [hL_eq m (by omega) (by omega), hR_eq m (by omega) (by omega),
              hW_eq m (by omega) (by omega)]
        have hnw_congr {a' b' : ℕ} (c₁ : SliceCfg W a b) (c₂ : SliceCfg W a' b')
            (hB₂ : c₂.inBounds)
            (hL_eq : ∀ m, a' ≤ m → m < b' → c₁.l m = c₂.l m)
            (hR_eq : ∀ m, a' ≤ m → m < b' → c₁.r m = c₂.r m)
            (hW_eq : ∀ m, a' ≤ m → m < b' → c₁.Wint m = c₂.Wint m)
            (hLeaf_eq : ∀ i, a' ≤ i → i ≤ b' → c₁.Wleaf i = c₂.Wleaf i) :
            (∏ m ∈ Finset.Ico a' b', intervalNodeWeight β c₁.l c₁.r c₁.Wint c₁.Wleaf m) =
              ∏ m ∈ Finset.Ico a' b', intervalNodeWeight β c₂.l c₂.r c₂.Wint c₂.Wleaf m := by
          refine Finset.prod_congr rfl fun m hm => ?_
          have hm' := Finset.mem_Ico.1 hm
          unfold intervalNodeWeight
          rw [hL_eq m hm'.1 hm'.2, hR_eq m hm'.1 hm'.2, hW_eq m hm'.1 hm'.2]
          have hb := hB₂ ⟨m - a', by omega⟩
          dsimp only at hb
          have hlm_ge : a' ≤ c₂.l m := by simp [SliceCfg.l, hm'.1, hm'.2]
          have hlm_le : c₂.l m ≤ m := by
            simp only [SliceCfg.l, hm'.1, hm'.2, and_self, ↓reduceDIte]; omega
          have hrm_gt : m + 1 ≤ c₂.r m := by
            simp only [SliceCfg.r, hm'.1, hm'.2, and_self, ↓reduceDIte]; omega
          have hrm_le : c₂.r m ≤ b' := by
            simp only [SliceCfg.r, hm'.1, hm'.2, and_self, ↓reduceDIte]
            have := (c₂.rOff ⟨m - a', by omega⟩).isLt; omega
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [hroot_congr c₁ c₂ hL_eq hR_eq hW_eq hLeaf_eq hlm_ge hlm_le (by omega) u,
            hroot_congr c₁ c₂ hL_eq hR_eq hW_eq hLeaf_eq (by omega) hrm_gt hrm_le v]
        have hF_glue (m₀ : ℕ) (hm₀ : m₀ ∈ Finset.Ico a b)
            (cL : SliceCfg W a m₀) (cR : SliceCfg W (m₀ + 1) b) :
            F a b w (glue m₀ hm₀ cL cR) =
              ∑ u : W, ∑ v : W,
                algebraMap K P (β w (b - a + 1) (m₀ - a + 1) u v) *
                  F a m₀ u cL * F (m₀ + 1) b v cR := by
          have hm0 := Finset.mem_Ico.1 hm₀
          dsimp only [F, SliceCfg.weight]
          by_cases hB : cL.inBounds ∧ cR.inBounds
          · obtain ⟨hBL, hBR⟩ := hB
            simp only [(hglue_inBounds m₀ hm₀ cL cR).2 ⟨hBL, hBR⟩, hBL, hBR, ↓reduceIte]
            have hL_l : ∀ m, a ≤ m → m < m₀ → (glue m₀ hm₀ cL cR).l m = cL.l m := fun m h1 h2 => by
              rw [(hglue_lr m₀ hm₀ cL cR m h1 (by omega)).1, ite_eq_left h2]
            have hL_r : ∀ m, a ≤ m → m < m₀ → (glue m₀ hm₀ cL cR).r m = cL.r m := fun m h1 h2 => by
              rw [(hglue_lr m₀ hm₀ cL cR m h1 (by omega)).2, ite_eq_left h2]
            have hL_w : ∀ m, a ≤ m → m < m₀ → (glue m₀ hm₀ cL cR).Wint m = cL.Wint m :=
              fun m h1 h2 => by rw [hglue_wInt m₀ hm₀ cL cR m h1 (by omega), ite_eq_left h2]
            have hL_leaf : ∀ i, a ≤ i → i ≤ m₀ → (glue m₀ hm₀ cL cR).Wleaf i = cL.Wleaf i :=
              fun i h1 h2 => by rw [hglue_wLeaf m₀ hm₀ cL cR i h1 (by omega), ite_eq_left h2]
            have hR_l : ∀ m, m₀ + 1 ≤ m → m < b → (glue m₀ hm₀ cL cR).l m = cR.l m :=
              fun m h1 h2 => by
                rw [(hglue_lr m₀ hm₀ cL cR m (by omega) h2).1, ite_eq_right (by omega),
                  ite_eq_right (by omega)]
            have hR_r : ∀ m, m₀ + 1 ≤ m → m < b → (glue m₀ hm₀ cL cR).r m = cR.r m :=
              fun m h1 h2 => by
                rw [(hglue_lr m₀ hm₀ cL cR m (by omega) h2).2, ite_eq_right (by omega),
                  ite_eq_right (by omega)]
            have hR_w : ∀ m, m₀ + 1 ≤ m → m < b → (glue m₀ hm₀ cL cR).Wint m = cR.Wint m :=
              fun m h1 h2 => by
                rw [hglue_wInt m₀ hm₀ cL cR m (by omega) h2, ite_eq_right (by omega),
                  ite_eq_right (by omega)]
            have hR_leaf : ∀ i, m₀ + 1 ≤ i → i ≤ b → (glue m₀ hm₀ cL cR).Wleaf i = cR.Wleaf i :=
              fun i h1 h2 => by
                rw [hglue_wLeaf m₀ hm₀ cL cR i (by omega) h2, ite_eq_right (by omega)]
            have hroot_ab :
                intervalRootInd (K := K) (glue m₀ hm₀ cL cR).l (glue m₀ hm₀ cL cR).r
                  (glue m₀ hm₀ cL cR).Wint (glue m₀ hm₀ cL cR).Wleaf a b w = 1 := by
              simp only [intervalRootInd, hEq, ↓reduceIte]
              rw [Finset.sum_eq_single m₀]
              · rw [(hglue_lr m₀ hm₀ cL cR m₀ hm0.1 hm0.2).1,
                  (hglue_lr m₀ hm₀ cL cR m₀ hm0.1 hm0.2).2,
                  hglue_wInt m₀ hm₀ cL cR m₀ hm0.1 hm0.2]
                simp
              · intro m hm hne
                have hm' := Finset.mem_Ico.1 hm
                rw [(hglue_lr m₀ hm₀ cL cR m hm'.1 hm'.2).1,
                  (hglue_lr m₀ hm₀ cL cR m hm'.1 hm'.2).2]
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hr_le : cL.r m ≤ m₀ := by
                    simp only [SliceCfg.r, hm'.1, hlt, and_self, ↓reduceDIte]
                    have := (cL.rOff ⟨m - a, by omega⟩).isLt; omega
                  simp [hlt, show cL.r m ≠ b by omega]
                · have hl_ge : m₀ + 1 ≤ cR.l m := by
                    simp only [SliceCfg.l, show m₀ + 1 ≤ m by omega, hm'.2, and_self, ↓reduceDIte]
                    omega
                  simp [show ¬(m < m₀) by omega, hne, show cR.l m ≠ a by omega]
              · intro h; exact absurd hm₀ h
            have hIco_split : Finset.Ico a b =
                insert m₀ (Finset.Ico a m₀ ∪ Finset.Ico (m₀ + 1) b) := by
              ext m; simp only [mem_Ico, mem_insert, mem_union]; omega
            have hm0_not : m₀ ∉ Finset.Ico a m₀ ∪ Finset.Ico (m₀ + 1) b := by
              simp only [mem_union, mem_Ico]; omega
            have hdisj_Ico : Disjoint (Finset.Ico a m₀) (Finset.Ico (m₀ + 1) b) := by
              rw [Finset.disjoint_left]; intro m h1 h2
              simp only [mem_Ico] at h1 h2; omega
            have hIcc_split : Finset.Icc a b = Finset.Icc a m₀ ∪ Finset.Icc (m₀ + 1) b := by
              ext i; simp only [mem_Icc, mem_union]; omega
            have hdisj_Icc : Disjoint (Finset.Icc a m₀) (Finset.Icc (m₀ + 1) b) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              simp only [mem_Icc] at h1 h2; omega
            have hnw_m0 : intervalNodeWeight β (glue m₀ hm₀ cL cR).l (glue m₀ hm₀ cL cR).r
                (glue m₀ hm₀ cL cR).Wint (glue m₀ hm₀ cL cR).Wleaf m₀ =
                ∑ u : W, ∑ v : W,
                  β w (b - a + 1) (m₀ - a + 1) u v *
                    intervalRootInd cL.l cL.r cL.Wint cL.Wleaf a m₀ u *
                    intervalRootInd cR.l cR.r cR.Wint cR.Wleaf (m₀ + 1) b v := by
              unfold intervalNodeWeight
              rw [(hglue_lr m₀ hm₀ cL cR m₀ hm0.1 hm0.2).1,
                (hglue_lr m₀ hm₀ cL cR m₀ hm0.1 hm0.2).2,
                hglue_wInt m₀ hm₀ cL cR m₀ hm0.1 hm0.2]
              simp only [lt_irrefl, ↓reduceIte]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              rw [hroot_congr (glue m₀ hm₀ cL cR) cL hL_l hL_r hL_w hL_leaf le_rfl hm0.1 le_rfl u,
                hroot_congr (glue m₀ hm₀ cL cR) cR hR_l hR_r hR_w hR_leaf le_rfl (by omega)
                  le_rfl v]
            have hnw_left := hnw_congr (glue m₀ hm₀ cL cR) cL hBL hL_l hL_r hL_w hL_leaf
            have hnw_right := hnw_congr (glue m₀ hm₀ cL cR) cR hBR hR_l hR_r hR_w hR_leaf
            have hleaf_L : (∏ i ∈ Finset.Icc a m₀, H ((glue m₀ hm₀ cL cR).Wleaf i) 1) =
                ∏ i ∈ Finset.Icc a m₀, H (cL.Wleaf i) 1 :=
              Finset.prod_congr rfl fun i hi => by
                have hi' := Finset.mem_Icc.1 hi
                rw [hL_leaf i hi'.1 hi'.2]
            have hleaf_R : (∏ i ∈ Finset.Icc (m₀ + 1) b, H ((glue m₀ hm₀ cL cR).Wleaf i) 1) =
                ∏ i ∈ Finset.Icc (m₀ + 1) b, H (cR.Wleaf i) 1 :=
              Finset.prod_congr rfl fun i hi => by
                have hi' := Finset.mem_Icc.1 hi
                rw [hR_leaf i hi'.1 hi'.2]
            rw [hroot_ab, one_mul, hIco_split, Finset.prod_insert hm0_not,
              Finset.prod_union hdisj_Ico, hnw_m0, hnw_left, hnw_right,
              hIcc_split, Finset.prod_union hdisj_Icc, hleaf_L, hleaf_R]
            simp only [Finset.sum_mul, map_sum, map_mul]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            ring
          · rw [ite_eq_right_iff.2 fun h => absurd ((hglue_inBounds m₀ hm₀ cL cR).1 h) hB]
            by_cases hBL : cL.inBounds
            · have hBR : ¬cR.inBounds := fun h => hB ⟨hBL, h⟩
              simp [hBL, hBR]
            · simp [hBL]
        have hF_sum_eq :
            (∑ m₀ ∈ Finset.Ico a b,
              ∑ p : SliceCfg W a m₀ × SliceCfg W (m₀ + 1) b,
                ∑ u : W, ∑ v : W,
                  algebraMap K P (β w (b - a + 1) (m₀ - a + 1) u v) *
                    F a m₀ u p.1 * F (m₀ + 1) b v p.2) =
            ∑ x : Σ m₀ : Finset.Ico a b, SliceCfg W a m₀.val × SliceCfg W (m₀.val + 1) b,
              F a b w (glue x.1.val x.1.property x.2.1 x.2.2) := by
          rw [Fintype.sum_sigma, ← Finset.sum_attach (Finset.Ico a b)]
          refine Finset.sum_congr rfl fun m₀ _ => Finset.sum_congr rfl fun p _ =>
            (hF_glue m₀.val m₀.property p.1 p.2).symm
        rw [hF_sum_eq]
        let Sgood : Finset (SliceCfg W a b) := Finset.univ.filter Good
        let Tgood : Finset
            (Σ m₀ : Finset.Ico a b, SliceCfg W a m₀.val × SliceCfg W (m₀.val + 1) b) :=
          Finset.univ.filter fun x => Good (glue x.1.val x.1.property x.2.1 x.2.2)
        rw [← Finset.sum_subset (Finset.subset_univ Sgood) (fun c _ hnc =>
              hterm_zero_of_not_good c (by simpa [Sgood] using hnc)),
            ← Finset.sum_subset (Finset.subset_univ Tgood) (fun x _ hnx =>
              hterm_zero_of_not_good _ (by simpa [Tgood] using hnx))]
        symm
        refine Finset.sum_bij (fun x _ =>
          glue x.1.val x.1.property x.2.1 x.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro x hx; simpa [Sgood, Tgood] using hx
        · intro ⟨⟨m₁, hm₁⟩, cL₁, cR₁⟩ hx₁ ⟨⟨m₂, hm₂⟩, cL₂, cR₂⟩ hx₂ heq
          have hG₁ : Good (glue m₁ hm₁ cL₁ cR₁) := by simpa [Tgood] using hx₁
          have hm₁_root : (glue m₁ hm₁ cL₁ cR₁).l m₁ = a ∧ (glue m₁ hm₁ cL₁ cR₁).r m₁ = b ∧
              (glue m₁ hm₁ cL₁ cR₁).Wint m₁ = w := by
            have h1 := Finset.mem_Ico.1 hm₁
            rw [(hglue_lr m₁ hm₁ cL₁ cR₁ m₁ h1.1 h1.2).1,
              (hglue_lr m₁ hm₁ cL₁ cR₁ m₁ h1.1 h1.2).2,
              hglue_wInt m₁ hm₁ cL₁ cR₁ m₁ h1.1 h1.2]
            simp
          have hm₂_root : (glue m₁ hm₁ cL₁ cR₁).l m₂ = a ∧ (glue m₁ hm₁ cL₁ cR₁).r m₂ = b ∧
              (glue m₁ hm₁ cL₁ cR₁).Wint m₂ = w := by
            rw [heq]
            have h2 := Finset.mem_Ico.1 hm₂
            rw [(hglue_lr m₂ hm₂ cL₂ cR₂ m₂ h2.1 h2.2).1,
              (hglue_lr m₂ hm₂ cL₂ cR₂ m₂ h2.1 h2.2).2,
              hglue_wInt m₂ hm₂ cL₂ cR₂ m₂ h2.1 h2.2]
            simp
          obtain ⟨mStar, -, huniq⟩ := hgood_decomp _ hG₁
          have hmEq : m₁ = m₂ :=
            (huniq m₁ ⟨hm₁, hm₁_root⟩).trans (huniq m₂ ⟨hm₂, hm₂_root⟩).symm
          subst hmEq
          congr 1
          dsimp only at *
          have hlEq := congrArg SliceCfg.lOff heq
          have hrEq := congrArg SliceCfg.rOff heq
          have hwIEq := congrArg SliceCfg.wInt heq
          have hwLEq := congrArg SliceCfg.wLeaf heq
          have hm1 := Finset.mem_Ico.1 hm₁
          refine Prod.ext ?_ ?_
          · refine SliceCfg.ext ?_ ?_ ?_ ?_
            · funext j; ext
              have := congrArg Fin.val (congrFun hlEq ⟨j.val, by omega⟩)
              simpa [glue, glueOff, show a + j.val < m₁ by omega] using this
            · funext j; ext
              have := congrArg Fin.val (congrFun hrEq ⟨j.val, by omega⟩)
              simpa [glue, glueOff, show a + j.val < m₁ by omega] using this
            · funext j
              have := congrFun hwIEq ⟨j.val, by omega⟩
              simpa [glue, show a + j.val < m₁ by omega] using this
            · funext i
              have := congrFun hwLEq ⟨i.val, by omega⟩
              simpa [glue, show a + i.val ≤ m₁ by omega] using this
          · have hR_idx (j : Fin (b - (m₁ + 1))) :
                ¬(a + (m₁ + 1 - a + j.val) < m₁) ∧ ¬(a + (m₁ + 1 - a + j.val) = m₁) ∧
                  (⟨a + (m₁ + 1 - a + j.val) - (m₁ + 1), by omega⟩ : Fin (b - (m₁ + 1))) = j :=
              ⟨by omega, by omega, Fin.ext (by dsimp only; omega)⟩
            refine SliceCfg.ext ?_ ?_ ?_ ?_
            · funext j; ext
              obtain ⟨hnot1, hnot2, hsub⟩ := hR_idx j
              have := congrArg Fin.val (congrFun hlEq ⟨m₁ + 1 - a + j.val, by omega⟩)
              simp only [glue, glueOff, hnot1, hnot2, ↓reduceDIte, hsub] at this
              dsimp only; omega
            · funext j; ext
              obtain ⟨hnot1, hnot2, hsub⟩ := hR_idx j
              have := congrArg Fin.val (congrFun hrEq ⟨m₁ + 1 - a + j.val, by omega⟩)
              simp only [glue, glueOff, hnot1, hnot2, ↓reduceDIte, hsub] at this
              dsimp only; omega
            · funext j
              obtain ⟨hnot1, hnot2, hsub⟩ := hR_idx j
              have := congrFun hwIEq ⟨m₁ + 1 - a + j.val, by omega⟩
              simpa only [glue, hnot1, hnot2, ↓reduceDIte, hsub] using this
            · funext i
              have := congrFun hwLEq ⟨m₁ + 1 - a + i.val, by omega⟩
              have hnot : ¬(a + (m₁ + 1 - a + i.val) ≤ m₁) := by omega
              have hsub : (⟨a + (m₁ + 1 - a + i.val) - (m₁ + 1), by omega⟩ :
                  Fin (b - (m₁ + 1) + 1)) = i := Fin.ext (by dsimp only; omega)
              simpa only [glue, hnot, ↓reduceDIte, hsub] using this
        · intro c hc
          have hG : Good c := by simpa [Sgood] using hc
          rcases hG with ⟨hB, ⟨m₀, hm₀, hlm₀, hrm₀, hwm₀⟩, hL, hR⟩
          have hGc : Good c := ⟨hB, ⟨m₀, hm₀, hlm₀, hrm₀, hwm₀⟩, hL, hR⟩
          have hm0 := Finset.mem_Ico.1 hm₀
          have hbounds : ∀ m, a ≤ m → m < b → c.l m ≤ m ∧ m < c.r m := fun m h1 h2 => by
            have hb := hB ⟨m - a, by omega⟩
            dsimp only at hb
            simp only [SliceCfg.l, SliceCfg.r, h1, h2, and_self, ↓reduceDIte]
            omega
          have hdec := interval_split_unique_decomp c.l c.r (b - a) a b rfl hab' hbounds
            (fun m h1 h2 => hL m (Finset.mem_Ico.2 ⟨h1, h2⟩))
            (fun m h1 h2 => hR m (Finset.mem_Ico.2 ⟨h1, h2⟩))
            m₀ hm0.1 hm0.2 hlm₀ hrm₀
          let cL : SliceCfg W a m₀ :=
            { lOff := fun j => ⟨(c.lOff ⟨j.val, by omega⟩).val, by
                have hlt := (hB ⟨j.val, by omega⟩).1
                dsimp only at hlt
                omega⟩
              rOff := fun j => ⟨(c.rOff ⟨j.val, by omega⟩).val, by
                have h2 := (hdec.2.1 (a + j.val) (by omega) (by omega)).2
                simp only [SliceCfg.r, show a ≤ a + j.val by omega, show a + j.val < b by omega,
                  and_self, ↓reduceDIte, Nat.add_sub_cancel_left] at h2
                omega⟩
              wInt := fun j => c.wInt ⟨j.val, by omega⟩
              wLeaf := fun i => c.wLeaf ⟨i.val, by omega⟩ }
          let cR : SliceCfg W (m₀ + 1) b :=
            { lOff := fun j => ⟨(c.lOff ⟨m₀ + 1 - a + j.val, by omega⟩).val - (m₀ + 1 - a), by
                have := (c.lOff ⟨m₀ + 1 - a + j.val, by omega⟩).isLt; omega⟩
              rOff := fun j => ⟨(c.rOff ⟨m₀ + 1 - a + j.val, by omega⟩).val - (m₀ + 1 - a), by
                have := (c.rOff ⟨m₀ + 1 - a + j.val, by omega⟩).isLt; omega⟩
              wInt := fun j => c.wInt ⟨m₀ + 1 - a + j.val, by omega⟩
              wLeaf := fun i => c.wLeaf ⟨m₀ + 1 - a + i.val, by omega⟩ }
          have hglueOff_eq (mid : Fin (b - a + 1)) (f : Fin (b - a) → Fin (b - a + 1))
              (fL : Fin (m₀ - a) → Fin (m₀ - a + 1))
              (fR : Fin (b - (m₀ + 1)) → Fin (b - (m₀ + 1) + 1))
              (hfL : ∀ j : Fin (m₀ - a), (fL j).val = (f ⟨j.val, by omega⟩).val)
              (hmid : mid.val = (f ⟨m₀ - a, by omega⟩).val)
              (hfR : ∀ j : Fin (b - (m₀ + 1)),
                (m₀ + 1 - a) + (fR j).val = (f ⟨m₀ + 1 - a + j.val, by omega⟩).val) :
              glueOff m₀ hm₀ mid fL fR = f := by
            funext j; ext
            dsimp only [glueOff]
            by_cases hlt : a + j.val < m₀
            · simp only [hlt, ↓reduceDIte, hfL]
            · by_cases heq : a + j.val = m₀
              · simp only [heq, lt_irrefl, ↓reduceDIte, hmid]
                exact congrArg (fun x => (f x).val) (Fin.ext (by dsimp only; omega))
              · simp only [hlt, heq, ↓reduceDIte, hfR]
                exact congrArg (fun x => (f x).val) (Fin.ext (by dsimp only; omega))
          have hR_lOff_ge (j : Fin (b - (m₀ + 1))) (hj : m₀ + 1 - a + j.val < b - a) :
              m₀ + 1 - a ≤ (c.lOff ⟨m₀ + 1 - a + j.val, hj⟩).val := by
            have h1 := (hdec.2.2 (m₀ + 1 + j.val) (by omega) (by have := j.isLt; omega)).1
            simp only [SliceCfg.l, show a ≤ m₀ + 1 + j.val by omega,
              show m₀ + 1 + j.val < b by have := j.isLt; omega, and_self, ↓reduceDIte] at h1
            have hfin : (⟨m₀ + 1 + j.val - a, by have := j.isLt; omega⟩ : Fin (b - a)) =
                ⟨m₀ + 1 - a + j.val, hj⟩ := Fin.ext (by dsimp only; omega)
            rw [hfin] at h1
            omega
          have hglue_eq : glue m₀ hm₀ cL cR = c := by
            refine SliceCfg.ext ?_ ?_ ?_ ?_
            · refine hglueOff_eq ⟨0, by omega⟩ c.lOff cL.lOff cR.lOff
                (fun _ => rfl) ?_ (fun j => ?_)
              · simp only [SliceCfg.l, hm0.1, hm0.2, and_self, ↓reduceDIte] at hlm₀
                dsimp only; omega
              · have := hR_lOff_ge j (by omega); dsimp only [cR]; omega
            · refine hglueOff_eq ⟨b - a, by omega⟩ c.rOff cL.rOff cR.rOff
                (fun _ => rfl) ?_ (fun j => ?_)
              · simp only [SliceCfg.r, hm0.1, hm0.2, and_self, ↓reduceDIte] at hrm₀
                dsimp only; omega
              · have := hR_lOff_ge j (by omega)
                have := (hB ⟨m₀ + 1 - a + j.val, by omega⟩).2
                dsimp only [cR] at *; omega
            · funext j
              dsimp only [glue, cL, cR]
              by_cases hlt : a + j.val < m₀
              · simp [hlt]
              · by_cases heq : a + j.val = m₀
                · simp only [heq, lt_irrefl, ↓reduceDIte]
                  simp only [SliceCfg.Wint, hm0.1, hm0.2, and_self, ↓reduceDIte] at hwm₀
                  have hfin : (⟨m₀ - a, by omega⟩ : Fin (b - a)) = j :=
                    Fin.ext (by dsimp only; omega)
                  rw [hfin] at hwm₀; exact hwm₀.symm
                · simp only [hlt, heq, ↓reduceDIte]
                  have hfin : (⟨m₀ + 1 - a + (a + j.val - (m₀ + 1)), by omega⟩ :
                      Fin (b - a)) = j := Fin.ext (by dsimp only; omega)
                  rw [hfin]
            · funext i
              dsimp only [glue, cL, cR]
              by_cases hle : a + i.val ≤ m₀
              · simp [hle]
              · simp only [hle, ↓reduceDIte]
                have hfin : (⟨m₀ + 1 - a + (a + i.val - (m₀ + 1)), by omega⟩ :
                    Fin (b - a + 1)) = i := Fin.ext (by dsimp only; omega)
                rw [hfin]
          refine ⟨⟨⟨m₀, hm₀⟩, cL, cR⟩, ?_, hglue_eq⟩
          simpa [Tgood, hglue_eq] using hGc
      rw [hsplit_sum]
      have hfactor (m₀ : ℕ) (hm₀ : m₀ ∈ Finset.Ico a b) :
          (∑ p : SliceCfg W a m₀ × SliceCfg W (m₀ + 1) b,
            ∑ u : W, ∑ v : W,
              algebraMap K P (β w (b - a + 1) (m₀ - a + 1) u v) *
                F a m₀ u p.1 * F (m₀ + 1) b v p.2) =
          ∑ u : W, ∑ v : W,
            algebraMap K P (β w (b - a + 1) (m₀ - a + 1) u v) *
              H u (m₀ - a + 1) * H v (b - m₀) := by
        have hm0 := Finset.mem_Ico.1 hm₀
        have hihL (u : W) : ∑ c : SliceCfg W a m₀, F a m₀ u c = H u (m₀ - a + 1) :=
          ih (m₀ - a) (by omega) a m₀ rfl hm0.1 u
        have hihR (v : W) : ∑ c : SliceCfg W (m₀ + 1) b, F (m₀ + 1) b v c = H v (b - m₀) := by
          have h := ih (b - (m₀ + 1)) (by omega) (m₀ + 1) b rfl (by omega) v
          rwa [show b - (m₀ + 1) + 1 = b - m₀ by omega] at h
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Fintype.sum_prod_type]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hihL u, hihR v]
      rw [Finset.sum_congr rfl hfactor, hrec w (by omega)]
      refine Finset.sum_bij (fun m₀ _ => m₀ - a + 1) ?_ ?_ ?_ ?_
      · intro m₀ hm₀; simp only [mem_Ico] at hm₀ ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [mem_Ico] at hm₁ hm₂; omega
      · intro k hk; simp only [mem_Ico] at hk
        exact ⟨a + k - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro m₀ hm₀
        have hm0 := Finset.mem_Ico.1 hm₀
        have hsub : b - a + 1 - (m₀ - a + 1) = b - m₀ := by omega
        rw [hsub]

end ParseTreeSlice

end Cslib.Circuits.Arithmetic
