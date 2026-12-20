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
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Intervals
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

## Implementation notes

Proofs work with the `ℕ`-indexed functions `SliceCfg.l`, `SliceCfg.r`, `SliceCfg.Wint` and
`SliceCfg.Wleaf` rather than the `Fin`-offset fields: `SliceCfg.ofFun` builds a configuration
from such functions and `SliceCfg.Agrees` records agreement on a sub-interval. The main identity
expands the root indicator over root splits `m₀`. By `splits_of_intervalTreeWeight_ne_zero`, nonzero
contributions at root split `m₀` come from configurations split at `m₀` (`SliceCfg.SplitsAt`),
and those split configurations are in bijection via `SliceCfg.glue` with pairs of child
configurations on `[a, m₀]` and `[m₀ + 1, b]`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset

section ParseTreeSlice

variable {K : Type*} [CommRing K]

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

/-- The root indicator on `[x, y]` only reads splits in `[x, y)` and the leaf `x`. -/
private theorem intervalRootInd_congr {W : Type*} [DecidableEq W]
    {l r l' r' : ℕ → ℕ} {Wint Wleaf Wint' Wleaf' : ℕ → W} {x y : ℕ} (u : W)
    (hl : Set.EqOn l l' (Set.Ico x y)) (hr : Set.EqOn r r' (Set.Ico x y))
    (hw : Set.EqOn Wint Wint' (Set.Ico x y)) (hleaf : Wleaf x = Wleaf' x) :
    intervalRootInd (K := K) l r Wint Wleaf x y u = intervalRootInd l' r' Wint' Wleaf' x y u := by
  unfold intervalRootInd
  rw [hleaf, Finset.sum_congr rfl fun k hk => by
    rw [hl (mem_Ico.1 hk), hr (mem_Ico.1 hk), hw (mem_Ico.1 hk)]]

/-- Node weights at `m ∈ [lo, hi)` only read the data on `[lo, hi]` when `l m` and `r m` lie in
`[lo, hi]`. -/
private theorem intervalNodeWeight_congr {W : Type*} [Fintype W] [DecidableEq W]
    (β : W → ℕ → ℕ → W → W → K) {l r l' r' : ℕ → ℕ} {Wint Wleaf Wint' Wleaf' : ℕ → W}
    {lo hi m : ℕ} (hl : Set.EqOn l l' (Set.Ico lo hi)) (hr : Set.EqOn r r' (Set.Ico lo hi))
    (hw : Set.EqOn Wint Wint' (Set.Ico lo hi)) (hleaf : Set.EqOn Wleaf Wleaf' (Set.Icc lo hi))
    (hm : m ∈ Set.Ico lo hi) (hlm : l m ∈ Set.Icc lo hi) (hrm : r m ≤ hi) :
    intervalNodeWeight β l r Wint Wleaf m = intervalNodeWeight β l' r' Wint' Wleaf' m := by
  have hL := Set.Ico_subset_Ico hlm.1 hm.2.le
  have hR := Set.Ico_subset_Ico (by grind : lo ≤ m + 1) hrm
  simp only [intervalNodeWeight, ← hl hm, ← hr hm, ← hw hm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    rw [intervalRootInd_congr u (hl.mono hL) (hr.mono hL) (hw.mono hL) (hleaf hlm),
      intervalRootInd_congr v (hl.mono hR) (hr.mono hR) (hw.mono hR) (hleaf (by grind))]

/-- Weight of an interval parse tree on `[a, b]` without its root indicator: the node-weight and
leaf-value products when every split of `[a, b)` is in bounds, and zero otherwise. -/
private noncomputable def intervalTreeWeight {W : Type*} [Fintype W] [DecidableEq W]
    {P : Type*} [CommRing P] [Algebra K P]
    (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K) (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W)
    (a b : ℕ) : P :=
  open scoped Classical in
  if ∀ m, a ≤ m → m < b → l m ≤ m ∧ m < r m then
    algebraMap K P (∏ m ∈ Finset.Ico a b, intervalNodeWeight β l r Wint Wleaf m) *
      ∏ i ∈ Finset.Icc a b, H (Wleaf i) 1
  else 0

section TreeWeight

variable {W : Type*} [Fintype W] [DecidableEq W] {P : Type*} [CommRing P] [Algebra K P]
  (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K)

/-- The tree weight on `[a, b]` only reads the data on `[a, b]` when endpoints stay in `[a, b]`. -/
private theorem intervalTreeWeight_congr {l r l' r' : ℕ → ℕ} {Wint Wleaf Wint' Wleaf' : ℕ → W}
    {a b : ℕ} (hl : Set.EqOn l l' (Set.Ico a b)) (hr : Set.EqOn r r' (Set.Ico a b))
    (hw : Set.EqOn Wint Wint' (Set.Ico a b)) (hleaf : Set.EqOn Wleaf Wleaf' (Set.Icc a b))
    (hbd : ∀ m ∈ Set.Ico a b, l m ∈ Set.Icc a b ∧ r m ≤ b) :
    intervalTreeWeight H β l r Wint Wleaf a b = intervalTreeWeight H β l' r' Wint' Wleaf' a b := by
  have hB : (∀ m, a ≤ m → m < b → l m ≤ m ∧ m < r m) ↔
      ∀ m, a ≤ m → m < b → l' m ≤ m ∧ m < r' m :=
    forall_congr' fun m => imp_congr_right fun h1 => imp_congr_right fun h2 => by
      rw [hl ⟨h1, h2⟩, hr ⟨h1, h2⟩]
  simp only [intervalTreeWeight, hB,
    Finset.prod_congr rfl fun m hm => intervalNodeWeight_congr β hl hr hw hleaf (mem_Ico.1 hm)
      (hbd m (mem_Ico.1 hm)).1 (hbd m (mem_Ico.1 hm)).2,
    Finset.prod_congr rfl fun i hi => congrArg (H · 1) (hleaf (mem_Icc.1 hi))]

/-- Factorisation of a tree weight at a root split `m₀` spanning `[a, b]`. -/
private theorem intervalTreeWeight_eq_sum_of_root {l r : ℕ → ℕ} {Wint Wleaf : ℕ → W}
    {a b m₀ : ℕ} {w : W} (hm₀ : m₀ ∈ Ico a b) (hl : l m₀ = a) (hr : r m₀ = b)
    (hw : Wint m₀ = w) :
    intervalTreeWeight H β l r Wint Wleaf a b =
      ∑ u : W, ∑ v : W, algebraMap K P (β w (b - a + 1) (m₀ - a + 1) u v) *
        (algebraMap K P (intervalRootInd l r Wint Wleaf a m₀ u) *
          intervalTreeWeight H β l r Wint Wleaf a m₀) *
        (algebraMap K P (intervalRootInd l r Wint Wleaf (m₀ + 1) b v) *
          intervalTreeWeight H β l r Wint Wleaf (m₀ + 1) b) := by
  obtain ⟨h1, h2⟩ := mem_Ico.1 hm₀
  have hB : (∀ m, a ≤ m → m < b → l m ≤ m ∧ m < r m) ↔
      (∀ m, a ≤ m → m < m₀ → l m ≤ m ∧ m < r m) ∧
        ∀ m, m₀ + 1 ≤ m → m < b → l m ≤ m ∧ m < r m := by grind
  unfold intervalTreeWeight
  rw [← Finset.prod_Ico_consecutive _ h1 h2.le, Finset.prod_eq_prod_Ico_succ_bot h2,
    ← Finset.Ico_add_one_right_eq_Icc a b,
    ← Finset.prod_Ico_consecutive _ (show a ≤ m₀ + 1 by omega) (show m₀ + 1 ≤ b + 1 by omega),
    Finset.Ico_add_one_right_eq_Icc, Finset.Ico_add_one_right_eq_Icc]
  simp only [intervalNodeWeight, hl, hr, hw, hB, ite_and]
  split_ifs <;> simp only [map_mul, map_sum, mul_zero, zero_mul, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- If the tree weight on `[a, b]` is nonzero and the split `m₀` spans `[a, b]`, then every split
of `[a, m₀)` has endpoints `≤ m₀` and every split of `(m₀, b)` has endpoints `> m₀`. -/
private theorem splits_of_intervalTreeWeight_ne_zero {l r : ℕ → ℕ} {Wint Wleaf : ℕ → W}
    {a b m₀ : ℕ} (h : intervalTreeWeight H β l r Wint Wleaf a b ≠ 0) (hm₀ : m₀ ∈ Ico a b)
    (hl : l m₀ = a) (hr : r m₀ = b) :
    ∀ m, a ≤ m → m < b → (a ≤ l m ∧ r m ≤ b) ∧ (m < m₀ → l m ≤ m₀ ∧ r m ≤ m₀) ∧
      (m₀ < m → m₀ < l m ∧ m₀ < r m) := by
  induction hlen : b - a using Nat.strongRecOn generalizing a b m₀ with | ind len ih =>
  intro m h1 h2
  obtain ⟨ha, hb⟩ := mem_Ico.1 hm₀
  have hB : l m ≤ m ∧ m < r m := Classical.byContradiction fun h0 =>
    h (ite_eq_right_iff.mpr fun h' => absurd (h' m h1 h2) h0)
  rw [intervalTreeWeight_eq_sum_of_root H β hm₀ hl hr rfl] at h
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hsub {x y : ℕ} {z : W} (hlen' : y - x < len) (hx : x ≤ m) (hy : m < y)
      (hroot : intervalRootInd (K := K) l r Wint Wleaf x y z ≠ 0)
      (htree : intervalTreeWeight H β l r Wint Wleaf x y ≠ 0) : x ≤ l m ∧ r m ≤ y := by
    rw [intervalRootInd_of_ne _ _ _ _ (by omega)] at hroot
    obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hroot
    split_ifs at hkne with hk'
    exacts [(ih (y - x) hlen' htree hk hk'.1 hk'.2.1 rfl m hx hy).1, absurd rfl hkne]
  have hL : m < m₀ → a ≤ l m ∧ r m ≤ m₀ := fun hlt =>
    hsub (z := u) (by omega) h1 hlt (fun h0 => hv (by simp [h0])) (fun h0 => hv (by simp [h0]))
  have hR : m₀ < m → m₀ + 1 ≤ l m ∧ r m ≤ b := fun hgt =>
    hsub (z := v) (by omega) hgt h2 (fun h0 => hv (by simp [h0])) (fun h0 => hv (by simp [h0]))
  grind

end TreeWeight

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

namespace SliceCfg

variable {W : Type*} {a b : ℕ}

/-- Induced endpoints of splits in `[a, b)` lie in `[a, b]`. -/
private theorem l_r_mem (c : SliceCfg W a b) {m : ℕ} (hm : m ∈ Set.Ico a b) :
    c.l m ∈ Set.Icc a b ∧ c.r m ∈ Set.Icc a b := by
  grind [SliceCfg.l, SliceCfg.r]

/-- `inBounds` stated through the induced endpoint functions. -/
private theorem inBounds_iff (c : SliceCfg W a b) :
    c.inBounds ↔ ∀ m, a ≤ m → m < b → c.l m ≤ m ∧ m < c.r m :=
  ⟨fun h m h1 h2 => by grind [h ⟨m - a, by omega⟩, SliceCfg.l, SliceCfg.r],
   fun h j => by grind [h (a + j) (by omega) (by omega), SliceCfg.l, SliceCfg.r]⟩

/-- The slice configuration on `[a, b]` reading endpoints and labels from `ℕ`-indexed data, with
endpoints clamped into `[a, b]`. -/
private def ofFun (a b : ℕ) (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W) : SliceCfg W a b where
  lOff j := ⟨min (l (a + j) - a) (b - a), by omega⟩
  rOff j := ⟨min (r (a + j) - a) (b - a), by omega⟩
  wInt j := Wint (a + j)
  wLeaf i := Wleaf (a + i)

variable [Nonempty W]

/-- `c` reads `l, r, Wint` on `[lo, hi)` and `Wleaf` on `[lo, hi]` as the given functions. -/
private structure Agrees (c : SliceCfg W a b) (l r : ℕ → ℕ) (Wint Wleaf : ℕ → W)
    (lo hi : ℕ) : Prop where
  l : Set.EqOn c.l l (Set.Ico lo hi)
  r : Set.EqOn c.r r (Set.Ico lo hi)
  wint : Set.EqOn c.Wint Wint (Set.Ico lo hi)
  wleaf : Set.EqOn c.Wleaf Wleaf (Set.Icc lo hi)

private theorem Agrees.trans {a' b' : ℕ} {c : SliceCfg W a b} {c' : SliceCfg W a' b'}
    {l r : ℕ → ℕ} {Wint Wleaf : ℕ → W} {lo hi : ℕ}
    (h : c.Agrees c'.l c'.r c'.Wint c'.Wleaf lo hi) (h' : c'.Agrees l r Wint Wleaf lo hi) :
    c.Agrees l r Wint Wleaf lo hi :=
  ⟨h.l.trans h'.l, h.r.trans h'.r, h.wint.trans h'.wint, h.wleaf.trans h'.wleaf⟩

private theorem Agrees.symm {a' b' : ℕ} {c : SliceCfg W a b} {c' : SliceCfg W a' b'}
    {lo hi : ℕ} (h : c.Agrees c'.l c'.r c'.Wint c'.Wleaf lo hi) :
    c'.Agrees c.l c.r c.Wint c.Wleaf lo hi :=
  ⟨h.l.symm, h.r.symm, h.wint.symm, h.wleaf.symm⟩

/-- A configuration on `[a, b]` is determined by the functions it induces on `[a, b]`. -/
private theorem eq_of_agrees {c c' : SliceCfg W a b} (hab : a ≤ b)
    (h : c.Agrees c'.l c'.r c'.Wint c'.Wleaf a b) : c = c' := by
  ext j
  · grind [SliceCfg.l, h.l (x := a + j) ⟨by omega, by omega⟩]
  · grind [SliceCfg.r, h.r (x := a + j) ⟨by omega, by omega⟩]
  · grind [SliceCfg.Wint, h.wint (x := a + j) ⟨by omega, by omega⟩]
  · grind [SliceCfg.Wleaf, h.wleaf (x := a + j) ⟨by omega, by omega⟩]

/-- `ofFun` induces the given functions wherever their endpoints already lie in `[a, b]`. -/
private theorem agrees_ofFun {l r : ℕ → ℕ} {Wint Wleaf : ℕ → W}
    (hbd : ∀ m ∈ Set.Ico a b, l m ∈ Set.Icc a b ∧ r m ∈ Set.Icc a b) :
    (ofFun a b l r Wint Wleaf).Agrees l r Wint Wleaf a b := by
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
    grind [SliceCfg.l, SliceCfg.r, SliceCfg.Wint, SliceCfg.Wleaf, ofFun]

section Weight

variable [Fintype W] [DecidableEq W] {P : Type*} [CommRing P] [Algebra K P]
  (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K)

/-- The weight of a configuration only reads the functions it induces on `[a, b]`. -/
private theorem weight_eq_of_agrees (u : W) {c : SliceCfg W a b} {l r : ℕ → ℕ}
    {Wint Wleaf : ℕ → W} (hab : a ≤ b) (h : c.Agrees l r Wint Wleaf a b) :
    c.weight H β u = algebraMap K P (intervalRootInd l r Wint Wleaf a b u) *
      intervalTreeWeight H β l r Wint Wleaf a b := by
  rw [← intervalRootInd_congr (K := K) u h.l h.r h.wint (h.wleaf ⟨le_rfl, hab⟩),
    ← intervalTreeWeight_congr H β h.l h.r h.wint h.wleaf fun m hm =>
      ⟨(c.l_r_mem hm).1, (c.l_r_mem hm).2.2⟩]
  simp only [weight, intervalTreeWeight, c.inBounds_iff]
  split_ifs
  exacts [by rw [map_mul, mul_assoc], (mul_zero _).symm]

end Weight

/-- `c` has root `w` at the split `m₀` and every other split stays on its side of `m₀`. -/
private structure SplitsAt (c : SliceCfg W a b) (m₀ : ℕ) (w : W) : Prop where
  root : c.l m₀ = a ∧ c.r m₀ = b ∧ c.Wint m₀ = w
  left : ∀ m, a ≤ m → m < m₀ → c.l m ≤ m₀ ∧ c.r m ≤ m₀
  right : ∀ m, m₀ < m → m < b → m₀ < c.l m ∧ m₀ < c.r m

private theorem agrees_ofFun_left {m₀ : ℕ} {w : W} {c : SliceCfg W a b} (hc : c.SplitsAt m₀ w)
    (hm₀ : m₀ < b) :
    (ofFun a m₀ c.l c.r c.Wint c.Wleaf).Agrees c.l c.r c.Wint c.Wleaf a m₀ :=
  agrees_ofFun fun m hm => by grind [c.l_r_mem (m := m) ⟨hm.1, hm.2.trans hm₀⟩, hc.left m hm.1 hm.2]

private theorem agrees_ofFun_right {m₀ : ℕ} {w : W} {c : SliceCfg W a b} (hc : c.SplitsAt m₀ w)
    (hm₀ : a ≤ m₀) :
    (ofFun (m₀ + 1) b c.l c.r c.Wint c.Wleaf).Agrees c.l c.r c.Wint c.Wleaf (m₀ + 1) b :=
  agrees_ofFun fun m hm => by
    grind [c.l_r_mem (m := m) ⟨(hm₀.trans_lt hm.1).le, hm.2⟩, hc.right m hm.1 hm.2]

/-- Two configurations with the same root split `m₀` agreeing on both sides of `m₀` are equal. -/
private theorem eq_of_splitsAt {m₀ : ℕ} {w : W} {c c' : SliceCfg W a b} (hab : a ≤ b)
    (hc : c.SplitsAt m₀ w) (hc' : c'.SplitsAt m₀ w) (hL : c.Agrees c'.l c'.r c'.Wint c'.Wleaf a m₀)
    (hR : c.Agrees c'.l c'.r c'.Wint c'.Wleaf (m₀ + 1) b) : c = c' := by
  have ⟨hlL, hrL, hwiL, hwlL⟩ := hL
  have ⟨hlR, hrR, hwiR, hwlR⟩ := hR
  refine eq_of_agrees hab ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
    grind [hc.root, hc'.root, Set.EqOn]

/-- The function equal to `f` below `m₀`, to `x` at `m₀` and to `g` above `m₀`. -/
private def pieceAt {α : Type*} (m₀ : ℕ) (f : ℕ → α) (x : α) (g : ℕ → α) (m : ℕ) : α :=
  if m < m₀ then f m else if m = m₀ then x else g m

/-- Glue configurations on `[a, m₀]` and `[m₀ + 1, b]` under a root split `m₀` labelled `w`. -/
private noncomputable def glue (m₀ : ℕ) (w : W) (cL : SliceCfg W a m₀)
    (cR : SliceCfg W (m₀ + 1) b) : SliceCfg W a b :=
  ofFun a b (pieceAt m₀ cL.l a cR.l) (pieceAt m₀ cL.r b cR.r) (pieceAt m₀ cL.Wint w cR.Wint)
    (pieceAt m₀ cL.Wleaf (cL.Wleaf m₀) cR.Wleaf)

/-- A glued configuration is split at `m₀` and agrees with its two halves on their intervals. -/
private theorem glue_spec {m₀ : ℕ} (w : W) (cL : SliceCfg W a m₀) (cR : SliceCfg W (m₀ + 1) b)
    (hm₀ : m₀ ∈ Set.Ico a b) :
    (glue m₀ w cL cR).SplitsAt m₀ w ∧
      (glue m₀ w cL cR).Agrees cL.l cL.r cL.Wint cL.Wleaf a m₀ ∧
      (glue m₀ w cL cR).Agrees cR.l cR.r cR.Wint cR.Wleaf (m₀ + 1) b := by
  obtain ⟨h1, h2⟩ := hm₀
  have hglue : (glue m₀ w cL cR).Agrees _ _ _ _ a b :=
    agrees_ofFun fun m hm => by
      rcases lt_trichotomy m m₀ with hlt | rfl | hgt
      · grind [pieceAt, cL.l_r_mem ⟨hm.1, hlt⟩]
      · grind [pieceAt]
      · grind [pieceAt, cR.l_r_mem ⟨hgt, hm.2⟩]
  have ⟨hl, hr, hwi, hwl⟩ := hglue
  refine ⟨⟨⟨?_, ?_, ?_⟩,
    fun m h₁ h₂ => by grind [pieceAt, Set.EqOn, cL.l_r_mem ⟨h₁, h₂⟩],
    fun m h₁ h₂ => by grind [pieceAt, Set.EqOn, cR.l_r_mem ⟨h₁, h₂⟩]⟩,
    ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩,
    ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩⟩ <;>
    grind [pieceAt, Set.EqOn]

variable [Fintype W] [DecidableEq W] {P : Type*} [CommRing P] [Algebra K P]
  (H : W → ℕ → P) (β : W → ℕ → ℕ → W → W → K)

/-- Summing `intervalTreeWeight` over configurations on `[a, b]` with root `w` at `m₀` equals the
bilinear sum over pairs of child configurations on `[a, m₀]` and `[m₀ + 1, b]`: nonzero
contributions come from configurations satisfying `SplitsAt m₀ w`, which `glue` puts in bijection
with child pairs. -/
private theorem sum_rootAt_eq {m₀ : ℕ} (w : W) (hm₀ : m₀ ∈ Ico a b) :
    (∑ c : SliceCfg W a b, if c.l m₀ = a ∧ c.r m₀ = b ∧ c.Wint m₀ = w then
      intervalTreeWeight H β c.l c.r c.Wint c.Wleaf a b else 0) =
    ∑ p : SliceCfg W a m₀ × SliceCfg W (m₀ + 1) b, ∑ u : W, ∑ v : W,
      algebraMap K P (β w (b - a + 1) (m₀ - a + 1) u v) * p.1.weight H β u * p.2.weight H β v := by
  classical
  obtain ⟨h1, h2⟩ := mem_Ico.1 hm₀
  rw [← Finset.sum_filter_of_ne (p := (·.SplitsAt m₀ w)) fun c _ hc => by
    split_ifs at hc with hroot
    · have hs := splits_of_intervalTreeWeight_ne_zero H β hc hm₀ hroot.1 hroot.2.1
      exact ⟨hroot, fun m h₁ h₂ => (hs m h₁ (h₂.trans h2)).2.1 h₂,
        fun m h₁ h₂ => (hs m (h1.trans h₁.le) h₂).2.2 h₁⟩
    · exact absurd rfl hc]
  refine (Finset.sum_nbij' (fun p => glue m₀ w p.1 p.2)
    (fun c => (ofFun a m₀ c.l c.r c.Wint c.Wleaf, ofFun (m₀ + 1) b c.l c.r c.Wint c.Wleaf))
    (fun p _ => mem_filter.2 ⟨mem_univ _, (glue_spec w p.1 p.2 ⟨h1, h2⟩).1⟩)
    (fun _ _ => mem_univ _) (fun p _ => ?_) (fun c hc => ?_) (fun p _ => ?_)).symm
  · obtain ⟨hg, hL, hR⟩ := glue_spec w p.1 p.2 ⟨h1, h2⟩
    exact Prod.ext (eq_of_agrees h1 ((agrees_ofFun_left hg h2).trans hL))
      (eq_of_agrees h2 ((agrees_ofFun_right hg h1).trans hR))
  · have hc := (mem_filter.1 hc).2
    obtain ⟨hg, hL, hR⟩ := glue_spec w (ofFun a m₀ c.l c.r c.Wint c.Wleaf)
      (ofFun (m₀ + 1) b c.l c.r c.Wint c.Wleaf) ⟨h1, h2⟩
    exact eq_of_splitsAt (h1.trans h2.le) hg hc (hL.trans (agrees_ofFun_left hc h2))
      (hR.trans (agrees_ofFun_right hc h1))
  · obtain ⟨hg, hL, hR⟩ := glue_spec w p.1 p.2 ⟨h1, h2⟩
    simp only [hg.root, and_self, ↓reduceIte,
      intervalTreeWeight_eq_sum_of_root H β hm₀ hg.root.1 hg.root.2.1 hg.root.2.2,
      weight_eq_of_agrees H β _ h1 hL.symm, weight_eq_of_agrees H β _ h2 hR.symm]

end SliceCfg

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
  induction hlen : b - a using Nat.strongRecOn generalizing a b w with | ind len ih => ?_
  subst hlen
  rcases hab.eq_or_lt with rfl | hab'
  · let c₀ : SliceCfg W a a := ⟨fun j => absurd j.isLt (by omega),
      fun j => absurd j.isLt (by omega), fun j => absurd j.isLt (by omega), fun _ => w⟩
    rw [Nat.sub_self, Finset.sum_eq_single c₀ (fun c _ hc => ?_) (by simp)]
    · simp [SliceCfg.weight, SliceCfg.inBounds, intervalRootInd_self, SliceCfg.Wleaf, c₀]
    · have hne : c.wLeaf 0 ≠ w := fun h => hc <| by
        ext j <;> first
          | exact absurd j.isLt (by omega)
          | simpa [show j = 0 from Fin.ext (by omega)] using h
      simp [SliceCfg.weight, intervalRootInd_self, SliceCfg.Wleaf, hne]
  calc ∑ c : SliceCfg W a b, c.weight H β w
      = ∑ m₀ ∈ Ico a b, ∑ c : SliceCfg W a b,
          if c.l m₀ = a ∧ c.r m₀ = b ∧ c.Wint m₀ = w then
            intervalTreeWeight H β c.l c.r c.Wint c.Wleaf a b else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [SliceCfg.weight_eq_of_agrees H β w hab'.le ⟨fun _ _ => rfl, fun _ _ => rfl,
          fun _ _ => rfl, fun _ _ => rfl⟩, intervalRootInd_of_ne _ _ _ _ hab'.ne,
          map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m₀ _ => by split_ifs <;> simp
    _ = ∑ m₀ ∈ Ico a b, ∑ u : W, ∑ v : W,
          algebraMap K P (β w (b - a + 1) (m₀ - a + 1) u v) * H u (m₀ - a + 1) * H v (b - m₀) :=
        Finset.sum_congr rfl fun m₀ hm₀ => by
          obtain ⟨h1, h2⟩ := mem_Ico.1 hm₀
          rw [SliceCfg.sum_rootAt_eq H β w hm₀, show b - m₀ = b - (m₀ + 1) + 1 by omega]
          sum_ring [Fintype.sum_prod_type, fun u => (ih (m₀ - a) (by omega) h1 u rfl).symm,
            fun v => (ih (b - (m₀ + 1)) (by omega) h2 v rfl).symm]
    _ = H w (b - a + 1) := by
        rw [hrec w (by omega)]
        exact Finset.sum_nbij' (· - a + 1) (· + a - 1) (by grind) (by grind) (by grind) (by grind)
          fun m hm => by rw [show b - a + 1 - (m - a + 1) = b - m by grind]

end ParseTreeSlice

end Cslib.Circuits.Arithmetic
