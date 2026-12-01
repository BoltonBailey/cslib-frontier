/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Basic
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Layered

/-!
# Padded rectangular layer view of Batcher's bitonic sorting network

A rectangular `d × L` padded layer view (`flatBitonicSort`) of Batcher's bitonic sorting network
on `Fin (2 ^ d)`, implemented directly by restricting the global comparator network in
`CslibFrontier.Algorithms.Lean.Sort.Bitonic.Layered` to `Fin (2 ^ d)` via
`Cslib.BitonicSort.partner_lt`.

For active stage/sublayer coordinates `(s, sub)` with `sub ≤ s < d`, the merge-level and exponent
pair in `Layered.lean` is `(s + 1, s - sub)`, with direction predicate `dirFn d ascTop`; inactive
coordinates (`s < sub`) act as the identity so every stage has uniform width `L`.

For `d ≤ L` (so that the `d × L` grid contains every active layer), skipping the padded identity
steps yields `Cslib.BitonicSort.cmpRun_schedule` and hence exact equality with
`Cslib.BitonicSort.sort`. The theorem does not assert sorting when `L < d` truncates active layers.

## Main definitions

* `Cslib.BitonicSort.finArityEquiv`: canonical equivalence `Fin (arity d) ≃ Fin (2 ^ d)`.
* `Cslib.BitonicSort.flatBitonicLayer`: layer `(s, sub)` of the `d × L` padded network.
* `Cslib.BitonicSort.flatStageSub`, `Cslib.BitonicSort.flatBitonicStages`,
  `Cslib.BitonicSort.flatBitonicSort`: stage and full `d × L` rectangular padded network.

## Main results

* `Cslib.BitonicSort.flatBitonicSort_eq_bitonicSort`: exact equivalence with
  `Cslib.BitonicSort.sort` for any `d ≤ L`.
* `Cslib.BitonicSort.monotone_flatBitonicSort`: ascending key monotonicity for `d ≤ L`.
* `Cslib.BitonicSort.flatBitonicSort_perm`: multiset preservation of records for `d ≤ L`.
* `Cslib.BitonicSort.flatBitonicSort_of_layers`: sequential 1D layer-index unfolding.
-/

public section

namespace Cslib.BitonicSort

/-- Canonical index equivalence between `Fin (arity d)` and `Fin (2 ^ d)`. -/
@[expose] def finArityEquiv (d : ℕ) : Fin (arity d) ≃ Fin (2 ^ d) :=
  finCongr (arity_eq_two_pow d)

/-- One layer `(s, sub)` of the `d × L` padded bitonic network on `Fin (2 ^ d)`: for active
coordinates `sub ≤ s < d`, restricts the `(s + 1, s - sub)` comparator layer from `Layered.lean`
with direction `dirFn d ascTop` to `Fin (2 ^ d)`; otherwise acts as the identity. -/
@[expose] def flatBitonicLayer {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d s sub : ℕ) (ascTop : Bool) (v : Fin (2 ^ d) → α) : Fin (2 ^ d) → α :=
  if sub ≤ s ∧ s < d then
    let A (w : ℕ) : α := if h : w < 2 ^ d then v ⟨w, h⟩ else v ⟨0, Nat.two_pow_pos d⟩
    fun i => swapLayer (s - sub) (cmpFlag key (dirFn d ascTop) (s + 1) (s - sub) A) A i.val
  else v

/-- Apply sublayers `sub = 0, ..., n - 1` of stage `s`. -/
@[expose] def flatStageSub {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d s : ℕ) (ascTop : Bool) : ℕ → (Fin (2 ^ d) → α) → Fin (2 ^ d) → α
  | 0, v => v
  | n + 1, v => flatBitonicLayer key d s n ascTop (flatStageSub key d s ascTop n v)

/-- Apply stages `s = 0, ..., m - 1` of the `d × L` padded bitonic network. -/
@[expose] def flatBitonicStages {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (ascTop : Bool) : ℕ → (Fin (2 ^ d) → α) → Fin (2 ^ d) → α
  | 0, v => v
  | m + 1, v => flatStageSub key d m ascTop L (flatBitonicStages key d L ascTop m v)

/-- Full `d × L` padded Batcher bitonic sorter on `Fin (2 ^ d)`. Sorting equivalence requires
`d ≤ L` so that all active layers fit in the rectangular grid. -/
@[expose] def flatBitonicSort {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (ascTop : Bool) (v : Fin (2 ^ d) → α) : Fin (2 ^ d) → α :=
  flatBitonicStages key d L ascTop d v

/-- Extend a tuple on `Fin (2 ^ d)` to `ℕ → α` using wire `0` outside `Fin (2 ^ d)`. -/
private def extendFin {α : Type*} {d : ℕ} (v : Fin (2 ^ d) → α) : ℕ → α :=
  fun w => if h : w < 2 ^ d then v ⟨w, h⟩ else v ⟨0, Nat.two_pow_pos d⟩

private theorem flatStageSub_eq_cmpRun {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d s : ℕ) (hs : s < d) (ascTop : Bool) (n : ℕ) (hn : n ≤ s + 1)
    (v : Fin (2 ^ d) → α) (A : ℕ → α) (hA : ∀ w < 2 ^ d, A w = extendFin v w) :
    ∀ w < 2 ^ d,
      extendFin (flatStageSub key d s ascTop n v) w =
        cmpRun key (dirFn d ascTop)
          ((List.range n).map fun sub => (s + 1, s - sub)) A w := by
  induction n with
  | zero =>
    intro w hw
    exact (hA w hw).symm
  | succ n ih =>
    intro w hw
    have hns : n ≤ s := by omega
    have hstep :
        extendFin (flatStageSub key d s ascTop (n + 1) v) w =
          cmpRun key (dirFn d ascTop) [(s + 1, s - n)]
            (extendFin (flatStageSub key d s ascTop n v)) w := by
      simp only [extendFin, flatStageSub, flatBitonicLayer, cmpRun, hns, hs, hw, and_self,
        ↓reduceIte, ↓reduceDIte]
      rfl
    rw [hstep, List.range_succ, List.map_append, List.map_singleton, cmpRun_append]
    exact cmpRun_congr key (fun _ hp => by rw [List.mem_singleton.mp hp]; omega)
      (fun _ _ _ _ => rfl) (ih (by omega)) w hw

private theorem flatStageSub_eq_cmpRun_mergeLayers {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d s : ℕ) (hs : s < d) (ascTop : Bool) (L : ℕ) (hL : s + 1 ≤ L)
    (v : Fin (2 ^ d) → α) (A : ℕ → α) (hA : ∀ w < 2 ^ d, A w = extendFin v w) :
    ∀ w < 2 ^ d,
      extendFin (flatStageSub key d s ascTop L v) w =
        cmpRun key (dirFn d ascTop) (mergeLayers (s + 1) (s + 1)) A w := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases h : s + 1 ≤ L
    · intro w hw
      rw [flatStageSub, flatBitonicLayer, ite_eq_right (by omega)]
      exact ih h w hw
    · have hLs : L = s := by omega
      subst hLs
      have hlist :
          ((List.range (L + 1)).map fun sub => (L + 1, L - sub)) =
            mergeLayers (L + 1) (L + 1) := by
        apply List.ext_getElem
        · simp [mergeLayers]
        · intro i h1 h2
          simp [mergeLayers]
      rw [← hlist]
      exact flatStageSub_eq_cmpRun key d L hs ascTop (L + 1) le_rfl v A hA

private theorem flatBitonicStages_eq_cmpRun {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (ascTop : Bool) (m : ℕ) (hm : m ≤ d) (hL : m ≤ L)
    (v : Fin (2 ^ d) → α) :
    ∀ w < 2 ^ d,
      extendFin (flatBitonicStages key d L ascTop m v) w =
        cmpRun key (dirFn d ascTop) (schedule m) (extendFin v) w := by
  induction m with
  | zero =>
    intro w _
    rfl
  | succ m ih =>
    intro w hw
    rw [flatBitonicStages, schedule_succ, cmpRun_append]
    exact flatStageSub_eq_cmpRun_mergeLayers key d m (by omega) ascTop L hL
      (flatBitonicStages key d L ascTop m v)
      (cmpRun key (dirFn d ascTop) (schedule m) (extendFin v))
      (fun u hu => (ih (by omega) (by omega) u hu).symm) w hw

/-- Equivalence with `Cslib.BitonicSort.sort`: for any `d ≤ L`, the `d × L` padded bitonic network
computes the exact same tuple as `Cslib.BitonicSort.sort`. -/
theorem flatBitonicSort_eq_bitonicSort {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (hL : d ≤ L) (ascTop : Bool) (v : Fin (arity d) → α) :
    flatBitonicSort key d L ascTop (v ∘ (finArityEquiv d).symm) =
      sort key d ascTop v ∘ (finArityEquiv d).symm := by
  funext i
  let v' : Fin (2 ^ d) → α := v ∘ (finArityEquiv d).symm
  have h1 : flatBitonicSort key d L ascTop v' i =
      extendFin (flatBitonicStages key d L ascTop d v') i.val := by
    simp [flatBitonicSort, extendFin, i.isLt]
  rw [h1, flatBitonicStages_eq_cmpRun key d L ascTop d le_rfl hL v' i.val i.isLt]
  have hcomp : extendFin v' ∘ (Fin.val : Fin (arity d) → ℕ) = v := by
    funext j
    have hj : j.val < 2 ^ d := arity_eq_two_pow d ▸ j.isLt
    simp only [Function.comp_apply, extendFin, hj, ↓reduceDIte, v', finArityEquiv, finCongr_symm,
      finCongr_apply]
    congr 1
  have hsch := congrFun (cmpRun_schedule key d ascTop (extendFin v')) ((finArityEquiv d).symm i)
  rw [hcomp] at hsch
  simpa [Function.comp_apply, finArityEquiv] using hsch

/-- The `d × L` padded bitonic network (`d ≤ L`) sorts keys in ascending order. -/
theorem monotone_flatBitonicSort {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (hL : d ≤ L) (v : Fin (2 ^ d) → α) :
    Monotone (key ∘ flatBitonicSort key d L true v) := by
  let v' : Fin (arity d) → α := v ∘ finArityEquiv d
  have hv : v' ∘ (finArityEquiv d).symm = v := by funext i; simp [v']
  rw [← hv, flatBitonicSort_eq_bitonicSort key d L hL true v']
  intro i j hij
  exact monotone_sort key d v'
    (show ((finArityEquiv d).symm i) ≤ (finArityEquiv d).symm j from hij)

/-- The `d × L` padded bitonic network (`d ≤ L`) preserves the multiset of full records. -/
theorem flatBitonicSort_perm {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (hL : d ≤ L) (v : Fin (2 ^ d) → α) :
    (List.ofFn (flatBitonicSort key d L true v)).Perm (List.ofFn v) := by
  let v' : Fin (arity d) → α := v ∘ finArityEquiv d
  have hv : v' ∘ (finArityEquiv d).symm = v := by funext i; simp [v']
  rw [← hv, flatBitonicSort_eq_bitonicSort key d L hL true v']
  have heq : ∀ (f : Fin (arity d) → α),
      List.ofFn (f ∘ (finArityEquiv d).symm) = List.ofFn f := by
    intro f
    apply List.ext_getElem (by simp [arity_eq_two_pow])
    intro i h1 h2
    simp [finArityEquiv]
  rw [heq, heq]
  exact sort_perm key d true v'

/-- Layer-index unfolding: step `ℓ = s * L + sub` (`s < d`, `sub < L`) advances a 1D layer sequence
indexed by `0 .. d * L`. -/
theorem flatBitonicSort_of_layers {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (ascTop : Bool)
    (lay : ℕ → Fin (2 ^ d) → α)
    (hstep : ∀ s < d, ∀ sub < L,
      lay (s * L + sub + 1) = flatBitonicLayer key d s sub ascTop (lay (s * L + sub))) :
    lay (d * L) = flatBitonicSort key d L ascTop (lay 0) := by
  have hsub : ∀ s < d, ∀ n ≤ L,
      lay (s * L + n) = flatStageSub key d s ascTop n (lay (s * L)) := by
    intro s hs n hn
    induction n with
    | zero => simp [flatStageSub]
    | succ n ih =>
      rw [flatStageSub, ← ih (Nat.le_of_succ_le hn), ← Nat.add_assoc, hstep s hs n hn]
  have hst : ∀ m ≤ d, lay (m * L) = flatBitonicStages key d L ascTop m (lay 0) := by
    intro m hm
    induction m with
    | zero => simp [flatBitonicStages]
    | succ m ih =>
      rw [Nat.succ_mul, hsub m hm L le_rfl, ih (Nat.le_of_succ_le hm)]
      rfl
  exact hst d le_rfl

end Cslib.BitonicSort
