/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Preorder.Finite

/-!
# All-CommRing Lindström–Gessel–Viennot Lemma on Topologically Ordered Finite DAGs

Pure, characteristic-free, strictly zero-`Real` and zero-`Complex` development of finite DAG
paths, the resolvent/geometric-series identity `dagPathWeightSum_eq_geom_sum_and_mul_inv`, and
the all-`CommRing` Lindström–Gessel–Viennot lemma (`det_dagPathWeightSum_eq_sum_nonIntersecting`
and `det_dagPathWeightSum_eq_nonIntersecting_of_compatible`), cancelling intersecting tuples via
an explicit `Bad⁺ ≃ Bad⁻` tail-swap bijection without dividing by `2` (valid over `ℤ`, `ZMod 2`,
`ZMod 4`, and polynomial rings).

Lattice-path applications to Jacobi–Trudi identities, Cauchy's bialternant identity, Weyl's `GL_n`
dimension formula, binomial total nonnegativity, Catalan Hankel determinants, and MacMahon's
plane-partition box formula live in
`CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.JacobiTrudiAndMacMahon`.

## Main definitions

* `Cslib.Combinatorics.LGV.dagPaths`: computable `Finset` of strictly increasing paths in `Fin N`.
* `Cslib.Combinatorics.LGV.dagPathWeight`, `Cslib.Combinatorics.LGV.dagPathWeightSum`: path
  weights and all-paths weight sums.
* `Cslib.Combinatorics.LGV.nonIntersectingPathTuples`: computable `Finset` of pairwise
  vertex-disjoint path tuples.

## Main results

* `Cslib.Combinatorics.LGV.dagPathWeightSum_eq_geom_sum_and_mul_inv`: nilpotency and geometric
  resolvent identity `(1 - W) * P = 1`.
* `Cslib.Combinatorics.LGV.det_dagPathWeightSum_eq_sum_nonIntersecting`: signed all-`CommRing`
  Lindström–Gessel–Viennot determinant formula.
* `Cslib.Combinatorics.LGV.det_dagPathWeightSum_eq_nonIntersecting_of_compatible`,
  `Cslib.Combinatorics.LGV.det_dagPathWeightSum_eq_sum_nonIntersecting_isChain`: unsigned
  non-crossing LGV specializations.

## References

* B. Lindström, *On the vector representations of induced matroids*, Bull. London Math. Soc. 5
  (1973), 85–90.
* I. Gessel and G. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv. Math.
  58 (1985), 300–321.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.LGV

open scoped BigOperators

universe u

/-! ### 1. Topologically ordered finite DAG paths & all-`CommRing` Lindström–Gessel–Viennot -/

/-- Computable `Finset` of all strictly increasing vertex sequences in `Fin N` from `s` to `t`. -/
@[expose] def dagPaths (N : ℕ) (s t : Fin N) : Finset (List (Fin N)) :=
  ((List.finRange N).sublists'.toFinset).filter fun p => p.head? = some s ∧ p.getLast? = some t

/-- Multiplicative weight of a vertex path `p : List (Fin N)` under arc weights `w`. -/
@[expose] def dagPathWeight {R : Type u} [CommRing R] {N : ℕ}
    (w : Fin N → Fin N → R) : List (Fin N) → R
  | [] => 1
  | [_] => 1
  | u :: v :: rest => w u v * dagPathWeight w (v :: rest)

/-- Total path weight from `s` to `t` in the strictly upper-triangular DAG `(Fin N, w)`. -/
@[expose] def dagPathWeightSum {R : Type u} [CommRing R] {N : ℕ}
    (w : Fin N → Fin N → R) (s t : Fin N) : R :=
  ∑ p ∈ dagPaths N s t, dagPathWeight w p

/-- Computable `Finset` of pairwise vertex-disjoint `k`-tuples of DAG paths `a i → b i`. -/
@[expose] def nonIntersectingPathTuples (N : ℕ) {k : ℕ}
    (a b : Fin k → Fin N) : Finset (Fin k → List (Fin N)) :=
  (Fintype.piFinset fun i => dagPaths N (a i) (b i)).filter fun P =>
    ∀ i j : Fin k, i ≠ j → ∀ v : Fin N, v ∈ P i → v ∉ P j

section LGVProofs

private theorem sublist_of_pairwise_lt {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.Sublist l₂ := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact List.nil_sublist _
    | cons a _ => simpa using hsub a List.mem_cons_self
  | cons b bs ih =>
    cases l₁ with
    | nil => exact List.nil_sublist _
    | cons a as =>
      rw [List.pairwise_cons] at h₁ h₂
      rcases lt_trichotomy a b with hab | rfl | hba
      · exfalso
        have := hsub a List.mem_cons_self
        grind [h₂.1]
      · exact .cons_cons a (ih h₁.2 h₂.2 fun x hx => by
          have := hsub x (List.mem_cons_of_mem _ hx)
          grind [h₁.1])
      · exact .cons b (ih (List.pairwise_cons.mpr h₁) h₂.2 fun x hx => by
          have := hsub x hx
          grind [h₁.1])

/-- Membership characterization for `dagPaths N s t`. -/
theorem mem_dagPaths_iff {N : ℕ} {s t : Fin N} {p : List (Fin N)} :
    p ∈ dagPaths N s t ↔ p.Pairwise (· < ·) ∧ p.head? = some s ∧ p.getLast? = some t := by
  simp only [dagPaths, Finset.mem_filter, List.mem_toFinset, List.mem_sublists']
  exact ⟨fun ⟨hsub, h⟩ => ⟨List.Pairwise.sublist hsub (List.pairwise_lt_finRange N), h⟩,
    fun ⟨hpw, h⟩ => ⟨sublist_of_pairwise_lt hpw (List.pairwise_lt_finRange N) fun _ _ =>
      List.mem_finRange _, h⟩⟩

private theorem dagPathWeight_append_cons {R : Type u} [CommRing R] {N : ℕ}
    (w : Fin N → Fin N → R) (pref : List (Fin N)) (v : Fin N) (suff : List (Fin N)) :
    dagPathWeight w (pref ++ v :: suff) =
      dagPathWeight w (pref ++ [v]) * dagPathWeight w (v :: suff) := by
  induction pref with
  | nil => simp [dagPathWeight]
  | cons a rest ih =>
    cases rest with
    | nil => simp [dagPathWeight]
    | cons b rest' =>
      simp only [List.cons_append, dagPathWeight] at ih ⊢
      rw [ih, mul_assoc]

private theorem pairwise_lt_filter_split {N : ℕ} {p : List (Fin N)}
    (hpw : p.Pairwise (· < ·)) (v : Fin N) (hv : v ∈ p) :
    p = p.filter (fun u => decide (u < v)) ++ v :: p.filter (fun u => decide (v < u)) := by
  induction p with
  | nil => cases hv
  | cons a as ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hv with rfl | hvas
    · have hlt : as.filter (fun u => decide (u < v)) = [] :=
        List.filter_eq_nil_iff.mpr fun u hu => by grind [hpw.1 u hu]
      have hgt : as.filter (fun u => decide (v < u)) = as :=
        List.filter_eq_self.mpr fun u hu => decide_eq_true (hpw.1 u hu)
      simp [hlt, hgt]
    · have hav : a < v := hpw.1 v hvas
      simpa [hav, not_lt.mpr hav.le] using congrArg (a :: ·) (ih hpw.2 hvas)

private theorem tailSwap_mem_dagPaths {N : ℕ} {p q : List (Fin N)} {s₁ t₁ s₂ t₂ v : Fin N}
    (hp : p ∈ dagPaths N s₁ t₁) (hq : q ∈ dagPaths N s₂ t₂) (hvp : v ∈ p) (hvq : v ∈ q) :
    p.filter (fun u => decide (u < v)) ++ v :: q.filter (fun u => decide (v < u)) ∈
      dagPaths N s₁ t₂ := by
  obtain ⟨hpw, hph, _⟩ := mem_dagPaths_iff.mp hp
  obtain ⟨hqw, _, hql⟩ := mem_dagPaths_iff.mp hq
  rw [mem_dagPaths_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hpw.filter _, ⟨fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2, hqw.filter _⟩,
      fun a ha b hb => by grind⟩
  · rw [← hph]
    conv_rhs => rw [pairwise_lt_filter_split hpw v hvp]
    cases p.filter (fun u => decide (u < v)) <;> rfl
  · rw [← hql]
    conv_rhs => rw [pairwise_lt_filter_split hqw v hvq]
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v _),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v _)]

private theorem mem_tail_swap_iff {N : ℕ} {p q : List (Fin N)}
    (v : Fin N) (hpv : v ∈ p) (u : Fin N) :
    u ∈ p.filter (fun x => decide (x < v)) ++ v :: q.filter (fun x => decide (v < x)) ↔
      if u ≤ v then u ∈ p else u ∈ q := by
  simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  split_ifs <;> grind

private theorem dagPaths_eq_filter_len_one {N : ℕ} (s t : Fin N) :
    (dagPaths N s t).filter (fun p => p.length = 1) = if s = t then {[s]} else ∅ := by
  ext p
  simp only [Finset.mem_filter, mem_dagPaths_iff]
  cases p with
  | nil => split_ifs <;> simp
  | cons a as =>
    cases as with
    | nil => split_ifs <;> grind
    | cons _ _ => split_ifs <;> simp

private theorem matrix_pow_eq_sum_dagPaths_len {R : Type u} [CommRing R] {N : ℕ}
    (w : Fin N → Fin N → R) (hdag : ∀ i j : Fin N, j ≤ i → w i j = 0) :
    ∀ r : ℕ, ∀ s t : Fin N,
      (Matrix.of w ^ r) s t =
        ∑ p ∈ (dagPaths N s t).filter (fun p => p.length = r + 1), dagPathWeight w p
  | 0, s, t => by
    rw [pow_zero, Matrix.one_apply, dagPaths_eq_filter_len_one]
    split_ifs <;> simp [dagPathWeight]
  | r + 1, s, t => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [Matrix.of_apply, matrix_pow_eq_sum_dagPaths_len w hdag r]
    have hfilt : (∑ u : Fin N, w s u * ∑ q ∈ (dagPaths N u t).filter (·.length = r + 1),
        dagPathWeight w q) =
        ∑ u ∈ Finset.univ.filter (s < ·), ∑ q ∈ (dagPaths N u t).filter (·.length = r + 1),
          w s u * dagPathWeight w q := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun u : Fin N => s < u) Finset.univ)]
      · exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
      · intro u _ hu
        rw [hdag s u (not_lt.mp (by simpa using hu)), zero_mul]
    rw [hfilt, Finset.sum_sigma']
    have hhead : ∀ {u : Fin N} {q : List (Fin N)}, q ∈ dagPaths N u t → ∃ qs, q = u :: qs := by
      rintro u (_ | ⟨u', qs⟩) hq
      · simp [mem_dagPaths_iff] at hq
      · exact ⟨qs, by simp [(by simpa [mem_dagPaths_iff] using hq : _ ∧ u' = u ∧ _).2.1]⟩
    refine Finset.sum_nbij' (fun x => s :: x.2) (fun p => ⟨p.getD 1 s, p.tail⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨u, q⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨qs, rfl⟩ := hhead hx.2.1
      obtain ⟨hqpw, _, hql⟩ := mem_dagPaths_iff.mp hx.2.1
      refine ⟨mem_dagPaths_iff.mpr ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, hqpw⟩, rfl,
        by simpa using hql⟩, by simp [hx.2.2]⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hx.1
      · exact hx.1.trans ((List.pairwise_cons.mp hqpw).1 v hv')
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨qs, rfl⟩ := hhead hp.1
      rcases qs with _ | ⟨u, qs⟩
      · simp at hp
      · obtain ⟨hpw, _, hl⟩ := mem_dagPaths_iff.mp hp.1
        rw [List.pairwise_cons] at hpw
        exact ⟨hpw.1 u List.mem_cons_self,
          mem_dagPaths_iff.mpr ⟨hpw.2, rfl, by simpa using hl⟩, Nat.succ.inj hp.2⟩
    · rintro ⟨u, q⟩ hx
      obtain ⟨qs, rfl⟩ := hhead (u := u) (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
      rfl
    · intro p hp
      obtain ⟨qs, rfl⟩ := hhead (Finset.mem_filter.mp hp).1
      rfl
    · rintro ⟨u, q⟩ hx
      obtain ⟨qs, rfl⟩ := hhead (u := u) (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
      rfl

/-- Exact matrix-resolvent characterization of `dagPathWeightSum`. -/
theorem dagPathWeightSum_eq_geom_sum_and_mul_inv {R : Type u} [CommRing R] {N : ℕ}
    (w : Fin N → Fin N → R) (hdag : ∀ i j : Fin N, j ≤ i → w i j = 0) :
    Matrix.of w ^ N = 0 ∧
      Matrix.of (dagPathWeightSum w) = ∑ r ∈ Finset.range N, Matrix.of w ^ r ∧
      (1 - Matrix.of w) * Matrix.of (dagPathWeightSum w) = 1 := by
  have hlen : ∀ {s t : Fin N} {p : List (Fin N)}, p ∈ dagPaths N s t →
      1 ≤ p.length ∧ p.length ≤ N := by
    intro s t p hp
    have hinfo := mem_dagPaths_iff.mp hp
    have hnodup : p.Nodup := hinfo.1.imp ne_of_lt
    have hle : p.length ≤ N := by simpa [Fintype.card_fin] using hnodup.length_le_card
    exact ⟨List.length_pos_of_ne_nil (by rintro rfl; simp at hinfo), hle⟩
  have hpowN : Matrix.of w ^ N = 0 := by
    ext s t
    rw [matrix_pow_eq_sum_dagPaths_len w hdag N s t, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun p hp => by
      have h1 := hlen (Finset.mem_filter.mp hp).1
      have h2 := (Finset.mem_filter.mp hp).2
      omega
  have hgeom : Matrix.of (dagPathWeightSum w) = ∑ r ∈ Finset.range N, Matrix.of w ^ r := by
    ext s t
    rw [Matrix.of_apply, Matrix.sum_apply, dagPathWeightSum,
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.range N) (g := fun p => p.length - 1)
        fun p hp => Finset.mem_range.mpr (by have := hlen hp; omega)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [matrix_pow_eq_sum_dagPaths_len w hdag r s t]
    exact Finset.sum_congr (Finset.filter_congr fun p hp => by
      have := hlen hp
      omega) fun _ _ => rfl
  exact ⟨hpowN, hgeom, by rw [hgeom, mul_neg_geom_sum, hpowN, sub_zero]⟩

/-- Duplicate source or sink vanishing of `nonIntersectingPathTuples`. -/
theorem nonIntersectingPathTuples_eq_empty_of_not_injective (N : ℕ) {k : ℕ}
    (a b : Fin k → Fin N) (h : ¬ Function.Injective a ∨ ¬ Function.Injective b) :
    nonIntersectingPathTuples N a b = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  obtain ⟨hpi, hdisj⟩ := Finset.mem_filter.mp hP
  have hkill {f : Fin k → Fin N} (hnf : ¬ Function.Injective f) (hmem : ∀ r, f r ∈ P r) :
      False := by
    obtain ⟨i, j, hfij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simpa [Function.Injective] using hnf
    exact hdisj i j hne (f i) (hmem i) (hfij ▸ hmem j)
  rcases h with ha | hb
  · exact hkill ha fun r =>
      List.mem_of_head? (mem_dagPaths_iff.mp (Fintype.mem_piFinset.mp hpi r)).2.1
  · exact hkill hb fun r =>
      List.mem_of_getLast? (mem_dagPaths_iff.mp (Fintype.mem_piFinset.mp hpi r)).2.2

private def lgvBadVerts {N k : ℕ} (P : Fin k → List (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun v => ∃ i j : Fin k, i ≠ j ∧ v ∈ P i ∧ v ∈ P j

private def lgvHitsAt {N k : ℕ} (P : Fin k → List (Fin N)) (v : Fin N) : Finset (Fin k) :=
  Finset.univ.filter fun i => v ∈ P i

private def lgvSwapTuple {N k : ℕ} (v : Fin N) (i j : Fin k)
    (P : Fin k → List (Fin N)) : Fin k → List (Fin N) := fun r =>
  if r = i then
    (P i).filter (fun u => decide (u < v)) ++ v :: (P j).filter (fun u => decide (v < u))
  else if r = j then
    (P j).filter (fun u => decide (u < v)) ++ v :: (P i).filter (fun u => decide (v < u))
  else P r

private def lgvPick {N k : ℕ} (P : Fin k → List (Fin N)) : Option (Fin N × Fin k × Fin k) :=
  if hv : (lgvBadVerts P).Nonempty then
    let v := (lgvBadVerts P).min' hv
    let S := lgvHitsAt P v
    if hS : S.Nonempty then
      let i := S.min' hS
      if hS' : (S.erase i).Nonempty then
        some (v, i, (S.erase i).min' hS')
      else none
    else none
  else none

private theorem lgvBadVerts_swapTuple {N k : ℕ} {v : Fin N} {i j : Fin k} (hij : i ≠ j)
    {P : Fin k → List (Fin N)} (hvi : v ∈ P i) (hvj : v ∈ P j)
    (hpick : lgvPick P = some (v, i, j)) :
    lgvBadVerts (lgvSwapTuple v i j P) = lgvBadVerts P ∧
      lgvPick (lgvSwapTuple v i j P) = some (v, i, j) := by
  have hmem_eq (u : Fin N) (r : Fin k) :
      u ∈ lgvSwapTuple v i j P r ↔ if u ≤ v then u ∈ P r else u ∈ P (Equiv.swap i j r) := by
    by_cases hri : r = i
    · subst hri
      simpa [lgvSwapTuple] using mem_tail_swap_iff v hvi u
    · by_cases hrj : r = j
      · subst hrj
        simpa [lgvSwapTuple, hri] using mem_tail_swap_iff v hvj u
      · simp [lgvSwapTuple, hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]
  have hbad : lgvBadVerts (lgvSwapTuple v i j P) = lgvBadVerts P := by
    ext u
    simp only [lgvBadVerts, Finset.mem_filter, Finset.mem_univ, true_and, hmem_eq]
    split_ifs with huv
    · rfl
    · refine ⟨fun ⟨r₁, r₂, hne, h1, h2⟩ => ⟨_, _, (Equiv.swap i j).injective.ne hne, h1, h2⟩,
        fun ⟨r₁, r₂, hne, h1, h2⟩ => ⟨Equiv.swap i j r₁, Equiv.swap i j r₂,
          (Equiv.swap i j).injective.ne hne, by simpa using h1, by simpa using h2⟩⟩
  have hhits : lgvHitsAt (lgvSwapTuple v i j P) v = lgvHitsAt P v := by
    ext r
    simp [lgvHitsAt, hmem_eq]
  refine ⟨hbad, ?_⟩
  unfold lgvPick at hpick ⊢
  simp only [hbad]
  split_ifs at hpick with hv
  · have hmin : (lgvBadVerts P).min' hv = v := by
      dsimp only at hpick
      split_ifs at hpick
      exact (Prod.mk.inj (Option.some.inj hpick)).1
    simpa only [hv, ↓reduceDIte, hmin, hhits] using hpick

private theorem lgvSwapTuple_involutive {N k : ℕ} {v : Fin N} {i j : Fin k} (hij : i ≠ j)
    {P : Fin k → List (Fin N)} (hpi : (P i).Pairwise (· < ·)) (hpj : (P j).Pairwise (· < ·))
    (hvi : v ∈ P i) (hvj : v ∈ P j) :
    lgvSwapTuple v i j (lgvSwapTuple v i j P) = P := by
  have hflt : ∀ (p q : List (Fin N)),
      (p.filter (fun u => decide (u < v)) ++ v :: q.filter (fun u => decide (v < u))).filter
        (fun u => decide (u < v)) = p.filter (fun u => decide (u < v)) ∧
      (p.filter (fun u => decide (u < v)) ++ v :: q.filter (fun u => decide (v < u))).filter
        (fun u => decide (v < u)) = q.filter (fun u => decide (v < u)) := fun p q => by
    have hdisj1 : (q.filter (fun u => decide (v < u))).filter (fun u => decide (u < v)) = [] :=
      List.filter_eq_nil_iff.mpr fun u hu => by grind
    have hdisj2 : (p.filter (fun u => decide (u < v))).filter (fun u => decide (v < u)) = [] :=
      List.filter_eq_nil_iff.mpr fun u hu => by grind
    simp [List.filter_append, List.filter_filter, hdisj1, hdisj2]
  funext r
  by_cases hri : r = i
  · subst hri
    simp only [lgvSwapTuple, ↓reduceIte, hij.symm, (hflt _ _).1, (hflt _ _).2]
    exact (pairwise_lt_filter_split hpi v hvi).symm
  · by_cases hrj : r = j
    · subst hrj
      simp only [lgvSwapTuple, hri, ↓reduceIte, (hflt _ _).1, (hflt _ _).2]
      exact (pairwise_lt_filter_split hpj v hvj).symm
    · simp [lgvSwapTuple, hri, hrj]

private theorem prod_dagPathWeight_swapTuple {R : Type u} [CommRing R] {N k : ℕ}
    (w : Fin N → Fin N → R) {v : Fin N} {i j : Fin k} (hij : i ≠ j)
    {P : Fin k → List (Fin N)} (hpi : (P i).Pairwise (· < ·)) (hpj : (P j).Pairwise (· < ·))
    (hvi : v ∈ P i) (hvj : v ∈ P j) :
    (∏ r : Fin k, dagPathWeight w (lgvSwapTuple v i j P r)) =
      ∏ r : Fin k, dagPathWeight w (P r) := by
  have hj_mem : j ∈ (Finset.univ : Finset (Fin k)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hj_mem,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hj_mem, ← mul_assoc, ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun r hr => ?_)
  · simp only [lgvSwapTuple, ↓reduceIte, hij.symm]
    conv_rhs => rw [pairwise_lt_filter_split hpi v hvi, pairwise_lt_filter_split hpj v hvj]
    rw [dagPathWeight_append_cons w _ v ((P j).filter _),
      dagPathWeight_append_cons w _ v ((P i).filter _),
      dagPathWeight_append_cons w _ v ((P i).filter _),
      dagPathWeight_append_cons w _ v ((P j).filter _)]
    ring
  · have hne := Finset.mem_erase.mp hr
    have hri := (Finset.mem_erase.mp hne.2).1
    simp [lgvSwapTuple, hri, hne.1]

private theorem lgvPick_spec {N k : ℕ} {P : Fin k → List (Fin N)}
    (hbad : (lgvBadVerts P).Nonempty) :
    ∃ v i j, lgvPick P = some (v, i, j) ∧ i < j ∧ v ∈ P i ∧ v ∈ P j := by
  set v := (lgvBadVerts P).min' hbad
  obtain ⟨r₁, r₂, hne, h1, h2⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ hbad)).2
  have hS : (lgvHitsAt P v).Nonempty := ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
  set i := (lgvHitsAt P v).min' hS
  have hi_mem : i ∈ lgvHitsAt P v := Finset.min'_mem _ hS
  have hS' : ((lgvHitsAt P v).erase i).Nonempty := by
    by_cases hr₁ : r₁ = i
    · exact ⟨r₂, Finset.mem_erase.mpr
        ⟨hr₁ ▸ hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩
    · exact ⟨r₁, Finset.mem_erase.mpr ⟨hr₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩⟩
  set j := ((lgvHitsAt P v).erase i).min' hS'
  obtain ⟨hj_ne, hj_mem⟩ := Finset.mem_erase.mp (Finset.min'_mem _ hS')
  exact ⟨v, i, j, by simp only [lgvPick, hbad, hS, hS', ↓reduceDIte, v, i, j],
    lt_of_le_of_ne (Finset.min'_le _ j hj_mem) hj_ne.symm,
    (Finset.mem_filter.mp hi_mem).2, (Finset.mem_filter.mp hj_mem).2⟩

/-- **Lindström–Gessel–Viennot All-`CommRing` Non-Intersecting Path Determinant Theorem.** -/
theorem det_dagPathWeightSum_eq_sum_nonIntersecting {R : Type u} [CommRing R] {N k : ℕ}
    (w : Fin N → Fin N → R) (a b : Fin k → Fin N) :
    Matrix.det (Matrix.of fun i j : Fin k => dagPathWeightSum w (a i) (b j)) =
      ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
        ∑ P ∈ nonIntersectingPathTuples N a (b ∘ σ), ∏ i : Fin k, dagPathWeight w (P i) := by
  let All : Finset (Σ σ : Equiv.Perm (Fin k), (Fin k → List (Fin N))) :=
    Finset.univ.sigma fun σ => Fintype.piFinset fun i => dagPaths N (a i) (b (σ i))
  let isNI (P : Fin k → List (Fin N)) : Prop :=
    ∀ i j : Fin k, i ≠ j → ∀ v : Fin N, v ∈ P i → v ∉ P j
  let term (x : Σ σ : Equiv.Perm (Fin k), (Fin k → List (Fin N))) : R :=
    Equiv.Perm.sign x.1 • ∏ i : Fin k, dagPathWeight w (x.2 i)
  have hdet : Matrix.det (Matrix.of fun i j : Fin k => dagPathWeightSum w (a i) (b j)) =
      ∑ x ∈ All, term x := by
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => by
      simp [dagPathWeightSum, Finset.prod_univ_sum, Finset.smul_sum, term]
  have hgood : (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
        ∑ P ∈ nonIntersectingPathTuples N a (b ∘ σ), ∏ i : Fin k, dagPathWeight w (P i)) =
      ∑ x ∈ All.filter (fun x => isNI x.2), term x := by
    rw [show All.filter (fun x => isNI x.2) =
        Finset.univ.sigma fun σ : Equiv.Perm (Fin k) => nonIntersectingPathTuples N a (b ∘ σ) from
      Finset.ext fun ⟨σ, P⟩ => by simp [All, nonIntersectingPathTuples, isNI], Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.smul_sum
  rw [hdet, hgood, ← Finset.sum_filter_add_sum_filter_not All (fun x => isNI x.2) term]
  suffices hbad0 : ∑ x ∈ All.filter (fun x => ¬ isNI x.2), term x = 0 by rw [hbad0, add_zero]
  let Bad := All.filter (fun x => ¬ isNI x.2)
  let inv (x : Σ σ : Equiv.Perm (Fin k), (Fin k → List (Fin N))) :
      Σ σ : Equiv.Perm (Fin k), (Fin k → List (Fin N)) :=
    match lgvPick x.2 with
    | some (v, i, j) => ⟨x.1 * Equiv.swap i j, lgvSwapTuple v i j x.2⟩
    | none => x
  let isPos (x : Σ σ : Equiv.Perm (Fin k), (Fin k → List (Fin N))) : Prop :=
    match lgvPick x.2 with
    | some (_, i, j) => x.1 i < x.1 j
    | none => False
  have : DecidablePred isPos := fun x => by
    dsimp only [isPos]
    cases lgvPick x.2 <;> infer_instance
  have hinv_props : ∀ x ∈ Bad,
      inv x ∈ Bad ∧ inv (inv x) = x ∧ (isPos x ↔ ¬ isPos (inv x)) ∧ term (inv x) = -term x := by
    intro ⟨σ, P⟩ hx
    have hbad_ne : (lgvBadVerts P).Nonempty := by
      obtain ⟨i, j, hij, v, hvi, hvj⟩ : ∃ i j, i ≠ j ∧ ∃ v, v ∈ P i ∧ v ∈ P j := by
        simpa [isNI] using (Finset.mem_filter.mp hx).2
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hij, hvi, hvj⟩⟩
    have hpi : ∀ r, P r ∈ dagPaths N (a r) (b (σ r)) :=
      Fintype.mem_piFinset.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2
    obtain ⟨v, i, j, hpick, hij, hvi, hvj⟩ := lgvPick_spec hbad_ne
    have hpi_pw := (mem_dagPaths_iff.mp (hpi i)).1
    have hpj_pw := (mem_dagPaths_iff.mp (hpi j)).1
    have hinv_eq : inv ⟨σ, P⟩ = ⟨σ * Equiv.swap i j, lgvSwapTuple v i j P⟩ := by simp [inv, hpick]
    obtain ⟨hbad_eq, hpick_inv⟩ := lgvBadVerts_swapTuple hij.ne hvi hvj hpick
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hinv_eq]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun r => ?_⟩
      by_cases hri : r = i
      · subst hri
        simpa [lgvSwapTuple] using tailSwap_mem_dagPaths (hpi r) (hpi j) hvi hvj
      · by_cases hrj : r = j
        · subst hrj
          simpa [lgvSwapTuple, hri] using tailSwap_mem_dagPaths (hpi r) (hpi i) hvj hvi
        · simpa [lgvSwapTuple, hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj] using hpi r
    · intro hni
      have hv_mem : v ∈ lgvBadVerts (inv ⟨σ, P⟩).2 :=
        hinv_eq ▸ hbad_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hij.ne, hvi, hvj⟩
      obtain ⟨r₁, r₂, hne, h1, h2⟩ := (Finset.mem_filter.mp hv_mem).2
      exact hni r₁ r₂ hne v h1 h2
    · simp only [hinv_eq, inv, hpick_inv]
      simp [mul_assoc, lgvSwapTuple_involutive hij.ne hpi_pw hpj_pw hvi hvj]
    · simp only [isPos, hinv_eq, hpick, hpick_inv, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hne : σ i ≠ σ j := σ.injective.ne hij.ne
      grind
    · simp only [term, hinv_eq, prod_dagPathWeight_swapTuple w hij.ne hpi_pw hpj_pw hvi hvj,
        map_mul, Equiv.Perm.sign_swap hij.ne, mul_neg_one, Units.smul_def, Units.val_neg, neg_zsmul]
  rw [← Finset.sum_filter_add_sum_filter_not Bad isPos term,
    (Finset.sum_nbij' (s := Bad.filter isPos) (t := Bad.filter (fun x => ¬ isPos x)) inv inv
      (fun x hx => Finset.mem_filter.mpr ⟨(hinv_props x (Finset.mem_filter.mp hx).1).1,
        (hinv_props x (Finset.mem_filter.mp hx).1).2.2.1.mp (Finset.mem_filter.mp hx).2⟩)
      (fun y hy => Finset.mem_filter.mpr ⟨(hinv_props y (Finset.mem_filter.mp hy).1).1,
        by
          have hp := hinv_props y (Finset.mem_filter.mp hy).1
          have hny := (Finset.mem_filter.mp hy).2
          grind⟩)
      (fun x hx => (hinv_props x (Finset.mem_filter.mp hx).1).2.1)
      (fun y hy => (hinv_props y (Finset.mem_filter.mp hy).1).2.1)
      (fun x hx => (hinv_props x (Finset.mem_filter.mp hx).1).2.2.2.symm)).symm,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun x _ => add_neg_cancel (term x)

/-- Planar / LGV-compatible unsigned corollary. -/
theorem det_dagPathWeightSum_eq_nonIntersecting_of_compatible {R : Type u} [CommRing R] {N k : ℕ}
    (w : Fin N → Fin N → R) (a b : Fin k → Fin N)
    (hcompat : ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 →
      ∀ P ∈ nonIntersectingPathTuples N a (b ∘ σ), ∏ i : Fin k, dagPathWeight w (P i) = 0) :
    Matrix.det (Matrix.of fun i j : Fin k => dagPathWeightSum w (a i) (b j)) =
      ∑ P ∈ nonIntersectingPathTuples N a b, ∏ i : Fin k, dagPathWeight w (P i) := by
  rw [det_dagPathWeightSum_eq_sum_nonIntersecting, Finset.sum_eq_single 1]
  · simp
  · exact fun σ _ hne => by rw [Finset.sum_eq_zero (hcompat σ hne), smul_zero]
  · exact fun h => absurd (Finset.mem_univ 1) h

end LGVProofs

/-! ### 2. Step-restricted (`List.IsChain`) DAG paths -/

private theorem dagPathWeight_eq_zero_of_not_isChain {R : Type u} [CommRing R] {N : ℕ}
    {w : Fin N → Fin N → R} {step : Fin N → Fin N → Prop}
    (hzero : ∀ u v : Fin N, ¬ step u v → w u v = 0) :
    ∀ p : List (Fin N), ¬ p.IsChain step → dagPathWeight w p = 0
  | [], h => absurd List.IsChain.nil h
  | [_], h => absurd (List.IsChain.singleton _) h
  | u :: v :: rest, h => by
    rw [List.isChain_cons_cons] at h
    by_cases huv : step u v
    · rw [dagPathWeight,
        dagPathWeight_eq_zero_of_not_isChain hzero (v :: rest) (fun hr => h ⟨huv, hr⟩), mul_zero]
    · rw [dagPathWeight, hzero u v huv, zero_mul]

/-- Restricting `dagPathWeightSum` to `step`-chains when off-step arcs have weight `0`. -/
theorem dagPathWeightSum_eq_sum_isChain {R : Type u} [CommRing R] {N : ℕ}
    {w : Fin N → Fin N → R} (step : Fin N → Fin N → Prop) [DecidableRel step]
    (hzero : ∀ u v : Fin N, ¬ step u v → w u v = 0) (s t : Fin N) :
    dagPathWeightSum w s t =
      ∑ p ∈ (dagPaths N s t).filter (fun p => p.IsChain step), dagPathWeight w p :=
  (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot =>
    dagPathWeight_eq_zero_of_not_isChain hzero p (by simpa [hp] using hnot)).symm

private theorem prod_dagPathWeight_eq_zero_of_not_forall_isChain {R : Type u} [CommRing R]
    {N k : ℕ} {w : Fin N → Fin N → R} {step : Fin N → Fin N → Prop}
    (hzero : ∀ u v : Fin N, ¬ step u v → w u v = 0)
    {P : Fin k → List (Fin N)} (hnot : ¬ ∀ i : Fin k, (P i).IsChain step) :
    ∏ i : Fin k, dagPathWeight w (P i) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (P i).IsChain step := by simpa using hnot
  exact Finset.prod_eq_zero (Finset.mem_univ i) (dagPathWeight_eq_zero_of_not_isChain hzero _ hi)

private theorem exists_inversion_of_perm_ne_one {k : ℕ} {σ : Equiv.Perm (Fin k)} (hσ : σ ≠ 1) :
    ∃ i j : Fin k, i < j ∧ σ j < σ i := by
  by_contra hno
  exact hσ (Equiv.ext fun _ => StrictMono.apply_eq fun i j hij => by
    have := σ.injective.ne hij.ne.symm
    grind)

/-- Unsigned LGV specialization to `step`-chains ruling out every permutation inversion. -/
theorem det_dagPathWeightSum_eq_sum_nonIntersecting_isChain
    {R : Type u} [CommRing R] {N k : ℕ}
    (w : Fin N → Fin N → R) (step : Fin N → Fin N → Prop) [DecidableRel step]
    (hzero : ∀ u v : Fin N, ¬ step u v → w u v = 0)
    (A B : Fin k → Fin N)
    (hno_inv : ∀ (σ : Equiv.Perm (Fin k)) (i j : Fin k), i < j → σ j < σ i →
      ∀ P ∈ nonIntersectingPathTuples N A (B ∘ σ),
        (∀ r : Fin k, (P r).IsChain step) → False) :
    Matrix.det (Matrix.of fun i j : Fin k => dagPathWeightSum w (A i) (B j)) =
      ∑ P ∈ (nonIntersectingPathTuples N A B).filter (fun P => ∀ r : Fin k, (P r).IsChain step),
        ∏ r : Fin k, dagPathWeight w (P r) := by
  rw [det_dagPathWeightSum_eq_nonIntersecting_of_compatible w A B fun σ hσ P hP => by
    by_cases hall : ∀ r : Fin k, (P r).IsChain step
    · obtain ⟨i, j, hij, hσji⟩ := exists_inversion_of_perm_ne_one hσ
      exact False.elim (hno_inv σ i j hij hσji P hP hall)
    · exact prod_dagPathWeight_eq_zero_of_not_forall_isChain hzero hall]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun P hP hnot =>
    prod_dagPathWeight_eq_zero_of_not_forall_isChain hzero (by simpa [hP] using hnot)).symm

end Cslib.Combinatorics.LGV
