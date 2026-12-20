/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.ModelTheory.Graph
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Infinitary
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp

/-!
# Compact undirected `ℤ_q`-CFI graphs over `K_k` and `(k - 1)`-pebble `C^{k-1}_{∞ω}` lower bound

Adapting the Cai–Fürer–Immerman construction and separator lower bound
([CaiFurerImmerman1992], Section 6, Theorem 6.4), for any `k ≥ 2`, `q ≥ 1`, and vertex charge
`f : Fin k → ZMod q`, the graph `zqCfiGraph k q f` has vertex set `ZqCfiVert k q f` consisting of
pairs `(u, α)` with `u : Fin k` and `α : {w : Fin k // w ≠ u} → ZMod q` summing to `f u`, with
`(u, α)` adjacent to `(w, β)` iff `u ≠ w` and `α ⟨w, _⟩ + β ⟨u, _⟩ = 0`. Every fiber is an
independent set, so any `k`-clique selects one vertex per base index and induces a skew-symmetric
zero-diagonal edge assignment:

* when `∑ u, f u ≠ 0`, `zqCfiGraph k q f` is `K_k`-free
  (`card_cliqueFinset_zqCfiGraph_eq_zero`);
* when `f = 0`, `zqCfiGraph k q 0` has exactly `q ^ (k - 1).choose 2` `k`-cliques
  (`card_cliqueFinset_zqCfiGraph_zero`).

Moreover, for every `k ≥ 2` and `q : ℕ`, Duplicator wins the infinite `(k - 1)`-pebble bijective
game between `zqCfiGraph k q 0` and `zqCfiGraph k q (Pi.single u₀ 1)`
(`bijPebbleWinsForever_zqCfiGraph`), reducing the complete-graph base order for `v = k - 1`
pebbles from `2v + 2` (in `CFI.lean`, where `2 * (v - 1) + 4 = 2v + 2`) to `v + 1 = k`. Setting
`q = m + 1` yields finite graphs on `Fin n` indistinguishable by every sentence of `C^{k-1}_{∞ω}`
whose `k`-clique counts are `(m + 1) ^ (k - 1).choose 2 ≡ 1 (mod m)` versus `0`
(`exists_infinitaryCounting_equiv_cliqueCount_mod`). This module proves only this one-sided
`(k - 1)`-pebble / `C^{k-1}_{∞ω}` lower bound; it does not prove the matching `k`-pebble upper
bound, `k`-pebble distinguishability of the `ℤ_q`-CFI pair, or `C^k_{∞ω}` definability of
`#K_k % m`.

## Main definitions

* `Cslib.Logic.FO.FiniteVariable.ZqCfiVert`: vertex type of the compact `ℤ_q`-CFI graph over `K_k`.
* `Cslib.Logic.FO.FiniteVariable.zqCfiGraph`: undirected `ℤ_q`-CFI simple graph over `K_k`.

## Main results

* `Cslib.Logic.FO.FiniteVariable.card_cliqueFinset_zqCfiGraph_zero`: exact `k`-clique count
  `q ^ (k - 1).choose 2` of `zqCfiGraph k q 0`.
* `Cslib.Logic.FO.FiniteVariable.card_cliqueFinset_zqCfiGraph_eq_zero`: `zqCfiGraph k q f` is
  `K_k`-free whenever `∑ u, f u ≠ 0`.
* `Cslib.Logic.FO.FiniteVariable.bijPebbleWinsForever_zqCfiGraph`: Duplicator wins the infinite
  `(k - 1)`-pebble bijective game between `zqCfiGraph k q 0` and
  `zqCfiGraph k q (Pi.single u₀ 1)`.
* `Cslib.Logic.FO.FiniteVariable.exists_infinitaryCounting_equiv_cliqueCount_mod`: one-sided
  `(k - 1)`-pebble / `C^{k-1}_{∞ω}` sentence undefinability lower bound for `Clique_k` and
  `#K_k % m` (`k, m ≥ 2`).

## Implementation notes

* Skew-symmetric zero-diagonal matrices sum to `0` over any finite linear order without dividing by
  `2` (`sum_sum_eq_zero_of_skew`), keeping both `k`-clique count theorems uniform across even and
  odd moduli `q`.
* In the untwisted graph `zqCfiGraph k q 0`, a `k`-clique is uniquely parameterized by the strictly
  upper-triangular entries `UpperOffZero k = {(i, j) | 1 ≤ i < j < k}`; row `0` and column `0` are
  forced by the zero row-sum condition, giving `#K_k = q ^ (k - 1).choose 2`.
* The `(k - 1)`-pebble back-and-forth invariant keeps a single moving defect vertex `u : Fin k`
  outside the pebbled fibers together with an isomorphism `zqCfiGraph k q (Pi.single u 1) ≃g
  zqCfiGraph k q (Pi.single u₀ 1)`. Since at most `k - 2` other pebbles are placed before Spoiler
  moves a pebble, there is always an unpebbled base coordinate `w ≠ u` to absorb a unit-charge
  shift along the edge `(u, w)` (`singleShiftIso`).

## References

* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6, Theorem 6.4
-/

public section

namespace Cslib.Logic.FO.FiniteVariable

open FirstOrder Finset

universe w

/-! ### Undirected `ℤ_q`-CFI graph over `K_k` -/

/-- Vertex type of the compact undirected `ℤ_q`-CFI graph over `K_k` with charge `f`:
pairs `(u, α)` with `u : Fin k` and `α : {w : Fin k // w ≠ u} → ZMod q` summing to `f u`
(cardinality `k * q ^ (k - 2)` for `k ≥ 2, q ≥ 1`). -/
abbrev ZqCfiVert (k q : ℕ) (f : Fin k → ZMod q) : Type :=
  (u : Fin k) × { α : {w : Fin k // w ≠ u} → ZMod q // ∑ w, α w = f u }

/-- The undirected `ℤ_q`-CFI simple graph over `K_k`: `(u, α)` and `(w, β)` are adjacent iff
`h : u ≠ w` and `α ⟨w, h.symm⟩ + β ⟨u, h⟩ = 0` in `ZMod q`. -/
@[expose] def zqCfiGraph (k q : ℕ) (f : Fin k → ZMod q) : SimpleGraph (ZqCfiVert k q f) where
  Adj
    | ⟨u, α⟩, ⟨w, β⟩ => ∃ h : u ≠ w, α.val ⟨w, h.symm⟩ + β.val ⟨u, h⟩ = 0
  symm := ⟨by
    rintro ⟨u, α⟩ ⟨w, β⟩ ⟨h, heq⟩
    exact ⟨h.symm, by rwa [add_comm]⟩⟩
  loopless := ⟨fun ⟨u, α⟩ ⟨h, _⟩ => h rfl⟩

section ZqCfiHelpers

variable {k q : ℕ} {f : Fin k → ZMod q}

private theorem zqCfiGraph_adj_iff {x y : ZqCfiVert k q f} :
    (zqCfiGraph k q f).Adj x y ↔
      ∃ h : x.1 ≠ y.1, x.2.val ⟨y.1, h.symm⟩ + y.2.val ⟨x.1, h⟩ = 0 := by
  rcases x with ⟨u, α⟩
  rcases y with ⟨w, β⟩
  exact Iff.rfl

private theorem zqCfiVert_ext {x y : ZqCfiVert k q f} (h1 : x.1 = y.1)
    (h2 : ∀ (w : Fin k) (hw : w ≠ x.1), x.2.val ⟨w, hw⟩ = y.2.val ⟨w, h1 ▸ hw⟩) : x = y := by
  rcases x with ⟨ux, ⟨αx, hαx⟩⟩
  rcases y with ⟨uy, ⟨αy, hαy⟩⟩
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk ux) (Subtype.ext (funext fun ⟨w, hw⟩ => h2 w hw))

private theorem zqCfiVert_val_eq_of_eq {x y : ZqCfiVert k q f} (hxy : x = y)
    {z : Fin k} (hx : z ≠ x.1) (hy : z ≠ y.1) :
    x.2.val ⟨z, hx⟩ = y.2.val ⟨z, hy⟩ := by
  subst hxy
  rfl

end ZqCfiHelpers

/-! ### Exact `k`-clique counts of `zqCfiGraph` -/

section ZqCfiCliques

/-- Double sum of a skew-symmetric zero-diagonal matrix over a finite linear order vanishes
in any additive commutative group (no division by `2` is required). -/
private theorem sum_sum_eq_zero_of_skew {α : Type*} [Fintype α] [LinearOrder α]
    {G : Type*} [AddCommGroup G] (M : α → α → G)
    (hdiag : ∀ a, M a a = 0) (hskew : ∀ a b, M a b + M b a = 0) :
    ∑ a : α, ∑ b : α, M a b = 0 := by
  classical
  let U : Finset (α × α) := univ.filter fun p => p.1 < p.2
  let L : Finset (α × α) := univ.filter fun p => p.2 < p.1
  have hdisj : Disjoint U L :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 => lt_asymm h1 h2
  have hL : L = U.image Prod.swap := by
    ext ⟨a, b⟩
    simp [L, U]
  have hsum_pair : ∑ a : α, ∑ b : α, M a b = ∑ p ∈ U ∪ L, M p.1 p.2 := by
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    simp only [U, L, mem_union, mem_filter, mem_univ, true_and, not_or] at hp
    rw [le_antisymm (le_of_not_gt hp.2) (le_of_not_gt hp.1), hdiag]
  rw [hsum_pair, Finset.sum_union hdisj, hL,
    Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h), ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun p _ => hskew p.1 p.2

section CliqueMatrix

variable {k q : ℕ} [NeZero q] {f : Fin k → ZMod q} {s : Finset (ZqCfiVert k q f)}

open Classical in
/-- A `k`-clique in `zqCfiGraph k q f` has injective first projection onto `Fin k`. -/
private theorem clique_injOn_fst (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) :
    Set.InjOn Sigma.fst (s : Set (ZqCfiVert k q f)) := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hs
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨hneq, _⟩ := zqCfiGraph_adj_iff.1 (hs.1 hx hy hne)
  exact hneq hxy

open Classical in
/-- A `k`-clique in `zqCfiGraph k q f` meets every base fiber `u : Fin k`. -/
private theorem clique_image_fst_eq_univ (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) :
    s.image Sigma.fst = univ := by
  have hcard := (SimpleGraph.mem_cliqueFinset_iff.1 hs).card_eq
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_image_of_injOn (clique_injOn_fst hs), hcard, Fintype.card_fin]

open Classical in
/-- Extracting the unique vertex of a `k`-clique in fiber `u : Fin k`. -/
private noncomputable def cliqueSection (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k)
    (u : Fin k) : ZqCfiVert k q f :=
  have hu : u ∈ s.image Sigma.fst := (clique_image_fst_eq_univ hs).symm ▸ mem_univ u
  (Finset.mem_image.1 hu).choose

open Classical in
private theorem cliqueSection_mem (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) (u : Fin k) :
    cliqueSection hs u ∈ s :=
  ((Finset.mem_image.1 ((clique_image_fst_eq_univ hs).symm ▸ mem_univ u)).choose_spec).1

open Classical in
private theorem cliqueSection_fst (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) (u : Fin k) :
    (cliqueSection hs u).1 = u :=
  ((Finset.mem_image.1 ((clique_image_fst_eq_univ hs).symm ▸ mem_univ u)).choose_spec).2

open Classical in
/-- The skew-symmetric zero-diagonal edge-label matrix induced by a `k`-clique in
`zqCfiGraph k q f`. -/
private noncomputable def cliqueMatrix (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k)
    (u w : Fin k) : ZMod q :=
  if h : u = w then 0
  else (cliqueSection hs u).2.val ⟨w, (cliqueSection_fst hs u).symm ▸ Ne.symm h⟩

open Classical in
private theorem cliqueMatrix_diag (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) (u : Fin k) :
    cliqueMatrix hs u u = 0 := by
  simp [cliqueMatrix]

open Classical in
private theorem cliqueMatrix_skew (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) (u w : Fin k) :
    cliqueMatrix hs u w + cliqueMatrix hs w u = 0 := by
  by_cases h : u = w
  · subst h
    simp [cliqueMatrix_diag]
  · simp only [cliqueMatrix, h, Ne.symm h, ↓reduceDIte]
    have hcl := (SimpleGraph.mem_cliqueFinset_iff.1 hs).isClique
    have hne : cliqueSection hs u ≠ cliqueSection hs w := fun heq =>
      h ((cliqueSection_fst hs u).symm.trans ((congrArg Sigma.fst heq).trans
        (cliqueSection_fst hs w)))
    obtain ⟨hxy, heq⟩ := zqCfiGraph_adj_iff.1
      (hcl (cliqueSection_mem hs u) (cliqueSection_mem hs w) hne)
    have h1 : (⟨(cliqueSection hs w).1, hxy.symm⟩ :
        {z : Fin k // z ≠ (cliqueSection hs u).1}) =
        ⟨w, (cliqueSection_fst hs u).symm ▸ Ne.symm h⟩ :=
      Subtype.ext (cliqueSection_fst hs w)
    have h2 : (⟨(cliqueSection hs u).1, hxy⟩ :
        {z : Fin k // z ≠ (cliqueSection hs w).1}) =
        ⟨u, (cliqueSection_fst hs w).symm ▸ h⟩ :=
      Subtype.ext (cliqueSection_fst hs u)
    rw [h1, h2] at heq
    exact heq

open Classical in
private theorem cliqueMatrix_row_sum (hs : s ∈ (zqCfiGraph k q f).cliqueFinset k) (u : Fin k) :
    ∑ w : Fin k, cliqueMatrix hs u w = f u := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ u, cliqueMatrix_diag hs u, zero_add]
  have hfst := cliqueSection_fst hs u
  let e : {w : Fin k // w ≠ u} ≃ {w : Fin k // w ≠ (cliqueSection hs u).1} :=
    Equiv.subtypeEquivRight fun w => by rw [hfst]
  have hsum : ∑ w : {w : Fin k // w ≠ u}, cliqueMatrix hs u w.val =
      ∑ w : {w : Fin k // w ≠ (cliqueSection hs u).1}, (cliqueSection hs u).2.val w := by
    refine Fintype.sum_equiv e _ _ fun ⟨w, hw⟩ => ?_
    simp only [cliqueMatrix, Ne.symm hw, ↓reduceDIte]
    rfl
  rw [hsum, (cliqueSection hs u).2.property, hfst]

open Classical in
/-- Whenever `∑ u, f u ≠ 0` in `ZMod q`, `zqCfiGraph k q f` is `K_k`-free
(holds for all `k : ℕ`). -/
theorem card_cliqueFinset_zqCfiGraph_eq_zero (hf : ∑ u, f u ≠ 0) :
    #((zqCfiGraph k q f).cliqueFinset k) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  apply hf
  have hrow : (fun u => f u) = fun u => ∑ w : Fin k, cliqueMatrix hs u w :=
    funext fun u => (cliqueMatrix_row_sum hs u).symm
  rw [hrow]
  exact sum_sum_eq_zero_of_skew (cliqueMatrix hs) (cliqueMatrix_diag hs) (cliqueMatrix_skew hs)

end CliqueMatrix

section UpperTriangular

/-- Upper-triangular off-zero coordinate index set `{ (i, j) | 1 ≤ i < j < k }`. -/
private abbrev UpperOffZero (k : ℕ) : Type :=
  { p : Fin k × Fin k // 1 ≤ p.1.val ∧ p.1.val < p.2.val }

private theorem sum_range_eq_choose_two (m : ℕ) : ∑ i ∈ Finset.range m, i = m.choose 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private theorem card_upperOffZero (k : ℕ) : Fintype.card (UpperOffZero k) = (k - 1).choose 2 := by
  -- Shift both coordinates down by `1` to identify `UpperOffZero k` with `{0 ≤ i < j < k - 1}`.
  rw [Fintype.card_subtype]
  have hbij : #(univ.filter fun p : Fin k × Fin k => 1 ≤ p.1.val ∧ p.1.val < p.2.val) =
      #(univ.filter fun p : Fin (k - 1) × Fin (k - 1) => p.1.val < p.2.val) := by
    refine Finset.card_bij
      (fun p hp =>
        have h : 1 ≤ p.1.val ∧ p.1.val < p.2.val := (mem_filter.1 hp).2
        (⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, _⟩ := (mem_filter.1 hp).2
      simp only [mem_filter, mem_univ, true_and]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨_, _⟩ := (mem_filter.1 hp₁).2
      obtain ⟨_, _⟩ := (mem_filter.1 hp₂).2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      have h : q.1.val < q.2.val := (mem_filter.1 hq).2
      refine ⟨(⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        omega
      · ext <;> simp
  rw [hbij]
  -- Sum the fiber counts `#{i | i < j} = j` over `j : Fin (k - 1)`.
  let m := k - 1
  change #(univ.filter fun p : Fin m × Fin m => p.1.val < p.2.val) = m.choose 2
  have hsum : #(univ.filter fun p : Fin m × Fin m => p.1.val < p.2.val) =
      ∑ j : Fin m, #(univ.filter fun i : Fin m => i.val < j.val) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm
  rw [hsum]
  have hinner : ∀ j : Fin m, #(univ.filter fun i : Fin m => i.val < j.val) = j.val := fun j =>
    Fin.card_filter_val_lt_of_le j.isLt.le
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun x => x) m, sum_range_eq_choose_two]

variable {k q : ℕ}

/-- Off-zero block of the skew-symmetric matrix reconstructed from `c : UpperOffZero k → ZMod q`. -/
private def offZeroMatrix (c : UpperOffZero k → ZMod q)
    (u w : {x : Fin k // 1 ≤ x.val}) : ZMod q :=
  if hlt : u.val.val < w.val.val then c ⟨(u.val, w.val), u.property, hlt⟩
  else if hgt : w.val.val < u.val.val then -c ⟨(w.val, u.val), w.property, hgt⟩
  else 0

private theorem offZeroMatrix_diag (c : UpperOffZero k → ZMod q)
    (u : {x : Fin k // 1 ≤ x.val}) : offZeroMatrix c u u = 0 := by
  simp [offZeroMatrix]

private theorem offZeroMatrix_skew (c : UpperOffZero k → ZMod q)
    (u w : {x : Fin k // 1 ≤ x.val}) : offZeroMatrix c u w + offZeroMatrix c w u = 0 := by
  by_cases h1 : u.val.val < w.val.val
  · have h2 : ¬ w.val.val < u.val.val := not_lt_of_gt h1
    simp [offZeroMatrix, h1, h2]
  · by_cases h2 : w.val.val < u.val.val
    · simp [offZeroMatrix, h1, h2]
    · simp [offZeroMatrix, h1, h2]

/-- Full `k × k` skew-symmetric zero-row-sum matrix reconstructed from
`c : UpperOffZero k → ZMod q`. Row `0` and column `0` are uniquely forced by the row-sum `= 0`
equations. -/
private def fullMatrix (c : UpperOffZero k → ZMod q) (u w : Fin k) : ZMod q :=
  if hu : 1 ≤ u.val then
    if hw : 1 ≤ w.val then offZeroMatrix c ⟨u, hu⟩ ⟨w, hw⟩
    else -∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c ⟨u, hu⟩ x
  else
    if hw : 1 ≤ w.val then ∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c ⟨w, hw⟩ x
    else 0

private theorem fullMatrix_diag (c : UpperOffZero k → ZMod q) (u : Fin k) :
    fullMatrix c u u = 0 := by
  by_cases hu : 1 ≤ u.val
  · simp [fullMatrix, hu, offZeroMatrix_diag]
  · simp [fullMatrix, hu]

private theorem fullMatrix_skew (c : UpperOffZero k → ZMod q) (u w : Fin k) :
    fullMatrix c u w + fullMatrix c w u = 0 := by
  by_cases hu : 1 ≤ u.val <;> by_cases hw : 1 ≤ w.val
  · simp [fullMatrix, hu, hw, offZeroMatrix_skew]
  · simp [fullMatrix, hu, hw]
  · simp [fullMatrix, hu, hw]
  · simp [fullMatrix, hu, hw]

private theorem ne_zero_iff_one_le (hk : 2 ≤ k) (w : Fin k) :
    w ≠ ⟨0, by omega⟩ ↔ 1 ≤ w.val := by
  rw [ne_eq, Fin.ext_iff]
  dsimp only
  omega

private theorem fullMatrix_row_sum (hk : 2 ≤ k) (c : UpperOffZero k → ZMod q) (u : Fin k) :
    ∑ w : Fin k, fullMatrix c u w = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ ⟨0, by omega⟩]
  have hreidx : ∑ w : {w : Fin k // w ≠ ⟨0, by omega⟩}, fullMatrix c u w.val =
      ∑ x : {x : Fin k // 1 ≤ x.val}, fullMatrix c u x.val :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight (ne_zero_iff_one_le hk)) _ _ (fun _ => rfl)
  rw [hreidx]
  have h0 : ¬ 1 ≤ (⟨0, by omega⟩ : Fin k).val := Nat.not_succ_le_zero 0
  by_cases hu : 1 ≤ u.val
  · simp only [fullMatrix, hu, h0, ↓reduceDIte]
    have hsub : (fun x : {x : Fin k // 1 ≤ x.val} =>
        if hx : 1 ≤ x.val.val then offZeroMatrix c ⟨u, hu⟩ ⟨x.val, hx⟩
        else -∑ y : {y : Fin k // 1 ≤ y.val}, offZeroMatrix c ⟨u, hu⟩ y) =
        fun x => offZeroMatrix c ⟨u, hu⟩ x :=
      funext fun x => by simp [x.property]
    rw [hsub, neg_add_cancel]
  · simp only [fullMatrix, hu, h0, ↓reduceDIte, zero_add]
    have hsub : (fun x : {x : Fin k // 1 ≤ x.val} =>
        if hx : 1 ≤ x.val.val then ∑ y : {y : Fin k // 1 ≤ y.val}, offZeroMatrix c ⟨x.val, hx⟩ y
        else 0) =
        fun x => ∑ y : {y : Fin k // 1 ≤ y.val}, offZeroMatrix c x y :=
      funext fun x => by simp [x.property]
    rw [hsub]
    exact sum_sum_eq_zero_of_skew (offZeroMatrix c) (offZeroMatrix_diag c) (offZeroMatrix_skew c)

private def vertOfUpper (hk : 2 ≤ k) (c : UpperOffZero k → ZMod q) (u : Fin k) :
    ZqCfiVert k q 0 :=
  ⟨u, ⟨fun w => fullMatrix c u w.val, by
    have hrow := fullMatrix_row_sum hk c u
    rw [Fintype.sum_eq_add_sum_subtype_ne _ u, fullMatrix_diag c u, zero_add] at hrow
    exact hrow⟩⟩

private def cliqueOfUpper (hk : 2 ≤ k) (c : UpperOffZero k → ZMod q) :
    Finset (ZqCfiVert k q 0) :=
  univ.image (vertOfUpper hk c)

open Classical in
private theorem cliqueOfUpper_mem (hk : 2 ≤ k) [NeZero q] (c : UpperOffZero k → ZMod q) :
    cliqueOfUpper hk c ∈ (zqCfiGraph k q 0).cliqueFinset k := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    rcases mem_image.1 hx with ⟨u, -, rfl⟩
    rcases mem_image.1 hy with ⟨w, -, rfl⟩
    have huw : u ≠ w := fun heq => hne (heq ▸ rfl)
    exact zqCfiGraph_adj_iff.2 ⟨huw, fullMatrix_skew c u w⟩
  · rw [cliqueOfUpper, Finset.card_image_of_injective _ (fun u w h => congrArg Sigma.fst h),
      Finset.card_univ, Fintype.card_fin]

private theorem cliqueOfUpper_inj (hk : 2 ≤ k) {c₁ c₂ : UpperOffZero k → ZMod q}
    (hcl : cliqueOfUpper hk c₁ = cliqueOfUpper hk c₂) : c₁ = c₂ := by
  funext ⟨⟨u, w⟩, hu, hlt⟩
  have hu1 : vertOfUpper hk c₁ u ∈ cliqueOfUpper hk c₁ := mem_image.2 ⟨u, mem_univ u, rfl⟩
  rw [hcl] at hu1
  rcases mem_image.1 hu1 with ⟨u', -, heq'⟩
  have huu' : u' = u := congrArg Sigma.fst heq'
  subst u'
  have h2 := eq_of_heq (Sigma.mk.inj heq').2
  have hval := congrFun (congrArg Subtype.val h2) ⟨w, fun h => lt_irrefl _ (h ▸ hlt)⟩
  have hw : 1 ≤ w.val := Nat.le_trans hu (Nat.le_of_lt hlt)
  simpa only [vertOfUpper, fullMatrix, hu, hw, ↓reduceDIte, offZeroMatrix, hlt] using hval.symm

open Classical in
private theorem fullMatrix_eq_cliqueMatrix (hk : 2 ≤ k) [NeZero q]
    {s : Finset (ZqCfiVert k q 0)} (hs : s ∈ (zqCfiGraph k q 0).cliqueFinset k)
    (u w : Fin k) :
    fullMatrix (fun p : UpperOffZero k => cliqueMatrix hs p.val.1 p.val.2) u w =
      cliqueMatrix hs u w := by
  let c : UpperOffZero k → ZMod q := fun p => cliqueMatrix hs p.val.1 p.val.2
  -- First show the off-zero block `1 ≤ a, b` matches `cliqueMatrix hs` by skew-symmetry.
  have hoff : ∀ a b : {x : Fin k // 1 ≤ x.val},
      offZeroMatrix c a b = cliqueMatrix hs a.val b.val := fun a b => by
    by_cases h1 : a.val.val < b.val.val
    · simp [offZeroMatrix, h1, c]
    · by_cases h2 : b.val.val < a.val.val
      · simp only [offZeroMatrix, h1, h2, ↓reduceDIte, c]
        exact (eq_neg_of_add_eq_zero_right (cliqueMatrix_skew hs b.val a.val)).symm
      · have hab : a = b := Subtype.ext (Fin.ext (by omega))
        subst hab
        rw [offZeroMatrix_diag, cliqueMatrix_diag]
  -- Next deduce column `0` entries from the zero row-sum condition on `cliqueMatrix hs`.
  have hcol0 : ∀ a : {x : Fin k // 1 ≤ x.val}, ∀ b : Fin k, ¬ 1 ≤ b.val →
      -∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c a x = cliqueMatrix hs a.val b := by
    intro a b hb
    have hb0 : b = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.1 (Nat.lt_of_not_ge hb))
    rw [hb0]
    have hrow := cliqueMatrix_row_sum hs a.val
    rw [Pi.zero_apply, Fintype.sum_eq_add_sum_subtype_ne _ ⟨0, by omega⟩] at hrow
    have hreidx : ∑ x : {x : Fin k // x ≠ ⟨0, by omega⟩}, cliqueMatrix hs a.val x.val =
        ∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c a x :=
      Fintype.sum_equiv (Equiv.subtypeEquivRight (ne_zero_iff_one_le hk)) _ _
        (fun x => (hoff a ⟨x.val, (ne_zero_iff_one_le hk x.val).1 x.property⟩).symm)
    rw [hreidx] at hrow
    exact (eq_neg_of_add_eq_zero_left hrow).symm
  -- Assemble the four block cases depending on whether `u` and `w` are `0`.
  by_cases hu : 1 ≤ u.val <;> by_cases hw : 1 ≤ w.val
  · simp only [fullMatrix, hu, hw, ↓reduceDIte]
    exact hoff ⟨u, hu⟩ ⟨w, hw⟩
  · simp only [fullMatrix, hu, hw, ↓reduceDIte]
    exact hcol0 ⟨u, hu⟩ w hw
  · simp only [fullMatrix, hu, hw, ↓reduceDIte]
    have h1 := hcol0 ⟨w, hw⟩ u hu
    have h2 := cliqueMatrix_skew hs u w
    calc ∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c ⟨w, hw⟩ x
        = -(-∑ x : {x : Fin k // 1 ≤ x.val}, offZeroMatrix c ⟨w, hw⟩ x) := (neg_neg _).symm
      _ = -cliqueMatrix hs w u := congrArg Neg.neg h1
      _ = cliqueMatrix hs u w := (eq_neg_of_add_eq_zero_left h2).symm
  · have huw : u = w := Fin.ext (by omega)
    subst huw
    rw [fullMatrix_diag, cliqueMatrix_diag]

end UpperTriangular

open Classical in
/-- Exact `k`-clique count of the untwisted `ℤ_q`-CFI graph (`k ≥ 2, q ≥ 1`):
`#((zqCfiGraph k q 0).cliqueFinset k) = q ^ (k - 1).choose 2`. -/
theorem card_cliqueFinset_zqCfiGraph_zero {k q : ℕ} (hk : 2 ≤ k) [NeZero q] :
    #((zqCfiGraph k q 0).cliqueFinset k) = q ^ (k - 1).choose 2 := by
  have heq : #((zqCfiGraph k q 0).cliqueFinset k) =
      #(univ : Finset (UpperOffZero k → ZMod q)) := by
    symm
    refine Finset.card_bij (fun c _ => cliqueOfUpper hk c)
      (fun c _ => cliqueOfUpper_mem hk c) (fun _ _ _ _ h => cliqueOfUpper_inj hk h) ?_
    intro s hs
    let c : UpperOffZero k → ZMod q := fun p => cliqueMatrix hs p.val.1 p.val.2
    refine ⟨c, mem_univ c, ?_⟩
    have hver : ∀ u : Fin k, vertOfUpper hk c u = cliqueSection hs u := fun u =>
      zqCfiVert_ext (cliqueSection_fst hs u).symm fun w hw => by
        change fullMatrix c u w = _
        have huw : u ≠ w := fun h => hw h.symm
        rw [fullMatrix_eq_cliqueMatrix hk hs u w]
        simp [cliqueMatrix, huw]
    ext x
    constructor
    · intro hx
      rcases mem_image.1 hx with ⟨u, -, rfl⟩
      rw [hver u]
      exact cliqueSection_mem hs u
    · intro hx
      have hsec : x = cliqueSection hs x.1 :=
        clique_injOn_fst hs hx (cliqueSection_mem hs x.1) (cliqueSection_fst hs x.1).symm
      exact mem_image.2 ⟨x.1, mem_univ x.1, (hver x.1).trans hsec.symm⟩
  rw [heq, Finset.card_univ, Fintype.card_fun, ZMod.card, card_upperOffZero]

end ZqCfiCliques

/-! ### `(k - 1)`-pebble bijective game and `C^{k-1}_{∞ω}` lower bound -/

section ZqCfiPebbleGame

open Cslib.Logic.FO

private theorem sum_add_piSingle {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G]
    (α : ι → G) (w : ι) (c : G) :
    ∑ z, (α + Pi.single (M := fun _ => G) w c) z = (∑ z, α z) + c := by
  simp [Finset.sum_add_distrib]

private theorem sum_sub_piSingle {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    (α : ι → G) (w : ι) (c : G) :
    ∑ z, (α - Pi.single (M := fun _ => G) w c) z = (∑ z, α z) - c := by
  simp [Finset.sum_sub_distrib]

section FiberShifts

variable {k q : ℕ}

/-- Retype a vertex of `zqCfiGraph k q 0` lying outside fiber `u` as a vertex of
`zqCfiGraph k q (Pi.single u 1)`. -/
private def castAway (u : Fin k) (x : ZqCfiVert k q 0) (hx : x.1 ≠ u) :
    ZqCfiVert k q (Pi.single u 1) :=
  ⟨x.1, ⟨x.2.val, by rw [x.2.property, Pi.zero_apply, Pi.single_eq_of_ne hx]⟩⟩

private theorem castAway_inj {u : Fin k} {x y : ZqCfiVert k q 0}
    {hx : x.1 ≠ u} {hy : y.1 ≠ u} :
    castAway u x hx = castAway u y hy ↔ x = y := by
  constructor
  · intro h
    rcases x with ⟨ux, ⟨αx, hαx⟩⟩
    rcases y with ⟨uy, ⟨αy, hαy⟩⟩
    simp only [castAway] at h
    have hu : ux = uy := congrArg Sigma.fst h
    subst hu
    have hα : αx = αy := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
    subst hα
    rfl
  · rintro rfl
    rfl

private theorem castAway_adj_iff {u : Fin k} {x y : ZqCfiVert k q 0}
    {hx : x.1 ≠ u} {hy : y.1 ≠ u} :
    (zqCfiGraph k q (Pi.single u 1)).Adj (castAway u x hx) (castAway u y hy) ↔
      (zqCfiGraph k q 0).Adj x y := by
  rcases x with ⟨ux, α⟩
  rcases y with ⟨uy, β⟩
  exact Iff.rfl

variable (u w : Fin k) (h : u ≠ w)

private def shiftFiberFun (x : ZqCfiVert k q 0) : ZqCfiVert k q (Pi.single u 1) :=
  if hx : x.1 = u then
    ⟨u, ⟨(fun z : {z : Fin k // z ≠ u} => x.2.val ⟨z.val, hx.symm ▸ z.property⟩) +
        Pi.single ⟨w, h.symm⟩ 1, by
      rcases x with ⟨ux, ⟨α, hα⟩⟩
      dsimp only at hx
      subst hx
      rw [sum_add_piSingle, hα, Pi.zero_apply, zero_add, Pi.single_eq_same]⟩⟩
  else castAway u x hx

private def shiftFiberInv (y : ZqCfiVert k q (Pi.single u 1)) : ZqCfiVert k q 0 :=
  if hy : y.1 = u then
    ⟨u, ⟨(fun z : {z : Fin k // z ≠ u} => y.2.val ⟨z.val, hy.symm ▸ z.property⟩) -
        Pi.single ⟨w, h.symm⟩ 1, by
      rcases y with ⟨uy, ⟨β, hβ⟩⟩
      dsimp only at hy
      subst hy
      rw [sum_sub_piSingle, hβ, Pi.single_eq_same, sub_self, Pi.zero_apply]⟩⟩
  else ⟨y.1, ⟨y.2.val, by rw [y.2.property, Pi.single_eq_of_ne hy, Pi.zero_apply]⟩⟩

private theorem shiftFiber_left_inv (x : ZqCfiVert k q 0) :
    shiftFiberInv u w h (shiftFiberFun u w h x) = x := by
  rcases x with ⟨ux, ⟨α, hα⟩⟩
  by_cases hx : ux = u
  · subst ux
    have h1 : shiftFiberFun u w h ⟨u, ⟨α, hα⟩⟩ =
        ⟨u, ⟨α + Pi.single ⟨w, h.symm⟩ 1, by
          rw [sum_add_piSingle, hα, Pi.zero_apply, zero_add, Pi.single_eq_same]⟩⟩ := by
      simp [shiftFiberFun]
    rw [h1]
    simp only [shiftFiberInv, ↓reduceDIte]
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (add_sub_cancel_right α _)))
  · have h1 : shiftFiberFun u w h ⟨ux, ⟨α, hα⟩⟩ = castAway u ⟨ux, ⟨α, hα⟩⟩ hx := by
      simp [shiftFiberFun, hx]
    rw [h1]
    simp only [shiftFiberInv, castAway, hx, ↓reduceDIte]
    rfl

private theorem shiftFiber_right_inv (y : ZqCfiVert k q (Pi.single u 1)) :
    shiftFiberFun u w h (shiftFiberInv u w h y) = y := by
  rcases y with ⟨uy, ⟨β, hβ⟩⟩
  by_cases hy : uy = u
  · subst uy
    have h1 : shiftFiberInv u w h ⟨u, ⟨β, hβ⟩⟩ =
        ⟨u, ⟨β - Pi.single ⟨w, h.symm⟩ 1, by
          rw [sum_sub_piSingle, hβ, Pi.single_eq_same, sub_self, Pi.zero_apply]⟩⟩ := by
      simp [shiftFiberInv]
    rw [h1]
    simp only [shiftFiberFun, ↓reduceDIte]
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (sub_add_cancel β _)))
  · have h1 : shiftFiberInv u w h ⟨uy, ⟨β, hβ⟩⟩ =
        ⟨uy, ⟨β, by rw [hβ, Pi.single_eq_of_ne hy, Pi.zero_apply]⟩⟩ := by
      simp [shiftFiberInv, hy]
    rw [h1]
    simp [shiftFiberFun, castAway, hy]

/-- Coordinate bijection `ZqCfiVert k q 0 ≃ ZqCfiVert k q (Pi.single u 1)` shifting fiber `u`
along direction `w ≠ u` by `+1` and leaving every other fiber untouched. -/
private def shiftFiber : ZqCfiVert k q 0 ≃ ZqCfiVert k q (Pi.single u 1) where
  toFun := shiftFiberFun u w h
  invFun := shiftFiberInv u w h
  left_inv := shiftFiber_left_inv u w h
  right_inv := shiftFiber_right_inv u w h

private theorem shiftFiber_of_ne (x : ZqCfiVert k q 0) (hx : x.1 ≠ u) :
    shiftFiber u w h x = castAway u x hx := by
  simp [shiftFiber, shiftFiberFun, hx]

/-- Forward map of the edge-shift isomorphism moving a unit charge from `u` to `w`. -/
private def singleShiftFun (x : ZqCfiVert k q (Pi.single u 1)) :
    ZqCfiVert k q (Pi.single w 1) :=
  if hu : x.1 = u then
    ⟨u, ⟨(fun z : {z : Fin k // z ≠ u} => x.2.val ⟨z.val, hu.symm ▸ z.property⟩) -
        Pi.single ⟨w, h.symm⟩ 1, by
      rcases x with ⟨ux, ⟨α, hα⟩⟩
      dsimp only at hu
      subst hu
      rw [sum_sub_piSingle, hα, Pi.single_eq_same, sub_self, Pi.single_eq_of_ne h]⟩⟩
  else if hw : x.1 = w then
    ⟨w, ⟨(fun z : {z : Fin k // z ≠ w} => x.2.val ⟨z.val, hw.symm ▸ z.property⟩) +
        Pi.single ⟨u, h⟩ 1, by
      rcases x with ⟨ux, ⟨α, hα⟩⟩
      dsimp only at hw
      subst hw
      rw [sum_add_piSingle, hα, Pi.single_eq_of_ne h.symm, zero_add, Pi.single_eq_same]⟩⟩
  else ⟨x.1, ⟨x.2.val, by
    rw [x.2.property, Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hw]⟩⟩

private theorem singleShiftFun_fst (x : ZqCfiVert k q (Pi.single u 1)) :
    (singleShiftFun u w h x).1 = x.1 := by
  unfold singleShiftFun
  split_ifs with hu hw
  · exact hu.symm
  · exact hw.symm
  · rfl

private theorem singleShiftFun_eval (x : ZqCfiVert k q (Pi.single u 1))
    {z : Fin k} (hz : z ≠ x.1) :
    (singleShiftFun u w h x).2.val ⟨z, (singleShiftFun_fst u w h x).symm ▸ hz⟩ =
      x.2.val ⟨z, hz⟩ +
        (if x.1 = u ∧ z = w then (-1 : ZMod q) else if x.1 = w ∧ z = u then 1 else 0) := by
  rcases x with ⟨ux, ⟨α, hα⟩⟩
  dsimp only at hz ⊢
  -- Case 1: `x` lies in fiber `u` (subtract `1` on the `w`-coordinate).
  by_cases hxu : ux = u
  · subst ux
    have hsf : singleShiftFun u w h ⟨u, ⟨α, hα⟩⟩ =
        ⟨u, ⟨α - Pi.single ⟨w, h.symm⟩ 1, by
          rw [sum_sub_piSingle, hα, Pi.single_eq_same, sub_self, Pi.single_eq_of_ne h]⟩⟩ := by
      simp [singleShiftFun]
    rw [zqCfiVert_val_eq_of_eq hsf _ hz]
    dsimp only
    rw [Pi.sub_apply]
    by_cases hzw : z = w
    · subst z
      simp [sub_eq_add_neg]
    · simp [hzw, h]
  -- Case 2: `x` lies in fiber `w` (add `1` on the `u`-coordinate).
  · by_cases hxw : ux = w
    · subst ux
      have hsf : singleShiftFun u w h ⟨w, ⟨α, hα⟩⟩ =
          ⟨w, ⟨α + Pi.single ⟨u, h⟩ 1, by
            rw [sum_add_piSingle, hα, Pi.single_eq_of_ne h.symm, zero_add,
              Pi.single_eq_same]⟩⟩ := by
        simp [singleShiftFun, hxu]
      rw [zqCfiVert_val_eq_of_eq hsf _ hz]
      dsimp only
      rw [Pi.add_apply]
      by_cases hzu : z = u
      · subst z
        simp [hxu]
      · simp [hxu, hzu]
    -- Case 3: `x` lies outside fibers `u` and `w` (unchanged).
    · have hsf : singleShiftFun u w h ⟨ux, ⟨α, hα⟩⟩ =
          ⟨ux, ⟨α, by rw [hα, Pi.single_eq_of_ne hxu, Pi.single_eq_of_ne hxw]⟩⟩ := by
        simp [singleShiftFun, hxu, hxw]
      rw [zqCfiVert_val_eq_of_eq hsf _ hz]
      simp [hxu, hxw]

private theorem singleShiftFun_comp (x : ZqCfiVert k q (Pi.single u 1)) :
    singleShiftFun w u h.symm (singleShiftFun u w h x) = x := by
  refine zqCfiVert_ext
    ((singleShiftFun_fst w u h.symm _).trans (singleShiftFun_fst u w h x)) fun z hz => ?_
  have hz' : z ≠ (singleShiftFun u w h x).1 :=
    (singleShiftFun_fst w u h.symm _).symm ▸ hz
  have hzx : z ≠ x.1 := (singleShiftFun_fst u w h x).symm ▸ hz'
  rw [singleShiftFun_eval w u h.symm _ hz', singleShiftFun_eval u w h x hzx]
  have hfst := singleShiftFun_fst u w h x
  simp only [hfst, add_assoc]
  by_cases h1 : x.1 = u ∧ z = w
  · simp [h1.1, h1.2, h, h.symm]
  · by_cases h2 : x.1 = w ∧ z = u
    · simp [h2.1, h2.2, h, h.symm]
    · simp [h1, h2]

private theorem singleShiftFun_adj {x y : ZqCfiVert k q (Pi.single u 1)}
    (hadj : (zqCfiGraph k q (Pi.single u 1)).Adj x y) :
    (zqCfiGraph k q (Pi.single w 1)).Adj (singleShiftFun u w h x) (singleShiftFun u w h y) := by
  obtain ⟨hxy, heq⟩ := zqCfiGraph_adj_iff.1 hadj
  have hfst : (singleShiftFun u w h x).1 ≠ (singleShiftFun u w h y).1 := by
    rw [singleShiftFun_fst, singleShiftFun_fst]
    exact hxy
  refine zqCfiGraph_adj_iff.2 ⟨hfst, ?_⟩
  have he1 := singleShiftFun_eval u w h x hxy.symm
  have he2 := singleShiftFun_eval u w h y hxy
  have hsub1 : (⟨(singleShiftFun u w h y).1, hfst.symm⟩ :
      {z : Fin k // z ≠ (singleShiftFun u w h x).1}) =
      ⟨y.1, (singleShiftFun_fst u w h x).symm ▸ hxy.symm⟩ :=
    Subtype.ext (singleShiftFun_fst u w h y)
  have hsub2 : (⟨(singleShiftFun u w h x).1, hfst⟩ :
      {z : Fin k // z ≠ (singleShiftFun u w h y).1}) =
      ⟨x.1, (singleShiftFun_fst u w h y).symm ▸ hxy⟩ :=
    Subtype.ext (singleShiftFun_fst u w h x)
  rw [hsub1, hsub2, he1, he2, add_add_add_comm, heq, zero_add]
  by_cases h1 : x.1 = u ∧ y.1 = w
  · simp [h1.1, h1.2, h, h.symm]
  · by_cases h2 : x.1 = w ∧ y.1 = u
    · simp [h2.1, h2.2, h, h.symm]
    · have h1' : ¬ (y.1 = w ∧ x.1 = u) := fun hc => h1 ⟨hc.2, hc.1⟩
      have h2' : ¬ (y.1 = u ∧ x.1 = w) := fun hc => h2 ⟨hc.2, hc.1⟩
      simp [h1, h2, h1', h2']

/-- Graph isomorphism shifting the single unit charge along the edge `(u, w)` of `K_k`. -/
private def singleShiftIso :
    zqCfiGraph k q (Pi.single u 1) ≃g zqCfiGraph k q (Pi.single w 1) where
  toFun := singleShiftFun u w h
  invFun := singleShiftFun w u h.symm
  left_inv := singleShiftFun_comp u w h
  right_inv := singleShiftFun_comp w u h.symm
  map_rel_iff' := by
    intro a b
    refine ⟨fun hadj => ?_, singleShiftFun_adj u w h⟩
    have hback := singleShiftFun_adj w u h.symm (x := singleShiftFun u w h a)
      (y := singleShiftFun u w h b) hadj
    rwa [singleShiftFun_comp u w h a, singleShiftFun_comp u w h b] at hback

private theorem singleShiftIso_castAway_of_eq (x : ZqCfiVert k q 0) (hx : x.1 = u) :
    singleShiftIso w u h.symm (castAway w x (hx ▸ h)) = shiftFiber u w h x := by
  rcases x with ⟨ux, ⟨α, hα⟩⟩
  dsimp only at hx
  subst hx
  simp [singleShiftIso, singleShiftFun, castAway, shiftFiber, shiftFiberFun, h]

private theorem singleShiftIso_castAway_of_ne (x : ZqCfiVert k q 0)
    (hxu : x.1 ≠ u) (hxw : x.1 ≠ w) :
    singleShiftIso w u h.symm (castAway w x hxw) = castAway u x hxu := by
  rcases x with ⟨ux, ⟨α, hα⟩⟩
  simp [singleShiftIso, singleShiftFun, castAway, hxu, hxw]

end FiberShifts

private theorem zqCfi_backAndForth_step {k q : ℕ} (hk : 2 ≤ k) (u₀ : Fin k)
    {S : Set (Fin (k - 1))} {a : Fin (k - 1) → ZqCfiVert k q 0}
    {b : Fin (k - 1) → ZqCfiVert k q (Pi.single u₀ 1)}
    {u : Fin k} (φ : zqCfiGraph k q (Pi.single u 1) ≃g zqCfiGraph k q (Pi.single u₀ 1))
    (hS : ∀ p ∈ S, ∃ hp : (a p).1 ≠ u, b p = φ (castAway u (a p) hp)) (i : Fin (k - 1)) :
    ∃ e : ZqCfiVert k q 0 ≃ ZqCfiVert k q (Pi.single u₀ 1),
      ∀ c : ZqCfiVert k q 0,
        ∃ (u' : Fin k) (φ' : zqCfiGraph k q (Pi.single u' 1) ≃g zqCfiGraph k q (Pi.single u₀ 1)),
          ∀ p ∈ insert i S,
            ∃ hp : (Function.update a i c p).1 ≠ u',
              Function.update b i (e c) p = φ' (castAway u' (Function.update a i c p) hp) := by
  -- Pick a base coordinate `w ≠ u` not hit by any of the other `≤ k - 2` pebbled positions.
  let T : Finset (Fin k) := insert u ((univ.erase i).image fun p => (a p).1)
  have hcard : #T < #(univ : Finset (Fin k)) := by
    dsimp only [T]
    finset_card
  obtain ⟨w, -, hwT⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have huw : u ≠ w := fun heq => hwT (heq ▸ Finset.mem_insert_self u _)
  have haw : ∀ p : Fin (k - 1), p ≠ i → (a p).1 ≠ w := fun p hpi heq =>
    hwT (Finset.mem_insert_of_mem (mem_image.2 ⟨p, mem_erase.2 ⟨hpi, mem_univ p⟩, heq⟩))
  -- Offer the fiber-shifted bijection `φ ∘ shiftFiber u w`.
  refine ⟨(shiftFiber u w huw).trans φ.toEquiv, fun c => ?_⟩
  by_cases hc : c.1 = u
  -- Case 1: Spoiler chooses `c` in fiber `u` — move the defect to `w` via `singleShiftIso`.
  · refine ⟨w, (singleShiftIso w u huw.symm).trans φ, fun p hp => ?_⟩
    rcases eq_or_ne p i with rfl | hpi
    · refine ⟨?_, ?_⟩
      · rw [Function.update_self, hc]
        exact huw
      · simp only [Function.update_self]
        rw [Equiv.trans_apply, RelIso.coe_fn_toEquiv, RelIso.trans_apply,
          singleShiftIso_castAway_of_eq u w huw c hc]
    · have hpS : p ∈ S := (Set.mem_insert_iff.1 hp).resolve_left hpi
      obtain ⟨hpu, hbp⟩ := hS p hpS
      refine ⟨by update_simp using haw p hpi, ?_⟩
      simp only [Function.update_of_ne hpi, RelIso.trans_apply]
      rw [singleShiftIso_castAway_of_ne u w huw (a p) hpu (haw p hpi), hbp]
  -- Case 2: Spoiler chooses `c` outside fiber `u` — keep the defect at `u`.
  · refine ⟨u, φ, fun p hp => ?_⟩
    rcases eq_or_ne p i with rfl | hpi
    · refine ⟨?_, ?_⟩
      · rw [Function.update_self]
        exact hc
      · simp only [Function.update_self, Equiv.trans_apply, RelIso.coe_fn_toEquiv]
        rw [shiftFiber_of_ne u w huw c hc]
    · have hpS : p ∈ S := (Set.mem_insert_iff.1 hp).resolve_left hpi
      obtain ⟨hpu, hbp⟩ := hS p hpS
      refine ⟨by update_simp using hpu, ?_⟩
      simp only [Function.update_of_ne hpi, hbp]

/-- **One-sided `(k - 1)`-pebble bijective equivalence of `zqCfiGraph k q 0` and
`zqCfiGraph k q (Pi.single u₀ 1)`**: for all `k ≥ 2` and `q : ℕ`, Duplicator wins the infinite
`(k - 1)`-pebble bijective game from `∅` (base order `k = v + 1` for `v = k - 1` pebbles, reducing
the `2v + 2` complete-graph base order of `CFI.lean` to `v + 1`). This proves only the
`(k - 1)`-pebble lower bound and does not prove `k`-pebble distinguishability. -/
theorem bijPebbleWinsForever_zqCfiGraph {k q : ℕ} (hk : 2 ≤ k)
    (u₀ : Fin k) (a : Fin (k - 1) → ZqCfiVert k q 0)
    (b : Fin (k - 1) → ZqCfiVert k q (Pi.single u₀ 1)) :
    @BijPebbleWinsForever Language.graph _ _
      (zqCfiGraph k q 0).structure (zqCfiGraph k q (Pi.single u₀ 1)).structure (k - 1) ∅ a b := by
  let _ := (zqCfiGraph k q 0).structure
  let _ := (zqCfiGraph k q (Pi.single u₀ 1)).structure
  let I : Set (Fin (k - 1)) → (Fin (k - 1) → ZqCfiVert k q 0) →
      (Fin (k - 1) → ZqCfiVert k q (Pi.single u₀ 1)) → Prop :=
    fun S a b =>
      ∃ (u : Fin k) (φ : zqCfiGraph k q (Pi.single u 1) ≃g zqCfiGraph k q (Pi.single u₀ 1)),
        ∀ p ∈ S, ∃ hp : (a p).1 ≠ u, b p = φ (castAway u (a p) hp)
  have hI : IsBijPebbleBackAndForth Language.graph I := by
    refine ⟨?_, ?_⟩
    · rintro S a b ⟨u, φ, hS⟩
      refine ⟨fun p hp r hr => ?_, fun {l} R f hf => ?_⟩
      · obtain ⟨hpu, hbp⟩ := hS p hp
        obtain ⟨hru, hbr⟩ := hS r hr
        rw [hbp, hbr, φ.injective.eq_iff, castAway_inj]
      · match l, R with
        | 2, .adj =>
          obtain ⟨h0, hb0⟩ := hS (f 0) (hf 0)
          obtain ⟨h1, hb1⟩ := hS (f 1) (hf 1)
          change (zqCfiGraph k q 0).Adj (a (f 0)) (a (f 1)) ↔
            (zqCfiGraph k q (Pi.single u₀ 1)).Adj (b (f 0)) (b (f 1))
          rw [hb0, hb1, φ.map_rel_iff, castAway_adj_iff]
    · rintro S a b ⟨u, φ, hS⟩ i
      exact zqCfi_backAndForth_step hk u₀ φ hS i
  exact hI.genPebbleWinsForever ⟨u₀, SimpleGraph.Iso.refl, fun _ hp => False.elim hp⟩

private theorem map_mem_cliqueFinset_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {k : ℕ} {s : Finset V}
    (hs : s ∈ G.cliqueFinset k) :
    s.map e.toEquiv.toEmbedding ∈ H.cliqueFinset k := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hs ⊢
  refine ⟨?_, by rw [Finset.card_map, hs.2]⟩
  intro x hx y hy hne
  rcases mem_map.1 hx with ⟨u, hu, rfl⟩
  rcases mem_map.1 hy with ⟨v, hv, rfl⟩
  exact e.map_rel_iff.2 (hs.1 hu hv fun huv => hne (congrArg e.toEquiv.toEmbedding huv))

private theorem card_cliqueFinset_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    #(G.cliqueFinset k) = #(H.cliqueFinset k) := by
  refine Finset.card_bij (fun s _ => s.map e.toEquiv.toEmbedding)
    (fun _ hs => map_mem_cliqueFinset_of_iso e hs)
    (fun _ _ _ _ h => Finset.map_injective e.toEquiv.toEmbedding h) ?_
  intro t ht
  refine ⟨t.map e.symm.toEquiv.toEmbedding, map_mem_cliqueFinset_of_iso e.symm ht, ?_⟩
  ext x
  simp only [mem_map_equiv]
  change e (e.symm x) ∈ t ↔ x ∈ t
  rw [e.apply_symm_apply]

private theorem bijPebbleWinsForever_of_iso {V₀ V₁ W₀ W₁ : Type*} [Finite W₀]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (iso₀ : G₀ ≃g H₀) (iso₁ : G₁ ≃g H₁) (v : ℕ)
    (hwin : ∀ a b, @BijPebbleWinsForever Language.graph V₀ V₁ G₀.structure G₁.structure v ∅ a b)
    (a : Fin v → W₀) (b : Fin v → W₁) :
    @BijPebbleWinsForever Language.graph W₀ W₁ H₀.structure H₁.structure v ∅ a b := by
  let _ := G₀.structure
  let _ := G₁.structure
  let _ := H₀.structure
  let _ := H₁.structure
  rw [BijPebbleWinsForever, genPebbleWinsForever_iff_forall_genPebbleWins]
  intro t
  have hstep0 : BijPebbleWins Language.graph t ∅ a (iso₀.symm ∘ a) := by
    simpa only [Cslib.ForMathlib.SimpleGraph.Iso.coe_toLanguageEquiv] using
      (Cslib.ForMathlib.SimpleGraph.Iso.toLanguageEquiv iso₀.symm).genPebbleWins
        (Q := FiniteVariable.CountingQuant) t ∅ a
  have hstep1 : BijPebbleWins Language.graph t ∅ (iso₀.symm ∘ a) (iso₁.symm ∘ b) :=
    (hwin (iso₀.symm ∘ a) (iso₁.symm ∘ b)).genPebbleWins t
  have hstep2 : BijPebbleWins Language.graph t ∅ (iso₁.symm ∘ b) b := by
    have hcomp : (⇑iso₁ ∘ ⇑iso₁.symm ∘ b) = b := funext fun j => iso₁.apply_symm_apply (b j)
    simpa only [Cslib.ForMathlib.SimpleGraph.Iso.coe_toLanguageEquiv, hcomp] using
      (Cslib.ForMathlib.SimpleGraph.Iso.toLanguageEquiv iso₁).genPebbleWins
        (Q := FiniteVariable.CountingQuant) t ∅ (iso₁.symm ∘ b)
  exact (hstep0.trans hstep1).trans hstep2

open Classical in
/-- **One-sided `(k - 1)`-variable `C^{k-1}_{∞ω}` sentence undefinability lower bound for
`Clique_k` and `#K_k % m` (`k ≥ 2, m ≥ 2`)**: setting `q = m + 1` (e.g. `q = 3` for `#K_k mod 2`)
gives canonical `SimpleGraph (Fin n)` pairs with `#K_k(G₀) = (m + 1) ^ C(k - 1, 2) ≡ 1 (mod m)`
versus `#K_k(G₁) = 0` that are indistinguishable by every sentence
`φ : InfinitaryCountingFormula.{w, 0, 0} Language.graph (k - 1)` with `φ.freeVars = ∅` (via
`bijPebbleWinsForever_iff_forall_infinitaryCountingFormula`). This proves only the `(k - 1)`-pebble
lower bound and does not prove the matching `k`-pebble upper bound or `C^k_{∞ω}` definability of
`#K_k % m`. -/
theorem exists_infinitaryCounting_equiv_cliqueCount_mod {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ∃ (n : ℕ) (hn : 0 < n) (G₀ G₁ : SimpleGraph (Fin n)),
      #(G₀.cliqueFinset k) = (m + 1) ^ (k - 1).choose 2 ∧
      #(G₀.cliqueFinset k) % m = 1 ∧
      #(G₁.cliqueFinset k) = 0 ∧
      (∀ a b : Fin (k - 1) → Fin n,
        @BijPebbleWinsForever Language.graph (Fin n) (Fin n)
          G₀.structure G₁.structure (k - 1) ∅ a b) ∧
      (∀ φ : InfinitaryCountingFormula.{w, 0, 0} Language.graph (k - 1),
        φ.freeVars = ∅ →
        ((letI := G₀.structure; φ.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
         (letI := G₁.structure; φ.Realize (fun _ => (⟨0, hn⟩ : Fin n))))) := by
  -- Transport `zqCfiGraph k (m + 1) 0` and its unit-charged twin onto a shared `Fin n`.
  let q := m + 1
  have : NeZero q := ⟨by omega⟩
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (by omega)
  let u₀ : Fin k := ⟨0, by omega⟩
  let u₁ : Fin k := ⟨1, by omega⟩
  have h01 : u₀ ≠ u₁ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have : Nonempty (ZqCfiVert k q 0) :=
    ⟨⟨u₀, ⟨0, by simp⟩⟩⟩
  let n := Fintype.card (ZqCfiVert k q 0)
  have hn : 0 < n := Fintype.card_pos
  let e₀ : ZqCfiVert k q 0 ≃ Fin n := Fintype.equivFin (ZqCfiVert k q 0)
  let e₁ : ZqCfiVert k q (Pi.single u₀ 1) ≃ Fin n := (shiftFiber u₀ u₁ h01).symm.trans e₀
  let G₀ : SimpleGraph (Fin n) := (zqCfiGraph k q 0).comap e₀.symm
  let G₁ : SimpleGraph (Fin n) := (zqCfiGraph k q (Pi.single u₀ 1)).comap e₁.symm
  let iso₀ : zqCfiGraph k q 0 ≃g G₀ :=
    { toEquiv := e₀
      map_rel_iff' := by
        intro x y
        simp [G₀] }
  let iso₁ : zqCfiGraph k q (Pi.single u₀ 1) ≃g G₁ :=
    { toEquiv := e₁
      map_rel_iff' := by
        intro x y
        simp [G₁] }
  -- Transfer exact `k`-clique counts and modular congruence `(m + 1) ^ C(k - 1, 2) ≡ 1 (mod m)`.
  have hcard₀ : #(G₀.cliqueFinset k) = q ^ (k - 1).choose 2 := by
    rw [← card_cliqueFinset_of_iso iso₀ k, card_cliqueFinset_zqCfiGraph_zero hk]
  have hq_mod : q % m = 1 := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmod₀ : #(G₀.cliqueFinset k) % m = 1 := by
    calc #(G₀.cliqueFinset k) % m
        = (q % m) ^ (k - 1).choose 2 % m := by rw [hcard₀, Nat.pow_mod]
      _ = 1 % m := by rw [hq_mod, one_pow]
      _ = 1 := Nat.mod_eq_of_lt (by omega)
  have hcard₁ : #(G₁.cliqueFinset k) = 0 := by
    rw [← card_cliqueFinset_of_iso iso₁ k]
    refine card_cliqueFinset_zqCfiGraph_eq_zero ?_
    rw [Fintype.sum_pi_single']
    exact one_ne_zero
  -- Transfer the infinite `(k - 1)`-pebble win to `C^{k-1}_{∞ω}` sentences.
  have hwin : ∀ a b : Fin (k - 1) → Fin n,
      @BijPebbleWinsForever Language.graph (Fin n) (Fin n)
        G₀.structure G₁.structure (k - 1) ∅ a b :=
    bijPebbleWinsForever_of_iso iso₀ iso₁ (k - 1) (bijPebbleWinsForever_zqCfiGraph hk u₀)
  refine ⟨n, hn, G₀, G₁, hcard₀, hmod₀, hcard₁, hwin, fun φ hφ => ?_⟩
  exact (@bijPebbleWinsForever_iff_forall_infinitaryCountingFormula.{w} Language.graph
    (Fin n) (Fin n) G₀.structure G₁.structure (k - 1) _ _ ∅
    (fun _ => (⟨0, hn⟩ : Fin n)) (fun _ => (⟨0, hn⟩ : Fin n))).1
    (hwin (fun _ => ⟨0, hn⟩) (fun _ => ⟨0, hn⟩)) φ (by rw [hφ])

end ZqCfiPebbleGame

end Cslib.Logic.FO.FiniteVariable
