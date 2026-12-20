/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.LatticeTriangleGeometry

import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.LaplaceDeletionContraction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shephard–Stanley Zonotope Ehrhart, Ehrhart–Macdonald Reciprocity, and 2D Pick's Theorem

Purely algebraic, zero-`Real` (`assert_not_exists Real`) proofs of the five headline lattice-point
counting theorems for integer zonotopes and 2D lattice polygons:

1. **Shephard–Stanley Zonotope Ehrhart Theorem (`card_zonotopeLatticePts_eq_eval`):** for every
   integer generator family `V : Fin m → Fin d → ℤ` and every `t : ℕ`,
   `|(t · Z(V)) ∩ ℤ^d| = L_{Z(V)}(t) = ∑_I minorGcd(V_I) t^{|I|}`.
2. **Unimodular specialization (`card_zonotopeLatticePts_of_isUnimodular`):** when every linearly
   independent subset has `minorGcd V I = 1`, `|(t · Z(V)) ∩ ℤ^d| = ∑_{I indep} t^{|I|}`.
3. **Ehrhart–Macdonald Reciprocity (`card_zonotopeRelIntLatticePts_reciprocity`):** for every
   `V : Fin m → Fin d → ℤ` and every `t ≥ 1`,
   `|(t · Z(V)°) ∩ ℤ^d| = (-1)^{rank V} L_{Z(V)}(-t)`.
4. **2D Pick's Theorem for full-rank zonogons (`pick_zonogon`):** `2 A t² + 2 = 2 i + b`.
5. **2D Pick's Theorem for nondegenerate lattice triangles (`pick_lattice_triangle`):**
   `|det| + 2 = 2 i + b` with exact boundary count `b = g₁ + g₂ + g₃`.

## Main definitions

* `Cslib.Combinatorics.OrderedFieldConvexity.IsUnimodularGenerators`: predicate characterizing
  integer generator families whose linearly independent row subsets all have unit minor gcd.

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeLatticePts_eq_eval`: Shephard–Stanley
  zonotope Ehrhart polynomial identity.
* `Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeLatticePts_of_isUnimodular`: unimodular
  zonotope Ehrhart specialization.
* `Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeRelIntLatticePts_reciprocity`:
  Ehrhart–Macdonald reciprocity for arbitrary (possibly degenerate or non-unimodular) zonotopes.
* `Cslib.Combinatorics.OrderedFieldConvexity.pick_zonogon`: exact 2D Pick's theorem for full-rank
  integer zonogons.
* `Cslib.Combinatorics.OrderedFieldConvexity.pick_lattice_triangle`: exact 2D Pick's theorem for
  arbitrary nondegenerate lattice triangles.

## Implementation notes

The five primary headline theorems share this single defining module so that the results registry
entry `shephard-stanley-zonotope-ehrhart-reciprocity-pick` records one defining module. Both
`card_zonotopeLatticePts_eq_eval` and `card_zonotopeRelIntLatticePts_reciprocity` proceed by
induction on the generator count `m`, combining `GL(d, ℤ)` reduction
(`exists_unimodular_vec_to_last`), Fourier–Motzkin fiber interval bounds, 1D rational Minkowski-sum
identities, uniform linear fiberwise summation (`card_eq_fiberwise_linear`), and Laplace
deletion–contraction.

## References

* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974 [Shephard1974].
* R. P. Stanley, *A zonotope associated with graphical degree sequences*, in *Applied Geometry
  and Discrete Mathematics*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 4:555–570, AMS,
  1991 [Stanley1991].
* I. G. Macdonald, *Polynomials associated with finite cell-complexes*, J. London Math. Soc. (2)
  4:181–192, 1971 [Macdonald1971].
* G. Pick, *Geometrisches zur Zahlenlehre*, Sitzungsber. Lotos Prag 19:311–319, 1899 [Pick1899].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

/-! ### 1D Rational Intervals, Minkowski Sums, and Fiber Decomposition Helpers -/

section FiberInductionHelpers

/-- Exact count of integers in the closed rational interval `[a, b]` (`a ≤ b`). -/
private theorem card_int_Icc_rat (a b : ℚ) (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := by
  have hltQ : (⌈a⌉ : ℚ) - 1 < (⌊b⌋ : ℚ) + 1 := by
    linarith [Int.ceil_lt_add_one a, Int.lt_floor_add_one b]
  have hlt : ⌈a⌉ - 1 < ⌊b⌋ + 1 := by exact_mod_cast hltQ
  rw [Int.card_Icc]
  omega

/-- Exact count of integers in the open rational interval `(a, b)` (`a < b`). -/
private theorem card_int_Ioo_rat (a b : ℚ) (hab : a < b) :
    ((Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1)).card : ℤ) = ⌈b⌉ - ⌊a⌋ - 1 := by
  have hlt : ⌊a⌋ < ⌈b⌉ := by
    exact_mod_cast lt_of_le_of_lt (Int.floor_le a) (lt_of_lt_of_le hab (Int.le_ceil b))
  rw [Int.card_Icc]
  omega

/-- Open-interval integer count shifted by a positive integer `t * g`:
`|(a, b + t * g) ∩ ℤ| = ⌈b⌉ - ⌊a⌋ - 1 + t * g`. -/
private theorem card_int_Ioo_add_natMul (a b : ℚ) {t g : ℕ} (ht : 1 ≤ t) (hg : 0 < g)
    (hab : a ≤ b) :
    ((Finset.Icc (⌊a⌋ + 1) (⌈b + (t : ℚ) * (g : ℚ)⌉ - 1)).card : ℤ) =
      ⌈b⌉ - ⌊a⌋ - 1 + (t : ℤ) * (g : ℤ) := by
  have htgQ : (0 : ℚ) < (t : ℚ) * (g : ℚ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hg)
  rw [card_int_Ioo_rat a (b + (t : ℚ) * (g : ℚ)) (by linarith)]
  have hcl : ⌈b + (t : ℚ) * (g : ℚ)⌉ = ⌈b⌉ + (t : ℤ) * (g : ℤ) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using Int.ceil_add_intCast b ((t : ℤ) * (g : ℤ))
  rw [hcl]
  ring

/-- Membership in `Finset.Icc ⌈a⌉ ⌊b⌋` characterizes integers in `[a, b]`. -/
private theorem mem_Icc_ceil_floor_iff (a b : ℚ) (n : ℤ) :
    n ∈ Finset.Icc ⌈a⌉ ⌊b⌋ ↔ a ≤ (n : ℚ) ∧ (n : ℚ) ≤ b := by
  simp only [Finset.mem_Icc, Int.ceil_le, Int.le_floor]

/-- Membership in `Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1)` characterizes integers in `(a, b)`. -/
private theorem mem_Icc_floor_ceil_open_iff (a b : ℚ) (n : ℤ) :
    n ∈ Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1) ↔ a < (n : ℚ) ∧ (n : ℚ) < b := by
  simp only [Finset.mem_Icc, Int.add_one_le_iff, Int.le_sub_one_iff, Int.floor_lt, Int.lt_ceil]

/-- 1D closed rational Minkowski sum `[a, b] + [0, t] · g = [a, b + t * g]`. -/
private theorem exists_add_mul_Icc_iff {a b x t g : ℚ} (hab : a ≤ b) (ht : 0 ≤ t) (hg : 0 < g) :
    a ≤ x ∧ x ≤ b + t * g ↔
      ∃ y s : ℚ, (a ≤ y ∧ y ≤ b) ∧ (0 ≤ s ∧ s ≤ t) ∧ x = y + s * g := by
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨min b x, (x - min b x) / g, ⟨le_min hab hlo, min_le_left _ _⟩,
      ⟨div_nonneg (sub_nonneg.mpr (min_le_right _ _)) hg.le, (div_le_iff₀ hg).mpr ?_⟩, ?_⟩
    · rcases le_total b x with hbn | hnb
      · rw [min_eq_left hbn]
        linarith
      · rw [min_eq_right hnb, sub_self]
        exact mul_nonneg ht hg.le
    · rw [div_mul_cancel₀ _ hg.ne']
      ring
  · rintro ⟨y, s, ⟨hya, hyb⟩, ⟨hs0, hst⟩, rfl⟩
    exact ⟨by linarith [mul_nonneg hs0 hg.le],
      by linarith [mul_le_mul_of_nonneg_right hst hg.le]⟩

/-- 1D open rational Minkowski sum `(a, b) + (0, t) · g = (a, b + t * g)`. -/
private theorem exists_add_mul_Ioo_iff {a b x t g : ℚ} (hab : a < b) (ht : 0 < t) (hg : 0 < g) :
    a < x ∧ x < b + t * g ↔
      ∃ y s : ℚ, (a < y ∧ y < b) ∧ (0 < s ∧ s < t) ∧ x = y + s * g := by
  constructor
  · rintro ⟨hlo, hhi⟩
    obtain ⟨y, hlo_y, hy_hi⟩ := exists_between (show max a (x - t * g) < min b x from
      max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨hab, hlo⟩,
        lt_min_iff.mpr ⟨by linarith, by linarith [mul_pos ht hg]⟩⟩)
    rw [max_lt_iff] at hlo_y
    rw [lt_min_iff] at hy_hi
    refine ⟨y, (x - y) / g, ⟨hlo_y.1, hy_hi.1⟩,
      ⟨div_pos (sub_pos.mpr hy_hi.2) hg, (div_lt_iff₀ hg).mpr (by linarith [hlo_y.2])⟩, ?_⟩
    rw [div_mul_cancel₀ _ hg.ne']
    ring
  · rintro ⟨y, s, ⟨hya, hyb⟩, ⟨hs0, hst⟩, rfl⟩
    exact ⟨by linarith [mul_pos hs0 hg], by linarith [mul_lt_mul_of_pos_right hst hg]⟩

/-- Sum a uniform linear fiberwise relation `|S₁_b| = s * |S₂_b| + c` over `b ∈ S_pi`. -/
private theorem card_eq_fiberwise_linear {α β : Type*} [DecidableEq β]
    (S₁ S₂ : Finset α) (S_pi : Finset β) (f : α → β) (s c : ℤ)
    (h₁ : ∀ a ∈ S₁, f a ∈ S_pi) (h₂ : ∀ a ∈ S₂, f a ∈ S_pi)
    (hfib : ∀ b ∈ S_pi,
      ((S₁.filter fun a => f a = b).card : ℤ) =
        s * ((S₂.filter fun a => f a = b).card : ℤ) + c) :
    (S₁.card : ℤ) = s * (S₂.card : ℤ) + c * (S_pi.card : ℤ) := by
  rw [Finset.card_eq_sum_card_fiberwise h₁, Finset.card_eq_sum_card_fiberwise h₂,
    Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hfib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm c]

private theorem eval_zonotopeEhrhartPoly_fin0 {d : ℕ} (V : Fin 0 → Fin d → ℤ) (x : ℤ) :
    (zonotopeEhrhartPoly V).eval x = 1 := by
  rw [eval_zonotopeEhrhartPoly]
  have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Finset.eq_empty_of_isEmpty I
  rw [huniv, Finset.sum_singleton, minorGcd_empty]
  simp

private theorem card_fiber_eq_of_iff_last {d' : ℕ} (S : Finset (Fin (d' + 1) → ℤ))
    (x' : Fin d' → ℤ) (T : Finset ℤ)
    (hfwd : ∀ z ∈ S, (fun j : Fin d' => z j.castSucc) = x' → z (Fin.last d') ∈ T)
    (hbwd : ∀ n ∈ T, Fin.snoc x' n ∈ S) :
    (S.filter fun z => (fun j : Fin d' => z j.castSucc) = x').card = T.card := by
  refine Finset.card_bij (fun z _ => z (Fin.last d'))
    (fun z hz => let h := Finset.mem_filter.mp hz
      hfwd z h.1 h.2)
    (fun z₁ hz₁ z₂ hz₂ hlast_eq => funext fun j =>
      Fin.lastCases hlast_eq
        (fun j' => congrFun ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm)
          j') j)
    (fun n hn => ⟨Fin.snoc x' n,
      Finset.mem_filter.mpr ⟨hbwd n hn, funext fun j' => by simp⟩, by simp⟩)

private theorem snoc_last_basis_decomp {m d' : ℕ} {W : Fin (m + 1) → Fin (d' + 1) → ℤ} {g : ℕ}
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    {lam : Fin (m + 1) → ℚ} {z : Fin (d' + 1) → ℤ}
    (heq : ∀ j : Fin (d' + 1), (z j : ℚ) = ∑ i : Fin (m + 1), lam i * (W i j : ℚ)) :
    (∀ j : Fin d', (z j.castSucc : ℚ) =
      ∑ i : Fin m, lam i.castSucc * (W i.castSucc j.castSucc : ℚ)) ∧
    (z (Fin.last d') : ℚ) =
      (∑ i : Fin m, lam i.castSucc * (W i.castSucc (Fin.last d') : ℚ)) +
        lam (Fin.last m) * (g : ℚ) := by
  refine ⟨fun j => ?_, ?_⟩
  · simpa [Fin.sum_univ_castSucc, hWlast, (Fin.castSucc_lt_last j).ne] using heq j.castSucc
  · simpa [Fin.sum_univ_castSucc, hWlast] using heq (Fin.last d')

private theorem snoc_last_basis_build {m d' : ℕ} {W : Fin (m + 1) → Fin (d' + 1) → ℤ} {g : ℕ}
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    {lam' : Fin m → ℚ} {s : ℚ} {x' : Fin d' → ℤ} {n : ℤ}
    (hproj : ∀ j : Fin d', (x' j : ℚ) =
      ∑ i : Fin m, lam' i * (W i.castSucc j.castSucc : ℚ))
    (hlast : (n : ℚ) =
      (∑ i : Fin m, lam' i * (W i.castSucc (Fin.last d') : ℚ)) + s * (g : ℚ)) :
    ∀ j : Fin (d' + 1),
      ((Fin.snoc x' n : Fin (d' + 1) → ℤ) j : ℚ) =
        ∑ i : Fin (m + 1), (Fin.snoc lam' s : Fin (m + 1) → ℚ) i * (W i j : ℚ) := fun j => by
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, hWlast]
  refine Fin.lastCases (by simpa using hlast) (fun j' => ?_) j
  simpa [(Fin.castSucc_lt_last j').ne] using hproj j'

private theorem snoc_coord_build {m d' : ℕ} {W' : Fin m → Fin (d' + 1) → ℤ}
    {lam : Fin m → ℚ} {x' : Fin d' → ℤ} {n : ℤ}
    (hproj : ∀ j : Fin d', (x' j : ℚ) = ∑ i : Fin m, lam i * (W' i j.castSucc : ℚ))
    (hlast : (n : ℚ) = ∑ i : Fin m, lam i * (W' i (Fin.last d') : ℚ)) :
    ∀ j : Fin (d' + 1),
      ((Fin.snoc x' n : Fin (d' + 1) → ℤ) j : ℚ) = ∑ i : Fin m, lam i * (W' i j : ℚ) :=
  fun j => Fin.lastCases (by simpa using hlast) (fun j' => by simpa using hproj j') j

private theorem fin0_zonotope_eq_singleton {d : ℕ} (V : Fin 0 → Fin d → ℤ)
    (S : Finset (Fin d → ℤ)) (P : (Fin 0 → ℚ) → Prop) (hP0 : P Fin.elim0)
    (hmem : ∀ z, z ∈ S ↔ ∃ lam : Fin 0 → ℚ, P lam ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin 0, lam i * (V i j : ℚ)) :
    S = {0} := by
  ext z
  rw [hmem z, Finset.mem_singleton]
  refine ⟨fun ⟨_, _, heq⟩ => funext fun j => ?_, fun h => h ▸ ⟨Fin.elim0, hP0, fun _ => by simp⟩⟩
  have hj : (z j : ℚ) = 0 := by simpa using heq j
  exact_mod_cast hj

private theorem snoc_zero_zonotope_eq {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hv0 : V (Fin.last m) = 0) (S S' : Finset (Fin d → ℤ)) (Q : ℚ → Prop)
    (s0 : ℚ) (hs0 : Q s0)
    (hmem : ∀ z, z ∈ S ↔ ∃ lam : Fin (m + 1) → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin (m + 1), lam i * (V i j : ℚ))
    (hmem' : ∀ z, z ∈ S' ↔ ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i.castSucc j : ℚ)) :
    S = S' := by
  ext z
  rw [hmem z, hmem' z]
  constructor
  · rintro ⟨lam, hlam, heq⟩
    exact ⟨fun i => lam i.castSucc, fun i => hlam i.castSucc, fun j => by
      simpa [Fin.sum_univ_castSucc, hv0] using heq j⟩
  · rintro ⟨lam', hlam', heq⟩
    refine ⟨Fin.snoc lam' s0, fun i =>
      Fin.lastCases (by simpa using hs0) (fun i' => by simpa using hlam' i') i, fun j => ?_⟩
    simp [Fin.sum_univ_castSucc, hv0, heq j]

private theorem zonotope_proj_maps_of_last_basis {m d' : ℕ}
    {W : Fin (m + 1) → Fin (d' + 1) → ℤ} {g : ℕ}
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (S_W S_W' : Finset (Fin (d' + 1) → ℤ)) (S_pi : Finset (Fin d' → ℤ)) (Q : ℚ → Prop)
    (hW : ∀ z, z ∈ S_W ↔ ∃ lam : Fin (m + 1) → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin (d' + 1), (z j : ℚ) = ∑ i : Fin (m + 1), lam i * (W i j : ℚ))
    (hW' : ∀ z, z ∈ S_W' ↔ ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin (d' + 1), (z j : ℚ) = ∑ i : Fin m, lam i * (W i.castSucc j : ℚ))
    (hpi : ∀ x', x' ∈ S_pi ↔ ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j : Fin d', (x' j : ℚ) = ∑ i : Fin m, lam i * (W i.castSucc j.castSucc : ℚ)) :
    (∀ z ∈ S_W, (fun j : Fin d' => z j.castSucc) ∈ S_pi) ∧
    (∀ z ∈ S_W', (fun j : Fin d' => z j.castSucc) ∈ S_pi) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨lam, hlam, heq⟩ := (hW z).mp hz
    exact (hpi _).mpr ⟨fun i => lam i.castSucc, fun i => hlam i.castSucc,
      (snoc_last_basis_decomp hWlast heq).left⟩
  · obtain ⟨lam, hlam, heq⟩ := (hW' z).mp hz
    exact (hpi _).mpr ⟨lam, hlam, fun j => heq j.castSucc⟩

/-- Generic cardinality identification of a zonotope lattice-point fiber with a 1D integer
interval `Finset.Icc lo hi`. -/
private theorem card_zonotope_fiber_eq_Icc {m d' : ℕ} (W' : Fin m → Fin (d' + 1) → ℤ)
    (S : Finset (Fin (d' + 1) → ℤ)) (Q : ℚ → Prop)
    (hS : ∀ z, z ∈ S ↔ ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j, (z j : ℚ) = ∑ i, lam i * (W' i j : ℚ))
    (x' : Fin d' → ℤ) (lo hi : ℤ)
    (hIcc : ∀ n : ℤ, n ∈ Finset.Icc lo hi ↔
      ∃ lam : Fin m → ℚ, (∀ i, Q (lam i)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (W' i j.castSucc : ℚ)) ∧
        (n : ℚ) = ∑ i, lam i * (W' i (Fin.last d') : ℚ)) :
    (S.filter fun z => (fun j : Fin d' => z j.castSucc) = x').card = (Finset.Icc lo hi).card := by
  refine card_fiber_eq_of_iff_last S x' (Finset.Icc lo hi) (fun z hz hπ => ?_) (fun n hn => ?_)
  · obtain ⟨lam, hlam, heq⟩ := (hS z).mp hz
    refine (hIcc _).mpr ⟨lam, hlam, fun j => ?_, heq (Fin.last d')⟩
    rw [← hπ]
    exact heq j.castSucc
  · obtain ⟨lam, hlam, hproj, hlast⟩ := (hIcc n).mp hn
    exact (hS _).mpr ⟨lam, hlam, snoc_coord_build hproj hlast⟩

/-- Generic cardinality identification of a snoc-extended zonotope fiber along `g · e_{d'}`
via the 1D Minkowski sum of the projected fiber predicate `P_y` with the scaling predicate `Q`. -/
private theorem card_zonotope_snoc_fiber_eq_Icc {m d' : ℕ}
    (W : Fin (m + 1) → Fin (d' + 1) → ℤ) {g : ℕ}
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (S : Finset (Fin (d' + 1) → ℤ)) (Q : ℚ → Prop)
    (hS : ∀ z, z ∈ S ↔ ∃ lam : Fin (m + 1) → ℚ, (∀ i, Q (lam i)) ∧
      ∀ j, (z j : ℚ) = ∑ i, lam i * (W i j : ℚ))
    (x' : Fin d' → ℤ) (P_y : ℚ → Prop)
    (hfib : ∀ y : ℚ, P_y y ↔ ∃ lam' : Fin m → ℚ, (∀ i, Q (lam' i)) ∧
      (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam' i * (W i.castSucc j.castSucc : ℚ)) ∧
      y = ∑ i, lam' i * (W i.castSucc (Fin.last d') : ℚ))
    (lo hi : ℤ)
    (hIcc : ∀ n : ℤ, n ∈ Finset.Icc lo hi ↔
      ∃ y s : ℚ, P_y y ∧ Q s ∧ (n : ℚ) = y + s * (g : ℚ)) :
    (S.filter fun z => (fun j : Fin d' => z j.castSucc) = x').card = (Finset.Icc lo hi).card := by
  refine card_fiber_eq_of_iff_last S x' (Finset.Icc lo hi) (fun z hz hπ => ?_) (fun n hn => ?_)
  · obtain ⟨lam, hlam, heq⟩ := (hS z).mp hz
    obtain ⟨hproj, hlast⟩ := snoc_last_basis_decomp hWlast heq
    refine (hIcc _).mpr ⟨_, lam (Fin.last m), (hfib _).mpr ⟨fun i => lam i.castSucc,
      fun i => hlam i.castSucc, fun j => ?_, rfl⟩, hlam (Fin.last m), hlast⟩
    rw [← hπ]
    exact hproj j
  · obtain ⟨y, s, hy, hs, hns⟩ := (hIcc n).mp hn
    obtain ⟨lam', hlam', hproj, hy_eq⟩ := (hfib y).mp hy
    refine (hS _).mpr ⟨Fin.snoc lam' s, fun i =>
      Fin.lastCases (by simpa using hs) (fun i' => by simpa using hlam' i') i,
      snoc_last_basis_build hWlast hproj (by rwa [← hy_eq])⟩

end FiberInductionHelpers

/-! ### Shephard–Stanley Zonotope Ehrhart Theorem and Unimodular Specialization -/

section ClosedEhrhart

/-- Closed zonotope fiber-extension count along a last basis generator `g · e_{d'}`: every fiber
over `x' ∈ Z(πW', t)` gains exactly `t * g` integer points. -/
private theorem card_zonotopeLatticePts_fiber_add {m d' : ℕ}
    (W : Fin (m + 1) → Fin (d' + 1) → ℤ) {g t : ℕ} (hg_pos : 0 < g)
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (x' : Fin d' → ℤ) (hx' : x' ∈ zonotopeLatticePts (fun i j => W i.castSucc j.castSucc) t) :
    (((zonotopeLatticePts W t).filter fun z => (fun j : Fin d' => z j.castSucc) = x').card : ℤ) =
      (((zonotopeLatticePts (fun i => W i.castSucc) t).filter fun z =>
        (fun j : Fin d' => z j.castSucc) = x').card : ℤ) + (t : ℤ) * (g : ℤ) := by
  let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
  have hgQ : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
  obtain ⟨a, b, hab, hfib⟩ := exists_zonotope_fiber_closed_bounds W' t x'
    ((mem_zonotopeLatticePts_iff (fun i j => W' i j.castSucc) t x').1.mp hx')
  have hfibW' := card_zonotope_fiber_eq_Icc W' (zonotopeLatticePts W' t)
    (fun r => 0 ≤ r ∧ r ≤ (t : ℚ)) (fun z => (mem_zonotopeLatticePts_iff W' t z).1)
    x' ⌈a⌉ ⌊b⌋ (fun n => (mem_Icc_ceil_floor_iff a b n).trans (hfib n).symm)
  have hfibW := card_zonotope_snoc_fiber_eq_Icc W hWlast (zonotopeLatticePts W t)
    (fun r => 0 ≤ r ∧ r ≤ (t : ℚ)) (fun z => (mem_zonotopeLatticePts_iff W t z).1)
    x' (fun y => a ≤ y ∧ y ≤ b) (fun y => (hfib y).symm) ⌈a⌉ ⌊b + (t : ℚ) * (g : ℚ)⌋
    (fun n => (mem_Icc_ceil_floor_iff a (b + (t : ℚ) * (g : ℚ)) n).trans
      (exists_add_mul_Icc_iff hab (Nat.cast_nonneg t) hgQ))
  have hfl : ⌊b + (t : ℚ) * (g : ℚ)⌋ = ⌊b⌋ + (t : ℤ) * (g : ℤ) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using Int.floor_add_intCast b ((t : ℤ) * (g : ℤ))
  have hab' : a ≤ b + (t : ℚ) * (g : ℚ) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) t) hgQ.le]
  rw [hfibW, hfibW', card_int_Icc_rat a (b + (t : ℚ) * (g : ℚ)) hab',
    card_int_Icc_rat a b hab, hfl]
  ring

/-- Shephard (1974)–Stanley [Stanley1991] Zonotope Ehrhart Theorem for every integer generator
matrix `V : Fin m → Fin d → ℤ` and every `t : ℕ`. -/
theorem card_zonotopeLatticePts_eq_eval {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) :
    ((zonotopeLatticePts V t).card : ℤ) = (zonotopeEhrhartPoly V).eval (t : ℤ) := by
  induction m generalizing d with
  | zero =>
    have hpts : zonotopeLatticePts V t = {0} :=
      fin0_zonotope_eq_singleton V _ (fun lam => ∀ i, 0 ≤ lam i ∧ lam i ≤ (t : ℚ))
        (fun i => i.elim0) fun z => (mem_zonotopeLatticePts_iff V t z).left
    rw [hpts, Finset.card_singleton, Nat.cast_one, eval_zonotopeEhrhartPoly_fin0]
  | succ m ih =>
    by_cases hv0 : V (Fin.last m) = 0
    · let V' : Fin m → Fin d → ℤ := fun i => V i.castSucc
      have hpts : zonotopeLatticePts V t = zonotopeLatticePts V' t :=
        snoc_zero_zonotope_eq V hv0 _ _ (fun r => 0 ≤ r ∧ r ≤ (t : ℚ)) 0
          ⟨le_rfl, Nat.cast_nonneg t⟩
          (fun z => (mem_zonotopeLatticePts_iff V t z).left)
          (fun z => (mem_zonotopeLatticePts_iff V' t z).left)
      rw [hpts, zonotopeEhrhartPoly_snoc_zero V hv0]
      exact ih V'
    · cases d with
      | zero => exact (hv0 (funext fun j => j.elim0)).elim
      | succ d' =>
        obtain ⟨U, Uinv, g, _, hUinvU, hg_pos, hUv⟩ :=
          exists_unimodular_vec_to_last (V (Fin.last m)) hv0
        let W := applyMat U V
        let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
        let πW' : Fin m → Fin d' → ℤ := fun i j => W' i j.castSucc
        rw [← card_zonotopeLatticePts_applyMat hUinvU V t,
          ← zonotopeEhrhartPoly_applyMat hUinvU V]
        obtain ⟨hmapsW, hmapsW'⟩ := zonotope_proj_maps_of_last_basis hUv
          (zonotopeLatticePts W t) (zonotopeLatticePts W' t) (zonotopeLatticePts πW' t)
          (fun r => 0 ≤ r ∧ r ≤ (t : ℚ))
          (fun z => (mem_zonotopeLatticePts_iff W t z).left)
          (fun z => (mem_zonotopeLatticePts_iff W' t z).left)
          (fun x' => (mem_zonotopeLatticePts_iff πW' t x').left)
        have hcount := card_eq_fiberwise_linear (zonotopeLatticePts W t) (zonotopeLatticePts W' t)
          (zonotopeLatticePts πW' t) (fun z j => z j.castSucc) 1 ((t : ℤ) * (g : ℤ))
          hmapsW hmapsW' fun x' hx' => by
            simpa only [one_mul] using card_zonotopeLatticePts_fiber_add W hg_pos hUv x' hx'
        rw [hcount, ih W', ih πW', zonotopeEhrhartPoly_snoc_last_basis W g hUv]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        ring

/-- Unimodularity predicate on integer generator families `V : Fin m → Fin d → ℤ`. -/
@[expose] def IsUnimodularGenerators {m d : ℕ} (V : Fin m → Fin d → ℤ) : Prop :=
  ∀ I : Finset (Fin m),
    LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ)) → minorGcd V I = 1

/-- Unimodular zonotope Ehrhart specialization: `|(t · Z(V)) ∩ ℤ^d| = ∑_{I indep} t^{|I|}`. -/
theorem card_zonotopeLatticePts_of_isUnimodular {m d : ℕ} {V : Fin m → Fin d → ℤ}
    (hu : IsUnimodularGenerators V) (t : ℕ) {S : Finset (Finset (Fin m))}
    (hS : ∀ I : Finset (Fin m), I ∈ S ↔
      LinearIndependent ℚ (fun (i : I) (j : Fin d) => (V i.val j : ℚ))) :
    (zonotopeLatticePts V t).card = ∑ I ∈ S, t ^ I.card := by
  have hZ : ((zonotopeLatticePts V t).card : ℤ) = ((∑ I ∈ S, t ^ I.card : ℕ) : ℤ) := by
    rw [card_zonotopeLatticePts_eq_eval V t, eval_zonotopeEhrhartPoly, Nat.cast_sum,
      ← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun I hI => by simp [hu I ((hS I).mp hI)]
    · intro I _ hInotS
      have h0 : minorGcd V I = 0 := by
        by_contra hne
        exact hInotS ((hS I).mpr ((minorGcd_ne_zero_iff_linearIndependent V I).mp hne))
      simp [h0]
  exact_mod_cast hZ

end ClosedEhrhart

/-! ### Ehrhart–Macdonald Reciprocity -/

section EhrhartReciprocity

/-- Non-coloop relative-interior fiber count along a last basis generator `g · e_{d'}`:
every fiber over `x' ∈ (t · Z(πW'))°` gains `t * g` lattice points. -/
private theorem card_zonotopeRelInt_fiber_noncoloop {m d' : ℕ}
    (W : Fin (m + 1) → Fin (d' + 1) → ℤ) {g t : ℕ} (ht : 1 ≤ t) (hg_pos : 0 < g)
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (hnc : ∃ c : Fin m → ℚ,
      (∀ j : Fin d', ∑ i, c i * (W i.castSucc j.castSucc : ℚ) = 0) ∧
      ∑ i, c i * (W i.castSucc (Fin.last d') : ℚ) ≠ 0)
    (x' : Fin d' → ℤ)
    (hx' : x' ∈ zonotopeRelIntLatticePts (fun i j => W i.castSucc j.castSucc) t) :
    (((zonotopeRelIntLatticePts W t).filter fun z =>
      (fun j : Fin d' => z j.castSucc) = x').card : ℤ) =
      (((zonotopeRelIntLatticePts (fun i => W i.castSucc) t).filter fun z =>
        (fun j : Fin d' => z j.castSucc) = x').card : ℤ) + (t : ℤ) * (g : ℤ) := by
  let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
  obtain ⟨a, b, hab, hfib⟩ := exists_zonotope_fiber_open_bounds_noncoloop W' t x'
    ((mem_zonotopeLatticePts_iff (fun i j => W' i j.castSucc) t x').2.mp hx') hnc
  have hfibW' := card_zonotope_fiber_eq_Icc W' (zonotopeRelIntLatticePts W' t)
    (fun r => 0 < r ∧ r < (t : ℚ)) (fun z => (mem_zonotopeLatticePts_iff W' t z).2)
    x' (⌊a⌋ + 1) (⌈b⌉ - 1) (fun n => (mem_Icc_floor_ceil_open_iff a b n).trans (hfib n).symm)
  have hfibW := card_zonotope_snoc_fiber_eq_Icc W hWlast (zonotopeRelIntLatticePts W t)
    (fun r => 0 < r ∧ r < (t : ℚ)) (fun z => (mem_zonotopeLatticePts_iff W t z).2)
    x' (fun y => a < y ∧ y < b) (fun y => (hfib y).symm)
    (⌊a⌋ + 1) (⌈b + (t : ℚ) * (g : ℚ)⌉ - 1)
    (fun n => (mem_Icc_floor_ceil_open_iff a (b + (t : ℚ) * (g : ℚ)) n).trans
      (exists_add_mul_Ioo_iff hab (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hg_pos)))
  rw [hfibW, hfibW', card_int_Ioo_add_natMul a b ht hg_pos hab.le, card_int_Ioo_rat a b hab]

/-- Coloop relative-interior fiber count along a last basis generator `g · e_{d'}`:
each projected fiber collapses to a single rational point `r`, so
`|(W° fiber)| = t * g - |(W'° fiber)|`. -/
private theorem card_zonotopeRelInt_fiber_coloop {m d' : ℕ}
    (W : Fin (m + 1) → Fin (d' + 1) → ℤ) {g t : ℕ} (ht : 1 ≤ t) (hg_pos : 0 < g)
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (hcol : ¬ ∃ c : Fin m → ℚ,
      (∀ j : Fin d', ∑ i, c i * (W i.castSucc j.castSucc : ℚ) = 0) ∧
      ∑ i, c i * (W i.castSucc (Fin.last d') : ℚ) ≠ 0)
    (x' : Fin d' → ℤ)
    (hx' : x' ∈ zonotopeRelIntLatticePts (fun i j => W i.castSucc j.castSucc) t) :
    (((zonotopeRelIntLatticePts W t).filter fun z =>
      (fun j : Fin d' => z j.castSucc) = x').card : ℤ) =
      (t : ℤ) * (g : ℤ) -
        (((zonotopeRelIntLatticePts (fun i => W i.castSucc) t).filter fun z =>
          (fun j : Fin d' => z j.castSucc) = x').card : ℤ) := by
  let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
  have hgQ : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
  obtain ⟨lam₀, hlam₀, hproj₀⟩ :=
    (mem_zonotopeLatticePts_iff (fun i j => W' i j.castSucc) t x').2.mp hx'
  let r : ℚ := ∑ i : Fin m, lam₀ i * (W' i (Fin.last d') : ℚ)
  have huniq : ∀ lam : Fin m → ℚ,
      (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (W' i j.castSucc : ℚ)) →
      ∑ i, lam i * (W' i (Fin.last d') : ℚ) = r := fun lam hproj => by
    by_contra hne
    refine hcol ⟨fun i => lam i - lam₀ i, fun j => ?_, ?_⟩
    · simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [← hproj j, ← hproj₀ j, sub_self]
    · simp_rw [sub_mul, Finset.sum_sub_distrib]
      exact sub_ne_zero.mpr hne
  have hfib_r : ∀ y : ℚ, y = r ↔ ∃ lam' : Fin m → ℚ, (∀ i, 0 < lam' i ∧ lam' i < (t : ℚ)) ∧
      (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam' i * (W i.castSucc j.castSucc : ℚ)) ∧
      y = ∑ i, lam' i * (W i.castSucc (Fin.last d') : ℚ) := fun y =>
    ⟨fun hy => ⟨lam₀, hlam₀, hproj₀, hy⟩, fun ⟨lam, _, hproj, hy⟩ => hy.trans (huniq lam hproj)⟩
  have hfibW' := card_zonotope_fiber_eq_Icc W' (zonotopeRelIntLatticePts W' t)
    (fun q => 0 < q ∧ q < (t : ℚ)) (fun z => (mem_zonotopeLatticePts_iff W' t z).2)
    x' ⌈r⌉ ⌊r⌋ (fun n => (mem_Icc_ceil_floor_iff r r n).trans
      ⟨fun h => (hfib_r n).mp (le_antisymm h.2 h.1),
       fun h => let heq := (hfib_r n).mpr h
         ⟨heq.ge, heq.le⟩⟩)
  have hfibW := card_zonotope_snoc_fiber_eq_Icc W hWlast (zonotopeRelIntLatticePts W t)
    (fun q => 0 < q ∧ q < (t : ℚ)) (fun z => (mem_zonotopeLatticePts_iff W t z).2)
    x' (fun y => y = r) hfib_r (⌊r⌋ + 1) (⌈r + (t : ℚ) * (g : ℚ)⌉ - 1) fun n => by
      rw [mem_Icc_floor_ceil_open_iff]
      refine ⟨fun ⟨hlo, hhi⟩ => ⟨r, ((n : ℚ) - r) / (g : ℚ), rfl,
        ⟨div_pos (sub_pos.mpr hlo) hgQ, (div_lt_iff₀ hgQ).mpr (by linarith)⟩, ?_⟩, ?_⟩
      · rw [div_mul_cancel₀ _ hgQ.ne']
        ring
      rintro ⟨_, s, rfl, ⟨hs0, hst⟩, hns⟩
      rw [hns]
      exact ⟨by linarith [mul_pos hs0 hgQ], by linarith [mul_lt_mul_of_pos_right hst hgQ]⟩
  rw [hfibW, hfibW', card_int_Ioo_add_natMul r r ht hg_pos le_rfl, card_int_Icc_rat r r le_rfl]
  ring

/-- Inductive step of Ehrhart–Macdonald reciprocity after unimodular reduction of the last generator
to `g · e_{d'}`. -/
private theorem card_zonotopeRelInt_reciprocity_last_basis {m d' : ℕ}
    (W : Fin (m + 1) → Fin (d' + 1) → ℤ) {g t : ℕ} (ht : 1 ≤ t) (hg_pos : 0 < g)
    (hWlast : W (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (ihW' : ((zonotopeRelIntLatticePts (fun i => W i.castSucc) t).card : ℤ) =
      (-1 : ℤ) ^ generatorRank (fun i => W i.castSucc) *
        (zonotopeEhrhartPoly (fun i => W i.castSucc)).eval (-(t : ℤ)))
    (ihπW' : ((zonotopeRelIntLatticePts (fun i j => W i.castSucc j.castSucc) t).card : ℤ) =
      (-1 : ℤ) ^ generatorRank (fun i j => W i.castSucc j.castSucc) *
        (zonotopeEhrhartPoly (fun i j => W i.castSucc j.castSucc)).eval (-(t : ℤ))) :
    ((zonotopeRelIntLatticePts W t).card : ℤ) =
      (-1 : ℤ) ^ generatorRank W * (zonotopeEhrhartPoly W).eval (-(t : ℤ)) := by
  let W' : Fin m → Fin (d' + 1) → ℤ := fun i => W i.castSucc
  let πW' : Fin m → Fin d' → ℤ := fun i j => W' i j.castSucc
  obtain ⟨hmapsW, hmapsW'⟩ := zonotope_proj_maps_of_last_basis hWlast
    (zonotopeRelIntLatticePts W t) (zonotopeRelIntLatticePts W' t)
    (zonotopeRelIntLatticePts πW' t) (fun r => 0 < r ∧ r < (t : ℚ))
    (fun z => (mem_zonotopeLatticePts_iff W t z).right)
    (fun z => (mem_zonotopeLatticePts_iff W' t z).right)
    (fun x' => (mem_zonotopeLatticePts_iff πW' t x').right)
  have hpoly : (zonotopeEhrhartPoly W).eval (-(t : ℤ)) =
      (zonotopeEhrhartPoly W').eval (-(t : ℤ)) -
        (g : ℤ) * (t : ℤ) * (zonotopeEhrhartPoly πW').eval (-(t : ℤ)) := by
    rw [zonotopeEhrhartPoly_snoc_last_basis W g hWlast, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hrk_cases := generatorRank_snoc_last_basis_cases W g hg_pos hWlast
  by_cases hnc : ∃ c : Fin m → ℚ,
      (∀ j : Fin d', ∑ i, c i * (W' i j.castSucc : ℚ) = 0) ∧
      ∑ i, c i * (W' i (Fin.last d') : ℚ) ≠ 0
  · obtain ⟨hrk1, hrk2⟩ := hrk_cases.left hnc
    have hcount := card_eq_fiberwise_linear (zonotopeRelIntLatticePts W t)
      (zonotopeRelIntLatticePts W' t) (zonotopeRelIntLatticePts πW' t)
      (fun z j => z j.castSucc) 1 ((t : ℤ) * (g : ℤ)) hmapsW hmapsW' fun x' hx' => by
        simpa only [one_mul] using
          card_zonotopeRelInt_fiber_noncoloop W ht hg_pos hWlast hnc x' hx'
    rw [hcount, ihW', ihπW', hpoly, hrk1, hrk2, pow_succ]
    ring
  · obtain ⟨hrk1, hrk2⟩ := hrk_cases.right hnc
    have hcount := card_eq_fiberwise_linear (zonotopeRelIntLatticePts W t)
      (zonotopeRelIntLatticePts W' t) (zonotopeRelIntLatticePts πW' t)
      (fun z j => z j.castSucc) (-1) ((t : ℤ) * (g : ℤ)) hmapsW hmapsW' fun x' hx' => by
        rw [card_zonotopeRelInt_fiber_coloop W ht hg_pos hWlast hnc x' hx']
        ring
    rw [hcount, ihW', ihπW', hpoly, hrk1, hrk2, pow_succ]
    ring

/-- Zonotope Ehrhart–Macdonald Reciprocity (Macdonald 1971) for every `V : Fin m → Fin d → ℤ`
and every `t ≥ 1`. -/
theorem card_zonotopeRelIntLatticePts_reciprocity {m d : ℕ} (V : Fin m → Fin d → ℤ)
    {t : ℕ} (ht : 1 ≤ t) :
    ((zonotopeRelIntLatticePts V t).card : ℤ) =
      (-1 : ℤ) ^ generatorRank V * (zonotopeEhrhartPoly V).eval (-(t : ℤ)) := by
  induction m generalizing d with
  | zero =>
    have hpts : zonotopeRelIntLatticePts V t = {0} :=
      fin0_zonotope_eq_singleton V _ (fun lam => ∀ i, 0 < lam i ∧ lam i < (t : ℚ))
        (fun i => i.elim0) fun z => (mem_zonotopeLatticePts_iff V t z).right
    have hrk : generatorRank V = 0 := by
      obtain ⟨_, _, I, _, hIcard⟩ := generatorRank_spec V
      rw [← hIcard, Finset.eq_empty_of_isEmpty I, Finset.card_empty]
    rw [hpts, Finset.card_singleton, Nat.cast_one, hrk, pow_zero, one_mul,
      eval_zonotopeEhrhartPoly_fin0]
  | succ m ih =>
    by_cases hv0 : V (Fin.last m) = 0
    · let V' : Fin m → Fin d → ℤ := fun i => V i.castSucc
      have htQ : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr ht
      have hpts : zonotopeRelIntLatticePts V t = zonotopeRelIntLatticePts V' t :=
        snoc_zero_zonotope_eq V hv0 _ _ (fun r => 0 < r ∧ r < (t : ℚ)) (1 / 2 : ℚ)
          ⟨by norm_num, by linarith⟩
          (fun z => (mem_zonotopeLatticePts_iff V t z).right)
          (fun z => (mem_zonotopeLatticePts_iff V' t z).right)
      rw [hpts, generatorRank_snoc_zero V hv0, zonotopeEhrhartPoly_snoc_zero V hv0]
      exact ih V'
    · cases d with
      | zero => exact (hv0 (funext fun j => j.elim0)).elim
      | succ d' =>
        obtain ⟨U, Uinv, g, _, hUinvU, hg_pos, hUv⟩ :=
          exists_unimodular_vec_to_last (V (Fin.last m)) hv0
        rw [← card_zonotopeRelIntLatticePts_applyMat hUinvU V t,
          ← generatorRank_applyMat hUinvU V,
          ← zonotopeEhrhartPoly_applyMat hUinvU V]
        exact card_zonotopeRelInt_reciprocity_last_basis (applyMat U V) ht hg_pos hUv
          (ih (fun i => applyMat U V i.castSucc))
          (ih (fun i j => applyMat U V i.castSucc j.castSucc))

end EhrhartReciprocity

/-! ### 2D Pick's Theorem for Full-Rank Zonogons and Nondegenerate Lattice Triangles -/

section PickTheorems

/-- Exact 2D Pick's Theorem for all full-rank integer zonogons (`2 A t² + 2 = 2 i + b`). -/
theorem pick_zonogon {m : ℕ} (V : Fin m → Fin 2 → ℤ) (hrk : generatorRank V = 2)
    {t : ℕ} (ht : 1 ≤ t) :
    (zonotopeLatticePts V t).card - (zonotopeRelIntLatticePts V t).card =
      2 * t * zonogonPerim V ∧
    2 * zonogonArea V * t ^ 2 + 2 =
      2 * (zonotopeRelIntLatticePts V t).card +
        ((zonotopeLatticePts V t).card - (zonotopeRelIntLatticePts V t).card) := by
  have hcl : ((zonotopeLatticePts V t).card : ℤ) =
      1 + (zonogonPerim V : ℤ) * (t : ℤ) + (zonogonArea V : ℤ) * (t : ℤ) ^ 2 := by
    rw [card_zonotopeLatticePts_eq_eval V t, eval_zonotopeEhrhartPoly_dim2 V (t : ℤ)]
  have hop : ((zonotopeRelIntLatticePts V t).card : ℤ) =
      1 - (zonogonPerim V : ℤ) * (t : ℤ) + (zonogonArea V : ℤ) * (t : ℤ) ^ 2 := by
    rw [card_zonotopeRelIntLatticePts_reciprocity V ht, hrk,
      eval_zonotopeEhrhartPoly_dim2 V (-(t : ℤ))]
    ring
  have hsub : zonotopeRelIntLatticePts V t ⊆ zonotopeLatticePts V t := fun z hz => by
    obtain ⟨lam, hlam, heq⟩ := (mem_zonotopeLatticePts_iff V t z).2.mp hz
    exact (mem_zonotopeLatticePts_iff V t z).1.mpr
      ⟨lam, fun i => ⟨(hlam i).1.le, (hlam i).2.le⟩, heq⟩
  have hle := Finset.card_le_card hsub
  refine ⟨Int.natCast_inj.mp ?_, Int.natCast_inj.mp ?_⟩
  · simp only [Nat.cast_mul, Nat.cast_ofNat, Int.ofNat_sub hle, hcl, hop]
    ring
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Int.ofNat_sub hle, hcl, hop]
    ring

/-- Exact 2D Pick's Theorem (Pick 1899) for every nondegenerate lattice triangle
`conv{p₀, p₁, p₂} ⊂ ℚ²`. -/
theorem pick_lattice_triangle (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (triangleBdryPts p₀ p₁ p₂).card =
      (p₁ 0 - p₀ 0).gcd (p₁ 1 - p₀ 1) + (p₂ 0 - p₀ 0).gcd (p₂ 1 - p₀ 1) +
        (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) ∧
    ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)).natAbs + 2 =
      2 * (triangleIntPts p₀ p₁ p₂).card + (triangleBdryPts p₀ p₁ p₂).card := by
  let V : Fin 2 → Fin 2 → ℤ := ![p₁ - p₀, p₂ - p₀]
  have hV_det : V 0 0 * V 1 1 - V 0 1 * V 1 0 =
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) := rfl
  have hrk : generatorRank V = 2 := by
    have huniv_eq : (univ : Finset (Fin 2)) = {0, 1} := by decide
    have hmg : minorGcd V univ ≠ 0 := by
      rw [huniv_eq, minorGcd_pair_fin2 V (by decide : (0 : Fin 2) < 1), hV_det]
      exact Int.natAbs_ne_zero.mpr hdet
    obtain ⟨hle, hmax, _⟩ := generatorRank_spec V
    have hge := hmax univ ((minorGcd_ne_zero_iff_linearIndependent V univ).mp hmg)
    simp only [Finset.card_univ, Fintype.card_fin] at hge
    omega
  obtain ⟨hZ_b, hZ_pick⟩ := pick_zonogon V hrk (t := 1) le_rfl
  have hfilt : univ.filter (fun p : Fin 2 × Fin 2 => p.fst < p.snd) = {(0, 1)} := by decide
  have harea : zonogonArea V =
      ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)).natAbs := by
    unfold zonogonArea
    rw [hfilt, Finset.sum_singleton, hV_det]
  have hperim : zonogonPerim V =
      (p₁ 0 - p₀ 0).gcd (p₁ 1 - p₀ 1) + (p₂ 0 - p₀ 0).gcd (p₂ 1 - p₀ 1) := by
    unfold zonogonPerim
    rw [Fin.sum_univ_two]
    rfl
  have hZint_eq : (zonotopeRelIntLatticePts V 1).card =
      2 * (triangleIntPts p₀ p₁ p₂).card + ((p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) - 1) :=
    card_zonotopeRelInt_parallelogram_eq p₀ p₁ p₂ hdet
  have hB_card := card_triangleBdryPts_eq p₀ p₁ p₂ hdet
  have hg₃_pos : 0 < (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) := by
    by_contra h0
    obtain ⟨h00, h01⟩ := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    apply hdet
    rw [sub_eq_zero.mp h00, sub_eq_zero.mp h01]
    ring
  rw [hperim, mul_one] at hZ_b
  rw [harea, one_pow, mul_one] at hZ_pick
  exact ⟨hB_card, by omega⟩

end PickTheorems

end Cslib.Combinatorics.OrderedFieldConvexity
