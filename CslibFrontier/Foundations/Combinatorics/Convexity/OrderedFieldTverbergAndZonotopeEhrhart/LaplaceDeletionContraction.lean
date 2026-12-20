/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.MinorGcdAndUnimodular

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Laplace Deletion–Contraction for Zonotope Minor-GCDs, Ehrhart Polynomials, and Rank

Purely algebraic, zero-`Real` (`assert_not_exists Real`) deletion–contraction identities for
integer generator families `V : Fin (m + 1) → Fin (d' + 1) → ℤ` whose last generator has been
unimodularly reduced to either `0` or a positive multiple `g · e_{d'}` of the last standard basis
vector:

1. **Order-embedding bookkeeping:** compatibility of `Finset.orderEmbOfFin` with cardinality casts,
   `Fin.castSuccEmb`, and inserting `Fin.last`.
2. **Laplace expansion of minor GCDs & Ehrhart polynomials:**
   `minorGcd_insert_last_basis`, `zonotopeEhrhartPoly_snoc_zero`, and
   `zonotopeEhrhartPoly_snoc_last_basis` (`L_{Z(V)}(X) = L_{Z(V')}(X) + g · X · L_{Z(πV')}(X)`).
3. **Rank deletion–contraction dichotomy:** `generatorRank_snoc_zero` and
   `generatorRank_snoc_last_basis_cases` distinguishing the non-coloop (`rank V = rank V'`,
   `rank V' = rank πV' + 1`) and coloop (`rank V = rank V' + 1`, `rank V' = rank πV'`) cases.

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeEhrhartPoly_snoc_zero`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeEhrhartPoly_snoc_last_basis`: deletion and
  deletion–contraction identities for `zonotopeEhrhartPoly`.
* `Cslib.Combinatorics.OrderedFieldConvexity.generatorRank_snoc_zero`,
  `Cslib.Combinatorics.OrderedFieldConvexity.generatorRank_snoc_last_basis_cases`: rank
  deletion–contraction identities for `generatorRank`.

## Implementation notes

Laplace expansion along the last row (`Matrix.det_succ_row`) reduces every `(|J| + 1) × (|J| + 1)`
minor containing the basis generator `g · e_{d'}` to `g` times the corresponding `|J| × |J|` minor
of the projected matrix `πV'`. For rank deletion–contraction, identifying `ker πLin` with
`SV' ⊓ span {eL}` couples rank–nullity with the modular `finrank` identity so both the coloop and
non-coloop branches follow from a single intersection-dimension split.

## References

* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974 [Shephard1974].
* R. P. Stanley, *A zonotope associated with graphical degree sequences*, in *Applied Geometry
  and Discrete Mathematics*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 4:555–570, AMS,
  1991 [Stanley1991].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

/-! ### Order-Embedding and Last-Index Splitting Bookkeeping -/

section OrderEmbHelpers

/-- Preimage of a subset `S ⊆ Fin (n + 1)` under `Fin.castSucc`. -/
private def initCols {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun j : Fin n => j.castSucc ∈ S

private theorem initCols_map_castSucc {n : ℕ} (J : Finset (Fin n)) :
    initCols (J.map Fin.castSuccEmb) = J := by
  ext j
  simp [initCols]

private theorem initCols_insert_last_map {n : ℕ} (J : Finset (Fin n)) :
    initCols (insert (Fin.last n) (J.map Fin.castSuccEmb)) = J := by
  ext j
  simp [initCols]

private theorem eq_map_castSucc_initCols {n : ℕ} {S : Finset (Fin (n + 1))}
    (hn : Fin.last n ∉ S) :
    S = (initCols S).map Fin.castSuccEmb := by
  ext x
  refine Fin.lastCases (iff_of_false hn (by simp [Fin.castSucc_ne_last])) (fun i => ?_) x
  simp [initCols]

private theorem eq_insert_last_map_initCols {n : ℕ} {S : Finset (Fin (n + 1))}
    (hm : Fin.last n ∈ S) :
    S = insert (Fin.last n) ((initCols S).map Fin.castSuccEmb) := by
  ext x
  refine Fin.lastCases (by simp [hm]) (fun i => ?_) x
  simp [initCols, (Fin.castSucc_lt_last i).ne]

private theorem det_orderEmbOfFin_congr {m d k₁ k₂ : ℕ} (V : Fin m → Fin d → ℤ)
    (I : Finset (Fin m)) (C : Finset (Fin d))
    (hI₁ : I.card = k₁) (hI₂ : I.card = k₂) (hC₁ : C.card = k₁) (hC₂ : C.card = k₂) :
    (Matrix.of fun (r c : Fin k₁) => V (I.orderEmbOfFin hI₁ r) (C.orderEmbOfFin hC₁ c)).det =
      (Matrix.of fun (r c : Fin k₂) => V (I.orderEmbOfFin hI₂ r) (C.orderEmbOfFin hC₂ c)).det := by
  obtain rfl := hI₁.symm.trans hI₂
  rfl

private theorem orderEmbOfFin_map_castSucc {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k)
    (hmap : (J.map Fin.castSuccEmb).card = k) (r : Fin k) :
    (J.map Fin.castSuccEmb).orderEmbOfFin hmap r =
      Fin.castSucc (J.orderEmbOfFin hJ r) := by
  have heq := Finset.orderEmbOfFin_unique hmap
    (f := fun r => Fin.castSucc (J.orderEmbOfFin hJ r))
    (fun r' => Finset.mem_map.mpr ⟨J.orderEmbOfFin hJ r', J.orderEmbOfFin_mem hJ r', rfl⟩)
    (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr ((J.orderEmbOfFin hJ).strictMono h))
  exact (congrFun heq r).symm

private theorem orderEmbOfFin_insert_last {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k)
    (hins : (insert (Fin.last n) (J.map Fin.castSuccEmb)).card = k + 1) :
    (∀ r : Fin k,
      (insert (Fin.last n) (J.map Fin.castSuccEmb)).orderEmbOfFin hins r.castSucc =
        Fin.castSucc (J.orderEmbOfFin hJ r)) ∧
    (insert (Fin.last n) (J.map Fin.castSuccEmb)).orderEmbOfFin hins (Fin.last k) =
      Fin.last n := by
  let f : Fin (k + 1) → Fin (n + 1) :=
    Fin.lastCases (Fin.last n) fun r => Fin.castSucc (J.orderEmbOfFin hJ r)
  have hf_strict : StrictMono f := fun a b hab => by
    revert hab
    refine Fin.lastCases (fun h => (not_lt_of_ge (Fin.le_last b) h).elim) (fun a' => ?_) a
    refine Fin.lastCases (fun _ => by simp [f, Fin.castSucc_lt_last]) (fun b' h => ?_) b
    simpa [f] using (J.orderEmbOfFin hJ).strictMono (Fin.castSucc_lt_castSucc_iff.mp h)
  have hf_mem : ∀ i, f i ∈ insert (Fin.last n) (J.map Fin.castSuccEmb) :=
    Fin.lastCases (by simp [f]) fun r => by
      simp only [f, Fin.lastCases_castSucc, Finset.mem_insert, Finset.mem_map,
        Fin.castSuccEmb_apply]
      exact Or.inr ⟨J.orderEmbOfFin hJ r, J.orderEmbOfFin_mem hJ r, rfl⟩
  have heq := Finset.orderEmbOfFin_unique hins hf_mem hf_strict
  exact ⟨fun r => by simp [← heq, f], by simp [← heq, f]⟩

end OrderEmbHelpers

/-! ### Laplace Expansion and Ehrhart Deletion–Contraction -/

section EhrhartDeletionContraction

private theorem minorGcd_map_castSucc {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (J : Finset (Fin m)) :
    minorGcd V (J.map Fin.castSuccEmb) = minorGcd (fun i => V i.castSucc) J := by
  unfold minorGcd
  have hcard : (J.map Fin.castSuccEmb).card = J.card := Finset.card_map _
  have hfilt : (univ.filter fun C : Finset (Fin d) => C.card = (J.map Fin.castSuccEmb).card) =
      (univ.filter fun C : Finset (Fin d) => C.card = J.card) := by
    ext C
    simp [hcard]
  rw [hfilt]
  refine Finset.gcd_congr rfl fun C hC => ?_
  have hCcard : C.card = J.card := (Finset.mem_filter.mp hC).2
  have hCcard' : C.card = (J.map Fin.castSuccEmb).card := hCcard.trans hcard.symm
  rw [dite_eq_left hCcard', dite_eq_left hCcard,
    det_orderEmbOfFin_congr V (J.map Fin.castSuccEmb) C rfl hcard hCcard' hCcard]
  congr 2
  ext r c
  simp [orderEmbOfFin_map_castSucc J rfl hcard r]

private theorem minorGcd_insert_last_zero {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hzero : V (Fin.last m) = 0) (I : Finset (Fin (m + 1))) (hmem : Fin.last m ∈ I) :
    minorGcd V I = 0 := by
  unfold minorGcd
  rw [Finset.gcd_eq_zero_iff]
  intro C hC
  have hCcard : C.card = I.card := (Finset.mem_filter.mp hC).2
  rw [dite_eq_left hCcard]
  obtain ⟨r, hr⟩ : Fin.last m ∈ Set.range (I.orderEmbOfFin rfl) := by
    rwa [Finset.range_orderEmbOfFin]
  rw [Matrix.det_eq_zero_of_row_eq_zero r fun c => by simp [hr, hzero]]
  rfl

/-- Laplace expansion along the last basis row `g · e_{d'}` for a single `|I| × |I|` minor. -/
private theorem det_insert_last_basis_abs {m d' : ℕ} (V : Fin (m + 1) → Fin (d' + 1) → ℤ)
    (g : ℕ) (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (J : Finset (Fin m)) (C : Finset (Fin (d' + 1)))
    (hC : C.card = (insert (Fin.last m) (J.map Fin.castSuccEmb)).card) :
    (Matrix.of fun (r c : Fin (insert (Fin.last m) (J.map Fin.castSuccEmb)).card) =>
      V ((insert (Fin.last m) (J.map Fin.castSuccEmb)).orderEmbOfFin rfl r)
        (C.orderEmbOfFin hC c)).det.natAbs =
    if Fin.last d' ∈ C then
      g * (if hC' : (initCols C).card = J.card then
        (Matrix.of fun (r c : Fin J.card) =>
          V (J.orderEmbOfFin rfl r).castSucc
            ((initCols C).orderEmbOfFin hC' c).castSucc).det.natAbs
      else 0)
    else 0 := by
  let I := insert (Fin.last m) (J.map Fin.castSuccEmb)
  have hIcard : I.card = J.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
  have hCsucc : C.card = J.card + 1 := hC.trans hIcard
  change (Matrix.of fun (r c : Fin I.card) =>
      V (I.orderEmbOfFin rfl r) (C.orderEmbOfFin hC c)).det.natAbs = _
  rw [det_orderEmbOfFin_congr V I C rfl hIcard hC hCsucc]
  have hIemb := orderEmbOfFin_insert_last J rfl hIcard
  by_cases hlastC : Fin.last d' ∈ C
  · rw [ite_eq_left hlastC]
    let C' := initCols C
    have hC_eq : C = insert (Fin.last d') (C'.map Fin.castSuccEmb) :=
      eq_insert_last_map_initCols hlastC
    have hC'card : C'.card = J.card := by
      have h1 : C.card = C'.card + 1 := by
        rw [hC_eq, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
      omega
    rw [dite_eq_left hC'card]
    obtain ⟨hCemb_cast, hCemb_last⟩ : (∀ c : Fin J.card,
        C.orderEmbOfFin hCsucc c.castSucc = (C'.orderEmbOfFin hC'card c).castSucc) ∧
        C.orderEmbOfFin hCsucc (Fin.last J.card) = Fin.last d' := by
      revert hCsucc
      rw [hC_eq]
      exact fun h => orderEmbOfFin_insert_last C' hC'card h
    let A : Matrix (Fin (J.card + 1)) (Fin (J.card + 1)) ℤ :=
      Matrix.of fun r c => V (I.orderEmbOfFin hIcard r) (C.orderEmbOfFin hCsucc c)
    have hdet_A : A.det = (g : ℤ) * (Matrix.of fun (r c : Fin J.card) =>
        V (J.orderEmbOfFin rfl r).castSucc (C'.orderEmbOfFin hC'card c).castSucc).det := by
      rw [Matrix.det_succ_row A (Fin.last J.card), Finset.sum_eq_single (Fin.last J.card)]
      · have hsign : (-1 : ℤ) ^ ((Fin.last J.card : ℕ) + (Fin.last J.card : ℕ)) = 1 :=
          Even.neg_one_pow ⟨J.card, by simp⟩
        have hsub : A.submatrix (Fin.last J.card).succAbove (Fin.last J.card).succAbove =
            Matrix.of fun (r c : Fin J.card) =>
              V (J.orderEmbOfFin rfl r).castSucc (C'.orderEmbOfFin hC'card c).castSucc := by
          ext r c
          simp [A, I, Fin.succAbove_last, hIemb.1 r, hCemb_cast c]
        rw [hsign, one_mul, hsub]
        simp [A, I, hIemb.2, hCemb_last, hlast]
      · intro c _ hc
        have hval : C.orderEmbOfFin hCsucc c ≠ Fin.last d' := fun h =>
          hc ((C.orderEmbOfFin hCsucc).injective (h.trans hCemb_last.symm))
        simp [A, I, hIemb.2, hlast, hval]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    change A.det.natAbs = _
    rw [hdet_A, Int.natAbs_mul, Int.natAbs_natCast]
  · rw [ite_eq_right hlastC,
      Matrix.det_eq_zero_of_row_eq_zero (Fin.last J.card) fun c => by
        have hne : C.orderEmbOfFin hCsucc c ≠ Fin.last d' := fun h =>
          hlastC (h ▸ C.orderEmbOfFin_mem hCsucc c)
        simp [I, hIemb.2, hlast, hne]]
    rfl

private theorem minorGcd_insert_last_basis {m d' : ℕ} (V : Fin (m + 1) → Fin (d' + 1) → ℤ)
    (g : ℕ) (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0)
    (J : Finset (Fin m)) :
    minorGcd V (insert (Fin.last m) (J.map Fin.castSuccEmb)) =
      g * minorGcd (fun i j => V i.castSucc j.castSucc) J := by
  let I := insert (Fin.last m) (J.map Fin.castSuccEmb)
  have hIcard : I.card = J.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
  let πV' : Fin m → Fin d' → ℤ := fun i j => V i.castSucc j.castSucc
  apply Nat.dvd_antisymm
  · conv_rhs => unfold minorGcd
    rw [← normalize_eq g, ← Finset.gcd_mul_left, Finset.dvd_gcd_iff]
    intro C' hC'
    have hC'card : C'.card = J.card := (Finset.mem_filter.mp hC').2
    let C := insert (Fin.last d') (C'.map Fin.castSuccEmb)
    have hCcard : C.card = I.card := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map,
        hC'card, hIcard]
    have hdvd := minorGcd_dvd_det V I C hCcard
    rw [det_insert_last_basis_abs V g hlast J C hCcard,
      ite_eq_left (Finset.mem_insert_self _ _)] at hdvd
    simpa only [C, initCols_insert_last_map, dite_eq_left hC'card] using hdvd
  · conv_rhs => unfold minorGcd
    rw [Finset.dvd_gcd_iff]
    intro C hC
    have hCcard : C.card = I.card := (Finset.mem_filter.mp hC).2
    rw [dite_eq_left hCcard, det_insert_last_basis_abs V g hlast J C hCcard]
    split_ifs with hlastC hC'card
    · exact Nat.mul_dvd_mul_left g (minorGcd_dvd_det πV' J (initCols C) hC'card)
    · simp
    · exact dvd_zero _

private theorem sum_filter_notMem_last {m : ℕ} {β : Type*} [AddCommMonoid β]
    (f : Finset (Fin (m + 1)) → β) :
    ∑ I ∈ univ.filter (fun I : Finset (Fin (m + 1)) => Fin.last m ∉ I), f I =
      ∑ J : Finset (Fin m), f (J.map Fin.castSuccEmb) := by
  refine Finset.sum_bij (fun I _ => initCols I) (fun _ _ => Finset.mem_univ _)
    (fun I₁ hI₁ I₂ hI₂ heq => by
      rw [eq_map_castSucc_initCols (Finset.mem_filter.mp hI₁).2,
        eq_map_castSucc_initCols (Finset.mem_filter.mp hI₂).2, heq])
    (fun J _ => ⟨J.map Fin.castSuccEmb,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.castSucc_ne_last]⟩,
      initCols_map_castSucc J⟩)
    (fun I hI => by rw [← eq_map_castSucc_initCols (Finset.mem_filter.mp hI).2])

private theorem sum_filter_mem_last {m : ℕ} {β : Type*} [AddCommMonoid β]
    (f : Finset (Fin (m + 1)) → β) :
    ∑ I ∈ univ.filter (fun I : Finset (Fin (m + 1)) => Fin.last m ∈ I), f I =
      ∑ J : Finset (Fin m), f (insert (Fin.last m) (J.map Fin.castSuccEmb)) := by
  refine Finset.sum_bij (fun I _ => initCols I) (fun _ _ => Finset.mem_univ _)
    (fun I₁ hI₁ I₂ hI₂ heq => by
      rw [eq_insert_last_map_initCols (Finset.mem_filter.mp hI₁).2,
        eq_insert_last_map_initCols (Finset.mem_filter.mp hI₂).2, heq])
    (fun J _ => ⟨insert (Fin.last m) (J.map Fin.castSuccEmb),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
      initCols_insert_last_map J⟩)
    (fun I hI => by rw [← eq_insert_last_map_initCols (Finset.mem_filter.mp hI).2])

/-- Dropping a zero last generator leaves `zonotopeEhrhartPoly` unchanged. -/
theorem zonotopeEhrhartPoly_snoc_zero {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hzero : V (Fin.last m) = 0) :
    zonotopeEhrhartPoly V = zonotopeEhrhartPoly (fun i => V i.castSucc) := by
  unfold zonotopeEhrhartPoly
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun I : Finset (Fin (m + 1)) => Fin.last m ∈ I)]
  have h1 : ∑ I ∈ univ.filter (fun I : Finset (Fin (m + 1)) => Fin.last m ∈ I),
      Polynomial.C (minorGcd V I : ℤ) * Polynomial.X ^ I.card = 0 :=
    Finset.sum_eq_zero fun I hI => by
      rw [minorGcd_insert_last_zero V hzero I (Finset.mem_filter.mp hI).2]
      simp
  rw [h1, zero_add, sum_filter_notMem_last]
  exact Finset.sum_congr rfl fun J _ => by rw [minorGcd_map_castSucc, Finset.card_map]

/-- Deletion–contraction for `zonotopeEhrhartPoly` when the last generator is `g · e_{d'}`. -/
theorem zonotopeEhrhartPoly_snoc_last_basis {m d' : ℕ}
    (V : Fin (m + 1) → Fin (d' + 1) → ℤ) (g : ℕ)
    (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0) :
    zonotopeEhrhartPoly V =
      zonotopeEhrhartPoly (fun i => V i.castSucc) +
        Polynomial.C (g : ℤ) * Polynomial.X *
          zonotopeEhrhartPoly (fun i j => V i.castSucc j.castSucc) := by
  unfold zonotopeEhrhartPoly
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun I : Finset (Fin (m + 1)) => Fin.last m ∉ I),
    sum_filter_notMem_last]
  have hmem_filt : (univ.filter fun I : Finset (Fin (m + 1)) => ¬ Fin.last m ∉ I) =
      univ.filter fun I : Finset (Fin (m + 1)) => Fin.last m ∈ I := by
    ext I
    simp
  rw [hmem_filt, sum_filter_mem_last, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun J _ => by rw [minorGcd_map_castSucc, Finset.card_map]
  · refine Finset.sum_congr rfl fun J _ => ?_
    rw [minorGcd_insert_last_basis V g hlast J,
      Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map,
      Nat.cast_mul, map_mul, pow_succ', mul_mul_mul_comm]

end EhrhartDeletionContraction

/-! ### Rank Deletion–Contraction Formulas -/

section RankDeletionContraction

private theorem generatorRank_eq_finrank_span {m d : ℕ} (V : Fin m → Fin d → ℤ) :
    generatorRank V =
      Module.finrank ℚ
        (Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin d) => (V i j : ℚ))) := by
  let rows : Fin m → Fin d → ℚ := fun i j => (V i j : ℚ)
  obtain ⟨_, hmax, I, hIli, hIcard⟩ := generatorRank_spec V
  have hspan_eq : Submodule.span ℚ (Set.range rows) =
      Submodule.span ℚ (Set.range fun i : I => rows i.val) := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono fun _ ⟨i, h⟩ => ⟨i.val, h⟩)
    rintro _ ⟨i₀, rfl⟩
    by_cases hi₀ : i₀ ∈ I
    · exact Submodule.subset_span ⟨⟨i₀, hi₀⟩, rfl⟩
    · by_contra hnot
      have hli_ins : LinearIndependent ℚ (fun i : ↥(insert i₀ I) => rows i.val) := by
        have h := LinearIndepOn.insert (v := rows) (s := (I : Set (Fin m))) hIli
          (by simpa [Set.image_eq_range] using hnot)
        rwa [← Finset.coe_insert] at h
      have hle := hmax (insert i₀ I) hli_ins
      rw [Finset.card_insert_of_notMem hi₀, hIcard] at hle
      omega
  rw [hspan_eq, finrank_span_eq_card hIli, Fintype.card_coe, hIcard]

/-- Dropping a zero last generator preserves `generatorRank`. -/
theorem generatorRank_snoc_zero {m d : ℕ} (V : Fin (m + 1) → Fin d → ℤ)
    (hzero : V (Fin.last m) = 0) :
    generatorRank V = generatorRank (fun i => V i.castSucc) := by
  rw [generatorRank_eq_finrank_span, generatorRank_eq_finrank_span]
  have hspan : Submodule.span ℚ (Set.range fun (i : Fin (m + 1)) (j : Fin d) => (V i j : ℚ)) =
      Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin d) => (V i.castSucc j : ℚ)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono fun _ ⟨i', h⟩ => ⟨i'.castSucc, h⟩)
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun i' => Submodule.subset_span ⟨i', rfl⟩) i
    have h0 : (fun j : Fin d => (V (Fin.last m) j : ℚ)) = 0 := funext fun j => by simp [hzero]
    dsimp only
    rw [h0]
    exact Submodule.zero_mem _
  rw [hspan]

private theorem span_snoc_last_basis_eq {m d' : ℕ}
    (V : Fin (m + 1) → Fin (d' + 1) → ℤ) (g : ℕ) (hg : 0 < g)
    (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0) :
    Submodule.span ℚ (Set.range fun (i : Fin (m + 1)) (j : Fin (d' + 1)) => (V i j : ℚ)) =
      Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin (d' + 1)) => (V i.castSucc j : ℚ)) ⊔
        Submodule.span ℚ ({fun j : Fin (d' + 1) => if j = Fin.last d' then (1 : ℚ) else 0}) := by
  let eL : Fin (d' + 1) → ℚ := fun j => if j = Fin.last d' then 1 else 0
  have hvec : (fun j : Fin (d' + 1) => (V (Fin.last m) j : ℚ)) = (g : ℚ) • eL := funext fun j => by
    simp only [hlast, eL, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun i' => Submodule.mem_sup_left (Submodule.subset_span ⟨i', rfl⟩)) i
    apply Submodule.mem_sup_right
    dsimp only
    rw [hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · refine sup_le (Submodule.span_mono fun _ ⟨i', h⟩ => ⟨i'.castSucc, h⟩) (Submodule.span_le.mpr ?_)
    rintro _ rfl
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    have heq : eL = (g : ℚ)⁻¹ • (fun j : Fin (d' + 1) => (V (Fin.last m) j : ℚ)) := by
      rw [hvec, smul_smul, inv_mul_cancel₀ hgQ, one_smul]
    change eL ∈ _
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, rfl⟩)

private theorem lastBasis_mem_span_iff {m d' : ℕ} (V' : Fin m → Fin (d' + 1) → ℤ) :
    (fun j : Fin (d' + 1) => if j = Fin.last d' then (1 : ℚ) else 0) ∈
        Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin (d' + 1)) => (V' i j : ℚ)) ↔
      ∃ c : Fin m → ℚ, (∀ j : Fin d', ∑ i, c i * (V' i j.castSucc : ℚ) = 0) ∧
        ∑ i, c i * (V' i (Fin.last d') : ℚ) ≠ 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun j => ?_, ?_⟩
    · simpa [(Fin.castSucc_lt_last j).ne] using congrFun hc j.castSucc
    · have hL := congrFun hc (Fin.last d')
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte] at hL
      rw [hL]
      exact one_ne_zero
  · rintro ⟨c, hc_proj, hc_last⟩
    let s := ∑ i, c i * (V' i (Fin.last d') : ℚ)
    refine ⟨fun i => c i / s, funext fun j => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [↓reduceIte]
      have h1 : ∑ i : Fin m, c i / s * (V' i (Fin.last d') : ℚ) = s / s := by sum_ring [s]
      rw [h1, div_self hc_last]
    · simp only [(Fin.castSucc_lt_last j').ne, ↓reduceIte]
      have h1 : ∑ i : Fin m, c i / s * (V' i j'.castSucc : ℚ) =
          (∑ i : Fin m, c i * (V' i j'.castSucc : ℚ)) / s := by sum_ring
      rw [h1, hc_proj j', zero_div]

/-- Rank deletion–contraction dichotomy when the last generator is `g · e_{d'}` (`g > 0`):
in the non-coloop case `rank V = rank V' = rank πV' + 1`, while in the coloop case
`rank V = rank V' + 1` and `rank V' = rank πV'`. -/
theorem generatorRank_snoc_last_basis_cases {m d' : ℕ}
    (V : Fin (m + 1) → Fin (d' + 1) → ℤ) (g : ℕ) (hg : 0 < g)
    (hlast : V (Fin.last m) = fun j => if j = Fin.last d' then (g : ℤ) else 0) :
    ((∃ c : Fin m → ℚ, (∀ j : Fin d', ∑ i, c i * (V i.castSucc j.castSucc : ℚ) = 0) ∧
        ∑ i, c i * (V i.castSucc (Fin.last d') : ℚ) ≠ 0) →
      generatorRank V = generatorRank (fun i => V i.castSucc) ∧
        generatorRank (fun i => V i.castSucc) =
          generatorRank (fun i j => V i.castSucc j.castSucc) + 1) ∧
    ((¬ ∃ c : Fin m → ℚ, (∀ j : Fin d', ∑ i, c i * (V i.castSucc j.castSucc : ℚ) = 0) ∧
        ∑ i, c i * (V i.castSucc (Fin.last d') : ℚ) ≠ 0) →
      generatorRank V = generatorRank (fun i => V i.castSucc) + 1 ∧
        generatorRank (fun i => V i.castSucc) =
          generatorRank (fun i j => V i.castSucc j.castSucc)) := by
  let V' : Fin m → Fin (d' + 1) → ℤ := fun i => V i.castSucc
  let πV' : Fin m → Fin d' → ℤ := fun i j => V' i j.castSucc
  let eL : Fin (d' + 1) → ℚ := fun j => if j = Fin.last d' then 1 else 0
  have heL_ne : eL ≠ 0 := fun h0 => by simpa [eL] using congrFun h0 (Fin.last d')
  let SV := Submodule.span ℚ (Set.range fun (i : Fin (m + 1)) (j : Fin (d' + 1)) => (V i j : ℚ))
  let SV' := Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin (d' + 1)) => (V' i j : ℚ))
  let Sπ := Submodule.span ℚ (Set.range fun (i : Fin m) (j : Fin d') => (πV' i j : ℚ))
  let L := Submodule.span ℚ ({eL} : Set (Fin (d' + 1) → ℚ))
  have hSV_eq : SV = SV' ⊔ L := span_snoc_last_basis_eq V g hg hlast
  -- Coordinate projection `πLin : SV' →ₗ[ℚ] ℚ^{d'}` has range `Sπ` and kernel `≃ SV' ⊓ L`.
  let πLin : SV' →ₗ[ℚ] (Fin d' → ℚ) :=
    { toFun := fun v j => v.val j.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : LinearMap.range πLin = Sπ := by
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨i, h⟩ =>
      ⟨⟨fun j => (V' i j : ℚ), Submodule.subset_span ⟨i, rfl⟩⟩, h⟩)
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    refine Submodule.span_induction (fun _ ⟨i, h⟩ => Submodule.subset_span ⟨i, h ▸ rfl⟩)
      (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
      (fun a _ _ => Submodule.smul_mem _ a) hv
  have hker_mem : ∀ v : SV', v ∈ LinearMap.ker πLin ↔ v.val ∈ L := fun v => by
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun h0 => ⟨v.val (Fin.last d'), funext fun j =>
        Fin.lastCases (by simp [eL]) (fun j' => by
          have hj' : v.val j'.castSucc = 0 := congrFun h0 j'
          simp [eL, (Fin.castSucc_lt_last j').ne, hj']) j⟩,
      fun ⟨a, ha⟩ => funext fun j' => by
        change v.val j'.castSucc = 0
        simpa [eL, (Fin.castSucc_lt_last j').ne] using congrFun ha.symm j'.castSucc⟩
  have hker_finrank : Module.finrank ℚ (LinearMap.ker πLin) = Module.finrank ℚ (↥(SV' ⊓ L)) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun v => ⟨v.val.val, v.val.property, (hker_mem v.val).mp v.property⟩
        invFun := fun v => ⟨⟨v.val, v.property.1⟩, (hker_mem _).mpr v.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hnull := LinearMap.finrank_range_add_finrank_ker πLin
  rw [hrange, hker_finrank] at hnull
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq SV' L
  rw [← hSV_eq, finrank_span_singleton heL_ne] at hmod
  rw [generatorRank_eq_finrank_span V, generatorRank_eq_finrank_span V',
    generatorRank_eq_finrank_span πV']
  change ((_ → Module.finrank ℚ SV = Module.finrank ℚ SV' ∧
      Module.finrank ℚ SV' = Module.finrank ℚ Sπ + 1) ∧
    (_ → Module.finrank ℚ SV = Module.finrank ℚ SV' + 1 ∧
      Module.finrank ℚ SV' = Module.finrank ℚ Sπ))
  constructor
  · intro hnc
    have hinf : SV' ⊓ L = L := inf_eq_right.mpr
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((lastBasis_mem_span_iff V').mpr hnc)))
    have hk : Module.finrank ℚ (↥(SV' ⊓ L)) = 1 := by
      rw [hinf, finrank_span_singleton heL_ne]
    omega
  · intro hcol
    have heL_notin : eL ∉ SV' := fun h => hcol ((lastBasis_mem_span_iff V').mp h)
    have hinf : SV' ⊓ L = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v ⟨hv1, hv2⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv2
      by_cases ha : a = 0
      · simp [ha]
      · exfalso
        have hmem : a⁻¹ • (a • eL) ∈ SV' := Submodule.smul_mem _ _ hv1
        rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hmem
        exact heL_notin hmem
    have hk : Module.finrank ℚ (↥(SV' ⊓ L)) = 0 := by rw [hinf, finrank_bot]
    omega

end RankDeletionContraction

end Cslib.Combinatorics.OrderedFieldConvexity
