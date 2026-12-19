/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Homological.SnakeFiveNineLongExactSchanuelAndHilbertSyzygy.ChainComplex
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Exterior Koszul Complex and Regular-Sequence Acyclicity

Constructs the exterior Koszul chain complex `K_•(x)` of an arbitrary tuple `x : Fin n → R` over
a commutative ring `[CommRing R]` without `CategoryTheory`, establishes `d_k ∘ d_{k+1} = 0`,
degree-`0` homology `H_0(K(x)) ≃ₗ[R] R ⧸ (x)`, ideal annihilation of all homology modules via the
explicit contracting homotopy `x u • id ~ 0`, and Koszul's acyclicity theorem for weakly regular
sequences (`RingTheory.Sequence.IsWeaklyRegular`).

## Main definitions

* `Cslib.Algebra.Homological.KoszulSimplex`: `k`-element subsets of `Fin n`.
* `Cslib.Algebra.Homological.koszulInsertSign`: exterior insertion sign `(-1) ^ #{j ∈ T | j < i}`.
* `Cslib.Algebra.Homological.koszulDiff`: degree-`k` Koszul differential.
* `Cslib.Algebra.Homological.koszulComplex`: Koszul chain complex `K_•(x)`.

## Main results

* `Cslib.Algebra.Homological.koszulDiff_comp_koszulDiff`: `d_k ∘ d_{k+1} = 0`.
* `Cslib.Algebra.Homological.koszulComplex_rank_and_homology_zero`: binomial rank, `H_0 ≃ R ⧸ (x)`,
  and `span (range x) ≤ Module.annihilator R (H_k(K(x)))`.
* `Cslib.Algebra.Homological.koszul_acyclic_of_isWeaklyRegular`: Koszul acyclicity for weakly
  regular sequences.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.Homological

open scoped BigOperators

universe u

public section

/-- The `k`-element subsets of `Fin n`, indexing the degree-`k` basis of the Koszul complex. -/
abbrev KoszulSimplex (n k : ℕ) : Type :=
  {S : Finset (Fin n) // S.card = k}

/-- Exterior insertion sign `(-1) ^ #{j ∈ T | j < i}`. -/
@[expose] def koszulInsertSign {n : ℕ} (T : Finset (Fin n)) (i : Fin n) : ℤ :=
  (-1 : ℤ) ^ (T.filter fun j : Fin n => j < i).card

/-- Degree-`k` differential `d_k : K_{k+1}(x) →ₗ[R] K_k(x)` of the Koszul complex. -/
@[expose] def koszulDiff (R : Type u) [CommRing R] {n : ℕ} (x : Fin n → R) (k : ℕ) :
    (KoszulSimplex n (k + 1) → R) →ₗ[R] (KoszulSimplex n k → R) where
  toFun f T := ∑ i : Fin n,
    if hi : i ∉ T.val then
      (koszulInsertSign T.val i : R) * x i *
        f ⟨insert i T.val, by rw [Finset.card_insert_of_notMem hi, T.property]⟩
    else 0
  map_add' _ _ := funext fun _ => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

end

section KoszulPrivate

private theorem koszulInsertSign_sq (R : Type u) [Ring R] {n : ℕ}
    (T : Finset (Fin n)) (i : Fin n) :
    (koszulInsertSign T i : R) * (koszulInsertSign T i : R) = 1 := by
  rw [koszulInsertSign, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow]

private theorem koszulInsertSign_swap_lt {n : ℕ} (T : Finset (Fin n)) {i j : Fin n}
    (hij : i < j) (hi : i ∉ T) :
    koszulInsertSign T i * koszulInsertSign (insert i T) j =
      -(koszulInsertSign T j * koszulInsertSign (insert j T) i) := by
  have h1 : (insert i T).filter (· < j) = insert i (T.filter (· < j)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨ht, hlt⟩ => ht.imp id (⟨·, hlt⟩),
      fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hij⟩) (fun ⟨ht, hlt⟩ => ⟨Or.inr ht, hlt⟩)⟩
  have h2 : (insert j T).filter (· < i) = T.filter (· < i) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨ht, hlt⟩ =>
        ⟨ht.resolve_left (fun he => lt_irrefl i (lt_trans hij (he ▸ hlt))), hlt⟩,
      fun ⟨ht, hlt⟩ => ⟨Or.inr ht, hlt⟩⟩
  have h1_not : i ∉ T.filter (· < j) := fun h => hi (Finset.mem_filter.mp h).left
  simp only [koszulInsertSign, h1, Finset.card_insert_of_notMem h1_not, h2, pow_succ]
  ring

private theorem koszulInsertSign_swap (R : Type u) [Ring R] {n : ℕ} (T : Finset (Fin n))
    {i j : Fin n} (hne : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) :
    (koszulInsertSign T i : R) * (koszulInsertSign (insert i T) j : R) +
      (koszulInsertSign T j : R) * (koszulInsertSign (insert j T) i : R) = 0 := by
  have hZ : koszulInsertSign T i * koszulInsertSign (insert i T) j +
      koszulInsertSign T j * koszulInsertSign (insert j T) i = 0 :=
    (lt_or_gt_of_ne hne).elim
      (fun hij => by rw [koszulInsertSign_swap_lt T hij hi, neg_add_cancel])
      (fun hji => by rw [koszulInsertSign_swap_lt T hji hj, add_neg_cancel])
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_zero] using congrArg (Int.cast (R := R)) hZ

private theorem sum_antisym_fin {R : Type u} [AddCommGroup R] :
    ∀ {n : ℕ} (F : Fin n → Fin n → R),
      (∀ i, F i i = 0) → (∀ i j, i ≠ j → F i j + F j i = 0) →
      ∑ i : Fin n, ∑ j : Fin n, F i j = 0
  | 0, _, _, _ => by simp
  | n + 1, F, hdiag, hanti => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc]
    rw [Finset.sum_add_distrib, hdiag (Fin.last n), add_zero, add_assoc,
      ← Finset.sum_add_distrib,
      sum_antisym_fin (fun i j => F i.castSucc j.castSucc) (fun i => hdiag i.castSucc)
        (fun i j hij => hanti i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h))),
      zero_add]
    exact Finset.sum_eq_zero fun i _ => hanti i.castSucc (Fin.last n) (Fin.castSucc_ne_last i)

end KoszulPrivate

public section

/-- `d_k ∘ d_{k+1} = 0` for the Koszul differential over every commutative ring `R`. -/
theorem koszulDiff_comp_koszulDiff (R : Type u) [CommRing R] {n : ℕ} (x : Fin n → R) (k : ℕ) :
    (koszulDiff R x k).comp (koszulDiff R x (k + 1)) = 0 :=
  LinearMap.ext fun f => funext fun T => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulDiff, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.zero_apply]
    trans ∑ i : Fin n, ∑ j : Fin n,
      if h : i ∉ T.val ∧ j ∉ insert i T.val then
        (koszulInsertSign T.val i : R) * (koszulInsertSign (insert i T.val) j : R) *
          (x i * x j) *
          f ⟨insert j (insert i T.val), by
            rw [Finset.card_insert_of_notMem h.right, Finset.card_insert_of_notMem h.left,
              T.property]⟩
      else 0
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∉ T.val
      · simp only [hi, not_false_eq_true, ↓reduceDIte, true_and, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      · simp only [hi, ↓reduceDIte, false_and, Finset.sum_const_zero]
    · refine sum_antisym_fin _ (fun _ => by simp) (fun i j hne => ?_)
      by_cases h : i ∉ T.val ∧ j ∉ T.val
      · obtain ⟨hi, hj⟩ := h
        have hj' : j ∉ insert i T.val := by simp [Finset.mem_insert, Ne.symm hne, hj]
        have hi' : i ∉ insert j T.val := by simp [Finset.mem_insert, hne, hi]
        simp only [hi, hj, hj', hi', not_false_eq_true, and_self, ↓reduceDIte]
        have hset : (⟨insert j (insert i T.val), by
              rw [Finset.card_insert_of_notMem hj', Finset.card_insert_of_notMem hi,
                T.property]⟩ : KoszulSimplex n (k + 2)) =
            ⟨insert i (insert j T.val), by
              rw [Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hj,
                T.property]⟩ := Subtype.ext (Finset.insert_comm j i T.val)
        rw [hset]
        calc _ = ((koszulInsertSign T.val i : R) * (koszulInsertSign (insert i T.val) j : R) +
                (koszulInsertSign T.val j : R) * (koszulInsertSign (insert j T.val) i : R)) *
                (x i * x j * f _) := by ring
          _ = 0 := by rw [koszulInsertSign_swap R T.val hne hi hj, zero_mul]
      · have h1 : ¬ (i ∉ T.val ∧ j ∉ insert i T.val) := fun ⟨hi, hj'⟩ =>
          h ⟨hi, fun hj => hj' (Finset.mem_insert_of_mem hj)⟩
        have h2 : ¬ (j ∉ T.val ∧ i ∉ insert j T.val) := fun ⟨hj, hi'⟩ =>
          h ⟨fun hi => hi' (Finset.mem_insert_of_mem hi), hj⟩
        simp only [h1, h2, ↓reduceDIte, add_zero]

/-- The Koszul chain complex `K_•(x)` of a tuple `x : Fin n → R` over `[CommRing R]`. -/
@[expose] def koszulComplex (R : Type u) [CommRing R] {n : ℕ} (x : Fin n → R) :
    ModChainComplex.{u, u} R where
  obj k := KoszulSimplex n k → R
  diff k := koszulDiff R x k
  diff_comp_diff k := koszulDiff_comp_koszulDiff R x k

end

section KoszulHomologyPrivate

private abbrev KTerm (R : Type u) (n k : ℕ) : Type u := KoszulSimplex n k → R

variable {R : Type u} [CommRing R]

private theorem ideal_ofList_take_ofFn {n : ℕ} (x : Fin n → R) (i : Fin n) :
    Ideal.ofList ((List.ofFn x).take i.val) • (⊤ : Submodule R R) =
      Ideal.span (x '' {j : Fin n | j < i}) := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_take_iff_getElem, List.getElem_ofFn,
    List.length_ofFn]
  exact ⟨fun ⟨k, hk, heq⟩ => ⟨⟨k, by omega⟩, show k < i.val by omega, heq⟩,
    fun ⟨j, hj, heq⟩ => ⟨j.val, by omega, heq⟩⟩

private theorem isWeaklyRegular_ofFn_mp {n : ℕ} (x : Fin n → R)
    (h : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) (i : Fin n) (r : R)
    (hr : r * x i ∈ Ideal.span (x '' {j : Fin n | j < i})) :
    r ∈ Ideal.span (x '' {j : Fin n | j < i}) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff_fin] at h
  have hi := h ⟨i.val, (List.length_ofFn (f := x)).symm ▸ i.isLt⟩
  rw [ideal_ofList_take_ofFn x i,
    show (List.ofFn x)[(⟨i.val, _⟩ : Fin (List.ofFn x).length)] = x i by simp] at hi
  have hq : (x i) • (Submodule.Quotient.mk r : R ⧸ Ideal.span (x '' {j : Fin n | j < i})) =
      (x i) • 0 := by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm,
      Submodule.Quotient.mk_eq_zero]
    exact hr
  exact (Submodule.Quotient.mk_eq_zero _).mp (hi hq)

private def koszulEmptySimplex (n : ℕ) : KoszulSimplex n 0 := ⟨∅, Finset.card_empty⟩

private theorem koszulSimplex_zero_eq {n : ℕ} (S : KoszulSimplex n 0) : S = koszulEmptySimplex n :=
  Subtype.ext (Finset.card_eq_zero.mp S.property)

private noncomputable def koszulCyclesZeroEquiv {n : ℕ} (x : Fin n → R) :
    cyclesSubmod (koszulComplex R x) 0 ≃ₗ[R] R :=
  LinearEquiv.ofBijective
    ({ toFun := fun z => z.val (koszulEmptySimplex n), map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : cyclesSubmod (koszulComplex R x) 0 →ₗ[R] R)
    ⟨fun _ _ h => Subtype.ext (funext fun S => (koszulSimplex_zero_eq S).symm ▸ h),
     fun r => ⟨⟨fun _ => r, trivial⟩, rfl⟩⟩

private theorem koszulDiff_zero_empty {n : ℕ} (x : Fin n → R) (g : KTerm R n 1) :
    koszulDiff R x 0 g (koszulEmptySimplex n) =
      ∑ i : Fin n, x i * g ⟨{i}, Finset.card_singleton i⟩ := by
  dsimp only [koszulDiff, koszulEmptySimplex, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceDIte, koszulInsertSign,
    Finset.filter_empty, Finset.card_empty, pow_zero, Int.cast_one, one_mul]
  rfl

private theorem koszulH0_boundaries_eq {n : ℕ} (x : Fin n → R) :
    ((boundariesSubmod (koszulComplex R x) 0).comap
        (cyclesSubmod (koszulComplex R x) 0).subtype).map
      (koszulCyclesZeroEquiv (R := R) x).toLinearMap = Ideal.span (Set.range x) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · rintro r ⟨z, hz, rfl⟩
    obtain ⟨g : KTerm R n 1, hg⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hz)
    change z.val (koszulEmptySimplex n) ∈ Ideal.span (Set.range x)
    rw [show z.val (koszulEmptySimplex n) = koszulDiff R x 0 g (koszulEmptySimplex n) from
      (congrFun hg (koszulEmptySimplex n)).symm, koszulDiff_zero_empty]
    exact Submodule.sum_mem _ fun i _ =>
      (Ideal.span (Set.range x)).mul_mem_right _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    let g : KTerm R n 1 := fun S => if S.val = {i} then 1 else 0
    refine ⟨⟨koszulDiff R x 0 g, trivial⟩, Submodule.mem_comap.mpr ⟨g, rfl⟩, ?_⟩
    change koszulDiff R x 0 g (koszulEmptySimplex n) = x i
    rw [koszulDiff_zero_empty, Finset.sum_eq_single i]
    · simp only [g, ↓reduceIte, mul_one]
    · exact fun j _ hji => by simp [g, Finset.singleton_injective.ne hji]
    · exact fun hi => absurd (Finset.mem_univ i) hi

private noncomputable def koszulH0Equiv {n : ℕ} (x : Fin n → R) :
    homologyMod (koszulComplex R x) 0 ≃ₗ[R] (R ⧸ Ideal.span (Set.range x)) :=
  Submodule.Quotient.equiv _ _ (koszulCyclesZeroEquiv x) (koszulH0_boundaries_eq x)

private def koszulContract {n : ℕ} (u : Fin n) (k : ℕ) : KTerm R n k →ₗ[R] KTerm R n (k + 1) where
  toFun f S :=
    if hu : u ∈ S.val then
      (koszulInsertSign (S.val.erase u) u : R) *
        f ⟨S.val.erase u, by
          have := Finset.card_erase_add_one hu
          have := S.property
          omega⟩
    else 0
  map_add' _ _ := funext fun _ => by
    dsimp only [Pi.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' _ _ := funext fun _ => by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [mul_left_comm]

private theorem koszulContract_zero {n : ℕ} (x : Fin n → R) (u : Fin n)
    (f : KTerm R n 0) (T : KoszulSimplex n 0) :
    x u * f T = ((koszulDiff R x 0).comp (koszulContract (R := R) u 0)) f T := by
  rw [koszulSimplex_zero_eq T, LinearMap.comp_apply, koszulDiff_zero_empty, Finset.sum_eq_single u]
  · simp only [koszulContract, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_singleton, ↓reduceDIte,
      Finset.erase_singleton, koszulInsertSign, Finset.filter_empty, Finset.card_empty, pow_zero,
      Int.cast_one, one_mul, koszulEmptySimplex]
  · exact fun i _ hiu => by
      simp [koszulContract, Finset.mem_singleton, Ne.symm hiu]
  · exact fun hu => absurd (Finset.mem_univ u) hu

private theorem koszulInsertSign_erase_cancel {n : ℕ} {T : Finset (Fin n)} {u i : Fin n}
    (hu : u ∈ T) (hi : i ∉ T) (hiu : i ≠ u) :
    (koszulInsertSign T i : R) * (koszulInsertSign ((insert i T).erase u) u : R) +
      (koszulInsertSign (T.erase u) u : R) * (koszulInsertSign (T.erase u) i : R) = 0 := by
  have hsw := koszulInsertSign_swap R (T.erase u) (Ne.symm hiu) (Finset.notMem_erase u T)
    (fun h => hi (Finset.mem_of_mem_erase h))
  rw [Finset.insert_erase hu, ← Finset.erase_insert_of_ne hiu] at hsw
  set a := (koszulInsertSign (T.erase u) u : R)
  set d := (koszulInsertSign ((insert i T).erase u) u : R)
  calc _ = (a * a) * ((koszulInsertSign T i : R) * d) +
        (a * (koszulInsertSign (T.erase u) i : R)) * (d * d) := by
          rw [koszulInsertSign_sq R (T.erase u) u, one_mul,
            koszulInsertSign_sq R ((insert i T).erase u) u, mul_one]
    _ = a * (a * (koszulInsertSign T i : R) + (koszulInsertSign (T.erase u) i : R) * d) * d := by
          ring
    _ = 0 := by rw [hsw, mul_zero, zero_mul]

private theorem koszulContract_succ_mem {n : ℕ} (x : Fin n → R) (u : Fin n) (k : ℕ)
    (f : KTerm R n (k + 1)) (T : KoszulSimplex n (k + 1)) (hu : u ∈ T.val) :
    x u * f T =
      (koszulDiff R x (k + 1)) ((koszulContract (R := R) u (k + 1)) f) T +
        (koszulContract (R := R) u k) ((koszulDiff R x k) f) T := by
  dsimp only [koszulDiff, koszulContract, LinearMap.coe_mk, AddHom.coe_mk]
  have hu_er : u ∉ T.val.erase u := Finset.notMem_erase u T.val
  let swapS (i : Fin n) (hi : i ∉ T.val.erase u) : KoszulSimplex n (k + 1) :=
    ⟨insert i (T.val.erase u),
      (Finset.card_insert_of_notMem hi).trans ((Finset.card_erase_add_one hu).trans T.property)⟩
  simp only [hu, ↓reduceDIte, Finset.mul_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase (f := fun i => (koszulInsertSign (T.val.erase u) u : R) * _) _
      (Finset.mem_univ u)]
  simp only [hu, not_true_eq_false, ↓reduceDIte, zero_add, hu_er, not_false_eq_true]
  have hterm_u : (koszulInsertSign (T.val.erase u) u : R) *
      ((koszulInsertSign (T.val.erase u) u : R) * x u * f (swapS u hu_er)) = x u * f T := by
    rw [show swapS u hu_er = T from Subtype.ext (Finset.insert_erase hu),
      ← mul_assoc, ← mul_assoc, koszulInsertSign_sq R (T.val.erase u) u, one_mul]
  rw [hterm_u, add_comm (x u * f T), ← add_assoc, ← Finset.sum_add_distrib]
  refine (zero_add (x u * f T)).symm.trans (congrArg (· + x u * f T) (Finset.sum_eq_zero ?_).symm)
  intro i hi_er
  have hiu : i ≠ u := (Finset.mem_erase.mp hi_er).left
  by_cases hi : i ∉ T.val
  · have hi' : i ∉ T.val.erase u := fun h => hi (Finset.mem_of_mem_erase h)
    have hu' : u ∈ insert i T.val := Finset.mem_insert_of_mem hu
    simp only [hi, hi', not_false_eq_true, hu', ↓reduceDIte]
    have hsimp : (⟨(insert i T.val).erase u,
          (congrArg Finset.card (Finset.erase_insert_of_ne hiu)).trans (swapS i hi').property⟩ :
        KoszulSimplex n (k + 1)) = swapS i hi' := Subtype.ext (Finset.erase_insert_of_ne hiu)
    rw [hsimp]
    calc _ = ((koszulInsertSign T.val i : R) *
            (koszulInsertSign ((insert i T.val).erase u) u : R) +
          (koszulInsertSign (T.val.erase u) u : R) *
            (koszulInsertSign (T.val.erase u) i : R)) * (x i * f (swapS i hi')) := by ring
      _ = 0 := by rw [koszulInsertSign_erase_cancel hu hi hiu, zero_mul]
  · have hi' : i ∈ T.val.erase u := Finset.mem_erase.mpr ⟨hiu, not_not.mp hi⟩
    simp only [hi, hi', not_true_eq_false, ↓reduceDIte, mul_zero, add_zero]

private theorem koszulContract_succ_notMem {n : ℕ} (x : Fin n → R) (u : Fin n) (k : ℕ)
    (f : KTerm R n (k + 1)) (T : KoszulSimplex n (k + 1)) (hu : u ∉ T.val) :
    x u * f T =
      (koszulDiff R x (k + 1)) ((koszulContract (R := R) u (k + 1)) f) T +
        (koszulContract (R := R) u k) ((koszulDiff R x k) f) T := by
  dsimp only [koszulDiff, koszulContract, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hu, ↓reduceDIte, add_zero]
  rw [Finset.sum_eq_single u]
  · have her : (insert u T.val).erase u = T.val := Finset.erase_insert hu
    simp only [hu, not_false_eq_true, Finset.mem_insert_self, ↓reduceDIte]
    rw [show (⟨(insert u T.val).erase u, (congrArg Finset.card her).trans T.property⟩ :
        KoszulSimplex n (k + 1)) = T from Subtype.ext her, her,
      mul_mul_mul_comm, koszulInsertSign_sq R T.val u, one_mul]
  · intro i _ hiu
    by_cases hi : i ∉ T.val
    · have hnot : u ∉ insert i T.val := by simp [Finset.mem_insert, Ne.symm hiu, hu]
      simp only [hi, not_false_eq_true, hnot, ↓reduceDIte, mul_zero]
    · simp only [hi, ↓reduceDIte]
  · exact fun h => absurd (Finset.mem_univ u) h

private abbrev koszulMulHom {n : ℕ} (x : Fin n → R) (u : Fin n) :
    ChainComplexHom (koszulComplex R x) (koszulComplex R x) :=
  ⟨fun _ => x u • LinearMap.id, fun _ => LinearMap.ext fun _ => by simp⟩

private abbrev koszulZeroHom {n : ℕ} (x : Fin n → R) :
    ChainComplexHom (koszulComplex R x) (koszulComplex R x) :=
  ⟨fun _ => 0, fun _ => by simp⟩

private theorem koszulContract_homotopy {n : ℕ} (x : Fin n → R) (u : Fin n) :
    IsChainHomotopic (koszulMulHom x u) (koszulZeroHom x) :=
  ⟨fun k => koszulContract u k,
   LinearMap.ext fun f => funext fun T => by
     rw [LinearMap.sub_apply, LinearMap.zero_apply, sub_zero]
     exact koszulContract_zero x u f T,
   fun k => LinearMap.ext fun f => funext fun T => by
     rw [LinearMap.sub_apply, LinearMap.zero_apply, sub_zero]
     exact if hu : u ∈ T.val then koszulContract_succ_mem x u k f T hu
       else koszulContract_succ_notMem x u k f T hu⟩

private def koszulShift {n : ℕ} (x' : Fin n → R) : ModChainComplex.{u, u} R where
  obj | 0 => PUnit.{u + 1} | k' + 1 => KTerm R n k'
  instAddCommGroup | 0 => inferInstance | _ + 1 => inferInstance
  instModule | 0 => inferInstance | _ + 1 => inferInstance
  diff | 0 => 0 | k' + 1 => koszulDiff R x' k'
  diff_comp_diff | 0 => LinearMap.zero_comp _ | k' + 1 => koszulDiff_comp_koszulDiff R x' k'

private def liftSimplex {n k : ℕ} (S : KoszulSimplex n k) : KoszulSimplex (n + 1) k :=
  ⟨S.val.map Fin.castSuccEmb, by rw [Finset.card_map, S.property]⟩

private def liftLastSimplex {n k : ℕ} (S : KoszulSimplex n k) : KoszulSimplex (n + 1) (k + 1) :=
  ⟨insert (Fin.last n) (S.val.map Fin.castSuccEmb), by
    have hnot : Fin.last n ∉ S.val.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, S.property]⟩

private def dropLastFinset {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => j.castSucc ∈ S

@[local simp]
private theorem mem_dropLastFinset {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin n) :
    j ∈ dropLastFinset S ↔ j.castSucc ∈ S := by
  simp [dropLastFinset]

private theorem map_dropLastFinset_of_notMem {n : ℕ} {S : Finset (Fin (n + 1))}
    (hnot : Fin.last n ∉ S) : (dropLastFinset S).map Fin.castSuccEmb = S := by
  ext i
  simp only [Finset.mem_map, mem_dropLastFinset, Fin.castSuccEmb_apply]
  exact ⟨fun ⟨_, hj, h⟩ => h ▸ hj,
    fun hi => Fin.lastCases (fun h => absurd h hnot) (fun j hj => ⟨j, hj, rfl⟩) i hi⟩

private theorem insert_map_dropLastFinset_of_mem {n : ℕ} {S : Finset (Fin (n + 1))}
    (hmem : Fin.last n ∈ S) :
    insert (Fin.last n) ((dropLastFinset S).map Fin.castSuccEmb) = S := by
  ext i
  simp only [Finset.mem_insert, Finset.mem_map, mem_dropLastFinset, Fin.castSuccEmb_apply]
  exact ⟨fun h => h.elim (fun he => he ▸ hmem) (fun ⟨_, hj, he⟩ => he ▸ hj),
    fun hi => Fin.lastCases (fun _ => Or.inl rfl) (fun j hj => Or.inr ⟨j, hj, rfl⟩) i hi⟩

private def unliftSimplex {n k : ℕ} (S : KoszulSimplex (n + 1) k)
    (hnot : Fin.last n ∉ S.val) : KoszulSimplex n k :=
  ⟨dropLastFinset S.val,
    (Finset.card_map _).symm.trans
      ((congrArg Finset.card (map_dropLastFinset_of_notMem hnot)).trans S.property)⟩

private def unliftLastSimplex {n k : ℕ} (S : KoszulSimplex (n + 1) (k + 1))
    (hmem : Fin.last n ∈ S.val) : KoszulSimplex n k :=
  ⟨dropLastFinset S.val, Nat.succ.inj <| by
    have hnot : Fin.last n ∉ (dropLastFinset S.val).map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    simpa only [Finset.card_insert_of_notMem hnot, Finset.card_map, S.property] using
      congrArg Finset.card (insert_map_dropLastFinset_of_mem hmem)⟩

private theorem unliftSimplex_liftSimplex {n k : ℕ} (S : KoszulSimplex n k)
    (hnot : Fin.last n ∉ (liftSimplex S).val) : unliftSimplex (liftSimplex S) hnot = S :=
  Subtype.ext (Finset.ext fun _ => by simp [unliftSimplex, liftSimplex])

private theorem liftSimplex_unliftSimplex {n k : ℕ} (S : KoszulSimplex (n + 1) k)
    (hnot : Fin.last n ∉ S.val) : liftSimplex (unliftSimplex S hnot) = S :=
  Subtype.ext (map_dropLastFinset_of_notMem hnot)

private theorem unliftLastSimplex_liftLastSimplex {n k : ℕ} (S : KoszulSimplex n k)
    (hmem : Fin.last n ∈ (liftLastSimplex S).val) :
    unliftLastSimplex (liftLastSimplex S) hmem = S :=
  Subtype.ext (Finset.ext fun _ => by
    simp [unliftLastSimplex, liftLastSimplex, Fin.castSucc_ne_last])

private theorem liftLastSimplex_unliftLastSimplex {n k : ℕ} (S : KoszulSimplex (n + 1) (k + 1))
    (hmem : Fin.last n ∈ S.val) : liftLastSimplex (unliftLastSimplex S hmem) = S :=
  Subtype.ext (insert_map_dropLastFinset_of_mem hmem)

private theorem koszulInsertSign_map_castSucc {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    koszulInsertSign (T.map Fin.castSuccEmb) i.castSucc = koszulInsertSign T i := by
  have heq : (T.map Fin.castSuccEmb).filter (· < i.castSucc) =
      (T.filter (· < i)).map Fin.castSuccEmb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply]
    exact ⟨fun ⟨⟨t, ht, hteq⟩, hlt⟩ =>
        ⟨t, ⟨ht, Fin.castSucc_lt_castSucc_iff.mp (hteq ▸ hlt)⟩, hteq⟩,
      fun ⟨t, ⟨ht, hlt⟩, hteq⟩ => ⟨⟨t, ht, hteq⟩, hteq ▸ Fin.castSucc_lt_castSucc_iff.mpr hlt⟩⟩
  simp only [koszulInsertSign, heq, Finset.card_map]

private theorem koszulInsertSign_insert_last {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    koszulInsertSign (insert (Fin.last n) (T.map Fin.castSuccEmb)) i.castSucc =
      koszulInsertSign T i := by
  have hfilt : (insert (Fin.last n) (T.map Fin.castSuccEmb)).filter (· < i.castSucc) =
      (T.map Fin.castSuccEmb).filter (· < i.castSucc) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hj, hlt⟩ =>
        ⟨hj.resolve_left (fun he => lt_irrefl _ (lt_trans (Fin.castSucc_lt_last i) (he ▸ hlt))),
          hlt⟩,
      fun ⟨hj, hlt⟩ => ⟨Or.inr hj, hlt⟩⟩
  simp only [koszulInsertSign, hfilt]
  exact koszulInsertSign_map_castSucc T i

private def koszulInclMap {n : ℕ} (k : ℕ) : KTerm R n k →ₗ[R] KTerm R (n + 1) k where
  toFun g S := if hnot : Fin.last n ∉ S.val then g (unliftSimplex S hnot) else 0
  map_add' _ _ := funext fun _ => by
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' _ _ := funext fun _ => by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private theorem koszulIncl_comm {n : ℕ} (x : Fin (n + 1) → R) (k : ℕ) :
    (koszulDiff R x k).comp (koszulInclMap (k + 1)) =
      (koszulInclMap k).comp (koszulDiff R (fun i : Fin n => x i.castSucc) k) :=
  LinearMap.ext fun g => funext fun S => by
    symm
    change koszulInclMap k (koszulDiff R (fun i : Fin n => x i.castSucc) k g) S =
      koszulDiff R x k (koszulInclMap (k + 1) g) S
    dsimp only [koszulInclMap, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hnot : Fin.last n ∉ S.val
    · simp only [hnot, not_false_eq_true, ↓reduceDIte]
      rw [Fin.sum_univ_castSucc]
      simp only [Finset.mem_insert_self, not_true_eq_false, ↓reduceDIte, mul_zero, dite_eq_ite,
        ite_self, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem_iff : i.castSucc ∉ S.val ↔ i ∉ (unliftSimplex S hnot).val := by simp [unliftSimplex]
      by_cases hi : i.castSucc ∉ S.val
      · have hi' : i ∉ (unliftSimplex S hnot).val := hmem_iff.mp hi
        have hnot' : Fin.last n ∉ insert i.castSucc S.val := by
          simp [Finset.mem_insert, Ne.symm (Fin.castSucc_ne_last i), hnot]
        simp only [hi, hi', hnot', not_false_eq_true, ↓reduceDIte]
        rw [show koszulInsertSign S.val i.castSucc = koszulInsertSign (unliftSimplex S hnot).val i
            by
              rw [← map_dropLastFinset_of_notMem hnot, koszulInsertSign_map_castSucc]
              rfl,
          show unliftSimplex ⟨insert i.castSucc S.val,
                by rw [Finset.card_insert_of_notMem hi, S.property]⟩ hnot' =
              ⟨insert i (unliftSimplex S hnot).val,
                by rw [Finset.card_insert_of_notMem hi', (unliftSimplex S hnot).property]⟩ from
            Subtype.ext (Finset.ext fun _ => by simp [unliftSimplex, Fin.castSucc_inj])]
      · have hi' : ¬ (i ∉ (unliftSimplex S hnot).val) := fun h => hi (hmem_iff.mpr h)
        simp only [hi, hi', ↓reduceDIte]
    · simp only [hnot, ↓reduceDIte]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      by_cases hi : i ∉ S.val
      · have hlast_in : Fin.last n ∈ insert i S.val := Finset.mem_insert_of_mem (not_not.mp hnot)
        simp only [hi, not_false_eq_true, hlast_in, not_true_eq_false, ↓reduceDIte, mul_zero]
      · simp only [hi, ↓reduceDIte]

private def koszulIncl {n : ℕ} (x : Fin (n + 1) → R) :
    ChainComplexHom (koszulComplex R (fun i : Fin n => x i.castSucc)) (koszulComplex R x) :=
  ⟨fun k => koszulInclMap k, koszulIncl_comm x⟩

private def koszulProjMap {n : ℕ} (k : ℕ) : KTerm R (n + 1) (k + 1) →ₗ[R] KTerm R n k where
  toFun f S := f (liftLastSimplex S)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem koszulProj_comm {n : ℕ} (x : Fin (n + 1) → R) (k' : ℕ) :
    (koszulDiff R (fun i : Fin n => x i.castSucc) k').comp (koszulProjMap (k' + 1)) =
      (koszulProjMap k').comp (koszulDiff R x (k' + 1)) :=
  LinearMap.ext fun f => funext fun S => by
    change koszulDiff R (fun i : Fin n => x i.castSucc) k' (koszulProjMap (k' + 1) f) S =
      koszulProjMap k' (koszulDiff R x (k' + 1) f) S
    dsimp only [koszulProjMap, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_castSucc]
    have hlast_in : Fin.last n ∈ (liftLastSimplex S).val := Finset.mem_insert_self _ _
    simp only [hlast_in, not_true_eq_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem_iff : i.castSucc ∉ (liftLastSimplex S).val ↔ i ∉ S.val := by
      simp [liftLastSimplex, Fin.castSucc_ne_last]
    by_cases hi : i.castSucc ∉ (liftLastSimplex S).val
    · have hi' : i ∉ S.val := hmem_iff.mp hi
      simp only [hi, hi', not_false_eq_true, ↓reduceDIte]
      rw [show koszulInsertSign (liftLastSimplex S).val i.castSucc = koszulInsertSign S.val i from
          koszulInsertSign_insert_last S.val i,
        show (⟨insert i.castSucc (liftLastSimplex S).val,
              by rw [Finset.card_insert_of_notMem hi, (liftLastSimplex S).property]⟩ :
            KoszulSimplex (n + 1) (k' + 2)) =
            liftLastSimplex ⟨insert i S.val,
              by rw [Finset.card_insert_of_notMem hi', S.property]⟩ from
          Subtype.ext ((Finset.insert_comm _ _ _).trans
            (congrArg (insert (Fin.last n)) (Finset.map_insert _ _ _).symm))]
    · have hi' : ¬ (i ∉ S.val) := fun h => hi (hmem_iff.mpr h)
      simp only [hi, hi', ↓reduceDIte]

private def koszulProj {n : ℕ} (x : Fin (n + 1) → R) :
    ChainComplexHom (koszulComplex R x) (koszulShift (fun i : Fin n => x i.castSucc)) where
  f | 0 => 0 | k' + 1 => koszulProjMap k'
  comm | 0 => LinearMap.zero_comp _ | k' + 1 => koszulProj_comm x k'

private theorem koszul_ses {n : ℕ} (x : Fin (n + 1) → R) (k : ℕ) :
    IsShortExact ((koszulIncl x).f k) ((koszulProj x).f k) := by
  refine ⟨fun g₁ g₂ h => funext fun S => ?_, fun f => ?_, ?_⟩
  · have hnot : Fin.last n ∉ (liftSimplex S).val := by simp [liftSimplex, Fin.castSucc_ne_last]
    have hS : koszulInclMap k g₁ (liftSimplex S) = koszulInclMap k g₂ (liftSimplex S) :=
      congrFun h (liftSimplex S)
    simpa only [koszulInclMap, LinearMap.coe_mk, AddHom.coe_mk, hnot, not_false_eq_true,
      ↓reduceDIte, unliftSimplex_liftSimplex] using hS
  · refine ⟨fun hf => ⟨fun S => f (liftSimplex S), funext fun S => ?_⟩, fun ⟨g, hg⟩ => ?_⟩
    · change (if hnot : Fin.last n ∉ S.val then f (liftSimplex (unliftSimplex S hnot)) else 0) = f S
      by_cases hnot : Fin.last n ∉ S.val
      · simp only [hnot, not_false_eq_true, ↓reduceDIte, liftSimplex_unliftSimplex]
      · have hlast : Fin.last n ∈ S.val := not_not.mp hnot
        simp only [hnot, ↓reduceDIte]
        cases k with
        | zero => exact absurd ((koszulSimplex_zero_eq S) ▸ hlast) (Finset.notMem_empty _)
        | succ _ =>
          rw [← liftLastSimplex_unliftLastSimplex S hlast,
            show f (liftLastSimplex (unliftLastSimplex S hlast)) = 0 from congrFun hf _]
    · cases k with
      | zero => rfl
      | succ _ =>
        rw [← hg]
        refine funext fun S => ?_
        have hlast : Fin.last n ∈ (liftLastSimplex S).val := Finset.mem_insert_self _ _
        change (if hnot : Fin.last n ∉ (liftLastSimplex S).val then _ else 0) = 0
        simp only [hlast, not_true_eq_false, ↓reduceDIte]
  · cases k with
    | zero => exact fun _ => ⟨0, rfl⟩
    | succ _ =>
      intro g
      refine ⟨fun S => if hlast : Fin.last n ∈ S.val then g (unliftLastSimplex S hlast) else 0,
        funext fun S => ?_⟩
      have hlast : Fin.last n ∈ (liftLastSimplex S).val := Finset.mem_insert_self _ _
      change (if hlast' : Fin.last n ∈ (liftLastSimplex S).val then
        g (unliftLastSimplex (liftLastSimplex S) hlast') else 0) = g S
      simp only [hlast, ↓reduceDIte, unliftLastSimplex_liftLastSimplex]

private noncomputable def koszulShiftHomologyEquiv {n : ℕ} (x' : Fin n → R) (k : ℕ) :
    homologyMod (koszulShift x') (k + 1) ≃ₗ[R] homologyMod (koszulComplex R x') k :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq _ _ (by cases k with | zero => exact LinearMap.ker_zero | succ _ => rfl))
    (by
      ext z
      simp only [Submodule.mem_map, Submodule.mem_comap]
      exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hz =>
        ⟨⟨z.val, match k with | 0 => rfl | _ + 1 => z.property⟩, hz, rfl⟩⟩)

omit [CommRing R] in
private theorem image_castSucc_lt {n : ℕ} (x : Fin (n + 1) → R) (u : Fin (n + 1)) :
    (fun i : Fin n => x i.castSucc) '' {j : Fin n | j.castSucc < u} =
      x '' {j : Fin (n + 1) | j < u} := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨j, hj, hy⟩ => ⟨j.castSucc, hj, hy⟩, ?_⟩
  rintro ⟨j, hj, rfl⟩
  exact Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last u))) (fun t ht => ⟨t, ht, rfl⟩)
    j hj

private theorem koszul_connectingHom_zero_injective {n : ℕ} (x : Fin (n + 1) → R)
    (hlast : ∀ r : R,
      r * x (Fin.last n) ∈ Ideal.span (x '' {j : Fin (n + 1) | j < Fin.last n}) →
        r ∈ Ideal.span (x '' {j : Fin (n + 1) | j < Fin.last n})) :
    Function.Injective (connectingHom (koszul_ses x) 0) := by
  let x' : Fin n → R := fun i => x i.castSucc
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let b : KTerm R (n + 1) 1 := fun S =>
    if Fin.last n ∈ S.val then c.val (koszulEmptySimplex n) else 0
  have hb : (koszulProj x).f 1 b = c.val := funext fun S => by
    rw [koszulSimplex_zero_eq S]
    change b (liftLastSimplex (koszulEmptySimplex n)) = c.val (koszulEmptySimplex n)
    simp only [b, liftLastSimplex, Finset.mem_insert_self, ↓reduceIte]
  let a : cyclesSubmod (koszulComplex R x') 0 :=
    ⟨fun _ => x (Fin.last n) * c.val (koszulEmptySimplex n), trivial⟩
  have ha : (koszulIncl x).f 0 a.val = (koszulComplex R x).diff 0 b := funext fun S => by
    rw [koszulSimplex_zero_eq S]
    change koszulInclMap 0 a.val (koszulEmptySimplex (n + 1)) =
      koszulDiff R x 0 b (koszulEmptySimplex (n + 1))
    rw [koszulDiff_zero_empty, Finset.sum_eq_single (Fin.last n)]
    · simp only [koszulInclMap, koszulEmptySimplex, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.notMem_empty, not_false_eq_true, ↓reduceDIte, a, b, Finset.mem_singleton, ↓reduceIte]
    · exact fun i _ hne => by simp [b, Finset.mem_singleton, Ne.symm hne]
    · exact fun h => absurd (Finset.mem_univ _) h
  have ha0 : Submodule.mkQ _ a = (0 : homologyMod (koszulComplex R x') 0) :=
    (connectingHom_mk_eq (koszul_ses x) 0 c b a hb ha).symm.trans hq
  have hrange_eq : Set.range x' = x '' {j : Fin (n + 1) | j < Fin.last n} := by
    rw [← image_castSucc_lt x (Fin.last n), ← Set.image_univ]
    exact congrArg (x' '' ·) (Set.eq_univ_of_forall fun i => Fin.castSucc_lt_last i).symm
  have hc_in : c.val (koszulEmptySimplex n) ∈ Ideal.span (Set.range x') :=
    hrange_eq ▸ hlast (c.val (koszulEmptySimplex n)) (by
      rw [← hrange_eq, mul_comm]
      exact (Submodule.Quotient.mk_eq_zero _).mp
        ((congrArg (koszulH0Equiv x') ha0).trans (map_zero _) :
          Submodule.mkQ (Ideal.span (Set.range x'))
            (x (Fin.last n) * c.val (koszulEmptySimplex n)) = 0))
  exact (koszulShiftHomologyEquiv x' 0).injective
    (((koszulH0Equiv x').injective
      (((Submodule.Quotient.mk_eq_zero _).mpr hc_in).trans (map_zero _).symm)).trans
      (map_zero _).symm)

private theorem koszul_acyclic_aux :
    ∀ (n : ℕ) (x : Fin n → R),
      (∀ (i : Fin n) (r : R),
        r * x i ∈ Ideal.span (x '' {j : Fin n | j < i}) →
          r ∈ Ideal.span (x '' {j : Fin n | j < i})) →
      ∀ k : ℕ, 1 ≤ k → Subsingleton (homologyMod (koszulComplex R x) k)
  | 0, _, _, k, hk =>
    have hempty : IsEmpty (KoszulSimplex 0 k) :=
      ⟨fun ⟨S, hS⟩ => Nat.ne_of_gt hk (by simpa [Finset.eq_empty_of_isEmpty S] using hS.symm)⟩
    ⟨fun q₁ q₂ => by
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun S => hempty.elim S))⟩
  | n + 1, x, hreg, k, hk => by
    let x' : Fin n → R := fun i => x i.castSucc
    have hreg' : ∀ (i : Fin n) (r : R),
        r * x' i ∈ Ideal.span (x' '' {j : Fin n | j < i}) →
          r ∈ Ideal.span (x' '' {j : Fin n | j < i}) := fun i r hr => by
      have hset : x' '' {j : Fin n | j < i} = x '' {j : Fin (n + 1) | j < i.castSucc} := by
        simpa only [Fin.castSucc_lt_castSucc_iff] using image_castSucc_lt x i.castSucc
      rw [hset] at hr ⊢
      exact hreg i.castSucc r hr
    have hih := koszul_acyclic_aux n x' hreg'
    have hles := long_exact_homology_sequence (koszul_ses x)
    rcases k with _ | _ | m
    · omega
    · have _ := hih 1 le_rfl
      exact subsingleton_of_forall_eq 0 fun q => by
        obtain ⟨q', rfl⟩ := (hles.left 1 q).mp (koszul_connectingHom_zero_injective x
          (hreg (Fin.last n)) (by rw [(hles.right.left 0).apply_apply_eq_zero q, map_zero]))
        rw [Subsingleton.elim q' 0, map_zero]
    · have _ := hih (m + 2) (by omega)
      have _ := hih (m + 1) (by omega)
      have _ : Subsingleton (homologyMod (koszulShift x') (m + 2)) :=
        (koszulShiftHomologyEquiv x' (m + 1)).toEquiv.subsingleton
      exact subsingleton_of_forall_eq 0 fun q => by
        obtain ⟨q', rfl⟩ := (hles.left (m + 2) q).mp (Subsingleton.elim _ _)
        rw [Subsingleton.elim q' 0, map_zero]

end KoszulHomologyPrivate

public section

/-- Rank of `KoszulSimplex n k`, degree-`0` homology `H_0(K(x)) ≃ₗ[R] R ⧸ (x)`, and ideal
annihilation `span (range x) ≤ Module.annihilator R (H_k(K(x)))` for every tuple `x : Fin n → R`. -/
theorem koszulComplex_rank_and_homology_zero (R : Type u) [CommRing R] {n : ℕ}
    (x : Fin n → R) (k : ℕ) :
    Fintype.card (KoszulSimplex n k) = n.choose k ∧
    Nonempty (homologyMod (koszulComplex R x) 0 ≃ₗ[R] (R ⧸ Ideal.span (Set.range x))) ∧
    Ideal.span (Set.range x) ≤ Module.annihilator R (homologyMod (koszulComplex R x) k) := by
  refine ⟨?_, ⟨koszulH0Equiv x⟩, Ideal.span_le.mpr ?_⟩
  · rw [Fintype.card_subtype,
      show Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) =
        Finset.univ.powersetCard k from Finset.ext fun _ => by simp [Finset.mem_powersetCard],
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rintro _ ⟨u, rfl⟩
    refine Module.mem_annihilator.mpr fun q => ?_
    let idHom : ChainComplexHom (koszulComplex R x) (koszulComplex R x) :=
      ⟨fun _ => LinearMap.id, fun _ => rfl⟩
    have hmul := homologyMap_functorial_and_homotopic (koszulMulHom x u) (koszulZeroHom x) idHom
    have hzero := homologyMap_functorial_and_homotopic (koszulZeroHom x) (koszulZeroHom x) idHom
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hq := LinearMap.congr_fun (hmul.right.right.right (koszulContract_homotopy x u) k)
      (Submodule.mkQ _ z)
    exact (((hmul.left k z).trans (map_smul (Submodule.mkQ _) (x u) z)).symm.trans hq).trans
      ((hzero.left k z).trans (map_zero _))

/-- **Koszul Acyclicity Theorem (J.-L. Koszul 1950):** for every weakly regular sequence
`x : Fin n → R` over `[CommRing R]` (`RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)`),
`H_0(K(x)) ≃ₗ[R] R ⧸ span (range x)` and `H_k(K(x)) = 0` for all `k ≥ 1`. -/
theorem koszul_acyclic_of_isWeaklyRegular {R : Type u} [CommRing R] {n : ℕ}
    {x : Fin n → R} (hreg : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    Nonempty (homologyMod (koszulComplex R x) 0 ≃ₗ[R] (R ⧸ Ideal.span (Set.range x))) ∧
    ∀ k : ℕ, 1 ≤ k →
      Subsingleton (homologyMod (koszulComplex R x) k) ∧
      (⊤ : Submodule R (homologyMod (koszulComplex R x) k)) = ⊥ :=
  ⟨⟨koszulH0Equiv x⟩, fun k hk =>
    have hsub := koszul_acyclic_aux n x (isWeaklyRegular_ofFn_mp x hreg) k hk
    ⟨hsub, eq_bot_iff.mpr fun q _ => (Submodule.mem_bot R).mpr (Subsingleton.elim q 0)⟩⟩

end

end Cslib.Algebra.Homological
