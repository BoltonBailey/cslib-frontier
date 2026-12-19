/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init  -- shake: keep
public import Mathlib.Algebra.Order.Ring.Ordering.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsRealClosed.Basic

import CslibFrontier.Foundations.FieldTheory.NullstellensatzAndArtinSchreier.ArtinSchreierOrderings
import CslibFrontier.Foundations.FieldTheory.NullstellensatzAndArtinSchreier.RealClosedPolynomialCalculus
import CslibFrontier.Foundations.FieldTheory.NullstellensatzAndArtinSchreier.RealClosedQuadraticClosure
import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.TypeStar

/-!
# Artin–Schreier Real Closure Existence Theorem

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
construction of an algebraic real closure inside `AlgebraicClosure K` extending any field ordering
`P : Subsemiring K`, with exact codimension `Module.finrank E (AlgebraicClosure K) = 2`.

## Main results

* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.adjoin_singleton_subset_range_aeval`:
  every element of `IntermediateField.adjoin F {α}` is a polynomial in `α` when `α` is a root
  of an irreducible polynomial `p : Polynomial F`.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.artin_schreier_exists_realClosure`:
  existence of an algebraic real closure inside `AlgebraicClosure K` extending any field ordering,
  of exact codimension `2`.

## References

* E. Artin and O. Schreier (1926/1927), *Algebraische Konstruktion reeller Körper* /
  *Eine Kennzeichnung der reell abgeschlossenen Körper*, *Abh. Math. Sem. Univ. Hamburg* 5;
  T. Y. Lam, *Introduction to Quadratic Forms over Fields*.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.NullstellensatzAndArtinSchreier

universe u

/-- Every element of `IntermediateField.adjoin F {α}` is a polynomial in `α` when `α` is a root
of an irreducible polynomial `p : Polynomial F`. -/
theorem adjoin_singleton_subset_range_aeval {F L : Type*} [Field F] [Field L] [Algebra F L]
    {α : L} {p : Polynomial F} (hpirr : Irreducible p) (hα : Polynomial.aeval α p = 0) :
    ∀ z ∈ IntermediateField.adjoin F ({α} : Set L),
      ∃ g : Polynomial F, Polynomial.aeval α g = z := by
  intro z hz
  have h := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ⟨p, hpirr.ne_zero, hα⟩
  rwa [← IntermediateField.mem_toSubalgebra, h, Algebra.adjoin_singleton_eq_range_aeval] at hz

private theorem isOrdering_of_spanning_neg_one_notMem {F : Type u} [Field F] {P : Subsemiring F}
    (hspan : P.IsSpanning) (hneg1 : (-1 : F) ∉ P) : P.IsOrdering :=
  let hpre := Subsemiring.IsPreordering.of_sumSq_le hspan.sumSq_le hneg1
  ⟨hspan, hpre.support_ne_top, fun h => by
    rcases mul_eq_zero.mp (Subsemiring.isPointed_def.mp hpre.isPointed h.1 h.2) with rfl | rfl <;>
      simp⟩

private noncomputable abbrev adjoinSub {K : Type u} [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) (β : AlgebraicClosure K) :
    IntermediateField K (AlgebraicClosure K) :=
  (IntermediateField.adjoin E ({β} : Set (AlgebraicClosure K))).restrictScalars K

private theorem le_adjoinSub {K : Type u} [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) (β : AlgebraicClosure K) :
    E ≤ adjoinSub E β :=
  fun x hx => IntermediateField.algebraMap_mem
    (IntermediateField.adjoin E ({β} : Set (AlgebraicClosure K))) ⟨x, hx⟩

private noncomputable abbrev adjoinAlg {K : Type u} [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) (β : AlgebraicClosure K) :
    Algebra E (adjoinSub E β) :=
  (IntermediateField.inclusion (le_adjoinSub E β)).toRingHom.toAlgebra

private theorem adjoin_elem_aeval_lt_natDegree {F L : Type*} [Field F] [Field L] [Algebra F L]
    {α : L} {p : Polynomial F} (hpmonic : p.Monic) (hpirr : Irreducible p) (hpne1 : p ≠ 1)
    (hα : Polynomial.aeval α p = 0) (z : IntermediateField.adjoin F ({α} : Set L)) :
    ∃ g : Polynomial F, g.natDegree < p.natDegree ∧ (z : L) = Polynomial.aeval α g := by
  obtain ⟨g₀, hg₀⟩ := adjoin_singleton_subset_range_aeval hpirr hα z.val z.property
  refine ⟨g₀ %ₘ p, Polynomial.natDegree_modByMonic_lt g₀ hpmonic hpne1, ?_⟩
  have hev := congrArg (Polynomial.aeval α) (Polynomial.modByMonic_add_div g₀ p)
  rw [map_add, map_mul, hα, zero_mul, add_zero] at hev
  exact hg₀.symm.trans hev.symm

private def weightedSquaresSubsemiring {E E' : Type u} [Field E] [Field E'] [Algebra E E']
    (Q_E : Subsemiring E) : Subsemiring E' where
  carrier := {w : E' | ∃ l : List (E × E'), (∀ p ∈ l, p.fst ∈ Q_E) ∧
    (l.map fun p => algebraMap E E' p.fst * p.snd ^ 2).sum = w}
  zero_mem' := ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩
  one_mem' := ⟨[(1, 1)], fun _ hp => (List.mem_singleton.mp hp) ▸ Q_E.one_mem, by simp⟩
  add_mem' := fun ⟨l₁, hl₁, h₁⟩ ⟨l₂, hl₂, h₂⟩ =>
    ⟨l₁ ++ l₂, fun p hp => (List.mem_append.mp hp).elim (hl₁ p) (hl₂ p), by simp [h₁, h₂]⟩
  mul_mem' := fun ⟨l₁, hl₁, h₁⟩ ⟨l₂, hl₂, h₂⟩ => by
    refine ⟨l₁.flatMap fun p₁ => l₂.map fun p₂ => (p₁.fst * p₂.fst, p₁.snd * p₂.snd), ?_, ?_⟩
    · intro p hp
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := by simpa only [List.mem_flatMap, List.mem_map] using hp
      exact Q_E.mul_mem (hl₁ p₁ hp₁) (hl₂ p₂ hp₂)
    · let g : E × E' → E' := fun p => algebraMap E E' p.fst * p.snd ^ 2
      have hmul : ∀ p₁ p₂, g (p₁.fst * p₂.fst, p₁.snd * p₂.snd) = g p₁ * g p₂ := fun p₁ p₂ => by
        simp only [g, map_mul, mul_pow]
        ring
      change ((l₁.flatMap fun p₁ =>
        l₂.map fun p₂ => (p₁.fst * p₂.fst, p₁.snd * p₂.snd)).map g).sum = _
      rw [← h₁, ← h₂, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      simp only [Function.comp_def, List.map_map, hmul, List.sum_map_mul_left,
        List.sum_map_mul_right]
      rfl

private theorem mem_of_max_ext_of_weightedSum_ne_neg_one {K : Type u} [Field K]
    {E : IntermediateField K (AlgebraicClosure K)} {Q_E : Subsemiring E}
    (hmax_ext : ∀ (E' : IntermediateField K (AlgebraicClosure K)) (hle : E ≤ E')
      (Q'_E : Subsemiring E'), Q'_E.IsOrdering →
      (∀ x : E, x ∈ Q_E → (⟨x.val, hle x.property⟩ : E') ∈ Q'_E) → E' = E)
    (β : AlgebraicClosure K)
    (hneg1 : letI := adjoinAlg E β
      ∀ l : List (E × adjoinSub E β), (∀ p ∈ l, p.fst ∈ Q_E) →
        (l.map fun p => algebraMap E (adjoinSub E β) p.fst * p.snd ^ 2).sum ≠ -1) :
    β ∈ E := by
  let _ := adjoinAlg E β
  have hpre : (weightedSquaresSubsemiring (E' := adjoinSub E β) Q_E).IsPreordering :=
    ⟨by
        rintro _ ⟨x, rfl⟩
        exact ⟨[(1, x)], fun _ hp => (List.mem_singleton.mp hp) ▸ Q_E.one_mem, by simp [sq]⟩,
      fun ⟨l, hl, hsum⟩ => hneg1 l hl hsum⟩
  obtain ⟨Q'_E, hTsub, hQ'ord⟩ := exists_le_isOrdering_of_isPreordering hpre
  have hE'eq : adjoinSub E β = E := hmax_ext (adjoinSub E β) (le_adjoinSub E β) Q'_E hQ'ord
    fun x hx => hTsub ⟨[(x, 1)], fun _ hp => (List.mem_singleton.mp hp) ▸ hx, by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_pow,
        mul_one]
      rfl⟩
  exact hE'eq ▸ IntermediateField.mem_adjoin_simple_self E β

private theorem weightedSum_poly_aeval_zero {K : Type u} [Field K]
    {E : IntermediateField K (AlgebraicClosure K)} {β : AlgebraicClosure K}
    (l : List (E × adjoinSub E β)) (gs : E × adjoinSub E β → Polynomial E)
    (hgs : ∀ p, (p.snd : AlgebraicClosure K) = Polynomial.aeval β (gs p))
    (hsum : letI := adjoinAlg E β
      (l.map fun p => algebraMap E (adjoinSub E β) p.fst * p.snd ^ 2).sum = -1) :
    Polynomial.aeval β (1 + (l.map fun p => Polynomial.C p.fst * gs p ^ 2).sum) = 0 := by
  let _ := adjoinAlg E β
  have hmap : Polynomial.aeval β ((l.map fun p => Polynomial.C p.fst * gs p ^ 2).sum) =
      (((l.map fun p => (algebraMap E (adjoinSub E β) p.fst * p.snd ^ 2 : adjoinSub E β)).sum :
        adjoinSub E β) : AlgebraicClosure K) := by
    rw [map_list_sum, AddSubmonoidClass.coe_list_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, map_mul, map_pow, Polynomial.aeval_C, ← hgs p]
    rfl
  rw [map_add, map_one, hmap, hsum]
  exact add_neg_cancel (1 : AlgebraicClosure K)

private def realClosureChainSet {K : Type u} [Field K] (P : Subsemiring K) :
    Set (IntermediateField K (AlgebraicClosure K) × Subsemiring (AlgebraicClosure K)) :=
  {p | (p.snd : Set (AlgebraicClosure K)) ⊆ (p.fst : Set (AlgebraicClosure K)) ∧
    (p.snd.comap (algebraMap p.fst (AlgebraicClosure K))).IsOrdering ∧
    ∀ x : K, x ∈ P ↔ algebraMap K (AlgebraicClosure K) x ∈ p.snd}

private theorem realClosure_zorn_chain_ub {K : Type u} [Field K] {P : Subsemiring K}
    {c : Set (IntermediateField K (AlgebraicClosure K) × Subsemiring (AlgebraicClosure K))}
    (hcS : c ⊆ realClosureChainSet P) (hch : IsChain (· ≤ ·) c) {y₀} (hy₀ : y₀ ∈ c) :
    ∃ ub ∈ realClosureChainSet P, ∀ z ∈ c, z ≤ ub := by
  have : Nonempty c := ⟨⟨y₀, hy₀⟩⟩
  have hdirE : Directed (· ≤ ·) (fun p : c => p.val.fst) := fun p₁ p₂ =>
    (hch.total p₁.property p₂.property).elim
      (fun h => ⟨p₂, h.1, le_rfl⟩) (fun h => ⟨p₁, le_rfl, h.1⟩)
  have hdirQ : Directed (· ≤ ·) (fun p : c => p.val.snd) := fun p₁ p₂ =>
    (hch.total p₁.property p₂.property).elim
      (fun h => ⟨p₂, h.2, le_rfl⟩) (fun h => ⟨p₁, le_rfl, h.2⟩)
  let E_ub : IntermediateField K (AlgebraicClosure K) := ⨆ p : c, p.val.fst
  let Q_ub : Subsemiring (AlgebraicClosure K) := ⨆ p : c, p.val.snd
  have hmemE : ∀ x, x ∈ E_ub ↔ ∃ p : c, x ∈ p.val.fst := fun x => by
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdirE, Set.mem_iUnion]
    rfl
  have hmemQ : ∀ x, x ∈ Q_ub ↔ ∃ p : c, x ∈ p.val.snd :=
    fun _ => Subsemiring.mem_iSup_of_directed hdirQ
  refine ⟨(E_ub, Q_ub), ⟨?_, ?_, ?_⟩, fun p hp =>
    ⟨le_iSup (fun q : c => q.val.fst) ⟨p, hp⟩, le_iSup (fun q : c => q.val.snd) ⟨p, hp⟩⟩⟩
  · exact fun x hx =>
      let ⟨p, hxp⟩ := (hmemQ x).mp hx
      (hmemE x).mpr ⟨p, (hcS p.property).1 hxp⟩
  · refine isOrdering_of_spanning_neg_one_notMem (Subsemiring.isSpanning_def.mpr ?_) fun h =>
      let ⟨p, hmem⟩ := (hmemQ _).mp h
      (hcS p.property).2.1.isPreordering.neg_one_notMem hmem
    rintro ⟨a, ha⟩
    obtain ⟨p, hap⟩ := (hmemE a).mp ha
    exact (Subsemiring.isSpanning_def.mp (hcS p.property).2.1.isSpanning ⟨a, hap⟩).imp
      (fun h => (hmemQ a).mpr ⟨p, h⟩) (fun h => (hmemQ (-a)).mpr ⟨p, h⟩)
  · exact fun x => ⟨fun hx => (hmemQ _).mpr ⟨⟨y₀, hy₀⟩, ((hcS hy₀).2.2 x).mp hx⟩,
      fun hx => let ⟨p, hxp⟩ := (hmemQ _).mp hx; ((hcS p.property).2.2 x).mpr hxp⟩

private theorem realClosure_sqrt_neg_one_ne_weightedSum {K : Type u} [Field K]
    {E : IntermediateField K (AlgebraicClosure K)} {Q_E : Subsemiring E} (hQord : Q_E.IsOrdering)
    {d : E} (hd : d ∈ Q_E) (hnsq : ¬ IsSquare d) {α : AlgebraicClosure K} (hα : α ^ 2 = d) :
    letI := adjoinAlg E α
    ∀ l : List (E × adjoinSub E α), (∀ p ∈ l, p.fst ∈ Q_E) →
      (l.map fun p => algebraMap E (adjoinSub E α) p.fst * p.snd ^ 2).sum ≠ -1 := by
  let _ := adjoinAlg E α
  intro l hl hsum
  let p : Polynomial E := Polynomial.X ^ 2 - Polynomial.C d
  have hpmonic : p.Monic := Polynomial.monic_X_pow_sub_C d (by decide)
  have hpdeg : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C d
  have hpirr : Irreducible p :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb => hnsq ⟨b, by rw [← sq, hb]⟩
  have hαp : Polynomial.aeval α p = 0 := by simp [p, hα]
  have hpne1 : p ≠ 1 := fun h1 => by simp [h1] at hpdeg
  choose gs hgs_deg hgs_eq using fun pair : E × adjoinSub E α =>
    adjoin_elem_aeval_lt_natDegree hpmonic hpirr hpne1 hαp ⟨pair.snd.val, pair.snd.property⟩
  let H : Polynomial E := 1 + (l.map fun pair => Polynomial.C pair.fst * gs pair ^ 2).sum
  obtain ⟨s, hs⟩ := minpoly.eq_of_irreducible_of_monic hpirr hαp hpmonic ▸
    minpoly.dvd E α (weightedSum_poly_aeval_zero l gs hgs_eq hsum)
  change H = p * s at hs
  have hH_le : H.natDegree ≤ 2 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
      Polynomial.coeff_list_sum_map]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hy
    have hlt := hgs_deg pair
    have hle1 : (gs pair).natDegree ≤ 1 := by omega
    have hdeg2 : (Polynomial.C pair.fst * gs pair ^ 2).natDegree ≤ 2 := by compute_degree!
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hs0 : s.natDegree = 0 := by
    by_cases hs_zero : s = 0
    · simp [hs_zero]
    · have hmul := congrArg Polynomial.natDegree hs
      rw [Polynomial.natDegree_mul hpmonic.ne_zero hs_zero, hpdeg] at hmul
      omega
  have hcomb : H.coeff 0 + d * H.coeff 2 = 0 := by
    rw [hs, Polynomial.eq_C_of_natDegree_eq_zero hs0]
    simp [p]
  have hH0 : H.coeff 0 = 1 + (l.map fun pair => pair.fst * (gs pair).coeff 0 ^ 2).sum := by
    simp [H, Polynomial.coeff_list_sum_map, sq, Polynomial.mul_coeff_zero]
  have hH2 : H.coeff 2 = (l.map fun pair => pair.fst * (gs pair).coeff 1 ^ 2).sum := by
    simp only [H, Polynomial.coeff_add, Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte,
      zero_add, Polynomial.coeff_list_sum_map]
    congr 1
    refine List.map_congr_left fun pair _ => ?_
    have hc2 : (gs pair).coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hpdeg ▸ hgs_deg pair)
    simp [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hc2]
  have hmem : ∀ k, (l.map fun pair => pair.fst * (gs pair).coeff k ^ 2).sum ∈ Q_E := fun k =>
    Q_E.list_sum_mem fun x hx => by
      obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hx
      exact Q_E.mul_mem (hl pair hpair) (hQord.isPreordering.pow_two_mem _)
  have hneg_eq : (-1 : E) = (l.map fun pair => pair.fst * (gs pair).coeff 0 ^ 2).sum +
      d * (l.map fun pair => pair.fst * (gs pair).coeff 1 ^ 2).sum := by
    rw [hH0, hH2] at hcomb
    linear_combination -hcomb
  exact hQord.isPreordering.neg_one_notMem
    (hneg_eq ▸ Q_E.add_mem (hmem 0) (Q_E.mul_mem hd (hmem 1)))

private theorem even_natDegree_pos_lc_add {E : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] {d : ℕ} {p q : Polynomial E}
    (hp : Even p.natDegree ∧ p.natDegree < 2 * d ∧ 0 < p.leadingCoeff)
    (hq : Even q.natDegree ∧ q.natDegree < 2 * d ∧ 0 < q.leadingCoeff) :
    Even (p + q).natDegree ∧ (p + q).natDegree < 2 * d ∧ 0 < (p + q).leadingCoeff := by
  rcases lt_trichotomy p.natDegree q.natDegree with hlt | heq | hgt
  · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
      Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt)]
    exact hq
  · have hcoeff : (p + q).coeff p.natDegree = p.leadingCoeff + q.leadingCoeff := by
      rw [Polynomial.coeff_add, Polynomial.coeff_natDegree, heq, Polynomial.coeff_natDegree]
    have hdeg : (p + q).natDegree = p.natDegree :=
      le_antisymm ((Polynomial.natDegree_add_le p q).trans (by omega))
        (Polynomial.le_natDegree_of_ne_zero (hcoeff ▸ (add_pos hp.2.2 hq.2.2).ne'))
    rw [Polynomial.leadingCoeff, hdeg, hcoeff]
    exact ⟨hp.1, hp.2.1, add_pos hp.2.2 hq.2.2⟩
  · rw [add_comm, Polynomial.natDegree_add_eq_right_of_natDegree_lt hgt,
      Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hgt)]
    exact hp

private theorem weightedSum_poly_pos_and_even_deg {E α : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] {d_bound : ℕ} (hd_pos : 0 < d_bound)
    (l : List α) (w : α → E) (gs : α → Polynomial E)
    (hw : ∀ a ∈ l, 0 ≤ w a) (hdeg_lt : ∀ a ∈ l, (gs a).natDegree < d_bound) :
    let H : Polynomial E := 1 + (l.map fun a => Polynomial.C (w a) * gs a ^ 2).sum
    (∀ x : E, 0 < H.eval x) ∧ ∃ D : ℕ, D < d_bound ∧ H.natDegree = 2 * D := by
  intro H
  have hH_pos : ∀ x : E, 0 < H.eval x := fun x => by
    have hsum_nn : 0 ≤ ((l.map fun a => Polynomial.C (w a) * gs a ^ 2).sum).eval x := by
      rw [← Polynomial.coe_evalRingHom, map_list_sum, List.map_map]
      exact List.sum_nonneg fun y hy => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        simpa [Polynomial.coe_evalRingHom] using mul_nonneg (hw a ha) (sq_nonneg _)
    simp only [H, Polynomial.eval_add, Polynomial.eval_one]
    linarith [zero_lt_one (α := E)]
  have hP : Even H.natDegree ∧ H.natDegree < 2 * d_bound ∧ 0 < H.leadingCoeff := by
    dsimp only [H]
    clear hH_pos
    induction l with
    | nil => simp [hd_pos]
    | cons a rest ih =>
      have hrest := ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
        (fun b hb => hdeg_lt b (List.mem_cons_of_mem a hb))
      rw [List.map_cons, List.sum_cons, ← add_assoc, add_comm 1, add_assoc]
      by_cases h0 : w a = 0 ∨ gs a = 0
      · have hzero : Polynomial.C (w a) * gs a ^ 2 = 0 := by rcases h0 with h | h <;> simp [h]
        rwa [hzero, zero_add]
      · push Not at h0
        have hwpos : 0 < w a := lt_of_le_of_ne (hw a List.mem_cons_self) h0.1.symm
        have htdeg : (Polynomial.C (w a) * gs a ^ 2).natDegree = 2 * (gs a).natDegree := by
          rw [Polynomial.natDegree_C_mul hwpos.ne', Polynomial.natDegree_pow]
        have htlc : 0 < (Polynomial.C (w a) * gs a ^ 2).leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow]
          exact mul_pos hwpos (sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h0.2))
        have hlt := hdeg_lt a List.mem_cons_self
        exact even_natDegree_pos_lc_add ⟨⟨(gs a).natDegree, by omega⟩, by omega, htlc⟩ hrest
  obtain ⟨D, hD⟩ := hP.1
  exact ⟨hH_pos, D, by omega, by omega⟩

private theorem realClosure_odd_poly_has_root {K : Type u} [Field K]
    {E : IntermediateField K (AlgebraicClosure K)} {Q_E : Subsemiring E} (hQord : Q_E.IsOrdering)
    (hmax_ext : ∀ (E' : IntermediateField K (AlgebraicClosure K)) (hle : E ≤ E')
      (Q'_E : Subsemiring E'), Q'_E.IsOrdering →
      (∀ x : E, x ∈ Q_E → (⟨x.val, hle x.property⟩ : E') ∈ Q'_E) → E' = E)
    (f : Polynomial E) (hf : Odd f.natDegree) : ∃ x : E, f.IsRoot x := by
  let Ω := AlgebraicClosure K
  let _ : DecidablePred (· ∈ Q_E.toAddSubmonoid) := Classical.decPred _
  let _ : LinearOrder E :=
    LinearOrder.ofAddSubmonoid hQord.isPreordering.isPointed hQord.isSpanning
  have _ : IsOrderedRing E := IsOrderedRing.ofSubsemiring hQord.isPreordering.isPointed
  have _ : IsStrictOrderedRing E := IsOrderedRing.toIsStrictOrderedRing E
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    have hf_odd : Odd f.natDegree := hn.symm ▸ hf
    obtain ⟨p, hpmonic, hpirr, ⟨g, rfl⟩, hpodd⟩ := exists_monic_irreducible_odd_dvd f hf_odd
    have hp_le_n : p.natDegree ≤ n :=
      hn ▸ Polynomial.natDegree_le_of_dvd ⟨g, rfl⟩ fun h0 => by
        rw [h0, Polynomial.natDegree_zero] at hf_odd
        exact Nat.not_odd_zero hf_odd
    by_cases hp1 : p.natDegree = 1
    · exact exists_isRoot_mul_of_monic_natDegree_one hpmonic hp1
    · exfalso
      obtain ⟨t, ht⟩ := hpodd
      have hp3 : 3 ≤ p.natDegree := by omega
      obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero (k := Ω) p
        (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega : 0 < p.natDegree)).ne'
      have hβ_notE : β ∉ E := fun hmem => by
        have hrootE : p.IsRoot ⟨β, hmem⟩ := (algebraMap E Ω).injective (by
          rw [map_zero, ← hβ]
          exact (Polynomial.eval₂_at_apply (algebraMap E Ω) ⟨β, hmem⟩).symm)
        have hpeq := Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C ⟨β, hmem⟩)
          hpmonic ((Polynomial.irreducible_X_sub_C ⟨β, hmem⟩).associated_of_dvd hpirr
            (Polynomial.dvd_iff_isRoot.mpr hrootE))
        have hdeg1 : p.natDegree = 1 := by rw [← hpeq, Polynomial.natDegree_X_sub_C]
        omega
      have hp_ne1 : p ≠ 1 := fun h1 => by simp [h1] at hp3
      refine hβ_notE (mem_of_max_ext_of_weightedSum_ne_neg_one hmax_ext β fun l hl hsum => ?_)
      choose gs hgs_deg hgs_eq using fun pair : E × adjoinSub E β =>
        adjoin_elem_aeval_lt_natDegree hpmonic hpirr hp_ne1 hβ ⟨pair.snd.val, pair.snd.property⟩
      obtain ⟨s, hs⟩ := minpoly.eq_of_irreducible_of_monic hpirr hβ hpmonic ▸
        minpoly.dvd E β (weightedSum_poly_aeval_zero l gs hgs_eq hsum)
      have hw : ∀ pair ∈ l, (0 : E) ≤ pair.fst := fun pair hp => by
        change pair.fst - 0 ∈ Q_E.toAddSubmonoid
        rw [sub_zero]
        exact hl pair hp
      obtain ⟨hH_pos, D, hD_lt, hH_deg⟩ :=
        weightedSum_poly_pos_and_even_deg (by omega : 0 < p.natDegree) l Prod.fst gs hw
          (fun pair _ => hgs_deg pair)
      have hs0 : s ≠ 0 := fun h0 =>
        (hH_pos 0).ne' (by rw [hs, h0, mul_zero, Polynomial.eval_zero])
      have hdeg_s : s.natDegree + p.natDegree = 2 * D := by
        have h := congrArg Polynomial.natDegree hs
        rw [hH_deg, Polynomial.natDegree_mul hpmonic.ne_zero hs0] at h
        omega
      obtain ⟨x₀, hx₀⟩ := ih s.natDegree (by omega) s ⟨D - t - 1, by omega⟩ rfl
      exact (hH_pos x₀).ne' (by rw [hs, Polynomial.eval_mul, hx₀, mul_zero])

private theorem realClosure_finrank_eq_two {K : Type u} [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) [IsRealClosed E] :
    Module.finrank E (AlgebraicClosure K) = 2 := by
  let Ω := AlgebraicClosure K
  let _ : Fact (¬ IsSquare (-1 : E)) := ⟨fun h => IsSemireal.not_isSumSq_neg_one E h.isSumSq⟩
  have _ : IsAlgClosed (QuadraticAlgebra E (-1) 0) := isAlgClosed_quadraticAlgebra_neg_one E
  obtain ⟨ι, hι2⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (by decide : 0 < 2)
  let φ : QuadraticAlgebra E (-1) 0 →ₐ[E] Ω := QuadraticAlgebra.lift ⟨ι, by simp [← sq, hι2]⟩
  let M : IntermediateField E Ω := φ.fieldRange
  let eM : QuadraticAlgebra E (-1) 0 ≃ₐ[E] M := AlgEquiv.ofBijective
    (φ.codRestrict M.toSubalgebra fun w => ⟨w, rfl⟩)
    ⟨fun _ _ h => φ.injective (congrArg Subtype.val h), fun ⟨_, w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
  have _ : IsAlgClosed M :=
    IsAlgClosed.of_ringEquiv (k := QuadraticAlgebra E (-1) 0) M eM.toRingEquiv
  have _ : Algebra.IsIntegral E Ω := Algebra.IsIntegral.tower_top K
  have _ : Algebra.IsIntegral M Ω := Algebra.IsIntegral.tower_top E
  have hsurj : Function.Surjective φ := fun z =>
    let ⟨⟨_, w, rfl⟩, hw⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := M)).2 z
    ⟨w, hw⟩
  rw [← (AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩).toLinearEquiv.finrank_eq]
  exact QuadraticAlgebra.finrank_eq_two (-1) 0

/-- **Artin–Schreier Real Closure Existence Theorem (1926):** for every field `K` and ordering
`P : Subsemiring K`, there exists an algebraic intermediate field `E` between `K` and
`AlgebraicClosure K` that is real-closed (`IsRealClosed E`), extends `P`
(`x ∈ P ↔ IsSquare (algebraMap K E x)`), and has exact codimension
`Module.finrank E (AlgebraicClosure K) = 2`. -/
theorem artin_schreier_exists_realClosure {K : Type u} [Field K] {P : Subsemiring K}
    (hP : P.IsOrdering) :
    ∃ E : IntermediateField K (AlgebraicClosure K),
      IsRealClosed E ∧
        Algebra.IsAlgebraic K E ∧
        (∀ x : K, x ∈ P ↔ IsSquare (algebraMap K E x)) ∧
        Module.finrank E (AlgebraicClosure K) = 2 := by
  let Ω := AlgebraicClosure K
  let ιKΩ : K →+* Ω := algebraMap K Ω
  have hbase : ((⊥ : IntermediateField K Ω), P.map ιKΩ) ∈ realClosureChainSet P := by
    refine ⟨fun _ ⟨x, _, hx⟩ => hx ▸ IntermediateField.algebraMap_mem ⊥ x, ?_,
      fun x => ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => ιKΩ.injective hxy ▸ hy⟩⟩
    refine isOrdering_of_spanning_neg_one_notMem (Subsemiring.isSpanning_def.mpr ?_)
      fun ⟨x, hx, hx1⟩ => hP.isPreordering.neg_one_notMem
        ((ιKΩ.injective (hx1.trans (by simp : (-1 : Ω) = ιKΩ (-1)))) ▸ hx)
    rintro ⟨_, x, rfl⟩
    exact (Subsemiring.isSpanning_def.mp hP.isSpanning x).imp
      (fun hx => ⟨x, hx, rfl⟩) (fun hnx => ⟨-x, hnx, map_neg ιKΩ x⟩)
  obtain ⟨⟨E, Q⟩, _, hmax⟩ := zorn_le_nonempty₀ (realClosureChainSet P)
    (fun _ hcS hch _ hy₀ => realClosure_zorn_chain_ub hcS hch hy₀) (⊥, P.map ιKΩ) hbase
  obtain ⟨hQsub, hQord, hQP⟩ := hmax.prop
  let Q_E : Subsemiring E := Q.comap (algebraMap E Ω)
  have _ : IsSemireal E := (artin_schreier_exists_isOrdering_iff E).mp ⟨Q_E, hQord⟩
  have hmax_ext : ∀ (E' : IntermediateField K Ω) (hle : E ≤ E') (Q'_E : Subsemiring E'),
      Q'_E.IsOrdering → (∀ x : E, x ∈ Q_E → (⟨x.val, hle x.property⟩ : E') ∈ Q'_E) → E' = E := by
    intro E' hle Q'_E hQ'ord hQ'ext
    have hQ'S : (E', Q'_E.map (algebraMap E' Ω)) ∈ realClosureChainSet P := by
      refine ⟨fun _ ⟨z, _, hz⟩ => hz ▸ z.property, ?_,
        fun x => ⟨fun hx => ?_, fun ⟨z, hz, hzx⟩ => ?_⟩⟩
      · exact (show (Q'_E.map (algebraMap E' Ω)).comap (algebraMap E' Ω) = Q'_E from
          Subsemiring.ext fun z =>
            ⟨fun ⟨_, hw, hEq⟩ => Subtype.ext hEq ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩).symm ▸ hQ'ord
      · have hxQ := (hQP x).mp hx
        exact ⟨⟨ιKΩ x, hle (hQsub hxQ)⟩, hQ'ext ⟨ιKΩ x, hQsub hxQ⟩ hxQ, rfl⟩
      · change (z : Ω) = ιKΩ x at hzx
        by_contra hx
        have hnxQ := (hQP (-x)).mp ((Subsemiring.isSpanning_def.mp hP.isSpanning x).resolve_left hx)
        have hnz : -z ∈ Q'_E := (Subtype.ext (show ιKΩ (-x) = -(z : Ω) by rw [map_neg, hzx]) :
          (⟨ιKΩ (-x), hle (hQsub hnxQ)⟩ : E') = -z) ▸ hQ'ext ⟨ιKΩ (-x), hQsub hnxQ⟩ hnxQ
        have hz0 := Subsemiring.isPointed_def.mp hQ'ord.isPreordering.isPointed hz hnz
        exact hx (ιKΩ.injective
          (hzx.symm.trans ((congrArg Subtype.val hz0).trans (map_zero ιKΩ).symm)) ▸ P.zero_mem)
    exact (congrArg Prod.fst (hmax.eq_of_le hQ'S ⟨hle, fun a ha =>
      ⟨⟨a, hle (hQsub ha)⟩, hQ'ext ⟨a, hQsub ha⟩ ha, rfl⟩⟩)).symm
  have hsq_QE : ∀ d : E, d ∈ Q_E → IsSquare d := fun d hd => by
    by_contra hnsq
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (d : Ω) (by decide : 0 < 2)
    have hα_mem := mem_of_max_ext_of_weightedSum_ne_neg_one hmax_ext α
      (realClosure_sqrt_neg_one_ne_weightedSum hQord hd hnsq hα)
    exact hnsq ⟨⟨α, hα_mem⟩, Subtype.ext (hα.symm.trans (sq α))⟩
  have hRC_E : IsRealClosed E :=
    { isSquare_or_isSquare_neg := fun a =>
        (Subsemiring.isSpanning_def.mp hQord.isSpanning a).elim
          (fun ha => Or.inl (hsq_QE a ha)) (fun hna => Or.inr (hsq_QE (-a) hna))
      exists_isRoot_of_odd_natDegree := fun {f} hf =>
        realClosure_odd_poly_has_root hQord hmax_ext f hf }
  exact ⟨E, hRC_E,
    Algebra.IsAlgebraic.of_injective (IntermediateField.val E) (IntermediateField.val E).injective,
    fun x => ⟨fun hx => hsq_QE _ ((hQP x).mp hx),
      fun hsq => (hQP x).mpr (hQord.isPreordering.mem_of_isSquare hsq)⟩,
    realClosure_finrank_eq_two E⟩

end Cslib.FieldTheory.NullstellensatzAndArtinSchreier
