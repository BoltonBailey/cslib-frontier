/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.LocalTest.Repetition
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.Basic
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.EdgeTester
public import CslibFrontier.Init
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Algebra.BigOperators.EraseTwo
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.NatLog
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Violated-Pair Matchings, Sharp GGLRS Edge Bound, and Hypergrid Monotonicity Testing

1. **Exact violated-pair bipartite matching (`exists_violatedMatching_card_eq_distMonotonePoset`):**
   Hall/Kőnig equality between `distMonotonePoset f` and the maximum vertex-disjoint violated-pair
   matching on any finite poset ([Fischer et al., Section 2, Lemma
   4][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002]; cf. [Chakrabarty and Seshadhri,
   Section 2, Theorem 2.1][ChakrabartySeshadhri2013]).
2. **Sharp factor-`1` GGLRS theorem (`BitString.distMonotone_le_sum_violatedEdges`):** halves
   `distMonotone_le_two_mul_sum` and `EdgeTester` trial count to `⌈n / ε⌉₊`
   ([GoldreichGoldwasserLehmanRonSamorodnitsky2000]).
3. **Hypergrid `[m] ^ n` binary-search tester (`hypergridMonoTest`):** 1D binary-search distance
   bound ([Ergün et al., Section 2.1.2, Theorem 9][ErgunKannanKumarRubinfeldViswanathan2000]),
   line-sorting dimension reduction ([Dodis et al., Section 3.1–3.2, Lemmas 5 and
   6][DodisGoldreichLehmanRaskhodnikovaRonSamorodnitsky1999]), and `O((n / ε) log m)` non-adaptive
   `PCP.LocalTest` ([Dodis et al., Section 1, Theorem
   2(1)][DodisGoldreichLehmanRaskhodnikovaRonSamorodnitsky1999]) with computable `Decidable`
   acceptance.

## References

* [D. Chakrabarty and C. Seshadhri, *Optimal Bounds for Monotonicity and Lipschitz Testing over
  Hypercubes and Hypergrids*][ChakrabartySeshadhri2013]
* [Y. Dodis, O. Goldreich, E. Lehman, S. Raskhodnikova, D. Ron, and A. Samorodnitsky, *Improved
  Testing Algorithms for Monotonicity*][DodisGoldreichLehmanRaskhodnikovaRonSamorodnitsky1999]
* [F. Ergün, S. Kannan, S. R. Kumar, R. Rubinfeld, and M. Viswanathan,
  *Spot-Checkers*][ErgunKannanKumarRubinfeldViswanathan2000]
* [E. Fischer, E. Lehman, I. Newman, S. Raskhodnikova, R. Rubinfeld, and A. Samorodnitsky,
  *Monotonicity Testing over General Poset
  Domains*][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002]
* [O. Goldreich, S. Goldwasser, E. Lehman, D. Ron, A. Samorodnitsky, *Testing
  monotonicity*][GoldreichGoldwasserLehmanRonSamorodnitsky2000]
-/

assert_not_exists Complex

public section

namespace Cslib

open Finset Function
open Cslib.ForMathlib.Fintype (sum_eq_add_add_sum_erase_erase)
open scoped BigOperators

namespace PosetMonotonicity

section GeneralPoset

variable {P : Type*} [PartialOrder P]

/-- Vertex-disjoint matching of violated comparable pairs `x < y` (`f x = true`, `f y = false`). -/
@[expose] def IsViolatedMatching (f : P → Bool) (M : Finset (P × P)) : Prop :=
  (∀ p ∈ M, p.1 < p.2 ∧ f p.1 = true ∧ f p.2 = false) ∧
    (M : Set (P × P)).InjOn Prod.fst ∧ (M : Set (P × P)).InjOn Prod.snd

open scoped Classical in
/-- Exact integer Hamming distance from `f : P → α` to monotone functions on `P`. -/
@[expose] noncomputable def distMonotonePoset [Fintype P] {α : Type*} [Preorder α]
    (f : P → α) : ℕ :=
  sInf ((fun g : P → α => hammingDist f g) '' {g | Monotone g})

private theorem hammingDist_congr_dec {ι α : Type*} [Fintype ι]
    (d₁ d₂ : DecidableEq α) (f g : ι → α) :
    @hammingDist ι (fun _ => α) _ (fun _ => d₁) f g =
      @hammingDist ι (fun _ => α) _ (fun _ => d₂) f g := by
  unfold hammingDist
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

private theorem distMonotonePoset_le [Fintype P] {α : Type*} [Preorder α]
    [DecidableEq α] {f g : P → α} (hg : Monotone g) :
    distMonotonePoset f ≤ hammingDist f g := by
  have hle : distMonotonePoset f ≤
      @hammingDist P (fun _ => α) _ (fun _ => Classical.decEq α) f g :=
    Nat.sInf_le ⟨g, hg, rfl⟩
  exact hle.trans_eq (hammingDist_congr_dec _ _ f g)

private theorem exists_monotone_hammingDist_eq_distMonotonePoset [Fintype P] {α : Type*}
    [Preorder α] [Nonempty α] [DecidableEq α] (f : P → α) :
    ∃ g : P → α, Monotone g ∧ hammingDist f g = distMonotonePoset f := by
  obtain ⟨g, hg, hfg⟩ :=
    Nat.sInf_mem (s := (fun g : P → α =>
      @hammingDist P (fun _ => α) _ (fun _ => Classical.decEq α) f g) '' {g | Monotone g})
      ⟨_, fun _ => Classical.arbitrary α, monotone_const, rfl⟩
  exact ⟨g, hg, (hammingDist_congr_dec _ _ f g).trans hfg⟩

/-- `C` covers all violated pairs of `f : P → Bool` iff `f` extends outside `C` to monotone `g`
([Fischer et al., Section 2, Lemma 1 and Corollary
2][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002]). -/
theorem isVertexCover_violated_iff_exists_monotone (f : P → Bool) (C : Finset P) :
    (∀ x y : P, x ≤ y → f x = true → f y = false → x ∈ C ∨ y ∈ C) ↔
      ∃ g : P → Bool, Monotone g ∧ ∀ z : P, z ∉ C → g z = f z := by
  classical
  constructor
  · intro hC
    refine ⟨fun z => decide (∃ x : P, x ∉ C ∧ x ≤ z ∧ f x = true), ?_, ?_⟩
    · intro z₁ z₂ hz
      simp only [Bool.le_iff_imp, decide_eq_true_eq]
      rintro ⟨x, hxC, hxz, hfx⟩
      exact ⟨x, hxC, hxz.trans hz, hfx⟩
    · intro z hzC
      cases hfz : f z
      · simp only [decide_eq_false_iff_not, not_exists, not_and]
        intro x hxC hxz hfx
        rcases hC x z hxz hfx hfz with h | h
        · exact hxC h
        · exact hzC h
      · simp only [decide_eq_true_eq]
        exact ⟨z, hzC, le_rfl, hfz⟩
  · rintro ⟨g, hg, hgf⟩ x y hxy hfx hfy
    by_contra h
    push Not at h
    have hgx : g x = true := (hgf x h.1).trans hfx
    have hgy : g y = false := (hgf y h.2).trans hfy
    have hle : g x ≤ g y := hg hxy
    rw [hgx, hgy] at hle
    exact absurd hle (by decide)

/-- Every violated-pair matching has `2 * #M` distinct endpoints and `#M ≤ distMonotonePoset f`. -/
theorem IsViolatedMatching.card_le_distMonotonePoset [Fintype P] [DecidableEq P]
    {f : P → Bool} {M : Finset (P × P)} (hM : IsViolatedMatching f M) :
    #(M.image Prod.fst ∪ M.image Prod.snd) = 2 * #M ∧ #M ≤ distMonotonePoset f := by
  obtain ⟨hpair, hinj1, hinj2⟩ := hM
  have hdisj : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.1 hz1
    obtain ⟨q, hqM, hqp⟩ := Finset.mem_image.1 hz2
    obtain ⟨_, h1, _⟩ := hpair p hpM
    obtain ⟨_, _, h2⟩ := hpair q hqM
    rw [hqp] at h2
    simp [h1] at h2
  refine ⟨?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn hinj2, two_mul]
  · obtain ⟨g, hg, hfg⟩ := exists_monotone_hammingDist_eq_distMonotonePoset f
    rw [← hfg, hammingDist]
    let φ : P × P → P := fun p => if f p.1 ≠ g p.1 then p.1 else p.2
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro p hp
      have hpM : p ∈ M := mem_coe.1 hp
      obtain ⟨hlt, h1, h2⟩ := hpair p hpM
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, φ]
      split_ifs with hne
      · exact hne
      · push Not at hne
        have hle : g p.1 ≤ g p.2 := hg hlt.le
        rw [← hne, h1] at hle
        have hg2 : g p.2 = true := by
          cases h : g p.2
          · rw [h] at hle
            exact absurd hle (by decide)
          · rfl
        simp [h2, hg2]
    · intro p hp q hq hpq
      obtain ⟨_, hp1, hp2⟩ := hpair p (mem_coe.1 hp)
      obtain ⟨_, hq1, hq2⟩ := hpair q (mem_coe.1 hq)
      dsimp only [φ] at hpq
      split_ifs at hpq with h1 h2 h2
      · exact hinj1 hp hq hpq
      · have := congrArg f hpq
        simp [hp1, hq2] at this
      · have := congrArg f hpq
        simp [hp2, hq1] at this
      · exact hinj2 hp hq hpq

private theorem distMonotonePoset_le_card_true [Fintype P] (f : P → Bool) :
    distMonotonePoset f ≤ #(univ.filter (fun x : P => f x = true)) := by
  have h0 : distMonotonePoset f ≤ hammingDist f (fun _ => false) :=
    distMonotonePoset_le monotone_const
  refine h0.trans_eq ?_
  rw [hammingDist]
  refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
  cases f x <;> simp

open scoped Classical in
/-- Hall's condition for the deficiency-augmented violated-pair bipartite graph on `L = f⁻¹(true)`.
-/
private theorem hall_condition_violated [Fintype P] [DecidableEq P] (f : P → Bool) :
    let L : Finset P := univ.filter (fun x => f x = true)
    let R : Finset P := univ.filter (fun y => f y = false)
    let k : ℕ := #L - distMonotonePoset f
    let t : {x : P // x ∈ L} → Finset (P ⊕ Fin k) := fun x =>
      (R.filter (fun y => x.val ≤ y)).image Sum.inl ∪ (univ : Finset (Fin k)).image Sum.inr
    ∀ s : Finset {x : P // x ∈ L}, #s ≤ #(s.biUnion t) := by
  classical
  intro L R k t s
  have hDL : distMonotonePoset f ≤ #L := distMonotonePoset_le_card_true f
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  · let S : Finset P := s.image Subtype.val
    have hS_sub : S ⊆ L := fun x hx => by
      obtain ⟨⟨x, hxL⟩, _, rfl⟩ := Finset.mem_image.1 hx
      exact hxL
    have hS_card : #S = #s := Finset.card_image_of_injective s Subtype.val_injective
    let N : Finset P := S.biUnion (fun x => R.filter (fun y => x ≤ y))
    have hbi : s.biUnion t = N.image Sum.inl ∪ (univ : Finset (Fin k)).image Sum.inr := by
      ext z
      simp only [mem_biUnion, mem_union, mem_image, mem_univ, true_and, t, N, S]
      constructor
      · rintro ⟨x, hxs, ⟨y, hy, rfl⟩ | ⟨j, rfl⟩⟩
        · exact Or.inl ⟨y, ⟨x.val, ⟨x, hxs, rfl⟩, hy⟩, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rintro (⟨y, ⟨a, ⟨x, hxs, rfl⟩, hy⟩, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨x, hxs, Or.inl ⟨y, hy, rfl⟩⟩
        · obtain ⟨x, hxs⟩ := hsne
          exact ⟨x, hxs, Or.inr ⟨j, rfl⟩⟩
    have hdisj : Disjoint (N.image Sum.inl) ((univ : Finset (Fin k)).image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hz1
      obtain ⟨_, _, h⟩ := Finset.mem_image.1 hz2
      cases h
    have hbi_card : #(s.biUnion t) = #N + k := by
      rw [hbi, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective N Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
    let C : Finset P := (L \ S) ∪ N
    have hcover : ∀ x y : P, x ≤ y → f x = true → f y = false → x ∈ C ∨ y ∈ C := by
      intro x y hxy hfx hfy
      by_cases hxS : x ∈ S
      · right
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hxS, ?_⟩)
        simp [R, hfy, hxy]
      · left
        refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨?_, hxS⟩)
        simp [L, hfx]
    obtain ⟨g, hg, hgf⟩ := (isVertexCover_violated_iff_exists_monotone f C).1 hcover
    have hDC : distMonotonePoset f ≤ #C := by
      refine (distMonotonePoset_le hg).trans ?_
      rw [hammingDist]
      refine Finset.card_le_card fun z hz => ?_
      rw [mem_filter] at hz
      by_contra hzC
      exact hz.2 (hgf z hzC).symm
    have hC_card : #C ≤ (#L - #S) + #N :=
      (Finset.card_union_le _ _).trans_eq (by rw [Finset.card_sdiff_of_subset hS_sub])
    have hSL : #S ≤ #L := Finset.card_le_card hS_sub
    omega

open scoped Classical in
/-- Extracts a violated-pair matching from an injective transversal into the deficiency-augmented
violated-pair graph. -/
private theorem isViolatedMatching_of_hall_inj [Fintype P] [DecidableEq P] (f : P → Bool)
    {k : ℕ} (φ : {x : P // x ∈ univ.filter (fun x => f x = true)} → P ⊕ Fin k)
    (hφ_inj : Function.Injective φ)
    (hφ_mem : ∀ x, φ x ∈ ((univ.filter (fun y => f y = false)).filter (fun y => x.val ≤ y)).image
      Sum.inl ∪ (univ : Finset (Fin k)).image Sum.inr) :
    ∃ M : Finset (P × P), IsViolatedMatching f M ∧
      #M = #(univ.filter fun x : {x : P // x ∈ univ.filter (fun x => f x = true)} =>
        (φ x).isLeft) := by
  classical
  let L := univ.filter (fun x : P => f x = true)
  let L_left : Finset {x : P // x ∈ L} := univ.filter fun x => (φ x).isLeft
  let toPair : {x : P // x ∈ L} → P × P := fun x =>
    match φ x with
    | Sum.inl y => (x.val, y)
    | Sum.inr _ => (x.val, x.val)
  let M : Finset (P × P) := L_left.image toPair
  have hM_inj : (L_left : Set {x : P // x ∈ L}).InjOn toPair := by
    intro x _ y _ hxy
    have hx1 : x.val = y.val := by
      dsimp only [toPair] at hxy
      cases hx : φ x <;> cases hy : φ y <;> simp_all
    exact Subtype.ext hx1
  refine ⟨M, ⟨?_, ?_, ?_⟩, Finset.card_image_of_injOn hM_inj⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    have hxL_left : (φ x).isLeft := (mem_filter.1 hx).2
    have hmem := hφ_mem x
    cases hφx : φ x with
    | inr _ => simp [hφx] at hxL_left
    | inl y =>
      simp only [toPair, hφx]
      simp only [hφx, mem_union, mem_image, mem_filter, mem_univ, true_and] at hmem
      rcases hmem with ⟨y', ⟨hy'R, hxy'⟩, hy'eq⟩ | ⟨_, h⟩
      · cases hy'eq
        have hfx : f x.val = true := (mem_filter.1 x.property).2
        have hne : x.val ≠ y := fun heq => by
          rw [heq] at hfx
          simp [hfx] at hy'R
        exact ⟨lt_of_le_of_ne hxy' hne, hfx, hy'R⟩
      · cases h
  · intro p hp q hq hpq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hp)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hq)
    have hxy1 : x.val = y.val := by
      dsimp only [toPair] at hpq
      cases hx' : φ x <;> cases hy' : φ y <;> simp_all
    have : x = y := Subtype.ext hxy1
    subst this
    rfl
  · intro p hp q hq hpq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hp)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (mem_coe.1 hq)
    have hxL := (mem_filter.1 hx).2
    have hyL := (mem_filter.1 hy).2
    cases hx' : φ x with
    | inr _ => simp [hx'] at hxL
    | inl a =>
      cases hy' : φ y with
      | inr _ => simp [hy'] at hyL
      | inl b =>
        simp only [toPair, hx', hy'] at hpq
        have : x = y := hφ_inj (by rw [hx', hy', hpq])
        subst this
        rfl

/-- **Exact violated-pair matching theorem** on any finite poset
([Fischer et al., Section 2, Lemma 4][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002];
cf. [Chakrabarty and Seshadhri, Section 2, Theorem 2.1][ChakrabartySeshadhri2013]):
`distMonotonePoset f` equals the maximum cardinality of a vertex-disjoint violated-pair matching.
-/
theorem exists_violatedMatching_card_eq_distMonotonePoset [Fintype P] (f : P → Bool) :
    ∃ M : Finset (P × P), IsViolatedMatching f M ∧ #M = distMonotonePoset f := by
  classical
  set D := distMonotonePoset f
  set L : Finset P := univ.filter (fun x => f x = true)
  set R : Finset P := univ.filter (fun y => f y = false)
  set k := #L - D
  let t : {x : P // x ∈ L} → Finset (P ⊕ Fin k) := fun x =>
    (R.filter (fun y => x.val ≤ y)).image Sum.inl ∪ (univ : Finset (Fin k)).image Sum.inr
  have hDL : D ≤ #L := distMonotonePoset_le_card_true f
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 (hall_condition_violated f)
  let L_left : Finset {x : P // x ∈ L} := univ.filter (fun x => (φ x).isLeft)
  let L_right : Finset {x : P // x ∈ L} := univ.filter (fun x => (φ x).isRight)
  have hpart : #L_left + #L_right = #L := by
    have hdisj : Disjoint L_left L_right := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [L_left, L_right, mem_filter, mem_univ, true_and] at hx1 hx2
      cases h : φ x <;> simp [h] at hx1 hx2
    have hunion : L_left ∪ L_right = univ := by
      ext x
      simp only [L_left, L_right, mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases φ x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_coe]
  have hright_le : #L_right ≤ k := by
    have h1 : #L_right ≤ #((univ : Finset (Fin k)).image (Sum.inr : Fin k → P ⊕ Fin k)) := by
      refine Finset.card_le_card_of_injOn φ ?_ hφ_inj.injOn
      intro x hx
      have hxR : (φ x).isRight := (mem_filter.1 (mem_coe.1 hx)).2
      cases h : φ x with
      | inl _ => simp [h] at hxR
      | inr j => exact mem_coe.2 (Finset.mem_image.2 ⟨j, mem_univ j, rfl⟩)
    rw [Finset.card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin] at h1
    exact h1
  obtain ⟨M, hM_valid, hM_card⟩ := isViolatedMatching_of_hall_inj f φ hφ_inj hφ_mem
  change #M = #L_left at hM_card
  refine ⟨M, hM_valid, le_antisymm hM_valid.card_le_distMonotonePoset.2 ?_⟩
  omega

/-- Agreement with canonical `Cslib.BitString.distMonotone` on `ι → Bool`. -/
theorem distMonotonePoset_eq_distMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : distMonotonePoset f = BitString.distMonotone f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg, hfg⟩ := BitString.exists_monotone_hammingDist_eq_distMonotone f
    exact (distMonotonePoset_le hg).trans_eq hfg
  · obtain ⟨g, hg, hfg⟩ := exists_monotone_hammingDist_eq_distMonotonePoset f
    exact (BitString.distMonotone_le hg).trans_eq hfg

end GeneralPoset

end PosetMonotonicity

namespace BitString

section SharpEdgeBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact violated-pair matching on `{0, 1} ^ ι`**
([Fischer et al., Section 2, Lemma 4][FischerLehmanNewmanRaskhodnikovaRubinfeldSamorodnitsky2002];
cf. [Chakrabarty and Seshadhri, Section 2, Theorem 2.1][ChakrabartySeshadhri2013]). -/
theorem exists_violatedMatching_card_eq_distMonotone (f : (ι → Bool) → Bool) :
    ∃ M : Finset ((ι → Bool) × (ι → Bool)),
      PosetMonotonicity.IsViolatedMatching f M ∧ #M = distMonotone f := by
  obtain ⟨M, hM, hcard⟩ := PosetMonotonicity.exists_violatedMatching_card_eq_distMonotonePoset f
  exact ⟨M, hM, hcard.trans (PosetMonotonicity.distMonotonePoset_eq_distMonotone f)⟩

/-- Pointwise 16-case Bool inequality for averaging fiber-repaired monotone extensions. -/
private theorem fiber_repair_bool_le (a b c d : Bool) :
    ((if a ≠ (c && d) then 1 else 0) + (if b ≠ d then 1 else 0) +
      ((if a ≠ c then 1 else 0) + (if b ≠ (c || d) then 1 else 0)) : ℕ) ≤
    2 * ((if a ≠ c then 1 else 0) + (if b ≠ d then 1 else 0) +
      (if a = true ∧ b = false then 1 else 0)) := by
  revert a b c d
  decide

/-- Monotonicity check on Boolean fibers for the lower/upper fiber-repair gluing. -/
private theorem bool_fiber_repair_mono (bx by_ a b c d : Bool)
    (hxy : bx ≤ by_) (hac : a ≤ c) (hbd : b ≤ d) :
    (if bx then b else a && b) ≤ (if by_ then d else c && d) ∧
    (if bx then a || b else a) ≤ (if by_ then c || d else c) := by
  revert bx by_ a b c d hxy hac hbd
  decide

/-- Decomposition of the total violated-edge count across a coordinate split `i₀ : ι`. -/
private theorem sum_violatedEdges_funSplitAt (i₀ : ι) (f : (ι → Bool) → Bool) :
    let e := Equiv.funSplitAt i₀ Bool
    let f₀ : ({j : ι // j ≠ i₀} → Bool) → Bool := fun x' => f (e.symm (false, x'))
    let f₁ : ({j : ι // j ≠ i₀} → Bool) → Bool := fun x' => f (e.symm (true, x'))
    #(violatedEdges f i₀) =
      (∑ x' : {j : ι // j ≠ i₀} → Bool, if f₀ x' = true ∧ f₁ x' = false then 1 else 0) ∧
    ∑ i : ι, #(violatedEdges f i) =
      #(violatedEdges f i₀) +
        ((∑ j : {j : ι // j ≠ i₀}, #(violatedEdges f₀ j)) +
          ∑ j : {j : ι // j ≠ i₀}, #(violatedEdges f₁ j)) := by
  intro e f₀ f₁
  have hext_self : ∀ x' b, e.symm (b, x') i₀ = b := fun _ _ => by simp [e]
  have hext_ne : ∀ x' b (j : {j : ι // j ≠ i₀}), e.symm (b, x') j.val = x' j := fun _ _ j => by
    simp [e, j.property]
  have hext_update_ne : ∀ x' b (j : {j : ι // j ≠ i₀}) c,
      update (e.symm (b, x')) j.val c = e.symm (b, update x' j c) := fun x' b j c =>
    funext fun k => by
      by_cases hkj : k = j.val
      · subst hkj
        simp [e, j.property]
      · simp only [update_of_ne hkj, e, Equiv.funSplitAt_symm_apply]
        split_ifs with hki
        · rfl
        · have hne : (⟨k, hki⟩ : {j : ι // j ≠ i₀}) ≠ j := fun h => hkj (congrArg Subtype.val h)
          exact (update_of_ne hne c x').symm
  have hext_update_self : ∀ x' b c,
      update (e.symm (b, x')) i₀ c = e.symm (c, x') := fun x' b c =>
    funext fun k => by
      by_cases hk : k = i₀
      · subst hk
        simp [e]
      · simp [e, hk]
  have hsum_split : ∀ φ : (ι → Bool) → ℕ,
      ∑ x : ι → Bool, φ x =
        ∑ x' : {j : ι // j ≠ i₀} → Bool, (φ (e.symm (false, x')) + φ (e.symm (true, x'))) := by
    intro φ
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp [add_comm]
  refine ⟨?_, ?_⟩
  · rw [violatedEdges, Finset.card_filter, hsum_split]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp [f₀, f₁, hext_self, hext_update_self]
  · have hviol_ne : ∀ j : {j : ι // j ≠ i₀},
        #(violatedEdges f j.val) = #(violatedEdges f₀ j) + #(violatedEdges f₁ j) := by
      intro j
      simp only [violatedEdges, Finset.card_filter]
      rw [hsum_split, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        exact Finset.sum_congr rfl fun x' _ => by
          simp [f₀, f₁, hext_ne, hext_update_ne]
    rw [← Finset.add_sum_erase _ _ (mem_univ i₀)]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_bij (fun (j : {j : ι // j ≠ i₀}) _ => j.val)
      (fun j _ => Finset.mem_erase.2 ⟨j.property, mem_univ j.val⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_erase.1 hj).1⟩, mem_univ _, rfl⟩)
      (fun j _ => (hviol_ne j).symm)).symm

/-- Fiber-repair averaging bound along coordinate `i₀`: any monotone approximations `h₀`, `h₁` to
the `0`- and `1`-fibers yield `distMonotone f ≤ hammingDist f₀ h₀ + hammingDist f₁ h₁ + |A_{i₀}|`.
-/
private theorem distMonotone_le_fiber_repair (i₀ : ι) (f : (ι → Bool) → Bool)
    {h₀ h₁ : ({j : ι // j ≠ i₀} → Bool) → Bool} (hh₀_mono : Monotone h₀) (hh₁_mono : Monotone h₁) :
    let e := Equiv.funSplitAt i₀ Bool
    distMonotone f ≤
      hammingDist (fun x' => f (e.symm (false, x'))) h₀ +
        hammingDist (fun x' => f (e.symm (true, x'))) h₁ + #(violatedEdges f i₀) := by
  intro e
  let ι' := {j : ι // j ≠ i₀}
  let f₀ : (ι' → Bool) → Bool := fun x' => f (e.symm (false, x'))
  let f₁ : (ι' → Bool) → Bool := fun x' => f (e.symm (true, x'))
  have hext_self : ∀ x' b, e.symm (b, x') i₀ = b := fun _ _ => by simp [e]
  let g₁ : (ι → Bool) → Bool := fun x =>
    if x i₀ then h₁ (e x).2 else h₀ (e x).2 && h₁ (e x).2
  let g₂ : (ι → Bool) → Bool := fun x =>
    if x i₀ then h₀ (e x).2 || h₁ (e x).2 else h₀ (e x).2
  have hres_mono : Monotone (fun x => (e x).2) := fun _ _ hxy j => hxy j.val
  have hg₁_mono : Monotone g₁ := fun _ _ hxy =>
    (bool_fiber_repair_mono _ _ _ _ _ _ (hxy i₀) (hh₀_mono (hres_mono hxy))
      (hh₁_mono (hres_mono hxy))).1
  have hg₂_mono : Monotone g₂ := fun _ _ hxy =>
    (bool_fiber_repair_mono _ _ _ _ _ _ (hxy i₀) (hh₀_mono (hres_mono hxy))
      (hh₁_mono (hres_mono hxy))).2
  have hsum_split : ∀ φ : (ι → Bool) → ℕ,
      ∑ x : ι → Bool, φ x =
        ∑ x' : ι' → Bool, (φ (e.symm (false, x')) + φ (e.symm (true, x'))) := fun φ => by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun _ _ => by simp [add_comm]
  have hhd_g₁ : hammingDist f g₁ =
      ∑ x' : ι' → Bool, ((if f₀ x' ≠ (h₀ x' && h₁ x') then 1 else 0) +
        (if f₁ x' ≠ h₁ x' then 1 else 0)) := by
    rw [hammingDist, Finset.card_filter, hsum_split]
    exact Finset.sum_congr rfl fun _ _ => by simp [g₁, f₀, f₁, hext_self]
  have hhd_g₂ : hammingDist f g₂ =
      ∑ x' : ι' → Bool, ((if f₀ x' ≠ h₀ x' then 1 else 0) +
        (if f₁ x' ≠ (h₀ x' || h₁ x') then 1 else 0)) := by
    rw [hammingDist, Finset.card_filter, hsum_split]
    exact Finset.sum_congr rfl fun _ _ => by simp [g₂, f₀, f₁, hext_self]
  have hviol_i₀ := (sum_violatedEdges_funSplitAt i₀ f).1
  change #(violatedEdges f i₀) =
      ∑ x' : ι' → Bool, if f₀ x' = true ∧ f₁ x' = false then 1 else 0 at hviol_i₀
  have havg : hammingDist f g₁ + hammingDist f g₂ ≤
      2 * (hammingDist f₀ h₀ + hammingDist f₁ h₁ + #(violatedEdges f i₀)) := by
    rw [hhd_g₁, hhd_g₂, hviol_i₀, hammingDist, hammingDist,
      Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun x' _ => fiber_repair_bool_le (f₀ x') (f₁ x') (h₀ x') (h₁ x')
  have h1 := distMonotone_le (f := f) hg₁_mono
  have h2 := distMonotone_le (f := f) hg₂_mono
  change hammingDist f g₁ + hammingDist f g₂ ≤
    2 * (hammingDist (fun x' => f (e.symm (false, x'))) h₀ +
      hammingDist (fun x' => f (e.symm (true, x'))) h₁ + #(violatedEdges f i₀)) at havg
  omega

private theorem distMonotone_le_sum_violatedEdges_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ f : (ι → Bool) → Bool, distMonotone f ≤ ∑ i : ι, #(violatedEdges f i)
  | 0, ι, _, _, hcard, f => by
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    rw [distMonotone_eq_zero_iff.2 (Subsingleton.monotone f)]
    exact Nat.zero_le _
  | n + 1, ι, _, _, hcard, f => by
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    let i₀ : ι := Classical.arbitrary ι
    let ι' := {j : ι // j ≠ i₀}
    have hcard' : Fintype.card ι' = n := by
      have h1 : Fintype.card {j : ι // ¬ j = i₀} =
          Fintype.card ι - Fintype.card {j : ι // j = i₀} :=
        Fintype.card_subtype_compl (fun j : ι => j = i₀)
      have h2 : Fintype.card {j : ι // j = i₀} = 1 := Fintype.card_unique
      change Fintype.card {j : ι // ¬ j = i₀} = n
      omega
    let e := Equiv.funSplitAt i₀ Bool
    let f₀ : (ι' → Bool) → Bool := fun x' => f (e.symm (false, x'))
    let f₁ : (ι' → Bool) → Bool := fun x' => f (e.symm (true, x'))
    obtain ⟨h₀, hh₀_mono, hh₀_dist⟩ := exists_monotone_hammingDist_eq_distMonotone f₀
    obtain ⟨h₁, hh₁_mono, hh₁_dist⟩ := exists_monotone_hammingDist_eq_distMonotone f₁
    have ih₀ : hammingDist f₀ h₀ ≤ ∑ j : ι', #(violatedEdges f₀ j) :=
      hh₀_dist.le.trans (distMonotone_le_sum_violatedEdges_aux n hcard' f₀)
    have ih₁ : hammingDist f₁ h₁ ≤ ∑ j : ι', #(violatedEdges f₁ j) :=
      hh₁_dist.le.trans (distMonotone_le_sum_violatedEdges_aux n hcard' f₁)
    have hrep := distMonotone_le_fiber_repair i₀ f hh₀_mono hh₁_mono
    have hsum_viol := (sum_violatedEdges_funSplitAt i₀ f).2
    change distMonotone f ≤ hammingDist f₀ h₀ + hammingDist f₁ h₁ + #(violatedEdges f i₀) at hrep
    change ∑ i : ι, #(violatedEdges f i) =
        #(violatedEdges f i₀) +
          ((∑ j : ι', #(violatedEdges f₀ j)) + ∑ j : ι', #(violatedEdges f₁ j)) at hsum_viol
    omega

/-- **Sharp factor-`1` GGLRS theorem** ([GoldreichGoldwasserLehmanRonSamorodnitsky2000]):
`distMonotone f ≤ ∑ i, #(violatedEdges f i)`. -/
theorem distMonotone_le_sum_violatedEdges (f : (ι → Bool) → Bool) :
    distMonotone f ≤ ∑ i : ι, #(violatedEdges f i) :=
  distMonotone_le_sum_violatedEdges_aux (Fintype.card ι) rfl f

/-- Exactly half of the Boolean hypercube `{0, 1} ^ ι` satisfies `x i = false`. -/
private theorem card_filter_coord_false (i : ι) :
    #(univ.filter (fun x : ι → Bool => x i = false)) = 2 ^ (Fintype.card ι - 1) := by
  have hdisj : Disjoint (univ.filter (fun x : ι → Bool => x i = false))
      (univ.filter (fun x : ι → Bool => x i = true)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    simp [h1] at h2
  have heq : #(univ.filter (fun x : ι → Bool => x i = false)) =
      #(univ.filter (fun x : ι → Bool => x i = true)) := by
    refine Finset.card_bij (fun x _ => update x i true) (fun _ _ => by simp) ?_ ?_
    · intro x hx y hy hxy
      simp only [mem_filter, mem_univ, true_and] at hx hy
      have := congrArg (fun z => update z i false) hxy
      simp only [update_idem] at this
      rwa [update_eq_self_iff.2 hx.symm, update_eq_self_iff.2 hy.symm] at this
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨update y i false, by simp, ?_⟩
      simp only [update_idem]
      exact update_eq_self_iff.2 hy.symm
  have htot : #(univ.filter (fun x : ι → Bool => x i = false)) +
      #(univ.filter (fun x : ι → Bool => x i = true)) = 2 ^ Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : univ.filter (fun x : ι → Bool => x i = false) ∪
        univ.filter (fun x : ι → Bool => x i = true) = univ := by
      ext x
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases x i <;> simp
    rw [hunion, card_univ, Fintype.card_fun, Fintype.card_bool]
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have hpow : 2 ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [show Fintype.card ι = (Fintype.card ι - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  omega

/-- Exact factor-`1` tightness on every anti-dictator `x ↦ !x i`. -/
theorem distMonotone_not_coord_eq (i : ι) :
    distMonotone (fun x : ι → Bool => !x i) = 2 ^ (Fintype.card ι - 1) ∧
      ∑ j : ι, #(violatedEdges (fun x : ι → Bool => !x i) j) = 2 ^ (Fintype.card ι - 1) := by
  let f : (ι → Bool) → Bool := fun x => !x i
  have hviol_ne : ∀ j : ι, j ≠ i → violatedEdges f j = ∅ := by
    intro j hj
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨_, h1, h2⟩ := mem_violatedEdges.1 hx
    simp [f, update_of_ne hj.symm, h1] at h2
  have hviol_i : violatedEdges f i = univ.filter (fun x : ι → Bool => x i = false) := by
    ext x
    simp only [mem_violatedEdges, mem_filter, mem_univ, true_and, f, update_self, Bool.not_true,
      and_true]
    exact ⟨fun h => h.1, fun hx => ⟨hx, by simp [hx]⟩⟩
  have hcard_false := card_filter_coord_false i
  have hsum : ∑ j : ι, #(violatedEdges f j) = 2 ^ (Fintype.card ι - 1) := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hviol_ne j hj, card_empty])
      (fun h => absurd (mem_univ i) h), hviol_i, hcard_false]
  refine ⟨le_antisymm ?_ ?_, hsum⟩
  · exact (distMonotone_le_sum_violatedEdges f).trans_eq hsum
  · rw [← hcard_false, ← hviol_i]
    exact card_violatedEdges_le_distMonotone f i

/-- Bernoulli soundness amplification: any `PCP.LocalTest` with rejection probability at least `c`
and `2 ≤ k * c` accepts `f` with probability at most `1 / 3` after `k` independent trials. -/
private theorem acceptProb_repeatAll_le_one_third_of_reject_ge {α R Q β : Type*} [Fintype R]
    (T : PCP.LocalTest α R Q β) (f : α → β) {c : ℝ} {k : ℕ}
    (hc : c ≤ 1 - T.acceptProb f) (h2 : 2 ≤ (k : ℝ) * c) :
    (T.repeatAll k).acceptProb f ≤ 1 / 3 := by
  set p := 1 - T.acceptProb f with hp
  have hp0 : 0 ≤ p := by linarith [T.acceptProb_le_one f]
  have hp1 : p ≤ 1 := by linarith [T.acceptProb_nonneg f]
  rw [PCP.LocalTest.acceptProb_repeatAll, show T.acceptProb f = 1 - p by linarith]
  refine (Real.one_sub_pow_le_one_div_one_add_mul hp0 hp1 k).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hkp : 2 ≤ (k : ℝ) * p := h2.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k))
  linarith

/-- **Sharp violated-edge fraction lower bound `2 ε / n ≤ violatedEdgeFraction f`** on a nonempty
coordinate type `ι`. -/
theorem two_mul_div_card_le_violatedEdgeFraction [Nonempty ι] {f : (ι → Bool) → Bool} {ε : ℝ}
    (hε : ε ≤ relDistMonotone f) : 2 * ε / Fintype.card ι ≤ violatedEdgeFraction f := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hd : (distMonotone f : ℝ) ≤ ∑ i : ι, (#(violatedEdges f i) : ℝ) := by
    exact_mod_cast distMonotone_le_sum_violatedEdges f
  have hrel : 2 * relDistMonotone f ≤ Fintype.card ι * violatedEdgeFraction f := by
    rw [relDistMonotone_eq, violatedEdgeFraction_eq, mul_div_assoc', mul_div_assoc',
      mul_div_mul_left _ _ hn.ne']
    gcongr
  rw [div_le_iff₀ hn, mul_comm]
  linarith

/-- **Sharp `⌈n / ε⌉₊`-trial edge tester soundness** (`Fintype.card ι ≤ ε * k`). -/
theorem acceptProb_repeatAll_edgeTest_sharp_le_one_third {f : (ι → Bool) → Bool} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ relDistMonotone f) {k : ℕ} (hk : (Fintype.card ι : ℝ) ≤ ε * k) :
    ((edgeTest ι).repeatAll k).acceptProb f ≤ 1 / 3 := by
  have hι : Nonempty ι := by_contra fun h => by
    rw [not_nonempty_iff] at h
    linarith [relDistMonotone_of_monotone (Subsingleton.monotone f)]
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hrej : 2 * ε / Fintype.card ι ≤ 1 - (edgeTest ι).acceptProb f := by
    rw [one_sub_acceptProb_edgeTest]
    exact two_mul_div_card_le_violatedEdgeFraction hε
  have h2 : 2 ≤ (k : ℝ) * (2 * ε / Fintype.card ι) := by
    have h1 : (1 : ℝ) ≤ ε * k / Fintype.card ι := (one_le_div hn).2 hk
    have hmul : (k : ℝ) * (2 * ε / Fintype.card ι) = 2 * (ε * k / Fintype.card ι) := by ring
    linarith
  exact acceptProb_repeatAll_le_one_third_of_reject_ge (edgeTest ι) f hrej h2

end SharpEdgeBound

end BitString

namespace HypergridMonotonicity

/-- Bounded recursive helper producing binary-search pivots on `[lo, hi]` toward `x`. -/
@[expose] def binSearchPivotsAux (m : ℕ) (x lo hi : ℕ) : ℕ → List (Fin m)
  | 0 => []
  | fuel + 1 =>
    if h : lo < hi ∧ hi < m then
      let mid := (lo + hi) / 2
      ⟨mid, by omega⟩ ::
        if x ≤ mid then binSearchPivotsAux m x lo mid fuel
        else binSearchPivotsAux m x (mid + 1) hi fuel
    else []

/-- Binary-search pivot sequence for `x : Fin m` on `[0, m - 1]`, length `≤ Nat.clog 2 m`. -/
@[expose] def binSearchPivots (m : ℕ) (x : Fin m) : List (Fin m) :=
  binSearchPivotsAux m x.val 0 (m - 1) (Nat.clog 2 m)

/-- Point `x : Fin m` forms a monotonicity-violating pair with some pivot in
`binSearchPivots m x` (failing `h x ≤ h p` when `x < p`, or failing `h p ≤ h x` when `p < x`),
capturing both strict reversals and incomparable values in any preorder `α`. -/
@[expose] def BinSearchViol {m : ℕ} {α : Type*} [Preorder α] (h : Fin m → α) (x : Fin m) : Prop :=
  ∃ p ∈ binSearchPivots m x, (x < p ∧ ¬ h x ≤ h p) ∨ (p < x ∧ ¬ h p ≤ h x)

instance instDecidableBinSearchViol {m : ℕ} {α : Type*} [Preorder α] [DecidableLE α]
    (h : Fin m → α) (x : Fin m) : Decidable (BinSearchViol h x) := by
  unfold BinSearchViol
  infer_instance

private theorem binSearchPivotsAux_length_le (m x lo hi fuel : ℕ) :
    (binSearchPivotsAux m x lo hi fuel).length ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => simp [binSearchPivotsAux]
  | succ fuel ih =>
    unfold binSearchPivotsAux
    by_cases hcond : lo < hi ∧ hi < m
    · rw [dite_eq_left hcond]
      dsimp only
      split_ifs
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih _ _)
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih _ _)
    · rw [dite_eq_right hcond]
      exact Nat.zero_le _

private theorem binSearchPivots_length_le {m : ℕ} (x : Fin m) :
    (binSearchPivots m x).length ≤ Nat.clog 2 m :=
  binSearchPivotsAux_length_le m x.val 0 (m - 1) (Nat.clog 2 m)

private theorem binSearchPivotsAux_sep {m : ℕ} (x y : Fin m) :
    ∀ (fuel lo hi : ℕ), lo ≤ x.val → x.val < y.val → y.val ≤ hi → hi < m →
      hi - lo + 1 ≤ 2 ^ fuel →
      ∃ p : Fin m, p ∈ binSearchPivotsAux m x.val lo hi fuel ∧
        p ∈ binSearchPivotsAux m y.val lo hi fuel ∧ x ≤ p ∧ p < y
  | 0, lo, hi, hlo, hxy, hhi, _, hw => by
    simp at hw
    omega
  | fuel + 1, lo, hi, hlo, hxy, hhi, hm, hw => by
    have hcond : lo < hi ∧ hi < m := ⟨by omega, hm⟩
    let mid := (lo + hi) / 2
    have hmid_lt : mid < m := by omega
    let p : Fin m := ⟨mid, hmid_lt⟩
    by_cases hxm : x.val ≤ mid
    · by_cases hym : y.val ≤ mid
      · have hw' : mid - lo + 1 ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
          omega
        obtain ⟨q, hqx, hqy, hle, hlt⟩ :=
          binSearchPivotsAux_sep x y fuel lo mid hlo hxy hym hmid_lt hw'
        refine ⟨q, ?_, ?_, hle, hlt⟩
        · unfold binSearchPivotsAux
          rw [dite_eq_left hcond]
          dsimp only
          rw [ite_eq_left hxm]
          exact List.mem_cons_of_mem _ hqx
        · unfold binSearchPivotsAux
          rw [dite_eq_left hcond]
          dsimp only
          rw [ite_eq_left hym]
          exact List.mem_cons_of_mem _ hqy
      · have hpy : p < y := Fin.mk_lt_mk.2 (by omega)
        refine ⟨p, ?_, ?_, Fin.mk_le_mk.2 hxm, hpy⟩
        · unfold binSearchPivotsAux
          rw [dite_eq_left hcond]
          exact List.mem_cons_self
        · unfold binSearchPivotsAux
          rw [dite_eq_left hcond]
          exact List.mem_cons_self
    · have hym : ¬ y.val ≤ mid := by omega
      have hw' : hi - (mid + 1) + 1 ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      obtain ⟨q, hqx, hqy, hle, hlt⟩ :=
        binSearchPivotsAux_sep x y fuel (mid + 1) hi (by omega) hxy hhi hm hw'
      refine ⟨q, ?_, ?_, hle, hlt⟩
      · unfold binSearchPivotsAux
        rw [dite_eq_left hcond]
        dsimp only
        rw [ite_eq_right hxm]
        exact List.mem_cons_of_mem _ hqx
      · unfold binSearchPivotsAux
        rw [dite_eq_left hcond]
        dsimp only
        rw [ite_eq_right hym]
        exact List.mem_cons_of_mem _ hqy

/-- Pivot-length bound and common-pivot separation for `x < y` in `Fin m`. -/
theorem binSearchPivots_length_and_sep {m : ℕ} (x y : Fin m) (hxy : x < y) :
    (binSearchPivots m x).length ≤ Nat.clog 2 m ∧
      ∃ p : Fin m, p ∈ binSearchPivots m x ∧ p ∈ binSearchPivots m y ∧ x ≤ p ∧ p < y := by
  refine ⟨binSearchPivots_length_le x, ?_⟩
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt
  have hclog : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  exact binSearchPivotsAux_sep x y (Nat.clog 2 m) 0 (m - 1)
    (Nat.zero_le _) hxy (Nat.le_sub_one_of_lt y.isLt) (by omega) (by omega)

/-- **1D binary-search distance theorem**
([Ergün et al., Section 2.1.2, Theorem 9][ErgunKannanKumarRubinfeldViswanathan2000])
for all `m : ℕ` and any preorder `α` (generalizing the linear-order statement by testing
`¬ h x ≤ h p` / `¬ h p ≤ h x` so incomparable outputs are caught as violations). -/
theorem distMonotoneLine_le_card_binSearchViol {m : ℕ} {α : Type*} [Preorder α] [DecidableLE α]
    (h : Fin m → α) :
    PosetMonotonicity.distMonotonePoset h ≤ #{x : Fin m | BinSearchViol h x} := by
  let V : Finset (Fin m) := univ.filter (fun x => BinSearchViol h x)
  let U : Finset (Fin m) := univ.filter (fun x => x ∉ V)
  have hU_mono : ∀ x ∈ U, ∀ y ∈ U, x ≤ y → h x ≤ h y := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · obtain ⟨_, p, hpx, hpy, hxp, hpy_lt⟩ := binSearchPivots_length_and_sep x y hlt
      have hxV : x ∉ V := (mem_filter.1 hx).2
      have hyV : y ∉ V := (mem_filter.1 hy).2
      have h1 : h x ≤ h p := by
        rcases eq_or_lt_of_le hxp with rfl | hxlt
        · exact le_rfl
        · by_contra hnotle
          exact hxV (mem_filter.2 ⟨mem_univ x, p, hpx, Or.inl ⟨hxlt, hnotle⟩⟩)
      have h2 : h p ≤ h y := by
        by_contra hnotle
        exact hyV (mem_filter.2 ⟨mem_univ y, p, hpy, Or.inr ⟨hpy_lt, hnotle⟩⟩)
      exact h1.trans h2
  have hex : ∃ g : Fin m → α, Monotone g ∧ ∀ z ∈ U, g z = h z := by
    rcases U.eq_empty_or_nonempty with hU | hU
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨h, fun x => x.elim0, fun _ _ => rfl⟩
      · exact ⟨fun _ => h ⟨0, hm⟩, monotone_const,
          fun z hz => by simp only [hU, Finset.notMem_empty] at hz⟩
    · let u₀ : Fin m := U.min' hU
      let S : Fin m → Finset (Fin m) := fun z => U.filter (· ≤ z)
      let g : Fin m → α := fun z =>
        if hS : (S z).Nonempty then h ((S z).max' hS) else h u₀
      refine ⟨g, ?_, ?_⟩
      · intro z₁ z₂ hz
        have hsub : S z₁ ⊆ S z₂ := fun u hu => by
          obtain ⟨huU, huz⟩ := mem_filter.1 hu
          exact mem_filter.2 ⟨huU, huz.trans hz⟩
        dsimp only [g]
        split_ifs with h1 h2 h2
        · have hm1 : (S z₁).max' h1 ∈ S z₁ := max'_mem _ h1
          have hm2 : (S z₂).max' h2 ∈ S z₂ := max'_mem _ h2
          exact hU_mono _ (mem_filter.1 hm1).1 _ (mem_filter.1 hm2).1
            (le_max' (S z₂) _ (hsub hm1))
        · exact absurd (h1.mono hsub) h2
        · have hm2 : (S z₂).max' h2 ∈ S z₂ := max'_mem _ h2
          exact hU_mono _ (min'_mem U hU) _ (mem_filter.1 hm2).1
            (min'_le U _ (mem_filter.1 hm2).1)
        · exact le_rfl
      · intro z hzU
        have hzS : z ∈ S z := mem_filter.2 ⟨hzU, le_rfl⟩
        have hne : (S z).Nonempty := ⟨z, hzS⟩
        have hmax : (S z).max' hne = z :=
          le_antisymm (max'_le _ _ _ fun u hu => (mem_filter.1 hu).2) (le_max' _ _ hzS)
        simp [g, hne, hmax]
  obtain ⟨g, hg_mono, hagree⟩ := hex
  let _ : DecidableEq α := Classical.decEq α
  refine (PosetMonotonicity.distMonotonePoset_le hg_mono).trans ?_
  rw [hammingDist]
  refine Finset.card_le_card fun z hz => ?_
  rw [mem_filter] at hz
  by_contra hzV
  exact hz.2 (hagree z (mem_filter.2 ⟨mem_univ z, hzV⟩)).symm

/-- 1D line sorting on `Fin m → Bool`: puts all `false` entries first and `true` entries last. -/
private def sortLine {m : ℕ} (h : Fin m → Bool) (a : Fin m) : Bool :=
  decide (#(univ.filter (fun c : Fin m => h c = false)) ≤ a.val)

private theorem monotone_sortLine {m : ℕ} (h : Fin m → Bool) : Monotone (sortLine h) := by
  intro a b hab
  simp only [sortLine, Bool.le_iff_imp, decide_eq_true_eq]
  intro ha
  exact ha.trans hab

private theorem sortLine_eq_self_of_monotone {m : ℕ} {h : Fin m → Bool} (hh : Monotone h) :
    sortLine h = h := by
  funext a
  set z := #(univ.filter (fun c : Fin m => h c = false)) with hz_def
  cases ha : h a
  · have hlt : a.val < z := by
      have hsub : univ.filter (fun c : Fin m => c.val < a.val + 1) ⊆
          univ.filter (fun c : Fin m => h c = false) := by
        intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        have hle : h c ≤ h a := hh (Nat.le_of_lt_succ hc)
        rw [ha] at hle
        cases hc' : h c
        · rfl
        · rw [hc'] at hle
          exact absurd hle (by decide)
      have hcard := Fin.card_filter_val_lt_of_le (n := m) (m := a.val + 1) a.isLt
      have := Finset.card_le_card hsub
      omega
    simp [sortLine, ← hz_def, Nat.not_le.2 hlt]
  · have hle : z ≤ a.val := by
      have hsub : univ.filter (fun c : Fin m => h c = false) ⊆
          univ.filter (fun c : Fin m => c.val < a.val) := by
        intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        by_contra hge
        have hle' : h a ≤ h c := hh (Fin.le_def.2 (Nat.le_of_not_lt hge))
        rw [ha, hc] at hle'
        exact absurd hle' (by decide)
      have hcard := Fin.card_filter_val_lt_of_le (n := m) (m := a.val) a.isLt.le
      have := Finset.card_le_card hsub
      omega
    simp [sortLine, ← hz_def, hle]

/-- Equal counts of misplaced `true`s below `z` and misplaced `false`s at or above `z`. -/
private theorem hammingDist_sortLine_eq_two_mul_misplaced {m : ℕ} (h : Fin m → Bool) :
    let z := #(univ.filter (fun c : Fin m => h c = false))
    let A : Finset (Fin m) := univ.filter (fun a => a.val < z ∧ h a = true)
    let B : Finset (Fin m) := univ.filter (fun a => z ≤ a.val ∧ h a = false)
    #A = #B ∧ hammingDist h (sortLine h) = 2 * #A := by
  intro z A B
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [A, B, mem_filter, mem_univ, true_and] at ha hb
    omega
  have hdiff : univ.filter (fun a : Fin m => h a ≠ sortLine h a) = A ∪ B := by
    ext a
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and, sortLine]
    dsimp only [z]
    by_cases hza : #(univ.filter (fun c : Fin m => h c = false)) ≤ a.val
    · have hlt : ¬ a.val < #(univ.filter (fun c : Fin m => h c = false)) := Nat.not_lt.2 hza
      cases h a <;> simp [hza, hlt]
    · have hlt : a.val < #(univ.filter (fun c : Fin m => h c = false)) := Nat.lt_of_not_ge hza
      cases h a <;> simp [hza, hlt]
  have hz_le : z ≤ m := (Finset.card_le_univ _).trans_eq (by simp)
  have hlt_card : #(univ.filter (fun a : Fin m => a.val < z)) = z :=
    Fin.card_filter_val_lt_of_le hz_le
  have hAB_eq : #A = #B := by
    let C : Finset (Fin m) := univ.filter (fun a => a.val < z ∧ h a = false)
    have h1 : #C + #A = z := by
      rw [← hlt_card, ← Finset.card_union_of_disjoint]
      · congr 1
        ext a
        simp only [C, A, mem_union, mem_filter, mem_univ, true_and]
        cases h a <;> simp
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [C, A, mem_filter, mem_univ, true_and] at ha hb
        simp [ha.2] at hb
    have h2 : #C + #B = z := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext a
        simp only [C, B, z, mem_union, mem_filter, mem_univ, true_and]
        by_cases hza : a.val < #(univ.filter (fun c : Fin m => h c = false)) <;>
          simp [hza, Nat.le_of_not_lt]
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [C, B, mem_filter, mem_univ, true_and] at ha hb
        omega
    omega
  refine ⟨hAB_eq, ?_⟩
  rw [hammingDist, hdiff, Finset.card_union_of_disjoint hAB_disj, ← hAB_eq, two_mul]

private theorem hammingDist_sortLine_le_two_mul {m : ℕ} (h : Fin m → Bool) :
    hammingDist h (sortLine h) ≤ 2 * PosetMonotonicity.distMonotonePoset h := by
  set z := #(univ.filter (fun c : Fin m => h c = false))
  let A : Finset (Fin m) := univ.filter (fun a => a.val < z ∧ h a = true)
  let B : Finset (Fin m) := univ.filter (fun a => z ≤ a.val ∧ h a = false)
  obtain ⟨hAB_eq, hhd_eq⟩ := hammingDist_sortLine_eq_two_mul_misplaced h
  change #A = #B at hAB_eq
  change hammingDist h (sortLine h) = 2 * #A at hhd_eq
  obtain ⟨g, hg_mono, hfg⟩ := PosetMonotonicity.exists_monotone_hammingDist_eq_distMonotonePoset h
  rw [← hfg, hhd_eq]
  have hg_eq : g = sortLine g := (sortLine_eq_self_of_monotone hg_mono).symm
  set t := #(univ.filter (fun c : Fin m => g c = false)) with ht_def
  by_cases htz : t ≤ z
  · have hsub : B ⊆ univ.filter (fun a : Fin m => h a ≠ g a) := by
      intro a ha
      simp only [B, mem_filter, mem_univ, true_and] at ha ⊢
      have hga : g a = true := by
        rw [hg_eq, sortLine, ← ht_def]
        exact decide_eq_true (htz.trans ha.1)
      simp [ha.2, hga]
    have hcard : #B ≤ hammingDist h g := Finset.card_le_card hsub
    omega
  · have hsub : A ⊆ univ.filter (fun a : Fin m => h a ≠ g a) := by
      intro a ha
      simp only [A, mem_filter, mem_univ, true_and] at ha ⊢
      have hga : g a = false := by
        rw [hg_eq, sortLine, ← ht_def]
        exact decide_eq_false (by omega)
      simp [ha.2, hga]
    have hcard : #A ≤ hammingDist h g := Finset.card_le_card hsub
    omega

private theorem not_binSearchViol_of_le {m : ℕ} {u v : Fin m → Bool} {x : Fin m}
    (hu : ¬ BinSearchViol u x) (hv : ¬ BinSearchViol v x) :
    ¬ BinSearchViol (fun a => u a && v a) x ∧ ¬ BinSearchViol (fun a => u a || v a) x := by
  have hle_right : ∀ p ∈ binSearchPivots m x, x < p → u x ≤ u p ∧ v x ≤ v p := fun p hp hlt =>
    ⟨by_contra fun h => hu ⟨p, hp, Or.inl ⟨hlt, h⟩⟩,
      by_contra fun h => hv ⟨p, hp, Or.inl ⟨hlt, h⟩⟩⟩
  have hle_left : ∀ p ∈ binSearchPivots m x, p < x → u p ≤ u x ∧ v p ≤ v x := fun p hp hlt =>
    ⟨by_contra fun h => hu ⟨p, hp, Or.inr ⟨hlt, h⟩⟩,
      by_contra fun h => hv ⟨p, hp, Or.inr ⟨hlt, h⟩⟩⟩
  have hbool : ∀ a b c d : Bool, a ≤ c → b ≤ d → (a && b) ≤ (c && d) ∧ (a || b) ≤ (c || d) := by
    decide
  constructor
  · rintro ⟨p, hp, ⟨hlt, hval⟩ | ⟨hlt, hval⟩⟩
    · obtain ⟨h1, h2⟩ := hle_right p hp hlt
      exact hval (hbool _ _ _ _ h1 h2).1
    · obtain ⟨h1, h2⟩ := hle_left p hp hlt
      exact hval (hbool _ _ _ _ h1 h2).1
  · rintro ⟨p, hp, ⟨hlt, hval⟩ | ⟨hlt, hval⟩⟩
    · obtain ⟨h1, h2⟩ := hle_right p hp hlt
      exact hval (hbool _ _ _ _ h1 h2).2
    · obtain ⟨h1, h2⟩ := hle_left p hp hlt
      exact hval (hbool _ _ _ _ h1 h2).2

open scoped Classical in
/-- Pointwise submodularity of `BinSearchViol` under 2-column `(u && v, u || v)` swap. -/
private theorem binSearchViol_and_or_le {m : ℕ} (u v : Fin m → Bool) (x : Fin m) :
    ((if BinSearchViol (fun a => u a && v a) x then 1 else 0) +
      (if BinSearchViol (fun a => u a || v a) x then 1 else 0) : ℕ) ≤
    (if BinSearchViol u x then 1 else 0) + (if BinSearchViol v x then 1 else 0) := by
  have hboth : BinSearchViol (fun a => u a && v a) x → BinSearchViol (fun a => u a || v a) x →
      BinSearchViol u x ∧ BinSearchViol v x := by
    rintro ⟨p, hp, hvp'⟩ ⟨q, hq, hvq'⟩
    simp only [not_le, Bool.lt_iff, Bool.and_eq_false_iff, Bool.and_eq_true,
      Bool.or_eq_false_iff, Bool.or_eq_true] at hvp' hvq'
    cases hux : u x <;> cases hvx : v x
    · rcases hvp' with ⟨_, _, h, _⟩ | ⟨hlt, _, hup, hvp⟩
      · simp [hux] at h
      · exact ⟨⟨p, hp, Or.inr ⟨hlt, not_le.2 (Bool.lt_iff.2 ⟨hux, hup⟩)⟩⟩,
          ⟨p, hp, Or.inr ⟨hlt, not_le.2 (Bool.lt_iff.2 ⟨hvx, hvp⟩)⟩⟩⟩
    · rcases hvp' with ⟨_, _, h, _⟩ | ⟨hltp, _, hup, hvp⟩
      · simp [hux] at h
      · rcases hvq' with ⟨hltq, ⟨huq, hvq⟩, _⟩ | ⟨_, ⟨_, h⟩, _⟩
        · exact ⟨⟨p, hp, Or.inr ⟨hltp, not_le.2 (Bool.lt_iff.2 ⟨hux, hup⟩)⟩⟩,
            ⟨q, hq, Or.inl ⟨hltq, not_le.2 (Bool.lt_iff.2 ⟨hvq, hvx⟩)⟩⟩⟩
        · simp [hvx] at h
    · rcases hvp' with ⟨_, _, _, h⟩ | ⟨hltp, _, hup, hvp⟩
      · simp [hvx] at h
      · rcases hvq' with ⟨hltq, ⟨huq, hvq⟩, _⟩ | ⟨_, ⟨h, _⟩, _⟩
        · exact ⟨⟨q, hq, Or.inl ⟨hltq, not_le.2 (Bool.lt_iff.2 ⟨huq, hux⟩)⟩⟩,
            ⟨p, hp, Or.inr ⟨hltp, not_le.2 (Bool.lt_iff.2 ⟨hvx, hvp⟩)⟩⟩⟩
        · simp [hux] at h
    · rcases hvq' with ⟨hlt, ⟨huq, hvq⟩, _⟩ | ⟨_, ⟨h, _⟩, _⟩
      · exact ⟨⟨q, hq, Or.inl ⟨hlt, not_le.2 (Bool.lt_iff.2 ⟨huq, hux⟩)⟩⟩,
          ⟨q, hq, Or.inl ⟨hlt, not_le.2 (Bool.lt_iff.2 ⟨hvq, hvx⟩)⟩⟩⟩
      · simp [hux] at h
  by_cases ha : BinSearchViol (fun a => u a && v a) x <;>
    by_cases hb : BinSearchViol (fun a => u a || v a) x <;>
    by_cases hc : BinSearchViol u x <;>
    by_cases hd : BinSearchViol v x
  all_goals simp only [ha, hb, hc, hd, ↓reduceIte]
  all_goals try omega
  · exact absurd (hboth ha hb).2 hd
  · exact absurd (hboth ha hb).1 hc
  · exact absurd (hboth ha hb).1 hc
  · exact absurd ha (not_binSearchViol_of_le hc hd).1
  · exact absurd hb (not_binSearchViol_of_le hc hd).2

private theorem update_funSplitAt_symm_self {ι : Type*} [DecidableEq ι] {m : ℕ} (i : ι)
    (x' : {k : ι // k ≠ i} → Fin m) (c d : Fin m) :
    update ((Equiv.funSplitAt i (Fin m)).symm (c, x')) i d =
      (Equiv.funSplitAt i (Fin m)).symm (d, x') := funext fun k => by
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

/-- Sort `f : (ι → Fin m) → Bool` along every line in direction `i`. -/
private def sortGridLine {ι : Type*} [DecidableEq ι] {m : ℕ}
    (i : ι) (f : (ι → Fin m) → Bool) (x : ι → Fin m) : Bool :=
  sortLine (fun a => f (update x i a)) (x i)

/-- Compare-and-swap coordinates `a` and `b` along every line in direction `i`. -/
private def swapGrid {ι : Type*} [DecidableEq ι] {m : ℕ}
    (i : ι) (a b : Fin m) (f : (ι → Fin m) → Bool) (x : ι → Fin m) : Bool :=
  if x i = a then f (update x i a) && f (update x i b)
  else if x i = b then f (update x i a) || f (update x i b)
  else f x

private def GridMonotoneAlong {ι : Type*} [DecidableEq ι] {m : ℕ}
    (i : ι) (f : (ι → Fin m) → Bool) : Prop :=
  ∀ x : ι → Fin m, ∀ a b : Fin m, a ≤ b → f (update x i a) ≤ f (update x i b)

private def gridBinSearchViolCount {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (f : (ι → Fin m) → Bool) (i : ι) : ℕ :=
  #{x : ι → Fin m | BinSearchViol (fun t => f (update x i t)) (x i)}

private theorem sortGridLine_swapGrid {ι : Type*} [DecidableEq ι] {m : ℕ}
    (i : ι) {a b : Fin m} (hab : a ≠ b) (f : (ι → Fin m) → Bool) :
    sortGridLine i (swapGrid i a b f) = sortGridLine i f := by
  funext x
  simp only [sortGridLine, sortLine]
  congr 1
  have hcount : #(univ.filter (fun c : Fin m => swapGrid i a b f (update x i c) = false)) =
      #(univ.filter (fun c : Fin m => f (update x i c) = false)) := by
    simp only [Finset.card_filter]
    rw [sum_eq_add_add_sum_erase_erase hab, sum_eq_add_add_sum_erase_erase hab]
    congr 1
    · simp only [swapGrid, update_self, update_idem, ↓reduceIte, hab.symm]
      cases f (update x i a) <;> cases f (update x i b) <;> rfl
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
      have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
      simp [swapGrid, hca, hcb]
  rw [hcount]

private theorem gridMonotoneAlong_swapGrid {ι : Type*} [DecidableEq ι] {m : ℕ}
    {i j : ι} (hij : i ≠ j) {a b : Fin m} {f : (ι → Fin m) → Bool}
    (hf : GridMonotoneAlong j f) : GridMonotoneAlong j (swapGrid i a b f) := by
  intro x c d hcd
  have hxi : ∀ e : Fin m, update x j e i = x i := fun e => update_of_ne hij e x
  have hcomm : ∀ e t : Fin m, update (update x j e) i t = update (update x i t) j e :=
    fun e t => update_comm hij.symm e t x
  simp only [swapGrid, hxi, hcomm]
  have ha := hf (update x i a) c d hcd
  have hb := hf (update x i b) c d hcd
  have hbool : ∀ p q r s : Bool, p ≤ r → q ≤ s → (p && q) ≤ (r && s) ∧ (p || q) ≤ (r || s) := by
    decide
  split_ifs
  · exact (hbool _ _ _ _ ha hb).1
  · exact (hbool _ _ _ _ ha hb).2
  · exact hf x c d hcd

private theorem gridBinSearchViolCount_swapGrid_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {i j : ι} (hij : i ≠ j) {a b : Fin m} (hab : a ≠ b) (f : (ι → Fin m) → Bool) :
    gridBinSearchViolCount (swapGrid i a b f) j ≤ gridBinSearchViolCount f j := by
  classical
  let e := Equiv.funSplitAt i (Fin m)
  have hext_update_j : ∀ (x' : {k : ι // k ≠ i} → Fin m) (c d : Fin m),
      update (e.symm (c, x')) j d = e.symm (c, update x' ⟨j, hij.symm⟩ d) :=
    fun x' c d => funext fun k => by
      by_cases hkj : k = j
      · subst hkj
        simp [e, hij.symm]
      · simp only [update_of_ne hkj, e, Equiv.funSplitAt_symm_apply]
        split_ifs with hki
        · rfl
        · have hne : (⟨k, hki⟩ : {k : ι // k ≠ i}) ≠ ⟨j, hij.symm⟩ :=
            fun h => hkj (congrArg Subtype.val h)
          exact (update_of_ne hne d x').symm
  have hsum : ∀ g : (ι → Fin m) → Bool,
      gridBinSearchViolCount g j =
        ∑ x' : {k : ι // k ≠ i} → Fin m, ∑ c : Fin m,
          if BinSearchViol (fun t => g (update (e.symm (c, x')) j t)) (x' ⟨j, hij.symm⟩)
          then 1 else 0 := by
    intro g
    rw [gridBinSearchViolCount, Finset.card_filter,
      ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun c _ => ?_
    have hjval : e.symm (c, x') j = x' ⟨j, hij.symm⟩ := by simp [e, hij.symm]
    simp only [hjval]
  rw [hsum (swapGrid i a b f), hsum f]
  refine Finset.sum_le_sum fun x' _ => ?_
  rw [sum_eq_add_add_sum_erase_erase hab, sum_eq_add_add_sum_erase_erase hab]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun c hc => le_of_eq ?_)
  · have hfa : (fun t => swapGrid i a b f (update (e.symm (a, x')) j t)) =
        fun t => f (update (e.symm (a, x')) j t) && f (update (e.symm (b, x')) j t) := by
      funext t
      simp only [swapGrid, hext_update_j, e, Equiv.funSplitAt_symm_apply, ↓reduceDIte, ↓reduceIte,
        update_funSplitAt_symm_self]
    have hfb : (fun t => swapGrid i a b f (update (e.symm (b, x')) j t)) =
        fun t => f (update (e.symm (a, x')) j t) || f (update (e.symm (b, x')) j t) := by
      funext t
      simp only [swapGrid, hext_update_j, e, Equiv.funSplitAt_symm_apply, ↓reduceDIte, ↓reduceIte,
        hab.symm, update_funSplitAt_symm_self]
    rw [hfa, hfb]
    exact binSearchViol_and_or_le (fun t => f (update (e.symm (a, x')) j t))
      (fun t => f (update (e.symm (b, x')) j t)) (x' ⟨j, hij.symm⟩)
  · have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
    have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
    have hfc : (fun t => swapGrid i a b f (update (e.symm (c, x')) j t)) =
        fun t => f (update (e.symm (c, x')) j t) := by
      funext t
      simp only [swapGrid, hext_update_j, e, Equiv.funSplitAt_symm_apply, ↓reduceDIte, hca, hcb,
        ↓reduceIte]
    rw [hfc]

private def gridPotential {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (i : ι) (f : (ι → Fin m) → Bool) : ℕ :=
  ∑ x : ι → Fin m, if f x = false then (x i).val else 0

private theorem gridPotential_swapGrid_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (i : ι) {a b : Fin m} (hab : a < b) (f : (ι → Fin m) → Bool)
    (x₀ : ι → Fin m) (hx₀ : f (update x₀ i a) = true ∧ f (update x₀ i b) = false) :
    gridPotential i (swapGrid i a b f) < gridPotential i f := by
  let e := Equiv.funSplitAt i (Fin m)
  have hpot : ∀ g : (ι → Fin m) → Bool,
      gridPotential i g =
        ∑ x' : {k : ι // k ≠ i} → Fin m,
          ∑ c : Fin m, if g (e.symm (c, x')) = false then c.val else 0 := by
    intro g
    rw [gridPotential, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun c _ => ?_
    simp [e]
  rw [hpot (swapGrid i a b f), hpot f]
  have hle : ∀ x' : {k : ι // k ≠ i} → Fin m,
      (∑ c : Fin m, if swapGrid i a b f (e.symm (c, x')) = false then c.val else 0) ≤
        ∑ c : Fin m, if f (e.symm (c, x')) = false then c.val else 0 := by
    intro x'
    rw [sum_eq_add_add_sum_erase_erase hab.ne,
      sum_eq_add_add_sum_erase_erase hab.ne]
    refine Nat.add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun c hc => ?_))
    · simp only [swapGrid, e, Equiv.funSplitAt_symm_apply, ↓reduceDIte, ↓reduceIte, hab.ne',
        update_funSplitAt_symm_self]
      have hlt_val : a.val < b.val := hab
      cases f ((Equiv.funSplitAt i (Fin m)).symm (a, x')) <;>
        cases f ((Equiv.funSplitAt i (Fin m)).symm (b, x')) <;> simp
      omega
    · have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
      have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
      simp [swapGrid, e, hca, hcb]
  let x₀' : {k : ι // k ≠ i} → Fin m := (e x₀).2
  refine Finset.sum_lt_sum (fun x' _ => hle x') ⟨x₀', mem_univ _, ?_⟩
  rw [sum_eq_add_add_sum_erase_erase hab.ne, sum_eq_add_add_sum_erase_erase hab.ne]
  have htail : ∑ c ∈ (univ.erase a).erase b,
      (if swapGrid i a b f (e.symm (c, x₀')) = false then c.val else 0) =
      ∑ c ∈ (univ.erase a).erase b, (if f (e.symm (c, x₀')) = false then c.val else 0) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
    have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
    simp [swapGrid, e, hca, hcb]
  have hxa : e.symm (a, x₀') = update x₀ i a := funext fun k => by
    by_cases hk : k = i
    · subst hk
      simp [e, x₀']
    · simp [e, x₀', hk]
  have hxb : e.symm (b, x₀') = update x₀ i b := funext fun k => by
    by_cases hk : k = i
    · subst hk
      simp [e, x₀']
    · simp [e, x₀', hk]
  rw [htail]
  simp only [swapGrid, e, Equiv.funSplitAt_symm_apply, ↓reduceDIte, ↓reduceIte, hab.ne', hxa, hxb,
    update_idem, hx₀.1, hx₀.2]
  have hlt_val : a.val < b.val := hab
  simp only [Bool.and_false, Bool.or_false, ↓reduceIte, Bool.true_eq_false]
  omega

private theorem sortGridLine_preserves {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (i : ι) : ∀ (N : ℕ) (f : (ι → Fin m) → Bool), gridPotential i f ≤ N →
      (∀ j : ι, j ≠ i → GridMonotoneAlong j f → GridMonotoneAlong j (sortGridLine i f)) ∧
      (∀ j : ι, j ≠ i → gridBinSearchViolCount (sortGridLine i f) j ≤ gridBinSearchViolCount f j)
  | N, f, hN => by
    by_cases hmono : GridMonotoneAlong i f
    · have hself : sortGridLine i f = f := by
        funext x
        have hh : Monotone (fun a => f (update x i a)) := fun a b hab => hmono x a b hab
        have h1 := congrFun (sortLine_eq_self_of_monotone hh) (x i)
        simpa only [sortGridLine, update_eq_self] using h1
      rw [hself]
      exact ⟨fun _ _ h => h, fun _ _ => le_rfl⟩
    · simp only [GridMonotoneAlong, not_forall] at hmono
      obtain ⟨x₀, a, b, hab_le, hnotle⟩ := hmono
      have hfa : f (update x₀ i a) = true := by
        cases h : f (update x₀ i a) <;> simp_all
      have hfb : f (update x₀ i b) = false := by
        cases h : f (update x₀ i b) <;> simp_all
      have hab : a < b := lt_of_le_of_ne hab_le fun h => by
        subst h
        simp [hfa] at hfb
      have hlt : gridPotential i (swapGrid i a b f) < gridPotential i f :=
        gridPotential_swapGrid_lt i hab f x₀ ⟨hfa, hfb⟩
      cases N with
      | zero => omega
      | succ N =>
        have ih := sortGridLine_preserves i N (swapGrid i a b f) (by omega)
        rw [sortGridLine_swapGrid i hab.ne f] at ih
        refine ⟨fun j hj hmj => ih.1 j hj (gridMonotoneAlong_swapGrid hj.symm hmj),
          fun j hj => (ih.2 j hj).trans (gridBinSearchViolCount_swapGrid_le hj.symm hab.ne f)⟩

private theorem hammingDist_sortGridLine_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (i : ι) (f : (ι → Fin m) → Bool) :
    hammingDist f (sortGridLine i f) ≤ 2 * gridBinSearchViolCount f i := by
  let e := Equiv.funSplitAt i (Fin m)
  rw [hammingDist, Finset.card_filter,
    ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right,
    gridBinSearchViolCount, Finset.card_filter,
    ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x' _ => ?_
  let h : Fin m → Bool := fun c => f (e.symm (c, x'))
  have hL : (∑ c : Fin m, if f (e.symm (c, x')) ≠ sortGridLine i f (e.symm (c, x'))
        then 1 else 0) = hammingDist h (sortLine h) := by
    rw [hammingDist, Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [sortGridLine, e, Equiv.funSplitAt_symm_apply, ↓reduceDIte,
      update_funSplitAt_symm_self, h]
  have hR : (∑ c : Fin m,
        if BinSearchViol (fun t => f (update (e.symm (c, x')) i t)) (e.symm (c, x') i)
        then 1 else 0) =
      #{c : Fin m | BinSearchViol h c} := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [e, Equiv.funSplitAt_symm_apply, ↓reduceDIte, update_funSplitAt_symm_self, h]
  rw [hL, hR]
  exact (hammingDist_sortLine_le_two_mul h).trans
    (Nat.mul_le_mul_left 2 (distMonotoneLine_le_card_binSearchViol h))

private theorem monotone_of_forall_gridMonotoneAlong {ι : Type*} [Finite ι] [DecidableEq ι]
    {m : ℕ} {g : (ι → Fin m) → Bool} (hg : ∀ i : ι, GridMonotoneAlong i g) : Monotone g := by
  have := Fintype.ofFinite ι
  intro x y hxy
  have hstep : ∀ s : Finset ι,
      g x ≤ g (fun k => if k ∈ s then y k else x k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      refine ih.trans ?_
      let z : ι → Fin m := fun k => if k ∈ s then y k else x k
      have hz1 : update z a (x a) = z := funext fun k => by
        by_cases hk : k = a
        · subst hk
          simp [z, has]
        · simp [hk]
      have hz2 : update z a (y a) = fun k => if k ∈ insert a s then y k else x k :=
        funext fun k => by
          by_cases hk : k = a
          · subst hk
            simp
          · simp [hk, z]
      change g z ≤ _
      rw [← hz1, ← hz2]
      exact hg a z (x a) (y a) (hxy a)
  simpa only [mem_univ, ↓reduceIte] using hstep univ

/-- **Hypergrid `[m] ^ n` line-sorting and binary-search distance bound**
([Dodis et al., Section 3.1–3.2, Lemmas 5 and
6][DodisGoldreichLehmanRaskhodnikovaRonSamorodnitsky1999];
[Ergün et al., Section 2.1.2, Theorem 9][ErgunKannanKumarRubinfeldViswanathan2000]). -/
theorem distMonotoneHypergrid_le_two_mul_sum_binSearchViol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Fin m) → Bool) :
    PosetMonotonicity.distMonotonePoset f ≤
      2 * ∑ i : ι, #{x : ι → Fin m | BinSearchViol (fun t => f (update x i t)) (x i)} := by
  have hex : ∀ s : Finset ι, ∃ g : (ι → Fin m) → Bool,
      (∀ i ∈ s, GridMonotoneAlong i g) ∧
      (∀ j : ι, gridBinSearchViolCount g j ≤ gridBinSearchViolCount f j) ∧
      hammingDist f g ≤ 2 * ∑ i ∈ s, gridBinSearchViolCount f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨f, by simp, fun _ => le_rfl, by simp⟩
    | insert a s has ih =>
      obtain ⟨g, hmg, hcg, hdg⟩ := ih
      have hpres := sortGridLine_preserves a (gridPotential a g) g le_rfl
      refine ⟨sortGridLine a g, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · intro x c d hcd
          simp only [sortGridLine, update_self, update_idem]
          exact monotone_sortLine (fun t => g (update x i t)) hcd
        · exact hpres.1 i (fun h => has (h ▸ hi)) (hmg i hi)
      · intro j
        rcases eq_or_ne j a with rfl | hja
        · have hzero : gridBinSearchViolCount (sortGridLine j g) j = 0 := by
            rw [gridBinSearchViolCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _
            unfold BinSearchViol
            push Not
            intro p _
            have hmono_line : Monotone (fun t => sortGridLine j g (update x j t)) := by
              intro c d hcd
              simp only [sortGridLine, update_self, update_idem]
              exact monotone_sortLine (fun t => g (update x j t)) hcd
            exact ⟨fun hlt => hmono_line hlt.le, fun hlt => hmono_line hlt.le⟩
          rw [hzero]
          exact Nat.zero_le _
        · exact (hpres.2 j hja).trans (hcg j)
      · rw [Finset.sum_insert has]
        calc hammingDist f (sortGridLine a g)
            ≤ hammingDist f g + hammingDist g (sortGridLine a g) := hammingDist_triangle _ _ _
          _ ≤ 2 * ∑ i ∈ s, gridBinSearchViolCount f i + 2 * gridBinSearchViolCount g a :=
              Nat.add_le_add hdg (hammingDist_sortGridLine_le a g)
          _ ≤ 2 * ∑ i ∈ s, gridBinSearchViolCount f i + 2 * gridBinSearchViolCount f a :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hcg a)) _
          _ = 2 * (gridBinSearchViolCount f a + ∑ i ∈ s, gridBinSearchViolCount f i) := by ring
  obtain ⟨g, hmg, _, hdg⟩ := hex univ
  have hg_mono : Monotone g := monotone_of_forall_gridMonotoneAlong fun i => hmg i (mem_univ i)
  exact (PosetMonotonicity.distMonotonePoset_le hg_mono).trans hdg

/-- One 2-query trial of the **hypergrid `[m] ^ n` binary-search monotonicity tester**. -/
@[expose] def hypergridMonoTest (ι : Type*) [DecidableEq ι] (m : ℕ) :
    PCP.LocalTest (ι → Fin m) (ι × (ι → Fin m) × Fin (Nat.clog 2 m)) (Fin 2) Bool where
  query := fun (i, x, step) =>
    match (binSearchPivots m (x i))[step.val]? with
    | some p => ![update x i (min (x i) p), update x i (max (x i) p)]
    | none => ![x, x]
  Accepts _ a := a 0 ≤ a 1

instance instDecidableAcceptsHypergridMonoTest (ι : Type*) [DecidableEq ι] (m : ℕ)
    (r : ι × (ι → Fin m) × Fin (Nat.clog 2 m)) (a : Fin 2 → Bool) :
    Decidable ((hypergridMonoTest ι m).Accepts r a) :=
  inferInstanceAs (Decidable (a 0 ≤ a 1))

open scoped Classical in
/-- Relative Hamming distance from `f : (ι → Fin m) → Bool` to monotone on `[m] ^ n`. -/
@[expose] noncomputable def relDistMonotoneGrid {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (f : (ι → Fin m) → Bool) : ℝ :=
  (PosetMonotonicity.distMonotonePoset f : ℝ) / (m : ℝ) ^ Fintype.card ι

private theorem sum_gridBinSearchViolCount_le_card_fail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hclog_pos : 0 < Nat.clog 2 m) (f : (ι → Fin m) → Bool) :
    ∑ i : ι, gridBinSearchViolCount f i ≤
      #{r : ι × (ι → Fin m) × Fin (Nat.clog 2 m) | ¬ (hypergridMonoTest ι m).Passes f r} := by
  classical
  have : Nonempty (Fin (Nat.clog 2 m)) := ⟨⟨0, hclog_pos⟩⟩
  let S : Finset (ι × (ι → Fin m)) :=
    univ.filter (fun p => BinSearchViol (fun t => f (update p.2 p.1 t)) (p.2 p.1))
  have hS_card : #S = ∑ i : ι, gridBinSearchViolCount f i := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gridBinSearchViolCount, Finset.card_filter]
  rw [← hS_card]
  have hex_step : ∀ p : ι × (ι → Fin m), p ∈ S →
      ∃ step : Fin (Nat.clog 2 m), ¬ (hypergridMonoTest ι m).Passes f (p.1, p.2, step) := by
    intro ⟨i, x⟩ hp
    obtain ⟨q, hq_mem, hq_viol⟩ := (mem_filter.1 hp).2
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.1 hq_mem
    have hidx_clog : idx < Nat.clog 2 m :=
      lt_of_lt_of_le hidx_lt (binSearchPivots_length_le (x i))
    refine ⟨⟨idx, hidx_clog⟩, ?_⟩
    change ¬ ((hypergridMonoTest ι m).Accepts (i, x, ⟨idx, hidx_clog⟩)
      (fun t => f ((hypergridMonoTest ι m).query (i, x, ⟨idx, hidx_clog⟩) t)))
    simp only [hypergridMonoTest, List.getElem?_eq_getElem hidx_lt]
    rcases hq_viol with ⟨hlt, hnotle⟩ | ⟨hlt, hnotle⟩
    · simp only [min_eq_left hlt.le, max_eq_right hlt.le]
      exact hnotle
    · simp only [min_eq_right hlt.le, max_eq_left hlt.le]
      exact hnotle
  choose! stepOf hstepOf using hex_step
  refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2, stepOf p)) ?_ ?_
  · intro p hp
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, hstepOf p (mem_coe.1 hp)⟩)
  · intro p _ q _ h
    obtain ⟨h1, h23⟩ := Prod.mk.inj h
    obtain ⟨h2, _⟩ := Prod.mk.inj h23
    exact Prod.ext h1 h2

private theorem one_sub_acceptProb_hypergridMonoTest_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {m : ℕ} (hm : 2 ≤ m) (hclog_pos : 0 < Nat.clog 2 m)
    {f : (ι → Fin m) → Bool} {ε : ℝ} (hε : ε ≤ relDistMonotoneGrid f) :
    ε / (2 * (Fintype.card ι : ℝ) * (Nat.clog 2 m : ℝ)) ≤
      1 - (hypergridMonoTest ι m).acceptProb f := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (Nat.clog 2 m)) := ⟨⟨0, hclog_pos⟩⟩
  have hdist_le : PosetMonotonicity.distMonotonePoset f ≤
      2 * #{r : ι × (ι → Fin m) × Fin (Nat.clog 2 m) |
        ¬ (hypergridMonoTest ι m).Passes f r} :=
    (distMonotoneHypergrid_le_two_mul_sum_binSearchViol f).trans
      (Nat.mul_le_mul_left 2 (sum_gridBinSearchViolCount_le_card_fail hclog_pos f))
  have hn_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ Fintype.card ι := by positivity
  have hL_pos : (0 : ℝ) < Nat.clog 2 m := by exact_mod_cast hclog_pos
  rw [PCP.LocalTest.one_sub_acceptProb, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast : (PosetMonotonicity.distMonotonePoset f : ℝ) ≤
      2 * (#{r : ι × (ι → Fin m) × Fin (Nat.clog 2 m) |
        ¬ (hypergridMonoTest ι m).Passes f r} : ℝ) := by exact_mod_cast hdist_le
  have hε_mul : ε * (m : ℝ) ^ Fintype.card ι ≤
      (PosetMonotonicity.distMonotonePoset f : ℝ) := (le_div_iff₀ hm_pos).1 hε
  have hfin : ε * ((Fintype.card ι : ℝ) * ((m : ℝ) ^ Fintype.card ι * (Nat.clog 2 m : ℝ))) ≤
      (#{r : ι × (ι → Fin m) × Fin (Nat.clog 2 m) |
        ¬ (hypergridMonoTest ι m).Passes f r} : ℝ) *
        (2 * (Fintype.card ι : ℝ) * (Nat.clog 2 m : ℝ)) := by
    calc ε * ((Fintype.card ι : ℝ) * ((m : ℝ) ^ Fintype.card ι * (Nat.clog 2 m : ℝ)))
        = (Fintype.card ι : ℝ) * (Nat.clog 2 m : ℝ) * (ε * (m : ℝ) ^ Fintype.card ι) := by ring
      _ ≤ (Fintype.card ι : ℝ) * (Nat.clog 2 m : ℝ) *
          (PosetMonotonicity.distMonotonePoset f : ℝ) := by gcongr
      _ ≤ (Fintype.card ι : ℝ) * (Nat.clog 2 m : ℝ) *
          (2 * (#{r : ι × (ι → Fin m) × Fin (Nat.clog 2 m) |
            ¬ (hypergridMonoTest ι m).Passes f r} : ℝ)) := by gcongr
      _ = (#{r : ι × (ι → Fin m) × Fin (Nat.clog 2 m) |
            ¬ (hypergridMonoTest ι m).Passes f r} : ℝ) *
          (2 * (Fintype.card ι : ℝ) * (Nat.clog 2 m : ℝ)) := by ring
  convert hfin using 3
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- **`O((n / ε) log m)` one-sided non-adaptive hypergrid monotonicity tester** (`2 ≤ m`;
[Dodis et al., Section 1, Theorem 2(1) and Section 3.2, Lemma
6][DodisGoldreichLehmanRaskhodnikovaRonSamorodnitsky1999], combined with
[Ergün et al., Section 2.1.2, Theorem 9][ErgunKannanKumarRubinfeldViswanathan2000]). -/
theorem hypergridMonoTest_complete_and_sound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m k : ℕ} (hm : 2 ≤ m) :
    (∀ g : (ι → Fin m) → Bool, Monotone g →
      ((hypergridMonoTest ι m).repeatAll k).acceptProb g = 1) ∧
    (∀ f : (ι → Fin m) → Bool, ∀ ε : ℝ, 0 < ε → ε ≤ relDistMonotoneGrid f →
      4 * (Fintype.card ι : ℝ) * (Nat.clog 2 m : ℝ) ≤ ε * (k : ℝ) →
      ((hypergridMonoTest ι m).repeatAll k).acceptProb f ≤ 1 / 3) := by
  have hclog_pos : 0 < Nat.clog 2 m := by nat_log
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (Nat.clog 2 m)) := ⟨⟨0, hclog_pos⟩⟩
  constructor
  · intro g hg
    rw [PCP.LocalTest.acceptProb_repeatAll]
    have h1 : (hypergridMonoTest ι m).acceptProb g = 1 := by
      rw [PCP.LocalTest.acceptProb_eq_one_iff]
      rintro ⟨i, x, step⟩
      change (hypergridMonoTest ι m).Accepts (i, x, step)
        (fun q => g ((hypergridMonoTest ι m).query (i, x, step) q))
      simp only [hypergridMonoTest]
      cases (binSearchPivots m (x i))[step.val]? with
      | none => exact le_rfl
      | some p => exact hg (update_le_update_iff'.2 min_le_max)
    rw [h1, one_pow]
  · intro f ε hε0 hε hk
    have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    have hL_pos : (0 : ℝ) < Nat.clog 2 m := Nat.cast_pos.2 hclog_pos
    have h2 : 2 ≤ (k : ℝ) * (ε / (2 * (Fintype.card ι : ℝ) * (Nat.clog 2 m : ℝ))) := by
      have hdiv : (2 : ℝ) ≤ ε * k / (2 * (Fintype.card ι : ℝ) * (Nat.clog 2 m : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith [show (k : ℝ) * (ε / (2 * (Fintype.card ι : ℝ) * (Nat.clog 2 m : ℝ))) =
        ε * k / (2 * (Fintype.card ι : ℝ) * (Nat.clog 2 m : ℝ)) by ring]
    exact BitString.acceptProb_repeatAll_le_one_third_of_reject_ge (hypergridMonoTest ι m) f
      (one_sub_acceptProb_hypergridMonoTest_ge hm hclog_pos hε) h2

end HypergridMonotonicity

end Cslib
