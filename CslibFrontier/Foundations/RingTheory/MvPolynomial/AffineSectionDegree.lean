/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.RingTheory.MvPolynomial.HyperplaneFiltration
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import CslibFrontier.Foundations.RingTheory.AffineComponentDimension
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ComponentFiltration
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageHypersurface
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Component bounds for arbitrary affine linear sections

Cut each irreducible component separately. A form vanishing on the whole component
retains it. A nonzero form drops the dimension by at most one and the separated
filtrations of its distinct components fit in the filtration on its zero locus.
A finite list of cuts suffices even when the given family is infinite.

## Main results

* `Cslib.ForMathlib.Ideal.Quotient.adjoin_range_mk_comp_eq_top` sends algebra generators to a
  quotient.
* `Cslib.ForMathlib.MvPolynomial.ncard_minimalPrimes_linear_section_le` bounds the number of
  components of the section.
* `Cslib.ForMathlib.MvPolynomial.totalDegree_le_of_component_projection` bounds the degree of any
  common divisor of the relations of a linear projection of one component.
-/

public section

open Algebra Module Set Finset

namespace Ideal

private theorem ncard_minimalPrimes_sup_le {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I J : Ideal A) [Fintype I.minimalPrimes] :
    (I ⊔ J).minimalPrimes.ncard ≤
      ∑ q : I.minimalPrimes, (J.map (Quotient.mk q.val)).minimalPrimes.ncard := by
  let U (q : I.minimalPrimes) :=
    Ideal.comap (Quotient.mk q.val) '' (J.map (Quotient.mk q.val)).minimalPrimes
  have hsub : (I ⊔ J).minimalPrimes ⊆ ⋃ q, U q := by
    intro p hp
    have := hp.isPrime
    obtain ⟨q, hq, hqp⟩ := exists_minimalPrimes_le (le_sup_left.trans hp.le : I ≤ p)
    apply Set.mem_iUnion.mpr
    refine ⟨⟨q, hq⟩, ?_⟩
    change p ∈ Ideal.comap _ '' _
    rw [← comap_minimalPrimes_eq_of_surjective Quotient.mk_surjective,
      comap_map_quotientMk]
    refine ⟨⟨hp.isPrime, sup_le hqp (le_sup_right.trans hp.le)⟩, ?_⟩
    exact fun a ha hap => hp.2 ⟨ha.1, sup_le (hq.le.trans (le_sup_left.trans ha.2))
      (le_sup_right.trans ha.2)⟩ hap
  have hfin (q : I.minimalPrimes) : (U q).Finite :=
    (finite_minimalPrimes_of_isNoetherianRing _ _).image _
  refine (Set.ncard_le_ncard hsub (Set.finite_iUnion hfin)).trans ?_
  have hu := Finset.set_ncard_biUnion_le (univ : Finset I.minimalPrimes) U
  simp only [Finset.mem_univ, iUnion_true] at hu
  exact hu.trans (sum_le_sum fun q _ => Set.ncard_image_le
    (finite_minimalPrimes_of_isNoetherianRing _ _))

end Ideal

/-- The images of algebra generators generate every quotient algebra. -/
theorem Cslib.ForMathlib.Ideal.Quotient.adjoin_range_mk_comp_eq_top {k I A : Type*} [CommSemiring k]
    [CommRing A] [Algebra k A] (x : I → A) (hg : adjoin k (range x) = ⊤) (J : Ideal A) :
    adjoin k (range (Ideal.Quotient.mk J ∘ x)) = ⊤ := by
  change adjoin k (range (Ideal.Quotient.mkₐ k J ∘ x)) = ⊤
  rw [Set.range_comp, ← AlgHom.map_adjoin, hg, Algebra.map_top, AlgHom.range_eq_top]
  exact Ideal.Quotient.mk_surjective

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial

variable {k I A : Type*} [Field k] [Finite I] [CommRing A] [Algebra k A]

private theorem filtered_mono (x : I → A) {a b : ℕ} (h : a ≤ b) :
    finrank k (evalFiltration k x a) ≤ finrank k (evalFiltration k x b) := by
  apply Submodule.finrank_mono
  apply Submodule.map_mono
  intro P hP
  exact (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hP).trans h)

private abbrev sectionIdeal (x : I → A) (ls : List (MvPolynomial I k)) :=
  Ideal.span (aeval x '' {P | P ∈ ls})

omit [Finite I] in
private theorem sectionIdeal_cons (x : I → A) (L : MvPolynomial I k)
    (ls : List (MvPolynomial I k)) :
    sectionIdeal x (L :: ls) = Ideal.span {aeval x L} ⊔ sectionIdeal x ls := by
  have h : {P | P ∈ L :: ls} = insert L {P | P ∈ ls} := by ext; simp
  simp only [sectionIdeal, h, ← Set.singleton_union, Set.image_union, Set.image_singleton,
    Ideal.span_union]

omit [Finite I] in
private theorem sectionIdeal_map (x : I → A) (ls : List (MvPolynomial I k)) (q : Ideal A) :
    (sectionIdeal x ls).map (Ideal.Quotient.mk q) = sectionIdeal (Ideal.Quotient.mk q ∘ x) ls := by
  rw [sectionIdeal, Ideal.map_span, Set.image_image]
  apply congrArg Ideal.span
  apply Set.image_congr
  intro P _
  exact comp_aeval_apply x (Ideal.Quotient.mkₐ k q) P

private theorem sum_children_le (x : I → A) (hg : adjoin k (range x) = ⊤)
    (J : Ideal A) [Fintype J.minimalPrimes] :
    ∃ C, ∀ N, ∑ q : J.minimalPrimes,
      finrank k (evalFiltration k (Ideal.Quotient.mk q.val ∘ x) N) ≤
      finrank k (evalFiltration k (Ideal.Quotient.mk J ∘ x) (N + C)) := by
  let (q : J.minimalPrimes) := q.prop.isPrime
  let z := Ideal.Quotient.mk J ∘ x
  let π (q : J.minimalPrimes) := Ideal.Quotient.factorₐ k q.prop.le
  have h (i j : J.minimalPrimes) (hn : i ≠ j) :
      ¬ RingHom.ker (π i).toRingHom ≤ RingHom.ker (π j).toRingHom := by
    intro hle
    have hij : i.val ≤ j.val := by
      intro a ha
      have hi : (Ideal.Quotient.mk J a) ∈ RingHom.ker (π i).toRingHom :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hle hi)
    exact hn (Subtype.ext (le_antisymm hij (j.prop.2 i.prop.1 hij)))
  exact sum_component_filtrations_le z
    (Cslib.ForMathlib.Ideal.Quotient.adjoin_range_mk_comp_eq_top x hg J) π h

private theorem recover_growth (F G : ℕ → ℕ) {e q b : ℕ}
    (hcut : ∀ N, G (N + 1) + F N ≤ F (N + 1))
    (hG : ∀ N, q * (N + (e - 1)).choose (e - 1) ≤ G (N + b)) :
    ∃ c, ∀ N, q * (N + e).choose e ≤ F (N + c) := by
  cases e with
  | zero =>
    refine ⟨b + 1, fun N => ?_⟩
    have h := hG (N + 1)
    have hi := (Nat.le_add_right _ _).trans (hcut (N + b))
    simp only [Nat.zero_sub, Nat.add_zero, Nat.choose_zero_right, Nat.mul_one] at h ⊢
    rw [Nat.add_right_comm N 1 b] at h
    simpa only [Nat.add_assoc] using h.trans hi
  | succ e =>
    exact ⟨_, lift_section_growth F G hcut (by simpa only [Nat.add_one_sub_one] using hG)⟩

private theorem dimension_after_one_cut {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {e : ℕ} (he : e ≤ trdeg k A) {u : A} {q : Ideal A}
    (hq : q ∈ (Ideal.span {u}).minimalPrimes) : (e - 1 : ℕ) ≤ trdeg k (A ⧸ q) := by
  let := hq.isPrime
  have hp : q ∈ (Ideal.span (range fun _ : Fin 1 => u)).minimalPrimes := by
    simpa only [Set.range_const] using hq
  have hd := Cslib.ForMathlib.Ideal.trdeg_le_component_trdeg_add k _ hp
  by_contra! h
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp (h.trans Cardinal.natCast_lt_aleph0)
  rw [hb] at hd h
  have : e ≤ b + 1 := by exact_mod_cast he.trans hd
  exact h.not_ge (by exact_mod_cast (show e - 1 ≤ b by omega))

private theorem section_growth (ls : List (MvPolynomial I k)) (hls : ∀ L ∈ ls, L.totalDegree ≤ 1)
    {A : Type*} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (x : I → A) (hg : adjoin k (range x) = ⊤) {e : ℕ} (he : e ≤ trdeg k A) :
    ∃ c, ∀ N, (sectionIdeal x ls).minimalPrimes.ncard * (N + e).choose e ≤
      finrank k (evalFiltration k x (N + c)) := by
  induction ls generalizing A e with
  | nil =>
    obtain ⟨f, hf⟩ := exists_independent_coordinates x hg he
    refine ⟨0, fun N => ?_⟩
    simpa [sectionIdeal, Ideal.minimalPrimes_eq_subsingleton_self] using
      choose_le_finrank_evalFiltration x f hf N
  | cons L ls ih =>
    have ht (P) (hP : P ∈ ls) := hls P (List.mem_cons_of_mem _ hP)
    by_cases hz : aeval x L = 0
    · simpa only [sectionIdeal_cons, hz, Ideal.span_singleton_zero, bot_sup_eq] using ih ht x hg he
    let := Algebra.FiniteType.isNoetherianRing k A
    let J := Ideal.span {aeval x L}
    let C := J.minimalPrimes
    let _ := (Ideal.finite_minimalPrimes_of_isNoetherianRing A J).fintype
    let (q : C) := q.prop.isPrime
    let y (q : C) := Ideal.Quotient.mk q.val ∘ x
    have hdim (q : C) : (e - 1 : ℕ) ≤ trdeg k (A ⧸ q.val) :=
      dimension_after_one_cut he q.prop
    choose c hc using fun q : C =>
      ih ht (y q) (Cslib.ForMathlib.Ideal.Quotient.adjoin_range_mk_comp_eq_top x hg _) (hdim q)
    let b := univ.sup c
    let num := (sectionIdeal x (L :: ls)).minimalPrimes.ncard
    have hsum : num ≤ ∑ q : C, (sectionIdeal (y q) ls).minimalPrimes.ncard := by
      simpa only [num, sectionIdeal_cons, sectionIdeal_map] using
        Ideal.ncard_minimalPrimes_sup_le J (sectionIdeal x ls)
    obtain ⟨a, ha⟩ := sum_children_le x hg J
    let G (N : ℕ) := finrank k (evalFiltration k (Ideal.Quotient.mk J ∘ x) N)
    let F (N : ℕ) := finrank k (evalFiltration k x N)
    have hG (N : ℕ) : num * (N + (e - 1)).choose (e - 1) ≤ G (N + (b + a)) := by
      rw [← Nat.add_assoc]
      apply le_trans _ (ha (N + b))
      refine (Nat.mul_le_mul_right _ hsum).trans ?_
      rw [sum_mul]
      apply sum_le_sum
      intro q _
      exact (hc q N).trans (filtered_mono (y q)
        (Nat.add_le_add_left (le_sup (Finset.mem_univ q)) N))
    have hcut (N : ℕ) : G (N + 1) + F N ≤ F (N + 1) :=
      finrank_section_add_le (Ideal.Quotient.mkₐ k J) x L (hls L List.mem_cons_self) N
        (fun _ _ _ _ h => mul_left_cancel₀ hz h)
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
    exact recover_growth F G hcut hG

private theorem component_weight_growth {B : Type*} [CommRing B] [Algebra k B]
    (ls : List (MvPolynomial I k)) (hls : ∀ L ∈ ls, L.totalDegree ≤ 1)
    {A : Type*} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (x : I → A) {e : ℕ} (he : e ≤ trdeg k A) (φ : A →ₐ[k] B)
    (hφ : RingHom.ker φ.toRingHom ∈ (sectionIdeal x ls).minimalPrimes) {w : ℕ}
    (hw : ∀ b : ℕ, b ≤ trdeg k B → ∃ s, ∀ N, w * (N + b).choose b ≤
      finrank k (evalFiltration k (φ ∘ x) (N + s))) :
    ∃ s, ∀ N, w * (N + e).choose e ≤ finrank k (evalFiltration k x (N + s)) := by
  induction ls generalizing A e with
  | nil =>
    have hker : RingHom.ker φ.toRingHom = ⊥ := by
      simpa [sectionIdeal, Ideal.minimalPrimes_eq_subsingleton_self] using hφ
    have hinj := (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mpr hker
    have hd := lift_trdeg_le_of_injective φ hinj
    obtain ⟨s, hs⟩ := hw e (Cardinal.natCast_le_lift_iff.mp
      ((Cardinal.natCast_le_lift_iff.mpr he).trans hd))
    exact ⟨s, fun N => (hs N).trans (finrank_evalFiltration_comp_le φ x _)⟩
  | cons L ls ih =>
    have ht (P) (hP : P ∈ ls) := hls P (List.mem_cons_of_mem _ hP)
    rw [sectionIdeal_cons] at hφ
    by_cases hz : aeval x L = 0
    · simp only [hz, Ideal.span_singleton_zero, bot_sup_eq] at hφ
      exact ih ht x he φ hφ hw
    let J := Ideal.span {aeval x L}
    have := hφ.isPrime
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hφ.le :
      J ≤ RingHom.ker φ.toRingHom)
    let := hq.isPrime
    let π := Ideal.Quotient.mkₐ k q
    let ψ := Ideal.Quotient.liftₐ q φ hqp
    have hk : RingHom.ker ψ.toRingHom ∈ (sectionIdeal (π ∘ x) ls).minimalPrimes := by
      have hc : (RingHom.ker ψ.toRingHom).comap (Ideal.Quotient.mk q) = RingHom.ker φ.toRingHom :=
        rfl
      have hs : RingHom.ker φ.toRingHom ∈ (q ⊔ sectionIdeal x ls).minimalPrimes :=
        ⟨⟨hφ.isPrime, sup_le hqp (le_sup_right.trans hφ.le)⟩,
          fun p hp hle => hφ.2 ⟨hp.1, sup_le (hq.le.trans (le_sup_left.trans hp.2))
            (le_sup_right.trans hp.2)⟩ hle⟩
      rw [← Ideal.comap_map_quotientMk q (sectionIdeal x ls),
        Ideal.comap_minimalPrimes_eq_of_surjective Ideal.Quotient.mk_surjective] at hs
      obtain ⟨p, hp, hp'⟩ := hs
      have heq := Ideal.comap_injective_of_surjective (Ideal.Quotient.mk q)
        Ideal.Quotient.mk_surjective (hp'.trans hc.symm)
      change RingHom.ker ψ.toRingHom ∈ (sectionIdeal (Ideal.Quotient.mk q ∘ x) ls).minimalPrimes
      simpa only [heq, sectionIdeal_map] using hp
    obtain ⟨b, hb⟩ := ih ht (π ∘ x) (dimension_after_one_cut he hq) ψ hk hw
    apply recover_growth (e := e) (b := b) (q := w) (fun N => finrank k (evalFiltration k x N))
      (fun N => finrank k (evalFiltration k (π ∘ x) N)) _ hb
    intro N
    exact finrank_section_add_le π x L (hls L List.mem_cons_self) N
      (fun _ _ _ _ h => mul_left_cancel₀ hz h)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (hq.le (Ideal.subset_span (Set.mem_singleton _))))

omit [Finite I] in
/-- Noetherianity reduces an arbitrary family of cuts to a finite list of the same forms. -/
private theorem exists_section_list [Algebra.FiniteType k A] (x : I → A) {T : Type*}
    (L : T → MvPolynomial I k) (hL : ∀ t, (L t).totalDegree ≤ 1) :
    ∃ ls : List (MvPolynomial I k), (∀ P ∈ ls, P.totalDegree ≤ 1) ∧
      Ideal.span (range (aeval x ∘ L)) = sectionIdeal x ls := by
  let := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨S, hS, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := A) (range (aeval x ∘ L))).mp (IsNoetherian.noetherian _)
  choose t ht using fun i : S => hS i.prop
  let ls := (univ : Finset S).toList.map (L ∘ t)
  refine ⟨ls, ?_, ?_⟩
  · intro P hP
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
    exact hL _
  · have hs : {P | P ∈ ls} = range (L ∘ t) := by ext; simp [ls]
    have heq : (aeval x ∘ L) ∘ t = (Subtype.val : S → A) := funext ht
    rw [sectionIdeal, hs, ← Set.range_comp, ← Function.comp_assoc, heq, Subtype.range_coe]
    exact he

/-- Every affine linear section of an h-dimensional domain with degree filtration bounded
by that of a degree-d parametrization has at most d^h components, even when some cuts
contain entire components. -/
theorem ncard_minimalPrimes_linear_section_le [IsDomain A]
    (x : I → A) (hg : adjoin k (range x) = ⊤) {h d : ℕ} (hh : h ≤ trdeg k A)
    (hroot : ∀ N, finrank k (evalFiltration k x N) ≤ (N * d + h).choose h)
    {T : Type*} (L : T → MvPolynomial I k) (hL : ∀ t, (L t).totalDegree ≤ 1) :
    (Ideal.span (range (aeval x ∘ L))).minimalPrimes.ncard ≤ d ^ h := by
  have : Algebra.FiniteType k A := ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range x, hg⟩⟩
  obtain ⟨ls, hls, he⟩ := exists_section_list x L hL
  rw [he]
  obtain ⟨c, hc⟩ := section_growth ls hls x hg hh
  apply le_pow_of_shifted_choose_bound h d _ (c * d)
  intro N
  simpa only [Nat.add_mul, Nat.add_assoc] using (hc N).trans (hroot (N + c))

/-- A lower bound on the leading coefficient of the filtered functions on any one
component of a linear section is also bounded by the degree of the parametrization. -/
private theorem component_weight_le_of_linear_section {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A]
    (x : I → A) {h d w : ℕ} (hh : h ≤ trdeg k A)
    (hroot : ∀ N, finrank k (evalFiltration k x N) ≤ (N * d + h).choose h)
    {T : Type*} (L : T → MvPolynomial I k) (hL : ∀ t, (L t).totalDegree ≤ 1)
    (φ : A →ₐ[k] B)
    (hφ : RingHom.ker φ.toRingHom ∈ (Ideal.span (range (aeval x ∘ L))).minimalPrimes)
    (hw : ∀ b : ℕ, b ≤ trdeg k B → ∃ s, ∀ N, w * (N + b).choose b ≤
      finrank k (evalFiltration k (φ ∘ x) (N + s))) : w ≤ d ^ h := by
  obtain ⟨ls, hls, he⟩ := exists_section_list x L hL
  rw [he] at hφ
  obtain ⟨s, hs⟩ := component_weight_growth ls hls x hh φ hφ hw
  exact le_pow_of_shifted_choose_bound h d w (s * d) (fun N => by
    simpa only [Nat.add_mul, Nat.add_assoc] using (hs N).trans (hroot (N + s)))

/-- Any common divisor of the relations of a linear projection of a component of a
linear section has degree at most the original parametrization bound. The number of
projected coordinates must exceed the transcendence degree of the target algebra. -/
theorem totalDegree_le_of_component_projection {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A]
    (x : I → A) {h d b : ℕ} (hh : h ≤ trdeg k A)
    (hroot : ∀ N, finrank k (evalFiltration k x N) ≤ (N * d + h).choose h)
    {T : Type*} (L : T → MvPolynomial I k) (hL : ∀ t, (L t).totalDegree ≤ 1)
    (φ : A →ₐ[k] B)
    (hφ : RingHom.ker φ.toRingHom ∈ (Ideal.span (range (aeval x ∘ L))).minimalPrimes)
    (hb : trdeg k B ≤ b) (Y : Fin (b + 1) → MvPolynomial I k) (hY : ∀ i, (Y i).totalDegree ≤ 1)
    (F : MvPolynomial (Fin (b + 1)) k)
    (hrel : ∀ P, aeval (aeval (φ ∘ x) ∘ Y) P = 0 → F ∣ P) : F.totalDegree ≤ d ^ h := by
  apply component_weight_le_of_linear_section x hh hroot L hL φ hφ
  intro e he
  have heb : e ≤ b := by exact_mod_cast he.trans hb
  refine ⟨F.totalDegree, fun N => ?_⟩
  let V := restrictTotalDegree (Fin (b + 1)) k (N + F.totalDegree)
  let W := evalFiltration k (φ ∘ x) (N + F.totalDegree)
  let g := (aeval (aeval (φ ∘ x) ∘ Y)).toLinearMap.comp V.subtype
  have hg (P : V) : g P ∈ W := by
    refine ⟨aeval Y P.val, (mem_restrictTotalDegree _ _ _).mpr ?_, ?_⟩
    · simpa only [Nat.mul_one] using (totalDegree_aeval_le_mul hY P.val).trans
        (Nat.mul_le_mul_right 1 ((mem_restrictTotalDegree _ _ _).mp P.prop))
    · exact comp_aeval_apply Y (aeval (φ ∘ x)) P.val
  have hq := degree_mul_choose_le_finrank_of_dvd_ker F (g.codRestrict W hg)
    (fun P h => hrel _ (congrArg Subtype.val h))
  apply (Nat.mul_le_mul_left _ _).trans hq
  simpa only [Nat.choose_symm_add] using
    Nat.choose_le_choose N (Nat.add_le_add_left heb N)

end Cslib.ForMathlib.MvPolynomial
