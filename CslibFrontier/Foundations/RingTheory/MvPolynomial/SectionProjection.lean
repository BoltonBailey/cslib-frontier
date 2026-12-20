/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.RingTheory.MvPolynomial.HyperplaneFiltration
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.RingTheory.MvPolynomial.AffineSectionDegree
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageHeight
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.UFD

/-!
# Equations for dependent projections of an affine section

Extend an independent subfamily of the chosen linear forms to a transcendence basis.
One extra form defines a hypersurface in these coordinates. Its equation divides a
relation using only the original forms, so it uses only those forms as well.

## Main results

* `Cslib.ForMathlib.MvPolynomial.exists_bounded_relation_on_linear_section` gives a nonzero relation
  of degree at most `(d ^ h) ^ 2` for dependent affine-linear forms on a reduced affine linear
  section.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Algebra Set Module

variable {k I B : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k B]

omit [IsDomain B] in
private theorem pull_relation_back {S J : Type*} [Nonempty S] (Y : J → B)
    (f : S → J) (hf : Function.Injective f) (P : MvPolynomial S k) (hP : P ≠ 0)
    (F : MvPolynomial J k) (hF : F ≠ 0) (hvan : aeval Y F = 0) (hdvd : F ∣ rename f P) :
    ∃ Q : MvPolynomial S k, Q ≠ 0 ∧ aeval (Y ∘ f) Q = 0 ∧ Q.totalDegree ≤ F.totalDegree := by
  classical
  have hP' := (map_ne_zero_iff _ (rename_injective _ hf)).mpr hP
  obtain ⟨G, hG⟩ := hdvd
  have hGn : G ≠ 0 := by rintro rfl; simp [hP'] at hG
  obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range F f hf (by
    intro j hj
    have hj' : j ∈ (rename f P).vars := by
      rw [hG, vars_def, degrees_mul_eq hF hGn, Multiset.mem_toFinset, Multiset.mem_add]
      exact Or.inl (by simpa [vars_def] using hj)
    exact (mem_vars_rename f P hj').imp fun _ h => h.2)
  refine ⟨Q, fun h => hF (by simp [← hQ, h]), (aeval_rename f Y Q).symm.trans (hQ ▸ hvan), ?_⟩
  have hr := totalDegree_rename_le (Function.invFun f) (rename f Q)
  rw [rename_rename, Function.leftInverse_invFun hf |>.comp_eq_id, rename_id] at hr
  simpa only [hQ, AlgHom.id_apply] using hr

private theorem principal_relation {J : Type*} (Y : J → B) (j : J)
    (hi : AlgebraicIndependent k (fun i : {i // i ≠ j} => Y i))
    (hdep : ¬ AlgebraicIndependent k Y) :
    ∃ F : MvPolynomial J k, F ≠ 0 ∧ aeval Y F = 0 ∧ ∀ P, aeval Y P = 0 → F ∣ P := by
  let p := RingHom.ker (aeval (R := k) Y).toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  have h₁ : p.height = 1 := by
    apply le_antisymm (height_ker_aeval_le_one_of_independent_compl Y j hi)
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact fun h => hdep (algebraicIndependent_iff_ker_eq_bot.mpr h)
  have : p.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h₁
  let F := Submodule.IsPrincipal.generator p
  refine ⟨F, fun h => p.ne_bot_of_height_eq_one h₁
    ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero p).mpr h),
    Submodule.IsPrincipal.generator_mem p,
    fun _ hP => (Submodule.IsPrincipal.mem_iff_generator_dvd p).mp hP⟩

private theorem relation_of_independent_tail [Finite I] {D r : ℕ} (x : I → B)
    (hg : adjoin k (range x) = ⊤) (y : Fin (r + 1) → B) (hy : ∀ i, y i ∈ evalFiltration k x 1)
    (hi : AlgebraicIndependent k (y ∘ Fin.succ)) (hdep : ¬ AlgebraicIndependent k y)
    (hbound : ∀ (b : ℕ), trdeg k B ≤ b → ∀ u : Fin (b + 1) → B,
      (∀ i, u i ∈ evalFiltration k x 1) → ∀ F : MvPolynomial (Fin (b + 1)) k, F ≠ 0 →
      (∀ P, aeval u P = 0 → F ∣ P) → F.totalDegree ≤ D) :
    ∃ Q : MvPolynomial (Fin (r + 1)) k, Q ≠ 0 ∧ aeval y Q = 0 ∧ Q.totalDegree ≤ D := by
  classical
  let s := range (y ∘ Fin.succ)
  let t := range x ∪ s
  have ht : adjoin k t = ⊤ := top_unique (hg ▸ adjoin_mono (Set.subset_union_left : range x ⊆ t))
  have : Algebra.IsAlgebraic (adjoin k t) B := by
    rw [ht]
    exact ⟨fun a => isAlgebraic_algebraMap (⟨a, trivial⟩ : (⊤ : Subalgebra k B))⟩
  obtain ⟨U, hsU, hUt, hU⟩ := exists_isTranscendenceBasis_between (R := k) s t
    Set.subset_union_right hi.to_subtype_range
  let _ := (((Set.finite_range x).union (Set.finite_range (y ∘ Fin.succ))).subset hUt).fintype
  let b := Fintype.card U
  let e := Fintype.equivFin U
  let v (i : Fin b) := (e.symm i).val
  let u : Fin (b + 1) → B := Fin.cons (y 0) v
  let l (i : Fin r) := e ⟨y i.succ, hsU ⟨i, rfl⟩⟩
  let f : Fin (r + 1) → Fin (b + 1) := Fin.cons 0 (Fin.succ ∘ l)
  have hl (i : Fin r) : v (l i) = y i.succ := congrArg Subtype.val (e.symm_apply_apply _)
  have hf : Function.Injective f := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero _ hi
    · apply Fin.succ_injective _ |>.comp
      intro i j hij
      exact hi.injective ((hl i).symm.trans ((congrArg v hij).trans (hl j)))
  have he : u ∘ f = y := by
    funext i
    exact Fin.cases (by simp [f, u]) (fun j => by simpa [f, u] using hl j) i
  have hind : AlgebraicIndependent k (fun j : {j : Fin (b + 1) // j ≠ 0} => u j) := by
    let g (i : {j : Fin (b + 1) // j ≠ 0}) := e.symm (i.val.pred i.prop)
    convert hU.1.comp g (fun i j h => Subtype.ext (by
      have hp := e.symm.injective h
      simpa only [Fin.succ_pred] using congrArg Fin.succ hp)) using 1
    funext i
    change u i.val = v (i.val.pred i.prop)
    exact (congrArg u (Fin.succ_pred i.val i.prop)).symm.trans
      (by dsimp only [u]; rw [Fin.cons_succ])
  have hud : ¬AlgebraicIndependent k u := fun h => hdep (he ▸ h.comp f hf)
  obtain ⟨F, hF, hv, hd⟩ := principal_relation u 0 hind hud
  have hW (i) : u i ∈ evalFiltration k x 1 := by
    refine Fin.cases (motive := fun i => u i ∈ evalFiltration k x 1) (by simpa [u] using hy 0) ?_ i
    intro j
    dsimp only [u]
    rw [Fin.cons_succ]
    rcases hUt (e.symm j).prop with ⟨l, hl⟩ | ⟨l, hl⟩
    · rw [show v j = x l from hl.symm]
      exact ⟨X l, (mem_restrictTotalDegree _ _ _).mpr (by simp), aeval_X _ _⟩
    · exact (show y l.succ = v j from hl) ▸ hy l.succ
  have hb : trdeg k B ≤ b := by rw [← hU.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  have hdeg := hbound b hb u hW F hF hd
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨P, hP, hne⟩ := hdep
  have hdiv : F ∣ rename f P := hd _ (by rw [aeval_rename, he]; exact hP)
  obtain ⟨Q, hQ, hvQ, hdegQ⟩ := pull_relation_back u f hf P hne F hF hv hdiv
  exact ⟨Q, hQ, he ▸ hvQ, hdegQ.trans hdeg⟩

/-- Bounded hypersurface equations for full-dimensional projections suffice to bound
a relation for every dependent finite family of affine linear forms. -/
private theorem exists_relation_of_projection_bounds [Finite I] {D r : ℕ} (x : I → B)
    (hg : adjoin k (range x) = ⊤)
    (hbound : ∀ (b : ℕ), trdeg k B ≤ b → ∀ u : Fin (b + 1) → B,
      (∀ i, u i ∈ evalFiltration k x 1) → ∀ F : MvPolynomial (Fin (b + 1)) k, F ≠ 0 →
      (∀ P, aeval u P = 0 → F ∣ P) → F.totalDegree ≤ D)
    (y : Fin r → B) (hy : ∀ i, y i ∈ evalFiltration k x 1) (hdep : ¬ AlgebraicIndependent k y) :
    ∃ Q : MvPolynomial (Fin r) k, Q ≠ 0 ∧ aeval y Q = 0 ∧ Q.totalDegree ≤ D := by
  classical
  induction r with
  | zero => exact (hdep algebraicIndependent_empty_type).elim
  | succ r ih =>
    by_cases h : AlgebraicIndependent k (y ∘ Fin.succ)
    · exact relation_of_independent_tail x hg y hy h hdep hbound
    obtain ⟨P, hp, hv, hd⟩ := ih (y ∘ Fin.succ) (fun i => hy i.succ) h
    exact ⟨rename Fin.succ P,
      (map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective r))).mpr hp,
      (aeval_rename Fin.succ y P).trans hv, (totalDegree_rename_le _ _).trans hd⟩

/-- Suppose `h` is at most the transcendence degree and the filtration ranks at degree
`N` are bounded by `(N * d + h).choose h`. Every dependent affine-linear projection on the
reduced locus of an affine linear section admits a nonzero relation of degree at most
`(d ^ h) ^ 2`. Each of at most `d ^ h` components contributes a factor of degree at most
`d ^ h`. -/
theorem exists_bounded_relation_on_linear_section {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] [Finite I] (x : I → A)
    (hg : adjoin k (range x) = ⊤) {h d : ℕ} (hh : h ≤ trdeg k A)
    (hroot : ∀ N, finrank k (evalFiltration k x N) ≤ (N * d + h).choose h)
    {T : Type*} (L : T → MvPolynomial I k) (hL : ∀ t, (L t).totalDegree ≤ 1)
    {r : ℕ} (y : Fin r → A) (hy : ∀ i, y i ∈ evalFiltration k x 1)
    (hdep : ¬AlgebraicIndependent k
      (Ideal.Quotient.mk (Ideal.span (range (aeval x ∘ L))).radical ∘ y)) :
    ∃ P : MvPolynomial (Fin r) k, P ≠ 0 ∧
      aeval (Ideal.Quotient.mk (Ideal.span (range (aeval x ∘ L))).radical ∘ y) P = 0 ∧
      P.totalDegree ≤ (d ^ h) ^ 2 := by
  classical
  let J := Ideal.span (range (aeval x ∘ L))
  let C := J.minimalPrimes
  have : Algebra.FiniteType k A := ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range x, hg⟩⟩
  let := Algebra.FiniteType.isNoetherianRing k A
  let _ := (Ideal.finite_minimalPrimes_of_isNoetherianRing A J).fintype
  let (q : C) := q.prop.isPrime
  let π (q : C) := Ideal.Quotient.mkₐ k q.val
  have hcomp (q : C) : ∃ P : MvPolynomial (Fin r) k, P ≠ 0 ∧
      aeval (π q ∘ y) P = 0 ∧ P.totalDegree ≤ d ^ h := by
    apply exists_relation_of_projection_bounds (π q ∘ x)
      (Cslib.ForMathlib.Ideal.Quotient.adjoin_range_mk_comp_eq_top x hg q.val) _ (π q ∘ y)
    · intro i
      rw [← map_evalFiltration]
      exact ⟨y i, hy i, rfl⟩
    · exact fun hi => hdep (AlgebraicIndependent.of_comp
        (Ideal.Quotient.factorₐ k (q.prop.isPrime.radical_le_iff.mpr q.prop.le)) hi)
    · intro b hb u hu F _ hd
      choose Z hZ hZu using hu
      have he : aeval (π q ∘ x) ∘ Z = u := funext hZu
      exact totalDegree_le_of_component_projection x hh hroot L hL (π q)
        (by change RingHom.ker (Ideal.Quotient.mk q.val) ∈ C; simp) hb Z
        (fun i => (mem_restrictTotalDegree _ _ _).mp (hZ i)) F (he ▸ hd)
  choose P hne hv hd using hcomp
  let F := ∏ q : C, P q
  have hvan : aeval y F ∈ J.radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro q hq
    let j : C := ⟨q, hq⟩
    have hx : Ideal.Quotient.mk q (aeval y (P j)) = 0 := (comp_aeval_apply y (π j) _).trans (hv j)
    rw [show aeval y F = ∏ i : C, aeval y (P i) from map_prod ..]
    exact q.prod_mem (Finset.mem_univ j) (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have hc : Fintype.card C ≤ d ^ h := by
    rw [Set.fintypeCard_eq_ncard]
    exact ncard_minimalPrimes_linear_section_le x hg hh hroot L hL
  refine ⟨F, Finset.prod_ne_zero_iff.mpr (fun q _ => hne q), ?_, ?_⟩
  · exact (comp_aeval_apply y (Ideal.Quotient.mkₐ k J.radical) F).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hvan)
  · refine (totalDegree_finsetProd_le_card_mul (s := Finset.univ) (f := P)
      (fun q _ => hd q)).trans ?_
    simpa only [Finset.card_univ, pow_two] using Nat.mul_le_mul_right (d ^ h) hc

end Cslib.ForMathlib.MvPolynomial
