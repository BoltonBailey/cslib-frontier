/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial.Buchberger

/-!
# Reduced Gröbner Bases and Lexicographic Elimination

Pure-algebraic (`assert_not_exists Real`, `assert_not_exists Complex`) development of unique
reduced Gröbner bases (`∃!`) and the lexicographic elimination theorem over arbitrary fields.

## Main definitions

* `Cslib.RingTheory.BuchbergerGroebner.IsReducedGroebnerBasis`: reduced Gröbner basis predicate.

## Main results

* `Cslib.RingTheory.BuchbergerGroebner.existsUnique_reducedGroebnerBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.lex_elimination_groebnerBasis`.

## References

* B. Buchberger (1976); W. Trinks (1978), *Über B. Buchbergers Verfahren, Systeme algebraischer
  Gleichungen zu lösen*, J. Number Theory 10, 475–488.
* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer,
  2015 (Ch. 2 §7; Ch. 3 §1 Theorem 2).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.BuchbergerGroebner

open scoped BigOperators MonomialOrder

universe u

/-! ### 1. Unique reduced Gröbner bases (`∃!`) -/

/-- `R` is a reduced Gröbner basis of `I` if it is a monic Gröbner basis in which no monomial in
the support of any `g ∈ R` is divisible by `ord.degree h` for any `h ∈ R` with `h ≠ g`. -/
@[expose] def IsReducedGroebnerBasis {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (R : Finset (MvPolynomial (Fin n) K)) : Prop :=
  IsGroebnerBasis ord I R ∧
    (∀ g ∈ R, ord.Monic g) ∧
    ∀ g ∈ R, ∀ h ∈ R, h ≠ g → ∀ α ∈ g.support, ¬ ord.degree h ≤ α

section ReducedHelpers
variable {n : ℕ} {K : Type u} [Field K]

private lemma reducedElem_spec (ord : MonomialOrder (Fin n))
    {I : Ideal (MvPolynomial (Fin n) K)} {G₀ : Finset (MvPolynomial (Fin n) K)}
    (hG₀ : IsGroebnerBasis ord I G₀) {α : Fin n →₀ ℕ} (hαM : α ∈ leadMonoideal ord I) :
    let p := MvPolynomial.monomial α (1 : K) -
      groebnerNormalForm ord hG₀ (MvPolynomial.monomial α 1)
    p ∈ I ∧ p ≠ 0 ∧ ord.degree p = α ∧ ord.Monic p ∧
      ∀ β ∈ p.support, β = α ∨ β ∉ leadMonoideal ord I := by
  intro p
  let r := groebnerNormalForm ord hG₀ (MvPolynomial.monomial α (1 : K))
  have hnf := groebnerNormalForm_spec ord hG₀ (MvPolynomial.monomial α (1 : K))
  have hrem := (isNormalRem_iff_not_mem_leadMonoideal hG₀ r).mp hnf.right
  have hm_deg : ord.degree (MvPolynomial.monomial α (1 : K)) = α := by
    classical
    rw [ord.degree_monomial, ite_eq_right one_ne_zero]
  have hdeg_monic : ord.degree p = α ∧ ord.Monic p := by
    by_cases hr0 : r = 0
    · change ord.degree (MvPolynomial.monomial α (1 : K) - r) = α ∧
        ord.Monic (MvPolynomial.monomial α (1 : K) - r)
      rw [hr0, sub_zero]
      exact ⟨hm_deg, ord.monic_monomial_one⟩
    · have hlt : ord.degree r ≺[ord] ord.degree (MvPolynomial.monomial α (1 : K)) := by
        rw [hm_deg]
        by_contra hge
        have hr_notM : ord.degree r ∉ leadMonoideal ord I := hrem _ (ord.degree_mem_support hr0)
        have hne : α ≠ ord.degree r := fun heq => hr_notM (heq ▸ hαM)
        have hlt' : ord.degree (MvPolynomial.monomial α (1 : K)) ≺[ord] ord.degree (-r) := by
          rw [hm_deg, ord.degree_neg]
          exact lt_of_le_of_ne (not_lt.mp hge) (ord.toSyn.injective.ne hne)
        have hp_ne : p ≠ 0 := fun hp0 =>
          hne (hm_deg.symm.trans (congrArg ord.degree (sub_eq_zero.mp hp0)))
        have hp_deg : ord.degree p = ord.degree r := by
          change ord.degree (MvPolynomial.monomial α (1 : K) - r) = ord.degree r
          rw [sub_eq_add_neg, ord.degree_add_eq_right_of_lt hlt', ord.degree_neg]
        exact hr_notM ⟨p, hnf.left, hp_ne, hp_deg⟩
      change ord.degree (MvPolynomial.monomial α (1 : K) - r) = α ∧
        ord.leadingCoeff (MvPolynomial.monomial α (1 : K) - r) = 1
      rw [ord.degree_sub_of_lt hlt, ord.leadingCoeff_sub_of_lt hlt, hm_deg,
        ord.leadingCoeff_monomial]
      exact ⟨rfl, rfl⟩
  refine ⟨hnf.left, hdeg_monic.right.ne_zero, hdeg_monic.left, hdeg_monic.right, fun β hβ => ?_⟩
  by_cases hβα : β = α
  · exact Or.inl hβα
  · right
    have hcoeff : (MvPolynomial.monomial α (1 : K) - r).coeff β ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hβ
    rw [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_monomial,
      ite_eq_right hβα, zero_sub, neg_ne_zero] at hcoeff
    exact hrem β (MvPolynomial.mem_support_iff.mpr hcoeff)

private lemma reducedGroebnerBasis_degrees_and_elems (ord : MonomialOrder (Fin n))
    {I : Ideal (MvPolynomial (Fin n) K)} {G₀ R : Finset (MvPolynomial (Fin n) K)}
    (hG₀ : IsGroebnerBasis ord I G₀) (hR : IsReducedGroebnerBasis ord I R) :
    ((R.image ord.degree : Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) ⊆ leadMonoideal ord I ∧
      (∀ α ∈ R.image ord.degree, ∀ β ∈ R.image ord.degree, α ≤ β → α = β) ∧
      upperClosure ((R.image ord.degree : Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) =
        upperClosure (leadMonoideal ord I) ∧
      ∀ g ∈ R, g = MvPolynomial.monomial (ord.degree g) (1 : K) -
        groebnerNormalForm ord hG₀ (MvPolynomial.monomial (ord.degree g) 1) := by
  obtain ⟨hRgb, hRmonic, hRred⟩ := hR
  refine ⟨fun α hα => ?_, fun α hα β hβ hle => ?_, SetLike.ext fun γ => ?_, fun g hgR => ?_⟩
  · obtain ⟨g, hgR, rfl⟩ := Finset.mem_image.mp hα
    exact ⟨g, hRgb.left hgR, hRgb.right.left g hgR, rfl⟩
  · obtain ⟨g, hgR, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨h, hhR, rfl⟩ := Finset.mem_image.mp hβ
    exact by_contra fun hne => hRred h hhR g hgR (fun heq => hne (congrArg ord.degree heq))
      (ord.degree h) (ord.degree_mem_support (hRgb.right.left h hhR)) hle
  · simp only [mem_upperClosure, Finset.mem_coe, Finset.mem_image]
    refine ⟨fun ⟨_, ⟨g, hgR, hdg⟩, hαγ⟩ =>
        ⟨ord.degree g, ⟨g, hRgb.left hgR, hRgb.right.left g hgR, rfl⟩, hdg ▸ hαγ⟩,
      fun ⟨_, ⟨f, hfI, hf0, hdf⟩, hαγ⟩ => ?_⟩
    obtain ⟨g, hgR, hle⟩ := hRgb.right.right f hfI hf0
    exact ⟨ord.degree g, ⟨g, hgR, rfl⟩, hle.trans (hdf ▸ hαγ)⟩
  · let r' := MvPolynomial.monomial (ord.degree g) (1 : K) - g
    have hr'_rem : IsNormalRem ord G₀ r' := by
      rw [isNormalRem_iff_not_mem_leadMonoideal hG₀]
      intro γ hγ ⟨f, hfI, hf0, hdegf⟩
      have hγc : (MvPolynomial.monomial (ord.degree g) (1 : K) - g).coeff γ ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hγ
      have hγα : γ ≠ ord.degree g := fun heq => hγc (by
        rw [heq, AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_monomial, ite_eq_left rfl,
          (hRmonic g hgR).coeff_degree, sub_self])
      have hgγ : γ ∈ g.support := by
        rw [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_monomial,
          ite_eq_right hγα, zero_sub, neg_ne_zero] at hγc
        exact MvPolynomial.mem_support_iff.mpr hγc
      obtain ⟨h, hhR, hle⟩ := hRgb.right.right f hfI hf0
      by_cases hhg : h = g
      · exact (ord.le_degree hgγ).not_gt
          (ord.toSyn_strictMono (lt_of_le_of_ne (hdegf ▸ hhg ▸ hle) (Ne.symm hγα)))
      · exact hRred g hgR h hhR hhg γ hgγ (hdegf ▸ hle)
    have hmv_r' : MvPolynomial.monomial (ord.degree g) (1 : K) - r' ∈ I :=
      (sub_sub_cancel (MvPolynomial.monomial (ord.degree g) (1 : K)) g).symm ▸ hRgb.left hgR
    rw [groebnerNormalForm_eq_of_spec ord hG₀ hmv_r' hr'_rem]
    exact (sub_sub_cancel (MvPolynomial.monomial (ord.degree g) (1 : K)) g).symm

end ReducedHelpers

/-- B. Buchberger's (1976) unique reduced Gröbner basis theorem (`∃!`): every ideal `I` of
`MvPolynomial (Fin n) K` admits a unique finite reduced Gröbner basis with respect to `ord`
(`∅` for `⊥`, `{1}` for `⊤`). -/
theorem existsUnique_reducedGroebnerBasis {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    ∃! R : Finset (MvPolynomial (Fin n) K), IsReducedGroebnerBasis ord I R := by
  let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
  obtain ⟨G₀, hG₀⟩ := (exists_isGroebnerBasis_and_span ord I).left
  obtain ⟨B, ⟨hBM, hBanti, hBgen⟩, hBuniq⟩ :=
    dickson_existsUnique_minimal_basis (leadMonoideal ord I)
  let mkElem : (Fin n →₀ ℕ) → MvPolynomial (Fin n) K := fun α =>
    MvPolynomial.monomial α (1 : K) - groebnerNormalForm ord hG₀ (MvPolynomial.monomial α 1)
  refine ⟨B.image mkElem, ⟨?_, ?_, ?_⟩, fun R hR => ?_⟩
  · exact isGroebnerBasis_of_image_gen ord hBgen mkElem fun α hαB =>
      let ⟨hI, hne, hdeg, _, _⟩ := reducedElem_spec ord hG₀ (hBM hαB)
      ⟨hI, hne, hdeg⟩
  · intro g hg
    obtain ⟨α, hαB, rfl⟩ := Finset.mem_image.mp hg
    exact (reducedElem_spec ord hG₀ (hBM hαB)).right.right.right.left
  · intro g hg h hh hne γ hγ hle
    obtain ⟨α, hαB, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨β, hβB, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨_, _, hdegβ, _, _⟩ := reducedElem_spec ord hG₀ (hBM hβB)
    obtain ⟨_, _, _, _, hsuppα⟩ := reducedElem_spec ord hG₀ (hBM hαB)
    rw [hdegβ] at hle
    rcases hsuppα γ hγ with hγα | hnotM
    · exact hne (congrArg mkElem (hBanti β hβB α hαB (hγα ▸ hle)))
    · exact hnotM (isUpperSet_leadMonoideal ord I hle (hBM hβB))
  · obtain ⟨hsub, hanti, hgen, hReq⟩ := reducedGroebnerBasis_degrees_and_elems ord hG₀ hR
    have hB'eq : R.image ord.degree = B := hBuniq _ ⟨hsub, hanti, hgen⟩
    ext g
    rw [Finset.mem_image]
    refine ⟨fun hgR => ⟨ord.degree g, hB'eq ▸ Finset.mem_image_of_mem _ hgR, (hReq g hgR).symm⟩,
      fun ⟨α, hαB, hmk⟩ => ?_⟩
    obtain ⟨g', hg'R, hdg'⟩ := Finset.mem_image.mp (hB'eq.symm ▸ hαB)
    rw [← hmk, ← hdg']
    dsimp only [mkElem]
    rwa [← hReq g' hg'R]

/-! ### 2. Lexicographic elimination theorem -/

section ElimHelpers
variable {k m : ℕ} {K : Type u} [Field K]

private noncomputable def liftFinsupp (α : Fin m →₀ ℕ) : Fin (k + m) →₀ ℕ :=
  α.mapDomain (Fin.natAdd k)

private lemma liftFinsupp_castAdd (α : Fin m →₀ ℕ) (i : Fin k) :
    liftFinsupp (k := k) α (Fin.castAdd m i) = 0 :=
  Finsupp.mapDomain_of_notMem_range α (Fin.castAdd m i) fun ⟨j, hj⟩ =>
    Nat.lt_irrefl k (lt_of_le_of_lt (Nat.le_add_right k j.val)
      (show (Fin.natAdd k j).val < k from congrArg Fin.val hj ▸ i.isLt))

private lemma liftFinsupp_natAdd (α : Fin m →₀ ℕ) (j : Fin m) :
    liftFinsupp (k := k) α (Fin.natAdd k j) = α j :=
  Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective m k) α j

private lemma liftFinsupp_lex_lt_iff (α β : Fin m →₀ ℕ) :
    liftFinsupp (k := k) α ≺[MonomialOrder.lex] liftFinsupp (k := k) β ↔
      α ≺[MonomialOrder.lex] β := by
  simp only [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff, ofLex_toLex]
  constructor
  · rintro ⟨t, hprev, hlt⟩
    refine Fin.addCases (fun i _ hlt' => ?_) (fun j hprev' hlt' => ?_) t hprev hlt
    · simp only [liftFinsupp_castAdd, lt_self_iff_false] at hlt'
    · refine ⟨j, fun j' hj' => ?_, by simpa only [liftFinsupp_natAdd] using hlt'⟩
      simpa only [liftFinsupp_natAdd] using
        hprev' (Fin.natAdd k j') (Fin.lt_def.mpr (Nat.add_lt_add_left hj' k))
  · rintro ⟨j, hprev, hlt⟩
    refine ⟨Fin.natAdd k j, fun t ht => Fin.addCases (fun _ _ => by simp only [liftFinsupp_castAdd])
      (fun j' ht' => by
        simpa only [liftFinsupp_natAdd] using
          hprev j' (Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left ht')))
      t ht, by simpa only [liftFinsupp_natAdd] using hlt⟩

private lemma coeff_rename_natAdd_lift (p : MvPolynomial (Fin m) K) (α : Fin m →₀ ℕ) :
    (MvPolynomial.rename (Fin.natAdd k) p).coeff (liftFinsupp (k := k) α) = p.coeff α :=
  MvPolynomial.coeff_rename_mapDomain (Fin.natAdd k) (Fin.natAdd_injective m k) p α

private lemma degree_rename_natAdd (p : MvPolynomial (Fin m) K) :
    MonomialOrder.lex.degree (MvPolynomial.rename (Fin.natAdd k) p) =
      liftFinsupp (k := k) (MonomialOrder.lex.degree p) ∧
    MonomialOrder.lex.leadingCoeff (MvPolynomial.rename (Fin.natAdd k) p) =
      MonomialOrder.lex.leadingCoeff p := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [map_zero, MonomialOrder.degree_zero, MonomialOrder.leadingCoeff_zero,
      liftFinsupp, Finsupp.mapDomain_zero, and_self]
  · have hle_all : MonomialOrder.lex.degree (MvPolynomial.rename (Fin.natAdd k) p) ≼[
        MonomialOrder.lex] liftFinsupp (k := k) (MonomialOrder.lex.degree p) := by
      rw [MonomialOrder.degree_le_iff]
      intro β hβ
      have hβ0 : ∀ i : Fin k, β (Fin.castAdd m i) = 0 := by
        by_contra hne
        push Not at hne
        obtain ⟨i, hi⟩ := hne
        exact MvPolynomial.mem_support_iff.mp hβ (MvPolynomial.coeff_rename_eq_zero _ p β
          fun α hα => False.elim (hi (hα ▸ liftFinsupp_castAdd α i)))
      let α : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => β (Fin.natAdd k j)
      have hβ_eq : β = liftFinsupp (k := k) α := Finsupp.ext fun t =>
        Fin.addCases (fun i => by rw [liftFinsupp_castAdd, hβ0 i])
          (fun j => (liftFinsupp_natAdd α j).symm) t
      rw [hβ_eq] at hβ ⊢
      have hα_supp : α ∈ p.support := MvPolynomial.mem_support_iff.mpr
        (coeff_rename_natAdd_lift p α ▸ MvPolynomial.mem_support_iff.mp hβ)
      exact (MonomialOrder.lex.le_degree hα_supp).eq_or_lt.elim
        (fun heq => by rw [MonomialOrder.lex.toSyn.injective heq])
        (fun hlt => le_of_lt ((liftFinsupp_lex_lt_iff α _).mpr hlt))
    have hdeg_eq : MonomialOrder.lex.degree (MvPolynomial.rename (Fin.natAdd k) p) =
        liftFinsupp (k := k) (MonomialOrder.lex.degree p) :=
      MonomialOrder.lex.toSyn.injective (le_antisymm hle_all (MonomialOrder.lex.le_degree
        (MvPolynomial.mem_support_iff.mpr (coeff_rename_natAdd_lift p _ ▸
          MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hp0))))
    refine ⟨hdeg_eq, ?_⟩
    rw [MonomialOrder.leadingCoeff, hdeg_eq, coeff_rename_natAdd_lift]
    rfl

private lemma support_zero_of_degree_castAdd_zero {g : MvPolynomial (Fin (k + m)) K}
    (h0 : ∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0)
    {β : Fin (k + m) →₀ ℕ} (hβ : β ∈ g.support) (i : Fin k) : β (Fin.castAdd m i) = 0 := by
  by_contra hne
  let S : Finset (Fin k) := Finset.univ.filter fun j => β (Fin.castAdd m j) ≠ 0
  have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
  let i₀ := S.min' hSne
  have hlt : MonomialOrder.lex.degree g ≺[MonomialOrder.lex] β := by
    rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨Fin.castAdd m i₀, fun t ht => ?_, ?_⟩
    · let j : Fin k := ⟨t.val, Nat.lt_trans ht i₀.isLt⟩
      change MonomialOrder.lex.degree g (Fin.castAdd m j) = β (Fin.castAdd m j)
      rw [h0 j]
      by_contra hβj
      exact (Finset.min'_le S j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, fun h => hβj h.symm⟩)).not_gt ht
    · change MonomialOrder.lex.degree g (Fin.castAdd m i₀) < β (Fin.castAdd m i₀)
      rw [h0 i₀]
      exact Nat.pos_of_ne_zero (Finset.mem_filter.mp (Finset.min'_mem S hSne)).right
  exact (MonomialOrder.lex.le_degree hβ).not_gt hlt

private noncomputable def pullElimPoly (g : MvPolynomial (Fin (k + m)) K) :
    MvPolynomial (Fin m) K :=
  ∑ β ∈ g.support, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun j : Fin m => β (Fin.natAdd k j)) (g.coeff β)

private lemma rename_pullElimPoly {g : MvPolynomial (Fin (k + m)) K}
    (h0 : ∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0) :
    MvPolynomial.rename (Fin.natAdd k) (pullElimPoly g) = g := by
  dsimp only [pullElimPoly]
  rw [map_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [MvPolynomial.rename_monomial]
  refine congrArg (fun d => MvPolynomial.monomial d (g.coeff β)) (Finsupp.ext fun t => ?_)
  exact Fin.addCases
    (fun i => (liftFinsupp_castAdd _ i).trans (support_zero_of_degree_castAdd_zero h0 hβ i).symm)
    (fun j => liftFinsupp_natAdd _ j) t

end ElimHelpers

/-- Lexicographic elimination theorem (Trinks 1978; Cox–Little–O'Shea, Ch. 3 §1 Theorem 2): under
the embedding `MvPolynomial.rename (Fin.natAdd k)` of the last `m` variables into `Fin (k + m)`,
pulling back any `MonomialOrder.lex` Gröbner basis (resp. reduced Gröbner basis) `G` of `I` yields
a `MonomialOrder.lex` Gröbner basis (resp. the unique reduced Gröbner basis) of the `k`-th
elimination ideal `I.comap (MvPolynomial.rename (Fin.natAdd k))`. -/
theorem lex_elimination_groebnerBasis {k m : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin (k + m)) K))
    {G : Finset (MvPolynomial (Fin (k + m)) K)}
    (hG : IsGroebnerBasis MonomialOrder.lex I G) :
    let emb : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin (k + m)) K :=
      MvPolynomial.rename (Fin.natAdd k)
    ∃ G_elim : Finset (MvPolynomial (Fin m) K),
      (∀ p : MvPolynomial (Fin m) K, p ∈ G_elim ↔ emb p ∈ G) ∧
      (∀ g ∈ G, (∃ p ∈ G_elim, emb p = g) ↔
        ∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0) ∧
      IsGroebnerBasis MonomialOrder.lex (Ideal.comap emb.toRingHom I) G_elim ∧
      (IsReducedGroebnerBasis MonomialOrder.lex I G →
        IsReducedGroebnerBasis MonomialOrder.lex (Ideal.comap emb.toRingHom I) G_elim) := by
  intro emb
  let : DecidableEq (MvPolynomial (Fin m) K) := Classical.decEq _
  let : DecidablePred (fun g : MvPolynomial (Fin (k + m)) K =>
      ∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0) := Classical.decPred _
  let G_elim : Finset (MvPolynomial (Fin m) K) :=
    (G.filter fun g => ∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0).image
      (pullElimPoly (k := k))
  have hemb_inj : Function.Injective emb :=
    MvPolynomial.rename_injective (Fin.natAdd k) (Fin.natAdd_injective m k)
  have hmem_iff : ∀ p : MvPolynomial (Fin m) K, p ∈ G_elim ↔ emb p ∈ G := fun p => by
    rw [Finset.mem_image]
    refine ⟨fun ⟨g, hgsub, hpg⟩ => ?_, fun hpG =>
      ⟨emb p, Finset.mem_filter.mpr ⟨hpG, fun i => by
        rw [(degree_rename_natAdd p).left, liftFinsupp_castAdd]⟩,
        hemb_inj (rename_pullElimPoly fun i => by
          rw [(degree_rename_natAdd p).left, liftFinsupp_castAdd])⟩⟩
    obtain ⟨hgG, hg0⟩ := Finset.mem_filter.mp hgsub
    exact hpg ▸ (rename_pullElimPoly hg0).symm ▸ hgG
  have hgb_elim : IsGroebnerBasis MonomialOrder.lex (Ideal.comap emb.toRingHom I) G_elim := by
    refine ⟨fun p hp => hG.left ((hmem_iff p).mp hp),
      fun p hp hp0 => hG.right.left (emb p) ((hmem_iff p).mp hp) (hp0 ▸ map_zero emb),
      fun f hfI hf0 => ?_⟩
    obtain ⟨g, hgG, hle⟩ := hG.right.right (emb f) hfI fun h0 =>
      hf0 (hemb_inj (h0.trans (map_zero emb).symm))
    rw [(degree_rename_natAdd f).left] at hle
    have hg0 : ∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0 := fun i =>
      Nat.le_zero.mp (by simpa only [liftFinsupp_castAdd] using hle (Fin.castAdd m i))
    have hp_eq : emb (pullElimPoly (k := k) g) = g := rename_pullElimPoly hg0
    refine ⟨pullElimPoly (k := k) g, (hmem_iff _).mpr (hp_eq.symm ▸ hgG),
      (Finsupp.mapDomain_le_mapDomain_iff_le (Fin.natAdd_injective m k) _ _).mp ?_⟩
    rw [← hp_eq, (degree_rename_natAdd _).left] at hle
    exact hle
  refine ⟨G_elim, hmem_iff, fun g hgG => ⟨?_, fun h0 =>
      ⟨pullElimPoly (k := k) g, (hmem_iff _).mpr ((rename_pullElimPoly h0).symm ▸ hgG),
        rename_pullElimPoly h0⟩⟩, hgb_elim, ?_⟩
  · rintro ⟨p, _, rfl⟩ i
    rw [(degree_rename_natAdd p).left, liftFinsupp_castAdd]
  · rintro ⟨_, hGmonic, hGred⟩
    refine ⟨hgb_elim, fun p hp => ?_, fun p hp q hq hqp α hα hle => ?_⟩
    · rw [MonomialOrder.Monic, ← (degree_rename_natAdd p).right]
      exact hGmonic (emb p) ((hmem_iff p).mp hp)
    · exact hGred (emb p) ((hmem_iff p).mp hp) (emb q) ((hmem_iff q).mp hq) (hemb_inj.ne hqp)
        (liftFinsupp (k := k) α)
        (MvPolynomial.mem_support_iff.mpr (coeff_rename_natAdd_lift p α ▸
          MvPolynomial.mem_support_iff.mp hα))
        ((degree_rename_natAdd q).left ▸
          (Finsupp.mapDomain_le_mapDomain_iff_le (Fin.natAdd_injective m k) _ _).mpr hle)

end Cslib.RingTheory.BuchbergerGroebner
