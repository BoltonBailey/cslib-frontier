/-
Copyright (c) 2026 Vincent Palma, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.SumEqOne

/-!
# Algebraic pigeonhole systems

All four systems use variables `X (i, j)` for `m` pigeons and `n` holes. The common constraints
`algPHPConstraints` consist of a linear equation `1 - ∑ j, X (i, j) = 0` for each pigeon and
a collision equation `X (i, j) * X (i', j) = 0` for each hole and pair of pigeons `i < i'`.
Adding the Boolean axioms gives `algPHP`, following [Dawar et al., Definition
19][DawarGradelKullmannPago2025] with the sign of the linear equation reversed.

`algFPHPConstraints` extends the common constraints with the products of distinct entries in
each row. These are the three families in [Impagliazzo, Pudlák and Sgall, Definition 1.2 of
the ECCC preprint][ImpagliazzoPudlakSgall1999], with each unordered pair enumerated once.
`algFPHP` adds the Boolean axioms. A Boolean row with `k` occupied holes satisfies the linear
equation exactly when `(k : R) = 1`. In characteristic two this permits three occupied holes.
The functionality equations force at most one over a nontrivial ring.

`algOntoPHP` and `algOntoFPHP` also require each column to sum to one. On Boolean assignments
over a nontrivial ring, the hole collisions then force exactly one pigeon in each hole.
`algOntoFPHP` is the `onto-PHP` of [Beame and Riis, Definition 7.2][BeameRiis1998], with
the signs of the linear equations reversed, one collision per unordered pair, and explicit
Boolean axioms in place of the Boolean quotient. `algOntoPHP` omits the row collisions.
In every system the Boolean axioms occur once at the end of the input list.
-/

public section

namespace Cslib.Logic.PL.Algebraic

open MvPolynomial

/-- The pigeon equation sets the sum of row `i` equal to one in the coefficient ring. -/
@[expose] noncomputable def algPHPPigeonPoly {m n : ℕ} {R : Type*} [CommRing R] (i : Fin m) :
    MvPolynomial (Fin m × Fin n) R :=
  sumEqOnePoly Finset.univ (fun j => (i, j))

variable (m n : ℕ) (R : Type*) [CommRing R]

/-- The linear pigeon equations, one per row. -/
noncomputable def algPHPPigeonAxioms : List (MvPolynomial (Fin m × Fin n) R) :=
  (List.finRange m).map algPHPPigeonPoly

private noncomputable def collisionAxioms {V : Type*} (r k : ℕ) (v : Fin r → Fin k → V) :
    List (MvPolynomial V R) :=
  (List.finRange r).flatMap fun a => (List.finRange k).flatMap fun i =>
    ((List.finRange k).filter (i < ·)).map fun i' => X (v a i) * X (v a i')

/-- The hole collisions, one product for each pair of distinct pigeons in a column. -/
noncomputable def algPHPHoleAxioms : List (MvPolynomial (Fin m × Fin n) R) :=
  collisionAxioms R n m fun j i => (i, j)

/-- The functionality equations, one product for each pair of distinct holes in a row. -/
noncomputable def algPHPFunctionalityAxioms : List (MvPolynomial (Fin m × Fin n) R) :=
  collisionAxioms R m n Prod.mk

/-- The onto equations, one column sum equal to one for each hole. -/
@[expose] noncomputable def algPHPOntoAxioms : List (MvPolynomial (Fin m × Fin n) R) :=
  (List.finRange n).map fun j => sumEqOnePoly Finset.univ (fun i => (i, j))

/-- The linear pigeon equations and pairwise hole collisions of algebraic PHP. -/
@[expose] noncomputable def algPHPConstraints : List (MvPolynomial (Fin m × Fin n) R) :=
  algPHPPigeonAxioms m n R ++ algPHPHoleAxioms m n R

/-- The common PHP constraints followed by the functionality equations. -/
noncomputable def algFPHPConstraints : List (MvPolynomial (Fin m × Fin n) R) :=
  algPHPConstraints m n R ++ algPHPFunctionalityAxioms m n R

/-- Algebraic PHP with linear pigeon equations, hole collisions, and Boolean axioms. -/
@[expose] noncomputable def algPHP : List (MvPolynomial (Fin m × Fin n) R) :=
  algPHPConstraints m n R ++ boolAxioms (Fin m × Fin n) R

/-- Algebraic functional PHP with Boolean axioms for every cell. -/
noncomputable def algFPHP : List (MvPolynomial (Fin m × Fin n) R) :=
  algFPHPConstraints m n R ++ boolAxioms (Fin m × Fin n) R

/-- Algebraic PHP with an additional linear equation for each hole. -/
@[expose] noncomputable def algOntoPHP : List (MvPolynomial (Fin m × Fin n) R) :=
  algPHPConstraints m n R ++ algPHPOntoAxioms m n R ++ boolAxioms (Fin m × Fin n) R

/-- Algebraic functional PHP with an additional linear equation for each hole. -/
@[expose] noncomputable def algOntoFPHP : List (MvPolynomial (Fin m × Fin n) R) :=
  algFPHPConstraints m n R ++ algPHPOntoAxioms m n R ++ boolAxioms (Fin m × Fin n) R

variable {m n R}

/-- The functionality equations extend the list of common non-Boolean constraints. -/
theorem algFPHPConstraints_eq :
    algFPHPConstraints m n R = algPHPConstraints m n R ++ algPHPFunctionalityAxioms m n R := by
  rfl

/-- The full functional system appends the Boolean axioms to its constraints. -/
theorem algFPHP_eq_append_boolAxioms :
    algFPHP m n R = algFPHPConstraints m n R ++ boolAxioms (Fin m × Fin n) R := by
  rfl

/-- Every ordinary PHP axiom occurs in functional PHP, in the same relative order. -/
theorem algPHP_sublist_algFPHP : (algPHP m n R).Sublist (algFPHP m n R) :=
  (List.sublist_append_left (algPHPConstraints m n R)
    (algPHPFunctionalityAxioms m n R)).append_right _

/-- A pigeon axiom is the linear equation for some row. -/
theorem mem_algPHPPigeonAxioms {p : MvPolynomial (Fin m × Fin n) R} :
    p ∈ algPHPPigeonAxioms m n R ↔ ∃ i : Fin m, algPHPPigeonPoly i = p := by
  simp [algPHPPigeonAxioms]

private theorem mem_collisionAxioms {V : Type*} {r k : ℕ} (v : Fin r → Fin k → V)
    {p : MvPolynomial V R} :
    p ∈ collisionAxioms R r k v ↔ ∃ a i i', i < i' ∧ X (v a i) * X (v a i') = p := by
  simp [collisionAxioms]

/-- A hole collision is a product of distinct entries in a common column. -/
theorem mem_algPHPHoleAxioms {p : MvPolynomial (Fin m × Fin n) R} :
    p ∈ algPHPHoleAxioms m n R ↔
      ∃ i i' : Fin m, ∃ j : Fin n, i < i' ∧ X (i, j) * X (i', j) = p := by
  rw [algPHPHoleAxioms, mem_collisionAxioms]
  exact ⟨fun ⟨j, i, i', h⟩ => ⟨i, i', j, h⟩, fun ⟨i, i', j, h⟩ => ⟨j, i, i', h⟩⟩

/-- A functionality axiom is a product of distinct entries in a common row. -/
theorem mem_algPHPFunctionalityAxioms {p : MvPolynomial (Fin m × Fin n) R} :
    p ∈ algPHPFunctionalityAxioms m n R ↔
      ∃ i : Fin m, ∃ j j' : Fin n, j < j' ∧ X (i, j) * X (i, j') = p :=
  mem_collisionAxioms Prod.mk

/-- Every linear pigeon equation is an axiom of ordinary PHP. -/
theorem algPHPPigeonPoly_mem_algPHP (i : Fin m) :
    (algPHPPigeonPoly i : MvPolynomial (Fin m × Fin n) R) ∈ algPHP m n R :=
  List.mem_append_left _ (List.mem_append_left _ (mem_algPHPPigeonAxioms.2 ⟨i, rfl⟩))

/-- Two distinct pigeons give a hole collision in ordinary PHP, in either order. -/
theorem algPHPHoleAxiom_mem_algPHP {i i' : Fin m} (h : i ≠ i') (j : Fin n) :
    (X (i, j) * X (i', j) : MvPolynomial (Fin m × Fin n) R) ∈ algPHP m n R := by
  apply List.mem_append_left _ ∘ List.mem_append_right _ ∘ mem_algPHPHoleAxioms.2
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact ⟨i, i', j, hlt, rfl⟩
  · exact ⟨i', i, j, hlt, mul_comm _ _⟩

/-- Two distinct holes give a functionality axiom in functional PHP, in either order. -/
theorem algPHPFunctionalityAxiom_mem_algFPHP (i : Fin m) {j j' : Fin n} (h : j ≠ j') :
    (X (i, j) * X (i, j') : MvPolynomial (Fin m × Fin n) R) ∈ algFPHP m n R := by
  apply List.mem_append_left _ ∘ List.mem_append_right _ ∘ mem_algPHPFunctionalityAxioms.2
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact ⟨i, j, j', hlt, rfl⟩
  · exact ⟨i, j', j, hlt, mul_comm _ _⟩

/-- The non-Boolean axioms of functional PHP are the pigeon equations, the row
collisions, and the column collisions. -/
theorem mem_algFPHPConstraints {p : MvPolynomial (Fin m × Fin n) R} :
    p ∈ algFPHPConstraints m n R ↔
      (∃ i : Fin m, algPHPPigeonPoly i = p) ∨
      (∃ i : Fin m, ∃ j j' : Fin n, j < j' ∧ X (i, j) * X (i, j') = p) ∨
      (∃ i i' : Fin m, ∃ j : Fin n, i < i' ∧ X (i, j) * X (i', j) = p) := by
  simp only [algFPHPConstraints, algPHPConstraints, List.mem_append, mem_algPHPPigeonAxioms,
    mem_algPHPHoleAxioms, mem_algPHPFunctionalityAxioms, or_assoc]
  exact or_congr Iff.rfl or_comm

/-- The Boolean equation of each cell is an axiom of ordinary PHP. -/
theorem boolAxiom_mem_algPHP (v : Fin m × Fin n) :
    (boolAxiom v : MvPolynomial (Fin m × Fin n) R) ∈ algPHP m n R :=
  List.mem_append_right _ (boolAxiom_mem_boolAxioms v)

/-- Membership characterization for `algFPHP`. -/
theorem mem_algFPHP {p : MvPolynomial (Fin m × Fin n) R} :
    p ∈ algFPHP m n R ↔
      p ∈ algFPHPConstraints m n R ∨ ∃ v : Fin m × Fin n, boolAxiom v = p := by
  simp only [algFPHP, List.mem_append, mem_boolAxioms]

/-- Every pigeon axiom has total degree at most `1`. -/
theorem totalDegree_algPHPPigeonPoly_le (i : Fin m) :
    (algPHPPigeonPoly i : MvPolynomial (Fin m × Fin n) R).totalDegree ≤ 1 :=
  totalDegree_sumEqOnePoly_le Finset.univ (fun j => (i, j))

/-- With no holes (`n = 0`), every pigeon axiom equals `1`. -/
theorem algPHPPigeonPoly_zero (i : Fin m) :
    (algPHPPigeonPoly (n := 0) (R := R) i) = 1 := by
  simp [algPHPPigeonPoly]

private theorem coeff_X_mul_X {V : Type*} [DecidableEq V] (u v : V) (d : V →₀ ℕ) :
    (X u * X v : MvPolynomial V R).coeff d =
      if Finsupp.single u 1 + Finsupp.single v 1 = d then 1 else 0 := by
  have hm : (X u * X v : MvPolynomial V R) = monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 :=
    by simp only [X, monomial_mul_monomial, one_mul]
  rw [hm, coeff_monomial]
  exact if_congr eq_comm rfl rfl

private theorem coeff_zero_X_mul_X {V : Type*} (u v : V) :
    (X u * X v : MvPolynomial V R).coeff 0 = 0 := by
  classical
  rw [coeff_X_mul_X]
  refine ite_eq_right fun h => ?_
  have hv := Finsupp.ext_iff.1 h u
  simp only [add_apply, Finsupp.single_apply, ite_true, zero_apply] at hv
  omega

private theorem coeff_single_X_mul_X {V : Type*} (u v w : V) :
    (X u * X v : MvPolynomial V R).coeff (Finsupp.single w 1) = 0 := by
  classical
  rw [coeff_X_mul_X]
  refine ite_eq_right fun h => ?_
  have hdeg := congrArg (fun d : V →₀ ℕ => d.sum fun _ k => k) h
  simp [Finsupp.sum_add_index'] at hdeg

private theorem single_add_single_eq_iff {V : Type*} {a b c d : V} :
    (Finsupp.single a 1 + Finsupp.single b 1 : V →₀ ℕ) =
        Finsupp.single c 1 + Finsupp.single d 1 ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  refine ⟨fun h => ?_, fun h => h.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl)
    (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ add_comm _ _)⟩
  have ha := Finsupp.ext_iff.1 h a
  simp only [add_apply, Finsupp.single_apply, ite_true] at ha
  by_cases hac : a = c
  · subst hac
    exact Or.inl ⟨rfl, Finsupp.single_left_injective one_ne_zero (add_left_cancel h)⟩
  · have had : a = d := by
      by_contra had
      simp only [hac, had, ite_false, add_zero] at ha
      omega
    subst had
    rw [add_comm (Finsupp.single c 1)] at h
    exact Or.inr ⟨rfl, Finsupp.single_left_injective one_ne_zero (add_left_cancel h)⟩

private theorem X_mul_X_eq_iff {V : Type*} [Nontrivial R] {u₁ v₁ u₂ v₂ : V} :
    (X u₁ * X v₁ : MvPolynomial V R) = X u₂ * X v₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  classical
  refine ⟨fun heq => ?_, fun h => h.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl)
    (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ mul_comm _ _)⟩
  have hc := congrArg (fun f : MvPolynomial V R =>
    f.coeff (Finsupp.single u₁ 1 + Finsupp.single v₁ 1)) heq
  rw [coeff_X_mul_X, coeff_X_mul_X, ite_eq_left rfl] at hc
  by_contra hne
  have hneq : Finsupp.single u₂ 1 + Finsupp.single v₂ 1 ≠
      Finsupp.single u₁ 1 + Finsupp.single v₁ 1 :=
    fun hs => hne (single_add_single_eq_iff.1 hs.symm)
  rw [ite_eq_right hneq] at hc
  exact one_ne_zero hc

private theorem nodup_collisionAxioms {V : Type*} [Nontrivial R] {r k : ℕ}
    {v : Fin r → Fin k → V} (hv : Function.Injective (Function.uncurry v)) :
    (collisionAxioms R r k v).Nodup := by
  rw [collisionAxioms, List.nodup_flatMap]
  refine ⟨fun a _ => List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩, ?_⟩
  · refine ((List.nodup_finRange k).filter _).map_on fun i₁ _ i₂ _ heq => ?_
    rcases X_mul_X_eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact (Prod.mk.inj (hv h2)).2
    · exact (Prod.mk.inj (hv h2)).2.trans (Prod.mk.inj (hv h1)).2
  · exact (List.nodup_finRange k).imp fun {i₁ i₂} hne p hp₁ hp₂ => by
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        at hp₁ hp₂
      obtain ⟨j₁, hj₁, rfl⟩ := hp₁
      obtain ⟨j₂, hj₂, heq⟩ := hp₂
      rcases X_mul_X_eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hne (Prod.mk.inj (hv h1)).2.symm
      · have e1 : i₂ = j₁ := (Prod.mk.inj (hv h1)).2
        have e2 : j₂ = i₁ := (Prod.mk.inj (hv h2)).2
        omega
  · exact (List.nodup_finRange r).imp fun {a₁ a₂} hne p hp₁ hp₂ => by
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hp₁ hp₂
      obtain ⟨i₁, j₁, _, rfl⟩ := hp₁
      obtain ⟨i₂, j₂, _, heq⟩ := hp₂
      rcases X_mul_X_eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact hne (Prod.mk.inj (hv h1)).1.symm

private theorem coeff_zero_algPHPPigeonPoly (i : Fin m) :
    (algPHPPigeonPoly (n := n) (R := R) i).coeff 0 = 1 := by
  classical
  simp only [algPHPPigeonPoly, sumEqOnePoly, AddMonoidAlgebra.coeff_sub, sub_apply,
    AddMonoidAlgebra.coeff_one_zero, coeff_sum]
  have h0 : (∑ j : Fin n, (X (i, j) : MvPolynomial (Fin m × Fin n) R).coeff 0) = 0 :=
    Finset.sum_eq_zero fun j _ => coeff_zero_X (i, j)
  rw [h0, sub_zero]

private theorem coeff_single_algPHPPigeonPoly (i i' : Fin m) (j' : Fin n) :
    (algPHPPigeonPoly (n := n) (R := R) i).coeff (Finsupp.single (i', j') 1) =
      if i = i' then -1 else 0 := by
  classical
  simp only [algPHPPigeonPoly, sumEqOnePoly, AddMonoidAlgebra.coeff_sub, sub_apply,
    coeff_one, coeff_sum, coeff_X]
  have h1 : (Finsupp.single (i', j') 1 : Fin m × Fin n →₀ ℕ) ≠ 0 := by
    intro h
    have := Finsupp.ext_iff.1 h (i', j')
    simp at this
  rw [ite_eq_right h1, zero_sub]
  by_cases hi : i = i'
  · subst hi
    rw [ite_eq_left rfl, Finset.sum_eq_single j']
    · simp
    · intro j _ hjj'
      exact ite_eq_right fun h =>
        hjj' (Prod.mk.inj (Finsupp.single_left_injective one_ne_zero h.symm)).2
    · intro hj
      exact absurd (Finset.mem_univ j') hj
  · rw [ite_eq_right hi]
    have hsum : (∑ j : Fin n,
        if Finsupp.single (i', j') 1 = Finsupp.single (i, j) 1 then (1 : R) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ =>
        ite_eq_right fun h => hi (Prod.mk.inj (Finsupp.single_left_injective one_ne_zero h.symm)).1
    rw [hsum, neg_zero]

private theorem coeff_single_boolAxiom {V : Type*} [DecidableEq V] (w u : V) :
    (boolAxiom (R := R) w).coeff (Finsupp.single u 1) = if w = u then -1 else 0 := by
  simp only [boolAxiom, sq, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_single_X_mul_X,
    coeff_X, zero_sub]
  by_cases hwu : w = u
  · subst hwu
    simp
  · have hne : (Finsupp.single w 1 : V →₀ ℕ) ≠ Finsupp.single u 1 :=
      fun h => hwu (Finsupp.single_left_injective one_ne_zero h)
    simp [hwu, hne.symm]

private theorem algPHPPigeonPoly_ne_X_mul_X [Nontrivial R] (i : Fin m) (u v : Fin m × Fin n) :
    algPHPPigeonPoly (R := R) i ≠ X u * X v := fun heq => by
  have hc := congrArg (fun p : MvPolynomial (Fin m × Fin n) R => p.coeff 0) heq
  rw [coeff_zero_algPHPPigeonPoly, coeff_zero_X_mul_X] at hc
  exact one_ne_zero hc

private theorem X_mul_X_ne_boolAxiom [Nontrivial R] (u v w : Fin m × Fin n) :
    (X u * X v : MvPolynomial (Fin m × Fin n) R) ≠ boolAxiom w := fun heq => by
  classical
  have hc := congrArg (fun p : MvPolynomial (Fin m × Fin n) R =>
    p.coeff (Finsupp.single w 1)) heq
  rw [coeff_single_X_mul_X, coeff_single_boolAxiom, ite_eq_left rfl] at hc
  exact neg_ne_zero.2 one_ne_zero hc.symm

/-- Over any nontrivial commutative ring `R`, the axiom list `algFPHP m n R` is duplicate-free
whenever `0 < n` (at `n = 0`, every pigeon axiom equals `1`). -/
theorem nodup_algFPHP [Nontrivial R] (hn : 0 < n) : (algFPHP m n R).Nodup := by
  classical
  have hpig : (algPHPPigeonAxioms m n R).Nodup :=
    (List.nodup_finRange m).map fun i i' h => by
      have hc := congrArg (fun p : MvPolynomial (Fin m × Fin n) R =>
        p.coeff (Finsupp.single (i, ⟨0, hn⟩) 1)) h
      rw [coeff_single_algPHPPigeonPoly, coeff_single_algPHPPigeonPoly, ite_eq_left rfl] at hc
      by_contra hne
      rw [ite_eq_right (Ne.symm hne)] at hc
      exact neg_ne_zero.2 one_ne_zero hc
  have hhole : (algPHPHoleAxioms m n R).Nodup :=
    nodup_collisionAxioms fun _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  have hfunc : (algPHPFunctionalityAxioms m n R).Nodup :=
    nodup_collisionAxioms fun _ _ h => h
  have hbool : (boolAxioms (Fin m × Fin n) R).Nodup :=
    (Finset.nodup_toList _).map fun u v heq => by
      have hc := congrArg (fun p : MvPolynomial (Fin m × Fin n) R =>
        p.coeff (Finsupp.single u 1)) heq
      rw [coeff_single_boolAxiom, coeff_single_boolAxiom, ite_eq_left rfl] at hc
      by_contra huv
      rw [ite_eq_right (Ne.symm huv)] at hc
      exact neg_ne_zero.2 one_ne_zero hc
  rw [algFPHP_eq_append_boolAxioms, List.nodup_append]
  refine ⟨?_, hbool, fun a ha b hb => ?_⟩
  · rw [algFPHPConstraints_eq, algPHPConstraints, List.nodup_append]
    refine ⟨List.nodup_append.2 ⟨hpig, hhole, fun a ha b hb => ?_⟩, hfunc, fun a ha b hb => ?_⟩
    · obtain ⟨i, rfl⟩ := mem_algPHPPigeonAxioms.1 ha
      obtain ⟨i₁, i₂, j, _, rfl⟩ := mem_algPHPHoleAxioms.1 hb
      exact algPHPPigeonPoly_ne_X_mul_X i (i₁, j) (i₂, j)
    · obtain ⟨i, j₁, j₂, hj, rfl⟩ := mem_algPHPFunctionalityAxioms.1 hb
      rcases List.mem_append.1 ha with hp | hh
      · obtain ⟨i₀, rfl⟩ := mem_algPHPPigeonAxioms.1 hp
        exact algPHPPigeonPoly_ne_X_mul_X i₀ (i, j₁) (i, j₂)
      · obtain ⟨i₁, i₂, j, hi, rfl⟩ := mem_algPHPHoleAxioms.1 hh
        intro heq
        rcases X_mul_X_eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact hi.ne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  · obtain ⟨w, rfl⟩ := mem_boolAxioms.1 hb
    rcases mem_algFPHPConstraints.1 ha with ⟨i, rfl⟩ | ⟨i, j₁, j₂, _, rfl⟩ | ⟨i₁, i₂, j, _, rfl⟩
    · intro heq
      have hc := congrArg (fun p : MvPolynomial (Fin m × Fin n) R => p.coeff 0) heq
      have hcb : (boolAxiom (R := R) w).coeff 0 = 0 := by
        simp only [boolAxiom, sq, AddMonoidAlgebra.coeff_sub, sub_apply,
          coeff_zero_X_mul_X, coeff_zero_X, sub_self]
      rw [coeff_zero_algPHPPigeonPoly, hcb] at hc
      exact one_ne_zero hc
    · exact X_mul_X_ne_boolAxiom (i, j₁) (i, j₂) w
    · exact X_mul_X_ne_boolAxiom (i₁, j) (i₂, j) w

/-- Rewriting `IsBoolSolution` on `algFPHP` in terms of `algFPHPConstraints`. -/
theorem isBoolSolution_algFPHP_iff_constraints {m n : ℕ} {R : Type*} [CommRing R]
    (x : Fin m × Fin n → Bool) :
    IsBoolSolution (algFPHP m n R) x ↔ IsBoolSolution (algFPHPConstraints m n R) x :=
  isBoolSolution_append_boolAxioms (algFPHPConstraints m n R) x

open Cslib.BitString

/-- A Boolean solution of algebraic PHP has each row sum equal to one in `R`, and
the product of two distinct entries of a column vanishes. -/
theorem isBoolSolution_algPHP_iff (x : Fin m × Fin n → Bool) :
    IsBoolSolution (algPHP m n R) x ↔
      (∀ i, (∑ j : Fin n, bitPoint x (i, j) : R) = 1) ∧
        ∀ (i i' : Fin m) (j : Fin n), i < i' →
          (bitPoint x (i, j) : R) * bitPoint x (i', j) = 0 := by
  rw [algPHP, isBoolSolution_append_boolAxioms, algPHPConstraints]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i i' j hij => ?_⟩
    · have hp := h _ (List.mem_append_left _ (mem_algPHPPigeonAxioms.2 ⟨i, rfl⟩))
      symm
      simpa [algPHPPigeonPoly, sub_eq_zero] using hp
    · simpa using h _ (List.mem_append_right _ (mem_algPHPHoleAxioms.2 ⟨i, i', j, hij, rfl⟩))
  · rintro ⟨hrow, hcol⟩ p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, rfl⟩ := mem_algPHPPigeonAxioms.1 hp
      simp [algPHPPigeonPoly, hrow]
    · obtain ⟨i, i', j, hij, rfl⟩ := mem_algPHPHoleAxioms.1 hp
      simpa using hcol i i' j hij

private theorem isBoolSolution_onto (F : List (MvPolynomial (Fin m × Fin n) R))
    (x : Fin m × Fin n → Bool) :
    IsBoolSolution (F ++ algPHPOntoAxioms m n R ++ boolAxioms _ R) x ↔
      IsBoolSolution (F ++ boolAxioms _ R) x ∧ ∀ j, (∑ i : Fin m, bitPoint x (i, j) : R) = 1 := by
  rw [isBoolSolution_append_boolAxioms, isBoolSolution_append_boolAxioms]
  simp only [IsBoolSolution, List.mem_append, or_imp, forall_and]
  refine and_congr_right fun _ => ?_
  simpa [algPHPOntoAxioms, sub_eq_zero] using
    (forall_congr' fun j : Fin n => (eq_comm : (1 : R) = ∑ i, bitPoint x (i, j) ↔ _))

/-- Onto algebraic PHP additionally has all column sums equal to one in `R`. -/
theorem isBoolSolution_algOntoPHP_iff (x : Fin m × Fin n → Bool) :
    IsBoolSolution (algOntoPHP m n R) x ↔
      IsBoolSolution (algPHP m n R) x ∧ ∀ j, (∑ i : Fin m, bitPoint x (i, j) : R) = 1 :=
  isBoolSolution_onto _ x

/-- Onto algebraic functional PHP additionally has all column sums equal to one in `R`. -/
theorem isBoolSolution_algOntoFPHP_iff (x : Fin m × Fin n → Bool) :
    IsBoolSolution (algOntoFPHP m n R) x ↔
      IsBoolSolution (algFPHP m n R) x ∧ ∀ j, (∑ i : Fin m, bitPoint x (i, j) : R) = 1 := by
  simpa only [algOntoFPHP, algFPHP_eq_append_boolAxioms] using
    isBoolSolution_onto (algFPHPConstraints m n R) x

end Cslib.Logic.PL.Algebraic
