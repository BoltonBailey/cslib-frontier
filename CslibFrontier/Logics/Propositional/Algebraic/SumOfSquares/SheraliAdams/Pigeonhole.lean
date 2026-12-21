/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Basic
public import CslibFrontier.Logics.Propositional.Pigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Pigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Decomp
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Dantchev–Martin–Rhodes `Ω(n)` pigeonhole lower bound and SoS separation

Proves that `PHP^m_n` requires static Sherali–Adams degree at least `n`
(`SheraliAdams.le_of_refutableInDegree_pigeonhole`,
`SheraliAdams.not_refutableInDegree_pigeonhole_sub_one`) over every strictly ordered commutative
ring (`ℤ` included) [Dantchev, Martin and Rhodes][DantchevMartinRhodes2009], gives a matching
degree-`(n + 1)` refutation for `m > n` (`SheraliAdams.refutableInDegree_add_one_pigeonhole`),
and combines this with `SOS.Psatz.refutableInDegree_two_pigeonhole` for an unconditional
degree-`2` Positivstellensatz versus degree-`n` Sherali–Adams separation
(`SheraliAdams.separation_sos_two_vs_sheraliAdams_pigeonhole`).

## Main results

* `Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_pigeonhole_sub_one`,
  `Cslib.Logic.PL.SheraliAdams.le_of_refutableInDegree_pigeonhole`: unconditional `n ≤ d`
  Sherali–Adams degree lower bound on `PHP^m_n`.
* `Cslib.Logic.PL.SheraliAdams.refutableInDegree_add_one_pigeonhole`: matching degree-`(n + 1)`
  refutation for `n < m`.
* `Cslib.Logic.PL.SheraliAdams.separation_sos_two_vs_sheraliAdams_pigeonhole`: degree-`2` SoS
  versus degree-`n` Sherali–Adams separation on `PHP^{n+1}_n`.

## References

* [S. Dantchev, B. Martin, M. Rhodes, *Tight rank lower bounds for the Sherali–Adams proof
  system*][DantchevMartinRhodes2009]
* [N. Fleming, P. K. Kothari, T. Pitassi, *Semialgebraic Proofs and Efficient Algorithm
  Design*][FlemingKothariPitassi2019]
* [D. Grigoriev, E. A. Hirsch, D. V. Pasechnik, *Complexity of semialgebraic proofs*]
  [GrigorievHirschPasechnik2002]
-/

public section

namespace Cslib.Logic.PL.SheraliAdams

open MvPolynomial Finset SOS.Psatz CNF

section PigeonholeLowerBound

variable {R : Type*} [CommRing R]

/-- A finite set of pigeon–hole pairs is a partial matching if no pigeon maps to two holes and no
hole receives two pigeons. -/
private abbrev IsPartialMatching {m n : ℕ} (S : Finset (Fin m × Fin n)) : Prop :=
  (∀ i j₁ j₂, (i, j₁) ∈ S → (i, j₂) ∈ S → j₁ = j₂) ∧
    (∀ i₁ i₂ j, (i₁, j) ∈ S → (i₂, j) ∈ S → i₁ = i₂)

private theorem partialMatching_exists {m n : ℕ} {S : Finset (Fin m × Fin n)}
    {i : Fin m} (hi : i ∈ S.image Prod.fst) : ∃ j : Fin n, (i, j) ∈ S :=
  let ⟨⟨_, j⟩, hp, h⟩ := mem_image.1 hi
  ⟨j, h ▸ hp⟩

private noncomputable def partialMatchingExtEquiv {m n : ℕ} {P : Finset (Fin m)}
    {S : Finset (Fin m × Fin n)} (hPM : IsPartialMatching S) (hSP : ∀ p ∈ S, p.1 ∈ P) :
    { π : ↥P ↪ Fin n // ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2 } ≃
      (↥(P \ S.image Prod.fst) ↪ ↥(Finset.univ \ S.image Prod.snd)) where
  toFun := fun ⟨π, hπ⟩ =>
    ⟨fun i => ⟨π ⟨i.val, (mem_sdiff.1 i.property).1⟩, mem_sdiff.2 ⟨mem_univ _, fun hH =>
        let ⟨⟨i', j'⟩, hp', hj'⟩ := mem_image.1 hH
        (mem_sdiff.1 i.property).2 <|
          (Subtype.ext_iff.1 (π.injective (hj'.symm.trans (hπ _ hp').symm))).symm ▸
            mem_image.2 ⟨(i', j'), hp', rfl⟩⟩⟩,
      fun _ _ hEq => Subtype.ext <| congrArg (Subtype.val : ↥P → Fin m) <|
        π.injective (Subtype.ext_iff.1 hEq)⟩
  invFun g :=
    ⟨⟨fun i => if hi : i.val ∈ S.image Prod.fst then
          Classical.choose (partialMatching_exists hi)
        else (g ⟨i.val, mem_sdiff.2 ⟨i.property, hi⟩⟩).val,
      fun i₁ i₂ hEq => by
        have hdisj (a : ↥P) (ha : a.val ∈ S.image Prod.fst) (b : ↥P)
            (hb : b.val ∉ S.image Prod.fst)
            (h : Classical.choose (partialMatching_exists ha) =
              (g ⟨b.val, mem_sdiff.2 ⟨b.property, hb⟩⟩).val) : False :=
          (mem_sdiff.1 (g ⟨b.val, mem_sdiff.2 ⟨b.property, hb⟩⟩).property).2
            (h ▸ mem_image.2 ⟨⟨a.val, _⟩, Classical.choose_spec (partialMatching_exists ha), rfl⟩)
        dsimp only at hEq
        split_ifs at hEq with h₁ h₂ h₂
        · exact Subtype.ext (hPM.2 _ _ _ (Classical.choose_spec (partialMatching_exists h₁))
            (hEq ▸ Classical.choose_spec (partialMatching_exists h₂)))
        · exact absurd hEq (hdisj i₁ h₁ i₂ h₂)
        · exact absurd hEq.symm (hdisj i₂ h₂ i₁ h₁)
        · exact Subtype.ext (congrArg (Subtype.val : ↥(P \ S.image Prod.fst) → Fin m)
            (g.injective (Subtype.ext hEq)))⟩,
      fun p hp => by
        have hmem : p.1 ∈ S.image Prod.fst := mem_image.2 ⟨p, hp, rfl⟩
        change (if hi : p.1 ∈ S.image Prod.fst then
          Classical.choose (partialMatching_exists hi) else _) = p.2
        simpa only [hmem, ↓reduceDIte] using
          hPM.1 p.1 _ p.2 (Classical.choose_spec (partialMatching_exists hmem)) hp⟩
  left_inv := fun ⟨π, hπ⟩ => Subtype.ext <| Function.Embedding.ext fun i => by
    change (if hi : i.val ∈ S.image Prod.fst then
      Classical.choose (partialMatching_exists hi) else π i) = π i
    split_ifs with hi
    · exact (hπ _ (Classical.choose_spec (partialMatching_exists hi))).symm
    · rfl
  right_inv g := Function.Embedding.ext fun i => Subtype.ext <| by
    change (if hi : i.val ∈ S.image Prod.fst then Classical.choose (partialMatching_exists hi)
      else (g ⟨i.val, mem_sdiff.2 ⟨(mem_sdiff.1 i.property).1, hi⟩⟩).val) = (g i).val
    simp only [(mem_sdiff.1 i.property).2, ↓reduceDIte]

private theorem card_partialMatching_extensions {m n : ℕ} (P : Finset (Fin m))
    (hPn : #P ≤ n) (S : Finset (Fin m × Fin n)) (hSP : ∀ p ∈ S, p.1 ∈ P) :
    ((n - #P).factorial) *
        #(Finset.univ.filter fun π : ↥P ↪ Fin n => ∀ p, (hp : p ∈ S) → π ⟨p.1, hSP p hp⟩ = p.2) =
      if IsPartialMatching S then (n - #S).factorial else 0 := by
  classical
  split_ifs with hPM
  · have hPS : S.image Prod.fst ⊆ P := image_subset_iff.2 hSP
    have h1 : #(S.image Prod.fst) = #S := card_image_of_injOn fun _ h₁ _ h₂ h =>
      Prod.ext h (hPM.1 _ _ _ h₁ (h ▸ h₂))
    have h2 : #(S.image Prod.snd) = #S := card_image_of_injOn fun _ h₁ _ h₂ h =>
      Prod.ext (hPM.2 _ _ _ h₁ (h ▸ h₂)) h
    rw [← Fintype.card_subtype, Fintype.card_congr (partialMatchingExtEquiv hPM hSP),
      Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      show #(P \ S.image Prod.fst) = #P - #S by finset_card,
      show #(univ \ S.image Prod.snd) = n - #S by finset_card,
      show n - #P = (n - #S) - (#P - #S) by finset_card]
    exact Nat.factorial_mul_descFactorial (Nat.sub_le_sub_right hPn #S)
  · rw [filter_eq_empty_iff.2 fun π _ hc => hPM
      ⟨fun _ _ _ h₁ h₂ => (hc _ h₁).symm.trans (hc _ h₂),
       fun _ _ _ h₁ h₂ => congrArg Subtype.val (π.injective ((hc _ h₁).trans (hc _ h₂).symm))⟩,
      card_empty, mul_zero]

private def embAssign {m n : ℕ} (P : Finset (Fin m)) (π : ↥P ↪ Fin n) (e : Fin m × Fin n) : Bool :=
  if h : e.1 ∈ P then decide (π ⟨e.1, h⟩ = e.2) else false

private noncomputable abbrev evalOfPhpEmb {m n : ℕ} (P : Finset (Fin m)) (π : ↥P ↪ Fin n) :
    MvPolynomial (Fin m × Fin n) R →+* R :=
  eval fun e => ((embAssign P π e).toInt : R)

private noncomputable def phpDmrMap (m n : ℕ) : MvPolynomial (Fin m × Fin n) R →ₗ[R] R :=
  PseudoExpectation.multilinearMomentMap fun S =>
    if IsPartialMatching S then ((n - #S).factorial : R) else 0

private theorem phpDmrMap_eval_sum {m n : ℕ} (P : Finset (Fin m)) (hPn : #P ≤ n)
    (p : MvPolynomial (Fin m × Fin n) R) (hp : ∀ e ∈ p.vars, e.1 ∈ P) :
    ((n - #P).factorial : R) * ∑ π : ↥P ↪ Fin n, evalOfPhpEmb P π p =
      phpDmrMap (R := R) m n p := by
  classical
  rw [p.as_sum]
  simp only [map_sum]
  rw [Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun α hα => ?_
  have hα' : ∀ e ∈ α.support, e.1 ∈ P := fun e he => hp e (support_subset_vars_of_mem_support hα he)
  have hprod (π : ↥P ↪ Fin n) : (∏ e ∈ α.support, ((embAssign P π e).toInt : R) ^ α e) =
      if ∀ e, (he : e ∈ α.support) → π ⟨e.1, hα' e he⟩ = e.2 then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun e he => by simp [embAssign, hα' e he, h e he]
    · obtain ⟨e, he, hne⟩ : ∃ e, ∃ he : e ∈ α.support, π ⟨e.1, hα' e he⟩ ≠ e.2 := by
        simpa only [not_forall, Classical.not_imp] using h
      exact prod_eq_zero he (by simp [embAssign, hα' e he, hne, Finsupp.mem_support_iff.1 he])
  have hcnt := congrArg (Nat.cast (R := R)) (card_partialMatching_extensions P hPn α.support hα')
  push_cast at hcnt
  simp only [phpDmrMap, PseudoExpectation.multilinearMomentMap_monomial, evalOfPhpEmb,
    eval_monomial, Finsupp.prod, hprod, mul_ite, mul_one, mul_zero, sum_ite, sum_const_zero,
    add_zero, sum_const, nsmul_eq_mul, ← mul_assoc, hcnt]
  split_ifs <;> ring

private theorem phpDmrMap_junta_mul_nonneg_of_eval [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} {pos neg : Finset (Fin m × Fin n)} {f : MvPolynomial (Fin m × Fin n) R}
    (Q : Finset (Fin m)) (hQn : #(Q ∪ (pos ∪ neg).image Prod.fst) ≤ n)
    (hfvars : ∀ e ∈ f.vars, e.1 ∈ Q)
    (heval : ∀ π : ↥(Q ∪ (pos ∪ neg).image Prod.fst) ↪ Fin n, 0 ≤ evalOfPhpEmb _ π f) :
    0 ≤ phpDmrMap (R := R) m n (juntaPoly pos neg * f) := by
  classical
  let P := Q ∪ (pos ∪ neg).image Prod.fst
  have hj : (juntaPoly (R := R) pos neg).vars ⊆ pos ∪ neg := by
    rw [juntaPoly_def]
    exact (vars_mul _ _).trans (union_subset_union
      ((vars_prod _).trans (biUnion_subset.2 fun v hv => by simp [vars_X, hv]))
      ((vars_prod _).trans (biUnion_subset.2 fun w hw =>
        (vars_sub_subset _).trans (by simp [vars_one, vars_X, hw]))))
  rw [← phpDmrMap_eval_sum P hQn _ fun e he => (mem_union.1 (vars_mul _ f he)).elim
    (fun h => mem_union_right Q (mem_image_of_mem _ (hj h)))
    (fun h => mem_union_left _ (hfvars e h))]
  exact mul_nonneg (Nat.cast_nonneg _) <| sum_nonneg fun π _ =>
    map_mul (evalOfPhpEmb (R := R) P π) _ _ ▸
      mul_nonneg (eval_juntaPoly_toInt_nonneg pos neg (embAssign P π)) (heval π)

private theorem phpDmrMap_junta_mul_clause_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} {pos neg : Finset (Fin m × Fin n)} {c : Clause (Fin m × Fin n)}
    (Q : Finset (Fin m)) (hQn : #(Q ∪ (pos ∪ neg).image Prod.fst) ≤ n)
    (hcv : ∀ l ∈ c, l.1.1 ∈ Q)
    (heval : ∀ π : ↥(Q ∪ (pos ∪ neg).image Prod.fst) ↪ Fin n, c.eval (embAssign _ π) = true) :
    0 ≤ phpDmrMap (R := R) m n (juntaPoly pos neg * c.toIneq.toPoly) := by
  refine phpDmrMap_junta_mul_nonneg_of_eval Q hQn (fun e he => ?_) fun π =>
    (Ineq.holds_iff_eval_toPoly_nonneg _ _).1 ((Clause.holds_toIneq_iff _ _).2 (heval π))
  rw [Clause.toPoly_toIneq] at he
  obtain ⟨⟨v, _ | _⟩, hl, hv⟩ := mem_biUnion.1
    (vars_sum_subset _ _ (by simpa [vars_one] using vars_sub_subset _ he))
  · exact (by simpa [vars_one, vars_X] using vars_sub_subset _ hv : e = v) ▸
      hcv _ (List.mem_toFinset.1 hl)
  · exact (by simpa [vars_X] using hv : e = v) ▸ hcv _ (List.mem_toFinset.1 hl)

/-- **Dantchev–Martin–Rhodes degree lower bound**: `PHP^m_n` has no static Sherali–Adams
refutation of degree `n - 1` (for `n ≥ 1`) over any strictly ordered commutative ring. -/
theorem not_refutableInDegree_pigeonhole_sub_one [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} (hn : 1 ≤ n) :
    ¬ RefutableInDegree (cnfIneqs (CNF.pigeonhole m n)) (booleanAxioms (Fin m × Fin n) R)
      (n - 1) := by
  classical
  intro hr
  obtain ⟨r⟩ := refutableInDegree_iff.1 hr
  have h := congrArg (phpDmrMap (R := R) m n) r.eq
  have heq0 : (r.eqTerms.map fun p => phpDmrMap (R := R) m n (p.1 * p.2)).sum = 0 :=
    List.sum_eq_zero <| List.forall_mem_map.2 fun p hp =>
      let ⟨v, hv⟩ := SOS.Psatz.mem_booleanAxioms.1 (r.eqTerm_mem p hp)
      hv ▸ PseudoExpectation.multilinearMomentMap_mul_X_sq_sub_X _ p.1 v
  have h1 : phpDmrMap (R := R) m n 1 = ((n.factorial : ℕ) : R) := by
    rw [← C_1, ← monomial_zero', phpDmrMap, PseudoExpectation.multilinearMomentMap_monomial]
    simp
  simp only [map_add, map_list_sum, List.map_map, Function.comp_def, map_neg, heq0, zero_add,
    h1] at h
  refine not_lt_of_ge (h ▸ List.sum_nonneg (List.forall_mem_map.2 fun t ht => ?_))
    (neg_lt_zero.2 (Nat.cast_pos.2 (Nat.factorial_pos n)))
  rw [Term.toPoly_def, mul_assoc, C_mul', map_smul, smul_eq_mul]
  refine mul_nonneg (r.weight_nonneg t ht) ?_
  have hdeg := Term.degree_def t ▸ r.degree_le t ht
  rcases hfac : t.factor with _ | f
  · exact phpDmrMap_junta_mul_nonneg_of_eval ∅
      (by simp only [hfac, Option.elim_none] at hdeg; finset_card) (by simp [vars_one])
      (fun _ => by simp)
  · simp only [hfac, Option.elim_some, id_eq] at hdeg ⊢
    refine (SOS.Psatz.forall_mem_cnfIneqs_iff (R := R) (φ := CNF.pigeonhole m n)
      (p := fun g => #t.pos + #t.neg + g.totalDegree ≤ n - 1 →
        0 ≤ phpDmrMap (R := R) m n (juntaPoly t.pos t.neg * g))).2
      ⟨fun c hc hdeg => ?_, fun v hdeg => ?_, fun v hdeg => ?_⟩ f (r.factor_mem t ht f hfac) hdeg
    · rcases CNF.mem_pigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
      · exact phpDmrMap_junta_mul_clause_nonneg {i} (by finset_card) (by simp [CNF.pigeonClause])
          fun π => (CNF.eval_pigeonClause _ i).2 ⟨π ⟨i, by simp⟩, by simp [embAssign]⟩
      · have h1 : 1 ≤ ((CNF.holeClause i i' j).toIneq.toPoly :
            MvPolynomial (Fin m × Fin n) R).totalDegree := by
          simpa [SOS.Psatz.toPoly_toIneq_holeClause (m := m) hii'.ne] using
            le_totalDegree (p := (1 - X (i, j) - X (i', j) : MvPolynomial (Fin m × Fin n) R))
              (s := Finsupp.single (i, j) 1) (mem_support_iff.2 (by simp [coeff_one, hii'.ne]))
        exact phpDmrMap_junta_mul_clause_nonneg {i, i'} (by finset_card) (by simp [CNF.holeClause])
          fun π => (CNF.eval_holeClause _ i i' j).2 <| if h : π ⟨i, by simp⟩ = j then
            .inr (by simpa [embAssign] using fun h' : π ⟨i', by simp⟩ = j =>
              hii'.ne (congrArg Subtype.val (π.injective (h.trans h'.symm))))
          else .inl (by simp [embAssign, h])
    · exact phpDmrMap_junta_mul_nonneg_of_eval {v.1} (by finset_card)
        (fun e he => (by simpa [vars_X] using he : e = v) ▸ mem_singleton_self v.1)
        fun π => Ineq.toPoly_nonneg (R := R) v ▸
          (Ineq.holds_iff_eval_toPoly_nonneg _ _).1 (Ineq.holds_nonneg _ _)
    · exact phpDmrMap_junta_mul_nonneg_of_eval {v.1} (by finset_card)
        (fun e he => (by simpa [vars_one, vars_X] using vars_sub_subset _ he : e = v) ▸
          mem_singleton_self v.1)
        fun π => Ineq.toPoly_leOne (R := R) v ▸
          (Ineq.holds_iff_eval_toPoly_nonneg _ _).1 (Ineq.holds_leOne _ _)

/-- **Linear Sherali–Adams degree lower bound for pigeonhole**: every static Sherali–Adams
refutation of `PHP^m_n` over a strictly ordered commutative ring has degree at least `n`. -/
theorem le_of_refutableInDegree_pigeonhole [LinearOrder R] [IsStrictOrderedRing R]
    {m n d : ℕ}
    (h : RefutableInDegree (cnfIneqs (CNF.pigeonhole m n)) (booleanAxioms (Fin m × Fin n) R) d) :
    n ≤ d := by
  by_contra hlt
  exact not_refutableInDegree_pigeonhole_sub_one (by omega)
    (h.mono Set.Subset.rfl Set.Subset.rfl (by omega))

end PigeonholeLowerBound

section PigeonholeUpperBoundAndSeparation

variable {R : Type*} [CommRing R]

private def embedSuccEquiv (k n : ℕ) :
    (Fin (k + 1) ↪ Fin n) ≃
      Σ f : Fin k ↪ Fin n, {j : Fin n // j ∉ Finset.univ.image f} where
  toFun g := ⟨Fin.castSuccEmb.trans g, ⟨g (Fin.last k), fun h =>
    let ⟨i, _, hi⟩ := mem_image.1 h
    Fin.castSucc_ne_last i (g.injective hi)⟩⟩
  invFun := fun ⟨f, ⟨j, hj⟩⟩ => ⟨Fin.lastCases j f, Fin.lastCases
    (Fin.lastCases (fun _ => rfl) fun i h =>
      absurd (mem_image.2 ⟨i, mem_univ _, by simpa using h.symm⟩) hj)
    (fun i => Fin.lastCases
      (fun h => absurd (mem_image.2 ⟨i, mem_univ _, by simpa using h⟩) hj)
      fun j' h => congrArg Fin.castSucc (f.injective (by simpa using h)))⟩
  left_inv g := Function.Embedding.ext <| Fin.lastCases (by simp) fun _ => by simp
  right_inv := fun ⟨f, ⟨j, _⟩⟩ =>
    have hfst : ∀ x : Fin k, Fin.lastCases j f x.castSucc = f x := Fin.lastCases_castSucc
    Sigma.ext (Function.Embedding.ext hfst)
      ((Subtype.heq_iff_coe_eq fun a => by
        change (a ∉ univ.image fun x : Fin k => Fin.lastCases j f x.castSucc) ↔ a ∉ univ.image f
        simp only [hfst]).2 (show Fin.lastCases j f (Fin.last k) = j from Fin.lastCases_last))

private abbrev phpPair {m n k : ℕ} (hm : n < m) (hk : k ≤ n) (i : Fin k) (f : Fin k ↪ Fin n) :
    Fin m × Fin n :=
  (⟨i.val, Nat.lt_of_lt_of_le i.isLt (hk.trans hm.le)⟩, f i)

private def phpPos {m n k : ℕ} (hm : n < m) (hk : k ≤ n) (f : Fin k ↪ Fin n) :
    Finset (Fin m × Fin n) :=
  Finset.univ.image fun i : Fin k => phpPair hm hk i f

private noncomputable def phpLayer {m n : ℕ} (hm : n < m) (k : ℕ) :
    MvPolynomial (Fin m × Fin n) R :=
  if hk : k ≤ n then ∑ f : Fin k ↪ Fin n, juntaPoly (phpPos hm hk f) ∅ else 0

private theorem php_decomp_per_emb [LinearOrder R] [IsStrictOrderedRing R] {m n k : ℕ}
    (hm : n < m) (hk : k ≤ n) (f : Fin k ↪ Fin n) :
    let pk : Fin m := ⟨k, Nat.lt_of_le_of_lt hk hm⟩
    Decomp (R := R) (CNF.pigeonhole m n) (n + 1)
      ((∑ j ∈ Finset.univ \ Finset.univ.image f,
          juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j)) -
        juntaPoly (R := R) (phpPos hm hk f) ∅) := by
  intro pk
  let J : MvPolynomial (Fin m × Fin n) R := juntaPoly (phpPos hm hk f) ∅
  have hcard : #(phpPos hm hk f) ≤ k := card_image_le.trans (by simp)
  have hsplit : ∑ j : Fin n, (X (pk, j) : MvPolynomial (Fin m × Fin n) R) =
      (∑ j ∈ univ \ univ.image f, X (pk, j)) + ∑ i : Fin k, X (pk, f i) := by
    rw [← sum_image (f := fun j => (X (pk, j) : MvPolynomial (Fin m × Fin n) R))
        fun _ _ _ _ h => f.injective h, add_comm,
      ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ _)]
  rw [show (∑ j ∈ univ \ univ.image f, J * X (pk, j)) - J =
      J * (∑ j : Fin n, X (pk, j) - 1) + ∑ i : Fin k, -(J * X (pk, f i)) by
    rw [hsplit, sum_neg_distrib, ← mul_sum, ← mul_sum, mul_sub, mul_add, mul_one]
    ring]
  have hcl {c : Clause (Fin m × Fin n)} (hc : c ∈ CNF.pigeonhole m n) :
      Decomp (R := R) (CNF.pigeonhole m n) (n + 1) (J * c.toIneq.toPoly) :=
    decomp_juntaPoly_factor (disjoint_empty_right _) (some c.toIneq.toPoly)
      (by simpa using SOS.Psatz.toPoly_mem_cnfIneqs hc)
      (by simpa using add_le_add (hcard.trans hk) (Ineq.totalDegree_toPoly_le c.toIneq))
  refine decomp_add
    (SOS.Psatz.toPoly_toIneq_pigeonClause (R := R) pk ▸ hcl (CNF.mem_pigeonhole.2 (.inl ⟨pk, rfl⟩)))
    (decomp_sum univ _ fun i _ => ?_)
  let e := phpPair hm hk i f
  have hmem : e ∈ phpPos hm hk f := mem_image_of_mem _ (mem_univ i)
  let Q : MvPolynomial (Fin m × Fin n) R := ∏ x ∈ (phpPos hm hk f).erase e, X x
  rw [show -(J * X (pk, f i)) = Q * (X e ^ 2 - X e) + J * (1 - X e - X (pk, f i)) by
    simp only [J, juntaPoly_def, prod_empty, mul_one, ← prod_erase_mul _ _ hmem]
    ring]
  exact decomp_add (decomp_eqTerm Q e (by total_degree [card_erase_of_mem hmem, i.isLt]))
    (SOS.Psatz.toPoly_toIneq_holeClause (R := R) (i := e.1) (i' := pk)
      (Fin.ne_of_val_ne i.isLt.ne) (f i) ▸
      hcl (CNF.mem_pigeonhole.2 (.inr ⟨e.1, pk, f i, i.isLt, rfl⟩)))

private theorem phpLayer_succ_eq {m n k : ℕ} (hm : n < m) (hk : k ≤ n) :
    let pk : Fin m := ⟨k, Nat.lt_of_le_of_lt hk hm⟩
    phpLayer (R := R) hm (k + 1) = ∑ f : Fin k ↪ Fin n,
      ∑ j ∈ Finset.univ \ Finset.univ.image f,
        juntaPoly (R := R) (phpPos hm hk f) ∅ * X (pk, j) := by
  intro pk
  by_cases hk1 : k + 1 ≤ n
  · simp only [phpLayer, hk1, ↓reduceDIte]
    rw [Fintype.sum_equiv (embedSuccEquiv k n) _
      (fun p => juntaPoly (phpPos hm hk p.1) ∅ * X (pk, p.2.val)) fun g => ?_, Fintype.sum_sigma]
    · refine sum_congr rfl fun f _ => ?_
      rw [sum_subtype (univ \ univ.image f) (p := (· ∉ univ.image f)) (by simp)]
    · change juntaPoly (R := R) (phpPos hm hk1 g) ∅ =
        juntaPoly (phpPos hm hk (Fin.castSuccEmb.trans g)) ∅ * X (pk, g (Fin.last k))
      simp only [juntaPoly_def, prod_empty, mul_one, phpPos,
        prod_image fun _ _ _ _ h => Fin.ext (Fin.mk.inj (Prod.mk.inj h).1)]
      exact Fin.prod_univ_castSucc _
  · obtain rfl : k = n := by omega
    simp only [phpLayer, Nat.not_succ_le_self, ↓reduceDIte]
    exact (sum_eq_zero fun f _ => by
      rw [eq_univ_iff_forall.2 fun j =>
          let ⟨i, hi⟩ := Finite.injective_iff_surjective.1 f.injective j
          mem_image.2 ⟨i, mem_univ _, hi⟩, sdiff_self, bot_eq_empty, sum_empty]).symm

/-- **Matching Sherali–Adams upper bound for pigeonhole**: `PHP^m_n` (`n < m`) admits a
static Sherali–Adams refutation of degree `n + 1` over every strictly ordered commutative ring. -/
theorem refutableInDegree_add_one_pigeonhole [LinearOrder R] [IsStrictOrderedRing R]
    {m n : ℕ} (hm : n < m) :
    RefutableInDegree (cnfIneqs (CNF.pigeonhole m n)) (booleanAxioms (Fin m × Fin n) R)
      (n + 1) := by
  classical
  have htel := decomp_sum (range (n + 1)) (fun k => phpLayer (R := R) hm (k + 1) - phpLayer hm k)
    fun k hk => by
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rw [phpLayer_succ_eq hm hk', show phpLayer (R := R) hm k =
        ∑ f : Fin k ↪ Fin n, juntaPoly (phpPos hm hk' f) ∅ by simp [phpLayer, hk'],
        ← sum_sub_distrib]
      exact decomp_sum univ _ fun f _ => php_decomp_per_emb hm hk' f
  have : Unique (Fin 0 ↪ Fin n) :=
    ⟨⟨Function.Embedding.ofIsEmpty⟩, fun _ => Function.Embedding.ext fun i => Fin.elim0 i⟩
  rw [sum_range_sub (phpLayer (R := R) hm) (n + 1)] at htel
  exact decomp_of_neg_one (by simpa [phpLayer, phpPos, juntaPoly_def] using htel)

/-- **Degree-`2` Positivstellensatz vs. `n`-degree Sherali–Adams separation**: on `PHP^{n+1}_n`
over every strictly ordered commutative ring (`ℤ` included), Positivstellensatz refutes in
degree `2` while every static Sherali–Adams refutation requires degree at least `n` (and `n + 1`
suffices). -/
theorem separation_sos_two_vs_sheraliAdams_pigeonhole [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) :
    SOS.Psatz.RefutableInDegree (cnfIneqs (CNF.pigeonhole (n + 1) n))
        (booleanAxioms (Fin (n + 1) × Fin n) R) 2 ∧
      (∀ d : ℕ,
        SheraliAdams.RefutableInDegree (cnfIneqs (CNF.pigeonhole (n + 1) n))
          (booleanAxioms (Fin (n + 1) × Fin n) R) d → n ≤ d) ∧
      SheraliAdams.RefutableInDegree (cnfIneqs (CNF.pigeonhole (n + 1) n))
        (booleanAxioms (Fin (n + 1) × Fin n) R) (n + 1) :=
  ⟨SOS.Psatz.refutableInDegree_two_pigeonhole (Nat.lt_succ_self n),
    fun _ h => le_of_refutableInDegree_pigeonhole h,
    refutableInDegree_add_one_pigeonhole (Nat.lt_succ_self n)⟩

end PigeonholeUpperBoundAndSeparation

end Cslib.Logic.PL.SheraliAdams
