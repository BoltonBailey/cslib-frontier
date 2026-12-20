/-
Copyright (c) 2026 Michael Amir, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Alexey Cherepanov
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring

/-!
# Unrestricted-Weight Cutting Planes Exponential Lower Bound on Clique–Coloring

Steps toward **Pudlák's unrestricted-weight monotone real-circuit interpolation theorem** and
**exponential cutting planes lower bound for clique–coloring** [Pudlak1997] (see also
[Krajicek1997]), proved directly on canonical `Cslib.Logic.PL.CuttingPlanes` refutations of
`Cslib.Logic.PL.CNF.cliqueColoring`. They are not the cited results: the interpolation step assumes
that every inequality of `ΓA` depends on at most one shared variable (Pudlák's interpolation allows
arbitrary nonnegative combinations of shared variables), and the lower bound holds along the sparse
vertex-count schedule `rpN t` with exponent `(n / log² n) ^ (1 / 8)` rather than for all large `n`
with Pudlák's exponent `(n / log n) ^ (1 / 3)`. The cited endpoints remain open in #12269.

1. **Unit-shared monotone integer interpolation (`IsProof.exists_monRealDAG_int_of_unitShared`):**
   every canonical `CuttingPlanes.IsProof` refutation `ls` of `ΓA(x, y) ∪ ΓB(x, z)` with arbitrary
   unbounded integer coefficients—where each inequality of `ΓA` has nonnegative shared coefficients
   supported on at most one shared variable—compiles line-by-line into a `MonRealDAG m ℤ` of size at
   most `ls.length` separating `ΓA`-extendible inputs (`0 ≤ D.eval u`) from `ΓB`-extendible inputs
   (`¬ 0 ≤ D.eval v`). Addition compiles to `(· + ·)`, nonnegative scaling to `(c * ·)`, and
   Chvátal–Gomory rounded division to monotone floor division `(· / c)`.
2. **Unconditional exponential lower bound (`two_pow_le_of_refutableInSize_cliqueColoring`):**
   combining `IsProof.exists_monRealDAG_int_of_unitShared` with
   `monRealDAG_clique_coloring_exp_lb` and `MonRealDAG.binCount_le_size` shows that for every
   `t ≥ 1`, every canonical cutting planes refutation of
   `(CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)).toIneqs`—regardless of coefficient
   magnitude—has at least `2 ^ (2 * rpR t)` lines.
3. **No polynomial refutation bound
   (`not_exists_polynomiallyBounded_refutableInSize_cliqueColoring`):** no `PolynomiallyBounded`
   function of `edgeCount (rpN t)` bounds the cutting planes refutation size of
   `CNF.cliqueColoring`.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monRealDAG_int_of_unitShared`: unrestricted-weight
  monotone integer-circuit interpolation when each `ΓA` inequality has at most one shared variable,
  a step after [Pudlak1997].
* `Cslib.Logic.PL.CuttingPlanes.two_pow_le_of_refutableInSize_cliqueColoring`: exponential line
  lower bound along `rpN t` for unrestricted-weight cutting planes on `CNF.cliqueColoring`, a step
  after [Pudlak1997], [Krajicek1997].
* `Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_refutableInSize_cliqueColoring`:
  no polynomial refutation-size bound along `rpN t`, a step after the same results.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

namespace Cslib.Logic.PL.CuttingPlanes

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique

/-! ### Unrestricted-Weight Monotone Integer Interpolation -/

section Interpolation

variable {m : ℕ} {Y Z : Type*}

private noncomputable def negLhsY (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (q : Y → Bool) : ℤ :=
  -I.lhs (Sum.elim (fun _ => false) (Sum.elim q (fun _ => false)))

private noncomputable def negLhsXZ (I : Ineq (Fin m ⊕ (Y ⊕ Z)))
    (z : Fin m → Bool) (r : Z → Bool) : ℤ :=
  -I.lhs (Sum.elim z (Sum.elim (fun _ => false) r))

private theorem lhs_sum_elim_split {X W : Type*} (E : Ineq (X ⊕ W))
    (u : X → Bool) (q : W → Bool) :
    E.lhs (Sum.elim u q) =
      E.lhs (Sum.elim u (fun _ => false)) + E.lhs (Sum.elim (fun _ => false) q) := by
  simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by cases v <;> simp

private theorem lhs_sum_elim_false_of_zero {X W : Type*} {E : Ineq (X ⊕ W)}
    (hzero : ∀ i, E.coeff (.inl i) = 0) (u : X → Bool) :
    E.lhs (Sum.elim u (fun _ => false)) = 0 := by
  simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
  exact Finset.sum_eq_zero fun v _ => by cases v <;> simp [hzero]

private theorem lhs_sum_elim_false_of_unit {X W : Type*} {E : Ineq (X ⊕ W)} {i₀ : X}
    (hunit : ∀ i₁ i₂, E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂)
    (hi₀ : E.coeff (.inl i₀) ≠ 0) (u : X → Bool) :
    E.lhs (Sum.elim u (fun _ => false)) = E.coeff (.inl i₀) * (u i₀).toInt := by
  simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum]
  rw [Finset.sum_eq_single (.inl i₀)]
  · simp
  · rintro (j | y) hv hne
    · exact absurd (congrArg Sum.inl (hunit j i₀ (Finsupp.mem_support_iff.1 hv) hi₀)) hne
    · simp
  · simp [hi₀]

private def WireInterpolates
    (ΓA : Set (Ineq (Fin m ⊕ Y))) (ΓB : Set (Ineq (Fin m ⊕ Z)))
    (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (P : MonRealPrefix m ℤ) (t : ℕ) (ht : t < P.size) : Prop :=
  (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → negLhsY I q ≤ P.evalWire u t ht) ∧
  (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) → P.evalWire v t ht + negLhsXZ I v r ≤ -I.bound)

private theorem snoc_interpolates
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls : List (Ineq (Fin m ⊕ (Y ⊕ Z)))} {P : MonRealPrefix m ℤ}
    (hsz : P.size ≤ ls.length) (hP : ∀ I ∈ ls, ∃ t ht, WireInterpolates ΓA ΓB I P t ht)
    {I₀ : Ineq (Fin m ⊕ (Y ⊕ Z))} (g : MonRealGate m ℤ P.size)
    (hg : WireInterpolates ΓA ΓB I₀ (P.snoc g) P.size (Nat.lt_succ_self P.size)) :
    ∃ P' : MonRealPrefix m ℤ, P'.size ≤ (I₀ :: ls).length ∧
      ∀ I ∈ I₀ :: ls, ∃ t ht, WireInterpolates ΓA ΓB I P' t ht :=
  ⟨P.snoc g, Nat.succ_le_succ hsz, fun I hI => by
    rcases List.mem_cons.1 hI with rfl | hI
    · exact ⟨P.size, Nat.lt_succ_self P.size, hg⟩
    · obtain ⟨t, ht, hL, hR⟩ := hP I hI
      exact ⟨t, Nat.lt_succ_of_lt ht,
        fun u q hq => (P.evalWire_snoc_lt g u t ht).symm ▸ hL u q hq,
        fun v r hr => (P.evalWire_snoc_lt g v t ht).symm ▸ hR v r hr⟩⟩

private theorem snoc_const
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls : List (Ineq (Fin m ⊕ (Y ⊕ Z)))} {P : MonRealPrefix m ℤ}
    (hsz : P.size ≤ ls.length) (hP : ∀ I ∈ ls, ∃ t ht, WireInterpolates ΓA ΓB I P t ht)
    {I₀ : Ineq (Fin m ⊕ (Y ⊕ Z))} (c : ℤ)
    (hL : ∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → negLhsY I₀ q ≤ c)
    (hR : ∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) → c + negLhsXZ I₀ v r ≤ -I₀.bound) :
    ∃ P' : MonRealPrefix m ℤ, P'.size ≤ (I₀ :: ls).length ∧
      ∀ I ∈ I₀ :: ls, ∃ t ht, WireInterpolates ΓA ΓB I P' t ht :=
  snoc_interpolates hsz hP (.const c)
    ⟨fun u q hq => (P.evalWire_snoc_last (.const c) u).symm ▸ hL u q hq,
     fun v r hr => (P.evalWire_snoc_last (.const c) v).symm ▸ hR v r hr⟩

private theorem snoc_unary
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls : List (Ineq (Fin m ⊕ (Y ⊕ Z)))} {P : MonRealPrefix m ℤ}
    (hsz : P.size ≤ ls.length) (hP : ∀ I ∈ ls, ∃ t ht, WireInterpolates ΓA ΓB I P t ht)
    {I I₀ : Ineq (Fin m ⊕ (Y ⊕ Z))} (hI : I ∈ ls) (f : ℤ → ℤ) (hf : Monotone f)
    (hL : ∀ q x, negLhsY I q ≤ x → negLhsY I₀ q ≤ f x)
    (hR : ∀ v r x, x + negLhsXZ I v r ≤ -I.bound → f x + negLhsXZ I₀ v r ≤ -I₀.bound) :
    ∃ P' : MonRealPrefix m ℤ, P'.size ≤ (I₀ :: ls).length ∧
      ∀ J ∈ I₀ :: ls, ∃ t ht, WireInterpolates ΓA ΓB J P' t ht := by
  obtain ⟨i, hi, hLi, hRi⟩ := hP I hI
  exact snoc_interpolates hsz hP (.unary ⟨i, hi⟩ f hf)
    ⟨fun u q hq => (P.evalWire_snoc_last _ u).symm ▸ hL q _ (hLi u q hq),
     fun v r hr => (P.evalWire_snoc_last _ v).symm ▸ hR v r _ (hRi v r hr)⟩

private theorem snoc_hyp_left
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls : List (Ineq (Fin m ⊕ (Y ⊕ Z)))} {P : MonRealPrefix m ℤ}
    (hsz : P.size ≤ ls.length) (hP : ∀ I ∈ ls, ∃ t ht, WireInterpolates ΓA ΓB I P t ht)
    {E : Ineq (Fin m ⊕ Y)} (hE : E ∈ ΓA)
    (hpos : ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (hunit : ∀ i₁ i₂ : Fin m, E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) :
    ∃ P' : MonRealPrefix m ℤ, P'.size ≤ (E.relabel (Sum.map id Sum.inl) :: ls).length ∧
      ∀ I ∈ E.relabel (Sum.map id Sum.inl) :: ls, ∃ t ht, WireInterpolates ΓA ΓB I P' t ht := by
  have hY (q : Y → Bool) : negLhsY (E.relabel (Sum.map id Sum.inl) : Ineq (Fin m ⊕ (Y ⊕ Z))) q =
      -E.lhs (Sum.elim (fun _ => false) q) := by
    simp only [negLhsY, Ineq.lhs_relabel, Sum.elim_comp_map, Sum.elim_comp_inl, Function.comp_id]
  have hXZ (z : Fin m → Bool) (r : Z → Bool) :
      negLhsXZ (E.relabel (Sum.map id Sum.inl) : Ineq (Fin m ⊕ (Y ⊕ Z))) z r =
        -E.lhs (Sum.elim z (fun _ => false)) := by
    simp only [negLhsXZ, Ineq.lhs_relabel, Sum.elim_comp_map, Sum.elim_comp_inl, Function.comp_id]
  by_cases hex : ∃ i₀ : Fin m, E.coeff (.inl i₀) ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    have := hpos i₀
    refine snoc_interpolates hsz hP
      (.var i₀ (-E.bound) (-E.bound + E.coeff (.inl i₀)) (by omega))
      ⟨fun u q hq => ?_, fun v r _ => ?_⟩
    · have hsat : E.bound ≤ E.lhs (Sum.elim u q) := hq E hE
      rw [lhs_sum_elim_split, lhs_sum_elim_false_of_unit hunit hi₀] at hsat
      rw [P.evalWire_snoc_last, hY]
      cases hu : u i₀ <;> simp only [hu, Bool.toInt_false, Bool.toInt_true, mul_zero,
        mul_one, Bool.false_eq_true, ↓reduceIte] at hsat ⊢ <;> omega
    · rw [P.evalWire_snoc_last, hXZ, Ineq.bound_relabel, lhs_sum_elim_false_of_unit hunit hi₀]
      cases hv : v i₀ <;> simp [hv]
  · push Not at hex
    refine snoc_const hsz hP (-E.bound) (fun u q hq => ?_) (fun v r _ => ?_)
    · have hsat : E.bound ≤ E.lhs (Sum.elim u q) := hq E hE
      rw [lhs_sum_elim_split, lhs_sum_elim_false_of_zero hex, zero_add] at hsat
      rw [hY]
      omega
    · rw [hXZ, Ineq.bound_relabel, lhs_sum_elim_false_of_zero hex]
      omega

private theorem exists_monRealPrefix_of_isProof
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (hunit : ∀ E ∈ ΓA, ∀ i₁ i₂ : Fin m,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) :
    ∃ P : MonRealPrefix m ℤ, P.size ≤ ls.length ∧
      ∀ I ∈ ls, ∃ t ht, WireInterpolates ΓA ΓB I P t ht := by
  induction h with
  | nil => exact ⟨⟨0, fun t => t.elim0⟩, le_rfl, fun _ h => nomatch h⟩
  | hyp _ hI ih =>
    obtain ⟨P, hsz, hP⟩ := ih
    rcases hI with ⟨E, hE, rfl⟩ | ⟨F, hF, rfl⟩
    · exact snoc_hyp_left hsz hP hE (hpos E hE) (hunit E hE)
    · refine snoc_const hsz hP 0
        (fun _ q _ => by
          rw [negLhsY, Ineq.lhs_relabel]
          simp [Sum.elim_comp_map, Sum.elim_comp_inr, Ineq.lhs_eq_finsuppSum])
        (fun v r hr => by
          simpa only [Ineq.Holds, negLhsXZ, Ineq.lhs_relabel, Ineq.bound_relabel, Sum.elim_comp_map,
            Sum.elim_comp_inr, Function.comp_id, zero_add, neg_le_neg_iff] using hr F hF)
  | nonneg _ v ih =>
    obtain ⟨P, hsz, hP⟩ := ih
    exact snoc_const hsz hP 0
      (fun _ q _ => by
        cases h : Sum.elim (fun _ => false) (Sum.elim q (fun _ => false)) v <;> simp [negLhsY, h])
      (fun v' r _ => by
        cases h : Sum.elim v' (Sum.elim (fun _ => false) r) v <;> simp [negLhsXZ, h])
  | leOne _ v ih =>
    obtain ⟨P, hsz, hP⟩ := ih
    rcases v with i₀ | y₀ | w₀
    · exact snoc_const hsz hP 0 (fun _ _ _ => by simp [negLhsY])
        (fun v' _ _ => by cases h : v' i₀ <;> simp [negLhsXZ, h])
    · exact snoc_const hsz hP 1 (fun _ q _ => by cases h : q y₀ <;> simp [negLhsY, h])
        (fun _ _ _ => by simp [negLhsXZ])
    · exact snoc_const hsz hP 0 (fun _ _ _ => by simp [negLhsY])
        (fun _ r _ => by cases h : r w₀ <;> simp [negLhsXZ, h])
  | @add _ I J _ hI hJ ih =>
    obtain ⟨P, hsz, hP⟩ := ih
    obtain ⟨i, hi, hLi, hRi⟩ := hP I hI
    obtain ⟨j, hj, hLj, hRj⟩ := hP J hJ
    refine snoc_interpolates hsz hP
      (.bin ⟨i, hi⟩ ⟨j, hj⟩ (· + ·) fun _ _ _ _ => add_le_add)
      ⟨fun u q hq => (P.evalWire_snoc_last _ u).symm ▸ by
        rw [negLhsY, Ineq.lhs_add, neg_add]
        exact add_le_add (hLi u q hq) (hLj u q hq),
       fun v r hr => (P.evalWire_snoc_last _ v).symm ▸ by
        rw [negLhsXZ, Ineq.lhs_add, neg_add, Ineq.bound_add, neg_add, add_add_add_comm]
        exact add_le_add (hRi v r hr) (hRj v r hr)⟩
  | @smul _ I _ c _ hI ih =>
    obtain ⟨P, hsz, hP⟩ := ih
    have hmul {a b : ℤ} (h : a ≤ b) := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg c)
    exact snoc_unary hsz hP hI _ (fun _ _ => hmul)
      (fun _ _ h1 => by simpa only [negLhsY, Ineq.lhs_nsmul, ← mul_neg] using hmul h1)
      (fun _ _ _ h2 => by simpa only [negLhsXZ, Ineq.lhs_nsmul, ← mul_neg, Ineq.bound_nsmul,
        nsmul_eq_mul, ← mul_add] using hmul h2)
  | @div _ I _ c hc hdvd hI ih =>
    obtain ⟨P, hsz, hP⟩ := ih
    have hc_pos : (0 : ℤ) < c := Int.natCast_pos.2 hc
    have hdiv (σ) : -I.lhs σ = c * -(I.div c).lhs σ := by
      rw [Ineq.lhs_of_coeff_eq_smul σ (Ineq.smul_coeff_div hdvd).symm, mul_neg]
    refine snoc_unary hsz hP hI (· / (c : ℤ)) (fun _ _ => Int.ediv_le_ediv hc_pos)
      (fun _ _ h1 => (Int.le_ediv_iff_mul_le hc_pos).2
        (by simpa only [negLhsY, hdiv, mul_comm] using h1))
      (fun _ _ _ h2 => by
        rw [negLhsXZ, hdiv] at h2
        simpa only [Ineq.bound_div, neg_neg, negLhsXZ, Int.add_mul_ediv_left _ _ hc_pos.ne'] using
          Int.ediv_le_ediv hc_pos h2)

/-- **Unit-shared monotone integer-circuit interpolation for canonical
`Cslib.Logic.PL.CuttingPlanes.IsProof`**, a step after [Pudlak1997] and not Pudlák's
interpolation theorem: Pudlák allows arbitrary nonnegative combinations of shared variables in
`ΓA`, while this step assumes `hunit` (the faithful statement is tracked in #12269). Given any
canonical cutting planes refutation `ls` of `ΓA(x, y) ∪ ΓB(x, z)` with arbitrary unbounded integer
coefficients where every inequality of `ΓA` has nonnegative shared coefficients (`hpos`) supported
on at most one shared variable (`hunit`), there is a `MonRealDAG m ℤ` of size at most `ls.length`
separating `ΓA`-extendible assignments (`0 ≤ D.eval u`) from `ΓB`-extendible assignments
(`¬ 0 ≤ D.eval v`). -/
public theorem IsProof.exists_monRealDAG_int_of_unitShared
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {ls : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    (h : IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hc : Ineq.contra ∈ ls)
    (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (hunit : ∀ E ∈ ΓA, ∀ i₁ i₂ : Fin m,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) :
    ∃ D : MonRealDAG m ℤ,
      D.size ≤ ls.length ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → 0 ≤ D.eval u) ∧
      (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) → ¬ 0 ≤ D.eval v) := by
  obtain ⟨P, hsz, hP⟩ := exists_monRealPrefix_of_isProof h hpos hunit
  obtain ⟨t₀, ht₀, hL, hR⟩ := hP _ hc
  refine ⟨P.toDAG t₀ ht₀, (Nat.succ_le_of_lt ht₀).trans hsz, fun u q hq => ?_, fun v r hr => ?_⟩
  · rw [P.eval_toDAG]
    have h1 := hL u q hq
    rwa [negLhsY, Ineq.lhs_contra, neg_zero] at h1
  · rw [P.eval_toDAG]
    have h2 := hR v r hr
    rw [negLhsXZ, Ineq.lhs_contra, neg_zero, add_zero, Ineq.bound_contra] at h2
    omega

end Interpolation

/-! ### Exponential Lower Bounds on `CNF.cliqueColoring` -/

private theorem exists_monRealDAG_of_refutableInSize_cliqueColoring {n k r s : ℕ}
    (h : RefutableInSize (CNF.cliqueColoring n k r).toIneqs s) :
    ∃ D : MonRealDAG (edgeCount n) ℤ,
      D.size ≤ s ∧
      (∀ x, clique n k x = true → (0 : ℤ) ≤ D.eval x) ∧
      (∀ x, (graph x).Colorable r → ¬ (0 : ℤ) ≤ D.eval x) := by
  rcases h with ⟨ls, hls, hc, hlen⟩
  rw [CNF.cliqueColoring, CNF.toIneqs_appendShared] at hls
  obtain ⟨hpos, hunit⟩ := CNF.clique_toIneqs_unit_monotone n k
  obtain ⟨D, hDsz, hLeft, hRight⟩ := hls.exists_monRealDAG_int_of_unitShared hc hpos hunit
  refine ⟨D, hDsz.trans hlen, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq⟩ := (CNF.exists_eval_clique_iff x).2 hx
    exact hLeft x q ((CNF.holds_toIneqs_iff (Sum.elim x q) _).2 hq)
  · obtain ⟨z, hz⟩ := (CNF.exists_eval_coloring_iff x).2 hx
    exact hRight x z ((CNF.holds_toIneqs_iff (Sum.elim x z) _).2 hz)

/-- **Unrestricted-weight Cutting Planes exponential lower bound on canonical
`Cslib.Logic.PL.CNF.cliqueColoring` along the schedule `rpN t`**, a step after [Pudlak1997],
[Krajicek1997] and not Pudlák's lower bound: it holds only at the vertex counts `rpN t`, with the
sunflower exponent `(n / log² n) ^ (1 / 8)` instead of Pudlák's `(n / log n) ^ (1 / 3)` for all
large `n` (tracked in #12269). For every `t ≥ 1`, every canonical cutting planes refutation of
`(CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)).toIneqs`—with arbitrary unbounded integer
coefficients—has at least `2 ^ (2 * rpR t)` lines. -/
public theorem two_pow_le_of_refutableInSize_cliqueColoring {t s : ℕ} (ht : 1 ≤ t)
    (h : RefutableInSize (CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)).toIneqs s) :
    2 ^ (2 * rpR t) ≤ s := by
  obtain ⟨D, hDsz, hLeft, hRight⟩ := exists_monRealDAG_of_refutableInSize_cliqueColoring h
  exact (monRealDAG_clique_coloring_exp_lb ht D 0 hLeft hRight).trans
    (D.binCount_le_size.trans hDsz)

/-- **No polynomial upper bound for unrestricted-weight Cutting Planes on `CNF.cliqueColoring`
along `rpN t`**, a step after [Pudlak1997], [Krajicek1997] (see
`two_pow_le_of_refutableInSize_cliqueColoring`; tracked in #12269). No `PolynomiallyBounded`
function `f` of `edgeCount (rpN t)` bounds the cutting planes refutation size of
`CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)`. -/
public theorem not_exists_polynomiallyBounded_refutableInSize_cliqueColoring :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ t ≥ 1,
      RefutableInSize (CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)).toIneqs
        (f (edgeCount (rpN t))) := by
  rintro ⟨f, hf, href⟩
  refine not_exists_polynomiallyBounded_monRealDAG_cliqueColoring ⟨f, hf, fun t ht => ?_⟩
  obtain ⟨D, hDsz, hLeft, hRight⟩ :=
    exists_monRealDAG_of_refutableInSize_cliqueColoring (href t ht)
  exact ⟨ℤ, inferInstance, D, 0, D.binCount_le_size.trans hDsz, hLeft, hRight⟩

end Cslib.Logic.PL.CuttingPlanes
