/-
Copyright (c) 2026 Colin Wilkinson, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Wilkinson, Alexey Cherepanov
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import Mathlib.Order.WithBot
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.Interpolation

/-!
# Exponential Lower Bounds for Semantic Cutting Planes

Proves the **unconditional exponential line-count lower bound for semantic cutting planes** over
arbitrary unbounded-coefficient integer linear inequalities (`Cslib.Logic.PL.Ineq`) on Clique vs.
Coloring [FilmusHrubesLauria2016], [Pudlak1997], [Krajicek1997]:

1. **Monotone interpolation with arbitrary nonnegative shared coefficients**
   (`IsSemanticRefutation.exists_monRealDAG_optInt_of_support_le`): every canonical `k`-line
   semantic refutation of `ΓA(x, y)` and `ΓB(x, z)` by integer inequalities yields a separating
   `MonRealDAG m (WithBot ℤ)` with at most `k * max 1 (d - 1)` binary gates, if each left axiom
   has nonnegative shared coefficients supported on at most `d` coordinates. One may always take
   `d = m`. Each left axiom computes a weighted sum followed by a monotone unary filter. Each
   binary inference compiles to a supremum over the finite `Y`-support of its inequalities
   (`⊥` represents `-∞`). Neither `Y` nor `Z` needs to be finite.
2. **Unconditional exponential semantic lower bound
   (`two_pow_le_of_isSemanticRefutation_ineq_cliqueColoring`):** for every `t ≥ 1`, every canonical
   `k`-line semantic refutation of `(CNF.clique (rpN t) (rpK t)).toIneqs` and
   `(CNF.coloring (rpN t) (rpK t - 1)).toIneqs` over `Ineq` satisfies `2 ^ (2 * rpR t) ≤ k`, and no
   `PolynomiallyBounded` function of `edgeCount (rpN t)` bounds `k`
   (`not_exists_polynomiallyBounded_isSemanticRefutation_cliqueColoring`).
3. **Necessity of shared-variable monotonicity
   (`exists_isSemanticRefutation_not_exists_monRealDAG_of_nonmonotone`):** dropping `0 ≤ E.coeff`
   on a single unit-shared-support inequality admits a 3-line `IsSemanticRefutation` for which no
   monotone `MonRealDAG 1 V` over any `[Preorder V]` separates `ΓA` from `ΓB`.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.IsSemanticRefutation.exists_monRealDAG_optInt_of_support_le`:
  monotone interpolation for arbitrary nonnegative shared coefficients, with a gate bound
  linear in the maximum shared support.
* `Cslib.Logic.PL.CuttingPlanes.IsSemanticRefutation.exists_monRealDAG_optInt_of_nonneg`:
  the bound in terms of the number of shared inputs alone.
* `Cslib.Logic.PL.CuttingPlanes.IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport`:
  the specialization `D.binCount ≤ k` used for Clique–Coloring.
* `Cslib.Logic.PL.CuttingPlanes.two_pow_le_of_isSemanticRefutation_ineq_cliqueColoring`,
  `Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_isSemanticRefutation_cliqueColoring`:
  exponential and superpolynomial semantic cutting planes lower bounds on Clique–Coloring
  [FilmusHrubesLauria2016], [Pudlak1997], [Krajicek1997].
* `Cslib.Logic.PL.CuttingPlanes.exists_isSemanticRefutation_not_exists_monRealDAG_of_nonmonotone`:
  tightness counterexample when shared-variable monotonicity is omitted.

## References

* [Y. Filmus, P. Hrubeš, and M. Lauria, *Semantic versus syntactic cutting
  planes*][FilmusHrubesLauria2016]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
-/

namespace Cslib.Logic.PL.CuttingPlanes

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique Finset

/-! ### Tripartite LHS Decomposition and Finite-Support Projections -/

section Helpers

variable {m : ℕ} {Y Z : Type*}

private noncomputable def negLhsY (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (q : Y → Bool) : ℤ :=
  -I.lhs (Sum.elim (fun _ => false) (Sum.elim q (fun _ => false)))

private noncomputable def negLhsXZ (I : Ineq (Fin m ⊕ (Y ⊕ Z)))
    (z : Fin m → Bool) (r : Z → Bool) : ℤ :=
  -I.lhs (Sum.elim z (Sum.elim (fun _ => false) r))

private theorem holds_iff_negLhs (I : Ineq (Fin m ⊕ (Y ⊕ Z)))
    (z : Fin m → Bool) (q : Y → Bool) (r : Z → Bool) :
    I.Holds (Sum.elim z (Sum.elim q r)) ↔ negLhsY I q + negLhsXZ I z r ≤ -I.bound := by
  have hsplit : I.lhs (Sum.elim z (Sum.elim q r)) = -negLhsY I q + -negLhsXZ I z r := by
    simp only [negLhsY, negLhsXZ, neg_neg, Ineq.lhs_eq_finsuppSum, Finsupp.sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rcases v with i | y | w <;> simp
  rw [Ineq.Holds, hsplit]
  omega

private def suppY (I : Ineq (Fin m ⊕ (Y ⊕ Z))) : Finset Y :=
  I.coeff.support.filterMap (fun v => match v with | .inr (.inl y) => some y | _ => none)
    (by rintro (_ | (y₁ | _)) (_ | (y₂ | _)) _ h1 h2 <;> simp_all)

private def suppYLeft (E : Ineq (Fin m ⊕ Y)) : Finset Y :=
  E.coeff.support.filterMap (fun v => match v with | .inr y => some y | _ => none)
    (by rintro (_ | y₁) (_ | y₂) _ h1 h2 <;> simp_all)

private def extendZero [DecidableEq Y] (S : Finset Y) (q : S → Bool) : Y → Bool :=
  fun y => if h : y ∈ S then q ⟨y, h⟩ else false

private def restrictTo (S : Finset Y) (q : Y → Bool) : S → Bool :=
  fun y => q y.val

private theorem negLhsY_extendZero_restrict [DecidableEq Y]
    {I : Ineq (Fin m ⊕ (Y ⊕ Z))} {S : Finset Y} (hS : suppY I ⊆ S) (q : Y → Bool) :
    negLhsY I (extendZero S (restrictTo S q)) = negLhsY I q := by
  simp only [negLhsY, Ineq.lhs_eq_finsuppSum, Finsupp.sum, neg_inj]
  exact Finset.sum_congr rfl fun v hv => match v with
    | .inr (.inl y) => by
      simp [extendZero, restrictTo, hS ((Finset.mem_filterMap _).2 ⟨.inr (.inl y), hv, rfl⟩)]
    | .inl _ | .inr (.inr _) => rfl

private theorem holds_extendZero_restrict [DecidableEq Y]
    {E : Ineq (Fin m ⊕ Y)} {S : Finset Y} (hS : suppYLeft E ⊆ S)
    (u : Fin m → Bool) (q : Y → Bool) :
    E.Holds (Sum.elim u (extendZero S (restrictTo S q))) ↔ E.Holds (Sum.elim u q) := by
  simp only [Ineq.Holds, Ineq.lhs_eq_finsuppSum, Finsupp.sum]
  exact iff_of_eq <| congrArg (E.bound ≤ ·) <| Finset.sum_congr rfl fun v hv => match v with
    | .inl _ => rfl
    | .inr y => by
      simp [extendZero, restrictTo, hS ((Finset.mem_filterMap _).2 ⟨.inr y, hv, rfl⟩)]

private def sharedVars (E : Ineq (Fin m ⊕ Y)) : Finset (Fin m) :=
  univ.filter fun i : Fin m => E.coeff (.inl i) ≠ 0

private def sharedScore (E : Ineq (Fin m ⊕ Y)) (u : Fin m → Bool) : ℤ :=
  ∑ i ∈ sharedVars E, E.coeff (.inl i) * (u i).toInt

private theorem holds_iff_sharedScore (E : Ineq (Fin m ⊕ Y)) (u : Fin m → Bool) (q : Y → Bool) :
    E.Holds (Sum.elim u q) ↔
      ((E.bound - E.lhs (Sum.elim (fun _ => false) q) : ℤ) : WithBot ℤ) ≤
        (sharedScore E u : WithBot ℤ) := by
  have heq : E.lhs (Sum.elim u q) - E.lhs (Sum.elim (fun _ => false) q) = sharedScore E u := by
    simp only [Ineq.lhs_eq_finsuppSum, Finsupp.sum, ← Finset.sum_sub_distrib, sharedScore]
    refine (Finset.sum_subset (s₁ := (sharedVars E).map ⟨Sum.inl, Sum.inl_injective⟩)
      (fun v hv => by
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
        exact Finsupp.mem_support_iff.mpr (mem_filter.mp hi).2)
      (fun v hv hnot => match v with
        | .inl i => (hnot (mem_map.mpr ⟨i, mem_filter.mpr
            ⟨mem_univ i, Finsupp.mem_support_iff.mp hv⟩, rfl⟩)).elim
        | .inr _ => by simp)).symm.trans (by simp [sum_map])
  rw [Ineq.Holds, WithBot.coe_le_coe, ← heq]
  omega

end Helpers

/-! ### Semantic Interpolation into `MonRealDAG m (WithBot ℤ)` -/

section Interpolation

variable {m k : ℕ} {Y Z : Type*}

private def supWithBot {α : Type*} (S : Finset α) (f : α → ℤ) : WithBot ℤ :=
  S.sup fun a => (f a : WithBot ℤ)

private theorem coe_le_supWithBot {α : Type*} {S : Finset α} {f : α → ℤ} {a : α} (ha : a ∈ S) :
    (f a : WithBot ℤ) ≤ supWithBot S f :=
  Finset.le_sup (f := fun x => (f x : WithBot ℤ)) ha

private theorem supWithBot_mono {α : Type*} {S₁ S₂ : Finset α} (f : α → ℤ) (h : S₁ ⊆ S₂) :
    supWithBot S₁ f ≤ supWithBot S₂ f :=
  Finset.sup_mono h

private theorem exists_coe_of_coe_le {a : ℤ} {x : WithBot ℤ} (h : (a : WithBot ℤ) ≤ x) :
    ∃ b : ℤ, x = (b : WithBot ℤ) ∧ a ≤ b :=
  match x, h with
  | ⊥, h => absurd h (not_le_of_gt (WithBot.bot_lt_coe _))
  | (b : ℤ), h => ⟨b, rfl, WithBot.coe_le_coe.1 h⟩

private theorem exists_le_of_supWithBot_eq_coe {α : Type*} {S : Finset α} {f : α → ℤ} {M : ℤ}
    (h : supWithBot S f = (M : WithBot ℤ)) : ∃ a ∈ S, M ≤ f a := by
  by_contra! hlt
  have := WithBot.coe_le_coe.1 (h.symm.trans_le <| Finset.sup_le fun a ha =>
    WithBot.coe_le_coe.2 (Int.le_sub_one_of_lt (hlt a ha)))
  omega

private noncomputable def semIneqBinOp [DecidableEq Y]
    (I₁ I₂ Iout : Ineq (Fin m ⊕ (Y ⊕ Z))) : WithBot ℤ → WithBot ℤ → WithBot ℤ
  | (u : ℤ), (v : ℤ) =>
      let S := suppY I₁ ∪ suppY I₂ ∪ suppY Iout
      supWithBot
        (univ.filter fun q : S → Bool =>
          negLhsY I₁ (extendZero S q) ≤ u ∧ negLhsY I₂ (extendZero S q) ≤ v)
        (fun q => negLhsY Iout (extendZero S q))
  | _, _ => ⊥

private theorem semIneqBinOp_mono [DecidableEq Y] (I₁ I₂ Iout : Ineq (Fin m ⊕ (Y ⊕ Z))) :
    ∀ ⦃o₁ o₁' o₂ o₂' : WithBot ℤ⦄, o₁ ≤ o₁' → o₂ ≤ o₂' →
      semIneqBinOp I₁ I₂ Iout o₁ o₂ ≤ semIneqBinOp I₁ I₂ Iout o₁' o₂' := by
  rintro (_ | u₁) (_ | u₂) (_ | v₁) (_ | v₂) h1 h2 <;> first
    | exact bot_le
    | exact absurd h1 (not_le_of_gt (WithBot.bot_lt_coe _))
    | exact absurd h2 (not_le_of_gt (WithBot.bot_lt_coe _))
    | exact supWithBot_mono _ fun q hq => mem_filter.2 ⟨mem_univ q,
        (mem_filter.1 hq).2.1.trans (WithBot.coe_le_coe.1 h1),
        (mem_filter.1 hq).2.2.trans (WithBot.coe_le_coe.1 h2)⟩

private noncomputable def semIneqFinalOp (I : Ineq (Fin m ⊕ (Y ⊕ Z))) : WithBot ℤ → WithBot ℤ
  | ⊥ => ⊥
  | (u : ℤ) =>
      @ite _ (∃ q : Y → Bool, negLhsY I q ≤ u) (Classical.propDecidable _) ((0 : ℤ) : WithBot ℤ) ⊥

private theorem semIneqFinalOp_mono (I : Ineq (Fin m ⊕ (Y ⊕ Z))) :
    Monotone (semIneqFinalOp I) := by
  rintro (_ | u₁) (_ | u₂) h <;> try exact bot_le
  · exact absurd h (not_le_of_gt (WithBot.bot_lt_coe _))
  · dsimp only [semIneqFinalOp]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact bot_le |
      exact absurd (h1.imp fun q hq => hq.trans (WithBot.coe_le_coe.1 h)) h2

private noncomputable def semIneqLeftFilterMax [DecidableEq Y]
    (E : Ineq (Fin m ⊕ Y)) (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (a : WithBot ℤ) : WithBot ℤ :=
  let S := suppYLeft E ∪ suppY I
  supWithBot
    (univ.filter fun q : S → Bool =>
      ((E.bound - E.lhs (Sum.elim (fun _ => false) (extendZero S q)) : ℤ) : WithBot ℤ) ≤ a)
    (fun q => negLhsY I (extendZero S q))

private theorem semIneqLeftFilterMax_mono [DecidableEq Y]
    (E : Ineq (Fin m ⊕ Y)) (I : Ineq (Fin m ⊕ (Y ⊕ Z))) :
    Monotone (semIneqLeftFilterMax E I) := fun _ _ hab =>
  supWithBot_mono _ fun q hq => mem_filter.mpr ⟨mem_univ q, (mem_filter.mp hq).2.trans hab⟩

private noncomputable def semIneqAllMax [DecidableEq Y]
    (I : Ineq (Fin m ⊕ (Y ⊕ Z))) : WithBot ℤ :=
  supWithBot (univ : Finset (suppY I → Bool)) (fun q => negLhsY I (extendZero (suppY I) q))

private def SemWireInv (ΓA : Set (Ineq (Fin m ⊕ Y))) (ΓB : Set (Ineq (Fin m ⊕ Z)))
    (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (f : (Fin m → Bool) → WithBot ℤ) : Prop :=
  (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → (negLhsY I q : WithBot ℤ) ≤ f u) ∧
  (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
    ∀ M : ℤ, f v = (M : WithBot ℤ) → M + negLhsXZ I v r ≤ -I.bound)

private theorem semWireInv_bin [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {I₁ I₂ I : Ineq (Fin m ⊕ (Y ⊕ Z))} {f₁ f₂ : (Fin m → Bool) → WithBot ℤ}
    (hsub : {σ | I₁.Holds σ} ∩ {σ | I₂.Holds σ} ⊆ {σ | I.Holds σ})
    (h1 : SemWireInv ΓA ΓB I₁ f₁) (h2 : SemWireInv ΓA ΓB I₂ f₂) :
    SemWireInv ΓA ΓB I (fun x => semIneqBinOp I₁ I₂ I (f₁ x) (f₂ x)) := by
  let S := suppY I₁ ∪ suppY I₂ ∪ suppY I
  refine ⟨fun u q hq => ?_, fun v r hr M hM => ?_⟩
  · obtain ⟨u₁, hv1, hu1⟩ := exists_coe_of_coe_le (h1.1 u q hq)
    obtain ⟨u₂, hv2, hu2⟩ := exists_coe_of_coe_le (h2.1 u q hq)
    rw [← negLhsY_extendZero_restrict (S := S) subset_union_right q]
    simp only [hv1, hv2, semIneqBinOp]
    refine coe_le_supWithBot (f := fun q => negLhsY I (extendZero S q))
      (mem_filter.2 ⟨mem_univ (restrictTo S q), ?_, ?_⟩)
    · rwa [negLhsY_extendZero_restrict (subset_union_left.trans subset_union_left)]
    · rwa [negLhsY_extendZero_restrict (subset_union_right.trans subset_union_left)]
  · rcases hv1 : f₁ v with _ | u₁
    · simp [hv1, semIneqBinOp] at hM
    rcases hv2 : f₂ v with _ | u₂
    · simp [hv1, hv2, semIneqBinOp] at hM
    simp only [hv1, hv2, semIneqBinOp] at hM
    obtain ⟨q', hqf, hMq⟩ := exists_le_of_supWithBot_eq_coe hM
    obtain ⟨_, hc1, hc2⟩ := mem_filter.1 hqf
    have := h1.2 v r hr u₁ hv1
    have := h2.2 v r hr u₂ hv2
    have := (holds_iff_negLhs I v (extendZero _ q') r).1 <| hsub
      ⟨(holds_iff_negLhs I₁ v _ r).2 (by omega), (holds_iff_negLhs I₂ v _ r).2 (by omega)⟩
    omega

private theorem semWireInv_left [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {E : Ineq (Fin m ⊕ Y)} {Ij : Ineq (Fin m ⊕ (Y ⊕ Z))}
    (hE : E ∈ ΓA)
    (hEqCyl : SemanticDerivation.leftCylinder {σ | E.Holds σ} = {σ | Ij.Holds σ}) :
    SemWireInv ΓA ΓB Ij (fun u => semIneqLeftFilterMax E Ij (sharedScore E u)) := by
  let S := suppYLeft E ∪ suppY Ij
  refine ⟨fun u q hq => ?_, fun v r _ M hM => ?_⟩
  · rw [← negLhsY_extendZero_restrict (S := S) subset_union_right q]
    exact coe_le_supWithBot (f := fun q => negLhsY Ij (extendZero S q))
      (mem_filter.2 ⟨mem_univ (restrictTo S q),
        (holds_iff_sharedScore E u _).1
          ((holds_extendZero_restrict subset_union_left _ q).2 (hq E hE))⟩)
  · obtain ⟨q', hqf, hMq⟩ := exists_le_of_supWithBot_eq_coe hM
    have hmem : Sum.elim v (Sum.elim (extendZero _ q') r) ∈ {σ | Ij.Holds σ} :=
      hEqCyl ▸ SemanticDerivation.mem_leftCylinder.2
        ((holds_iff_sharedScore E v _).2 (mem_filter.1 hqf).2)
    have := (holds_iff_negLhs Ij v _ r).1 hmem
    omega

private theorem semWireInv_other [DecidableEq Y]
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {Ij : Ineq (Fin m ⊕ (Y ⊕ Z))}
    (hhold : ∀ v q r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) → Ij.Holds (Sum.elim v (Sum.elim q r))) :
    SemWireInv ΓA ΓB Ij (fun _ => semIneqAllMax Ij) := by
  refine ⟨fun _ q _ => ?_, fun v r hr M hM => ?_⟩
  · rw [← negLhsY_extendZero_restrict (S := suppY Ij) subset_rfl q]
    exact coe_le_supWithBot (f := fun q => negLhsY Ij (extendZero (suppY Ij) q))
      (mem_univ (restrictTo (suppY Ij) q))
  · obtain ⟨q', _, hMq⟩ := exists_le_of_supWithBot_eq_coe hM
    have := (holds_iff_negLhs Ij v (extendZero (suppY Ij) q') r).1 (hhold v _ r hr)
    omega

-- Track functions realized by wires, so the proof never needs to predict the wire
-- number corresponding to a proof line. A single axiom can emit several gates.
private def HasSignal (P : MonRealPrefix m (WithBot ℤ))
    (f : (Fin m → Bool) → WithBot ℤ) : Prop :=
  ∃ w : Fin P.size, ∀ x, P.evalWire x w.val w.isLt = f x

private def CanAppend (P : MonRealPrefix m (WithBot ℤ)) (c : ℕ)
    (f : (Fin m → Bool) → WithBot ℤ) : Prop :=
  ∃ Q : MonRealPrefix m (WithBot ℤ), Q.binCount ≤ P.binCount + c ∧
    (∀ g, HasSignal P g → HasSignal Q g) ∧ HasSignal Q f

private theorem canAppend_gate (P : MonRealPrefix m (WithBot ℤ))
    (gate : MonRealGate m (WithBot ℤ) P.size) {c : ℕ} {f : (Fin m → Bool) → WithBot ℤ}
    (heq : ∀ x, (match gate with
      | .const v => v
      | .var e v₀ v₁ _ => if x e then v₁ else v₀
      | .unary i op _ => op (P.evalWire x i.val i.isLt)
      | .bin i j op _ => op (P.evalWire x i.val i.isLt) (P.evalWire x j.val j.isLt)) = f x)
    (hc : cond gate.isBin 1 0 ≤ c) :
    CanAppend P c f :=
  ⟨P.snoc gate, (P.binCount_snoc gate).trans_le (Nat.add_le_add_left hc _),
    fun _ ⟨w, hw⟩ => ⟨⟨w.val, Nat.lt_succ_of_lt w.isLt⟩, fun x =>
      (P.evalWire_snoc_lt gate x w.val w.isLt).trans (hw x)⟩,
    ⟨P.size, Nat.lt_succ_self _⟩, fun x => (P.evalWire_snoc_last gate x).trans
      (by cases gate <;> exact heq x)⟩

private theorem CanAppend.bind {P : MonRealPrefix m (WithBot ℤ)}
    {f g : (Fin m → Bool) → WithBot ℤ} {c d n : ℕ} (h : CanAppend P c f) (hcost : c + d ≤ n)
    (next : ∀ Q, (∀ a, HasSignal P a → HasSignal Q a) → HasSignal Q f → CanAppend Q d g) :
    CanAppend P n g := by
  obtain ⟨Q, hQ, hkeep, hf⟩ := h
  obtain ⟨R, hR, hkeep', hg⟩ := next Q hkeep hf
  exact ⟨R, by omega, fun a ha => hkeep' a (hkeep a ha), hg⟩

-- A singleton score is already a variable gate. Add only when the tail is nonempty.
private theorem canAppend_sum (P : MonRealPrefix m (WithBot ℤ))
    (a : Fin m → ℤ) (ha : ∀ i, 0 ≤ a i) (s : Finset (Fin m)) :
    CanAppend P (s.card - 1) (fun x => ((∑ i ∈ s, a i * (x i).toInt : ℤ) : WithBot ℤ)) := by
  induction s using Finset.induction_on with
  | empty =>
    exact canAppend_gate P (.const ((0 : ℤ) : WithBot ℤ)) (fun _ => by simp) (Nat.zero_le _)
  | @insert i s hi ih =>
    have hvar (Q : MonRealPrefix m (WithBot ℤ)) :
        CanAppend Q 0 (fun x => ((a i * (x i).toInt : ℤ) : WithBot ℤ)) :=
      canAppend_gate Q (.var i ((0 : ℤ) : WithBot ℤ) (a i) (WithBot.coe_le_coe.mpr (ha i)))
        (fun x => by cases hx : x i <;> simp [hx]) le_rfl
    by_cases h : s = ∅
    · subst s
      simpa using hvar P
    have hcard : s.card - 1 + 1 ≤ (insert i s).card - 1 := by
      have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h)
      rw [card_insert_of_notMem hi]
      omega
    refine ih.bind (d := 1) hcard fun Q _ hs =>
      (hvar Q).bind (d := 1) le_rfl fun R keep ⟨v, hv⟩ =>
        let ⟨u, hu⟩ := keep _ hs
        canAppend_gate R (.bin v u (· + ·) fun _ _ _ _ => add_le_add)
          (fun x => by simp only [hv, hu, sum_insert hi, WithBot.coe_add]) le_rfl

private theorem append_semantic_line {d : ℕ}
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    {I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))}
    (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))
    (hsize : ∀ E ∈ ΓA, (sharedVars E).card ≤ d)
    (hder : IsSemanticDerivation
      (SemanticDerivation.initSets
        ((fun E : Ineq (Fin m ⊕ Y) => {σ | E.Holds σ}) '' ΓA)
        ((fun F : Ineq (Fin m ⊕ Z) => {σ | F.Holds σ}) '' ΓB))
      (fun j => {σ | (I j).Holds σ}))
    (P : MonRealPrefix m (WithBot ℤ)) (j : Fin k)
    (ih : ∀ i : Fin k, i < j → ∃ f, HasSignal P f ∧ SemWireInv ΓA ΓB (I i) f) :
    ∃ f, CanAppend P (max 1 (d - 1)) f ∧ SemWireInv ΓA ΓB (I j) f := by
  classical
  have other (hhold : ∀ v q r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
      (I j).Holds (Sum.elim v (Sum.elim q r))) :
      ∃ f, CanAppend P (max 1 (d - 1)) f ∧ SemWireInv ΓA ΓB (I j) f :=
    ⟨_, canAppend_gate P (.const (semIneqAllMax (I j))) (fun _ => rfl) (Nat.zero_le _),
      semWireInv_other hhold⟩
  rcases hder j with (⟨_, ⟨E, hE, rfl⟩, hSC⟩ | ⟨_, ⟨F, hF, rfl⟩, hSC⟩) | huniv |
      ⟨i₁, i₂, lt₁, lt₂, sub⟩
  · have hsz := hsize E hE
    exact ⟨_, (canAppend_sum P (fun i => E.coeff (.inl i)) (hpos E hE) (sharedVars E)).bind
        (d := 0) (by omega) fun Q _ ⟨w, hw⟩ =>
          canAppend_gate Q (.unary w (semIneqLeftFilterMax E (I j))
            (semIneqLeftFilterMax_mono E (I j))) (fun x => by simp only [hw, sharedScore]) le_rfl,
      semWireInv_left hE hSC⟩
  · exact other fun v q r hr => hSC.subset (SemanticDerivation.mem_rightCylinder.2 (hr F hF))
  · exact other fun v q r _ => huniv.superset trivial
  · obtain ⟨f₁, ⟨w₁, hw₁⟩, h1⟩ := ih i₁ lt₁
    obtain ⟨f₂, ⟨w₂, hw₂⟩, h2⟩ := ih i₂ lt₂
    exact ⟨_, canAppend_gate P (.bin w₁ w₂ (semIneqBinOp (I i₁) (I i₂) (I j))
        (semIneqBinOp_mono (I i₁) (I i₂) (I j)))
        (fun x => by simp only [hw₁, hw₂]) (le_max_left 1 _),
      semWireInv_bin sub h1 h2⟩

variable
  {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
  {I : Fin k → Ineq (Fin m ⊕ (Y ⊕ Z))}
  (h : IsSemanticRefutation
    (SemanticDerivation.initSets
      ((fun E : Ineq (Fin m ⊕ Y) => {σ | E.Holds σ}) '' ΓA)
      ((fun F : Ineq (Fin m ⊕ Z) => {σ | F.Holds σ}) '' ΓB))
    (fun j => {σ | (I j).Holds σ}))
  (hpos : ∀ E ∈ ΓA, ∀ i : Fin m, 0 ≤ E.coeff (.inl i))

include h hpos

/-- Monotone interpolation for semantic refutations of integer inequalities. This
support-sensitive count is an original refinement of the unit-support construction in this
library. Each left axiom has nonnegative shared coefficients and uses at most `d` shared
coordinates. A binary inference costs one binary gate, a left axiom costs at most `d - 1`,
and all remaining steps are free. Thus even two-coordinate left axioms admit the bound
`D.binCount ≤ k`. Taking `d = m` covers arbitrary support. The gate count is independent of
the magnitudes of the coefficients. -/
public theorem IsSemanticRefutation.exists_monRealDAG_optInt_of_support_le {d : ℕ}
    (hsize : ∀ E ∈ ΓA, (univ.filter fun i : Fin m => E.coeff (.inl i) ≠ 0).card ≤ d) :
    ∃ D : MonRealDAG m (WithBot ℤ),
      D.binCount ≤ k * max 1 (d - 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) →
        ((0 : ℤ) : WithBot ℤ) ≤ D.eval u) ∧
      (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
        ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval v) := by
  classical
  obtain ⟨hder, j₀, hj₀⟩ := h
  have build (t : ℕ) (ht : t ≤ k) :
      ∃ P : MonRealPrefix m (WithBot ℤ), P.binCount ≤ t * max 1 (d - 1) ∧
        ∀ j : Fin k, j.val < t → ∃ f, HasSignal P f ∧ SemWireInv ΓA ΓB (I j) f := by
    induction t with
    | zero => exact ⟨⟨0, fun i => i.elim0⟩, by simp [MonRealPrefix.binCount], fun _ h => by omega⟩
    | succ t ih =>
      obtain ⟨P, hP, prev⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨f, ⟨Q, hQ, keep, hf⟩, hinv⟩ := append_semantic_line hpos hsize hder P ⟨t, ht⟩ prev
      refine ⟨Q, (hQ.trans (Nat.add_le_add_right hP _)).trans_eq (Nat.succ_mul _ _).symm,
        fun i hi => ?_⟩
      by_cases hlt : i.val < t
      · obtain ⟨g, hg, hg'⟩ := prev i hlt
        exact ⟨g, keep g hg, hg'⟩
      · exact (Fin.ext (show i.val = t by omega) : i = ⟨t, ht⟩) ▸ ⟨f, hf, hinv⟩
  obtain ⟨P, hP, prev⟩ := build k le_rfl
  obtain ⟨f, ⟨w, hw⟩, hinv⟩ := prev j₀ j₀.isLt
  let g : MonRealGate m (WithBot ℤ) P.size :=
    .unary w (semIneqFinalOp (I j₀)) (semIneqFinalOp_mono (I j₀))
  let D := (P.snoc g).toDAG P.size (Nat.lt_succ_self _)
  have heval (x : Fin m → Bool) : D.eval x = semIneqFinalOp (I j₀) (f x) := by
    rw [show D.eval x = _ from (P.snoc g).eval_toDAG P.size (Nat.lt_succ_self P.size) x,
      P.evalWire_snoc_last]
    simp only [g, hw]
  refine ⟨D, (P.binCount_snoc g).trans_le hP, fun u q hq => ?_, fun v r hr hle => ?_⟩
  · obtain ⟨val, hv, hval⟩ := exists_coe_of_coe_le (hinv.1 u q hq)
    have hex : ∃ q : Y → Bool, negLhsY (I j₀) q ≤ val := ⟨q, hval⟩
    simp [heval, hv, semIneqFinalOp, hex]
  · rw [heval] at hle
    cases hv : f v with
    | bot => simp [hv, semIneqFinalOp] at hle
    | coe val =>
      simp only [hv, semIneqFinalOp] at hle
      split_ifs at hle with hex
      · obtain ⟨q, hq⟩ := hex
        have := hinv.2 v r hr val hv
        exact hj₀.subset ((holds_iff_negLhs (I j₀) v q r).2 (by omega))
      · exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe 0))

/-- With nonnegative shared coefficients on the left, a refutation with `k` lines and `m`
shared variables yields a monotone separator without any support restriction. -/
public theorem IsSemanticRefutation.exists_monRealDAG_optInt_of_nonneg :
    ∃ D : MonRealDAG m (WithBot ℤ),
      D.binCount ≤ k * max 1 (m - 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) →
        ((0 : ℤ) : WithBot ℤ) ≤ D.eval u) ∧
      (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
        ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval v) :=
  IsSemanticRefutation.exists_monRealDAG_optInt_of_support_le (d := m) h hpos fun _ _ =>
    (card_filter_le _ _).trans (by simp)

/-- Unit-support specialization used for the Clique–Coloring lower bound. -/
public theorem IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport
    (hunit : ∀ E ∈ ΓA, ∀ i₁ i₂ : Fin m,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) :
    ∃ D : MonRealDAG m (WithBot ℤ),
      D.binCount ≤ k ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) →
        ((0 : ℤ) : WithBot ℤ) ≤ D.eval u) ∧
      (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) →
        ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval v) := by
  simpa using IsSemanticRefutation.exists_monRealDAG_optInt_of_support_le h hpos fun E hE =>
    card_le_one.mpr fun i hi j hj => hunit E hE i j (mem_filter.mp hi).2 (mem_filter.mp hj).2

end Interpolation

/-! ### Exponential Lower Bounds for Semantic Cutting Planes on Clique–Coloring -/

private theorem exists_monRealDAG_of_isSemanticRefutation_cliqueColoring {n k r m : ℕ}
    {I : Fin m → Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))}
    (h : IsSemanticRefutation
      (SemanticDerivation.initSets
        ((fun E => {σ | E.Holds σ}) '' (CNF.clique n k).toIneqs)
        ((fun F => {σ | F.Holds σ}) '' (CNF.coloring n r).toIneqs))
      (fun j => {σ | (I j).Holds σ})) :
    ∃ D : MonRealDAG (edgeCount n) (WithBot ℤ),
      D.binCount ≤ m ∧
      (∀ x, clique n k x = true → ((0 : ℤ) : WithBot ℤ) ≤ D.eval x) ∧
      (∀ x, (graph x).Colorable r → ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval x) := by
  obtain ⟨hpos, hunit⟩ := CNF.clique_toIneqs_unit_monotone n k
  obtain ⟨D, hbin, hA, hB⟩ :=
    IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport h hpos hunit
  refine ⟨D, hbin, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq⟩ := (CNF.exists_eval_clique_iff x).2 hx
    exact hA x q ((CNF.holds_toIneqs_iff (Sum.elim x q) _).2 hq)
  · obtain ⟨z, hz⟩ := (CNF.exists_eval_coloring_iff x).2 hx
    exact hB x z ((CNF.holds_toIneqs_iff (Sum.elim x z) _).2 hz)

/-- **Unconditional exponential lower bound for canonical `Cslib.Logic.PL.IsSemanticRefutation`
over arbitrary unbounded-coefficient `Ineq` lines on `CNF.clique` vs. `CNF.coloring`**
[FilmusHrubesLauria2016], [Pudlak1997], [Krajicek1997]. Every canonical `k`-line semantic
refutation of `(CNF.clique (rpN t) (rpK t)).toIneqs` and
`(CNF.coloring (rpN t) (rpK t - 1)).toIneqs` using arbitrary integer linear inequalities satisfies
`2 ^ (2 * rpR t) ≤ k`. -/
public theorem two_pow_le_of_isSemanticRefutation_ineq_cliqueColoring {t k : ℕ} (ht : 1 ≤ t)
    {I : Fin k → Ineq (Fin (edgeCount (rpN t)) ⊕
      (Fin (rpK t) × Fin (rpN t) ⊕ Fin (rpN t) × Fin (rpK t - 1)))}
    (h : IsSemanticRefutation
      (SemanticDerivation.initSets
        ((fun E => {σ | E.Holds σ}) '' (CNF.clique (rpN t) (rpK t)).toIneqs)
        ((fun F => {σ | F.Holds σ}) '' (CNF.coloring (rpN t) (rpK t - 1)).toIneqs))
      (fun j => {σ | (I j).Holds σ})) :
    2 ^ (2 * rpR t) ≤ k := by
  obtain ⟨D, hbin, hA, hB⟩ := exists_monRealDAG_of_isSemanticRefutation_cliqueColoring h
  exact (monRealDAG_clique_coloring_exp_lb ht D ((0 : ℤ) : WithBot ℤ) hA hB).trans hbin

/-- No `PolynomiallyBounded` function of `edgeCount (rpN t)` upper-bounds the line count of
canonical `Cslib.Logic.PL.IsSemanticRefutation` refutations of `CNF.clique` vs. `CNF.coloring`
using arbitrary unbounded-coefficient `Ineq` lines [FilmusHrubesLauria2016], [Pudlak1997],
[Krajicek1997]. -/
public theorem not_exists_polynomiallyBounded_isSemanticRefutation_cliqueColoring :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ t ≥ 1,
        ∃ (k : ℕ)
          (I : Fin k → Ineq (Fin (edgeCount (rpN t)) ⊕
            (Fin (rpK t) × Fin (rpN t) ⊕ Fin (rpN t) × Fin (rpK t - 1)))),
          k ≤ f (edgeCount (rpN t)) ∧
          IsSemanticRefutation
            (SemanticDerivation.initSets
              ((fun E => {σ | E.Holds σ}) '' (CNF.clique (rpN t) (rpK t)).toIneqs)
              ((fun F => {σ | F.Holds σ}) '' (CNF.coloring (rpN t) (rpK t - 1)).toIneqs))
            (fun j => {σ | (I j).Holds σ}) := by
  rintro ⟨f, hf, hfam⟩
  refine not_exists_polynomiallyBounded_monRealDAG_cliqueColoring ⟨f, hf, fun t ht => ?_⟩
  obtain ⟨k, I, hk, href⟩ := hfam t ht
  obtain ⟨D, hbin, hA, hB⟩ := exists_monRealDAG_of_isSemanticRefutation_cliqueColoring href
  exact ⟨WithBot ℤ, inferInstance, D, ((0 : ℤ) : WithBot ℤ), hbin.trans hk, hA, hB⟩

/-! ### Necessity of Shared-Variable Monotonicity -/

/-- Dropping the shared-coefficient nonnegativity hypothesis `0 ≤ E.coeff (.inl i)` in
`IsSemanticRefutation.exists_monRealDAG_optInt_of_nonneg` (even when `ΓA` has unit shared
support) admits a 3-line canonical `IsSemanticRefutation` over `Ineq` for which no `MonRealDAG 1 V`
over any `[Preorder V]` separates `ΓA` from `ΓB`. -/
public theorem exists_isSemanticRefutation_not_exists_monRealDAG_of_nonmonotone :
    ∃ (ΓA ΓB : Set (Ineq (Fin 1 ⊕ Empty)))
      (I : Fin 3 → Ineq (Fin 1 ⊕ (Empty ⊕ Empty))),
      (∀ E ∈ ΓA, ∀ i₁ i₂ : Fin 1,
        E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂) ∧
      IsSemanticRefutation
        (SemanticDerivation.initSets
          ((fun E => {σ | E.Holds σ}) '' ΓA)
          ((fun F => {σ | F.Holds σ}) '' ΓB))
        (fun j => {σ | (I j).Holds σ}) ∧
      (∃ u q, ∀ E ∈ ΓA, E.Holds (Sum.elim u q)) ∧
      (∃ v r, ∀ F ∈ ΓB, F.Holds (Sum.elim v r)) ∧
      ∀ (V : Type*) [Preorder V] (D : MonRealDAG 1 V) (tau : V),
        ¬ ((∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → tau ≤ D.eval u) ∧
           (∀ v r, (∀ F ∈ ΓB, F.Holds (Sum.elim v r)) → ¬ tau ≤ D.eval v)) := by
  let E₀ : Ineq (Fin 1 ⊕ Empty) := ⟨Finsupp.single (.inl 0) (-1), 0⟩
  let F₀ : Ineq (Fin 1 ⊕ Empty) := ⟨Finsupp.single (.inl 0) 1, 1⟩
  let I : Fin 3 → Ineq (Fin 1 ⊕ (Empty ⊕ Empty))
    | 0 => E₀.relabel (Sum.map id Sum.inl)
    | 1 => F₀.relabel (Sum.map id Sum.inr)
    | 2 => Ineq.contra
  have hE₀ : E₀.Holds (Sum.elim (fun _ => false) Empty.elim) := by
    simp only [E₀, Ineq.Holds, Ineq.lhs_mk_single]
    decide
  have hF₀ : F₀.Holds (Sum.elim (fun _ => true) Empty.elim) := by
    simp only [F₀, Ineq.Holds, Ineq.lhs_mk_single]
    decide
  refine ⟨{E₀}, {F₀}, I, fun _ _ i₁ i₂ _ _ => Subsingleton.elim i₁ i₂, ?_,
    ⟨fun _ => false, Empty.elim, fun _ h => h ▸ hE₀⟩,
    ⟨fun _ => true, Empty.elim, fun _ h => h ▸ hF₀⟩,
    fun _ _ D _ ⟨hL, hR⟩ => hR (fun _ => true) Empty.elim (fun _ h => h ▸ hF₀)
      ((hL (fun _ => false) Empty.elim fun _ h => h ▸ hE₀).trans
        (D.eval_mono fun _ => Bool.false_le _))⟩
  refine ⟨fun j => ?_, 2, Set.eq_empty_iff_forall_notMem.2 Ineq.not_holds_contra⟩
  match j with
  | 0 => exact Or.inl (Or.inl ⟨{σ | E₀.Holds σ}, ⟨E₀, rfl, rfl⟩, (setOf_holds_relabel_inl E₀).symm⟩)
  | 1 => exact Or.inl (Or.inr ⟨{σ | F₀.Holds σ}, ⟨F₀, rfl, rfl⟩, (setOf_holds_relabel_inr F₀).symm⟩)
  | 2 =>
    refine Or.inr (Or.inr ⟨0, 1, by decide, by decide, ?_⟩)
    rintro σ ⟨h0, h1⟩
    have h0' : E₀.Holds (σ ∘ Sum.map id Sum.inl) := by
      simpa [I, setOf_holds_relabel_inl, SemanticDerivation.leftCylinder] using h0
    have h1' : F₀.Holds (σ ∘ Sum.map id Sum.inr) := by
      simpa [I, setOf_holds_relabel_inr, SemanticDerivation.rightCylinder] using h1
    simp only [E₀, F₀, Ineq.Holds, Ineq.lhs_mk_single, Function.comp_apply, Sum.map_inl,
      id_eq] at h0' h1'
    cases h : σ (.inl 0) <;> simp_all

end Cslib.Logic.PL.CuttingPlanes
