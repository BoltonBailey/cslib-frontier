/-
Copyright (c) 2026 Michael Amir, Alexey Cherepanov, Samuel Schlesinger, Colin Wilkinson,
Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Alexey Cherepanov, Samuel Schlesinger, Colin Wilkinson, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoringLowerBound
import CslibFrontier.Logics.Propositional.CuttingPlanes.CoefficientSize
import CslibFrontier.Logics.Propositional.CuttingPlanes.DivTwo
import CslibFrontier.Logics.Propositional.CuttingPlanes.Interpolation
import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneRealGeneral
import CslibFrontier.Logics.Propositional.CuttingPlanes.Resolution
import CslibFrontier.Logics.Propositional.CuttingPlanes.SemanticLowerBound
import CslibFrontier.Logics.Propositional.LineProof.SemanticDerivation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for real cutting planes, lower bounds, coefficient size, and CP₂ -/

set_option linter.privateModule false

/-! ## Logics/Propositional/CuttingPlanes/MonotoneReal.lean -/

section
/-!
# Tests for `CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal`

Concrete witnesses exercising `MonRealDAG`, `binCount`, `evalWire_*`, `eval_mono`,
`monRealDAG_clique_coloring_exp_lb`, `monRealDAG_clique_coloring_exp_lb_of_le`,
`monRealDAG_clique_coloring_log_lb`, and
`not_exists_polynomiallyBounded_monRealDAG_cliqueColoring` over `ℤ` and `ℝ`.
-/

namespace CslibFrontierTests.CuttingPlanesMonotoneReal

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique
open Cslib.Logic.PL.CuttingPlanes

/-- 4-gate `MonRealDAG` over `ℤ` computing `2 * x₀ + x₁` with 1 binary gate. -/
private def sampleDAG : MonRealDAG 2 ℤ where
  size := 4
  hPos := by decide
  gates
    | ⟨0, _⟩ => .var 0 0 1 (by omega)
    | ⟨1, _⟩ => .var 1 0 1 (by omega)
    | ⟨2, _⟩ => .unary ⟨0, Nat.zero_lt_two⟩ (fun v => 2 * v) fun _ _ h => by
        dsimp only
        omega
    | ⟨3, _⟩ => .bin ⟨2, Nat.lt_succ_self 2⟩ ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩
        (· + ·) fun _ _ _ _ h1 h2 => by omega

example : sampleDAG.binCount = 1 := by
  decide

example : sampleDAG.binCount ≤ sampleDAG.size :=
  sampleDAG.binCount_le_size

private theorem eval_sampleDAG (x : Fin 2 → Bool) :
    sampleDAG.eval x = 2 * (if x 0 then (1 : ℤ) else 0) + (if x 1 then 1 else 0) := by
  change sampleDAG.evalWire x ⟨3, by decide⟩ = _
  rw [sampleDAG.evalWire_bin x ⟨3, by decide⟩ ⟨2, Nat.lt_succ_self 2⟩
      ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩ (· + ·) _ rfl,
    sampleDAG.evalWire_unary x ⟨2, by decide⟩ ⟨0, Nat.zero_lt_two⟩ (fun v => 2 * v) _ rfl,
    sampleDAG.evalWire_var x ⟨0, by decide⟩ 0 0 1 _ rfl,
    sampleDAG.evalWire_var x ⟨1, by decide⟩ 1 0 1 _ rfl]

example : sampleDAG.eval ![false, false] = 0 := by
  rw [eval_sampleDAG]
  decide

example : sampleDAG.eval ![true, false] = 2 := by
  rw [eval_sampleDAG]
  decide

example : sampleDAG.eval ![true, true] = 3 := by
  rw [eval_sampleDAG]
  decide

example : sampleDAG.eval ![false, true] ≤ sampleDAG.eval ![true, true] :=
  sampleDAG.eval_mono fun i => by fin_cases i <;> decide

/-- Parameter schedule check at `t = 1`. -/
example : rpR 1 = 2 ∧ rpK 1 = 17 :=
  ⟨rfl, rfl⟩

/-- Instantiation of the sunflower exponential lower bound over `ℝ` at `t = 1`: any `MonRealDAG`
over `ℝ` separating `17`-cliques from `16`-colorable graphs on `rpN 1` vertices has `≥ 16` binary
gates. -/
example (D : MonRealDAG (edgeCount (rpN 1)) ℝ) (tau : ℝ)
    (hPos : ∀ x, clique (rpN 1) (rpK 1) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x, (graph x).Colorable (rpK 1 - 1) → ¬ tau ≤ D.eval x) :
    16 ≤ D.binCount :=
  monRealDAG_clique_coloring_exp_lb (t := 1) le_rfl D tau hPos hNeg

/-- Instantiation of the all-`n` sunflower exponential lower bound at a non-schedule vertex count
`n = rpN 1 + 1`, confirming both `16 ≤ D.binCount` and the explicit `n / log² n` growth bound. -/
example (D : MonRealDAG (edgeCount (rpN 1 + 1)) ℝ) (tau : ℝ)
    (hPos : ∀ x, clique (rpN 1 + 1) (rpK (rpT (rpN 1 + 1))) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x, (graph x).Colorable (rpK (rpT (rpN 1 + 1)) - 1) → ¬ tau ≤ D.eval x) :
    16 ≤ D.binCount ∧
      rpN 1 + 1 < 737280 * (Nat.log 2 (rpN 1 + 1) + 2) ^ 2 * rpR (rpT (rpN 1 + 1)) ^ 8 := by
  have h := monRealDAG_clique_coloring_exp_lb_of_le (n := rpN 1 + 1) (Nat.le_succ _) D tau hPos hNeg
  have ht1 : 1 ≤ rpT (rpN 1 + 1) :=
    (rpT_rpN 1).symm.trans_le (rpT_mono (Nat.le_succ (rpN 1)))
  have h16 : 16 ≤ 2 ^ (2 * rpR (rpT (rpN 1 + 1))) := by
    have hr : 2 ≤ rpR (rpT (rpN 1 + 1)) := by
      change 2 ^ 1 ≤ 2 ^ rpT (rpN 1 + 1)
      exact Nat.pow_le_pow_right (by omega) ht1
    exact (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨h16.trans h.1, h.2⟩

/-- Instantiation of the logarithmic-clique lower bound over `ℤ` at `m = 11`. -/
example (D : MonRealDAG (edgeCount (2 ^ (4 * 11 ^ 2 + 1))) ℤ) (tau : ℤ)
    (hPos : ∀ x, clique (2 ^ (4 * 11 ^ 2 + 1)) (4 * 11 ^ 2 + 1) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x, (graph x).Colorable (4 * 11 ^ 2) → ¬ tau ≤ D.eval x) :
    2 ^ (11 ^ 3) ≤ D.binCount :=
  monRealDAG_clique_coloring_log_lb (m := 11) le_rfl D tau hPos hNeg

/-- Superpolynomial separation holds along `rpN t` across all `[LinearOrder V]`. -/
example : ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
    ∀ t ≥ 1, ∃ (V : Type) (_ : LinearOrder V)
      (D : MonRealDAG (edgeCount (rpN t)) V) (tau : V),
      D.binCount ≤ f (edgeCount (rpN t)) ∧
      (∀ x, clique (rpN t) (rpK t) x = true → tau ≤ D.eval x) ∧
      (∀ x, (graph x).Colorable (rpK t - 1) → ¬ tau ≤ D.eval x) :=
  not_exists_polynomiallyBounded_monRealDAG_cliqueColoring

end CslibFrontierTests.CuttingPlanesMonotoneReal
end

/-! ## Logics/Propositional/CuttingPlanes/MonotoneRealGeneral.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CuttingPlanes.MonotoneRealGeneral

open Cslib.Logic.PL.CuttingPlanes Finset

/-- The all-`true` input vector on `Fin 3`. -/
def uVec : Fin 3 → Bool := ![true, true, true]

/-- The three Hamming-weight-`2` input vectors on `Fin 3`. -/
def vVecs : Fin 3 → Fin 3 → Bool := fun i j => decide (j ≠ i)

/-- Explicit 3-way conjunction circuit with `2` binary gates separating `uVec` from `vVecs`. -/
def and3DAG : MonRealDAG 3 Bool :=
  let g0 : MonRealGate 3 Bool 0 := .var 0 false true (by decide)
  let g1 : MonRealGate 3 Bool 1 := .var 1 false true (by decide)
  let g2 : MonRealGate 3 Bool 2 := .var 2 false true (by decide)
  let g3 : MonRealGate 3 Bool 3 := .bin ⟨0, by decide⟩ ⟨1, by decide⟩ (· && ·)
    (by intro a₁ a₂ b₁ b₂ ha hb; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all)
  let g4 : MonRealGate 3 Bool 4 := .bin ⟨3, by decide⟩ ⟨2, by decide⟩ (· && ·)
    (by intro a₁ a₂ b₁ b₂ ha hb; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all)
  { size := 5
    hPos := by decide
    gates := fun i => match i with
      | ⟨0, _⟩ => g0
      | ⟨1, _⟩ => g1
      | ⟨2, _⟩ => g2
      | ⟨3, _⟩ => g3
      | ⟨4, _⟩ => g4 }

private theorem eval_and3DAG (x : Fin 3 → Bool) :
    and3DAG.eval x = (x 0 && x 1 && x 2) := by
  change and3DAG.evalWire x ⟨4, by decide⟩ = _
  rw [and3DAG.evalWire_bin x ⟨4, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ (· && ·) _ rfl]
  rw [and3DAG.evalWire_bin x ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (· && ·) _ rfl]
  rw [and3DAG.evalWire_var x ⟨0, by decide⟩ 0 false true (by decide) rfl]
  rw [and3DAG.evalWire_var x ⟨1, by decide⟩ 1 false true (by decide) rfl]
  rw [and3DAG.evalWire_var x ⟨2, by decide⟩ 2 false true (by decide) rfl]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- `and3DAG` has `binCount = 2` and separates `U` (`≥ true`) from `V` (`< true`). -/
example :
    and3DAG.binCount = 2 ∧
    (∀ _a ∈ (Finset.univ : Finset Unit), true ≤ and3DAG.eval uVec) ∧
    (∀ b ∈ (Finset.univ : Finset (Fin 3)), and3DAG.eval (vVecs b) < true) := by
  refine ⟨by decide, fun _ _ => by rw [eval_and3DAG]; decide, fun b _ => ?_⟩
  rw [eval_and3DAG]
  fin_cases b <;> decide

/-- Every `MonRealDAG 3 Bool` separating `U` (`true`) from `V` (`false`) requires at least one
binary gate (`1 ≤ D.binCount`), proved via `monRealDAG_separating_binCount_lower_bound`. -/
example (D : MonRealDAG 3 Bool)
    (hU : ∀ _ : Unit, true ≤ D.eval uVec)
    (hV : ∀ b : Fin 3, D.eval (vVecs b) < true) :
    1 ≤ D.binCount := by
  have hlb := monRealDAG_separating_binCount_lower_bound (m := 3) (r := 1) (p := 2)
    (capU := 1) (capV := 0) (cap1 := 1)
    (uMap := fun _ : Unit => uVec) (vMap := vVecs)
    (U := Finset.univ) (V := Finset.univ) (τ := true)
    (le_refl 1) (le_refl 2)
    (fun _ _ => (Finset.card_filter_le _ _).trans (by simp))
    (fun T hT => by
      have hsub : (Finset.univ.filter fun b : Fin 3 => ∀ c ∈ T, vVecs b c = false) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        have hbf := (Finset.mem_filter.1 hb).2
        have hTsub : T ⊆ {b} := fun c hc => by
          have h := hbf c hc
          simp only [vVecs, decide_eq_false_iff_not, ne_eq, not_not] at h
          exact Finset.mem_singleton.2 h
        have := (Finset.card_le_card hTsub).trans_eq (Finset.card_singleton b)
        omega
      simp [hsub])
    (fun c => by
      have hsub : (Finset.univ.filter fun b : Fin 3 => vVecs b c = false) ⊆ {c} := fun b hb => by
        have h := (Finset.mem_filter.1 hb).2
        simp only [vVecs, decide_eq_false_iff_not, ne_eq, not_not] at h
        exact Finset.mem_singleton.2 h.symm
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c))
    D (fun a _ => hU a) (fun b _ => hV b)
  simp only [Finset.card_univ, Fintype.card_unit, Fintype.card_fin] at hlb
  by_contra h0
  have hzero : D.binCount = 0 := by omega
  simp [hzero] at hlb

end CslibFrontierTests.Logics.Propositional.CuttingPlanes.MonotoneRealGeneral
end

/-! ## Logics/Propositional/CuttingPlanes/CliqueColoringLowerBound.lean -/

section
/-!
# Tests for `CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoringLowerBound`

Concrete witnesses exercising:

* `IsProof.exists_monRealDAG_int_of_unitShared` on an explicit cutting planes refutation over an
  infinite private variable type `Y = ℕ` using `hyp`, `nonneg`, `add`, `smul`, and rounded `div`,
  witnessing strict separation between a `ΓA`-extendible input and a `ΓB`-extendible input;
* paired non-vacuity and nontrivial lower bound (`16 ≤ s`) for
  `two_pow_le_of_refutableInSize_cliqueColoring` at `t = 1`;
* instantiation of `not_exists_polynomiallyBounded_refutableInSize_cliqueColoring` against the
  cubic bound `m ^ 3`.
-/

namespace CslibFrontierTests.CuttingPlanesCliqueColoringLowerBound

open Cslib Cslib.BitString.Graph Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

/-- Concrete unrestricted-weight interpolation witness over infinite `Y = ℕ` exercising `hyp`
(both unit and zero shared support in `ΓA`, and `ΓB`), `nonneg`, `add`, `smul` (`3`), and rounded
`div` (`5`, rounding `⌈3 / 5⌉ = 1`): produces a `MonRealDAG 1 ℤ` of size at most `10` strictly
separating `![true]` (`0 ≤ D.eval ![true]`) from `![false]` (`D.eval ![false] < 0`). -/
example :
    ∃ D : MonRealDAG 1 ℤ, D.size ≤ 10 ∧ 0 ≤ D.eval ![true] ∧ D.eval ![false] < 0 := by
  let E₁ : Ineq (Fin 1 ⊕ ℕ) :=
    Ineq.nonneg (.inl 0) + Ineq.nonneg (.inr 0) + Ineq.contra
  let E₂ : Ineq (Fin 1 ⊕ ℕ) := Ineq.leOne (.inr 0) + Ineq.contra
  let F : Ineq (Fin 1 ⊕ Unit) :=
    Ineq.leOne (.inl 0) + Ineq.leOne (.inr ()) + (2 : ℕ) • Ineq.contra
  let ΓA : Set (Ineq (Fin 1 ⊕ ℕ)) := {E₁, E₂}
  let ΓB : Set (Ineq (Fin 1 ⊕ Unit)) := {F}
  let Γ := Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪ Ineq.relabel (Sum.map id Sum.inr) '' ΓB
  let L₁ : Ineq (Fin 1 ⊕ (ℕ ⊕ Unit)) := E₁.relabel (Sum.map id Sum.inl)
  let L₂ : Ineq (Fin 1 ⊕ (ℕ ⊕ Unit)) := E₂.relabel (Sum.map id Sum.inl)
  let L₃ : Ineq (Fin 1 ⊕ (ℕ ⊕ Unit)) := F.relabel (Sum.map id Sum.inr)
  let L₄ : Ineq (Fin 1 ⊕ (ℕ ⊕ Unit)) := Ineq.nonneg (.inr (.inr ()))
  let L₅ := L₁ + L₂
  let L₆ := L₃ + L₄
  let L₇ := (3 : ℕ) • L₅
  let L₈ := (3 : ℕ) • L₆
  let L₉ := L₇ + L₈
  have hL₉_coeff : L₉.coeff = 0 := by
    simp only [L₉, L₇, L₈, L₅, L₆, L₁, L₂, L₃, L₄, E₁, E₂, F, Ineq.relabel_add, Ineq.relabel_nsmul,
      Ineq.relabel_nonneg, Ineq.relabel_leOne, Ineq.relabel_contra, Ineq.coeff_add,
      Ineq.coeff_nsmul, Ineq.coeff_nonneg, Ineq.coeff_leOne, Ineq.coeff_contra, add_zero,
      smul_zero, Sum.map_inl, Sum.map_inr, id_eq, Finsupp.single_neg]
    abel
  have hdiv_eq : L₉.div 5 = Ineq.contra := by
    ext v
    · simp [Ineq.coeff_div, hL₉_coeff]
    · simp [L₉, L₇, L₈, L₅, L₆, L₁, L₂, L₃, L₄, E₁, E₂, F, Ineq.bound_div]
  have hdvd : ∀ v, (5 : ℤ) ∣ L₉.coeff v := by
    intro v
    rw [hL₉_coeff]
    exact dvd_zero _
  have hproof : IsProof Γ [L₉.div 5, L₉, L₈, L₇, L₆, L₅, L₄, L₃, L₂, L₁] := by
    refine (((((((((IsProof.nil.hyp (Or.inl ⟨E₁, Or.inl rfl, rfl⟩)).hyp
      (Or.inl ⟨E₂, Or.inr rfl, rfl⟩)).hyp
      (Or.inr ⟨F, rfl, rfl⟩)).nonneg _).add
      (by simp) (by simp)).add
      (by simp) (by simp [L₄])).smul 3 (by decide)
      (by simp [L₅])).smul 3 (by decide)
      (by simp [L₆])).add
      (by simp [L₇]) (by simp [L₈])).div 5 (by decide) hdvd (by simp [L₉])
  have hpos : ∀ E ∈ ΓA, ∀ i : Fin 1, 0 ≤ E.coeff (.inl i) := by
    rintro E (rfl | rfl) i
    · fin_cases i
      simp [E₁]
    · simp [E₂]
  have hunit : ∀ E ∈ ΓA, ∀ i₁ i₂ : Fin 1,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂ :=
    fun _ _ i₁ i₂ _ _ => Subsingleton.elim i₁ i₂
  obtain ⟨D, hsz, hA, hB⟩ := hproof.exists_monRealDAG_int_of_unitShared
    (hdiv_eq ▸ List.mem_cons_self) hpos hunit
  have hcontra : ∀ {V : Type} (σ : V → Bool), (Ineq.contra : Ineq V).lhs σ = 0 := fun _ => by
    simp [Ineq.lhs_eq_finsuppSum]
  have hleOne : ∀ {V : Type} (σ : V → Bool) (v : V), (Ineq.leOne v).lhs σ = -(σ v).toInt :=
    fun σ v => by rw [Ineq.leOne, Ineq.lhs_mk_single, neg_one_mul]
  refine ⟨D, hsz, hA ![true] (fun _ => false) ?_, ?_⟩
  · rintro E (rfl | rfl)
    · simp [E₁, Ineq.Holds, Ineq.nonneg, hcontra]
    · simp [E₂, Ineq.Holds, hleOne, hcontra]
  · have hnot := hB ![false] (fun _ => false) (by
      rintro _ rfl
      simp [F, Ineq.Holds, hleOne, hcontra])
    omega

/-- Paired non-vacuity and nontrivial lower bound at `t = 1`: `(CNF.cliqueColoring (rpN 1)
(rpK 1) (rpK 1 - 1)).toIneqs` admits a finite-size cutting planes refutation, and every refutation
size `s` satisfies `16 ≤ s`. -/
example :
    ∃ s, RefutableInSize (CNF.cliqueColoring (rpN 1) (rpK 1) (rpK 1 - 1)).toIneqs s ∧ 16 ≤ s := by
  have hk : rpK 1 - 1 < rpK 1 := by decide
  obtain ⟨s, hs⟩ := exists_refutableInSize_iff_not_satisfiable.2
    (CNF.not_satisfiable_cliqueColoring hk)
  exact ⟨s, hs, two_pow_le_of_refutableInSize_cliqueColoring le_rfl hs⟩

/-- No cubic bound `edgeCount (rpN t) ^ 3` upper-bounds cutting planes refutation size for
`CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)`. -/
example :
    ¬ ∀ t ≥ 1, RefutableInSize (CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)).toIneqs
      (edgeCount (rpN t) ^ 3) := fun h =>
  not_exists_polynomiallyBounded_refutableInSize_cliqueColoring
    ⟨fun m => m ^ 3, ⟨3, Filter.Eventually.of_forall fun _ => le_rfl⟩, h⟩

end CslibFrontierTests.CuttingPlanesCliqueColoringLowerBound
end

/-! ## Logics/Propositional/CuttingPlanes/SemanticLowerBound.lean -/

section
/-!
# Tests for `CslibFrontier.Logics.Propositional.CuttingPlanes.SemanticLowerBound`

Concrete witnesses exercising:

* `IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport` on a 3-line semantic cutting planes
  refutation over infinite private variable types `Y = ℕ` and `Z = ℕ` (confirming no finiteness
  hypothesis is required), yielding a `MonRealDAG 1 (WithBot ℤ)` with `D.binCount ≤ 3` strictly
  separating `![true]` from `![false]`;
* `IsSemanticRefutation.exists_monRealDAG_optInt_of_nonneg` on a two-coordinate left axiom,
  separating exactly the inputs satisfying Boolean OR.
* paired non-vacuity and nontrivial lower bound (`16 ≤ k`) at `t = 1` for
  `two_pow_le_of_isSemanticRefutation_ineq_cliqueColoring`, constructing an actual semantic
  refutation via `LineProof.toSemanticRefutation`;
* concrete cubic-bound instantiation (`edgeCount (rpN t) ^ 3`) of
  `not_exists_polynomiallyBounded_isSemanticRefutation_cliqueColoring`.
-/

namespace CslibFrontierTests.CuttingPlanesSemanticLowerBound

open Cslib Cslib.BitString.Graph Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

private theorem refutePair {m : ℕ} (E₀ F₀ : Ineq (Fin m ⊕ ℕ))
    (h : ∀ σ : Fin m ⊕ (ℕ ⊕ ℕ) → Bool,
      E₀.Holds (σ ∘ Sum.map id Sum.inl) → F₀.Holds (σ ∘ Sum.map id Sum.inr) → False) :
    ∃ I : Fin 3 → Ineq (Fin m ⊕ (ℕ ⊕ ℕ)), IsSemanticRefutation
      (SemanticDerivation.initSets
        ((fun E : Ineq (Fin m ⊕ ℕ) => {σ | E.Holds σ}) '' {E₀})
        ((fun F : Ineq (Fin m ⊕ ℕ) => {σ | F.Holds σ}) '' {F₀}))
      (fun j => {σ | (I j).Holds σ}) := by
  let I : Fin 3 → Ineq (Fin m ⊕ (ℕ ⊕ ℕ))
    | ⟨0, _⟩ => E₀.relabel (Sum.map id Sum.inl)
    | ⟨1, _⟩ => F₀.relabel (Sum.map id Sum.inr)
    | ⟨2, _⟩ => Ineq.contra
  refine ⟨I, ?_⟩
  refine ⟨fun j => ?_, ⟨2, by decide⟩, Set.eq_empty_iff_forall_notMem.2 Ineq.not_holds_contra⟩
  match j with
  | ⟨0, _⟩ =>
    exact Or.inl (Or.inl ⟨{σ | E₀.Holds σ}, ⟨E₀, rfl, rfl⟩, (setOf_holds_relabel_inl E₀).symm⟩)
  | ⟨1, _⟩ =>
    exact Or.inl (Or.inr ⟨{σ | F₀.Holds σ}, ⟨F₀, rfl, rfl⟩, (setOf_holds_relabel_inr F₀).symm⟩)
  | ⟨2, _⟩ =>
    refine Or.inr (Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide +revert, by decide +revert,
      ?_⟩)
    rintro σ ⟨h0, h1⟩
    have h0' : E₀.Holds (σ ∘ Sum.map id Sum.inl) := by
      simpa [I, setOf_holds_relabel_inl, SemanticDerivation.leftCylinder] using h0
    have h1' : F₀.Holds (σ ∘ Sum.map id Sum.inr) := by
      simpa [I, setOf_holds_relabel_inr, SemanticDerivation.rightCylinder] using h1
    exact (h σ h0' h1').elim

/-- Concrete 3-line semantic Cutting Planes refutation over infinite private types `Y = ℕ` and
`Z = ℕ` (`2 * x₀ ≥ 1` and `-3 * x₀ ≥ 0` semantically imply `Ineq.contra`), producing a
`MonRealDAG 1 (WithBot ℤ)` with `D.binCount ≤ 3` strictly separating `![true]` from `![false]`. -/
example :
    ∃ D : MonRealDAG 1 (WithBot ℤ),
      D.binCount ≤ 3 ∧ ((0 : ℤ) : WithBot ℤ) ≤ D.eval ![true] ∧
        ¬ ((0 : ℤ) : WithBot ℤ) ≤ D.eval ![false] := by
  let E₀ : Ineq (Fin 1 ⊕ ℕ) := ⟨Finsupp.single (.inl 0) 2, 1⟩
  let F₀ : Ineq (Fin 1 ⊕ ℕ) := ⟨Finsupp.single (.inl 0) (-3), 0⟩
  obtain ⟨I, hsem⟩ := refutePair E₀ F₀ (by
    intro σ h0' h1'
    dsimp only [E₀, F₀] at h0' h1'
    rw [Ineq.Holds, Ineq.lhs_mk_single] at h0' h1'
    dsimp only [Function.comp_apply, Sum.map_inl, id_eq] at h0' h1'
    cases hb : σ (.inl 0) <;> rw [hb] at h0' h1' <;>
      simp only [Bool.toInt_false, Bool.toInt_true] at h0' h1' <;> omega)
  have hpos : ∀ E ∈ ({E₀} : Set (Ineq (Fin 1 ⊕ ℕ))), ∀ i : Fin 1, 0 ≤ E.coeff (.inl i) := by
    rintro _ rfl i
    fin_cases i
    simp [E₀]
  have hunit : ∀ E ∈ ({E₀} : Set (Ineq (Fin 1 ⊕ ℕ))), ∀ i₁ i₂ : Fin 1,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂ :=
    fun _ _ i₁ i₂ _ _ => Subsingleton.elim i₁ i₂
  obtain ⟨D, hbin, hA, hB⟩ :=
    IsSemanticRefutation.exists_monRealDAG_optInt_of_unitSupport hsem hpos hunit
  refine ⟨D, hbin, hA ![true] (fun _ => false) ?_, hB ![false] (fun _ => false) ?_⟩
  · rintro _ rfl
    dsimp only [E₀]
    rw [Ineq.Holds, Ineq.lhs_mk_single]
    decide
  · rintro _ rfl
    dsimp only [F₀]
    rw [Ineq.Holds, Ineq.lhs_mk_single]
    decide

/-- A genuine two-coordinate left axiom gives the OR separator in the same three-gate
budget. The two private variable types remain infinite. -/
example :
    ∃ D : MonRealDAG 2 (WithBot ℤ), D.binCount ≤ 3 ∧
      ∀ x, ((0 : ℤ) : WithBot ℤ) ≤ D.eval x ↔ x 0 = true ∨ x 1 = true := by
  let E : Ineq (Fin 2 ⊕ ℕ) :=
    (⟨Finsupp.single (.inl 0) 1, 1⟩ : Ineq _) + ⟨Finsupp.single (.inl 1) 1, 0⟩
  let F : Ineq (Fin 2 ⊕ ℕ) :=
    (⟨Finsupp.single (.inl 0) (-1), 0⟩ : Ineq _) + ⟨Finsupp.single (.inl 1) (-1), 0⟩
  obtain ⟨I, hsem⟩ := refutePair E F (by
    intro σ ha hb
    simp only [E, F, Ineq.Holds, Ineq.bound_add, Ineq.lhs_add, Ineq.lhs_mk_single,
      Function.comp_apply, Sum.map_inl, id_eq] at ha hb
    omega)
  have hpos : ∀ A ∈ ({E} : Set (Ineq (Fin 2 ⊕ ℕ))), ∀ i : Fin 2, 0 ≤ A.coeff (.inl i) := by
    rintro _ rfl i
    fin_cases i <;> simp [E]
  obtain ⟨D, hD, hA, hB⟩ :=
    IsSemanticRefutation.exists_monRealDAG_optInt_of_nonneg hsem hpos
  refine ⟨D, by simpa using hD, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · by_contra! hn
    refine hB x (fun _ => false) ?_ hx
    rintro _ rfl
    simp only [F, Ineq.Holds, Ineq.bound_add, Ineq.lhs_add, Ineq.lhs_mk_single,
      Sum.elim_inl]
    revert hn
    cases x 0 <;> cases x 1 <;> decide
  · apply hA x (fun _ => false)
    rintro _ rfl
    simp only [E, Ineq.Holds, Ineq.bound_add, Ineq.lhs_add, Ineq.lhs_mk_single,
      Sum.elim_inl]
    revert hx
    cases x 0 <;> cases x 1 <;> decide

/-- Paired non-vacuity and nontrivial lower bound at `t = 1`: there exists a canonical semantic
Cutting Planes refutation of `(CNF.clique (rpN 1) (rpK 1)).toIneqs` and
`(CNF.coloring (rpN 1) (rpK 1 - 1)).toIneqs`, and every such refutation has `16 ≤ k` lines. -/
example :
    ∃ (k : ℕ)
      (I : Fin k → Ineq (Fin (edgeCount (rpN 1)) ⊕
        (Fin (rpK 1) × Fin (rpN 1) ⊕ Fin (rpN 1) × Fin (rpK 1 - 1)))),
      IsSemanticRefutation
        (SemanticDerivation.initSets
          ((fun E => {σ | E.Holds σ}) '' (CNF.clique (rpN 1) (rpK 1)).toIneqs)
          ((fun F => {σ | F.Holds σ}) '' (CNF.coloring (rpN 1) (rpK 1 - 1)).toIneqs))
        (fun j => {σ | (I j).Holds σ}) ∧ 16 ≤ k := by
  have hk : rpK 1 - 1 < rpK 1 := by decide
  obtain ⟨_, ls, hls, hc, -⟩ := exists_refutableInSize_iff_not_satisfiable.2
    (CNF.not_satisfiable_cliqueColoring (n := rpN 1) hk)
  rw [CNF.cliqueColoring, CNF.toIneqs_appendShared] at hls
  have hsem := (isProof_iff_lineProof.1 hls).toSemanticRefutation
    (models := fun J => {σ | J.Holds σ})
    (init := SemanticDerivation.initSets
      ((fun E => {σ | E.Holds σ}) '' (CNF.clique (rpN 1) (rpK 1)).toIneqs)
      ((fun F => {σ | F.Holds σ}) '' (CNF.coloring (rpN 1) (rpK 1 - 1)).toIneqs))
    (fun J hJ => by
      rcases hJ with ⟨E, hE, rfl⟩ | ⟨F, hF, rfl⟩
      · exact Or.inl ⟨_, ⟨E, hE, rfl⟩, (setOf_holds_relabel_inl E).symm⟩
      · exact Or.inr ⟨_, ⟨F, hF, rfl⟩, (setOf_holds_relabel_inr F).symm⟩)
    (fun _ hr => rules_premises_length_le hr)
    (fun _ hr _ hp => rules_sound hr hp)
    hc Ineq.not_holds_contra
  exact ⟨ls.reverse.length, fun j => ls.reverse[j], hsem,
    two_pow_le_of_isSemanticRefutation_ineq_cliqueColoring le_rfl hsem⟩

/-- No cubic function `edgeCount (rpN t) ^ 3` upper-bounds semantic Cutting Planes refutation line
count on `CNF.clique` vs. `CNF.coloring`. -/
example :
    ¬ ∀ t ≥ 1,
      ∃ (k : ℕ)
        (I : Fin k → Ineq (Fin (edgeCount (rpN t)) ⊕
          (Fin (rpK t) × Fin (rpN t) ⊕ Fin (rpN t) × Fin (rpK t - 1)))),
        k ≤ edgeCount (rpN t) ^ 3 ∧
        IsSemanticRefutation
          (SemanticDerivation.initSets
            ((fun E => {σ | E.Holds σ}) '' (CNF.clique (rpN t) (rpK t)).toIneqs)
            ((fun F => {σ | F.Holds σ}) '' (CNF.coloring (rpN t) (rpK t - 1)).toIneqs))
          (fun j => {σ | (I j).Holds σ}) := fun h =>
  not_exists_polynomiallyBounded_isSemanticRefutation_cliqueColoring
    ⟨fun m => m ^ 3, ⟨3, Filter.Eventually.of_forall fun _ => le_rfl⟩, h⟩

end CslibFrontierTests.CuttingPlanesSemanticLowerBound
end

/-! ## Logics/Propositional/CuttingPlanes/CoefficientSize.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CuttingPlanes.CoefficientSize

open Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

example :
    let I : Ineq (Fin 2) := ⟨Finsupp.single 0 3 + Finsupp.single 1 (-5), 7⟩
    I.l1Norm = 8 ∧ I.maxCoeff = 5 ∧ I.maxWeight = 7 ∧ I.coefficientBits = 11 := by
  intro I
  have hsup : I.coeff.support = {0, 1} := by
    ext v; fin_cases v <;> simp [I, Finsupp.mem_support_iff]
  have hmc : I.maxCoeff = 5 := by
    rw [Ineq.maxCoeff, hsup, Finset.sup_insert, Finset.sup_singleton]; simp [I]
  refine ⟨?_, hmc, ?_, ?_⟩
  · rw [Ineq.l1Norm_eq_sum, hsup, Finset.sum_pair (by decide)]; simp [I]
  · rw [Ineq.maxWeight, hmc]; decide
  · rw [Ineq.coefficientBits, Finsupp.sum, hsup, Finset.sum_pair (by decide)]
    simp only [I, add_apply, Finsupp.single_apply]
    norm_num [show Nat.log 2 7 = 2 by decide, show Nat.log 2 3 = 1 by decide,
      show Nat.log 2 5 = 2 by decide]

example :
    let c : Clause (Fin 2) := [(0, true), (1, false)]
    c.toIneq.maxCoeff ≤ 1 ∧ c.toIneq.maxWeight ≤ 3 ∧ c.toIneq.l1Norm ≤ 2 := by
  intro c
  have hw : c.width = 2 := by decide
  exact ⟨c.maxCoeff_toIneq_le, c.maxWeight_toIneq_le.trans (by omega),
    c.l1Norm_toIneq_le.trans (by omega)⟩

example :
    let ls : List (Ineq (Fin 1)) := [Ineq.nonneg 0, Ineq.leOne 0, Ineq.contra]
    maxWeight ls = 1 ∧ maxSupport ls = 1 ∧ bitSize ls = 10 ∧
      bitSize ls ≤ ls.length * ((maxSupport ls + 1) * (Nat.log 2 (maxWeight ls) + 2)) := by
  intro ls
  refine ⟨by simp [ls], by simp [ls, maxSupport, Ineq.nonneg, Ineq.leOne, Ineq.contra],
    by simp [ls], bitSize_le ls⟩

example :
    RefutableInSizeAndWeight (CNF.pigeonhole 2 1).toIneqs 18 5 ∧
      RefutableInBitSize (CNF.pigeonhole 2 1).toIneqs 216 := by
  refine ⟨by simpa using refutableInSizeAndWeight_pigeonhole (m := 2) (n := 1) (by decide), ?_⟩
  have h := refutableInBitSize_pigeonhole (m := 2) (n := 1) (by decide)
  rw [show (1 + 1) * (2 + 1) ^ 2 * ((2 * 1 + 1) * (Nat.log 2 (2 * 2 + 1) + 2)) = 216 by
    rw [show Nat.log 2 (2 * 2 + 1) = 2 by decide]; decide] at h
  exact h

end CslibFrontierTests.Logics.Propositional.CuttingPlanes.CoefficientSize
end

/-! ## Logics/Propositional/CuttingPlanes/DivTwo.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CuttingPlanes.DivTwo

open Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

/-- Direct 3-line `CP₂` refutation of `{x ≥ 1, -x ≥ 0}` and its embedding into full `CP`. -/
theorem test_cp2_unit_refutation :
    let I₁ : Ineq Unit := ⟨Finsupp.single () 1, 1⟩
    let I₂ : Ineq Unit := ⟨Finsupp.single () (-1), 0⟩
    let ls : List (Ineq Unit) := [Ineq.contra, I₂, I₁]
    CuttingPlanesDiv2.IsProof {I₁, I₂} ls ∧
    CuttingPlanes.IsProof {I₁, I₂} ls ∧
    Ineq.contra ∈ ls := by
  intro I₁ I₂ ls
  have hsum : I₁ + I₂ = Ineq.contra := by
    ext
    · simp [I₁, I₂]
    · simp [I₁, I₂]
  have hp1 : CuttingPlanesDiv2.IsProof {I₁, I₂} [I₁] :=
    LineProof.nil.hyp (Set.mem_insert _ _)
  have hp2 : CuttingPlanesDiv2.IsProof {I₁, I₂} [I₂, I₁] :=
    hp1.hyp (Set.mem_insert_of_mem _ rfl)
  have hp3 : CuttingPlanesDiv2.IsProof {I₁, I₂} ls := by
    simpa [ls, hsum] using hp2.add (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  exact ⟨hp3, hp3.toCuttingPlanes, List.mem_cons_self⟩

/-- Buss–Clote `toDivTwo` simulates a `CP` division-by-3 step (`3 x ≥ 4 ⊢ x ≥ 2`) in `CP₂`. -/
example :
    let I : Ineq Unit := ⟨Finsupp.single () 3, 4⟩
    ∃ ls', CuttingPlanesDiv2.IsProof {I} ls' ∧ I.div 3 ∈ ls' := by
  intro I
  have h1 : CuttingPlanes.IsProof {I} [I] := CuttingPlanes.IsProof.nil.hyp rfl
  have hdvd : ∀ v : Unit, ((3 : ℕ) : ℤ) ∣ I.coeff v := fun () => by simp [I]
  have h2 : CuttingPlanes.IsProof {I} [I.div 3, I] := h1.div 3 (by decide) hdvd List.mem_cons_self
  obtain ⟨ls', hp', hmem', -, -, -⟩ := h2.toDivTwo
  exact ⟨ls', hp', hmem' _ List.mem_cons_self⟩

/-- Concrete `CP₂` refutation of `PHP^2_1` with an explicit coefficient cost bound. -/
example :
    CuttingPlanesDiv2.RefutableInBitSize (CNF.pigeonhole 2 1).toIneqs
      (3840 * ((1 + 1) * (2 + 1) ^ 2 * ((2 * 1 + 1) * (Nat.log 2 (2 * 2 + 1) + 2)) + 1) ^ 5) :=
  CuttingPlanesDiv2.refutableInBitSize_pigeonhole (by decide : 1 < 2)

end CslibFrontierTests.Logics.Propositional.CuttingPlanes.DivTwo
end
