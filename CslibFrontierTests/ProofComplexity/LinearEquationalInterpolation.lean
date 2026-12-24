/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus
import CslibFrontier.Logics.Propositional.LinearEquationalCalculus.Interpolation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests: interpolation for the linear equational calculus

Over `𝔽₃`, with shared variables `x₀`, `x₁`, the systems `A = {x₀ + x₁ + y = 2, y = 0}` and
`B = {x₀ + x₁ + z = 0, z = 0}` force `x₀ = x₁ = 1` and `x₀ = x₁ = 0` on 0/1 assignments. An
eleven-line refutation gives, by `LinearEquationalCalculus.exists_circuit` with `t = 3`, a circuit
with at most `(11 · 2 ^ 6 + 1) · 2 ^ 7 = 90240` gates separating `x = (1, 1)` from `x = (0, 0)`.
Every line has communication complexity at most `3`, so
`IsSemanticRefutation.exists_circuit_of_commComplexity_le` applies as well.

Further witnesses below exercise `Algebraic/LinearEquationalCalculus.lean`:
* `SemanticDerivation.SearchRight` and `SemanticDerivation.monotoneCommComplexityRight` on a
  nontrivial finite separating semantic refutation (both holding and failing boundaries);
* `ResLin.LinEq.HasClearedWeight` on fractional `ℚ` equations cleared to `ℤ` (both holding at
  weight `3`, failing at weight `0`, and clearing via `0 = 1` when `¬ e.const.den ∣ D`);
* `LinearEquationalCalculus.exists_circuit_int` and `LinearEquationalCalculus.exists_circuit_rat`
  on concrete `ℤ` and fractional `ℚ` refutations of canonical `LinearEquationalCalculus.rules`.
-/

namespace CslibFrontierTests.LinearEquationalInterpolation

open Cslib Cslib.Circuits Cslib.Logic.PL Cslib.Logic.PL.LinearEquationalCalculus
  Cslib.Logic.PL.SemanticDerivation

/-- `x₀ + x₁ + w = 2`, over the shared variables and one private variable `w`. -/
private noncomputable def sumTwo : LinearEquation (ZMod 3) (Fin 2 ⊕ Unit) :=
  ⟨.single (.inl 0) 1 + .single (.inl 1) 1 + .single (.inr ()) 1, 2⟩

/-- `x₀ + x₁ + w = 0`. -/
private noncomputable def sumZero : LinearEquation (ZMod 3) (Fin 2 ⊕ Unit) :=
  ⟨.single (.inl 0) 1 + .single (.inl 1) 1 + .single (.inr ()) 1, 0⟩

/-- `w = 0`. -/
private noncomputable def privZero : LinearEquation (ZMod 3) (Fin 2 ⊕ Unit) :=
  ⟨.single (.inr ()) 1, 0⟩

private abbrev Var := Fin 2 ⊕ (Unit ⊕ Unit)

private noncomputable def l₁ : LinearEquation (ZMod 3) Var := sumTwo.relabel (Sum.map id Sum.inl)
private noncomputable def l₂ : LinearEquation (ZMod 3) Var := privZero.relabel (Sum.map id Sum.inl)
private noncomputable def l₃ : LinearEquation (ZMod 3) Var := (2 : ZMod 3) • l₂
private noncomputable def l₄ : LinearEquation (ZMod 3) Var := l₁ + l₃
private noncomputable def l₅ : LinearEquation (ZMod 3) Var := sumZero.relabel (Sum.map id Sum.inr)
private noncomputable def l₆ : LinearEquation (ZMod 3) Var := privZero.relabel (Sum.map id Sum.inr)
private noncomputable def l₇ : LinearEquation (ZMod 3) Var := (2 : ZMod 3) • l₆
private noncomputable def l₈ : LinearEquation (ZMod 3) Var := l₅ + l₇
private noncomputable def l₉ : LinearEquation (ZMod 3) Var := (2 : ZMod 3) • l₈
private noncomputable def l₁₀ : LinearEquation (ZMod 3) Var := l₄ + l₉
private noncomputable def l₁₁ : LinearEquation (ZMod 3) Var := (2 : ZMod 3) • l₁₀

/-- The refutation, newest line first. -/
private noncomputable def refutation : List (LinearEquation (ZMod 3) Var) :=
  [l₁₁, l₁₀, l₉, l₈, l₇, l₆, l₅, l₄, l₃, l₂, l₁]

/-- The equations of `A` and `B`, renamed into all variables. -/
private noncomputable abbrev hyps : Set (LinearEquation (ZMod 3) Var) :=
  LinearEquation.relabel (Sum.map id Sum.inl) '' {sumTwo, privZero} ∪
    LinearEquation.relabel (Sum.map id Sum.inr) '' {sumZero, privZero}

private theorem add_line {ls} (h : LineProof (rules (ZMod 3) Var) hyps ls) (E F) (hE : E ∈ ls)
    (hF : F ∈ ls) : LineProof (rules (ZMod 3) Var) hyps ((E + F) :: ls) :=
  h.step (r := ⟨[E, F], E + F⟩) (Or.inl ⟨E, F, rfl⟩) (by simp [hE, hF])

private theorem double_line {ls} (h : LineProof (rules (ZMod 3) Var) hyps ls) (E) (hE : E ∈ ls) :
    LineProof (rules (ZMod 3) Var) hyps (((2 : ZMod 3) • E) :: ls) :=
  h.step (r := ⟨[E], (2 : ZMod 3) • E⟩) (Or.inr ⟨E, 2, rfl⟩) (by simp [hE])

private theorem isProof_refutation : LineProof (rules (ZMod 3) Var) hyps refutation := by
  have h₁ : LineProof (rules (ZMod 3) Var) hyps [l₁] :=
    LineProof.nil.hyp (Or.inl ⟨sumTwo, Or.inl rfl, rfl⟩)
  have h₂ : LineProof (rules (ZMod 3) Var) hyps [l₂, l₁] :=
    h₁.hyp (Or.inl ⟨privZero, Or.inr rfl, rfl⟩)
  have h₃ : LineProof (rules (ZMod 3) Var) hyps [l₃, l₂, l₁] := double_line h₂ l₂ (by simp)
  have h₄ : LineProof (rules (ZMod 3) Var) hyps [l₄, l₃, l₂, l₁] :=
    add_line h₃ l₁ l₃ (by simp) (by simp)
  have h₅ : LineProof (rules (ZMod 3) Var) hyps [l₅, l₄, l₃, l₂, l₁] :=
    h₄.hyp (Or.inr ⟨sumZero, Or.inl rfl, rfl⟩)
  have h₆ : LineProof (rules (ZMod 3) Var) hyps [l₆, l₅, l₄, l₃, l₂, l₁] :=
    h₅.hyp (Or.inr ⟨privZero, Or.inr rfl, rfl⟩)
  have h₇ : LineProof (rules (ZMod 3) Var) hyps [l₇, l₆, l₅, l₄, l₃, l₂, l₁] :=
    double_line h₆ l₆ (by simp)
  have h₈ : LineProof (rules (ZMod 3) Var) hyps [l₈, l₇, l₆, l₅, l₄, l₃, l₂, l₁] :=
    add_line h₇ l₅ l₇ (by simp) (by simp)
  have h₉ : LineProof (rules (ZMod 3) Var) hyps [l₉, l₈, l₇, l₆, l₅, l₄, l₃, l₂, l₁] :=
    double_line h₈ l₈ (by simp)
  have h₁₀ : LineProof (rules (ZMod 3) Var) hyps [l₁₀, l₉, l₈, l₇, l₆, l₅, l₄, l₃, l₂, l₁] :=
    add_line h₉ l₄ l₉ (by simp) (by simp)
  exact double_line h₁₀ l₁₀ (by simp)

private theorem l₁₁_eq : l₁₁ = LinearEquation.contra := by
  refine LinearEquation.ext (Finsupp.ext fun v => ?_) ?_
  · rcases v with i | u | u
    on_goal 1 => fin_cases i
    all_goals
      simp +decide [l₁₁, l₁₀, l₉, l₈, l₇, l₆, l₅, l₄, l₃, l₂, l₁, sumTwo, sumZero, privZero,
        LinearEquation.relabel, LinearEquation.contra, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single]
  · decide

private theorem contra_mem_refutation : LinearEquation.contra ∈ refutation :=
  l₁₁_eq ▸ List.mem_cons_self

private theorem holds_iff {R : Type*} [Semiring R] (E : LinearEquation R (Fin 2 ⊕ Unit))
    (u : Fin 2 → Bool) (w : Bool) : E.Holds (Sum.elim u fun _ => w) ↔
      E.coeff (.inl 0) * (u 0).toNat + E.coeff (.inl 1) * (u 1).toNat +
        E.coeff (.inr ()) * w.toNat = E.rhs := by
  rw [LinearEquation.Holds, LinearEquation.lhs_eq_finsuppSum,
    Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  simp [Fintype.sum_sum_type, Fin.sum_univ_two]

/-- `x = (1, 1)` extends to a model of `A`. -/
private theorem holds_A : ∀ E ∈ ({sumTwo, privZero} : Set _),
    E.Holds (Sum.elim ![true, true] fun _ : Unit => false) := by
  rintro E (rfl | rfl) <;> rw [holds_iff] <;> simp +decide [sumTwo, privZero]

/-- `x = (0, 0)` extends to a model of `B`. -/
private theorem holds_B : ∀ E ∈ ({sumZero, privZero} : Set _),
    E.Holds (Sum.elim ![false, false] fun _ : Unit => false) := by
  rintro E (rfl | rfl) <;> rw [holds_iff] <;> simp [sumZero, privZero]

/-- The interpolant of the refutation, from Theorem 6.3. -/
example : ∃ C : Circuit Boolean.signature 2 1, C.size ≤ 90240 ∧
    C.eval Boolean.interpretation ![true, true] 0 = true ∧
    C.eval Boolean.interpretation ![false, false] 0 = false := by
  obtain ⟨C, hsize, hU, hV⟩ :=
    exists_circuit isProof_refutation contra_mem_refutation (t := 3) (by decide)
  exact ⟨C, hsize.trans (by simp [refutation]), hU _ _ holds_A, hV _ _ holds_B⟩

/-- Every line has communication complexity at most `3`, so the general theorem applies too. -/
example : ∃ C : Circuit Boolean.signature 2 1,
    C.size ≤ (refutation.reverse.length * 2 ^ (2 * 3) + 1) * 2 ^ (2 * 3 + 1) ∧
    (∀ u q, (u, q) ∈ Models ((fun E => {σ | E.Holds σ}) '' {sumTwo, privZero}) →
      C.eval Boolean.interpretation u 0 = true) ∧
    ∀ v r, (v, r) ∈ Models ((fun E => {σ | E.Holds σ}) '' {sumZero, privZero}) →
      C.eval Boolean.interpretation v 0 = false :=
  (isSemanticRefutation isProof_refutation
    contra_mem_refutation).exists_circuit_of_commComplexity_le
      fun _ => (LinearEquation.commComplexity_setOf_holds_le _).trans (Nat.cast_le.2 (by decide))

/-! ### Dual `ℬ`-side monotone semantic interpolation -/

private def leftSet₀ : Set (Fin 2 ⊕ Unit → Bool) :=
  {σ | σ (.inl 0) = true ∧ σ (.inr ()) = true}

private def leftSet₁ : Set (Fin 2 ⊕ Unit → Bool) :=
  {σ | σ (.inl 1) = true ∧ σ (.inr ()) = true}

private def rightSet : Set (Fin 2 ⊕ Unit → Bool) :=
  {σ | (σ (.inl 0) = false ∨ σ (.inl 1) = false) ∧ σ (.inr ()) = false}

private def rightRefutation : Fin 5 → Set (Fin 2 ⊕ (Unit ⊕ Unit) → Bool)
  | 0 => leftCylinder leftSet₀
  | 1 => leftCylinder leftSet₁
  | 2 => rightCylinder rightSet
  | 3 => leftCylinder leftSet₀ ∩ leftCylinder leftSet₁
  | 4 => ∅

private theorem commComplexity_fin2_unit_le (D : Set (Fin 2 ⊕ (Unit ⊕ Unit) → Bool)) :
    commComplexity D ≤ 4 := by
  classical
  have hdec : ∀ P : ((Fin 2 → Bool) × (Unit → Bool)) → ((Fin 2 → Bool) × (Unit → Bool)) → Prop,
      Cslib.Communication.Protocol.ecomplexity (Decides P) Set.univ Set.univ ≤ 4 := by
    intro P
    have h := Cslib.Communication.Protocol.ecomplexityFun_le_clog_card_finset_succ
      (Finset.univ : Finset ((Fin 2 → Bool) × (Unit → Bool))) id
      (fun _ => Finset.mem_univ _) fun a b => decide (P a b)
    have hcard :
        Nat.clog 2 (Finset.univ : Finset ((Fin 2 → Bool) × (Unit → Bool))).card + 1 = 4 := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_unit, Fintype.card_bool]
      decide
    refine Cslib.Communication.Protocol.ecomplexity_decides_le.trans (h.trans ?_)
    exact_mod_cast hcard.le
  refine max_le (max_le (hdec _) (hdec _)) ?_
  let p : Cslib.Communication.Protocol ((Fin 2 → Bool) × (Unit → Bool))
      ((Fin 2 → Bool) × (Unit → Bool)) (Option (Fin 2)) :=
    .alice (fun a => a.1 0)
      (.bob (fun b => b.1 0) (.output (some 1)) (.output (some 0)))
      (.bob (fun b => b.1 0) (.output (some 0)) (.output (some 1)))
  refine (Cslib.Communication.Protocol.ecomplexity_le_depth (p := p) ?_).trans (by
    exact_mod_cast (show p.depth ≤ 4 by decide))
  intro a _ b _ hne
  have hne_vec : a.1 ≠ b.1 := fun heq => hne (by simp [MemLeft, MemRight, heq])
  cases ha0 : a.1 0 <;> cases hb0 : b.1 0
  · refine ⟨1, by simp [p, Cslib.Communication.Protocol.run, ha0, hb0], fun h1 => ?_⟩
    apply hne_vec
    funext i
    fin_cases i
    · exact ha0.trans hb0.symm
    · exact h1
  · exact ⟨0, by simp [p, Cslib.Communication.Protocol.run, ha0, hb0], by simp [ha0, hb0]⟩
  · exact ⟨0, by simp [p, Cslib.Communication.Protocol.run, ha0, hb0], by simp [ha0, hb0]⟩
  · refine ⟨1, by simp [p, Cslib.Communication.Protocol.run, ha0, hb0], fun h1 => ?_⟩
    apply hne_vec
    funext i
    fin_cases i
    · exact ha0.trans hb0.symm
    · exact h1

private theorem isSemanticRefutation_rightRefutation :
    IsSemanticRefutation (initSets {leftSet₀, leftSet₁} {rightSet}) rightRefutation := by
  refine ⟨fun j => ?_, ⟨4, rfl⟩⟩
  fin_cases j
  · exact Or.inl (Or.inl ⟨leftSet₀, Or.inl rfl, rfl⟩)
  · exact Or.inl (Or.inl ⟨leftSet₁, Or.inr rfl, rfl⟩)
  · exact Or.inl (Or.inr ⟨rightSet, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨0, 1, by decide, by decide, Set.Subset.rfl⟩)
  · refine Or.inr (Or.inr ⟨3, 2, by decide, by decide, ?_⟩)
    rintro σ ⟨⟨⟨h0, -⟩, ⟨h1, -⟩⟩, ⟨h0f | h1f, -⟩⟩
    · exact absurd (h0.symm.trans h0f) (by decide)
    · exact absurd (h1.symm.trans h1f) (by decide)

private theorem monotoneCommComplexityRight_rightRefutation (j : Fin 5) :
    monotoneCommComplexityRight (rightRefutation j) ≤ 4 := by
  refine max_le (commComplexity_fin2_unit_le _) ?_
  fin_cases j
  · refine (Cslib.Communication.Protocol.ecomplexity_le_depth (p := .output none) ?_).trans (by
      exact_mod_cast (Nat.zero_le 4))
    intro a _ b _ _ _
    exact ⟨fun _ => false, fun _ => Bool.false_le _, by
      simp [MemRight, rightRefutation, leftCylinder, leftSet₀]⟩
  · refine (Cslib.Communication.Protocol.ecomplexity_le_depth (p := .output none) ?_).trans (by
      exact_mod_cast (Nat.zero_le 4))
    intro a _ b _ _ _
    exact ⟨fun _ => false, fun _ => Bool.false_le _, by
      simp [MemRight, rightRefutation, leftCylinder, leftSet₁]⟩
  · let p : Cslib.Communication.Protocol ((Fin 2 → Bool) × (Unit → Bool))
        ((Fin 2 → Bool) × (Unit → Bool)) (Option (Fin 2)) :=
      .bob (fun b => b.1 0) (.output (some 0)) (.output (some 1))
    refine (Cslib.Communication.Protocol.ecomplexity_le_depth (p := p) ?_).trans (by
      exact_mod_cast (show p.depth ≤ 4 by decide))
    intro a _ b _ hR hL
    simp only [MemRight, MemLeft, rightRefutation, mem_rightCylinder, rightSet,
      Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at hR hL
    have ha0 : a.1 0 = true := by
      cases h : a.1 0
      · exact absurd ⟨Or.inl h, hR.2⟩ hL
      · rfl
    have ha1 : a.1 1 = true := by
      cases h : a.1 1
      · exact absurd ⟨Or.inr h, hR.2⟩ hL
      · rfl
    cases hb0 : b.1 0
    · simp only [p, Cslib.Communication.Protocol.run, hb0, Bool.cond_false, Option.elim_some]
      exact ⟨ha0, trivial⟩
    · have hb1 : b.1 1 = false := hR.1.resolve_left (by simp [hb0])
      simp only [p, Cslib.Communication.Protocol.run, hb0, Bool.cond_true, Option.elim_some]
      exact ⟨ha1, hb1⟩
  · refine (Cslib.Communication.Protocol.ecomplexity_le_depth (p := .output none) ?_).trans (by
      exact_mod_cast (Nat.zero_le 4))
    intro a _ b _ _ _
    exact ⟨fun _ => false, fun _ => Bool.false_le _, by
      simp [MemRight, rightRefutation, leftCylinder, leftSet₀]⟩
  · refine (Cslib.Communication.Protocol.ecomplexity_le_depth (p := .output none) ?_).trans (by
      exact_mod_cast (Nat.zero_le 4))
    intro _ _ _ _ hR _
    exact False.elim hR

/-- Positive and failing boundaries of `SearchRight` on `rightSet`. -/
example :
    SearchRight rightSet Cslib.Communication.ExceedsAt
      (![true, true], fun _ : Unit => true) (![false, true], fun _ : Unit => false) (some 0) ∧
    ¬ SearchRight rightSet Cslib.Communication.ExceedsAt
      (![true, true], fun _ : Unit => true) (![false, true], fun _ : Unit => false) (some 1) ∧
    ¬ SearchRight rightSet Cslib.Communication.ExceedsAt
      (![true, true], fun _ : Unit => true) (![false, true], fun _ : Unit => false) none := by
  refine ⟨fun _ _ => ⟨0, rfl, by decide, by decide⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, hi, _, hv⟩ := h (by simp [rightSet]) (by simp [rightSet])
    cases Option.some.inj hi
    exact absurd hv (by decide)
  · obtain ⟨_, hi, _⟩ := h (by simp [rightSet]) (by simp [rightSet])
    cases hi

/-- Dual `ℬ`-side monotone semantic interpolation yields a monotone circuit separating
`![true, true]` from `![true, false]`, `![false, true]`, and `![false, false]`. -/
example : ∃ C : Circuit Monotone.signature 2 1,
    C.size ≤ (5 * 2 ^ (2 * 4) + 1) * 2 ^ (2 * 4 + 1) ∧
    C.eval Monotone.interpretation ![true, true] 0 = true ∧
    C.eval Monotone.interpretation ![true, false] 0 = false ∧
    C.eval Monotone.interpretation ![false, true] 0 = false ∧
    C.eval Monotone.interpretation ![false, false] 0 = false := by
  have hmono : ∀ v v' r, (v, r) ∈ Models {rightSet} → v' ≤ v → (v', r) ∈ Models {rightSet} := by
    intro v v' r hv hle S hS
    rw [Set.mem_singleton_iff.mp hS]
    have hvr := hv rightSet rfl
    simp only [rightSet, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at hvr ⊢
    refine ⟨?_, hvr.2⟩
    rcases hvr.1 with h0 | h1
    · exact Or.inl (le_antisymm (h0 ▸ hle 0) (Bool.false_le _))
    · exact Or.inr (le_antisymm (h1 ▸ hle 1) (Bool.false_le _))
  obtain ⟨C, hsize, hU, hV⟩ :=
    isSemanticRefutation_rightRefutation.exists_monotone_circuit_of_monotoneCommComplexityRight_le
      hmono monotoneCommComplexityRight_rightRefutation
  have hA : (![true, true], fun _ : Unit => true) ∈ Models {leftSet₀, leftSet₁} := by
    rintro S (rfl | rfl) <;> simp [leftSet₀, leftSet₁]
  refine ⟨C, hsize, hU _ _ hA, ?_, ?_, ?_⟩
  · exact hV ![true, false] (fun _ => false) (by
      rintro S hS
      rw [Set.mem_singleton_iff.mp hS]
      simp [rightSet])
  · exact hV ![false, true] (fun _ => false) (by
      rintro S hS
      rw [Set.mem_singleton_iff.mp hS]
      simp [rightSet])
  · exact hV ![false, false] (fun _ => false) (by
      rintro S hS
      rw [Set.mem_singleton_iff.mp hS]
      simp [rightSet])

/-! ### `ResLin.LinEq.HasClearedWeight` on a fractional `ℚ` equation -/

/-- The fractional rational equation `(1 / 2) x₀ + (1 / 3) x₁ - 5 / 6 = 0`. -/
private noncomputable def fracEq : ResLin.LinEq (Fin 2) ℚ :=
  ⟨.single 0 (1 / 2) + .single 1 (1 / 3), -(5 / 6)⟩

/-- `fracEq` has cleared integer weight `≤ 3` (via `D = 6`), distinguishes `![true, true]` from
`![false, false]`, and does not have cleared weight `0`. -/
example :
    fracEq.HasClearedWeight (fun _ => True) 3 ∧
    fracEq.Holds ![true, true] ∧
    ¬ fracEq.Holds ![false, false] ∧
    ¬ fracEq.HasClearedWeight (fun _ => True) 0 := by
  have hholds1 : fracEq.Holds ![true, true] := by
    rw [ResLin.LinEq.Holds, ResLin.LinEq.eval_eq_sum, Fin.sum_univ_two]
    simp only [fracEq, add_apply, Finsupp.single_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ite_true, mul_one]
    norm_num
  have hholds0 : ¬ fracEq.Holds ![false, false] := by
    rw [ResLin.LinEq.Holds, ResLin.LinEq.eval_eq_sum, Fin.sum_univ_two]
    simp only [fracEq, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ite_false,
      mul_zero, add_zero]
    norm_num
  have hcleared : fracEq.HasClearedWeight (fun _ => True) 3 := by
    refine ResLin.LinEq.hasClearedWeight_of_den_dvd fracEq (D := 6) (by decide) (fun v => ?_)
      (fun v _ => ?_)
    · fin_cases v <;> simp [fracEq]
    · fin_cases v <;> simp [fracEq] <;> norm_num
  refine ⟨hcleared, hholds1, hholds0, ?_⟩
  rintro ⟨eZ, hiff, h0⟩
  have hcoeff0 : ∀ v : Fin 2, eZ.coeff v = 0 := fun v => by
    have hv := h0 v trivial
    exact abs_nonpos_iff.mp hv
  have heq : eZ.Holds ![true, true] ↔ eZ.Holds ![false, false] := by
    simp [ResLin.LinEq.Holds, ResLin.LinEq.eval_eq_sum, hcoeff0]
  exact hholds0 ((hiff _).mp (heq.mp ((hiff _).mpr hholds1)))

/-- When `D` clears all coefficient denominators but not `const.den`, `(1 / 2) x₀ - 1 / 3 = 0` has
no 0/1 solutions and `hasClearedWeight_of_den_dvd` still yields cleared weight `1` via `D = 2`. -/
example :
    let e : ResLin.LinEq (Fin 1) ℚ := ⟨.single 0 (1 / 2), -(1 / 3)⟩
    ¬ e.const.den ∣ 2 ∧ e.HasClearedWeight (fun _ => True) 1 := by
  dsimp only
  refine ⟨by norm_num, ResLin.LinEq.hasClearedWeight_of_den_dvd _ (D := 2) (by decide)
    (fun v => ?_) (fun v _ => ?_)⟩
  · fin_cases v
    simp
  · fin_cases v
    simp

/-! ### Bounded-weight `ℤ` and `ℚ` canonical `LinearEquationalCalculus` interpolation -/

private noncomputable def ringEqA {R : Type*} [CommRing R] (a₀ a₁ b : R) :
    LinearEquation R (Fin 2 ⊕ Unit) :=
  ⟨.single (.inl 0) a₀ + .single (.inl 1) a₁ + .single (.inr ()) b, 1⟩

private noncomputable def ringEqPriv {R : Type*} [CommRing R] (b : R) :
    LinearEquation R (Fin 2 ⊕ Unit) :=
  ⟨.single (.inr ()) b, 0⟩

private noncomputable def ringEqB {R : Type*} [CommRing R] (a₀ a₁ c : R) :
    LinearEquation R (Fin 2 ⊕ Unit) :=
  ⟨.single (.inl 0) a₀ + .single (.inl 1) a₁ + .single (.inr ()) c, 0⟩

private noncomputable def ringRefutation {R : Type*} [CommRing R] (a₀ a₁ b c : R) :
    List (LinearEquation R Var) :=
  let r₁ : LinearEquation R Var := (ringEqA a₀ a₁ b).relabel (Sum.map id Sum.inl)
  let r₂ : LinearEquation R Var := (ringEqPriv b).relabel (Sum.map id Sum.inl)
  let r₃ := (-1 : R) • r₂
  let r₄ := r₁ + r₃
  let r₅ : LinearEquation R Var := (ringEqB a₀ a₁ c).relabel (Sum.map id Sum.inr)
  let r₆ : LinearEquation R Var := (ringEqPriv c).relabel (Sum.map id Sum.inr)
  let r₇ := (-1 : R) • r₆
  let r₈ := r₅ + r₇
  let r₉ := (-1 : R) • r₈
  let r₁₀ := r₄ + r₉
  [r₁₀, r₉, r₈, r₇, r₆, r₅, r₄, r₃, r₂, r₁]

private theorem isProof_ringRefutation {R : Type*} [CommRing R] (a₀ a₁ b c : R) :
    LineProof (rules R Var)
      (LinearEquation.relabel (Sum.map id Sum.inl) '' {ringEqA a₀ a₁ b, ringEqPriv b} ∪
        LinearEquation.relabel (Sum.map id Sum.inr) '' {ringEqB a₀ a₁ c, ringEqPriv c})
      (ringRefutation a₀ a₁ b c) := by
  let hypsR : Set (LinearEquation R Var) :=
    LinearEquation.relabel (Sum.map id Sum.inl) '' {ringEqA a₀ a₁ b, ringEqPriv b} ∪
      LinearEquation.relabel (Sum.map id Sum.inr) '' {ringEqB a₀ a₁ c, ringEqPriv c}
  have addL : ∀ {ls} (h : LineProof (rules R Var) hypsR ls) (E F), E ∈ ls → F ∈ ls →
      LineProof (rules R Var) hypsR ((E + F) :: ls) := fun h E F hE hF =>
    h.step (r := ⟨[E, F], E + F⟩) (Or.inl ⟨E, F, rfl⟩) (by simp [hE, hF])
  have negL : ∀ {ls} (h : LineProof (rules R Var) hypsR ls) (E), E ∈ ls →
      LineProof (rules R Var) hypsR (((-1 : R) • E) :: ls) := fun h E hE =>
    h.step (r := ⟨[E], (-1 : R) • E⟩) (Or.inr ⟨E, -1, rfl⟩) (by simp [hE])
  let r₁ : LinearEquation R Var := (ringEqA a₀ a₁ b).relabel (Sum.map id Sum.inl)
  let r₂ : LinearEquation R Var := (ringEqPriv b).relabel (Sum.map id Sum.inl)
  let r₃ := (-1 : R) • r₂
  let r₄ := r₁ + r₃
  let r₅ : LinearEquation R Var := (ringEqB a₀ a₁ c).relabel (Sum.map id Sum.inr)
  let r₆ : LinearEquation R Var := (ringEqPriv c).relabel (Sum.map id Sum.inr)
  let r₇ := (-1 : R) • r₆
  let r₈ := r₅ + r₇
  let r₉ := (-1 : R) • r₈
  have h₀ : LineProof (rules R Var) hypsR [] := LineProof.nil
  have h₁ := h₀.hyp (Or.inl ⟨ringEqA a₀ a₁ b, Or.inl rfl, rfl⟩)
  have h₂ := h₁.hyp (Or.inl ⟨ringEqPriv b, Or.inr rfl, rfl⟩)
  have h₃ := negL h₂ r₂ (by simp [r₂])
  have h₄ := addL h₃ r₁ r₃ (by simp [r₁]) (by simp [r₃])
  have h₅ := h₄.hyp (Or.inr ⟨ringEqB a₀ a₁ c, Or.inl rfl, rfl⟩)
  have h₆ := h₅.hyp (Or.inr ⟨ringEqPriv c, Or.inr rfl, rfl⟩)
  have h₇ := negL h₆ r₆ (by simp [r₆])
  have h₈ := addL h₇ r₅ r₇ (by simp [r₅]) (by simp [r₇])
  have h₉ := negL h₈ r₈ (by simp [r₈])
  exact addL h₉ r₄ r₉ (by simp [r₄]) (by simp [r₉])

private theorem contra_mem_ringRefutation {R : Type*} [CommRing R] (a₀ a₁ b c : R) :
    (LinearEquation.contra : LinearEquation R Var) ∈ ringRefutation a₀ a₁ b c := by
  have heq : (ringRefutation a₀ a₁ b c).head? = some LinearEquation.contra := by
    simp only [ringRefutation, List.head?_cons, Option.some.injEq]
    refine LinearEquation.ext (Finsupp.ext fun v => ?_) (by simp [ringEqA, ringEqB, ringEqPriv,
      LinearEquation.relabel, LinearEquation.contra])
    rcases v with i | u | u
    on_goal 1 => fin_cases i
    all_goals
      simp [ringEqA, ringEqB, ringEqPriv, LinearEquation.relabel, LinearEquation.contra,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  exact List.mem_of_head? heq

/-- Bounded-weight `ℤ` canonical LEC interpolation separating `![true, false]` from
`![false, false]`. -/
example : ∃ C : Circuit Boolean.signature 2 1,
    C.size ≤ (10 * 2 ^ (2 * 4) + 1) * 2 ^ (2 * 4 + 1) ∧
    C.eval Boolean.interpretation ![true, false] 0 = true ∧
    C.eval Boolean.interpretation ![false, false] 0 = false := by
  have hM₀ : ∀ E ∈ ({ringEqA (1 : ℤ) 1 1, ringEqPriv 1} : Set _),
      ∀ i, |E.coeff (.inl i)| ≤ (1 : ℕ) := by
    rintro E (rfl | rfl) i <;> fin_cases i <;> simp [ringEqA, ringEqPriv]
  have hM : ∀ E ∈ ringRefutation (1 : ℤ) 1 1 1, ∀ y, |E.coeff (.inr (.inl y))| ≤ (1 : ℕ) := by
    intro E hE y
    rcases y with ⟨⟩
    simp only [ringRefutation, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ringEqA, ringEqB, ringEqPriv, LinearEquation.relabel,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  obtain ⟨C, hsize, hU, hV⟩ := exists_circuit_int (isProof_ringRefutation (1 : ℤ) 1 1 1)
    (contra_mem_ringRefutation 1 1 1 1) hM₀ hM (t := 4) (by decide) (by decide)
  have hA : ∀ E ∈ ({ringEqA (1 : ℤ) 1 1, ringEqPriv 1} : Set _),
      E.Holds (Sum.elim ![true, false] fun _ : Unit => false) := by
    rintro E (rfl | rfl) <;> rw [holds_iff] <;> simp [ringEqA, ringEqPriv]
  have hB : ∀ E ∈ ({ringEqB (1 : ℤ) 1 1, ringEqPriv 1} : Set _),
      E.Holds (Sum.elim ![false, false] fun _ : Unit => false) := by
    rintro E (rfl | rfl) <;> rw [holds_iff] <;> simp [ringEqB, ringEqPriv]
  exact ⟨C, hsize.trans (by simp [ringRefutation]), hU _ _ hA, hV _ _ hB⟩

private theorem cleared_rat_refutation_line :
    ∀ E ∈ ringRefutation (1 / 2 : ℚ) (1 / 2) (1 / 3) (1 / 5),
      ∃ EZ : LinearEquation ℤ Var,
        (∀ σ, EZ.Holds σ ↔ E.Holds σ) ∧ ∀ y, |EZ.coeff (.inr (.inl y))| ≤ (10 : ℕ) := by
  have hclearL : ∀ E : LinearEquation ℚ Var,
      (∀ v, (E.coeff v).den ∣ 30) →
      (30 : ℚ) * |E.coeff (.inr (.inl ()))| ≤ 10 →
      ∃ EZ : LinearEquation ℤ Var,
        (∀ σ, EZ.Holds σ ↔ E.Holds σ) ∧ ∀ y, |EZ.coeff (.inr (.inl y))| ≤ (10 : ℕ) := by
    intro E hdc hbd
    obtain ⟨EZ, h1, h2⟩ := LinearEquation.exists_int_holds_iff_of_den_dvd E (D := 30)
      (P := fun w => w = .inr (.inl ())) (by decide) hdc (by
        rintro _ rfl
        exact hbd)
    exact ⟨EZ, h1, fun ⟨⟩ => h2 _ rfl⟩
  intro E hE
  simp only [ringRefutation, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine hclearL _ (fun v => ?_) ?_
    · rcases v with i | ⟨⟩ | ⟨⟩
      · fin_cases i <;>
          simp [ringEqA, ringEqB, ringEqPriv, LinearEquation.relabel,
            Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      · simp [ringEqA, ringEqB, ringEqPriv, LinearEquation.relabel,
          Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      · simp [ringEqA, ringEqB, ringEqPriv, LinearEquation.relabel,
          Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    · simp only [ringEqA, ringEqB, ringEqPriv, LinearEquation.relabel,
        LinearEquation.coeff_add, LinearEquation.coeff_smul,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_apply,
        smul_apply, Finsupp.single_apply, smul_eq_mul, Sum.map_inl,
        Sum.map_inr, id_eq, reduceCtorEq, ↓reduceIte]
      norm_num

/-- Cleared-integer-weight `ℚ` canonical LEC interpolation on a fractional refutation
(`(1/2) x₀ + (1/2) x₁ + (1/3) y = 1` vs `(1/2) x₀ + (1/2) x₁ + (1/5) z = 0`) separating
`![true, true]` from `![false, false]`. -/
example : ∃ C : Circuit Boolean.signature 2 1,
    C.size ≤ (10 * 2 ^ (2 * 6) + 1) * 2 ^ (2 * 6 + 1) ∧
    C.eval Boolean.interpretation ![true, true] 0 = true ∧
    C.eval Boolean.interpretation ![false, false] 0 = false := by
  have hclearA : ∀ E : LinearEquation ℚ (Fin 2 ⊕ Unit),
      (∀ v, (E.coeff v).den ∣ 6) →
      (∀ i, (6 : ℚ) * |E.coeff (.inl i)| ≤ 3) →
      ∃ EZ : LinearEquation ℤ (Fin 2 ⊕ Unit),
        (∀ σ, EZ.Holds σ ↔ E.Holds σ) ∧ ∀ i, |EZ.coeff (.inl i)| ≤ (3 : ℕ) := by
    intro E hdc hbd
    obtain ⟨EZ, h1, h2⟩ := LinearEquation.exists_int_holds_iff_of_den_dvd E (D := 6)
      (P := fun w => ∃ i, w = .inl i) (by decide) hdc (by
        rintro _ ⟨i, rfl⟩
        exact hbd i)
    exact ⟨EZ, h1, fun i => h2 (.inl i) ⟨i, rfl⟩⟩
  have hM₀ : ∀ E ∈ ({ringEqA (1 / 2 : ℚ) (1 / 2) (1 / 3), ringEqPriv (1 / 3)} : Set _),
      ∃ EZ : LinearEquation ℤ (Fin 2 ⊕ Unit),
        (∀ σ, EZ.Holds σ ↔ E.Holds σ) ∧ ∀ i, |EZ.coeff (.inl i)| ≤ (3 : ℕ) := by
    rintro E (rfl | rfl)
    · refine hclearA _ (fun v => ?_) (fun i => ?_)
      · rcases v with i | ⟨⟩
        · fin_cases i <;> simp [ringEqA]
        · simp [ringEqA]
      · fin_cases i <;> simp [ringEqA] <;> norm_num
    · refine hclearA _ (fun v => ?_) (fun i => ?_)
      · rcases v with i | ⟨⟩
        · simp [ringEqPriv]
        · simp [ringEqPriv]
      · simp [ringEqPriv]
  obtain ⟨C, hsize, hU, hV⟩ := exists_circuit_rat
    (isProof_ringRefutation (1 / 2 : ℚ) (1 / 2) (1 / 3) (1 / 5))
    (contra_mem_ringRefutation (1 / 2 : ℚ) (1 / 2) (1 / 3) (1 / 5))
    hM₀ cleared_rat_refutation_line (t := 6) (by decide) (by decide)
  have hA : ∀ E ∈ ({ringEqA (1 / 2 : ℚ) (1 / 2) (1 / 3), ringEqPriv (1 / 3)} : Set _),
      E.Holds (Sum.elim ![true, true] fun _ : Unit => false) := by
    rintro E (rfl | rfl)
    · rw [holds_iff]
      simp [ringEqA]
      norm_num
    · rw [holds_iff]
      simp [ringEqPriv]
  have hB : ∀ E ∈ ({ringEqB (1 / 2 : ℚ) (1 / 2) (1 / 5), ringEqPriv (1 / 5)} : Set _),
      E.Holds (Sum.elim ![false, false] fun _ : Unit => false) := by
    rintro E (rfl | rfl) <;> rw [holds_iff] <;> simp [ringEqB, ringEqPriv]
  exact ⟨C, hsize.trans (by simp [ringRefutation]), hU _ _ hA, hV _ _ hB⟩

end CslibFrontierTests.LinearEquationalInterpolation
