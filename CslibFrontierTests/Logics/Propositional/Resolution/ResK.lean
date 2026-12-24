/-
Copyright (c) 2026 Karn Seth, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Logics.Propositional.QBF.QResolution
import CslibFrontier.Logics.Propositional.ResS
import CslibFrontier.Logics.Propositional.Resolution.ResK
import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy
import CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound
import CslibFrontier.Logics.Propositional.Resolution.ResLin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases

/-! # Tests for Res(k), Res(s), Res(lin_R), and Q-Resolution proof systems -/

set_option linter.privateModule false

/-! ## Logics/Propositional/Resolution/ResK.lean -/

section
open Cslib.Logic.PL

namespace CslibFrontierTests.Logics.Propositional.Resolution.ResK

/-! ### Concrete `Res(1)`, `Res(2)`, and `Res(3)` derivations -/

/-- A concrete `Res(1)` refutation of the unsatisfiable 1-CNF `[x₀] ∧ [¬x₀]`. -/
theorem witness_res1_refutation :
    ResK.RefutableInSize 1 ([[((0 : Fin 1), true)], [((0 : Fin 1), false)]]) 3 := by
  let φ : CNF (Fin 1) := [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]
  have h1 : ResK.IsProof 1 φ [[[(0, true)]]] :=
    ResK.IsProof.axiom_ (c := [((0 : Fin 1), true)]) ResK.IsProof.nil
      (by simp [φ]) (DNF.termWidth_map_singleton_le _)
  have h2 : ResK.IsProof 1 φ [[[(0, false)]], [[(0, true)]]] :=
    ResK.IsProof.axiom_ (c := [((0 : Fin 1), false)]) h1
      (by simp [φ]) (DNF.termWidth_map_singleton_le _)
  have h3 : ResK.IsProof 1 φ ([] :: [[[(0, false)]], [[(0, true)]]]) := by
    have hc := ResK.IsProof.cut h2
      (A := []) (B := []) (t := [((0 : Fin 1), true)])
      (by simp) (by simp [Term.negate])
    simpa using hc
  exact ⟨_, h3, by simp, by simp⟩

/-- Soundness prevents a `Res(2)` refutation of a satisfiable formula. -/
theorem witness_sound_satisfiable :
    ¬ ResK.RefutableInSize 2 ([[((0 : Fin 1), true)]]) 10 := by
  rintro ⟨ls, hpf, hbot, -⟩
  have hsat : CNF.eval (fun _ => true) ([[((0 : Fin 1), true)]] : CNF (Fin 1)) = true := by
    simp [CNF.eval, Clause.eval, Literal.eval]
  exact Bool.noConfusion (hpf.sound hsat [] hbot)

/-- A concrete `Res(2)` refutation using `andIntro` and `cut` on a 2-term `[x₀, x₁]`. -/
theorem witness_res2_andIntro_cut :
    ResK.RefutableInSize 2
      ([[((0 : Fin 2), true)], [((1 : Fin 2), true)],
        [((0 : Fin 2), false), ((1 : Fin 2), false)]]) 5 := by
  let φ : CNF (Fin 2) :=
    [[((0 : Fin 2), true)], [((1 : Fin 2), true)], [((0 : Fin 2), false), ((1 : Fin 2), false)]]
  have h1 : ResK.IsProof 2 φ [[[(0, true)]]] :=
    ResK.IsProof.axiom_ (c := [((0 : Fin 2), true)]) ResK.IsProof.nil
      (by simp [φ]) ((DNF.termWidth_map_singleton_le _).trans (by omega))
  have h2 : ResK.IsProof 2 φ [[[(1, true)]], [[(0, true)]]] :=
    ResK.IsProof.axiom_ (c := [((1 : Fin 2), true)]) h1
      (by simp [φ]) ((DNF.termWidth_map_singleton_le _).trans (by omega))
  have h3 : ResK.IsProof 2 φ
      ([[(0, false)], [(1, false)]] :: [[[(1, true)]], [[(0, true)]]]) :=
    ResK.IsProof.axiom_ (c := [((0 : Fin 2), false), ((1 : Fin 2), false)]) h2
      (by simp [φ]) ((DNF.termWidth_map_singleton_le _).trans (by omega))
  have h4 : ResK.IsProof 2 φ
      ([[(0, true), (1, true)]] ::
        [[(0, false)], [(1, false)]] :: [[[(1, true)]], [[(0, true)]]]) := by
    have ha := ResK.IsProof.andIntro h3 (A := []) (B := [])
      (t₁ := [((0 : Fin 2), true)]) (t₂ := [((1 : Fin 2), true)])
      (by simp) (by simp) (by decide)
    simpa using ha
  have h5 : ResK.IsProof 2 φ
      ([] :: [[(0, true), (1, true)]] ::
        [[(0, false)], [(1, false)]] :: [[[(1, true)]], [[(0, true)]]]) := by
    have hc := ResK.IsProof.cut h4 (A := []) (B := [])
      (t := [((0 : Fin 2), true), ((1 : Fin 2), true)])
      (by simp) (by simp [Term.negate])
    simpa using hc
  exact ⟨_, h5, by simp, by simp⟩

/-- Overlapping `andIntro` (`(x₀ ∧ x₁)` and `(x₁ ∧ x₂)` have 3 distinct literals despite raw list
length 4) and `∧`-elimination (`(x₀ ∧ x₁ ∧ x₁ ∧ x₂) ⊢ x₀`) via `weaken` in `Res(3)`. -/
theorem witness_res3_overlapping_andIntro :
    let φ : CNF (Fin 3) := [[(0, true)], [(1, true)], [(2, true)]]
    Nonempty (ResK.TreeDerivation 3 φ [[(0, true)]]) ∧
      ∃ ls, ResK.IsProof 3 φ ls ∧ [[(0, true), (1, true), (1, true), (2, true)]] ∈ ls ∧
        [[(0, true)]] ∈ ls := by
  intro φ
  let d0 : ResK.TreeDerivation 3 φ [[(0, true)]] :=
    .axiom_ (c := [(0, true)]) (by simp [φ]) (by decide)
  let d1 : ResK.TreeDerivation 3 φ [[(1, true)]] :=
    .axiom_ (c := [(1, true)]) (by simp [φ]) (by decide)
  let d2 : ResK.TreeDerivation 3 φ [[(2, true)]] :=
    .axiom_ (c := [(2, true)]) (by simp [φ]) (by decide)
  let d01 : ResK.TreeDerivation 3 φ [[(0, true), (1, true)]] :=
    .andIntro d0 d1 (by decide)
  let d12 : ResK.TreeDerivation 3 φ [[(1, true), (2, true)]] :=
    .andIntro d1 d2 (by decide)
  let d0112 : ResK.TreeDerivation 3 φ [[(0, true), (1, true), (1, true), (2, true)]] :=
    .andIntro d01 d12 (by decide)
  let dElim : ResK.TreeDerivation 3 φ [[(0, true)]] :=
    .weaken d0112 (by simp) (by decide)
  obtain ⟨ls, hls, hmem⟩ := d0112.exists_isProof
  exact ⟨⟨dElim⟩, [[(0, true)]] :: ls, hls.weaken hmem (by simp) (by decide),
    List.mem_cons_of_mem _ hmem, List.mem_cons_self⟩

/-- Eliminating a contradictory conjunction `(x₀ ∧ ¬x₀)` from `(x₀ ∧ ¬x₀) ∨ x₁` in `Res(2)` using
the excluded-middle tautology rule `taut` (`x₀ ∨ ¬x₀`) and `cut`, without `φ` mentioning `x₀`. -/
theorem witness_res2_taut_cut :
    let φ : CNF (Fin 2) := [[(1, true)]]
    Nonempty (ResK.TreeDerivation 2 φ [[(1, true)]]) ∧
      ∃ ls, ResK.IsProof 2 φ ls ∧
        [[(0, true), (0, false)], [(1, true)]] ∈ ls ∧
        [[(1, true)]] ∈ ls := by
  intro φ
  let d1 : ResK.TreeDerivation 2 φ [[(1, true)]] :=
    .axiom_ (c := [(1, true)]) (by simp [φ]) (by decide)
  let dWeak : ResK.TreeDerivation 2 φ [[(0, true), (0, false)], [(1, true)]] :=
    .weaken d1 (by simp) (by decide)
  let dTaut0 : ResK.TreeDerivation 2 φ [[(0, false)], [(0, true)]] :=
    .weaken (.taut 0 (by omega))
      (fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨[(0, true)], by simp, by simp⟩
        · exact ⟨[(0, false)], by simp, by simp⟩)
      (by decide)
  let dCut : ResK.TreeDerivation 2 φ [[(1, true)]] :=
    .cut (t := [(0, true), (0, false)]) (A := [[(1, true)]]) (B := [])
      dWeak (by simpa [Term.negate] using dTaut0)
  obtain ⟨ls, hls, hmem⟩ := dCut.exists_isProof
  exact ⟨⟨dCut⟩, _, hls.weaken hmem (by simp) (by decide),
    List.mem_cons_self, List.mem_cons_of_mem _ hmem⟩

/-- Converse `Res(1) → CNF.IsProof` refutation bridge on a `Res(1)` refutation using `taut`,
`weaken`, and `andIntro`, verifying no size increase (`φ.RefutableInSize 6`). -/
theorem witness_res1_toCNF :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    φ.RefutableInSize 6 := by
  intro φ
  have h1 : ResK.IsProof 1 φ [[[(0, true)]]] :=
    ResK.IsProof.nil.axiom_ (c := [(0, true)]) (by simp [φ]) (by decide)
  have h2 : ResK.IsProof 1 φ ([[(0, true), (0, true)]] :: [[[(0, true)]]]) := by
    have ha := h1.andIntro (A := []) (B := [])
      (t₁ := [((0 : Fin 1), true)]) (t₂ := [((0 : Fin 1), true)])
      (by simp) (by simp) (by decide)
    simpa using ha
  have h3 : ResK.IsProof 1 φ
      ([[(0, true)], [(0, false)]] :: [[(0, true), (0, true)]] :: [[[(0, true)]]]) :=
    h2.taut 0 (by omega)
  have h4 : ResK.IsProof 1 φ
      ([[(0, false)]] ::
        [[(0, true)], [(0, false)]] :: [[(0, true), (0, true)]] :: [[[(0, true)]]]) :=
    h3.axiom_ (c := [(0, false)]) (by simp [φ]) (by decide)
  have h5 : ResK.IsProof 1 φ
      ([[(0, false)], [(0, false)]] ::
        [[(0, false)]] ::
          [[(0, true)], [(0, false)]] :: [[(0, true), (0, true)]] :: [[[(0, true)]]]) :=
    h4.weaken List.mem_cons_self (by simp) (by decide)
  have h6 : ResK.IsProof 1 φ
      ([] :: [[(0, false)], [(0, false)]] ::
        [[(0, false)]] ::
          [[(0, true)], [(0, false)]] :: [[(0, true), (0, true)]] :: [[[(0, true)]]]) := by
    have hc := h5.cut (t := [(0, true), (0, true)]) (A := []) (B := [])
      (by simp) (by simp [Term.negate])
    simpa using hc
  exact ResK.RefutableInSize.toCNF ⟨_, h6, List.mem_cons_self, by simp⟩

/-- Embedding a `ResSRefutableInSize` refutation into `ResK.RefutableInSize`. -/
theorem witness_resS_toResK :
    ResK.RefutableInSize 1 ([[((0 : Fin 1), true)], [((0 : Fin 1), false)]]) 6 := by
  let φ : CNF (Fin 1) := [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]
  have h1 : ResSIsProof 1 φ [[[(0, true)]]] :=
    ResSIsProof.nil.mem (c := [((0 : Fin 1), true)]) List.mem_cons_self le_rfl
  have h2 : ResSIsProof 1 φ [[[(0, false)]], [[(0, true)]]] :=
    h1.mem (c := [((0 : Fin 1), false)]) (List.mem_cons_of_mem _ List.mem_cons_self) le_rfl
  have h3 : ResSIsProof 1 φ [[], [[(0, false)]], [[(0, true)]]] := by
    have hc := h2.cut (J := [((0 : Fin 1), true)]) (D₁ := []) (D₂ := [])
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self le_rfl
    simpa using hc
  exact ResSRefutableInSize.toResK (N := 3) ⟨_, h3, List.mem_cons_self, by simp⟩

/-- Concrete witness for the decision-tree-to-narrow-resolution bottleneck on `[x₀] ∧ [¬x₀]`. -/
theorem witness_decisionTree_bottleneck :
    let φ : CNF (Fin 1) := [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]
    (φ.restrictBy (fun _ => none)).RefutableInWidth 3 := by
  intro φ
  obtain ⟨ls, hpf, hbot, -⟩ := witness_res1_refutation
  have hw : ∀ c ∈ φ.restrictBy (fun _ => none), c.width ≤ 1 := by
    intro c hc
    obtain ⟨d, hd, -, rfl⟩ := CNF.mem_restrictBy.1 hc
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  have hdt : ∀ F ∈ ls, ∃ T : Cslib.DecisionTree (Fin 1) Bool,
      T.depth ≤ 1 ∧ T.Computes fun x =>
        DNF.eval (Cslib.BitString.PartialAssignment.fill (fun _ => none) x) F := by
    intro F _
    refine ⟨.node 0 (.leaf (DNF.eval (fun _ => false) F)) (.leaf (DNF.eval (fun _ => true) F)),
      by simp, fun x => ?_⟩
    have hfill : Cslib.BitString.PartialAssignment.fill (fun _ => none) x = x := by
      funext i
      rfl
    dsimp only
    rw [hfill, Cslib.DecisionTree.eval_node]
    cases hx0 : x 0
    · simp only [Bool.cond_false, Cslib.DecisionTree.eval_leaf]
      congr 1
      funext i
      rw [Fin.eq_zero i, hx0]
    · simp only [Bool.cond_true, Cslib.DecisionTree.eval_leaf]
      congr 1
      funext i
      rw [Fin.eq_zero i, hx0]
  exact ResK.exists_refutableInWidth_restrictBy_of_decisionTree hpf hbot hw hdt

/-! ### Concrete weak-PHP tree-like `Res(k)` bounds -/

/-- For weak `PHP^{2n}_n`, every tree-like `Res(2)` refutation satisfies
`3 ^ (n - 2) ≤ 2 ^ (n - 2) * d.leafCount` (with no side hypotheses). -/
theorem witness_weakPHP_res2 (n : ℕ) (d : ResK.TreeDerivation 2 (CNF.pigeonhole (2 * n) n) []) :
    3 ^ (n - 2) ≤ 2 ^ (n - 2) * d.leafCount :=
  d.pow_le_pow_mul_leafCount_pigeonhole

/-- Concrete instance for `PHP^{100}_{10}` in tree-like `Res(1)`: `512 ≤ d.leafCount`. -/
theorem witness_weakPHP_100_10 (d : ResK.TreeDerivation 1 (CNF.pigeonhole 100 10) []) :
    512 ≤ d.leafCount := by
  simpa using d.pow_le_pow_mul_leafCount_pigeonhole

/-- Non-vacuous boundary witness at `k = 0, n = 0`: `PHP^1_0` has a 1-leaf `Res(0)` refutation,
achieving equality `1 ^ 0 ≤ 0 ^ 0 * 1` in `pow_le_pow_mul_leafCount_pigeonhole`. -/
theorem witness_weakPHP_zero_boundary :
    ∃ d : ResK.TreeDerivation 0 (CNF.pigeonhole 1 0) [], d.leafCount = 1 := by
  have hmem : ([] : Clause (Fin 1 × Fin 0)) ∈ CNF.pigeonhole 1 0 :=
    CNF.mem_pigeonhole.2 (Or.inl ⟨0, rfl⟩)
  exact ⟨.axiom_ (c := []) hmem (by decide), rfl⟩

end CslibFrontierTests.Logics.Propositional.Resolution.ResK
end

/-! ## Logics/Propositional/Resolution/ResKHierarchy.lean -/

section
open Cslib.Logic.PL

namespace CslibFrontierTests.Logics.Propositional.Resolution.ResKHierarchy

/-- Concrete `(k + 1)`-ary XOR lift of a contradictory unit CNF and `xorVecs` cardinality. -/
theorem witness_xorLiftCNF :
    (ResKHierarchy.xorVecs 1 true).length = 2 ∧
      ¬ (ResKHierarchy.xorLiftCNF 1
          [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]).Satisfiable := by
  refine ⟨ResKHierarchy.length_xorVecs 1 true,
    ResKHierarchy.not_satisfiable_xorLiftCNF 1 ?_⟩
  rintro ⟨σ, hσ⟩
  cases h : σ 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, h] at hσ

/-- Concrete values of `xorHeight` and `xorHeightConst` at `k = 1, b = 1`. -/
theorem witness_xorHeight :
    ResKHierarchy.xorHeight 1 1 1 = 4 ∧
      ResKHierarchy.xorHeightConst 1 = 36 := by
  decide

/-- Concrete `blockRestrict` leaves the chosen coordinate free and fixes the remaining bit. -/
theorem witness_blockRestrict :
    let ω : Fin 1 → ResKHierarchy.BlockSample 1 :=
      fun _ => ⟨⟨0, by omega⟩, fun r => r.val == 1⟩
    ResKHierarchy.blockRestrict ω (0, ⟨0, by omega⟩) = none ∧
      ResKHierarchy.blockRestrict ω (0, ⟨1, by omega⟩) = some true := by
  decide

/-- Concrete strictly-positive-LHS application of `blockSwitching_prob_le` at `k = 1, j = 1, b = 1`
on a 5-block OR `1`-DNF over `Fin 5 × Fin 2` (`xorHeight 1 1 1 = 4`, so choosing `freeCoord = 0`
in every block leaves all 5 variables free and forces decision-tree depth `5 > 4`). -/
theorem witness_blockSwitching :
    let F : DNF (Fin 5 × Fin 2) :=
      [[((0, (0 : Fin 2)), true)], [((1, (0 : Fin 2)), true)], [((2, (0 : Fin 2)), true)],
       [((3, (0 : Fin 2)), true)], [((4, (0 : Fin 2)), true)]]
    0 < ResKHierarchy.blockProb (fun ω : Fin 5 → ResKHierarchy.BlockSample 1 =>
        ¬ SBI.HasShallowTree F (ResKHierarchy.blockRestrict ω) (ResKHierarchy.xorHeight 1 1 1)) ∧
    ResKHierarchy.blockProb (fun ω : Fin 5 → ResKHierarchy.BlockSample 1 =>
        ¬ SBI.HasShallowTree F (ResKHierarchy.blockRestrict ω) (ResKHierarchy.xorHeight 1 1 1)) ≤
      (1 / 2 : ℝ) ^ 1 := by
  intro F
  refine ⟨?_, ResKHierarchy.blockSwitching_prob_le 1 1 le_rfl 1 F (by decide)⟩
  let ω₀ : Fin 5 → ResKHierarchy.BlockSample 1 := fun _ => ⟨0, fun _ => false⟩
  have hnot : ¬ SBI.HasShallowTree F (ResKHierarchy.blockRestrict ω₀)
      (ResKHierarchy.xorHeight 1 1 1) := by
    rintro ⟨T, hTd, hTc⟩
    let S : Finset (Fin 5 × Fin 2) := Finset.univ.image fun v : Fin 5 => (v, (0 : Fin 2))
    have hsub := Cslib.DecisionTree.subset_queries_of_forall_update_ne hTc
      (x := fun _ => false) (S := S) fun p hp => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
        fin_cases v <;> decide
    have hScard : S.card = 5 := by
      rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, Finset.card_univ,
        Fintype.card_fin]
    have hcard := (Finset.card_le_card hsub).trans (T.card_queries_le_depth _)
    have hh : ResKHierarchy.xorHeight 1 1 1 = 4 := by decide
    omega
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr
    ⟨ω₀, hnot, Cslib.Probability.PMF.mem_support_uniformOfFintype ω₀⟩

/-- At the first positive size the finite bundle includes level zero and a `Res(1)`
refutation witness, without assuming a `Res(0)` refutation exists. -/
example : ¬ (ResKHierarchy.resKHierarchyCNF 0 1).Satisfiable ∧
    ResK.RefutableInSize 1 (ResKHierarchy.resKHierarchyCNF 0 1)
      (ResKHierarchy.resKUpperConst 0 * 1 ^ 3) := by
  obtain ⟨hunsat, _, hupper, _⟩ :=
    ResKHierarchy.resK_strict_hierarchy_exponential (k := 0) (n := 1) le_rfl
  exact ⟨hunsat, hupper⟩

/-- The canonical-resolution bound applies just below the old `n ≥ 8` cutoff. -/
example {s : ℕ} (h : (ResKHierarchy.resKHierarchyCNF 1 7).RefutableInSize s) :
    1 ≤ 3 * s := by
  simpa using
    (ResKHierarchy.resolution_vs_res2_exponential_separation (n := 7) (by decide)).2.2.2 s h

/-- Concrete non-vacuous instantiation of the `Res(1)` vs `Res(2)` separation at `n = 650`
(yielding `8 ≤ 3 * s`, hence `s ≥ 3`) and the superpolynomial separation at `k = 2, d = 3`. -/
theorem witness_resK_hierarchy :
    (¬ (ResKHierarchy.resKHierarchyCNF 1 650).Satisfiable ∧
      (∀ c ∈ ResKHierarchy.resKHierarchyCNF 1 650, c.width ≤ 6) ∧
      ResK.RefutableInSize 2 (ResKHierarchy.resKHierarchyCNF 1 650)
        (ResKHierarchy.resKUpperConst 1 * 650 ^ 3) ∧
      ∀ s, (ResKHierarchy.resKHierarchyCNF 1 650).RefutableInSize s → 8 ≤ 3 * s) ∧
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      ¬ (ResKHierarchy.resKHierarchyCNF 2 n).Satisfiable ∧
      (∀ c ∈ ResKHierarchy.resKHierarchyCNF 2 n, c.width ≤ 9) ∧
      ResK.RefutableInSize 3 (ResKHierarchy.resKHierarchyCNF 2 n)
        (ResKHierarchy.resKUpperConst 2 * n ^ 3) ∧
      ¬ ResK.RefutableInSize 2 (ResKHierarchy.resKHierarchyCNF 2 n) (n ^ 3)) :=
  ⟨ResKHierarchy.resolution_vs_res2_exponential_separation (n := 650) (by omega),
   ResKHierarchy.resK_strict_hierarchy_superpolynomial (k := 2) (by omega) 3⟩

/-- Concrete checks for `@[expose]` evaluation on `xorLiftClause`/`resKHierarchyCNF`,
`card_blockSample`, `xorHeight_le`, and non-vacuous duplicate-literal `Clause.width ≤ 1` in
`width_le_of_mem_restrictBy_xorLiftCNF`. -/
theorem witness_xorLift_expose_and_width :
    let ω₀ : Fin 1 → ResKHierarchy.BlockSample 1 := fun _ => ⟨0, fun _ => false⟩
    let φ : CNF (Fin 1) := [[((0 : Fin 1), true), ((0 : Fin 1), true)]]
    (ResKHierarchy.xorLiftClause 1 [((0 : Fin 1), true)]).length = 2 ∧
    ResKHierarchy.resKHierarchyCNF 0 1 = ResKHierarchy.xorLiftCNF 0 (CNF.orderingExt 1) ∧
    Fintype.card (ResKHierarchy.BlockSample 1) = 8 ∧
    ResKHierarchy.xorHeight 1 1 1 ≤ 1 * ResKHierarchy.xorHeightConst 1 ∧
    ((ResKHierarchy.xorLiftCNF 1 φ).restrictBy (ResKHierarchy.blockRestrict ω₀)) ≠ [] ∧
    ∀ (ω : Fin 1 → ResKHierarchy.BlockSample 1) {c' : Clause (Fin 1 × Fin 2)},
      c' ∈ (ResKHierarchy.xorLiftCNF 1 φ).restrictBy (ResKHierarchy.blockRestrict ω) →
      c'.width ≤ 1 := by
  intro ω₀ φ
  refine ⟨by decide, rfl, by simp [ResKHierarchy.card_blockSample], ResKHierarchy.xorHeight_le 1 1,
    by decide, fun ω c' hc' => ResKHierarchy.width_le_of_mem_restrictBy_xorLiftCNF
      (φ := φ) (w := 1) (fun c hc => by simp only [φ, List.mem_singleton] at hc; subst hc; decide)
      ω hc'⟩

end CslibFrontierTests.Logics.Propositional.Resolution.ResKHierarchy
end

/-! ## Logics/Propositional/Resolution/ResKLowerBound.lean -/

section
open Cslib.Logic.PL

namespace CslibFrontierTests.Logics.Propositional.Resolution.ResKLowerBound

/-- `decodeCoord` maps `0 ↦ some true`, `1 ↦ some false`, and `2 ↦ none` for `M = 2`. -/
theorem witness_decodeCoord :
    SBI.decodeCoord 2 ⟨0, by omega⟩ = some true ∧
      SBI.decodeCoord 2 ⟨1, by omega⟩ = some false ∧
      SBI.decodeCoord 2 ⟨2, by omega⟩ = none := by
  decide

/-- Concrete values of `sbiCover` and `sbiHeight` at `M = 1, k = 1, b = 1`. -/
theorem witness_sbiHeight :
    SBI.sbiCover 1 1 1 = 2 ∧ SBI.sbiHeight 1 1 1 = 2 := by
  decide

/-- `normalizeDNF` deduplicates literals and drops contradictory terms. -/
theorem witness_normalizeDNF :
    let F : DNF (Fin 2) :=
      [[((0 : Fin 2), true), ((0 : Fin 2), true)], [((0 : Fin 2), true), ((0 : Fin 2), false)]]
    SBI.normalizeDNF F = [[((0 : Fin 2), true)]] ∧
      ∀ σ : Fin 2 → Bool, (SBI.normalizeDNF F).eval σ = F.eval σ := by
  refine ⟨by decide, ?_⟩
  exact (SBI.normalizeDNF_spec (k := 2) (by decide)).2

/-- Concrete strictly-positive-LHS application of `sbiSwitching_prob_le` at `M = 2, k = 1, b = 1`
on a 5-variable OR 1-DNF over `Fin 5` with a duplicated literal in term 0 (`t.length = 2 > 1`
while `DNF.termWidth F = 1 ≤ 1`; `sbiHeight 2 1 1 = 4`, so the all-free restriction has
decision-tree depth `5 > 4` and strictly positive probability). -/
theorem witness_sbiSwitching :
    let F : DNF (Fin 5) :=
      [[((0 : Fin 5), true), ((0 : Fin 5), true)], [(1, true)], [(2, true)], [(3, true)],
        [(4, true)]]
    0 < SBI.restrictProb 2 (fun ω : Fin 5 → Fin (2 * 2) =>
        ¬ SBI.HasShallowTree F (SBI.decodeRestrict 2 ω) (SBI.sbiHeight 2 1 1)) ∧
    SBI.restrictProb 2 (fun ω : Fin 5 → Fin (2 * 2) =>
        ¬ SBI.HasShallowTree F (SBI.decodeRestrict 2 ω) (SBI.sbiHeight 2 1 1)) ≤
      (1 / 2 : ℝ) ^ 1 := by
  intro F
  refine ⟨?_, SBI.sbiSwitching_prob_le (M := 2) (by omega) 1 1 F (by decide)⟩
  let ω₀ : Fin 5 → Fin (2 * 2) := fun _ => ⟨2, by omega⟩
  have hnot : ¬ SBI.HasShallowTree F (SBI.decodeRestrict 2 ω₀) (SBI.sbiHeight 2 1 1) := by
    rintro ⟨T, hTd, hTc⟩
    have hsub := Cslib.DecisionTree.subset_queries_of_forall_update_ne hTc
      (x := fun _ => false) (S := Finset.univ) fun i _ => by
        fin_cases i <;> decide
    have hcard := (Finset.card_le_card hsub).trans (T.card_queries_le_depth _)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have hh : SBI.sbiHeight 2 1 1 = 4 := by decide
    omega
  have hne : Nonempty (Fin 5 → Fin (2 * 2)) := ⟨ω₀⟩
  simp only [SBI.restrictProb, hne, ↓reduceDIte]
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr
    ⟨ω₀, hnot, Cslib.Probability.PMF.mem_support_uniformOfFintype ω₀⟩

/-- Concrete `WClause` / `toCNF` witness and non-vacuous `restrictProb_clause_damaged_le` bound
(`1 * 2 ^ 2 / 8 ^ 1 = 1 / 2 < 1`). -/
theorem witness_wclause_damage :
    let c : SBI.WClause 2 2 := ⟨Function.Embedding.refl (Fin 2), fun _ => true⟩
    let Φ : Fin 1 → SBI.WClause 2 2 := fun _ => c
    SBI.toCNF Φ = [[((0 : Fin 2), true), ((1 : Fin 2), true)]] ∧
      SBI.restrictProb 8 (fun ω : Fin 2 → Fin (2 * 8) =>
        ∃ i : Fin 1, 1 ≤ ((CNF.clauseVars (Φ i).toClause).filter
          fun v => SBI.decodeCoord 8 (ω v) ≠ none).card) ≤
        ((1 : ℕ) : ℝ) * (2 : ℝ) ^ 2 / (8 : ℝ) ^ 1 :=
  ⟨by decide, SBI.restrictProb_clause_damaged_le (M := 8) (q := 1) (by omega) _⟩

/-- Concrete non-vacuous instantiation of `exists_unsat_expanding_wcnf` at `w = 8` and
`n = 2 * SBI.expandDenom 8` (`n / SBI.expandDenom 8 = 2`), retaining both unsatisfiability and
the variable-expansion lower bound. -/
theorem witness_exists_unsat_expanding_wcnf :
    ∃ Φ : Fin (2 ^ 8 * (2 * SBI.expandDenom 8)) → SBI.WClause (2 * SBI.expandDenom 8) 8,
      ¬ (SBI.toCNF Φ).Satisfiable ∧
      ∀ I : Finset (Fin (2 ^ 8 * (2 * SBI.expandDenom 8))), 1 ≤ I.card → I.card ≤ 2 →
        13 * I.card < 2 * (I.biUnion fun i => CNF.clauseVars (Φ i).toClause).card := by
  have hden : 8 ≤ SBI.expandDenom 8 := by
    unfold SBI.expandDenom
    exact Nat.le_mul_of_pos_right 8 (Nat.pow_pos (by decide))
  obtain ⟨Φ, hunsat, hexp⟩ := SBI.exists_unsat_expanding_wcnf
    (n := 2 * SBI.expandDenom 8) (w := 8) (by omega) (by omega)
  exact ⟨Φ, hunsat, fun I hI1 hI2 =>
    hexp I hI1 (hI2.trans_eq (Nat.mul_div_left 2 (by omega)).symm)⟩

/-- Concrete instantiation of the exponential and superpolynomial general `Res(k)` lower bounds. -/
theorem witness_resK_lower_bounds :
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ φ : CNF (Fin n), ¬ φ.Satisfiable ∧ φ.length = 2 ^ 32 * n ∧
        (∀ c ∈ φ, c.width ≤ 32) ∧
        ∀ s : ℕ, ResK.RefutableInSize 1 φ s → (2 : ℝ) ^ ((n : ℝ) ^ (1 / (8 : ℝ)) / 2) ≤ s) ∧
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ φ : CNF (Fin n), ¬ φ.Satisfiable ∧ φ.length = 2 ^ 32 * n ∧
        (∀ c ∈ φ, c.width ≤ 32) ∧ ¬ ResK.RefutableInSize 1 φ (n ^ 2)) :=
  ⟨by simpa using SBI.exists_unsat_wcnf_resK_size_ge (k := 1) (le_refl 1),
   by simpa using SBI.exists_unsat_wcnf_resK_superpolynomial (k := 1) (le_refl 1) 2⟩

end CslibFrontierTests.Logics.Propositional.Resolution.ResKLowerBound
end

/-! ## Logics/Propositional/Resolution/ResLin.lean -/

section
open Cslib Cslib.Logic.PL

namespace CslibFrontierTests.Logics.Propositional.Resolution.ResLin

/-- A concrete `Res(lin_ℚ)` refutation of `[x₀] ∧ [¬x₀]` via `toResLin_of_resolution`. -/
theorem witness_resLin_refutation :
    ResLin.RefutableInSize (R := ℚ)
      (ResLin.cnfToLinClauses
        ([[((0 : Fin 1), true)], [((0 : Fin 1), false)]] : CNF (Fin 1))) 6 := by
  let φ : CNF (Fin 1) := [[((0 : Fin 1), true)], [((0 : Fin 1), false)]]
  have h1 : CNF.IsProof φ [[((0 : Fin 1), true)]] :=
    CNF.IsProof.nil.mem (by simp [φ])
  have h2 : CNF.IsProof φ [[((0 : Fin 1), false)], [((0 : Fin 1), true)]] :=
    h1.mem (by simp [φ])
  have h3 : CNF.IsProof φ ([] :: [[((0 : Fin 1), false)], [((0 : Fin 1), true)]]) := by
    have hr := h2.resolvent (c₁ := [(0, true)]) (c₂ := [(0, false)]) (v := (0 : Fin 1))
      (by simp) (by simp) (by simp) (by simp)
    simpa [Clause.resolvent] using hr
  exact ResLin.toResLin_of_resolution (s := 3) ⟨_, h3, by simp, by decide⟩

/-- Soundness rules out a `Res(lin_ℚ)` refutation of the satisfiable formula `[x₀]`. -/
theorem witness_sound_satisfiable :
    ¬ ResLin.RefutableInSize (R := ℚ)
      (ResLin.cnfToLinClauses ([[((0 : Fin 1), true)]] : CNF (Fin 1))) 10 := by
  intro href
  exact href.not_satisfiable ⟨fun _ => true, by decide⟩

/-- The 2-vertex, 1-edge odd-charge Tseitin formula has a `Res(⊕)` refutation
using at most `306` symbols. -/
theorem witness_resXor_two_vertex_tseitin :
    let ends : Fin 1 → Sym2 (Fin 2) := fun _ => s((0 : Fin 2), (1 : Fin 2))
    let χ : Fin 2 → Bool := fun v => decide (v = 0)
    ResLin.ResXorRefutableInSymbols (CNF.tseitinFormula ends χ) 306 := by
  intro ends χ
  have hdeg : ∀ v : Fin 2, (Multigraph.incidence ends v).card ≤ 1 := fun v =>
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  have hodd : parityOn (Finset.univ : Finset (Fin 2)) χ = true := by decide
  simpa using ResLin.refutableInSymbols_resXor_tseitin ends χ (Δ := 1) hdeg hodd

/-- A `Res(⊕)` refutation of `grid3TseitinCNF 0` uses at most `2006` symbols. -/
theorem witness_resXor_grid3Tseitin_zero :
    ResLin.ResXorRefutableInSymbols (Tseitin.grid3TseitinCNF 0) 2006 := by
  simpa using ResLin.refutableInSymbols_resXor_grid3Tseitin 0

/-- For `BVP_0(42)`, Cutting Planes has a refutation of coefficient cost at most `240284`.
Every rational Res(lin) refutation has magnitude cost including line delimiters at least
`302698`, by `2 ^ 41 ≤ 24 * (proofBitSize ls) ^ 2`. The test also checks the cost of zero.
These bounds exclude encoding overhead and prove no lower bound on the number of clauses. -/
theorem witness_bvp_bounds :
    ResLin.ratMagnitudeBits (0 : ℚ) = 2 ∧
      CuttingPlanes.RefutableInBitSize (ResLin.bvpIneqs 42) 240284 ∧
      ∀ ls : List (ResLin.LinClause (Fin 42) ℚ),
        ResLin.IsProof (ResLin.bvpClauses 42) ls → (∅ : ResLin.LinClause (Fin 42) ℚ) ∈ ls →
        2 ^ 41 ≤ 24 * (ResLin.proofBitSize ls) ^ 2 ∧ 302698 ≤ ResLin.proofBitSize ls := by
  refine ⟨by simp [ResLin.ratMagnitudeBits], by simpa using ResLin.refutableInBitSize_bvp 42,
    fun ls hls hbot => ?_⟩
  have hlb : 2 ^ 41 ≤ 24 * (ResLin.proofBitSize ls) ^ 2 := by
    simpa using ResLin.two_pow_le_bitSize_sq_bvp (n := 42) (by decide) hls hbot
  refine ⟨hlb, ?_⟩
  by_contra hlt
  have hle : ResLin.proofBitSize ls ≤ 302697 := by omega
  nlinarith

/-- Rational semantics bridge on `BVP_0(2)`: `x = (-1, 0)` satisfies both `bvpIneqs 2` and
`bvpEq 2`, while `x = (0, 0)` falsifies both. -/
example :
    (∀ I ∈ ResLin.bvpIneqs 2,
      (I.bound : ℚ) ≤ ∑ i : Fin 2, (I.coeff i : ℚ) * (if i = 0 then (-1 : ℚ) else 0)) ∧
    ¬ (∀ I ∈ ResLin.bvpIneqs 2,
      (I.bound : ℚ) ≤ ∑ i : Fin 2, (I.coeff i : ℚ) * (0 : ℚ)) := by
  rw [ResLin.bvpIneqs_iff_bvpEq, ResLin.bvpIneqs_iff_bvpEq]
  constructor <;> simp [ResLin.bvpEq]

/-- Positive `Res(lin_ℚ)` refutability witness for `BVP_0(2)`: `1 + x₀ + 2 x₁ = 0` is refutable
in `ResLin.IsProof` via Boolean axioms, linear combinations, and simplification. -/
theorem witness_bvp_refutable :
    ∃ ls : List (ResLin.LinClause (Fin 2) ℚ),
      ResLin.IsProof (ResLin.bvpClauses 2) ls ∧ (∅ : ResLin.LinClause (Fin 2) ℚ) ∈ ls := by
  let e₀ : ResLin.LinEq (Fin 2) ℚ := ResLin.bvpEq 2
  let e₁ : ResLin.LinEq (Fin 2) ℚ := ⟨Finsupp.single 1 2, 1⟩
  let e₂ : ResLin.LinEq (Fin 2) ℚ := ⟨Finsupp.single 1 2, 2⟩
  let l00 : ResLin.LinEq (Fin 2) ℚ := ResLin.LinEq.lit 0 false
  let l01 : ResLin.LinEq (Fin 2) ℚ := ResLin.LinEq.lit 0 true
  let l10 : ResLin.LinEq (Fin 2) ℚ := ResLin.LinEq.lit 1 false
  let l11 : ResLin.LinEq (Fin 2) ℚ := ResLin.LinEq.lit 1 true
  have heq1 : (1 : ℚ) • e₀ + (-1 : ℚ) • l00 = e₁ := by
    refine ResLin.LinEq.ext (Finsupp.ext fun i => ?_)
      (by simp [e₀, e₁, l00, ResLin.bvpEq, ResLin.LinEq.lit])
    fin_cases i <;> simp [e₀, e₁, l00, ResLin.bvpEq, ResLin.LinEq.lit]
  have heq2 : (1 : ℚ) • e₀ + (-1 : ℚ) • l01 = e₂ := by
    refine ResLin.LinEq.ext (Finsupp.ext fun i => ?_)
      (by norm_num [e₀, e₂, l01, ResLin.bvpEq, ResLin.LinEq.lit])
    fin_cases i <;> simp [e₀, e₂, l01, ResLin.bvpEq, ResLin.LinEq.lit]
  have hc2 : (1 : ℚ) • e₂ + (-2 : ℚ) • l10 = ResLin.LinEq.ofConst 2 := by
    refine ResLin.LinEq.ext (Finsupp.ext fun i => ?_)
      (by norm_num [e₂, l10, ResLin.LinEq.lit, ResLin.LinEq.ofConst])
    fin_cases i <;> simp [e₂, l10, ResLin.LinEq.lit, ResLin.LinEq.ofConst]
  have hc1 : (1 : ℚ) • e₁ + (-2 : ℚ) • l10 = ResLin.LinEq.ofConst 1 := by
    refine ResLin.LinEq.ext (Finsupp.ext fun i => ?_)
      (by norm_num [e₁, l10, ResLin.LinEq.lit, ResLin.LinEq.ofConst])
    fin_cases i <;> simp [e₁, l10, ResLin.LinEq.lit, ResLin.LinEq.ofConst]
  have hc4 : (1 : ℚ) • e₂ + (-2 : ℚ) • l11 = ResLin.LinEq.ofConst 4 := by
    refine ResLin.LinEq.ext (Finsupp.ext fun i => ?_)
      (by norm_num [e₂, l11, ResLin.LinEq.lit, ResLin.LinEq.ofConst])
    fin_cases i <;> simp [e₂, l11, ResLin.LinEq.lit, ResLin.LinEq.ofConst]
  have hc3 : (1 : ℚ) • e₁ + (-2 : ℚ) • l11 = ResLin.LinEq.ofConst 3 := by
    refine ResLin.LinEq.ext (Finsupp.ext fun i => ?_)
      (by norm_num [e₁, l11, ResLin.LinEq.lit, ResLin.LinEq.ofConst])
    fin_cases i <;> simp [e₁, l11, ResLin.LinEq.lit, ResLin.LinEq.ofConst]
  have h1 : ResLin.IsProof (ResLin.bvpClauses 2) [{e₀}] :=
    ResLin.IsProof.nil.hyp (by simp [ResLin.bvpClauses, e₀])
  have h2 := h1.boolAx 0
  have h3 := h2.boolAx 1
  have h4 := h3.linComb (α := 1) (β := -1) (C₁ := ∅) (C₂ := {l01}) (e₁ := e₀) (e₂ := l00)
    (by simp) (by simp [ResLin.boolAxiom, l00, l01])
  rw [heq1, Finset.empty_union] at h4
  have h5 := h4.linComb (α := 1) (β := -1) (C₁ := ∅) (C₂ := {e₁}) (e₁ := e₀) (e₂ := l01)
    (by simp) (by simp [Finset.pair_comm])
  rw [heq2, Finset.empty_union] at h5
  have h6 := h5.linComb (α := 1) (β := -2) (C₁ := {e₁}) (C₂ := {l11}) (e₁ := e₂) (e₂ := l10)
    (by simp) (by simp [ResLin.boolAxiom, l10, l11])
  rw [hc2] at h6
  have h7 := h6.simplify (c := 2) (by norm_num) (C := {e₁} ∪ {l11}) (by simp)
  have h8 := h7.linComb (α := 1) (β := -2) (C₁ := {l11}) (C₂ := {l11}) (e₁ := e₁) (e₂ := l10)
    (by simp [Finset.singleton_union]) (by simp [ResLin.boolAxiom, l10, l11])
  rw [hc1, Finset.union_self] at h8
  have h9 := h8.simplify (c := 1) (by norm_num) (C := {l11}) (by simp)
  have h10 := h9.linComb (α := 1) (β := -2) (C₁ := {e₁}) (C₂ := ∅) (e₁ := e₂) (e₂ := l11)
    (by simp) (by simp)
  rw [hc4, Finset.union_empty] at h10
  have h11 := h10.simplify (c := 4) (by norm_num) (C := {e₁}) (by simp)
  have h12 := h11.linComb (α := 1) (β := -2) (C₁ := ∅) (C₂ := ∅) (e₁ := e₁) (e₂ := l11)
    (by simp) (by simp)
  rw [hc3, Finset.union_empty] at h12
  have h13 := h12.simplify (c := 3) (by norm_num) (C := ∅) (by simp)
  exact ⟨_, h13, List.mem_cons_self⟩

end CslibFrontierTests.Logics.Propositional.Resolution.ResLin
end

/-! ## Logics/Propositional/ResS.lean -/

section
open Cslib.Logic.PL

namespace CslibFrontierTests.Logics.Propositional.ResS

/-- The unsatisfiable two-unit CNF `{x₀} ∧ {¬x₀}` on `Fin 1`. -/
abbrev unitConflict : CNF (Fin 1) :=
  [[(0, true)], [(0, false)]]

/-- Complete 3-line syntactic `Res(1)` refutation of `unitConflict` deriving the empty DNF `[]`
via two initial-clause steps and one `cut` on `J = [(0, true)]`. -/
theorem unitConflict_resSRefutableInSize : ResSRefutableInSize 1 unitConflict 3 := by
  have h₁ : ResSIsProof 1 unitConflict [[[(0, true)]]] :=
    ResSIsProof.nil.mem List.mem_cons_self le_rfl
  have h₂ : ResSIsProof 1 unitConflict [[[(0, false)]], [[(0, true)]]] :=
    h₁.mem (List.mem_cons_of_mem _ List.mem_cons_self) le_rfl
  have h₃ : ResSIsProof 1 unitConflict [[], [[(0, false)]], [[(0, true)]]] :=
    h₂.cut (D₁ := []) (D₂ := []) (J := [(0, true)])
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self le_rfl
  exact ⟨_, h₃, List.mem_cons_self, le_rfl⟩

/-- `Res(1)` soundness witnesses `¬ unitConflict.Satisfiable`. -/
example : ¬ unitConflict.Satisfiable :=
  ResSIsProof.not_satisfiable_of_refutable unitConflict_resSRefutableInSize

/-- Complete 3-line ordinary resolution refutation of `unitConflict`, converted into a 3-vertex
`SearchDAG 1 unitConflict` via `SearchDAG.exists_ofCNFIsProof`, passed through `restrictBy` and
`stripTautologies`, and converted back to `unitConflict.RefutableInSize 3` via
`SearchDAG.toCNFRefutableInSize`. -/
theorem unitConflict_bridge_roundtrip :
    (∃ B : SearchDAG 1 unitConflict, B.size = 3 ∧
      ∀ u, ∀ c ∈ B.stripTautologies.recs u, CNF.isTautClause c = false) ∧
    unitConflict.RefutableInSize 3 := by
  have hp₁ : unitConflict.IsProof [[(0, true)]] :=
    CNF.IsProof.nil.mem List.mem_cons_self
  have hp₂ : unitConflict.IsProof [[(0, false)], [(0, true)]] :=
    hp₁.mem (List.mem_cons_of_mem _ List.mem_cons_self)
  have hp₃ : unitConflict.IsProof
      ([Clause.resolvent [(0, true)] [(0, false)] 0, [(0, false)], [(0, true)]]) :=
    hp₂.resolvent 0 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
  have hres_nil : Clause.resolvent ([(0, true)] : Clause (Fin 1)) [(0, false)] 0 = [] := by decide
  rw [hres_nil] at hp₃
  obtain ⟨B, hB⟩ := SearchDAG.exists_ofCNFIsProof hp₃ List.mem_cons_self
  have hsz : B.size = 3 := hB
  let B' := (B.stripTautologies.restrictBy fun _ => none).stripTautologies
  have hB'_ref : (unitConflict.restrictBy fun _ => none).RefutableInSize 3 := by
    have hsz' : B'.size = 3 := by simp [B', hsz]
    exact hsz' ▸ B'.toCNFRefutableInSize
  have hrestr : (unitConflict.restrictBy fun _ => none) = unitConflict := by decide
  rw [hrestr] at hB'_ref
  exact ⟨⟨B, hsz, B.isTautClause_eq_false_of_mem_stripTautologies⟩, hB'_ref⟩

/-- Direct 3-vertex branching `1`-program for `unitConflict` (querying `x₀` at root `0`, ending
in sinks at vertices `1` and `2`), yielding `unitConflict.RefutableInSize 3` directly through
`SearchDAG.toCNFRefutableInSize` and matching `CNF.refutableInSize_iff_exists_searchDAG`, while
no `2`-line ordinary resolution refutation (and hence no `2`-vertex `SearchDAG 1`) exists. -/
def unitConflictDAG : SearchDAG 1 unitConflict where
  size := 3
  size_pos := by decide
  recs
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [[(0, true)]]
    | ⟨2, _⟩ => [[(0, false)]]
  root_eq := rfl
  clause_length_le u c hc := by
    match u with
    | ⟨0, _⟩ => simp at hc
    | ⟨1, _⟩ | ⟨2, _⟩ => simp_all
  step
    | ⟨0, _⟩ => .newQuery [(0, true)] le_rfl ⟨1, by decide⟩ ⟨2, by decide⟩
        (Fin.lt_def.mpr Nat.zero_lt_one) (Fin.lt_def.mpr (Nat.zero_lt_succ 1))
        (fun c hc => ⟨c, hc, fun l hl => Or.inl hl⟩)
        (fun c hc => ⟨c, hc, fun l hl => Or.inl hl⟩)
    | ⟨1, _⟩ => .sink [(0, false)] (by decide) (by simp [Std.Internal.Sat.Literal.negate])
    | ⟨2, _⟩ => .sink [(0, true)] (by decide) (by simp [Std.Internal.Sat.Literal.negate])

example : unitConflict.RefutableInSize 3 ∧ ¬ unitConflict.RefutableInSize 2 ∧
    ¬ ∃ B : SearchDAG 1 unitConflict, B.size ≤ 2 := by
  have hnot2 : ¬ unitConflict.RefutableInSize 2 := by
    rintro ⟨ls, hp, hnil, hlen⟩
    have hne : ∀ c ∈ unitConflict, c ≠ [] := by decide
    rcases ls with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩
    · cases hnil
    · cases hp with
      | mem _ hc => exact hne c₁ hc (List.mem_singleton.mp hnil).symm
      | resolvent _ _ h₁ => cases h₁
    · cases hp with
      | mem htail hc =>
        rcases List.mem_cons.mp hnil with rfl | hnil
        · exact hne _ hc rfl
        · cases htail with
          | mem _ hc₂ => exact hne c₂ hc₂ (List.mem_singleton.mp hnil).symm
          | resolvent _ _ h₁ => cases h₁
      | resolvent _ htail h₁ h₂ hv₁ hv₂ =>
        obtain rfl := List.mem_singleton.mp h₁
        obtain rfl := List.mem_singleton.mp h₂
        cases htail with
        | mem _ hc =>
          rcases List.mem_cons.mp hc with rfl | hc
          · simp at hv₂
          · obtain rfl := List.mem_singleton.mp hc; simp at hv₁
        | resolvent _ _ h' => cases h'
    · simp at hlen
  exact ⟨unitConflictDAG.toCNFRefutableInSize, hnot2,
    fun h => hnot2 (CNF.refutableInSize_iff_exists_searchDAG.mpr h)⟩

end CslibFrontierTests.Logics.Propositional.ResS
end

/-! ## Logics/Propositional/QBF/QResolution.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.QBF.QResolution

open Cslib.Logic.PL Cslib.Logic.PL.QBF

/-- Concrete false 2-variable PCNF `∃ 0 ∀ 1. (0 ∨ 1) ∧ (¬0 ∨ ¬1)`. -/
def toyPCNF : PCNF (Fin 2) where
  pref := [(true, [0]), (false, [1])]
  matrix := [[(0, true), (1, true)], [(0, false), (1, false)]]

/-- `toyPCNF` is well-formed. -/
theorem toyPCNF_wellFormed : toyPCNF.WellFormed := by
  refine ⟨by decide, fun v hv => ?_⟩
  fin_cases v <;> decide

/-- Explicit `Q-Resolution` refutation of `toyPCNF` via universal reduction on `1` and resolution
on `0`, yielding `toyPCNF.toQBF.eval (fun _ => false) = false` by soundness. -/
theorem test_toyPCNF_qRes_refutation :
    ∃ ls : List (Clause (Fin 2)),
      toyPCNF.IsProof false ls ∧ [] ∈ ls ∧
      toyPCNF.toQBF.eval (fun _ => false) = false := by
  let c₁ : Clause (Fin 2) := [(0, true), (1, true)]
  let c₂ : Clause (Fin 2) := [(0, false), (1, false)]
  have h1 : toyPCNF.IsProof false [c₁] :=
    PCNF.IsProof.nil.axiom_ (by simp [toyPCNF, c₁]) (by decide)
  have h2 : toyPCNF.IsProof false [c₂, c₁] :=
    h1.axiom_ (by simp [toyPCNF, c₂]) (by decide)
  have hred₁ : ∀ l ∈ c₁, toyPCNF.isEx l.1 = true → toyPCNF.level l.1 < toyPCNF.level 1 := by
    intro l hl hex
    simp only [c₁, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · decide
    · exact absurd hex (by decide)
  have hred₂ : ∀ l ∈ c₂, toyPCNF.isEx l.1 = true → toyPCNF.level l.1 < toyPCNF.level 1 := by
    intro l hl hex
    simp only [c₂, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · decide
    · exact absurd hex (by decide)
  have h3 : toyPCNF.IsProof false [[(0, true)], c₂, c₁] :=
    h2.univRed 1 (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) hred₁
  have h4 : toyPCNF.IsProof false [[(0, false)], [(0, true)], c₂, c₁] :=
    h3.univRed 1 (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) hred₂
  have h5 : toyPCNF.IsProof false [[], [(0, false)], [(0, true)], c₂, c₁] :=
    h4.resolvent 0 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (Or.inl (by decide)) (by decide) (by decide) (by decide)
  exact ⟨_, h5, List.mem_cons_self, h5.soundness toyPCNF_wellFormed.1 List.mem_cons_self⟩

/-- Open-`PCNF` boundary witness: variable `1` is free (`¬ Φ.WellFormed`), yet `Φ.prefVars.Nodup`
suffices for `PCNF.IsProof.soundness` and `PCNF.IsProof.exists_winningStrategy`. -/
example :
    let Φ : PCNF ℕ := ⟨[(true, [0])], [[(0, true)], [(0, false)], [(1, false)]]⟩
    let ls : List (Clause ℕ) := [[], [(0, false)], [(0, true)]]
    ¬ Φ.WellFormed ∧ Φ.prefVars.Nodup ∧ Φ.IsProof false ls ∧ [] ∈ ls ∧
      Φ.toQBF.eval (fun _ => false) = false := by
  intro Φ ls
  have h1 : Φ.IsProof false [[(0, true)]] :=
    PCNF.IsProof.nil.axiom_ (by simp [Φ]) (by decide)
  have h2 : Φ.IsProof false [[(0, false)], [(0, true)]] :=
    h1.axiom_ (by simp [Φ]) (by decide)
  have h3 : Φ.IsProof false ls :=
    h2.resolvent 0 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (Or.inl (by decide)) (by decide) (by decide) (by decide)
  have hnotwf : ¬ Φ.WellFormed := fun h => by
    have hm := h.2 1 (by dsimp [Φ]; decide)
    simp [Φ, PCNF.prefVars, PCNF.prefVarsList] at hm
  exact ⟨hnotwf, by decide, h3, List.mem_cons_self, h3.soundness (by decide) List.mem_cons_self⟩

/-- Concrete `KBKF_8` strict separation: `QU-Res` refutes `KBKF_8` in `≤ 104` lines while every
`Q-Res` refutation needs `> 104` (at least `128`) lines. -/
example :
    (kbkfPCNF 8).RefutableInSize true 104 ∧
    ∀ s, (kbkfPCNF 8).RefutableInSize false s → 104 < s :=
  qRes_lt_quRes_kbkf 8 (by decide)

/-- Concrete `QParity_16` `QU-Resolution` lower-bound instance: `4 ≤ 9 * s` (so `s ≥ 1`), and
for `QParity_64`, `256 ≤ 9 * s` (so `s ≥ 29`). -/
example {s : ℕ} (h : (qParityPCNF 64).RefutableInSize true s) : 29 ≤ s := by
  have hlb := qParity_quRes_lowerBound 64 s h
  omega

/-- Concrete `QDotProduct_2` well-formedness and falsity witness. -/
example :
    (qDotProductPCNF 2).WellFormed ∧ (qDotProductPCNF 2).toQBF.eval (fun _ => false) = false :=
  ⟨qDotProductPCNF_wellFormed 2, qDotProductPCNF_eval_false 2⟩

/-- Concrete `QDotProduct_16` `QU-Resolution` lower-bound instance: `255 ≤ s` (from
`2^16 ≤ (s + 1)^2`). -/
example {s : ℕ} (h : (qDotProductPCNF 16).RefutableInSize true s) : 255 ≤ s := by
  have hlb := qDotProduct_quRes_lowerBound 16 s h
  nlinarith

/-- Concrete `QParity_2` well-formedness and falsity witness. -/
example : (qParityPCNF 2).WellFormed ∧ (qParityPCNF 2).toQBF.eval (fun _ => false) = false :=
  ⟨qParityPCNF_wellFormed 2, qParityPCNF_eval_false 2⟩

end CslibFrontierTests.Logics.Propositional.QBF.QResolution
end
