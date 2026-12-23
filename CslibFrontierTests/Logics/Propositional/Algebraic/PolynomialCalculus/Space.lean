/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.DisjointConjunction
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.MultilinearPCR
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Space
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SpaceWidth
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinSeparations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! # Tests for Polynomial Calculus / PCR space, multilinear PCR, and Tseitin -/

set_option linter.privateModule false

/-! ## Logics/Propositional/Algebraic/PolynomialCalculus/Space.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.Space

open Cslib.Logic.PL MvPolynomial

/-- Direct space-`1` PC refutation of the singleton system `[1]` over `ℚ`, certifying non-vacuity of
`PC.RefutableInTotalSpace` and `PC.RefutableInSpace`. -/
example : PC.RefutableInTotalSpace ([1] : List (MvPolynomial (Fin 1) ℚ)) 1 := by
  classical
  refine ⟨[.download 1], {1}, .stepL ⟨PC.ConfigStep.download (List.mem_singleton_self _)
    (fun _ => Finset.mem_insert), ?_⟩ .refl, Finset.mem_singleton_self 1⟩
  simp [PC.totalMonomialSpace]

/-- Soundness boundary: the satisfiable system `[X 0]` has no bounded-space PC refutation over `ℚ`
(for any space bound `s`). -/
example (s : ℕ) : ¬ PC.RefutableInSpace ([X 0] : List (MvPolynomial (Fin 1) ℚ)) s := by
  intro h
  obtain ⟨f, hf, hne⟩ := h.exists_eval_ne_zero (fun _ => 0)
  rw [List.mem_singleton] at hf
  subst hf
  simp at hne

/-- Minimum-space boundary: no PC system over a nontrivial ring is refutable in space `0`. -/
example (F : List (MvPolynomial (Fin 1) ℤ)) : ¬ PC.RefutableInSpace F 0 := fun h =>
  Nat.not_succ_le_zero 0 h.one_le

/-- Concrete 1-variable unsatisfiable CNF `x₀ ∧ ¬x₀` has a resolution refutation in clause space
`3`, and hence a PCR refutation in total monomial space `11` over `ZMod 2` and distinct-monomial
space `11` over `ℚ` by the ABRW simulation. -/
private def unitContradiction : CNF (Fin 1) := [[(0, true)], [(0, false)]]

private theorem unitContradiction_refutableInSpace : unitContradiction.RefutableInSpace 3 := by
  refine ⟨[.download [(0, true)], .download [(0, false)], .infer [(0, true)] [(0, false)] 0],
    {[], [(0, false)], [(0, true)]}, ?_, Finset.mem_insert_self _ _⟩
  refine .stepL ⟨CNF.ConfigStep.download (by simp [unitContradiction]), by decide⟩ ?_
  refine .stepL ⟨CNF.ConfigStep.download (by simp [unitContradiction]), by decide⟩ ?_
  refine .stepL ⟨CNF.ConfigStep.infer 0 (by simp) (by simp) (by simp) (by simp), ?_⟩ .refl
  decide

example : PC.RefutableInTotalSpace (unitContradiction.toPCRPolys (ZMod 2)) 11 :=
  unitContradiction_refutableInSpace.pcr_refutableInTotalSpace

example : PC.RefutableInSpace (unitContradiction.toPCRPolys ℚ) 11 :=
  unitContradiction_refutableInSpace.pcr_refutableInSpace

/-- Soundness certifies unsatisfiability directly from the PCR space refutation. -/
example : ¬ unitContradiction.Satisfiable :=
  CNF.not_satisfiable_of_pcr_refutableInSpace
    (unitContradiction_refutableInSpace.pcr_refutableInSpace (R := ZMod 2))

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.Space
end

/-! ## Logics/Propositional/Algebraic/PolynomialCalculus/SpaceWidth.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.SpaceWidth

open Cslib.Logic.PL

private def unitContradiction : CNF (Fin 1) := [[(0, true)], [(0, false)]]

private theorem unitContradiction_refutableInSpace : unitContradiction.RefutableInSpace 3 := by
  refine ⟨[.download [(0, true)], .download [(0, false)], .infer [(0, true)] [(0, false)] 0],
    {[], [(0, false)], [(0, true)]}, ?_, Finset.mem_insert_self _ _⟩
  refine .stepL ⟨CNF.ConfigStep.download (by simp [unitContradiction]), by decide⟩ ?_
  refine .stepL ⟨CNF.ConfigStep.download (by simp [unitContradiction]), by decide⟩ ?_
  refine .stepL ⟨CNF.ConfigStep.infer 0 (by simp) (by simp) (by simp) (by simp), ?_⟩ .refl
  decide

/-- Concrete space-`11` PCR refutation of `x₀ ∧ ¬x₀` yields resolution width `142` and PCR degree
`143` over `ZMod 2`. -/
example :
    unitContradiction.RefutableInWidth 142 ∧
    PC.RefutableInDegree (unitContradiction.toPCRPolys (ZMod 2)) 143 := by
  have hk : ∀ c ∈ unitContradiction, c.width ≤ 1 := by
    intro c hc
    simp only [unitContradiction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  have hsp : PC.RefutableInSpace (unitContradiction.toPCRPolys (ZMod 2)) 11 :=
    unitContradiction_refutableInSpace.pcr_refutableInSpace
  exact ⟨hsp.refutableInWidth hk, hsp.pcr_refutableInDegree hk⟩

/-- Quantitative extended pigeonhole lower bound: `EPHP^{101}_{100}` requires distinct-monomial PCR
space at least `9` over `ZMod 2`, `ZMod 3`, `ℚ`, and `ℤ`. -/
example {s : ℕ} (h : PC.RefutableInSpace ((CNF.pigeonholeExt 101 100).toPCRPolys (ZMod 2)) s) :
    9 ≤ s := by
  have hsq := CNF.le_sq_of_pcr_refutableInSpace_pigeonholeExt h
  nlinarith

example {s : ℕ} (h : PC.RefutableInSpace ((CNF.pigeonholeExt 101 100).toPCRPolys (ZMod 3)) s) :
    9 ≤ s := by
  have hsq := CNF.le_sq_of_pcr_refutableInSpace_pigeonholeExt h
  nlinarith

example {s : ℕ} (h : PC.RefutableInSpace ((CNF.pigeonholeExt 101 100).toPCRPolys ℚ) s) :
    9 ≤ s := by
  have hsq := CNF.le_sq_of_pcr_refutableInSpace_pigeonholeExt h
  nlinarith

example {s : ℕ} (h : PC.RefutableInTotalSpace ((CNF.pigeonholeExt 101 100).toPCRPolys ℤ) s) :
    9 ≤ s := by
  have hsq := CNF.le_sq_of_pcr_refutableInSpace_pigeonholeExt h.refutableInSpace
  nlinarith

/-- Concrete instantiation of the Tseitin expander family at `n = 4392000`: produces an
unsatisfiable `120`-CNF requiring PCR monomial space at least `7` over both `ZMod 2` and `ℚ`. -/
example : ∃ (m : ℕ) (φ : CNF (Fin m)),
    (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
    (∀ s, PC.RefutableInSpace (φ.toPCRPolys (ZMod 2)) s → 7 ≤ s) ∧
    (∀ s, PC.RefutableInSpace (φ.toPCRPolys ℚ) s → 7 ≤ s) := by
  obtain ⟨m, -, φ, -, hw, hunsat, hsp⟩ := CNF.exists_forall_pcr_refutableInSpace_le 4392000 le_rfl
  refine ⟨m, φ, hw, hunsat, fun s hs => ?_, fun s hs => ?_⟩
  · have hle := hsp (ZMod 2) s hs
    nlinarith
  · have hle := hsp ℚ s hs
    nlinarith

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.SpaceWidth
end

/-! ## Logics/Propositional/Algebraic/PolynomialCalculus/DisjointConjunction.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.DisjointConjunction

open Cslib.Logic.PL MvPolynomial

/-- A disjoint conjunction of two satisfiable single-variable systems over `ℚ` is not PC-refutable
at any degree `d`. -/
theorem test_disjoint_sat_unrefutable (d : ℕ) :
    ¬ PC.RefutableInDegree
      (([X ()] : List (MvPolynomial Unit ℚ)).map (MvPolynomial.rename Sum.inl) ++
       ([X () - 1] : List (MvPolynomial Unit ℚ)).map (MvPolynomial.rename Sum.inr)) d := by
  rw [PC.refutableInDegree_disjoint_iff]
  rintro (⟨ls, hls, h1, _⟩ | ⟨ls, hls, h1, _⟩)
  · obtain ⟨f, hf, hne⟩ := hls.exists_eval_ne_zero h1 (fun _ => 0)
    obtain rfl := List.mem_singleton.1 hf
    simp at hne
  · obtain ⟨f, hf, hne⟩ := hls.exists_eval_ne_zero h1 (fun _ => 1)
    obtain rfl := List.mem_singleton.1 hf
    simp at hne

/-- Adding a satisfiable disjoint component preserves exact degree-`1` refutability of
`[X (), 1 - X ()]` over `ℚ`. -/
example :
    PC.RefutableInDegree
      (([X ()] : List (MvPolynomial Unit ℚ)).map (MvPolynomial.rename Sum.inl) ++
       ([X (), 1 - X ()] : List (MvPolynomial Unit ℚ)).map (MvPolynomial.rename Sum.inr)) 1 := by
  rw [PC.refutableInDegree_disjoint_iff]
  right
  refine ⟨[1, 1 - X (), X ()], ?_, List.mem_cons_self, ?_⟩
  · have h1 : PC.IsProof ([X (), 1 - X ()] : List (MvPolynomial Unit ℚ)) [X ()] :=
      PC.IsProof.nil.mem List.mem_cons_self
    have h2 : PC.IsProof ([X (), 1 - X ()] : List (MvPolynomial Unit ℚ)) [1 - X (), X ()] :=
      h1.mem (List.mem_cons_of_mem _ List.mem_cons_self)
    have hlin : C (1 : ℚ) * (1 - X ()) + C (1 : ℚ) * X () = (1 : MvPolynomial Unit ℚ) := by
      simp
    simpa [hlin] using h2.linear 1 1 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [PC.degree_le_iff]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      · obtain rfl := List.mem_singleton.mp hp''
        simp

/-- `2`-fold `disjointUnionSigma` of satisfiable systems over `ℚ` is unrefutable at every degree. -/
example (d : ℕ) :
    ¬ PC.RefutableInDegree
      (PC.disjointUnionSigma (V := fun _ : Fin 2 => Unit) (R := ℚ) fun _ => [X ()]) d := by
  rw [PC.refutableInDegree_disjointUnionSigma_iff]
  rintro ⟨_, ls, hls, h1, _⟩
  obtain ⟨f, hf, hne⟩ := hls.exists_eval_ne_zero h1 (fun _ => 0)
  obtain rfl := List.mem_singleton.1 hf
  simp at hne

/-- `PCR` disjoint conjunction of two satisfiable literal systems over `ℚ` is unrefutable. -/
example (d : ℕ) :
    ¬ PC.RefutableInDegree
      (([X ((), true)] : List (MvPolynomial (Literal Unit) ℚ)).map PC.pcrLiftLeft ++
       ([X ((), false)] : List (MvPolynomial (Literal Unit) ℚ)).map PC.pcrLiftRight) d := by
  rw [PC.refutableInDegree_pcr_disjoint_iff]
  rintro (⟨ls, hls, h1, _⟩ | ⟨ls, hls, h1, _⟩) <;>
  · obtain ⟨f, hf, hne⟩ := hls.exists_eval_ne_zero h1 (fun _ => 0)
    obtain rfl := List.mem_singleton.1 hf
    simp at hne

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.DisjointConjunction
end

/-! ## Logics/Propositional/Algebraic/PolynomialCalculus/MultilinearPCR.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.MultilinearPCR

open MvPolynomial Cslib.Logic.PL Cslib.Logic.PL.PCRML

-- Boundary check: `K_ml[x, x̄]` does NOT quotient out `x + x̄ - 1`; `evalThreePointEquiv` maps
-- `x + x̄ - 1` to `(-1, 0, 0)`, witnessing `toMLPoly (X ((), true) + X ((), false) - 1) ≠ 0`.
example :
    let p : MLPoly Unit ℚ :=
      MLPoly.toMLPoly (X ((), true) + X ((), false) - 1 : MvPolynomial (Literal Unit) ℚ)
    MLPoly.evalThreePointEquiv p 0 = -1 ∧
      MLPoly.evalThreePointEquiv p 1 = 0 ∧
      MLPoly.evalThreePointEquiv p 2 = 0 ∧
      p ≠ 0 := by
  intro p
  have hp : p = MLPoly.lit ((), true) + MLPoly.lit ((), false) - 1 := by
    simp [p]
  have hT1 : MLMono.ofLit ((), true) ≠ (1 : MLMono Unit) := fun h => by
    have := congrArg (fun u => ((), true) ∈ u.lits) h
    simp at this
  have hF1 : MLMono.ofLit ((), false) ≠ (1 : MLMono Unit) := fun h => by
    have := congrArg (fun u => ((), false) ∈ u.lits) h
    simp at this
  have hTF : MLMono.ofLit ((), true) ≠ MLMono.ofLit ((), false) := fun h => by
    have := congrArg (fun u => ((), true) ∈ u.lits) h
    simp at this
  have h0 : MLPoly.evalThreePointEquiv p 0 = -1 := by
    simp [hp, MLPoly.lit, MLPoly.coeff_mono, hT1, hF1]
  have h1 : MLPoly.evalThreePointEquiv p 1 = 0 := by
    simp [hp, MLPoly.lit, MLPoly.coeff_mono, hT1, hF1, hT1.symm, hTF.symm]
  have h2 : MLPoly.evalThreePointEquiv p 2 = 0 := by
    simp [hp, MLPoly.lit, MLPoly.coeff_mono, hT1, hF1, hTF, hF1.symm]
  refine ⟨h0, h1, h2, fun hzero => ?_⟩
  rw [hzero, map_zero] at h0
  norm_num at h0

-- `toMLPoly_monomial` collapses a higher-power exponent vector `5 * x³` to `mono (ofLit x) 5`
-- and annihilates a contradictory exponent vector `5 * x * x̄`.
example :
    let m₁ : Literal Unit →₀ ℕ := Finsupp.single ((), true) 3
    let m₂ : Literal Unit →₀ ℕ := Finsupp.single ((), true) 1 + Finsupp.single ((), false) 1
    MLPoly.toMLPoly (monomial m₁ (5 : ℚ)) = MLPoly.mono (MLMono.ofLit ((), true)) 5 ∧
      MLPoly.toMLPoly (monomial m₂ (5 : ℚ)) = 0 := by
  intro m₁ m₂
  have hm₁ : MLPoly.mlMonoOfFinsupp m₁ = some (MLMono.ofLit ((), true)) := by
    classical
    have hsupp : m₁.support = {((), true)} := Finsupp.support_single _ (by decide)
    unfold MLPoly.mlMonoOfFinsupp
    split_ifs with hcons
    · refine congrArg some ?_
      ext l
      simp [hsupp]
    · exfalso
      apply hcons
      intro _ ⟨_, hf⟩
      rw [hsupp] at hf
      simp at hf
  have hm₂ : MLPoly.mlMonoOfFinsupp m₂ = none := by
    classical
    have ht : ((), true) ∈ m₂.support := by
      rw [Finsupp.mem_support_iff]
      simp [m₂]
    have hf : ((), false) ∈ m₂.support := by
      rw [Finsupp.mem_support_iff]
      simp [m₂]
    unfold MLPoly.mlMonoOfFinsupp
    split_ifs with hcons
    · exact absurd ⟨ht, hf⟩ (hcons ())
    · rfl
  rw [MLPoly.toMLPoly_monomial, MLPoly.toMLPoly_monomial, hm₁, hm₂]
  exact ⟨rfl, rfl⟩

-- Exact literal multiplication (`coeff_lit_mul`) checks both branches on `x * (1 + x)`:
-- coefficient at `x` is `p.coeff x + p.coeff 1 = 1 + 1 = 2`, while coefficient at `1` is `0`.
example :
    let l : Literal (Fin 2) := (0, true)
    let p : MLPoly (Fin 2) ℚ := 1 + MLPoly.lit l
    (MLPoly.lit l * p).coeff (MLMono.ofLit l) = 2 ∧
      (MLPoly.lit l * p).coeff 1 = 0 := by
  intro l p
  have hne : MLMono.ofLit l ≠ (1 : MLMono (Fin 2)) := fun h => by
    have := congrArg (fun u => l ∈ u.lits) h
    simp at this
  have herase : (MLMono.ofLit l).erase l = 1 := by
    ext x
    simp [MLMono.erase]
  constructor
  · rw [MLPoly.coeff_lit_mul]
    simp [p, MLPoly.lit, herase, hne, hne.symm]
    norm_num
  · rw [MLPoly.coeff_lit_mul]
    simp

-- Boolean restriction `restrict` evaluates `x * y + x̄ * y` to `y` under both `x := true` and
-- `x := false`.
example :
    let x : MLPoly (Fin 2) ℚ := MLPoly.lit (0, true)
    let xBar : MLPoly (Fin 2) ℚ := MLPoly.lit (0, false)
    let y : MLPoly (Fin 2) ℚ := MLPoly.lit (1, true)
    MLPoly.restrict (0, true) true (x * y + xBar * y) = y ∧
      MLPoly.restrict (0, true) false (x * y + xBar * y) = y := by
  intro x xBar y
  have hne : ((1 : Fin 2), true).1 ≠ ((0 : Fin 2), true).1 := by decide
  have hneg : ((0 : Fin 2), false) = Std.Internal.Sat.Literal.negate ((0 : Fin 2), true) := rfl
  have hres (b : Bool) : MLPoly.restrict (0, true) b (x * y + xBar * y) = y := by
    dsimp only [x, xBar, y]
    rw [map_add, map_mul, map_mul, hneg, MLPoly.restrict_lit_self, MLPoly.restrict_lit_negate,
      MLPoly.restrict_lit_of_fst_ne _ _ hne]
    cases b <;> simp
  exact ⟨hres true, hres false⟩

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.MultilinearPCR
end

/-! ## Logics/Propositional/Algebraic/PolynomialCalculus/TseitinSeparations.lean -/

section
/-!
# Client tests for Tseitin polynomial calculus separations

Concrete non-vacuity and separation witnesses over `ZMod 2`, `ZMod 3`, and `ℚ`:

* Small odd-charged `K₂` Tseitin formula witnessing
  `CNF.pc_refutableInSize_tseitinFormula_of_charP_two` over `ZMod 2` (size at most `80`).
* Quantitative exponential `PC`, `PCR`, and `NS` characteristic separations instantiated at
  `n = 8784000` over `ZMod 2` vs. `ℚ` and `ZMod 3`.
* Concrete cubic-bound instantiations (`m ^ 3`) of the non-simulation theorems for `PC`, `PCR`, and
  `NS` between `ZMod 2` and `ℚ` / `ZMod 3`.
* Simultaneous `O(n²)` `PCR` size and `7 ≤ s` distinct-monomial space over `ZMod 2` (and `ℚ`) at
  `n = 4392000`.
-/

namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinSeparations

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-- Concrete odd-charged `K₂` multigraph (2 vertices, 1 edge) witnessing a small `PC` refutation
without Boolean axioms over `ZMod 2`. -/
example :
    PC.RefutableInSize
      ((CNF.tseitinFormula (fun _ : Fin 1 => s((0 : Fin 2), (1 : Fin 2)))
        (fun v : Fin 2 => decide (v = 0))).toBoolPolys (ZMod 2)) 80 := by
  have hdeg : ∀ v : Fin 2,
      (Multigraph.incidence (fun _ : Fin 1 => s((0 : Fin 2), (1 : Fin 2))) v).card ≤ 1 := by
    intro v
    fin_cases v <;> decide
  have hodd : parityOn Finset.univ (fun v : Fin 2 => decide (v = 0)) = true := by decide
  simpa using CNF.pc_refutableInSize_tseitinFormula_of_charP_two (R := ZMod 2) hdeg hodd

/-- Concrete quantitative `PC(ZMod 2)` vs. `PC(ℚ)` exponential separation at `n = 8784000`. -/
example : ∃ m ≤ 120 * 8784000, ∃ φ : CNF (Fin m), ¬ φ.Satisfiable ∧
    PC.RefutableInSize (φ.toBoolPolys (ZMod 2) ++ boolAxioms (Fin m) (ZMod 2))
      ((2 ^ 240 * 8784000) ^ 2 + 121 * (2 ^ 240 * 8784000)) ∧
    ∀ s, PC.RefutableInSize (φ.toBoolPolys ℚ ++ boolAxioms (Fin m) ℚ) s →
      Real.exp ((8784000 : ℝ) / (480 * 72000 ^ 2)) ≤ s := by
  obtain ⟨m, hm, φ, -, -, hunsat, h2, hne2⟩ :=
    CNF.exists_tseitin_pc_charTwo_vs_ne_two_exp_separation.{0, 0} 8784000 le_rfl
  exact ⟨m, hm, φ, hunsat, h2 (ZMod 2), hne2 ℚ two_ne_zero⟩

/-- Concrete quantitative `PCR(ZMod 2)` vs. `PCR(ZMod 3)` exponential separation at
`n = 8784000`. -/
example : ∃ m ≤ 120 * 8784000, ∃ φ : CNF (Fin m), ¬ φ.Satisfiable ∧
    PC.RefutableInSize (φ.toPCRPolys (ZMod 2))
      ((361 * 2 ^ 240 * 8784000) ^ 2 + 121 * (361 * 2 ^ 240 * 8784000)) ∧
    ∀ s, PC.RefutableInSize (φ.toPCRPolys (ZMod 3)) s →
      Real.exp ((8784000 : ℝ) / (960 * 72000 ^ 2)) ≤ s := by
  obtain ⟨m, hm, φ, -, -, hunsat, h2, hne2⟩ :=
    CNF.exists_tseitin_pcr_charTwo_vs_ne_two_exp_separation.{0, 0} 8784000 le_rfl
  exact ⟨m, hm, φ, hunsat, h2 (ZMod 2), hne2 (ZMod 3) (by decide)⟩

/-- Concrete quantitative `NS(ZMod 2)` vs. `NS(ℚ)` exponential separation at `n = 8784000`. -/
example : ∃ m ≤ 120 * 8784000, ∃ φ : CNF (Fin m), ¬ φ.Satisfiable ∧
    NS.RefutableInSize (φ.toBoolPolys (ZMod 2) ++ boolAxioms (Fin m) (ZMod 2))
      (2 ^ 240 * 8784000) ∧
    ∀ s, NS.RefutableInSize (φ.toBoolPolys ℚ ++ boolAxioms (Fin m) ℚ) s →
      Real.exp ((8784000 : ℝ) / (480 * 72000 ^ 2)) ≤ 121 * (s : ℝ) ^ 2 + s := by
  obtain ⟨m, hm, φ, -, -, hunsat, h2, hne2⟩ :=
    CNF.exists_tseitin_ns_charTwo_vs_ne_two_exp_separation.{0, 0} 8784000 le_rfl
  exact ⟨m, hm, φ, hunsat, h2 (ZMod 2), hne2 ℚ two_ne_zero⟩

/-- No cubic function simulates `PC(ZMod 2)` in `PC(ZMod 3)`. -/
example :
    ¬ ∀ (m s : ℕ) (φ : CNF (Fin m)), (∀ c ∈ φ, c.length ≤ 120) →
      PC.RefutableInSize (φ.toBoolPolys (ZMod 2) ++ boolAxioms (Fin m) (ZMod 2)) s →
        PC.RefutableInSize (φ.toBoolPolys (ZMod 3) ++ boolAxioms (Fin m) (ZMod 3)) (s ^ 3) :=
  fun h => CNF.not_exists_polynomiallyBounded_pc_ne_two_of_charTwo (ZMod 2) (ZMod 3) (by decide)
    ⟨fun s => s ^ 3, ⟨3, Filter.Eventually.of_forall fun _ => le_rfl⟩, h⟩

/-- No cubic function simulates `PCR(ZMod 2)` in `PCR(ℚ)`. -/
example :
    ¬ ∀ (m s : ℕ) (φ : CNF (Fin m)), (∀ c ∈ φ, c.width ≤ 120) →
      PC.RefutableInSize (φ.toPCRPolys (ZMod 2)) s →
        PC.RefutableInSize (φ.toPCRPolys ℚ) (s ^ 3) :=
  fun h => CNF.not_exists_polynomiallyBounded_pcr_ne_two_of_charTwo (ZMod 2) ℚ two_ne_zero
    ⟨fun s => s ^ 3, ⟨3, Filter.Eventually.of_forall fun _ => le_rfl⟩, h⟩

/-- No cubic function simulates `NS(ZMod 2)` in `NS(ZMod 3)`. -/
example :
    ¬ ∀ (m s : ℕ) (φ : CNF (Fin m)), (∀ c ∈ φ, c.length ≤ 120) →
      NS.RefutableInSize (φ.toBoolPolys (ZMod 2) ++ boolAxioms (Fin m) (ZMod 2)) s →
        NS.RefutableInSize (φ.toBoolPolys (ZMod 3) ++ boolAxioms (Fin m) (ZMod 3)) (s ^ 3) :=
  fun h => CNF.not_exists_polynomiallyBounded_ns_ne_two_of_charTwo (ZMod 2) (ZMod 3) (by decide)
    ⟨fun s => s ^ 3, ⟨3, Filter.Eventually.of_forall fun _ => le_rfl⟩, h⟩

/-- Simultaneous small `PCR(ZMod 2)` size and large (`≥ 7`) `PCR` monomial space over both `ZMod 2`
and `ℚ` at `n = 4392000`. -/
example : ∃ (m : ℕ) (φ : CNF (Fin m)), (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
    PC.RefutableInSize (φ.toPCRPolys (ZMod 2))
      ((361 * 2 ^ 240 * 4392000) ^ 2 + 121 * (361 * 2 ^ 240 * 4392000)) ∧
    (∀ s, PC.RefutableInSpace (φ.toPCRPolys (ZMod 2)) s → 7 ≤ s) ∧
    (∀ s, PC.RefutableInSpace (φ.toPCRPolys ℚ) s → 7 ≤ s) := by
  obtain ⟨m, -, φ, -, hcw, hunsat, hsz, hsp⟩ :=
    CNF.exists_tseitin_pcr_charTwo_small_size_large_space.{0, 0} 4392000 le_rfl
  refine ⟨m, φ, hcw, hunsat, hsz (ZMod 2), fun s hs => ?_, fun s hs => ?_⟩
  · have := hsp (ZMod 2) s hs
    nlinarith
  · have := hsp ℚ s hs
    nlinarith

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinSeparations
end
