/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.CDM.Multiplicative
import CslibFrontier.Crypto.Protocols.MPC.CDM.PolyTime
import CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloom
import CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichterConcrete
import CslibFrontier.Crypto.Protocols.SecretSharing.BlakleyConcrete
import CslibFrontier.Crypto.Protocols.SecretSharing.BlundoKPS
import CslibFrontier.Crypto.Protocols.SecretSharing.Compartment
import CslibFrontier.Init
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Concrete secret-sharing and multiplicative LSSS tests

Consolidated concrete `decide` checks, parameter witnesses, and negative boundaries for
Asmuth–Bloom / Mignotte, Benaloh–Leichter, Blakley, Blundo KPS, CDM, and compartment secret
sharing (including finite-resource Benaloh–Leichter and Blakley bounds and separations).
-/

set_option linter.privateModule false

/-! ## AsmuthBloom -/

section AsmuthBloomSection

namespace CslibFrontierTests.Crypto.AsmuthBloom

open Finset
open Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open scoped Cslib.Probability.PMF

/-! ### `(2, 3)` Mignotte (`m = [5, 7, 11]`) -/

/-- `(2, 3)` Mignotte parameters with moduli `5 < 7 < 11` (`topProd = 11 < 35 = botProd`). -/
def mignotte23 : MignotteParams 3 where
  threshold := 2
  one_le_threshold := by decide
  threshold_le := by decide
  modulus := ![5, 7, 11]
  modulus_pos := by decide
  modulus_strictMono := by decide
  modulus_coprime := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  mignotte_gap := by decide

theorem mignotte23_bounds : mignotte23.topProd = 11 ∧ mignotte23.botProd = 35 := by decide

/-! ### `(2, 3)` Asmuth–Bloom (`p = 3`, `m = [5, 7, 11]`) -/

/-- `(2, 3)` Asmuth–Bloom parameters with `p = 3` and moduli `5 < 7 < 11` (`A = 11`). -/
def ab23 : AsmuthBloomParams 3 where
  threshold := 2
  one_le_threshold := by decide
  threshold_le := by decide
  secretMod := 3
  secretMod_pos := by decide
  modulus := ![5, 7, 11]
  modulus_pos := by decide
  modulus_strictMono := by decide
  modulus_coprime := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  secretMod_coprime := by decide
  asmuth_bloom_cond := by decide

theorem ab23_params : ab23.topProd = 11 ∧ ab23.botProd = 35 ∧ ab23.liftBound = 11 := by
  decide

theorem ab23_additive_hom :
    let α₁ : Fin ab23.liftBound := ⟨3, by decide⟩
    let α₂ : Fin ab23.liftBound := ⟨4, by decide⟩
    asmuthBloomReconstruct ab23 {0, 1}
        (fun i => asmuthBloomShare ab23 1 α₁ i.val + asmuthBloomShare ab23 2 α₂ i.val) =
      (0 : ZMod ab23.secretMod) := by
  have hsum :
      asmuthBloomLift ab23 1 ⟨3, by decide⟩ + asmuthBloomLift ab23 2 ⟨4, by decide⟩ <
        ab23.botProd := by
    decide
  have h := asmuthBloomReconstruct_add ab23 {0, 1} (by decide) 1 2 ⟨3, by decide⟩ ⟨4, by decide⟩
    hsum
  exact h.trans (by decide)

theorem ab23_privacy_party2_exact (s₁ s₂ : ZMod ab23.secretMod) :
    asmuthBloomShareDist ab23 {2} s₁ = asmuthBloomShareDist ab23 {2} s₂ :=
  asmuthBloomShareDist_eq_of_dvd ab23 {2} (by decide) s₁ s₂

/-! ### `(3, 4)` Asmuth–Bloom (`p = 3`, `m = [11, 13, 17, 19]`) -/

/-- `(3, 4)` Asmuth–Bloom parameters with `p = 3` and moduli `11 < 13 < 17 < 19` (`A = 810`). -/
def ab34 : AsmuthBloomParams 4 where
  threshold := 3
  one_le_threshold := by decide
  threshold_le := by decide
  secretMod := 3
  secretMod_pos := by decide
  modulus := ![11, 13, 17, 19]
  modulus_pos := by decide
  modulus_strictMono := by decide
  modulus_coprime := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  secretMod_coprime := by decide
  asmuth_bloom_cond := by decide

theorem ab34_params : ab34.topProd = 323 ∧ ab34.botProd = 2431 ∧ ab34.liftBound = 810 := by
  decide

theorem ab34_privacy_pair23_le (s₁ s₂ : ZMod ab34.secretMod) :
    dist (asmuthBloomShareDist ab34 {2, 3} s₁) (asmuthBloomShareDist ab34 {2, 3} s₂) ≤
      159 / (810 : ℝ) ∧
      dist (asmuthBloomShareDist ab34 {2, 3} s₁) (asmuthBloomShareDist ab34 {2, 3} s₂) ≤
        161 / (810 : ℝ) := by
  have h1 := asmuthBloom_dist_le_min ab34 {2, 3} s₁ s₂
  dsimp only at h1
  have hmin :
      min (ab34.liftBound % ∏ i ∈ ({2, 3} : Finset (Fin 4)), ab34.modulus i)
        ((∏ i ∈ ({2, 3} : Finset (Fin 4)), ab34.modulus i) -
          ab34.liftBound % ∏ i ∈ ({2, 3} : Finset (Fin 4)), ab34.modulus i) = 159 := by
    decide
  have hA : ab34.liftBound = 810 := by decide
  rw [hmin, hA] at h1
  have h2 := asmuthBloom_dist_le_topProd_div_two_of_lt ab34 {2, 3} (by decide) s₁ s₂
  have htop : ab34.topProd / 2 = 161 := by decide
  rw [htop, hA] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-! ### Negative witnesses -/

/-- Mignotte sharing deterministically leaks `s % m_0` from party `0`'s single share
(`12 % 5 ≠ 13 % 5`). -/
theorem mignotte23_single_share_leaks :
    mignotteShare mignotte23 12 0 ≠ mignotteShare mignotte23 13 0 := by
  decide

/-- Under-threshold `t - 1 = 1` shares in `mignotte23` cannot distinguish valid secrets `12` and
`17`. -/
theorem mignotte23_under_threshold_ambiguous :
    (11 < 12 ∧ 12 < mignotte23.botProd) ∧
      (11 < 17 ∧ 17 < mignotte23.botProd) ∧
      (fun i : ({0} : Finset (Fin 3)) => mignotteShare mignotte23 12 i.val) =
        fun i : ({0} : Finset (Fin 3)) => mignotteShare mignotte23 17 i.val := by
  refine ⟨by decide, by decide, ?_⟩
  ext ⟨i, hi⟩
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  change mignotteShare mignotte23 12 0 = mignotteShare mignotte23 17 0
  decide

/-- Under-threshold `t - 1 = 1` shares in `ab23` cannot distinguish `s = 0` (`α = 0`) from `s = 2`
(`α = 1`). -/
theorem ab23_under_threshold_ambiguous :
    (fun i : ({0} : Finset (Fin 3)) =>
        asmuthBloomShare ab23 0 ⟨0, by decide⟩ i.val) =
      fun i : ({0} : Finset (Fin 3)) =>
        asmuthBloomShare ab23 2 ⟨1, by decide⟩ i.val := by
  ext ⟨i, hi⟩
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  change asmuthBloomShare ab23 0 ⟨0, by decide⟩ 0 = asmuthBloomShare ab23 2 ⟨1, by decide⟩ 0
  decide

end CslibFrontierTests.Crypto.AsmuthBloom

end AsmuthBloomSection

/-! ## BenalohLeichter -/

section BenalohLeichterSection

namespace CslibFrontierTests.BenalohLeichter

open Cslib.Circuits.Boolean Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter
open Cslib.Probability.PMF

/-- 2-of-3 threshold monotone formula `(P0 ∧ P1) ∨ (P0 ∧ P2) ∨ (P1 ∧ P2)`. -/
def maj3Formula : PosFormula 3 :=
  ((PosFormula.var 0).and (.var 1)).or
    (((PosFormula.var 0).and (.var 2)).or ((PosFormula.var 1).and (.var 2)))

/-- Size, non-read-once, randomness, and access-structure threshold checks for `maj3Formula` over
`ZMod 7`. -/
theorem maj3_sizes_and_threshold :
    ¬ maj3Formula.IsReadOnce ∧
    maj3Formula.leafSize = 6 ∧
    maj3Formula.numAnd = 3 ∧
    (∀ p : Fin 3, maj3Formula.partyLeafCount p = 2) ∧
    Fintype.card (Randomness (ZMod 7) maj3Formula) = 7 ^ 3 ∧
    (∀ p : Fin 3, Fintype.card (Share (ZMod 7) p maj3Formula) = 7 ^ 2) ∧
    Fintype.card ((p : Fin 3) → Share (ZMod 7) p maj3Formula) = 7 ^ 6 ∧
    maj3Formula.accessStructure = AccessStructure.threshold (Fin 3) 2 := by
  refine ⟨?_, rfl, rfl, fun p => by fin_cases p <;> rfl, ?_, fun p => ?_, ?_, ?_⟩
  · simp only [maj3Formula, PosFormula.isReadOnce_or, PosFormula.isReadOnce_and,
      PosFormula.isReadOnce_var, PosFormula.leafSupport_and, PosFormula.leafSupport_or,
      PosFormula.leafSupport_var]
    decide
  · rw [card_randomness]
    rfl
  · rw [card_share]
    fin_cases p <;> rfl
  · rw [card_pi_share]
    rfl
  · ext S
    rw [PosFormula.authorized_accessStructure_iff, AccessStructure.threshold_authorized_iff]
    decide +revert

/-- Concrete sharing/reconstruction on `{0, 2}`, `{0, 1}`, and `{1, 2}`, unauthorized `{1}`
default-`0` rejection, and `PMF.pure 0` privacy failure for `maj3Formula` over `ZMod 7`. -/
theorem maj3_zmod7_witness :
    let rConcrete : Randomness (ZMod 7) maj3Formula :=
      ((2, PUnit.unit, PUnit.unit), ((3, PUnit.unit, PUnit.unit), (4, PUnit.unit, PUnit.unit)))
    reconstruct? maj3Formula {0, 2} (fun p => share rConcrete 5 p.val) = some 5 ∧
    reconstruct? maj3Formula {0, 1} (fun p => share rConcrete 5 p.val) = some 5 ∧
    reconstruct? maj3Formula {1, 2} (fun p => share rConcrete 5 p.val) = some 5 ∧
    (uniformScheme maj3Formula (ZMod 7)).reconstruct {0, 2}
        (fun p => (uniformScheme maj3Formula (ZMod 7)).share rConcrete 5 p.val) = 5 ∧
    reconstruct? maj3Formula {1} (fun p => share rConcrete 5 p.val) = none ∧
    reconstruct maj3Formula {1} (fun p => share rConcrete 5 p.val) = 0 ∧
    AccessStructure.viewDistOf (PMF.pure (0 : Randomness (ZMod 7) maj3Formula))
        (share (F := maj3Formula)) {1} 2 ≠
      AccessStructure.viewDistOf (PMF.pure (0 : Randomness (ZMod 7) maj3Formula))
        (share (F := maj3Formula)) {1} 5 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro h
  have hv :
      (fun p : ({1} : Finset (Fin 3)) =>
          share (0 : Randomness (ZMod 7) maj3Formula) 2 p.val) ≠
        fun p : ({1} : Finset (Fin 3)) =>
          share (0 : Randomness (ZMod 7) maj3Formula) 5 p.val := by
    intro heq
    have hc := congrArg (fun f => (f ⟨1, by decide⟩).fst.snd ⟨rfl⟩) heq
    exact absurd hc (by decide)
  have h1 := congrArg
    (fun d : PMF ((p : ({1} : Finset (Fin 3))) → Share (ZMod 7) p.val maj3Formula) =>
      d (fun p => share (0 : Randomness (ZMod 7) maj3Formula) 2 p.val)) h
  simp only [AccessStructure.viewDistOf, PMF.pure_map, PMF.pure_apply_self,
    PMF.pure_apply_of_ne _ _ hv] at h1
  exact one_ne_zero h1

/-- Read-once monotone formula `(P0 ∧ (P1 ∨ P2)) ∨ (P3 ∧ P4)`. -/
def tree5Formula : PosFormula 5 :=
  ((PosFormula.var 0).and ((PosFormula.var 1).or (.var 2))).or
    ((PosFormula.var 3).and (.var 4))

/-- Read-once property, leaf counts (`5`), `and`-gate count (`2`), and finite share-space sizes
for `tree5Formula` over `ZMod 2`. -/
theorem tree5_readOnce_sizes :
    tree5Formula.IsReadOnce ∧
    tree5Formula.leafSize = 5 ∧
    tree5Formula.numAnd = 2 ∧
    (∀ p : Fin 5, tree5Formula.partyLeafCount p = 1) ∧
    Fintype.card (Randomness (ZMod 2) tree5Formula) = 2 ^ 2 ∧
    (∀ p : Fin 5, Fintype.card (Share (ZMod 2) p tree5Formula) = 2) ∧
    Fintype.card ((p : Fin 5) → Share (ZMod 2) p tree5Formula) = 2 ^ 5 := by
  have hro : tree5Formula.IsReadOnce := by
    simp only [tree5Formula, PosFormula.isReadOnce_or, PosFormula.isReadOnce_and,
      PosFormula.isReadOnce_var, PosFormula.leafSupport_and, PosFormula.leafSupport_or,
      PosFormula.leafSupport_var]
    decide
  refine ⟨hro, rfl, rfl, fun p => by fin_cases p <;> rfl, ?_, fun p => ?_, ?_⟩
  · rw [card_randomness]
    rfl
  · rw [card_share]
    have heq : tree5Formula.partyLeafCount p = 1 := by fin_cases p <;> rfl
    rw [heq, ZMod.card, pow_one]
  · rw [card_pi_share]
    rfl

/-- Concrete reconstruction (`{0, 2}` and `{3, 4}`), additive share reconstruction (`{0, 1}`),
empty-coalition rejection, cross-branch unauthorized `{0, 3}` default-`0` rejection, and
`PMF.pure 0` privacy failure on `{1, 4}` for `tree5Formula` over `ZMod 2`. -/
theorem tree5_zmod2_witness :
    let r₁ : Randomness (ZMod 2) tree5Formula :=
      ((1, PUnit.unit, (PUnit.unit, PUnit.unit)), (1, PUnit.unit, PUnit.unit))
    let r₂ : Randomness (ZMod 2) tree5Formula :=
      ((0, PUnit.unit, (PUnit.unit, PUnit.unit)), (1, PUnit.unit, PUnit.unit))
    ¬ tree5Formula.accessStructure.authorized ∅ ∧
    reconstruct? tree5Formula {0, 2} (fun p => share r₁ 1 p.val) = some 1 ∧
    reconstruct? tree5Formula {3, 4} (fun p => share r₁ 1 p.val) = some 1 ∧
    reconstruct tree5Formula {0, 1} (fun p => share r₁ 1 p.val + share r₂ 0 p.val) = 1 + 0 ∧
    reconstruct? tree5Formula {0, 3} (fun p => share r₁ 1 p.val) = none ∧
    reconstruct tree5Formula {0, 3} (fun p => share r₁ 1 p.val) = 0 ∧
    ¬ tree5Formula.accessStructure.authorized {1, 4} ∧
    AccessStructure.viewDistOf (PMF.pure (0 : Randomness (ZMod 2) tree5Formula))
        (share (F := tree5Formula)) {1, 4} 0 ≠
      AccessStructure.viewDistOf (PMF.pure (0 : Randomness (ZMod 2) tree5Formula))
        (share (F := tree5Formula)) {1, 4} 1 := by
  dsimp only
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [PosFormula.authorized_accessStructure_iff]
    decide
  · rw [PosFormula.authorized_accessStructure_iff]
    decide
  intro h
  have hv :
      (fun p : ({1, 4} : Finset (Fin 5)) =>
          share (0 : Randomness (ZMod 2) tree5Formula) 0 p.val) ≠
        fun p : ({1, 4} : Finset (Fin 5)) =>
          share (0 : Randomness (ZMod 2) tree5Formula) 1 p.val := by
    intro heq
    have hc := congrArg (fun f => (f ⟨1, by decide⟩).fst.snd.fst ⟨rfl⟩) heq
    exact absurd hc (by decide)
  have h1 := congrArg
    (fun d : PMF ((p : ({1, 4} : Finset (Fin 5))) → Share (ZMod 2) p.val tree5Formula) =>
      d (fun p => share (0 : Randomness (ZMod 2) tree5Formula) 0 p.val)) h
  simp only [AccessStructure.viewDistOf, PMF.pure_map, PMF.pure_apply_self,
    PMF.pure_apply_of_ne _ _ hv] at h1
  exact one_ne_zero h1

section ConcreteBenalohLeichter

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def treeReadOnce5 : PosFormula 5 :=
  ((PosFormula.var 0).and (.var 1)).or ((PosFormula.var 2).and ((PosFormula.var 3).or (.var 4)))

private theorem treeReadOnce5_isReadOnce : treeReadOnce5.IsReadOnce := by
  simp only [treeReadOnce5, PosFormula.isReadOnce_or, PosFormula.isReadOnce_and,
    PosFormula.isReadOnce_var, PosFormula.leafSupport_or, PosFormula.leafSupport_and,
    PosFormula.leafSupport_var]
  decide

/-! ### Share-view cardinalities and exact sampling budgets (`ZMod 5`) -/

example :
    Fintype.card ((p : ({0, 1} : Finset (Fin 5))) → Share (ZMod 5) p.val treeReadOnce5) = 25 ∧
    Fintype.card ((p : ({0, 3} : Finset (Fin 5))) → Share (ZMod 5) p.val treeReadOnce5) ≤
      5 ^ 5 ∧
    Fintype.card ((p : ({0, 3} : Finset (Fin 5))) → Share (ZMod 5) p.val treeReadOnce5) ≤
      5 ^ 2 ∧
    (OracleComp.queriesWith (fun _ => 0) (sampleRandomness (ZMod 5) treeReadOnce5)).length =
      2 ∧
    (sampleShares (ZMod 5) treeReadOnce5 (3 : ZMod 5)).IsQueryBounded 2 ∧
    ProbComp.eval (sampleRandomness (ZMod 5) treeReadOnce5) 0 = (25 : ℝ≥0∞)⁻¹ ∧
    ProbComp.eval (sampleShares (ZMod 5) treeReadOnce5 (3 : ZMod 5)) =
      (uniformScheme treeReadOnce5 (ZMod 5)).shareDist
        (PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5)) 3 ∧
    ProbComp.eval (({0, 1} : Finset (Fin 5)).restrict <$>
        sampleShares (ZMod 5) treeReadOnce5 (3 : ZMod 5)) =
      (uniformScheme treeReadOnce5 (ZMod 5)).viewDist
        (PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5)) {0, 1} 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, eval_sampleShares _ _ _,
    eval_map_restrict_sampleShares _ _ _ _⟩
  · rw [card_coalitionView]; decide
  · simpa only [ZMod.card, show treeReadOnce5.leafSize = 5 from rfl] using
      card_coalitionView_le (ZMod 5) treeReadOnce5 {0, 3}
  · simpa only [ZMod.card, show ({0, 3} : Finset (Fin 5)).card = 2 from rfl] using
      card_coalitionView_le_of_isReadOnce (ZMod 5) treeReadOnce5_isReadOnce {0, 3}
  · simpa only [show treeReadOnce5.numAnd = 2 from rfl] using
      length_queriesWith_sampleRandomness (ZMod 5) (fun _ => 0) treeReadOnce5
  · simpa only [show treeReadOnce5.numAnd = 2 from rfl] using
      isQueryBounded_sampleShares (ZMod 5) treeReadOnce5 3
  · rw [eval_sampleRandomness, PMF.uniformOfFintype_apply, card_randomness, ZMod.card,
      show treeReadOnce5.numAnd = 2 from rfl]
    norm_num

/-! ### Computable distinguisher/guesser evaluation on concrete shares -/

example :
    let r : Randomness (ZMod 5) treeReadOnce5 := ((2, PUnit.unit, PUnit.unit), (4, PUnit.unit,
      (PUnit.unit, PUnit.unit)))
    let v : (p : ({2, 4} : Finset (Fin 5))) → Share (ZMod 5) p.val treeReadOnce5 :=
      fun p => share r (3 : ZMod 5) p.val
    Id.run (OracleComp.interpret (m := Id) (fun _ => 0)
        (reconstructGuesser (fun _ => treeReadOnce5) (G := fun _ => ZMod 5) (fun _ => {2, 4})
          0 v)) = (3 : ZMod 5) ∧
      Id.run (OracleComp.interpret (m := Id) (fun _ => 0)
        (reconstructTest (fun _ => treeReadOnce5) (fun _ => {2, 4})
          (fun _ => (3 : ZMod 5)) 0 v)) = true ∧
      Id.run (OracleComp.interpret (m := Id) (fun _ => 0)
        (reconstructTest (fun _ => treeReadOnce5) (fun _ => {2, 4})
          (fun _ => (1 : ZMod 5)) 0 v)) = false ∧
      Id.run (OracleComp.interpret (m := Id) (fun _ => 0)
        (reconstructPairTest (fun _ => treeReadOnce5) (G := fun _ => ZMod 5) (fun _ => {2, 4})
          0 ((3 : ZMod 5), v))) = true ∧
      Id.run (OracleComp.interpret (m := Id) (fun _ => 0)
        (reconstructPairTest (fun _ => treeReadOnce5) (G := fun _ => ZMod 5) (fun _ => {2, 4})
          0 ((1 : ZMod 5), v))) = false := by
  simp only [reconstructGuesser, reconstructTest, reconstructPairTest, OracleComp.interpret_pure,
    Id.run_pure]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ### Bounded-query `Game.SuccWithin`, privacy, and refutations (`ZMod 5` & `ZMod 1`) -/

example :
    let P := fun _ : ℕ => PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5)
    let auth := fun _ : ℕ => ({2, 4} : Finset (Fin 5))
    let unauth := fun _ : ℕ => ({0, 3} : Finset (Fin 5))
    let withinProg : ℕ → ℕ →
        (∀ _κ, ProbComp (Randomness (ZMod 5) treeReadOnce5 × ZMod 5)) → Prop :=
      fun κ q A => (A κ).IsQueryBounded q
    let withinViewProg : ℕ → ℕ →
        (∀ _κ, ProbComp ((p : ({0, 3} : Finset (Fin 5))) →
          Share (ZMod 5) p.val treeReadOnce5)) → Prop :=
      fun κ q A => (A κ).IsQueryBounded q
    let withinPred : ∀ (S : Finset (Fin 5)), ℕ → ℕ →
        (∀ _κ, ((p : S) → Share (ZMod 5) p.val treeReadOnce5) → ProbComp (ZMod 5)) → Prop :=
      fun _ κ q A => ∀ v, (A κ v).IsQueryBounded q
    Game.SuccWithin (reconstructErrorGame (fun _ => treeReadOnce5) (fun _ => ZMod 5) auth)
        withinProg (fun _ _ => 0) ∧
      ¬ Game.SuccWithin (reconstructErrorGame (fun _ => treeReadOnce5) (fun _ => ZMod 5) unauth)
        withinProg (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      Game.SuccWithin (reconstructSomeGame (fun _ => treeReadOnce5) (fun _ => ZMod 5) unauth)
        withinViewProg (fun _ _ => 0) ∧
      Game.SuccWithin (predictGame (fun _ => treeReadOnce5) P unauth)
        (withinPred {0, 3}) (fun _ _ => (1 / 5 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (predictGame (fun _ => treeReadOnce5) P auth)
        (withinPred {2, 4}) (fun _ _ => (4 / 5 : ℝ≥0)) := by
  have h24 : treeReadOnce5.eval (fun i => decide (i ∈ ({2, 4} : Finset (Fin 5)))) = true := by
    decide
  have h03 : treeReadOnce5.eval (fun i => decide (i ∈ ({0, 3} : Finset (Fin 5)))) = false := by
    decide
  let errAdv : ∀ _κ : ℕ, ProbComp (Randomness (ZMod 5) treeReadOnce5 × ZMod 5) :=
    fun _ => return (← sampleRandomness (ZMod 5) treeReadOnce5, 0)
  have herrQb : (errAdv 0).IsQueryBounded 2 := by
    have hrand : (sampleRandomness (ZMod 5) treeReadOnce5).IsQueryBounded 2 := by
      simpa [show treeReadOnce5.numAnd = 2 from rfl] using
        isQueryBounded_sampleRandomness (ZMod 5) treeReadOnce5
    exact (OracleComp.IsCostBounded.bind hrand fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  refine ⟨reconstructError_succWithin _ _ _ (fun _ => h24) _,
    Game.SuccWithin.not_of_lt 0 2 errAdv herrQb
      (by rw [succProbability_reconstructErrorGame_of_eval_false _ _ _ 0 h03]; norm_num),
    reconstructSome_succWithin _ _ _ (fun _ => h03) _,
    ?_,
    Game.SuccWithin.not_of_lt 0 0 (reconstructGuesser _ _)
      (fun _ => OracleComp.IsCostBounded.pure _ 0)
      (by rw [succProbability_predictGame_reconstructGuesser _ _ _ 0 h24]; norm_num)⟩
  refine (predict_succWithin _ _
    (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _)
    _ (fun _ => h03) _).mono fun _ _ => ?_
  rw [ZMod.card]
  norm_num

example :
    let P5 := fun _ : ℕ => PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5)
    let auth := fun _ : ℕ => ({2, 4} : Finset (Fin 5))
    let unauth := fun _ : ℕ => ({0, 3} : Finset (Fin 5))
    let withinDist : ∀ (S : Finset (Fin 5)), ℕ → ℕ →
        (∀ _κ, ((p : S) → Share (ZMod 5) p.val treeReadOnce5) → ProbComp Bool) → Prop :=
      fun _ κ q D => ∀ v, (D κ v).IsQueryBounded q
    Game.IndistinguishableWithin
        (viewGame (fun _ => treeReadOnce5) P5 unauth (fun _ => (1 : ZMod 5)))
        (viewGame (fun _ => treeReadOnce5) P5 unauth (fun _ => (4 : ZMod 5)))
        (withinDist {0, 3}) (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (viewGame (fun _ => treeReadOnce5) P5 auth (fun _ => (1 : ZMod 5)))
        (viewGame (fun _ => treeReadOnce5) P5 auth (fun _ => (4 : ZMod 5)))
        (withinDist {2, 4}) (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have h24 : treeReadOnce5.eval (fun i => decide (i ∈ ({2, 4} : Finset (Fin 5)))) = true := by
    decide
  have h03 : treeReadOnce5.eval (fun i => decide (i ∈ ({0, 3} : Finset (Fin 5)))) = false := by
    decide
  exact ⟨view_indistinguishableWithin _ _
      (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _) _ (fun _ => h03) _ _ _,
    Game.IndistinguishableWithin.not_of_lt 0 0 (reconstructTest _ _ _)
      (fun _ => OracleComp.IsCostBounded.pure _ 0)
      (by rw [advantage_viewGame_reconstructTest _ _ _ _ _ 0 h24 (by decide)]; norm_num)⟩

example :
    let P5 := fun _ : ℕ => PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5)
    let auth := fun _ : ℕ => ({2, 4} : Finset (Fin 5))
    let unauth := fun _ : ℕ => ({0, 3} : Finset (Fin 5))
    let withinPairDist : ∀ (S : Finset (Fin 5)), ℕ → ℕ →
        (∀ _κ, ZMod 5 × ((p : S) → Share (ZMod 5) p.val treeReadOnce5) → ProbComp Bool) → Prop :=
      fun _ κ q D => ∀ sv, (D κ sv).IsQueryBounded q
    Game.IndistinguishableWithin
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 unauth true)
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 unauth false)
        (withinPairDist {0, 3}) (fun _ _ => 0) ∧
      Game.advantage
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 auth true
          (reconstructPairTest (fun _ => treeReadOnce5) auth) 0)
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 auth false
          (reconstructPairTest (fun _ => treeReadOnce5) auth) 0) = (4 / 5 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 auth true)
        (jointSecretViewGame (fun _ => treeReadOnce5) P5 auth false)
        (withinPairDist {2, 4}) (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      Game.advantage
        (jointSecretViewGame (fun _ => treeReadOnce5)
          (fun _ => PMF.uniformOfFintype (Randomness (ZMod 1) treeReadOnce5)) auth true
          (reconstructPairTest (fun _ => treeReadOnce5) auth) 0)
        (jointSecretViewGame (fun _ => treeReadOnce5)
          (fun _ => PMF.uniformOfFintype (Randomness (ZMod 1) treeReadOnce5)) auth false
          (reconstructPairTest (fun _ => treeReadOnce5) auth) 0) = 0 := by
  have h24 : treeReadOnce5.eval (fun i => decide (i ∈ ({2, 4} : Finset (Fin 5)))) = true := by
    decide
  have h03 : treeReadOnce5.eval (fun i => decide (i ∈ ({0, 3} : Finset (Fin 5)))) = false := by
    decide
  have hadv5 :
      Game.advantage
        (jointSecretViewGame (fun _ => treeReadOnce5)
          (fun _ => PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5))
          (fun _ => {2, 4}) true (reconstructPairTest _ _) 0)
        (jointSecretViewGame (fun _ => treeReadOnce5)
          (fun _ => PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5))
          (fun _ => {2, 4}) false (reconstructPairTest _ _) 0) = (4 / 5 : ℝ≥0) := by
    have h := advantage_jointSecretViewGame_reconstructPairTest (fun _ => treeReadOnce5)
      (fun _ => PMF.uniformOfFintype (Randomness (ZMod 5) treeReadOnce5))
      (fun _ => {2, 4}) 0 h24
    rw [ZMod.card] at h
    refine h.trans (NNReal.eq ?_)
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by exact_mod_cast (by decide : 1 ≤ 5)))]
    norm_num
  refine ⟨jointSecretView_indistinguishableWithin _ _
      (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _) _ (fun _ => h03) _,
    hadv5,
    Game.IndistinguishableWithin.not_of_lt 0 0 (reconstructPairTest _ _)
      (fun _ => OracleComp.IsCostBounded.pure _ 0)
      (by rw [hadv5]; norm_num),
    ?_⟩
  have h1 := advantage_jointSecretViewGame_reconstructPairTest (fun _ => treeReadOnce5)
    (fun _ => PMF.uniformOfFintype (Randomness (ZMod 1) treeReadOnce5))
    (fun _ => {2, 4}) 0 h24
  simpa [ZMod.card] using h1

end ConcreteBenalohLeichter

end CslibFrontierTests.BenalohLeichter

end BenalohLeichterSection

/-! ## Blakley -/

section BlakleySection

namespace CslibFrontierTests.Crypto.Blakley

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### `(2, 3)` and `(3, 4)` concrete `BlakleyParams` witnesses -/

/-- Normal vectors for a `(2, 3)` Blakley scheme over `ZMod 7`: `(1, 1), (1, 2), (1, 3)`. -/
def normal23 : Fin 3 → Fin 2 → ZMod 7
  | 0 => ![1, 1]
  | 1 => ![1, 2]
  | 2 => ![1, 3]

/-- Bundled `(2, 3)` Blakley parameters over `ZMod 7`. -/
noncomputable def params23 : BlakleyParams (ZMod 7) 1 3 where
  normal := normal23
  det_isUnit S hS := by
    refine IsUnit.mk0 _ ?_
    have hpair : ∀ a b : Fin 3, a < b → (Matrix.of ![normal23 a, normal23 b]).det ≠ 0 := by
      decide
    have hmat :
        blakleySubmatrix normal23 S hS =
          Matrix.of ![normal23 (S.orderIsoOfFin hS 0).val,
            normal23 (S.orderIsoOfFin hS 1).val] := by
      ext i j
      fin_cases i <;> rfl
    rw [hmat]
    exact hpair _ _ ((S.orderIsoOfFin hS).strictMono (by decide))
  tail_linearIndependent :=
    blakleyTailLinearIndependent_of_card_eq (by omega) fun T hT => by
      refine IsUnit.mk0 _ ?_
      have hsingle : ∀ a : Fin 3, (Matrix.of ![Fin.tail (normal23 a)]).det ≠ 0 := by decide
      have hmat :
          blakleyTailSubmatrix normal23 T hT =
            Matrix.of ![Fin.tail (normal23 (T.orderIsoOfFin hT 0).val)] := by
        ext i j
        fin_cases i
        rfl
      rw [hmat]
      exact hsingle _

/-- Vandermonde normal vectors for a `(3, 4)` Blakley scheme over `ZMod 11`: `(1, x, x^2)` for
`x ∈ {1, 2, 3, 4}`. -/
def normal34 : Fin 4 → Fin 3 → ZMod 11
  | 0 => ![1, 1, 1]
  | 1 => ![1, 2, 4]
  | 2 => ![1, 3, 9]
  | 3 => ![1, 4, 5]

/-- Bundled `(3, 4)` Blakley parameters over `ZMod 11`. -/
noncomputable def params34 : BlakleyParams (ZMod 11) 2 4 where
  normal := normal34
  det_isUnit S hS := by
    refine IsUnit.mk0 _ ?_
    have htriple :
        ∀ a b c : Fin 4, a < b → b < c →
          (Matrix.of ![normal34 a, normal34 b, normal34 c]).det ≠ 0 := by
      decide
    have hmat :
        blakleySubmatrix normal34 S hS =
          Matrix.of ![normal34 (S.orderIsoOfFin hS 0).val,
            normal34 (S.orderIsoOfFin hS 1).val,
            normal34 (S.orderIsoOfFin hS 2).val] := by
      ext i j
      fin_cases i <;> rfl
    rw [hmat]
    exact htriple _ _ _ ((S.orderIsoOfFin hS).strictMono (by decide))
      ((S.orderIsoOfFin hS).strictMono (by decide))
  tail_linearIndependent :=
    blakleyTailLinearIndependent_of_card_eq (by omega) fun T hT => by
      refine IsUnit.mk0 _ ?_
      have hpair :
          ∀ a b : Fin 4, a < b →
            (Matrix.of ![Fin.tail (normal34 a), Fin.tail (normal34 b)]).det ≠ 0 := by
        decide
      have hmat :
          blakleyTailSubmatrix normal34 T hT =
            Matrix.of ![Fin.tail (normal34 (T.orderIsoOfFin hT 0).val),
              Fin.tail (normal34 (T.orderIsoOfFin hT 1).val)] := by
        ext i j
        fin_cases i <;> rfl
      rw [hmat]
      exact hpair _ _ ((T.orderIsoOfFin hT).strictMono (by decide))

/-! ### Negative witnesses -/

/-- Negative witness 1: linearly dependent normals `![1, 1]` and `![2, 2]` over `ZMod 7` allow two
points with distinct secrets (`1 ≠ 0`) to have identical hyperplane inner products. -/
theorem dependent_normals_ambiguous_secret :
    let depNormal : Fin 2 → Fin 2 → ZMod 7 := fun
      | 0 => ![1, 1]
      | 1 => ![2, 2]
    let p₀ := Fin.cons (1 : ZMod 7) (fun _ : Fin 1 => 0)
    let p₁ := Fin.cons (0 : ZMod 7) (fun _ : Fin 1 => 1)
    p₀ 0 ≠ p₁ 0 ∧ ∀ i : Fin 2, dotProduct (depNormal i) p₀ = dotProduct (depNormal i) p₁ := by
  decide

/-- Negative witness 2: when a party's normal vector equals `e₀ = ![1, 0]` (violating
`tail_linearIndependent`), that single party's share leaks the secret deterministically under
uniform randomness. -/
theorem e0_normal_leaks_secret :
    let badShare : (Fin 1 → ZMod 7) → ZMod 7 → Fin 1 → ZMod 7 :=
      fun r s _ => dotProduct ![1, 0] (Fin.cons s r)
    AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 1 → ZMod 7)) badShare {0} 0 ≠
      AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 1 → ZMod 7)) badShare {0} 1 := by
  intro badShare h
  have hval := congrArg (fun d => d (fun _ => (0 : ZMod 7))) h
  have h0 :
      (AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 1 → ZMod 7)) badShare {0} 0)
          (fun _ => 0) = 1 := by
    have hconst : (fun r : Fin 1 → ZMod 7 => fun i : ↥({0} : Finset (Fin 1)) =>
        badShare r 0 i.val) =
        Function.const (Fin 1 → ZMod 7) (fun _ : ↥({0} : Finset (Fin 1)) => (0 : ZMod 7)) := by
      ext r i
      simp [badShare, dotProduct, Fin.sum_univ_two]
    change ((PMF.uniformOfFintype (Fin 1 → ZMod 7)).map
        (fun r : Fin 1 → ZMod 7 => fun i : ↥({0} : Finset (Fin 1)) => badShare r 0 i.val))
        (fun _ => 0) = 1
    rw [hconst, PMF.map_const, PMF.pure_apply]
    split_ifs with heq
    · rfl
    · exact absurd rfl heq
  have h1 :
      (AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 1 → ZMod 7)) badShare {0} 1)
          (fun _ => 0) = 0 := by
    have hconst : (fun r : Fin 1 → ZMod 7 => fun i : ↥({0} : Finset (Fin 1)) =>
        badShare r 1 i.val) =
        Function.const (Fin 1 → ZMod 7) (fun _ : ↥({0} : Finset (Fin 1)) => (1 : ZMod 7)) := by
      ext r i
      simp [badShare, dotProduct, Fin.sum_univ_two]
    change ((PMF.uniformOfFintype (Fin 1 → ZMod 7)).map
        (fun r : Fin 1 → ZMod 7 => fun i : ↥({0} : Finset (Fin 1)) => badShare r 1 i.val))
        (fun _ => 0) = 0
    rw [hconst, PMF.map_const, PMF.pure_apply]
    have hne : (fun _ : ↥({0} : Finset (Fin 1)) => (0 : ZMod 7)) ≠ fun _ => 1 := by
      intro heq
      have hc := congrFun heq ⟨0, by decide⟩
      revert hc; decide
    split_ifs with heq
    · exact absurd heq hne
    · rfl
  rw [h0, h1] at hval
  exact one_ne_zero hval

section ConcreteBounds

open Cslib Cslib.Crypto
open scoped Matrix ENNReal NNReal

private def WithinGameQueries {α : Type} (_ q : ℕ) (D : ∀ _ : ℕ, α → Game) : Prop :=
  ∃ P : α → ProbComp Bool, (∀ κ v, D κ v = ProbComp.eval (P v)) ∧ ∀ v, (P v).IsQueryBounded q

private def normal02 : Fin 2 → Fin 1 → ZMod 7 :=
  ![![2], ![3]]

private def params02 : BlakleyParams (ZMod 7) 0 2 where
  normal := normal02
  det_isUnit S hS := by
    change IsUnit (blakleySubmatrix normal02 S hS).det
    rw [Matrix.det_fin_one]
    have hi : ∀ j : Fin 2, IsUnit (normal02 j 0) := by decide
    exact hi _
  tail_linearIndependent T hT := by
    have hempty : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    let _ : IsEmpty ↥T := ⟨fun x => by simpa [hempty] using x.property⟩
    exact linearIndependent_empty_type

private def singularNormal : Fin 2 → Fin 2 → ZMod 7 :=
  ![![1, 1], ![2, 2]]

private def degTailNormal : Fin 2 → Fin 2 → ZMod 7 :=
  ![![2, 0], ![1, 1]]

private def degTailI0 : ↥({0} : Finset (Fin 2)) := ⟨0, by decide⟩

private def degTailW : ↥({0} : Finset (Fin 2)) → ZMod 7 :=
  Pi.single degTailI0 (degTailNormal 0 0)⁻¹

private theorem degTailNormal_span_e0 :
    ∑ i : ↥({0} : Finset (Fin 2)), degTailW i • degTailNormal i.val =
      Pi.single (0 : Fin 2) (1 : ZMod 7) := by
  rw [Finset.sum_eq_single degTailI0]
  · ext k
    induction k using Fin.cases with
    | zero =>
      simp only [degTailW, degTailI0, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, degTailNormal,
        Matrix.cons_val_zero]
      exact inv_mul_cancel₀ (by decide)
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp [degTailW, degTailI0, Pi.single_eq_same, degTailNormal]
  · intro i _ hi
    simp [degTailW, Pi.single_eq_of_ne hi]
  · intro hmem
    exact absurd (Finset.mem_univ degTailI0) hmem

-- Singular `det = 0` error probability `= 1` and `Game.SuccWithin.not_of_lt` refutation
example :
    ¬ Game.SuccWithin
      (blakleySolveOnErrorGame (fun _ => singularNormal) (fun _ => Finset.univ)
        (fun _ => by decide))
      (fun _ (q : ℕ) (A : ∀ _, ProbComp (ZMod 7 × (Fin 1 → ZMod 7))) =>
        ∀ κ, (A κ).IsQueryBounded q)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have huniv : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
  have he0 : Finset.univ.orderEmbOfFin huniv 0 = 0 := by
    have hlt := (Finset.univ.orderEmbOfFin huniv).strictMono (by decide : (0 : Fin 2) < 1)
    exact Fin.ext (by omega)
  have he1 : Finset.univ.orderEmbOfFin huniv 1 = 1 := by
    have hlt := (Finset.univ.orderEmbOfFin huniv).strictMono (by decide : (0 : Fin 2) < 1)
    exact Fin.ext (by omega)
  have hdet : (blakleySubmatrix singularNormal Finset.univ huniv).det = 0 := by
    rw [Matrix.det_fin_two]
    dsimp [blakleySubmatrix]
    rw [he0, he1]
    decide
  refine Game.SuccWithin.not_of_lt 0 0 (blakleyConstOneSecretAdv (fun _ => ZMod 7) (fun _ => 1))
    (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
  rw [succProbability_blakleySolveOnErrorGame_of_det_eq_zero
    (fun _ => singularNormal) (fun _ => Finset.univ) (fun _ => huniv) 0 hdet]
  norm_num

-- Query-bounded `t = 0` authorized view break via `Game.IndistinguishableWithin.not_of_lt`
example :
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params02)
        (fun _ => PMF.uniformOfFintype (Fin 0 → ZMod 7))
        (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 4) false)
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme params02)
        (fun _ => PMF.uniformOfFintype (Fin 0 → ZMod 7))
        (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 4) true)
      WithinGameQueries (fun _ _ => (3 / 4 : ℝ≥0)) := by
  let P : (↥({0} : Finset (Fin 2)) → ZMod 7) → ProbComp Bool :=
    accessSchemeReconstructDistinguisher
      ((blakleyUniformAccessScheme params02).reconstruct {0}) (4 : ZMod 7)
  let D : ∀ _ : ℕ, (↥({0} : Finset (Fin 2)) → ZMod 7) → Game := fun _ v => ProbComp.eval (P v)
  refine Game.IndistinguishableWithin.not_of_lt 0 0 D
    ⟨P, fun _ _ => rfl, fun v => OracleComp.IsCostBounded.pure _ 0⟩ ?_
  rw [advantage_blakleyUniformView_authorized
    (fun _ => params02) (fun _ => {0}) (fun _ => 1) (fun _ => 4) 0 D (fun _ => rfl)
    (by decide) (by decide)]
  norm_num

-- Query-bounded uniform guessing security and `= 1/11` constant-guesser check over `params34`
example :
    Game.SuccWithin
      (blakleyUniformGuessGame (fun _ => params34.normal)
        (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 11))
        (fun _ => ({0, 2} : Finset (Fin 4))))
      (fun κ q (A : ∀ _ : ℕ, (↥({0, 2} : Finset (Fin 4)) → ZMod 11) → ProbComp (ZMod 11)) =>
        ∀ v, (A κ v).IsQueryBounded q)
      (fun _ _ => (11 : ℝ≥0)⁻¹) ∧
      Game.succProbability
        (blakleyUniformGuessGame (fun _ => params34.normal)
          (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 11))
          (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ _ => pure (3 : ZMod 11)) 0) =
        1 / 11 := by
  have hub := succWithin_blakleyUniformGuess (fun _ => params34) (fun _ => {0, 2})
    (fun _ => by decide)
    (fun κ q (A : ∀ _ : ℕ, (↥({0, 2} : Finset (Fin 4)) → ZMod 11) → ProbComp (ZMod 11)) =>
      ∀ v, (A κ v).IsQueryBounded q)
  refine ⟨by simpa [ZMod.card] using hub, ?_⟩
  have hle := hub 0 0 (fun _ _ => pure (3 : ZMod 11)) (fun _ => OracleComp.IsCostBounded.pure _ 0)
  have hge : (11 : ℝ≥0)⁻¹ ≤ Game.succProbability
      (blakleyUniformGuessGame (fun _ => params34.normal)
        (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 11))
        (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ _ => pure (3 : ZMod 11)) 0) := by
    have htrue :
        (blakleyUniformGuessGame (fun _ => params34.normal)
          (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 11))
          (fun _ => ({0, 2} : Finset (Fin 4))) (fun _ _ => pure (3 : ZMod 11)) 0) true =
          (11 : ℝ≥0∞)⁻¹ := by
      dsimp only [blakleyUniformGuessGame]
      simp only [PMF.monad_bind_eq_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (3 : ZMod 11)]
      · simp [PMF.uniformOfFintype_apply, ZMod.card]
      · intro s _ hs
        simp [PMF.pure_apply, hs.symm]
      · simp
    rw [Game.succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  simpa [one_div, ZMod.card] using le_antisymm (by simpa [ZMod.card] using hle) hge

-- Degenerate-tail linear attack (`= 1` view & guess breaks) and leakage `0` vs `6/7` (`params23`)
example :
    ¬ Game.IndistinguishableWithin
        (blakleyShareViewGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 7))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 3) false)
        (blakleyShareViewGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 7))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 1) (fun _ => 3) true)
        (fun κ q (D : ∀ _, (↥({0} : Finset (Fin 2)) → ZMod 7) → ProbComp Bool) =>
          ∀ v, (D κ v).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (blakleyUniformGuessGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 7))
          (fun _ => ({0} : Finset (Fin 2))))
        (fun κ q (A : ∀ _, (↥({0} : Finset (Fin 2)) → ZMod 7) → ProbComp (ZMod 7)) =>
          ∀ v, (A κ v).IsQueryBounded q) (fun _ _ => (1 / 7 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (blakleyLeakVsUniformGame (fun _ => params23.normal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 7))
          (fun _ => ({2} : Finset (Fin 3))) (fun _ => 2) false)
        (blakleyLeakVsUniformGame (fun _ => params23.normal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 7))
          (fun _ => ({2} : Finset (Fin 3))) (fun _ => 2) true)
        (fun κ q (D : ∀ _, (↥({2} : Finset (Fin 3)) → ZMod 7) → ProbComp Bool) =>
          ∀ v, (D κ v).IsQueryBounded q) (fun _ _ => 0) ∧
      Game.advantage
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 7))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) false
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 2)) 0)
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 7))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) true
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 2)) 0) =
        6 / 7 ∧
      ¬ Game.IndistinguishableWithin
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 7))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) false)
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 7))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) true)
        (fun κ q (D : ∀ _, (↥({0} : Finset (Fin 2)) → ZMod 7) → ProbComp Bool) =>
          ∀ v, (D κ v).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have h67 : ((Fintype.card (ZMod 7) : ℝ≥0) - 1) / Fintype.card (ZMod 7) = 6 / 7 := by
    rw [← NNReal.coe_inj, ZMod.card]
    norm_num
  have hadv :
      Game.advantage
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 7))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) false
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 2)) 0)
        (blakleyLeakVsUniformGame (fun _ => degTailNormal)
          (fun _ => PMF.uniformOfFintype (Fin 1 → ZMod 7))
          (fun _ => ({0} : Finset (Fin 2))) (fun _ => 2) true
          (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 2)) 0) =
        6 / 7 :=
    (advantage_blakleyLeakVsUniform_of_span_e0 (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => degTailW)
      (fun _ => 2) 0 degTailNormal_span_e0).trans h67
  refine ⟨?_, ?_, indistinguishableWithin_blakleyLeakVsUniform_of_valid
      (fun _ => params23) (fun _ => {2}) (fun _ => by decide) (fun _ => 2) _, hadv, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 0 0
      (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 3))
      (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
    rw [advantage_blakleyShareView_of_span_e0 (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => degTailW)
      _ _ 0 degTailNormal_span_e0 (by decide)]
    norm_num
  · refine Game.SuccWithin.not_of_lt 0 0
      (blakleyLinearPredictAdversary (fun _ => {0}) (fun _ => degTailW))
      (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
    rw [succProbability_blakleyLinearPredict (fun _ => degTailNormal)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => degTailW)
      0 degTailNormal_span_e0]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 0 0
      (blakleyLinearDistinguisher (fun _ => {0}) (fun _ => degTailW) (fun _ => 2))
      (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
    rw [hadv]
    norm_num

end ConcreteBounds

end CslibFrontierTests.Crypto.Blakley

end BlakleySection

/-! ## BlundoKPS -/

section BlundoKPSSection

namespace CslibFrontierTests.Crypto.BlundoKPS

open Cslib.Crypto.Protocols.SecretSharing.BlundoKPS
open Cslib.Crypto.Protocols.SecretSharing.Shamir (SymBivarPoly)
open Cslib.Probability
open scoped ENNReal

/-- Primes `7` and `11` for concrete finite-field tests. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Sample symmetric degree-`≤ 1` matrix `1 + 2(X + Y) + 3 X Y` over `ZMod 7`. -/
def sampleSym7 : SymBivarPoly (ZMod 7) 1 where
  coeff := ![ ![1, 2], ![2, 3] ]
  symm i j := by fin_cases i <;> fin_cases j <;> decide

/-- Sample symmetric degree-`≤ 2` matrix over `ZMod 11`. -/
def sampleSym11 : SymBivarPoly (ZMod 11) 2 where
  coeff := ![ ![4, 2, 5], ![2, 6, 1], ![5, 1, 3] ]
  symm i j := by fin_cases i <;> fin_cases j <;> decide

/-- Distinct party identifiers over `ZMod 7`. -/
def ids7 : Fin 4 → ZMod 7 := ![1, 2, 3, 5]

/-- Distinct party identifiers over `ZMod 11`. -/
def ids11 : Fin 5 → ZMod 11 := ![1, 2, 4, 6, 9]

/-- Size-`1` unauthorized coalition over `ZMod 7` (`t = 1`). -/
def coalition7 : Finset (Fin 4) := {0}

/-- Size-`2` colluding set over `ZMod 7` (`t + 1 = 2`), excluding targets `2` and `3`. -/
def collusion7 : Finset (Fin 4) := {0, 1}

/-- Size-`3` colluding set over `ZMod 11` (`t + 1 = 3`), excluding targets `3` and `4`. -/
def collusion11 : Finset (Fin 5) := {0, 1, 2}

/-- Non-injective party identifiers colliding party `1` with coalition member `0`. -/
def dupIds7 : Fin 3 → ZMod 7 := ![2, 2, 5]

/-- Size-`0` coalition (`t = 0` constant-key boundary). -/
def coalition0 : Finset (Fin 4) := ∅

/-- Size-`1` colluding set for `t = 0` (`t + 1 = 1`), recovering every pairwise key. -/
def collusion0 : Finset (Fin 4) := {0}

/-- Sample symmetric degree-`0` (constant) matrix over `ZMod 7`. -/
def sampleSym0 : SymBivarPoly (ZMod 7) 0 where
  coeff := ![ ![5] ]
  symm i j := by
    fin_cases i
    fin_cases j
    rfl

/-- Injective proof helper for `ids7` via `decide`. -/
theorem ids7_injective : Function.Injective ids7 := by
  intro a b
  revert a b
  decide

/-! ### 1. Master-polynomial vs. per-party storage dimension and exact key agreement (`decide`) -/

/-- The number of upper-triangular dealer master-polynomial coefficients at `t = 1` and `t = 2`
(contrasted with the `t + 1` coefficients stored per party in `coeff_keyPoly_zmod7`). -/
theorem card_upperIdx_small :
    Fintype.card (UpperIdx 1) = 3 ∧ Fintype.card (UpperIdx 2) = 6 := by
  decide

theorem upperIdx_and_symBivar_decidableEq :
    (⟨0, 1, by decide⟩ : UpperIdx 1) ≠ ⟨1, 1, by decide⟩ ∧
      sampleSym7 + 0 = sampleSym7 := by
  decide

theorem key_agreement_zmod7 :
    sampleSym7.eval (ids7 1) (ids7 2) = sampleSym7.eval (ids7 2) (ids7 1) ∧
      sampleSym7.eval (ids7 1) (ids7 2) = (1 : ZMod 7) := by
  decide

theorem key_agreement_zmod11 :
    sampleSym11.eval (ids11 3) (ids11 4) = sampleSym11.eval (ids11 4) (ids11 3) ∧
      sampleSym11.eval (ids11 3) (ids11 4) = (7 : ZMod 11) := by
  decide

/-- The share stored by the party with identifier `2` under `sampleSym7` is the polynomial
`5 + Y`: its coefficients are `5` and `1`, and the coefficient above the degree bound is `0`. -/
theorem coeff_keyPoly_zmod7 :
    (sampleSym7.rowPoly (ids7 1)).coeff 0 = (5 : ZMod 7) ∧
      (sampleSym7.rowPoly (ids7 1)).coeff 1 = (1 : ZMod 7) ∧
      (sampleSym7.rowPoly (ids7 1)).coeff 2 = (0 : ZMod 7) := by
  simp only [SymBivarPoly.coeff_rowPoly]
  decide

/-! ### 2. Exact `PMF` `t`-coalition secrecy and `t = 0` guessing bound (`ZMod 7`) -/

theorem secrecy_uniform_zmod7 (k : ZMod 7) :
    ((PMF.uniformOfFintype (SymBivarPoly (ZMod 7) 1)).map
        (fun A => A.eval (ids7 1) (ids7 2))) k = (7 : ℝ≥0∞)⁻¹ := by
  have hind := coalition_indepUniform (F := ZMod 7) (t := 1) coalition7 (by decide) ids7
    ids7_injective (u := 1) (v := 2) (by decide) (by decide)
  rw [hind.map_snd, PMF.uniformOfFintype_apply, ZMod.card]
  norm_num

theorem guess_bound_t0_empty (guess : (coalition0 → Polynomial (ZMod 7)) → ZMod 7) :
    (PMF.uniformOfFintype (SymBivarPoly (ZMod 7) 0)).toOuterMeasure
        {A | guess (fun w : coalition0 => A.rowPoly (ids7 w.val)) =
          A.eval (ids7 0) (ids7 1)} = (7 : ℝ≥0∞)⁻¹ := by
  simpa [ZMod.card] using toOuterMeasure_coalition_guess (F := ZMod 7) coalition0 (by decide)
    ids7 ids7_injective (u := 0) (v := 1) (by decide) (by decide) guess

/-! ### 3. Tightness: `(t + 1)`-collusion Lagrange recovery (`decide`) -/

theorem collusion_attack_zmod7 :
    collusionRecover collusion7 ids7 (ids7 2)
        (fun w => sampleSym7.eval (ids7 w.val) (ids7 3)) =
      sampleSym7.eval (ids7 2) (ids7 3) := by
  decide +kernel

theorem collusion_attack_zmod11 :
    collusionRecover collusion11 ids11 (ids11 3)
        (fun w => sampleSym11.eval (ids11 w.val) (ids11 4)) =
      sampleSym11.eval (ids11 3) (ids11 4) := by
  decide +kernel

theorem collusion_attack_t0 :
    collusionRecover collusion0 ids7 (ids7 2)
        (fun w => sampleSym0.eval (ids7 w.val) (ids7 3)) =
      sampleSym0.eval (ids7 2) (ids7 3) := by
  decide

/-! ### 4. Negative boundary witnesses -/

theorem neg_duplicate_id_leaks_key (A : SymBivarPoly (ZMod 7) 1) :
    (A.rowPoly (dupIds7 0)).eval (dupIds7 2) = A.eval (dupIds7 1) (dupIds7 2) := by
  have hid : dupIds7 0 = dupIds7 1 := by decide
  rw [A.eval_rowPoly, hid]

theorem neg_subthreshold_recovery_fails :
    collusionRecover coalition7 ids7 (ids7 2)
        (fun w => sampleSym7.eval (ids7 w.val) (ids7 3)) ≠
      sampleSym7.eval (ids7 2) (ids7 3) := by
  decide

end CslibFrontierTests.Crypto.BlundoKPS

end BlundoKPSSection

/-! ## CDM -/

section CDMSection

namespace CslibFrontierTests.Crypto.CDM

open Cslib.Circuits Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.CDM

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Replicated 2-out-of-3 sharing -/

/-- Replicated 2-out-of-3 sharing over `ZMod 5`. On the vector `(s, r₁, r₂)` the summands are
`x₁ = r₁`, `x₂ = r₂` and `x₃ = s - r₁ - r₂`; party `0` holds `(x₂, x₃)`, party `1` holds
`(x₃, x₁)` and party `2` holds `(x₁, x₂)`. -/
def replicated3 : MonotoneSpanProgram (ZMod 5) (Fin 3) where
  tailDim := 2
  rowDim := fun _ => 2
  matrix
    | 0 => !![0, 0, 1; 1, -1, -1]
    | 1 => !![1, -1, -1; 0, 1, 0]
    | 2 => !![0, 1, 0; 0, 0, 1]

/-- The recombination of `replicated3`: a party holding `(y, z)` and `(y', z')` computes
`y * y' + y * z' + z * y'`, so that every product `xᵢ * xⱼ'` is counted by exactly one party. -/
def replicated3Rho : ProductRecombination replicated3 := fun _ => !![1, 1; 1, 0]

/-- The entrywise recombination `y * y' + z * z'`, which misses the cross terms. -/
def entrywiseRho : ProductRecombination replicated3 := fun _ => !![1, 0; 0, 1]

theorem replicated3_isMultiplicative : IsMultiplicative replicated3 replicated3Rho :=
  (isMultiplicative_iff_sum_transpose_mul _ _).mpr (by decide)

/-- The matrix form detects a wrong recombination. -/
theorem entrywiseRho_not_isMultiplicative : ¬ IsMultiplicative replicated3 entrywiseRho := by
  rw [isMultiplicative_iff_sum_transpose_mul]
  decide

theorem replicated3_not_accepts_singleton (i : Fin 3) : ¬ replicated3.Accepts {i} := by
  fin_cases i
  · refine MonotoneSpanProgram.not_accepts_of_exists_nullVector replicated3 ![1, 1, 0] rfl ?_
    intro j hj
    fin_cases j <;> first | exact absurd hj (by decide) | decide
  · refine MonotoneSpanProgram.not_accepts_of_exists_nullVector replicated3 ![1, 0, 1] rfl ?_
    intro j hj
    fin_cases j <;> first | exact absurd hj (by decide) | decide
  · refine MonotoneSpanProgram.not_accepts_of_exists_nullVector replicated3 ![1, 0, 0] rfl ?_
    intro j hj
    fin_cases j <;> first | exact absurd hj (by decide) | decide

theorem replicated3_accepts_01 : replicated3.Accepts {0, 1} := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  let w : (i : ({0, 1} : Finset (Fin 3))) → Fin (replicated3.rowDim i.val) → ZMod 5 :=
    fun i => match i with
      | ⟨0, _⟩ => ![1, 1]
      | ⟨1, _⟩ => ![0, 1]
  refine ⟨w, ?_⟩
  ext j
  fin_cases j <;> decide

/-- `replicated3` is multiplicative but not strongly multiplicative: the three singletons are
rejected and cover the parties, so the access structure is not `Q3`. -/
theorem replicated3_not_isStronglyMultiplicative : ¬ IsStronglyMultiplicative replicated3 := by
  intro h
  obtain ⟨i, h0, h1, h2⟩ := h.isQ3 {0} {1} {2} (replicated3_not_accepts_singleton 0)
    (replicated3_not_accepts_singleton 1) (replicated3_not_accepts_singleton 2)
  fin_cases i
  · exact h0 (by decide)
  · exact h1 (by decide)
  · exact h2 (by decide)

/-! ### A concrete gate evaluation: `2 * 4 = 3` in `ZMod 5` -/

/-- The local products of the shares of `2` under key `(1, 3)` and of `4` under key `(2, 2)`
sum to `3`. -/
example :
    ∑ i, localProduct replicated3 replicated3Rho i
      (linearShare replicated3 ![1, 3] 2 i) (linearShare replicated3 ![2, 2] 4 i) = 3 := by
  decide

/-- On the same shares the entrywise recombination gives `1`, which is not the product. -/
example :
    ∑ i, localProduct replicated3 entrywiseRho i
      (linearShare replicated3 ![1, 3] 2 i) (linearShare replicated3 ![2, 2] 4 i) = 1 := by
  decide

/-- Fresh resharing keys of the three parties for the concrete evaluation. -/
def freshKeys : Fin 3 → LinearKey replicated3 := ![![1, 1], ![0, 2], ![4, 3]]

/-- After resharing under `freshKeys` and adding the sub-shares, every party holds its share of
`3` under the key `(0, 1)`, the sum of the fresh keys. -/
example (j : Fin 3) :
    ∑ s, subShare replicated3 replicated3Rho s
        (linearShare replicated3 ![1, 3] 2 s, linearShare replicated3 ![2, 2] 4 s)
        (freshKeys s) j =
      linearShare replicated3 ![0, 1] 3 j := by
  fin_cases j <;> decide

/-! ### Correctness needs multiplicativity -/

/-- With the zero recombination, every execution of the gate on shares of `1` and `1` outputs
shares from which `{0, 1}` reconstructs `0`, not `1 * 1`. -/
theorem zeroRecombination_reconstructs_zero (k₁ k₂ : LinearKey replicated3)
    {res : ((i : Fin 3) → PartyView (MulInput replicated3) (fun _ => LinearKey replicated3)
        (allToAllSchedule 3 (spec := noOracleSpec) (SubShares replicated3)) i) ×
      ((i : Fin 3) → LinearShare replicated3 i)}
    (hres : res ∈ ((mulProtocol replicated3 0).evalWith noOracleWorld
        (fun i => (linearShare replicated3 k₁ 1 i, linearShare replicated3 k₂ 1 i))).support) :
    linearReconstruct replicated3 {0, 1} (fun i => res.snd i.val) = 0 ∧ (0 : ZMod 5) ≠ 1 * 1 := by
  refine ⟨?_, by decide⟩
  rw [output_mulProtocol replicated3 0 _ hres,
    Finset.sum_eq_zero fun s _ => localProduct_eq_zero_of_eq_zero replicated3 rfl _ _]
  exact linearReconstruct_linearShare replicated3 _ 0 replicated3_accepts_01

/-! ### Privacy needs a rejected coalition -/

/-- Inputs in which every party holds zero shares. -/
def zeroInputs : (i : Fin 3) → MulInput replicated3 i := fun _ => (0, 0)

/-- Inputs that differ from `zeroInputs` only at party `2`, whose local product becomes `1`. -/
def oneAtTwo : (i : Fin 3) → MulInput replicated3 i
  | 0 => (0, 0)
  | 1 => (0, 0)
  | 2 => (![1, 0], ![1, 0])

/-- What the coalition `{0, 1}` reconstructs from the outputs it computes from its views. -/
noncomputable def coalitionProduct
    (views : (i : ({0, 1} : Finset (Fin 3))) →
      PartyView (MulInput replicated3) (fun _ => LinearKey replicated3)
        (allToAllSchedule 3 (spec := noOracleSpec) (SubShares replicated3)) i) : ZMod 5 :=
  linearReconstruct replicated3 {0, 1} fun i =>
    (mulProtocol replicated3 replicated3Rho).outputOfView i.val (views i)

/-- From its views, the accepted coalition `{0, 1}` always reconstructs the sum of all local
products. -/
theorem map_coalitionProduct (uv : (i : Fin 3) → MulInput replicated3 i) :
    (((mulProtocol replicated3 replicated3Rho).evalWith noOracleWorld uv).map
        (fun r => Finset.restrict {0, 1} r.fst)).map coalitionProduct =
      PMF.pure (∑ s, localProduct replicated3 replicated3Rho s (uv s).fst (uv s).snd) := by
  rw [evalWith_mulProtocol, PMF.map_comp, PMF.map_comp]
  refine (congrArg (PMF.map · _) (funext fun κ => ?_)).trans (PMF.map_const _ _)
  simp only [Function.comp_def, coalitionProduct, Finset.restrict, outputOfView_mulViewOf,
    subShare, sum_linearShare]
  exact linearReconstruct_linearShare replicated3 _ _ replicated3_accepts_01

/-- Honest-input dependence fails for the accepted coalition `{0, 1}`: `zeroInputs` and
`oneAtTwo` agree on `{0, 1}`, yet the coalition's views differ in distribution, because it
reconstructs `0` in one case and `1` in the other. -/
theorem accepted_coalition_views_depend_on_honest_input :
    Finset.restrict ({0, 1} : Finset (Fin 3)) zeroInputs = Finset.restrict {0, 1} oneAtTwo ∧
      ((mulProtocol replicated3 replicated3Rho).evalWith noOracleWorld zeroInputs).map
          (fun r => Finset.restrict {0, 1} r.fst) ≠
        ((mulProtocol replicated3 replicated3Rho).evalWith noOracleWorld oneAtTwo).map
          (fun r => Finset.restrict {0, 1} r.fst) := by
  refine ⟨?_, fun h => ?_⟩
  · funext ⟨i, hi⟩
    fin_cases i
    · rfl
    · rfl
    · exact absurd hi (by decide)
  · have hmap := congrArg (PMF.map coalitionProduct) h
    rw [map_coalitionProduct, map_coalitionProduct] at hmap
    have hne :
        (∑ s, localProduct replicated3 replicated3Rho s (zeroInputs s).fst (zeroInputs s).snd) ≠
          ∑ s, localProduct replicated3 replicated3Rho s (oneAtTwo s).fst (oneAtTwo s).snd := by
      decide
    have hsupp := congrArg PMF.support hmap
    rw [PMF.support_pure, PMF.support_pure] at hsupp
    exact hne (Set.singleton_eq_singleton_iff.mp hsupp)

/-! ### Additive 2-out-of-2 sharing is not multiplicative -/

/-- Additive 2-out-of-2 sharing over `ZMod 5`: party `0` holds `r` and party `1` holds `s - r`. -/
def additive2 : MonotoneSpanProgram (ZMod 5) (Fin 2) where
  tailDim := 1
  rowDim := fun _ => 1
  matrix
    | 0 => !![0, 1]
    | 1 => !![1, -1]

theorem additive2_not_accepts_zero : ¬ additive2.Accepts {0} := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector additive2 ![1, 0] rfl ?_
  intro j hj
  fin_cases j <;> first | exact absurd hj (by decide) | decide

theorem additive2_not_accepts_one : ¬ additive2.Accepts {1} := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector additive2 ![1, 1] rfl ?_
  intro j hj
  fin_cases j <;> first | exact absurd hj (by decide) | decide

/-- No recombination makes `additive2` multiplicative: `{0}` and `{1}` are rejected and cover the
parties. -/
theorem additive2_not_isMultiplicative (ρ : ProductRecombination additive2) :
    ¬ IsMultiplicative additive2 ρ := by
  intro h
  obtain ⟨i, h0, h1⟩ := h.isQ2 {0} {1} additive2_not_accepts_zero additive2_not_accepts_one
  fin_cases i
  · exact h0 (by decide)
  · exact h1 (by decide)

/-! ### Non-threshold `Q2` non-multiplicative span program doubled to multiplicative -/

/-- A 4-party `Q2` monotone span program over `ZMod 5` of size `7` with minimal authorized
coalitions `{0, 1}`, `{1, 2}`, `{1, 3}`, `{2, 3}`. Its access structure is neither threshold nor
realizable multiplicatively directly on these matrices, so doubling via `multiplicativeMSP` is
genuinely needed before running `mulProtocol`. -/
private def nonMultQ2 : MonotoneSpanProgram (ZMod 5) (Fin 4) where
  tailDim := 3
  rowDim
    | 0 => 1
    | _ => 2
  matrix
    | 0 => !![0, 1, 0, 0]
    | 1 => !![1, 1, 0, 0; 1, 0, 1, 0]
    | 2 => !![0, 0, 1, 0; 1, 1, 1, 1]
    | 3 => !![0, 1, 0, 1; 0, 1, 0, 0]

private theorem nonMultQ2_accepts_01 : nonMultQ2.Accepts {0, 1} := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun i => match i with
    | ⟨0, _⟩ => ![4]
    | ⟨1, _⟩ => ![1, 0]
    | ⟨2, h⟩ => False.elim (by simp at h)
    | ⟨3, h⟩ => False.elim (by simp at h), ?_⟩
  ext j
  fin_cases j <;> decide

private theorem nonMultQ2_accepts_12 : nonMultQ2.Accepts {1, 2} := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun i => match i with
    | ⟨0, h⟩ => False.elim (by simp at h)
    | ⟨1, _⟩ => ![0, 1]
    | ⟨2, _⟩ => ![4, 0]
    | ⟨3, h⟩ => False.elim (by simp at h), ?_⟩
  ext j
  fin_cases j <;> decide

private theorem nonMultQ2_accepts_13 : nonMultQ2.Accepts {1, 3} := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun i => match i with
    | ⟨0, h⟩ => False.elim (by simp at h)
    | ⟨1, _⟩ => ![1, 0]
    | ⟨2, h⟩ => False.elim (by simp at h)
    | ⟨3, _⟩ => ![0, 4], ?_⟩
  ext j
  fin_cases j <;> decide

private theorem nonMultQ2_accepts_23 : nonMultQ2.Accepts {2, 3} := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun i => match i with
    | ⟨0, h⟩ => False.elim (by simp at h)
    | ⟨1, h⟩ => False.elim (by simp at h)
    | ⟨2, _⟩ => ![4, 1]
    | ⟨3, _⟩ => ![4, 0], ?_⟩
  ext j
  fin_cases j <;> decide

private theorem nonMultQ2_not_accepts_02 : ¬ nonMultQ2.Accepts {0, 2} := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector nonMultQ2 ![1, 0, 0, 4] rfl ?_
  intro j hj
  fin_cases j <;> first | exact absurd hj (by decide) | decide

private theorem nonMultQ2_isQ2 : nonMultQ2.accessStructure.IsQ2 := by
  refine (AccessStructure.isQ2_iff_compl nonMultQ2.accessStructure).mpr fun s hs => ?_
  have h01 : ¬ ({0, 1} ⊆ s) := fun h => hs (nonMultQ2.accepts_mono h nonMultQ2_accepts_01)
  have h12 : ¬ ({1, 2} ⊆ s) := fun h => hs (nonMultQ2.accepts_mono h nonMultQ2_accepts_12)
  have h13 : ¬ ({1, 3} ⊆ s) := fun h => hs (nonMultQ2.accepts_mono h nonMultQ2_accepts_13)
  have h23 : ¬ ({2, 3} ⊆ s) := fun h => hs (nonMultQ2.accepts_mono h nonMultQ2_accepts_23)
  have hcomp :
      ∀ t : Finset (Fin 4),
        ¬ ({0, 1} ⊆ t) → ¬ ({1, 2} ⊆ t) → ¬ ({1, 3} ⊆ t) → ¬ ({2, 3} ⊆ t) →
        ({0, 1} ⊆ tᶜ ∨ {1, 2} ⊆ tᶜ ∨ {1, 3} ⊆ tᶜ ∨ {2, 3} ⊆ tᶜ) := by
    decide
  rcases hcomp s h01 h12 h13 h23 with h | h | h | h
  · exact nonMultQ2.accepts_mono h nonMultQ2_accepts_01
  · exact nonMultQ2.accepts_mono h nonMultQ2_accepts_12
  · exact nonMultQ2.accepts_mono h nonMultQ2_accepts_13
  · exact nonMultQ2.accepts_mono h nonMultQ2_accepts_23

private theorem nonMultQ2_not_isMultiplicative (ρ : ProductRecombination nonMultQ2) :
    ¬ IsMultiplicative nonMultQ2 ρ := by
  intro h
  have hm := (isMultiplicative_iff_sum_transpose_mul nonMultQ2 ρ).mp h
  let S := ∑ i : Fin 4, (nonMultQ2.matrix i).transpose * ρ i * nonMultQ2.matrix i
  have hent : S 0 0 - S 0 1 - S 0 2 + S 3 2 =
      Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ZMod 5) 0 0 -
        Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ZMod 5) 0 1 -
        Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ZMod 5) 0 2 +
        Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ZMod 5) 3 2 :=
    congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 5) => M 0 0 - M 0 1 - M 0 2 + M 3 2) hm
  have hrhs :
      Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ZMod 5) 0 0 -
        Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ZMod 5) 0 1 -
        Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ZMod 5) 0 2 +
        Matrix.single (0 : Fin 4) (0 : Fin 4) (1 : ZMod 5) 3 2 = 1 := by
    decide
  have hlhs : S 0 0 - S 0 1 - S 0 2 + S 3 2 = 0 := by
    have hc00 : ∀ r : Fin (nonMultQ2.rowDim 0), nonMultQ2.matrix 0 r 0 = 0 := by decide
    have hc02 : ∀ r : Fin (nonMultQ2.rowDim 0), nonMultQ2.matrix 0 r 2 = 0 := by decide
    have hc10 : ∀ r : Fin (nonMultQ2.rowDim 1),
        nonMultQ2.matrix 1 r 0 = nonMultQ2.matrix 1 r 1 + nonMultQ2.matrix 1 r 2 := by decide
    have hc13 : ∀ r : Fin (nonMultQ2.rowDim 1), nonMultQ2.matrix 1 r 3 = 0 := by decide
    have hc20 : ∀ r : Fin (nonMultQ2.rowDim 2),
        nonMultQ2.matrix 2 r 0 = nonMultQ2.matrix 2 r 1 := by decide
    have hc23 : ∀ r : Fin (nonMultQ2.rowDim 2),
        nonMultQ2.matrix 2 r 3 = nonMultQ2.matrix 2 r 1 := by decide
    have hc30 : ∀ r : Fin (nonMultQ2.rowDim 3), nonMultQ2.matrix 3 r 0 = 0 := by decide
    have hc32 : ∀ r : Fin (nonMultQ2.rowDim 3), nonMultQ2.matrix 3 r 2 = 0 := by decide
    dsimp only [S]
    simp only [Matrix.sum_apply, Fin.sum_univ_four, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.isValue, hc00, hc02, hc10, hc13, hc20, hc23, hc30, hc32, add_mul, mul_add,
      Finset.sum_add_distrib, zero_mul, mul_zero, Finset.sum_const_zero]
    ring
  rw [hlhs, hrhs] at hent
  exact (by decide : (0 : ZMod 5) ≠ 1) hent

/-- Concrete non-threshold separation, size doubling `7 ↦ 14`, and acceptance preservation on
`nonMultQ2`. -/
example :
    ({2, 3} : Finset (Fin 4)).card = ({0, 2} : Finset (Fin 4)).card ∧
      nonMultQ2.size = 7 ∧
      (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2).size = 14 ∧
      (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2).Accepts {2, 3} ∧
      ¬ (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2).Accepts {0, 2} := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [multiplicativeMSP_size]
    decide
  · exact (multiplicativeMSP_accepts_iff nonMultQ2 nonMultQ2_isQ2 {2, 3}).mpr nonMultQ2_accepts_23
  · exact (multiplicativeMSP_accepts_iff nonMultQ2 nonMultQ2_isQ2 {0, 2}).not.mpr
      nonMultQ2_not_accepts_02

/-- Separation before vs after doubling: no recombination makes `nonMultQ2` multiplicative, while
`multiplicativeMSP nonMultQ2 nonMultQ2_isQ2` is multiplicative. -/
example :
    (∀ ρ : ProductRecombination nonMultQ2, ¬ IsMultiplicative nonMultQ2 ρ) ∧
      IsMultiplicative (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2)
        (multiplicativeRecombination nonMultQ2 nonMultQ2_isQ2) :=
  ⟨nonMultQ2_not_isMultiplicative, isMultiplicative_multiplicativeMSP nonMultQ2 nonMultQ2_isQ2⟩

/-- Concrete `mulProtocol` correctness (`2 * 3 = 1` in `ZMod 5` for `{2, 3}`) and view-only
privacy on the rejected coalition `{0, 2}` for `multiplicativeMSP nonMultQ2 nonMultQ2_isQ2`. -/
example (k₁ k₂ : LinearKey (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2))
    {res : ((i : Fin 4) → PartyView (MulInput (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2))
        (fun _ => LinearKey (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2))
        (allToAllSchedule 4 (spec := noOracleSpec)
          (SubShares (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2))) i) ×
      ((i : Fin 4) → LinearShare (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2) i)}
    (hres : res ∈ ((mulProtocol (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2)
        (multiplicativeRecombination nonMultQ2 nonMultQ2_isQ2)).evalWith noOracleWorld
        (fun i => (linearShare (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2) k₁ 2 i,
          linearShare (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2) k₂ 3 i))).support) :
    linearReconstruct (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2) {2, 3}
        (fun i => res.snd i.val) = 1 ∧
      ((PMF.uniformOfFintype (LinearKey (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2) ×
            LinearKey (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2))).bind fun k =>
          ((mulProtocol (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2)
              (multiplicativeRecombination nonMultQ2 nonMultQ2_isQ2)).evalWith noOracleWorld
            (fun i => (linearShare (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2) k.fst 2 i,
              linearShare (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2) k.snd 3 i))).map
            (fun r => ({0, 2} : Finset (Fin 4)).restrict r.fst)) =
        (PMF.uniformOfFintype (LinearKey (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2) ×
            LinearKey (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2))).bind fun k =>
          ((mulProtocol (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2)
              (multiplicativeRecombination nonMultQ2 nonMultQ2_isQ2)).evalWith noOracleWorld
            (fun i => (linearShare (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2) k.fst 4 i,
              linearShare (multiplicativeMSP nonMultQ2 nonMultQ2_isQ2) k.snd 1 i))).map
            (fun r => ({0, 2} : Finset (Fin 4)).restrict r.fst) := by
  refine ⟨?_, bind_map_restrict_evalWith_mulProtocol_multiplicativeMSP_eq nonMultQ2 nonMultQ2_isQ2
    nonMultQ2_not_accepts_02 2 3 4 1⟩
  rw [linearReconstruct_output_mulProtocol_multiplicativeMSP_eq_mul nonMultQ2 nonMultQ2_isQ2
    k₁ k₂ 2 3 hres nonMultQ2_accepts_23]
  decide

/-- Negative boundary of the `Q2` characterization: `additive2` is not `Q2`, so no monotone span
program over `ZMod 5` recognizing `additive2.accessStructure` can be multiplicative. -/
example :
    ¬ additive2.accessStructure.IsQ2 ∧
      ¬ ∃ (P' : MonotoneSpanProgram (ZMod 5) (Fin 2)) (ρ : ProductRecombination P'),
        P'.accessStructure = additive2.accessStructure ∧ IsMultiplicative P' ρ := by
  have hnotQ2 : ¬ additive2.accessStructure.IsQ2 := by
    intro h
    obtain ⟨i, h0, h1⟩ := h {0} {1} additive2_not_accepts_zero additive2_not_accepts_one
    fin_cases i
    · exact h0 (by decide)
    · exact h1 (by decide)
  exact ⟨hnotQ2, (isQ2_iff_exists_multiplicative ⟨additive2, rfl⟩).not.mp hnotQ2⟩

/-! ### Joint view-and-output privacy and strict-PPT simulation -/

section JointAndPolyTime

open Cslib Turing.MultiTapeTM

/-- `mulFunctionality` reshares the product `2 * 4 = 3` in `ZMod 5`, and `mulSim` reproduces
the exact joint view-and-output distribution of `mulProtocol` on the rejected coalition `{2}`. -/
example (k₁ k₂ : LinearKey replicated3) (uv : (i : Fin 3) → MulInput replicated3 i) :
    ProbComp.eval (mulFunctionality replicated3 replicated3Rho
        fun i => (linearShare replicated3 k₁ 2 i, linearShare replicated3 k₂ 4 i)) =
      (PMF.uniformOfFintype (LinearKey replicated3)).map
        (fun k i => linearShare replicated3 k 3 i) ∧
      ProbComp.eval (idealJoint (mulFunctionality replicated3 replicated3Rho) {2}
          (mulSim replicated3 replicated3Rho {2}) uv) =
        (mulProtocol replicated3 replicated3Rho).realJoint noOracleWorld {2} uv := by
  refine ⟨?_, idealJoint_mulFunctionality_eq_realJoint_of_isMultiplicative replicated3
    replicated3_isMultiplicative (replicated3_not_accepts_singleton 2) uv⟩
  simpa only [show (2 : ZMod 5) * 4 = 3 by decide] using
    eval_mulFunctionality_linearShare replicated3 replicated3_isMultiplicative k₁ k₂ 2 4

/-- `replicated3` realizes `mulFunctionality` with `1`-threshold `PerfectSemiHonestPrivateLe`. -/
example :
    PerfectSemiHonestPrivateLe 1 (mulProtocol replicated3 replicated3Rho) noOracleWorld
      (mulFunctionality replicated3 replicated3Rho) (mulSim replicated3 replicated3Rho) := by
  refine perfectSemiHonestPrivateLe_mulProtocol 1 replicated3 replicated3Rho (fun I hI => ?_)
    (Or.inl (by decide))
  by_contra hAcc
  have hsub : ∃ i : Fin 3, I ⊆ {i} := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hI with ⟨i, hi⟩
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hsub
  exact replicated3_not_accepts_singleton i (replicated3.accessStructure.mono hi hAcc)

private def twoHonestAcceptMSP : MonotoneSpanProgram (ZMod 5) (Fin 4) where
  tailDim := 0
  rowDim := fun _ => 1
  matrix
    | 0 => !![0]
    | 1 => !![0]
    | 2 => !![1]
    | 3 => !![1]

private def twoHonestRho : ProductRecombination twoHonestAcceptMSP
  | 0 => !![1]
  | 1 => !![1]
  | _ => 0

/-- Joint-simulation impossibility on `twoHonestAcceptMSP`: `{2, 3}` accepts, while varying
honest parties `0` and `1`'s local products with equal sum defeats every joint simulator. -/
example :
    ¬ ∃ S : CoalitionSimulator (allToAllSchedule 4 (spec := noOracleSpec)
        (SubShares twoHonestAcceptMSP)) (MulInput twoHonestAcceptMSP)
        (fun _ => LinearKey twoHonestAcceptMSP) (fun i => LinearShare twoHonestAcceptMSP i)
        {2, 3},
      ∀ uv, ProbComp.eval (idealJoint (mulFunctionality twoHonestAcceptMSP twoHonestRho)
          {2, 3} S uv) =
        (mulProtocol twoHonestAcceptMSP twoHonestRho).realJoint noOracleWorld {2, 3} uv := by
  have hAcc : twoHonestAcceptMSP.Accepts {2, 3} := by
    rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
    refine ⟨fun i => match i with
      | ⟨0, h⟩ => absurd h (by decide)
      | ⟨1, h⟩ => absurd h (by decide)
      | ⟨2, _⟩ => ![1]
      | ⟨3, _⟩ => ![0], ?_⟩
    ext j
    fin_cases j
    decide
  let uv₀ : (i : Fin 4) → MulInput twoHonestAcceptMSP i := fun _ => (0, 0)
  let uv₁ : (i : Fin 4) → MulInput twoHonestAcceptMSP i
    | 0 => (![1], ![1])
    | 1 => (![1], ![4])
    | _ => (0, 0)
  refine not_exists_sim_idealJoint_mulFunctionality_of_accepts twoHonestAcceptMSP twoHonestRho
    hAcc uv₀ uv₁ ?_ (by decide) (s₀ := 0) (by decide)
  funext ⟨i, hi⟩
  fin_cases i <;> first | exact absurd hi (by decide) | rfl

private def rep3Desc : CDMDesc 3 where
  modulus := 5
  modulus_prime := by decide
  msp := replicated3
  recomb := replicated3Rho

/-- Concrete `1 / 2 ^ n`-error `SemiHonestWithin` and asymptotic `SemiHonestSecure` for
`cdmMulFamily 3` instantiated at `replicated3`, alongside `cdmMulSimWords`'s uniform PPT
certificate. -/
example {Resource : Type*}
    (Within : ℕ → Resource → Environment (cdmMulFamily 3) {2} → Prop) (n : ℕ) :
    IsPPTOn encCDMWordSimInput (encList encCDMPartyViewWords) cdmMulSimWords ∧
      (cdmMulSimApprox 3 {2}).IsPPT (cdmMulEncoding 3) ∧
      (cdmMulFamily 3).SemiHonestWithin (fun _ _ => noOracleWorld)
        (fun _ d => mulFunctionality d.msp d.recomb) (fun _ => PMF.pure rep3Desc) {2}
        (cdmMulEncoding 3) Within (fun n _ => (1 : NNReal) / 2 ^ n) ∧
      (cdmMulFamily 3).SemiHonestSecure (fun _ _ => noOracleWorld)
        (fun _ d => mulFunctionality d.msp d.recomb) (fun _ => PMF.pure rep3Desc) {2}
        (cdmMulEncoding 3) ∧
      cdmPivotWord [true, false, true] = some 1 ∧
      ∀ (uvI : (i : ({2} : Finset (Fin 3))) → MulInput rep3Desc.msp i)
        (yI : (i : ({2} : Finset (Fin 3))) → LinearShare rep3Desc.msp i),
        CloseTo (ProbComp.eval (mulSim rep3Desc.msp rep3Desc.recomb {2} uvI yI))
          (ProbComp.eval (cdmMulSimApprox 3 {2} n rep3Desc uvI yI)) (1 / 2 ^ n) := by
  have hsetup : ∀ _k : ℕ, ∀ d ∈ (PMF.pure rep3Desc).support,
      ¬ d.msp.Accepts {2} ∧ (({2} : Finset (Fin 3)) ≠ Finset.univ ∨ (3 : ℕ) = 0) := by
    intro _ d hd
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact ⟨replicated3_not_accepts_singleton 2, Or.inl (by decide)⟩
  refine ⟨isPPTOn_cdmMulSimWords, isPPT_cdmMulSimApprox 3 {2},
    cdmMulFamily_semiHonestWithin {2} (fun _ => PMF.pure rep3Desc) hsetup Within,
    cdmMulFamily_semiHonestSecure {2} (fun _ => PMF.pure rep3Desc) hsetup,
    by decide, fun uvI yI => closeTo_cdmMulSimApprox {2} n rep3Desc uvI yI⟩

private def xor2MSP : MonotoneSpanProgram (ZMod 2) (Fin 2) where
  tailDim := 1
  rowDim := fun _ => 1
  matrix
    | 0 => !![0, 1]
    | 1 => !![1, 1]

private def xor2Desc : CDMDesc 2 where
  modulus := 2
  modulus_prime := Nat.prime_two
  msp := xor2MSP
  recomb := 0

/-- Exact `0`-error PPT simulation and `SemiHonestWithin` over `ZMod 2` (`xor2Desc`). -/
example {Resource : Type*}
    (Within : ℕ → Resource → Environment (cdmMulFamily 2) {0} → Prop) (n : ℕ)
    (uvI : (i : ({0} : Finset (Fin 2))) → MulInput xor2Desc.msp i)
    (yI : (i : ({0} : Finset (Fin 2))) → LinearShare xor2Desc.msp i) :
    ProbComp.eval (cdmMulSimApprox 2 {0} n xor2Desc uvI yI) =
        ProbComp.eval (mulSim xor2Desc.msp xor2Desc.recomb {0} uvI yI) ∧
      (cdmMulFamily 2).SemiHonestWithin (fun _ _ => noOracleWorld)
        (fun _ d => mulFunctionality d.msp d.recomb) (fun _ => PMF.pure xor2Desc) {0}
        (cdmMulEncoding 2) Within (fun _ _ => 0) := by
  have hnot0 : ¬ xor2MSP.Accepts {0} := by
    refine MonotoneSpanProgram.not_accepts_of_exists_nullVector xor2MSP ![1, 0] rfl ?_
    intro j hj
    fin_cases j
    · decide
    · exact absurd hj (by decide)
  have hsetup : ∀ _k : ℕ, ∀ d ∈ (PMF.pure xor2Desc).support,
      d.modulus = 2 ∧ ¬ d.msp.Accepts {0} ∧
        (({0} : Finset (Fin 2)) ≠ Finset.univ ∨ (2 : ℕ) = 0) := by
    intro _ d hd
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact ⟨rfl, hnot0, Or.inl (by decide)⟩
  exact ⟨eval_cdmMulSimApprox_eq_mulSim_of_two {0} n rfl uvI yI,
    cdmMulFamily_semiHonestWithin_zmod2 {0} (fun _ => PMF.pure xor2Desc) hsetup Within⟩

end JointAndPolyTime

end CslibFrontierTests.Crypto.CDM

end CDMSection

/-! ## CompartmentSecretSharing -/

section CompartmentSecretSharingSection

namespace CslibFrontierTests.Crypto.CompartmentSecretSharing

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Compartment

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Asymmetric two-compartment sizes `(n₀ = 3, n₁ = 4)`. -/
abbrev asymSizes : Fin 2 → ℕ
  | 0 => 3
  | 1 => 4

/-- Shamir parameters for `(t₀ = 1, n₀ = 3)` and `(t₁ = 2, n₁ = 4)` over `ZMod 7`. -/
def compParams7 : ∀ j : Fin 2, Shamir.Params (ZMod 7) (Fin (asymSizes j))
  | 0 =>
    { threshold := 1
      threshold_lt_card := by decide
      point i := (i.val + 1 : ZMod 7)
      point_injective := by decide
      point_nonzero := by decide }
  | 1 =>
    { threshold := 2
      threshold_lt_card := by decide
      point i := (i.val + 1 : ZMod 7)
      point_injective := by decide
      point_nonzero := by decide }

/-- Empty compartment configuration (`m = 0`) for degenerate boundary checks. -/
def emptySizes : Fin 0 → ℕ := Fin.elim0

/-- Empty compartment Shamir parameters over `ZMod 7`. -/
def emptyComp7 : ∀ j : Fin 0, Shamir.Params (ZMod 7) (Fin (emptySizes j)) :=
  fun j => j.elim0

/-- Conjunctive-authorized coalition: `2` members from comp `0` and `3` members from comp `1`. -/
def coalitionConjAuth : Finset (Member asymSizes) :=
  {⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩}

/-- Coalition holding **all `3/3` members** of compartment `0` and `2/4 ≤ t₁` of compartment `1`. -/
def coalitionLeakComp0 : Finset (Member asymSizes) :=
  {⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 2⟩}

/-- Coalition authorized in `disjAccess` via compartment `0` alone (`2/3` in comp `0`, `0/4` in
comp `1`). -/
def coalitionDisjAuth0 : Finset (Member asymSizes) :=
  {⟨0, 0⟩, ⟨0, 2⟩}

/-- Coalition unauthorized in both schemes: `1/3 ≤ t₀` in comp `0` and `2/4 ≤ t₁` in comp `1`. -/
def coalitionDisjUnauth : Finset (Member asymSizes) :=
  {⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 3⟩}

/-- Fixed disjunctive key over `ZMod 7`. -/
def disjKey7 : DisjKey (ZMod 7) asymSizes compParams7
  | 0 => ![5]
  | 1 => ![1, 6]

/-- Decision checks on compartment sizes, slices, `conjAccess`, `disjAccess`, and `m = 0`. -/
theorem access_structure_boundaries_decide :
    Fintype.card (Member asymSizes) = 7 ∧
      (compSlice coalitionLeakComp0 0).card = 3 ∧
      (compSlice coalitionLeakComp0 1).card = 2 ∧
      (conjAccess asymSizes compParams7).authorized coalitionConjAuth ∧
      ¬ (conjAccess asymSizes compParams7).authorized coalitionLeakComp0 ∧
      ¬ (conjAccess asymSizes compParams7).authorized coalitionDisjAuth0 ∧
      (disjAccess asymSizes compParams7).authorized coalitionDisjAuth0 ∧
      (disjAccess asymSizes compParams7).authorized coalitionLeakComp0 ∧
      ¬ (disjAccess asymSizes compParams7).authorized coalitionDisjUnauth ∧
      (conjAccess emptySizes emptyComp7).authorized ∅ ∧
      ¬ (disjAccess emptySizes emptyComp7).authorized ∅ := by
  decide

/-- Negative boundary: a fixed key distribution `PMF.pure disjKey7` violates view
indistinguishability on `coalitionDisjUnauth`. -/
theorem negative_boundary_witnesses :
    AccessStructure.viewDistOf (PMF.pure disjKey7) (disjShare compParams7)
        coalitionDisjUnauth 0 ≠
      AccessStructure.viewDistOf (PMF.pure disjKey7) (disjShare compParams7)
        coalitionDisjUnauth 1 := by
  intro heq
  have hmem : (⟨0, 1⟩ : Member asymSizes) ∈ coalitionDisjUnauth := by decide
  have hview :
      (fun p : coalitionDisjUnauth => disjShare compParams7 disjKey7 0 p.val) =
        (fun p : coalitionDisjUnauth => disjShare compParams7 disjKey7 1 p.val) := by
    have hmap := congrArg (· (fun p : coalitionDisjUnauth =>
        disjShare compParams7 disjKey7 0 p.val)) heq
    by_contra hne
    simp [AccessStructure.viewDistOf, hne] at hmap
  have hpt := congrFun hview ⟨⟨0, 1⟩, hmem⟩
  have hd :
      Shamir.share (compParams7 0) (disjKey7 0) 0 1 ≠
        Shamir.share (compParams7 0) (disjKey7 0) 1 1 := by
    simp only [Shamir.share, Shamir.Polynomial.sharingPolynomial_eval]
    intro h
    exact (by decide : (0 : ZMod 7) ≠ 1) (add_right_cancel h)
  exact hd hpt

end CslibFrontierTests.Crypto.CompartmentSecretSharing

end CompartmentSecretSharingSection
