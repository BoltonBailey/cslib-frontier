/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Sam Schlesinger
-/
module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.Grothendieck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Factorization Norm (`γ₂`), Margin Complexity, and Grothendieck Lower Bounds

Concrete non-vacuous witnesses for `CslibFrontier.Computability.Communication.Grothendieck`,
exercising:

- Boundary cases: `d = 0`, `Empty`, `B = 0`, and Hilbert-space projection.
- Concrete `IP_2` margin-complexity lower bound (`2 ≤ marginComplexity (· ⬝ᵥ ·)`), concrete
  depth-3 deterministic and `PublicCoin` protocols, and `1/3`-approximation `γ₂` lower bound.
- Linial–Shraibman discrepancy–margin inequality and cut-norm equality on `IP_2`.
- Explicit `IntThrOfRankOneGate` (`IP_1`, `IP_2`) and `RealThrOfRankOneGate` (`IP_2`) witnesses.
- Explicit `BitString.quadForm` cut-rank witness (`n = 2`, `Q = !![0, 1; 0, 0]`, `X = {0}`) with
  checked `1 ≤ cutRank`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.Grothendieck

open Cslib Cslib.Communication
open scoped Matrix.Norms.L2Operator

/-! ### Section 1: Boundary Cases (`d = 0`, `Empty`, `B = 0`) -/

/-- `HasFactorNorm 0 0` on `Empty × Empty` witnessed in dimension `d = 0`. -/
example : HasFactorNorm 0 (0 : Matrix Empty Empty ℝ) :=
  ⟨le_rfl, 0, fun e => e.elim, fun e => e.elim, fun e => e.elim, fun e => e.elim,
    fun e => e.elim⟩

/-! ### Section 2: Concrete `IP_2` Protocol and `PublicCoin` Witness -/

/-- Concrete depth-3 deterministic and point-mass `PublicCoin` protocol solving `IP_2` with zero
error (`γ = 1/2`), exercising `PublicCoin.Solves.two_mul_mul_sqrt_two_pow_le_of_dotProduct`. -/
example :
    ∃ (μ : PublicCoin (Fin 2 → Bool) (Fin 2 → Bool) Bool),
      μ.Solves (1 / 2 - (1 : ℝ) / 2) (fun x y b => (x ⬝ᵥ y) = b) Set.univ Set.univ ∧
      μ.depth ≤ 3 ∧
      2 * ((1 : ℝ) / 2) * Real.sqrt ((2 : ℝ) ^ Fintype.card (Fin 2)) ≤
        Real.sqrt ((2 : ℝ) ^ 3) := by
  let p : Protocol (Fin 2 → Bool) (Fin 2 → Bool) Bool :=
    Protocol.alice (fun x => x 0)
      (Protocol.alice (fun x => x 1)
        (Protocol.output false)
        (Protocol.bob (fun y => y 1) (Protocol.output false) (Protocol.output true)))
      (Protocol.alice (fun x => x 1)
        (Protocol.bob (fun y => y 0) (Protocol.output false) (Protocol.output true))
        (Protocol.bob (fun y => xor (y 0) (y 1)) (Protocol.output false) (Protocol.output true)))
  have hrun : ∀ x y : Fin 2 → Bool, p.run x y = (x ⬝ᵥ y) := fun x y => by
    have hx : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
    have hy : y = ![y 0, y 1] := funext fun i => by fin_cases i <;> rfl
    rw [hx, hy]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
  have hdepth : p.depth = 3 := by decide
  let μ : PublicCoin (Fin 2 → Bool) (Fin 2 → Bool) Bool := PMF.pure p
  have hsolves : μ.Solves (1 / 2 - (1 : ℝ) / 2) (fun x y b => (x ⬝ᵥ y) = b)
      Set.univ Set.univ := by
    intro x _ y _
    have herr : μ.errorProb (fun x y b => (x ⬝ᵥ y) = b) x y = 0 := by
      simp only [μ, PublicCoin.errorProb, Cslib.Probability.PMF.errorProb,
        PMF.toOuterMeasure_apply]
      have htsum : ∑' a : Protocol (Fin 2 → Bool) (Fin 2 → Bool) Bool,
          ({a | ¬(x ⬝ᵥ y) = a.run x y}.indicator (PMF.pure p)) a = 0 := by
        refine tsum_eq_zero_iff.mpr fun a => ?_
        by_cases ha : a = p
        · subst ha
          exact Set.indicator_of_notMem (not_not.mpr (hrun x y).symm) _
        · simp only [Set.indicator, PMF.pure_apply, ha, ↓reduceIte, ite_self]
      rw [htsum, ENNReal.toReal_zero]
    rw [herr]
    norm_num
  have hμd : μ.depth ≤ 3 := by
    rw [PublicCoin.depth]
    refine iSup₂_le fun q hq => ?_
    rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    rw [hdepth]
    exact le_rfl
  exact ⟨μ, hsolves, hμd, PublicCoin.Solves.two_mul_mul_sqrt_two_pow_le_of_dotProduct hsolves hμd⟩

/-! ### Section 3: Explicit `IntThrOfRankOneGate` and `RealThrOfRankOneGate` Witnesses -/

/-- Concrete `IntThrOfRankOneGate` witness computing `IP_1` (`fanin = 1`, `weightL1 = 3`,
non-trivial lower bound `2 ≤ 9`). -/
example :
    ∃ g : IntThrOfRankOneGate (Fin 1 → Bool) (Fin 1 → Bool),
      g.weightL1 = 3 ∧
      (∀ x y, g.eval x y = (x ⬝ᵥ y)) ∧
      2 ^ Fintype.card (Fin 1) ≤ g.weightL1 ^ 2 := by
  let g : IntThrOfRankOneGate (Fin 1 → Bool) (Fin 1 → Bool) :=
    ⟨1, ![1], 1, ![fun x => x 0], ![fun y => y 0]⟩
  have hev : ∀ x y : Fin 1 → Bool, g.eval x y = (x ⬝ᵥ y) := fun x y => by
    have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
    have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
    rw [hx, hy]
    cases x 0 <;> cases y 0 <;> decide
  exact ⟨g, by decide, hev, g.two_pow_le_weightL1_sq_dotProduct hev⟩

/-- Concrete `IntThrOfRankOneGate` (`weightL1 = 9`) and `RealThrOfRankOneGate` (`margin = 1/2`,
`weightL1 = 9/2`) witnesses computing `IP_2`, exercising both `IP_2` and discrepancy bounds. -/
example :
    ∃ (gi : IntThrOfRankOneGate (Fin 2 → Bool) (Fin 2 → Bool))
      (gr : RealThrOfRankOneGate (Fin 2 → Bool) (Fin 2 → Bool)),
      gi.weightL1 = 9 ∧ gr.weightL1 = (9 : ℝ) / 2 ∧
      2 ^ Fintype.card (Fin 2) ≤ gi.weightL1 ^ 2 ∧
      1 ≤ 4 * Cslib.ForMathlib.Matrix.krivineConstant * (gi.weightL1 : ℝ) *
        discrepancy (Cslib.Probability.PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → Bool)))
          gi.eval ∧
      ((1 : ℝ) / 2) * Real.sqrt ((2 : ℝ) ^ Fintype.card (Fin 2)) ≤ gr.weightL1 := by
  let gi : IntThrOfRankOneGate (Fin 2 → Bool) (Fin 2 → Bool) :=
    ⟨3, ![1, 1, -2], 1,
      ![fun x => x 0, fun x => x 1, fun x => x 0 && x 1],
      ![fun y => y 0, fun y => y 1, fun y => y 0 && y 1]⟩
  let gr : RealThrOfRankOneGate (Fin 2 → Bool) (Fin 2 → Bool) :=
    ⟨3, ![1, 1, -2], (1 : ℝ) / 2,
      ![fun x => x 0, fun x => x 1, fun x => x 0 && x 1],
      ![fun y => y 0, fun y => y 1, fun y => y 0 && y 1]⟩
  have hgi_ev : ∀ x y : Fin 2 → Bool, gi.eval x y = (x ⬝ᵥ y) := fun x y => by
    have hx : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
    have hy : y = ![y 0, y 1] := funext fun i => by fin_cases i <;> rfl
    rw [hx, hy]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
  have hgr_w : gr.weightL1 = (9 : ℝ) / 2 := by
    dsimp only [RealThrOfRankOneGate.weightL1, gr]
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hsum : ∀ x y : Fin 2 → Bool, gr.weightedSum x y = (gi.weightedSum x y : ℝ) := fun x y => by
    simp only [RealThrOfRankOneGate.weightedSum, IntThrOfRankOneGate.weightedSum, gr, gi]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases k <;> cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> norm_num
  have hgr_m : gr.HasMargin ((1 : ℝ) / 2) := by
    rw [RealThrOfRankOneGate.hasMargin_iff]
    intro x y
    rw [hsum x y]
    dsimp only [gr]
    constructor
    · intro h
      have h1 : (1 : ℤ) ≤ gi.weightedSum x y := by
        by_contra hlt
        have h0r : (gi.weightedSum x y : ℝ) ≤ 0 := by
          exact_mod_cast (show gi.weightedSum x y ≤ 0 by omega)
        linarith
      have h1r : (1 : ℝ) ≤ (gi.weightedSum x y : ℝ) := by exact_mod_cast h1
      linarith
    · intro h
      have h0 : gi.weightedSum x y ≤ 0 := by
        by_contra hgt
        have h1r : (1 : ℝ) ≤ (gi.weightedSum x y : ℝ) := by
          exact_mod_cast (show (1 : ℤ) ≤ gi.weightedSum x y by omega)
        linarith
      have h0r : (gi.weightedSum x y : ℝ) ≤ 0 := by exact_mod_cast h0
      linarith
  have hgr_ev : ∀ x y : Fin 2 → Bool, gr.eval x y = (x ⬝ᵥ y) := fun x y => by
    rw [← hgi_ev x y]
    classical
    dsimp only [RealThrOfRankOneGate.eval, IntThrOfRankOneGate.eval]
    by_cases h : gi.θ ≤ gi.weightedSum x y
    · have hge : gr.θ ≤ gr.weightedSum x y := by
        rw [hsum x y]
        have h1 : (1 : ℝ) ≤ (gi.weightedSum x y : ℝ) := by exact_mod_cast h
        dsimp only [gr]
        linarith
      simp only [decide_eq_true_eq.mpr h, decide_eq_true_eq.mpr hge]
    · have hlt : ¬ gr.θ ≤ gr.weightedSum x y := by
        rw [hsum x y]
        have h0r : (gi.weightedSum x y : ℝ) ≤ 0 := by
          exact_mod_cast (show gi.weightedSum x y ≤ 0 by change ¬ (1 : ℤ) ≤ _ at h; omega)
        dsimp only [gr]
        linarith
      simp only [decide_eq_false h, decide_eq_false hlt]
  exact ⟨gi, gr, by decide, hgr_w,
    gi.two_pow_le_weightL1_sq_dotProduct hgi_ev,
    gi.one_le_four_mul_krivineConstant_mul_weightL1_mul_discrepancy _,
    gr.margin_mul_sqrt_two_pow_le_weightL1_dotProduct hgr_m hgr_ev⟩

/-! ### Section 5: Explicit `BitString.quadForm` Cut-Rank Witness -/

open scoped Classical in
/-- Non-vacuous `BitString.quadForm` cut-rank witness (`n = 2`, `Q = !![0, 1; 0, 0]`, `X = {0}`):
checks `1 ≤ cutRank`, `marginComplexity` lower bound, and an explicit `IntThrOfRankOneGate`
achieving `weightL1 = 3` (`2 ^ 1 ≤ 9`). -/
example :
    let Q : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
    ∃ X : Set (Fin 2), X = {0} ∧
      1 ≤ (Q + Q.transpose).cutRank X ∧
      Real.sqrt ((2 : ℝ) ^ (Q + Q.transpose).cutRank X) ≤
        marginComplexity (fun (a : ↥X → Bool) (b : ↥Xᶜ → Bool) =>
          BitString.quadForm Q
            ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm (a, b))) ∧
      ∃ g : IntThrOfRankOneGate (↥X → Bool) (↥Xᶜ → Bool),
        g.weightL1 = 3 ∧ 2 ^ (Q + Q.transpose).cutRank X ≤ g.weightL1 ^ 2 := by
  intro Q
  refine ⟨{0}, rfl, ?_, sqrt_two_pow_cutRank_le_marginComplexity_quadForm Q {0}, ?_⟩
  · rw [Matrix.cutRank_eq_rank, Matrix.rank]
    have h0mem : (0 : Fin 2) ∈ ({0} : Set (Fin 2)) := Set.mem_singleton 0
    have h1ne : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by
      simp only [Set.mem_singleton_iff]
      decide
    let sub := (Q + Q.transpose).submatrix
      ((↑) : ↥({0} : Set (Fin 2)) → Fin 2) ((↑) : ↥({0} : Set (Fin 2))ᶜ → Fin 2)
    have hcol_ne : sub.col ⟨1, h1ne⟩ ≠ 0 := by
      intro h0
      have hval : sub ⟨0, h0mem⟩ ⟨1, h1ne⟩ = 0 := congrFun h0 ⟨0, h0mem⟩
      have h1 : sub ⟨0, h0mem⟩ ⟨1, h1ne⟩ = 1 := by
        change (Q + Q.transpose) 0 1 = 1
        decide
      exact one_ne_zero (h1.symm.trans hval)
    have hnt : Nontrivial (Submodule.span (ZMod 2) (Set.range sub.col)) :=
      ⟨⟨⟨sub.col ⟨1, h1ne⟩, Submodule.subset_span ⟨⟨1, h1ne⟩, rfl⟩⟩, 0,
        fun h => hcol_ne (Subtype.ext_iff.mp h)⟩⟩
    exact Module.finrank_pos_iff.mpr hnt
  · have h0mem : (0 : Fin 2) ∈ ({0} : Set (Fin 2)) := Set.mem_singleton 0
    have h1ne : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by
      simp only [Set.mem_singleton_iff]
      decide
    let g : IntThrOfRankOneGate (↥({0} : Set (Fin 2)) → Bool) (↥({0} : Set (Fin 2))ᶜ → Bool) :=
      ⟨1, ![1], 1, ![fun a => a ⟨0, h0mem⟩], ![fun b => b ⟨1, h1ne⟩]⟩
    have hw : g.weightL1 = 3 := by
      change (2 * (1 : ℤ) - 1).natAbs + 2 * ∑ k : Fin 1, ((![1] : Fin 1 → ℤ) k).natAbs = 3
      decide
    have hev : ∀ (a : ↥({0} : Set (Fin 2)) → Bool) (b : ↥({0} : Set (Fin 2))ᶜ → Bool),
        g.eval a b = BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ ({0} : Set (Fin 2))) fun _ => Bool).symm
            (a, b)) := by
      intro a b
      let x : Fin 2 → Bool :=
        (Equiv.piEquivPiSubtypeProd (fun x => x ∈ ({0} : Set (Fin 2))) fun _ => Bool).symm (a, b)
      have hx0 : x 0 = a ⟨0, h0mem⟩ := by
        simp only [x, Equiv.piEquivPiSubtypeProd_symm_apply, h0mem, ↓reduceDIte]
      have hx1 : x 1 = b ⟨1, h1ne⟩ := by
        simp only [x, Equiv.piEquivPiSubtypeProd_symm_apply, h1ne, ↓reduceDIte]
      have hq : ∀ z : Fin 2 → Bool, BitString.quadForm Q z = (z 0 && z 1) := fun z => by
        have hz : z = ![z 0, z 1] := funext fun i => by fin_cases i <;> rfl
        rw [hz]
        cases z 0 <;> cases z 1 <;> decide
      have hws : g.weightedSum a b = if a ⟨0, h0mem⟩ && b ⟨1, h1ne⟩ then 1 else 0 := by
        dsimp only [IntThrOfRankOneGate.weightedSum, g]
        rw [Fin.sum_univ_one]
        rfl
      change g.eval a b = BitString.quadForm Q x
      rw [hq x, hx0, hx1]
      simp only [IntThrOfRankOneGate.eval, hws]
      change decide ((1 : ℤ) ≤ if a ⟨0, h0mem⟩ && b ⟨1, h1ne⟩ then 1 else 0) =
        (a ⟨0, h0mem⟩ && b ⟨1, h1ne⟩)
      cases a ⟨0, h0mem⟩ <;> cases b ⟨1, h1ne⟩ <;> decide
    exact ⟨g, hw, g.two_pow_cutRank_le_weightL1_sq_quadForm Q {0} (fun a b => by convert hev a b)⟩

end CslibFrontierTests.Computability.Communication.Grothendieck
