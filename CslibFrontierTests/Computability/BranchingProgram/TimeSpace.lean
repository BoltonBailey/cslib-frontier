/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BranchingProgram.TimeSpace
import CslibFrontier.Computability.BranchingProgram.TimeSpaceBNS
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for general and oblivious (BNS) branching program time–space tradeoffs
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.BranchingProgram.TimeSpace

open Cslib.BranchingPrograms Matrix Cslib.ForMathlib.Matrix

/-- A 2-query branching program on `Fin 2 → Bool` has `evalTime = 2`, `RunsInTime 2`, and is
oblivious over horizon `2`. -/
theorem twoStep_evalTime_runsInTime_oblivious :
    let nodes : BranchingProgram.Nodes (Fin 2) Bool 4 :=
      .node (.node (.node (.node .empty (.sink false)) (.sink true))
        (.branch 1 (fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
        (.branch 0 (fun b => if b then ⟨2, by decide⟩ else ⟨0, by decide⟩))
    let P : BranchingProgram (Fin 2) Bool := { nodes := nodes, start := ⟨3, by decide⟩ }
    P.evalTime (fun _ => true) = 2 ∧ P.RunsInTime 2 ∧ P.IsOblivious 2 := by
  intro nodes P
  have hcanon (x : Fin 2 → Bool) : x = fun i => if i = 0 then x 0 else x 1 := by
    ext i; fin_cases i <;> rfl
  refine ⟨by decide, fun x => ?_, ?_⟩
  · rw [hcanon x]
    cases x 0 <;> cases x 1 <;> decide
  · refine ⟨fun t => if t.val = 0 then 0 else 1, fun x t ht i next hstep => ?_⟩
    rw [hcanon x] at hstep
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h0 | rfl
    · have : t = 0 := Nat.lt_one_iff.mp h0
      subst this
      cases hstep
      rfl
    · cases hx0 : x 0 <;> simp only [hx0] at hstep
      · cases hstep
      · cases hstep
        rfl

/-- Concrete `quadFormZMod` evaluation and `cauchyMatrix_blockRank_eq` for `p = 5`, `m = 2`. -/
theorem cauchyMatrix_5_2_check :
    let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    quadFormZMod (cauchyMatrix 5 2) ![1, 2] = false ∧
      (cauchyMatrix 5 2 + (cauchyMatrix 5 2)ᵀ).blockRank
        ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ZMod 5)⁻¹ = 1 := inv_one
    have h2 : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right rfl
    have h3 : (3 : ZMod 5)⁻¹ = 2 := inv_eq_of_mul_eq_one_right rfl
    simp only [quadFormZMod, cauchyMatrix, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      decide_eq_false_iff_not]
    norm_num [h1, h2, h3]
    intro h
    have hv : (21 : ZMod 5).val = (0 : ZMod 5).val := congrArg ZMod.val h
    change 1 = 0 at hv
    exact Nat.one_ne_zero hv
  · simpa using cauchyMatrix_blockRank_eq (p := 5) (m := 2) (s := 1) (by decide) (by decide)
      {0} {1} (by decide) (by decide)

/-- Applying `quadForm_sublinear_time_impossible` to `x₀ * x₁` over `ZMod 2` (`m = 2, s = 1`)
rules out `RunsInTime 0` for any `BranchingProgram (Fin 2) Bool` computing it. -/
theorem and_not_runsInTime_zero (P : BranchingProgram (Fin 2) Bool)
    (hP : ∀ x, P.eval x = Cslib.BitString.quadForm !![0, 1; 0, 0] x) :
    ¬ P.RunsInTime 0 := by
  refine quadForm_sublinear_time_impossible (m := 2) (s := 1) !![0, 1; 0, 0] (by decide)
    (fun A B hAB hA hB => ?_) P hP
  have hsum : A.card + B.card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hAB]
    exact (Finset.card_le_univ (A ∪ B)).trans (by decide)
  have hA1 : A.card = 1 := by omega
  have hB1 : B.card = 1 := by omega
  rcases Finset.card_eq_one.mp hA1 with ⟨a, rfl⟩
  rcases Finset.card_eq_one.mp hB1 with ⟨b, rfl⟩
  have hab : a ≠ b := Finset.disjoint_singleton.mp hAB
  have hr1 : ∀ {u v : Fin 2}, u ≠ v →
      (!![0, 1; 0, 0] + (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2))ᵀ).blockRank
        ({u} : Set (Fin 2)) ({v} : Set (Fin 2)) = 1 := by
    intro u v huv
    rw [Matrix.blockRank_eq_rank]
    have hsub : ((!![0, 1; 0, 0] +
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2))ᵀ).submatrix
        (Subtype.val : ({u} : Set (Fin 2)) → Fin 2)
        (Subtype.val : ({v} : Set (Fin 2)) → Fin 2)).reindex
        (Equiv.Set.singleton u) (Equiv.Set.singleton v) =
        (1 : Matrix Unit Unit (ZMod 2)) := by
      ext ⟨⟩ ⟨⟩
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
    rw [← Matrix.rank_reindex (Equiv.Set.singleton u) (Equiv.Set.singleton v), hsub,
      Matrix.rank_one]
    simp
  simpa using le_of_eq (hr1 hab).symm

/-- Concrete evaluation of `Cslib.ForMathlib.Matrix.zmodChar` at composite modulus `p = 4`
(`[NeZero 4]`): `zmodChar 4 1 = I`, `zmodChar 4 2 = -1`, and zero-divisor character orthogonality
at `c = 2`. -/
theorem zmodChar_four_check :
    zmodChar 4 1 = Complex.I ∧
      zmodChar 4 2 = -1 ∧
      ∑ a : ZMod 4, zmodChar 4 (a * 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zmodChar_eq_exp]
    conv_rhs => rw [← Complex.exp_pi_div_two_mul_I]
    congr 1
    rw [show (1 : ZMod 4).val = 1 from rfl]
    push_cast
    ring
  · rw [zmodChar_eq_exp, ← Complex.exp_pi_mul_I]
    congr 1
    rw [show (2 : ZMod 4).val = 2 from rfl]
    push_cast
    ring
  · rw [sum_zmodChar]
    exact ite_eq_right fun h => absurd h (by decide)

end CslibFrontierTests.Computability.BranchingProgram.TimeSpace

namespace CslibFrontierTests.Computability.BranchingProgram.TimeSpaceBNS

open Cslib.BranchingPrograms Cslib.Communication

/-- Concrete width-2, length-2 `ObliviousBP` computing XOR on `Fin 2 → Bool`, together with its
`BranchingProgram` size and semantic bridge checks. -/
theorem xor_obliviousBP_bridge_check :
    let P : ObliviousBP (Fin 2) Bool 2 2 :=
      { var := id
        step := fun _ b s => if b then ⟨(s.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ else s
        start := ⟨0, by decide⟩
        accept := fun s => s.val == 1 }
    P.eval ![false, false] = false ∧
      P.eval ![true, false] = true ∧
      P.eval ![true, true] = false ∧
      P.toBranchingProgram.size = 6 ∧
      ∀ x, P.toBranchingProgram.eval x = P.eval x := by
  intro P
  refine ⟨by decide, by decide, by decide, ?_, P.eval_toBranchingProgram⟩
  exact P.size_toBranchingProgram

/-- Concrete 2-instruction `MonoidProgram` computing XOR over `Function.End (Fin 2)` and its bridge
check via `ObliviousBP.ofMonoidProgram`. -/
theorem ofMonoidProgram_check :
    let flip : Function.End (Fin 2) := fun s => ⟨(s.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
    let M : MonoidProgram (Fin 2) Bool (Function.End (Fin 2)) :=
      FreeMonoid.of (Instruction.cond 0 flip 1) * FreeMonoid.of (Instruction.cond 1 flip 1)
    let P := ObliviousBP.ofMonoidProgram M (0 : Fin 2) (fun s => s.val == 1)
    P.eval ![false, false] = false ∧
      P.eval ![true, false] = true ∧
      P.eval ![true, true] = false ∧
      ∀ x, P.eval x = ((M.eval x (0 : Fin 2)).val == 1) := by
  intro flip M P
  refine ⟨?_, ?_, ?_, ObliviousBP.eval_ofMonoidProgram M 0 _⟩
  · rw [ObliviousBP.eval_ofMonoidProgram]
    decide
  · rw [ObliviousBP.eval_ofMonoidProgram]
    decide
  · rw [ObliviousBP.eval_ofMonoidProgram]
    decide

/-- Boundary and non-degeneracy checks for `labeledGIPSlice` and `labeledGIPLang_mem_P`:
small slices (`n = 4`) always reject, while `n = 50` embeds `2`-party `NOF.gip` on `1`-bit blocks
with both accepting and rejecting inputs. -/
theorem labeledGIPSlice_and_mem_P_check :
    (labeledGIPLang : Set (List Bool)) ∈ Cslib.Complexity.P Turing.MultiTapeTM.encBits ∧
      (∀ z : Cslib.BitString 4, labeledGIPSlice 4 z = false) ∧
      ∃ z₁ z₀ : Cslib.BitString 50,
        labeledGIPSlice 50 z₁ = true ∧ labeledGIPSlice 50 z₀ = false := by
  refine ⟨labeledGIPLang_mem_P, fun z => ?_, ?_⟩
  · have hbw : labeledGIPBitWidth 4 = 3 := by decide
    simp only [labeledGIPSlice, hbw]
    split_ifs with h
    · omega
    · rfl
  · let X : Fin 2 → Finset (Fin 50) := fun j => {⟨j.val, by omega⟩}
    let β (j : Fin 2) : Fin 1 ≃ X j :=
      { toFun := fun _ => ⟨⟨j.val, by omega⟩, Finset.mem_singleton_self _⟩
        invFun := fun _ => 0
        left_inv := fun r => Fin.ext (by omega)
        right_inv := fun a => Subtype.ext (Finset.mem_singleton.mp a.property).symm }
    have hdisj : Pairwise fun j₁ j₂ : Fin 2 => Disjoint (X j₁) (X j₂) := by
      intro j₁ j₂ hne
      simp only [X, Finset.disjoint_singleton]
      intro heq
      exact hne (Fin.ext (congrArg (Fin.val : Fin 50 → ℕ) heq))
    have hX_half : ∀ (j : Fin 2), ∀ i ∈ X j, i.val < 50 / 2 := by
      intro j i hi
      rw [Finset.mem_singleton.mp hi]
      dsimp only
      omega
    have hbw50 : labeledGIPBitWidth 50 = 6 := by decide
    obtain ⟨z, hz⟩ := exists_bg_labeledGIPSlice_eq_gip (k := 2) (n := 50) (m := 1)
      (by decide) X β hdisj hX_half (by decide) (by decide) (by decide) (by rw [hbw50]; decide)
    refine ⟨embedPartyBlocks X β z (fun _ _ => true),
      embedPartyBlocks X β z (fun _ _ => false), ?_, ?_⟩
    · rw [hz, NOF.gip_fin_two]
      decide
    · rw [hz, NOF.gip_fin_two]
      decide

/-- Non-vacuous concrete application of `bns_obliviousBP_timeSpace_tradeoff` at `n = 64, T = 16`:
no width-1 oblivious branching program of length `16` computes `labeledGIPSlice 64`. -/
theorem bns_obliviousBP_rules_out_width_one (P : ObliviousBP (Fin 64) Bool 1 16) :
    ¬ ∀ x : Cslib.BitString 64, P.eval x = labeledGIPSlice 64 x := by
  intro hP
  have h := bns_obliviousBP_timeSpace_tradeoff (by decide) P hP (by decide) (by decide)
  have hbw : labeledGIPBitWidth 64 = 7 := by decide
  simp only [hbw, Nat.clog_one_right, mul_zero] at h
  norm_num at h

/-- Non-vacuous concrete application of `bns_branchingProgram_timeSpace_tradeoff` at
`n = 64, T = 16`: no size-1 oblivious `BranchingProgram` of time `16` computes
`labeledGIPSlice 64`. -/
theorem bns_branchingProgram_rules_out_size_one (P : BranchingProgram (Fin 64) Bool)
    (hsize : P.size = 1) (hrun : P.RunsInTime 16) (hobl : P.IsOblivious 16) :
    ¬ ∀ x : Cslib.BitString 64, P.eval x = labeledGIPSlice 64 x := by
  intro hP
  have h := bns_branchingProgram_timeSpace_tradeoff P hrun hobl hP (by decide) (by decide)
  have hbw : labeledGIPBitWidth 64 = 7 := by decide
  simp only [hbw, hsize, Nat.clog_one_right, mul_zero] at h
  norm_num at h

/-- Non-vacuous concrete application of `bns_randomizedObliviousBP_timeSpace_tradeoff` at
`n = 2048, T = 512`: no width-1 fixed-schedule randomized oblivious BP of length `512` solves
`labeledGIPSlice 2048` with error at most `1 / 3`. -/
theorem bns_randomizedObliviousBP_rules_out_width_one
    (R : RandomizedObliviousBP (Fin 2048) Bool 1 512) :
    ¬ R.Solves (1 / 3) (labeledGIPSlice 2048) := by
  intro hR
  have h := bns_randomizedObliviousBP_timeSpace_tradeoff (by decide) R hR (by decide) (by decide)
  have hbw : labeledGIPBitWidth 2048 = 12 := by decide
  simp only [hbw, Nat.clog_one_right, mul_zero] at h
  norm_num at h

/-- Sharp header-fit threshold: at `n = 18` (`T = 0`), `8 * d ≤ n / 2` passes while
`2 * labeledGIPBitWidth 18 = 10 > 9 = 18 - 18 / 2` fails `hfit_bw`; at `n = 19`, both hold. -/
example :
    8 * max 1 (2 * 0 / (18 / 2)) ≤ 18 / 2 ∧
    ¬ (2 * labeledGIPBitWidth 18 ≤ 18 - 18 / 2) ∧
    8 * max 1 (2 * 0 / (19 / 2)) ≤ 19 / 2 ∧
    2 * labeledGIPBitWidth 19 ≤ 19 - 19 / 2 := by
  decide

end CslibFrontierTests.Computability.BranchingProgram.TimeSpaceBNS
