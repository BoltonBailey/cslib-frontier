/-
Copyright (c) 2026 Mayank Rathee, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SIS.MR07Asymptotic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for `CslibFrontier/Crypto/Computational/SIS/MR07Asymptotic.lean`

Non-vacuity and boundary checks across the `module` boundary:

1. **Positive non-vacuity (`mr07AjtaiParams`):** concrete parameter evaluation at `κ = 0, 1`,
   instantiation of `collisionResistantForOn_ajtaiWordHash_mr07AjtaiParams`,
   `SISEll2_of_worstCaseSIVPHard`, and `mr07GIVPReduction_solves_{givp,sivp}_frequently` at
   concrete `γ κ = n κ · (log (n κ + 2))²` (plus the `P₀` boundary `m 0 = 4, β 0 = 0 < √(m 0)`),
   and an explicit pigeonhole proof that every key `d = ⟨κ, A⟩` admits two distinct `m`-bit
   words with the same `ajtaiWordHash mr07AjtaiParams` digest (so collision resistance is
   non-vacuous).
2. **Negative witness (`not_worstCaseSIVPHard_dim_one`):** `¬ WorstCaseSIVPHard (fun _ => 1)
   (fun _ => 1)`, witnessed by the strict-PPT identity program `fun inp => pure inp.basisB`
   returning the input `1 × 1` integer basis directly as an exact `SIVP_1` solution.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.SISMR07Asymptotic

open Cslib Cslib.Crypto Cslib.Crypto.SIS Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra
open Cslib.Probability Cslib.ProbComp Turing.MultiTapeTM ComputableInPolyTime Filter ZLattice
open scoped BigOperators ENNReal NNReal _root_.Matrix GIVPInput

/-! ### 1. Positive Non-Vacuity: `mr07AjtaiParams` & Pigeonhole Collisions -/

private example :
    mr07AjtaiParams.n 0 = 1 ∧ mr07AjtaiParams.m 0 = 32 ∧
      mr07AjtaiParams.β 0 = 6 ∧ mr07AjtaiParams.q 0 = 512 := by
  have hsq : Nat.sqrt 32 = 5 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  simp only [mr07AjtaiParams, zero_add, Nat.clog_one_right, mul_one, Nat.reduceMul, hsq]
  decide

private example :
    mr07AjtaiParams.n 1 = 2 ∧ mr07AjtaiParams.m 1 = 96 ∧
      mr07AjtaiParams.β 1 = 10 ∧ mr07AjtaiParams.q 1 = 3072 := by
  have hclog2 : Nat.clog 2 2 = 1 :=
    le_antisymm (Nat.clog_le_of_le_pow (by decide)) (Nat.clog_pos (by decide) (by decide))
  have hsq : Nat.sqrt 96 = 9 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  simp only [mr07AjtaiParams, Nat.reduceAdd, hclog2, Nat.reduceMul, hsq]
  decide

private theorem mr07AjtaiParams_log_sq_omega (C : ℝ) :
    ∀ᶠ κ : ℕ in atTop,
      C * (mr07AjtaiParams.n κ : ℝ) * Real.log ((mr07AjtaiParams.n κ : ℝ) + 2) ≤
        (mr07AjtaiParams.n κ : ℝ) * (Real.log ((mr07AjtaiParams.n κ : ℝ) + 2)) ^ 2 := by
  have htend : Tendsto (fun κ : ℕ => Real.log (((κ + 1 : ℕ) : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds)
  filter_upwards [htend.eventually_ge_atTop C] with κ hκ
  have hlog_nn : 0 ≤ Real.log ((mr07AjtaiParams.n κ : ℝ) + 2) :=
    Real.log_nonneg (by dsimp only [mr07AjtaiParams]; cast_linarith)
  calc C * (mr07AjtaiParams.n κ : ℝ) * Real.log ((mr07AjtaiParams.n κ : ℝ) + 2)
      ≤ Real.log ((mr07AjtaiParams.n κ : ℝ) + 2) * (mr07AjtaiParams.n κ : ℝ) *
          Real.log ((mr07AjtaiParams.n κ : ℝ) + 2) := by
        have hκ' : C ≤ Real.log ((mr07AjtaiParams.n κ : ℝ) + 2) := hκ
        gcongr
    _ = (mr07AjtaiParams.n κ : ℝ) * (Real.log ((mr07AjtaiParams.n κ : ℝ) + 2)) ^ 2 := by ring

private theorem mr07AjtaiParams_sivp_omega_of {γ : ℕ → ℝ}
    (hγ : ∀ C : ℝ, ∀ᶠ κ : ℕ in atTop,
      C * (mr07AjtaiParams.n κ : ℝ) * Real.log ((mr07AjtaiParams.n κ : ℝ) + 2) ≤ γ κ) (C : ℝ) :
    ∀ᶠ κ : ℕ in atTop,
      C * Real.sqrt (Real.log ((κ : ℝ) + 2)) * (mr07AjtaiParams.β κ : ℝ) *
        Real.sqrt (mr07AjtaiParams.n κ) ≤ γ κ := by
  filter_upwards [hγ (18 * max C 0)] with κ hκ
  have hnn : 0 ≤ Real.sqrt (Real.log ((κ : ℝ) + 2)) * (mr07AjtaiParams.β κ : ℝ) *
      Real.sqrt (mr07AjtaiParams.n κ) := by positivity
  rw [show C * Real.sqrt (Real.log ((κ : ℝ) + 2)) * (mr07AjtaiParams.β κ : ℝ) *
      Real.sqrt (mr07AjtaiParams.n κ) = C * (Real.sqrt (Real.log ((κ : ℝ) + 2)) *
        (mr07AjtaiParams.β κ : ℝ) * Real.sqrt (mr07AjtaiParams.n κ)) by ring]
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) hnn).trans
    ((mul_le_mul_of_nonneg_left (mr07AjtaiParams_smoothing_bound κ) (le_max_right C 0)).trans
      (by simpa only [mul_assoc, mul_left_comm] using hκ))

/-- Positive instantiations: concrete `γ κ = n · (log (n + 2))²` discharges the `ω(n log n)`
approximation-factor hypothesis of `collisionResistantForOn_ajtaiWordHash_mr07AjtaiParams` and
`SISEll2_of_worstCaseSIVPHard`, yielding both `SISEll2 mr07AjtaiParams` and collision resistance
of `ajtaiWordHash mr07AjtaiParams` from worst-case `SIVP_{n log² n}`. -/
private example
    (hSIVP : WorstCaseSIVPHard mr07AjtaiParams.n
      fun κ => (mr07AjtaiParams.n κ : ℝ) * (Real.log ((mr07AjtaiParams.n κ : ℝ) + 2)) ^ 2) :
    SISEll2 mr07AjtaiParams ∧
      CollisionResistantForOn mr07AjtaiParams.encInput (ajtaiSetup mr07AjtaiParams)
        (ajtaiWordHash mr07AjtaiParams)
        (fun _ d s => s.length == mr07AjtaiParams.m d.secParam) := by
  refine ⟨SISEll2_of_worstCaseSIVPHard mr07ParamPolyTime_mr07AjtaiParams
    (Eventually.of_forall Nat.succ_pos) (Eventually.of_forall mr07AjtaiParams_hq_bound)
    (mr07AjtaiParams_sivp_omega_of mr07AjtaiParams_log_sq_omega) hSIVP, ?_⟩
  exact collisionResistantForOn_ajtaiWordHash_mr07AjtaiParams mr07AjtaiParams_log_sq_omega hSIVP

/-- Boundary witness: `collisionResistantForOn_ajtaiWordHash_of_worstCaseSIVPHard` and both
`mr07GIVPReduction_solves_{givp,sivp}_frequently` require neither `1 ≤ P.m` nor `1 ≤ P.β`
(and CR needs `√(P.m κ) ≤ P.β κ` only eventually); patching `κ = 0` to `m 0 = 4`, `β 0 = 0`
preserves Ajtai collision resistance and both worst-case reduction consequences. -/
private example {γ : ℕ → ℝ}
    (hγ : ∀ C : ℝ, ∀ᶠ κ : ℕ in atTop,
      C * (mr07AjtaiParams.n κ : ℝ) * Real.log ((mr07AjtaiParams.n κ : ℝ) + 2) ≤ γ κ)
    (hSIVP : WorstCaseSIVPHard mr07AjtaiParams.n γ)
    {F : ({ mr07AjtaiParams with
        m := fun κ => if κ = 0 then 4 else mr07AjtaiParams.m κ
        β := fun κ => if κ = 0 then 0 else mr07AjtaiParams.β κ } : SISParams).Solver}
    (hF : F.IsPPT)
    (hadv : ¬ Negligible fun κ => sisEll2Advantage (mr07AjtaiParams.q κ)
      ((if κ = 0 then 0 else mr07AjtaiParams.β κ : ℕ) : ℝ) (F κ)) :
    let P₀ : SISParams :=
      { mr07AjtaiParams with
        m := fun κ => if κ = 0 then 4 else mr07AjtaiParams.m κ
        β := fun κ => if κ = 0 then 0 else mr07AjtaiParams.β κ }
    CollisionResistantForOn P₀.encInput (ajtaiSetup P₀) (ajtaiWordHash P₀)
        (fun _ d s => s.length == P₀.m d.secParam) ∧
      (∃ c : ℕ, IsPPTOn GIVPInput.enc IntTable.enc (mr07GIVPReduction P₀ c F) ∧
        ∃ᶠ κ in atTop, ∀ (B : Matrix (Fin (P₀.n κ)) (Fin (P₀.n κ)) ℤ) (hB : B.det ≠ 0),
          1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) ≤
            ((ProbComp.eval (mr07GIVPReduction P₀ c F ⟨κ, RowTable.ofMatrix B⟩)).toOuterMeasure
              {T | ∃ S : Matrix (Fin (P₀.n κ)) (Fin (P₀.n κ)) ℤ, T = RowTable.ofMatrix S ∧
                GIVP.IsSolution
                  (fun L => ZLattice.smoothingParameter L (mr07Eps (P₀.m κ) (P₀.β κ) κ c))
                  (8 * (P₀.β κ : ℝ) * Real.sqrt (P₀.n κ))
                  (intLattice B) (intColCast B S hB)}).toReal) ∧
      (∃ c : ℕ, IsPPTOn GIVPInput.enc IntTable.enc (mr07GIVPReduction P₀ c F) ∧
        ∃ᶠ κ in atTop, ∀ (B : Matrix (Fin (P₀.n κ)) (Fin (P₀.n κ)) ℤ) (hB : B.det ≠ 0),
          1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) ≤
            ((ProbComp.eval (mr07GIVPReduction P₀ c F ⟨κ, RowTable.ofMatrix B⟩)).toOuterMeasure
              {T | ∃ S : Matrix (Fin (P₀.n κ)) (Fin (P₀.n κ)) ℤ, T = RowTable.ofMatrix S ∧
                SIVP.IsSolution (γ κ) (intLattice B) (intColCast B S hB)}).toReal) := by
  intro P₀
  have _ := mr07ParamPolyTime_mr07AjtaiParams.hm
  have _ := mr07ParamPolyTime_mr07AjtaiParams.hβ
  have hP₀ : MR07ParamPolyTime P₀ :=
    ⟨mr07ParamPolyTime_mr07AjtaiParams.hn, by dsimp only [P₀]; realize_ppt,
      by dsimp only [P₀]; realize_ppt, mr07ParamPolyTime_mr07AjtaiParams.hq⟩
  have hn₀ : ∀ᶠ κ in atTop, 1 ≤ P₀.n κ := Eventually.of_forall Nat.succ_pos
  have hq₀ : ∀ᶠ κ in atTop, 64 * (P₀.n κ) ^ 2 * P₀.m κ * (P₀.β κ) ^ 2 ≤ (P₀.q κ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with κ hκ
    simpa [P₀, Nat.ne_of_gt hκ] using mr07AjtaiParams_hq_bound κ
  have hγ₀ : ∀ C : ℝ, ∀ᶠ κ : ℕ in atTop,
      C * Real.sqrt (Real.log ((κ : ℝ) + 2)) * (P₀.β κ : ℝ) * Real.sqrt (P₀.n κ) ≤ γ κ := by
    intro C
    filter_upwards [mr07AjtaiParams_sivp_omega_of hγ C, eventually_ge_atTop 1] with κ hκ hκ1
    simpa [P₀, Nat.ne_of_gt hκ1] using hκ
  refine ⟨collisionResistantForOn_ajtaiWordHash_of_worstCaseSIVPHard hP₀ hn₀ hq₀ ?_ hγ₀ hSIVP,
    mr07GIVPReduction_solves_givp_frequently hP₀ hn₀ hq₀ hF hadv,
    mr07GIVPReduction_solves_sivp_frequently hP₀ hn₀ hq₀ hγ₀ hF hadv⟩
  filter_upwards [eventually_ge_atTop 1] with κ hκ
  simpa [P₀, Nat.ne_of_gt hκ] using mr07AjtaiParams_sqrt_m_le_β κ

/-- Explicit pigeonhole collision witness: because `q^n < 2^m` (`mr07AjtaiParams_compresses`),
every key `d = ⟨κ, A⟩` of `ajtaiWordHash mr07AjtaiParams` has two distinct `m`-bit words with the
same digest. -/
private theorem exists_ajtaiWordHash_collision_mr07AjtaiParams (κ : ℕ)
    (A : Matrix (Fin (mr07AjtaiParams.n κ)) (Fin (mr07AjtaiParams.m κ))
      (ZMod (mr07AjtaiParams.q κ))) :
    ∃ s₁ s₂ : List Bool,
      s₁.length = mr07AjtaiParams.m κ ∧ s₂.length = mr07AjtaiParams.m κ ∧
      s₁ ≠ s₂ ∧
      ajtaiWordHash mr07AjtaiParams ⟨κ, A⟩ s₁ = ajtaiWordHash mr07AjtaiParams ⟨κ, A⟩ s₂ := by
  have hcard :
      Fintype.card (Fin (mr07AjtaiParams.n κ) → ZMod (mr07AjtaiParams.q κ)) <
        Fintype.card (Fin (mr07AjtaiParams.m κ) → Bool) := by
    simpa [Fintype.card_fun, ZMod.card (mr07AjtaiParams.q κ), Fintype.card_fin,
      Fintype.card_bool] using mr07AjtaiParams_compresses κ
  obtain ⟨b₁, b₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun b : Fin (mr07AjtaiParams.m κ) → Bool =>
      ajtaiWordHash mr07AjtaiParams ⟨κ, A⟩ (List.ofFn b)) hcard
  exact ⟨List.ofFn b₁, List.ofFn b₂, List.length_ofFn, List.length_ofFn,
    fun h => hne (List.ofFn_injective h), heq⟩

/-! ### 2. Negative Witness: `WorstCaseSIVPHard` Fails in Dimension 1 -/

/-- Any full-rank `1 × 1` integer basis `B` is itself an exact `SIVP_1` solution on
`intLattice B`, since every nonzero lattice vector is a nonzero integer multiple of its column. -/
private theorem sivp_one_of_dim_one (B : Matrix (Fin 1) (Fin 1) ℤ) (hB : B.det ≠ 0) :
    SIVP.IsSolution 1 (intLattice B) (intColCast B B hB) := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have hli : LinearIndependent ℝ (intColCast B B hB) :=
    (linearIndependent_equiv (finCongr (finrank_intLattice hB))).mpr
      ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB)
  have hmem : ∀ i, intColCast B B hB i ∈ intLattice B := fun i =>
    Submodule.subset_span ⟨Fin.cast (finrank_intLattice hB) i, rfl⟩
  have hLne : intLattice B ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨intCol B 0, Submodule.subset_span ⟨0, rfl⟩,
      ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB).ne_zero 0⟩
  have hmin_ge : ‖intCol B 0‖ ≤ ZLattice.minimum (intLattice B) := by
    refine (ZLattice.le_minimum_iff hLne).mpr fun v hv hv0 => ?_
    have hv_span : v ∈ Submodule.span ℤ ({intCol B 0} : Set (EuclideanSpace ℝ (Fin 1))) := by
      have hrange : Set.range (intCol B) = {intCol B 0} := by
        ext x; simp [Fin.exists_fin_one, eq_comm]
      simpa [intLattice, hrange] using hv
    rw [Submodule.mem_span_singleton] at hv_span
    obtain ⟨k, rfl⟩ := hv_span
    have hk : k ≠ 0 := fun h => hv0 (by simp [h])
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
    cast_nlinarith [Int.one_le_abs hk, norm_nonneg (intCol B 0)]
  have hlam_ge :
      ‖intCol B 0‖ ≤
        ZLattice.successiveMinimum (intLattice B) (Module.finrank ℤ (intLattice B)) :=
    hmin_ge.trans (ZLattice.minimum_le_successiveMinimum (intLattice B) hLne
      (by rw [finrank_intLattice hB])
      (by rw [finrank_intLattice hB, finrank_euclideanSpace_fin]))
  refine ⟨hli, hmem, fun i => ?_⟩
  have hi : Fin.cast (finrank_intLattice hB) i = 0 := Subsingleton.elim _ _
  simp only [intColCast, Function.comp_apply, hi, one_mul]
  exact hlam_ge

/-- A subunit target fails the assumption even though no solver can meet it. -/
example : ¬ WorstCaseSIVPHard (fun _ => 1) (fun _ => 1 / 2) := by
  intro h
  obtain ⟨_, hbad⟩ := h.1.exists
  norm_num at hbad

/-- Negative witness: `WorstCaseSIVPHard` fails at dimension `n = 1` and factor `γ = 1`, witnessed
by the strict-PPT identity algorithm `fun inp => pure inp.basisB`. -/
private theorem not_worstCaseSIVPHard_dim_one :
    ¬ WorstCaseSIVPHard (fun _ => 1) (fun _ => 1) := by
  intro hHard
  have hPPT : IsPPTOn GIVPInput.enc IntTable.enc (fun inp : GIVPInput => pure inp.basisB) := by
    realize_ppt
  refine hHard.2 (fun inp => pure inp.basisB) hPPT (Frequently.of_forall fun κ B hB => ?_)
  have hmem :
      RowTable.ofMatrix B ∈
        {T | ∃ S : Matrix (Fin 1) (Fin 1) ℤ, T = RowTable.ofMatrix S ∧
          SIVP.IsSolution 1 (intLattice B) (intColCast B S hB)} :=
    ⟨B, rfl, sivp_one_of_dim_one B hB⟩
  rw [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, ite_eq_left hmem, ENNReal.toReal_one]
  norm_num

/-! ### 3. `IncGDDBasisInput.enc` & Asymptotic `IncGDD` Instantiation -/

private theorem test_incGDDBasisInput_enc_ne :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 1]
    IncGDDBasisInput.enc ⟨0, RowTable.ofMatrix B, RowTable.ofMatrix B, [0, 0], 1⟩ ≠
    IncGDDBasisInput.enc ⟨0, RowTable.ofMatrix Bᵀ, RowTable.ofMatrix B, [0, 0], 1⟩ := by
  intro B h
  have h01 := congrArg (fun x => x.basisB.entry 0 1) (IncGDDBasisInput.enc.injective h)
  rw [RowTable.entry_ofMatrix_of_lt B (by decide : 0 < 2) (by decide : 1 < 2),
    RowTable.entry_ofMatrix_of_lt Bᵀ (by decide : 0 < 2) (by decide : 1 < 2)] at h01
  revert h01
  decide

private theorem test_sisEll2_of_no_ppt_incGDDSolver_mr07AjtaiParams
    (hHard : ∀ A : IncGDDBasisInput → ProbComp (List ℤ),
      IsPPTOn IncGDDBasisInput.enc (encList encIntBin) A →
      ∀ d : ℕ, ∀ᶠ κ in atTop,
        ∃ (B S : Matrix (Fin (mr07AjtaiParams.n κ)) (Fin (mr07AjtaiParams.n κ)) ℤ)
          (hB : B.det ≠ 0),
          S.det ≠ 0 ∧ intLattice S ≤ intLattice B ∧
          ∃ (t : List ℚ) (rSq : ℚ), 0 < rSq ∧
            IncGDD.IsValidInstance
              (fun L => ZLattice.smoothingParameter L (((2 : ℝ≥0) ^ κ)⁻¹ : ℝ))
              ((mr07AjtaiParams.β κ : ℝ) * Real.sqrt (mr07AjtaiParams.n κ))
              (intLattice B) (intColCast B S hB) (Real.sqrt (rSq : ℝ)) ∧
            ((ProbComp.eval
              (A ⟨κ, RowTable.ofMatrix B, RowTable.ofMatrix S, t, rSq⟩)).toOuterMeasure
              {v | IncGDD.IsSolution 8 (intLattice B) (intColCast B S hB)
                (ratListToEuclidean (mr07AjtaiParams.n κ) t) (Real.sqrt (rSq : ℝ))
                (listToEuclidean (mr07AjtaiParams.n κ) v)}).toReal <
              1 / ((κ + 1 : ℝ) ^ d)) :
    SISEll2 mr07AjtaiParams := by
  refine sisEll2_of_no_ppt_incGDDSolver mr07ParamPolyTime_mr07AjtaiParams
    (Eventually.of_forall Nat.succ_pos) (g := 8) (by norm_num)
    (Eventually.of_forall fun κ => ?_) (Eventually.of_forall fun _ => by positivity)
    negligible_inv_two_pow hHard
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    show (8 : ℝ) ^ 2 = (64 : ℕ) by norm_num]
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    (Nat.cast_le (α := ℝ)).mpr (mr07AjtaiParams_hq_bound κ)

end CslibFrontierTests.Crypto.SISMR07Asymptotic
