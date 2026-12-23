/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.FineGrained.RatesNativeEndpoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Probability.MajorityVote

/-!
# Fine-grained rates, exponents, and exponential-time hypotheses

Kernel-checked strict-`module` tests (using plain `import` and zero `native_decide`) exercising:

1. **Counting rates and `#k-SAT` (`CountingExponents`):** concrete `BruteForceCount.count`
   evaluations on empty, contradictory, satisfiable 3-CNF, and width-`4` formulas; `SharpKSAT`
   width guarding; `0 ≤ satExponent k ≤ sharpSatExponent k ≤ 1`; `SharpETH` / `SharpSETH`
   characterizations; clause-vs-variable counting sparsification transfers; and unconditional
   `sharpSatExponent_eq_zero`, `not_SharpETH`, `not_SharpSETH`.
2. **Single-machine `2 ^ o(μ)` vs. `∀ δ > 0` families (`SingleSubexp`):** `DeclaredCNF` and
   `SharpDeclaredKSAT` with unused declared variables and out-of-range variable guards; single
   machine quantifier characterizations; `ETH → SingleETH → SingleSharpETH` and
   `SharpETH → SingleSharpETH`; and unconditional `computableInSingleSubexpTime_SharpDeclaredKSAT`,
   `computableInSingleSubexpTime_SharpKSAT`, `decidableInSingleSubexpTime_KSAT`, `not_SingleETH`,
   `not_SingleSharpETH`.
3. **Randomized rates and error amplification (`Randomized`):** `ErrorModel` order and symmetry;
   concrete majority-vote moment bound `card_filter_card_filter_le_of_err_lt_half`; `PromiseBPP` /
   `PromiseRP` / `PromiseCoRP` bridges; rate-preserving threshold invariance across `(0, 1 / 2)`
   and `(0, 1)`; `0 ≤ rSatExponent k ≤ rpSatExponent k ≤ satExponent k`; `rETH` / `rSETH`; and
   unconditional `rpSatExponent_eq_zero`, `rSatExponent_eq_zero`, `not_rETH`, `not_rSETH`.
4. **Gap `k`-SAT and Gap-ETH (`GapETH`):** `MaxSATThresholdSearch.leafAccepts` concrete checks;
   imperfect-completeness `GapKSAT` yes/no witnesses and width-`0` `PromiseP` membership;
   `0 ≤ rGapSatExponent P ≤ gapSatExponent P ≤ 1` for arbitrary `(k, c, s)`; full conditional
   implication diamond `rGapETH → GapETH → ETH → SingleETH → SingleSharpETH` and
   `rGapETH → rETH → ETH → SharpETH → SingleSharpETH`; and unconditional `not_GapETH`,
   `not_rGapETH`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.FineGrainedRates

open Cslib Cslib.Complexity Cslib.Logic.PL Filter Topology Turing.MultiTapeTM

/-! ### 1. Concrete CNF formulas and kernel-checked `BruteForceCount` / `SharpKSAT` tests -/

/-- `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁)`: satisfied iff `x₁ = true` (`2` of the `4` assignments on `{0, 1}`). -/
private def phiTwo : CNF ℕ :=
  [[(0, true), (1, true)], [(0, false), (1, true)]]

/-- Single width-`4` clause `x₀ ∨ x₁ ∨ x₂ ∨ x₃` (`15` of `16` assignments satisfy it). -/
private def phiFour : CNF ℕ :=
  [[(0, true), (1, true), (2, true), (3, true)]]

/-- Unsatisfiable width-`1` formula `x₀ ∧ ¬x₀ ∧ x₀` (`x₀ = true` satisfies `2 / 3` of clauses). -/
private def phiTwoOfThree : CNF ℕ :=
  [[(0, true)], [(0, false)], [(0, true)]]

example : BruteForceCount.count ([] : CNF ℕ) = 1 := rfl
example : BruteForceCount.count ([[]] : CNF ℕ) = 0 := rfl
example : BruteForceCount.count phiTwo = 2 := by decide
example : BruteForceCount.count phiFour = 15 := by decide

-- `SharpKSAT` agrees with `modelCount` within width `k` and returns `0` outside width `k`.
example : SharpKSAT 3 phiTwo = 2 := by
  have hmc : phiTwo.modelCount = 2 := by
    rw [← BruteForceCount.count_eq_modelCount]
    decide
  rw [SharpKSAT_of_width (by decide), hmc]

example : SharpKSAT 3 phiFour = 0 ∧ SharpKSAT 4 phiFour = 15 := by
  refine ⟨SharpKSAT_of_not_width (by decide), ?_⟩
  have hmc : phiFour.modelCount = 15 := by
    rw [← BruteForceCount.count_eq_modelCount]
    decide
  rw [SharpKSAT_of_width (by decide), hmc]

/-! ### 2. `DeclaredCNF` and `SharpDeclaredKSAT` concrete tests -/

-- Declaring `4` variables for `phiTwo` (`2` occurring variables `{0, 1} ⊆ range 4`)
-- scales `modelCount = 2` by `2 ^ (4 - 2) = 4`, giving `8` satisfying assignments.
example : SharpDeclaredKSAT 3 { numVars := 4, formula := phiTwo } = 8 := by
  rw [SharpDeclaredKSAT_of_valid (by decide) (by decide)]
  have hmc : phiTwo.modelCount = 2 := by
    rw [← BruteForceCount.count_eq_modelCount]
    decide
  have hnv : phiTwo.numVars = 2 := by decide
  rw [hmc, hnv]
  rfl

-- Variable `1` lies outside `range 1`, so the guarded declared-variable counter returns `0`.
example : SharpDeclaredKSAT 3 { numVars := 1, formula := phiTwo } = 0 :=
  SharpDeclaredKSAT_of_not_valid (by decide)

/-! ### 3. `ErrorModel` order, symmetry, and concrete majority-vote tail bound -/

example : ErrorModel.rp.symm = ErrorModel.coRP ∧ ErrorModel.coRP.symm = ErrorModel.rp :=
  ⟨ErrorModel.symm_rp, ErrorModel.symm_coRP⟩

example :
    ErrorModel.deterministic ≤ ErrorModel.rp ∧
    ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num) ≤ ErrorModel.bounded :=
  ⟨ErrorModel.deterministic_le _, ErrorModel.oneSidedRP_le_twoSided le_rfl⟩

-- Concrete instance of `card_filter_card_filter_le_of_err_lt_half` on `Fin 4`:
-- when `3` of `4` seeds succeed (`ε = 1 / 4 < 1 / 2`), among the `4 ^ 4 = 256` 4-tuples of seeds,
-- at most `(4 * (1 / 4) * (3 / 4)) ^ 2 * 4 ^ 4 = 144` have `≤ 2` good coordinates.
example :
    let G : Finset (Fin 4) := {0, 1, 2}
    ((Finset.univ.filter fun ω : Fin 4 → Fin 4 =>
      (Finset.univ.filter fun i : Fin 4 => ω i ∈ G).card ≤ 2).card : ℝ) ≤ 144 := by
  intro G
  have hG : (1 - (1 / 4 : ℝ)) * (Fintype.card (Fin 4) : ℝ) ≤ (G.card : ℝ) := by
    have hcard : G.card = 3 := by decide
    simp only [hcard, Fintype.card_fin]
    norm_num
  have hbound := card_filter_card_filter_le_of_err_lt_half G
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) hG 2
  simpa only [Fintype.card_fin] using hbound.trans (by norm_num)

/-! ### 4. Imperfect-completeness `GapKSAT`, width-`0` `PromiseP`, and threshold leaves -/

-- On `phiTwoOfThree`, `bitsAssignment [0] 1` sets `x₀ := true` and satisfies `2` of `3` clauses.
example :
    MaxSATThresholdSearch.leafAccepts
      { formula := phiTwoOfThree, varsList := [0], cutoff := 2, index := 1 } = true ∧
    MaxSATThresholdSearch.leafAccepts
      { formula := phiTwoOfThree, varsList := [0], cutoff := 3, index := 1 } = false := by
  decide

private noncomputable def specImperfect : GapKSATSpec where
  width := 1
  completeness := 2 / 3
  soundness := 1 / 3
  soundness_nonneg := by norm_num
  soundness_lt_completeness := by norm_num
  completeness_le_one := by norm_num

-- `phiTwoOfThree` is unsatisfiable (`∉ KSAT 1`) yet is a YES-instance of `GapKSAT specImperfect`
-- (`completeness = 2 / 3`), while `[[]]` is a NO-instance (`soundness = 1 / 3`).
example : phiTwoOfThree ∈ (GapKSAT specImperfect).yes ∧ [[]] ∈ (GapKSAT specImperfect).no := by
  refine ⟨?_, ?_⟩
  · rw [mem_yes_GapKSAT]
    refine ⟨by decide, ?_⟩
    have hle := CNF.unsatVal_le phiTwoOfThree (fun _ => true)
    have hcnt : phiTwoOfThree.countUnsat (fun _ => true) = 1 := by decide
    have hlen : phiTwoOfThree.length = 3 := rfl
    rw [hcnt, hlen] at hle
    simp only [specImperfect]
    linarith
  · rw [mem_no_GapKSAT]
    refine ⟨by decide, ?_⟩
    simp only [specImperfect]
    refine le_trans (by norm_num : (1 : ℝ) - 1 / 3 ≤ 1) ((CNF.le_unsatVal_iff [[]]).mpr fun σ => ?_)
    have hcnt : CNF.countUnsat σ ([[]] : CNF ℕ) = 1 := rfl
    have hlen : ([[]] : CNF ℕ).length = 1 := rfl
    rw [hcnt, hlen]
    norm_num

-- Width-`0` `GapKSAT` with imperfect completeness `(0, 3 / 4, 1 / 4)` lies in `PromiseP encCNF`.
example :
    let P0 : GapKSATSpec :=
      { width := 0
        completeness := 3 / 4
        soundness := 1 / 4
        soundness_nonneg := by norm_num
        soundness_lt_completeness := by norm_num
        completeness_le_one := by norm_num }
    GapKSAT P0 ∈ PromiseP encCNF ∧ gapSatExponent P0 = 0 :=
  ⟨GapKSAT_zero_mem_PromiseP rfl, gapSatExponent_zero_eq_zero rfl⟩

/-! ### 5. Rate inequalities, threshold invariance, hierarchy diamond, and native refutations -/

-- Complete exponent ordering for every clause width `k` and perfect-completeness soundness `s`:
-- `0 ≤ rGapSatExponent ≤ rSatExponent ≤ rpSatExponent ≤ satExponent ≤ sharpSatExponent ≤ 1`,
-- and `0 ≤ rGapSatExponent P ≤ gapSatExponent P ≤ 1` for every `P : GapKSATSpec`.
example (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 ≤ rGapSatExponent (GapKSATSpec.perfect k s hs0 hs1) ∧
    rGapSatExponent (GapKSATSpec.perfect k s hs0 hs1) ≤ rSatExponent k ∧
    rSatExponent k ≤ rpSatExponent k ∧
    rpSatExponent k ≤ satExponent k ∧
    satExponent k ≤ sharpSatExponent k ∧
    sharpSatExponent k ≤ 1 :=
  ⟨rGapSatExponent_nonneg _,
    rGapSatExponent_perfect_le_rSatExponent k hs0 hs1,
    rSatExponent_le_rpSatExponent k,
    rpSatExponent_le_satExponent k,
    satExponent_le_sharpSatExponent k,
    sharpSatExponent_le_one k⟩

example (P : GapKSATSpec) (D : ℕ) :
    0 ≤ sparseRGapSatExponent P D ∧
    sparseRGapSatExponent P D ≤ sparseGapSatExponent P D ∧
    sparseGapSatExponent P D ≤ gapSatExponent P ∧
    0 ≤ rGapSatExponent P ∧ rGapSatExponent P ≤ gapSatExponent P ∧ gapSatExponent P ≤ 1 :=
  ⟨rateExponent_nonneg _, sparseRGapSatExponent_le_sparseGapSatExponent P D,
    sparseGapSatExponent_le_gapSatExponent P D,
    rGapSatExponent_nonneg P, rGapSatExponent_le_gapSatExponent P, gapSatExponent_le_one P⟩

-- Sparse simple Gap 3-SAT boundary checks: `phiTwo` is duplicate-free with `2 ≤ 1 * 2` clauses,
-- violates density `D = 0`, and `phiTwoOfThree` (duplicate `[(0, true)]`) is excluded for all `D`.
example : phiTwo ∈ (GapThreeSATSparse (1 / 2) 1).yes := by
  have hsat : phiTwo.Satisfiable :=
    ⟨fun _ => true, by decide⟩
  have hyes : phiTwo ∈ (GapThreeSAT (1 / 2)).yes := by
    change phiTwo ∈ (GapKSAT (GapKSATSpec.perfectThree (1 / 2) (by norm_num) (by norm_num))).yes
    rw [yes_GapKSAT_perfect]
    exact ⟨by decide, hsat⟩
  exact (PromiseProblem.yes_restrict _ _).symm ▸ ⟨hyes, by decide, by decide⟩

example : phiTwo ∉ (GapThreeSATSparse (1 / 2) 0).yes := by
  intro h
  have hmem : phiTwo.Nodup ∧ phiTwo.length ≤ 0 * phiTwo.numVars :=
    (PromiseProblem.yes_restrict _ _ ▸ h).2
  exact absurd hmem.2 (by decide)

example (D : ℕ) :
    phiTwoOfThree ∉ (GapThreeSATSparse (3 / 4) D).yes ∧
      phiTwoOfThree ∉ (GapThreeSATSparse (3 / 4) D).no :=
  ⟨fun h => absurd (PromiseProblem.yes_restrict _ _ ▸ h).2.1 (by decide),
    fun h => absurd (PromiseProblem.no_restrict _ _ ▸ h).2.1 (by decide)⟩

-- Non-vacuity of `.no`: `[[(0, true)], [(0, false)]]` is a duplicate-free 3-CNF with 1 variable,
-- 2 clauses (`≤ 2 * 1`), and `unsatVal = 1 / 2`.
example : ([[(0, true)], [(0, false)]] : CNF ℕ) ∈ (GapThreeSATSparse (1 / 2) 2).no := by
  have hno : ([[(0, true)], [(0, false)]] : CNF ℕ) ∈ (GapThreeSAT (1 / 2)).no := by
    change _ ∈ (GapKSAT (GapKSATSpec.perfectThree (1 / 2) (by norm_num) (by norm_num))).no
    rw [mem_no_GapKSAT]
    refine ⟨by decide, ?_⟩
    have hunsat : ∀ σ : ℕ → Bool,
        1 ≤ CNF.countUnsat σ ([[(0, true)], [(0, false)]] : CNF ℕ) := by
      intro σ
      cases hσ : σ 0 <;> simp [CNF.countUnsat, Clause.eval, Literal.eval, hσ]
    rw [CNF.unsatVal]
    simp only [GapKSATSpec.perfectThree, GapKSATSpec.perfect, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.cast_ofNat]
    refine le_csInf ⟨_, fun _ => false, rfl⟩ ?_
    rintro _ ⟨σ, rfl⟩
    dsimp only
    have h1 : (1 : ℝ) ≤ (CNF.countUnsat σ ([[(0, true)], [(0, false)]] : CNF ℕ) : ℝ) := by
      exact_mod_cast hunsat σ
    linarith
  exact (PromiseProblem.no_restrict _ _).symm ▸ ⟨hno, by decide, by decide⟩

-- Threshold invariance of `rSatExponent`, `rpSatExponent`, `rGapSatExponent`, and `rGapETH`.
example (k : ℕ) (P : GapKSATSpec) :
    rSatExponent k = rateExponent (SolvesWithErrorInExpTime (.ofSet (KSAT k)) encCNF
        (ErrorModel.twoSided (1 / 10) (by norm_num) (by norm_num)) CNF.numVars) ∧
    rpSatExponent k = rateExponent (SolvesWithErrorInExpTime (.ofSet (KSAT k)) encCNF
        (ErrorModel.oneSidedRP (9 / 10) (by norm_num) (by norm_num)) CNF.numVars) ∧
    rGapSatExponent P = rateExponent (SolvesWithErrorInExpTime (GapKSAT P) encCNF
        (ErrorModel.twoSided (1 / 10) (by norm_num) (by norm_num)) CNF.numVars) :=
  ⟨rSatExponent_eq_rateExponent_twoSided k (by norm_num) (by norm_num),
    rpSatExponent_eq_rateExponent_oneSidedRP k (by norm_num) (by norm_num),
    rGapSatExponent_eq_rateExponent_twoSided P (by norm_num) (by norm_num)⟩

-- Single-machine quantifier characterizations and positive implication chains from `rGapETH`.
example :
    (rGapETH → GapETH) ∧
    (rGapETH → rETH) ∧
    (GapETH → ETH) ∧
    (rETH → ETH) ∧
    (rSETH → SETH) ∧
    (SETH → ETH) ∧
    (ETH → SharpETH) ∧
    (SETH → SharpSETH) ∧
    (ETH → SingleETH) ∧
    (SharpETH → SingleSharpETH) ∧
    (SingleETH → SingleSharpETH) ∧
    (rGapETH → SingleSharpETH) ∧
    (rSETH → SingleSharpETH) :=
  ⟨rGapETH.gapETH, rGapETH.rETH, GapETH.eth, rETH.eth, rSETH.seth, SETH.eth, ETH.sharpETH,
    SETH.sharpSETH, ETH.singleETH, SharpETH.singleSharpETH, SingleETH.singleSharpETH,
    fun h => h.gapETH.eth.singleETH.singleSharpETH,
    fun h => h.seth.eth.singleETH.singleSharpETH⟩

-- Positive-`δ` infima, finite-prefix `iSup` characterizations, and unrestricted vs. fixed-width
-- `SAT`.
example (k : ℕ) (P : GapKSATSpec) :
    satExponent k = sInf {δ | 0 < δ ∧ DecidableInExpTime (KSAT k) encCNF CNF.numVars δ} ∧
    sharpSatExponent k =
      sInf {δ | 0 < δ ∧ ComputableInExpTime (SharpKSAT k) encCNF encNat CNF.numVars δ} ∧
    rSatExponent k = sInf {δ | 0 < δ ∧
      SolvesWithErrorInExpTime (.ofSet (KSAT k)) encCNF ErrorModel.bounded CNF.numVars δ} ∧
    gapSatExponent P =
      sInf {δ | 0 < δ ∧ SolvesPromiseInExpTime (GapKSAT P) encCNF CNF.numVars δ} ∧
    (SETH ↔ (⨆ m : {m : ℕ // 3 ≤ m}, satExponent m.val) = 1) ∧
    (SharpSETH ↔ (⨆ m : {m : ℕ // 3 ≤ m}, sharpSatExponent m.val) = 1) ∧
    (rSETH ↔ (⨆ m : {m : ℕ // 3 ≤ m}, rSatExponent m.val) = 1) ∧
    (⨆ m : ℕ, satExponent m) ≤ unrestrictedSatExponent :=
  ⟨rateExponent_eq_sInf_pos (fun _ _ hle h => h.mono hle) (KSAT_decidableInExpTime_one k),
    rateExponent_eq_sInf_pos (fun _ _ hle h => h.mono hle) (SharpKSAT_computableInExpTime_one k),
    rateExponent_eq_sInf_pos (fun _ _ hle h => h.mono hle)
      (KSAT_solvesWithErrorInExpTime_one k _),
    rateExponent_eq_sInf_pos (fun _ _ hle h => h.mono hle) (GapKSAT_solvesPromiseInExpTime_one P),
    SETH_iff_iSup_ge_three_eq_one,
    SharpSETH_iff_iSup_ge_three_eq_one, rSETH_iff_iSup_ge_three_eq_one,
    iSup_satExponent_le_unrestrictedSatExponent⟩

-- Effectively uniform rate-family converse (`DecidableInSingleSubexpTime.of_uniformFamily`) with
-- genuinely super-polynomial precision overhead `g m = 2 ^ m` and subexponential schedule
-- `sched = Nat.sqrt` (`s₀ n = √n =o[atTop] id`), plus a doubly-exponential overhead witness
-- `g m = 2 ^ (2 ^ m)` under `sched a = Nat.log 2 (Nat.log 2 a)`.
example : DecidableInSingleSubexpTime (Set.univ : Set ℕ) encUnary id := by
  have hdec : ComputableInOWithOutput (fun _ : PrecisionInput ℕ => true)
      (PrecisionInput.encoding encUnary) encBool
      (fun x => (PrecisionInput.encoding encUnary x).length)
      (fun x => (PrecisionInput.encoding encUnary x).length) := .const true
  have hsqrt_o : (fun n : ℕ => Real.sqrt (n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    refine Filter.eventually_atTop.2 ⟨⌈1 / ε ^ 2⌉₊, fun n hn => ?_⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.sqrt_le_left (by positivity), mul_pow]
    have h1 : 1 / ε ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    have h2 : 1 ≤ ε ^ 2 * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
      rwa [mul_div_cancel₀ _ (sq_pos_of_pos hε).ne'] at this
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine DecidableInSingleSubexpTime.of_uniformFamily hdec (fun _ _ => by simp)
    (g := fun m => (2 : ℝ) ^ m) (e := 1) (fun m a => ?_) ComputableInPolyTime.unary_sqrt
    (fun M => ⟨M ^ 2, fun a ha => Nat.le_sqrt.2 (by simpa [sq] using ha)⟩)
    (s₀ := fun n => Real.sqrt n) (c := 1) (d := 0) hsqrt_o (fun a => ?_)
  · have hlen : (PrecisionInput.encoding encUnary { precision := m, input := a }).length =
        2 * m + a + 1 := by
      change (encProd encUnary encUnary (m, a)).length = 2 * m + a + 1
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega
    have hL : (encUnary a).length = a := by simp
    rw [hlen, hL, pow_one]
    dsimp only [id]
    have h2m : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m))
    have hX1 : (1 : ℝ) ≤ 2 ^ ((a : ℝ) / (m + 1)) := Real.one_le_rpow (by norm_num) (by positivity)
    have h1 : (2 : ℝ) ^ m * ((a : ℝ) + 1) ≤ (2 : ℝ) ^ m * (2 ^ ((a : ℝ) / (m + 1)) * (a + 1)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hX1) (by positivity)
    have h2 : ((2 * m + a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * ((a : ℝ) + 1) + (2 : ℝ) ^ m := by
      push_cast
      nlinarith [h2m, (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    linarith
  · have hsq_le : (Nat.sqrt a : ℝ) ≤ Real.sqrt (a : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_pow, sq]
      exact_mod_cast Nat.sqrt_le a
    have hpow_le : (2 : ℝ) ^ (Nat.sqrt a) ≤ (2 : ℝ) ^ Real.sqrt (a : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsq_le
    simp only [id, pow_zero, mul_one, Nat.cast_one, one_mul]
    linarith

-- Doubly-exponential precision overhead witness (`g m = 2 ^ (2 ^ m)`) via `sched = log₂ ∘ log₂`.
example : DecidableInSingleSubexpTime (Set.univ : Set ℕ) encUnary id := by
  have hdec : ComputableInOWithOutput (fun _ : PrecisionInput ℕ => true)
      (PrecisionInput.encoding encUnary) encBool
      (fun x => (PrecisionInput.encoding encUnary x).length)
      (fun x => (PrecisionInput.encoding encUnary x).length) := .const true
  have hsched : ComputableInPolyTime (fun a => Nat.log 2 (Nat.log 2 a)) encUnary encUnary :=
    ComputableInPolyTime.unary_log_two.comp ComputableInPolyTime.unary_log_two
  refine DecidableInSingleSubexpTime.of_uniformFamily hdec (fun _ _ => by simp)
    (g := fun m => (2 : ℝ) ^ (2 ^ m)) (e := 1) (fun m a => ?_) hsched
    (fun M => ⟨2 ^ (2 ^ M), fun a ha =>
      Nat.le_log_of_pow_le one_lt_two (Nat.le_log_of_pow_le one_lt_two ha)⟩)
    (s₀ := 0) (c := 2) (d := 1) (Asymptotics.isLittleO_zero _ _) (fun a => ?_)
  · have hlen : (PrecisionInput.encoding encUnary { precision := m, input := a }).length =
        2 * m + a + 1 := by
      change (encProd encUnary encUnary (m, a)).length = 2 * m + a + 1
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega
    have hL : (encUnary a).length = a := by simp
    rw [hlen, hL, pow_one]
    dsimp only [id]
    have h22m : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (2 ^ m) := by
      exact_mod_cast (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self)
    have hX1 : (1 : ℝ) ≤ 2 ^ ((a : ℝ) / (m + 1)) := Real.one_le_rpow (by norm_num) (by positivity)
    have h1 : (2 : ℝ) ^ (2 ^ m) * ((a : ℝ) + 1) ≤
        (2 : ℝ) ^ (2 ^ m) * (2 ^ ((a : ℝ) / (m + 1)) * (a + 1)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hX1) (by positivity)
    have h2 : ((2 * m + a + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (2 ^ m) * ((a : ℝ) + 1) + (2 : ℝ) ^ (2 ^ m) := by
      push_cast
      nlinarith [h22m, (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    linarith
  · have h1 : 2 ^ Nat.log 2 (Nat.log 2 a) ≤ Nat.log 2 a + 1 := by
      rcases eq_or_ne (Nat.log 2 a) 0 with h0 | hne
      · simp [h0]
      · exact (Nat.pow_log_le_self 2 hne).trans (Nat.le_succ _)
    have h2 : 2 ^ (2 ^ Nat.log 2 (Nat.log 2 a)) ≤ 2 * (a + 1) := by
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h1
      rw [pow_succ'] at hle
      rcases eq_or_ne a 0 with rfl | hne
      · simp at hle ⊢
      · exact hle.trans (Nat.mul_le_mul_left 2 ((Nat.pow_log_le_self 2 hne).trans (Nat.le_succ _)))
    have hL : (encUnary a).length = a := by simp
    simp only [Pi.zero_apply, Real.rpow_zero, one_mul, hL, pow_one, Nat.cast_ofNat]
    have h2R : ((2 : ℝ) ^ (2 ^ Nat.log 2 (Nat.log 2 a))) ≤ 2 * ((a : ℝ) + 1) := by
      exact_mod_cast h2
    linarith

-- Boundary check: an all-`m` uniform polynomial precision overhead `(m + 1) ^ d` on `encBits` with
-- `μ = List.length` collapses every such language directly into `P encBits` (at `m = a.length`).
example {A : Set (List Bool)} {decideAt : PrecisionInput (List Bool) → Bool}
    {T S : PrecisionInput (List Bool) → ℕ}
    (hdec : ComputableInOWithOutput decideAt (PrecisionInput.encoding encBits) encBool T S)
    (hcorrect : ∀ m a, a ∈ A ↔ decideAt { precision := m, input := a } = true)
    {c d e : ℕ}
    (htime : ∀ m a,
      (T { precision := m, input := a } : ℝ) ≤
        c * ((m + 1 : ℝ) ^ d * (2 ^ ((a.length : ℝ) / (m + 1)) * ((encBits a).length + 1) ^ e)) +
          c) :
    A ∈ P encBits := by
  have hmk : ComputableInPolyTime (fun a : List Bool => PrecisionInput.mk a.length a) encBits
      (PrecisionInput.encoding encBits) :=
    .of_enc_eq (ComputableInPolyTime.length_bits.prod .id') fun _ => rfl
  obtain ⟨dp, _, hmk_deg⟩ := hmk.exists_degree
  have hcomp := hdec.comp hmk_deg.inO
  obtain ⟨c0, hts, _⟩ := hcomp
  refine mem_P_of_decidableInTimeAndSpace
    (t := fun n => c0 * (1 + 2 * c + c + 1) * (n + 1) ^ (dp + d + e))
    (.of_forall_le _ _ fun _ => le_rfl)
    (decidableInTimeAndSpace_iff.mpr ⟨_, hts.mono (fun a => ?_) (fun _ => le_rfl),
      fun a => hcorrect a.length a⟩)
  have hT := htime a.length a
  have hdiv : (a.length : ℝ) / ((a.length : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  have h2le : (2 : ℝ) ^ ((a.length : ℝ) / ((a.length : ℝ) + 1)) ≤ 2 := by
    calc (2 : ℝ) ^ ((a.length : ℝ) / ((a.length : ℝ) + 1)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
      _ = 2 := Real.rpow_one 2
  have hL : (encBits a).length = a.length := by simp
  set L1 : ℝ := (a.length : ℝ) + 1
  have hL1 : 1 ≤ L1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hprod : L1 ^ d * (2 ^ ((a.length : ℝ) / L1) * L1 ^ e) ≤ 2 * L1 ^ (dp + d + e) := by
    have hpow : L1 ^ d * L1 ^ e ≤ L1 ^ (dp + d + e) :=
      (pow_add L1 d e).symm.trans_le (pow_le_pow_right₀ hL1 (by omega))
    calc L1 ^ d * (2 ^ ((a.length : ℝ) / L1) * L1 ^ e)
        = 2 ^ ((a.length : ℝ) / L1) * (L1 ^ d * L1 ^ e) := by ring
      _ ≤ 2 * L1 ^ (dp + d + e) := by gcongr
  have hT_bound : (T { precision := a.length, input := a } : ℝ) ≤
      (2 * c + c : ℝ) * L1 ^ (dp + d + e) := by
    have hc_prod := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    have hc1 : (c : ℝ) ≤ (c : ℝ) * L1 ^ (dp + d + e) :=
      le_mul_of_one_le_right (Nat.cast_nonneg c) (one_le_pow₀ hL1)
    rw [hL] at hT
    dsimp only [L1] at hT hc_prod hc1 ⊢
    linarith
  have hdp_le : L1 ^ dp ≤ L1 ^ (dp + d + e) := pow_le_pow_right₀ hL1 (by omega)
  have h1_le : (1 : ℝ) ≤ L1 ^ (dp + d + e) := one_le_pow₀ hL1
  have hfinal : ((c0 * ((a.length + 1) ^ dp + T { precision := a.length, input := a } + 1) :
      ℕ) : ℝ) ≤ ((c0 * (1 + 2 * c + c + 1) * (a.length + 1) ^ (dp + d + e) : ℕ) : ℝ) := by
    have hsum : L1 ^ dp + (T { precision := a.length, input := a } : ℝ) + 1 ≤
        (1 + 2 * c + c + 1 : ℝ) * L1 ^ (dp + d + e) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg c0 : (0 : ℝ) ≤ c0)
    dsimp only [L1] at hmul
    push_cast
    linarith
  dsimp only
  rw [hL]
  exact Nat.cast_le (α := ℝ).1 hfinal

-- Clause-vs-variable counting sparsification equivalence for `SharpETH` and `SETH`-style limits.
example :
    (SharpETH ↔ ¬ComputableInSubexpTime (SharpKSAT 3) encCNF encNat List.length) ∧
    (SharpSETH ↔ Tendsto sharpSatExponent atTop (𝓝 1)) ∧
    (rSETH ↔ Tendsto rSatExponent atTop (𝓝 1)) :=
  ⟨SharpETH_iff_not_computableInSubexpTime_length, SharpSETH_iff_tendsto, rSETH_iff_tendsto⟩

-- Unconditional native single-machine bounds, zero exponents, and refuted hypotheses.
example (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ComputableInSingleSubexpTime (SharpDeclaredKSAT k) encDeclaredCNF encNat
      DeclaredCNF.numVars ∧
    ComputableInSingleSubexpTime (SharpKSAT k) encCNF encNat CNF.numVars ∧
    DecidableInSingleSubexpTime (KSAT k) encCNF CNF.numVars ∧
    sharpSatExponent k = 0 ∧
    rpSatExponent k = 0 ∧
    rSatExponent k = 0 ∧
    gapSatExponent (GapKSATSpec.perfect k s hs0 hs1) = 0 ∧
    rGapSatExponent (GapKSATSpec.perfect k s hs0 hs1) = 0 ∧
    ¬SharpETH ∧ ¬SharpSETH ∧ ¬SingleETH ∧ ¬SingleSharpETH ∧
    ¬rETH ∧ ¬rSETH ∧ ¬GapETH ∧ ¬rGapETH :=
  ⟨computableInSingleSubexpTime_SharpDeclaredKSAT k,
    computableInSingleSubexpTime_SharpKSAT k,
    decidableInSingleSubexpTime_KSAT k,
    sharpSatExponent_eq_zero k,
    rpSatExponent_eq_zero k,
    rSatExponent_eq_zero k,
    gapSatExponent_perfect_eq_zero k hs0 hs1,
    rGapSatExponent_perfect_eq_zero k hs0 hs1,
    not_SharpETH, not_SharpSETH, not_SingleETH, not_SingleSharpETH,
    not_rETH, not_rSETH, not_GapETH, not_rGapETH⟩

end CslibFrontierTests.FineGrainedRates
