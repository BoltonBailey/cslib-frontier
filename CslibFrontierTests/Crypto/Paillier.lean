/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Cslib contributors
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.CompositeResiduosity.Concrete
import CslibFrontier.Crypto.Computational.Paillier.Concrete
import CslibFrontier.Crypto.Computational.Paillier.Statistical
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Paillier Encryption

Consolidates concrete witnesses for `Paillier`, `Paillier.Finite`, `Paillier.ModulusGeneration`,
`Paillier.Statistical`, and `Paillier.Concrete`:
1. [KatzLindell2020] Example 15.12 (`N = 187`), homomorphic addition modulo `143`, and message
   range boundaries (`validMessages` at `142` vs `143`).
2. Balanced-modulus predicate boundaries (`isBalancedModulusPair`) and small-`n` fallback.
3. Statistical homomorphism bound (`5 / 8` at `N = 143, n = 4`) and a concrete negative witness
   showing exact fixed-ciphertext rerandomization fails at `N = 35, n = 0` (`23 / 64` vs `1 / 32`).
4. Concrete finite-control IND-CPA non-vacuous native regime (`n ≥ 12`), exact `advantage = 1`
   breaks on fixed `d143` and `nativeKeyGen` (`n = 0, 2`), `factorToDCR` `WithinDCRControl`
   break, and hoisted-overhead (`1 ≤ c ∧ 1 ≤ d`) parameter-independent and capped-budget positive
   and negative witnesses.
5. Canonical unit ciphertext and secret-key framing validation (`validCiphertext`, `decryptNat`,
   `decrypt`, and `addCiphertexts` positive round-trip and negative non-unit, out-of-range,
   non-canonical padding, and malformed-key rejection witnesses).
-/

namespace CslibFrontierTests.Crypto.Paillier

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Paillier BalancedModulus
open Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-! ### 1. Concrete arithmetic, homomorphism, and message-range boundaries -/

example :
    ciphertext 187 175 83 = 23911 ∧
    unitOrOne 187 83 = 83 ∧
    decryptNat 187 160 23911 = some 175 ∧
    decryptNat 143 120 (ciphertext 143 5 2 * ciphertext 143 7 3 % 143 ^ 2) = some 12 ∧
    decryptNat 143 120 (ciphertext 143 100 2 * ciphertext 143 50 3 % 143 ^ 2) = some 7 ∧
    isBalancedModulusPair 5 7 = true ∧
    isBalancedModulusPair 5 5 = false ∧
    isBalancedModulusPair 2 3 = false ∧
    isBalancedModulusPair 5 11 = false ∧
    balancedFallback.fst * balancedFallback.snd = 35 := by
  decide

example : validMessages 0 (encNat 143) 5 142 = true ∧
    validMessages 0 (encNat 143) 5 143 = false := by
  simp only [validMessages, ofBits_encNat]
  decide

example : ProbComp.eval (genBalancedModulus 0) = PMF.pure balancedFallback ∧
    ProbComp.eval (genBalancedModulus 2) = PMF.pure balancedFallback :=
  ⟨eval_genBalancedModulus_lt_three (by decide), eval_genBalancedModulus_lt_three (by decide)⟩

example :
    ProbComp.eval (do
        let c₁ ← paillierEncrypt 143 100
        let c₂ ← paillierEncrypt 143 50
        return c₁ * c₂) =
      ProbComp.eval (paillierEncrypt 143 7) := by
  rw [eval_paillierEncrypt_mul_paillierEncrypt, show (100 + 50 : ZMod 143) = 7 by decide]

/-! ### 2. Statistical homomorphism and exact rerandomization counterexample -/

private def d143 : Desc :=
  ⟨(11, 13), ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by decide⟩⟩

example :
    CloseTo
      ((ProbComp.eval (do
        let ct₁ ← encrypt 4 (encNat 143) 100
        let ct₂ ← encrypt 4 (encNat 143) 50
        return addCiphertexts (encNat 143) ct₁ ct₂)).map (fun ct => ofBits ct % 7))
      ((ProbComp.eval (encrypt 4 (encNat 143) 150)).map (fun ct => ofBits ct % 7)) (5 / 8) := by
  have h := (closeTo_addCiphertexts d143 4 100 50 ⟨by decide, by decide⟩).map
    (fun ct => ofBits ct % 7)
  have herror : (10 : ℝ≥0∞) / 2 ^ 4 = 5 / 8 := by
    norm_num
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [show d143.modulus = 143 from rfl, herror] at h
  exact h

private def d35 : Desc :=
  ⟨(5, 7), ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by decide⟩⟩

private def seedCiphertext (r : Fin 64) : List Bool :=
  encNat (ciphertext 35 0 (unitOrOne 35 (r.val % 35)))

private theorem eval_encrypt35 :
    ProbComp.eval (encrypt 0 (encNat 35) 0) =
      (PMF.uniformOfFintype (Fin 64)).map seedCiphertext := by
  simp only [encrypt, ofBits_encNat, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_sampleModNat, PMF.bind_map]
  change (PMF.uniformOfFintype (Fin 64)).bind (fun r => PMF.pure (seedCiphertext r)) = _
  exact PMF.bind_pure_comp _ _

private theorem fresh_fiber : Nat.card {r : Fin 64 // seedCiphertext r = encNat 1} = 23 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem product_fiber :
    Nat.card {r : Fin 64 //
      addCiphertexts (encNat 35) (encNat 18) (seedCiphertext r) = encNat 1} = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem fresh_mass :
    (ProbComp.eval (encrypt 0 (encNat 35) 0) (encNat 1)).toReal = 23 / 64 := by
  rw [eval_encrypt35, PMF.uniformOfFintype_map_apply, fresh_fiber]
  norm_num [ENNReal.toReal_div]

private theorem product_mass :
    (((ProbComp.eval (encrypt 0 (encNat 35) 0)).map
      (addCiphertexts (encNat 35) (encNat 18))) (encNat 1)).toReal = 1 / 32 := by
  rw [eval_encrypt35, PMF.map_comp, PMF.uniformOfFintype_map_apply]
  change ((Nat.card {r : Fin 64 //
      addCiphertexts (encNat 35) (encNat 18) (seedCiphertext r) = encNat 1} : ℝ≥0∞) /
    Fintype.card (Fin 64)).toReal = _
  rw [product_fiber]
  norm_num [ENNReal.toReal_div]

-- Exact fixed-ciphertext rerandomization fails at `N = 35, n = 0` (`23/64` vs `1/32`).
private theorem exists_fixed_ciphertext_law_ne :
    ∃ d : Desc, ∃ ct₁ ∈ (ProbComp.eval (encrypt 0 (encNat d.modulus) 0)).support,
    (ProbComp.eval (encrypt 0 (encNat d.modulus) 0)).map
      (addCiphertexts (encNat d.modulus) ct₁) ≠
        ProbComp.eval (encrypt 0 (encNat d.modulus) (0 + 0)) := by
  refine ⟨d35, encNat 18, ?_, ?_⟩
  · change encNat 18 ∈ (ProbComp.eval (encrypt 0 (encNat 35) 0)).support
    rw [eval_encrypt35, PMF.mem_support_map_iff]
    exact ⟨⟨2, by decide⟩, PMF.mem_support_uniformOfFintype _, by decide⟩
  · change (ProbComp.eval (encrypt 0 (encNat 35) 0)).map
      (addCiphertexts (encNat 35) (encNat 18)) ≠ ProbComp.eval (encrypt 0 (encNat 35) 0)
    intro h
    have hm := congrArg (fun μ : PMF (List Bool) => (μ (encNat 1)).toReal) h
    rw [product_mass, fresh_mass] at hm
    norm_num at hm

/-! ### 3. Concrete finite-control IND-CPA regime and sharpness breaks -/

-- Non-vacuous regime for `indcpaControlWithin_nativePaillier`: at `n = 12`, the additive key-gen
-- and dyadic-sampling error `(12 * n ^ 2 + 12 * n + 14) / 2 ^ n = 1886 / 4096 < 1`.
example : ((12 * 12 ^ 2 + 12 * 12 + 14 : ℕ) : ℝ≥0) / 2 ^ 12 < 1 := by norm_num

-- At `n = 0` and `n = 2`, `totientCPAAdv 5 7` breaks `nativeKeyGen` with exact advantage `1`,
-- refuting any `< 1` finite-control IND-CPA bound on `WithinStageControl` via a single polynomial
-- `StageControlProfile`.
example :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      (∀ m, WithinStageControl encNat m B (totientCPAAdv 5 7)) ∧
      ∀ {ε : ℕ → StageControlProfile → ℝ≥0}, (ε 0 B < 1 ∨ ε 2 B < 1) →
        ¬ Game.IndistinguishableWithin
          (fun adv k => ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adv false k))
          (fun adv k => ProbComp.eval (gameOn validMessages nativeKeyGen encrypt adv true k))
          (WithinStageControl encNat) ε := by
  obtain ⟨B, h1, h2, hw⟩ := (isPPT_totientCPAAdv 5 7).exists_withinStageControl
  refine ⟨B, h1, h2, hw, fun hε => ?_⟩
  rcases hε with h0 | h2'
  · refine Game.IndistinguishableWithin.not_of_lt 0 B (totientCPAAdv 5 7) (hw 0) ?_
    simpa only [Encryption.advantage] using
      h0.trans_eq (advantage_nativeGame_totientCPAAdv_lt_three (by decide : 0 < 3)).symm
  · refine Game.IndistinguishableWithin.not_of_lt 2 B (totientCPAAdv 5 7) (hw 2) ?_
    simpa only [Encryption.advantage] using
      h2'.trans_eq (advantage_nativeGame_totientCPAAdv_lt_three (by decide : 2 < 3)).symm

-- At fixed modulus `d143` (`N = 143`), `totientCPAAdv d143.p d143.q` (`(11, 13)`) breaks
-- `(keyGen fun _ => pure d143)` with exact advantage `1` at every `n` via a single polynomial
-- `StageControlProfile`, and constant factorer `(11, 13)` breaks `WithinDCRControl` below
-- `1 - 143⁻¹` (in particular `1 / 2`).
example :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      (∀ m, WithinStageControl encNat m B (totientCPAAdv d143.p d143.q)) ∧
      ∀ {ε : ℕ → StageControlProfile → ℝ≥0} (n : ℕ), ε n B < 1 →
        ¬ Game.IndistinguishableWithin
          (fun adv k =>
            ProbComp.eval (gameOn validMessages (keyGen fun _ => pure d143) encrypt adv false k))
          (fun adv k =>
            ProbComp.eval (gameOn validMessages (keyGen fun _ => pure d143) encrypt adv true k))
          (WithinStageControl encNat) ε := by
  obtain ⟨B, h1, h2, hw⟩ := (isPPT_totientCPAAdv d143.p d143.q).exists_withinStageControl
  refine ⟨B, h1, h2, hw, fun n hε =>
    Game.IndistinguishableWithin.not_of_lt n B (totientCPAAdv d143.p d143.q) (hw n) ?_⟩
  have hpk : (ProbComp.eval (keyGen (fun _ => pure d143) n)).map Prod.fst =
      PMF.pure (encNat d143.modulus) := by
    simp [keyGen, ProbComp.eval_pure]
  simpa only [Encryption.advantage] using
    hε.trans_eq (advantage_gameOn_totientCPAAdv_eq_one d143 hpk).symm

example :
    ∃ b : Probability.ControlTime.ControlProfile, PolynomiallyBounded b.profile ∧
      (∀ m, WithinDCRControl m b (factorToDCR fun _ _ => pure (11, 13))) ∧
      ¬ Game.IndistinguishableWithin (dcrRealGame fun _ => PMF.pure d143)
        (dcrRandomGame fun _ => PMF.pure d143) WithinDCRControl
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨b, hb, hw⟩ := Probability.ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPTOn_factorToDCR (F := fun _ _ => pure (11, 13))
      (ComputableInPolyTime.const (11, 13)).isPPTOn)
  refine ⟨b, hb, hw, Game.IndistinguishableWithin.not_of_lt 0 b
    (factorToDCR fun _ _ => pure (11, 13)) (hw 0) (lt_of_lt_of_le ?_
      (advantage_dcrGame_factorToDCR_ge (fun _ => PMF.pure d143) (fun _ _ => pure (11, 13))
        0 143 (by decide)
        (fun d hd => by simp only [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; rfl)
        (fun d hd ab hab => by
          simp only [PMF.support_pure, Set.mem_singleton_iff, ProbComp.eval_pure] at hd hab
          subst hd; subst hab
          exact ⟨by decide, by decide, rfl⟩)))⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  push_cast
  norm_num

/-! ### 4. Hoisted overhead bounds, capped-budget reuse, and negative witnesses -/

private noncomputable def balancedPick (n : ℕ) : Desc :=
  (balancedModulusSetup n).support_nonempty.some

private noncomputable def balancedPickGen (shift : ℕ) : ℕ → ProbComp Desc :=
  fun n => pure (balancedPick (n + shift))

private theorem balancedPickGen_size (shift n : ℕ) :
    ∀ d ∈ (ProbComp.eval (balancedPickGen shift n)).support, n ≤ d.p.size ∧ n ≤ d.q.size := by
  intro d hd
  simp only [balancedPickGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  have hsz := mem_support_balancedModulusSetup_size (n + shift) (balancedPick (n + shift))
    (balancedModulusSetup (n + shift)).support_nonempty.some_mem
  exact ⟨by omega, by omega⟩

private theorem balancedPickGen_zero_ne_four : balancedPickGen 0 ≠ balancedPickGen 4 := by
  intro h
  have hEq : balancedPick 0 = balancedPick 4 := by
    have hev := congrArg (fun g => ProbComp.eval (g 0) (balancedPick 0)) h
    simp only [balancedPickGen, zero_add, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte] at hev
    by_contra hne
    simp [hne] at hev
  have hval0 : (balancedPick 0 : ℕ × ℕ) ∈ ((balancedModulusSetup 0).map Subtype.val).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨balancedPick 0, (balancedModulusSetup 0).support_nonempty.some_mem, rfl⟩
  rw [map_val_balancedModulusSetup, PMF.mem_support_filter_iff,
    eval_genBalancedModulus_lt_three (by decide : 0 < 3), PMF.support_pure,
    Set.mem_singleton_iff] at hval0
  have hp5 : (balancedPick 0).p = 5 := congrArg Prod.fst hval0.2
  have hsz4 := (mem_support_balancedModulusSetup_size 4 (balancedPick 4)
    (balancedModulusSetup 4).support_nonempty.some_mem).1
  rw [← hEq, hp5] at hsz4
  exact absurd hsz4 (by decide)

private theorem two_mul_add_ten_div_pow_lt_one {n : ℕ} {δ : ℝ≥0} (hn : 5 ≤ n) (hδ : δ ≤ 1 / 4) :
    2 * δ + 10 / 2 ^ n < 1 := by
  have hpow : (10 : ℝ≥0) / 2 ^ n ≤ (10 : ℝ≥0) / 2 ^ 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  have h2δ : 2 * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hδ (by norm_num)).trans_eq (by norm_num)
  exact (add_lt_add_of_le_of_lt h2δ
    (hpow.trans_lt (by norm_num : (10 : ℝ≥0) / 2 ^ 5 < 1 / 2))).trans_eq (by norm_num)

private theorem nativePaillier_err_lt_half {n : ℕ} (hn : 12 ≤ n) :
    ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n < 1 / 2 := by
  have hnat : 2 * (12 * n ^ 2 + 12 * n + 14) < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk2 : 12 * k ≤ k ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right k hk
      have hexp : 2 * (12 * (k + 1) ^ 2 + 12 * (k + 1) + 14) = 24 * k ^ 2 + 72 * k + 76 := by
        ring
      have hstep : 2 * (12 * (k + 1) ^ 2 + 12 * (k + 1) + 14) ≤
          2 * (2 * (12 * k ^ 2 + 12 * k + 14)) := by omega
      calc 2 * (12 * (k + 1) ^ 2 + 12 * (k + 1) + 14)
          ≤ 2 * (2 * (12 * k ^ 2 + 12 * k + 14)) := hstep
        _ < 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by ring
  rw [div_lt_iff₀ (by positivity)]
  have hcast : ((2 * (12 * n ^ 2 + 12 * n + 14) : ℕ) : ℝ≥0) < (2 : ℝ≥0) ^ n := by
    exact_mod_cast hnat
  calc ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0)
      = ((2 * (12 * n ^ 2 + 12 * n + 14) : ℕ) : ℝ≥0) * (1 / 2) := by
        push_cast
        ring
    _ < (2 : ℝ≥0) ^ n * (1 / 2) := mul_lt_mul_of_pos_right hcast (by norm_num)
    _ = 1 / 2 * (2 : ℝ≥0) ^ n := by ring

-- Positive hoisted-quantifier and capped-budget witness for `indcpaControlWithin_upTo_paillier`:
-- `(kGlue, sGlue, c, d)` with `1 ≤ c ∧ 1 ≤ d` is obtained once before introducing `gen`,
-- `maxLen`, `n`, `B`, and the `(k = n, tapes, states, steps)`-gated error surface `εCap` at the
-- exact wrapper budget `W := twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)`,
-- recovering a nontrivial `< 1` bound `2 * δ + 10 / 2 ^ n` whenever `5 ≤ n` and `δ ≤ 1 / 4`.
example :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (gen : ℕ → ProbComp Desc) (maxLen : ℕ → ℕ) (n : ℕ) (B : StageControlBudgets) (δ : ℝ≥0),
        5 ≤ n → δ ≤ 1 / 4 →
        (∀ k, ∀ desc ∈ (ProbComp.eval (gen k)).support, k ≤ desc.p.size ∧ k ≤ desc.q.size) →
        let W := twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)
        let εCap : ℕ → StageControlBudget → ℝ≥0 := fun k b =>
          if k = n ∧ b.tapes ≤ W.tapes ∧ b.states ≤ W.states ∧ b.steps ≤ W.steps then δ else 1
        Game.IndistinguishableWithin (dcrRealGame fun k => ProbComp.eval (gen k))
          (dcrRandomGame fun k => ProbComp.eval (gen k))
          (fun k b D => ControlTime.WithinControlProfileUpTo
            encModulusChallengeInput encBool maxLen k b fun x => D x.1 x.2) εCap →
        ∀ adversary, WithinStageControlUpTo encNat
          (fun k => ControlTime.gluePoly c d (maxLen k))
          (fun k tC => stageGuessControlLen c d tC (maxLen k)) n B adversary →
          Encryption.advantage (gameOn validMessages (keyGen gen) encrypt adversary) n ≤
            2 * δ + 10 / 2 ^ n ∧
          Encryption.advantage (gameOn validMessages (keyGen gen) encrypt adversary) n < 1 := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hupTo⟩ := indcpaControlWithin_upTo_paillier
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  intro gen maxLen n B δ hn hδ hsize W εCap hDCR adv hA
  have hle : Encryption.advantage (gameOn validMessages (keyGen gen) encrypt adv) n ≤
      2 * εCap n W + 10 / 2 ^ n := hupTo hsize hDCR n B adv hA
  have hcap : εCap n W = δ :=
    ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, le_rfl⟩ h
  rw [hcap] at hle
  exact ⟨hle, hle.trans_lt (two_mul_add_ten_div_pow_lt_one hn hδ)⟩

-- Parameter-independent reuse witness: a single `(kGlue, sGlue, c, d)` tuple (`1 ≤ c ∧ 1 ≤ d`)
-- from `indcpaControlWithin_upTo_paillier` derives nontrivial `< 1` IND-CPA bounds across both
-- provably distinct `hsize`-valid generators (`balancedPickGen 0 ≠ balancedPickGen 4`) and
-- distinct covering length schedules (`10 * j + 10` covering `≤ 10 * n + 2` vs `10 * j + 50`
-- covering `≤ 10 * n + 34`) under `(k = n, tapes, states, steps)`-gated error surfaces at the
-- exact wrapper budgets `W₁` and `W₂`.
example :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      balancedPickGen 0 ≠ balancedPickGen 4 ∧
      (fun j : ℕ => 10 * j + 10) ≠ (fun j : ℕ => 10 * j + 50) ∧
      ∀ (n : ℕ) (B : StageControlBudgets) (δ₁ δ₂ : ℝ≥0),
        5 ≤ n → δ₁ ≤ 1 / 4 → δ₂ ≤ 1 / 4 →
        let W₁ := twoStageWrapperControlBudget kGlue sGlue c d B (10 * n + 10)
        let W₂ := twoStageWrapperControlBudget kGlue sGlue c d B (10 * n + 50)
        let ε₁ : ℕ → StageControlBudget → ℝ≥0 := fun k b =>
          if k = n ∧ b.tapes ≤ W₁.tapes ∧ b.states ≤ W₁.states ∧ b.steps ≤ W₁.steps then
            δ₁
          else 1
        let ε₂ : ℕ → StageControlBudget → ℝ≥0 := fun k b =>
          if k = n ∧ b.tapes ≤ W₂.tapes ∧ b.states ≤ W₂.states ∧ b.steps ≤ W₂.steps then
            δ₂
          else 1
        (Game.IndistinguishableWithin
            (dcrRealGame fun k => ProbComp.eval (balancedPickGen 0 k))
            (dcrRandomGame fun k => ProbComp.eval (balancedPickGen 0 k))
            (fun k b D => ControlTime.WithinControlProfileUpTo
              encModulusChallengeInput encBool (fun j => 10 * j + 10) k b fun x => D x.1 x.2)
            ε₁ →
          ∀ adversary, WithinStageControlUpTo encNat
            (fun k => ControlTime.gluePoly c d (10 * k + 10))
            (fun k tC => stageGuessControlLen c d tC (10 * k + 10)) n B adversary →
            Encryption.advantage
                (gameOn validMessages (keyGen (balancedPickGen 0)) encrypt adversary) n ≤
              2 * δ₁ + 10 / 2 ^ n ∧
            Encryption.advantage
                (gameOn validMessages (keyGen (balancedPickGen 0)) encrypt adversary) n < 1) ∧
        (Game.IndistinguishableWithin
            (dcrRealGame fun k => ProbComp.eval (balancedPickGen 4 k))
            (dcrRandomGame fun k => ProbComp.eval (balancedPickGen 4 k))
            (fun k b D => ControlTime.WithinControlProfileUpTo
              encModulusChallengeInput encBool (fun j => 10 * j + 50) k b fun x => D x.1 x.2)
            ε₂ →
          ∀ adversary, WithinStageControlUpTo encNat
            (fun k => ControlTime.gluePoly c d (10 * k + 50))
            (fun k tC => stageGuessControlLen c d tC (10 * k + 50)) n B adversary →
            Encryption.advantage
                (gameOn validMessages (keyGen (balancedPickGen 4)) encrypt adversary) n ≤
              2 * δ₂ + 10 / 2 ^ n ∧
            Encryption.advantage
                (gameOn validMessages (keyGen (balancedPickGen 4)) encrypt adversary) n < 1) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hupTo⟩ := indcpaControlWithin_upTo_paillier
  have hLenNe : (fun j : ℕ => 10 * j + 10) ≠ (fun j : ℕ => 10 * j + 50) := fun h => by
    have h0 := congrArg (fun f => f 0) h
    dsimp only at h0
    omega
  refine ⟨kGlue, sGlue, c, d, hc, hd, balancedPickGen_zero_ne_four, hLenNe, ?_⟩
  intro n B δ₁ δ₂ hn hδ₁ hδ₂ W₁ W₂ ε₁ ε₂
  refine ⟨fun hD₁ adv hA₁ => ?_, fun hD₂ adv hA₂ => ?_⟩
  · have hle : Encryption.advantage
        (gameOn validMessages (keyGen (balancedPickGen 0)) encrypt adv) n ≤
        2 * ε₁ n W₁ + 10 / 2 ^ n := hupTo (balancedPickGen_size 0) hD₁ n B adv hA₁
    have hcap : ε₁ n W₁ = δ₁ :=
      ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, le_rfl⟩ h
    rw [hcap] at hle
    exact ⟨hle, hle.trans_lt (two_mul_add_ten_div_pow_lt_one hn hδ₁)⟩
  · have hle : Encryption.advantage
        (gameOn validMessages (keyGen (balancedPickGen 4)) encrypt adv) n ≤
        2 * ε₂ n W₂ + 10 / 2 ^ n := hupTo (balancedPickGen_size 4) hD₂ n B adv hA₂
    have hcap : ε₂ n W₂ = δ₂ :=
      ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, le_rfl⟩ h
    rw [hcap] at hle
    exact ⟨hle, hle.trans_lt (two_mul_add_ten_div_pow_lt_one hn hδ₂)⟩

-- Negative capped-budget witness for hoisted `indcpaControlWithin_upTo_paillier`: fixing
-- `(kGlue, sGlue, c, d)` once with covering schedule `fun k => 10 * k + 10` (`maxLen 4 = 50 ≥ 42`
-- covers every encoded `n = 4` DCR challenge input) and gating `εCap` on `k = 4` and the exact
-- wrapper budget `W := twoStageWrapperControlBudget kGlue sGlue c d B (10 * 4 + 10)` for
-- `totientCPAAdv` on `balancedPickGen 0` (`2 * (1 / 8) + 10 / 2 ^ 4 = 7 / 8 < 1`) directly
-- refutes capped-budget DCR at `n = 4`.
example :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∃ B : StageControlBudgets,
        let W := twoStageWrapperControlBudget kGlue sGlue c d B (10 * 4 + 10)
        let εCap : ℕ → StageControlBudget → ℝ≥0 := fun k b =>
          if k = 4 ∧ b.tapes ≤ W.tapes ∧ b.states ≤ W.states ∧ b.steps ≤ W.steps then
            (1 / 8 : ℝ≥0)
          else 1
        ¬ Game.IndistinguishableWithin
          (dcrRealGame fun n => ProbComp.eval (balancedPickGen 0 n))
          (dcrRandomGame fun n => ProbComp.eval (balancedPickGen 0 n))
          (fun n b D => ControlTime.WithinControlProfileUpTo
            encModulusChallengeInput encBool (fun k => 10 * k + 10) n b fun x => D x.1 x.2)
          εCap := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hupTo⟩ := indcpaControlWithin_upTo_paillier
  let d4 : Desc := balancedPick 4
  obtain ⟨Bp, -, -, hw⟩ := (isPPT_totientCPAAdv d4.p d4.q).exists_withinStageControl
  let tC := ControlTime.stepEnvelope Bp.choose.profile (ControlTime.gluePoly c d (10 * 4 + 10))
  let tG := ControlTime.stepEnvelope Bp.guess.profile (stageGuessControlLen c d tC (10 * 4 + 10))
  let Bs : StageControlBudgets :=
    ⟨⟨Bp.choose.tapes, Bp.choose.states, tC⟩, ⟨Bp.guess.tapes, Bp.guess.states, tG⟩⟩
  refine ⟨kGlue, sGlue, c, d, hc, hd, Bs, ?_⟩
  intro W εCap hDCR
  have hBs : WithinStageControlUpTo encNat (fun k => ControlTime.gluePoly c d (10 * k + 10))
      (fun k t => stageGuessControlLen c d t (10 * k + 10)) 4 Bs (totientCPAAdv d4.p d4.q) :=
    ⟨⟨Bp.choose.profile, fun _ hm => ControlTime.le_stepEnvelope _ hm, (hw 4).1⟩,
     ⟨Bp.guess.profile, fun _ hm => ControlTime.le_stepEnvelope _ hm, (hw 4).2⟩⟩
  have hpk : (ProbComp.eval (keyGen (balancedPickGen 0) 4)).map Prod.fst =
      PMF.pure (encNat d4.modulus) := by
    simp [keyGen, balancedPickGen, d4, ProbComp.eval_pure]
  have hle : Encryption.advantage
      (gameOn validMessages (keyGen (balancedPickGen 0)) encrypt (totientCPAAdv d4.p d4.q)) 4 ≤
      2 * εCap 4 W + 10 / 2 ^ 4 :=
    hupTo (balancedPickGen_size 0) hDCR 4 Bs (totientCPAAdv d4.p d4.q) hBs
  have hcap : εCap 4 W = 1 / 8 :=
    ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, le_rfl⟩ h
  have h1 : Encryption.advantage
      (gameOn validMessages (keyGen (balancedPickGen 0)) encrypt (totientCPAAdv d4.p d4.q)) 4 = 1 :=
    advantage_gameOn_totientCPAAdv_eq_one d4 hpk
  rw [h1, hcap, ← NNReal.coe_le_coe] at hle
  push_cast at hle
  norm_num at hle

-- Positive hoisted-quantifier and capped-budget witness for `indcpaControlWithin_nativePaillier`
-- over the full non-vacuous regime `12 ≤ n` (`(12 * n ^ 2 + 12 * n + 14) / 2 ^ n < 1 / 2`):
-- a single `(kGlue, sGlue, c, d)` (`1 ≤ c ∧ 1 ≤ d`) precedes `(n, B, δ)`; for any polynomially
-- bounded `B`, the wrapper profile `W := twoStageWrapperControlProfile kGlue sGlue c d B` is
-- polynomially bounded, and gating `εCap` on `(k = n, tapes, states, profile)` recovers
-- `≤ 2 * δ + (12 * n ^ 2 + 12 * n + 14) / 2 ^ n < 1` whenever `12 ≤ n` and `δ ≤ 1 / 4`.
open scoped Classical in
example :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : StageControlProfile) (δ : ℝ≥0),
        12 ≤ n →
        PolynomiallyBounded B.choose.profile →
        PolynomiallyBounded B.guess.profile →
        δ ≤ 1 / 4 →
        let W := twoStageWrapperControlProfile kGlue sGlue c d B
        let εCap : ℕ → ControlTime.ControlProfile → ℝ≥0 := fun k b =>
          if k = n ∧ b.tapes ≤ W.tapes ∧ b.states ≤ W.states ∧
              ∀ m, b.profile m ≤ W.profile m then δ else 1
        Game.IndistinguishableWithin (dcrRealGame balancedModulusSetup)
          (dcrRandomGame balancedModulusSetup) WithinDCRControl εCap →
        PolynomiallyBounded W.profile ∧
          ∀ adv, WithinStageControl encNat n B adv →
            Encryption.advantage (gameOn validMessages nativeKeyGen encrypt adv) n ≤
              2 * δ + ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n ∧
            Encryption.advantage (gameOn validMessages nativeKeyGen encrypt adv) n < 1 := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hnat⟩ := indcpaControlWithin_nativePaillier
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  intro n B δ hn hBc hBg hδ W εCap hDCR
  refine ⟨polynomiallyBounded_twoStageWrapperSteps hBc hBg, fun adv hA => ?_⟩
  have hle : Encryption.advantage (gameOn validMessages nativeKeyGen encrypt adv) n ≤
      2 * εCap n W + ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n := hnat hDCR n B adv hA
  have hcap : εCap n W = δ :=
    ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, fun _ => le_rfl⟩ h
  rw [hcap] at hle
  have h2δ : 2 * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hδ (by norm_num)).trans_eq (by norm_num)
  exact ⟨hle, hle.trans_lt
    ((add_lt_add_of_le_of_lt h2δ (nativePaillier_err_lt_half hn)).trans_eq (by norm_num))⟩

/-! ### 5. Canonical unit ciphertext and secret-key framing validation -/

private theorem encNat_ofBits_append_false_ne (w : List Bool) :
    encNat (ofBits (w ++ [false])) ≠ w ++ [false] := fun h => by
  have hof : ofBits (w ++ [false]) = ofBits w := by simp [ofBits]
  have hle := length_encNat_ofBits_le w
  have hlen := congrArg List.length h
  rw [hof, List.length_append, List.length_singleton] at hlen
  omega

-- Positive kernel-checked round-trip, canonical unit validation, and homomorphic addition checks
-- on `N = 35` (`φ(35) = 24`) and `N = 143` (`φ(143) = 120`).
example :
    let pk35 := encNat 35
    let sk35 := encProd encNat encNat (35, 24)
    let sk143 := encProd encNat encNat (143, 120)
    validCiphertext 35 (encNat (ciphertext 35 0 1)) = true ∧
    validCiphertext 35 (encNat (ciphertext 35 19 3)) = true ∧
    decrypt sk35 (encNat (ciphertext 35 0 1)) = some (encNat 0) ∧
    decrypt sk35 (encNat (ciphertext 35 19 3)) = some (encNat 19) ∧
    decrypt sk35 (addCiphertexts pk35
      (encNat (ciphertext 35 19 3)) (encNat (ciphertext 35 22 4))) = some (encNat 6) ∧
    decrypt sk143 (encNat (ciphertext 143 42 5)) = some (encNat 42) := by
  decide

-- Positive universal support canonicality and round-trip across every `BalancedModulus.Desc`.
example (d : Desc) (n m : ℕ) (hm : m < d.modulus) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encNat d.modulus) m)).support) :
    validCiphertext d.modulus ct = true ∧
      decrypt (encProd encNat encNat (d.modulus, d.totient)) ct = some (encNat m) := by
  have hkeys : (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) ∈
      (ProbComp.eval (keyGen (fun _ => pure d) n)).support := by
    simp [keyGen, ProbComp.eval_pure]
  obtain ⟨r, hr, hct_eq⟩ := exists_of_mem_support_encrypt hct
  refine ⟨?_, decrypt_encrypt hkeys (by simpa [ofBits_encNat] using hm) hct⟩
  rw [hct_eq]
  exact validCiphertext_encNat d.one_lt_modulus (ciphertext_lt (NeZero.ne _) m r)
    (coprime_ciphertext hr)

-- Degenerate-modulus boundary checks for `coprime_ciphertext` (`N = 0`) and
-- `addCiphertexts_encNat` (`N = 1`).
example (m : ℕ) : (ciphertext 0 m 1).Coprime 0 ∧
    addCiphertexts (encNat 1) (encNat 0) (encNat 0) = encNat (0 * 0 % 1 ^ 2) :=
  ⟨coprime_ciphertext (Nat.coprime_one_left 0),
   addCiphertexts_encNat Nat.zero_lt_one (Nat.coprime_one_right 0)
     Nat.zero_lt_one (Nat.coprime_one_right 0)⟩

-- Concrete negative kernel-checked rejection of prime-factor non-units (`5`, `7`), `0`, `N = 35`,
-- out-of-range modular shifts, trailing-`false` padded ciphertexts, malformed secret keys, and
-- degenerate `(N, t)` / `pk` inputs on `d35` (`N = 35`, `φ(35) = 24`).
example :
    let pk35 := encNat 35
    let sk35 := encProd encNat encNat (35, 24)
    decryptNat 35 24 0 = none ∧
    decryptNat 35 24 5 = none ∧
    decryptNat 35 24 7 = none ∧
    decryptNat 35 24 35 = none ∧
    decryptNat 35 24 (18 + 35 ^ 2) = none ∧
    decrypt sk35 [] = none ∧
    decrypt sk35 (encNat 5) = none ∧
    decrypt sk35 (encNat 7) = none ∧
    decrypt sk35 (encNat 35) = none ∧
    decrypt sk35 (encNat (18 + 35 ^ 2)) = none ∧
    decrypt sk35 (encNat 18 ++ [false]) = none ∧
    addCiphertexts pk35 (encNat 18) [] = [] ∧
    addCiphertexts pk35 (encNat 18) (encNat 5) = [] ∧
    addCiphertexts pk35 (encNat 7) (encNat 18) = [] ∧
    addCiphertexts pk35 (encNat 18) (encNat 35) = [] ∧
    addCiphertexts pk35 (encNat 18) (encNat (1 + 35 ^ 2)) = [] ∧
    addCiphertexts pk35 (encNat 18) (encNat 1 ++ [false]) = [] ∧
    decrypt sk35 (addCiphertexts pk35 (encNat 18) []) = none ∧
    decrypt [] (encNat 18) = none ∧
    decrypt [true] (encNat 18) = none ∧
    decrypt [false] (encNat 18) = none ∧
    decrypt (sk35 ++ [false]) (encNat 18) = none ∧
    decrypt (delimit (encNat 35 ++ [false]) ++ encNat 24) (encNat 18) = none ∧
    decrypt (encProd encNat encNat (0, 24)) (encNat 1) = none ∧
    decrypt (encProd encNat encNat (1, 1)) (encNat 1) = none ∧
    decrypt (encProd encNat encNat (35, 0)) (encNat 18) = none ∧
    decrypt (encProd encNat encNat (35, 5)) (encNat 18) = none ∧
    addCiphertexts [] (encNat 1) (encNat 1) = [] ∧
    addCiphertexts (encNat 1) (encNat 1) (encNat 1) = [] ∧
    addCiphertexts (pk35 ++ [false]) (encNat 18) (encNat 18) = [] := by
  decide

-- Universal rejection of non-unit ciphertexts (`[]`, `encNat N`, `encNat p`, `encNat q`, and any
-- `ct` with `¬ (ofBits ct).Coprime N`) across every `BalancedModulus.Desc`, including under
-- `addCiphertexts`.
example (d : Desc) (ct₁ ct : List Bool) (hncop : ¬ (ofBits ct).Coprime d.modulus) :
    let pk := encNat d.modulus
    let sk := encProd encNat encNat (d.modulus, d.totient)
    decrypt sk [] = none ∧
      decrypt sk (encNat d.modulus) = none ∧
      decrypt sk (encNat d.p) = none ∧
      decrypt sk (encNat d.q) = none ∧
      decrypt sk ct = none ∧
      addCiphertexts pk ct₁ ct = [] ∧
      decrypt sk (addCiphertexts pk ct₁ ct) = none := by
  have hN1 : 1 < d.modulus := d.one_lt_modulus
  have hnot0 : ¬ Nat.Coprime 0 d.modulus := by rw [Nat.coprime_zero_left]; omega
  have hnotN : ¬ Nat.Coprime d.modulus d.modulus := by rw [Nat.coprime_self]; omega
  have hnotp : ¬ Nat.Coprime d.p d.modulus := fun h => by
    have hdvd : d.p ∣ 1 := h ▸ Nat.dvd_gcd (dvd_refl d.p) (dvd_mul_right d.p d.q)
    have hp2 : 2 < d.p := d.property.two_lt_fst
    have := Nat.le_of_dvd Nat.zero_lt_one hdvd
    omega
  have hnotq : ¬ Nat.Coprime d.q d.modulus := fun h => by
    have hdvd : d.q ∣ 1 := h ▸ Nat.dvd_gcd (dvd_refl d.q) (dvd_mul_left d.q d.p)
    have hq2 : 2 < d.q := d.property.two_lt_snd
    have := Nat.le_of_dvd Nat.zero_lt_one hdvd
    omega
  have hdec0 : decrypt (encProd encNat encNat (d.modulus, d.totient)) [] = none := by
    rw [show ([] : List Bool) = encNat 0 from rfl, decrypt_encNat, Option.map_eq_none_iff,
      decryptNat_eq_none_iff]
    exact fun h => hnot0 h.2.2.2
  have hadd : addCiphertexts (encNat d.modulus) ct₁ ct = [] := by
    rw [addCiphertexts_eq_nil_iff, ofBits_encNat]
    rintro ⟨_, _, hv₂⟩
    exact hncop (validCiphertext_eq_true_iff.mp hv₂).2.2.2
  refine ⟨hdec0, ?_, ?_, ?_, ?_, hadd, hadd.symm ▸ hdec0⟩
  · rw [decrypt_encNat, Option.map_eq_none_iff, decryptNat_eq_none_iff]
    exact fun h => hnotN h.2.2.2
  · rw [decrypt_encNat, Option.map_eq_none_iff, decryptNat_eq_none_iff]
    exact fun h => hnotp h.2.2.2
  · rw [decrypt_encNat, Option.map_eq_none_iff, decryptNat_eq_none_iff]
    exact fun h => hnotq h.2.2.2
  · rw [decrypt_eq_none_iff]
    simp only [encProd_apply, undelimit_delimit_append, ofBits_encNat]
    exact fun h => hncop h.2.2.2.2.2

-- Universal rejection of out-of-range modular shifts `encNat (c + k * N ^ 2)` (`1 ≤ k`) and
-- trailing-`false` padded ciphertexts `w ++ [false]` across every `BalancedModulus.Desc`.
example (d : Desc) (ct₁ w : List Bool) (c k : ℕ) (hk : 1 ≤ k) :
    let pk := encNat d.modulus
    let sk := encProd encNat encNat (d.modulus, d.totient)
    decrypt sk (encNat (c + k * d.modulus ^ 2)) = none ∧
      decrypt sk (w ++ [false]) = none ∧
      addCiphertexts pk ct₁ (encNat (c + k * d.modulus ^ 2)) = [] ∧
      addCiphertexts pk ct₁ (w ++ [false]) = [] := by
  have hge : d.modulus ^ 2 ≤ c + k * d.modulus ^ 2 := by
    have : 1 * d.modulus ^ 2 ≤ k * d.modulus ^ 2 := Nat.mul_le_mul_right _ hk
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [decrypt_encNat, Option.map_eq_none_iff, decryptNat_eq_none_iff]
    exact fun h => absurd h.2.2.1 (not_lt.mpr hge)
  · rw [decrypt_eq_none_iff]
    exact fun h => encNat_ofBits_append_false_ne w h.2.1
  · rw [addCiphertexts_eq_nil_iff, ofBits_encNat]
    rintro ⟨_, _, hv₂⟩
    have hlt := (validCiphertext_eq_true_iff.mp hv₂).2.2.1
    rw [ofBits_encNat] at hlt
    omega
  · rw [addCiphertexts_eq_nil_iff]
    rintro ⟨_, _, hv₂⟩
    exact encNat_ofBits_append_false_ne w (validCiphertext_eq_true_iff.mp hv₂).1

-- Universal rejection of malformed and non-canonically framed secret keys and public keys.
example (d : Desc) (ct ct₁ ct₂ w : List Bool) :
    let sk := encProd encNat encNat (d.modulus, d.totient)
    decrypt [] ct = none ∧
      decrypt [true] ct = none ∧
      decrypt [false] ct = none ∧
      decrypt (sk ++ [false]) ct = none ∧
      addCiphertexts (w ++ [false]) ct₁ ct₂ = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [decrypt_eq_none_iff]
    have h0 : ofBits (undelimit []) = 0 := rfl
    exact fun h => absurd (h0 ▸ h.2.2.1) (by decide)
  · rw [decrypt_eq_none_iff]
    have h0 : ofBits (undelimit [true]) = 0 := rfl
    exact fun h => absurd (h0 ▸ h.2.2.1) (by decide)
  · rw [decrypt_eq_none_iff]
    have h0 : ofBits (undelimit [false]) = 0 := rfl
    exact fun h => absurd (h0 ▸ h.2.2.1) (by decide)
  · rw [decrypt_eq_none_iff]
    intro h
    have hdrop : dropDelimited (encProd encNat encNat (d.modulus, d.totient) ++ [false]) =
        encNat d.totient ++ [false] := by
      rw [encProd_apply, List.append_assoc, dropDelimited_delimit_append]
    have hund : undelimit (encProd encNat encNat (d.modulus, d.totient) ++ [false]) =
        encNat d.modulus := by
      rw [encProd_apply, List.append_assoc, undelimit_delimit_append]
    have hsk := h.1
    rw [hund, hdrop, ofBits_encNat] at hsk
    have hdrop2 := congrArg dropDelimited hsk
    rw [encProd_apply, dropDelimited_delimit_append, hdrop] at hdrop2
    exact encNat_ofBits_append_false_ne (encNat d.totient) hdrop2
  · rw [addCiphertexts_eq_nil_iff]
    exact fun h => encNat_ofBits_append_false_ne w h.1

end CslibFrontierTests.Crypto.Paillier
