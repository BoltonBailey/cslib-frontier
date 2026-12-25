/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security.Simulation
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Advantage Bound and Asymptotic `q`-DBDHI Reduction for the Word-Level VRF

This module completes the pre-challenge pseudorandomness proof for the randomized-base word-level
Dodis–Yampolskiy VRF: it replaces `sampleExp` exponent draws with uniform `ZMod (order d)` draws,
factors out the `dyadicSize (B n - 1)` challenge-guessing loss, averages the per-descriptor bounds
over `setup n` to obtain the explicit concrete bound `dyVrf_advantage_le`, and concludes asymptotic
indistinguishability `PairingGroupFamily.QDBDHI.dyVrfPreChallengeSecure`.

## Main results

- `Cslib.Crypto.DodisYampolskiyVRF.dyVrf_advantage_le`
- `Cslib.Crypto.PairingGroupFamily.QDBDHI.dyVrfPreChallengeSecure`

## Implementation notes

- **Game-hop chain:** For each `isReal ∈ {true, false}`, the fixed-descriptor experiment
  `dyVrfExperimentAt` hops through `dyVrfCoreMid` (statistical `sampleExp` pair replacement,
  `≤ 2 / 2 ^ n`), `dyVrfCoreGame` (bad secret exponent `s ∈ {-j | j < B n}`, `≤ B n / q`), and
  `dyVrfCoreUnif` (guarding `B n ≤ q` and `δ = 0`, `≤ B n / q`).
- **Dyadic guessing scaling:** Conditioning on a uniformly drawn `xGuess ← sampleDyadicIndex
  (B n - 1)` scales the acceptance probability of `dyVrfCoreUnifDesc` by `(dyadicSize (B n - 1))⁻¹`
  identically in both the real and ideal worlds (`dyVrfCoreUnif_advantage_le_scaled`), after which
  each valid guess slice is `1 / 2 ^ n + q⁻¹`-close to the exposed conditioned game `qDbdhiAtDesc`
  (with public bind decomposition `qDbdhiGame_eq_bind_qDbdhiAtDesc`) via `qDbdhiSlice_advantage_le`.
- **Negligibility:** `PairingGroupFamily.QDBDHI.dyVrfPreChallengeSecure` derives negligibility of
  the expected inverse group order directly from `QDBDHI.negligible_expected_inv_order` and closes
  the asymptotic bound via `negligible`.
-/

public section

open Turing.MultiTapeTM Cslib.Probability Cslib.Crypto
open scoped ENNReal NNReal

namespace Cslib.Crypto.DodisYampolskiyVRF

open PairingGroupFamily Detail

/-! ### Exponent-sampling and bad-key game hops -/

private noncomputable def dyVrfCoreGame (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (δ₀ s : ZMod (P.G₀.order d)) : Game :=
  dyVrfCoreBody P B A n d isReal false none
    (decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0))
    (if δ₀ = 0 then 1 else δ₀) s

private noncomputable def dyVrfCoreMid (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (δ₀ s₀ : ZMod (P.G₀.order d)) : Game :=
  dyVrfCoreBody P B A n d isReal true none false
    (if δ₀ = 0 then 1 else δ₀) (if s₀ = 0 then 1 else s₀)

private noncomputable def dyVrfCoreUnif (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (δ s : ZMod (P.G₀.order d)) : Game :=
  let q := P.G₀.order d
  dyVrfCoreBody P B A n d isReal false none
    (!(B n ≤ q) || decide (δ = 0) || decide (∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0))
    δ s

private noncomputable def dyVrfCoreUnifDesc (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
      dyVrfCoreUnif P B A n d isReal δ s

private noncomputable def dyVrfExperimentAt (P : PairingGroupFamily) (B n : ℕ)
    (A : VRFAdversary P) (isReal : Bool) (d : P.G₀.Desc) : Experiment :=
  if isReal then dyVrfRealExperiment P B n A d else dyVrfIdealExperiment P B n A d

private lemma clamp_zmod_cast_and_val {q raw : ℕ} (hq : 1 < q) (hlt : raw < q) :
    (((if raw = 0 then 1 else raw : ℕ) : ZMod q) =
      if (raw : ZMod q) = 0 then 1 else (raw : ZMod q)) ∧
    (if (raw : ZMod q) = 0 then (1 : ZMod q) else (raw : ZMod q)).val =
      if raw = 0 then 1 else raw := by
  have hz : ((if raw = 0 then 1 else raw : ℕ) : ZMod q) =
      if (raw : ZMod q) = 0 then 1 else (raw : ZMod q) := by
    by_cases h0 : raw = 0
    · simp [h0]
    · have h0z : (raw : ZMod q) ≠ 0 := fun hzero =>
        h0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hzero) hlt)
      simp [h0, h0z]
  refine ⟨hz, ?_⟩
  rw [← hz, ZMod.val_natCast, Nat.mod_eq_of_lt]
  split_ifs
  · exact hq
  · exact hlt

private lemma eval_dyVrfExperimentAt_eq_sampleExp_mid (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    ProbComp.eval (dyVrfExperimentAt P (B n) n A isReal d) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δRaw =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun sRaw =>
          dyVrfCoreMid P B A n d isReal
            (δRaw : ZMod (P.G₀.order d)) (sRaw : ZMod (P.G₀.order d)) := by
  have ite_bind {α β : Type} (b : Bool) (p : PMF α) (f g : α → PMF β) :
      (if b then p.bind f else p.bind g) = p.bind fun a => if b then f a else g a := by
    cases b <;> rfl
  -- Phase 1: push `ProbComp.eval` through `dyWordKeyGen` and peel the two `sampleExp` draws.
  dsimp only [dyVrfExperimentAt, dyVrfRealExperiment, dyVrfIdealExperiment, dyWordKeyGen]
  rw [apply_ite ProbComp.eval]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ite_bind]
  peel_binds δRaw sRaw
  -- Phase 2: convert supported `Nat` draws `< order d` into `ZMod (order d)` casts.
  have h1q : 1 < P.G₀.order d := (P.G₀.prime_order d).one_lt
  obtain ⟨hδz, hval1⟩ :=
    clamp_zmod_cast_and_val h1q (P.G₀.lt_order_of_mem_support_sampleExp δRaw_mem)
  obtain ⟨hsz, hval2⟩ :=
    clamp_zmod_cast_and_val h1q (P.G₀.lt_order_of_mem_support_sampleExp sRaw_mem)
  -- Phase 3: align the post-choose real/ideal branching with `dyVrfCoreMid`.
  dsimp only [dyVrfCoreMid, dyVrfCoreBody]
  rw [hval1, hval2, P.G₀.smul_encode, P.G₁.smul_encode, hδz, hsz]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  congr 1
  funext ⟨choice, queried⟩
  by_cases hbad :
      (!(decide (choice.xStar < B n) && decide (choice.xStar < P.G₀.order d)) ||
        decide (choice.xStar ∈ queried)) = true
  · cases isReal <;> simp only [↓reduceIte, Bool.false_eq_true, hbad, ProbComp.eval_pure]
  · cases isReal
    · simp only [Bool.false_eq_true, ↓reduceIte, hbad]
      cases dyWordEvalWithProof P d _ _ choice.xStar
      · exact ProbComp.eval_pure false
      · simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
    · simp only [↓reduceIte, hbad]
      cases dyWordEvalWithProof P d _ _ choice.xStar
      · exact ProbComp.eval_pure false
      · rfl

private lemma dyVrfMid_core_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreMid P B A n d isReal δ₀ s)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreGame P B A n d isReal δ₀ s) ≤
      (B n : ℝ≥0) / P.G₀.order d := by
  let q := P.G₀.order d
  peel_binds δ₀
  rcases Nat.eq_zero_or_pos (B n) with hB0 | hBpos
  · have hL : ∀ s : ZMod q, dyVrfCoreMid P B A n d isReal δ₀ s = PMF.pure false := fun s => by
      dsimp only [dyVrfCoreMid, dyVrfCoreBody]
      simp [hB0, PMF.bind_const]
    have hR : ∀ s : ZMod q, dyVrfCoreGame P B A n d isReal δ₀ s = PMF.pure false := fun s => by
      dsimp only [dyVrfCoreGame, dyVrfCoreBody]
      simp [hB0, PMF.bind_const]
    simp_rw [hL, hR]
    rw [Game.advantage_self]
    exact zero_le
  · let bad : Finset (ZMod q) := (Finset.range (B n)).image fun j : ℕ => -(j : ZMod q)
    have hbad_card : bad.card ≤ B n := Finset.card_image_le.trans (by simp)
    -- Outside `bad`, `s ≠ 0` and `s + xStar ≠ 0` for every in-range challenge.
    have hagree : ∀ s, s ∉ bad →
        dyVrfCoreMid P B A n d isReal δ₀ s = dyVrfCoreGame P B A n d isReal δ₀ s := by
      intro s hs
      have hnobad : ¬ ∃ j ∈ Finset.range (B n), s + (j : ZMod q) = 0 := by
        rintro ⟨j, hj, hzero⟩
        exact hs (Finset.mem_image.mpr ⟨j, hj, (eq_neg_of_add_eq_zero_left hzero).symm⟩)
      have hs0 : s ≠ 0 := fun h0 =>
        hnobad ⟨0, Finset.mem_range.mpr hBpos, by simp [h0]⟩
      dsimp only [dyVrfCoreMid, dyVrfCoreGame, dyVrfCoreBody]
      simp only [hs0, hnobad, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext ⟨choice, queried⟩
      by_cases hres :
          !(choice.xStar < B n && choice.xStar < P.G₀.order d) ||
            decide (choice.xStar ∈ queried)
      · simp only [Bool.or_false, hres, ↓reduceIte]
      · have hbounds : choice.xStar < B n ∧ choice.xStar < P.G₀.order d := by
          by_contra hnot
          have hb :
              (decide (choice.xStar < B n) && decide (choice.xStar < P.G₀.order d)) = false := by
            rw [Bool.and_eq_false_iff]
            simpa [decide_eq_false_iff_not] using not_and_or.mp hnot
          simp [hb] at hres
        have hne : s + (choice.xStar : ZMod q) ≠ 0 :=
          fun h => hnobad ⟨choice.xStar, Finset.mem_range.mpr hbounds.1, h⟩
        have hev := dyWordEvalWithProof_eq_evalWithProof P d
          ⟨(if δ₀ = 0 then (1 : ZMod q) else δ₀).val, s.val⟩
          ((if δ₀ = 0 then (1 : ZMod q) else δ₀) • P.G₀.generator d)
          (P.G₁.encode d (s • P.G₁.generator d)) choice.xStar
        rw [ZMod.natCast_zmod_val] at hev
        simp only [hres, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rw [hev]
        simp only [hbounds.2, ne_eq, hs0, not_false_eq_true, and_self, ↓reduceIte,
          Params.evalWithProof, hne, Option.map_some]
    refine (Game.advantage_bind_uniformOfFintype_of_notMem_le bad _ _ hagree).trans ?_
    rw [ZMod.card]
    exact NNReal.coe_le_coe.mp (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbad_card)
      (Nat.cast_nonneg _))

private lemma dyVrfInner_core_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    Game.advantage
      (ProbComp.eval (dyVrfExperimentAt P (B n) n A isReal d))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreGame P B A n d isReal δ₀ s) ≤
      2 / 2 ^ n + (B n : ℝ≥0) / P.G₀.order d := by
  rw [eval_dyVrfExperimentAt_eq_sampleExp_mid]
  game_trans using [P.G₀.advantage_bind_sampleExp_pair_le n d (dyVrfCoreMid P B A n d isReal),
    dyVrfMid_core_advantage_le P B A n d isReal]

private lemma dyVrfCore_unif_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (hpos : 0 < B n) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreGame P B A n d isReal δ₀ s)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          dyVrfCoreUnif P B A n d isReal δ s) ≤
      (B n : ℝ≥0) / P.G₀.order d := by
  by_cases hBq : B n ≤ P.G₀.order d
  · refine (Game.advantage_bind_uniformOfFintype_of_notMem_le {0} _ _ ?_).trans ?_
    · intro δ hδ
      simp only [Finset.mem_singleton] at hδ
      peel_binds s
      dsimp only [dyVrfCoreGame, dyVrfCoreUnif]
      simp [hBq, hδ]
    · simp only [Finset.card_singleton, Nat.cast_one, ZMod.card]
      have h1B : (1 : ℝ) ≤ (B n : ℝ) := by exact_mod_cast hpos
      exact NNReal.coe_le_coe.mp (div_le_div_of_nonneg_right h1B (Nat.cast_nonneg _))
  · refine (Game.advantage_le_one _ _).trans ?_
    have hqle : (P.G₀.order d : ℝ) ≤ (B n : ℝ) := by exact_mod_cast (by omega : P.G₀.order d ≤ B n)
    have hqpos : (0 : ℝ) < P.G₀.order d := Nat.cast_pos.mpr (P.G₀.prime_order d).pos
    exact NNReal.coe_le_coe.mp ((le_div_iff₀ hqpos).mpr (by simpa using hqle))

private lemma dyVrfInner_coreUnif_per_desc (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (hpos : 0 < B n) (isReal : Bool) :
    Game.advantage
      (ProbComp.eval (dyVrfExperimentAt P (B n) n A isReal d))
      (dyVrfCoreUnifDesc P B A n d isReal) ≤
      2 / 2 ^ n + 2 * (B n : ℝ≥0) * (P.G₀.order d : ℝ≥0)⁻¹ := by
  unfold dyVrfCoreUnifDesc
  rw [← div_eq_mul_inv]
  game_trans using [dyVrfInner_core_advantage_le P B A n d isReal,
    dyVrfCore_unif_advantage_le P B A n d isReal hpos]

/-! ### Dyadic challenge guessing and concrete `q`-DBDHI advantage bound -/

/-- Conditioned `q`-DBDHI game for `dyVrfToQDBDHIDistinguisher P B A` at fixed group
descriptor `d`. -/
@[expose] noncomputable def qDbdhiAtDesc (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (ZMod q)).bind fun α =>
    (PMF.uniformOfFintype (ZMod q)).bind fun β =>
      if !(0 < B n && B n ≤ q) then PMF.pure false
      else
        (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
          if !(xGuess < B n) then PMF.pure false
          else
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
              qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β

private noncomputable def qDbdhiAtDescUnifR (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
  let q := P.G₀.order d
  if !(0 < B n && B n ≤ q) then PMF.pure false
  else
    (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
      if !(xGuess < B n) then PMF.pure false
      else
        (PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun α =>
            (PMF.uniformOfFintype (ZMod q)).bind fun β =>
              qDbdhiCore P degree B A n d isReal xGuess
                (if r₀.val = 0 then 1 else r₀.val) α β

private noncomputable def dyVrfGuessDesc (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) : Game :=
  let q := P.G₀.order d
  if !(0 < B n && B n ≤ q) then PMF.pure false
  else
    (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
      if !(xGuess < B n) then PMF.pure false
      else
        (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun s =>
            dyVrfCoreUnifAtGuess P B A n d isReal xGuess δ s

private lemma qDbdhiAtDesc_sampleExp_slice (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (xGuess : ℕ) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
            qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r₀ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            qDbdhiCore P degree B A n d isReal xGuess
              (if r₀.val = 0 then 1 else r₀.val) α β) ≤ 1 / 2 ^ n := by
  let q := P.G₀.order d
  have hcomm :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            qDbdhiCore P degree B A n d isReal xGuess (if r₀.val = 0 then 1 else r₀.val) α β) =
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (PMF.uniformOfFintype (ZMod q)).bind fun r₀ =>
            qDbdhiCore P degree B A n d isReal xGuess (if r₀.val = 0 then 1 else r₀.val) α β := by
    pmf_swap
  rw [hcomm]
  peel_binds α β
  have heqL :
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
        qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
        qDbdhiCore P degree B A n d isReal xGuess
          (if (rRaw : ZMod q).val = 0 then 1 else (rRaw : ZMod q).val) α β := by
    peel_binds rRaw
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (P.G₀.lt_order_of_mem_support_sampleExp rRaw_mem)]
  rw [heqL]
  exact P.G₀.advantage_bind_sampleExp_le n d fun r₀ =>
    qDbdhiCore P degree B A n d isReal xGuess (if r₀.val = 0 then 1 else r₀.val) α β

private lemma qDbdhiAtDesc_sampleExp_advantage_le (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    Game.advantage (qDbdhiAtDesc P degree B A n d isReal)
      (qDbdhiAtDescUnifR P degree B A n d isReal) ≤ 1 / 2 ^ n := by
  let q := P.G₀.order d
  dsimp only [qDbdhiAtDesc, qDbdhiAtDescUnifR]
  by_cases hcond : (0 < B n && B n ≤ P.G₀.order d) = true
  · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcommL :
        ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
              if !(xGuess < B n) then PMF.pure false
              else (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
                qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β) =
        (ProbComp.eval (ProbComp.sampleDyadicIndex (B n - 1))).bind fun xGuess =>
          (PMF.uniformOfFintype (ZMod q)).bind fun α =>
            (PMF.uniformOfFintype (ZMod q)).bind fun β =>
              if !(xGuess < B n) then PMF.pure false
              else (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rRaw =>
                qDbdhiCore P degree B A n d isReal xGuess (if rRaw = 0 then 1 else rRaw) α β := by
      pmf_swap
    rw [hcommL]
    peel_binds xGuess
    by_cases hx : xGuess < B n
    · simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact qDbdhiAtDesc_sampleExp_slice P degree B A n d isReal xGuess
    · simp [hx, PMF.bind_const]
  · simp [hcond, PMF.bind_const]

private lemma dyVrfGuessDesc_qDbdhiAtDesc_advantage_le (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) (hdeg : B n ≤ degree n) :
    Game.advantage (dyVrfGuessDesc P B A n d isReal) (qDbdhiAtDesc P degree B A n d isReal) ≤
      1 / 2 ^ n + (P.G₀.order d : ℝ≥0)⁻¹ := by
  have h1 :
      Game.advantage (dyVrfGuessDesc P B A n d isReal)
        (qDbdhiAtDescUnifR P degree B A n d isReal) ≤ (P.G₀.order d : ℝ≥0)⁻¹ := by
    dsimp only [dyVrfGuessDesc, qDbdhiAtDescUnifR]
    rhl_prob_le
    rhl_cond
    · rhl_pure
    · have hBq : B n ≤ P.G₀.order d := (by simpa [Bool.and_eq_true] using hp : _ ∧ _).2
      rhl_step
      rhl_cond
      · rhl_pure
      · exact Game.PRHL.approxCoupled_eq_iff_closeTo.mpr (Game.closeTo_iff_advantage_le.mpr (by
          rw [Game.advantage_comm]
          exact qDbdhiSlice_advantage_le P A n d isReal hBq hdeg (by simpa using hp)))
  game_trans using [h1, qDbdhiAtDesc_sampleExp_advantage_le P degree B A n d isReal]

private lemma ite_pure_false_bind {α : Type} (b : Bool) (p : PMF α) (f : α → Game) :
    (if b then PMF.pure false else p.bind f) =
      p.bind fun a => if b then PMF.pure false else f a := by
  cases b
  · rfl
  · exact (PMF.bind_const p (PMF.pure false)).symm

private lemma dyVrfGuess_sum_fin_eq (B M : ℕ) [NeZero M] (hBM : B ≤ M)
    (μ : PMF (WordChoice × List ℕ))
    (tail : WordChoice × List ℕ → Game) :
    ((PMF.uniformOfFintype (Fin M)).bind fun i =>
      if !(i.val < B) then PMF.pure false
      else μ.bind fun res =>
        if !(res.1.xStar < B) || decide (res.1.xStar ∈ res.2) || !(res.1.xStar == i.val) then
          PMF.pure false
        else tail res) true =
      (M : ℝ≥0∞)⁻¹ *
        (μ.bind fun res =>
          if !(res.1.xStar < B) || decide (res.1.xStar ∈ res.2) then PMF.pure false
          else tail res) true := by
  -- Phase 1: push the guess guard inside `μ.bind` and commute the uniform guess draw inward.
  simp_rw [ite_pure_false_bind]
  rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun ⟨choice, queried⟩ => ?_
  rw [mul_left_comm]
  congr 1
  -- Phase 2: for each valid `choice.xStar < B`, only the single index `i₀ = choice.xStar` survives.
  by_cases hbad : !(choice.xStar < B) || decide (choice.xStar ∈ queried)
  · simp [hbad, PMF.bind_const]
  · have hlt : choice.xStar < B := by
      by_contra h
      simp [h] at hbad
    let i₀ : Fin M := ⟨choice.xStar, lt_of_lt_of_le hlt hBM⟩
    simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, hlt]
    · intro i _ hne
      have hval : choice.xStar ≠ i.val := fun h => hne (Fin.ext h.symm)
      simp [beq_eq_false_iff_ne.mpr hval]
    · exact fun hmem => absurd (Finset.mem_univ i₀) hmem

private lemma dyVrfCoreUnifDesc_eq_pure_false (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool)
    (hcond : ¬ (0 < B n ∧ B n ≤ P.G₀.order d)) :
    dyVrfCoreUnifDesc P B A n d isReal = PMF.pure false := by
  dsimp only [dyVrfCoreUnifDesc]
  drop_uniform with δ
  drop_uniform with s
  rcases Nat.eq_zero_or_pos (B n) with h0 | hpos
  · dsimp only [dyVrfCoreUnif, dyVrfCoreBody]
    cases !(B n ≤ P.G₀.order d) || decide (δ = 0) ||
        decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      drop_uniform with p
      simp [h0]
    · rfl
  · have hnot : ¬ (B n ≤ P.G₀.order d) := fun h => hcond ⟨hpos, h⟩
    simp [dyVrfCoreUnif, dyVrfCoreBody, hnot]

private lemma dyVrfGuessDesc_apply_true_eq (P : PairingGroupFamily) (B : ℕ → ℕ)
    (A : VRFAdversary P) (n : ℕ) (d : P.G₀.Desc) (isReal : Bool) :
    dyVrfGuessDesc P B A n d isReal true =
      (dyadicSize (B n - 1) : ℝ≥0∞)⁻¹ * dyVrfCoreUnifDesc P B A n d isReal true := by
  by_cases hcond : (0 < B n && B n ≤ P.G₀.order d) = true
  · obtain ⟨hpos, hBq⟩ : 0 < B n ∧ B n ≤ P.G₀.order d := by
      simpa [Bool.and_eq_true] using hcond
    have hBM : B n ≤ dyadicSize (B n - 1) := by
      have hlt := lt_dyadicSize (B n - 1)
      omega
    have hlt_eq : ∀ x : ℕ,
        (decide (x < B n) && decide (x < P.G₀.order d)) = decide (x < B n) := fun x => by
      by_cases hx : x < B n
      · simp [hx, lt_of_lt_of_le hx hBq]
      · simp [hx]
    -- Phase 1: push the guess guard under the `(δ, s)` draws and commute `i` past both.
    dsimp only [dyVrfGuessDesc, dyVrfCoreUnifDesc]
    rw [hcond]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
    simp_rw [ite_pure_false_bind]
    rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun δ => ?_
    rw [mul_left_comm]
    congr 1
    rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun s => ?_
    rw [mul_left_comm]
    congr 1
    -- Phase 2: apply the single-surviving-guess identity inside non-aborted `(δ, s)` branches.
    by_cases houter :
        (!(B n ≤ P.G₀.order d) || decide (δ = 0) ||
          decide (∃ j ∈ Finset.range (B n), s + (j : ZMod (P.G₀.order d)) = 0)) = true
    · dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreUnif, dyVrfCoreBody]
      rw [houter]
      simp [PMF.bind_const]
    · simp only [Bool.not_eq_true] at houter
      dsimp only [dyVrfCoreUnifAtGuess, dyVrfCoreUnif, dyVrfCoreBody]
      simp only [houter, Bool.false_eq_true, ↓reduceIte, Bool.or_false, hlt_eq]
      exact dyVrfGuess_sum_fin_eq (B n) (dyadicSize (B n - 1)) hBM _ _
  · have hcond' : ¬ (0 < B n ∧ B n ≤ P.G₀.order d) := by
      simpa [Bool.and_eq_true] using hcond
    rw [dyVrfCoreUnifDesc_eq_pure_false P B A n d isReal hcond']
    dsimp only [dyVrfGuessDesc]
    simp [hcond]

/-- Decompose `P.qDbdhiRealGame` or `P.qDbdhiRandomGame` for `dyVrfToQDBDHIDistinguisher` as
`setup n` bound to `qDbdhiAtDesc P degree B A n · isReal`. -/
theorem qDbdhiGame_eq_bind_qDbdhiAtDesc (P : PairingGroupFamily) (degree B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ) (isReal : Bool) :
    (if isReal then P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n
     else P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n) =
      (setup n).bind fun d => qDbdhiAtDesc P degree B A n d isReal := by
  cases isReal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [qDbdhiRandomGame, qDbdhiAtDesc]
    peel_binds d α β
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      eval_dyVrfToQDBDHIDistinguisher P degree B A n d false α β
  · simp only [↓reduceIte]
    dsimp only [qDbdhiRealGame, qDbdhiAtDesc]
    peel_binds d α
    drop_uniform with β
    simpa only [↓reduceIte] using
      (eval_dyVrfToQDBDHIDistinguisher P degree B A n d true α β).symm

private lemma dyVrfCoreUnif_advantage_le_scaled (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ) :
    Game.advantage
      ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d true)
      ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d false) =
    (dyadicSize (B n - 1) : ℝ≥0) *
      Game.advantage
        ((setup n).bind fun d => dyVrfGuessDesc P B A n d true)
        ((setup n).bind fun d => dyVrfGuessDesc P B A n d false) := by
  let M : ℕ := dyadicSize (B n - 1)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (dyadicSize_pos (B n - 1))
  have hrel (isReal : Bool) :
      ((setup n).bind fun d => dyVrfGuessDesc P B A n d isReal) true =
        (M : ℝ≥0∞)⁻¹ * ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d isReal) true := by
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun d => ?_
    rw [dyVrfGuessDesc_apply_true_eq, ← mul_assoc, mul_comm (setup n d) _, mul_assoc]
  have h1 := hrel true
  have h0 := hrel false
  ennreal_to_real at h1 h0
  refine Game.advantage_eq_mul_of_sub_eq (c := (M : ℝ≥0)) ?_
  simp only [Game.coe_succProbability, h1, h0, NNReal.coe_natCast]
  rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]

private lemma dyVrfGame_eq_pure_false_of_zero (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ) (hB0 : B n = 0) (isReal : Bool) :
    (if isReal then dyVrfRealGame P B setup A n else dyVrfIdealGame P B setup A n) =
      PMF.pure false := by
  have hexp (d : P.G₀.Desc) :
      ProbComp.eval (dyVrfExperimentAt P (B n) n A isReal d) = PMF.pure false := by
    cases isReal <;>
    · dsimp only [dyVrfExperimentAt, dyVrfRealExperiment, dyVrfIdealExperiment]
      simp only [hB0, Nat.not_lt_zero, decide_false, Bool.false_and, Bool.not_false, Bool.true_or]
      simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_const]
  cases isReal <;>
    · simp only [↓reduceIte, Bool.false_eq_true, dyVrfRealGame, dyVrfIdealGame, Game.withSetup]
      drop_uniform with d
      exact hexp d

private lemma dyVrfGame_coreUnif_advantage_le (P : PairingGroupFamily) (B : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ) (hpos : 0 < B n) (isReal : Bool) :
    Game.advantage
      (if isReal then dyVrfRealGame P B setup A n else dyVrfIdealGame P B setup A n)
      ((setup n).bind fun d => dyVrfCoreUnifDesc P B A n d isReal) ≤
      2 / 2 ^ n +
        2 * (B n : ℝ≥0) * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hgame :
      (if isReal then dyVrfRealGame P B setup A n else dyVrfIdealGame P B setup A n) =
        (setup n).bind fun d => ProbComp.eval (dyVrfExperimentAt P (B n) n A isReal d) := by
    cases isReal <;> rfl
  rw [hgame]
  exact P.G₀.advantage_bind_le_add_mul_expected_inv_order (setup n)
    (2 / 2 ^ n) (2 * B n) _ _ fun d _ => dyVrfInner_coreUnif_per_desc P B A n d hpos isReal

private lemma dyVrfGuess_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ)
    (hdeg : B n ≤ degree n) :
    Game.advantage
      ((setup n).bind fun d => dyVrfGuessDesc P B A n d true)
      ((setup n).bind fun d => dyVrfGuessDesc P B A n d false) ≤
      2 / 2 ^ n + 2 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal +
        Game.advantage
          (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
          (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n) := by
  have hG (isReal : Bool) :
      Game.advantage
        ((setup n).bind fun d => dyVrfGuessDesc P B A n d isReal)
        ((setup n).bind fun d => qDbdhiAtDesc P degree B A n d isReal) ≤
        1 / 2 ^ n + 1 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal :=
    P.G₀.advantage_bind_le_add_mul_expected_inv_order (setup n) (1 / 2 ^ n) 1 _ _ fun d _ => by
      simpa only [one_mul] using
        dyVrfGuessDesc_qDbdhiAtDesc_advantage_le P degree B A n d isReal hdeg
  have hR := qDbdhiGame_eq_bind_qDbdhiAtDesc P degree B setup A n true
  have hI := qDbdhiGame_eq_bind_qDbdhiAtDesc P degree B setup A n false
  simp only [↓reduceIte, Bool.false_eq_true] at hR hI
  rw [hR, hI]
  game_trans using [hG true, le_rfl, hG false]

/-- Explicit single-parameter security bound reducing the distinguishing advantage between
`dyVrfRealGame` and `dyVrfIdealGame` (no post-challenge oracle queries) to the `q`-DBDHI
distinguishing advantage of `dyVrfToQDBDHIDistinguisher P B A` plus statistical and expected
inverse group-order error terms. -/
theorem dyVrf_advantage_le (P : PairingGroupFamily) {B degree : ℕ → ℕ}
    (setup : ℕ → PMF P.G₀.Desc) (A : VRFAdversary P) (n : ℕ)
    (hdeg : B n ≤ degree n) :
    Game.advantage (dyVrfRealGame P B setup A n) (dyVrfIdealGame P B setup A n) ≤
      4 / 2 ^ n +
        4 * (B n : ℝ≥0) * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal +
        (dyadicSize (B n - 1) : ℝ≥0) *
          (2 / 2 ^ n + 2 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal +
            Game.advantage
              (P.qDbdhiRealGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)
              (P.qDbdhiRandomGame degree setup (dyVrfToQDBDHIDistinguisher P B A) n)) := by
  by_cases hB0 : B n = 0
  · -- Degenerate empty domain: both real and ideal games output `false` identically.
    have hR := dyVrfGame_eq_pure_false_of_zero P B setup A n hB0 true
    have hI := dyVrfGame_eq_pure_false_of_zero P B setup A n hB0 false
    simp only [↓reduceIte, Bool.false_eq_true] at hR hI
    rw [hR, hI, Game.advantage_self]
    exact zero_le
  · -- Positive domain: combine real/ideal uniformization hops with the scaled guessing bound.
    have hpos : 0 < B n := Nat.pos_of_ne_zero hB0
    have hRle := dyVrfGame_coreUnif_advantage_le P B setup A n hpos true
    have hIle := dyVrfGame_coreUnif_advantage_le P B setup A n hpos false
    simp only [↓reduceIte, Bool.false_eq_true] at hRle hIle
    have hMid := mul_le_mul_of_nonneg_left (dyVrfGuess_advantage_le P setup A n hdeg)
      (zero_le : (0 : ℝ≥0) ≤ dyadicSize (B n - 1))
    rw [← dyVrfCoreUnif_advantage_le_scaled] at hMid
    game_trans using [hRle, hMid, hIle]

end Cslib.Crypto.DodisYampolskiyVRF

/-! ### Asymptotic `q`-DBDHI security theorem -/

namespace Cslib.Crypto.PairingGroupFamily

open Cslib.Crypto.DodisYampolskiyVRF
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-- Original pseudorandomness bound for a randomized-base word-level Dodis–Yampolskiy VRF on
`{0, ..., B n - 1}` with **no post-challenge oracle queries**, assuming `PairingGroupFamily.QDBDHI`
when `B` is computable in polynomial time in unary and `B n ≤ degree n` eventually (expected
inverse group order negligibility is derived directly from `QDBDHI`).

This is an original formalization inspired by Dodis and Yampolskiy (PKC 2005, Definition 1,
Definition 5, Section 4.2, and Theorem 2), with three material deviations:
1. **No post-challenge oracle queries:** `VRFAdversary.guess` receives `yStarWord` and `stateWord`
   only, with no evaluation oracle (unlike Definition 1(3) and Theorem 2's Guess stage).
2. **Randomized base in `pk`:** `dyWordKeyGen` puts fresh random nonzero scalars `δ • g₀` in
   `pk.baseWord` and `s • g₁` in `pk.pkWord` (`sk = ⟨δ, s⟩`) instead of a fixed global generator
   `g₀`, with `dyWordVerify` (over a `BiDecodablePairingGroupFamily`) checking canonical input
   range `x < order d`, canonical `G₀`/`G₁` membership, and rejecting `pk.baseWord = encode₀ d 0`
   and `pk.pkWord = encode₁ d 0`.
3. **Asymmetric / zero-inclusive `QDBDHI`:** `PairingGroupFamily.QDBDHI` exposes `α • g₁` in `G₁`,
   draws `α` from `ZMod q` (using `0⁻¹ = 0`) rather than `(ZMod q)ˣ`, and takes arbitrary `setup`.
-/
theorem QDBDHI.dyVrfPreChallengeSecure (P : PairingGroupFamily)
    {B degree : ℕ → ℕ} {setup : ℕ → PMF P.G₀.Desc}
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hdeg : ∀ᶠ n in Filter.atTop, B n ≤ degree n)
    (hQDBDHI : P.QDBDHI degree setup) :
    Game.Indistinguishable (dyVrfRealGame P B setup) (dyVrfIdealGame P B setup)
      VRFAdversary.IsPPT := by
  have hinv := hQDBDHI.negligible_expected_inv_order
  intro A hA
  have hadvQ := hQDBDHI _ (dyVrfToQDBDHIDistinguisher_isPPT P hB hA)
  have hle := hdeg.mono fun n hdegn => dyVrf_advantage_le P setup A n hdegn
  negligible eventually hle

end Cslib.Crypto.PairingGroupFamily
