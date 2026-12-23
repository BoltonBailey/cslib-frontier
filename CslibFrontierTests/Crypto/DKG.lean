/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Protocols.Threshold.DKG
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Distributed Key Generation: Concrete Boundary and Negative-Witness Tests

Concrete verified boundary tests and malicious-dealer refutations exercising
`Cslib.Crypto.Protocols.Threshold.DKG`:

* **2-of-3 `Π_sdkg` over `ZMod 7` (`g = 1`, `h = 3`):** zero-shift vs. nonzero-shift
  `tamperPhase2Zero` boundary on `Pedersen.verifyShare` / `Feldman.verifyShare`, discrete-log
  trapdoor collision `(s, s') = (3, 0)` (using `h = 3 • g`) passing Phase 1 while failing
  Phase 2, and under-sized `L = ∅` failure for `Feldman.interpCoeffCommit`.
* **`threshold = 0` (1-of-2) boundary over `ZMod 5`:** executable Phase-1 / Phase-2 checks and
  tampering at degree `0`, plus `Feldman.interpCoeffCommit` at `L = ∅`.
* **3-of-4 degree-2 boundary over `ZMod 11`:** under-sized `L' = {3}` failure at the quadratic
  coefficient `k = 2`.
* **Concrete distinguishers and `PerfectlySimulatedBy` refutations:** explicit `JointOutcome`
  evaluations for `keyConsistencyDistinguisher` and `disagreementDistinguisher`, advantage-`1`
  refutations of `PerfectlySimulatedBy` for every simulator under unchecked Phase-2 tampering
  (`not_perfectlySimulatedBy_uncheckedTamper`) and dealer equivocation
  (`not_perfectlySimulatedBy_equivocating`), plus `leakAllExec` refutations showing that a
  plaintext-leaking execution fails `PerfectlySimulatedBy` at `g = 0` for every simulator and at
  `g ≠ 0` for non-DL-inverting simulators (while an unbounded DL-inverting simulator can simulate it
  when `g ≠ 0`).
* **Complaint-based disqualification:** a dealer that tampers with its Phase-2 constant
  commitment is not qualified (`tamperPhase2Zero_notMem_qualified`), and the non-rushing,
  disqualify-on-complaint 2-of-3 `Π_sdkg` step over `ZMod 7` satisfies `PerfectlySimulatedBy` via
  `sdkgNonRushingDisqual_perfectlySimulatedBy`.
-/

namespace CslibFrontierTests.DKG

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.Threshold.DKG
open Cslib.Probability
open Finset

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### Malicious-dealer negative witnesses (test-only protocol variants) -/

section NegativeWitnesses

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Tamper with a dealer's broadcast by adding `shift : G` to its Phase-2 constant commitment
`phase2 0`, leaving `phase1` and all higher-degree Phase-2 commitments untouched. -/
private def tamperPhase2Zero {params : Params F Party} (b : DealerBroadcast params G)
    (shift : G) : DealerBroadcast params G where
  phase1 := b.phase1
  phase2 k := if k = 0 then b.phase2 0 + shift else b.phase2 k

private theorem sum_pow_smul_tamperPhase2Zero (params : Params F Party)
    (b : DealerBroadcast params G) (shift : G) (i : Party) :
    Feldman.evalCommit (tamperPhase2Zero b shift).phase2 (params.point i) =
      Feldman.evalCommit b.phase2 (params.point i) + shift := by
  simp only [Feldman.evalCommit, Fin.sum_univ_succ, tamperPhase2Zero, ↓reduceIte, Fin.val_zero,
    pow_zero, one_smul, Fin.succ_ne_zero]
  abel

/-- Tampering only with `phase2 0` leaves the Phase-1 Pedersen check intact. -/
theorem tamperPhase2Zero_phase1Holds (params : Params F Party) (g h : G)
    (coins : DealerCoins params) (shift : G) (i : Party) :
    Pedersen.verifyShare params g h (tamperPhase2Zero (coins.broadcast params g h) shift).phase1 i
      (share params coins.secretTail coins.secret i)
      (share params coins.blindTail coins.blind i) :=
  Pedersen.verifyShare_commit params g h coins.secretTail coins.secret coins.blindTail coins.blind i

/-- For any nonzero `shift ≠ 0`, `tamperPhase2Zero` breaks `Feldman.verifyShare` at every party
`i`. -/
theorem tamperPhase2Zero_not_phase2Holds (params : Params F Party) (g h : G)
    (coins : DealerCoins params) {shift : G} (hshift : shift ≠ 0) (i : Party) :
    ¬ Feldman.verifyShare params g (tamperPhase2Zero (coins.broadcast params g h) shift).phase2 i
      (share params coins.secretTail coins.secret i) := by
  intro hchk
  rw [Feldman.verifyShare, sum_pow_smul_tamperPhase2Zero] at hchk
  have hhon := Feldman.verifyShare_commit params g coins.secretTail coins.secret i
  rw [Feldman.verifyShare] at hhon
  change _ = Feldman.evalCommit (coins.broadcast params g h).phase2 (params.point i) at hhon
  rw [← hhon] at hchk
  exact hshift (add_left_cancel ((add_zero _).trans hchk)).symm

/-- Distinguisher returning `true` iff honest party `i`'s output satisfies `sk • g = vk i`. -/
private noncomputable def keyConsistencyDistinguisher [DecidableEq G] {View : Type*}
    {C : Finset Party} (g : G) (i : {p : Party // p ∉ C}) :
    Distinguisher Party G (Party → G) F View C :=
  fun outcome => PMF.pure (decide ((outcome.honest i).sk • g = (outcome.honest i).vk i.val))

private theorem idealGame_keyConsistency_eq_pure_true [Fintype F] [DecidableEq G]
    {View : Type*} (params : Params F Party) (g : G) {C : Finset Party}
    (sim : Simulator Party G (Party → G) F View C) (i : {p : Party // p ∉ C}) :
    idealGame (dlKeyGen params g) C sim (keyConsistencyDistinguisher g i) = PMF.pure true := by
  simp only [idealGame, idealExecution, dlKeyGen, dlKeyGenOf, KeyGenOutput.honestOutputs,
    keyConsistencyDistinguisher, PMF.bind_bind, PMF.bind_map, Function.comp_def, decide_true,
    PMF.bind_const]

private def mergeTestCoins [DecidableEq Party] {params : Params F Party} (Q C : Finset Party)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (honestCoins : {j : Party // j ∈ Q \ C} → DealerCoins params) :
    Q → DealerCoins params :=
  fun j =>
    if hjC : j.val ∈ C then
      corruptCoins ⟨j.val, Finset.mem_inter.mpr ⟨j.property, hjC⟩⟩
    else
      honestCoins ⟨j.val, Finset.mem_sdiff.mpr ⟨j.property, hjC⟩⟩

/-- Unchecked variant of `sdkgStaticRealExec` omitting Phase-2 verification: corrupt dealer
`jStar ∈ C` shifts its `phase2 0` by `shift`. -/
private noncomputable def uncheckedTamperRealExec [Fintype F] [DecidableEq Party]
    (params : Params F Party) (g h : G) (Q : Finset Party) (jStar : Party) (shift : G) :
    RealExecution Party G (Party → G) F
      (fun C => {j : Party // j ∈ Q ∩ C} → DealerCoins params)
      (fun C => SDKGView params G Q C) :=
  fun C corruptCoins =>
    (PMF.uniformOfFintype ({j : Party // j ∈ Q \ C} → DealerCoins params)).map fun honestCoins =>
      let allCoins := mergeTestCoins Q C corruptCoins honestCoins
      let bOf : Q → DealerBroadcast params G := fun j =>
        if j.val = jStar ∧ jStar ∈ C then
          tamperPhase2Zero ((allCoins j).broadcast params g h) shift
        else
          (allCoins j).broadcast params g h
      { view :=
          { broadcast := bOf
            corruptShares := fun j => (allCoins j).corruptShares params C }
        honest := fun i =>
          { pk := ∑ j : Q, (bOf j).phase2 0
            vk := fun p => ∑ j : Q, Feldman.evalCommit (bOf j).phase2 (params.point p)
            sk := ∑ j : Q, share params (allCoins j).secretTail (allCoins j).secret i.val } }

/-- When `jStar ∈ Q ∩ C` broadcasts `tamperPhase2Zero` with `shift ≠ 0` and Phase-2 checks are
omitted, `keyConsistencyDistinguisher g i` distinguishes from every simulator with advantage `1`. -/
theorem uncheckedTamper_dkgAdvantage_eq_one [Fintype F] [DecidableEq Party] [DecidableEq G]
    (params : Params F Party) (g h : G) (Q C : Finset Party) {jStar : Party}
    (hjStarQ : jStar ∈ Q) (hjStarC : jStar ∈ C) {shift : G} (hshift : shift ≠ 0)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (sim : Simulator Party G (Party → G) F (SDKGView params G Q C) C)
    (i : {p : Party // p ∉ C}) :
    dkgAdvantage (dlKeyGen params g) (uncheckedTamperRealExec params g h Q jStar shift)
      C corruptCoins sim (keyConsistencyDistinguisher g i) = 1 := by
  have hreal : realGame (uncheckedTamperRealExec params g h Q jStar shift) C corruptCoins
      (keyConsistencyDistinguisher g i) = PMF.pure false := by
    simp only [realGame, uncheckedTamperRealExec, keyConsistencyDistinguisher,
      PMF.bind_map, Function.comp_def]
    have hfalse : ∀ honestCoins : {j : Party // j ∈ Q \ C} → DealerCoins params,
        decide
          ((∑ j : Q, share params (mergeTestCoins Q C corruptCoins honestCoins j).secretTail
              (mergeTestCoins Q C corruptCoins honestCoins j).secret i.val) • g =
            ∑ j : Q, Feldman.evalCommit
              (if j.val = jStar ∧ jStar ∈ C then
                tamperPhase2Zero
                  ((mergeTestCoins Q C corruptCoins honestCoins j).broadcast params g h) shift
              else
                (mergeTestCoins Q C corruptCoins honestCoins j).broadcast params g h).phase2
              (params.point i.val)) = false := by
      intro honestCoins
      let allCoins := mergeTestCoins Q C corruptCoins honestCoins
      rw [decide_eq_false_iff_not]
      intro heq
      have hterm : ∀ j : Q,
          Feldman.evalCommit
            (if j.val = jStar ∧ jStar ∈ C then
              tamperPhase2Zero ((allCoins j).broadcast params g h) shift
            else
              (allCoins j).broadcast params g h).phase2 (params.point i.val) =
            share params (allCoins j).secretTail (allCoins j).secret i.val • g +
              if j = ⟨jStar, hjStarQ⟩ then shift else 0 := by
        intro j
        by_cases hj : j = ⟨jStar, hjStarQ⟩
        · simp only [hj, hjStarC, and_self, ↓reduceIte, sum_pow_smul_tamperPhase2Zero,
            DealerCoins.broadcast, Feldman.evalCommit_commit]
        · have hv : j.val ≠ jStar := fun h' => hj (Subtype.ext h')
          simp only [hv, false_and, ↓reduceIte, hj, add_zero, DealerCoins.broadcast,
            Feldman.evalCommit_commit]
      dsimp only [allCoins] at hterm
      simp_rw [hterm] at heq
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨jStar, hjStarQ⟩ : Q),
        Finset.sum_smul] at heq
      simp only [Finset.mem_univ, ↓reduceIte] at heq
      exact hshift (add_left_cancel ((add_zero _).trans heq)).symm
    simp_rw [hfalse]
    exact PMF.bind_const _ _
  rw [dkgAdvantage, hreal, idealGame_keyConsistency_eq_pure_true, Game.advantage_pure_false_left]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- Explicit refutation of `PerfectlySimulatedBy` (for every simulator `sim`) when Phase-2
verification is omitted and a corrupt dealer `jStar ∈ Q` shifts `phase2 0` by `shift ≠ 0`. -/
theorem not_perfectlySimulatedBy_uncheckedTamper [Fintype F] [DecidableEq Party]
    (params : Params F Party) (g h : G) (Q : Finset Party) {jStar iStar : Party}
    (hjStarQ : jStar ∈ Q) (hne : iStar ≠ jStar) (ht : 1 ≤ params.threshold)
    {shift : G} (hshift : shift ≠ 0)
    (sim : ∀ (C : Finset Party), C.card ≤ params.threshold →
      ({j : Party // j ∈ Q ∩ C} → DealerCoins params) →
      Simulator Party G (Party → G) F (SDKGView params G Q C) C) :
    ¬ PerfectlySimulatedBy params.threshold (dlKeyGen params g)
        (uncheckedTamperRealExec params g h Q jStar shift) sim := by
  classical
  intro hsec
  have hcard : ({jStar} : Finset Party).card ≤ params.threshold := by simpa using ht
  let adv : {j : Party // j ∈ Q ∩ {jStar}} → DealerCoins params := fun _ => ⟨0, 0, 0, 0⟩
  have hiNotMem : iStar ∉ ({jStar} : Finset Party) := by simpa [Finset.mem_singleton] using hne
  have h1 := uncheckedTamper_dkgAdvantage_eq_one params g h Q {jStar} hjStarQ
    (Finset.mem_singleton_self jStar) hshift adv (sim {jStar} hcard adv) ⟨iStar, hiNotMem⟩
  have h0 := hsec {jStar} hcard adv (keyConsistencyDistinguisher g ⟨iStar, hiNotMem⟩)
  rw [h0] at h1
  exact zero_ne_one h1

/-- Equivocation wrapper around a base DKG execution: when `jStar ∈ C`, adds `shift` to the `pk`
seen by `i₂` while leaving `i₁`'s view untouched. -/
private noncomputable def equivocatingRealExec {Adv View : Finset Party → Type*}
    (baseExec : RealExecution Party G (Party → G) F Adv View)
    (jStar i₂ : Party) (shift : G) :
    RealExecution Party G (Party → G) F Adv View :=
  fun C adv =>
    open scoped Classical in
    (baseExec C adv).map fun outcome =>
      { view := outcome.view
        honest := fun i =>
          let base := outcome.honest i
          if i.val = i₂ ∧ jStar ∈ C then
            ⟨base.pk + shift, base.vk, base.sk⟩
          else
            base }

/-- When `baseExec` makes honest parties `i₁` and `i₂` agree on `pk` across its support,
equivocating on `i₂` by `shift ≠ 0` gives `disagreementDistinguisher i₁ i₂` advantage `1`. -/
theorem equivocating_dkgAdvantage_eq_one [Fintype F] [DecidableEq G]
    {Adv View : Finset Party → Type*} (params : Params F Party) (g : G)
    (baseExec : RealExecution Party G (Party → G) F Adv View)
    (C : Finset Party) {jStar : Party} (hjStarC : jStar ∈ C)
    {i₁ i₂ : {p : Party // p ∉ C}} (hne : i₁.val ≠ i₂.val) {shift : G} (hshift : shift ≠ 0)
    (adv : Adv C) (sim : Simulator Party G (Party → G) F (View C) C)
    (hagree : ∀ outcome ∈ (baseExec C adv).support,
      (outcome.honest i₁).pk = (outcome.honest i₂).pk) :
    dkgAdvantage (dlKeyGen params g) (equivocatingRealExec baseExec jStar i₂.val shift)
      C adv sim (disagreementDistinguisher i₁ i₂) = 1 := by
  rw [← succProbability_disagreement_eq_dkgAdvantage]
  have hreal : realGame (equivocatingRealExec baseExec jStar i₂.val shift) C adv
      (disagreementDistinguisher i₁ i₂) = PMF.pure true := by
    rw [realGame, equivocatingRealExec, PMF.bind_map]
    have hconst : (baseExec C adv).bind (disagreementDistinguisher i₁ i₂ ∘ fun outcome =>
        { view := outcome.view
          honest := fun i =>
            let base := outcome.honest i
            open scoped Classical in
            if i.val = i₂.val ∧ jStar ∈ C then
              ⟨base.pk + shift, base.vk, base.sk⟩
            else
              base }) = (baseExec C adv).bind (fun _ => PMF.pure true) := by
      ext b
      simp only [PMF.bind_apply]
      refine tsum_congr fun outcome => ?_
      by_cases hp : (baseExec C adv) outcome = 0
      · simp [hp]
      · have hout : outcome ∈ (baseExec C adv).support := hp
        have hdis : (disagreementDistinguisher i₁ i₂
            { view := outcome.view
              honest := fun i =>
                let base := outcome.honest i
                open scoped Classical in
                if i.val = i₂.val ∧ jStar ∈ C then
                  ⟨base.pk + shift, base.vk, base.sk⟩
                else
                  base }) = PMF.pure true := by
          simp only [disagreementDistinguisher, hne, hjStarC, false_and, and_self, ↓reduceIte,
            hagree outcome hout]
          congr 1
          rw [decide_eq_true_iff]
          left
          exact fun heq => hshift (add_left_cancel ((add_zero _).trans heq)).symm
        simp only [Function.comp_def, hdis]
    rw [hconst, PMF.bind_const]
  rw [hreal]
  simp [Game.succProbability]

/-- Explicit refutation of `PerfectlySimulatedBy` (for every simulator `sim`) under corrupt-dealer
equivocation across two distinct honest parties `i₁ ≠ i₂` on
`sdkgStaticRealExec params g h Finset.univ`. -/
theorem not_perfectlySimulatedBy_equivocating [Fintype F] [DecidableEq Party]
    (params : Params F Party) (g h : G) {jStar i₁ i₂ : Party}
    (h1 : i₁ ≠ jStar) (h2 : i₂ ≠ jStar) (h12 : i₁ ≠ i₂) (ht : 1 ≤ params.threshold)
    {shift : G} (hshift : shift ≠ 0)
    (sim : ∀ (C : Finset Party), C.card ≤ params.threshold →
      ({j : Party // j ∈ Finset.univ ∩ C} → DealerCoins params) →
      Simulator Party G (Party → G) F (SDKGView params G Finset.univ C) C) :
    ¬ PerfectlySimulatedBy params.threshold (dlKeyGen params g)
        (equivocatingRealExec (sdkgStaticRealExec params g h Finset.univ) jStar i₂ shift) sim := by
  classical
  intro hsec
  have hcard : ({jStar} : Finset Party).card ≤ params.threshold := by simpa using ht
  let adv : {j : Party // j ∈ Finset.univ ∩ {jStar}} → DealerCoins params :=
    fun _ => ⟨0, 0, 0, 0⟩
  have hi₁ : i₁ ∉ ({jStar} : Finset Party) := by simpa [Finset.mem_singleton] using h1
  have hi₂ : i₂ ∉ ({jStar} : Finset Party) := by simpa [Finset.mem_singleton] using h2
  have hagree : ∀ outcome ∈ (sdkgStaticRealExec params g h Finset.univ {jStar} adv).support,
      (outcome.honest ⟨i₁, hi₁⟩).pk = (outcome.honest ⟨i₂, hi₂⟩).pk := by
    intro outcome hout
    have heq := sdkgStaticRealExec_eq_idealExecution params g h Finset.univ {jStar}
      (Finset.mem_univ i₁) hi₁ (le_of_lt params.threshold_lt_card) adv
    exact (honest_agree_of_eq (realExec := sdkgStaticRealExec params g h Finset.univ)
      heq hout ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩).left
  have hone := equivocating_dkgAdvantage_eq_one params g
    (sdkgStaticRealExec params g h Finset.univ) {jStar} (Finset.mem_singleton_self jStar)
    (i₁ := ⟨i₁, hi₁⟩) (i₂ := ⟨i₂, hi₂⟩) h12 hshift adv (sim {jStar} hcard adv) hagree
  have h0 := hsec {jStar} hcard adv (disagreementDistinguisher ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩)
  rw [h0] at hone
  exact zero_ne_one hone

/-- Insecure DKG execution broadcasting the master secret and every honest party's secret share in
plaintext even for `C = ∅`. -/
private noncomputable def leakAllExec [Fintype F] (params : Params F Party) (g : G) :
    RealExecution Party G (Party → G) F (fun _ => Unit) (fun _ => F × (Party → F)) :=
  fun C _ =>
    (PMF.uniformOfFintype (F × Randomness params)).map fun pair =>
      let out := dlKeyGenOf params g pair.fst pair.snd
      ⟨(pair.fst, out.sk), out.honestOutputs C⟩

/-- At `g = 0`, no simulator (even unbounded) can simulate `leakAllExec`: `corruptView ∅` carries
zero information about the honest shares, while `leakAllExec` reveals `out.sk i` in plaintext. -/
theorem not_perfectlySimulatedBy_leakAllExec_g_zero [Fintype F] (params : Params F Party)
    (i₀ : Party)
    (sim : ∀ (C : Finset Party), C.card ≤ params.threshold → Unit →
      Simulator Party G (Party → G) F (F × (Party → F)) C) :
    ¬ PerfectlySimulatedBy params.threshold (dlKeyGen params (0 : G))
        (leakAllExec params (0 : G)) sim := by
  classical
  intro hsec
  have heq := (dkgAdvantage_eq_zero_iff (dlKeyGen params (0 : G)) (leakAllExec params (0 : G))
    ∅ () (sim ∅ (Nat.zero_le _) ())).mp (hsec ∅ (Nat.zero_le _) ())
  let cv0 : CorruptKeyView Party G (Party → G) F ∅ :=
    ⟨0, fun _ => 0, fun c => (Finset.notMem_empty c.val c.property).elim⟩
  have hcv : ∀ s r, (dlKeyGenOf params (0 : G) s r).corruptView ∅ = cv0 := fun s r => by
    simp only [dlKeyGenOf, KeyGenOutput.corruptView, cv0, smul_zero]
    congr 1; funext c; exact (Finset.notMem_empty c.val c.property).elim
  have hsim0 : (0, share params 0 (0 : F)) ∈ (sim ∅ (Nat.zero_le _) () cv0).support := by
    have h : JointOutcome.mk ((0 : F), share params 0 (0 : F))
        ((dlKeyGenOf params (0 : G) 0 0).honestOutputs ∅) ∈
        (idealExecution (dlKeyGen params (0 : G)) ∅ (sim ∅ (Nat.zero_le _) ())).support := by
      rw [← heq, leakAllExec, PMF.mem_support_map_iff]
      exact ⟨(0, 0), PMF.mem_support_uniformOfFintype _, rfl⟩
    rw [idealExecution, PMF.mem_support_bind_iff] at h
    rcases h with ⟨out, hout, hmap⟩
    rw [dlKeyGen, PMF.mem_support_map_iff] at hout
    rcases hout with ⟨⟨s, r⟩, -, rfl⟩
    rw [PMF.mem_support_map_iff] at hmap
    rcases hmap with ⟨v, hv, hjeq⟩
    rw [hcv s r] at hv
    have hv_eq : v = (0, share params 0 (0 : F)) := congrArg JointOutcome.view hjeq
    rwa [← hv_eq]
  have hbad : JointOutcome.mk ((0 : F), share params 0 (0 : F))
      ((dlKeyGenOf params (0 : G) 1 0).honestOutputs ∅) ∈
      (leakAllExec params (0 : G) ∅ ()).support := by
    rw [heq, idealExecution, PMF.mem_support_bind_iff]
    refine ⟨dlKeyGenOf params (0 : G) 1 0, ?_, ?_⟩
    · rw [dlKeyGen, PMF.mem_support_map_iff]
      exact ⟨(1, 0), PMF.mem_support_uniformOfFintype _, rfl⟩
    · rw [PMF.mem_support_map_iff]
      exact ⟨(0, share params 0 (0 : F)), by rwa [hcv 1 0], rfl⟩
  rw [leakAllExec, PMF.mem_support_map_iff] at hbad
  rcases hbad with ⟨⟨s, r⟩, -, hjeq⟩
  have hvs : share params r s i₀ = 0 := by
    have h := congrFun (congrArg (fun o => o.view.2) hjeq) i₀
    simpa only [dlKeyGenOf, share_zero_randomness] using h
  have hhon : share params r s i₀ = 1 := by
    have h := congrArg (fun o => (o.honest ⟨i₀, Finset.notMem_empty i₀⟩).sk) hjeq
    simpa only [dlKeyGenOf, KeyGenOutput.honestOutputs, share_zero_randomness] using h
  exact zero_ne_one (hvs.symm.trans hhon)

/-- Even when `g ≠ 0`, `leakAllExec` is NOT simulated by a non-DL-inverting constant simulator
(whereas an unbounded discrete-log-inverting simulator WOULD simulate `leakAllExec` whenever
`g ≠ 0`, showing why `PerfectlySimulatedBy` must keep the simulator explicit). -/
theorem not_perfectlySimulatedBy_leakAllExec_const_sim [Fintype F] (params : Params F Party)
    (g : G) :
    ¬ PerfectlySimulatedBy params.threshold (dlKeyGen params g) (leakAllExec params g)
        (fun _ _ _ _ => PMF.pure (0, fun _ => 0)) := by
  intro hsec
  have heq := (dkgAdvantage_eq_zero_iff (dlKeyGen params g) (leakAllExec params g)
    ∅ () (fun _ => PMF.pure (0, fun _ => 0))).mp (hsec ∅ (Nat.zero_le _) ())
  have hmem : JointOutcome.mk ((1 : F), share params 0 (1 : F))
      ((dlKeyGenOf params g 1 0).honestOutputs ∅) ∈
      (idealExecution (dlKeyGen params g) ∅ (fun _ => PMF.pure (0, fun _ => 0))).support := by
    rw [← heq, leakAllExec, PMF.mem_support_map_iff]
    exact ⟨(1, 0), PMF.mem_support_uniformOfFintype _, rfl⟩
  rw [idealExecution, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨_, _, hmap⟩
  rw [PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨v, hv, hjeq⟩
  rw [PMF.mem_support_pure_iff] at hv
  have h10 : (0 : F) = 1 := congrArg (fun o => o.view.1) (hv ▸ hjeq)
  exact zero_ne_one h10

end NegativeWitnesses

/-! ### 2-of-3 boundary checks over `ZMod 7` -/

private def params3 : Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 7)
  point_nonzero i := by fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private def dealer0 : DealerCoins params3 :=
  ⟨2, ![4], 5, ![1]⟩

private def dealer2 : DealerCoins params3 :=
  ⟨4, ![5], 1, ![2]⟩

private def secretShares3 : Fin 3 → Fin 3 → ZMod 7
  | 0 => ![6, 3, 0]
  | 1 => ![4, 5, 6]
  | 2 => ![2, 0, 5]

private def blindShares3 : Fin 3 → Fin 3 → ZMod 7
  | 0 => ![6, 0, 1]
  | 1 => ![1, 0, 6]
  | 2 => ![3, 5, 0]

/-- Shifting `dealer2`'s `phase2 0` by `2 ≠ 0` preserves `Pedersen.verifyShare` while breaking
`Feldman.verifyShare`; shifting by `0` preserves `Feldman.verifyShare`. -/
theorem sdkg_zmod7_tamper_boundary :
    let bHon := dealer2.broadcast params3 (1 : ZMod 7) 3
    let bBad := tamperPhase2Zero bHon (2 : ZMod 7)
    let bZero := tamperPhase2Zero bHon (0 : ZMod 7)
    (∀ i : Fin 3, Pedersen.verifyShare params3 1 3 bBad.phase1 i
      (secretShares3 2 i) (blindShares3 2 i)) ∧
    (∀ i : Fin 3, ¬ Feldman.verifyShare params3 1 bBad.phase2 i (secretShares3 2 i)) ∧
    (∀ i : Fin 3, Feldman.verifyShare params3 1 bZero.phase2 i (secretShares3 2 i)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;>
    fin_cases i <;>
    simp only [Pedersen.verifyShare, Feldman.verifyShare, Feldman.evalCommit, tamperPhase2Zero,
      DealerCoins.broadcast, Pedersen.commit, Feldman.commit, dealer2, secretShares3, blindShares3,
      params3, smul_eq_mul] <;>
    decide

/-- Trapdoor collision test (`h = 3 • g` in `ZMod 7`): opening `dealer0`'s commitment at party `0`
with the forged pair `(3, 0)` instead of `(6, 6)` still passes `Pedersen.verifyShare`, whereas
`Feldman.verifyShare` rejects `3 ≠ 6`. -/
theorem sdkg_zmod7_trapdoor_phase1_passes_phase2_rejects :
    let b0 := dealer0.broadcast params3 (1 : ZMod 7) 3
    Pedersen.verifyShare params3 1 3 b0.phase1 0 (3 : ZMod 7) (0 : ZMod 7) ∧
    ¬ Feldman.verifyShare params3 1 b0.phase2 0 (3 : ZMod 7) ∧
    ¬ Pedersen.verifyShare params3 1 3 b0.phase1 0 (5 : ZMod 7) (6 : ZMod 7) ∧
    ¬ Feldman.verifyShare params3 1 b0.phase2 0 (5 : ZMod 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Pedersen.verifyShare, Feldman.verifyShare, Feldman.evalCommit,
      DealerCoins.broadcast, Pedersen.commit, Feldman.commit, dealer0, params3, Fin.val_zero,
      smul_eq_mul] <;>
    decide

/-- Under-sized node set `L = ∅` (`0 < 1 = threshold`) fails to recover degree-1 commitment `4`. -/
theorem sdkg_zmod7_interpCoeffCommit_undersized_boundary :
    Feldman.interpCoeffCommit params3 (∅ : Finset (Fin 3)) (2 : ZMod 7) (secretShares3 0) 1 =
      0 ∧
    Feldman.interpCoeffCommit params3 (∅ : Finset (Fin 3)) (2 : ZMod 7) (secretShares3 0) 1 ≠
      4 := by
  have hne : Finset.insertNone (∅ : Finset (Fin 3)) = {none} := by decide
  have hempty :
      Feldman.interpCoeffCommit params3 (∅ : Finset (Fin 3)) (2 : ZMod 7)
        (secretShares3 0) 1 = 0 := by
    simp only [Feldman.interpCoeffCommit, hne, Lagrange.basis, Finset.erase_singleton,
      Finset.prod_empty, Finset.sum_empty, add_zero, _root_.Polynomial.coeff_one]
    decide
  exact ⟨hempty, by rw [hempty]; decide⟩

/-! ### `threshold = 0` (1-of-2) boundary over `ZMod 5` -/

private def params2 : Params (ZMod 5) (Fin 2) where
  threshold := 0
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 5)
  point_nonzero i := by fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- At the `threshold = 0` boundary over `ZMod 5`, honest constant broadcasts verify, tampering by
`1` breaks `Feldman.verifyShare` while preserving `Pedersen.verifyShare`, and
`Feldman.interpCoeffCommit`
at `L = ∅` recovers `3`. -/
theorem sdkg_zmod5_threshold_zero_boundary :
    let c : DealerCoins params2 := ⟨3, ![], 4, ![]⟩
    let b := c.broadcast params2 (1 : ZMod 5) 2
    let bBad := tamperPhase2Zero b (1 : ZMod 5)
    (∀ i : Fin 2, Pedersen.verifyShare params2 1 2 b.phase1 i 3 4) ∧
    (∀ i : Fin 2, Feldman.verifyShare params2 1 b.phase2 i 3) ∧
    (∀ i : Fin 2, Pedersen.verifyShare params2 1 2 bBad.phase1 i 3 4) ∧
    (∀ i : Fin 2, ¬ Feldman.verifyShare params2 1 bBad.phase2 i 3) ∧
    Feldman.interpCoeffCommit params2 (∅ : Finset (Fin 2)) (3 : ZMod 5) (fun _ => 3) 0 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;>
      simp only [Pedersen.verifyShare, Feldman.evalCommit, DealerCoins.broadcast, Pedersen.commit,
        Feldman.commit, params2, smul_eq_mul] <;> decide
  · intro i; fin_cases i <;>
      simp only [Feldman.verifyShare, Feldman.evalCommit, DealerCoins.broadcast, Feldman.commit,
        params2, smul_eq_mul] <;> decide
  · intro i; fin_cases i <;>
      simp only [Pedersen.verifyShare, Feldman.evalCommit, tamperPhase2Zero, DealerCoins.broadcast,
        Pedersen.commit, Feldman.commit, params2, smul_eq_mul] <;> decide
  · intro i; fin_cases i <;>
      simp only [Feldman.verifyShare, Feldman.evalCommit, tamperPhase2Zero, DealerCoins.broadcast,
        Feldman.commit, params2, smul_eq_mul] <;> decide
  · have hne : Finset.insertNone (∅ : Finset (Fin 2)) = {none} := by decide
    simp [Feldman.interpCoeffCommit, hne, Lagrange.basis]

/-! ### Under-sized degree-2 boundary over `ZMod 11` -/

private def params4 : Params (ZMod 11) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 11)
  point_nonzero i := by fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private def quadSecretShares : Fin 4 → ZMod 11 :=
  ![6, 6, 1, 2]

/-- Under-sized `L' = {3}` (`1 < 2 = threshold`) fails to recover the degree-2 coefficient `3`,
producing `0 ≠ 3` at `k = 2`. -/
theorem sdkg_zmod11_interpCoeffCommit_undersized_boundary :
    Feldman.interpCoeffCommit params4 ({3} : Finset (Fin 4)) (1 : ZMod 11)
        quadSecretShares 2 = 0 ∧
    Feldman.interpCoeffCommit params4 ({3} : Finset (Fin 4)) (1 : ZMod 11)
        quadSecretShares 2 ≠ 3 := by
  have hdeg_le : ∀ x ∈ Finset.insertNone ({3} : Finset (Fin 4)),
      (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
        params4.pointOrZero x).natDegree ≤ 1 := by
    intro x hx
    have hcard : (Finset.insertNone ({3} : Finset (Fin 4))).card = 2 := by decide
    have hd := Lagrange.degree_basis
      (params4.pointOrZero_injective.injOn
        (s := ↑(Finset.insertNone ({3} : Finset (Fin 4))))) hx
    rw [hcard] at hd
    exact _root_.Polynomial.natDegree_le_of_degree_le (by simpa using hd.le)
  have hc0 : (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
      params4.pointOrZero none).coeff 2 = 0 :=
    _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_le_of_lt (hdeg_le none (by decide)) (by decide))
  have hc3 : (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
      params4.pointOrZero (some 3)).coeff 2 = 0 :=
    _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_le_of_lt (hdeg_le (some 3) (by decide)) (by decide))
  have hunder :
      Feldman.interpCoeffCommit params4 ({3} : Finset (Fin 4)) (1 : ZMod 11)
        quadSecretShares 2 = 0 := by
    rw [Feldman.interpCoeffCommit, Finset.sum_singleton]
    change (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
        params4.pointOrZero none).coeff 2 • (1 : ZMod 11) +
      (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
        params4.pointOrZero (some 3)).coeff 2 • quadSecretShares 3 = 0
    rw [hc0, hc3, zero_smul, zero_smul, add_zero]
  exact ⟨hunder, by rw [hunder]; decide⟩

/-! ### Concrete distinguisher evaluation witnesses over `ZMod 7` -/

/-- Concrete `JointOutcome` evaluation over `ZMod 7` for `keyConsistencyDistinguisher` and
`disagreementDistinguisher` on honest, tampered, and equivocated outcomes. -/
theorem sdkg_zmod7_distinguisher_witnesses :
    let C : Finset (Fin 3) := {2}
    have h0 : (0 : Fin 3) ∉ C := by decide
    have h1 : (1 : Fin 3) ∉ C := by decide
    let i0 : {p : Fin 3 // p ∉ C} := ⟨0, h0⟩
    let i1 : {p : Fin 3 // p ∉ C} := ⟨1, h1⟩
    let vkHon : Fin 3 → ZMod 7 := ![5, 1, 4]
    let vkTamper : Fin 3 → ZMod 7 := ![0, 3, 6]
    let honestOut : JointOutcome (Fin 3) (ZMod 7) (Fin 3 → ZMod 7) (ZMod 7) Unit C :=
      ⟨(), fun i => ⟨2, vkHon, vkHon i.val⟩⟩
    let tamperOut : JointOutcome (Fin 3) (ZMod 7) (Fin 3 → ZMod 7) (ZMod 7) Unit C :=
      ⟨(), fun i => ⟨4, vkTamper, vkHon i.val⟩⟩
    let equivOut : JointOutcome (Fin 3) (ZMod 7) (Fin 3 → ZMod 7) (ZMod 7) Unit C :=
      ⟨(), fun i => if i.val = 0 then ⟨2, vkHon, vkHon 0⟩ else ⟨4, vkHon, vkHon i.val⟩⟩
    keyConsistencyDistinguisher (1 : ZMod 7) i0 honestOut = PMF.pure true ∧
    disagreementDistinguisher i0 i1 honestOut = PMF.pure false ∧
    keyConsistencyDistinguisher (1 : ZMod 7) i0 tamperOut = PMF.pure false ∧
    disagreementDistinguisher i0 i1 tamperOut = PMF.pure false ∧
    disagreementDistinguisher i0 i1 equivOut = PMF.pure true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [keyConsistencyDistinguisher, smul_eq_mul, mul_one, decide_true]
  · simp only [disagreementDistinguisher, ne_eq, not_true_eq_false, or_self, decide_false]
  · simp only [keyConsistencyDistinguisher, smul_eq_mul, mul_one, Matrix.cons_val_zero]
    congr 1
  · simp only [disagreementDistinguisher, ne_eq, not_true_eq_false, or_self, decide_false]
  · simp only [disagreementDistinguisher, ne_eq, ↓reduceIte]
    congr 1

/-! ### Complaint-based disqualification -/

section Complaints

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- A dealer that sends honest shares but shifts its Phase-2 constant commitment by `shift ≠ 0` is
disqualified as soon as there is one honest party. -/
theorem tamperPhase2Zero_notMem_qualified (params : Params F Party) (g h : G) (C : Finset Party)
    (msgs : Party → DealerMessages params G) (coins : DealerCoins params) {shift : G}
    (hshift : shift ≠ 0) {i j : Party} (hi : i ∉ C)
    (hj : msgs j = { coins.messages params g h with
      broadcast := tamperPhase2Zero (coins.broadcast params g h) shift }) :
    j ∉ qualified params g h C msgs := by
  intro hmem
  simp only [qualified, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hchk := (hmem i hi).right
  rw [hj] at hchk
  exact tamperPhase2Zero_not_phase2Holds params g h coins hshift i hchk

end Complaints

/-- Explicit honest-dealer selector on `Fin 3` for any static coalition `C` of size `≤ 1`. -/
private def honestSelector3 (C : Finset (Fin 3)) (hC : C.card ≤ params3.threshold) :
    {p : Fin 3 // p ∉ C} :=
  if h0 : (0 : Fin 3) ∉ C then ⟨0, h0⟩
  else ⟨1, fun h1 => by
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact not_not.mp h0
      · exact h1
    have h2 : (2 : ℕ) ≤ C.card := (by decide : ({0, 1} : Finset (Fin 3)).card = 2) ▸
      Finset.card_le_card hsub
    exact absurd (h2.trans hC) (by decide)⟩

/-- The non-rushing, disqualify-on-complaint 2-of-3 `Π_sdkg` step over `ZMod 7` (`g = 1`, `h = 3`)
satisfies `PerfectlySimulatedBy` via `sdkgNonRushingDisqualSimulator` against every static
coalition of at most one party, whatever non-rushing messages its corrupt dealers send. -/
example :
    PerfectlySimulatedBy params3.threshold (dlKeyGen params3 (1 : ZMod 7))
      (sdkgNonRushingDisqualRealExec params3 (1 : ZMod 7) 3)
      (fun C hC corruptMsgs =>
        sdkgNonRushingDisqualSimulator params3 (1 : ZMod 7) 3 (honestSelector3 C hC).val
          corruptMsgs) :=
  sdkgNonRushingDisqual_perfectlySimulatedBy params3 one_ne_zero 3 (by decide) honestSelector3

end CslibFrontierTests.DKG
