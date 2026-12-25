/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BBGHIBE.Concrete
import CslibFrontier.Crypto.Computational.BonehFranklinIBE
import CslibFrontier.Crypto.Computational.Pairing.BDN.Concrete
import CslibFrontier.Crypto.Computational.Pairing.BDN.ForkingSecurity
import CslibFrontier.Crypto.Computational.Pairing.BGLS.Concrete
import CslibFrontier.Crypto.Computational.Pairing.BGLS.Distinct
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.NormNum.Prime

/-!
# Pairing-based multi-signature, aggregate-signature, and IBE tests

Consolidated finite-group checks for BDN forking & multi-signatures, BGLS aggregate &
distinct-message signatures, BBG HIBE, and Boneh–Franklin IBE.
-/

set_option linter.privateModule false

/-! ## BDNForking -/

section BDNForkingSection

namespace CslibFrontierTests.Crypto.BDNForking

open Cslib Cslib.Crypto Cslib.Crypto.BDN Cslib.Crypto.Protocols Cslib.Probability
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing

private abbrev d19 : PrimeDesc := ⟨19, by decide⟩

local instance (d : PrimeDesc) : Fact d.val.Prime := ⟨d.property⟩
local instance : Fact d19.val.Prime := ⟨d19.property⟩

/-- `Wins` boundary witnesses on `primePairing` at `d7`:
1. Rejects a duplicate key list `[3, 3]` (`¬ Nodup`).
2. Rejects a duplicate-free list `[2, 4]` missing `pk = 3`.
3. Rejects an already-signed message `[true] ∈ [[true]]`.
4. Accepts a duplicate-free list `[3, 4]` containing `pk = 3`, fresh message `[false]`, and valid
   weighted multi-signature. -/
example :
    let w : primePairing.G₁.Carrier d7 → ZMod (primePairing.G₀.order d7) := fun pk => pk + 1
    let h : primePairing.G₀.Carrier d7 := (5 : ZMod 7)
    let σDup : primePairing.G₀.Carrier d7 := (w 3 * 3 + w 3 * 3) • h
    let σMiss : primePairing.G₀.Carrier d7 := (w 2 * 2 + w 4 * 4) • h
    let σGood : primePairing.G₀.Carrier d7 := (w 3 * 3 + w 4 * 4) • h
    ¬ Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(3 : ZMod 7), 3], [false], σDup⟩, h, w⟩ [[true]] ∧
      ¬ Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(2 : ZMod 7), 4], [false], σMiss⟩, h, w⟩ [[true]] ∧
      ¬ Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(3 : ZMod 7), 4], [true], σGood⟩, h, w⟩ [[true]] ∧
      Wins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨⟨[(3 : ZMod 7), 4], [false], σGood⟩, h, w⟩ [[true]] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨_, _, _, hnd, _⟩
    exact (by decide : ¬ ([(3 : ZMod 7), 3]).Nodup) hnd
  · intro ⟨hmem, _, _⟩
    exact (by decide : (3 : ZMod 7) ∉ [(2 : ZMod 7), 4]) hmem
  · intro ⟨_, hfresh, _⟩
    exact hfresh List.mem_cons_self
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change primePairing.pair d7 _ (1 : ZMod 7) = primePairing.pair d7 _ _
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply,
      keyAgg]
    decide

/-- Concrete `(1, 1, 1)`-query plain-public-key `Forger` exercising all three oracle channels
(`Sign`, `H₀`, and `H₁`) and outputting a replayed signed message `[true]`. -/
private noncomputable def replayBdnForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Forger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (spec := Spec P d) (.inl [true])
    let _ ← OracleComp.query (spec := Spec P d) (.inr (.inl [false]))
    let w ← OracleComp.query (spec := Spec P d) (.inr (.inr [pk]))
    return ⟨[pk], [true], w pk • s⟩

private theorem replayBdnForger_spec (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] :
    let A := replayBdnForger P d
    A.CallBounded 1 1 1 ∧ eufCmaGame P d A true = 0 := by
  intro A
  have hcb : A.CallBounded 1 1 1 := fun pk _ =>
    ⟨((OracleComp.IsCostBounded.query (spec := Spec P d) (.inl [true])).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inl [false]))).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inr [pk]))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [signCost]),
     ((OracleComp.IsCostBounded.query (spec := Spec P d) (.inl [true])).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inl [false]))).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inr [pk]))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₀Cost]),
     ((OracleComp.IsCostBounded.query (spec := Spec P d) (.inl [true])).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inl [false]))).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := Spec P d) (.inr (.inr [pk]))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₁Cost])⟩
  have hzero : eufCmaGame P d A true = 0 := by
    by_contra hne
    have hmem : true ∈ (eufCmaGame P d A).support := (PMF.mem_support_iff _ _).mpr hne
    rw [eufCmaGame_eq] at hmem
    simp only [A, replayBdnForger, bdnRun, interp_norm, gameHandler, StateT.run] at hmem
    simp [Bind.bind, Pure.pure, StateT.bind, StateT.pure, Wins] at hmem
  exact ⟨hcb, hzero⟩

/-- Exercising all three oracle channels (`CallBounded 1 1 1`) and signing-query logging
(`eufCmaGame = 0` on a replayed message) on `primePairing` at `d7`. -/
example :
    let A := replayBdnForger primePairing d7
    A.CallBounded 1 1 1 ∧ eufCmaGame primePairing d7 A true = 0 := by
  have ⟨hcb, hzero⟩ := replayBdnForger_spec primePairing d7
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨hcb, by simpa only [hdec] using hzero⟩

/-- Concrete `(1, 1, 1)`-query `pk`-reading winning `Forger` on `primePairing` at `d19`: signs
`[true]`, hashes `H₀([false])`, queries `H₁([pk, pk + 1])`, and outputs a valid 2-signer BDN
multi-signature on the fresh message `[false]` with duplicate-free key list `[pk, pk + 1]`. -/
private noncomputable def winBdnForger : Forger primePairing d19 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let _ ← OracleComp.query (spec := Spec primePairing d19) (.inl [true])
    let h₁ ← OracleComp.query (spec := Spec primePairing d19) (.inr (.inl [false]))
    let pk' : primePairing.G₁.Carrier d19 := (pk : ZMod 19) + 1
    let w ← OracleComp.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))
    return ⟨[pk, pk'], [false], (w pk * (pk : ZMod 19) + w pk' * (pk' : ZMod 19)) • h₁⟩

private theorem winBdnForger_callBounded : winBdnForger.CallBounded 1 1 1 := fun pk _ =>
  let pk' : primePairing.G₁.Carrier d19 := (pk : ZMod 19) + 1
  ⟨((OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inl [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inl [false]))).bind
      fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [signCost]),
   ((OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inl [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inl [false]))).bind
      fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₀Cost]),
   ((OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inl [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inl [false]))).bind
      fun _ =>
    (OracleComp.IsCostBounded.query (spec := Spec primePairing d19) (.inr (.inr [pk, pk']))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp [hash₁Cost])⟩

private theorem eufCmaGame_winBdnForger_true :
    eufCmaGame primePairing d19 winBdnForger true = 1 := by
  have hfalse : eufCmaGame primePairing d19 winBdnForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (eufCmaGame primePairing d19 winBdnForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hpair : ∀ (x y : ZMod 19), primePairing.pair d19 x y = x * y := fun x y => by
      simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    have hne01 : ([false] : List Bool) ≠ [true] := by decide
    have ho₀ : ROMSignature.oracle (ZMod 19) [true] [] =
        (PMF.uniformOfFintype (ZMod 19)).map fun h₀ => (h₀, [([true], h₀)]) := by
      change (ROMSignature.oracle (ZMod 19) [true]).run [] = _
      rw [ROMSignature.run_oracle_of_lookup_eq_none rfl]
      rfl
    have ho₁ : ∀ h₀ : ZMod 19,
        ROMSignature.oracle (ZMod 19) [false] [([true], h₀)] =
          (PMF.uniformOfFintype (ZMod 19)).map fun h₁ =>
            (h₁, [([false], h₁), ([true], h₀)]) := fun h₀ => by
      change (ROMSignature.oracle (ZMod 19) [false]).run [([true], h₀)] = _
      rw [ROMSignature.run_oracle_of_lookup_eq_none (by simp [hne01])]
      rfl
    rw [eufCmaGame_eq] at hmem
    simp only [winBdnForger, bdnRun, interp_norm, gameHandler] at hmem
    simp only [StateT.run, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, w, hw, hfin⟩
    have hw_eq : w.2 = [([α • (1 : ZMod 19), α • 1 + 1], w.1)] := by
      simp only [ROMSignature.oracle, memoize, List.lookup_nil, pmf_norm] at hw
      supp_cases hw with ⟨w₀, hpair_w⟩
      rw [hpair_w]
    have hr₁ : ROMSignature.oracle (ZMod 19) [false] [([false], h₁), ([true], h₀)] =
        PMF.pure (h₁, [([false], h₁), ([true], h₀)]) :=
      ROMSignature.run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    rw [hw_eq] at hfin
    obtain ⟨_, h1eq, a₁, ha₁, hfin⟩ := hfin
    rw [hr₁, PMF.support_pure, Set.mem_singleton_iff] at h1eq
    subst h1eq
    simp only [ROMSignature.oracle, memoize, List.lookup, beq_self_eq_true,
      PMF.monad_pure_eq_pure, PMF.support_pure, Set.mem_singleton_iff] at ha₁
    subst ha₁
    have hα : (α : ZMod 19) ≠ α + 1 := fun h => by
      have : (1 : ZMod 19) = 0 := by linear_combination -h
      exact absurd this (by decide)
    have hwin : Wins (P := primePairing) (d := d19) (α • (1 : ZMod 19))
        ⟨⟨[α • (1 : ZMod 19), α • 1 + 1], [false],
          (w.1 (α • (1 : ZMod 19)) * (α • (1 : ZMod 19)) +
            w.1 (α • (1 : ZMod 19) + 1) * (α • (1 : ZMod 19) + 1)) • h₁⟩, h₁, w.1⟩ [[true]] := by
      refine ⟨List.mem_cons_self, by simp [hne01], List.cons_ne_nil _ _,
        by simp [List.nodup_cons, smul_eq_mul, mul_one, hα], ?_⟩
      change primePairing.pair d19 _ (1 : ZMod 19) = primePairing.pair d19 h₁ (keyAgg _ _)
      simp only [hpair, keyAgg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        smul_eq_mul, mul_one, add_zero]
      ring
    simp only [hwin, decide_true, Bool.false_eq_true] at hfin
  have hsum := (eufCmaGame primePairing d19 winBdnForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete `< 1` error-regime winning witness on `primePairing` at `d19` (`q = 19`):
`winBdnForger` wins `eufCmaGame` with probability `1` while the additive error terms in
`succProbability_eufCmaGame_le_coCdh` sum to `15.88 / 19 < 1`, forcing strictly positive co-CDH
success probability. -/
example :
    let coCdhGame := do
      let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d19))
      let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d19))
      let z ← forkCoCDHReduction winBdnForger (1 + 1 + 1 + 2) (1 + 1)
        ((PMF.uniformOfFintype (Fin (1 + 1))).map fun i => decide (i.val = 0))
        (α • primePairing.G₀.generator d19) (α • primePairing.G₁.generator d19)
        (β • primePairing.G₀.generator d19)
      return decide (z = (α * β) • primePairing.G₀.generator d19)
    winBdnForger.CallBounded 1 1 1 ∧
      eufCmaGame primePairing d19 winBdnForger true = 1 ∧
      2.72 * ((1 : ℕ) + 1 : ℝ) * ((1 + 1 : ℝ) / primePairing.G₀.order d19) +
        ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) < 1 ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (((1 + 1 : ℝ) / primePairing.G₀.order d19) +
        Real.sqrt ((1 + 1 : ℝ) * Game.succProbability coCdhGame)) +
        ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) ∧
      (0 : ℝ) < Game.succProbability coCdhGame := by
  intro coCdhGame
  have h1 := eufCmaGame_winBdnForger_true
  have hsucc : Game.succProbability (eufCmaGame primePairing d19 winBdnForger) = 1 := by
    simp [Game.succProbability, h1]
  have hdec : ∀ (a b : ZMod d19.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d19 a b) =
        @decide (a = b) (ZMod.decidableEq d19.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  have hcdh : (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (((1 + 1 : ℝ) / primePairing.G₀.order d19) +
      Real.sqrt ((1 + 1 : ℝ) * Game.succProbability coCdhGame)) +
      ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) := by
    have h := succProbability_eufCmaGame_le_coCdh winBdnForger winBdnForger_callBounded
    rw [hsucc] at h
    simpa only [coCdhGame, hdec, NNReal.coe_one, Nat.cast_one] using h
  have herr : 2.72 * ((1 : ℕ) + 1 : ℝ) * ((1 + 1 : ℝ) / primePairing.G₀.order d19) +
      ((1 + 1 + 1 + 2 : ℝ) / primePairing.G₀.order d19) < 1 := by
    have hq : (primePairing.G₀.order d19 : ℝ) = 19 := by norm_num [primePairing, d19]
    rw [hq]
    norm_num
  have hpos : (0 : ℝ) < Game.succProbability coCdhGame := by
    by_contra hle
    have hzero : (Game.succProbability coCdhGame : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle) (NNReal.coe_nonneg _)
    rw [hzero, mul_zero, Real.sqrt_zero, add_zero] at hcdh
    linarith
  exact ⟨winBdnForger_callBounded, h1, herr, hcdh, hpos⟩

end CslibFrontierTests.Crypto.BDNForking

end BDNForkingSection

/-! ## BDNMultiSig -/

section BDNMultiSigSection

namespace CslibFrontierTests.Crypto.BDNMultiSig

open Cslib Cslib.Crypto Cslib.Crypto.BDN Cslib.Probability
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped ENNReal NNReal

/-- Self-pairing `e(x, y) = x * y` on `ZMod 11`. -/
private abbrev e11 : ZMod 11 →ₗ[ZMod 11] ZMod 11 →ₗ[ZMod 11] ZMod 11 :=
  LinearMap.mul (ZMod 11) (ZMod 11)

local instance (d : PrimeDesc) : Fact d.val.Prime := ⟨d.property⟩

/-- Honest 3-signer share aggregation and weighted aggregation of plain BLS signatures both verify
over `ZMod 11`, yield a nonzero aggregate key, remain invariant under permutation, and reject a
tampered signature. -/
example :
    let a : ZMod 11 → List (ZMod 11) → ZMod 11 := fun pk _ => pk + 2
    let sks : List (ZMod 11) := [3, 5, 7]
    let L := sks.map (· • (1 : ZMod 11))
    let σ := (sks.map fun sk => sign a sk (sk • 1) L 4).sum
    multiVerify e11 1 a L 4 σ ∧
      multiVerify e11 1 a L 4 (aggregateWeighted a L (sks.map (· • (4 : ZMod 11)))) ∧
      multiVerify e11 1 a [7, 3, 5] 4 σ ∧
      ¬ multiVerify e11 1 a L 4 (σ + 1) ∧
      keyAgg a L ≠ 0 := by
  intro a sks L σ
  have hhon : multiVerify e11 1 a L 4 σ := multiVerify_honest e11 1 a sks 4
  have hperm : L.Perm [7, 3, 5] := by decide
  refine ⟨hhon, ?_, (multiVerify_perm e11 1 hperm (fun _ _ => rfl) 4 σ).mp hhon,
    by decide, by decide⟩
  exact multiVerify_weighted_of_verify e11 1 a L 4 _ (by decide) (by decide)

/-- Standalone `plainMultiVerify` positive and negative boundary witnesses over `ZMod 11`:
1. Accepts honest `[3, 5, 7]`, weighted aggregation, and permutation `[7, 3, 5]`.
2. Rejects empty `[]`, duplicate `[3, 3]`, and `List.replicate 11 3` with `σ = 0`, even though
   the raw pairing equation `multiVerify` accepts all three. -/
example :
    let a : ZMod 11 → List (ZMod 11) → ZMod 11 := fun pk _ => pk + 2
    let sks : List (ZMod 11) := [3, 5, 7]
    let L := sks.map (· • (1 : ZMod 11))
    let σ := (sks.map fun sk => sign a sk (sk • 1) L 4).sum
    plainMultiVerify e11 1 a L 4 σ ∧
      plainMultiVerify e11 1 a L 4 (aggregateWeighted a L (sks.map (· • (4 : ZMod 11)))) ∧
      plainMultiVerify e11 1 a [7, 3, 5] 4 σ ∧
      multiVerify e11 1 a [] 4 0 ∧ ¬ plainMultiVerify e11 1 a [] 4 0 ∧
      multiVerify e11 1 a [(3 : ZMod 11), 3] 4 ((a 3 [3, 3] * 3 + a 3 [3, 3] * 3) • (4 : ZMod 11)) ∧
      ¬ plainMultiVerify e11 1 a [(3 : ZMod 11), 3] 4
        ((a 3 [3, 3] * 3 + a 3 [3, 3] * 3) • (4 : ZMod 11)) ∧
      multiVerify e11 1 a (List.replicate 11 (3 : ZMod 11)) 4 0 ∧
      ¬ plainMultiVerify e11 1 a (List.replicate 11 (3 : ZMod 11)) 4 0 := by
  intro a sks L σ
  have hhon : plainMultiVerify e11 1 a L 4 σ :=
    plainMultiVerify_honest e11 1 a sks 4 (by decide) (by decide)
  have hperm : L.Perm [7, 3, 5] := by decide
  refine ⟨hhon,
    plainMultiVerify_weighted_of_verify e11 1 a L 4 _ (by decide) (by decide) (by decide)
      (by decide),
    (plainMultiVerify_perm e11 1 hperm (fun _ _ => rfl) 4 σ).mp hhon,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Non-degenerate unweighted rogue-key forgery over `ZMod 11` (`pk₁ = 3`, `β = 5`, `pk₂ = 2 ≠ 3`,
`h = 4`, `σ = 9`) and `β = 0` key cancellation (`pk₂ = 8 = -3`, `keyAgg = 0`), contrasted with
exact uniformity on `ZMod 11` for both 2-key and 3-key duplicate-free lists under a uniform weight
for `pk₁ = 3`. -/
example :
    multiVerify e11 1 (fun _ _ => 1) [3, 2] 4 9 ∧
      keyAgg (fun _ _ => (1 : ZMod 11)) [(3 : ZMod 11), -3] = 0 ∧
      ((PMF.uniformOfFintype (ZMod 11)).map fun a₁ =>
        keyAgg (fun pk _ => Function.update (fun _ => (6 : ZMod 11)) (3 : ZMod 11) a₁ pk)
          [(3 : ZMod 11), 2]) = PMF.uniformOfFintype (ZMod 11) ∧
      ((PMF.uniformOfFintype (ZMod 11)).map fun a₁ =>
        keyAgg (fun pk _ => Function.update (fun pk : ZMod 11 => pk + 1) (3 : ZMod 11) a₁ pk)
          [(3 : ZMod 11), 2, 7]) = PMF.uniformOfFintype (ZMod 11) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact uniform_keyAgg (by simp) (by decide) (by decide) (by decide +revert) _
  · exact uniform_keyAgg (by simp) (by decide) (by decide) (by decide +revert) _

/-- Necessity of `pk₁ ≠ 0` in `uniform_keyAgg`: when `pk₁ = 0` and all other weights are `0`, the
aggregate key hits `0` with probability `1 ≠ 1 / 11`. -/
example :
    ((PMF.uniformOfFintype (ZMod 11)).map fun a₁ =>
      keyAgg (fun pk _ => Function.update (fun _ => (0 : ZMod 11)) (0 : ZMod 11) a₁ pk)
        [(0 : ZMod 11), 2]) 0 = 1 := by
  have h20 : (2 : ZMod 11) ≠ 0 := by decide
  have hconst : (fun a₁ : ZMod 11 =>
      keyAgg (fun pk _ => Function.update (fun _ => (0 : ZMod 11)) (0 : ZMod 11) a₁ pk)
        [(0 : ZMod 11), 2]) = fun _ => 0 :=
    funext fun a₁ => by simp [keyAgg, Function.update, h20]
  rw [hconst]
  simp only [PMF.map, Function.comp_def, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

/-- KOSK extraction with multiplicity `c = 2` and two co-signers (`sks = [4, 7]`) over `ZMod 11`,
recovering a valid plain BLS signature for `pk = 3`. -/
example :
    let pk : ZMod 11 := 3
    let sks : List (ZMod 11) := [4, 7]
    let h : ZMod 11 := 5
    let σ : ZMod 11 := (2 * 3 + 4 + 7) • h
    e11 ((2 : ZMod 11)⁻¹ • (σ - (sks.map (· • h)).sum)) 1 = e11 h pk := by
  intro pk sks h σ
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hperm : [4, 3, 7, 3].Perm (List.replicate 2 pk ++ sks.map (· • (1 : ZMod 11))) := by
    decide +revert
  exact koskExtract_verify e11 1 hperm (by decide +revert) (by decide +revert)

/-- `forkExtract_coCdh` on `primePairing` at `d7` (`p = 7`, `α = 3`, `β = 5`, co-signer `2`, weights
`2` vs `6` at `pk* = 3`). -/
example :
    let a₁ : primePairing.G₁.Carrier d7 → List (primePairing.G₁.Carrier d7) →
        ZMod (primePairing.G₀.order d7) := fun pk _ => if pk = (3 : ZMod 7) then 2 else 4
    let a₂ : primePairing.G₁.Carrier d7 → List (primePairing.G₁.Carrier d7) →
        ZMod (primePairing.G₀.order d7) := fun pk _ => if pk = (3 : ZMod 7) then 6 else 4
    let L : List (primePairing.G₁.Carrier d7) := [(3 : ZMod 7), (2 : ZMod 7)]
    let σ₁ : primePairing.G₀.Carrier d7 := (1 : ZMod 7) • (5 : ZMod 7) • keyAgg a₁ L
    let σ₂ : primePairing.G₀.Carrier d7 := (2 : ZMod 7) • (5 : ZMod 7) • keyAgg a₂ L
    (a₁ (3 : ZMod 7) L - a₂ (3 : ZMod 7) L)⁻¹ •
      ((1 : ZMod 7)⁻¹ • σ₁ - (2 : ZMod 7)⁻¹ • σ₂) =
        ((3 : ZMod 7) * (5 : ZMod 7)) • primePairing.G₀.generator d7 := by
  intro a₁ a₂ L σ₁ σ₂
  have hpair : ∀ (x y : ZMod 7), primePairing.pair d7 x y = x * y := fun x y => by
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
  have h3 : (3 : ZMod 7) • primePairing.G₁.generator d7 = (3 : ZMod 7) := mul_one _
  have hLnd : L.Nodup := by decide
  have hLmem : (3 : ZMod 7) • primePairing.G₁.generator d7 ∈ L := by rw [h3]; simp [L]
  have hdiff : a₁ ((3 : ZMod 7) • primePairing.G₁.generator d7) L ≠
      a₂ ((3 : ZMod 7) • primePairing.G₁.generator d7) L := by
    rw [h3]; simp only [a₁, a₂, ↓reduceIte]; decide
  refine forkExtract_coCdh primePairing d7 (α := 3) (β := 5) (r₁ := 1) (r₂ := 2)
    hLnd hLmem (fun x _ hx => by rw [h3] at hx; simp [a₁, a₂, hx]) hdiff
    (by decide) (by decide) ?_ ?_
  · change primePairing.pair d7 σ₁ (1 : ZMod 7) =
      primePairing.pair d7 ((1 : ZMod 7) * ((5 : ZMod 7) * 1)) (keyAgg a₁ L)
    rw [hpair, hpair]
    change (1 : ZMod 7) * (5 * keyAgg a₁ L) * 1 = 1 * (5 * 1) * keyAgg a₁ L
    ring
  · change primePairing.pair d7 σ₂ (1 : ZMod 7) =
      primePairing.pair d7 ((2 : ZMod 7) * ((5 : ZMod 7) * 1)) (keyAgg a₂ L)
    rw [hpair, hpair]
    change (2 : ZMod 7) * (5 * keyAgg a₂ L) * 1 = 2 * (5 * 1) * keyAgg a₂ L
    ring

/-- `KoskWins` boundary checks on `primePairing` at `d7`: rejects a replayed signed message and
multiplicity `7 ≡ 0 (mod 7)`, and accepts a fresh message with a valid unweighted multi-signature
for multiplicity `2` and one known co-signer `sk = 4`. -/
example :
    ¬ KoskWins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨2, [4], [true], (2 * 3 + 4 : ZMod 7) • (5 : ZMod 7)⟩ (5 : ZMod 7) [[true]] ∧
      ¬ KoskWins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨7, [4], [false], (4 : ZMod 7) • (5 : ZMod 7)⟩ (5 : ZMod 7) [[true]] ∧
      KoskWins (P := primePairing) (d := d7) (3 : ZMod 7)
        ⟨2, [4], [false], (2 * 3 + 4 : ZMod 7) • (5 : ZMod 7)⟩ (5 : ZMod 7) [[true]] := by
  refine ⟨by simp [KoskWins], ?_, ?_⟩
  · intro ⟨h7, _, _⟩
    exact h7 (by decide)
  · refine ⟨by decide, by decide, ?_⟩
    change primePairing.pair d7 ((2 * 3 + 4 : ZMod 7) * 5) (1 : ZMod 7) =
      primePairing.pair d7 5 ((1 : ZMod 7) * 3 + ((1 : ZMod 7) * 3 + ((1 : ZMod 7) * (4 * 1) + 0)))
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    ring

/-- Concrete `(1, 2)`-query `KoskForger` that hashes `[false]`, signs `[true]`, hashes `[true]`,
and replays the signed message `[true]` with multiplicity `2` and one known co-signer `sk = 4`. -/
private noncomputable def replayForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    KoskForger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := do
    let _ ← OracleComp.query (.inr [false])
    let s ← OracleComp.query (.inl [true])
    let h ← OracleComp.query (.inr [true])
    return ⟨2, [4], [true],
      (2 : ZMod (P.G₀.order d)) • s + (4 : ZMod (P.G₀.order d)) • h⟩

private theorem replayForger_spec (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    let A := replayForger P d
    A.CallBounded 1 2 ∧ (koskToBls A).CallBounded 1 3 ∧ koskGame P d A true = 0 := by
  intro A
  have hcb : A.CallBounded 1 2 := fun _ _ =>
    ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [true])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
     ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [true])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩
  have hzero : koskGame P d A true = 0 := by
    by_contra hne
    have hmem : true ∈ (koskGame P d A).support := (PMF.mem_support_iff _ _).mpr hne
    rw [koskGame_eq] at hmem
    simp only [A, replayForger, interp_norm, handler, StateT.run] at hmem
    simp [Bind.bind, Pure.pure, StateT.bind, StateT.pure, KoskWins] at hmem
  exact ⟨hcb, hcb.koskToBls, hzero⟩

/-- Exercising signing-query logging, hash querying, `koskToBls` query overhead, and `koskGame = 0`
on a replayed signature on `primePairing` at `d7`. -/
example :
    let A := replayForger primePairing d7
    A.CallBounded 1 2 ∧ (koskToBls A).CallBounded 1 3 ∧ koskGame primePairing d7 A true = 0 := by
  have ⟨hcb, hto, hzero⟩ := replayForger_spec primePairing d7
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨hcb, hto, by simpa only [hdec] using hzero⟩

/-- Concrete `(1, 1)`-query `pk`-reading winning `KoskForger` on `primePairing` at `d7`: signs
`[false]`, hashes `[true]`, and outputs a valid unweighted multi-signature on `[true]` for
multiplicity `2` and known co-signer `sk = 4` using `pk = α • 1 = α` in `ZMod 7`. -/
private noncomputable def winKoskForger : KoskForger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let _ ← OracleComp.query (.inl [false])
    let h ← OracleComp.query (.inr [true])
    return ⟨2, [4], [true], (2 * (pk : ZMod 7) + 4) • h⟩

private theorem winKoskForger_callBounded : winKoskForger.CallBounded 1 1 := fun _ _ =>
  ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide),
   ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩

private theorem koskGame_winKoskForger_true :
    koskGame primePairing d7 winKoskForger true = 1 := by
  have hfalse : koskGame primePairing d7 winKoskForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (koskGame primePairing d7 winKoskForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hne01 : ([true] : List Bool) ≠ [false] := by decide
    have ho₀ : oracle (ZMod 7) [false] [] =
        (PMF.uniformOfFintype (ZMod 7)).map fun h₀ => (h₀, [([false], h₀)]) := by
      change (oracle (ZMod 7) [false]).run [] = _
      rw [run_oracle_of_lookup_eq_none rfl]
      rfl
    have ho₁ : ∀ h₀ : ZMod 7,
        oracle (ZMod 7) [true] [([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₁ =>
            (h₁, [([true], h₁), ([false], h₀)]) := fun h₀ => by
      change (oracle (ZMod 7) [true]).run [([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne01])]
      rfl
    rw [koskGame_eq] at hmem
    simp only [winKoskForger, interp_norm, handler, PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, hfin⟩
    have hr₁ : oracle (ZMod 7) [true] [([true], h₁), ([false], h₀)] =
        PMF.pure (h₁, [([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    have hwin : KoskWins (P := primePairing) (d := d7) α
        ⟨2, [4], [true], (2 * α + 4) * h₁⟩ h₁ [[false]] := by
      refine ⟨?_, ?_, ?_⟩
      · change (2 : ZMod 7) ≠ 0
        decide
      · change ([true] : List Bool) ∉ [[false]]
        decide
      · change primePairing.pair d7 ((2 * α + 4) * h₁) (1 : ZMod 7) =
          primePairing.pair d7 h₁ ((1 : ZMod 7) * α +
            ((1 : ZMod 7) * α + ((1 : ZMod 7) * (4 * 1) + 0)))
        simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
        ring
    simp only [hr₁, pmf_norm, PMF.support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨_, rfl, hfin⟩ := hfin
    simp only [smul_eq_mul, mul_one, decide_eq_false_iff_not, Bool.false_eq] at hfin
    exact hfin hwin
  have hsum := (koskGame primePairing d7 winKoskForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete `pk`-reading winning witness on `primePairing` at `d7`: `winKoskForger` calls both
`Sign` and `H₀`, satisfies `KoskForger.CallBounded 1 1` (and `(koskToBls winKoskForger)` satisfies
`CallBounded 1 2`), wins `koskGame` with probability `1`, and gives positive LHS `1` in both
`succProbability_koskGame_le_single` and `succProbability_koskGame_le_coCdh`. -/
example :
    winKoskForger.CallBounded 1 1 ∧
      (koskToBls winKoskForger).CallBounded 1 2 ∧
      koskGame primePairing d7 winKoskForger true = 1 ∧
      (1 : NNReal) ≤ Game.succProbability
        (eufCmaGame (primePairing.blsTypedROMScheme d7) (koskToBls winKoskForger)) ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let z ← primePairing.blsBankedReduction d7 (koskToBls winKoskForger) (1 + (1 + 1) + 1)
          ((PMF.uniformOfFintype (Fin (1 + 1))).map fun i => decide (i.val = 0))
          (α • primePairing.G₀.generator d7) (α • primePairing.G₁.generator d7)
          (β • primePairing.G₀.generator d7)
        return decide (z = (α * β) • primePairing.G₀.generator d7)) : ℝ) := by
  have h1 := koskGame_winKoskForger_true
  have hsucc : Game.succProbability (koskGame primePairing d7 winKoskForger) = 1 := by
    simp [Game.succProbability, h1]
  have hsingle := succProbability_koskGame_le_single winKoskForger
  have hcdh := succProbability_koskGame_le_coCdh winKoskForger winKoskForger_callBounded
  rw [hsucc] at hsingle hcdh
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨winKoskForger_callBounded, winKoskForger_callBounded.koskToBls, h1, hsingle,
    by simpa only [hdec, NNReal.coe_one] using hcdh⟩

/-- Word-level `koskWordVerify` boundary witnesses on `biDecodablePrimePairing` at `d7`, exercising
honest acceptance and killing every single-guard omission (non-canonical `G₁` key, identity `G₁`
key, non-canonical `G₀` digest, non-canonical `G₀` signature, zero multiplicity, non-canonical
multiplicity `7` and shifted `9 = 2 + 7`, shifted co-signer scalar `11 = 4 + 7`, and wrong
signature word). -/
example :
    let pk := biDecodablePrimePairing.G₁.encode d7
      ((3 : ZMod 7) • biDecodablePrimePairing.G₁.generator d7)
    let pkZero := biDecodablePrimePairing.G₁.encode d7 (0 : ZMod 7)
    let hWord := biDecodablePrimePairing.G₀.encode d7 (5 : ZMod 7)
    let σGood := biDecodablePrimePairing.G₀.encode d7 (((2 : ZMod 7) * 3 + 4) • (5 : ZMod 7))
    let σCoOnly := biDecodablePrimePairing.G₀.encode d7 ((4 : ZMod 7) • (5 : ZMod 7))
    koskWordVerify biDecodablePrimePairing d7 pk hWord ⟨2, [4], [false], σGood⟩ = true ∧
      koskWordVerify biDecodablePrimePairing d7 (10 : ℕ).bits hWord
        ⟨2, [4], [false], σGood⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pkZero hWord
        ⟨2, [4], [false], σCoOnly⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk (12 : ℕ).bits
        ⟨2, [4], [false], σGood⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨2, [4], [false], (8 : ℕ).bits⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨0, [4], [false], σCoOnly⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨7, [4], [false], σCoOnly⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨9, [4], [false], σGood⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨2, [11], [false], σGood⟩ = false ∧
      koskWordVerify biDecodablePrimePairing d7 pk hWord
        ⟨2, [4], [false], biDecodablePrimePairing.G₀.encode d7 (0 : ZMod 7)⟩ = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using koskWordVerify_honest biDecodablePrimePairing d7 (3 : ZMod 7) (by decide) 2 [4]
      [false] (5 : ZMod 7) (by decide) (by decide) (by decide)
  · exact koskWordVerify_eq_false_of_not_isElem₁ biDecodablePrimePairing d7 _ _ _ (by decide)
  · exact koskWordVerify_eq_false_of_pk_zero biDecodablePrimePairing d7 _ _
  · exact koskWordVerify_eq_false_of_not_isElem₀_digest biDecodablePrimePairing d7 _ _ _
      (by decide)
  · exact koskWordVerify_eq_false_of_not_isElem₀_sig biDecodablePrimePairing d7 _ _ _ (by decide)
  · exact koskWordVerify_eq_false_of_mult_eq_zero biDecodablePrimePairing d7 _ _ _ rfl
  · exact koskWordVerify_eq_false_of_order_le_mult biDecodablePrimePairing d7 _ _ _ (by decide)
  · exact koskWordVerify_eq_false_of_order_le_mult biDecodablePrimePairing d7 _ _ _ (by decide)
  · exact koskWordVerify_eq_false_of_coSignerSk_ge biDecodablePrimePairing d7 _ _ _
      ⟨11, List.mem_singleton_self _, by decide⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    obtain ⟨u, hh, σ, hdecPk, _, hdecH, hdecSig, _, _, _, hver⟩ :=
      (koskWordVerify_eq_true_iff biDecodablePrimePairing d7 _ _ _).mp h
    rw [biDecodablePrimePairing.decode₁_encode, Option.some.injEq] at hdecPk
    rw [biDecodablePrimePairing.decode₀_encode, Option.some.injEq] at hdecH hdecSig
    subst hdecPk hdecH hdecSig
    have hfalse : (0 : ZMod 7) = 5 * (3 + (3 + 4)) := by
      simpa [multiVerify, keyAgg, koskKeys, biDecodablePrimePairing, primeDecodablePairing,
        DecodablePairingGroupFamily.ofDecodable, primeDecodableFields, primeFields,
        PrimeOrderGroupFamily.self, d7] using hver
    exact (by decide : (0 : ZMod 7) ≠ 5 * (3 + (3 + 4))) hfalse

/-- Universal `< q` scalar-shift malleability regression check across every
`BiDecodablePairingGroupFamily`: an honest output with nonzero secret key `α`, `0 < mult < q`, and
`∀ s ∈ s₀ :: rest, s < q` verifies, while shifting either `mult` or `s₀` by `+ P.G₀.order d` yields
a distinct output rejected by `koskWordVerify`. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (hα : α ≠ 0) (mult s₀ : ℕ) (rest : List ℕ) (msg : List Bool)
    (h : P.G₀.Carrier d) (hmultPos : 0 < mult) (hmultLt : mult < P.G₀.order d)
    (hsks : ∀ s ∈ s₀ :: rest, s < P.G₀.order d) :
    let q := P.G₀.order d
    let pk := P.G₁.encode d (α • P.G₁.generator d)
    let hWord := P.G₀.encode d h
    let sig := P.G₀.encode d
      (((mult : ZMod q) * α + ((s₀ :: rest).sum : ZMod q)) • h)
    let out : KoskWordOutput := ⟨mult, s₀ :: rest, msg, sig⟩
    let outShiftMult : KoskWordOutput := { out with mult := out.mult + q }
    let outShiftSk : KoskWordOutput := ⟨mult, (s₀ + q) :: rest, msg, sig⟩
    koskWordVerify P d pk hWord out = true ∧
      outShiftMult ≠ out ∧ koskWordVerify P d pk hWord outShiftMult = false ∧
      outShiftSk ≠ out ∧ koskWordVerify P d pk hWord outShiftSk = false := by
  have hpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  refine ⟨koskWordVerify_honest P d α hα mult (s₀ :: rest) msg h hmultPos hmultLt hsks,
    fun heq => by
      have hm := congrArg KoskWordOutput.mult heq
      dsimp only at hm
      omega,
    koskWordVerify_eq_false_of_order_le_mult P d _ _ _ (Nat.le_add_left _ _),
    fun heq => by
      have hs := congrArg KoskWordOutput.coSignerSks heq
      dsimp only at hs
      injection hs with hhead _
      omega,
    koskWordVerify_eq_false_of_coSignerSk_ge P d _ _ _
      ⟨s₀ + P.G₀.order d, List.mem_cons_self, Nat.le_add_left _ _⟩⟩

/-- Polytime-certified cofactor-2 `BiDecodablePairingGroupFamily` regression checks for
`koskWordVerify` over every odd prime `q > 2`:
1. Honest nonzero `α` with canonical `0 < mult < q` and `∀ s ∈ coSignerSks, s < q` verifies.
2. Non-identity torsion public key `cofactor2TorsionWord d` (`≠ encode₁ d 0`, `isElem₁ = false`)
   is rejected on the zero-key forgery `⟨mult, coSignerSks, msg, encode₀ d (coSignerSks.sum • h)⟩`.
3. Non-subgroup digest `cofactor2TorsionWord d` (`isElem₀ = false`) is rejected against every
   honest `pk` on `⟨1, [], msg, encode₀ d 0⟩`.
4. Non-subgroup shifted public key `cofactor2ShiftedWord d (α • g₁)` (`≠ encode₁ d (α • g₁)`,
   `isElem₁ = false`) is rejected on `(hHonest, outHonest)`, separating it from honest
   verification. -/
example (d : Cofactor2OddPrime) (α : ZMod d.val) (h : cofactor2PairingFamily.G₀.Carrier d)
    (hα : α ≠ 0) (mult : ℕ) (coSignerSks : List ℕ) (msg : List Bool) (hmultPos : 0 < mult)
    (hmultLt : mult < cofactor2PairingFamily.G₀.order d)
    (hsks : ∀ s ∈ coSignerSks, s < cofactor2PairingFamily.G₀.order d) :
    let P := cofactor2PairingFamily
    let torsion := cofactor2TorsionWord d
    let u : P.G₁.Carrier d := α • P.G₁.generator d
    let pkHonest := P.G₁.encode d u
    let pkShifted := cofactor2ShiftedWord d u
    let hHonest := P.G₀.encode d h
    let outHonest : KoskWordOutput :=
      ⟨mult, coSignerSks, msg,
        P.G₀.encode d (((mult : ZMod d.val) * α + (coSignerSks.sum : ZMod d.val)) • h)⟩
    let outTorsion : KoskWordOutput :=
      ⟨mult, coSignerSks, msg, P.G₀.encode d ((coSignerSks.sum : ZMod d.val) • h)⟩
    let outZero : KoskWordOutput :=
      ⟨1, [], msg, P.G₀.encode d (0 : P.G₀.Carrier d)⟩
    koskWordVerify P d pkHonest hHonest outHonest = true ∧
      torsion ≠ P.G₁.encode d (0 : P.G₁.Carrier d) ∧
      P.isElem₁ (d, torsion) = false ∧
      koskWordVerify P d torsion hHonest outTorsion = false ∧
      P.isElem₀ (d, torsion) = false ∧
      koskWordVerify P d pkHonest torsion outZero = false ∧
      pkShifted ≠ pkHonest ∧
      P.isElem₁ (d, pkShifted) = false ∧
      koskWordVerify P d pkShifted hHonest outHonest = false := by
  have htor := cofactor2TorsionWord_spec d
  have hshift := cofactor2ShiftedWord_spec d (α • cofactor2PairingFamily.G₁.generator d)
  exact ⟨koskWordVerify_honest cofactor2PairingFamily d α hα mult coSignerSks msg h
      hmultPos hmultLt hsks,
    htor.1, htor.2,
    koskWordVerify_eq_false_of_not_isElem₁ cofactor2PairingFamily d _ _ _ htor.2,
    htor.2,
    koskWordVerify_eq_false_of_not_isElem₀_digest cofactor2PairingFamily d _ _ _ htor.2,
    hshift.1, hshift.2,
    koskWordVerify_eq_false_of_not_isElem₁ cofactor2PairingFamily d _ _ _ hshift.2⟩

/-- Nonvacuity of `KoskWordUnforgeable`: fails on `primeDecodablePairing` at constant `d7`,
because `koskZeroSigWordForger` wins whenever `H₀([]) = 0` (probability at least `1 / 7`). -/
example : ¬ KoskWordUnforgeable primeDecodablePairing (fun _ => d7) := by
  intro hunf
  have hneg := hunf (koskZeroSigWordForger primeDecodablePairing.toPairingGroupFamily)
    (isOraclePPT_koskZeroSigWordForger primeDecodablePairing.toPairingGroupFamily)
  have hlb : ∀ n : ℕ, (7 : NNReal)⁻¹ ≤
      Game.succProbability (koskWordGame primeDecodablePairing (fun _ => d7)
        (koskZeroSigWordForger primeDecodablePairing.toPairingGroupFamily) n) := fun n => by
    simpa [primeDecodablePairing, DecodablePairingGroupFamily.ofDecodable, primeDecodableFields,
      primeFields, PrimeOrderGroupFamily.self, d7] using
      succProbability_koskWordGame_zeroSig_ge primeDecodablePairing (fun _ => d7) n
  exact not_negligible_of_eventually_ge (by norm_num) (Filter.Eventually.of_forall hlb) hneg

/-- Concrete `0`-query guessing bounds and `Game.SuccWithin` refutations on `d7`:
`koskZeroSigWordForger` (`0`-query, refuting `< 1 / 8`), `koskZeroSigForger` (`= 13 / 49`,
refuting `< 12 / 49`), and plain-PK `bdnZeroSigForger` (`= 127 / 343 > 13 / 49`, strictly larger
due to `H₁([pk])(pk) = 0`, refuting `< 126 / 343`). -/
example :
    (∀ k d pk,
      (koskZeroSigWordForger primeDecodablePairing.toPairingGroupFamily k d pk).IsQueryBounded 0) ∧
      ¬ Game.SuccWithin (fun A k => koskWordGame primeDecodablePairing (fun _ => d7) A k)
        (fun (_ : ℕ) (_ : Unit) A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
        (fun _ _ => (8 : NNReal)⁻¹) ∧
      (koskZeroSigForger primePairing d7).CallBounded 0 0 ∧
      Game.succProbability (koskGame primePairing d7 (koskZeroSigForger primePairing d7)) =
        (13 : NNReal) / 49 ∧
      ¬ Game.SuccWithin (fun A _ => koskGame primePairing d7 A)
        (fun (_ : ℕ) (_ : Unit) A => A.CallBounded 0 0) (fun _ _ => (12 : NNReal) / 49) ∧
      (bdnZeroSigForger primePairing d7).CallBounded 0 0 0 ∧
      Game.succProbability (eufCmaGame primePairing d7 (bdnZeroSigForger primePairing d7)) =
        (127 : NNReal) / 343 ∧
      ((13 : NNReal) / 49 < 127 / 343) ∧
      ¬ Game.SuccWithin (fun A _ => eufCmaGame primePairing d7 A)
        (fun (_ : ℕ) (_ : Unit) A => A.CallBounded 0 0 0) (fun _ _ => (126 : NNReal) / 343) := by
  have hord : primePairing.G₀.order d7 = 7 := rfl
  have hordD : primeDecodablePairing.G₀.order d7 = 7 := rfl
  refine ⟨fun k d pk => isQueryBounded_koskZeroSigWordForger _ k d pk, ?_,
    callBounded_koskZeroSigForger _ _, ?_, ?_, callBounded_bdnZeroSigForger _ _, ?_, by norm_num,
    ?_⟩
  · refine not_succWithin_koskWordGame_of_zeroSig primeDecodablePairing (fun _ => d7)
      (Resource := Unit)
      (Within := fun _ _ A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
      (n := 0) (r := ())
      (fun k d pk => isQueryBounded_koskZeroSigWordForger _ k d pk) ?_
    rw [hordD]; norm_num
  · rw [succProbability_koskGame_zeroSig_eq, hord]; norm_num
  · refine not_succWithin_koskGame_of_zeroSig primePairing d7
      (Resource := Unit) (Within := fun _ _ A => A.CallBounded 0 0)
      (n := 0) (r := ()) (callBounded_koskZeroSigForger _ _) ?_
    rw [hord]; norm_num
  · rw [succProbability_bdnEufCmaGame_zeroSig_eq, hord]; norm_num
  · refine not_succWithin_bdnEufCmaGame_of_zeroSig primePairing d7
      (Resource := Unit) (Within := fun _ _ A => A.CallBounded 0 0 0)
      (n := 0) (r := ()) (callBounded_bdnZeroSigForger _ _) ?_
    rw [hord]; norm_num

/-- Non-degenerate `< 1` RHS arithmetic check (`c = e = keyC = keyD = 1`, `n = 20`,
`ε = 1 / 2 ^ 12`) for the Coron formula appearing in
`exists_koskWordGame_savedCoin_le_coCdh_of_isOraclePPT` (checks only the RHS expression at chosen
parameters, not a fixed-`n` bound extracted from an adversary), paired with a positive invocation
of `exists_koskWordGame_savedCoin_le_coCdh_of_isOraclePPT` on `koskZeroSigWordForger` (alongside
the `not_succWithin_koskWordGame_of_zeroSig` negative witness above). -/
example :
    (let budget := savedCoinBudget 1 1 1 1 20
     5.44 * ((budget + 1 : ℕ) : ℝ) *
         ((1 / 2 ^ 12 : ℝ) + ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ 20) +
       1 / 2 ^ 20 < 1) ∧
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
      (B : Probability.ControlTime.ControlProfile),
      PolynomiallyBounded B.profile ∧
      (∀ n : ℕ,
        PairingGroupFamily.WithinCoCDHControl primeDecodablePairing.toPairingGroupFamily n B
          (primeDecodablePairing.blsBankedCoCDHAdversary machine c e keyC keyD)) ∧
      ∀ n : ℕ,
        let budget := savedCoinBudget c e keyC keyD n
        (Game.succProbability (koskWordGame primeDecodablePairing (fun _ => d7)
          (koskZeroSigWordForger primeDecodablePairing.toPairingGroupFamily) n) : ℝ) ≤
          5.44 * ((budget + 1 : ℕ) : ℝ) *
            ((Game.succProbability
              (primeDecodablePairing.G₀.coCdhGame primeDecodablePairing.G₁
                (fun _ => PMF.pure d7)
                (primeDecodablePairing.blsBankedCoCDHAdversary machine c e keyC keyD) n) : ℝ) +
              ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
  refine ⟨by simp only [savedCoinBudget]; norm_num, ?_⟩
  exact exists_koskWordGame_savedCoin_le_coCdh_of_isOraclePPT primeDecodablePairing
    (description := fun _ => d7)
    (Turing.MultiTapeTM.ComputableInPolyTime.const (encOut := encPrime) d7)
    (isOraclePPT_koskZeroSigWordForger primeDecodablePairing.toPairingGroupFamily)

/-! ### Word-level plain-PK BDN verifier and `PlainWordEUFCMA` witnesses -/

/-- Word-level `plainWordVerify` positive and negative boundary witnesses on
`biDecodablePrimePairing` at `d7`:
1. Accepts an honest 2-signer multi-signature on `[3, 4]` via `plainWordVerify_honest`.
2. Rejects empty `[]`, duplicate `[3, 3]`, and `List.replicate 7 (encode 3)` with `encode 0`.
3. Rejects a non-canonical `G₁` key word `(7 : ℕ).bits`, a non-canonical `G₀` signature word
   `(7 : ℕ).bits`, and a wrong signature word `encode 0`. -/
example :
    let w : biDecodablePrimePairing.G₁.Carrier d7 → ZMod (biDecodablePrimePairing.G₀.order d7) :=
      fun pk => pk + 1
    let h : biDecodablePrimePairing.G₀.Carrier d7 := (5 : ZMod 7)
    let hWord := biDecodablePrimePairing.G₀.encode d7 h
    let pk3 := biDecodablePrimePairing.G₁.encode d7 (3 : ZMod 7)
    let pk4 := biDecodablePrimePairing.G₁.encode d7 (4 : ZMod 7)
    let σGood := biDecodablePrimePairing.G₀.encode d7 ((w 3 * 3 + w 4 * 4) • h)
    let σDup := biDecodablePrimePairing.G₀.encode d7 ((w 3 * 3 + w 3 * 3) • h)
    let σZero := biDecodablePrimePairing.G₀.encode d7 (0 : ZMod 7)
    plainWordVerify biDecodablePrimePairing d7 w hWord ⟨[pk3, pk4], [false], σGood⟩ = true ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord ⟨[], [false], σZero⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord ⟨[pk3, pk3], [false], σDup⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord
        ⟨List.replicate 7 pk3, [false], σZero⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord
        ⟨[(7 : ℕ).bits, pk4], [false], σGood⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord
        ⟨[pk3, pk4], [false], (7 : ℕ).bits⟩ = false ∧
      plainWordVerify biDecodablePrimePairing d7 w hWord ⟨[pk3, pk4], [false], σZero⟩ = false := by
  intro w h hWord pk3 pk4 σGood σDup σZero
  have hGood : plainWordVerify biDecodablePrimePairing d7 w hWord ⟨[pk3, pk4], [false], σGood⟩ =
      true := by
    have hsig : σGood = biDecodablePrimePairing.G₀.encode d7
        ([(3 : ZMod 7), 4].map fun sk =>
          sign (fun pk' _ => w pk') sk (sk • biDecodablePrimePairing.G₁.generator d7)
            ([(3 : ZMod 7), 4].map (· • biDecodablePrimePairing.G₁.generator d7)) h).sum := rfl
    simpa [pk3, pk4, hWord, hsig, biDecodablePrimePairing, primeDecodablePairing,
      primeDecodableFields, primeFields, PrimeOrderGroupFamily.self] using
      plainWordVerify_honest biDecodablePrimePairing d7 w [(3 : ZMod 7), 4] [false] h
        (by decide) (by decide)
  refine ⟨hGood, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine Bool.eq_false_iff.mpr fun hver => ?_
  obtain ⟨L, σ, hpks, hdec, _, _, hmv⟩ :=
    (plainWordVerify_eq_true_iff biDecodablePrimePairing d7 w h _).mp hver
  have hL : L = [(3 : ZMod 7), 4] :=
    (List.map_injective_iff.mpr (biDecodablePrimePairing.G₁.encode_injective d7)) hpks.symm
  rw [biDecodablePrimePairing.decode₀_encode, Option.some.injEq] at hdec
  subst hL hdec
  have hfalse : (0 : ZMod 7) = 5 * ((3 + 1) * 3 + (4 + 1) * 4) := by
    simpa [w, h, multiVerify, keyAgg, biDecodablePrimePairing, primeDecodablePairing,
      primeDecodableFields, primeFields, PrimeOrderGroupFamily.self, d7] using hmv
  exact (by decide : (0 : ZMod 7) ≠ 5 * ((3 + 1) * 3 + (4 + 1) * 4)) hfalse

/-- Explicit `0`-query `d`-reading uniform strict oracle-PPT plain-PK BDN word forger outputting
`pks = [pk]`, `msg = []`, and `sig = encode d 0`. -/
private def plainZeroSigWordForger (P : PairingGroupFamily) : PlainWordForger P :=
  fun _ d pk => pure ⟨[pk], [], P.G₀.encode d 0⟩

private theorem isOraclePPT_plainZeroSigWordForger (P : PairingGroupFamily) :
    (plainZeroSigWordForger P).IsOraclePPT := by
  realize_ppt [PlainWordForger.IsOraclePPT, plainZeroSigWordForger]

private theorem inv_order_le_succProbability_plainWordEufCmaGame_zeroSig
    (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)] :
    ((P.G₀.order d : ℝ≥0)⁻¹) ≤
      Game.succProbability
        (plainWordEufCmaGame P n d (plainZeroSigWordForger P.toPairingGroupFamily n)) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [plainWordEufCmaGame, plainZeroSigWordForger, ProbOracleComp.runWith_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine Probability.PMF.le_bind_apply_on_support _ fun keys hkeys => ?_
  supp_cases hkeys [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with ⟨α, -, rfl⟩
  rw [run_oracle_of_lookup_eq_none (q := ([] : List Bool)) (cache := []) rfl]
  simp only [PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier d))
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    simpa only [Nat.card_eq_fintype_card] using P.G₀.card_carrier d
  have hver : ∀ w : P.G₁.Carrier d → ZMod (P.G₀.order d),
      plainWordVerify P d w (P.G₀.encode d (0 : P.G₀.Carrier d))
        ⟨[P.G₁.encode d (α • P.G₁.generator d)], [], P.G₀.encode d (0 : P.G₀.Carrier d)⟩ = true :=
    fun w => by
      simpa [sign] using plainWordVerify_honest P d w [α] [] (0 : P.G₀.Carrier d)
        (List.cons_ne_nil _ _) (List.nodup_singleton _)
  simp [hver, PMF.uniformOfFintype_apply, hcard, PMF.bind_const]

/-- Explicit `d`-reading uniform strict oracle-PPT plain-PK BDN word forger breaking
`biDecodablePrimePairing` with probability `1` for every prime `d` by querying `H₀([])` and
`H₁([pk])(pk)` and computing `((w * α * h) % d.val).bits`. -/
private def breakPlainWordForger : PlainWordForger biDecodablePrimePairing.toPairingGroupFamily :=
  fun _ d pk => do
    let lim := (Turing.MultiTapeTM.encNat (biDecodablePrimePairing.G₀.order d)).length
    let hWord ← List.take lim <$> ProbOracleComp.query (true, false :: [])
    let req := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) (pk, [pk])
    let wWord ← List.take lim <$> ProbOracleComp.query (true, true :: req)
    let αh := biDecodablePrimePairing.G₀.smul (d, Turing.MultiTapeTM.ofBits pk, hWord)
    let sig := biDecodablePrimePairing.G₀.smul (d, Turing.MultiTapeTM.ofBits wWord, αh)
    return ⟨[pk], [], sig⟩

private theorem isOraclePPT_breakPlainWordForger : breakPlainWordForger.IsOraclePPT := by
  have _ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : KoskWordInput biDecodablePrimePairing.toPairingGroupFamily =>
        Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) (x.signerPK, [x.signerPK]))
      (encKoskWordInput biDecodablePrimePairing.toPairingGroupFamily)
      Turing.MultiTapeTM.encBits :=
    (show Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : KoskWordInput biDecodablePrimePairing.toPairingGroupFamily =>
        (x.signerPK, [x.signerPK]))
      (encKoskWordInput biDecodablePrimePairing.toPairingGroupFamily)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) by
      realize_ppt).encoding_comp
  realize_ppt [PlainWordForger.IsOraclePPT, breakPlainWordForger]

private theorem succProbability_plainWordEufCmaGame_break_eq_one (n : ℕ) (d : PrimeDesc) :
    Game.succProbability
      (plainWordEufCmaGame biDecodablePrimePairing n d (breakPlainWordForger n)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [plainWordEufCmaGame, breakPlainWordForger, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  supp_cases hkeys [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with ⟨α, -, rfl⟩
  dsimp only [PrimeOrderGroupFamily.Companion.toFamily]
  have hdecReq : ∀ p, (Turing.MultiTapeTM.Decoder.bits.pair
      Turing.MultiTapeTM.Decoder.bits.list).decode
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) p) = p :=
    (Turing.MultiTapeTM.Decoder.bits.pair Turing.MultiTapeTM.Decoder.bits.list).decode_enc
  have hO0 : (ROMSignature.oracle (biDecodablePrimePairing.G₀.Carrier d) []).run [] = _ :=
    run_oracle_of_lookup_eq_none (q := ([] : List Bool)) (cache := []) rfl
  simp only [plainWordHandler, hO0, hdecReq, List.map_cons, List.map_nil,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def, Prod.map,
    id_eq, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h _ => ?_
  simp only [ROMSignature.oracle, memoize, StateT.run, List.lookup_nil, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun w _ => ?_
  have hdecPk : primeDecode d (α • (1 : ZMod d.val)).val.bits = some (α • 1) :=
    biDecodablePrimePairing.decode₁_encode d (α • 1)
  have htakeH : List.take (Encoding.encNat d.val).length h.val.bits = h.val.bits :=
    List.take_of_length_le (Turing.MultiTapeTM.length_encNat_mono (Nat.le_of_lt (ZMod.val_lt h)))
  have htakeW : List.take (Encoding.encNat d.val).length
      (Encoding.encNat (w (α • (1 : ZMod d.val))).val) =
      Encoding.encNat (w (α • (1 : ZMod d.val))).val :=
    List.take_of_length_le (Turing.MultiTapeTM.length_encNat_mono (Nat.le_of_lt (ZMod.val_lt _)))
  have hsig : primeSMul (d,
      Turing.MultiTapeTM.ofBits (Encoding.encNat (w (α • (1 : ZMod d.val))).val),
      primeSMul (d, Turing.MultiTapeTM.ofBits (α • (1 : ZMod d.val)).val.bits, h.val.bits)) =
      (sign (fun pk' _ => w pk') α (α • (1 : ZMod d.val)) [α • 1] h).val.bits := by
    have hsmul : ∀ (k : ℕ) (x : ZMod d.val),
        primeSMul (d, k, x.val.bits) = ((k : ZMod d.val) • x).val.bits :=
      fun k x => biDecodablePrimePairing.G₀.smul_encode d k x
    have hpkBits : Turing.MultiTapeTM.ofBits (α • (1 : ZMod d.val)).val.bits = α.val := by
      simp [Turing.MultiTapeTM.ofBits_bits]
    have hwBits : Turing.MultiTapeTM.ofBits (Encoding.encNat (w (α • (1 : ZMod d.val))).val) =
        (w (α • (1 : ZMod d.val))).val := Turing.MultiTapeTM.ofBits_bits _
    rw [hpkBits, hwBits, hsmul, hsmul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, smul_smul,
      sign]
  have hver := plainWordVerify_honest biDecodablePrimePairing d w [α] [] h
    (List.cons_ne_nil _ _) (List.nodup_singleton _)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hver
  simp only [htakeH, hdecPk, Option.getD_some, htakeW, hsig, List.lookup_cons, beq_self_eq_true,
    PMF.pure_bind, List.mem_singleton, decide_true, List.not_mem_nil, not_false_eq_true,
    Bool.and_true, Bool.true_and]
  rw [hver]

/-- Explicit `0`-query duplicate-key plain-PK BDN word forger outputting `pks = [pk, pk]`,
`msg = []`, and `sig = encode d 0`. -/
private def dupKeyPlainWordForger (P : PairingGroupFamily) : PlainWordForger P :=
  fun _ d pk => pure ⟨[pk, pk], [], P.G₀.encode d 0⟩

/-- Negative security witnesses for `PlainWordEUFCMA` and rejecting forgery boundary witness for
`plainWordEufCmaGame`:
1. The `0`-query `d`-reading `IsOraclePPTOn` forger `plainZeroSigWordForger` wins with probability
   at least `1 / 7` on `d7`, refuting `PlainWordEUFCMA` without `ComputableInPolyTime description`.
2. The `d`-reading `IsOraclePPTOn` forger `breakPlainWordForger` breaks `plainWordEufCmaGame` on
   `biDecodablePrimePairing` with probability `1` for every prime schedule `description`, refuting
   `PlainWordEUFCMA biDecodablePrimePairing description`.
3. At `q = 2` (`d2`), `[pk, pk]` satisfies `multiVerify` with `σ = 0` for every `pk, h, w`, yet
   `plainWordEufCmaGame` rejects `dupKeyPlainWordForger` (`succProbability = 0`) because
   `plainWordVerify` enforces `forged.pks.Nodup`. -/
example (description : ℕ → PrimeDesc) :
    (plainZeroSigWordForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT ∧
      ¬ PlainWordEUFCMA biDecodablePrimePairing (fun _ => d7) ∧
      breakPlainWordForger.IsOraclePPT ∧
      Game.succProbability
        (plainWordEufCmaGame biDecodablePrimePairing 0 d7 (breakPlainWordForger 0)) = 1 ∧
      ¬ PlainWordEUFCMA biDecodablePrimePairing description ∧
      (let d2 : PrimeDesc := ⟨2, by decide⟩
       Game.succProbability
         (plainWordEufCmaGame biDecodablePrimePairing 0 d2
           (dupKeyPlainWordForger biDecodablePrimePairing.toPairingGroupFamily 0)) = 0) := by
  refine ⟨isOraclePPT_plainZeroSigWordForger _, ?_, isOraclePPT_breakPlainWordForger,
    succProbability_plainWordEufCmaGame_break_eq_one 0 d7, ?_, ?_⟩
  · intro hsec
    have hneg := hsec (plainZeroSigWordForger _) (isOraclePPT_plainZeroSigWordForger _)
    refine not_negligible_of_eventually_ge (by norm_num : (7 : ℝ≥0)⁻¹ ≠ 0)
      (Filter.Eventually.of_forall fun n => ?_) hneg
    simpa [Game.advantage_pure_false, biDecodablePrimePairing, primeDecodablePairing,
      primeDecodableFields, primeFields, PrimeOrderGroupFamily.self, d7] using
      inv_order_le_succProbability_plainWordEufCmaGame_zeroSig biDecodablePrimePairing n d7
  · intro hsec
    have hneg := hsec breakPlainWordForger isOraclePPT_breakPlainWordForger
    refine not_negligible_of_eventually_ge (by norm_num : (1 : ℝ≥0) ≠ 0)
      (Filter.Eventually.of_forall fun n => ?_) hneg
    simp [Game.advantage_pure_false,
      succProbability_plainWordEufCmaGame_break_eq_one n (description n)]
  · intro d2
    rw [Game.succProbability_eq_zero_iff]
    simp only [plainWordEufCmaGame, dupKeyPlainWordForger, ProbOracleComp.runWith_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    have hnd : ¬ ([keys.1, keys.1] : List (List Bool)).Nodup := by simp
    simp [plainWordVerify, hnd]

end CslibFrontierTests.Crypto.BDNMultiSig

end BDNMultiSigSection

/-! ## BGLSAggregate -/

section BGLSAggregateSection

namespace CslibFrontierTests.Crypto.BGLSAggregate

open Cslib Cslib.Crypto Cslib.Crypto.BGLS Cslib.Probability
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing

/-- Self-pairing `e(x, y) = x * y` on `ZMod 11`. -/
private abbrev e11 : ZMod 11 →ₗ[ZMod 11] ZMod 11 →ₗ[ZMod 11] ZMod 11 :=
  LinearMap.mul (ZMod 11) (ZMod 11)

local instance (d : PrimeDesc) : Fact d.val.Prime := ⟨d.property⟩

/-- Honest 3-signer aggregation, incremental append, permutation invariance, and tampered-signature
and unequal-length rejection over `ZMod 11`. -/
example :
    let sks : List (ZMod 11) := [2, 3, 7]
    let pks := sks.map (· • (1 : ZMod 11))
    let hs : List (ZMod 11) := [4, 5, 6]
    let σ := (List.zipWith (· • ·) sks hs).sum
    verify e11 1 pks hs σ ∧
      verify e11 1 (pks ++ [5]) (hs ++ [8]) (σ + (5 : ZMod 11) • 8) ∧
      verify e11 1 [7, 2, 3] [6, 4, 5] σ ∧
      ¬ verify e11 1 pks hs (σ + 1) ∧
      ¬ verify e11 1 pks [4, 5] σ := by
  intro sks pks hs σ
  have hhon : verify e11 1 pks hs σ := verify_sum_honest e11 1 rfl
  have hsingle : verify e11 1 [5] [8] ((5 : ZMod 11) • 8) := by decide
  have hperm : (pks.zip hs).Perm ([7, 2, 3].zip [6, 4, 5]) := by decide
  refine ⟨hhon, verify_append hhon hsingle,
    (verify_perm e11 1 (pks₁ := pks) (hs₁ := hs) (pks₂ := [7, 2, 3]) (hs₂ := [6, 4, 5]) σ
      rfl rfl hperm).mp hhon, by decide, by decide⟩

/-- Non-degenerate algebraic rogue-key forgery (`pk₁ = 3`, `β = 5`, `pk₂ = 2 ≠ 0`, `pk₂ ≠ 3`,
`h = 4`, `σ = 9 ≠ 0`) and `β = 0` cancellation (`pk₂ = -3`, `σ = 0`), plus the probability-one
zero-query typed-ROM rogue-key attack on `primePairing` at `d7`. -/
example :
    let pk₂ : ZMod 11 := (5 : ZMod 11) • 1 - 3
    pk₂ ≠ 0 ∧ pk₂ ≠ 3 ∧ verify e11 1 [3, pk₂] [4, 4] ((5 : ZMod 11) • 4) ∧
      verify e11 1 [3, -3] [4, 4] 0 ∧
      (rogueKeyForger primePairing d7).CallBounded 0 0 ∧
      Game.succProbability (unrestrictedGame primePairing d7 (rogueKeyForger primePairing d7)) =
        1 := by
  exact ⟨by decide, by decide, rogueKey_attack e11 1 3 4 5,
    by simpa using rogueKey_attack e11 1 3 4 0,
    callBounded_rogueKeyForger primePairing d7,
    succProbability_unrestrictedGame_rogueKeyForger_eq_one primePairing d7⟩

/-- Boundary witnesses for `koskAdmissible` on `primePairing` at `d7`:
1. Strictness over single-occurrence KOSK: `pk = 3` repeats on signed `[false]` and fresh `[true]`,
   so `pks.count pk = 2 ≠ 1` yet `koskAdmissible = true` (and `asigFresh = true`).
2. Rejects an uncertified non-challenge key (`sk = none` for `pk' = 4 ≠ 3`).
3. Rejects two fresh occurrences of `pk = 3` (`countP = 2 ≠ 1`).
4. Accepts a single-occurrence certified fresh forgery via `koskAdmissible_of_count_one`. -/
example :
    let pk : primePairing.G₁.Carrier d7 := (3 : ZMod 7)
    let pks : List (primePairing.G₁.Carrier d7) := [(3 : ZMod 7), 3, 4]
    let ms : List (List Bool) := [[false], [true], [false, true]]
    let sks : List (Option (ZMod (primePairing.G₀.order d7))) := [none, none, some 4]
    let signed : List (List Bool) := [[false]]
    koskAdmissible primePairing d7 pk pks ms sks signed = true ∧
      pks.count pk = 2 ∧
      AggregateSignature.asigFresh pk pks ms signed = true ∧
      koskAdmissible primePairing d7 pk pks ms [none, none, none] signed = false ∧
      koskAdmissible primePairing d7 pk pks ms sks [] = false ∧
      koskAdmissible primePairing d7 pk [(3 : ZMod 7), 4] [[true], [false]] [none, some 4]
        signed = true := by
  intro pk pks ms sks signed
  have hadm : koskAdmissible primePairing d7 pk pks ms sks signed = true := by
    simp only [koskAdmissible, pk, pks, ms, sks, signed]
    decide
  have hfr : AggregateSignature.asigFresh pk pks ms signed = true := by
    convert asigFresh_of_koskAdmissible primePairing d7 hadm
  refine ⟨hadm, by decide, hfr, ?_, ?_, ?_⟩
  · simp only [koskAdmissible, pk, pks, ms, signed]
    decide
  · simp only [koskAdmissible, pk, pks, ms, sks]
    decide
  · exact koskAdmissible_of_count_one primePairing d7 rfl (by decide)
      (by simp only [pk]; decide) (by decide)

/-- Concrete `(1, 1)`-query `KoskForger` that signs `[false]`, hashes `[true]`, and replays the
already-signed message `[false]` on both entries alongside a certified co-signer `sk = 2` (so
`countP = 0` for every challenge key `pk`). -/
private noncomputable def replayKoskForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    KoskForger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (.inl [false])
    let _ ← OracleComp.query (.inr [true])
    return ⟨[pk, (2 : ZMod (P.G₀.order d)) • P.G₁.generator d], [[false], [false]],
      [none, some 2], s + (2 : ZMod (P.G₀.order d)) • s⟩

private theorem replayKoskForger_spec (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    let A := replayKoskForger P d
    A.CallBounded 1 1 ∧
      (koskToSingleForger P d 3 A).CallBounded 1 (1 + 3) ∧
      koskGame P d 3 A true = 0 := by
  intro A
  have hcb : A.CallBounded 1 1 := fun _ _ =>
    ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
     ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind
      fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩
  have hzero : koskGame P d 3 A true = 0 := by
    by_contra hne
    have hmem : true ∈ (koskGame P d 3 A).support := (PMF.mem_support_iff _ _).mpr hne
    rw [koskGame_eq] at hmem
    simp only [A, replayKoskForger, interp_norm, handler, StateT.run] at hmem
    simp [Bind.bind, Pure.pure, StateT.bind, StateT.pure, koskAdmissible] at hmem
  exact ⟨hcb, callBounded_koskToSingleForger P d 3 hcb, hzero⟩

/-- Exercising signing-query logging (`koskGame = 0` on a replayed message) and `koskToSingleForger`
query overhead `(1, 1) → (1, 1 + 3)` on `primePairing` at `d7` with `N = 3`. -/
example :
    let A := replayKoskForger primePairing d7
    A.CallBounded 1 1 ∧
      (koskToSingleForger primePairing d7 3 A).CallBounded 1 (1 + 3) ∧
      koskGame primePairing d7 3 A true = 0 := by
  have ⟨hcb, hto, hzero⟩ := replayKoskForger_spec primePairing d7
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨hcb, hto, by simpa only [hdec] using hzero⟩

/-- Concrete `(1, 2)`-query winning `KoskForger` on `primePairing` at `d7`: since `pk = α • 1 = α`
in `ZMod 7`, it signs `[false]`, hashes `[true]` and `[false, true]`, and outputs a 3-signer
aggregate repeating `pk` on the already-signed `[false]`, adding a fresh `(pk, [true])`, and
certifying co-signer `pk + 1`. -/
private noncomputable def winKoskForger : KoskForger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (.inl [false])
    let h₁ ← OracleComp.query (.inr [true])
    let h₂ ← OracleComp.query (.inr [false, true])
    let pk' : primePairing.G₁.Carrier d7 := (pk : ZMod 7) + 1
    let sk' : ZMod (primePairing.G₀.order d7) := pk'
    return ⟨[pk, pk, pk'], [[false], [true], [false, true]], [none, none, some sk'],
      s + (pk : ZMod 7) • h₁ + sk' • h₂⟩

private theorem winKoskForger_callBounded : winKoskForger.CallBounded 1 2 := fun _ _ =>
  ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
   ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩

private theorem koskGame_winKoskForger_true :
    koskGame primePairing d7 3 winKoskForger true = 1 := by
  have hfalse : koskGame primePairing d7 3 winKoskForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (koskGame primePairing d7 3 winKoskForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hpair : ∀ (x y : ZMod 7), primePairing.pair d7 x y = x * y := fun x y => by
      simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    have hne01 : ([true] : List Bool) ≠ [false] := by decide
    have hne02 : ([false, true] : List Bool) ≠ [false] := by decide
    have hne12 : ([false, true] : List Bool) ≠ [true] := by decide
    have ho₀ : oracle (ZMod 7) [false] [] =
        (PMF.uniformOfFintype (ZMod 7)).map fun h₀ => (h₀, [([false], h₀)]) := by
      change (oracle (ZMod 7) [false]).run [] = _
      rw [run_oracle_of_lookup_eq_none rfl]
      rfl
    have ho₁ : ∀ h₀ : ZMod 7,
        oracle (ZMod 7) [true] [([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₁ =>
            (h₁, [([true], h₁), ([false], h₀)]) := fun h₀ => by
      change (oracle (ZMod 7) [true]).run [([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne01])]
      rfl
    have ho₂ : ∀ h₀ h₁ : ZMod 7,
        oracle (ZMod 7) [false, true] [([true], h₁), ([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₂ =>
            (h₂, [([false, true], h₂), ([true], h₁), ([false], h₀)]) := fun h₀ h₁ => by
      change (oracle (ZMod 7) [false, true]).run [([true], h₁), ([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne02, hne12])]
      rfl
    rw [koskGame_eq] at hmem
    simp only [winKoskForger, hashAll, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁, ho₂] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, h₂, hfin⟩
    have hr₀ : oracle (ZMod 7) [false]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₀, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq, hne02.symm, hne01.symm])
    have hr₁ : oracle (ZMod 7) [true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₁, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq, hne12.symm])
    have hr₂ : oracle (ZMod 7) [false, true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₂, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    have hα : (α : ZMod 7) + 1 ≠ α := fun h => by
      have : (1 : ZMod 7) = 0 := by linear_combination h
      exact absurd this (by decide)
    have hver : verify (primePairing.pair d7) (1 : ZMod 7) [α, α, α + 1] [h₀, h₁, h₂]
        (α * h₀ + α * h₁ + (α + 1) * h₂) := by
      refine ⟨rfl, ?_⟩
      change primePairing.pair d7 _ (1 : ZMod 7) =
        primePairing.pair d7 h₀ α +
          (primePairing.pair d7 h₁ α + (primePairing.pair d7 h₂ (α + 1) + 0))
      simp only [hpair]
      ring
    simp only [List.mapM_cons, List.mapM_nil, interp_norm] at hfin
    simp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, hr₀, hr₁, hr₂, pmf_norm,
      PMF.support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨_, rfl, hfin⟩ := hfin
    simp only [smul_eq_mul, mul_one, koskAdmissible, koskCertified, hα, hne01, hver,
      decide_true, decide_false, Bool.and_true, Bool.true_or, Bool.false_or, Option.any_some,
      List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right, List.countP_cons,
      List.countP_nil, List.all_cons, List.all_nil, List.mem_singleton, not_true_eq_false,
      not_false_eq_true, false_and, and_false, and_true, Nat.le_refl, ↓reduceIte,
      Bool.false_eq_true, zero_add, add_zero] at hfin
  have hsum := (koskGame primePairing d7 3 winKoskForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete winning witness on `primePairing` at `d7`: `winKoskForger` wins `koskGame` with
probability `1` (exercising repeated-`pk` signed entries, certified co-signers, and a fresh
`(pk, [true])`), giving positive LHS `1` in both `succProbability_koskGame_le_single` and
`succProbability_koskGame_le_coCdh`. -/
example :
    winKoskForger.CallBounded 1 2 ∧
      koskGame primePairing d7 3 winKoskForger true = 1 ∧
      (1 : NNReal) ≤ Game.succProbability
        (eufCmaGame (primePairing.blsTypedROMScheme d7)
          (koskToSingleForger primePairing d7 3 winKoskForger)) ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let z ← primePairing.blsBankedReduction d7
          (koskToSingleForger primePairing d7 3 winKoskForger) (1 + (2 + 3) + 1)
          ((PMF.uniformOfFintype (Fin (1 + 1))).map fun i => decide (i.val = 0))
          (α • primePairing.G₀.generator d7) (α • primePairing.G₁.generator d7)
          (β • primePairing.G₀.generator d7)
        return decide (z = (α * β) • primePairing.G₀.generator d7)) : ℝ) := by
  have h1 := koskGame_winKoskForger_true
  have hsucc : Game.succProbability (koskGame primePairing d7 3 winKoskForger) = 1 := by
    simp [Game.succProbability, h1]
  have hsingle := succProbability_koskGame_le_single primePairing d7 3 winKoskForger
  have hcdh := succProbability_koskGame_le_coCdh primePairing d7 3 winKoskForger
    winKoskForger_callBounded
  rw [hsucc] at hsingle hcdh
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨winKoskForger_callBounded, h1, hsingle, by simpa only [hdec, NNReal.coe_one] using hcdh⟩

end CslibFrontierTests.Crypto.BGLSAggregate

end BGLSAggregateSection

/-! ## BGLSDistinct -/

section BGLSDistinctSection

namespace CslibFrontierTests.Crypto.BGLSDistinct

open Cslib Cslib.Crypto Cslib.Crypto.BGLS Cslib.Probability
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing

local instance (d : PrimeDesc) : Fact d.val.Prime := ⟨d.property⟩

/-- Distinct-message `distinctGame` rejects the zero-query `rogueKeyForger` (which wins
`unrestrictedGame` with probability `1`) because `ms = [[], []]` is not `Nodup`. -/
example :
    Game.succProbability (unrestrictedGame primePairing d7 (rogueKeyForger primePairing d7)) = 1 ∧
      distinctGame primePairing d7 3 (rogueKeyForger primePairing d7) true = 0 := by
  refine ⟨succProbability_unrestrictedGame_rogueKeyForger_eq_one primePairing d7, ?_⟩
  by_contra hne
  have hmem : true ∈ (distinctGame primePairing d7 3 (rogueKeyForger primePairing d7)).support :=
    (PMF.mem_support_iff _ _).mpr hne
  rw [distinctGame_eq] at hmem
  simp only [rogueKeyForger, interp_norm] at hmem
  simp [StateT.run, Bind.bind, Pure.pure, pmf_norm] at hmem

/-- Concrete `(1, 1)`-query `Forger` with distinct messages `[[false], [true]]` that replays the
already-signed message `[false]` under `pk` alongside uncertified co-signer `pk + 1 ≠ pk` on
`[true]`. -/
private noncomputable def replayDistinctForger : Forger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (.inl [false])
    let h₁ ← OracleComp.query (.inr [true])
    let pk' : primePairing.G₁.Carrier d7 := (pk : ZMod 7) + 1
    return ⟨[pk, pk'], [[false], [true]], s + (pk' : ZMod 7) • h₁⟩

/-- Concrete `(1, 2)`-query `pk`-reading winning `Forger` on `primePairing` at `d7`: signs
`[false]`, hashes `[true]` and `[false, true]`, and outputs a 2-signer distinct-message aggregate
`([pk, 4], [[true], [false, true]], pk • h₁ + 4 • h₂)` with no KOSK certificate. -/
private noncomputable def winDistinctForger : Forger primePairing d7 where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let _ ← OracleComp.query (.inl [false])
    let h₁ ← OracleComp.query (.inr [true])
    let h₂ ← OracleComp.query (.inr [false, true])
    return ⟨[pk, (4 : ZMod 7)], [[true], [false, true]],
      (pk : ZMod 7) • h₁ + (4 : ZMod 7) • h₂⟩

private theorem winDistinctForger_callBounded : winDistinctForger.CallBounded 1 2 := fun _ _ =>
  ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
   ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind fun _ =>
    (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [false, true])).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩

/-- Boundary rejections: `replayDistinctForger` loses `distinctGame` (replayed `[false]` fails
`asigFresh`), and `winDistinctForger` loses when `N = 1 < 2 = pks.length`. -/
example :
    distinctGame primePairing d7 3 replayDistinctForger true = 0 ∧
      distinctGame primePairing d7 1 winDistinctForger true = 0 := by
  constructor
  · by_contra hne
    have hmem : true ∈ (distinctGame primePairing d7 3 replayDistinctForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    rw [distinctGame_eq] at hmem
    simp only [replayDistinctForger, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm] at hmem
    supp_cases hmem with ⟨α, _, _, _, hfin⟩
    have hα : (α : ZMod 7) + 1 ≠ α := fun h => by
      have : (1 : ZMod 7) = 0 := by linear_combination h
      exact absurd this (by decide)
    simp [AggregateSignature.asigFresh, hα] at hfin
  · by_contra hne
    have hmem : true ∈ (distinctGame primePairing d7 1 winDistinctForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    rw [distinctGame_eq] at hmem
    simp only [winDistinctForger, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm] at hmem

private theorem distinctGame_winDistinctForger_true :
    distinctGame primePairing d7 3 winDistinctForger true = 1 := by
  have hfalse : distinctGame primePairing d7 3 winDistinctForger false = 0 := by
    by_contra hne
    have hmem : false ∈ (distinctGame primePairing d7 3 winDistinctForger).support :=
      (PMF.mem_support_iff _ _).mpr hne
    have hpair : ∀ (x y : ZMod 7), primePairing.pair d7 x y = x * y := fun x y => by
      simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    have hne01 : ([true] : List Bool) ≠ [false] := by decide
    have hne02 : ([false, true] : List Bool) ≠ [false] := by decide
    have hne12 : ([false, true] : List Bool) ≠ [true] := by decide
    have ho₀ : oracle (ZMod 7) [false] [] =
        (PMF.uniformOfFintype (ZMod 7)).map fun h₀ => (h₀, [([false], h₀)]) := by
      change (oracle (ZMod 7) [false]).run [] = _
      rw [run_oracle_of_lookup_eq_none rfl]
      rfl
    have ho₁ : ∀ h₀ : ZMod 7,
        oracle (ZMod 7) [true] [([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₁ =>
            (h₁, [([true], h₁), ([false], h₀)]) := fun h₀ => by
      change (oracle (ZMod 7) [true]).run [([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne01])]
      rfl
    have ho₂ : ∀ h₀ h₁ : ZMod 7,
        oracle (ZMod 7) [false, true] [([true], h₁), ([false], h₀)] =
          (PMF.uniformOfFintype (ZMod 7)).map fun h₂ =>
            (h₂, [([false, true], h₂), ([true], h₁), ([false], h₀)]) := fun h₀ h₁ => by
      change (oracle (ZMod 7) [false, true]).run [([true], h₁), ([false], h₀)] = _
      rw [run_oracle_of_lookup_eq_none (by simp [hne02, hne12])]
      rfl
    rw [distinctGame_eq] at hmem
    simp only [winDistinctForger, hashAll, interp_norm, handler,
      PairingGroupFamily.blsTypedROMScheme] at hmem
    simp only [StateT.run, Functor.map, Bind.bind, Pure.pure, pmf_norm, ho₀, ho₁, ho₂] at hmem
    supp_cases hmem with ⟨α, h₀, h₁, h₂, hfin⟩
    have hr₁ : oracle (ZMod 7) [true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₁, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq, hne12.symm])
    have hr₂ : oracle (ZMod 7) [false, true]
        [([false, true], h₂), ([true], h₁), ([false], h₀)] =
        PMF.pure (h₂, [([false, true], h₂), ([true], h₁), ([false], h₀)]) :=
      run_oracle_of_lookup_eq_some (by simp [List.lookup, BEq.beq])
    have hver : verify (primePairing.pair d7) (1 : ZMod 7) [α, 4] [h₁, h₂]
        (α * h₁ + 4 * h₂) := by
      refine ⟨rfl, ?_⟩
      change primePairing.pair d7 _ (1 : ZMod 7) =
        primePairing.pair d7 h₁ α + (primePairing.pair d7 h₂ 4 + 0)
      simp only [hpair]
      ring
    simp only [List.mapM_cons, List.mapM_nil, interp_norm] at hfin
    simp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, hr₁, hr₂, pmf_norm,
      PMF.support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨_, rfl, hfin⟩ := hfin
    simp only [smul_eq_mul, mul_one, AggregateSignature.asigFresh, hne01, hne12.symm, hver,
      List.nodup_cons, List.nodup_nil, List.mem_singleton, List.not_mem_nil,
      List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
      List.any_cons, List.any_nil, not_false_eq_true, and_true, decide_true,
      Bool.and_true, Bool.true_or] at hfin
    exact absurd hfin (by decide)
  have hsum := (distinctGame primePairing d7 3 winDistinctForger).tsum_coe
  rw [tsum_bool] at hsum
  simpa [hfalse] using hsum

/-- Concrete winning witness on `primePairing` at `d7` with `ψ = LinearMap.id`: `winDistinctForger`
wins `distinctGame` with probability `1` (using distinct messages and an uncertified co-signer, no
KOSK), giving positive LHS `1` in `succProbability_distinctGame_le_coCdh`. -/
example :
    let ψ : primePairing.G₁.Carrier d7 →ₗ[ZMod (primePairing.G₀.order d7)]
      primePairing.G₀.Carrier d7 := LinearMap.id
    winDistinctForger.CallBounded 1 2 ∧
      distinctGame primePairing d7 3 winDistinctForger true = 1 ∧
      (1 : ℝ) ≤ 2.72 * ((1 : ℕ) + (3 : ℕ) : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
        let z ← bankedReduction primePairing d7 ψ 3 winDistinctForger (1 + 2 + 3)
          ((PMF.uniformOfFintype (Fin (1 + 3))).map fun i => decide (i.val = 0))
          (α • primePairing.G₀.generator d7) (α • primePairing.G₁.generator d7)
          (β • primePairing.G₀.generator d7)
        return decide (z = (α * β) • primePairing.G₀.generator d7)) : ℝ) := by
  intro ψ
  have h1 := distinctGame_winDistinctForger_true
  have hsucc : Game.succProbability (distinctGame primePairing d7 3 winDistinctForger) = 1 := by
    simp [Game.succProbability, h1]
  have hcdh := succProbability_distinctGame_le_coCdh primePairing d7 ψ rfl (N := 3)
    winDistinctForger winDistinctForger_callBounded
  rw [hsucc] at hcdh
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  exact ⟨winDistinctForger_callBounded, h1, by simpa only [hdec, NNReal.coe_one] using hcdh⟩

end CslibFrontierTests.Crypto.BGLSDistinct

end BGLSDistinctSection

/-! ## BGLSWordSecurity -/

section BGLSWordSecuritySection

namespace CslibFrontierTests.Crypto.BGLSWordSecurity

open Cslib Cslib.Crypto Cslib.Crypto.BGLS Cslib.Crypto.Protocols Cslib.OracleComp Cslib.Probability
open _root_.Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-- Concrete adaptive `d`-reading word-level KOSK adversary querying the signing oracle and
returning a candidate `WordKoskForgery` across the `module` boundary. -/
private def sampleKoskWordForger (P : PairingGroupFamily) : WordKoskForger P :=
  fun _ d pk => do
    let sig ← List.take 1 <$> ProbOracleComp.query (false, [true])
    return ⟨[pk], [[false]], [none], P.G₀.add (d, sig, P.G₀.encode d 0)⟩

/-- Concrete adaptive `d`-reading word-level distinct-message adversary querying the signing oracle
and returning a candidate `WordForgery` across the `module` boundary. -/
private def sampleDistinctWordForger (P : PairingGroupFamily) : WordAggForger P :=
  fun _ d pk => do
    let sig ← List.take 1 <$> ProbOracleComp.query (false, [true])
    return ⟨[pk], [[false]], P.G₀.add (d, sig, P.G₀.encode d 0)⟩

private theorem isOraclePPT_sampleKoskWordForger (P : PairingGroupFamily) :
    (sampleKoskWordForger P).IsOraclePPT := by
  unfold WordKoskForger.IsOraclePPT sampleKoskWordForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  · have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₀)
      (by realize_ppt : ComputableInPolyTime (fun p : WordInput P × List Bool =>
        p.1.groupParameters) (encProd (encWordInput P) encBits) P.G₀.encDesc)
    realize_ppt

private theorem isOraclePPT_sampleDistinctWordForger (P : PairingGroupFamily) :
    (sampleDistinctWordForger P).IsOraclePPT := by
  unfold WordAggForger.IsOraclePPT sampleDistinctWordForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  · have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₀)
      (by realize_ppt : ComputableInPolyTime (fun p : WordInput P × List Bool =>
        p.1.groupParameters) (encProd (encWordInput P) encBits) P.G₀.encDesc)
    realize_ppt

/-- Both concrete adaptive `d`-reading word adversaries satisfy `IsOraclePPT` across the `module`
boundary, and `wordKoskToSingleForger` preserves `IsOraclePPTOn` without requiring
`ComputableInPolyTime description`. -/
example :
    (sampleKoskWordForger primeDecodablePairing.toPairingGroupFamily).IsOraclePPT ∧
      (sampleDistinctWordForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT ∧
      IsOraclePPTOn primeDecodablePairing.G₀.encDiscreteLogInput (encProd encBits encBits)
        (fun inp => wordKoskToSingleForger primeDecodablePairing
          (sampleKoskWordForger primeDecodablePairing.toPairingGroupFamily) inp.1 inp.2) :=
  ⟨isOraclePPT_sampleKoskWordForger _, isOraclePPT_sampleDistinctWordForger _,
    isOraclePPT_wordKoskToSingleForger primeDecodablePairing (isOraclePPT_sampleKoskWordForger _)⟩

/-- External `module`-boundary instantiation of both asymptotic BGLS steps
`CoCDH.wordKoskEufCma_bgls` and `CoCDH.wordDistinctEufCma_bgls` over an arbitrary
`BiDecodablePairingGroupFamily`, computable homomorphism `ψ : G₁ →ₗ[ZMod q] G₀`, and arbitrary
polynomially bounded schedule `description` (no `ComputableInPolyTime description` required),
applied to the `d`-reading adaptive `IsOraclePPT` forgers. -/
example (P : BiDecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d),
      ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    Negligible (fun n => Game.succProbability (wordKoskGame
        P.toDecodablePairingGroupFamily n (description n)
        (sampleKoskWordForger P.toPairingGroupFamily n))) ∧
      Negligible (fun n => Game.succProbability (wordDistinctGame
        P n (description n) (sampleDistinctWordForger P.toPairingGroupFamily n))) := by
  have hKosk := CoCDH.wordKoskEufCma_bgls P.toDecodablePairingGroupFamily hCoCDH hdescription
  have hDist := CoCDH.wordDistinctEufCma_bgls P ψ hψ ψEncoded hψEncoded hψPoly hCoCDH hdescription
  exact ⟨Game.Indistinguishable.negligible_succProbability hKosk
      (sampleKoskWordForger P.toPairingGroupFamily) (isOraclePPT_sampleKoskWordForger _),
    Game.Indistinguishable.negligible_succProbability hDist
      (sampleDistinctWordForger P.toPairingGroupFamily) (isOraclePPT_sampleDistinctWordForger _)⟩

/-- External `module`-boundary check for `decWordKoskForgery` and `decWordForgery`: round-trip on
valid forgeries and total fallback on the malformed empty word `[]`. -/
example :
    let fK : WordKoskForgery :=
      ⟨[[true], [false]], [[true], [false, true]], [none, some 3], [true]⟩
    let fD : WordForgery := ⟨[[true], [false]], [[true], [false, true]], [true]⟩
    decWordKoskForgery.decode (encWordKoskForgery fK) = fK ∧
      decWordKoskForgery.decode [] = ⟨[], [], [], []⟩ ∧
      decWordForgery.decode (encWordForgery fD) = fD ∧
      decWordForgery.decode [] = ⟨[], [], []⟩ := by
  refine ⟨decWordKoskForgery.decode_enc _, ?_, decWordForgery.decode_enc _, ?_⟩
  · simp [decWordKoskForgery, Decoder.map, Decoder.pair, Decoder.list, Decoder.bits]
  · simp [decWordForgery, Decoder.map, Decoder.pair, Decoder.list, Decoder.bits]

/-- `wordAggregateVerify` accepts an honest encoded 2-signer aggregate signature (for nonzero
secret scalars) and rejects mismatched key/hash lengths, empty key lists, identity keys,
non-subgroup keys, and non-canonical signatures across the `module` boundary. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α β : ZMod (P.G₀.order d)) (hα : α ≠ 0) (hβ : β ≠ 0) (h₁ h₂ : P.G₀.Carrier d) :
    wordAggregateVerify P d
        [P.G₁.encode d (α • P.G₁.generator d), P.G₁.encode d (β • P.G₁.generator d)]
        [h₁, h₂] (P.G₀.encode d (α • h₁ + β • h₂)) = true ∧
      wordAggregateVerify P d [P.G₁.encode d (α • P.G₁.generator d)] [h₁, h₂]
        (P.G₀.encode d (α • h₁)) = false ∧
      wordAggregateVerify P d [] [] (P.G₀.encode d 0) = false := by
  have hhon := wordAggregateVerify_honest P d [α, β] [h₁, h₂] (by simp) rfl
    (fun s hs => by
      rcases List.mem_cons.mp hs with rfl | h2
      · exact hα
      · exact (List.mem_singleton.mp h2) ▸ hβ)
  refine ⟨by simpa only [List.map_cons, List.map_nil, List.zipWith_cons_cons,
      List.zipWith_nil_left, List.sum_cons, List.sum_nil, add_zero] using hhon,
    by simp [wordAggregateVerify], wordAggregateVerify_nil P d [] _⟩

/-- Universal rejection of identity-key injection and universal zero-key forgery on any
`BiDecodablePairingGroupFamily`: appending `P.G₁.encode d 0` onto any honest signature fails,
replicating `P.G₁.encode d 0` fails on every digest list `hs` (including `[]`), any non-canonical
`G₁` key fails, and any non-canonical `G₀` signature fails. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk₀ badPk sig₀ badSig : List Bool) (h₀ : P.G₀.Carrier d)
    (hs hsExtra : List (P.G₀.Carrier d)) (hne : hsExtra ≠ [])
    (hbadPk : P.isElem₁ (d, badPk) = false) (hbadSig : P.isElem₀ (d, badSig) = false) :
    wordAggregateVerify P d
        (pk₀ :: List.replicate hsExtra.length (P.G₁.encode d 0)) (h₀ :: hsExtra) sig₀ = false ∧
      wordAggregateVerify P d (List.replicate hs.length (P.G₁.encode d 0)) hs
        (P.G₀.encode d 0) = false ∧
      wordAggregateVerify P d (pk₀ :: List.replicate hsExtra.length badPk) (h₀ :: hsExtra) sig₀ =
        false ∧
      wordAggregateVerify P d [pk₀] [h₀] badSig = false := by
  have hpos : 0 < hsExtra.length := List.length_pos_iff.mpr hne
  have hmem0 : P.G₁.encode d 0 ∈ pk₀ :: List.replicate hsExtra.length (P.G₁.encode d 0) :=
    List.mem_cons_of_mem pk₀ (List.mem_replicate.mpr ⟨Nat.ne_of_gt hpos, rfl⟩)
  have hmemBad : badPk ∈ pk₀ :: List.replicate hsExtra.length badPk :=
    List.mem_cons_of_mem pk₀ (List.mem_replicate.mpr ⟨Nat.ne_of_gt hpos, rfl⟩)
  refine ⟨wordAggregateVerify_eq_false_of_mem_zero P d hmem0 _ _, ?_,
    wordAggregateVerify_eq_false_of_not_isElem₁ P d hmemBad hbadPk _ _,
    wordAggregateVerify_eq_false_of_not_isElem₀ P d [pk₀] [h₀] hbadSig⟩
  cases hs with
  | nil => exact wordAggregateVerify_nil P d [] _
  | cons h rest =>
    exact wordAggregateVerify_eq_false_of_mem_zero P d
      (List.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩) _ _

/-- Concrete `biDecodablePrimePairing` (`d7`) positive and negative regression checks for
`wordAggregateVerify`: accepts an honest 2-signer aggregate, and rejects a tampered canonical
signature, unreduced zero-pairing key injection (`Nat.bits 7`), universal zero-key forgery,
shifted non-subgroup key substitution (`Nat.bits 9` for `2 : ZMod 7`), identity key injection
(`encode d7 0`), non-canonical signature (`Nat.bits 8`), and empty key/hash lists. -/
example :
    let P := biDecodablePrimePairing
    let pk2 := P.G₁.encode d7 (2 : ZMod 7)
    let pk3 := P.G₁.encode d7 (3 : ZMod 7)
    let pk0 := P.G₁.encode d7 (0 : ZMod 7)
    let h1 : P.G₀.Carrier d7 := (4 : ZMod 7)
    let h2 : P.G₀.Carrier d7 := (5 : ZMod 7)
    let sig1 := P.G₀.encode d7 ((2 : ZMod 7) • h1)
    let sig12 := P.G₀.encode d7 ((2 : ZMod 7) • h1 + (3 : ZMod 7) • h2)
    let sigBad := P.G₀.encode d7 ((2 : ZMod 7) • h1 + 1)
    wordAggregateVerify P d7 [pk2, pk3] [h1, h2] sig12 = true ∧
      wordAggregateVerify P d7 [pk2] [h1] sig1 = true ∧
      wordAggregateVerify P d7 [pk2] [h1] sigBad = false ∧
      wordAggregateVerify P d7 [pk2, Nat.bits 7] [h1, h2] sig1 = false ∧
      wordAggregateVerify P d7 [Nat.bits 7, Nat.bits 7] [h1, h2] (P.G₀.encode d7 0) = false ∧
      wordAggregateVerify P d7 [Nat.bits 9, pk3] [h1, h2] sig12 = false ∧
      wordAggregateVerify P d7 [pk2, pk0] [h1, h2] sig1 = false ∧
      wordAggregateVerify P d7 [pk2] [h1] (Nat.bits 8) = false ∧
      wordAggregateVerify P d7 [] [] (P.G₀.encode d7 0) = false := by
  let P := biDecodablePrimePairing
  have h12 : wordAggregateVerify P d7 [P.G₁.encode d7 (2 : ZMod 7), P.G₁.encode d7 (3 : ZMod 7)]
      [(4 : ZMod 7), (5 : ZMod 7)]
      (P.G₀.encode d7 ((2 : ZMod 7) • (4 : ZMod 7) + (3 : ZMod 7) • (5 : ZMod 7))) = true := by
    have h := wordAggregateVerify_honest P d7 [(2 : ZMod 7), (3 : ZMod 7)]
      [(4 : ZMod 7), (5 : ZMod 7)] (by decide) rfl (by decide)
    simpa [P, biDecodablePrimePairing, primeDecodablePairing, primeDecodableFields,
      primeFields, PrimeOrderGroupFamily.self] using h
  have h1 : wordAggregateVerify P d7 [P.G₁.encode d7 (2 : ZMod 7)] [(4 : ZMod 7)]
      (P.G₀.encode d7 ((2 : ZMod 7) • (4 : ZMod 7))) = true := by
    have h := wordAggregateVerify_honest P d7 [(2 : ZMod 7)] [(4 : ZMod 7)]
      (by decide) rfl (by decide)
    simpa [P, biDecodablePrimePairing, primeDecodablePairing, primeDecodableFields,
      primeFields, PrimeOrderGroupFamily.self] using h
  have hbadSigEq : wordAggregateVerify P d7 [P.G₁.encode d7 (2 : ZMod 7)] [(4 : ZMod 7)]
      (P.G₀.encode d7 ((2 : ZMod 7) • (4 : ZMod 7) + 1)) = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨typedPks, σ, _, _, hpks, hdec, _, hpair⟩ :=
      (wordAggregateVerify_eq_true_iff P d7 _ _ _).mp ht
    have hσ : σ = (2 : ZMod 7) • (4 : ZMod 7) + 1 := by
      have := hdec.symm.trans (P.decode₀_encode d7 ((2 : ZMod 7) • (4 : ZMod 7) + 1))
      exact Option.some.inj this
    have htp : typedPks = [(2 : ZMod 7)] := by
      have hmap : typedPks.map (P.G₁.encode d7) = ([(2 : ZMod 7)] : List (ZMod 7)).map
          (P.G₁.encode d7) := hpks.symm
      exact List.map_injective_iff.mpr (P.G₁.encode_injective d7) hmap
    subst hσ htp
    revert hpair
    decide
  have hb7 : P.isElem₁ (d7, Nat.bits 7) = false := by decide
  have hb9 : P.isElem₁ (d7, Nat.bits 9) = false := by decide
  have hb8 : P.isElem₀ (d7, Nat.bits 8) = false := by decide
  exact ⟨h12, h1, hbadSigEq,
    wordAggregateVerify_eq_false_of_not_isElem₁ P d7 (by simp) hb7 _ _,
    wordAggregateVerify_eq_false_of_not_isElem₁ P d7 (by simp) hb7 _ _,
    wordAggregateVerify_eq_false_of_not_isElem₁ P d7 (by simp) hb9 _ _,
    wordAggregateVerify_eq_false_of_mem_zero P d7 (List.mem_cons_of_mem _ List.mem_cons_self) _ _,
    wordAggregateVerify_eq_false_of_not_isElem₀ P d7 _ _ hb8,
    wordAggregateVerify_nil P d7 [] _⟩

/-- Regression check on the polytime-certified cofactor-2 `BiDecodablePairingGroupFamily` over
every odd prime `q > 2`: honest non-empty nonzero aggregate signatures verify, while all three
cofactor-2 attack vectors (rogue-cosigner torsion injection onto any honest signature, universal
zero-key forgery under `cofactor2TorsionWord`, and non-subgroup `cofactor2ShiftedWord` key
substitution) are universally rejected by `wordAggregateVerify`. -/
example (d : Cofactor2OddPrime) (u : ZMod d.val) (hu : u ≠ 0)
    (h₀ : ZMod d.val) (sig₀ : List Bool)
    (hs hsExtra : List (cofactor2PairingFamily.G₀.Carrier d)) (hne : hsExtra ≠ [])
    (us : List (ZMod d.val)) :
    let P := cofactor2PairingFamily
    let pk₀ := P.G₁.encode d u
    let pkTwist := cofactor2TorsionWord d
    wordAggregateVerify P d [pk₀] [h₀] (P.G₀.encode d (u * h₀)) = true ∧
      wordAggregateVerify P d (pk₀ :: List.replicate hsExtra.length pkTwist)
        (h₀ :: hsExtra) sig₀ = false ∧
      wordAggregateVerify P d (List.replicate hs.length pkTwist) hs
        (P.G₀.encode d (0 : ZMod d.val)) = false ∧
      wordAggregateVerify P d (us.map (cofactor2ShiftedWord d)) hs sig₀ = false := by
  have hnotTwist := (cofactor2TorsionWord_spec d).2
  have hhon := wordAggregateVerify_honest cofactor2PairingFamily d [u] [h₀] (by simp) rfl
    (fun s hs => (List.mem_singleton.mp hs) ▸ hu)
  have hmemTwist :
      cofactor2TorsionWord d ∈
        cofactor2PairingFamily.G₁.encode d u ::
          List.replicate hsExtra.length (cofactor2TorsionWord d) :=
    List.mem_cons_of_mem _
      (List.mem_replicate.mpr ⟨Nat.ne_of_gt (List.length_pos_iff.mpr hne), rfl⟩)
  have hhon' : wordAggregateVerify cofactor2PairingFamily d
      [cofactor2PairingFamily.G₁.encode d u] [h₀]
      (cofactor2PairingFamily.G₀.encode d (u * h₀)) = true := by
    change wordAggregateVerify cofactor2PairingFamily d
      [cofactor2PairingFamily.G₁.encode d (u * (1 : ZMod d.val))] [h₀]
      (cofactor2PairingFamily.G₀.encode d (u * h₀ + (0 : ZMod d.val))) = true at hhon
    simpa only [mul_one, add_zero] using hhon
  refine ⟨hhon',
    wordAggregateVerify_eq_false_of_not_isElem₁ cofactor2PairingFamily d hmemTwist hnotTwist _ _,
    ?_, ?_⟩
  · cases hs with
    | nil => exact wordAggregateVerify_nil cofactor2PairingFamily d [] _
    | cons h rest =>
      exact wordAggregateVerify_eq_false_of_not_isElem₁ cofactor2PairingFamily d
        (List.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩) hnotTwist _ _
  · cases us with
    | nil => exact wordAggregateVerify_nil cofactor2PairingFamily d hs sig₀
    | cons x xs =>
      exact wordAggregateVerify_eq_false_of_not_isElem₁ cofactor2PairingFamily d
        List.mem_cons_self (cofactor2ShiftedWord_spec d x).2 hs sig₀

/-- `wordKoskCertified` and `wordKoskAdmissible` check challenge-key freshness (`asigFresh`,
allowing multiple fresh challenge entries `countP ≥ 1`) and co-signer secret-key certification
across the `module` boundary, strictly generalizing fixed-group `countP = 1` `koskAdmissible`. -/
example (P : PairingGroupFamily) (d : P.G₀.Desc) (pk : List Bool) (sk : ℕ) :
    let pk' := P.G₁.smul (d, sk, P.G₁.encode d (P.G₁.generator d))
    wordKoskCertified P d pk (pk, none) = true ∧
      wordKoskCertified P d pk (pk', some sk) = true ∧
      wordKoskAdmissible P d pk [pk, pk'] [[false], [true]] [none, some sk] [[true]] = true ∧
      wordKoskAdmissible P d pk [pk, pk] [[false], [true]] [none, none] [] = true ∧
      wordKoskAdmissible P d pk [pk, pk'] [[true], [false]] [none, some sk]
        [[true], [false]] = false := by
  intro pk'
  by_cases heq : pk' = pk <;>
    simp [wordKoskCertified, wordKoskAdmissible, AggregateSignature.asigFresh, heq, pk']

/-- Multi-fresh (`countP = 2`) KOSK boundary witness on `biDecodablePrimePairing` at `d7`:
`[pk, pk]` on two distinct unqueried messages `[[false], [true]]` is accepted by BOTH
`wordAggregateVerify` AND `wordKoskAdmissible` (while fixed-group `koskAdmissible` rejects it). -/
example :
    let P := biDecodablePrimePairing
    let pk := P.G₁.encode d7 (3 : ZMod 7)
    let h1 : P.G₀.Carrier d7 := (4 : ZMod 7)
    let h2 : P.G₀.Carrier d7 := (5 : ZMod 7)
    let sig := P.G₀.encode d7 ((3 : ZMod 7) • (h1 + h2))
    wordAggregateVerify P d7 [pk, pk] [h1, h2] sig = true ∧
      wordKoskAdmissible P.toPairingGroupFamily d7 pk [pk, pk] [[false], [true]] [none, none] [] =
        true ∧
      koskAdmissible P.toPairingGroupFamily d7 (3 : ZMod 7) [(3 : ZMod 7), 3]
        [[false], [true]] [none, none] [] = false := by
  intro P pk h1 h2 sig
  have hhon := wordAggregateVerify_honest P d7 [(3 : ZMod 7), 3] [(4 : ZMod 7), 5]
    (by decide) rfl (by decide)
  have h3 : (3 : ZMod 7) * P.G₁.generator d7 = 3 := by decide
  have hsig : (3 : ZMod 7) * 4 + 3 * 5 = 3 * (4 + 5) := by decide
  refine ⟨by simpa [pk, h1, h2, sig, h3, hsig] using hhon,
    by simp [wordKoskAdmissible, AggregateSignature.asigFresh, wordKoskCertified],
    by simp [koskAdmissible]⟩

/-- Both native word games unfold across the `module` boundary and reject empty outputs with
probability `0`; `wordDistinctGame` also rejects duplicate messages and non-canonical `G₁` keys
(`Nat.bits 8` modulo `7`) with probability `0`. -/
example (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] :
    wordKoskGame P.toDecodablePairingGroupFamily n d (fun _ _ => pure ⟨[], [], [], []⟩) true = 0 ∧
      wordDistinctGame P n d (fun _ _ => pure ⟨[], [], []⟩) true = 0 ∧
      wordDistinctGame P n d (fun _ pk => pure ⟨[pk, pk], [[false], [false]], P.G₀.encode d 0⟩)
        true = 0 ∧
      wordDistinctGame biDecodablePrimePairing n d7
        (fun _ pk => pure ⟨[pk, Nat.bits 8], [[false], [true]],
          biDecodablePrimePairing.G₀.encode d7 0⟩) true = 0 := by
  have hbad : biDecodablePrimePairing.isElem₁ (d7, Nat.bits 8) = false := by
    decide
  simp [wordKoskGame, wordDistinctGame, ROMSignature.routeWordProgram, hashAll, wordKoskAdmissible,
    AggregateSignature.asigFresh, ProbOracleComp.runWith_pure, interp_norm, pmf_norm, hbad]

/-- Explicit 1-query `d`-reading uniform strict oracle-PPT forger breaking `wordDistinctGame` on
`biDecodablePrimePairing` for every prime `d` by querying `H([])` and computing `pk * H([])`. -/
private def breakBglsDistinctForger :
    WordAggForger biDecodablePrimePairing.toPairingGroupFamily :=
  fun _ d pk => do
    let lim := (encNat (biDecodablePrimePairing.G₀.order d)).length
    let hWord ← List.take lim <$> ProbOracleComp.query (true, [])
    let sig := biDecodablePrimePairing.G₀.smul (d, ofBits pk, hWord)
    return ⟨[pk], [[]], sig⟩

/-- Explicit 1-query `d`-reading uniform strict oracle-PPT forger breaking `wordKoskGame` on
`biDecodablePrimePairing` for every prime `d` by querying `H([])` and computing `pk * H([])`. -/
private def breakBglsKoskForger :
    WordKoskForger biDecodablePrimePairing.toPairingGroupFamily :=
  fun _ d pk => do
    let lim := (encNat (biDecodablePrimePairing.G₀.order d)).length
    let hWord ← List.take lim <$> ProbOracleComp.query (true, [])
    let sig := biDecodablePrimePairing.G₀.smul (d, ofBits pk, hWord)
    return ⟨[pk], [[]], [none], sig⟩

private theorem isOraclePPT_breakBglsDistinctForger : breakBglsDistinctForger.IsOraclePPT := by
  realize_ppt [WordAggForger.IsOraclePPT, breakBglsDistinctForger]

private theorem isOraclePPT_breakBglsKoskForger : breakBglsKoskForger.IsOraclePPT := by
  realize_ppt [WordKoskForger.IsOraclePPT, breakBglsKoskForger]

private local instance instFintypeCarrierPrime (d : PrimeDesc) :
    Fintype (biDecodablePrimePairing.G₀.Carrier d) := by
  haveI : NeZero d.val := ⟨d.property.ne_zero⟩
  exact inferInstanceAs (Fintype (ZMod d.val))

private theorem runWith_routeWord_breakQuery (n : ℕ) (d : PrimeDesc) (sk : List Bool)
    {α : Type} (f : List Bool → α) :
    ProbOracleComp.runWith
      (ROMSignature.handler (biDecodablePrimePairing.blsNativeROMScheme n d) sk)
      (ROMSignature.routeWordProgram
        ⟨biDecodablePrimePairing.G₀.encode d, biDecodablePrimePairing.G₀.encode_injective d⟩
        (do
          let lim := (encNat (biDecodablePrimePairing.G₀.order d)).length
          let hWord ← List.take lim <$> ProbOracleComp.query (true, [])
          return f hWord))
      ([], []) =
    (PMF.uniformOfFintype (biDecodablePrimePairing.G₀.Carrier d)).bind fun h =>
      PMF.pure (f (biDecodablePrimePairing.G₀.encode d h), ([([], h)], [])) := by
  have : NeZero d.val := ⟨d.property.ne_zero⟩
  have hO0 : ROMSignature.oracle (biDecodablePrimePairing.G₀.Carrier d) ([] : List Bool) [] =
      (PMF.uniformOfFintype (biDecodablePrimePairing.G₀.Carrier d)).bind fun h =>
        PMF.pure (h, [([], h)]) := ROMSignature.run_oracle_of_lookup_eq_none rfl
  simp only [ROMSignature.run_interpret_routeWordProgram, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_query,
    ROMSignature.wordQuery, OracleComp.interpret_map, OracleComp.interpret_query, pmf_norm]
  simp only [ROMSignature.handler, Functor.map, StateT.map, hO0, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun h _ => ?_
  have htake : List.take (encNat d.val).length h.val.bits = h.val.bits :=
    List.take_of_length_le (length_encNat_mono (Nat.le_of_lt (ZMod.val_lt h)))
  simp only [Prod.map, id_eq, Function.Embedding.coeFn_mk, htake]

private theorem smul_ofBits_encode_eq (d : PrimeDesc) (α h : ZMod d.val) :
    primeSMul (d, ofBits α.val.bits, h.val.bits) = (α * h).val.bits := by
  have : NeZero d.val := ⟨d.property.ne_zero⟩
  change biDecodablePrimePairing.G₀.smul (d, ofBits α.val.bits,
    biDecodablePrimePairing.G₀.encode d h) = biDecodablePrimePairing.G₀.encode d (α • h)
  rw [ofBits_bits, biDecodablePrimePairing.G₀.smul_encode, ZMod.natCast_zmod_val]

private theorem succProbability_wordDistinctGame_break_eq_one (n : ℕ) (d : PrimeDesc) :
    Game.succProbability
      (wordDistinctGame biDecodablePrimePairing n d (breakBglsDistinctForger n)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  unfold wordDistinctGame
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  supp_cases hkeys [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with ⟨α, -, rfl⟩
  dsimp only [breakBglsDistinctForger]
  rw [runWith_routeWord_breakQuery]
  simp only [pmf_norm, hashAll]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h _ => ?_
  have hlook : (ROMSignature.oracle (ZMod d.val) ([] : List Bool)).run [([], h)] =
      PMF.pure (h, [([], h)]) := ROMSignature.run_oracle_of_lookup_eq_some (by simp)
  have he₁ : biDecodablePrimePairing.isElem₁ (d, α.val.bits) = true :=
    biDecodablePrimePairing.G₁Dec.isElem_encode d α
  have he₀ : primeDecodablePairing.isElem₀ (d, (α * h).val.bits) = true :=
    biDecodablePrimePairing.toDecodableG₀.isElem_encode d (α * h)
  have hpair : ∀ (a b : ZMod d.val),
      primePairEncoded (d, a.val.bits, b.val.bits) = (a * b).val.bits :=
    fun a b => biDecodablePrimePairing.pairEncoded_encode d a b
  have hadd : ∀ (a b : ZMod d.val), primeAdd (d, a.val.bits, b.val.bits) = (a + b).val.bits :=
    fun a b => biDecodablePrimePairing.GT.add_encode d a b
  simp only [List.mapM_cons, List.mapM_nil, interp_norm, StateT.run_bind, StateT.run_pure, hlook,
    pmf_norm, smul_eq_mul, mul_one, smul_ofBits_encode_eq, AggregateSignature.asigFresh, he₁, he₀,
    hpair, hadd, List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_self,
    decide_true, List.all_cons, List.all_nil, List.length_cons, List.length_nil,
    List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
    List.zip_cons_cons, List.zip_nil_right, List.any_cons, List.any_nil, Bool.and_true,
    Bool.true_and, Bool.or_false, zero_add, mul_comm, beq_self_eq_true]

private theorem succProbability_wordKoskGame_break_eq_one (n : ℕ) (d : PrimeDesc) :
    Game.succProbability
      (wordKoskGame biDecodablePrimePairing.toDecodablePairingGroupFamily n d
        (breakBglsKoskForger n)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  unfold wordKoskGame
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  supp_cases hkeys [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with ⟨α, -, rfl⟩
  dsimp only [breakBglsKoskForger]
  rw [runWith_routeWord_breakQuery]
  simp only [pmf_norm, hashAll]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h _ => ?_
  have hlook : (ROMSignature.oracle (ZMod d.val) ([] : List Bool)).run [([], h)] =
      PMF.pure (h, [([], h)]) := ROMSignature.run_oracle_of_lookup_eq_some (by simp)
  have he₀ : primeDecodablePairing.isElem₀ (d, (α * h).val.bits) = true :=
    biDecodablePrimePairing.toDecodableG₀.isElem_encode d (α * h)
  have hpair : ∀ (a b : ZMod d.val),
      primePairEncoded (d, a.val.bits, b.val.bits) = (a * b).val.bits :=
    fun a b => biDecodablePrimePairing.pairEncoded_encode d a b
  have hadd : ∀ (a b : ZMod d.val), primeAdd (d, a.val.bits, b.val.bits) = (a + b).val.bits :=
    fun a b => biDecodablePrimePairing.GT.add_encode d a b
  simp only [List.mapM_cons, List.mapM_nil, interp_norm, StateT.run_bind, StateT.run_pure, hlook,
    pmf_norm, smul_eq_mul, mul_one, smul_ofBits_encode_eq, wordKoskAdmissible, wordKoskCertified,
    AggregateSignature.asigFresh, he₀, hpair, hadd, List.not_mem_nil, not_false_eq_true, and_self,
    decide_true, List.all_cons, List.all_nil, List.length_cons, List.length_nil,
    List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
    List.zip_cons_cons, List.zip_nil_right, List.any_cons, List.any_nil, Bool.and_true,
    Bool.true_and, Bool.or_false, Bool.true_or, zero_add, mul_comm, beq_self_eq_true]

/-- Checked negative witness for `wordKoskMultiFreshGame` (and hence full-`asigFresh`
`wordKoskGame`): `List.replicate 7 pk` on `d7` has multiplicity `7 ≥ 2` and wins with `0` queries
and probability `1` (showing sharpness of the `budget / order` small-order term). -/
example :
    wordKoskMultiFreshGame biDecodablePrimePairing.toDecodablePairingGroupFamily 0 d7
      (fun d pk => pure ⟨List.replicate 7 pk, List.replicate 7 [], List.replicate 7 none,
        biDecodablePrimePairing.G₀.encode d 0⟩) = PMF.pure true := by
  unfold wordKoskMultiFreshGame
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  supp_cases hkeys [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with ⟨α, -, rfl⟩
  have hO0 :
      (ROMSignature.oracle (biDecodablePrimePairing.G₀.Carrier d7) ([] : List Bool)).run [] =
      (PMF.uniformOfFintype (biDecodablePrimePairing.G₀.Carrier d7)).bind fun h =>
        PMF.pure (h, [([], h)]) := ROMSignature.run_oracle_of_lookup_eq_none rfl
  have hlook : ∀ h : ZMod 7,
      (ROMSignature.oracle (biDecodablePrimePairing.G₀.Carrier d7) ([] : List Bool)).run
        [([], h)] = PMF.pure (h, [([], h)]) :=
    fun h => ROMSignature.run_oracle_of_lookup_eq_some (by simp)
  simp only [ROMSignature.routeWordProgram, OracleComp.interpret_pure,
    ProbOracleComp.runWith_pure, hashAll, List.replicate, List.mapM_cons, List.mapM_nil,
    interp_norm, StateT.run_bind, StateT.run_pure, hO0, hlook, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun h hh => ?_
  have he₀ : biDecodablePrimePairing.isElem₀ (d7, biDecodablePrimePairing.G₀.encode d7 0) =
      true := biDecodablePrimePairing.toDecodableG₀.isElem_encode d7 (0 : ZMod 7)
  simp only [wordKoskAdmissible, wordKoskCertified, AggregateSignature.asigFresh, he₀,
    List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
    List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil, List.countP_cons, List.countP_nil,
    List.not_mem_nil, not_false_eq_true, and_self, decide_true, Bool.and_true, Bool.true_and,
    Bool.or_false, Bool.true_or, beq_self_eq_true]
  have hpair : ∀ (a b : ZMod 7),
      primePairEncoded (d7, a.val.bits, b.val.bits) = (a * b).val.bits :=
    fun a b => biDecodablePrimePairing.pairEncoded_encode d7 a b
  have hadd : ∀ (a b : ZMod 7),
      primeAdd (d7, a.val.bits, b.val.bits) = (a + b).val.bits :=
    fun a b => biDecodablePrimePairing.GT.add_encode d7 a b
  have h7 : (0 : ZMod 7) + h * (α • 1) + h * (α • 1) + h * (α • 1) + h * (α • 1) +
      h * (α • 1) + h * (α • 1) + h * (α • 1) = (0 : ZMod 7) * 1 := by
    clear hh he₀ hpair hadd; revert α h; decide
  have hge2 : decide (2 ≤ ((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) = true := by decide
  simp only [hpair, hadd, h7, ↓reduceIte, hge2, beq_self_eq_true, Bool.and_true]

/-- Negative security witnesses for `WordDistinctEUFCMA` and `WordKoskEUFCMA` on an arbitrary
(possibly non-computable) prime schedule `description : ℕ → PrimeDesc`: the `d`-reading 1-query
uniform strict oracle-PPT forgers break both games with probability `1` with zero computability
assumption on `description`. -/
example (description : ℕ → PrimeDesc) :
    ¬ WordDistinctEUFCMA biDecodablePrimePairing description ∧
      ¬ WordKoskEUFCMA biDecodablePrimePairing.toDecodablePairingGroupFamily description := by
  refine ⟨?_, ?_⟩
  · intro hsec
    have hneg := hsec breakBglsDistinctForger isOraclePPT_breakBglsDistinctForger
    refine not_negligible_of_eventually_ge (by norm_num : (1 : ℝ≥0) ≠ 0)
      (Filter.Eventually.of_forall fun n => ?_) hneg
    simp [Game.advantage_pure_false, succProbability_wordDistinctGame_break_eq_one n]
  · intro hsec
    have hneg := hsec breakBglsKoskForger isOraclePPT_breakBglsKoskForger
    refine not_negligible_of_eventually_ge (by norm_num : (1 : ℝ≥0) ≠ 0)
      (Filter.Eventually.of_forall fun n => ?_) hneg
    simp [Game.advantage_pure_false, succProbability_wordKoskGame_break_eq_one n]

end CslibFrontierTests.Crypto.BGLSWordSecurity

end BGLSWordSecuritySection

/-! ## BGLSConcrete -/

section BGLSConcreteSection

namespace CslibFrontierTests.Crypto.BGLSConcrete

open Cslib Cslib.Crypto Cslib.Crypto.BGLS Cslib.Crypto.PairingGroupFamily
  Cslib.Crypto.Protocols Cslib.Probability Cslib.Probability.ControlTime
open _root_.Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

local instance (d : PrimeDesc) : Fact d.val.Prime := ⟨d.property⟩

private local instance instFintypeCarrierPrimeConcrete (d : PrimeDesc) :
    Fintype (biDecodablePrimePairing.G₀.Carrier d) := by
  haveI : NeZero d.val := ⟨d.property.ne_zero⟩
  exact inferInstanceAs (Fintype (ZMod d.val))

private abbrev d19 : PrimeDesc := ⟨19, by decide⟩

private abbrev d2003 : PrimeDesc := ⟨2003, by norm_num⟩

/-- Finite-control co-CDH zero-solver exact `(2*q - 1)/q^2` win probability on `primePairing` at
`d7`, `(19)⁻¹` lower bound at `d19`, and `WithinCoCDHControl` refutation below `7⁻¹`. -/
example :
    (coCdhZeroSolver primePairing).IsPPT ∧
      Game.succProbability
          (primePairing.G₀.coCdhGame primePairing.G₁ (fun _ => PMF.pure d7)
            (coCdhZeroSolver primePairing) 0) = (13 : ℝ≥0) / 49 ∧
      (19 : ℝ≥0)⁻¹ ≤
        Game.succProbability
          (primePairing.G₀.coCdhGame primePairing.G₁ (fun _ => PMF.pure d19)
            (coCdhZeroSolver primePairing) 0) ∧
      ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        (∀ n, WithinCoCDHControl primePairing n B (coCdhZeroSolver primePairing)) ∧
        ¬ Game.SuccWithin (primePairing.G₀.coCdhGame primePairing.G₁ fun _ => PMF.pure d7)
            (WithinCoCDHControl primePairing) (fun _ _ => (8 : ℝ≥0)⁻¹) := by
  obtain ⟨B, hB, hwB⟩ := exists_withinCoCDHControl_coCdhZeroSolver primePairing
  have h7 : Game.succProbability (primePairing.G₀.coCdhGame primePairing.G₁
      (fun _ => PMF.pure d7) (coCdhZeroSolver primePairing) 0) = (13 : ℝ≥0) / 49 := by
    rw [succProbability_coCdhGame_zeroSolver_eq]
    norm_num [primePairing, d7]
  have h19 : (19 : ℝ≥0)⁻¹ ≤ Game.succProbability (primePairing.G₀.coCdhGame primePairing.G₁
      (fun _ => PMF.pure d19) (coCdhZeroSolver primePairing) 0) :=
    inv_le_succProbability_coCdhGame_zeroSolver primePairing (fun _ => PMF.pure d19)
      fun d hd => by
        rw [PMF.mem_support_pure_iff] at hd
        subst hd
        rfl
  refine ⟨isPPT_coCdhZeroSolver primePairing, h7, h19, B, hB, hwB,
    not_cocdh_succWithin_of_zeroSolver primePairing (fun _ => PMF.pure d7) (hwB 0)
      (fun d hd => by rw [PMF.mem_support_pure_iff] at hd; subst hd; rfl) (by norm_num)⟩

/-- Inline `< 1` regime checks for `bglsKoskConcreteError` and `bglsDistinctConcreteError` at
concrete clocks and with `savedCoinBudget` for `e ≥ 1` (`c = 1, e = 1, keyC = 1, keyD = 1`) at
`n = 20`, plus a negative `wordUnrestrictedGame` check on the empty forgery `⟨[], [], []⟩`. -/
example :
    bglsKoskConcreteError 2 1000 16 (1 / 1000) < 1 ∧
      bglsDistinctConcreteError 2 16 (1 / 1000) < 1 ∧
      bglsKoskConcreteError (savedCoinBudget 1 1 1 1 20) (2 ^ 16) 20 (1 / 2 ^ 16) < 1 ∧
      bglsDistinctConcreteError (savedCoinBudget 1 1 1 1 20) 20 (1 / 2 ^ 16) < 1 ∧
      wordUnrestrictedGame biDecodablePrimePairing 0 d7 (fun _ _ => pure ⟨[], [], []⟩) =
        PMF.pure false := by
  have hneg : wordUnrestrictedGame biDecodablePrimePairing 0 d7
      (fun _ _ => pure ⟨[], [], []⟩) = PMF.pure false := by
    simp [wordUnrestrictedGame, ROMSignature.routeWordProgram, ProbOracleComp.runWith_pure,
      interp_norm, pmf_norm, hashAll, AggregateSignature.asigFresh, PMF.bind_const]
  refine ⟨?_, ?_, ?_, ?_, hneg⟩ <;>
    · simp only [bglsKoskConcreteError, bglsDistinctConcreteError, savedCoinBudget]
      norm_num

/-- Deterministic `0`-work-tape machine emitting `m + 1` `false` bits and halting in `m + 1` steps:
`m = 1` emits `encWordForgery ⟨[], [], []⟩` (`clock = 2`) and `m = 2` emits
`encWordKoskForgery ⟨[], [], [], []⟩` (`clock = 3`). -/
private def emitFalseTr (m : ℕ) (q : Fin (m + 1)) (_ : Option Bool) (_ : Fin 0 → Option Bool) :
    Turing.Action 0 Bool (Fin (m + 1)) :=
  if h : q.val < m then ⟨0, Fin.elim0, some false, some ⟨q.val + 1, by omega⟩⟩
  else ⟨0, Fin.elim0, some false, none⟩

private def emitFalseTM (m : ℕ) : Turing.MultiTapeTM 0 Bool (Fin (m + 1)) :=
  Turing.MultiTapeTM.ofTr ⟨0, Nat.zero_lt_succ m⟩ (emitFalseTr m)

private theorem emitFalseTM_run (m : ℕ) (w : List Bool) :
    ((emitFalseTM m).runFrom ((emitFalseTM m).initCfg w) (m + 1)).output =
      List.replicate (m + 1) false := by
  have hstep (q : Fin (m + 1)) (c : Turing.Cfg 0 Bool (Fin (m + 1)) w) (hq : c.state = some q) :
      (emitFalseTM m).step c =
        ⟨(emitFalseTr m q c.inputSymbol c.workTapeSymbols).state, c.inputPos, c.workTapes,
          c.workTapePos, c.output ++ [false]⟩ := by
    rw [Turing.MultiTapeTM.step_of_state hq, emitFalseTM, Turing.MultiTapeTM.tr_ofTr]
    have h0 : (emitFalseTr m q c.inputSymbol c.workTapeSymbols).inputTape = 0 := by
      dsimp only [emitFalseTr]; split_ifs <;> rfl
    have hout : (emitFalseTr m q c.inputSymbol c.workTapeSymbols).output = some false := by
      dsimp only [emitFalseTr]; split_ifs <;> rfl
    refine Turing.Cfg.ext rfl ?_ (Subsingleton.elim _ _) (Subsingleton.elim _ _) ?_
    · simp [Turing.Action.apply, h0]
    · simp [Turing.Action.apply, hout]
  have hrun : ∀ k (hk : k ≤ m),
      (emitFalseTM m).runFrom ((emitFalseTM m).initCfg w) k =
        ⟨some ⟨k, by omega⟩, ((emitFalseTM m).initCfg w).inputPos,
          ((emitFalseTM m).initCfg w).workTapes, ((emitFalseTM m).initCfg w).workTapePos,
          List.replicate k false⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply', ← Turing.MultiTapeTM.runFrom,
        ih (by omega), hstep ⟨k, by omega⟩ _ rfl]
      simp [emitFalseTr, show k < m by omega, List.replicate_succ']
  rw [Turing.MultiTapeTM.runFrom, Function.iterate_succ_apply', ← Turing.MultiTapeTM.runFrom,
    hrun m le_rfl, hstep ⟨m, Nat.lt_succ_self m⟩ _ rfl]
  simp [List.replicate_succ']

/-- Concrete `< 1` regime instantiation of `succProbability_wordKoskGame_le_of_runOracle` and
`succProbability_wordDistinctGame_le_of_runOracle` on `biDecodablePrimePairing` at prime order
`d2003` (`2003 ≥ 1000`, where even `coCdhZeroSolver` has win probability `4005 / 4012009 < 1/1000`),
`n = 16`, `keyLen = 35`, and explicit halting PTMs (`emitFalseTM 2` at `clock = 3` and
`emitFalseTM 1` at `clock = 2`): given concrete co-CDH bounds `≤ 1 / 1000` on the two banked
reductions, both theorems produce explicit `< 1` bounds on `wordKoskGame` and
`wordDistinctGame`. -/
example :
    let mK := Turing.MultiTapePTM.ofDeterministic (Oracle := Bool) (emitFalseTM 2)
    let mD := Turing.MultiTapePTM.ofDeterministic (Oracle := Bool) (emitFalseTM 1)
    let εK : ℝ := Game.succProbability (biDecodablePrimePairing.G₀.coCdhGame
      biDecodablePrimePairing.G₁ (fun _ => PMF.pure d2003)
      (bglsKoskBankedCoCDHAdversary biDecodablePrimePairing.toDecodablePairingGroupFamily
        mK 3 0 35 0) 16)
    let εD : ℝ := Game.succProbability (biDecodablePrimePairing.G₀.coCdhGame
      biDecodablePrimePairing.G₁ (fun _ => PMF.pure d2003)
      (bglsDistinctBankedCoCDHAdversary biDecodablePrimePairing (fun p => p.2)
        mD 2 0 35 0) 16)
    εK ≤ 1 / 1000 → εD ≤ 1 / 1000 →
      (Game.succProbability (wordKoskGame biDecodablePrimePairing.toDecodablePairingGroupFamily
          16 d2003 (fun _ _ => pure ⟨[], [], [], []⟩)) : ℝ) ≤
          bglsKoskConcreteError 3 (biDecodablePrimePairing.G₀.order d2003) 16 εK ∧
        bglsKoskConcreteError 3 (biDecodablePrimePairing.G₀.order d2003) 16 εK < 1 ∧
        (Game.succProbability (wordDistinctGame biDecodablePrimePairing 16 d2003
          (fun _ _ => pure ⟨[], [], []⟩)) : ℝ) ≤
          bglsDistinctConcreteError 2 16 εD ∧
        bglsDistinctConcreteError 2 16 εD < 1 := by
  intro mK mD εK εD hεK hεD
  have hkey : ∀ u : biDecodablePrimePairing.G₁.Carrier d2003,
      (encProd biDecodablePrimePairing.G₀.encDesc encBits
        (d2003, biDecodablePrimePairing.G₁.encode d2003 u)).length ≤ 35 := fun (u : ZMod 2003) => by
    have hu : u.val.bits.length ≤ (encNat (2003 : ℕ)).length :=
      length_encNat_mono (Nat.le_of_lt (ZMod.val_lt u))
    have h1 : (encProd encPrime encBits (d2003, u.val.bits)).length =
        2 * (encNat 2003).length + 1 + u.val.bits.length := by
      simp [encProd, length_delimit, encPrime]
    have h2 : (encNat 2003).length = 11 := by decide
    change (encProd encPrime encBits (d2003, u.val.bits)).length ≤ 35
    omega
  have hrun {α : Type} (m : ℕ) (enc : α → List Bool) (a : α)
      (ha : enc a = List.replicate (m + 1) false) (w : List Bool) (Store : Type)
      (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store) :
      ProbOracleComp.runWith oracle (enc <$> (pure a : FunctionOracleComp Bool α)) s =
        ProbOracleComp.runWith oracle
          ((Turing.MultiTapePTM.ofDeterministic (Oracle := Bool) (emitFalseTM m)).runOracle
            (m + 1) w) s := by
    rw [Turing.MultiTapePTM.run_interpret_runOracle_ofDeterministic, emitFalseTM_run,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply,
      id_eq, ha]
  refine ⟨succProbability_wordKoskGame_le_of_runOracle
      biDecodablePrimePairing.toDecodablePairingGroupFamily (fun _ => d2003) mK 16 3 35 hkey
      (fun _ _ _ => pure ⟨[], [], [], []⟩)
      (fun _ _ => hrun 2 encWordKoskForgery ⟨[], [], [], []⟩ rfl _),
    ?_, succProbability_wordDistinctGame_le_of_runOracle biDecodablePrimePairing
      (fun _ => d2003) (fun _ => LinearMap.id) (fun _ => rfl) (fun p => p.2) (fun _ _ => rfl)
      mD 16 2 35 hkey (fun _ _ _ => pure ⟨[], [], []⟩)
      (fun _ _ => hrun 1 encWordForgery ⟨[], [], []⟩ rfl _), ?_⟩
  · change bglsKoskConcreteError 3 2003 16 εK < 1
    unfold bglsKoskConcreteError
    norm_num
    linarith
  · unfold bglsDistinctConcreteError
    norm_num
    linarith

/-- Positive invocation of the existential intermediate steps
`exists_wordKoskGame_le_of_cocdhControlWithin` and
`exists_wordDistinctGame_le_of_cocdhControlWithin` (hoisting `∃` ahead of `εCoCDH`, with no
`ComputableInPolyTime description`). -/
example :
    (∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ {εCoCDH : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin
          (biDecodablePrimePairing.G₀.coCdhGame biDecodablePrimePairing.G₁ fun _ => PMF.pure d7)
          (WithinCoCDHControl biDecodablePrimePairing.toPairingGroupFamily) εCoCDH →
        ∀ n : ℕ,
          (Game.succProbability (wordKoskGame biDecodablePrimePairing.toDecodablePairingGroupFamily
            n d7 (wordKoskZeroSigForger biDecodablePrimePairing.toPairingGroupFamily n)) : ℝ) ≤
            bglsKoskConcreteError (savedCoinBudget c e keyC keyD n)
              (biDecodablePrimePairing.G₀.order d7) n (εCoCDH n B)) ∧
    (∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ {εCoCDH : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin
          (biDecodablePrimePairing.G₀.coCdhGame biDecodablePrimePairing.G₁ fun _ => PMF.pure d7)
          (WithinCoCDHControl biDecodablePrimePairing.toPairingGroupFamily) εCoCDH →
        ∀ n : ℕ,
          (Game.succProbability (wordDistinctGame biDecodablePrimePairing n d7
            (wordDistinctZeroSigForger biDecodablePrimePairing.toPairingGroupFamily n)) : ℝ) ≤
            bglsDistinctConcreteError (savedCoinBudget c e keyC keyD n) n (εCoCDH n B)) := by
  have hpb : PolynomiallyBounded
      (fun _ : ℕ => (biDecodablePrimePairing.G₀.encDesc d7).length) :=
    PolynomiallyBounded.const _
  refine ⟨exists_wordKoskGame_le_of_cocdhControlWithin
      biDecodablePrimePairing.toDecodablePairingGroupFamily hpb
      (isOraclePPT_wordKoskZeroSigForger _),
    exists_wordDistinctGame_le_of_cocdhControlWithin biDecodablePrimePairing
      (fun _ => LinearMap.id) (fun _ => rfl) (fun p => p.2) (fun _ _ => rfl)
      (by realize_ppt) hpb (isOraclePPT_wordDistinctZeroSigForger _)⟩

/-- Concrete `1` vs `0` rogue-key separation (`wordUnrestrictedGame` vs `wordDistinctGame`) and
`0`-query small-order refutations (`wordKoskZeroSigForger`, `wordDistinctZeroSigForger`) on
`biDecodablePrimePairing` for an arbitrary (possibly non-computable) prime schedule `description`
(no `ComputableInPolyTime description` required). -/
example (description : ℕ → PrimeDesc) :
    (∀ m d pk,
        (wordRogueKeyForger biDecodablePrimePairing.toPairingGroupFamily m d pk).IsQueryBounded 0) ∧
      (wordRogueKeyForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT ∧
      wordUnrestrictedGame biDecodablePrimePairing 0 d7
          (wordRogueKeyForger biDecodablePrimePairing.toPairingGroupFamily 0) = PMF.pure true ∧
      wordDistinctGame biDecodablePrimePairing 0 d7
          (wordRogueKeyForger biDecodablePrimePairing.toPairingGroupFamily 0) = PMF.pure false ∧
      ¬ Game.SuccWithin
          (fun (forger : WordAggForger biDecodablePrimePairing.toPairingGroupFamily) m =>
            wordUnrestrictedGame biDecodablePrimePairing m d7 (forger m))
          (fun (_ : ℕ) (_ : Unit) A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
          (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.Indistinguishable
          (fun (forger : WordAggForger biDecodablePrimePairing.toPairingGroupFamily) m =>
            wordUnrestrictedGame biDecodablePrimePairing m (description m) (forger m))
          (fun _ _ => PMF.pure false) WordAggForger.IsOraclePPT ∧
      ¬ Game.SuccWithin
          (fun (forger : WordKoskForger biDecodablePrimePairing.toPairingGroupFamily) m =>
            wordKoskGame biDecodablePrimePairing.toDecodablePairingGroupFamily m d7 (forger m))
          (fun (_ : ℕ) (_ : Unit) A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
          (fun _ _ => (1 / 8 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
          (fun (forger : WordAggForger biDecodablePrimePairing.toPairingGroupFamily) m =>
            wordDistinctGame biDecodablePrimePairing m d7 (forger m))
          (fun (_ : ℕ) (_ : Unit) A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
          (fun _ _ => (1 / 8 : ℝ≥0)) ∧
      (wordKoskZeroSigForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT ∧
      (wordDistinctZeroSigForger biDecodablePrimePairing.toPairingGroupFamily).IsOraclePPT := by
  refine ⟨fun m d pk => isQueryBounded_wordRogueKeyForger _ m d pk,
    isOraclePPT_wordRogueKeyForger _,
    wordUnrestrictedGame_rogueKeyForger_eq_pure_true biDecodablePrimePairing d7 0,
    wordDistinctGame_wordRogueKeyForger_eq_pure_false biDecodablePrimePairing d7 0,
    not_wordUnrestrictedGame_succWithin_of_lt_one biDecodablePrimePairing (fun _ => d7)
      (Resource := Unit) (Within := fun _ _ A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
      (n := 0) (r := ()) (fun k d pk => isQueryBounded_wordRogueKeyForger _ k d pk) (by norm_num),
    not_wordUnrestrictedEUFCMA biDecodablePrimePairing description,
    not_wordKoskGame_succWithin_of_inv_order biDecodablePrimePairing.toDecodablePairingGroupFamily
      (fun _ => d7) (Resource := Unit)
      (Within := fun _ _ A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
      (n := 0) (r := ()) (fun k d pk => isQueryBounded_wordKoskZeroSigForger _ k d pk)
      (by norm_num [biDecodablePrimePairing, d7]),
    not_wordDistinctGame_succWithin_of_inv_order biDecodablePrimePairing (fun _ => d7)
      (Resource := Unit) (Within := fun _ _ A => ∀ k d pk, (A k d pk).IsQueryBounded 0)
      (n := 0) (r := ()) (fun k d pk => isQueryBounded_wordDistinctZeroSigForger _ k d pk)
      (by norm_num [biDecodablePrimePairing, d7]),
    isOraclePPT_wordKoskZeroSigForger _,
    isOraclePPT_wordDistinctZeroSigForger _⟩

end CslibFrontierTests.Crypto.BGLSConcrete

end BGLSConcreteSection

/-! ## BBGHIBE -/

section BBGHIBESection

namespace CslibFrontierTests.Crypto.BBGHIBE

open Cslib Cslib.Crypto Cslib.Crypto.BBGHIBE Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal Encryption

private abbrev d11 : PrimeDesc := ⟨11, by norm_num⟩

private noncomputable def sampleMSK11 : BBGMSK primePairing d11 3 :=
  ⟨2, 5, 9, ![3, 4, 6]⟩

/-- Witness for the nonzero-component soundness guard: `[2, 3, 0]` is rejected by `BBGValidID`,
is not a prefix of `[2, 3]`, and still decrypts `[2, 3]` ciphertexts if permitted. -/
example (r s m : ZMod 11) :
    ¬ BBGValidID (q := 11) 3 [2, 3, 0] ∧
      ¬ (([2, 3, 0] : List (ZMod 11)) <+: [2, 3]) ∧
      bbgDecrypt primePairing (bbgSecretKey primePairing sampleMSK11 [2, 3, 0] r)
        (bbgCiphertext primePairing (bbgMPKOf primePairing sampleMSK11) [2, 3] s m) = m :=
  ⟨fun h => h.2 0 (by simp) rfl,
    bbg_zero_component_collision primePairing sampleMSK11 [2, 3] r s m⟩

/-- Boundary witnesses for `decodeValidBBGID` at `q = 11`, `ℓ = 3`: accepts the empty root ID and
valid `[2, 3]`, and rejects zero component `[2, 3, 0]`, out-of-range component `[2, 11]`, and
over-depth `[2, 3, 4, 5]`. -/
example :
    decodeValidBBGID 11 3 (encList encNat []) = some [] ∧
      decodeValidBBGID 11 3 (encList encNat [2, 3]) = some [2, 3] ∧
      decodeValidBBGID 11 3 (encList encNat [2, 3, 0]) = none ∧
      decodeValidBBGID 11 3 (encList encNat [2, 11]) = none ∧
      decodeValidBBGID 11 3 (encList encNat [2, 3, 4, 5]) = none := by
  refine ⟨decodeValidBBGID_eq_some_iff.mpr ⟨rfl, by decide, by simp⟩,
    decodeValidBBGID_eq_some_iff.mpr ⟨rfl, by decide, by decide⟩, ?_, ?_, ?_⟩
  · refine Option.eq_none_iff_forall_ne_some.mpr fun ids h => ?_
    obtain ⟨heq, _, hall⟩ := decodeValidBBGID_eq_some_iff.mp h
    have hid := (encList encNat).injective heq
    subst hid
    exact (hall 0 (by simp)).1.ne rfl
  · refine Option.eq_none_iff_forall_ne_some.mpr fun ids h => ?_
    obtain ⟨heq, _, hall⟩ := decodeValidBBGID_eq_some_iff.mp h
    have hid := (encList encNat).injective heq
    subst hid
    exact (hall 11 (by simp)).2.ne rfl
  · refine Option.eq_none_iff_forall_ne_some.mpr fun ids h => ?_
    obtain ⟨heq, hlen, _⟩ := decodeValidBBGID_eq_some_iff.mp h
    have hid := (encList encNat).injective heq
    subst hid
    simp at hlen

/-- Word-level setup PPT and `BiDecodablePairingGroupFamily` decryption poly-time certificates on
`biDecodablePrimePairing` (`d11`, `ℓ = 3`). -/
example :
    IsPPTOn encUnary (encProd (encBBGWordMPK primePairing) (encBBGWordMSK primePairing))
        (bbgWordSetup primePairing (fun _ => 3) (fun _ => pure d11)) ∧
      ComputableInPolyTime
        (fun p : PrimeDesc × BBGWordSK × BBGWordCT =>
          bbgWordDecrypt biDecodablePrimePairing p.1 p.2.1 p.2.2)
        (encProd biDecodablePrimePairing.G₀.encDesc (encProd encBBGWordSK encBBGWordCT))
        (encSilentOption encBits) :=
  ⟨isPPTOn_bbgWordSetup primePairing (ComputableInPolyTime.const 3) (by realize_ppt),
   computableInPolyTime_bbgWordDecrypt biDecodablePrimePairing⟩

/-- Canonical `G_T` membership test on `primePairing`. -/
private def primeIsElemT (p : PrimeDesc × List Bool) : Bool :=
  (primeDecode p.1 p.2).isSome

private theorem primeIsElemT_sound (d : PrimeDesc) (w : List Bool)
    (h : primeIsElemT (d, w) = true) : w ∈ Set.range (primePairing.GT.encode d) := by
  cases hdec : primeDecode d w with
  | none => simp [primeIsElemT, hdec] at h
  | some x => exact ⟨x, (primeEncode_eq_of_decode_eq_some hdec).symm⟩

/-- Non-trivial uniform strict-PPT selective adversary targeting `[2, 3]` and querying the key
oracle on non-prefix `[2, 5]`. -/
private noncomputable def wordQueryAdv : Encryption.SelectiveIBEAdversaryOf (List Bool) where
  target _ := pure (encList encNat [2, 3], [])
  choose _ _ _ :=
    (fun sk => ⟨⟨primePairing.GT.encode d11 1, primePairing.GT.encode d11 2⟩, sk⟩) <$>
      (List.take 64 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encList encNat [2, 5]))
  guess _ st ct := ProbOracleComp.sample (pure (st == ct))

private theorem wordQueryAdv_isPPT : wordQueryAdv.IsPPT encBits where
  target := by realize_ppt [wordQueryAdv]
  choose :=
    (IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)).map (by realize_ppt)
  guess := IsPPTOn.isOraclePPTOn (by realize_ppt)

/-- External `module` client instantiation of `isPPT_bbgWordSelectiveToBDHE`,
`bdheRandomGame_bbgWordSelectiveToBDHE_false_eq_true`, and `exists_advantage_bbgWordHIBE_le` on
`primePairing` with the 1-query PPT adversary `wordQueryAdv` (no hardness premise assumed). -/
example (bit : Bool) :
    (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv bit).IsPPT ∧
      BGWBroadcastEnc.bdheRandomGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
          (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv false) 0 =
        BGWBroadcastEnc.bdheRandomGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
          (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv true) 0 ∧
      ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
        Game.advantage
          (ProbComp.eval (bbgWordSelectiveExperiment primePairing (fun _ => 3) (fun _ => pure d11)
            primeIsElemT wordQueryAdv false n))
          (ProbComp.eval (bbgWordSelectiveExperiment primePairing (fun _ => 3) (fun _ => pure d11)
            primeIsElemT wordQueryAdv true n)) ≤
        Game.advantage
            (BGWBroadcastEnc.bdheRealGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
              (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv false) n)
            (BGWBroadcastEnc.bdheRandomGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
              (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv false) n) +
          Game.advantage
            (BGWBroadcastEnc.bdheRealGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
              (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv true) n)
            (BGWBroadcastEnc.bdheRandomGame primePairing (fun _ => 3) (fun _ => PMF.pure d11)
              (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv true) n) +
          ((p n : ℝ≥0) / 2 ^ n + (p n : ℝ≥0) / 2 ^ n) :=
  ⟨isPPT_bbgWordSelectiveToBDHE primePairing computableInPolyTime_primeIsElem
     wordQueryAdv_isPPT bit,
   bdheRandomGame_bbgWordSelectiveToBDHE_false_eq_true primePairing
     primeIsElemT primeIsElemT_sound wordQueryAdv (fun _ => PMF.pure d11) 0,
   exists_advantage_bbgWordHIBE_le primePairing (fun _ => by omega) (PolynomiallyBounded.const 3)
     ⟨(primePairing.G₀.encDesc d11).length, 0, fun _ d hd => by
       simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
       subst hd
       simp⟩
     primeIsElemT_sound wordQueryAdv_isPPT⟩

/-- External `module` specialization of `bbgWordHIBE_selective_of_decisionBDHEHard` at fixed depth
`3` applied to the concrete 1-query PPT adversary `wordQueryAdv`. -/
example (P : PairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
    (hgen : ∃ c k, ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k)
    (hBDHE : BGWBroadcastEnc.DecisionBDHEHard P fun n => ProbComp.eval (gen n))
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d)) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (bbgWordSelectiveExperiment P (fun _ => 3) gen isElemT
          wordQueryAdv false n))
        (ProbComp.eval (bbgWordSelectiveExperiment P (fun _ => 3) gen isElemT
          wordQueryAdv true n)) :=
  bbgWordHIBE_selective_of_decisionBDHEHard P (fun _ => by omega) (PolynomiallyBounded.const 3)
    hgen hBDHE hT hTsound wordQueryAdv wordQueryAdv_isPPT

/-- External `module` behavioral & boundary witness for `bbgWordRealKeyOracle` (prefix query
rejected), `bbgWordSelectiveExperiment` (invalid zero-component target rejected), and
`bbgWordEncrypt` support decryption correctness over `biDecodablePrimePairing`. -/
example (bit : Bool) (r : ℕ) (m : ZMod 11) :
    let mpk := bbgWordMPKOf biDecodablePrimePairing.toPairingGroupFamily d11 2 5 9 [3, 4, 6]
    let msk : BBGWordMSK biDecodablePrimePairing.toPairingGroupFamily := ⟨d11, 2, 5, 9, [3, 4, 6]⟩
    let badAdv : Encryption.SelectiveIBEAdversaryOf (List Bool) :=
      { target := fun _ => pure (encList encNat [0], [])
        choose := fun _ _ _ => ProbOracleComp.sample (pure ⟨⟨[], []⟩, []⟩)
        guess := fun _ _ _ => ProbOracleComp.sample (pure true) }
    bbgWordRealKeyOracle biDecodablePrimePairing.toPairingGroupFamily 0 msk [2, 3]
        ((), encList encNat [2]) = pure [] ∧
      ProbComp.eval
        (bbgWordSelectiveExperiment primePairing (fun _ => 3) (fun _ => pure d11)
          primeIsElemT badAdv bit 0) = PMF.pure false ∧
      ∀ ctOpt ∈ (ProbComp.eval
          (bbgWordEncrypt biDecodablePrimePairing.toPairingGroupFamily 0 mpk [2, 3]
            (biDecodablePrimePairing.GT.encode d11 m))).support,
        ctOpt.bind (bbgWordDecrypt biDecodablePrimePairing d11
          (bbgWordSecretKey biDecodablePrimePairing.toPairingGroupFamily msk [2, 3] r)) =
          some (biDecodablePrimePairing.GT.encode d11 m) := by
  intro mpk msk badAdv
  have h2 : decodeValidBBGID 11 3 (encList encNat [2]) = some [2] :=
    decodeValidBBGID_eq_some_iff.mpr ⟨rfl, by decide, by decide⟩
  have h0 : decodeValidBBGID 11 3 (encList encNat [0]) = none := by
    refine Option.eq_none_iff_forall_ne_some.mpr fun ids h => ?_
    obtain ⟨heq, _, hall⟩ := decodeValidBBGID_eq_some_iff.mp h
    have hid := (encList encNat).injective heq
    subst hid
    exact (hall 0 (by simp)).1.ne rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [bbgWordRealKeyOracle, msk]
    rw [show ([3, 4, 6] : List ℕ).length = 3 from rfl, h2]
    rfl
  · simp only [bbgWordSelectiveExperiment, bbgWordSetup, bbgWordMPKOf, badAdv,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, h0, Option.elim_none,
      PMF.bind_const]
  · intro ctOpt hct
    simp only [bbgWordEncrypt, ProbComp.eval_map, PMF.mem_support_map_iff] at hct
    obtain ⟨s, -, rfl⟩ := hct
    exact bbgWordDecrypt_encryptDet biDecodablePrimePairing d11 2 5 9 [3, 4, 6] [2, 3]
      (bbgValidIDNat_eq_true_iff.mpr ⟨by decide, by decide⟩) r s m

/-! ### Subgroup, depth-bounds, and canonical-ID regression tests -/

/-- Regression 1: on the shared `cofactor2PairingFamily`, `bbgWordDecrypt` rejects non-identity
order-2 torsion ciphertexts (both components or a single component) and non-subgroup secret-key
components under every key and plaintext. -/
example (d : Cofactor2OddPrime) (sk : BBGWordSK) (c₀ c₁ m : ZMod d.val) :
    let ctBoth : BBGWordCT :=
      ⟨cofactor2TorsionWord d, cofactor2TorsionWord d, cofactor2PairingFamily.GT.encode d m⟩
    let ctLeft : BBGWordCT :=
      ⟨cofactor2TorsionWord d, cofactor2PairingFamily.G₁.encode d c₁,
        cofactor2PairingFamily.GT.encode d m⟩
    let ctRight : BBGWordCT :=
      ⟨cofactor2PairingFamily.G₁.encode d c₀, cofactor2TorsionWord d,
        cofactor2PairingFamily.GT.encode d m⟩
    let ctHonest : BBGWordCT :=
      ⟨cofactor2PairingFamily.G₁.encode d c₀, cofactor2PairingFamily.G₁.encode d c₁,
        cofactor2PairingFamily.GT.encode d m⟩
    let skBadA0 : BBGWordSK := ⟨cofactor2TorsionWord d, sk.a₁, sk.bs⟩
    let skBadA1 : BBGWordSK := ⟨sk.a₀, cofactor2TorsionWord d, sk.bs⟩
    cofactor2TorsionWord d ≠ cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val) ∧
      cofactor2PairingFamily.isElem₁ (d, cofactor2TorsionWord d) = false ∧
      bbgWordDecrypt cofactor2PairingFamily d sk ctBoth = none ∧
      bbgWordDecrypt cofactor2PairingFamily d sk ctLeft = none ∧
      bbgWordDecrypt cofactor2PairingFamily d sk ctRight = none ∧
      bbgWordDecrypt cofactor2PairingFamily d skBadA0 ctHonest = none ∧
      bbgWordDecrypt cofactor2PairingFamily d skBadA1 ctHonest = none := by
  have hspec := cofactor2TorsionWord_spec d
  have hnot0 : cofactor2PairingFamily.isElem₀ (d, cofactor2TorsionWord d) = false := hspec.2
  exact ⟨hspec.1, hspec.2,
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d sk _
      (Or.inr (Or.inr (Or.inl hspec.2))),
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d sk _
      (Or.inr (Or.inr (Or.inl hspec.2))),
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d sk _
      (Or.inr (Or.inr (Or.inr hspec.2))),
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d _ _ (Or.inl hnot0),
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d _ _ (Or.inr (Or.inl hnot0))⟩

/-- Regression 2: on the shared `cofactor2PairingFamily`, honest encryption for a valid canonical
identity decrypts to `some (GT.encode d m)`, whereas replacing `(c₀, c₁)` with strictly distinct
non-subgroup `cofactor2ShiftedWord` elements is rejected (`= none`). -/
example (d : Cofactor2OddPrime) (α β δ : ℕ) (hs ids : List ℕ)
    (hids : bbgValidIDNat (cofactor2PairingFamily.G₀.order d) hs.length ids = true)
    (r s : ℕ) (c₀ c₁ m : ZMod d.val) (c₂ : List Bool) :
    let P2 := cofactor2PairingFamily.toPairingGroupFamily
    let sk := bbgWordSecretKey P2 ⟨d, α, β, δ, hs⟩ ids r
    let ctHonest : BBGWordCT :=
      ⟨cofactor2PairingFamily.G₁.encode d c₀, cofactor2PairingFamily.G₁.encode d c₁, c₂⟩
    let ctShift : BBGWordCT :=
      ⟨cofactor2ShiftedWord d c₀, cofactor2ShiftedWord d c₁, c₂⟩
    (bbgWordEncryptDet P2 (bbgWordMPKOf P2 d α β δ hs) ids s
        (cofactor2PairingFamily.GT.encode d m)).bind
        (bbgWordDecrypt cofactor2PairingFamily d sk) =
        some (cofactor2PairingFamily.GT.encode d m) ∧
      ctShift ≠ ctHonest ∧
      cofactor2PairingFamily.isElem₁ (d, ctShift.c₀) = false ∧
      cofactor2PairingFamily.isElem₁ (d, ctShift.c₁) = false ∧
      bbgWordDecrypt cofactor2PairingFamily d sk ctShift = none := by
  have h0 := cofactor2ShiftedWord_spec d c₀
  have h1 := cofactor2ShiftedWord_spec d c₁
  refine ⟨bbgWordDecrypt_encryptDet cofactor2PairingFamily d α β δ hs ids hids r s m,
    fun h => h0.1 (congrArg BBGWordCT.c₀ h), h0.2, h1.2,
    bbgWordDecrypt_eq_none_of_invalid cofactor2PairingFamily d _ _
      (Or.inr (Or.inr (Or.inl h0.2)))⟩

/-- Regression 3: valid `bbgWordDelegateDet` produces `some` of the delegated key whose decryption
recovers messages encrypted to `ids ++ [idNext]`, while over-depth delegation (including honest
leaf-depth keys), empty/mismatched `sk.bs`, zero `idNext`, and non-canonical `idNext ≥ q` all
return `none`. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (mpk : BBGWordMPK P.toPairingGroupFamily)
    (α β δ h₀ h₁ : ℕ) (hs idsOverflow : List ℕ)
    (hlen : mpk.hsZero.length ≤ idsOverflow.length) (skAny : BBGWordSK)
    (r s t id₁ id₂ : ℕ) (hid₁ : 0 < id₁ ∧ id₁ < P.G₀.order d)
    (hid₂ : 0 < id₂ ∧ id₂ < P.G₀.order d) (m : P.GT.Carrier d) :
    let P0 := P.toPairingGroupFamily
    let hs2 := h₀ :: h₁ :: hs
    let mpk2 := bbgWordMPKOf P0 d α β δ hs2
    let msk2 : BBGWordMSK P0 := ⟨d, α, β, δ, hs2⟩
    let sk1 := bbgWordSecretKey P0 msk2 [id₁] r
    let skTrunc : BBGWordSK := ⟨sk1.a₀, sk1.a₁, []⟩
    let skLeaf := bbgWordSecretKey P0 ⟨d, α, β, δ, [h₀]⟩ [id₁] r
    bbgWordDelegateDet P0 mpk2 [id₁] sk1 id₂ t =
        some (bbgWordSecretKey P0 msk2 [id₁, id₂] (r + t)) ∧
      ((bbgWordDelegateDet P0 mpk2 [id₁] sk1 id₂ t).bind fun sk2 =>
        (bbgWordEncryptDet P0 mpk2 [id₁, id₂] s (P.GT.encode d m)).bind
          (bbgWordDecrypt P d sk2)) = some (P.GT.encode d m) ∧
      bbgWordDelegateDet P0 mpk idsOverflow skAny id₂ t = none ∧
      bbgWordDelegateDet P0 (bbgWordMPKOf P0 d α β δ [h₀]) [id₁] skLeaf id₂ t = none ∧
      bbgWordDelegateDet P0 mpk2 [id₁] skTrunc id₂ t = none ∧
      bbgWordDelegateDet P0 mpk2 [id₁] sk1 0 t = none ∧
      bbgWordDelegateDet P0 mpk2 [id₁] sk1 (id₂ + P.G₀.order d) t = none := by
  have hids1 : ∀ x ∈ ([id₁] : List ℕ), 0 < x ∧ x < P.G₀.order d := by
    intro x hx
    simp only [List.mem_singleton] at hx
    exact hx ▸ hid₁
  have hdel := bbgWordDelegateDet_eq P.toPairingGroupFamily d α β δ (h₀ :: h₁ :: hs) [id₁]
    (by simp) hids1 r id₂ t hid₂
  have hvalid12 : bbgValidIDNat (P.G₀.order d) (h₀ :: h₁ :: hs).length [id₁, id₂] = true := by
    refine bbgValidIDNat_eq_true_iff.mpr ⟨by simp, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hid₁
    · exact hid₂
  refine ⟨hdel, ?_,
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily mpk idsOverflow skAny id₂ t
      (Or.inl hlen),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily _ [id₁] _ id₂ t
      (Or.inl (by simp [bbgWordMPKOf])),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily _ [id₁] _ id₂ t
      (Or.inr (Or.inl (by simp [bbgWordMPKOf]))),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily _ [id₁] _ 0 t
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    bbgWordDelegateDet_eq_none_of_invalid P.toPairingGroupFamily _ [id₁] _
      (id₂ + P.G₀.order d) t
      (Or.inr (Or.inr (Or.inr (Or.inr (by simp [bbgWordMPKOf])))))⟩
  rw [hdel, Option.bind_some]
  exact bbgWordDecrypt_encryptDet P d α β δ (h₀ :: h₁ :: hs) [id₁, id₂] hvalid12 (r + t) s m

/-- Regression 4: `bbgWordEncryptDet` rejects over-depth identities (`ids ++ [x]` past
`mpk.hsOne.length`), zero components (`[0]`), and non-canonical shifted components
(`[id + q]`), closing over-depth truncation and modular-reduction identity collisions. -/
example (P : PairingGroupFamily) (d : P.G₀.Desc) (mpk : BBGWordMPK P) (ids : List ℕ)
    (hlen : mpk.hsOne.length ≤ ids.length) (x α β δ h₀ : ℕ) (hs : List ℕ)
    (id s : ℕ) (hid : 0 < id ∧ id < P.G₀.order d) (m : List Bool) :
    let mpk1 := bbgWordMPKOf P d α β δ (h₀ :: hs)
    bbgWordEncryptDet P mpk (ids ++ [x]) s m = none ∧
      bbgWordEncryptDet P mpk1 [0] s m = none ∧
      bbgWordEncryptDet P mpk1 [id + P.G₀.order d] s m = none ∧
      (bbgWordEncryptDet P mpk1 [id] s m).isSome = true := by
  refine ⟨
    bbgWordEncryptDet_eq_none_of_invalid P mpk (ids ++ [x]) s m (Or.inl (by simp; omega)),
    bbgWordEncryptDet_eq_none_of_invalid P _ [0] s m
      (Or.inr ⟨0, List.mem_singleton_self 0, Or.inl rfl⟩),
    bbgWordEncryptDet_eq_none_of_invalid P _ [id + P.G₀.order d] s m
      (Or.inr ⟨id + P.G₀.order d, List.mem_singleton_self _, Or.inr (by simp [bbgWordMPKOf])⟩),
    ?_⟩
  have hvalid : bbgValidIDNat (P.G₀.order d) (hs.length + 1) [id] = true := by
    refine bbgValidIDNat_eq_true_iff.mpr ⟨by simp, ?_⟩
    intro y hy
    simp only [List.mem_singleton] at hy
    exact hy ▸ hid
  simp [bbgWordEncryptDet, bbgWordMPKOf, hvalid]

example : bbgConcreteSlack 2 1 1 6 < 1 := by
  norm_num [bbgConcreteSlack]

example : bbgChooseInputLen 2 4 8 3 5 < 250 ∧ bbgGuessInputLen 8 10 5 < 100 := by
  decide

example (bit : Bool) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, BGWBroadcastEnc.WithinBDHEControl primePairing n B
        (bbgWordSelectiveToBDHE primePairing primeIsElemT wordQueryAdv bit) :=
  exists_withinBDHEControl_bbgWordSelectiveToBDHE primePairing computableInPolyTime_primeIsElem
    wordQueryAdv_isPPT bit

example :
    ¬ BBGWordSelectiveSecure primePairing (fun _ => 2) (fun _ => pure d11) primeIsElemT := by
  have hm0 : primeIsElemT (d11, primePairing.GT.encode d11 0) = true := by
    simp only [primeIsElemT, primePairing, primeFields, primeDecode, d11]
    decide
  have hm1 : primeIsElemT (d11, primePairing.GT.encode d11 (primePairing.GT.generator d11)) =
      true := by
    simp only [primeIsElemT, primePairing, primeFields, primeDecode, d11]
    decide
  exact not_bbgWordSelective_const primePairing (fun _ => 2) (fun _ => pure d11) primeIsElemT d11
    (Filter.Eventually.of_forall fun _ => by simp [ProbComp.eval_pure]).frequently hm0 hm1

private def unsoundGTAdd : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) =>
    if y == [false] then [false]
    else if y == [true, false] then [true]
    else primeAdd (p, x, y)

private lemma primeEncode_ne_nonCanonical {p : PrimeDesc} (y : ZMod p.val) :
    primeFields.encode p y ≠ [false] ∧ primeFields.encode p y ≠ [true, false] := by
  constructor <;> intro h <;>
    have hval := congrArg ofBits h <;>
    simp only [ofBits_bits] at hval <;>
    dsimp only [primeFields] at h hval <;>
    rw [hval] at h <;>
    exact absurd h (by decide)

private abbrev unsoundAddGT : primeFields.Companion :=
  { primeFields.self with
    add := unsoundGTAdd
    add_encode := fun p x y => by
      have ⟨hne0, hne1⟩ := primeEncode_ne_nonCanonical y
      have hb0 : (primeFields.encode p y == [false]) = false := beq_eq_false_iff_ne.mpr hne0
      have hb1 : (primeFields.encode p y == [true, false]) = false := beq_eq_false_iff_ne.mpr hne1
      simpa [unsoundGTAdd, hb0, hb1] using primeFields.add_encode p x y
    computableInPolyTime_add := by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      have hy : ComputableInPolyTime (fun q : PrimeDesc × List Bool × List Bool => q.2.2)
          (encDescBitsPair encPrime) encBits := hp.snd'.snd'
      have hprime : ComputableInPolyTime (fun q => primeAdd (q.1, q.2.1, q.2.2))
          (encDescBitsPair encPrime) encBits := primeFields.computableInPolyTime_add
      exact (hy.beq (.const [false])).ite (.const [false])
        ((hy.beq (.const [true, false])).ite (.const [true]) hprime) }

private abbrev unsoundAddPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self unsoundAddGT
    (fun _ u v => u * v) (fun _ α β => by simp [primeFields, PrimeOrderGroupFamily.self])
    primePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [primePairEncoded, primeFields, PrimeOrderGroupFamily.self, ofBits_bits,
        ZMod.val_mul])
    primePairing.computableInPolyTime_pairEncoded

example :
    let isElemT : PrimeDesc × List Bool → Bool :=
      fun (_, w) => (w == [false]) || (w == [true, false])
    ¬ BBGWordSelectiveSecure unsoundAddPairing (fun _ => 2) (fun _ => pure d11) isElemT := by
  intro isElemT
  exact not_bbgWordSelective_of_unsoundElem unsoundAddPairing (fun _ => 2) (fun _ => pure d11)
    isElemT (.const d11) (.const [false]) (.const [true, false])
    ((ComputableInPolyTime.id'.snd').beq (.const [true]))
    (Filter.Eventually.of_forall fun _ =>
      ⟨fun d hd => by
        simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
        exact hd.symm,
       fun _ _ => by simp [isElemT],
       fun _ _ z => by simp [unsoundGTAdd],
       fun _ _ z => by simp [unsoundGTAdd]⟩).frequently

example (n : ℕ) (hn : 1 ≤ id n) :
    Game.advantage
      (ProbComp.eval (bbgWordSelectiveExperiment primePairing id (fun _ => pure d11)
        primeIsElemT (bbgFixedDescAdversary primePairing d11) false n))
      (ProbComp.eval (bbgWordSelectiveExperiment primePairing id (fun _ => pure d11)
        primeIsElemT (bbgFixedDescAdversary primePairing d11) true n)) ≤
      Game.advantage
          (BGWBroadcastEnc.bdheRealGame primePairing id (fun _ => PMF.pure d11)
            (bbgWordSelectiveToBDHE primePairing primeIsElemT
              (bbgFixedDescAdversary primePairing d11) false) n)
          (BGWBroadcastEnc.bdheRandomGame primePairing id (fun _ => PMF.pure d11)
            (bbgWordSelectiveToBDHE primePairing primeIsElemT
              (bbgFixedDescAdversary primePairing d11) false) n) +
        Game.advantage
          (BGWBroadcastEnc.bdheRealGame primePairing id (fun _ => PMF.pure d11)
            (bbgWordSelectiveToBDHE primePairing primeIsElemT
              (bbgFixedDescAdversary primePairing d11) true) n)
          (BGWBroadcastEnc.bdheRandomGame primePairing id (fun _ => PMF.pure d11)
            (bbgWordSelectiveToBDHE primePairing primeIsElemT
              (bbgFixedDescAdversary primePairing d11) true) n) +
        bbgConcreteSlack (id n) 0 0 n :=
  advantage_bbgWordHIBE_le_of_queryBounds primePairing primeIsElemT_sound
    (bbgFixedDescAdversary primePairing d11) n 0 0 hn
    (fun _ _ _ _ _ => (isQueryBounded_bbgFixedDescAdversary primePairing d11 n _ _ []).1)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      (isQueryBounded_bbgFixedDescAdversary primePairing d11 n _ [] _).2)

end CslibFrontierTests.Crypto.BBGHIBE

end BBGHIBESection

/-! ## BonehFranklinIBE -/

section BonehFranklinIBESection

namespace CslibFrontierTests.Crypto.BonehFranklinIBE

open Cslib.Crypto.BonehFranklinIBE

/-- Nondegenerate `ZMod 7` pairing parameters with `g₁ = 3` and multiplication pairing. -/
private def bf7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  ⟨3, LinearMap.mul (ZMod 7) (ZMod 7)⟩

/-- Degenerate `ZMod 7` pairing parameters with `pair = 0`. -/
private def bfZero7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  ⟨3, 0⟩

/-- Injective mask function `H7 z = z + 2` on `ZMod 7`. -/
private def H7 (z : ZMod 7) : ZMod 7 :=
  z + 2

/-- Sample `BasicIdent` ciphertext for `s = 2`, `qid = 4`, `r = 5`, `m = 3`. -/
private def ct7 : Ciphertext (ZMod 7) (ZMod 7) :=
  bf7.encrypt H7 (bf7.mpk 2) 4 5 3

/-- Executable completeness, `Ciphertext` decidable equality, pairing check, and key
uniqueness over `ZMod 7`. -/
example :
    bf7.mpk 2 = 6 ∧
      extractKey (2 : ZMod 7) (4 : ZMod 7) = 1 ∧
      ct7 ≠ ⟨ct7.u, ct7.v + 1⟩ ∧
      (∀ r m : ZMod 7,
        bf7.decrypt H7 (extractKey (2 : ZMod 7) 4)
          (bf7.encrypt H7 (bf7.mpk 2) 4 r m) = m) ∧
      bf7.pair bf7.g₁ (extractKey (2 : ZMod 7) 4) = bf7.pair (bf7.mpk 2) 4 ∧
      (∀ sk : ZMod 7,
        bf7.pair bf7.g₁ sk = bf7.pair (bf7.mpk 2) 4 →
          sk = extractKey (2 : ZMod 7) 4) := by
  decide

/-- Executable wrong-identity, wrong-master-secret, general mismatched-key, and tampered-`u`
decryption failures, plus ephemeral `ct.u` surjectivity over `ZMod 7`. -/
example :
    bf7.decrypt H7 (extractKey (2 : ZMod 7) 5) ct7 ≠ 3 ∧
      bf7.decrypt H7 (extractKey (3 : ZMod 7) 4) ct7 ≠ 3 ∧
      (∀ sk : ZMod 7,
        bf7.pair bf7.g₁ sk ≠ bf7.pair (bf7.mpk 2) 4 → bf7.decrypt H7 sk ct7 ≠ 3) ∧
      bf7.decrypt H7 (extractKey (2 : ZMod 7) 4) ⟨ct7.u + 1, ct7.v⟩ ≠ 3 ∧
      Finset.univ.image (fun r : ZMod 7 => (bf7.encrypt H7 (bf7.mpk 2) 4 r 3).u) =
        Finset.univ := by
  decide

/-- Zero-randomness boundary: `r = 0` collapses `ct.u` to `0`, so every `sk` recovers `m`. -/
example :
    (bf7.encrypt H7 (bf7.mpk 2) 4 0 3).u = 0 ∧
      (∀ sk : ZMod 7, bf7.decrypt H7 sk (bf7.encrypt H7 (bf7.mpk 2) 4 0 3) = 3) := by
  decide

/-- Degenerate `pair = 0` boundary: nondegeneracy and key uniqueness fail, and a wrong-identity
key decrypts `bfZero7` ciphertexts. -/
example :
    (∃ y : ZMod 7, bfZero7.pair bfZero7.g₁ y = 0 ∧ y ≠ 0) ∧
      (∀ sk : ZMod 7, bfZero7.pair bfZero7.g₁ sk = bfZero7.pair (bfZero7.mpk 2) 4) ∧
      (extractKey (2 : ZMod 7) (5 : ZMod 7) ≠ extractKey (2 : ZMod 7) 4) ∧
      bfZero7.decrypt H7 (extractKey (2 : ZMod 7) 5)
          (bfZero7.encrypt H7 (bfZero7.mpk 2) 4 5 3) =
        3 := by
  decide

end CslibFrontierTests.Crypto.BonehFranklinIBE

end BonehFranklinIBESection
