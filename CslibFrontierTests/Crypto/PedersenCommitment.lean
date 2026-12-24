/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Asymptotic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum.Prime
meta import CslibFrontier.Crypto.Computational.DiscreteLog.Extract

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Pedersen Commitments and Pedersen VSS

Consolidates concrete witnesses for `PedersenCommitment`, `PedersenCommitment.ProbComp`, and
`Shamir.Pedersen.Asymptotic` over the order-11 Schnorr subgroup modulo 23 (`g = 2`):
1. `encPedersenKey` encoding-layout guards, concrete commitment collision & DL extraction, and
   non-vacuity/non-degeneracy witnesses (`openScheme`, rejection of empty/singleton `ValidMessage`).
2. Fair-coin sampling support, exact nonuniform opening probability (`1 / 16` at accuracy `0`),
   and concrete/asymptotic native Pedersen hiding under `pedersenKeyDistProb`.
3. Asymptotic Pedersen VSS binding: positive `1 / 11` DL extraction witness, duplicate-node mod `q`
   rejection, and zero-node boundary admission.
4. Large-prime compiled `#guard` witnesses for `extractNat` and `extractNatOrZero` at 26-bit
   (`q = 50000017`) and 253-bit (`q = 2 ^ 252 + 27742317777372353535851937790883648493`) prime
   orders, including congruent-challenge zero fallback.
-/

namespace CslibFrontierTests.Crypto.PedersenCommitment

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen
open scoped NNReal

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def key23 : schnorrGroups.PedersenKey :=
  ⟨d23, (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23⟩

/-! ### 1. Encoding guards, concrete collision/extraction, and scheme non-vacuity -/

-- Encoded words unchanged: `encPedersenKey` preserves the former `Σ` layout.
example {F : PrimeOrderGroupFamily} (d : F.Desc) (h : F.Carrier d) :
    F.encPedersenKey ⟨d, h⟩ = encProd F.encDesc encBits (d, F.encode d h) ∧
    F.pedersenScheme.encodeKey ⟨d, h⟩ = encProd F.encDesc encBits (d, F.encode d h) :=
  ⟨rfl, rfl⟩

example :
    schnorrGroups.encodePedersenCommit (d23, Nat.bits 8, 4, 5) = Nat.bits 3 ∧
    schnorrGroups.encodePedersenCommit (d23, Nat.bits 8, 2, 2) = Nat.bits 3 ∧
    schnorrGroups.pedersenVerify d23
      ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
      (Nat.bits 4) (Nat.bits 3) (Nat.bits 5) = true ∧
    schnorrGroups.pedersenScheme.isBindingCollision key23
      (Nat.bits 3, (Nat.bits 4, Nat.bits 5), (Nat.bits 2, Nat.bits 2)) = true ∧
    extractNat 11 2 4 5 2 = 3 := by
  decide

example : ((2 : ZMod (schnorrGroups.order d23)) - 5)⁻¹ * (4 - 2) = 3 :=
  schnorrGroups.inv_mul_eq_of_pedersenCommit_eq (by decide)
    ((schnorrGroups.pedersenCommit_smul_generator_eq_iff d23 3 4 5 2 2).mpr (by decide))

/-- Regression witness (`openScheme`): empty commitment with opening equal to the message fails
`CommitmentScheme.Binding`. -/
private noncomputable def openScheme : CommitmentScheme Unit where
  encodeKey := ⟨fun _ => [], fun _ _ _ => Subsingleton.elim _ _⟩
  ValidMessage _ _ := True
  commitDist _ _ m := PMF.pure ([], m)
  verify _ m c o := decide (c = [] ∧ o = m)
  validMessage_of_verify _ _ _ _ _ := trivial
  verify_of_mem_support _ _ m co _ hco := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hco
    subst hco
    simp
  nontrivial_validMessage _ := ⟨[], [true], by decide, trivial, trivial⟩

example (adversary : Encryption.WordAdversary) (n : ℕ) :
    Game.advantage (openScheme.hidingForKey () adversary false n)
      (openScheme.hidingForKey () adversary true n) = 0 :=
  openScheme.advantage_hidingForKey_eq_zero (fun _ _ => by simp [openScheme]) adversary

private def cheat : ℕ → List Bool →
    ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) :=
  fun _ _ => pure ([], ([], []), ([true], [true]))

example : ¬ openScheme.Binding (fun _ => PMF.pure ()) := by
  intro h
  have hA : IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => cheat input.1 input.2) :=
    ComputableInPolyTime.isPPTOn (ComputableInPolyTime.const _)
  have hs : ∀ n, Game.succProbability
      (openScheme.bindingGame (fun _ => PMF.pure ()) cheat n) = 1 := by
    intro n
    simp [Game.succProbability, CommitmentScheme.bindingGame, CommitmentScheme.isBindingCollision,
      openScheme, cheat]
  exact not_negligible_const (c := 1) one_ne_zero (by simpa [hs] using h cheat hA)

/-- Regression witness: empty and singleton `ValidMessage` spaces are rejected by
`CommitmentScheme.nontrivial_validMessage`, blocking vacuous hiding and binding. -/
example :
    (¬ ∃ S : CommitmentScheme Unit, ∀ m, ¬ S.ValidMessage () m) ∧
    (¬ ∃ S : CommitmentScheme Unit, ∀ m, S.ValidMessage () m ↔ m = []) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, h⟩
    obtain ⟨m₀, _, _, hm₀, _⟩ := S.nontrivial_validMessage ()
    exact h m₀ hm₀
  · rintro ⟨S, h⟩
    obtain ⟨m₀, m₁, hne, hm₀, hm₁⟩ := S.nontrivial_validMessage ()
    exact hne (((h m₀).mp hm₀).trans ((h m₁).mp hm₁).symm)

/-! ### 2. Fair-coin Pedersen sampling support and nonuniform opening law -/

private theorem supported_commitment :
    (Nat.bits 3, Nat.bits 5) ∈
      (ProbComp.eval (schnorrGroups.pedersenCommitProb 0 key23 (Nat.bits 4))).support := by
  simp only [pedersenCommitProb, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
  refine ⟨5, ?_, ?_⟩
  · rw [sampleExp, ProbComp.eval_sampleModNat, PMF.mem_support_map_iff]
    exact ⟨⟨5, by decide⟩, PMF.mem_support_uniformOfFintype _, rfl⟩
  · decide

-- Four fair bits reduced mod 11 give opening 5 probability `1 / 16` (nonuniform bounded sampler).
example :
    schnorrGroups.pedersenScheme.verify key23 (Nat.bits 4) (Nat.bits 3) (Nat.bits 5) = true ∧
    (((ProbComp.eval (schnorrGroups.pedersenCommitProb 0 key23 (Nat.bits 4))).map
      Prod.snd) (Nat.bits 5)).toReal = 1 / 16 := by
  refine ⟨?_, ?_⟩
  · apply schnorrGroups.pedersenVerify_of_mem_support_pedersenCommitProb 0 key23
      (co := (Nat.bits 3, Nat.bits 5)) ?_ supported_commitment
    change ofBits (Nat.bits 4) < 11 ∧ (ofBits (Nat.bits 4)).bits = Nat.bits 4
    decide
  · simp only [pedersenCommitProb, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    change (((ProbComp.eval (schnorrGroups.sampleExp 0 d23)).map Nat.bits) (Nat.bits 5)).toReal = _
    rw [sampleExp, ProbComp.eval_sampleModNat, PMF.map_comp]
    change (((PMF.uniformOfFintype (Fin 16)).map (fun i => (i.val % 11).bits))
      (Nat.bits 5)).toReal = _
    have hbits (a b : ℕ) : a.bits = b.bits ↔ a = b := encNat.injective.eq_iff
    simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, hbits]
    norm_num [Fin.sum_univ_succ, ENNReal.toReal_mul, ENNReal.toReal_inv]

-- Concrete fixed-key native hiding bound on `key23` at accuracy `4` (`2 / 2 ^ 4 = 1 / 8`).
example (A : Encryption.WordAdversary) :
    Game.advantage
      (schnorrGroups.pedersenScheme.hidingForKey key23 A false 4)
      (schnorrGroups.pedersenScheme.hidingForKey key23 A true 4) ≤ 1 / 8 := by
  have hne : key23.element ≠ 0 := by
    intro h0
    have h1 := congrArg (schnorrGroups.encode d23) h0
    revert h1
    decide
  have h := schnorrGroups.advantage_pedersenHidingForKey_le_of_ne_zero d23 hne A 4
  norm_num at h ⊢
  exact h

-- Concrete native hiding bound on the constant-`d23` setup (`order d23 = 11`).
example (A : Encryption.WordAdversary) (n : ℕ) :
    Game.advantage
      (schnorrGroups.pedersenScheme.hidingGame
        (schnorrGroups.pedersenKeyDistProb (fun _ => PMF.pure d23)) A false n)
      (schnorrGroups.pedersenScheme.hidingGame
        (schnorrGroups.pedersenKeyDistProb (fun _ => PMF.pure d23)) A true n) ≤
      1 / 11 + 4 / 2 ^ n := by
  refine schnorrGroups.advantage_pedersenHidingGame_le (fun _ => PMF.pure d23) A n 11
    (by decide) ?_
  intro d hd
  obtain rfl : d = d23 := (PMF.mem_support_pure_iff _ _).mp hd
  decide

-- Native `StatisticalHiding` and `Binding` share the same fair-coin key law `pedersenKeyDistProb`.
example (setup : ℕ → PMF schnorrGroups.Desc)
    (hm : ∀ n, ∀ d ∈ (setup n).support, 2 ^ n ≤ schnorrGroups.order d)
    (hDL : schnorrGroups.DiscreteLog setup) :
    schnorrGroups.pedersenScheme.StatisticalHiding (schnorrGroups.pedersenKeyDistProb setup) ∧
      schnorrGroups.pedersenScheme.Binding (schnorrGroups.pedersenKeyDistProb setup) :=
  ⟨schnorrGroups.pedersenScheme_statisticalHiding setup
      (fun n => Nat.two_pow_pos n) hm
      (by
        simpa only [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow] using
          negligible_geometric (ratio := 2⁻¹) (by norm_num)),
    hDL.pedersenScheme_binding_pedersenKeyDistProb⟩

/-! ### 3. Asymptotic Pedersen VSS binding: extraction, duplicate-node, and zero-node boundaries -/

example :
    ∃ (params : Shamir.Params (ZMod (schnorrGroups.order d23)) (Fin 5))
      (e : Equivocation (ZMod (schnorrGroups.order d23)) (schnorrGroups.Carrier d23) (Fin 5)
        params.threshold),
      let ew := encodeEquivocation schnorrGroups d23 params e
      e.Valid params (schnorrGroups.generator d23)
        ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) ∧
      ew.Valid schnorrGroups d23 params.threshold
        ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) ∧
      (1 / 11 : NNReal) ≤ Game.succProbability
        (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23)
          (vssToDLWord schnorrGroups (fun _ _ => pure ew)) 0) := by
  let params11 : Shamir.Params (ZMod 11) (Fin 5) := {
    threshold := 2
    threshold_lt_card := by decide
    point := fun i => ((i.val + 1 : ℕ) : ZMod 11)
    point_injective := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    point_nonzero := by
      intro i
      fin_cases i <;> decide
  }
  let params : Shamir.Params (ZMod (schnorrGroups.order d23)) (Fin 5) := params11
  let e : Equivocation (ZMod (schnorrGroups.order d23)) (schnorrGroups.Carrier d23) (Fin 5)
      params.threshold := equivocation params (3 : ZMod (schnorrGroups.order d23))
  have hβ : (3 : ZMod (schnorrGroups.order d23)) ≠ 0 := by
    change (3 : ZMod 11) ≠ 0
    decide
  have hvalid : e.Valid params (schnorrGroups.generator d23)
      ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) :=
    equivocation_valid params (schnorrGroups.generator d23) hβ
  have hew : (encodeEquivocation schnorrGroups d23 params e).Valid schnorrGroups d23
      params.threshold ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) :=
    encodeEquivocation_valid schnorrGroups d23 params hvalid
  refine ⟨params, e, hvalid, hew, ?_⟩
  refine le_trans ?_ (succProbability_bindingGame_le_discreteLogGame schnorrGroups
    (fun _ => PMF.pure d23) (fun _ => params.threshold)
    (fun _ _ => pure (encodeEquivocation schnorrGroups d23 params e)) 0)
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  simp only [bindingGame, ProbComp.eval_pure]
  simp only [Bind.bind, Pure.pure, PMF.pure_bind, PMF.bind_apply]
  refine le_trans ?_ (le_tsum (f := _) (3 : ZMod (schnorrGroups.order d23)))
  classical
  simp only [hew, decide_true, PMF.pure_apply_self, mul_one, PMF.uniformOfFintype_apply,
    ZMod.card]
  have hord : schnorrGroups.order d23 = 11 := rfl
  simp [hord]

example :
    ∃ (e : WordEquivocation),
      e.first.length = 2 ∧ e.second.length = 2 ∧
      ¬ e.Valid schnorrGroups d23 1 (schnorrGroups.generator d23) := by
  let sDup : WordShare := { node := 1, value := 0, blinding := 0 }
  let sCong : WordShare := { node := 12, value := 0, blinding := 0 }
  let e : WordEquivocation := {
    commitments := List.ofFn fun (_ : Fin 2) => schnorrGroups.encode d23 0
    first := [sDup, sCong]
    second := [sDup, sCong]
  }
  refine ⟨e, rfl, rfl, fun h => ?_⟩
  rcases h.1 with ⟨_, _, ⟨_, hnodup, _⟩, _⟩
  simp only [e, sDup, sCong, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton]
    at hnodup
  exact hnodup.1 (by change (1 : ZMod 11) = (12 : ZMod 11); decide)

example :
    wordOpeningVerifies schnorrGroups d23 1 (schnorrGroups.generator d23) (fun _ => 0)
      [{ node := 0, value := 0, blinding := 0 }, { node := 1, value := 0, blinding := 0 }] := by
  refine ⟨by decide, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_true]
    change (0 : ZMod 11) ≠ (1 : ZMod 11)
    decide
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [Shamir.Feldman.evalCommit]

/-! ### 4. Large-prime compiled `extractNat` and `extractNatOrZero` checks -/

set_option linter.hashCommand false in
#guard
  let q26 := 50000017
  let x26 := 31415926
  let w26 := 27182818
  let z1 := (w26 + 5 * x26) % q26
  let z2 := (w26 + 2 * x26) % q26
  extractNat q26 5 11 2 3 == 16666675 &&
    extractNatOrZero q26 5 11 2 3 == 16666675 &&
    extractNat q26 5 z1 2 z2 == x26 &&
    extractNatOrZero q26 5 z1 2 z2 == x26 &&
    extractNatOrZero q26 5 z1 (5 + q26) z2 == 0

set_option linter.hashCommand false in
#guard
  let q253 := 2 ^ 252 + 27742317777372353535851937790883648493
  let x253 := 42424242424242424242424242424242424242
  let w253 := 98765432109876543210987654321098765432
  let c1 := 135792468013579246801357924680
  let c2 := 24680135792468013579246801357
  let z1 := (w253 + c1 * x253) % q253
  let z2 := (w253 + c2 * x253) % q253
  extractNat q253 c1 z1 c2 z2 == x253 &&
    extractNatOrZero q253 c1 z1 c2 z2 == x253 &&
    extractNatOrZero q253 c1 z1 (c1 + q253) z2 == 0

end CslibFrontierTests.Crypto.PedersenCommitment
