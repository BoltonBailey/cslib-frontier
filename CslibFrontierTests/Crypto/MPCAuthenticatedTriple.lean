/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module

import CslibFrontier.Crypto.Protocols.MPC.ProductRelation.AuthenticatedTriple

/-!
# Concrete Tests for Two-Party Authenticated Beaver Triples over `ZMod 23`

Exercises `Cslib.Crypto.Protocols.MPC.ProductRelation.AuthenticatedTriple` on concrete instances
over the prime modulus `q = 23` (`14 < 23`, non-trivial soundness bound
`14 / (23 - 8) = 14 / 15 < 1`) with additive MAC key shares `(k1₁, k2₁)` and `(k1₂, k2₂)`,
together with boundary checks at `q = 17` and `q = 13` (`¬ (14 < 13)`):

1. **Honest valid triple (`q = 23`):** additive key shares `k1₁ = 2, k1₂ = 3` (`K^(1) = 5`) and
   `k2₁ = 4, k2₂ = 6` (`K^(2) = 10`), triple `a = 4, b = 6, c = 1 = 4 * 6 (mod 23)`,
   `SPDZ.AuthShare` and `VOLECorrelation` bridges, `productRelations_toTripleShares_iff` (both
   split additive key shares and unshared `(K^(1), 0)` / `(0, K^(2))` specialization), completeness
   `eval_checkAuthTriple_eq_pure`, single-element opening `1 / 23` soundness for both value
   tampering and MAC-only tampering, authenticated online Beaver multiplication closure, and
   corrupt-`P₁` / corrupt-`P₂` exact simulation privacy.
2. **Failing case (`a * b ≠ c`, `q = 23`):** MAC tags match `(K^(1), K^(2))` on `a, b, c'`, yet
   `c' = 2 ≠ 1 = a * b`, failing `ProductRelations` and triggering the non-trivial `14 / 15 < 1`
   soundness bound.
3. **Failing case (single tampered MAC tag, `q = 23`):** `a * b = c` holds and 5 of 6 MAC tags are
   valid, while a single tag (`t_{c2}`) is tampered by `+ 1`, failing `ProductRelations` and
   triggering the non-trivial `14 / 15 < 1` soundness bound.
4. **Boundary checks (`q = 23`, `q = 17`, `q = 13`) and key-share inconsistency abort:** verifies
   `(14 : ℝ≥0∞) / 15 < 1`, `14 < 17`, `¬ (14 < 13)`, and probability-`1` immediate abort when a
   corrupt dealer substitutes `k1₁ + 1` in `d₁`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCAuthenticatedTriple

open Cslib Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Crypto.Protocols.VOLE
open Cslib.Crypto.Protocols.MPC.ProductRelation
open scoped ENNReal

private local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private def k1₁ : ZMod 23 := 2
private def k1₂ : ZMod 23 := 3
private def k2₁ : ZMod 23 := 4
private def k2₂ : ZMod 23 := 6

/-- Honest shares for `a = 1 + 3 = 4`, `b = 2 + 4 = 6`, `c = 10 + 14 = 1 = 4 * 6 (mod 23)` under
reconstructed keys `K^(1) = k1₁ + k1₂ = 5` and `K^(2) = k2₁ + k2₂ = 10`:
- `K^(1) * a = 5 * 4 = 20 = 7 + 13`, `K^(2) * a = 10 * 4 = 17 = 8 + 9`
- `K^(1) * b = 5 * 6 = 7 = 3 + 4`, `K^(2) * b = 10 * 6 = 14 = 5 + 9`
- `K^(1) * c = 5 * 1 = 5 = 2 + 3`, `K^(2) * c = 10 * 1 = 10 = 4 + 6` -/
private def honestTr1 : PartyAuthTriple (ZMod 23) where
  a := ⟨1, 7, 8⟩
  b := ⟨2, 3, 5⟩
  c := ⟨10, 2, 4⟩

private def honestTr2 : PartyAuthTriple (ZMod 23) where
  a := ⟨3, 13, 9⟩
  b := ⟨4, 4, 9⟩
  c := ⟨14, 3, 6⟩

/-! ### 1. Positive `q = 23` checks: bridges, 7-relation check, completeness, privacy, closure -/

example : PartyAuthTriple.Valid (k1₁ + k1₂) (k2₁ + k2₂) honestTr1 honestTr2 := by decide

example :
    ProductRelations (toTripleShares k1₁ k2₁ honestTr1) (toTripleShares k1₂ k2₂ honestTr2) ∧
    ProductRelations (toTripleShares (k1₁ + k1₂) 0 honestTr1)
      (toTripleShares 0 (k2₁ + k2₂) honestTr2) :=
  ⟨(productRelations_toTripleShares_iff k1₁ k2₁ k1₂ k2₂ honestTr1 honestTr2).mpr (by decide),
   (productRelations_toTripleShares_iff (k1₁ + k1₂) 0 0 (k2₁ + k2₂) honestTr1 honestTr2).mpr
     (by decide)⟩

example :
    (honestTr1.a.toSPDZ₁ honestTr2.a).Valid (k1₁ + k1₂) ∧
    (honestTr1.a.toSPDZ₂ honestTr2.a).Valid (k2₁ + k2₂) ∧
    (honestTr1.a.toVOLEForP1 (k1₁ + k1₂) honestTr2.a).Valid ∧
    (honestTr1.a.toVOLEForP2 (k2₁ + k2₂) honestTr2.a).Valid := by
  have hspdz :=
    (PartyAuthShare.valid_iff_spdz (k1₁ + k1₂) (k2₁ + k2₂) honestTr1.a honestTr2.a).mp (by decide)
  exact ⟨hspdz.left, hspdz.right,
    (PartyAuthShare.voleValid_toVOLEForP1_iff (k1₁ + k1₂) honestTr1.a honestTr2.a).mpr (by decide),
    (PartyAuthShare.voleValid_toVOLEForP2_iff (k2₁ + k2₂) honestTr1.a honestTr2.a).mpr (by decide)⟩

example :
    ProbComp.eval (checkAuthTriple 23 (by decide) k1₁ k2₁ k1₂ k2₂ honestTr1 honestTr2) =
      PMF.pure (true, true) :=
  eval_checkAuthTriple_eq_pure (by decide) (by decide)

/-- Single-element opening completeness and `1 / 23` MAC forgery bound for both value tampering
`(2, 9) ≠ (1, 8)` and MAC-only tampering `(1, 9) ≠ (1, 8)`. -/
example :
    verifyOpening (k2₁ + k2₂) honestTr2.a.val honestTr2.a.mac2 honestTr1.a.val honestTr1.a.mac2 ∧
    (PMF.uniformOfFintype (ZMod 23)).toOuterMeasure
      { key : ZMod 23 |
        verifyOpening key honestTr2.a.val
          (key * (honestTr1.a.val + honestTr2.a.val) - honestTr1.a.mac2) 2 9 } ≤
      (23 : ℝ≥0∞)⁻¹ ∧
    (PMF.uniformOfFintype (ZMod 23)).toOuterMeasure
      { key : ZMod 23 |
        verifyOpening key honestTr2.a.val
          (key * (honestTr1.a.val + honestTr2.a.val) - honestTr1.a.mac2)
          honestTr1.a.val (honestTr1.a.mac2 + 1) } ≤
      (23 : ℝ≥0∞)⁻¹ :=
  ⟨by decide,
   toOuterMeasure_verifyOpening_le (q := 23)
     (by decide : ((2 : ZMod 23), (9 : ZMod 23)) ≠ (honestTr1.a.val, honestTr1.a.mac2)),
   toOuterMeasure_verifyOpening_le (q := 23)
     (by decide : (honestTr1.a.val, honestTr1.a.mac2 + 1) ≠ (honestTr1.a.val, honestTr1.a.mac2))⟩

/-- Authenticated online Beaver multiplication closure on `x = 10`, `y = 11` (`x * y = 18` mod 23),
including agreement with `Beaver.beaverMulShare` for both `i = 0` and `i = 1`. -/
example :
    let x : ZMod 23 := 10
    let y : ZMod 23 := 11
    let d : ZMod 23 := x - (honestTr1.a.val + honestTr2.a.val)
    let e : ZMod 23 := y - (honestTr1.b.val + honestTr2.b.val)
    let z₁ := PartyAuthShare.mulOnline 0 k1₁ k2₁ d e honestTr1.a honestTr1.b honestTr1.c
    let z₂ := PartyAuthShare.mulOnline 1 k1₂ k2₂ d e honestTr2.a honestTr2.b honestTr2.c
    PartyAuthShare.Valid (k1₁ + k1₂) (k2₁ + k2₂) z₁ z₂ ∧
      z₁.val + z₂.val = x * y ∧
      z₁.val = beaverMulShare (m := 2) 0 (d, e)
        ⟨honestTr1.a.val, honestTr1.b.val, honestTr1.c.val⟩ ∧
      z₂.val = beaverMulShare (m := 2) 1 (d, e)
        ⟨honestTr2.a.val, honestTr2.b.val, honestTr2.c.val⟩ := by
  have htr : PartyAuthTriple.Valid (k1₁ + k1₂) (k2₁ + k2₂) honestTr1 honestTr2 := by decide
  refine ⟨htr.mulOnline _ _,
    PartyAuthShare.val_add_mulOnline_eq_mul 10 11 honestTr1.a honestTr2.a honestTr1.b honestTr2.b
      honestTr1.c honestTr2.c rfl rfl htr.left.symm,
    PartyAuthShare.val_mulOnline_eq_beaverMulShare 0 k1₁ k2₁ _ _ _ _ _,
    PartyAuthShare.val_mulOnline_eq_beaverMulShare 1 k1₂ k2₂ _ _ _ _ _⟩

private def honestInst23 : AuthTripleInstance (ZMod 23) where
  k1₁ := k1₁
  k2₁ := k2₁
  k1₂ := k1₂
  k2₂ := k2₂
  triple1 := honestTr1
  triple2 := honestTr2

private def sampleAuthP1Adv : AuthCorruptP1Adversary 23 Unit where
  chooseInputs := return (honestInst23, ())
  chooseChallenge _ _ := return (8, ())
  sendOpening _ open₂ := return (open₂, ())
  finish _ res := return (res == some true)

example :
    ProbComp.eval (experiment0P1 23 7 sampleAuthP1Adv.toProductAdversary) =
      ProbComp.eval (experiment1P1 23 7 sampleAuthP1Adv.toProductAdversary) := by
  refine eval_authExperiment0P1_eq_experiment1P1 (by decide) sampleAuthP1Adv fun inst _ hx => ?_
  simp only [sampleAuthP1Adv, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, _⟩
  decide

private def sampleAuthP2Adv : AuthCorruptP2Adversary 23 Unit where
  chooseInputs := return (honestInst23, ())
  sendOpening _ _ _ open₁ := return (open₁, ())
  finish _ res := return res

example :
    ProbComp.eval (experiment0P2 23 7 (by decide) sampleAuthP2Adv.toProductAdversary) =
      ProbComp.eval (experiment1P2 23 7 (by decide) sampleAuthP2Adv.toProductAdversary) := by
  refine eval_authExperiment0P2_eq_experiment1P2 (by decide) sampleAuthP2Adv fun inst _ hx => ?_
  simp only [sampleAuthP2Adv, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, _⟩
  decide

/-! ### 2. Failing case: `a * b ≠ c` with valid MAC tags (`q = 23`, bound `14 / 15 < 1`) -/

/-- Shares with `a = 4`, `b = 6`, `c' = 10 + 15 = 2 ≠ 4 * 6 = 1 (mod 23)`, with all 6 MAC tags
valid for `c' = 2` (`K^(1) * 2 = 10 = 2 + 8`, `K^(2) * 2 = 20 = 4 + 16`). -/
private def badMulTr2 : PartyAuthTriple (ZMod 23) where
  a := honestTr2.a
  b := honestTr2.b
  c := ⟨15, 8, 16⟩

private def badMulDeal1 : PartyDeal 23 7 :=
  (⟨0, 0, 0, 0⟩ : DealerExtra 23 7).toDeal (toTripleShares k1₁ k2₁ honestTr1)

private def badMulDeal2 : PartyDeal 23 7 :=
  (⟨0, 0, 0, 0⟩ : DealerExtra 23 7).toDeal (toTripleShares k1₂ k2₂ badMulTr2)

example :
    PartyAuthShare.Valid (k1₁ + k1₂) (k2₁ + k2₂) honestTr1.c badMulTr2.c ∧
    ¬ PartyAuthTriple.Valid (k1₁ + k1₂) (k2₁ + k2₂) honestTr1 badMulTr2 ∧
    ¬ ProductRelations (toTripleShares k1₁ k2₁ honestTr1) (toTripleShares k1₂ k2₂ badMulTr2) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [productRelations_toTripleShares_iff]
  decide

example :
    PMF.toOuterMeasure
        (ProbComp.eval
          (honestAuthPartiesRun 23 (by decide) k1₁ k2₁ k1₂ k2₂ badMulDeal1 badMulDeal2))
        { res : Bool × Bool | res.fst = true ∨ res.snd = true } ≤
      (14 : ℝ≥0∞) / 15 := by
  have hnot :
      ¬ PartyAuthTriple.Valid (k1₁ + k1₂) (k2₁ + k2₂) (extractTriple badMulDeal1.triples)
          (extractTriple badMulDeal2.triples) := by
    simp only [badMulDeal1, badMulDeal2, DealerExtra.toDeal_triples, extractTriple_toTripleShares]
    decide
  simpa using eval_honestAuthPartiesRun_accept_le (by decide : 14 < 23) hnot

/-! ### 3. Failing case: single MAC tag tampered (`a * b = c`, `q = 23`, bound `14 / 15`) -/

/-- Identical to `honestTr2` except `c.mac1` is tampered from `3` to `4` (`t_{c2} + 1`). -/
private def badMacTr2 : PartyAuthTriple (ZMod 23) where
  a := honestTr2.a
  b := honestTr2.b
  c := ⟨honestTr2.c.val, honestTr2.c.mac1 + 1, honestTr2.c.mac2⟩

private def badMacDeal2 : PartyDeal 23 7 :=
  (⟨0, 0, 0, 0⟩ : DealerExtra 23 7).toDeal (toTripleShares k1₂ k2₂ badMacTr2)

example :
    (honestTr1.a.val + badMacTr2.a.val) * (honestTr1.b.val + badMacTr2.b.val) =
      honestTr1.c.val + badMacTr2.c.val ∧
    ¬ PartyAuthTriple.Valid (k1₁ + k1₂) (k2₁ + k2₂) honestTr1 badMacTr2 ∧
    ¬ ProductRelations (toTripleShares k1₁ k2₁ honestTr1) (toTripleShares k1₂ k2₂ badMacTr2) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [productRelations_toTripleShares_iff]
  decide

example :
    PMF.toOuterMeasure
        (ProbComp.eval
          (honestAuthPartiesRun 23 (by decide) k1₁ k2₁ k1₂ k2₂ badMulDeal1 badMacDeal2))
        { res : Bool × Bool | res.fst = true ∨ res.snd = true } ≤
      (14 : ℝ≥0∞) / 15 := by
  have hnot :
      ¬ PartyAuthTriple.Valid (k1₁ + k1₂) (k2₁ + k2₂) (extractTriple badMulDeal1.triples)
          (extractTriple badMacDeal2.triples) := by
    simp only [badMulDeal1, badMacDeal2, DealerExtra.toDeal_triples, extractTriple_toTripleShares]
    decide
  simpa using eval_honestAuthPartiesRun_accept_le (by decide : 14 < 23) hnot

/-! ### 4. Soundness numerator/denominator, boundary checks, and key-share inconsistency abort -/

example :
    (14 : ℕ) < 23 ∧ (14 : ℕ) < 17 ∧ ¬ ((14 : ℕ) < 13) ∧
    ((14 : ℝ≥0∞) / ((23 - 8 : ℕ) : ℝ≥0∞)) = 14 / 15 ∧
    ((14 : ℝ≥0∞) / 15) < 1 := by
  refine ⟨by decide, by decide, by decide, by norm_num, ?_⟩
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Key-share inconsistency boundary: when the corrupt dealer places a wrong key share `k1₁ + 1` in
`d₁`, `honestAuthPartiesRun` aborts immediately with probability `1`. -/
example :
    let badKeyDeal1 : PartyDeal 23 7 :=
      (⟨0, 0, 0, 0⟩ : DealerExtra 23 7).toDeal (toTripleShares (k1₁ + 1) k2₁ honestTr1)
    ProbComp.eval (honestAuthPartiesRun 23 (by decide) k1₁ k2₁ k1₂ k2₂ badKeyDeal1 badMacDeal2) =
      PMF.pure (false, false) := by
  intro badKeyDeal1
  have hne :
      ¬ (badKeyDeal1.triples = toTripleShares k1₁ k2₁ (extractTriple badKeyDeal1.triples) ∧
         badMacDeal2.triples = toTripleShares k1₂ k2₂ (extractTriple badMacDeal2.triples)) := by
    intro h
    have h1 := congrFun h.left 1
    simp only [badKeyDeal1, DealerExtra.toDeal_triples, extractTriple_toTripleShares,
      toTripleShares] at h1
    have ha : k1₁ + 1 = k1₁ := congrArg TripleShare.a h1
    revert ha
    decide
  dsimp only [honestAuthPartiesRun]
  split_ifs
  rfl

end CslibFrontierTests.Crypto.MPCAuthenticatedTriple
