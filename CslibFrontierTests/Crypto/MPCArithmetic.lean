/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Protocols.MPC.BarIlanBeaver
import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring
import CslibFrontier.Crypto.Protocols.MPC.DaBit
import CslibFrontier.Crypto.Protocols.MPC.DamgardNielsenConcrete
import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC

/-!
# Tests for arithmetic MPC primitives: squaring, DN07, 3PC, daBits/edaBits, and Bar-Ilan–Beaver

Concrete evaluations and negative/boundary witnesses for:
1. Beaver squaring, SPDZ `AuthSquare` sacrifice, odd-prime `randBitOfSquare` fibers, and negative
   boundaries at `q = 2` (characteristic 2 collapse) and `r = 0`.
2. Damgård–Nielsen corrupted mismatched double-sharing witness (`3 ≠ 6` in `ZMod 7`), concrete
   protocol evaluation, `WithinViewTime` `1/7` guessing tightness, and `threshold + 1` /
   `2 * t ≥ m` impossibility separations (`DamgardNielsenConcrete`).
3. Replicated 3PC share reconstruction and multiplication over `ZMod 7` and zero-divisor `ZMod 8`.
4. `DaBit`/`EdaBit` positive/negative support witnesses and `a2bMasked` prime-wrap vs ring-wrap.
5. Bar-Ilan–Beaver inversion and division over `ZMod 7`: zero-sum input boundary on `invProtocol`
   and zero-denominator and empty-party (`m = 0`) boundaries on `divProtocol`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCArithmetic

open Cslib Cslib.BitString Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.BeaverSquaring
open Cslib.Crypto.Protocols.MPC.DamgardNielsen Cslib.Crypto.Protocols.MPC.Replicated3PC
open Cslib.Crypto.Protocols.MPC.SPDZ
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.SecretSharing.Shamir

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Beaver squaring, `AuthSquare`, and `randBitOfSquare` negative boundaries -/

private def sampleSqPair7 : Fin 3 → SquareShare (ZMod 7) := ![⟨2, 1⟩, ⟨1, 3⟩, ⟨3, 4⟩]
private def sampleInput7 : Fin 3 → ZMod 7 := ![4, 5, 2]

example :
    (let d := ∑ j : Fin 3, localMaskedSquareOpening (sampleInput7 j) (sampleSqPair7 j)
     (∑ i : Fin 3, beaverSquareShare i d (sampleSqPair7 i)) =
       (∑ i : Fin 3, sampleInput7 i) * (∑ i : Fin 3, sampleInput7 i)) ∧
    canonicalSqrt 7 (2 : ZMod 7) = 3 ∧ canonicalSqrt 7 (2 : ZMod 7) ^ 2 = 2 := by decide

-- Concrete SPDZ `AuthSquare` online squaring and pair-against-pair sacrifice pass/fail checks
-- over `ZMod 7` with global MAC key `alpha = 3`.
example :
    let alpha : ZMod 7 := 3
    let sx : AuthShare 7 3 := ⟨1, ![2, 1, 2], ![4, 0, 0]⟩
    let sq : AuthSquare 7 3 := ⟨⟨0, ![1, 1, 0], ![6, 0, 0]⟩, ⟨0, ![2, 1, 1], ![5, 0, 0]⟩⟩
    let sqAux : AuthSquare 7 3 := ⟨⟨0, ![2, 2, 1], ![1, 0, 0]⟩, ⟨0, ![2, 1, 1], ![5, 0, 0]⟩⟩
    let sqBad : AuthSquare 7 3 := ⟨⟨0, ![1, 1, 0], ![6, 0, 0]⟩, ⟨0, ![2, 2, 1], ![1, 0, 0]⟩⟩
    let d : ZMod 7 := sx.secret - sq.r.secret
    let t : ZMod 7 := 2
    let rho : ZMod 7 := t * sq.r.secret - sqAux.r.secret
    (authSquareOnline sq d).Valid alpha ∧
    (authSquareOnline sq d).secret = sx.secret * sx.secret ∧
    (authSquareSacrificePair sq sqAux t rho).Valid alpha ∧
    (authSquareSacrificePair sq sqAux t rho).secret = 0 ∧
    (authSquareSacrificePair sqBad sqAux t rho).Valid alpha ∧
    (authSquareSacrificePair sqBad sqAux t rho).secret ≠ 0 := by
  intro alpha sx sq sqAux sqBad d t rho
  have hsq : sq.Valid alpha := ⟨by decide, by decide⟩
  have haux : sqAux.Valid alpha := ⟨by decide, by decide⟩
  have hbad : sqBad.Valid alpha := ⟨by decide, by decide⟩
  have hsqIs : sq.IsSquare := by
    unfold AuthSquare.IsSquare
    decide
  refine ⟨Valid.authSquareOnline d hsq, secret_authSquareOnline_eq_sq sx sq d rfl hsqIs,
    Valid.authSquareSacrificePair t rho hsq haux, ?_,
    Valid.authSquareSacrificePair t rho hbad haux, ?_⟩
  · rw [secret_authSquareSacrificePair_eq sq sqAux t rho rfl]
    decide
  · rw [secret_authSquareSacrificePair_eq sqBad sqAux t rho rfl]
    decide

-- Fiber values at `r = 3, 4` and negative boundaries at `q = 2` and `r = 0` (`ZMod` total-field
-- `inv_zero : (0 : ZMod q)⁻¹ = 0` makes `2⁻¹ = 0` in `ZMod 2` and `0⁻¹ = 0` in `ZMod 7`, matching
-- the algebraic obstructions `¬ IsUnit (2 : ZMod 2)` and `¬ IsUnit (canonicalSqrt 7 0)`).
example :
    let c := canonicalSqrt 7 (2 : ZMod 7)
    randBitOfSquare 7 c 3 = 1 ∧ randBitOfSquare 7 c 4 = 0 ∧
      ¬ IsUnit (2 : ZMod 2) ∧ ¬ IsUnit (canonicalSqrt 7 (0 : ZMod 7)) ∧
      (∀ c r : ZMod 2, randBitOfSquare 2 c r = 0) ∧
      randBitOfSquare 7 (canonicalSqrt 7 0) 0 = (4 : ZMod 7) ∧
      randBitOfSquare 7 (canonicalSqrt 7 0) 0 ≠ 0 ∧
      randBitOfSquare 7 (canonicalSqrt 7 0) 0 ≠ 1 := by
  have hc : canonicalSqrt 7 (2 : ZMod 7) = 3 := by decide
  have hc0 : canonicalSqrt 7 (0 : ZMod 7) = 0 := by decide
  have h3inv : (3 : ZMod 7)⁻¹ = 5 := by
    rw [← mul_one (3 : ZMod 7)⁻¹, ← (by decide : (3 : ZMod 7) * 5 = 1), ← mul_assoc,
      inv_mul_cancel₀ (by decide), one_mul]
  have h2inv : (2 : ZMod 7)⁻¹ = 4 := by
    rw [← mul_one (2 : ZMod 7)⁻¹, ← (by decide : (2 : ZMod 7) * 4 = 1), ← mul_assoc,
      inv_mul_cancel₀ (by decide), one_mul]
  refine ⟨by simp only [randBitOfSquare, hc, h3inv, h2inv]; decide,
    by simp only [randBitOfSquare, hc, h3inv, h2inv]; decide,
    by decide, by decide,
    fun c r => by simp only [randBitOfSquare, show (2 : ZMod 2) = 0 by decide, inv_zero, mul_zero],
    by simp only [randBitOfSquare, hc0, inv_zero, mul_zero, zero_add, one_mul, h2inv],
    by simp only [randBitOfSquare, hc0, inv_zero, mul_zero, zero_add, one_mul, h2inv]; decide,
    by simp only [randBitOfSquare, hc0, inv_zero, mul_zero, zero_add, one_mul, h2inv]; decide⟩

-- External-module transparency witness for the 6 exposed `BeaverSquaring` main definitions.
example {m : ℕ} [NeZero m] {R : Type} [CommRing R] [Fintype R]
    (x : Fin m → R) (z : Fin m → R)
    (hz : z ∈ (ProbComp.eval (sharedSquareFunctionality m x)).support) :
    (∑ i : Fin m, z i) = (∑ i : Fin m, x i) * (∑ i : Fin m, x i) :=
  (ProbComp.mem_support_sampleAdditiveShares_iff
    ((∑ i : Fin m, x i) * (∑ i : Fin m, x i)) z).mp hz

example (p m : ℕ) [NeZero p] (I : Finset (Fin m)) (u : Fin m → Unit)
    (W : MultiOracleWorld (squareTripleSpec p m)) (x : Fin m → ZMod p)
    (xI : (i : I) → ZMod p) (zI : (i : I) → ZMod p) :
    squareTripleWorld p m () u = sampleSquareShares p m ∧
      squareTripleFunctionality p m u = (do
        let r ← ProbComp.uniform (Fin m → ZMod p)
        let s ← ProbComp.sampleAdditiveShares m ((∑ i : Fin m, r i) * (∑ i : Fin m, r i))
        return fun i => ⟨r i, s i⟩) ∧
      (beaverSquareProtocol p m).evalWith W x =
        (ProbComp.eval (W () fun _ => ())).map (fun t =>
          let msgs : Fin m → ZMod p := fun j => localMaskedSquareOpening (x j) (t j)
          (fun i => oracleBroadcastView (spec := squareTripleSpec p m) () i (x i) (t i) msgs,
           fun i => beaverSquareShare i (∑ j : Fin m, msgs j) (t i))) ∧
      beaverSquareSim p m I xI zI = (do
        let rI ← ProbComp.uniform ((i : I) → ZMod p)
        let msgsCompl ← ProbComp.uniform ((j : (Iᶜ : Finset (Fin m))) → ZMod p)
        let msgs : Fin m → ZMod p := fun j =>
          if hj : j ∈ I then xI ⟨j, hj⟩ - rI ⟨j, hj⟩
          else msgsCompl ⟨j, Finset.mem_compl.mpr hj⟩
        let d : ZMod p := ∑ j : Fin m, msgs j
        return fun i =>
          oracleBroadcastView (spec := squareTripleSpec p m) () i.val (xI i)
            { r := rI i
              s := zI i - ((if i.val.val = 0 then d * d else 0) + 2 * d * rI i) }
            msgs) := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  rw [beaverSquareProtocol, evalWith_oracleBroadcastProtocol]

/-- Non-field `[CommRing]` (`ZMod 8`) additive-share support check for `sharedSquareFunctionality`
and full-coalition `I = Finset.univ` boundary check for `beaverSquareSim`. -/
example :
    (![(5 : ZMod 8), 3, 0] ∈
      (ProbComp.eval (sharedSquareFunctionality 3 (R := ZMod 8) ![2, 4, 2])).support) ∧
    (∀ v ∈ (ProbComp.eval
        (beaverSquareSim 7 3 Finset.univ (fun i => sampleInput7 i.val) (fun _ => 0))).support,
      (∀ i, (v i).input = sampleInput7 i.val) ∧
      (let t : Fin 3 → SquareShare (ZMod 7) :=
         fun j => (v ⟨j, Finset.mem_univ j⟩).received.1 j rfl
       let d := ∑ j : Fin 3, localMaskedSquareOpening (sampleInput7 j) (t j)
       ∀ i : Fin 3, beaverSquareShare i d (t i) = 0)) := by
  refine ⟨?_, ?_⟩
  · rw [sharedSquareFunctionality, ProbComp.mem_support_sampleAdditiveShares_iff]
    decide
  · intro v hv
    simp only [beaverSquareSim, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hv
    obtain ⟨rI, _, msgsCompl, _, rfl⟩ := hv
    refine ⟨fun _ => rfl, fun i => ?_⟩
    dsimp only [oracleBroadcastView, Round.receivedOracleRefl]
    simp only [localMaskedSquareOpening, beaverSquareShare, Finset.mem_univ, ↓reduceDIte]
    ring

/-! ### 2. Damgård–Nielsen corrupted mismatched double-sharing witness (`3 ≠ 6` in `ZMod 7`) -/

private def params3 : Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

example :
    let h2t : 2 * params3.threshold < Fintype.card (Fin 3) := by decide
    let rT : Randomness params3 := ![3]
    let r2T : Randomness (doubleParams params3 h2t) := ![2, 4]
    let rA : Randomness params3 := ![2]
    let rB : Randomness params3 := ![6]
    let badDS (i : Fin 3) : DoubleShare (ZMod 7) :=
      ⟨Shamir.share params3 rT 5 i, Shamir.share (doubleParams params3 h2t) r2T 1 i⟩
    let xy (i : Fin 3) : ZMod 7 × ZMod 7 :=
      (Shamir.share params3 rA 4 i, Shamir.share params3 rB 5 i)
    let msgs : Fin 3 → ZMod 7 := fun j => dn07MulStep (xy j) (badDS j).deg2T
    let out : Fin 3 → ZMod 7 := fun i => dn07MulFinish params3 msgs (badDS i).degT
    Shamir.Polynomial.reconstruct params3.point out = (3 : ZMod 7) ∧
      Shamir.Polynomial.reconstruct params3.point out ≠ (4 * 5 : ZMod 7) := by
  intro h2t rT r2T rA rB badDS xy msgs out
  have hmul : ∀ j : Fin 3, (xy j).fst * (xy j).snd =
      Shamir.share (doubleParams params3 h2t) (Shamir.mulTailCoeffs 4 rA 5 rB) (4 * 5 : ZMod 7) j :=
    fun j => (Shamir.eval_sharingPolynomial_mul params3 rA rB 4 5 j).symm
  have hmsgs : msgs = fun j =>
      Shamir.share (doubleParams params3 h2t) (Shamir.mulTailCoeffs 4 rA 5 rB - r2T)
        ((4 * 5 : ZMod 7) - 1) j := by
    ext j; simp only [msgs, dn07MulStep, badDS, hmul j]
    exact (Shamir.share_sub (doubleParams params3 h2t) _ r2T (4 * 5 : ZMod 7) 1 j).symm
  have hrec : Shamir.Polynomial.reconstruct params3.point msgs = (4 * 5 : ZMod 7) - 1 := by
    rw [hmsgs]; exact Shamir.Polynomial.reconstruct_share_eq_secret (doubleParams params3 h2t) _ _
  have hout : out = fun i => Shamir.share params3 rT (((4 * 5 : ZMod 7) - 1) + 5) i := by
    ext i; dsimp only [out, dn07MulFinish, badDS]
    rw [hrec, add_comm, ← Shamir.share_add_const, add_comm 5]
  rw [hout, Shamir.Polynomial.reconstruct_share_eq_secret]
  constructor <;> decide

/-! ### 3. Replicated 3PC over `ZMod 7` and zero-divisor `ZMod 8` -/

example :
    let a8 : RSS3Share (ZMod 8) := ![5, 6, 3]
    let b8 : RSS3Share (ZMod 8) := ![3, 7, 2]
    let c8 : RSS3Share (ZMod 8) := ![5, 1, 1]
    let z8 : Fin 3 → ZMod 8 := ![3, 7, 6]
    reconstruct a8 = (6 : ZMod 8) ∧ reconstruct (a8 + b8) = (2 : ZMod 8) ∧
      reconstruct ((3 : ZMod 8) • a8) = (2 : ZMod 8) ∧
      reconstructTwo 1 2 (partyHold a8 1) (partyHold a8 2) = (6 : ZMod 8) ∧
      reconstruct (rss3MulLocal (![3, 5, 4] : RSS3Share (ZMod 7)) ![2, 6, 3] ![4, 1, 2]) =
        (6 : ZMod 7) ∧
      reconstruct (rss3MulLocal a8 b8 z8) = (0 : ZMod 8) ∧
      reconstruct (rss3MulLocal a8 c8 z8) = (2 : ZMod 8) := by decide

/-! ### 4. `DaBit` / `EdaBit` support exclusion and `a2bMasked` prime-wrap vs ring-wrap -/

private def d17 : DaBit 17 3 := ⟨![5, 6, 7], ![1, 1, 1]⟩
private def badDaBit : DaBit 17 3 := ⟨![0, 0, 0], ![1, 0, 0]⟩
private def r4Bits : BitString 4 := ![true, false, true, false]
private def e17 : EdaBit 17 4 3 :=
  ⟨![10, 12, 0], fun j => if r4Bits j then ![1, 0, 0] else ![0, 0, 0]⟩
private def badEdaBit : EdaBit 17 4 3 :=
  ⟨![6, 0, 0], fun j => if r4Bits j then ![1, 0, 0] else ![0, 0, 0]⟩

private theorem d17_consistent : d17.Consistent :=
  ⟨true,
    by simp only [DaBit.arithSecret, d17, Fin.sum_univ_three]; decide,
    by simp only [DaBit.boolSecret, d17, Fin.sum_univ_three]; decide⟩

example :
    d17 ∈ (ProbComp.eval (sampleDaBit 17 3)).support ∧
    badDaBit ∉ (ProbComp.eval (sampleDaBit 17 3)).support ∧
    (∑ i : Fin 3, b2aLocalShare (xor false true) i (d17.arithShares i) = (0 : ZMod 17)) ∧
    e17.Consistent ∧
    badEdaBit ∉ (ProbComp.eval (sampleEdaBit 17 4 3)).support ∧
    a2bMasked ((9 : ZMod 17) + bitsToZMod 17 r4Bits) r4Bits = (equivFin 4).symm 9 ∧
    a2bMasked ((14 : ZMod 17) + bitsToZMod 17 r4Bits) r4Bits ≠ (equivFin 4).symm 14 ∧
    a2bMasked ((14 : ZMod 16) + bitsToZMod 16 r4Bits) r4Bits = (equivFin 4).symm 14 := by
  have hebits : e17.bits = r4Bits := by
    ext j; simp only [EdaBit.bits, e17, r4Bits, Fin.sum_univ_three]; fin_cases j <;> decide
  refine ⟨(mem_support_sampleDaBit_iff d17).mpr d17_consistent, ?_,
    by simp only [b2aLocalShare, d17, Fin.sum_univ_three]; decide, ?_, ?_,
    by decide, by decide, by decide⟩
  · rw [mem_support_sampleDaBit_iff, DaBit.consistent_iff]
    have hbit : badDaBit.bit = true := by
      simp only [DaBit.bit, DaBit.boolSecret, badDaBit, Fin.sum_univ_three]; decide
    have ha : badDaBit.arithSecret = 0 := by
      simp only [DaBit.arithSecret, badDaBit, Fin.sum_univ_three]; decide
    rw [hbit, ha]; decide
  · rw [EdaBit.Consistent, bitsToZMod_eq_sum, hebits]
    simp only [EdaBit.arithSecret, e17, r4Bits, Fin.sum_univ_three, Fin.sum_univ_four]; decide
  · refine mt consistent_of_mem_support_sampleEdaBit ?_
    have hbits : badEdaBit.bits = r4Bits := hebits
    rw [EdaBit.Consistent, bitsToZMod_eq_sum, hbits]
    simp only [EdaBit.arithSecret, badEdaBit, r4Bits, Fin.sum_univ_three, Fin.sum_univ_four]; decide

/-- Joint secret-independence quantitative checks for `sampleDaBit` (`1 / 2312` per secret bit and
2-party share tuple) and `sampleEdaBit` (`1 / 4352` per 4-bit string and 1-party share tuple),
plus concrete external `module` execution checks of `b2aProtocol`, `daBitWorld`, and `b2aSim`. -/
example :
    (daBitWorld 17 3 () (fun _ => ()) =
      (fun d i => (d.arithShares i, d.boolShares i)) <$> sampleDaBit 17 3) ∧
    (∀ b : Bool, ((ProbComp.eval (sampleDaBit 17 3)).map
        (fun d => (d.bit, ({0, 1} : Finset (Fin 3)).restrict d.arithShares,
          ({0, 1} : Finset (Fin 3)).restrict d.boolShares))
        (b, (fun _ => 5), (fun _ => 1)) = (1 : ENNReal) / 2312)) ∧
    ((ProbComp.eval (sampleEdaBit 17 4 3)).map
        (fun e => (e.bits, ({0} : Finset (Fin 3)).restrict e.arithShares,
          fun j => ({0} : Finset (Fin 3)).restrict (e.bitShares j)))
        (r4Bits, (fun _ => 5), (fun _ _ => 1)) = (1 : ENNReal) / 4352) ∧
    (∃ res ∈ ((b2aProtocol 17 3).evalWith (daBitWorld 17 3) ![1, 0, 0]).support,
      res.snd = d17.arithShares) ∧
    (∃ v ∈ (ProbComp.eval (b2aSim 17 3 ({0, 1} : Finset (Fin 3))
        (fun i => if i.val = 0 then 1 else 0) (fun i => d17.arithShares i.val))).support,
      v ⟨0, by decide⟩ = oracleBroadcastView (spec := daBitSpec 17 3) () 0 1
        (d17.arithShares 0, d17.boolShares 0) ![0, 1, 1] ∧
      v ⟨1, by decide⟩ = oracleBroadcastView (spec := daBitSpec 17 3) () 1 0
        (d17.arithShares 1, d17.boolShares 1) ![0, 1, 1]) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro b
    have hcard : Fintype.card { x : Fin 3 // x = 0 ∨ x = 1 } = 2 := by decide
    rw [eval_bit_restrict_sampleDaBit _ (by decide), PMF.uniformOfFintype_apply]
    simp [Fintype.card_prod, Fintype.card_pi, ZMod.card, hcard]
  · rw [eval_bits_restrict_sampleEdaBit _ (by decide), PMF.uniformOfFintype_apply]
    simp [BitString, Fintype.card_prod, Fintype.card_pi, ZMod.card]
  · rw [evalWith_b2aProtocol]
    refine ⟨(fun d =>
        (fun i => oracleBroadcastView (spec := daBitSpec 17 3) () i (![1, 0, 0] i)
          (d.arithShares i, d.boolShares i) (fun j => ![1, 0, 0] j + d.boolShares j),
         fun i => b2aLocalShare (bitEquiv (∑ j : Fin 3, (![1, 0, 0] j + d.boolShares j)))
           i (d.arithShares i))) d17, ?_, ?_⟩
    · simp only [PMF.mem_support_map_iff]
      exact ⟨d17, (mem_support_sampleDaBit_iff d17).mpr d17_consistent, rfl⟩
    · funext i
      have hc : (bitEquiv (∑ j : Fin 3, (![1, 0, 0] j + d17.boolShares j))) = false := by
        simp only [d17, Fin.sum_univ_three]; decide
      simp [hc, b2aLocalShare]
  · have hIc : (({0, 1} : Finset (Fin 3))ᶜ : Finset (Fin 3)).Nonempty := ⟨2, by decide⟩
    let cE : (k : (Finset.univ.erase hIc.choose : Finset (Fin 3))) → ZMod 2 :=
      (Finset.univ.erase hIc.choose).restrict ![0, 1, 1]
    rw [eval_b2aSim _ hIc]
    have hmsgs : ProbComp.completeSharesErase hIc.choose (bitEquiv.symm false) cE = ![0, 1, 1] :=
      ProbComp.completeSharesErase_restrict_erase hIc.choose (by decide)
    refine ⟨fun i => oracleBroadcastView (spec := daBitSpec 17 3) () i.val
        (if i.val = 0 then 1 else 0)
        (b2aLocalShare false i.val (d17.arithShares i.val),
          ProbComp.completeSharesErase hIc.choose (bitEquiv.symm false) cE i.val +
            if i.val = 0 then 1 else 0)
        (ProbComp.completeSharesErase hIc.choose (bitEquiv.symm false) cE), ?_, ?_, ?_⟩
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      exact ⟨false, Cslib.Probability.PMF.mem_support_uniformOfFintype false,
        ⟨cE, Cslib.Probability.PMF.mem_support_uniformOfFintype cE, rfl⟩⟩
    · dsimp only
      rw [hmsgs]
      simp [b2aLocalShare, d17]
    · dsimp only
      rw [hmsgs]
      simp [b2aLocalShare, d17]

/-! ### 5. Bar-Ilan–Beaver zero-sum, zero-denominator, and empty-party boundaries -/

section BarIlanBeaver

open Cslib.Crypto.Protocols.MPC.BarIlanBeaver

/-- Zero-sum boundary on `invProtocol`: supported executions exist on zero inputs, and every
supported execution outputs shares summing to `0 = (0 : ZMod 7)⁻¹`. -/
example :
    ((invProtocol (ZMod 7) 3).evalWith (invWorld (ZMod 7) 3) (fun _ => 0)).support.Nonempty ∧
    ∀ res ∈ ((invProtocol (ZMod 7) 3).evalWith (invWorld (ZMod 7) 3) (fun _ => 0)).support,
      (∑ i : Fin 3, res.snd i) = 0 :=
  ⟨PMF.support_nonempty _,
    fun _ hres => by simpa using sum_output_invProtocol (fun _ : Fin 3 => (0 : ZMod 7)) hres⟩

/-- Zero-denominator and empty-party (`m = 0`) boundaries on `divProtocol`: supported executions
exist and every supported execution outputs shares summing to `0`. -/
example :
    (((divProtocol (ZMod 7) 3).evalWith (invWorld (ZMod 7) 3)
        (fun _ => (1, 0))).support.Nonempty ∧
      ∀ res ∈ ((divProtocol (ZMod 7) 3).evalWith (invWorld (ZMod 7) 3)
          (fun _ => (1, 0))).support, (∑ i : Fin 3, res.snd i) = 0) ∧
    (((divProtocol (ZMod 7) 0).evalWith (invWorld (ZMod 7) 0) Fin.elim0).support.Nonempty ∧
      ∀ res ∈ ((divProtocol (ZMod 7) 0).evalWith (invWorld (ZMod 7) 0) Fin.elim0).support,
        (∑ i : Fin 0, res.snd i) = 0) :=
  ⟨⟨PMF.support_nonempty _,
      fun _ hres => by simpa using sum_output_divProtocol (fun _ : Fin 3 => (1, 0)) hres⟩,
    ⟨PMF.support_nonempty _, fun _ _ => by simp⟩⟩

end BarIlanBeaver

/-! ### 6. Concrete Damgård–Nielsen bounds and threshold separations (`DamgardNielsenConcrete`) -/

section DamgardNielsenConcrete

open Cslib.Crypto Cslib.Crypto.Game Turing.MultiTapeTM
open scoped NNReal

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private instance {m : ℕ} {spec : MultiOracleSpec} {In Coins : Fin m → Type}
    {sc : Schedule m spec} {i : Fin m} [Finite (In i)] [Finite (Coins i)]
    [Finite (sc.Received i)] : Finite (PartyView In Coins sc i) :=
  Finite.of_equiv (In i × Coins i × sc.Received i)
    { toFun := fun ⟨x, c, r⟩ => ⟨x, c, r⟩
      invFun := fun ⟨x, c, r⟩ => ⟨x, c, r⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private theorem finite_schedule_received {m : ℕ} {spec : MultiOracleSpec} :
    ∀ (sc : Schedule m spec) (i : Fin m), (∀ r ∈ sc, Finite (r.Received i)) →
      Finite (Schedule.Received sc i)
  | [], _, _ => by dsimp only [Schedule.Received]; infer_instance
  | r :: sc, i, h =>
    haveI := h r (by simp)
    haveI := finite_schedule_received sc i fun r' hr' => h r' (by simp [hr'])
    inferInstanceAs (Finite (r.Received i × Schedule.Received sc i))

private theorem nonempty_schedule_received {m : ℕ} {spec : MultiOracleSpec} :
    ∀ (sc : Schedule m spec) (i : Fin m), (∀ r ∈ sc, Nonempty (r.Received i)) →
      Nonempty (Schedule.Received sc i)
  | [], _, _ => ⟨()⟩
  | r :: sc, i, h =>
    ⟨⟨Classical.choice (h r (by simp)),
      Classical.choice (nonempty_schedule_received sc i fun r' hr' => h r' (by simp [hr']))⟩⟩

private instance {I : Finset (Fin 3)} {i : I} :
    Finite ((dn07MulSchedule (ZMod 7) 3).Received i.val) :=
  finite_schedule_received (dn07MulSchedule (ZMod 7) 3) i.val fun r hr => by
    simp only [dn07MulSchedule, List.mem_cons, allToAllSchedule, msgSchedule, List.mem_map] at hr
    rcases hr with rfl | ⟨_, _, rfl⟩
    · dsimp only [Round.Received]; infer_instance
    · dsimp only [Round.Received]; infer_instance

private def WithinViewTime {V Out : Type} (encIn : V ↪ List Bool) (encOut : Out ↪ List Bool)
    (n t : ℕ) (adv : ℕ → V → ProbComp Out) : Prop :=
  ∃ T : ℕ → ℕ, T n ≤ t ∧ ∀ κ, ComputesInTimeOn encIn encOut (fun _ => T κ) (adv κ)

private theorem withinViewTime_of_finite {V Out : Type} [Finite V]
    (encIn : V ↪ List Bool) (encOut : Out ↪ List Bool)
    (adv : ℕ → V → ProbComp Out) (f : V → Out) (h : ∀ κ v, adv κ v = pure (f v)) :
    ∃ c : ℕ, ∀ κ, WithinViewTime encIn encOut κ c adv := by
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_finite (encIn := encIn) (encOut := encOut) f
  exact ⟨c, fun _ => ⟨fun _ => c, le_rfl, fun κ =>
    hc.computesInTimeOn.congr fun v => congrArg ProbComp.eval (h κ v).symm⟩⟩

private theorem not_withinViewTime_zero_bool {V : Type} (encIn : V ↪ List Bool)
    (adv : ℕ → V → ProbComp Bool) (v₀ : V) :
    ¬ WithinViewTime encIn encBool 0 0 adv := by
  rintro ⟨T, hT, hcomp⟩
  obtain ⟨b, hb⟩ := (adv 0 v₀).eval.support_nonempty
  have hlen := (hcomp 0).length_le v₀ hb
  have henc : (encBool b).length = 1 := by
    cases b <;> rfl
  omega

private def positiveSteps : ℕ → ℕ → Unit → Prop :=
  fun κ t _ => κ < t

private theorem positiveSteps_nonvacuous :
    positiveSteps 0 1 () ∧ ¬ positiveSteps 0 0 () := by
  simp [positiveSteps]

private theorem h2t3 : 2 * params3.threshold < 3 := by decide
private theorem h2_5 : (2 : ZMod 5) ≠ 0 := by decide

private def smallCoalition : Finset (Fin 3) := {0}
private theorem hSmall : smallCoalition.card ≤ params3.threshold := by decide

private def authCoalition : Finset (Fin 3) := {0, 1}
private theorem hAuth : Shamir.authorized params3 authCoalition := by
  simp only [Shamir.authorized, params3, authCoalition]
  decide

private noncomputable def corruptShare3 :
    DealtDoubleShare params3 ((Fintype.card_fin 3).symm ▸ h2t3) where
  secret := 5
  randT := fun _ => 3
  rand2T := fun i => if i.val = 0 then 2 else 4

private def constGuesser7 :
    (smallCoalition → DoubleShare (ZMod 7)) → ProbComp (ZMod 7) :=
  fun _ => pure 0

private def constBatchGuesser7 :
    (Fin 2 → smallCoalition → DoubleShare (ZMod 7)) → ProbComp (ZMod 7) :=
  fun _ => pure 0

-- Non-vacuous step predicate and live protocol evaluation via `evalWith_dn07MulProtocol`.
example (r₁ r₂ : Shamir.Randomness params3) (a b : ZMod 7) :
    positiveSteps 0 1 () ∧ ¬ positiveSteps 0 0 () ∧
    ((dn07MulProtocol params3).evalWith (zeroDoubleShareWorld (ZMod 7) 3) fun j =>
      (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j)).map
        (fun res => Shamir.Polynomial.reconstruct params3.point res.2) =
      PMF.pure (a * b) := by
  refine ⟨positiveSteps_nonvacuous.1, positiveSteps_nonvacuous.2, ?_⟩
  rw [evalWith_dn07MulProtocol]
  simp only [zeroDoubleShareWorld, ProbComp.eval_pure, PMF.pure_map]
  congr 1
  have hmul :
      (fun j : Fin 3 =>
        dn07MulStep (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j) (0 : ZMod 7)) =
        fun j => Shamir.share (doubleParams params3 ((Fintype.card_fin 3).symm ▸ h2t3))
          (Shamir.mulTailCoeffs a r₁ b r₂) (a * b) j := funext fun j => by
    simp only [dn07MulStep, sub_zero, Shamir.share]
    exact (Shamir.eval_sharingPolynomial_mul params3 r₁ r₂ a b j).symm
  have hrec :
      Shamir.Polynomial.reconstruct params3.point
        (fun j : Fin 3 =>
          dn07MulStep (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j) 0) =
        a * b := by
    rw [hmul]
    exact Shamir.Polynomial.reconstruct_share_eq_secret
      (doubleParams params3 ((Fintype.card_fin 3).symm ▸ h2t3))
      (Shamir.mulTailCoeffs a r₁ b r₂) (a * b)
  have hout :
      (fun i : Fin 3 =>
        dn07MulFinish params3
          (fun j =>
            dn07MulStep (Shamir.share params3 r₁ a j, Shamir.share params3 r₂ b j) 0) 0) =
        fun i => Shamir.share params3 0 (a * b) i := funext fun i => by
    rw [dn07MulFinish, hrec]
    simp [Shamir.share, Shamir.Polynomial.sharingPolynomial_eval]
  rw [hout]
  exact Shamir.Polynomial.reconstruct_share_eq_secret params3 0 (a * b)

-- Tight `1/7` guessing refutations (`doubleShareGuessGame` and `vandermondeExtractCoordGuessGame`).
example (ε : ℝ≥0) (hε : ε < (7 : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
          (fun _ => smallCoalition))
        (WithinViewTime (encFinite (smallCoalition → DoubleShare (ZMod 7))) (encFinite (ZMod 7)))
        (fun _ _ => ε) ∧
      ¬ Game.SuccWithin
          (vandermondeExtractCoordGuessGame (fun _ => params3) (fun _ => h2t3)
            (fun _ => smallCoalition) (fun _ _ => corruptShare3) (fun _ => (0 : Fin 2)))
          (WithinViewTime (encFinite (Fin 2 → smallCoalition → DoubleShare (ZMod 7)))
            (encFinite (ZMod 7)))
          (fun _ _ => ε) := by
  obtain ⟨c₁, hc₁⟩ := withinViewTime_of_finite
    (encFinite (smallCoalition → DoubleShare (ZMod 7))) (encFinite (ZMod 7))
    (fun _ => constGuesser7) (fun _ => (0 : ZMod 7)) (fun _ _ => rfl)
  obtain ⟨c₂, hc₂⟩ := withinViewTime_of_finite
    (encFinite (Fin 2 → smallCoalition → DoubleShare (ZMod 7))) (encFinite (ZMod 7))
    (fun _ => constBatchGuesser7) (fun _ => (0 : ZMod 7)) (fun _ _ => rfl)
  refine ⟨Game.SuccWithin.not_of_lt 0 c₁ (fun _ => constGuesser7) (hc₁ 0) ?_,
    Game.SuccWithin.not_of_lt 0 c₂ (fun _ => constBatchGuesser7) (hc₂ 0) ?_⟩
  · rw [show Game.succProbability
        (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
          (fun _ => smallCoalition) (fun _ => constGuesser7) 0) = (7 : ℝ≥0)⁻¹ by
      simpa using succProbability_doubleShareGuessGame_eq_inv
        (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => smallCoalition)
        (fun _ => constGuesser7) 0 hSmall]
    exact hε
  · rw [show Game.succProbability
        (vandermondeExtractCoordGuessGame (fun _ => params3) (fun _ => h2t3)
          (fun _ => smallCoalition) (fun _ _ => corruptShare3) (fun _ => (0 : Fin 2))
          (fun _ => constBatchGuesser7) 0) = (7 : ℝ≥0)⁻¹ by
      simpa using succProbability_vandermondeExtractCoordGuessGame_eq_inv
        (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition) (fun _ _ => corruptShare3)
        (fun _ => (0 : Fin 2)) (fun _ => constBatchGuesser7) 0 hSmall]
    exact hε

-- Above-threshold `I.card = t + 1` separations on `sampleDoubleShare`.
example (S : ProbComp (authCoalition → DoubleShare (ZMod 7))) :
    ¬ WithinViewTime (encFinite (ZMod 7 × (authCoalition → DoubleShare (ZMod 7)))) encBool 0 0
        (fun _ => doubleShareJointReconstructTest params3 authCoalition) ∧
      ¬ Game.SuccWithin
          (doubleShareGuessGame (fun _ => params3) (fun _ => by simpa using h2t3)
            (fun _ => authCoalition))
          (WithinViewTime (encFinite (authCoalition → DoubleShare (ZMod 7)))
            (encFinite (ZMod 7)))
          (fun _ _ => (9 / 10 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
          (doubleShareRealJointGame (fun _ => params3) (fun _ => by simpa using h2t3)
            (fun _ => authCoalition))
          (doubleShareIdealJointGame (fun _ => authCoalition) (fun _ => S))
          (WithinViewTime (encFinite (ZMod 7 × (authCoalition → DoubleShare (ZMod 7)))) encBool)
          (fun _ _ => (4 / 5 : ℝ≥0)) := by
  classical
  obtain ⟨c₁, hc₁⟩ := withinViewTime_of_finite
    (encFinite (authCoalition → DoubleShare (ZMod 7))) (encFinite (ZMod 7))
    (fun _ => doubleShareReconstructGuesser params3 authCoalition)
    (fun v => Shamir.reconstruct params3 authCoalition fun i => (v i).degT)
    (fun _ _ => rfl)
  obtain ⟨c₂, hc₂⟩ := withinViewTime_of_finite
    (encFinite (ZMod 7 × (authCoalition → DoubleShare (ZMod 7)))) encBool
    (fun _ => doubleShareJointReconstructTest params3 authCoalition)
    (fun (secret, v) =>
      decide (Shamir.reconstruct params3 authCoalition (fun i => (v i).degT) = secret))
    (fun _ _ => rfl)
  refine ⟨not_withinViewTime_zero_bool
      (encFinite (ZMod 7 × (authCoalition → DoubleShare (ZMod 7))))
      (fun _ => doubleShareJointReconstructTest params3 authCoalition) (0, fun _ => 0),
    Game.SuccWithin.not_of_lt 0 c₁ _ (hc₁ 0) ?_,
    Game.IndistinguishableWithin.not_of_lt 0 c₂ _ (hc₂ 0) ?_⟩
  · rw [succProbability_doubleShareGuessGame_reconstruct_eq_one
      (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => authCoalition) 0 hAuth]
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  · rw [show Game.advantage
        (doubleShareRealJointGame (fun _ => params3) (fun _ => by simpa using h2t3)
          (fun _ => authCoalition)
          (fun _ => doubleShareJointReconstructTest params3 authCoalition) 0)
        (doubleShareIdealJointGame (fun _ => authCoalition) (fun _ => S)
          (fun _ => doubleShareJointReconstructTest params3 authCoalition) 0) =
        1 - (7 : ℝ≥0)⁻¹ by
      simpa using advantage_doubleShareJoint_reconstruct_of_authorized
        (fun _ => params3) (fun _ => by simpa using h2t3) (fun _ => authCoalition)
        (fun _ => S) 0 hAuth]
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num)]
    push_cast
    norm_num

private abbrev MulJointView (I : Finset (Fin 3)) : Type :=
  ((i : I) → PartyView (fun _ => ZMod 7 × ZMod 7) (fun _ => Unit)
    (dn07MulSchedule (ZMod 7) 3) i) × (Fin 3 → ZMod 7)

-- Above-threshold `dn07MulProtocol` input-2 impossibility under `WithinViewTime`.
example
    (S : (authCoalition → ZMod 7) → ProbComp ((i : authCoalition) →
      PartyView (fun _ => ZMod 7 × ZMod 7) (fun _ => Unit) (dn07MulSchedule (ZMod 7) 3) i)) :
    ¬ WithinViewTime (encFinite (MulJointView authCoalition)) encBool 0 0
          (fun _ => dn07MulInput2ReconstructTest params3 authCoalition 0) ∧
      ¬ Game.IndistinguishableWithin
          (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
            (fun _ => 0) (fun _ => 0))
          (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
            (fun _ => 0) (fun _ => 1))
          (WithinViewTime (encFinite (MulJointView authCoalition)) encBool)
          (fun _ _ => (9 / 10 : ℝ≥0)) ∧
      ¬ (Game.IndistinguishableWithin
          (dn07MulSharedInputOutputSimGame (fun _ => params3) (fun _ => authCoalition) (fun _ => S)
            (fun _ => 0) (fun _ => 0))
          (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
            (fun _ => 0) (fun _ => 0))
          (WithinViewTime (encFinite (MulJointView authCoalition)) encBool)
          (fun _ _ => (2 / 5 : ℝ≥0)) ∧
        Game.IndistinguishableWithin
          (dn07MulSharedInputOutputSimGame (fun _ => params3) (fun _ => authCoalition) (fun _ => S)
            (fun _ => 0) (fun _ => 1))
          (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
            (fun _ => 0) (fun _ => 1))
          (WithinViewTime (encFinite (MulJointView authCoalition)) encBool)
          (fun _ _ => (2 / 5 : ℝ≥0))) := by
  classical
  obtain ⟨c, hc⟩ := withinViewTime_of_finite
    (encFinite (MulJointView authCoalition)) encBool
    (fun _ => dn07MulInput2ReconstructTest params3 authCoalition 0)
    (fun res => decide (Shamir.reconstruct params3 authCoalition (fun i => (res.1 i).input.2) = 0))
    (fun _ _ => rfl)
  let hneRecv : ∀ i : authCoalition,
      Nonempty ((dn07MulSchedule (ZMod 7) 3).Received i.val) := fun i =>
    nonempty_schedule_received (dn07MulSchedule (ZMod 7) 3) i.val fun r hr => by
      simp only [dn07MulSchedule, List.mem_cons, allToAllSchedule, msgSchedule, List.mem_map] at hr
      rcases hr with rfl | ⟨_, _, rfl⟩
      · dsimp only [Round.Received]; exact ⟨fun _ _ => 0⟩
      · dsimp only [Round.Received]; exact ⟨fun _ => 0⟩
  let dummyView : MulJointView authCoalition :=
    (fun i => ⟨(0, 0), (), Classical.choice (hneRecv i)⟩, fun _ => 0)
  have hadv := advantage_dn07MulSharedInputReal_eq_one
    (fun _ => params3) (fun _ => h2t3) (fun _ => authCoalition)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) 0 hAuth (by decide)
  refine ⟨not_withinViewTime_zero_bool (encFinite (MulJointView authCoalition))
      (fun _ => dn07MulInput2ReconstructTest params3 authCoalition 0) dummyView,
    Game.IndistinguishableWithin.not_of_lt 0 c _ (hc 0) ?_,
    Game.IndistinguishableWithin.not_of_agreeing_ideal_lt 0 c _ (hc 0) ?_ ?_⟩
  · rw [hadv]
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  · simp [dn07MulSharedInputOutputSimGame]
  · rw [hadv]
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num

-- Below-threshold (`|I| = 1 ≤ 1`) positive `0`-error simulation by `dn07MulSharedInputSim` and
-- negative `1 - 1/7 = 6/7 > 4/5` separation against any coalition simulator on plaintext `a * b`
-- leakage (`dn07MulPlaintextLeakGame`).
example (a b : ZMod 7)
    (S : (smallCoalition → ZMod 7) → ProbComp ((i : smallCoalition) →
      PartyView (fun _ => ZMod 7 × ZMod 7) (fun _ => Unit) (dn07MulSchedule (ZMod 7) 3) i)) :
    let i₀ : smallCoalition := ⟨0, by decide⟩
    Game.IndistinguishableWithin
        (dn07MulSharedInputRealGame (fun _ => params3) (fun _ => h2t3) (fun _ => smallCoalition)
          (fun _ => a) (fun _ => b))
        (dn07MulSharedInputOutputSimGame (fun _ => params3) (fun _ => smallCoalition)
          (fun _ => dn07MulSharedInputSim params3 h2t3 smallCoalition) (fun _ => a) (fun _ => b))
        (WithinViewTime (encFinite (MulJointView smallCoalition)) encBool)
        (fun _ _ => 0) ∧
      ¬ WithinViewTime (encFinite (MulJointView smallCoalition)) encBool 0 0
          (fun _ => dn07MulPlaintextLeakTest params3 smallCoalition i₀) ∧
      ¬ (∀ a' : ZMod 7, Game.IndistinguishableWithin
          (dn07MulPlaintextLeakGame (fun _ => params3) (fun _ => smallCoalition)
            (fun _ => a') (fun _ => 1))
          (dn07MulSharedInputOutputSimGame (fun _ => params3) (fun _ => smallCoalition)
            (fun _ => S) (fun _ => a') (fun _ => 1))
          (WithinViewTime (encFinite (MulJointView smallCoalition)) encBool)
          (fun _ _ => (4 / 5 : ℝ≥0))) := by
  classical
  let i₀ : smallCoalition := ⟨0, by decide⟩
  obtain ⟨c, hc⟩ := withinViewTime_of_finite
    (encFinite (MulJointView smallCoalition)) encBool
    (fun _ => dn07MulPlaintextLeakTest params3 smallCoalition i₀)
    (fun res => decide ((res.1 i₀).input.1 = Shamir.Polynomial.reconstruct params3.point res.2))
    (fun _ _ => rfl)
  let hneRecv : ∀ i : smallCoalition,
      Nonempty ((dn07MulSchedule (ZMod 7) 3).Received i.val) := fun i =>
    nonempty_schedule_received (dn07MulSchedule (ZMod 7) 3) i.val fun r hr => by
      simp only [dn07MulSchedule, List.mem_cons, allToAllSchedule, msgSchedule, List.mem_map] at hr
      rcases hr with rfl | ⟨_, _, rfl⟩
      · dsimp only [Round.Received]; exact ⟨fun _ _ => 0⟩
      · dsimp only [Round.Received]; exact ⟨fun _ => 0⟩
  let dummyView : MulJointView smallCoalition :=
    (fun i => ⟨(0, 0), (), Classical.choice (hneRecv i)⟩, fun _ => 0)
  refine ⟨dn07MulSharedInput_sim_indistinguishableWithin (fun _ => params3) (fun _ => h2t3)
      (fun _ => smallCoalition) (fun _ => hSmall) (fun _ => a) (fun _ => b) _,
    not_withinViewTime_zero_bool (encFinite (MulJointView smallCoalition))
      (fun _ => dn07MulPlaintextLeakTest params3 smallCoalition i₀) dummyView,
    fun hall => ?_⟩
  obtain ⟨aFam, ha₀⟩ := exists_advantage_dn07MulPlaintextLeak_ge
    (fun _ => params3) (fun _ => smallCoalition) (fun _ => i₀) (fun _ => S) 0 hSmall
  have hle := hall (aFam 0) 0 c (fun _ => dn07MulPlaintextLeakTest params3 smallCoalition i₀) (hc 0)
  have hbound : 1 - (Fintype.card (ZMod 7) : ℝ≥0)⁻¹ ≤ (4 / 5 : ℝ≥0) := by
    refine ha₀.trans ?_
    simpa [dn07MulPlaintextLeakGame, dn07MulSharedInputOutputSimGame] using hle
  rw [ZMod.card 7, ← NNReal.coe_le_coe,
    NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))] at hbound
  push_cast at hbound
  norm_num at hbound

-- Honest-majority violation (`2 * t ≥ m`, `m = 2, t = 1`) failure witness over `ZMod 5`.
example :
    let p := paramsTwoOne (ZMod 5) h2_5
    p.point 0 = 1 ∧ p.point 1 = 2 ∧ ¬ 2 * p.threshold < 2 ∧ (-1 : ZMod 5) = 4 ∧
      ¬ Game.SuccWithin
          (fun _ κ => dn07MulTwoOneFailureGame (F := fun _ => ZMod 5) (fun _ => h2_5) κ)
          positiveSteps (fun _ _ => (9 / 10 : ℝ≥0)) := by
  refine ⟨rfl, rfl, by decide, by decide,
    Game.SuccWithin.not_of_lt 0 1 () positiveSteps_nonvacuous.1 ?_⟩
  rw [succProbability_dn07MulTwoOneFailureGame_eq_one (fun _ => h2_5) 0]
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

end DamgardNielsenConcrete

end CslibFrontierTests.Crypto.MPCArithmetic
