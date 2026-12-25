/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY3.Reshare
public import CslibFrontier.Crypto.Protocols.MPC.DaBit
import CslibFrontier.Foundations.Data.BitString.Sign.Xor
import CslibFrontier.Tactic.UniformRelabel

/-!
# ABY3 Domain Conversions (`A ↔ B ↔ Y`) and Round-Trip Identities

This module formalizes the 3-party Arithmetic (`ZMod (2 ^ k)`), Binary (`BitString k`), and Yao
(`YShare3 k L`) domain conversions of [Mohassel and Rindal][MohasselRindal2018], reusing
`Cslib.Crypto.Protocols.MPC.Replicated3PC` (`RSS3Share`, `reconstruct`, `partyHold`,
`rss3MulLocal`), `Cslib.BitString` (`AddCommGroup` on `BitString k` and `BooleanRing Bool`),
`Cslib.Crypto.Protocols.MPC.bitsToZMod`, and `Cslib.Crypto.Protocols.MPC.ABY3.Reshare`:

1. **Binary-to-Arithmetic (`B2A`):**
   - `b2aLocal`, `b2aShare`, `reconstruct_b2aShare`: full `k`-bit `B2A`, injecting each bit
     `u ⊕ v ↦ u + v - 2 * u * v` (`Cslib.BitString.bitVal_xor`) into `ZMod (2 ^ k)` and combining
     the `k` injections into one resharing.
   - `b2aProtocol`, `b2aProtocol_one_private`: self-contained `noOracleSpec` `B2A` protocol with
     exact `1`-party simulation (`I.card ≤ 1`) on consistent `RSS3Share (BitString k)` inputs.
2. **Ripple-Carry Adder and Arithmetic-to-Binary (`A2B`):**
   - `rippleCarryAux`, `rippleCarry`, `rippleAdd`, `bitsToZMod_rippleAdd`: 1-AND-per-bit
     ripple-carry adder on `BitString k` matching `ZMod (2 ^ k)` addition.
   - `rippleCarryShare`, `rippleAddShare`, `reconstruct_rippleAddShare`, `a2bShare`,
     `reconstruct_a2bShare`: 3-party replicated binary ripple-carry adder and `A2B` conversion
     (using `Replicated3PC.rss3MulLocal` over `BooleanRing Bool` for each binary AND gate).
   - `rippleAdd_carryView_eq_uniform`, `a2b_carryView_eq_uniform`: party `i`'s carry-gate
     transcript and own output-refresh coin `d i`, jointly with the output sharing, are uniform and
     independent of the inputs, via a sequential gate-by-gate carry-transcript bijection composed
     with `reshareEquiv` on `BitString k`. These are not full view statements: the incoming refresh
     coin `d (i + 1)`, which party `i` needs to form its output share, is not part of the tuple.
3. **Yao ↔ Binary (`Y2B`, `B2Y`) and Round-Trips:**
   - `YShare3`, `YShare3.Valid`, `y2bExtract`, `y2bExtract_correct`: zero-communication
     point-and-permute `Y2B` extraction. `y2bExtract` yields a 2-party XOR sharing
     `(perm, color)` of `x` between the garblers `P₀, P₁` (who share `(lbl, perm)`) and the
     evaluator `P₂` (who holds `active`), not a 3-party `RSS3Share (BitString k)`.
   - `b2yPartyIn`, `b2yProtocol`, `b2yProtocol_correct`, `b2yProtocol_fixedLabel_one_private`,
     `b2yProtocol_partyView_eq`, `b2yProtocol_evaluator_uniform`: 3-party information-theoretic
     OT active-label transfer (`0 → 1`, `0 → 2`, `1 → 2`) from shared garbler material
     `(lbl, perm)` held by `P₀` and `P₁` to evaluator `P₂` requiring zero base OTs, with exact
     correctness, fixed-label `1`-party OT simulation privacy, single-party view marginals (`P₀`
     hides `b 2` and `P₁` hides `b 0` even for fixed `(lbl, perm)`), and evaluator joint
     view-and-output uniformity under uniform shared `(lbl, perm)` (hiding `reconstruct b`).
   - `roundtrip_A_B_A`, `roundtrip_B_A_B`, `roundtrip_B_Y_B`: algebraic `A → B → A`,
     `B → A → B`, and `B → Y → B` round-trip identities (`Y → B → Y` is omitted because
     `y2bExtract` produces a 2-party XOR pair rather than an `RSS3Share`).

## Scope

* Standalone formalization motivated by [MohasselRindal2018] rather than tied to numbered theorem
  statements in that paper.
* `b2aProtocol_one_private` and `b2yProtocol_fixedLabel_one_private` prove exact
  information-theoretic 1-party simulation in `noOracleWorld` on consistent replicated inputs
  (`fun i => partyHold b i` and `b2yPartyIn b lbl perm`), with `noncomputable` simulators (no PPT
  efficiency certificate, `#5293`). Because `b2yIdealOut` deterministically delivers
  `(lbl j (reconstruct b j), perm j + reconstruct b j)` for fixed `(lbl, perm)` held by garblers
  `P₀, P₁`, hiding `reconstruct b` from evaluator `P₂` requires uniform shared `(lbl, perm)`
  (`b2yProtocol_evaluator_uniform`).
* `rippleAdd_carryView_eq_uniform` and `a2b_carryView_eq_uniform` are distributional statements
  over uniform carry/refresh/mask coins rather than `Protocol` simulations, and they omit party
  `i`'s incoming output-refresh coin `d (i + 1)` from the view tuple.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY3.zmodToBits`: little-endian `ZMod (2 ^ k) → BitString k`
  conversion inverse to `MPC.bitsToZMod`.
* `Cslib.Crypto.Protocols.MPC.ABY3.b2aLocal`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2aShare`, `Cslib.Crypto.Protocols.MPC.ABY3.b2aSchedule`,
  `Cslib.Crypto.Protocols.MPC.ABY3.B2ACoins`, `Cslib.Crypto.Protocols.MPC.ABY3.b2aProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2aSimView`: 3PC `B2A` conversion and protocol.
* `Cslib.Crypto.Protocols.MPC.ABY3.rippleCarryAux`,
  `Cslib.Crypto.Protocols.MPC.ABY3.rippleCarry`, `Cslib.Crypto.Protocols.MPC.ABY3.rippleAdd`,
  `Cslib.Crypto.Protocols.MPC.ABY3.rippleCarryShare`,
  `Cslib.Crypto.Protocols.MPC.ABY3.rippleAddShare`,
  `Cslib.Crypto.Protocols.MPC.ABY3.a2bShare`,
  `Cslib.Crypto.Protocols.MPC.ABY3.rippleCarryView`: 3PC binary ripple-carry adder and `A2B`.
* `Cslib.Crypto.Protocols.MPC.ABY3.YShare3`, `Cslib.Crypto.Protocols.MPC.ABY3.YShare3.Valid`,
  `Cslib.Crypto.Protocols.MPC.ABY3.y2bExtract`: 3-party Yao wire-label sharing and
  zero-communication `Y2B` extraction.
* `Cslib.Crypto.Protocols.MPC.ABY3.b2ySchedule`, `Cslib.Crypto.Protocols.MPC.ABY3.B2YIn`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yPartyIn`,
  `Cslib.Crypto.Protocols.MPC.ABY3.B2YCoins`, `Cslib.Crypto.Protocols.MPC.ABY3.B2YOut`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yProtocol`, `Cslib.Crypto.Protocols.MPC.ABY3.b2yIdealOut`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2ySimView`: 3-party IT-OT `B2Y` active-label transfer protocol.

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY3.bitsToZMod_zmodToBits`,
  `Cslib.Crypto.Protocols.MPC.ABY3.zmodToBits_bitsToZMod`: binary-arithmetic bridge identities.
* `Cslib.Crypto.Protocols.MPC.ABY3.reconstruct_b2aShare`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2aProtocol_one_private`: `B2A` correctness and 1-privacy.
* `Cslib.Crypto.Protocols.MPC.ABY3.bitsToZMod_rippleAdd`,
  `Cslib.Crypto.Protocols.MPC.ABY3.rippleCarryShare_zero`,
  `Cslib.Crypto.Protocols.MPC.ABY3.rippleCarryShare_succ`,
  `Cslib.Crypto.Protocols.MPC.ABY3.reconstruct_rippleAddShare`,
  `Cslib.Crypto.Protocols.MPC.ABY3.reconstruct_a2bShare`,
  `Cslib.Crypto.Protocols.MPC.ABY3.rippleAdd_carryView_eq_uniform`,
  `Cslib.Crypto.Protocols.MPC.ABY3.a2b_carryView_eq_uniform`: `A2B` correctness, `rippleCarryShare`
  recurrence specification, and uniformity of the carry-gate transcript jointly with the output
  sharing.
* `Cslib.Crypto.Protocols.MPC.ABY3.y2bExtract_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yProtocol_fixedLabel_one_private`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yProtocol_partyView_eq`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yProtocol_evaluator_uniform`: `Y2B` correctness, `B2Y`
  active-label correctness, fixed-label 1-party OT simulation privacy, single-party view marginals,
  and evaluator view-and-output uniformity under uniform shared garbler randomness.
* `Cslib.Crypto.Protocols.MPC.ABY3.roundtrip_A_B_A`,
  `Cslib.Crypto.Protocols.MPC.ABY3.roundtrip_B_A_B`,
  `Cslib.Crypto.Protocols.MPC.ABY3.roundtrip_B_Y_B`: `A → B → A`, `B → A → B`, and `B → Y → B`
  round-trips (`Y → B → Y` is omitted).

## References

* [P. Mohassel, P. Rindal, *ABY3: A Mixed Protocol Framework for Machine
  Learning*][MohasselRindal2018].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY3

open Cslib Cslib.BitString Cslib.Probability Cslib.ProbComp Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Replicated3PC

/-! ### 1. Binary ↔ `ZMod (2 ^ k)` Bridge and `B2A` Conversion -/

/-- Extract the `k`-bit little-endian binary representation of `x : ZMod (2 ^ k)`. -/
@[expose] def zmodToBits {k : ℕ} (x : ZMod (2 ^ k)) : BitString k :=
  (BitString.equivFin k).symm ⟨x.val, x.val_lt⟩

/-- Converting `x : ZMod (2 ^ k)` to `BitString k` and back via `MPC.bitsToZMod` recovers `x`. -/
@[simp] theorem bitsToZMod_zmodToBits {k : ℕ} (x : ZMod (2 ^ k)) :
    bitsToZMod (2 ^ k) (zmodToBits x) = x := by
  simp only [bitsToZMod, zmodToBits, Equiv.apply_symm_apply, Fin.val_mk, ZMod.natCast_zmod_val]

/-- Converting `bits : BitString k` to `ZMod (2 ^ k)` and back via `zmodToBits` recovers `bits`. -/
@[simp] theorem zmodToBits_bitsToZMod {k : ℕ} (bits : BitString k) :
    zmodToBits (bitsToZMod (2 ^ k) bits) = bits := by
  apply (BitString.equivFin k).injective
  ext
  simp only [zmodToBits, bitsToZMod, Equiv.apply_symm_apply, Fin.val_mk,
    ZMod.val_natCast_of_lt (BitString.equivFin k bits).isLt]

/-- Local additive share for `k`-bit `B2A` given `P₀`'s masks `m` (or `P₁`'s `u - m`). -/
@[expose] def b2aLocal (k : ℕ) (i : Fin 3) (vb : BitString k × BitString k)
    (mask : Fin k → ZMod (2 ^ k)) : ZMod (2 ^ k) :=
  match i with
  | 0 => ∑ j : Fin k, (2 : ZMod (2 ^ k)) ^ j.val *
      bitVal (ZMod (2 ^ k)) (vb.fst j + vb.snd j)
  | 1 => ∑ j : Fin k, (2 : ZMod (2 ^ k)) ^ j.val *
      (bitVal (ZMod (2 ^ k)) (vb.snd j) - 2 * mask j * bitVal (ZMod (2 ^ k)) (vb.snd j))
  | 2 => ∑ j : Fin k, (2 : ZMod (2 ^ k)) ^ j.val *
      (-2 * mask j * bitVal (ZMod (2 ^ k)) (vb.fst j))

/-- Full `k`-bit ABY3 `B2A` output sharing combining `k` bit injections into one resharing `α`. -/
@[expose] def b2aShare (k : ℕ) (b : RSS3Share (BitString k)) (m : Fin k → ZMod (2 ^ k))
    (α : RSS3Share (ZMod (2 ^ k))) : RSS3Share (ZMod (2 ^ k)) :=
  fun i => match i with
  | 0 => b2aLocal k 0 (partyHold b 0) m + α 0
  | 1 =>
    b2aLocal k 1 (partyHold b 1) (fun j => bitVal (ZMod (2 ^ k)) (b 0 j + b 1 j) - m j) + α 1
  | 2 => b2aLocal k 2 (partyHold b 2) m + α 2

/-- **ABY3 `k`-Bit `B2A` Correctness:** when `reconstruct α = 0`, `b2aShare` reconstructs to
`bitsToZMod (2 ^ k) (reconstruct b)`. -/
theorem reconstruct_b2aShare (k : ℕ) (b : RSS3Share (BitString k)) (m : Fin k → ZMod (2 ^ k))
    (α : RSS3Share (ZMod (2 ^ k))) (hα : reconstruct α = 0) :
    reconstruct (b2aShare k b m α) = bitsToZMod (2 ^ k) (reconstruct b) := by
  have h1 : b2aLocal k 0 (partyHold b 0) m +
      b2aLocal k 1 (partyHold b 1) (fun j => bitVal (ZMod (2 ^ k)) (b 0 j + b 1 j) - m j) +
      b2aLocal k 2 (partyHold b 2) m = bitsToZMod (2 ^ k) (reconstruct b) := by
    rw [bitsToZMod_eq_sum]
    simp only [b2aLocal, partyHold, Fin.reduceAdd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (((reconstruct b) j).toNat : ZMod (2 ^ k)) = bitVal (ZMod (2 ^ k)) ((reconstruct b) j)
        by cases (reconstruct b) j <;> simp [bitVal],
      show (reconstruct b) j = ((b 0 j + b 1 j) ^^ b 2 j) from rfl, bitVal_xor]
    ring
  rw [show reconstruct (b2aShare k b m α) = (b2aLocal k 0 (partyHold b 0) m +
      b2aLocal k 1 (partyHold b 1) (fun j => bitVal (ZMod (2 ^ k)) (b 0 j + b 1 j) - m j) +
      b2aLocal k 2 (partyHold b 2) m) + reconstruct α by
    simp only [reconstruct, b2aShare]
    ring, h1, hα, add_zero]

/-- Schedule for `b2aProtocol`: `P₀` sends masked `u` shares to `P₁, P₂`, then reshares. -/
@[expose] def b2aSchedule (k : ℕ) : Schedule 3 noOracleSpec :=
  .message 0 1 (Fin k → ZMod (2 ^ k)) :: .message 0 2 (Fin k → ZMod (2 ^ k)) ::
    reshareSchedule (ZMod (2 ^ k))

/-- Coin type for `b2aProtocol`: `P₀` draws `(m, c₀)`, while `P₁, P₂` draw `c₁, c₂`. -/
abbrev B2ACoins (k : ℕ) : Fin 3 → Type
  | 0 => (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)
  | 1 => ZMod (2 ^ k)
  | 2 => ZMod (2 ^ k)

/-- Self-contained 3PC `noOracleSpec` protocol for `k`-bit `B2A`. -/
@[expose] noncomputable def b2aProtocol (k : ℕ) :
    Protocol 3 noOracleSpec (b2aSchedule k) (fun _ => BitString k × BitString k)
      (B2ACoins k) (fun _ => ZMod (2 ^ k) × ZMod (2 ^ k)) where
  sampleCoins
    | 0 => ProbComp.uniform ((Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k))
    | 1 => ProbComp.uniform (ZMod (2 ^ k))
    | 2 => ProbComp.uniform (ZMod (2 ^ k))
  steps :=
    .message (sender := 0) (receiver := 1)
      (fun (vb, (m, _)) j => bitVal (ZMod (2 ^ k)) (vb.fst j + vb.snd j) - m j) <|
    .message (sender := 0) (receiver := 2) (fun ((_, (m, _)), _) => m) <|
    .message (sender := 0) (receiver := 2) (fun (((_, (_, c0)), _), _) => c0) <|
    .message (sender := 1) (receiver := 0) (fun ((((_, c1), _), _), _) => c1) <|
    .message (sender := 2) (receiver := 1) (fun (((((_, c2), _), _), _), _) => c2) <|
    .message (sender := 0) (receiver := 2)
      (fun ((((((vb, (m, c0)), _), _), _), r1), _) => b2aLocal k 0 vb m + c0 - r1 rfl) <|
    .message (sender := 1) (receiver := 0)
      (fun (((((((vb, c1), s1), _), _), _), r2), _) =>
        b2aLocal k 1 vb (s1 rfl) + c1 - r2 rfl) <|
    .message (sender := 2) (receiver := 1)
      (fun ((((((((vb, c2), _), m2), r0), _), _), _), _) =>
        b2aLocal k 2 vb (m2 rfl) + c2 - r0 rfl) <|
    .done fun i st => match i, st with
      | 0, (((((((((vb, (m, c0)), _), _), _), r1), _), _), z1), _) =>
        (b2aLocal k 0 vb m + c0 - r1 rfl, z1 rfl)
      | 1, (((((((((vb, c1), s1), _), _), _), r2), _), _), z2) =>
        (b2aLocal k 1 vb (s1 rfl) + c1 - r2 rfl, z2 rfl)
      | 2, (((((((((vb, c2), _), m2), r0), _), _), z0), _), _) =>
        (b2aLocal k 2 vb (m2 rfl) + c2 - r0 rfl, z0 rfl)

/-- 1-party simulator view for `b2aProtocol`. -/
@[expose] def b2aSimView (k : ℕ) (i : Fin 3) (xi : BitString k × BitString k)
    (yi : ZMod (2 ^ k) × ZMod (2 ^ k)) (s : (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)) :
    PartyView (fun _ => BitString k × BitString k) (B2ACoins k) (b2aSchedule k) i :=
  match i with
  | 0 => ⟨xi, s, ((fun h => nomatch h), (fun h => nomatch h),
      reshareRecv 0 (b2aLocal k 0 xi s.fst + s.snd - yi.fst) yi.snd)⟩
  | 1 => ⟨xi, s.snd, ((fun _ => s.fst), (fun h => nomatch h),
      reshareRecv 1 (b2aLocal k 1 xi s.fst + s.snd - yi.fst) yi.snd)⟩
  | 2 => ⟨xi, s.snd, ((fun h => nomatch h), (fun _ => s.fst),
      reshareRecv 2 (b2aLocal k 2 xi s.fst + s.snd - yi.fst) yi.snd)⟩

private def b2aCoinsEquiv (k : ℕ) (b : RSS3Share (BitString k)) (i : Fin 3) :
    ((j : Fin 3) → B2ACoins k j) ≃
      (ZMod (2 ^ k) × ZMod (2 ^ k)) × ((Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)) :=
  let uVec : Fin k → ZMod (2 ^ k) := fun j => bitVal (ZMod (2 ^ k)) (b 0 j + b 1 j)
  let locOf (m : Fin k → ZMod (2 ^ k)) : Fin 3 → ZMod (2 ^ k)
    | 0 => b2aLocal k 0 (partyHold b 0) m
    | 1 => b2aLocal k 1 (partyHold b 1) (fun l => uVec l - m l)
    | 2 => b2aLocal k 2 (partyHold b 2) m
  let maskEq : (Fin k → ZMod (2 ^ k)) ≃ (Fin k → ZMod (2 ^ k)) := match i with
    | 0 => Equiv.refl _
    | 1 => Equiv.subLeft uVec
    | 2 => Equiv.refl _
  let splitEq : ((j : Fin 3) → B2ACoins k j) ≃
      (Fin k → ZMod (2 ^ k)) × (Fin 3 → ZMod (2 ^ k)) :=
    { toFun := fun r => ((r 0).fst, fun j => match j with | 0 => (r 0).snd | 1 => r 1 | 2 => r 2)
      invFun := fun p j => match j with | 0 => (p.fst, p.snd 0) | 1 => p.snd 1 | 2 => p.snd 2
      left_inv := fun r => by ext j; fin_cases j <;> rfl
      right_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ext j; fin_cases j <;> rfl) }
  splitEq.trans
    { toFun := fun ⟨m, c⟩ => let e := reshareEquiv (locOf m) i c; (e.fst, (maskEq m, e.snd))
      invFun := fun ⟨z, s⟩ =>
        let m := maskEq.symm s.fst; (m, (reshareEquiv (locOf m) i).symm (z, s.snd))
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp }

private theorem b2aCoinsEquiv_apply (k : ℕ) (b : RSS3Share (BitString k)) (i : Fin 3)
    (r : (j : Fin 3) → B2ACoins k j) :
    let uVec : Fin k → ZMod (2 ^ k) := fun j => bitVal (ZMod (2 ^ k)) (b 0 j + b 1 j)
    let loc0 := b2aLocal k 0 (partyHold b 0) (r 0).fst
    let loc1 := b2aLocal k 1 (partyHold b 1) (fun l => uVec l - (r 0).fst l)
    b2aCoinsEquiv k b i r =
      ((loc0 + (r 0).snd - r 1, loc1 + r 1 - r 2),
        (match i with | 0 => (r 0).fst | 1 => fun l => uVec l - (r 0).fst l | 2 => (r 0).fst,
         match i with | 0 => (r 0).snd | 1 => r 1 | 2 => r 2)) := by
  fin_cases i <;> rfl

/-- **ABY3 `B2A` 1-Privacy:** on every consistent `RSS3Share (BitString k)` sharing `b`,
`b2aProtocol k` is perfectly 1-private (`I.card ≤ 1`) in `noOracleWorld`. -/
theorem b2aProtocol_one_private (k : ℕ) (b : RSS3Share (BitString k))
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) :
    let inp : Fin 3 → BitString k × BitString k := fun i => partyHold b i
    ProbComp.eval (idealJoint
      (rss3ViewFunctionality fun x : Fin 3 → BitString k × BitString k =>
        bitsToZMod (2 ^ k) (reconstruct fun j => (x j).fst))
      I (singlePartySim (fun _ => (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)) (b2aSimView k) I) inp) =
    (b2aProtocol k).realJoint noOracleWorld I inp := by
  intro inp
  let _ : ∀ j, Fintype (B2ACoins k j) := fun j =>
    match j with | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance
  let _ : ∀ j, Nonempty (B2ACoins k j) := fun j =>
    match j with | 0 => ⟨(0, 0)⟩ | 1 => ⟨0⟩ | 2 => ⟨0⟩
  rw [eval_idealJoint_rss3ViewFunctionality]
  have hls : ∀ m, b2aLocal k 0 (partyHold b 0) m +
      b2aLocal k 1 (partyHold b 1) (fun l => bitVal (ZMod (2 ^ k)) (b 0 l + b 1 l) - m l) +
      b2aLocal k 2 (partyHold b 2) m = bitsToZMod (2 ^ k) (reconstruct b) := fun m => by
    simpa only [reconstruct, b2aShare, Pi.zero_apply, add_zero] using
      reconstruct_b2aShare k b m 0 (by simp)
  refine idealJoint_eq_realJoint_of_equiv (b2aProtocol k) (fun j => by fin_cases j <;> rfl)
    (fun y p j => partyHold (shareOfPair (bitsToZMod (2 ^ k) (reconstruct fun l => (y l).fst)) p) j)
    (fun _ => (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)) (b2aSimView k) (fun i =>
      ⟨b2aCoinsEquiv k b i, fun r => ⟨?_, ?_⟩⟩) I hI
  · ext j
    · fin_cases j <;> simp [protocolOutDet, Protocol.outputOfView, protocolViewDet,
        b2aProtocol, stepsExecDet, Steps.outputAt, b2aCoinsEquiv_apply, partyHold, shareOfPair,
        inp, ← hls (r 0).fst]
      abel
    · fin_cases j <;> simp [protocolOutDet, Protocol.outputOfView, protocolViewDet,
        b2aProtocol, stepsExecDet, Steps.outputAt, b2aCoinsEquiv_apply, partyHold, shareOfPair,
        inp, ← hls (r 0).fst]
      abel
  · fin_cases i
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) (reshareRecv_ext 0
          (by simp [protocolViewDet, b2aProtocol, stepsExecDet, b2aSimView, reshareRecv,
            b2aCoinsEquiv_apply, partyHold, shareOfPair, inp])
          (by simp [protocolViewDet, b2aProtocol, stepsExecDet, b2aSimView, reshareRecv,
            b2aCoinsEquiv_apply, partyHold, shareOfPair, inp])))
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun _ => by
          funext j
          simp [protocolViewDet, b2aProtocol, stepsExecDet, b2aSimView, b2aCoinsEquiv_apply,
            partyHold, inp]) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) (reshareRecv_ext 1
          (by simp [protocolViewDet, b2aProtocol, stepsExecDet, b2aSimView, reshareRecv,
            b2aCoinsEquiv_apply, partyHold, shareOfPair, inp])
          (by
            simp [protocolViewDet, b2aProtocol, stepsExecDet, b2aSimView, reshareRecv,
              b2aCoinsEquiv_apply, partyHold, shareOfPair, inp, ← hls (r 0).fst]
            abel)))
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun _ => rfl) (reshareRecv_ext 2
          (by
            simp [protocolViewDet, b2aProtocol, stepsExecDet, b2aSimView, reshareRecv,
              b2aCoinsEquiv_apply, partyHold, shareOfPair, inp, ← hls (r 0).fst]
            abel)
          (by simp [protocolViewDet, b2aProtocol, stepsExecDet, b2aSimView, reshareRecv,
            b2aCoinsEquiv_apply, partyHold, shareOfPair, inp])))

/-! ### 2. 3PC RSS Ripple-Carry Adder and `A2B` Conversion -/

/-- Recursive carry sequence of a 1-AND-per-bit ripple-carry adder on bit streams `a, b`. -/
@[expose] def rippleCarryAux (a b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    let c := rippleCarryAux a b n
    (a n + c) * (b n + c) + c

/-- `n`-th carry bit of the `k`-bit ripple-carry adder on `a, b : BitString k`. -/
@[expose] def rippleCarry {k : ℕ} (a b : BitString k) (n : ℕ) : Bool :=
  rippleCarryAux (fun i => if h : i < k then a ⟨i, h⟩ else false)
    (fun i => if h : i < k then b ⟨i, h⟩ else false) n

/-- `k`-bit ripple-carry addition on `BitString k`. -/
@[expose] def rippleAdd {k : ℕ} (a b : BitString k) : BitString k :=
  fun j => a j + b j + rippleCarry a b j.val

private theorem rippleAdd_nat_aux (a b : ℕ → Bool) (n : ℕ) :
    (∑ j ∈ Finset.range n, (a j + b j + rippleCarryAux a b j).toNat * 2 ^ j) +
      (rippleCarryAux a b n).toNat * 2 ^ n =
    (∑ j ∈ Finset.range n, (a j).toNat * 2 ^ j) +
      (∑ j ∈ Finset.range n, (b j).toNat * 2 ^ j) := by
  induction n with
  | zero => simp [rippleCarryAux]
  | succ n ih =>
    simp only [Finset.sum_range_succ, rippleCarryAux]
    have hstep :
        (a n + b n + rippleCarryAux a b n).toNat * 2 ^ n +
          (((a n + rippleCarryAux a b n) * (b n + rippleCarryAux a b n) +
            rippleCarryAux a b n).toNat * 2 ^ (n + 1)) =
        (a n).toNat * 2 ^ n + (b n).toNat * 2 ^ n + (rippleCarryAux a b n).toNat * 2 ^ n := by
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      have hbit : ∀ x y c : Bool,
          (x + y + c).toNat + 2 * ((x + c) * (y + c) + c).toNat = x.toNat + y.toNat + c.toNat := by
        decide
      have hb := hbit (a n) (b n) (rippleCarryAux a b n)
      have hmul := congrArg (· * 2 ^ n) hb
      rw [hpow]
      linarith
    omega

/-- Ripple-carry addition on `BitString k` agrees with addition in `ZMod (2 ^ k)`. -/
theorem bitsToZMod_rippleAdd {k : ℕ} (a b : BitString k) :
    bitsToZMod (2 ^ k) (rippleAdd a b) = bitsToZMod (2 ^ k) a + bitsToZMod (2 ^ k) b := by
  let af : ℕ → Bool := fun i => if h : i < k then a ⟨i, h⟩ else false
  let bf : ℕ → Bool := fun i => if h : i < k then b ⟨i, h⟩ else false
  have hnat := rippleAdd_nat_aux af bf k
  have hbij : ∀ (g : ℕ → ℕ) (f : Fin k → ℕ), (∀ j : Fin k, g j.val = f j) →
      (∑ j ∈ Finset.range k, g j) = ∑ j : Fin k, f j := fun g f hgf =>
    (Finset.sum_bij (fun (j : Fin k) _ => j.val) (fun j _ => Finset.mem_range.mpr j.isLt)
      (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _,
        rfl⟩) (fun j _ => (hgf j).symm)).symm
  rw [hbij _ (fun j => (rippleAdd a b j).toNat * 2 ^ j.val)
      (fun j => by simp [j.isLt, rippleAdd, rippleCarry, af, bf]),
    hbij _ (fun j => (a j).toNat * 2 ^ j.val) (fun j => by simp [j.isLt, af]),
    hbij _ (fun j => (b j).toNat * 2 ^ j.val) (fun j => by simp [j.isLt, bf])] at hnat
  have hcast := congrArg (Nat.cast (R := ZMod (2 ^ k))) hnat
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
  rw [show ((rippleCarryAux af bf k).toNat : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ k = 0 by
    cases rippleCarryAux af bf k
    · simp
    · simp only [Bool.toNat_true, Nat.cast_one, one_mul]
      exact_mod_cast (ZMod.natCast_self (2 ^ k)), add_zero] at hcast
  simpa only [bitsToZMod_eq_sum] using hcast

/-- 3PC RSS carry sharing sequence of `rippleAddShare` using carry zero-sharings `α` and
`Replicated3PC.rss3MulLocalOfHold` over `BooleanRing Bool`, motivated by the ripple-carry adder of
([MohasselRindal2018], Section 5.3). For `n ≤ k`, runs one `Fin.foldl` pass of `n` steps
materializing the three party carry bits as a strict `Bool × Bool × Bool` triple to eliminate
recursive recomputation of carry components within a single call; for `k < n`, returns `0`
immediately. Because `A`, `B`, and `α` are arbitrary Lean functions, the fold step count does not
bound the cost of evaluating those arguments, and `rippleAddShare` calls `rippleCarryShare`
independently at each requested bit, so reading the full output still traverses multiple
prefixes. -/
@[expose] def rippleCarryShare {k : ℕ} (A B : RSS3Share (BitString k))
    (α : Fin k → RSS3Share Bool) (n : ℕ) : RSS3Share Bool :=
  if hn : n ≤ k then
    let (c0, c1, c2) : Bool × Bool × Bool :=
      Fin.foldl n (fun (c0, c1, c2) i =>
        let j : Fin k := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
        let u0 := A 0 j + c0
        let u1 := A 1 j + c1
        let u2 := A 2 j + c2
        let v0 := B 0 j + c0
        let v1 := B 1 j + c1
        let v2 := B 2 j + c2
        let αj := α j
        (rss3MulLocalOfHold (u0, u1) (v0, v1) (αj 0) + c0,
         rss3MulLocalOfHold (u1, u2) (v1, v2) (αj 1) + c1,
         rss3MulLocalOfHold (u2, u0) (v2, v0) (αj 2) + c2))
        (false, false, false)
    fun | 0 => c0 | 1 => c1 | 2 => c2
  else 0

/-- Initial 3PC RSS carry sharing at bit `0` is `0`. -/
@[simp] theorem rippleCarryShare_zero {k : ℕ} (A B : RSS3Share (BitString k))
    (α : Fin k → RSS3Share Bool) :
    rippleCarryShare A B α 0 = 0 := by
  ext p
  simp only [rippleCarryShare, Nat.zero_le, ↓reduceDIte, Fin.foldl_zero]
  fin_cases p <;> rfl

/-- Step recurrence for `rippleCarryShare`: for `n < k`, advances the 3-party carry sharing via
`Replicated3PC.rss3MulLocal` over `BooleanRing Bool`; for `k ≤ n`, returns `0`. -/
theorem rippleCarryShare_succ {k : ℕ} (A B : RSS3Share (BitString k))
    (α : Fin k → RSS3Share Bool) (n : ℕ) :
    rippleCarryShare A B α (n + 1) =
      if h : n < k then
        let c := rippleCarryShare A B α n
        let j : Fin k := ⟨n, h⟩
        rss3MulLocal (fun p => A p j + c p) (fun p => B p j + c p) (α j) + c
      else 0 := by
  by_cases h : n < k
  · have hn1 : n + 1 ≤ k := h
    have hn : n ≤ k := Nat.le_of_lt h
    ext p
    simp only [rippleCarryShare, hn1, hn, h, ↓reduceDIte, Fin.foldl_succ_last, Fin.val_last,
      Fin.val_castSucc]
    fin_cases p <;> rfl
  · have hn1 : ¬ n + 1 ≤ k := h
    simp only [rippleCarryShare, hn1, h, ↓reduceDIte]

/-- `k`-bit 3PC RSS ripple-carry adder output sharing with carry zero-sharings `α` and output
refresh zero-sharing `β`. -/
@[expose] def rippleAddShare {k : ℕ} (A B : RSS3Share (BitString k))
    (α : Fin k → RSS3Share Bool) (β : RSS3Share (BitString k)) : RSS3Share (BitString k) :=
  fun i j => A i j + B i j + rippleCarryShare A B α j.val i + β i j

private theorem reconstruct_rippleCarryShare {k : ℕ} (A B : RSS3Share (BitString k))
    (α : Fin k → RSS3Share Bool) (hα : ∀ j, reconstruct (α j) = false) :
    ∀ n ≤ k, reconstruct (rippleCarryShare A B α n) =
      rippleCarry (reconstruct A) (reconstruct B) n
  | 0, _ => congrArg reconstruct (rippleCarryShare_zero A B α)
  | n + 1, hn => by
    have hlt : n < k := by omega
    have ih := reconstruct_rippleCarryShare A B α hα n (by omega)
    simp only [rippleCarryShare_succ, hlt, ↓reduceDIte, rippleCarry, rippleCarryAux,
      reconstruct_add]
    rw [reconstruct_rss3MulLocal (hα ⟨n, hlt⟩),
      show reconstruct (fun p => A p ⟨n, hlt⟩ + rippleCarryShare A B α n p) =
          reconstruct A ⟨n, hlt⟩ + reconstruct (rippleCarryShare A B α n) from
        reconstruct_add (fun p => A p ⟨n, hlt⟩) (rippleCarryShare A B α n),
      show reconstruct (fun p => B p ⟨n, hlt⟩ + rippleCarryShare A B α n p) =
          reconstruct B ⟨n, hlt⟩ + reconstruct (rippleCarryShare A B α n) from
        reconstruct_add (fun p => B p ⟨n, hlt⟩) (rippleCarryShare A B α n),
      ih]
    rfl

/-- **3PC RSS Ripple-Carry Adder Correctness:** when all carry and output refresh masks sum to `0`,
`rippleAddShare` reconstructs to `rippleAdd (reconstruct A) (reconstruct B)`. -/
theorem reconstruct_rippleAddShare {k : ℕ} (A B : RSS3Share (BitString k))
    (α : Fin k → RSS3Share Bool) (β : RSS3Share (BitString k))
    (hα : ∀ j, reconstruct (α j) = false) (hβ : reconstruct β = 0) :
    reconstruct (rippleAddShare A B α β) = rippleAdd (reconstruct A) (reconstruct B) := by
  ext j
  have hβj : β 0 j + β 1 j + β 2 j = false := congrFun hβ j
  have hcar := reconstruct_rippleCarryShare A B α hα j.val (le_of_lt j.isLt)
  change (A 0 j + B 0 j + rippleCarryShare A B α j.val 0 + β 0 j) +
      (A 1 j + B 1 j + rippleCarryShare A B α j.val 1 + β 1 j) +
      (A 2 j + B 2 j + rippleCarryShare A B α j.val 2 + β 2 j) =
    (A 0 j + A 1 j + A 2 j) + (B 0 j + B 1 j + B 2 j) +
      rippleCarry (reconstruct A) (reconstruct B) j.val
  rw [← hcar]
  change _ = (A 0 j + A 1 j + A 2 j) + (B 0 j + B 1 j + B 2 j) +
    (rippleCarryShare A B α j.val 0 + rippleCarryShare A B α j.val 1 +
      rippleCarryShare A B α j.val 2)
  calc
    _ = ((A 0 j + A 1 j + A 2 j) + (B 0 j + B 1 j + B 2 j) +
          (rippleCarryShare A B α j.val 0 + rippleCarryShare A B α j.val 1 +
            rippleCarryShare A B α j.val 2)) + (β 0 j + β 1 j + β 2 j) := by abel
    _ = _ := by rw [hβj]; exact add_zero _

/-- ABY3 `A2B` sharing: splits `x = (x 0 + x 1) + x 2` into two `RSS3Share (BitString k)` sharings
and evaluates `rippleAddShare`. -/
@[expose] def a2bShare {k : ℕ} (x : RSS3Share (ZMod (2 ^ k))) (m : BitString k)
    (α : Fin k → RSS3Share Bool) (β : RSS3Share (BitString k)) : RSS3Share (BitString k) :=
  rippleAddShare
    (fun i => match i with | 0 => m | 1 => zmodToBits (x 0 + x 1) + m | 2 => 0)
    (fun i => match i with | 0 => 0 | 1 => 0 | 2 => zmodToBits (x 2)) α β

/-- **ABY3 `A2B` Correctness:** `a2bShare` produces an `RSS3Share (BitString k)` sharing of
`zmodToBits (reconstruct x)`. -/
theorem reconstruct_a2bShare {k : ℕ} (x : RSS3Share (ZMod (2 ^ k))) (m : BitString k)
    (α : Fin k → RSS3Share Bool) (β : RSS3Share (BitString k))
    (hα : ∀ j, reconstruct (α j) = false) (hβ : reconstruct β = 0) :
    reconstruct (a2bShare x m α β) = zmodToBits (reconstruct x) := by
  let A : RSS3Share (BitString k) :=
    fun i => match i with | 0 => m | 1 => zmodToBits (x 0 + x 1) + m | 2 => 0
  let B : RSS3Share (BitString k) :=
    fun i => match i with | 0 => 0 | 1 => 0 | 2 => zmodToBits (x 2)
  have hA : reconstruct A = zmodToBits (x 0 + x 1) := by
    simp only [reconstruct, A, add_zero, add_comm m, BitString.add_cancel_right]
  have hB : reconstruct B = zmodToBits (x 2) := by
    simp only [reconstruct, B, zero_add]
  rw [a2bShare, reconstruct_rippleAddShare A B α β hα hβ, hA, hB,
    ← zmodToBits_bitsToZMod (rippleAdd _ _), bitsToZMod_rippleAdd,
    bitsToZMod_zmodToBits, bitsToZMod_zmodToBits, reconstruct]

/-- Party `i`'s `k`-gate carry transcript `(c i j, c (i + 1) j, w (i + 1))` in `rippleAddShare`. -/
@[expose] def rippleCarryView {k : ℕ} (A B : RSS3Share (BitString k)) (i : Fin 3)
    (c : Fin 3 → BitString k) (j : Fin k) : Bool × Bool × Bool :=
  let α : Fin k → RSS3Share Bool := fun l p => c p l + c (p + 1) l
  let car := rippleCarryShare A B α j.val
  let w := rss3MulLocal (fun p => A p j + car p) (fun p => B p j + car p) (α j)
  (c i j, c (i + 1) j, w (i + 1))

private def rippleCarryInvAux {k : ℕ} (A B : RSS3Share (BitString k)) (i : Fin 3)
    (t : Fin k → Bool × Bool × Bool) : (n : ℕ) → (Fin 3 → BitString k) × RSS3Share Bool
  | 0 => (0, 0)
  | n + 1 =>
    let prev := rippleCarryInvAux A B i t n
    if h : n < k then
      let j : Fin k := ⟨n, h⟩
      let car := prev.snd
      let locNext := rss3MulLocalOfHold
        (A (i + 1) j + car (i + 1), A (i + 2) j + car (i + 2))
        (B (i + 1) j + car (i + 1), B (i + 2) j + car (i + 2)) 0
      let cNew : Fin 3 → BitString k := fun p l =>
        if l = j then
          if p = i then (t j).fst
          else if p = i + 1 then (t j).snd.fst
          else (t j).snd.snd + locNext + (t j).snd.fst
        else prev.fst p l
      let w := rss3MulLocal (fun p => A p j + car p) (fun p => B p j + car p)
        (fun p => cNew p j + cNew (p + 1) j)
      (cNew, w + car)
    else prev

private theorem rippleCarryShare_congr {k : ℕ} (A B : RSS3Share (BitString k))
    (α₁ α₂ : Fin k → RSS3Share Bool) (n : ℕ) (h : ∀ j : Fin k, j.val < n → α₁ j = α₂ j) :
    rippleCarryShare A B α₁ n = rippleCarryShare A B α₂ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [rippleCarryShare_succ]
    split_ifs with hn
    · rw [ih (fun j hj => h j (by omega)), h ⟨n, hn⟩ (Nat.lt_succ_self n)]
    · rfl

private theorem rippleCarryInv_left {k : ℕ} (A B : RSS3Share (BitString k)) (i : Fin 3)
    (c : Fin 3 → BitString k) : ∀ n ≤ k,
      (∀ p : Fin 3, ∀ j : Fin k, j.val < n →
        (rippleCarryInvAux A B i (rippleCarryView A B i c) n).fst p j = c p j) ∧
      (rippleCarryInvAux A B i (rippleCarryView A B i c) n).snd =
        rippleCarryShare A B (fun l p => c p l + c (p + 1) l) n
  | 0, _ => ⟨fun _ _ hj => by omega, (rippleCarryShare_zero A B _).symm⟩
  | n + 1, hn => by
    have hlt : n < k := by omega
    obtain ⟨ihc, ihcar⟩ := rippleCarryInv_left A B i c n (by omega)
    have hcEq : ∀ p : Fin 3,
        (rippleCarryInvAux A B i (rippleCarryView A B i c) (n + 1)).fst p ⟨n, hlt⟩ =
          c p ⟨n, hlt⟩ := fun p => by
      simp only [rippleCarryInvAux, hlt, ↓reduceDIte, ↓reduceIte, ihcar, rippleCarryView,
        rss3MulLocal, rss3MulLocalOfHold, partyHold]
      by_cases hp0 : p = i
      · subst hp0
        simp
      · by_cases hp1 : p = i + 1
        · subst hp1
          simp [hp0]
        · have hp2 : p = i + 2 := by fin_cases i <;> fin_cases p <;> simp_all
          have hidx : (i + 1 : Fin 3) + 1 = i + 2 := by fin_cases i <;> decide
          subst hp2
          simp only [hp0, hp1, ↓reduceIte, hidx]
          have hbool : ∀ x y z : Bool, (x + (y + z)) + (x + 0) + y = z := by decide
          exact hbool _ _ _
    refine ⟨fun p l hl => ?_, ?_⟩
    · by_cases hlj : l = ⟨n, hlt⟩
      · subst hlj
        exact hcEq p
      · simp only [rippleCarryInvAux, hlt, ↓reduceDIte, hlj, ↓reduceIte]
        exact ihc p l (by have : l.val ≠ n := fun h => hlj (Fin.ext h); omega)
    · simp only [rippleCarryInvAux, hlt, ↓reduceDIte, ihcar] at hcEq
      simp only [rippleCarryInvAux, hlt, ↓reduceDIte, rippleCarryShare_succ, ihcar]
      funext p
      exact congrArg (· + rippleCarryShare A B (fun l p => c p l + c (p + 1) l) n p)
        (congrArg (fun α' => rss3MulLocal _ _ α' p)
          (funext fun q => congrArg₂ (· + ·) (hcEq q) (hcEq (q + 1))))

private theorem rippleCarryInv_right {k : ℕ} (A B : RSS3Share (BitString k)) (i : Fin 3)
    (t : Fin k → Bool × Bool × Bool) : ∀ n ≤ k,
      let c := (rippleCarryInvAux A B i t n).fst
      (∀ j : Fin k, j.val < n → rippleCarryView A B i c j = t j) ∧
      (rippleCarryInvAux A B i t n).snd =
        rippleCarryShare A B (fun l p => c p l + c (p + 1) l) n
  | 0, _ => ⟨fun _ hj => by omega, (rippleCarryShare_zero A B _).symm⟩
  | n + 1, hn => by
    have hlt : n < k := by omega
    obtain ⟨iht, ihcar⟩ := rippleCarryInv_right A B i t n (by omega)
    let cPrev := (rippleCarryInvAux A B i t n).fst
    let cCur := (rippleCarryInvAux A B i t (n + 1)).fst
    have hagree : ∀ l : Fin k, l.val < n → ∀ p, cCur p l = cPrev p l := fun l hl p => by
      have hne : l ≠ ⟨n, hlt⟩ := fun h => by subst h; exact Nat.lt_irrefl n hl
      simp [cCur, cPrev, rippleCarryInvAux, hlt, hne]
    have hcarPrev : rippleCarryShare A B (fun l p => cCur p l + cCur (p + 1) l) n =
        (rippleCarryInvAux A B i t n).snd := by
      rw [ihcar]
      refine rippleCarryShare_congr A B _ _ n fun l hl => ?_
      funext p
      rw [hagree l hl p, hagree l hl (p + 1)]
    refine ⟨fun l hl => ?_, ?_⟩
    · by_cases hlj : l = ⟨n, hlt⟩
      · subst hlj
        change rippleCarryView A B i cCur ⟨n, hlt⟩ = t ⟨n, hlt⟩
        have ⟨hne1, hne2, hne21, hidx⟩ : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 ∧
            (i + 1 : Fin 3) + 1 = i + 2 := by fin_cases i <;> decide
        have hc0 : cCur i ⟨n, hlt⟩ = (t ⟨n, hlt⟩).fst := by simp [cCur, rippleCarryInvAux, hlt]
        have hc1 : cCur (i + 1) ⟨n, hlt⟩ = (t ⟨n, hlt⟩).snd.fst := by
          simp [cCur, rippleCarryInvAux, hlt, hne1]
        have hc2 : cCur (i + 2) ⟨n, hlt⟩ =
            (t ⟨n, hlt⟩).snd.snd + rss3MulLocalOfHold
              (A (i + 1) ⟨n, hlt⟩ + (rippleCarryInvAux A B i t n).snd (i + 1),
               A (i + 2) ⟨n, hlt⟩ + (rippleCarryInvAux A B i t n).snd (i + 2))
              (B (i + 1) ⟨n, hlt⟩ + (rippleCarryInvAux A B i t n).snd (i + 1),
               B (i + 2) ⟨n, hlt⟩ + (rippleCarryInvAux A B i t n).snd (i + 2)) 0 +
              (t ⟨n, hlt⟩).snd.fst := by
          simp [cCur, rippleCarryInvAux, hlt, hne2, hne21]
        simp only [rippleCarryView, hcarPrev, rss3MulLocal, rss3MulLocalOfHold, partyHold, hidx,
          hc0, hc1, hc2]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        have hbool : ∀ x y z : Bool, x + (y + (z + (x + 0) + y)) = z := by decide
        exact hbool _ _ _
      · have hl' : l.val < n := by have : l.val ≠ n := fun h => hlj (Fin.ext h); omega
        have hcarL : rippleCarryShare A B (fun q p => cCur p q + cCur (p + 1) q) l.val =
            rippleCarryShare A B (fun q p => cPrev p q + cPrev (p + 1) q) l.val :=
          rippleCarryShare_congr A B _ _ l.val fun q hq => by
            funext p
            rw [hagree q (by omega) p, hagree q (by omega) (p + 1)]
        rw [show rippleCarryView A B i cCur l = rippleCarryView A B i cPrev l by
          simp only [rippleCarryView, hcarL, rss3MulLocal]
          rw [hagree l hl' i, hagree l hl' (i + 1), hagree l hl' (i + 1 + 1)]]
        exact iht l hl'
    · dsimp only [cCur] at hcarPrev
      rw [rippleCarryShare_succ, dite_eq_left hlt, hcarPrev]
      simp only [rippleCarryInvAux, hlt, ↓reduceDIte]

private def rippleCarryEquiv {k : ℕ} (A B : RSS3Share (BitString k)) (i : Fin 3) :
    (Fin 3 → BitString k) ≃ (Fin k → Bool × Bool × Bool) where
  toFun := rippleCarryView A B i
  invFun t := (rippleCarryInvAux A B i t k).fst
  left_inv c := funext fun p => funext fun j =>
    (rippleCarryInv_left A B i c k le_rfl).1 p j j.isLt
  right_inv t := funext fun j =>
    (rippleCarryInv_right A B i t k le_rfl).1 j j.isLt

/-- **ABY3 `rippleAddShare` carry-view uniformity:** over uniform carry coins `c` and output-refresh
coins `d`, party `i`'s `k`-gate carry transcript `rippleCarryView A B i c` and its own refresh coin
`d i`, paired with the output sharing, are distributed as independent uniform values paired with a
fresh uniform `RSS3Share (BitString k)` sharing of `rippleAdd (reconstruct A) (reconstruct B)`.
The incoming refresh coin `d (i + 1)`, which party `i` receives to form its output share, is not
part of the tuple. -/
theorem rippleAdd_carryView_eq_uniform {k : ℕ} (A B : RSS3Share (BitString k)) (i : Fin 3) :
    let outOf : (Fin 3 → BitString k) × (Fin 3 → BitString k) → RSS3Share (BitString k) :=
      fun ⟨c, d⟩ => rippleAddShare A B (fun j p => c p j + c (p + 1) j) (fun p => d p + d (p + 1))
    ((PMF.uniformOfFintype ((Fin 3 → BitString k) × (Fin 3 → BitString k))).map fun ⟨c, d⟩ =>
        ((rippleCarryView A B i c, d i), outOf (c, d))) =
    (PMF.uniformOfFintype ((Fin k → Bool × Bool × Bool) × BitString k ×
        (BitString k × BitString k))).map fun ⟨t, di, op⟩ =>
      ((t, di), shareOfPair (rippleAdd (reconstruct A) (reconstruct B)) op) := by
  intro outOf
  let rawOf (c : Fin 3 → BitString k) : RSS3Share (BitString k) :=
    fun p j => A p j + B p j + rippleCarryShare A B (fun l q => c q l + c (q + 1) l) j.val p
  have hrawSec : ∀ c, reconstruct (rawOf c) = rippleAdd (reconstruct A) (reconstruct B) :=
    fun c => by
      have hα : ∀ j, reconstruct (fun p => c p j + c (p + 1) j) = false := fun j => by
        simp only [reconstruct, Fin.reduceAdd]
        have h3 : ∀ x y z : Bool, (x + y) + (y + z) + (z + x) = false := by decide
        exact h3 _ _ _
      rw [← reconstruct_rippleAddShare A B (fun j p => c p j + c (p + 1) j) 0 hα rfl]
      congr 1
      funext p j
      simp [rippleAddShare, rawOf]
  let fullEq : ((Fin 3 → BitString k) × (Fin 3 → BitString k)) ≃
      (Fin k → Bool × Bool × Bool) × BitString k × (BitString k × BitString k) :=
    ⟨fun ⟨c, d⟩ =>
       let e := reshareEquiv (rawOf c) i d; (rippleCarryEquiv A B i c, e.snd, e.fst),
     fun ⟨t, di, op⟩ =>
       let c := (rippleCarryEquiv A B i).symm t
       (c, (reshareEquiv (rawOf c) i).symm (op, di)),
     fun ⟨_, _⟩ => by simp, fun ⟨_, _, _⟩ => by simp⟩
  relabel_uniform fullEq with p
  rcases p with ⟨c, d⟩
  refine Prod.ext rfl ?_
  have hsec := hrawSec c
  ext p j
  fin_cases p
  · change rawOf c 0 j + (d 0 j + d 1 j) = rawOf c 0 j + d 0 j - d 1 j
    have hb : ∀ u x y : Bool, u + (x + y) = u + x - y := by decide
    exact hb _ _ _
  · change rawOf c 1 j + (d 1 j + d 2 j) = rawOf c 1 j + d 1 j - d 2 j
    have hb : ∀ u x y : Bool, u + (x + y) = u + x - y := by decide
    exact hb _ _ _
  · change rawOf c 2 j + (d 2 j + d 0 j) =
      rippleAdd (reconstruct A) (reconstruct B) j - (rawOf c 0 j + d 0 j - d 1 j) -
        (rawOf c 1 j + d 1 j - d 2 j)
    rw [← hsec]
    change rawOf c 2 j + (d 2 j + d 0 j) =
      (rawOf c 0 j + rawOf c 1 j + rawOf c 2 j) - (rawOf c 0 j + d 0 j - d 1 j) -
        (rawOf c 1 j + d 1 j - d 2 j)
    have hb : ∀ u0 u1 u2 d0 d1 d2 : Bool,
        u2 + (d2 + d0) = (u0 + u1 + u2) - (u0 + d0 - d1) - (u1 + d1 - d2) := by decide
    exact hb _ _ _ _ _ _

/-- **ABY3 `A2B` carry-view uniformity:** over a uniform mask `m` and uniform carry and refresh
coins, party `i`'s view of the mask, its `k` carry-gate triples, and its own output-refresh coin
`d i`, paired with the output sharing, are distributed as independent uniform values paired with a
fresh `RSS3Share (BitString k)` sharing of `zmodToBits (reconstruct x)`. The incoming refresh coin
`d (i + 1)` is not part of the tuple. -/
theorem a2b_carryView_eq_uniform {k : ℕ} (x : RSS3Share (ZMod (2 ^ k))) (i : Fin 3) :
    let mVis : BitString k → BitString k := fun m => match i with
      | 0 => m
      | 1 => zmodToBits (x 0 + x 1) + m
      | 2 => m
    let Aof (m : BitString k) : RSS3Share (BitString k) := fun p => match p with
      | 0 => m | 1 => zmodToBits (x 0 + x 1) + m | 2 => 0
    let B : RSS3Share (BitString k) := fun p => match p with
      | 0 => 0 | 1 => 0 | 2 => zmodToBits (x 2)
    ((PMF.uniformOfFintype (BitString k × (Fin 3 → BitString k) ×
        (Fin 3 → BitString k))).map fun ⟨m, c, d⟩ =>
        ((mVis m, rippleCarryView (Aof m) B i c, d i),
          a2bShare x m (fun j p => c p j + c (p + 1) j) (fun p => d p + d (p + 1)))) =
    (PMF.uniformOfFintype (BitString k × (Fin k → Bool × Bool × Bool) × BitString k ×
        (BitString k × BitString k))).map fun ⟨mv, t, di, op⟩ =>
      ((mv, t, di), shareOfPair (zmodToBits (reconstruct x)) op) := by
  intro mVis Aof B
  let hmEquiv : BitString k ≃ BitString k := match i with
    | 0 => Equiv.refl _
    | 1 => Equiv.addLeft (zmodToBits (x 0 + x 1))
    | 2 => Equiv.refl _
  have hmVis : ∀ m, mVis m = hmEquiv m := fun m => by fin_cases i <;> rfl
  have hrip : ∀ m,
      ((PMF.uniformOfFintype ((Fin 3 → BitString k) × (Fin 3 → BitString k))).map fun ⟨c, d⟩ =>
          ((mVis m, rippleCarryView (Aof m) B i c, d i),
            a2bShare x m (fun j p => c p j + c (p + 1) j) (fun p => d p + d (p + 1)))) =
      (PMF.uniformOfFintype ((Fin k → Bool × Bool × Bool) × BitString k ×
          (BitString k × BitString k))).map fun ⟨t, di, op⟩ =>
        ((mVis m, t, di), shareOfPair (zmodToBits (reconstruct x)) op) := fun m => by
    have hsec : rippleAdd (reconstruct (Aof m)) (reconstruct B) = zmodToBits (reconstruct x) :=
      (reconstruct_rippleAddShare (Aof m) B (fun _ => 0) 0 (fun _ => rfl) rfl).symm.trans
        (reconstruct_a2bShare x m (fun _ => 0) 0 (fun _ => rfl) rfl)
    simpa only [PMF.map_comp, Function.comp_def, hsec, a2bShare, Aof, B] using congrArg
      (PMF.map fun p : ((Fin k → Bool × Bool × Bool) × BitString k) × RSS3Share (BitString k) =>
        ((mVis m, p.fst.fst, p.fst.snd), p.snd)) (rippleAdd_carryView_eq_uniform (Aof m) B i)
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  trans (PMF.uniformOfFintype (BitString k)).bind fun m =>
      (PMF.uniformOfFintype ((Fin k → Bool × Bool × Bool) × BitString k ×
        (BitString k × BitString k))).map fun ⟨t, di, op⟩ =>
        ((hmEquiv m, t, di), shareOfPair (zmodToBits (reconstruct x)) op)
  · congr 1
    funext m
    rw [PMF.map_comp, ← hmVis m]
    exact hrip m
  · relabel_uniform (Equiv.prodCongr hmEquiv (Equiv.refl _))

/-! ### 3. Yao ↔ Binary (`Y2B`, `B2Y`) and `A ↔ B ↔ Y` Round-Trips -/

/-- A 3-party Yao garbled wire-label sharing of a `k`-bit value with point-and-permute bits:
garblers `P₀, P₁` share `(lbl, perm)` while evaluator `P₂` holds `active`. -/
structure YShare3 (k : ℕ) (L : Type*) where
  /-- Pair of wire labels `(lbl j false, lbl j true)` for each bit `j`, shared by `P₀, P₁`. -/
  lbl : Fin k → Bool → L
  /-- Point-and-permute color masks `perm j` shared by garblers `P₀, P₁`. -/
  perm : BitString k
  /-- Active wire labels with point-and-permute color bits held by evaluator `P₂`. -/
  active : Fin k → L × Bool

/-- Validity invariant of a `YShare3 k L` encoding `x : BitString k`. -/
@[expose] def YShare3.Valid {k : ℕ} {L : Type*} (y : YShare3 k L) (x : BitString k) : Prop :=
  ∀ j : Fin k, y.active j = (y.lbl j (x j), y.perm j + x j)

/-- Zero-communication point-and-permute `Y2B` color-bit extraction: the garblers' `perm` and the
evaluator's color bits, a 2-party XOR sharing of the encoded value. -/
@[expose] def y2bExtract {k : ℕ} {L : Type*} (y : YShare3 k L) : BitString k × BitString k :=
  (y.perm, fun j => (y.active j).snd)

/-- **Zero-Communication `Y2B` Extraction Correctness:** `perm + color = x` in `BitString k`. -/
theorem y2bExtract_correct {k : ℕ} {L : Type*} {y : YShare3 k L} {x : BitString k}
    (hv : y.Valid x) : (y2bExtract y).fst + (y2bExtract y).snd = x := by
  ext j
  change y.perm j + (y.active j).snd = x j
  rw [hv j]
  exact BitString.add_cancel_left (y.perm) x |> fun h => congrFun h j

/-- Schedule for `b2yProtocol`: 3-party information-theoretic OT label transfer (`0 → 1`, `0 → 2`,
`1 → 2`), requiring zero base OTs. -/
@[expose] def b2ySchedule (k : ℕ) (L : Type) : Schedule 3 noOracleSpec :=
  [.message 0 1 (Fin k → Bool → L × Bool),
   .message 0 2 (Fin k → Bool → L × Bool),
   .message 1 2 (Fin k → L × Bool)]

/-- Input type for `b2yProtocol`: garblers `P₀` and `P₁` each hold their replicated binary share
pair together with shared garbler material `(lbl, perm)`, while evaluator `P₂` holds only its
replicated binary share pair. -/
abbrev B2YIn (k : ℕ) (L : Type) : Fin 3 → Type
  | 0 => (BitString k × BitString k) × ((Fin k → Bool → L) × BitString k)
  | 1 => (BitString k × BitString k) × ((Fin k → Bool → L) × BitString k)
  | 2 => BitString k × BitString k

/-- Assemble 3-party `b2yProtocol` inputs from a replicated binary sharing `b` and shared garbler
wire-label material `(lbl, perm)` held by garblers `P₀` and `P₁`. -/
@[expose] def b2yPartyIn {k : ℕ} {L : Type} (b : RSS3Share (BitString k))
    (lbl : Fin k → Bool → L) (perm : BitString k) : (i : Fin 3) → B2YIn k L i
  | 0 => (partyHold b 0, (lbl, perm))
  | 1 => (partyHold b 1, (lbl, perm))
  | 2 => partyHold b 2

/-- Coin type for `b2yProtocol`. -/
abbrev B2YCoins (k : ℕ) (L : Type) : Fin 3 → Type
  | 0 => Fin k → Bool → L × Bool
  | 1 => Unit
  | 2 => Unit

private noncomputable instance instFintypeB2YCoins (k : ℕ) (L : Type) [Fintype L] :
    ∀ j, Fintype (B2YCoins k L j)
  | 0 => inferInstanceAs (Fintype (Fin k → Bool → L × Bool))
  | 1 => inferInstanceAs (Fintype Unit)
  | 2 => inferInstanceAs (Fintype Unit)

private instance instNonemptyB2YCoins (k : ℕ) (L : Type) [Zero L] :
    ∀ j, Nonempty (B2YCoins k L j)
  | 0 => ⟨fun _ _ => (0, false)⟩
  | 1 => ⟨()⟩
  | 2 => ⟨()⟩

/-- Output type for `b2yProtocol`: garblers `P₀, P₁` already hold `(lbl, perm)` in `B2YIn`, while
evaluator `P₂` outputs the `k` active point-and-permute wire labels. -/
abbrev B2YOut (k : ℕ) (L : Type) : Fin 3 → Type
  | 0 => Unit
  | 1 => Unit
  | 2 => Fin k → L × Bool

/-- 3PC `noOracleSpec` protocol for `B2Y` active-label transfer (3-party information-theoretic OT
label transfer from shared garbler material `(lbl, perm)` held by `P₀, P₁` to evaluator `P₂` using
one-time-pad masking in `AddCommGroup (L × Bool)`). -/
@[expose] noncomputable def b2yProtocol (k : ℕ) (L : Type) [AddCommGroup L] [Fintype L] :
    Protocol 3 noOracleSpec (b2ySchedule k L) (B2YIn k L) (B2YCoins k L) (B2YOut k L) where
  sampleCoins
    | 0 => ProbComp.uniform (Fin k → Bool → L × Bool)
    | 1 => ProbComp.uniform Unit
    | 2 => ProbComp.uniform Unit
  steps :=
    .message (sender := 0) (receiver := 1)
      (fun (((b0, b1), (lbl, perm)), pad) j d =>
        let bit := b1 j + (b0 j + d)
        (lbl j bit, perm j + bit) + pad j d) <|
    .message (sender := 0) (receiver := 2) (fun ((_, pad), _) => pad) <|
    .message (sender := 1) (receiver := 2)
      (fun (((((_, b2), _), _), ct), _) j => ct rfl j (b2 j)) <|
    .done fun i st => match i, st with
      | 0, _ => ()
      | 1, _ => ()
      | 2, (((((b2, _), _), _), pad), selCt) =>
        fun j => selCt rfl j - pad rfl j (b2 j)

/-- Deterministic fixed-label OT transfer output of `b2yProtocol`: delivers `(lbl j bit, perm j +
bit)` (with `bit = reconstruct b j` on consistent inputs) to evaluator `P₂` for fixed garbler input
`(lbl, perm)`. When `perm` is fixed rather than uniformly sampled, `perm j + bit` exposes
`reconstruct b` up to `perm`. -/
@[expose] def b2yIdealOut (k : ℕ) (L : Type) (inp : (i : Fin 3) → B2YIn k L i) :
    (i : Fin 3) → B2YOut k L i
  | 0 => ()
  | 1 => ()
  | 2 =>
    let ((b0, b1), (lbl, perm)) := inp 0
    let ((_, b2), _) := inp 1
    fun j =>
      let bit := b1 j + (b0 j + b2 j)
      (lbl j bit, perm j + bit)

/-- **`B2Y` Exact Correctness:** evaluator `P₂` recovers exact valid `YShare3` active labels. -/
theorem b2yProtocol_correct {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b : RSS3Share (BitString k)) (lbl : Fin k → Bool → L) (perm : BitString k)
    (r : (i : Fin 3) → B2YCoins k L i) :
    YShare3.Valid ⟨lbl, perm, protocolOutDet (b2yProtocol k L) (b2yPartyIn b lbl perm) r 2⟩
      (reconstruct b) := by
  intro j
  simp only [protocolOutDet, Protocol.outputOfView, protocolViewDet, b2yProtocol, stepsExecDet,
    Steps.outputAt, Round.deliverMessage_apply, b2yPartyIn, partyHold, Fin.reduceAdd,
    add_sub_cancel_right]
  rw [show b 1 j + (b 0 j + b 2 j) = (reconstruct b) j by
    change b 1 j + (b 0 j + b 2 j) = b 0 j + b 1 j + b 2 j
    abel]

/-- 1-party simulator view for `b2yProtocol`. -/
@[expose] def b2ySimView (k : ℕ) (L : Type) [AddCommGroup L] (i : Fin 3)
    (xi : B2YIn k L i) (yi : B2YOut k L i) (s : Fin k → Bool → L × Bool) :
    PartyView (B2YIn k L) (B2YCoins k L) (b2ySchedule k L) i :=
  match i, xi, yi with
  | 0, x0, _ => ⟨x0, s, ((fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), ())⟩
  | 1, x1, _ => ⟨x1, (), ((fun _ => s), (fun h => nomatch h), (fun h => nomatch h), ())⟩
  | 2, (b2, b0), out2 =>
    ⟨(b2, b0), (), ((fun h => nomatch h), (fun _ => s),
      (fun _ j => out2 j + s j (b2 j)), ())⟩

/-- **Fixed-Label 3-Party OT Transfer 1-Privacy** (`I.card ≤ 1` in `noOracleWorld`): for fixed
shared garbler material `(lbl, perm)` held by `P₀` and `P₁`, `b2yProtocol k L` simulates the
deterministic active-label transfer `b2yIdealOut k L` against any single corrupted party. Hiding
`reconstruct b` from evaluator `P₂` requires uniform shared `(lbl, perm)` (see
`b2yProtocol_evaluator_uniform`). -/
theorem b2yProtocol_fixedLabel_one_private {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b : RSS3Share (BitString k)) (lbl : Fin k → Bool → L) (perm : BitString k)
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) :
    let inp := b2yPartyIn b lbl perm
    ProbComp.eval (idealJoint (Functionality.ofDeterministic (b2yIdealOut k L))
      I (singlePartySim (fun _ => Fin k → Bool → L × Bool) (b2ySimView k L) I) inp) =
    (b2yProtocol k L).realJoint noOracleWorld I inp := by
  intro inp
  rw [show ProbComp.eval (idealJoint (Functionality.ofDeterministic (b2yIdealOut k L)) I
      (singlePartySim (fun _ => Fin k → Bool → L × Bool) (b2ySimView k L) I) inp) =
      ProbComp.eval (idealJoint (fun x => (fun _ : Unit => b2yIdealOut k L x) <$>
        ProbComp.uniform Unit) I
      (singlePartySim (fun _ => Fin k → Bool → L × Bool) (b2ySimView k L) I) inp) by
    simp only [eval_idealJoint, Functionality.ofDeterministic, ProbComp.eval_pure,
      ProbComp.eval_map, ProbComp.eval_uniform, PMF.uniformOfFintype_unit, PMF.pure_map]]
  refine idealJoint_eq_realJoint_of_equiv (b2yProtocol k L) (fun j => by fin_cases j <;> rfl)
    (fun x _ => b2yIdealOut k L x) (fun _ => Fin k → Bool → L × Bool) (b2ySimView k L)
    (fun i => ?_) I hI
  let msg : Fin k → Bool → L × Bool := fun j d =>
    let bit := b 1 j + (b 0 j + d)
    (lbl j bit, perm j + bit)
  let baseEq : ((j : Fin 3) → B2YCoins k L j) ≃ Unit × (Fin k → Bool → L × Bool) :=
    ⟨fun r => ((), r 0), fun p j => match j with | 0 => p.snd | 1 => () | 2 => (),
     fun r => by ext j; fin_cases j <;> rfl, fun ⟨⟨⟩, _⟩ => rfl⟩
  let eqI : ((j : Fin 3) → B2YCoins k L j) ≃ Unit × (Fin k → Bool → L × Bool) := match i with
    | 0 => baseEq
    | 1 => baseEq.trans (Equiv.prodCongr (Equiv.refl Unit) (Equiv.addLeft msg))
    | 2 => baseEq
  refine ⟨eqI, fun r => ⟨?_, ?_⟩⟩
  · ext j
    fin_cases j
    · rfl
    · rfl
    · funext l
      simp [protocolOutDet, Protocol.outputOfView, protocolViewDet, b2yProtocol,
        stepsExecDet, Steps.outputAt, b2yIdealOut, inp, b2yPartyIn, partyHold]
  · fin_cases i
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) rfl)
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun _ => by
          funext j d
          simp [protocolViewDet, b2yProtocol, stepsExecDet, b2ySimView,
            eqI, baseEq, msg, inp, b2yPartyIn, partyHold]) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun h => nomatch h) rfl)
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun _ => rfl) <|
        Prod.ext (Round.received_message_ext fun _ => by
          funext j
          simp [protocolViewDet, b2yProtocol, stepsExecDet, b2ySimView,
            b2yIdealOut, eqI, baseEq, inp, b2yPartyIn, partyHold]) rfl)

private theorem eval_b2yCoins {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L] :
    ProbComp.eval (OracleComp.pi (b2yProtocol k L).sampleCoins) =
      (PMF.uniformOfFintype (Fin k → Bool → L × Bool)).map
        fun pad j => match j with | 0 => pad | 1 => () | 2 => () := by
  have hs : (b2yProtocol k L).sampleCoins = fun j => ProbComp.uniform (B2YCoins k L j) := by
    ext j
    fin_cases j <;> rfl
  rw [hs, ProbComp.eval_pi_uniform]
  let e : ((j : Fin 3) → B2YCoins k L j) ≃ (Fin k → Bool → L × Bool) :=
    ⟨fun r => r 0, fun pad j => match j with | 0 => pad | 1 => () | 2 => (),
     fun r => by ext j; fin_cases j <;> rfl, fun _ => rfl⟩
  exact (PMF.uniformOfFintype_map_equiv e.symm).symm

/-- **Single-Party Real `PartyView` Marginal of `b2yProtocol`:** for fixed `(lbl, perm)`, party
`i`'s real view equals `b2ySimView k L i` driven by uniform `Fin k → Bool → L × Bool`. In
particular, for `i = 0` (`y₀ = ()`) the view depends only on `(partyHold b 0, (lbl, perm))`
(hiding `b 2`), and for `i = 1` (`y₁ = ()`) it depends only on `(partyHold b 1, (lbl, perm))`
(hiding `b 0` even though `P₁` holds `(lbl, perm)`). -/
theorem b2yProtocol_partyView_eq {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b : RSS3Share (BitString k)) (lbl : Fin k → Bool → L) (perm : BitString k) (i : Fin 3) :
    (((b2yProtocol k L).evalWith noOracleWorld (b2yPartyIn b lbl perm)).map fun res => res.1 i) =
      (PMF.uniformOfFintype (Fin k → Bool → L × Bool)).map
        (b2ySimView k L i (b2yPartyIn b lbl perm i)
          (b2yIdealOut k L (b2yPartyIn b lbl perm) i)) := by
  rw [protocol_evalWith_noOracle_eq, eval_b2yCoins, PMF.map_comp]
  let msg : Fin k → Bool → L × Bool := fun j d =>
    let bit := b 1 j + (b 0 j + d)
    (lbl j bit, perm j + bit)
  let eqI : (Fin k → Bool → L × Bool) ≃ (Fin k → Bool → L × Bool) := match i with
    | 0 => Equiv.refl _
    | 1 => Equiv.addLeft msg
    | 2 => Equiv.refl _
  relabel_uniform eqI with pad
  fin_cases i
  · exact PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) rfl)
  · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun _ => by
        funext j d
        simp [protocolViewDet, b2yProtocol, stepsExecDet, b2ySimView, eqI, msg, b2yPartyIn,
          partyHold]) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun h => nomatch h) rfl)
  · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun h => nomatch h) <|
      Prod.ext (Round.received_message_ext fun _ => rfl) <|
      Prod.ext (Round.received_message_ext fun _ => by
        funext j
        simp [protocolViewDet, b2yProtocol, stepsExecDet, b2ySimView, b2yIdealOut, eqI,
          b2yPartyIn, partyHold]) rfl)

private theorem b2yActiveLabels_uniform {k : ℕ} {L : Type} [Fintype L] [Nonempty L]
    (x : BitString k) :
    (PMF.uniformOfFintype ((Fin k → Bool → L) × BitString k)).map
        (fun gp j => (gp.1 j (x j), gp.2 j + x j)) =
      PMF.uniformOfFintype (Fin k → L × Bool) := by
  let e : ((Fin k → Bool → L) × BitString k) ≃ ((Fin k → L × Bool) × (Fin k → L)) :=
    { toFun gp := (fun j => (gp.1 j (x j), gp.2 j + x j), fun j => gp.1 j (!(x j)))
      invFun p :=
        (fun j bit => if bit = x j then (p.1 j).1 else p.2 j,
         fun j => (p.1 j).2 + x j)
      left_inv := fun ⟨lbl, perm⟩ => by
        refine Prod.ext (funext fun j => funext fun bit => ?_) (funext fun j => ?_)
        · dsimp only
          cases x j <;> cases bit <;> rfl
        · dsimp only
          cases perm j <;> cases x j <;> rfl
      right_inv := fun ⟨act, inact⟩ => by
        refine Prod.ext (funext fun j => Prod.ext ?_ ?_) (funext fun j => ?_)
        · simp only [↓reduceIte]
        · dsimp only
          cases (act j).2 <;> cases x j <;> rfl
        · dsimp only
          cases x j <;> simp }
  have hcomp : (fun (gp : (Fin k → Bool → L) × BitString k) j => (gp.1 j (x j), gp.2 j + x j)) =
      Prod.fst ∘ e := rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_prod_map_fst]

/-- **`B2Y` Evaluator Joint View-and-Output Uniformity:** when garblers `P₀` and `P₁` share
uniform `(lbl, perm) : (Fin k → Bool → L) × BitString k`, evaluator `P₂`'s joint real `PartyView`
and active-label output distribution is uniform and depends only on `partyHold b 2`, completely
hiding `b 1` and `reconstruct b`. -/
theorem b2yProtocol_evaluator_uniform {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b : RSS3Share (BitString k)) :
    ((PMF.uniformOfFintype ((Fin k → Bool → L) × BitString k)).bind fun gp =>
        ((b2yProtocol k L).evalWith noOracleWorld (b2yPartyIn b gp.1 gp.2)).map
          fun res => (res.1 2, res.2 2)) =
      (PMF.uniformOfFintype ((Fin k → L × Bool) × (Fin k → Bool → L × Bool))).map
        fun ⟨act, pad⟩ => (b2ySimView k L 2 (partyHold b 2) act pad, act) := by
  have hbit : ∀ j, b 1 j + (b 0 j + b 2 j) = reconstruct b j := fun j => by
    change b 1 j + (b 0 j + b 2 j) = b 0 j + b 1 j + b 2 j
    abel
  have hstep : ∀ gp : (Fin k → Bool → L) × BitString k,
      ((b2yProtocol k L).evalWith noOracleWorld (b2yPartyIn b gp.1 gp.2)).map
          (fun res => (res.1 2, res.2 2)) =
        (PMF.uniformOfFintype (Fin k → Bool → L × Bool)).map fun pad =>
          let act := fun j => (gp.1 j (reconstruct b j), gp.2 j + reconstruct b j)
          (b2ySimView k L 2 (partyHold b 2) act pad, act) := fun gp => by
    rw [protocol_evalWith_noOracle_eq, eval_b2yCoins, PMF.map_comp, PMF.map_comp]
    refine congrArg (fun f => PMF.map f (PMF.uniformOfFintype (Fin k → Bool → L × Bool)))
      (funext fun pad => Prod.ext ?_ ?_)
    · refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun h => nomatch h) <|
        Prod.ext (Round.received_message_ext fun _ => rfl) <|
        Prod.ext (Round.received_message_ext fun _ => by
          funext j
          simp [protocolViewDet, b2yProtocol, stepsExecDet, b2ySimView, b2yPartyIn, partyHold,
            hbit]) rfl)
    · funext j
      simp [protocolOutDet, Protocol.outputOfView, protocolViewDet, b2yProtocol, stepsExecDet,
        Steps.outputAt, b2yPartyIn, partyHold, hbit]
  simp_rw [hstep]
  symm
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind, ← b2yActiveLabels_uniform (L := L) (reconstruct b),
    PMF.bind_map]
  simp only [PMF.map_comp, Function.comp_def]

/-- **Round-Trip `A → B → A`:** `b2aShare ∘ a2bShare` recovers `reconstruct x`. -/
theorem roundtrip_A_B_A {k : ℕ} (x : RSS3Share (ZMod (2 ^ k))) (mA : BitString k)
    (αA : Fin k → RSS3Share Bool) (βA : RSS3Share (BitString k)) (mB : Fin k → ZMod (2 ^ k))
    (αB : RSS3Share (ZMod (2 ^ k))) (hαA : ∀ j, reconstruct (αA j) = false)
    (hβA : reconstruct βA = 0) (hαB : reconstruct αB = 0) :
    reconstruct (b2aShare k (a2bShare x mA αA βA) mB αB) = reconstruct x := by
  rw [reconstruct_b2aShare k _ mB αB hαB, reconstruct_a2bShare x mA αA βA hαA hβA,
    bitsToZMod_zmodToBits]

/-- **Round-Trip `B → A → B`:** `a2bShare ∘ b2aShare` recovers `reconstruct b`. -/
theorem roundtrip_B_A_B {k : ℕ} (b : RSS3Share (BitString k)) (mB : Fin k → ZMod (2 ^ k))
    (αB : RSS3Share (ZMod (2 ^ k))) (mA : BitString k) (αA : Fin k → RSS3Share Bool)
    (βA : RSS3Share (BitString k)) (hαB : reconstruct αB = 0)
    (hαA : ∀ j, reconstruct (αA j) = false) (hβA : reconstruct βA = 0) :
    reconstruct (a2bShare (b2aShare k b mB αB) mA αA βA) = reconstruct b := by
  rw [reconstruct_a2bShare _ mA αA βA hαA hβA, reconstruct_b2aShare k b mB αB hαB,
    zmodToBits_bitsToZMod]

/-- **Round-Trip `B → Y → B`:** `y2bExtract` on the `YShare3` formed from garblers `P₀, P₁`'s
shared `(lbl, perm)` input and evaluator `P₂`'s `b2yProtocol` output recovers `reconstruct b`. -/
theorem roundtrip_B_Y_B {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b : RSS3Share (BitString k)) (lbl : Fin k → Bool → L) (perm : BitString k)
    (r : (i : Fin 3) → B2YCoins k L i) :
    let inp := b2yPartyIn b lbl perm
    let (_, (lbl0, _)) := inp 0
    let (_, (_, perm1)) := inp 1
    let y : YShare3 k L := ⟨lbl0, perm1, protocolOutDet (b2yProtocol k L) inp r 2⟩
    (y2bExtract y).fst + (y2bExtract y).snd = reconstruct b :=
  y2bExtract_correct (b2yProtocol_correct b lbl perm r)

end Cslib.Crypto.Protocols.MPC.ABY3
