/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import CslibFrontier.Crypto.Protocols.MPC.Beaver
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Two-Party Multiplication over `ZMod q` and Beaver Triple Generation from Batched 1-out-of-2 OT

This module formalizes Gilboa-style two-party multiplication over `ZMod q` from batched 1-out-of-2
oblivious transfer (`batchOTSpec` / `batchOTWorld`) together with symmetric additive-share
multiplication and preprocessing of additive Beaver multiplication triples (`Beaver.TripleShare`):

1. **Binary Bit-Decomposition & Gilboa's Algebraic Identity (`otBitWidth`, `zmodToBits`,
   `val_equivFin_zmodToBits`, `otMul2SenderPairs`, `otMul2_correct`, `otMul2ZMod_correct`):**
   using `Cslib.BitString.equivFin` and `Cslib.BitString.indexBits`, a `k`-bit vector
   `bits : BitString k` evaluates to `(BitString.equivFin k bits : ℕ) = ∑ i, (bits i).toNat * 2^i`.
   The sender (holding `a : R` and random masks `r : Fin k → R`) prepares the 1-out-of-2 OT pairs
   `m_{i, 0} = -r i` and `m_{i, 1} = a * 2^i - r i` while the receiver selects `bits i` and
   receives `t i = m_{i, bits i}`. For every mask vector `r`, the local additive shares `∑ i, r i`
   and `∑ i, t i` satisfy `(∑ i, r i) + (∑ i, t i) = a * (BitString.equivFin k bits : ℕ)`. Setting
   `otBitWidth q = Nat.clog 2 q` decomposes any `b : ZMod q` into `zmodToBits b`.
2. **Ideal-OT Protocols & Perfect Semi-Honest Security (`otMul2BitsProtocol`, `otMul2Protocol`,
   `perfectSemiHonestPrivate_otMul2Bits`, `perfectSemiHonestPrivate_otMul2`):**
   in `batchOTWorld k (ZMod q)`, `otMul2BitsProtocol k q` realizes `otMul2BitsFunctionality k q`
   with `PerfectSemiHonestPrivate` against every static coalition `I : Finset (Fin 2)`. Precomposing
   with `zmodToBits` via `Protocol.mapInput` yields `otMul2Protocol q`, which for `1 < q`
   (`0 < otBitWidth q`) realizes `otMul2Functionality q` with `PerfectSemiHonestPrivate`.
3. **Symmetric Additive-Share Multiplication (`shareMulFromOTProtocol`,
   `perfectSemiHonestPrivate_shareMulFromOT`):**
   given additive shares `(a₀, b₀)` and `(a₁, b₁)` over `ZMod q`, two batched 1-out-of-2 OT
   invocations (for the cross-terms `a₀ * b₁` and `a₁ * b₀`) produce additive shares `c₀, c₁`
   satisfying `c₀ + c₁ = (a₀ + a₁) * (b₀ + b₁)` and realize `sharedMulFunctionality 2` in
   `batchOTWorld (otBitWidth q) (ZMod q)` with `PerfectSemiHonestPrivate` against every static
   coalition `I : Finset (Fin 2)`.
4. **Beaver Multiplication Triple Generation (`TripleFromOTMulCoins`, `tripleFromOTMulProtocol`,
   `perfectSemiHonestPrivate_tripleFromOTMul`):**
   sampling uniform local mask pairs `(a₀, b₀)` and `(a₁, b₁)` and running
   `shareMulFromOTProtocol q` yields valid `Beaver.TripleShare (ZMod q)` shares realizing
   `Beaver.beaverTripleFunctionality q 2` in `batchOTWorld (otBitWidth q) (ZMod q)` with
   `PerfectSemiHonestPrivate` against every static coalition `I : Finset (Fin 2)`.

## Relation to [BonehShoup2023], Exercises 23.4–23.5

This formalization follows the OT-based multiplication and Beaver triple preprocessing exercises in
[BonehShoup2023], v0.6, Chapter 23, Exercises 23.4–23.5 (printed pp. 1093–1094), with two concrete
differences:

* Exercise 23.4 uses correlated sender pairs `(r_i, r_i + b)` from `P₂` with post-weighted sums
  `∑ 2^i t_i` and `-∑ 2^i r_i`, whereas `otMul2SenderPairs` pre-multiplies `a * 2^i` into
  Party `0`'s pairs `(-r i, a * 2^i - r i)` with unweighted sums `∑ i, r i` and `∑ i, t i`.
* Chapter 23 assumes prime `q` and computational semi-honest security, whereas this module works
  over any `ZMod q` (`1 < q`) and proves information-theoretic `PerfectSemiHonestPrivate` (exact
  `PMF` distributional equality with unrestricted `ProbComp` simulators in `batchOTWorld`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.otBitWidth`, `Cslib.Crypto.Protocols.MPC.zmodToBits`:
  canonical bit-width `⌈log₂ q⌉` and little-endian binary decomposition of `ZMod q` via
  `BitString.indexBits`.
* `Cslib.Crypto.Protocols.MPC.otMul2SenderPairs`: Gilboa 1-out-of-2 OT message pairs.
* `Cslib.Crypto.Protocols.MPC.otMul2BitsFunctionality`,
  `Cslib.Crypto.Protocols.MPC.otMul2BitsProtocol`, `Cslib.Crypto.Protocols.MPC.otMul2BitsSim`,
  `Cslib.Crypto.Protocols.MPC.otMul2Functionality`, `Cslib.Crypto.Protocols.MPC.otMul2Protocol`,
  `Cslib.Crypto.Protocols.MPC.otMul2Sim`: functionalities, protocols, and coalition simulators
  for 2-party multiplication from batched 1-out-of-2 OT.
* `Cslib.Crypto.Protocols.MPC.shareMulFromOTOut`,
  `Cslib.Crypto.Protocols.MPC.shareMulFromOTProtocol`,
  `Cslib.Crypto.Protocols.MPC.shareMulFromOTSim`: symmetric 2-party shared multiplication in
  `batchOTWorld (otBitWidth q) (ZMod q)`.
* `Cslib.Crypto.Protocols.MPC.TripleFromOTMulCoins`,
  `Cslib.Crypto.Protocols.MPC.tripleFromOTMulProtocol`,
  `Cslib.Crypto.Protocols.MPC.tripleFromOTMulSim`: 2-party Beaver multiplication triple
  generation in `batchOTWorld (otBitWidth q) (ZMod q)`.

## Main results

* `Cslib.Crypto.Protocols.MPC.val_equivFin_zmodToBits`: binary decomposition correctness for
  `zmodToBits`.
* `Cslib.Crypto.Protocols.MPC.otMul2_correct`, `Cslib.Crypto.Protocols.MPC.otMul2ZMod_correct`:
  exact algebraic reconstruction `(∑ i, r i) + (∑ i, t i) = a * b` for every mask vector `r`.
* `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_otMul2Bits`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_otMul2`: full-coalition perfect
  semi-honest privacy of `otMul2BitsProtocol` and `otMul2Protocol` in `batchOTWorld`.
* `Cslib.Crypto.Protocols.MPC.shareMulFromOT_correct`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_shareMulFromOT`: algebraic correctness and
  full-coalition perfect semi-honest privacy of `shareMulFromOTProtocol` for
  `sharedMulFunctionality 2`.
* `Cslib.Crypto.Protocols.MPC.mem_support_tripleFromOTMulProtocol`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_tripleFromOTMul`,
  `Cslib.Crypto.Protocols.MPC.eval_restrict_output_tripleFromOTMul`: support membership,
  full-coalition perfect semi-honest privacy against `Beaver.beaverTripleFunctionality q 2`, and
  proper-coalition output uniformity of `tripleFromOTMulProtocol`.

## References

* [N. Gilboa, *Two Party RSA Key Generation*][Gilboa1999] (CRYPTO '99, LNCS 1666, pp. 116–129;
  binary-expansion 2-party multiplication via 1-out-of-2 OT).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6,
  Chapter 23, Exercises 23.4–23.5, printed pp. 1093–1094.
* [D. Beaver, *Efficient Multiparty Protocols Using Circuit Randomization*][Beaver1991].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability Cslib.ProbComp
open scoped ENNReal

/-! ### 1. Little-endian binary decomposition and Gilboa's algebraic identity -/

/-- Canonical bit-width `⌈log₂ q⌉` sufficient to represent every element of `ZMod q`. -/
@[expose, reducible] def otBitWidth (q : ℕ) : ℕ :=
  Nat.clog 2 q

/-- Little-endian binary decomposition of `b : ZMod q` into `otBitWidth q` bits via
`BitString.indexBits` (returning `Fin.elim0` when `q = 0`). -/
@[expose] def zmodToBits : {q : ℕ} → ZMod q → BitString (otBitWidth q)
  | 0, _ => Fin.elim0
  | _ + 1, b => BitString.indexBits b

/-- Evaluating `BitString.equivFin (otBitWidth q) (zmodToBits b)` recovers `b.val`. -/
@[simp] theorem val_equivFin_zmodToBits {q : ℕ} [NeZero q] (b : ZMod q) :
    (BitString.equivFin (otBitWidth q) (zmodToBits b) : ℕ) = b.val := by
  cases q with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ q =>
    simp only [zmodToBits, BitString.indexBits, Equiv.apply_symm_apply]
    rfl

/-- Sender's 1-out-of-2 OT message pairs for Gilboa-style multiplication of `a : R` by a
`k`-bit vector using random masks `r : Fin k → R`: for bit position `i`,
`m_{i, 0} = -r i` and `m_{i, 1} = a * 2^i - r i`. -/
@[expose] def otMul2SenderPairs {R : Type*} [Ring R] {k : ℕ} (a : R) (r : Fin k → R) :
    Fin k → Bool → R :=
  fun i bit => (if bit then a * (2 : R) ^ (i : ℕ) else 0) - r i

/-- **Gilboa (1999) algebraic correctness:** for every `a : R`, `bits : BitString k`, and
mask vector `r : Fin k → R`, the local additive shares `∑ i, r i` and
`∑ i, otMul2SenderPairs a r i (bits i)` sum identically to `a * (BitString.equivFin k bits : ℕ)`. -/
theorem otMul2_correct {R : Type*} [Ring R] {k : ℕ} (a : R) (bits : BitString k)
    (r : Fin k → R) :
    (∑ i : Fin k, r i) + (∑ i : Fin k, otMul2SenderPairs a r i (bits i)) =
      a * (BitString.equivFin k bits : ℕ) := by
  simp only [otMul2SenderPairs, BitString.val_equivFin_eq_sum, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_add_distrib, add_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases bits i <;> simp

/-- Corollary for `b : ZMod q`: decomposing `b` into `otBitWidth q` bits yields additive shares
summing identically to `a * b` for every mask vector `r`. -/
theorem otMul2ZMod_correct {q : ℕ} [NeZero q] (a b : ZMod q)
    (r : Fin (otBitWidth q) → ZMod q) :
    (∑ i : Fin (otBitWidth q), r i) +
        (∑ i : Fin (otBitWidth q), otMul2SenderPairs a r i (zmodToBits b i)) =
      a * b := by
  rw [otMul2_correct, val_equivFin_zmodToBits, ZMod.natCast_zmod_val]

private def otMul2MaskEquiv {R : Type*} [Ring R] {k : ℕ} (a : R) (bits : BitString k) :
    (Fin k → R) ≃ (Fin k → R) where
  toFun r i := otMul2SenderPairs a r i (bits i)
  invFun t i := otMul2SenderPairs a t i (bits i)
  left_inv r := by
    ext i
    simp [otMul2SenderPairs]
  right_inv t := by
    ext i
    simp [otMul2SenderPairs]

private theorem otMul2SenderPairs_maskEquiv {R : Type*} [Ring R] {k : ℕ} (a : R)
    (bits : BitString k) (t : Fin k → R) :
    (fun i => otMul2SenderPairs a (otMul2MaskEquiv a bits t) i (bits i)) = t :=
  (otMul2MaskEquiv a bits).right_inv t

private theorem otMul2Share0_maskEquiv {R : Type*} [Ring R] {k : ℕ} (a : R)
    (bits : BitString k) (t : Fin k → R) :
    (∑ i : Fin k, otMul2MaskEquiv a bits t i) =
      a * (BitString.equivFin k bits : ℕ) - ∑ i : Fin k, t i := by
  have h := otMul2_correct a bits (otMul2MaskEquiv a bits t)
  rw [otMul2SenderPairs_maskEquiv] at h
  exact eq_sub_of_add_eq h

/-! ### Simulation helper lemmas for shifted additive share sums -/

private theorem bind_uniform_sampleAdditiveShares_sub_map {k q : ℕ} [NeZero q] [NeZero k]
    {β : Type*} (shift : ZMod q) (F : (Fin k → ZMod q) → ZMod q → β) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares k (u - shift))).map fun v => F v u) =
      (PMF.uniformOfFintype (Fin k → ZMod q)).map fun v => F v (shift + ∑ i : Fin k, v i) := by
  have h := congrArg (PMF.map fun p : (Fin k → ZMod q) × ZMod q => F p.1 (shift + p.2))
    (ProbComp.eval_uniform_pi_sum_eq_bind_sampleAdditiveShares k (G := ZMod q))
  simp only [PMF.map_comp, Function.comp_def, PMF.map_bind, ProbComp.eval_uniform] at h
  rw [← PMF.uniformOfFintype_map_equiv (Equiv.subRight shift), PMF.bind_map] at h
  simpa only [Function.comp_def, Equiv.subRight_apply, add_sub_cancel] using h.symm

private theorem bind_uniform_sampleAdditiveShares_target_sub_map {k q : ℕ} [NeZero q] [NeZero k]
    {β : Type*} (target shift : ZMod q) (F : (Fin k → ZMod q) → ZMod q → β) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares k (target - u - shift))).map fun v =>
        F v u) =
      (PMF.uniformOfFintype (Fin k → ZMod q)).map fun v =>
        F v (target - (shift + ∑ i : Fin k, v i)) := by
  rw [← PMF.uniformOfFintype_map_equiv (Equiv.subLeft target), PMF.bind_map]
  simp only [Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel]
  exact bind_uniform_sampleAdditiveShares_sub_map shift (fun v c₁ => F v (target - c₁))

private theorem bind_uniform_sampleAdditiveShares_sub_eq_map_mask {k q : ℕ} [NeZero q] [NeZero k]
    {β : Type*} (a : ZMod q) (bits : BitString k) (shift : ZMod q)
    (F : (Fin k → ZMod q) → ZMod q → β) (G : (Fin k → ZMod q) → β)
    (hFG : ∀ t, F t (shift + ∑ i : Fin k, t i) = G (otMul2MaskEquiv a bits t)) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares k (u - shift))).map fun t => F t u) =
      (PMF.uniformOfFintype (Fin k → ZMod q)).map G := by
  rw [bind_uniform_sampleAdditiveShares_sub_map]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (otMul2MaskEquiv a bits), PMF.map_comp]
  exact congrArg (PMF.map · _) (funext hFG)

private theorem bind_uniform_sampleAdditiveShares_target_sub_eq_map_mask {k q : ℕ}
    [NeZero q] [NeZero k] {β : Type*} (a : ZMod q) (bits : BitString k) (target shift : ZMod q)
    (F : (Fin k → ZMod q) → ZMod q → β) (G : (Fin k → ZMod q) → β)
    (hFG : ∀ t, F t (target - (shift + ∑ i : Fin k, t i)) = G (otMul2MaskEquiv a bits t)) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares k (target - u - shift))).map fun t => F t u) =
      (PMF.uniformOfFintype (Fin k → ZMod q)).map G := by
  rw [bind_uniform_sampleAdditiveShares_target_sub_map]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (otMul2MaskEquiv a bits), PMF.map_comp]
  exact congrArg (PMF.map · _) (funext hFG)

/-! ### 2. `otMul2BitsProtocol` and `otMul2Protocol` in `batchOTWorld` -/

/-- Schedule for `otMul2BitsProtocol` and `otMul2Protocol`: a single joint 2-party invocation
of `batchOTSpec k (ZMod q)` with Party `0` as sender and Party `1` as receiver. -/
@[expose, reducible] def otMul2Schedule (k q : ℕ) : Schedule 2 (batchOTSpec k (ZMod q)) :=
  [.oracle () (Function.Embedding.refl (Fin 2))]

/-- Local coins for `otMul2BitsProtocol` and `otMul2Protocol`: Party `0` holds a mask vector
`Fin k → ZMod q`; Party `1` uses `()`. -/
@[expose, reducible] def OTMultCoins (k q : ℕ) (i : Fin 2) : Type :=
  Fin.cases (motive := fun _ => Type) (Fin k → ZMod q) (fun _ => Unit) i

/-- Input tuple type for `otMul2BitsProtocol`: Party `0` inputs `a : ZMod q` and Party `1`
inputs `bits : BitString k`. -/
@[expose, reducible] def OTMultBitsIn (k q : ℕ) (i : Fin 2) : Type :=
  Fin.cases (motive := fun _ => Type) (ZMod q) (fun _ => BitString k) i

/-- Ideal 2-party functionality for bit-vector multiplication over `ZMod q`: samples uniform
additive shares of `a * (BitString.equivFin k bits : ℕ)`. -/
noncomputable def otMul2BitsFunctionality (k q : ℕ) [NeZero q] :
    Functionality 2 (OTMultBitsIn k q) (fun _ => ZMod q) :=
  fun x =>
    let a : ZMod q := x 0
    let bits : BitString k := x 1
    ProbComp.sampleAdditiveShares 2 (a * (BitString.equivFin k bits : ℕ))

/-- Package Party `0`'s mask vector `r : Fin k → ZMod q` and Party `1`'s coin `()` into the
2-party coin tuple. -/
private def otMul2Coins {k q : ℕ} (r : Fin k → ZMod q) (i : Fin 2) : OTMultCoins k q i :=
  Fin.cases r (fun _ => ()) i

/-- Oracle query function for `otMul2BitsProtocol`. -/
private def otMul2BitsQuery {k q : ℕ}
    (s : Fin ((batchOTSpec k (ZMod q)).arity ()))
    (st : OTMultBitsIn k q (Function.Embedding.refl (Fin 2) s) ×
      OTMultCoins k q (Function.Embedding.refl (Fin 2) s)) :
    (batchOTSpec k (ZMod q)).Query () s :=
  Fin.cases
    (motive := fun s =>
      OTMultBitsIn k q (Function.Embedding.refl (Fin 2) s) ×
        OTMultCoins k q (Function.Embedding.refl (Fin 2) s) →
        (batchOTSpec k (ZMod q)).Query () s)
    (fun (a, r) => otMul2SenderPairs a r)
    (fun j => Fin.cases
      (motive := fun j =>
        OTMultBitsIn k q (Function.Embedding.refl (Fin 2) j.succ) ×
          OTMultCoins k q (Function.Embedding.refl (Fin 2) j.succ) →
          (batchOTSpec k (ZMod q)).Query () j.succ)
      (fun (bits, _) => bits) (fun l => l.elim0) j)
    s st

/-- Output extraction function for `otMul2BitsProtocol`. -/
private def otMul2BitsOutput {k q : ℕ} (i : Fin 2)
    (st : (OTMultBitsIn k q i × OTMultCoins k q i) ×
      (Round.oracle (spec := batchOTSpec k (ZMod q)) ()
        (Function.Embedding.refl (Fin 2))).Received i) : ZMod q :=
  Fin.cases
    (motive := fun i => (OTMultBitsIn k q i × OTMultCoins k q i) ×
      (Round.oracle (spec := batchOTSpec k (ZMod q)) ()
        (Function.Embedding.refl (Fin 2))).Received i → ZMod q)
    (fun ((_, r), _) => ∑ j : Fin k, r j)
    (fun j => Fin.cases
      (motive := fun j => (OTMultBitsIn k q j.succ × OTMultCoins k q j.succ) ×
        (Round.oracle (spec := batchOTSpec k (ZMod q)) ()
          (Function.Embedding.refl (Fin 2))).Received j.succ → ZMod q)
      (fun (_, rec0) => ∑ j : Fin k, rec0 1 rfl j) (fun l => l.elim0) j)
    i st

/-- Gilboa-style 2-party bit-vector multiplication protocol in the `batchOTSpec k (ZMod q)`-hybrid
model. -/
noncomputable def otMul2BitsProtocol (k q : ℕ) [NeZero q] :
    Protocol 2 (batchOTSpec k (ZMod q)) (otMul2Schedule k q)
      (OTMultBitsIn k q) (OTMultCoins k q) (fun _ => ZMod q) where
  sampleCoins i :=
    Fin.cases (motive := fun i => ProbComp (OTMultCoins k q i))
      (ProbComp.uniform (Fin k → ZMod q)) (fun _ => pure ()) i
  steps := .oracle otMul2BitsQuery (.done otMul2BitsOutput)

/-- Construct Party `i`'s `PartyView` in `otMul2BitsProtocol` from its input `xi`, Party `0`'s
coins `r`, and Party `1`'s received OT answer vector `t`. -/
private def otMul2BitsView {k q : ℕ} (i : Fin 2) (xi : OTMultBitsIn k q i)
    (r t : Fin k → ZMod q) :
    PartyView (OTMultBitsIn k q) (OTMultCoins k q) (otMul2Schedule k q) i where
  input := xi
  coins := otMul2Coins r i
  received :=
    (fun s hs =>
      Fin.cases (motive := fun s => s = i → (batchOTSpec k (ZMod q)).Answer () s)
        (fun _ => ())
        (fun j => Fin.cases
          (motive := fun j => j.succ = i → (batchOTSpec k (ZMod q)).Answer () j.succ)
          (fun _ => t) (fun l => l.elim0) j)
        s hs, ())

private theorem otMul2BitsView_zero_congr {k q : ℕ} (x₀ : ZMod q)
    (r t₁ t₂ : Fin k → ZMod q) :
    otMul2BitsView (k := k) (q := q) 0 x₀ r t₁ = otMul2BitsView 0 x₀ r t₂ := by
  refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
  refine Round.received_oracle_ext fun s hs => ?_
  fin_cases s
  · rfl
  · simp at hs

/-- Coalition simulator for `otMul2BitsProtocol` against every static coalition
`I : Finset (Fin 2)`. -/
noncomputable def otMul2BitsSim (k q : ℕ) [NeZero q] (I : Finset (Fin 2)) :
    CoalitionSimulator (otMul2Schedule k q) (OTMultBitsIn k q) (OTMultCoins k q)
      (fun _ => ZMod q) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let r ← ProbComp.sampleAdditiveShares k (yI ⟨0, h0⟩)
        let t : Fin k → ZMod q := fun i => otMul2SenderPairs (xI ⟨0, h0⟩) r i (xI ⟨1, h1⟩ i)
        return fun i => otMul2BitsView i.val (xI i) r t
      else do
        let r ← ProbComp.sampleAdditiveShares k (yI ⟨0, h0⟩)
        return fun i => otMul2BitsView i.val (xI i) r (fun _ => 0)
    else
      if h1 : (1 : Fin 2) ∈ I then do
        let t ← ProbComp.sampleAdditiveShares k (yI ⟨1, h1⟩)
        return fun i => otMul2BitsView i.val (xI i) (fun _ => 0) t
      else
        pure fun i => otMul2BitsView i.val (xI i) (fun _ => 0) (fun _ => 0)

private instance instFintypeOTMultCoins (k q : ℕ) [NeZero q] (i : Fin 2) :
    Fintype (OTMultCoins k q i) :=
  Fin.cases (inferInstanceAs (Fintype (Fin k → ZMod q))) (fun _ => inferInstanceAs (Fintype Unit)) i

private theorem eval_pi_otMul2Coins (k q : ℕ) [NeZero q] :
    ProbComp.eval (OracleComp.pi (otMul2BitsProtocol k q).sampleCoins) =
      (PMF.uniformOfFintype (Fin k → ZMod q)).map otMul2Coins := by
  classical
  ext c
  rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.map_apply]
  have hc : c = otMul2Coins (c 0) := by
    ext i
    fin_cases i <;> rfl
  have h0 : ProbComp.eval ((otMul2BitsProtocol k q).sampleCoins 0) (c 0) =
      PMF.uniformOfFintype (Fin k → ZMod q) (c 0) :=
    congrFun (congrArg DFunLike.coe (ProbComp.eval_uniform (α := Fin k → ZMod q))) (c 0)
  have h1 : ProbComp.eval ((otMul2BitsProtocol k q).sampleCoins 1) (c 1) = 1 :=
    PMF.pure_apply_self ()
  rw [h0, h1, mul_one]
  symm
  let r₀ : Fin k → ZMod q := c 0
  rw [tsum_eq_single r₀]
  · simp only [r₀, ← hc, ↓reduceIte]
  · intro r hr
    have hne : c ≠ otMul2Coins r := fun h => hr (congrFun h 0).symm
    simp [hne]

private theorem evalWith_otMul2BitsProtocol (k q : ℕ) [NeZero q]
    (x : (i : Fin 2) → OTMultBitsIn k q i) :
    (otMul2BitsProtocol k q).evalWith (batchOTWorld k (ZMod q)) x =
      (PMF.uniformOfFintype (Fin k → ZMod q)).map fun r =>
        let t : Fin k → ZMod q := fun i => otMul2SenderPairs (x 0) r i (x 1 i)
        let y : Fin 2 → ZMod q := Fin.cases (∑ i : Fin k, r i) (fun _ => ∑ i : Fin k, t i)
        (fun i => otMul2BitsView i (x i) r t, y) := by
  rw [Protocol.evalWith_eq, eval_pi_otMul2Coins]
  simp only [pmf_norm, Protocol.outputOfView, otMul2BitsProtocol, batchOTWorld,
    Steps.evalWith_oracle, Steps.evalWith_done, Steps.outputAt]
  refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin k → ZMod q))) (funext fun r => ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      fin_cases s
      · rfl
      · simp at hs
    · refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      fin_cases s
      · simp at hs
      · rfl
  · fin_cases i <;> rfl

/-- **Perfect semi-honest security of `otMul2BitsProtocol`:** for every `[NeZero q]`, every
`[NeZero k]`, and every static coalition `I : Finset (Fin 2)`, `otMul2BitsProtocol k q` realizes
`otMul2BitsFunctionality k q` in `batchOTWorld k (ZMod q)`. -/
theorem perfectSemiHonestPrivate_otMul2Bits (k q : ℕ) [NeZero q] [NeZero k] :
    PerfectSemiHonestPrivate (otMul2BitsProtocol k q)
      (batchOTWorld k (ZMod q)) (otMul2BitsFunctionality k q) (otMul2BitsSim k q) := by
  intro I x
  let a : ZMod q := x 0
  let bits : BitString k := x 1
  let target : ZMod q := a * (BitString.equivFin k bits : ℕ)
  rw [eval_idealJoint, otMul2BitsFunctionality, ProbComp.eval_sampleAdditiveShares_two,
    Protocol.realJoint, evalWith_otMul2BitsProtocol, PMF.bind_map, PMF.map_comp]
  have hsum1 : ∀ r : Fin k → ZMod q,
      (∑ i : Fin k, otMul2SenderPairs a r i (bits i)) = target - ∑ i : Fin k, r i :=
    fun r => eq_sub_of_add_eq' (otMul2_correct a bits r)
  by_cases h0 : (0 : Fin 2) ∈ I
  · by_cases h1 : (1 : Fin 2) ∈ I
    · simp only [otMul2BitsSim, h0, h1, ↓reduceDIte, bind_pure_comp, ProbComp.eval_map,
        PMF.map_comp, Function.comp_def, Finset.restrict_def, Fin.cases_zero, Prod.map_apply, id_eq]
      have hsim := bind_uniform_sampleAdditiveShares_sub_map (k := k) (q := q) 0
        (fun r u₀ =>
          (fun i : I =>
            otMul2BitsView i.val (x i.val) r (fun j => otMul2SenderPairs a r j (bits j)),
           fun i : Fin 2 => Fin.cases (motive := fun _ => ZMod q) u₀ (fun _ => target - u₀) i))
      simp only [sub_zero, zero_add] at hsim
      rw [hsim]
      refine congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (funext fun i => ?_))
      fin_cases i
      · rfl
      · exact (hsum1 r).symm
    · simp only [otMul2BitsSim, h0, h1, ↓reduceDIte, bind_pure_comp, ProbComp.eval_map,
        PMF.map_comp, Function.comp_def, Finset.restrict_def, Fin.cases_zero, Prod.map_apply, id_eq]
      have hsim := bind_uniform_sampleAdditiveShares_sub_map (k := k) (q := q) 0
        (fun r u₀ =>
          (fun i : I => otMul2BitsView i.val (x i.val) r (fun _ => 0),
           fun i : Fin 2 => Fin.cases (motive := fun _ => ZMod q) u₀ (fun _ => target - u₀) i))
      simp only [sub_zero, zero_add] at hsim
      rw [hsim]
      refine congrArg (PMF.map · _) (funext fun r => Prod.ext (funext fun ⟨i, hi⟩ => ?_)
        (funext fun i => ?_))
      · fin_cases i
        · exact otMul2BitsView_zero_congr (x 0) r _ _
        · exact (h1 hi).elim
      · fin_cases i
        · rfl
        · exact (hsum1 r).symm
  · by_cases h1 : (1 : Fin 2) ∈ I
    · simp only [otMul2BitsSim, h0, h1, ↓reduceDIte, bind_pure_comp, ProbComp.eval_map,
        PMF.map_comp, Function.comp_def, Finset.restrict_def, Prod.map_apply, id_eq]
      have hsim := bind_uniform_sampleAdditiveShares_target_sub_eq_map_mask (k := k) (q := q)
        a bits target 0
        (fun t u₀ =>
          (fun i : I => otMul2BitsView i.val (x i.val) (fun _ => 0) t,
           fun i : Fin 2 => Fin.cases (motive := fun _ => ZMod q) u₀ (fun _ => target - u₀) i))
        (fun r =>
          (fun i : I =>
            otMul2BitsView i.val (x i.val) r (fun j => otMul2SenderPairs a r j (bits j)),
           fun i : Fin 2 => Fin.cases (motive := fun _ => ZMod q) (∑ j : Fin k, r j)
             (fun _ => ∑ j : Fin k, otMul2SenderPairs a r j (bits j)) i))
        fun t => by
          refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun i => ?_)
          · fin_cases i
            · exact (h0 hi).elim
            · change otMul2BitsView 1 (x 1) (fun _ => 0) t =
                otMul2BitsView 1 (x 1) (otMul2MaskEquiv a bits t)
                  (fun j => otMul2SenderPairs a (otMul2MaskEquiv a bits t) j (bits j))
              rw [otMul2SenderPairs_maskEquiv]
              rfl
          · fin_cases i
            · simpa [target] using (otMul2Share0_maskEquiv a bits t).symm
            · dsimp only
              rw [sub_sub_cancel, zero_add, otMul2SenderPairs_maskEquiv]
              rfl
      have hfc1 : ∀ (u v : ZMod q),
          Fin.cases (motive := fun _ => ZMod q) u (fun _ => v) (1 : Fin 2) = v :=
        fun _ _ => rfl
      simpa only [sub_zero, hfc1] using hsim
    · simp only [otMul2BitsSim, h0, h1, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_map,
        Function.comp_def, Finset.restrict_def, Prod.map_apply, id_eq]
      change (PMF.uniformOfFintype (ZMod q)).map _ = _
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_sum (ι := Fin k) (G := ZMod q)
        Finset.univ Finset.univ_nonempty, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun r => Prod.ext (funext fun ⟨i, hi⟩ => ?_)
        (funext fun i => ?_))
      · fin_cases i
        · exact (h0 hi).elim
        · exact (h1 hi).elim
      · fin_cases i
        · rfl
        · exact (hsum1 r).symm

/-! #### Specialization to `ZMod q × ZMod q` via `Protocol.mapInput` -/

/-- Ideal 2-party multiplication functionality over `ZMod q`: given `(a, b) : ZMod q × ZMod q`,
samples uniform additive shares of `a * b`. -/
noncomputable def otMul2Functionality (q : ℕ) [NeZero q] :
    Functionality 2 (fun _ => ZMod q) (fun _ => ZMod q) :=
  fun x => ProbComp.sampleAdditiveShares 2 (x 0 * x 1)

/-- Embed `fun _ => ZMod q` into `OTMultBitsIn (otBitWidth q) q` by decomposing Party `1`'s input
with `zmodToBits`. -/
private def otMul2EmbedIn {q : ℕ} (i : Fin 2) (xi : ZMod q) :
    OTMultBitsIn (otBitWidth q) q i :=
  Fin.cases (motive := fun i => ZMod q → OTMultBitsIn (otBitWidth q) q i)
    (fun a => a)
    (fun j => Fin.cases
      (motive := fun j => ZMod q → OTMultBitsIn (otBitWidth q) q j.succ)
      zmodToBits (fun l => l.elim0) j)
    i xi

/-- Gilboa-style 2-party multiplication protocol over `ZMod q` in
`batchOTWorld (otBitWidth q) (ZMod q)`: Party `1` decomposes its input `b : ZMod q` via
`zmodToBits b` and executes `otMul2BitsProtocol`. -/
noncomputable def otMul2Protocol (q : ℕ) [NeZero q] :
    Protocol 2 (batchOTSpec (otBitWidth q) (ZMod q)) (otMul2Schedule (otBitWidth q) q)
      (fun _ => ZMod q) (OTMultCoins (otBitWidth q) q) (fun _ => ZMod q) :=
  (otMul2BitsProtocol (otBitWidth q) q).mapInput otMul2EmbedIn

/-- Coalition simulator for `otMul2Protocol`. -/
noncomputable def otMul2Sim (q : ℕ) [NeZero q] :
    (I : Finset (Fin 2)) →
      CoalitionSimulator (otMul2Schedule (otBitWidth q) q) (fun _ => ZMod q)
        (OTMultCoins (otBitWidth q) q) (fun _ => ZMod q) I :=
  mapInputSim otMul2EmbedIn (otMul2BitsSim (otBitWidth q) q)

/-- **Perfect semi-honest security of `otMul2Protocol`:** for every `q > 1` (`0 < otBitWidth q`)
and every static coalition `I : Finset (Fin 2)`, `otMul2Protocol q` realizes `otMul2Functionality q`
in `batchOTWorld (otBitWidth q) (ZMod q)`. -/
theorem perfectSemiHonestPrivate_otMul2 (q : ℕ) [NeZero q] (hq : 1 < q) :
    PerfectSemiHonestPrivate (otMul2Protocol q)
      (batchOTWorld (otBitWidth q) (ZMod q)) (otMul2Functionality q) (otMul2Sim q) := by
  have : NeZero (otBitWidth q) := ⟨Nat.ne_of_gt (Nat.clog_pos one_lt_two hq)⟩
  dsimp only [otMul2Protocol, otMul2Sim]
  convert (perfectSemiHonestPrivate_otMul2Bits (otBitWidth q) q).mapInput
    (enc := otMul2EmbedIn) using 1
  funext x
  have h0 : otMul2EmbedIn (q := q) 0 (x 0) = x 0 := rfl
  have h1 : otMul2EmbedIn (q := q) 1 (x 1) = zmodToBits (x 1) := rfl
  simp [otMul2Functionality, otMul2BitsFunctionality, h0, h1]

/-! ### 3. Symmetric additive-share multiplication (`shareMulFromOT`) -/

/-- Local output share in symmetric 2-party additive-share multiplication from two instances of
`otMul2`: `a_i * b_i + ∑ j, r_i j + ∑ j, t_i j`. -/
@[expose] def shareMulFromOTOut {q : ℕ} (xy : ZMod q × ZMod q)
    (r t : Fin (otBitWidth q) → ZMod q) : ZMod q :=
  xy.1 * xy.2 + (∑ i : Fin (otBitWidth q), r i) + ∑ i : Fin (otBitWidth q), t i

/-- **Algebraic correctness of `shareMulFromOT`:** for all input shares `(a₀, b₀)`, `(a₁, b₁)`
and all mask vectors `r₀, r₁ : Fin (otBitWidth q) → ZMod q`, the output shares `c₀, c₁` sum
identically to `(a₀ + a₁) * (b₀ + b₁)`. -/
theorem shareMulFromOT_correct {q : ℕ} [NeZero q] (xy₀ xy₁ : ZMod q × ZMod q)
    (r₀ r₁ : Fin (otBitWidth q) → ZMod q) :
    let t₁ := fun i => otMul2SenderPairs xy₀.1 r₀ i (zmodToBits xy₁.2 i)
    let t₀ := fun i => otMul2SenderPairs xy₁.1 r₁ i (zmodToBits xy₀.2 i)
    shareMulFromOTOut xy₀ r₀ t₀ + shareMulFromOTOut xy₁ r₁ t₁ =
      (xy₀.1 + xy₁.1) * (xy₀.2 + xy₁.2) := by
  intro t₁ t₀
  dsimp only [shareMulFromOTOut]
  have h01 := otMul2ZMod_correct xy₀.1 xy₁.2 r₀
  have h10 := otMul2ZMod_correct xy₁.1 xy₀.2 r₁
  linear_combination h01 + h10

private theorem shareMulFromOTOut_maskEquiv {q : ℕ} [NeZero q] (xy₀ xy₁ : ZMod q × ZMod q)
    (r₀ t₀ : Fin (otBitWidth q) → ZMod q) :
    (xy₀.1 + xy₁.1) * (xy₀.2 + xy₁.2) - shareMulFromOTOut xy₀ r₀ t₀ =
      shareMulFromOTOut xy₁ (otMul2MaskEquiv xy₁.1 (zmodToBits xy₀.2) t₀)
        (fun i => otMul2SenderPairs xy₀.1 r₀ i (zmodToBits xy₁.2 i)) := by
  have h := shareMulFromOT_correct xy₀ xy₁ r₀ (otMul2MaskEquiv xy₁.1 (zmodToBits xy₀.2) t₀)
  dsimp only at h
  rw [otMul2SenderPairs_maskEquiv] at h
  exact (eq_sub_of_add_eq' h).symm

/-- Schedule for `shareMulFromOTProtocol`: two sequential invocations of `batchOTSpec` with
roles `(0, 1)` and `(1, 0)`. -/
@[expose, reducible] def shareMulFromOTSchedule (q : ℕ) :
    Schedule 2 (batchOTSpec (otBitWidth q) (ZMod q)) :=
  [.oracle () (Function.Embedding.refl (Fin 2)), .oracle () ⟨Fin.rev, Fin.rev_injective⟩]

/-- Round-0 oracle query for `shareMulFromOTProtocol` (`a₀ * b₁`). -/
private def shareMulFromOTQuery0 {q : ℕ}
    (s : Fin ((batchOTSpec (otBitWidth q) (ZMod q)).arity ()))
    (st : (ZMod q × ZMod q) × (Fin (otBitWidth q) → ZMod q)) :
    (batchOTSpec (otBitWidth q) (ZMod q)).Query () s :=
  Fin.cases
    (motive := fun s =>
      (ZMod q × ZMod q) × (Fin (otBitWidth q) → ZMod q) →
        (batchOTSpec (otBitWidth q) (ZMod q)).Query () s)
    (fun ((a, _), r) => otMul2SenderPairs a r)
    (fun j => Fin.cases
      (motive := fun j =>
        (ZMod q × ZMod q) × (Fin (otBitWidth q) → ZMod q) →
          (batchOTSpec (otBitWidth q) (ZMod q)).Query () j.succ)
      (fun ((_, b), _) => zmodToBits b) (fun l => l.elim0) j)
    s st

/-- Round-1 oracle query for `shareMulFromOTProtocol` (`a₁ * b₀`). -/
private def shareMulFromOTQuery1 {q : ℕ}
    (s : Fin ((batchOTSpec (otBitWidth q) (ZMod q)).arity ()))
    (st : ((ZMod q × ZMod q) × (Fin (otBitWidth q) → ZMod q)) ×
      (Round.oracle (spec := batchOTSpec (otBitWidth q) (ZMod q)) ()
        (Function.Embedding.refl (Fin 2))).Received
          ((⟨Fin.rev, Fin.rev_injective⟩ : Fin 2 ↪ Fin 2) s)) :
    (batchOTSpec (otBitWidth q) (ZMod q)).Query () s :=
  Fin.cases
    (motive := fun s =>
      ((ZMod q × ZMod q) × (Fin (otBitWidth q) → ZMod q)) ×
        (Round.oracle (spec := batchOTSpec (otBitWidth q) (ZMod q)) ()
          (Function.Embedding.refl (Fin 2))).Received
            ((⟨Fin.rev, Fin.rev_injective⟩ : Fin 2 ↪ Fin 2) s) →
        (batchOTSpec (otBitWidth q) (ZMod q)).Query () s)
    (fun (((a, _), r), _) => otMul2SenderPairs a r)
    (fun j => Fin.cases
      (motive := fun j =>
        ((ZMod q × ZMod q) × (Fin (otBitWidth q) → ZMod q)) ×
          (Round.oracle (spec := batchOTSpec (otBitWidth q) (ZMod q)) ()
            (Function.Embedding.refl (Fin 2))).Received
              ((⟨Fin.rev, Fin.rev_injective⟩ : Fin 2 ↪ Fin 2) j.succ) →
          (batchOTSpec (otBitWidth q) (ZMod q)).Query () j.succ)
      (fun (((_, b), _), _) => zmodToBits b) (fun l => l.elim0) j)
    s st

/-- Output extraction for `shareMulFromOTProtocol`. -/
private def shareMulFromOTOutput {q : ℕ} (i : Fin 2)
    (st : (((ZMod q × ZMod q) × (Fin (otBitWidth q) → ZMod q)) ×
      (Round.oracle (spec := batchOTSpec (otBitWidth q) (ZMod q)) ()
        (Function.Embedding.refl (Fin 2))).Received i) ×
      (Round.oracle (spec := batchOTSpec (otBitWidth q) (ZMod q)) ()
        ⟨Fin.rev, Fin.rev_injective⟩).Received i) : ZMod q :=
  Fin.cases
    (motive := fun i =>
      (((ZMod q × ZMod q) × (Fin (otBitWidth q) → ZMod q)) ×
        (Round.oracle (spec := batchOTSpec (otBitWidth q) (ZMod q)) ()
          (Function.Embedding.refl (Fin 2))).Received i) ×
        (Round.oracle (spec := batchOTSpec (otBitWidth q) (ZMod q)) ()
          ⟨Fin.rev, Fin.rev_injective⟩).Received i → ZMod q)
    (fun (((xy, r), _), rec1) => shareMulFromOTOut xy r (rec1 1 rfl))
    (fun j => Fin.cases
      (motive := fun j =>
        (((ZMod q × ZMod q) × (Fin (otBitWidth q) → ZMod q)) ×
          (Round.oracle (spec := batchOTSpec (otBitWidth q) (ZMod q)) ()
            (Function.Embedding.refl (Fin 2))).Received j.succ) ×
          (Round.oracle (spec := batchOTSpec (otBitWidth q) (ZMod q)) ()
            ⟨Fin.rev, Fin.rev_injective⟩).Received j.succ → ZMod q)
      (fun (((xy, r), rec0), _) => shareMulFromOTOut xy r (rec0 1 rfl))
      (fun l => l.elim0) j)
    i st

/-- Symmetric 2-party shared multiplication protocol over `ZMod q` in
`batchOTWorld (otBitWidth q) (ZMod q)`, realizing `sharedMulFunctionality 2`. -/
noncomputable def shareMulFromOTProtocol (q : ℕ) [NeZero q] :
    Protocol 2 (batchOTSpec (otBitWidth q) (ZMod q)) (shareMulFromOTSchedule q)
      (fun _ => ZMod q × ZMod q) (fun _ => Fin (otBitWidth q) → ZMod q) (fun _ => ZMod q) where
  sampleCoins _ := ProbComp.uniform (Fin (otBitWidth q) → ZMod q)
  steps := .oracle shareMulFromOTQuery0 (.oracle shareMulFromOTQuery1 (.done shareMulFromOTOutput))

/-- Construct Party `i`'s `PartyView` in `shareMulFromOTProtocol` from its input `xyi`, its own
coins `ri`, and its received OT answer vector `ti`. -/
private def shareMulFromOTView {q : ℕ} (i : Fin 2) (xyi : ZMod q × ZMod q)
    (ri ti : Fin (otBitWidth q) → ZMod q) :
    PartyView (fun _ => ZMod q × ZMod q) (fun _ => Fin (otBitWidth q) → ZMod q)
      (shareMulFromOTSchedule q) i where
  input := xyi
  coins := ri
  received :=
    (fun s hs =>
      Fin.cases (motive := fun s => s = i → (batchOTSpec (otBitWidth q) (ZMod q)).Answer () s)
        (fun _ => ())
        (fun j => Fin.cases
          (motive := fun j => j.succ = i → (batchOTSpec (otBitWidth q) (ZMod q)).Answer () j.succ)
          (fun _ => ti) (fun l => l.elim0) j)
        s hs,
     (fun s hs =>
      Fin.cases (motive := fun s => Fin.rev s = i →
          (batchOTSpec (otBitWidth q) (ZMod q)).Answer () s)
        (fun _ => ())
        (fun j => Fin.cases
          (motive := fun j => Fin.rev j.succ = i →
            (batchOTSpec (otBitWidth q) (ZMod q)).Answer () j.succ)
          (fun _ => ti) (fun l => l.elim0) j)
        s hs, ()))

/-- Coalition simulator for `shareMulFromOTProtocol` against every static coalition
`I : Finset (Fin 2)`. -/
noncomputable def shareMulFromOTSim (q : ℕ) [NeZero q] (I : Finset (Fin 2)) :
    CoalitionSimulator (shareMulFromOTSchedule q) (fun _ => ZMod q × ZMod q)
      (fun _ => Fin (otBitWidth q) → ZMod q) (fun _ => ZMod q) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let r₁ ← ProbComp.uniform (Fin (otBitWidth q) → ZMod q)
        let t₀ : Fin (otBitWidth q) → ZMod q :=
          fun i => otMul2SenderPairs (xI ⟨1, h1⟩).1 r₁ i (zmodToBits (xI ⟨0, h0⟩).2 i)
        let r₀ ← ProbComp.sampleAdditiveShares (otBitWidth q)
          (yI ⟨0, h0⟩ - ((xI ⟨0, h0⟩).1 * (xI ⟨0, h0⟩).2 + ∑ i : Fin (otBitWidth q), t₀ i))
        let t₁ : Fin (otBitWidth q) → ZMod q :=
          fun i => otMul2SenderPairs (xI ⟨0, h0⟩).1 r₀ i (zmodToBits (xI ⟨1, h1⟩).2 i)
        return fun i =>
          Fin.cases
            (motive := fun j => (hj : j ∈ I) →
              PartyView (fun _ => ZMod q × ZMod q) (fun _ => Fin (otBitWidth q) → ZMod q)
                (shareMulFromOTSchedule q) j)
            (fun _ => shareMulFromOTView 0 (xI ⟨0, h0⟩) r₀ t₀)
            (fun j => Fin.cases
              (motive := fun j => (hj : j.succ ∈ I) →
                PartyView (fun _ => ZMod q × ZMod q) (fun _ => Fin (otBitWidth q) → ZMod q)
                  (shareMulFromOTSchedule q) j.succ)
              (fun _ => shareMulFromOTView 1 (xI ⟨1, h1⟩) r₁ t₁)
              (fun l => l.elim0) j)
            i.val i.property
      else do
        let r₀ ← ProbComp.uniform (Fin (otBitWidth q) → ZMod q)
        let t₀ ← ProbComp.sampleAdditiveShares (otBitWidth q)
          (yI ⟨0, h0⟩ - ((xI ⟨0, h0⟩).1 * (xI ⟨0, h0⟩).2 + ∑ i : Fin (otBitWidth q), r₀ i))
        return fun i => shareMulFromOTView i.val (xI i) r₀ t₀
    else
      if h1 : (1 : Fin 2) ∈ I then do
        let r₁ ← ProbComp.uniform (Fin (otBitWidth q) → ZMod q)
        let t₁ ← ProbComp.sampleAdditiveShares (otBitWidth q)
          (yI ⟨1, h1⟩ - ((xI ⟨1, h1⟩).1 * (xI ⟨1, h1⟩).2 + ∑ i : Fin (otBitWidth q), r₁ i))
        return fun i => shareMulFromOTView i.val (xI i) r₁ t₁
      else
        pure fun i => shareMulFromOTView i.val (xI i) (fun _ => 0) (fun _ => 0)

private theorem eval_pi_shareMulFromOTCoins (q : ℕ) [NeZero q] :
    ProbComp.eval (OracleComp.pi (shareMulFromOTProtocol q).sampleCoins) =
      (PMF.uniformOfFintype ((Fin (otBitWidth q) → ZMod q) × (Fin (otBitWidth q) → ZMod q))).map
        (fun p i => Fin.cases p.1 (fun _ => p.2) i) := by
  let e :
      ((Fin (otBitWidth q) → ZMod q) × (Fin (otBitWidth q) → ZMod q)) ≃
        (Fin 2 → Fin (otBitWidth q) → ZMod q) :=
    { toFun := fun p i => Fin.cases p.1 (fun _ => p.2) i
      invFun := fun c => (c 0, c 1)
      left_inv := fun _ => rfl
      right_inv := fun c => funext fun i => by fin_cases i <;> rfl }
  simp only [shareMulFromOTProtocol, ProbComp.eval_pi, ProbComp.eval_uniform]
  rw [PMF.pi_uniformOfFintype (α := fun _ : Fin 2 => Fin (otBitWidth q) → ZMod q)]
  exact (PMF.uniformOfFintype_map_equiv e).symm

private theorem evalWith_shareMulFromOTProtocol (q : ℕ) [NeZero q]
    (x : Fin 2 → ZMod q × ZMod q) :
    (shareMulFromOTProtocol q).evalWith (batchOTWorld (otBitWidth q) (ZMod q)) x =
      (PMF.uniformOfFintype
        ((Fin (otBitWidth q) → ZMod q) × (Fin (otBitWidth q) → ZMod q))).map fun p =>
        let t₁ : Fin (otBitWidth q) → ZMod q :=
          fun i => otMul2SenderPairs (x 0).1 p.1 i (zmodToBits (x 1).2 i)
        let t₀ : Fin (otBitWidth q) → ZMod q :=
          fun i => otMul2SenderPairs (x 1).1 p.2 i (zmodToBits (x 0).2 i)
        let views : (i : Fin 2) → PartyView (fun _ => ZMod q × ZMod q)
            (fun _ => Fin (otBitWidth q) → ZMod q) (shareMulFromOTSchedule q) i :=
          fun i => shareMulFromOTView i (x i)
            (Fin.cases p.1 (fun _ => p.2) i)
            (Fin.cases t₀ (fun _ => t₁) i)
        let y : Fin 2 → ZMod q :=
          Fin.cases (shareMulFromOTOut (x 0) p.1 t₀)
            (fun _ => shareMulFromOTOut (x 1) p.2 t₁)
        (views, y) := by
  rw [Protocol.evalWith_eq, eval_pi_shareMulFromOTCoins]
  simp only [pmf_norm, Protocol.outputOfView, shareMulFromOTProtocol, batchOTWorld,
    Steps.evalWith_oracle, Steps.evalWith_done, Steps.outputAt]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · refine Round.received_oracle_ext fun s hs => ?_
        fin_cases s
        · rfl
        · simp at hs
      · refine Round.received_oracle_ext fun s hs => ?_
        fin_cases s
        · simp at hs
        · rfl
    · refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · refine Round.received_oracle_ext fun s hs => ?_
        fin_cases s
        · simp at hs
        · rfl
      · refine Round.received_oracle_ext fun s hs => ?_
        fin_cases s
        · rfl
        · simp at hs
  · fin_cases i <;> rfl

/-- **Perfect semi-honest security of `shareMulFromOTProtocol`:** for every `q > 1`
(`0 < otBitWidth q`) and every static coalition `I : Finset (Fin 2)`,
`shareMulFromOTProtocol q` realizes `sharedMulFunctionality 2` in
`batchOTWorld (otBitWidth q) (ZMod q)`. -/
theorem perfectSemiHonestPrivate_shareMulFromOT (q : ℕ) [NeZero q] (hq : 1 < q) :
    PerfectSemiHonestPrivate (shareMulFromOTProtocol q)
      (batchOTWorld (otBitWidth q) (ZMod q)) (sharedMulFunctionality 2)
      (shareMulFromOTSim q) := by
  have : NeZero (otBitWidth q) := ⟨Nat.ne_of_gt (Nat.clog_pos one_lt_two hq)⟩
  intro I x
  let target : ZMod q := (∑ i : Fin 2, (x i).1) * (∑ i : Fin 2, (x i).2)
  have htarget : target = ((x 0).1 + (x 1).1) * ((x 0).2 + (x 1).2) := by
    simp [target, Fin.sum_univ_two]
  have hcorr : ∀ r₀ r₁ : Fin (otBitWidth q) → ZMod q,
      shareMulFromOTOut (x 0) r₀ (fun i => otMul2SenderPairs (x 1).1 r₁ i (zmodToBits (x 0).2 i)) +
        shareMulFromOTOut (x 1) r₁
          (fun i => otMul2SenderPairs (x 0).1 r₀ i (zmodToBits (x 1).2 i)) = target := by
    intro r₀ r₁
    rw [htarget]
    exact shareMulFromOT_correct (x 0) (x 1) r₀ r₁
  let t₀Of (r₁ : Fin (otBitWidth q) → ZMod q) : Fin (otBitWidth q) → ZMod q :=
    fun k => otMul2SenderPairs (x 1).1 r₁ k (zmodToBits (x 0).2 k)
  let shift₀Of (r₁ : Fin (otBitWidth q) → ZMod q) : ZMod q :=
    (x 0).1 * (x 0).2 + ∑ k : Fin (otBitWidth q), t₀Of r₁ k
  have hc₀_eq : ∀ r₀ r₁ : Fin (otBitWidth q) → ZMod q,
      shift₀Of r₁ + ∑ k : Fin (otBitWidth q), r₀ k = shareMulFromOTOut (x 0) r₀ (t₀Of r₁) := by
    intro r₀ r₁
    dsimp only [shift₀Of, shareMulFromOTOut]
    ring
  rw [eval_idealJoint, sharedMulFunctionality, ProbComp.eval_sampleAdditiveShares_two,
    Protocol.realJoint, evalWith_shareMulFromOTProtocol, PMF.bind_map, PMF.map_comp]
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_equiv (Equiv.prodComm _ _), PMF.map_comp,
      ← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  by_cases h0 : (0 : Fin 2) ∈ I
  · by_cases h1 : (1 : Fin 2) ∈ I
    · simp only [shareMulFromOTSim, h0, h1, ↓reduceDIte, bind_pure_comp, ProbComp.eval_bind,
        ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_bind, PMF.map_comp, Function.comp_def,
        Finset.restrict_def, Fin.cases_zero, Prod.map_apply, id_eq]
      conv_lhs => rw [PMF.bind_comm]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin (otBitWidth q) → ZMod q)))
        (funext fun r₁ => ?_)
      rw [bind_uniform_sampleAdditiveShares_sub_map (k := otBitWidth q) (q := q) (shift₀Of r₁)]
      refine congrArg (PMF.map · _) (funext fun r₀ => Prod.ext (funext fun ⟨i, hi⟩ => ?_)
        (funext fun i => ?_))
      · fin_cases i <;> rfl
      · fin_cases i
        · exact hc₀_eq r₀ r₁
        · dsimp only
          rw [hc₀_eq r₀ r₁]
          exact (eq_sub_of_add_eq' (hcorr r₀ r₁)).symm
    · simp only [shareMulFromOTSim, h0, h1, ↓reduceDIte, bind_pure_comp, ProbComp.eval_bind,
        ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_bind, PMF.map_comp, Function.comp_def,
        Finset.restrict_def, Fin.cases_zero, Prod.map_apply, id_eq]
      conv_lhs => rw [PMF.bind_comm]
      conv_rhs =>
        simp only [PMF.map]
        rw [PMF.bind_comm]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin (otBitWidth q) → ZMod q)))
        (funext fun r₀ => ?_)
      apply bind_uniform_sampleAdditiveShares_sub_eq_map_mask (k := otBitWidth q) (q := q)
        (x 1).1 (zmodToBits (x 0).2) ((x 0).1 * (x 0).2 + ∑ i : Fin (otBitWidth q), r₀ i)
      intro t₀
      refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun i => ?_)
      · fin_cases i
        · simp [otMul2SenderPairs_maskEquiv]
        · exact (h1 hi).elim
      · fin_cases i
        · simp [shareMulFromOTOut, otMul2SenderPairs_maskEquiv]
        · change target - shareMulFromOTOut (x 0) r₀ t₀ = _
          rw [htarget]
          exact shareMulFromOTOut_maskEquiv (x 0) (x 1) r₀ t₀
  · by_cases h1 : (1 : Fin 2) ∈ I
    · simp only [shareMulFromOTSim, h0, h1, ↓reduceDIte, bind_pure_comp, ProbComp.eval_bind,
        ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_bind, PMF.map_comp, Function.comp_def,
        Finset.restrict_def, Prod.map_apply, id_eq]
      conv_lhs => rw [PMF.bind_comm]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin (otBitWidth q) → ZMod q)))
        (funext fun r₁ => ?_)
      apply bind_uniform_sampleAdditiveShares_target_sub_eq_map_mask (k := otBitWidth q) (q := q)
        (x 0).1 (zmodToBits (x 1).2) target ((x 1).1 * (x 1).2 + ∑ i : Fin (otBitWidth q), r₁ i)
      intro t₁
      refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun i => ?_)
      · fin_cases i
        · exact (h0 hi).elim
        · change shareMulFromOTView 1 (x 1) r₁ t₁ =
            shareMulFromOTView 1 (x 1) r₁
              (fun i => otMul2SenderPairs (x 0).1
                (otMul2MaskEquiv (x 0).1 (zmodToBits (x 1).2) t₁) i (zmodToBits (x 1).2 i))
          rw [otMul2SenderPairs_maskEquiv]
      · fin_cases i
        · change target - shareMulFromOTOut (x 1) r₁ t₁ = _
          rw [htarget, add_comm (x 0).1, add_comm (x 0).2]
          exact shareMulFromOTOut_maskEquiv (x 1) (x 0) r₁ t₁
        · change target - (target - shareMulFromOTOut (x 1) r₁ t₁) =
            shareMulFromOTOut (x 1) r₁
              (fun i => otMul2SenderPairs (x 0).1
                (otMul2MaskEquiv (x 0).1 (zmodToBits (x 1).2) t₁) i (zmodToBits (x 1).2 i))
          rw [sub_sub_cancel, otMul2SenderPairs_maskEquiv]
    · simp only [shareMulFromOTSim, h0, h1, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_map,
        Function.comp_def, Finset.restrict_def, Prod.map_apply, id_eq]
      refine (PMF.bind_const (PMF.uniformOfFintype (Fin (otBitWidth q) → ZMod q)) _).symm.trans ?_
      refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin (otBitWidth q) → ZMod q)))
        (funext fun r₁ => ?_)
      change (PMF.uniformOfFintype (ZMod q)).map _ =
        (PMF.uniformOfFintype (Fin (otBitWidth q) → ZMod q)).map _
      conv_lhs =>
        rw [← Cslib.Probability.PMF.uniformOfFintype_map_add_left (shift₀Of r₁),
          ← Cslib.Probability.PMF.uniformOfFintype_map_sum (ι := Fin (otBitWidth q))
            (G := ZMod q) Finset.univ Finset.univ_nonempty,
          PMF.map_comp, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun r₀ => Prod.ext (funext fun ⟨i, hi⟩ => ?_)
        (funext fun i => ?_))
      · fin_cases i
        · exact (h0 hi).elim
        · exact (h1 hi).elim
      · fin_cases i
        · exact hc₀_eq r₀ r₁
        · dsimp only [Function.comp_def]
          rw [hc₀_eq r₀ r₁]
          exact (eq_sub_of_add_eq' (hcorr r₀ r₁)).symm

/-! ### 4. Beaver multiplication triple generation (`tripleFromOTMul`) -/

/-- Local private coins for a party in `tripleFromOTMulProtocol q`: its additive triple mask
shares `a, b : ZMod q` and its batched-OT mask vector `otMask : Fin (otBitWidth q) → ZMod q`. -/
@[ext] structure TripleFromOTMulCoins (q : ℕ) where
  /-- Party's additive share of the first Beaver mask `a`. -/
  a : ZMod q
  /-- Party's additive share of the second Beaver mask `b`. -/
  b : ZMod q
  /-- Party's batched-OT mask vector for its sender role in `shareMulFromOTProtocol q`. -/
  otMask : Fin (otBitWidth q) → ZMod q
  deriving DecidableEq, Inhabited

instance instFintypeTripleFromOTMulCoins (q : ℕ) [NeZero q] :
    Fintype (TripleFromOTMulCoins q) :=
  Fintype.ofEquiv ((ZMod q × ZMod q) × (Fin (otBitWidth q) → ZMod q))
    { toFun := fun ((a, b), otMask) => ⟨a, b, otMask⟩
      invFun := fun c => ((c.a, c.b), c.otMask)
      left_inv := fun ((_, _), _) => rfl
      right_inv := fun _ => rfl }

/-- 2-party Beaver multiplication triple generation protocol over `ZMod q` in
`batchOTWorld (otBitWidth q) (ZMod q)`: each party samples uniform `TripleFromOTMulCoins q`
(`a`, `b`, `otMask`), runs `shareMulFromOTProtocol q` to obtain `c`, and outputs `⟨a, b, c⟩`. -/
noncomputable def tripleFromOTMulProtocol (q : ℕ) [NeZero q] :
    Protocol 2 (batchOTSpec (otBitWidth q) (ZMod q)) (shareMulFromOTSchedule q)
      (fun _ => Unit) (fun _ => TripleFromOTMulCoins q) (fun _ => Beaver.TripleShare (ZMod q)) where
  sampleCoins _ := ProbComp.uniform (TripleFromOTMulCoins q)
  steps :=
    .oracle
      (fun s (_, c) => shareMulFromOTQuery0 s ((c.a, c.b), c.otMask))
      (.oracle
        (fun s ((_, c), rec0) => shareMulFromOTQuery1 s (((c.a, c.b), c.otMask), rec0))
        (.done fun i (((_, c), rec0), rec1) =>
          let cShare := shareMulFromOTOutput i ((((c.a, c.b), c.otMask), rec0), rec1)
          ⟨c.a, c.b, cShare⟩))

/-- Coalition simulator for `tripleFromOTMulProtocol` against every static coalition
`I : Finset (Fin 2)`. -/
noncomputable def tripleFromOTMulSim (q : ℕ) [NeZero q] (I : Finset (Fin 2)) :
    CoalitionSimulator (shareMulFromOTSchedule q) (fun _ => Unit) (fun _ => TripleFromOTMulCoins q)
      (fun _ => Beaver.TripleShare (ZMod q)) I :=
  fun _ tI => do
    let vI ← shareMulFromOTSim q I (fun i => ((tI i).a, (tI i).b)) (fun i => (tI i).c)
    return fun i => ⟨(), ⟨(tI i).a, (tI i).b, (vI i).coins⟩, (vI i).received⟩

private theorem evalWith_tripleFromOTMulProtocol (q : ℕ) [NeZero q] :
    (tripleFromOTMulProtocol q).evalWith (batchOTWorld (otBitWidth q) (ZMod q)) (fun _ => ()) =
      (PMF.uniformOfFintype (Fin 2 → ZMod q × ZMod q)).bind fun ab =>
        ((shareMulFromOTProtocol q).evalWith (batchOTWorld (otBitWidth q) (ZMod q)) ab).map
          fun res =>
            (fun i => ⟨(), ⟨(ab i).1, (ab i).2, (res.1 i).coins⟩, (res.1 i).received⟩,
             fun i => ⟨(ab i).1, (ab i).2, res.2 i⟩) := by
  let eCoins :
      (Fin 2 → TripleFromOTMulCoins q) ≃
        ((Fin 2 → ZMod q × ZMod q) × (Fin 2 → Fin (otBitWidth q) → ZMod q)) :=
    { toFun := fun c => (fun i => ((c i).a, (c i).b), fun i => (c i).otMask)
      invFun := fun (ab, r) i => ⟨(ab i).1, (ab i).2, r i⟩
      left_inv := fun c => rfl
      right_inv := fun _ => rfl }
  have hcoins :
      ProbComp.eval (OracleComp.pi (tripleFromOTMulProtocol q).sampleCoins) =
        (PMF.uniformOfFintype (Fin 2 → ZMod q × ZMod q)).bind fun ab =>
          (ProbComp.eval (OracleComp.pi (shareMulFromOTProtocol q).sampleCoins)).map
            fun r i => ⟨(ab i).1, (ab i).2, r i⟩ := by
    have h1 : ProbComp.eval (OracleComp.pi (tripleFromOTMulProtocol q).sampleCoins) =
        PMF.uniformOfFintype (Fin 2 → TripleFromOTMulCoins q) := by
      simp only [tripleFromOTMulProtocol, ProbComp.eval_pi, ProbComp.eval_uniform,
        PMF.pi_uniformOfFintype]
    have h2 : ProbComp.eval (OracleComp.pi (shareMulFromOTProtocol q).sampleCoins) =
        PMF.uniformOfFintype (Fin 2 → Fin (otBitWidth q) → ZMod q) := by
      simp only [shareMulFromOTProtocol, ProbComp.eval_pi, ProbComp.eval_uniform]
      exact PMF.pi_uniformOfFintype (α := fun _ : Fin 2 => Fin (otBitWidth q) → ZMod q)
    rw [h1, h2, ← PMF.uniformOfFintype_map_equiv eCoins.symm, ← PMF.uniformOfFintype_prod,
      PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  rw [Protocol.evalWith_eq, hcoins]
  simp only [pmf_norm, Protocol.outputOfView, Protocol.evalWith_eq, tripleFromOTMulProtocol,
    shareMulFromOTProtocol, Steps.evalWith_oracle, Steps.evalWith_done, Steps.outputAt]

/-- Every supported execution of `tripleFromOTMulProtocol q` outputs valid
`Beaver.TripleShare (ZMod q)` shares in the support of `Beaver.beaverTripleFunctionality q 2`. -/
theorem mem_support_tripleFromOTMulProtocol (q : ℕ) [NeZero q]
    {res : ((i : Fin 2) → PartyView (fun _ => Unit) (fun _ => TripleFromOTMulCoins q)
      (shareMulFromOTSchedule q) i) × (Fin 2 → Beaver.TripleShare (ZMod q))}
    (hres : res ∈ ((tripleFromOTMulProtocol q).evalWith
      (batchOTWorld (otBitWidth q) (ZMod q)) (fun _ => ())).support) :
    res.2 ∈ (ProbComp.eval (Beaver.beaverTripleFunctionality q 2 (fun _ => ()))).support := by
  rw [evalWith_tripleFromOTMulProtocol, PMF.mem_support_bind_iff] at hres
  obtain ⟨ab, _, hres⟩ := hres
  rw [PMF.mem_support_map_iff] at hres
  obtain ⟨inner, hinner, rfl⟩ := hres
  rw [Beaver.mem_support_beaverTripleFunctionality_iff, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  rw [evalWith_shareMulFromOTProtocol, PMF.mem_support_map_iff] at hinner
  obtain ⟨p, _, rfl⟩ := hinner
  exact shareMulFromOT_correct (ab 0) (ab 1) p.1 p.2

/-- **Perfect semi-honest security of `tripleFromOTMulProtocol`:** for every `q > 1`
(`0 < otBitWidth q`) and every static coalition `I : Finset (Fin 2)`,
`tripleFromOTMulProtocol q` realizes `Beaver.beaverTripleFunctionality q 2` in
`batchOTWorld (otBitWidth q) (ZMod q)`. -/
theorem perfectSemiHonestPrivate_tripleFromOTMul (q : ℕ) [NeZero q] (hq : 1 < q) :
    PerfectSemiHonestPrivate (tripleFromOTMulProtocol q)
      (batchOTWorld (otBitWidth q) (ZMod q)) (Beaver.beaverTripleFunctionality q 2)
      (tripleFromOTMulSim q) := by
  intro I _
  rw [eval_idealJoint, Beaver.eval_beaverTripleFunctionality_eq_bind_sharedMul,
    Protocol.realJoint, evalWith_tripleFromOTMulProtocol, PMF.map_bind]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin 2 → ZMod q × ZMod q))) (funext fun ab => ?_)
  have hpriv := perfectSemiHonestPrivate_shareMulFromOT q hq I ab
  rw [eval_idealJoint, Protocol.realJoint] at hpriv
  have hmap := congrArg (PMF.map fun p :
      ((i : I) → PartyView (fun _ => ZMod q × ZMod q) (fun _ => Fin (otBitWidth q) → ZMod q)
        (shareMulFromOTSchedule q) i.val) × (Fin 2 → ZMod q) =>
      ((fun i : I => (⟨(), ⟨(ab i.val).1, (ab i.val).2, (p.1 i).coins⟩, (p.1 i).received⟩ :
          PartyView (fun _ => Unit) (fun _ => TripleFromOTMulCoins q)
            (shareMulFromOTSchedule q) i.val)),
       fun i : Fin 2 => (⟨(ab i).1, (ab i).2, p.2 i⟩ : Beaver.TripleShare (ZMod q)))) hpriv
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    Finset.restrict_def] at hmap
  simpa only [tripleFromOTMulSim, bind_pure_comp, ProbComp.eval_map, PMF.map_comp,
    Function.comp_def, Finset.restrict_def, Prod.mk.eta, Prod.map_apply, id_eq] using hmap

/-- For every proper coalition `I ≠ Finset.univ` (`q > 1`), the marginal distribution of `I`'s
generated `Beaver.TripleShare (ZMod q)` shares in `tripleFromOTMulProtocol q` is uniform on
`(i : I) → Beaver.TripleShare (ZMod q)`. -/
theorem eval_restrict_output_tripleFromOTMul (q : ℕ) [NeZero q] (hq : 1 < q)
    (I : Finset (Fin 2)) (hI : I ≠ Finset.univ) :
    ((tripleFromOTMulProtocol q).evalWith
      (batchOTWorld (otBitWidth q) (ZMod q)) (fun _ => ())).map
        (fun res => I.restrict res.2) =
      PMF.uniformOfFintype ((i : I) → Beaver.TripleShare (ZMod q)) := by
  have hpriv := perfectSemiHonestPrivate_tripleFromOTMul q hq I (fun _ => ())
  have hmarg := congrArg (PMF.map (fun p => I.restrict p.2)) hpriv
  simp only [idealJoint, Protocol.realJoint, pmf_norm, Prod.map, id_eq] at hmarg
  have hconst : ∀ y : Fin 2 → Beaver.TripleShare (ZMod q),
      ((ProbComp.eval (tripleFromOTMulSim q I (I.restrict fun _ => ()) (I.restrict y))).bind
        fun _ => PMF.pure (I.restrict y)) =
      PMF.pure (I.restrict y) := by
    intro y
    rw [PMF.bind_const]
  simp_rw [hconst] at hmarg
  rw [← hmarg]
  exact Beaver.eval_restrict_beaverTripleFunctionality I hI (fun _ => ())

end Cslib.Crypto.Protocols.MPC
