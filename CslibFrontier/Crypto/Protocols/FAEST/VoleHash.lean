/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.HashFamily
public import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Probability.HashFamily.Transport
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FAEST Universal Hashing (`voleHash`, `zkHashEval`, and `leafHash`)

Formalizes the three universal hash families of FAEST (`voleHashCore`/`voleHash`,
`zkHashCore`/`zkHashEval`, and `leafHash`), matching the two-branch polynomial construction over
`GF(2^λ)` and `GF(2^64)` with `B`-bit tail truncation and compressed prefix bit-width cap
`lHat ≤ 2^13` (`8192`) (intermediate AXU / universality building blocks toward #4987; hiding,
concrete AES/QuickSilver circuits, and signature reductions are not proved here).

**Input convention:** `voleHash` acts on `(x₀, x₁) : BitString lHat × (F₁ × G_B)`, where `x₀` is
the `lHat`-bit compressed input prefix hashed by `voleHashCore` and `x₁ : F₁ × G_B` is the
`(λ + B)`-bit additive blinding tail. For pairwise collision union bounds over `τ` repetitions,
compose `IsUniversalHash` directly with
`Cslib.Probability.IsUniversalHash.toOuterMeasure_not_injOn_le`
(`CslibFrontier/Probability/HashFamily/Collisions.lean`).

## Main definitions

* `Cslib.Crypto.FAEST.ceilDiv`, `Cslib.Crypto.FAEST.maxVoleHashBits`: block-count helper and
  `2 ^ 13 = 8192` compressed prefix bit-width cap.
* `Cslib.Crypto.FAEST.VoleHashParams`, `Cslib.Crypto.FAEST.VoleHashParams.Valid`: parameter record
  and validity predicate (`128 ≤ lambdaBits`, `subFieldBits = 64`, `tailBitsB ≤ 50`,
  `1 ≤ lHat ≤ 8192`).
* `Cslib.Crypto.FAEST.splitBlocks`: zero-padded bit-string partitioning into fixed-width blocks.
* `Cslib.Crypto.FAEST.VoleHashKey`, `Cslib.Crypto.FAEST.voleHashKeyEquiv`,
  `Cslib.Crypto.FAEST.voleHashCore`, `Cslib.Crypto.FAEST.voleHash`: two-branch universal hash
  `(r₀·h₀ + r₁·emb(h₁), trunc(r₂·h₀ + r₃·emb(h₁))) + x₁`.
* `Cslib.Crypto.FAEST.ZkHashKey`, `Cslib.Crypto.FAEST.zkHashKeyEquiv`,
  `Cslib.Crypto.FAEST.zkHashStep`, `Cslib.Crypto.FAEST.zkHashEval`,
  `Cslib.Crypto.FAEST.zkHashCore`, `Cslib.Crypto.FAEST.zkHashEvalKeyed`: streaming and keyed
  two-branch ZKHash interface.
* `Cslib.Crypto.FAEST.leafHash`: single-input LeafHash over an extension field `E`.

## Main results

* `Cslib.Crypto.FAEST.VoleHashParams.Valid.tailBitsB_le_lambdaBits`: valid parameters satisfy
  `tailBitsB ≤ lambdaBits`.
* `Cslib.Crypto.FAEST.splitBlocks_injective`, `Cslib.Crypto.FAEST.voleHashCore_add`: injectivity of
  zero-padded block splitting and `GF(2)`-linearity of `voleHashCore`.
* `Cslib.Crypto.FAEST.voleHash_preserves_voleCorrelation`,
  `Cslib.Crypto.FAEST.voleHash_full_preserves_voleCorrelation`,
  `Cslib.Crypto.FAEST.voleHash_bitCorrelation_preserves_vole`: linear IT-MAC correlation
  preservation through `voleHashCore` and full `voleHash`.
* `Cslib.Crypto.FAEST.voleHashCore_isDeltaUniversalHash_exact`,
  `Cslib.Crypto.FAEST.voleHashCore_isDeltaUniversalHash_singleBlock`,
  `Cslib.Crypto.FAEST.voleHashCore_isDeltaUniversalHash_spec`,
  `Cslib.Crypto.FAEST.voleHashCore_isDeltaUniversalHash_scaled`: exact, single-block, tight
  `2 ^ (-(λ + B)) + 2 ^ (-(λ + 51))`, and block-scaled `⌈lHat / λ⌉ * 2 ^ (-(λ + B))` AXU bounds.
* `Cslib.Crypto.FAEST.voleHash_isUniversalHash_of_axu`,
  `Cslib.Crypto.FAEST.voleHash_isUniversalHash_spec`,
  `Cslib.Crypto.FAEST.voleHash_isUniversalHash_scaled`: full-input universality bounds for
  `voleHash`.
* `Cslib.Crypto.FAEST.zkHashEval_eq_coeffPolyHash`,
  `Cslib.Crypto.FAEST.zkHashCore_isDeltaUniversalHash_exact`,
  `Cslib.Crypto.FAEST.zkHashEval_isUniversalHash`: Horner equivalence and exact two-branch
  AXU/universality bounds for ZKHash.
* `Cslib.Crypto.FAEST.leafHash_isUniversalHash`: `|E|⁻¹`-universality of `leafHash`.

## References

* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST] (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023] (universal
  and Δ-universal hash families; locator not verified).
* `CslibFrontier/Probability/HashFamily/Polynomial.lean`,
  `CslibFrontier/Probability/HashFamily/Collisions.lean`, and
  `CslibFrontier/Crypto/Protocols/VOLE/Basic.lean`.
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped ENNReal

/-! ### 1. Compressed Bit-Width Cap and Block Partitioning -/

/-- Ceiling division `⌈a / b⌉` for natural numbers. -/
@[expose] def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Compressed prefix bit-width cap `2 ^ 13 = 8192` for the bounded-width `voleHashCore` bound. -/
@[expose] def maxVoleHashBits : ℕ := 2 ^ 13

/-- Parameter record for `voleHash`. -/
structure VoleHashParams where
  /-- Primary field bit-width `lambdaBits` (e.g. `128`, `192`, `256`; `128 ≤ lambdaBits` in
  `Valid`). -/
  lambdaBits : ℕ
  /-- Extension tail bit-width `B` (`16` for FAEST's `UNIVERSAL_HASH_B = 2` bytes). -/
  tailBitsB : ℕ
  /-- Secondary polynomial-hash subfield bit-width (`64` in FAEST v2.0). -/
  subFieldBits : ℕ := 64
  /-- Compressed prefix bit-width `lHat` hashed by `voleHashCore` (excluding the separate
  `(lambdaBits + tailBitsB)`-bit blinding tail `x₁ : F₁ × G_B`; total `voleHash` input width is
  `lHat + lambdaBits + tailBitsB`). -/
  lHat : ℕ
  deriving DecidableEq, Repr

/-- Validity predicate enforcing `128 ≤ lambdaBits`, `subFieldBits = 64`, `tailBitsB ≤ 50`, and
`1 ≤ lHat ≤ 2 ^ 13`. -/
@[expose] def VoleHashParams.Valid (p : VoleHashParams) : Prop :=
  128 ≤ p.lambdaBits ∧ p.subFieldBits = 64 ∧ p.tailBitsB ≤ 50 ∧
    1 ≤ p.lHat ∧ p.lHat ≤ maxVoleHashBits

/-- Under `VoleHashParams.Valid`, the extension tail bit-width `tailBitsB` never exceeds
`lambdaBits` (`tailBitsB ≤ 50 < 128 ≤ lambdaBits`), ensuring that a surjective truncation
`F₁ →+ G_B` onto a `2 ^ tailBitsB`-element group is cardinality-consistent. -/
theorem VoleHashParams.Valid.tailBitsB_le_lambdaBits {p : VoleHashParams} (hp : p.Valid) :
    p.tailBitsB ≤ p.lambdaBits := by
  rcases hp with ⟨hsec, _, hB, _, _⟩
  omega

/-- Concrete `voleHash` parameters for FAEST-128s (`lambdaBits = 128`, `tailBitsB = 16`,
compressed prefix `lHat = 1536 ≤ 8192`, so total `voleHash` input width is
`1536 + 128 + 16 = 1680` bits). -/
@[expose] def faest128sVoleHashParams : VoleHashParams :=
  { lambdaBits := 128, tailBitsB := 16, subFieldBits := 64, lHat := 1536 }

/-- Concrete `voleHash` parameters for FAEST-256s (`lambdaBits = 256`, `tailBitsB = 16`,
compressed prefix `lHat = 3616 ≤ 8192`, so total `voleHash` input width is
`3616 + 256 + 16 = 3888` bits). -/
@[expose] def faest256sVoleHashParams : VoleHashParams :=
  { lambdaBits := 256, tailBitsB := 16, subFieldBits := 64, lHat := 3616 }

/-- `faest128sVoleHashParams` satisfies `VoleHashParams.Valid`. -/
theorem faest128sVoleHashParams_valid : faest128sVoleHashParams.Valid := by
  dsimp only [VoleHashParams.Valid, faest128sVoleHashParams, maxVoleHashBits]
  omega

/-- `faest256sVoleHashParams` satisfies `VoleHashParams.Valid`. -/
theorem faest256sVoleHashParams_valid : faest256sVoleHashParams.Valid := by
  dsimp only [VoleHashParams.Valid, faest256sVoleHashParams, maxVoleHashBits]
  omega

-- Negative check: an `lHat = 22573` input exceeds `maxVoleHashBits = 8192` and is rejected.
private example :
    ¬ ({ lambdaBits := 128, tailBitsB := 16, subFieldBits := 64, lHat := 22573 } :
      VoleHashParams).Valid := by
  dsimp only [VoleHashParams.Valid, maxVoleHashBits]
  omega

private theorem ceilDiv_eq_one_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : ceilDiv a b = 1 := by
  unfold ceilDiv
  have hge : 1 ≤ (a + b - 1) / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlt : (a + b - 1) / b < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

private theorem ceilDiv_le_of_le_mul {a b k : ℕ} (hb : 0 < b) (h : a ≤ k * b) :
    ceilDiv a b ≤ k := by
  unfold ceilDiv
  by_cases ha : a = 0
  · subst ha
    rw [Nat.zero_add, Nat.div_eq_of_lt (Nat.sub_lt hb (by omega))]
    exact Nat.zero_le k
  · have hdiv : (a + b - 1) / b < k + 1 :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by
        rw [Nat.succ_mul]
        omega)
    omega

/-- Splitting a `BitString lHat` into `ceilDiv lHat w` blocks of width `w`, zero-padding the tail.
-/
@[expose] def splitBlocks (lHat w : ℕ) (x : BitString lHat) :
    Fin (ceilDiv lHat w) → BitString w :=
  fun i j => if h : i.val * w + j.val < lHat then x ⟨i.val * w + j.val, h⟩ else false

/-- `splitBlocks` maps the zero bit-string to the zero block vector. -/
@[simp, scoped grind =]
theorem splitBlocks_zero (lHat w : ℕ) : splitBlocks lHat w 0 = 0 := by
  funext i j
  dsimp only [splitBlocks]
  split_ifs <;> rfl

/-- `splitBlocks` is additive (preserves bitwise XOR). -/
theorem splitBlocks_add (lHat w : ℕ) (x y : BitString lHat) :
    splitBlocks lHat w (x + y) = splitBlocks lHat w x + splitBlocks lHat w y := by
  funext i j
  dsimp only [splitBlocks, Pi.add_apply]
  split_ifs <;> rfl

/-- `splitBlocks` is injective whenever the block width `w` is positive. -/
theorem splitBlocks_injective {lHat w : ℕ} (hw : 0 < w) :
    Function.Injective (splitBlocks lHat w) := by
  intro x y hxy
  funext k
  have hmod : (k.val / w) * w + k.val % w = k.val := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k.val w
  have hquot : k.val / w < ceilDiv lHat w := by
    unfold ceilDiv
    have hk := k.isLt
    have hdiv : k.val / w + 1 ≤ (lHat + w - 1) / w :=
      (Nat.le_div_iff_mul_le hw).mpr (by
        rw [Nat.succ_mul]
        omega)
    omega
  have heq := congrFun (congrFun hxy ⟨k.val / w, hquot⟩) ⟨k.val % w, Nat.mod_lt k.val hw⟩
  have hlt : (k.val / w) * w + k.val % w < lHat := by
    rw [hmod]
    exact k.isLt
  simp only [splitBlocks, hlt, ↓reduceDIte] at heq
  simpa only [show (⟨(k.val / w) * w + k.val % w, hlt⟩ : Fin lHat) = k from Fin.ext hmod] using heq

/-! ### 2. Two-Branch `voleHash` Definition and Algebraic Linearity -/

/-- Six-component key `(r₀, r₁, r₂, r₃, s, t)` of `voleHash`. -/
@[ext]
structure VoleHashKey (F₁ F₂ : Type) where
  /-- Multiplier `r₀` on primary polynomial hash `h₀` for the `λ`-bit output branch. -/
  r0 : F₁
  /-- Multiplier `r₁` on secondary polynomial hash `h₁` for the `λ`-bit output branch. -/
  r1 : F₁
  /-- Multiplier `r₂` on primary polynomial hash `h₀` for the `B`-bit tail branch. -/
  r2 : F₁
  /-- Multiplier `r₃` on secondary polynomial hash `h₁` for the `B`-bit tail branch. -/
  r3 : F₁
  /-- Primary Horner evaluation point `s ∈ F₁`. -/
  s : F₁
  /-- Secondary Horner evaluation point `t ∈ F₂`. -/
  t : F₂
  deriving DecidableEq

/-- Canonical equivalence between `VoleHashKey F₁ F₂` and a nested 6-tuple. -/
@[expose] def voleHashKeyEquiv (F₁ F₂ : Type) :
    VoleHashKey F₁ F₂ ≃ ((F₁ × F₁) × (F₁ × F₁)) × (F₁ × F₂) where
  toFun k := (((k.r0, k.r1), (k.r2, k.r3)), (k.s, k.t))
  invFun
    | (((r0, r1), (r2, r3)), (s, t)) => ⟨r0, r1, r2, r3, s, t⟩
  left_inv k := by
    cases k
    rfl
  right_inv p := by
    rcases p with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩
    rfl

/-- Canonical `Fintype` instance on `VoleHashKey F₁ F₂`. -/
instance instFintypeVoleHashKey (F₁ F₂ : Type) [Fintype F₁] [Fintype F₂] :
    Fintype (VoleHashKey F₁ F₂) :=
  Fintype.ofEquiv (((F₁ × F₁) × (F₁ × F₁)) × (F₁ × F₂)) (voleHashKeyEquiv F₁ F₂).symm

/-- Canonical `Nonempty` instance on `VoleHashKey F₁ F₂`. -/
instance instNonemptyVoleHashKey (F₁ F₂ : Type) [Nonempty F₁] [Nonempty F₂] :
    Nonempty (VoleHashKey F₁ F₂) :=
  ⟨⟨Classical.arbitrary F₁, Classical.arbitrary F₁, Classical.arbitrary F₁,
    Classical.arbitrary F₁, Classical.arbitrary F₁, Classical.arbitrary F₂⟩⟩

/-- Cardinality of `VoleHashKey F₁ F₂` equals `|F₁| ^ 5 * |F₂|`. -/
theorem card_voleHashKey (F₁ F₂ : Type) [Fintype F₁] [Fintype F₂] :
    Fintype.card (VoleHashKey F₁ F₂) = Fintype.card F₁ ^ 5 * Fintype.card F₂ := by
  rw [Fintype.card_congr (voleHashKeyEquiv F₁ F₂)]
  simp only [Fintype.card_prod]
  ring

/-- Core unmasked `voleHash` mapping `x₀ : BitString lHat` to `(h₂, trunc(h₃))`. -/
@[expose] def voleHashCore {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x₀ : BitString lHat) : F₁ × G_B :=
  (key.r0 * coeffPolyHash key.s (fun i => enc₁ (splitBlocks lHat w₁ x₀ i)) +
      key.r1 * emb (coeffPolyHash key.t (fun j => enc₂ (splitBlocks lHat w₂ x₀ j))),
   trunc (key.r2 * coeffPolyHash key.s (fun i => enc₁ (splitBlocks lHat w₁ x₀ i)) +
      key.r3 * emb (coeffPolyHash key.t (fun j => enc₂ (splitBlocks lHat w₂ x₀ j)))))

/-- Full `voleHash` adding the `(λ + B)`-bit blinding tail `x₁ : F₁ × G_B`. -/
@[expose] def voleHash {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x : BitString lHat × (F₁ × G_B)) : F₁ × G_B :=
  voleHashCore enc₁ enc₂ emb trunc key x.1 + x.2

/-- `voleHashCore` is an additive homomorphism (`GF(2)`-linear) in the input bit-string `x₀`. -/
theorem voleHashCore_add {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x y : BitString lHat) :
    voleHashCore enc₁ enc₂ emb trunc key (x + y) =
      voleHashCore enc₁ enc₂ emb trunc key x + voleHashCore enc₁ enc₂ emb trunc key y := by
  have ha1 : (fun i => enc₁ (splitBlocks lHat w₁ (x + y) i)) =
      (fun i => enc₁ (splitBlocks lHat w₁ x i)) + (fun i => enc₁ (splitBlocks lHat w₁ y i)) :=
    funext fun i => by
      rw [splitBlocks_add]
      exact map_add enc₁ _ _
  have ha2 : (fun j => enc₂ (splitBlocks lHat w₂ (x + y) j)) =
      (fun j => enc₂ (splitBlocks lHat w₂ x j)) + (fun j => enc₂ (splitBlocks lHat w₂ y j)) :=
    funext fun j => by
      rw [splitBlocks_add]
      exact map_add enc₂ _ _
  unfold voleHashCore
  rw [ha1, ha2, coeffPolyHash_add, coeffPolyHash_add, map_add]
  apply Prod.ext
  · dsimp only [Prod.fst_add]
    ring
  · dsimp only [Prod.snd_add]
    rw [← map_add trunc]
    congr 1
    ring

/-- `voleHashCore` maps the zero bit-string to `(0, 0)`. -/
@[simp, scoped grind =]
theorem voleHashCore_zero {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B) (key : VoleHashKey F₁ F₂) :
    voleHashCore (lHat := lHat) enc₁ enc₂ emb trunc key (0 : BitString lHat) = 0 := by
  have h := voleHashCore_add enc₁ enc₂ emb trunc key (0 : BitString lHat) 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- `voleHashCore` preserves subtraction (which coincides with XOR in characteristic `2`). -/
theorem voleHashCore_sub {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x y : BitString lHat) :
    voleHashCore enc₁ enc₂ emb trunc key (x - y) =
      voleHashCore enc₁ enc₂ emb trunc key x - voleHashCore enc₁ enc₂ emb trunc key y := by
  have h := voleHashCore_add enc₁ enc₂ emb trunc key (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- `voleHash` is an additive homomorphism on `(x₀, x₁)`. -/
@[simp, scoped grind =]
theorem voleHash_add {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x y : BitString lHat × (F₁ × G_B)) :
    voleHash enc₁ enc₂ emb trunc key (x + y) =
      voleHash enc₁ enc₂ emb trunc key x + voleHash enc₁ enc₂ emb trunc key y := by
  unfold voleHash
  dsimp only [Prod.fst_add, Prod.snd_add]
  rw [voleHashCore_add]
  abel

private theorem voleCorr_bit_eq {n : ℕ} (c : VOLECorrelation Bool n) (hc : c.Valid) (k : Fin n) :
    c.w k = if c.delta then c.u k + c.v k else c.v k := by
  have hk := hc k
  cases hd : c.delta <;> rw [hd] at hk <;>
    cases hu : c.u k <;> cases hv : c.v k <;> rw [hu, hv] at hk <;> exact hk

/-- **Linear IT-MAC correlation preservation through `voleHashCore`**: applying `voleHashCore` to
a valid binary `VOLECorrelation Bool lHat` satisfies
`H(w) = (if delta then H(u) else 0) + H(v)`. -/
theorem voleHash_preserves_voleCorrelation
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (c : VOLECorrelation Bool lHat) (hc : c.Valid) :
    voleHashCore enc₁ enc₂ emb trunc key c.w =
      (if c.delta then voleHashCore enc₁ enc₂ emb trunc key c.u else 0) +
        voleHashCore enc₁ enc₂ emb trunc key c.v := by
  cases hd : c.delta
  · have hw : c.w = c.v := funext fun i => by
      simpa only [hd, Bool.false_eq_true, ↓reduceIte] using voleCorr_bit_eq c hc i
    rw [hw]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  · have hw : c.w = c.u + c.v := funext fun i => by
      simpa only [hd, ↓reduceIte, Pi.add_apply] using voleCorr_bit_eq c hc i
    rw [hw]
    simp only [↓reduceIte, voleHashCore_add]

/-- **Full-input `voleHash` correlation preservation**: extending
`voleHash_preserves_voleCorrelation` from `voleHashCore` to full `voleHash` on `(x₀, x₁)` when
the tail triple `(uTail, vTail, wTail) : F₁ × G_B` obeys the same VOLE relation `c₀.delta`. -/
theorem voleHash_full_preserves_voleCorrelation
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (c₀ : VOLECorrelation Bool lHat) (hc₀ : c₀.Valid)
    (uTail vTail wTail : F₁ × G_B)
    (hwTail : wTail = (if c₀.delta then uTail else 0) + vTail) :
    voleHash enc₁ enc₂ emb trunc key (c₀.w, wTail) =
      (if c₀.delta then voleHash enc₁ enc₂ emb trunc key (c₀.u, uTail) else 0) +
        voleHash enc₁ enc₂ emb trunc key (c₀.v, vTail) := by
  have hcore := voleHash_preserves_voleCorrelation enc₁ enc₂ emb trunc key c₀ hc₀
  unfold voleHash
  rw [hcore, hwTail]
  cases c₀.delta
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  · simp only [↓reduceIte]
    abel

/-- **Bit-level `(lHat + (w₁ + wB))` `voleHash` correlation preservation**: starting from a single
combined binary VOLE correlation `c : VOLECorrelation Bool (lHat + (w₁ + wB))`, splitting `(x₀, x₁)`
via `BitString.fstBits`/`BitString.sndBits` preserves the IT-MAC relation across full `voleHash`. -/
theorem voleHash_bitCorrelation_preserves_vole
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ wB : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂) (encB : BitString wB ≃+ G_B)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (c : VOLECorrelation Bool (lHat + (w₁ + wB))) (hc : c.Valid) :
    let u₁ := (enc₁ (BitString.fstBits (BitString.sndBits c.u)),
               encB (BitString.sndBits (BitString.sndBits c.u)))
    let v₁ := (enc₁ (BitString.fstBits (BitString.sndBits c.v)),
               encB (BitString.sndBits (BitString.sndBits c.v)))
    let w₁' := (enc₁ (BitString.fstBits (BitString.sndBits c.w)),
                encB (BitString.sndBits (BitString.sndBits c.w)))
    voleHash enc₁ enc₂ emb trunc key (BitString.fstBits c.w, w₁') =
      (if c.delta then voleHash enc₁ enc₂ emb trunc key (BitString.fstBits c.u, u₁) else 0) +
        voleHash enc₁ enc₂ emb trunc key (BitString.fstBits c.v, v₁) := by
  let c₀ : VOLECorrelation Bool lHat :=
    { u := BitString.fstBits c.u
      v := BitString.fstBits c.v
      delta := c.delta
      w := BitString.fstBits c.w }
  have hc₀ : c₀.Valid := fun i => by
    simpa only [c₀, BitString.fstBits_apply] using hc (Fin.castAdd (w₁ + wB) i)
  refine voleHash_full_preserves_voleCorrelation enc₁ enc₂ emb trunc key c₀ hc₀ _ _ _ ?_
  cases hd : c.delta
  · have hwf : BitString.fstBits (BitString.sndBits c.w) =
        BitString.fstBits (BitString.sndBits c.v) := funext fun i => by
      simpa only [BitString.fstBits_apply, BitString.sndBits_apply, hd, Bool.false_eq_true,
        ↓reduceIte] using voleCorr_bit_eq c hc (Fin.natAdd lHat (Fin.castAdd wB i))
    have hws : BitString.sndBits (BitString.sndBits c.w) =
        BitString.sndBits (BitString.sndBits c.v) := funext fun j => by
      simpa only [BitString.sndBits_apply, hd, Bool.false_eq_true, ↓reduceIte] using
        voleCorr_bit_eq c hc (Fin.natAdd lHat (Fin.natAdd w₁ j))
    rw [hwf, hws]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  · have hwf : BitString.fstBits (BitString.sndBits c.w) =
        BitString.fstBits (BitString.sndBits c.u) + BitString.fstBits (BitString.sndBits c.v) :=
      funext fun i => by
        simpa only [BitString.fstBits_apply, BitString.sndBits_apply, Pi.add_apply, hd,
          ↓reduceIte] using voleCorr_bit_eq c hc (Fin.natAdd lHat (Fin.castAdd wB i))
    have hws : BitString.sndBits (BitString.sndBits c.w) =
        BitString.sndBits (BitString.sndBits c.u) + BitString.sndBits (BitString.sndBits c.v) :=
      funext fun j => by
        simpa only [BitString.sndBits_apply, Pi.add_apply, hd, ↓reduceIte] using
          voleCorr_bit_eq c hc (Fin.natAdd lHat (Fin.natAdd w₁ j))
    rw [hwf, hws, map_add enc₁, map_add encB]
    simp only [↓reduceIte]
    rfl

/-! ### 3. Shared Counting & Lifting Helpers -/

private theorem card_of_bitString_equiv {F : Type} [AddCommGroup F] [Fintype F] {w : ℕ}
    (enc : BitString w ≃+ F) : Fintype.card F = 2 ^ w := by
  rw [← Fintype.card_congr enc.toEquiv, BitString.card]

private theorem pos_of_bitString_equiv {F : Type} [Field F] {w : ℕ}
    (enc : BitString w ≃+ F) : 0 < w := by
  by_contra h0
  have hw0 : w = 0 := Nat.eq_zero_of_not_pos h0
  subst hw0
  exact zero_ne_one (enc.symm.injective (Subsingleton.elim _ _))

private theorem card_mul_card_filter_linear_eq {F G : Type} [Field F] [AddCommGroup G]
    [Fintype F] [Fintype G] [DecidableEq G]
    (g : F →+ G) (hsurj : Function.Surjective g) {a b : F} (hne : a ≠ 0 ∨ b ≠ 0) (y : G) :
    Fintype.card G *
        (Finset.univ.filter fun p : F × F => g (p.1 * a + p.2 * b) = y).card =
      Fintype.card F ^ 2 := by
  have hshift : ∀ c : G, ∃ e : Equiv.Perm (F × F),
      ∀ p : F × F, g ((e p).1 * a + (e p).2 * b) = g (p.1 * a + p.2 * b) + c := fun c => by
    obtain ⟨u, hu⟩ := hsurj c
    rcases hne with ha | hb
    · refine ⟨Equiv.prodCongr (Equiv.addRight (u * a⁻¹)) (Equiv.refl F), fun p => ?_⟩
      change g ((p.1 + u * a⁻¹) * a + p.2 * b) = g (p.1 * a + p.2 * b) + c
      rw [add_mul, mul_assoc, inv_mul_cancel₀ ha, mul_one, add_right_comm, map_add, hu]
    · refine ⟨Equiv.prodCongr (Equiv.refl F) (Equiv.addRight (u * b⁻¹)), fun p => ?_⟩
      change g (p.1 * a + (p.2 + u * b⁻¹) * b) = g (p.1 * a + p.2 * b) + c
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hb, mul_one, ← add_assoc, map_add, hu]
  have h := card_mul_card_filter_eq_of_shift (f := fun p : F × F => g (p.1 * a + p.2 * b)) hshift y
  simpa only [Fintype.card_prod, sq] using h

private theorem card_roots_coeffPolyHash_emb_le {F₁ F₂ : Type} [Field F₁] [Fintype F₂]
    [Nonempty F₂] [DecidableEq F₁] (emb : F₂ → F₁) (hemb : Function.Injective emb)
    {n : ℕ} {v : Fin n → F₁} (hv : v ≠ 0) :
    (Finset.univ.filter fun t : F₂ => coeffPolyHash (emb t) v = 0).card ≤ n - 1 := by
  classical
  have hu := isUniversalHash_coeffPolyHash_of_embedding (S := F₂) (F := F₁) ⟨emb, hemb⟩ n v 0 hv
  have hpos : (0 : ℝ≥0∞) < Fintype.card F₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card F₂ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hset : {t : F₂ | coeffPolyHash (emb t) v = coeffPolyHash (emb t) (0 : Fin n → F₁)} =
      {t : F₂ | coeffPolyHash (emb t) v = 0} := by
    ext t
    simp only [Set.mem_ofPred_eq, coeffPolyHash_zero]
  change (PMF.uniformOfFintype F₂).toOuterMeasure
      {t : F₂ | coeffPolyHash (emb t) v = coeffPolyHash (emb t) (0 : Fin n → F₁)} ≤ _ at hu
  rw [hset, PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv] at hu
  have hmul := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ≥0∞) ≤ Fintype.card F₂)
  rw [ENNReal.div_mul_cancel hpos.ne' hne, ENNReal.div_mul_cancel hpos.ne' hne] at hmul
  exact Nat.cast_le.mp hmul

private theorem toOuterMeasure_le_of_twoBranch_fibers
    {K R F₁ F₂ : Type} [Fintype K] [Nonempty K] [Fintype R] [Nonempty R]
    [Fintype F₁] [Nonempty F₁] [Fintype F₂] [Nonempty F₂]
    (e : K ≃ R × (F₁ × F₂))
    {P : K → Prop} {Q : R → F₁ × F₂ → Prop} [∀ st, DecidablePred (Q · st)]
    (he : ∀ k, P k ↔ Q (e k).1 (e k).2)
    {B₁ : F₁ → Prop} {B₂ : F₂ → Prop} [DecidablePred B₁] [DecidablePred B₂]
    {n₁ n₂ d c₂ good : ℕ} (hd : 0 < d) (hc₂ : 0 < c₂) (hgood : 0 < good)
    (hcardR : Fintype.card R * d = c₂ * good)
    (hB₁ : (Finset.univ.filter B₁).card ≤ n₁)
    (hB₂ : (Finset.univ.filter B₂).card ≤ n₂)
    (hgood_fib : ∀ st : F₁ × F₂, ¬ (B₁ st.1 ∧ B₂ st.2) →
      (Finset.univ.filter fun r : R => Q r st).card * d ≤ good) :
    (PMF.uniformOfFintype K).toOuterMeasure {k | P k} ≤
      ((n₁ * n₂ : ℕ) : ℝ≥0∞) / ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card F₂ : ℝ≥0∞)) +
        (c₂ : ℝ≥0∞)⁻¹ := by
  classical
  have hcardK : Fintype.card K = Fintype.card R * (Fintype.card F₁ * Fintype.card F₂) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  have hsum : (Finset.univ.filter P).card =
      ∑ st : F₁ × F₂, (Finset.univ.filter fun r : R => Q r st).card := by
    have heq := Finset.card_equiv e (s := Finset.univ.filter P)
      (t := Finset.univ.filter fun q : R × (F₁ × F₂) => Q q.1 q.2) fun k => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, he]
    rw [heq, Finset.card_filter, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun st _ => (Finset.card_filter _ _).symm
  have hbad : (Finset.univ.filter fun st : F₁ × F₂ => B₁ st.1 ∧ B₂ st.2).card ≤ n₁ * n₂ := by
    have hpr : (Finset.univ.filter fun st : F₁ × F₂ => B₁ st.1 ∧ B₂ st.2) =
        (Finset.univ.filter B₁) ×ˢ (Finset.univ.filter B₂) := by
      ext ⟨_, _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    rw [hpr, Finset.card_product]
    exact Nat.mul_le_mul hB₁ hB₂
  have hcnt : (Finset.univ.filter P).card * d ≤
      (n₁ * n₂) * (Fintype.card R * d) + (Fintype.card F₁ * Fintype.card F₂) * good := by
    rw [hsum, Finset.sum_mul]
    refine (Finset.sum_le_sum fun st _ => show (Finset.univ.filter fun r : R => Q r st).card * d ≤
        (if B₁ st.1 ∧ B₂ st.2 then Fintype.card R * d else 0) + good from by
      by_cases h0 : B₁ st.1 ∧ B₂ st.2
      · rw [ite_eq_left h0]
        exact (Nat.mul_le_mul_right d ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)).trans
          (Nat.le_add_right _ _)
      · rw [ite_eq_right h0, zero_add]
        exact hgood_fib st h0).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hbad) _
  have hd0 : (d : ℝ≥0∞) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hR0 : (Fintype.card R : ℝ≥0∞) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hf12_0 : (Fintype.card F₁ : ℝ≥0∞) * Fintype.card F₂ ≠ 0 :=
    mul_ne_zero (Nat.cast_pos.mpr Fintype.card_pos).ne' (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hcnt_e : ((Finset.univ.filter P).card : ℝ≥0∞) * d ≤
      ((n₁ * n₂ : ℕ) : ℝ≥0∞) * ((Fintype.card R : ℝ≥0∞) * d) +
        ((Fintype.card F₁ : ℝ≥0∞) * Fintype.card F₂) * good := by
    exact_mod_cast hcnt
  have hcardR_e : (Fintype.card R : ℝ≥0∞) * d = (c₂ : ℝ≥0∞) * good := by exact_mod_cast hcardR
  rw [PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv,
    ← ENNReal.mul_div_mul_right _ _ hd0 (ENNReal.natCast_ne_top d)]
  refine (ENNReal.div_le_div_right hcnt_e _).trans ?_
  rw [ENNReal.add_div, hcardK]
  push_cast
  rw [show (Fintype.card R : ℝ≥0∞) * ((Fintype.card F₁ : ℝ≥0∞) * Fintype.card F₂) * d =
      ((Fintype.card F₁ : ℝ≥0∞) * Fintype.card F₂) * ((Fintype.card R : ℝ≥0∞) * d) by ring]
  refine add_le_add ?_ ?_
  · rw [ENNReal.mul_div_mul_right _ _ (mul_ne_zero hR0 hd0)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))]
  · rw [hcardR_e, ENNReal.mul_div_mul_left _ _ hf12_0
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)),
      div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (Nat.cast_pos.mpr hc₂).ne') (Or.inl (ENNReal.natCast_ne_top _)),
      mul_left_comm,
      ENNReal.mul_inv_cancel (Nat.cast_pos.mpr hgood).ne' (ENNReal.natCast_ne_top _), mul_one]

/-! ### 4. Exact, Single-Block, Spec, and Scaled AXU / Universality Bounds for `voleHash` -/

/-- **Exact two-branch AXU theorem for `voleHashCore`**:
for any positive prefix width `1 ≤ lHat`, finite fields `F₁, F₂`, additive group `G_B`, injective
`emb : F₂ →+ F₁`, and surjective `trunc : F₁ →+ G_B`, `voleHashCore` is
`((m₁ - 1) * (m₂ - 1)) / (|F₁| * |F₂|) + (|F₁| * |G_B|)⁻¹`-almost-Δ-universal (`AXU`).
Requiring `1 ≤ lHat` rules out the subsingleton domain `BitString 0` on which
`IsDeltaUniversalHash` would hold vacuously. -/
theorem voleHashCore_isDeltaUniversalHash_exact
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B]
    {lHat w₁ w₂ : ℕ} (_hl : 1 ≤ lHat)
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHashCore (lHat := lHat) enc₁ enc₂ emb trunc)
      ((((ceilDiv lHat w₁ - 1) * (ceilDiv lHat w₂ - 1) : ℕ) : ℝ≥0∞) /
          ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card F₂ : ℝ≥0∞)) +
        ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card G_B : ℝ≥0∞))⁻¹) := by
  classical
  intro x y hxy d
  let v1 : Fin (ceilDiv lHat w₁) → F₁ := fun i => enc₁ (splitBlocks lHat w₁ (x - y) i)
  let v2 : Fin (ceilDiv lHat w₂) → F₂ := fun j => enc₂ (splitBlocks lHat w₂ (x - y) j)
  have hv1 : v1 ≠ 0 := fun h0 => sub_ne_zero.mpr hxy <|
    splitBlocks_injective (pos_of_bitString_equiv enc₁) <| by
      rw [splitBlocks_zero]
      funext i
      exact enc₁.injective (by simpa only [v1, Pi.zero_apply, map_zero] using congrFun h0 i)
  have hv2 : v2 ≠ 0 := fun h0 => sub_ne_zero.mpr hxy <|
    splitBlocks_injective (pos_of_bitString_equiv enc₂) <| by
      rw [splitBlocks_zero]
      funext j
      exact enc₂.injective (by simpa only [v2, Pi.zero_apply, map_zero] using congrFun h0 j)
  have hmain := toOuterMeasure_le_of_twoBranch_fibers (voleHashKeyEquiv F₁ F₂)
    (P := fun k : VoleHashKey F₁ F₂ =>
      voleHashCore enc₁ enc₂ emb trunc k x - voleHashCore enc₁ enc₂ emb trunc k y = d)
    (Q := fun q st =>
      q.1.1 * coeffPolyHash st.1 v1 + q.1.2 * emb (coeffPolyHash st.2 v2) = d.1 ∧
      trunc (q.2.1 * coeffPolyHash st.1 v1 + q.2.2 * emb (coeffPolyHash st.2 v2)) = d.2)
    (he := fun k => by
      rw [← voleHashCore_sub]
      simp only [voleHashKeyEquiv, Equiv.coe_fn_mk, Prod.ext_iff, voleHashCore]
      rfl)
    (B₁ := fun s : F₁ => coeffPolyHash s v1 = 0)
    (B₂ := fun t : F₂ => coeffPolyHash t v2 = 0)
    (d := Fintype.card G_B) (c₂ := Fintype.card F₁ * Fintype.card G_B) (good := Fintype.card F₁ ^ 3)
    Fintype.card_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) (pow_pos Fintype.card_pos 3)
    (by simp only [Fintype.card_prod]; ring)
    (card_roots_coeffPolyHash_emb_le id Function.injective_id hv1)
    (card_roots_coeffPolyHash_emb_le id Function.injective_id hv2)
    fun st h0 => by
      have hne : coeffPolyHash st.1 v1 ≠ 0 ∨ emb (coeffPolyHash st.2 v2) ≠ 0 := by
        by_cases h1 : coeffPolyHash st.1 v1 = 0
        · exact Or.inr fun hz => h0 ⟨h1, hemb (hz.trans (map_zero emb).symm)⟩
        · exact Or.inl h1
      have hprod :
          (Finset.univ.filter fun q : (F₁ × F₁) × (F₁ × F₁) =>
              q.1.1 * coeffPolyHash st.1 v1 + q.1.2 * emb (coeffPolyHash st.2 v2) = d.1 ∧
              trunc (q.2.1 * coeffPolyHash st.1 v1 + q.2.2 * emb (coeffPolyHash st.2 v2)) = d.2) =
            (Finset.univ.filter fun p : F₁ × F₁ =>
              p.1 * coeffPolyHash st.1 v1 + p.2 * emb (coeffPolyHash st.2 v2) = d.1) ×ˢ
            (Finset.univ.filter fun p : F₁ × F₁ =>
              trunc (p.1 * coeffPolyHash st.1 v1 + p.2 * emb (coeffPolyHash st.2 v2)) = d.2) := by
        ext ⟨_, _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      have h1 : (Finset.univ.filter fun p : F₁ × F₁ =>
          p.1 * coeffPolyHash st.1 v1 + p.2 * emb (coeffPolyHash st.2 v2) = d.1).card =
          Fintype.card F₁ :=
        Nat.eq_of_mul_eq_mul_left Fintype.card_pos (by
          simpa only [AddMonoidHom.id_apply, sq] using
            card_mul_card_filter_linear_eq (AddMonoidHom.id F₁) Function.surjective_id hne d.1)
      rw [hprod, Finset.card_product, h1, mul_assoc, mul_comm _ (Fintype.card G_B),
        card_mul_card_filter_linear_eq trunc hsurj hne d.2]
      exact le_of_eq (by ring)
  simpa only [Nat.cast_mul] using hmain

/-- **Single-block exact AXU bound**: when `1 ≤ lHat ≤ secBits` and `tailB ≤ secBits`, the
polynomial root-collision term vanishes and `voleHashCore` achieves the exact additive AXU bound
`(2 ^ (secBits + tailB))⁻¹`. -/
theorem voleHashCore_isDeltaUniversalHash_singleBlock
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B]
    {secBits tailB lHat w₂ : ℕ} (hl : 1 ≤ lHat) (hle : lHat ≤ secBits) (_htail : tailB ≤ secBits)
    (hcardB : Fintype.card G_B = 2 ^ tailB)
    (enc₁ : BitString secBits ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHashCore (lHat := lHat) enc₁ enc₂ emb trunc)
      (((2 : ℝ≥0∞) ^ (secBits + tailB))⁻¹) := by
  have hbase := voleHashCore_isDeltaUniversalHash_exact (lHat := lHat) hl
    enc₁ enc₂ emb hemb trunc hsurj
  rw [ceilDiv_eq_one_of_le hl hle, Nat.sub_self, zero_mul, Nat.cast_zero, ENNReal.zero_div,
    zero_add, card_of_bitString_equiv enc₁, hcardB, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_add] at hbase
  exact hbase

/-- **Tight bounded-width AXU bound (`p.Valid`)**: under `p.Valid` (`128 ≤ p.lambdaBits`,
`p.subFieldBits = 64`, `p.tailBitsB ≤ 50`, `1 ≤ p.lHat ≤ maxVoleHashBits`), `voleHashCore`
satisfies the sharp FAEST bound `(2 ^ (λ + B))⁻¹ + (2 ^ (λ + 51))⁻¹`. Requiring `p.Valid` rules out
both the subsingleton domain `p.lHat = 0` and infeasible tail widths `p.tailBitsB > p.lambdaBits`.
-/
theorem voleHashCore_isDeltaUniversalHash_spec
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B]
    {p : VoleHashParams} (hp : p.Valid)
    (hcardB : Fintype.card G_B = 2 ^ p.tailBitsB)
    (enc₁ : BitString p.lambdaBits ≃+ F₁) (enc₂ : BitString p.subFieldBits ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHashCore (lHat := p.lHat) enc₁ enc₂ emb trunc)
      (((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹ + ((2 : ℝ≥0∞) ^ (p.lambdaBits + 51))⁻¹) := by
  rcases hp with ⟨hsec, h64, _, hl1, hlmax⟩
  have hm1 : ceilDiv p.lHat p.lambdaBits ≤ 64 :=
    ceilDiv_le_of_le_mul (by omega) <|
      (show p.lHat ≤ 64 * 128 by
        unfold maxVoleHashBits at hlmax
        omega).trans (Nat.mul_le_mul_left 64 hsec)
  have hm2 : ceilDiv p.lHat p.subFieldBits ≤ 128 :=
    ceilDiv_le_of_le_mul (by omega) (by
      rw [h64]
      unfold maxVoleHashBits at hlmax
      omega)
  have hprod : (ceilDiv p.lHat p.lambdaBits - 1) * (ceilDiv p.lHat p.subFieldBits - 1) ≤ 2 ^ 13 :=
    (Nat.mul_le_mul (show ceilDiv p.lHat p.lambdaBits - 1 ≤ 63 by omega)
      (show ceilDiv p.lHat p.subFieldBits - 1 ≤ 127 by omega)).trans (by decide)
  have hterm :
      ((((ceilDiv p.lHat p.lambdaBits - 1) * (ceilDiv p.lHat p.subFieldBits - 1) : ℕ) : ℝ≥0∞) /
          (((2 : ℝ≥0∞) ^ p.lambdaBits) * ((2 : ℝ≥0∞) ^ p.subFieldBits))) ≤
        ((2 : ℝ≥0∞) ^ (p.lambdaBits + 51))⁻¹ := by
    have hnum :
        (((ceilDiv p.lHat p.lambdaBits - 1) * (ceilDiv p.lHat p.subFieldBits - 1) : ℕ) : ℝ≥0∞) ≤
          (2 : ℝ≥0∞) ^ 13 := by
      exact_mod_cast hprod
    rw [h64] at hnum ⊢
    rw [← pow_add]
    refine (ENNReal.div_le_div_right hnum _).trans ?_
    have hpow : (2 : ℝ≥0∞) ^ (p.lambdaBits + 64) =
        (2 : ℝ≥0∞) ^ 13 * (2 : ℝ≥0∞) ^ (p.lambdaBits + 51) := by
      rw [← pow_add]
      congr 1
      omega
    have htop : (2 : ℝ≥0∞) ^ 13 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [hpow, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl htop),
      ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) htop, one_mul]
  intro x y hxy d
  refine (voleHashCore_isDeltaUniversalHash_exact (lHat := p.lHat) hl1
    enc₁ enc₂ emb hemb trunc hsurj x y hxy d).trans ?_
  rw [card_of_bitString_equiv enc₁, card_of_bitString_equiv enc₂, hcardB,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, add_comm]
  refine add_le_add ?_ hterm
  rw [← pow_add]

/-- **Block-scaled bounded-width AXU bound (`lHat ≤ 2 ^ 13`)**: under `p.Valid`
(`128 ≤ λ`, `subFieldBits = 64`, `tailBitsB ≤ 50`, `1 ≤ lHat ≤ 8192`), `voleHashCore` is
`⌈lHat / λ⌉ * (2 ^ (λ + B))⁻¹`-AXU. -/
theorem voleHashCore_isDeltaUniversalHash_scaled
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B]
    {p : VoleHashParams} (hp : p.Valid)
    (hcardB : Fintype.card G_B = 2 ^ p.tailBitsB)
    (enc₁ : BitString p.lambdaBits ≃+ F₁) (enc₂ : BitString p.subFieldBits ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHashCore (lHat := p.lHat) enc₁ enc₂ emb trunc)
      ((ceilDiv p.lHat p.lambdaBits : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹) := by
  have htail : p.tailBitsB ≤ p.lambdaBits := hp.tailBitsB_le_lambdaBits
  have ⟨hsec, _, hB, hl1, _⟩ := hp
  by_cases hsingle : p.lHat ≤ p.lambdaBits
  · rw [ceilDiv_eq_one_of_le hl1 hsingle, Nat.cast_one, one_mul]
    exact voleHashCore_isDeltaUniversalHash_singleBlock hl1 hsingle htail hcardB
      enc₁ enc₂ emb hemb trunc hsurj
  · have hm_ge2 : 2 ≤ ceilDiv p.lHat p.lambdaBits := by
      unfold ceilDiv
      have hgt : p.lambdaBits < p.lHat := Nat.lt_of_not_ge hsingle
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    intro x y hxy d
    refine (voleHashCore_isDeltaUniversalHash_spec hp hcardB
      enc₁ enc₂ emb hemb trunc hsurj x y hxy d).trans ?_
    have hinv_le : ((2 : ℝ≥0∞) ^ (p.lambdaBits + 51))⁻¹ ≤
        ((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹ :=
      ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (by omega))
    have htwo : ((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹ +
          ((2 : ℝ≥0∞) ^ (p.lambdaBits + 51))⁻¹ ≤
        (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹ := by
      rw [two_mul]
      exact add_le_add le_rfl hinv_le
    refine htwo.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
    exact_mod_cast hm_ge2

/-- **Full `voleHash` universality from `voleHashCore` AXU**: adding the `(λ + B)`-bit blinding
tail `x₁` lifts any `ε`-AXU `voleHashCore` to an `ε`-universal hash on
`BitString lHat × (F₁ × G_B)`. -/
theorem voleHash_isUniversalHash_of_axu
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B) {ε : ℝ≥0∞}
    (haxu : IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHashCore (lHat := lHat) enc₁ enc₂ emb trunc) ε) :
    IsUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHash (lHat := lHat) enc₁ enc₂ emb trunc) ε :=
  haxu.isUniversalHash_add_tail

/-- **Tight bounded-width universality of full `voleHash` (`p.Valid`)**: under `p.Valid`, achieves
the sharp bound `(2 ^ (p.lambdaBits + p.tailBitsB))⁻¹ + (2 ^ (p.lambdaBits + 51))⁻¹`. -/
theorem voleHash_isUniversalHash_spec
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B]
    {p : VoleHashParams} (hp : p.Valid)
    (hcardB : Fintype.card G_B = 2 ^ p.tailBitsB)
    (enc₁ : BitString p.lambdaBits ≃+ F₁) (enc₂ : BitString p.subFieldBits ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc) :
    IsUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHash (lHat := p.lHat) enc₁ enc₂ emb trunc)
      (((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹ + ((2 : ℝ≥0∞) ^ (p.lambdaBits + 51))⁻¹) :=
  voleHash_isUniversalHash_of_axu enc₁ enc₂ emb trunc
    (voleHashCore_isDeltaUniversalHash_spec hp hcardB enc₁ enc₂ emb hemb trunc hsurj)

/-- **Block-scaled universality of full `voleHash` under `p.Valid` (`lHat ≤ 2 ^ 13`)**: achieves
the collision bound `⌈p.lHat / p.lambdaBits⌉ * (2 ^ (p.lambdaBits + p.tailBitsB))⁻¹`. -/
theorem voleHash_isUniversalHash_scaled
    {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    [Fintype F₁] [Fintype F₂] [Fintype G_B]
    {p : VoleHashParams} (hp : p.Valid)
    (hcardB : Fintype.card G_B = 2 ^ p.tailBitsB)
    (enc₁ : BitString p.lambdaBits ≃+ F₁) (enc₂ : BitString p.subFieldBits ≃+ F₂)
    (emb : F₂ →+ F₁) (hemb : Function.Injective emb)
    (trunc : F₁ →+ G_B) (hsurj : Function.Surjective trunc) :
    IsUniversalHash (PMF.uniformOfFintype (VoleHashKey F₁ F₂))
      (voleHash (lHat := p.lHat) enc₁ enc₂ emb trunc)
      ((ceilDiv p.lHat p.lambdaBits : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (p.lambdaBits + p.tailBitsB))⁻¹) :=
  voleHash_isUniversalHash_of_axu enc₁ enc₂ emb trunc
    (voleHashCore_isDeltaUniversalHash_scaled hp hcardB enc₁ enc₂ emb hemb trunc hsurj)

/-! ### 5. Streaming & Keyed Two-Branch `ZKHash` and Extension-Field `LeafHash` -/

/-- Streaming Horner step of `ZKHash`: `(h0, h1) ↦ (h0 * s + v, h1 * emb(t) + v)`. -/
@[expose] def zkHashStep {F₁ F₂ : Type*} [Semiring F₁] (emb : F₂ → F₁) (s : F₁) (t : F₂)
    (acc : F₁ × F₁) (v : F₁) : F₁ × F₁ :=
  (acc.1 * s + v, acc.2 * emb t + v)

/-- Streaming `ZKHash` evaluation over `n` elements plus finalization `(r0, r1, x1)`. -/
@[expose] def zkHashEval {F₁ F₂ : Type*} [Semiring F₁] (emb : F₂ → F₁)
    (r0 r1 s : F₁) (t : F₂) {n : ℕ} (vs : Fin n → F₁) (x1 : F₁) : F₁ :=
  let acc := Fin.foldl n (fun st i => zkHashStep emb s t st (vs i)) (0, 0)
  r0 * acc.1 + r1 * acc.2 + x1

/-- `zkHashEval` agrees identically with the closed-form two-branch `coeffPolyHash` formula. -/
theorem zkHashEval_eq_coeffPolyHash {F₁ F₂ : Type*} [Field F₁] (emb : F₂ → F₁)
    (r0 r1 s : F₁) (t : F₂) {n : ℕ} (vs : Fin n → F₁) (x1 : F₁) :
    zkHashEval emb r0 r1 s t vs x1 =
      r0 * coeffPolyHash s vs + r1 * coeffPolyHash (emb t) vs + x1 := by
  have hfold : ∀ (m : ℕ) (a b : F₁) (w : Fin m → F₁),
      Fin.foldl m (fun st i => zkHashStep emb s t st (w i)) (a, b) =
        (Fin.foldl m (fun x i => x * s + w i) a, Fin.foldl m (fun y i => y * emb t + w i) b) := by
    intro m
    induction m with
    | zero =>
      intro a b w
      rfl
    | succ m ih =>
      intro a b w
      rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ]
      exact ih (a * s + w 0) (b * emb t + w 0) (fun i => w i.succ)
  unfold zkHashEval coeffPolyHash
  rw [hfold n 0 0 vs]

/-- Four-component key `(r₀, r₁, s, t)` for keyed two-branch `ZKHash`. -/
@[ext]
structure ZkHashKey (F₁ F₂ : Type) where
  /-- Multiplier `r₀` on primary polynomial hash `h₀(s, vs)`. -/
  r0 : F₁
  /-- Multiplier `r₁` on secondary polynomial hash `h₁(emb t, vs)`. -/
  r1 : F₁
  /-- Primary Horner evaluation point `s ∈ F₁`. -/
  s : F₁
  /-- Secondary Horner evaluation point `t ∈ F₂`. -/
  t : F₂
  deriving DecidableEq

/-- Canonical equivalence between `ZkHashKey F₁ F₂` and nested tuples. -/
@[expose] def zkHashKeyEquiv (F₁ F₂ : Type) : ZkHashKey F₁ F₂ ≃ (F₁ × F₁) × (F₁ × F₂) where
  toFun k := ((k.r0, k.r1), (k.s, k.t))
  invFun
    | ((r0, r1), (s, t)) => ⟨r0, r1, s, t⟩
  left_inv k := by
    cases k
    rfl
  right_inv p := by
    rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rfl

/-- Canonical `Fintype` instance on `ZkHashKey F₁ F₂`. -/
instance instFintypeZkHashKey (F₁ F₂ : Type) [Fintype F₁] [Fintype F₂] :
    Fintype (ZkHashKey F₁ F₂) :=
  Fintype.ofEquiv ((F₁ × F₁) × (F₁ × F₂)) (zkHashKeyEquiv F₁ F₂).symm

/-- Canonical `Nonempty` instance on `ZkHashKey F₁ F₂`. -/
instance instNonemptyZkHashKey (F₁ F₂ : Type) [Nonempty F₁] [Nonempty F₂] :
    Nonempty (ZkHashKey F₁ F₂) :=
  ⟨⟨Classical.arbitrary F₁, Classical.arbitrary F₁,
    Classical.arbitrary F₁, Classical.arbitrary F₂⟩⟩

/-- Cardinality of `ZkHashKey F₁ F₂` equals `|F₁| ^ 3 * |F₂|`. -/
theorem card_zkHashKey (F₁ F₂ : Type) [Fintype F₁] [Fintype F₂] :
    Fintype.card (ZkHashKey F₁ F₂) = Fintype.card F₁ ^ 3 * Fintype.card F₂ := by
  rw [Fintype.card_congr (zkHashKeyEquiv F₁ F₂)]
  simp only [Fintype.card_prod]
  ring

/-- Core unmasked two-branch `ZKHash`: `r₀ * h₀(s, vs) + r₁ * h₁(emb t, vs)`. -/
@[expose] def zkHashCore {F₁ F₂ : Type} [Field F₁] (emb : F₂ → F₁)
    (k : ZkHashKey F₁ F₂) {n : ℕ} (vs : Fin n → F₁) : F₁ :=
  k.r0 * coeffPolyHash k.s vs + k.r1 * coeffPolyHash (emb k.t) vs

/-- Keyed full `ZKHash` wrapper delegating directly to `zkHashEval`. -/
@[expose] def zkHashEvalKeyed {F₁ F₂ : Type} [Field F₁] (emb : F₂ → F₁)
    (k : ZkHashKey F₁ F₂) {n : ℕ} (x : (Fin n → F₁) × F₁) : F₁ :=
  zkHashEval emb k.r0 k.r1 k.s k.t x.1 x.2

/-- **Exact two-branch AXU theorem for `zkHashCore`**:
for any finite field `F₁`, finite nonempty `F₂`, and injective `emb : F₂ → F₁`, `zkHashCore` is
`((n - 1)^2) / (|F₁| * |F₂|) + |F₁|⁻¹`-AXU. -/
theorem zkHashCore_isDeltaUniversalHash_exact {F₁ F₂ : Type} [Field F₁]
    [Fintype F₁] [Fintype F₂] [Nonempty F₂]
    (emb : F₂ → F₁) (hemb : Function.Injective emb) (n : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (ZkHashKey F₁ F₂))
      (zkHashCore (n := n) emb)
      ((((n - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card F₂ : ℝ≥0∞)) +
        (Fintype.card F₁ : ℝ≥0∞)⁻¹) := by
  classical
  intro x y hxy d
  let Δ := x - y
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hxy
  have hsub (k : ZkHashKey F₁ F₂) :
      zkHashCore emb k Δ = zkHashCore emb k x - zkHashCore emb k y := by
    have hs (s : F₁) : coeffPolyHash s Δ = coeffPolyHash s x - coeffPolyHash s y := by
      have h := coeffPolyHash_add s Δ y
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    unfold zkHashCore
    rw [hs k.s, hs (emb k.t)]
    ring
  have hmain := toOuterMeasure_le_of_twoBranch_fibers (zkHashKeyEquiv F₁ F₂)
    (P := fun k : ZkHashKey F₁ F₂ => zkHashCore emb k x - zkHashCore emb k y = d)
    (Q := fun p st => p.1 * coeffPolyHash st.1 Δ + p.2 * coeffPolyHash (emb st.2) Δ = d)
    (he := fun k => by
      rw [← hsub]
      rfl)
    (B₁ := fun s : F₁ => coeffPolyHash s Δ = 0)
    (B₂ := fun t : F₂ => coeffPolyHash (emb t) Δ = 0)
    (d := 1) (c₂ := Fintype.card F₁) (good := Fintype.card F₁)
    Nat.zero_lt_one Fintype.card_pos Fintype.card_pos
    (by simp only [Fintype.card_prod, mul_one])
    (card_roots_coeffPolyHash_emb_le id Function.injective_id hΔ)
    (card_roots_coeffPolyHash_emb_le emb hemb hΔ)
    fun st h0 => by
      have hne : coeffPolyHash st.1 Δ ≠ 0 ∨ coeffPolyHash (emb st.2) Δ ≠ 0 := by
        by_cases h1 : coeffPolyHash st.1 Δ = 0
        · exact Or.inr fun h2 => h0 ⟨h1, h2⟩
        · exact Or.inl h1
      rw [mul_one]
      exact le_of_eq (Nat.eq_of_mul_eq_mul_left Fintype.card_pos (by
        simpa only [AddMonoidHom.id_apply, sq] using
          card_mul_card_filter_linear_eq (AddMonoidHom.id F₁) Function.surjective_id hne d))
  simpa only [sq] using hmain

/-- **Two-branch universality of full `zkHashEvalKeyed` (`ZKHash`)**:
adding the blinding field element `x₁ ∈ F₁` lifts `zkHashCore_isDeltaUniversalHash_exact` to
`IsUniversalHash` on `(Fin n → F₁) × F₁` with bound `((n - 1)^2) / (|F₁| * |F₂|) + |F₁|⁻¹`. -/
theorem zkHashEval_isUniversalHash {F₁ F₂ : Type} [Field F₁]
    [Fintype F₁] [Fintype F₂] [Nonempty F₂]
    (emb : F₂ → F₁) (hemb : Function.Injective emb) (n : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (ZkHashKey F₁ F₂))
      (zkHashEvalKeyed (n := n) emb)
      ((((n - 1) ^ 2 : ℕ) : ℝ≥0∞) / ((Fintype.card F₁ : ℝ≥0∞) * (Fintype.card F₂ : ℝ≥0∞)) +
        (Fintype.card F₁ : ℝ≥0∞)⁻¹) := by
  have heq : (zkHashEvalKeyed (n := n) emb) = fun k p => zkHashCore emb k p.1 + p.2 := by
    funext k p
    exact zkHashEval_eq_coeffPolyHash emb k.r0 k.r1 k.s k.t p.1 p.2
  rw [heq]
  exact (zkHashCore_isDeltaUniversalHash_exact emb hemb n).isUniversalHash_add_tail

/-- Extension-field `leafHash`: `u * emb(x0) + x1` over `E` (e.g. `GF(2^{3λ})`). -/
@[expose] def leafHash {F E : Type} [AddCommGroup F] [Field E] (emb : F →+ E)
    (u : E) (x : F × E) : E := u * emb x.1 + x.2

/-- **`leafHash` is `|E|⁻¹`-universal** (`2 ^ (-3λ)` for `E = GF(2^{3λ})`) for injective `emb`. -/
theorem leafHash_isUniversalHash {F E : Type} [AddCommGroup F] [Field E] [Fintype E]
    (emb : F →+ E) (hemb : Function.Injective emb) :
    IsUniversalHash (PMF.uniformOfFintype E) (leafHash emb) ((Fintype.card E : ℝ≥0∞)⁻¹) := by
  classical
  have haxu : IsDeltaUniversalHash (PMF.uniformOfFintype E) (fun u x => u * emb x)
      ((Fintype.card E : ℝ≥0∞)⁻¹) := by
    have hcard : IsDeltaUniversalHash (PMF.uniformOfFintype E) (fun u x => u * emb x)
        (((1 : ℕ) : ℝ≥0∞) / Fintype.card E) := by
      refine IsDeltaUniversalHash.of_card_le fun x y hxy d => ?_
      have ha : emb (x - y) ≠ 0 := fun h0 =>
        hxy (sub_eq_zero.mp (hemb (h0.trans (map_zero emb).symm)))
      have hset : (Finset.univ.filter fun u : E => u * emb x - u * emb y = d) =
          {d * (emb (x - y))⁻¹} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          ← mul_sub, ← map_sub]
        exact ⟨fun h => by
            have h2 := congrArg (· * (emb (x - y))⁻¹) h
            simpa only [mul_assoc, mul_inv_cancel₀ ha, mul_one] using h2,
          fun h => by rw [h, mul_assoc, inv_mul_cancel₀ ha, mul_one]⟩
      rw [hset, Finset.card_singleton]
    simpa only [Nat.cast_one, one_div] using hcard
  exact haxu.isUniversalHash_add_tail

end Cslib.Crypto.FAEST
