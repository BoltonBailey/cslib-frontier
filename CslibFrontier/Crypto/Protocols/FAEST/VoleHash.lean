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
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Positivity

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
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 7.1 (Definition 7.1, Attack Game 7.1, and Definition 7.2,
  printed pp. 252-254 / PDF pp. 268-270), Section 7.2.1 (polynomial UHF, Lemma 7.2 and
  Remark 7.1, printed pp. 255-257 / PDF pp. 271-273), and Section 7.4 (difference
  unpredictability / Carter-Wegman, Attack Game 7.3, Definition 7.5, Remark 7.3, and Lemma 7.8,
  printed pp. 268-269 / PDF pp. 284-285).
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
  unfold VoleHashParams.Valid at hp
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

private theorem ceilDiv_le_of_le_mul {a b k : ℕ} (hb : 0 < b) (h : a ≤ k * b) :
    ceilDiv a b ≤ k :=
  Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.succ_mul]; omega))

private theorem ceilDiv_eq_one_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : ceilDiv a b = 1 :=
  le_antisymm (ceilDiv_le_of_le_mul (by omega) (by omega))
    ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))

/-- Splitting a `BitString lHat` into `ceilDiv lHat w` blocks of width `w`, zero-padding the tail.
-/
@[expose] def splitBlocks (lHat w : ℕ) (x : BitString lHat) :
    Fin (ceilDiv lHat w) → BitString w :=
  fun i j => if h : i.val * w + j.val < lHat then x ⟨i.val * w + j.val, h⟩ else false

/-- `splitBlocks` maps the zero bit-string to the zero block vector. -/
@[simp, scoped grind =]
theorem splitBlocks_zero (lHat w : ℕ) : splitBlocks lHat w 0 = 0 :=
  funext fun _ => funext fun _ => by
    dsimp only [splitBlocks]
    split_ifs <;> rfl

/-- `splitBlocks` is additive (preserves bitwise XOR). -/
theorem splitBlocks_add (lHat w : ℕ) (x y : BitString lHat) :
    splitBlocks lHat w (x + y) = splitBlocks lHat w x + splitBlocks lHat w y :=
  funext fun _ => funext fun _ => by
    dsimp only [splitBlocks, Pi.add_apply]
    split_ifs <;> rfl

/-- `splitBlocks` is injective whenever the block width `w` is positive. -/
theorem splitBlocks_injective {lHat w : ℕ} (hw : 0 < w) :
    Function.Injective (splitBlocks lHat w) := fun _ _ hxy => funext fun k => by
  have hmod := Nat.div_add_mod' k.val w
  have hquot : k.val / w < ceilDiv lHat w :=
    (Nat.le_div_iff_mul_le hw).mpr (by rw [Nat.succ_mul]; have := k.isLt; omega)
  have hlt : (k.val / w) * w + k.val % w < lHat := hmod.symm ▸ k.isLt
  simpa only [splitBlocks, hlt, ↓reduceDIte,
    show (⟨(k.val / w) * w + k.val % w, hlt⟩ : Fin lHat) = k from Fin.ext hmod] using
    congrFun (congrFun hxy ⟨k.val / w, hquot⟩) ⟨k.val % w, Nat.mod_lt k.val hw⟩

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
  simp only [Fintype.card_congr (voleHashKeyEquiv F₁ F₂), Fintype.card_prod]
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
  simp only [voleHashCore, splitBlocks_add, Pi.add_apply, map_add enc₁, map_add enc₂,
    show ∀ (f g : Fin _ → F₁), (fun i => f i + g i) = f + g from fun _ _ => rfl,
    show ∀ (f g : Fin _ → F₂), (fun i => f i + g i) = f + g from fun _ _ => rfl,
    coeffPolyHash_add, map_add emb, Prod.mk_add_mk]
  refine Prod.ext (by ring) ?_
  rw [← map_add trunc]
  exact congrArg trunc (by ring)

/-- `voleHashCore` maps the zero bit-string to `(0, 0)`. -/
@[simp, scoped grind =]
theorem voleHashCore_zero {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B) (key : VoleHashKey F₁ F₂) :
    voleHashCore (lHat := lHat) enc₁ enc₂ emb trunc key (0 : BitString lHat) = 0 := by
  simp [voleHashCore, show (fun _ : Fin _ => (0 : F₁)) = 0 from rfl,
    show (fun _ : Fin _ => (0 : F₂)) = 0 from rfl]

/-- `voleHashCore` preserves subtraction (which coincides with XOR in characteristic `2`). -/
theorem voleHashCore_sub {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x y : BitString lHat) :
    voleHashCore enc₁ enc₂ emb trunc key (x - y) =
      voleHashCore enc₁ enc₂ emb trunc key x - voleHashCore enc₁ enc₂ emb trunc key y :=
  eq_sub_of_add_eq (by rw [← voleHashCore_add, sub_add_cancel])

/-- `voleHash` is an additive homomorphism on `(x₀, x₁)`. -/
@[simp, scoped grind =]
theorem voleHash_add {F₁ F₂ G_B : Type} [Field F₁] [Field F₂] [AddCommGroup G_B]
    {lHat w₁ w₂ : ℕ}
    (enc₁ : BitString w₁ ≃+ F₁) (enc₂ : BitString w₂ ≃+ F₂)
    (emb : F₂ →+ F₁) (trunc : F₁ →+ G_B)
    (key : VoleHashKey F₁ F₂) (x y : BitString lHat × (F₁ × G_B)) :
    voleHash enc₁ enc₂ emb trunc key (x + y) =
      voleHash enc₁ enc₂ emb trunc key x + voleHash enc₁ enc₂ emb trunc key y := by
  simp only [voleHash, Prod.fst_add, Prod.snd_add, voleHashCore_add]
  abel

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
  have hw : c.w = (if c.delta then c.u else 0) + c.v := funext fun k => by
    cases hd : c.delta <;>
      simpa [hd, show (false : Bool) = 0 from rfl, show (true : Bool) = 1 from rfl] using hc k
  rw [hw, voleHashCore_add]
  split_ifs <;> simp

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
  simp only [voleHash, voleHash_preserves_voleCorrelation enc₁ enc₂ emb trunc key c₀ hc₀, hwTail]
  cases c₀.delta <;> simp [add_add_add_comm]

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
  intro u₁ v₁ w₁'
  have hw : c.w = (if c.delta then c.u else 0) + c.v := funext fun k => by
    cases hd : c.delta <;>
      simpa [hd, show (false : Bool) = 0 from rfl, show (true : Bool) = 1 from rfl] using hc k
  have hfst {a b : ℕ} (x y : BitString (a + b)) :
      BitString.fstBits (x + y) = BitString.fstBits x + BitString.fstBits y := rfl
  have hsnd {a b : ℕ} (x y : BitString (a + b)) :
      BitString.sndBits (x + y) = BitString.sndBits x + BitString.sndBits y := rfl
  cases hd : c.delta
  · simp [w₁', v₁, hw, hd]
  · simpa only [w₁', u₁, v₁, hw, hd, ↓reduceIte, hfst, hsnd, map_add, Prod.mk_add_mk] using
      voleHash_add enc₁ enc₂ emb trunc key (BitString.fstBits c.u, u₁) (BitString.fstBits c.v, v₁)

/-! ### 3. Shared Counting & Lifting Helpers -/

private theorem card_of_bitString_equiv {F : Type} [AddCommGroup F] [Fintype F] {w : ℕ}
    (enc : BitString w ≃+ F) : Fintype.card F = 2 ^ w := by
  rw [← Fintype.card_congr enc.toEquiv, BitString.card]

private theorem pos_of_bitString_equiv {F : Type} [Field F] {w : ℕ}
    (enc : BitString w ≃+ F) : 0 < w := by
  by_contra h0
  obtain rfl : w = 0 := Nat.eq_zero_of_not_pos h0
  exact zero_ne_one (enc.symm.injective (Subsingleton.elim _ _))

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
  intro x y hxy d
  let v1 := fun i => enc₁ (splitBlocks lHat w₁ (x - y) i)
  let v2 := fun j => enc₂ (splitBlocks lHat w₂ (x - y) j)
  have hv {w : ℕ} {F : Type} [Field F] (enc : BitString w ≃+ F) :
      (fun i => enc (splitBlocks lHat w (x - y) i)) ≠ 0 := fun h0 =>
    sub_ne_zero.mpr hxy <| splitBlocks_injective (pos_of_bitString_equiv enc) <|
      funext fun i => enc.injective (by simpa using congrFun h0 i)
  refine PMF.toOuterMeasure_uniformOfFintype_cond_le
    ((voleHashKeyEquiv F₁ F₂).trans (Equiv.prodComm _ _))
    (fun st : F₁ × F₂ => coeffPolyHash st.1 v1 ≠ 0 ∨ emb (coeffPolyHash st.2 v2) ≠ 0)
    _ ?_ fun ⟨s, t⟩ hne => ?_
  · rw [← PMF.uniformOfFintype_prod,
      show {st : F₁ × F₂ | ¬ (coeffPolyHash st.1 v1 ≠ 0 ∨ emb (coeffPolyHash st.2 v2) ≠ 0)} =
        {s | coeffPolyHash s v1 = coeffPolyHash s 0} ×ˢ
        {t | coeffPolyHash t v2 = coeffPolyHash t 0} from
          Set.ext fun ⟨_, _⟩ => by simp [map_eq_zero_iff emb hemb],
      PMF.toOuterMeasure_bind_pair_prod]
    exact (mul_le_mul' (isUniversalHash_coeffPolyHash _ v1 0 (hv enc₁))
      (isUniversalHash_coeffPolyHash _ v2 0 (hv enc₂))).trans_eq (by
        simp only [div_eq_mul_inv, Nat.cast_mul, ENNReal.mul_inv
          (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
          mul_mul_mul_comm])
  · let φ : F₁ × F₁ →+ F₁ := (AddMonoidHom.mulRight (coeffPolyHash s v1)).coprod
      (AddMonoidHom.mulRight (emb (coeffPolyHash t v2)))
    have hsurjφ : Function.Surjective φ := fun c => hne.elim
      (fun ha => ⟨(c * (coeffPolyHash s v1)⁻¹, 0), by simp [φ, ha]⟩)
      (fun hb => ⟨(0, c * (emb (coeffPolyHash t v2))⁻¹), by simp [φ, hb]⟩)
    rw [show {b | _} = {b | (φ.prodMap (trunc.comp φ)) b = d} from
      Set.ext fun _ => iff_of_eq (congrArg (· = d) (voleHashCore_sub ..).symm)]
    simpa only [PMF.map_apply_eq_toOuterMeasure, PMF.uniformOfFintype_apply,
      Fintype.card_prod, Nat.cast_mul] using (congrArg (· d) (PMF.uniformOfFintype_map_addHom
      (φ.prodMap (trunc.comp φ)) (hsurjφ.prodMap (hsurj.comp hsurjφ)))).le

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
  simpa [ceilDiv_eq_one_of_le hl hle, card_of_bitString_equiv enc₁, hcardB, ← pow_add] using
    voleHashCore_isDeltaUniversalHash_exact (lHat := lHat) hl enc₁ enc₂ emb hemb trunc hsurj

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
  dsimp only [maxVoleHashBits] at hlmax
  have hm1 := ceilDiv_le_of_le_mul (by omega)
    ((show p.lHat ≤ 64 * 128 by omega).trans (Nat.mul_le_mul_left 64 hsec))
  have hm2 : ceilDiv p.lHat 64 ≤ 128 := ceilDiv_le_of_le_mul (by omega) (by omega)
  refine (voleHashCore_isDeltaUniversalHash_exact (lHat := p.lHat) hl1
    enc₁ enc₂ emb hemb trunc hsurj).mono ?_
  rw [card_of_bitString_equiv enc₁, card_of_bitString_equiv enc₂, hcardB, h64,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_add, add_comm]
  refine add_le_add le_rfl (ENNReal.div_le_of_le_mul ?_)
  rw [show (2 : ℝ≥0∞) ^ (p.lambdaBits + 64) = (2 : ℝ≥0∞) ^ (p.lambdaBits + 51) * 2 ^ 13 from
      pow_add (2 : ℝ≥0∞) (p.lambdaBits + 51) 13,
    ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    one_mul]
  exact_mod_cast (Nat.mul_le_mul (show _ ≤ 63 by omega) (show _ ≤ 127 by omega)).trans (by decide)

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
  have ⟨_, _, hB, hl1, _⟩ := hp
  by_cases hsingle : p.lHat ≤ p.lambdaBits
  · simpa [ceilDiv_eq_one_of_le hl1 hsingle] using
      voleHashCore_isDeltaUniversalHash_singleBlock hl1 hsingle hp.tailBitsB_le_lambdaBits
        hcardB enc₁ enc₂ emb hemb trunc hsurj
  · refine (voleHashCore_isDeltaUniversalHash_spec hp hcardB
      enc₁ enc₂ emb hemb trunc hsurj).mono ?_
    have h2 : (2 : ℝ≥0∞) ≤ ceilDiv p.lHat p.lambdaBits := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by omega) :
        2 ≤ ceilDiv p.lHat p.lambdaBits ↔ _).mpr (by omega)
    exact (add_le_add le_rfl (ENNReal.inv_le_inv.mpr
      (pow_le_pow_right₀ (by norm_num) (by omega)))).trans <|
      (two_mul _).symm.trans_le (by gcongr)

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
  suffices ∀ (m : ℕ) (a b : F₁) (w : Fin m → F₁),
      Fin.foldl m (fun st i => zkHashStep emb s t st (w i)) (a, b) =
        (Fin.foldl m (fun x i => x * s + w i) a, Fin.foldl m (fun y i => y * emb t + w i) b) by
    simp only [zkHashEval, coeffPolyHash, this]
  refine fun m => Nat.rec (fun _ _ _ => rfl) (fun _ ih a b w => by
    simpa only [Fin.foldl_succ, zkHashStep, Function.comp_apply] using
      ih (a * s + w 0) (b * emb t + w 0) (w ∘ Fin.succ)) m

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
  simp only [Fintype.card_congr (zkHashKeyEquiv F₁ F₂), Fintype.card_prod]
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
  intro x y hxy d
  have hΔ : x - y ≠ 0 := sub_ne_zero.mpr hxy
  refine PMF.toOuterMeasure_uniformOfFintype_cond_le
    ((zkHashKeyEquiv F₁ F₂).trans (Equiv.prodComm _ _))
    (fun st : F₁ × F₂ => coeffPolyHash st.1 (x - y) ≠ 0 ∨ coeffPolyHash (emb st.2) (x - y) ≠ 0)
    _ ?_ fun ⟨s, t⟩ hne => ?_
  · rw [← PMF.uniformOfFintype_prod,
      show {st : F₁ × F₂ | ¬ (coeffPolyHash st.1 (x - y) ≠ 0 ∨
          coeffPolyHash (emb st.2) (x - y) ≠ 0)} =
        {s | coeffPolyHash s (x - y) = coeffPolyHash s 0} ×ˢ
        {t | coeffPolyHash (emb t) (x - y) = coeffPolyHash (emb t) 0} from
          Set.ext fun ⟨_, _⟩ => by simp,
      PMF.toOuterMeasure_bind_pair_prod]
    exact (mul_le_mul' (isUniversalHash_coeffPolyHash n _ 0 hΔ)
      (isUniversalHash_coeffPolyHash_of_embedding ⟨emb, hemb⟩ n _ 0 hΔ)).trans_eq (by
        simp only [div_eq_mul_inv, sq, Nat.cast_mul, ENNReal.mul_inv
          (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
          mul_mul_mul_comm])
  · let φ : F₁ × F₁ →+ F₁ := (AddMonoidHom.mulRight (coeffPolyHash s (x - y))).coprod
      (AddMonoidHom.mulRight (coeffPolyHash (emb t) (x - y)))
    have hsurjφ : Function.Surjective φ := fun c => hne.elim
      (fun ha => ⟨(c * (coeffPolyHash s (x - y))⁻¹, 0), by simp [φ, ha]⟩)
      (fun hb => ⟨(0, c * (coeffPolyHash (emb t) (x - y))⁻¹), by simp [φ, hb]⟩)
    rw [show {p | _} = {p | φ p = d} from Set.ext fun p => iff_of_eq <| congrArg (· = d) <| by
      change p.1 * coeffPolyHash s x + p.2 * coeffPolyHash (emb t) x -
          (p.1 * coeffPolyHash s y + p.2 * coeffPolyHash (emb t) y) = _
      simp only [φ, AddMonoidHom.coprod_apply, AddMonoidHom.mulRight_apply,
        ← coeffPolyHashLinear_apply, map_sub]
      ring]
    simpa only [PMF.map_apply_eq_toOuterMeasure, PMF.uniformOfFintype_apply] using
      (congrArg (· d) (PMF.uniformOfFintype_map_addHom φ hsurjφ)).le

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
  simpa only [show zkHashEvalKeyed (n := n) emb = fun k p => zkHashCore emb k p.1 + p.2 from
    funext fun k => funext fun (p : (Fin n → F₁) × F₁) =>
      zkHashEval_eq_coeffPolyHash emb k.r0 k.r1 k.s k.t p.1 p.2] using
    (zkHashCore_isDeltaUniversalHash_exact emb hemb n).isUniversalHash_add_tail

/-- Extension-field `leafHash`: `u * emb(x0) + x1` over `E` (e.g. `GF(2^{3λ})`). -/
@[expose] def leafHash {F E : Type} [AddCommGroup F] [Field E] (emb : F →+ E)
    (u : E) (x : F × E) : E := u * emb x.1 + x.2

/-- **`leafHash` is `|E|⁻¹`-universal** (`2 ^ (-3λ)` for `E = GF(2^{3λ})`) for injective `emb`. -/
theorem leafHash_isUniversalHash {F E : Type} [AddCommGroup F] [Field E] [Fintype E]
    (emb : F →+ E) (hemb : Function.Injective emb) :
    IsUniversalHash (PMF.uniformOfFintype E) (leafHash emb) ((Fintype.card E : ℝ≥0∞)⁻¹) := by
  refine IsDeltaUniversalHash.isUniversalHash_add_tail (core := fun u x => u * emb x)
    (fun x y hxy d => ?_)
  have ha : emb (x - y) ≠ 0 := fun h0 => hxy (sub_eq_zero.mp (hemb (h0.trans (map_zero emb).symm)))
  simpa only [PMF.map_apply_eq_toOuterMeasure, PMF.uniformOfFintype_apply,
    Equiv.mulRight₀_apply, map_sub, mul_sub] using
    (congrArg (· d) (PMF.uniformOfFintype_map_equiv (Equiv.mulRight₀ (emb (x - y)) ha))).le

end Cslib.Crypto.FAEST
