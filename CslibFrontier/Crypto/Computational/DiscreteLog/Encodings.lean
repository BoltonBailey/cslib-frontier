/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog

/-!
# Word encodings of group elements and scalars for `PrimeOrderGroupFamily`

Injective bit-string embeddings of elements (`encodeEmbedding`) and canonical scalar residues
(`encScalar`) of a `PrimeOrderGroupFamily`, together with uniform polynomial-time scalar
multiplication and generator-exponentiation certificates under those embeddings.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.encodeEmbedding`: group elements as words, through the
  family's injective encoding.
* `Cslib.Crypto.PrimeOrderGroupFamily.encScalar`: scalars modulo the group order as binary numbers,
  through their least nonnegative representatives.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul`: uniform
  polynomial-time scalar multiplication under `encodeEmbedding` and `encScalar`.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul_generator`: uniform
  polynomial-time generator exponentiation under `encodeEmbedding` and `encScalar`.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM

variable (F : PrimeOrderGroupFamily)

/-- Group elements as words, through the family's injective encoding. -/
def encodeEmbedding (d : F.Desc) : F.Carrier d ↪ List Bool :=
  ⟨F.encode d, F.encode_injective d⟩

/-- Scalars modulo the group order as binary numbers, through their least nonnegative
representatives. -/
def encScalar (d : F.Desc) : ZMod (F.order d) ↪ List Bool :=
  ⟨fun a => encNat a.val, encNat.injective.comp (ZMod.val_injective _)⟩

variable {F} in
/-- Scalar multiplication `k a • x a` of a computed group element by a computed scalar in
`ZMod (F.order (d a))` is computable in polynomial time under `encodeEmbedding` and `encScalar`. -/
@[fun_prop]
theorem computableInPolyTime_encodeEmbedding_smul {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {k : ∀ a, ZMod (F.order (d a))} {x : ∀ a, F.Carrier (d a)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hk : ComputableInPolyTime (fun a => F.encScalar (d a) (k a)) enc encBits)
    (hx : ComputableInPolyTime (fun a => F.encodeEmbedding (d a) (x a)) enc encBits) :
    ComputableInPolyTime (fun a => F.encodeEmbedding (d a) (k a • x a)) enc encBits := by
  have hkNat : ComputableInPolyTime (fun a => (k a).val) enc encNat :=
    hk.of_enc_eq fun _ => rfl
  exact (F.computableInPolyTime_smul_comp hd hkNat hx).of_enc_eq fun a => by
    simp only [encodeEmbedding, Function.Embedding.coeFn_mk, F.smul_encode, ZMod.natCast_zmod_val]

variable {F} in
/-- Generator exponentiation `k a • F.generator (d a)` by a computed scalar in
`ZMod (F.order (d a))` is computable in polynomial time under `encodeEmbedding` and `encScalar`. -/
@[fun_prop]
theorem computableInPolyTime_encodeEmbedding_smul_generator {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {k : ∀ a, ZMod (F.order (d a))}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hk : ComputableInPolyTime (fun a => F.encScalar (d a) (k a)) enc encBits) :
    ComputableInPolyTime (fun a => F.encodeEmbedding (d a) (k a • F.generator (d a)))
      enc encBits :=
  computableInPolyTime_encodeEmbedding_smul hd hk (F.computableInPolyTime_encode_generator hd)

end Cslib.Crypto.PrimeOrderGroupFamily
