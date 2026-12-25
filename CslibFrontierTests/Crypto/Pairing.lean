/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Tactic.NormNum.Prime
public import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Pairing group family clients

An ordinary `module` client of `CslibFrontier.Crypto.Computational.Pairing` over the shared
`ZMod p` fixture `CslibFrontierTests.Crypto.PrimeFieldGroups`.

1. **Nonvacuity and bilinear constructor (`PairingGroupFamily.ofSmulGenerator`):** `primePairing`
   instantiates a symmetric pairing over the additive groups `ZMod p` of prime order `p` (with
   generator `1` in all three groups) from the plain multiplication map `(u, v) ↦ u * v` via
   `PairingGroupFamily.ofSmulGenerator` (and `bilinearOfSmulGenerator`), discharging every
   algebraic, encoding and polynomial-time field without `sorry` or hardness assumptions.
2. **Supporting bilinearity characterization (`biadditive_iff_apply_smul_generator`):** checks both
   directions over any `PairingGroupFamily`, a concrete non-biadditive map (`u + v` on `ZMod 5`)
   rejected via (15.7), and a boundary witness (`g₀ = 0` on `ZMod 3`) showing that generator
   surjectivity is needed.
3. **Interface equations & `fun_prop` automation:** exercises `bilinearOfSmulGenerator_apply`,
   `pair_smul_smul`, `pair_smul_generator_smul_generator` (including the symmetric-pairing DDH check
   `e(α • g₀, β • g₀) = e(g₀, γ • g₀) ↔ α * β = γ` of Boneh–Shoup (15.8)),
   `pair_generator_ne_zero`, companion `DecidableEq`, `Companion`'s `fun_prop` rules and
   `computableInPolyTime_encode_pair`.
4. **Shared cofactor-2 bi-decodable pairing fixture (`cofactor2PairingFamily`):** instantiates a
   polynomial-time `BiDecodablePairingGroupFamily` over every odd prime `q > 2`
   (`Cofactor2OddPrime`) whose prime-order source subgroup embeds as canonical even residues modulo
   `2 * q`, together with reusable order-2 torsion (`cofactor2TorsionWord`) and coset-shifted
   (`cofactor2ShiftedWord`) non-subgroup witnesses for subgroup-validation regression tests.
-/

public section

namespace CslibFrontierTests.Crypto.Pairing

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

/-- Encoded field multiplication modulo `p` on binary residues. -/
@[expose] def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- The symmetric pairing `(α, β) ↦ α * β` on the additive groups `ZMod p` of prime order `p`,
with generator `1` in `G₀`, `G₁` and `GT`, constructed from the plain multiplication function via
`PairingGroupFamily.ofSmulGenerator` (and `bilinearOfSmulGenerator`). -/
abbrev primePairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, self])
    primePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [primePairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Concrete `ZMod 7` group descriptor for pairing tests. -/
abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

/-- Canonical decoder for `primeFields`: accepts `w` iff it equals the canonical binary encoding of
its reduced residue modulo `p.val`. -/
@[expose] def primeDecode (p : PrimeDesc) (w : List Bool) : Option (ZMod p.val) :=
  if w == ((ofBits w % p.val).bits) then some (ofBits w : ZMod p.val) else none

/-- Decoding any canonical `ZMod p.val` encoding recovers the group element. -/
theorem primeDecode_encode (p : PrimeDesc) (x : ZMod p.val) :
    primeDecode p (primeFields.encode p x) = some x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  have hxlt : x.val < p.val := ZMod.val_lt x
  simp only [primeDecode, ofBits_bits, Nat.mod_eq_of_lt hxlt, beq_self_eq_true,
    ↓reduceIte, ZMod.natCast_zmod_val]

/-- Non-canonical `ZMod p.val` encodings are rejected by `primeDecode`. -/
theorem primeEncode_eq_of_decode_eq_some {p : PrimeDesc} {w : List Bool} {x : ZMod p.val}
    (h : primeDecode p w = some x) : w = primeFields.encode p x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  simp only [primeDecode] at h
  split at h
  · rename_i heq
    rw [Option.some.injEq] at h
    have hw : w = (ofBits w % p.val).bits := beq_iff_eq.mp heq
    have hval : x.val = ofBits w % p.val := by
      rw [← h, ZMod.val_natCast]
    simpa only [primeFields, hval] using hw
  · cases h

/-- Membership in `ZMod p.val` is computable in polynomial time. -/
theorem computableInPolyTime_primeIsElem :
    ComputableInPolyTime (fun p : PrimeDesc × List Bool => (primeDecode p.1 p.2).isSome)
      (encProd encPrime encBits) encBool := by
  have h1 : ComputableInPolyTime (fun p : PrimeDesc × List Bool => p.1)
      (encProd encPrime encBits) encPrime := by fun_prop
  have h2 : ComputableInPolyTime (fun p : PrimeDesc × List Bool => p.2)
      (encProd encPrime encBits) encBits := by fun_prop
  have hmodBits :
      ComputableInPolyTime (fun p : PrimeDesc × List Bool => ((ofBits p.2 % p.1.val).bits))
        (encProd encPrime encBits) encBits :=
    ((Decoder.nat.computableInPolyTime.comp h2).binary_mod'
      (computableInPolyTime_val.comp h1)).encoding_comp
  refine (h2.beq hmodBits).of_enc_eq fun p => ?_
  dsimp only [primeDecode]
  cases hbeq : p.2 == ((ofBits p.2 % p.1.val).bits) <;> simp

/-- `primeFields` equipped with its canonical bit-string decoder and polynomial-time membership
test. -/
abbrev primeDecodableFields : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := primeFields
  decode := primeDecode
  decode_encode := primeDecode_encode
  encode_eq_of_decode_eq_some := primeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElem := computableInPolyTime_primeIsElem

/-- Symmetric decodable pairing family over `ZMod p` (`G₀ = G₁ = GT = ZMod p` with generator `1`
and pairing `(u, v) ↦ u * v`). -/
abbrev primeDecodablePairing : DecodablePairingGroupFamily :=
  DecodablePairingGroupFamily.ofDecodable primeDecodableFields primeFields.self primeFields.self
    (fun d => LinearMap.mul (ZMod d.val) (ZMod d.val))
    (fun _ => by simp [primeDecodableFields, primeFields, self])
    primePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp [primePairEncoded, primeFields, self, primeDecodableFields, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Symmetric bi-decodable pairing family over `ZMod p` (`G₀ = G₁ = GT = ZMod p` with canonical
polynomial-time decoders for both source groups). -/
abbrev biDecodablePrimePairing : BiDecodablePairingGroupFamily :=
  BiDecodablePairingGroupFamily.ofDecodable primeDecodablePairing primeDecode primeDecode_encode
    primeEncode_eq_of_decode_eq_some computableInPolyTime_primeIsElem

/-- Pairing evaluation on `primePairing` reduces to field multiplication in `ZMod p.val`. -/
theorem primePairing_pair_eq (p : PrimeDesc) (a b : ZMod p.val) :
    primePairing.pair p a b = a * b := by
  simp only [primePairing, bilinearOfSmulGenerator_apply]

-- `primePairing_pair_eq` reduces `primePairing.pair` to field multiplication across `module`
-- boundaries: in `ZMod 7`, `3 * 5 = 1`.
example : primePairing.pair d7 3 5 = 1 := by
  rw [primePairing_pair_eq]
  decide

-- Concrete encoded pairing evaluation: in `ZMod 7`, `3 * 5 = 15 ≡ 1 (mod 7)`, encoded as `[true]`.
example :
    primePairing.pairEncoded
      (d7, primePairing.G₀.encode d7 3, primePairing.G₁.encode d7 5) = [true] := by
  decide

-- Non-degeneracy and `Companion`'s `DecidableEq` instance on `GT`.
example (P : PairingGroupFamily) (d : P.G₀.Desc) :
    decide (P.pair d (P.G₀.generator d) (P.G₁.generator d) = 0) = false :=
  decide_eq_false P.pair_generator_ne_zero

-- Symmetric-pairing DDH check (Boneh–Shoup (15.8), p. 625): `e(α • g₀, β • g₁) = e(g₀, γ • g₁)`
-- holds if and only if `α * β = γ` in `ZMod q`.
private theorem pair_smul_generator_eq_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α β γ : ZMod (P.G₀.order d)) :
    P.pair d (α • P.G₀.generator d) (β • P.G₁.generator d) =
      P.pair d (P.G₀.generator d) (γ • P.G₁.generator d) ↔ α * β = γ := by
  have h1 : P.G₀.generator d = (1 : ZMod (P.G₀.order d)) • P.G₀.generator d := (one_smul _ _).symm
  rw [P.pair_smul_generator_smul_generator]
  conv_lhs => rhs; rw [h1]
  rw [P.pair_smul_generator_smul_generator, one_mul]
  exact P.GT.toFamily.smul_generator_injective d |>.eq_iff

example :
    (primePairing.pair d7 ((3 : ZMod 7) • primePairing.G₀.generator d7)
        ((5 : ZMod 7) • primePairing.G₁.generator d7) =
      primePairing.pair d7 (primePairing.G₀.generator d7)
        ((1 : ZMod 7) • primePairing.GT.generator d7)) := by
  exact (pair_smul_generator_eq_iff primePairing d7 3 5 1).mpr (by decide)

-- Every `PairingGroupFamily`'s `pair d` satisfies both sides of
-- `biadditive_iff_apply_smul_generator`.
example (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (∀ u u' v, P.pair d (u + u') v = P.pair d u v + P.pair d u' v) ∧
      ∀ u v v', P.pair d u (v + v') = P.pair d u v + P.pair d u v' :=
  (biadditive_iff_apply_smul_generator
    (P.G₀.smul_generator_surjective d)
    (P.G₁.toFamily.smul_generator_surjective d)
    (fun u v => P.pair d u v)).mpr fun α β => by
      rw [P.pair_smul_smul]

-- Conversely, addition `(u, v) ↦ u + v` on `ZMod 5` violates (15.7) at `α = 1, β = 0` and is
-- therefore not biadditive by `biadditive_iff_apply_smul_generator`.
example :
    ¬ ((∀ u u' v : ZMod 5, (u + u') + v = (u + v) + (u' + v)) ∧
        ∀ u v v' : ZMod 5, u + (v + v') = (u + v) + (u + v')) := by
  have hsurj : Function.Surjective fun α : ZMod 5 => α • (1 : ZMod 5) := fun x =>
    ⟨x, mul_one x⟩
  rw [biadditive_iff_apply_smul_generator hsurj hsurj (fun u v : ZMod 5 => u + v)]
  intro h
  have h10 := h 1 0
  revert h10
  decide

-- Boundary witness for `biadditive_iff_apply_smul_generator`: when `g₀ = 0` does not generate
-- `ZMod 3`, a map can satisfy `(15.7)` for all `α, β` without being additive in its first argument.
example :
    let e : ZMod 3 → ZMod 3 → ZMod 3 := fun u _ => if u = 0 then 0 else 1
    (∀ α β : ZMod 3, e (α • (0 : ZMod 3)) (β • (1 : ZMod 3)) = (α * β) • e 0 1) ∧
      ¬ ∀ u u' v : ZMod 3, e (u + u') v = e u v + e u' v := by
  decide

-- `fun_prop` client check: `computableInPolyTime_encode_pair` composes automatically with
-- `PrimeOrderGroupFamily` and `Companion` `fun_prop` certificates (`encode_generator`,
-- `encode_zero`, `encode_add`, `encode_natCast_smul`) across module boundaries without `@[expose]`.
private theorem computableInPolyTime_pairedLinearCombination (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : P.G₀.Desc × ℕ × ℕ =>
        P.GT.encode x.1
          (P.pair x.1 ((x.2.1 : ZMod (P.G₀.order x.1)) • P.G₀.generator x.1)
            ((x.2.2 : ZMod (P.G₀.order x.1)) • P.G₁.generator x.1 + 0) +
            P.GT.generator x.1))
      (encProd P.G₀.encDesc (encProd encNat encNat)) encBits := by
  fun_prop

-- Applying `computableInPolyTime_pairedLinearCombination` to the concrete `primePairing` fixture.
example :
    ComputableInPolyTime
      (fun x : PrimeDesc × ℕ × ℕ =>
        primePairing.GT.encode x.1
          (primePairing.pair x.1 ((x.2.1 : ZMod x.1.val) • (1 : ZMod x.1.val))
            ((x.2.2 : ZMod x.1.val) • (1 : ZMod x.1.val) + 0) + (1 : ZMod x.1.val)))
      (encProd encPrime (encProd encNat encNat)) encBits :=
  computableInPolyTime_pairedLinearCombination primePairing

/-! ### Shared cofactor-2 bi-decodable pairing fixture -/

/-- Odd prime group descriptor `q > 2` for the shared cofactor-2 pairing family test fixture. -/
abbrev Cofactor2OddPrime : Type := { q : ℕ // q.Prime ∧ 2 < q }

/-- Canonical binary encoding of odd prime descriptors `Cofactor2OddPrime`. -/
@[expose] def encCofactor2OddPrime : Cofactor2OddPrime ↪ List Bool :=
  ⟨fun d => encNat d.val, fun _ _ h => Subtype.ext (encNat.injective h)⟩

/-- Canonical decoder for the prime-order subgroup of even residues modulo `2 * q`: accepts `w` iff
`ofBits w < 2 * q`, `ofBits w` is even, and `w` is its canonical binary encoding. -/
@[expose] def cofactor2Decode (d : Cofactor2OddPrime) (w : List Bool) : Option (ZMod d.val) :=
  let v := ofBits w
  if v < 2 * d.val ∧ v % 2 = 0 ∧ v.bits = w then some ((v / 2 : ℕ) : ZMod d.val) else none

/-- Prime-order subgroup of `ZMod (2 * q)` embedded as canonical even binary residues `< 2 * q`
for every odd prime `q > 2`, with polynomial-time subgroup membership test. -/
abbrev cofactor2Subgroup : DecodablePrimeOrderGroupFamily where
  Desc := Cofactor2OddPrime
  encDesc := encCofactor2OddPrime
  order d := d.val
  prime_order d := d.property.1
  Carrier d := ZMod d.val
  addCommGroup _ := inferInstance
  module _ := inferInstance
  generator _ := (1 : ZMod _)
  card_carrier d := by
    have : NeZero d.val := ⟨d.property.1.ne_zero⟩
    simp [Nat.card_eq_fintype_card, ZMod.card]
  generator_ne_zero d := by
    have : Fact d.val.Prime := ⟨d.property.1⟩
    exact one_ne_zero
  encode _ x := (2 * x.val).bits
  encode_injective d := fun x y h => by
    have : NeZero d.val := ⟨d.property.1.ne_zero⟩
    have hnat : 2 * x.val = 2 * y.val := encNat.injective h
    exact ZMod.val_injective d.val (by omega)
  add
    | (d, x, y) => ((ofBits x + ofBits y) % (2 * d.val)).bits
  add_encode d x y := by
    have : NeZero d.val := ⟨d.property.1.ne_zero⟩
    simp only [ofBits_bits]
    congr 1
    rw [ZMod.val_add, ← Nat.mul_add, Nat.mul_mod_mul_left]
  smul
    | (d, a, x) => ((a * ofBits x) % (2 * d.val)).bits
  smul_encode d a x := by
    have : NeZero d.val := ⟨d.property.1.ne_zero⟩
    simp only [ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast]
    congr 1
    rw [show a * (2 * x.val) = 2 * (a * x.val) by ring, Nat.mul_mod_mul_left,
      Nat.mul_mod a x.val d.val, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  computableInPolyTime_order := ComputableInPolyTime.of_eq fun _ => rfl
  computableInPolyTime_generator := by
    have hgen :
        (fun d : Cofactor2OddPrime => (2 * (1 : ZMod d.val).val).bits) =
          fun _ => (2 : ℕ).bits := by
      funext d
      have : Fact d.val.Prime := ⟨d.property.1⟩
      rw [ZMod.val_one, mul_one]
    rw [hgen]
    exact ComputableInPolyTime.const _
  computableInPolyTime_add := by
    have hval : ComputableInPolyTime (fun d : Cofactor2OddPrime => d.val)
        encCofactor2OddPrime encNat := ComputableInPolyTime.of_eq fun _ => rfl
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encCofactor2OddPrime)
    have h2q := (ComputableInPolyTime.const 2).binary_mul' (hval.comp hp.fst')
    exact (((Decoder.nat.computableInPolyTime.comp hp.snd'.fst').binary_add'
      (Decoder.nat.computableInPolyTime.comp hp.snd'.snd')).binary_mod' h2q).encoding_comp
  computableInPolyTime_smul := by
    have hval : ComputableInPolyTime (fun d : Cofactor2OddPrime => d.val)
        encCofactor2OddPrime encNat := ComputableInPolyTime.of_eq fun _ => rfl
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encCofactor2OddPrime (encProd encNat encBits))
    have h2q := (ComputableInPolyTime.const 2).binary_mul' (hval.comp hp.fst')
    exact ((hp.snd'.fst'.binary_mul'
      (Decoder.nat.computableInPolyTime.comp hp.snd'.snd')).binary_mod' h2q).encoding_comp
  decode := cofactor2Decode
  decode_encode d x := by
    have : NeZero d.val := ⟨d.property.1.ne_zero⟩
    have hlt : 2 * x.val < 2 * d.val := by
      have := ZMod.val_lt x
      omega
    simp only [cofactor2Decode, ofBits_bits, hlt, Nat.mul_mod_right, true_and, ↓reduceIte,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), ZMod.natCast_zmod_val]
  encode_eq_of_decode_eq_some {d w x} h := by
    have : NeZero d.val := ⟨d.property.1.ne_zero⟩
    dsimp only [cofactor2Decode] at h
    split_ifs at h with hc
    · obtain ⟨hlt, heven, hbits⟩ := hc
      obtain rfl := Option.some.inj h
      rw [ZMod.val_natCast_of_lt (by omega : ofBits w / 2 < d.val),
        show 2 * (ofBits w / 2) = ofBits w by omega, hbits]
  computableInPolyTime_isElem := by
    have hval : ComputableInPolyTime (fun d : Cofactor2OddPrime => d.val)
        encCofactor2OddPrime encNat := ComputableInPolyTime.of_eq fun _ => rfl
    have hp := ComputableInPolyTime.id' (encIn := encProd encCofactor2OddPrime encBits)
    have hq := hval.comp hp.fst'
    have hw := hp.snd'
    have hv := ComputableInPolyTime.bitsToNat.comp hw
    have hc1 := ComputableInPolyTime.binary_lt' hv
      ((ComputableInPolyTime.const 2).binary_mul' hq)
    have hc2 := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_mod' hv (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 0)
    have hc3 := ComputableInPolyTime.beq hv.encoding_comp hw
    refine ((hc1.bool_and' hc2).bool_and' hc3).of_enc_eq fun ⟨d, w⟩ => ?_
    dsimp only [cofactor2Decode]
    by_cases h : ofBits w < 2 * d.val ∧ ofBits w % 2 = 0 ∧ (ofBits w).bits = w
    · rcases h with ⟨h1, h2, h3⟩
      simp [h1, h2, h3, encNat_apply]
    · simp only [h, ↓reduceIte, Option.isSome_none]
      congr 1
      symm
      rw [Bool.eq_false_iff]
      intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, encNat_apply] at ht
      rcases ht with ⟨⟨h1, h2⟩, h3⟩
      exact h ⟨h1, h2, h3⟩

/-- Target group companion `ZMod q` with generator `4` for `cofactor2PairingFamily`. -/
abbrev cofactor2GT : cofactor2Subgroup.toPrimeOrderGroupFamily.Companion where
  Carrier d := ZMod (cofactor2Subgroup.order d)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  generator _ := (4 : ZMod _)
  card_carrier d := by
    have : NeZero (cofactor2Subgroup.order d) := ⟨(cofactor2Subgroup.prime_order d).ne_zero⟩
    simp [Nat.card_eq_fintype_card, ZMod.card]
  generator_ne_zero d := by
    change (4 : ZMod d.val) ≠ 0
    have : NeZero d.val := ⟨d.property.1.ne_zero⟩
    intro h
    have h4 : ((4 : ℕ) : ZMod d.val).val = 0 := by simpa using congrArg ZMod.val h
    rw [ZMod.val_natCast] at h4
    have hq := d.property.2
    have hodd : d.val % 2 = 1 :=
      (Nat.Prime.eq_two_or_odd d.property.1).resolve_left (Nat.ne_of_gt hq)
    by_cases h3 : d.val = 3
    · rw [h3] at h4
      exact absurd h4 (by decide)
    · rw [Nat.mod_eq_of_lt (by omega : 4 < d.val)] at h4
      omega
  encode _ z := z.val.bits
  encode_injective d := fun _ _ h => by
    have : NeZero (cofactor2Subgroup.order d) := ⟨(cofactor2Subgroup.prime_order d).ne_zero⟩
    exact ZMod.val_injective _ (encNat.injective h)
  add
    | (d, x, y) => ((ofBits x + ofBits y) % cofactor2Subgroup.order d).bits
  add_encode d x y := by
    have : NeZero (cofactor2Subgroup.order d) := ⟨(cofactor2Subgroup.prime_order d).ne_zero⟩
    simp [ofBits_bits, ZMod.val_add]
  smul
    | (d, a, x) => ((a * ofBits x) % cofactor2Subgroup.order d).bits
  smul_encode d a x := by
    have : NeZero (cofactor2Subgroup.order d) := ⟨(cofactor2Subgroup.prime_order d).ne_zero⟩
    simp only [ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast]
    congr 1
    rw [Nat.mul_mod a x.val _, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  computableInPolyTime_generator := by
    have hmod : ComputableInPolyTime
        (fun d : cofactor2Subgroup.Desc => 4 % cofactor2Subgroup.order d)
        cofactor2Subgroup.encDesc encNat :=
      ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 4)
        cofactor2Subgroup.computableInPolyTime_order
    refine hmod.encoding_comp.of_enc_eq fun d => ?_
    have : NeZero (cofactor2Subgroup.order d) := ⟨(cofactor2Subgroup.prime_order d).ne_zero⟩
    congr 1
    change (((4 : ℕ) : ZMod (cofactor2Subgroup.order d)).val).bits =
      (4 % cofactor2Subgroup.order d).bits
    rw [ZMod.val_natCast]
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair cofactor2Subgroup.encDesc)
    exact (((Decoder.nat.computableInPolyTime.comp hp.snd'.fst').binary_add'
      (Decoder.nat.computableInPolyTime.comp hp.snd'.snd')).binary_mod'
      (cofactor2Subgroup.computableInPolyTime_order.comp hp.fst')).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd cofactor2Subgroup.encDesc (encProd encNat encBits))
    exact ((hp.snd'.fst'.binary_mul'
      (Decoder.nat.computableInPolyTime.comp hp.snd'.snd')).binary_mod'
      (cofactor2Subgroup.computableInPolyTime_order.comp hp.fst')).encoding_comp

/-- Polynomial-time cofactor-2 `BiDecodablePairingGroupFamily` over every odd prime `q > 2`:
`G₀` and `G₁` are the even-residue subgroup `cofactor2Subgroup` modulo `2 * q`, `GT` is `ZMod q`
with generator `4`, and `pairEncoded` multiplies raw residue representatives modulo `q`. -/
abbrev cofactor2PairingFamily : BiDecodablePairingGroupFamily :=
  let P0 : PairingGroupFamily :=
    PairingGroupFamily.ofSmulGenerator cofactor2Subgroup.toPrimeOrderGroupFamily
      cofactor2Subgroup.toPrimeOrderGroupFamily.self cofactor2GT
      (fun d x y =>
        let x' : ZMod (cofactor2Subgroup.order d) := x
        let y' : ZMod (cofactor2Subgroup.order d) := y
        ((x' * y') • (4 : ZMod (cofactor2Subgroup.order d)) : cofactor2GT.Carrier d))
      (fun d α β => by
        change ((α • (1 : ZMod (cofactor2Subgroup.order d))) *
          (β • (1 : ZMod (cofactor2Subgroup.order d)))) •
          (4 : ZMod (cofactor2Subgroup.order d)) =
          (α * β) • (4 : ZMod (cofactor2Subgroup.order d))
        simp)
      (fun
        | (d, x, y) => ((ofBits x * ofBits y) % cofactor2Subgroup.order d).bits)
      (fun d u v => by
        have : NeZero d.val := ⟨d.property.1.ne_zero⟩
        let u' : ZMod d.val := u
        let v' : ZMod d.val := v
        change ((ofBits (2 * u'.val).bits * ofBits (2 * v'.val).bits) % d.val).bits =
          (((u' * v') • (4 : ZMod d.val)).val).bits
        simp only [ofBits_bits, smul_eq_mul]
        congr 1
        have hcast : ((2 * u'.val * (2 * v'.val) : ℕ) : ZMod d.val) =
            u' * v' * (4 : ZMod d.val) := by
          push_cast
          simp only [ZMod.natCast_zmod_val]
          ring
        rw [← ZMod.val_natCast, hcast])
      (by
        have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair cofactor2Subgroup.encDesc)
        exact (((Decoder.nat.computableInPolyTime.comp hp.snd'.fst').binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd')).binary_mod'
          (cofactor2Subgroup.computableInPolyTime_order.comp hp.fst')).encoding_comp)
  let Pdec : DecodablePairingGroupFamily :=
    { toPairingGroupFamily := P0
      decode₀ := cofactor2Subgroup.decode
      decode₀_encode := cofactor2Subgroup.decode_encode
      encode_eq_of_decode₀_eq_some := cofactor2Subgroup.encode_eq_of_decode_eq_some
      computableInPolyTime_isElem₀ := cofactor2Subgroup.computableInPolyTime_isElem }
  BiDecodablePairingGroupFamily.ofDecodable Pdec
    cofactor2Subgroup.decode
    cofactor2Subgroup.decode_encode
    cofactor2Subgroup.encode_eq_of_decode_eq_some
    cofactor2Subgroup.computableInPolyTime_isElem

/-- Canonical non-identity order-2 torsion word `q.bits` outside the prime-order subgroup of
`cofactor2PairingFamily`. -/
@[expose] def cofactor2TorsionWord (d : Cofactor2OddPrime) : List Bool := d.val.bits

/-- Non-subgroup word `((2 * u.val + q) % (2 * q)).bits` obtained by shifting an honest
`cofactor2PairingFamily` encoding by the order-2 torsion residue `q` modulo `2 * q`. -/
@[expose] def cofactor2ShiftedWord (d : Cofactor2OddPrime) (u : ZMod d.val) : List Bool :=
  ((2 * u.val + d.val) % (2 * d.val)).bits

/-- `cofactor2TorsionWord d` is distinct from the encoded `G₁` identity and rejected by
`cofactor2PairingFamily.isElem₁`. -/
theorem cofactor2TorsionWord_spec (d : Cofactor2OddPrime) :
    cofactor2TorsionWord d ≠ cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val) ∧
      cofactor2PairingFamily.isElem₁ (d, cofactor2TorsionWord d) = false := by
  have : NeZero d.val := ⟨d.property.1.ne_zero⟩
  have hpos : 0 < d.val := d.property.1.pos
  have hodd : d.val % 2 = 1 :=
    (Nat.Prime.eq_two_or_odd d.property.1).resolve_left (Nat.ne_of_gt d.property.2)
  refine ⟨?_, ?_⟩
  · intro h
    have hv := congrArg ofBits h
    change ofBits d.val.bits = ofBits (2 * (0 : ZMod d.val).val).bits at hv
    simp only [ZMod.val_zero, mul_zero, ofBits_bits] at hv
    omega
  · change (if ofBits d.val.bits < 2 * d.val ∧ ofBits d.val.bits % 2 = 0 ∧
        (ofBits d.val.bits).bits = d.val.bits then
      some ((ofBits d.val.bits / 2 : ℕ) : ZMod d.val) else none).isSome = false
    simp [ofBits_bits, hodd]

/-- `cofactor2ShiftedWord d u` is distinct from the honest `G₁` encoding of `u` and rejected by
`cofactor2PairingFamily.isElem₁`. -/
theorem cofactor2ShiftedWord_spec (d : Cofactor2OddPrime) (u : ZMod d.val) :
    cofactor2ShiftedWord d u ≠ cofactor2PairingFamily.G₁.encode d u ∧
      cofactor2PairingFamily.isElem₁ (d, cofactor2ShiftedWord d u) = false := by
  have : NeZero d.val := ⟨d.property.1.ne_zero⟩
  have hodd : d.val % 2 = 1 :=
    (Nat.Prime.eq_two_or_odd d.property.1).resolve_left (Nat.ne_of_gt d.property.2)
  have hmod_odd : (2 * u.val + d.val) % (2 * d.val) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ ⟨d.val, rfl⟩]
    omega
  have hnotElem : cofactor2PairingFamily.isElem₁ (d, cofactor2ShiftedWord d u) = false := by
    change (if ofBits (cofactor2ShiftedWord d u) < 2 * d.val ∧
        ofBits (cofactor2ShiftedWord d u) % 2 = 0 ∧
        (ofBits (cofactor2ShiftedWord d u)).bits = cofactor2ShiftedWord d u then
      some ((ofBits (cofactor2ShiftedWord d u) / 2 : ℕ) : ZMod d.val) else none).isSome = false
    simp [cofactor2ShiftedWord, ofBits_bits, hmod_odd]
  refine ⟨fun h => ?_, hnotElem⟩
  have his : cofactor2PairingFamily.isElem₁ (d, cofactor2PairingFamily.G₁.encode d u) = true :=
    cofactor2PairingFamily.G₁Dec.isElem_encode d u
  rw [← h, hnotElem] at his
  cases his

end CslibFrontierTests.Crypto.Pairing
