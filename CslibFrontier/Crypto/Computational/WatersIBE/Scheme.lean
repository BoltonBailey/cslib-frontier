/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Tactic.RealizePPT

/-!
# Waters-Style Identity-Based Encryption: Scheme, Word Encoding, and Correctness

This module formalizes an **unregistered development step** toward a standard-model identity-based
encryption (IBE) scheme in the style of Waters (EUROCRYPT 2005), formulated over any
`PairingGroupFamily` `P` so it applies to both symmetric and asymmetric bilinear groups; primary-
source verification of exact theorem/section locators and `register_result` / `references.bib`
registration remain open under `#5293`.

For an identity-length schedule `ℓ : ℕ → ℕ` and deterministic group-description schedule
`d : ℕ → P.G₀.Desc`, each identity `id` of length `ℓ n` hashes to

$$H_0(\mathrm{id}) = u'_0 + \sum_{i : \mathrm{id}_i = 1} u_{0, i} \in G_0, \qquad
  H_1(\mathrm{id}) = u'_1 + \sum_{i : \mathrm{id}_i = 1} u_{1, i} \in G_1,$$

with master public key `(α • g₁, β • g₀, u'_0, u₀, u'_1, u₁)` and master secret key
`((α * β) • g₀, u'_0, u₀)`. A secret key `(msk + r • H₀(id), r • g₀)` pairs with a ciphertext
`(m + t • e(g₂, g₁), t • g₁, t • H₁(id))` via `m = c₀ - e(d₁, c₁) + e(d₂, c₂)`.

## Main definitions

* `Cslib.Crypto.WatersIBE.TypedMPK`, `Cslib.Crypto.WatersIBE.TypedMSK`,
  `Cslib.Crypto.WatersIBE.TypedSK`, `Cslib.Crypto.WatersIBE.TypedCiphertext`: typed keys and
  ciphertexts over `P`.
* `Cslib.Crypto.WatersIBE.watersScalarHash`, `Cslib.Crypto.WatersIBE.watersTypedHash`,
  `Cslib.Crypto.WatersIBE.watersHashWord`: scalar, group-level, and bounded-accumulator word-level
  Waters hashes.
* `Cslib.Crypto.WatersIBE.watersTypedIBE`: typed Waters IBE scheme over fixed-length bitstrings
  `{ w : List Bool // w.length = ℓ n }`.
* `Cslib.Crypto.WatersIBE.watersEncodedIBE`, `Cslib.Crypto.WatersIBE.watersBitIBE`,
  `Cslib.Crypto.WatersIBE.watersWordIBE`: word-level IBE families encrypting canonical target-group
  words, single bits (`0` vs `P.GT.generator`), and arbitrary-length bitstrings bitwise.
* `Cslib.Crypto.WatersIBE.watersValidEncoded`, `Cslib.Crypto.WatersIBE.watersValid`,
  `Cslib.Crypto.WatersIBE.watersValidWord`: challenge-admissibility predicates for the three word
  schemes.

## Main results

* `Cslib.Crypto.WatersIBE.watersTypedIBE_correct`: unconditional `IBE.Correct` for
  `watersTypedIBE`.
* `Cslib.Crypto.WatersIBE.watersDecryptEncoded_encode`,
  `Cslib.Crypto.WatersIBE.watersDecryptEncoded_eq_none_of_isEmpty`: canonical refinement and empty-
  input rejection for `watersDecryptEncoded`.
* `Cslib.Crypto.WatersIBE.decrypt_watersEncryptEncoded`,
  `Cslib.Crypto.WatersIBE.decrypt_watersEncryptBit`,
  `Cslib.Crypto.WatersIBE.decrypt_watersEncryptWord`: in-domain word-level decryption correctness.
* `Cslib.Crypto.WatersIBE.isPPTOn_watersSetup`, `Cslib.Crypto.WatersIBE.isPPTOn_watersKeyGen`,
  `Cslib.Crypto.WatersIBE.isPPTOn_watersEncryptEncoded`,
  `Cslib.Crypto.WatersIBE.computableInPolyTime_watersDecryptEncoded`,
  `Cslib.Crypto.WatersIBE.computableInPolyTime_watersDecryptBit`,
  `Cslib.Crypto.WatersIBE.isPPTOn_watersEncryptWord`,
  `Cslib.Crypto.WatersIBE.computableInPolyTime_watersDecryptWord`,
  `Cslib.Crypto.WatersIBE.computableInPolyTime_watersValidEncoded`,
  `Cslib.Crypto.WatersIBE.computableInPolyTime_watersValid`,
  `Cslib.Crypto.WatersIBE.computableInPolyTime_watersValidWord`: uniform strict-PPT and
  polynomial-time certificates for the scheme algorithms and admissibility predicates.

## Deviations from Waters (2005)

* **Deterministic group schedule:** parameters are supplied by a deterministic polynomial-time
  schedule `d : ℕ → P.G₀.Desc` (`PMF.pure (d n)`) rather than a randomized PPT group generator.
* **Asymmetric pairing layout and unused `G₀`-side `mpk` vector:** the scheme is stated over a
  general asymmetric `PairingGroupFamily` `G₀ × G₁ → G_T` with keys in `G₀ × G₀` and ciphertexts in
  `G_T × G₁ × G₁`; `packMPK` includes the `G₀`-side hash vector `(u'_0, u₀)` alongside `(u'_1, u₁)`
  even though encryption only reads `(u'_1, u₁)`.
* **Approximate exponent sampling:** setup, key extraction, and encryption draw exponents via
  `P.G₀.sampleExp n d`, which is within `1 / 2 ^ n` statistical distance of uniform on `ZMod q`
  (including `0 mod q`), rather than exact uniform sampling.
* **Fixed-length bitstring identities and message encoding:** identities are length-`ℓ n`
  bitstrings (wrong-length identities are rejected with `[]` / `none`), `watersEncodedIBE` checks
  messages via an explicit `isElemT` predicate, and `watersWordIBE` encrypts arbitrary `List Bool`
  messages bitwise via `0` vs `P.GT.generator`.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, EUROCRYPT 2005
  (unregistered step; primary source not locally inspected for section/theorem locators; tracked in
  `#5293`).
-/

public section

namespace Cslib.Crypto

open Cslib Probability Turing.MultiTapeTM Encryption

namespace WatersIBE

/-! ### Algebraic Waters Hash and Typed IBE Scheme -/

/-- Typed master public key of the Waters IBE scheme at group parameters `d`. -/
@[ext]
structure TypedMPK (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Public element `α • g₁ ∈ G₁`. -/
  g1One : P.G₁.Carrier d
  /-- Public element `β • g₀ ∈ G₀`. -/
  g2Zero : P.G₀.Carrier d
  /-- Constant Waters hash term `u'_0 ∈ G₀`. -/
  uZeroHead : P.G₀.Carrier d
  /-- Bit-indexed Waters hash vector `u₀ ∈ G₀^ℓ`. -/
  uZeroTail : List (P.G₀.Carrier d)
  /-- Constant Waters hash term `u'_1 ∈ G₁`. -/
  uOneHead : P.G₁.Carrier d
  /-- Bit-indexed Waters hash vector `u₁ ∈ G₁^ℓ`. -/
  uOneTail : List (P.G₁.Carrier d)

/-- Typed master secret key of the Waters IBE scheme at group parameters `d`. -/
@[ext]
structure TypedMSK (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Master secret key element `(α * β) • g₀ ∈ G₀`. -/
  secretElem : P.G₀.Carrier d
  /-- Constant Waters hash term `u'_0 ∈ G₀`. -/
  uZeroHead : P.G₀.Carrier d
  /-- Bit-indexed Waters hash vector `u₀ ∈ G₀^ℓ`. -/
  uZeroTail : List (P.G₀.Carrier d)

/-- Typed identity secret key `(d₁, d₂) ∈ G₀ × G₀`. -/
@[ext]
structure TypedSK (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Key component `msk + r • H₀(id) ∈ G₀`. -/
  d1 : P.G₀.Carrier d
  /-- Randomizer component `r • g₀ ∈ G₀`. -/
  d2 : P.G₀.Carrier d

/-- Typed Waters ciphertext `(c₀, c₁, c₂) ∈ GT × G₁ × G₁`. -/
@[ext]
structure TypedCiphertext (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Masked message `m + t • e(g₂, g₁) ∈ GT`. -/
  c0 : P.GT.Carrier d
  /-- Ephemeral randomness `t • g₁ ∈ G₁`. -/
  c1 : P.G₁.Carrier d
  /-- Identity-bound randomness `t • H₁(id) ∈ G₁`. -/
  c2 : P.G₁.Carrier d

/-- Scalar Waters hash `z' + ∑_{id_i = 1} z_i` in `ZMod q`. -/
@[expose]
def watersScalarHash (q : ℕ) (head : ℕ) (tail : List ℕ) (ident : List Bool) : ZMod q :=
  (ident.zip tail).foldl (fun acc p => if p.1 then acc + (p.2 : ZMod q) else acc) (head : ZMod q)

/-- Typed group Waters hash `head + ∑_{id_i = 1} tail_i` in a `ZMod q`-module. -/
@[expose]
def watersTypedHash {G : Type} [AddCommGroup G] (head : G) (tail : List G)
    (ident : List Bool) : G :=
  (ident.zip tail).foldl (fun acc p => if p.1 then acc + p.2 else acc) head

private theorem watersTypedHash_smul_aux {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    (g : G) (initZ : ZMod q) (zs : List ℕ) (ident : List Bool) :
    (ident.zip (zs.map fun z : ℕ => (z : ZMod q) • g)).foldl
        (fun acc p => if p.1 then acc + p.2 else acc) (initZ • g) =
      ((ident.zip zs).foldl (fun acc p => if p.1 then acc + (p.2 : ZMod q) else acc) initZ) •
        g := by
  induction ident generalizing initZ zs with
  | nil => simp only [List.zip_nil_left, List.foldl_nil]
  | cons b idRest ih =>
    cases zs with
    | nil => simp only [List.map_nil, List.zip_nil_right, List.foldl_nil]
    | cons z zRest =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      cases b with
      | false => exact ih initZ zRest
      | true =>
        simp only [↓reduceIte]
        rw [← add_smul]
        exact ih (initZ + (z : ZMod q)) zRest

/-- Evaluating `watersTypedHash` on generator multiples gives `watersScalarHash • g`. -/
theorem watersTypedHash_smul {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    (g : G) (head : ℕ) (tail : List ℕ) (ident : List Bool) :
    watersTypedHash ((head : ZMod q) • g) (tail.map fun z : ℕ => (z : ZMod q) • g) ident =
      watersScalarHash q head tail ident • g :=
  watersTypedHash_smul_aux g (head : ZMod q) tail ident

/-- Typed Waters setup sampling exponents via `sampleExp`. -/
@[expose]
noncomputable def typedSetup (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ) :
    ProbComp (TypedMPK P d × TypedMSK P d) := do
  let a ← P.G₀.sampleExp n d
  let b ← P.G₀.sampleExp n d
  let zHead ← P.G₀.sampleExp n d
  let zTail ← OracleComp.replicate ℓ (P.G₀.sampleExp n d)
  let u0Head := (zHead : ZMod (P.G₀.order d)) • P.G₀.generator d
  let u0Tail := zTail.map fun z : ℕ => (z : ZMod (P.G₀.order d)) • P.G₀.generator d
  let u1Head := (zHead : ZMod (P.G₀.order d)) • P.G₁.generator d
  let u1Tail := zTail.map fun z : ℕ => (z : ZMod (P.G₀.order d)) • P.G₁.generator d
  let mpk : TypedMPK P d :=
    ⟨(a : ZMod (P.G₀.order d)) • P.G₁.generator d,
      (b : ZMod (P.G₀.order d)) • P.G₀.generator d, u0Head, u0Tail, u1Head, u1Tail⟩
  let msk : TypedMSK P d :=
    ⟨((a * b : ℕ) : ZMod (P.G₀.order d)) • P.G₀.generator d, u0Head, u0Tail⟩
  return (mpk, msk)

/-- Typed Waters key extraction on fixed-length bitstrings `{ id : List Bool // id.length = ℓ }`.
-/
@[expose]
noncomputable def typedKeyGen (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (msk : TypedMSK P d) (ident : { w : List Bool // w.length = ℓ }) : ProbComp (TypedSK P d) := do
  let r ← P.G₀.sampleExp n d
  let h0 := watersTypedHash msk.uZeroHead msk.uZeroTail ident.val
  let rz : ZMod (P.G₀.order d) := r
  return ⟨msk.secretElem + rz • h0, rz • P.G₀.generator d⟩

/-- Typed Waters encryption of `m : P.GT.Carrier d`. -/
@[expose]
noncomputable def typedEncrypt (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (mpk : TypedMPK P d) (ident : { w : List Bool // w.length = ℓ }) (m : P.GT.Carrier d) :
    ProbComp (TypedCiphertext P d) := do
  let t ← P.G₀.sampleExp n d
  let h1 := watersTypedHash mpk.uOneHead mpk.uOneTail ident.val
  let tz : ZMod (P.G₀.order d) := t
  return ⟨m + tz • P.pair d mpk.g2Zero mpk.g1One, tz • P.G₁.generator d, tz • h1⟩

/-- Typed Waters decryption returning `some m`. -/
@[expose]
def typedDecrypt (P : PairingGroupFamily) (d : P.G₀.Desc) (sk : TypedSK P d)
    (ct : TypedCiphertext P d) : Option (P.GT.Carrier d) :=
  some (ct.c0 - P.pair d sk.d1 ct.c1 + P.pair d sk.d2 ct.c2)

/-- Typed Waters IBE record over fixed-length bitstring identities of length `ℓ n`. -/
@[expose]
noncomputable def watersTypedIBE (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) :
    IBE (TypedMPK P (d n)) (TypedMSK P (d n)) { w : List Bool // w.length = ℓ n }
      (TypedSK P (d n)) (P.GT.Carrier (d n)) (TypedCiphertext P (d n)) where
  setup := typedSetup P (d n) (ℓ n) n
  keyGen := typedKeyGen P (d n) (ℓ n) n
  encrypt := typedEncrypt P (d n) (ℓ n) n
  decrypt := typedDecrypt P (d n)

private theorem typedDecrypt_eq_message (P : PairingGroupFamily) (d : P.G₀.Desc)
    (a b r t h : ZMod (P.G₀.order d)) (m : P.GT.Carrier d) :
    typedDecrypt P d
      ⟨(a * b) • P.G₀.generator d + r • (h • P.G₀.generator d), r • P.G₀.generator d⟩
      ⟨m + t • P.pair d (b • P.G₀.generator d) (a • P.G₁.generator d),
        t • P.G₁.generator d, t • (h • P.G₁.generator d)⟩ = some m := by
  have he1 : P.pair d ((a * b) • P.G₀.generator d + r • (h • P.G₀.generator d))
      (t • P.G₁.generator d) = (a * b * t + r * h * t) • P.GT.generator d := by
    rw [map_add, LinearMap.add_apply, smul_smul, P.pair_smul_generator_smul_generator,
      P.pair_smul_generator_smul_generator, ← add_smul]
  have he2 : P.pair d (r • P.G₀.generator d) (t • (h • P.G₁.generator d)) =
      (r * h * t) • P.GT.generator d := by
    rw [smul_smul t h, P.pair_smul_generator_smul_generator, mul_comm t h, mul_assoc]
  have he0 : t • P.pair d (b • P.G₀.generator d) (a • P.G₁.generator d) =
      (a * b * t) • P.GT.generator d := by
    rw [P.pair_smul_generator_smul_generator, smul_smul, mul_comm b a, mul_comm t]
  dsimp only [typedDecrypt]
  rw [he1, he2, he0, sub_eq_add_neg, ← neg_smul, add_assoc m, ← add_smul, add_assoc m, ← add_smul,
    neg_add, add_neg_cancel_left, neg_add_cancel, zero_smul, add_zero]

/-- **Unconditional typed `IBE.Correct`** for `watersTypedIBE P d ℓ n`. -/
theorem watersTypedIBE_correct (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) : (watersTypedIBE P d ℓ n).Correct := by
  intro keys hkeys ident m sk hsk ct hct
  simp only [watersTypedIBE, typedSetup, typedKeyGen, typedEncrypt, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hsk hct ⊢
  rcases hkeys with ⟨a, _, b, _, zh, _, zt, _, rfl⟩
  rcases hsk with ⟨r, _, rfl⟩
  rcases hct with ⟨t, _, rfl⟩
  rw [watersTypedHash_smul (P.G₀.generator (d n)), watersTypedHash_smul (P.G₁.generator (d n))]
  simpa only [Nat.cast_mul] using typedDecrypt_eq_message P (d n) a b r t
    (watersScalarHash (P.G₀.order (d n)) zh zt ident.val) m

/-! ### Bounded-Accumulator Word Operations and Packing -/

/-- Word-level Waters hash with a canonical-length cap (`F.elemLenBound d`) keeping accumulators
polynomially bounded even on malformed inputs, while agreeing with `watersTypedHash` on valid
encoded elements. -/
noncomputable def watersHashWord (F : PrimeOrderGroupFamily) (d : F.Desc)
    (uList : List (List Bool)) (ident : List Bool) : List Bool :=
  let init := if uList.isEmpty then F.encode d 0 else uList.headD []
  let cap := max init.length (F.elemLenBound d)
  (ident.zip uList.tail).foldl
    (fun acc p =>
      if p.1 then
        let next := F.add (d, acc, p.2)
        if next.length ≤ cap then next else acc
      else acc)
    init

private theorem watersHashWord_foldl_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (cap : ℕ)
    (hcap : F.elemLenBound d ≤ cap) (initE : F.Carrier d) (ys : List (F.Carrier d))
    (ident : List Bool) :
    (ident.zip (ys.map (F.encode d))).foldl
        (fun acc p =>
          if p.1 then
            let next := F.add (d, acc, p.2)
            if next.length ≤ cap then next else acc
          else acc)
        (F.encode d initE) =
      F.encode d ((ident.zip ys).foldl (fun acc p => if p.1 then acc + p.2 else acc) initE) := by
  induction ident generalizing initE ys with
  | nil => simp only [List.zip_nil_left, List.foldl_nil]
  | cons b idRest ih =>
    cases ys with
    | nil => simp only [List.map_nil, List.zip_nil_right, List.foldl_nil]
    | cons y yRest =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      cases b with
      | false => exact ih initE yRest
      | true =>
        have hlen : (F.encode d (initE + y)).length ≤ cap :=
          (F.length_encode_le_elemLenBound d (initE + y)).trans hcap
        simp only [↓reduceIte, F.add_encode, hlen]
        exact ih (initE + y) yRest

/-- On canonical encoded group elements `head :: tail`, `watersHashWord` matches `watersTypedHash`.
-/
theorem watersHashWord_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (head : F.Carrier d)
    (tail : List (F.Carrier d)) (ident : List Bool) :
    watersHashWord F d ((head :: tail).map (F.encode d)) ident =
      F.encode d (watersTypedHash head tail ident) := by
  simp only [watersHashWord, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    List.headD_cons, List.tail_cons]
  exact watersHashWord_foldl_eq F d _ (Nat.le_max_right _ _) head tail ident

/-- `watersHashWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_watersHashWord (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool) × List Bool => watersHashWord F p.1 p.2.1 p.2.2)
      (encProd F.encDesc (encProd (encList encBits) encBits)) encBits := by
  let E := encProd F.encDesc (encProd (encList encBits) encBits)
  let initFn (p : F.Desc × List (List Bool) × List Bool) :=
    if p.2.1.isEmpty then F.encode p.1 0 else p.2.1.headD []
  let capFn (p : F.Desc × List (List Bool) × List Bool) :=
    max (initFn p).length (F.elemLenBound p.1)
  have hinit : ComputableInPolyTime initFn E encBits := by polytime
  have hcap : ComputableInPolyTime capFn E encUnary := by polytime
  have hlist : ComputableInPolyTime (fun p : F.Desc × List (List Bool) × List Bool =>
      p.2.2.zip p.2.1.tail) E (encList (encProd encBool encBits)) := by polytime
  have hstep : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × List Bool) × (Bool × List Bool) =>
        if q.2.1 then
          let next := F.add (q.1.1.1, q.1.2, q.2.2)
          if next.length ≤ q.1.1.2 then next else q.1.2
        else q.1.2)
      (encProd (encProd (encProd F.encDesc encUnary) encBits) (encProd encBool encBits))
      encBits := by polytime
  refine ComputableInPolyTime.foldlWith_inv
    (step := fun (par : F.Desc × ℕ) (acc : List Bool) (a : Bool × List Bool) =>
      if a.1 then
        let next := F.add (par.1, acc, a.2)
        if next.length ≤ par.2 then next else acc
      else acc)
    ((ComputableInPolyTime.fst F.encDesc _).prod hcap) hlist hinit hstep
    (fun p acc => (encBits acc).length ≤ capFn p)
    (fun _ => Nat.le_max_left _ _) (fun p acc a _ hacc => ?_)
    hcap.polyBounded_length (fun _ _ h => by
      simpa only [encUnary_apply, List.length_replicate] using h)
  dsimp only [encBits_apply] at hacc ⊢
  split_ifs <;> assumption

/-- Pack a Waters master public key `(g1One, g2Zero, uZero, uOne)` into a bit word. -/
@[expose]
def packMPK (g1One g2Zero : List Bool) (uZero uOne : List (List Bool)) : List Bool :=
  encProd encBits (encProd encBits (encProd (encList encBits) (encList encBits)))
    (g1One, g2Zero, uZero, uOne)

/-- Extract `g₁^α` word from a packed Waters master public key. -/
def mpkG1One (mpk : List Bool) : List Bool := undelimit mpk

/-- Extract `g₂` word from a packed Waters master public key. -/
def mpkG2Zero (mpk : List Bool) : List Bool := undelimit (dropDelimited mpk)

/-- Extract `G₁`-side Waters hash parameter list `u'_1 :: u₁` from a packed MPK. -/
def mpkUOne (mpk : List Bool) : List (List Bool) :=
  frames (dropDelimited (dropDelimited (dropDelimited mpk)))

/-- Pack a Waters master secret key `(secretElem, uZero)` into a bit word. -/
def packMSK (secretElem : List Bool) (uZero : List (List Bool)) : List Bool :=
  encProd encBits (encList encBits) (secretElem, uZero)

/-- Extract the master secret element word from a packed MSK. -/
def mskSecretWord (msk : List Bool) : List Bool := undelimit msk

/-- Extract `u'_0 :: u₀` from a packed MSK. -/
def mskUZero (msk : List Bool) : List (List Bool) := frames (dropDelimited msk)

/-- Pack a Waters identity secret key `(d1, d2)` into a non-empty bit word. -/
def packSK (d1 d2 : List Bool) : List Bool := encProd encBits encBits (d1, d2)

private def skD1Word (sk : List Bool) : List Bool := undelimit sk

private def skD2Word (sk : List Bool) : List Bool := dropDelimited sk

/-- Pack a Waters ciphertext `(c0, c1, c2)` into a non-empty bit word. -/
@[expose]
def packCT (c0 c1 c2 : List Bool) : List Bool :=
  encProd encBits (encProd encBits encBits) (c0, c1, c2)

private def ctC0Word (ct : List Bool) : List Bool := undelimit ct

private def ctC1Word (ct : List Bool) : List Bool := undelimit (dropDelimited ct)

private def ctC2Word (ct : List Bool) : List Bool := dropDelimited (dropDelimited ct)

/-- Packed secret keys are always non-empty. -/
theorem packSK_ne_nil (d1 d2 : List Bool) : packSK d1 d2 ≠ [] :=
  List.ne_nil_of_length_pos
    ((length_encProd encBits encBits (d1, d2)).symm ▸ Nat.add_pos_left (Nat.succ_pos _) _)

private theorem packCT_ne_nil (c0 c1 c2 : List Bool) : packCT c0 c1 c2 ≠ [] :=
  List.ne_nil_of_length_pos
    ((length_encProd encBits _ (c0, c1, c2)).symm ▸ Nat.add_pos_left (Nat.succ_pos _) _)

@[simp] theorem mpkG1One_packMPK (g1 g2 : List Bool) (u0 u1 : List (List Bool)) :
    mpkG1One (packMPK g1 g2 u0 u1) = g1 := by
  simp only [mpkG1One, packMPK, undelimit_encProd_encBits]

@[simp] theorem mpkG2Zero_packMPK (g1 g2 : List Bool) (u0 u1 : List (List Bool)) :
    mpkG2Zero (packMPK g1 g2 u0 u1) = g2 := by
  simp only [mpkG2Zero, packMPK, dropDelimited_encProd, undelimit_encProd]
  rfl

@[simp] theorem mpkUOne_packMPK (g1 g2 : List Bool) (u0 u1 : List (List Bool)) :
    mpkUOne (packMPK g1 g2 u0 u1) = u1 := by
  simp only [mpkUOne, packMPK, dropDelimited_encProd, frames_encList]
  exact List.map_id u1

@[simp] theorem mskSecretWord_packMSK (s : List Bool) (u0 : List (List Bool)) :
    mskSecretWord (packMSK s u0) = s := by
  simp only [mskSecretWord, packMSK, undelimit_encProd_encBits]

@[simp] theorem mskUZero_packMSK (s : List Bool) (u0 : List (List Bool)) :
    mskUZero (packMSK s u0) = u0 := by
  simp only [mskUZero, packMSK, dropDelimited_encProd, frames_encList]
  exact List.map_id u0

@[simp] private theorem skD1Word_packSK (d1 d2 : List Bool) : skD1Word (packSK d1 d2) = d1 := by
  simp only [skD1Word, packSK, undelimit_encProd_encBits]

@[simp] private theorem skD2Word_packSK (d1 d2 : List Bool) : skD2Word (packSK d1 d2) = d2 := by
  simp only [skD2Word, packSK, dropDelimited_encProd_encBits]

@[simp] private theorem ctC0Word_packCT (c0 c1 c2 : List Bool) :
    ctC0Word (packCT c0 c1 c2) = c0 := by
  simp only [ctC0Word, packCT, undelimit_encProd_encBits]

@[simp] private theorem ctC1Word_packCT (c0 c1 c2 : List Bool) :
    ctC1Word (packCT c0 c1 c2) = c1 := by
  simp only [ctC1Word, packCT, dropDelimited_encProd, undelimit_encProd]
  rfl

@[simp] private theorem ctC2Word_packCT (c0 c1 c2 : List Bool) :
    ctC2Word (packCT c0 c1 c2) = c2 := by
  simp only [ctC2Word, packCT, dropDelimited_encProd]
  rfl

/-- Canonical packed bit-word representation of a `TypedMPK`. -/
@[expose]
def TypedMPK.encode {P : PairingGroupFamily} {d : P.G₀.Desc} (mpk : TypedMPK P d) : List Bool :=
  packMPK (P.G₁.encode d mpk.g1One) (P.G₀.encode d mpk.g2Zero)
    ((mpk.uZeroHead :: mpk.uZeroTail).map (P.G₀.encode d))
    ((mpk.uOneHead :: mpk.uOneTail).map (P.G₁.encode d))

/-- Canonical packed bit-word representation of a `TypedMSK`. -/
@[expose]
def TypedMSK.encode {P : PairingGroupFamily} {d : P.G₀.Desc} (msk : TypedMSK P d) : List Bool :=
  packMSK (P.G₀.encode d msk.secretElem)
    ((msk.uZeroHead :: msk.uZeroTail).map (P.G₀.encode d))

/-- Canonical packed bit-word representation of a `TypedSK`. -/
@[expose]
def TypedSK.encode {P : PairingGroupFamily} {d : P.G₀.Desc} (sk : TypedSK P d) : List Bool :=
  packSK (P.G₀.encode d sk.d1) (P.G₀.encode d sk.d2)

/-- Canonical packed bit-word representation of a `TypedCiphertext`. -/
@[expose]
def TypedCiphertext.encode {P : PairingGroupFamily} {d : P.G₀.Desc} (ct : TypedCiphertext P d) :
    List Bool :=
  packCT (P.GT.encode d ct.c0) (P.G₁.encode d ct.c1) (P.G₁.encode d ct.c2)

section PolyTimePack

@[fun_prop] theorem computableInPolyTime_packMPK {α : Type} {encIn : α ↪ List Bool}
    {g1 g2 : α → List Bool} {u0 u1 : α → List (List Bool)}
    (hg1 : ComputableInPolyTime g1 encIn encBits)
    (hg2 : ComputableInPolyTime g2 encIn encBits)
    (hu0 : ComputableInPolyTime u0 encIn (encList encBits))
    (hu1 : ComputableInPolyTime u1 encIn (encList encBits)) :
    ComputableInPolyTime (fun a => packMPK (g1 a) (g2 a) (u0 a) (u1 a)) encIn encBits :=
  ComputableInPolyTime.encoding_comp (hg1.prod (hg2.prod (hu0.prod hu1)))

@[fun_prop] theorem computableInPolyTime_packSK {α : Type} {encIn : α ↪ List Bool}
    {d1 d2 : α → List Bool}
    (hd1 : ComputableInPolyTime d1 encIn encBits)
    (hd2 : ComputableInPolyTime d2 encIn encBits) :
    ComputableInPolyTime (fun a => packSK (d1 a) (d2 a)) encIn encBits :=
  ComputableInPolyTime.encoding_comp (hd1.prod hd2)

@[fun_prop] theorem computableInPolyTime_packCT {α : Type} {encIn : α ↪ List Bool}
    {c0 c1 c2 : α → List Bool}
    (hc0 : ComputableInPolyTime c0 encIn encBits)
    (hc1 : ComputableInPolyTime c1 encIn encBits)
    (hc2 : ComputableInPolyTime c2 encIn encBits) :
    ComputableInPolyTime (fun a => packCT (c0 a) (c1 a) (c2 a)) encIn encBits :=
  ComputableInPolyTime.encoding_comp (hc0.prod (hc1.prod hc2))

/-- Extracting the `G₁`-side `g₁^α` word `mpkG1One` from an encoded MPK is computable in
polynomial time. -/
@[fun_prop] theorem computableInPolyTime_mpkG1One {α : Type} {encIn : α ↪ List Bool}
    {mpk : α → List Bool} (h : ComputableInPolyTime mpk encIn encBits) :
    ComputableInPolyTime (fun a => mpkG1One (mpk a)) encIn encBits :=
  ComputableInPolyTime.undelimit.comp h

/-- Extracting the `G₀`-side `g₂` word `mpkG2Zero` from an encoded MPK is computable in
polynomial time. -/
@[fun_prop] theorem computableInPolyTime_mpkG2Zero {α : Type} {encIn : α ↪ List Bool}
    {mpk : α → List Bool} (h : ComputableInPolyTime mpk encIn encBits) :
    ComputableInPolyTime (fun a => mpkG2Zero (mpk a)) encIn encBits :=
  ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.dropDelimited.comp h)

end PolyTimePack

/-! ### Word-Level Waters Encoded, Bit, and Multi-Bit Schemes -/

/-- Word-level Waters setup at security parameter `n` under schedules `d` and `ℓ`. -/
@[expose]
noncomputable def watersSetup (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let dn := d n
  let a ← P.G₀.sampleExp n dn
  let b ← P.G₀.sampleExp n dn
  let zHead ← P.G₀.sampleExp n dn
  let zTail ← OracleComp.replicate (ℓ n) (P.G₀.sampleExp n dn)
  let zAll := zHead :: zTail
  let g0Word := P.G₀.encode dn (P.G₀.generator dn)
  let g1Word := P.G₁.encode dn (P.G₁.generator dn)
  let g1Pub := P.G₁.smul (dn, a, g1Word)
  let g2Pub := P.G₀.smul (dn, b, g0Word)
  let mskElem := P.G₀.smul (dn, a * b, g0Word)
  let uZero := zAll.map fun z => P.G₀.smul (dn, z, g0Word)
  let uOne := zAll.map fun z => P.G₁.smul (dn, z, g1Word)
  return (packMPK g1Pub g2Pub uZero uOne, packMSK mskElem uZero)

/-- Word-level Waters key generation: extracts `(d₁, d₂)` when `ident.length == ℓ n`, and returns
`[]` on out-of-domain identity words so no key is issued for malformed or extended identities. -/
@[expose]
noncomputable def watersKeyGen (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) (msk ident : List Bool) : ProbComp (List Bool) :=
  if ident.length == ℓ n then do
    let dn := d n
    let hZero := watersHashWord P.G₀ dn (mskUZero msk) ident
    let r ← P.G₀.sampleExp n dn
    let d1 := P.G₀.add (dn, mskSecretWord msk, P.G₀.smul (dn, r, hZero))
    let d2 := P.G₀.smul (dn, r, P.G₀.encode dn (P.G₀.generator dn))
    return packSK d1 d2
  else
    return []

/-- Word-level Waters encryption of an encoded target-group word `m`: encrypts when
`ident.length == ℓ n`, and returns `[]` otherwise. -/
@[expose]
noncomputable def watersEncryptEncoded (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) (mpk ident m : List Bool) : ProbComp (List Bool) :=
  if ident.length == ℓ n then do
    let dn := d n
    let hOne := watersHashWord P.G₁.toFamily dn (mpkUOne mpk) ident
    let t ← P.G₀.sampleExp n dn
    let pairGT := P.pairEncoded (dn, mpkG2Zero mpk, mpkG1One mpk)
    let c0 := P.GT.add (dn, m, P.GT.smul (dn, t, pairGT))
    let c1 := P.G₁.smul (dn, t, P.G₁.encode dn (P.G₁.generator dn))
    let c2 := P.G₁.smul (dn, t, hOne)
    return packCT c0 c1 c2
  else
    return []

/-- Deterministic word-level Waters decryption for target-group-encoded messages: rejects empty
(wrong-length-identity) keys or ciphertexts and otherwise returns `some (c₀ - e(d₁, c₁) + e(d₂,
c₂))` using `PrimeOrderGroupFamily.wordSub`. -/
def watersDecryptEncoded (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (sk ct : List Bool) : Option (List Bool) :=
  if sk.isEmpty || ct.isEmpty then
    none
  else
    let dn := d n
    let e1 := P.pairEncoded (dn, skD1Word sk, ctC1Word ct)
    let e2 := P.pairEncoded (dn, skD2Word sk, ctC2Word ct)
    some (P.GT.add (dn, P.GT.toFamily.wordSub dn (ctC0Word ct) e1, e2))

/-- `watersDecryptEncoded` rejects empty secret keys and empty ciphertexts. -/
theorem watersDecryptEncoded_eq_none_of_isEmpty (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (n : ℕ) {sk ct : List Bool} (h : (sk.isEmpty || ct.isEmpty) = true) :
    watersDecryptEncoded P d n sk ct = none := by
  simp only [watersDecryptEncoded, h, ↓reduceIte]

/-- Challenge-admissibility predicate for target-group-encoded Waters IBE: both identities have
length `ℓ n` and both messages pass the group membership test `isElemT (d n, ·)`. -/
@[expose]
def watersValidEncoded (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (isElemT : P.G₀.Desc × List Bool → Bool) :
    ℕ → List Bool → List Bool × List Bool → List Bool × List Bool → Bool :=
  fun n _ p₀ p₁ =>
    (p₀.1.length == ℓ n) && (p₁.1.length == ℓ n) &&
      isElemT (d n, p₀.2) && isElemT (d n, p₁.2)

/-- Word-level Waters IBE family encrypting encoded target-group words. -/
@[expose]
noncomputable def watersEncodedIBE (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) :
    WordIBE (List Bool) := fun n =>
  { setup := watersSetup P d ℓ n
    keyGen := watersKeyGen P d ℓ n
    encrypt := watersEncryptEncoded P d ℓ n
    decrypt := watersDecryptEncoded P d n }

/-- Canonical target-group embedding of a bit `b : Bool` (`false ↦ 0`, `true ↦ P.GT.generator`).
-/
@[expose]
def bitToGTWord (P : PairingGroupFamily) (d : P.G₀.Desc) (b : Bool) : List Bool :=
  if b then P.GT.encode d (P.GT.generator d) else P.GT.encode d 0

/-- Bit decryption for Waters IBE, matching the canonical `0` and `P.GT.generator` words. -/
@[expose]
def watersDecryptBit (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (sk ct : List Bool) : Option Bool :=
  match watersDecryptEncoded P d n sk ct with
  | none => none
  | some msgWord =>
    if msgWord == bitToGTWord P (d n) false then some false
    else if msgWord == bitToGTWord P (d n) true then some true
    else none

/-- Challenge-admissibility predicate requiring identity length `ℓ n` for single-bit messages. -/
@[expose]
def watersValid (ℓ : ℕ → ℕ) :
    ℕ → List Bool → List Bool × Bool → List Bool × Bool → Bool :=
  fun n _ p₀ p₁ => (p₀.1.length == ℓ n) && (p₁.1.length == ℓ n)

/-- Word-level single-bit Waters IBE family. -/
@[expose]
noncomputable def watersBitIBE (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) :
    WordIBE Bool := fun n =>
  { setup := watersSetup P d ℓ n
    keyGen := watersKeyGen P d ℓ n
    encrypt := fun mpk ident b => watersEncryptEncoded P d ℓ n mpk ident (bitToGTWord P (d n) b)
    decrypt := watersDecryptBit P d n }

/-- Bitwise multi-bit Waters encryption: encrypts each message bit independently when
`ident.length == ℓ n` and prepends a `true` validity bit so even `[]` ciphertexts are non-empty. -/
@[expose]
noncomputable def watersEncryptWord (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) (mpk ident m : List Bool) : ProbComp (List Bool) :=
  if ident.length == ℓ n then do
    let cts ← m.mapM fun b => watersEncryptEncoded P d ℓ n mpk ident (bitToGTWord P (d n) b)
    return true :: encList encBits cts
  else
    return []

/-- Deterministic bitwise multi-bit Waters decryption. -/
@[expose]
def watersDecryptWord (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (sk ct : List Bool) : Option (List Bool) :=
  match ct with
  | true :: rest =>
    if sk.isEmpty then none
    else
      let cts := frames rest
      if cts.all fun c => (watersDecryptBit P d n sk c).isSome then
        some (cts.map fun c => (watersDecryptBit P d n sk c).getD false)
      else
        none
  | _ => none

/-- Challenge-admissibility predicate requiring identity length `ℓ n` and equal plaintext
lengths. -/
@[expose]
def watersValidWord (ℓ : ℕ → ℕ) :
    ℕ → List Bool → List Bool × List Bool → List Bool × List Bool → Bool :=
  fun n _ p₀ p₁ => (p₀.1.length == ℓ n) && (p₁.1.length == ℓ n) && (p₀.2.length == p₁.2.length)

/-- Word-level arbitrary-length message Waters IBE family. -/
@[expose]
noncomputable def watersWordIBE (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ) :
    WordIBE (List Bool) := fun n =>
  { setup := watersSetup P d ℓ n
    keyGen := watersKeyGen P d ℓ n
    encrypt := watersEncryptWord P d ℓ n
    decrypt := watersDecryptWord P d n }

/-! ### Efficiency Certificates (`IsPPTOn` and `ComputableInPolyTime`) -/

/-- `watersSetup` is uniform strict PPT in unary `n`. -/
@[fun_prop]
theorem isPPTOn_watersSetup (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn encUnary (encProd encBits encBits) (watersSetup P d ℓ) := by
  realize_ppt [watersSetup, packMSK]

/-- `watersKeyGen` is uniform strict PPT on `(1ⁿ, msk, ident)`. -/
@[fun_prop]
theorem isPPTOn_watersKeyGen (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encKeyedInput encBits) encBits (fun x => watersKeyGen P d ℓ x.1 x.2.1 x.2.2) := by
  realize_ppt [watersKeyGen, mskSecretWord, mskUZero]

/-- `watersEncryptEncoded` is uniform strict PPT on `(1ⁿ, mpk, (ident, m))`. -/
@[fun_prop]
theorem isPPTOn_watersEncryptEncoded (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encKeyedInput (encProd encBits encBits)) encBits
      (fun x => watersEncryptEncoded P d ℓ x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  realize_ppt [watersEncryptEncoded, mpkG1One, mpkG2Zero, mpkUOne]

/-- `watersDecryptEncoded` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_watersDecryptEncoded (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => watersDecryptEncoded P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  realize_ppt [watersDecryptEncoded, skD1Word, skD2Word, ctC0Word, ctC1Word, ctC2Word]

/-- `bitToGTWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bitToGTWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × Bool => bitToGTWord P p.1 p.2)
      (encProd P.G₀.encDesc encBool) encBits :=
  ComputableInPolyTime.ite (ComputableInPolyTime.snd P.G₀.encDesc encBool)
    (P.GT.toFamily.computableInPolyTime_encode_generator
      (ComputableInPolyTime.fst P.G₀.encDesc encBool))
    (P.GT.toFamily.computableInPolyTime_encode_zero
      (ComputableInPolyTime.fst P.G₀.encDesc encBool))

/-- `watersDecryptBit` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_watersDecryptBit (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => watersDecryptBit P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBool) := by
  realize_ppt [watersDecryptBit]

/-- `watersEncryptWord` is uniform strict PPT on `(1ⁿ, mpk, (ident, m))`. -/
@[fun_prop]
theorem isPPTOn_watersEncryptWord (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc} {ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn (encKeyedInput (encProd encBits encBits)) encBits
      (fun x => watersEncryptWord P d ℓ x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let E := encKeyedInput (encProd encBits encBits)
  have hstep : IsPPTOn (encProd E encBool) encBits
      (fun p : (ℕ × List Bool × (List Bool × List Bool)) × Bool =>
        watersEncryptEncoded P d ℓ p.1.1 p.1.2.1 p.1.2.2.1 (bitToGTWord P (d p.1.1) p.2)) := by
    have _ := isPPTOn_watersEncryptEncoded P hd hℓ
    realize_ppt
  have hmap : IsPPTOn E (encList encBits)
      (fun x : ℕ × List Bool × (List Bool × List Bool) =>
        x.2.2.2.mapM fun b =>
          watersEncryptEncoded P d ℓ x.1 x.2.1 x.2.2.1 (bitToGTWord P (d x.1) b)) :=
    hstep.mapMWith (by polytime)
  realize_ppt [watersEncryptWord]

/-- `watersDecryptWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_watersDecryptWord (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => watersDecryptWord P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  have _ := computableInPolyTime_watersDecryptBit P hd
  have hrew : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        if !x.2.2.isEmpty && x.2.2.headD false then
          if x.2.1.isEmpty then none
          else
            let cts := frames x.2.2.tail
            if cts.all fun c => (watersDecryptBit P d x.1 x.2.1 c).isSome then
              some (cts.map fun c => (watersDecryptBit P d x.1 x.2.1 c).getD false)
            else none
        else none)
      (encKeyedInput encBits) (encSilentOption encBits) := by
    realize_ppt
  refine hrew.of_enc_eq fun x => ?_
  rcases x with ⟨n, sk, _ | ⟨_ | _, rest⟩⟩ <;> simp [watersDecryptWord]

/-! ### Challenge Admissibility Polynomial-Time Certificates -/

/-- `watersValidEncoded` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_watersValidEncoded (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    {ℓ : ℕ → ℕ} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hisElem : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) =>
        watersValidEncoded P d ℓ isElemT x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encChallengePairInput (encProd encBits encBits)) encBool := by
  polytime [watersValidEncoded]

/-- `watersValid` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_watersValid {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × Bool) × (List Bool × Bool) =>
        watersValid ℓ x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encChallengePairInput (encProd encBits encBool)) encBool := by
  polytime [watersValid]

/-- `watersValidWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_watersValidWord {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) =>
        watersValidWord ℓ x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encChallengePairInput (encProd encBits encBits)) encBool := by
  polytime [watersValidWord]

/-! ### Typed-to-Encoded Refinement and In-Domain Correctness -/

private theorem eval_watersSetup_eq_map (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) :
    ProbComp.eval (watersSetup P d ℓ n) =
      (ProbComp.eval (typedSetup P (d n) (ℓ n) n)).map
        (fun km => (km.1.encode, km.2.encode)) := by
  simp only [watersSetup, typedSetup, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b =>
    congrArg (PMF.bind _) (funext fun zHead => congrArg (PMF.bind _) (funext fun zTail => ?_))))
  simp only [TypedMPK.encode, TypedMSK.encode, List.map_cons, List.map_map, Function.comp_def,
    P.G₀.smul_encode, P.G₁.smul_encode]

private theorem eval_watersKeyGen_encode (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) (msk : TypedMSK P (d n)) (ident : { w : List Bool // w.length = ℓ n }) :
    ProbComp.eval (watersKeyGen P d ℓ n msk.encode ident.val) =
      (ProbComp.eval (typedKeyGen P (d n) (ℓ n) n msk ident)).map TypedSK.encode := by
  have hlen : (ident.val.length == ℓ n) = true := beq_iff_eq.mpr ident.property
  simp only [watersKeyGen, typedKeyGen, hlen, ↓reduceIte, TypedMSK.encode, mskSecretWord_packMSK,
    mskUZero_packMSK, watersHashWord_encode, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  simp only [TypedSK.encode, P.G₀.smul_encode, P.G₀.add_encode]

private theorem eval_watersEncryptEncoded_encode (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (n : ℕ) (mpk : TypedMPK P (d n))
    (ident : { w : List Bool // w.length = ℓ n }) (m : P.GT.Carrier (d n)) :
    ProbComp.eval (watersEncryptEncoded P d ℓ n mpk.encode ident.val (P.GT.encode (d n) m)) =
      (ProbComp.eval (typedEncrypt P (d n) (ℓ n) n mpk ident m)).map TypedCiphertext.encode := by
  have hlen : (ident.val.length == ℓ n) = true := beq_iff_eq.mpr ident.property
  simp only [watersEncryptEncoded, typedEncrypt, hlen, ↓reduceIte, TypedMPK.encode,
    mpkUOne_packMPK, mpkG2Zero_packMPK, mpkG1One_packMPK, watersHashWord_encode P.G₁.toFamily,
    P.pairEncoded_encode, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun t => ?_)
  simp only [TypedCiphertext.encode, P.GT.smul_encode, P.GT.add_encode, P.G₁.smul_encode]

/-- Word-level `watersDecryptEncoded` on `sk.encode` and `ct.encode` agrees with `typedDecrypt`
followed by `P.GT.encode`. -/
theorem watersDecryptEncoded_encode (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (sk : TypedSK P (d n)) (ct : TypedCiphertext P (d n)) :
    watersDecryptEncoded P d n sk.encode ct.encode =
      (typedDecrypt P (d n) sk ct).map (P.GT.encode (d n)) := by
  have hsk : sk.encode.isEmpty = false := by
    simp only [TypedSK.encode]
    exact List.isEmpty_eq_false_iff.mpr (packSK_ne_nil _ _)
  have hct : ct.encode.isEmpty = false := by
    simp only [TypedCiphertext.encode]
    exact List.isEmpty_eq_false_iff.mpr (packCT_ne_nil _ _ _)
  rw [watersDecryptEncoded, hsk, hct]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, TypedSK.encode, TypedCiphertext.encode,
    skD1Word_packSK, skD2Word_packSK, ctC0Word_packCT, ctC1Word_packCT, ctC2Word_packCT,
    P.pairEncoded_encode, P.GT.toFamily.wordSub_encode, P.GT.add_encode, typedDecrypt,
    Option.map_some]

/-- **Word-level correctness of `watersEncodedIBE`** for every canonical identity word of length
`ℓ n` and every target-group element `m : P.GT.Carrier (d n)`, derived directly from
`watersTypedIBE_correct`. -/
theorem decrypt_watersEncryptEncoded (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (ℓ : ℕ → ℕ) (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support)
    {ident : List Bool} (hlen : ident.length = ℓ n) (m : P.GT.Carrier (d n))
    {sk : List Bool} (hsk : sk ∈ (ProbComp.eval (watersKeyGen P d ℓ n keys.2 ident)).support)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (watersEncryptEncoded P d ℓ n keys.1 ident (P.GT.encode (d n) m))).support) :
    watersDecryptEncoded P d n sk ct = some (P.GT.encode (d n) m) := by
  let idSub : { w : List Bool // w.length = ℓ n } := ⟨ident, hlen⟩
  rw [eval_watersSetup_eq_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨⟨mpk, msk⟩, hkm, rfl⟩ := hkeys
  rw [eval_watersKeyGen_encode P d ℓ n msk idSub, PMF.mem_support_map_iff] at hsk
  obtain ⟨skT, hskT, rfl⟩ := hsk
  rw [eval_watersEncryptEncoded_encode P d ℓ n mpk idSub m, PMF.mem_support_map_iff] at hct
  obtain ⟨ctT, hctT, rfl⟩ := hct
  have hcorr := watersTypedIBE_correct P d ℓ n
  dsimp only [IBE.Correct, watersTypedIBE] at hcorr
  have hdec := hcorr (mpk, msk) hkm idSub m skT hskT ctT hctT
  rw [watersDecryptEncoded_encode, hdec, Option.map_some]

/-- **Word-level correctness of `watersBitIBE`** for every identity of length `ℓ n` and every bit
`b : Bool`. -/
theorem decrypt_watersEncryptBit (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support)
    {ident : List Bool} (hlen : ident.length = ℓ n) (b : Bool)
    {sk : List Bool} (hsk : sk ∈ (ProbComp.eval (watersKeyGen P d ℓ n keys.2 ident)).support)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval ((watersBitIBE P d ℓ n).encrypt keys.1 ident b)).support) :
    (watersBitIBE P d ℓ n).decrypt sk ct = some b := by
  have henc : watersDecryptEncoded P d n sk ct = some (bitToGTWord P (d n) b) := by
    cases b with
    | false => exact decrypt_watersEncryptEncoded P d ℓ n hkeys hlen 0 hsk hct
    | true => exact decrypt_watersEncryptEncoded P d ℓ n hkeys hlen (P.GT.generator (d n)) hsk hct
  have hne : bitToGTWord P (d n) true ≠ bitToGTWord P (d n) false := by
    simp only [bitToGTWord, ↓reduceIte, Bool.false_eq_true, ne_eq,
      (P.GT.encode_injective (d n)).eq_iff]
    exact P.GT.generator_ne_zero (d n)
  simp only [watersBitIBE, watersDecryptBit, henc]
  cases b with
  | false => simp only [beq_self_eq_true, ↓reduceIte]
  | true => simp only [beq_iff_eq, hne, ↓reduceIte]

/-- **Word-level correctness of `watersWordIBE`** for every identity of length `ℓ n` and every
message word `m : List Bool`. -/
theorem decrypt_watersEncryptWord (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) (ℓ : ℕ → ℕ)
    (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (watersSetup P d ℓ n)).support)
    {ident : List Bool} (hlen : ident.length = ℓ n) (m : List Bool)
    {sk : List Bool} (hsk : sk ∈ (ProbComp.eval (watersKeyGen P d ℓ n keys.2 ident)).support)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (watersEncryptWord P d ℓ n keys.1 ident m)).support) :
    watersDecryptWord P d n sk ct = some m := by
  simp only [watersEncryptWord, hlen, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  rcases hct with ⟨cts, hcts, rfl⟩
  have hskEmpty : sk.isEmpty = false := by
    simp only [watersKeyGen, hlen, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsk
    rcases hsk with ⟨_, _, rfl⟩
    exact List.isEmpty_eq_false_iff.mpr (packSK_ne_nil _ _)
  have hall : ∀ (ms : List Bool) (cs : List (List Bool)),
      cs ∈ (ProbComp.eval (ms.mapM fun b =>
        watersEncryptEncoded P d ℓ n keys.1 ident (bitToGTWord P (d n) b))).support →
      (cs.all fun c => (watersDecryptBit P d n sk c).isSome) = true ∧
        cs.map (fun c => (watersDecryptBit P d n sk c).getD false) = ms := by
    intro ms cs hcs
    induction ms generalizing cs with
    | nil =>
      rcases (PMF.mem_support_pure_iff _ _).mp hcs with rfl
      exact ⟨rfl, rfl⟩
    | cons b ms ih =>
      simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcs
      rcases hcs with ⟨c, hc, cs', hcs', rfl⟩
      have hbit : watersDecryptBit P d n sk c = some b :=
        decrypt_watersEncryptBit P d ℓ n hkeys hlen b hsk hc
      obtain ⟨hrest, hmap⟩ := ih cs' hcs'
      simp only [List.all_cons, List.map_cons, hbit, Option.isSome_some, Bool.true_and,
        Option.getD_some, hrest, hmap, and_self]
  obtain ⟨h1, h2⟩ := hall m cts hcts
  simp only [watersDecryptWord, hskEmpty, Bool.false_eq_true, ↓reduceIte, frames_encList,
    show List.map (⇑encBits) cts = cts from List.map_id cts, h1, h2]

end WatersIBE

end Cslib.Crypto
