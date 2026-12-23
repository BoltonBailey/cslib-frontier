/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Module

/-!
# The Boneh–Goh–Nissim encryption scheme: algebra of 2-DNF evaluation

The scheme of Boneh, Goh and Nissim works in a group `G` of composite order `n = q₁ * q₂` with a
bilinear pairing into a group `GT` of the same order. Groups are written additively as
`ZMod n`-modules, as in `CslibFrontier/Crypto/Computational/DiffieHellman/Finite.lean`: the
textbook `g ^ m` is `m • g`. The public key holds a generator `g` and an element `h` of the
subgroup of order `q₁`; the secret key is `q₁`. A message `m` is encrypted as
`enc m r = m • g + r • h`. Multiplying a ciphertext by `q₁` removes the blinding term and leaves
`m • (q₁ • g)`, from which `m` is read off as a discrete logarithm when it is smaller than `q₂`.

Ciphertexts add, and the pairing multiplies two of them once: `pair (enc m₁ r₁) (enc m₂ r₂)` is an
encryption of `m₁ * m₂` in the target group, under the generator `gT = pair g g` and the blinding
element `hT = pair g h`. Target ciphertexts still add, so the scheme evaluates sums of products of
two encrypted values, and in particular counts the satisfied clauses of a 2-DNF formula.

This module proves the algebraic identities behind that description, for an arbitrary bilinear
pairing: the homomorphisms, the effect of the secret key, correctness of the exhaustive-search
decryption, evaluation of 2-DNF formulas, and that re-randomizing a ciphertext or an evaluated
product gives exactly the distribution of a fresh encryption of the same message.

## Main definitions

* `Cslib.Crypto.BGN.Params`: the two factors, the generator, the exponent of the second generator
  and the pairing, with `Cslib.Crypto.BGN.Params.h`, `Cslib.Crypto.BGN.Params.gT` and
  `Cslib.Crypto.BGN.Params.hT`.
* `Cslib.Crypto.BGN.Params.enc`, `Cslib.Crypto.BGN.Params.encT`, `Cslib.Crypto.BGN.Params.mul`:
  encryption in the source and target groups and the homomorphic product.
* `Cslib.Crypto.BGN.dlog`, `Cslib.Crypto.BGN.Params.decrypt`, `Cslib.Crypto.BGN.Params.decryptT`:
  decryption by exhaustive search for the discrete logarithm after multiplying by `q₁`.
* `Cslib.Crypto.BGN.Literal`, `Cslib.Crypto.BGN.Clause`, `Cslib.Crypto.BGN.Literal.holds`,
  `Cslib.Crypto.BGN.Clause.holds`, `Cslib.Crypto.BGN.satisfiedCount`,
  `Cslib.Crypto.BGN.Params.encLiteral`, `Cslib.Crypto.BGN.Params.evalDNF`: 2-DNF formulas,
  evaluation, the number of clauses an assignment satisfies, and homomorphic evaluation.

## Main results

* `Cslib.Crypto.BGN.Params.natCast_q₁_smul_h`, `Cslib.Crypto.BGN.Params.pair_h_g`,
  `Cslib.Crypto.BGN.Params.pair_h_h`, `Cslib.Crypto.BGN.Params.natCast_q₁_smul_hT`: blinding-element
  identities and pairing relations.
* `Cslib.Crypto.BGN.Params.enc_add`, `Cslib.Crypto.BGN.Params.smul_enc`,
  `Cslib.Crypto.BGN.Params.enc_sub`, `Cslib.Crypto.BGN.Params.encT_add`,
  `Cslib.Crypto.BGN.Params.smul_encT`: the additive homomorphisms.
* `Cslib.Crypto.BGN.Params.pair_enc_enc`, `Cslib.Crypto.BGN.Params.mul_enc_enc`: the pairing of
  two ciphertexts is a target encryption of the product, with explicit randomness.
* `Cslib.Crypto.BGN.Params.natCast_q₁_smul_enc`, `Cslib.Crypto.BGN.Params.natCast_q₁_smul_encT`:
  the secret key removes the blinding term.
* `Cslib.Crypto.BGN.dlog_eq_some`, `Cslib.Crypto.BGN.Params.decrypt_enc`,
  `Cslib.Crypto.BGN.Params.decryptT_encT`, `Cslib.Crypto.BGN.Params.decryptT_mul_enc_enc`:
  decryption returns the message modulo `q₂` when the generator has order `n`.
* `Cslib.Crypto.BGN.Params.natCast_q₁_smul_evalDNF`, `Cslib.Crypto.BGN.Params.decryptT_evalDNF`,
  `Cslib.Crypto.BGN.Params.decryptT_evalDNF_eq_zero_iff`: evaluating a 2-DNF formula on encrypted
  bits and decrypting gives the number of satisfied clauses modulo `q₂`; with fewer than `q₂`
  clauses the result is `0` iff the formula is false.
* `Cslib.Crypto.BGN.Params.map_enc_add_smul_h`, `Cslib.Crypto.BGN.Params.map_mul_enc_enc`,
  `Cslib.Crypto.BGN.Params.map_evalDNF`: re-randomized ciphertexts, products and formula
  evaluations are distributed as fresh encryptions of the same message.

## Scope

This module formalizes only the fixed-group algebraic and exact-`PMF` core of the Boneh–Goh–Nissim
(TCC 2005) 2-DNF scheme, and holds for every bilinear `pair`. Nothing is proved about security:
the subgroup decision assumption, semantic security, a group family with a security parameter, and
key generation are out of scope. No section or theorem numbers of Boneh, Goh, and Nissim
(TCC 2005) are cited here.

`decrypt` searches all of `Fin q₂`, and no running time is claimed here. The second generator is
`a • g` for a fixed exponent `a`, so `h = (a * q₂) • g`. No assumption relates `q₁` and `q₂`
beyond `q₁ * q₂ = n`: primality and coprimality matter for security, not for the identities below.
`Literal` and `Clause` are defined locally rather than reusing `Cslib.Logic.PL.Literal`
(`Std.Internal.Sat.Literal`) and `Cslib.Logic.PL.DNF`: `Literal` uses named fields (`var`,
`positive`) instead of numeric projections, and `Clause` models an exact-width-2 DNF conjunction
without width-2 invariants (whereas `Cslib.Logic.PL.Clause` is a CNF disjunction).

## References

* D. Boneh, E.-J. Goh, and K. Nissim, "Evaluating 2-DNF Formulas on Ciphertexts", TCC 2005.
-/

public section

namespace Cslib.Crypto.BGN

open Cslib.Probability

/-! ### Parameters and encryption -/

/-- Parameters of the Boneh–Goh–Nissim scheme in groups `G` and `GT` of order `n`, written
additively as `ZMod n`-modules. -/
structure Params (n : ℕ) (G GT : Type*) [AddCommGroup G] [Module (ZMod n) G]
    [AddCommGroup GT] [Module (ZMod n) GT] where
  /-- The order of the blinding subgroup; the secret key. -/
  q₁ : ℕ
  /-- The order of the subgroup that carries the message. -/
  q₂ : ℕ
  /-- The group order factors as `q₁ * q₂`. -/
  mul_eq : q₁ * q₂ = n
  /-- The public generator. -/
  g : G
  /-- The exponent of the second generator `a • g`. -/
  a : ZMod n
  /-- The bilinear pairing. -/
  pair : G →ₗ[ZMod n] G →ₗ[ZMod n] GT

namespace Params

variable {n : ℕ} {G GT : Type*} [AddCommGroup G] [Module (ZMod n) G]
  [AddCommGroup GT] [Module (ZMod n) GT] (P : Params n G GT)

/-- The public blinding element `h = q₂ • (a • g)`, of order dividing `q₁`. -/
@[expose] def h : G := (P.a * (P.q₂ : ZMod n)) • P.g

/-- The generator `pair g g` of the target group. -/
@[expose] def gT : GT := P.pair P.g P.g

/-- The blinding element `pair g h` of the target group. -/
@[expose] def hT : GT := P.pair P.g P.h

/-- Encryption of `m` with randomness `r` in the source group: `m • g + r • h`. -/
@[expose] def enc (m r : ZMod n) : G := m • P.g + r • P.h

/-- Encryption of `m` with randomness `r` in the target group: `m • gT + r • hT`. -/
@[expose] def encT (m r : ZMod n) : GT := m • P.gT + r • P.hT

/-- The homomorphic product of two source ciphertexts, re-randomized by `r`: a target
ciphertext. -/
@[expose] def mul (c₁ c₂ : G) (r : ZMod n) : GT := P.pair c₁ c₂ + r • P.hT

/-- The two factors multiply to zero in `ZMod n`. -/
private theorem natCast_q₁_mul_natCast_q₂ : (P.q₁ : ZMod n) * (P.q₂ : ZMod n) = 0 := by
  rw [← Nat.cast_mul, P.mul_eq, ZMod.natCast_self]

/-- The secret key annihilates the blinding element. -/
@[simp]
theorem natCast_q₁_smul_h : (P.q₁ : ZMod n) • P.h = 0 := by
  rw [h, smul_smul, mul_left_comm, P.natCast_q₁_mul_natCast_q₂, mul_zero, zero_smul]

/-- Pairing the blinding element with the generator, in either order, gives `hT`. -/
theorem pair_h_g : P.pair P.h P.g = P.hT := by
  rw [h, map_smul, LinearMap.smul_apply, hT, h, map_smul]

/-- The pairing of the blinding element with itself is a multiple of `hT`. -/
theorem pair_h_h : P.pair P.h P.h = (P.a * (P.q₂ : ZMod n)) • P.hT := by
  have hh : P.pair P.h = (P.a * (P.q₂ : ZMod n)) • P.pair P.g := map_smul P.pair _ P.g
  rw [hh, LinearMap.smul_apply, hT]

/-- The secret key annihilates the blinding element of the target group. -/
@[simp]
theorem natCast_q₁_smul_hT : (P.q₁ : ZMod n) • P.hT = 0 := by
  rw [hT, ← map_smul, natCast_q₁_smul_h, map_zero]

/-! ### Homomorphisms -/

/-- Adding ciphertexts adds messages and randomness. -/
theorem enc_add (m₁ r₁ m₂ r₂ : ZMod n) :
    P.enc m₁ r₁ + P.enc m₂ r₂ = P.enc (m₁ + m₂) (r₁ + r₂) := by
  simp only [enc, add_smul]
  abel

/-- Multiplying a ciphertext by a public scalar multiplies message and randomness. -/
theorem smul_enc (k m r : ZMod n) : k • P.enc m r = P.enc (k * m) (k * r) := by
  simp only [enc, smul_add, smul_smul]

/-- Subtracting ciphertexts subtracts messages and randomness. -/
theorem enc_sub (m₁ r₁ m₂ r₂ : ZMod n) :
    P.enc m₁ r₁ - P.enc m₂ r₂ = P.enc (m₁ - m₂) (r₁ - r₂) := by
  simp only [enc, sub_smul]
  abel

/-- The generator is the encryption of `1` with no randomness. -/
private theorem enc_one_zero : P.enc 1 0 = P.g := by
  rw [enc, one_smul, zero_smul, add_zero]

/-- Adding target ciphertexts adds messages and randomness. -/
theorem encT_add (m₁ r₁ m₂ r₂ : ZMod n) :
    P.encT m₁ r₁ + P.encT m₂ r₂ = P.encT (m₁ + m₂) (r₁ + r₂) := by
  simp only [encT, add_smul]
  abel

/-- Multiplying a target ciphertext by a public scalar multiplies message and randomness. -/
theorem smul_encT (k m r : ZMod n) : k • P.encT m r = P.encT (k * m) (k * r) := by
  simp only [encT, smul_add, smul_smul]

/-- The target encryption of `0` with no randomness is `0`. -/
@[simp]
theorem encT_zero_zero : P.encT 0 0 = 0 := by
  rw [encT, zero_smul, zero_smul, add_zero]

/-- The pairing of two ciphertexts is a target encryption of the product of the messages. -/
theorem pair_enc_enc (m₁ r₁ m₂ r₂ : ZMod n) :
    P.pair (P.enc m₁ r₁) (P.enc m₂ r₂) =
      P.encT (m₁ * m₂) (m₁ * r₂ + r₁ * m₂ + P.a * (P.q₂ : ZMod n) * r₁ * r₂) := by
  have hgg : P.pair P.g P.g = P.gT := rfl
  have hgh : P.pair P.g P.h = P.hT := rfl
  simp only [enc, encT, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, pair_h_g,
    pair_h_h, hgg, hgh]
  module

/-- The homomorphic product of encryptions of `m₁` and `m₂` is a target encryption of
`m₁ * m₂`. -/
theorem mul_enc_enc (m₁ r₁ m₂ r₂ r : ZMod n) :
    P.mul (P.enc m₁ r₁) (P.enc m₂ r₂) r =
      P.encT (m₁ * m₂) (m₁ * r₂ + r₁ * m₂ + P.a * (P.q₂ : ZMod n) * r₁ * r₂ + r) := by
  rw [mul, pair_enc_enc, encT, encT, add_smul _ r, add_assoc]

/-! ### The secret key -/

/-- Multiplying a ciphertext by the secret key removes the blinding term. -/
theorem natCast_q₁_smul_enc (m r : ZMod n) :
    (P.q₁ : ZMod n) • P.enc m r = m • ((P.q₁ : ZMod n) • P.g) := by
  rw [enc, smul_add, smul_comm _ r, natCast_q₁_smul_h, smul_zero, add_zero, smul_comm]

/-- Multiplying a target ciphertext by the secret key removes the blinding term. -/
theorem natCast_q₁_smul_encT (m r : ZMod n) :
    (P.q₁ : ZMod n) • P.encT m r = m • ((P.q₁ : ZMod n) • P.gT) := by
  rw [encT, smul_add, smul_comm _ r, natCast_q₁_smul_hT, smul_zero, add_zero, smul_comm]

end Params

/-! ### Decryption by exhaustive search -/

section Dlog

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod n) M]

/-- The first `m : Fin q₂` with `q₁ • c = m • (q₁ • base)`, if there is one: the discrete
logarithm of `q₁ • c` to the base `q₁ • base`, found by exhaustive search. -/
@[expose] def dlog [DecidableEq M] (q₁ q₂ : ℕ) (base c : M) : Option (Fin q₂) :=
  (List.finRange q₂).find? fun m =>
    decide ((q₁ : ZMod n) • c = (m.val : ZMod n) • ((q₁ : ZMod n) • base))

/-- When `base` has order `n = q₁ * q₂`, two natural multiples of `q₁ • base` agree iff the
multipliers agree modulo `q₂`. -/
private theorem natCast_smul_natCast_smul_eq_iff [NeZero n] {q₁ q₂ : ℕ} (hn : q₁ * q₂ = n)
    {base : M} (hbase : Function.Injective fun x : ZMod n => x • base) (k k' : ℕ) :
    (k : ZMod n) • ((q₁ : ZMod n) • base) = (k' : ZMod n) • ((q₁ : ZMod n) • base) ↔
      k ≡ k' [MOD q₂] := by
  have hq₁ : q₁ ≠ 0 := fun h0 => NeZero.ne n (by rw [← hn, h0, Nat.zero_mul])
  rw [smul_smul, smul_smul, ← Nat.cast_mul, ← Nat.cast_mul, hbase.eq_iff,
    ZMod.natCast_eq_natCast_iff, ← hn, Nat.mul_comm q₁ q₂]
  exact Nat.ModEq.mul_right_cancel_iff' hq₁

/-- Correctness of `dlog`: if `base` has order `n = q₁ * q₂` and `q₁ • c = m • (q₁ • base)`, the
search returns `m` reduced modulo `q₂`. -/
theorem dlog_eq_some [NeZero n] [DecidableEq M] {q₁ q₂ : ℕ} (hn : q₁ * q₂ = n) {base : M}
    (hbase : Function.Injective fun x : ZMod n => x • base) {c : M} {m : ℕ}
    (hc : (q₁ : ZMod n) • c = (m : ZMod n) • ((q₁ : ZMod n) • base)) :
    (dlog (n := n) q₁ q₂ base c).map Fin.val = some (m % q₂) := by
  have hq₂ : 0 < q₂ :=
    Nat.pos_of_ne_zero fun h0 => NeZero.ne n (by rw [← hn, h0, Nat.mul_zero])
  cases hfind : dlog (n := n) q₁ q₂ base c with
  | none =>
    refine absurd ?_ (List.find?_eq_none.mp hfind ⟨m % q₂, Nat.mod_lt m hq₂⟩ (List.mem_finRange _))
    exact decide_eq_true (hc.trans
      ((natCast_smul_natCast_smul_eq_iff hn hbase m (m % q₂)).mpr (Nat.mod_modEq m q₂).symm))
  | some m' =>
    rw [dlog] at hfind
    have hp := List.find?_some hfind
    have hm' := of_decide_eq_true hp
    have hmod := (natCast_smul_natCast_smul_eq_iff hn hbase m'.val m).mp (hm'.symm.trans hc)
    rw [Option.map_some, Option.some.injEq]
    exact (Nat.mod_eq_of_lt m'.isLt).symm.trans hmod

end Dlog

namespace Params

variable {n : ℕ} {G GT : Type*} [AddCommGroup G] [Module (ZMod n) G]
  [AddCommGroup GT] [Module (ZMod n) GT] (P : Params n G GT)

/-- Decryption of a source ciphertext: the discrete logarithm of `q₁ • c` to the base
`q₁ • g`, searched in `Fin q₂`. -/
@[expose] def decrypt [DecidableEq G] (c : G) : Option (Fin P.q₂) :=
  dlog (n := n) P.q₁ P.q₂ P.g c

/-- Decryption of a target ciphertext: the discrete logarithm of `q₁ • c` to the base
`q₁ • gT`, searched in `Fin q₂`. -/
@[expose] def decryptT [DecidableEq GT] (c : GT) : Option (Fin P.q₂) :=
  dlog (n := n) P.q₁ P.q₂ P.gT c

/-- Correctness of decryption: when `g` has order `n`, an encryption of the natural number `m`
decrypts to `m % q₂`, for any randomness. In particular a message below `q₂` is recovered, and a
larger one wraps around. -/
theorem decrypt_enc [NeZero n] [DecidableEq G]
    (hg : Function.Injective fun x : ZMod n => x • P.g) (m : ℕ) (r : ZMod n) :
    (P.decrypt (P.enc m r)).map Fin.val = some (m % P.q₂) :=
  dlog_eq_some P.mul_eq hg (P.natCast_q₁_smul_enc m r)

/-- Correctness of target decryption: when `gT` has order `n`, a target encryption of the natural
number `m` decrypts to `m % q₂`. -/
theorem decryptT_encT [NeZero n] [DecidableEq GT]
    (hgT : Function.Injective fun x : ZMod n => x • P.gT) (m : ℕ) (r : ZMod n) :
    (P.decryptT (P.encT m r)).map Fin.val = some (m % P.q₂) :=
  dlog_eq_some P.mul_eq hgT (P.natCast_q₁_smul_encT m r)

/-- The homomorphic product of encryptions of `m₁` and `m₂` decrypts to `m₁ * m₂` modulo `q₂`. -/
theorem decryptT_mul_enc_enc [NeZero n] [DecidableEq GT]
    (hgT : Function.Injective fun x : ZMod n => x • P.gT) (m₁ m₂ : ℕ) (r₁ r₂ r : ZMod n) :
    (P.decryptT (P.mul (P.enc m₁ r₁) (P.enc m₂ r₂) r)).map Fin.val =
      some (m₁ * m₂ % P.q₂) := by
  rw [mul_enc_enc, ← Nat.cast_mul]
  exact P.decryptT_encT hgT (m₁ * m₂) _

end Params

/-! ### 2-DNF formulas -/

/-- A literal over variables `ι`: a variable, or its negation when `positive` is `false`. -/
structure Literal (ι : Type*) where
  /-- The variable. -/
  var : ι
  /-- Whether the literal is the variable itself and not its negation. -/
  positive : Bool

/-- A clause of a 2-DNF formula: the conjunction of two literals. -/
structure Clause (ι : Type*) where
  /-- The first literal. -/
  left : Literal ι
  /-- The second literal. -/
  right : Literal ι

/-- The truth value of a literal under an assignment. -/
@[expose] def Literal.holds {ι : Type*} (l : Literal ι) (x : ι → Bool) : Bool :=
  if l.positive then x l.var else !x l.var

/-- The truth value of a clause under an assignment. -/
@[expose] def Clause.holds {ι : Type*} (c : Clause ι) (x : ι → Bool) : Bool :=
  c.left.holds x && c.right.holds x

/-- The number of clauses of a 2-DNF formula, given as a list of clauses, that an assignment
satisfies. The formula holds iff this number is positive. -/
@[expose] def satisfiedCount {ι : Type*} (φ : List (Clause ι)) (x : ι → Bool) : ℕ :=
  φ.countP fun c => c.holds x

/-- The randomness of an evaluated literal: that of the variable, negated for a negated
literal. -/
private def literalRand {n : ℕ} {ι : Type*} (l : Literal ι) (ρ : ι → ZMod n) : ZMod n :=
  if l.positive then ρ l.var else -ρ l.var

namespace Params

variable {n : ℕ} {G GT : Type*} [AddCommGroup G] [Module (ZMod n) G]
  [AddCommGroup GT] [Module (ZMod n) GT] (P : Params n G GT) {ι : Type*}

/-- Homomorphic evaluation of a literal on ciphertexts `c` of the variables: the ciphertext of
the variable, or `g` minus it for a negated literal. -/
@[expose] def encLiteral (l : Literal ι) (c : ι → G) : G :=
  if l.positive then c l.var else P.g - c l.var

/-- Homomorphic evaluation of a 2-DNF formula on ciphertexts `c` of the variables, re-randomized
by `r`: the sum over the clauses of the pairings of their two evaluated literals. -/
@[expose] def evalDNF (φ : List (Clause ι)) (c : ι → G) (r : ZMod n) : GT :=
  (φ.map fun cl => P.pair (P.encLiteral cl.left c) (P.encLiteral cl.right c)).sum + r • P.hT

/-- An evaluated literal is an encryption of its truth value. -/
private theorem encLiteral_enc (l : Literal ι) (x : ι → Bool) (ρ : ι → ZMod n) :
    P.encLiteral l (fun i => P.enc ((x i).toNat : ZMod n) (ρ i)) =
      P.enc ((l.holds x).toNat : ZMod n) (literalRand l ρ) := by
  cases hp : l.positive
  · simp only [encLiteral, Literal.holds, literalRand, hp, Bool.false_eq_true, ↓reduceIte]
    rw [← P.enc_one_zero, enc_sub, zero_sub]
    cases x l.var <;> simp
  · simp only [encLiteral, Literal.holds, literalRand, hp, ↓reduceIte]

/-- The randomness of an evaluated clause, as a target ciphertext. -/
private def clauseRand (cl : Clause ι) (x : ι → Bool) (ρ : ι → ZMod n) : ZMod n :=
  ((cl.left.holds x).toNat : ZMod n) * literalRand cl.right ρ +
    literalRand cl.left ρ * ((cl.right.holds x).toNat : ZMod n) +
    P.a * (P.q₂ : ZMod n) * literalRand cl.left ρ * literalRand cl.right ρ

/-- The pairing of the two evaluated literals of a clause is a target encryption of the truth
value of the clause. -/
private theorem pair_encLiteral_encLiteral (cl : Clause ι) (x : ι → Bool) (ρ : ι → ZMod n) :
    P.pair (P.encLiteral cl.left fun i => P.enc ((x i).toNat : ZMod n) (ρ i))
        (P.encLiteral cl.right fun i => P.enc ((x i).toNat : ZMod n) (ρ i)) =
      P.encT ((cl.holds x).toNat : ZMod n) (P.clauseRand cl x ρ) := by
  rw [encLiteral_enc, encLiteral_enc, pair_enc_enc, clauseRand, Clause.holds]
  cases cl.left.holds x <;> cases cl.right.holds x <;> simp

/-- Evaluating a 2-DNF formula on encrypted bits gives a target encryption of the number of
satisfied clauses. -/
private theorem evalDNF_enc (φ : List (Clause ι)) (x : ι → Bool) (ρ : ι → ZMod n) (r : ZMod n) :
    P.evalDNF φ (fun i => P.enc ((x i).toNat : ZMod n) (ρ i)) r =
      P.encT (satisfiedCount φ x) ((φ.map fun cl => P.clauseRand cl x ρ).sum + r) := by
  have hsum : (φ.map fun cl =>
        P.pair (P.encLiteral cl.left fun i => P.enc ((x i).toNat : ZMod n) (ρ i))
          (P.encLiteral cl.right fun i => P.enc ((x i).toNat : ZMod n) (ρ i))).sum =
      P.encT (satisfiedCount φ x) (φ.map fun cl => P.clauseRand cl x ρ).sum := by
    induction φ with
    | nil => simp [satisfiedCount]
    | cons cl φ ih =>
      rw [List.map_cons, List.sum_cons, ih, pair_encLiteral_encLiteral, encT_add, List.map_cons,
        List.sum_cons]
      dsimp only [satisfiedCount]
      rw [List.countP_cons]
      cases cl.holds x <;> simp [add_comm]
  rw [evalDNF, hsum, encT, encT, add_smul _ r, add_assoc]

/-- Multiplying an evaluated 2-DNF formula by the secret key leaves the number of satisfied
clauses in the exponent of `q₁ • gT`. -/
theorem natCast_q₁_smul_evalDNF (φ : List (Clause ι)) (x : ι → Bool) (ρ : ι → ZMod n)
    (r : ZMod n) :
    (P.q₁ : ZMod n) • P.evalDNF φ (fun i => P.enc ((x i).toNat : ZMod n) (ρ i)) r =
      (satisfiedCount φ x : ZMod n) • ((P.q₁ : ZMod n) • P.gT) := by
  rw [evalDNF_enc, natCast_q₁_smul_encT]

/-- Evaluating a 2-DNF formula on encrypted bits and decrypting gives the number of satisfied
clauses modulo `q₂`, when `gT` has order `n`. -/
theorem decryptT_evalDNF [NeZero n] [DecidableEq GT]
    (hgT : Function.Injective fun x : ZMod n => x • P.gT) (φ : List (Clause ι)) (x : ι → Bool)
    (ρ : ι → ZMod n) (r : ZMod n) :
    (P.decryptT (P.evalDNF φ (fun i => P.enc ((x i).toNat : ZMod n) (ρ i)) r)).map Fin.val =
      some (satisfiedCount φ x % P.q₂) := by
  rw [evalDNF_enc]
  exact P.decryptT_encT hgT _ _

/-- For a formula with fewer than `q₂` clauses, the evaluated formula decrypts to `0` iff the
assignment satisfies no clause, that is iff the formula is false. -/
theorem decryptT_evalDNF_eq_zero_iff [NeZero n] [DecidableEq GT]
    (hgT : Function.Injective fun x : ZMod n => x • P.gT) (φ : List (Clause ι))
    (hφ : φ.length < P.q₂) (x : ι → Bool) (ρ : ι → ZMod n) (r : ZMod n) :
    (P.decryptT (P.evalDNF φ (fun i => P.enc ((x i).toNat : ZMod n) (ρ i)) r)).map Fin.val =
        some 0 ↔
      ∀ c ∈ φ, c.holds x = false := by
  rw [P.decryptT_evalDNF hgT, satisfiedCount,
    Nat.mod_eq_of_lt (List.countP_le_length.trans_lt hφ), Option.some.injEq, List.countP_eq_zero]
  simp

/-! ### Re-randomization -/

/-- Re-randomizing a ciphertext of `m` by a uniform multiple of `h` gives the distribution of a
fresh encryption of `m`, whatever the randomness `r₀` of the input. -/
theorem map_enc_add_smul_h [NeZero n] (m r₀ : ZMod n) :
    (PMF.uniformOfFintype (ZMod n)).map (fun r => P.enc m r₀ + r • P.h) =
      (PMF.uniformOfFintype (ZMod n)).map (P.enc m) := by
  relabel_uniform (r₀ + ·) with r
  simp only [enc, add_smul, add_assoc]

/-- A target encryption with uniform randomness shifted by a fixed amount is a fresh target
encryption. -/
private theorem map_encT_add [NeZero n] (m s : ZMod n) :
    (PMF.uniformOfFintype (ZMod n)).map (fun r => P.encT m (s + r)) =
      (PMF.uniformOfFintype (ZMod n)).map (P.encT m) := by
  relabel_uniform (s + ·)

/-- The homomorphic product of two ciphertexts with uniform fresh randomness is distributed as a
fresh target encryption of the product of the messages, whatever the randomness of the inputs. -/
theorem map_mul_enc_enc [NeZero n] (m₁ r₁ m₂ r₂ : ZMod n) :
    (PMF.uniformOfFintype (ZMod n)).map (P.mul (P.enc m₁ r₁) (P.enc m₂ r₂)) =
      (PMF.uniformOfFintype (ZMod n)).map (P.encT (m₁ * m₂)) := by
  rw [← P.map_encT_add (m₁ * m₂) (m₁ * r₂ + r₁ * m₂ + P.a * (P.q₂ : ZMod n) * r₁ * r₂)]
  exact congrArg (PMF.map · _) (funext fun r => P.mul_enc_enc m₁ r₁ m₂ r₂ r)

/-- A 2-DNF formula evaluated on encrypted bits with uniform fresh randomness is distributed as a
fresh target encryption of the number of satisfied clauses: the result reveals nothing else about
the formula, the assignment or the randomness of the inputs. -/
theorem map_evalDNF [NeZero n] (φ : List (Clause ι)) (x : ι → Bool) (ρ : ι → ZMod n) :
    (PMF.uniformOfFintype (ZMod n)).map
        (P.evalDNF φ fun i => P.enc ((x i).toNat : ZMod n) (ρ i)) =
      (PMF.uniformOfFintype (ZMod n)).map (P.encT (satisfiedCount φ x)) := by
  rw [← P.map_encT_add (satisfiedCount φ x) (φ.map fun cl => P.clauseRand cl x ρ).sum]
  exact congrArg (PMF.map · _) (funext fun r => P.evalDNF_enc φ x ρ r)

end Params

end Cslib.Crypto.BGN
