/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BulletproofIPA
public import CslibFrontier.Foundations.Algebra.GeometricTail
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Bulletproofs range proofs

The range proof of Bünz, Bootle, Boneh, Poelstra, Wuille, and Maxwell
[BunzBootleBonehPoelstraWuilleMaxwell2018] convinces a verifier that a Pedersen commitment
`V = v • g + γ • h` ([Pedersen1991]) hides a value `v < 2 ^ n`, here with `n = 2 ^ k` bits, over
any field `F` and `F`-module `G`. The prover commits to the bits `aL` of `v` and to `aR = aL - 1ⁿ`
(`A`) and to masking vectors (`S`). For challenges `y` and `z` it commits to the coefficients `t₁`,
`t₂` of `t(X) = ⟨l(X), r(X)⟩` (`T₁`, `T₂`), where `t₀ = z² v + δ(y, z)` exactly when the three
range equations hold. For a challenge `x` it reveals `t̂ = t(x)` with blinding openings and runs
the inner-product argument of `Cslib.Crypto.Protocols.BulletproofIPA` (which builds on
[BootleCerulliChaidosGrothPetit2016]), after a scaling challenge `w` that binds the base `u` to
`t̂`, to show that the committed `(l(x), r(x))` has inner product `t̂`.

The model is the interactive public-coin protocol with the verifier's challenges given as data.
Perfect completeness is proved as stated by the source (Corollary 2, §4.1–4.2), together with
exact-`PMF` distribution equality between honest proofs and the simulator's output under uniform
coins (omitting the probabilistic polynomial-time simulator efficiency bound of Definition 12,
since word-level encodings and running time are outside this algebraic model). For knowledge
soundness the module provides the algebraic extraction step only: from a tree of accepting
transcripts (`2 ^ k` challenges `y`, three `z` per `y`, three `x` per `(y, z)`, two `w` per leaf,
and a `4 ^ k`-leaf inner-product tree with four distinct-square challenges per node),
`Tree.extractIPA` computes an opening of `V` to a value in range, two distinct openings of `V`,
or a non-trivial relation among the vector generators. Producing such a tree by rewinding a prover
and the resulting witness-extended emulation under the discrete-logarithm assumption are tracked
in #13446; the Fiat–Shamir transform and running time are outside this model.

## Main definitions

* `IsBitDecomp`, `bits`: the three range equations and binary digits; the geometric vector `yⁿ`
  is the power vector `Cslib.powVec n y`.
* `delta`, `lVec`, `rVec`, `t0`, `t1`, `t2`: the verifier's offset `δ(y, z)` and the polynomials
  `l(X)`, `r(X)`, and `t(X)`.
* `Params`, `Coins`, `Challenges`, `Proof`, `prove`, `Verifies`: the protocol, with
  `Params.hPrime`, `Params.ipaGens`, `Params.pVec`, and `Params.PolyCheck` for the verifier.
* `SimCoins`, `simulate`, `realPMF`, `simPMF`: the simulator and the two proof distributions.
* `Leaf`, `Tree`, `Tree.Accepts`, `Params.OpensVec`, `IPALeaf`, `Params.IPALeafAccepts`,
  `ExtractResult`, `Tree.extract`, `Tree.extractIPA`: transcript trees and the extractors for vector
  parts in the clear and for inner-product leaves.

## Main results

* `exists_lt_two_pow_iff_isBitDecomp`, `val_lt_two_pow_iff_isBitDecomp`: a value is in range
  exactly when it has a bit decomposition.
* `t0_eq_of_isBitDecomp`: `t₀ = z² v + δ(y, z)` for a bit decomposition of `v`.
* `verifies_prove`: perfect completeness.
* `realPMF_eq_simPMF`: exact-`PMF` special honest-verifier zero-knowledge distribution equality
  when `c ↦ c • h` is a bijection `F ≃ G` (omitting Definition 12's PPT simulator efficiency
  bound).

## References

* [B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, *Bulletproofs: Short
  Proofs for Confidential Transactions and More*][BunzBootleBonehPoelstraWuilleMaxwell2018]
* [J. Bootle, A. Cerulli, P. Chaidos, J. Groth, and C. Petit, *Efficient Zero-Knowledge Arguments
  for Arithmetic Circuits in the Discrete Log Setting*][BootleCerulliChaidosGrothPetit2016]
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991]
-/

public section

namespace Cslib.Crypto.Protocols.BulletproofRange

open BulletproofIPA Matrix

section Encoding

variable {F : Type*} [Field F] {n : ℕ}

/-- Little-endian binary digits of `v` as field elements: entry `i` is `⌊v / 2 ^ i⌋ mod 2`. -/
@[expose] def bits (n v : ℕ) : Fin n → F := fun i => ((v / 2 ^ (i : ℕ) % 2 : ℕ) : F)

/-- The three range equations for a value `v`: `aL` is a vector of bits of `v` (`⟨aL, 2ⁿ⟩ = v` and
`aL ∘ aR = 0ⁿ` for the Hadamard product) and `aR = aL - 1ⁿ`. -/
structure IsBitDecomp (v : F) (aL aR : Fin n → F) : Prop where
  /-- `⟨aL, 2ⁿ⟩ = v`. -/
  dotProduct_eq : aL ⬝ᵥ powVec n 2 = v
  /-- `aL ∘ aR = 0ⁿ`. -/
  mul_eq_zero : aL * aR = 0
  /-- `aR = aL - 1ⁿ`. -/
  eq_sub_one : aR = aL - 1

private theorem sum_digits_mul_two_pow {n v : ℕ} (hv : v < 2 ^ n) :
    ∑ i : Fin n, v / 2 ^ (i : ℕ) % 2 * 2 ^ (i : ℕ) = v := by
  induction n generalizing v with
  | zero => simp_all
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hv2 : v / 2 < 2 ^ m := by
      rw [pow_succ] at hv
      omega
    have hstep : ∑ i : Fin m, v / 2 ^ (i.succ : ℕ) % 2 * 2 ^ (i.succ : ℕ) =
        2 * ∑ i : Fin m, v / 2 / 2 ^ (i : ℕ) % 2 * 2 ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hstep, ih hv2]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one]
    omega

private theorem sum_two_pow_lt (n : ℕ) : ∑ i : Fin n, 2 ^ (i : ℕ) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- The binary digits of `v < 2 ^ n` satisfy the three range equations. -/
theorem isBitDecomp_bits {v : ℕ} (hv : v < 2 ^ n) :
    IsBitDecomp (v : F) (bits n v) (bits n v - 1) where
  dotProduct_eq := by
    have h := congrArg (Nat.cast (R := F)) (sum_digits_mul_two_pow hv)
    push_cast at h
    simpa [dotProduct, bits, powVec] using h
  mul_eq_zero := by
    funext i
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ (i : ℕ)) with h | h <;> simp [bits, h]
  eq_sub_one := rfl

/-- The natural number whose little-endian binary digits are the nonzero pattern of `aL`. -/
@[expose] def natOfBits [DecidableEq F] (aL : Fin n → F) : ℕ :=
  ∑ i, (if aL i = 0 then 0 else 1) * 2 ^ (i : ℕ)

/-- If `(aL, aR)` is a bit decomposition of `v`, then `natOfBits aL < 2 ^ n` and casts to `v`. -/
theorem natOfBits_spec [DecidableEq F] {v : F} {aL aR : Fin n → F}
    (h : IsBitDecomp v aL aR) : natOfBits aL < 2 ^ n ∧ (natOfBits aL : F) = v := by
  have hbit (i : Fin n) : aL i = 0 ∨ aL i = 1 := by
    have h0 := congrFun h.mul_eq_zero i
    rw [h.eq_sub_one] at h0
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).imp id sub_eq_zero.mp
  refine ⟨lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) (sum_two_pow_lt n), ?_⟩
  · split_ifs <;> simp
  · rw [← h.dotProduct_eq, natOfBits]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hbit i with h | h <;> simp [h, powVec]

/-- A field element is the image of a natural number below `2 ^ n` exactly when it has a bit
decomposition satisfying the three range equations. -/
theorem exists_lt_two_pow_iff_isBitDecomp (v : F) :
    (∃ m : ℕ, m < 2 ^ n ∧ (m : F) = v) ↔ ∃ aL aR : Fin n → F, IsBitDecomp v aL aR := by
  classical
  refine ⟨fun ⟨m, hm, hv⟩ => hv ▸ ⟨_, _, isBitDecomp_bits hm⟩, ?_⟩
  rintro ⟨aL, aR, h⟩
  exact ⟨_, natOfBits_spec h⟩

/-- Over `ZMod p`, the canonical representative of `v` lies in `[0, 2 ^ n)` exactly when `v` has
a bit decomposition. No guard `2 ^ n ≤ p` is needed: when `2 ^ n ≥ p` both sides hold for every
`v`. -/
theorem val_lt_two_pow_iff_isBitDecomp {p : ℕ} [Fact p.Prime] (v : ZMod p) :
    v.val < 2 ^ n ↔ ∃ aL aR : Fin n → ZMod p, IsBitDecomp v aL aR := by
  rw [← exists_lt_two_pow_iff_isBitDecomp]
  refine ⟨fun hv => ⟨v.val, hv, ZMod.natCast_zmod_val v⟩, ?_⟩
  rintro ⟨m, hm, rfl⟩
  rw [ZMod.val_natCast]
  exact (Nat.mod_le m p).trans_lt hm

/-- The verifier's public offset `δ(y, z) = (z - z²) ⟨1ⁿ, yⁿ⟩ - z³ ⟨1ⁿ, 2ⁿ⟩`. -/
@[expose] def delta (n : ℕ) (y z : F) : F :=
  (z - z ^ 2) * ∑ i, powVec n y i - z ^ 3 * ∑ i, powVec n 2 i

/-- The left vector polynomial `l(x) = aL - z · 1ⁿ + x · sL`. -/
@[expose] def lVec (aL sL : Fin n → F) (z x : F) : Fin n → F := fun i => aL i - z + x * sL i

/-- The right vector polynomial `r(x) = yⁿ ∘ (aR + z · 1ⁿ + x · sR) + z² · 2ⁿ`. -/
@[expose] def rVec (aR sR : Fin n → F) (y z x : F) : Fin n → F :=
  fun i => y ^ (i : ℕ) * (aR i + z + x * sR i) + z ^ 2 * 2 ^ (i : ℕ)

/-- The constant coefficient `t₀` of `t(X) = ⟨l(X), r(X)⟩`. -/
@[expose] def t0 (aL aR : Fin n → F) (y z : F) : F := lVec aL 0 z 0 ⬝ᵥ rVec aR 0 y z 0

/-- The linear coefficient `t₁` of `t(X) = ⟨l(X), r(X)⟩`. -/
@[expose] def t1 (aL aR sL sR : Fin n → F) (y z : F) : F :=
  (fun i => aL i - z) ⬝ᵥ (fun i => y ^ (i : ℕ) * sR i) +
    sL ⬝ᵥ fun i => y ^ (i : ℕ) * (aR i + z) + z ^ 2 * 2 ^ (i : ℕ)

/-- The quadratic coefficient `t₂` of `t(X) = ⟨l(X), r(X)⟩`. -/
@[expose] def t2 (sL sR : Fin n → F) (y : F) : F := sL ⬝ᵥ fun i => y ^ (i : ℕ) * sR i

/-- `⟨l(x), r(x)⟩ = t₀ + t₁ x + t₂ x²`. -/
theorem lVec_dotProduct_rVec (aL aR sL sR : Fin n → F) (y z x : F) :
    lVec aL sL z x ⬝ᵥ rVec aR sR y z x =
      t0 aL aR y z + t1 aL aR sL sR y z * x + t2 sL sR y * x ^ 2 := by
  simp only [dotProduct, lVec, rVec, t0, t1, t2, Pi.zero_apply, mul_zero, add_zero,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem t0_sub_delta (aL aR : Fin n → F) (y z : F) :
    t0 aL aR y z - delta n y z =
      ∑ i : Fin n, y ^ (i : ℕ) * (aL i * aR i) +
        z * ∑ i : Fin n, y ^ (i : ℕ) * (aL i - 1 - aR i) +
        z ^ 2 * (aL ⬝ᵥ powVec n 2) := by
  simp only [t0, lVec, rVec, delta, dotProduct, powVec, Pi.zero_apply, mul_zero, add_zero,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- For a bit decomposition of `v`, the constant coefficient is `t₀ = z² v + δ(y, z)`. -/
theorem t0_eq_of_isBitDecomp {v : F} {aL aR : Fin n → F} (h : IsBitDecomp v aL aR) (y z : F) :
    t0 aL aR y z = z ^ 2 * v + delta n y z := by
  have hs := t0_sub_delta aL aR y z
  have hmul (i : Fin n) : aL i * aR i = 0 := congrFun h.mul_eq_zero i
  have hsub (i : Fin n) : aL i - 1 - aR i = 0 := by simp [h.eq_sub_one]
  simp only [hmul, hsub, mul_zero, Finset.sum_const_zero, zero_add, h.dotProduct_eq] at hs
  linear_combination hs

end Encoding

section Protocol

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}

/-- Public parameters of a range proof for `2 ^ k`-bit values. -/
structure Params (G : Type*) (k : ℕ) where
  /-- Value generator `g` of the Pedersen commitment `V = v • g + γ • h`. -/
  g : G
  /-- Blinding generator `h` of `V` and of the vector commitments `A` and `S`. -/
  h : G
  /-- Vector generators for the left bit vector `aL`. -/
  gVec : Fin (2 ^ k) → G
  /-- Vector generators for the right bit vector `aR`. -/
  hVec : Fin (2 ^ k) → G
  /-- Inner-product base `u` used by the inner-product argument. -/
  u : G

/-- The prover's random coins. -/
structure Coins (F : Type*) (k : ℕ) where
  /-- Blinding of the bit-vector commitment `A`. -/
  α : F
  /-- Blinding of the masking-vector commitment `S`. -/
  ρ : F
  /-- Left masking vector. -/
  sL : Fin (2 ^ k) → F
  /-- Right masking vector. -/
  sR : Fin (2 ^ k) → F
  /-- Blinding of `T₁`. -/
  τ₁ : F
  /-- Blinding of `T₂`. -/
  τ₂ : F

/-- The verifier's public challenges. -/
structure Challenges (F : Type*) [Monoid F] (k : ℕ) where
  /-- Challenge weighting the `2 ^ k` bit constraints. -/
  y : Fˣ
  /-- Challenge combining the three range equations. -/
  z : F
  /-- Evaluation point of the polynomial `t(X)`. -/
  x : Fˣ
  /-- Scaling challenge binding the inner-product base `u` to the claimed `t̂`. -/
  w : Fˣ
  /-- Halving challenges of the `k`-round inner-product argument. -/
  xs : Fin k → Fˣ

/-- A range proof: four group elements, three scalars, and a `k`-round inner-product proof. -/
@[ext] structure Proof (F G : Type*) (k : ℕ) where
  /-- Commitment to the bit vectors `(aL, aR)`. -/
  A : G
  /-- Commitment to the masking vectors `(sL, sR)`. -/
  S : G
  /-- Commitment to the coefficient `t₁`. -/
  T₁ : G
  /-- Commitment to the coefficient `t₂`. -/
  T₂ : G
  /-- Blinding opening `τₓ = τ₂ x² + τ₁ x + z² γ` of `t̂`. -/
  τx : F
  /-- Blinding opening `μ = α + ρ x` of the vector commitment. -/
  μ : F
  /-- Claimed evaluation `t̂ = ⟨l(x), r(x)⟩`. -/
  tHat : F
  /-- Inner-product proof that the committed `(l(x), r(x))` has inner product `t̂`. -/
  ipa : IPAProof F G k

/-- Rescaled right generators `h'ᵢ = y⁻ⁱ • hVecᵢ`. -/
@[expose] def Params.hPrime (pp : Params G k) (y : Fˣ) : Fin (2 ^ k) → G :=
  fun i => ((y⁻¹ : Fˣ).val ^ (i : ℕ)) • pp.hVec i

/-- Generators `(gVec, h', w • u)` of the inner-product argument. -/
@[expose] def Params.ipaGens (pp : Params G k) (y w : Fˣ) : IPAGens F G (2 ^ k) where
  g := pp.gVec
  h := pp.hPrime y
  u := w.val • pp.u

/-- The verifier's vector commitment
`P = A + x • S - ∑ z • gVecᵢ + ∑ (z yⁱ + z² 2ⁱ) • h'ᵢ - μ • h` to `(l(x), r(x))`. -/
@[expose] def Params.pVec (pp : Params G k) (A S : G) (μ : F) (y : Fˣ) (z x : F) : G :=
  A + x • S - ∑ i, z • pp.gVec i +
    ∑ i : Fin (2 ^ k), (z * y.val ^ (i : ℕ) + z ^ 2 * 2 ^ (i : ℕ)) • pp.hPrime y i - μ • pp.h

/-- The verifier's polynomial-commitment check
`t̂ • g + τₓ • h = z² • V + δ(y, z) • g + x • T₁ + x² • T₂`. -/
@[expose] def Params.PolyCheck (pp : Params G k) (V : G) (y z x : F) (T₁ T₂ : G) (τx tHat : F) :
    Prop :=
  tHat • pp.g + τx • pp.h = z ^ 2 • V + delta (2 ^ k) y z • pp.g + x • T₁ + x ^ 2 • T₂

/-- The honest prover on witness `(v, γ)` for `V = v • g + γ • h`: it commits to the bits
`aL = bits v` and `aR = aL - 1ⁿ`, then answers the challenges and runs the inner-product prover on
`(l(x), r(x))`. -/
@[expose] def prove (pp : Params G k) (v : ℕ) (γ : F) (c : Coins F k) (ch : Challenges F k) :
    Proof F G k :=
  let aL : Fin (2 ^ k) → F := bits (2 ^ k) v
  let aR := aL - 1
  let l := lVec aL c.sL ch.z ch.x
  let r := rVec aR c.sR ch.y ch.z ch.x
  { A := ∑ i, aL i • pp.gVec i + ∑ i, aR i • pp.hVec i + c.α • pp.h
    S := ∑ i, c.sL i • pp.gVec i + ∑ i, c.sR i • pp.hVec i + c.ρ • pp.h
    T₁ := t1 aL aR c.sL c.sR ch.y ch.z • pp.g + c.τ₁ • pp.h
    T₂ := t2 c.sL c.sR ch.y • pp.g + c.τ₂ • pp.h
    τx := c.τ₂ * (ch.x : F) ^ 2 + c.τ₁ * ch.x + ch.z ^ 2 * γ
    μ := c.α + c.ρ * ch.x
    tHat := l ⬝ᵥ r
    ipa := ipaProve (pp.ipaGens ch.y ch.w) ⟨l, r⟩ ch.xs }

/-- The verifier accepts proof `pf` for commitment `V`: the polynomial-commitment check holds and
the inner-product proof verifies for target `P + (w t̂) • u` under `(gVec, h', w • u)`. -/
@[expose] def Verifies (pp : Params G k) (V : G) (ch : Challenges F k) (pf : Proof F G k) :
    Prop :=
  pp.PolyCheck V (ch.y : F) ch.z (ch.x : F) pf.T₁ pf.T₂ pf.τx pf.tHat ∧
    IPAVerifies (pp.ipaGens ch.y ch.w)
      (pp.pVec pf.A pf.S pf.μ ch.y ch.z ch.x + ((ch.w : F) * pf.tHat) • pp.u) ch.xs pf.ipa

private theorem sum_hPrime (pp : Params G k) (y : Fˣ) (c : Fin (2 ^ k) → F) :
    ∑ i, c i • pp.hPrime y i = ∑ i, (c i * (y⁻¹ : Fˣ).val ^ (i : ℕ)) • pp.hVec i := by
  simp only [Params.hPrime, smul_smul]

private theorem inv_pow_mul_pow (y : Fˣ) (i : ℕ) : (y⁻¹ : Fˣ).val ^ i * y.val ^ i = 1 := by
  rw [← mul_pow, Units.inv_mul, one_pow]

/-- For openings `A` of `(aL, aR)` and `S` of `(sL, sR)`, the verifier's `P` at blinding
`α + ρ x` is the vector commitment to `(l(x), r(x))` under `(gVec, h')`. -/
theorem pVec_eq_of_openings (pp : Params G k) (aL aR sL sR : Fin (2 ^ k) → F) (α ρ : F)
    (y : Fˣ) (z x : F) :
    pp.pVec (∑ i, aL i • pp.gVec i + ∑ i, aR i • pp.hVec i + α • pp.h)
        (∑ i, sL i • pp.gVec i + ∑ i, sR i • pp.hVec i + ρ • pp.h) (α + ρ * x) y z x =
      ∑ i, lVec aL sL z x i • pp.gVec i + ∑ i, rVec aR sR y z x i • pp.hPrime y i := by
  have hl : lVec aL sL z x = aL + x • sL - fun _ => z := by
    funext i
    simp only [lVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hr : (fun i : Fin (2 ^ k) => rVec aR sR y z x i * (y⁻¹ : Fˣ).val ^ (i : ℕ)) =
      aR + x • sR + fun i : Fin (2 ^ k) => (z * y.val ^ (i : ℕ) + z ^ 2 * 2 ^ (i : ℕ)) *
        (y⁻¹ : Fˣ).val ^ (i : ℕ) := by
    funext i
    simp only [rVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (aR i + x * sR i) * inv_pow_mul_pow y i
  simp only [Params.pVec, sum_hPrime]
  simp only [← Fintype.linearCombination_apply, hl, hr, map_add, map_sub, map_smul]
  module

private theorem ipaCommit_ipaGens (pp : Params G k) (y w : Fˣ) (l r : Fin (2 ^ k) → F) :
    ipaCommit (pp.ipaGens y w) ⟨l, r⟩ =
      ∑ i, l i • pp.gVec i + ∑ i, r i • pp.hPrime y i + ((w : F) * (l ⬝ᵥ r)) • pp.u := by
  simp only [ipaCommit, Params.ipaGens, smul_smul, mul_comm (w : F)]

/-- **Completeness**: for every value `v < 2 ^ (2 ^ k)`, blinding `γ`, prover coins `c`, and
challenges `ch`, the verifier accepts the honest proof for `V = v • g + γ • h`. -/
theorem verifies_prove (pp : Params G k) {v : ℕ} (hv : v < 2 ^ 2 ^ k) (γ : F) (c : Coins F k)
    (ch : Challenges F k) :
    Verifies pp ((v : F) • pp.g + γ • pp.h) ch (prove pp v γ c ch) := by
  refine ⟨?_, ?_⟩
  · simp only [Params.PolyCheck, prove]
    rw [lVec_dotProduct_rVec, t0_eq_of_isBitDecomp (isBitDecomp_bits hv)]
    module
  · simp only [prove]
    rw [pVec_eq_of_openings, ← ipaCommit_ipaGens]
    exact ipaVerifies_ipaProve _ _ _

end Protocol

section ZeroKnowledge

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}

/-- The simulator's coins. -/
structure SimCoins (F : Type*) (k : ℕ) where
  /-- Simulated blinding opening `τₓ`. -/
  τx : F
  /-- Simulated blinding opening `μ`. -/
  μ : F
  /-- Simulated left vector `l`. -/
  l : Fin (2 ^ k) → F
  /-- Simulated right vector `r`. -/
  r : Fin (2 ^ k) → F
  /-- Discrete logarithm of `S` to the base `h`. -/
  sExp : F
  /-- Discrete logarithm of `T₂` to the base `h`. -/
  t2Exp : F

/-- The special honest-verifier zero-knowledge simulator: given only the commitment `V`, the
challenges `ch`, and uniform coins, it samples `S`, `T₂`, `τₓ`, `μ`, `l`, `r`, solves the two
verifier equations for `A` and `T₁`, and runs the honest inner-product prover on `(l, r)`. -/
@[expose] def simulate (pp : Params G k) (V : G) (ch : Challenges F k) (c : SimCoins F k) :
    Proof F G k :=
  let tHat := c.l ⬝ᵥ c.r
  { A := ∑ i, c.l i • pp.gVec i + ∑ i, c.r i • pp.hPrime ch.y i + c.μ • pp.h -
      (ch.x : F) • (c.sExp • pp.h) + ∑ i, ch.z • pp.gVec i -
      ∑ i : Fin (2 ^ k), (ch.z * ch.y.val ^ (i : ℕ) + ch.z ^ 2 * 2 ^ (i : ℕ)) • pp.hPrime ch.y i
    S := c.sExp • pp.h
    T₁ := (ch.x⁻¹ : Fˣ).val • (tHat • pp.g + c.τx • pp.h - ch.z ^ 2 • V -
      delta (2 ^ k) (ch.y : F) ch.z • pp.g - (ch.x : F) ^ 2 • (c.t2Exp • pp.h))
    T₂ := c.t2Exp • pp.h
    τx := c.τx
    μ := c.μ
    tHat := tHat
    ipa := ipaProve (pp.ipaGens ch.y ch.w) ⟨c.l, c.r⟩ ch.xs }

instance [Fintype F] : Fintype (Coins F k) :=
  Fintype.ofEquiv (F × F × (Fin (2 ^ k) → F) × (Fin (2 ^ k) → F) × F × F)
    { toFun := fun ⟨α, ρ, sL, sR, τ₁, τ₂⟩ => ⟨α, ρ, sL, sR, τ₁, τ₂⟩
      invFun := fun c => (c.α, c.ρ, c.sL, c.sR, c.τ₁, c.τ₂)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun _ => rfl }

instance [Fintype F] : Fintype (SimCoins F k) :=
  Fintype.ofEquiv (F × F × (Fin (2 ^ k) → F) × (Fin (2 ^ k) → F) × F × F)
    { toFun := fun ⟨τx, μ, l, r, sExp, t2Exp⟩ => ⟨τx, μ, l, r, sExp, t2Exp⟩
      invFun := fun c => (c.τx, c.μ, c.l, c.r, c.sExp, c.t2Exp)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun _ => rfl }

instance : Nonempty (Coins F k) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

instance : Nonempty (SimCoins F k) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Distribution of honest proofs on witness `(v, γ)` under uniform prover coins. -/
@[expose] noncomputable def realPMF [Fintype F] (pp : Params G k) (v : ℕ) (γ : F)
    (ch : Challenges F k) : PMF (Proof F G k) :=
  (Cslib.Probability.PMF.uniformOfFintype (Coins F k)).map fun c => prove pp v γ c ch

/-- Distribution of simulated proofs for commitment `V` under uniform simulator coins. -/
@[expose] noncomputable def simPMF [Fintype F] (pp : Params G k) (V : G)
    (ch : Challenges F k) : PMF (Proof F G k) :=
  (Cslib.Probability.PMF.uniformOfFintype (SimCoins F k)).map (simulate pp V ch)

/-- Mask removal `sL = x⁻¹ (l - (aL - z 1ⁿ))`, inverse to `sL ↦ lVec aL sL z x`. -/
private def unmaskL (aL : Fin (2 ^ k) → F) (ch : Challenges F k) (l : Fin (2 ^ k) → F) :
    Fin (2 ^ k) → F :=
  fun i => (ch.x⁻¹ : Fˣ).val * (l i - (aL i - ch.z))

/-- Mask removal `sR = x⁻¹ (y⁻ⁿ ∘ (r - z² 2ⁿ) - (aR + z 1ⁿ))`, inverse to
`sR ↦ rVec aR sR y z x`. -/
private def unmaskR (aR : Fin (2 ^ k) → F) (ch : Challenges F k) (r : Fin (2 ^ k) → F) :
    Fin (2 ^ k) → F :=
  fun i => (ch.x⁻¹ : Fˣ).val *
    ((ch.y⁻¹ : Fˣ).val ^ (i : ℕ) * (r i - ch.z ^ 2 * 2 ^ (i : ℕ)) - (aR i + ch.z))

private theorem unmaskL_lVec (aL sL : Fin (2 ^ k) → F) (ch : Challenges F k) :
    unmaskL aL ch (lVec aL sL ch.z ch.x) = sL := by
  funext i
  simp only [unmaskL, lVec]
  linear_combination sL i * Units.mul_inv ch.x

private theorem lVec_unmaskL (aL l : Fin (2 ^ k) → F) (ch : Challenges F k) :
    lVec aL (unmaskL aL ch l) ch.z ch.x = l := by
  funext i
  simp only [unmaskL, lVec]
  linear_combination (l i - (aL i - ch.z)) * Units.mul_inv ch.x

private theorem unmaskR_rVec (aR sR : Fin (2 ^ k) → F) (ch : Challenges F k) :
    unmaskR aR ch (rVec aR sR ch.y ch.z ch.x) = sR := by
  funext i
  simp only [unmaskR, rVec]
  linear_combination (ch.x⁻¹ : Fˣ).val * (aR i + ch.z + ch.x * sR i) * inv_pow_mul_pow ch.y i +
    sR i * Units.mul_inv ch.x

private theorem rVec_unmaskR (aR r : Fin (2 ^ k) → F) (ch : Challenges F k) :
    rVec aR (unmaskR aR ch r) ch.y ch.z ch.x = r := by
  funext i
  simp only [unmaskR, rVec]
  have hy := inv_pow_mul_pow ch.y i
  linear_combination ch.y.val ^ (i : ℕ) * ((ch.y⁻¹ : Fˣ).val ^ (i : ℕ) *
      (r i - ch.z ^ 2 * 2 ^ (i : ℕ)) - (aR i + ch.z)) * Units.mul_inv ch.x +
    (r i - ch.z ^ 2 * 2 ^ (i : ℕ)) * hy

/-- The coin map sending honest prover coins to the simulator coins producing the same proof;
`log` is a discrete logarithm to the base `h`. -/
private def toSim (pp : Params G k) (log : G → F) (aL aR : Fin (2 ^ k) → F) (γ : F)
    (ch : Challenges F k) (c : Coins F k) : SimCoins F k where
  τx := c.τ₂ * (ch.x : F) ^ 2 + c.τ₁ * ch.x + ch.z ^ 2 * γ
  μ := c.α + c.ρ * ch.x
  l := lVec aL c.sL ch.z ch.x
  r := rVec aR c.sR ch.y ch.z ch.x
  sExp := log (∑ i, c.sL i • pp.gVec i + ∑ i, c.sR i • pp.hVec i) + c.ρ
  t2Exp := log (t2 c.sL c.sR ch.y • pp.g) + c.τ₂

/-- Inverse of `toSim`. -/
private def ofSim (pp : Params G k) (log : G → F) (aL aR : Fin (2 ^ k) → F) (γ : F)
    (ch : Challenges F k) (s : SimCoins F k) : Coins F k :=
  let sL := unmaskL aL ch s.l
  let sR := unmaskR aR ch s.r
  let ρ := s.sExp - log (∑ i, sL i • pp.gVec i + ∑ i, sR i • pp.hVec i)
  let τ₂ := s.t2Exp - log (t2 sL sR ch.y • pp.g)
  { α := s.μ - ρ * ch.x
    ρ := ρ
    sL := sL
    sR := sR
    τ₁ := (ch.x⁻¹ : Fˣ).val * (s.τx - τ₂ * (ch.x : F) ^ 2 - ch.z ^ 2 * γ)
    τ₂ := τ₂ }

private theorem ofSim_toSim (pp : Params G k) (log : G → F) (aL aR : Fin (2 ^ k) → F) (γ : F)
    (ch : Challenges F k) (c : Coins F k) :
    ofSim pp log aL aR γ ch (toSim pp log aL aR γ ch c) = c := by
  obtain ⟨α, ρ, sL, sR, τ₁, τ₂⟩ := c
  simp only [ofSim, toSim, unmaskL_lVec, unmaskR_rVec, add_sub_cancel_left]
  congr 1
  · ring
  · linear_combination τ₁ * Units.mul_inv ch.x

private theorem toSim_ofSim (pp : Params G k) (log : G → F) (aL aR : Fin (2 ^ k) → F) (γ : F)
    (ch : Challenges F k) (s : SimCoins F k) :
    toSim pp log aL aR γ ch (ofSim pp log aL aR γ ch s) = s := by
  obtain ⟨τx, μ, l, r, sExp, t2Exp⟩ := s
  simp only [ofSim, toSim, lVec_unmaskL, rVec_unmaskR]
  congr 1
  · simp only [Units.val_inv_eq_inv_val]
    field_simp [ch.x.ne_zero]
    ring
  all_goals ring

private theorem prove_eq_simulate (pp : Params G k) (log : G → F)
    (hlog : ∀ X, log X • pp.h = X) {v : ℕ} (hv : v < 2 ^ 2 ^ k) (γ : F) (ch : Challenges F k)
    (c : Coins F k) :
    prove pp v γ c ch = simulate pp ((v : F) • pp.g + γ • pp.h) ch
      (toSim pp log (bits (2 ^ k) v) (bits (2 ^ k) v - 1) γ ch c) := by
  have hpoly := (verifies_prove pp hv γ c ch).1
  have hP := pVec_eq_of_openings pp (bits (2 ^ k) v) (bits (2 ^ k) v - 1) c.sL c.sR c.α c.ρ
    ch.y ch.z ch.x
  simp only [Params.PolyCheck, prove] at hpoly
  simp only [Params.pVec] at hP
  have hS (X : G) (ρ : F) : (log X + ρ) • pp.h = X + ρ • pp.h := by rw [add_smul, hlog]
  refine Proof.ext ?_ ?_ ?_ ?_ rfl rfl rfl rfl
  · simp only [prove, simulate, toSim, hS]
    rw [← hP]
    module
  · simp only [prove, simulate, toSim, hS]
  · simp only [prove, simulate, toSim, hS]
    rw [hpoly, show ∀ a b T c : G, a + b + (ch.x : F) • T + c - a - b - c = (ch.x : F) • T from
      fun _ _ _ _ => by abel, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  · simp only [prove, simulate, toSim, hS]

/-- **Perfect special honest-verifier zero knowledge**: when `c ↦ c • h` is a bijection `F ≃ G`
(for example `h ≠ 0` in a group of prime order `|F|`), for every value `v < 2 ^ (2 ^ k)`,
blinding `γ`, and challenges `ch`, the honest proof distribution under uniform prover coins equals
the simulator's distribution, which depends only on `V = v • g + γ • h` and `ch`. -/
theorem realPMF_eq_simPMF [Fintype F] (pp : Params G k)
    (hgen : Function.Bijective fun c : F => c • pp.h) {v : ℕ} (hv : v < 2 ^ 2 ^ k) (γ : F)
    (ch : Challenges F k) :
    realPMF pp v γ ch = simPMF pp ((v : F) • pp.g + γ • pp.h) ch := by
  let log : G ≃ F := (Equiv.ofBijective _ hgen).symm
  have hlog (X : G) : log X • pp.h = X := (Equiv.ofBijective _ hgen).apply_symm_apply X
  let aL : Fin (2 ^ k) → F := bits (2 ^ k) v
  let e : Coins F k ≃ SimCoins F k :=
    ⟨toSim pp log aL (aL - 1) γ ch, ofSim pp log aL (aL - 1) γ ch,
      ofSim_toSim pp log aL (aL - 1) γ ch, toSim_ofSim pp log aL (aL - 1) γ ch⟩
  rw [realPMF, simPMF]
  relabel_uniform e with c
  exact prove_eq_simulate pp log hlog hv γ ch c

end ZeroKnowledge

section Extraction

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}

/-- A leaf of a range-proof transcript tree: the prover's final scalars and a vector part. -/
structure Leaf (F L : Type*) where
  /-- Blinding opening `τₓ`. -/
  τx : F
  /-- Blinding opening `μ`. -/
  μ : F
  /-- Claimed evaluation `t̂`. -/
  tHat : F
  /-- Vector part: `(l, r)` in the clear, or inner-product transcripts. -/
  vec : L

/-- A tree of range-proof transcripts sharing the first message `(A, S)`: `2 ^ k` pairwise distinct
challenges `y`; for each, three pairwise distinct nonzero challenges `z`, each with a second
message `(T₁, T₂)`; for each `(y, z)`, three pairwise distinct challenges `x`, each with a leaf. -/
structure Tree (F G : Type*) [Field F] (k : ℕ) (L : Type*) where
  /-- Commitment to the bit vectors. -/
  A : G
  /-- Commitment to the masking vectors. -/
  S : G
  /-- Challenges `y`. -/
  y : Fin (2 ^ k) → Fˣ
  /-- The challenges `y` are pairwise distinct. -/
  y_injective : Function.Injective y
  /-- Challenges `z` below each `y`. -/
  z : Fin (2 ^ k) → Fin 3 → Fˣ
  /-- The challenges `z` below each `y` are pairwise distinct. -/
  z_injective (j : Fin (2 ^ k)) : Function.Injective (z j)
  /-- Commitment `T₁` answering `(y, z)`. -/
  T₁ : Fin (2 ^ k) → Fin 3 → G
  /-- Commitment `T₂` answering `(y, z)`. -/
  T₂ : Fin (2 ^ k) → Fin 3 → G
  /-- Challenges `x` below each `(y, z)`. -/
  x : Fin (2 ^ k) → Fin 3 → Fin 3 → F
  /-- The challenges `x` below each `(y, z)` are pairwise distinct. -/
  x_injective (j : Fin (2 ^ k)) (m : Fin 3) : Function.Injective (x j m)
  /-- Leaf answering `(y, z, x)`. -/
  leaf : Fin (2 ^ k) → Fin 3 → Fin 3 → Leaf F L

/-- Every transcript of the tree passes the polynomial-commitment check, and its vector part
passes `VecOK P y t̂` for the verifier's vector commitment `P`. -/
@[expose] def Tree.Accepts {L : Type*} (t : Tree F G k L) (pp : Params G k) (V : G)
    (VecOK : G → Fˣ → F → L → Prop) : Prop :=
  ∀ j m s, pp.PolyCheck V (t.y j : F) (t.z j m : F) (t.x j m s) (t.T₁ j m) (t.T₂ j m)
      (t.leaf j m s).τx (t.leaf j m s).tHat ∧
    VecOK (pp.pVec t.A t.S (t.leaf j m s).μ (t.y j) (t.z j m : F) (t.x j m s)) (t.y j)
      (t.leaf j m s).tHat (t.leaf j m s).vec

/-- A vector part sent in the clear: `(l, r)` with `⟨l, r⟩ = t̂` and
`∑ lᵢ • gVecᵢ + ∑ rᵢ • h'ᵢ = P`. -/
@[expose] def Params.OpensVec (pp : Params G k) (P : G) (y : Fˣ) (tHat : F)
    (w : IPAWitness F (2 ^ k)) : Prop :=
  w.a ⬝ᵥ w.b = tHat ∧ ∑ i, w.a i • pp.gVec i + ∑ i, w.b i • pp.hPrime y i = P

/-- A vector part proved by inner-product arguments: two distinct scaling challenges `w`, each
with a `4 ^ k`-leaf inner-product transcript tree. -/
structure IPALeaf (F G : Type*) [Field F] (k : ℕ) where
  /-- Scaling challenges. -/
  w : Fin 2 → Fˣ
  /-- The two scaling challenges differ. -/
  w_ne : w 0 ≠ w 1
  /-- Inner-product transcript tree answering each scaling challenge. -/
  tree : Fin 2 → IPATree F G k

/-- Both inner-product trees accept their target `P + (w t̂) • u` under `(gVec, h', w • u)`. -/
@[expose] def Params.IPALeafAccepts (pp : Params G k) (P : G) (y : Fˣ) (tHat : F)
    (lf : IPALeaf F G k) : Prop :=
  ∀ b, (lf.tree b).Accepts (pp.ipaGens y (lf.w b)) (P + ((lf.w b : F) * tHat) • pp.u)

/-- The result of extracting from an accepting range-proof transcript tree: an opening of `V` to a
value in range, two distinct openings of `V`, or an explicit non-trivial relation among the vector
generators. -/
inductive ExtractResult (F : Type*) {G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    (pp : Params G k) (V : G) : Type _ where
  /-- An opening of `V` to a value `v < 2 ^ (2 ^ k)`. -/
  | opening (v : ℕ) (γ : F) (hv : v < 2 ^ 2 ^ k) (hV : V = (v : F) • pp.g + γ • pp.h)
  /-- Two distinct openings of `V`, i.e. a non-trivial relation between `g` and `h`. -/
  | collision (v₀ γ₀ v₁ γ₁ : F) (hne : (v₀, γ₀) ≠ (v₁, γ₁)) (h₀ : V = v₀ • pp.g + γ₀ • pp.h)
      (h₁ : V = v₁ • pp.g + γ₁ • pp.h)
  /-- A non-trivial relation among `(gVec, hVec, h)`. -/
  | blindRelation (rel : DLRelation (⟨pp.gVec, pp.hVec, pp.h⟩ : IPAGens F G (2 ^ k)))
  /-- A non-trivial relation among `(gVec, hVec, u)`. -/
  | baseRelation (rel : DLRelation (⟨pp.gVec, pp.hVec, pp.u⟩ : IPAGens F G (2 ^ k)))

/-- Find an element in a list covering `ι` satisfying `p`, or prove none exists. -/
private def findWitness {ι : Type*} (xs : List ι) (hmem : ∀ i, i ∈ xs) (p : ι → Bool) :
    PSum {i // p i = true} (∀ i, p i = false) :=
  match h : xs.find? p with
  | some i => .inl ⟨i, List.find?_some h⟩
  | none => .inr fun i =>
    Bool.eq_false_iff.mpr (List.find?_eq_none.mp h i (hmem i))

/-- All pairs in `Fin a × Fin b`. -/
private def finPairs (a b : ℕ) : List (Fin a × Fin b) :=
  (List.finRange a).flatMap fun i => (List.finRange b).map (i, ·)

private theorem mem_finPairs {a b : ℕ} (x : Fin a × Fin b) : x ∈ finPairs a b := by
  rcases x with ⟨i, j⟩
  simp [finPairs]

/-- All triples in `Fin a × Fin b × Fin c`. -/
private def finTriples (a b c : ℕ) : List (Fin a × Fin b × Fin c) :=
  (List.finRange a).flatMap fun i => (finPairs b c).map (i, ·)

private theorem mem_finTriples {a b c : ℕ} (x : Fin a × Fin b × Fin c) : x ∈ finTriples a b c := by
  rcases x with ⟨i, y⟩
  simp [finTriples, mem_finPairs]

/-- A vanishing combination with a nonzero coefficient is a relation. -/
private def relOfNe {n : ℕ} {gens : IPAGens F G n} (d : IPABasisDecomp F n)
    (hne : d ≠ ⟨0, 0, 0⟩) (h : ipaBasisCommit gens d = 0) : DLRelation gens where
  coeffs := d
  nontrivial := by
    by_contra hc
    simp only [not_or, not_exists, not_not] at hc
    exact hne (IPABasisDecomp.ext (funext hc.1) (funext hc.2.1) hc.2.2)
  sum_eq_zero := h

/-- Openings `(aL, aR, α)` of `A` and `(sL, sR, ρ)` of `S`. -/
structure ASOpening (F : Type*) (k : ℕ) where
  /-- Left bit vector `aL`. -/
  aL : Fin (2 ^ k) → F
  /-- Right bit vector `aR`. -/
  aR : Fin (2 ^ k) → F
  /-- Left masking vector `sL`. -/
  sL : Fin (2 ^ k) → F
  /-- Right masking vector `sR`. -/
  sR : Fin (2 ^ k) → F
  /-- Blinding scalar `α` of `A`. -/
  α : F
  /-- Blinding scalar `ρ` of `S`. -/
  ρ : F

/-- The commitment `∑ aLᵢ • gVecᵢ + ∑ aRᵢ • hVecᵢ + α • h` opened by `o`. -/
private def ASOpening.commitA (o : ASOpening F k) (pp : Params G k) : G :=
  ∑ i, o.aL i • pp.gVec i + ∑ i, o.aR i • pp.hVec i + o.α • pp.h

/-- The commitment `∑ sLᵢ • gVecᵢ + ∑ sRᵢ • hVecᵢ + ρ • h` opened by `o`. -/
private def ASOpening.commitS (o : ASOpening F k) (pp : Params G k) : G :=
  ∑ i, o.sL i • pp.gVec i + ∑ i, o.sR i • pp.hVec i + o.ρ • pp.h

/-- Openings of `A` and `S` solved from two vector openings at distinct `x₀ ≠ x₁`. -/
@[expose] def openingOfTwo (y : Fˣ) (z x₀ x₁ μ₀ μ₁ : F) (w₀ w₁ : IPAWitness F (2 ^ k)) :
    ASOpening F k :=
  let d := (x₁ - x₀)⁻¹
  let r₀ : Fin (2 ^ k) → F := fun i => w₀.b i * (y⁻¹ : Fˣ).val ^ (i : ℕ)
  let r₁ : Fin (2 ^ k) → F := fun i => w₁.b i * (y⁻¹ : Fˣ).val ^ (i : ℕ)
  let c : Fin (2 ^ k) → F := fun i =>
    (z * y.val ^ (i : ℕ) + z ^ 2 * 2 ^ (i : ℕ)) * (y⁻¹ : Fˣ).val ^ (i : ℕ)
  { aL := w₀.a + (fun _ => z) - x₀ • d • (w₁.a - w₀.a)
    aR := r₀ - c - x₀ • d • (r₁ - r₀)
    sL := d • (w₁.a - w₀.a)
    sR := d • (r₁ - r₀)
    α := μ₀ - x₀ * (d * (μ₁ - μ₀))
    ρ := d * (μ₁ - μ₀) }

private theorem openingOfTwo_spec (pp : Params G k) {A S : G} {y : Fˣ} {z x₀ x₁ μ₀ μ₁ : F}
    (hx : x₀ ≠ x₁) {w₀ w₁ : IPAWitness F (2 ^ k)}
    (h₀ : ∑ i, w₀.a i • pp.gVec i + ∑ i, w₀.b i • pp.hPrime y i = pp.pVec A S μ₀ y z x₀)
    (h₁ : ∑ i, w₁.a i • pp.gVec i + ∑ i, w₁.b i • pp.hPrime y i = pp.pVec A S μ₁ y z x₁) :
    A = (openingOfTwo y z x₀ x₁ μ₀ μ₁ w₀ w₁).commitA pp ∧
      S = (openingOfTwo y z x₀ x₁ μ₀ μ₁ w₀ w₁).commitS pp := by
  have hd : (x₁ - x₀)⁻¹ * (x₁ - x₀) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hx.symm)
  simp only [Params.pVec, sum_hPrime] at h₀ h₁
  simp only [openingOfTwo, ASOpening.commitA, ASOpening.commitS,
    ← Fintype.linearCombination_apply] at h₀ h₁ ⊢
  set d := (x₁ - x₀)⁻¹
  set r₀ : Fin (2 ^ k) → F := fun i => w₀.b i * (y⁻¹ : Fˣ).val ^ (i : ℕ)
  set r₁ : Fin (2 ^ k) → F := fun i => w₁.b i * (y⁻¹ : Fˣ).val ^ (i : ℕ)
  set c : Fin (2 ^ k) → F := fun i =>
    (z * y.val ^ (i : ℕ) + z ^ 2 * 2 ^ (i : ℕ)) * (y⁻¹ : Fˣ).val ^ (i : ℕ)
  set Z : Fin (2 ^ k) → F := fun _ => z
  have hS : S = Fintype.linearCombination F pp.gVec (d • (w₁.a - w₀.a)) +
      Fintype.linearCombination F pp.hVec (d • (r₁ - r₀)) + (d * (μ₁ - μ₀)) • pp.h := by
    simp only [map_smul, map_sub]
    linear_combination (norm := module) (-d) • (h₁ - h₀) - hd • S
  refine ⟨?_, hS⟩
  simp only [map_add, map_sub, map_smul] at hS ⊢
  linear_combination (norm := module) -h₀ - x₀ • hS

private theorem pVec_eq_add_smul (pp : Params G k) (A S : G) (μ μ' : F) (y : Fˣ) (z x : F) :
    pp.pVec A S μ y z x = pp.pVec A S μ' y z x + (μ' - μ) • pp.h := by
  simp only [Params.pVec]
  module

/-- The difference between a vector opening `(w, μ)` of the verifier's `P` and the honest
`(l(x), r(x), α + ρ x)` determined by openings of `A` and `S`, as coefficients on
`(gVec, hVec, h)`. -/
@[expose] def disc (o : ASOpening F k) (y : Fˣ) (z x μ : F) (w : IPAWitness F (2 ^ k)) :
    IPABasisDecomp F (2 ^ k) :=
  ⟨w.a - lVec o.aL o.sL z x,
    (fun i => w.b i * (y⁻¹ : Fˣ).val ^ (i : ℕ)) -
      fun i => rVec o.aR o.sR y z x i * (y⁻¹ : Fˣ).val ^ (i : ℕ),
    μ - (o.α + o.ρ * x)⟩

private theorem ipaBasisCommit_disc (pp : Params G k) (o : ASOpening F k) {y : Fˣ} {z x μ : F}
    {w : IPAWitness F (2 ^ k)}
    (h : ∑ i, w.a i • pp.gVec i + ∑ i, w.b i • pp.hPrime y i =
      pp.pVec (o.commitA pp) (o.commitS pp) μ y z x) :
    ipaBasisCommit (⟨pp.gVec, pp.hVec, pp.h⟩ : IPAGens F G (2 ^ k)) (disc o y z x μ w) = 0 := by
  rw [pVec_eq_add_smul _ _ _ μ (o.α + o.ρ * x), ASOpening.commitA, ASOpening.commitS,
    pVec_eq_of_openings] at h
  simp only [ipaBasisCommit, disc, sum_hPrime] at h ⊢
  simp only [← Fintype.linearCombination_apply, map_sub] at h ⊢
  linear_combination (norm := module) h

private theorem eq_of_disc_eq_zero {o : ASOpening F k} {y : Fˣ} {z x μ : F}
    {w : IPAWitness F (2 ^ k)} (h : disc o y z x μ w = ⟨0, 0, 0⟩) :
    w.a = lVec o.aL o.sL z x ∧ w.b = rVec o.aR o.sR y z x := by
  simp only [disc, IPABasisDecomp.mk.injEq] at h
  obtain ⟨ha, hb, -⟩ := h
  refine ⟨sub_eq_zero.mp ha, funext fun i => ?_⟩
  have hi := congrFun hb i
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
  exact mul_right_cancel₀ (pow_ne_zero _ (y⁻¹).ne_zero) hi

/-- Lagrange weights extracting the constant coefficient of a quadratic from three values. -/
@[expose] def lagrange (x : Fin 3 → F) : Fin 3 → F :=
  ![x 1 * x 2 / ((x 0 - x 1) * (x 0 - x 2)), x 0 * x 2 / ((x 1 - x 0) * (x 1 - x 2)),
    x 0 * x 1 / ((x 2 - x 0) * (x 2 - x 1))]

/-- Standard Lagrange interpolation identities at three distinct nodes. -/
theorem lagrange_sums {x : Fin 3 → F} (hx : Function.Injective x) :
    lagrange x 0 + lagrange x 1 + lagrange x 2 = 1 ∧
      lagrange x 0 * x 0 + lagrange x 1 * x 1 + lagrange x 2 * x 2 = 0 ∧
      lagrange x 0 * x 0 ^ 2 + lagrange x 1 * x 1 ^ 2 + lagrange x 2 * x 2 ^ 2 = 0 := by
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h02 : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h12 : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h10 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h20 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [lagrange, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    field_simp [h01, h02, h12, h10, h20, h21]
    ring

/-- From three polynomial-commitment checks at distinct `x` whose `t̂` follow the honest
polynomial, `z² • V = (t₀ - δ(y, z)) • g + τ₀ • h` with `τ₀ = ∑ λₛ τₓₛ`. -/
private theorem t0_eq_of_three_x (pp : Params G k) {aL aR sL sR : Fin (2 ^ k) → F}
    {V T₁ T₂ : G} {y z : F} {x : Fin 3 → F} (hx : Function.Injective x) {τx tHat : Fin 3 → F}
    (hpoly : ∀ s, pp.PolyCheck V y z (x s) T₁ T₂ (τx s) (tHat s))
    (ht : ∀ s, tHat s = t0 aL aR y z + t1 aL aR sL sR y z * x s + t2 sL sR y * x s ^ 2) :
    z ^ 2 • V = (t0 aL aR y z - delta (2 ^ k) y z) • pp.g + (∑ s, lagrange x s * τx s) • pp.h := by
  obtain ⟨hsum0, hsum1, hsum2⟩ := lagrange_sums hx
  have e0 := hpoly 0
  have e1 := hpoly 1
  have e2 := hpoly 2
  simp only [Params.PolyCheck, ht] at e0 e1 e2
  simp only [Fin.sum_univ_three]
  linear_combination (norm := module)
    -(lagrange x 0 • e0 + lagrange x 1 • e1 + lagrange x 2 • e2) +
    hsum0 • ((t0 aL aR y z - delta (2 ^ k) y z) • pp.g - z ^ 2 • V) +
    hsum1 • (t1 aL aR sL sR y z • pp.g - T₁) + hsum2 • (t2 sL sR y • pp.g - T₂)

/-- If `z² v = t₀(y, z) - δ(y, z)` at three distinct nonzero `z`, then `⟨aL, 2ⁿ⟩ = v` and both
`y`-weighted bit sums vanish. -/
private theorem bitSums_of_three_z {aL aR : Fin (2 ^ k) → F} {y v : F} {z : Fin 3 → Fˣ}
    (hz : Function.Injective z)
    (hcoef : ∀ m, (z m : F) ^ 2 * v = t0 aL aR y (z m) - delta (2 ^ k) y (z m)) :
    aL ⬝ᵥ powVec (2 ^ k) 2 = v ∧ ∑ i : Fin (2 ^ k), y ^ (i : ℕ) * (aL i * aR i) = 0 ∧
      ∑ i : Fin (2 ^ k), y ^ (i : ℕ) * (aL i - 1 - aR i) = 0 := by
  have hK (m : Fin 3) := t0_sub_delta aL aR y (z m : F)
  generalize ∑ i : Fin (2 ^ k), y ^ (i : ℕ) * (aL i * aR i) = K0 at hK ⊢
  generalize ∑ i : Fin (2 ^ k), y ^ (i : ℕ) * (aL i - 1 - aR i) = K1 at hK ⊢
  generalize aL ⬝ᵥ powVec (2 ^ k) 2 = K2 at hK ⊢
  have hvan := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun m => (z m : F))
    (v := ![K0, K1, K2 - v]) (fun _ _ h => hz (Units.ext h)) fun m => by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      linear_combination -(hK m) - hcoef m
  have e2 := congrFun hvan 2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply,
    sub_eq_zero] at e2
  exact ⟨e2, congrFun hvan 0, congrFun hvan 1⟩

/-- The first index `(y, z) = (y₀, z₀)` used to open `A` and `S`. -/
private def j₀ (k : ℕ) : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩

namespace Tree

variable (t : Tree F G k (IPAWitness F (2 ^ k)))

/-- Openings of `A` and `S` from the first two leaves. -/
@[expose] def asOpening : ASOpening F k :=
  let j0 : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  openingOfTwo (t.y j0) (t.z j0 0) (t.x j0 0 0) (t.x j0 0 1)
    (t.leaf j0 0 0).μ (t.leaf j0 0 1).μ (t.leaf j0 0 0).vec (t.leaf j0 0 1).vec

/-- Discrepancy of leaf `(j, m, s)` from the honest opening. -/
@[expose] def discAt (j : Fin (2 ^ k)) (m s : Fin 3) : IPABasisDecomp F (2 ^ k) :=
  disc t.asOpening (t.y j) (t.z j m) (t.x j m s) (t.leaf j m s).μ (t.leaf j m s).vec

/-- Value opening `v = z⁻² (t₀ - δ)` at `(y, z)` indexed by `(j, m)`. -/
@[expose] def vAt (j : Fin (2 ^ k)) (m : Fin 3) : F :=
  ((t.z j m : F) ^ 2)⁻¹ *
    (t0 t.asOpening.aL t.asOpening.aR (t.y j) (t.z j m) - delta (2 ^ k) (t.y j : F) (t.z j m))

/-- Blinding opening `γ = z⁻² ∑ λₛ τₓₛ` at `(y, z)` indexed by `(j, m)`. -/
@[expose] def γAt (j : Fin (2 ^ k)) (m : Fin 3) : F :=
  ((t.z j m : F) ^ 2)⁻¹ * ∑ s, lagrange (t.x j m) s * (t.leaf j m s).τx

private theorem asOpening_spec {pp : Params G k} {V : G} (ht : t.Accepts pp V pp.OpensVec) :
    t.A = t.asOpening.commitA pp ∧ t.S = t.asOpening.commitS pp := by
  obtain ⟨-, -, h₀⟩ := ht (j₀ k) 0 0
  obtain ⟨-, -, h₁⟩ := ht (j₀ k) 0 1
  exact openingOfTwo_spec pp ((t.x_injective (j₀ k) 0).ne (by decide : (0 : Fin 3) ≠ 1)) h₀ h₁

/-- The discrepancy at leaf `(j, m, s)` commits to `0` under `(gVec, hVec, h)`. -/
theorem ipaBasisCommit_discAt {pp : Params G k} {V : G}
    (ht : t.Accepts pp V pp.OpensVec) (j : Fin (2 ^ k)) (m s : Fin 3) :
    ipaBasisCommit (⟨pp.gVec, pp.hVec, pp.h⟩ : IPAGens F G (2 ^ k)) (t.discAt j m s) = 0 := by
  obtain ⟨hA, hS⟩ := t.asOpening_spec ht
  obtain ⟨-, -, h⟩ := ht j m s
  rw [hA, hS] at h
  exact ipaBasisCommit_disc pp _ h

/-- When all three leaves at `(j, m)` have zero discrepancy, `(vAt j m, γAt j m)` opens `V`. -/
theorem eq_vAt_γAt {pp : Params G k} {V : G} (ht : t.Accepts pp V pp.OpensVec)
    {j : Fin (2 ^ k)} {m : Fin 3} (hdisc : ∀ s, t.discAt j m s = ⟨0, 0, 0⟩) :
    V = t.vAt j m • pp.g + t.γAt j m • pp.h := by
  have hz : ((t.z j m : F) ^ 2)⁻¹ * (t.z j m : F) ^ 2 = 1 :=
    inv_mul_cancel₀ (pow_ne_zero 2 (t.z j m).ne_zero)
  have hV := t0_eq_of_three_x pp (sL := t.asOpening.sL) (sR := t.asOpening.sR)
    (T₁ := t.T₁ j m) (T₂ := t.T₂ j m) (t.x_injective j m) (fun s => (ht j m s).1) fun s => by
      obtain ⟨-, hdot, -⟩ := ht j m s
      obtain ⟨hl, hr⟩ := eq_of_disc_eq_zero (hdisc s)
      rw [← hdot, hl, hr, lVec_dotProduct_rVec]
  simp only [vAt, γAt, mul_smul]
  linear_combination (norm := module) ((t.z j m : F) ^ 2)⁻¹ • hV - hz • V

omit [AddCommGroup G] [Module F G] in
/-- If `vAt j m` is constant across all `(j, m)`, then `asOpening` is a bit decomposition of it. -/
theorem isBitDecomp_vAt
    (hconst : ∀ j m, t.vAt j m = t.vAt ⟨0, Nat.two_pow_pos k⟩ 0) :
    IsBitDecomp (t.vAt ⟨0, Nat.two_pow_pos k⟩ 0) t.asOpening.aL t.asOpening.aR := by
  have hb (j : Fin (2 ^ k)) := bitSums_of_three_z (aR := t.asOpening.aR) (y := t.y j)
    (v := t.vAt ⟨0, Nat.two_pow_pos k⟩ 0) (t.z_injective j) fun m => by
      rw [← hconst j m, vAt, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 (t.z j m).ne_zero), one_mul]
  have hy : Function.Injective fun j => (t.y j : F) := fun _ _ h => t.y_injective (Units.ext h)
  have hmul := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hy fun j => (hb j).2.1
  have hsub := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hy fun j => (hb j).2.2
  refine ⟨(hb (j₀ k)).1, hmul, funext fun i => ?_⟩
  have hi := congrFun hsub i
  simp only [Pi.zero_apply] at hi
  simp only [Pi.sub_apply, Pi.one_apply]
  linear_combination -hi

/-- Leaf index `(j, m, s)` with a nonzero discrepancy. -/
private def discBad [DecidableEq F] : Fin (2 ^ k) × Fin 3 × Fin 3 → Bool
  | (j, m, s) => decide (t.discAt j m s ≠ ⟨0, 0, 0⟩)

/-- Index `(j, m)` whose value opening differs from the one at `(j₀, 0)`. -/
private def openBad [DecidableEq F] : Fin (2 ^ k) × Fin 3 → Bool
  | (j, m) => decide ((t.vAt j m, t.γAt j m) ≠ (t.vAt (j₀ k) 0, t.γAt (j₀ k) 0))

end Tree

/-- A step of the knowledge-soundness argument of [BunzBootleBonehPoelstraWuilleMaxwell2018], not
its witness-extended emulation (tracked in #13446, together with producing the tree by rewinding a
prover): the algebraic extractor for a transcript tree with vector parts in the clear. It opens
`A` and `S` from two leaves, compares every leaf's `(l, r, μ)` with the honest values, and returns
the first discrepancy as a relation among `(gVec, hVec, h)`. Otherwise it solves an opening of `V`
at every `(y, z)` by Lagrange interpolation in `x`; two different openings are returned as a
collision, and a single opening is in range by interpolation in `z` and `y`. -/
def Tree.extract [DecidableEq F] (pp : Params G k) (V : G)
    (t : Tree F G k (IPAWitness F (2 ^ k))) (ht : t.Accepts pp V pp.OpensVec) :
    ExtractResult F pp V :=
  match findWitness (finTriples (2 ^ k) 3 3) mem_finTriples t.discBad with
  | .inl ⟨(j, m, s), hbad⟩ =>
    .blindRelation (relOfNe _ (by simpa [Tree.discBad] using hbad)
      (t.ipaBasisCommit_discAt ht j m s))
  | .inr hdisc =>
    have hdisc' (j : Fin (2 ^ k)) (m s : Fin 3) : t.discAt j m s = ⟨0, 0, 0⟩ := by
      simpa [Tree.discBad] using hdisc (j, m, s)
    match findWitness (finPairs (2 ^ k) 3) mem_finPairs t.openBad with
    | .inl ⟨(j, m), hbad⟩ =>
      .collision _ _ _ _ (by simpa only [Tree.openBad, decide_eq_true_eq] using hbad)
        (t.eq_vAt_γAt ht (hdisc' j m)) (t.eq_vAt_γAt ht (hdisc' (j₀ k) 0))
    | .inr hopen =>
      have hconst (j : Fin (2 ^ k)) (m : Fin 3) : t.vAt j m = t.vAt (j₀ k) 0 := by
        have h := hopen (j, m)
        simp only [Tree.openBad, decide_eq_false_iff_not, ne_eq, not_not, Prod.mk.injEq] at h
        exact h.1
      have hspec := natOfBits_spec (t.isBitDecomp_vAt hconst)
      .opening (natOfBits t.asOpening.aL) (t.γAt (j₀ k) 0) hspec.1
        (hspec.2 ▸ t.eq_vAt_γAt ht (hdisc' (j₀ k) 0))

/-- Lift a relation among the inner-product generators `(gVec, h', w • u)` to one among
`(gVec, hVec, u)`. -/
@[expose] def liftIpaGens (pp : Params G k) {y w : Fˣ} (rel : DLRelation (pp.ipaGens y w)) :
    DLRelation (⟨pp.gVec, pp.hVec, pp.u⟩ : IPAGens F G (2 ^ k)) where
  coeffs := ⟨rel.coeffs.a, fun i => rel.coeffs.b i * (y⁻¹ : Fˣ).val ^ (i : ℕ), rel.coeffs.z * w⟩
  nontrivial := by
    rcases rel.nontrivial with ⟨i, hi⟩ | ⟨i, hi⟩ | hi
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr (Or.inl ⟨i, mul_ne_zero hi (pow_ne_zero _ (y⁻¹).ne_zero)⟩)
    · exact Or.inr (Or.inr (mul_ne_zero hi w.ne_zero))
  sum_eq_zero := by
    have h := rel.sum_eq_zero
    simpa only [ipaBasisCommit, Params.ipaGens, sum_hPrime, smul_smul] using h

/-- The difference of inner-product openings `v₀`, `v₁` of `P + (wᵢ t̂) • u` at scaling challenges
`w₀`, `w₁`, as coefficients on `(gVec, hVec, u)`. -/
@[expose] def splitDisc (y w₀ w₁ : Fˣ) (tHat : F) (v₀ v₁ : IPAWitness F (2 ^ k)) :
    IPABasisDecomp F (2 ^ k) :=
  ⟨v₀.a - v₁.a,
    (fun i => v₀.b i * (y⁻¹ : Fˣ).val ^ (i : ℕ)) - fun i => v₁.b i * (y⁻¹ : Fˣ).val ^ (i : ℕ),
    (w₀ : F) * (v₀.a ⬝ᵥ v₀.b - tHat) - (w₁ : F) * (v₁.a ⬝ᵥ v₁.b - tHat)⟩

/-- The scaling-challenge discrepancy `splitDisc` commits to `0` under `(gVec, hVec, u)`. -/
theorem ipaBasisCommit_splitDisc (pp : Params G k) {P : G} {y w₀ w₁ : Fˣ} {tHat : F}
    {v₀ v₁ : IPAWitness F (2 ^ k)}
    (h₀ : ipaCommit (pp.ipaGens y w₀) v₀ = P + ((w₀ : F) * tHat) • pp.u)
    (h₁ : ipaCommit (pp.ipaGens y w₁) v₁ = P + ((w₁ : F) * tHat) • pp.u) :
    ipaBasisCommit (⟨pp.gVec, pp.hVec, pp.u⟩ : IPAGens F G (2 ^ k))
      (splitDisc y w₀ w₁ tHat v₀ v₁) = 0 := by
  rw [ipaCommit_ipaGens] at h₀ h₁
  simp only [ipaBasisCommit, splitDisc, sum_hPrime] at h₀ h₁ ⊢
  simp only [← Fintype.linearCombination_apply, map_sub] at h₀ h₁ ⊢
  linear_combination (norm := module) h₀ - h₁

/-- When `splitDisc` vanishes for distinct scaling challenges `w₀ ≠ w₁`, `v₀` opens `P` with inner
product `t̂`. -/
theorem opensVec_of_splitDisc (pp : Params G k) {P : G} {y w₀ w₁ : Fˣ} {tHat : F}
    (hw : w₀ ≠ w₁) {v₀ v₁ : IPAWitness F (2 ^ k)}
    (h₀ : ipaCommit (pp.ipaGens y w₀) v₀ = P + ((w₀ : F) * tHat) • pp.u)
    (hδ : splitDisc y w₀ w₁ tHat v₀ v₁ = ⟨0, 0, 0⟩) : pp.OpensVec P y tHat v₀ := by
  obtain ⟨l₀, r₀⟩ := v₀
  obtain ⟨l₁, r₁⟩ := v₁
  simp only [splitDisc, IPABasisDecomp.mk.injEq] at hδ
  obtain ⟨ha, hb, hc⟩ := hδ
  obtain rfl : l₀ = l₁ := sub_eq_zero.mp ha
  obtain rfl : r₀ = r₁ := funext fun i => mul_right_cancel₀ (pow_ne_zero _ (y⁻¹).ne_zero)
    (sub_eq_zero.mp (congrFun hb i))
  have hdot : l₀ ⬝ᵥ r₀ = tHat := by
    have hmul : ((w₀ : F) - w₁) * (l₀ ⬝ᵥ r₀ - tHat) = 0 := by linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr fun h => hw (Units.ext h)))
  refine ⟨hdot, ?_⟩
  rw [ipaCommit_ipaGens, hdot] at h₀
  exact add_right_cancel h₀

/-- Extract the vector part of an inner-product leaf: an opening `(l, r)` of `P` with
`⟨l, r⟩ = t̂`, or a relation among `(gVec, hVec, u)`. -/
private def ipaLeafVec [DecidableEq F] (pp : Params G k) {P : G} {y : Fˣ} {tHat : F}
    (lf : IPALeaf F G k) (h : pp.IPALeafAccepts P y tHat lf) :
    {w // pp.OpensVec P y tHat w} ⊕ DLRelation (⟨pp.gVec, pp.hVec, pp.u⟩ : IPAGens F G (2 ^ k)) :=
  match (lf.tree 0).extract _ _ (h 0), (lf.tree 1).extract _ _ (h 1) with
  | .relation r, _ => .inr (liftIpaGens pp r)
  | _, .relation r => .inr (liftIpaGens pp r)
  | .witness v₀ h₀, .witness v₁ h₁ =>
    if hδ : splitDisc y (lf.w 0) (lf.w 1) tHat v₀ v₁ = ⟨0, 0, 0⟩ then
      .inl ⟨v₀, opensVec_of_splitDisc pp lf.w_ne h₀ hδ⟩
    else .inr (relOfNe _ hδ (ipaBasisCommit_splitDisc pp h₀ h₁))

/-- Leaf index `(j, m, s)` whose inner-product leaves yield a relation. -/
private def Tree.ipaBad [DecidableEq F] (t : Tree F G k (IPALeaf F G k)) (pp : Params G k)
    (V : G) (ht : t.Accepts pp V pp.IPALeafAccepts) : Fin (2 ^ k) × Fin 3 × Fin 3 → Bool
  | (j, m, s) => (ipaLeafVec pp (t.leaf j m s).vec (ht j m s).2).isRight

/-- A step of the knowledge-soundness argument of [BunzBootleBonehPoelstraWuilleMaxwell2018], not
its witness-extended emulation (tracked in #13446, together with producing the tree by rewinding a
prover): the algebraic extractor for a transcript tree with inner-product leaves. Each leaf carries
two distinct scaling challenges `w`, each answered by a `4 ^ k`-leaf inner-product tree with four
distinct-square challenges per node. Every inner-product tree is extracted by `IPATree.extract`; a
relation, or two different openings for the two `w`, gives a relation among `(gVec, hVec, u)`.
Otherwise every leaf has a vector part `(l, r)` in the clear and `Tree.extract` finishes. -/
def Tree.extractIPA [DecidableEq F] (pp : Params G k) (V : G) (t : Tree F G k (IPALeaf F G k))
    (ht : t.Accepts pp V pp.IPALeafAccepts) : ExtractResult F pp V :=
  match findWitness (finTriples (2 ^ k) 3 3) mem_finTriples (t.ipaBad pp V ht) with
  | .inl ⟨(j, m, s), hbad⟩ =>
    .baseRelation ((ipaLeafVec pp (t.leaf j m s).vec (ht j m s).2).getRight hbad)
  | .inr hnone =>
    have hleft (j : Fin (2 ^ k)) (m s : Fin 3) :
        (ipaLeafVec pp (t.leaf j m s).vec (ht j m s).2).isLeft := by
      simpa [Tree.ipaBad] using hnone (j, m, s)
    let vec (j : Fin (2 ^ k)) (m s : Fin 3) :=
      (ipaLeafVec pp (t.leaf j m s).vec (ht j m s).2).getLeft (hleft j m s)
    Tree.extract pp V { t with leaf := fun j m s => { t.leaf j m s with vec := (vec j m s).val } }
      fun j m s => ⟨(ht j m s).1, (vec j m s).property⟩

end Extraction

end Cslib.Crypto.Protocols.BulletproofRange
