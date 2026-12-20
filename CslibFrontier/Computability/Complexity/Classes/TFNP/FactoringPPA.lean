/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Lonely
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Crypto.Computational.RSAAttacks
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Modular Square Roots of `-1` and Special-Form Integer Factoring in `PPA`

This module formalizes the reduction of integer factoring to nontrivial modular square congruences
and Buresh-Oppenheim's placement in `PPA` of finding either a square root of `-1` modulo `N` or a
proper factor of `N` for integers `N ≡ 1 [MOD 4]` ([BureshOppenheim2006]; [Jerabek2016]):

* **Factoring from square congruences** (`factorFromSqCongruence`, `NontrivialFactorRel`,
  `SqCongruenceRel`, `exists_nontrivial_sqCongruence_of_odd_composite`,
  `NontrivialFactorRel_searchReducible_SqCongruenceRel`): `gcd(x + y, N)` recovers a proper
  factor in polynomial time from any `x ^ 2 ≡ y ^ 2 [MOD N]` with `x ≢ ±y [MOD N]`, every odd
  non-prime-power `N > 1` admits such a congruence via the Chinese remainder theorem, and
  `NontrivialFactorRel` Levin-reduces to `SqCongruenceRel`.
* **Square roots of `-1` or factoring in `PPA`** (`SqrtNegOneOrFactor`,
  `SqrtNegOneOrFactor_mem_PPA`; [BureshOppenheim2006]; [Jerabek2016]): on inputs `N ≡ 1 [MOD 4]`
  with `N > 1`,
  the involution pairing `x ∈ {1, …, (N - 1)/2}` with the half-range representative of `-x⁻¹ mod N`
  (when `gcd(x, N) = 1`, fixing `x` when `gcd(x, N) > 1` or `x ^ 2 ≡ -1 [MOD N]`) leaves `0` as a
  distinguished fixed point among the even-sized ambient domain `{0, 1}^{|N| + 1}`, so every other
  fixed point yields either a proper factor of `N` or `x < N` with `(x ^ 2 + 1) % N = 0` via
  `mem_PPA_iff_lonely`.
* **Prime and composite consequences** (`SqrtNegOneOrFactor_sqrtNegOne_of_prime`,
  `exists_sq_add_one_mod_eq_zero_of_prime_mod_four_eq_one`,
  `SqrtNegOneOrFactor_factor_of_not_isSquare_neg_one`,
  `SqrtNegOneOrFactor_factor_of_dvd_prime_mod_four_eq_three`, `SqrtNegOneOrFactor_factor_of_blum`):
  when `N = p ≡ 1 [MOD 4]` is prime, every witness is a square root of `-1 mod p` (recovering
  existence of `x < p` with `p ∣ x ^ 2 + 1` from `PPA` totality); when `N ≡ 1 [MOD 4]` is "good" in
  Buresh-Oppenheim's sense (`-1` is not a square in `ZMod N`, in particular whenever a prime
  `q ≡ 3 [MOD 4]` divides `N`), every `PPA` witness is a proper factor of `N`, and for any Blum
  modulus `N = p * q` (`p, q` prime, `p ≡ q ≡ 3 [MOD 4]`) every `PPA` witness encodes `p` or `q`.

*Scope relative to [Jerabek2016]*: this module formalizes the deterministic `a = -1`,
`N ≡ 1 [MOD 4]` theorem of [BureshOppenheim2006] (summarized in [Jerabek2016]), which is the
special case `a = -1` of Jeřábek's general modular square-root factoring problem in `PPA` and
randomized reduction from general integer factoring ([Jerabek2016]).

## Main definitions

* `Cslib.Complexity.factorFromSqCongruence`: `Nat.gcd (x + y) N`, extracting a proper divisor
  from a nontrivial modular square congruence.
* `Cslib.Complexity.NontrivialFactorRel`, `Cslib.Complexity.SqCongruenceRel`: `FNP` search relations
  for proper divisors of `N` and nontrivial square congruences modulo `N`.
* `Cslib.Complexity.SqrtNegOneOrFactor`: total search relation returning either a proper divisor of
  `N` or a square root of `-1` modulo `N` when `N ≡ 1 [MOD 4]` and `1 < N` (and `[]` otherwise).

## Main statements

* `Cslib.Complexity.NontrivialFactorRel_searchReducible_SqCongruenceRel`: many-one (Levin) search
  reduction from `NontrivialFactorRel` to `SqCongruenceRel`.
* `Cslib.Complexity.SqrtNegOneOrFactor_mem_PPA`: `SqrtNegOneOrFactor ∈ PPA encNat`
  ([BureshOppenheim2006]; [Jerabek2016]).
* `Cslib.Complexity.exists_sq_add_one_mod_eq_zero_of_prime_mod_four_eq_one`: every prime
  `p ≡ 1 [MOD 4]` admits `x < p` with `(x ^ 2 + 1) % p = 0`, deduced from `PPA` totality.
* `Cslib.Complexity.SqrtNegOneOrFactor_factor_of_not_isSquare_neg_one`,
  `Cslib.Complexity.SqrtNegOneOrFactor_factor_of_dvd_prime_mod_four_eq_three`,
  `Cslib.Complexity.SqrtNegOneOrFactor_factor_of_blum`: deterministic `PPA` factoring of integers
  `N ≡ 1 [MOD 4]` for which `-1` is a quadratic nonresidue modulo `N`, including integers with a
  prime factor `q ≡ 3 [MOD 4]` and Blum semiprimes ([BureshOppenheim2006]; [Jerabek2016]).

## References

* [J. Buresh-Oppenheim, *On the TFNP Complexity of Factoring*][BureshOppenheim2006]
* [E. Jeřábek, *Integer Factoring and Modular Square Roots*][Jerabek2016]
* [C. H. Papadimitriou, *On the Complexity of the Parity Argument and Other Inefficient Proofs of
  Existence*][Papadimitriou1994PPAD]
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

/-! ### Modular square congruences and integer factoring -/

section SquareCongruence

/-- Extract a candidate divisor `gcd(x + y, N)` from a modular square congruence
`x ^ 2 ≡ y ^ 2 [MOD N]`. -/
@[expose] def factorFromSqCongruence (N x y : ℕ) : ℕ :=
  Nat.gcd (x + y) N

/-- Any nontrivial modular square congruence `x ^ 2 ≡ y ^ 2 [MOD N]` with `x ≢ ±y [MOD N]` yields
a proper factor `1 < d < N`, `d ∣ N`. -/
theorem factorFromSqCongruence_proper {N x y : ℕ} (hsq : x ^ 2 ≡ y ^ 2 [MOD N])
    (hsub : ¬ x ≡ y [MOD N]) (hadd : ¬ x + y ≡ 0 [MOD N]) :
    1 < factorFromSqCongruence N x y ∧ factorFromSqCongruence N x y < N ∧
      factorFromSqCongruence N x y ∣ N :=
  let ⟨h1, h2⟩ := Cslib.Crypto.gcd_add_proper_of_sq_modEq hsq hsub hadd
  ⟨h1, h2, Nat.gcd_dvd_right (x + y) N⟩

/-- `ZMod N` formulation of square-congruence factoring: if `x ^ 2 = y ^ 2` with `x ≠ y` and
`x ≠ -y` in `ZMod N`, then `gcd(x.val + y.val, N)` is a proper factor of `N`. -/
theorem factorFromSqCongruence_zmod {N : ℕ} {x y : ZMod N}
    (hsq : x ^ 2 = y ^ 2) (hsub : x ≠ y) (hadd : x ≠ -y) :
    1 < factorFromSqCongruence N x.val y.val ∧ factorFromSqCongruence N x.val y.val < N ∧
      factorFromSqCongruence N x.val y.val ∣ N := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    rcases mul_eq_zero.mp (by rw [← sq_sub_sq, hsq, sub_self] : (x + y) * (x - y) = 0) with h | h
    · exact hadd (eq_neg_of_add_eq_zero_left h)
    · exact hsub (sub_eq_zero.mp h)
  have : NeZero N := ⟨hN0⟩
  refine factorFromSqCongruence_proper ?_ ?_ ?_
  · rw [← ZMod.natCast_eq_natCast_iff]
    simpa [ZMod.natCast_zmod_val] using hsq
  · rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hsub
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_zero, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    exact fun h => hadd (eq_neg_of_add_eq_zero_left h)

/-- Extracting `factorFromSqCongruence` is polynomial-time on binary naturals. -/
theorem computableInPolyTime_factorFromSqCongruence {α : Type} {encIn : α ↪ List Bool}
    {N x y : α → ℕ}
    (hN : ComputableInPolyTime N encIn encNat)
    (hx : ComputableInPolyTime x encIn encNat)
    (hy : ComputableInPolyTime y encIn encNat) :
    ComputableInPolyTime (fun a => factorFromSqCongruence (N a) (x a) (y a)) encIn encNat :=
  binary_gcd' (binary_add' hx hy) hN

/-- Every odd composite integer `N` has a nontrivial modular square congruence
`x ^ 2 ≡ y ^ 2 [MOD N]` with `x < N`, `y < N`, `x ≠ y`, and `(x + y) % N ≠ 0`. -/
theorem exists_nontrivial_sqCongruence_of_odd_composite {N : ℕ}
    (hN1 : 1 < N) (hodd : N % 2 = 1) (hcomp : ¬ N.Prime) :
    ∃ x y, x < N ∧ y < N ∧ x ^ 2 % N = y ^ 2 % N ∧ x ≠ y ∧ (x + y) % N ≠ 0 := by
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    by_contra h
    rw [show p = 2 by omega] at hp_dvd
    omega
  set k := N.factorization p
  have hk_pos : 1 ≤ k := (hp.dvd_iff_one_le_factorization (by omega)).mp hp_dvd
  obtain ⟨m, hmul⟩ := Nat.ordProj_dvd N p
  have hpk_dvd : p ^ k ∣ N := ⟨m, hmul⟩
  have hcop : Nat.Coprime (p ^ k) m := by
    rw [show m = N / p ^ k by rw [hmul, Nat.mul_div_cancel_left _ (pow_pos hp.pos k)]]
    exact (Nat.coprime_ordCompl hp (by omega)).pow_left k
  by_cases hm1 : m = 1
  · have hN_eq : N = p ^ k := by rw [hmul, hm1, mul_one]
    have hk2 : 2 ≤ k := Nat.lt_of_le_of_ne hk_pos fun h =>
      hcomp (by rw [hN_eq, ← h, pow_one]; exact hp)
    have hlt : p ^ (k - 1) < N := hN_eq ▸ Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hpos : 0 < p ^ (k - 1) := pow_pos hp.pos _
    have hdvd : N ∣ (p ^ (k - 1)) ^ 2 := by
      rw [hN_eq, ← pow_mul]
      exact Nat.pow_dvd_pow p (by omega)
    exact ⟨0, p ^ (k - 1), by omega, hlt, by simp [Nat.dvd_iff_mod_eq_zero.mp hdvd], hpos.ne,
      by rw [zero_add, Nat.mod_eq_of_lt hlt]; exact hpos.ne'⟩
  · have hm3 : 3 ≤ m := by
      rcases (by omega : m = 0 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | h
      · simp at hmul
        omega
      · have : 2 ∣ N := ⟨p ^ k, by linarith⟩
        omega
      · exact h
    have hpk3 : 3 ≤ p ^ k := hp3.trans (Nat.le_self_pow (by omega) p)
    obtain ⟨x₀, hx_pk, hx_m⟩ := Nat.chineseRemainder hcop 1 (m - 1)
    set x := x₀ % N
    have hx_pk' : x ≡ 1 [MOD p ^ k] := ((Nat.mod_modEq x₀ N).of_dvd hpk_dvd).trans hx_pk
    have hx_m' : x ≡ m - 1 [MOD m] :=
      ((Nat.mod_modEq x₀ N).of_dvd ⟨p ^ k, by rw [mul_comm, hmul]⟩).trans hx_m
    have hsq_m : x ^ 2 ≡ 1 ^ 2 [MOD m] := (hx_m'.pow 2).trans <|
      (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
        push_cast [Nat.cast_sub (show 1 ≤ m by omega), ZMod.natCast_self]
        ring)
    refine ⟨x, 1, Nat.mod_lt x₀ (by omega), hN1,
      hmul.symm ▸ (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hx_pk'.pow 2, hsq_m⟩, ?_, ?_⟩
    · intro hx1
      rw [hx1, Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hx_m'
      omega
    · intro h0
      have := Nat.le_of_dvd (by decide) <| Nat.modEq_zero_iff_dvd.1 <|
        (hx_pk'.add_right 1).symm.trans
          (Nat.modEq_zero_iff_dvd.2 (hpk_dvd.trans (Nat.dvd_of_mod_eq_zero h0)))
      omega

/-- **Nontrivial integer factoring** (`FNP` search relation on binary `N`): a bit string `w` is a
solution if `w = encNat d` for a proper factor `1 < d < N`, `d ∣ N`. -/
@[expose] def NontrivialFactorRel (N : ℕ) (w : List Bool) : Prop :=
  ∃ d : ℕ, w = encNat d ∧ 1 < d ∧ d < N ∧ d ∣ N

/-- **Nontrivial modular square congruence** (`FNP` search relation on binary `N`): a bit string
`w` is a solution if `w = encProd encNat encNat (x, y)` with `x < N`, `y < N`,
`x ^ 2 % N = y ^ 2 % N`, `x ≠ y`, and `(x + y) % N ≠ 0`. -/
@[expose] def SqCongruenceRel (N : ℕ) (w : List Bool) : Prop :=
  ∃ x y : ℕ, w = encProd encNat encNat (x, y) ∧ x < N ∧ y < N ∧
    x ^ 2 % N = y ^ 2 % N ∧ x ≠ y ∧ (x + y) % N ≠ 0

/-- `NontrivialFactorRel` belongs to `FNP encNat`. -/
theorem NontrivialFactorRel_mem_FNP : NontrivialFactorRel ∈ FNP encNat := by
  have hd := Decoder.nat.computableInPolyTime.comp (snd encNat encBits)
  refine mem_FNP.mpr ⟨⟨Polynomial.X, fun N w ⟨d, h, _, hlt, _⟩ => by
      simpa only [h, Polynomial.eval_X] using length_encNat_mono hlt.le⟩,
    fun p =>
      let d := Decoder.nat.decode p.2
      decide (encNat d = p.2 ∧ 1 < d ∧ d < p.1 ∧ p.1 % d = 0),
    ?_, fun N w => ?_⟩
  · polytime
  · constructor
    · rintro ⟨d, rfl, h1, hlt, hdvd⟩
      dsimp only
      rw [Decoder.nat.decode_enc]
      simp [h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd]
    · intro h
      obtain ⟨heq, h1, hlt, hmod⟩ := of_decide_eq_true h
      exact ⟨Decoder.nat.decode w, heq.symm, h1, hlt, Nat.dvd_of_mod_eq_zero hmod⟩

/-- `SqCongruenceRel` belongs to `FNP encNat`. -/
theorem SqCongruenceRel_mem_FNP : SqCongruenceRel ∈ FNP encNat := by
  let D := Decoder.pair Decoder.nat Decoder.nat
  have hD := D.computableInPolyTime
  refine mem_FNP.mpr ⟨⟨Polynomial.C 3 * Polynomial.X + Polynomial.C 1, fun N w h => ?_⟩,
    fun p =>
      let xy := D.decode p.2
      decide ((encProd encNat encNat) xy = p.2 ∧ xy.1 < p.1 ∧ xy.2 < p.1 ∧
        xy.1 * xy.1 % p.1 = xy.2 * xy.2 % p.1 ∧ xy.1 ≠ xy.2 ∧ (xy.1 + xy.2) % p.1 ≠ 0),
    by polytime, fun N w => ?_⟩
  · rcases h with ⟨x, y, rfl, hx, hy, -, -, -⟩
    have hx' := length_encNat_mono hx.le
    have hy' := length_encNat_mono hy.le
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    enc_len
  · constructor
    · rintro ⟨x, y, rfl, hx, hy, hsq, hne, hadd⟩
      dsimp only
      rw [show (encProd encNat encNat) (x, y) = encProd encNat encNat (x, y) from rfl, D.decode_enc]
      simp [← sq, hx, hy, hsq, hne, hadd]
    · intro h
      obtain ⟨heq, hx, hy, hsq, hne, hadd⟩ := of_decide_eq_true h
      exact ⟨(D.decode w).1, (D.decode w).2, heq.symm, hx, hy,
        by simpa only [sq] using hsq, hne, hadd⟩

/-- **Integer factoring reduces to nontrivial modular square congruences** in polynomial time
under `SearchReducible` on all natural numbers `N : ℕ`. -/
theorem NontrivialFactorRel_searchReducible_SqCongruenceRel :
    SearchReducible encNat encNat NontrivialFactorRel SqCongruenceRel := by
  let D := Decoder.pair Decoder.nat Decoder.nat
  let f : ℕ → ℕ := fun N => if N % 2 = 0 ∧ 2 < N then 9 else N
  let g : ℕ × List Bool → List Bool := fun p =>
    if p.1 % 2 = 0 ∧ 2 < p.1 then encNat 2
    else
      let xy := D.decode p.2
      encNat (factorFromSqCongruence p.1 xy.1 xy.2)
  have hD := D.computableInPolyTime
  refine ⟨f, g, by polytime [f], by polytime [g, factorFromSqCongruence], ?_, ?_⟩
  · rintro N ⟨w, d, rfl, hd1, hdN, hdvd⟩
    by_cases heven : N % 2 = 0 ∧ 2 < N
    · exact ⟨encProd encNat encNat (0, 3), 0, 3, rfl, by simp [f, heven]⟩
    · have hcomp : ¬ N.Prime := fun hp => by
        rcases (Nat.dvd_prime hp).1 hdvd with rfl | rfl <;> omega
      obtain ⟨x, y, hxy⟩ :=
        exists_nontrivial_sqCongruence_of_odd_composite (lt_trans hd1 hdN) (by omega) hcomp
      exact ⟨encProd encNat encNat (x, y), x, y, rfl, by simpa [f, heven] using hxy⟩
  · intro N w hw
    by_cases heven : N % 2 = 0 ∧ 2 < N
    · exact ⟨2, by simp [g, heven], by decide, heven.2, Nat.dvd_of_mod_eq_zero heven.1⟩
    · simp only [f, heven, ↓reduceIte] at hw
      obtain ⟨x, y, rfl, hx, hy, hsq, hne, hadd⟩ := hw
      obtain ⟨h1, hlt, hdvd⟩ := factorFromSqCongruence_proper hsq
        (by rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy])
        (by rwa [Nat.ModEq, Nat.zero_mod])
      refine ⟨factorFromSqCongruence N x y, ?_, h1, hlt, hdvd⟩
      simp only [g, heven, ↓reduceIte]
      rw [show (encProd encNat encNat) (x, y) = encProd encNat encNat (x, y) from rfl, D.decode_enc]

end SquareCongruence

/-! ### Modular square roots of `-1` and Blum factoring in `PPA` -/

section SqrtNegOnePPA

/-- Canonical half-space representative in `{0, …, (N - 1) / 2}` modulo `N`:
maps `x` to `min x (N - x)` when `x ≤ N`. -/
private def halfRep (N x : ℕ) : ℕ :=
  if x ≤ (N - 1) / 2 then x else N - x

/-- Underlying involution on `ℕ` for `N ≡ 1 [MOD 4]`, `1 < N`:
on `v < (N - 1) / 2`, identifies `v` with `x = v + 1 ∈ {1, …, (N - 1) / 2}`, mapping units `x` to
`halfRep N (modInv x N) - 1` and fixing non-units; above `(N - 1) / 2` (which is even), pairs
adjacent even/odd integers `(2k) ↔ (2k + 1)`. -/
private def sqrtNegOneInvVal (N v : ℕ) : ℕ :=
  if v < (N - 1) / 2 then
    if Nat.gcd (v + 1) N = 1 then
      halfRep N (BinaryGcd.modInv (v + 1) N) - 1
    else
      v
  else
    if v % 2 = 0 then v + 1 else v - 1

/-- Bit-width `N.size + 1` for the `PPA` involution associated with `N`. -/
private def sqrtNegOneWidth (N : ℕ) : ℕ :=
  N.size + 1

/-- Width-preserving involution map on `{0, 1} ^ (sqrtNegOneWidth N)` encoding
`sqrtNegOneInvVal`. -/
private def sqrtNegOneInvMap (p : ℕ × List Bool) : List Bool :=
  if p.1 % 4 = 1 ∧ 1 < p.1 then
    binaryWord (sqrtNegOneWidth p.1) (sqrtNegOneInvVal p.1 (binaryValue p.2))
  else
    p.2

/-- Total search problem `SqrtNegOneOrFactor`: for `N ≡ 1 [MOD 4]` with `1 < N`, find a binary
natural `x` that is either a proper factor of `N` (`1 < x < N ∧ x ∣ N`) or a square root of `-1`
modulo `N` (`x < N ∧ (x ^ 2 + 1) % N = 0`); for all other `N`, accept `[]`. -/
@[expose] def SqrtNegOneOrFactor (N : ℕ) (w : List Bool) : Prop :=
  if N % 4 = 1 ∧ 1 < N then
    ∃ x : ℕ, w = encNat x ∧ ((1 < x ∧ x < N ∧ x ∣ N) ∨ (x < N ∧ (x ^ 2 + 1) % N = 0))
  else
    w = []

private theorem sqrtNegOneInvVal_lt {N v : ℕ} (hN4 : N % 4 = 1) (hN1 : 1 < N)
    (hv : v < 2 ^ sqrtNegOneWidth N) :
    sqrtNegOneInvVal N v < 2 ^ sqrtNegOneWidth N := by
  have hN_lt : N < 2 ^ sqrtNegOneWidth N :=
    (Nat.lt_size_self N).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hpow : 2 ^ sqrtNegOneWidth N = 2 * 2 ^ N.size := by rw [sqrtNegOneWidth, pow_succ']
  unfold sqrtNegOneInvVal halfRep
  split_ifs <;> omega

private theorem sqrtNegOneInvVal_zero {N : ℕ} (hN4 : N % 4 = 1) (hN1 : 1 < N) :
    sqrtNegOneInvVal N 0 = 0 := by
  have hmod := BinaryGcd.mul_modInv_modEq_one (by omega : 0 < N) (Nat.coprime_one_left N)
  have hlt := BinaryGcd.modInv_lt (a := 1) (by omega : 0 < N)
  rw [one_mul, Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hN1] at hmod
  simp [sqrtNegOneInvVal, show 0 < (N - 1) / 2 by omega, hmod, halfRep,
    show 1 ≤ (N - 1) / 2 by omega]

private theorem sqrtNegOneInvVal_invol {N v : ℕ} (hN4 : N % 4 = 1) (hN1 : 1 < N) :
    sqrtNegOneInvVal N (sqrtNegOneInvVal N v) = v := by
  unfold sqrtNegOneInvVal
  by_cases hvH : v < (N - 1) / 2
  · simp only [hvH, ↓reduceIte]
    by_cases hgcd : Nat.gcd (v + 1) N = 1
    · simp only [hgcd, ↓reduceIte]
      have hcop : Nat.Coprime (v + 1) N := hgcd
      set x := v + 1
      set y := BinaryGcd.modInv x N
      have hxy : x * y ≡ 1 [MOD N] := BinaryGcd.mul_modInv_modEq_one (by omega) hcop
      have hy0 : 0 < y := Nat.pos_of_ne_zero fun h => by
        simp [h, Nat.ModEq, Nat.mod_eq_of_lt hN1] at hxy
      have hyN : y < N := BinaryGcd.modInv_lt (by omega)
      set z := halfRep N y
      have hz_rng : 1 ≤ z ∧ z ≤ (N - 1) / 2 := by grind [halfRep]
      have : NeZero N := ⟨by omega⟩
      have hxN : x < N := by omega
      have hxyZ : (x : ZMod N) * (y : ZMod N) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff (x * y) 1 N).2 hxy
      set s : ZMod N := if y ≤ (N - 1) / 2 then 1 else -1
      have hzxZ : (z : ZMod N) * (s * (x : ZMod N)) = 1 := by
        have hs2 : s * s = 1 := by grind
        have hzZ : (z : ZMod N) = s * (y : ZMod N) := by
          dsimp only [z, halfRep, s]
          split_ifs <;> simp [Nat.cast_sub hyN.le]
        rw [hzZ, show s * (y : ZMod N) * (s * (x : ZMod N)) =
          s * s * ((x : ZMod N) * (y : ZMod N)) by ring, hs2, hxyZ, one_mul]
      have hz_cop : Nat.Coprime z N :=
        (ZMod.isUnit_iff_coprime z N).mp (isUnit_iff_exists_inv.mpr ⟨s * (x : ZMod N), hzxZ⟩)
      rw [ite_eq_left (show z - 1 < (N - 1) / 2 by omega), Nat.sub_add_cancel hz_rng.1,
        ite_eq_left hz_cop.gcd_eq_one]
      set w := BinaryGcd.modInv z N
      have hwN : w < N := BinaryGcd.modInv_lt (by omega)
      have hzwZ : (z : ZMod N) * (w : ZMod N) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff (z * w) 1 N).2
          (BinaryGcd.mul_modInv_modEq_one (by omega) hz_cop)
      have hwZ : (w : ZMod N) = ((if y ≤ (N - 1) / 2 then x else N - x : ℕ) : ZMod N) := by
        rw [← one_mul (w : ZMod N), ← hzxZ, mul_comm (z : ZMod N), mul_assoc, hzwZ, mul_one]
        dsimp only [s]
        split_ifs <;> simp [Nat.cast_sub hxN.le]
      have hwx : w = if y ≤ (N - 1) / 2 then x else N - x := by
        rw [← ZMod.val_natCast_of_lt hwN, hwZ, ZMod.val_natCast_of_lt (by split_ifs <;> omega)]
      grind [halfRep]
    · simp [hvH, hgcd]
  · simp only [hvH, ↓reduceIte]
    split_ifs <;> omega

/-- Recovery map extracting a proper factor or a square root of `-1` from a `lonelyRel` witness of
`sqrtNegOneInvMap`. -/
private def sqrtNegOneRecover (p : ℕ × List Bool) : List Bool :=
  let N := p.1
  if N % 4 = 1 ∧ 1 < N then
    let x := binaryValue p.2 + 1
    let g := Nat.gcd x N
    if g ≠ 1 then
      encNat g
    else if BinaryGcd.modInv x N = x then
      encNat (Nat.gcd (x + 1) N)
    else
      encNat x
  else
    []

/-- Soundness of the `PPA` involution reduction for `SqrtNegOneOrFactor`. -/
private theorem sqrtNegOneOrFactor_of_lonelyRel {N : ℕ} {u : List Bool}
    (hu : lonelyRel sqrtNegOneWidth sqrtNegOneInvMap N u) :
    SqrtNegOneOrFactor N (sqrtNegOneRecover (N, u)) := by
  unfold SqrtNegOneOrFactor sqrtNegOneRecover
  by_cases hN : N % 4 = 1 ∧ 1 < N
  · simp only [hN, and_self, ↓reduceIte]
    obtain ⟨hulen, hlon⟩ := hu
    set v := binaryValue u
    have hzw : zeroVertex (sqrtNegOneWidth N) = binaryWord (sqrtNegOneWidth N) 0 := by
      simp [binaryWord, zeroVertex]
    have hu_ne_zero : u ≠ zeroVertex (sqrtNegOneWidth N) := by
      rintro rfl
      simp [isLonelyPartner, sqrtNegOneInvMap, hN, hzw, sqrtNegOneInvVal_zero hN.1 hN.2] at hlon
    have hv_ne_zero : v ≠ 0 := fun hv0 => hu_ne_zero <|
      binaryValue_injective_of_length_eq (hulen.trans (length_zeroVertex _).symm)
        (by simp [v, hv0, hzw])
    have hv_fix : sqrtNegOneInvVal N v = v := by
      have hinv : sqrtNegOneInvMap (N, sqrtNegOneInvMap (N, u)) = u := by
        simp only [sqrtNegOneInvMap, hN, and_self, ↓reduceIte, binaryValue_binaryWord,
          sqrtNegOneInvVal_invol hN.1 hN.2]
        exact binaryValue_injective_of_length_eq
          ((length_binaryWord (hulen ▸ binaryValue_lt_two_pow u)).trans hulen.symm)
          (binaryValue_binaryWord _ _)
      have hnp : isLonelyPartner sqrtNegOneInvMap N u = false := by simpa [hu_ne_zero] using hlon
      simp only [isLonelyPartner, decide_eq_false_iff_not, not_and_or, not_not] at hnp
      have hu_fix := hnp.resolve_right (not_not.mpr hinv)
      simp only [sqrtNegOneInvMap, hN, and_self, ↓reduceIte] at hu_fix
      simpa only [binaryValue_binaryWord] using congrArg binaryValue hu_fix
    have hv_lt_H : v < (N - 1) / 2 := by grind [sqrtNegOneInvVal]
    set x := v + 1
    have hxN : x < N := by omega
    by_cases hgcd : Nat.gcd x N ≠ 1
    · rw [ite_eq_left hgcd]
      have := Nat.gcd_pos_of_pos_left N (by omega : 0 < x)
      exact ⟨Nat.gcd x N, rfl, .inl ⟨by omega, (Nat.gcd_le_left N (by omega)).trans_lt hxN,
        Nat.gcd_dvd_right x N⟩⟩
    · rw [ite_eq_right hgcd]
      have hcop : Nat.Coprime x N := not_not.mp hgcd
      set y := BinaryGcd.modInv x N
      have hxy : x * y ≡ 1 [MOD N] := BinaryGcd.mul_modInv_modEq_one (by omega) hcop
      have hhalf_eq : halfRep N y = x := by grind [sqrtNegOneInvVal]
      by_cases hyx : y = x
      · rw [ite_eq_left hyx]
        rw [hyx, ← sq] at hxy
        obtain ⟨h1, hlt⟩ := Cslib.Crypto.gcd_add_one_proper_of_sq_modEq_one hxy
          (by rw [Nat.ModEq, Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hN.2]; omega)
          (by rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : x + 1 < N)]; omega)
        exact ⟨Nat.gcd (x + 1) N, rfl, .inl ⟨h1, hlt, Nat.gcd_dvd_right (x + 1) N⟩⟩
      · rw [ite_eq_right hyx]
        have hy_val : y = N - x := by grind [halfRep]
        have : NeZero N := ⟨by omega⟩
        have hxyZ : (x : ZMod N) * -(x : ZMod N) = 1 := by
          simpa [hy_val, Nat.cast_sub hxN.le] using (ZMod.natCast_eq_natCast_iff (x * y) 1 N).2 hxy
        rw [mul_neg, ← sq, neg_eq_iff_eq_neg] at hxyZ
        exact ⟨x, rfl, .inr ⟨hxN, Nat.dvd_iff_mod_eq_zero.1 <|
          (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) N).1 (by push_cast; rw [hxyZ, neg_add_cancel])⟩⟩
  · simp [hN]

/-- `SqrtNegOneOrFactor` belongs to `FNP encNat`. -/
theorem SqrtNegOneOrFactor_mem_FNP : SqrtNegOneOrFactor ∈ FNP encNat := by
  have hd := Decoder.nat.computableInPolyTime.comp (snd encNat encBits)
  refine mem_FNP.mpr ⟨⟨Polynomial.X, fun N w h => ?_⟩,
    fun p =>
      if p.1 % 4 = 1 ∧ 1 < p.1 then
        let x := Decoder.nat.decode p.2
        decide (encNat x = p.2 ∧ ((1 < x ∧ x < p.1 ∧ p.1 % x = 0) ∨
          (x < p.1 ∧ (x * x + 1) % p.1 = 0)))
      else
        decide (p.2 = []),
    by polytime, fun N w => ?_⟩
  · unfold SqrtNegOneOrFactor at h
    split_ifs at h with hN
    · rcases h with ⟨x, rfl, ⟨-, hlt, -⟩ | ⟨hlt, -⟩⟩ <;>
        simpa only [Polynomial.eval_X] using length_encNat_mono hlt.le
    · simp [h]
  · dsimp only
    by_cases hN : N % 4 = 1 ∧ 1 < N
    · rw [SqrtNegOneOrFactor, ite_eq_left hN, ite_eq_left hN]
      constructor
      · rintro ⟨x, rfl, ⟨h1, hlt, hdvd⟩ | ⟨hlt, hsq⟩⟩ <;> rw [Decoder.nat.decode_enc]
        · simp [h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd]
        · simp [← sq, hlt, hsq]
      · intro h
        obtain ⟨heq, ⟨h1, hlt, hmod⟩ | ⟨hlt, hsq⟩⟩ := of_decide_eq_true h
        · exact ⟨Decoder.nat.decode w, heq.symm, .inl ⟨h1, hlt, Nat.dvd_of_mod_eq_zero hmod⟩⟩
        · exact ⟨Decoder.nat.decode w, heq.symm, .inr ⟨hlt, by simpa only [sq] using hsq⟩⟩
    · rw [SqrtNegOneOrFactor, ite_eq_right hN, ite_eq_right hN]
      simp

/-- **`SqrtNegOneOrFactor ∈ PPA`**: finding either a proper factor of `N` or a square root of `-1`
modulo `N` (for `N ≡ 1 [MOD 4]`) belongs to `PPA` via the half-space modular-inverse involution. -/
theorem SqrtNegOneOrFactor_mem_PPA : SqrtNegOneOrFactor ∈ PPA encNat := by
  have hw_pt : ComputableInPolyTime sqrtNegOneWidth encNat encUnary := by
    polytime [sqrtNegOneWidth]
  have hmap_pt : ComputableInPolyTime sqrtNegOneInvMap (encProd encNat encBits) encBits := by
    have hval : ComputableInPolyTime
        (fun p : ℕ × List Bool => sqrtNegOneInvVal p.1 (binaryValue p.2))
        (encProd encNat encBits) encNat := by
      polytime [sqrtNegOneInvVal, halfRep]
    have hbw := binaryWord_polyTime (hw_pt.comp (fst encNat encBits)) hval
    polytime [sqrtNegOneInvMap]
  have hlen : PreservesWidth sqrtNegOneWidth sqrtNegOneInvMap := fun N u hu => by
    unfold sqrtNegOneInvMap
    split_ifs with h
    · exact length_binaryWord (sqrtNegOneInvVal_lt h.1 h.2 (hu ▸ binaryValue_lt_two_pow u))
    · exact hu
  exact mem_PPA_iff_lonely.mpr ⟨SqrtNegOneOrFactor_mem_FNP, sqrtNegOneWidth, sqrtNegOneInvMap,
    hw_pt, hmap_pt, fun _ => Nat.succ_pos _, hlen,
    .of_isTotalSearch (isTotalSearch_lonelyRel (fun _ => Nat.succ_pos _) hlen) id'
      (by polytime [sqrtNegOneRecover]) fun _ _ hu => sqrtNegOneOrFactor_of_lonelyRel hu⟩

/-- For any prime `p ≡ 1 [MOD 4]`, every solution of `SqrtNegOneOrFactor p` is a square root of
`-1` modulo `p`. -/
theorem SqrtNegOneOrFactor_sqrtNegOne_of_prime {p : ℕ} {w : List Bool}
    (hp : p.Prime) (hp1 : p % 4 = 1) (hw : SqrtNegOneOrFactor p w) :
    ∃ x : ℕ, w = encNat x ∧ x < p ∧ (x ^ 2 + 1) % p = 0 := by
  have hcond : p % 4 = 1 ∧ 1 < p := ⟨hp1, hp.one_lt⟩
  simp only [SqrtNegOneOrFactor, hcond] at hw
  obtain ⟨x, rfl, ⟨h1, hlt, hdvd⟩ | hsq⟩ := hw
  · rcases (Nat.dvd_prime hp).1 hdvd with rfl | rfl <;> omega
  · exact ⟨x, rfl, hsq⟩

/-- Every prime `p ≡ 1 [MOD 4]` has a square root of `-1` modulo `p`, witnessed directly by the
totality of `SqrtNegOneOrFactor ∈ PPA`. -/
theorem exists_sq_add_one_mod_eq_zero_of_prime_mod_four_eq_one {p : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∃ x : ℕ, x < p ∧ (x ^ 2 + 1) % p = 0 := by
  obtain ⟨w, hw⟩ := (PPA_subset_TFNP SqrtNegOneOrFactor_mem_PPA).2 p
  obtain ⟨x, -, hx⟩ := SqrtNegOneOrFactor_sqrtNegOne_of_prime hp hp1 hw
  exact ⟨x, hx⟩

/-- For any "good" integer `N ≡ 1 [MOD 4]` with `1 < N` and `-1` not a square in `ZMod N`
([BureshOppenheim2006]; [Jerabek2016]), every solution of the `PPA` problem
`SqrtNegOneOrFactor N` is a proper factor of `N`. -/
theorem SqrtNegOneOrFactor_factor_of_not_isSquare_neg_one {N : ℕ} {w : List Bool}
    (hN4 : N % 4 = 1) (hN1 : 1 < N) (hnsq : ¬ IsSquare (-1 : ZMod N))
    (hw : SqrtNegOneOrFactor N w) : NontrivialFactorRel N w := by
  simp only [SqrtNegOneOrFactor, hN4, hN1, and_self, ↓reduceIte] at hw
  obtain ⟨x, rfl, hfac | ⟨-, hsq⟩⟩ := hw
  · exact ⟨x, rfl, hfac⟩
  · exfalso
    have h0 : ((x ^ 2 + 1 : ℕ) : ZMod N) = 0 :=
      (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) N).2 (Nat.dvd_of_mod_eq_zero hsq)
    push_cast at h0
    exact hnsq ⟨(x : ZMod N), by rw [← sq, eq_neg_of_add_eq_zero_left h0]⟩

/-- If `N ≡ 1 [MOD 4]` is divisible by a prime `q ≡ 3 [MOD 4]`, then `-1` has no square root modulo
`N`, so every solution of the `PPA` problem `SqrtNegOneOrFactor N` is a proper factor of `N`. -/
theorem SqrtNegOneOrFactor_factor_of_dvd_prime_mod_four_eq_three {N q : ℕ} {w : List Bool}
    (hN4 : N % 4 = 1) (hN1 : 1 < N) (hq : q.Prime) (hq3 : q % 4 = 3) (hqN : q ∣ N)
    (hw : SqrtNegOneOrFactor N w) : NontrivialFactorRel N w := by
  refine SqrtNegOneOrFactor_factor_of_not_isSquare_neg_one hN4 hN1 (fun ⟨r, hr⟩ => ?_) hw
  have : Fact q.Prime := ⟨hq⟩
  have hsq : IsSquare (-1 : ZMod q) :=
    ⟨ZMod.castHom hqN (ZMod q) r,
      by simpa [map_neg, map_one, map_mul] using (congrArg (ZMod.castHom hqN (ZMod q)) hr)⟩
  exact (ZMod.exists_sq_eq_neg_one_iff (p := q)).1 hsq hq3

/-- **Deterministic `PPA` witness for Blum integer factoring**: for any Blum modulus `N = p * q`
(`p, q` primes with `p ≡ q ≡ 3 [MOD 4]`), every solution of `SqrtNegOneOrFactor (p * q)` encodes
either `p` or `q`. -/
theorem SqrtNegOneOrFactor_factor_of_blum {p q : ℕ} {w : List Bool}
    (hp : p.Prime) (hq : q.Prime) (hp3 : p % 4 = 3) (hq3 : q % 4 = 3)
    (hw : SqrtNegOneOrFactor (p * q) w) : w = encNat p ∨ w = encNat q := by
  have hN1 : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
  obtain ⟨d, rfl, hd1, hdN, k, hk⟩ :=
    SqrtNegOneOrFactor_factor_of_dvd_prime_mod_four_eq_three (by rw [Nat.mul_mod, hp3, hq3]) hN1
      hp hp3 (dvd_mul_right p q) hw
  have hk1 : 1 < k := by nlinarith
  rcases Cslib.Crypto.mul_eq_mul_primes_cases hp hq hd1 hk1 hk.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

end SqrtNegOnePPA

end Cslib.Complexity
