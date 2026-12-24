/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Leveled
public import CslibFrontier.Foundations.Data.Polynomial.ModulusAmplifier
public import CslibFrontier.Init

import CslibFrontier.Computability.Circuit.Formula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting Polynomials and Homomorphic BFV Digit Extraction

Prime-power lowest-digit-retention (lifting) polynomials and iterative homomorphic BFV digit
extraction (`m mod p ^ (e + r) ↦ ⌊m / p ^ r⌋ mod p ^ e`), built on
`CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean` and reusing Beigel–Tarui modulus
amplification from `CslibFrontier/Foundations/Data/Polynomial/ModulusAmplifier.lean` (background:
[BeigelTarui1994], [FanVercauteren2012], [GentryHaleviSmart2012b], [Toda1991]):

1. **Lifting polynomial** (`digitLiftPoly`): for a prime `p` and precision `ℓ`, defines
   `∑ c ∈ range p, C c * (parityAmplifier ℓ).comp ((X - C c) ^ (p - 1))`, proves congruence
   `eval x ≡ x % p [ZMOD p ^ ℓ]` (`eval_digitLiftPoly_modEq`), degree bound
   `≤ (2 * ℓ - 1) * (p - 1)` (`natDegree_digitLiftPoly_le`), and ring-homomorphism evaluation into
   `ZMod (p ^ ℓ)` (`map_eval₂_digitLiftPoly`).
2. **Exact plaintext-modulus division** (`bfvDivPlain_phase`): under `p * t' ∣ q`, a BFV phase for
   `p * plainLift m'` modulo `p * t'` is directly a BFV phase for `m'` modulo `t'` with the exact
   same integer noise `v`.
3. **Homomorphic polynomial circuits and digit extraction** (`polyEvalCircuit`, `hornerNoise`,
   `bfvDigitExtract`, `bfvDigitExtractNoise`): compiles integer polynomials via Horner's rule into
   `Cslib.Circuits.Circuit (circuitSignature d t 0) 1 1` and iterates `r` digit-stripping steps,
   proving `bfvDigitExtract_phase_and_noise_le` and `bfvDigitExtract_decrypt_eq`.

## Scope

All results are deterministic algebraic and worst-case `ℓ_∞` noise bounds. Using Beigel–Tarui
`Polynomial.parityAmplifier` (`CslibFrontier/Foundations/Data/Polynomial/ModulusAmplifier.lean`)
gives degree at most `(2 * ℓ - 1) * (p - 1)` for any prime `p` (including `p = 2` without a
separate definition); tighter Chen–Han lowest-digit-removal polynomials of degree
`(ℓ - 1) * (p - 1) + 1`, baby-step / giant-step polynomial evaluation, linear `CoeffToSlot` /
`SlotToCoeff` layers, non-constant packed prime-power CRT slots, RNS variants, security reductions,
and runtime certificates are out of scope. `bfvDigitExtract` acts on constant plaintexts `u • 1`
under `p ^ (e + r) ∣ q`, while `map_eval₂_digitLiftPoly` holds for every ring homomorphism into
`ZMod (p ^ ℓ)`. This module complements
`CslibFrontier/Foundations/Data/Polynomial/ModulusAmplifier.lean`
(which supplies the `MOD_p` indicator), `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean`
(general BFV circuit evaluation), and `CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaise.lean`
(approximate CKKS bootstrapping linear layers).
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.digitLiftPoly`: integer lowest-digit-retention polynomial modulo `p ^ ℓ`
  built from `Polynomial.parityAmplifier`.
* `Cslib.Crypto.RLWE.BFV.polyEvalCircuit`: `Circuit (circuitSignature d t 0) 1 1` compiling an
  integer polynomial via Horner's rule.
* `Cslib.Crypto.RLWE.BFV.hornerNoise`: computable worst-case `ℓ_∞` noise bound for Horner
  evaluation of a degree-`n` polynomial, calling `noiseInterpretation` directly.
* `Cslib.Crypto.RLWE.BFV.bfvDigitExtract`: `r`-step iterative BFV digit extraction reducing a
  constant plaintext `u mod p ^ (e + r)` to `u / p ^ r mod p ^ e`.
* `Cslib.Crypto.RLWE.BFV.bfvDigitExtractNoise`: computable worst-case `ℓ_∞` noise bound for
  `bfvDigitExtract`, obtained by composing `hornerNoise` at `natDegree_digitLiftPoly_le`'s bound
  across `r` steps.

## Main results

* `Cslib.Crypto.RLWE.BFV.eval_digitLiftPoly_modEq`: for prime `p`,
  `(digitLiftPoly p ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ]`.
* `Cslib.Crypto.RLWE.BFV.natDegree_digitLiftPoly_le`:
  `(digitLiftPoly p ℓ).natDegree ≤ (2 * ℓ - 1) * (p - 1)`.
* `Cslib.Crypto.RLWE.BFV.map_eval₂_digitLiftPoly`: for prime `p` and any ring homomorphism
  `φ : R →+* ZMod (p ^ ℓ)`, `φ (eval₂ (Int.castRingHom R) x (digitLiftPoly p ℓ))` equals
  `((φ x).val % p : ℕ)` in `ZMod (p ^ ℓ)`.
* `Cslib.Crypto.RLWE.BFV.bfvDivPlain_phase`: zero-noise BFV plaintext-modulus division from
  `p * t'` to `t'` when `p * t' ∣ q`.
* `Cslib.Crypto.RLWE.BFV.eval_polyEvalCircuit_plain`: `polyEvalCircuit` evaluates to
  `Polynomial.eval₂ (Int.castRingHom _) (x 0) f` under `plainInterpretation`.
* `Cslib.Crypto.RLWE.BFV.eval_polyEvalCircuit_noise`: `polyEvalCircuit` evaluates to
  `hornerNoise d t q P (B 0) f.natDegree` under `noiseInterpretation`.
* `Cslib.Crypto.RLWE.BFV.hornerNoise_mono`: `hornerNoise` is monotone in its degree argument.
* `Cslib.Crypto.RLWE.BFV.bfvDigitExtract_phase_and_noise_le`: phase invariant and noise bound (at
  most `bfvDigitExtractNoise`) for `bfvDigitExtract` on `((u : ZMod (p ^ (e + r))) • 1)`.
* `Cslib.Crypto.RLWE.BFV.bfvDigitExtract_decrypt_eq`: decryption correctness of `bfvDigitExtract`
  to `((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1` when `2 * p ^ e * bfvDigitExtractNoise ... < q` (in
  particular, `u = m * p ^ r + err` with `err < p ^ r` recovers `m mod p ^ e`).

## References

Background references only.

* [R. Beigel and J. Tarui, *On ACC*][BeigelTarui1994], Computational Complexity 4, 1994.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012, LNCS 7417, pp. 850–867, Springer, 2012.
* [S. Toda, *PP is as hard as the polynomial-time hierarchy*][Toda1991], SIAM J. Comput. 20(5),
  1991.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Circuits Cslib.Crypto.RLWE Polynomial

/-! ### Prime-Power Lifting Polynomials -/

/-- Explicit integer lowest-digit-retention polynomial modulo `p ^ ℓ` built from
`Polynomial.parityAmplifier`. -/
@[expose] noncomputable def digitLiftPoly (p ℓ : ℕ) : Polynomial ℤ :=
  ∑ c ∈ Finset.range p, Polynomial.C (c : ℤ) *
    (Polynomial.parityAmplifier ℓ).comp ((Polynomial.X - Polynomial.C (c : ℤ)) ^ (p - 1))

/-- For a prime `p`, `digitLiftPoly p ℓ` retains the least-significant base-`p` digit modulo
`p ^ ℓ`: `(digitLiftPoly p ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ]`. -/
theorem eval_digitLiftPoly_modEq {p : ℕ} (hp : p.Prime) (ℓ : ℕ) (x : ℤ) :
    (digitLiftPoly p ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ] := by
  have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  let r : ℕ := (x % p).toNat
  have hr_eq : (r : ℤ) = x % p := Int.toNat_of_nonneg (Int.emod_nonneg x hp_pos.ne')
  have hr_lt : r < p := by
    have := Int.emod_lt_of_pos x hp_pos
    omega
  rw [digitLiftPoly, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom]
  have hterm : ∀ c ∈ Finset.range p,
      (C (c : ℤ) * (parityAmplifier ℓ).comp ((X - C (c : ℤ)) ^ (p - 1))).eval x ≡
        (if c = r then (c : ℤ) else 0) [ZMOD (p : ℤ) ^ ℓ] := by
    intro c hc
    have hc_lt : c < p := Finset.mem_range.mp hc
    simp only [eval_mul, eval_C, eval_comp, eval_pow, eval_sub, eval_X]
    have h1 := one_sub_parityAmplifier_eval_pow_modEq hp ℓ (x - c)
    have hind : (parityAmplifier ℓ).eval ((x - c) ^ (p - 1)) ≡
        (if (x - c) % p ≠ 0 then (0 : ℤ) else 1) [ZMOD (p : ℤ) ^ ℓ] := by
      have hsub := Int.ModEq.sub_left 1 h1
      rw [sub_sub_cancel] at hsub
      split_ifs at hsub ⊢ <;> simpa using hsub
    have hiff : (x - c) % p = 0 ↔ c = r := by
      rw [Int.sub_emod, Int.emod_eq_of_lt (Int.natCast_nonneg c) (Int.ofNat_lt.mpr hc_lt),
        ← hr_eq]
      constructor
      · intro h0
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      · rintro rfl; simp
    have hmul := Int.ModEq.mul_left (c : ℤ) hind
    by_cases hcr : c = r
    · subst hcr
      have h0 := hiff.mpr rfl
      simpa [h0] using hmul
    · have h0 : (x - c) % p ≠ 0 := mt hiff.mp hcr
      simpa [hcr, h0] using hmul
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff, Int.cast_sum]
  trans ∑ c ∈ Finset.range p, ((if c = r then (c : ℤ) else 0 : ℤ) : ZMod (p ^ ℓ))
  · exact Finset.sum_congr rfl fun c hc =>
      (ZMod.intCast_eq_intCast_iff _ _ (p ^ ℓ)).mpr (by simpa [Nat.cast_pow] using hterm c hc)
  · simp only [apply_ite (Int.cast (R := ZMod (p ^ ℓ))), Int.cast_zero, Int.cast_natCast,
      Finset.sum_ite_eq', Finset.mem_range.mpr hr_lt, ↓reduceIte, ← hr_eq]

/-- The degree of `digitLiftPoly p ℓ` is at most `(2 * ℓ - 1) * (p - 1)`. -/
theorem natDegree_digitLiftPoly_le (p ℓ : ℕ) :
    (digitLiftPoly p ℓ).natDegree ≤ (2 * ℓ - 1) * (p - 1) := by
  refine (natDegree_sum_le (Finset.range p) _).trans ((Finset.fold_max_le _).mpr
    ⟨Nat.zero_le _, fun c _ => ?_⟩)
  calc (C (c : ℤ) * (parityAmplifier ℓ).comp ((X - C (c : ℤ)) ^ (p - 1))).natDegree
      ≤ (C (c : ℤ)).natDegree +
          ((parityAmplifier ℓ).comp ((X - C (c : ℤ)) ^ (p - 1))).natDegree := natDegree_mul_le
    _ ≤ 0 + (parityAmplifier ℓ).natDegree * ((X - C (c : ℤ)) ^ (p - 1)).natDegree := by
        rw [natDegree_C]; exact Nat.add_le_add_left natDegree_comp_le 0
    _ ≤ (2 * ℓ - 1) * (p - 1) := by
        rw [zero_add]
        refine Nat.mul_le_mul (natDegree_parityAmplifier_le ℓ) ?_
        have hlin : (X - C (c : ℤ)).natDegree ≤ 1 := by
          refine (natDegree_sub_le X (C (c : ℤ))).trans ?_
          simp
        exact (natDegree_pow_le (n := p - 1)).trans
          (by simpa using Nat.mul_le_mul_left (p - 1) hlin)

/-- Evaluating `digitLiftPoly p ℓ` in any commutative ring `R` and applying a ring homomorphism
`φ : R →+* ZMod (p ^ ℓ)` returns `((φ x).val % p : ℕ)` in `ZMod (p ^ ℓ)`. -/
theorem map_eval₂_digitLiftPoly {R : Type*} [CommRing R] {p ℓ : ℕ} (hp : p.Prime)
    (φ : R →+* ZMod (p ^ ℓ)) (x : R) :
    φ (eval₂ (Int.castRingHom R) x (digitLiftPoly p ℓ)) = (((φ x).val % p : ℕ) : ZMod (p ^ ℓ)) := by
  have : NeZero (p ^ ℓ) := ⟨pow_ne_zero ℓ hp.ne_zero⟩
  rw [hom_eval₂, show φ.comp (Int.castRingHom R) = Int.castRingHom (ZMod (p ^ ℓ)) from
    Subsingleton.elim _ _]
  conv_lhs => rw [← ZMod.natCast_zmod_val (φ x), ← Int.cast_natCast (R := ZMod (p ^ ℓ))]
  have hev : eval₂ (Int.castRingHom (ZMod (p ^ ℓ))) (((φ x).val : ℤ) : ZMod (p ^ ℓ))
      (digitLiftPoly p ℓ) =
      (((digitLiftPoly p ℓ).eval ((φ x).val : ℤ) : ℤ) : ZMod (p ^ ℓ)) := by
    have h := (hom_eval₂ (digitLiftPoly p ℓ) (RingHom.id ℤ) (Int.castRingHom (ZMod (p ^ ℓ)))
      ((φ x).val : ℤ)).symm
    simpa only [RingHom.comp_id, Int.coe_castRingHom, eval] using h
  rw [hev, (ZMod.intCast_eq_intCast_iff _ _ _).mpr (eval_digitLiftPoly_modEq hp ℓ ((φ x).val : ℤ))]
  norm_cast

/-! ### Exact Plaintext-Modulus Division -/

/-- When `p * t' ∣ q`, a BFV phase encrypting `castPoly ((p : ℤ) • plainLift m')` modulo `p * t'`
is directly a BFV phase encrypting `m'` modulo `t'` with the exact same noise `v`. -/
theorem bfvDivPlain_phase {d p t' q : ℕ} [NeZero t'] (hdvd : p * t' ∣ q)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m' : Negacyclic (ZMod t') d)
    (v : Negacyclic ℤ d)
    (hph : PhaseRel (p * t') s ct (plainLift (castPoly (q := p * t') ((p : ℤ) • plainLift m'))) v) :
    PhaseRel t' s ct (plainLift m') v := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [zero_mul, zero_dvd_iff] at hdvd
    subst hdvd
    simpa [PhaseRel, delta] using hph
  have : NeZero (p * t') := ⟨Nat.mul_ne_zero hp.ne' (NeZero.ne t')⟩
  have hdelta : p * delta q (p * t') = delta q t' := by
    obtain ⟨k, rfl⟩ := hdvd
    rw [delta, delta, Nat.mul_div_right k (Nat.mul_pos hp (NeZero.pos t')),
      show p * t' * k = t' * (p * k) by ring, Nat.mul_div_right _ (NeZero.pos t')]
  have hlift : plainLift (castPoly (q := p * t') ((p : ℤ) • plainLift m')) =
      (p : ℤ) • plainLift m' := by
    ext i
    simp only [coeffs_plainLift, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
      Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Int.cast_natCast, ← Nat.cast_mul]
    rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hp)]
  rw [PhaseRel, hlift, ← mul_smul, ← Nat.cast_mul, mul_comm, hdelta] at hph
  exact hph

/-! ### Horner Polynomial Circuits and BFV Digit Extraction -/

private def hornerFormula (d t : ℕ) : List ℤ → Formula (circuitSignature d t 0) 1
  | [] => .gate (.arith (.const 0)) Fin.elim0
  | [a] => .gate (.arith (.const (a : Negacyclic (ZMod t) d))) Fin.elim0
  | a :: cs =>
      .gate (.arith .add) ![.gate (.arith (.const (a : Negacyclic (ZMod t) d))) Fin.elim0,
        .gate (.arith .mul) ![.input 0, hornerFormula d t cs]]

/-- Single-input, single-output BFV circuit compiling `f : Polynomial ℤ` via Horner's rule. -/
noncomputable def polyEvalCircuit (d t : ℕ) (f : Polynomial ℤ) :
    Circuit (circuitSignature d t 0) 1 1 :=
  (hornerFormula d t ((List.range (f.natDegree + 1)).map f.coeff)).toCircuit

private theorem eval_hornerFormula_plain (d t : ℕ) (cs : List ℤ)
    (x : Fin 1 → Negacyclic (ZMod t) d) :
    (hornerFormula d t cs).eval (plainInterpretation Fin.elim0) x =
      cs.foldr (fun (a : ℤ) acc => (a : Negacyclic (ZMod t) d) + x 0 * acc) 0 := by
  induction cs with
  | nil => simp [hornerFormula, plainInterpretation, arithInterpretation]
  | cons a cs ih =>
    cases cs with
    | nil => simp [hornerFormula, plainInterpretation, arithInterpretation]
    | cons b cs' =>
      simp only [hornerFormula, Formula.eval, plainInterpretation, arithInterpretation,
        arithInterpretationWith_add, arithInterpretationWith_const, arithInterpretationWith_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, List.foldr_cons,
        id_eq]
      rw [ih, List.foldr_cons]

private theorem foldr_map_coeff_range (d t : ℕ) (f : Polynomial ℤ) (y : Negacyclic (ZMod t) d) :
    ∀ n s : ℕ, ((List.range n).map fun i => f.coeff (i + s)).foldr
        (fun (a : ℤ) acc => (a : Negacyclic (ZMod t) d) + y * acc) 0 =
      ∑ i ∈ Finset.range n, (f.coeff (i + s) : Negacyclic (ZMod t) d) * y ^ i
  | 0, _ => by simp
  | n + 1, s => by
      rw [List.range_succ_eq_map, List.map_cons, List.foldr_cons, List.map_map,
        Finset.sum_range_succ', Nat.zero_add, pow_zero, mul_one, add_comm]
      congr 1
      have hmap : ((List.range n).map ((fun i => f.coeff (i + s)) ∘ (· + 1))) =
          (List.range n).map fun i => f.coeff (i + (s + 1)) := by
        congr 1; funext i; dsimp; congr 1; omega
      rw [hmap, foldr_map_coeff_range d t f y n (s + 1), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show i + (s + 1) = i + 1 + s by omega, pow_succ']; ring

/-- Under `plainInterpretation`, `polyEvalCircuit d t f` evaluates `f` at `x 0` via
`Polynomial.eval₂ (Int.castRingHom _)`. -/
theorem eval_polyEvalCircuit_plain (d t : ℕ) (f : Polynomial ℤ)
    (x : Fin 1 → Negacyclic (ZMod t) d) (j : Fin 1) :
    (polyEvalCircuit d t f).eval (plainInterpretation Fin.elim0) x j =
      eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) (x 0) f := by
  rw [polyEvalCircuit, Formula.eval_toCircuit, eval_hornerFormula_plain,
    show ((List.range (f.natDegree + 1)).map f.coeff) =
      (List.range (f.natDegree + 1)).map fun i => f.coeff (i + 0) by simp,
    foldr_map_coeff_range, eval₂_eq_sum_range]
  simp

/-- Computable worst-case `ℓ_∞` noise bound for Horner evaluation of a degree-`n` polynomial on an
input ciphertext of noise at most `B`, calling `noiseInterpretation` directly. -/
@[expose] def hornerNoise (d t q : ℕ) (P : LeveledParams q) (B : ℕ) : ℕ → ℕ
  | 0 => noiseInterpretation (d := d) (t := t) (m := 0) P (.arith (.const 0)) Fin.elim0
  | n + 1 =>
      noiseInterpretation (d := d) (t := t) (m := 0) P (.arith .add)
        ![noiseInterpretation (d := d) (t := t) (m := 0) P (.arith (.const 0)) Fin.elim0,
          noiseInterpretation (d := d) (t := t) (m := 0) P (.arith .mul)
            ![B, hornerNoise d t q P B n]]

private theorem eval_hornerFormula_noise {d t q : ℕ} (P : LeveledParams q) (B : Fin 1 → ℕ)
    (a : ℤ) (cs : List ℤ) :
    (hornerFormula d t (a :: cs)).eval (noiseInterpretation P) B =
      hornerNoise d t q P (B 0) cs.length := by
  induction cs generalizing a with
  | nil => simp [hornerFormula, hornerNoise, noiseInterpretation]
  | cons b cs ih =>
      simp only [hornerFormula, Formula.eval, hornerNoise, List.length_cons,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        noiseInterpretation, ih b]

/-- Under `noiseInterpretation`, `polyEvalCircuit d t f` evaluates to `hornerNoise` at degree
`f.natDegree`. -/
theorem eval_polyEvalCircuit_noise {d t q : ℕ} (P : LeveledParams q) (f : Polynomial ℤ)
    (B : Fin 1 → ℕ) (j : Fin 1) :
    (polyEvalCircuit d t f).eval (noiseInterpretation P) B j =
      hornerNoise d t q P (B 0) f.natDegree := by
  rw [polyEvalCircuit, Formula.eval_toCircuit, List.range_succ_eq_map, List.map_cons,
    eval_hornerFormula_noise, List.length_map, List.length_map, List.length_range]

private theorem hornerNoise_le_succ {d t q : ℕ} (P : LeveledParams q) (B : ℕ) :
    ∀ n : ℕ, hornerNoise d t q P B n ≤ hornerNoise d t q P B (n + 1)
  | 0 => Nat.zero_le _
  | n + 1 => by
      have ih := hornerNoise_le_succ (d := d) (t := t) P B n
      simp only [hornerNoise, noiseInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_add] at ih ⊢
      refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.floor_mono ?_) _) _
      simp only [tensorNoiseBound, scaledProdNoiseBound] at ih ⊢
      gcongr

/-- `hornerNoise` is monotone in its degree parameter. -/
theorem hornerNoise_mono {d t q : ℕ} (P : LeveledParams q) (B : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    hornerNoise d t q P B n₁ ≤ hornerNoise d t q P B n₂ :=
  monotone_nat_of_le_succ (hornerNoise_le_succ P B) h

private noncomputable def bfvStripLowestDigit (d q p k : ℕ) (P : LeveledParams q)
    (rlk : KeySwitchKey d q P.ksLen) (ct : Ciphertext d q) : Ciphertext d q :=
  (polyEvalCircuit d (p ^ (k + 1)) (Polynomial.X - digitLiftPoly p (k + 1))).eval
    (ctInterpretation P Fin.elim0 rlk Fin.elim0) ![ct] 0

/-- Iterative `r`-step BFV digit extraction reducing a constant plaintext `u mod p ^ (e + r)` to
`u / p ^ r mod p ^ e`. -/
noncomputable def bfvDigitExtract (d q p e : ℕ) :
    ℕ → (P : LeveledParams q) → KeySwitchKey d q P.ksLen → Ciphertext d q → Ciphertext d q
  | 0, _, _, ct => ct
  | r + 1, P, rlk, ct =>
      bfvDigitExtract d q p e r P rlk (bfvStripLowestDigit d q p (e + r) P rlk ct)

/-- Computable worst-case `ℓ_∞` noise bound for `bfvDigitExtract`, obtained by composing
`hornerNoise` at the degree bound `max 1 ((2 * (e + r + 1) - 1) * (p - 1))` across `r` steps. -/
@[expose] def bfvDigitExtractNoise (d q p e : ℕ) : ℕ → LeveledParams q → ℕ → ℕ
  | 0, _, B_in => B_in
  | r + 1, P, B_in =>
      bfvDigitExtractNoise d q p e r P
        (hornerNoise d (p ^ (e + r + 1)) q P B_in (max 1 ((2 * (e + r + 1) - 1) * (p - 1))))

private theorem castPoly_smul_plainLift_nat (d p t' u : ℕ) :
    castPoly (q := p * t')
        ((p : ℤ) • plainLift (((u : ℕ) : ZMod t') • (1 : Negacyclic (ZMod t') d))) =
      ((p * u : ℕ) : ZMod (p * t')) • (1 : Negacyclic (ZMod (p * t')) d) := by
  ext i
  simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_smul,
    coeffs_plainLift, Negacyclic.coeffs_one, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, mul_one, Int.cast_mul, Int.cast_natCast]
    have hmod : p * ((u : ZMod t').val) = p * (u % t') := by rw [ZMod.val_natCast]
    rw [← Nat.cast_mul, hmod]
    conv_rhs => rw [← Nat.mod_add_div u t']
    simp only [mul_add, Nat.cast_add, Nat.cast_mul]
    rw [show (p : ZMod (p * t')) * ((t' : ZMod (p * t')) * ((u / t' : ℕ) : ZMod (p * t'))) =
      ((p * t' : ℕ) : ZMod (p * t')) * ((u / t' : ℕ) : ZMod (p * t')) by push_cast; ring,
      ZMod.natCast_self, zero_mul, add_zero]
  · simp only [hi, ↓reduceIte, mul_zero, ZMod.val_zero, Nat.cast_zero, Int.cast_zero]

private theorem eval₂_strip_const (d p k u : ℕ) (hp : p.Prime) :
    eval₂ (Int.castRingHom (Negacyclic (ZMod (p ^ (k + 1))) d))
        ((u : ZMod (p ^ (k + 1))) • (1 : Negacyclic (ZMod (p ^ (k + 1))) d))
        (X - digitLiftPoly p (k + 1)) =
      ((p * (u / p) : ℕ) : ZMod (p ^ (k + 1))) • (1 : Negacyclic (ZMod (p ^ (k + 1))) d) := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcast : ∀ z : ℤ, ((z : ZMod (p ^ (k + 1))) • (1 : Negacyclic (ZMod (p ^ (k + 1))) d)) =
      Int.castRingHom (Negacyclic (ZMod (p ^ (k + 1))) d) z := fun z => by
    ext i
    simp [Negacyclic.coeffs_one]
  have hev := (hom_eval₂ (X - digitLiftPoly p (k + 1)) (RingHom.id ℤ)
    (Int.castRingHom (Negacyclic (ZMod (p ^ (k + 1))) d)) (u : ℤ)).symm
  simp only [RingHom.comp_id, eval₂_id] at hev
  rw [← Int.cast_natCast u, hcast, hev, ← hcast, eval_sub, eval_X]
  congr 1
  simp only [Int.cast_sub, Int.cast_natCast]
  rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr (eval_digitLiftPoly_modEq hp (k + 1) u),
    sub_eq_iff_eq_add, ← Int.natCast_emod, Int.cast_natCast, ← Nat.cast_add, Nat.div_add_mod]

/-- Phase invariant and worst-case `ℓ_∞` noise bound for `bfvDigitExtract`: for prime `p`,
`p ^ (e + r) ∣ q`, and a valid relinearization key, `bfvDigitExtract` maps an encryption of
`((u : ZMod (p ^ (e + r))) • 1)` with noise at most `B_in` to an encryption of
`((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1` with noise at most
`bfvDigitExtractNoise d q p e r P B_in`. -/
theorem bfvDigitExtract_phase_and_noise_le {d q p e : ℕ} [NeZero q] (hp : p.Prime)
    (P : LeveledParams q) (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q P.ksLen)
    (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
    (hs : ∀ i, |s.coeffs i| ≤ P.secretBd)
    (hrlk : IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ P.kskBd) :
    ∀ (r u B_in : ℕ) (ct : Ciphertext d q), p ^ (e + r) ∣ q →
      (∃ v : Negacyclic ℤ d,
        PhaseRel (p ^ (e + r)) (castPoly s) ct
          (plainLift ((u : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))) v ∧
        ∀ i, |v.coeffs i| ≤ B_in) →
      ∃ v_out : Negacyclic ℤ d,
        PhaseRel (p ^ e) (castPoly s) (bfvDigitExtract d q p e r P rlk ct)
          (plainLift (((u / p ^ r : ℕ) : ZMod (p ^ e)) • (1 : Negacyclic (ZMod (p ^ e)) d)))
          v_out ∧
        ∀ i, |v_out.coeffs i| ≤ bfvDigitExtractNoise d q p e r P B_in
  | 0, u, B_in, ct, _, hin => by simpa [bfvDigitExtract, bfvDigitExtractNoise] using hin
  | r + 1, u, B_in, ct, hdvd, hin => by
      have : NeZero (p ^ (e + r + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have : NeZero (p ^ (e + r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have hkeys : P.ValidKeys Fin.elim0 s rlk e_rlk Fin.elim0 Fin.elim0 :=
        ⟨hs, hrlk, he_rlk, fun j => j.elim0, fun j => j.elim0⟩
      let c_sub := polyEvalCircuit d (p ^ (e + r + 1)) (X - digitLiftPoly p (e + r + 1))
      have hin1 : ∀ idx : Fin 1, ∃ v : Negacyclic ℤ d,
          PhaseRel (p ^ (e + r + 1)) (castPoly s) ((![ct] : Fin 1 → Ciphertext d q) idx)
            (plainLift ((![((u : ZMod (p ^ (e + r + 1))) • 1)] :
              Fin 1 → Negacyclic (ZMod (p ^ (e + r + 1))) d) idx)) v ∧
          ∀ i, |v.coeffs i| ≤ (![B_in] : Fin 1 → ℕ) idx := fun idx => by
        fin_cases idx; exact hin
      obtain ⟨v', hp', hv'⟩ := program_trace_phase_and_noise_le (t := p ^ (e + r + 1)) P Fin.elim0
        hkeys hin1 c_sub.program (c_sub.outputs 0)
      have hev : c_sub.program.trace (plainInterpretation Fin.elim0)
            ![((u : ZMod (p ^ (e + r + 1))) • 1)] (c_sub.outputs 0) =
          ((p * (u / p) : ℕ) : ZMod (p ^ (e + r + 1))) • 1 := by
        change c_sub.eval (plainInterpretation Fin.elim0) _ 0 = _
        rw [eval_polyEvalCircuit_plain, Matrix.cons_val_zero, eval₂_strip_const d p (e + r) u hp]
      rw [hev] at hp'
      have hpow : p ^ (e + r + 1) = p * p ^ (e + r) := by rw [pow_succ']
      have hdvd' : p * p ^ (e + r) ∣ q := hpow ▸ hdvd
      have hmlift : plainLift (((p * (u / p) : ℕ) : ZMod (p ^ (e + r + 1))) •
            (1 : Negacyclic (ZMod (p ^ (e + r + 1))) d)) =
          plainLift (((p * (u / p) : ℕ) : ZMod (p * p ^ (e + r))) •
            (1 : Negacyclic (ZMod (p * p ^ (e + r))) d)) := by
        ext i
        simp only [coeffs_plainLift, Negacyclic.coeffs_smul, Negacyclic.coeffs_one, Pi.smul_apply,
          smul_eq_mul]
        split_ifs
        · simp only [mul_one, ZMod.val_natCast, hpow]
        · simp only [mul_zero, ZMod.val_zero]
      have hp_cast : PhaseRel (p * p ^ (e + r)) (castPoly s)
          (bfvStripLowestDigit d q p (e + r) P rlk ct)
          (plainLift (((p * (u / p) : ℕ) : ZMod (p * p ^ (e + r))) •
            (1 : Negacyclic (ZMod (p * p ^ (e + r))) d))) v' := by
        rw [hmlift, PhaseRel] at hp'
        rw [PhaseRel, ← congrArg (delta q) hpow]
        exact hp'
      rw [← castPoly_smul_plainLift_nat d p (p ^ (e + r)) (u / p)] at hp_cast
      have hp_div : PhaseRel (p ^ (e + r)) (castPoly s) (bfvStripLowestDigit d q p (e + r) P rlk ct)
          (plainLift (((u / p : ℕ) : ZMod (p ^ (e + r))) • 1)) v' :=
        bfvDivPlain_phase hdvd' (castPoly s) _ _ v' hp_cast
      have hdeg : (X - digitLiftPoly p (e + r + 1)).natDegree ≤
          max 1 ((2 * (e + r + 1) - 1) * (p - 1)) :=
        (natDegree_sub_le _ _).trans (max_le_max natDegree_X_le (natDegree_digitLiftPoly_le p _))
      have hv_step : ∀ i, |v'.coeffs i| ≤
          hornerNoise d (p ^ (e + r + 1)) q P B_in (max 1 ((2 * (e + r + 1) - 1) * (p - 1))) := by
        intro i
        refine (hv' i).trans (Nat.cast_le.mpr ?_)
        change c_sub.eval (noiseInterpretation P) ![B_in] 0 ≤ _
        rw [eval_polyEvalCircuit_noise, Matrix.cons_val_zero]
        exact hornerNoise_mono P B_in hdeg
      obtain ⟨v_out, hp_out, hv_out⟩ := bfvDigitExtract_phase_and_noise_le hp P s rlk e_rlk hs hrlk
        he_rlk r (u / p) _ _ (dvd_trans (dvd_mul_left _ p) hdvd') ⟨v', hp_div, hv_step⟩
      refine ⟨v_out, ?_, hv_out⟩
      simpa only [bfvDigitExtract, Nat.div_div_eq_div_mul, ← pow_succ'] using hp_out

/-- Decryption correctness of `bfvDigitExtract`: for prime `p`, `p ^ (e + r) ∣ q`, valid
relinearization key, and `2 * p ^ e * bfvDigitExtractNoise d q p e r P B_in < q`, `bfvDigitExtract`
decrypts to `((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1` modulo `p ^ e`. In particular, writing
`u = m * p ^ r + err` with `err < p ^ r` recovers `((m : ZMod (p ^ e)) • 1)`. -/
theorem bfvDigitExtract_decrypt_eq {d q p e r u B_in : ℕ} (hp : p.Prime)
    (P : LeveledParams q) (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q P.ksLen)
    (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
    (hs : ∀ i, |s.coeffs i| ≤ P.secretBd)
    (hrlk : IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ P.kskBd)
    (hdvd : p ^ (e + r) ∣ q) (ct : Ciphertext d q)
    (hin : ∃ v : Negacyclic ℤ d,
      PhaseRel (p ^ (e + r)) (castPoly s) ct
        (plainLift ((u : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))) v ∧
      ∀ i, |v.coeffs i| ≤ B_in)
    (hdec : 2 * p ^ e * bfvDigitExtractNoise d q p e r P B_in < q) :
    decrypt (p ^ e) (castPoly s) (bfvDigitExtract d q p e r P rlk ct) =
      ((u / p ^ r : ℕ) : ZMod (p ^ e)) • (1 : Negacyclic (ZMod (p ^ e)) d) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  obtain ⟨v_out, hp_out, hv_out⟩ := bfvDigitExtract_phase_and_noise_le hp P s rlk e_rlk hs hrlk
    he_rlk r u B_in ct hdvd hin
  have hmod : q % p ^ e = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow p (Nat.le_add_right e r)) hdvd)
  refine decrypt_correct_of_nat_bound _ _ _ v_out hp_out hv_out ?_
  rw [hmod, zero_mul, add_zero, ← mul_assoc]
  exact hdec

/-! ### Independent Boundary Witnesses -/

-- Concrete checks of `digitLiftPoly` at `p = 2, ℓ = 3` (`mod 8`) and `p = 3, ℓ = 2` (`mod 9`):
-- the 5 evaluation conjuncts expand `digitLiftPoly` and `parityAmplifier` directly (without
-- `eval_digitLiftPoly_modEq`); the 2 degree conjuncts instantiate `natDegree_digitLiftPoly_le`.
private example :
    (digitLiftPoly 2 3).eval 6 ≡ 0 [ZMOD 8] ∧
    (digitLiftPoly 2 3).eval 5 ≡ 1 [ZMOD 8] ∧
    (digitLiftPoly 2 3).natDegree ≤ 5 ∧
    (digitLiftPoly 3 2).eval 8 ≡ 2 [ZMOD 9] ∧
    (digitLiftPoly 3 2).eval 4 ≡ 1 [ZMOD 9] ∧
    (digitLiftPoly 3 2).eval 6 ≡ 0 [ZMOD 9] ∧
    (digitLiftPoly 3 2).natDegree ≤ 6 := by
  refine ⟨?_, ?_, natDegree_digitLiftPoly_le 2 3, ?_, ?_, ?_, natDegree_digitLiftPoly_le 3 2⟩
  all_goals
    simp only [digitLiftPoly, parityAmplifier, parityKernel, paritySeriesAux, Finset.sum_range_succ,
      Finset.sum_range_zero, eval_add, eval_mul, eval_C, eval_comp, eval_pow, eval_sub, eval_X,
      eval_one, eval_zero, Int.ModEq]
    norm_num [Nat.choose]

private theorem digitLiftPoly_two_two :
    digitLiftPoly 2 2 = -4 + 12 * X - 9 * X ^ 2 + 2 * X ^ 3 := by
  simp only [digitLiftPoly, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, map_zero,
    zero_mul, zero_add, Nat.cast_one, map_one, parityAmplifier_two, sub_comp, add_comp,
    mul_comp, one_comp, ofNat_comp, pow_comp, X_comp]
  ring

-- Independent `decide +kernel` check at `d = 2` (nontrivial negacyclic wrap-around): first proves
-- `X - digitLiftPoly 2 2` is congruent mod 4 to `X - 3 X^2 + 2 X^3`, then evaluates
-- `(hornerFormula 2 4 [0, 1, -3, 2]).toCircuit` via `ctInterpretation` at `t = 4 → 2`,
-- `q = 2 ^ 20, b = 4, ksLen = 5`, ternary secret `1 - X`, nonzero mask `3 + 5 X`, nonzero input
-- noise and `rlk` error `1 - X`, and input `u = 3 = 1 * 2 + 1`.
private example :
    let q := 2 ^ 20
    let P : LeveledParams q := ⟨4, 5, 1, 1, by decide⟩
    let s : Negacyclic (ZMod q) 2 := castPoly (Negacyclic.ofCoeffs ![1, -1])
    let msk : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![3, 5]
    let err : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let rlk : KeySwitchKey 2 q 5 := ⟨fun j =>
      ⟨msk, msk * s + (2 ^ (j.val * 4) : ZMod q) • (s ^ 2) + castPoly err⟩⟩
    let ct : Ciphertext 2 q := encrypt 4 s msk err 3
    let c := (hornerFormula 2 4 [0, 1, -3, 2]).toCircuit
    let ct' := c.eval (ctInterpretation P Fin.elim0 rlk Fin.elim0) ![ct] 0
    (X - digitLiftPoly 2 2).map (Int.castRingHom (ZMod 4)) =
      (X - 3 * X ^ 2 + 2 * X ^ 3 : ℤ[X]).map (Int.castRingHom (ZMod 4)) ∧
      decrypt 2 s ct' = 1 ∧
      2 * 2 ^ 1 * c.eval (noiseInterpretation P) ![1] 0 < q := by
  refine ⟨?_, ?_⟩
  · rw [digitLiftPoly_two_two]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.map_X]
    rw [← sub_eq_zero,
      show X - (-4 + 12 * X - 9 * X ^ 2 + 2 * X ^ 3) - (X - 3 * X ^ 2 + 2 * X ^ 3) =
        C (4 : ZMod 4) * (1 - 3 * X + 3 * X ^ 2 - X ^ 3) by simp only [map_ofNat]; ring]
    rw [show (4 : ZMod 4) = 0 from rfl, map_zero, zero_mul]
  · decide +kernel

-- Negative / boundary witnesses: (1) non-prime `p = 4` fails `(digitLiftPoly 4 2).eval 6 ≡ 2`
-- mod `16`; (2) `4 ∤ 6` violates `2 * delta 6 4 = delta 6 2` (`2 ≠ 3`).
private example :
    ¬ ((digitLiftPoly 4 2).eval 6 ≡ 2 [ZMOD 16]) ∧
    2 * delta 6 4 ≠ delta 6 2 := by
  constructor
  · simp only [digitLiftPoly, parityAmplifier, parityKernel, paritySeriesAux, Finset.sum_range_succ,
      Finset.sum_range_zero, eval_add, eval_mul, eval_C, eval_comp, eval_pow, eval_sub, eval_X,
      eval_one, eval_zero, Int.ModEq]
    norm_num [Nat.choose]
  · decide

-- Non-collapsed headline-theorem instantiation at `d = 2`, `p = 2, e = 1, r = 2` (`8 ∣ 2 ^ 48`),
-- `b = 4, ksLen = 12`, ternary secret `1 - X`, nonzero mask `3 + 5 X`, nonzero input noise and
-- `rlk` error `1 - X`, `B_in = 1`, `u = 5` (`5 / 4 = 1`). Directly discharges the computable noise
-- guard `2 * 2 ^ 1 * bfvDigitExtractNoise 2 q 2 1 2 P 1 < q` via `decide +kernel` and instantiates
-- `bfvDigitExtract_phase_and_noise_le` and `bfvDigitExtract_decrypt_eq`.
private example :
    let q := 2 ^ 48
    let P : LeveledParams q := ⟨4, 12, 1, 1, by norm_num⟩
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let msk : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![3, 5]
    let e_rlk : Fin 12 → Negacyclic ℤ 2 := fun _ => s
    let rlk : KeySwitchKey 2 q 12 := ⟨fun j =>
      ⟨msk, msk * castPoly s + (2 ^ (j.val * 4) : ZMod q) • (castPoly s ^ 2) +
        castPoly (e_rlk j)⟩⟩
    let ct : Ciphertext 2 q := encrypt 8 (castPoly s) msk s ((5 : ZMod 8) • 1)
    let out := bfvDigitExtract 2 q 2 1 2 P rlk ct
    2 * 2 ^ 1 * bfvDigitExtractNoise 2 q 2 1 2 P 1 < q ∧
      (∃ v_out : Negacyclic ℤ 2,
        PhaseRel 2 (castPoly s) out (plainLift (1 : Negacyclic (ZMod 2) 2)) v_out ∧
          ∀ i, |v_out.coeffs i| ≤ bfvDigitExtractNoise 2 q 2 1 2 P 1) ∧
      decrypt 2 (castPoly s) out = 1 := by
  intro q P s msk e_rlk rlk ct out
  have hdec : 2 * 2 ^ 1 * bfvDigitExtractNoise 2 q 2 1 2 P 1 < q := by decide +kernel
  have hs : ∀ i : Fin 2, |s.coeffs i| ≤ P.secretBd := by intro i; fin_cases i <;> decide
  have hrlk : IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk := fun j => by
    simp only [rlk, Ciphertext.phase]; ring
  have hin : ∃ v : Negacyclic ℤ 2,
      PhaseRel (2 ^ (1 + 2)) (castPoly s) ct
        (plainLift ((5 : ZMod (2 ^ (1 + 2))) • (1 : Negacyclic (ZMod (2 ^ (1 + 2))) 2))) v ∧
      ∀ i, |v.coeffs i| ≤ (1 : ℕ) :=
    ⟨s, by simp [PhaseRel, ct], hs⟩
  have hph := bfvDigitExtract_phase_and_noise_le (e := 1) Nat.prime_two P s rlk e_rlk hs hrlk
    (fun _ => hs) 2 5 1 ct (by norm_num [q]) hin
  have hd := bfvDigitExtract_decrypt_eq (e := 1) (r := 2) (u := 5) Nat.prime_two P s rlk e_rlk hs
    hrlk (fun _ => hs) (by norm_num [q]) ct hin hdec
  exact ⟨hdec, by simpa [out] using hph, by simpa [out] using hd⟩

end Cslib.Crypto.RLWE.BFV
