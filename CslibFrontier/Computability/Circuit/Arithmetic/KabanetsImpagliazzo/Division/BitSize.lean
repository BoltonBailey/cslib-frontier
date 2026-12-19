/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.DivisionElimination
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Rpow
import CslibFrontier.Tactic.EncLen

/-!
# Bounded-bit-size rational arithmetic circuits with division

Polynomial and subexponential encoded-bit-size classes for division-valid rational arithmetic
circuits with division (`PolynomialFamily.HasPolyBitSizeRatDivCircuits` and
`PolynomialFamily.HasSubexpBitSizeRatDivCircuits`, charging `encRatDivArithCircuit 1`), together
with their input-width bound, `VP ℚ` embedding via `VPDiv_eq_VP` [Strassen1973b], division-free
integer circuit embeddings (`toRatDiv`), and `{0, 1, -1}` (`SignType`) equivalences.

## Main definitions

* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasPolyBitSizeRatDivCircuits`
* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasSubexpBitSizeRatDivCircuits`

## Main results

* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasPolyBitSizeRatDivCircuits.polynomiallyBounded_vars`
* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasPolyBitSizeRatDivCircuits.subexp`
* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasPolyBitSizeRatDivCircuits.mem_VP`
* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasPolyBitSizeIntCircuits.toRatDiv`
* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasSubexpBitSizeIntCircuits.toRatDiv`
* `Cslib.Circuits.Arithmetic.PolynomialFamily.hasPolyBitSizeRatDivCircuits_iff_signType`
* `Cslib.Circuits.Arithmetic.PolynomialFamily.hasSubexpBitSizeRatDivCircuits_iff_signType`

## References

* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Filter _root_.Turing.MultiTapeTM

private def intToRatDiv {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) :
    Circuit (arithDivSignature ℚ) n m :=
  (c.mapOp (ArithOp.map (Int.cast : ℤ → ℚ))).mapOp ArithDivOp.ofArith

private theorem length_encList_map_le_three {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool)
    (f : α → β) (hf : ∀ a, (eB (f a)).length ≤ 3 * (eA a).length) (l : List α) :
    (encList eB (l.map f)).length ≤ 3 * (encList eA l).length := by
  induction l with
  | nil => simp
  | cons a t ih => have := hf a; rw [List.map_cons]; enc_len

private theorem length_encRatDiv_intToRatDiv_le {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    (encRatDivArithCircuit 1 ⟨n, intToRatDiv c⟩).length ≤
      3 * (encIntArithCircuit 1 ⟨n, c⟩).length := by
  have hop (op : ArithOp ℤ) :
      (ArithDivOp.encoding encRat
        (ArithDivOp.ofArith (ArithOp.map (Int.cast : ℤ → ℚ) op))).length ≤
        3 * (ArithOp.encoding encIntBin op).length := by
    cases op with
    | add | mul => decide
    | const z =>
      change (encSum encUnit (ArithOp.encoding encRat) (.inr (.const (z : ℚ)))).length ≤
        3 * (encSum encBool encIntBin (.inr z)).length
      have hrat : (encRat (z : ℚ)).length = 2 * z.natAbs.size + 4 := by rw [length_encRat]; simp
      simp only [ArithOp.encoding, ArithOp.equivSum, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inr, List.length_cons, hrat,
        length_encIntBin]
      omega
  have hgates := length_encList_map_le_three
    (Circuit.encGate (ArithOp.encoding encIntBin)) (Circuit.encGate (ArithDivOp.encoding encRat))
    (fun g => (ArithDivOp.ofArith (ArithOp.map (Int.cast : ℤ → ℚ) g.1), g.2))
    (fun g => by have := hop g.1; dsimp only [Circuit.encGate]; enc_len) c.code.1
  have hcode : (intToRatDiv c).code =
      (c.code.1.map fun g =>
        (ArithDivOp.ofArith (ArithOp.map (Int.cast : ℤ → ℚ) g.1), g.2), c.code.2) := by
    simp [intToRatDiv, Circuit.code_mapOp, List.map_map, Function.comp_def]
  simp only [encRatDivArithCircuit, encIntArithCircuit, Circuit.encCircuit_apply, Circuit.encCode,
    length_encProd, hcode]
  omega

namespace PolynomialFamily

/-- The polynomials of `f : PolynomialFamily ℚ` are computed as formal rational functions by
division-valid rational arithmetic circuits with division whose binary encoding
`encRatDivArithCircuit 1` has polynomially bounded length. -/
@[expose] def HasPolyBitSizeRatDivCircuits (f : PolynomialFamily ℚ) : Prop :=
  ∃ c : ∀ n, Circuit (arithDivSignature ℚ) (f.vars n) 1,
    PolynomiallyBounded (fun n => (encRatDivArithCircuit 1 ⟨f.vars n, c n⟩).length) ∧
    (∀ n, (c n).IsDivisionValid) ∧
    ∀ n, (c n).rationalFunction 0 =
      algebraMap (MvPolynomial (Fin (f.vars n)) ℚ)
        (FractionRing (MvPolynomial (Fin (f.vars n)) ℚ)) (f.poly n)

/-- The polynomials of `f : PolynomialFamily ℚ` are computed as formal rational functions by
division-valid rational arithmetic circuits with division whose binary encoding
`encRatDivArithCircuit 1` has length `2 ^ n ^ o(1)`. One nonuniform choice of circuits serves every
`ε > 0`. -/
@[expose] def HasSubexpBitSizeRatDivCircuits (f : PolynomialFamily ℚ) : Prop :=
  ∃ c : ∀ n, Circuit (arithDivSignature ℚ) (f.vars n) 1,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (encRatDivArithCircuit 1 ⟨f.vars n, c n⟩).length ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊) ∧
    (∀ n, (c n).IsDivisionValid) ∧
    ∀ n, (c n).rationalFunction 0 =
      algebraMap (MvPolynomial (Fin (f.vars n)) ℚ)
        (FractionRing (MvPolynomial (Fin (f.vars n)) ℚ)) (f.poly n)

/-- A family of polynomial encoded bit size with division has polynomially many variables. -/
theorem HasPolyBitSizeRatDivCircuits.polynomiallyBounded_vars {f : PolynomialFamily ℚ}
    (h : f.HasPolyBitSizeRatDivCircuits) : PolynomiallyBounded f.vars :=
  let ⟨c, hc, _⟩ := h
  hc.mono_of_le fun n => Circuit.le_length_encCircuit _ ⟨f.vars n, c n⟩

/-- Polynomial bit size with division implies subexponential bit size with division. -/
theorem HasPolyBitSizeRatDivCircuits.subexp {f : PolynomialFamily ℚ}
    (h : f.HasPolyBitSizeRatDivCircuits) : f.HasSubexpBitSizeRatDivCircuits :=
  let ⟨c, hb, hv, hp⟩ := h
  ⟨c, fun _ hε => hb.eventually_le_two_pow_ceil_rpow hε, hv, hp⟩

/-- By `VPDiv_eq_VP` (after [Strassen1973b]), a family of polynomial encoded bit size with division
and polynomially bounded total degree lies in `VP ℚ`. -/
theorem HasPolyBitSizeRatDivCircuits.mem_VP {f : PolynomialFamily ℚ}
    (h : f.HasPolyBitSizeRatDivCircuits)
    (hdeg : PolynomiallyBounded fun n => (f.poly n).totalDegree) : f ∈ VP ℚ := by
  rw [← VPDiv_eq_VP ℚ]
  have hvars := h.polynomiallyBounded_vars
  obtain ⟨c, hb, hv, hp⟩ := h
  exact ⟨⟨hvars, hdeg⟩, c, hb.mono_of_le fun n =>
    Circuit.size_le_length_encCircuit (σ := arithDivSignature ℚ) (ArithDivOp.encoding encRat)
      (⟨f.vars n, c n⟩ : Σ m, Circuit (arithDivSignature ℚ) m 1), hv, hp⟩

private theorem rationalFunction_intToRatDiv {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    (intToRatDiv c).rationalFunction 0 =
      algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) (c.polynomial 0)) := by
  rw [intToRatDiv, Circuit.rationalFunction_mapOp_ofArith]
  congr 1
  exact Circuit.polynomial_mapOp_ringHom (Int.castRingHom ℚ) c 0

/-- Division-free integer circuits of polynomial bit size embed as rational circuits with division
of polynomial bit size (increasing encoded length by at most a factor of `3`). -/
theorem HasPolyBitSizeIntCircuits.toRatDiv {f : PolynomialFamily ℤ}
    (h : f.HasPolyBitSizeIntCircuits) :
    ({ vars := f.vars, poly := fun n => MvPolynomial.map (Int.castRingHom ℚ) (f.poly n) } :
      PolynomialFamily ℚ).HasPolyBitSizeRatDivCircuits := by
  obtain ⟨c, hb, hp⟩ := h
  exact ⟨fun n => intToRatDiv (c n),
    (show PolynomiallyBounded fun n => 3 * (encIntArithCircuit 1 ⟨f.vars n, c n⟩).length by
      fun_prop).mono_of_le fun n => length_encRatDiv_intToRatDiv_le (c n),
    fun n => Circuit.isDivisionValid_mapOp_ofArith _,
    fun n => by rw [rationalFunction_intToRatDiv, hp n]⟩

private theorem eventually_three_mul_le_two_pow_ceil_rpow {f g : ℕ → ℕ}
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, g n ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊)
    (hf : ∀ n, f n ≤ 3 * g n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := fun ε hε => by
  filter_upwards [hg (ε / 2) (half_pos hε),
    Cslib.Complexity.eventually_mul_ceil_rpow_add_le_ceil_rpow (half_lt_self hε) hε 1 2]
    with n hn hexp
  have := (hf n).trans (Nat.mul_le_mul_left 3 hn)
  exact (show f n ≤ 2 ^ (1 * ⌈(n : ℝ) ^ (ε / 2)⌉₊ + 2) by rw [one_mul, pow_add]; omega).trans
    (Nat.pow_le_pow_right two_pos hexp)

/-- Division-free integer circuits of subexponential bit size embed as rational circuits with
division of subexponential bit size. -/
theorem HasSubexpBitSizeIntCircuits.toRatDiv {f : PolynomialFamily ℤ}
    (h : f.HasSubexpBitSizeIntCircuits) :
    ({ vars := f.vars, poly := fun n => MvPolynomial.map (Int.castRingHom ℚ) (f.poly n) } :
      PolynomialFamily ℚ).HasSubexpBitSizeRatDivCircuits := by
  obtain ⟨c, hb, hp⟩ := h
  exact ⟨fun n => intToRatDiv (c n),
    eventually_three_mul_le_two_pow_ceil_rpow hb (fun n => length_encRatDiv_intToRatDiv_le (c n)),
    fun n => Circuit.isDivisionValid_mapOp_ofArith _,
    fun n => by rw [rationalFunction_intToRatDiv, hp n]⟩

/-- **Polynomial encoded bit size with division is polynomial size over `{0, 1, -1}`.** -/
theorem hasPolyBitSizeRatDivCircuits_iff_signType {f : PolynomialFamily ℚ} :
    f.HasPolyBitSizeRatDivCircuits ↔ PolynomiallyBounded f.vars ∧
      ∃ c : ∀ n, Circuit (arithDivSignature SignType) (f.vars n) 1,
        PolynomiallyBounded (fun n => (c n).size) ∧
        (∀ n, ((c n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).IsDivisionValid) ∧
        ∀ n, ((c n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).rationalFunction 0 =
          algebraMap (MvPolynomial (Fin (f.vars n)) ℚ)
            (FractionRing (MvPolynomial (Fin (f.vars n)) ℚ)) (f.poly n) := by
  constructor
  · intro h
    have hvars := h.polynomiallyBounded_vars
    obtain ⟨c, hc, hv, hpoly⟩ := h
    choose d hdv hd_rat hd_sz using fun n => Circuit.exists_signRatDivCircuit (c n) (hv n)
    exact ⟨hvars, d, (show PolynomiallyBounded fun n =>
        3 * (encRatDivArithCircuit 1 ⟨f.vars n, c n⟩).length by fun_prop).mono_of_le hd_sz,
      hdv, fun n => (hd_rat n).trans (hpoly n)⟩
  · rintro ⟨_, d, hd, hdv, hpoly⟩
    exact ⟨fun n => (d n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ)),
      (show PolynomiallyBounded fun n => 128 * (f.vars n + (d n).size + 1) ^ 2 by
        fun_prop).mono_of_le fun n => Circuit.length_encRatDiv_mapOp_sign_le (d n), hdv, hpoly⟩

/-- **Subexponential encoded bit size with division is subexponential size over `{0, 1, -1}`.** -/
theorem hasSubexpBitSizeRatDivCircuits_iff_signType {f : PolynomialFamily ℚ} :
    f.HasSubexpBitSizeRatDivCircuits ↔
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f.vars n ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊) ∧
      ∃ c : ∀ n, Circuit (arithDivSignature SignType) (f.vars n) 1,
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (c n).size ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊) ∧
        (∀ n, ((c n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).IsDivisionValid) ∧
        ∀ n, ((c n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).rationalFunction 0 =
          algebraMap (MvPolynomial (Fin (f.vars n)) ℚ)
            (FractionRing (MvPolynomial (Fin (f.vars n)) ℚ)) (f.poly n) := by
  constructor
  · rintro ⟨c, hb, hv, hpoly⟩
    choose d hdv hd_rat hd_sz using fun n => Circuit.exists_signRatDivCircuit (c n) (hv n)
    exact ⟨fun ε hε => (hb ε hε).mono fun n hn => (Circuit.le_length_encCircuit _ _).trans hn,
      d, eventually_three_mul_le_two_pow_ceil_rpow hb hd_sz, hdv,
      fun n => (hd_rat n).trans (hpoly n)⟩
  · rintro ⟨hvars, d, hd, hdv, hpoly⟩
    refine ⟨fun n => (d n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ)), fun ε hε => ?_,
      hdv, hpoly⟩
    filter_upwards [hvars (ε / 3) (by positivity), hd (ε / 3) (by positivity),
      Cslib.Complexity.eventually_mul_ceil_rpow_add_le_ceil_rpow (by linarith : ε / 3 < ε) hε 2 11]
      with n hvn hdn hexp
    set E := ⌈(n : ℝ) ^ (ε / 3)⌉₊
    have hsum : f.vars n + (d n).size + 1 ≤ 2 ^ (E + 2) := by
      have : 1 ≤ 2 ^ E := Nat.one_le_two_pow; rw [pow_add]; omega
    calc _ ≤ 128 * (f.vars n + (d n).size + 1) ^ 2 := Circuit.length_encRatDiv_mapOp_sign_le (d n)
      _ ≤ 2 ^ 7 * (2 ^ (E + 2)) ^ 2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hsum 2)
      _ = 2 ^ (2 * E + 11) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := Nat.pow_le_pow_right two_pos hexp

end PolynomialFamily

end Cslib.Circuits.Arithmetic
