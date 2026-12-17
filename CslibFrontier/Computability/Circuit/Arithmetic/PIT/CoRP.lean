/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Complexity.Classes.RP
import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.MapOp
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Complexity.Classes.RP.Reduction
import CslibFrontier.Computability.Complexity.Classes.RelaxedError
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.Nat.Totient
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.GCD

/-!
# Polynomial identity testing in `coRP`

Encoded rational and integer Polynomial Identity Testing (`Cslib.Circuits.Arithmetic.PIT` and
`Cslib.Circuits.Arithmetic.IntPIT`) lie in `coRP`, via Schwartz–Zippel paired with randomized
modular evaluation [KabanetsImpagliazzo2004], [AroraBarak07].

## Algorithm and analysis

Given a single-output rational arithmetic circuit `c` on `n` inputs of encoded length `L`, every
wire computes a polynomial of formal total degree at most `2 ^ c.size`
(`Cslib.Circuits.Circuit.totalDegree_polynomial_le_two_pow`). One randomized trial reads:

1. an integer point `x ∈ {0, …, 2 ^ (L + 2) - 1} ^ n` (`n * (L + 2)` coins);
2. a candidate modulus `m ∈ {0, …, 2 ^ (3 * L + 10) - 1}` (`3 * L + 10` coins).

The trial rejects immediately (`false`, indicating no nonzero witness) whenever `m < 2` or some
constant gate denominator is not coprime to `m`. Otherwise it replaces each constant `q` by
`q.num * q.den⁻¹ mod m` (using polynomial-time binary `Nat.gcd` and `BinaryGcd.modInv`), evaluates
the resulting code modulo `m` via `modularOutputs`, and accepts (`true`, witnessing `c ∉ PIT`) when
the output residue is nonzero.

* **Zero false positives on `PIT`.** For any modulus `m ≥ 2` coprime to every constant denominator
  (prime or composite), wire-by-wire induction shows `(v.den : ZMod m) * r = (v.num : ZMod m)` and
  `Nat.Coprime v.den m`, where `v : ℚ` is the exact evaluation and `r : ZMod m` is the modular
  value. Thus `c.polynomial 0 = 0` forces `r = 0` on every random string.
* **Inverse-polynomial detection on `PITᶜ`.** When `c.polynomial 0 ≠ 0`, Schwartz–Zippel guarantees
  `c(x) ≠ 0` on at least `3 / 4` of the grid points `x`. Tracking `2 * Rat.height` along the gates
  gives `|c(x).num| * D ≤ 2 ^ ((2 * L + 3) * 2 ^ L)` (where `D` is the product of all constant
  denominators), so by `Nat.card_primeFactors_le_log` at most `(2 * L + 3) * 2 ^ L` primes divide
  `|c(x).num| * D`. By `Nat.two_pow_sub_one_le_three_mul_card_primes`, there are at least
  `2 ^ (3 * L + 10) / (6 * (3 * L + 10))` primes in `[2 ^ (3 * L + 9), 2 ^ (3 * L + 10))`,
  so at least `2 ^ (3 * L + 10) / (12 * (3 * L + 10))` avoid `|c(x).num| * D`, and each
  witnesses `r ≠ 0`. Repeating the single trial via
  `Cslib.Complexity.two_pow_le_two_mul_acceptCount_repeatAny` amplifies detection to `≥ 1 / 2`,
  giving `PIT ∈ coRP (encRatArithCircuit 1)`.

`IntPIT ∈ coRP (encIntArithCircuit 1)` follows immediately by `polyTimeReducible_IntPIT_PIT` and
`PolyTimeReducible.mem_coRP`.

## Main results

* `Cslib.Circuits.Circuit.totalDegree_polynomial_le_two_pow`: an arithmetic circuit of `s` gates
  computes a polynomial of formal total degree at most `2 ^ s`.
* `Cslib.Circuits.Arithmetic.PIT_mem_coRP`: `PIT ∈ coRP (encRatArithCircuit 1)`.
* `Cslib.Circuits.Arithmetic.IntPIT_mem_coRP`: `IntPIT ∈ coRP (encIntArithCircuit 1)`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07]
-/

public section

namespace Cslib.Circuits

open MvPolynomial

/-- Wire level along program order: inputs are at level `0`, gate `k` is at level `k + 1`. -/
private def wireLevel {n g : ℕ} : Wire n g → ℕ
  | .input _ => 0
  | .gate k => k.val + 1

private theorem wireLevel_le_size {n g : ℕ} (w : Wire n g) : wireLevel w ≤ g := by
  cases w with
  | input _ => exact Nat.zero_le _
  | gate k => exact k.isLt

private theorem wireLevel_wires_le {σ : Signature} {n g : ℕ} (p : Program σ n g) (k : Fin g)
    (s : Fin (σ.Arity (p.lines k).op)) : wireLevel ((p.lines k).wires s) ≤ k.val := by
  cases hw : (p.lines k).wires s with
  | input _ => exact Nat.zero_le _
  | gate j => exact p.lt_of_lines_wires_eq_gate k s j hw

private theorem arithOp_totalDegree_step {K : Type*} [CommSemiring K] {n d : ℕ}
    (op : ArithOp K) (args : Fin ((arithSignature K).Arity op) → MvPolynomial (Fin n) K)
    (harg : ∀ s, (args s).totalDegree ≤ d) :
    (arithInterpretationWith K C op args).totalDegree ≤ 2 * d := by
  cases op with
  | add =>
    rw [arithInterpretationWith_add]
    exact (totalDegree_add _ _).trans
      (max_le ((harg 0).trans (by omega)) ((harg 1).trans (by omega)))
  | mul =>
    rw [arithInterpretationWith_mul]
    exact (totalDegree_mul _ _).trans (by have := harg 0; have := harg 1; omega)
  | const a =>
    rw [arithInterpretationWith_const, totalDegree_C]
    exact Nat.zero_le _

private theorem program_trace_totalDegree_le {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (w : Wire n g) :
    (p.trace (arithInterpretationWith K C) X w).totalDegree ≤ 2 ^ wireLevel w := by
  refine p.wire_induction (P := fun w =>
      (p.trace (arithInterpretationWith K C) X w).totalDegree ≤ 2 ^ wireLevel w)
    (fun i => by
      have hX : (X i : MvPolynomial (Fin n) K).totalDegree ≤ 1 := by
        rw [X]
        exact (totalDegree_monomial_le _ 1).trans (by simp)
      simpa [wireLevel] using hX)
    (fun k ih => ?_) w
  rw [p.trace_gate]
  have harg (s : Fin ((arithSignature K).Arity (p.lines k).op)) :
      (p.trace (arithInterpretationWith K C) X ((p.lines k).wires s)).totalDegree ≤ 2 ^ k.val :=
    (ih s).trans (Nat.pow_le_pow_right (by omega) (wireLevel_wires_le p k s))
  exact (arithOp_totalDegree_step (p.lines k).op _ harg).trans_eq (by rw [wireLevel, pow_succ'])

/-- An arithmetic circuit of `s` gates computes a formal polynomial of total degree at most
`2 ^ s`. -/
theorem Circuit.totalDegree_polynomial_le_two_pow {K : Type*} [CommSemiring K] {n m : ℕ}
    (c : Circuit (arithSignature K) n m) (j : Fin m) :
    (c.polynomial j).totalDegree ≤ 2 ^ c.size :=
  (program_trace_totalDegree_le c.program (c.outputs j)).trans
    (Nat.pow_le_pow_right (by omega) (wireLevel_le_size _))

end Cslib.Circuits

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits Cslib.Complexity MvPolynomial Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encoding size and rational height bounds -/

private theorem length_encRat_le_of_mem_code {n : ℕ} (c : Circuit (arithSignature ℚ) n 1)
    {g : ArithOp ℚ × List ℕ} (hg : g ∈ c.code.1) {q : ℚ} (hq : g.1 = .const q) :
    (encRat q).length ≤ (encRatArithCircuit 1 ⟨n, c⟩).length := by
  have h1 : (encRat q).length ≤ (ArithOp.encoding encRat g.1).length := by
    rw [hq]
    change (encRat q).length ≤ (encSum encBool encRat (Sum.inr q)).length
    simp [encSum]
  have h2 : (ArithOp.encoding encRat g.1).length ≤
      (Circuit.encGate (ArithOp.encoding encRat) g).length :=
    length_le_encProd_left (ArithOp.encoding encRat) (encList encNat) g
  have h3 : (Circuit.encGate (ArithOp.encoding encRat) g).length ≤
      (encList (Circuit.encGate (ArithOp.encoding encRat)) c.code.1).length :=
    SizedListEncoding.length_elem_le (encA := Circuit.encGate (ArithOp.encoding encRat))
      (encL := encList _) c.code.1 g hg
  have h4 : (encList (Circuit.encGate (ArithOp.encoding encRat)) c.code.1).length ≤
      (Circuit.encCode (ArithOp.encoding encRat) c.code).length :=
    length_le_encProd_left _ _ c.code
  have h5 : (Circuit.encCode (ArithOp.encoding encRat) c.code).length ≤
      (encRatArithCircuit 1 ⟨n, c⟩).length :=
    length_le_encProd_right encUnary (Circuit.encCode (ArithOp.encoding encRat)) (n, c.code)
  omega

private theorem height_const_le_two_pow {n : ℕ} (c : Circuit (arithSignature ℚ) n 1)
    (k : Fin c.size) {q : ℚ} (hq : (c.program.lines k).op = .const q) :
    q.height ≤ 2 ^ (encRatArithCircuit 1 ⟨n, c⟩).length := by
  have hmem : (c.program.lines k).code ∈ c.code.1 := by
    change (c.program.lines k).code ∈ c.program.code
    rw [Program.code_eq_ofFn_lines]
    exact List.mem_ofFn.mpr ⟨k, rfl⟩
  have hlen := length_encRat_le_of_mem_code c hmem (by simpa [Line.code] using hq)
  have hpow : 2 ^ (encRat q).length ≤ 2 ^ (encRatArithCircuit 1 ⟨n, c⟩).length :=
    Nat.pow_le_pow_right (by omega) hlen
  exact max_le ((natAbs_num_lt_two_pow_length_encRat q).le.trans hpow)
    ((den_lt_two_pow_length_encRat q).le.trans hpow)

private theorem arithOp_height_step {L k : ℕ} (op : ArithOp ℚ)
    (args : Fin ((arithSignature ℚ).Arity op) → ℚ)
    (hconst : ∀ q : ℚ, op = .const q → q.height ≤ 2 ^ L)
    (harg : ∀ s, 2 * (args s).height ≤ 2 ^ ((L + 3) * 2 ^ k)) :
    2 * (arithInterpretation ℚ op args).height ≤ 2 ^ ((L + 3) * 2 ^ (k + 1)) := by
  have hsq : 2 ^ ((L + 3) * 2 ^ k) * 2 ^ ((L + 3) * 2 ^ k) =
      2 ^ ((L + 3) * 2 ^ (k + 1)) := by
    rw [← pow_add, pow_succ, mul_two, Nat.mul_add]
  cases op with
  | add =>
    rw [arithInterpretation, arithInterpretationWith_add]
    calc 2 * (args 0 + args 1).height
        ≤ 2 * (2 * (args 0).height * (args 1).height) :=
          Nat.mul_le_mul_left 2 (Rat.height_add_le _ _)
      _ = (2 * (args 0).height) * (2 * (args 1).height) := by ring
      _ ≤ 2 ^ ((L + 3) * 2 ^ k) * 2 ^ ((L + 3) * 2 ^ k) :=
        Nat.mul_le_mul (harg 0) (harg 1)
      _ = 2 ^ ((L + 3) * 2 ^ (k + 1)) := hsq
  | mul =>
    rw [arithInterpretation, arithInterpretationWith_mul]
    calc 2 * (args 0 * args 1).height
        ≤ 2 * ((args 0).height * (args 1).height) :=
          Nat.mul_le_mul_left 2 (Rat.height_mul_le _ _)
      _ ≤ (2 * (args 0).height) * (2 * (args 1).height) := by nlinarith
      _ ≤ 2 ^ ((L + 3) * 2 ^ k) * 2 ^ ((L + 3) * 2 ^ k) :=
        Nat.mul_le_mul (harg 0) (harg 1)
      _ = 2 ^ ((L + 3) * 2 ^ (k + 1)) := hsq
  | const q =>
    rw [arithInterpretation, arithInterpretationWith_const]
    calc 2 * q.height
        ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 (hconst q rfl)
      _ = 2 ^ (L + 1) := by rw [pow_succ']
      _ ≤ 2 ^ ((L + 3) * 2 ^ (k + 1)) :=
        Nat.pow_le_pow_right (by omega)
          (le_trans (by omega) (Nat.le_mul_of_pos_right (L + 3) (by positivity)))

private theorem program_trace_height_le {n g L : ℕ} (p : Program (arithSignature ℚ) n g)
    (hconst : ∀ k : Fin g, ∀ q : ℚ, (p.lines k).op = .const q → q.height ≤ 2 ^ L)
    (x : Fin n → ℕ) (hx : ∀ i, x i < 2 ^ (L + 2)) (w : Wire n g) :
    2 * (p.trace (arithInterpretation ℚ) (fun i => (x i : ℚ)) w).height ≤
      2 ^ ((L + 3) * 2 ^ wireLevel w) := by
  refine p.wire_induction (P := fun w =>
      2 * (p.trace (arithInterpretation ℚ) (fun i => (x i : ℚ)) w).height ≤
        2 ^ ((L + 3) * 2 ^ wireLevel w)) (fun i => ?_) (fun k ih => ?_) w
  · have hxle : (x i : ℚ).height ≤ 2 ^ (L + 2) := by
      rw [Rat.height, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
      exact max_le (hx i).le Nat.one_le_two_pow
    simpa [wireLevel, pow_succ'] using Nat.mul_le_mul_left 2 hxle
  · rw [p.trace_gate]
    have harg (s : Fin ((arithSignature ℚ).Arity (p.lines k).op)) :
        2 * (p.trace (arithInterpretation ℚ) (fun i => (x i : ℚ)) ((p.lines k).wires s)).height ≤
          2 ^ ((L + 3) * 2 ^ k.val) :=
      (ih s).trans (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (wireLevel_wires_le p k s))))
    exact arithOp_height_step (p.lines k).op _ (hconst k) harg

/-- Product of all constant-gate denominators in a rational arithmetic circuit. -/
private def gateDenProd {n : ℕ} (c : Circuit (arithSignature ℚ) n 1) : ℕ :=
  ∏ k : Fin c.size, match (c.program.lines k).op with
    | .const q => q.den
    | _ => 1

private theorem gateDenProd_pos {n : ℕ} (c : Circuit (arithSignature ℚ) n 1) :
    0 < gateDenProd c :=
  Finset.prod_pos fun k _ => by cases (c.program.lines k).op with
    | add | mul => exact Nat.zero_lt_one
    | const q => exact q.pos

private theorem gateDenProd_le {n : ℕ} (c : Circuit (arithSignature ℚ) n 1) :
    gateDenProd c ≤ 2 ^ ((encRatArithCircuit 1 ⟨n, c⟩).length * c.size) := by
  set L := (encRatArithCircuit 1 ⟨n, c⟩).length
  calc gateDenProd c
      ≤ ∏ _k : Fin c.size, 2 ^ L := Finset.prod_le_prod fun k _ => by
        generalize hop : (c.program.lines k).op = op
        cases op with
        | add | mul => exact Nat.one_le_two_pow
        | const q => exact (Rat.den_le_height q).trans (height_const_le_two_pow c k hop)
    _ = (2 ^ L) ^ c.size := by simp
    _ = 2 ^ (L * c.size) := (pow_mul 2 L c.size).symm

private theorem eval_num_mul_gateDenProd_le {n : ℕ} (c : Circuit (arithSignature ℚ) n 1)
    (x : Fin n → ℕ) (hx : ∀ i, x i < 2 ^ ((encRatArithCircuit 1 ⟨n, c⟩).length + 2)) :
    (c.eval (arithInterpretation ℚ) (fun i => (x i : ℚ)) 0).num.natAbs * gateDenProd c ≤
      2 ^ ((2 * (encRatArithCircuit 1 ⟨n, c⟩).length + 3) *
        2 ^ (encRatArithCircuit 1 ⟨n, c⟩).length) := by
  set L := (encRatArithCircuit 1 ⟨n, c⟩).length
  have hsize : c.size ≤ L :=
    Circuit.size_le_length_encCircuit (σ := arithSignature ℚ) (ArithOp.encoding encRat) ⟨n, c⟩
  have hval : 2 * (c.eval (arithInterpretation ℚ) (fun i => (x i : ℚ)) 0).height ≤
      2 ^ ((L + 3) * 2 ^ wireLevel (c.outputs 0)) :=
    program_trace_height_le c.program (fun k q hq => height_const_le_two_pow c k hq)
      x hx (c.outputs 0)
  have hnum : (c.eval (arithInterpretation ℚ) (fun i => (x i : ℚ)) 0).num.natAbs ≤
      2 ^ ((L + 3) * 2 ^ L) := by
    have h1 := Rat.natAbs_num_le_height (c.eval (arithInterpretation ℚ) (fun i => (x i : ℚ)) 0)
    have h2 : 2 ^ ((L + 3) * 2 ^ wireLevel (c.outputs 0)) ≤ 2 ^ ((L + 3) * 2 ^ L) :=
      Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          ((wireLevel_le_size _).trans hsize)))
    omega
  have hden : gateDenProd c ≤ 2 ^ (L * 2 ^ L) :=
    (gateDenProd_le c).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left L (hsize.trans Nat.lt_two_pow_self.le)))
  calc _ ≤ 2 ^ ((L + 3) * 2 ^ L) * 2 ^ (L * 2 ^ L) := Nat.mul_le_mul hnum hden
    _ = 2 ^ ((L + 3) * 2 ^ L + L * 2 ^ L) := (pow_add ..).symm
    _ = 2 ^ ((2 * L + 3) * 2 ^ L) := by ring_nf

/-! ### Rational modular evaluation and `ZMod m` soundness -/

/-- Reduce a rational constant `q` modulo `m` as `(q.num mod m) * q.den⁻¹ mod m`. -/
private def ratToMod (m : ℕ) (q : ℚ) : ℕ :=
  ((q.num % (m : ℤ)).toNat * BinaryGcd.modInv q.den m) % m

/-- Check that every constant gate in `gates` has denominator coprime to `m`. -/
private def allDensCoprime (m : ℕ) (gates : List (ArithOp ℚ × List ℕ)) : Bool :=
  gates.all fun g =>
    (ArithOp.equivSum g.1).elim (fun _ => true) (fun q => decide (Nat.gcd q.den m = 1))

/-- Evaluate a raw rational arithmetic circuit code modulo `m` using `ratToMod`. -/
private def ratModularOutputs (m : ℕ) (xs : List ℕ)
    (code : List (ArithOp ℚ × List ℕ) × List ℕ) : List ℕ :=
  modularOutputs m xs (code.1.map fun g => (ArithOp.map (ratToMod m) g.1, g.2), code.2)

private theorem ratToMod_eq_val {m : ℕ} [NeZero m] {q : ℚ} (hcop : Nat.Coprime q.den m) :
    ratToMod m q = ((q.num : ZMod m) * (q.den : ZMod m)⁻¹).val := by
  rw [ratToMod, ← ZMod.val_intCast, Int.toNat_natCast,
    BinaryGcd.modInv_eq_zmod_inv_val (NeZero.pos m) hcop, ZMod.val_mul]

private theorem allDensCoprime_code_iff {n : ℕ} (c : Circuit (arithSignature ℚ) n 1) (m : ℕ) :
    allDensCoprime m c.code.1 = true ↔
      ∀ k : Fin c.size, ∀ q : ℚ, (c.program.lines k).op = .const q → Nat.Coprime q.den m := by
  unfold allDensCoprime
  change (c.program.code.all _) = true ↔ _
  rw [Program.code_eq_ofFn_lines, List.all_eq_true]
  constructor
  · intro h k q hq
    have hk := h (c.program.lines k).code (List.mem_ofFn.mpr ⟨k, rfl⟩)
    change (ArithOp.equivSum (c.program.lines k).op).elim (fun _ => true)
      (fun r => decide (Nat.gcd r.den m = 1)) = true at hk
    rw [hq] at hk
    exact of_decide_eq_true hk
  · intro h g hg
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hg
    change ((ArithOp.equivSum (c.program.lines k).op).elim _ _) = true
    generalize hop : (c.program.lines k).op = op
    cases op with
    | add | mul => rfl
    | const q =>
      change decide (Nat.gcd q.den m = 1) = true
      exact decide_eq_true (h k q hop)

private theorem rat_add_num_mul_eq (a b : ℚ) :
    (a + b).num * ((a.den * b.den : ℕ) : ℤ) =
      ((a + b).den : ℤ) * (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) := by
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  rw [← Rat.mul_den_eq_num (a + b), ← Rat.mul_den_eq_num a, ← Rat.mul_den_eq_num b]
  ring

private theorem rat_mul_num_mul_eq (a b : ℚ) :
    (a * b).num * ((a.den * b.den : ℕ) : ℤ) = ((a * b).den : ℤ) * (a.num * b.num) := by
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  rw [← Rat.mul_den_eq_num (a * b), ← Rat.mul_den_eq_num a, ← Rat.mul_den_eq_num b]
  ring

private theorem zmod_eval_rel_binary {m : ℕ} {v0 v1 v : ℚ} {r : ZMod m}
    (hc0 : Nat.Coprime v0.den m) (hc1 : Nat.Coprime v1.den m)
    (hdvd : v.den ∣ v0.den * v1.den)
    (hmul : (v.den : ZMod m) * r * ((v0.den * v1.den : ℕ) : ZMod m) =
      (v.num : ZMod m) * ((v0.den * v1.den : ℕ) : ZMod m)) :
    Nat.Coprime v.den m ∧ (v.den : ZMod m) * r = (v.num : ZMod m) :=
  have hcprod : Nat.Coprime (v0.den * v1.den) m := hc0.mul_left hc1
  ⟨hcprod.coprime_dvd_left hdvd,
    ((ZMod.isUnit_iff_coprime _ _).mpr hcprod).mul_right_cancel hmul⟩

private theorem zmod_eval_rel_step {m : ℕ} (op : ArithOp ℚ)
    (a : Fin ((arithSignature ℚ).Arity op) → ℚ)
    (b : Fin ((arithSignature ℚ).Arity op) → ZMod m)
    (hcop : ∀ q : ℚ, op = .const q → Nat.Coprime q.den m)
    (hab : ∀ s, Nat.Coprime (a s).den m ∧ ((a s).den : ZMod m) * b s = ((a s).num : ZMod m)) :
    let φ : ℚ → ZMod m := fun q => (q.num : ZMod m) * (q.den : ZMod m)⁻¹
    let v := arithInterpretation ℚ op a
    let r := arithInterpretationWith ℚ φ op b
    Nat.Coprime v.den m ∧ (v.den : ZMod m) * r = (v.num : ZMod m) := by
  intro φ
  cases op with
  | const q =>
    have hq := hcop q rfl
    refine ⟨hq, ?_⟩
    simp only [arithInterpretation, arithInterpretationWith_const, id_eq, φ]
    rw [mul_left_comm, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hq), mul_one]
  | add =>
    obtain ⟨hc0, he0⟩ := hab 0
    obtain ⟨hc1, he1⟩ := hab 1
    refine zmod_eval_rel_binary hc0 hc1 (Rat.add_den_dvd (a 0) (a 1)) ?_
    simp only [arithInterpretation, arithInterpretationWith_add]
    have hid := congrArg (Int.cast : ℤ → ZMod m) (rat_add_num_mul_eq (a 0) (a 1))
    push_cast at hid ⊢
    rw [hid]
    calc ((a 0 + a 1).den : ZMod m) * (b 0 + b 1) * (((a 0).den : ZMod m) * ((a 1).den : ZMod m))
        = ((a 0 + a 1).den : ZMod m) *
            ((((a 0).den : ZMod m) * b 0) * ((a 1).den : ZMod m) +
              (((a 1).den : ZMod m) * b 1) * ((a 0).den : ZMod m)) := by ring
      _ = ((a 0 + a 1).den : ZMod m) *
            (((a 0).num : ZMod m) * ((a 1).den : ZMod m) +
              ((a 1).num : ZMod m) * ((a 0).den : ZMod m)) := by rw [he0, he1]
  | mul =>
    obtain ⟨hc0, he0⟩ := hab 0
    obtain ⟨hc1, he1⟩ := hab 1
    refine zmod_eval_rel_binary hc0 hc1 (Rat.mul_den_dvd (a 0) (a 1)) ?_
    simp only [arithInterpretation, arithInterpretationWith_mul]
    have hid := congrArg (Int.cast : ℤ → ZMod m) (rat_mul_num_mul_eq (a 0) (a 1))
    push_cast at hid ⊢
    rw [hid]
    calc ((a 0 * a 1).den : ZMod m) * (b 0 * b 1) * (((a 0).den : ZMod m) * ((a 1).den : ZMod m))
        = ((a 0 * a 1).den : ZMod m) *
            ((((a 0).den : ZMod m) * b 0) * (((a 1).den : ZMod m) * b 1)) := by ring
      _ = ((a 0 * a 1).den : ZMod m) * (((a 0).num : ZMod m) * ((a 1).num : ZMod m)) := by
          rw [he0, he1]

private theorem zmod_eval_rel {m n : ℕ} (c : Circuit (arithSignature ℚ) n 1)
    (hcop : ∀ k : Fin c.size, ∀ q : ℚ, (c.program.lines k).op = .const q → Nat.Coprime q.den m)
    (x : Fin n → ℕ) :
    let φ : ℚ → ZMod m := fun q => (q.num : ZMod m) * (q.den : ZMod m)⁻¹
    let v := c.eval (arithInterpretation ℚ) (fun i => (x i : ℚ)) 0
    let r := (c.mapOp (ArithOp.map φ)).eval (arithInterpretation (ZMod m))
      (fun i => (x i : ZMod m)) 0
    Nat.Coprime v.den m ∧ (v.den : ZMod m) * r = (v.num : ZMod m) := by
  intro φ
  let R : ℚ → ZMod m → Prop := fun v r =>
    Nat.Coprime v.den m ∧ (v.den : ZMod m) * r = (v.num : ZMod m)
  change R (c.program.trace (arithInterpretation ℚ) (fun i => (x i : ℚ)) (c.outputs 0))
    ((c.mapOp (ArithOp.map φ)).eval (arithInterpretation (ZMod m)) (fun i => (x i : ZMod m)) 0)
  have hmap : (c.mapOp (ArithOp.map φ)).eval (arithInterpretation (ZMod m))
      (fun i => (x i : ZMod m)) 0 =
      c.program.trace (arithInterpretationWith ℚ φ) (fun i => (x i : ZMod m)) (c.outputs 0) :=
    congrFun (Circuit.eval_mapOp (I := arithInterpretationWith ℚ (id ∘ φ))
      (J := arithInterpretationWith (ZMod m) id) (φ := ArithOp.map φ) c
      (fun i => (x i : ZMod m))) 0
  rw [hmap]
  exact c.program.trace_rel R (fun i => ⟨Nat.coprime_one_left m, by simp⟩)
    (fun k a b hab => zmod_eval_rel_step (c.program.lines k).op a b (hcop k) hab) (c.outputs 0)

private theorem modularOutputs_map_mod {m : ℕ} (hm : 0 < m) (xs : List ℕ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) :
    modularOutputs m (xs.map (· % m)) code = modularOutputs m xs code := by
  have hm1 : max m 1 = m := max_eq_left (Nat.succ_le_of_lt hm)
  simp only [modularOutputs, modularTrace, List.map_map, hm1]
  have hfun : ((· % m) ∘ (· % m)) = (· % m) := by
    funext k
    exact Nat.mod_mod k m
  rw [hfun]

private theorem ratModularOutputs_code_eq {m n : ℕ} [NeZero m] (c : Circuit (arithSignature ℚ) n 1)
    (hcop : allDensCoprime m c.code.1 = true) (x : Fin n → ℕ) :
    let φ : ℚ → ZMod m := fun q => (q.num : ZMod m) * (q.den : ZMod m)⁻¹
    ratModularOutputs m (List.ofFn x) c.code =
      [((c.mapOp (ArithOp.map φ)).eval (arithInterpretation (ZMod m))
        (fun i => (x i : ZMod m)) 0).val] := by
  intro φ
  have hall := (allDensCoprime_code_iff c m).mp hcop
  have hcode : (c.code.1.map fun g => (ArithOp.map (ratToMod m) g.1, g.2), c.code.2) =
      ((c.mapOp (ArithOp.map φ)).mapOp (ArithOp.map ZMod.val)).code := by
    simp only [Circuit.code_mapOp, List.map_map]
    congr 1
    change (c.program.code.map _) = (c.program.code.map _)
    rw [Program.code_eq_ofFn_lines, List.map_ofFn, List.map_ofFn]
    congr 1
    funext k
    simp only [Function.comp_apply, Line.code, Prod.mk.injEq, and_true]
    generalize hop : (c.program.lines k).op = op
    cases op with
    | add | mul => rfl
    | const q => exact congrArg ArithOp.const (ratToMod_eq_val (hall k q hop))
  have hx : List.ofFn (ZMod.val ∘ fun i : Fin n => (x i : ZMod m)) =
      (List.ofFn x).map (· % m) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact ZMod.val_natCast (n := m) (x i)
  rw [ratModularOutputs, hcode, ← modularOutputs_map_mod (NeZero.pos m), ← hx,
    modularOutputs_code]
  simp [List.ofFn_succ]

private theorem ratModularOutputs_eq_zero_of_eval_zero {m n : ℕ} (hm : 2 ≤ m)
    (c : Circuit (arithSignature ℚ) n 1) (hcop : allDensCoprime m c.code.1 = true)
    (x : Fin n → ℕ) (h0 : c.eval (arithInterpretation ℚ) (fun i => (x i : ℚ)) 0 = 0) :
    (ratModularOutputs m (List.ofFn x) c.code).getD 0 0 = 0 := by
  have : NeZero m := ⟨by omega⟩
  rw [ratModularOutputs_code_eq c hcop x]
  have hrel := (zmod_eval_rel c ((allDensCoprime_code_iff c m).mp hcop) x).2
  rw [h0] at hrel
  simp only [Rat.den_zero, Nat.cast_one, one_mul, Rat.num_zero, Int.cast_zero] at hrel
  simp [hrel]

private theorem ratModularOutputs_ne_zero_of_prime_not_dvd {p n : ℕ} (hp : p.Prime)
    (c : Circuit (arithSignature ℚ) n 1) (x : Fin n → ℕ)
    (hndvd : ¬ p ∣ (c.eval (arithInterpretation ℚ) (fun i => (x i : ℚ)) 0).num.natAbs *
      gateDenProd c) :
    allDensCoprime p c.code.1 = true ∧
      (ratModularOutputs p (List.ofFn x) c.code).getD 0 0 ≠ 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hndvd_num : ¬ p ∣ (c.eval (arithInterpretation ℚ) (fun i => (x i : ℚ)) 0).num.natAbs :=
    fun h => hndvd (dvd_mul_of_dvd_left h _)
  have hndvd_den : ¬ p ∣ gateDenProd c := fun h => hndvd (dvd_mul_of_dvd_right h _)
  have hcop_all : ∀ k : Fin c.size, ∀ q : ℚ,
      (c.program.lines k).op = .const q → Nat.Coprime q.den p := fun k q hq => by
    refine (hp.coprime_iff_not_dvd.mpr fun hdvd => hndvd_den ?_).symm
    have hmem : (match (c.program.lines k).op with | .const r => r.den | _ => 1) ∣ gateDenProd c :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    rw [hq] at hmem
    exact hdvd.trans hmem
  have hcop : allDensCoprime p c.code.1 = true := (allDensCoprime_code_iff c p).mpr hcop_all
  refine ⟨hcop, ?_⟩
  rw [ratModularOutputs_code_eq c hcop x]
  have hrel := (zmod_eval_rel c hcop_all x).2
  simp only [List.getD_cons_zero]
  intro hval0
  set r := (c.mapOp (ArithOp.map fun q : ℚ => (q.num : ZMod p) * (q.den : ZMod p)⁻¹)).eval
      (arithInterpretation (ZMod p)) (fun i => (x i : ZMod p)) 0
  have hr0 : r = 0 := by
    rw [← ZMod.natCast_zmod_val r, hval0, Nat.cast_zero]
  rw [hr0, mul_zero] at hrel
  have hdvd_int : (p : ℤ) ∣ (c.eval (arithInterpretation ℚ) (fun i => (x i : ℚ)) 0).num :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hrel.symm
  exact hndvd_num (Int.ofNat_dvd_left.mp hdvd_int)

/-! ### Prime-counting lower bound and prime divisor bound -/

private theorem two_pow_le_twelve_mul_card_good_primes {K N B : ℕ} (hK : 2 ≤ K) (hN : 0 < N)
    (hNB : N ≤ 2 ^ B) (hKB : 12 * K * B ≤ 2 ^ K) :
    2 ^ K ≤ 12 * K *
      (((Finset.Ico (2 ^ (K - 1)) (2 ^ K)).filter Nat.Prime).filter fun p => ¬ p ∣ N).card := by
  have hpd := Nat.two_pow_sub_one_le_three_mul_card_primes hK
  have hprimes : 2 ^ K ≤ 6 * K * ((Finset.Ico (2 ^ (K - 1)) (2 ^ K)).filter Nat.Prime).card := by
    have hpow : 2 ^ K = 2 * 2 ^ (K - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc 2 ^ K = 2 * 2 ^ (K - 1) := hpow
      _ ≤ 2 * (3 * K * ((Finset.Ico (2 ^ (K - 1)) (2 ^ K)).filter Nat.Prime).card) :=
        Nat.mul_le_mul_left 2 hpd
      _ = 6 * K * ((Finset.Ico (2 ^ (K - 1)) (2 ^ K)).filter Nat.Prime).card := by ring
  have hbad : (((Finset.Ico (2 ^ (K - 1)) (2 ^ K)).filter Nat.Prime).filter fun p => p ∣ N).card ≤
      B := by
    refine (Finset.card_le_card fun p hp => ?_).trans
      ((Nat.card_primeFactors_le_log N).trans
        ((Nat.log_mono_right hNB).trans_eq (Nat.log_pow Nat.one_lt_two B)))
    simp only [Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, hN.ne'⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.Ico (2 ^ (K - 1)) (2 ^ K)).filter Nat.Prime) (p := fun p => p ∣ N)
  nlinarith

private theorem twelve_mul_modWidth_mul_bound_le (L : ℕ) :
    12 * (3 * L + 10) * ((2 * L + 3) * 2 ^ L) ≤ 2 ^ (3 * L + 10) := by
  have hL : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have h1 : 3 * L + 10 ≤ 10 * 2 ^ L := by omega
  have h2 : 2 * L + 3 ≤ 3 * 2 ^ L := by omega
  calc 12 * (3 * L + 10) * ((2 * L + 3) * 2 ^ L)
      ≤ 12 * (10 * 2 ^ L) * ((3 * 2 ^ L) * 2 ^ L) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 12 h1) (Nat.mul_le_mul_right _ h2)
    _ = 360 * (2 ^ L * 2 ^ L * 2 ^ L) := by ring
    _ ≤ 1024 * (2 ^ L * 2 ^ L * 2 ^ L) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ (3 * L + 10) := by
        rw [show 3 * L + 10 = L + L + L + 10 by omega, pow_add, pow_add, pow_add]
        norm_num
        ring

/-! ### Single-trial randomized verifier and polynomial-time certificate -/

/-- One randomized non-zero trial for a rational arithmetic circuit: read `n` inputs of width
`L + 2` bits and a modulus `m` of `3 * L + 10` bits, require `2 ≤ m` and coprimality with all
constant denominators, and test whether the modular output is nonzero. -/
private def pitTrialVerifier (p : (Σ n, Circuit (arithSignature ℚ) n 1) × List Bool) : Bool :=
  let L := (encRatArithCircuit 1 p.1).length
  let w := L + 2
  let K := 3 * L + 10
  let xs := (BitString.listRows p.1.1 w p.2).map ofBits
  let m := ofBits ((p.2.drop (p.1.1 * w)).take K)
  decide (2 ≤ m) && allDensCoprime m p.1.2.code.1 &&
    decide (1 ≤ (ratModularOutputs m xs p.1.2.code).getD 0 0)

private abbrev encRatCode : (List (ArithOp ℚ × List ℕ) × List ℕ) ↪ List Bool :=
  Circuit.encCode (ArithOp.encoding encRat)

private abbrev encRatModularArgs :
    (ℕ × List ℕ × (List (ArithOp ℚ × List ℕ) × List ℕ)) ↪ List Bool :=
  encProd encNat (encProd (encList encNat) encRatCode)

attribute [local fun_prop] binary_mod' binary_gcd' binary_modInv' in
private theorem computableInPolyTime_allDensCoprime :
    ComputableInPolyTime (fun p : ℕ × List (ArithOp ℚ × List ℕ) => allDensCoprime p.1 p.2)
      (encProd encNat (encList (Circuit.encGate (ArithOp.encoding encRat)))) encBool := by
  let encP := encProd encNat (Circuit.encGate (ArithOp.encoding encRat))
  have htag : ComputableInPolyTime (fun q : ℕ × (ArithOp ℚ × List ℕ) => ArithOp.equivSum q.2.1)
      encP (encSum encBool encRat) :=
    (by polytime : ComputableInPolyTime (fun q : ℕ × (ArithOp ℚ × List ℕ) => q.2.1)
      encP (ArithOp.encoding encRat)).of_enc_eq fun _ => rfl
  have htest : ComputableInPolyTime
      (fun q : ℕ × (ArithOp ℚ × List ℕ) =>
        (ArithOp.equivSum q.2.1).elim (fun _ => true) (fun r => decide (Nat.gcd r.den q.1 = 1)))
      encP encBool :=
    sumElimWithInput htag (.const true) (by polytime)
  exact allWith htest (.fst _ _) (.snd _ _)

attribute [local fun_prop] binary_mod' binary_modInv' in
private theorem computableInPolyTime_ratModularOutputs :
    ComputableInPolyTime (fun q => ratModularOutputs q.1 q.2.1 q.2.2)
      encRatModularArgs (encList encNat) := by
  have hres : ComputableInPolyTime
      (fun p : (ℕ × List ℕ × (List (ArithOp ℚ × List ℕ) × List ℕ)) × ℚ =>
        ratToMod p.1.1 p.2)
      (encProd encRatModularArgs encRat) encNat := by
    polytime [ratToMod]
  have hcode := computableInPolyTime_code_arithOp_map
    (f := fun (q : ℕ × List ℕ × (List (ArithOp ℚ × List ℕ) × List ℕ)) (r : ℚ) => ratToMod q.1 r)
    (code := fun q => q.2.2) (encIn := encRatModularArgs) (by polytime) hres
  exact computableInPolyTime_modularOutputs.comp
    ((by polytime : ComputableInPolyTime (fun q => q.1) encRatModularArgs encNat).prod
      ((by polytime : ComputableInPolyTime (fun q => q.2.1) encRatModularArgs
        (encList encNat)).prod hcode))

private theorem computableInPolyTime_pitTrialVerifier :
    ComputableInPolyTime pitTrialVerifier
      (encProd (encRatArithCircuit 1) encBits) encBool := by
  let encIn := encProd (encRatArithCircuit 1) encBits
  have hL : ComputableInPolyTime (fun p : (Σ n, Circuit (arithSignature ℚ) n 1) × List Bool =>
      (encRatArithCircuit 1 p.1).length) encIn encUnary := by polytime
  have hview := (Circuit.computableInPolyTime_arity_code (σ := arithSignature ℚ)
    (ArithOp.encoding encRat) 1).comp (.fst (encRatArithCircuit 1) encBits)
  have hn : ComputableInPolyTime (fun p : (Σ n, Circuit (arithSignature ℚ) n 1) × List Bool =>
      p.1.1) encIn encUnary := hview.fst'
  have hcode : ComputableInPolyTime (fun p : (Σ n, Circuit (arithSignature ℚ) n 1) × List Bool =>
      p.1.2.code) encIn encRatCode := hview.snd'
  have hxs : ComputableInPolyTime
      (fun p : (Σ n, Circuit (arithSignature ℚ) n 1) × List Bool =>
        (BitString.listRows p.1.1 ((encRatArithCircuit 1 p.1).length + 2) p.2).map ofBits)
      encIn (encList encNat) := by
    have hrows : ComputableInPolyTime
        (fun p : (Σ n, Circuit (arithSignature ℚ) n 1) × List Bool =>
          BitString.listRows p.1.1 ((encRatArithCircuit 1 p.1).length + 2) p.2)
        encIn (encList encBits) := by polytime
    exact (ComputableInPolyTime.map bitsToNat).comp hrows
  have hm : ComputableInPolyTime
      (fun p : (Σ n, Circuit (arithSignature ℚ) n 1) × List Bool =>
        ofBits ((p.2.drop (p.1.1 * ((encRatArithCircuit 1 p.1).length + 2))).take
          (3 * (encRatArithCircuit 1 p.1).length + 10)))
      encIn encNat := by polytime
  have hcop : ComputableInPolyTime
      (fun p : (Σ n, Circuit (arithSignature ℚ) n 1) × List Bool =>
        allDensCoprime (ofBits ((p.2.drop (p.1.1 * ((encRatArithCircuit 1 p.1).length + 2))).take
          (3 * (encRatArithCircuit 1 p.1).length + 10))) p.1.2.code.1)
      encIn encBool :=
    computableInPolyTime_allDensCoprime.comp (hm.prod hcode.fst')
  have hout : ComputableInPolyTime
      (fun p : (Σ n, Circuit (arithSignature ℚ) n 1) × List Bool =>
        (ratModularOutputs
          (ofBits ((p.2.drop (p.1.1 * ((encRatArithCircuit 1 p.1).length + 2))).take
            (3 * (encRatArithCircuit 1 p.1).length + 10)))
          ((BitString.listRows p.1.1 ((encRatArithCircuit 1 p.1).length + 2) p.2).map ofBits)
          p.1.2.code).getD 0 0)
      encIn encNat :=
    listGetD_binary 0 (encL := encList encNat)
      (computableInPolyTime_ratModularOutputs.comp (hm.prod (hxs.prod hcode))) (.const 0)
  have h2m := binary_le' (.const 2) hm
  have hne := binary_le' (.const 1) hout
  exact (bool_and' (bool_and' h2m hcop) hne).of_enc_eq fun _ => rfl

/-! ### Counting accepting coins via Schwartz–Zippel and prime density -/

private theorem pitTrialVerifier_eq_false_of_mem_PIT {a : Σ n, Circuit (arithSignature ℚ) n 1}
    (ha : a ∈ PIT) (r : List Bool) : pitTrialVerifier (a, r) = false := by
  rcases a with ⟨n, c⟩
  unfold pitTrialVerifier
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
  by_cases hm : 2 ≤ ofBits ((r.drop (n * ((encRatArithCircuit 1 ⟨n, c⟩).length + 2))).take
      (3 * (encRatArithCircuit 1 ⟨n, c⟩).length + 10))
  · by_cases hcop : allDensCoprime
        (ofBits ((r.drop (n * ((encRatArithCircuit 1 ⟨n, c⟩).length + 2))).take
          (3 * (encRatArithCircuit 1 ⟨n, c⟩).length + 10))) c.code.1 = true
    · right
      set L := (encRatArithCircuit 1 ⟨n, c⟩).length
      set w := L + 2
      set m := ofBits ((r.drop (n * w)).take (3 * L + 10))
      set xs : Fin n → ℕ := fun i =>
        ofBits (List.ofFn (BitString.block (BitString.ofList (n * w) r) i))
      have hxs : (BitString.listRows n w r).map ofBits = List.ofFn xs := by
        rw [BitString.listRows_eq_ofFn, List.map_ofFn]
        rfl
      rw [hxs, ratModularOutputs_eq_zero_of_eval_zero hm c hcop xs
        ((mem_PIT_iff_forall_eval_zero c).mp ha fun i => (xs i : ℚ))]
      omega
    · left; right; exact Bool.eq_false_iff.mpr hcop
  · left; left; omega

private theorem listRows_take_eq {n w k : ℕ} (hk : n * w ≤ k) (r : List Bool) :
    BitString.listRows n w (r.take k) = BitString.listRows n w r := by
  rw [BitString.listRows_eq_ofFn, BitString.listRows_eq_ofFn, ← BitString.ofList_take (n * w),
    List.take_take, Nat.min_eq_left hk, BitString.ofList_take]

private theorem pitTrialVerifier_take_eq (a : Σ n, Circuit (arithSignature ℚ) n 1)
    (r : List Bool) :
    let L := (encRatArithCircuit 1 a).length
    pitTrialVerifier (a, r.take (a.1 * (L + 2) + (3 * L + 10))) = pitTrialVerifier (a, r) := by
  intro L
  set w := L + 2
  set K := 3 * L + 10
  unfold pitTrialVerifier
  dsimp only
  rw [listRows_take_eq (Nat.le_add_right (a.1 * w) K), List.drop_take,
    Nat.add_sub_cancel_left, List.take_take, min_self]

private theorem card_filter_eval_ne_zero_ge {n w : ℕ} (c : Circuit (arithSignature ℚ) n 1)
    (hne : c.polynomial 0 ≠ 0) (hw : 4 * 2 ^ c.size ≤ 2 ^ w) :
    (2 ^ w) ^ n ≤ 2 * (Finset.univ.filter fun x : Fin n → Fin (2 ^ w) =>
      c.eval (arithInterpretation ℚ) (fun i => ((x i).val : ℚ)) 0 ≠ 0).card := by
  have hdeg : 2 * (c.polynomial 0).totalDegree ≤ Fintype.card (Fin (2 ^ w)) := by
    rw [Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_left 2 (c.totalDegree_polynomial_le_two_pow 0)) (by omega)
  have hinj : Function.Injective (fun a : Fin (2 ^ w) => ((a : ℕ) : ℚ)) :=
    Nat.cast_injective.comp Fin.val_injective
  simpa only [Fintype.card_fin, Circuit.eval_polynomial] using
    MvPolynomial.card_le_two_mul_card_filter_eval_ne_zero hne hinj hdeg

private theorem trial_inner_acceptCount_ge {n : ℕ} (c : Circuit (arithSignature ℚ) n 1)
    (u : BitString (n * ((encRatArithCircuit 1 ⟨n, c⟩).length + 2)))
    (hu : c.eval (arithInterpretation ℚ)
      (fun i => (((BitString.equivFin _ (BitString.block u i)).val : ℕ) : ℚ)) 0 ≠ 0) :
    let L := (encRatArithCircuit 1 ⟨n, c⟩).length
    let K := 3 * L + 10
    2 ^ K ≤ 12 * K * (Finset.univ.filter fun v : BitString K =>
      pitTrialVerifier (⟨n, c⟩, List.ofFn u ++ List.ofFn v) = true).card := by
  intro L K
  let w := L + 2
  set x : Fin n → ℕ := fun i => (BitString.equivFin w (BitString.block u i)).val
  set N := (c.eval (arithInterpretation ℚ) (fun i => (x i : ℚ)) 0).num.natAbs * gateDenProd c
  have hNpos : 0 < N :=
    Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hu)) (gateDenProd_pos c)
  have hNle : N ≤ 2 ^ ((2 * L + 3) * 2 ^ L) :=
    eval_num_mul_gateDenProd_le c x fun i => (BitString.equivFin w (BitString.block u i)).isLt
  have hprimes := two_pow_le_twelve_mul_card_good_primes (K := K) (by omega) hNpos hNle
    (twelve_mul_modWidth_mul_bound_le L)
  refine hprimes.trans (Nat.mul_le_mul_left (12 * K) ?_)
  refine Finset.card_le_card_of_injOn
    (fun p => (BitString.equivFin K).symm ⟨p % 2 ^ K, Nat.mod_lt _ (by positivity)⟩) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have hp_mod : p % 2 ^ K = p := Nat.mod_eq_of_lt hp.1.1.2
    set v := (BitString.equivFin K).symm ⟨p % 2 ^ K, Nat.mod_lt _ (by positivity)⟩
    have hv_ofBits : ofBits (List.ofFn v) = p := by
      rw [ofBits_ofFn, Equiv.apply_symm_apply]
      exact hp_mod
    have hdrop : ((List.ofFn u ++ List.ofFn v).drop (n * w)).take K = List.ofFn v := by
      rw [List.drop_left' (List.length_ofFn), List.take_of_length_le (List.length_ofFn.le)]
    have hrows : (BitString.listRows n w (List.ofFn u ++ List.ofFn v)).map ofBits =
        List.ofFn x := by
      rw [← listRows_take_eq (le_refl (n * w)), List.take_left' (List.length_ofFn),
        BitString.listRows_ofFn, List.map_ofFn]
      congr 1; funext i
      exact ofBits_ofFn (BitString.block u i)
    obtain ⟨hcop, hres⟩ := ratModularOutputs_ne_zero_of_prime_not_dvd hp.1.2 c x hp.2
    unfold pitTrialVerifier
    dsimp only
    rw [hrows, hdrop, hv_ofBits]
    simp only [hp.1.2.two_le, hcop, decide_true, Bool.true_and, decide_eq_true_eq]
    omega
  · intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hp hq
    have hfin := congrArg (fun b => (BitString.equivFin K b).val) heq
    simp only [Equiv.apply_symm_apply] at hfin
    rwa [Nat.mod_eq_of_lt hp.1.1.2, Nat.mod_eq_of_lt hq.1.1.2] at hfin

private theorem trial_acceptCount_ge_core {n : ℕ} (c : Circuit (arithSignature ℚ) n 1)
    (hne : c.polynomial 0 ≠ 0) :
    let L := (encRatArithCircuit 1 ⟨n, c⟩).length
    let w := L + 2
    let K := 3 * L + 10
    2 ^ (n * w + K) ≤ 24 * K *
      (Finset.univ.filter fun r : BitString (n * w + K) =>
        pitTrialVerifier (⟨n, c⟩, List.ofFn r) = true).card := by
  intro L w K
  let g (u v : List Bool) : Prop := pitTrialVerifier (⟨n, c⟩, u ++ v) = true
  have hsplit : (Finset.univ.filter fun r : BitString (n * w + K) =>
        pitTrialVerifier (⟨n, c⟩, List.ofFn r) = true).card =
      ∑ u : BitString (n * w),
        (Finset.univ.filter fun v : BitString K =>
          pitTrialVerifier (⟨n, c⟩, List.ofFn u ++ List.ofFn v) = true).card := by
    have h := BitString.card_filter_ofFn_add (n * w) K g
    convert h using 2
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, List.take_append_drop]
  rw [hsplit]
  let ex : BitString (n * w) ≃ (Fin n → Fin (2 ^ w)) :=
    BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => BitString.equivFin w)
  have hsum_ge :
      (Finset.univ.filter fun u : BitString (n * w) =>
        c.eval (arithInterpretation ℚ) (fun i => ((ex u i).val : ℚ)) 0 ≠ 0).card * 2 ^ K ≤
      12 * K * ∑ u : BitString (n * w),
        (Finset.univ.filter fun v : BitString K =>
          pitTrialVerifier (⟨n, c⟩, List.ofFn u ++ List.ofFn v) = true).card := by
    rw [Finset.mul_sum]
    calc _ = ∑ _u ∈ Finset.univ.filter (fun u : BitString (n * w) =>
            c.eval (arithInterpretation ℚ) (fun i => ((ex u i).val : ℚ)) 0 ≠ 0), 2 ^ K := by
          simp
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u : BitString (n * w) =>
            c.eval (arithInterpretation ℚ) (fun i => ((ex u i).val : ℚ)) 0 ≠ 0),
            12 * K * (Finset.univ.filter fun v : BitString K =>
              pitTrialVerifier (⟨n, c⟩, List.ofFn u ++ List.ofFn v) = true).card :=
          Finset.sum_le_sum fun u hu => trial_inner_acceptCount_ge c u (Finset.mem_filter.mp hu).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcard_x : (Finset.univ.filter fun u : BitString (n * w) =>
        c.eval (arithInterpretation ℚ) (fun i => ((ex u i).val : ℚ)) 0 ≠ 0).card =
      (Finset.univ.filter fun x : Fin n → Fin (2 ^ w) =>
        c.eval (arithInterpretation ℚ) (fun i => ((x i).val : ℚ)) 0 ≠ 0).card :=
    Finset.card_equiv ex fun _ => by simp
  have hsz := card_filter_eval_ne_zero_ge (w := w) c hne (by
    have hs : c.size ≤ L :=
      Circuit.size_le_length_encCircuit (σ := arithSignature ℚ) (ArithOp.encoding encRat) ⟨n, c⟩
    calc 4 * 2 ^ c.size = 2 ^ (c.size + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega))
  rw [← hcard_x] at hsz
  calc 2 ^ (n * w + K)
      = (2 ^ w) ^ n * 2 ^ K := by rw [pow_add, mul_comm n w, pow_mul]
    _ ≤ 2 * (Finset.univ.filter fun u : BitString (n * w) =>
          c.eval (arithInterpretation ℚ) (fun i => ((ex u i).val : ℚ)) 0 ≠ 0).card * 2 ^ K :=
        Nat.mul_le_mul_right _ hsz
    _ = 2 * ((Finset.univ.filter fun u : BitString (n * w) =>
          c.eval (arithInterpretation ℚ) (fun i => ((ex u i).val : ℚ)) 0 ≠ 0).card * 2 ^ K) :=
        mul_assoc ..
    _ ≤ 2 * (12 * K * _) := Nat.mul_le_mul_left 2 hsum_ge
    _ = 24 * K * _ := by ring

private noncomputable def trialCoinPoly : Polynomial ℕ :=
  Polynomial.X ^ 2 + 5 * Polynomial.X + 10

private noncomputable def trialAmpPoly : Polynomial ℕ :=
  72 * Polynomial.X + 240

private theorem trial_acceptCount_ge {a : Σ n, Circuit (arithSignature ℚ) n 1} (ha : a ∉ PIT) :
    2 ^ trialCoinPoly.eval (encRatArithCircuit 1 a).length ≤
      trialAmpPoly.eval (encRatArithCircuit 1 a).length *
        acceptCount pitTrialVerifier a (trialCoinPoly.eval (encRatArithCircuit 1 a).length) := by
  rcases a with ⟨n, c⟩
  set L := (encRatArithCircuit 1 ⟨n, c⟩).length
  set w := L + 2
  set K := 3 * L + 10
  have hcoin : trialCoinPoly.eval L = L * w + K := by
    simp [trialCoinPoly, w, K]; ring
  have hamp : trialAmpPoly.eval L = 24 * K := by
    simp [trialAmpPoly, K]; ring
  have hn : n ≤ L :=
    Circuit.le_length_encCircuit (σ := arithSignature ℚ) (ArithOp.encoding encRat) ⟨n, c⟩
  have hk_le : n * w + K ≤ trialCoinPoly.eval L := by
    rw [hcoin]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right w hn) K
  have hacc : acceptCount pitTrialVerifier ⟨n, c⟩ (trialCoinPoly.eval L) =
      2 ^ (trialCoinPoly.eval L - (n * w + K)) *
        (Finset.univ.filter fun r : BitString (n * w + K) =>
          pitTrialVerifier (⟨n, c⟩, List.ofFn r) = true).card := by
    unfold acceptCount
    rw [← BitString.card_filter_take hk_le fun s => pitTrialVerifier (⟨n, c⟩, s) = true]
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
    rw [pitTrialVerifier_take_eq]
  have hcore := trial_acceptCount_ge_core c (by simpa [PIT] using ha)
  rw [hamp, hacc, ← Nat.pow_sub_mul_pow 2 hk_le]
  calc 2 ^ (trialCoinPoly.eval L - (n * w + K)) * 2 ^ (n * w + K)
      ≤ 2 ^ (trialCoinPoly.eval L - (n * w + K)) * (24 * K * _) := Nat.mul_le_mul_left _ hcore
    _ = 24 * K * (2 ^ (trialCoinPoly.eval L - (n * w + K)) * _) := by ring

/-! ### Main complexity-class memberships -/

/-- **Rational Polynomial Identity Testing lies in `coRP`** [KabanetsImpagliazzo2004],
[AroraBarak07]: repeating `pitTrialVerifier` `72 * L + 240` times decides `PITᶜ` with one-sided
error in polynomial time. -/
theorem PIT_mem_coRP : PIT ∈ coRP (encRatArithCircuit 1) := by
  rw [mem_coRP]
  refine ⟨trialAmpPoly * trialCoinPoly,
    repeatAny (encRatArithCircuit 1) trialAmpPoly trialCoinPoly pitTrialVerifier,
    computableInPolyTime_repeatAny computableInPolyTime_pitTrialVerifier _ _,
    fun a => ⟨fun ha => two_pow_le_two_mul_acceptCount_repeatAny (trial_acceptCount_ge ha),
      fun ha => ?_⟩⟩
  have ha' : a ∈ PIT := by simpa using ha
  rw [Polynomial.eval_mul]
  intro r
  rw [← Bool.not_eq_true, repeatAny_ofFn_eq_true_iff]
  simp [pitTrialVerifier_eq_false_of_mem_PIT ha']

/-- **Integer Polynomial Identity Testing lies in `coRP`** [KabanetsImpagliazzo2004], via
`polyTimeReducible_IntPIT_PIT` and closure of `coRP` under polynomial-time reductions. -/
theorem IntPIT_mem_coRP : IntPIT ∈ coRP (encIntArithCircuit 1) :=
  polyTimeReducible_IntPIT_PIT.mem_coRP PIT_mem_coRP

/-! ### Concrete checks of modular evaluation and coprimality guard -/

-- `(1/3) * x + (-1/3) * x`: coprimality passes for composite `m = 10`, rejects `m = 6`,
-- and modular evaluation yields `[0]` modulo `10` for every integer input `x`.
private example (x : Fin 1 → ℕ) :
    let c : Circuit (arithSignature ℚ) 1 1 :=
      (Circuit.oneGate (σ := arithSignature ℚ) .add ![0, 1]).comp
        (Circuit.pi ![
          (Circuit.oneGate (σ := arithSignature ℚ) .mul ![0, 1]).comp
            (Circuit.pi ![Circuit.wiring _ fun _ => 0,
              Circuit.oneGate (.const (mkRat 1 3)) Fin.elim0]),
          (Circuit.oneGate (σ := arithSignature ℚ) .mul ![0, 1]).comp
            (Circuit.pi ![Circuit.wiring _ fun _ => 0,
              Circuit.oneGate (.const (mkRat (-1) 3)) Fin.elim0])])
    allDensCoprime 10 c.code.1 = true ∧
      allDensCoprime 6 c.code.1 = false ∧
      (ratModularOutputs 10 (List.ofFn x) c.code).getD 0 0 = 0 := by
  intro c
  have h10 : allDensCoprime 10 c.code.1 = true := by decide
  have h6 : allDensCoprime 6 c.code.1 = false := by decide
  have hzero : c.eval (arithInterpretation ℚ) (fun i => (x i : ℚ)) 0 = 0 := by
    simp only [c, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi, Circuit.eval_wiring,
      arithInterpretation, arithInterpretationWith_add, arithInterpretationWith_mul,
      arithInterpretationWith_const, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hsum : mkRat 1 3 + mkRat (-1) 3 = 0 := by
      rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
      norm_num
    rw [← mul_add, hsum, mul_zero]
  exact ⟨h10, h6, ratModularOutputs_eq_zero_of_eval_zero (by omega) c h10 x hzero⟩

-- `(1/2) * x + (1/3)` at `x = 1` equals `5/6`; modulo `7` it is `2`, while modulo `5` it is `0`.
private example :
    let c : Circuit (arithSignature ℚ) 1 1 :=
      (Circuit.oneGate (σ := arithSignature ℚ) .add ![0, 1]).comp
        (Circuit.pi ![
          (Circuit.oneGate (σ := arithSignature ℚ) .mul ![0, 1]).comp
            (Circuit.pi ![Circuit.wiring _ fun _ => 0,
              Circuit.oneGate (.const (mkRat 1 2)) Fin.elim0]),
          Circuit.oneGate (.const (mkRat 1 3)) Fin.elim0])
    allDensCoprime 7 c.code.1 = true ∧
      ratModularOutputs 7 [1] c.code = [2] ∧
      ratModularOutputs 5 [1] c.code = [0] := by
  intro c
  have h7 : allDensCoprime 7 c.code.1 = true := by decide
  have h5 : allDensCoprime 5 c.code.1 = true := by decide
  have heval : c.eval (arithInterpretation ℚ) (fun _ : Fin 1 => ((1 : ℕ) : ℚ)) 0 = 5 / 6 := by
    simp only [c, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi, Circuit.eval_wiring,
      arithInterpretation, arithInterpretationWith_add, arithInterpretationWith_mul,
      arithInterpretationWith_const, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Rat.mkRat_eq_div]
    norm_num
  have hnum : (5 / 6 : ℚ).num = 5 := by norm_num
  have hden : (5 / 6 : ℚ).den = 6 := by norm_num
  refine ⟨h7, ?_, ?_⟩
  · have h := ratModularOutputs_code_eq (m := 7) c h7 (fun _ => 1)
    rw [List.ofFn_succ, List.ofFn_zero] at h
    have hrel := (zmod_eval_rel (m := 7) c ((allDensCoprime_code_iff c 7).mp h7) (fun _ => 1)).2
    rw [heval, hnum, hden] at hrel
    have hmul := congrArg (fun z : ZMod 7 => (6 : ZMod 7) * z) hrel
    have h66 : (6 : ZMod 7) * (6 : ℕ) = 1 := by decide
    have h65 : (6 : ZMod 7) * (5 : ℤ) = 2 := by decide
    rw [← mul_assoc, h66, one_mul, h65] at hmul
    rw [h, hmul]
    rfl
  · have h := ratModularOutputs_code_eq (m := 5) c h5 (fun _ => 1)
    rw [List.ofFn_succ, List.ofFn_zero] at h
    have hrel := (zmod_eval_rel (m := 5) c ((allDensCoprime_code_iff c 5).mp h5) (fun _ => 1)).2
    rw [heval, hnum, hden] at hrel
    have h6 : ((6 : ℕ) : ZMod 5) = 1 := by decide
    have h5z : ((5 : ℤ) : ZMod 5) = 0 := by decide
    rw [h6, one_mul, h5z] at hrel
    rw [h, hrel]
    rfl

end Cslib.Circuits.Arithmetic
