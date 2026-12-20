/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Basic.Complex.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Ring

/-!
# Exact Quadratic Gauss Sums Modulo 4 over `𝔽₂`-Affine Subspaces

Implements a variable-elimination algorithm for exact evaluation of quadratic Gauss sums over
affine subspaces of `𝔽₂ⁿ`:
```
  ∑_{x ∈ {0,1}ⁿ : A x = b (mod 2)} i^{p + ∑_j c_j x_j + 2 ∑_{j < k} Q_{j,k} x_j x_k}
```
where `A x = b` is a dense `𝔽₂`-linear system (`Cslib.Complexity.XORSAT.Dense.System`), `p, c_j`
are residues modulo `4` (represented as pairs of Booleans `Bool × Bool`), and `Q` is an `n × n`
Boolean matrix.

Eliminating one variable per step (pivoted substitution into the quadratic phase when a pivot row
exists, and closed-form summation `1 + (-1)^{q₀·y} i^{c₀}` when the variable is free) produces a
closed-form Gaussian integer `2^E · (a + b i)` with `a, b ∈ {-1, 0, 1}` and `E ≤ 2n`.

## Main definitions

* `QuadGaussInput`: dense `𝔽₂`-affine system together with a quadratic phase modulo `4`.
* `GaussState`, `gaussStep`: single-variable elimination state and transition step.
* `GaussOutput`, `gaussCollapse`, `solveQuadGauss`: closed-form Gaussian integer evaluator.

## Main results

* `gaussStep_width`, `gaussStep_eval`: single-step width and exact sum invariants.
* `solveQuadGauss_correct`: exact complex evaluation theorem for well-formed inputs.
-/

public section

namespace Cslib.Complexity.QuadraticGaussSum

open Turing.MultiTapeTM
open Cslib.Complexity

/-! ### Two-Bit `ℤ/4ℤ` Arithmetic (`Bool × Bool`) -/

/-- Encoding for two-bit residues modulo `4` (`(b0, b1)` representing `b0 + 2 * b1`), stored
LSB-first as a framed pair `encProd encBool encBool` (framed low bit followed by high bit;
fixed width 4 bits). -/
abbrev encZ4 : (Bool × Bool) ↪ List Bool := encProd encBool encBool

/-- Framed list encoding of two-bit residues modulo `4` (`encList encZ4`): concatenation of
framed 4-bit `encZ4` entries. -/
abbrev encZ4List : List (Bool × Bool) ↪ List Bool := encList encZ4

/-- Framed list encoding of a Boolean matrix (`encList encBits`): concatenation of framed raw
bit-vector rows. -/
abbrev encBoolMat : List (List Bool) ↪ List Bool := encList encBits

/-- Convert a two-bit residue `(b0, b1)` to its canonical value in `{0, 1, 2, 3}`. -/
@[expose] def z4ToNat (z : Bool × Bool) : ℕ := z.1.toNat + 2 * z.2.toNat

/-- Addition modulo `4` on `Bool × Bool`. -/
@[expose] def z4Add (a b : Bool × Bool) : Bool × Bool :=
  (xor a.1 b.1, xor (xor a.2 b.2) (a.1 && b.1))

/-- Multiplication modulo `4` on `Bool × Bool`. -/
@[expose] def z4Mul (a b : Bool × Bool) : Bool × Bool :=
  (a.1 && b.1, xor (a.1 && b.2) (a.2 && b.1))

/-- Convert a natural number `k` to its residue `k mod 4` in `Bool × Bool`. -/
@[expose] def natToZ4 (k : ℕ) : Bool × Bool :=
  (k.testBit 0, k.testBit 1)

/-- Evaluate `i^z` in `ℂ` for `z : Bool × Bool`. -/
@[expose] def iPowZ4 (z : Bool × Bool) : ℂ := Complex.I ^ (z4ToNat z)

theorem z4ToNat_z4Add (a b : Bool × Bool) :
    z4ToNat (z4Add a b) = (z4ToNat a + z4ToNat b) % 4 := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;> decide

theorem z4ToNat_z4Mul (a b : Bool × Bool) :
    z4ToNat (z4Mul a b) = (z4ToNat a * z4ToNat b) % 4 := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;> decide

theorem z4ToNat_natToZ4 (k : ℕ) : z4ToNat (natToZ4 k) = k % 4 := by
  simp only [z4ToNat, natToZ4, Nat.testBit_zero, Nat.testBit_succ]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with hd | hd <;> simp [hk, hd] <;> omega

theorem iPowZ4_z4Add (a b : Bool × Bool) :
    iPowZ4 (z4Add a b) = iPowZ4 a * iPowZ4 b := by
  simp only [iPowZ4, z4ToNat_z4Add, ← Complex.I_pow_eq_pow_mod, pow_add]

theorem iPowZ4_natToZ4 (k : ℕ) : iPowZ4 (natToZ4 k) = Complex.I ^ k := by
  rw [iPowZ4, z4ToNat_natToZ4, ← Complex.I_pow_eq_pow_mod]

theorem iPowZ4_zero : iPowZ4 (false, false) = 1 := by simp [iPowZ4, z4ToNat]

theorem z4Add_comm (a b : Bool × Bool) : z4Add a b = z4Add b a := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;> rfl

theorem z4Add_assoc (a b c : Bool × Bool) : z4Add (z4Add a b) c = z4Add a (z4Add b c) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;> rcases c with ⟨_ | _, _ | _⟩ <;>
    rfl

theorem z4Add_zero_left (a : Bool × Bool) : z4Add (false, false) a = a := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rfl

theorem z4Add_zero_right (a : Bool × Bool) : z4Add a (false, false) = a := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rfl

theorem z4Mul_add_right (a b c : Bool × Bool) :
    z4Mul a (z4Add b c) = z4Add (z4Mul a b) (z4Mul a c) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;> rcases c with ⟨_ | _, _ | _⟩ <;>
    rfl

local instance : Std.Associative z4Add := ⟨z4Add_assoc⟩
local instance : Std.Commutative z4Add := ⟨z4Add_comm⟩

private theorem z4Add_high (q1 q2 : Bool) :
    (false, xor q1 q2) = z4Add (false, q1) (false, q2) :=
  (by decide : ∀ q1 q2, (false, xor q1 q2) = z4Add (false, q1) (false, q2)) q1 q2

private theorem iPowZ4_cases (b0 b1 : Bool) :
    iPowZ4 (b0, b1) = (if b1 then (-1 : ℂ) else 1) * (if b0 then Complex.I else 1) := by
  cases b0 <;> cases b1 <;>
    simp [iPowZ4, z4ToNat, show (1 + 2 : ℕ) = 3 from rfl, pow_succ]

/-! ### Quadratic Forms Modulo 4 and Exact XOR-to-Quadratic Identities -/

/-- Sum of linear terms `∑_{i < x.length} (if x[i] then lin[i] else 0)` modulo `4`. -/
@[expose] def evalLinZ4 (lin : List (Bool × Bool)) (x : List Bool) : Bool × Bool :=
  (List.zipWith (fun c b ↦ if b then c else (false, false)) lin x).foldl z4Add (false, false)

/-- Parity of the strictly upper-triangular quadratic form `∑_{i < j} Q[i][j] * x[i] * x[j]`. -/
@[expose] def evalQuadBit : List (List Bool) → List Bool → Bool
  | row :: qrest, b :: xrest =>
    xor (b && Cslib.BitString.listDot row.tail xrest) (evalQuadBit (qrest.map List.tail) xrest)
  | _, _ => false

/-- Total phase modulo `4` of `(qmat, lin, phase)` at assignment `x : List Bool`:
`phase + ∑_i lin[i] * x[i] + 2 * ∑_{i < j} qmat[i][j] * x[i] * x[j] (mod 4)`. -/
@[expose] def evalPhaseZ4 (qmat : List (List Bool)) (lin : List (Bool × Bool))
    (phase : Bool × Bool) (x : List Bool) : Bool × Bool :=
  z4Add (z4Add phase (evalLinZ4 lin x)) (false, evalQuadBit qmat x)

theorem evalLinZ4_cons (c : Bool × Bool) (lin : List (Bool × Bool)) (b : Bool) (x : List Bool) :
    evalLinZ4 (c :: lin) (b :: x) =
      z4Add (if b then c else (false, false)) (evalLinZ4 lin x) := by
  simp only [evalLinZ4, List.zipWith_cons_cons, List.foldl_cons, z4Add_zero_left]
  conv_lhs => rw [← z4Add_zero_right (if b then c else (false, false)), List.foldl_assoc]

theorem evalLinZ4_zipWith_add (l1 l2 : List (Bool × Bool)) (x : List Bool)
    (h1 : l1.length = x.length) (h2 : l2.length = x.length) :
    evalLinZ4 (List.zipWith z4Add l1 l2) x = z4Add (evalLinZ4 l1 x) (evalLinZ4 l2 x) := by
  match l1, l2, x with
  | a1 :: t1, a2 :: t2, b :: xs =>
    rw [List.zipWith_cons_cons, evalLinZ4_cons, evalLinZ4_cons, evalLinZ4_cons,
      evalLinZ4_zipWith_add t1 t2 xs (Nat.add_right_cancel h1) (Nat.add_right_cancel h2)]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, z4Add_zero_left]
    ac_rfl
  | [], [], [] => simp [evalLinZ4, z4Add_zero_left]
  | [], _, _ :: _ | _ :: _, _, [] | _, [], _ :: _ | _, _ :: _, [] => simp at h1 h2

theorem evalLinZ4_map_mul (c : Bool × Bool) (lin : List (Bool × Bool)) (x : List Bool) :
    evalLinZ4 (lin.map (z4Mul c)) x = z4Mul c (evalLinZ4 lin x) := by
  match lin, x with
  | a :: ls, b :: xs =>
    rw [List.map_cons, evalLinZ4_cons, evalLinZ4_cons, evalLinZ4_map_mul, z4Mul_add_right]
    cases b <;> simp [z4Mul]
  | [], _ | _, [] => simp [evalLinZ4, z4Mul]

private theorem evalLinZ4_map_high (r : Bool) (p x : List Bool) :
    evalLinZ4 (p.map fun b ↦ (false, r && b)) x = (false, r && Cslib.BitString.listDot p x) := by
  match p, x with
  | a :: ps, b :: xs =>
    rw [List.map_cons, evalLinZ4_cons, Cslib.BitString.listDot_cons, evalLinZ4_map_high]
    cases r <;> cases a <;> cases b <;> cases Cslib.BitString.listDot ps xs <;> decide
  | [], _ | _, [] => simp [evalLinZ4]

private theorem dot_and_const (a : Bool) (p x : List Bool) :
    Cslib.BitString.listDot (p.map fun b ↦ a && b) x = (a && Cslib.BitString.listDot p x) := by
  match p, x with
  | b :: ps, c :: xs =>
    rw [List.map_cons, Cslib.BitString.listDot_cons, Cslib.BitString.listDot_cons, dot_and_const]
    cases a <;> simp [Bool.add_eq_xor, Bool.mul_eq_and]
  | [], _ | _, [] => simp

private theorem listDot_cons_headD (v : List Bool) (b : Bool) (a : List Bool) :
    Cslib.BitString.listDot v (b :: a) =
      xor (v.headD false && b) (Cslib.BitString.listDot v.tail a) := by
  cases v <;> simp [Bool.add_eq_xor, Bool.mul_eq_and]

-- The executable matrix remains a list of rows. Its square dimension is closed under
-- the three operations used in elimination: forming outer products, adding, and deleting a pivot.
private abbrev Square (k : ℕ) (q : List (List Bool)) : Prop :=
  q.length = k ∧ ∀ row ∈ q, row.length = k

private theorem square_outer {k : ℕ} {p q : List Bool} (hp : p.length = k) (hq : q.length = k)
    (f : Bool → Bool → Bool) : Square k (p.map fun a => q.map (f a)) :=
  ⟨by simp [hp], fun _ h => (List.mem_map.mp h).elim fun _ h => by simp [← h.2, hq]⟩

private theorem square_xor {k : ℕ} {p q : List (List Bool)} (hp : Square k p)
    (hq : Square k q) : Square k (List.zipWith (List.zipWith xor) p q) :=
  ⟨by simp [hp.1, hq.1], fun _ hrow => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    have hlt := lt_min_iff.mp (List.length_zipWith ▸ hi)
    simp [hp.2 _ (List.getElem_mem hlt.1), hq.2 _ (List.getElem_mem hlt.2)]⟩

private theorem square_tail {k : ℕ} {q : List (List Bool)} (hq : Square (k + 1) q) :
    Square k (q.tail.map List.tail) :=
  ⟨by simp [hq.1], by grind [List.mem_of_mem_tail]⟩

private theorem evalQuadBit_mask (a : Bool) (q : List (List Bool)) (x : List Bool) :
    evalQuadBit (q.map (List.map (a && ·))) x = (a && evalQuadBit q x) := by
  match q, x with
  | row :: rows, b :: xs =>
    rw [List.map_cons, evalQuadBit, evalQuadBit, ← List.map_tail, dot_and_const,
      show (rows.map (List.map (a && ·))).map List.tail =
          (rows.map List.tail).map (List.map (a && ·))
        by simp only [List.map_map, Function.comp_def, ← List.map_tail],
      evalQuadBit_mask]
    cases a <;> simp
  | [], _ | _, [] => simp [evalQuadBit]

theorem evalQuadBit_zipWith_xor (q1 q2 : List (List Bool)) (x : List Bool)
    (h1 : q1.length = x.length ∧ ∀ r ∈ q1, r.length = x.length)
    (h2 : q2.length = x.length ∧ ∀ r ∈ q2, r.length = x.length) :
    evalQuadBit (List.zipWith (List.zipWith xor) q1 q2) x =
      xor (evalQuadBit q1 x) (evalQuadBit q2 x) := by
  match q1, q2, x with
  | r1 :: t1, r2 :: t2, b :: xs =>
    rw [List.zipWith_cons_cons, evalQuadBit, evalQuadBit, evalQuadBit, List.tail_zipWith,
      show (List.zipWith (List.zipWith xor) t1 t2).map List.tail =
          List.zipWith (List.zipWith xor) (t1.map List.tail) (t2.map List.tail) by
        simp only [List.map_zipWith, List.tail_zipWith,
          List.zipWith_map_left, List.zipWith_map_right],
      evalQuadBit_zipWith_xor (t1.map List.tail) (t2.map List.tail) xs
        (square_tail h1) (square_tail h2),
      show (xor : Bool → Bool → Bool) = Bool.xor from rfl,
      Cslib.BitString.listDot_zipWith_xor
        (by simp [h1.2 r1 List.mem_cons_self, h2.2 r2 List.mem_cons_self])]
    exact (by decide : ∀ b d1 d2 q1 q2 : Bool,
      xor (b && xor d1 d2) (xor q1 q2) = xor (xor (b && d1) q1) (xor (b && d2) q2)) b _ _ _ _
  | [], [], [] => simp [evalQuadBit]
  | [], _, _ :: _ | _ :: _, _, [] | _, [], _ :: _ | _, _ :: _, [] => simp at h1 h2

private theorem evalQuadBit_outer_cons (a c b : Bool) (ps qs xs : List Bool) :
    evalQuadBit ((a :: ps).map fun u ↦ (c :: qs).map fun v ↦ u && v) (b :: xs) =
      xor ((a && b) && Cslib.BitString.listDot qs xs)
        (evalQuadBit (ps.map fun u ↦ qs.map fun v ↦ u && v) xs) := by
  simp only [List.map_cons, evalQuadBit, List.tail_cons, List.map_map, Function.comp_def,
    dot_and_const, Bool.and_left_comm b, Bool.and_assoc]

/-- **Fundamental XOR-to-Quadratic Identity in `ℤ/4ℤ`**:
for any Boolean vector `p` and assignment `x` of the same length,
`(dot p x : ℤ/4ℤ) = ∑_i p[i] * x[i] + 2 * ∑_{i < j} (p[i] ∧ p[j]) * x[i] * x[j]`. -/
theorem dot_toZ4_eq_lin_quad (p x : List Bool) (hlen : p.length = x.length) :
    (Cslib.BitString.listDot p x, false) =
      z4Add
        (evalLinZ4 (p.map fun b ↦ if b then (true, false) else (false, false)) x)
        (false, evalQuadBit (p.map fun a ↦ p.map fun b ↦ a && b) x) := by
  match p, x with
  | a :: qs, b :: xs =>
    rw [Cslib.BitString.listDot_cons, Bool.add_eq_xor, Bool.mul_eq_and,
      List.map_cons, evalLinZ4_cons, evalQuadBit_outer_cons,
      (by decide : ∀ u v : Bool,
        (xor u v, false) = z4Add (z4Add (u, false) (v, false)) (false, u && v)),
      dot_toZ4_eq_lin_quad qs xs (Nat.add_right_cancel hlen), z4Add_high,
      (by decide : ∀ a b : Bool,
        (if b then (if a then (true, false) else (false, false)) else (false, false)) =
          (a && b, false)) a b]
    ac_rfl
  | [], [] => simp [evalLinZ4, evalQuadBit, z4Add]
  | [], _ :: _ | _ :: _, [] => simp at hlen

/-- **Bilinear-Product Identity modulo 4**:
`2 * (dot p x) * (dot q x) = 2 * ∑_i (p[i] ∧
  q[i]) x[i] + 2 * ∑_{i < j} (p[i] q[j] ⊕ p[j] q[i]) x[i] x[j]`. -/
theorem two_mul_dot_mul_dot (p q x : List Bool)
    (hp : p.length = x.length) (hq : q.length = x.length) :
    (false, Cslib.BitString.listDot p x && Cslib.BitString.listDot q x) =
      z4Add
        (evalLinZ4 (List.zipWith (fun a b ↦ (false, a && b)) p q) x)
        (false, evalQuadBit (List.zipWith (List.zipWith xor)
          (p.map fun a ↦ q.map fun b ↦ a && b)
          (q.map fun a ↦ p.map fun b ↦ a && b)) x) := by
  rw [evalQuadBit_zipWith_xor _ _ _ (square_outer hp hq (· && ·)) (square_outer hq hp (· && ·))]
  induction x generalizing p q with
  | nil => cases p <;> cases q <;> simp_all [evalLinZ4, evalQuadBit, z4Add]
  | cons b xs ih =>
    obtain ⟨a, ps, rfl⟩ := List.exists_cons_of_length_eq_add_one hp
    obtain ⟨c, qs, rfl⟩ := List.exists_cons_of_length_eq_add_one hq
    simp only [Cslib.BitString.listDot_cons, Bool.add_eq_xor, Bool.mul_eq_and,
      List.zipWith_cons_cons, evalLinZ4_cons, evalQuadBit_outer_cons]
    rw [(by decide : ∀ u1 u2 s1 s2 : Bool,
          (false, xor u1 s1 && xor u2 s2) =
            z4Add (z4Add (false, u1 && u2) (false, s1 && s2)) (false, xor (u1 && s2) (u2 && s1))),
      ih ps qs (Nat.add_right_cancel hp) (Nat.add_right_cancel hq),
      (by decide : ∀ a b c : Bool,
        (if b then (false, a && c) else (false, false)) = (false, (a && b) && (c && b))) a b c]
    simp only [z4Add_high]
    ac_rfl

private theorem evalPhaseZ4_cons (qHead : List Bool) (qTail : List (List Bool))
    (c : Bool × Bool) (lin : List (Bool × Bool)) (ph : Bool × Bool) (b : Bool) (x : List Bool) :
    evalPhaseZ4 (qHead :: qTail) (c :: lin) ph (b :: x) =
      z4Add (evalPhaseZ4 (qTail.map List.tail) lin ph x)
        (z4Add (if b then c else (false, false))
          (false, b && Cslib.BitString.listDot qHead.tail x)) := by
  simp only [evalPhaseZ4, evalLinZ4_cons, evalQuadBit, z4Add_high]
  ac_rfl

private theorem evalPhaseZ4_add {k : ℕ}
    {q1 q2 : List (List Bool)} {l1 l2 : List (Bool × Bool)} {ph1 ph2 : Bool × Bool} {x : List Bool}
    (hq1 : Square k q1) (hq2 : Square k q2)
    (hl1 : l1.length = k) (hl2 : l2.length = k) (hx : x.length = k) :
    evalPhaseZ4 (List.zipWith (List.zipWith xor) q1 q2) (List.zipWith z4Add l1 l2)
      (z4Add ph1 ph2) x =
    z4Add (evalPhaseZ4 q1 l1 ph1 x) (evalPhaseZ4 q2 l2 ph2 x) := by
  simp only [evalPhaseZ4, evalLinZ4_zipWith_add _ _ _ (hl1.trans hx.symm) (hl2.trans hx.symm),
    evalQuadBit_zipWith_xor _ _ _ (hx.symm ▸ hq1) (hx.symm ▸ hq2), z4Add_high]
  ac_rfl

private theorem evalPhaseZ4_mul_dot (c ph : Bool × Bool) (p x : List Bool)
    (hlen : p.length = x.length) {m : Bool → Bool → Bool} (hm : ∀ a b, m a b = (c.1 && a && b)) :
    evalPhaseZ4 (p.map fun a ↦ p.map (m a)) (p.map fun b ↦ if b then c else (false, false)) ph x =
      z4Add ph (z4Mul c (Cslib.BitString.listDot p x, false)) := by
  have hmap : (z4Mul c ∘ fun b : Bool ↦ if b then (true, false) else (false, false)) =
      fun b ↦ if b then c else (false, false) := funext fun b ↦ by cases b <;> simp [z4Mul]
  have hm' : m = fun a b ↦ c.1 && a && b := funext fun a ↦ funext (hm a)
  rw [dot_toZ4_eq_lin_quad p x hlen, z4Mul_add_right, ← evalLinZ4_map_mul, List.map_map, hmap,
    show ∀ b : Bool, z4Mul c (false, b) = (false, c.1 && b) from fun _ ↦ by simp [z4Mul],
    ← evalQuadBit_mask, hm']
  simp only [evalPhaseZ4, List.map_map, Function.comp_def, Bool.and_assoc, z4Add_assoc]

/-! ### Elimination State, Single-Column Step, and Exact Invariance -/

/-- State of the `n`-column quadratic Gauss sum elimination algorithm. -/
@[ext] structure GaussState where
  /-- Current dense `𝔽₂` linear constraints on the remaining variables. -/
  rows : XORSAT.Dense.System
  /-- Current `k × k` Boolean matrix of cross-terms `2 Q[i][j] x_i x_j`. -/
  qmat : List (List Bool)
  /-- Current length-`k` vector of linear coefficients modulo `4`. -/
  lin : List (Bool × Bool)
  /-- Accumulated constant phase modulo `4`. -/
  phase : Bool × Bool
  /-- Unary count of accumulated factors of `2`. -/
  cnt2 : ℕ
  /-- Unary count of accumulated factors of `1 + i`. -/
  cntPos : ℕ
  /-- Unary count of accumulated factors of `1 - i`. -/
  cntNeg : ℕ
  deriving DecidableEq

/-- Framed right-nested tuple encoding of `GaussState` in field order: framed dense row system
`rows` (`XORSAT.Dense.encSystem`), framed Boolean matrix `qmat` (`encBoolMat`), framed mod-4 vector
`lin` (`encZ4List`), LSB-first framed pair `phase` (`encZ4`), and unary counters `cnt2`, `cntPos`,
`cntNeg` (`encUnary`). -/
enc_structure encGaussState : GaussState where
  rows : XORSAT.Dense.encSystem,
  qmat : encBoolMat,
  lin : encZ4List,
  phase : encZ4,
  cnt2 : encUnary,
  cntPos : encUnary,
  cntNeg : encUnary

/-- Dimension well-formedness predicate for a `GaussState` of width `k`. -/
@[expose] def GaussState.Width (k : ℕ) (st : GaussState) : Prop :=
  XORSAT.Dense.Width k st.rows ∧
  st.qmat.length = k ∧
  (∀ r ∈ st.qmat, r.length = k) ∧
  st.lin.length = k

/-- Exact complex value represented by a `GaussState` of width `k`:
`2^{cnt2} (1 + i)^{cntPos} (1 - i)^{cntNeg} ∑_{x : Fin k →
  Bool, Holds rows x} i^{evalPhaseZ4 x}`. -/
@[expose] noncomputable def GaussState.eval (k : ℕ) (st : GaussState) : ℂ :=
  open scoped Classical in
  (2 : ℂ) ^ st.cnt2 * (1 + Complex.I) ^ st.cntPos * (1 - Complex.I) ^ st.cntNeg *
    ∑ x : Fin k → Bool,
      let xl := List.ofFn x
      if XORSAT.Dense.Holds st.rows xl then
        iPowZ4 (evalPhaseZ4 st.qmat st.lin st.phase xl)
      else 0

/-- One column elimination step of the quadratic Gauss sum algorithm. -/
@[expose] def gaussStep (st : GaussState) : GaussState :=
  let c0 := st.lin.headD (false, false)
  let q0 := (st.qmat.headD []).tail
  let linRest := st.lin.tail
  let qmatRest := st.qmat.tail.map List.tail
  match st.rows.find? fun r ↦ r.coeffs.headD false with
  | some p =>
    let r0 := p.rhs
    let pt := p.coeffs.tail
    let rows' := st.rows.map (XORSAT.Dense.clear p)
    let phase' := z4Add st.phase (if r0 then c0 else (false, false))
    let cLin := z4Mul c0 (if r0 then (true, true) else (true, false))
    let linFromP := pt.map fun b ↦ if b then cLin else (false, false)
    let linFromR0Q := q0.map fun b ↦ (false, r0 && b)
    let linFromDiag := List.zipWith (fun a b ↦ (false, a && b)) pt q0
    let lin' := List.zipWith z4Add
      (List.zipWith z4Add linRest linFromP)
      (List.zipWith z4Add linFromR0Q linFromDiag)
    let qFromP := pt.map fun a ↦ pt.map fun b ↦ c0.1 && a && b
    let qFromPQ := List.zipWith (List.zipWith xor)
      (pt.map fun a ↦ q0.map fun b ↦ a && b)
      (q0.map fun a ↦ pt.map fun b ↦ a && b)
    let qmat' := List.zipWith (List.zipWith xor)
      (List.zipWith (List.zipWith xor) qmatRest qFromP) qFromPQ
    ⟨rows', qmat', lin', phase', st.cnt2, st.cntPos, st.cntNeg⟩
  | none =>
    let baseRows := st.rows.map fun r ↦ (⟨r.coeffs.tail, r.rhs⟩ : XORSAT.Dense.Row)
    if !c0.1 then
      ⟨⟨q0, c0.2⟩ :: baseRows, qmatRest, linRest, st.phase, st.cnt2 + 1, st.cntPos, st.cntNeg⟩
    else
      let linFromQ := q0.map fun b ↦ if b then (true, !c0.2) else (false, false)
      let lin' := List.zipWith z4Add linRest linFromQ
      let qFromQ := q0.map fun a ↦ q0.map fun b ↦ a && b
      let qmat' := List.zipWith (List.zipWith xor) qmatRest qFromQ
      if !c0.2 then
        ⟨baseRows, qmat', lin', st.phase, st.cnt2, st.cntPos + 1, st.cntNeg⟩
      else
        ⟨baseRows, qmat', lin', st.phase, st.cnt2, st.cntPos, st.cntNeg + 1⟩

theorem gaussStep_width {k : ℕ} {st : GaussState} (hw : st.Width (k + 1)) :
    (gaussStep st).Width k := by
  obtain ⟨hrows, hqlen, hqrow, hllen⟩ := hw
  obtain ⟨r, rs, hq⟩ := List.exists_cons_of_length_eq_add_one hqlen
  have hq0_len : r.tail.length = k := by simp [hqrow r (hq ▸ List.mem_cons_self)]
  have hqrest := hq ▸ square_tail (q := st.qmat) ⟨hqlen, hqrow⟩
  simp only [gaussStep, hq, List.headD_cons]
  cases hfind : st.rows.find? fun r ↦ r.coeffs.headD false with
  | some p =>
    have hp_len : p.coeffs.tail.length = k := by simp [hrows p (List.mem_of_find?_eq_some hfind)]
    have hq' := square_xor
      (square_xor hqrest
        (square_outer hp_len hp_len (fun a b => (st.lin.headD (false, false)).1 && a && b)))
      (square_xor (square_outer hp_len hq0_len (· && ·)) (square_outer hq0_len hp_len (· && ·)))
    exact ⟨by simpa only [XORSAT.Dense.step, hfind, Option.getD_some] using
        XORSAT.Dense.width_step hrows,
      hq'.1, hq'.2, by grind⟩
  | none =>
    have hbase : XORSAT.Dense.Width k (st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩) := fun _ h ↦
      (List.mem_map.mp h).elim fun e he ↦ by simp [← he.2, hrows e he.1]
    have hq' := square_xor hqrest (square_outer hq0_len hq0_len (· && ·))
    split_ifs
    · exact ⟨fun e he ↦ (List.mem_cons.mp he).elim (· ▸ hq0_len) (hbase e),
        hqrest.1, hqrest.2, by grind⟩
    all_goals exact ⟨hbase, hq'.1, hq'.2, by grind⟩

private theorem one_add_iPowZ4_odd (b2 d : Bool) :
    1 + iPowZ4 (z4Add (true, b2) (false, d)) =
      (if b2 then 1 - Complex.I else 1 + Complex.I) *
        iPowZ4 (z4Mul (true, !b2) (d, false)) := by
  cases b2 <;> cases d <;> apply Complex.ext <;> simp [z4Add, z4Mul, iPowZ4_cases]

private theorem holds_cons_of_find?_eq_some {k : ℕ} {rows : XORSAT.Dense.System}
    {p : XORSAT.Dense.Row} (hw : XORSAT.Dense.Width (k + 1) rows)
    (hfind : (rows.find? fun r ↦ r.coeffs.headD false) = some p) (b : Bool) (yl : List Bool) :
    XORSAT.Dense.Holds rows (b :: yl) ↔
      b = xor p.rhs (Cslib.BitString.listDot p.coeffs.tail yl) ∧
      XORSAT.Dense.Holds (rows.map (XORSAT.Dense.clear p)) yl := by
  have hmem := List.mem_of_find?_eq_some hfind
  have hhd := List.find?_some (p := fun r : XORSAT.Dense.Row ↦ r.coeffs.headD false) hfind
  have hcl r (hr : r ∈ rows) (hp : Cslib.BitString.listDot p.coeffs (b :: yl) = p.rhs) :=
    XORSAT.Dense.clear_holds_iff p r ((hw r hr).trans (hw p hmem).symm) b yl hhd hp
  have hp : Cslib.BitString.listDot p.coeffs (b :: yl) = p.rhs ↔
      b = xor p.rhs (Cslib.BitString.listDot p.coeffs.tail yl) := by
    grind [listDot_cons_headD]
  simp only [XORSAT.Dense.Holds, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact ⟨fun h ↦ ⟨hp.mp (h p hmem), fun r hr ↦ (hcl r hr (h p hmem)).mpr (h r hr)⟩,
    fun ⟨hb, h⟩ r hr ↦ (hcl r hr (hp.mpr hb)).mp (h r hr)⟩

private theorem holds_cons_of_find?_eq_none {rows : XORSAT.Dense.System}
    (hfind : (rows.find? fun r ↦ r.coeffs.headD false) = none) (b : Bool) (yl : List Bool) :
    XORSAT.Dense.Holds rows (b :: yl) ↔
      XORSAT.Dense.Holds (rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩) yl := by
  simp only [XORSAT.Dense.Holds, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun r hr ↦ by
    rw [listDot_cons_headD, Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp hfind r hr)]
    simp

/-- **Core Invariance Theorem**: one column elimination step preserves the exact complex Gauss
sum (`(gaussStep st).eval k = st.eval (k + 1)`). -/
theorem gaussStep_eval {k : ℕ} {st : GaussState} (hw : st.Width (k + 1)) :
    (gaussStep st).eval k = st.eval (k + 1) := by
  classical
  obtain ⟨hrows, hqlen, hqrow, hllen⟩ := hw
  obtain ⟨qHead, qTail, hq_eq⟩ := List.exists_cons_of_length_eq_add_one hqlen
  obtain ⟨⟨c1, c2⟩, linRest, hl_eq⟩ := List.exists_cons_of_length_eq_add_one hllen
  have hq0_len : qHead.tail.length = k := by simp [hqrow qHead (hq_eq ▸ List.mem_cons_self)]
  have hqTail : Square k (qTail.map List.tail) :=
    square_tail (q := qHead :: qTail) ⟨hq_eq ▸ hqlen, hq_eq ▸ hqrow⟩
  have hlinRest_len : linRest.length = k := by simpa [hl_eq] using hllen
  set pref : ℂ := (2 : ℂ) ^ st.cnt2 * (1 + Complex.I) ^ st.cntPos * (1 - Complex.I) ^ st.cntNeg
  simp only [gaussStep, hq_eq, hl_eq, List.headD_cons, List.tail_cons]
  conv_rhs => simp only [GaussState.eval, hq_eq, hl_eq, Fin.sum_univ_cons_bool,
    ← Finset.sum_add_distrib, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  cases hfind : st.rows.find? fun r ↦ r.coeffs.headD false with
  | some p =>
    have hpt_len : p.coeffs.tail.length = k := by simp [hrows p (List.mem_of_find?_eq_some hfind)]
    simp only [GaussState.eval]
    refine congrArg (pref * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
    set b0 : Bool := xor p.rhs (Cslib.BitString.listDot p.coeffs.tail (List.ofFn y))
    simp_rw [holds_cons_of_find?_eq_some hrows hfind]
    by_cases hH : XORSAT.Dense.Holds (st.rows.map (XORSAT.Dense.clear p)) (List.ofFn y)
    · simp only [hH, and_true, ↓reduceIte]
      rw [(by cases b0 <;> simp : (if false = b0 then _ else 0) + (if true = b0 then _ else 0) =
        iPowZ4 (evalPhaseZ4 (qHead :: qTail) ((c1, c2) :: linRest) st.phase (b0 :: List.ofFn y)))]
      congr 1
      have hqP := square_outer hpt_len hpt_len (fun a b ↦ c1 && a && b)
      have hqPQ := square_xor (square_outer hpt_len hq0_len (· && ·))
        (square_outer hq0_len hpt_len (· && ·))
      let cLin := z4Mul (c1, c2) (if p.rhs then (true, true) else (true, false))
      rw [evalPhaseZ4_cons, ← z4Add_zero_right (z4Add st.phase _),
        evalPhaseZ4_add (square_xor hqTail hqP) hqPQ (by grind) (by grind) List.length_ofFn,
        evalPhaseZ4_add hqTail hqP hlinRest_len (by grind) List.length_ofFn, z4Add_assoc]
      refine congrArg (z4Add _) (congrArg₂ z4Add ?_ ?_)
      · rw [evalPhaseZ4_mul_dot cLin _ _ _ (by grind) fun _ _ ↦ by
          cases h : p.rhs <;> simp [cLin, h, z4Mul]]
        exact (by decide : ∀ c1 c2 r d : Bool,
          z4Add (if r then (c1, c2) else (false, false))
            (z4Mul (z4Mul (c1, c2) (if r then (true, true) else (true, false))) (d, false)) =
          if xor r d then (c1, c2) else (false, false)) c1 c2 p.rhs _
      · rw [evalPhaseZ4, z4Add_zero_left, evalLinZ4_zipWith_add _ _ _ (by grind) (by grind),
          z4Add_assoc, evalLinZ4_map_high,
          ← two_mul_dot_mul_dot p.coeffs.tail qHead.tail _ (by grind) (by grind), ← z4Add_high]
        exact congrArg (false, ·)
          ((by decide : ∀ r a b : Bool, xor (r && b) (a && b) = (xor r a && b)) p.rhs _ _)
    · simp [hH]
  | none =>
    simp_rw [holds_cons_of_find?_eq_none hfind]
    set baseRows := st.rows.map fun r ↦ (⟨r.coeffs.tail, r.rhs⟩ : XORSAT.Dense.Row)
    cases c1
    · simp only [Bool.not_false, ↓reduceIte, GaussState.eval]
      rw [pow_succ, mul_right_comm ((2 : ℂ) ^ st.cnt2) 2,
        mul_right_comm _ 2, mul_assoc, Finset.mul_sum]
      refine congrArg (pref * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
      rw [show XORSAT.Dense.Holds (⟨qHead.tail, c2⟩ :: baseRows) (List.ofFn y) ↔
        Cslib.BitString.listDot qHead.tail (List.ofFn y) = c2 ∧
          XORSAT.Dense.Holds baseRows (List.ofFn y) from List.forall_mem_cons]
      by_cases hH : XORSAT.Dense.Holds baseRows (List.ofFn y)
      · simp only [hH, and_true, ↓reduceIte, evalPhaseZ4_cons, iPowZ4_z4Add, Bool.false_eq_true,
          Bool.false_and, Bool.true_and, z4Add_zero_left, iPowZ4_zero, mul_one]
        cases c2 <;> cases Cslib.BitString.listDot qHead.tail (List.ofFn y) <;>
          simp [iPowZ4_cases] <;> ring
      · simp [hH]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [apply_ite (GaussState.eval k)]
      simp only [GaussState.eval, ← ite_mul]
      rw [show (if !c2 then
              (2 : ℂ) ^ st.cnt2 * (1 + Complex.I) ^ (st.cntPos + 1) * (1 - Complex.I) ^ st.cntNeg
            else
              (2 : ℂ) ^ st.cnt2 * (1 + Complex.I) ^ st.cntPos * (1 - Complex.I) ^ (st.cntNeg + 1)) =
            pref * (if c2 then 1 - Complex.I else 1 + Complex.I) by
          cases c2 <;> simp only [pref, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, pow_succ] <;> ring, mul_assoc, Finset.mul_sum]
      refine congrArg (pref * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
      by_cases hH : XORSAT.Dense.Holds baseRows (List.ofFn y)
      · simp only [hH, ↓reduceIte, evalPhaseZ4_cons, Bool.false_eq_true, Bool.false_and,
          Bool.true_and, z4Add_zero_right]
        rw [iPowZ4_z4Add, ← mul_one_add, one_add_iPowZ4_odd]
        conv_lhs =>
          rw [← z4Add_zero_right st.phase, evalPhaseZ4_add hqTail
              (square_outer hq0_len hq0_len (· && ·)) hlinRest_len (by grind) List.length_ofFn,
            evalPhaseZ4_mul_dot (true, !c2) _ _ _ (by grind) (fun _ _ ↦ by simp),
            z4Add_zero_left, iPowZ4_z4Add]
        ring
      · simp [hH]

/-! ### Closed-Form Output `2^E (a + b i)` and Full Evaluator -/

/-- Closed-form output of a quadratic Gauss sum: either `0` (`isZero = true`), or
`2^pow2 * (reSign + imSign * i)` with `reSign, imSign ∈ {-1, 0, 1}`. -/
@[ext] structure GaussOutput where
  /-- Whether the Gauss sum evaluates to zero (empty affine space or cancellation). -/
  isZero : Bool
  /-- Unary exponent of `2`. -/
  pow2 : ℕ
  /-- Real sign in `{-1, 0, 1}`. -/
  reSign : ℤ
  /-- Imaginary sign in `{-1, 0, 1}`. -/
  imSign : ℤ
  deriving DecidableEq

/-- Framed right-nested tuple encoding of `GaussOutput` in field order: Boolean flag `isZero`
(`encBool`), unary exponent `pow2` (`encUnary`), and binary sign-magnitude integers `reSign` and
`imSign` (`encIntBin`). -/
enc_structure encGaussOutput : GaussOutput where
  isZero : encBool, pow2 : encUnary, reSign : encIntBin, imSign : encIntBin

/-- Complex value represented by a `GaussOutput`. -/
@[expose] def GaussOutput.toComplex (o : GaussOutput) : ℂ :=
  if o.isZero then 0
  else (2 : ℂ) ^ o.pow2 * ((o.reSign : ℂ) + (o.imSign : ℂ) * Complex.I)

/-- Rotate a Gaussian unit `(a, b)` by `i^ph`. -/
@[expose] def rotZ4 (ph : Bool × Bool) (a b : ℤ) : ℤ × ℤ :=
  match ph with
  | (false, false) => (a, b)
  | (true, false) => (-b, a)
  | (false, true) => (-a, -b)
  | (true, true) => (b, -a)

theorem rotZ4_spec (ph : Bool × Bool) (a b : ℤ) :
    let p := rotZ4 ph a b
    ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = ((a : ℂ) + (b : ℂ) * Complex.I) * iPowZ4 ph := by
  rcases ph with ⟨_ | _, _ | _⟩ <;> apply Complex.ext <;> simp [rotZ4, iPowZ4_cases]

/-- Collapse `2^{cnt2} (1 + i)^{cntPos} (1 - i)^{cntNeg} i^{phase}` into
`2^E * (reSign + imSign * i)`. -/
@[expose] def gaussCollapse (cnt2 cntPos cntNeg : ℕ) (phase : Bool × Bool) : GaussOutput :=
  let m := min cntPos cntNeg
  let p := cntPos - m
  let q := cntNeg - m
  if p > 0 then
    let half := p / 2
    let rem := p % 2
    let ph := z4Add phase (natToZ4 half)
    let ab := if rem = 0 then rotZ4 ph 1 0 else rotZ4 ph 1 1
    ⟨false, cnt2 + m + half, ab.1, ab.2⟩
  else
    let half := q / 2
    let rem := q % 2
    let ph := z4Add phase (natToZ4 (3 * half))
    let ab := if rem = 0 then rotZ4 ph 1 0 else rotZ4 ph 1 (-1)
    ⟨false, cnt2 + m + half, ab.1, ab.2⟩

private theorem one_add_mul_I_pow (s : ℤ) (k r : ℕ)
    (hsq : (1 + (s : ℂ) * Complex.I) ^ 2 = 2 * Complex.I ^ k) :
    (1 + (s : ℂ) * Complex.I) ^ r =
      (2 : ℂ) ^ (r / 2) * Complex.I ^ (k * (r / 2)) *
        (if r % 2 = 0 then (1 : ℂ) else 1 + (s : ℂ) * Complex.I) := by
  conv_lhs => rw [← Nat.div_add_mod r 2, pow_add, pow_mul, hsq, mul_pow, ← pow_mul]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]

private theorem collapse_branch (cnt2 m r k : ℕ) (s : ℤ) (phase : Bool × Bool)
    (hsq : (1 + (s : ℂ) * Complex.I) ^ 2 = 2 * Complex.I ^ k) :
    let ph := z4Add phase (natToZ4 (k * (r / 2)))
    let ab := if r % 2 = 0 then rotZ4 ph 1 0 else rotZ4 ph 1 s
    (⟨false, cnt2 + m + r / 2, ab.1, ab.2⟩ : GaussOutput).toComplex =
      (2 : ℂ) ^ cnt2 * ((2 : ℂ) ^ m * (1 + (s : ℂ) * Complex.I) ^ r) * iPowZ4 phase := by
  simp only [GaussOutput.toComplex, Bool.false_eq_true, ↓reduceIte]
  rw [one_add_mul_I_pow s k r hsq]
  split_ifs <;>
    simp only [rotZ4_spec, iPowZ4_z4Add, iPowZ4_natToZ4, Int.cast_one, Int.cast_zero,
      zero_mul, add_zero, one_mul, pow_add] <;> ring

theorem gaussCollapse_spec (cnt2 cntPos cntNeg : ℕ) (phase : Bool × Bool) :
    (gaussCollapse cnt2 cntPos cntNeg phase).toComplex =
      (2 : ℂ) ^ cnt2 * (1 + Complex.I) ^ cntPos * (1 - Complex.I) ^ cntNeg * iPowZ4 phase := by
  set m := min cntPos cntNeg
  have hcancel : (1 + Complex.I) ^ cntPos * (1 - Complex.I) ^ cntNeg =
      (2 : ℂ) ^ m * (1 + Complex.I) ^ (cntPos - m) * (1 - Complex.I) ^ (cntNeg - m) := by
    conv_lhs =>
      rw [show cntPos = m + (cntPos - m) by omega, show cntNeg = m + (cntNeg - m) by omega]
    rw [pow_add, pow_add, show (2 : ℂ) = (1 + Complex.I) * (1 - Complex.I) by
      apply Complex.ext <;> simp [one_add_one_eq_two], mul_pow]
    ring
  rw [mul_assoc ((2 : ℂ) ^ cnt2), hcancel]
  by_cases hp : cntPos - m > 0
  · simp only [gaussCollapse, m, hp, ↓reduceIte]
    rw [show cntNeg - m = 0 by omega, pow_zero, mul_one]
    simpa only [one_mul, Int.cast_one] using collapse_branch cnt2 m (cntPos - m) 1 1 phase
      (by apply Complex.ext <;> simp [pow_two, one_add_one_eq_two])
  · simp only [gaussCollapse, m, hp, ↓reduceIte]
    rw [show cntPos - m = 0 by omega, pow_zero, mul_one]
    simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg] using
      collapse_branch cnt2 m (cntNeg - m) 3 (-1) phase
        (by apply Complex.ext <;> simp [pow_succ, ← neg_add, one_add_one_eq_two])

/-- Input to the quadratic Gauss sum algorithm: unary width `n`, linear equations `rows`,
Boolean cross-term matrix `qmat`, linear mod-4 vector `lin`, and constant mod-4 phase `phase`. -/
@[ext] structure QuadGaussInput where
  /-- Number of Boolean variables (unary). -/
  width : ℕ
  /-- Dense `𝔽₂` affine linear constraints. -/
  rows : XORSAT.Dense.System
  /-- `width × width` Boolean cross-term matrix. -/
  qmat : List (List Bool)
  /-- Length-`width` linear coefficients modulo `4`. -/
  lin : List (Bool × Bool)
  /-- Constant phase modulo `4`. -/
  phase : Bool × Bool
  deriving DecidableEq

/-- Framed right-nested tuple encoding of `QuadGaussInput` in field order: unary variable count
`width` (`encUnary`), framed dense row system `rows` (`XORSAT.Dense.encSystem`), framed Boolean
matrix `qmat` (`encBoolMat`), framed mod-4 linear vector `lin` (`encZ4List`), and LSB-first
framed pair `phase` (`encZ4`). -/
enc_structure encQuadGaussInput : QuadGaussInput where
  width : encUnary,
  rows : XORSAT.Dense.encSystem,
  qmat : encBoolMat,
  lin : encZ4List,
  phase : encZ4

/-- Well-formedness of `QuadGaussInput`. -/
@[expose] def QuadGaussInput.WellFormed (q : QuadGaussInput) : Prop :=
  GaussState.Width q.width ⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩

/-- Exact complex quadratic Gauss sum defined by `q : QuadGaussInput`. -/
@[expose] noncomputable def evalQuadGauss (q : QuadGaussInput) : ℂ :=
  (⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩ : GaussState).eval q.width

/-- Full polynomial-time quadratic Gauss sum evaluator. -/
@[expose] def solveQuadGauss (q : QuadGaussInput) : GaussOutput :=
  let final := gaussStep^[q.width] ⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩
  if final.rows.all fun r ↦ !r.rhs then
    gaussCollapse final.cnt2 final.cntPos final.cntNeg final.phase
  else
    ⟨true, 0, 0, 0⟩

/-- **Exact Correctness of `solveQuadGauss`**: for every well-formed `QuadGaussInput`,
`(solveQuadGauss q).toComplex = evalQuadGauss q`. -/
theorem solveQuadGauss_correct (q : QuadGaussInput) (hq : q.WellFormed) :
    (solveQuadGauss q).toComplex = evalQuadGauss q := by
  classical
  have hiter : ∀ n (st : GaussState), st.Width n →
      (gaussStep^[n] st).Width 0 ∧ (gaussStep^[n] st).eval 0 = st.eval n :=
    Nat.rec (fun _ h ↦ ⟨h, rfl⟩) fun _ ih st h ↦ by
      simpa only [Function.iterate_succ_apply, gaussStep_eval h] using ih _ (gaussStep_width h)
  obtain ⟨hw0, hev⟩ := hiter q.width ⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩ hq
  rw [evalQuadGauss, ← hev]
  set final := gaussStep^[q.width] ⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩
  have hholds0 : XORSAT.Dense.Holds final.rows [] ↔ (final.rows.all fun r ↦ !r.rhs) = true := by
    simpa only [XORSAT.Dense.Holds, List.all_eq_true, Bool.not_eq_true'] using forall₂_congr
      fun r hr ↦ by
        rw [List.eq_nil_of_length_eq_zero (hw0.1 r hr), Cslib.BitString.listDot_nil_left, eq_comm]
  simp only [solveQuadGauss, GaussState.eval, Fintype.sum_unique, List.ofFn_zero,
    List.eq_nil_of_length_eq_zero hw0.2.1, List.eq_nil_of_length_eq_zero hw0.2.2.2,
    hholds0, evalPhaseZ4, evalLinZ4, evalQuadBit, List.zipWith_nil_left, List.foldl_nil,
    z4Add_zero_right]
  split_ifs
  · exact gaussCollapse_spec final.cnt2 final.cntPos final.cntNeg final.phase
  · simp [GaussOutput.toComplex]

end Cslib.Complexity.QuadraticGaussSum
