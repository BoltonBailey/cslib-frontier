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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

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
LSB-first as a framed pair `encPair encBool encBool` (framed low bit followed by high bit;
fixed width 4 bits). -/
abbrev encZ4 : (Bool × Bool) ↪ List Bool := encPair encBool encBool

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
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

theorem z4ToNat_z4Mul (a b : Bool × Bool) :
    z4ToNat (z4Mul a b) = (z4ToNat a * z4ToNat b) % 4 := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

theorem z4ToNat_natToZ4 (k : ℕ) : z4ToNat (natToZ4 k) = k % 4 := by
  simp only [z4ToNat, natToZ4, Nat.testBit_zero, Nat.testBit_succ]
  have h1 : k % 4 = k % 2 + 2 * ((k / 2) % 2) := by omega
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with hd | hd <;>
    simp [hk, hd, h1]

theorem iPowZ4_z4Add (a b : Bool × Bool) :
    iPowZ4 (z4Add a b) = iPowZ4 a * iPowZ4 b := by
  rw [iPowZ4, z4ToNat_z4Add, ← Complex.I_pow_eq_pow_mod, pow_add]; rfl

theorem iPowZ4_natToZ4 (k : ℕ) : iPowZ4 (natToZ4 k) = Complex.I ^ k := by
  rw [iPowZ4, z4ToNat_natToZ4, ← Complex.I_pow_eq_pow_mod]

theorem iPowZ4_zero : iPowZ4 (false, false) = 1 := by simp [iPowZ4, z4ToNat]

theorem z4Add_comm (a b : Bool × Bool) : z4Add a b = z4Add b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

theorem z4Add_assoc (a b c : Bool × Bool) : z4Add (z4Add a b) c = z4Add a (z4Add b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> decide

theorem z4Add_zero_left (a : Bool × Bool) : z4Add (false, false) a = a := by
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> decide

theorem z4Add_zero_right (a : Bool × Bool) : z4Add a (false, false) = a := by
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> decide

theorem z4Mul_add_right (a b c : Bool × Bool) :
    z4Mul a (z4Add b c) = z4Add (z4Mul a b) (z4Mul a c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> decide

private theorem z4ToNat_injective : Function.Injective z4ToNat := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [z4ToNat] at h ⊢

/-! ### Quadratic Forms Modulo 4 and Exact XOR-to-Quadratic Identities -/

/-- Sum of linear terms `∑_{i < x.length} (if x[i] then lin[i] else 0)` modulo `4`. -/
@[expose] def evalLinZ4 (lin : List (Bool × Bool)) (x : List Bool) : Bool × Bool :=
  (List.zipWith (fun c b ↦ if b then c else (false, false)) lin x).foldl z4Add (false, false)

/-- Parity of the strictly upper-triangular quadratic form `∑_{i < j} Q[i][j] * x[i] * x[j]`. -/
@[expose] def evalQuadBit : List (List Bool) → List Bool → Bool
  | row :: qrest, b :: xrest =>
    xor (b && XORSAT.Dense.dot row.tail xrest) (evalQuadBit (qrest.map List.tail) xrest)
  | _, _ => false

/-- Total phase modulo `4` of `(qmat, lin, phase)` at assignment `x : List Bool`:
`phase + ∑_i lin[i] * x[i] + 2 * ∑_{i < j} qmat[i][j] * x[i] * x[j] (mod 4)`. -/
@[expose] def evalPhaseZ4 (qmat : List (List Bool)) (lin : List (Bool × Bool))
    (phase : Bool × Bool) (x : List Bool) : Bool × Bool :=
  z4Add (z4Add phase (evalLinZ4 lin x)) (false, evalQuadBit qmat x)

private theorem foldl_z4Add_init (l : List (Bool × Bool)) (acc : Bool × Bool) :
    l.foldl z4Add acc = z4Add acc (l.foldl z4Add (false, false)) := by
  induction l generalizing acc with
  | nil => simp [z4Add_zero_right]
  | cons a l ih =>
    simp only [List.foldl_cons, z4Add_zero_left]
    rw [ih (z4Add acc a), ih a, z4Add_assoc]

theorem evalLinZ4_cons (c : Bool × Bool) (lin : List (Bool × Bool)) (b : Bool) (x : List Bool) :
    evalLinZ4 (c :: lin) (b :: x) =
      z4Add (if b then c else (false, false)) (evalLinZ4 lin x) := by
  simp only [evalLinZ4, List.zipWith_cons_cons, List.foldl_cons, z4Add_zero_left]
  exact foldl_z4Add_init _ _

theorem evalLinZ4_zipWith_add (l1 l2 : List (Bool × Bool)) (x : List Bool)
    (h1 : l1.length = x.length) (h2 : l2.length = x.length) :
    evalLinZ4 (List.zipWith z4Add l1 l2) x = z4Add (evalLinZ4 l1 x) (evalLinZ4 l2 x) := by
  induction x generalizing l1 l2 with
  | nil => cases l1 <;> cases l2 <;> simp_all [evalLinZ4, z4Add_zero_left]
  | cons b xs ih =>
    cases l1 with
    | nil => simp at h1
    | cons a1 t1 =>
      cases l2 with
      | nil => simp at h2
      | cons a2 t2 =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
        rw [List.zipWith_cons_cons, evalLinZ4_cons, evalLinZ4_cons, evalLinZ4_cons, ih t1 t2 h1 h2]
        cases b
        · simp [z4Add_zero_left]
        · simp only [↓reduceIte]
          rw [z4Add_assoc, z4Add_assoc]
          congr 1
          rw [← z4Add_assoc, z4Add_comm a2 (evalLinZ4 t1 xs), z4Add_assoc]

theorem evalLinZ4_map_mul (c : Bool × Bool) (lin : List (Bool × Bool)) (x : List Bool) :
    evalLinZ4 (lin.map (z4Mul c)) x = z4Mul c (evalLinZ4 lin x) := by
  induction x generalizing lin with
  | nil =>
    cases lin <;> simp [evalLinZ4, z4Mul]
  | cons b xs ih =>
    cases lin with
    | nil => simp [evalLinZ4, z4Mul]
    | cons a ls =>
      rw [List.map_cons, evalLinZ4_cons, evalLinZ4_cons, ih ls, z4Mul_add_right]
      cases b <;> simp [z4Mul]

private theorem dot_bool_cons (a b : Bool) (p x : List Bool) :
    XORSAT.Dense.dot (a :: p) (b :: x) = xor (a && b) (XORSAT.Dense.dot p x) := by
  simp [XORSAT.Dense.dot, Bool.add_eq_xor, Bool.mul_eq_and]

private theorem dot_and_const (a : Bool) (p x : List Bool) :
    XORSAT.Dense.dot (p.map fun b ↦ a && b) x = (a && XORSAT.Dense.dot p x) := by
  induction p generalizing x with
  | nil => simp [XORSAT.Dense.dot]
  | cons u ps ih =>
    cases x with
    | nil => simp [XORSAT.Dense.dot]
    | cons v xs =>
      rw [List.map_cons, dot_bool_cons, dot_bool_cons, ih xs]
      cases a <;> cases u <;> cases v <;> cases XORSAT.Dense.dot ps xs <;> decide

theorem evalQuadBit_zipWith_xor (q1 q2 : List (List Bool)) (x : List Bool)
    (h1 : q1.length = x.length ∧ ∀ r ∈ q1, r.length = x.length)
    (h2 : q2.length = x.length ∧ ∀ r ∈ q2, r.length = x.length) :
    evalQuadBit (List.zipWith (List.zipWith xor) q1 q2) x =
      xor (evalQuadBit q1 x) (evalQuadBit q2 x) := by
  induction x generalizing q1 q2 with
  | nil =>
    cases q1 <;> cases q2 <;> simp_all [evalQuadBit]
  | cons b xs ih =>
    cases q1 with
    | nil => simp at h1
    | cons r1 t1 =>
      cases q2 with
      | nil => simp at h2
      | cons r2 t2 =>
        have hr1 : r1.length = xs.length + 1 := h1.2 r1 (List.mem_cons_self ..)
        have hr2 : r2.length = xs.length + 1 := h2.2 r2 (List.mem_cons_self ..)
        have htail_zip : (List.zipWith xor r1 r2).tail = List.zipWith xor r1.tail r2.tail := by
          cases r1 <;> cases r2 <;> simp_all
        have hmap_zip : (List.zipWith (List.zipWith xor) t1 t2).map List.tail =
            List.zipWith (List.zipWith xor) (t1.map List.tail) (t2.map List.tail) := by
          have hgen : ∀ (a b : List (List Bool)),
              (List.zipWith (List.zipWith xor) a b).map List.tail =
                List.zipWith (List.zipWith xor) (a.map List.tail) (b.map List.tail) := by
            intro a
            induction a with
            | nil => intro b; simp
            | cons x a iha =>
              intro b
              cases b with
              | nil => simp
              | cons y b =>
                simp only [List.zipWith_cons_cons, List.map_cons, iha b]
                congr 1
                cases x <;> cases y <;> simp
          exact hgen t1 t2
        have htail_dim : ∀ (t : List (List Bool)),
            t.length = xs.length ∧ (∀ r ∈ t, r.length = xs.length + 1) →
            (t.map List.tail).length = xs.length ∧
              ∀ r ∈ t.map List.tail, r.length = xs.length := by
          intro t ⟨htlen, htrow⟩
          refine ⟨by simpa using htlen, fun r hr ↦ ?_⟩
          rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
          simp [htrow r0 hr0]
        have h1' := htail_dim t1
          ⟨by simpa using h1.1, fun r hr ↦ h1.2 r (List.mem_cons_of_mem _ hr)⟩
        have h2' := htail_dim t2
          ⟨by simpa using h2.1, fun r hr ↦ h2.2 r (List.mem_cons_of_mem _ hr)⟩
        rw [List.zipWith_cons_cons, evalQuadBit, evalQuadBit, evalQuadBit, htail_zip, hmap_zip,
          ih _ _ h1' h2', show (xor : Bool → Bool → Bool) = Bool.xor from rfl,
          XORSAT.Dense.dot_xor (by simp [hr1, hr2]), Bool.add_eq_xor]
        cases b <;> cases XORSAT.Dense.dot r1.tail xs <;> cases XORSAT.Dense.dot r2.tail xs <;>
          cases evalQuadBit (t1.map List.tail) xs <;>
          cases evalQuadBit (t2.map List.tail) xs <;> decide

/-- **Fundamental XOR-to-Quadratic Identity in `ℤ/4ℤ`**:
for any Boolean vector `p` and assignment `x` of the same length,
`(dot p x : ℤ/4ℤ) = ∑_i p[i] * x[i] + 2 * ∑_{i < j} (p[i] ∧ p[j]) * x[i] * x[j]`. -/
theorem dot_toZ4_eq_lin_quad (p x : List Bool) (hlen : p.length = x.length) :
    (XORSAT.Dense.dot p x, false) =
      z4Add
        (evalLinZ4 (p.map fun b ↦ if b then (true, false) else (false, false)) x)
        (false, evalQuadBit (p.map fun a ↦ p.map fun b ↦ a && b) x) := by
  induction x generalizing p with
  | nil =>
    cases p with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b xs ih =>
    cases p with
    | nil => simp at hlen
    | cons a qs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [dot_bool_cons, List.map_cons, evalLinZ4_cons]
      have hqmat : ((a :: qs).map fun u ↦ (a :: qs).map fun v ↦ u && v) =
          ((a && a) :: qs.map fun v ↦ a && v) ::
            qs.map fun u ↦ (u && a) :: qs.map fun v ↦ u && v := by
        simp
      have htail_m : (qs.map fun u ↦ (u && a) :: qs.map fun v ↦ u && v).map List.tail =
          qs.map fun u ↦ qs.map fun v ↦ u && v := by
        rw [List.map_map]; simp [Function.comp_def]
      rw [hqmat, evalQuadBit, List.tail_cons, htail_m, dot_and_const]
      have hih := ih qs hlen
      have hstep : ∀ (u v : Bool),
          (xor u v, false) = z4Add (z4Add (u, false) (v, false)) (false, u && v) := by
        intro u v; cases u <;> cases v <;> decide
      rw [hstep (a && b) (XORSAT.Dense.dot qs xs), hih]
      have hbit : (if b then (if a then (true, false) else (false, false)) else (false, false)) =
          (a && b, false) := by
        cases a <;> cases b <;> decide
      have hand : (b && (a && XORSAT.Dense.dot qs xs)) = ((a && b) && XORSAT.Dense.dot qs xs) := by
        cases a <;> cases b <;> cases XORSAT.Dense.dot qs xs <;> decide
      rw [hbit, hand]
      have hrearr : ∀ (u : Bool) (l : Bool × Bool) (q1 q2 : Bool),
          z4Add (z4Add (u, false) (z4Add l (false, q2))) (false, q1) =
            z4Add (z4Add (u, false) l) (false, xor q1 q2) := by
        intro u ⟨l1, l2⟩ q1 q2
        cases u <;> cases l1 <;> cases l2 <;> cases q1 <;> cases q2 <;> decide
      exact hrearr _ _ _ _

/-- **Bilinear-Product Identity modulo 4**:
`2 * (dot p x) * (dot q x) = 2 * ∑_i (p[i] ∧
  q[i]) x[i] + 2 * ∑_{i < j} (p[i] q[j] ⊕ p[j] q[i]) x[i] x[j]`. -/
theorem two_mul_dot_mul_dot (p q x : List Bool)
    (hp : p.length = x.length) (hq : q.length = x.length) :
    (false, XORSAT.Dense.dot p x && XORSAT.Dense.dot q x) =
      z4Add
        (evalLinZ4 (List.zipWith (fun a b ↦ (false, a && b)) p q) x)
        (false, evalQuadBit (List.zipWith (List.zipWith xor)
          (p.map fun a ↦ q.map fun b ↦ a && b)
          (q.map fun a ↦ p.map fun b ↦ a && b)) x) := by
  have houter_dim : ∀ (u v : List Bool), u.length = x.length → v.length = x.length →
      (u.map fun a ↦ v.map fun b ↦ a && b).length = x.length ∧
        ∀ r ∈ (u.map fun a ↦ v.map fun b ↦ a && b), r.length = x.length := by
    intro u v hu hv
    refine ⟨by simp [hu], fun r hr ↦ ?_⟩
    rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; simp [hv]
  rw [evalQuadBit_zipWith_xor _ _ _ (houter_dim p q hp hq) (houter_dim q p hq hp)]
  clear houter_dim
  induction x generalizing p q with
  | nil => cases p <;> cases q <;> simp_all [XORSAT.Dense.dot, evalLinZ4, evalQuadBit, z4Add]
  | cons b xs ih =>
    cases p with
    | nil => simp at hp
    | cons a ps =>
      cases q with
      | nil => simp at hq
      | cons c qs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hp hq
        rw [dot_bool_cons, dot_bool_cons, List.zipWith_cons_cons, evalLinZ4_cons]
        have hm1 : ((a :: ps).map fun u ↦ (c :: qs).map fun v ↦ u && v) =
            ((a && c) :: qs.map fun v ↦ a && v) ::
              ps.map fun u ↦ (u && c) :: qs.map fun v ↦ u && v := by simp
        have hm2 : ((c :: qs).map fun u ↦ (a :: ps).map fun v ↦ u && v) =
            ((c && a) :: ps.map fun v ↦ c && v) ::
              qs.map fun u ↦ (u && a) :: ps.map fun v ↦ u && v := by simp
        have ht1 : (ps.map fun u ↦ (u && c) :: qs.map fun v ↦ u && v).map List.tail =
            ps.map fun u ↦ qs.map fun v ↦ u && v := by
          rw [List.map_map]; simp [Function.comp_def]
        have ht2 : (qs.map fun u ↦ (u && a) :: ps.map fun v ↦ u && v).map List.tail =
            qs.map fun u ↦ ps.map fun v ↦ u && v := by
          rw [List.map_map]; simp [Function.comp_def]
        rw [hm1, hm2, evalQuadBit, evalQuadBit, List.tail_cons, List.tail_cons, ht1, ht2,
          dot_and_const, dot_and_const]
        have hih := ih ps qs hp hq
        have hmul_b : ∀ (u1 u2 s1 s2 : Bool),
            (false, xor u1 s1 && xor u2 s2) =
              z4Add (z4Add (false, u1 && u2) (false, s1 && s2))
                (false, xor (u1 && s2) (u2 && s1)) := by
          intro u1 u2 s1 s2; cases u1 <;> cases u2 <;> cases s1 <;> cases s2 <;> decide
        rw [hmul_b (a && b) (c && b) (XORSAT.Dense.dot ps xs) (XORSAT.Dense.dot qs xs), hih]
        have hdiag : (if b then (false, a && c) else (false, false)) =
            (false, (a && b) && (c && b)) := by
          cases a <;> cases b <;> cases c <;> decide
        have ha1 : (b && (a && XORSAT.Dense.dot qs xs)) = ((a && b) && XORSAT.Dense.dot qs xs) := by
          cases a <;> cases b <;> cases XORSAT.Dense.dot qs xs <;> decide
        have ha2 : (b && (c && XORSAT.Dense.dot ps xs)) = ((c && b) && XORSAT.Dense.dot ps xs) := by
          cases c <;> cases b <;> cases XORSAT.Dense.dot ps xs <;> decide
        rw [hdiag, ha1, ha2]
        have hrearr : ∀ (d : Bool) (l : Bool × Bool) (x1 x2 y1 y2 : Bool),
            z4Add (z4Add (false, d) (z4Add l (false, xor x2 y2))) (false, xor x1 y1) =
              z4Add (z4Add (false, d) l) (false, xor (xor x1 x2) (xor y1 y2)) := by
          intro d ⟨l1, l2⟩ x1 x2 y1 y2
          cases d <;> cases l1 <;> cases l2 <;> cases x1 <;> cases x2 <;>
            cases y1 <;> cases y2 <;> decide
        exact hrearr _ _ _ _ _ _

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
@[expose] noncomputable def GaussState.eval (k : ℕ) (st : GaussState) : ℂ := by
  classical
  exact (2 : ℂ) ^ st.cnt2 * (1 + Complex.I) ^ st.cntPos * (1 - Complex.I) ^ st.cntNeg *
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
  have hq0_len : ((st.qmat.headD []).tail).length = k := by
    cases hq : st.qmat with
    | nil => simp [hq] at hqlen
    | cons r rs =>
      have hr : r.length = k + 1 := hqrow r (by rw [hq]; exact List.mem_cons_self ..)
      simp [hr]
  have hqrest_len : (st.qmat.tail.map List.tail).length = k := by simp [hqlen]
  have hqrest_row : ∀ r ∈ st.qmat.tail.map List.tail, r.length = k := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
    have hr0_mem : r0 ∈ st.qmat := List.mem_of_mem_tail hr0
    simp [hqrow r0 hr0_mem]
  have hlin_len : st.lin.tail.length = k := by simp [hllen]
  unfold gaussStep
  dsimp only
  cases hfind : st.rows.find? fun r ↦ r.coeffs.headD false with
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp_len : p.coeffs.tail.length = k := by simp [hrows p hp_mem]
    have hrows' : XORSAT.Dense.Width k (st.rows.map (XORSAT.Dense.clear p)) := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
      have h0 := hrows r0 hr0
      have hp0 := hrows p hp_mem
      simp only [XORSAT.Dense.clear]
      split_ifs <;> simp [h0, hp0]
    refine ⟨hrows', ?_, ?_, ?_⟩
    · simp only [List.length_zipWith, List.length_map, hqrest_len, hp_len, hq0_len, min_self]
    · intro r hr
      rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
      have hi_len : i < k := by
        simp only [List.length_zipWith, List.length_map, hqrest_len, hp_len, hq0_len,
          min_self] at hi
        exact hi
      have hr0 : st.qmat.tail[i]'(by simp [hqlen]; omega) ∈ st.qmat :=
        List.mem_of_mem_tail (List.getElem_mem _)
      have hr1 : (st.qmat.tail[i]'(by simp [hqlen]; omega)).length = k + 1 := hqrow _ hr0
      simp only [List.getElem_zipWith, List.length_zipWith, List.getElem_map, List.length_map,
        List.length_tail, hr1, hp_len, hq0_len, Nat.add_sub_cancel, min_self]
    · simp only [List.length_zipWith, List.length_map, hlin_len, hp_len, hq0_len, min_self]
  | none =>
    have hbase : XORSAT.Dense.Width k (st.rows.map fun r ↦ (⟨r.coeffs.tail, r.rhs⟩ :
        XORSAT.Dense.Row)) := by
      intro e he
      rcases List.mem_map.mp he with ⟨r, hr, rfl⟩
      simp [hrows r hr]
    split_ifs
    · refine ⟨fun e he ↦ ?_, hqrest_len, hqrest_row, hlin_len⟩
      rcases List.mem_cons.mp he with rfl | hmem
      · exact hq0_len
      · exact hbase e hmem
    all_goals
      refine ⟨hbase,
        by simp only [List.length_zipWith, List.length_map, hqrest_len, hq0_len, min_self],
        fun r hr ↦ ?_,
        by simp only [List.length_zipWith, List.length_map, hlin_len, hq0_len, min_self]⟩
      rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
      have hi_len : i < k := by
        simp only [List.length_zipWith, List.length_map, hqrest_len, hq0_len, min_self] at hi
        exact hi
      have hr0 : st.qmat.tail[i]'(by simp [hqlen]; omega) ∈ st.qmat :=
        List.mem_of_mem_tail (List.getElem_mem _)
      have hr1 : (st.qmat.tail[i]'(by simp [hqlen]; omega)).length = k + 1 := hqrow _ hr0
      simp only [List.getElem_zipWith, List.length_zipWith, List.getElem_map, List.length_map,
        List.length_tail, hr1, hq0_len, Nat.add_sub_cancel, min_self]

private theorem one_add_iPowZ4_odd (b2 d : Bool) :
    1 + iPowZ4 (z4Add (true, b2) (false, d)) =
      (if b2 then 1 - Complex.I else 1 + Complex.I) *
        iPowZ4 (z4Mul (true, !b2) (d, false)) := by
  cases b2 <;> cases d
  · simp [z4Add, z4Mul, iPowZ4, z4ToNat]
  · simp only [z4Add, z4Mul, iPowZ4, z4ToNat, Bool.xor_false, Bool.false_xor,
      Bool.and_false, Bool.and_true, Bool.not_false, Bool.toNat_true, mul_one,
      Bool.false_eq_true, ↓reduceIte]
    calc 1 + Complex.I ^ (1 + 2) = 1 + Complex.I ^ 2 * Complex.I := by ring
      _ = (1 + Complex.I) * (Complex.I ^ 2 * Complex.I) := by
          rw [Complex.I_sq]; ring_nf; rw [Complex.I_sq]; ring
      _ = (1 + Complex.I) * Complex.I ^ (1 + 2) := by ring
  · simp only [z4Add, z4Mul, iPowZ4, z4ToNat, Bool.xor_false, Bool.and_false,
      Bool.not_true, Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero, add_zero,
      pow_zero, ↓reduceIte]
    calc 1 + Complex.I ^ (1 + 2) = 1 + Complex.I ^ 2 * Complex.I := by ring
      _ = 1 - Complex.I := by rw [Complex.I_sq]; ring
  · simp only [z4Add, z4Mul, iPowZ4, z4ToNat, Bool.xor_false, Bool.xor_true,
      Bool.not_true, Bool.and_false, Bool.and_true, Bool.toNat_true, Bool.toNat_false,
      mul_zero, add_zero, pow_one, ↓reduceIte]
    rw [sub_mul, one_mul, Complex.I_mul_I]; ring

private theorem evalPhaseZ4_free_odd {k : ℕ} (b2 : Bool)
    (qTail : List (List Bool)) (q0 : List Bool) (linRest : List (Bool × Bool))
    (phase : Bool × Bool) (yl : List Bool)
    (hq0_len : q0.length = k) (hqTail_len : qTail.length = k)
    (hqTail_row : ∀ r ∈ qTail, r.length = k) (hlinRest_len : linRest.length = k)
    (hyl_len : yl.length = k) :
    evalPhaseZ4
      (List.zipWith (List.zipWith xor) qTail (q0.map fun a ↦ q0.map fun b ↦ a && b))
      (List.zipWith z4Add linRest (q0.map fun b ↦ if b then (true, !b2) else (false, false)))
      phase yl =
    z4Add (evalPhaseZ4 qTail linRest phase yl)
      (z4Mul (true, !b2) (XORSAT.Dense.dot q0 yl, false)) := by
  rw [dot_toZ4_eq_lin_quad q0 yl (hq0_len.trans hyl_len.symm),
    z4Mul_add_right, ← evalLinZ4_map_mul, List.map_map]
  have hq_odd : ∀ q : Bool, z4Mul (true, !b2) (false, q) = (false, q) := by
    intro q; cases b2 <;> cases q <;> decide
  have hlin_eq : (q0.map fun b ↦ if b then (true, !b2) else (false, false)) =
      q0.map (z4Mul (true, !b2) ∘ fun b ↦ if b then (true, false) else (false, false)) := by
    refine List.map_congr_left fun u _ ↦ ?_
    cases b2 <;> cases u <;> decide
  have hqx : ∀ q1 q2 : Bool, (false, xor q1 q2) = z4Add (false, q1) (false, q2) := by
    intro q1 q2; cases q1 <;> cases q2 <;> decide
  rw [hq_odd]
  simp only [evalPhaseZ4]
  rw [evalLinZ4_zipWith_add _ _ yl (hlinRest_len.trans hyl_len.symm)
        (by simp only [List.length_map, hq0_len, hyl_len]),
      evalQuadBit_zipWith_xor _ _ yl
        ⟨hqTail_len.trans hyl_len.symm, fun r hr ↦ (hqTail_row r hr).trans hyl_len.symm⟩
        ⟨by simp only [List.length_map, hq0_len, hyl_len], fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
          simp only [List.length_map, hq0_len, hyl_len]⟩,
      hlin_eq, hqx]
  apply z4ToNat_injective
  simp only [z4ToNat_z4Add, Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1; ring

/-- **Core Invariance Theorem**: one column elimination step preserves the exact complex Gauss
sum (`(gaussStep st).eval k = st.eval (k + 1)`). -/
theorem gaussStep_eval {k : ℕ} {st : GaussState} (hw : st.Width (k + 1)) :
    (gaussStep st).eval k = st.eval (k + 1) := by
  classical
  obtain ⟨hrows, hqlen, hqrow, hllen⟩ := hw
  cases hq_eq : st.qmat with
  | nil => simp [hq_eq] at hqlen
  | cons qHead qTail =>
    cases hl_eq : st.lin with
    | nil => simp [hl_eq] at hllen
    | cons c0 linRest =>
      have hqHead_len : qHead.length = k + 1 :=
        hqrow qHead (by rw [hq_eq]; exact List.mem_cons_self ..)
      have hq0_len : qHead.tail.length = k := by simp [hqHead_len]
      have hqTail_len : (qTail.map List.tail).length = k := by
        simp [hq_eq] at hqlen; simp [hqlen]
      have hqTail_row : ∀ r ∈ qTail.map List.tail, r.length = k := by
        intro r hr
        rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
        have := hqrow r0 (by rw [hq_eq]; exact List.mem_cons_of_mem _ hr0)
        simp [this]
      have hlinRest_len : linRest.length = k := by
        rw [hl_eq, List.length_cons] at hllen; exact Nat.succ.inj hllen
      -- Split `∑ x : Fin (k + 1) → Bool` into `∑ y : Fin k → Bool, ∑ b : Bool` with `b :: ofFn y`.
      have hsplit_sum : ∀ (g : List Bool → ℂ),
          (∑ x : Fin (k + 1) → Bool, g (List.ofFn x)) =
            ∑ y : Fin k → Bool, ∑ b : Bool, g (b :: List.ofFn y) := by
        intro g
        let e : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
          { toFun := fun x ↦ (fun i ↦ x i.succ, x 0)
            invFun := fun p ↦ Fin.cons p.2 p.1
            left_inv := fun x ↦ by funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
            right_inv := fun ⟨y, b⟩ ↦ by ext <;> simp }
        rw [Fintype.sum_equiv e _ (fun p ↦ g (p.2 :: List.ofFn p.1)) fun x ↦ by
              congr 1; simp [e, List.ofFn_succ],
            Fintype.sum_prod_type]
      -- Split `evalPhaseZ4` on `b :: yl`.
      have hphase_cons : ∀ (b : Bool) (yl : List Bool),
          evalPhaseZ4 (qHead :: qTail) (c0 :: linRest) st.phase (b :: yl) =
            z4Add (evalPhaseZ4 (qTail.map List.tail) linRest st.phase yl)
              (z4Add (if b then c0 else (false, false))
                (false, b && XORSAT.Dense.dot qHead.tail yl)) := by
        intro b yl
        simp only [evalPhaseZ4, evalLinZ4_cons, evalQuadBit]
        have halg : ∀ (ph a l : Bool × Bool) (q1 q2 : Bool),
            z4Add (z4Add ph (z4Add a l)) (false, xor q1 q2) =
              z4Add (z4Add (z4Add ph l) (false, q2)) (z4Add a (false, q1)) := by
          intro ⟨p1, p2⟩ ⟨a1, a2⟩ ⟨l1, l2⟩ q1 q2
          cases p1 <;> cases p2 <;> cases a1 <;> cases a2 <;> cases l1 <;> cases l2 <;>
            cases q1 <;> cases q2 <;> decide
        exact halg _ _ _ _ _
      simp only [GaussState.eval, gaussStep, hq_eq, hl_eq, List.headD_cons, List.tail_cons]
      rw [hsplit_sum (fun xl ↦ if XORSAT.Dense.Holds st.rows xl then
        iPowZ4 (evalPhaseZ4 (qHead :: qTail) (c0 :: linRest) st.phase xl) else 0)]
      cases hfind : st.rows.find? fun r ↦ r.coeffs.headD false with
      | some p =>
        dsimp only
        have hp_mem := List.mem_of_find?_eq_some hfind
        have hp_head : p.coeffs.headD false = true :=
          List.find?_some (p := fun r : XORSAT.Dense.Row ↦ r.coeffs.headD false) hfind
        have hp_len : p.coeffs.length = k + 1 := hrows p hp_mem
        have hpt_len : p.coeffs.tail.length = k := by simp [hp_len]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        set yl := List.ofFn y
        have hyl_len : yl.length = k := List.length_ofFn
        let b0 : Bool := xor p.rhs (XORSAT.Dense.dot p.coeffs.tail yl)
        have hp_holds_iff : ∀ b : Bool,
            XORSAT.Dense.dot p.coeffs (b :: yl) = p.rhs ↔ b = b0 := by
          intro b
          cases hpc : p.coeffs with
          | nil => rw [hpc] at hp_head; simp at hp_head
          | cons pc0 pt =>
            rw [hpc] at hp_head; simp only [List.headD_cons] at hp_head
            subst hp_head
            simp only [b0, hpc, List.tail_cons, dot_bool_cons, Bool.true_and]
            cases b <;> cases p.rhs <;> cases XORSAT.Dense.dot pt yl <;> decide
        have hholds_iff : ∀ b : Bool,
            XORSAT.Dense.Holds st.rows (b :: yl) ↔
              b = b0 ∧ XORSAT.Dense.Holds (st.rows.map (XORSAT.Dense.clear p)) yl := by
          intro b
          constructor
          · intro h
            have hpb := h p hp_mem
            refine ⟨(hp_holds_iff b).mp hpb, fun e he ↦ ?_⟩
            rcases List.mem_map.mp he with ⟨r, hr, rfl⟩
            exact (XORSAT.Dense.clear_holds_iff p r ((hrows r hr).trans hp_len.symm) b yl
              hp_head hpb).mpr (h r hr)
          · rintro ⟨rfl, h⟩ r hr
            have hpb := (hp_holds_iff b0).mpr rfl
            exact (XORSAT.Dense.clear_holds_iff p r ((hrows r hr).trans hp_len.symm) b0 yl
              hp_head hpb).mp (h _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
        have hsum_b : (∑ b : Bool,
            if XORSAT.Dense.Holds st.rows (b :: yl) then
              iPowZ4 (evalPhaseZ4 (qHead :: qTail) (c0 :: linRest) st.phase (b :: yl))
            else 0) =
            if XORSAT.Dense.Holds (st.rows.map (XORSAT.Dense.clear p)) yl then
              iPowZ4 (evalPhaseZ4 (qHead :: qTail) (c0 :: linRest) st.phase (b0 :: yl))
            else 0 := by
          simp_rw [hholds_iff]
          rw [Fintype.sum_bool]
          cases b0 <;> simp
        rw [hsum_b]
        by_cases hH : XORSAT.Dense.Holds (st.rows.map (XORSAT.Dense.clear p)) yl
        · simp only [hH, ↓reduceIte]
          congr 1
          rw [hphase_cons]
          -- Compute the substituted phase using `dot_toZ4_eq_lin_quad` and `two_mul_dot_mul_dot`!
          have h1 : (if b0 then c0 else (false, false)) =
              z4Add (if p.rhs then c0 else (false, false))
                (z4Add
                  (evalLinZ4 (p.coeffs.tail.map fun b ↦
                    if b then z4Mul c0 (if p.rhs then (true, true) else (true, false))
                    else (false, false)) yl)
                  (false, evalQuadBit (p.coeffs.tail.map fun a ↦
                    p.coeffs.tail.map fun b ↦ c0.1 && a && b) yl)) := by
            have hite_mul : ∀ (b : Bool) (c : Bool × Bool),
                (if b then c else (false, false)) = z4Mul c (b, false) := by
              intro b ⟨c1, c2⟩; cases b <;> cases c1 <;> cases c2 <;> decide
            have hxor_z4 : ∀ (r d : Bool),
                (xor r d, false) =
                  z4Add (r, false) (z4Mul (if r then (true, true) else (true, false)) (d,
                    false)) := by
              intro r d; cases r <;> cases d <;> decide
            rw [hite_mul, show b0 = xor p.rhs (XORSAT.Dense.dot p.coeffs.tail yl) from rfl,
              hxor_z4, z4Mul_add_right, ← hite_mul]
            congr 1
            have hmul_assoc : ∀ (x y z : Bool × Bool),
                z4Mul x (z4Mul y z) = z4Mul (z4Mul x y) z := by
              intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
              cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> decide
            rw [hmul_assoc, dot_toZ4_eq_lin_quad p.coeffs.tail yl (hpt_len.trans hyl_len.symm),
              z4Mul_add_right, ← evalLinZ4_map_mul, List.map_map]
            congr 1
            · congr 1
              refine List.map_congr_left fun u _ ↦ ?_
              rcases c0 with ⟨c1, c2⟩
              cases u <;> cases p.rhs <;> cases c1 <;> cases c2 <;> decide
            · have hq_scale : ∀ (r0 : Bool) (pt : List Bool) (ys : List Bool),
                  z4Mul (z4Mul c0 (if r0 then (true, true) else (true, false)))
                    (false, evalQuadBit (pt.map fun a ↦ pt.map fun b ↦ a && b) ys) =
                  (false, evalQuadBit (pt.map fun a ↦ pt.map fun b ↦ c0.1 && a && b) ys) := by
                intro r0 pt ys
                have hz : ∀ q : Bool,
                    z4Mul (z4Mul c0 (if r0 then (true, true) else (true, false))) (false, q) =
                      (false, c0.1 && q) := by
                  intro q; rcases c0 with ⟨c1, c2⟩
                  cases r0 <;> cases c1 <;> cases c2 <;> cases q <;> decide
                rw [hz]
                congr 1
                cases hc01 : c0.1
                · have hzero : ∀ (m : List (List Bool)) (ys : List Bool),
                      (∀ r ∈ m, ∀ x ∈ r, x = false) → evalQuadBit m ys = false := by
                    intro m ys
                    induction ys generalizing m with
                    | nil => intro _; cases m <;> rfl
                    | cons y ys ihys =>
                      intro hm
                      cases m with
                      | nil => rfl
                      | cons r ms =>
                        have hr0 : ∀ x ∈ r, x = false := hm r (List.mem_cons_self ..)
                        have hdot0 : XORSAT.Dense.dot r.tail ys = false := by
                          have hd : ∀ (u v : List Bool), (∀ x ∈ u, x = false) →
                              XORSAT.Dense.dot u v = false := by
                            intro u; induction u with
                            | nil => intro _ _; rfl
                            | cons a u ihu =>
                              intro v hu; cases v with
                              | nil => rfl
                              | cons b v =>
                                rw [dot_bool_cons, hu a (List.mem_cons_self ..),
                                  ihu v (fun x hx ↦ hu x (List.mem_cons_of_mem _ hx))]
                                rfl
                          exact hd r.tail ys fun x hx ↦ hr0 x (List.mem_of_mem_tail hx)
                        rw [evalQuadBit, hdot0, Bool.and_false, Bool.false_xor]
                        exact ihys _ fun r' hr' x hx ↦ by
                          rcases List.mem_map.mp hr' with ⟨r1, hr1, rfl⟩
                          exact hm r1 (List.mem_cons_of_mem _ hr1) x (List.mem_of_mem_tail hx)
                  simp only [Bool.false_and]
                  exact (hzero _ _ fun r hr x hx ↦ by
                    rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
                    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl).symm
                · simp
              exact hq_scale p.rhs p.coeffs.tail yl
          have h2 : (false, b0 && XORSAT.Dense.dot qHead.tail yl) =
              z4Add
                (z4Add
                  (evalLinZ4 (qHead.tail.map fun b ↦ (false, p.rhs && b)) yl)
                  (evalLinZ4 (List.zipWith (fun a b ↦ (false,
                    a && b)) p.coeffs.tail qHead.tail) yl))
                (false, evalQuadBit (List.zipWith (List.zipWith xor)
                  (p.coeffs.tail.map fun a ↦ qHead.tail.map fun b ↦ a && b)
                  (qHead.tail.map fun a ↦ p.coeffs.tail.map fun b ↦ a && b)) yl) := by
            have hsplit_b0 : (false, b0 && XORSAT.Dense.dot qHead.tail yl) =
                z4Add (false, p.rhs && XORSAT.Dense.dot qHead.tail yl)
                  (false, XORSAT.Dense.dot p.coeffs.tail yl && XORSAT.Dense.dot qHead.tail yl) := by
              dsimp only [b0]
              cases p.rhs <;> cases XORSAT.Dense.dot p.coeffs.tail yl <;>
                cases XORSAT.Dense.dot qHead.tail yl <;> decide
            have hlin_r0 : (false, p.rhs && XORSAT.Dense.dot qHead.tail yl) =
                evalLinZ4 (qHead.tail.map fun b ↦ (false, p.rhs && b)) yl := by
              have hgen : ∀ (qs ys : List Bool), qs.length = ys.length →
                  (false, p.rhs && XORSAT.Dense.dot qs ys) =
                    evalLinZ4 (qs.map fun b ↦ (false, p.rhs && b)) ys := by
                intro qs
                induction qs with
                | nil => intro ys hys; cases ys <;> simp_all [XORSAT.Dense.dot, evalLinZ4]
                | cons u qs ihq =>
                  intro ys hys
                  cases ys with
                  | nil => simp at hys
                  | cons v ys =>
                    simp only [List.length_cons, Nat.add_right_cancel_iff] at hys
                    rw [dot_bool_cons, List.map_cons, evalLinZ4_cons, ← ihq ys hys]
                    cases p.rhs <;> cases u <;> cases v <;>
                      cases XORSAT.Dense.dot qs ys <;> decide
              exact hgen qHead.tail yl (hq0_len.trans hyl_len.symm)
            rw [hsplit_b0, hlin_r0,
              two_mul_dot_mul_dot p.coeffs.tail qHead.tail yl
                (hpt_len.trans hyl_len.symm) (hq0_len.trans hyl_len.symm),
              z4Add_assoc]
          -- Combine all linear and quadratic terms using `evalLinZ4_zipWith_add` &
          -- `evalQuadBit_zipWith_xor`.
          simp only [evalPhaseZ4]
          rw [evalLinZ4_zipWith_add _ _ yl
                (by simp only [List.length_zipWith, List.length_map, hlinRest_len, hpt_len,
                  hyl_len, min_self])
                (by simp only [List.length_zipWith, List.length_map, hq0_len, hpt_len,
                  hyl_len, min_self]),
              evalLinZ4_zipWith_add _ _ yl (hlinRest_len.trans hyl_len.symm)
                (by simp only [List.length_map, hpt_len, hyl_len]),
              evalLinZ4_zipWith_add _ _ yl (by simp only [List.length_map, hq0_len, hyl_len])
                (by simp only [List.length_zipWith, hpt_len, hq0_len, hyl_len, min_self])]
          have hqP_dim :
              (p.coeffs.tail.map fun a ↦ p.coeffs.tail.map fun b ↦ c0.1 && a && b).length =
              yl.length ∧ ∀ r ∈ (p.coeffs.tail.map fun a ↦
                p.coeffs.tail.map fun b ↦ c0.1 && a && b),
              r.length = yl.length := by
            refine ⟨by simp only [List.length_map, hpt_len, hyl_len], fun r hr ↦ ?_⟩
            rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
            simp only [List.length_map, hpt_len, hyl_len]
          have hqPQ_dim : (List.zipWith (List.zipWith xor)
              (p.coeffs.tail.map fun a ↦ qHead.tail.map fun b ↦ a && b)
              (qHead.tail.map fun a ↦ p.coeffs.tail.map fun b ↦ a && b)).length = yl.length ∧
              ∀ r ∈ List.zipWith (List.zipWith xor)
                (p.coeffs.tail.map fun a ↦ qHead.tail.map fun b ↦ a && b)
                (qHead.tail.map fun a ↦ p.coeffs.tail.map fun b ↦ a && b),
              r.length = yl.length := by
            refine ⟨by simp only [List.length_zipWith, List.length_map, hpt_len, hq0_len,
              hyl_len, min_self], fun r hr ↦ ?_⟩
            rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
            simp only [List.getElem_zipWith, List.length_zipWith, List.getElem_map,
              List.length_map, hpt_len, hq0_len, hyl_len, min_self]
          have hqT_dim : (qTail.map List.tail).length = yl.length ∧
              ∀ r ∈ qTail.map List.tail, r.length = yl.length :=
            ⟨hqTail_len.trans hyl_len.symm, fun r hr ↦ (hqTail_row r hr).trans hyl_len.symm⟩
          have hqTP_dim : (List.zipWith (List.zipWith xor) (qTail.map List.tail)
              (p.coeffs.tail.map fun a ↦ p.coeffs.tail.map fun b ↦ c0.1 && a && b)).length =
              yl.length ∧
              ∀ r ∈ List.zipWith (List.zipWith xor) (qTail.map List.tail)
                (p.coeffs.tail.map fun a ↦ p.coeffs.tail.map fun b ↦ c0.1 && a && b),
              r.length = yl.length := by
            refine ⟨by simp only [List.length_zipWith, List.length_map, hqTail_len, hpt_len,
              hyl_len, min_self], fun r hr ↦ ?_⟩
            rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
            have hi_lt : i < (qTail.map List.tail).length := by
              simp only [List.length_zipWith, List.length_map, hqTail_len, hpt_len,
                min_self] at hi
              rw [hqTail_len]; exact hi
            have hqi_len : ((qTail.map List.tail)[i]'hi_lt).length = k :=
              hqTail_row _ (List.getElem_mem hi_lt)
            have hi_q : i < qTail.length := by simpa using hi_lt
            simp only [List.getElem_zipWith, List.length_zipWith, List.getElem_map,
              List.length_map, hpt_len, hyl_len]
            have hqti : (qTail[i]'hi_q).tail.length = k := by simpa [List.getElem_map] using hqi_len
            rw [hqti, min_self]
          rw [evalQuadBit_zipWith_xor _ _ yl hqTP_dim hqPQ_dim,
              evalQuadBit_zipWith_xor _ _ yl hqT_dim hqP_dim, h1, h2]
          have hfin : ∀ (ph ph1 l0 l1 l2 l3 : Bool × Bool) (q0' q1' q2' : Bool),
              z4Add (z4Add (z4Add ph ph1) (z4Add (z4Add l0 l1) (z4Add l2 l3)))
                (false, xor (xor q0' q1') q2') =
              z4Add (z4Add (z4Add ph l0) (false, q0'))
                (z4Add (z4Add ph1 (z4Add l1 (false, q1')))
                  (z4Add (z4Add l2 l3) (false, q2'))) := by
            intro ph ph1 l0 l1 l2 l3 q0' q1' q2'
            have hq : (false, xor (xor q0' q1') q2') =
                z4Add (z4Add (false, q0') (false, q1')) (false, q2') := by
              cases q0' <;> cases q1' <;> cases q2' <;> decide
            rw [hq]
            apply z4ToNat_injective
            simp only [z4ToNat_z4Add, Nat.mod_add_mod, Nat.add_mod_mod]
            congr 1; ring
          exact hfin _ _ _ _ _ _ _ _ _
        · simp [hH]
      | none =>
        dsimp only
        -- Every row in `st.rows` has leading coefficient `false`!
        have hzero_head : ∀ r ∈ st.rows, r.coeffs.headD false = false := fun r hr ↦
          Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp hfind r hr)
        have hdot_free : ∀ (r : XORSAT.Dense.Row) (_ : r ∈ st.rows) (b : Bool) (yl : List Bool),
            XORSAT.Dense.dot r.coeffs (b :: yl) = XORSAT.Dense.dot r.coeffs.tail yl := by
          intro r hr b yl
          cases hrc : r.coeffs with
          | nil => rfl
          | cons a rs =>
            have ha := hzero_head r hr
            rw [hrc] at ha; simp only [List.headD_cons] at ha
            rw [ha, dot_bool_cons]; simp
        have hholds_free : ∀ (b : Bool) (yl : List Bool),
            XORSAT.Dense.Holds st.rows (b :: yl) ↔
              XORSAT.Dense.Holds (st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩) yl := by
          intro b yl
          simp only [XORSAT.Dense.Holds, List.mem_map, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂]
          exact forall₂_congr fun r hr ↦ by rw [hdot_free r hr b yl]
        -- Pull the `b`-sum inside `Holds baseRows yl`!
        have hinner_free : ∀ y : Fin k → Bool,
            (∑ b : Bool,
              if XORSAT.Dense.Holds st.rows (b :: List.ofFn y) then
                iPowZ4 (evalPhaseZ4 (qHead :: qTail) (c0 :: linRest) st.phase (b :: List.ofFn y))
              else 0) =
            if XORSAT.Dense.Holds (st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩) (List.ofFn y) then
              iPowZ4 (evalPhaseZ4 (qTail.map List.tail) linRest st.phase (List.ofFn y)) *
                (1 + iPowZ4 (z4Add c0 (false, XORSAT.Dense.dot qHead.tail (List.ofFn y))))
            else 0 := by
          intro y
          rw [Fintype.sum_bool]
          simp_rw [hholds_free]
          by_cases hH : XORSAT.Dense.Holds (st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩)
              (List.ofFn y)
          · simp only [hH, ↓reduceIte, hphase_cons, iPowZ4_z4Add, Bool.false_eq_true,
              Bool.false_and, Bool.true_and, z4Add_zero_left, iPowZ4_zero, mul_one]
            ring
          · simp [hH]
        simp_rw [hinner_free]
        cases hc01 : c0.1
        · -- `c0.1 = false`: `c0 ∈ {0, 2}`, factor `2` + linear constraint `dot q0 y = c0.2`!
          simp only [Bool.not_false, ↓reduceIte]
          have hpow2 : (2 : ℂ) ^ (st.cnt2 + 1) * (1 + Complex.I) ^ st.cntPos *
              (1 - Complex.I) ^ st.cntNeg =
              (2 : ℂ) ^ st.cnt2 * (1 + Complex.I) ^ st.cntPos *
              (1 - Complex.I) ^ st.cntNeg * 2 := by rw [pow_succ]; ring
          rw [hpow2, mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hholds_cons : XORSAT.Dense.Holds
              (⟨qHead.tail, c0.2⟩ :: st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩) (List.ofFn y) ↔
              XORSAT.Dense.dot qHead.tail (List.ofFn y) = c0.2 ∧
              XORSAT.Dense.Holds (st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩) (List.ofFn y) := by
            simp [XORSAT.Dense.Holds]
          rw [hholds_cons]
          have hfac : (1 + iPowZ4 (z4Add c0 (false, XORSAT.Dense.dot qHead.tail (List.ofFn y)))) =
              if XORSAT.Dense.dot qHead.tail (List.ofFn y) = c0.2 then 2 else 0 := by
            rcases c0 with ⟨c1, c2⟩
            simp only at hc01; subst hc01
            cases c2 <;> cases XORSAT.Dense.dot qHead.tail (List.ofFn y) <;>
              simp [z4Add, iPowZ4, z4ToNat, Complex.I_sq] <;> ring
          rw [hfac]
          by_cases h1 : XORSAT.Dense.dot qHead.tail (List.ofFn y) = c0.2 <;>
            by_cases h2 : XORSAT.Dense.Holds (st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩)
              (List.ofFn y) <;> simp [h1, h2]; ring
        · -- `c0.1 = true`: odd free variable, factor `1 ± i` and update phase.
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hodd : ∀ (b2 : Bool), c0 = (true, b2) →
              (if b2 then 1 - Complex.I else 1 + Complex.I) *
                (∑ y : Fin k → Bool,
                  if XORSAT.Dense.Holds (st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩) (List.ofFn y)
                  then
                    iPowZ4 (evalPhaseZ4
                      (List.zipWith (List.zipWith xor) (qTail.map List.tail)
                        (qHead.tail.map fun a ↦ qHead.tail.map fun b ↦ a && b))
                      (List.zipWith z4Add linRest
                        (qHead.tail.map fun b ↦ if b then (true, !b2) else (false, false)))
                      st.phase (List.ofFn y))
                  else 0) =
              ∑ y : Fin k → Bool,
                if XORSAT.Dense.Holds (st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩) (List.ofFn y)
                then
                  iPowZ4 (evalPhaseZ4 (qTail.map List.tail) linRest st.phase (List.ofFn y)) *
                    (1 + iPowZ4 (z4Add c0 (false, XORSAT.Dense.dot qHead.tail (List.ofFn y))))
                else 0 := by
            intro b2 hc0_eq
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hH :
                XORSAT.Dense.Holds (st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩) (List.ofFn y)
            · simp only [hH, ↓reduceIte]
              rw [hc0_eq, one_add_iPowZ4_odd,
                evalPhaseZ4_free_odd b2 (qTail.map List.tail) qHead.tail linRest st.phase
                  (List.ofFn y) hq0_len hqTail_len hqTail_row hlinRest_len List.length_ofFn,
                iPowZ4_z4Add]
              ring
            · simp [hH]
          cases hc02 : c0.2
          · have hc0_eq : c0 = (true, false) := Prod.ext hc01 hc02
            rw [← hodd false hc0_eq]
            simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, pow_succ]
            ring
          · have hc0_eq : c0 = (true, true) := Prod.ext hc01 hc02
            rw [← hodd true hc0_eq]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pow_succ]
            ring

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
  rcases ph with ⟨p1, p2⟩
  cases p1 <;> cases p2
  · simp [rotZ4, iPowZ4, z4ToNat]
  · simp only [rotZ4, iPowZ4, z4ToNat, Bool.toNat_false, Bool.toNat_true, mul_one, zero_add,
      Complex.I_sq, Int.cast_neg]
    ring
  · simp only [rotZ4, iPowZ4, z4ToNat, Bool.toNat_false, Bool.toNat_true, mul_zero, add_zero,
      pow_one, Int.cast_neg]
    calc (-(b : ℂ) + (a : ℂ) * Complex.I)
        = (a : ℂ) * Complex.I + (b : ℂ) * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  · simp only [rotZ4, iPowZ4, z4ToNat, Bool.toNat_true, mul_one, Int.cast_neg]
    calc ((b : ℂ) + -(a : ℂ) * Complex.I)
        = (a : ℂ) * (Complex.I ^ 2 * Complex.I) + (b : ℂ) * (Complex.I ^ 2 * Complex.I ^ 2) := by
          rw [Complex.I_sq]; ring
      _ = ((a : ℂ) + (b : ℂ) * Complex.I) * (Complex.I * Complex.I ^ 2) := by ring
      _ = ((a : ℂ) + (b : ℂ) * Complex.I) * Complex.I ^ (1 + 2) := by ring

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
  have hdecomp : (1 + (s : ℂ) * Complex.I) ^ (2 * (r / 2)) =
      (2 : ℂ) ^ (r / 2) * Complex.I ^ (k * (r / 2)) := by
    rw [pow_mul, hsq, mul_pow, ← pow_mul]
  split_ifs with hrem
  · have hr : r = 2 * (r / 2) := by omega
    conv_lhs => rw [hr]
    rw [hdecomp, mul_one]
  · have hr : r = 2 * (r / 2) + 1 := by omega
    conv_lhs => rw [hr, pow_add, pow_one, hdecomp]

private theorem collapse_branch (cnt2 m r k : ℕ) (s : ℤ) (phase : Bool × Bool)
    (hsq : (1 + (s : ℂ) * Complex.I) ^ 2 = 2 * Complex.I ^ k) :
    let ph := z4Add phase (natToZ4 (k * (r / 2)))
    let ab := if r % 2 = 0 then rotZ4 ph 1 0 else rotZ4 ph 1 s
    (⟨false, cnt2 + m + r / 2, ab.1, ab.2⟩ : GaussOutput).toComplex =
      (2 : ℂ) ^ cnt2 * ((2 : ℂ) ^ m * (1 + (s : ℂ) * Complex.I) ^ r) * iPowZ4 phase := by
  simp only [GaussOutput.toComplex, Bool.false_eq_true, ↓reduceIte]
  rw [one_add_mul_I_pow s k r hsq]
  split_ifs with hrem
  · rw [rotZ4_spec, iPowZ4_z4Add, iPowZ4_natToZ4]
    simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, one_mul, pow_add]
    ring
  · rw [rotZ4_spec, iPowZ4_z4Add, iPowZ4_natToZ4]
    simp only [Int.cast_one, pow_add]
    ring

theorem gaussCollapse_spec (cnt2 cntPos cntNeg : ℕ) (phase : Bool × Bool) :
    (gaussCollapse cnt2 cntPos cntNeg phase).toComplex =
      (2 : ℂ) ^ cnt2 * (1 + Complex.I) ^ cntPos * (1 - Complex.I) ^ cntNeg * iPowZ4 phase := by
  have h1p1m : (1 + Complex.I) * (1 - Complex.I) = 2 := by
    calc (1 + Complex.I) * (1 - Complex.I) = 1 - Complex.I ^ 2 := by ring
      _ = 2 := by rw [Complex.I_sq]; norm_num
  have h1p2 : (1 + (1 : ℤ) * Complex.I) ^ 2 = 2 * Complex.I ^ 1 := by
    calc (1 + (1 : ℤ) * Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by
          simp only [Int.cast_one, one_mul]; ring
      _ = 2 * Complex.I ^ 1 := by rw [Complex.I_sq]; ring
  have h1m2 : (1 + (-1 : ℤ) * Complex.I) ^ 2 = 2 * Complex.I ^ 3 := by
    calc (1 + (-1 : ℤ) * Complex.I) ^ 2 = 1 - 2 * Complex.I + Complex.I ^ 2 := by
          simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]; ring
      _ = -2 * Complex.I := by rw [Complex.I_sq]; ring
      _ = 2 * (Complex.I ^ 2 * Complex.I) := by rw [Complex.I_sq]; ring
      _ = 2 * Complex.I ^ 3 := by ring
  set m := min cntPos cntNeg
  have hpm : m ≤ cntPos := Nat.min_le_left _ _
  have hqm : m ≤ cntNeg := Nat.min_le_right _ _
  have hcancel : (1 + Complex.I) ^ cntPos * (1 - Complex.I) ^ cntNeg =
      (2 : ℂ) ^ m * (1 + Complex.I) ^ (cntPos - m) * (1 - Complex.I) ^ (cntNeg - m) := by
    conv_lhs => rw [← Nat.add_sub_of_le hpm, ← Nat.add_sub_of_le hqm, pow_add, pow_add]
    calc (1 + Complex.I) ^ m * (1 + Complex.I) ^ (cntPos - m) *
          ((1 - Complex.I) ^ m * (1 - Complex.I) ^ (cntNeg - m))
        = ((1 + Complex.I) * (1 - Complex.I)) ^ m *
          (1 + Complex.I) ^ (cntPos - m) * (1 - Complex.I) ^ (cntNeg - m) := by
          rw [mul_pow]; ring
      _ = _ := by rw [h1p1m]
  by_cases hp : cntPos - m > 0
  · have hq0 : cntNeg - m = 0 := by omega
    simp only [gaussCollapse, m, hp, ↓reduceIte]
    rw [mul_assoc ((2 : ℂ) ^ cnt2), hcancel, hq0, pow_zero, mul_one]
    simpa only [one_mul, Int.cast_one] using
      collapse_branch cnt2 m (cntPos - m) 1 1 phase h1p2
  · have hp0 : cntPos - m = 0 := by omega
    simp only [gaussCollapse, m, hp, ↓reduceIte]
    rw [mul_assoc ((2 : ℂ) ^ cnt2), hcancel, hp0, pow_zero, mul_one]
    simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg] using
      collapse_branch cnt2 m (cntNeg - m) 3 (-1) phase h1m2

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
  have hiter : ∀ (n : ℕ) (st : GaussState), st.Width n →
      (gaussStep^[n] st).Width 0 ∧ (gaussStep^[n] st).eval 0 = st.eval n := by
    intro n
    induction n with
    | zero => intro st hst; exact ⟨hst, rfl⟩
    | succ n ih =>
      intro st hst
      rw [Function.iterate_succ_apply]
      obtain ⟨hw0, hev⟩ := ih (gaussStep st) (gaussStep_width hst)
      exact ⟨hw0, hev.trans (gaussStep_eval hst)⟩
  obtain ⟨hw0, hev⟩ := hiter q.width ⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩ hq
  rw [evalQuadGauss, ← hev]
  set final := gaussStep^[q.width] ⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩
  have hnil_all : ∀ r ∈ final.rows, r.coeffs = [] := fun r hr ↦
    List.eq_nil_of_length_eq_zero (hw0.1 r hr)
  have hq0 : final.qmat = [] := List.eq_nil_of_length_eq_zero hw0.2.1
  have hl0 : final.lin = [] := List.eq_nil_of_length_eq_zero hw0.2.2.2
  have hholds0 : XORSAT.Dense.Holds final.rows [] ↔ (final.rows.all fun r ↦ !r.rhs) = true := by
    simp only [XORSAT.Dense.Holds, List.all_eq_true, Bool.not_eq_true']
    refine forall_congr' fun r ↦ imp_congr_right fun hr ↦ ?_
    rw [hnil_all r hr]
    change (false = r.rhs) ↔ (r.rhs = false)
    exact eq_comm
  simp only [solveQuadGauss, GaussState.eval]
  have hsum0 : (∑ x : Fin 0 → Bool,
      if XORSAT.Dense.Holds final.rows (List.ofFn x) then
        iPowZ4 (evalPhaseZ4 final.qmat final.lin final.phase (List.ofFn x))
      else 0) =
      if (final.rows.all fun r ↦ !r.rhs) = true then iPowZ4 final.phase else 0 := by
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Bool)]
    · have hof : List.ofFn (Fin.elim0 : Fin 0 → Bool) = [] := rfl
      rw [hof, hq0, hl0, hholds0]
      simp [evalPhaseZ4, evalLinZ4, evalQuadBit, z4Add_zero_right]
    · intro x _ hne; exact absurd (funext fun i ↦ i.elim0) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum0]
  split_ifs with hall
  · exact gaussCollapse_spec final.cnt2 final.cntPos final.cntNeg final.phase
  · simp [GaussOutput.toComplex]

end Cslib.Complexity.QuadraticGaussSum
