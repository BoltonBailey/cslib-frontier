/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Pi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous components of arithmetic circuits

An arithmetic circuit with `s` gates gives, for every `d`, a circuit with at most `1 + 3 (d + 1)² s`
gates computing the homogeneous components of degree `d` of its outputs
(`Cslib.Circuits.Circuit.exists_homogeneousComponent`). This adapts the homogeneous-component
technique of [Strassen, Section 1, p. 184][Strassen1973b], which truncates to homogeneous components
while eliminating divisions over an infinite field, with linear operations free. Here the circuit is
division-free over a commutative semiring, and constants, additions and multiplications all count as
gates, which gives the exact bound above. Each wire is replaced by `d + 1` wires carrying its
components of degrees `0, …, d`. An input `x_i` has the components `0, x_i, 0, …`; a constant `c`
has `c, 0, …`; the components of a sum are the sums of the components; and the component of degree
`e` of a product is `∑_{a ≤ e} u_a v_{e - a}`, which costs at most `2 e + 3` gates. One extra gate
holds `0`.

For `ComputedWithin`, which counts the inputs as well, the component of degree `d` of a polynomial
computed within `s` nodes is computed within `1 + 3 (d + 1)² s` nodes
(`Cslib.Circuits.Arithmetic.ComputedWithin.homogeneousComponent`).

## Main results

* `Cslib.Circuits.Circuit.exists_homogeneousComponent`: homogenization of a circuit.
* `Cslib.Circuits.Arithmetic.ComputedWithin.homogeneousComponent`: the same for `ComputedWithin`.

## References

* [V. Strassen, *Vermeidung von Divisionen*, Section 1][Strassen1973b]
-/

public section

namespace Cslib.Circuits

open MvPolynomial

variable {K : Type*} [CommSemiring K] {n : ℕ}

/-! ### The product rule for homogeneous components -/

/-- The component of degree `e` of a product is the sum of the products of the components of
degrees adding up to `e`. -/
private theorem homogeneousComponent_mul_eq_sum {σ : Type*} (P Q : MvPolynomial σ K) (e : ℕ) :
    homogeneousComponent e (P * Q) =
      ∑ ab ∈ Finset.antidiagonal e, homogeneousComponent ab.1 P * homogeneousComponent ab.2 Q := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := σ) (R := K)
  have key (φ : MvPolynomial σ K) (i : ℕ) :
      ((DirectSum.decompose (homogeneousSubmodule σ K) φ i : MvPolynomial σ K)) =
        homogeneousComponent i φ :=
    decomposition.decompose'_apply φ i
  have h := DirectSum.coe_mul_apply_eq_sum_antidiagonal (homogeneousSubmodule σ K)
    (DirectSum.decompose (homogeneousSubmodule σ K) P)
    (DirectSum.decompose (homogeneousSubmodule σ K) Q) e
  rw [← DirectSum.decompose_mul] at h
  simpa only [key] using h

/-! ### Small circuits -/

/-- The sum of two single-output circuits on the same inputs. -/
private def addC (c₁ c₂ : Circuit (arithSignature K) n 1) : Circuit (arithSignature K) n 1 :=
  (Circuit.oneGate (σ := arithSignature K) ArithOp.add ![0, 1]).comp (Circuit.pi ![c₁, c₂])

omit [CommSemiring K] in
private theorem size_addC (c₁ c₂ : Circuit (arithSignature K) n 1) :
    (addC c₁ c₂).size = c₁.size + c₂.size + 1 := by
  simp [addC, Fin.sum_univ_two]

omit [CommSemiring K] in
private theorem eval_addC {A : Type*} [Add A] [Mul A] (φ : K → A)
    (c₁ c₂ : Circuit (arithSignature K) n 1) (x : Fin n → A) :
    (addC c₁ c₂).eval (arithInterpretationWith K φ) x 0 =
      c₁.eval (arithInterpretationWith K φ) x 0 + c₂.eval (arithInterpretationWith K φ) x 0 := by
  simp [addC, arithInterpretationWith]

/-- The product of two inputs. -/
private def mulC (i j : Fin n) : Circuit (arithSignature K) n 1 :=
  Circuit.oneGate (σ := arithSignature K) ArithOp.mul ![i, j]

omit [CommSemiring K] in
private theorem eval_mulC {A : Type*} [Add A] [Mul A] (φ : K → A) (i j : Fin n) (x : Fin n → A) :
    (mulC (K := K) i j).eval (arithInterpretationWith K φ) x 0 = x i * x j := by
  simp [mulC, arithInterpretationWith]

/-- A constant. -/
private def constC (a : K) : Circuit (arithSignature K) n 1 :=
  Circuit.oneGate (σ := arithSignature K) (ArithOp.const a) Fin.elim0

omit [CommSemiring K] in
private theorem eval_constC {A : Type*} [Add A] [Mul A] (φ : K → A) (a : K) (x : Fin n → A) :
    (constC (n := n) a).eval (arithInterpretationWith K φ) x 0 = φ a := by
  simp [constC, arithInterpretationWith]

/-- The sum of the products `x (f a).1 * x (f a).2` over `a < k`. -/
private def sumProdC : (k : ℕ) → (Fin k → Fin n × Fin n) → Circuit (arithSignature K) n 1
  | 0, _ => constC 0
  | k + 1, f => addC (sumProdC k (f ∘ Fin.castSucc)) (mulC (f (Fin.last k)).1 (f (Fin.last k)).2)

private theorem size_sumProdC : ∀ (k : ℕ) (f : Fin k → Fin n × Fin n),
    (sumProdC (K := K) k f).size = 2 * k + 1
  | 0, _ => by simp [sumProdC, constC]
  | k + 1, f => by
    rw [sumProdC, size_addC, size_sumProdC k]
    simp [mulC]
    omega

private theorem eval_sumProdC {A : Type*} [CommSemiring A] (φ : K →+* A) :
    ∀ (k : ℕ) (f : Fin k → Fin n × Fin n) (x : Fin n → A),
      (sumProdC k f).eval (arithInterpretationWith K φ) x 0 = ∑ a, x (f a).1 * x (f a).2
  | 0, _, x => by simp [sumProdC, eval_constC]
  | k + 1, f, x => by
    rw [sumProdC, eval_addC, eval_sumProdC φ k, eval_mulC, Fin.sum_univ_castSucc]
    rfl

/-! ### The block replacing one gate -/

/-- The input of a block carrying the component of degree `e` of argument `a`. -/
private def idx (D : ℕ) (a : Fin 2) (e : Fin (D + 1)) : Fin (2 * (D + 1) + 1) :=
  Fin.castSucc (finProdFinEquiv (a, e))

/-- The circuit computing the components of degrees `0, …, D` of the value of a gate from those of
its arguments, which it reads at `idx D a e`, and a zero, which it reads at the last input. -/
private def block (D : ℕ) : ArithOp K → Circuit (arithSignature K) (2 * (D + 1) + 1) (D + 1)
  | .add => Circuit.pi fun e =>
      Circuit.oneGate (σ := arithSignature K) ArithOp.add ![idx D 0 e, idx D 1 e]
  | .mul => Circuit.pi fun e =>
      sumProdC (e + 1) fun a => (idx D 0 ⟨a, by omega⟩, idx D 1 ⟨e - a, by omega⟩)
  | .const c => Circuit.pi fun e =>
      if (e : ℕ) = 0 then constC c else Circuit.wiring _ ![Fin.last _]

private theorem size_block_le (D : ℕ) (op : ArithOp K) : (block D op).size ≤ 3 * (D + 1) ^ 2 := by
  cases op with
  | add =>
    simp only [block, Circuit.size_pi, Circuit.size_oneGate, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    nlinarith
  | mul =>
    simp only [block, Circuit.size_pi, size_sumProdC]
    calc ∑ e : Fin (D + 1), (2 * ((e : ℕ) + 1) + 1) ≤ ∑ _e : Fin (D + 1), (2 * (D + 1) + 1) :=
          Finset.sum_le_sum fun e _ => by have := e.isLt; omega
      _ = (D + 1) * (2 * (D + 1) + 1) := by simp
      _ ≤ 3 * (D + 1) ^ 2 := by nlinarith
  | const c =>
    simp only [block, Circuit.size_pi]
    calc ∑ e : Fin (D + 1), (if (e : ℕ) = 0 then constC (n := 2 * (D + 1) + 1) c
            else Circuit.wiring (arithSignature K) ![Fin.last _]).size
        ≤ ∑ _e : Fin (D + 1), 1 := Finset.sum_le_sum fun e _ => by
          split_ifs <;> simp [constC]
      _ = D + 1 := by simp
      _ ≤ 3 * (D + 1) ^ 2 := by nlinarith

variable {R : Type*} [CommSemiring R] (φ : K →+* R) (D : ℕ) (v : Fin (2 * (D + 1) + 1) → R)
  (e : Fin (D + 1))

private theorem eval_block_add :
    (block D .add).eval (arithInterpretationWith K φ) v e = v (idx D 0 e) + v (idx D 1 e) := by
  simp [block, arithInterpretationWith]

private theorem eval_block_mul : (block D .mul).eval (arithInterpretationWith K φ) v e =
    ∑ a : Fin (e + 1), v (idx D 0 ⟨a, by omega⟩) * v (idx D 1 ⟨e - a, by omega⟩) := by
  simp only [block, Circuit.eval_pi]
  exact eval_sumProdC φ _ _ v

private theorem eval_block_const (c : K) :
    (block D (.const c)).eval (arithInterpretationWith K φ) v e =
      if (e : ℕ) = 0 then φ c else v (Fin.last _) := by
  simp only [block, Circuit.eval_pi]
  split_ifs
  · exact eval_constC _ c v
  · simp

/-! ### Homogenization -/

/-- **Homogenization of a program.** For every program with `g` gates there are a program with at
most `1 + 3 (D + 1)² g` gates on the same inputs and, for every wire `w` and `e ≤ D`, a wire of the
new program carrying the component of degree `e` of the polynomial at `w`. -/
private theorem exists_homogenize (D : ℕ) : ∀ {g : ℕ} (p : Program (arithSignature K) n g),
    ∃ (g' : ℕ) (q : Program (arithSignature K) n g') (comp : Wire n g → Fin (D + 1) → Wire n g')
      (z : Wire n g'), g' ≤ 1 + 3 * (D + 1) ^ 2 * g ∧
      q.trace (arithInterpretationWith K C) X z = 0 ∧
      ∀ w e, q.trace (arithInterpretationWith K C) X (comp w e) =
        homogeneousComponent e (p.trace (arithInterpretationWith K C) (X : Fin n → _) w)
  | _, .empty => by
    refine ⟨1, (Program.empty : Program (arithSignature K) n 0).gate ⟨ArithOp.const 0, Fin.elim0⟩,
      fun w e => match w with
        | .input i => if (e : ℕ) = 1 then .input i else .gate 0
        | .gate j => j.elim0, .gate 0, by omega, ?_, ?_⟩
    · change C 0 = 0
      exact C_0
    · intro w e
      cases w with
      | input i =>
        dsimp only
        rw [Program.trace_input, homogeneousComponent_of_mem (isHomogeneous_X K i)]
        by_cases he : (e : ℕ) = 1
        · simp only [he, ↓reduceIte, Program.trace_input]
        · simp only [he, ↓reduceIte]
          change C 0 = 0
          exact C_0
      | gate j => exact j.elim0
  | _, @Program.gate _ _ g p line => by
    obtain ⟨g', q, comp, z, hg, hz, hcomp⟩ := exists_homogenize D p
    obtain ⟨op, ws⟩ := line
    set I := arithInterpretationWith K (C : K →+* MvPolynomial (Fin n) K)
    set P := p.trace I (X : Fin n → MvPolynomial (Fin n) K)
    -- the wires feeding the block: the components of the arguments, then the zero
    let feed : Fin (2 * (D + 1) + 1) → Wire n g' := match op, ws with
      | .add, ws => Fin.lastCases z fun i => comp (ws (finProdFinEquiv.symm i).1)
          (finProdFinEquiv.symm i).2
      | .mul, ws => Fin.lastCases z fun i => comp (ws (finProdFinEquiv.symm i).1)
          (finProdFinEquiv.symm i).2
      | .const _, _ => fun _ => z
    -- the new gate's components are the outputs of the block
    have hval : ∀ e, (block D op).eval I (fun i => q.trace I X (feed i)) e =
        homogeneousComponent e ((Program.gate p ⟨op, ws⟩).trace I X (.gate (Fin.last g))) := by
      intro e
      have hlast : (Program.gate p ⟨op, ws⟩).trace I X (.gate (Fin.last g)) =
          I op (P ∘ ws) := by
        change (Program.gate p ⟨op, ws⟩).eval I X (Fin.last g) = _
        rw [Program.eval_gate_last]
        rfl
      rw [hlast]
      have harg : ∀ (h2 : ArithOp.arity K op = 2) (a : Fin 2) (b : Fin (D + 1)),
          q.trace I X (feed (idx D a b)) =
            homogeneousComponent b (P (ws (Fin.cast h2.symm a))) := by
        intro h2 a b
        cases op with
        | add =>
          simp only [feed, idx, Fin.lastCases_castSucc, Equiv.symm_apply_apply, Fin.cast_eq_self]
          exact hcomp _ _
        | mul =>
          simp only [feed, idx, Fin.lastCases_castSucc, Equiv.symm_apply_apply, Fin.cast_eq_self]
          exact hcomp _ _
        | const c => exact absurd h2 (by simp [ArithOp.arity])
      cases op with
      | add =>
        rw [eval_block_add, harg rfl, harg rfl]
        simp [I, map_add]
      | mul =>
        rw [eval_block_mul]
        simp only [harg rfl]
        change _ = homogeneousComponent e (P (ws 0) * P (ws 1))
        rw [homogeneousComponent_mul_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => homogeneousComponent a (P (ws 0)) * homogeneousComponent b (P (ws 1))),
          Finset.sum_range]
        rfl
      | const c =>
        rw [eval_block_const]
        change _ = homogeneousComponent e (C c)
        rw [homogeneousComponent_of_mem (isHomogeneous_C (Fin n) c)]
        by_cases he : (e : ℕ) = 0
        · simp only [he, ↓reduceIte]
        · simp only [he, ↓reduceIte]
          exact hz
    set bs := (block D op).size
    refine ⟨g' + bs, q.append feed (block D op).program,
      fun w e => match w with
        | .input i => (comp (.input i) e).castAdd bs
        | .gate j => if h : (j : ℕ) < g then (comp (.gate ⟨j, h⟩) e).castAdd bs
            else Program.appendedWire feed ((block D op).outputs e),
      z.castAdd bs, ?_, ?_, ?_⟩
    · have := size_block_le (K := K) D op
      nlinarith
    · rw [Program.trace_append_castAdd]
      exact hz
    · intro w e
      cases w with
      | input i =>
        simp only
        rw [Program.trace_append_castAdd, hcomp]
        rfl
      | gate j =>
        simp only
        split_ifs with h
        · rw [Program.trace_append_castAdd, hcomp]
          have hw : (Wire.gate j : Wire n (g + 1)) = (Wire.gate ⟨j, h⟩ : Wire n g).castSucc :=
            congrArg Wire.gate (Fin.ext rfl)
          rw [hw, Program.trace_gate_castSucc]
        · have hj : j = Fin.last g := Fin.ext (by have := j.isLt; simp; omega)
          subst hj
          rw [Program.trace_append_appendedWire]
          exact hval e

/-- **Homogenization**, adapting [Strassen, Section 1][Strassen1973b] to division-free circuits over
a commutative semiring in which constants, additions and multiplications all count. An arithmetic
circuit with `s` gates gives a circuit with at most `1 + 3 (d + 1)² s` gates computing the
homogeneous components of degree `d` of its outputs. -/
theorem Circuit.exists_homogeneousComponent {m : ℕ} (c : Circuit (arithSignature K) n m) (d : ℕ) :
    ∃ c' : Circuit (arithSignature K) n m, c'.size ≤ 1 + 3 * (d + 1) ^ 2 * c.size ∧
      ∀ j, c'.eval (arithInterpretationWith K C) X j =
        homogeneousComponent d (c.eval (arithInterpretationWith K C) X j) := by
  obtain ⟨g', q, comp, -, hg, -, hcomp⟩ := exists_homogenize d c.program
  exact ⟨⟨q, fun j => comp (c.outputs j) (Fin.last d)⟩, hg, fun j => hcomp _ _⟩

namespace Arithmetic

/-- **Homogenization for `ComputedWithin`.** The component of degree `d` of a polynomial computed
within `s` nodes is computed within `1 + 3 (d + 1)² s` nodes. -/
theorem ComputedWithin.homogeneousComponent {σ : Type*} {P : MvPolynomial σ K} {s : ℕ}
    (h : ComputedWithin P s) (d : ℕ) :
    ComputedWithin (MvPolynomial.homogeneousComponent d P) (1 + 3 * (d + 1) ^ 2 * s) := by
  obtain ⟨n, x, c, hs, rfl⟩ := h
  obtain ⟨c', hc', hval⟩ := c.exists_homogeneousComponent d
  refine ⟨n, x, c', ?_, ?_⟩
  · have : n ≤ 3 * (d + 1) ^ 2 * n := Nat.le_mul_of_pos_left n (by positivity)
    nlinarith
  · change MvPolynomial.rename x (c'.eval (arithInterpretationWith K C) X 0) = _
    rw [hval, rename_homogeneousComponent]
    rfl

end Arithmetic

end Cslib.Circuits
