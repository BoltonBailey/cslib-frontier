/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Equality
public import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate

/-!
# The serialized gates of the equality formula

`Formula.equalBits left right` compiles to a circuit whose code lists, in order, five gates
testing each coordinate, one true constant, and a chain of conjunctions that folds the
coordinate tests into the constant from the last coordinate to the first. This file writes that
gate list down explicitly, with raw wire numbers and the first gate wire `frontier` as a
parameter, so that circuit generators can emit and inspect the equality test without building
the formula. Translating the gate wires to another block moves `frontier`.

## Main definitions

* `Cslib.Circuits.Boolean.EqualBitsCode.gates`: the gate list of the equality test.
* `Cslib.Circuits.Boolean.EqualBitsCode.bitTest`, `Cslib.Circuits.Boolean.EqualBitsCode.bitTests`,
  `Cslib.Circuits.Boolean.EqualBitsCode.joins`: its parts, the test of one coordinate, the tests
  of all coordinates, and the conjunction chain.

## Main results

* `Cslib.Circuits.Formula.code_toCircuit_equalBits`: the code of
  `(Formula.equalBits left right).toCircuit` is `gates n` at the selected input wires, with
  output wire `n + 6 * k`.
* `Cslib.Circuits.Boolean.EqualBitsCode.map_gates`: a wire renaming that translates the first
  `6 * k` gate wires (all that the list reads) starting at `frontier` to those starting at
  `frontier'` turns `gates frontier` into `gates frontier'` at the renamed input wires.
* `Cslib.Circuits.Boolean.EqualBitsCode.length_gates`: the list has `6 * k + 1` gates.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.EqualBitsCode

/-- The five gates testing whether input wires `a` and `b` agree, as gate wires
`frontier, …, frontier + 4`: `a ∧ b`, `¬a`, `¬b`, `¬a ∧ ¬b`, and the disjunction of the first
and the fourth. -/
def bitTest (frontier a b : ℕ) : List (Op × List ℕ) :=
  [(.and, [a, b]), (.not, [a]), (.not, [b]),
    (.and, [frontier + 1, frontier + 2]), (.or, [frontier, frontier + 3])]

/-- The coordinate tests in input order; test `i` occupies gate wires `frontier + 5 * i` to
`frontier + 5 * i + 4`. -/
def bitTests {k : ℕ} (frontier : ℕ) (left right : Fin k → ℕ) : List (Op × List ℕ) :=
  (List.ofFn fun i => bitTest (frontier + 5 * i.val) (left i) (right i)).flatten

/-- Conjoin the coordinate tests into the true constant at gate wire `frontier + 5 * k`, starting
from the last coordinate; conjunction `i` is gate wire `frontier + 5 * k + 1 + i`. -/
def joins (frontier k : ℕ) : List (Op × List ℕ) :=
  List.ofFn fun i : Fin k =>
    (.and, [frontier + 5 * (k - 1 - i.val) + 4, frontier + 5 * k + i.val])

/-- The equality test of `left` and `right`: coordinate tests, the true constant, and the
conjunction chain, with first gate wire `frontier`. -/
def gates {k : ℕ} (frontier : ℕ) (left right : Fin k → ℕ) : List (Op × List ℕ) :=
  bitTests frontier left right ++ [(.const true, [])] ++ joins frontier k

/-- Each coordinate test has five gates. -/
@[simp] theorem length_bitTests {k : ℕ} (frontier : ℕ) (left right : Fin k → ℕ) :
    (bitTests frontier left right).length = 5 * k := by
  simp only [bitTests, List.length_flatten, List.map_ofFn, Function.comp_def, bitTest,
    List.length_cons, List.length_nil]
  simp
  omega

/-- The conjunction chain has one gate per coordinate. -/
@[simp] theorem length_joins (frontier k : ℕ) : (joins frontier k).length = k := by
  simp [joins]

/-- The equality test has six gates per coordinate and one constant. -/
@[simp] theorem length_gates {k : ℕ} (frontier : ℕ) (left right : Fin k → ℕ) :
    (gates frontier left right).length = 6 * k + 1 := by
  simp only [gates, List.length_append, length_bitTests, length_joins, List.length_singleton]
  omega

private theorem map_bitTest (ren : ℕ → ℕ) (frontier frontier' a b : ℕ)
    (hren : ∀ j < 4, ren (frontier + j) = frontier' + j) :
    (bitTest frontier a b).map (fun g => (g.1, g.2.map ren)) =
      bitTest frontier' (ren a) (ren b) := by
  have h0 : ren frontier = frontier' := by simpa only [Nat.add_zero] using hren 0 (by decide)
  simp [bitTest, h0, hren 1 (by decide), hren 2 (by decide), hren 3 (by decide)]

/-- A wire renaming that translates the first `6 * k` gate wires (all that the list reads)
starting at `frontier` to those starting at `frontier'` turns `gates frontier` into
`gates frontier'`, with the selected input wires renamed by the same map. -/
theorem map_gates {k frontier frontier' : ℕ} (left right : Fin k → ℕ) (ren : ℕ → ℕ)
    (hren : ∀ j < 6 * k, ren (frontier + j) = frontier' + j) :
    (gates frontier left right).map (fun g => (g.1, g.2.map ren)) =
      gates frontier' (ren ∘ left) (ren ∘ right) := by
  have hb : (bitTests frontier left right).map (fun g => (g.1, g.2.map ren)) =
      bitTests frontier' (ren ∘ left) (ren ∘ right) := by
    simp only [bitTests, List.map_flatten, List.map_ofFn, Function.comp_def]
    congr 2
    funext i
    refine map_bitTest ren _ _ _ _ fun j hj => ?_
    simpa only [Nat.add_assoc] using hren (5 * i.val + j) (by omega)
  have hj : (joins frontier k).map (fun g => (g.1, g.2.map ren)) = joins frontier' k := by
    simp only [joins, List.map_ofFn, Function.comp_def, List.map_cons, List.map_nil]
    congr 1
    funext i
    have h₁ := hren (5 * (k - 1 - i.val) + 4) (by omega)
    have h₂ := hren (5 * k + i.val) (by omega)
    simp only [Nat.add_assoc] at h₁ h₂ ⊢
    rw [h₁, h₂]
  simp [gates, hb, hj]

private theorem bitTests_succ {k : ℕ} (frontier : ℕ) (left right : Fin (k + 1) → ℕ) :
    bitTests frontier left right =
      bitTest frontier (left 0) (right 0) ++
        bitTests (frontier + 5) (left ∘ Fin.succ) (right ∘ Fin.succ) := by
  unfold bitTests
  rw [List.ofFn_succ, List.flatten_cons]
  simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Function.comp_apply]
  congr 3
  funext j
  congr 1
  simp only [Fin.val_succ]
  omega

private theorem joins_succ (frontier k : ℕ) :
    joins frontier (k + 1) = joins (frontier + 5) k ++
      [(.and, [frontier + 4, frontier + 6 * k + 5])] := by
  unfold joins
  rw [List.ofFn_succ']
  have h (i : Fin k) : frontier + 5 * (k - i.val) + 4 =
      frontier + 5 + 5 * (k - 1 - i.val) + 4 := by have := i.isLt; omega
  have h' (i : Fin k) : frontier + 5 * (k + 1) + i.val =
      frontier + 5 + 5 * k + i.val := by omega
  have he : frontier + 5 * (k + 1) + k = frontier + 6 * k + 5 := by omega
  simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, h, h', he,
    Nat.mul_zero, Nat.add_zero, List.concat_eq_append]

end Cslib.Circuits.Boolean.EqualBitsCode

namespace Cslib.Circuits.Formula

open Boolean Boolean.EqualBitsCode

private theorem code_toCircuit_bitTest {n : ℕ} (a b : Fin n) :
    ((((Formula.input a : Formula signature n).and (.input b)).or
      ((Formula.input a).not.and (Formula.input b).not)).toCircuit).code =
        (bitTest n a.val b.val, [n + 4]) := by
  have h (j : ℕ) : ¬ n + j < n := by omega
  have ha := a.isLt
  have hb := b.isLt
  simp only [Formula.and, Formula.or, Formula.not, Formula.toCircuit, Circuit.code_comp,
    Circuit.code_pi, Circuit.code_oneGate, Circuit.code_wiring, List.ofFn_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero]
  simp [bitTest, Circuit.appendCodes, Circuit.appendCode, Circuit.compCode, Circuit.compCodeWire,
    Circuit.shiftCodeWire, List.getD_eq_getElem?_getD, ha, hb, h]

private theorem code_toCircuit_cons {n : ℕ} (a b : Fin n) (tail : Formula signature n)
    (size : ℕ) (hs : tail.toCircuit.code.1.length = size)
    (ho : tail.toCircuit.code.2 = [n + size - 1]) (hpos : 0 < size) :
    ((((Formula.input a : Formula signature n).and (.input b)).or
      ((Formula.input a).not.and (Formula.input b).not)).and tail).toCircuit.code =
      (bitTest n a.val b.val ++ (Circuit.shiftCode n 5 tail.toCircuit.code).1 ++
        [(.and, [n + 4, n + 5 + size - 1])], [n + 5 + size]) := by
  have hgate : ¬ n + size - 1 < n := by omega
  have he : n + size - 1 + 5 = n + 5 + size - 1 := by omega
  rw [and_toCircuit_eq, Circuit.code_comp, Circuit.code_append, code_toCircuit_bitTest]
  simp [Circuit.code_oneGate, Circuit.compCode, Circuit.appendCode, Circuit.compCodeWire,
    Circuit.shiftCode, Circuit.shiftCodeWire, bitTest, List.ofFn_succ, List.getD_eq_getElem?_getD,
    hs, ho, hgate, he, Nat.add_assoc, Nat.add_comm size 5]

/-- The equality formula compiles to the coordinate tests in order, the true constant, and the
conjunction chain from the last coordinate to the first; the last gate is the output. -/
theorem code_toCircuit_equalBits {n k : ℕ} (left right : Fin k → Fin n) :
    (equalBits left right).toCircuit.code =
      (gates n (fun i => (left i).val) (fun i => (right i).val), [n + 6 * k]) := by
  induction k with
  | zero =>
    simp [equalBits, Formula.const, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
      Circuit.code_oneGate, Circuit.appendCodes, Circuit.compCode, Circuit.compCodeWire,
      gates, bitTests, joins, List.ofFn_zero]
  | succ k ih =>
    let tail := equalBits (left ∘ Fin.succ) (right ∘ Fin.succ)
    let l := fun i : Fin k => (left i.succ).val
    let r := fun i : Fin k => (right i.succ).val
    have hcode : tail.toCircuit.code = (gates n l r, [n + 6 * k]) :=
      ih (left ∘ Fin.succ) (right ∘ Fin.succ)
    have hsize : tail.toCircuit.code.1.length = 6 * k + 1 := by
      rw [Circuit.length_code_fst, Formula.size_toCircuit, size_equalBits]
    have hout : tail.toCircuit.code.2 = [n + (6 * k + 1) - 1] := by
      rw [hcode]
      simp
    have hmap : (Circuit.shiftCode n 5 tail.toCircuit.code).1 = gates (n + 5) l r := by
      have h := map_gates l r (Circuit.shiftCodeWire n 5) (frontier := n) (frontier' := n + 5)
        fun j _ => by rw [Circuit.shiftCodeWire, ite_eq_right (by omega)]; omega
      have hl : Circuit.shiftCodeWire n 5 ∘ l = l :=
        funext fun i => by rw [Function.comp_apply, Circuit.shiftCodeWire,
          ite_eq_left (left i.succ).isLt]
      have hr : Circuit.shiftCodeWire n 5 ∘ r = r :=
        funext fun i => by rw [Function.comp_apply, Circuit.shiftCodeWire,
          ite_eq_left (right i.succ).isLt]
      rw [hl, hr] at h
      rw [Circuit.shiftCode, hcode]
      exact h
    rw [equalBits, code_toCircuit_cons (left 0) (right 0) tail _ hsize hout (by omega), hmap]
    unfold gates
    rw [bitTests_succ, joins_succ]
    have h₀ : n + 6 * (k + 1) - 1 = n + 6 * k + 5 := by omega
    have h₁ : n + 5 + (6 * k + 1) = n + 6 * (k + 1) := by omega
    simp only [Function.comp_def, l, r, List.append_assoc, h₀, h₁]

end Cslib.Circuits.Formula
