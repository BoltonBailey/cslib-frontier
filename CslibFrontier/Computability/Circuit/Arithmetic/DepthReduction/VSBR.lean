/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strassen homogenization and Valiant–Skyum–Berkowitz–Rackoff depth reduction

This module formalizes syntactic homogenization [Strassen1973b] and the
Valiant–Skyum–Berkowitz–Rackoff (VSBR) depth-reduction theorem
[ValiantSkyumBerkowitzRackoff1983] for arithmetic circuits over any commutative semiring `K`
(see also [Saptharishi2026Survey]):

1. **Syntactically homogeneous circuits (`HomogCircuit`) and homogenization
   (`exists_homogCircuit_component`)**: whereas `Cslib.Circuits.Circuit.exists_homogeneousComponent`
   produces a plain circuit computing a homogeneous component, here every fan-in-two arithmetic
   circuit `c` over `arithSignature K` of size `s` yields, for each degree `k`, a syntactically
   homogeneous circuit `H` recording per-wire degrees (`deg` and `LineDegOk`), of size at most
   `(k + 1) ^ 2 * (s + 1)`, whose output wire has syntactic degree `k` and computes
   `(c.polynomial 0).homogeneousComponent k`.
2. **VSBR heavy-child frontier and partial-polynomial identities**: for a `HomogCircuit` `H`,
   choosing at every multiplication gate the higher-degree child (`heavyChild`) and lower-degree
   child (`lightChild`) defines the `m`-frontier `H.frontier m` of multiplication gates crossing
   degree `m` and the partial polynomial `H.partialPoly u v` (homogeneous of degree
   `H.deg u - H.deg v`). Every wire `u` of degree `> m` satisfies
   `H.wirePoly u = ∑ k ∈ H.frontier m, H.partialPoly u (.gate k) * H.wirePoly (H.heavyChild k) *
   H.wirePoly (H.lightChild k)` (`HomogCircuit.wirePoly_eq_sum_frontier`), and every pair `(u, v)`
   with `1 ≤ H.deg v ≤ m < H.deg u` satisfies the matching bilinear composition identity
   (`HomogCircuit.partialPoly_eq_sum_frontier`).
3. **VSBR depth reduction**: executing `Nat.log 2 (d + 1) + 1` two-phase doubling rounds computes
   all wire and partial polynomials up to degree `d` in both fan-in-two circuits
   (`exists_lowDepth_circuit_of_totalDegree_le`, depth `O(log d · log(s + n + d))`, size
   `poly(s, n, d)`) and unbounded-fan-in `SPCircuit`s
   (`exists_logProductDepth_SPCircuit_of_totalDegree_le`, product-depth `O(log d)`, size
   `poly(s, n, d)`), yielding the `O(log^2 n)`-depth characterization of Valiant's class `VP`
   (`mem_VP_iff_exists_logSqDepth`).

## Main definitions

* `Cslib.Circuits.Arithmetic.DepthReduction.LineDegOk`,
  `Cslib.Circuits.Arithmetic.DepthReduction.HomogCircuit`: syntactic gate degree consistency
  and syntactically homogeneous fan-in-two arithmetic circuits over `K`.
* `Cslib.Circuits.Arithmetic.DepthReduction.HomogCircuit.wirePoly`,
  `Cslib.Circuits.Arithmetic.DepthReduction.HomogCircuit.isMulGate`,
  `Cslib.Circuits.Arithmetic.DepthReduction.HomogCircuit.heavyChild`,
  `Cslib.Circuits.Arithmetic.DepthReduction.HomogCircuit.lightChild`,
  `Cslib.Circuits.Arithmetic.DepthReduction.HomogCircuit.frontier`,
  `Cslib.Circuits.Arithmetic.DepthReduction.HomogCircuit.partialPoly`: wire polynomials,
  multiplication-gate indicator, heavy/light multiplication children, degree-crossing frontier,
  and partial polynomials.

## Main results

* `Cslib.Circuits.Arithmetic.DepthReduction.HomogCircuit.isHomogeneous_wirePoly`,
  `Cslib.Circuits.Arithmetic.DepthReduction.HomogCircuit.isHomogeneous_partialPoly`: homogeneity
  of wire and partial polynomials.
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_homogCircuit_component`: syntactic
  homogenization.
* `Cslib.Circuits.Arithmetic.DepthReduction.HomogCircuit.wirePoly_eq_sum_frontier`,
  `Cslib.Circuits.Arithmetic.DepthReduction.HomogCircuit.partialPoly_eq_sum_frontier`: the VSBR
  frontier decomposition identities.
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_lowDepth_circuit_of_totalDegree_le`: VSBR
  fan-in-two depth reduction.
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_logProductDepth_SPCircuit_of_totalDegree_le`:
  VSBR `O(log d)` product-depth reduction for `SPCircuit`.
* `Cslib.Circuits.Arithmetic.DepthReduction.mem_VP_iff_exists_logSqDepth`: `VP` equals
  `O(log^2 n)`-depth polynomial-size arithmetic circuits.

## References

* [L. G. Valiant, S. Skyum, S. Berkowitz, and C. Rackoff, *Fast Parallel Computation of Polynomials
  Using Few Processors*][ValiantSkyumBerkowitzRackoff1983]
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b]
* [R. Saptharishi, *A Survey of Lower Bounds in Arithmetic Circuit
  Complexity*][Saptharishi2026Survey]
-/

public section

namespace Cslib.Circuits.Arithmetic.DepthReduction

open Finset MvPolynomial

universe u

/-! ### 1. Polynomial homogeneity helpers -/

private theorem sum_homogeneousComponent_of_totalDegree_le {K : Type u} [CommSemiring K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} {d : ℕ} (hd : p.totalDegree ≤ d) :
    ∑ k ∈ Finset.range (d + 1), p.homogeneousComponent k = p :=
  (Finset.sum_subset (Finset.range_mono (by omega : p.totalDegree + 1 ≤ d + 1)) fun k _ hnot =>
    homogeneousComponent_eq_zero k p (by
      simp only [Finset.mem_range, not_lt] at hnot
      omega)).symm.trans p.sum_homogeneousComponent

private theorem eq_C_of_isHomogeneous_zero {K : Type u} [CommSemiring K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous 0) :
    p = C (p.coeff 0) := by
  simpa using (homogeneousComponent_of_mem hp (m := 0)).symm

private theorem eq_sum_C_mul_X_of_isHomogeneous_one {K : Type u} [CommSemiring K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous 1) :
    p = ∑ i : Fin n, C (p.coeff (Finsupp.single i 1)) * X i := by
  ext e
  rw [coeff_sum]
  by_cases hd : e.degree = 1
  · obtain ⟨i, hi⟩ : e.support.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h => by
      simp only [Finsupp.degree_apply, h, Finset.sum_empty, zero_ne_one] at hd
    have hsplit : e i + ∑ j ∈ e.support.erase i, e j = 1 :=
      (Finset.add_sum_erase e.support e hi).trans (Finsupp.degree_apply e ▸ hd)
    have hei : e i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hrest : ∀ j ∈ e.support.erase i, e j = 0 := Finset.sum_eq_zero_iff.mp (by omega)
    have he_eq : e = Finsupp.single i 1 := Finsupp.ext fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hji]
        by_cases hj : j ∈ e.support
        · exact hrest j (Finset.mem_erase.mpr ⟨hji, hj⟩)
        · exact Finsupp.notMem_support_iff.mp hj
    rw [he_eq, Finset.sum_eq_single i]
    · simp [coeff_X]
    · exact fun j _ hji => by simp [coeff_X, Finsupp.single_eq_single_iff, hji.symm]
    · simp
  · rw [hp.coeff_eq_zero hd]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    simp [coeff_X, show e ≠ Finsupp.single i 1 from fun h => hd (by simp [h])]

/-! ### 2. Syntactically homogeneous circuits and Strassen homogenization -/

/-- Syntactic degree consistency of a single arithmetic gate line relative to a wire degree
assignment `deg` and target degree `d`. -/
@[expose] def LineDegOk {K : Type u} [Zero K] {n g : ℕ}
    (deg : Wire n g → ℕ) (line : Line (arithSignature K) n g) (d : ℕ) : Prop :=
  match line with
  | ⟨.const a, _⟩ => a = 0 ∨ d = 0
  | ⟨.add, w⟩ => deg (w 0) = d ∧ deg (w 1) = d
  | ⟨.mul, w⟩ => deg (w 0) + deg (w 1) = d

/-- A syntactically homogeneous fan-in-two arithmetic circuit over `K` in `n` variables.
Every wire carries a syntactic degree `deg w`; zero constants may carry any syntactic degree. -/
structure HomogCircuit (K : Type u) [Zero K] (n : ℕ) where
  /-- Underlying fan-in-two arithmetic circuit with one output. -/
  circuit : Circuit (arithSignature K) n 1
  /-- Syntactic homogeneous degree assigned to each wire. -/
  deg : Wire n circuit.size → ℕ
  /-- Every input variable has syntactic degree `1`. -/
  deg_input : ∀ i : Fin n, deg (.input i) = 1
  /-- Gate-level degree consistency: nonzero constants have degree `0`, additions preserve
  degree, and multiplications add degrees. -/
  deg_gate : ∀ k : Fin circuit.size, LineDegOk deg (circuit.program.lines k) (deg (.gate k))

namespace HomogCircuit

variable {K : Type u} [CommSemiring K] {n : ℕ}

/-- The formal polynomial computed at wire `w` of a `HomogCircuit`. -/
@[expose] noncomputable def wirePoly (H : HomogCircuit K n) (w : Wire n H.circuit.size) :
    MvPolynomial (Fin n) K :=
  H.circuit.program.trace (arithInterpretationWith K C) X w

/-- The output wire's `wirePoly` equals `H.circuit.polynomial 0`. -/
theorem wirePoly_output (H : HomogCircuit K n) :
    H.wirePoly (H.circuit.outputs 0) = H.circuit.polynomial 0 :=
  rfl

private theorem wirePoly_input (H : HomogCircuit K n) (i : Fin n) :
    H.wirePoly (.input i) = X i :=
  rfl

private theorem wirePoly_gate (H : HomogCircuit K n) (k : Fin H.circuit.size) :
    H.wirePoly (.gate k) =
      arithInterpretationWith K (C : K → MvPolynomial (Fin n) K) (H.circuit.program.lines k).op
        (fun a => H.wirePoly ((H.circuit.program.lines k).wires a)) :=
  H.circuit.program.trace_gate (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X k

/-- Every wire of a `HomogCircuit` computes a polynomial homogeneous of its syntactic degree. -/
theorem isHomogeneous_wirePoly (H : HomogCircuit K n) (w : Wire n H.circuit.size) :
    (H.wirePoly w).IsHomogeneous (H.deg w) := by
  refine H.circuit.program.wire_induction (P := fun w => (H.wirePoly w).IsHomogeneous (H.deg w))
    (fun i => by
      rw [H.wirePoly_input, H.deg_input]
      exact isHomogeneous_X K i) (fun k ih => ?_) w
  rw [H.wirePoly_gate]
  have hdg := H.deg_gate k
  cases hline : H.circuit.program.lines k with
  | mk op ws =>
    rw [hline] at hdg ih
    cases op with
    | const a =>
      simp only [arithInterpretationWith_const]
      rcases hdg with rfl | h0
      · simpa using isHomogeneous_zero (Fin n) K _
      · simpa [h0] using isHomogeneous_C (Fin n) a
    | add =>
      simpa only [arithInterpretationWith_add] using (hdg.1 ▸ ih 0).add (hdg.2 ▸ ih 1)
    | mul =>
      dsimp only [LineDegOk] at hdg
      simpa only [arithInterpretationWith_mul, ← hdg] using (ih 0).mul (ih 1)

end HomogCircuit

/-- Internal builder for homogeneous arithmetic programs carrying a syntactic degree per wire. -/
private structure HomogProg (K : Type u) [CommSemiring K] (n : ℕ) where
  size : ℕ
  program : Program (arithSignature K) n size
  deg : Wire n size → ℕ
  deg_input : ∀ i : Fin n, deg (.input i) = 1
  deg_gate : ∀ k : Fin size, LineDegOk deg (program.lines k) (deg (.gate k))

private def HomogProg.empty (K : Type u) [CommSemiring K] (n : ℕ) : HomogProg K n where
  size := 0
  program := .empty
  deg
    | .input _ => 1
    | .gate k => Fin.elim0 k
  deg_input _ := rfl
  deg_gate k := Fin.elim0 k

private def HomogProg.toHomogCircuit {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) (out : Wire n P.size) : HomogCircuit K n where
  circuit := ⟨P.program, fun _ => out⟩
  deg := P.deg
  deg_input := P.deg_input
  deg_gate := P.deg_gate

private theorem lineDegOk_mapWires {K : Type u} [Zero K] {n g₁ g₂ : ℕ}
    {deg₁ : Wire n g₁ → ℕ} {deg₂ : Wire n g₂ → ℕ} {f : Wire n g₁ → Wire n g₂}
    (hf : ∀ w, deg₂ (f w) = deg₁ w) {line : Line (arithSignature K) n g₁} {d : ℕ}
    (hd : LineDegOk deg₁ line d) :
    LineDegOk deg₂ (line.mapWires f) d := by
  cases line with
  | mk op ws =>
    cases op with
    | const _ => exact hd
    | add => exact ⟨(hf _).trans hd.1, (hf _).trans hd.2⟩
    | mul => exact (congrArg₂ (· + ·) (hf _) (hf _)).trans hd

private def HomogProg.addGate {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) (line : Line (arithSignature K) n P.size) (d : ℕ)
    (hd : LineDegOk P.deg line d) : HomogProg K n where
  size := P.size + 1
  program := P.program.gate line
  deg
    | .input _ => 1
    | .gate k => Fin.lastCases d (fun j => P.deg (.gate j)) k
  deg_input _ := rfl
  deg_gate k := by
    have hcast : ∀ w : Wire n P.size,
        (match Wire.Renaming.castSucc w with
          | .input _ => 1
          | .gate j => Fin.lastCases d (fun j => P.deg (.gate j)) j) = P.deg w := by
      intro w
      cases w with
      | input i => exact (P.deg_input i).symm
      | gate j => exact Fin.lastCases_castSucc j
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Program.lines_gate_last, Fin.lastCases_last]
      exact lineDegOk_mapWires hcast hd
    · simp only [Program.lines_gate_castSucc, Fin.lastCases_castSucc]
      exact lineDegOk_mapWires hcast (P.deg_gate j)

private theorem HomogProg.deg_addGate_castSucc {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) (line : Line (arithSignature K) n P.size) (d : ℕ) (hd)
    (w : Wire n P.size) :
    (P.addGate line d hd).deg w.castSucc = P.deg w := by
  cases w with
  | input i => exact (P.deg_input i).symm
  | gate j => simp only [HomogProg.addGate, Wire.castSucc_gate, Fin.lastCases_castSucc]

private theorem HomogProg.deg_addGate_last {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) (line : Line (arithSignature K) n P.size) (d : ℕ) (hd) :
    (P.addGate line d hd).deg (.gate (Fin.last P.size)) = d := by
  simp only [HomogProg.addGate, Fin.lastCases_last]

/-- Wire `w` of a `HomogProg` computes polynomial `p` with syntactic degree `r`. -/
private def HomogProg.HasComp {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) (r : ℕ) (p : MvPolynomial (Fin n) K) : Prop :=
  ∃ w : Wire n P.size,
    P.program.trace (arithInterpretationWith K C) X w = p ∧ P.deg w = r

private theorem HomogProg.HasComp.addGate {K : Type u} [CommSemiring K] {n : ℕ}
    {P : HomogProg K n} {r : ℕ} {p : MvPolynomial (Fin n) K} (h : P.HasComp r p)
    (line : Line (arithSignature K) n P.size) (d : ℕ) (hd) :
    (P.addGate line d hd).HasComp r p :=
  let ⟨w, hw, hdeg⟩ := h
  ⟨w.castSucc, by simpa only [HomogProg.addGate, Program.trace_gate_castSucc] using hw,
    by rw [P.deg_addGate_castSucc, hdeg]⟩

/-- Extension preorder on `HomogProg`: `P₂` preserves every `(r, p)` already computed in `P₁`. -/
private def HomogProg.Extends {K : Type u} [CommSemiring K] {n : ℕ}
    (P₁ P₂ : HomogProg K n) : Prop :=
  ∀ r p, P₁.HasComp r p → P₂.HasComp r p

private theorem HomogProg.Extends.refl {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) : P.Extends P :=
  fun _ _ h => h

private theorem HomogProg.Extends.trans {K : Type u} [CommSemiring K] {n : ℕ}
    {P₁ P₂ P₃ : HomogProg K n} (h₁ : P₁.Extends P₂) (h₂ : P₂.Extends P₃) : P₁.Extends P₃ :=
  fun r p h => h₂ r p (h₁ r p h)

private theorem HomogProg.exists_addGate {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) (line : Line (arithSignature K) n P.size) (d : ℕ)
    (hd : LineDegOk P.deg line d) :
    ∃ Q : HomogProg K n, P.Extends Q ∧ Q.size = P.size + 1 ∧
      Q.HasComp d (arithInterpretationWith K C line.op
        fun a => P.program.trace (arithInterpretationWith K C) X (line.wires a)) :=
  ⟨P.addGate line d hd, fun _ _ h => h.addGate line d hd, rfl,
    ⟨.gate (Fin.last P.size), by simp only [HomogProg.addGate, Program.trace_gate_last],
      P.deg_addGate_last line d hd⟩⟩

private theorem HomogProg.exists_addConst {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) (a : K) (r : ℕ) (hr : a = 0 ∨ r = 0) :
    ∃ Q : HomogProg K n, P.Extends Q ∧ Q.size = P.size + 1 ∧ Q.HasComp r (C a) :=
  P.exists_addGate ⟨.const a, Fin.elim0⟩ r hr

private theorem HomogProg.exists_addBinAdd {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) {r : ℕ} {p q : MvPolynomial (Fin n) K}
    (hp : P.HasComp r p) (hq : P.HasComp r q) :
    ∃ Q : HomogProg K n, P.Extends Q ∧ Q.size = P.size + 1 ∧ Q.HasComp r (p + q) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := hp
  obtain ⟨w₂, hw₂, hd₂⟩ := hq
  simpa only [arithInterpretationWith_add, Matrix.cons_val_zero, Matrix.cons_val_one, hw₁, hw₂]
    using P.exists_addGate ⟨.add, ![w₁, w₂]⟩ r ⟨hd₁, hd₂⟩

private theorem HomogProg.exists_addBinMul {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) {r₁ r₂ : ℕ} {p q : MvPolynomial (Fin n) K}
    (hp : P.HasComp r₁ p) (hq : P.HasComp r₂ q) :
    ∃ Q : HomogProg K n, P.Extends Q ∧ Q.size = P.size + 1 ∧ Q.HasComp (r₁ + r₂) (p * q) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := hp
  obtain ⟨w₂, hw₂, hd₂⟩ := hq
  simpa only [arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hw₁, hw₂]
    using P.exists_addGate ⟨.mul, ![w₁, w₂]⟩ (r₁ + r₂) (congrArg₂ (· + ·) hd₁ hd₂)

private theorem HomogProg.exists_sumList_ne_nil {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) (r : ℕ) (L : List (MvPolynomial (Fin n) K)) (hne : L ≠ [])
    (hL : ∀ p ∈ L, P.HasComp r p) :
    ∃ Q : HomogProg K n, P.Extends Q ∧ Q.size ≤ P.size + L.length - 1 ∧ Q.HasComp r L.sum := by
  induction L generalizing P with
  | nil => exact (hne rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨P, .refl P, by simp, by simpa using hL a List.mem_cons_self⟩
    | cons b tl' =>
      obtain ⟨Q₁, hE₁, hsz₁, hsum₁⟩ :=
        ih P (List.cons_ne_nil b tl') (fun p hp => hL p (List.mem_cons_of_mem a hp))
      obtain ⟨Q₂, hE₂, hsz₂, hsum₂⟩ :=
        Q₁.exists_addBinAdd (hE₁ r a (hL a List.mem_cons_self)) hsum₁
      exact ⟨Q₂, hE₁.trans hE₂, by
        simp only [List.length_cons] at hsz₁ ⊢
        omega, by simpa only [List.sum_cons] using hsum₂⟩

private theorem HomogProg.exists_convComp {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) (p q : MvPolynomial (Fin n) K) (k : ℕ)
    (hp : ∀ j ≤ k, P.HasComp j (p.homogeneousComponent j))
    (hq : ∀ j ≤ k, P.HasComp j (q.homogeneousComponent j)) :
    ∃ Q : HomogProg K n, P.Extends Q ∧ Q.size ≤ P.size + 2 * k + 1 ∧
      Q.HasComp k ((p * q).homogeneousComponent k) := by
  have hprods : ∀ m ≤ k + 1, ∃ Q : HomogProg K n, P.Extends Q ∧ Q.size ≤ P.size + m ∧
      ∀ j < m, Q.HasComp k (p.homogeneousComponent j * q.homogeneousComponent (k - j)) := by
    intro m hm
    induction m with
    | zero => exact ⟨P, .refl P, by omega, fun _ h => by omega⟩
    | succ m ih =>
      obtain ⟨Q₁, hE₁, hsz₁, hprev⟩ := ih (by omega)
      obtain ⟨Q₂, hE₂, hsz₂, hmul⟩ :=
        Q₁.exists_addBinMul (hE₁ _ _ (hp m (by omega))) (hE₁ _ _ (hq (k - m) (by omega)))
      rw [show m + (k - m) = k by omega] at hmul
      refine ⟨Q₂, hE₁.trans hE₂, by omega, fun j hj => ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · exact hmul
      · exact hE₂ _ _ (hprev j hlt)
  obtain ⟨Q₁, hE₁, hsz₁, hterms⟩ := hprods (k + 1) le_rfl
  let L := (List.range (k + 1)).map fun j =>
    p.homogeneousComponent j * q.homogeneousComponent (k - j)
  obtain ⟨Q₂, hE₂, hsz₂, hsum⟩ := Q₁.exists_sumList_ne_nil k L (by simp [L]) fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact hterms j (List.mem_range.mp hj)
  have hsum_eq : L.sum = (p * q).homogeneousComponent k := by
    rw [homogeneousComponent_mul_eq_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => p.homogeneousComponent a * q.homogeneousComponent b)]
    exact List.sum_map_range_eq_sum_range (k + 1) _
  simp only [L, List.length_map, List.length_range] at hsz₂
  exact ⟨Q₂, hE₁.trans hE₂, by omega, hsum_eq ▸ hsum⟩

private theorem HomogProg.exists_zeros {K : Type u} [CommSemiring K] {n : ℕ} (m : ℕ) :
    ∃ P : HomogProg K n, P.size ≤ m ∧ ∀ r < m, P.HasComp r (0 : MvPolynomial (Fin n) K) := by
  induction m with
  | zero => exact ⟨HomogProg.empty K n, le_rfl, fun _ h => by omega⟩
  | succ m ih =>
    obtain ⟨P₁, hsz₁, hz₁⟩ := ih
    obtain ⟨P₂, hE₂, hsz₂, hz₂⟩ := P₁.exists_addConst 0 m (Or.inl rfl)
    refine ⟨P₂, by omega, fun r hr => ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hlt
    · simpa only [map_zero] using hz₂
    · exact hE₂ _ _ (hz₁ r hlt)

private theorem HomogProg.exists_gate_step {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (line : Line (arithSignature K) n g)
    (Q₁ : HomogProg K n) (m : ℕ)
    (hcomp : ∀ (w : Wire n g) (j : ℕ), j ≤ m →
      Q₁.HasComp j ((p.trace (arithInterpretationWith K C) X w).homogeneousComponent j)) :
    let I := arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)
    let v := I line.op (fun a => p.trace I X (line.wires a))
    ∃ Q₂ : HomogProg K n, Q₁.Extends Q₂ ∧ Q₂.size ≤ Q₁.size + (2 * m + 1) ∧
      Q₂.HasComp m (v.homogeneousComponent m) := by
  intro I v
  cases line with
  | mk op ws =>
    cases op with
    | const a =>
      dsimp only [v, I]
      rw [arithInterpretationWith_const, homogeneousComponent_of_mem (isHomogeneous_C (Fin n) a)]
      split_ifs with hm0
      · obtain ⟨Q₂, hE₂, hsz₂, hc₂⟩ := Q₁.exists_addConst a m (Or.inr hm0)
        exact ⟨Q₂, hE₂, by omega, hc₂⟩
      · obtain ⟨Q₂, hE₂, hsz₂, hc₂⟩ := Q₁.exists_addConst 0 m (Or.inl rfl)
        exact ⟨Q₂, hE₂, by omega, by simpa only [map_zero] using hc₂⟩
    | add =>
      obtain ⟨Q₂, hE₂, hsz₂, hc₂⟩ :=
        Q₁.exists_addBinAdd (hcomp (ws 0) m le_rfl) (hcomp (ws 1) m le_rfl)
      exact ⟨Q₂, hE₂, by omega,
        by simpa only [v, I, arithInterpretationWith_add, map_add] using hc₂⟩
    | mul =>
      obtain ⟨Q₂, hE₂, hsz₂, hc₂⟩ := Q₁.exists_convComp _ _ m (hcomp (ws 0)) (hcomp (ws 1))
      exact ⟨Q₂, hE₂, by omega, by simpa only [v, I, arithInterpretationWith_mul] using hc₂⟩

private theorem HomogProg.exists_gate_components {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (line : Line (arithSignature K) n g)
    (P₀ : HomogProg K n) (d : ℕ)
    (hcomp₀ : ∀ (w : Wire n g) (r : ℕ), r ≤ d →
      P₀.HasComp r ((p.trace (arithInterpretationWith K C) X w).homogeneousComponent r)) :
    let I := arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)
    let v := I line.op (fun a => p.trace I X (line.wires a))
    ∀ m ≤ d + 1, ∃ Q : HomogProg K n, P₀.Extends Q ∧ Q.size ≤ P₀.size + m ^ 2 ∧
      ∀ r < m, Q.HasComp r (v.homogeneousComponent r) := by
  intro I v m hm
  induction m with
  | zero => exact ⟨P₀, .refl P₀, by simp, fun _ h => by omega⟩
  | succ m ihm =>
    obtain ⟨Q₁, hE₁, hsz₁, hprev⟩ := ihm (by omega)
    obtain ⟨Q₂, hE₂, hsz₂, hcur⟩ := HomogProg.exists_gate_step p line Q₁ m
      (fun w j hj => hE₁ _ _ (hcomp₀ w j (by omega)))
    refine ⟨Q₂, hE₁.trans hE₂, by nlinarith, fun r hr => ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hlt
    · exact hcur
    · exact hE₂ _ _ (hprev r hlt)

private theorem HomogProg.exists_of_program {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (d : ℕ) :
    ∃ P : HomogProg K n, P.size ≤ (d + 1) ^ 2 * (g + 1) ∧
      ∀ (w : Wire n g) (r : ℕ), r ≤ d →
        P.HasComp r ((p.trace (arithInterpretationWith K C) X w).homogeneousComponent r) := by
  induction p with
  | empty =>
    obtain ⟨P, hsz, hz⟩ := HomogProg.exists_zeros (K := K) (n := n) (d + 1)
    refine ⟨P, by nlinarith, fun w r hr => ?_⟩
    cases w with
    | gate j => exact Fin.elim0 j
    | input i =>
      rw [Program.trace_input, homogeneousComponent_of_mem (isHomogeneous_X K i)]
      split_ifs with hr1
      · exact ⟨.input i, rfl, hr1 ▸ P.deg_input i⟩
      · exact hz r (by omega)
  | @gate g p line ih =>
    obtain ⟨P₀, hsz₀, hcomp₀⟩ := ih
    obtain ⟨Q, hE, hszQ, hlast⟩ :=
      HomogProg.exists_gate_components p line P₀ d hcomp₀ (d + 1) le_rfl
    refine ⟨Q, by nlinarith, fun w r hr => ?_⟩
    cases w with
    | input i => simpa only [Program.trace_input] using hE _ _ (hcomp₀ (.input i) r hr)
    | gate j =>
      refine Fin.lastCases (by simpa only [Program.trace_gate_last] using hlast r (by omega))
        (fun j' => ?_) j
      rw [← Wire.castSucc_gate, Program.trace_gate_castSucc]
      exact hE _ _ (hcomp₀ (.gate j') r hr)

/-- **Strassen syntactic homogenization** [Strassen1973b]: every fan-in-two arithmetic circuit `c`
over `K` of size `s` yields, for any `k`, a syntactically homogeneous circuit `H` of size at most
`(k + 1) ^ 2 * (s + 1)` whose output has syntactic degree `k` and computes
`(c.polynomial 0).homogeneousComponent k`. -/
theorem exists_homogCircuit_component {K : Type u} [CommSemiring K] {n : ℕ}
    (c : Circuit (arithSignature K) n 1) (k : ℕ) :
    ∃ H : HomogCircuit K n,
      H.circuit.polynomial 0 = (c.polynomial 0).homogeneousComponent k ∧
      H.deg (H.circuit.outputs 0) = k ∧
      H.circuit.size ≤ (k + 1) ^ 2 * (c.size + 1) := by
  obtain ⟨P, hsz, hcomp⟩ := HomogProg.exists_of_program c.program k
  obtain ⟨w, hw, hdeg⟩ := hcomp (c.outputs 0) k le_rfl
  exact ⟨P.toHomogCircuit w, hw, hdeg, hsz⟩

/-! ### 3. VSBR heavy-child frontier and partial-polynomial identities -/

namespace HomogCircuit

/-- Internal topological index of a wire (`0` for inputs, `k + 1` for gate `k`). -/
private def wireIdx {n g : ℕ} : Wire n g → ℕ
  | .input _ => 0
  | .gate k => k.val + 1

private theorem wireIdx_lines_lt {σ : Signature.{u}} {n g : ℕ}
    (p : Program σ n g) (k : Fin g) (j : Fin (σ.Arity (p.lines k).op)) :
    wireIdx ((p.lines k).wires j) < wireIdx (.gate k : Wire n g) := by
  cases h : (p.lines k).wires j with
  | input _ => simp [wireIdx]
  | gate j' =>
    have := p.lt_of_lines_wires_eq_gate k j j' h
    simp only [wireIdx]
    omega

section Structural

variable {K : Type u} [Zero K] {n : ℕ}

/-- Whether gate `k` of `H` is a multiplication gate. -/
@[expose] def isMulGate (H : HomogCircuit K n) (k : Fin H.circuit.size) : Bool :=
  match (H.circuit.program.lines k).op with
  | .mul => true
  | _ => false

/-- The higher-degree child of a multiplication gate `k` (arbitrary on non-`mul` gates). -/
@[expose] def heavyChild (H : HomogCircuit K n) (k : Fin H.circuit.size) : Wire n H.circuit.size :=
  match H.circuit.program.lines k with
  | ⟨.mul, w⟩ => if H.deg (w 1) ≤ H.deg (w 0) then w 0 else w 1
  | _ => .gate k

/-- The lower-degree child of a multiplication gate `k` (arbitrary on non-`mul` gates). -/
@[expose] def lightChild (H : HomogCircuit K n) (k : Fin H.circuit.size) : Wire n H.circuit.size :=
  match H.circuit.program.lines k with
  | ⟨.mul, w⟩ => if H.deg (w 1) ≤ H.deg (w 0) then w 1 else w 0
  | _ => .gate k

private theorem mul_gate_cases (H : HomogCircuit K n) {k : Fin H.circuit.size}
    (hmul : H.isMulGate k = true) :
    ∃ w : Fin 2 → Wire n H.circuit.size, H.circuit.program.lines k = ⟨.mul, w⟩ ∧
      ((H.heavyChild k = w 0 ∧ H.lightChild k = w 1 ∧ H.deg (w 1) ≤ H.deg (w 0)) ∨
       (H.heavyChild k = w 1 ∧ H.lightChild k = w 0 ∧ H.deg (w 0) < H.deg (w 1))) := by
  dsimp only [isMulGate, heavyChild, lightChild] at hmul ⊢
  cases hline : H.circuit.program.lines k with
  | mk op w =>
    rw [hline] at hmul
    cases op with
    | mul =>
      refine ⟨w, rfl, ?_⟩
      dsimp only
      split_ifs with hle
      · exact Or.inl ⟨rfl, rfl, hle⟩
      · exact Or.inr ⟨rfl, rfl, by omega⟩
    | add => cases hmul
    | const _ => cases hmul

/-- At any multiplication gate `k`, the degrees of `heavyChild k` and `lightChild k` sum
to `H.deg (.gate k)`. -/
theorem deg_heavyChild_add_lightChild (H : HomogCircuit K n) {k : Fin H.circuit.size}
    (hmul : H.isMulGate k = true) :
    H.deg (H.heavyChild k) + H.deg (H.lightChild k) = H.deg (.gate k) := by
  obtain ⟨w, hline, ⟨hH, hL, _⟩ | ⟨hH, hL, _⟩⟩ := H.mul_gate_cases hmul <;>
  · have hdg := H.deg_gate k
    rw [hline] at hdg
    dsimp only [LineDegOk] at hdg
    rw [hH, hL]
    omega

/-- At any multiplication gate `k`, `lightChild k` has degree at most `heavyChild k`. -/
theorem deg_lightChild_le_heavyChild (H : HomogCircuit K n) {k : Fin H.circuit.size}
    (hmul : H.isMulGate k = true) :
    H.deg (H.lightChild k) ≤ H.deg (H.heavyChild k) := by
  obtain ⟨w, -, ⟨hH, hL, _⟩ | ⟨hH, hL, _⟩⟩ := H.mul_gate_cases hmul <;>
  · rw [hH, hL]
    omega

private theorem wireIdx_heavyChild_lt (H : HomogCircuit K n) {k : Fin H.circuit.size}
    (hmul : H.isMulGate k = true) :
    wireIdx (H.heavyChild k) < wireIdx (.gate k : Wire n H.circuit.size) := by
  obtain ⟨w, hline, ⟨hH, _, _⟩ | ⟨hH, _, _⟩⟩ := H.mul_gate_cases hmul <;>
  · have h0 := wireIdx_lines_lt H.circuit.program k
    rw [hline] at h0
    rw [hH]
    exact h0 _

/-- The `m`-frontier of `H`: multiplication gates of syntactic degree `> m` whose heavier child
(and hence both children) have syntactic degree `≤ m`. -/
@[expose] def frontier (H : HomogCircuit K n) (m : ℕ) : Finset (Fin H.circuit.size) :=
  Finset.univ.filter fun k =>
    H.isMulGate k = true ∧ m < H.deg (.gate k) ∧ H.deg (H.heavyChild k) ≤ m

/-- Characterization of membership in `H.frontier m`. -/
theorem mem_frontier_iff (H : HomogCircuit K n) (m : ℕ) (k : Fin H.circuit.size) :
    k ∈ H.frontier m ↔
      H.isMulGate k = true ∧ m < H.deg (.gate k) ∧ H.deg (H.heavyChild k) ≤ m := by
  simp only [frontier, Finset.mem_filter, Finset.mem_univ, true_and]

end Structural

section PartialPoly

variable {K : Type u} [CommSemiring K] {n : ℕ}

private theorem wirePoly_mul_eq_heavy_light (H : HomogCircuit K n) {k : Fin H.circuit.size}
    (hmul : H.isMulGate k = true) :
    H.wirePoly (.gate k) = H.wirePoly (H.heavyChild k) * H.wirePoly (H.lightChild k) := by
  obtain ⟨w, hline, ⟨hH, hL, _⟩ | ⟨hH, hL, _⟩⟩ := H.mul_gate_cases hmul <;>
  · rw [H.wirePoly_gate, hline, hH, hL]
    simp [arithInterpretationWith_mul, mul_comm]

/-- The VSBR heavy-child partial polynomial `[u : v]`: tracks the multiplicative contribution of
wire `v` to wire `u` along heavy-child multiplication paths. -/
noncomputable def partialPoly (H : HomogCircuit K n)
    (u v : Wire n H.circuit.size) : MvPolynomial (Fin n) K :=
  if u = v then 1
  else if H.deg u < H.deg v then 0
  else
    match hu : u with
    | .input _ => 0
    | .gate k =>
      match hline : H.circuit.program.lines k with
      | ⟨.const _, _⟩ => 0
      | ⟨.add, w⟩ =>
        have h0 : wireIdx (w 0) < wireIdx u := by
          rw [hu]
          have h := wireIdx_lines_lt H.circuit.program k
          rw [hline] at h
          exact h 0
        have h1 : wireIdx (w 1) < wireIdx u := by
          rw [hu]
          have h := wireIdx_lines_lt H.circuit.program k
          rw [hline] at h
          exact h 1
        H.partialPoly (w 0) v + H.partialPoly (w 1) v
      | ⟨.mul, w⟩ =>
        have h0 : wireIdx (w 0) < wireIdx u := by
          rw [hu]
          have h := wireIdx_lines_lt H.circuit.program k
          rw [hline] at h
          exact h 0
        have h1 : wireIdx (w 1) < wireIdx u := by
          rw [hu]
          have h := wireIdx_lines_lt H.circuit.program k
          rw [hline] at h
          exact h 1
        if H.deg (w 1) ≤ H.deg (w 0) then
          H.partialPoly (w 0) v * H.wirePoly (w 1)
        else
          H.partialPoly (w 1) v * H.wirePoly (w 0)
termination_by wireIdx u

/-- The self-partial polynomial `[u : u]` equals `1`. -/
theorem partialPoly_self (H : HomogCircuit K n) (u : Wire n H.circuit.size) :
    H.partialPoly u u = 1 := by
  unfold partialPoly
  simp only [↓reduceIte]

/-- If `H.deg u < H.deg v`, then `H.partialPoly u v = 0`. -/
theorem partialPoly_eq_zero_of_deg_lt (H : HomogCircuit K n) {u v : Wire n H.circuit.size}
    (hlt : H.deg u < H.deg v) : H.partialPoly u v = 0 := by
  unfold partialPoly
  have hne : u ≠ v := fun h => lt_irrefl _ (h ▸ hlt)
  simp only [hne, hlt, ↓reduceIte]

private theorem partialPoly_const_of_ne (H : HomogCircuit K n) {k : Fin H.circuit.size}
    {a : K} {ws : Fin 0 → Wire n H.circuit.size}
    (hline : H.circuit.program.lines k = ⟨.const a, ws⟩)
    {v : Wire n H.circuit.size} (hne : (Wire.gate k : Wire n H.circuit.size) ≠ v) :
    H.partialPoly (.gate k) v = 0 := by
  rw [partialPoly.eq_def]
  simp only [hne, ↓reduceIte]
  split_ifs
  · rfl
  · split <;> rename_i h <;> rw [hline] at h <;> cases h

private theorem partialPoly_add_of_ne_any (H : HomogCircuit K n) {k : Fin H.circuit.size}
    {w : Fin 2 → Wire n H.circuit.size}
    (hline : H.circuit.program.lines k = ⟨.add, w⟩)
    {v : Wire n H.circuit.size} (hne : (Wire.gate k : Wire n H.circuit.size) ≠ v) :
    H.partialPoly (.gate k) v = H.partialPoly (w 0) v + H.partialPoly (w 1) v := by
  have hdg := H.deg_gate k
  rw [hline] at hdg
  dsimp only [LineDegOk] at hdg
  by_cases hlt : H.deg (.gate k) < H.deg v
  · rw [H.partialPoly_eq_zero_of_deg_lt hlt, H.partialPoly_eq_zero_of_deg_lt (by omega),
      H.partialPoly_eq_zero_of_deg_lt (by omega), add_zero]
  · rw [partialPoly.eq_def]
    simp only [hne, hlt, ↓reduceIte]
    split <;> rename_i h <;> rw [hline] at h <;> cases h
    rfl

private theorem partialPoly_mul_of_ne (H : HomogCircuit K n) {k : Fin H.circuit.size}
    {v : Wire n H.circuit.size} (hmul : H.isMulGate k = true)
    (hne : Wire.gate k ≠ v) (hdeg : H.deg v ≤ H.deg (.gate k)) :
    H.partialPoly (.gate k) v =
      H.partialPoly (H.heavyChild k) v * H.wirePoly (H.lightChild k) := by
  obtain ⟨w, hline, hcases⟩ := H.mul_gate_cases hmul
  rw [partialPoly.eq_def]
  simp only [hne, show ¬H.deg (.gate k) < H.deg v by omega, ↓reduceIte]
  split <;> rename_i h <;> rw [hline] at h <;> cases h
  rcases hcases with ⟨hH, hL, hle⟩ | ⟨hH, hL, hlt⟩
  · rw [hH, hL, ite_eq_left hle]
  · rw [hH, hL, ite_eq_right (by omega)]

/-- Every partial polynomial `H.partialPoly u v` (for `H.deg v ≤ H.deg u`) is homogeneous of
degree `H.deg u - H.deg v`. -/
theorem isHomogeneous_partialPoly (H : HomogCircuit K n) {u v : Wire n H.circuit.size}
    (hdeg : H.deg v ≤ H.deg u) :
    (H.partialPoly u v).IsHomogeneous (H.deg u - H.deg v) := by
  have hmul {d : ℕ} (u₁ u₂ : Wire n H.circuit.size) (hd : d = H.deg u₁ + H.deg u₂)
      (ih : H.deg v ≤ H.deg u₁ → (H.partialPoly u₁ v).IsHomogeneous (H.deg u₁ - H.deg v)) :
      (H.partialPoly u₁ v * H.wirePoly u₂).IsHomogeneous (d - H.deg v) := by
    by_cases hhv : H.deg v ≤ H.deg u₁
    · rw [show d - H.deg v = (H.deg u₁ - H.deg v) + H.deg u₂ by omega]
      exact (ih hhv).mul (H.isHomogeneous_wirePoly u₂)
    · rw [H.partialPoly_eq_zero_of_deg_lt (by omega), zero_mul]
      exact isHomogeneous_zero (Fin n) K _
  fun_induction H.partialPoly u v with
  | case1 => simpa only [Nat.sub_self] using isHomogeneous_one (Fin n) K
  | case2 => omega
  | case3 => exact isHomogeneous_zero (Fin n) K _
  | case4 => exact isHomogeneous_zero (Fin n) K _
  | case5 k w hline _ _ _ _ ih0 ih1 =>
    have hdg := H.deg_gate k
    rw [hline] at hdg
    dsimp only [LineDegOk] at hdg
    exact (hdg.1 ▸ ih0 (by omega)).add (hdg.2 ▸ ih1 (by omega))
  | case6 k w hline hle _ _ _ _ ih0 =>
    simp only [hle, ↓reduceIte]
    have hdg := H.deg_gate k
    rw [hline] at hdg
    dsimp only [LineDegOk] at hdg
    exact hmul (w 0) (w 1) hdg.symm ih0
  | case7 k w hline hle _ _ _ _ ih1 =>
    simp only [hle, ↓reduceIte]
    have hdg := H.deg_gate k
    rw [hline] at hdg
    exact hmul (w 1) (w 0) (by dsimp only [LineDegOk] at hdg; omega) ih1

/-- Helper for frontier decompositions at a gate `j` lying directly on `H.frontier m`. -/
private theorem sum_frontier_of_mem (H : HomogCircuit K n) {m : ℕ}
    (F : Wire n H.circuit.size → MvPolynomial (Fin n) K)
    {j : Fin H.circuit.size} (hmul : H.isMulGate j = true) (hmem : j ∈ H.frontier m) :
    ∑ k ∈ H.frontier m,
        H.partialPoly (.gate j) (.gate k) * F (H.heavyChild k) * H.wirePoly (H.lightChild k) =
      F (H.heavyChild j) * H.wirePoly (H.lightChild j) := by
  rw [Finset.sum_eq_single j]
  · rw [H.partialPoly_self, one_mul]
  · intro k hk hkj
    have hdeg_k := ((H.mem_frontier_iff m k).mp hk).2.1
    have hdeg_hj := ((H.mem_frontier_iff m j).mp hmem).2.2
    have hne : (Wire.gate j : Wire n H.circuit.size) ≠ Wire.gate k :=
      fun h => hkj (Wire.gate.inj h).symm
    by_cases hle : H.deg (.gate k) ≤ H.deg (.gate j)
    · rw [H.partialPoly_mul_of_ne hmul hne hle,
        H.partialPoly_eq_zero_of_deg_lt (by omega), zero_mul, zero_mul, zero_mul]
    · rw [H.partialPoly_eq_zero_of_deg_lt (by omega), zero_mul, zero_mul]
  · exact fun hnot => (hnot hmem).elim

private theorem ne_gate_of_mem_frontier_of_not_mul (H : HomogCircuit K n) {m : ℕ}
    {j k : Fin H.circuit.size} (hj : H.isMulGate j ≠ true) (hk : k ∈ H.frontier m) :
    (Wire.gate j : Wire n H.circuit.size) ≠ Wire.gate k := fun h => by
  cases h
  exact hj ((H.mem_frontier_iff m j).mp hk).1

/-- Unified frontier decomposition lemma for any wire-indexed family `F` satisfying the VSBR
const/add/heavy-mul recurrences above degree `m`. -/
private theorem eq_sum_frontier_of_recurrence (H : HomogCircuit K n) {m : ℕ} (hm : 1 ≤ m)
    (F : Wire n H.circuit.size → MvPolynomial (Fin n) K)
    (hconst : ∀ j a ws, m < H.deg (.gate j) → H.circuit.program.lines j = ⟨.const a, ws⟩ →
      F (.gate j) = 0)
    (hadd : ∀ j w, m < H.deg (.gate j) → H.circuit.program.lines j = ⟨.add, w⟩ →
      F (.gate j) = F (w 0) + F (w 1))
    (hmulRec : ∀ j, m < H.deg (.gate j) → H.isMulGate j = true →
      F (.gate j) = F (H.heavyChild j) * H.wirePoly (H.lightChild j))
    {u : Wire n H.circuit.size} (hdeg : m < H.deg u) :
    F u = ∑ k ∈ H.frontier m,
      H.partialPoly u (.gate k) * F (H.heavyChild k) * H.wirePoly (H.lightChild k) := by
  induction hd : wireIdx u using Nat.strong_induction_on generalizing u with
  | ind idx ih =>
    cases u with
    | input i =>
      have := H.deg_input i
      omega
    | gate j =>
      by_cases hmul : H.isMulGate j = true
      · by_cases hmem : j ∈ H.frontier m
        · rw [hmulRec j hdeg hmul, H.sum_frontier_of_mem F hmul hmem]
        · have hheavy_gt : m < H.deg (H.heavyChild j) := by
            by_contra hle
            exact hmem ((H.mem_frontier_iff m j).mpr ⟨hmul, hdeg, by omega⟩)
          rw [hmulRec j hdeg hmul, ih (wireIdx (H.heavyChild j))
            (hd ▸ H.wireIdx_heavyChild_lt hmul) hheavy_gt rfl, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : (Wire.gate j : Wire n H.circuit.size) ≠ Wire.gate k := fun h => by
            cases h
            exact hmem hk
          by_cases hle : H.deg (.gate k) ≤ H.deg (.gate j)
          · rw [H.partialPoly_mul_of_ne hmul hne hle]
            ring
          · have := H.deg_heavyChild_add_lightChild hmul
            rw [H.partialPoly_eq_zero_of_deg_lt (u := H.heavyChild j) (v := .gate k) (by omega),
              H.partialPoly_eq_zero_of_deg_lt (u := .gate j) (v := .gate k) (by omega)]
            simp only [zero_mul]
      · have hdg := H.deg_gate j
        have hlt := wireIdx_lines_lt H.circuit.program j
        cases hline : H.circuit.program.lines j with
        | mk op w =>
          rw [hline] at hdg hlt
          dsimp only [LineDegOk] at hdg
          cases op with
          | mul => exact (hmul (by simp only [isMulGate, hline])).elim
          | const a =>
            rw [hconst j a w hdeg hline]
            exact (Finset.sum_eq_zero fun k hk => by
              rw [H.partialPoly_const_of_ne hline (H.ne_gate_of_mem_frontier_of_not_mul hmul hk),
                zero_mul, zero_mul]).symm
          | add =>
            rw [hadd j w hdeg hline, ih _ (hd ▸ hlt 0) (by omega) rfl,
              ih _ (hd ▸ hlt 1) (by omega) rfl, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [H.partialPoly_add_of_ne_any hline (H.ne_gate_of_mem_frontier_of_not_mul hmul hk)]
            ring

/-- **VSBR Identity 1 (wire decomposition at frontier `m`)** [ValiantSkyumBerkowitzRackoff1983]:
for any `1 ≤ m < H.deg u`, `H.wirePoly u` decomposes over the `m`-frontier `H.frontier m`. -/
theorem wirePoly_eq_sum_frontier (H : HomogCircuit K n) {m : ℕ} (hm : 1 ≤ m)
    {u : Wire n H.circuit.size} (hdeg : m < H.deg u) :
    H.wirePoly u =
      ∑ k ∈ H.frontier m,
        H.partialPoly u (.gate k) * H.wirePoly (H.heavyChild k) * H.wirePoly (H.lightChild k) := by
  refine H.eq_sum_frontier_of_recurrence hm H.wirePoly (fun j a ws hj hline => ?_)
    (fun j w _ hline => by
      rw [H.wirePoly_gate, hline]
      rfl)
    (fun _ _ hmul => H.wirePoly_mul_eq_heavy_light hmul) hdeg
  have hdg := H.deg_gate j
  rw [hline] at hdg
  rw [H.wirePoly_gate, hline, arithInterpretationWith_const]
  rcases hdg with rfl | h0
  · exact map_zero C
  · omega

/-- **VSBR Identity 2 (partial-polynomial composition at frontier `m`)**
[ValiantSkyumBerkowitzRackoff1983]: for any `1 ≤ H.deg v ≤ m < H.deg u`, `H.partialPoly u v`
decomposes over `H.frontier m`. -/
theorem partialPoly_eq_sum_frontier (H : HomogCircuit K n) {m : ℕ}
    {u v : Wire n H.circuit.size} (hv1 : 1 ≤ H.deg v) (hvm : H.deg v ≤ m)
    (hdeg : m < H.deg u) :
    H.partialPoly u v =
      ∑ k ∈ H.frontier m,
        H.partialPoly u (.gate k) * H.partialPoly (H.heavyChild k) v *
          H.wirePoly (H.lightChild k) :=
  H.eq_sum_frontier_of_recurrence (by omega) (fun x => H.partialPoly x v)
    (fun _ _ _ hj hline => H.partialPoly_const_of_ne hline fun h => absurd (h ▸ hj) (by omega))
    (fun _ _ hj hline => H.partialPoly_add_of_ne_any hline fun h => absurd (h ▸ hj) (by omega))
    (fun _ hj hmul => H.partialPoly_mul_of_ne hmul (fun h => absurd (h ▸ hj) (by omega)) (by omega))
    hdeg

end PartialPoly

end HomogCircuit

/-! ### 4. Depth-tracked synthesis helpers (fan-in-2 and unbounded `SPCircuit`) -/

/-- A program `p` in `n` variables computes polynomial `f` at weighted depth `≤ D`. -/
private def HasDepthPoly {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n : ℕ}
    (I : Interpretation σ (MvPolynomial (Fin n) K)) (cost : σ.Op → ℕ) {g : ℕ}
    (p : Program σ n g) (f : MvPolynomial (Fin n) K) (D : ℕ) : Prop :=
  ∃ w : Wire n g, p.trace I X w = f ∧ p.wireDepthsWith cost w ≤ D

private theorem HasDepthPoly.mono {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g : ℕ}
    {I : Interpretation σ (MvPolynomial (Fin n) K)} {cost : σ.Op → ℕ} {p : Program σ n g}
    {f : MvPolynomial (Fin n) K} {D₁ D₂ : ℕ} (h : HasDepthPoly I cost p f D₁) (hD : D₁ ≤ D₂) :
    HasDepthPoly I cost p f D₂ :=
  let ⟨w, hw, hd⟩ := h
  ⟨w, hw, hd.trans hD⟩

private theorem HasDepthPoly.gate_cast {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g : ℕ}
    {I : Interpretation σ (MvPolynomial (Fin n) K)} {cost : σ.Op → ℕ} {p : Program σ n g}
    {f : MvPolynomial (Fin n) K} {D : ℕ} (h : HasDepthPoly I cost p f D) (line : Line σ n g) :
    HasDepthPoly I cost (p.gate line) f D :=
  let ⟨w, hw, hd⟩ := h
  ⟨w.castSucc, by simpa only [Program.trace_gate_castSucc] using hw,
    by simpa only [Program.wireDepthsWith_gate_castSucc] using hd⟩

/-- Extension relation on depth-tracked programs: preserves all polynomials and depth bounds. -/
private def ProgExt {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g₁ g₂ : ℕ}
    (I : Interpretation σ (MvPolynomial (Fin n) K)) (cost : σ.Op → ℕ)
    (p₁ : Program σ n g₁) (p₂ : Program σ n g₂) : Prop :=
  ∀ f D, HasDepthPoly I cost p₁ f D → HasDepthPoly I cost p₂ f D

private theorem ProgExt.refl {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g : ℕ}
    {I : Interpretation σ (MvPolynomial (Fin n) K)} {cost : σ.Op → ℕ} (p : Program σ n g) :
    ProgExt I cost p p :=
  fun _ _ h => h

private theorem ProgExt.trans {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g₁ g₂ g₃ : ℕ}
    {I : Interpretation σ (MvPolynomial (Fin n) K)} {cost : σ.Op → ℕ}
    {p₁ : Program σ n g₁} {p₂ : Program σ n g₂} {p₃ : Program σ n g₃}
    (h₁ : ProgExt I cost p₁ p₂) (h₂ : ProgExt I cost p₂ p₃) : ProgExt I cost p₁ p₃ :=
  fun f D h => h₂ f D (h₁ f D h)

private theorem exists_extend_batch {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g : ℕ}
    {I : Interpretation σ (MvPolynomial (Fin n) K)} {cost : σ.Op → ℕ}
    (p : Program σ n g) {α : Type*} (L : List α) (val : α → MvPolynomial (Fin n) K)
    (G D : ℕ)
    (hstep : ∀ a ∈ L, ∀ {g' : ℕ} (q : Program σ n g'), ProgExt I cost p q →
      ∃ (g'' : ℕ) (q' : Program σ n g''), ProgExt I cost q q' ∧ g'' ≤ g' + G ∧
        HasDepthPoly I cost q' (val a) D) :
    ∃ (g' : ℕ) (p' : Program σ n g'), ProgExt I cost p p' ∧ g' ≤ g + L.length * G ∧
      ∀ a ∈ L, HasDepthPoly I cost p' (val a) D := by
  induction L with
  | nil => exact ⟨g, p, ProgExt.refl p, by simp, fun _ h => by cases h⟩
  | cons a tl ih =>
    obtain ⟨g₁, p₁, hE₁, hsz₁, htl⟩ := ih fun b hb => hstep b (List.mem_cons_of_mem a hb)
    obtain ⟨g₂, p₂, hE₂, hsz₂, ha⟩ := hstep a List.mem_cons_self p₁ hE₁
    refine ⟨g₂, p₂, hE₁.trans hE₂, ?_, fun b hb => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, one_mul]
      omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact hE₂ _ _ (htl b hb')

private theorem exists_extend_finset {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g : ℕ}
    {I : Interpretation σ (MvPolynomial (Fin n) K)} {cost : σ.Op → ℕ}
    (p : Program σ n g) {α : Type*} (s : Finset α) (val : α → MvPolynomial (Fin n) K)
    (G D : ℕ)
    (hstep : ∀ a ∈ s, ∀ {g' : ℕ} (q : Program σ n g'), ProgExt I cost p q →
      ∃ (g'' : ℕ) (q' : Program σ n g''), ProgExt I cost q q' ∧ g'' ≤ g' + G ∧
        HasDepthPoly I cost q' (val a) D) :
    ∃ (g' : ℕ) (p' : Program σ n g'), ProgExt I cost p p' ∧ g' ≤ g + s.card * G ∧
      ∀ a ∈ s, HasDepthPoly I cost p' (val a) D := by
  obtain ⟨g', p', hE, hsz, hall⟩ :=
    exists_extend_batch p s.toList val G D fun a ha => hstep a (Finset.mem_toList.mp ha)
  rw [Finset.length_toList] at hsz
  exact ⟨g', p', hE, hsz, fun a ha => hall a (Finset.mem_toList.mpr ha)⟩

private theorem progExt_append {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g₁ g₂ : ℕ}
    {I : Interpretation σ (MvPolynomial (Fin n) K)} {cost : σ.Op → ℕ}
    (p₁ : Program σ n g₁) (p₂ : Program σ n g₂) :
    ProgExt I cost p₁ (p₁.append Wire.input p₂) ∧
      ProgExt I cost p₂ (p₁.append Wire.input p₂) :=
  ⟨fun _ _ ⟨w, hw, hd⟩ => ⟨w.castAdd g₂,
    by simpa only [Program.trace_append_castAdd] using hw,
    by simpa only [Program.wireDepthsWith_append_castAdd] using hd⟩,
   fun _ _ ⟨w, hw, hd⟩ => ⟨Program.appendedWire Wire.input w,
    by simpa only [Program.trace_append_appendedWire, Program.trace_input] using hw,
    (Program.wireDepthsWith_append_appendedWire_le p₁ Wire.input cost (D := 0)
      (fun _ => by simp only [Program.wireDepthsWith_input, le_rfl]) p₂ w).trans (by omega)⟩⟩

private theorem exists_addNullary {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g : ℕ}
    {I : Interpretation σ (MvPolynomial (Fin n) K)} {cost : σ.Op → ℕ}
    (p : Program σ n g) (op : σ.Op) (har : σ.Arity op = 0) :
    ∃ q : Program σ n (g + 1),
      ProgExt I cost p q ∧
      HasDepthPoly I cost q (I op fun i => (har ▸ i).elim0) (cost op) := by
  let line : Line σ n g := ⟨op, fun i => (har ▸ i).elim0⟩
  refine ⟨p.gate line, fun _ _ h => h.gate_cast line, ⟨.gate (Fin.last g), ?_, ?_⟩⟩
  · simp only [Program.trace_gate_last, line]
    exact congrArg (I op) (funext fun i => (har ▸ i).elim0)
  · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    exact (Nat.add_le_add_right (Finset.sup_le fun i _ => (har ▸ i).elim0) _).trans_eq (zero_add _)

/-! #### Fan-in-2 arithmetic helpers (`arithSignature K`, unit cost `1`) -/

private theorem arith_addConst {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (a : K) :
    ∃ (q : Program (arithSignature K) n (g + 1)),
      ProgExt (arithInterpretationWith K C) 1 p q ∧
      HasDepthPoly (arithInterpretationWith K C) 1 q (C a) 1 :=
  exists_addNullary (I := arithInterpretationWith K C) (cost := 1) p (.const a) rfl

private theorem arith_addBin {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (op : ArithOp K) (hop : op = .add ∨ op = .mul)
    {f₁ f₂ : MvPolynomial (Fin n) K} {D : ℕ}
    (h₁ : HasDepthPoly (arithInterpretationWith K C) 1 p f₁ D)
    (h₂ : HasDepthPoly (arithInterpretationWith K C) 1 p f₂ D) :
    ∃ (q : Program (arithSignature K) n (g + 1)),
      ProgExt (arithInterpretationWith K C) 1 p q ∧
      HasDepthPoly (arithInterpretationWith K C) 1 q
        (match op with | .add => f₁ + f₂ | .mul => f₁ * f₂ | .const a => C a) (D + 1) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := h₁
  obtain ⟨w₂, hw₂, hd₂⟩ := h₂
  have har : (arithSignature K).Arity op = 2 := hop.elim (· ▸ rfl) (· ▸ rfl)
  let line : Line (arithSignature K) n g := ⟨op, fun i => ![w₁, w₂] (Fin.cast har i)⟩
  refine ⟨p.gate line, fun _ _ h => h.gate_cast line, ⟨.gate (Fin.last g), ?_, ?_⟩⟩
  · rcases hop with rfl | rfl
    · simp only [Program.trace_gate_last, line, arithInterpretationWith_add, Fin.cast_refl,
        id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hw₁, hw₂]
    · simp only [Program.trace_gate_last, line, arithInterpretationWith_mul, Fin.cast_refl,
        id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hw₁, hw₂]
  · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    refine Nat.add_le_add_right (Finset.sup_le fun i _ => ?_) 1
    rcases hop with rfl | rfl <;> (fin_cases i <;> assumption)

/-- Tight size bound (`g' ≤ g + L.length - 1`) for balanced sum of a nonempty list. -/
private theorem arith_balancedSum_ne_nil {K : Type u} [CommSemiring K] {n : ℕ}
    (L : List (MvPolynomial (Fin n) K)) (hne : L ≠ []) :
    ∀ {g : ℕ} (p : Program (arithSignature K) n g) (D : ℕ),
      (∀ f ∈ L, HasDepthPoly (arithInterpretationWith K C) 1 p f D) →
      ∃ (g' : ℕ) (q : Program (arithSignature K) n g'),
        ProgExt (arithInterpretationWith K C) 1 p q ∧
        g' ≤ g + L.length - 1 ∧
        HasDepthPoly (arithInterpretationWith K C) 1 q L.sum (D + Nat.clog 2 L.length) := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    intro g p D hL
    match L with
    | [] => exact (hne rfl).elim
    | [a] =>
      subst hlen
      exact ⟨g, p, ProgExt.refl p, by simp, by simpa using hL a List.mem_cons_self⟩
    | a :: b :: tl' =>
      set Lfull := a :: b :: tl'
      have hm2 : 2 ≤ m := hlen ▸ Nat.le_add_left 2 tl'.length
      let L₁ := Lfull.take (m / 2)
      let L₂ := Lfull.drop (m / 2)
      have hlen₁ : L₁.length = m / 2 := (List.length_take ..).trans (by omega)
      have hlen₂ : L₂.length = m - m / 2 := (List.length_drop ..).trans (by omega)
      have hclog : ∀ k ≤ (m + 1) / 2, Nat.clog 2 k + 1 ≤ Nat.clog 2 m := fun k hk => by
        have := Nat.clog_mono_right 2 (show k ≤ (m + 2 - 1) / 2 by omega)
        have := Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < m)
        omega
      obtain ⟨g₁, p₁, hE₁, hsz₁, hs₁⟩ := ih L₁.length (by omega) L₁
        (List.ne_nil_of_length_pos (by omega)) rfl p D fun f hf => hL f (List.mem_of_mem_take hf)
      obtain ⟨g₂, p₂, hE₂, hsz₂, hs₂⟩ := ih L₂.length (by omega) L₂
        (List.ne_nil_of_length_pos (by omega)) rfl p₁ D
        fun f hf => hE₁ _ _ (hL f (List.mem_of_mem_drop hf))
      have := hclog L₁.length (by omega)
      have := hclog L₂.length (by omega)
      obtain ⟨q, hE₃, hs₃⟩ := arith_addBin p₂ .add (Or.inl rfl)
        ((hE₂ _ _ hs₁).mono (by omega : D + Nat.clog 2 L₁.length ≤ D + Nat.clog 2 m - 1))
        (hs₂.mono (by omega : D + Nat.clog 2 L₂.length ≤ D + Nat.clog 2 m - 1))
      rw [← List.sum_append, List.take_append_drop] at hs₃
      exact ⟨g₂ + 1, q, (hE₁.trans hE₂).trans hE₃, by omega, hs₃.mono (by omega)⟩

private theorem arith_balancedSum_tight {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (L : List (MvPolynomial (Fin n) K)) (D : ℕ)
    (hL : ∀ f ∈ L, HasDepthPoly (arithInterpretationWith K C) 1 p f D) :
    ∃ (g' : ℕ) (q : Program (arithSignature K) n g'),
      ProgExt (arithInterpretationWith K C) 1 p q ∧
      g' ≤ g + L.length + 1 ∧
      HasDepthPoly (arithInterpretationWith K C) 1 q L.sum (D + Nat.clog 2 L.length + 1) := by
  rcases eq_or_ne L [] with rfl | hne
  · obtain ⟨q, hE, hc⟩ := arith_addConst p 0
    exact ⟨g + 1, q, hE, by omega, by simpa only [map_zero, List.sum_nil] using hc.mono (by omega)⟩
  · obtain ⟨g', q, hE, hsz, hs⟩ := arith_balancedSum_ne_nil L hne p D hL
    exact ⟨g', q, hE, by omega, hs.mono (by omega)⟩

/-- Compute any polynomial homogeneous of degree `≤ 1` in fan-in-2 arithmetic depth
`≤ Nat.clog 2 n + 3` and at most `3 * n + 2` gates. -/
private theorem arith_addDegLeOne {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {f : MvPolynomial (Fin n) K} {r : ℕ}
    (hf : f.IsHomogeneous r) (hr : r ≤ 1) :
    ∃ (g' : ℕ) (q : Program (arithSignature K) n g'),
      ProgExt (arithInterpretationWith K C) 1 p q ∧
      g' ≤ g + 3 * n + 2 ∧
      HasDepthPoly (arithInterpretationWith K C) 1 q f (Nat.clog 2 n + 3) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · obtain ⟨q, hE, hc⟩ := arith_addConst p (f.coeff 0)
    exact ⟨g + 1, q, hE, by omega, eq_C_of_isHomogeneous_zero hf ▸ hc.mono (by omega)⟩
  · let term (i : Fin n) : MvPolynomial (Fin n) K := C (f.coeff (Finsupp.single i 1)) * X i
    obtain ⟨g₁, p₁, hE₁, hsz₁, hterms⟩ :=
      exists_extend_finset p Finset.univ term 2 2 fun i _ _ q _ => by
        obtain ⟨q₁, hEq₁, hc⟩ := arith_addConst q (f.coeff (Finsupp.single i 1))
        obtain ⟨q₂, hEq₂, hmul⟩ := arith_addBin q₁ .mul (Or.inr rfl) hc
          ⟨.input i, rfl, by simp only [Program.wireDepthsWith_input, zero_le]⟩
        exact ⟨_, q₂, hEq₁.trans hEq₂, le_rfl, hmul⟩
    obtain ⟨g₂, p₂, hE₂, hsz₂, hsum⟩ := arith_balancedSum_tight p₁ (List.ofFn term) 2 fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hterms i (Finset.mem_univ i)
    rw [List.sum_ofFn, ← eq_sum_C_mul_X_of_isHomogeneous_one hf, List.length_ofFn] at hsum
    simp only [List.length_ofFn, Finset.card_univ, Fintype.card_fin] at hsz₁ hsz₂
    exact ⟨g₂, p₂, hE₁.trans hE₂, by omega, hsum.mono (by omega)⟩

/-- Add a sum of `≤ M` 3-factor products (each factor already in `p` at depth `≤ D`). -/
private theorem arith_addSumProd3 {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {α : Type*} (L : List α)
    (a b c : α → MvPolynomial (Fin n) K) (D : ℕ)
    (ha : ∀ x ∈ L, HasDepthPoly (arithInterpretationWith K C) 1 p (a x) D)
    (hb : ∀ x ∈ L, HasDepthPoly (arithInterpretationWith K C) 1 p (b x) D)
    (hc : ∀ x ∈ L, HasDepthPoly (arithInterpretationWith K C) 1 p (c x) D) :
    ∃ (g' : ℕ) (q : Program (arithSignature K) n g'),
      ProgExt (arithInterpretationWith K C) 1 p q ∧
      g' ≤ g + 3 * L.length + 1 ∧
      HasDepthPoly (arithInterpretationWith K C) 1 q
        ((L.map fun x => a x * b x * c x).sum) (D + Nat.clog 2 L.length + 3) := by
  obtain ⟨g₁, p₁, hE₁, hsz₁, hprods⟩ :=
    exists_extend_batch p L (fun x => a x * b x * c x) 2 (D + 2) fun x hx _ q hEq => by
      obtain ⟨q₁, hE₁, hm₁⟩ :=
        arith_addBin q .mul (Or.inr rfl) (hEq _ _ (ha x hx)) (hEq _ _ (hb x hx))
      obtain ⟨q₂, hE₂, hm₂⟩ := arith_addBin q₁ .mul (Or.inr rfl) hm₁
        ((hEq.trans hE₁ _ _ (hc x hx)).mono (by omega))
      exact ⟨_, q₂, hE₁.trans hE₂, le_rfl, hm₂⟩
  obtain ⟨g₂, p₂, hE₂, hsz₂, hsum⟩ :=
    arith_balancedSum_tight p₁ (L.map fun x => a x * b x * c x) (D + 2) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hprods x hx
  simp only [List.length_map] at hsz₂ hsum
  exact ⟨g₂, p₂, hE₁.trans hE₂, by omega, hsum.mono (by omega)⟩

/-! #### Unbounded-fan-in `SPCircuit` helpers (`sigmaPiSignature K`, `SigmaPiOp.mulCost`) -/

private theorem sp_addConst {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (a : K) :
    ∃ (q : Program (sigmaPiSignature K) n (g + 1)),
      ProgExt (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p q ∧
      HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost q (C a) 0 :=
  exists_addNullary (I := sigmaPiInterpretationWith K C) (cost := SigmaPiOp.mulCost) p (.const a)
    rfl

private theorem sp_addLinear {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) {m : ℕ} (coeff : Fin m → K)
    (f : Fin m → MvPolynomial (Fin n) K) (D : ℕ)
    (hf : ∀ i, HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p (f i) D) :
    ∃ (q : Program (sigmaPiSignature K) n (g + 1)),
      ProgExt (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p q ∧
      HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost q
        (∑ i : Fin m, C (coeff i) * f i) D := by
  choose ws hws hds using hf
  let line : Line (sigmaPiSignature K) n g := ⟨.add m coeff, ws⟩
  refine ⟨p.gate line, fun _ _ h => h.gate_cast line, ⟨.gate (Fin.last g), ?_, ?_⟩⟩
  · simp only [Program.trace_gate_last, line, sigmaPiInterpretationWith, hws]
  · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    simp only [line, SigmaPiOp.mulCost, add_zero]
    exact Finset.sup_le fun i _ => hds i

private theorem sp_addMul3 {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) {f₁ f₂ f₃ : MvPolynomial (Fin n) K} {D : ℕ}
    (h₁ : HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p f₁ D)
    (h₂ : HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p f₂ D)
    (h₃ : HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p f₃ D) :
    ∃ (q : Program (sigmaPiSignature K) n (g + 1)),
      ProgExt (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p q ∧
      HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost q (f₁ * f₂ * f₃) (D + 1) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := h₁
  obtain ⟨w₂, hw₂, hd₂⟩ := h₂
  obtain ⟨w₃, hw₃, hd₃⟩ := h₃
  let line : Line (sigmaPiSignature K) n g := ⟨.mul 3, ![w₁, w₂, w₃]⟩
  refine ⟨p.gate line, fun _ _ h => h.gate_cast line, ⟨.gate (Fin.last g), ?_, ?_⟩⟩
  · simp only [Program.trace_gate_last, line, sigmaPiInterpretationWith, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hw₁, hw₂, hw₃, mul_assoc]
  · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    refine Nat.add_le_add_right (Finset.sup_le fun i _ => ?_) 1
    fin_cases i <;> assumption

private theorem sp_addDegLeOne {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) {f : MvPolynomial (Fin n) K} {r : ℕ}
    (hf : f.IsHomogeneous r) (hr : r ≤ 1) :
    ∃ (q : Program (sigmaPiSignature K) n (g + 1)),
      ProgExt (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p q ∧
      HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost q f 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · obtain ⟨q, hE, hc⟩ := sp_addConst p (f.coeff 0)
    exact ⟨q, hE, eq_C_of_isHomogeneous_zero hf ▸ hc⟩
  · obtain ⟨q, hE, hl⟩ := sp_addLinear p (fun i : Fin n => f.coeff (Finsupp.single i 1))
      (fun i : Fin n => X i) 0
      (fun i => ⟨.input i, rfl, by simp only [Program.wireDepthsWith_input, le_rfl]⟩)
    exact ⟨q, hE, eq_sum_C_mul_X_of_isHomogeneous_one hf ▸ hl⟩

private theorem sp_addSumProd3 {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) {α : Type*} (L : List α)
    (a b c : α → MvPolynomial (Fin n) K) (D : ℕ)
    (ha : ∀ x ∈ L, HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p (a x) D)
    (hb : ∀ x ∈ L, HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p (b x) D)
    (hc : ∀ x ∈ L, HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p (c x) D) :
    ∃ (g' : ℕ) (q : Program (sigmaPiSignature K) n g'),
      ProgExt (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p q ∧
      g' ≤ g + L.length + 1 ∧
      HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost q
        ((L.map fun x => a x * b x * c x).sum) (D + 1) := by
  obtain ⟨g₁, p₁, hE₁, hsz₁, hprods⟩ :=
    exists_extend_batch p L (fun x => a x * b x * c x) 1 (D + 1) fun x hx _ q hEq => by
      obtain ⟨q₁, hEq₁, hm⟩ := sp_addMul3 q (hEq _ _ (ha x hx)) (hEq _ _ (hb x hx))
        (hEq _ _ (hc x hx))
      exact ⟨_, q₁, hEq₁, le_rfl, hm⟩
  obtain ⟨q, hE₂, hsum⟩ := sp_addLinear p₁ (fun _ : Fin L.length => (1 : K))
    (fun i : Fin L.length => a (L[i]) * b (L[i]) * c (L[i])) (D + 1) fun i =>
      hprods L[i] (List.getElem_mem i.isLt)
  have hsum_eq' : (∑ i : Fin L.length, C (1 : K) * (a L[i] * b L[i] * c L[i])) =
      (L.map fun x => a x * b x * c x).sum := by
    simp only [map_one, one_mul, ← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) (by simp))
  exact ⟨g₁ + 1, q, hE₁.trans hE₂, by omega, hsum_eq' ▸ hsum⟩

/-! ### 5. Unified VSBR two-phase doubling rounds on a `HomogCircuit` -/

/-- Filtered frontier summand lemma for Identity 1: restrict `H.frontier m` to `deg g_k ≤ deg u`. -/
private theorem wirePoly_eq_sum_frontier_le {K : Type u} [CommSemiring K] {n : ℕ}
    (H : HomogCircuit K n) {m : ℕ} (hm : 1 ≤ m) {u : Wire n H.circuit.size} (hdeg : m < H.deg u) :
    H.wirePoly u =
      ∑ k ∈ (H.frontier m).filter (fun k => H.deg (.gate k) ≤ H.deg u),
        H.partialPoly u (.gate k) * H.wirePoly (H.heavyChild k) * H.wirePoly (H.lightChild k) := by
  rw [H.wirePoly_eq_sum_frontier hm hdeg]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_).symm
  simp only [Finset.mem_filter, not_and, not_le] at hnot
  rw [H.partialPoly_eq_zero_of_deg_lt (hnot hk), zero_mul, zero_mul]

/-- Filtered frontier summand lemma for Identity 2: restrict `H.frontier m` to
`H.deg v ≤ H.deg (heavyChild k)` and `H.deg (.gate k) ≤ H.deg u`. -/
private theorem partialPoly_eq_sum_frontier_le {K : Type u} [CommSemiring K] {n : ℕ}
    (H : HomogCircuit K n) {m : ℕ} {u v : Wire n H.circuit.size}
    (hv1 : 1 ≤ H.deg v) (hvm : H.deg v ≤ m) (hdeg : m < H.deg u) :
    H.partialPoly u v =
      ∑ k ∈ (H.frontier m).filter
          (fun k => H.deg (.gate k) ≤ H.deg u ∧ H.deg v ≤ H.deg (H.heavyChild k)),
        H.partialPoly u (.gate k) * H.partialPoly (H.heavyChild k) v *
          H.wirePoly (H.lightChild k) := by
  rw [H.partialPoly_eq_sum_frontier hv1 hvm hdeg]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_).symm
  simp only [Finset.mem_filter, not_and, not_le] at hnot
  by_cases h1 : H.deg (.gate k) ≤ H.deg u
  · rw [H.partialPoly_eq_zero_of_deg_lt (hnot hk h1), mul_zero, zero_mul]
  · rw [H.partialPoly_eq_zero_of_deg_lt (by omega), zero_mul, zero_mul]

/-- Abstract synthesis backend unifying fan-in-two arithmetic circuits and `SPCircuit`s in the
VSBR doubling recursion. -/
private structure VsbrBackend (σ : Signature.{u}) (K : Type u) [CommSemiring K] (n : ℕ) where
  I : Interpretation σ (MvPolynomial (Fin n) K)
  cost : σ.Op → ℕ
  baseGate : ℕ
  baseDepth : ℕ
  stepGate : ℕ → ℕ
  stepDepth : ℕ → ℕ
  stepGate_mono : ∀ {a b}, a ≤ b → stepGate a ≤ stepGate b
  stepDepth_mono : ∀ {a b}, a ≤ b → stepDepth a ≤ stepDepth b
  addDegLeOne : ∀ {g : ℕ} (p : Program σ n g) {f : MvPolynomial (Fin n) K} {r : ℕ},
    f.IsHomogeneous r → r ≤ 1 →
    ∃ (g' : ℕ) (q : Program σ n g'),
      ProgExt I cost p q ∧ g' ≤ g + baseGate ∧ HasDepthPoly I cost q f baseDepth
  addSumProd3 : ∀ {g : ℕ} (p : Program σ n g) {α : Type} (L : List α) {S : ℕ},
    L.length ≤ S → ∀ (a b c : α → MvPolynomial (Fin n) K) (D : ℕ),
    (∀ x ∈ L, HasDepthPoly I cost p (a x) D) →
    (∀ x ∈ L, HasDepthPoly I cost p (b x) D) →
    (∀ x ∈ L, HasDepthPoly I cost p (c x) D) →
    ∃ (g' : ℕ) (q : Program σ n g'),
      ProgExt I cost p q ∧ g' ≤ g + stepGate S ∧
      HasDepthPoly I cost q ((L.map fun x => a x * b x * c x).sum) (D + stepDepth S)

private theorem VsbrBackend.addSumProd3_finset {σ : Signature.{u}} {K : Type u} [CommSemiring K]
    {n g S : ℕ} (B : VsbrBackend σ K n) (p : Program σ n g) (F : Finset (Fin S))
    (a b c : Fin S → MvPolynomial (Fin n) K) (D : ℕ)
    (ha : ∀ k ∈ F, HasDepthPoly B.I B.cost p (a k) D)
    (hb : ∀ k ∈ F, HasDepthPoly B.I B.cost p (b k) D)
    (hc : ∀ k ∈ F, HasDepthPoly B.I B.cost p (c k) D) :
    ∃ (g' : ℕ) (q : Program σ n g'),
      ProgExt B.I B.cost p q ∧ g' ≤ g + B.stepGate S ∧
      HasDepthPoly B.I B.cost q (∑ k ∈ F, a k * b k * c k) (D + B.stepDepth S) := by
  have hFlen : F.toList.length ≤ S :=
    F.length_toList.le.trans ((Finset.card_le_univ F).trans_eq (Fintype.card_fin S))
  obtain ⟨g', q, hE, hsz, hsum⟩ := B.addSumProd3 p F.toList hFlen a b c D
    (fun k hk => ha k (Finset.mem_toList.mp hk))
    (fun k hk => hb k (Finset.mem_toList.mp hk))
    (fun k hk => hc k (Finset.mem_toList.mp hk))
  have heq : (F.toList.map fun k => a k * b k * c k).sum = ∑ k ∈ F, a k * b k * c k := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  exact ⟨g', q, hE, hsz, heq ▸ hsum⟩

private noncomputable def arithBackend (K : Type u) [CommSemiring K] (n : ℕ) :
    VsbrBackend (arithSignature K) K n where
  I := arithInterpretationWith K C
  cost := 1
  baseGate := 3 * n + 2
  baseDepth := Nat.clog 2 n + 3
  stepGate S := 3 * S + 1
  stepDepth S := Nat.clog 2 S + 3
  stepGate_mono := fun h => by omega
  stepDepth_mono := fun h => Nat.add_le_add_right (Nat.clog_mono_right 2 h) 3
  addDegLeOne := fun {_} p {_ _} hf hr => arith_addDegLeOne p hf hr
  addSumProd3 := fun {_} p {_} L {_} hlen a b c D ha hb hc => by
    obtain ⟨g', q, hE, hsz, hsum⟩ := arith_addSumProd3 p L a b c D ha hb hc
    have := Nat.clog_mono_right 2 hlen
    exact ⟨g', q, hE, by omega, hsum.mono (by omega)⟩

private noncomputable def spBackend (K : Type u) [CommSemiring K] (n : ℕ) :
    VsbrBackend (sigmaPiSignature K) K n where
  I := sigmaPiInterpretationWith K C
  cost := SigmaPiOp.mulCost
  baseGate := 1
  baseDepth := 0
  stepGate S := S + 1
  stepDepth _ := 1
  stepGate_mono := fun h => by omega
  stepDepth_mono := fun _ => le_rfl
  addDegLeOne := fun {_} p {_ _} hf hr => by
    obtain ⟨q, hE, hc⟩ := sp_addDegLeOne p hf hr
    exact ⟨_, q, hE, le_rfl, hc⟩
  addSumProd3 := fun {_} p {_} L {_} hlen a b c D ha hb hc => by
    obtain ⟨g', q, hE, hsz, hsum⟩ := sp_addSumProd3 p L a b c D ha hb hc
    exact ⟨g', q, hE, by omega, hsum⟩

/-- Base round (`R = 0`) of VSBR doubling: compute all degree `≤ 1` wire and partial polynomials. -/
private theorem vsbr_homog_base {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n : ℕ}
    (B : VsbrBackend σ K n) (H : HomogCircuit K n) :
    let S := H.circuit.size
    let W := n + S
    ∃ (g : ℕ) (p : Program σ n g),
      g ≤ (W + W * W) * B.baseGate ∧
      (∀ u : Wire n S, H.deg u ≤ 1 → HasDepthPoly B.I B.cost p (H.wirePoly u) B.baseDepth) ∧
      (∀ u v : Wire n S, 1 ≤ H.deg v → H.deg v ≤ H.deg u → H.deg u - H.deg v ≤ 1 →
        HasDepthPoly B.I B.cost p (H.partialPoly u v) B.baseDepth) := by
  intro S W
  let targetsW := Finset.univ.filter fun u : Wire n S => H.deg u ≤ 1
  obtain ⟨g₁, p₁, _, hsz₁, hW₁⟩ :=
    exists_extend_finset (I := B.I) (cost := B.cost) (Program.empty : Program σ n 0)
      targetsW H.wirePoly B.baseGate B.baseDepth fun u hu _ q _ =>
        B.addDegLeOne q (H.isHomogeneous_wirePoly u) (Finset.mem_filter.mp hu).2
  let targetsP := Finset.univ.filter fun uv : Wire n S × Wire n S =>
    1 ≤ H.deg uv.2 ∧ H.deg uv.2 ≤ H.deg uv.1 ∧ H.deg uv.1 - H.deg uv.2 ≤ 1
  obtain ⟨g₂, p₂, hE₂, hsz₂, hP₂⟩ :=
    exists_extend_finset (I := B.I) (cost := B.cost) p₁ targetsP
      (fun uv => H.partialPoly uv.1 uv.2) B.baseGate B.baseDepth fun uv huv _ q _ => by
        obtain ⟨_, hvu, hdiff⟩ := (Finset.mem_filter.mp huv).2
        exact B.addDegLeOne q (H.isHomogeneous_partialPoly hvu) hdiff
  have htw : targetsW.card ≤ W := (Finset.card_le_univ _).trans_eq Wire.card
  have htp : targetsP.card ≤ W * W :=
    (Finset.card_le_univ _).trans (by simp only [Fintype.card_prod, Wire.card, W, S, le_rfl])
  refine ⟨g₂, p₂, ?_,
    fun u hu => hE₂ _ _ (hW₁ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)),
    fun u v hv1 hvu hdiff =>
      hP₂ (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hvu, hdiff⟩)⟩
  have := Nat.mul_le_mul_right B.baseGate htw
  have := Nat.mul_le_mul_right B.baseGate htp
  linarith

/-- Phase 1 of VSBR doubling round `r`: lift `wirePoly` from degree `≤ 2 ^ r` to `≤ 2 ^ (r + 1)`. -/
private theorem vsbr_homog_phase1 {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g₀ : ℕ}
    (B : VsbrBackend σ K n) (H : HomogCircuit K n) (r Dr : ℕ)
    (p₀ : Program σ n g₀)
    (hW₀ : ∀ u : Wire n H.circuit.size, H.deg u ≤ 2 ^ r →
      HasDepthPoly B.I B.cost p₀ (H.wirePoly u) Dr)
    (hP₀ : ∀ u v : Wire n H.circuit.size, 1 ≤ H.deg v → H.deg v ≤ H.deg u →
      H.deg u - H.deg v ≤ 2 ^ r → HasDepthPoly B.I B.cost p₀ (H.partialPoly u v) Dr) :
    let S := H.circuit.size
    let W := n + S
    ∃ (g₁ : ℕ) (p₁ : Program σ n g₁),
      ProgExt B.I B.cost p₀ p₁ ∧ g₁ ≤ g₀ + W * B.stepGate S ∧
      ∀ u : Wire n S, H.deg u ≤ 2 ^ (r + 1) →
        HasDepthPoly B.I B.cost p₁ (H.wirePoly u) (Dr + B.stepDepth S) := by
  intro S W
  let targetsW := Finset.univ.filter fun u : Wire n S => 2 ^ r < H.deg u ∧ H.deg u ≤ 2 ^ (r + 1)
  obtain ⟨g₁, p₁, hE₁, hsz₁, hW₁⟩ :=
    exists_extend_finset p₀ targetsW H.wirePoly (B.stepGate S) (Dr + B.stepDepth S)
      fun u hu _ q hEq => by
        obtain ⟨hgt, hle⟩ := (Finset.mem_filter.mp hu).2
        let F := (H.frontier (2 ^ r)).filter fun k => H.deg (.gate k) ≤ H.deg u
        obtain ⟨g', q', hEq', hsz', hsum⟩ := B.addSumProd3_finset q F
          (fun k => H.partialPoly u (.gate k)) (fun k => H.wirePoly (H.heavyChild k))
          (fun k => H.wirePoly (H.lightChild k)) Dr
          (fun k hk => by
            rw [Finset.mem_filter, H.mem_frontier_iff] at hk
            have := Nat.one_le_two_pow (n := r)
            rw [pow_succ] at hle
            exact hEq _ _ (hP₀ u (.gate k) (by omega) hk.2 (by omega)))
          (fun k hk =>
            hEq _ _ (hW₀ _ ((H.mem_frontier_iff _ _).mp (Finset.mem_filter.mp hk).1).2.2))
          (fun k hk => by
            obtain ⟨hkmul, _, hhk⟩ := (H.mem_frontier_iff _ _).mp (Finset.mem_filter.mp hk).1
            exact hEq _ _ (hW₀ _ ((H.deg_lightChild_le_heavyChild hkmul).trans hhk)))
        exact ⟨g', q', hEq', hsz', wirePoly_eq_sum_frontier_le H Nat.one_le_two_pow hgt ▸ hsum⟩
  have htw : targetsW.card ≤ W := (Finset.card_le_univ _).trans_eq Wire.card
  refine ⟨g₁, p₁, hE₁, hsz₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ htw) g₀),
    fun u hu => ?_⟩
  by_cases hle : H.deg u ≤ 2 ^ r
  · exact (hE₁ _ _ (hW₀ u hle)).mono (Nat.le_add_right _ _)
  · exact hW₁ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hu⟩)

/-- Phase 2 of VSBR doubling round `r`: lift `partialPoly` from gap `≤ 2 ^ r` to `≤ 2 ^ (r + 1)`. -/
private theorem vsbr_homog_phase2 {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g₁ : ℕ}
    (B : VsbrBackend σ K n) (H : HomogCircuit K n) (r D₁ : ℕ)
    (p₁ : Program σ n g₁)
    (hW₁ : ∀ u : Wire n H.circuit.size, H.deg u ≤ 2 ^ (r + 1) →
      HasDepthPoly B.I B.cost p₁ (H.wirePoly u) D₁)
    (hP₁ : ∀ u v : Wire n H.circuit.size, 1 ≤ H.deg v → H.deg v ≤ H.deg u →
      H.deg u - H.deg v ≤ 2 ^ r → HasDepthPoly B.I B.cost p₁ (H.partialPoly u v) D₁) :
    let S := H.circuit.size
    let W := n + S
    ∃ (g₂ : ℕ) (p₂ : Program σ n g₂),
      ProgExt B.I B.cost p₁ p₂ ∧ g₂ ≤ g₁ + (W * W) * B.stepGate S ∧
      ∀ u v : Wire n S, 1 ≤ H.deg v → H.deg v ≤ H.deg u → H.deg u - H.deg v ≤ 2 ^ (r + 1) →
        HasDepthPoly B.I B.cost p₂ (H.partialPoly u v) (D₁ + B.stepDepth S) := by
  intro S W
  let targetsP := Finset.univ.filter fun uv : Wire n S × Wire n S =>
    1 ≤ H.deg uv.2 ∧ H.deg uv.2 ≤ H.deg uv.1 ∧
      2 ^ r < H.deg uv.1 - H.deg uv.2 ∧ H.deg uv.1 - H.deg uv.2 ≤ 2 ^ (r + 1)
  obtain ⟨g₂, p₂, hE₂, hsz₂, hP₂⟩ :=
    exists_extend_finset p₁ targetsP (fun uv => H.partialPoly uv.1 uv.2)
      (B.stepGate S) (D₁ + B.stepDepth S) fun uv huv _ q hEq => by
        obtain ⟨hv1, hvu, hgt, hle⟩ := (Finset.mem_filter.mp huv).2
        let m := H.deg uv.2 + 2 ^ r
        let F := (H.frontier m).filter fun k =>
          H.deg (.gate k) ≤ H.deg uv.1 ∧ H.deg uv.2 ≤ H.deg (H.heavyChild k)
        obtain ⟨g', q', hEq', hsz', hsum⟩ := B.addSumProd3_finset q F
          (fun k => H.partialPoly uv.1 (.gate k)) (fun k => H.partialPoly (H.heavyChild k) uv.2)
          (fun k => H.wirePoly (H.lightChild k)) D₁
          (fun k hk => by
            rw [Finset.mem_filter, H.mem_frontier_iff] at hk
            rw [pow_succ] at hle
            exact hEq _ _ (hP₁ uv.1 (.gate k) (by omega) hk.2.1 (by dsimp only [m] at hk; omega)))
          (fun k hk => by
            rw [Finset.mem_filter, H.mem_frontier_iff] at hk
            exact hEq _ _ (hP₁ (H.heavyChild k) uv.2 hv1 hk.2.2 (by dsimp only [m] at hk; omega)))
          (fun k hk => by
            rw [Finset.mem_filter, H.mem_frontier_iff] at hk
            have := H.deg_heavyChild_add_lightChild hk.1.1
            exact hEq _ _ (hW₁ (H.lightChild k) (by omega)))
        exact ⟨g', q', hEq', hsz',
          partialPoly_eq_sum_frontier_le H (m := m) (u := uv.1) hv1 (by omega) (by omega) ▸ hsum⟩
  have htp : targetsP.card ≤ W * W :=
    (Finset.card_le_univ _).trans (by simp only [Fintype.card_prod, Wire.card, W, S, le_rfl])
  refine ⟨g₂, p₂, hE₂, hsz₂.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ htp) g₁),
    fun u v hv1 hvu hdiff => ?_⟩
  by_cases hle : H.deg u - H.deg v ≤ 2 ^ r
  · exact (hE₂ _ _ (hP₁ u v hv1 hvu hle)).mono (Nat.le_add_right _ _)
  · exact hP₂ (u, v)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hvu, by dsimp only; omega, hdiff⟩)

/-- Core VSBR doubling recursion for any synthesis backend `B` on a `HomogCircuit H`. -/
private theorem vsbr_homog {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n : ℕ}
    (B : VsbrBackend σ K n) (H : HomogCircuit K n) (R : ℕ) :
    let S := H.circuit.size
    let W := n + S
    ∃ (g : ℕ) (p : Program σ n g),
      g ≤ (W + W * W) * B.baseGate + R * (W + W * W) * B.stepGate S ∧
      (∀ u : Wire n S, H.deg u ≤ 2 ^ R →
        HasDepthPoly B.I B.cost p (H.wirePoly u) (B.baseDepth + 2 * R * B.stepDepth S)) ∧
      (∀ u v : Wire n S, 1 ≤ H.deg v → H.deg v ≤ H.deg u → H.deg u - H.deg v ≤ 2 ^ R →
        HasDepthPoly B.I B.cost p (H.partialPoly u v) (B.baseDepth + 2 * R * B.stepDepth S)) := by
  intro S W
  induction R with
  | zero =>
    obtain ⟨g, p, hsz, hW, hP⟩ := vsbr_homog_base B H
    exact ⟨g, p, by simpa using hsz,
      fun u hu => by simpa using hW u (by simpa using hu),
      fun u v hv1 hvu hdiff => by simpa using hP u v hv1 hvu (by simpa using hdiff)⟩
  | succ r ih =>
    obtain ⟨g₀, p₀, hsz₀, hW₀, hP₀⟩ := ih
    let Dr := B.baseDepth + 2 * r * B.stepDepth S
    obtain ⟨g₁, p₁, hE₁, hsz₁, hW₁⟩ := vsbr_homog_phase1 B H r Dr p₀ hW₀ hP₀
    obtain ⟨g₂, p₂, hE₂, hsz₂, hP₂⟩ := vsbr_homog_phase2 B H r (Dr + B.stepDepth S) p₁ hW₁
      fun u v hv1 hvu hdiff => (hE₁ _ _ (hP₀ u v hv1 hvu hdiff)).mono (Nat.le_add_right _ _)
    have hD_eq : Dr + B.stepDepth S + B.stepDepth S =
        B.baseDepth + 2 * (r + 1) * B.stepDepth S := by
      dsimp only [Dr]
      ring
    refine ⟨g₂, p₂, ?_,
      fun u hu => (hE₂ _ _ (hW₁ u hu)).mono (by dsimp only [Dr, S] at hD_eq ⊢; omega),
      fun u v hv1 hvu hdiff => hD_eq ▸ hP₂ u v hv1 hvu hdiff⟩
    have : (r + 1) * (W + W * W) * B.stepGate S =
        r * (W + W * W) * B.stepGate S + W * B.stepGate S + W * W * B.stepGate S := by ring
    dsimp only [W, S] at hsz₀ hsz₁ hsz₂ this ⊢
    omega

/-- Combine VSBR doubling over all `d + 1` homogeneous components of `c.polynomial 0` in one
program over backend `B`. -/
private theorem vsbr_homog_components {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n : ℕ}
    (B : VsbrBackend σ K n) (c : Circuit (arithSignature K) n 1) (d : ℕ) :
    let S := (d + 1) ^ 2 * (c.size + 1)
    let W := n + S
    let R := Nat.log 2 (d + 1) + 1
    let Gcomp := (W + W * W) * B.baseGate + R * (W + W * W) * B.stepGate S
    let Dcomp := B.baseDepth + 2 * R * B.stepDepth S
    ∃ (g : ℕ) (p : Program σ n g),
      g ≤ (d + 1) * Gcomp ∧
      ∀ k ≤ d, HasDepthPoly B.I B.cost p ((c.polynomial 0).homogeneousComponent k) Dcomp := by
  intro S W R Gcomp Dcomp
  have hd_le_pow : d ≤ 2 ^ R := by nat_log
  obtain ⟨g₁, p₁, _, hsz₁, hAll⟩ :=
    exists_extend_finset (I := B.I) (cost := B.cost) (Program.empty : Program σ n 0)
      (Finset.range (d + 1)) (fun k => (c.polynomial 0).homogeneousComponent k) Gcomp Dcomp
      fun k hk _ q _ => by
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        obtain ⟨H, hH_poly, hH_deg, hH_sz_k⟩ := exists_homogCircuit_component c k
        have hH_sz : H.circuit.size ≤ S :=
          hH_sz_k.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))
        obtain ⟨gk, pk, hszk, hWk, -⟩ := vsbr_homog B H R
        have hWout := hWk (H.circuit.outputs 0) (hH_deg ▸ hkd.trans hd_le_pow)
        rw [H.wirePoly_output, hH_poly] at hWout
        obtain ⟨hEL, hER⟩ := progExt_append (I := B.I) (cost := B.cost) q pk
        refine ⟨_, q.append Wire.input pk, hEL, Nat.add_le_add_left (hszk.trans ?_) _,
          hER _ _ (hWout.mono
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ (B.stepDepth_mono hH_sz)) _))⟩
        dsimp only [Gcomp, W]
        have := B.stepGate_mono hH_sz
        gcongr
  rw [Finset.card_range, zero_add] at hsz₁
  exact ⟨g₁, p₁, hsz₁, fun k hk => hAll k (Finset.mem_range.mpr (by omega))⟩

/-! ### 6. Main theorems -/

/-- **VSBR fan-in-two depth reduction** [ValiantSkyumBerkowitzRackoff1983]: any arithmetic circuit
`c` over a commutative semiring `K` in `n` variables of size `s` computing a polynomial of total
degree at most `d` has an equivalent fan-in-two circuit of depth
`O(log(d + 2) · log(s + n + d + 2))` and size `poly(s, n, d)`. -/
theorem exists_lowDepth_circuit_of_totalDegree_le {K : Type u} [CommSemiring K] {n : ℕ}
    (c : Circuit (arithSignature K) n 1) {d : ℕ} (hd : (c.polynomial 0).totalDegree ≤ d) :
    let S := (d + 1) ^ 2 * (c.size + 1)
    let W := n + S
    let R := Nat.log 2 (d + 1) + 1
    ∃ c' : Circuit (arithSignature K) n 1,
      c'.polynomial 0 = c.polynomial 0 ∧
      c'.depth ≤ (2 * R + 2) * (Nat.clog 2 (S + n + d + 2) + 3) ∧
      c'.size ≤ (d + 1) * ((W + W * W) * (3 * n + 2) + R * (W + W * W) * (3 * S + 1)) + d + 2 := by
  intro S W R
  obtain ⟨g₁, p₁, hsz₁, hAll⟩ := vsbr_homog_components (arithBackend K n) c d
  let Dcomp := (Nat.clog 2 n + 3) + 2 * R * (Nat.clog 2 S + 3)
  let L := (List.range (d + 1)).map fun k => (c.polynomial 0).homogeneousComponent k
  obtain ⟨g₂, p₂, _, hsz₂, hsum⟩ := arith_balancedSum_tight p₁ L Dcomp fun f hf => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    exact hAll k (Nat.lt_succ_iff.mp (List.mem_range.mp hk))
  rw [List.sum_map_range_eq_sum_range, sum_homogeneousComponent_of_totalDegree_le hd] at hsum
  obtain ⟨wOut, hwOut, hdOut⟩ := hsum
  simp only [L, List.length_map, List.length_range] at hdOut hsz₂
  refine ⟨⟨p₂, fun _ => wOut⟩, hwOut, ?_, by dsimp only [arithBackend, S, W, R] at hsz₁ ⊢; omega⟩
  rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro _
  have := Nat.clog_mono_right 2 (show n ≤ S + n + d + 2 by omega)
  have := Nat.clog_mono_right 2 (show S ≤ S + n + d + 2 by omega)
  have := Nat.clog_mono_right 2 (show d + 1 ≤ S + n + d + 2 by omega)
  exact hdOut.trans (by dsimp only [Dcomp]; nlinarith)

/-- **VSBR `O(log d)` product-depth reduction for `SPCircuit`** [ValiantSkyumBerkowitzRackoff1983]:
any arithmetic circuit `c` over `K` in `n` variables of size `s` computing a polynomial of total
degree at most `d` has an equivalent `SPCircuit` of product-depth at most
`2 * (Nat.log 2 (d + 1) + 1)` and polynomial size in `(s, n, d)`. -/
theorem exists_logProductDepth_SPCircuit_of_totalDegree_le {K : Type u} [CommSemiring K] {n : ℕ}
    (c : Circuit (arithSignature K) n 1) {d : ℕ} (hd : (c.polynomial 0).totalDegree ≤ d) :
    let S := (d + 1) ^ 2 * (c.size + 1)
    let W := n + S
    let R := Nat.log 2 (d + 1) + 1
    ∃ C' : SPCircuit K n,
      C'.polynomial = c.polynomial 0 ∧
      C'.productDepth ≤ 2 * R ∧
      C'.size ≤ (d + 1) * ((W + W * W) + R * (W + W * W) * (S + 1)) + 1 := by
  intro S W R
  obtain ⟨g₁, p₁, hsz₁, hAll⟩ := vsbr_homog_components (spBackend K n) c d
  obtain ⟨p₂, _, wOut, hwOut, hdOut⟩ := sp_addLinear p₁ (fun _ : Fin (d + 1) => (1 : K))
    (fun k : Fin (d + 1) => (c.polynomial 0).homogeneousComponent k.val) (2 * R)
    fun k => by simpa only [spBackend, zero_add, mul_one] using hAll k.val (by omega)
  have hsum_eq : (∑ k : Fin (d + 1), C (1 : K) * (c.polynomial 0).homogeneousComponent k.val) =
      c.polynomial 0 := by
    simp only [map_one, one_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k => (c.polynomial 0).homogeneousComponent k),
      sum_homogeneousComponent_of_totalDegree_le hd]
  refine ⟨⟨p₂, fun _ => wOut⟩, hsum_eq ▸ hwOut,
    by simpa only [SPCircuit.productDepth, Circuit.depthWith_le_iff] using fun _ => hdOut, ?_⟩
  dsimp only [spBackend, S, W, R] at hsz₁ ⊢
  simp only [mul_one] at hsz₁
  omega

/-- Helper: `(2 * (log(d + 1) + 1) + 2) * (clog(M n) + 3) ≤ C * log^2(n + 2) + C` when
`d n + 1 ≤ M n` and `M` is polynomially bounded. -/
private theorem exists_logSqDepth_bound {d M : ℕ → ℕ} (hM : PolynomiallyBounded M)
    (hdM : ∀ n, d n + 1 ≤ M n) :
    ∃ C : ℕ, ∀ n,
      (2 * (Nat.log 2 (d n + 1) + 1) + 2) * (Nat.clog 2 (M n) + 3) ≤
        C * (Nat.log 2 (n + 2)) ^ 2 + C := by
  obtain ⟨A, B, hAB⟩ := polynomiallyBounded_iff_le.mp hM
  let K := 2 * (B + 1) + 1 + (2 * (A + B + 6) + 4)
  refine ⟨K ^ 2, fun n => ?_⟩
  have hL : Nat.clog 2 (M n) ≤ (B + 1) * Nat.log 2 (n + 2) + (A + B + 3) := by
    have := hAB n
    have : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := by nat_log
    have : B * (Nat.log 2 (n + 2) + 1) = B * Nat.log 2 (n + 2) + B := by ring
    have : (B + 1) * Nat.log 2 (n + 2) = B * Nat.log 2 (n + 2) + Nat.log 2 (n + 2) := by ring
    nat_log
  have hlog1 : Nat.log 2 (d n + 1) ≤ Nat.clog 2 (M n) := by
    have := hdM n
    nat_log
  have hlog_ge1 : 1 ≤ Nat.log 2 (n + 2) := by nat_log
  have h1 : 2 * (Nat.log 2 (d n + 1) + 1) + 2 ≤ K * Nat.log 2 (n + 2) := by
    dsimp only [K]
    nlinarith
  have h2 : Nat.clog 2 (M n) + 3 ≤ K * Nat.log 2 (n + 2) := by
    dsimp only [K]
    nlinarith
  have := Nat.mul_le_mul h1 h2
  nlinarith

/-- Helper: VSBR fan-in-two size bound is polynomially bounded when `vars`, `deg`, and `sz` are. -/
private theorem polynomiallyBounded_vsbr_size {vars deg sz : ℕ → ℕ}
    (hvars : PolynomiallyBounded vars) (hdeg : PolynomiallyBounded deg)
    (hsz : PolynomiallyBounded sz) :
    PolynomiallyBounded fun n =>
      let S := (deg n + 1) ^ 2 * (sz n + 1)
      let W := vars n + S
      let R := Nat.log 2 (deg n + 1) + 1
      (deg n + 1) * ((W + W * W) * (3 * vars n + 2) + R * (W + W * W) * (3 * S + 1)) +
        deg n + 2 := by
  have hS := ((hdeg.add (.const 1)).pow 2).mul (hsz.add (.const 1))
  have hW := hvars.add hS
  have hR := ((hdeg.add (.const 1)).log 2).add (.const 1)
  have hWW := hW.add (hW.mul hW)
  exact (((hdeg.add (.const 1)).mul
    ((hWW.mul (((PolynomiallyBounded.const 3).mul hvars).add (.const 2))).add
      ((hR.mul hWW).mul (((PolynomiallyBounded.const 3).mul hS).add (.const 1))))).add hdeg).add
    (.const 2)

/-- **`VP` equals `O(log^2 n)`-depth polynomial-size arithmetic circuits**
[ValiantSkyumBerkowitzRackoff1983]. -/
theorem mem_VP_iff_exists_logSqDepth {K : Type u} [CommSemiring K] (f : PolynomialFamily K) :
    f ∈ VP K ↔
      f.IsPFamily ∧
      ∃ c : ∀ n, Circuit (arithSignature K) (f.vars n) 1,
        PolynomiallyBounded (fun n => (c n).size) ∧
        (∃ C : ℕ, ∀ n, (c n).depth ≤ C * (Nat.log 2 (n + 2)) ^ 2 + C) ∧
        ∀ n, (c n).polynomial 0 = f.poly n := by
  refine ⟨fun ⟨⟨hvars, hdeg⟩, c, hc_sz, hc_poly⟩ => ?_,
    fun ⟨hpf, c, hc_sz, _, hc_poly⟩ => ⟨hpf, c, hc_sz, hc_poly⟩⟩
  choose c' hc'_poly hc'_depth hc'_size using fun n =>
    exists_lowDepth_circuit_of_totalDegree_le (c n) (le_of_eq (congrArg totalDegree (hc_poly n)))
  have hM := (((((hdeg.add (.const 1)).pow 2).mul (hc_sz.add (.const 1))).add hvars).add hdeg).add
    (.const 2)
  obtain ⟨C, hC⟩ :=
    exists_logSqDepth_bound (d := fun n => (f.poly n).totalDegree) hM (fun _ => by omega)
  exact ⟨⟨hvars, hdeg⟩, c', (polynomiallyBounded_vsbr_size hvars hdeg hc_sz).mono_of_le hc'_size,
    ⟨C, fun n => (hc'_depth n).trans (hC n)⟩, fun n => (hc'_poly n).trans (hc_poly n)⟩

end Cslib.Circuits.Arithmetic.DepthReduction
