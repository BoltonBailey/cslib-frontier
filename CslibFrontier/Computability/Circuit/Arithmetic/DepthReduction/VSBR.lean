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
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.Nat.Log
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

private theorem homogeneousComponent_C {K : Type u} [CommSemiring K] {n : ℕ}
    (a : K) (k : ℕ) :
    (C a : MvPolynomial (Fin n) K).homogeneousComponent k = if k = 0 then C a else 0 := by
  have h := homogeneousComponent_of_mem (isHomogeneous_C (Fin n) a) (m := k)
  simpa only [eq_comm] using h

private theorem homogeneousComponent_X {K : Type u} [CommSemiring K] {n : ℕ}
    (i : Fin n) (k : ℕ) :
    (X i : MvPolynomial (Fin n) K).homogeneousComponent k = if k = 1 then X i else 0 := by
  have h := homogeneousComponent_of_mem (isHomogeneous_X K i) (m := k)
  simpa only [eq_comm] using h

private theorem homogeneousComponent_mul_range {K : Type u} [CommSemiring K] {n : ℕ}
    (p q : MvPolynomial (Fin n) K) (k : ℕ) :
    (p * q).homogeneousComponent k =
      ∑ j ∈ Finset.range (k + 1), p.homogeneousComponent j * q.homogeneousComponent (k - j) := by
  rw [homogeneousComponent_mul_eq_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => p.homogeneousComponent a * q.homogeneousComponent b)]

private theorem sum_homogeneousComponent_of_totalDegree_le {K : Type u} [CommSemiring K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} {d : ℕ} (hd : p.totalDegree ≤ d) :
    ∑ k ∈ Finset.range (d + 1), p.homogeneousComponent k = p := by
  conv_rhs => rw [← p.sum_homogeneousComponent]
  symm
  refine Finset.sum_subset (f := fun k => p.homogeneousComponent k)
    (Finset.range_mono (by omega : p.totalDegree + 1 ≤ d + 1)) fun k _ hnot => ?_
  have hgt : p.totalDegree < k := by
    simp only [Finset.mem_range, not_lt] at hnot
    omega
  exact homogeneousComponent_eq_zero k p hgt

private theorem eq_C_of_isHomogeneous_zero {K : Type u} [CommSemiring K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous 0) :
    p = C (p.coeff 0) := by
  rw [← homogeneousComponent_zero, homogeneousComponent_of_mem hp]
  simp only [↓reduceIte]

private theorem exists_eq_single_of_degree_eq_one {n : ℕ} {e : Fin n →₀ ℕ} (hd : e.degree = 1) :
    ∃ i : Fin n, e = Finsupp.single i 1 := by
  have hne : e.support.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h0 : e = 0 := Finsupp.support_eq_empty.mp hem
    subst h0
    simp only [map_zero] at hd
    omega
  obtain ⟨i, hi⟩ := hne
  refine ⟨i, ?_⟩
  have hpos : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hsum_eq : ∑ j ∈ e.support, e j = 1 := hd
  have hle : e i ≤ 1 := by
    have := Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _) hi
    omega
  have hei : e i = 1 := by omega
  ext j
  by_cases hji : j = i
  · subst hji
    simp only [Finsupp.single_eq_same, hei]
  · simp only [Finsupp.single_eq_of_ne hji]
    by_contra hne0
    have hjmem : j ∈ e.support := Finsupp.mem_support_iff.mpr hne0
    have hsub : ({i, j} : Finset (Fin n)) ⊆ e.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum2 := Finset.sum_le_sum_of_subset (f := fun x => e x) hsub
    rw [Finset.sum_pair (Ne.symm hji)] at hsum2
    have hjpos : 0 < e j := Nat.pos_of_ne_zero hne0
    omega

private theorem eq_sum_C_mul_X_of_isHomogeneous_one {K : Type u} [CommSemiring K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous 1) :
    p = ∑ i : Fin n, C (p.coeff (Finsupp.single i 1)) * X i := by
  ext e
  rw [coeff_sum]
  by_cases hd : e.degree = 1
  · obtain ⟨i, rfl⟩ := exists_eq_single_of_degree_eq_one hd
    rw [Finset.sum_eq_single i]
    · simp only [coeff_C_mul, coeff_X, ↓reduceIte, mul_one]
    · intro j _ hji
      simp only [coeff_C_mul, coeff_X]
      have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := by
        intro h
        have := congrArg (fun f => f j) h
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji] at this
        omega
      simp only [Ne.symm hne, ↓reduceIte, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ i)).elim
  · rw [hp.coeff_eq_zero hd]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [coeff_C_mul, coeff_X]
    split_ifs with h
    · exfalso
      subst h
      exact hd (by simp only [Finsupp.degree_single])
    · simp only [mul_zero]

private theorem sum_finset_eq_list_map_sum {α : Type*} {M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → M) :
    ∑ x ∈ s, f x = (s.toList.map f).sum := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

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
    (fun i => ?_) (fun k ih => ?_) w
  · rw [H.wirePoly_input, H.deg_input]
    exact isHomogeneous_X K i
  · rw [H.wirePoly_gate]
    have hdg := H.deg_gate k
    cases hline : H.circuit.program.lines k with
    | mk op ws =>
      rw [hline] at hdg ih
      dsimp only [LineDegOk] at hdg
      cases op with
      | const a =>
        simp only [arithInterpretationWith_const]
        rcases hdg with rfl | h0
        · simp only [map_zero]
          exact isHomogeneous_zero (Fin n) K _
        · rw [h0]
          exact isHomogeneous_C (Fin n) a
      | add =>
        simp only [arithInterpretationWith_add]
        have h0 := ih 0
        have h1 := ih 1
        rw [hdg.1] at h0
        rw [hdg.2] at h1
        exact h0.add h1
      | mul =>
        simp only [arithInterpretationWith_mul]
        rw [← hdg]
        exact (ih 0).mul (ih 1)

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
    dsimp only [LineDegOk] at hd ⊢
    cases op with
    | const _ => exact hd
    | add => simpa only [Line.mapWires, Function.comp_apply, hf] using hd
    | mul => simpa only [Line.mapWires, Function.comp_apply, hf] using hd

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
    (P.addGate line d hd).HasComp r p := by
  obtain ⟨w, hw, hdeg⟩ := h
  refine ⟨w.castSucc, ?_, ?_⟩
  · dsimp only [HomogProg.addGate]
    rw [Program.trace_gate_castSucc]
    exact hw
  · rw [P.deg_addGate_castSucc, hdeg]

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

private theorem HomogProg.exists_addConst {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) (a : K) (r : ℕ) (hr : a = 0 ∨ r = 0) :
    ∃ Q : HomogProg K n, P.Extends Q ∧ Q.size = P.size + 1 ∧ Q.HasComp r (C a) := by
  let line : Line (arithSignature K) n P.size := ⟨.const a, Fin.elim0⟩
  refine ⟨P.addGate line r hr, fun _ _ h => h.addGate line r hr, rfl,
    ⟨.gate (Fin.last P.size), ?_, P.deg_addGate_last line r hr⟩⟩
  simp only [HomogProg.addGate, Program.trace_gate_last, line, arithInterpretationWith_const]

private theorem HomogProg.exists_addBinAdd {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) {r : ℕ} {p q : MvPolynomial (Fin n) K}
    (hp : P.HasComp r p) (hq : P.HasComp r q) :
    ∃ Q : HomogProg K n, P.Extends Q ∧ Q.size = P.size + 1 ∧ Q.HasComp r (p + q) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := hp
  obtain ⟨w₂, hw₂, hd₂⟩ := hq
  let line : Line (arithSignature K) n P.size := ⟨.add, ![w₁, w₂]⟩
  have hline : P.deg (line.wires 0) = r ∧ P.deg (line.wires 1) = r := ⟨hd₁, hd₂⟩
  refine ⟨P.addGate line r hline, fun _ _ h => h.addGate line r hline, rfl,
    ⟨.gate (Fin.last P.size), ?_, P.deg_addGate_last line r hline⟩⟩
  simp only [HomogProg.addGate, Program.trace_gate_last, line,
    arithInterpretationWith_add, Matrix.cons_val_zero, Matrix.cons_val_one, hw₁, hw₂]

private theorem HomogProg.exists_addBinMul {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) {r₁ r₂ : ℕ} {p q : MvPolynomial (Fin n) K}
    (hp : P.HasComp r₁ p) (hq : P.HasComp r₂ q) :
    ∃ Q : HomogProg K n, P.Extends Q ∧ Q.size = P.size + 1 ∧ Q.HasComp (r₁ + r₂) (p * q) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := hp
  obtain ⟨w₂, hw₂, hd₂⟩ := hq
  let line : Line (arithSignature K) n P.size := ⟨.mul, ![w₁, w₂]⟩
  have hline : P.deg (line.wires 0) + P.deg (line.wires 1) = r₁ + r₂ := by
    dsimp only [line, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hd₁, hd₂]
  refine ⟨P.addGate line (r₁ + r₂) hline, fun _ _ h => h.addGate line (r₁ + r₂) hline, rfl,
    ⟨.gate (Fin.last P.size), ?_, P.deg_addGate_last line (r₁ + r₂) hline⟩⟩
  simp only [HomogProg.addGate, Program.trace_gate_last, line,
    arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hw₁, hw₂]

private theorem HomogProg.exists_sumList_ne_nil {K : Type u} [CommSemiring K] {n : ℕ}
    (P : HomogProg K n) (r : ℕ) (L : List (MvPolynomial (Fin n) K)) (hne : L ≠ [])
    (hL : ∀ p ∈ L, P.HasComp r p) :
    ∃ Q : HomogProg K n, P.Extends Q ∧ Q.size ≤ P.size + L.length - 1 ∧ Q.HasComp r L.sum := by
  induction L generalizing P with
  | nil => exact (hne rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil =>
      refine ⟨P, HomogProg.Extends.refl P, by simp only [List.length_singleton]; omega, ?_⟩
      simpa only [List.sum_cons, List.sum_nil, add_zero] using
        hL a (by simp only [List.mem_cons, true_or])
    | cons b tl' =>
      obtain ⟨Q₁, hE₁, hsz₁, hsum₁⟩ :=
        ih P (List.cons_ne_nil b tl') (fun p hp => hL p (List.mem_cons_of_mem a hp))
      have ha₁ : Q₁.HasComp r a := hE₁ r a (hL a (by simp only [List.mem_cons, true_or]))
      obtain ⟨Q₂, hE₂, hsz₂, hsum₂⟩ := Q₁.exists_addBinAdd ha₁ hsum₁
      refine ⟨Q₂, hE₁.trans hE₂, ?_, ?_⟩
      · simp only [List.length_cons] at hsz₁ ⊢
        omega
      · simpa only [List.sum_cons] using hsum₂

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
    | zero => exact ⟨P, HomogProg.Extends.refl P, by omega, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨Q₁, hE₁, hsz₁, hprev⟩ := ih (by omega)
      have h1 : Q₁.HasComp m (p.homogeneousComponent m) := hE₁ _ _ (hp m (by omega))
      have h2 : Q₁.HasComp (k - m) (q.homogeneousComponent (k - m)) :=
        hE₁ _ _ (hq (k - m) (by omega))
      obtain ⟨Q₂, hE₂, hsz₂, hmul⟩ := Q₁.exists_addBinMul h1 h2
      have hkm : m + (k - m) = k := by omega
      rw [hkm] at hmul
      refine ⟨Q₂, hE₁.trans hE₂, by omega, fun j hj => ?_⟩
      by_cases hjm : j = m
      · subst hjm
        exact hmul
      · exact hE₂ _ _ (hprev j (by omega))
  obtain ⟨Q₁, hE₁, hsz₁, hterms⟩ := hprods (k + 1) le_rfl
  let L : List (MvPolynomial (Fin n) K) :=
    (List.range (k + 1)).map fun j => p.homogeneousComponent j * q.homogeneousComponent (k - j)
  have hlen : L.length = k + 1 := by simp only [L, List.length_map, List.length_range]
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL : ∀ x ∈ L, Q₁.HasComp k x := by
    intro x hx
    simp only [L, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact hterms j hj
  obtain ⟨Q₂, hE₂, hsz₂, hsum⟩ := Q₁.exists_sumList_ne_nil k L hne hL
  have hsum_eq : L.sum = (p * q).homogeneousComponent k := by
    rw [homogeneousComponent_mul_range]
    exact List.sum_map_range_eq_sum_range (k + 1) _
  rw [hsum_eq] at hsum
  exact ⟨Q₂, hE₁.trans hE₂, by omega, hsum⟩

private theorem HomogProg.exists_zeros {K : Type u} [CommSemiring K] {n : ℕ} (m : ℕ) :
    ∃ P : HomogProg K n, P.size ≤ m ∧ ∀ r < m, P.HasComp r (0 : MvPolynomial (Fin n) K) := by
  induction m with
  | zero => exact ⟨HomogProg.empty K n, le_rfl, fun _ h => by omega⟩
  | succ m ih =>
    obtain ⟨P₁, hsz₁, hz₁⟩ := ih
    obtain ⟨P₂, hE₂, hsz₂, hz₂⟩ := P₁.exists_addConst 0 m (Or.inl rfl)
    rw [map_zero] at hz₂
    refine ⟨P₂, by omega, fun r hr => ?_⟩
    by_cases hrm : r = m
    · subst hrm
      exact hz₂
    · exact hE₂ _ _ (hz₁ r (by omega))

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
  dsimp only [v, I]
  cases line with
  | mk op ws =>
    cases op with
    | const a =>
      simp only [arithInterpretationWith_const, homogeneousComponent_C]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte]
        obtain ⟨Q₂, hE₂, hsz₂, hc₂⟩ := Q₁.exists_addConst a 0 (Or.inr rfl)
        exact ⟨Q₂, hE₂, by omega, hc₂⟩
      · simp only [hm0, ↓reduceIte]
        obtain ⟨Q₂, hE₂, hsz₂, hc₂⟩ := Q₁.exists_addConst 0 m (Or.inl rfl)
        rw [map_zero] at hc₂
        exact ⟨Q₂, hE₂, by omega, hc₂⟩
    | add =>
      simp only [arithInterpretationWith_add, map_add]
      obtain ⟨Q₂, hE₂, hsz₂, hc₂⟩ :=
        Q₁.exists_addBinAdd (hcomp (ws 0) m le_rfl) (hcomp (ws 1) m le_rfl)
      exact ⟨Q₂, hE₂, by omega, hc₂⟩
    | mul =>
      simp only [arithInterpretationWith_mul]
      obtain ⟨Q₂, hE₂, hsz₂, hc₂⟩ := Q₁.exists_convComp
        (p.trace (arithInterpretationWith K C) X (ws 0))
        (p.trace (arithInterpretationWith K C) X (ws 1)) m
        (fun j hj => hcomp (ws 0) j hj) (fun j hj => hcomp (ws 1) j hj)
      exact ⟨Q₂, hE₂, by omega, hc₂⟩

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
  | zero =>
    exact ⟨P₀, HomogProg.Extends.refl P₀,
      by simp only [zero_pow (by omega : 2 ≠ 0), add_zero, le_rfl], fun _ h => by omega⟩
  | succ m ihm =>
    obtain ⟨Q₁, hE₁, hsz₁, hprev⟩ := ihm (by omega)
    obtain ⟨Q₂, hE₂, hsz₂, hcur⟩ := HomogProg.exists_gate_step p line Q₁ m
      (fun w j hj => hE₁ _ _ (hcomp₀ w j (by omega)))
    refine ⟨Q₂, hE₁.trans hE₂, by nlinarith, fun r hr => ?_⟩
    by_cases hrm : r = m
    · subst hrm
      exact hcur
    · exact hE₂ _ _ (hprev r (by omega))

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
      simp only [Program.trace_input, homogeneousComponent_X]
      by_cases hr1 : r = 1
      · subst hr1
        simp only [↓reduceIte]
        exact ⟨.input i, rfl, P.deg_input i⟩
      · simp only [hr1, ↓reduceIte]
        exact hz r (by omega)
  | @gate g p line ih =>
    obtain ⟨P₀, hsz₀, hcomp₀⟩ := ih
    obtain ⟨Q, hE, hszQ, hlast⟩ :=
      HomogProg.exists_gate_components p line P₀ d hcomp₀ (d + 1) le_rfl
    refine ⟨Q, by nlinarith, fun w r hr => ?_⟩
    cases w with
    | input i => simpa only [Program.trace_input] using hE _ _ (hcomp₀ (.input i) r hr)
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simpa only [Program.trace_gate_last] using hlast r (by omega)
      · rw [← Wire.castSucc_gate, Program.trace_gate_castSucc]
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
  | input i =>
    simp only [wireIdx]
    omega
  | gate j' =>
    have hlt : j'.val < k.val := p.lt_of_lines_wires_eq_gate k j j' h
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

/-- At any multiplication gate `k`, the degrees of `heavyChild k` and `lightChild k` sum
to `H.deg (.gate k)`. -/
theorem deg_heavyChild_add_lightChild (H : HomogCircuit K n) {k : Fin H.circuit.size}
    (hmul : H.isMulGate k = true) :
    H.deg (H.heavyChild k) + H.deg (H.lightChild k) = H.deg (.gate k) := by
  have hdg := H.deg_gate k
  dsimp only [isMulGate, heavyChild, lightChild] at hmul ⊢
  cases hline : H.circuit.program.lines k with
  | mk op w =>
    rw [hline] at hdg hmul
    dsimp only [LineDegOk] at hdg
    cases op with
    | mul =>
      dsimp only
      split_ifs <;> omega
    | add => cases hmul
    | const _ => cases hmul

/-- At any multiplication gate `k`, `lightChild k` has degree at most `heavyChild k`. -/
theorem deg_lightChild_le_heavyChild (H : HomogCircuit K n) {k : Fin H.circuit.size}
    (hmul : H.isMulGate k = true) :
    H.deg (H.lightChild k) ≤ H.deg (H.heavyChild k) := by
  dsimp only [isMulGate, heavyChild, lightChild] at hmul ⊢
  cases hline : H.circuit.program.lines k with
  | mk op w =>
    rw [hline] at hmul
    cases op with
    | mul =>
      dsimp only
      split_ifs with h <;> omega
    | add => cases hmul
    | const _ => cases hmul

private theorem wireIdx_heavyChild_lt (H : HomogCircuit K n) {k : Fin H.circuit.size}
    (hmul : H.isMulGate k = true) :
    wireIdx (H.heavyChild k) < wireIdx (.gate k : Wire n H.circuit.size) := by
  have h0 := wireIdx_lines_lt H.circuit.program k
  dsimp only [isMulGate, heavyChild] at hmul ⊢
  cases hline : H.circuit.program.lines k with
  | mk op w =>
    rw [hline] at hmul h0
    cases op with
    | mul =>
      dsimp only
      split_ifs
      · exact h0 0
      · exact h0 1
    | add => cases hmul
    | const _ => cases hmul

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
  rw [H.wirePoly_gate]
  dsimp only [isMulGate, heavyChild, lightChild] at hmul ⊢
  cases hline : H.circuit.program.lines k with
  | mk op w =>
    rw [hline] at hmul
    cases op with
    | mul =>
      dsimp only
      simp only [arithInterpretationWith_mul]
      split_ifs
      · rfl
      · exact mul_comm _ _
    | add => cases hmul
    | const _ => cases hmul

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
  have hne : u ≠ v := fun h => by
    subst h
    exact lt_irrefl _ hlt
  simp only [hne, hlt, ↓reduceIte]

private theorem partialPoly_const_of_ne (H : HomogCircuit K n) {k : Fin H.circuit.size}
    {a : K} {ws : Fin 0 → Wire n H.circuit.size}
    (hline : H.circuit.program.lines k = ⟨.const a, ws⟩)
    {v : Wire n H.circuit.size} (hne : (Wire.gate k : Wire n H.circuit.size) ≠ v) :
    H.partialPoly (.gate k) v = 0 := by
  rw [partialPoly.eq_def]
  by_cases hlt : H.deg (.gate k) < H.deg v
  · simp only [hne, hlt, ↓reduceIte]
  · simp only [hne, hlt, ↓reduceIte]
    split <;> rename_i h <;> rw [hline] at h <;> cases h

private theorem partialPoly_add_of_ne (H : HomogCircuit K n) {k : Fin H.circuit.size}
    {w : Fin 2 → Wire n H.circuit.size}
    (hline : H.circuit.program.lines k = ⟨.add, w⟩)
    {v : Wire n H.circuit.size} (hne : (Wire.gate k : Wire n H.circuit.size) ≠ v)
    (hdeg : H.deg v ≤ H.deg (.gate k)) :
    H.partialPoly (.gate k) v = H.partialPoly (w 0) v + H.partialPoly (w 1) v := by
  rw [partialPoly.eq_def]
  have hnotlt : ¬(H.deg (.gate k) < H.deg v) := by omega
  simp only [hne, hnotlt, ↓reduceIte]
  split <;> rename_i h <;> rw [hline] at h <;> cases h
  rfl

private theorem partialPoly_add_of_ne_any (H : HomogCircuit K n) {k : Fin H.circuit.size}
    {w : Fin 2 → Wire n H.circuit.size}
    (hline : H.circuit.program.lines k = ⟨.add, w⟩)
    {v : Wire n H.circuit.size} (hne : (Wire.gate k : Wire n H.circuit.size) ≠ v) :
    H.partialPoly (.gate k) v = H.partialPoly (w 0) v + H.partialPoly (w 1) v := by
  have hdg := H.deg_gate k
  rw [hline] at hdg
  dsimp only [LineDegOk] at hdg
  by_cases hlt : H.deg (.gate k) < H.deg v
  · rw [H.partialPoly_eq_zero_of_deg_lt hlt,
      H.partialPoly_eq_zero_of_deg_lt (by omega),
      H.partialPoly_eq_zero_of_deg_lt (by omega), add_zero]
  · exact H.partialPoly_add_of_ne hline hne (by omega)

private theorem partialPoly_mul_of_line (H : HomogCircuit K n) {k : Fin H.circuit.size}
    {w : Fin 2 → Wire n H.circuit.size}
    (hline : H.circuit.program.lines k = ⟨.mul, w⟩)
    {v : Wire n H.circuit.size} (hne : (Wire.gate k : Wire n H.circuit.size) ≠ v)
    (hdeg : H.deg v ≤ H.deg (.gate k)) :
    H.partialPoly (.gate k) v =
      if H.deg (w 1) ≤ H.deg (w 0) then H.partialPoly (w 0) v * H.wirePoly (w 1)
      else H.partialPoly (w 1) v * H.wirePoly (w 0) := by
  rw [partialPoly.eq_def]
  have hnotlt : ¬(H.deg (.gate k) < H.deg v) := by omega
  simp only [hne, hnotlt, ↓reduceIte]
  split <;> rename_i h <;> rw [hline] at h <;> cases h
  rfl

private theorem partialPoly_mul_of_ne (H : HomogCircuit K n) {k : Fin H.circuit.size}
    {v : Wire n H.circuit.size} (hmul : H.isMulGate k = true)
    (hne : Wire.gate k ≠ v) (hdeg : H.deg v ≤ H.deg (.gate k)) :
    H.partialPoly (.gate k) v =
      H.partialPoly (H.heavyChild k) v * H.wirePoly (H.lightChild k) := by
  dsimp only [isMulGate, heavyChild, lightChild] at hmul ⊢
  cases hline : H.circuit.program.lines k with
  | mk op w =>
    rw [hline] at hmul
    cases op with
    | mul =>
      rw [H.partialPoly_mul_of_line hline hne hdeg]
      dsimp only
      split_ifs <;> rfl
    | add => cases hmul
    | const _ => cases hmul

/-- Every partial polynomial `H.partialPoly u v` (for `H.deg v ≤ H.deg u`) is homogeneous of
degree `H.deg u - H.deg v`. -/
theorem isHomogeneous_partialPoly (H : HomogCircuit K n) {u v : Wire n H.circuit.size}
    (hdeg : H.deg v ≤ H.deg u) :
    (H.partialPoly u v).IsHomogeneous (H.deg u - H.deg v) := by
  have hmul {d : ℕ} (u₁ u₂ : Wire n H.circuit.size) (hd : d = H.deg u₁ + H.deg u₂)
      (ih : H.deg v ≤ H.deg u₁ → (H.partialPoly u₁ v).IsHomogeneous (H.deg u₁ - H.deg v)) :
      (H.partialPoly u₁ v * H.wirePoly u₂).IsHomogeneous (d - H.deg v) := by
    by_cases hhv : H.deg v ≤ H.deg u₁
    · have hsum : (H.deg u₁ - H.deg v) + H.deg u₂ = d - H.deg v := by omega
      rw [← hsum]
      exact (ih hhv).mul (H.isHomogeneous_wirePoly u₂)
    · rw [H.partialPoly_eq_zero_of_deg_lt (by omega), zero_mul]
      exact isHomogeneous_zero (Fin n) K _
  fun_induction H.partialPoly u v with
  | case1 =>
    rw [Nat.sub_self]
    exact isHomogeneous_one (Fin n) K
  | case2 => omega
  | case3 => exact isHomogeneous_zero (Fin n) K _
  | case4 => exact isHomogeneous_zero (Fin n) K _
  | case5 k w hline _ _ _ _ ih0 ih1 =>
    have hdg := H.deg_gate k
    rw [hline] at hdg
    dsimp only [LineDegOk] at hdg
    have h0 := ih0 (by omega)
    have h1 := ih1 (by omega)
    rw [hdg.1] at h0
    rw [hdg.2] at h1
    exact h0.add h1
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
    obtain ⟨_, hdeg_k, _⟩ := (H.mem_frontier_iff m k).mp hk
    obtain ⟨_, _, hdeg_hj⟩ := (H.mem_frontier_iff m j).mp hmem
    have hne : (Wire.gate j : Wire n H.circuit.size) ≠ Wire.gate k :=
      fun h => hkj (by cases h; rfl)
    by_cases hle : H.deg (.gate k) ≤ H.deg (.gate j)
    · rw [H.partialPoly_mul_of_ne hmul hne hle,
        H.partialPoly_eq_zero_of_deg_lt (by omega), zero_mul, zero_mul, zero_mul]
    · rw [H.partialPoly_eq_zero_of_deg_lt (by omega), zero_mul, zero_mul]
  · intro hnot
    exact (hnot hmem).elim

private theorem ne_gate_of_mem_frontier_of_not_mul (H : HomogCircuit K n) {m : ℕ}
    {j k : Fin H.circuit.size} (hj : H.isMulGate j ≠ true) (hk : k ∈ H.frontier m) :
    (Wire.gate j : Wire n H.circuit.size) ≠ Wire.gate k := by
  intro h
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
          have hih := ih (wireIdx (H.heavyChild j))
            (by rw [← hd]; exact H.wireIdx_heavyChild_lt hmul) hheavy_gt rfl
          rw [hmulRec j hdeg hmul, hih, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : (Wire.gate j : Wire n H.circuit.size) ≠ Wire.gate k := fun h => by
            cases h
            exact hmem hk
          by_cases hle : H.deg (.gate k) ≤ H.deg (.gate j)
          · rw [H.partialPoly_mul_of_ne hmul hne hle]
            ring
          · rw [H.partialPoly_eq_zero_of_deg_lt (u := H.heavyChild j) (v := .gate k) (by
                have := H.deg_heavyChild_add_lightChild hmul
                omega),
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
            symm
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [H.partialPoly_const_of_ne hline (H.ne_gate_of_mem_frontier_of_not_mul hmul hk),
              zero_mul, zero_mul]
          | add =>
            rw [hadd j w hdeg hline,
              ih (wireIdx (w 0)) (by rw [← hd]; exact hlt 0) (by omega) rfl,
              ih (wireIdx (w 1)) (by rw [← hd]; exact hlt 1) (by omega) rfl,
              ← Finset.sum_add_distrib]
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
  refine H.eq_sum_frontier_of_recurrence hm H.wirePoly ?_ ?_ ?_ hdeg
  · intro j a ws hj hline
    have hdg := H.deg_gate j
    rw [hline] at hdg
    dsimp only [LineDegOk] at hdg
    rw [H.wirePoly_gate, hline]
    simp only [arithInterpretationWith_const]
    rcases hdg with rfl | h0
    · exact map_zero C
    · omega
  · intro j w _ hline
    rw [H.wirePoly_gate, hline]
    rfl
  · intro j _ hmul
    exact H.wirePoly_mul_eq_heavy_light hmul

/-- **VSBR Identity 2 (partial-polynomial composition at frontier `m`)**
[ValiantSkyumBerkowitzRackoff1983]: for any `1 ≤ H.deg v ≤ m < H.deg u`, `H.partialPoly u v`
decomposes over `H.frontier m`. -/
theorem partialPoly_eq_sum_frontier (H : HomogCircuit K n) {m : ℕ}
    {u v : Wire n H.circuit.size} (hv1 : 1 ≤ H.deg v) (hvm : H.deg v ≤ m)
    (hdeg : m < H.deg u) :
    H.partialPoly u v =
      ∑ k ∈ H.frontier m,
        H.partialPoly u (.gate k) * H.partialPoly (H.heavyChild k) v *
          H.wirePoly (H.lightChild k) := by
  refine H.eq_sum_frontier_of_recurrence (by omega) (fun x => H.partialPoly x v) ?_ ?_ ?_ hdeg
  · intro j a ws hj hline
    exact H.partialPoly_const_of_ne hline (fun h => by subst h; omega)
  · intro j w hj hline
    exact H.partialPoly_add_of_ne hline (fun h => by subst h; omega) (by omega)
  · intro j hj hmul
    exact H.partialPoly_mul_of_ne hmul (fun h => by subst h; omega) (by omega)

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
    HasDepthPoly I cost (p.gate line) f D := by
  obtain ⟨w, hw, hd⟩ := h
  refine ⟨w.castSucc, ?_, ?_⟩
  · rw [Program.trace_gate_castSucc]
    exact hw
  · rw [Program.wireDepthsWith_gate_castSucc]
    exact hd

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
  | nil =>
    exact ⟨g, p, ProgExt.refl p, by simp only [List.length_nil, zero_mul, add_zero, le_rfl],
      fun _ h => by cases h⟩
  | cons a tl ih =>
    obtain ⟨g₁, p₁, hE₁, hsz₁, htl⟩ := ih (fun b hb => hstep b (List.mem_cons_of_mem a hb))
    obtain ⟨g₂, p₂, hE₂, hsz₂, ha⟩ := hstep a (by simp only [List.mem_cons, true_or]) p₁ hE₁
    refine ⟨g₂, p₂, hE₁.trans hE₂, ?_, fun b hb => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, one_mul]
      omega
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact ha
      · exact hE₂ _ _ (htl b hb')

private theorem progExt_append {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g₁ g₂ : ℕ}
    {I : Interpretation σ (MvPolynomial (Fin n) K)} {cost : σ.Op → ℕ}
    (p₁ : Program σ n g₁) (p₂ : Program σ n g₂) :
    ProgExt I cost p₁ (p₁.append Wire.input p₂) ∧
      ProgExt I cost p₂ (p₁.append Wire.input p₂) := by
  constructor
  · intro f D ⟨w, hw, hd⟩
    refine ⟨w.castAdd g₂, ?_, ?_⟩
    · rw [Program.trace_append_castAdd]
      exact hw
    · rw [Program.wireDepthsWith_append_castAdd]
      exact hd
  · intro f D ⟨w, hw, hd⟩
    refine ⟨Program.appendedWire Wire.input w, ?_, ?_⟩
    · rw [Program.trace_append_appendedWire]
      simpa only [Program.trace_input] using hw
    · have hle := Program.wireDepthsWith_append_appendedWire_le p₁ Wire.input cost (D := 0)
        (fun i => by simp only [Program.wireDepthsWith_input, le_rfl]) p₂ w
      exact hle.trans (by omega)

private theorem exists_addNullary {σ : Signature.{u}} {K : Type u} [CommSemiring K] {n g : ℕ}
    {I : Interpretation σ (MvPolynomial (Fin n) K)} {cost : σ.Op → ℕ}
    (p : Program σ n g) (op : σ.Op) (har : σ.Arity op = 0) :
    ∃ q : Program σ n (g + 1),
      ProgExt I cost p q ∧
      HasDepthPoly I cost q (I op fun i => (har ▸ i).elim0) (cost op) := by
  let line : Line σ n g := ⟨op, fun i => (har ▸ i).elim0⟩
  refine ⟨p.gate line, fun _ _ h => h.gate_cast line, ⟨.gate (Fin.last g), ?_, ?_⟩⟩
  · simp only [Program.trace_gate_last, line]
    congr 1
    funext i
    exact (har ▸ i).elim0
  · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    have hem : (Finset.univ : Finset (Fin (σ.Arity op))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i
      exact (har ▸ i).elim0
    simp only [line, hem, Finset.sup_empty, bot_eq_zero', zero_add, le_rfl]

/-! #### Fan-in-2 arithmetic helpers (`arithSignature K`, unit cost `1`) -/

private theorem arith_addConst {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (a : K) :
    ∃ (q : Program (arithSignature K) n (g + 1)),
      ProgExt (arithInterpretationWith K C) 1 p q ∧
      HasDepthPoly (arithInterpretationWith K C) 1 q (C a) 1 :=
  exists_addNullary (I := arithInterpretationWith K C) (cost := 1) p (.const a) rfl

private theorem arith_binDepth_le {K : Type u} {n g : ℕ}
    (p : Program (arithSignature K) n g) {op : ArithOp K} (har : (arithSignature K).Arity op = 2)
    {w₁ w₂ : Wire n g} {D : ℕ}
    (hd₁ : p.wireDepthsWith 1 w₁ ≤ D) (hd₂ : p.wireDepthsWith 1 w₂ ≤ D) :
    let line : Line (arithSignature K) n g := ⟨op, fun i => ![w₁, w₂] (Fin.cast har i)⟩
    (p.gate line).wireDepthsWith 1 (.gate (Fin.last g)) ≤ D + 1 := by
  intro line
  rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
  simp only [line, Pi.one_apply]
  refine Nat.add_le_add_right (Finset.sup_le fun i _ => ?_) 1
  have h : Fin.cast har i = 0 ∨ Fin.cast har i = 1 := by
    rcases (show (Fin.cast har i).val = 0 ∨ (Fin.cast har i).val = 1 by omega) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  rcases h with h0 | h1
  · simpa only [h0, Matrix.cons_val_zero] using hd₁
  · simpa only [h1, Matrix.cons_val_one, Matrix.cons_val_zero] using hd₂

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
  rcases hop with rfl | rfl
  · let line : Line (arithSignature K) n g := ⟨.add, ![w₁, w₂]⟩
    refine ⟨p.gate line, fun _ _ h => h.gate_cast line, ⟨.gate (Fin.last g), ?_, ?_⟩⟩
    · simp only [Program.trace_gate_last, line, arithInterpretationWith_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, hw₁, hw₂]
    · exact arith_binDepth_le p rfl hd₁ hd₂
  · let line : Line (arithSignature K) n g := ⟨.mul, ![w₁, w₂]⟩
    refine ⟨p.gate line, fun _ _ h => h.gate_cast line, ⟨.gate (Fin.last g), ?_, ?_⟩⟩
    · simp only [Program.trace_gate_last, line, arithInterpretationWith_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hw₁, hw₂]
    · exact arith_binDepth_le p rfl hd₁ hd₂

private theorem clog_half_add_one_le {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ (m + 1) / 2) :
    Nat.clog 2 k + 1 ≤ Nat.clog 2 m := by
  have h1 : k ≤ (m + 2 - 1) / 2 := by omega
  have h2 := Nat.clog_mono_right 2 h1
  have h3 := Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < m)
  omega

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
    cases L with
    | nil => exact (hne rfl).elim
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [List.length_singleton] at hlen
        subst hlen
        refine ⟨g, p, ProgExt.refl p, by omega, ?_⟩
        simpa only [List.sum_cons, List.sum_nil, add_zero, Nat.clog_one_right, add_zero] using
          hL a (by simp only [List.mem_cons, true_or])
      | cons b tl' =>
        let Lfull := a :: b :: tl'
        have hm2 : 2 ≤ m := by
          simp only [List.length_cons] at hlen
          omega
        let L₁ := Lfull.take (m / 2)
        let L₂ := Lfull.drop (m / 2)
        have hlen₁ : L₁.length = m / 2 := by
          simp only [L₁, List.length_take, Lfull, hlen]
          omega
        have hlen₂ : L₂.length = m - m / 2 := by
          simp only [L₂, List.length_drop, Lfull, hlen]
        obtain ⟨g₁, p₁, hE₁, hsz₁, hs₁⟩ :=
          ih L₁.length (by rw [hlen₁]; omega) L₁
            (List.ne_nil_of_length_pos (by rw [hlen₁]; omega)) rfl p D
            (fun f hf => hL f (List.mem_of_mem_take hf))
        obtain ⟨g₂, p₂, hE₂, hsz₂, hs₂⟩ :=
          ih L₂.length (by rw [hlen₂]; omega) L₂
            (List.ne_nil_of_length_pos (by rw [hlen₂]; omega)) rfl p₁ D
            (fun f hf => hE₁ _ _ (hL f (List.mem_of_mem_drop hf)))
        have hclog₁ := clog_half_add_one_le (k := L₁.length) hm2 (by rw [hlen₁]; omega)
        have hclog₂ := clog_half_add_one_le (k := L₂.length) hm2 (by rw [hlen₂]; omega)
        obtain ⟨q, hE₃, hs₃⟩ := arith_addBin p₂ .add (Or.inl rfl)
          ((hE₂ _ _ hs₁).mono (by omega : D + Nat.clog 2 L₁.length ≤ D + Nat.clog 2 m - 1))
          (hs₂.mono (by omega : D + Nat.clog 2 L₂.length ≤ D + Nat.clog 2 m - 1))
        rw [← List.sum_append, List.take_append_drop] at hs₃
        refine ⟨g₂ + 1, q, (hE₁.trans hE₂).trans hE₃, ?_, ?_⟩
        · simp only [List.length_cons] at hlen ⊢
          rw [hlen₁] at hsz₁
          rw [hlen₂] at hsz₂
          omega
        · exact hs₃.mono (by omega)

private theorem arith_balancedSum_tight {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (L : List (MvPolynomial (Fin n) K)) (D : ℕ)
    (hL : ∀ f ∈ L, HasDepthPoly (arithInterpretationWith K C) 1 p f D) :
    ∃ (g' : ℕ) (q : Program (arithSignature K) n g'),
      ProgExt (arithInterpretationWith K C) 1 p q ∧
      g' ≤ g + L.length + 1 ∧
      HasDepthPoly (arithInterpretationWith K C) 1 q L.sum (D + Nat.clog 2 L.length + 1) := by
  by_cases hne : L = []
  · subst hne
    obtain ⟨q, hE, hc⟩ := arith_addConst p 0
    rw [map_zero] at hc
    exact ⟨g + 1, q, hE, by omega, hc.mono (by omega)⟩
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
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · obtain ⟨q, hE, hc⟩ := arith_addConst p (f.coeff 0)
    rw [← eq_C_of_isHomogeneous_zero hf] at hc
    exact ⟨g + 1, q, hE, by omega, hc.mono (by omega)⟩
  · let L : List (Fin n) := List.finRange n
    let term (i : Fin n) : MvPolynomial (Fin n) K := C (f.coeff (Finsupp.single i 1)) * X i
    obtain ⟨g₁, p₁, hE₁, hsz₁, hterms⟩ := exists_extend_batch p L term 2 2 fun i _ _ q _ => by
      obtain ⟨q₁, hEq₁, hc⟩ := arith_addConst q (f.coeff (Finsupp.single i 1))
      have hX : HasDepthPoly (arithInterpretationWith K C) 1 q₁ (X i) 1 :=
        ⟨.input i, rfl, by simp only [Program.wireDepthsWith_input, zero_le]⟩
      obtain ⟨q₂, hEq₂, hmul⟩ := arith_addBin q₁ .mul (Or.inr rfl) hc hX
      exact ⟨_, q₂, hEq₁.trans hEq₂, le_rfl, hmul⟩
    obtain ⟨g₂, p₂, hE₂, hsz₂, hsum⟩ := arith_balancedSum_tight p₁ (L.map term) 2 fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hterms i hi
    have hsum_eq : (L.map term).sum = f := by
      rw [eq_sum_C_mul_X_of_isHomogeneous_one hf]
      have hof : L.map term = List.ofFn term := by
        refine List.ext_getElem
          (by simp only [L, List.length_map, List.length_finRange, List.length_ofFn])
          fun i h1 h2 => ?_
        simp only [L, List.getElem_map, List.getElem_finRange, List.getElem_ofFn]
        rfl
      rw [hof, List.sum_ofFn]
    rw [hsum_eq] at hsum
    have hlen : (L.map term).length = n := by simp only [L, List.length_map, List.length_finRange]
    rw [hlen] at hsz₂ hsum
    have hLlen : L.length = n := List.length_finRange
    rw [hLlen] at hsz₁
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
      obtain ⟨q₁, hE₁, hm₁⟩ := arith_addBin q .mul (Or.inr rfl) (hEq _ _ (ha x hx))
        (hEq _ _ (hb x hx))
      obtain ⟨q₂, hE₂, hm₂⟩ := arith_addBin q₁ .mul (Or.inr rfl) hm₁
        ((hEq.trans hE₁ _ _ (hc x hx)).mono (by omega))
      exact ⟨_, q₂, hE₁.trans hE₂, le_rfl, hm₂⟩
  obtain ⟨g₂, p₂, hE₂, hsz₂, hsum⟩ :=
    arith_balancedSum_tight p₁ (L.map fun x => a x * b x * c x) (D + 2) fun y hy => by
      simp only [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hprods x hx
  have hlen : (L.map fun x => a x * b x * c x).length = L.length := List.length_map _
  rw [hlen] at hsz₂ hsum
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
  · simp only [Program.trace_gate_last, line, sigmaPiInterpretationWith,
      Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hw₁, hw₂, hw₃, mul_assoc]
  · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    simp only [line, SigmaPiOp.mulCost]
    have hsup : (Finset.univ.sup fun i : Fin 3 =>
        p.wireDepthsWith SigmaPiOp.mulCost ((![w₁, w₂, w₃] : Fin 3 → Wire n g) i)) ≤ D :=
      Finset.sup_le fun i _ => by
        fin_cases i <;>
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact Nat.add_le_add_right hsup 1

private theorem sp_addDegLeOne {K : Type u} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) {f : MvPolynomial (Fin n) K} {r : ℕ}
    (hf : f.IsHomogeneous r) (hr : r ≤ 1) :
    ∃ (q : Program (sigmaPiSignature K) n (g + 1)),
      ProgExt (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost p q ∧
      HasDepthPoly (sigmaPiInterpretationWith K C) SigmaPiOp.mulCost q f 0 := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · obtain ⟨q, hE, hc⟩ := sp_addConst p (f.coeff 0)
    rw [← eq_C_of_isHomogeneous_zero hf] at hc
    exact ⟨q, hE, hc⟩
  · obtain ⟨q, hE, hl⟩ := sp_addLinear p (fun i : Fin n => f.coeff (Finsupp.single i 1))
      (fun i : Fin n => X i) 0
      (fun i => ⟨.input i, rfl, by simp only [Program.wireDepthsWith_input, le_rfl]⟩)
    rw [← eq_sum_C_mul_X_of_isHomogeneous_one hf] at hl
    exact ⟨q, hE, hl⟩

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
    have h1 : (L.map fun x => a x * b x * c x) =
        List.ofFn (fun i : Fin L.length => a L[i] * b L[i] * c L[i]) := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_ofFn, Fin.getElem_fin]
    rw [h1, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => by simp only [map_one, one_mul]
  rw [hsum_eq'] at hsum
  exact ⟨g₁ + 1, q, hE₁.trans hE₂, by omega, hsum⟩

/-! ### 5. Unified VSBR two-phase doubling rounds on a `HomogCircuit` -/

/-- Filtered frontier summand lemma for Identity 1: restrict `H.frontier m` to `deg g_k ≤ deg u`. -/
private theorem wirePoly_eq_sum_frontier_le {K : Type u} [CommSemiring K] {n : ℕ}
    (H : HomogCircuit K n) {m : ℕ} (hm : 1 ≤ m) {u : Wire n H.circuit.size} (hdeg : m < H.deg u) :
    H.wirePoly u =
      ∑ k ∈ (H.frontier m).filter (fun k => H.deg (.gate k) ≤ H.deg u),
        H.partialPoly u (.gate k) * H.wirePoly (H.heavyChild k) * H.wirePoly (H.lightChild k) := by
  rw [H.wirePoly_eq_sum_frontier hm hdeg]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
  have hgt : H.deg u < H.deg (.gate k) := by
    simp only [Finset.mem_filter, not_and, not_le] at hnot
    exact hnot hk
  rw [H.partialPoly_eq_zero_of_deg_lt hgt, zero_mul, zero_mul]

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
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
  simp only [Finset.mem_filter, not_and, not_le] at hnot
  by_cases h1 : H.deg (.gate k) ≤ H.deg u
  · have h2 : H.deg (H.heavyChild k) < H.deg v := hnot hk h1
    rw [H.partialPoly_eq_zero_of_deg_lt h2, mul_zero, zero_mul]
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

private noncomputable def arithBackend (K : Type u) [CommSemiring K] (n : ℕ) :
    VsbrBackend (arithSignature K) K n where
  I := arithInterpretationWith K C
  cost := 1
  baseGate := 3 * n + 2
  baseDepth := Nat.clog 2 n + 3
  stepGate S := 3 * S + 1
  stepDepth S := Nat.clog 2 S + 3
  stepGate_mono := fun h => by omega
  stepDepth_mono := fun h => by
    have := Nat.clog_mono_right 2 h
    omega
  addDegLeOne := fun {_} p {_ _} hf hr => arith_addDegLeOne p hf hr
  addSumProd3 := fun {_} p {_} L {_} hlen a b c D ha hb hc => by
    obtain ⟨g', q, hE, hsz, hsum⟩ := arith_addSumProd3 p L a b c D ha hb hc
    have hclog := Nat.clog_mono_right 2 hlen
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
  let wiresL : List (Wire n S) := (Finset.univ : Finset (Wire n S)).toList
  have hwiresL_len : wiresL.length = W := by
    simp only [wiresL, Finset.length_toList, Finset.card_univ, Wire.card, W, S]
  let pairsL : List (Wire n S × Wire n S) :=
    (Finset.univ : Finset (Wire n S × Wire n S)).toList
  have hpairsL_len : pairsL.length = W * W := by
    simp only [pairsL, Finset.length_toList, Finset.card_univ, Fintype.card_prod, Wire.card, W, S]
  let targetsW := wiresL.filter fun u => decide (H.deg u ≤ 1)
  obtain ⟨g₁, p₁, _, hsz₁, hW₁⟩ :=
    exists_extend_batch (I := B.I) (cost := B.cost) (Program.empty : Program σ n 0)
      targetsW H.wirePoly B.baseGate B.baseDepth fun u hu _ q _ => by
        simp only [targetsW, List.mem_filter, decide_eq_true_eq] at hu
        exact B.addDegLeOne q (H.isHomogeneous_wirePoly u) hu.2
  let targetsP := pairsL.filter fun uv =>
    decide (1 ≤ H.deg uv.2 ∧ H.deg uv.2 ≤ H.deg uv.1 ∧ H.deg uv.1 - H.deg uv.2 ≤ 1)
  obtain ⟨g₂, p₂, hE₂, hsz₂, hP₂⟩ :=
    exists_extend_batch (I := B.I) (cost := B.cost) p₁ targetsP
      (fun uv => H.partialPoly uv.1 uv.2) B.baseGate B.baseDepth fun uv huv _ q _ => by
        simp only [targetsP, List.mem_filter, decide_eq_true_eq] at huv
        obtain ⟨_, hvu, hdiff⟩ := huv.2
        exact B.addDegLeOne q (H.isHomogeneous_partialPoly hvu) hdiff
  have htw : targetsW.length ≤ W := (List.length_filter_le _ _).trans hwiresL_len.le
  have htp : targetsP.length ≤ W * W := (List.length_filter_le _ _).trans hpairsL_len.le
  refine ⟨g₂, p₂, ?_, fun u hu => ?_, fun u v hv1 hvu hdiff => ?_⟩
  · have h1 := Nat.mul_le_mul_right B.baseGate htw
    have h2 := Nat.mul_le_mul_right B.baseGate htp
    linarith
  · have hmem : u ∈ targetsW := by
      simp only [targetsW, List.mem_filter, wiresL, Finset.mem_toList, Finset.mem_univ,
        decide_eq_true_eq, true_and]
      exact hu
    exact hE₂ _ _ (hW₁ u hmem)
  · have hmem : (u, v) ∈ targetsP := by
      simp only [targetsP, List.mem_filter, pairsL, Finset.mem_toList, Finset.mem_univ,
        decide_eq_true_eq, true_and]
      exact ⟨hv1, hvu, hdiff⟩
    exact hP₂ (u, v) hmem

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
  let wiresL : List (Wire n S) := (Finset.univ : Finset (Wire n S)).toList
  have hwiresL_len : wiresL.length = W := by
    simp only [wiresL, Finset.length_toList, Finset.card_univ, Wire.card, W, S]
  let targetsW := wiresL.filter fun u => decide (2 ^ r < H.deg u ∧ H.deg u ≤ 2 ^ (r + 1))
  obtain ⟨g₁, p₁, hE₁, hsz₁, hW₁⟩ :=
    exists_extend_batch p₀ targetsW H.wirePoly (B.stepGate S) (Dr + B.stepDepth S)
      fun u hu _ q hEq => by
        simp only [targetsW, List.mem_filter, decide_eq_true_eq] at hu
        obtain ⟨hgt, hle⟩ := hu.2
        let F := (H.frontier (2 ^ r)).filter fun k => H.deg (.gate k) ≤ H.deg u
        have hFlen : F.toList.length ≤ S := by
          rw [Finset.length_toList]
          exact (Finset.card_le_univ F).trans (by simp only [Fintype.card_fin, S, le_rfl])
        obtain ⟨g', q', hEq', hsz', hsum⟩ := B.addSumProd3 q F.toList hFlen
          (fun k => H.partialPoly u (.gate k))
          (fun k => H.wirePoly (H.heavyChild k))
          (fun k => H.wirePoly (H.lightChild k)) Dr
          (fun k hk => by
            rw [Finset.mem_toList, Finset.mem_filter, H.mem_frontier_iff] at hk
            obtain ⟨⟨_, hmk, _⟩, hku⟩ := hk
            exact hEq _ _ (hP₀ u (.gate k) (by have := Nat.one_le_two_pow (n := r); omega) hku
              (by rw [pow_succ] at hle; omega)))
          (fun k hk => by
            rw [Finset.mem_toList, Finset.mem_filter, H.mem_frontier_iff] at hk
            obtain ⟨⟨_, _, hhk⟩, _⟩ := hk
            exact hEq _ _ (hW₀ (H.heavyChild k) hhk))
          (fun k hk => by
            rw [Finset.mem_toList, Finset.mem_filter, H.mem_frontier_iff] at hk
            obtain ⟨⟨hkmul, _, hhk⟩, _⟩ := hk
            exact hEq _ _ (hW₀ (H.lightChild k) ((H.deg_lightChild_le_heavyChild hkmul).trans hhk)))
        have heq : (F.toList.map fun k =>
            H.partialPoly u (.gate k) * H.wirePoly (H.heavyChild k) *
              H.wirePoly (H.lightChild k)).sum = H.wirePoly u := by
          rw [← sum_finset_eq_list_map_sum,
            ← wirePoly_eq_sum_frontier_le H Nat.one_le_two_pow hgt]
        rw [heq] at hsum
        exact ⟨g', q', hEq', hsz', hsum⟩
  have htw : targetsW.length ≤ W := (List.length_filter_le _ _).trans hwiresL_len.le
  refine ⟨g₁, p₁, hE₁, hsz₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ htw) g₀),
    fun u hu => ?_⟩
  by_cases hle : H.deg u ≤ 2 ^ r
  · exact (hE₁ _ _ (hW₀ u hle)).mono (Nat.le_add_right _ _)
  · have hmem : u ∈ targetsW := by
      simp only [targetsW, List.mem_filter, wiresL, Finset.mem_toList, Finset.mem_univ,
        decide_eq_true_eq, true_and]
      omega
    exact hW₁ u hmem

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
  let pairsL : List (Wire n S × Wire n S) :=
    (Finset.univ : Finset (Wire n S × Wire n S)).toList
  have hpairsL_len : pairsL.length = W * W := by
    simp only [pairsL, Finset.length_toList, Finset.card_univ, Fintype.card_prod, Wire.card, W, S]
  let targetsP := pairsL.filter fun uv =>
    decide (1 ≤ H.deg uv.2 ∧ H.deg uv.2 ≤ H.deg uv.1 ∧
      2 ^ r < H.deg uv.1 - H.deg uv.2 ∧ H.deg uv.1 - H.deg uv.2 ≤ 2 ^ (r + 1))
  obtain ⟨g₂, p₂, hE₂, hsz₂, hP₂⟩ :=
    exists_extend_batch p₁ targetsP (fun uv => H.partialPoly uv.1 uv.2)
      (B.stepGate S) (D₁ + B.stepDepth S) fun uv huv _ q hEq => by
        simp only [targetsP, List.mem_filter, decide_eq_true_eq] at huv
        obtain ⟨hv1, hvu, hgt, hle⟩ := huv.2
        let m := H.deg uv.2 + 2 ^ r
        let F := (H.frontier m).filter fun k =>
          H.deg (.gate k) ≤ H.deg uv.1 ∧ H.deg uv.2 ≤ H.deg (H.heavyChild k)
        have hFlen : F.toList.length ≤ S := by
          rw [Finset.length_toList]
          exact (Finset.card_le_univ F).trans (by simp only [Fintype.card_fin, S, le_rfl])
        obtain ⟨g', q', hEq', hsz', hsum⟩ := B.addSumProd3 q F.toList hFlen
          (fun k => H.partialPoly uv.1 (.gate k))
          (fun k => H.partialPoly (H.heavyChild k) uv.2)
          (fun k => H.wirePoly (H.lightChild k)) D₁
          (fun k hk => by
            rw [Finset.mem_toList, Finset.mem_filter, H.mem_frontier_iff] at hk
            obtain ⟨⟨_, hmk, _⟩, hku, _⟩ := hk
            exact hEq _ _ (hP₁ uv.1 (.gate k) (by omega) hku
              (by rw [pow_succ] at hle; dsimp only [m] at hmk; omega)))
          (fun k hk => by
            rw [Finset.mem_toList, Finset.mem_filter, H.mem_frontier_iff] at hk
            obtain ⟨⟨_, _, hhk⟩, _, hvh⟩ := hk
            exact hEq _ _ (hP₁ (H.heavyChild k) uv.2 hv1 hvh (by dsimp only [m] at hhk; omega)))
          (fun k hk => by
            rw [Finset.mem_toList, Finset.mem_filter, H.mem_frontier_iff] at hk
            obtain ⟨⟨hkmul, _, hhk⟩, hku, hvh⟩ := hk
            have hadd := H.deg_heavyChild_add_lightChild hkmul
            exact hEq _ _ (hW₁ (H.lightChild k) (by omega)))
        have heq : (F.toList.map fun k =>
            H.partialPoly uv.1 (.gate k) * H.partialPoly (H.heavyChild k) uv.2 *
              H.wirePoly (H.lightChild k)).sum = H.partialPoly uv.1 uv.2 := by
          rw [← sum_finset_eq_list_map_sum,
            ← partialPoly_eq_sum_frontier_le H hv1 (by dsimp only [m]; omega)
              (by dsimp only [m]; omega)]
        rw [heq] at hsum
        exact ⟨g', q', hEq', hsz', hsum⟩
  have htp : targetsP.length ≤ W * W := (List.length_filter_le _ _).trans hpairsL_len.le
  refine ⟨g₂, p₂, hE₂, hsz₂.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ htp) g₁),
    fun u v hv1 hvu hdiff => ?_⟩
  by_cases hle : H.deg u - H.deg v ≤ 2 ^ r
  · exact (hE₂ _ _ (hP₁ u v hv1 hvu hle)).mono (Nat.le_add_right _ _)
  · have hmem : (u, v) ∈ targetsP := by
      simp only [targetsP, List.mem_filter, pairsL, Finset.mem_toList, Finset.mem_univ,
        decide_eq_true_eq, true_and]
      omega
    exact hP₂ (u, v) hmem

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
    refine ⟨g, p, by simp only [zero_mul, add_zero]; exact hsz, ?_, ?_⟩
    · intro u hu
      simpa only [pow_zero, mul_zero, zero_mul, add_zero] using hW u (by simpa using hu)
    · intro u v hv1 hvu hdiff
      simpa only [pow_zero, mul_zero, zero_mul, add_zero] using
        hP u v hv1 hvu (by simpa using hdiff)
  | succ r ih =>
    obtain ⟨g₀, p₀, hsz₀, hW₀, hP₀⟩ := ih
    let Dr := B.baseDepth + 2 * r * B.stepDepth S
    obtain ⟨g₁, p₁, hE₁, hsz₁, hW₁⟩ := vsbr_homog_phase1 B H r Dr p₀ hW₀ hP₀
    obtain ⟨g₂, p₂, hE₂, hsz₂, hP₂⟩ := vsbr_homog_phase2 B H r (Dr + B.stepDepth S) p₁ hW₁
      (fun u v hv1 hvu hdiff => (hE₁ _ _ (hP₀ u v hv1 hvu hdiff)).mono (Nat.le_add_right _ _))
    have hD_eq : Dr + B.stepDepth S + B.stepDepth S =
        B.baseDepth + 2 * (r + 1) * B.stepDepth S := by
      dsimp only [Dr]
      ring
    refine ⟨g₂, p₂, ?_, fun u hu => ?_, fun u v hv1 hvu hdiff => ?_⟩
    · have h3 : (r + 1) * (W + W * W) * B.stepGate S =
          r * (W + W * W) * B.stepGate S + W * B.stepGate S + W * W * B.stepGate S := by ring
      dsimp only [W, S] at hsz₀ hsz₁ hsz₂ h3 ⊢
      omega
    · exact (hE₂ _ _ (hW₁ u hu)).mono (by dsimp only [Dr, S] at hD_eq ⊢; omega)
    · rw [hD_eq] at hP₂
      exact hP₂ u v hv1 hvu hdiff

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
  have hcomp_each : ∀ k ≤ d,
      ∃ (g : ℕ) (p : Program σ n g), g ≤ Gcomp ∧
        HasDepthPoly B.I B.cost p ((c.polynomial 0).homogeneousComponent k) Dcomp := by
    intro k hk
    obtain ⟨H, hH_poly, hH_deg, hH_sz_k⟩ := exists_homogCircuit_component c k
    have hH_sz : H.circuit.size ≤ S :=
      hH_sz_k.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))
    obtain ⟨g, p, hsz, hW, -⟩ := vsbr_homog B H R
    have hWout := hW (H.circuit.outputs 0) (by rw [hH_deg]; exact hk.trans hd_le_pow)
    rw [H.wirePoly_output, hH_poly] at hWout
    have hDle : B.baseDepth + 2 * R * B.stepDepth H.circuit.size ≤ Dcomp := by
      dsimp only [Dcomp]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (B.stepDepth_mono hH_sz)) _
    have hWle : n + H.circuit.size ≤ W := by
      dsimp only [W]
      omega
    have hWWle : (n + H.circuit.size) * (n + H.circuit.size) ≤ W * W := Nat.mul_le_mul hWle hWle
    have hG1 : ((n + H.circuit.size) + (n + H.circuit.size) * (n + H.circuit.size)) * B.baseGate ≤
        (W + W * W) * B.baseGate := Nat.mul_le_mul_right _ (by omega)
    have hG2 : R * ((n + H.circuit.size) + (n + H.circuit.size) * (n + H.circuit.size)) *
        B.stepGate H.circuit.size ≤ R * (W + W * W) * B.stepGate S :=
      Nat.mul_le_mul (Nat.mul_le_mul_left R (by omega)) (B.stepGate_mono hH_sz)
    exact ⟨g, p, by dsimp only [Gcomp]; omega, hWout.mono hDle⟩
  obtain ⟨g₁, p₁, _, hsz₁, hAll⟩ :=
    exists_extend_batch (I := B.I) (cost := B.cost) (Program.empty : Program σ n 0)
      (List.range (d + 1)) (fun k => (c.polynomial 0).homogeneousComponent k) Gcomp Dcomp
      fun k hk _ q _ => by
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
        obtain ⟨gk, pk, hszk, hpk⟩ := hcomp_each k hkd
        obtain ⟨hEL, hER⟩ := progExt_append (I := B.I) (cost := B.cost) q pk
        exact ⟨_, q.append Wire.input pk, hEL, by omega, hER _ _ hpk⟩
  have hRlen : (List.range (d + 1)).length = d + 1 := List.length_range
  rw [hRlen] at hsz₁
  exact ⟨g₁, p₁, by omega, fun k hk => hAll k (List.mem_range.mpr (by omega))⟩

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
    simp only [L, List.mem_map, List.mem_range] at hf
    obtain ⟨k, hk, rfl⟩ := hf
    exact hAll k (by omega)
  have hLsum : L.sum = c.polynomial 0 := by
    rw [← sum_homogeneousComponent_of_totalDegree_le hd]
    exact List.sum_map_range_eq_sum_range (d + 1) _
  rw [hLsum] at hsum
  obtain ⟨wOut, hwOut, hdOut⟩ := hsum
  have hLlen : L.length = d + 1 := by simp only [L, List.length_map, List.length_range]
  rw [hLlen] at hdOut hsz₂
  refine ⟨⟨p₂, fun _ => wOut⟩, hwOut, ?_, by
    dsimp only [arithBackend, S, W, R] at hsz₁ ⊢
    omega⟩
  rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro _
  have hc1 : Nat.clog 2 n ≤ Nat.clog 2 (S + n + d + 2) := Nat.clog_mono_right 2 (by omega)
  have hc2 : Nat.clog 2 S ≤ Nat.clog 2 (S + n + d + 2) := Nat.clog_mono_right 2 (by omega)
  have hc3 : Nat.clog 2 (d + 1) ≤ Nat.clog 2 (S + n + d + 2) := Nat.clog_mono_right 2 (by omega)
  have hmul : 2 * R * (Nat.clog 2 S + 3) ≤ 2 * R * (Nat.clog 2 (S + n + d + 2) + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hfin : (2 * R + 2) * (Nat.clog 2 (S + n + d + 2) + 3) =
      2 * R * (Nat.clog 2 (S + n + d + 2) + 3) + 2 * (Nat.clog 2 (S + n + d + 2) + 3) := by ring
  exact hdOut.trans (by dsimp only [Dcomp]; omega)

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
  obtain ⟨p₂, _, hsum⟩ := sp_addLinear p₁ (fun _ : Fin (d + 1) => (1 : K))
    (fun k : Fin (d + 1) => (c.polynomial 0).homogeneousComponent k.val) (2 * R)
    fun k => by
      simpa only [spBackend, zero_add, mul_one] using hAll k.val (by omega)
  have hsum_eq : (∑ k : Fin (d + 1), C (1 : K) * (c.polynomial 0).homogeneousComponent k.val) =
      c.polynomial 0 := by
    calc (∑ k : Fin (d + 1), C (1 : K) * (c.polynomial 0).homogeneousComponent k.val)
        = ∑ k : Fin (d + 1), (c.polynomial 0).homogeneousComponent k.val :=
          Finset.sum_congr rfl fun k _ => by simp only [map_one, one_mul]
      _ = ∑ k ∈ Finset.range (d + 1), (c.polynomial 0).homogeneousComponent k :=
          Fin.sum_univ_eq_sum_range (fun k => (c.polynomial 0).homogeneousComponent k) (d + 1)
      _ = c.polynomial 0 := sum_homogeneousComponent_of_totalDegree_le hd
  rw [hsum_eq] at hsum
  obtain ⟨wOut, hwOut, hdOut⟩ := hsum
  refine ⟨⟨p₂, fun _ => wOut⟩, hwOut, ?_, ?_⟩
  · rw [SPCircuit.productDepth, Circuit.depthWith_le_iff]
    intro _
    exact hdOut
  · dsimp only [spBackend, S, W, R] at hsz₁ ⊢
    simp only [mul_one] at hsz₁
    omega

/-- Helper: `Nat.clog 2 (M n)` is bounded by `O(log(n + 2))` for polynomially bounded `M`. -/
private theorem exists_clog_le_of_polynomiallyBounded {M : ℕ → ℕ}
    (hM : PolynomiallyBounded M) :
    ∃ A B : ℕ, ∀ n, Nat.clog 2 (M n) ≤ (B + 1) * Nat.log 2 (n + 2) + (A + B + 3) := by
  obtain ⟨A, B, hAB⟩ := polynomiallyBounded_iff_le.mp hM
  refine ⟨A, B, fun n => ?_⟩
  have h1 := hAB n
  have hpow2 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := by nat_log
  have : B * (Nat.log 2 (n + 2) + 1) = B * Nat.log 2 (n + 2) + B := by ring
  have : (B + 1) * Nat.log 2 (n + 2) = B * Nat.log 2 (n + 2) + Nat.log 2 (n + 2) := by ring
  nat_log

/-- Helper: `(2 * (log(d + 1) + 1) + 2) * (clog(M n) + 3) ≤ C * log^2(n + 2) + C` when
`d n + 1 ≤ M n` and `M` is polynomially bounded. -/
private theorem exists_logSqDepth_bound {d M : ℕ → ℕ} (hM : PolynomiallyBounded M)
    (hdM : ∀ n, d n + 1 ≤ M n) :
    ∃ C : ℕ, ∀ n,
      (2 * (Nat.log 2 (d n + 1) + 1) + 2) * (Nat.clog 2 (M n) + 3) ≤
        C * (Nat.log 2 (n + 2)) ^ 2 + C := by
  obtain ⟨A, B, hlog_le⟩ := exists_clog_le_of_polynomiallyBounded hM
  let K1 := 2 * (B + 1) + 1
  let K2 := 2 * (A + B + 6) + 4
  refine ⟨(K1 + K2) ^ 2, fun n => ?_⟩
  have hlog1 : Nat.log 2 (d n + 1) ≤ Nat.clog 2 (M n) := by
    have := hdM n
    nat_log
  have hL := hlog_le n
  have hF1 : 2 * (Nat.log 2 (d n + 1) + 1) + 2 ≤ K1 * Nat.log 2 (n + 2) + K2 := by
    dsimp only [K1, K2]
    nlinarith
  have hF2 : Nat.clog 2 (M n) + 3 ≤ K1 * Nat.log 2 (n + 2) + K2 := by
    dsimp only [K1, K2]
    nlinarith
  have hlog_ge1 : 1 ≤ Nat.log 2 (n + 2) := by nat_log
  have hle : K1 * Nat.log 2 (n + 2) + K2 ≤ (K1 + K2) * Nat.log 2 (n + 2) := by
    have : K2 ≤ K2 * Nat.log 2 (n + 2) := Nat.le_mul_of_pos_right K2 (by omega)
    nlinarith
  have hsq' := Nat.mul_le_mul (hF1.trans hle) (hF2.trans hle)
  have heq : ((K1 + K2) * Nat.log 2 (n + 2)) * ((K1 + K2) * Nat.log 2 (n + 2)) =
      (K1 + K2) ^ 2 * (Nat.log 2 (n + 2)) ^ 2 := by ring
  omega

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
  have hS : PolynomiallyBounded (fun n => (deg n + 1) ^ 2 * (sz n + 1)) :=
    ((hdeg.add (.const 1)).pow 2).mul (hsz.add (.const 1))
  have hW : PolynomiallyBounded (fun n => vars n + (deg n + 1) ^ 2 * (sz n + 1)) := hvars.add hS
  have hR : PolynomiallyBounded (fun n => Nat.log 2 (deg n + 1) + 1) :=
    ((hdeg.add (.const 1)).log 2).add (.const 1)
  have hWW := hW.add (hW.mul hW)
  have h1 := hWW.mul (((PolynomiallyBounded.const 3).mul hvars).add (.const 2))
  have h2 := (hR.mul hWW).mul (((PolynomiallyBounded.const 3).mul hS).add (.const 1))
  exact (((hdeg.add (.const 1)).mul (h1.add h2)).add hdeg).add (.const 2)

/-- **`VP` equals `O(log^2 n)`-depth polynomial-size arithmetic circuits**
[ValiantSkyumBerkowitzRackoff1983]. -/
theorem mem_VP_iff_exists_logSqDepth {K : Type u} [CommSemiring K] (f : PolynomialFamily K) :
    f ∈ VP K ↔
      f.IsPFamily ∧
      ∃ c : ∀ n, Circuit (arithSignature K) (f.vars n) 1,
        PolynomiallyBounded (fun n => (c n).size) ∧
        (∃ C : ℕ, ∀ n, (c n).depth ≤ C * (Nat.log 2 (n + 2)) ^ 2 + C) ∧
        ∀ n, (c n).polynomial 0 = f.poly n := by
  constructor
  · rintro ⟨⟨hvars, hdeg⟩, c, hc_sz, hc_poly⟩
    refine ⟨⟨hvars, hdeg⟩, ?_⟩
    have hdeg_c (n : ℕ) : ((c n).polynomial 0).totalDegree ≤ (f.poly n).totalDegree := by
      rw [hc_poly n]
    choose c' hc'_poly hc'_depth hc'_size using fun n =>
      exists_lowDepth_circuit_of_totalDegree_le (c n) (hdeg_c n)
    refine ⟨c', (polynomiallyBounded_vsbr_size hvars hdeg hc_sz).mono_of_le hc'_size, ?_,
      fun n => (hc'_poly n).trans (hc_poly n)⟩
    have hS : PolynomiallyBounded (fun n => ((f.poly n).totalDegree + 1) ^ 2 * ((c n).size + 1)) :=
      ((hdeg.add (.const 1)).pow 2).mul (hc_sz.add (.const 1))
    have hM : PolynomiallyBounded (fun n =>
        ((f.poly n).totalDegree + 1) ^ 2 * ((c n).size + 1) +
          f.vars n + (f.poly n).totalDegree + 2) :=
      ((hS.add hvars).add hdeg).add (.const 2)
    obtain ⟨C, hC⟩ :=
      exists_logSqDepth_bound (d := fun n => (f.poly n).totalDegree) hM (fun n => by omega)
    exact ⟨C, fun n => (hc'_depth n).trans (hC n)⟩
  · rintro ⟨hpf, c, hc_sz, -, hc_poly⟩
    exact ⟨hpf, c, hc_sz, hc_poly⟩

end Cslib.Circuits.Arithmetic.DepthReduction
