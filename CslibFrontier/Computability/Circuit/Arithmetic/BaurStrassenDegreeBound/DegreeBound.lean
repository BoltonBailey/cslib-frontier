/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.NonscalarCost
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.MapOp
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Basic

import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.Internal
import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.Internal.SmoothFiber
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Foundations.Data.MvPolynomial.TotalDegreeDimension
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strassen's graded subalgebra degree bound and smooth-fibre Bézout specialization

Proves nonscalar multiplication cost monotonicity under ring homomorphisms and projection
specializations, then formalizes Strassen's graded subalgebra method [Strassen1973]: the
degree-`t` slice `Program.graphPiece p t` has `K`-dimension at most
`2 ^ p.nonscalarMulCost * Nat.choose (t + n) n`, yielding `D ≤ 2 ^ c.nonscalarMulCost` from linear
independence over fields and integral domains as well as the smooth-fibre Bézout lower bound and
scalar-extension / `AlgebraicClosure` versions.

## Main definitions

* `Cslib.Circuits.Program.graphPiece`: the degree-`t` slice of Strassen's graded subalgebra
  inside `K[X][T]`.

## Main results

* `Cslib.Circuits.Program.nonscalarMulCost_mapOp_le`,
  `Cslib.Circuits.Circuit.nonscalarMulCost_mapOp_le`,
  `Cslib.Circuits.Circuit.nonscalarMulCost_comp_projectionCircuit_le`: nonscalar cost monotonicity.
* `Cslib.Circuits.Program.trace_mem_graphPiece_one`,
  `Cslib.Circuits.Circuit.polynomial_mem_graphPiece_one`,
  `Cslib.Circuits.Program.graphPiece_mul_mem`,
  `Cslib.Circuits.MvPolynomial.restrictTotalDegree_le_graphPiece`: closure properties of
  `Program.graphPiece`.
* `Cslib.Circuits.Program.graphPiece_finiteDimensional`,
  `Cslib.Circuits.Program.graphPiece_finrank_le`,
  `Cslib.Circuits.Circuit.graphPiece_finrank_le`: Strassen's subalgebra dimension bound.
* `Cslib.Circuits.Circuit.two_pow_nonscalarMulCost_ge_of_linearIndependent`,
  `Cslib.Circuits.Circuit.two_pow_nonscalarMulCost_ge_of_linearIndependent_domain`: Strassen's
  general degree lower bound over fields and integral domains.
* `Cslib.Circuits.Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost`,
  `Cslib.Circuits.Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost_outputs`,
  `Cslib.Circuits.Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost_baseChange`,
  `Cslib.Circuits.Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost_algebraicClosure`:
  smooth-fibre Bézout degree lower bounds.

## References

* [V. Strassen, *Die Berechnungskomplexität von elementarsymmetrischen Funktionen und von
  Interpolationskoeffizienten*][Strassen1973]
* [P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*,
  Chapter 8][BurgisserClausenShokrollahi1997]
-/

public section

open MvPolynomial

namespace Cslib.Circuits

open BaurStrassenDegreeBound.Internal

section NonscalarCost

variable {K : Type*} [CommSemiring K] {n g m : ℕ}

private theorem mulWire_mapOp {L : Type*} [CommSemiring L] (φ : K →+* L)
    (line : Line (arithSignature K) n g)
    (h₁ : (line.mapOp (ArithOp.map φ)).op = .mul) (h₂ : line.op = .mul) (idx : Fin 2) :
    Line.mulWire (line.mapOp (ArithOp.map φ)) h₁ idx = Line.mulWire line h₂ idx := by
  dsimp only [Line.mulWire, Line.mapOp]
  exact congrArg line.wires (Fin.ext rfl)

private theorem wirePoly_mapOp {L : Type*} [CommSemiring L] (φ : K →+* L)
    (p : Program (arithSignature K) n g) (w : Wire n g) :
    wirePoly (p.mapOp (ArithOp.map φ)) w = MvPolynomial.map φ (wirePoly p w) := by
  let c : Circuit (arithSignature K) n 1 := ⟨p, fun _ => w⟩
  exact Circuit.polynomial_mapOp_ringHom φ c 0

omit [CommSemiring K] in
private theorem mulWire_mapWires {n₁ n₂ g₁ g₂ : ℕ} (line : Line (arithSignature K) n₁ g₁)
    (wmap : Wire n₁ g₁ → Wire n₂ g₂) (h : line.op = .mul) (idx : Fin 2) :
    Line.mulWire (line.mapWires wmap) (by simpa using h) idx = wmap (Line.mulWire line h idx) := by
  dsimp only [Line.mulWire, Line.mapWires]
  exact congrArg (wmap ∘ line.wires) (Fin.ext rfl)

private theorem nonscalarMulCost_gate_le_of_imp {a b : ℕ} {P Q : Prop} [Decidable P] [Decidable Q]
    (hab : a ≤ b) (himp : P → Q) :
    a + (if P then 1 else 0) ≤ b + (if Q then 1 else 0) := by
  split_ifs with h1 h2
  · omega
  · exact absurd (himp h1) h2
  · omega
  · omega

/-- Mapping constants along a ring homomorphism cannot increase `Program.nonscalarMulCost`. -/
theorem Program.nonscalarMulCost_mapOp_le {L : Type*} [CommSemiring L] (φ : K →+* L)
    (p : Program (arithSignature K) n g) :
    (p.mapOp (ArithOp.map φ)).nonscalarMulCost ≤ p.nonscalarMulCost := by
  classical
  induction p with
  | empty => rfl
  | gate p line ih =>
    change ((p.mapOp (ArithOp.map φ)).gate (line.mapOp (ArithOp.map φ))).nonscalarMulCost ≤ _
    rw [Program.nonscalarMulCost_gate, Program.nonscalarMulCost_gate]
    refine nonscalarMulCost_gate_le_of_imp ih fun h1 => ?_
    rw [isNonscalarMulGate_gate_last_iff] at h1 ⊢
    obtain ⟨hop, hw0, hw1⟩ := h1
    have hop0 : line.op = .mul := by
      rcases line with ⟨op, wires⟩
      cases op <;> simp [Line.mapOp, ArithOp.map] at hop
      rfl
    have hwire (idx : Fin 2)
        (hw : wirePoly (p.mapOp (ArithOp.map φ))
          (Line.mulWire (line.mapOp (ArithOp.map φ)) hop idx) ∉
          Set.range (MvPolynomial.C : L → MvPolynomial (Fin n) L)) :
        wirePoly p (Line.mulWire line hop0 idx) ∉
          Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) := by
      rintro ⟨a, ha⟩
      apply hw
      rw [mulWire_mapOp φ line hop hop0 idx, wirePoly_mapOp, ← ha]
      exact ⟨φ a, (map_C φ a).symm⟩
    exact ⟨hop0, hwire 0 hw0, hwire 1 hw1⟩

/-- Mapping constants along a ring homomorphism cannot increase `nonscalarMulCost`. -/
theorem Circuit.nonscalarMulCost_mapOp_le {L : Type*} [CommSemiring L] (φ : K →+* L)
    (c : Circuit (arithSignature K) n m) :
    (c.mapOp (ArithOp.map φ)).nonscalarMulCost ≤ c.nonscalarMulCost :=
  c.program.nonscalarMulCost_mapOp_le φ

omit [CommSemiring K] in
private theorem mulCost_projectionCircuit (ρ : Fin m → Fin n ⊕ K) :
    (Arithmetic.projectionCircuit ρ).program.cost ArithOp.mulCost = 0 := by
  have hp : ∀ {r : ℕ} (f : Fin r → Circuit (arithSignature K) n 1),
      (∀ i, (f i).program.cost ArithOp.mulCost = 0) →
      (Circuit.pi f).program.cost ArithOp.mulCost = 0 := by
    intro r f hf
    induction r with
    | zero => simp [Circuit.pi]
    | succ r ih =>
      rw [Circuit.pi, Circuit.append, Program.cost_append, ih _ fun _ => hf _, hf]
  refine hp _ fun i => ?_
  rcases ρ i with _ | a
  · simp
  · rfl

private theorem wirePoly_append_appendedWire (p : Program (arithSignature K) n g)
    (feed : Fin m → Wire n g) {g₂ : ℕ} (q : Program (arithSignature K) m g₂)
    (w : Wire m g₂) :
    wirePoly (p.append feed q) (Program.appendedWire feed w) =
      MvPolynomial.aeval (fun i => wirePoly p (feed i)) (wirePoly q w) := by
  rw [wirePoly, Program.trace_append_appendedWire]
  let h : Homomorphism (arithInterpretationWith K MvPolynomial.C)
      (arithInterpretationWith K MvPolynomial.C) :=
    ⟨MvPolynomial.aeval (fun i => wirePoly p (feed i)), fun op args => by
      cases op <;> simp [arithInterpretationWith]⟩
  simpa [h, wirePoly, Function.comp_def] using (congrFun (q.map_trace h MvPolynomial.X) w).symm

private theorem nonscalarMulCost_append_le {g₁ g₂ : ℕ}
    (p : Program (arithSignature K) n g₁) (hp : p.cost ArithOp.mulCost = 0)
    (feed : Fin m → Wire n g₁) (q : Program (arithSignature K) m g₂) :
    (p.append feed q).nonscalarMulCost ≤ q.nonscalarMulCost := by
  classical
  induction q with
  | empty =>
    simp [Program.append, Nat.eq_zero_of_le_zero (hp ▸ p.nonscalarMulCost_le_mulCost)]
  | gate q line ih =>
    rw [Program.append, Program.nonscalarMulCost_gate, Program.nonscalarMulCost_gate]
    refine nonscalarMulCost_gate_le_of_imp ih fun h1 => ?_
    rw [isNonscalarMulGate_gate_last_iff] at h1 ⊢
    obtain ⟨hop, hw0, hw1⟩ := h1
    have hwire (idx : Fin 2)
        (hw : wirePoly (p.append feed q)
          (Line.mulWire (line.mapWires (Program.appendedWire feed)) hop idx) ∉
          Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)) :
        wirePoly q (Line.mulWire line hop idx) ∉
          Set.range (MvPolynomial.C : K → MvPolynomial (Fin m) K) := by
      rintro ⟨a, ha⟩
      apply hw
      rw [mulWire_mapWires line (Program.appendedWire feed) hop idx,
        wirePoly_append_appendedWire]
      exact ⟨a, by rw [← ha, aeval_C, MvPolynomial.algebraMap_eq]⟩
    exact ⟨hop, hwire 0 hw0, hwire 1 hw1⟩

/-- Composing with a projection specialization cannot increase `nonscalarMulCost`. -/
theorem Circuit.nonscalarMulCost_comp_projectionCircuit_le {r : ℕ}
    (c : Circuit (arithSignature K) m r) (ρ : Fin m → Fin n ⊕ K) :
    (c.comp (Arithmetic.projectionCircuit ρ)).nonscalarMulCost ≤ c.nonscalarMulCost :=
  nonscalarMulCost_append_le _ (mulCost_projectionCircuit ρ) _ c.program

end NonscalarCost

section StrassenDegreeBound

variable {K : Type*} [CommRing K] {n g m : ℕ}

private def Program.nonscalarMulSet (p : Program (arithSignature K) n g) :
    Set (MvPolynomial (Fin n) K) :=
  { f | f = 1 ∨ (∃ i : Fin n, f = X i) ∨
    ∃ k : Fin g, p.IsNonscalarMulGate k ∧ f = wirePoly p (.gate k) }

private noncomputable def setGraphSubalgebra (G : Set (MvPolynomial (Fin n) K)) :
    Subalgebra K (Polynomial (MvPolynomial (Fin n) K)) :=
  Algebra.adjoin K (Polynomial.monomial 1 '' G)

private noncomputable def setGraphPiece (G : Set (MvPolynomial (Fin n) K)) (t : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) where
  carrier := { f | Polynomial.monomial t f ∈ setGraphSubalgebra G }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change Polynomial.monomial t (a + b) ∈ setGraphSubalgebra G
    rw [map_add (Polynomial.monomial t)]
    exact Subalgebra.add_mem _ ha hb
  smul_mem' a {f} hf := by
    change Polynomial.monomial t (a • f) ∈ setGraphSubalgebra G
    have hsm : Polynomial.monomial t (a • f) = a • Polynomial.monomial t f := by
      ext k
      simp [Polynomial.coeff_monomial]
    rw [hsm]
    exact Subalgebra.smul_mem _ hf a

/-- The `T`-degree-`t` slice of Strassen's graded subalgebra for `p`, as a `K`-submodule of
`MvPolynomial (Fin n) K`. -/
noncomputable def Program.graphPiece (p : Program (arithSignature K) n g) (t : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  setGraphPiece p.nonscalarMulSet t

private theorem setGraphPiece_mono {G₁ G₂ : Set (MvPolynomial (Fin n) K)} (h : G₁ ⊆ G₂) (t : ℕ) :
    setGraphPiece G₁ t ≤ setGraphPiece G₂ t := fun _ hf =>
  Algebra.adjoin_mono (Set.image_mono h) hf

private theorem mul_mem_setGraphPiece {G : Set (MvPolynomial (Fin n) K)} {a b : ℕ}
    {f g : MvPolynomial (Fin n) K} (hf : f ∈ setGraphPiece G a) (hg : g ∈ setGraphPiece G b) :
    f * g ∈ setGraphPiece G (a + b) := by
  change Polynomial.monomial (a + b) (f * g) ∈ setGraphSubalgebra G
  rw [← Polynomial.monomial_mul_monomial]
  exact Subalgebra.mul_mem _ hf hg

private theorem setGraphPiece_le_add {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G)
    {a b : ℕ} (hab : a ≤ b) : setGraphPiece G a ≤ setGraphPiece G b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    intro f hf
    have h1' : (1 : MvPolynomial (Fin n) K) ∈ setGraphPiece G 1 :=
      Algebra.subset_adjoin ⟨1, h1, rfl⟩
    simpa only [mul_one, Nat.add_assoc] using mul_mem_setGraphPiece (ih hf) h1'

private theorem trace_gate_mem_graphPiece_one (p : Program (arithSignature K) n g) (k : Fin g)
    (ih : ∀ a, wirePoly p ((p.lines k).wires a) ∈ p.graphPiece 1) :
    wirePoly p (.gate k) ∈ p.graphPiece 1 := by
  rw [wirePoly, Program.trace_gate]
  rcases hline : p.lines k with ⟨op, wires⟩
  rw [hline] at ih
  cases op with
  | const a =>
    have h1 : (1 : MvPolynomial (Fin n) K) ∈ p.graphPiece 1 :=
      Algebra.subset_adjoin ⟨1, Or.inl rfl, rfl⟩
    change C a ∈ p.graphPiece 1
    rw [← mul_one (C a), ← smul_eq_C_mul]
    exact Submodule.smul_mem _ a h1
  | add => exact Submodule.add_mem _ (ih 0) (ih 1)
  | mul =>
    classical
    change wirePoly p (wires 0) * wirePoly p (wires 1) ∈ p.graphPiece 1
    by_cases hc0 : wirePoly p (wires 0) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
    · rcases hc0 with ⟨a0, ha0⟩
      rw [← ha0, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ a0 (ih 1)
    · by_cases hc1 : wirePoly p (wires 1) ∈ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)
      · rcases hc1 with ⟨a1, ha1⟩
        rw [mul_comm, ← ha1, ← smul_eq_C_mul]
        exact Submodule.smul_mem _ a1 (ih 0)
      · have hns : p.IsNonscalarMulGate k := by
          unfold Program.IsNonscalarMulGate
          rw [hline]
          exact ⟨rfl, hc0, hc1⟩
        have heq : wirePoly p (wires 0) * wirePoly p (wires 1) = wirePoly p (.gate k) := by
          symm
          rw [wirePoly, Program.trace_gate, hline]
          rfl
        rw [heq]
        exact Algebra.subset_adjoin ⟨wirePoly p (.gate k), Or.inr (Or.inr ⟨k, hns, rfl⟩), rfl⟩

/-- Every wire of an arithmetic program computes a polynomial in `p.graphPiece 1`. -/
theorem Program.trace_mem_graphPiece_one (p : Program (arithSignature K) n g) (w : Wire n g) :
    p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w ∈ p.graphPiece 1 := by
  change wirePoly p w ∈ p.graphPiece 1
  refine p.wire_induction (P := fun w => wirePoly p w ∈ p.graphPiece 1)
    (fun i => Algebra.subset_adjoin ⟨X i, Or.inr (Or.inl ⟨i, rfl⟩), rfl⟩)
    (fun k ih => trace_gate_mem_graphPiece_one p k ih) w

/-- Every output polynomial of a circuit `c` lies in `c.program.graphPiece 1`. -/
theorem Circuit.polynomial_mem_graphPiece_one (c : Circuit (arithSignature K) n m) (j : Fin m) :
    c.polynomial j ∈ c.program.graphPiece 1 :=
  c.program.trace_mem_graphPiece_one (c.outputs j)

/-- Multiplying an element of `p.graphPiece a` by an element of `p.graphPiece b` lands in
`p.graphPiece (a + b)`. -/
theorem Program.graphPiece_mul_mem (p : Program (arithSignature K) n g) {a b : ℕ}
    {f h : MvPolynomial (Fin n) K} (hf : f ∈ p.graphPiece a) (hh : h ∈ p.graphPiece b) :
    f * h ∈ p.graphPiece (a + b) :=
  mul_mem_setGraphPiece hf hh

private theorem pow_mem_setGraphPiece {G : Set (MvPolynomial (Fin n) K)}
    {f : MvPolynomial (Fin n) K} (hf : f ∈ setGraphPiece G 1) (k : ℕ) :
    f ^ k ∈ setGraphPiece G k := by
  induction k with
  | zero =>
    change Polynomial.monomial 0 (1 : MvPolynomial (Fin n) K) ∈ setGraphSubalgebra G
    simp
  | succ k ih =>
    rw [pow_succ]
    exact mul_mem_setGraphPiece ih hf

private theorem prod_pow_mem_graphPiece (p : Program (arithSignature K) n g)
    (f : Fin n → MvPolynomial (Fin n) K) (hf : ∀ i, f i ∈ p.graphPiece 1) (β : Fin n → ℕ) :
    (∏ i : Fin n, f i ^ β i) ∈ p.graphPiece (∑ i : Fin n, β i) := by
  suffices hsub : ∀ s : Finset (Fin n),
      (∏ i ∈ s, f i ^ β i) ∈ p.graphPiece (∑ i ∈ s, β i) from hsub Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    change Polynomial.monomial 0 (1 : MvPolynomial (Fin n) K) ∈ setGraphSubalgebra p.nonscalarMulSet
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_setGraphPiece (pow_mem_setGraphPiece (hf i) (β i)) ih

/-- Every polynomial of total degree at most `t` lies in `p.graphPiece t`. -/
theorem MvPolynomial.restrictTotalDegree_le_graphPiece (p : Program (arithSignature K) n g)
    (t : ℕ) : MvPolynomial.restrictTotalDegree (Fin n) K t ≤ p.graphPiece t := by
  have h1 : (1 : MvPolynomial (Fin n) K) ∈ p.nonscalarMulSet := Or.inl rfl
  have hX (i : Fin n) : X i ∈ p.graphPiece 1 :=
    Algebra.subset_adjoin ⟨X i, Or.inr (Or.inl ⟨i, rfl⟩), rfl⟩
  rw [MvPolynomial.restrictTotalDegree, MvPolynomial.restrictSupport_eq_span, Submodule.span_le,
    Set.image_subset_iff]
  rintro d (hd : (d.sum fun _ e => e) ≤ t)
  change monomial d (1 : K) ∈ p.graphPiece t
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact setGraphPiece_le_add h1 ((Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl) ▸ hd)
    (prod_pow_mem_graphPiece p X hX d)

end StrassenDegreeBound

section FinrankBounds

variable {K : Type*} {n g m : ℕ}

private theorem mem_setGraphPiece_of_mem_setGraphSubalgebra {K : Type*} [CommRing K]
    {G : Set (MvPolynomial (Fin n) K)}
    {q : Polynomial (MvPolynomial (Fin n) K)} (hq : q ∈ setGraphSubalgebra G) (t : ℕ) :
    q.coeff t ∈ setGraphPiece G t := by
  change Polynomial.monomial t (q.coeff t) ∈ setGraphSubalgebra G
  revert t
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩
    intro t
    by_cases ht : t = 1
    · subst ht
      simpa [setGraphSubalgebra] using
        Algebra.subset_adjoin (R := K) (s := Polynomial.monomial 1 '' G) ⟨g, hg, rfl⟩
    · simp [Polynomial.coeff_monomial, Ne.symm ht]
  | algebraMap a =>
    intro t
    by_cases ht : t = 0
    · subst ht
      have h0 : (algebraMap K (Polynomial (MvPolynomial (Fin n) K)) a).coeff 0 =
          algebraMap K (MvPolynomial (Fin n) K) a := by
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
            (Polynomial (MvPolynomial (Fin n) K)), Polynomial.algebraMap_eq,
          Polynomial.coeff_C_zero]
      rw [h0, Polynomial.monomial_zero_left, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
          (Polynomial (MvPolynomial (Fin n) K))]
      exact (setGraphSubalgebra G).algebraMap_mem a
    · rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
          (Polynomial (MvPolynomial (Fin n) K)), Polynomial.algebraMap_eq]
      simp [Polynomial.coeff_C_of_ne_zero ht]
  | add _ _ _ _ ihp ihq =>
    intro t
    rw [Polynomial.coeff_add, map_add (Polynomial.monomial t)]
    exact Subalgebra.add_mem _ (ihp t) (ihq t)
  | mul _ _ _ _ ihp ihq =>
    intro t
    rw [Polynomial.coeff_mul, map_sum (Polynomial.monomial t)]
    refine Subalgebra.sum_mem _ fun ab hab => ?_
    rw [← Finset.mem_antidiagonal.mp hab, ← Polynomial.monomial_mul_monomial]
    exact Subalgebra.mul_mem _ (ihp ab.1) (ihq ab.2)

private theorem baseSetGraphPiece_le_restrictTotalDegree {K : Type*} [CommRing K] (n t : ℕ) :
    setGraphPiece (insert (1 : MvPolynomial (Fin n) K) (Set.range X)) t ≤
      MvPolynomial.restrictTotalDegree (Fin n) K t := by
  intro f hf
  rw [MvPolynomial.mem_restrictTotalDegree]
  suffices h : ∀ q ∈ setGraphSubalgebra (insert (1 : MvPolynomial (Fin n) K) (Set.range X)),
      ∀ r : ℕ, (q.coeff r).totalDegree ≤ r by
    simpa using h _ hf t
  intro q hq
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩
    intro r
    by_cases hr : r = 1
    · subst hr
      rw [Polynomial.coeff_monomial_same]
      rcases hg with rfl | ⟨i, rfl⟩
      · simp
      · total_degree
    · simp [Polynomial.coeff_monomial, hr]
  | algebraMap a =>
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
        (Polynomial (MvPolynomial (Fin n) K)), Polynomial.algebraMap_eq]
    by_cases hr : r = 0
    · subst hr
      simp [MvPolynomial.algebraMap_eq]
    · simp [Polynomial.coeff_C_of_ne_zero hr]
  | add _ _ _ _ ih1 ih2 =>
    intro r
    rw [Polynomial.coeff_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (ih1 r) (ih2 r))
  | mul _ _ _ _ ih1 ih2 =>
    intro r
    rw [Polynomial.coeff_mul]
    total_degree

private theorem setGraphPiece_base_finrank_le (K : Type*) [Field K] (n t : ℕ) :
    FiniteDimensional K (setGraphPiece (insert (1 : MvPolynomial (Fin n) K) (Set.range X)) t) ∧
      Module.finrank K (setGraphPiece (insert (1 : MvPolynomial (Fin n) K) (Set.range X)) t) ≤
        Nat.choose (t + n) n := by
  have hle := (MvPolynomial.finrank_restrictTotalDegree (Fin n) K t).le
  rw [Fintype.card_fin] at hle
  have hsub := baseSetGraphPiece_le_restrictTotalDegree (K := K) n t
  exact ⟨Submodule.finiteDimensional_of_le hsub, (Submodule.finrank_mono hsub).trans hle⟩

private theorem mem_setGraphSubalgebra_insert {K : Type*} [CommRing K]
    {G : Set (MvPolynomial (Fin n) K)} (v : MvPolynomial (Fin n) K)
    {q : Polynomial (MvPolynomial (Fin n) K)} (hq : q ∈ setGraphSubalgebra (insert v G)) :
    ∃ P : Polynomial (setGraphSubalgebra G),
      Polynomial.aeval (Polynomial.monomial 1 v) P = q := by
  have hsub : setGraphSubalgebra (insert v G) =
      (Algebra.adjoin (setGraphSubalgebra G) {Polynomial.monomial 1 v}).restrictScalars K := by
    unfold setGraphSubalgebra
    rw [Set.image_insert_eq, Set.insert_eq, Set.union_comm, Algebra.adjoin_union_eq_adjoin_adjoin]
  rw [hsub, Subalgebra.mem_restrictScalars, Algebra.adjoin_singleton_eq_range_aeval] at hq
  exact hq

private abbrev SetGraphSlice {K : Type*} [CommRing K] {n : ℕ}
    (G : Set (MvPolynomial (Fin n) K)) (r : ℕ) :=
  Π j : Fin (r + 1), setGraphPiece G (r - j)

private noncomputable def setGraphEvalMap (K : Type*) [Field K] {n : ℕ}
    (G : Set (MvPolynomial (Fin n) K)) (v : MvPolynomial (Fin n) K) (t : ℕ) :
    SetGraphSlice G t →ₗ[K] setGraphPiece (insert v G) t where
  toFun a :=
    ⟨∑ j : Fin (t + 1), (a j : MvPolynomial (Fin n) K) * v ^ (j : ℕ), by
      refine Submodule.sum_mem _ fun j _ => ?_
      have haj : (a j : MvPolynomial (Fin n) K) ∈ setGraphPiece (insert v G) (t - j) :=
        setGraphPiece_mono (Set.subset_insert v G) _ (a j).property
      have hv1 : v ∈ setGraphPiece (insert v G) 1 :=
        Algebra.subset_adjoin ⟨v, Set.mem_insert v G, rfl⟩
      have hmul := mul_mem_setGraphPiece haj (pow_mem_setGraphPiece hv1 j)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)] at hmul⟩
  map_add' a b := Subtype.ext <| by
    change ∑ j : Fin (t + 1), ↑((a + b) j) * v ^ (j : ℕ) = _
    sum_ring [Pi.add_apply, Submodule.coe_add]
  map_smul' r a := Subtype.ext <| by
    change ∑ j : Fin (t + 1), ↑((r • a) j) * v ^ (j : ℕ) =
      r • ∑ j : Fin (t + 1), ↑(a j) * v ^ (j : ℕ)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, SetLike.val_smul, smul_mul_assoc]

private theorem setGraphEvalMap_surjective (K : Type*) [Field K] {n : ℕ}
    (G : Set (MvPolynomial (Fin n) K)) (v : MvPolynomial (Fin n) K) (t : ℕ) :
    Function.Surjective (setGraphEvalMap K G v t) := by
  rintro ⟨h, hh⟩
  obtain ⟨P, hP⟩ := mem_setGraphSubalgebra_insert v hh
  let N := max t P.natDegree + 1
  have hsum : Polynomial.monomial t h =
      ∑ j ∈ Finset.range N, (P.coeff j : Polynomial _) * (Polynomial.monomial 1 v) ^ j := by
    rw [← hP, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right t P.natDegree))]
    exact Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _
  refine ⟨fun j => ⟨(P.coeff j : Polynomial _).coeff (t - j),
    mem_setGraphPiece_of_mem_setGraphSubalgebra (P.coeff j).property _⟩, Subtype.ext ?_⟩
  change ∑ j : Fin (t + 1), (P.coeff j : Polynomial _).coeff (t - j) * v ^ (j : ℕ) = h
  have hcoeff := congrArg (fun q : Polynomial (MvPolynomial (Fin n) K) => q.coeff t) hsum
  simp only [Polynomial.coeff_monomial_same, Polynomial.finsetSum_coeff] at hcoeff
  rw [hcoeff]
  have hterm (j : ℕ) :
      ((P.coeff j : Polynomial (MvPolynomial (Fin n) K)) *
          Polynomial.monomial 1 v ^ j).coeff t =
        if j ≤ t then (P.coeff j : Polynomial _).coeff (t - j) * v ^ j else 0 := by
    rw [Polynomial.monomial_pow, one_mul, ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc,
      Polynomial.coeff_mul_X_pow']
    split_ifs
    · rw [Polynomial.coeff_mul_C]
    · rfl
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j => (P.coeff j : Polynomial _).coeff (t - j) * v ^ j)]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left t P.natDegree)))]
  · exact Finset.sum_congr rfl fun j hj => by simp [Nat.le_of_lt_succ (Finset.mem_range.mp hj)]
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [show ¬ j ≤ t by omega]

private noncomputable def setGraphShiftPoly {K : Type*} [CommRing K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} {t : ℕ} :
    SetGraphSlice G t →ₗ[K] Polynomial (MvPolynomial (Fin n) K) where
  toFun b := ∑ j : Fin (t + 1), Polynomial.C (b j : MvPolynomial (Fin n) K) * Polynomial.X ^ (j : ℕ)
  map_add' b₁ b₂ := by
    simp only [Pi.add_apply, Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r b := by
    simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_mul_assoc, Polynomial.smul_C]

private theorem setGraphShiftPoly_coeff {K : Type*} [CommRing K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} {t : ℕ} (b : SetGraphSlice G t) (r : ℕ) :
    (setGraphShiftPoly b).coeff r =
      if hr : r < t + 1 then (b ⟨r, hr⟩ : MvPolynomial (Fin n) K) else 0 := by
  simp only [setGraphShiftPoly, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  split_ifs with hr
  · rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro j _ hj
      simp [show r ≠ (j : ℕ) from fun h => hj (Fin.ext h.symm)]
    · exact fun hmem => absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp [show r ≠ (j : ℕ) from fun h => hr (h ▸ j.isLt)]

private noncomputable def setGraphShiftMap (K : Type*) [Field K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G) {v : MvPolynomial (Fin n) K}
    (hv : v ∈ setGraphPiece G 2) (t : ℕ) :
    SetGraphSlice G t →ₗ[K] SetGraphSlice G (t + 2) where
  toFun b k :=
    ⟨(setGraphShiftPoly b * (Polynomial.X - Polynomial.C v)).coeff k, by
      rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
      refine Submodule.sub_mem _ ?_ ?_
      · cases hk : (k : ℕ) with
        | zero =>
          rw [Polynomial.coeff_mul_X_zero]
          exact Submodule.zero_mem _
        | succ m =>
          rw [Polynomial.coeff_mul_X, setGraphShiftPoly_coeff]
          split_ifs with hm
          · exact setGraphPiece_le_add h1 (show t - m ≤ t + 2 - (m + 1) by omega)
              (b ⟨m, hm⟩).property
          · exact Submodule.zero_mem _
      · rw [setGraphShiftPoly_coeff]
        split_ifs with hk
        · have hmul := mul_mem_setGraphPiece (b ⟨k, hk⟩).property hv
          rwa [show t - (k : ℕ) + 2 = (t + 2) - (k : ℕ) by omega] at hmul
        · rw [zero_mul]
          exact Submodule.zero_mem _⟩
  map_add' b₁ b₂ := funext fun k => Subtype.ext <| by
    simp only [map_add, add_mul, Polynomial.coeff_add, Pi.add_apply, Submodule.coe_add]
  map_smul' r b := funext fun k => Subtype.ext <| by
    simp only [map_smul, smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply, Pi.smul_apply,
      SetLike.val_smul, RingHom.id_apply]

private theorem setGraphShiftMap_spec (K : Type*) [Field K] {n : ℕ}
    {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G) {v : MvPolynomial (Fin n) K}
    (hv : v ∈ setGraphPiece G 2) (t : ℕ) :
    LinearMap.range (setGraphShiftMap K h1 hv t) ≤
        LinearMap.ker (setGraphEvalMap K G v (t + 2)) ∧
      Function.Injective (setGraphShiftMap K h1 hv t) := by
  have hdeg (b : SetGraphSlice G t) :
      (setGraphShiftPoly b * (Polynomial.X - Polynomial.C v)).natDegree < t + 3 := by
    have hP_deg : (setGraphShiftPoly b).natDegree ≤ t := by
      dsimp only [setGraphShiftPoly, LinearMap.coe_mk, AddHom.coe_mk]
      nat_degree
    have hX_deg : (Polynomial.X - Polynomial.C v).natDegree ≤ 1 := by nat_degree
    exact lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP_deg hX_deg))
      (by omega)
  constructor
  · rintro _ ⟨b, rfl⟩
    rw [LinearMap.mem_ker]
    ext1
    simp only [setGraphEvalMap, setGraphShiftMap, LinearMap.coe_mk, AddHom.coe_mk,
      ZeroMemClass.coe_zero]
    trans ∑ k ∈ Finset.range (t + 3),
      (setGraphShiftPoly b * (Polynomial.X - Polynomial.C v)).coeff k * v ^ k
    · exact Fin.sum_univ_eq_sum_range
        (fun k => (setGraphShiftPoly b * (Polynomial.X - Polynomial.C v)).coeff k * v ^ k) (t + 3)
    · rw [← Polynomial.eval_eq_sum_range' (hdeg b)]
      simp
  · rw [injective_iff_map_eq_zero]
    intro b hb
    have hzero : setGraphShiftPoly b * (Polynomial.X - Polynomial.C v) = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      change (setGraphShiftPoly b * (Polynomial.X - Polynomial.C v)).coeff k =
        (0 : Polynomial (MvPolynomial (Fin n) K)).coeff k
      rw [Polynomial.coeff_zero]
      by_cases hk : k < t + 3
      · exact congrArg Subtype.val (congrFun hb ⟨k, hk⟩)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hdeg b) (not_lt.mp hk))
    have hP0 : setGraphShiftPoly b = 0 :=
      (mul_eq_zero.mp hzero).resolve_right (Polynomial.X_sub_C_ne_zero v)
    funext j
    have hc := congrArg (fun p : Polynomial (MvPolynomial (Fin n) K) => p.coeff j) hP0
    simp only [Polynomial.coeff_zero, setGraphShiftPoly_coeff, j.isLt, ↓reduceDIte, Fin.eta] at hc
    exact Subtype.ext (hc.trans Submodule.coe_zero.symm)

private theorem setGraphPiece_insert_finrank_le (K : Type*) [Field K]
    {G : Set (MvPolynomial (Fin n) K)} (h1 : (1 : _) ∈ G) {v : MvPolynomial (Fin n) K}
    (hv : v ∈ setGraphPiece G 2)
    (hG : ∀ t, FiniteDimensional K (setGraphPiece G t)) (t : ℕ) :
    FiniteDimensional K (setGraphPiece (insert v G) t) ∧
      Module.finrank K (setGraphPiece (insert v G) t) ≤
        Module.finrank K (setGraphPiece G t) +
          if t = 0 then 0 else Module.finrank K (setGraphPiece G (t - 1)) := by
  let Φ := setGraphEvalMap K G v t
  have hsurj : Function.Surjective Φ := setGraphEvalMap_surjective K G v t
  have _ (r : ℕ) : FiniteDimensional K (setGraphPiece G r) := hG r
  have _ (r : ℕ) : FiniteDimensional K (SetGraphSlice G r) := Module.Finite.pi
  refine ⟨Module.Finite.of_surjective Φ hsurj, ?_⟩
  have hfin_W (r : ℕ) : Module.finrank K (SetGraphSlice G r) = ∑ j : Fin (r + 1),
      Module.finrank K (setGraphPiece G (r - j)) :=
    Module.finrank_pi_fintype (R := K)
  have hrn : Module.finrank K (setGraphPiece (insert v G) t) + Module.finrank K (LinearMap.ker Φ) =
      Module.finrank K (SetGraphSlice G t) := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
  cases t with
  | zero =>
    have hW0 : Module.finrank K (SetGraphSlice G 0) = Module.finrank K (setGraphPiece G 0) := by
      simp [hfin_W]
    omega
  | succ t =>
    cases t with
    | zero =>
      have hW1 : Module.finrank K (SetGraphSlice G 1) =
          Module.finrank K (setGraphPiece G 1) + Module.finrank K (setGraphPiece G 0) := by
        rw [hfin_W, Fin.sum_univ_two]
        simp [add_comm]
      change Module.finrank K (setGraphPiece (insert v G) 1) ≤
        Module.finrank K (setGraphPiece G 1) + Module.finrank K (setGraphPiece G 0)
      change Module.finrank K (setGraphPiece (insert v G) 1) +
        Module.finrank K (LinearMap.ker Φ) = Module.finrank K (SetGraphSlice G 1) at hrn
      omega
    | succ t =>
      obtain ⟨hΨ_ker, hΨ_inj⟩ := setGraphShiftMap_spec K h1 hv t
      have hker : Module.finrank K (SetGraphSlice G t) ≤ Module.finrank K (LinearMap.ker Φ) :=
        (LinearEquiv.ofInjective _ hΨ_inj).finrank_eq.trans_le (Submodule.finrank_mono hΨ_ker)
      have hWt : Module.finrank K (SetGraphSlice G (t + 2)) =
          Module.finrank K (setGraphPiece G (t + 2)) + Module.finrank K (setGraphPiece G (t + 1)) +
            Module.finrank K (SetGraphSlice G t) := by
        rw [hfin_W (t + 2), Fin.sum_univ_succ, Fin.sum_univ_succ, hfin_W t]
        have hsum_eq : ∑ j : Fin (t + 1),
            Module.finrank K (setGraphPiece G (t + 2 - (j.succ.succ : ℕ))) =
            ∑ j : Fin (t + 1), Module.finrank K (setGraphPiece G (t - j)) :=
          Finset.sum_congr rfl fun j _ => congrArg (fun r => Module.finrank K (setGraphPiece G r))
            (by simp)
        rw [hsum_eq]
        change Module.finrank K (setGraphPiece G (t + 2)) +
          (Module.finrank K (setGraphPiece G (t + 1)) + _) = _
        omega
      change Module.finrank K (setGraphPiece (insert v G) (t + 2)) ≤
        Module.finrank K (setGraphPiece G (t + 2)) + Module.finrank K (setGraphPiece G (t + 1))
      change Module.finrank K (setGraphPiece (insert v G) (t + 2)) +
        Module.finrank K (LinearMap.ker Φ) = Module.finrank K (SetGraphSlice G (t + 2)) at hrn
      omega

private theorem nonscalarMulSet_gate {K : Type*} [CommRing K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (line : Line (arithSignature K) n g) :
    (p.gate line).nonscalarMulSet =
      letI := Classical.propDecidable
      if (p.gate line).IsNonscalarMulGate (Fin.last g) then
        insert (wirePoly (p.gate line) (.gate (Fin.last g))) p.nonscalarMulSet
      else p.nonscalarMulSet := by
  classical
  ext f
  have hmem : f ∈ (p.gate line).nonscalarMulSet ↔
      ((p.gate line).IsNonscalarMulGate (Fin.last g) ∧
        f = wirePoly (p.gate line) (.gate (Fin.last g))) ∨ f ∈ p.nonscalarMulSet := by
    simp only [Program.nonscalarMulSet, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨i, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
      · refine k.lastCases (fun hk => Or.inl ⟨hk, rfl⟩) (fun k hk => ?_) hk
        exact Or.inr (Or.inr (Or.inr ⟨k,
          (p.isNonscalarMulGate_gate_castSucc line k).mp hk,
          wirePoly_gate_castSucc p line (.gate k)⟩))
    · rintro (⟨hns, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact Or.inr (Or.inr ⟨Fin.last g, hns, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨k.castSucc,
          (p.isNonscalarMulGate_gate_castSucc line k).mpr hk,
          (wirePoly_gate_castSucc p line (.gate k)).symm⟩)
  split_ifs with hns <;> simp [hmem, hns]

private theorem graphPiece_finite_and_finrank_le (K : Type*) [Field K] :
    ∀ {g : ℕ} (p : Program (arithSignature K) n g) (t : ℕ),
      FiniteDimensional K (p.graphPiece t) ∧
        Module.finrank K (p.graphPiece t) ≤ 2 ^ p.nonscalarMulCost * Nat.choose (t + n) n := by
  intro g p
  induction p with
  | empty =>
    intro t
    have hG : (Program.empty : Program (arithSignature K) n 0).nonscalarMulSet =
        insert (1 : MvPolynomial (Fin n) K) (Set.range X) := by
      ext f
      simp [Program.nonscalarMulSet, eq_comm]
    rw [Program.graphPiece, hG, Program.nonscalarMulCost_empty, pow_zero, one_mul]
    exact setGraphPiece_base_finrank_le K n t
  | @gate g p line ih =>
    intro t
    classical
    rw [Program.graphPiece, nonscalarMulSet_gate, Program.nonscalarMulCost_gate]
    by_cases hns : (p.gate line).IsNonscalarMulGate (Fin.last g)
    · rw [ite_eq_left hns, ite_eq_left hns]
      obtain ⟨hop, -, -⟩ := (isNonscalarMulGate_gate_last_iff p line).mp hns
      set v := wirePoly (p.gate line) (.gate (Fin.last g))
      have hv_mul : v = wirePoly p (line.mulWire hop 0) * wirePoly p (line.mulWire hop 1) := by
        dsimp only [v]
        rw [wirePoly_gate_last]
        rcases line with ⟨op, wires⟩
        cases op <;> simp at hop
        rfl
      have hv2 : v ∈ p.graphPiece 2 :=
        hv_mul ▸ p.graphPiece_mul_mem (p.trace_mem_graphPiece_one _) (p.trace_mem_graphPiece_one _)
      have hstep := setGraphPiece_insert_finrank_le K (Or.inl rfl) hv2 (fun r => (ih r).1) t
      refine ⟨hstep.1, hstep.2.trans ?_⟩
      rw [pow_succ']
      have hterm2 : (if t = 0 then 0 else Module.finrank K (p.graphPiece (t - 1))) ≤
          2 ^ p.nonscalarMulCost * Nat.choose (t + n) n := by
        split_ifs with ht
        · exact Nat.zero_le _
        · exact (ih (t - 1)).2.trans
            (Nat.mul_le_mul_left _ (Nat.choose_le_choose n (by omega)))
      have hadd := Nat.add_le_add (ih t).2 hterm2
      change Module.finrank K (p.graphPiece t) +
        (if t = 0 then 0 else Module.finrank K (p.graphPiece (t - 1))) ≤ _
      linarith
    · rw [ite_eq_right hns, ite_eq_right hns, add_zero]
      exact ih t

/-- Every degree-`t` slice `p.graphPiece t` is finite-dimensional over a field `K`. -/
theorem Program.graphPiece_finiteDimensional [Field K] (p : Program (arithSignature K) n g)
    (t : ℕ) : FiniteDimensional K (p.graphPiece t) :=
  (graphPiece_finite_and_finrank_le K p t).1

/-- **Strassen's subalgebra dimension bound** [Strassen1973]: the degree-`t` slice of the
subalgebra generated by `p`'s nonscalar multiplications has dimension at most
`2 ^ p.nonscalarMulCost * Nat.choose (t + n) n`. -/
theorem Program.graphPiece_finrank_le [Field K] (p : Program (arithSignature K) n g) (t : ℕ) :
    Module.finrank K (p.graphPiece t) ≤ 2 ^ p.nonscalarMulCost * Nat.choose (t + n) n :=
  (graphPiece_finite_and_finrank_le K p t).2

/-- Circuit form of `Program.graphPiece_finrank_le`. -/
theorem Circuit.graphPiece_finrank_le [Field K] (c : Circuit (arithSignature K) n m) (t : ℕ) :
    Module.finrank K (c.program.graphPiece t) ≤ 2 ^ c.nonscalarMulCost * Nat.choose (t + n) n :=
  c.program.graphPiece_finrank_le t

private theorem pow_add_le_pow_add_mul (M K : ℕ) :
    ∀ n : ℕ, (M + K) ^ (n + 1) ≤ M ^ (n + 1) + (n + 1) * K * (M + K) ^ n
  | 0 => by simp
  | n + 1 => by
    have hM := Nat.mul_le_mul_left M (pow_add_le_pow_add_mul M K n)
    have hstep := Nat.mul_le_mul_left ((n + 1) * K)
      (Nat.mul_le_mul_right ((M + K) ^ n) (Nat.le_add_right M K))
    rw [pow_succ' (M + K) (n + 1), pow_succ' M (n + 1)]
    rw [← pow_succ' (M + K) n] at hstep
    nlinarith

private theorem pow_le_add_descFactorial (M n : ℕ) : M ^ n ≤ (M + n).descFactorial n := by
  suffices h : ∀ k ≤ n, M ^ k ≤ (M + n).descFactorial k from h n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

private theorem le_two_pow_of_choose_ineq {D s C n : ℕ}
    (h : ∀ M : ℕ, D * Nat.choose (M + n) n ≤ 2 ^ s * Nat.choose (M + C + n) n) :
    D ≤ 2 ^ s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h 0
  let K := C + n
  let M := (2 ^ s + 1) * n * K + 1
  have hpow : D * M ^ n ≤ 2 ^ s * (M + K) ^ n := by
    calc
      D * M ^ n ≤ D * (M + n).descFactorial n :=
        Nat.mul_le_mul_left D (pow_le_add_descFactorial M n)
      _ = n.factorial * (D * Nat.choose (M + n) n) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        ring
      _ ≤ n.factorial * (2 ^ s * Nat.choose (M + C + n) n) := Nat.mul_le_mul_left _ (h M)
      _ = 2 ^ s * (M + C + n).descFactorial n := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        ring
      _ ≤ 2 ^ s * (M + K) ^ n := by
        rw [show M + C + n = M + K from Nat.add_assoc M C n]
        exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have hMK : (M + K) ^ n ≤ M ^ n + n * K * (M + K) ^ (n - 1) := by
    have h := pow_add_le_pow_add_mul M K (n - 1)
    rwa [Nat.sub_add_cancel hn] at h
  have hstrict : (2 ^ s + 1) * n * K * (M + K) ^ (n - 1) < (M + K) ^ n := by
    have hlt : (2 ^ s + 1) * n * K < M + K := by
      dsimp only [M]
      omega
    have hpos : 0 < (M + K) ^ (n - 1) := by positivity
    calc
      (2 ^ s + 1) * n * K * (M + K) ^ (n - 1) < (M + K) * (M + K) ^ (n - 1) :=
        Nat.mul_lt_mul_of_pos_right hlt hpos
      _ = (M + K) ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hup : 2 ^ s * (M + K) ^ n < (2 ^ s + 1) * M ^ n := by
    have hmul := Nat.mul_le_mul_left (2 ^ s + 1) hMK
    nlinarith
  have hDlt : D < 2 ^ s + 1 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hpow hup)
  omega

/-- **Strassen's general degree lower bound** [Strassen1973]: if
`p : Fin n → MvPolynomial (Fin n) K` all lie in `c.program.graphPiece 1` and `h` satisfies
`K`-linear independence of `h a * ∏ i, p i ^ β i`, then `D ≤ 2 ^ c.nonscalarMulCost`. -/
theorem Circuit.two_pow_nonscalarMulCost_ge_of_linearIndependent [Field K] {D : ℕ}
    (c : Circuit (arithSignature K) n m) (h : Fin D → MvPolynomial (Fin n) K)
    (p : Fin n → MvPolynomial (Fin n) K) (hp : ∀ i, p i ∈ c.program.graphPiece 1)
    (hli : LinearIndependent K fun x : Fin D × (Fin n → ℕ) =>
      h x.1 * ∏ i : Fin n, p i ^ x.2 i) :
    D ≤ 2 ^ c.nonscalarMulCost := by
  refine le_two_pow_of_choose_ineq (n := n)
    (C := Finset.univ.sup fun a => (h a).totalDegree) fun M => ?_
  let C := Finset.univ.sup fun a => (h a).totalDegree
  let e := (MvPolynomial.boundedExpEquivSym (Fin n) M).symm
  let v (x : Fin D × Sym (Option (Fin n)) M) : c.program.graphPiece (C + M) :=
    ⟨h x.1 * ∏ i : Fin n, p i ^ (e x.2).val i, by
      have hh : h x.1 ∈ c.program.graphPiece C :=
        MvPolynomial.restrictTotalDegree_le_graphPiece c.program C
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
            (Finset.le_sup (f := fun a => (h a).totalDegree) (Finset.mem_univ x.1)))
      have hpM : (∏ i : Fin n, p i ^ (e x.2).val i) ∈ c.program.graphPiece M :=
        setGraphPiece_le_add (Or.inl rfl) (e x.2).property
          (prod_pow_mem_graphPiece c.program p hp _)
      exact c.program.graphPiece_mul_mem hh hpM⟩
  have hv_li : LinearIndependent K v := by
    have hcomp := hli.comp (fun x : Fin D × Sym (Option (Fin n)) M => (x.1, (e x.2).val))
      fun x₁ x₂ hx => Prod.ext (Prod.mk.inj hx).1
        (e.injective (Subtype.ext (Prod.mk.inj hx).2))
    exact hcomp.of_comp (c.program.graphPiece (C + M)).subtype
  have _ : FiniteDimensional K (c.program.graphPiece (C + M)) :=
    c.program.graphPiece_finiteDimensional (C + M)
  calc
    D * Nat.choose (M + n) n = Fintype.card (Fin D × Sym (Option (Fin n)) M) := by
        rw [Fintype.card_prod, Fintype.card_fin, MvPolynomial.card_sym_option, Fintype.card_fin]
    _ ≤ Module.finrank K (c.program.graphPiece (C + M)) := hv_li.fintype_card_le_finrank
    _ ≤ 2 ^ c.nonscalarMulCost * Nat.choose (C + M + n) n := c.graphPiece_finrank_le (C + M)
    _ = 2 ^ c.nonscalarMulCost * Nat.choose (M + C + n) n := by rw [Nat.add_comm C M]

end FinrankBounds

section DomainLift

private theorem not_mem_range_C_map {K L : Type*} [CommRing K] [CommRing L] {n : ℕ}
    (φ : K →+* L) (hφ : Function.Injective φ) {f : MvPolynomial (Fin n) K}
    (hf : f ∉ Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)) :
    MvPolynomial.map φ f ∉ Set.range (MvPolynomial.C : L → MvPolynomial (Fin n) L) := by
  rintro ⟨b, hb⟩
  apply hf
  refine ⟨f.coeff 0, MvPolynomial.ext _ _ fun d => ?_⟩
  by_cases hd : d = 0
  · subst hd
    simp
  · rw [MvPolynomial.coeff_C_of_ne_zero hd]
    have hcoeff : (MvPolynomial.map φ f).coeff d = 0 := by
      rw [← hb, MvPolynomial.coeff_C_of_ne_zero hd]
    rw [MvPolynomial.coeff_map, ← map_zero φ] at hcoeff
    exact (hφ hcoeff).symm

private theorem isNonscalarMulGate_mapOp {K L : Type*} [CommRing K] [CommRing L] {n : ℕ}
    (φ : K →+* L) (hφ : Function.Injective φ) :
    ∀ {g : ℕ} (p : Program (arithSignature K) n g) (k : Fin g),
      p.IsNonscalarMulGate k → (p.mapOp (ArithOp.map φ)).IsNonscalarMulGate k := by
  intro g p
  induction p with
  | empty => exact fun k => k.elim0
  | @gate g p line ih =>
    intro k hk
    change ((p.mapOp (ArithOp.map φ)).gate (line.mapOp (ArithOp.map φ))).IsNonscalarMulGate k
    refine k.lastCases (fun hk => ?_) (fun k hk => ?_) hk
    · rw [isNonscalarMulGate_gate_last_iff] at hk ⊢
      obtain ⟨hop, hw0, hw1⟩ := hk
      have hop' : (line.mapOp (ArithOp.map φ)).op = .mul := by
        rw [Line.mapOp_op, hop]
        rfl
      refine ⟨hop', ?_, ?_⟩
      · rw [mulWire_mapOp φ line hop' hop 0, wirePoly_mapOp]
        exact not_mem_range_C_map φ hφ hw0
      · rw [mulWire_mapOp φ line hop' hop 1, wirePoly_mapOp]
        exact not_mem_range_C_map φ hφ hw1
    · rw [Program.isNonscalarMulGate_gate_castSucc] at hk ⊢
      exact ih k hk

private theorem graphPiece_mapOp_mem {K L : Type*} [CommRing K] [CommRing L] {n g : ℕ}
    (φ : K →+* L) (hφ : Function.Injective φ) (p : Program (arithSignature K) n g)
    {t : ℕ} {f : MvPolynomial (Fin n) K} (hf : f ∈ p.graphPiece t) :
    MvPolynomial.map φ f ∈ (p.mapOp (ArithOp.map φ)).graphPiece t := by
  have hG : MvPolynomial.map φ '' p.nonscalarMulSet ⊆
      (p.mapOp (ArithOp.map φ)).nonscalarMulSet := by
    rintro _ ⟨f', rfl | ⟨i, rfl⟩ | ⟨k, hk, rfl⟩, rfl⟩
    · exact Or.inl (map_one _)
    · exact Or.inr (Or.inl ⟨i, map_X φ i⟩)
    · exact Or.inr (Or.inr ⟨k, isNonscalarMulGate_mapOp φ hφ p k hk, (wirePoly_mapOp φ p _).symm⟩)
  refine setGraphPiece_mono hG t ?_
  let ψ : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) L := MvPolynomial.map φ
  have hsub : ∀ q ∈ setGraphSubalgebra p.nonscalarMulSet,
      q.map ψ ∈ setGraphSubalgebra (MvPolynomial.map φ '' p.nonscalarMulSet) := fun q hq => by
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨v, hv, rfl⟩
      have hmem : Polynomial.monomial 1 (ψ v) ∈
          setGraphSubalgebra (MvPolynomial.map φ '' p.nonscalarMulSet) :=
        Algebra.subset_adjoin ⟨ψ v, ⟨v, hv, rfl⟩, rfl⟩
      simpa only [Polynomial.map_monomial] using hmem
    | algebraMap a =>
      have hC : (algebraMap K (Polynomial (MvPolynomial (Fin n) K)) a).map ψ =
          algebraMap L (Polynomial (MvPolynomial (Fin n) L)) (φ a) := by
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K),
          IsScalarTower.algebraMap_apply L (MvPolynomial (Fin n) L),
          Polynomial.algebraMap_eq, Polynomial.algebraMap_eq, Polynomial.map_C]
        simp [ψ, MvPolynomial.algebraMap_eq]
      exact hC ▸ Subalgebra.algebraMap_mem _ (φ a)
    | add _ _ _ _ ih1 ih2 => exact Polynomial.map_add ψ ▸ Subalgebra.add_mem _ ih1 ih2
    | mul _ _ _ _ ih1 ih2 => exact Polynomial.map_mul ψ ▸ Subalgebra.mul_mem _ ih1 ih2
  change Polynomial.monomial t (MvPolynomial.map φ f) ∈
    setGraphSubalgebra (MvPolynomial.map φ '' p.nonscalarMulSet)
  rw [← @Polynomial.map_monomial _ _ _ _ ψ t f]
  exact hsub _ hf

/-- Strassen's degree bound lifted from fields to arbitrary integral domains via the field of
fractions `FractionRing K`: if `D` polynomials `h a` together with products of `n` degree-1
intermediate polynomials `p i` are `K`-linearly independent, then `D ≤ 2 ^ c.nonscalarMulCost`. -/
theorem Circuit.two_pow_nonscalarMulCost_ge_of_linearIndependent_domain
    {K : Type*} [CommRing K] [IsDomain K] {n m D : ℕ}
    (c : Circuit (arithSignature K) n m) (h : Fin D → MvPolynomial (Fin n) K)
    (p : Fin n → MvPolynomial (Fin n) K) (hp : ∀ i, p i ∈ c.program.graphPiece 1)
    (hli : LinearIndependent K fun x : Fin D × (Fin n → ℕ) =>
      h x.1 * ∏ i : Fin n, p i ^ x.2 i) :
    D ≤ 2 ^ c.nonscalarMulCost := by
  let F := FractionRing K
  let φ : K →+* F := algebraMap K F
  have hφ : Function.Injective φ := IsFractionRing.injective K F
  let cF : Circuit (arithSignature F) n m := c.mapOp (ArithOp.map φ)
  let mapLin : MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) F :=
    (MvPolynomial.mapAlgHom (Algebra.ofId K F)).toLinearMap
  have hli_K : LinearIndependent K fun x : Fin D × (Fin n → ℕ) =>
      MvPolynomial.map φ (h x.1) * ∏ i : Fin n, MvPolynomial.map φ (p i) ^ x.2 i := by
    have hcomp := hli.map' mapLin (LinearMap.ker_eq_bot.mpr (MvPolynomial.map_injective φ hφ))
    have hfun : (mapLin ∘ fun x : Fin D × (Fin n → ℕ) => h x.1 * ∏ i : Fin n, p i ^ x.2 i) =
        fun x => MvPolynomial.map φ (h x.1) * ∏ i : Fin n, MvPolynomial.map φ (p i) ^ x.2 i :=
      funext fun x => by simp [mapLin, map_mul, map_prod, map_pow, φ]
    exact hfun ▸ hcomp
  have hleF : D ≤ 2 ^ cF.nonscalarMulCost :=
    cF.two_pow_nonscalarMulCost_ge_of_linearIndependent (fun a => MvPolynomial.map φ (h a))
      (fun i => MvPolynomial.map φ (p i))
      (fun i => graphPiece_mapOp_mem φ hφ c.program (hp i))
      ((LinearIndependent.iff_fractionRing K F).mp hli_K)
  exact hleF.trans (Nat.pow_le_pow_right (by omega) (c.nonscalarMulCost_mapOp_le φ))

end DomainLift

section SmoothFiberBound

/-- **Smooth-fibre geometric Bézout degree bound** [Strassen1973]: if a circuit `c` over a
field `K` computes `n` degree-1 intermediate polynomials `p : Fin n → MvPolynomial (Fin n) K` and
`pts : Fin D → Fin n → K` are `D` distinct points in a common fibre `p(pts a) = val` at which the
Jacobian matrix `(∂p_i / ∂X_j)(pts a)` is nonsingular, then `D ≤ 2 ^ c.nonscalarMulCost`. -/
theorem Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost {K : Type*} [Field K] {n m D : ℕ}
    (c : Circuit (arithSignature K) n m) (p : Fin n → MvPolynomial (Fin n) K)
    (hp : ∀ i, p i ∈ c.program.graphPiece 1)
    (pts : Fin D → Fin n → K) (hpts : Function.Injective pts) (val : Fin n → K)
    (hp_val : ∀ a i, MvPolynomial.eval (pts a) (p i) = val i)
    (hjac : ∀ a, Matrix.det (fun i j => MvPolynomial.eval (pts a) (pderiv j (p i))) ≠ 0) :
    D ≤ 2 ^ c.nonscalarMulCost := by
  obtain ⟨h, hli⟩ := smoothFiber_linearIndependent p pts hpts val hp_val hjac
  exact c.two_pow_nonscalarMulCost_ge_of_linearIndependent h p hp hli

/-- Smooth-fibre geometric degree bound specialized to `n` circuit outputs `c.polynomial ∘ f`. -/
theorem Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost_outputs {K : Type*} [Field K]
    {n m D : ℕ} (c : Circuit (arithSignature K) n m) (f : Fin n → Fin m)
    (pts : Fin D → Fin n → K) (hpts : Function.Injective pts) (val : Fin n → K)
    (hp_val : ∀ a i, MvPolynomial.eval (pts a) (c.polynomial (f i)) = val i)
    (hjac : ∀ a,
      Matrix.det (fun i j => MvPolynomial.eval (pts a) (pderiv j (c.polynomial (f i)))) ≠ 0) :
    D ≤ 2 ^ c.nonscalarMulCost :=
  c.smoothFiber_card_le_two_pow_nonscalarMulCost (fun i => c.polynomial (f i))
    (fun i => c.polynomial_mem_graphPiece_one (f i)) pts hpts val hp_val hjac

/-- Smooth-fibre geometric degree bound after scalar extension to an arbitrary field `L` over `K`
(in particular to `AlgebraicClosure K`). -/
theorem Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost_baseChange {K L : Type*} [Field K]
    [Field L] [Algebra K L] {n m D : ℕ} (c : Circuit (arithSignature K) n m)
    (p : Fin n → MvPolynomial (Fin n) K) (hp : ∀ i, p i ∈ c.program.graphPiece 1)
    (pts : Fin D → Fin n → L) (hpts : Function.Injective pts) (val : Fin n → L)
    (hp_val : ∀ a i, aeval (pts a) (p i) = val i)
    (hjac : ∀ a, Matrix.det (fun i j => aeval (pts a) (pderiv j (p i))) ≠ 0) :
    D ≤ 2 ^ c.nonscalarMulCost := by
  let φ : K →+* L := algebraMap K L
  let cL : Circuit (arithSignature L) n m := c.mapOp (ArithOp.map φ)
  have h_eval_map (g : MvPolynomial (Fin n) K) (y : Fin n → L) :
      MvPolynomial.eval y (MvPolynomial.map φ g) = aeval y g := by
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  have hjacL : ∀ a, Matrix.det (fun i j =>
      MvPolynomial.eval (pts a) (pderiv j (MvPolynomial.map φ (p i)))) ≠ 0 := fun a => by
    have hfun : (fun i j => MvPolynomial.eval (pts a) (pderiv j (MvPolynomial.map φ (p i)))) =
        (fun i j => aeval (pts a) (pderiv j (p i))) := by
      ext i j
      rw [pderiv_map, h_eval_map]
    rw [hfun]
    exact hjac a
  exact (cL.smoothFiber_card_le_two_pow_nonscalarMulCost (fun i => MvPolynomial.map φ (p i))
      (fun i => graphPiece_mapOp_mem φ φ.injective c.program (hp i)) pts hpts val
      (fun a i => (h_eval_map (p i) (pts a)).trans (hp_val a i)) hjacL).trans
    (Nat.pow_le_pow_right (by omega) (c.nonscalarMulCost_mapOp_le φ))

/-- Smooth-fibre geometric degree bound over `AlgebraicClosure K` for outputs of a circuit `c` over
any field `K`. -/
theorem Circuit.smoothFiber_card_le_two_pow_nonscalarMulCost_algebraicClosure {K : Type*} [Field K]
    {n m D : ℕ} (c : Circuit (arithSignature K) n m) (f : Fin n → Fin m)
    (pts : Fin D → Fin n → AlgebraicClosure K) (hpts : Function.Injective pts)
    (val : Fin n → AlgebraicClosure K)
    (hp_val : ∀ a i, aeval (pts a) (c.polynomial (f i)) = val i)
    (hjac : ∀ a, Matrix.det (fun i j => aeval (pts a) (pderiv j (c.polynomial (f i)))) ≠ 0) :
    D ≤ 2 ^ c.nonscalarMulCost :=
  c.smoothFiber_card_le_two_pow_nonscalarMulCost_baseChange (fun i => c.polynomial (f i))
    (fun i => c.polynomial_mem_graphPiece_one (f i)) pts hpts val hp_val hjac

end SmoothFiberBound

end Cslib.Circuits
