/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryEvaluator
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EvaluationCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.Power
public import CslibFrontier.Computability.Circuit.Arithmetic.PowerInputBits
public import CslibFrontier.Computability.Circuit.Arithmetic.ProjectedModularEvaluation
import CslibFrontier.Computability.Circuit.Synthesis

/-!
# Shared arithmetic circuit for a local torus summand

The circuit computes the product of the given row evaluations, raises it to
the fixed Frobenius exponent, and multiplies by the torus-coordinate powers.
The latter exponents are received as bit wires, so the circuit is shared
across entries, torus points and comparison guesses.

## Main results

* `exists_torus_summand_circuit` assembles the summand from circuits for the individual rows.
* `exists_graph_torus_entry_code` gives the binary circuit code for the graph instance.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.ForMathlib.FiniteField.Laurent

open Synthesis Finset

variable {F : Type*} [CommRing F] {N W M : ℕ}

private theorem synthSingletonCircuit (c : Circuit (arithSignature F) M 1)
    {S : Set ((Fin N → F) → F)} (wire : Fin M → (Fin N → F) → F)
    (hw : ∀ i, wire i ∈ S) :
    Synthesis (arithInterpretation F) S
      {fun x => c.eval (arithInterpretation F) (fun i => wire i x) 0} c.size :=
  (Synthesis.circuit (I := arithInterpretation F) (s := S) c wire hw).mono Set.Subset.rfl
    (Set.singleton_subset_iff.mpr ⟨0, rfl⟩) le_rfl

private theorem synthCoordinatePower (z : Fin N) (bits : Fin W → Fin N) :
    Synthesis (arithInterpretation F) (inputs N)
      {fun x => powerByInputBits (x z - 1) (fun i => x (bits i))} (4 * W + 3) := by
  let one : (Fin N → F) → F := fun _ => 1
  let negOne : (Fin N → F) → F := fun _ => -1
  let f (x : Fin N → F) := x z - 1
  let S := inputs N ∪ ({one} ∪ {negOne})
  have ho : Synthesis (arithInterpretation F) (inputs N) {one} 1 :=
    Synthesis.arith_const (constant := id) 1
  have hn : Synthesis (arithInterpretation F) (inputs N) {negOne} 1 :=
    Synthesis.arith_const (constant := id) (-1)
  have hf : Synthesis (arithInterpretation F) S {f} 1 := by
    have he : f = fun x => x z + negOne x := funext fun x => sub_eq_add_neg _ _
    rw [he]
    exact Synthesis.arith_add (constant := id)
        (show (fun x => x z) ∈ S from Set.mem_union_left _ ⟨z, rfl⟩)
        (show negOne ∈ S from Set.mem_union_right _ (Set.mem_union_right _ rfl))
  have hp := Synthesis.powerByInputBits (S := S ∪ {f}) (shift := f)
    (fun i x => x (bits i)) (Set.mem_union_right _ rfl)
    (fun i => Set.mem_union_left _ (Set.mem_union_left _ ⟨bits i, rfl⟩))
    (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_left _ rfl)))
  have h := (ho.union hn).trans (hf.trans hp)
  exact h.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Evaluate all factors of a local torus summand with one arithmetic circuit.
The source basis element and exponent bits are inputs. Only the row evaluator
circuits, the normalization constant and the power of their product are fixed. -/
theorem exists_torus_summand_circuit {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    (rows : ρ → Circuit (arithSignature F) N 1) (normalization : F) (source : Fin N)
    (q : ℕ) (point : σ → Fin N) (digits : σ → Fin W → Fin N) :
    ∃ c : Circuit (arithSignature F) N 1,
      c.Computes (arithInterpretation F) (single (fun x =>
        normalization * x source * (∏ i, (rows i).eval (arithInterpretation F) x 0) ^ q *
          ∏ l, powerByInputBits (x (point l) - 1) (fun j => x (digits l j)))) ∧
      c.size ≤ 6 + (∑ i, ((rows i).size + 1)) +
        (binaryPowerCircuit (1 : F) q).size + Fintype.card σ * (4 * W + 4) := by
  let T : Set ((Fin N → F) → F) := inputs N
  let one : (Fin N → F) → F := fun _ => 1
  have ho : Synthesis (arithInterpretation F) T {one} 1 :=
    Synthesis.arith_const (constant := id) 1
  have hone : one ∈ T ∪ {one} := Set.mem_union_right _ rfl
  have hf (j : Fin N) : (fun x : Fin N → F => x j) ∈ T ∪ {one} :=
    Set.mem_union_left _ ⟨j, rfl⟩
  let R (x : Fin N → F) := ∏ i, (rows i).eval (arithInterpretation F) x 0
  have hR : Synthesis (arithInterpretation F) T {R} (1 + ∑ i, ((rows i).size + 1)) :=
    ho.trans (Synthesis.arith_prod (constant := id) univ
      (fun i x => (rows i).eval (arithInterpretation F) x 0)
      (fun i => (rows i).size) hone fun i _ =>
        synthSingletonCircuit (rows i) (fun j x => x j) hf)
  have hstep := synthSingletonCircuit (binaryPowerCircuit (1 : F) q) (fun _ => R)
    (S := T ∪ {R}) (fun _ => Set.mem_union_right _ rfl)
  have hq : Synthesis (arithInterpretation F) T {fun x => R x ^ q}
      (1 + (∑ i, ((rows i).size + 1)) + (binaryPowerCircuit (1 : F) q).size) := by
    have hEq (x : Fin N → F) :
        (binaryPowerCircuit (1 : F) q).eval (arithInterpretation F) (fun _ => R x) 0 =
          R x ^ q := eval_binaryPowerCircuit (1 : F) id rfl q (fun _ => R x)
    simpa only [hEq] using hR.trans hstep
  have ht : Synthesis (arithInterpretation F) T
      {fun x => ∏ l, powerByInputBits (x (point l) - 1) (fun j => x (digits l j))}
      (1 + Fintype.card σ * (4 * W + 4)) := by
    have H := ho.trans (Synthesis.arith_prod (constant := id) univ
      (fun l x => powerByInputBits (x (point l) - 1) (fun j => x (digits l j)))
      (fun _ => 4 * W + 3) hone fun l _ =>
        (synthCoordinatePower (F := F) (point l) (digits l)).mono
          Set.subset_union_left Set.Subset.rfl le_rfl)
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul, Nat.add_assoc] using H
  have hc := Synthesis.binary (Synthesis.arith_const (constant := id) normalization)
    (Synthesis.of_mem (I := arithInterpretation F) (s := T)
      (show _ ∈ inputs N from ⟨source, rfl⟩)) .mul
  have h := Synthesis.binary (Synthesis.binary hc hq .mul) ht .mul
  exact (h.mono Set.Subset.rfl Set.Subset.rfl (by omega)).exists_circuit

open CartierRow MvPolynomial

variable {k : Type*} [Field k] [Finite k] {p m n s : ℕ} [Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] [Fintype (DegreeIndex m n)]

/-- One arithmetic circuit computes the field input to the coordinate
projection of every admitted query to a system of graph cut rows. The input
wires hold the point, the checked powering bits and the source basis value. -/
theorem exists_graph_torus_summand_circuit {β : Type*}
    (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (r : Param m s n → GraphCutAdvice (Param m s n) k)
    (chart : Option (Param m s n)) (v : Param m s n → k)
    (point : Option (Param m s n) → Fin N)
    (digits : Option (Param m s n) → Fin W → Fin N) (source : Fin N) :
    let g (l : Param m s n) := (r l).equation chart l (v l)
    let E := EvaluationField k p ((p ^ u - 1) * S)
    let q := p ^ u
    let o := Nat.card Eˣ
    let h := Fintype.card (Param m s n)
    let A := 2 + m + n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2)) + (3 * h + 12)
    ∃ c : Circuit (arithSignature E) N 1,
      c.size ≤ 6 + h * (A + 1) + (binaryPowerCircuit (1 : E) (q - 1)).size +
        (h + 1) * (4 * W + 4) ∧
      ∀ (i j : CartierRow.Index (Param m s n) β H) (μ : Option (Param m s n) → ℤ)
        (z : Option (Param m s n) → Eˣ) (bits : Option (Param m s n) → Cslib.BitString W)
        (x : Fin N → E),
        EntryInBox q S i.1.val μ j.1.val →
        (∀ l, (Cslib.BitString.equivFin W (bits l)).val =
          o - (readExponent q (j.1.val - μ) l - i.1.val l).toNat) →
        (∀ l, x (point l) = ↑(z l)) →
        (∀ l a, x (digits l a) = Cslib.BitString.bitVal E (bits l a)) →
        x source = algebraMap k E (B i.2) →
        (extendCoordinate ((q - 1) * S) (B.coord j.2) (c.eval (arithInterpretation E) x 0)).val =
          polynomialEntryThreshold B u S H g μ i j z := by
  intro g E q o h A
  let φ : k →+* E := algebraMap k E
  choose rows he hs using fun l : Param m s n =>
    ((r l).map φ).exists_circuit_eval_equation point chart l (φ (v l))
  have hrow (l : Param m s n) (x : Fin N → E) :
      (rows l).eval (arithInterpretation E) x 0 = eval₂Hom φ (x ∘ point) (g l) := by
    have heval := congrFun (he l x) 0
    rw [single_apply, ← (r l).map_equation φ chart l (v l), eval_map] at heval
    exact heval
  let norm : E := (o : E)⁻¹ ^ Fintype.card (Option (Param m s n))
  obtain ⟨c, hc, hcsize⟩ := exists_torus_summand_circuit rows norm source (q - 1) point digits
  refine ⟨c, hcsize.trans ?_, ?_⟩
  · have hsum : (∑ l, ((rows l).size + 1)) ≤ h * (A + 1) := by
      calc
        _ ≤ ∑ _l : Param m s n, (A + 1) :=
          Finset.sum_le_sum (fun l _ => Nat.add_le_add_right (hs l) _)
        _ = _ := by simp [h]
    have hopt : Fintype.card (Option (Param m s n)) = h + 1 := Fintype.card_option
    rw [hopt]
    omega
  · intro i j μ z bits x hin hnum hpoint hbits hsource
    have hh := congrFun (hc x) 0
    have hp (l : Option (Param m s n)) :
        powerByInputBits ((z l : E) - 1) (fun j => x (digits l j)) =
          (z l : E) ^ (o - (readExponent q (j.1.val - μ) l - i.1.val l).toNat) := by
      rw [show (fun j => x (digits l j)) =
        fun j => Cslib.BitString.bitVal E (bits l j) from funext (hbits l),
        powerByInputBits_bitVal, hnum]
    rw [single_apply, hsource] at hh
    simp only [hrow, Function.comp_def, hpoint, hp] at hh
    rw [hh]
    unfold polynomialEntryThreshold
    have hi : EntryInBox (p ^ u) S i.1.val μ j.1.val := hin
    simp only [hi, ↓reduceIte, mul_assoc]
    rfl

/-- The same bounded binary code computes the local comparison threshold for
every boxed query whose point, exponent bits and source match the assigned wires.
The caller supplies a consistent assignment and enough bits for the exponents. -/
theorem exists_graph_torus_entry_code {β : Type*} {b : ℕ}
    (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (r : Param m s n → GraphCutAdvice (Param m s n) k)
    (chart : Option (Param m s n)) (v : Param m s n → k)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (point : Option (Param m s n) → Fin N)
    (digits : Option (Param m s n) → Fin W → Fin N) (source : Fin N) :
    let g (l : Param m s n) := (r l).equation chart l (v l)
    let E := EvaluationField k p ((p ^ u - 1) * S)
    let q := p ^ u
    let o := Nat.card Eˣ
    let h := Fintype.card (Param m s n)
    let A := 2 + m + n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2)) + (3 * h + 12)
    let T := 6 + h * (A + 1) + (binaryPowerCircuit (1 : E) (q - 1)).size + (h + 1) * (4 * W + 4)
    ∃ M ≤ T, ∃ code : List (ArithOp ℕ × List ℕ) × List ℕ,
      let G := M * (b * (1 + 4 * b ^ 2))
      let X := Nat.clog 2 (N * b + G + 1)
      let P := Nat.clog 2 p + 2
      (Circuit.encCode (ArithOp.encoding Turing.MultiTapeTM.encNat) code).length ≤
        2 * (G * (2 * (2 * P + 1 + 2 * (2 * X + 1)) + 1)) + 1 + b * (2 * X + 1) ∧
      ∀ (i j : CartierRow.Index (Param m s n) β H) (μ : Option (Param m s n) → ℤ)
        (z : Option (Param m s n) → Eˣ) (bits : Option (Param m s n) → Cslib.BitString W)
        (x : Fin N → E),
        EntryInBox q S i.1.val μ j.1.val →
        (∀ l, (Cslib.BitString.equivFin W (bits l)).val =
          o - (readExponent q (j.1.val - μ) l - i.1.val l).toNat) →
        (∀ l, x (point l) = ↑(z l)) →
        (∀ l a, x (digits l a) = Cslib.BitString.bitVal E (bits l a)) →
        x source = algebraMap k E (B i.2) →
        let inputs := List.ofFn (fun l : Fin (N * b) =>
          (V.equivFun (x (finProdFinEquiv.symm l).1) (finProdFinEquiv.symm l).2).val)
        let weights := List.ofFn fun l => (extendCoordinate ((q - 1) * S) (B.coord j.2) (V l)).val
        projectedModularEval ((p, inputs, code), weights) =
          polynomialEntryThreshold B u S H g μ i j z := by
  intro g E q o h A T
  obtain ⟨c, hsize, hc⟩ := exists_graph_torus_summand_circuit B u S H r chart v point digits source
  obtain ⟨code, hcode, hproj⟩ := exists_projected_modular_code V c
  refine ⟨c.size, hsize, code, hcode, fun i j μ z bits x hBox hNum hPoint hBits hSource => ?_⟩
  exact (hproj x (extendCoordinate ((q - 1) * S) (B.coord j.2))).trans
    (hc i j μ z bits x hBox hNum hPoint hBits hSource)

end Cslib.Circuits.Arithmetic.ParseTable
