/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.AdditiveDefs
public import CslibFrontier.Computability.Circuit.InnerSize
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Reindex
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Parallel

/-!
# Fan-in-two linear circuit complexity over the affine basis

This module defines the linear gate complexity `Cslib.Circuits.linearComplexity` of a finite
matrix `M : Matrix O I K` directly in terms of `Cslib.Circuits.Circuit` over
`Cslib.Circuits.affineSignature K`: the least `c.multiarySize` of a fan-in-two circuit
`c : Circuit (affineSignature K) n m` computing `x ↦ M *ᵥ x` (under any enumeration of `I` and
`O`). Constants (arity `0`) and unary scalings (arity `1`) are free, while binary linear gates
(arity `2`) cost `1`.

Over any ring `K`, taking homogeneous parts `w(x) - w(0)` removes all affine constants without
changing outputs (`M *ᵥ 0 = 0`), while free arity-`0` and arity-`1` gates encode zero and scaled
wire readouts, so `linearComplexity` coincides with the binary linear gate count of
[OpenAI2026FiniteFourier]. Over `{0, +}` additive circuits (`Cslib.Circuits.Additive.signature`),
every circuit computing `x ↦ M *ᵥ x` has `linearComplexity M ≤ c.innerSize` (and hence `≤ c.size`).

## Main definitions

* `Cslib.Circuits.linearComplexity`: least `multiarySize` of a fan-in-two affine circuit computing
  a finite matrix.
* `Cslib.Circuits.AcyclicStateSpace`: acyclic fan-in-two state-space realization of a matrix.

## Main results

* `Cslib.Circuits.linearComplexity_le_iff`: characterization on `Fin`-indexed matrices directly via
  `Circuit (affineSignature K) n m`, `FanInAtMost 2`, `Computes`, and `multiarySize`.
* `Cslib.Circuits.linearComplexity_le_multiarySize`: any fan-in-two affine circuit computing
  `x ↦ M *ᵥ x` upper-bounds `linearComplexity M` by its `multiarySize`.
* `Cslib.Circuits.linearComplexity_le_additive_innerSize`: any `{0, +}` additive circuit computing
  `x ↦ M *ᵥ x` upper-bounds `linearComplexity M` by its `innerSize`.
* `Cslib.Circuits.linearComplexity_reindex`: index permutations preserve `linearComplexity`.
* `Cslib.Circuits.linearComplexity_diagonal_le`: diagonal input/output scaling does not increase
  `linearComplexity`.
* `Cslib.Circuits.linearComplexity_submatrix_le`: row selection and injective column restriction do
  not increase `linearComplexity`.
* `Cslib.Circuits.linearComplexity_mul_le`: matrix multiplication is subadditive.
* `Cslib.Circuits.linearComplexity_zero`, `Cslib.Circuits.linearComplexity_one`,
  `Cslib.Circuits.linearComplexity_diagonal`,
  `Cslib.Circuits.linearComplexity_eq_zero_of_single_col`,
  `Cslib.Circuits.linearComplexity_le_card_mul_pred`, `Cslib.Circuits.linearComplexity_rankOne_le`:
  zero-cost and elementary rank/size upper bounds.
* `Cslib.Circuits.linearComplexity_blockDiagonal_sum_le`,
  `Cslib.Circuits.linearComplexity_blockDiagonal_le`: block-diagonal subadditivity.
* `Cslib.Circuits.linearComplexity_kronecker_le`: Kronecker products satisfy the two-stage tensor
  factorization bound.
* `Cslib.Circuits.linearComplexity_add_le`: matrix addition costs at most the sum of complexities
  plus one binary gate per output row.
* `Cslib.Circuits.linearComplexity_map_le`: applying a semiring homomorphism entrywise does not
  increase `linearComplexity`.
* `Cslib.Circuits.rank_le_linearComplexity_of_two_nonzeros`,
  `Cslib.Circuits.card_le_linearComplexity_of_det_ne_zero`: unconditional rank lower bound when
  every row has at least two nonzero entries.
* `Cslib.Circuits.exists_acyclicStateSpace_of_linearComplexity`:
  extraction of an acyclic fan-in-two state-space realization with `linearComplexity M` states.

## References

* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier]
-/

public section

namespace Cslib.Circuits

open scoped Matrix Kronecker

/-! ### Multiary gate count via weighted program cost -/

private def multiaryCost (σ : Signature) (op : σ.Op) : ℕ :=
  if 2 ≤ σ.Arity op then 1 else 0

private theorem multiarySize_eq_cost {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.multiarySize = c.program.cost (multiaryCost σ) := by
  rw [Circuit.multiarySize, Program.cost_eq_sum, Program.multiaryGates, Finset.card_filter]
  rfl

private theorem multiarySize_comp {σ : Signature} {n m p : ℕ}
    (d : Circuit σ m p) (c : Circuit σ n m) :
    (d.comp c).multiarySize = c.multiarySize + d.multiarySize := by
  simp only [multiarySize_eq_cost, Circuit.cost_program_comp]

private theorem multiarySize_append {σ : Signature} {n m p : ℕ}
    (c : Circuit σ n m) (d : Circuit σ n p) :
    (c.append d).multiarySize = c.multiarySize + d.multiarySize := by
  simp only [multiarySize_eq_cost, Circuit.cost_program_append]

private theorem multiarySize_parallel {σ : Signature} {n m p q : ℕ}
    (c : Circuit σ n m) (d : Circuit σ p q) :
    (c.parallel d).multiarySize = c.multiarySize + d.multiarySize := by
  simp only [multiarySize_eq_cost, Circuit.cost_program_parallel]

private theorem multiarySize_pi {σ : Signature} {n m : ℕ} (cs : Fin m → Circuit σ n 1) :
    (Circuit.pi cs).multiarySize = ∑ j, (cs j).multiarySize := by
  simp only [multiarySize_eq_cost, Circuit.cost_program_pi]

private theorem multiarySize_mapOp {σ τ : Signature} {n m : ℕ}
    (φ : σ.Hom τ) (c : Circuit σ n m) :
    (c.mapOp φ).multiarySize = c.multiarySize := by
  rw [multiarySize_eq_cost, multiarySize_eq_cost]
  change (c.program.mapOp φ).cost (multiaryCost τ) = c.program.cost (multiaryCost σ)
  rw [Program.cost_mapOp]
  refine congrArg c.program.cost (funext fun op => ?_)
  simp only [Function.comp_apply, multiaryCost, ← Signature.Hom.toFun_eq_coe, φ.arity_eq]

private theorem cost_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (w : σ.Op → ℕ) : (p.mapInputs f).cost w = p.cost w := by
  induction p with
  | empty => rfl
  | gate p line ih => simp only [Program.mapInputs_gate, Program.cost_gate, Line.mapInputs_op, ih]

private theorem multiarySize_mapInputs {σ : Signature} {n n' m : ℕ} (f : Fin n → Fin n')
    (c : Circuit σ n m) : (c.mapInputs f).multiarySize = c.multiarySize := by
  rw [multiarySize_eq_cost, multiarySize_eq_cost, Circuit.mapInputs_program, cost_mapInputs]

private theorem fanInAtMost_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (r : ℕ) : (p.mapInputs f).FanInAtMost r ↔ p.FanInAtMost r := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [Program.mapInputs_gate, Program.FanInAtMost, Line.mapInputs_op, ih]

private theorem circuit_fanInAtMost_mapInputs {σ : Signature} {n n' m : ℕ} (f : Fin n → Fin n')
    (c : Circuit σ n m) (r : ℕ) : (c.mapInputs f).FanInAtMost r ↔ c.FanInAtMost r :=
  fanInAtMost_mapInputs f c.program r

private theorem fanInAtMost_parallel {σ : Signature} {n m p q r : ℕ}
    {c : Circuit σ n m} {d : Circuit σ p q} (hc : c.FanInAtMost r) (hd : d.FanInAtMost r) :
    (c.parallel d).FanInAtMost r :=
  (hc.comp (Circuit.fanInAtMost_wiring _ _)).append (hd.comp (Circuit.fanInAtMost_wiring _ _))

/-! ### Zero-multiary-size scaling/selection layer and finite-matrix realization -/

section Realization

variable {K : Type*} [Semiring K]

/-- A layer of nullary zero gates and unary scalar-multiplication gates: fan-in at most `1`,
hence `multiarySize = 0`. -/
private def scaledOptionWiring {n m : ℕ} (f : Fin m → Option (K × Fin n)) :
    Circuit (affineSignature K) n m :=
  Circuit.pi fun o =>
    match f o with
    | none => Circuit.oneGate ⟨0, Fin.elim0, 0⟩ Fin.elim0
    | some (a, i) => Circuit.oneGate ⟨1, fun _ => a, 0⟩ fun _ => i

private theorem fanInAtMost_one_scaledOptionWiring {n m : ℕ} (f : Fin m → Option (K × Fin n)) :
    (scaledOptionWiring f).FanInAtMost 1 := by
  refine Circuit.fanInAtMost_pi fun o => ?_
  cases f o with
  | none => simp [Circuit.fanInAtMost_oneGate]
  | some p => simp [Circuit.fanInAtMost_oneGate]

private theorem multiarySize_scaledOptionWiring {n m : ℕ} (f : Fin m → Option (K × Fin n)) :
    (scaledOptionWiring f).multiarySize = 0 :=
  Circuit.multiarySize_eq_zero_of_fanInAtMost_one (fanInAtMost_one_scaledOptionWiring f)

private theorem eval_scaledOptionWiring {n m : ℕ} (f : Fin m → Option (K × Fin n))
    (x : Fin n → K) (o : Fin m) :
    (scaledOptionWiring f).eval (affineInterpretation K) x o =
      match f o with
      | none => 0
      | some (a, i) => a * x i := by
  rw [scaledOptionWiring, Circuit.eval_pi]
  dsimp only
  cases h : f o with
  | none => simp [affineInterpretation]
  | some p => simp [affineInterpretation]

private theorem exists_affineCircuit_row : ∀ {n : ℕ} (r : Fin n → K),
    ∃ c : Circuit (affineSignature K) n 1,
      c.FanInAtMost 2 ∧
      c.Computes (affineInterpretation K) (fun x _ => ∑ i, r i * x i) ∧
      c.multiarySize ≤ n
  | 0, r =>
    ⟨scaledOptionWiring (fun _ : Fin 1 => none),
      (fanInAtMost_one_scaledOptionWiring _).mono (by decide),
      fun x => funext fun o => by simp [eval_scaledOptionWiring],
      by rw [multiarySize_scaledOptionWiring]⟩
  | n + 1, r => by
    obtain ⟨c, hfan, hcomp, hmult⟩ := exists_affineCircuit_row (r ∘ Fin.succ)
    let c' : Circuit (affineSignature K) (n + 1) 1 := c.mapInputs Fin.succ
    let head : Circuit (affineSignature K) (n + 1) 1 :=
      Circuit.wiring (affineSignature K) fun _ => (0 : Fin (n + 1))
    let comb : Circuit (affineSignature K) 2 1 :=
      Circuit.oneGate ⟨2, ![r 0, 1], 0⟩ id
    refine ⟨comb.comp (head.append c'), ?_, ?_, ?_⟩
    · refine ((Circuit.fanInAtMost_oneGate ..).mpr le_rfl).comp ?_
      exact (Circuit.fanInAtMost_wiring _ _).append
        ((circuit_fanInAtMost_mapInputs Fin.succ c 2).mpr hfan)
    · intro x
      funext o
      fin_cases o
      simp only [comb, head, c', Circuit.eval_comp, Circuit.eval_oneGate, affineInterpretation,
        id_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.eval_append,
        Circuit.eval_wiring, Circuit.eval_mapInputs, add_zero, one_mul]
      change r 0 * x 0 + c.eval (affineInterpretation K) (x ∘ Fin.succ) 0 = _
      rw [hcomp (x ∘ Fin.succ), Fin.sum_univ_succ]
      rfl
    · rw [multiarySize_comp, multiarySize_append, Circuit.multiarySize_wiring,
        multiarySize_mapInputs, zero_add]
      have hcomb : comb.multiarySize = 1 := by
        rw [multiarySize_eq_cost, Circuit.cost_program_oneGate]
        rfl
      rw [hcomb]
      exact Nat.add_le_add_right hmult 1

private theorem exists_affineCircuit_fin {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    ∃ c : Circuit (affineSignature K) n m,
      c.FanInAtMost 2 ∧
      c.Computes (affineInterpretation K) (fun x => M *ᵥ x) ∧
      c.multiarySize ≤ m * n := by
  choose cs hfan hcomp hmult using fun o : Fin m => exists_affineCircuit_row (M o)
  refine ⟨Circuit.pi cs, Circuit.fanInAtMost_pi hfan, fun x => funext fun o => ?_, ?_⟩
  · rw [Circuit.eval_pi]
    dsimp only
    rw [hcomp o x]
    rfl
  · rw [multiarySize_pi]
    exact (Finset.sum_le_sum fun o _ => hmult o).trans_eq (by simp)

private theorem exists_affineCircuit_reindex {O I : Type*}
    {m n m' n' : ℕ} (eO : O ≃ Fin m) (eI : I ≃ Fin n) (eO' : O ≃ Fin m') (eI' : I ≃ Fin n')
    (M : Matrix O I K) {s : ℕ}
    (h : ∃ c : Circuit (affineSignature K) n m,
      c.FanInAtMost 2 ∧
      c.Computes (affineInterpretation K) (fun x => Matrix.reindex eO eI M *ᵥ x) ∧
      c.multiarySize ≤ s) :
    ∃ c : Circuit (affineSignature K) n' m',
      c.FanInAtMost 2 ∧
      c.Computes (affineInterpretation K) (fun x => Matrix.reindex eO' eI' M *ᵥ x) ∧
      c.multiarySize ≤ s := by
  obtain ⟨c, hfan, hcomp, hmult⟩ := h
  refine ⟨(c.mapInputs (eI.symm.trans eI')).comapOutputs (eO'.symm.trans eO),
    (circuit_fanInAtMost_mapInputs _ c 2).mpr hfan, fun x => funext fun o => ?_, ?_⟩
  · rw [Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_mapInputs,
      hcomp (x ∘ (eI.symm.trans eI'))]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.trans_apply, Equiv.symm_apply_apply, Function.comp_apply]
    exact Fintype.sum_equiv (eI.symm.trans eI') _ _ fun j => by
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  · change (c.mapInputs _).multiarySize ≤ s
    rwa [multiarySize_mapInputs]

private def RealizableAtMost {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) (s : ℕ) : Prop :=
  ∃ (eO : O ≃ Fin (Fintype.card O)) (eI : I ≃ Fin (Fintype.card I))
    (c : Circuit (affineSignature K) (Fintype.card I) (Fintype.card O)),
    c.FanInAtMost 2 ∧
    c.Computes (affineInterpretation K) (fun x => Matrix.reindex eO eI M *ᵥ x) ∧
    c.multiarySize ≤ s

private theorem realizableAtMost_iff_of_equiv {O I : Type*} [Fintype O] [Fintype I]
    {m n : ℕ} (eO : O ≃ Fin m) (eI : I ≃ Fin n) (M : Matrix O I K) (s : ℕ) :
    RealizableAtMost M s ↔
      ∃ c : Circuit (affineSignature K) n m,
        c.FanInAtMost 2 ∧
        c.Computes (affineInterpretation K) (fun x => Matrix.reindex eO eI M *ᵥ x) ∧
        c.multiarySize ≤ s := by
  constructor
  · rintro ⟨eO', eI', c, hfan, hcomp, hmult⟩
    exact exists_affineCircuit_reindex eO' eI' eO eI M ⟨c, hfan, hcomp, hmult⟩
  · intro h
    refine ⟨Fintype.equivFin O, Fintype.equivFin I, ?_⟩
    exact exists_affineCircuit_reindex eO eI (Fintype.equivFin O) (Fintype.equivFin I) M h

private theorem exists_realizableAtMost {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) : ∃ s, RealizableAtMost M s := by
  let eO := Fintype.equivFin O
  let eI := Fintype.equivFin I
  obtain ⟨c, hfan, hcomp, hmult⟩ := exists_affineCircuit_fin (Matrix.reindex eO eI M)
  exact ⟨Fintype.card O * Fintype.card I, eO, eI, c, hfan, hcomp, hmult⟩

open scoped Classical in
/-- Least number of multiary (arity `≥ 2`, hence fan-in-two) gates in a fan-in-two circuit over
`Cslib.Circuits.affineSignature K` computing `x ↦ M *ᵥ x` (under any enumeration of `I` and `O`).
Constants (arity `0`) and unary scalings (arity `1`) are free. -/
noncomputable def linearComplexity {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) : ℕ :=
  Nat.find (p := RealizableAtMost M) (exists_realizableAtMost M)

private theorem realizableAtMost_linearComplexity {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) : RealizableAtMost M (linearComplexity M) := by
  classical
  exact Nat.find_spec (p := RealizableAtMost M) (exists_realizableAtMost M)

private theorem linearComplexity_le_iff_realizable {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) (s : ℕ) : linearComplexity M ≤ s ↔ RealizableAtMost M s := by
  constructor
  · intro h
    obtain ⟨eO, eI, c, hfan, hcomp, hmult⟩ := realizableAtMost_linearComplexity M
    exact ⟨eO, eI, c, hfan, hcomp, hmult.trans h⟩
  · intro h
    classical
    exact Nat.find_min' _ h

/-- A `Fin`-indexed matrix has `linearComplexity M ≤ s` iff some fan-in-two circuit over
`affineSignature K` computes `x ↦ M *ᵥ x` with at most `s` multiary gates. -/
theorem linearComplexity_le_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (s : ℕ) :
    linearComplexity M ≤ s ↔
      ∃ c : Circuit (affineSignature K) n m,
        c.FanInAtMost 2 ∧
        c.Computes (affineInterpretation K) (fun x => M *ᵥ x) ∧
        c.multiarySize ≤ s := by
  have hre : Matrix.reindex (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) M = M := by
    ext o i; rfl
  simpa only [hre] using
    (linearComplexity_le_iff_realizable M s).trans
      (realizableAtMost_iff_of_equiv (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) M s)

/-- Any fan-in-two affine circuit computing `x ↦ M *ᵥ x` upper-bounds `linearComplexity M` by its
multiary size (and hence by its `innerSize` and `size`). -/
theorem linearComplexity_le_multiarySize {m n : ℕ} {M : Matrix (Fin m) (Fin n) K}
    (c : Circuit (affineSignature K) n m) (hfan : c.FanInAtMost 2)
    (hc : c.Computes (affineInterpretation K) (fun x => M *ᵥ x)) :
    linearComplexity M ≤ c.multiarySize :=
  (linearComplexity_le_iff M c.multiarySize).mpr ⟨c, hfan, hc, le_rfl⟩

/-! ### Embedding `{0, +}` additive circuits -/

private def additiveToAffineHom :
    Additive.signature.Hom (affineSignature K) where
  toFun
    | .zero => ⟨0, Fin.elim0, 0⟩
    | .add => ⟨2, ![1, 1], 0⟩
  arity_eq op := by cases op <;> rfl

private instance additiveToAffineHom_preserves :
    (additiveToAffineHom (K := K)).Preserves
      (Additive.interpretation K) (affineInterpretation K) where
  interpret_eq op x := by
    cases op with
    | zero =>
      change (∑ i : Fin 0, Fin.elim0 i * x i + 0) = 0
      simp
    | add =>
      change (∑ i : Fin 2, (![1, 1] : Fin 2 → K) i * x i + 0) = x 0 + x 1
      simp [Fin.sum_univ_two]

/-- Every `{0, +}` additive circuit computing `x ↦ M *ᵥ x` translates gate-for-gate to a
fan-in-two affine circuit with `multiarySize = c.innerSize`, so
`linearComplexity M ≤ c.innerSize`. -/
theorem linearComplexity_le_additive_innerSize {m n : ℕ} {M : Matrix (Fin m) (Fin n) K}
    (c : Circuit Additive.signature n m)
    (hc : c.Computes (Additive.interpretation K) (fun x => M *ᵥ x)) :
    linearComplexity M ≤ c.innerSize := by
  have hfan : c.FanInAtMost 2 :=
    c.fanInAtMost_of_forall_arity_le fun op => by cases op <;> decide
  have hinner : c.multiarySize = c.innerSize :=
    c.multiarySize_eq_innerSize_of_forall_arity_ne_one fun op => by cases op <;> decide
  have h := linearComplexity_le_multiarySize (c.mapOp (additiveToAffineHom (K := K)))
    ((Circuit.fanInAtMost_mapOp (c := c) 2).mpr hfan) hc.mapOp
  rwa [multiarySize_mapOp, hinner] at h

/-! ### Closure rules for `linearComplexity` -/

/-- Index permutations preserve `linearComplexity`. -/
theorem linearComplexity_reindex {O I O' I' : Type*}
    [Fintype O] [Fintype I] [Fintype O'] [Fintype I']
    (M : Matrix O I K) (eO : O ≃ O') (eI : I ≃ I') :
    linearComplexity (Matrix.reindex eO eI M) = linearComplexity M := by
  have hiff (s : ℕ) : RealizableAtMost (Matrix.reindex eO eI M) s ↔ RealizableAtMost M s := by
    rw [realizableAtMost_iff_of_equiv (eO.symm.trans (Fintype.equivFin O))
          (eI.symm.trans (Fintype.equivFin I)),
        realizableAtMost_iff_of_equiv (Fintype.equivFin O) (Fintype.equivFin I)]
    have heq : Matrix.reindex (eO.symm.trans (Fintype.equivFin O))
        (eI.symm.trans (Fintype.equivFin I)) (Matrix.reindex eO eI M) =
        Matrix.reindex (Fintype.equivFin O) (Fintype.equivFin I) M := by
      ext o i
      simp [Matrix.reindex_apply]
    rw [heq]
  apply le_antisymm
  · exact (linearComplexity_le_iff_realizable _ _).mpr
      ((hiff _).mpr (realizableAtMost_linearComplexity M))
  · exact (linearComplexity_le_iff_realizable _ _).mpr
      ((hiff _).mp (realizableAtMost_linearComplexity _))

/-- Row selection and injective column restriction do not increase `linearComplexity`. -/
theorem linearComplexity_submatrix_le {O I O' I' : Type*}
    [Fintype O] [Fintype I] [Fintype O'] [Fintype I']
    (M : Matrix O I K) (fo : O' → O) (fi : I' ↪ I) :
    linearComplexity (M.submatrix fo fi) ≤ linearComplexity M := by
  classical
  let eO := Fintype.equivFin O
  let eI := Fintype.equivFin I
  let eO' := Fintype.equivFin O'
  let eI' := Fintype.equivFin I'
  obtain ⟨c, hfan, hcomp, hmult⟩ :=
    (realizableAtMost_iff_of_equiv eO eI M _).mp (realizableAtMost_linearComplexity M)
  refine (linearComplexity_le_iff_realizable _ _).mpr
    ((realizableAtMost_iff_of_equiv eO' eI' _ _).mpr ?_)
  let fiFin : Fin (Fintype.card I') ↪ Fin (Fintype.card I) :=
    eI'.symm.toEmbedding.trans (fi.trans eI.toEmbedding)
  let inMap : Fin (Fintype.card I) → Option (K × Fin (Fintype.card I')) :=
    Function.extend fiFin (fun i => some (1, i)) (fun _ => none)
  let foFin : Fin (Fintype.card O') → Fin (Fintype.card O) := eO ∘ fo ∘ eO'.symm
  let c' := (c.comp (scaledOptionWiring inMap)).comapOutputs foFin
  refine ⟨c', hfan.comp ((fanInAtMost_one_scaledOptionWiring inMap).mono (by decide)),
    fun x => funext fun o => ?_, ?_⟩
  · rw [Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_comp, hcomp]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, foFin,
      Function.comp_apply, Equiv.symm_apply_apply]
    have hval (j : Fin (Fintype.card I)) :
        (scaledOptionWiring inMap).eval (affineInterpretation K) x j =
          Function.extend fiFin x (fun _ => 0) j := by
      rw [eval_scaledOptionWiring]
      by_cases hj : ∃ i, fiFin i = j
      · obtain ⟨i, rfl⟩ := hj
        simp [inMap, fiFin.injective.extend_apply]
      · simp [inMap, Function.extend_apply' _ _ _ hj]
    simp_rw [hval]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fiFin))]
    · rw [Finset.sum_image (fun _ _ _ _ h => fiFin.injective h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fiFin.injective.extend_apply]
      simp only [fiFin, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.symm_apply_apply]
    · intro j _ hj
      rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ =>
        hj (hi ▸ Finset.mem_image_of_mem fiFin (Finset.mem_univ i)), mul_zero]
  · change (c.comp (scaledOptionWiring inMap)).multiarySize ≤ linearComplexity M
    rw [multiarySize_comp, multiarySize_scaledOptionWiring, zero_add]
    exact hmult

/-- Matrix multiplication is subadditive under `linearComplexity`. -/
theorem linearComplexity_mul_le {O J I : Type*} [Fintype O] [Fintype J] [Fintype I]
    (M : Matrix O J K) (N : Matrix J I K) :
    linearComplexity (M * N) ≤ linearComplexity M + linearComplexity N := by
  let eO := Fintype.equivFin O
  let eJ := Fintype.equivFin J
  let eI := Fintype.equivFin I
  obtain ⟨cM, hfanM, hcompM, hmultM⟩ :=
    (realizableAtMost_iff_of_equiv eO eJ M _).mp (realizableAtMost_linearComplexity M)
  obtain ⟨cN, hfanN, hcompN, hmultN⟩ :=
    (realizableAtMost_iff_of_equiv eJ eI N _).mp (realizableAtMost_linearComplexity N)
  refine (linearComplexity_le_iff_realizable _ _).mpr
    ((realizableAtMost_iff_of_equiv eO eI _ _).mpr ?_)
  refine ⟨cM.comp cN, hfanM.comp hfanN, fun x => ?_, ?_⟩
  · rw [Circuit.eval_comp, hcompN, hcompM]
    dsimp only
    rw [Matrix.mulVec_mulVec]
    congr 1
    ext o i
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv eJ _ _ fun j => by simp).symm
  · rw [multiarySize_comp]
    omega

/-- Block-diagonal sum of two matrices is subadditive under `linearComplexity`. -/
theorem linearComplexity_fromBlocks_zero {O₁ I₁ O₂ I₂ : Type*}
    [Fintype O₁] [Fintype I₁] [Fintype O₂] [Fintype I₂]
    (M₁ : Matrix O₁ I₁ K) (M₂ : Matrix O₂ I₂ K) :
    linearComplexity (Matrix.fromBlocks M₁ 0 0 M₂) ≤
      linearComplexity M₁ + linearComplexity M₂ := by
  let eO₁ := Fintype.equivFin O₁
  let eI₁ := Fintype.equivFin I₁
  let eO₂ := Fintype.equivFin O₂
  let eI₂ := Fintype.equivFin I₂
  obtain ⟨c₁, hfan₁, hcomp₁, hmult₁⟩ :=
    (realizableAtMost_iff_of_equiv eO₁ eI₁ M₁ _).mp (realizableAtMost_linearComplexity M₁)
  obtain ⟨c₂, hfan₂, hcomp₂, hmult₂⟩ :=
    (realizableAtMost_iff_of_equiv eO₂ eI₂ M₂ _).mp (realizableAtMost_linearComplexity M₂)
  let eO := (eO₁.sumCongr eO₂).trans finSumFinEquiv
  let eI := (eI₁.sumCongr eI₂).trans finSumFinEquiv
  refine (linearComplexity_le_iff_realizable _ _).mpr
    ((realizableAtMost_iff_of_equiv eO eI _ _).mpr ?_)
  refine ⟨c₁.parallel c₂, fanInAtMost_parallel hfan₁ hfan₂, fun x => funext fun o => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective o
    rw [Circuit.eval_parallel]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, eO, eI,
      Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _
      (fun t => Matrix.fromBlocks M₁ 0 0 M₂ ((eO₁.sumCongr eO₂).symm s)
        ((eI₁.sumCongr eI₂).symm t) * x (finSumFinEquiv t))
      (fun j => by rw [finSumFinEquiv.apply_symm_apply])]
    rw [Fintype.sum_sum_type]
    cases s with
    | inl o₁ =>
      simp only [finSumFinEquiv_apply_left, Fin.append_left, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [hcomp₁]
      rfl
    | inr o₂ =>
      simp only [finSumFinEquiv_apply_right, Fin.append_right, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      rw [hcomp₂]
      rfl
  · rw [multiarySize_parallel]
    exact Nat.add_le_add hmult₁ hmult₂

private def blockStepEquiv (X : Type*) (k : ℕ) : (X × Fin k) ⊕ X ≃ X × Fin (k + 1) where
  toFun := Sum.elim (fun p => (p.1, p.2.castSucc)) (fun x => (x, Fin.last k))
  invFun := fun p => Fin.lastCases (Sum.inr p.1) (fun t => Sum.inl (p.1, t)) p.2
  left_inv s := by cases s <;> simp
  right_inv := fun ⟨x, t⟩ => Fin.lastCases (by simp) (fun _ => by simp) t

private theorem linearComplexity_blockDiagonal_fin_sum_le {O I : Type*}
    [Fintype O] [Fintype I] : ∀ {k : ℕ} (M : Fin k → Matrix O I K),
    linearComplexity (Matrix.blockDiagonal M) ≤ ∑ i, linearComplexity (M i)
  | 0, M => by
    refine (linearComplexity_le_iff_realizable _ _).mpr
      ((realizableAtMost_iff_of_equiv (Equiv.equivOfIsEmpty (O × Fin 0) (Fin 0))
        (Equiv.equivOfIsEmpty (I × Fin 0) (Fin 0)) _ _).mpr ?_)
    exact ⟨Circuit.wiring (affineSignature K) Fin.elim0, Circuit.fanInAtMost_wiring _ _,
      fun _ => funext fun o => o.elim0, by simp⟩
  | k + 1, M => by
    have hstep : Matrix.blockDiagonal M =
        Matrix.reindex (blockStepEquiv O k) (blockStepEquiv I k)
          (Matrix.fromBlocks (Matrix.blockDiagonal (M ∘ Fin.castSucc)) 0 0 (M (Fin.last k))) := by
      ext ⟨o, t⟩ ⟨i, t'⟩
      refine Fin.lastCases ?_ (fun t => ?_) t <;> refine Fin.lastCases ?_ (fun t' => ?_) t' <;>
        simp [blockStepEquiv, Matrix.reindex_apply, Matrix.blockDiagonal_apply,
          Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
    rw [hstep, linearComplexity_reindex, Fin.sum_univ_castSucc]
    exact (linearComplexity_fromBlocks_zero _ _).trans
      (Nat.add_le_add (linearComplexity_blockDiagonal_fin_sum_le (M ∘ Fin.castSucc)) le_rfl)

/-- Heterogeneous block-diagonal matrices are subadditive in the block complexities. -/
theorem linearComplexity_blockDiagonal_sum_le {O I T : Type*}
    [Fintype O] [Fintype I] [Fintype T] [DecidableEq T] (M : T → Matrix O I K) :
    linearComplexity (Matrix.blockDiagonal M) ≤ ∑ t, linearComplexity (M t) := by
  let eT := Fintype.equivFin T
  let M' : Fin (Fintype.card T) → Matrix O I K := fun i => M (eT.symm i)
  have hre : Matrix.blockDiagonal M =
      Matrix.reindex ((Equiv.refl O).prodCongr eT.symm) ((Equiv.refl I).prodCongr eT.symm)
        (Matrix.blockDiagonal M') := by
    ext ⟨o, t⟩ ⟨i, t'⟩
    simp [M', Matrix.blockDiagonal_apply]
  rw [hre, linearComplexity_reindex, ← eT.symm.sum_comp (fun t => linearComplexity (M t))]
  exact linearComplexity_blockDiagonal_fin_sum_le M'

/-- Block-diagonal copies of a matrix multiply the gate budget by the block count. -/
theorem linearComplexity_blockDiagonal_le {O I : Type*} [Fintype O] [Fintype I]
    (T : Type*) [Fintype T] [DecidableEq T] (M : Matrix O I K) :
    linearComplexity (Matrix.blockDiagonal fun _ : T => M) ≤
      Fintype.card T * linearComplexity M := by
  simpa [Finset.sum_const, smul_eq_mul] using
    linearComplexity_blockDiagonal_sum_le (fun _ : T => M)

/-- The zero matrix requires no multiary gates. -/
@[simp, scoped grind =]
theorem linearComplexity_zero {O I : Type*} [Fintype O] [Fintype I] :
    linearComplexity (0 : Matrix O I K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (linearComplexity_le_iff_realizable _ 0).mpr
    ((realizableAtMost_iff_of_equiv (Fintype.equivFin O) (Fintype.equivFin I) _ 0).mpr ?_)
  refine ⟨scaledOptionWiring (fun _ => none),
    (fanInAtMost_one_scaledOptionWiring _).mono (by decide),
    fun x => funext fun o => ?_, by rw [multiarySize_scaledOptionWiring]⟩
  simp [eval_scaledOptionWiring]

/-- The identity matrix requires no multiary gates. -/
@[simp, scoped grind =]
theorem linearComplexity_one {I : Type*} [Fintype I] [DecidableEq I] :
    linearComplexity (1 : Matrix I I K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  let e := Fintype.equivFin I
  refine (linearComplexity_le_iff_realizable _ 0).mpr
    ((realizableAtMost_iff_of_equiv e e _ 0).mpr ?_)
  refine ⟨Circuit.wiring (affineSignature K) id, Circuit.fanInAtMost_wiring _ _,
    fun x => funext fun o => ?_, by simp⟩
  have hre : Matrix.reindex e e (1 : Matrix I I K) = 1 := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  dsimp only
  rw [hre, Matrix.one_mulVec, Circuit.eval_wiring]
  rfl

/-- Any diagonal matrix requires no multiary gates. -/
@[simp, scoped grind =]
theorem linearComplexity_diagonal {I : Type*} [Fintype I] [DecidableEq I] (d : I → K) :
    linearComplexity (Matrix.diagonal d) = 0 := by
  apply Nat.eq_zero_of_le_zero
  let e := Fintype.equivFin I
  refine (linearComplexity_le_iff_realizable _ 0).mpr
    ((realizableAtMost_iff_of_equiv e e _ 0).mpr ?_)
  refine ⟨scaledOptionWiring (fun i => some (d (e.symm i), i)),
    (fanInAtMost_one_scaledOptionWiring _).mono (by decide),
    fun x => funext fun o => ?_, by rw [multiarySize_scaledOptionWiring]⟩
  simp [eval_scaledOptionWiring, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.diagonal_apply]

private theorem linearComplexity_fin_one_col {O : Type*} [Fintype O] (M : Matrix O (Fin 1) K) :
    linearComplexity M = 0 := by
  apply Nat.eq_zero_of_le_zero
  let eO := Fintype.equivFin O
  refine (linearComplexity_le_iff_realizable _ 0).mpr
    ((realizableAtMost_iff_of_equiv eO (Equiv.refl (Fin 1)) M 0).mpr ?_)
  refine ⟨scaledOptionWiring (fun o => some (M (eO.symm o) 0, 0)),
    (fanInAtMost_one_scaledOptionWiring _).mono (by decide),
    fun x => funext fun o => ?_, by rw [multiarySize_scaledOptionWiring]⟩
  simp [eval_scaledOptionWiring, Matrix.mulVec, dotProduct, Matrix.reindex_apply]

/-- Any matrix whose nonzero entries all lie in a single column has `linearComplexity = 0`. -/
theorem linearComplexity_eq_zero_of_single_col {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) (i₀ : I) (h : ∀ o i, i ≠ i₀ → M o i = 0) :
    linearComplexity M = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  let col : Matrix O (Fin 1) K := Matrix.of fun o _ => M o i₀
  let row : Matrix (Fin 1) I K :=
    (1 : Matrix I I K).submatrix (fun _ => i₀) (Function.Embedding.refl I)
  have hfac : M = col * row := by
    ext o i
    by_cases hi : i = i₀
    · subst hi; simp [col, row, Matrix.mul_apply, Matrix.one_apply]
    · simp [col, row, Matrix.mul_apply, h o i hi, Ne.symm hi]
  rw [hfac]
  refine (linearComplexity_mul_le col row).trans ?_
  rw [linearComplexity_fin_one_col col, zero_add]
  exact (linearComplexity_submatrix_le _ _ _).trans (by simp)

/-- Kronecker products satisfy the two-stage tensor factorization gate bound
`linearComplexity (M ⊗ₖ N) ≤ |O₂| * linearComplexity M + |I₁| * linearComplexity N`. -/
theorem linearComplexity_kronecker_le {O₁ I₁ O₂ I₂ : Type*}
    [Fintype O₁] [Fintype I₁] [Fintype O₂] [Fintype I₂]
    (M : Matrix O₁ I₁ K) (N : Matrix O₂ I₂ K) :
    linearComplexity (M ⊗ₖ N) ≤
      Fintype.card O₂ * linearComplexity M + Fintype.card I₁ * linearComplexity N := by
  classical
  let L : Matrix (O₁ × O₂) (I₁ × O₂) K := Matrix.blockDiagonal (fun _ : O₂ => M)
  let R : Matrix (I₁ × O₂) (I₁ × I₂) K :=
    Matrix.reindex (Equiv.prodComm O₂ I₁) (Equiv.prodComm I₂ I₁)
      (Matrix.blockDiagonal (fun _ : I₁ => N))
  have hfac : M ⊗ₖ N = L * R := by
    ext ⟨o₁, o₂⟩ ⟨i₁, i₂⟩
    rw [Matrix.kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner (x : I₁) :
        (∑ y : O₂, L (o₁, o₂) (x, y) * R (x, y) (i₁, i₂)) =
          M o₁ x * (if x = i₁ then N o₂ i₂ else 0) := by
      rw [Finset.sum_eq_single o₂]
      · simp [L, R, Matrix.blockDiagonal_apply, Matrix.reindex_apply]
      · intro y _ hy
        simp [L, Matrix.blockDiagonal_apply, Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun x _ => hinner x, Finset.sum_eq_single i₁]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfac]
  refine (linearComplexity_mul_le L R).trans (Nat.add_le_add ?_ ?_)
  · exact linearComplexity_blockDiagonal_le O₂ M
  · rw [linearComplexity_reindex]
    exact linearComplexity_blockDiagonal_le I₁ N

/-- Adding two matrices costs at most the sum of their complexities plus one binary gate per
output row. -/
theorem linearComplexity_add_le {O I : Type*} [Fintype O] [Fintype I]
    (M N : Matrix O I K) :
    linearComplexity (M + N) ≤ linearComplexity M + linearComplexity N + Fintype.card O := by
  let eO := Fintype.equivFin O
  let eI := Fintype.equivFin I
  obtain ⟨cM, hfanM, hcompM, hmultM⟩ :=
    (realizableAtMost_iff_of_equiv eO eI M _).mp (realizableAtMost_linearComplexity M)
  obtain ⟨cN, hfanN, hcompN, hmultN⟩ :=
    (realizableAtMost_iff_of_equiv eO eI N _).mp (realizableAtMost_linearComplexity N)
  refine (linearComplexity_le_iff_realizable _ _).mpr
    ((realizableAtMost_iff_of_equiv eO eI _ _).mpr ?_)
  let addLayer : Circuit (affineSignature K) (Fintype.card O + Fintype.card O) (Fintype.card O) :=
    Circuit.pi fun o =>
      Circuit.oneGate ⟨2, ![1, 1], 0⟩
        ![Fin.castAdd (Fintype.card O) o, Fin.natAdd (Fintype.card O) o]
  have hfanAdd : addLayer.FanInAtMost 2 :=
    Circuit.fanInAtMost_pi fun _ => by simp [Circuit.fanInAtMost_oneGate]
  have hmultAdd : addLayer.multiarySize = Fintype.card O := by
    rw [multiarySize_pi]
    have h1 (o : Fin (Fintype.card O)) :
        (Circuit.oneGate (σ := affineSignature K) ⟨2, ![1, 1], 0⟩
          ![Fin.castAdd (Fintype.card O) o, Fin.natAdd (Fintype.card O) o]).multiarySize = 1 := by
      rw [multiarySize_eq_cost, Circuit.cost_program_oneGate]
      rfl
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  refine ⟨addLayer.comp (cM.append cN), hfanAdd.comp (hfanM.append hfanN),
    fun x => funext fun o => ?_, ?_⟩
  · rw [Circuit.eval_comp]
    simp only [addLayer, Circuit.eval_pi, Circuit.eval_oneGate, affineInterpretation,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, add_zero,
      Circuit.eval_append, Fin.append_left, Fin.append_right]
    rw [hcompM x, hcompN x]
    have hadd : Matrix.reindex eO eI (M + N) = Matrix.reindex eO eI M + Matrix.reindex eO eI N := by
      ext i j; rfl
    simp [hadd, Matrix.add_mulVec]
  · rw [multiarySize_comp, multiarySize_append, hmultAdd]
    omega

private theorem linearComplexity_fin_le_card_mul_pred {O : Type*} [Fintype O] :
    ∀ {n : ℕ} (M : Matrix O (Fin n) K), linearComplexity M ≤ Fintype.card O * (n - 1)
  | 0, M => by
    have hM : M = 0 := by ext o i; exact i.elim0
    rw [hM, linearComplexity_zero]
    exact Nat.zero_le _
  | 1, M => by
    rw [linearComplexity_fin_one_col M]
    exact Nat.zero_le _
  | n + 2, M => by
    let M₀ : Matrix O (Fin (n + 1)) K := Matrix.of fun o i => M o i.castSucc
    let P₀ : Matrix (Fin (n + 1)) (Fin (n + 2)) K :=
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) K).submatrix Fin.castSucc (Function.Embedding.refl _)
    let M₁ : Matrix O (Fin 1) K := Matrix.of fun o _ => M o (Fin.last (n + 1))
    let P₁ : Matrix (Fin 1) (Fin (n + 2)) K :=
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) K).submatrix
        (fun _ => Fin.last (n + 1)) (Function.Embedding.refl _)
    have hsplit : M = M₀ * P₀ + M₁ * P₁ := by
      ext o j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Matrix.add_apply, Matrix.mul_apply, M₀, P₀, M₁, P₁, Matrix.of_apply,
          Matrix.submatrix_apply, Function.Embedding.refl_apply, Matrix.one_apply,
          Fin.castSucc_ne_last, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add,
          Fin.sum_univ_one, mul_one]
      · simp only [Matrix.add_apply, Matrix.mul_apply, M₀, P₀, M₁, P₁, Matrix.of_apply,
          Matrix.submatrix_apply, Function.Embedding.refl_apply, Matrix.one_apply,
          Fin.castSucc_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Fin.sum_univ_one, (Fin.castSucc_ne_last j').symm, add_zero]
    have hP₀ : linearComplexity P₀ = 0 :=
      Nat.eq_zero_of_le_zero ((linearComplexity_submatrix_le _ _ _).trans (by simp))
    have hP₁ : linearComplexity P₁ = 0 :=
      Nat.eq_zero_of_le_zero ((linearComplexity_submatrix_le _ _ _).trans (by simp))
    have hL₀ : linearComplexity (M₀ * P₀) ≤ Fintype.card O * n := by
      refine (linearComplexity_mul_le M₀ P₀).trans ?_
      rw [hP₀, add_zero]
      exact linearComplexity_fin_le_card_mul_pred M₀
    have hL₁ : linearComplexity (M₁ * P₁) = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (linearComplexity_mul_le M₁ P₁).trans ?_
      rw [linearComplexity_fin_one_col M₁, hP₁]
    rw [hsplit]
    calc
      linearComplexity (M₀ * P₀ + M₁ * P₁) ≤
          linearComplexity (M₀ * P₀) + linearComplexity (M₁ * P₁) + Fintype.card O :=
        linearComplexity_add_le _ _
      _ ≤ Fintype.card O * n + 0 + Fintype.card O := Nat.add_le_add_right
        (Nat.add_le_add hL₀ (le_of_eq hL₁)) _
      _ = Fintype.card O * (n + 2 - 1) := by
        simp only [show n + 2 - 1 = n + 1 by omega]
        ring

/-- Any finite matrix `M : Matrix O I K` has `linearComplexity M ≤ |O| * (|I| - 1)`. -/
theorem linearComplexity_le_card_mul_pred {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) :
    linearComplexity M ≤ Fintype.card O * (Fintype.card I - 1) := by
  let M' := Matrix.reindex (Equiv.refl O) (Fintype.equivFin I) M
  rw [← linearComplexity_reindex M (Equiv.refl O) (Fintype.equivFin I)]
  exact linearComplexity_fin_le_card_mul_pred M'

/-- Any rank-one matrix `Matrix.of (fun o i => u o * v i)` has
`linearComplexity ≤ Fintype.card I - 1`. -/
theorem linearComplexity_rankOne_le {O I : Type*} [Fintype O] [Fintype I]
    (u : O → K) (v : I → K) :
    linearComplexity (Matrix.of fun o i => u o * v i) ≤ Fintype.card I - 1 := by
  let U : Matrix O (Fin 1) K := Matrix.of fun o _ => u o
  let V : Matrix (Fin 1) I K := Matrix.of fun _ i => v i
  have hfac : Matrix.of (fun o i => u o * v i) = U * V := by
    ext o i
    simp [U, V, Matrix.mul_apply]
  rw [hfac]
  refine (linearComplexity_mul_le U V).trans ?_
  rw [linearComplexity_fin_one_col U, zero_add]
  simpa using linearComplexity_le_card_mul_pred V

end Realization

/-! ### Diagonal scaling -/

/-- Diagonal input and output scaling can be absorbed into zero-multiary-size unary layers. -/
theorem linearComplexity_diagonal_le {K O I : Type*} [CommSemiring K]
    [Fintype O] [Fintype I] (M : Matrix O I K) (b : O → K) (a : I → K) :
    linearComplexity (Matrix.of fun o i => b o * (a i * M o i)) ≤ linearComplexity M := by
  let eO := Fintype.equivFin O
  let eI := Fintype.equivFin I
  obtain ⟨c, hfan, hcomp, hmult⟩ :=
    (realizableAtMost_iff_of_equiv eO eI M _).mp (realizableAtMost_linearComplexity M)
  refine (linearComplexity_le_iff_realizable _ _).mpr
    ((realizableAtMost_iff_of_equiv eO eI _ _).mpr ?_)
  let pre := scaledOptionWiring (fun i : Fin (Fintype.card I) => some (a (eI.symm i), i))
  let post := scaledOptionWiring (fun o : Fin (Fintype.card O) => some (b (eO.symm o), o))
  refine ⟨post.comp (c.comp pre),
    ((fanInAtMost_one_scaledOptionWiring _).mono (by decide)).comp
      (hfan.comp ((fanInAtMost_one_scaledOptionWiring _).mono (by decide))),
    fun x => funext fun o => ?_, ?_⟩
  · rw [Circuit.eval_comp, eval_scaledOptionWiring, Circuit.eval_comp, hcomp]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, pre, eval_scaledOptionWiring, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm (M _ _), mul_assoc, mul_assoc]
  · rw [multiarySize_comp, multiarySize_comp, multiarySize_scaledOptionWiring,
      multiarySize_scaledOptionWiring, zero_add, add_zero]
    exact hmult

/-! ### Base change along a semiring homomorphism -/

section BaseChange

variable {R S : Type*} [Semiring R] [Semiring S] {n : ℕ}

private def affineMapHom (φ : R →+* S) : (affineSignature R).Hom (affineSignature S) where
  toFun o := ⟨o.arity, φ ∘ o.coeffs, φ o.const⟩
  arity_eq _ := rfl

private def Program.affineCoeff :
    {g : ℕ} → Program (affineSignature R) n g → Wire n g → Fin n → R
  | _, .empty, .input i, j => if j = i then 1 else 0
  | _, .empty, .gate k, _ => k.elim0
  | _, .gate p _, .input i, j => p.affineCoeff (.input i) j
  | _, .gate p line, .gate k, j =>
    Fin.lastCases (∑ a, line.op.coeffs a * p.affineCoeff (line.wires a) j)
      (fun k' => p.affineCoeff (.gate k') j) k

private def Program.affineConst :
    {g : ℕ} → Program (affineSignature R) n g → Wire n g → R
  | _, .empty, .input _ => 0
  | _, .empty, .gate k => k.elim0
  | _, .gate p _, .input i => p.affineConst (.input i)
  | _, .gate p line, .gate k =>
    Fin.lastCases (∑ a, line.op.coeffs a * p.affineConst (line.wires a) + line.op.const)
      (fun k' => p.affineConst (.gate k')) k

private theorem Program.affineCoeff_castSucc {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g) (w : Wire n g) (j : Fin n) :
    (p.gate line).affineCoeff w.castSucc j = p.affineCoeff w j := by
  cases w with
  | input i => rfl
  | gate k => simp [affineCoeff]

private theorem Program.affineConst_castSucc {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g) (w : Wire n g) :
    (p.gate line).affineConst w.castSucc = p.affineConst w := by
  cases w with
  | input i => rfl
  | gate k => simp [affineConst]

private theorem Program.trace_eq_affine {g : ℕ}
    (p : Program (affineSignature R) n g) (x : Fin n → R) (w : Wire n g) :
    p.trace (affineInterpretation R) x w =
      ∑ j, p.affineCoeff w j * x j + p.affineConst w := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      simp only [Program.trace_input, affineCoeff, affineConst, add_zero, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    | gate k => exact k.elim0
  | gate p line ih =>
    refine Wire.lastCases ?_ (fun w' => ?_) w
    · rw [Program.trace_gate_last]
      simp only [affineInterpretation, affineCoeff, affineConst, Fin.lastCases_last, ih,
        mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, add_assoc]
    · rw [Program.trace_gate_castSucc, Program.affineConst_castSucc]
      simp_rw [Program.affineCoeff_castSucc]
      exact ih w'

private theorem Program.affineCoeff_mapOp {g : ℕ}
    (φ : R →+* S) (p : Program (affineSignature R) n g) (w : Wire n g) (j : Fin n) :
    (p.mapOp (affineMapHom φ)).affineCoeff w j = φ (p.affineCoeff w j) := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      by_cases h : j = i <;> simp [affineCoeff, h]
    | gate k => exact k.elim0
  | gate p line ih =>
    obtain ⟨⟨k, a, b⟩, wires⟩ := line
    refine Wire.lastCases ?_ (fun w' => ?_) w
    · simp only [Program.mapOp_gate, affineCoeff, Fin.lastCases_last, Line.mapOp_op,
        Line.mapOp_wires, affineMapHom, Signature.Hom.toFun_eq_coe, map_sum, map_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      change φ (a t) * (p.mapOp (affineMapHom φ)).affineCoeff (wires t) j = _
      rw [ih (wires t)]
    · rw [Program.mapOp_gate, Program.affineCoeff_castSucc, Program.affineCoeff_castSucc]
      exact ih w'

private theorem Program.affineConst_mapOp {g : ℕ}
    (φ : R →+* S) (p : Program (affineSignature R) n g) (w : Wire n g) :
    (p.mapOp (affineMapHom φ)).affineConst w = φ (p.affineConst w) := by
  induction p with
  | empty =>
    cases w with
    | input _ => simp [affineConst]
    | gate k => exact k.elim0
  | gate p line ih =>
    obtain ⟨⟨k, a, b⟩, wires⟩ := line
    refine Wire.lastCases ?_ (fun w' => ?_) w
    · simp only [Program.mapOp_gate, affineConst, Fin.lastCases_last, Line.mapOp_op,
        Line.mapOp_wires, affineMapHom, Signature.Hom.toFun_eq_coe, map_add, map_sum, map_mul]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      change φ (a t) * (p.mapOp (affineMapHom φ)).affineConst (wires t) = _
      rw [ih (wires t)]
    · rw [Program.mapOp_gate, Program.affineConst_castSucc, Program.affineConst_castSucc]
      exact ih w'

private theorem affineConst_output_eq {m : ℕ} (c : Circuit (affineSignature R) n m)
    (M : Matrix (Fin m) (Fin n) R)
    (hcomp : c.Computes (affineInterpretation R) (fun x => M *ᵥ x)) (o : Fin m) :
    c.program.affineConst (c.outputs o) = 0 := by
  have h0 := congrFun (hcomp 0) o
  change c.program.trace (affineInterpretation R) 0 (c.outputs o) = _ at h0
  rw [c.program.trace_eq_affine] at h0
  simpa [Matrix.mulVec_zero] using h0

private theorem affineCoeff_output_eq {m : ℕ} (c : Circuit (affineSignature R) n m)
    (M : Matrix (Fin m) (Fin n) R)
    (hcomp : c.Computes (affineInterpretation R) (fun x => M *ᵥ x)) (o : Fin m) (j : Fin n) :
    c.program.affineCoeff (c.outputs o) j = M o j := by
  have hconst := affineConst_output_eq c M hcomp o
  have hj := congrFun (hcomp (Pi.single j 1)) o
  change c.program.trace (affineInterpretation R) (Pi.single j 1) (c.outputs o) = _ at hj
  rw [c.program.trace_eq_affine, hconst, add_zero] at hj
  simpa [Matrix.mulVec_single_one, Pi.single_apply, mul_ite] using hj

/-- Applying a semiring homomorphism entrywise to a matrix does not increase `linearComplexity`. -/
theorem linearComplexity_map_le {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I R) (φ : R →+* S) :
    linearComplexity (M.map φ) ≤ linearComplexity M := by
  let eO := Fintype.equivFin O
  let eI := Fintype.equivFin I
  obtain ⟨c, hfan, hcomp, hmult⟩ :=
    (realizableAtMost_iff_of_equiv eO eI M _).mp (realizableAtMost_linearComplexity M)
  refine (linearComplexity_le_iff_realizable _ _).mpr
    ((realizableAtMost_iff_of_equiv eO eI _ _).mpr ?_)
  refine ⟨c.mapOp (affineMapHom φ), (Circuit.fanInAtMost_mapOp (c := c) 2).mpr hfan,
    fun y => funext fun o => ?_, by rwa [multiarySize_mapOp]⟩
  have hconst := affineConst_output_eq c (Matrix.reindex eO eI M) hcomp o
  have hcoeff (j) := affineCoeff_output_eq c (Matrix.reindex eO eI M) hcomp o j
  change (c.program.mapOp (affineMapHom φ)).trace (affineInterpretation S) y (c.outputs o) = _
  rw [Program.trace_eq_affine, Program.affineConst_mapOp, hconst, map_zero, add_zero]
  simp only [Program.affineCoeff_mapOp, hcoeff, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.map_apply]

end BaseChange

/-! ### Wire reduction, unconditional rank lower bound, and acyclic state-space realization -/

section StateSpace

variable {R : Type*} [Semiring R] {n : ℕ}

omit [Semiring R] in
private theorem Program.mem_multiaryGates_castSucc {g : ℕ}
    (p : Program (affineSignature R) n g) (line : Line (affineSignature R) n g)
    {k : Fin g} (hk : k ∈ p.multiaryGates) :
    k.castSucc ∈ (p.gate line).multiaryGates := by
  simpa [Program.mem_multiaryGates, Program.lines_gate_castSucc] using hk

omit [Semiring R] in
private theorem Program.mem_multiaryGates_last {g : ℕ}
    (p : Program (affineSignature R) n g) (line : Line (affineSignature R) n g)
    (h : 2 ≤ line.op.arity) :
    Fin.last g ∈ (p.gate line).multiaryGates := by
  simpa [Program.mem_multiaryGates, Program.lines_gate_last] using h

private def Program.wireRef : {g : ℕ} → (p : Program (affineSignature R) n g) → Wire n g →
    Option ((R × Fin n) ⊕ (R × {k : Fin g // k ∈ p.multiaryGates}))
  | _, .empty, .input i => some (.inl (1, i))
  | _, .empty, .gate k => k.elim0
  | _ + 1, .gate p line, w =>
    let lift : {k : Fin _ // k ∈ p.multiaryGates} →
        {k : Fin _ // k ∈ (p.gate line).multiaryGates} :=
      fun k => ⟨k.val.castSucc, p.mem_multiaryGates_castSucc line k.property⟩
    Wire.lastCases
      (if h2 : 2 ≤ line.op.arity then
        some (.inr (1, ⟨Fin.last _, p.mem_multiaryGates_last line h2⟩))
      else if h1 : line.op.arity = 1 then
        let i0 : Fin line.op.arity := ⟨0, by rw [h1]; decide⟩
        let c := line.op.coeffs i0
        match p.wireRef (line.wires i0) with
        | none => none
        | some (.inl (a, i)) => some (.inl (c * a, i))
        | some (.inr (a, k')) => some (.inr (c * a, lift k'))
      else none)
      (fun w' => Option.map (Sum.map id (Prod.map id lift)) (p.wireRef w')) w

private theorem Program.affineCoeff_eq_wireRef {g : ℕ}
    (p : Program (affineSignature R) n g) (w : Wire n g) (j : Fin n) :
    p.affineCoeff w j =
      match p.wireRef w with
      | none => 0
      | some (.inl (a, i)) => if j = i then a else 0
      | some (.inr (a, k)) => a * p.affineCoeff (.gate k.val) j := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate k => exact k.elim0
  | gate p line ih =>
    refine Wire.lastCases ?_ (fun w' => ?_) w
    · dsimp only [Program.wireRef, Wire.lastCases]
      rw [Fin.lastCases_last]
      split_ifs with h2 h1
      · simp only [one_mul]
      · let i0 : Fin line.op.arity := ⟨0, by rw [h1]; decide⟩
        simp only [Program.affineCoeff, Fin.lastCases_last]
        have hsum : (∑ a : Fin line.op.arity, line.op.coeffs a * p.affineCoeff (line.wires a) j) =
            line.op.coeffs i0 * p.affineCoeff (line.wires i0) j := by
          rw [Finset.sum_eq_single i0]
          · intro b _ hb; exact absurd (Fin.ext (by have := b.isLt; omega)) hb
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum, ih (line.wires i0)]
        cases p.wireRef (line.wires i0) with
        | none => simp
        | some s =>
          cases s with
          | inl ai =>
            rcases ai with ⟨a, i⟩; dsimp only
            by_cases hji : j = i
            · rw [ite_eq_left hji, ite_eq_left hji]
            · rw [ite_eq_right hji, ite_eq_right hji, mul_zero]
          | inr ak =>
            rcases ak with ⟨a, k⟩; dsimp only
            rw [Fin.lastCases_castSucc, mul_assoc]
      · simp only [Program.affineCoeff, Fin.lastCases_last]
        exact Finset.sum_eq_zero fun a _ => absurd a.isLt (by omega)
    · have href : (p.gate line).wireRef w'.castSucc =
          Option.map (Sum.map id (Prod.map id
            fun k => ⟨k.val.castSucc, p.mem_multiaryGates_castSucc line k.property⟩))
            (p.wireRef w') := by
        cases w' <;> simp [Program.wireRef, Wire.lastCases]
      rw [p.affineCoeff_castSucc line w' j, ih w', href]
      cases p.wireRef w' with
      | none => rfl
      | some s =>
        cases s with
        | inl ai => rfl
        | inr ak =>
          rcases ak with ⟨a, k⟩
          exact congrArg (a * ·) (p.affineCoeff_castSucc line (.gate k.val) j).symm

/-- Any matrix over a field whose rows each have at least two distinct nonzero entries has
`M.rank ≤ linearComplexity M`. -/
theorem rank_le_linearComplexity_of_two_nonzeros {K O I : Type*} [Field K]
    [Fintype O] [Fintype I] (M : Matrix O I K)
    (h2 : ∀ o : O, ∃ i₁ i₂ : I, i₁ ≠ i₂ ∧ M o i₁ ≠ 0 ∧ M o i₂ ≠ 0) :
    M.rank ≤ linearComplexity M := by
  classical
  let eO := Fintype.equivFin O
  let eI := Fintype.equivFin I
  obtain ⟨c, _, hcomp, hmult⟩ :=
    (realizableAtMost_iff_of_equiv eO eI M _).mp (realizableAtMost_linearComplexity M)
  let M' := Matrix.reindex eO eI M
  have hrow (o : Fin (Fintype.card O)) :
      ∃ a : K, ∃ k : {k : Fin c.size // k ∈ c.program.multiaryGates},
        ∀ j, M' o j = a * c.program.affineCoeff (.gate k.val) j := by
    obtain ⟨i₁, i₂, hne, h1, h2'⟩ := h2 (eO.symm o)
    have h1' : M' o (eI i₁) ≠ 0 := by simpa [M', Matrix.reindex_apply] using h1
    have h2'' : M' o (eI i₂) ≠ 0 := by simpa [M', Matrix.reindex_apply] using h2'
    have hne' : eI i₁ ≠ eI i₂ := fun h => hne (eI.injective h)
    have hcoef (j) : M' o j = c.program.affineCoeff (c.outputs o) j :=
      (affineCoeff_output_eq c M' hcomp o j).symm
    cases hr : c.program.wireRef (c.outputs o) with
    | none =>
      exfalso
      have := c.program.affineCoeff_eq_wireRef (c.outputs o) (eI i₁)
      rw [hr, ← hcoef] at this
      exact h1' this
    | some s =>
      cases s with
      | inl ai =>
        rcases ai with ⟨a, i⟩
        exfalso
        have e1 := c.program.affineCoeff_eq_wireRef (c.outputs o) (eI i₁)
        have e2 := c.program.affineCoeff_eq_wireRef (c.outputs o) (eI i₂)
        rw [hr, ← hcoef] at e1 e2
        dsimp only at e1 e2
        have eq1 : eI i₁ = i := by
          by_contra h
          rw [ite_eq_right h] at e1
          exact h1' e1
        have eq2 : eI i₂ = i := by
          by_contra h
          rw [ite_eq_right h] at e2
          exact h2'' e2
        exact hne' (eq1.trans eq2.symm)
      | inr ak =>
        rcases ak with ⟨a, k⟩
        refine ⟨a, k, fun j => ?_⟩
        have ej := c.program.affineCoeff_eq_wireRef (c.outputs o) j
        rwa [hr, ← hcoef] at ej
  choose a k hk using hrow
  let B : Matrix (Fin (Fintype.card O)) {k : Fin c.size // k ∈ c.program.multiaryGates} K :=
    Matrix.of fun o l => if l = k o then a o else 0
  let V : Matrix {k : Fin c.size // k ∈ c.program.multiaryGates} (Fin (Fintype.card I)) K :=
    Matrix.of fun l j => c.program.affineCoeff (.gate l.val) j
  have hfac : M' = B * V := by
    ext o j
    simp [B, V, Matrix.mul_apply, hk o j]
  have hrank : M.rank = M'.rank := by simp [M']
  rw [hrank, hfac]
  calc
    (B * V).rank ≤ B.rank := Matrix.rank_mul_le_left B V
    _ ≤ Fintype.card {k : Fin c.size // k ∈ c.program.multiaryGates} := B.rank_le_card_width
    _ = c.multiarySize := Fintype.card_coe _
    _ ≤ linearComplexity M := hmult

/-- An invertible square matrix over a field whose rows each have at least two nonzero entries
requires at least `Fintype.card I` multiary linear gates. -/
theorem card_le_linearComplexity_of_det_ne_zero {K I : Type*} [Field K]
    [Fintype I] [DecidableEq I] (M : Matrix I I K) (hdet : M.det ≠ 0)
    (h2 : ∀ o : I, ∃ i₁ i₂ : I, i₁ ≠ i₂ ∧ M o i₁ ≠ 0 ∧ M o i₂ ≠ 0) :
    Fintype.card I ≤ linearComplexity M := by
  simpa [Matrix.rank_of_det_ne_zero hdet] using rank_le_linearComplexity_of_two_nonzeros M h2

/-- An acyclic fan-in-two linear state-space realization of a matrix `M : Matrix (Fin m) (Fin n) K`
with `s` internal states: `C` is strictly lower triangular, each state combines at most two
wires from earlier states and inputs (`C` and `A`), each output reads at most one state or input
(`B` and `D`), and `V = C * V + A`, `M = D + B * V`. -/
structure AcyclicStateSpace {K : Type*} [Semiring K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (s : ℕ) where
  /-- Strictly lower-triangular state-to-state recurrence matrix. -/
  C : Matrix (Fin s) (Fin s) K
  /-- Input-to-state injection matrix. -/
  A : Matrix (Fin s) (Fin n) K
  /-- State-to-output readout matrix. -/
  B : Matrix (Fin m) (Fin s) K
  /-- Direct input-to-output readout matrix. -/
  D : Matrix (Fin m) (Fin n) K
  /-- Matrix of state linear forms in the inputs. -/
  V : Matrix (Fin s) (Fin n) K
  /-- Acyclicity: state `i` depends only on strictly earlier states `j < i`. -/
  strictLower : ∀ i j : Fin s, C i j ≠ 0 → j.val < i.val
  /-- Every state combines at most two entries from `C` and `A`. -/
  stateFanIn : ∀ i : Fin s,
    ∃ (S₁ : Finset (Fin s)) (S₂ : Finset (Fin n)),
      S₁.card + S₂.card ≤ 2 ∧ (∀ j, j ∉ S₁ → C i j = 0) ∧ (∀ j, j ∉ S₂ → A i j = 0)
  /-- Every output reads at most one entry from `B` and `D`. -/
  outputFanIn : ∀ o : Fin m,
    ∃ (S₁ : Finset (Fin s)) (S₂ : Finset (Fin n)),
      S₁.card + S₂.card ≤ 1 ∧ (∀ j, j ∉ S₁ → B o j = 0) ∧ (∀ j, j ∉ S₂ → D o j = 0)
  /-- State equation `C * V + A = V`. -/
  stateEq : C * V + A = V
  /-- Transfer equation `D + B * V = M`. -/
  transferEq : D + B * V = M

private def wireRefStateVec {g : ℕ} {p : Program (affineSignature R) n g}
    (r : Option ((R × Fin n) ⊕ (R × {k : Fin g // k ∈ p.multiaryGates})))
    (l : {k : Fin g // k ∈ p.multiaryGates}) : R :=
  open Classical in
  match r with
  | some (.inr (a, k)) => if l = k then a else 0
  | _ => 0

private def wireRefInputVec {g : ℕ} {p : Program (affineSignature R) n g}
    (r : Option ((R × Fin n) ⊕ (R × {k : Fin g // k ∈ p.multiaryGates}))) (j : Fin n) : R :=
  match r with
  | some (.inl (a, i)) => if j = i then a else 0
  | _ => 0

private theorem wireRef_sum_eq {g : ℕ} (p : Program (affineSignature R) n g) (w : Wire n g)
    (j : Fin n) :
    (∑ l : {k : Fin g // k ∈ p.multiaryGates},
        wireRefStateVec (p.wireRef w) l * p.affineCoeff (.gate l.val) j) +
      wireRefInputVec (p.wireRef w) j = p.affineCoeff w j := by
  classical
  rw [p.affineCoeff_eq_wireRef w j]
  cases hr : p.wireRef w with
  | none => simp [wireRefStateVec, wireRefInputVec]
  | some s =>
    cases s with
    | inl ai => simp [wireRefStateVec, wireRefInputVec]
    | inr ak =>
      rcases ak with ⟨a, k⟩
      simp [wireRefStateVec, wireRefInputVec]

private theorem wireRef_support_le_one {g : ℕ} (p : Program (affineSignature R) n g)
    (r : Option ((R × Fin n) ⊕ (R × {k : Fin g // k ∈ p.multiaryGates}))) :
    ∃ (S₁ : Finset {k : Fin g // k ∈ p.multiaryGates}) (S₂ : Finset (Fin n)),
      S₁.card + S₂.card ≤ 1 ∧
      (∀ l, l ∉ S₁ → wireRefStateVec r l = 0) ∧
      (∀ j, j ∉ S₂ → wireRefInputVec r j = 0) := by
  cases r with
  | none => exact ⟨∅, ∅, by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  | some s =>
    cases s with
    | inl ai =>
      rcases ai with ⟨a, i⟩
      refine ⟨∅, {i}, by simp, fun _ _ => rfl, fun j hj => ?_⟩
      simp [wireRefInputVec, Finset.mem_singleton.not.mp hj]
    | inr ak =>
      rcases ak with ⟨a, k⟩
      refine ⟨{k}, ∅, by simp, fun l hl => ?_, fun _ _ => rfl⟩
      simp [wireRefStateVec, Finset.mem_singleton.not.mp hl]

omit [Semiring R] in
private def liftMultiary {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g) :
    {k : Fin g // k ∈ p.multiaryGates} ↪
      {k : Fin (g + 1) // k ∈ (p.gate line).multiaryGates} :=
  ⟨fun b => ⟨b.val.castSucc, p.mem_multiaryGates_castSucc line b.property⟩,
    fun _ _ h => Subtype.ext (Fin.castSucc_injective _ (congrArg Subtype.val h))⟩

private def prevMultiary {g : ℕ} {p : Program (affineSignature R) n g}
    {line : Line (affineSignature R) n g}
    (k : {k : Fin (g + 1) // k ∈ (p.gate line).multiaryGates}) (h : k.val ≠ Fin.last g) :
    {j : Fin g // j ∈ p.multiaryGates} :=
  ⟨k.val.castPred h, by
    have hk := k.property
    rw [Program.mem_multiaryGates] at hk ⊢
    rwa [← Fin.castSucc_castPred k.val h, Program.lines_gate_castSucc] at hk⟩

omit [Semiring R] in
private theorem prevMultiary_liftMultiary {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g) (b : {k : Fin g // k ∈ p.multiaryGates}) :
    prevMultiary (liftMultiary p line b) (Fin.castSucc_ne_last b.val) = b :=
  Subtype.ext Fin.castPred_castSucc

private theorem sum_multiaryGates_gate {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g)
    (f : {k : Fin g // k ∈ p.multiaryGates} → R)
    (F : {k : Fin (g + 1) // k ∈ (p.gate line).multiaryGates} → R)
    (hlast : ∀ b, b.val = Fin.last g → F b = 0)
    (hlift : ∀ b, F (liftMultiary p line b) = f b) :
    ∑ b, F b = ∑ b, f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (liftMultiary p line)))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun b _ => hlift b
  · intro b _ hb
    by_cases hbl : b.val = Fin.last g
    · exact hlast b hbl
    · exact absurd (Finset.mem_map.mpr ⟨prevMultiary b hbl, Finset.mem_univ _,
        Subtype.ext (Fin.castSucc_castPred b.val hbl)⟩) hb

private def stepStateC {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g)
    (C : Matrix {k : Fin g // k ∈ p.multiaryGates} {k : Fin g // k ∈ p.multiaryGates} R) :
    Matrix {k : Fin (g + 1) // k ∈ (p.gate line).multiaryGates}
      {k : Fin (g + 1) // k ∈ (p.gate line).multiaryGates} R :=
  Matrix.of fun a b =>
    if ha : a.val = Fin.last g then
      if hb : b.val = Fin.last g then 0
      else if h2 : 2 ≤ line.op.arity then
        let i0 : Fin line.op.arity := ⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩
        let i1 : Fin line.op.arity := ⟨1, Nat.lt_of_lt_of_le (by decide) h2⟩
        line.op.coeffs i0 * wireRefStateVec (p.wireRef (line.wires i0)) (prevMultiary b hb) +
        line.op.coeffs i1 * wireRefStateVec (p.wireRef (line.wires i1)) (prevMultiary b hb)
      else 0
    else if hb : b.val = Fin.last g then 0
    else C (prevMultiary a ha) (prevMultiary b hb)

private def stepStateA {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g)
    (A : Matrix {k : Fin g // k ∈ p.multiaryGates} (Fin n) R) :
    Matrix {k : Fin (g + 1) // k ∈ (p.gate line).multiaryGates} (Fin n) R :=
  Matrix.of fun a j =>
    if ha : a.val = Fin.last g then
      if h2 : 2 ≤ line.op.arity then
        let i0 : Fin line.op.arity := ⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩
        let i1 : Fin line.op.arity := ⟨1, Nat.lt_of_lt_of_le (by decide) h2⟩
        line.op.coeffs i0 * wireRefInputVec (p.wireRef (line.wires i0)) j +
        line.op.coeffs i1 * wireRefInputVec (p.wireRef (line.wires i1)) j
      else 0
    else A (prevMultiary a ha) j

private theorem stepStateC_strictLower {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g)
    (C : Matrix {k : Fin g // k ∈ p.multiaryGates} {k : Fin g // k ∈ p.multiaryGates} R)
    (htri : ∀ a b, C a b ≠ 0 → b.val.val < a.val.val)
    (a b : {k : Fin (g + 1) // k ∈ (p.gate line).multiaryGates})
    (hab : stepStateC p line C a b ≠ 0) : b.val.val < a.val.val := by
  simp only [stepStateC, Matrix.of_apply] at hab
  split_ifs at hab with ha hb h2 hb'
  · exact absurd rfl hab
  · rw [ha]; exact Fin.val_lt_last hb
  · exact absurd rfl hab
  · exact absurd rfl hab
  · simpa [prevMultiary] using htri (prevMultiary a ha) (prevMultiary b hb') hab

omit [Semiring R] in
private theorem lastMultiary_two_le {g : ℕ} {p : Program (affineSignature R) n g}
    {line : Line (affineSignature R) n g}
    (a : {k : Fin (g + 1) // k ∈ (p.gate line).multiaryGates}) (ha : a.val = Fin.last g) :
    2 ≤ line.op.arity := by
  have := a.property
  rw [Program.mem_multiaryGates, ha, Program.lines_gate_last] at this
  exact this

private theorem stepState_fanIn {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g)
    (C : Matrix {k : Fin g // k ∈ p.multiaryGates} {k : Fin g // k ∈ p.multiaryGates} R)
    (A : Matrix {k : Fin g // k ∈ p.multiaryGates} (Fin n) R)
    (hsup : ∀ a, ∃ (S₁ : Finset {k : Fin g // k ∈ p.multiaryGates}) (S₂ : Finset (Fin n)),
      S₁.card + S₂.card ≤ 2 ∧ (∀ b, b ∉ S₁ → C a b = 0) ∧ (∀ j, j ∉ S₂ → A a j = 0))
    (a : {k : Fin (g + 1) // k ∈ (p.gate line).multiaryGates}) :
    ∃ (S₁ : Finset {k : Fin (g + 1) // k ∈ (p.gate line).multiaryGates}) (S₂ : Finset (Fin n)),
      S₁.card + S₂.card ≤ 2 ∧ (∀ b, b ∉ S₁ → stepStateC p line C a b = 0) ∧
      (∀ j, j ∉ S₂ → stepStateA p line A a j = 0) := by
  classical
  by_cases ha : a.val = Fin.last g
  · have h2 : 2 ≤ line.op.arity := lastMultiary_two_le a ha
    let i0 : Fin line.op.arity := ⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩
    let i1 : Fin line.op.arity := ⟨1, Nat.lt_of_lt_of_le (by decide) h2⟩
    obtain ⟨S10, S20, hc0, hC0, hA0⟩ := wireRef_support_le_one p (p.wireRef (line.wires i0))
    obtain ⟨S11, S21, hc1, hC1, hA1⟩ := wireRef_support_le_one p (p.wireRef (line.wires i1))
    refine ⟨(S10 ∪ S11).map (liftMultiary p line), S20 ∪ S21, ?_, fun b hb => ?_, fun j hj => ?_⟩
    · rw [Finset.card_map]
      calc (S10 ∪ S11).card + (S20 ∪ S21).card
          ≤ (S10.card + S11.card) + (S20.card + S21.card) :=
            Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
        _ = (S10.card + S20.card) + (S11.card + S21.card) := Nat.add_add_add_comm ..
        _ ≤ 1 + 1 := Nat.add_le_add hc0 hc1
    · simp only [stepStateC, Matrix.of_apply, ha, ↓reduceDIte, h2]
      split_ifs with hbl
      · rfl
      · have hnot : prevMultiary b hbl ∉ S10 ∪ S11 := fun hm =>
          hb (Finset.mem_map.mpr ⟨prevMultiary b hbl, hm,
            Subtype.ext (Fin.castSucc_castPred b.val hbl)⟩)
        rw [hC0 _ (fun h => hnot (Finset.mem_union_left _ h)),
          hC1 _ (fun h => hnot (Finset.mem_union_right _ h)), mul_zero, mul_zero, add_zero]
    · simp only [stepStateA, Matrix.of_apply, ha, ↓reduceDIte, h2]
      rw [hA0 _ (fun h => hj (Finset.mem_union_left _ h)),
        hA1 _ (fun h => hj (Finset.mem_union_right _ h)), mul_zero, mul_zero, add_zero]
  · obtain ⟨S1, S2, hc, hC, hA⟩ := hsup (prevMultiary a ha)
    refine ⟨S1.map (liftMultiary p line), S2, by simpa using hc, fun b hb => ?_, fun j hj => ?_⟩
    · simp only [stepStateC, Matrix.of_apply, ha, ↓reduceDIte]
      split_ifs with hbl
      · rfl
      · exact hC _ fun hm => hb (Finset.mem_map.mpr ⟨prevMultiary b hbl, hm,
          Subtype.ext (Fin.castSucc_castPred b.val hbl)⟩)
    · simp only [stepStateA, Matrix.of_apply, ha, ↓reduceDIte]
      exact hA j hj

private theorem stepState_eq {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g) (hline : line.op.arity ≤ 2)
    (C : Matrix {k : Fin g // k ∈ p.multiaryGates} {k : Fin g // k ∈ p.multiaryGates} R)
    (A : Matrix {k : Fin g // k ∈ p.multiaryGates} (Fin n) R)
    (heq : ∀ a j, p.affineCoeff (.gate a.val) j =
      (∑ b, C a b * p.affineCoeff (.gate b.val) j) + A a j)
    (a : {k : Fin (g + 1) // k ∈ (p.gate line).multiaryGates}) (j : Fin n) :
    (p.gate line).affineCoeff (.gate a.val) j =
      (∑ b, stepStateC p line C a b * (p.gate line).affineCoeff (.gate b.val) j) +
        stepStateA p line A a j := by
  by_cases ha : a.val = Fin.last g
  · have h2 : 2 ≤ line.op.arity := lastMultiary_two_le a ha
    let i0 : Fin line.op.arity := ⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩
    let i1 : Fin line.op.arity := ⟨1, Nat.lt_of_lt_of_le (by decide) h2⟩
    have hsum := sum_multiaryGates_gate p line
      (fun b => (line.op.coeffs i0 * wireRefStateVec (p.wireRef (line.wires i0)) b +
        line.op.coeffs i1 * wireRefStateVec (p.wireRef (line.wires i1)) b) *
        p.affineCoeff (.gate b.val) j)
      (fun b => stepStateC p line C a b * (p.gate line).affineCoeff (.gate b.val) j)
      (fun b hbl => by simp [stepStateC, ha, hbl])
      (fun b => by
        have hne : (liftMultiary p line b).val ≠ Fin.last g := Fin.castSucc_ne_last b.val
        simp only [stepStateC, Matrix.of_apply, ha, ↓reduceDIte, hne, h2, prevMultiary_liftMultiary]
        exact congrArg _ (p.affineCoeff_castSucc line (.gate b.val) j))
    rw [hsum]
    simp only [stepStateA, Matrix.of_apply, ha, ↓reduceDIte, h2, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    have hgate : (p.gate line).affineCoeff (.gate (Fin.last g)) j =
        line.op.coeffs i0 * p.affineCoeff (line.wires i0) j +
        line.op.coeffs i1 * p.affineCoeff (line.wires i1) j := by
      simp only [Program.affineCoeff, Fin.lastCases_last]
      have heqF : (Finset.univ : Finset (Fin line.op.arity)) = {i0, i1} := by
        ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Fin.ext_iff, i0, i1]; omega
      rw [heqF, Finset.sum_pair (by intro h; simp [i0, i1] at h)]
    rw [hgate, ← wireRef_sum_eq p (line.wires i0) j, ← wireRef_sum_eq p (line.wires i1) j,
      mul_add, mul_add]
    dsimp only [i0, i1]
    abel
  · have hsum := sum_multiaryGates_gate p line
      (fun b => C (prevMultiary a ha) b * p.affineCoeff (.gate b.val) j)
      (fun b => stepStateC p line C a b * (p.gate line).affineCoeff (.gate b.val) j)
      (fun b hbl => by simp [stepStateC, ha, hbl])
      (fun b => by
        have hne : (liftMultiary p line b).val ≠ Fin.last g := Fin.castSucc_ne_last b.val
        simp only [stepStateC, Matrix.of_apply, ha, ↓reduceDIte, hne, prevMultiary_liftMultiary]
        exact congrArg _ (p.affineCoeff_castSucc line (.gate b.val) j))
    rw [hsum]
    simp only [stepStateA, Matrix.of_apply, ha, ↓reduceDIte]
    have hcast :
        (.gate a.val : Wire n (g + 1)) = (.gate (prevMultiary a ha).val : Wire n g).castSucc := by
      change Wire.gate a.val = Wire.gate (a.val.castPred ha).castSucc
      rw [Fin.castSucc_castPred]
    rw [hcast, Program.affineCoeff_castSucc]
    exact heq (prevMultiary a ha) j

private theorem program_exists_state_matrices {g : ℕ}
    (p : Program (affineSignature R) n g) (hfan : p.FanInAtMost 2) :
    ∃ (C : Matrix {k : Fin g // k ∈ p.multiaryGates} {k : Fin g // k ∈ p.multiaryGates} R)
      (A : Matrix {k : Fin g // k ∈ p.multiaryGates} (Fin n) R),
      (∀ a b, C a b ≠ 0 → b.val.val < a.val.val) ∧
      (∀ a, ∃ (S₁ : Finset {k : Fin g // k ∈ p.multiaryGates}) (S₂ : Finset (Fin n)),
        S₁.card + S₂.card ≤ 2 ∧ (∀ b, b ∉ S₁ → C a b = 0) ∧ (∀ j, j ∉ S₂ → A a j = 0)) ∧
      (∀ a j, p.affineCoeff (.gate a.val) j =
        (∑ b, C a b * p.affineCoeff (.gate b.val) j) + A a j) := by
  induction p with
  | empty =>
    refine ⟨Matrix.of fun a _ => a.val.elim0, Matrix.of fun a _ => a.val.elim0,
      fun a => a.val.elim0, fun a => a.val.elim0, fun a => a.val.elim0⟩
  | gate p line ih =>
    obtain ⟨C, A, htri, hsup, heq⟩ := ih hfan.1
    exact ⟨stepStateC p line C, stepStateA p line A,
      stepStateC_strictLower p line C htri,
      stepState_fanIn p line C A hsup,
      stepState_eq p line hfan.2 C A heq⟩

/-- Every `Fin`-indexed matrix admits an acyclic fan-in-two linear state-space realization with
`linearComplexity M` states. -/
theorem exists_acyclicStateSpace_of_linearComplexity {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) :
    Nonempty (AcyclicStateSpace M (linearComplexity M)) := by
  classical
  obtain ⟨c, hfan, hcomp, hmult⟩ := (linearComplexity_le_iff M (linearComplexity M)).mp le_rfl
  have hcard : c.program.multiaryGates.card = linearComplexity M :=
    le_antisymm hmult (linearComplexity_le_multiarySize c hfan hcomp)
  obtain ⟨C₀, A₀, htri, hsup, heq⟩ := program_exists_state_matrices c.program hfan
  let e : Fin (linearComplexity M) ≃o {k : Fin c.size // k ∈ c.program.multiaryGates} :=
    c.program.multiaryGates.orderIsoOfFin hcard
  let C : Matrix (Fin (linearComplexity M)) (Fin (linearComplexity M)) R :=
    Matrix.of fun i j => C₀ (e i) (e j)
  let A : Matrix (Fin (linearComplexity M)) (Fin n) R := Matrix.of fun i j => A₀ (e i) j
  let B : Matrix (Fin m) (Fin (linearComplexity M)) R :=
    Matrix.of fun o i => wireRefStateVec (c.program.wireRef (c.outputs o)) (e i)
  let D : Matrix (Fin m) (Fin n) R :=
    Matrix.of fun o j => wireRefInputVec (c.program.wireRef (c.outputs o)) j
  let V : Matrix (Fin (linearComplexity M)) (Fin n) R :=
    Matrix.of fun i j => c.program.affineCoeff (.gate (e i).val) j
  refine ⟨{
    C := C, A := A, B := B, D := D, V := V
    strictLower := fun i j hij => by
      have hlt : e j < e i := htri (e i) (e j) hij
      exact e.lt_iff_lt.mp hlt
    stateFanIn := fun i => by
      obtain ⟨S₁, S₂, hcard, hC, hA⟩ := hsup (e i)
      refine ⟨S₁.map e.symm.toEquiv.toEmbedding, S₂, by simpa using hcard,
        fun j hj => hC (e j) fun hm => hj (Finset.mem_map.mpr ⟨e j, hm, by simp⟩), hA⟩
    outputFanIn := fun o => by
      obtain ⟨S₁, S₂, hcard, hB, hD⟩ :=
        wireRef_support_le_one c.program (c.program.wireRef (c.outputs o))
      refine ⟨S₁.map e.symm.toEquiv.toEmbedding, S₂, by simpa using hcard,
        fun j hj => hB (e j) fun hm => hj (Finset.mem_map.mpr ⟨e j, hm, by simp⟩), hD⟩
    stateEq := by
      ext i j
      simp only [V, C, A, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
      rw [heq (e i) j]
      congr 1
      exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
    transferEq := by
      ext o j
      simp only [B, D, V, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
      rw [← affineCoeff_output_eq c M hcomp o j, ← wireRef_sum_eq c.program (c.outputs o) j,
        add_comm]
      congr 1
      exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
  }⟩

end StateSpace

end Cslib.Circuits
