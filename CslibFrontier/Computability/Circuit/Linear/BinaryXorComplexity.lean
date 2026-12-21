/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.AffineComplexity
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.SumRing

/-!
# Exact Total-Size Tightness and Transposition Duality for `𝔽₂` Linear Complexity

Strengthens `Cslib.Circuits.linearComplexity` (from `AffineComplexity`) over `ZMod 2` via an
internal pure 2-input XOR-chain normal form:
1. **Tight total-size characterization** (`linearComplexity_add_zeroRowPenalty_le_size`,
   `exists_affineCircuit_eq_linearComplexity`): every fan-in-2 affine circuit computing `x ↦ M *ᵥ x`
   has `linearComplexity M + zeroRowPenalty M ≤ c.size`, and there exists an optimal circuit
   attaining both `c.multiarySize = linearComplexity M` and
   `c.size = linearComplexity M + zeroRowPenalty M`.
2. **Exact transposition duality** (`linearComplexity_add_nonzeroRowCount_eq_transpose`): for every
   finite matrix `M : Matrix O I (ZMod 2)`,
   `linearComplexity M + nonzeroRowCount M = linearComplexity Mᵀ + nonzeroColCount M`.

## References
* [P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity
  Theory*][BurgisserClausenShokrollahi1997], Chapter 13
-/

public section
open Finset Matrix Cslib.Circuits
namespace Cslib.Circuits.Linear

private theorem wire_lastCases_last {n g : ℕ} {α : Type*} (a : α) (f : Wire n g → α) :
    Wire.lastCases a f (.gate (Fin.last g)) = a := by simp only [Wire.lastCases, Fin.lastCases_last]
private theorem wire_lastCases_castSucc {n g : ℕ} {α : Type*} (a : α) (f : Wire n g → α)
    (w : Wire n g) : Wire.lastCases a f w.castSucc = f w := by
  cases w with
  | input _ => rfl | gate _ => simp only [Wire.castSucc, Wire.lastCases, Fin.lastCases_castSucc]
private theorem sum_toList_map {α : Type} (S : Finset α) (f : α → ZMod 2) :
    (S.toList.map f).sum = ∑ a ∈ S, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-! ### Section 1: Pure Binary XOR Chains over `ZMod 2` -/

/-- A straight-line sequence of `s` pure 2-input XOR gates on `n` binary inputs. -/
private inductive XorChain (n : ℕ) : ℕ → Type
  /-- The empty chain with zero gates. -/
  | empty : XorChain n 0
  /-- Append one binary XOR gate combining earlier wires `lhs` and `rhs`. -/
  | xor {s : ℕ} (prev : XorChain n s) (lhs rhs : Wire n s) : XorChain n (s + 1)

namespace XorChain

/-- Linear coefficient vector in `Fin n → ZMod 2` computed at wire `w` of an `XorChain`. -/
private def wireVec : ∀ {n s : ℕ}, XorChain n s → Wire n s → (Fin n → ZMod 2)
  | _, _, .empty, .input i => Pi.single i 1
  | _, _, .empty, .gate k => k.elim0
  | _, _, .xor prev lhs rhs, w =>
      Wire.lastCases (prev.wireVec lhs + prev.wireVec rhs) prev.wireVec w
private theorem wireVec_input {n s : ℕ} (c : XorChain n s) (i : Fin n) :
    c.wireVec (.input i) = Pi.single i 1 := by
  induction c with | empty => rfl | xor _ _ _ ih => exact ih
private theorem wireVec_xor_last {n s : ℕ} (c : XorChain n s) (lhs rhs : Wire n s) :
    (c.xor lhs rhs).wireVec (.gate (Fin.last s)) = c.wireVec lhs + c.wireVec rhs :=
  wire_lastCases_last _ _
private theorem wireVec_xor_castSucc {n s : ℕ} (c : XorChain n s) (lhs rhs : Wire n s)
    (w : Wire n s) : (c.xor lhs rhs).wireVec w.castSucc = c.wireVec w :=
  wire_lastCases_castSucc _ _ w
private def gateArg : ∀ {n s : ℕ}, XorChain n s → Bool → Fin s → Wire n s
  | _, _, .empty, _, k => k.elim0
  | _, _, .xor prev lhs rhs, side, k =>
      Fin.lastCases (cond side rhs lhs).castSucc (fun j => (prev.gateArg side j).castSucc) k
private theorem gateArg_lt {n s : ℕ} (c : XorChain n s) (side : Bool) (k j : Fin s)
    (h : c.gateArg side k = .gate j) : j < k := by
  induction c with
  | empty => exact k.elim0
  | @xor s prev lhs rhs ih =>
    refine Fin.lastCases (fun h => ?_) (fun k' h => ?_) k h
    · simp only [gateArg, Fin.lastCases_last] at h; cases harg : cond side rhs lhs with
      | input _ => rw [harg] at h; cases h
      | gate j' =>
        rw [harg] at h; simp only [Wire.castSucc, Wire.gate.injEq] at h
        exact h ▸ Fin.castSucc_lt_last j'
    · simp only [gateArg, Fin.lastCases_castSucc] at h; cases hp : prev.gateArg side k' with
      | input _ => rw [hp] at h; cases h
      | gate j' =>
        rw [hp] at h; simp only [Wire.castSucc, Wire.gate.injEq] at h
        exact h ▸ Fin.castSucc_lt_castSucc_iff.mpr (ih k' j' hp)
private theorem wireVec_gate {n s : ℕ} (c : XorChain n s) (k : Fin s) :
    c.wireVec (.gate k) = c.wireVec (c.gateArg false k) + c.wireVec (c.gateArg true k) := by
  induction c with
  | empty => exact k.elim0
  | @xor s prev lhs rhs ih =>
    refine Fin.lastCases (by simp only [wireVec_xor_last, gateArg, Fin.lastCases_last,
        Bool.cond_false, Bool.cond_true, wireVec_xor_castSucc])
      (fun k' => by
        simp only [gateArg, Fin.lastCases_castSucc]
        rw [show Wire.gate k'.castSucc = (Wire.gate k' : Wire n s).castSucc from rfl,
          wireVec_xor_castSucc, wireVec_xor_castSucc, wireVec_xor_castSucc]; exact ih k') k
private def ComputesRows {n m s : ℕ} (c : XorChain n s)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  ∀ i : Fin m, M i ≠ 0 → ∃ w : Wire n s, c.wireVec w = M i
private def toProgram : ∀ {n s : ℕ}, XorChain n s → Program (affineSignature (ZMod 2)) n s
  | _, _, .empty => .empty
  | _, _, .xor prev lhs rhs => prev.toProgram.gate ⟨⟨2, ![1, 1], 0⟩, ![lhs, rhs]⟩
private theorem toProgram_fanInAtMost {n s : ℕ} (c : XorChain n s) : c.toProgram.FanInAtMost 2 := by
  induction c with | empty => trivial | xor _ _ _ ih => exact ⟨ih, le_rfl⟩
private theorem toProgram_multiaryGates_card {n s : ℕ} (c : XorChain n s) :
    c.toProgram.multiaryGates.card = s := by
  induction c with
  | empty => rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; exact fun k => k.elim0
  | xor _ _ _ ih => rw [toProgram, Program.card_multiaryGates_gate_of_le _ _ le_rfl, ih]
private theorem trace_toProgram {n s : ℕ} (c : XorChain n s) (x : Fin n → ZMod 2) (w : Wire n s) :
    c.toProgram.trace (affineInterpretation (ZMod 2)) x w = c.wireVec w ⬝ᵥ x := by
  induction c with
  | empty => cases w with
    | input i => rw [toProgram, Program.trace_input, wireVec, single_dotProduct, one_mul]
    | gate k => exact k.elim0
  | xor prev lhs rhs ih =>
    refine Wire.lastCases ?_ (fun w' => by
      rw [toProgram, Program.trace_gate_castSucc, wireVec_xor_castSucc]; exact ih w') w
    rw [toProgram, Program.trace_gate_last, wireVec_xor_last]
    simp only [affineInterpretation_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, add_zero, ih, add_dotProduct]

end XorChain

/-! ### Section 2: Complexity Measures and Exact Affine-to-Pure-XOR Equivalence -/

private noncomputable def xorChainComplexity {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ℕ :=
  sInf {s : ℕ | ∃ c : XorChain n s, c.ComputesRows M}

private theorem xorChainComplexity_le_of_computesRows {m n s : ℕ}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} {c : XorChain n s} (hc : c.ComputesRows M) :
    xorChainComplexity M ≤ s :=
  Nat.sInf_le ⟨c, hc⟩

open scoped Classical in
/-- Additive zero-row gate penalty: `1` if `M` has an all-zero row, `0` otherwise. -/
noncomputable def zeroRowPenalty {O I : Type*} (M : Matrix O I (ZMod 2)) : ℕ :=
  if ∃ i : O, M i = 0 then 1 else 0

open scoped Classical in
/-- Number of nonzero rows of `M`. -/
@[expose] noncomputable def nonzeroRowCount {O I : Type*} [Fintype O]
    (M : Matrix O I (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun i : O => M i ≠ 0).card

open scoped Classical in
/-- Number of nonzero columns of `M`. -/
@[expose] noncomputable def nonzeroColCount {O I : Type*} [Fintype I]
    (M : Matrix O I (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun j : I => (fun i : O => M i j) ≠ 0).card

/-- A matrix whose rows are all nonzero has `nonzeroRowCount M = Fintype.card O`. -/
theorem nonzeroRowCount_eq_of_forall_ne_zero {O I : Type*} [Fintype O]
    {M : Matrix O I (ZMod 2)} (h : ∀ i : O, M i ≠ 0) :
    nonzeroRowCount M = Fintype.card O := by
  classical
  simp only [nonzeroRowCount, Finset.filter_true_of_mem fun i _ => h i, Finset.card_univ]

/-- A matrix whose columns are all nonzero has `nonzeroColCount M = Fintype.card I`. -/
theorem nonzeroColCount_eq_of_forall_ne_zero {O I : Type*} [Fintype I]
    {M : Matrix O I (ZMod 2)} (h : ∀ j : I, (fun i : O => M i j) ≠ 0) :
    nonzeroColCount M = Fintype.card I := by
  classical
  simp only [nonzeroColCount, Finset.filter_true_of_mem fun j _ => h j, Finset.card_univ]

/-- Transposing a matrix exchanges nonzero rows and nonzero columns. -/
@[simp] theorem nonzeroRowCount_transpose {O I : Type*} [Fintype I]
    (M : Matrix O I (ZMod 2)) : nonzeroRowCount Mᵀ = nonzeroColCount M := by
  classical exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)

/-- Transposing a matrix exchanges nonzero columns and nonzero rows. -/
@[simp] theorem nonzeroColCount_transpose {O I : Type*} [Fintype O]
    (M : Matrix O I (ZMod 2)) : nonzeroColCount Mᵀ = nonzeroRowCount M := by
  rw [← nonzeroRowCount_transpose, Matrix.transpose_transpose]

/-- The zero matrix has zero nonzero rows. -/
@[simp] theorem nonzeroRowCount_zero {O I : Type*} [Fintype O] :
    nonzeroRowCount (0 : Matrix O I (ZMod 2)) = 0 := by
  classical
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ => not_not.mpr rfl)

/-- The zero matrix has zero nonzero columns. -/
@[simp] theorem nonzeroColCount_zero {O I : Type*} [Fintype I] :
    nonzeroColCount (0 : Matrix O I (ZMod 2)) = 0 := by
  rw [← nonzeroRowCount_transpose, Matrix.transpose_zero, nonzeroRowCount_zero]

/-- The number of nonzero rows of `M` is at most `Fintype.card O`. -/
theorem nonzeroRowCount_le {O I : Type*} [Fintype O] (M : Matrix O I (ZMod 2)) :
    nonzeroRowCount M ≤ Fintype.card O := by
  classical
  simpa only [nonzeroRowCount, Finset.card_univ] using
    Finset.card_filter_le (s := (Finset.univ : Finset O)) (p := fun i => M i ≠ 0)

/-- The number of nonzero columns of `M` is at most `Fintype.card I`. -/
theorem nonzeroColCount_le {O I : Type*} [Fintype I] (M : Matrix O I (ZMod 2)) :
    nonzeroColCount M ≤ Fintype.card I := by
  rw [← nonzeroRowCount_transpose]
  exact nonzeroRowCount_le Mᵀ

/-- A matrix with no zero rows has `zeroRowPenalty = 0`. -/
theorem zeroRowPenalty_eq_zero {O I : Type*} {M : Matrix O I (ZMod 2)}
    (h : ∀ i : O, M i ≠ 0) : zeroRowPenalty M = 0 := by
  classical
  simp only [zeroRowPenalty, show ¬ ∃ i : O, M i = 0 from fun ⟨i, hi⟩ => h i hi, ↓reduceIte]

/-- A matrix with at least one zero row has `zeroRowPenalty = 1`. -/
theorem zeroRowPenalty_eq_one {O I : Type*} {M : Matrix O I (ZMod 2)}
    (h : ∃ i : O, M i = 0) : zeroRowPenalty M = 1 := by
  classical simp only [zeroRowPenalty, h, ↓reduceIte]

private theorem nonzeroRowCount_reindex {O I O' I' : Type*} [Fintype O] [Fintype O']
    (M : Matrix O I (ZMod 2)) (eO : O ≃ O') (eI : I ≃ I') :
    nonzeroRowCount (Matrix.reindex eO eI M) = nonzeroRowCount M := by
  classical
  refine Finset.card_bij (fun i _ => eO.symm i) (fun i hi => ?_)
    (fun _ _ _ _ h => eO.symm.injective h) (fun i hi => ⟨eO i, ?_, eO.symm_apply_apply i⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h0 => hi (funext fun j => by
      simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Pi.zero_apply] using
        congrFun h0 (eI.symm j))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h0 => hi (funext fun j => by
      simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Pi.zero_apply] using congrFun h0 (eI j))

private def affineWireVec {n g : ℕ} (p : Program (affineSignature (ZMod 2)) n g)
    (w : Wire n g) : Fin n → ZMod 2 :=
  fun j => p.trace (affineInterpretation (ZMod 2)) (Pi.single j 1) w -
    p.trace (affineInterpretation (ZMod 2)) 0 w
private theorem affineWireVec_input {n g : ℕ} (p : Program (affineSignature (ZMod 2)) n g)
    (i : Fin n) : affineWireVec p (.input i) = Pi.single i 1 := funext fun _ => by
  simp only [affineWireVec, Program.trace_input, Pi.zero_apply, sub_zero, Pi.single_apply, eq_comm]
private theorem affineWireVec_gate_castSucc {n g : ℕ} (p : Program (affineSignature (ZMod 2)) n g)
    (line : Line (affineSignature (ZMod 2)) n g) (w : Wire n g) :
    affineWireVec (p.gate line) w.castSucc = affineWireVec p w :=
  funext fun _ => by simp only [affineWireVec, Program.trace_gate_castSucc]
private theorem affineWireVec_gate_last {n g : ℕ} (p : Program (affineSignature (ZMod 2)) n g)
    (line : Line (affineSignature (ZMod 2)) n g) :
    affineWireVec (p.gate line) (.gate (Fin.last g)) =
      ∑ a, line.op.coeffs a • affineWireVec p (line.wires a) := funext fun _ => by
  sum_ring [affineWireVec, Program.trace_gate_last, affineInterpretation, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

private theorem affine_gate_eq_xor_of_not_repr {n g : ℕ}
    (p : Program (affineSignature (ZMod 2)) n g)
    (line : Line (affineSignature (ZMod 2)) n g)
    (hline_fan : (affineSignature (ZMod 2)).Arity line.op ≤ 2)
    (hv0 : affineWireVec (p.gate line) (.gate (Fin.last g)) ≠ 0)
    (hnot_smul : ∀ (c : ZMod 2) (u : Wire n g),
      affineWireVec (p.gate line) (.gate (Fin.last g)) ≠ c • affineWireVec p u) :
    2 ≤ (affineSignature (ZMod 2)).Arity line.op ∧
      ∃ w₀ w₁ : Wire n g,
        affineWireVec (p.gate line) (.gate (Fin.last g)) =
          affineWireVec p w₀ + affineWireVec p w₁ := by
  rcases line with ⟨⟨k, a, b⟩, ws⟩
  dsimp only [affineSignature] at hline_fan
  have hk2 : k = 2 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact absurd (by simp only [affineWireVec_gate_last, Finset.univ_eq_empty, Finset.sum_empty])
        hv0
    · exact absurd (by simp only [affineWireVec_gate_last, Fin.sum_univ_one])
        (hnot_smul (a 0) (ws 0))
    · rfl
  subst hk2
  have hv2 : affineWireVec (p.gate ⟨⟨2, a, b⟩, ws⟩) (.gate (Fin.last g)) =
      a 0 • affineWireVec p (ws 0) + a 1 • affineWireVec p (ws 1) := by
    simp only [affineWireVec_gate_last, Fin.sum_univ_two]
  have ha0 : a 0 = 1 := (ZMod.eq_zero_or_one (a 0)).resolve_left fun h0 =>
    hnot_smul (a 1) (ws 1) (by rwa [h0, zero_smul, zero_add] at hv2)
  have ha1 : a 1 = 1 := (ZMod.eq_zero_or_one (a 1)).resolve_left fun h0 =>
    hnot_smul (a 0) (ws 0) (by rwa [h0, zero_smul, add_zero] at hv2)
  rw [ha0, ha1, one_smul, one_smul] at hv2
  exact ⟨le_rfl, ws 0, ws 1, hv2⟩

open scoped Classical in
private structure AffineXorReduction {n g : ℕ}
    (p : Program (affineSignature (ZMod 2)) n g) where
  gates : ℕ
  chain : XorChain n gates
  rep : Wire n g → Option (Wire n gates)
  gates_le_multiary : gates ≤ p.multiaryGates.card
  gates_add_zero_le :
    gates + (if ∃ k : Fin g, affineWireVec p (.gate k) = 0 then 1 else 0) ≤ g
  rep_eq_none : ∀ w, rep w = none ↔ affineWireVec p w = 0
  wireVec_of_rep : ∀ w u, rep w = some u → chain.wireVec u = affineWireVec p w

open scoped Classical in
private theorem exists_xorChain_of_affineProgram {n g : ℕ}
    (p : Program (affineSignature (ZMod 2)) n g) (hfan : p.FanInAtMost 2) :
    Nonempty (AffineXorReduction p) := by
  induction p with
  | empty =>
    exact ⟨⟨0, .empty, fun | .input i => some (.input i) | .gate k => k.elim0, Nat.zero_le _,
      by simp only [IsEmpty.exists_iff, ↓reduceIte, add_zero, le_rfl],
      fun
        | .input i => iff_of_false (by simp) fun h =>
            one_ne_zero (α := ZMod 2) (by simpa [affineWireVec_input] using congrFun h i)
        | .gate k => k.elim0,
      fun
        | .input i, _, hu =>
            Option.some.inj hu ▸ (XorChain.wireVec_input _ _).trans (affineWireVec_input _ _).symm
        | .gate k, _, _ => k.elim0⟩⟩
  | @gate g p line ih =>
    rcases hfan with ⟨hp_fan, hline_fan⟩
    obtain ⟨r⟩ := ih hp_fan
    let v := affineWireVec (p.gate line) (.gate (Fin.last g))
    have hmult_le : p.multiaryGates.card ≤ (p.gate line).multiaryGates.card := by
      by_cases h2 : 2 ≤ (affineSignature (ZMod 2)).Arity line.op
      · rw [Program.card_multiaryGates_gate_of_le p line h2]
        exact Nat.le_succ _
      · rw [Program.card_multiaryGates_gate_of_lt p line h2]
    have hgate_le : p.multiaryGates.card ≤ g :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin g)
    have hzero_iff (hv0 : v ≠ 0) :
        (∃ k : Fin (g + 1), affineWireVec (p.gate line) (.gate k) = 0) ↔
        (∃ k : Fin g, affineWireVec p (.gate k) = 0) :=
      ⟨fun ⟨k, hk⟩ => Fin.lastCases (fun h => absurd h hv0) (fun j hj => ⟨j, by
          rwa [show Wire.gate j.castSucc = (Wire.gate j : Wire n g).castSucc from rfl,
            affineWireVec_gate_castSucc] at hj⟩) k hk,
       fun ⟨k, hk⟩ => ⟨k.castSucc, by
          rw [show Wire.gate k.castSucc = (Wire.gate k : Wire n g).castSucc from rfl,
            affineWireVec_gate_castSucc]
          exact hk⟩⟩
    by_cases hreuse : ∃ opt : Option (Wire n r.gates),
        (opt = none ↔ v = 0) ∧ ∀ u, opt = some u → r.chain.wireVec u = v
    · obtain ⟨opt, ho1, ho2⟩ := hreuse
      refine ⟨⟨r.gates, r.chain, Wire.lastCases opt r.rep, r.gates_le_multiary.trans hmult_le, ?_,
        fun w => Wire.lastCases (by simpa only [wire_lastCases_last] using ho1)
          (fun w' => by
            simpa only [wire_lastCases_castSucc, affineWireVec_gate_castSucc] using
              r.rep_eq_none w')
          w,
        fun w u hu => Wire.lastCases (fun h => ho2 u (by simpa only [wire_lastCases_last] using h))
          (fun w' h => by
            rw [affineWireVec_gate_castSucc]
            exact r.wireVec_of_rep w' u (by simpa only [wire_lastCases_castSucc] using h)) w hu⟩⟩
      have := r.gates_le_multiary
      have := r.gates_add_zero_le
      by_cases hv0 : v = 0
      · split_ifs <;> omega
      · simp only [hzero_iff hv0]
        omega
    · have hv0 : v ≠ 0 := fun h => hreuse ⟨none, iff_of_true rfl h, fun _ h' => by cases h'⟩
      have hex (u : Wire n r.gates) : r.chain.wireVec u ≠ v := fun hu => hreuse ⟨some u,
        iff_of_false (by simp only [reduceCtorEq, not_false_eq_true]) hv0,
        fun _ h => Option.some.inj h ▸ hu⟩
      have hnot_smul (c : ZMod 2) (u : Wire n g) (h : v = c • affineWireVec p u) : False := by
        rcases ZMod.eq_zero_or_one c with rfl | rfl
        · exact hv0 (by rwa [zero_smul] at h)
        · rw [one_smul] at h
          cases hr : r.rep u with
          | none => exact hv0 (h.trans ((r.rep_eq_none u).mp hr))
          | some w => exact hex w ((r.wireVec_of_rep u w hr).trans h.symm)
      obtain ⟨h2, w₀, w₁, hv2⟩ := affine_gate_eq_xor_of_not_repr p line hline_fan hv0 hnot_smul
      cases hrep0 : r.rep w₀ with
      | none => exact False.elim (hnot_smul 1 w₁
          (by simpa [v, (r.rep_eq_none w₀).mp hrep0] using hv2))
      | some u₀ =>
        cases hrep1 : r.rep w₁ with
        | none => exact False.elim (hnot_smul 1 w₀
            (by simpa [v, (r.rep_eq_none w₁).mp hrep1] using hv2))
        | some u₁ =>
          refine ⟨⟨r.gates + 1, r.chain.xor u₀ u₁,
            Wire.lastCases (some (.gate (Fin.last r.gates)))
              (fun w' => (r.rep w').map Wire.castSucc), ?_, ?_,
            fun w => Wire.lastCases (by simpa [wire_lastCases_last] using hv0)
              (fun w' => by
                simpa [wire_lastCases_castSucc, affineWireVec_gate_castSucc] using r.rep_eq_none w')
              w,
            fun w u hu => Wire.lastCases
              (fun h => by
                rcases Option.some.inj (by simpa [wire_lastCases_last] using h) with rfl
                rw [XorChain.wireVec_xor_last, r.wireVec_of_rep w₀ u₀ hrep0,
                  r.wireVec_of_rep w₁ u₁ hrep1, hv2])
              (fun w' h => by
                obtain ⟨u', hu', rfl⟩ :=
                  Option.map_eq_some_iff.mp (by simpa [wire_lastCases_castSucc] using h)
                rw [XorChain.wireVec_xor_castSucc, affineWireVec_gate_castSucc]
                exact r.wireVec_of_rep w' u' hu') w hu⟩⟩
          · rw [Program.card_multiaryGates_gate_of_le p _ h2]
            exact Nat.add_le_add_right r.gates_le_multiary 1
          · have := r.gates_add_zero_le
            simp only [hzero_iff hv0]
            omega

private structure FoldAddProgram {m g : ℕ}
    (p : Program (affineSignature (ZMod 2)) m g) (ws : List (Wire m g)) where
  added : ℕ
  prog : Program (affineSignature (ZMod 2)) m (g + added)
  out : Wire m (g + added)
  fanIn : prog.FanInAtMost 2
  multiary_card : prog.multiaryGates.card = p.multiaryGates.card + (ws.length - 1)
  trace_castAdd : ∀ y (u : Wire m g),
    prog.trace (affineInterpretation (ZMod 2)) y (u.castAdd added) =
      p.trace (affineInterpretation (ZMod 2)) y u
  trace_out : ∀ y, prog.trace (affineInterpretation (ZMod 2)) y out =
    (ws.map (p.trace (affineInterpretation (ZMod 2)) y)).sum

private theorem exists_foldAdd_program {m g : ℕ} (p : Program (affineSignature (ZMod 2)) m g)
    (hfan : p.FanInAtMost 2) (z : Wire m g)
    (hz : ∀ y, p.trace (affineInterpretation (ZMod 2)) y z = 0) (ws : List (Wire m g)) :
    Nonempty (FoldAddProgram p ws) := by
  induction ws with
  | nil =>
    exact ⟨⟨0, p, z, hfan, by simp only [List.length_nil, Nat.zero_sub, add_zero],
      fun _ u => by cases u <;> rfl,
      fun y => by simpa only [List.map_nil, List.sum_nil] using hz y⟩⟩
  | cons w ws ih => cases ws with
    | nil =>
      exact ⟨⟨0, p, w, hfan, by simp only [List.length_singleton, Nat.sub_self, add_zero],
        fun _ u => by cases u <;> rfl,
        fun _ => by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]⟩⟩
    | cons _ _ =>
      obtain ⟨f⟩ := ih
      let line : Line (affineSignature (ZMod 2)) m (g + f.added) :=
        ⟨⟨2, ![1, 1], 0⟩, ![w.castAdd f.added, f.out]⟩
      refine ⟨⟨f.added + 1, f.prog.gate line, .gate (Fin.last (g + f.added)), ⟨f.fanIn, le_rfl⟩,
        ?_, fun y u => by
          rw [show u.castAdd (f.added + 1) = (u.castAdd f.added).castSucc by cases u <;> rfl,
            Program.trace_gate_castSucc, f.trace_castAdd],
        fun y => by
          rw [Program.trace_gate_last]
          simp only [line, affineInterpretation_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, one_mul, add_zero, f.trace_castAdd, f.trace_out, List.map_cons,
            List.sum_cons]⟩⟩
      rw [Program.card_multiaryGates_gate_of_le f.prog line le_rfl, f.multiary_card]
      simp only [List.length_cons]
      omega

private theorem affineWireVec_outputs_eq {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    {c : Circuit (affineSignature (ZMod 2)) n m}
    (hcomp : c.Computes (affineInterpretation (ZMod 2)) fun x => M *ᵥ x) (i : Fin m) :
    affineWireVec c.program (c.outputs i) = M i := funext fun j => by
  have h1 := congrFun (hcomp (Pi.single j 1)) i
  have h0 := congrFun (hcomp 0) i
  simp only [Circuit.eval, Function.comp_apply, Matrix.mulVec_single_one, Matrix.mulVec_zero,
    Pi.zero_apply, Matrix.col_apply] at h1 h0
  simp only [affineWireVec, h1, h0, sub_zero]

private theorem AffineXorReduction.computesRows {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} {c : Circuit (affineSignature (ZMod 2)) n m}
    (r : AffineXorReduction c.program)
    (hcomp : c.Computes (affineInterpretation (ZMod 2)) fun x => M *ᵥ x) :
    r.chain.ComputesRows M := fun i hi => by
  have hrow := affineWireVec_outputs_eq hcomp i
  cases hrep : r.rep (c.outputs i) with
  | none => exact absurd (hrow.symm.trans ((r.rep_eq_none (c.outputs i)).mp hrep)) hi
  | some u => exact ⟨u, (r.wireVec_of_rep (c.outputs i) u hrep).trans hrow⟩

private theorem exists_xorChain_eq_xorChainComplexity {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ c : XorChain n (xorChainComplexity M), c.ComputesRows M := by
  obtain ⟨c, hfan, hcomp, _⟩ := (linearComplexity_le_iff M (linearComplexity M)).mp le_rfl
  obtain ⟨r⟩ := exists_xorChain_of_affineProgram c.program hfan
  exact Nat.sInf_mem (⟨r.gates, r.chain, r.computesRows hcomp⟩ :
    ({s : ℕ | ∃ c : XorChain n s, c.ComputesRows M}).Nonempty)

private theorem xorChainComplexity_le_multiarySize {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    {c : Circuit (affineSignature (ZMod 2)) n m} (hfan : c.FanInAtMost 2)
    (hcomp : c.Computes (affineInterpretation (ZMod 2)) fun x => M *ᵥ x) :
    xorChainComplexity M ≤ c.multiarySize := by
  obtain ⟨r⟩ := exists_xorChain_of_affineProgram c.program hfan
  exact (xorChainComplexity_le_of_computesRows (r.computesRows hcomp)).trans r.gates_le_multiary

private theorem exists_affineCircuit_eq_xorChainComplexity {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ c : Circuit (affineSignature (ZMod 2)) n m,
      c.FanInAtMost 2 ∧ c.Computes (affineInterpretation (ZMod 2)) (fun x => M *ᵥ x) ∧
      c.multiarySize = xorChainComplexity M ∧ c.size = xorChainComplexity M + zeroRowPenalty M := by
  classical
  obtain ⟨ch, hch⟩ := exists_xorChain_eq_xorChainComplexity M; let s := xorChainComplexity M
  by_cases hz : ∃ i : Fin m, M i = 0
  · let zl : Line (affineSignature (ZMod 2)) n s := ⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩
    refine ⟨⟨ch.toProgram.gate zl, fun i =>
      if h : M i = 0 then .gate (Fin.last s) else (Classical.choose (hch i h)).castSucc⟩,
      ⟨ch.toProgram_fanInAtMost, Nat.zero_le 2⟩, fun x => funext fun i => ?_, by
        simp only [Circuit.multiarySize]
        rw [Program.card_multiaryGates_gate_of_lt ch.toProgram zl (Nat.not_le.mpr Nat.zero_lt_two),
          ch.toProgram_multiaryGates_card], by simp only [zeroRowPenalty_eq_one hz]⟩
    simp only [Circuit.eval, Function.comp_apply, Matrix.mulVec]; by_cases h0 : M i = 0
    · simp only [h0, ↓reduceDIte, zero_dotProduct]; dsimp only [s]; rw [Program.trace_gate_last]
      simp only [zl, affineInterpretation, Fin.sum_univ_zero, add_zero]
    · simp only [h0, ↓reduceDIte, Program.trace_gate_castSucc, XorChain.trace_toProgram,
        Classical.choose_spec (hch i h0)]
  · refine ⟨⟨ch.toProgram, fun i => Classical.choose (hch i fun h0 => hz ⟨i, h0⟩)⟩,
      ch.toProgram_fanInAtMost, fun x => funext fun i => by
        simp only [Circuit.eval, Function.comp_apply, XorChain.trace_toProgram,
          Classical.choose_spec (hch i fun h0 => hz ⟨i, h0⟩), Matrix.mulVec],
      ch.toProgram_multiaryGates_card,
      by simp only [zeroRowPenalty_eq_zero (fun i h0 => hz ⟨i, h0⟩), add_zero]⟩

private theorem xorChainComplexity_eq_linearComplexity {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    xorChainComplexity M = linearComplexity M :=
  le_antisymm
    (by
      obtain ⟨c, hfan, hcomp, hmult⟩ := (linearComplexity_le_iff M (linearComplexity M)).mp le_rfl
      exact (xorChainComplexity_le_multiarySize hfan hcomp).trans hmult)
    (by
      obtain ⟨c, hfan, hcomp, hmult, _⟩ := exists_affineCircuit_eq_xorChainComplexity M
      exact hmult ▸ linearComplexity_le_multiarySize c hfan hcomp)

/-- **Affine-to-pure-XOR lower bound (total size):**
`linearComplexity M + zeroRowPenalty M ≤ c.size`. -/
theorem linearComplexity_add_zeroRowPenalty_le_size {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} {c : Circuit (affineSignature (ZMod 2)) n m}
    (hfan : c.FanInAtMost 2)
    (hcomp : c.Computes (affineInterpretation (ZMod 2)) fun x => M *ᵥ x) :
    linearComplexity M + zeroRowPenalty M ≤ c.size := by
  classical
  rw [← xorChainComplexity_eq_linearComplexity]
  obtain ⟨r⟩ := exists_xorChain_of_affineProgram c.program hfan
  have hle := xorChainComplexity_le_of_computesRows (r.computesRows hcomp)
  have hsize := r.gates_add_zero_le
  by_cases hz : ∃ i : Fin m, M i = 0
  · obtain ⟨i, hi⟩ := hz
    have hpen := zeroRowPenalty_eq_one ⟨i, hi⟩
    have hgate : ∃ k : Fin c.size, affineWireVec c.program (.gate k) = 0 := by
      have hrow := affineWireVec_outputs_eq hcomp i
      cases hout : c.outputs i with
      | input j =>
        have h := congrFun ((hout ▸ hrow).trans hi) j
        simp only [affineWireVec_input, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h
      | gate k => exact ⟨k, (hout ▸ hrow).trans hi⟩
    simp only [hgate, ↓reduceIte] at hsize
    omega
  · rw [zeroRowPenalty_eq_zero fun i hi => hz ⟨i, hi⟩]
    omega

/-- **Matching optimal affine circuit construction:** every binary matrix `M` is computed by a
fan-in-2 affine circuit with `multiarySize = linearComplexity M` and
`size = linearComplexity M + zeroRowPenalty M`. -/
theorem exists_affineCircuit_eq_linearComplexity {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ c : Circuit (affineSignature (ZMod 2)) n m,
      c.FanInAtMost 2 ∧ c.Computes (affineInterpretation (ZMod 2)) (fun x => M *ᵥ x) ∧
      c.multiarySize = linearComplexity M ∧ c.size = linearComplexity M + zeroRowPenalty M := by
  simpa only [xorChainComplexity_eq_linearComplexity] using
    exists_affineCircuit_eq_xorChainComplexity M

/-! ### Section 3: Exact Transposition Duality -/

private def zeroGateProg : ∀ {n s : ℕ}, XorChain n s → Fin s →
    Program (affineSignature (ZMod 2)) n s
  | _, _, .empty, k => k.elim0
  | _, _ + 1, .xor prev lhs rhs, k =>
      Fin.lastCases (prev.toProgram.gate ⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩)
        (fun k' => (zeroGateProg prev k').gate ⟨⟨2, ![1, 1], 0⟩, ![lhs, rhs]⟩) k
private theorem zeroGateProg_spec {n g : ℕ} (c : XorChain n g) (j : Fin g)
    (hgg : ∀ side t, c.gateArg side t ≠ .gate j) :
    (zeroGateProg c j).FanInAtMost 2 ∧ (zeroGateProg c j).multiaryGates.card + 1 = g ∧
    ∀ (x : Fin n → ZMod 2) (w : Wire n g),
      (zeroGateProg c j).trace (affineInterpretation (ZMod 2)) x w =
        if w = .gate j then 0 else c.wireVec w ⬝ᵥ x := by
  induction c with
  | empty => exact j.elim0
  | @xor g prev lhs rhs ih =>
    refine Fin.lastCases (fun _ => ⟨?_, ?_, ?_⟩) (fun j' hgg => ?_) j hgg
    · simp only [zeroGateProg, Fin.lastCases_last]
      exact ⟨prev.toProgram_fanInAtMost, Nat.zero_le 2⟩
    · simp only [zeroGateProg, Fin.lastCases_last]
      rw [Program.card_multiaryGates_gate_of_lt _ _ (Nat.not_le.mpr Nat.zero_lt_two),
        prev.toProgram_multiaryGates_card]
    · intro x w
      refine Wire.lastCases ?_ (fun w' => ?_) w
      · simp only [zeroGateProg, Fin.lastCases_last, Program.trace_gate_last, affineInterpretation,
          Fin.sum_univ_zero, add_zero, ↓reduceIte]
      · have hne : w'.castSucc ≠ Wire.gate (Fin.last g) := by
          cases w' <;> simp only [Wire.castSucc, ne_eq, reduceCtorEq, Wire.gate.injEq,
            Fin.castSucc_ne_last, not_false_eq_true]
        simp only [zeroGateProg, Fin.lastCases_last, Program.trace_gate_castSucc,
          XorChain.trace_toProgram, XorChain.wireVec_xor_castSucc, hne, ↓reduceIte]
    · have hl_ne : lhs ≠ .gate j' := fun h => hgg false (Fin.last g) (by
        simp only [XorChain.gateArg, Fin.lastCases_last, Bool.cond_false, h]
        rfl)
      have hr_ne : rhs ≠ .gate j' := fun h => hgg true (Fin.last g) (by
        simp only [XorChain.gateArg, Fin.lastCases_last, Bool.cond_true, h]
        rfl)
      obtain ⟨hf, hm, htr⟩ := ih j' fun side t h => hgg side t.castSucc (by
        simp only [XorChain.gateArg, Fin.lastCases_castSucc, h]
        rfl)
      refine ⟨?_, ?_, ?_⟩
      · simp only [zeroGateProg, Fin.lastCases_castSucc]
        exact ⟨hf, le_rfl⟩
      · simp only [zeroGateProg, Fin.lastCases_castSucc]
        rw [Program.card_multiaryGates_gate_of_le _ _ le_rfl]
        omega
      · intro x w
        refine Wire.lastCases ?_ (fun w' => ?_) w
        · have hne : (Wire.gate (Fin.last g) : Wire n (g + 1)) ≠ Wire.gate j'.castSucc := by
            simp only [ne_eq, Wire.gate.injEq, (Fin.castSucc_ne_last j').symm, not_false_eq_true]
          simp only [zeroGateProg, Fin.lastCases_castSucc, Program.trace_gate_last,
            affineInterpretation_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, one_mul, add_zero, htr x lhs, htr x rhs, hl_ne, hr_ne, hne,
            ↓reduceIte, XorChain.wireVec_xor_last, add_dotProduct]
        · have hiff : (w'.castSucc = Wire.gate j'.castSucc) ↔ (w' = Wire.gate j') := by
            cases w' <;> simp only [Wire.castSucc, reduceCtorEq, Wire.gate.injEq, Fin.castSucc_inj]
          simp only [zeroGateProg, Fin.lastCases_castSucc, Program.trace_gate_castSucc,
            XorChain.wireVec_xor_castSucc, htr x w', hiff]

private theorem not_minimal_of_unused {m n s : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (ch : XorChain n s) (hs : s = xorChainComplexity M)
    (ω : {i : Fin m // M i ≠ 0} → Wire n s) (hω : ∀ i, ch.wireVec (ω i) = M i.val)
    (k : Fin s) (ho : ∀ i, ω i ≠ .gate k)
    (hg : ∀ (side : Bool) (t : Fin s), ch.gateArg side t ≠ .gate k) : False := by
  classical
  obtain ⟨hfan, hmult, htr⟩ := zeroGateProg_spec ch k hg
  let circ : Circuit (affineSignature (ZMod 2)) n m :=
    ⟨zeroGateProg ch k, fun i => if h : M i = 0 then .gate k else ω ⟨i, h⟩⟩
  have hle := xorChainComplexity_le_multiarySize (M := M) (c := circ) hfan
    fun x => funext fun i => by
      simp only [Circuit.eval, Function.comp_apply, circ, Matrix.mulVec]
      by_cases h0 : M i = 0
      · simp only [h0, ↓reduceDIte, htr x (.gate k), ↓reduceIte, zero_dotProduct]
      · simp only [h0, ↓reduceDIte, htr x (ω ⟨i, h0⟩), ho ⟨i, h0⟩, ↓reduceIte, hω ⟨i, h0⟩]
  dsimp only [Circuit.multiarySize, circ] at hle
  omega

open scoped Classical in
private noncomputable def outSet {m n s : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (ω : {i : Fin m // M i ≠ 0} → Wire n s) (v : Wire n s) : Finset {i : Fin m // M i ≠ 0} :=
  Finset.univ.filter fun i => ω i = v

open scoped Classical in
private noncomputable def argSet {n s : ℕ} (ch : XorChain n s) (v : Wire n s) :
    Finset (Bool × Fin s) :=
  Finset.univ.filter fun p : Bool × Fin s => ch.gateArg p.1 p.2 = v

open scoped Classical in
private structure PartialTransposeProg {m n s : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (ch : XorChain n s) (ω : {i : Fin m // M i ≠ 0} → Wire n s) (r : ℕ) where
  gates : ℕ
  prog : Program (affineSignature (ZMod 2)) m gates
  zeroWire : Wire m gates
  rep : Wire n s → Wire m gates
  fanIn : prog.FanInAtMost 2
  trace_zero : ∀ y, prog.trace (affineInterpretation (ZMod 2)) y zeroWire = 0
  multiary_card : prog.multiaryGates.card =
    ∑ v ∈ Finset.univ.filter (fun v : Wire n s => n + s - r ≤ v.toNat),
      ((outSet ω v).card + (argSet ch v).card - 1)
  trace_rep : ∀ (y : Fin m → ZMod 2) (v : Wire n s), n + s - r ≤ v.toNat →
    prog.trace (affineInterpretation (ZMod 2)) y (rep v) =
      (∑ i ∈ outSet ω v, y i.val) +
      ∑ e ∈ argSet ch v, prog.trace (affineInterpretation (ZMod 2)) y (rep (.gate e.2))

open scoped Classical in
private theorem exists_transpose_program {m n s : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (ch : XorChain n s) (ω : {i : Fin m // M i ≠ 0} → Wire n s) :
    ∀ r ≤ n + s, Nonempty (PartialTransposeProg ch ω r) := by
  intro r
  induction r with
  | zero =>
    intro _
    let zl : Line (affineSignature (ZMod 2)) m 0 := ⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩
    refine ⟨⟨1, Program.empty.gate zl, .gate (Fin.last 0), fun _ => .gate (Fin.last 0),
      ⟨trivial, Nat.zero_le 2⟩,
      fun _ => by simp only [Program.trace_gate_last, zl, affineInterpretation, Fin.sum_univ_zero,
        add_zero], ?_, fun _ v hv => absurd hv (not_le_of_gt v.toNat_lt)⟩⟩
    rw [filter_eq_empty_iff.mpr fun v _ h => not_le_of_gt v.toNat_lt h, sum_empty,
      Program.card_multiaryGates_gate_of_lt Program.empty zl (Nat.not_le.mpr Nat.zero_lt_two),
      card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun k => k.elim0
  | succ r ih =>
    intro hr
    obtain ⟨T⟩ := ih (Nat.le_of_succ_le hr)
    let idx := n + s - (r + 1)
    have hidx : idx < n + s := by omega
    let v₀ := Wire.ofNat idx hidx
    have hv₀ : v₀.toNat = idx := Wire.toNat_ofNat idx hidx
    have hsucc : n + s - r = idx + 1 := by omega
    let ws : List (Wire m T.gates) := (outSet ω v₀).toList.map (fun i => Wire.input i.val) ++
        (argSet ch v₀).toList.map fun e => T.rep (.gate e.2)
    obtain ⟨f⟩ := exists_foldAdd_program T.prog T.fanIn T.zeroWire T.trace_zero ws
    let rep' : Wire n s → Wire m (T.gates + f.added) :=
      fun v => if v = v₀ then f.out else (T.rep v).castAdd f.added
    have hchild_ne (v : Wire n s) (e : Bool × Fin s) (hv : idx ≤ v.toNat) (he : e ∈ argSet ch v) :
        Wire.gate e.2 ≠ v₀ := fun hEq => by
      have hgt : idx < (Wire.gate e.2 : Wire n s).toNat := by
        cases v with
        | input _ =>
          simp only [Wire.toNat_gate, Wire.toNat_input] at hv ⊢
          omega
        | gate k =>
          have hlt := ch.gateArg_lt e.1 e.2 k (Finset.mem_filter.mp he).2
          simp only [Wire.toNat_gate] at hv ⊢
          omega
      rw [hEq, hv₀] at hgt
      omega
    refine ⟨⟨T.gates + f.added, f.prog, T.zeroWire.castAdd f.added, rep', f.fanIn,
      fun y => (f.trace_castAdd y T.zeroWire).trans (T.trace_zero y), ?_, ?_⟩⟩
    · have hfilt_eq : (Finset.univ.filter fun v : Wire n s => idx ≤ v.toNat) =
          insert v₀ (Finset.univ.filter fun v : Wire n s => n + s - r ≤ v.toNat) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hsucc]
        refine ⟨fun hle => if heq : v.toNat = idx then
            Or.inl (Wire.toNat_injective (heq.trans hv₀.symm)) else Or.inr (by omega),
          fun h => by
            rcases h with rfl | hgt
            · rw [hv₀]
            · omega⟩
      have hnotmem : v₀ ∉ Finset.univ.filter (fun v : Wire n s => n + s - r ≤ v.toNat) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv₀, hsucc]
        omega
      have hlen : ws.length = (outSet ω v₀).card + (argSet ch v₀).card := by
        simp only [ws, List.length_append, List.length_map, Finset.length_toList]
      rw [hfilt_eq, Finset.sum_insert hnotmem, f.multiary_card, T.multiary_card, hlen, add_comm]
    · intro y v hv
      by_cases hvEq : v = v₀
      · subst hvEq
        simp only [rep', ↓reduceIte, f.trace_out, ws, List.map_append, List.sum_append]
        congr 1
        · rw [List.map_map, show (outSet ω v₀).toList.map
              (T.prog.trace (affineInterpretation (ZMod 2)) y ∘ fun i => Wire.input i.val) =
              (outSet ω v₀).toList.map (fun i => y i.val) from
              List.map_congr_left fun i _ => Program.trace_input T.prog _ y i.val, sum_toList_map]
        · rw [List.map_map, show (argSet ch v₀).toList.map
              (T.prog.trace (affineInterpretation (ZMod 2)) y ∘ fun e => T.rep (.gate e.2)) =
              (argSet ch v₀).toList.map
                (fun e => f.prog.trace (affineInterpretation (ZMod 2)) y (rep' (.gate e.2))) from
              List.map_congr_left fun e he => by
                simp only [Function.comp_apply, rep',
                  hchild_ne v₀ e hv (Finset.mem_toList.mp he), ↓reduceIte, f.trace_castAdd],
            sum_toList_map]
      · have hgt : n + s - r ≤ v.toNat := by
          have hne : v.toNat ≠ idx := fun h => hvEq (Wire.toNat_injective (h.trans hv₀.symm))
          omega
        simp only [rep', hvEq, ↓reduceIte, f.trace_castAdd, T.trace_rep y v hgt]
        congr 1
        exact Finset.sum_congr rfl fun e he => by
          simp only [hchild_ne v e hv he, ↓reduceIte, f.trace_castAdd]

open scoped Classical in
private theorem computes_transpose_of_reverse_trace {m n s : ℕ}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} (ch : XorChain n s)
    (ω : {i : Fin m // M i ≠ 0} → Wire n s) (hω : ∀ i, ch.wireVec (ω i) = M i.val)
    (T : PartialTransposeProg ch ω (n + s)) :
    ({ program := T.prog, outputs := fun j => T.rep (.input j) } :
      Circuit (affineSignature (ZMod 2)) m n).Computes
      (affineInterpretation (ZMod 2)) (fun y => Mᵀ *ᵥ y) := by
  have hfib {α : Type} [Fintype α] (f : α → Wire n s) (a : α → ZMod 2) (b : Wire n s → ZMod 2) :
      (∑ v : Wire n s, (∑ x ∈ univ.filter (fun x => f x = v), a x) * b v) = ∑ x, a x * b (f x) := by
    simp_rw [sum_mul, sum_filter]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  intro y
  funext j₀
  let x : Fin n → ZMod 2 := Pi.single j₀ 1
  let z (v : Wire n s) : ZMod 2 := ch.wireVec v ⬝ᵥ x
  let q (v : Wire n s) : ZMod 2 := T.prog.trace (affineInterpretation (ZMod 2)) y (T.rep v)
  have hsum1 : ∑ v : Wire n s, q v * z v =
      (∑ j : Fin n, q (.input j) * x j) + ∑ t : Fin s, q (.gate t) * z (.gate t) := by
    let e : Fin n ⊕ Fin s ≃ Wire n s :=
      ⟨Sum.elim Wire.input Wire.gate, fun | .input i => .inl i | .gate k => .inr k,
        fun | .inl _ => rfl | .inr _ => rfl, fun | .input _ => rfl | .gate _ => rfl⟩
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp [e, z, XorChain.wireVec_input, single_dotProduct]
  have hsum2 : ∑ v : Wire n s, q v * z v =
      (∑ i : Fin m, y i * (M *ᵥ x) i) + ∑ t : Fin s, q (.gate t) * z (.gate t) := by
    calc ∑ v : Wire n s, q v * z v
        = (∑ v, (∑ i ∈ outSet ω v, y i.val) * z v) +
          (∑ v, (∑ e ∈ argSet ch v, q (.gate e.2)) * z v) := by
          rw [Finset.sum_congr rfl fun v _ => congrArg (· * z v) (T.trace_rep y v (by omega))]
          sum_ring
      _ = (∑ i : Fin m, y i * (M *ᵥ x) i) +
          ∑ e : Bool × Fin s, q (.gate e.2) * z (ch.gateArg e.1 e.2) := by
          congr 1
          · dsimp only [outSet]
            rw [hfib ω (fun i => y i.val) z]
            have hmv (i : {i : Fin m // M i ≠ 0}) :
                y i.val * z (ω i) = y i.val * (M *ᵥ x) i.val := by
              simp only [z, hω i, Matrix.mulVec]
            rw [Finset.sum_congr rfl fun i _ => hmv i,
              ← Finset.sum_subtype (Finset.univ.filter fun i : Fin m => M i ≠ 0)
                (fun _ => by simp) (fun i => y i * (M *ᵥ x) i), Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with hi
            · rfl
            · simp [not_not.mp hi, Matrix.mulVec]
          · dsimp only [argSet]
            exact hfib (fun e : Bool × Fin s => ch.gateArg e.1 e.2) (fun e => q (.gate e.2)) z
      _ = (∑ i : Fin m, y i * (M *ᵥ x) i) + ∑ t : Fin s, q (.gate t) * z (.gate t) := by
          congr 1
          sum_ring [Fintype.sum_prod_type, Fintype.sum_bool, z, ch.wireVec_gate, add_dotProduct]
  have hcancel := add_right_cancel (hsum1.symm.trans hsum2)
  have hlhs : (∑ j : Fin n, q (.input j) * x j) = q (.input j₀) := by
    rw [show (∑ j : Fin n, q (.input j) * x j) = (fun j => q (.input j)) ⬝ᵥ Pi.single j₀ 1
      from rfl, dotProduct_single, mul_one]
  have hrhs : (∑ i : Fin m, y i * (M *ᵥ x) i) = (Mᵀ *ᵥ y) j₀ := by
    rw [show M *ᵥ x = M.col j₀ from Matrix.mulVec_single_one M j₀]
    simp only [Matrix.col_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hlhs, hrhs] at hcancel
  exact hcancel

open scoped Classical in
private theorem xorChainComplexity_transpose_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    xorChainComplexity Mᵀ + nonzeroColCount M ≤ xorChainComplexity M + nonzeroRowCount M := by
  set s := xorChainComplexity M
  obtain ⟨ch, hch⟩ : ∃ c : XorChain n s, c.ComputesRows M :=
    exists_xorChain_eq_xorChainComplexity M
  let ω : {i : Fin m // M i ≠ 0} → Wire n s := fun i => Classical.choose (hch i.val i.property)
  have hω : ∀ i, ch.wireVec (ω i) = M i.val := fun i => Classical.choose_spec (hch i.val i.property)
  let deg (v : Wire n s) : ℕ := (outSet ω v).card + (argSet ch v).card
  obtain ⟨T⟩ := exists_transpose_program ch ω (n + s) le_rfl
  have hmult : T.prog.multiaryGates.card = ∑ v : Wire n s, (deg v - 1) := by
    simpa only [Nat.sub_self, Nat.zero_le, Finset.filter_true] using T.multiary_card
  let cT : Circuit (affineSignature (ZMod 2)) m n := ⟨T.prog, fun j => T.rep (.input j)⟩
  have hcompT : cT.Computes (affineInterpretation (ZMod 2)) fun y => Mᵀ *ᵥ y :=
    computes_transpose_of_reverse_trace ch ω hω T
  have hleT : xorChainComplexity Mᵀ ≤ T.prog.multiaryGates.card :=
    xorChainComplexity_le_multiarySize (c := cT) T.fanIn hcompT
  have hfibCard {α : Type} [Fintype α] (f : α → Wire n s) :
      (∑ v : Wire n s, (univ.filter fun a => f a = v).card) = Fintype.card α := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, smul_eq_mul, mul_one]
  have hsplit : (∑ v : Wire n s, (deg v - 1)) +
      (Finset.univ.filter fun v : Wire n s => 1 ≤ deg v).card = ∑ v : Wire n s, deg v := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
  have hsum_deg : ∑ v : Wire n s, deg v = nonzeroRowCount M + 2 * s := by
    simp only [deg, Finset.sum_add_distrib, outSet, argSet, hfibCard ω,
      hfibCard fun e : Bool × Fin s => ch.gateArg e.1 e.2, Fintype.card_subtype, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    rfl
  let G : Finset (Wire n s) := Finset.univ.image Wire.gate
  let I : Finset (Wire n s) :=
    (Finset.univ.filter fun j : Fin n => (fun i : Fin m => M i j) ≠ 0).image Wire.input
  have hG : G ⊆ Finset.univ.filter (fun v : Wire n s => 1 ≤ deg v) := fun v hv => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by_contra fun hlt => ?_⟩
    have h0 : deg (.gate k) = 0 := by omega
    have hout0 : outSet ω (.gate k) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right h0)
    have harg0 : argSet ch (.gate k) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left h0)
    exact not_minimal_of_unused ch rfl ω hω k
      (fun i hEq => Finset.notMem_empty i (hout0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq⟩))
      (fun side t hEq =>
        Finset.notMem_empty (side, t) (harg0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩))
  have hI : I ⊆ Finset.univ.filter (fun v : Wire n s => 1 ≤ deg v) := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by_contra fun hlt => (Finset.mem_filter.mp hj).2 (funext fun i => ?_)⟩
    have h0 : deg (.input j) = 0 := by omega
    have hev := congrFun (hcompT (Pi.single i 1)) j
    simp only [Circuit.eval, Function.comp_apply, cT, Matrix.mulVec_single_one,
      Matrix.col_apply, Matrix.transpose_apply] at hev
    have hout0 : outSet ω (.input j) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right h0)
    have harg0 : argSet ch (.input j) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left h0)
    rw [← hev, T.trace_rep (Pi.single i 1) (.input j) (by omega), hout0, harg0,
      Finset.sum_empty, Finset.sum_empty, add_zero, Pi.zero_apply]
  have hGI_card : s + nonzeroColCount M = (G ∪ I).card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, hb⟩ := Finset.mem_image.mp h2
        cases hb),
      Finset.card_image_of_injective _ (fun _ _ h => Wire.gate.inj h), Finset.card_univ,
      Fintype.card_fin, Finset.card_image_of_injective _ (fun _ _ h => Wire.input.inj h)]
    congr 1
    rw [nonzeroColCount]
    exact congrArg Finset.card (Finset.filter_congr_decidable ..)
  have hpos_ge : s + nonzeroColCount M ≤ (Finset.univ.filter fun v : Wire n s => 1 ≤ deg v).card :=
    hGI_card.trans_le (Finset.card_le_card (Finset.union_subset hG hI))
  omega

/-- **Exact transposition duality over `ZMod 2`:** for every finite binary matrix
`M : Matrix O I (ZMod 2)`,
`linearComplexity M + nonzeroRowCount M = linearComplexity Mᵀ + nonzeroColCount M`. -/
theorem linearComplexity_add_nonzeroRowCount_eq_transpose {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I (ZMod 2)) :
    linearComplexity M + nonzeroRowCount M = linearComplexity Mᵀ + nonzeroColCount M := by
  let eO := Fintype.equivFin O
  let eI := Fintype.equivFin I
  let M' : Matrix (Fin (Fintype.card O)) (Fin (Fintype.card I)) (ZMod 2) :=
    Matrix.reindex eO eI M
  have h1 := xorChainComplexity_transpose_le M'
  have h2 := xorChainComplexity_transpose_le M'ᵀ
  rw [Matrix.transpose_transpose, nonzeroRowCount_transpose, nonzeroColCount_transpose] at h2
  have hfin : linearComplexity M' + nonzeroRowCount M' =
      linearComplexity M'ᵀ + nonzeroColCount M' := by
    simp only [← xorChainComplexity_eq_linearComplexity]
    omega
  have hT : M'ᵀ = Matrix.reindex eI eO Mᵀ := by
    ext j i
    rfl
  rw [← nonzeroRowCount_transpose M', hT] at hfin
  dsimp only [M'] at hfin
  rw [linearComplexity_reindex, linearComplexity_reindex, nonzeroRowCount_reindex,
    nonzeroRowCount_reindex, nonzeroRowCount_transpose] at hfin
  exact hfin

end Cslib.Circuits.Linear
