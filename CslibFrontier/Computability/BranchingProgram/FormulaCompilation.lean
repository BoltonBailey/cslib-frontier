/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Restriction
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Poly
import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass

/-!
# De Morgan formula compilation to branching programs, `bpQuerySize`, and `NC¹ ⊆ BPPoly`

This module connects De Morgan formulas (`Formula Boolean.signature n`) to deterministic branching
programs (`BranchingProgram`) and defines the semantic query-node size `bpQuerySize` and nonuniform
polynomial-size branching-program class `BPPoly`:

1. **Exact leaf-size-preserving compilation (`Formula.toBranchingProgram`):** polarity push-down
   compiles any De Morgan formula `F` into an equivalent deterministic branching program with
   exact query count `F.leafSize`, exact per-set query count `#(F.toBranchingProgram.queriesIn S) =
   F.leafSizeIn S`, and exact node count `F.leafSize + 2` (the two canonical sinks plus one query
   node per leaf, folklore; cf. [Jukna, Section 1.3 and Chapter 15][Jukna2012]).
2. **Semantic query complexity (`bpQuerySize`) and complexity class (`BPPoly`):**
   `bpQuerySize f` is the minimum number of query nodes (`BranchingProgram.branchCount`) of a
   deterministic branching program computing `f`, attained for every `f : BooleanFunction n` via
   `Formula.exists_computes` (`exists_bp_eval_eq_branchCount_eq`). Hence
   `bpQuerySize f ≤ formulaSize f`, `FormulaPoly ⊆ BPPoly`, and
   `NC 1 ⊆ BPPoly` (via `FormulaPoly_eq_NC_one` from `BarringtonClass`, [Spira1971]).

## Main definitions

* `Cslib.Circuits.Formula.toBranchingProgram`: exact leaf-size-preserving compilation of a De Morgan
  formula to a deterministic branching program.
* `Cslib.BranchingPrograms.bpQuerySize`: minimum number of query nodes of a deterministic branching
  program computing a Boolean function.
* `Cslib.BranchingPrograms.BPPoly`: languages whose slices have polynomial-size deterministic
  branching programs.

## Main results

* `Cslib.Circuits.Formula.eval_toBranchingProgram`,
  `Cslib.Circuits.Formula.branchCount_toBranchingProgram`,
  `Cslib.Circuits.Formula.size_toBranchingProgram`,
  `Cslib.Circuits.Formula.card_queriesIn_toBranchingProgram`: exact evaluation, query-count, and
  size preservation of formula compilation.
* `Cslib.BranchingPrograms.exists_bp_eval_eq_branchCount_eq`: attainment of `bpQuerySize f`.
* `Cslib.BranchingPrograms.bpQuerySize_le_formulaSize`: formula-size upper bound on `bpQuerySize`.
* `Cslib.BranchingPrograms.FormulaPoly_subset_BPPoly`,
  `Cslib.BranchingPrograms.NC_one_subset_BPPoly`: nonuniform class inclusions `FormulaPoly ⊆ BPPoly`
  and `NC¹ ⊆ BPPoly`.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Section 1.3 and
  Chapter 15][Jukna2012]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/

public section

namespace Cslib.BranchingPrograms

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Formula Finset

/-! ### Exact De Morgan formula compilation -/

section FormulaToBP

/-- Result of appending a compiled De Morgan formula onto a `k`-node branching-program table:
the extended table, entry node, and index embedding of the original `k` nodes. -/
private structure CompileRes (n k : ℕ) where
  size : ℕ
  nodes : BranchingProgram.Nodes (Fin n) Bool size
  entry : Fin size
  embed : Fin k → Fin size

/-- Append a De Morgan formula `F` (negated iff `pol = true`) onto an existing branching-program
table `Q`, jumping to `tFalse` on `false` and `tTrue` on `true`, adding exactly `F.leafSize` query
nodes. -/
private def compileFormulaAux {n : ℕ} :
    Formula Boolean.signature n → Bool →
      {k : ℕ} → (Q : BranchingProgram.Nodes (Fin n) Bool k) → (tFalse tTrue : Fin k) →
      CompileRes n k
  | .input i, pol, k, Q, tFalse, tTrue =>
    ⟨k + 1, Q.node (.branch i fun a => if a ^^ pol then tTrue else tFalse),
      Fin.last k, Fin.castSucc⟩
  | .gate op args, pol, k, Q, tFalse, tTrue =>
    match op, args with
    | Boolean.Op.const b, _ => ⟨k, Q, if b ^^ pol then tTrue else tFalse, id⟩
    | Boolean.Op.not, args => compileFormulaAux (args 0) (!pol) Q tFalse tTrue
    | Boolean.Op.and, args =>
      let r₁ := compileFormulaAux (args 1) pol Q tFalse tTrue
      let tF₀ := if pol then r₁.entry else r₁.embed tFalse
      let tT₀ := if pol then r₁.embed tTrue else r₁.entry
      let r₀ := compileFormulaAux (args 0) pol r₁.nodes tF₀ tT₀
      ⟨r₀.size, r₀.nodes, r₀.entry, r₀.embed ∘ r₁.embed⟩
    | Boolean.Op.or, args =>
      let r₁ := compileFormulaAux (args 1) pol Q tFalse tTrue
      let tF₀ := if pol then r₁.embed tFalse else r₁.entry
      let tT₀ := if pol then r₁.entry else r₁.embed tTrue
      let r₀ := compileFormulaAux (args 0) pol r₁.nodes tF₀ tT₀
      ⟨r₀.size, r₀.nodes, r₀.entry, r₀.embed ∘ r₁.embed⟩

private theorem compileFormulaAux_spec {n : ℕ} (F : Formula Boolean.signature n) :
    ∀ (pol : Bool) {k : ℕ} (Q : BranchingProgram.Nodes (Fin n) Bool k) (tFalse tTrue : Fin k),
      let r := compileFormulaAux F pol Q tFalse tTrue
      r.size = k + F.leafSize ∧
      r.nodes.branchCount = Q.branchCount + F.leafSize ∧
      (∀ S : Finset (Fin n), #(r.nodes.queriesIn S) = #(Q.queriesIn S) + F.leafSizeIn S) ∧
      (∀ x (u : Fin k), r.nodes.eval x (r.embed u) = Q.eval x u) ∧
      (∀ x, r.nodes.eval x r.entry =
        if F.eval Boolean.interpretation x ^^ pol then Q.eval x tTrue else Q.eval x tFalse) := by
  induction F with
  | input i =>
    intro pol k Q tFalse tTrue
    refine ⟨rfl, by simp [compileFormulaAux, BranchingProgram.Nodes.branchCount],
      fun S => by simp only [compileFormulaAux, BranchingProgram.Nodes.card_queriesIn_node_branch,
        leafSizeIn],
      fun x u => BranchingProgram.Nodes.eval_node_castSucc Q _ x u, fun x => ?_⟩
    simp only [compileFormulaAux, BranchingProgram.Nodes.eval_node_last_branch, eval_input]
    by_cases hcond : (x i ^^ pol) = true <;> simp [hcond]
  | gate op args ih =>
    intro pol k Q tFalse tTrue
    cases op with
    | const b =>
      refine ⟨by simp [compileFormulaAux, leafSize], by simp [compileFormulaAux, leafSize],
        fun S => by simp [compileFormulaAux, leafSizeIn], fun _ _ => rfl, fun x => by
          cases b <;> cases pol <;> rfl⟩
    | not =>
      obtain ⟨hs0, hb0, hq0, hemb0, hev0⟩ := ih 0 (!pol) Q tFalse tTrue
      have hgate : Formula.gate Boolean.Op.not args = (args 0).not := gate_not_eq args
      refine ⟨by simpa [compileFormulaAux, hgate, leafSize_not] using hs0,
        by simpa [compileFormulaAux, hgate, leafSize_not] using hb0,
        fun S => by simpa [compileFormulaAux, hgate, leafSizeIn_not] using hq0 S,
        hemb0, fun x => by
          rw [hgate, eval_not,
            show (!(args 0).eval Boolean.interpretation x ^^ pol) =
              ((args 0).eval Boolean.interpretation x ^^ !pol) by
              cases (args 0).eval Boolean.interpretation x <;> cases pol <;> rfl]
          exact hev0 x⟩
    | and | or =>
      obtain ⟨hs1, hb1, hq1, hemb1, hev1⟩ := ih 1 pol Q tFalse tTrue
      have h0 := ih 0 pol (compileFormulaAux (args 1) pol Q tFalse tTrue).nodes
      have hgate := (⟨gate_and_eq args, gate_or_eq args⟩ :
        Formula.gate Boolean.Op.and args = (args 0).and (args 1) ∧
        Formula.gate Boolean.Op.or args = (args 0).or (args 1))
      dsimp only [compileFormulaAux]
      refine ⟨?_, ?_, ?_,
        fun x u => by simp only [Function.comp_apply, (h0 _ _).2.2.2.1, hemb1],
        fun x => by
          rw [(h0 _ _).2.2.2.2]
          simp only [hgate.1, hgate.2, eval_and, eval_or]
          cases pol <;> cases (args 0).eval Boolean.interpretation x <;>
            first | simpa using hemb1 x _ | simpa using hev1 x⟩
      · rw [(h0 _ _).1, hs1]
        simp only [hgate.1, hgate.2, leafSize_and, leafSize_or]
        omega
      · rw [(h0 _ _).2.1, hb1]
        simp only [hgate.1, hgate.2, leafSize_and, leafSize_or]
        omega
      · intro S
        rw [(h0 _ _).2.2.1 S, hq1 S]
        simp only [hgate.1, hgate.2, leafSizeIn_and, leafSizeIn_or]
        omega

/-- Compile any De Morgan formula `F` into an equivalent deterministic branching program with
exact query count `F.leafSize` and exact size `F.leafSize + 2`. -/
def _root_.Cslib.Circuits.Formula.toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) : BranchingProgram (Fin n) Bool :=
  let r := compileFormulaAux F false (BranchingProgram.Nodes.twoSink (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)
  { nodes := r.nodes, start := r.entry }

@[simp] theorem _root_.Cslib.Circuits.Formula.eval_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) (x : BitString n) :
    F.toBranchingProgram.eval x = F.eval Boolean.interpretation x := by
  have h := (compileFormulaAux_spec F false (BranchingProgram.Nodes.twoSink (Fin n))
    (BranchingProgram.Nodes.sinkIdx false) (BranchingProgram.Nodes.sinkIdx true)).2.2.2.2 x
  simp only [Formula.toBranchingProgram, BranchingProgram.eval, h,
    BranchingProgram.Nodes.eval_twoSink_sinkIdx]
  cases F.eval Boolean.interpretation x <;> rfl

@[simp] theorem _root_.Cslib.Circuits.Formula.branchCount_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) :
    F.toBranchingProgram.branchCount = F.leafSize := by
  simpa [Formula.toBranchingProgram, BranchingProgram.branchCount] using
    (compileFormulaAux_spec F false (BranchingProgram.Nodes.twoSink (Fin n)) _ _).2.1

@[simp] theorem _root_.Cslib.Circuits.Formula.size_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) :
    F.toBranchingProgram.size = F.leafSize + 2 := by
  simpa [Formula.toBranchingProgram, BranchingProgram.size, Nat.add_comm] using
    (compileFormulaAux_spec F false _ _ _).1

@[simp] theorem _root_.Cslib.Circuits.Formula.card_queriesIn_toBranchingProgram {n : ℕ}
    (F : Formula Boolean.signature n) (S : Finset (Fin n)) :
    #(F.toBranchingProgram.queriesIn S) = F.leafSizeIn S := by
  simpa [Formula.toBranchingProgram, BranchingProgram.queriesIn] using
    (compileFormulaAux_spec F false (BranchingProgram.Nodes.twoSink (Fin n)) _ _).2.2.1 S

end FormulaToBP

/-! ### Semantic `bpQuerySize`, `BPPoly`, and `NC¹` bridge -/

section SemanticComplexity

variable {n : ℕ}

/-- Minimum number of query nodes in a deterministic branching program computing `f`. -/
noncomputable def bpQuerySize (f : BooleanFunction n) : ℕ :=
  sInf {q | ∃ P : BranchingProgram (Fin n) Bool, P.eval = f ∧ P.branchCount = q}

theorem bpQuerySize_le {f : BooleanFunction n} {P : BranchingProgram (Fin n) Bool}
    (hP : P.eval = f) : bpQuerySize f ≤ P.branchCount :=
  Nat.sInf_le ⟨P, hP, rfl⟩

theorem exists_bp_eval_eq_branchCount_eq (f : BooleanFunction n) :
    ∃ P : BranchingProgram (Fin n) Bool, P.eval = f ∧ P.branchCount = bpQuerySize f :=
  let ⟨F, hF⟩ := Formula.exists_computes f
  Nat.sInf_mem (s := {q | ∃ P : BranchingProgram (Fin n) Bool, P.eval = f ∧ P.branchCount = q})
    ⟨F.leafSize, F.toBranchingProgram,
      funext fun x => (F.eval_toBranchingProgram x).trans (hF x), F.branchCount_toBranchingProgram⟩

@[simp] theorem bpQuerySize_const (b : Bool) : bpQuerySize (fun _ : BitString n => b) = 0 :=
  Nat.le_zero.1 (bpQuerySize_le (P := BranchingProgram.const (Fin n) Bool b) (funext fun _ => rfl))

theorem bpQuerySize_le_formulaSize (f : BooleanFunction n) : bpQuerySize f ≤ formulaSize f :=
  let ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  (bpQuerySize_le (funext fun x => (F.eval_toBranchingProgram x).trans (hF x))).trans_eq
    (F.branchCount_toBranchingProgram.trans hL)

/-- Languages whose slices have polynomial-size deterministic branching programs. -/
@[expose] def BPPoly : Set (Language Bool) :=
  {L | PolynomiallyBounded fun n => bpQuerySize (L.slice n)}

theorem FormulaPoly_subset_BPPoly : FormulaPoly ⊆ BPPoly :=
  fun _ hL => hL.mono_of_le fun _ => bpQuerySize_le_formulaSize _

/-- **`NC¹ ⊆ BPPoly`**: every language in `NC¹` has polynomial-size deterministic branching
programs (via `FormulaPoly = NC 1` and exact formula compilation). -/
theorem NC_one_subset_BPPoly : NC 1 ⊆ BPPoly :=
  FormulaPoly_eq_NC_one ▸ FormulaPoly_subset_BPPoly

end SemanticComplexity

end Cslib.BranchingPrograms
