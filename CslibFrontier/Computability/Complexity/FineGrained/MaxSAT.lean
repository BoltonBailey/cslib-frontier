/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PopulationCount
public import CslibFrontier.Computability.Circuit.Balanced
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Circuit.Boolean.Simps

/-!
# Exact MAX-SAT threshold counts

An instance declares its number of Boolean variables and lists its clauses. Its score is the
number of satisfied clauses, counting repeated clauses with their multiplicity. The compiled
circuit has precisely those declared inputs, so every assignment contributes exactly once.
No fresh guessed bits or auxiliary-assignment multiplicities enter the threshold count.

The circuit evaluates every clause and compares their population count with the requested
cutoff. It has at most `478 * (literal occurrences + clauses + 1)` gates. This bound depends on
the formula's actual occurrence count: a variable-count bound requires a density hypothesis.

Variable references outside the declared range read false. This convention makes the compiler
total; for well-formed instances all references are below the declared variable count. See
`Cslib.Logic.PL.MaxSAT` (`CslibFrontier.Logics.Propositional.MaxSAT`) for the underlying
propositional weighted partial MaxSAT definition, bridged in
`CslibFrontier.Computability.Complexity.FineGrained.MaxSAT.Histogram`.

## Main results

* `MaxSAT.eval_thresholdCircuit`: the compiler accepts exactly the assignments meeting the cutoff.
* `MaxSAT.satCount_thresholdCircuit`: exact preservation of the assignment count.
* `MaxSAT.size_thresholdCircuit_le`: an explicit linear gate bound.

## References

* [OpenAI2026ETH], proof of Corollary 1.2: exact MAX-SAT on sparse sampled instances via a
  linear-size threshold circuit. This module makes the count-preserving reduction explicit.
-/

@[expose] public section

namespace Cslib.Complexity.MaxSAT

open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- A MAX-SAT instance: its declared Boolean variable count and list of clauses. -/
@[ext]
structure Instance where
  /-- Number of declared Boolean variables (`0, …, numVars - 1`). -/
  numVars : ℕ
  /-- Clause list counted with multiplicity. -/
  clauses : CNF ℕ
  deriving DecidableEq, Repr

/-- Unary declared input count followed by the usual binary-indexed formula encoding. -/
enc_structure encInstance : Instance where
  numVars : encUnary, clauses : encCNF

/-- A threshold query supplies a MAX-SAT instance and a unary score cutoff. -/
@[ext]
structure Query where
  /-- Underlying MAX-SAT instance. -/
  inst : Instance
  /-- Requested minimum number of satisfied clauses. -/
  cutoff : ℕ
  deriving DecidableEq, Repr

/-- Encoding of a complete threshold-count query: framed `encInstance` followed by unary cutoff. -/
enc_structure encQuery : Query where
  inst : encInstance, cutoff : encUnary

/-- Read an assignment on declared variables; undeclared references default to false. -/
def assignment (n : ℕ) (x : BitString n) (v : ℕ) : Bool :=
  if hv : v < n then x ⟨v, hv⟩ else false

/-- Number of satisfied clauses, with the original list multiplicities. -/
def score (F : Instance) (x : BitString F.numVars) : ℕ :=
  F.clauses.countP (Clause.eval (assignment F.numVars x))

/-- Number of assignments satisfying at least the cutoff many clauses. -/
def thresholdCount (F : Instance) (q : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : BitString F.numVars => q ≤ score F x)).card

/-- Structural formula size used in the exponent: literal occurrences plus clauses. -/
def workSize (F : Instance) : ℕ := F.clauses.vars.length + F.clauses.length

/-- The score never exceeds the number of clauses. -/
theorem score_le (F : Instance) (x : BitString F.numVars) : score F x ≤ F.clauses.length :=
  List.countP_le_length

/-- A positive threshold count is precisely the existence of a qualifying assignment. -/
theorem thresholdCount_pos_iff (F : Instance) (q : ℕ) :
    0 < thresholdCount F q ↔ ∃ x : BitString F.numVars, q ≤ score F x := by
  simp [thresholdCount, Finset.card_pos, Finset.filter_nonempty_iff]

/-- A declared literal needs at most one gate, including the default for invalid references. -/
def literalCircuit (n : ℕ) (l : Literal ℕ) : Circuit signature n 1 :=
  if h : l.1 < n then
    if l.2 then Circuit.wiring signature (fun _ => ⟨l.1, h⟩)
    else Circuit.oneGate .not (fun _ => ⟨l.1, h⟩)
  else Circuit.oneGate (.const (!l.2)) Fin.elim0

/-- Literal compilation respects polarity and the declared-variable convention. -/
@[simp] theorem eval_literalCircuit (n : ℕ) (l : Literal ℕ) (x : BitString n) :
    (literalCircuit n l).eval interpretation x 0 = Literal.eval (assignment n x) l := by
  rcases l with ⟨v, b⟩
  unfold literalCircuit Literal.eval assignment
  split_ifs <;> cases b <;> simp_all [interpretation]

/-- A single literal costs at most one gate. -/
@[circuit_bound]
theorem size_literalCircuit_le (n : ℕ) (l : Literal ℕ) : (literalCircuit n l).size ≤ 1 := by
  unfold literalCircuit
  split_ifs <;> simp

/-- A two-input disjunction used to combine clause literals. -/
def clauseJoin : Circuit signature (1 + 1) 1 := Circuit.oneGate .or id

/-- Evaluate one clause by a balanced disjunction of its literal circuits. -/
def clauseCircuit (n : ℕ) (c : Clause ℕ) : Circuit signature n 1 :=
  Circuit.balanced clauseJoin (Circuit.oneGate (.const false) Fin.elim0)
    (c.map (literalCircuit n))

/-- The clause compiler returns its disjunction, including false for an empty clause. -/
@[simp] theorem eval_clauseCircuit (n : ℕ) (c : Clause ℕ) (x : BitString n) :
    (clauseCircuit n c).eval interpretation x 0 = Clause.eval (assignment n x) c := by
  rw [clauseCircuit, Circuit.balanced, List.balancedFold_hom
    (fun C : Circuit signature n 1 => C.eval interpretation x 0) (op' := (· || ·))
    (fun C D => by
      simp only [circuit_simps, clauseJoin]
      rfl), List.balancedFold_eq_foldr]
  simp only [List.map_map, Function.comp_def, eval_literalCircuit]
  induction c with
  | nil => rfl
  | cons l c ih =>
    simpa only [List.map_cons, List.foldr_cons, Clause.eval_cons] using
      congrArg (fun b => Literal.eval (assignment n x) l || b) ih

/-- A balanced clause uses at most two gates per literal and one empty-clause fallback. -/
theorem size_clauseCircuit_le (n : ℕ) (c : Clause ℕ) :
    (clauseCircuit n c).size ≤ 2 * c.length + 1 := by
  circuit_bound [clauseCircuit, clauseJoin]

/-- Compute all clause values on the original declared inputs. -/
def scoreCircuit (F : Instance) : Circuit signature F.numVars F.clauses.length :=
  Circuit.pi (fun i => clauseCircuit F.numVars F.clauses[i])

/-- The clause-value word has exactly the formula's score as its Hamming weight. -/
theorem weight_eval_scoreCircuit (F : Instance) (x : BitString F.numVars) :
    BitString.weight ((scoreCircuit F).eval interpretation x) = score F x := by
  rw [← BitString.count_true_ofFn]
  simp only [scoreCircuit, Circuit.eval_pi, eval_clauseCircuit]
  have he : List.ofFn (fun i : Fin F.clauses.length =>
      Clause.eval (assignment F.numVars x) F.clauses[i]) =
      F.clauses.map (Clause.eval (assignment F.numVars x)) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [he, List.count_eq_countP]
  simp [score, List.countP_map, Function.comp_def]

/-- All clause values together have linear gate count. -/
@[circuit_bound]
theorem size_scoreCircuit_le (F : Instance) :
    (scoreCircuit F).size ≤ 2 * F.clauses.vars.length + F.clauses.length := by
  rw [scoreCircuit, Circuit.size_pi]
  calc _ ≤ ∑ i : Fin F.clauses.length, (2 * F.clauses[i].length + 1) :=
      Finset.sum_le_sum (fun _ _ => size_clauseCircuit_le _ _)
    _ = 2 * F.clauses.vars.length + F.clauses.length := by
      have he : (∑ i : Fin F.clauses.length, F.clauses[i].length) =
          (F.clauses.map List.length).sum := by
        rw [← List.sum_ofFn]
        exact congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ => by simp)
      simp only [CNF.length_vars, Finset.sum_add_distrib, ← Finset.mul_sum, he,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one]

/-- The full threshold circuit, with no fresh guessed inputs. -/
def thresholdCircuit (F : Instance) (q : ℕ) : Circuit signature F.numVars 1 :=
  (linearThresholdCircuit F.clauses.length q).comp (scoreCircuit F)

/-- Threshold compilation accepts exactly the assignments whose score meets the cutoff. -/
@[simp] theorem eval_thresholdCircuit (F : Instance) (q : ℕ) (x : BitString F.numVars) :
    (thresholdCircuit F q).eval interpretation x 0 = decide (q ≤ score F x) := by
  rw [thresholdCircuit, Circuit.eval_comp, eval_linearThresholdCircuit]
  change decide (q ≤ BitString.weight ((scoreCircuit F).eval interpretation x)) = _
  rw [weight_eval_scoreCircuit]

/-- Exact assignment-count preservation; every declared input assignment contributes once. -/
theorem satCount_thresholdCircuit (F : Instance) (q : ℕ) :
    (thresholdCircuit F q).satCount interpretation = thresholdCount F q := by
  simp only [Circuit.satCount, eval_thresholdCircuit, decide_eq_true_eq, thresholdCount]

/-- All gates, including shared constants and empty-clause defaults, satisfy a linear bound. -/
theorem size_thresholdCircuit_le (F : Instance) (q : ℕ) :
    (thresholdCircuit F q).size ≤ 478 * (workSize F + 1) := by
  circuit_bound [thresholdCircuit, workSize]

/-- On width-`k` formulas, the structural size is at most `(k+1)` times the clause count. -/
theorem workSize_le_of_width (k : ℕ) (F : Instance)
    (h : ∀ c ∈ F.clauses, c.length ≤ k) : workSize F ≤ (k + 1) * F.clauses.length := by
  have := CNF.length_vars_le_mul_length h
  dsimp only [workSize]
  nlinarith

end Cslib.Complexity.MaxSAT
