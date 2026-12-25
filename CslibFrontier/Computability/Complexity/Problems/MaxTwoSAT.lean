/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Logics.Propositional.MaxSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Tactic.PolyTime

/-!
# MAX 2-SAT is NP-complete

`MaxTwoSAT` consists of instances `x : MaxTwoSATInstance` (`Cslib.Complexity.encMaxTwoSAT`) pairing
a formula `x.formula` in conjunctive normal form with at most two literals per clause and a target
`x.target` such that some assignment satisfies at least `x.target` clauses of `x.formula`, counted
with multiplicity (for the propositional MaxSAT definition, see `Cslib.Logic.PL.MaxSAT`,
bridged in `mem_maxTwoSAT_iff_hasSatisfiedWeightAtLeast`). Garey, Johnson and Stockmeyer proved it
`NP`-complete
[Garey, Johnson and Stockmeyer][GareyJohnsonStockmeyer1976] (attribution from secondary sources;
the theorem number is not checked against the paper), although 2-satisfiability itself is in `NL`
(`Cslib.Complexity.TwoSAT.mem_NL`).

The reduction is their ten-clause gadget. For a clause `a ∨ b ∨ c` and a fresh variable `w`, the
formula `MaxTwoSAT.gadget a b c w` has the ten clauses
`a, b, c, w, ¬a ∨ ¬b, ¬a ∨ ¬c, ¬b ∨ ¬c, a ∨ ¬w, b ∨ ¬w, c ∨ ¬w`. Every assignment satisfies at
most seven of them; some value of `w` reaches seven exactly when the assignment satisfies
`a ∨ b ∨ c`, and otherwise at most six are satisfied (`MaxTwoSAT.gadgetScore`). The table depends
only on the truth values of `a`, `b`, `c`, so repeated literals are harmless. The reduction
`toMaxTwoSAT` starts from `ExactThreeSAT`, doubles the source variables so that the odd numbers
are fresh, puts one gadget on each clause, and asks for seven satisfied clauses per gadget; a
formula with a clause of another width becomes a fixed no-instance. Composed with the padding
`toExactThreeSAT`, which repeats a literal of every clause of one or two literals, this reduces
`ThreeSAT` to `MaxTwoSAT`.

## Main definitions

* `Cslib.Complexity.MaxTwoSATInstance`, `Cslib.Complexity.encMaxTwoSAT`.
* `Cslib.Complexity.MaxTwoSAT`: the decision version of maximum 2-satisfiability.
* `Cslib.Complexity.MaxTwoSAT.gadget`: the ten-clause gadget of one clause.
* `Cslib.Complexity.toMaxTwoSAT`: the reduction from `ExactThreeSAT`.

## Main results

* `Cslib.Complexity.MaxTwoSAT.mem_NP`: `MaxTwoSAT ∈ NP encMaxTwoSAT`.
* `Cslib.Complexity.MaxTwoSAT.countP_gadget`: the satisfied clauses of one gadget, counted by
  `MaxTwoSAT.gadgetScore`.
* `Cslib.Complexity.MaxTwoSAT.gadgetScore_le`, `Cslib.Complexity.MaxTwoSAT.gadgetScore_majority`:
  at most seven when the clause holds and at most six when it fails, attained when the fresh
  variable is the majority.
* `Cslib.Complexity.countP_formula_toMaxTwoSAT_le`,
  `Cslib.Complexity.exists_countP_formula_toMaxTwoSAT_eq`: the maximum number of satisfied clauses
  grows by exactly six per clause.
* `Cslib.Complexity.mem_MaxTwoSAT_toMaxTwoSAT_iff`: correctness of the reduction.
* `Cslib.Complexity.polyTimeReducible_ExactThreeSAT_MaxTwoSAT`,
  `Cslib.Complexity.polyTimeReducible_ThreeSAT_MaxTwoSAT`: `ExactThreeSAT` and `ThreeSAT` reduce
  to `MaxTwoSAT`.
* `Cslib.Complexity.MaxTwoSAT_npComplete`: `MaxTwoSAT` is `NP`-complete.
* `Cslib.Complexity.mem_maxTwoSAT_iff_hasSatisfiedWeightAtLeast`,
  `Cslib.Complexity.mem_maxTwoSAT_iff_maxSatisfiedWeight`,
  `Cslib.Complexity.mem_maxTwoSAT_iff_optimum`: bridges to propositional MaxSAT
  (`Cslib.Logic.PL.MaxSAT`).

## References

* [M. R. Garey, D. S. Johnson, L. Stockmeyer, *Some simplified NP-complete graph
  problems*][GareyJohnsonStockmeyer1976]
* [M. R. Garey, D. S. Johnson, *Computers and Intractability*][GareyJohnson1979], Problem LO5
  (locator from secondary sources)
* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94], Theorem 9.2 (locator from
  secondary sources)
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- An instance `(formula, target)` of **MAX 2-SAT**. -/
@[ext]
structure MaxTwoSATInstance where
  /-- The formula in conjunctive normal form, with at most two literals per clause. -/
  formula : CNF ℕ
  /-- The minimum number of clauses that must be satisfied. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `MaxTwoSATInstance` as `(formula, target)` with `target` in binary. -/
enc_structure encMaxTwoSAT : MaxTwoSATInstance where
  formula : encCNF,
  target : encNat

attribute [fun_prop] encMaxTwoSAT_formula_polyTime encMaxTwoSAT_target_polyTime
  encMaxTwoSAT_mk_polyTime

attribute [local program_certificate] encMaxTwoSAT_mk_polyTime

/-- Maximum 2-satisfiability: the instances `x : MaxTwoSATInstance` such that every clause of
`x.formula` has at most two literals and some assignment satisfies at least `x.target` clauses of
`x.formula`, counted with multiplicity. -/
@[expose]
def MaxTwoSAT : Set MaxTwoSATInstance :=
  {x | (∀ c ∈ x.formula, c.length ≤ 2) ∧
    ∃ σ : ℕ → Bool, x.target ≤ x.formula.countP (Clause.eval σ)}

/-- Membership in `MaxTwoSAT`, unfolded. -/
@[simp]
theorem mem_MaxTwoSAT_iff {φ : CNF ℕ} {K : ℕ} :
    (⟨φ, K⟩ : MaxTwoSATInstance) ∈ MaxTwoSAT ↔
      (∀ c ∈ φ, c.length ≤ 2) ∧ ∃ σ : ℕ → Bool, K ≤ φ.countP (Clause.eval σ) :=
  Iff.rfl

namespace MaxTwoSAT


/-! ### Membership in NP -/

/-- The verifier for `MaxTwoSAT`: check that every clause has at most two literals and count the
clauses satisfied by the certificate assignment of `SAT.assignment`. -/
@[expose]
def verifier (x : MaxTwoSATInstance × List Bool) : Bool :=
  (x.1.formula.all fun c => decide (c.length ≤ 2)) &&
    decide (x.1.target ≤ x.1.formula.countP (Clause.eval (SAT.assignment x.1.formula x.2)))

/-- `MaxTwoSAT.verifier` verifies `MaxTwoSAT` with certificates as long as the encoded instance:
the certificate lists the values of the variables in order of first occurrence. -/
theorem isVerifier : ∀ a, a ∈ MaxTwoSAT ↔
    ∃ w : List Bool, w.length = Polynomial.X.eval (encMaxTwoSAT a).length ∧
    verifier (a, w) = true := by
  refine mem_iff_exists_certificate_of_padding (fun x w _ h => ?_) fun x ⟨hlen, σ, hσ⟩ => ?_
  · simp only [verifier, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, _, h.2⟩
  · refine ⟨x.formula.vars.map σ, ?_, fun k => ?_⟩
    · simpa [encMaxTwoSAT_apply] using (SAT.length_vars_le x.formula).trans
        (length_le_encProd_left encCNF encNat (x.formula, x.target))
    · simp only [verifier, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨hlen, hσ.trans (CNF.countP_eval_congr fun v hv =>
        (SAT.assignment_vars_map_append _ σ _ hv).symm).le⟩

/-- Checking the clause widths and counting the satisfied clauses is polynomial-time: the count
is computed in unary and compared with the binary target. -/
@[fun_prop]
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encProd encMaxTwoSAT encBits) encBool := by
  have _ := computableInPolyTime_all_length_le 2
  have _ := SAT.computableInPolyTime_clause
  unfold verifier
  exact ComputableInPolyTime.bool_and' (by polytime)
    (ComputableInPolyTime.binary_le' (by polytime) (by polytime))

/-- `MaxTwoSAT` belongs to `NP`. -/
theorem mem_NP : MaxTwoSAT ∈ NP encMaxTwoSAT :=
  Cslib.Complexity.mem_NP.2 ⟨Polynomial.X, verifier, computableInPolyTime_verifier, isVerifier⟩

/-! ### The gadget -/

/-- The ten-clause gadget of Garey, Johnson and Stockmeyer for the clause `a ∨ b ∨ c`, with the
variable `w`: the unit clauses `a`, `b`, `c`, `w`, the clauses `¬a ∨ ¬b`, `¬a ∨ ¬c`, `¬b ∨ ¬c`, and
the clauses `a ∨ ¬w`, `b ∨ ¬w`, `c ∨ ¬w`. -/
@[expose]
def gadget (a b c : Literal ℕ) (w : ℕ) : CNF ℕ :=
  [[a], [b], [c], [(w, true)], [a.negate, b.negate], [a.negate, c.negate], [b.negate, c.negate],
    [a, (w, false)], [b, (w, false)], [c, (w, false)]]

/-- The number of satisfied clauses of a gadget whose literals take the values `x`, `y`, `z` and
whose variable takes the value `q`. -/
@[expose]
def gadgetScore (x y z q : Bool) : ℕ :=
  x.toNat + y.toNat + z.toNat + q.toNat + (!x || !y).toNat + (!x || !z).toNat +
    (!y || !z).toNat + (x || !q).toNat + (y || !q).toNat + (z || !q).toNat

/-- The number of satisfied clauses of a gadget depends only on the values of its literals and of
its variable. -/
theorem countP_gadget (σ : ℕ → Bool) (a b c : Literal ℕ) (w : ℕ) :
    (gadget a b c w).countP (Clause.eval σ) =
      gadgetScore (Literal.eval σ a) (Literal.eval σ b) (Literal.eval σ c) (σ w) := by
  simp only [gadget, gadgetScore, List.countP_cons, List.countP_nil, Clause.eval_cons,
    Clause.eval_nil, Literal.eval_negate, Literal.eval_mk, Bool.or_false]
  cases Literal.eval σ a <;> cases Literal.eval σ b <;> cases Literal.eval σ c <;> cases σ w <;>
    rfl

/-- The majority of three truth values. -/
def majority (x y z : Bool) : Bool := x && y || x && z || y && z

/-- A gadget has at most seven satisfied clauses if its clause holds, and at most six otherwise. -/
theorem gadgetScore_le (x y z q : Bool) : gadgetScore x y z q ≤ 6 + (x || y || z).toNat := by
  cases x <;> cases y <;> cases z <;> cases q <;> decide

/-- Setting the variable to the majority of the literals attains the bound of `gadgetScore_le`. -/
theorem gadgetScore_majority (x y z : Bool) :
    gadgetScore x y z (majority x y z) = 6 + (x || y || z).toNat := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Every clause of a gadget has at most two literals. -/
private theorem length_le_of_mem_gadget {a b c : Literal ℕ} {w : ℕ} {d : Clause ℕ}
    (hd : d ∈ gadget a b c w) : d.length ≤ 2 := by
  simp only [gadget, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end MaxTwoSAT

/-! ### The reduction -/

open MaxTwoSAT

/-- Double the variable of a literal; the odd variables are then free for the gadgets. -/
@[expose]
def MaxTwoSAT.doubleLiteral (l : Literal ℕ) : Literal ℕ := (2 * l.1, l.2)

/-- The gadget of the clause numbered `i`, whose first three literals are doubled, with the fresh
variable `2 i + 1`. -/
@[expose]
def MaxTwoSAT.clauseGadget (c : Clause ℕ) (i : ℕ) : CNF ℕ :=
  gadget (doubleLiteral (c.headD (0, true))) (doubleLiteral (c.tail.headD (0, true)))
    (doubleLiteral (c.tail.tail.headD (0, true))) (2 * i + 1)

/-- The reduction from `ExactThreeSAT` to `MaxTwoSAT`: a formula all of whose clauses have three
literals becomes the gadgets of its clauses, with target seven satisfied clauses per gadget. Any
other formula becomes the formula with one empty clause and target one, a fixed no-instance: no
assignment satisfies the empty clause. -/
@[expose]
def toMaxTwoSAT (φ : CNF ℕ) : MaxTwoSATInstance :=
  if φ.all fun c => c.length == 3 then
    ⟨φ.zipIdx.flatMap fun c => clauseGadget c.1 c.2, 7 * φ.length⟩
  else ⟨[[]], 1⟩

/-- On a formula of three-literal clauses the reduction lists the gadgets of the clauses. -/
private theorem MaxTwoSAT.toMaxTwoSAT_of_length {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    toMaxTwoSAT φ = ⟨φ.zipIdx.flatMap fun c => clauseGadget c.1 c.2, 7 * φ.length⟩ :=
  ite_eq_left (by simpa using h3)

/-- Every clause of the reduced formula has at most two literals. -/
theorem length_le_two_of_mem_formula_toMaxTwoSAT {φ : CNF ℕ} {d : Clause ℕ}
    (hd : d ∈ (toMaxTwoSAT φ).formula) : d.length ≤ 2 := by
  unfold toMaxTwoSAT at hd
  split_ifs at hd
  · obtain ⟨_, _, hd⟩ := List.mem_flatMap.1 hd
    exact length_le_of_mem_gadget hd
  · simp [List.mem_singleton.1 hd]

/-- The reduced formula has ten clauses per clause of the source. -/
theorem length_formula_toMaxTwoSAT {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    (toMaxTwoSAT φ).formula.length = 10 * φ.length := by
  rw [toMaxTwoSAT_of_length h3, List.length_flatMap_of_forall_length_eq (k := 10) fun _ _ => rfl,
    List.length_zipIdx, mul_comm]

/-- On a clause of three literals, the gadget score under `σ` is that of the three literal values
under any `τ` with `τ v = σ (2 v)`. -/
private theorem MaxTwoSAT.countP_clauseGadget (σ τ : ℕ → Bool) (hτ : ∀ v, τ v = σ (2 * v))
    (a b c : Literal ℕ) (i : ℕ) :
    (clauseGadget [a, b, c] i).countP (Clause.eval σ) =
      gadgetScore (Literal.eval τ a) (Literal.eval τ b) (Literal.eval τ c) (σ (2 * i + 1)) := by
  cases funext hτ
  exact countP_gadget _ _ _ _ _

/-- Six clauses per numbered clause, and one more for each clause satisfied by `τ`. -/
private theorem MaxTwoSAT.sum_zipIdx_six_add (τ : ℕ → Bool) (φ : CNF ℕ) :
    (φ.zipIdx.map fun p => 6 + (Clause.eval τ p.1).toNat).sum =
      6 * φ.length + φ.countP (Clause.eval τ) := by
  rw [show (fun p : Clause ℕ × ℕ => 6 + (Clause.eval τ p.1).toNat) =
    (fun c => 6 + (Clause.eval τ c).toNat) ∘ Prod.fst from rfl, ← List.map_map,
    List.zipIdx_map_fst]
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.length_cons]
    cases Clause.eval τ c <;> simp <;> ring

/-- An assignment `σ` of the reduced formula satisfies at most six clauses per gadget, and one
more for each source clause satisfied by the values of the doubled variables. -/
theorem countP_formula_toMaxTwoSAT_le (φ : CNF ℕ) (σ : ℕ → Bool) :
    (toMaxTwoSAT φ).formula.countP (Clause.eval σ) ≤
      6 * φ.length + φ.countP (Clause.eval fun v => σ (2 * v)) := by
  by_cases h3 : ∀ c ∈ φ, c.length = 3
  · rw [toMaxTwoSAT_of_length h3, List.countP_flatMap, ← sum_zipIdx_six_add]
    refine List.sum_le_sum fun ⟨c, j⟩ hp => ?_
    obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.1 (h3 c (List.fst_mem_of_mem_zipIdx hp))
    dsimp only [Function.comp_apply]
    rw [countP_clauseGadget σ _ fun _ => rfl]
    simpa [Clause.eval_cons, Bool.or_assoc] using gadgetScore_le _ _ _ (σ (2 * j + 1))
  · have hred : toMaxTwoSAT φ = ⟨[[]], 1⟩ := ite_eq_right (by simpa using h3)
    simp [hred]

/-- Every assignment `τ` of the source extends to an assignment of the reduced formula attaining
the bound of `countP_formula_toMaxTwoSAT_le`: the fresh variable of a gadget takes the majority of
its literals. -/
theorem exists_countP_formula_toMaxTwoSAT_eq {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3)
    (τ : ℕ → Bool) : ∃ σ : ℕ → Bool, (toMaxTwoSAT φ).formula.countP (Clause.eval σ) =
      6 * φ.length + φ.countP (Clause.eval τ) := by
  refine ⟨fun n => if n % 2 = 0 then τ (n / 2) else
    MaxTwoSAT.majority (Literal.eval τ ((φ.getD (n / 2) []).headD (0, true)))
      (Literal.eval τ ((φ.getD (n / 2) []).tail.headD (0, true)))
      (Literal.eval τ ((φ.getD (n / 2) []).tail.tail.headD (0, true))), ?_⟩
  rw [toMaxTwoSAT_of_length h3, List.countP_flatMap, ← sum_zipIdx_six_add]
  refine congrArg List.sum (List.map_congr_left fun ⟨c, j⟩ hp => ?_)
  obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.1 (h3 c (List.fst_mem_of_mem_zipIdx hp))
  have hget : φ[j]? = some [a, b, d] := List.mem_zipIdx_iff_getElem?.1 hp
  dsimp only [Function.comp_apply]
  rw [countP_clauseGadget _ τ fun _ => by simp]
  simp only [show ¬(2 * j + 1) % 2 = 0 by omega, show (2 * j + 1) / 2 = j by omega,
    ↓reduceIte, List.getD_eq_getElem?_getD, hget, Option.getD_some, List.headD_cons,
    List.tail_cons]
  simpa [Clause.eval_cons, Bool.or_assoc] using gadgetScore_majority _ _ _

/-- A formula is in `ExactThreeSAT` exactly when its image under `toMaxTwoSAT` is in
`MaxTwoSAT`. -/
theorem mem_MaxTwoSAT_toMaxTwoSAT_iff (φ : CNF ℕ) :
    toMaxTwoSAT φ ∈ MaxTwoSAT ↔ φ ∈ ExactThreeSAT := by
  by_cases h3 : ∀ c ∈ φ, c.length = 3
  · have htarget : (toMaxTwoSAT φ).target = 7 * φ.length := by rw [toMaxTwoSAT_of_length h3]
    have heval (τ : ℕ → Bool) : φ.eval τ = true ↔ φ.countP (Clause.eval τ) = φ.length :=
      (CNF.eval_eq_true_iff _ _).trans List.countP_eq_length.symm
    constructor
    · rintro ⟨-, σ, hσ⟩
      refine ⟨h3, fun v => σ (2 * v), (heval _).2 (le_antisymm List.countP_le_length ?_)⟩
      have := countP_formula_toMaxTwoSAT_le φ σ
      omega
    · rintro ⟨-, τ, hτ⟩
      obtain ⟨σ, hσ⟩ := exists_countP_formula_toMaxTwoSAT_eq h3 τ
      refine ⟨fun _ => length_le_two_of_mem_formula_toMaxTwoSAT, σ, ?_⟩
      have := (heval τ).1 hτ
      omega
  · have hred : toMaxTwoSAT φ = ⟨[[]], 1⟩ := ite_eq_right (by simpa using h3)
    rw [hred]
    refine iff_of_false (fun ⟨_, σ, hσ⟩ => ?_) fun ⟨h, _⟩ => h3 h
    simp at hσ

/-! ### Polynomial time -/

/-- The reduction `toMaxTwoSAT` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toMaxTwoSAT :
    ComputableInPolyTime toMaxTwoSAT encCNF encMaxTwoSAT := by
  polytime [toMaxTwoSAT, clauseGadget, gadget, doubleLiteral,
    Std.Internal.Sat.Literal.negate, encCNF]

/-- `ExactThreeSAT` reduces to `MaxTwoSAT` in polynomial time via `toMaxTwoSAT`. -/
theorem polyTimeReducible_ExactThreeSAT_MaxTwoSAT :
    PolyTimeReducible encCNF encMaxTwoSAT ExactThreeSAT MaxTwoSAT :=
  ⟨toMaxTwoSAT, computableInPolyTime_toMaxTwoSAT,
    fun φ => (mem_MaxTwoSAT_toMaxTwoSAT_iff φ).symm⟩

/-- `ThreeSAT` reduces to `MaxTwoSAT` in polynomial time: pad every clause to three literals by
repetition (`toExactThreeSAT`), then apply `toMaxTwoSAT`. -/
theorem polyTimeReducible_ThreeSAT_MaxTwoSAT :
    PolyTimeReducible encCNF encMaxTwoSAT ThreeSAT MaxTwoSAT :=
  polyTimeReducible_ThreeSAT_ExactThreeSAT.trans polyTimeReducible_ExactThreeSAT_MaxTwoSAT

/-- `MaxTwoSAT` is `NP`-hard. -/
theorem MaxTwoSAT_npHard : NPHard encMaxTwoSAT MaxTwoSAT :=
  ExactThreeSAT_npHard.trans polyTimeReducible_ExactThreeSAT_MaxTwoSAT

/-- **MAX 2-SAT is NP-complete** [Garey, Johnson and Stockmeyer][GareyJohnsonStockmeyer1976]
(attribution from secondary sources). The target `K` is in binary, and clauses of one literal are
allowed. -/
theorem MaxTwoSAT_npComplete : NPComplete encMaxTwoSAT MaxTwoSAT :=
  ⟨MaxTwoSAT.mem_NP, MaxTwoSAT_npHard⟩

/-! ### Bridge to propositional MaxSAT -/

/-- `x ∈ MaxTwoSAT` iff every clause has width at most `2` and the unweighted logic MaxSAT
instance of `x.formula` admits an assignment with satisfied weight at least `x.target`. -/
theorem mem_maxTwoSAT_iff_hasSatisfiedWeightAtLeast (x : MaxTwoSATInstance) :
    x ∈ MaxTwoSAT ↔
      (∀ c ∈ x.formula, c.length ≤ 2) ∧
        (Cslib.Logic.PL.MaxSAT.unweighted x.formula).HasSatisfiedWeightAtLeast x.target := by
  simp only [MaxTwoSAT, Set.mem_ofPred_eq, Cslib.Logic.PL.MaxSAT.HasSatisfiedWeightAtLeast,
    Cslib.Logic.PL.MaxSAT.feasible_unweighted, Cslib.Logic.PL.MaxSAT.satisfiedWeight_unweighted,
    true_and]

/-- `x ∈ MaxTwoSAT` iff every clause has width at most `2` and `x.target` is at most the
maximum satisfied weight of `Cslib.Logic.PL.MaxSAT.unweighted x.formula`. -/
theorem mem_maxTwoSAT_iff_maxSatisfiedWeight (x : MaxTwoSATInstance) :
    x ∈ MaxTwoSAT ↔
      (∀ c ∈ x.formula, c.length ≤ 2) ∧
        (x.target : WithBot ℕ) ≤
          (Cslib.Logic.PL.MaxSAT.unweighted x.formula).maxSatisfiedWeight := by
  rw [mem_maxTwoSAT_iff_hasSatisfiedWeightAtLeast,
    ← Cslib.Logic.PL.MaxSAT.le_maxSatisfiedWeight_iff]

/-- `x ∈ MaxTwoSAT` in cost-optimum form via `Cslib.Logic.PL.MaxSAT.unweighted`. -/
theorem mem_maxTwoSAT_iff_optimum (x : MaxTwoSATInstance) :
    x ∈ MaxTwoSAT ↔
      (∀ c ∈ x.formula, c.length ≤ 2) ∧
        x.target ≤ x.formula.length ∧
          (Cslib.Logic.PL.MaxSAT.unweighted x.formula).optimum ≤
            ((x.formula.length - x.target : ℕ) : WithTop ℕ) := by
  rw [mem_maxTwoSAT_iff_hasSatisfiedWeightAtLeast,
    Cslib.Logic.PL.MaxSAT.hasSatisfiedWeightAtLeast_iff,
    Cslib.Logic.PL.MaxSAT.totalWeight_unweighted,
    Cslib.Logic.PL.MaxSAT.hasCostAtMost_iff_optimum_le]

end Cslib.Complexity
