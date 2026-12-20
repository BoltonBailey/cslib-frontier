/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Formula
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram
public import CslibFrontier.Logics.FirstOrder.Encoding.Layout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Step

/-!
# First-order model checking in logarithmic space

For every finite relational vocabulary and every first-order sentence `φ`, the inputs encoding
the finite structures satisfying `φ`, with malformed inputs rejected, form a problem in `L`
(`Cslib.Logic.Vocabulary.queryLanguage_mem_L`); so does the query language of every first-order
definable class of finite structures (`Cslib.Logic.FO.Definable.queryLanguage_mem_L`)
[Immerman, Theorem 3.1][Immerman1999]. The sentences are those of Mathlib's first-order logic over
the relational language: atomic formulas are equalities and relation symbols applied to
variables. Immerman's logic `FO` also has constant symbols and the built-in numeric predicates `≤`
and `BIT`; those are not covered here (a relational language has no constant symbols).

The helpers of the construction live in the namespace `Cslib.Logic.Vocabulary.ModelChecker`.

The decider is a counter program (`Turing.CounterProgram`) with random access to the encoded input
(`Cslib.Logic.Vocabulary.modelChecker`). It first checks the shape of the input
(`Cslib.Logic.Vocabulary.ModelChecker.shapeCode`): it counts the unary cardinality `n` by reading
the markers of its frame, then for each relation symbol checks, with a counter, that the next frame
holds exactly `n ^ k` bits for the arity `k` of the symbol, and finally that nothing follows the
last table. It then evaluates `φ` recursively
(`Cslib.Logic.Vocabulary.ModelChecker.formulaCode`), with one register per quantified variable, so
as many registers as the nesting depth of quantifiers, a constant of `φ`.
A quantifier loops over the values below `n`; an atomic formula compares two registers or reads
the bit of a truth table at the position computed from the registers by index arithmetic
(`Cslib.Logic.tupleIndex`). The compilation passes each subformula the labels to continue at when
it is true and when it is false, so the program needs no stack. Every register stays below a
polynomial in the input length, so the program runs in logarithmic space
(`Turing.CounterProgram.computableInLogSpace_of_reaches`).

The empty structure, `n = 0`, is included: universal quantifiers hold and existential ones fail
vacuously, and nullary relations are read from their one-bit tables.

## Main definitions

* `Cslib.Logic.Vocabulary.ModelChecker.shapeCode`: the code checking that an input is well formed.
* `Cslib.Logic.Vocabulary.ModelChecker.formulaCode`: the code evaluating a formula.
* `Cslib.Logic.Vocabulary.modelChecker`: the counter program deciding a sentence.

## Main results

* `Cslib.Logic.Vocabulary.ModelChecker.reaches_shapeCode`: the shape check accepts exactly the
  well-formed inputs.
* `Cslib.Logic.Vocabulary.ModelChecker.reaches_formulaCode`: the compiled code of a formula decides
  its truth in the decoded structure.
* `Cslib.Logic.Vocabulary.queryLanguage_mem_L`: first-order model checking is in `L`.
* `Cslib.Logic.FO.Definable.queryLanguage_mem_L`: the query language of a first-order definable
  class is in `L`.

## References

* [N. Immerman, *Descriptive Complexity*, Theorem 3.1][Immerman1999]
* [M. Sipser, *Introduction to the Theory of Computation*, Section 8.4][Sipser2013]
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

@[expose] public section

universe u v

open FirstOrder Language Structure CategoryTheory Turing Turing.CounterProgram

namespace Cslib.Logic

namespace Vocabulary

open FO Expr

variable {L : Language.{u, v}} (v : Vocabulary L)

namespace ModelChecker

/-! ### Index arithmetic -/

/-- The arity of the symbol at a position, `0` past the last one. -/
def arityAt (i : ℕ) : ℕ := if h : i < v.count then v.arity ⟨i, h⟩ else 0

/-- The number of bits of the table at a position, `n ^ k` for the cardinality `n` in register `0`
and the arity `k`. -/
def lenExpr (i : ℕ) : Expr := pow (reg 0) (arityAt v i)

/-- The position of the table at a position in a well-formed input. -/
def startExpr (i : ℕ) : Expr :=
  add (add (mul (const 2) (reg 0)) (const 1))
    (sum (List.ofFn fun j : Fin i => add (mul (const 2) (lenExpr v j)) (const 1)))

/-- The table index of a tuple of computed values. -/
def tupleExprWith {l : ℕ} (values : Fin l → Expr) : Expr :=
  sum (List.ofFn fun m : Fin l => mul (values m) (pow (reg 0) m))

/-- The index of the tuple of values of some registers. -/
def tupleExpr {l : ℕ} (vars : Fin l → ℕ) : Expr :=
  tupleExprWith fun m => reg (vars m)

/-- The position of a relation-table bit for a tuple of computed values. -/
def bitExprWith (i : ℕ) {l : ℕ} (values : Fin l → Expr) : Expr :=
  add (add (startExpr v i) (mul (const 2) (tupleExprWith values))) (const 1)

/-- The position of the bit of the table at position `i` at the tuple of values of some
registers, in a well-formed input. -/
def bitExpr (i : ℕ) {l : ℕ} (vars : Fin l → ℕ) : Expr :=
  bitExprWith v i fun m => reg (vars m)

variable {v}

private theorem eval_tupleExprWith {l n : ℕ} (values : Fin l → Expr) {regs : List ℕ}
    (h0 : regs.getD 0 0 = n) (x : Fin l → Fin n)
    (hx : ∀ m, (values m).eval regs = x m) :
    (tupleExprWith values).eval regs = tupleIndex x := by
  simp only [tupleExprWith, eval_sum, List.map_ofFn, List.sum_ofFn, Function.comp_def, eval_mul,
    eval_reg, eval_pow, hx, h0, tupleIndex_apply]

theorem eval_tupleExpr {l n : ℕ} (vars : Fin l → ℕ) {regs : List ℕ} (h0 : regs.getD 0 0 = n)
    (x : Fin l → Fin n) (hx : ∀ m, regs.getD (vars m) 0 = x m) :
    (tupleExpr vars).eval regs = tupleIndex x :=
  eval_tupleExprWith _ h0 x hx

private theorem eval_startExpr {a : EncodedStructure} (ha : v.WellFormed a) {regs : List ℕ}
    (h0 : regs.getD 0 0 = a.card) {i : ℕ} (hi : i ≤ v.count) :
    (startExpr v i).eval regs = tableStart a i := by
  simp only [startExpr, eval_add, eval_mul, eval_const, eval_reg, h0, eval_sum, List.map_ofFn,
    tableStart]
  congr 2
  refine List.ext_getElem (by simp [ha.1, Nat.min_eq_left hi]) fun j h₁ _ => ?_
  have hj : j < v.count := lt_of_lt_of_le (by simpa using h₁) hi
  have htab := ha.2 ⟨j, hj⟩
  rw [List.getD_eq_getElem _ _ (hj.trans_eq ha.1.symm)] at htab
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_take, Function.comp_apply,
    eval_add, eval_mul, eval_const, lenExpr, eval_pow, eval_reg, h0, arityAt, hj, ↓reduceDIte, htab]

theorem eval_bitExprWith {a : EncodedStructure} (ha : v.WellFormed a) {regs : List ℕ}
    (h0 : regs.getD 0 0 = a.card) {i : ℕ} (hi : i ≤ v.count) {l : ℕ}
    (values : Fin l → Expr) (x : Fin l → Fin a.card)
    (hx : ∀ m, (values m).eval regs = x m) :
    (bitExprWith v i values).eval regs = tableStart a i + 2 * tupleIndex x + 1 := by
  simp only [bitExprWith, eval_add, eval_mul, eval_const, eval_startExpr ha h0 hi,
    eval_tupleExprWith values h0 x hx]

/-! ### Checking the shape of the input -/

section Shape

variable (v)

/-- The code checking the table at position `i`, placed at the label `c`, with the cardinality `n`
in register `0` and the position of the table in register `1`: register `2` counts the markers of
the table up to `n ^ k`, for the arity `k` of the symbol; then the code checks the terminator,
moves register `1` past the table and goes to `c + 6`. It goes to `F` on a missing marker, a
missing terminator, or the end of the input. -/
def tableCode (c i F : ℕ) : List Instr :=
  [.assign 2 (const 0) (c + 1),
   .lt (reg 2) (lenExpr v i) (c + 2) (c + 3),
   .read (add (reg 1) (mul (const 2) (reg 2))) (c + 4) F F,
   .read (add (reg 1) (mul (const 2) (lenExpr v i))) F (c + 5) F,
   .assign 2 (add (reg 2) (const 1)) (c + 1),
   .assign 1 (add (add (reg 1) (mul (const 2) (lenExpr v i))) (const 1)) (c + 6)]

/-- The code checking that an input is well formed, placed at the label `b`, with register `0`
holding `0`: it counts the markers of the unary cardinality into register `0`, checks every table
(`Cslib.Logic.Vocabulary.ModelChecker.tableCode`), and checks that the input ends after the last
table. It goes to `T` if the input is well formed, with its cardinality in register `0`, and to `F`
otherwise. -/
def shapeCode (b T F : ℕ) : List Instr :=
  [.read (mul (const 2) (reg 0)) (b + 1) (b + 2) F,
   .assign 0 (add (reg 0) (const 1)) b,
   .assign 1 (add (mul (const 2) (reg 0)) (const 1)) (b + 3)] ++
  (List.range v.count).flatMap (fun i => tableCode v (b + 3 + 6 * i) i F) ++
  [.read (reg 1) F F T]

private theorem length_tableCode (c i F : ℕ) : (tableCode v c i F).length = 6 := rfl

private theorem length_tables (b F : ℕ) :
    ((List.range v.count).flatMap fun i => tableCode v (b + 3 + 6 * i) i F).length =
      6 * v.count := by
  simp [List.length_flatMap, length_tableCode, Nat.mul_comm]

theorem length_shapeCode (b T F : ℕ) : (shapeCode v b T F).length = 4 + 6 * v.count := by
  simp only [shapeCode, List.length_append, length_tables, List.length_cons, List.length_nil]
  omega

/-- The table at position `i` exists and has `n ^ k` bits, for the arity `k` of the symbol. -/
def TableOk (a : EncodedStructure) (i : ℕ) : Prop :=
  ∃ h : i < a.tables.length, a.tables[i].length = a.card ^ arityAt v i

instance (a : EncodedStructure) (i : ℕ) : Decidable (TableOk v a i) :=
  inferInstanceAs (Decidable (∃ h : i < a.tables.length, a.tables[i].length = a.card ^ arityAt v i))

variable {v}

private theorem wellFormed_iff_tableOk {a : EncodedStructure} :
    v.WellFormed a ↔ (∀ i < v.count, TableOk v a i) ∧ a.tables.length = v.count := by
  refine ⟨fun ⟨hlen, htab⟩ => ⟨fun i hi => ⟨hi.trans_eq hlen.symm, ?_⟩, hlen⟩,
    fun ⟨hok, hlen⟩ => ⟨hlen, fun i => ?_⟩⟩
  · simpa only [arityAt, hi, ↓reduceDIte, List.getD_eq_getElem _ _ (hi.trans_eq hlen.symm)] using
      htab ⟨i, hi⟩
  · obtain ⟨hi, h⟩ := hok i i.isLt
    simpa only [arityAt, i.isLt, ↓reduceDIte, List.getD_eq_getElem _ _ hi] using h

variable {P : CounterProgram} {a : EncodedStructure} {B : ℕ}

private theorem le_tables_length_of_tableOk {m : ℕ} (hok : ∀ i < m, TableOk v a i) :
    m ≤ a.tables.length :=
  m.eq_zero_or_pos.elim (fun h => h ▸ Nat.zero_le _)
    fun hm => Nat.sub_add_cancel hm ▸ (hok (m - 1) (by omega)).1

private theorem eval_lenExpr {regs : List ℕ} (h0 : regs.getD 0 0 = a.card) (i : ℕ) :
    (lenExpr v i).eval regs = a.card ^ arityAt v i := by
  simp only [lenExpr, eval_pow, eval_reg, h0]

/-- Counting the markers of the unary cardinality. -/
private theorem reaches_count {b F : ℕ}
    (h₀ : P.instr b = .read (mul (const 2) (reg 0)) (b + 1) (b + 2) F)
    (h₁ : P.instr (b + 1) = .assign 0 (add (reg 0) (const 1)) b) (hnB : a.card ≤ B)
    (regs : List ℕ) (hlen : 0 < regs.length) (hB : ∀ r ∈ regs, r ≤ B) :
    ∀ k ≤ a.card,
      P.Reaches (encStructure a) (P.Running B) ⟨b, regs.set 0 k⟩ ⟨b + 2, regs.set 0 a.card⟩ := by
  intro k hk
  induction h : a.card - k generalizing k with
  | zero =>
    obtain rfl : k = a.card := by omega
    cp_step [getD_set_self hlen, getElem?_encStructure_two_mul_card]
  | succ e ih =>
    have hih := ih (k + 1) (by omega) (by omega)
    cp_step [getD_set_self hlen, getElem?_encStructure_two_mul (by omega : k < a.card)]
    cp_step [getD_set_self hlen, List.set_set]

/-- The markers of a table, counted up to `n ^ k`. -/
private theorem reaches_markers {c i F : ℕ}
    (h₁ : P.instr (c + 1) = .lt (reg 2) (lenExpr v i) (c + 2) (c + 3))
    (h₂ : P.instr (c + 1 + 1) = .read (add (reg 1) (mul (const 2) (reg 2))) (c + 4) F F)
    (h₄ : P.instr (c + 1 + 1 + 1 + 1) = .assign 2 (add (reg 2) (const 1)) (c + 1))
    (hi : i < a.tables.length) (hLB : a.card ^ arityAt v i ≤ B)
    (regs : List ℕ) (h0 : regs.getD 0 0 = a.card) (h1 : regs.getD 1 0 = tableStart a i)
    (hlen : 3 ≤ regs.length) (hB : ∀ r ∈ regs, r ≤ B) :
    let m := min (a.card ^ arityAt v i) a.tables[i].length
    ∀ j ≤ m,
      P.Reaches (encStructure a) (P.Running B) ⟨c + 1, regs.set 2 j⟩
        ⟨if a.card ^ arityAt v i ≤ a.tables[i].length then c + 3 else F, regs.set 2 m⟩ := by
  have h0s (j : ℕ) : (regs.set 2 j).getD 0 0 = a.card := by rw [getD_set_ne (by omega), h0]
  have h1s (j : ℕ) : (regs.set 2 j).getD 1 0 = tableStart a i := by rw [getD_set_ne (by omega), h1]
  have h2s (j : ℕ) : (regs.set 2 j).getD 2 0 = j := getD_set_self (by omega)
  intro m j hj
  induction h : m - j generalizing j with
  | zero =>
    obtain rfl : j = m := by omega
    by_cases hle : a.card ^ arityAt v i ≤ a.tables[i].length
    · cp_step [eval_lenExpr (h0s _), h2s, hle]
    · cp_step [eval_lenExpr (h0s _), h2s, hle]
      cp_step [h1s, h2s, show m = a.tables[i].length by omega,
        getElem?_encStructure_tableStart_two_mul_length hi]
  | succ e ih =>
    have hih := ih (j + 1) (by omega) (by omega)
    cp_step [eval_lenExpr (h0s _), h2s]
    cp_step [h1s, h2s, getElem?_encStructure_tableStart_two_mul hi (j := j) (by omega)]
    cp_step [h2s, List.set_set]

/-- **Checking a table**: from the code of the table at position `i ≤ |tables|`, with the
cardinality in register `0` and the position of the table in register `1`, the program moves
register `1` past the table and goes to `c + 6` if the table exists and has `n ^ k` bits, and goes
to `F` otherwise. -/
private theorem reaches_tableCode {c i F : ℕ} (hP : P.CodeAt c (tableCode v c i F))
    (hi : i ≤ a.tables.length) (hLB : a.card ^ arityAt v i ≤ B) (hwB : (encStructure a).length ≤ B)
    (regs : List ℕ) (h0 : regs.getD 0 0 = a.card) (h1 : regs.getD 1 0 = tableStart a i)
    (hlen : 3 ≤ regs.length) (hB : ∀ r ∈ regs, r ≤ B) :
    ∃ regs', P.Reaches (encStructure a) (P.Running B) ⟨c, regs⟩
      ⟨if TableOk v a i then c + 6 else F, regs'⟩ ∧ regs'.length = regs.length ∧
      regs'.getD 0 0 = a.card ∧ (TableOk v a i → regs'.getD 1 0 = tableStart a (i + 1)) ∧
      ∀ r ∈ regs', r ≤ B := by
  simp only [tableCode, codeAt_cons] at hP
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, -⟩ := hP
  have h0s (k : ℕ) : (regs.set 2 k).getD 0 0 = a.card := by rw [getD_set_ne (by omega), h0]
  have h1s (k : ℕ) : (regs.set 2 k).getD 1 0 = tableStart a i := by rw [getD_set_ne (by omega), h1]
  by_cases hok : TableOk v a i
  · obtain ⟨hi, heq⟩ := hok
    have hmark := reaches_markers h₁ h₂ h₄ hi hLB regs h0 h1 hlen hB 0 (Nat.zero_le _)
    have hnext : tableStart a i + 2 * a.card ^ arityAt v i + 1 = tableStart a (i + 1) := by
      rw [tableStart_succ hi, heq]
    refine ⟨(regs.set 2 (min (a.card ^ arityAt v i) a.tables[i].length)).set 1
        (tableStart a (i + 1)), ?_, by simp, by grind [getD_set_ne],
      fun _ => by grind [getD_set_self],
      by grind [List.mem_or_eq_of_mem_set, tableStart_le_length]⟩
    rw [ite_eq_left ⟨hi, heq⟩]
    rw [ite_eq_left heq.ge] at hmark
    refine Reaches.assign h₀ hB (hmark.trans ?_)
    cp_step [eval_lenExpr (h0s _), h1s, heq ▸ getElem?_encStructure_tableStart_two_mul_length hi]
    cp_step [eval_lenExpr (h0s _), h1s, hnext]
  · suffices ∃ k ≤ B, P.Reaches (encStructure a) (P.Running B) ⟨c + 1, regs.set 2 0⟩
        ⟨F, regs.set 2 k⟩ by
      obtain ⟨k, hkB, hreach⟩ := this
      exact ⟨regs.set 2 k, ite_eq_right hok ▸ Reaches.assign h₀ hB hreach, by simp, h0s k,
        fun h => absurd h hok, List.forall_mem_set_of_forall_mem hB hkB⟩
    rcases lt_or_eq_of_le hi with hi | hi
    · have hmark := reaches_markers h₁ h₂ h₄ hi hLB regs h0 h1 hlen hB 0 (Nat.zero_le _)
      refine ⟨min (a.card ^ arityAt v i) a.tables[i].length, (Nat.min_le_left _ _).trans hLB, ?_⟩
      rcases lt_or_gt_of_ne (fun h => hok ⟨hi, h⟩) with hlt | hgt
      · rwa [ite_eq_right (Nat.not_le_of_lt hlt)] at hmark
      · rw [ite_eq_left hgt.le] at hmark
        exact hmark.trans (by
          cp_step [eval_lenExpr (h0s _), h1s, getElem?_encStructure_tableStart_two_mul hi hgt])
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have h2' : (regs.set 2 0).getD 2 0 = 0 := getD_set_self (by omega)
      by_cases hL0 : 0 < a.card ^ arityAt v i
      · cp_step [eval_lenExpr (h0s _), h2', hL0]
        cp_step [h1s, h2', hi, getElem?_encStructure_tableStart_length_add]
      · cp_step [eval_lenExpr (h0s _), h2', hL0]
        cp_step [eval_lenExpr (h0s _), h1s, hi, getElem?_encStructure_tableStart_length_add]

/-- **Checking the tables**, from the table at position `m` on. -/
private theorem reaches_tables {b F : ℕ}
    (hP : P.CodeAt (b + 3) ((List.range v.count).flatMap fun i => tableCode v (b + 3 + 6 * i) i F))
    (hLB : ∀ i, a.card ^ arityAt v i ≤ B) (hwB : (encStructure a).length ≤ B) :
    ∀ m (regs : List ℕ), m ≤ v.count → (∀ i < m, TableOk v a i) →
      regs.getD 0 0 = a.card → regs.getD 1 0 = tableStart a m → 3 ≤ regs.length →
      (∀ r ∈ regs, r ≤ B) →
      ∃ regs', P.Reaches (encStructure a) (P.Running B) ⟨b + 3 + 6 * m, regs⟩
        ⟨if ∀ i < v.count, TableOk v a i then b + 3 + 6 * v.count else F, regs'⟩ ∧
        regs'.length = regs.length ∧ regs'.getD 0 0 = a.card ∧
        ((∀ i < v.count, TableOk v a i) → regs'.getD 1 0 = tableStart a v.count) ∧
        ∀ r ∈ regs', r ≤ B := by
  intro m regs hm hok h0 h1 hlen hB
  induction h : v.count - m generalizing m regs with
  | zero =>
    obtain rfl : m = v.count := by omega
    exact ⟨regs, ite_eq_left hok ▸ Reaches.refl _, rfl, h0, fun _ => h1, hB⟩
  | succ e ih =>
    have hmc : m < v.count := by omega
    obtain ⟨regs₁, hreach₁, hlen₁, h0₁, h1₁, hB₁⟩ :=
      reaches_tableCode (CodeAt.flatMap_range (f := fun i => tableCode v (b + 3 + 6 * i) i F)
        (fun i => length_tableCode v _ i F) hP m hmc) (le_tables_length_of_tableOk hok)
        (hLB m) hwB regs h0 h1 hlen hB
    by_cases hokm : TableOk v a m
    · obtain ⟨regs₂, hreach₂, hlen₂, h0₂, h1₂, hB₂⟩ :=
        ih (m + 1) regs₁ (by omega)
          (fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (hok i) (· ▸ hokm))
          h0₁ (h1₁ hokm) (hlen₁ ▸ hlen) hB₁ (by omega)
      rw [ite_eq_left hokm, show b + 3 + 6 * m + 6 = b + 3 + 6 * (m + 1) by omega] at hreach₁
      exact ⟨regs₂, hreach₁.trans hreach₂, hlen₂.trans hlen₁, h0₂, h1₂, hB₂⟩
    · have hall : ¬ ∀ i < v.count, TableOk v a i := fun h => hokm (h m hmc)
      exact ⟨regs₁, by simpa [hokm, hall] using hreach₁, hlen₁, h0₁, fun h => absurd h hall, hB₁⟩

/-- **The shape check accepts exactly the well-formed inputs**: from the code of the shape check,
with register `0` holding `0`, the program goes to `T` with the cardinality in register `0` if the
input is well formed, and to `F` otherwise. The registers stay below `B` if `B` bounds the length
of the input and the sizes `n ^ k` of the tables. -/
theorem reaches_shapeCode {b T F : ℕ} (hP : P.CodeAt b (shapeCode v b T F))
    (hLB : ∀ i, a.card ^ arityAt v i ≤ B) (hwB : (encStructure a).length ≤ B) (regs : List ℕ)
    (h0 : regs.getD 0 0 = 0) (hlen : 3 ≤ regs.length) (hB : ∀ r ∈ regs, r ≤ B) :
    ∃ regs', P.Reaches (encStructure a) (P.Running B) ⟨b, regs⟩
      ⟨if v.WellFormed a then T else F, regs'⟩ ∧ regs'.length = regs.length ∧
      (v.WellFormed a → regs'.getD 0 0 = a.card) ∧ ∀ r ∈ regs', r ≤ B := by
  simp only [shapeCode, codeAt_append, codeAt_cons, List.length_append, length_tables,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, ← Nat.add_assoc] at hP
  obtain ⟨⟨⟨h₀, h₁, h₂, -⟩, htab⟩, hend, -⟩ := hP
  rw [show b + 1 + 1 = b + 2 by omega] at h₂
  have hnB : a.card ≤ B := (card_le_length_encStructure a).trans hwB
  have h0' : regs[0] = 0 := by rw [← List.getD_eq_getElem _ _ (by omega), h0]
  have hset0 : regs.set 0 0 = regs := by
    simpa only [h0'] using List.set_getElem_self (as := regs) (i := 0) (by omega)
  have hreach₁ : P.Reaches (encStructure a) (P.Running B) ⟨b, regs⟩ ⟨b + 2, regs.set 0 a.card⟩ := by
    simpa only [hset0] using reaches_count h₀ h₁ hnB regs (by omega) hB 0 (Nat.zero_le _)
  set regs₁ := (regs.set 0 a.card).set 1 (2 * a.card + 1)
  obtain ⟨regs₂, hreach₂, hlen₂, h0₂, h1₂, hB₂⟩ :=
    reaches_tables htab hLB hwB 0 regs₁ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _))
      (by grind [getD_set_self, getD_set_ne])
      (by simp only [regs₁, getD_set_self (List.length_set.symm ▸ show 1 < regs.length by omega),
        tableStart, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero])
      (by grind) (List.forall_mem_set_of_forall_mem
        (List.forall_mem_set_of_forall_mem hB hnB) ((two_mul_card_add_one_le_length a).trans hwB))
  rw [Nat.mul_zero, Nat.add_zero] at hreach₂
  have hreach : P.Reaches (encStructure a) (P.Running B) ⟨b, regs⟩
      ⟨if ∀ i < v.count, TableOk v a i then b + 3 + 6 * v.count else F, regs₂⟩ :=
    hreach₁.trans (by cp_step [getD_set_self (by omega : 0 < regs.length)])
  by_cases hall : ∀ i < v.count, TableOk v a i
  · rw [ite_eq_left hall] at hreach
    refine ⟨regs₂, hreach.trans (Reaches.read hend hB₂ ?_), by grind, fun _ => h0₂, hB₂⟩
    simp only [eval_reg, h1₂ hall]
    rcases lt_or_eq_of_le (le_tables_length_of_tableOk hall) with hlt | heq
    · have hwf : ¬ v.WellFormed a := fun h => hlt.ne' (wellFormed_iff_tableOk.mp h).2
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (getElem?_encStructure_tableStart_isSome hlt)
      rw [hx, ite_eq_right hwf]
      cases x <;> exact Reaches.refl _
    · have hwf : v.WellFormed a := wellFormed_iff_tableOk.mpr ⟨hall, heq.symm⟩
      rw [ite_eq_left hwf, ← Nat.add_zero (tableStart a v.count), heq,
        getElem?_encStructure_tableStart_length_add]
      exact Reaches.refl _
  · have hwf : ¬ v.WellFormed a := fun h => hall (wellFormed_iff_tableOk.mp h).1
    exact ⟨regs₂, by simpa [hall, hwf] using hreach, by grind, fun h => absurd h hwf, hB₂⟩

variable (v)

theorem pow_arityAt_le (a : EncodedStructure) (i : ℕ) :
    a.card ^ arityAt v i ≤ ((encStructure a).length + 1) ^ v.maxArity := by
  refine (Nat.pow_le_pow_left ((card_le_length_encStructure a).trans (Nat.le_succ _)) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)
  unfold arityAt
  split_ifs with h
  · exact v.arity_le_maxArity ⟨i, h⟩
  · exact Nat.zero_le _

theorem length_le_pow_maxArity (a : EncodedStructure) :
    (encStructure a).length ≤ ((encStructure a).length + 1) ^ v.maxArity :=
  (Nat.le_succ _).trans (Nat.le_self_pow (by simp [Vocabulary.maxArity]) _)

end Shape

/-! ### Evaluating formulas -/

variable [L.IsRelational]

section Eval

/-- The register holding the variable of a term of a relational language: `fv x` for the free
variable `x`, and `base + i` for the bound variable `i`. -/
def termReg {α : Type*} (fv : α → ℕ) (base : ℕ) {k : ℕ}
    (t : L.Term (α ⊕ Fin k)) : ℕ :=
  Sum.elim fv (fun i : Fin k => base + i) (termVar t)

/-- The register of the variable of a term holds the value of the term. -/
private theorem getD_termReg {α : Type*} {n : ℕ} [L.Structure (Fin n)] {fv : α → ℕ}
    {base k : ℕ} {regs : List ℕ} {val : α → Fin n} {xs : Fin k → Fin n}
    (hv : ∀ x, regs.getD (fv x) 0 = val x) (hxs : ∀ i : Fin k, regs.getD (base + i) 0 = xs i)
    (t : L.Term (α ⊕ Fin k)) :
    regs.getD (termReg fv base t) 0 = (t.realize (Sum.elim val xs) : Fin n) := by
  rw [realize_termVar, termReg]
  exact Sum.rec hv hxs (termVar t)

variable (v)

/-- The original order-free atomic handlers: variables are stored in registers, and input
relations are read from their encoded truth tables. -/
def atomicCompiler {α : Type*} (fv : α → ℕ) (base : ℕ) : AtomicCompiler L α where
  term t := reg (termReg fv base t)
  rel R ts T F :=
    .read (bitExpr v (v.index ⟨_, R⟩) fun m => termReg fv base (ts m)) T F F

/-- The code evaluating an order-free formula, with the cardinality in register `0`, free
variables in registers `fv` and bound variables starting at `base`. -/
def formulaCode {α : Type*} (fv : α → ℕ) (base : ℕ) {k : ℕ}
    (φ : L.BoundedFormula α k) (b T F : ℕ) : List Instr :=
  formulaCodeWith (atomicCompiler v fv base) base φ b T F

private theorem length_formulaCode {α : Type*} (fv : α → ℕ) (base : ℕ) {k : ℕ}
    (φ : L.BoundedFormula α k) (b T F : ℕ) :
    (formulaCode v fv base φ b T F).length = codeLength φ :=
  length_formulaCodeWith _ _ _ _ _ _

variable {v}

/-- **Reading a relation table.** In a well-formed input, a read instruction at the table bit of
`R` for computed values `x` branches to `T` exactly when `R` holds at `x` in the decoded structure.
This is the relation case of both the order-free and the ordered atomic compilers. -/
theorem reaches_read_bitExprWith {a : EncodedStructure} (ha : v.WellFormed a) {r : ℕ}
    (R : L.Relations r) {values : Fin r → Expr} {x : Fin r → Fin a.card} {P : CounterProgram}
    {b T F B : ℕ} {regs : List ℕ} (h0 : regs.getD 0 0 = a.card) (hB : ∀ y ∈ regs, y ≤ B)
    (hinstr : P.instr b = .read (bitExprWith v (v.index ⟨_, R⟩) values) T F F)
    (hx : ∀ m, (values m).eval regs = x m) :
    ∃ res : Bool, (res = true ↔ (letI := v.decode a; RelMap R x)) ∧
      P.Reaches (encStructure a) (P.Running B) ⟨b, regs⟩ ⟨if res then T else F, regs⟩ := by
  have hi : v.index ⟨_, R⟩ < a.tables.length := ha.1 ▸ v.index_lt _
  have htab : v.table a ⟨_, R⟩ = a.tables[v.index ⟨_, R⟩] := List.getD_eq_getElem _ _ hi
  have hj : tupleIndex x < a.tables[v.index ⟨_, R⟩].length := by
    simpa only [← htab, ha.length_table] using tupleIndex_lt x
  refine ⟨a.tables[v.index ⟨_, R⟩][tupleIndex x],
    by simp only [relMap_decode, htab, List.getD_eq_getElem _ _ hj], Reaches.read hinstr hB ?_⟩
  rw [eval_bitExprWith ha h0 (v.index_lt ⟨_, R⟩).le values x hx,
    getElem?_encStructure_tableStart_two_mul_add_one hi hj]
  cases a.tables[v.index ⟨_, R⟩][tupleIndex x] <;> exact Reaches.refl _

/-- The order-free handlers implement their actual table/variable semantics. -/
theorem atomicCompiler_correct {a : EncodedStructure} (ha : v.WellFormed a)
    {α : Type*} (fv : α → ℕ) (base : ℕ) (val : α → Fin a.card) :
    let _ := v.decode a
    (atomicCompiler v fv base).Correct (encStructure a) fv base val :=
  let _ := v.decode a
  ⟨fun _ _ _ hv hxs t => getD_termReg hv hxs t,
    fun R _ _ _ _ _ _ _ _ h0 hv hxs hB hinstr =>
      reaches_read_bitExprWith ha R h0 hB hinstr fun _ => getD_termReg hv hxs _⟩

/-- **The compiled code of a formula decides its truth** in the decoded structure of a well-formed
input: from the code of `φ` at `b`, with the cardinality in register `0`, the values `val` of the
free variables in the registers `fv` below `base` and the values `xs` of the bound variables in the
registers from `base` on, the program goes to `T` if `φ` holds under `val` and `xs` and to `F`
otherwise, keeping the registers below `base + k` and the bound `B` of the registers. -/
theorem reaches_formulaCode {P : CounterProgram} {a : EncodedStructure} (ha : v.WellFormed a)
    {B : ℕ} (hnB : a.card ≤ B) {α : Type*} (fv : α → ℕ) (base : ℕ) (hbase : 0 < base)
    (hfv : ∀ x, fv x < base) (val : α → Fin a.card) :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k) (b T F : ℕ) (regs : List ℕ) (xs : Fin k → Fin a.card),
      P.CodeAt b (formulaCode v fv base φ b T F) → base + boundDepth φ ≤ regs.length →
      regs.getD 0 0 = a.card → (∀ r ∈ regs, r ≤ B) → (∀ x, regs.getD (fv x) 0 = val x) →
      (∀ i : Fin k, regs.getD (base + i) 0 = xs i) →
      ∃ (res : Bool) (regs' : List ℕ),
        (res = true ↔ (letI := v.decode a; φ.Realize val xs)) ∧
        P.Reaches (encStructure a) (P.Running B) ⟨b, regs⟩ ⟨if res then T else F, regs'⟩ ∧
        Kept B (base + k) regs regs' :=
  let _ := v.decode a
  reaches_formulaCodeWith (P := P) hnB fv base hbase hfv val (atomicCompiler v fv base)
    (atomicCompiler_correct ha fv base val)

end Eval

end ModelChecker

open ModelChecker

variable [L.IsRelational]

/-! ### The model checker -/

/-- The counter program deciding a sentence: the shape check, then the evaluation of the sentence,
then a halt with output `[true]` or `[false]`. Its registers are the cardinality, the position and
the counter of the shape check, and one register per bound variable. -/
def modelChecker (φ : L.Sentence) : CounterProgram where
  code :=
    shapeCode v 0 (4 + 6 * v.count) (4 + 6 * v.count + codeLength φ + 1) ++
      formulaCode v (fun e : Empty => e.elim) 3 φ (4 + 6 * v.count) (4 + 6 * v.count + codeLength φ)
        (4 + 6 * v.count + codeLength φ + 1) ++
      [.accept, .reject]
  registers := 3 + boundDepth φ

/-- **First-order model checking is in logarithmic space**: for a finite relational vocabulary `v`
and a first-order sentence `φ`, the inputs encoding the finite structures that satisfy `φ` form
a problem in `L` [Immerman, Theorem 3.1][Immerman1999]. Malformed inputs are not in the problem;
the empty structure is included. The sentence uses the relation symbols of the vocabulary and
equality, without Immerman's constant symbols and built-in order and `BIT`. -/
theorem queryLanguage_mem_L (φ : L.Sentence) :
    v.queryLanguage {M | M ⊨ φ} ∈ Complexity.L encStructure := by
  classical
  refine ⟨fun a => decide (a ∈ v.queryLanguage {M | M ⊨ φ}), ?_, fun a => by simp⟩
  refine (v.modelChecker φ).computableInLogSpace_of_reaches v.maxArity fun a => ?_
  have hcode : (v.modelChecker φ).CodeAt 0 (v.modelChecker φ).code :=
    codeAt_of_code_eq (pre := []) (post := []) (by simp)
  change (v.modelChecker φ).CodeAt 0 (_ ++ _ ++ _) at hcode
  simp only [codeAt_append, codeAt_cons, List.length_append, length_shapeCode,
    length_formulaCode, Nat.zero_add] at hcode
  obtain ⟨⟨hshape, hcomp⟩, hacc, hrej, -⟩ := hcode
  have hwB := length_le_pow_maxArity v a
  obtain ⟨regs₁, hreach₁, hlen₁, h0₁, hB₁⟩ :=
    reaches_shapeCode hshape (pow_arityAt_le v a) hwB (List.replicate (3 + boundDepth φ) 0)
      (by simp) (by simp) (by simp)
  by_cases hwf : v.WellFormed a
  · rw [ite_eq_left hwf] at hreach₁
    obtain ⟨res, regs₂, hres, hreach₂, -, -, hB₂⟩ :=
      reaches_formulaCode hwf ((card_le_length_encStructure a).trans hwB)
        (fun e : Empty => e.elim) 3 (by decide) (fun e => e.elim) default φ _ _ _ regs₁ default
        hcomp (by simp [hlen₁]) (h0₁ hwf) hB₁ (fun e => e.elim) (fun i => i.elim0)
    have hmem : a ∈ v.queryLanguage {M | M ⊨ φ} ↔ res = true :=
      mem_queryLanguage.trans ((and_iff_right hwf).trans hres.symm)
    refine ⟨⟨_, regs₂⟩, hreach₁.trans hreach₂, ?_, hB₂⟩
    cases res
    · simp [hrej, hmem]
    · simp [hacc, hmem]
  · rw [ite_eq_right hwf] at hreach₁
    exact ⟨⟨_, regs₁⟩, hreach₁, by simp [hrej, mem_queryLanguage, hwf], hB₁⟩

end Vocabulary

/-- **First-order definable classes have query languages in logarithmic space**: for a finite
relational vocabulary `v`, the query language of a first-order definable class of finite structures
is in `L` [Immerman, Theorem 3.1][Immerman1999]. Definable classes are closed under isomorphism
(`Cslib.Logic.FO.Definable.isoClosed`), so membership does not depend on the numbering of an
encoded structure (`Cslib.Logic.Vocabulary.mem_queryLanguage_encode`). The defining sentence is over
the relational language, without Immerman's constant symbols and built-in order and `BIT`. -/
theorem FO.Definable.queryLanguage_mem_L {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {K : Set (Bundled.{0} L.Structure)} (hK : FO.Definable K) :
    v.queryLanguage K ∈ Complexity.L encStructure := by
  obtain ⟨φ, hφ⟩ := hK
  convert v.queryLanguage_mem_L φ using 1
  ext a
  have : Finite (v.decoded a) := inferInstanceAs (Finite (Fin a.card))
  simp only [Vocabulary.mem_queryLanguage]
  exact and_congr_right fun _ => hφ (v.decoded a)

end Cslib.Logic
