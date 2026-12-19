/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.RootCircuit
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Symbolic rational fractions and simultaneous circuit synthesis for `AlgTree`

Shared symbolic polynomial-fraction (`Cslib.BSS.SymRat`) layer, concrete/symbolic matching
invariant (`Cslib.BSS.RatValsMatch`), division-free degree-bound combinators, and simultaneous
arithmetic circuit `Synthesis` engine (`Cslib.BSS.bssTraceStateSet`) consumed by both equality-
branching traces (`CslibFrontier.Computability.BSS.Trace.Extraction`) and ordered traces
(`CslibFrontier.Computability.BSS.OrderedTree`).

## Main definitions

* `Cslib.BSS.SymRat`, `Cslib.BSS.AlgArg.symRat`, `Cslib.BSS.AlgOp.symRat`,
  `Cslib.BSS.SymRat.appendOpStep`, `Cslib.BSS.RatValsMatch`: formal polynomial fractions and
  concrete/symbolic matching invariant.
* `Cslib.BSS.bssEvalFn`, `Cslib.BSS.bssTraceStateSet`: shared polynomial-synthesis state set along
  symbolic traces.

## Main results

* `Cslib.BSS.ratValsMatch_step_nondiv`, `Cslib.BSS.ratValsMatch_step_div`: single-step soundness of
  symbolic fractions under concrete evaluation.
* `Cslib.BSS.symRat_nondiv_den_not_P`, `Cslib.BSS.symRat_div_den_not_P`: denominator non-vanishing
  invariants modulo any prime-like predicate `P`.
* `Cslib.BSS.AlgTree.divFree_comp_degree_bound`, `Cslib.BSS.AlgTree.divFree_branch_le`: shared
  division-free `2 ^ mulDepth` degree-bound steps.
* `Cslib.BSS.synthesis_initial_bssTraceStateSet`, `Cslib.BSS.synthesis_bssTraceStep_op`,
  `Cslib.BSS.synthesis_bssTraceCompOp`, `Cslib.BSS.synthesis_bssTraceStep_div_guard`,
  `Cslib.BSS.hasCircuit_symRat_of_synthesis_traceStateSet`: simultaneous `5`-gate-per-step circuit
  synthesis engine along symbolic traces.

## References

* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b] (division elimination)
-/

public section

namespace Cslib.BSS

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Finset

universe u

/-! ### Shared symbolic rational fractions -/

/-- A formal polynomial fraction `num / den` in `MvPolynomial σ K`. -/
structure SymRat (K : Type u) (σ : Type*) [CommSemiring K] where
  /-- Numerator polynomial. -/
  num : MvPolynomial σ K
  /-- Denominator polynomial. -/
  den : MvPolynomial σ K

/-- Symbolic fraction of a scoped operand given the tuple of previously computed symbolic
fractions. -/
@[expose] noncomputable def AlgArg.symRat {K : Type u} [CommSemiring K] {σ : Type*} {k : ℕ}
    (vals : Fin k → SymRat K σ) : AlgArg K σ k → SymRat K σ
  | .input i => ⟨X i, 1⟩
  | .const c => ⟨C c, 1⟩
  | .val j => vals j

/-- Symbolic fraction of an input operand is `X i / 1`. -/
@[simp, scoped grind =]
theorem AlgArg.symRat_input {K : Type u} [CommSemiring K] {σ : Type*} {k : ℕ}
    (vals : Fin k → SymRat K σ) (i : σ) :
    (AlgArg.input i : AlgArg K σ k).symRat vals = ⟨X i, 1⟩ := rfl

/-- Symbolic fraction of a constant operand is `C c / 1`. -/
@[simp, scoped grind =]
theorem AlgArg.symRat_const {K : Type u} [CommSemiring K] {σ : Type*} {k : ℕ}
    (vals : Fin k → SymRat K σ) (c : K) :
    (AlgArg.const c : AlgArg K σ k).symRat vals = ⟨C c, 1⟩ := rfl

/-- Symbolic fraction of a computed-value operand is `vals j`. -/
@[simp, scoped grind =]
theorem AlgArg.symRat_val {K : Type u} [CommSemiring K] {σ : Type*} {k : ℕ}
    (vals : Fin k → SymRat K σ) (j : Fin k) :
    (AlgArg.val j : AlgArg K σ k).symRat vals = vals j := rfl

/-- Symbolic fraction operation on two formal fractions. -/
@[expose] noncomputable def AlgOp.symRat {K : Type u} [CommRing K] {σ : Type*} :
    AlgOp → SymRat K σ → SymRat K σ → SymRat K σ
  | .add, fa, fb => ⟨fa.num * fb.den + fb.num * fa.den, fa.den * fb.den⟩
  | .sub, fa, fb => ⟨fa.num * fb.den - fb.num * fa.den, fa.den * fb.den⟩
  | .mul, fa, fb => ⟨fa.num * fb.num, fa.den * fb.den⟩
  | .div, fa, fb => ⟨fa.num * fb.den, fa.den * fb.num⟩

/-- Append the symbolic fraction computed by `op` on operands `a, b` to `vals`. -/
noncomputable abbrev SymRat.appendOpStep {K : Type u} [CommRing K] {σ : Type*} {k : ℕ}
    (vals : Fin k → SymRat K σ) (op : AlgOp) (a b : AlgArg K σ k) : Fin (k + 1) → SymRat K σ :=
  Fin.snoc vals (op.symRat (a.symRat vals) (b.symRat vals))

/-- Predicate stating that concrete values `cvals` match symbolic fractions `svals` at `x` with
every denominator nonzero at `x`. -/
@[expose] def RatValsMatch {K : Type u} [Field K] {σ : Type*} {k : ℕ}
    (x : σ → K) (svals : Fin k → SymRat K σ) (cvals : Fin k → K) : Prop :=
  ∀ j : Fin k, eval x (svals j).den ≠ 0 ∧ cvals j = eval x (svals j).num / eval x (svals j).den

/-- Empty symbolic and concrete value tuples match vacuously. -/
theorem ratValsMatch_nil {K : Type u} [Field K] {σ : Type*} (x : σ → K) :
    RatValsMatch x Fin.elim0 Fin.elim0 :=
  fun j => j.elim0

/-- Evaluating any scoped operand under matching symbolic/concrete environments yields a nonzero
denominator and exact fraction value. -/
theorem eval_algArg_of_ratValsMatch {K : Type u} [Field K] {σ : Type*} {k : ℕ}
    {x : σ → K} {svals : Fin k → SymRat K σ} {cvals : Fin k → K}
    (hm : RatValsMatch x svals cvals) (a : AlgArg K σ k) :
    eval x (a.symRat svals).den ≠ 0 ∧
      a.eval x cvals = eval x (a.symRat svals).num / eval x (a.symRat svals).den := by
  cases a with
  | input i => simp
  | const c => simp
  | val j => exact hm j

/-- Extending matching symbolic and concrete value tuples by a matching element preserves
`RatValsMatch`. -/
theorem ratValsMatch_append {K : Type u} [Field K] {σ : Type*} {k : ℕ}
    {x : σ → K} {svals : Fin k → SymRat K σ} {cvals : Fin k → K}
    (hm : RatValsMatch x svals cvals) {fr : SymRat K σ} {r : K}
    (hden : eval x fr.den ≠ 0) (hr : r = eval x fr.num / eval x fr.den) :
    RatValsMatch x (Fin.snoc svals fr) (Fin.snoc cvals r) :=
  Fin.lastCases (by simpa using ⟨hden, hr⟩) (fun j => by simpa using hm j)

/-- Shared step soundness for `add`, `sub`, `mul` on `RatValsMatch`. -/
theorem ratValsMatch_step_nondiv {K : Type u} [Field K] {σ : Type*} {k : ℕ}
    {x : σ → K} {svals : Fin k → SymRat K σ} {cvals : Fin k → K}
    (hm : RatValsMatch x svals cvals) (op : AlgOp) (hop : op ≠ .div) (a b : AlgArg K σ k) :
    let fa := a.symRat svals
    let fb := b.symRat svals
    let fr := op.symRat fa fb
    let v : K := match op with
      | .add => a.eval x cvals + b.eval x cvals
      | .sub => a.eval x cvals - b.eval x cvals
      | .mul => a.eval x cvals * b.eval x cvals
      | .div => 0
    RatValsMatch x (Fin.snoc svals fr) (Fin.snoc cvals v) := by
  obtain ⟨hda, ha⟩ := eval_algArg_of_ratValsMatch hm a
  obtain ⟨hdb, hb⟩ := eval_algArg_of_ratValsMatch hm b
  have hden : eval x ((a.symRat svals).den * (b.symRat svals).den) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hda hdb
  cases op with
  | add | sub | mul =>
    refine ratValsMatch_append hm hden ?_
    dsimp only [AlgOp.symRat]
    rw [ha, hb]
    simp only [map_add, map_sub, map_mul]
    field_simp [hda, hdb]
  | div => exact absurd rfl hop

/-- Shared step soundness for `div` on `RatValsMatch` when the divisor numerator is nonzero at `x`.
-/
theorem ratValsMatch_step_div {K : Type u} [Field K] {σ : Type*} {k : ℕ}
    {x : σ → K} {svals : Fin k → SymRat K σ} {cvals : Fin k → K}
    (hm : RatValsMatch x svals cvals) (a b : AlgArg K σ k)
    (hbnum : eval x (b.symRat svals).num ≠ 0) :
    b.eval x cvals ≠ 0 ∧
      RatValsMatch x (Fin.snoc svals (AlgOp.div.symRat (a.symRat svals) (b.symRat svals)))
        (Fin.snoc cvals (a.eval x cvals / b.eval x cvals)) := by
  obtain ⟨hda, ha⟩ := eval_algArg_of_ratValsMatch hm a
  obtain ⟨hdb, hb⟩ := eval_algArg_of_ratValsMatch hm b
  refine ⟨by rw [hb]; exact div_ne_zero hbnum hdb,
    ratValsMatch_append hm (by rw [AlgOp.symRat, map_mul]; exact mul_ne_zero hda hbnum) ?_⟩
  dsimp only [AlgOp.symRat]
  rw [ha, hb, map_mul, map_mul]
  field_simp [hda, hdb, hbnum]

/-- Denominator non-membership in a prime-like predicate `P` (where `¬ P 1`) for `a.symRat vals`. -/
theorem algArg_symRat_den_not_P {K : Type u} [CommSemiring K] {σ : Type*} {k : ℕ}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1)
    {vals : Fin k → SymRat K σ} (hvals : ∀ j, ¬ P (vals j).den) (a : AlgArg K σ k) :
    ¬ P (a.symRat vals).den := by
  cases a with
  | input _ | const _ => exact hP1
  | val j => exact hvals j

/-- Shared non-division step invariant for `¬ P (vals j).den` across `traceMod` and
`lexTraceMod`. -/
theorem symRat_nondiv_den_not_P {K : Type u} [CommRing K] {σ : Type*} {k : ℕ}
    {P : MvPolynomial σ K → Prop} (hP1 : ¬ P 1) (hPmul : ∀ p q, P (p * q) → P p ∨ P q)
    {vals : Fin k → SymRat K σ} (hvals : ∀ j, ¬ P (vals j).den)
    (op : AlgOp) (hop : op ≠ .div) (a b : AlgArg K σ k) :
    ∀ j, ¬ P (SymRat.appendOpStep vals op a b j).den :=
  Fin.lastCases (by
    simp only [SymRat.appendOpStep, Fin.snoc_last]
    cases op with
    | add | sub | mul =>
      intro h
      exact (hPmul _ _ h).elim (algArg_symRat_den_not_P hP1 hvals a)
        (algArg_symRat_den_not_P hP1 hvals b)
    | div => exact absurd rfl hop)
    (fun j => by simpa [SymRat.appendOpStep] using hvals j)

/-- Shared division step invariant for `¬ P (vals j).den` across `traceMod` and `lexTraceMod`. -/
theorem symRat_div_den_not_P {K : Type u} [CommRing K] {σ : Type*} {k : ℕ}
    {P : MvPolynomial σ K → Prop} (hPmul : ∀ p q, P (p * q) → P p ∨ P q)
    {vals : Fin k → SymRat K σ} (hvals : ∀ j, ¬ P (vals j).den)
    (a b : AlgArg K σ k) (hb : ¬ P (b.symRat vals).num) :
    ∀ j, ¬ P (SymRat.appendOpStep vals .div a b j).den :=
  Fin.lastCases (by
    simp only [SymRat.appendOpStep, Fin.snoc_last, AlgOp.symRat]
    cases a with
    | input _ | const _ => simpa only [AlgArg.symRat, one_mul] using hb
    | val i => exact fun h => (hPmul _ _ h).elim (hvals i) hb)
    (fun j => by simpa [SymRat.appendOpStep] using hvals j)

/-! ### Shared division-free degree bounds -/

/-- Shared division-free operand degree bound (reused by `AlgTree` and `OrderedTree`). -/
theorem divFree_symRat_arg {K : Type u} [CommSemiring K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ}
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d) (a : AlgArg K σ m) :
    (a.symRat vals).den = 1 ∧ (a.symRat vals).num.totalDegree ≤ 2 ^ d := by
  cases a with
  | input i =>
    exact ⟨rfl, (MvPolynomial.totalDegree_X_le i).trans (Nat.one_le_pow d 2 (by decide))⟩
  | const _ => exact ⟨rfl, by simp⟩
  | val j => exact hvals j

/-- Shared division-free step degree preservation for `.add` and `.sub`. -/
theorem divFree_symRat_step_add_sub {K : Type u} [CommRing K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ}
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d)
    (op : AlgOp) (hop : op = .add ∨ op = .sub) (a b : AlgArg K σ m) :
    ∀ j, (SymRat.appendOpStep vals op a b j).den = 1 ∧
      (SymRat.appendOpStep vals op a b j).num.totalDegree ≤ 2 ^ d :=
  Fin.lastCases (by
    simp only [SymRat.appendOpStep, Fin.snoc_last]
    have ha := divFree_symRat_arg hvals a
    have hb := divFree_symRat_arg hvals b
    rcases hop with rfl | rfl <;> rw [AlgOp.symRat, ha.1, hb.1, mul_one, mul_one]
    · exact ⟨one_mul 1, (totalDegree_add _ _).trans (max_le ha.2 hb.2)⟩
    · exact ⟨one_mul 1, (totalDegree_sub _ _).trans (max_le ha.2 hb.2)⟩)
    (fun j => by simpa [SymRat.appendOpStep] using hvals j)

/-- Shared division-free step degree bound for `.mul` (doubling the exponent `d ↦ d + 1`). -/
theorem divFree_symRat_step_mul {K : Type u} [CommRing K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ}
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d)
    (a b : AlgArg K σ m) :
    ∀ j, (SymRat.appendOpStep vals .mul a b j).den = 1 ∧
      (SymRat.appendOpStep vals .mul a b j).num.totalDegree ≤ 2 ^ (d + 1) := by
  have hle : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
  refine Fin.lastCases ?_ (fun j => ?_)
  · simp only [SymRat.appendOpStep, Fin.snoc_last]
    have ha := divFree_symRat_arg hvals a
    have hb := divFree_symRat_arg hvals b
    rw [AlgOp.symRat, ha.1, hb.1, mul_one, pow_succ, mul_two]
    exact ⟨rfl, (totalDegree_mul _ _).trans (Nat.add_le_add ha.2 hb.2)⟩
  · simp only [SymRat.appendOpStep, Fin.snoc_castSucc]
    exact ⟨(hvals j).1, (hvals j).2.trans hle⟩

/-- Single non-division `.comp` step for division-free total-degree invariants on `vals` and `Es`:
preserves denominator `1` and advances the exponent `d` by `1` iff `op = .mul`. -/
theorem divFree_symRat_step_op {K : Type u} [CommRing K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ} {Es : List (MvPolynomial σ K)}
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d)
    (hEs : ∀ E ∈ Es, E.totalDegree ≤ 2 ^ d)
    {op : AlgOp} (hndiv : op ≠ .div) (a b : AlgArg K σ m) :
    (∀ j, (SymRat.appendOpStep vals op a b j).den = 1 ∧
      (SymRat.appendOpStep vals op a b j).num.totalDegree ≤ 2 ^ (if op = .mul then d + 1 else d)) ∧
    (∀ E ∈ Es, E.totalDegree ≤ 2 ^ (if op = .mul then d + 1 else d)) := by
  cases op with
  | add => exact ⟨divFree_symRat_step_add_sub hvals .add (Or.inl rfl) a b, hEs⟩
  | sub => exact ⟨divFree_symRat_step_add_sub hvals .sub (Or.inr rfl) a b, hEs⟩
  | mul =>
    have hle : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
    exact ⟨divFree_symRat_step_mul hvals a b, fun E hE => (hEs E hE).trans hle⟩
  | div => exact absurd rfl hndiv

/-- Shared `.comp` induction step for division-free total-degree bounds across equality- and
order-branching traces. -/
theorem AlgTree.divFree_comp_degree_bound {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*}
    {β : Type} {m d : ℕ} {op : AlgOp} {a b : AlgArg K σ m} {next : AlgTree K σ α β (m + 1)}
    {vals : Fin m → SymRat K σ} {Es : List (MvPolynomial σ K)} {E : MvPolynomial σ K}
    (hndiv : op ≠ .div)
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d)
    (hEs : ∀ E' ∈ Es, E'.totalDegree ≤ 2 ^ d)
    (hrec : (∀ j, (SymRat.appendOpStep vals op a b j).den = 1 ∧
        (SymRat.appendOpStep vals op a b j).num.totalDegree ≤
          2 ^ (if op = .mul then d + 1 else d)) →
      (∀ E' ∈ Es, E'.totalDegree ≤ 2 ^ (if op = .mul then d + 1 else d)) →
      E.totalDegree ≤ 2 ^ ((if op = .mul then d + 1 else d) + next.mulDepth)) :
    E.totalDegree ≤ 2 ^ (d + (AlgTree.comp op a b next).mulDepth) := by
  obtain ⟨hv', hEs'⟩ := divFree_symRat_step_op hvals hEs hndiv a b
  have hpow : (if op = .mul then d + 1 else d) + next.mulDepth =
      d + (AlgTree.comp op a b next).mulDepth := by
    cases op with
    | add | sub => simp
    | mul =>
      simp only [↓reduceIte, AlgTree.mulDepth_comp_mul]
      omega
    | div => exact absurd rfl hndiv
  rw [← hpow]
  exact hrec hv' hEs'

/-- Shared `.branch` degree monotonicity helper for division-free symbolic traces: lifts a
`2 ^ (d + child.mulDepth)` bound from either branch child to the parent `.branch` node. -/
theorem AlgTree.divFree_branch_le {K : Type u} [CommRing K] {σ : Type*} {α : ℕ → Type*} {β : Type}
    {m d : ℕ} {kind : β} {v : AlgArg K σ m} {yes no : AlgTree K σ α β m} {E : MvPolynomial σ K}
    (h : E.totalDegree ≤ 2 ^ (d + yes.mulDepth) ∨ E.totalDegree ≤ 2 ^ (d + no.mulDepth)) :
    E.totalDegree ≤ 2 ^ (d + (AlgTree.branch kind v yes no).mulDepth) :=
  h.elim (fun hE => hE.trans (Nat.pow_le_pow_right (by decide) (by grind)))
    (fun hE => hE.trans (Nat.pow_le_pow_right (by decide) (by grind)))

/-- Appending the symbolic numerator of an argument preserves a `2 ^ d` total-degree invariant. -/
theorem AlgTree.divFree_zeroTests_cons {K : Type u} [CommRing K] {σ : Type*} {m d : ℕ}
    {vals : Fin m → SymRat K σ} {Es : List (MvPolynomial σ K)}
    (hvals : ∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d)
    (hEs : ∀ E' ∈ Es, E'.totalDegree ≤ 2 ^ d) (v : AlgArg K σ m) :
    ∀ E' ∈ (v.symRat vals).num :: Es, E'.totalDegree ≤ 2 ^ d :=
  fun E' hE' => (List.mem_cons.mp hE').elim (· ▸ (divFree_symRat_arg hvals v).2) (hEs E')

/-! ### Reusable simultaneous `Synthesis` engine along symbolic traces -/

section RatSynthesis

variable {K : Type u} [CommRing K]

/-- Lift a polynomial `p : MvPolynomial (Fin n) K` to its `aeval` function. -/
@[expose] noncomputable def bssEvalFn {n : ℕ} (p : MvPolynomial (Fin n) K) :
    (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K :=
  fun y => aeval y p

/-- `bssEvalFn` on variable `X i` is coordinate projection. -/
theorem bssEvalFn_X {n : ℕ} (i : Fin n) :
    bssEvalFn (X i : MvPolynomial (Fin n) K) = fun y => y i :=
  funext fun y => aeval_X y i

/-- `bssEvalFn` on scalar `C c` is the constant function `C c`. -/
theorem bssEvalFn_C {n : ℕ} (c : K) :
    bssEvalFn (C c : MvPolynomial (Fin n) K) = fun _ => C c :=
  funext fun y => aeval_C y c

/-- `bssEvalFn` distributes over addition. -/
theorem bssEvalFn_add {n : ℕ} (p q : MvPolynomial (Fin n) K) :
    bssEvalFn (p + q) = fun y => bssEvalFn p y + bssEvalFn q y :=
  funext fun y => map_add (aeval y) p q

/-- `bssEvalFn` distributes over multiplication. -/
theorem bssEvalFn_mul {n : ℕ} (p q : MvPolynomial (Fin n) K) :
    bssEvalFn (p * q) = fun y => bssEvalFn p y * bssEvalFn q y :=
  funext fun y => map_mul (aeval y) p q

/-- `bssEvalFn` expands subtraction using `C (-1)`. -/
theorem bssEvalFn_sub {n : ℕ} (p q : MvPolynomial (Fin n) K) :
    bssEvalFn (p - q) = fun y => bssEvalFn p y + C (-1 : K) * bssEvalFn q y := by
  funext y
  simp only [bssEvalFn, map_sub, map_neg, map_one]
  ring

/-- Available polynomial functions from inputs, `{1, -1, B}`, all numerators/denominators of
`vals`, and all zero-test polynomials `Es`, renamed along `e : σ ≃ Fin n`. Shared across
`AlgTree` and `OrderedTree`. -/
@[expose] noncomputable def bssTraceStateSet {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K) :=
  inputs n ∪
    {bssEvalFn (C (1 : K)), bssEvalFn (C (-1 : K)), bssEvalFn (rename e B)} ∪
    {g | ∃ j : Fin m, g = bssEvalFn (rename e (vals j).num) ∨
      g = bssEvalFn (rename e (vals j).den)} ∪
    {g | ∃ E ∈ Es, g = bssEvalFn (rename e E)}

/-- `C 1` lies in every `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_one {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssEvalFn (C (1 : K)) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inl (Or.inr (Set.mem_insert _ _)))

/-- `C (-1)` lies in every `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_neg_one {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssEvalFn (C (-1 : K)) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inl (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))

/-- The guard polynomial `B` lies in `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_B {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K)) :
    bssEvalFn (rename e B) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inl (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))

/-- Every numerator `(vals j).num` lies in `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_num {σ : Type*} {n m : ℕ} {e : σ ≃ Fin n}
    {vals : Fin m → SymRat K σ} {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    (j : Fin m) :
    bssEvalFn (rename e (vals j).num) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inr ⟨j, Or.inl rfl⟩)

/-- Every denominator `(vals j).den` lies in `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_den {σ : Type*} {n m : ℕ} {e : σ ≃ Fin n}
    {vals : Fin m → SymRat K σ} {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    (j : Fin m) :
    bssEvalFn (rename e (vals j).den) ∈ bssTraceStateSet e vals B Es :=
  Or.inl (Or.inr ⟨j, Or.inr rfl⟩)

/-- Every zero-test polynomial `E ∈ Es` lies in `bssTraceStateSet`. -/
theorem mem_bssTraceStateSet_zeroTest {σ : Type*} {n m : ℕ} {e : σ ≃ Fin n}
    {vals : Fin m → SymRat K σ} {B : MvPolynomial σ K} {Es : List (MvPolynomial σ K)}
    {E : MvPolynomial σ K} (hE : E ∈ Es) :
    bssEvalFn (rename e E) ∈ bssTraceStateSet e vals B Es :=
  Or.inr ⟨E, hE, rfl⟩

/-- Synthesize the initial trace state `{1, -1}` from `inputs n` in `2` gates. -/
theorem synthesis_initial_bssTraceStateSet {σ : Type*} {n : ℕ} (e : σ ≃ Fin n) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) (inputs n)
      (bssTraceStateSet e (Fin.elim0 : Fin 0 → SymRat K σ) 1 []) 2 := by
  have hconst (c : K) : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (inputs n) {bssEvalFn (C c)} 1 := by
    rw [bssEvalFn_C]
    exact Synthesis.arith_const (constant := C) c
  refine ((Synthesis.of_subset Set.Subset.rfl).union ((hconst 1).union (hconst (-1)))).mono
    Set.Subset.rfl ?_ (by omega)
  rintro g (((h | (rfl | rfl | rfl)) | ⟨j, _⟩) | ⟨_, h, _⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (by simp))
  · exact j.elim0
  · exact absurd h List.not_mem_nil

private theorem synthesis_bssMul {n : ℕ}
    {S : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {p q : MvPolynomial (Fin n) K} (hp : bssEvalFn p ∈ S) (hq : bssEvalFn q ∈ S) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (p * q)} 1 := by
  rw [bssEvalFn_mul]
  exact Synthesis.arith_mul hp hq

private theorem synthesis_bssAdd {n : ℕ}
    {S : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {p q : MvPolynomial (Fin n) K} (hp : bssEvalFn p ∈ S) (hq : bssEvalFn q ∈ S) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (p + q)} 1 := by
  rw [bssEvalFn_add]
  exact Synthesis.arith_add hp hq

private theorem synthesis_bssSub {n : ℕ}
    {S : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {p q : MvPolynomial (Fin n) K}
    (hm1 : bssEvalFn (C (-1 : K)) ∈ S) (hp : bssEvalFn p ∈ S) (hq : bssEvalFn q ∈ S) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (p - q)} 2 := by
  have hneg := synthesis_bssMul hm1 hq
  have hadd := synthesis_bssAdd (S := S ∪ {bssEvalFn (C (-1 : K) * q)})
    (Set.mem_union_left _ hp) (Set.mem_union_right _ rfl)
  refine (hneg.trans hadd).mono Set.Subset.rfl ?_ (by omega)
  rintro _ rfl
  simp only [Set.mem_singleton_iff]
  rw [bssEvalFn_sub, bssEvalFn_add, bssEvalFn_mul, bssEvalFn_C]

private theorem synthesis_bssTraceArg {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a : AlgArg K σ m) :
    (bssEvalFn (rename e (a.symRat vals).num) ∈ bssTraceStateSet e vals B Es ∧
      bssEvalFn (rename e (a.symRat vals).den) ∈ bssTraceStateSet e vals B Es) ∨
    ((a.symRat vals).den = 1 ∧
      Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
        (bssTraceStateSet e vals B Es) {bssEvalFn (rename e (a.symRat vals).num)} 1) := by
  cases a with
  | input i =>
    refine Or.inl ⟨?_, ?_⟩
    · simp only [AlgArg.symRat_input, rename_X, bssEvalFn_X]
      exact Or.inl (Or.inl (Or.inl ⟨e i, rfl⟩))
    · rw [AlgArg.symRat_input, map_one, ← C_1]
      exact mem_bssTraceStateSet_one e vals B Es
  | const c =>
    exact Or.inr ⟨rfl, by
      simpa only [AlgArg.symRat_const, rename_C, bssEvalFn_C] using
        Synthesis.arith_const (constant := C) (n := n) c⟩
  | val j => exact Or.inl ⟨mem_bssTraceStateSet_num j, mem_bssTraceStateSet_den j⟩

/-- Synthesize both the numerator and denominator of any scoped operand `a` in at most `1` gate. -/
theorem synthesis_bssTraceArg_le_one {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a : AlgArg K σ m) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      {bssEvalFn (rename e (a.symRat vals).num), bssEvalFn (rename e (a.symRat vals).den)} 1 := by
  rcases synthesis_bssTraceArg e vals B Es a with ⟨hn, hd⟩ | ⟨hd1, hsyn⟩
  · exact (Synthesis.of_subset (by rintro g (rfl | rfl) <;> assumption)).mono
      Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 1)
  · have hdmem : bssEvalFn (rename e (a.symRat vals).den) ∈ bssTraceStateSet e vals B Es := by
      rw [hd1, map_one, ← C_1]
      exact mem_bssTraceStateSet_one e vals B Es
    exact (hsyn.union (Synthesis.of_mem hdmem)).mono Set.Subset.rfl
      (by rintro g (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]) (by omega)

private theorem synthesis_extend_stateSet {σ : Type*} {n m m' c c' : ℕ} (e : σ ≃ Fin n)
    {vals : Fin m → SymRat K σ} {vals' : Fin m' → SymRat K σ} {B B' : MvPolynomial σ K}
    {Es Es' : List (MvPolynomial σ K)}
    {T : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    (hT : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) T c)
    (hB : bssEvalFn (rename e B') ∈ bssTraceStateSet e vals B Es ∪ T)
    (hv : ∀ j, bssEvalFn (rename e (vals' j).num) ∈ bssTraceStateSet e vals B Es ∪ T ∧
      bssEvalFn (rename e (vals' j).den) ∈ bssTraceStateSet e vals B Es ∪ T)
    (hE : ∀ E ∈ Es', bssEvalFn (rename e E) ∈ bssTraceStateSet e vals B Es ∪ T)
    (hc : c ≤ c') :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) (bssTraceStateSet e vals' B' Es') c' := by
  refine ((Synthesis.of_subset Set.Subset.rfl).union hT).mono Set.Subset.rfl ?_ (by omega)
  rintro g (((h | (rfl | rfl | rfl)) | ⟨j, rfl | rfl⟩) | ⟨E, hEm, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (mem_bssTraceStateSet_one e vals B Es)
  · exact Or.inl (mem_bssTraceStateSet_neg_one e vals B Es)
  · exact hB
  · exact (hv j).1
  · exact (hv j).2
  · exact hE E hEm

private theorem bssTraceStateSet_snoc_mem {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (fr : SymRat K σ) (B : MvPolynomial σ K)
    (Es : List (MvPolynomial σ K))
    {T : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    (hn : bssEvalFn (rename e fr.num) ∈ T) (hd : bssEvalFn (rename e fr.den) ∈ T) :
    ∀ j, bssEvalFn (rename e ((Fin.snoc vals fr : Fin (m + 1) → SymRat K σ) j).num) ∈
        bssTraceStateSet e vals B Es ∪ T ∧
      bssEvalFn (rename e ((Fin.snoc vals fr : Fin (m + 1) → SymRat K σ) j).den) ∈
        bssTraceStateSet e vals B Es ∪ T :=
  Fin.lastCases (by simpa only [Fin.snoc_last] using ⟨Or.inr hn, Or.inr hd⟩)
    (fun j => by
      simpa only [Fin.snoc_castSucc] using
        ⟨Or.inl (mem_bssTraceStateSet_num j), Or.inl (mem_bssTraceStateSet_den j)⟩)

private theorem synthesis_bssTraceStep_linear {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a b : AlgArg K σ m)
    (op₁ : MvPolynomial σ K → MvPolynomial σ K → MvPolynomial σ K)
    (op₂ : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K → MvPolynomial (Fin n) K)
    (hop : ∀ p q, rename e (op₁ p q) = op₂ (rename e p) (rename e q))
    (k : ℕ) (hk : k ≤ 2)
    (hcomb : ∀ {S} {p q : MvPolynomial (Fin n) K},
      bssEvalFn (C (-1 : K)) ∈ S → bssEvalFn p ∈ S → bssEvalFn q ∈ S →
      Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
        {bssEvalFn (op₂ p q)} k) :
    let fa := a.symRat vals
    let fb := b.symRat vals
    let fr : SymRat K σ := ⟨op₁ (fa.num * fb.den) (fb.num * fa.den), fa.den * fb.den⟩
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) (bssTraceStateSet e (Fin.snoc vals fr) B Es) 5 := by
  intro fa fb fr
  set S := bssTraceStateSet e vals B Es
  have hm1 : bssEvalFn (C (-1 : K)) ∈ S := mem_bssTraceStateSet_neg_one e vals B Es
  have hcombine {c₁ c₂ cd : ℕ} {p₁ p₂ : MvPolynomial (Fin n) K}
      (h1 : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
        {bssEvalFn p₁} c₁)
      (h2 : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
        {bssEvalFn p₂} c₂)
      (hnum : rename e fr.num = op₂ p₁ p₂)
      (hden : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
        {bssEvalFn (rename e fr.den)} cd)
      (hle : c₁ + c₂ + k + cd ≤ 5) :
      Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
        {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 5 := by
    have hn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
        {bssEvalFn (rename e fr.num)} (c₁ + c₂ + k) :=
      hnum.symm ▸ (h1.union h2).trans (hcomb (Set.mem_union_left _ hm1)
        (Set.mem_union_right _ (Or.inl rfl)) (Set.mem_union_right _ (Or.inr rfl)))
    exact (hn.union hden).mono Set.Subset.rfl (fun _ h => h.imp id id) hle
  have hfr : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S
      {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 5 := by
    have hnum_eq : rename e fr.num =
        op₂ (rename e fa.num * rename e fb.den) (rename e fb.num * rename e fa.den) := by
      simp only [fr, hop, map_mul]
    have hden_eq : rename e fr.den = rename e fa.den * rename e fb.den := by
      simp only [fr, map_mul]
    rcases synthesis_bssTraceArg e vals B Es a with ⟨han, had⟩ | ⟨had1, hasyn⟩ <;>
    rcases synthesis_bssTraceArg e vals B Es b with ⟨hbn, hbd⟩ | ⟨hbd1, hbsyn⟩
    · exact hcombine (synthesis_bssMul han hbd) (synthesis_bssMul hbn had) hnum_eq
        (hden_eq.symm ▸ synthesis_bssMul had hbd) (by omega)
    · exact hcombine (Synthesis.of_mem han)
        (hbsyn.trans (synthesis_bssMul (Set.mem_union_right _ rfl) (Set.mem_union_left _ had)))
        (by rw [hnum_eq, hbd1, map_one, mul_one])
        (by rw [hden_eq, hbd1, map_one, mul_one]; exact Synthesis.of_mem had) (by omega)
    · exact hcombine
        (hasyn.trans (synthesis_bssMul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hbd)))
        (Synthesis.of_mem hbn) (by rw [hnum_eq, had1, map_one, mul_one])
        (by rw [hden_eq, had1, map_one, one_mul]; exact Synthesis.of_mem hbd) (by omega)
    · exact hcombine hasyn hbsyn (by rw [hnum_eq, had1, hbd1, map_one, mul_one, mul_one])
        (by
          rw [hden_eq, had1, hbd1, map_one, mul_one, ← C_1]
          exact Synthesis.of_mem (mem_bssTraceStateSet_one e vals B Es))
        (by omega)
  exact synthesis_extend_stateSet e hfr (Or.inl (mem_bssTraceStateSet_B e vals B Es))
    (bssTraceStateSet_snoc_mem e vals fr B Es (Or.inl rfl) (Or.inr rfl))
    (fun _ hE => Or.inl (mem_bssTraceStateSet_zeroTest hE)) le_rfl

private theorem synthesis_bssTraceStep_mul_aux {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a b : AlgArg K σ m) (isDiv withGuard : Bool) :
    let fa := a.symRat vals
    let fb := b.symRat vals
    let fr := (if isDiv then AlgOp.div else AlgOp.mul).symRat fa fb
    let B' := if withGuard then B * fb.num else B
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) (bssTraceStateSet e (Fin.snoc vals fr) B' Es) 5 := by
  intro fa fb fr B'
  let S' := bssTraceStateSet e vals B Es ∪
    ({bssEvalFn (rename e fa.num), bssEvalFn (rename e fa.den)} ∪
      {bssEvalFn (rename e fb.num), bssEvalFn (rename e fb.den)})
  have hfan : bssEvalFn (rename e fa.num) ∈ S' := Set.mem_union_right _ (Or.inl (Or.inl rfl))
  have hfad : bssEvalFn (rename e fa.den) ∈ S' := Set.mem_union_right _ (Or.inl (Or.inr rfl))
  have hfbn : bssEvalFn (rename e fb.num) ∈ S' := Set.mem_union_right _ (Or.inr (Or.inl rfl))
  have hfbd : bssEvalFn (rename e fb.den) ∈ S' := Set.mem_union_right _ (Or.inr (Or.inr rfl))
  have hmulPair {p₁ q₁ p₂ q₂ : MvPolynomial σ K}
      (hp₁ : bssEvalFn (rename e p₁) ∈ S') (hq₁ : bssEvalFn (rename e q₁) ∈ S')
      (hp₂ : bssEvalFn (rename e p₂) ∈ S') (hq₂ : bssEvalFn (rename e q₂) ∈ S')
      (hnum : fr.num = p₁ * q₁) (hden : fr.den = p₂ * q₂) :
      Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S'
        {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 2 :=
    ((synthesis_bssMul hp₁ hq₁).union (synthesis_bssMul hp₂ hq₂)).mono Set.Subset.rfl
      (by
        rintro g (rfl | rfl)
        · exact Or.inl (by simp [hnum, map_mul])
        · exact Or.inr (by simp [hden, map_mul]))
      le_rfl
  have hpair : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S'
      {bssEvalFn (rename e fr.num), bssEvalFn (rename e fr.den)} 2 := by
    cases isDiv with
    | false => exact hmulPair hfan hfbn hfad hfbd rfl rfl
    | true => exact hmulPair hfan hfbd hfad hfbn rfl rfl
  have hB' : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) S'
      {bssEvalFn (rename e B')} 1 := by
    cases withGuard with
    | false =>
      exact (Synthesis.of_mem (Set.mem_union_left _ (mem_bssTraceStateSet_B e vals B Es))).mono
        Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 1)
    | true =>
      simpa only [B', ↓reduceIte, map_mul] using
        synthesis_bssMul (Set.mem_union_left _ (mem_bssTraceStateSet_B e vals B Es)) hfbn
  have hnew := ((synthesis_bssTraceArg_le_one e vals B Es a).union
    (synthesis_bssTraceArg_le_one e vals B Es b)).trans (hpair.union hB')
  exact synthesis_extend_stateSet e hnew (Or.inr (Or.inr rfl))
    (bssTraceStateSet_snoc_mem e vals fr B Es (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)))
    (fun _ hE => Or.inl (mem_bssTraceStateSet_zeroTest hE)) (by omega)

/-- Synthesize any single `AlgOp` step on `bssTraceStateSet` (leaving `B` and `Es` unchanged) in at
most `5` gates. Reused across `AlgTree` and `OrderedTree`. -/
theorem synthesis_bssTraceStep_op {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (op : AlgOp) (a b : AlgArg K σ m) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e (SymRat.appendOpStep vals op a b) B Es) 5 := by
  cases op with
  | add =>
    exact synthesis_bssTraceStep_linear e vals B Es a b (· + ·) (· + ·)
      (fun p q => map_add (rename e) p q) 1 (by omega) (fun _ hp hq => synthesis_bssAdd hp hq)
  | sub =>
    exact synthesis_bssTraceStep_linear e vals B Es a b (· - ·) (· - ·)
      (fun p q => map_sub (rename e) p q) 2 le_rfl (fun hm1 hp hq => synthesis_bssSub hm1 hp hq)
  | mul => exact synthesis_bssTraceStep_mul_aux e vals B Es a b false false
  | div => exact synthesis_bssTraceStep_mul_aux e vals B Es a b true false

/-- Compose one `AlgOp` step on `bssTraceStateSet` with a downstream synthesis continuation
(reused in `OrderedTree`). -/
theorem synthesis_bssTraceCompOp {σ : Type*} {n m c : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (op : AlgOp) (a b : AlgArg K σ m)
    {T : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    (hnext : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e (SymRat.appendOpStep vals op a b) B Es) T c) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es) T (5 + c) :=
  (synthesis_bssTraceStep_op e vals B Es op a b).trans
    (hnext.mono Set.subset_union_right Set.Subset.rfl le_rfl)

/-- Synthesize one non-vanishing `.div` step together with `B * fb.num` in at most `5` gates. -/
theorem synthesis_bssTraceStep_div_guard {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (a b : AlgArg K σ m) :
    let fa := a.symRat vals
    let fb := b.symRat vals
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e (Fin.snoc vals (AlgOp.div.symRat fa fb)) (B * fb.num) Es) 5 :=
  synthesis_bssTraceStep_mul_aux e vals B Es a b true true

/-- Record a tested numerator `(v.symRat vals).num` into `Es` in at most `1` gate. -/
theorem synthesis_bssTraceStep_cons_Es {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (v : AlgArg K σ m) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e vals B ((v.symRat vals).num :: Es)) 1 :=
  synthesis_extend_stateSet e
    ((synthesis_bssTraceArg_le_one e vals B Es v).mono Set.Subset.rfl
      (Set.singleton_subset_iff.mpr (Or.inl rfl)) le_rfl)
    (Or.inl (mem_bssTraceStateSet_B e vals B Es))
    (fun j => ⟨Or.inl (mem_bssTraceStateSet_num j), Or.inl (mem_bssTraceStateSet_den j)⟩)
    (fun _ hE => (List.mem_cons.mp hE).elim (fun h => Or.inr (h ▸ rfl))
      (fun h => Or.inl (mem_bssTraceStateSet_zeroTest h)))
    le_rfl

/-- Multiply a tested numerator `(v.symRat vals).num` into the guard `B` in at most `2` gates. -/
theorem synthesis_bssTraceStep_update_B {σ : Type*} {n m : ℕ} (e : σ ≃ Fin n)
    (vals : Fin m → SymRat K σ) (B : MvPolynomial σ K) (Es : List (MvPolynomial σ K))
    (v : AlgArg K σ m) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es)
      (bssTraceStateSet e vals (B * (v.symRat vals).num) Es) 2 := by
  have hmul : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (bssTraceStateSet e vals B Es ∪
        {bssEvalFn (rename e (v.symRat vals).num), bssEvalFn (rename e (v.symRat vals).den)})
      {bssEvalFn (rename e (B * (v.symRat vals).num))} 1 := by
    simp only [map_mul]
    exact synthesis_bssMul (Set.mem_union_left _ (mem_bssTraceStateSet_B e vals B Es))
      (Set.mem_union_right _ (Or.inl rfl))
  exact synthesis_extend_stateSet e ((synthesis_bssTraceArg_le_one e vals B Es v).trans hmul)
    (Or.inr rfl)
    (fun j => ⟨Or.inl (mem_bssTraceStateSet_num j), Or.inl (mem_bssTraceStateSet_den j)⟩)
    (fun _ hE => Or.inl (mem_bssTraceStateSet_zeroTest hE)) (by omega)

/-- Convert a `Synthesis` of `{bssEvalFn P}` from `inputs n` directly into `HasCircuit P cost`. -/
theorem hasCircuit_of_synthesis_bssEvalFn {n : ℕ} {P : MvPolynomial (Fin n) K} {cost : ℕ}
    (hsyn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (inputs n) {bssEvalFn P} cost) :
    HasCircuit P cost := by
  obtain ⟨c, hc, hsize⟩ := hsyn.exists_circuit_polynomial
  exact ⟨c, by simpa only [bssEvalFn, aeval_X_left_apply] using hc, hsize⟩

/-- Extract `HasCircuit` bounds for numerator and denominator of `a.symRat vals` given a synthesis
of `bssTraceStateSet (Equiv.refl (Fin n)) vals B Es` in `cost` gates. -/
theorem hasCircuit_symRat_of_synthesis_traceStateSet {n m : ℕ}
    {vals : Fin m → SymRat K (Fin n)} {B : MvPolynomial (Fin n) K}
    {Es : List (MvPolynomial (Fin n) K)} {cost : ℕ}
    (hsyn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) (inputs n)
      (bssTraceStateSet (Equiv.refl (Fin n)) vals B Es) cost)
    (a : AlgArg K (Fin n) m) :
    HasCircuit (a.symRat vals).num (cost + 1) ∧ HasCircuit (a.symRat vals).den (cost + 1) := by
  have hfull := hsyn.trans ((synthesis_bssTraceArg_le_one (Equiv.refl (Fin n)) vals B Es a).mono
    Set.subset_union_right Set.Subset.rfl le_rfl)
  have hextract {p : MvPolynomial (Fin n) K}
      (hp : bssEvalFn (rename (Equiv.refl (Fin n)) p) ∈
        ({bssEvalFn (rename (Equiv.refl (Fin n)) (a.symRat vals).num),
          bssEvalFn (rename (Equiv.refl (Fin n)) (a.symRat vals).den)} : Set _)) :
      HasCircuit p (cost + 1) :=
    hasCircuit_of_synthesis_bssEvalFn
      (by simpa only [Equiv.coe_refl, MvPolynomial.rename_id, AlgHom.id_apply] using
        hfull.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hp) le_rfl)
  exact ⟨hextract (Or.inl rfl), hextract (Or.inr rfl)⟩

/-- Extract a `HasCircuit` bound for any `E ∈ Es` from a synthesis of
`bssTraceStateSet (Equiv.refl (Fin n)) vals B Es`. -/
theorem hasCircuit_zeroTest_of_synthesis_traceStateSet {n m : ℕ}
    {vals : Fin m → SymRat K (Fin n)} {B : MvPolynomial (Fin n) K}
    {Es : List (MvPolynomial (Fin n) K)} {cost : ℕ}
    (hsyn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) (inputs n)
      (bssTraceStateSet (Equiv.refl (Fin n)) vals B Es) cost)
    {E : MvPolynomial (Fin n) K} (hE : E ∈ Es) :
    HasCircuit E cost :=
  hasCircuit_of_synthesis_bssEvalFn
    (by
      simpa only [Equiv.coe_refl, MvPolynomial.rename_id, AlgHom.id_apply] using
        (hsyn.mono Set.Subset.rfl
          (Set.singleton_subset_iff.mpr (mem_bssTraceStateSet_zeroTest hE)) le_rfl))

end RatSynthesis

end Cslib.BSS
