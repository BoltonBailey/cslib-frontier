/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Logics.FirstOrder.Ordered.TransitiveClosure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.ReachabilityClosure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.TruthTableClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Foundations.Relation.Transport
import CslibFrontier.Logics.FirstOrder.Encoding.LogSpace
import CslibFrontier.Tactic.LogSpace

/-!
# FO(TC) model checking in nondeterministic logarithmic space

For each fixed sentence of FO(TC) over a finite relational vocabulary expanded by the canonical
numeric symbols, the encoded query language belongs to the native class `NL`
(`Cslib.Logic.FO.Ordered.TCDefinable.encodedLanguage_mem_NL`), and in particular so does the
positive fragment (`Cslib.Logic.FO.Ordered.PosTCDefinable.encodedLanguage_mem_NL`). The input uses
`encStructure`, as for ordered first-order model checking in `L`; malformed table shapes and
cardinalities below two are rejected.

Rather than compiling formulas to nondeterministic counter programs and re-implementing inductive
counting, membership in `NL` is proved by structural induction on the formula over inputs paired
with a unary-encoded free-variable environment `(a, env) : EncodedStructure × List ℕ`:

* Atomic formulas (equality, order, `BIT`, and input relation tables) and input-shape checking are
  decided in `L ⊆ NL` by logspace arithmetic and list lookup.
* Negation, conjunction, and implication use closure of `NL` under complement (`NL = coNL`,
  `Cslib.Complexity.compl_mem_NL`), intersection (`inter_mem_NL`), and union (`union_mem_NL`).
* Existential and universal quantification reduce via logspace disjunctive and conjunctive
  truth-table reductions (`LogSpaceDTTReducible.mem_NL` and `LogSpaceCTTReducible.mem_NL`).
* Width-`k` transitive closure reduces to `Cslib.Complexity.reflTransGen_mem_NL` on the polynomial
  tuple domain `Fin (n ^ k)`, decoding and encoding base-`n` tuple indices in logarithmic space.

The converse inclusion `NL ⊆ FO(positive TC)`, and with it `FO(TC) = NL`, is in
`Classes.LogSpace.FirstOrder.TransitiveClosure.Converse`.

## Main results

* `Cslib.Logic.FO.Ordered.TCDefinable.encodedLanguage_mem_NL`: `FO(TC) ⊆ NL` on canonically
  ordered structures.
* `Cslib.Logic.FO.Ordered.PosTCDefinable.encodedLanguage_mem_NL`: the positive fragment.

## References

* [N. Immerman, *Languages That Capture Complexity Classes*, Theorem 3.1][Immerman1987]
* [N. Immerman, *Nondeterministic Space is Closed Under Complementation*, Corollary 3][Immerman1988]
* [R. Szelepcsényi, *The Method of Forcing for Nondeterministic Automata*][Szelepcsenyi1987]
-/

public section

open FirstOrder Language Cslib.Complexity Turing.MultiTapeTM
open Cslib.ForMathlib.Relation (reflTransGen_equiv_iff reflTransGen_onFun_iff)

namespace Cslib.Logic.FO.Ordered

/-! ### Logspace helpers on encoded structures and unary environments -/

private abbrev encEnv : (EncodedStructure × List ℕ) ↪ List Bool :=
  encProd encStructure (encList encUnary)

@[local fun_prop]
private theorem computableInLogSpace_listGetD {γ β : Type} {encIn : γ ↪ List Bool}
    {encB : β ↪ List Bool} {l : γ → List β} {i : γ → ℕ} (d : β)
    (hl : ComputableInLogSpace l encIn (encList encB))
    (hi : ComputableInLogSpace i encIn encUnary) :
    ComputableInLogSpace (fun a => (l a).getD (i a) d) encIn encB :=
  ((ComputableInLogSpace.optionGetD d).comp (hl.getElem?' hi)).congr_fun fun _ =>
    (List.getD_eq_getElem?_getD ..).symm

@[local fun_prop]
private theorem computableInLogSpace_bitsGetD {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List Bool} {i : γ → ℕ} (d : Bool)
    (hw : ComputableInLogSpace w encIn encBits)
    (hi : ComputableInLogSpace i encIn encUnary) :
    ComputableInLogSpace (fun a => (w a).getD (i a) d) encIn encBool :=
  ((ComputableInLogSpace.bitsHeadD d).comp (hw.bitsDrop' hi)).congr_fun fun _ => by
    simp only [Function.comp_apply, List.headD_eq_head?, List.head?_drop,
      ← List.getD_eq_getElem?_getD]

@[local fun_prop]
private theorem computableInLogSpace_unaryTestBit {γ : Type} {encIn : γ ↪ List Bool}
    {x i : γ → ℕ} (hx : ComputableInLogSpace x encIn encUnary)
    (hi : ComputableInLogSpace i encIn encUnary) :
    ComputableInLogSpace (fun a => (x a).testBit (i a)) encIn encBool :=
  ((Turing.CounterProgram.Unary.computableInLogSpace_lt
      (F₁ := fun _ _ => 0) (F₂ := fun a b => (a.testBit b).toNat)
      (.const 0) (.bit (.reg 0) (.reg 1)) (fun _ _ => rfl) (fun _ _ => rfl)).comp'
    (ComputableInLogSpace.pair hx hi)).congr_fun fun a => by
      cases (x a).testBit (i a) <;> rfl

private theorem computableInLogSpace_listAll_const {γ β : Type} {encIn : γ ↪ List Bool}
    (l : List β) {f : β → γ → Bool}
    (hf : ∀ b ∈ l, ComputableInLogSpace (f b) encIn encBool) :
    ComputableInLogSpace (fun a => l.all fun b => f b a) encIn encBool := by
  induction l with
  | nil => exact .const true
  | cons b bs ih =>
    simpa only [List.all_cons] using
      ComputableInLogSpace.bool_and (hf b List.mem_cons_self)
        (ih fun b' hb' => hf b' (List.mem_cons_of_mem b hb'))

private theorem wellFormed_mem_L {L : Language} (v : Vocabulary L) :
    {a : EncodedStructure | v.WellFormed a} ∈ Complexity.L encStructure := by
  refine ⟨v.checkShape, ?_, fun a => (v.checkShape_eq_true_iff a).symm⟩
  have hlen : ComputableInLogSpace (fun a : EncodedStructure => a.tables.length)
      encStructure encUnary :=
    ComputableInLogSpace.listLength.comp (encStructure_tables_logSpace .id)
  unfold Vocabulary.checkShape
  refine ComputableInLogSpace.bool_and ?_ ?_
  · exact (show ComputableInLogSpace
        (fun a : EncodedStructure => decide (a.tables.length = v.count)) encStructure encBool
      by logspace).congr_fun fun a => Bool.eq_iff_iff.mpr (by simp)
  · refine computableInLogSpace_listAll_const (List.finRange v.count) fun i _ => ?_
    exact (show ComputableInLogSpace
        (fun a : EncodedStructure => decide ((a.tables.getD i.val []).length = a.card ^ v.arity i))
        encStructure encBool by logspace).congr_fun fun a => Bool.eq_iff_iff.mpr (by simp)

private theorem card_ge_two_mem_NL :
    {p : EncodedStructure × List ℕ | 2 ≤ p.1.card} ∈ NL encEnv :=
  L_subset_NL ⟨fun p => decide (2 ≤ p.1.card), by logspace, fun _ => by simp⟩

/-! ### Terms, tuple indices, and base-`n` digit prepending -/

private def envVal {n : ℕ} (hn : 2 ≤ n) (env : List ℕ) (i : ℕ) : Fin n :=
  ⟨env.getD i 0 % n, Nat.mod_lt _ (by omega)⟩

private theorem envVal_cons_zero {n : ℕ} (hn : 2 ≤ n) {x : ℕ} (hx : x < n) (env : List ℕ) :
    envVal hn (x :: env) 0 = ⟨x, hx⟩ :=
  Fin.ext (by simp [envVal, Nat.mod_eq_of_lt hx])

private theorem sumElim_envVal {n : ℕ} (hn : 2 ≤ n) (env : List ℕ) {α : Type*} {m : ℕ}
    (fv : α ⊕ Fin m → ℕ) :
    Sum.elim (fun x => envVal hn env (fv (.inl x))) (fun i => envVal hn env (fv (.inr i))) =
      fun y => envVal hn env (fv y) := by
  funext y
  cases y <;> rfl

private def evalTerm {L : Language} [L.IsRelational] {α : Type*} (fv : α → ℕ)
    (t : (language L).Term α) (p : EncodedStructure × List ℕ) : ℕ :=
  match t with
  | .var x => p.2.getD (fv x) 0 % p.1.card
  | .func (.inl f) _ => isEmptyElim f
  | .func (.inr .zero) _ => 0
  | .func (.inr .one) _ => 1
  | .func (.inr .max) _ => p.1.card - 1

private theorem evalTerm_eq_realize {L : Language} [L.IsRelational] {α : Type*} (fv : α → ℕ)
    (t : (language L).Term α) {p : EncodedStructure × List ℕ} [Fact (2 ≤ p.1.card)]
    [L.Structure (Fin p.1.card)] :
    evalTerm fv t p = (t.realize fun x => envVal Fact.out p.2 (fv x) : Fin p.1.card).val := by
  cases t with
  | var x => rfl
  | func f _ =>
    rcases f with f | f
    · exact isEmptyElim f
    · cases f <;> rfl

@[local fun_prop]
private theorem computableInLogSpace_evalTerm {L : Language} [L.IsRelational] {α : Type*}
    (fv : α → ℕ) (t : (language L).Term α) :
    ComputableInLogSpace (evalTerm fv t) encEnv encUnary := by
  cases t with
  | var x =>
    change ComputableInLogSpace (fun p : EncodedStructure × List ℕ => p.2.getD (fv x) 0 % p.1.card)
      encEnv encUnary
    logspace
  | func f _ =>
    rcases f with f | f
    · exact isEmptyElim f
    · cases f with
      | zero => exact ComputableInLogSpace.const 0
      | one => exact ComputableInLogSpace.const 1
      | max =>
        change ComputableInLogSpace (fun p : EncodedStructure × List ℕ => p.1.card - 1)
          encEnv encUnary
        logspace

private def evalTupleIndex {L : Language} [L.IsRelational] {α : Type*} (fv : α → ℕ) {k : ℕ}
    (ts : Fin k → (language L).Term α) (p : EncodedStructure × List ℕ) : ℕ :=
  ∑ i : Fin k, evalTerm fv (ts i) p * p.1.card ^ (i : ℕ)

private theorem evalTupleIndex_eq {L : Language} [L.IsRelational] {α : Type*} (fv : α → ℕ) {k : ℕ}
    (ts : Fin k → (language L).Term α) {p : EncodedStructure × List ℕ} [Fact (2 ≤ p.1.card)]
    [L.Structure (Fin p.1.card)] :
    evalTupleIndex fv ts p =
      tupleIndex
        (fun i : Fin k => (ts i).realize fun x => envVal (Fact.out : 2 ≤ p.1.card) p.2 (fv x)) := by
  simp only [evalTupleIndex, tupleIndex_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [evalTerm_eq_realize]

@[local fun_prop]
private theorem computableInLogSpace_evalTupleIndex {L : Language} [L.IsRelational] {α : Type*}
    (fv : α → ℕ) : ∀ {k : ℕ} (ts : Fin k → (language L).Term α),
    ComputableInLogSpace (evalTupleIndex fv ts) encEnv encUnary
  | 0, _ =>
    (ComputableInLogSpace.const 0).congr_fun fun p => by
      simp [evalTupleIndex]
  | k + 1, ts => by
    have ih := computableInLogSpace_evalTupleIndex fv (fun i : Fin k => ts i.castSucc)
    have hlast : ComputableInLogSpace
        (fun p : EncodedStructure × List ℕ => evalTerm fv (ts (Fin.last k)) p * p.1.card ^ k)
        encEnv encUnary := by logspace
    refine (ih.unaryAdd hlast).congr_fun fun p => ?_
    simpa only [evalTupleIndex, Fin.val_castSucc, Fin.val_last] using
      Fin.sum_univ_castSucc fun i : Fin (k + 1) => evalTerm fv (ts i) p * p.1.card ^ (i : ℕ)

private def prependDigits (n : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, env => env
  | k + 1, u, env => (u % n) :: prependDigits n k (u / n) env

private theorem getD_prependDigits_lt (n : ℕ) :
    ∀ {k u j : ℕ} (env : List ℕ), j < k →
      (prependDigits n k u env).getD j 0 = u / n ^ j % n
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, u, 0, env, _ => by simp [prependDigits]
  | k + 1, u, j + 1, env, hj => by
    simp only [prependDigits, List.getD_cons_succ,
      getD_prependDigits_lt n env (Nat.lt_of_succ_lt_succ hj), Nat.div_div_eq_div_mul, pow_succ']

private theorem getD_prependDigits_ge (n : ℕ) :
    ∀ {k u j : ℕ} (env : List ℕ), k ≤ j →
      (prependDigits n k u env).getD j 0 = env.getD (j - k) 0
  | 0, _, j, env, _ => by simp [prependDigits]
  | k + 1, u, j + 1, env, hj => by
    simpa only [prependDigits, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub] using
      getD_prependDigits_ge n env (Nat.le_of_succ_le_succ hj)

@[local fun_prop]
private theorem computableInLogSpace_prependDigits {γ : Type} {encIn : γ ↪ List Bool}
    (k : ℕ) {n u : γ → ℕ} {env : γ → List ℕ}
    (hn : ComputableInLogSpace n encIn encUnary)
    (hu : ComputableInLogSpace u encIn encUnary)
    (henv : ComputableInLogSpace env encIn (encList encUnary)) :
    ComputableInLogSpace (fun a => prependDigits (n a) k (u a) (env a))
      encIn (encList encUnary) := by
  induction k generalizing u with
  | zero => exact henv
  | succ k ih => exact ComputableInLogSpace.listCons (hu.unaryMod hn) (ih (hu.unaryDiv hn))

private theorem envVal_prependDigits {n k : ℕ} (hn : 2 ≤ n) (xs : Fin k → Fin n)
    (env : List ℕ) (i : Fin k) :
    envVal hn (prependDigits n k (tupleIndex xs) env) i = xs i := by
  apply Fin.ext
  simp only [envVal]
  rw [getD_prependDigits_lt n _ i.isLt, Nat.mod_mod, tupleIndex,
    ← finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv xs) i, Equiv.symm_apply_apply]

private theorem envVal_prependPair {n k : ℕ} (hn : 2 ≤ n) (xs ys : Fin k → Fin n)
    {α : Type*} (fv : α → ℕ) (env : List ℕ) :
    (fun y : α ⊕ Fin (2 * k) =>
        envVal hn (prependDigits n k (tupleIndex xs) (prependDigits n k (tupleIndex ys) env))
          (Sum.elim (fun x => fv x + 2 * k) Fin.val y)) =
      Sum.elim (fun x => envVal hn env (fv x)) (TC.pair xs ys) :=
  funext fun
    | .inl x => Fin.ext (by
        simp only [envVal, Sum.elim_inl, getD_prependDigits_ge n _ (show k ≤ fv x + 2 * k by omega),
          getD_prependDigits_ge n _ (show k ≤ fv x + 2 * k - k by omega),
          show fv x + 2 * k - k - k = fv x by omega])
    | .inr i => Fin.addCases (m := k) (n := k)
        (motive := fun j => envVal hn (prependDigits n k (tupleIndex xs)
          (prependDigits n k (tupleIndex ys) env)) j.val = Fin.append xs ys j)
        (fun a => by
          simpa only [Fin.val_castAdd, Fin.append_left] using envVal_prependDigits hn xs _ a)
        (fun b => by
          simpa only [Fin.val_natAdd, Fin.append_right, envVal,
            getD_prependDigits_ge n _ (Nat.le_add_right k b.val), Nat.add_sub_cancel_left] using
            envVal_prependDigits hn ys env b)
        (Fin.cast (Nat.two_mul k) i)

/-! ### Structural induction for first-order and FO(TC) formulas in `NL` -/

private def foSatSet {L : Language} [L.IsRelational] (v : Vocabulary L) {α : Type*} {m : ℕ}
    (φ : (language L).BoundedFormula α m) (fv : α ⊕ Fin m → ℕ) :
    Set (EncodedStructure × List ℕ) :=
  {p | ∃ hn : 2 ≤ p.1.card,
    letI : Fact (2 ≤ p.1.card) := ⟨hn⟩
    letI := v.decode p.1
    φ.Realize (fun x => envVal hn p.2 (fv (.inl x))) (fun i => envVal hn p.2 (fv (.inr i)))}

private theorem foSatSet_of_logSpace {L : Language} [L.IsRelational] (v : Vocabulary L)
    {α : Type*} {m : ℕ} {φ : (language L).BoundedFormula α m} {fv : α ⊕ Fin m → ℕ}
    {b : EncodedStructure × List ℕ → Bool} (hb : ComputableInLogSpace b encEnv encBool)
    (hiff : ∀ (p : EncodedStructure × List ℕ) (_ : Fact (2 ≤ p.1.card)),
      letI := v.decode p.1
      φ.Realize (fun x => envVal (Fact.out : 2 ≤ p.1.card) p.2 (fv (.inl x)))
        (fun i => envVal (Fact.out : 2 ≤ p.1.card) p.2 (fv (.inr i))) ↔ b p = true) :
    foSatSet v φ fv ∈ NL encEnv :=
  L_subset_NL ⟨fun p => decide (2 ≤ p.1.card) && b p, by logspace, fun p => by
    simp only [foSatSet, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hn, h⟩ => ⟨hn, (hiff p ⟨hn⟩).mp h⟩,
      fun ⟨hn, h⟩ => ⟨hn, (hiff p ⟨hn⟩).mpr h⟩⟩⟩

private theorem foSatSet_mem_NL {L : Language} [L.IsRelational] (v : Vocabulary L) {α : Type*} :
    ∀ {m : ℕ} (φ : (language L).BoundedFormula α m) (fv : α ⊕ Fin m → ℕ),
      foSatSet v φ fv ∈ NL encEnv
  | _, .falsum, fv =>
    foSatSet_of_logSpace v (.const false) fun _ _ => by simp [BoundedFormula.Realize]
  | _, .equal t₁ t₂, fv =>
    foSatSet_of_logSpace v (b := fun p => decide (evalTerm fv t₁ p = evalTerm fv t₂ p))
      (by logspace) fun p _ => by
        let _ := v.decode p.1
        rw [BoundedFormula.Realize, sumElim_envVal, decide_eq_true_eq, evalTerm_eq_realize fv t₁,
          evalTerm_eq_realize fv t₂, Fin.ext_iff]
  | _, .rel (.inl r) ts, fv =>
    foSatSet_of_logSpace v
      (b := fun p => (p.1.tables.getD (v.index ⟨_, r⟩) []).getD (evalTupleIndex fv ts p) false)
      (by logspace) fun p _ => by
        let _ := v.decode p.1
        simp only [BoundedFormula.Realize, sumElim_envVal, evalTupleIndex_eq fv ts]
        rfl
  | _, .rel (.inr .le) ts, fv =>
    foSatSet_of_logSpace v (b := fun p => decide (evalTerm fv (ts 0) p ≤ evalTerm fv (ts 1) p))
      (by logspace) fun p _ => by
        let _ := v.decode p.1
        simp only [BoundedFormula.Realize, sumElim_envVal, decide_eq_true_eq,
          evalTerm_eq_realize fv (ts 0), evalTerm_eq_realize fv (ts 1)]
        rfl
  | _, .rel (.inr .bit) ts, fv =>
    foSatSet_of_logSpace v (b := fun p => (evalTerm fv (ts 0) p).testBit (evalTerm fv (ts 1) p))
      (by logspace) fun p _ => by
        let _ := v.decode p.1
        simp only [BoundedFormula.Realize, sumElim_envVal, evalTerm_eq_realize fv (ts 0),
          evalTerm_eq_realize fv (ts 1)]
        rfl
  | _, .imp φ ψ, fv => by
    have heq : foSatSet v (φ.imp ψ) fv =
        {p | 2 ≤ p.1.card} ∩ ((foSatSet v φ fv)ᶜ ∪ foSatSet v ψ fv) := by
      ext p
      simp only [foSatSet, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq,
        BoundedFormula.realize_imp, not_exists]
      exact ⟨fun ⟨hn, h⟩ => ⟨hn, (Classical.em _).elim (fun hφ => .inr ⟨hn, h hφ⟩)
          fun hφ => .inl fun _ => hφ⟩,
        fun ⟨hn, h⟩ => ⟨hn, fun hφ => h.elim (fun hc => absurd hφ (hc hn)) (·.2)⟩⟩
    rw [heq]
    exact inter_mem_NL card_ge_two_mem_NL
      (union_mem_NL (compl_mem_NL (foSatSet_mem_NL v φ fv)) (foSatSet_mem_NL v ψ fv))
  | m, .all φ, fv => by
    let fv' : α ⊕ Fin (m + 1) → ℕ :=
      Sum.elim (fun x => fv (.inl x) + 1) (Fin.lastCases 0 fun j => fv (.inr j) + 1)
    have hctt : LogSpaceCTTReducible encEnv encEnv
        {p | ∀ x < p.1.card, (p.1, x :: p.2) ∈ foSatSet v φ fv'} (foSatSet v φ fv') :=
      ⟨fun p => p.1.card, fun q => (q.1.1, q.2 :: q.1.2), ⟨by logspace, by logspace⟩,
        fun _ => Iff.rfl⟩
    have heq : foSatSet v φ.all fv =
        {p | 2 ≤ p.1.card} ∩ {p | ∀ x < p.1.card, (p.1, x :: p.2) ∈ foSatSet v φ fv'} := by
      ext p
      simp only [foSatSet, Set.mem_inter_iff, Set.mem_ofPred_eq, BoundedFormula.realize_all]
      have hsnoc (hn : 2 ≤ p.1.card) (y : Fin p.1.card) :
          (fun i : Fin (m + 1) => envVal hn (y.val :: p.2) (fv' (.inr i))) =
            Fin.snoc (fun j => envVal hn p.2 (fv (.inr j))) y :=
        funext fun i => i.lastCases (by simp [fv', envVal_cons_zero hn y.isLt]) fun _ => by
          simp [fv', envVal]
      exact ⟨fun ⟨hn, h⟩ => ⟨hn, fun x hx => ⟨hn, (hsnoc hn ⟨x, hx⟩).symm ▸ h ⟨x, hx⟩⟩⟩,
        fun ⟨hn, h⟩ => ⟨hn, fun y => (hsnoc hn y) ▸ (h y.val y.isLt).2⟩⟩
    rw [heq]
    exact inter_mem_NL card_ge_two_mem_NL (hctt.mem_NL (foSatSet_mem_NL v φ fv'))

private def tcSatSet {L : Language} [L.IsRelational] (v : Vocabulary L) {α : Type*}
    (φ : Operator.Formula (language L) TC.shape [] α) (fv : α → ℕ) :
    Set (EncodedStructure × List ℕ) :=
  {p | ∃ hn : 2 ≤ p.1.card,
    letI : Fact (2 ≤ p.1.card) := ⟨hn⟩
    letI := v.decode p.1
    φ.Realize TC.interpretation ScopedEnv.empty fun x => envVal hn p.2 (fv x)}

private theorem tcSatSet_op_mem_NL {L : Language} [L.IsRelational] (v : Vocabulary L)
    {α : Type*} (k : ℕ)
    (body : (i : Fin (TC.shape k).slots) →
      Operator.Formula (language L) TC.shape [] (α ⊕ Fin ((TC.shape k).binder i).vars))
    (args : Fin (TC.shape k).arity → (language L).Term α) (fv : α → ℕ)
    (ih : tcSatSet v (body ⟨0, Nat.one_pos⟩) (Sum.elim (fun x => fv x + 2 * k) Fin.val) ∈
      NL encEnv) :
    tcSatSet v (Operator.Formula.op k body args) fv ∈ NL encEnv := by
  let ψ : Operator.Formula (language L) TC.shape [] (α ⊕ Fin (2 * k)) := body ⟨0, Nat.one_pos⟩
  let fv' : α ⊕ Fin (2 * k) → ℕ := Sum.elim (fun x => fv x + 2 * k) Fin.val
  let stepEnc : (EncodedStructure × List ℕ) × ℕ × ℕ → EncodedStructure × List ℕ :=
    fun q => (q.1.1, prependDigits q.1.1.card k q.2.1 (prependDigits q.1.1.card k q.2.2 q.1.2))
  let E : Set ((EncodedStructure × List ℕ) × ℕ × ℕ) := stepEnc ⁻¹' tcSatSet v ψ fv'
  have hE : E ∈ NL (encProd encEnv (encProd encUnary encUnary)) :=
    LogSpaceReducible.mem_NL ⟨stepEnc, by logspace [stepEnc], fun _ => Iff.rfl⟩ ih
  have hreach := reflTransGen_mem_NL
    (N := fun p : EncodedStructure × List ℕ => p.1.card ^ k)
    (s := evalTupleIndex fv (TC.left args)) (t := evalTupleIndex fv (TC.right args))
    (by logspace) (by logspace) (by logspace) hE
  have heq : tcSatSet v (Operator.Formula.op k body args) fv =
      {p | 2 ≤ p.1.card} ∩
        {p | evalTupleIndex fv (TC.left args) p < p.1.card ^ k ∧
          evalTupleIndex fv (TC.right args) p < p.1.card ^ k ∧
          Relation.ReflTransGen (fun u w => u < p.1.card ^ k ∧ w < p.1.card ^ k ∧ (p, u, w) ∈ E)
            (evalTupleIndex fv (TC.left args) p) (evalTupleIndex fv (TC.right args) p)} := by
    ext p
    simp only [tcSatSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [← exists_prop]
    refine exists_congr fun hn => ?_
    let _ : Fact (2 ≤ p.1.card) := ⟨hn⟩
    let _ := v.decode p.1
    let s₀ : Fin k → Fin p.1.card :=
      fun i => (TC.left args i).realize fun x => envVal hn p.2 (fv x)
    let t₀ : Fin k → Fin p.1.card :=
      fun i => (TC.right args i).realize fun x => envVal hn p.2 (fv x)
    have hrange : ∀ y, Relation.ReflTransGen
        (fun u w => u < p.1.card ^ k ∧ w < p.1.card ^ k ∧ (p, u, w) ∈ E) (tupleIndex s₀) y →
        ∃ xs : Fin k → Fin p.1.card, tupleIndex xs = y := fun y hy => by
      induction hy with
      | refl => exact ⟨s₀, rfl⟩
      | @tail _ _ _ hcd _ => exact ⟨finFunctionFinEquiv.symm ⟨_, hcd.2.1⟩, tupleIndex_symm _⟩
    have hedge (xs ys : Fin k → Fin p.1.card) :
        ψ.Realize TC.interpretation ScopedEnv.empty
            (Sum.elim (fun x => envVal hn p.2 (fv x)) (TC.pair xs ys)) ↔
          tupleIndex xs < p.1.card ^ k ∧ tupleIndex ys < p.1.card ^ k ∧
            (p, tupleIndex xs, tupleIndex ys) ∈ E := by
      simp only [E, Set.mem_preimage, tcSatSet, Set.mem_ofPred_eq, tupleIndex_lt, true_and,
        stepEnc, fv', envVal_prependPair hn xs ys fv p.2]
      exact ⟨fun h => ⟨hn, h⟩, fun ⟨_, h⟩ => h⟩
    rw [evalTupleIndex_eq fv (TC.left args), evalTupleIndex_eq fv (TC.right args)]
    simp only [tupleIndex_lt, true_and]
    exact (reflTransGen_equiv_iff (Equiv.refl _) hedge s₀ t₀).trans
      (reflTransGen_onFun_iff tupleIndex_injective hrange)
  rw [heq]
  exact inter_mem_NL card_ge_two_mem_NL hreach

private theorem tcSatSet_mem_NL {L : Language} [L.IsRelational] (v : Vocabulary L) :
    ∀ {Γ : List ℕ} {α : Type} (φ : Operator.Formula (language L) TC.shape Γ α) (hΓ : Γ = [])
      (fv : α → ℕ), tcSatSet v (hΓ ▸ φ) fv ∈ NL encEnv
  | _, _, .ofFO φ, rfl, fv => by
    convert foSatSet_mem_NL v φ (Sum.elim fv Fin.elim0) using 1
    ext p
    simp only [tcSatSet, foSatSet, Set.mem_ofPred_eq, Operator.Formula.realize_ofFO,
      Formula.Realize, Sum.elim_inl]
    refine exists_congr fun hn => ?_
    let _ : Fact (2 ≤ p.1.card) := ⟨hn⟩
    let _ := v.decode p.1
    rw [show (fun i : Fin 0 => envVal hn p.2 (Sum.elim fv Fin.elim0 (Sum.inr i))) = default from
      Subsingleton.elim _ _]
  | _, _, .rel r _, hΓ, _ => by
    subst hΓ
    cases r
  | _, _, .neg φ, rfl, fv => by
    convert inter_mem_NL card_ge_two_mem_NL (compl_mem_NL (tcSatSet_mem_NL v φ rfl fv)) using 1
    ext p
    simp only [tcSatSet, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Operator.Formula.realize_neg, not_exists]
    exact ⟨fun ⟨hn, h⟩ => ⟨hn, fun _ => h⟩, fun ⟨hn, h⟩ => ⟨hn, h hn⟩⟩
  | _, _, .conj φ ψ, rfl, fv => by
    convert inter_mem_NL (tcSatSet_mem_NL v φ rfl fv) (tcSatSet_mem_NL v ψ rfl fv) using 1
    ext p
    simp only [tcSatSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Operator.Formula.realize_conj]
    exact ⟨fun ⟨hn, h₁, h₂⟩ => ⟨⟨hn, h₁⟩, ⟨hn, h₂⟩⟩, fun ⟨⟨hn, h₁⟩, ⟨_, h₂⟩⟩ => ⟨hn, h₁, h₂⟩⟩
  | _, _, .ex φ, rfl, fv => by
    let fv' : Option _ → ℕ := fun o => Option.elim o 0 (fun x => fv x + 1)
    have hdtt : LogSpaceDTTReducible encEnv encEnv (tcSatSet v (.ex φ) fv)
        (tcSatSet v φ fv') := by
      refine ⟨fun p => p.1.card, fun q => (q.1.1, q.2 :: q.1.2), ⟨by logspace, by logspace⟩,
        fun p => ?_⟩
      simp only [tcSatSet, Set.mem_ofPred_eq, Operator.Formula.realize_ex]
      have hval (hn : 2 ≤ p.1.card) (y : Fin p.1.card) :
          (fun o => envVal hn (y.val :: p.2) (fv' o)) =
            fun o => Option.elim o y (fun z => envVal hn p.2 (fv z)) :=
        funext fun o => o.casesOn (envVal_cons_zero hn y.isLt p.2) fun _ => rfl
      refine ⟨fun ⟨hn, x, hx⟩ => ⟨x.val, x.isLt, hn, by rwa [hval hn x]⟩,
        fun ⟨x, hx, hn, hφ⟩ => ⟨hn, ⟨x, hx⟩, by rwa [hval hn ⟨x, hx⟩] at hφ⟩⟩
    exact hdtt.mem_NL (tcSatSet_mem_NL v φ rfl fv')
  | _, _, .op k body args, rfl, fv =>
    tcSatSet_op_mem_NL v k body args fv (tcSatSet_mem_NL v (body ⟨0, Nat.one_pos⟩) rfl _)

/-- **FO(TC) ⊆ NL** on canonically ordered structures: a query defined by one FO(TC) sentence is
in native nondeterministic logarithmic space, at the source-only structure encoding. -/
theorem TCDefinable.encodedLanguage_mem_NL {L : Language} [L.IsRelational] {K : Query L}
    (hK : TCDefinable K) (v : Vocabulary L) :
    K.encodedLanguage v ∈ Complexity.NL encStructure := by
  obtain ⟨φ, hφ⟩ := hK
  have hsat : {a : EncodedStructure | (a, []) ∈ tcSatSet v φ Empty.elim} ∈ NL encStructure :=
    LogSpaceReducible.mem_NL
      ⟨fun a => (a, []), ComputableInLogSpace.pair .id (.const []), fun _ => Iff.rfl⟩
      (tcSatSet_mem_NL v φ rfl Empty.elim)
  have heq : K.encodedLanguage v =
      {a : EncodedStructure | v.WellFormed a} ∩
        {a : EncodedStructure | (a, []) ∈ tcSatSet v φ Empty.elim} := by
    ext a
    simp only [Query.encodedLanguage, tcSatSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => exists_congr fun hn => ?_
    have hempty : (fun x : Empty => envVal hn [] (Empty.elim x)) = Empty.elim :=
      funext fun x => x.elim
    rw [hempty]
    exact hφ (decoded v a hn)
  rw [heq]
  exact inter_mem_NL (L_subset_NL (wellFormed_mem_L v)) hsat

/-- **FO(positive TC) ⊆ NL** on canonically ordered structures: the positive fragment, as a
special case of `TCDefinable.encodedLanguage_mem_NL`. -/
theorem PosTCDefinable.encodedLanguage_mem_NL {L : Language} [L.IsRelational] {K : Query L}
    (hK : PosTCDefinable K) (v : Vocabulary L) :
    K.encodedLanguage v ∈ Complexity.NL encStructure :=
  hK.tcDefinable.encodedLanguage_mem_NL v

end Cslib.Logic.FO.Ordered
