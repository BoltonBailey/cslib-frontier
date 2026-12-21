/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.LogSpace
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.LogSpace

/-!
# Logspace-uniform `AC⁰` DNF circuit builders

This module provides a reusable 3-layer unbounded-fan-in DNF circuit builder for
`Cslib.Circuits.Boolean.LogspaceUniformAC 0`, together with unified prefix-query specializations
for languages encoded over `encProd encUnary encBits` and `encProd encUnary encUnary`.

A depth-3 circuit `Unbounded.dnfCircuit M active lits N` negates all `N` inputs in a shared first
layer (`N` gates), evaluates `M` unbounded-fan-in conjunction clauses (or constant `false` when
inactive) in a second layer (`M` gates), and combines them with a single `M`-ary disjunction gate.
Because the input/negation layer has `N` inputs, `N` gates, and outputs `[0, …, 2N - 1]`, composing
the upper layers onto it requires no wire renumbering (`code_dnfCircuit`).

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.dnfClauseRow`: raw serialized gate for one DNF clause.
* `Cslib.Circuits.Boolean.Unbounded.dnfCircuit`: depth-3 unbounded-fan-in DNF circuit family.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.eval_dnfCircuit_eq_true_iff`,
  `Cslib.Circuits.Boolean.Unbounded.depth_dnfCircuit_le`,
  `Cslib.Circuits.Boolean.Unbounded.code_dnfCircuit`: semantics, depth `≤ 3`, and exact code.
* `Cslib.Circuits.Boolean.mem_LogspaceUniformAC_zero_of_dnf`: logspace-uniform `AC⁰` membership
  for any fixed-clause-count logspace-uniform DNF family.
* `Cslib.Circuits.Boolean.mem_LogspaceUniformAC_zero_of_dnf_range`: generalization to
  logspace-computable variable clause counts `M N`.
* `Cslib.Circuits.Boolean.mem_LogspaceUniformAC_zero_prefixBits`,
  `Cslib.Circuits.Boolean.mem_LogspaceUniformAC_zero_prefixUnary`,
  `Cslib.Circuits.Boolean.mem_LogspaceUniformAC_zero_unaryQuery`: `LogspaceUniformAC 0`
  membership for bounded-index prefix query languages and unbounded unary pair queries.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Turing.MultiTapeTM

namespace Unbounded

/-- Layer 1 of `dnfCircuit`: passes all `N` inputs through alongside their `N` negations, using
`N` gates so wire `i` holds `x i` and wire `N + i` holds `!x i`. -/
private def negLayer (N : ℕ) : Circuit signature N (N + N) :=
  (Circuit.wiring signature id).append (Circuit.pi fun i : Fin N => Circuit.oneGate .not fun _ => i)

private theorem eval_negLayer_left (N : ℕ) (x : BitString N) (i : Fin N) :
    (negLayer N).eval interpretation x (Fin.castAdd N i) = x i := by
  simp [negLayer, circuit_simps]

private theorem eval_negLayer_right (N : ℕ) (x : BitString N) (i : Fin N) :
    (negLayer N).eval interpretation x (Fin.natAdd N i) = !x i := by
  rw [negLayer, Circuit.eval_append, Fin.append_right]
  simp [circuit_simps]

private theorem code_negLayer (N : ℕ) :
    (negLayer N).code =
      (List.ofFn fun i : Fin N => (Op.not, [i.val]),
        (List.ofFn fun i : Fin N => i.val) ++ (List.ofFn fun i : Fin N => N + i.val)) := by
  rw [negLayer, Circuit.code_append, Circuit.code_wiring, Circuit.code_pi_oneGate]
  simp [Circuit.appendCode, Circuit.shiftCodeWire, Function.comp_def]

private theorem compCodeWire_negLayer (N w : ℕ) :
    Circuit.compCodeWire N (negLayer N).code w = w := by
  rw [Circuit.compCodeWire, code_negLayer]
  simp only [List.length_append, List.length_ofFn]
  split_ifs with h2
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [h2]), Option.getD_some]
    by_cases h1 : w < N
    · simp [List.getElem_append_left, h1]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h1)]
      simp [show N + (w - N) = w by omega]
  · omega

/-- One clause gate on `N + N` literal wires (inputs followed by their negations). -/
private def clauseGate {N : ℕ} (act : Bool) (l : List (Fin N × Bool)) :
    Circuit signature (N + N) 1 :=
  if act then
    Circuit.oneGate (.and l.length) fun k =>
      if (l[k]).2 then Fin.castAdd N (l[k]).1 else Fin.natAdd N (l[k]).1
  else
    Circuit.oneGate (.or 0) Fin.elim0

/-- Serialized gate row for a single DNF clause on `N` inputs. -/
@[expose] def dnfClauseRow {N : ℕ} (act : Bool) (l : List (Fin N × Bool)) : Op × List ℕ :=
  if act then
    (.and l.length, l.map fun p => if p.2 then p.1.val else N + p.1.val)
  else
    (.or 0, [])

private theorem code_clauseGate {N : ℕ} (act : Bool) (l : List (Fin N × Bool)) :
    (clauseGate act l).code = ([dnfClauseRow act l], [N + N]) := by
  cases act with
  | false => simp [clauseGate, dnfClauseRow, Circuit.code_oneGate]
  | true =>
    simp only [clauseGate, dnfClauseRow, ↓reduceIte, Circuit.code_oneGate, Prod.mk.injEq,
      List.cons.injEq, and_true, true_and]
    refine List.ext_getElem (by simp) fun k _ hk₂ => ?_
    simp only [List.getElem_ofFn, List.getElem_map]
    cases (l[k]'(by simpa using hk₂)).2 <;> simp [Nat.add_comm]

/-- Depth-3 unbounded-fan-in DNF circuit with `M` clauses on `N` Boolean inputs. -/
def dnfCircuit (M : ℕ) (active : Fin M → ℕ → Bool)
    (lits : Fin M → (N : ℕ) → List (Fin N × Bool)) (N : ℕ) : Circuit signature N 1 :=
  ((Circuit.oneGate (Op.or M) (id : Fin M → Fin M)).comp
    (Circuit.pi fun j : Fin M => clauseGate (active j N) (lits j N))).comp (negLayer N)

/-- `dnfCircuit` evaluates to `true` iff some active clause has all its literals satisfied. -/
theorem eval_dnfCircuit_eq_true_iff (M : ℕ) (active : Fin M → ℕ → Bool)
    (lits : Fin M → (N : ℕ) → List (Fin N × Bool)) (N : ℕ) (x : BitString N) :
    (dnfCircuit M active lits N).eval interpretation x 0 = true ↔
      ∃ j : Fin M, active j N = true ∧ ∀ p ∈ lits j N, x p.1 = p.2 := by
  simp only [dnfCircuit, circuit_simps, id_eq, interpretation_or, decide_eq_true_eq]
  refine exists_congr fun j => ?_
  cases hact : active j N with
  | false => simp [clauseGate]
  | true =>
    simp only [clauseGate, ↓reduceIte, Circuit.eval_oneGate, interpretation_and,
      decide_eq_true_eq, true_and, List.forall_mem_iff_forall_getElem, Fin.forall_iff]
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    cases (lits j N)[k].2
    · simp only [Fin.getElem_fin, Bool.false_eq_true, ↓reduceIte, eval_negLayer_right,
        Bool.not_eq_true']
    · simp only [Fin.getElem_fin, ↓reduceIte, eval_negLayer_left]

/-- Every `dnfCircuit` has depth at most `3`. -/
theorem depth_dnfCircuit_le (M : ℕ) (active : Fin M → ℕ → Bool)
    (lits : Fin M → (N : ℕ) → List (Fin N × Bool)) (N : ℕ) :
    (dnfCircuit M active lits N).depth ≤ 3 := by
  circuit_bound [dnfCircuit, negLayer, clauseGate]

/-- Exact serialized gate list and output wire of `dnfCircuit`. -/
theorem code_dnfCircuit (M : ℕ) (active : Fin M → ℕ → Bool)
    (lits : Fin M → (N : ℕ) → List (Fin N × Bool)) (N : ℕ) :
    (dnfCircuit M active lits N).code =
      (((List.ofFn fun i : Fin N => (Op.not, [i.val])) ++
          (List.ofFn fun j : Fin M => dnfClauseRow (active j N) (lits j N))) ++
          [(Op.or M, List.ofFn fun j : Fin M => N + N + j.val)],
        [N + N + M]) := by
  rw [dnfCircuit, Circuit.code_comp, Circuit.compCode,
    show Circuit.compCodeWire N (negLayer N).code = id from funext (compCodeWire_negLayer N),
    Circuit.code_comp, Circuit.compCode, Circuit.code_oneGate,
    Circuit.code_pi_singleton _ (fun j => dnfClauseRow (active j N) (lits j N))
      (fun j => code_clauseGate _ _), code_negLayer]
  simp only [List.map_id, List.map_append, List.map_cons, List.map_nil,
    List.map_ofFn, Function.comp_def, List.append_assoc, Prod.mk.injEq, List.cons.injEq,
    List.append_cancel_left_eq, true_and, and_true]
  exact ⟨congrArg List.ofFn (funext fun j => by
    simp [Circuit.compCodeWire, List.getD_eq_getElem?_getD, j.isLt]),
    by simp [Circuit.compCodeWire]⟩

end Unbounded

/-- Logspace computability of a fixed-length list of logspace-computable entries. -/
theorem computableInLogSpace_listOfFn {β : Type} {enc : β ↪ List Bool} :
    ∀ {k : ℕ} (f : Fin k → ℕ → β),
      (∀ i : Fin k, ComputableInLogSpace (f i) encUnary enc) →
      ComputableInLogSpace (fun n => List.ofFn fun i : Fin k => f i n) encUnary (encList enc)
  | 0, _, _ => (ComputableInLogSpace.const []).congr_fun fun _ => rfl
  | _ + 1, f, hf =>
    (ComputableInLogSpace.listCons (hf 0)
      (computableInLogSpace_listOfFn (fun i => f i.succ) fun i => hf i.succ)).congr_fun
      fun _ => List.ofFn_succ

private theorem isLogspaceUniform_dnfCircuit (M : ℕ → ℕ)
    (act : (N : ℕ) → Fin (M N) → ℕ → Bool)
    (lits : (N : ℕ) → Fin (M N) → (N' : ℕ) → List (Fin N' × Bool))
    (hM : ComputableInLogSpace M encUnary encUnary)
    (hclauses : ComputableInLogSpace
      (fun N => List.ofFn fun j : Fin (M N) => Unbounded.dnfClauseRow (act N j N) (lits N j N))
      encUnary (encList (Circuit.encGate Unbounded.encOp))) :
    Circuit.IsLogspaceUniform Unbounded.encOp
      fun N => Unbounded.dnfCircuit (M N) (act N) (lits N) N :=
  (ComputableInLogSpace.pair (ComputableInLogSpace.id (encIn := encUnary))
    (ComputableInLogSpace.pair
      (ComputableInLogSpace.listAppend
        (ComputableInLogSpace.listAppend Unbounded.computableInLogSpace_inputNegations hclauses)
        (ComputableInLogSpace.listSingleton.comp (ComputableInLogSpace.pair
          ((by logspace : ComputableInLogSpace (fun N : ℕ => 2 * M N + 2) encUnary encUnary).congr
            (g := fun N => Unbounded.Op.or (M N)) (encOut := Unbounded.encOp) fun _ => rfl)
          ((ComputableInLogSpace.map_range hM (ComputableInLogSpace.unaryToBinary
            (by logspace : ComputableInLogSpace (fun p : ℕ × ℕ => p.1 + p.1 + p.2)
              (encProd encUnary encUnary) encUnary))).congr_fun fun _ => by
            rw [List.map_range_eq_ofFn]))))
      (ComputableInLogSpace.listSingleton.comp (ComputableInLogSpace.unaryToBinary
        (by logspace : ComputableInLogSpace (fun N : ℕ => N + N + M N) encUnary encUnary))))).congr
    fun N => by
      simp only [Circuit.encCircuit_apply, Unbounded.code_dnfCircuit, Function.comp_apply]

/-- **Logspace-uniform `AC⁰` membership via fixed-clause DNF**: any language whose length-`N`
slices match a finite-indexed `Unbounded.dnfCircuit` with logspace-computable clause rows
lies in `LogspaceUniformAC 0`. -/
theorem mem_LogspaceUniformAC_zero_of_dnf {ι : Type} [Finite ι] (L : Language Bool)
    (active : ι → ℕ → Bool) (lits : ι → (N : ℕ) → List (Fin N × Bool))
    (hcode : ∀ j : ι,
      ComputableInLogSpace (fun N => Unbounded.dnfClauseRow (active j N) (lits j N))
        encUnary (Circuit.encGate Unbounded.encOp))
    (heval : ∀ (N : ℕ) (x : BitString N),
      (∃ j : ι, active j N = true ∧ ∀ p ∈ lits j N, x p.1 = p.2) ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformAC 0 := by
  have := Fintype.ofFinite ι
  let M := Fintype.card ι
  let e : ι ≃ Fin M := Fintype.equivFin ι
  let act' (j : Fin M) := active (e.symm j)
  let lits' (j : Fin M) := lits (e.symm j)
  refine ⟨Unbounded.dnfCircuit M act' lits',
    isLogspaceUniform_dnfCircuit (fun _ => M) (fun _ => act') (fun _ => lits')
      (ComputableInLogSpace.const M) (computableInLogSpace_listOfFn _ fun j => hcode (e.symm j)),
    3, fun N => ⟨Circuit.computes_single_iff.mpr fun x => ?_,
      by simpa using Unbounded.depth_dnfCircuit_le M act' lits' N⟩⟩
  rw [Bool.eq_iff_iff, Unbounded.eval_dnfCircuit_eq_true_iff, Language.slice_eq_true_iff,
    ← heval N x]
  exact ⟨fun ⟨j, h⟩ => ⟨e.symm j, h⟩, fun ⟨j, h⟩ => ⟨e j, by simpa [act', lits'] using h⟩⟩

/-- **Logspace-uniform `AC⁰` membership via input-length-dependent DNF**: generalization of
`mem_LogspaceUniformAC_zero_of_dnf` where the clause count `M N` grows logspace-computably
with the input length `N`. -/
theorem mem_LogspaceUniformAC_zero_of_dnf_range (L : Language Bool) (M : ℕ → ℕ)
    (active : ℕ → ℕ → Bool) (lits : (N : ℕ) → ℕ → List (Fin N × Bool))
    (hM : ComputableInLogSpace M encUnary encUnary)
    (hcode : ComputableInLogSpace
      (fun p : ℕ × ℕ => Unbounded.dnfClauseRow (active p.1 p.2) (lits p.1 p.2))
      (encProd encUnary encUnary) (Circuit.encGate Unbounded.encOp))
    (heval : ∀ (N : ℕ) (x : BitString N),
      (∃ j < M N, active N j = true ∧ ∀ p ∈ lits N j, x p.1 = p.2) ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformAC 0 := by
  let act' (N : ℕ) (j : Fin (M N)) (_ : ℕ) : Bool := active N j.val
  let lits' (N : ℕ) (j : Fin (M N)) (N' : ℕ) : List (Fin N' × Bool) :=
    if h : N' = N then (lits N j.val).map fun p => (Fin.cast h.symm p.1, p.2) else []
  refine ⟨fun N => Unbounded.dnfCircuit (M N) (act' N) (lits' N) N,
    isLogspaceUniform_dnfCircuit M act' lits' hM
      ((ComputableInLogSpace.map_range hM hcode).congr_fun fun N => by
        simp [List.map_range_eq_ofFn, act', lits']),
    3, fun N => ⟨Circuit.computes_single_iff.mpr fun x => ?_,
      by simpa using Unbounded.depth_dnfCircuit_le (M N) (act' N) (lits' N) N⟩⟩
  rw [Bool.eq_iff_iff, Unbounded.eval_dnfCircuit_eq_true_iff, Language.slice_eq_true_iff,
    ← heval N x]
  exact ⟨fun ⟨j, h⟩ => ⟨j.val, j.isLt, by simpa [act', lits'] using h⟩,
    fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, by simpa [act', lits'] using h⟩⟩

/-! ### Prefix-bounded query languages over `encProd encUnary` -/

private theorem delimit_encUnary :
    ∀ j : ℕ, delimit (encUnary j) = List.replicate (2 * j) true ++ [false]
  | 0 => rfl
  | j + 1 => by
    rw [encUnary_apply, List.replicate_succ, delimit_cons, ← encUnary_apply, delimit_encUnary j,
      show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
    rfl

/-- Characterization of bitstrings encoding a pair `(j, w)` under `encProd encUnary encBits`. -/
theorem ofFn_eq_encProd_encUnary_encBits_iff {N : ℕ} (x : BitString N) (j : ℕ)
    (w : List Bool) :
    List.ofFn x = encProd encUnary encBits (j, w) ↔
      ∃ hlen : 2 * j < N, (∀ r : Fin N, r.val < 2 * j → x r = true) ∧
        x ⟨2 * j, hlen⟩ = false ∧ w = (List.ofFn x).drop (2 * j + 1) := by
  rw [encProd_apply, encBits_apply, delimit_encUnary]
  refine ⟨fun heq => ?_, fun ⟨hlen, hones, hzero, hweq⟩ => ?_⟩
  · have hN : N = 2 * j + (w.length + 1) := by simpa [Nat.add_assoc] using congrArg List.length heq
    refine ⟨by omega, fun r hr => ?_, ?_, by simp [heq, List.drop_append]⟩
    · simpa [heq, List.append_assoc, List.getElem_append_left, hr] using
        (List.getElem_ofFn (f := x) (i := r.val) (by simp [r.isLt])).symm
    · simpa [heq, List.append_assoc, List.getElem_append_right] using
        (List.getElem_ofFn (f := x) (i := 2 * j) (by simp [show 2 * j < N by omega])).symm
  · subst hweq
    conv_lhs => rw [← List.take_append_drop (2 * j + 1) (List.ofFn x)]
    congr 1
    refine List.ext_getElem (by simp [Nat.min_eq_left (show 2 * j + 1 ≤ N by omega)])
      fun r _ hr₂ => ?_
    simp only [List.getElem_take, List.getElem_ofFn]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hr₂)) with hlt | rfl
    · simpa [List.getElem_append_left, hlt] using hones ⟨r, by omega⟩ hlt
    · simpa [List.getElem_append_right] using hzero

/-- Logspace computability of a fixed-length DNF clause row whose activation predicate is
logspace-computable and whose literals are fixed signs on the first `L` input wires. -/
theorem computableInLogSpace_fixedDNFClause (L : ℕ) (cond : ℕ → Bool)
    (hcond : ComputableInLogSpace cond encUnary encBool) (sign : Fin L → Bool)
    (lits : (N : ℕ) → List (Fin N × Bool))
    (hlits : ∀ N, cond N = true →
      (lits N).length = L ∧
        (lits N).map (fun p => if p.2 then p.1.val else N + p.1.val) =
          List.ofFn fun r : Fin L => if sign r then r.val else N + r.val) :
    ComputableInLogSpace (fun N => Unbounded.dnfClauseRow (cond N) (lits N))
      encUnary (Circuit.encGate Unbounded.encOp) :=
  (ComputableInLogSpace.ite hcond
    (ComputableInLogSpace.pair (ComputableInLogSpace.const (Unbounded.Op.and L))
      (computableInLogSpace_listOfFn (fun r N => if sign r then r.val else N + r.val) fun r => by
        cases sign r
        · simpa using ComputableInLogSpace.unaryToBinary
            (by logspace : ComputableInLogSpace (fun N : ℕ => N + r.val) encUnary encUnary)
        · simpa using ComputableInLogSpace.const r.val))
    (ComputableInLogSpace.const (Unbounded.Op.or 0, ([] : List ℕ)))).congr_fun fun N => by
      cases hc : cond N with
      | false => simp [Unbounded.dnfClauseRow]
      | true => simp [Unbounded.dnfClauseRow, hlits N hc]

private def prefixBitsLen (j : ℕ) (ob : Option Bool) : ℕ :=
  if ob.isSome then 2 * j + 2 else 2 * j + 1

private def prefixBitsSign (j : ℕ) (ob : Option Bool) (r : ℕ) : Bool :=
  if r < 2 * j then true else if r = 2 * j then false else ob.getD false

private def prefixBitsAct {M : ℕ} (P : Fin M → Option Bool → Bool)
    (p : Fin M × Option Bool) (N : ℕ) : Bool :=
  P p.1 p.2 && if p.2.isSome then decide (2 * p.1.val + 1 < N) else decide (N = 2 * p.1.val + 1)

private def prefixBitsLits {M : ℕ} (p : Fin M × Option Bool) (N : ℕ) : List (Fin N × Bool) :=
  if h : prefixBitsLen p.1.val p.2 ≤ N then
    List.ofFn fun r : Fin (prefixBitsLen p.1.val p.2) =>
      (⟨r.val, by omega⟩, prefixBitsSign p.1.val p.2 r.val)
  else []

/-- Any language of pairs `encProd encUnary encBits (j, x)` constrained by a bounded index `j < M`
and the optional first bit `x.head?` belongs to `LogspaceUniformAC 0`. -/
theorem mem_LogspaceUniformAC_zero_prefixBits (M : ℕ) (P : Fin M → Option Bool → Bool) :
    ({w : List Bool | ∃ (j : Fin M) (x : List Bool),
      w = encProd encUnary encBits (j.val, x) ∧ P j x.head? = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  have hact_le (j : Fin M) (ob : Option Bool) (N : ℕ) (hc : prefixBitsAct P (j, ob) N = true) :
      prefixBitsLen j.val ob ≤ N := by
    cases ob <;> simp [prefixBitsAct, prefixBitsLen] at hc ⊢ <;> omega
  refine mem_LogspaceUniformAC_zero_of_dnf (ι := Fin M × Option Bool) _ (prefixBitsAct P)
    prefixBitsLits (fun ⟨j, ob⟩ => computableInLogSpace_fixedDNFClause (prefixBitsLen j.val ob)
      (prefixBitsAct P (j, ob))
      ((ComputableInLogSpace.bool_and (ComputableInLogSpace.const (P j ob)) (by
        cases ob <;> dsimp [Option.isSome] <;> logspace)).congr_fun fun _ => rfl)
      (fun r => prefixBitsSign j.val ob r.val) (prefixBitsLits (j, ob)) fun N hc => by
        simp [prefixBitsLits, hact_le j ob N hc, Function.comp_def]) fun N x => ?_
  change _ ↔ ∃ (j : Fin M) (x' : List Bool),
    List.ofFn x = encProd encUnary encBits (j.val, x') ∧ P j x'.head? = true
  simp only [ofFn_eq_encProd_encUnary_encBits_iff, Prod.exists]
  refine exists_congr fun j => ?_
  trans ∃ hlen : 2 * j.val < N, (∀ r : Fin N, r.val < 2 * j.val → x r = true) ∧
      x ⟨2 * j.val, hlen⟩ = false ∧ P j ((List.ofFn x).drop (2 * j.val + 1)).head? = true
  swap
  · exact ⟨fun ⟨h, h1, h2, hP⟩ => ⟨_, ⟨h, h1, h2, rfl⟩, hP⟩,
      fun ⟨_, ⟨h, h1, h2, rfl⟩, hP⟩ => ⟨h, h1, h2, hP⟩⟩
  have hpref (h2j : 2 * j.val < N) (ob : Option Bool) :
      (∀ r : Fin (2 * j.val + 1), x ⟨r.val, by omega⟩ = prefixBitsSign j.val ob r.val) ↔
        (∀ r : Fin N, r.val < 2 * j.val → x r = true) ∧ x ⟨2 * j.val, h2j⟩ = false :=
    ⟨fun h => ⟨fun r hr => by simpa [prefixBitsSign, hr] using h ⟨r.val, by omega⟩,
        by simpa [prefixBitsSign] using h ⟨2 * j.val, by omega⟩⟩,
      fun ⟨h1, h0⟩ r => by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ r.isLt) with hlt | hr
        · simp [prefixBitsSign, hlt, h1 ⟨r.val, by omega⟩ hlt]
        · simp [prefixBitsSign, hr, h0]⟩
  simp only [List.head?_drop, List.getElem?_ofFn, Option.exists, prefixBitsAct, prefixBitsLits,
    prefixBitsLen, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy (2 * j.val + 1) N with hlt | heq | hgt
  · simp only [show N ≠ 2 * j.val + 1 by omega, and_false, false_and, false_or, hlt, and_true,
      show 2 * j.val + 2 ≤ N by omega, ↓reduceDIte, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, Fin.val_cast]
    refine ⟨fun ⟨b, hP, hall⟩ => ?_, fun ⟨_, h1, h0, hP⟩ =>
      ⟨x ⟨2 * j.val + 1, hlt⟩, hP, fun r => ?_⟩⟩
    · obtain ⟨h1, h0⟩ := (hpref (by omega) (some b)).1 fun r => hall r.castSucc
      have hxb : x ⟨2 * j.val + 1, hlt⟩ = b := by
        simpa [prefixBitsSign, show ¬ 2 * j.val + 1 < 2 * j.val by omega,
          show 2 * j.val + 1 ≠ 2 * j.val by omega] using hall (Fin.last _)
      exact ⟨by omega, h1, h0, hxb ▸ hP⟩
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ r.isLt) with hr' | hr'
      · exact (hpref (by omega) _).2 ⟨h1, h0⟩ ⟨r.val, hr'⟩
      · simp [prefixBitsSign, hr', show ¬ 2 * j.val + 1 < 2 * j.val by omega]
  · simp only [show (N = 2 * j.val + 1) ↔ True from iff_true_intro heq.symm, and_true,
      show ¬ 2 * j.val + 1 < N by omega, and_false, false_and, exists_false, or_false,
      show 2 * j.val + 1 ≤ N by omega, ↓reduceDIte, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, Fin.val_cast, hpref (by omega : 2 * j.val < N)]
    exact ⟨fun ⟨hP, h1, h0⟩ => ⟨by omega, h1, h0, hP⟩, fun ⟨_, h1, h0, hP⟩ => ⟨hP, h1, h0⟩⟩
  · simp [show ¬ 2 * j.val + 1 < N by omega,
      show N ≠ 2 * j.val + 1 by omega, show ¬ 2 * j.val < N by omega]

private theorem unaryQuery_dnf_iff (P : ℕ → ℕ → Bool) (N : ℕ) (x : BitString N) :
    (∃ j < N, (P j (N - (2 * j + 1)) && decide (2 * j < N)) = true ∧
      ∀ p ∈ List.ofFn fun r : Fin N => (r, decide (r.val ≠ 2 * j)), x p.1 = p.2) ↔
      ∃ j m : ℕ, List.ofFn x = encProd encUnary encUnary (j, m) ∧ P j m = true := by
  have hrep (j m : ℕ) :
      encProd encUnary encUnary (j, m) =
        List.ofFn fun r : Fin (2 * j + 1 + m) => decide (r.val ≠ 2 * j) := by
    rw [encProd_apply, delimit_encUnary, encUnary_apply, List.append_assoc, List.singleton_append]
    refine List.ext_getElem (by simp [Nat.add_assoc, Nat.add_comm]) fun r _ _ => ?_
    rcases lt_trichotomy r (2 * j) with hlt | rfl | hgt
    · simp [List.getElem_append_left, hlt, Nat.ne_of_lt hlt]
    · simp [List.getElem_append_right]
    · rw [List.getElem_append_right (by simpa only [List.length_replicate] using Nat.le_of_lt hgt)]
      simp only [List.length_replicate, List.getElem_ofFn, ne_eq, Nat.ne_of_gt hgt,
        not_false_eq_true, decide_true, List.getElem_cons, show r - 2 * j ≠ 0 by omega,
        ↓reduceDIte, List.getElem_replicate]
  simp only [hrep, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨j, _, ⟨hP, h2j⟩, hall⟩ => ⟨j, N - (2 * j + 1),
      List.ext_getElem (by simp [show 2 * j + 1 + (N - (2 * j + 1)) = N by omega])
        fun r hr₁ _ => by simpa using hall ⟨r, by simpa using hr₁⟩, hP⟩,
    fun ⟨j, m, hxeq, hP⟩ => by
      have hN : N = 2 * j + 1 + m := by simpa using congrArg List.length hxeq
      exact ⟨j, by omega, ⟨by simpa [show N - (2 * j + 1) = m by omega] using hP, by omega⟩,
        fun r => by simpa [List.getElem?_ofFn, r.isLt, show r.val < 2 * j + 1 + m by omega]
          using congrArg (·[r.val]?) hxeq⟩⟩

/-- Any language of pairs `encProd encUnary encUnary (j, m)` decided by a logspace-computable
predicate `P j m` on unary inputs belongs to `LogspaceUniformAC 0`. -/
theorem mem_LogspaceUniformAC_zero_unaryQuery (P : ℕ → ℕ → Bool)
    (hP : ComputableInLogSpace (fun p : ℕ × ℕ => P p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    ({w : List Bool | ∃ (j m : ℕ),
      w = encProd encUnary encUnary (j, m) ∧ P j m = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  let active (N j : ℕ) : Bool := P j (N - (2 * j + 1)) && decide (2 * j < N)
  let lits (N j : ℕ) : List (Fin N × Bool) :=
    List.ofFn fun r : Fin N => (r, decide (r.val ≠ 2 * j))
  refine mem_LogspaceUniformAC_zero_of_dnf_range _ id active lits .id ?_
    (fun N x => unaryQuery_dnf_iff P N x)
  have hbody : ComputableInLogSpace
      (fun q : (ℕ × ℕ) × ℕ => if decide (q.2 = 2 * q.1.2) then q.1.1 + q.2 else q.2)
      (encProd (encProd encUnary encUnary) encUnary) encNat :=
    ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.ite (by logspace)
      (by logspace) (by logspace))
  refine (ComputableInLogSpace.ite
    (show ComputableInLogSpace (fun p : ℕ × ℕ => active p.1 p.2) (encProd encUnary encUnary) encBool
      from ComputableInLogSpace.bool_and
        (hP.comp (ComputableInLogSpace.pair (ComputableInLogSpace.snd encUnary encUnary)
          (by logspace))) (by logspace))
    (ComputableInLogSpace.pair
      ((by logspace : ComputableInLogSpace (fun p : ℕ × ℕ => 2 * p.1 + 1)
        (encProd encUnary encUnary) encUnary).congr (g := fun p => Unbounded.Op.and p.1)
        (encOut := Unbounded.encOp) fun _ => rfl)
      (ComputableInLogSpace.map_range (ComputableInLogSpace.fst encUnary encUnary) hbody))
    (ComputableInLogSpace.const (Unbounded.Op.or 0, ([] : List ℕ)))).congr_fun fun p => ?_
  cases active p.1 p.2 with
  | false => rfl
  | true =>
    simp only [Unbounded.dnfClauseRow, ↓reduceIte, lits, List.length_ofFn, Prod.mk.injEq, true_and]
    refine List.ext_getElem (by simp) fun r _ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
    by_cases hr : r = 2 * p.2 <;> simp [hr]

private theorem computableInLogSpace_finLookup :
    ∀ (M : ℕ) (P : Fin M → Bool),
      ComputableInLogSpace (fun j : ℕ => if h : j < M then P ⟨j, h⟩ else false)
        encUnary encBool
  | 0, _ => (ComputableInLogSpace.const false).congr_fun fun _ => by simp
  | M + 1, P =>
    (ComputableInLogSpace.ite
      (by logspace : ComputableInLogSpace (fun j : ℕ => decide (j = M)) encUnary encBool)
      (ComputableInLogSpace.const (P (Fin.last M)))
      (computableInLogSpace_finLookup M fun i => P i.castSucc)).congr_fun fun j => by
        rcases lt_trichotomy j M with hlt | rfl | hgt
        · simp [Nat.ne_of_lt hlt, hlt, Nat.lt_succ_of_lt hlt]
        · simp [Fin.last]
        · simp [Nat.ne_of_gt hgt, show ¬ j < M by omega, show ¬ j < M + 1 by omega]

/-- Any language of pairs `encProd encUnary encUnary (j, k)` constrained by a bounded index `j < M`
belongs to `LogspaceUniformAC 0`. -/
theorem mem_LogspaceUniformAC_zero_prefixUnary (M : ℕ) (P : Fin M → Bool) :
    ({w : List Bool | ∃ (j : Fin M) (k : ℕ),
      w = encProd encUnary encUnary (j.val, k) ∧ P j = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  let Q : ℕ → ℕ → Bool := fun j _ => if h : j < M then P ⟨j, h⟩ else false
  convert mem_LogspaceUniformAC_zero_unaryQuery Q
    ((computableInLogSpace_finLookup M P).comp (ComputableInLogSpace.fst encUnary encUnary)) using 1
  exact Set.ext fun _ =>
    ⟨fun ⟨j, k, hw, hP⟩ => ⟨j.val, k, hw, by simp [Q, j.isLt, hP]⟩,
      fun ⟨j, m, hw, hQ⟩ => by
        dsimp only [Q] at hQ
        split_ifs at hQ with hj
        exact ⟨⟨j, hj⟩, m, hw, hQ⟩⟩

end Cslib.Circuits.Boolean
