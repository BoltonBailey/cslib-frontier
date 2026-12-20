/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT
import CslibFrontier.Computability.Complexity.Classes.LogSpace.TruthTableClosure
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Tactic.LogSpace

/-!
# The complement of 2SAT in nondeterministic logarithmic space

A CNF formula `φ` lies outside `Cslib.Complexity.TwoSAT` iff it has an empty clause or a clause of
width greater than two, or some variable `v` occurring in `φ` has paths `(v, true) →* (v, false)`
and `(v, false) →* (v, true)` in the implication graph `Cslib.Logic.PL.CNF.Implies`
(`Cslib.Complexity.notMem_TwoSAT_iff`), by the theorem of Aspvall, Plass and Tarjan
[AspvallPlassTarjan1979].

This module reduces `TwoSATᶜ` (encoded by `Cslib.Complexity.encCNF`) to `Cslib.Complexity.STCON`
(encoded by `Cslib.Complexity.encSTCON`) by a logspace disjunctive truth-table reduction
(`Cslib.Complexity.LogSpaceDTTReducible`):

* query `0` checks in logarithmic space whether `φ` has a clause of length `0` or `> 2`, emitting a
  trivial positive or negative `STCON` instance;
* query `i + 1` (for `i < φ.flatten.length`) builds a two-layer `STCON` instance on
  `4 * φ.flatten.length` vertices, consisting of two copies of the occurrence-indexed implication
  graph linked by a single bridge from `(v_i, false)` in layer `0` to `(v_i, false)` in layer `1`,
  asking whether `(v_i, true)` in layer `0` reaches `(v_i, true)` in layer `1`.

Closure of `NL` under logspace disjunctive truth-table reductions
(`Cslib.Complexity.LogSpaceDTTReducible.mem_NL`) and `Cslib.Complexity.STCON.mem_NL` then yield a
halting nondeterministic logarithmic-space decider for `TwoSATᶜ`.

## Main results

* `Cslib.Complexity.TwoSAT.exists_decidesInLogSpace_compl`: one nondeterministic machine decides
  the complement of `TwoSAT` in logarithmic space, every branch halting.

## References

* [C. H. Papadimitriou, *Computational Complexity*, Theorem 16.3][Papadimitriou94]
* [B. Aspvall, M. F. Plass, R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified boolean formulas*][AspvallPlassTarjan1979]
-/

public section

namespace Cslib.Complexity

namespace TwoSAT

open Cslib.Logic.PL _root_.Turing.MultiTapeTM

/-- Trivial positive `STCON` instance (`s = t = 0`). -/
private def yesSTCON : STCONInstance where
  n := 1
  adj _ _ := false
  s := 0
  t := 0

/-- Trivial negative `STCON` instance (`s = 0`, `t = 1`, no arcs). -/
private def noSTCON : STCONInstance where
  n := 2
  adj _ _ := false
  s := 0
  t := 1

private theorem yesSTCON_mem : yesSTCON ∈ STCON := .refl

private theorem noSTCON_notMem : noSTCON ∉ STCON := fun h =>
  (Relation.ReflTransGen.cases_head h).elim (by decide) fun ⟨_, hstep, _⟩ =>
    Bool.false_ne_true hstep

/-- Whether `φ` contains an empty clause or a clause of width greater than two. -/
private def hasBadClause (φ : CNF ℕ) : Bool :=
  ((List.range φ.length).map fun k =>
    let n := ((φ[k]?).getD []).length
    decide (n = 0) || decide (2 < n)).any id

private theorem hasBadClause_eq_true_iff (φ : CNF ℕ) :
    hasBadClause φ = true ↔ (∃ c ∈ φ, 2 < c.length) ∨ [] ∈ φ := by
  simp only [hasBadClause, List.any_eq_true, id_eq, List.mem_iff_getElem]
  grind

/-- The literal represented by occurrence-graph vertex `u`: variable `(φ.flatten[u / 2]).1` with
polarity `decide (u % 2 = 1)`. -/
private def litOf (φ : CNF ℕ) (u : ℕ) : Literal ℕ :=
  (((φ.flatten[u / 2]?).getD (0, false)).1, decide (u % 2 = 1))

private theorem litOf_two_mul_add {φ : CNF ℕ} {i : ℕ} (hi : i < φ.flatten.length) (b : Bool) :
    litOf φ (2 * i + b.toNat) = (φ.flatten[i].1, b) := by
  cases b <;> simp [litOf, List.getElem?_eq_getElem hi, show (2 * i + 1) / 2 = i by omega]

/-- Whether a clause `c` of length `1` or `2` contributes the implication arc `ℓ → ℓ'`. -/
private def clauseImplies (c : Clause ℕ) (ℓ ℓ' : Literal ℕ) : Bool :=
  let a := (c[0]?).getD (0, false)
  let b := (c[1]?).getD (0, false)
  (decide (c.length = 1) && decide (a = ℓ.negate) && decide (a = ℓ')) ||
    (decide (c.length = 2) &&
      ((decide (a = ℓ.negate) && decide (b = ℓ')) ||
        (decide (b = ℓ.negate) && decide (a = ℓ'))))

private theorem clauseImplies_sound {c : Clause ℕ} {ℓ ℓ' : Literal ℕ}
    (h : clauseImplies c ℓ ℓ' = true) :
    ℓ.negate ∈ c ∧ ℓ' ∈ c ∧ ∀ m ∈ c, m = ℓ.negate ∨ m = ℓ' := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, r⟩⟩⟩ <;> simp [clauseImplies] at h <;> grind

private theorem clauseImplies_complete {c : Clause ℕ} {ℓ ℓ' : Literal ℕ} (hw : c.length ≤ 2)
    (h₁ : ℓ.negate ∈ c) (h₂ : ℓ' ∈ c) (h₃ : ∀ m ∈ c, m = ℓ.negate ∨ m = ℓ') :
    clauseImplies c ℓ ℓ' = true := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, r⟩⟩⟩
  all_goals simp_all [clauseImplies]
  grind

/-- Whether some length-`1` or length-`2` clause of `φ` yields the implication arc
`litOf φ u → litOf φ w`. -/
private def impEdgeAt (φ : CNF ℕ) (u w : ℕ) : Bool :=
  ((List.range φ.length).map fun k =>
    clauseImplies ((φ[k]?).getD []) (litOf φ u) (litOf φ w)).any id

private theorem impEdgeAt_sound {φ : CNF ℕ} {u w : ℕ} (h : impEdgeAt φ u w = true) :
    φ.Implies (litOf φ u) (litOf φ w) := by
  simp only [impEdgeAt, List.any_eq_true, List.mem_map, List.mem_range, id_eq,
    exists_exists_and_eq_and] at h
  obtain ⟨k, hk, hcl⟩ := h
  exact ⟨φ[k], List.getElem_mem hk, clauseImplies_sound (by simpa [hk] using hcl)⟩

private theorem impEdgeAt_complete {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 2) {u w : ℕ}
    (h : φ.Implies (litOf φ u) (litOf φ w)) : impEdgeAt φ u w = true := by
  obtain ⟨c, hc, h₁, h₂, h₃⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  simpa [impEdgeAt] using ⟨k, hk, by simpa [hk] using clauseImplies_complete (hw _ hc) h₁ h₂ h₃⟩

/-- Adjacency predicate of the two-layer implication graph for variable occurrence `i`: two copies
of the occurrence implication graph on `V = 2 * φ.flatten.length` vertices, joined by the single
bridge edge `2 * i → V + 2 * i`. -/
private def twoLayerEdge (φ : CNF ℕ) (i u w : ℕ) : Bool :=
  let V := 2 * φ.flatten.length
  (decide (u / V = w / V) && impEdgeAt φ (u % V) (w % V)) ||
    (decide (u = 2 * i) && decide (w = V + 2 * i))

/-- Row-major adjacency matrix of the two-layer implication graph for variable occurrence `i`. -/
private def twoLayerMatrix (φ : CNF ℕ) (i : ℕ) : List Bool :=
  let N := 4 * φ.flatten.length
  (List.range (N * N)).map fun p => twoLayerEdge φ i (p / N) (p % N)

/-- Two-layer `STCON` instance testing whether the variable `v` at occurrence `i` has both
`(v, true) →* (v, false)` and `(v, false) →* (v, true)` in `φ.Implies`. -/
private def contradictionSTCON (φ : CNF ℕ) (i : ℕ) (hi : i < φ.flatten.length) :
    STCONInstance where
  n := 4 * φ.flatten.length
  adj u w := twoLayerEdge φ i u.val w.val
  s := ⟨2 * i + 1, by omega⟩
  t := ⟨2 * φ.flatten.length + (2 * i + 1), by omega⟩

private theorem contradictionSTCON_sound {φ : CNF ℕ} {i : ℕ} (hi : i < φ.flatten.length)
    (h : contradictionSTCON φ i hi ∈ STCON) :
    Relation.ReflTransGen φ.Implies (φ.flatten[i].1, true) (φ.flatten[i].1, false) ∧
      Relation.ReflTransGen φ.Implies (φ.flatten[i].1, false) (φ.flatten[i].1, true) := by
  set V := 2 * φ.flatten.length
  set v := φ.flatten[i].1
  have hV : 0 < V := by omega
  have hpos : litOf φ (2 * i + 1) = (v, true) := litOf_two_mul_add hi true
  have hneg : litOf φ (2 * i) = (v, false) := by simpa using litOf_two_mul_add hi false
  have hmod (x : Fin (4 * φ.flatten.length)) (hx : V ≤ x.val) : x.val % V = x.val - V := by
    rw [Nat.mod_eq_sub_mod hx, Nat.mod_eq_of_lt (by omega)]
  have hinv : ∀ w : Fin (4 * φ.flatten.length),
      Relation.ReflTransGen (contradictionSTCON φ i hi).Adj (contradictionSTCON φ i hi).s w →
      (w.val < V → Relation.ReflTransGen φ.Implies (v, true) (litOf φ w.val)) ∧
        (V ≤ w.val → Relation.ReflTransGen φ.Implies (v, true) (v, false) ∧
          Relation.ReflTransGen φ.Implies (v, false) (litOf φ (w.val - V))) := fun w hw => by
    induction hw with
    | refl => exact ⟨fun _ => by simpa only [contradictionSTCON, hpos] using .refl,
        fun hge => absurd hge (not_le_of_gt (show 2 * i + 1 < V by omega))⟩
    | @tail y z _ hyz ih =>
      simp only [STCONInstance.Adj, contradictionSTCON, twoLayerEdge, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hyz
      rcases hyz with ⟨hlay, hedge⟩ | ⟨hy, hz⟩
      · have himp := impEdgeAt_sound hedge
        have hsame : y.val < V ↔ z.val < V := by
          rw [← Nat.div_eq_zero_iff_lt hV, hlay, Nat.div_eq_zero_iff_lt hV]
        refine ⟨fun hzlt => (ih.1 (hsame.mpr hzlt)).tail
            (by rwa [Nat.mod_eq_of_lt (hsame.mpr hzlt), Nat.mod_eq_of_lt hzlt] at himp),
          fun hzge => ?_⟩
        have hyge : V ≤ y.val := by omega
        exact ⟨(ih.2 hyge).1, (ih.2 hyge).2.tail (by rwa [hmod y hyge, hmod z hzge] at himp)⟩
      · exact ⟨fun _ => by omega, fun _ => ⟨by simpa only [hy, hneg] using ih.1 (by omega),
          (by rw [hz, Nat.add_sub_cancel_left, hneg] : litOf φ (z.val - V) = (v, false)) ▸ .refl⟩⟩
  simpa only [contradictionSTCON, V, Nat.add_sub_cancel_left, hpos] using
    (hinv (contradictionSTCON φ i hi).t h).2 (Nat.le_add_right _ _)

private theorem layer_lt {m layer u : ℕ} (hl : layer < 2) (hu : u < 2 * m) :
    layer * (2 * m) + u < 4 * m := by
  rcases (by omega : layer = 0 ∨ layer = 1) with rfl | rfl <;> omega

private theorem reach_contradictionSTCON_layer {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 2)
    {i : ℕ} (hi : i < φ.flatten.length) {layer : ℕ} (hl : layer < 2)
    {ℓ ℓ' : Literal ℕ} (h : Relation.TransGen φ.Implies ℓ ℓ') :
    ∀ (u w : Fin (2 * φ.flatten.length)), litOf φ u.val = ℓ → litOf φ w.val = ℓ' →
      Relation.ReflTransGen (contradictionSTCON φ i hi).Adj
        ⟨layer * (2 * φ.flatten.length) + u.val, layer_lt hl u.isLt⟩
        ⟨layer * (2 * φ.flatten.length) + w.val, layer_lt hl w.isLt⟩ := by
  have hstep_adj (a b : Fin (2 * φ.flatten.length))
      (hab : φ.Implies (litOf φ a.val) (litOf φ b.val)) :
      (contradictionSTCON φ i hi).Adj ⟨layer * (2 * φ.flatten.length) + a.val, layer_lt hl a.isLt⟩
        ⟨layer * (2 * φ.flatten.length) + b.val, layer_lt hl b.isLt⟩ := by
    simpa only [STCONInstance.Adj, contradictionSTCON, twoLayerEdge, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Nat.mul_comm layer (2 * φ.flatten.length),
      Nat.mul_add_div (by omega : 0 < 2 * φ.flatten.length), Nat.div_eq_of_lt a.isLt,
      Nat.div_eq_of_lt b.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt,
      eq_self, true_and] using Or.inl (impEdgeAt_complete hw hab)
  induction h with
  | single hab => exact fun u w hu hw' => .single (hstep_adj u w (by rwa [hu, hw']))
  | @tail m ℓ' _ hstep ih =>
    intro u w hu hw'
    have ⟨c, hc, hneg, _, _⟩ := hstep
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (List.mem_flatten.mpr ⟨c, hc, hneg⟩)
    have hmid : litOf φ (2 * j + m.2.toNat) = m :=
      (litOf_two_mul_add hj m.2).trans
        (Prod.ext ((congrArg Prod.fst hj_eq).trans (match m with | (_, _) => rfl)) rfl)
    exact (ih u ⟨2 * j + m.2.toNat, by linarith [Bool.toNat_le m.2]⟩ hu hmid).tail
      (hstep_adj _ w (by rwa [hmid, hw']))

private theorem contradictionSTCON_complete {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 2)
    {i : ℕ} (hi : i < φ.flatten.length)
    (h₁ : Relation.ReflTransGen φ.Implies (φ.flatten[i].1, true) (φ.flatten[i].1, false))
    (h₂ : Relation.ReflTransGen φ.Implies (φ.flatten[i].1, false) (φ.flatten[i].1, true)) :
    contradictionSTCON φ i hi ∈ STCON := by
  have hneg : litOf φ (2 * i) = (φ.flatten[i].1, false) := by simpa using litOf_two_mul_add hi false
  have hp₁ := reach_contradictionSTCON_layer hw hi (layer := 0) (by decide)
    ((Relation.reflTransGen_iff_eq_or_transGen.mp h₁).resolve_left (by simp))
    ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ (litOf_two_mul_add hi true) hneg
  have hp₂ := reach_contradictionSTCON_layer hw hi (layer := 1) (by decide)
    ((Relation.reflTransGen_iff_eq_or_transGen.mp h₂).resolve_left (by simp))
    ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ hneg (litOf_two_mul_add hi true)
  simpa only [mem_STCON, contradictionSTCON, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    using (hp₁.tail (by simp [STCONInstance.Adj, contradictionSTCON, twoLayerEdge])).trans hp₂

/-- The `k`-th `STCON` query for `φ`: query `0` tests for an empty or over-wide clause, and query
`i + 1` (`i < φ.flatten.length`) tests for a contradiction cycle through variable `φ.flatten[i].1`.
-/
private def query (φ : CNF ℕ) (k : ℕ) : STCONInstance :=
  if k = 0 then
    if hasBadClause φ then yesSTCON else noSTCON
  else if hk : k - 1 < φ.flatten.length then
    contradictionSTCON φ (k - 1) hk
  else
    noSTCON

/-! ### Logspace computability of the query family -/

private abbrev encLit : Literal ℕ ↪ List Bool := encProd encNat encBool

@[local fun_prop]
private theorem computableInLogSpace_cnfLength {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} (hf : ComputableInLogSpace f encIn encCNF) :
    ComputableInLogSpace (fun a => (f a).length) encIn encUnary :=
  ComputableInLogSpace.listLength.comp' (hf.congr fun _ => rfl)

@[local fun_prop]
private theorem computableInLogSpace_flatten {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} (hf : ComputableInLogSpace f encIn encCNF) :
    ComputableInLogSpace (fun a => (f a).flatten) encIn (encList encLit) :=
  (ComputableInLogSpace.listFlatten encLit).comp' (hf.congr fun _ => rfl)

@[local fun_prop]
private theorem computableInLogSpace_clauseLength {α : Type} {encIn : α ↪ List Bool}
    {c : α → Clause ℕ} (hc : ComputableInLogSpace c encIn (encList encLit)) :
    ComputableInLogSpace (fun a => (c a).length) encIn encUnary :=
  ComputableInLogSpace.listLength.comp' hc

@[local fun_prop]
private theorem computableInLogSpace_clauseAt {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} {k : α → ℕ}
    (hf : ComputableInLogSpace f encIn encCNF) (hk : ComputableInLogSpace k encIn encUnary) :
    ComputableInLogSpace (fun a => ((f a)[k a]?).getD []) encIn (encList encLit) :=
  (ComputableInLogSpace.optionGetD []).comp'
    (ComputableInLogSpace.getElem?' (hf.congr fun _ => rfl) hk)

@[local fun_prop]
private theorem computableInLogSpace_litAt {α : Type} {encIn : α ↪ List Bool}
    {c : α → Clause ℕ} {k : α → ℕ}
    (hc : ComputableInLogSpace c encIn (encList encLit))
    (hk : ComputableInLogSpace k encIn encUnary) :
    ComputableInLogSpace (fun a => ((c a)[k a]?).getD (0, false)) encIn encLit :=
  (ComputableInLogSpace.optionGetD (0, false)).comp' (ComputableInLogSpace.getElem?' hc hk)

@[local fun_prop]
private theorem computableInLogSpace_litNegate {α : Type} {encIn : α ↪ List Bool}
    {f : α → Literal ℕ} (hf : ComputableInLogSpace f encIn encLit) :
    ComputableInLogSpace (fun a => (f a).negate) encIn encLit := by
  have : (fun a => (f a).negate) = fun a => ((f a).1, !(f a).2) :=
    funext fun a => match f a with | (_, _) => rfl
  rw [this]
  logspace

@[local fun_prop]
private theorem computableInLogSpace_litOf {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} {u : α → ℕ}
    (hf : ComputableInLogSpace f encIn encCNF) (hu : ComputableInLogSpace u encIn encUnary) :
    ComputableInLogSpace (fun a => litOf (f a) (u a)) encIn encLit := by
  logspace [litOf]

@[local fun_prop]
private theorem computableInLogSpace_clauseImplies {α : Type} {encIn : α ↪ List Bool}
    {c : α → Clause ℕ} {ℓ₁ ℓ₂ : α → Literal ℕ}
    (hc : ComputableInLogSpace c encIn (encList encLit))
    (h₁ : ComputableInLogSpace ℓ₁ encIn encLit) (h₂ : ComputableInLogSpace ℓ₂ encIn encLit) :
    ComputableInLogSpace (fun a => clauseImplies (c a) (ℓ₁ a) (ℓ₂ a)) encIn encBool := by
  logspace [clauseImplies]

@[local fun_prop]
private theorem computableInLogSpace_hasBadClause {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} (hf : ComputableInLogSpace f encIn encCNF) :
    ComputableInLogSpace (fun a => hasBadClause (f a)) encIn encBool :=
  ((ComputableInLogSpace.bitsAny id).comp'
    ((by logspace : ComputableInLogSpace (fun φ : CNF ℕ => φ.length) encCNF encUnary)
      |>.mapToBits_range
      (f := fun x : CNF ℕ × ℕ =>
        decide (((x.1[x.2]?).getD []).length = 0) || decide (2 < ((x.1[x.2]?).getD []).length))
      (by logspace))).comp' hf

@[local fun_prop]
private theorem computableInLogSpace_impEdgeAt {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} {u w : α → ℕ}
    (hf : ComputableInLogSpace f encIn encCNF)
    (hu : ComputableInLogSpace u encIn encUnary) (hw : ComputableInLogSpace w encIn encUnary) :
    ComputableInLogSpace (fun a => impEdgeAt (f a) (u a) (w a)) encIn encBool :=
  (((ComputableInLogSpace.bitsAny id).comp'
    ((by logspace : ComputableInLogSpace (fun x : (CNF ℕ × ℕ) × ℕ => x.1.1.length)
        (encProd (encProd encCNF encUnary) encUnary) encUnary).mapToBits_range
      (f := fun y : ((CNF ℕ × ℕ) × ℕ) × ℕ =>
        clauseImplies ((y.1.1.1[y.2]?).getD []) (litOf y.1.1.1 y.1.1.2) (litOf y.1.1.1 y.1.2))
      (by fun_prop))).comp' (by fun_prop : ComputableInLogSpace (fun a => ((f a, u a), w a))
        encIn (encProd (encProd encCNF encUnary) encUnary))).congr_fun fun _ => rfl

@[local fun_prop]
private theorem computableInLogSpace_twoLayerMatrix {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} {i : α → ℕ}
    (hf : ComputableInLogSpace f encIn encCNF) (hi : ComputableInLogSpace i encIn encUnary) :
    ComputableInLogSpace (fun a => twoLayerMatrix (f a) (i a)) encIn encBits :=
  (((by logspace : ComputableInLogSpace (fun x : CNF ℕ × ℕ =>
        (4 * x.1.flatten.length) * (4 * x.1.flatten.length))
      (encProd encCNF encUnary) encUnary).mapToBits_range
      (f := fun y : (CNF ℕ × ℕ) × ℕ => twoLayerEdge y.1.1 y.1.2
        (y.2 / (4 * y.1.1.flatten.length)) (y.2 % (4 * y.1.1.flatten.length)))
      (by logspace [twoLayerEdge])).comp'
    (by fun_prop : ComputableInLogSpace (fun a => (f a, i a))
      encIn (encProd encCNF encUnary))).congr_fun
    fun _ => rfl

private theorem computableInLogSpace_query :
    ComputableInLogSpace (fun x : CNF ℕ × ℕ => query x.1 x.2)
      (encProd encCNF encUnary) encSTCON := by
  have hword : ComputableInLogSpace (fun x : CNF ℕ × ℕ =>
      if x.2 = 0 then if hasBadClause x.1 then yesSTCON.encode else noSTCON.encode
      else if x.2 - 1 < x.1.flatten.length then
        List.replicate (4 * x.1.flatten.length) true ++ ([false] ++
          (List.replicate (2 * (x.2 - 1) + 1) true ++ ([false] ++
            (List.replicate (2 * x.1.flatten.length + (2 * (x.2 - 1) + 1)) true ++ ([false] ++
              twoLayerMatrix x.1 (x.2 - 1))))))
      else noSTCON.encode) (encProd encCNF encUnary) encBits := by logspace
  refine hword.congr fun ⟨φ, k⟩ => ?_
  simp only [query, encSTCON_apply, encBits_apply]
  split_ifs with hk0 hb hlt <;> try rfl
  simp only [STCONInstance.encode, List.singleton_append]
  rw [(contradictionSTCON φ (k - 1) hlt).matrix_eq_map_range (twoLayerEdge φ (k - 1))
    fun _ _ => rfl]
  rfl

private theorem logSpaceDTTReducible_STCON :
    LogSpaceDTTReducible encCNF encSTCON TwoSATᶜ STCON := by
  refine ⟨fun φ => 1 + φ.flatten.length, fun x => query x.1 x.2,
    ⟨by logspace, computableInLogSpace_query⟩, fun φ => ?_⟩
  simp only [Set.mem_compl_iff, notMem_TwoSAT_iff]
  refine ⟨fun h => ?_, fun ⟨k, _, hq⟩ => ?_⟩
  · by_cases hbad : hasBadClause φ = true
    · exact ⟨0, by omega, by simp [query, hbad, yesSTCON_mem]⟩
    · have hnotbad : ¬((∃ c ∈ φ, 2 < c.length) ∨ [] ∈ φ) :=
        fun h' => hbad ((hasBadClause_eq_true_iff φ).mpr h')
      obtain ⟨v, h₁, h₂⟩ : ∃ v, Relation.ReflTransGen φ.Implies (v, true) (v, false) ∧
          Relation.ReflTransGen φ.Implies (v, false) (v, true) := by grind
      rcases Relation.ReflTransGen.cases_head h₁ with heq | ⟨_, ⟨c, hc, hneg, -, -⟩, _⟩
      · simp at heq
      · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp (List.mem_flatten.mpr ⟨c, hc, hneg⟩)
        exact ⟨i + 1, by omega, by
          simpa only [query, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hi, ↓reduceDIte] using contradictionSTCON_complete
              (fun c hc => Nat.le_of_not_lt fun h' => hnotbad (.inl ⟨c, hc, h'⟩)) hi
              (congrArg Prod.fst hi_eq |>.symm ▸ h₁) (congrArg Prod.fst hi_eq |>.symm ▸ h₂)⟩
  · simp only [query] at hq
    split_ifs at hq with hk0 hb hlt <;> try exact absurd hq noSTCON_notMem
    · exact ((hasBadClause_eq_true_iff φ).mp hb).imp id Or.inl
    · exact .inr (.inr ⟨φ.flatten[k - 1].1, contradictionSTCON_sound hlt hq⟩)

end TwoSAT

/-- **The complement of `TwoSAT` is decided in nondeterministic logarithmic space**: one
nondeterministic machine decides it within space logarithmic in the length of the encoding,
every branch halting. -/
theorem TwoSAT.exists_decidesInLogSpace_compl :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : _root_.Turing.MultiTapeNTM k Bool State)
      (c : ℕ), ntm.DecidesInSpace encCNF TwoSATᶜ fun φ =>
        c * (Nat.log2 (encCNF φ).length + 1) :=
  TwoSAT.logSpaceDTTReducible_STCON.mem_NL STCON.mem_NL

end Cslib.Complexity
