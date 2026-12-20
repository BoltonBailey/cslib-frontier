/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure.Converse
public import CslibFrontier.Logics.FirstOrder.Ordered.DeterministicTransitiveClosure
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Ordered.Parity
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.DeterministicTransitiveClosure
import CslibFrontier.Logics.FirstOrder.Operator.DeterministicTransitiveClosure.Tuple
import CslibFrontier.Logics.FirstOrder.Ordered.Successor

/-!
# Deterministic logarithmic space in FO(DTC)

On the library's canonically ordered finite structures, every query whose source-only encoded
language belongs to native `L` is defined by one FO(DTC) sentence.

The sentence is the acceptance sentence of the NL ⊆ FO(TC) construction
(`ConfigurationGraph.acceptanceSentence`), read with deterministic closure. A deterministic
machine has at most one successor at every register tuple, with no validity guard
(`rightUnique_registerStep_fin`): the halting tag allows only the tuple itself, and otherwise the
observed state and symbols fix the action. On such a relation the deterministic reduct is the
relation itself, so deterministic closure of `stepFormula` is its closure, and the NL proof applies
through `exists_sentence_of_decidesInSpace` with the deterministic reduct as closure transform.
For a nondeterministic machine the two readings differ: a configuration with two successors has
none in the deterministic reduct.

## Main results

* `Cslib.Complexity.ConfigurationGraph.realize_acceptanceSentence_dtc`: under deterministic
  closure, the acceptance sentence of a deterministic machine holds exactly when it accepts.
* `Cslib.Logic.FO.Ordered.DTCDefinable.of_encodedLanguage_mem_L`: L ⊆ FO(DTC).
* `Cslib.Logic.FO.Ordered.dtcDefinable_iff_encodedLanguage_mem_L`: FO(DTC) captures L, with
  the converse inclusion `DTCDefinable.encodedLanguage_mem_L`.
* `Cslib.Logic.FO.Ordered.dtcDefinable_even_card`: even cardinality of any unary input relation
  is definable by one `FO(DTC)` sentence on canonically ordered finite structures.
* `Cslib.Logic.FO.Ordered.exists_dtcDefinable_not_foDefinable`: unconditional separation
  **`FO(DTC) ⊄ FO`** on canonically ordered finite structures over a finite relational
  vocabulary.

## References

* [N. Immerman, *Languages That Capture Complexity Classes*, Theorem 4.2][Immerman1987]:
  L is the class of queries definable in FO(DTC) on ordered structures. As for NL, an
  instantaneous description is coded by a fixed tuple of variables; for a deterministic machine
  its successor relation is functional, so its deterministic closure is its closure.
-/

public section

open FirstOrder Language Turing Cslib.Turing Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered
open Turing.MultiTapeNTM.ConfigurationGraph

namespace Cslib.Complexity.ConfigurationGraph

variable {L : Language} {k : ℕ} {State : Type} [Fintype State] {N : ℕ} [Fact (2 ≤ N)]
  [L.Structure (Fin N)]

/-- **Deterministic closure decides acceptance of a deterministic machine**: on a universe `Fin N`
that contains the input length and every register of every reachable configuration, the
acceptance sentence read with deterministic closure holds exactly when the machine accepts. -/
theorem realize_acceptanceSentence_dtc
    {inputFormula : Option Bool → (language L).Formula (Fin 1)}
    {lengthFormula : (language L).Formula (Fin 1)} {w : List Bool}
    (hinput : ∀ s (a : Fin N), (inputFormula s).Realize ![a] ↔ inputAt w a.val = s)
    (hlen : ∀ a : Fin N, lengthFormula.Realize ![a] ↔ w.length = a.val) (hn : w.length < N)
    (tm : MultiTapeTM k Bool State)
    (hfit : ∀ v, Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep (tm.toMultiTapeNTM.initView w) v →
      Fits N (registers v)) :
    (acceptanceSentence L inputFormula lengthFormula tm.toMultiTapeNTM).Realize (M := Fin N)
        DTC.interpretation ScopedEnv.empty Empty.elim ↔ tm.toMultiTapeNTM.Accepts w := by
  rw [DTC.interpretation_eq_closureBy]
  exact realize_acceptanceSentence_closureBy DTC.transports_deterministicReduct hinput hlen hn
    tm.toMultiTapeNTM
    (DTC.deterministicReduct_eq_self (rightUnique_registerStep_fin tm.deterministic)) hfit

end Cslib.Complexity.ConfigurationGraph

namespace Cslib.Logic.FO.Ordered

open Cslib.Complexity Cslib.Complexity.ConfigurationGraph

/-- **L ⊆ FO(DTC)** on canonically ordered structures: a query whose source-only encoded language
is decided by a native deterministic logarithmic-space machine is defined by one FO(DTC)
sentence. -/
theorem DTCDefinable.of_encodedLanguage_mem_L {L : Language} [L.IsRelational]
    (v : Vocabulary L) {K : Query L} (hK : K.encodedLanguage v ∈ Complexity.L encStructure) :
    DTCDefinable K := by
  obtain ⟨f, ⟨_, _, _, State, _, tm, htm⟩, hA⟩ := hK
  let _ := Fintype.ofFinite State
  obtain ⟨φ, -, hφ⟩ := exists_sentence_of_decidesInSpace v DTC.transports_deterministicReduct
    (htm.decidesInSpace hA) fun _ _ =>
      DTC.deterministicReduct_eq_self (rightUnique_registerStep_fin tm.deterministic)
  exact ⟨φ, hφ⟩

/-- **FO(DTC) captures L** ([Immerman1987], Theorem 4.2): a single FO(DTC) sentence defines an
ordered query exactly when its source-only language is in native deterministic logarithmic
space. -/
theorem dtcDefinable_iff_encodedLanguage_mem_L {L : Language} [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    DTCDefinable K ↔ K.encodedLanguage v ∈ Complexity.L encStructure :=
  ⟨fun h => h.encodedLanguage_mem_L v, DTCDefinable.of_encodedLanguage_mem_L v⟩

/-! ### Unconditional separation `FO(DTC) ⊄ FO` via unary-relation parity -/

private def unaryRelAtom {L : Language} {α : Type} (P : L.Relations 1)
    (t : (language L).Term α) : (language L).Formula α :=
  Relations.formula ((LHom.sumInl : L →ᴸ language L).onRelation P) ![t]

private theorem realize_unaryRelAtom {L : Language} {α : Type} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] (P : L.Relations 1) (t : (language L).Term α) (v : α → Fin n) :
    (unaryRelAtom P t).Realize v ↔ Language.Structure.RelMap P ![t.realize v] := by
  simp only [unaryRelAtom, Formula.realize_rel]
  rw [show (fun i : Fin 1 => ((![t] : Fin 1 → (language L).Term α) i).realize v) =
      ![t.realize v] from funext (Fin.forall_fin_one.2 rfl)]
  rfl

private noncomputable def parityStepFO {L : Language} (P : L.Relations 1) :
    (language L).Formula (Empty ⊕ Fin (2 * 2)) :=
  let b : (language L).Term (Empty ⊕ Fin (2 * 2)) := .var (.inr ⟨1, by decide⟩)
  let x' : (language L).Term (Empty ⊕ Fin (2 * 2)) := .var (.inr ⟨2, by decide⟩)
  let b' : (language L).Term (Empty ⊕ Fin (2 * 2)) := .var (.inr ⟨3, by decide⟩)
  let z := Ordered.zero L
  let o := Ordered.one L
  (Ordered.successor L).relabel ![Sum.inr ⟨0, by decide⟩, Sum.inr ⟨2, by decide⟩] ⊓
    (((unaryRelAtom P x') ⊓ (((b.equal z) ⊓ (b'.equal o)) ⊔ ((b.equal o) ⊓ (b'.equal z)))) ⊔
     ((unaryRelAtom P x').not ⊓ (b'.equal b)))

private def zeroM {L : Language} (M : Structure L) : M :=
  ⟨0, lt_of_lt_of_le Nat.zero_lt_two M.size_ge_two⟩

private def oneM {L : Language} (M : Structure L) : M :=
  ⟨1, lt_of_lt_of_le Nat.one_lt_two M.size_ge_two⟩

private noncomputable def prefixRel {L : Language} (P : L.Relations 1) (M : Structure L)
    (k : ℕ) : Finset M :=
  letI := Classical.decPred (fun i : M => Language.Structure.RelMap P ![i])
  Finset.univ.filter fun i : M => i.val ≤ k ∧ Language.Structure.RelMap P ![i]

private def parityStepRel {L : Language} (P : L.Relations 1) (M : Structure L)
    (u v : Fin 2 → M) : Prop :=
  (v 0).val = (u 0).val + 1 ∧
    ((Language.Structure.RelMap P ![v 0] ∧
      ((u 1 = zeroM M ∧ v 1 = oneM M) ∨ (u 1 = oneM M ∧ v 1 = zeroM M))) ∨
     (¬ Language.Structure.RelMap P ![v 0] ∧ v 1 = u 1))

private theorem realize_parityStepFO {L : Language} (P : L.Relations 1) (M : Structure L)
    (u v : Fin 2 → M) :
    (parityStepFO P).Realize (Sum.elim Empty.elim (TC.pair u v)) ↔ parityStepRel P M u v := by
  simp only [parityStepFO, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_relabel, Ordered.realize_successor, realize_unaryRelAtom, Term.equal,
    Term.realize_var, Sum.elim_inr, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private theorem rightUnique_parityStepRel {L : Language} (P : L.Relations 1) (M : Structure L) :
    Relator.RightUnique (parityStepRel P M) := fun _ v₁ v₂ h₁ h₂ => by
  have h0 : v₁ 0 = v₂ 0 := Fin.ext (h₁.1.trans h₂.1.symm)
  have h01 : zeroM M ≠ oneM M := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hP : Language.Structure.RelMap P ![v₁ 0] ↔ Language.Structure.RelMap P ![v₂ 0] :=
    h0 ▸ Iff.rfl
  exact funext (Fin.forall_fin_two.2 ⟨h0, by grind [parityStepRel]⟩)

private noncomputable def prefixParityBit {L : Language} (P : L.Relations 1) (M : Structure L)
    (k : ℕ) : M :=
  if Even (prefixRel P M k).card then zeroM M else oneM M

private theorem prefixParityBit_zero {L : Language} (P : L.Relations 1) (M : Structure L) :
    letI := Classical.dec (Language.Structure.RelMap P ![zeroM M])
    prefixParityBit P M 0 = if Language.Structure.RelMap P ![zeroM M] then oneM M else zeroM M := by
  classical
  have hsub : prefixRel P M 0 =
      Finset.filter (fun i : M => Language.Structure.RelMap P ![i]) {zeroM M} :=
    Finset.ext fun _ => by
      simp only [prefixRel, zeroM, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff, Nat.le_zero]
  simp only [prefixParityBit, hsub, Finset.filter_singleton]
  by_cases hP : Language.Structure.RelMap P ![zeroM M] <;> simp [hP]

private theorem parityStepRel_prefixParityBit {L : Language} (P : L.Relations 1) (M : Structure L)
    {k : ℕ} (hk : k + 1 < M.size) :
    parityStepRel P M ![⟨k, Nat.lt_of_succ_lt hk⟩, prefixParityBit P M k]
      ![⟨k + 1, hk⟩, prefixParityBit P M (k + 1)] := by
  classical
  let x' : M := ⟨k + 1, hk⟩
  refine ⟨rfl, ?_⟩
  have hstep (i : M) : i ∈ prefixRel P M (k + 1) ↔
      (i = x' ∧ Language.Structure.RelMap P ![x']) ∨ i ∈ prefixRel P M k := by
    by_cases hix : i = x'
    · subst hix
      simp only [prefixRel, Finset.mem_filter, Finset.mem_univ, true_and, x', le_refl,
        Nat.not_succ_le_self, false_and, or_false]
    · simp only [prefixRel, Finset.mem_filter, Finset.mem_univ, true_and, hix, false_and,
        false_or, Nat.le_succ_iff, show i.val ≠ k + 1 from fun h => hix (Fin.ext h), or_false]
  by_cases hP : Language.Structure.RelMap P ![x']
  · have hs' : prefixRel P M (k + 1) = insert x' (prefixRel P M k) :=
      Finset.ext fun i => by simpa only [Finset.mem_insert, hP, and_true] using hstep i
    have hcard : (prefixRel P M (k + 1)).card = (prefixRel P M k).card + 1 :=
      hs' ▸ Finset.card_insert_of_notMem fun h =>
        Nat.not_succ_le_self k (Finset.mem_filter.1 h).2.1
    refine Or.inl ⟨hP, ?_⟩
    simp only [Matrix.cons_val_one, prefixParityBit, hcard, Nat.even_add_one]
    split_ifs <;> tauto
  · exact Or.inr ⟨hP, by simp only [Matrix.cons_val_one, prefixParityBit,
      Finset.ext fun i => by simpa only [hP, and_false, false_or] using hstep i]⟩

/-- **Even cardinality of any unary input relation is `FO(DTC)`-definable** on canonically ordered
finite structures: a deterministic two-variable closure scans positions `0, 1, …, max` while
toggling a parity bit `{0, 1}` whenever `P` holds. -/
theorem dtcDefinable_even_card {L : Language} (P : L.Relations 1) :
    DTCDefinable
      {M : Structure L | Even (Nat.card {x : M // Language.Structure.RelMap P ![x]})} := by
  let tcFrom (b0 : (language L).Term Empty) : Operator.Formula (language L) TC.shape [] Empty :=
    TC.tc (.ofFO (parityStepFO P)) (TC.pair ![Ordered.zero L, b0] ![Ordered.max L, Ordered.zero L])
  let p0 : Operator.Formula _ TC.shape [] Empty := .ofFO (unaryRelAtom P (Ordered.zero L))
  refine ⟨.neg (.conj (.neg (.conj p0 (tcFrom (Ordered.one L))))
      (.neg (.conj (.neg p0) (tcFrom (Ordered.zero L))))), fun M => ?_⟩
  classical
  have hz : (Ordered.zero L).realize (Empty.elim : Empty → M) = zeroM M :=
    Fin.ext (Ordered.realize_zero_val _)
  have htc_realize (b0 : (language L).Term Empty) :
      (tcFrom b0).Realize (M := M) DTC.interpretation ScopedEnv.empty Empty.elim ↔
        Relation.ReflTransGen (parityStepRel P M)
          ![zeroM M, b0.realize Empty.elim] ![M.maxElem, zeroM M] := by
    rw [DTC.realize_tc_pair]
    refine iff_of_eq (congr (congr (congrArg Relation.ReflTransGen ?_)
      (funext (Fin.forall_fin_two.2 ⟨hz, rfl⟩)))
      (funext (Fin.forall_fin_two.2 ⟨Fin.ext (Ordered.realize_max_val _), hz⟩)))
    convert DTC.deterministicReduct_eq_self (rightUnique_parityStepRel P M)
    exact realize_parityStepFO P M _ _
  have hreach_all : ∀ k (hk : k < M.size), Relation.ReflTransGen (parityStepRel P M)
      ![zeroM M, prefixParityBit P M 0] ![⟨k, hk⟩, prefixParityBit P M k] :=
    fun k => Nat.rec (fun _ => .refl)
      (fun k ih hk => (ih (Nat.lt_of_succ_lt hk)).tail (parityStepRel_prefixParityBit P M hk)) k
  have hreach_unique : ∀ v, Relation.ReflTransGen (parityStepRel P M)
      ![zeroM M, prefixParityBit P M 0] v → v 1 = prefixParityBit P M (v 0).val := fun v hv => by
    induction hv with
    | refl => rfl
    | @tail w w' _ hstep ih =>
      have hdet := rightUnique_parityStepRel P M
        ((funext (Fin.forall_fin_two.2 ⟨rfl, ih⟩) : w = ![w 0, prefixParityBit P M (w 0).val]) ▸
          hstep) (parityStepRel_prefixParityBit P M (hstep.1 ▸ (w' 0).isLt))
      exact hstep.1 ▸ congrFun hdet 1
  suffices h : Even (prefixRel P M (M.size - 1)).card ↔
      Relation.ReflTransGen (parityStepRel P M)
        ![zeroM M, prefixParityBit P M 0] ![M.maxElem, zeroM M] by
    rw [Set.mem_ofPred_eq, Nat.card_eq_fintype_card, Fintype.card_subtype,
      show Finset.univ.filter (fun x : M => Language.Structure.RelMap P ![x]) =
        prefixRel P M (M.size - 1) from Finset.ext fun i => by
          simpa only [prefixRel, Finset.mem_filter, Finset.mem_univ, true_and] using
            (and_iff_right (Nat.le_sub_one_of_lt i.isLt)).symm, h]
    simp only [Operator.Formula.realize_neg, Operator.Formula.realize_conj, not_and,
      htc_realize, p0, Operator.Formula.realize_ofFO, realize_unaryRelAtom, prefixParityBit_zero,
      hz, show (Ordered.one L).realize (Empty.elim : Empty → M) = oneM M from
        Fin.ext (Ordered.realize_one_val _)]
    by_cases hP : Language.Structure.RelMap P ![zeroM M] <;> simp [hP]
  exact ⟨fun heven => by
      simpa only [Structure.maxElem, prefixParityBit, ite_eq_left heven] using
        hreach_all (M.size - 1) M.maxElem.isLt,
    fun hreach => by_contra fun hodd =>
      Nat.zero_ne_one (congrArg Fin.val ((hreach_unique ![M.maxElem, zeroM M] hreach).trans
        (ite_eq_right hodd)))⟩

/-- **Unconditional ordered `FO(DTC) ⊄ FO` separation**: there exist a finite relational language
`L` (equipped with an explicit vocabulary `Vocabulary L`) and an ordered query `K` — even
cardinality of a unary input relation — that is definable in `FO(DTC)`
(`Cslib.Logic.FO.Ordered.dtcDefinable_even_card`) yet not definable in canonical ordered
first-order logic (`Cslib.Circuits.Boolean.ModelChecking.Ordered.not_definable_even_card`). -/
theorem exists_dtcDefinable_not_foDefinable :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (_ : Vocabulary L) (K : Query L),
      DTCDefinable K ∧ ¬ Ordered.Definable K := by
  let L : Language.{0, 0} := ⟨fun _ => PEmpty, fun r => PLift (1 = r)⟩
  let _ : L.IsRelational := fun _ => ⟨PEmpty.elim⟩
  let v : Vocabulary L :=
    ⟨1, ⟨fun _ => ⟨1, ⟨rfl⟩⟩, fun _ => 0, fun i => Fin.ext (by omega),
      fun ⟨_, ⟨rfl⟩⟩ => rfl⟩⟩
  let _ : Finite (Σ l, L.Relations l) := Finite.of_equiv (Fin v.count) v.symbol
  let P : L.Relations 1 := ⟨rfl⟩
  exact ⟨L, inferInstance, v,
    {M : Structure L | Even (Nat.card {x : M // Language.Structure.RelMap (L := L) P ![x]})},
    dtcDefinable_even_card (L := L) P,
    Cslib.Circuits.Boolean.ModelChecking.Ordered.not_definable_even_card (L := L) P⟩

end Cslib.Logic.FO.Ordered
