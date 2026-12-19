/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
public import Mathlib.Computability.RE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Tactic.PolyTime

/-!
# Recursively enumerable sets

A set is recursively enumerable (`Turing.MultiTapeTM.IsRE`) with respect to an encoding when some
machine with a binary alphabet and finitely many states halts on the encoding of exactly its
elements: the Turing-recognizable sets of [Sipser, Definition 3.5][Sipser2013], with halting in
place of acceptance. They are the right-hand side of `MIP* = RE`, whose
left-hand side is `Cslib.Complexity.MIPStar`.

The machine's run is partial recursive (`Turing.MultiTapeTM.partrec_eval`), so a recursively
enumerable set is recursively enumerable in Mathlib's sense, `REPred`, whenever its encoding is
computable (`Turing.MultiTapeTM.IsRE.rePred`).

## Main definitions

* `Turing.MultiTapeTM.IsRE`: recursive enumerability by the halting of a native machine.

## Main results

* `Turing.MultiTapeTM.isRE_setOf_exists`: the projection `{a | ∃ t, P a t}` of a polynomial-time
  predicate is recursively enumerable.
* `Turing.MultiTapeTM.isRE_haltingProblem`: the native halting problem is recursively enumerable.
* `Turing.MultiTapeTM.IsRE.empty`, `Turing.MultiTapeTM.IsRE.univ`: the empty and universal sets
  are recursively enumerable under every encoding.
* `Turing.MultiTapeTM.exists_desc_of_isRE`,
  `Turing.MultiTapeTM.isRE_of_computableInPolyTime_decider`, `Turing.MultiTapeTM.isRE_union`,
  `Turing.MultiTapeTM.isRE_preimage_of_computableInPolyTime`: universal-description
  characterization and closure of `IsRE` under polynomial-time deciders, binary union, and
  polynomial-time preimages.
* `Turing.MultiTapeTM.IsRE.rePred`, `Turing.MultiTapeTM.IsRE.rePred_bits`: the bridge to Mathlib's
  `REPred`.

## References

* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {α : Type*}

/-- `L` is recursively enumerable with respect to the encoding `enc`: some machine with a binary
alphabet and finitely many states halts on `enc a` exactly when `a ∈ L`. -/
def IsRE (L : Set α) (enc : α ↪ List Bool) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
    ∀ a, a ∈ L ↔ tm.Halts (enc a)

/-- The projection of a polynomial-time predicate, with its witness in unary, is recursively
enumerable: search for the least witness. -/
theorem isRE_setOf_exists {α : Type} {encIn : α ↪ List Bool} {P : α → ℕ → Bool}
    (hP : ComputableInPolyTime (fun p : α × ℕ => P p.1 p.2) (encProd encIn encUnary) encBool) :
    IsRE {a | ∃ t, P a t = true} encIn := by
  obtain ⟨k, State, hfin, tm, _, _, -, h⟩ := exists_unboundedSearch (encOut := encBits)
    (f := fun a t => if P a t then some [] else none) (.ite' hP (.const _) (.const _))
  exact ⟨k, State, hfin, tm, fun a => by rw [h]; simp⟩

/-- **The halting problem is recursively enumerable**: search for a step count at which the
universal simulator reports halting. -/
theorem isRE_haltingProblem : IsRE haltingProblem (encProd encBits encBits) := by
  let P : List Bool × List Bool → ℕ → Bool :=
    fun p t => (Universal.universal (Universal.decodeDesc p.1, p.2.map Universal.eBit, t)).2
  have hP : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => P q.1 q.2)
      (encProd (encProd encBits encBits) encUnary) encBool := by polytime [P]
  exact isRE_setOf_exists hP

/-- The empty set is recursively enumerable under every encoding. -/
theorem IsRE.empty (enc : α ↪ List Bool) : IsRE (∅ : Set α) enc := by
  obtain ⟨k, State, hfin, tm, h⟩ := isRE_setOf_exists (encIn := encBits) (P := fun _ _ => false)
    (.const false)
  exact ⟨k, State, hfin, tm, fun a => by simpa using h (enc a)⟩

/-- The universal set is recursively enumerable under every encoding. -/
theorem IsRE.univ (enc : α ↪ List Bool) : IsRE (Set.univ : Set α) enc := by
  obtain ⟨k, State, hfin, tm, h⟩ := isRE_setOf_exists (encIn := encBits) (P := fun _ _ => true)
    (.const true)
  exact ⟨k, State, hfin, tm, fun a => by simpa using h (enc a)⟩

/-- A set that is recursively enumerable with respect to a computable encoding is recursively
enumerable in Mathlib's sense. -/
theorem IsRE.rePred [Primcodable α] {L : Set α} {enc : α ↪ List Bool} (hL : IsRE L enc)
    (henc : Computable enc) : REPred (· ∈ L) := by
  obtain ⟨k, State, _, tm, h⟩ := hL
  exact ((tm.partrec_eval.comp henc).dom_re).of_eq fun a => by
    rw [dom_eval_iff_halts, ← h]

/-- A language that is recursively enumerable with respect to `encBits` is recursively enumerable
in Mathlib's sense. -/
theorem IsRE.rePred_bits {L : Set (List Bool)} (hL : IsRE L encBits) : REPred (· ∈ L) :=
  hL.rePred Computable.id

/-- Every `IsRE` set is semi-decided by a universal description via `Universal.runWord`. -/
theorem exists_desc_of_isRE {α : Type} {enc : α ↪ List Bool} {L : Set α} (hL : IsRE L enc) :
    ∃ d : Universal.Desc,
      ∀ a, a ∈ L ↔ ∃ u : ℕ, (Universal.runWord d (enc a) u).isSome = true := by
  obtain ⟨_, State, _, tm, htm⟩ := hL
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨Universal.desc eS Universal.eBit tm, fun a => (htm a).trans ⟨fun ⟨u, hu⟩ => ?_, ?_⟩⟩
  · refine ⟨u, ?_⟩
    rw [Universal.runWord_desc_of_halted eS tm hu le_rfl]
    rfl
  · rintro ⟨u, hu⟩
    rw [Universal.runWord_desc] at hu
    split_ifs at hu with h
    · exact ⟨u, h⟩
    · cases hu

/-- Any set decided by a polynomial-time Boolean predicate is recursively enumerable (`IsRE`). -/
theorem isRE_of_computableInPolyTime_decider {α : Type} {enc : α ↪ List Bool}
    {P : α → Bool} (hP : ComputableInPolyTime P enc encBool) :
    IsRE {a : α | P a = true} enc := by
  have hEq : {a : α | P a = true} = {a : α | ∃ _ : ℕ, P a = true} := by
    ext
    simp
  exact hEq ▸ isRE_setOf_exists (hP.comp (ComputableInPolyTime.fst enc encUnary))

/-- Binary union of recursively enumerable sets is recursively enumerable (`IsRE`). -/
theorem isRE_union {α : Type} {enc : α ↪ List Bool} {L₁ L₂ : Set α}
    (h₁ : IsRE L₁ enc) (h₂ : IsRE L₂ enc) : IsRE (L₁ ∪ L₂) enc := by
  obtain ⟨d₁, hd₁⟩ := exists_desc_of_isRE h₁
  obtain ⟨d₂, hd₂⟩ := exists_desc_of_isRE h₂
  have _ : ComputableInPolyTime (fun q : α × ℕ => enc q.1) (encProd enc encUnary) encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst enc encUnary)
  have hEq : L₁ ∪ L₂ = {a : α | ∃ u : ℕ,
      ((Universal.runWord d₁ (enc a) u).isSome ||
        (Universal.runWord d₂ (enc a) u).isSome) = true} := by
    ext a
    simp only [Set.mem_union, Set.mem_ofPred_eq, hd₁, hd₂, Bool.or_eq_true, exists_or]
  exact hEq ▸ isRE_setOf_exists (by polytime)

/-- Preimage of a recursively enumerable set under a polynomial-time function is `IsRE`. -/
theorem isRE_preimage_of_computableInPolyTime {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} {L : Set β}
    (hf : ComputableInPolyTime f encA encB) (hL : IsRE L encB) :
    IsRE {a : α | f a ∈ L} encA := by
  obtain ⟨d, hd⟩ := exists_desc_of_isRE hL
  have _ : ComputableInPolyTime (fun q : α × ℕ => encB (f q.1))
      (encProd encA encUnary) encBits :=
    ComputableInPolyTime.encoding_comp (hf.comp (ComputableInPolyTime.fst encA encUnary))
  have hEq : {a : α | f a ∈ L} =
      {a : α | ∃ u : ℕ, (Universal.runWord d (encB (f a)) u).isSome = true} := by
    ext a
    exact hd (f a)
  exact hEq ▸ isRE_setOf_exists (by polytime)

end Turing.MultiTapeTM
