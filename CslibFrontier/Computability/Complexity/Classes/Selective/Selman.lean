/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP.WitnessTree
public import CslibFrontier.Computability.Complexity.Classes.Selective
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.LeftSet
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Self-reducible and NP-hard P-selective sets: Selman's theorem

If a problem `A` has a binary witness tree `T : Cslib.Complexity.WitnessTree enc A` whose prefix
set `T.prefixSet` is P-selective, then `A ∈ P`
(`Cslib.Complexity.WitnessTree.mem_P_of_prefixSet_mem_PSel`). In particular, if `T.prefixSet`
reduces in polynomial time to `A` (disjunctive prefix self-reducibility) and `A` is P-selective,
then `A ∈ P` (`Cslib.Complexity.WitnessTree.mem_P_of_mem_PSel`). Starting from the empty prefix,
the procedure asks a Boolean selector for `T.prefixSet` to choose between `u ++ [true]` and
`u ++ [false]` at each of the `T.len x` depths; whenever `u` extends to a witness, at least one
child does, so the chosen child still extends to a witness, and `T.verify` checks the leaf.

Since `SAT.witnessTree.prefixSet` reduces to `SAT`
(`Cslib.Complexity.SAT.witnessTree_prefixSet_polyTimeReducible_SAT`), a P-selective `SAT` lies in
`P` (`Cslib.Complexity.SAT.mem_P_of_mem_PSel`), giving Selman's theorem: if some `NP`-hard set is
P-selective, then `P = NP` (`Cslib.Complexity.NPHard.P_eq_NP_of_mem_PSel`) [Selman1979]; see also
[Hemaspaandra and Torenvliet][HemaspaandraTorenvliet2003].

## Main results

* `Cslib.Complexity.WitnessTree.mem_P_of_prefixSet_mem_PSel`: a witness tree with a P-selective
  prefix set defines a problem in `P`.
* `Cslib.Complexity.WitnessTree.mem_P_of_mem_PSel`: a prefix self-reducible P-selective problem is
  in `P`.
* `Cslib.Complexity.SAT.mem_P_of_mem_PSel`: if `SAT` is P-selective, it is in `P`.
* `Cslib.Complexity.SAT.mem_PSel_iff_mem_P`: `SAT` is P-selective exactly when it is in `P`.
* `Cslib.Complexity.NPHard.P_eq_NP_of_mem_PSel`: **Selman's theorem**, a P-selective `NP`-hard
  set gives `P = NP` for every encoding.
* `Cslib.Complexity.NPComplete.mem_PSel_iff`: an `NP`-complete set is P-selective exactly when
  `P = NP`.

## References

* [A. L. Selman, *P-selective sets, tally languages, and the behavior of polynomial time
  reducibilities on NP*][Selman1979]
* [L. A. Hemaspaandra and L. Torenvliet, *Theory of Semi-Feasible
  Algorithms*][HemaspaandraTorenvliet2003]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace WitnessTree

/-- One-bit prefix walk guided by a Boolean selector `g` on `T.prefixSet`: at each step, extend
the prefix `u` by `true` if `g` selects `(x, u ++ [true])` over `(x, u ++ [false])`, and by
`false` otherwise. -/
private def selectSearch {α : Type} (len : α → ℕ)
    (g : (α × List Bool) × (α × List Bool) → Bool) (x : α) : List Bool :=
  (fun u => u ++ [g ((x, u ++ [true]), (x, u ++ [false]))])^[len x] []

/-- **A witness tree with a P-selective prefix set defines a problem in `P`:** walk down the
binary witness tree using a Boolean selector to choose between the `true` and `false` children at
each depth, and check the resulting leaf with `T.verify`. -/
theorem mem_P_of_prefixSet_mem_PSel {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (T : WitnessTree enc A) (h : T.prefixSet ∈ PSel (encPair enc encBits)) : A ∈ P enc := by
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 h
  let step (x : α) (u : List Bool) : List Bool :=
    u ++ [g ((x, u ++ [true]), (x, u ++ [false]))]
  have hstep : ComputableInPolyTime (fun p : α × List Bool => step p.1 p.2)
      (encPair enc encBits) encBits := by
    have hbit : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
      ComputableInPolyTime.of_finite _
    have htrue : ComputableInPolyTime (fun p : α × List Bool => (p.1, p.2 ++ [true]))
        (encPair enc encBits) (encPair enc encBits) := by fun_prop
    have hfalse : ComputableInPolyTime (fun p : α × List Bool => (p.1, p.2 ++ [false]))
        (encPair enc encBits) (encPair enc encBits) := by fun_prop
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd enc encBits)
      (hbit.comp (hg.comp (htrue.prod hfalse)))
  have hlen_iter : ∀ x i, ((step x)^[i] []).length = i := fun x i => by
    induction i with
    | zero => rfl
    | succ i ih => simp [Function.iterate_succ_apply', step, ih]
  have hsearch : ComputableInPolyTime (selectSearch T.len g) enc encBits :=
    ComputableInPolyTime.iterateWith (par := id) (count := T.len) (init := fun _ => [])
      (step := step) .id' T.len_polytime (.const []) hstep T.len_polytime.polyBounded
      fun x i hi => by simpa [encBits_apply, hlen_iter x i] using hi
  refine ⟨fun x => T.verify (x, selectSearch T.len g x),
    T.verify_polytime.comp (ComputableInPolyTime.id'.prod hsearch), fun x => ?_⟩
  have hinv : ∀ i ≤ T.len x, x ∈ A → (x, (step x)^[i] []) ∈ T.prefixSet := by
    intro i hi hx
    induction i with
    | zero =>
      obtain ⟨w, hw, hV⟩ := (T.mem_iff x).1 hx
      exact ⟨Nat.zero_le _, w, hw, hV, List.nil_prefix⟩
    | succ i ih =>
      have hu := ih (Nat.le_of_succ_le hi)
      have hult : ((step x)^[i] []).length < T.len x := by rw [hlen_iter]; exact hi
      obtain ⟨_ | _, hb⟩ := T.exists_child_mem_prefixSet hu hult
      · have hpick := hsel (x, (step x)^[i] [] ++ [true]) (x, (step x)^[i] [] ++ [false]) (.inr hb)
        rw [Function.iterate_succ_apply']
        dsimp only [step]
        cases hgb : g ((x, (step x)^[i] [] ++ [true]), (x, (step x)^[i] [] ++ [false])) <;>
          simpa [hgb] using hpick
      · have hpick := hsel (x, (step x)^[i] [] ++ [true]) (x, (step x)^[i] [] ++ [false]) (.inl hb)
        rw [Function.iterate_succ_apply']
        dsimp only [step]
        cases hgb : g ((x, (step x)^[i] [] ++ [true]), (x, (step x)^[i] [] ++ [false])) <;>
          simpa [hgb] using hpick
  refine ⟨fun hx => ?_, fun hV => (T.mem_iff x).2 ⟨selectSearch T.len g x, hlen_iter x _, hV⟩⟩
  obtain ⟨-, w, hw, hV, t, ht⟩ := hinv (T.len x) le_rfl hx
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
    have := congrArg List.length ht
    simp only [List.length_append, hlen_iter, hw] at this
    omega)
  have heq : selectSearch T.len g x = w := by simpa [selectSearch, ht0] using ht
  simpa [heq] using hV

/-- **A prefix self-reducible P-selective problem is in `P`**: when `T.prefixSet` reduces in
polynomial time to `A` and `A ∈ PSel`, `T.prefixSet` is P-selective and `T` decides `A`. -/
theorem mem_P_of_mem_PSel {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (T : WitnessTree enc A)
    (hred : PolyTimeReducible (encPair enc encBits) enc T.prefixSet A) (h : A ∈ PSel enc) :
    A ∈ P enc :=
  T.mem_P_of_prefixSet_mem_PSel (hred.mem_PSel h)

end WitnessTree

namespace SAT

/-- **A P-selective `SAT` is in `P`**: `SAT.witnessTree.prefixSet` reduces to `SAT`, so the
prefix-selector search decides `SAT`. -/
theorem mem_P_of_mem_PSel (h : SAT ∈ PSel encCNF) : SAT ∈ P encCNF :=
  witnessTree.mem_P_of_mem_PSel witnessTree_prefixSet_polyTimeReducible_SAT h

/-- `SAT` is P-selective exactly when it is in `P`. -/
theorem mem_PSel_iff_mem_P : SAT ∈ PSel encCNF ↔ SAT ∈ P encCNF :=
  ⟨mem_P_of_mem_PSel, fun h => P_subset_PSel h⟩

end SAT

/-- **Selman's theorem.** If an `NP`-hard set is P-selective, then `P = NP`, for every encoding of
instances: `SAT` reduces to it, so `SAT` is P-selective and hence in `P` [Selman1979]. -/
theorem NPHard.P_eq_NP_of_mem_PSel {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hB : NPHard encB B) (h : B ∈ PSel encB) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P
    (SAT.mem_P_of_mem_PSel ((hB encCNF SAT SAT.mem_NP).mem_PSel h)) enc

/-- **An `NP`-complete set is P-selective exactly when `P = NP`**, for every encoding of
instances. -/
theorem NPComplete.mem_PSel_iff {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hB : NPComplete encB B) :
    B ∈ PSel encB ↔ ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc :=
  ⟨fun h _ enc => NPHard.P_eq_NP_of_mem_PSel hB.2 h enc,
    fun h => P_subset_PSel (h encB ▸ hB.1)⟩

end Cslib.Complexity
