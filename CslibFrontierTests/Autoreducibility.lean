/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Reduction.Mitoticity.Splitting
import CslibFrontier.Computability.Complexity.Reduction.Nontrivial

/-! Tests for resource-bounded autoreducibility, mitoticity, `NP`-hardness nontriviality, and
conditional `NP`-complete splitting: singleton, co-singleton, empty, and universal obstructions,
concrete autoreducible, mitotic, and splitting witnesses, hierarchy projections, and `module`-mode
private-import encapsulation. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Autoreducibility

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Non-trivial language in `P` is many-one autoreducible -/

private def headTrueSet : Set (List Bool) :=
  {w : List Bool | w.headD false = true}

private theorem headTrueSet_mem_P : headTrueSet ∈ P encBits :=
  ⟨fun w => w.headD false, by fun_prop, fun _ => Iff.rfl⟩

private theorem headTrueSet_polyTimeManyOneAutoreducible :
    PolyTimeManyOneAutoreducible encBits headTrueSet :=
  PolyTimeManyOneAutoreducible.of_two_mem_two_notMem headTrueSet_mem_P
    (y₀ := [true]) (y₁ := [true, false]) rfl rfl (by decide)
    (n₀ := []) (n₁ := [false]) (fun h => by cases h) (fun h => by cases h) (by decide)

example : PolyTimeManyOneAutoreducible encBits headTrueSet :=
  headTrueSet_polyTimeManyOneAutoreducible

example : PolyTimeManyOneMitotic encBits headTrueSet :=
  (polyTimeManyOneAutoreducible_iff_polyTimeManyOneMitotic
    (n₀ := []) (n₁ := [false]) (fun h => by cases h) (fun h => by cases h) (by decide)).mp
    headTrueSet_polyTimeManyOneAutoreducible

-- `Set.univ` over `List Bool` is polynomial-time many-one autoreducible yet not mitotic, showing
-- sharpness of the nonempty-complement hypothesis.
example :
    PolyTimeManyOneAutoreducible encBits (Set.univ : Set (List Bool)) ∧
    ¬ PolyTimeManyOneMitotic encBits (Set.univ : Set (List Bool)) := by
  refine ⟨⟨fun w => false :: w, ⟨by fun_prop, fun w h => ?_⟩, fun _ => Iff.rfl⟩,
    not_polyTimeManyOneMitotic_univ⟩
  have := congrArg List.length h
  simp at this

/-! ### Concrete polynomial-time many-one mitotic set and separations -/

/-- `{[]}ᶜ` is polynomial-time many-one mitotic, split by `headTrueSet`. Both halves `{w | w ≠ [] ∧
w.headD false = true}` and `{w | w ≠ [] ∧ w.headD false = false}` are non-empty and non-universal
sets in `P`, so both are mutually polynomial-time reducible to `{[]}ᶜ`. -/
theorem coSingleton_mitotic : PolyTimeManyOneMitotic encBits ({[]}ᶜ : Set (List Bool)) :=
  ⟨headTrueSet, headTrueSet_mem_P,
    ⟨⟨fun w => if w.isEmpty then [] else [true], by fun_prop,
       fun w => by cases w <;> simp [headTrueSet]⟩,
     ⟨fun w => if w.headD false then [true] else [],
       (show ComputableInPolyTime (fun w => w.headD false) encBits encBool by fun_prop).ite
         (.const [true]) (.const []),
       fun w => by rcases w with _ | ⟨_ | _, _⟩ <;> simp [headTrueSet]⟩⟩,
    ⟨⟨fun w => if w.isEmpty then [] else [false], by fun_prop,
       fun w => by cases w <;> simp [headTrueSet]⟩,
     ⟨fun w => if !w.isEmpty && !w.headD false then [true] else [], by fun_prop,
       fun w => by rcases w with _ | ⟨_ | _, _⟩ <;> simp [headTrueSet]⟩⟩⟩

-- `{[]}ᶜ` witnesses that polynomial-time many-one mitoticity (and DTT / PTT / 1-tt / btt / tt
-- autoreducibility) does not imply polynomial-time or log-space many-one autoreducibility.
example :
    ∃ A : Set (List Bool),
      PolyTimeManyOneMitotic encBits A ∧
      PolyTimeDTTAutoreducible encBits A ∧
      PolyTimePTTAutoreducible encBits A ∧
      PolyTimeKTruthTableAutoreducible 2 encBits A ∧
      ¬ PolyTimeManyOneAutoreducible encBits A ∧
      ¬ LogSpaceManyOneAutoreducible encBits A :=
  ⟨{[]}ᶜ,
    coSingleton_mitotic,
    coSingleton_mitotic.polyTimeDTTMitotic.polyTimeDTTAutoreducible,
    coSingleton_mitotic.polyTimeDTTMitotic.polyTimePTTMitotic.polyTimePTTAutoreducible,
    (coSingleton_mitotic.polyTimeKTruthTableMitotic_one.mono
      (by decide : 1 ≤ 2)).polyTimeKTruthTableAutoreducible,
    not_polyTimeManyOneAutoreducible_compl_singleton [],
    not_logSpaceManyOneAutoreducible_compl_singleton []⟩

-- `{[]}` witnesses that 1-tt, btt, tt, and CTT autoreducibility do not imply polynomial-time or
-- log-space many-one autoreducibility.
example :
    ∃ A : Set (List Bool),
      PolyTimeKTruthTableAutoreducible 1 encBits A ∧
      PolyTimeBTTAutoreducible encBits A ∧
      PolyTimeTruthTableAutoreducible encBits A ∧
      PolyTimeCTTAutoreducible encBits A ∧
      ¬ PolyTimeManyOneAutoreducible encBits A ∧
      ¬ LogSpaceManyOneAutoreducible encBits A :=
  ⟨{[]},
    by simpa using coSingleton_mitotic.polyTimeKTruthTableAutoreducible_one.compl,
    by simpa using coSingleton_mitotic.polyTimeBTTAutoreducible.compl,
    by simpa using coSingleton_mitotic.polyTimeTruthTableAutoreducible.compl,
    by
      simpa using polyTimeDTTAutoreducible_iff_polyTimeCTTAutoreducible_compl.mp
        coSingleton_mitotic.polyTimeDTTAutoreducible,
    not_polyTimeManyOneAutoreducible_singleton [],
    not_logSpaceManyOneAutoreducible_singleton []⟩

-- `{[]}` is neither polynomial-time many-one autoreducible nor polynomial-time many-one mitotic.
example :
    ¬ PolyTimeManyOneAutoreducible encBits ({[]} : Set (List Bool)) ∧
    ¬ PolyTimeManyOneMitotic encBits ({[]} : Set (List Bool)) :=
  ⟨not_polyTimeManyOneAutoreducible_singleton [], not_polyTimeManyOneMitotic_singleton []⟩

/-! ### NP-hardness nontriviality and conditional splitting -/

-- `∅` and `Set.univ` over `List Bool` are never `NP`-hard, even without assuming `P ≠ NP`.
example :
    ¬ NPHard encBits (∅ : Set (List Bool)) ∧
    ¬ NPHard encBits (Set.univ : Set (List Bool)) :=
  ⟨fun h => h.nonempty.elim fun _ hx => hx,
   fun h => h.compl_nonempty.elim fun _ hx => hx trivial⟩

-- Under `P ≠ NP` (for any encoding), neither `{[]}` nor `{[]}ᶜ` is `NP`-hard.
example {β : Type*} {encB : β ↪ List Bool} (hPNP : P encB ≠ NP encB) :
    ¬ NPHard encBits ({[]} : Set (List Bool)) ∧
    ¬ NPHard encBits ({[]}ᶜ : Set (List Bool)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, h2, _⟩ := h.nontrivial_of_P_ne_NP hPNP
    obtain ⟨y, hy, hne⟩ := h2 [] rfl
    exact hne hy
  · obtain ⟨_, _, _, h2⟩ := h.nontrivial_of_P_ne_NP hPNP
    obtain ⟨n, hn, hne⟩ := h2 [] (not_not.mpr rfl)
    exact hne (not_not.mp hn)

-- `SAT` splits via a `P`-separator into two disjoint, nonempty, proper `NP`-complete subsets.
example :
    ∃ S ∈ P encCNF,
      Disjoint (SAT ∩ S) (SAT \ S) ∧
      (SAT ∩ S) ∪ (SAT \ S) = SAT ∧
      (SAT ∩ S).Nonempty ∧ (SAT \ S).Nonempty ∧
      NPComplete encCNF (SAT ∩ S) ∧ NPComplete encCNF (SAT \ S) := by
  obtain ⟨S, hS, h1, h2⟩ := SAT_exists_split_NPComplete
  exact ⟨S, hS, Set.disjoint_sdiff_inter.symm, Set.inter_union_sdiff SAT S,
    h1.2.nonempty, h2.2.nonempty, h1, h2⟩

-- `ThreeSAT` splits via a `P`-separator into two disjoint, nonempty, proper `NP`-complete subsets.
example :
    ∃ S ∈ P encCNF,
      Disjoint (ThreeSAT ∩ S) (ThreeSAT \ S) ∧
      (ThreeSAT ∩ S) ∪ (ThreeSAT \ S) = ThreeSAT ∧
      (ThreeSAT ∩ S).Nonempty ∧ (ThreeSAT \ S).Nonempty ∧
      NPComplete encCNF (ThreeSAT ∩ S) ∧ NPComplete encCNF (ThreeSAT \ S) := by
  obtain ⟨S, hS, h1, h2⟩ := ThreeSAT_exists_split_NPComplete
  exact ⟨S, hS, Set.disjoint_sdiff_inter.symm, Set.inter_union_sdiff ThreeSAT S,
    h1.2.nonempty, h2.2.nonempty, h1, h2⟩

-- Under `BermanHartmanisConjecture`, every `NP`-complete bit-string language is `m`-autoreducible,
-- `m`-mitotic, and splits into two disjoint nonempty `NP`-complete halves (and both generic
-- splitting bridges yield disjoint nonempty `NP`-complete halves without extra assumptions).
example (hBH : BermanHartmanisConjecture) {L : Set (List Bool)} (hL : NPComplete encBits L) :
    PolyTimeManyOneAutoreducible encBits L ∧ PolyTimeManyOneMitotic encBits L ∧
      ∃ S ∈ P encBits, (L ∩ S).Nonempty ∧ (L \ S).Nonempty ∧
        NPComplete encBits (L ∩ S) ∧ NPComplete encBits (L \ S) := by
  obtain ⟨hauto, hmit, S, hS, h1, h2⟩ := hBH.NPComplete_exists_split hL
  exact ⟨hauto, hmit, S, hS, h1.2.nonempty, h2.2.nonempty, h1, h2⟩

example {α : Type} {encA : α ↪ List Bool} {A : Set α}
    (hA : NPComplete encA A) (hpad : Paddable encA A) :
    ∃ S₁ ∈ P encA, (A ∩ S₁) ⊂ A ∧ ∃ S₂ ∈ P encA, (A \ S₂) ⊂ A := by
  obtain ⟨S₁, hS₁, _, h2⟩ := hA.exists_split_of_paddable hpad
  obtain ⟨S₂, hS₂, h1, _⟩ :=
    hA.exists_split_of_polyTimeManyOneAutoreducible hpad.polyTimeManyOneAutoreducible
  obtain ⟨x, hxA, hxS₁⟩ := h2.2.nonempty
  obtain ⟨y, hyA, hyS₂⟩ := h1.2.nonempty
  exact ⟨S₁, hS₁, ⟨Set.inter_subset_left, fun h => hxS₁ (h hxA).2⟩,
    S₂, hS₂, ⟨Set.sdiff_subset, fun h => (h hyA).2 hyS₂⟩⟩

-- Private proof imports of `Reduction.Nontrivial` and `Reduction.Mitoticity.Splitting` do not leak
-- across the `module` boundary.
example : True := by
  fail_if_success have := @Set.Finite.mem_P
  fail_if_success have := @CookLevin.SAT_npComplete
  fail_if_success have := @inter_mem_NP
  trivial

end CslibFrontierTests.Autoreducibility
