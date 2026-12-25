/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PostCorrespondence.ContextFree.Ambiguity
public import CslibFrontier.Computability.PostCorrespondence.ContextFree.Universality
public import CslibFrontier.Computability.PostCorrespondence.MatrixMortality
public import CslibFrontier.Computability.PostCorrespondence.Undecidable

/-! # Post's correspondence problem: checked instances

Sipser's solvable example with an explicit match, an instance without a match for a length reason,
the counterexample to Sipser's MPCP-to-PCP construction without a start marker, reusable-start vs.
non-reusable-start MPCP separation witnesses, the MPCP instances of a machine that halts at once
and of a machine that never halts, ambiguous/unambiguous CFG witnesses, concrete solvable and
unsolvable PCP-CFG reduction instances, and concrete mortal/non-mortal integer matrix witnesses
for the PCP and MPCP reductions. -/

@[expose] public section

namespace Cslib.Tests.PostCorrespondence

open Cslib.PostCorrespondence Cslib.PostCorrespondence.Marked Turing
open _root_.ContextFreeGrammar Cslib.ForMathlib.ContextFreeGrammar
open Cslib.PostCorrespondence.ContextFree Cslib.MatrixMortality

/-! ### A solvable instance -/

/-- The letters `a`, `b`, `c`. -/
abbrev a : Fin 3 := 0
/-- The letter `b`. -/
abbrev b : Fin 3 := 1
/-- The letter `c`. -/
abbrev c : Fin 3 := 2

/-- Sipser's example [Sipser2013, §5.2]: `b / ca`, `a / ab`, `ca / a`, `abc / c`. -/
def sipser : List (Domino (Fin 3)) :=
  [⟨[b], [c, a]⟩, ⟨[a], [a, b]⟩, ⟨[c, a], [a]⟩, ⟨[a, b, c], [c]⟩]

/-- The match `a / ab`, `b / ca`, `ca / a`, `a / ab`, `abc / c`, reading `abcaaabc` on both
sides. -/
theorem solvable_sipser : Solvable sipser :=
  ⟨[⟨[a], [a, b]⟩, ⟨[b], [c, a]⟩, ⟨[c, a], [a]⟩, ⟨[a], [a, b]⟩, ⟨[a, b, c], [c]⟩],
    by decide, by decide, by decide⟩

/-- The same match in index form. -/
example : ∃ is : List (Fin sipser.length), is ≠ [] ∧
    tops (is.map sipser.get) = bottoms (is.map sipser.get) :=
  (solvable_iff_exists_indices sipser).mp solvable_sipser

/-! ### An instance without a match -/

/-- Every top is longer than its bottom: `aa / a`, `b / ε`. -/
def longTops : List (Domino (Fin 3)) := [⟨[a, a], [a]⟩, ⟨[b], []⟩]

theorem not_solvable_longTops : ¬Solvable longTops :=
  not_solvable_of_length_lt (by decide)

/-! ### Why the start marker is needed -/

/-- The MPCP instance with start domino `a / ba` and the single domino `b / ε`, over `Bool` with
`a = true` and `b = false`. -/
def badM : MInstance Bool := ⟨⟨[true], [false, true]⟩, [⟨[false], []⟩]⟩

/-- `badM` has no match: its top begins with `a` and its bottom with `b`. -/
theorem not_solvable_badM : ¬badM.Solvable := by
  rintro ⟨ds, -, h⟩
  exact absurd (List.cons.inj h).1 (by decide)

/-- Sipser's construction applied to `badM`, without the start marker: `⋆a / ⋆b⋆a⋆`, `⋆b / ε` and
the end domino `⋆◇ / ◇`. -/
def badPCP : List (Domino (Marked Bool)) :=
  [⟨[sep, letter true], [sep, letter false, sep, letter true, sep]⟩, ⟨[sep, letter false], []⟩,
    ⟨[sep, stop], [stop]⟩]

/-- `badPCP` is solvable, by `⋆b / ε`, `⋆a / ⋆b⋆a⋆`, `⋆◇ / ◇`, although `badM` is not. -/
theorem solvable_badPCP : Solvable badPCP :=
  ⟨[⟨[sep, letter false], []⟩, ⟨[sep, letter true], [sep, letter false, sep, letter true, sep]⟩,
    ⟨[sep, stop], [stop]⟩], by decide, by decide, by decide⟩

/-- With the start marker, the reduction is correct on `badM`. -/
theorem not_solvable_toPCP_badM : ¬Solvable (toPCP badM) :=
  fun h => not_solvable_badM ((solvable_toPCP_iff badM).mp h)

/-! ### Machines -/

/-- A machine that halts at once. -/
def haltM : TM0.Machine Bool Unit := fun _ _ => none

/-- A machine that rewrites the scanned symbol forever. -/
def loopM : TM0.Machine Bool Unit := fun _ x => some ((), .write x)

theorem solvable_mInstance_haltM (l : List Bool) : (OfTM0.mInstance haltM l).Solvable := by
  refine (OfTM0.eval_dom_iff_solvable haltM l).mp ((TM0.eval_dom_iff haltM l).mpr ?_)
  exact ⟨_, Relation.ReflTransGen.refl, rfl⟩

theorem not_solvable_mInstance_loopM (l : List Bool) : ¬(OfTM0.mInstance loopM l).Solvable := by
  intro h
  obtain ⟨cfg, -, hc⟩ :=
    (TM0.eval_dom_iff loopM l).mp ((OfTM0.eval_dom_iff_solvable loopM l).mpr h)
  obtain ⟨q, x, L, R, rfl⟩ := TM0.exists_cfgOf cfg
  rw [TM0.step_of_eq_write (q' := ()) (b := x) rfl L R] at hc
  cases hc

/-! ### Reusable vs. non-reusable start domino -/

/-- A reusable-start MPCP instance (`start ∈ dominoes`) whose only matches reuse `start` at least
once: `1 / 11` as start, with `{1 / 11, 11 / ε}` available to follow. -/
private def reusableStartM : MInstance Bool :=
  ⟨⟨[true], [true, true]⟩, [⟨[true], [true, true]⟩, ⟨[true, true], []⟩]⟩

/-- `reusableStartM` has `start ∈ dominoes` and is solvable by reusing `start` once and closing
with `11 / ε`. -/
example : reusableStartM.start ∈ reusableStartM.dominoes ∧ reusableStartM.Solvable :=
  ⟨by decide, ⟨[⟨[true], [true, true]⟩, ⟨[true, true], []⟩], by decide, by decide⟩⟩

/-- Dropping `start` from `reusableStartM.dominoes` yields a non-reusable-start instance with
`start ∉ dominoes`. -/
private def nonReusableStartM : MInstance Bool :=
  ⟨⟨[true], [true, true]⟩, [⟨[true, true], []⟩]⟩

/-- `nonReusableStartM` has `start ∉ dominoes` and is unsolvable: any `k` copies of `11 / ε` give
top length `1 + 2 * k` and bottom length `2`. -/
example : nonReusableStartM.start ∉ nonReusableStartM.dominoes ∧ ¬nonReusableStartM.Solvable := by
  refine ⟨by decide, ?_⟩
  rintro ⟨ds, hds, heq⟩
  have hrep : ds = List.replicate ds.length ⟨[true, true], []⟩ :=
    List.eq_replicate_length.mpr fun d hd => List.mem_singleton.mp (hds d hd)
  have h := congrArg List.length heq
  rw [hrep] at h
  dsimp only [nonReusableStartM, tops, bottoms] at h
  simp only [List.length_append, List.length_flatMap, List.map_replicate, List.sum_replicate_nat,
    List.length_cons, List.length_nil] at h
  omega

/-! ### Ambiguous and unambiguous grammars -/

/-- The grammar `S → S S | a`. -/
private def doubling : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [.nonterminal (), .nonterminal ()]⟩, ⟨(), [.terminal ()]⟩}

/-- `S → S S | a` is ambiguous: `aaa` parses as `(aa)a` and as `a(aa)`. -/
example : IsAmbiguous doubling := by
  let one : ParseTree doubling (.nonterminal ()) [()] :=
    .node (rhs := [.terminal ()]) (Finset.mem_insert_of_mem (α := ContextFreeRule Unit Unit)
      (Finset.mem_singleton_self _))
      (.cons (.leaf ()) .nil)
  let branch {u v : List Unit} (t : ParseTree doubling (.nonterminal ()) u)
      (t' : ParseTree doubling (.nonterminal ()) v) :
      ParseTree doubling (.nonterminal ()) (u ++ (v ++ [])) :=
    .node (rhs := [.nonterminal (), .nonterminal ()])
      (Finset.mem_insert_self (α := ContextFreeRule Unit Unit) _ _)
      (.cons t (.cons t' .nil))
  let firstYield : ∀ {s : Symbol Unit doubling.NT} {w : List Unit},
      ParseTree doubling s w → List Unit
    | _, _, .leaf _ => []
    | _, _, .node _ .nil => []
    | _, _, .node _ (.cons (u := u) _ _) => u
  refine ⟨[(), (), ()], branch (branch one one) one, branch one (branch one one), fun h => ?_⟩
  have : [(), ()] = [()] := congrArg firstYield h
  simp at this

/-- The grammar `S → a S | ε`. -/
private def rightLinear : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal (), .nonterminal ()]⟩, ⟨(), []⟩}

/-- `S → a S | ε` is unambiguous: the length of the word determines the parse tree. -/
example : ¬IsAmbiguous rightLinear := by
  have hmem : ∀ {rhs}, ⟨(), rhs⟩ ∈ rightLinear.rules →
      rhs = [.terminal (), .nonterminal ()] ∨ rhs = [] := fun h =>
    ((Finset.mem_insert (α := ContextFreeRule Unit Unit)).mp h).imp
      (congrArg ContextFreeRule.output) fun h =>
        congrArg ContextFreeRule.output (Finset.mem_singleton.mp h)
  have hdisj : ∀ {w}, ParseForest rightLinear [.terminal (), .nonterminal ()] w →
      ParseForest rightLinear [] w → False := by
    intro w f f'
    obtain ⟨u, v, h, t, -⟩ := parseForest_exists_eq_cons f
    rw [eq_singleton_of_parseTree t, eq_of_parseForest_map_terminal (v := []) f'] at h
    simp at h
  refine not_isAmbiguous_iff.mpr fun w => ?_
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  refine subsingleton_parseTree (fun rhs rhs' hr hr' ⟨f⟩ ⟨f'⟩ => ?_) fun rhs hr => ?_
  · obtain rfl | rfl := hmem hr <;> obtain rfl | rfl := hmem hr'
    · rfl
    · exact (hdisj f f').elim
    · exact (hdisj f' f).elim
    · rfl
  · obtain rfl | rfl := hmem hr
    · exact subsingleton_parseForest_linear (u := [()]) (v := []) fun x hx =>
        ih x.length (by simp [← hn, hx]) x rfl
    · exact subsingleton_parseForest_map_terminal [] w

/-! ### Solvable and unsolvable PCP-CFG instances -/

/-- The dominoes `1 / 11` and `1 0 / 0`. -/
private def solvableInstance : List (Domino Bool) :=
  [⟨[true], [true, true]⟩, ⟨[true, false], [false]⟩]

/-- The match `1 10 / 11 0`. -/
private theorem solvable_solvableInstance : Solvable solvableInstance :=
  ⟨solvableInstance, by decide, by decide, by decide⟩

/-- The word of the match: the codes `1` and `01` of the indices `0` and `1`, the separator, and
the reversal of `110`. -/
private def matchWord : List (Option Bool) :=
  [some true, some false, some true, none, some false, some true, some true]

/-- Both grammars generate the word of the match. -/
private theorem matchWord_mem :
    matchWord ∈ (topGrammar solvableInstance).toGrammar.language ∧
      matchWord ∈ (bottomGrammar solvableInstance).toGrammar.language := by
  rw [language_topGrammar, language_bottomGrammar]
  exact ⟨⟨[0, 1], by decide, by decide, by decide⟩, ⟨[0, 1], by decide, by decide, by decide⟩⟩

example : IsAmbiguous (ambiguityGrammar solvableInstance).toGrammar :=
  (isAmbiguous_ambiguityGrammar_iff _).mpr solvable_solvableInstance

example : matchWord ∉ (universalityGrammar solvableInstance).toGrammar.language := by
  rw [language_universalityGrammar]
  exact fun h => h matchWord_mem

/-- The domino `11 / 1`. -/
private def unsolvableInstance : List (Domino Bool) := [⟨[true, true], [true]⟩]

private theorem not_solvable_unsolvableInstance : ¬Solvable unsolvableInstance :=
  not_solvable_of_length_lt (by decide)

example : ¬IsAmbiguous (ambiguityGrammar unsolvableInstance).toGrammar :=
  (isAmbiguous_ambiguityGrammar_iff _).not.mpr not_solvable_unsolvableInstance

example : (universalityGrammar unsolvableInstance).toGrammar.language = ⊤ :=
  (language_universalityGrammar_eq_top_iff _).mpr not_solvable_unsolvableInstance

/-- The instance without dominoes: the universality grammar still generates every word. -/
example : (universalityGrammar []).toGrammar.language = ⊤ :=
  (language_universalityGrammar_eq_top_iff _).mpr (not_solvable_of_length_lt (by simp))

/-! ### Matrix mortality -/

/-- A nilpotent matrix forms a mortal list, although the list does not contain the zero matrix. -/
example : IsMortal [(!![0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℤ)] :=
  ⟨List.replicate 3 !![0, 1, 0; 0, 0, 1; 0, 0, 0], by decide, by decide, by decide⟩

example : (0 : Matrix (Fin 3) (Fin 3) ℤ) ∉ [!![0, 1, 0; 0, 0, 1; 0, 0, 0]] := by decide

/-- Matrices with nonzero determinants, not all of them invertible over the integers. -/
example : ¬IsMortal [(!![1, 1, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ),
    !![2, 0, 0; 0, 3, 1; 0, 0, -1]] :=
  not_isMortal_of_det_ne_zero (by simp [Matrix.det_fin_three])

example : ¬IsMortal [(!![2] : Matrix (Fin 1) (Fin 1) ℤ), !![-3]] := by
  rw [isMortal_one_iff]
  decide

/-- The dominoes `1 / 10` and `01 / 1`, with the match `101`. -/
private def matrixSolvableInstance : List (Domino Bool) :=
  [⟨[true], [true, false]⟩, ⟨[false, true], [true]⟩]

/-- The four matrices of `matrixSolvableInstance`. -/
private def solvableMatrices : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  [!![3, 0, 2; 0, 9, 5; 0, 0, 1], !![9, 0, 7; 0, 3, 2; 0, 0, 1],
    !![0, 0, 0; 0, 0, 0; 3, -9, -3], !![0, 0, 0; 0, 0, 0; 9, -3, 5]]

example : mortalityMatrices matrixSolvableInstance = solvableMatrices := by decide

/-- An explicit product that is zero: the rank-one matrix of the first domino, the matrix of the
second domino, and the rank-one matrix again. -/
private theorem isMortal_solvableMatrices : IsMortal solvableMatrices :=
  ⟨[!![0, 0, 0; 0, 0, 0; 3, -9, -3], !![9, 0, 7; 0, 3, 2; 0, 0, 1],
    !![0, 0, 0; 0, 0, 0; 3, -9, -3]], by decide, by decide, by decide⟩

/-- Read back through the reduction, the zero product shows that the instance is solvable. -/
example : Solvable matrixSolvableInstance := by
  rw [← isMortal_mortalityMatrices_iff,
    show mortalityMatrices matrixSolvableInstance = solvableMatrices by decide]
  exact isMortal_solvableMatrices

/-- As an MPCP instance, the same match needs only two matrices. -/
example : IsMortal [(!![9, 0, 7; 0, 3, 2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ),
    !![0, 0, 0; 0, 0, 0; 3, -9, -3]] := by
  rw [show [(!![9, 0, 7; 0, 3, 2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ),
    !![0, 0, 0; 0, 0, 0; 3, -9, -3]] =
      borderedMatrices [⟨[true], [true, false]⟩] [⟨[false, true], [true]⟩] by decide,
    isMortal_borderedMatrices_start_iff
      ⟨⟨[true], [true, false]⟩, [⟨[false, true], [true]⟩]⟩]
  exact ⟨[⟨[false, true], [true]⟩], by simp, by decide⟩

/-- The single domino `11 / 1` has no match, so its two matrices are not mortal, although the second
one is singular. -/
example : ¬IsMortal [(!![9, 0, 8; 0, 3, 2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ),
    !![0, 0, 0; 0, 0, 0; 9, -3, 6]] := by
  rw [show [(!![9, 0, 8; 0, 3, 2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ),
    !![0, 0, 0; 0, 0, 0; 9, -3, 6]] = mortalityMatrices [⟨[true, true], [true]⟩] by decide,
    isMortal_mortalityMatrices_iff]
  exact not_solvable_of_length_lt (by simp)

end Cslib.Tests.PostCorrespondence
