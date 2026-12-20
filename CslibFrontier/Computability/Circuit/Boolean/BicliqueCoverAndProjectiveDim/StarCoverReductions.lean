/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.Invariants
public import CslibFrontier.Computability.Circuit.Depth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.LinarithCast

/-!
# Depth-3 Unbounded DAG Conversion to Two-Level Star Covers

This module provides the combinatorial core behind the two-level star-cover lower-bound reductions
in `CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim`:

* Translating depth-1 `AltFormula` clauses into `CoBicliqueClause`s,
* Converting any depth-`≤ 3` unbounded-fan-in DAG computing a selector-switched bipartite matrix
  into a two-level co-biclique star cover of cost at most `(C.size + 2) ^ 2`, and
* Selector-bit input packing (`selfDualInp`) and the real-exponent arithmetic envelope connecting
  `2 ^ (c * m) < (s + 2) ^ 2` to `2 ^ ((c / 8) * n) < s`.

## Main definitions

* `Cslib.Circuits.Boolean.altClauseToCoBiclique`: co-biclique clause associated to a depth-1
  disjunctive `AltFormula`.
* `Cslib.Circuits.Boolean.IsSplitInput`: coordinate-separation contract for bipartite input maps.
* `Cslib.Circuits.Boolean.selfDualInp`: selector-bit input packing `(sel, u, v, 0…)` into
  `BitString n`.

## Main results

* `Cslib.Circuits.Boolean.eval_altClauseToCoBiclique_iff`: semantics of `altClauseToCoBiclique`
  on `Fin.append u v`.
* `Cslib.Circuits.Boolean.starCoverCost_le_sq_of_depthThree_selfDual`: any depth-`≤ 3` unbounded
  circuit computing `sel != A u v` satisfies `bipartiteStarCoverCost A ≤ (C.size + 2) ^ 2`
  [Jukna2006], [PaturiSaksZane2000].
* `Cslib.Circuits.Boolean.selfDualInp_slice_eq`,
  `Cslib.Circuits.Boolean.starCoverCost_exp_to_circuitSize_gt`: slice evaluation and exponential
  size transfer for the self-dualized language.

## Implementation notes

* Compositional `Program.wire_induction` lemmas decompose wires by `andOrCost`-depth: depth-`0`
  wires reduce to single co-bicliques, depth-`≤ 1` wires admit a conjunction decomposition
  `(X, Y, G)` over depth-`≤ 1` effective-`OR` gates, and depth-`≤ 2` wires admit a disjunction
  decomposition `(cl, H)` over depth-`≤ 2` effective-`AND` gates.
* Coordinate separation is packaged into `IsSplitInput`; chasing leading `.not` gates from the
  self-dual output flips the selector bit `sel` so the top non-`.not` gate acts as an effective
  `OR` of depth-`≤ 2` children, yielding a two-level star cover of cost at most `(C.size + 2) ^ 2`.
* All internal decomposition helpers stay `private`, exposing only
  `starCoverCost_le_sq_of_depthThree_selfDual` and the self-dual input helpers.

## References

* [S. Jukna, *On graph complexity*][Jukna2006]
* [R. Paturi, M. E. Saks, F. Zane, *Exponential lower bounds for depth 3 Boolean
  circuits*][PaturiSaksZane2000]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Cslib.Circuits

/-! ### Section 1: Depth-1 `AltFormula` co-biclique clauses -/

section AltFormulaStarCover

/-- Co-biclique clause `(rowSet × V) ∪ (U × colSet)` induced by a depth-1 disjunctive `AltFormula`
over `m₁ + m₂` variables. -/
def altClauseToCoBiclique {m₁ m₂ : ℕ} (c : AltFormula (m₁ + m₂) 1) :
    Cslib.CoBicliqueClause (BitString m₁) (BitString m₂) where
  rowSet := {u | ∃ lit ∈ c, ∃ i₁ : Fin m₁, lit.1 = Fin.castAdd m₂ i₁ ∧ u i₁ = lit.2}
  colSet := {v | ∃ lit ∈ c, ∃ i₂ : Fin m₂, lit.1 = Fin.natAdd m₁ i₂ ∧ v i₂ = lit.2}

/-- A depth-1 `OR` clause evaluates to `true` on `Fin.append u v` iff `(u, v)` is covered by
`altClauseToCoBiclique c`. -/
theorem eval_altClauseToCoBiclique_iff {m₁ m₂ : ℕ} (c : AltFormula (m₁ + m₂) 1)
    (u : BitString m₁) (v : BitString m₂) :
    AltFormula.eval .or c (Fin.append u v) = true ↔
      u ∈ (altClauseToCoBiclique c).rowSet ∨ v ∈ (altClauseToCoBiclique c).colSet := by
  simp only [AltFormula.eval, List.any_eq_true, Logic.PL.Literal.eval, beq_iff_eq,
    altClauseToCoBiclique, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, pol⟩, hlit, hev⟩
    cases k using Fin.addCases with
    | left i₁ => exact Or.inl ⟨(_, pol), hlit, i₁, rfl, by simpa using hev⟩
    | right i₂ => exact Or.inr ⟨(_, pol), hlit, i₂, rfl, by simpa using hev⟩
  · rintro (⟨lit, hlit, i₁, hi₁, hu⟩ | ⟨lit, hlit, i₂, hi₂, hv⟩)
    · exact ⟨lit, hlit, by simpa [hi₁] using hu⟩
    · exact ⟨lit, hlit, by simpa [hi₂] using hv⟩

end AltFormulaStarCover

/-! ### Section 2: Depth-3 unbounded DAG conversion to two-level star covers -/

section DepthThreeDAGToStarCover

/-- Coordinates of a bipartite input map `inp u v : BitString n` partition into left coordinates
(depending only on `u`) and right coordinates (depending only on `v`). -/
structure IsSplitInput {n m : ℕ} (inp : BitString m → BitString m → BitString n)
    (isLeftCoord : Fin n → Bool) : Prop where
  /-- Left coordinates depend only on `u`. -/
  left_indep : ∀ i u v₁ v₂, isLeftCoord i = true → inp u v₁ i = inp u v₂ i
  /-- Right coordinates depend only on `v`. -/
  right_indep : ∀ i u₁ u₂ v, isLeftCoord i = false → inp u₁ v i = inp u₂ v i

/-- Unique polarity making a non-`.not` gate act as an effective `OR` (negated for `AND`). -/
private def effOrPol : Unbounded.Op → Bool
  | .not => true
  | .and _ => false
  | .or _ => true

section ProgramProps

variable {n g : ℕ} (p : Program Unbounded.signature n g)

private theorem eval_effOr_iff (x : BitString n) (j : Fin g) (hne : (p.lines j).op ≠ .not) :
    (p.eval Unbounded.interpretation x j == effOrPol (p.lines j).op) = true ↔
      ∃ a : Fin (p.lines j).op.arity,
        (p.trace Unbounded.interpretation x ((p.lines j).wires a) ==
          effOrPol (p.lines j).op) = true := by
  rw [← p.lines_eval]
  rcases hl : p.lines j with ⟨_ | m | m, wires⟩
  · exact absurd (hl ▸ rfl) hne
  · simp [Line.eval, Unbounded.interpretation_and, effOrPol, Program.trace]
  · simp [Line.eval, Unbounded.interpretation_or, effOrPol, Program.trace]

private theorem eval_effAnd_iff (x : BitString n) (j : Fin g) (hne : (p.lines j).op ≠ .not) :
    (p.eval Unbounded.interpretation x j == !effOrPol (p.lines j).op) = true ↔
      ∀ a : Fin (p.lines j).op.arity,
        (p.trace Unbounded.interpretation x ((p.lines j).wires a) ==
          !effOrPol (p.lines j).op) = true := by
  rw [← p.lines_eval]
  rcases hl : p.lines j with ⟨_ | m | m, wires⟩
  · exact absurd (hl ▸ rfl) hne
  · simp [Line.eval, Unbounded.interpretation_and, effOrPol, Program.trace]
  · simp [Line.eval, Unbounded.interpretation_or, effOrPol, Program.trace]

private theorem exists_coBiclique_of_depthZero {m : ℕ}
    {inp : BitString m → BitString m → BitString n} {isLeftCoord : Fin n → Bool}
    (hsplit : IsSplitInput inp isLeftCoord) (w : Wire n g)
    (hw : p.wireDepthsWith Unbounded.andOrCost w = 0) (pol : Bool) :
    ∃ cl : Cslib.CoBicliqueClause (BitString m) (BitString m),
      ∀ u v : BitString m,
        (p.trace Unbounded.interpretation (inp u v) w == pol) = true ↔
          u ∈ cl.rowSet ∨ v ∈ cl.colSet := by
  revert hw pol
  induction w using p.wire_induction with
  | input i =>
    intro _ pol
    cases hl : isLeftCoord i
    · exact ⟨⟨∅, {v | inp (fun _ => false) v i = pol}⟩, fun u v => by
        simp [Program.trace, hsplit.right_indep i u (fun _ => false) v hl]⟩
    · exact ⟨⟨{u | inp u (fun _ => false) i = pol}, ∅⟩, fun u v => by
        simp [Program.trace, hsplit.left_indep i u v (fun _ => false) hl]⟩
  | gate j ih =>
    intro hj0 pol
    by_cases hnot : (p.lines j).op = .not
    · obtain ⟨cl, hcl⟩ := ih ⟨0, by simp [hnot]⟩
        (Nat.eq_zero_of_le_zero ((Nat.le_add_right _ _).trans
          ((p.wireDepthsWith_lines_add_le Unbounded.andOrCost j
            ⟨0, by simp [hnot]⟩).trans hj0.le))) (!pol)
      refine ⟨cl, fun u v => ?_⟩
      rw [← hcl u v, p.trace_gate, Unbounded.interpretation_of_op_eq_not hnot]
      cases pol <;> simp
    · have := p.cost_le_depthsWith Unbounded.andOrCost j
      have := Unbounded.andOrCost_eq_one_of_ne_not hnot
      change p.depthsWith Unbounded.andOrCost j = 0 at hj0
      omega

private theorem exists_coBiclique_of_depthOne_effOr {m : ℕ}
    {inp : BitString m → BitString m → BitString n} {isLeftCoord : Fin n → Bool}
    (hsplit : IsSplitInput inp isLeftCoord)
    (j : Fin g) (hne : (p.lines j).op ≠ .not) (hj1 : p.depthsWith Unbounded.andOrCost j ≤ 1) :
    ∃ cl : Cslib.CoBicliqueClause (BitString m) (BitString m),
      ∀ u v : BitString m,
        (p.eval Unbounded.interpretation (inp u v) j == effOrPol (p.lines j).op) = true ↔
          u ∈ cl.rowSet ∨ v ∈ cl.colSet := by
  have hcost := Unbounded.andOrCost_eq_one_of_ne_not hne
  have hchild := p.wireDepthsWith_lines_add_le Unbounded.andOrCost j
  choose cl hcl using fun a : Fin (p.lines j).op.arity =>
    exists_coBiclique_of_depthZero p hsplit ((p.lines j).wires a) (by linarith [hchild a])
      (effOrPol (p.lines j).op)
  refine ⟨⟨{u | ∃ a, u ∈ (cl a).rowSet}, {v | ∃ a, v ∈ (cl a).colSet}⟩, fun u v => ?_⟩
  rw [eval_effOr_iff p (inp u v) j hne]
  simp only [hcl, Set.mem_ofPred_eq, exists_or]

private theorem exists_conjDecomp_of_depthLeOne {m : ℕ}
    {inp : BitString m → BitString m → BitString n} {isLeftCoord : Fin n → Bool}
    (hsplit : IsSplitInput inp isLeftCoord) (w : Wire n g)
    (hw : p.wireDepthsWith Unbounded.andOrCost w ≤ 1) (pol : Bool) :
    ∃ (X Y : Set (BitString m)) (G : Finset (Fin g)),
      (∀ k ∈ G, (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k ≤ 1) ∧
      ∀ u v : BitString m,
        (p.trace Unbounded.interpretation (inp u v) w == pol) = true ↔
          u ∈ X ∧ v ∈ Y ∧ ∀ k ∈ G,
            (p.eval Unbounded.interpretation (inp u v) k == effOrPol (p.lines k).op) = true := by
  classical
  revert hw pol
  induction w using p.wire_induction with
  | input i =>
    intro _ pol
    cases hl : isLeftCoord i
    · exact ⟨Set.univ, {v | inp (fun _ => false) v i = pol}, ∅, by simp, fun u v => by
        simp [Program.trace, hsplit.right_indep i u (fun _ => false) v hl]⟩
    · exact ⟨{u | inp u (fun _ => false) i = pol}, Set.univ, ∅, by simp, fun u v => by
        simp [Program.trace, hsplit.left_indep i u v (fun _ => false) hl]⟩
  | gate j ih =>
    intro hj1 pol
    change p.depthsWith Unbounded.andOrCost j ≤ 1 at hj1
    by_cases hnot : (p.lines j).op = .not
    · have hle := p.wireDepthsWith_lines_add_le Unbounded.andOrCost j ⟨0, by simp [hnot]⟩
      obtain ⟨X, Y, G, hG, hiff⟩ := ih ⟨0, by simp [hnot]⟩ (by linarith) (!pol)
      refine ⟨X, Y, G, hG, fun u v => ?_⟩
      rw [← hiff u v, p.trace_gate, Unbounded.interpretation_of_op_eq_not hnot]
      cases pol <;> simp
    · by_cases hpol : pol = effOrPol (p.lines j).op
      · subst hpol
        exact ⟨Set.univ, Set.univ, {j}, by simpa using And.intro hnot hj1,
          fun u v => by simp [Program.trace]⟩
      · obtain rfl : pol = !effOrPol (p.lines j).op := by
          cases pol <;> cases h : effOrPol (p.lines j).op <;> simp_all
        choose X Y G hG hiff using fun a : Fin (p.lines j).op.arity =>
          ih a (by linarith [p.wireDepthsWith_lines_add_le Unbounded.andOrCost j a])
            (!effOrPol (p.lines j).op)
        refine ⟨{u | ∀ a, u ∈ X a}, {v | ∀ a, v ∈ Y a}, Finset.univ.biUnion G,
          fun k hk => (Finset.mem_biUnion.mp hk).elim fun a ha => hG a k ha.2, fun u v => ?_⟩
        change (p.eval Unbounded.interpretation (inp u v) j == !effOrPol (p.lines j).op) = true ↔ _
        rw [eval_effAnd_iff p (inp u v) j hnot]
        simp only [hiff, Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨fun a => (h a).1, fun a => (h a).2.1, fun k ⟨a, hk⟩ => (h a).2.2 k hk⟩,
          fun ⟨hX, hY, hG'⟩ a => ⟨hX a, hY a, fun k hk => hG' k ⟨a, hk⟩⟩⟩

private theorem exists_starTerm_of_depthTwo_effAnd {m : ℕ}
    {inp : BitString m → BitString m → BitString n} {isLeftCoord : Fin n → Bool}
    (hsplit : IsSplitInput inp isLeftCoord)
    (k : Fin g) (hne : (p.lines k).op ≠ .not) (hk2 : p.depthsWith Unbounded.andOrCost k ≤ 2) :
    ∃ t : List (Cslib.CoBicliqueClause (BitString m) (BitString m)),
      t.length ≤ g + 2 ∧
      ∀ u v, (p.eval Unbounded.interpretation (inp u v) k ==
          !effOrPol (p.lines k).op) = true ↔ ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet := by
  classical
  have hcost := Unbounded.andOrCost_eq_one_of_ne_not hne
  have hchild := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k
  choose X Y G hG hiff using fun a : Fin (p.lines k).op.arity =>
    exists_conjDecomp_of_depthLeOne p hsplit ((p.lines k).wires a) (by linarith [hchild a])
      (!effOrPol (p.lines k).op)
  let Gtot : Finset (Fin g) := Finset.univ.biUnion G
  let clG (j : Fin g) : Cslib.CoBicliqueClause (BitString m) (BitString m) :=
    if h : (p.lines j).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost j ≤ 1 then
      Classical.choose (exists_coBiclique_of_depthOne_effOr p hsplit j h.1 h.2)
    else ⟨Set.univ, Set.univ⟩
  refine ⟨⟨{u | ∀ a, u ∈ X a}, ∅⟩ :: ⟨∅, {v | ∀ a, v ∈ Y a}⟩ :: Gtot.toList.map clG,
    by simpa [← Nat.add_assoc, Nat.add_comm] using
      Nat.add_le_add_right ((Finset.card_le_univ Gtot).trans_eq (Fintype.card_fin g)) 2,
    fun u v => ?_⟩
  rw [eval_effAnd_iff p (inp u v) k hne]
  simp only [hiff, List.mem_cons, List.mem_map, Finset.mem_toList, forall_eq_or_imp,
    Set.mem_empty_iff_false, or_false, false_or, Set.mem_ofPred_eq, Gtot, Finset.mem_biUnion,
    Finset.mem_univ, true_and, forall_exists_index, and_imp]
  have hclG (j : Fin g) (a : _) (hja : j ∈ G a) :
      (p.eval Unbounded.interpretation (inp u v) j == effOrPol (p.lines j).op) = true ↔
        u ∈ (clG j).rowSet ∨ v ∈ (clG j).colSet := by
    simpa [clG, hG a j hja] using
      Classical.choose_spec
        (exists_coBiclique_of_depthOne_effOr p hsplit j (hG a j hja).1 (hG a j hja).2) u v
  exact ⟨fun hall => ⟨fun a => (hall a).1, fun a => (hall a).2.1,
      fun _ j a hja hc => hc ▸ (hclG j a hja).mp ((hall a).2.2 j hja)⟩,
    fun ⟨hX, hY, hG'⟩ a => ⟨hX a, hY a, fun j hja => (hclG j a hja).mpr (hG' _ j a hja rfl)⟩⟩

private theorem exists_disjDecomp_of_depthLeTwo {m : ℕ}
    {inp : BitString m → BitString m → BitString n} {isLeftCoord : Fin n → Bool}
    (hsplit : IsSplitInput inp isLeftCoord) (w : Wire n g)
    (hw : p.wireDepthsWith Unbounded.andOrCost w ≤ 2) (pol : Bool) :
    ∃ (cl : Cslib.CoBicliqueClause (BitString m) (BitString m)) (H : Finset (Fin g)),
      (∀ k ∈ H, (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k ≤ 2) ∧
      ∀ u v : BitString m,
        (p.trace Unbounded.interpretation (inp u v) w == pol) = true ↔
          (u ∈ cl.rowSet ∨ v ∈ cl.colSet) ∨ ∃ k ∈ H,
            (p.eval Unbounded.interpretation (inp u v) k == !effOrPol (p.lines k).op) = true := by
  classical
  revert hw pol
  induction w using p.wire_induction with
  | input i =>
    intro _ pol
    obtain ⟨cl, hcl⟩ := exists_coBiclique_of_depthZero p hsplit (.input i) rfl pol
    exact ⟨cl, ∅, by simp, fun u v => by simpa using hcl u v⟩
  | gate j ih =>
    intro hj2 pol
    by_cases hnot : (p.lines j).op = .not
    · obtain ⟨cl, H, hH, hiff⟩ := ih ⟨0, by simp [hnot]⟩
        ((Nat.le_add_right _ _).trans
          ((p.wireDepthsWith_lines_add_le Unbounded.andOrCost j
            ⟨0, by simp [hnot]⟩).trans hj2)) (!pol)
      refine ⟨cl, H, hH, fun u v => ?_⟩
      rw [← hiff u v, p.trace_gate, Unbounded.interpretation_of_op_eq_not hnot]
      cases pol <;> simp
    · by_cases hpol : pol = effOrPol (p.lines j).op
      · subst hpol
        choose cl H hH hiff using fun a : Fin (p.lines j).op.arity =>
          ih a ((Nat.le_add_right _ _).trans
            ((p.wireDepthsWith_lines_add_le Unbounded.andOrCost j a).trans hj2))
            (effOrPol (p.lines j).op)
        refine ⟨⟨{u | ∃ a, u ∈ (cl a).rowSet}, {v | ∃ a, v ∈ (cl a).colSet}⟩, Finset.univ.biUnion H,
          fun k hk => (Finset.mem_biUnion.mp hk).elim fun a ha => hH a k ha.2, fun u v => ?_⟩
        change (p.eval Unbounded.interpretation (inp u v) j == effOrPol (p.lines j).op) = true ↔ _
        rw [eval_effOr_iff p (inp u v) j hnot]
        simp only [hiff, Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_univ, true_and,
          exists_or]
        exact or_congr_right ⟨fun ⟨a, k, hka, hk⟩ => ⟨k, ⟨a, hka⟩, hk⟩,
          fun ⟨k, ⟨a, hka⟩, hk⟩ => ⟨a, k, hka, hk⟩⟩
      · obtain rfl : pol = !effOrPol (p.lines j).op := by
          cases pol <;> cases h : effOrPol (p.lines j).op <;> simp_all
        exact ⟨⟨∅, ∅⟩, {j}, by simpa using And.intro hnot hj2, fun u v => by simp [Program.trace]⟩

end ProgramProps

/-- Key DAG bound: if `C : Circuit Unbounded.signature n 1` (`C.depthWith andOrCost ≤ 3`) computes
a selector-switched wrapper around `A`, then `bipartiteStarCoverCost A ≤ (C.size + 2) ^ 2`. -/
theorem starCoverCost_le_sq_of_depthThree_selfDual {n m : ℕ}
    (A : Matrix (BitString m) (BitString m) Bool)
    (inp : Bool → BitString m → BitString m → BitString n)
    (isLeftCoord : Fin n → Bool)
    (hsplit : ∀ sel, IsSplitInput (inp sel) isLeftCoord)
    (C : Circuit Unbounded.signature n 1)
    (hdepth : C.depthWith Unbounded.andOrCost ≤ 3)
    (hcomp : ∀ sel u v, C.eval Unbounded.interpretation (inp sel u v) 0 = (sel != A u v)) :
    Cslib.bipartiteStarCoverCost A ≤ (C.size + 2) ^ 2 := by
  classical
  let p := C.program
  let S := C.size
  -- Step 1: Chase leading `.not`s from `C.outputs 0`, flipping `sel`, to decompose `A`.
  have hroot : ∀ (w : Wire n S) (flip : Bool),
      p.wireDepthsWith Unbounded.andOrCost w ≤ 3 →
      (∀ sel u v, p.trace Unbounded.interpretation (inp sel u v) w = ((sel != flip) != A u v)) →
      ∃ (sel : Bool) (cl : Cslib.CoBicliqueClause (BitString m) (BitString m)) (H : Finset (Fin S)),
        (∀ k ∈ H, (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k ≤ 2) ∧
        ∀ u v, A u v = true ↔ (u ∈ cl.rowSet ∨ v ∈ cl.colSet) ∨ ∃ k ∈ H,
          (p.eval Unbounded.interpretation (inp sel u v) k == !effOrPol (p.lines k).op) = true := by
    intro w
    induction w using p.wire_induction with
    | input i =>
      intro flip _ htr
      obtain ⟨cl, H, hH, hiff⟩ :=
        exists_disjDecomp_of_depthLeTwo p (hsplit flip) (.input i) (Nat.zero_le 2) true
      exact ⟨flip, cl, H, hH, fun u v => by simpa [htr flip u v] using hiff u v⟩
    | gate j ih =>
      intro flip hj3 htr
      by_cases hnot : (p.lines j).op = .not
      · refine ih ⟨0, by simp [hnot]⟩ (!flip)
          ((Nat.le_add_right _ _).trans
            ((p.wireDepthsWith_lines_add_le Unbounded.andOrCost j ⟨0, by simp [hnot]⟩).trans hj3))
          fun sel u v => ?_
        have h := htr sel u v
        rw [p.trace_gate, Unbounded.interpretation_of_op_eq_not hnot] at h
        have h' := congrArg (!·) h
        cases hA : A u v <;> cases sel <;> cases flip <;> simpa [hA] using h'
      · let sel : Bool := flip != !effOrPol (p.lines j).op
        have hcost := Unbounded.andOrCost_eq_one_of_ne_not hnot
        have hchild := p.wireDepthsWith_lines_add_le Unbounded.andOrCost j
        change p.depthsWith Unbounded.andOrCost j ≤ 3 at hj3
        choose cl H hH hiff using fun a : Fin (p.lines j).op.arity =>
          exists_disjDecomp_of_depthLeTwo p (hsplit sel) ((p.lines j).wires a)
            (by linarith [hchild a]) (effOrPol (p.lines j).op)
        refine ⟨sel, ⟨{u | ∃ a, u ∈ (cl a).rowSet}, {v | ∃ a, v ∈ (cl a).colSet}⟩,
          Finset.univ.biUnion H,
          fun k hk => (Finset.mem_biUnion.mp hk).elim fun a ha => hH a k ha.2, fun u v => ?_⟩
        have hev : (p.eval Unbounded.interpretation (inp sel u v) j ==
            effOrPol (p.lines j).op) = A u v := by
          have h : p.eval Unbounded.interpretation (inp sel u v) j = _ := htr sel u v
          rw [h]
          dsimp only [sel]
          cases flip <;> cases effOrPol (p.lines j).op <;> cases A u v <;> rfl
        rw [← hev, eval_effOr_iff p (inp sel u v) j hnot]
        simp only [hiff, Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_univ, true_and,
          exists_or]
        exact or_congr_right ⟨fun ⟨a, k, hka, hk⟩ => ⟨k, ⟨a, hka⟩, hk⟩,
          fun ⟨k, ⟨a, hka⟩, hk⟩ => ⟨a, k, hka, hk⟩⟩
  obtain ⟨sel, cl, H, hH, hA_iff⟩ := hroot (C.outputs 0) false
    ((C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hdepth)
    (fun sel u v => by simpa [Circuit.eval, p] using hcomp sel u v)
  let termOf (k : Fin S) : List (Cslib.CoBicliqueClause (BitString m) (BitString m)) :=
    if h : (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k ≤ 2 then
      Classical.choose (exists_starTerm_of_depthTwo_effAnd p (hsplit sel) k h.1 h.2)
    else []
  have hcov : Cslib.IsBipartiteStarCover A ([cl] :: H.toList.map termOf) := by
    intro u v
    rw [hA_iff u v]
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, exists_eq_or_imp,
      List.not_mem_nil, or_false, forall_eq, exists_exists_and_eq_and]
    refine or_congr_right (exists_congr fun k => and_congr_right fun hk => ?_)
    have h := hH k hk
    simpa [termOf, h] using
      (Classical.choose_spec (exists_starTerm_of_depthTwo_effAnd p (hsplit sel) k h.1 h.2)).2 u v
  refine (Cslib.bipartiteStarCoverCost_le_of_isBipartiteStarCover hcov).trans ?_
  simp only [List.map_cons, List.sum_cons, List.length_singleton, List.map_map]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  have hsum : ∑ k ∈ H, (1 + (termOf k).length) ≤ H.card * (S + 3) := by
    refine Finset.sum_le_card_nsmul H _ (S + 3) fun k _ => ?_
    dsimp only [termOf]
    split_ifs with h
    · have :=
        (Classical.choose_spec (exists_starTerm_of_depthTwo_effAnd p (hsplit sel) k h.1 h.2)).1
      omega
    · simp
  have hHcard : H.card ≤ S := (Finset.card_le_univ H).trans_eq (Fintype.card_fin S)
  have hmul := Nat.mul_le_mul_right (S + 3) hHcard
  change 1 + 1 + ∑ k ∈ H, (1 + (termOf k).length) ≤ (S + 2) ^ 2
  nlinarith only [hsum, hmul]

end DepthThreeDAGToStarCover

/-! ### Section 3: Selector-bit input packing and exponential size transfer -/

section SelfDualPacking

/-- Selector-bit input packing `(sel, u, v, 0…)` into `BitString n`. -/
@[expose] def selfDualInp {n : ℕ} (sel : Bool) (u v : BitString ((n - 1) / 2)) : BitString n :=
  fun idx =>
    if idx.val = 0 then sel
    else if h1 : idx.val - 1 < (n - 1) / 2 then u ⟨idx.val - 1, h1⟩
    else if h2 : idx.val - 1 - (n - 1) / 2 < (n - 1) / 2 then v ⟨idx.val - 1 - (n - 1) / 2, h2⟩
    else false

/-- Evaluating the self-dualized language slice at `selfDualInp sel u v` yields `sel != G m u v`
for every `0 < n`. -/
theorem selfDualInp_slice_eq
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool)
    {fG : List Bool → Bool}
    (hfG_iff : ∀ w, w ∈ (languageOfBipartiteFamily G : Set (List Bool)) ↔ fG w = true)
    {n : ℕ} (hn : 0 < n) (sel : Bool) (u v : BitString ((n - 1) / 2)) :
    Language.slice ({w : List Bool | (w.headD false != fG (w.drop 1)) = true} : Language Bool) n
        (selfDualInp sel u v) = (sel != G ((n - 1) / 2) u v) := by
  let m := (n - 1) / 2
  have hhead_eq : (List.ofFn (selfDualInp (n := n) sel u v)).headD false = sel := by
    rcases hl : List.ofFn (selfDualInp (n := n) sel u v) with _ | ⟨b, bs⟩
    · exact absurd (by simpa using congrArg List.length hl) hn.ne'
    · have h0 := congrArg (·[0]?) hl
      simp only [List.getElem?_ofFn, hn, ↓reduceDIte, List.getElem?_cons_zero, Option.some.injEq,
        selfDualInp, ↓reduceIte] at h0
      simpa using h0.symm
  have hfG_eq : fG ((List.ofFn (selfDualInp (n := n) sel u v)).drop 1) = G m u v := by
    rw [Bool.eq_iff_iff, ← hfG_iff, languageOfBipartiteFamily, Language.mem_ofSlices]
    have hdiv_eq : ((List.ofFn (selfDualInp (n := n) sel u v)).drop 1).length / 2 = m := by
      rw [List.length_drop, List.length_ofFn]
    rw [bipartiteFamily_congr G hdiv_eq (u := u) (v := v)]
    · intro i
      simp only [Fin.getElem_fin, List.getElem_drop, List.getElem_ofFn, Fin.val_cast, selfDualInp]
      rw [ite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg u (Fin.ext (Nat.add_sub_cancel_left 1 i.val))
    · intro j
      simp only [Fin.getElem_fin, List.getElem_drop, List.getElem_ofFn, Fin.val_cast, hdiv_eq,
        selfDualInp]
      rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg v (Fin.ext ((congrArg (· - m) (Nat.add_sub_cancel_left 1 (m + j.val))).trans
        (Nat.add_sub_cancel_left m j.val)))
  rw [Bool.eq_iff_iff,
    Language.slice_eq_true_iff (L := ({w : List Bool | (w.headD false != fG (w.drop 1)) = true} :
      Language Bool))]
  change ((List.ofFn (selfDualInp (n := n) sel u v)).headD false !=
    fG ((List.ofFn (selfDualInp (n := n) sel u v)).drop 1)) = true ↔ _
  rw [hhead_eq, hfG_eq]

/-- Arithmetic transfer converting `2 ^ (c * ⌊(n - 1) / 2⌋) < (s + 2) ^ 2` into
`2 ^ ((c / 8) * n) < s` once `5 ≤ n` and `⌈48 / c⌉₊ ≤ n`. -/
theorem starCoverCost_exp_to_circuitSize_gt {c : ℝ} {n s : ℕ} (hc : 0 < c)
    (hn5 : 5 ≤ n) (hn_ceil : ⌈(48 : ℝ) / c⌉₊ ≤ n)
    (hsc_gt : (2 : ℝ) ^ (c * (((n - 1) / 2 : ℕ) : ℝ)) < ((s + 2 : ℕ) : ℝ) ^ 2) :
    (2 : ℝ) ^ ((c / 8) * (n : ℝ)) < (s : ℝ) := by
  by_contra hle
  push Not at hle
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ ((c / 8) * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hsz2 : ((s + 2 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ ((c / 8) * (n : ℝ)) := by cast_linarith
  have h9_lt : (9 : ℝ) < (2 : ℝ) ^ ((c / 12) * (n : ℝ)) := by
    have h48 : (48 : ℝ) / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_ceil)
    exact (by norm_num : (9 : ℝ) < (2 : ℝ) ^ (4 : ℝ)).trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(div_le_iff₀ hc).mp h48]))
  have h3m_ge_n : (n : ℝ) ≤ 3 * (((n - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 3 * ((n - 1) / 2))
  refine hsc_gt.asymm ?_
  calc ((s + 2 : ℕ) : ℝ) ^ 2
      ≤ (3 * (2 : ℝ) ^ ((c / 8) * (n : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) hsz2 2
    _ = 9 * (2 : ℝ) ^ ((c / 4) * (n : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num),
          show (3 : ℝ) ^ 2 = 9 by norm_num,
          show (c / 8) * (n : ℝ) * ((2 : ℕ) : ℝ) = (c / 4) * (n : ℝ) by
            push_cast
            ring]
    _ < (2 : ℝ) ^ ((c / 12) * (n : ℝ)) * (2 : ℝ) ^ ((c / 4) * (n : ℝ)) :=
        mul_lt_mul_of_pos_right h9_lt (by positivity)
    _ = (2 : ℝ) ^ ((c / 3) * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num),
          show (c / 12) * (n : ℝ) + (c / 4) * (n : ℝ) = (c / 3) * (n : ℝ) by ring]
    _ ≤ (2 : ℝ) ^ (c * (((n - 1) / 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

end SelfDualPacking

end Cslib.Circuits.Boolean
