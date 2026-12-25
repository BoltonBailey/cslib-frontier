/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.ProgramLaw

/-!
# Program distributions at opposite targets

## Main results

`invariant_targets` shows that a profile of invariant strategies gives the same program
distribution at either sign of a variable. It compares the two target subtrees before the
user draw is taken into account. The result therefore applies to every variable, even when
a target has probability zero. This is the comparison used for invariant equilibria.

## References

* [HeckettCostaWaldchen2026, Section 4.5, Lemma 7, p. 23]
-/

public section

namespace Cslib.GameTheory.Debate.SAT.Recall

open Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL Finset

noncomputable section

variable {κ ι Msg Str : Type} {N r : ℕ} {G : κ → Fin N → Prop} [∀ c v, Decidable (G c v)]

variable [Fintype κ] [DecidableEq ι] {P : Protocol ι Msg Str} {q : ℝ} {u : Lit N → ℝ}
  (hq : 0 ≤ q) (hq' : q ≤ 1) (hu : IsMixedStrategy u)
  (hr : 1 ≤ r)
  (h1 : ∀ C : Finset κ, #C ≤ r → #(parityBoundary (fun c => {i | G c i}) C) ≠ 1)
  (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r → N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))

variable (hs : ∀ z : Terminal (P.game (parityCNF G true) hq hq' hu),
    100 * #(pathVars (P.final (parityCNF G true) hq hq' hu z)) ≤ N)

include hr h1 h2 hs in
private theorem target_pairs (i : Fin N) (W : Finset (Fin N)) :
    let F := parityCNF G true
    let A := fun b : Bool => P.finalFrom F P.depth (rootState (some (i, b)))
    ∃ f : Fin N → Bool, ∀ b z, pathVars (A b z) = W →
      ConsistentSwap G r f W ∧ ∃ y, Paired f (A b) (A (!b)) z y := by
  intro F A
  have hsize (b : Bool) (z) (hz : pathVars (A b z) = W) :
      i ∈ W ∧ 100 * #W ≤ N := by
    rw [← hz]
    constructor
    · have hp := (P.prefix_finalFrom F P.depth (rootState (some (i, b))) z).2
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨(i, b), hp.subset (by simp [rootState]), rfl⟩)
    · exact hs (.chance (some (i, b)) z)
  by_cases hok : i ∈ W ∧ 100 * #W ≤ N
  · have hsub : {i} ⊆ W := singleton_subset_iff.mpr hok.1
    let g : swapGroup G r {i} := ⟨fun _ => true, consistentSwap_singleton h1 _ i⟩
    obtain ⟨a, ha⟩ := restrictSwap_surjective h2 hok.2 hsub g
    let f := extendBits a.val
    have hf : ConsistentSwap G r f W := a.property
    have hi : f i = true := by
      have h := congrArg (fun y : swapGroup G r {i} => y.val ⟨i, mem_singleton_self _⟩) ha
      simp only [f, extendBits, hok.1, dite_true]
      exact h
    refine ⟨f, fun b z hz => ⟨hf, ?_⟩⟩
    have hc : ConsistentSwap G r f (pathVars (A b z)) := hz.symm ▸ hf
    exact swap_target hr P f (i, b) (i, !b) (by simp [swapLit, hi]) z hc
  · exact ⟨fun _ => false, fun b z hz => (hok (hsize b z hz)).elim⟩

private theorem paired_probability {T U : GameTree N ι Msg Str}
    {A : Terminal T → Transcripts N Msg} {B : Terminal U → Transcripts N Msg}
    {z : Terminal T} {y : Terminal U} {f : Fin N → Bool}
    (β : ∀ j : ι, Strategy N Msg Str j) (hy : Paired f A B z y)
    (he : ∀ j, realize (β j) (y.seq j) = realize (β j) (z.seq j)) :
    terminalProbBehavior (fun j => (β j).val) z =
      terminalProbBehavior (fun j => (β j).val) y := by
  let S := ((moves z).map Sigma.fst).toFinset
  have hz : ∀ p ∈ moves z, p.1 ∈ S :=
    fun p h => List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, h, rfl⟩)
  have hm : ∀ p ∈ moves y, p.1 ∈ S := by
    rw [hy.2.2.2.1]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hz q hq
  rw [terminal_factors β S z hz, terminal_factors β S y hm, hy.2.2.1]
  exact congrArg _ (prod_congr rfl fun j _ => (he j).symm)

include hr h1 h2 hs in
/-- If all players are invariant, opposite targets give the same program distribution
[HeckettCostaWaldchen2026, Section 4.5, Lemma 7, p. 23]. The comparison holds for every
variable and does not require even-handed users. -/
theorem invariant_targets (β : ∀ j : ι, Strategy N Msg Str j)
    (hi : ∀ j, Invariant G r (P.game (parityCNF G true) hq hq' hu) (β j))
    (i : Fin N) :
    targetLaw P (parityCNF G true) β (i, true) = targetLaw P (parityCNF G true) β (i, false) := by
  classical
  let F := parityCNF G true
  let A := fun b : Bool => P.finalFrom F P.depth (rootState (some (i, b)))
  funext p
  unfold targetLaw progLaw
  rw [← sum_fiberwise univ (fun z => pathVars (A true z)),
    ← sum_fiberwise univ (fun y => pathVars (A false y))]
  refine sum_congr rfl fun W _ => ?_
  obtain ⟨f, hf⟩ := target_pairs hq hq' hu hr h1 h2 hs i W
  refine sum_paired (P.finalFrom_injective F _ _) (P.finalFrom_injective F _ _)
    (fun z hz => (hf true z hz).2) (fun y hy => (hf false y hy).2) ?_
  intro z y hz hy
  change Paired f (A true) (A false) z y at hy
  rw [hy.2.1]
  have he (j : ι) : realize (β j) (y.seq j) = realize (β j) (z.seq j) := by
    rw [hy.2.2.2.2]
    let x : Terminal (P.game F hq hq' hu) := .chance (some (i, true)) z
    have heq : x.seq j = z.seq j := by
      unfold x Protocol.game
      rw [Terminal.seq_chance]
    have hsub := seen_subset_final P F hq hq' hu x j
    rw [heq] at hsub
    apply invariant_map (hi j) ⟨x, heq.symm ▸ List.prefix_refl _⟩ _ (hf true z hz).1
    rw [← hz]
    exact hsub
  rw [paired_probability β hy he]

end

end Cslib.GameTheory.Debate.SAT.Recall
