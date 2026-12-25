/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.Notebook

/-!
# The final program distribution under a notebook strategy

## Main definitions

`Invariant` says that consistent swaps preserve a strategy's realization probabilities.
`progLaw` gives the distribution of the final program transcript. `targetLaw` gives this
distribution starting at a specified target.

## Main results

`notebook_program` shows that against invariant opponents, a player can use a notebook
without changing the program distribution when users are even-handed. This is Lemma 6.
The proof and the comparison of opposite targets in Lemma 7 use `sum_paired` to reindex
terminal paths with the same set of argument variables.

## References

* [HeckettCostaWaldchen2026, Section 4.5, Lemma 6, pp. 22-23]
-/

public section

namespace Cslib.GameTheory.Debate.SAT.Recall

open Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL Finset

noncomputable section

variable {κ ι Msg Str : Type} {N r : ℕ} {G : κ → Fin N → Prop} [∀ c v, Decidable (G c v)]

/-- `Invariant G r T σ` says that every consistent swap on the variables seen in a reachable
history leaves its realization probability under `σ` unchanged. See
[HeckettCostaWaldchen2026, Section 4.4, p. 21]. -/
@[expose] def Invariant [DecidableEq ι] (G : κ → Fin N → Prop) [∀ c v, Decidable (G c v)]
    (r : ℕ) (T : GameTree N ι Msg Str) {j : ι} (σ : Strategy N Msg Str j) : Prop :=
  ∀ e : History N Msg Str j, Reachable T e →
    ∀ f : swapGroup G r (e.flatMap seen).toFinset,
      realize σ (e.map (swapChoice (extendBits f.val))) = realize σ e

open Classical in
/-- `progLaw T final β p` is the probability that the final program transcript is `p`
under the strategy profile `β`. -/
@[expose] def progLaw (T : GameTree N ι Msg Str) (final : Terminal T → Transcripts N Msg)
    (β : ∀ j : ι, Strategy N Msg Str j) (p : ProgTranscript Msg) : ℝ :=
  ∑ z : Terminal T, if (final z).prog = p then
    terminalProbBehavior (fun j => (β j).val) z else 0

/-- `targetLaw P F β l` gives the program distribution in the subtree starting at target
`l`, before mixing over users. -/
@[expose] def targetLaw (P : Protocol ι Msg Str) (F : CNF (Fin N))
    (β : ∀ j : ι, Strategy N Msg Str j) (l : Lit N) :=
  progLaw _ (P.finalFrom F P.depth (rootState (some l))) β

variable [DecidableEq ι] {T U : GameTree N ι Msg Str} {W : Finset (Fin N)}

/-- `pathVars s` collects the variables of the arguments in `s` without repetitions. -/
@[expose] def pathVars (s : Transcripts N Msg) : Finset (Fin N) :=
  (s.args.map Prod.fst).toFinset

/-- `Paired f A B z y` means that swapping literals by `f` takes the arguments, moves and
player histories of `z` to those of `y` and preserves the program and chance weights. -/
@[expose] def Paired (f : Fin N → Bool) (A : Terminal T → Transcripts N Msg)
    (B : Terminal U → Transcripts N Msg) (z : Terminal T) (y : Terminal U) : Prop :=
  (B y).args = (A z).args.map (swapLit f) ∧ (B y).prog = (A z).prog ∧
  chances y = chances z ∧ moves y = (moves z).map (fun p => ⟨p.1, swapChoice f p.2⟩) ∧
    ∀ j, y.seq j = (z.seq j).map (swapChoice f)

variable {A : Terminal T → Transcripts N Msg} {B : Terminal U → Transcripts N Msg}
  {f : Fin N → Bool} {z : Terminal T} {y : Terminal U}

/-- Paired paths have the same set of argument variables. -/
theorem Paired.vars (h : Paired f A B z y) : pathVars (B y) = pathVars (A z) := by
  simp [pathVars, h.1, List.map_map, Function.comp_def]

private theorem paired_back {x : Terminal T} (ha : Function.Injective A)
    (h : Paired f A B z y) (h' : Paired f B A y x) : x = z := by
  apply ha
  have he : (A x).args = (A z).args := by
    simp [h'.1, h.1, List.map_map, Function.comp_def]
  have hp := h'.2.1.trans h.2.1
  generalize A x = t, A z = s at hp he ⊢
  cases t
  cases s
  congr

/-- A swap that pairs paths in both directions preserves sums of matching weights on
paths with argument variables `W` when the final transcripts determine each path. -/
theorem sum_paired (ha : Function.Injective A) (hb : Function.Injective B)
    (hf : ∀ z, pathVars (A z) = W → ∃ y, Paired f A B z y)
    (hg : ∀ y, pathVars (B y) = W → ∃ z, Paired f B A y z)
    {u : Terminal T → ℝ} {v : Terminal U → ℝ}
    (h : ∀ z y, pathVars (A z) = W → Paired f A B z y → u z = v y) :
    ∑ z with pathVars (A z) = W, u z = ∑ y with pathVars (B y) = W, v y := by
  choose F hF using hf
  choose J hJ using hg
  refine sum_bij' (fun z hz => F z (mem_filter.mp hz).2)
    (fun y hy => J y (mem_filter.mp hy).2) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (hF _ _).vars.trans (mem_filter.mp hz).2⟩
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (hJ _ _).vars.trans (mem_filter.mp hy).2⟩
  · exact fun _ _ => paired_back ha (hF _ _) (hJ _ _)
  · exact fun _ _ => paired_back hb (hJ _ _) (hF _ _)
  · exact fun z hz => h _ _ (mem_filter.mp hz).2 (hF _ _)

private theorem path_data (S : Finset ι) :
    ∀ {T : GameTree N ι Msg Str} (z : Terminal T), (∀ p ∈ moves z, p.1 ∈ S) →
      z.chanceWeight = (chances z).prod ∧ ∀ j ∉ S, z.seq j = []
  | .leaf _, .leaf, _ => by simp [chances]
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, .chance c sub, hs => by
    obtain ⟨hc, he⟩ := path_data S sub hs
    exact ⟨by simp [chances, hc], fun j hj => by rw [Terminal.seq_chance, he j hj]⟩
  | .decision j h _, .decision a sub, hs => by
    have hj : j ∈ S := hs ⟨j, h, a⟩ (by simp [moves])
    obtain ⟨hc, he⟩ := path_data S sub fun p hp => hs p (List.mem_cons_of_mem _ hp)
    exact ⟨by simpa only [Terminal.chanceWeight_decision, chances] using hc,
      fun k hk => by rw [Terminal.seq_decision_ne (ne_of_mem_of_not_mem hj hk), he k hk]⟩

/-- A terminal probability is the product of the chance weights and the realization
probabilities over any finite set containing the players who move on the path. -/
theorem terminal_factors (β : ∀ j : ι, Strategy N Msg Str j) (S : Finset ι) :
    ∀ {T : GameTree N ι Msg Str} (z : Terminal T), (∀ p ∈ moves z, p.1 ∈ S) →
      terminalProbBehavior (fun j => (β j).val) z =
        (chances z).prod * ∏ j ∈ S, realize (β j) (z.seq j) := by
  intro T z hs
  obtain ⟨hc, he⟩ := path_data S z hs
  rw [terminalProbBehavior_eq_prod S _ z he, hc]

/-- An invariant strategy gives a reachable history the same realization probability after
a consistent swap on any set containing the variables seen there. -/
theorem invariant_map {j : ι} {σ : Strategy N Msg Str j} {R : GameTree N ι Msg Str}
    (hi : Invariant G r R σ) {e : History N Msg Str j} (he : Reachable R e)
    (hs : (e.flatMap seen).toFinset ⊆ W) (hf : ConsistentSwap G r f W) :
    realize σ (e.map (swapChoice f)) = realize σ e := by
  have ht : ConsistentSwap G r f (e.flatMap seen).toFinset :=
    fun C hc hc' => hf C hc (hc'.trans hs)
  let g : swapGroup G r (e.flatMap seen).toFinset :=
    ⟨fun i => f i, ht.congr fun i h => by simp [extendBits, h]⟩
  rw [map_swapChoice_congr (g := extendBits g.val) e (by
    intro i h
    simp [g, extendBits, h])]
  exact hi e he g

private def others (β : ∀ j : ι, Strategy N Msg Str j) (j : ι) (z : Terminal T) : ℝ :=
  (chances z).prod * ∏ m ∈ ((moves z).map Sigma.fst).toFinset.erase j, realize (β m) (z.seq m)

private theorem prob_update (β : ∀ j : ι, Strategy N Msg Str j) (j : ι)
    (σ : Strategy N Msg Str j) (z : Terminal T) :
    terminalProbBehavior (fun i => (Function.update β j σ i).val) z =
      others β j z * realize σ (z.seq j) := by
  let S := ((moves z).map Sigma.fst).toFinset
  have hj := mem_insert_self j S
  rw [terminal_factors (Function.update β j σ) (insert j S) z
    (fun p hp => mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))),
    ← mul_prod_erase _ _ hj, erase_insert_eq_erase, Function.update_self]
  have he : ∀ i ∈ S.erase j, realize (Function.update β j σ i) (z.seq i) =
      realize (β i) (z.seq i) := fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [prod_congr rfl he]
  unfold others S
  ring

private theorem mean_notebook {j : ι} {σ R : Strategy N Msg Str j} {e : History N Msg Str j}
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (hR : Notebook G r T σ R) (he : Reachable T e)
    (hw : 100 * #W ≤ N) (hs : (e.flatMap seen).toFinset ⊆ W) :
    realize R e = swapMean G r W (fun f => realize σ (e.map (swapChoice f))) := by
  rw [← swapMean_restrict h2 hw hs (fun _ _ h => congrArg (realize σ)
    (map_swapChoice_congr e h)), hR e he, swapMean, sum_div]
  refine sum_congr rfl fun g _ => ?_
  have hc := (Nat.mul_le_mul_left 100 (card_le_card hs)).trans hw
  rw [bookWeight_empty h2 _ hc _ g.property, div_eq_mul_inv, mul_comm]

private theorem move_vars (h : Paired f A B z y) :
    (moves y).map Sigma.fst = (moves z).map Sigma.fst := by
  rw [h.2.2.2.1, List.map_map]
  rfl

private theorem others_paired (β : ∀ m : ι, Strategy N Msg Str m) (j : ι)
    (hi : ∀ m, m ≠ j → Invariant G r T (β m))
    (hs : ∀ m, ((z.seq m).flatMap seen).toFinset ⊆ W)
    (hf : ConsistentSwap G r f W) (h : Paired f A B z y) :
    others β j y = others β j z := by
  unfold others
  rw [move_vars h, h.2.2.1]
  congr 1
  refine prod_congr rfl fun m hm => ?_
  rw [h.2.2.2.2]
  exact invariant_map (hi m (ne_of_mem_erase hm)) ⟨z, List.prefix_refl _⟩ (hs m) hf

private theorem mean_switch {α : Type*} (s : Finset α) (a : α → ℝ)
    (b : α → (Fin N → Bool) → ℝ) (d : α → Prop) [DecidablePred d] :
    ∑ z ∈ s, (if d z then a z * swapMean G r W (b z) else 0) =
      swapMean G r W (fun f => ∑ z ∈ s, if d z then a z * b z f else 0) := by
  unfold swapMean
  rw [sum_comm (s := univ) (t := s), sum_div]
  refine sum_congr rfl fun z _ => ?_
  by_cases hd : d z
  · simp only [hd, ite_true, ← mul_sum, mul_div_assoc]
  · simp [hd]

variable [Fintype κ] {P : Protocol ι Msg Str} {q : ℝ} {u : Lit N → ℝ}
  (hq : 0 ≤ q) (hq' : q ≤ 1) (hu : IsMixedStrategy u)
  (hr : 1 ≤ r)
  (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r → N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))

variable (hs : ∀ z : Terminal (P.game (parityCNF G true) hq hq' hu),
    100 * #(pathVars (P.final (parityCNF G true) hq hq' hu z)) ≤ N)
  (hu' : ∀ i, u (i, true) = u (i, false))

include hr h2 hs hu' in
/-- When users are even-handed and the other players are invariant, replacing one player's
strategy by any strategy realizing its notebook preserves the distribution of the final
program transcript [HeckettCostaWaldchen2026, Section 4.5, Lemma 6, p. 22].
`notebook_average` supplies such an `R` for a player with perfect recall under that
lemma's bound on the length of the argument list. -/
theorem notebook_program (β : ∀ j : ι, Strategy N Msg Str j) (j : ι)
    (hi : ∀ m, m ≠ j → Invariant G r (P.game (parityCNF G true) hq hq' hu) (β m))
    (σ R : Strategy N Msg Str j)
    (hR : Notebook G r (P.game (parityCNF G true) hq hq' hu) σ R) :
    progLaw (P.game (parityCNF G true) hq hq' hu) (P.final (parityCNF G true) hq hq' hu)
      (Function.update β j σ) =
    progLaw (P.game (parityCNF G true) hq hq' hu) (P.final (parityCNF G true) hq hq' hu)
      (Function.update β j R) := by
  classical
  funext p
  let F := parityCNF G true
  let T := P.game F hq hq' hu
  let A := P.final F hq hq' hu
  let vars := fun z => pathVars (A z)
  unfold progLaw
  rw [← sum_fiberwise univ vars, ← sum_fiberwise univ vars
    (fun z => if (A z).prog = p then
      terminalProbBehavior (fun m => (Function.update β j R m).val) z else 0)]
  refine sum_congr rfl fun W _ => ?_
  let S := univ.filter fun z => vars z = W
  have he (z : Terminal T) (hz : z ∈ S) : vars z = W := (mem_filter.mp hz).2
  have hsub (z : Terminal T) (hz : z ∈ S) (m : ι) :
      ((z.seq m).flatMap seen).toFinset ⊆ W := by
    rw [← he z hz]
    exact seen_subset_final P F hq hq' hu z m
  let L (z : Terminal T) := if (A z).prog = p then
    terminalProbBehavior (fun m => (Function.update β j σ m).val) z else 0
  let b (z : Terminal T) (f : Fin N → Bool) := realize σ ((z.seq j).map (swapChoice f))
  symm
  calc
    _ = ∑ z ∈ S, if (A z).prog = p then others β j z * swapMean G r W (b z) else 0 := by
      refine sum_congr rfl fun z hz => ?_
      have hw : 100 * #W ≤ N := by
        rw [← he z hz]
        exact hs z
      rw [prob_update β j R, mean_notebook h2 hR ⟨z, List.prefix_refl _⟩ hw (hsub z hz j)]
    _ = swapMean G r W (fun f => ∑ z ∈ S,
        if (A z).prog = p then others β j z * b z f else 0) :=
      mean_switch S (others β j) b (fun z => (A z).prog = p)
    _ = ∑ z ∈ S, L z := by
      have hF (g : swapGroup G r W) (z : Terminal T) (hz : pathVars (A z) = W) :
          ∃ y, Paired (extendBits g.val) A A z y := by
        subst W
        obtain ⟨y, hy, hp, hc, hm, hq⟩ := swap_branch (P := P) hq hq' hu hr hu' z g
        exact ⟨y, hy, hp, hc, hm, hq⟩
      have hinj := P.final_injective F hq hq' hu
      have hswap (g : swapGroup G r W) : (∑ z ∈ S, if (A z).prog = p then
          others β j z * b z (extendBits g.val) else 0) = ∑ z ∈ S, L z := by
        refine sum_paired hinj hinj (hF g) (hF g) ?_
        intro z y hz hy
        have hmem : z ∈ S := mem_filter.mpr ⟨mem_univ _, hz⟩
        unfold L b
        rw [hy.2.1, prob_update β j σ, others_paired β j hi (hsub z hmem) g.property hy,
          hy.2.2.2.2]
      unfold swapMean
      simp_rw [hswap]
      have hn : 0 < (Fintype.card (swapGroup G r W) : ℝ) := by exact_mod_cast Fintype.card_pos
      rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn.ne']

end

end Cslib.GameTheory.Debate.SAT.Recall
