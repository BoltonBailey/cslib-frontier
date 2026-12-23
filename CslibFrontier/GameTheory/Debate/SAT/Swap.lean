/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity.Boundary
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.CNF.Parity
import CslibFrontier.Tactic.FinsetCard

/-!
# Consistent swaps of a parity formula

For a bipartite graph `G` between constraints `κ` and variables `V`, the *odd boundary*
of a set `C` of constraints consists of the variables with an odd number of edges into `C`.
We use `Cslib.parityBoundary` on the family of neighborhoods.
A *consistent swap* on a set `W` of variables (after [HeckettCostaWaldchen2026,
Section 4.1]) is an assignment `f`, read on `W`, whose parity vanishes on the odd boundary of every
set of at most `r` constraints whose odd boundary lies inside `W`.

If every set of more than `r` and at most `2 r` constraints has an odd boundary of at least `L`
variables, then every consistent swap on fewer than `L` variables extends to any further variable
(after [HeckettCostaWaldchen2026, Section 3.5 and Lemma 1]; `ConsistentSwap.exists_extend`). So the
consistent swaps on at most `L` variables form a Duplicator strategy with `L` pebbles for the
homogeneous parity formula of `G` (`consistentSwapStrategy`). This packaging is ours.

## Main definitions

* `ConsistentSwap` tests the parity of a swap on small constraints’ boundaries.
* `parityCNF` encodes the parity constraints with a common right-hand side.

## Main results

* `ConsistentSwap.exists_extend` extends a consistent swap by one variable.
* `consistentSwap_singleton` covers both choices on a single variable.
* `exists_prefixSwap` chooses swaps coherently along prefixes.

## References

* [HeckettCostaWaldchen2026]
-/

public section

namespace Cslib.GameTheory.Debate.SAT

open Finset Function Cslib.Logic.PL

variable {κ V : Type*} [Fintype V] [DecidableEq V] (G : κ → V → Prop) [∀ c v, Decidable (G c v)]

/-- `f`, read on `W`, is a consistent swap: its parity vanishes on the odd boundary of every set of
at most `r` constraints whose odd boundary lies inside `W`. -/
@[expose] def ConsistentSwap (r : ℕ) (f : V → Bool) (W : Finset V) : Prop :=
  ∀ C : Finset κ, #C ≤ r → parityBoundary (fun c => {i | G c i}) C ⊆ W →
    parityOn (parityBoundary (fun c => {i | G c i}) C) f = false

/-- The parity formula of `G` with right-hand side `b`: for each constraint, the clauses saying that
the parity of its variables is `b`. For the three-regular graph of [HeckettCostaWaldchen2026,
Section 3.1], `b = true` gives the paper's formula and `b = false` its homogeneous version.
This definition allows arbitrary relations. -/
@[expose] noncomputable def parityCNF [Fintype κ] (b : Bool) : CNF V :=
  (univ : Finset κ).toList.flatMap fun c => CNF.parityOnEq ({v | G c v} : Finset V) b

variable {G}

/-- **Consistent swaps extend** (after [HeckettCostaWaldchen2026, Section 3.5, and Section 4.1,
Lemma 1]). The source states this for its own graph, with the bound `N/100`. Here any graph
and any bound `L` suffice if every set of more than `r` and at most `2 r` constraints has an odd
boundary of at least `L` variables. A consistent swap on fewer than `L` variables then extends to
any further variable. -/
theorem ConsistentSwap.exists_extend {r L : ℕ}
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r → L ≤ #(parityBoundary (fun c => {i | G c i}) C))
    {σ : V → Bool} {W : Finset V} (hσ : ConsistentSwap G r σ W) (hW : #W < L)
    (v : V) :
    ∃ τ : V → Bool, (∀ x ∈ W, τ x = σ x) ∧ ConsistentSwap G r τ (insert v W) := by
  classical
  by_cases hv : v ∈ W
  · exact ⟨σ, fun _ _ => rfl, by rwa [insert_eq_of_mem hv]⟩
  -- If neither value at `v` works, each value has an obstruction through `v`.
  have obstruction (b : Bool) (hb : ¬ ConsistentSwap G r (update σ v b) (insert v W)) :
      ∃ C : Finset κ, #C ≤ r ∧ parityBoundary (fun c => {i | G c i}) C ⊆ insert v W ∧
        v ∈ parityBoundary (fun c => {i | G c i}) C ∧
        parityOn ((parityBoundary (fun c => {i | G c i}) C).erase v) σ = !b := by
    simp only [ConsistentSwap, not_forall, Bool.not_eq_false] at hb
    obtain ⟨C, hC, hsub, hpar⟩ := hb
    have hvC : v ∈ parityBoundary (fun c => {i | G c i}) C := by
      by_contra hvC
      have hsubW : parityBoundary (fun c => {i | G c i}) C ⊆ W := fun x hx =>
        (mem_insert.1 (hsub hx)).resolve_left fun h => hvC (h ▸ hx)
      rw [parityOn_update_of_notMem hvC, hσ C hC hsubW] at hpar
      exact Bool.false_ne_true hpar
    refine ⟨C, hC, hsub, hvC, ?_⟩
    rw [parityOn_eq_xor_erase hvC, update_self,
      parityOn_update_of_notMem (notMem_erase v _)] at hpar
    cases b <;> simpa using hpar
  by_contra hne
  push Not at hne
  have hfail (b : Bool) : ¬ ConsistentSwap G r (update σ v b) (insert v W) :=
    hne _ fun x hx => update_of_ne (ne_of_mem_of_not_mem hx hv) _ _
  obtain ⟨C₀, hC₀, hsub₀, hv₀, hpar₀⟩ := obstruction false (hfail false)
  obtain ⟨C₁, hC₁, hsub₁, hv₁, hpar₁⟩ := obstruction true (hfail true)
  -- Their symmetric difference has its odd boundary inside `W` and odd parity there.
  set D := symmDiff C₀ C₁
  have hsubD : parityBoundary (fun c => {i | G c i}) D ⊆ W := by
    intro x hx
    rw [parityBoundary_symmDiff, Finset.mem_symmDiff] at hx
    rcases hx with ⟨hx₀, hx₁⟩ | ⟨hx₁, hx₀⟩
    · exact (mem_insert.1 (hsub₀ hx₀)).resolve_left fun h => hx₁ (h ▸ hv₁)
    · exact (mem_insert.1 (hsub₁ hx₁)).resolve_left fun h => hx₀ (h ▸ hv₀)
  have hparD : parityOn (parityBoundary (fun c => {i | G c i}) D) σ = true := by
    rw [parityBoundary_symmDiff, parityOn_symmDiff, parityOn_eq_xor_erase hv₀,
      parityOn_eq_xor_erase hv₁, hpar₀, hpar₁]
    cases σ v <;> rfl
  have hcardD : #D ≤ 2 * r := by
    finset_card [symmDiff_subset_union (s := C₀) (t := C₁)]
  rcases le_or_gt #D r with hD | hD
  · rw [hσ D hD hsubD] at hparD
    exact Bool.false_ne_true hparD
  · have := (h2 D hD hcardD).trans (card_le_card hsubD)
    omega

/-- A consistent swap satisfies all homogeneous clauses supported on its variables. -/
theorem ConsistentSwap.not_falsifies [Fintype κ] {r : ℕ} {σ : V → Bool}
    {d : Finset V} (h : ConsistentSwap G r σ d) (hr : 1 ≤ r) :
    ∀ cl ∈ parityCNF G false, ¬ CNF.Falsifies σ d cl := by
  intro cl hcl hfal
  obtain ⟨c, -, hcl⟩ := List.mem_flatMap.1 hcl
  simp only [CNF.parityOnEq, List.mem_map, mem_toList, mem_filter, mem_powerset] at hcl
  obtain ⟨A, ⟨-, hA⟩, rfl⟩ := hcl
  set B : Finset V := {v | G c v}
  have hB (i : V) (hi : i ∈ B) : i ∈ d ∧ σ i = decide (i ∈ A) := by
    have := hfal (i, !decide (i ∈ A)) (Clause.mem_exclude.2 ⟨hi, rfl⟩)
    exact ⟨this.1, by simpa using this.2⟩
  have hpar := h {c} (by simpa using hr) (by
    rw [parityBoundary_singleton]; exact fun i hi => (hB i hi).1)
  rw [parityBoundary_singleton, parityOn_congr fun i hi => (hB i hi).2] at hpar
  exact hA hpar

/-- **The consistent swaps form a Duplicator strategy** with `L` pebbles for the homogeneous parity
formula of `G`, when `1 ≤ r` and every set of more than `r` and at most `2 r` constraints has an
odd boundary of at least `L` variables. After [HeckettCostaWaldchen2026, Section 3.5 and
Lemma 1]. The packaging as an Atserias-Dalmau strategy is ours. -/
@[expose]
noncomputable def consistentSwapStrategy [Fintype κ] (r L : ℕ) (hr : 1 ≤ r)
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r → L ≤ #(parityBoundary (fun c => {i | G c i}) C)) :
    CNF.DuplicatorStrategy (parityCNF G false) L where
  Mem σ d := #d ≤ L ∧ ConsistentSwap G r σ d
  nonempty := ⟨fun _ => false, ∅, by simp, fun C _ h => by
    rw [subset_empty.1 h]; exact parityOn_empty _⟩
  card_le h := h.1
  restrict h hed := ⟨(card_le_card hed).trans h.1, fun C hC hsub => h.2 C hC (hsub.trans hed)⟩
  extend h hd v := by
    obtain ⟨τ, hτ, hc⟩ := ConsistentSwap.exists_extend h2 h.2 hd v
    exact ⟨τ, hτ, (card_insert_le v _).trans (by omega), hc⟩
  not_falsifies := fun h => h.2.not_falsifies hr

/-- Both choices on a single variable are consistent if no set of at most `r` constraints
has exactly one odd neighbor [HeckettCostaWaldchen2026, Section 4.1, Lemma 1]. -/
theorem consistentSwap_singleton {r : ℕ}
    (h1 : ∀ C : Finset κ, #C ≤ r → #(parityBoundary (fun c => {i | G c i}) C) ≠ 1)
    (σ : V → Bool) (i : V) :
    ConsistentSwap G r σ {i} := by
  intro C hC hsub
  rcases subset_singleton_iff.1 hsub with h | h
  · rw [h]; exact parityOn_empty _
  · exact absurd (by rw [h]; rfl) (h1 C hC)

/-- The position that swaps one variable `i` belongs to the strategy, when no set of at most `r`
constraints has an odd boundary of exactly one variable and `1 ≤ L`. This is the requirement
`ψ((i)) = (1)` of [HeckettCostaWaldchen2026, Sections 3.4 and 3.5]. -/
theorem consistentSwapStrategy_mem_single [Fintype κ] {r L : ℕ} (hr : 1 ≤ r)
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r → L ≤ #(parityBoundary (fun c => {i | G c i}) C))
    (h1 : ∀ C : Finset κ, #C ≤ r → #(parityBoundary (fun c => {i | G c i}) C) ≠ 1)
    (hL : 1 ≤ L) (i : V) :
    (consistentSwapStrategy r L hr h2).Mem (fun _ => true) {i} := by
  exact ⟨by simpa using hL, consistentSwap_singleton h1 _ i⟩

section PrefixSwap

variable {V : Type*} [DecidableEq V] {φ : CNF V} {L : ℕ}

open Classical in
/-- The swap chosen along a reversed sequence: the one-variable swap on a single variable, and at
each new variable an extension of the previous swap given by the strategy, when there is room. -/
private noncomputable def revSwap (S : CNF.DuplicatorStrategy φ L) : List V → V → Bool
  | [] => fun _ => true
  | [_] => fun _ => true
  | v :: w :: r =>
      if h : S.Mem (revSwap S (w :: r)) (w :: r).toFinset ∧ #(w :: r).toFinset < L then
        Classical.choose (S.extend h.1 h.2 v)
      else revSwap S (w :: r)

private theorem revSwap_spec (S : CNF.DuplicatorStrategy φ L) {i : V}
    (hi : S.Mem (fun _ => true) {i}) :
    ∀ r : List V, r.getLast? = some i → r.length ≤ L →
      S.Mem (revSwap S r) r.toFinset ∧ revSwap S r i = true
  | [], h, _ => by simp at h
  | [v], h, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    exact ⟨by simpa [revSwap] using hi, rfl⟩
  | v :: w :: r, hlast, hlen => by
    have hlast' : (w :: r).getLast? = some i := by
      rw [List.getLast?_cons_cons] at hlast; exact hlast
    have hlen' : (w :: r).length ≤ L := by simp only [List.length_cons] at hlen ⊢; omega
    obtain ⟨hmem, htrue⟩ := revSwap_spec S hi (w :: r) hlast' hlen'
    have hcard : #(w :: r).toFinset < L := by
      have := List.toFinset_card_le (w :: r); simp only [List.length_cons] at hlen this ⊢; omega
    have hcond : S.Mem (revSwap S (w :: r)) (w :: r).toFinset ∧ #(w :: r).toFinset < L :=
      ⟨hmem, hcard⟩
    have hspec := Classical.choose_spec (S.extend hcond.1 hcond.2 v)
    have hi_mem : i ∈ (w :: r).toFinset :=
      List.mem_toFinset.2 (List.mem_of_getLast? hlast')
    refine ⟨?_, ?_⟩
    · simp only [revSwap, dite_eq_left hcond]
      rw [show (v :: w :: r).toFinset = insert v (w :: r).toFinset by simp]
      exact hspec.2
    · simp only [revSwap, dite_eq_left hcond]
      rw [hspec.1 i hi_mem, htrue]

private theorem revSwap_suffix (S : CNF.DuplicatorStrategy φ L) {r₀ : List V} :
    ∀ r : List V, r₀ <:+ r → ∀ x ∈ r₀, revSwap S r x = revSwap S r₀ x
  | [], h, x, hx => by simp [List.suffix_nil.1 h]
  | v :: r, h, x, hx => by
    rcases List.suffix_cons_iff.1 h with rfl | h'
    · rfl
    · have ih := revSwap_suffix S r h' x hx
      have hxr : x ∈ r := h'.subset hx
      obtain ⟨w, r', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hxr)
      rw [← ih]
      by_cases hcond : S.Mem (revSwap S (w :: r')) (w :: r').toFinset ∧ #(w :: r').toFinset < L
      · conv_lhs => rw [revSwap, dite_eq_left hcond]
        exact (Classical.choose_spec (S.extend hcond.1 hcond.2 v)).1 x (List.mem_toFinset.2 hxr)
      · conv_lhs => rw [revSwap, dite_eq_right hcond]

/-- **Coherent swaps** (after [HeckettCostaWaldchen2026, Section 3.4]) from any Duplicator strategy
with `L` pebbles that contains the one-variable swap of `i`: to every sequence of variables starting
at `i` with at most `L` terms, a position of the strategy on its variables that swaps `i`, chosen
coherently along prefixes. Here sequences may contain repeats. The source removes duplicates
before applying `ψ`. -/
theorem exists_prefixSwap (S : CNF.DuplicatorStrategy φ L) {i : V}
    (hi : S.Mem (fun _ => true) {i}) :
    ∃ ψ : List V → V → Bool,
      (∀ s : List V, s.head? = some i → s.length ≤ L → S.Mem (ψ s) s.toFinset ∧ ψ s i = true) ∧
      ∀ s t : List V, s <+: t → ∀ x ∈ s, ψ t x = ψ s x := by
  refine ⟨fun s => revSwap S s.reverse, fun s hhead hlen => ?_, fun s t hst => ?_⟩
  · have := revSwap_spec S hi s.reverse (by rw [List.getLast?_reverse]; exact hhead)
      (by simpa using hlen)
    simpa using this
  · intro x hx
    exact revSwap_suffix S t.reverse (List.reverse_suffix.2 hst) x (List.mem_reverse.2 hx)

end PrefixSwap

end Cslib.GameTheory.Debate.SAT
