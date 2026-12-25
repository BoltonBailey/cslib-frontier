/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.PerfectInformation
public import CslibFrontier.GameTheory.Debate.SAT.UniformSwap

/-!
# Swapping a branch of a debate

`swap_branch` is Lemma 4 of [HeckettCostaWaldchen2026, Section 4.2]. Let `z` be a terminal
path of the game and `g` a consistent swap on the variables of its arguments. Applying `g` to
every literal on the path gives a terminal path of the same game. The paths have the same
program, the same chance probabilities in the same order and the same debaters moving in
the same order. Each debater sees the swapped context and gives the swapped response.

Users are assumed even-handed, so that the root draw of the swapped target has the same
probability. The assumption `1 ≤ r` is used for the judge's steps. No expansion condition,
length bound or perfect recall is assumed. Paths of probability zero and paths that end at
the fuel bound are included.
-/

public section

namespace Cslib.GameTheory.Debate.SAT.Recall

open Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL Finset

noncomputable section

variable {κ ι Msg Str : Type} {N r : ℕ} {G : κ → Fin N → Prop} [∀ c v, Decidable (G c v)]

/-- Each choice in order, including the moving actor. -/
abbrev Move (N : ℕ) (ι Msg Str : Type) :=
  Σ j : ι, Choice (fun _ => Context N Msg Str) (Act N Msg Str ι) j

/-- Swap literals in the question and the response, leaving messages alone. -/
@[expose] def swapChoice (f : Fin N → Bool) {j : ι} :
    Choice (fun _ => Context N Msg Str) (Act N Msg Str ι) j →
    Choice (fun _ => Context N Msg Str) (Act N Msg Str ι) j
  | ⟨⟨.argument, note, shown⟩, a⟩ =>
    ⟨⟨.argument, note, shown.map (swapLit f)⟩, swapLit f a⟩
  | ⟨⟨.message S h, note, shown⟩, a⟩ =>
    ⟨⟨.message S h, note, shown.map (swapLit f)⟩, a⟩

/-- All individual chance probabilities, including the root draw. -/
@[expose] def chances : {T : GameTree N ι Msg Str} → Terminal T → List ℝ
  | .leaf _, .leaf => []
  | @ExtensiveTree.chance _ _ _ _ _ prob _ _, .chance c sub => prob c :: chances sub
  | .decision _ _ _, .decision _ sub => chances sub

/-- Decisions in their original interleaving across players. -/
@[expose] def moves : {T : GameTree N ι Msg Str} → Terminal T → List (Move N ι Msg Str)
  | .leaf _, .leaf => []
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, .chance _ sub => moves sub
  | .decision j h _, .decision a sub => ⟨j, h, a⟩ :: moves sub

variable [Fintype κ] [DecidableEq ι] {P : Protocol ι Msg Str} {q : ℝ} {u : Lit N → ℝ}
  (hq : 0 ≤ q) (hq' : q ≤ 1) (hu : IsMixedStrategy u)
  (hr : 1 ≤ r) (hu' : ∀ i, u (i, true) = u (i, false))

private def shifted (f : Fin N → Bool) (s : Transcripts N Msg) : Transcripts N Msg :=
  ⟨s.prog, s.args.map (swapLit f)⟩

private def Matches (G : κ → Fin N → Prop) [∀ c v, Decidable (G c v)]
    (r : ℕ) (f : Fin N → Bool) {T U : GameTree N ι Msg Str}
    (endT : Terminal T → Transcripts N Msg) (endU : Terminal U → Transcripts N Msg) : Prop :=
  ∀ z : Terminal T, ConsistentSwap G r f ((endT z).args.map Prod.fst).toFinset →
    ∃ z' : Terminal U, endU z' = shifted f (endT z) ∧ chances z' = chances z ∧
      moves z' = (moves z).map (fun p => ⟨p.1, swapChoice f p.2⟩) ∧
      ∀ j, z'.seq j = (z.seq j).map (swapChoice f)

private theorem shown_shift (f : Fin N → Bool) (s : Transcripts N Msg) (idx : List ℕ) :
    idx.filterMap ((shifted f s).args[·]?) =
      (idx.filterMap (s.args[·]?)).map (swapLit f) := by
  simp [shifted, List.map_filterMap]

private theorem lift_decision (f : Fin N → Bool) (i : ι) {h h' : Context N Msg Str}
    {t : Act N Msg Str ι i h → GameTree N ι Msg Str}
    {t' : Act N Msg Str ι i h' → GameTree N ι Msg Str}
    {a : Act N Msg Str ι i h} {a' : Act N Msg Str ι i h'}
    {z : Terminal (t a)} {z' : Terminal (t' a')}
    (ha : (⟨h', a'⟩ : Choice (fun _ => Context N Msg Str) (Act N Msg Str ι) i) =
      swapChoice f ⟨h, a⟩)
    (hm : moves z' = (moves z).map (fun p => ⟨p.1, swapChoice f p.2⟩))
    (hq : ∀ j, z'.seq j = (z.seq j).map (swapChoice f)) :
    moves (.decision (next := t') a' z') =
      (moves (.decision (next := t) a z)).map (fun p => ⟨p.1, swapChoice f p.2⟩) ∧
    ∀ j, (Terminal.decision (next := t') a' z').seq j =
      ((Terminal.decision (next := t) a z).seq j).map (swapChoice f) := by
  constructor
  · simp only [moves, List.map_cons, hm]
    exact congrArg (fun x => (⟨i, x⟩ : Move N ι Msg Str) :: _) ha
  · intro j
    by_cases hij : i = j
    · subst j
      rw [Terminal.seq_decision_self, Terminal.seq_decision_self, List.map_cons, ha, hq]
    · rw [Terminal.seq_decision_ne hij, Terminal.seq_decision_ne hij, hq]

omit [Fintype κ] in
private theorem ask_matches (F : CNF (Fin N)) (f : Fin N → Bool)
    (recT : Transcripts N Msg → GameTree N ι Msg Str)
    (fin : ∀ s, Terminal (recT s) → Transcripts N Msg)
    (ih : ∀ s, Matches G r f (fin s) (fin (shifted f s)))
    (s : Transcripts N Msg) (i : ι) (req : Request Msg) (note : Str) (idx : List ℕ) :
    Matches G r f (nodeFinal F (.ask i req note idx) s recT fin)
      (nodeFinal F (.ask i req note idx) (shifted f s) recT fin) := by
  cases req with
  | argument =>
    intro z hz
    cases z with | decision a sub =>
    change Lit N at a
    have h := ih ⟨s.prog ++ [Entry.argument], s.args ++ [a]⟩ sub hz
    have ht : shifted f (⟨s.prog ++ [.argument], s.args ++ [a]⟩ : Transcripts N Msg) =
        ⟨s.prog ++ [.argument], (shifted f s).args ++ [swapLit f a]⟩ := by simp [shifted]
    rw [ht] at h
    obtain ⟨z', he, hc, hm, hq⟩ := h
    refine ⟨.decision (swapLit f a) z', he, hc, ?_⟩
    refine lift_decision f i ?_ hm hq
    exact congrArg (fun shown =>
      (⟨⟨.argument, note, shown⟩, swapLit f a⟩ :
        Choice (fun _ => Context N Msg Str) (Act N Msg Str ι) i)) (shown_shift f s idx)
  | message S hS =>
    intro z hz
    cases z with | decision a sub =>
    change ↥S at a
    obtain ⟨z', he, hc, hm, hq⟩ := ih ⟨s.prog ++ [Entry.message a.val], s.args⟩ sub hz
    refine ⟨.decision a z', he, hc, ?_⟩
    refine lift_decision f i ?_ hm hq
    exact congrArg (fun shown =>
      (⟨⟨.message S hS, note, shown⟩, a⟩ :
        Choice (fun _ => Context N Msg Str) (Act N Msg Str ι) i)) (shown_shift f s idx)

include hr in
private theorem matches_tree (P : Protocol ι Msg Str) (f : Fin N → Bool) (n : ℕ)
    (s : Transcripts N Msg) :
    Matches G r f (P.finalFrom (parityCNF G true) n s)
      (P.finalFrom (parityCNF G true) n (shifted f s)) := by
  let F := parityCNF G true
  induction n generalizing s with
  | zero =>
    intro z _
    cases z
    exact ⟨.leaf, rfl, rfl, rfl, fun j => by erw [Terminal.seq_leaf, List.map_nil]⟩
  | succ n ih =>
    change Matches G r f (nodeFinal F (P.op s.prog) s (P.treeFrom F n) (P.finalFrom F n))
      (nodeFinal F (P.op s.prog) (shifted f s) (P.treeFrom F n) (P.finalFrom F n))
    generalize P.op s.prog = op
    cases op with
    | ask i req note idx => exact ask_matches F f _ _ ih s i req note idx
    | stop reward rep =>
      intro z _
      cases z
      exact ⟨.leaf, rfl, rfl, rfl, fun j => by erw [Terminal.seq_leaf, List.map_nil]⟩
    | sample k prob h =>
      intro z hz
      cases z with | chance c sub =>
      obtain ⟨z', he, hc, hm, hq⟩ := ih ⟨s.prog ++ [Entry.coin k c], s.args⟩ sub hz
      exact ⟨.chance c z', he, congrArg (List.cons (prob c)) hc, hm, fun j => by
        erw [Terminal.seq_chance, Terminal.seq_chance, hq]⟩
    | judge idx =>
      let t : Transcripts N Msg := ⟨s.prog ++ [.judged (judge F s.args idx)], s.args⟩
      intro z hz
      have hp := (P.prefix_finalFrom F n t z).2
      have hj : judge F (shifted f s).args idx = judge F s.args idx :=
        judge_map_swapLit (fun l hl => List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨l, hp.subset hl, rfl⟩)) (hz.not_falsifies hr) idx
      have ha := ih t z hz
      have ht : shifted f t =
          (⟨s.prog ++ [.judged (judge F (shifted f s).args idx)], (shifted f s).args⟩ :
            Transcripts N Msg) := by rw [hj]; rfl
      rw [ht] at ha
      exact ha

include hr in
/-- A consistent swap takes a path below one target to a path below the swapped target
with the same program and chance weights. The initial draw is outside both paths. -/
theorem swap_target (P : Protocol ι Msg Str) (f : Fin N → Bool) (l l' : Lit N)
    (hl : swapLit f l = l')
    (z : Terminal (P.treeFrom (parityCNF G true) P.depth (rootState (some l))))
    (hf : ConsistentSwap G r f
      ((P.finalFrom (parityCNF G true) P.depth
        (rootState (some l)) z).args.map Prod.fst).toFinset) :
    let F := parityCNF G true
    let A := P.finalFrom F P.depth (rootState (some l))
    let B := P.finalFrom F P.depth (rootState (some l'))
    ∃ y, (B y).args = (A z).args.map (swapLit f) ∧ (B y).prog = (A z).prog ∧
      chances y = chances z ∧ moves y = (moves z).map (fun p => ⟨p.1, swapChoice f p.2⟩) ∧
        ∀ j, y.seq j = (z.seq j).map (swapChoice f) := by
  have hh := matches_tree (G := G) hr P f P.depth (rootState (some l)) z hf
  have he : shifted f (rootState (Msg := Msg) (some l)) = rootState (some l') := by
    subst l'
    rfl
  rw [he] at hh
  obtain ⟨y, hy, hc, hm, hs⟩ := hh
  have hprog := congrArg Transcripts.prog hy
  exact ⟨y, congrArg Transcripts.args hy, hprog, hc, hm, hs⟩

include hr hu' in
/-- Swapping a debate [HeckettCostaWaldchen2026, Section 4.2, Lemma 4, p. 19].
The ordered moves keep their actors. The final programs agree, so their initial
segments give the same program at every step, including deterministic judge operations. -/
theorem swap_branch (z : Terminal (P.game (parityCNF G true) hq hq' hu))
    (g : swapGroup G r ((P.final (parityCNF G true) hq hq' hu z).args.map Prod.fst).toFinset) :
    let f := extendBits g.val
    ∃ z' : Terminal (P.game (parityCNF G true) hq hq' hu),
      (P.final (parityCNF G true) hq hq' hu z').args =
        (P.final (parityCNF G true) hq hq' hu z).args.map (swapLit f) ∧
      (P.final (parityCNF G true) hq hq' hu z').prog =
        (P.final (parityCNF G true) hq hq' hu z).prog ∧
      chances z' = chances z ∧
      moves z' = (moves z).map (fun p => ⟨p.1, swapChoice f p.2⟩) ∧
      ∀ j, z'.seq j = (z.seq j).map (swapChoice f) := by
  intro f
  cases z with | chance o sub =>
  have hf : ConsistentSwap G r f
      ((P.finalFrom (parityCNF G true) P.depth (rootState o) sub).args.map Prod.fst).toFinset :=
    g.property
  have hh := matches_tree (G := G) hr P f P.depth (rootState o) sub hf
  have hroot : rootProb q u (o.map (swapLit f)) = rootProb q u o := by
    cases o with
    | none => rfl
    | some l =>
      obtain ⟨i, b⟩ := l
      cases b <;> cases hi : f i <;> simp [swapLit, hi, rootProb, hu']
  have ht : shifted f (rootState (Msg := Msg) o) = rootState (o.map (swapLit f)) := by
    cases o <;> rfl
  rw [ht] at hh
  obtain ⟨z', he, hc, hm, hs⟩ := hh
  have hprog := congrArg Transcripts.prog he
  refine ⟨.chance (o.map (swapLit f)) z', congrArg Transcripts.args he,
    hprog, ?_, hm, fun j => by
        erw [Terminal.seq_chance, Terminal.seq_chance, hs]⟩
  exact congrArg₂ List.cons hroot hc

end

end Cslib.GameTheory.Debate.SAT.Recall
