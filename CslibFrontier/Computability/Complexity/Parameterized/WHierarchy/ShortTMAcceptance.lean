/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.ShortTMAcceptance.Defs
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.ShortTMAcceptance.Membership
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# `W[1]`-completeness of `ShortTMAcceptance`

This module proves that `Cslib.Complexity.Clique` fpt-reduces to
`Cslib.Complexity.ShortTMAcceptance` via a polynomial-time reduction
(`Clique.fptReducible_ShortTMAcceptance`), establishing `W[1]`-hardness
(`ShortTMAcceptance_wHard`). Together with `ShortTMAcceptance_mem_W` (re-exported from
`ShortTMAcceptance.Membership`), `ShortTMAcceptance` is `W[1]`-complete, and `W[1] = FPT` holds
exactly when `ShortTMAcceptance ∈ FPT` (`W_one_eq_FPT_iff_ShortTMAcceptance`).

## Proof idea for hardness

Given a `Clique` instance `(G, m)`, let `vs = G.distinctVertices` and `n = vs.length`. If `n < m`,
no `m`-clique exists and the reduction emits the trivial no-instance `(⟨0, [], []⟩, [], 0)`.
Otherwise, let `k = min n m = m` and build a single-tape nondeterministic Turing machine on the
empty input `[]` whose non-blank tape symbols are vertex indices `u < n` (avoiding dependence on the
magnitude of `G`'s binary vertex labels):

1. **Guessing phase (`k` steps).** Starting from `qWrite 0` on the blank tape, the machine
   nondeterministically writes `k` indices `u < n` moving right, then steps left once into `qPick`.
2. **Checking phase (deterministic, shrinking from the right).** In `qPick`, reading blank `none`
   moves right into the unique halting accepting state `qAcc`. Reading `some u` erases that cell to
   `none`, stores `u` in state `qScan k u`, and scans left across the remaining written indices,
   advancing past `some w` only when `G.adjBool (vs.getD u 0) (vs.getD w 0) = true` (which enforces
   both adjacency and distinctness, since `G.toSimpleGraph` is loopless). On reaching the blank cell
   immediately left of the first written symbol (cell `-1` on the two-way infinite tape), it turns
   right into `qRet`, walks back to the newly erased blank, and steps left into `qPick`.

The constructed accepting run for a `k`-clique has length
`k + 1 + (k ^ 2 + 2 * k + 1) = (k + 1) * (k + 2)`, and every rule uses only left (`.neg`) or right
(`.pos`) head moves, with no outgoing transitions from `qAcc`. Because
`k = min n m ≤ n ≤ |encGraph G|`, the reduction runs in polynomial time in `encCliqueInstance` even
though `m` is encoded in binary.

This is an independent formulation of the classical `W[1]`-completeness of short single-tape
nondeterministic Turing machine acceptance in this library's two-way infinite `BiTape` model and
`FPTReducible` convention (arbitrary, not necessarily computable bound functions, though both
reductions here carry explicit polynomial parameter bounds); see [DowneyFellows1999] and
[FlumGrohe2006] for background (no specific theorem or section locators are asserted, and the
primary texts were not checked against this encoding).

## Main definitions

* `Cslib.Complexity.Clique.toShortTMAcceptance`: the polynomial-time reduction from `Clique` to
  `ShortTMAcceptance`.

## Main results

* `Cslib.Complexity.Clique.toShortTMAcceptance_mem_iff`: correctness of `toShortTMAcceptance`.
* `Cslib.Complexity.Clique.toShortTMAcceptance_steps_le`: the output step bound is at most
  `(x.m + 1) * (x.m + 2)`.
* `Cslib.Complexity.Clique.computableInPolyTime_toShortTMAcceptance`: `toShortTMAcceptance` is
  polynomial-time.
* `Cslib.Complexity.Clique.fptReducible_ShortTMAcceptance`: `Clique` fpt-reduces to
  `ShortTMAcceptance`.
* `Cslib.Complexity.ShortTMAcceptance_wHard`: `ShortTMAcceptance` is `W[1]`-hard.
* `Cslib.Complexity.W_one_eq_FPT_iff_ShortTMAcceptance`: `W[1] = FPT` exactly when
  `ShortTMAcceptance` is in `FPT`.

## References

* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*][FlumGrohe2006]
-/

public section

namespace Cslib.Complexity

open Cslib.Computability.Turing.SingleTape (Cfg)
open Cslib.Turing (BiTape StackTape)
open Relation Turing.MultiTapeTM

namespace Clique

/-! ### Machine construction -/

private def qPick : ℕ := 0
private def qRet : ℕ := 1
private def qAcc : ℕ := 2
private def qWrite (i : ℕ) : ℕ := 3 + i
private def qScan (k u : ℕ) : ℕ := 4 + k + u

/-- Adjacency in `G` between the `u`-th and `w`-th distinct declared vertices. -/
private def adjIdx (G : Graph) (u w : ℕ) : Bool :=
  G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD w 0)

/-- Transition list of the clique-guessing machine for `G` and target size `k`. -/
private def cliqueTransitions (G : Graph) (k : ℕ) : List SingleTapeNTMTransition :=
  let n := G.distinctVertices.length
  let writes := (List.range k).flatMap fun i =>
    (List.range n).map fun u =>
      (⟨qWrite i, none, qWrite (i + 1), some u, .pos⟩ : SingleTapeNTMTransition)
  let picks := (List.range n).map fun u =>
    (⟨qPick, some u, qScan k u, none, .neg⟩ : SingleTapeNTMTransition)
  let scans := (List.range n).flatMap fun u =>
    ((List.range n).filter fun w => adjIdx G u w).map fun w =>
      (⟨qScan k u, some w, qScan k u, some w, .neg⟩ : SingleTapeNTMTransition)
  let scanDone := (List.range n).map fun u =>
    (⟨qScan k u, none, qRet, none, .pos⟩ : SingleTapeNTMTransition)
  let rets := (List.range n).map fun w =>
    (⟨qRet, some w, qRet, some w, .pos⟩ : SingleTapeNTMTransition)
  let fixed : List SingleTapeNTMTransition :=
    [⟨qWrite k, none, qPick, none, .neg⟩,
     ⟨qPick, none, qAcc, none, .pos⟩,
     ⟨qRet, none, qPick, none, .neg⟩]
  writes ++ picks ++ scans ++ scanDone ++ rets ++ fixed

/-- The single-tape NTM guessing `k` indices of `G.distinctVertices` and checking all pairs for
adjacency. -/
private def cliqueMachine (G : Graph) (k : ℕ) : SingleTapeNTMDesc :=
  ⟨qWrite 0, [qAcc], cliqueTransitions G k⟩

/-- Trivial rejecting instance of `ShortTMAcceptance` with step bound `0`. -/
private def noShortTM : ShortTMAcceptanceInstance := ⟨⟨0, [], []⟩, [], 0⟩

/-- **Reduction from `Clique` to `ShortTMAcceptance`.** Given `(G, m)`, emits a rejecting
`0`-step instance when `G.distinctVertices.length < m`, and otherwise runs a single-tape NTM on the
empty input for `(m + 1) * (m + 2)` steps that guesses `m` declared-vertex indices and checks
pairwise adjacency (which also enforces distinctness). -/
def toShortTMAcceptance (x : CliqueInstance) : ShortTMAcceptanceInstance :=
  if decide (x.m ≤ x.graph.distinctVertices.length) then
    let k := min x.graph.distinctVertices.length x.m
    ⟨cliqueMachine x.graph k, [], (k + 1) * (k + 2)⟩
  else noShortTM

/-- The step bound of `toShortTMAcceptance x` is at most `(x.m + 1) * (x.m + 2)`. -/
theorem toShortTMAcceptance_steps_le (x : CliqueInstance) :
    (toShortTMAcceptance x).steps ≤ (x.m + 1) * (x.m + 2) := by
  simp only [toShortTMAcceptance, noShortTM]
  split_ifs
  · dsimp only
    gcongr <;> exact Nat.min_le_right _ _
  · exact Nat.zero_le _

/-! ### Tape-zipper views -/

/-- A contiguous non-blank tape `L.reverse ++ R` with the head on the first element of `L` (or on
the blank immediately left of `R` when `L = []`). -/
private def tapeLeft : List ℕ → List ℕ → BiTape ℕ
  | [], R => ⟨none, ∅, StackTape.mapSome R⟩
  | u :: L, R => ⟨some u, StackTape.mapSome L, StackTape.mapSome R⟩

/-- A contiguous non-blank tape `L.reverse ++ R` with the head on the first element of `R` (or on
the blank immediately right of `L` when `R = []`). -/
private def tapeRight : List ℕ → List ℕ → BiTape ℕ
  | L, [] => ⟨none, StackTape.mapSome L, ∅⟩
  | L, w :: R => ⟨some w, StackTape.mapSome L, StackTape.mapSome R⟩

private theorem step_write_right (L : List ℕ) (u : ℕ) :
    (tapeRight L []).step (some (some u), .pos) = tapeRight (u :: L) [] := rfl

private theorem step_blank_left (L : List ℕ) :
    (tapeRight L []).step (some none, .neg) = tapeLeft L [] := by
  cases L <;> rfl

private theorem step_pop_left (u : ℕ) (L : List ℕ) :
    (tapeLeft (u :: L) []).step (some none, .neg) = tapeLeft L [] := by
  cases L <;> rfl

private theorem step_keep_left (w : ℕ) (L R : List ℕ) :
    (tapeLeft (w :: L) R).step (some (some w), .neg) = tapeLeft L (w :: R) := by
  cases L <;> rfl

private theorem step_blank_right (R : List ℕ) :
    (tapeLeft [] R).step (some none, .pos) = tapeRight [] R := by
  cases R <;> rfl

private theorem step_keep_right (w : ℕ) (L R : List ℕ) :
    (tapeRight L (w :: R)).step (some (some w), .pos) = tapeRight (w :: L) R := by
  cases R <;> rfl

/-! ### Transition-table characterization -/

private theorem mem_cliqueTransitions {G : Graph} {k : ℕ} {r : SingleTapeNTMTransition} :
    r ∈ cliqueTransitions G k ↔
      let n := G.distinctVertices.length
      (∃ i < k, ∃ u < n, r = ⟨qWrite i, none, qWrite (i + 1), some u, .pos⟩) ∨
      (∃ u < n, r = ⟨qPick, some u, qScan k u, none, .neg⟩) ∨
      (∃ u < n, ∃ w < n, adjIdx G u w = true ∧
        r = ⟨qScan k u, some w, qScan k u, some w, .neg⟩) ∨
      (∃ u < n, r = ⟨qScan k u, none, qRet, none, .pos⟩) ∨
      (∃ w < n, r = ⟨qRet, some w, qRet, some w, .pos⟩) ∨
      r = ⟨qWrite k, none, qPick, none, .neg⟩ ∨
      r = ⟨qPick, none, qAcc, none, .pos⟩ ∨
      r = ⟨qRet, none, qPick, none, .neg⟩ := by
  simp only [cliqueTransitions, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false, eq_comm (b := r), or_assoc,
    and_assoc]

/-! ### Completeness: clique to accepting run -/

private theorem steps_ret (G : Graph) (k : ℕ) :
    ∀ (R L : List ℕ), (∀ w ∈ R, w < G.distinctVertices.length) →
      RelatesInSteps (cliqueMachine G k).Step ⟨qRet, tapeRight L R⟩
        ⟨qPick, tapeLeft (R.reverse ++ L) []⟩ (R.length + 1)
  | [], L, _ => by
    refine .single ⟨⟨qRet, none, qPick, none, .neg⟩,
      mem_cliqueTransitions.mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))),
      rfl, rfl, congrArg (Cfg.mk qPick) (step_blank_left L).symm⟩
  | w :: R, L, hR => by
    have hw := hR w List.mem_cons_self
    have hstep : (cliqueMachine G k).Step ⟨qRet, tapeRight L (w :: R)⟩
        ⟨qRet, tapeRight (w :: L) R⟩ :=
      ⟨⟨qRet, some w, qRet, some w, .pos⟩,
        mem_cliqueTransitions.mpr (.inr (.inr (.inr (.inr (.inl ⟨w, hw, rfl⟩))))),
        rfl, rfl, congrArg (Cfg.mk qRet) (step_keep_right w L R).symm⟩
    simpa [List.reverse_cons, List.append_assoc] using
      (steps_ret G k R (w :: L) fun a ha => hR a (List.mem_cons_of_mem _ ha)).head _ _ _ _ hstep

private theorem steps_scan (G : Graph) (k u : ℕ) (hu : u < G.distinctVertices.length) :
    ∀ (L R : List ℕ), (∀ w ∈ L, w < G.distinctVertices.length ∧ adjIdx G u w = true) →
      RelatesInSteps (cliqueMachine G k).Step ⟨qScan k u, tapeLeft L R⟩
        ⟨qRet, tapeRight [] (L.reverse ++ R)⟩ (L.length + 1)
  | [], R, _ => by
    refine .single ⟨⟨qScan k u, none, qRet, none, .pos⟩,
      mem_cliqueTransitions.mpr (.inr (.inr (.inr (.inl ⟨u, hu, rfl⟩)))),
      rfl, rfl, congrArg (Cfg.mk qRet) (step_blank_right R).symm⟩
  | w :: L, R, hL => by
    obtain ⟨hw, hadj⟩ := hL w List.mem_cons_self
    have hstep : (cliqueMachine G k).Step ⟨qScan k u, tapeLeft (w :: L) R⟩
        ⟨qScan k u, tapeLeft L (w :: R)⟩ :=
      ⟨⟨qScan k u, some w, qScan k u, some w, .neg⟩,
        mem_cliqueTransitions.mpr (.inr (.inr (.inl ⟨u, hu, w, hw, hadj, rfl⟩))),
        rfl, rfl, congrArg (Cfg.mk (qScan k u)) (step_keep_left w L R).symm⟩
    simpa [List.reverse_cons, List.append_assoc] using
      (steps_scan G k u hu L (w :: R) fun a ha => hL a (List.mem_cons_of_mem _ ha)).head
        _ _ _ _ hstep

private theorem steps_pick (G : Graph) (k : ℕ) :
    ∀ (L : List ℕ), (∀ u ∈ L, u < G.distinctVertices.length) →
      L.Pairwise (fun u w => adjIdx G u w = true) →
      RelatesInSteps (cliqueMachine G k).Step ⟨qPick, tapeLeft L []⟩
        ⟨qAcc, tapeRight [] []⟩ (L.length * L.length + 2 * L.length + 1)
  | [], _, _ => by
    refine .single ⟨⟨qPick, none, qAcc, none, .pos⟩,
      mem_cliqueTransitions.mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),
      rfl, rfl, congrArg (Cfg.mk qAcc) (step_blank_right []).symm⟩
  | u :: L, hL, hpw => by
    obtain ⟨huL, hpwL⟩ := List.pairwise_cons.mp hpw
    have hu := hL u List.mem_cons_self
    have hL' : ∀ w ∈ L, w < G.distinctVertices.length :=
      fun w hw => hL w (List.mem_cons_of_mem _ hw)
    have hpop : (cliqueMachine G k).Step ⟨qPick, tapeLeft (u :: L) []⟩
        ⟨qScan k u, tapeLeft L []⟩ :=
      ⟨⟨qPick, some u, qScan k u, none, .neg⟩,
        mem_cliqueTransitions.mpr (.inr (.inl ⟨u, hu, rfl⟩)),
        rfl, rfl, congrArg (Cfg.mk (qScan k u)) (step_pop_left u L).symm⟩
    have hsc := steps_scan G k u hu L [] fun w hw => ⟨hL' w hw, huL w hw⟩
    rw [List.append_nil] at hsc
    have hrt := steps_ret G k L.reverse [] fun w hw => hL' w (List.mem_reverse.mp hw)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hrt
    have hcomb := ((RelatesInSteps.single hpop).trans hsc).trans
      (hrt.trans (steps_pick G k L hL' hpwL))
    have hlen : 1 + (L.length + 1) + (L.length + 1 + (L.length * L.length + 2 * L.length + 1)) =
        (u :: L).length * (u :: L).length + 2 * (u :: L).length + 1 := by
      simp only [List.length_cons]; ring
    exact hlen ▸ hcomb

private theorem steps_write (G : Graph) (k : ℕ) :
    ∀ (L₂ L₁ : List ℕ) (i : ℕ), i + L₂.length = k →
      (∀ u ∈ L₂, u < G.distinctVertices.length) →
      RelatesInSteps (cliqueMachine G k).Step ⟨qWrite i, tapeRight L₁ []⟩
        ⟨qWrite k, tapeRight (L₂.reverse ++ L₁) []⟩ L₂.length
  | [], L₁, i, hi, _ => by
    simp only [List.length_nil, add_zero] at hi
    subst hi; exact .refl _
  | u :: L₂, L₁, i, hi, hL => by
    simp only [List.length_cons] at hi
    have hstep : (cliqueMachine G k).Step ⟨qWrite i, tapeRight L₁ []⟩
        ⟨qWrite (i + 1), tapeRight (u :: L₁) []⟩ :=
      ⟨⟨qWrite i, none, qWrite (i + 1), some u, .pos⟩,
        mem_cliqueTransitions.mpr (.inl ⟨i, by omega, u, hL u List.mem_cons_self, rfl⟩),
        rfl, rfl, congrArg (Cfg.mk (qWrite (i + 1))) (step_write_right L₁ u).symm⟩
    simpa [List.reverse_cons, List.append_assoc] using
      (steps_write G k L₂ (u :: L₁) (i + 1) (by omega)
        fun a ha => hL a (List.mem_cons_of_mem _ ha)).head _ _ _ _ hstep

private theorem acceptsWithin_of_mem_Clique {G : Graph} {k : ℕ}
    (hcl : (⟨G, k⟩ : CliqueInstance) ∈ Clique) :
    (cliqueMachine G k).AcceptsWithin [] ((k + 1) * (k + 2)) := by
  obtain ⟨S, hS, hclique, hcard⟩ := mem_Clique_iff_mk.mp hcl
  let vs := G.distinctVertices
  let L := S.toList.map vs.idxOf
  have hLlen : L.length = k := by simp [L, hcard]
  have hLlt : ∀ u ∈ L, u < vs.length := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact List.idxOf_lt_length_iff.mpr
      (Graph.mem_distinctVertices.mpr (hS v (Finset.mem_toList.mp hv)))
  have hLpw : L.Pairwise (fun u w => adjIdx G u w = true) := by
    rw [List.pairwise_map]
    refine S.nodup_toList.imp_of_mem fun {a b} ha hb hab => ?_
    have ha' : a ∈ G.distinctVertices :=
      Graph.mem_distinctVertices.mpr (hS a (Finset.mem_toList.mp ha))
    have hb' : b ∈ G.distinctVertices :=
      Graph.mem_distinctVertices.mpr (hS b (Finset.mem_toList.mp hb))
    dsimp only [vs]
    rw [adjIdx, Graph.adjBool_eq_true_iff,
      List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr ha'),
      List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hb'),
      List.getElem_idxOf, List.getElem_idxOf]
    exact hclique (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hab
  have hwr := steps_write G k L.reverse [] 0 (by simp [hLlen])
    fun u hu => hLlt u (List.mem_reverse.mp hu)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, hLlen] at hwr
  have hturn : (cliqueMachine G k).Step ⟨qWrite k, tapeRight L []⟩ ⟨qPick, tapeLeft L []⟩ :=
    ⟨⟨qWrite k, none, qPick, none, .neg⟩,
      mem_cliqueTransitions.mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
      rfl, rfl, congrArg (Cfg.mk qPick) (step_blank_left L).symm⟩
  have hpk := steps_pick G k L hLlt hLpw
  rw [hLlen] at hpk
  have hcomb := (hwr.trans (.single hturn)).trans hpk
  have htot : k + 1 + (k * k + 2 * k + 1) = (k + 1) * (k + 2) := by ring
  exact ⟨⟨qAcc, tapeRight [] []⟩, ⟨_, le_rfl, htot ▸ hcomb⟩, by simp [cliqueMachine]⟩

/-! ### Soundness: accepting run to clique -/

/-- Reachability of the unique accepting state `qAcc` in `cliqueMachine G k`. -/
private def ReachesAcc (G : Graph) (k : ℕ) (c : Cfg ℕ ℕ) : Prop :=
  ∃ c', ReflTransGen (cliqueMachine G k).Step c c' ∧ c'.state = qAcc

private theorem ReachesAcc.step_of_ne {G : Graph} {k : ℕ} {c : Cfg ℕ ℕ}
    (h : ReachesAcc G k c) (hne : c.state ≠ qAcc) :
    ∃ r ∈ cliqueTransitions G k, r.state = c.state ∧ r.read = c.tape.head ∧
      ReachesAcc G k (r.apply c) := by
  obtain ⟨c', hrun, hacc⟩ := h
  rcases hrun.cases_head with rfl | ⟨c₁, ⟨r, hr, hs, hread, rfl⟩, hrest⟩
  · exact (hne hacc).elim
  · exact ⟨r, hr, hs, hread, c', hrest, hacc⟩

private theorem reachesAcc_ret {G : Graph} {k : ℕ} :
    ∀ (R L : List ℕ), ReachesAcc G k ⟨qRet, tapeRight L R⟩ →
      ReachesAcc G k ⟨qPick, tapeLeft (R.reverse ++ L) []⟩
  | [], L, h => by
    obtain ⟨r, hr, hs, hread, hnext⟩ := h.step_of_ne (by simp [qRet, qAcc])
    have hr' : r = ⟨qRet, none, qPick, none, .neg⟩ := by
      grind [mem_cliqueTransitions, qPick, qRet, qWrite, qScan, tapeRight]
    subst hr'
    simpa only [SingleTapeNTMTransition.apply, step_blank_left, List.reverse_nil,
      List.nil_append] using hnext
  | w :: R, L, h => by
    obtain ⟨r, hr, hs, hread, hnext⟩ := h.step_of_ne (by simp [qRet, qAcc])
    have hr' : r = ⟨qRet, some w, qRet, some w, .pos⟩ := by
      grind [mem_cliqueTransitions, qPick, qRet, qWrite, qScan, tapeRight]
    subst hr'
    simp only [SingleTapeNTMTransition.apply, step_keep_right] at hnext
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      reachesAcc_ret R (w :: L) hnext

private theorem reachesAcc_scan {G : Graph} {k u : ℕ} :
    ∀ (L R : List ℕ), ReachesAcc G k ⟨qScan k u, tapeLeft L R⟩ →
      (∀ w ∈ L, adjIdx G u w = true) ∧ ReachesAcc G k ⟨qRet, tapeRight [] (L.reverse ++ R)⟩
  | [], R, h => by
    obtain ⟨r, hr, hs, hread, hnext⟩ := h.step_of_ne (by simp [qScan, qAcc]; omega)
    have hr' : r = ⟨qScan k u, none, qRet, none, .pos⟩ := by
      grind [mem_cliqueTransitions, qPick, qRet, qWrite, qScan, tapeLeft]
    subst hr'
    exact ⟨by simp, by simpa only [SingleTapeNTMTransition.apply, step_blank_right,
      List.reverse_nil, List.nil_append] using hnext⟩
  | w :: L, R, h => by
    obtain ⟨r, hr, hs, hread, hnext⟩ := h.step_of_ne (by simp [qScan, qAcc]; omega)
    obtain ⟨hadj, rfl⟩ :
        adjIdx G u w = true ∧ r = ⟨qScan k u, some w, qScan k u, some w, .neg⟩ := by
      grind [mem_cliqueTransitions, qPick, qRet, qWrite, qScan, tapeLeft]
    simp only [SingleTapeNTMTransition.apply, step_keep_left] at hnext
    obtain ⟨hL, hret⟩ := reachesAcc_scan L (w :: R) hnext
    refine ⟨fun a ha => (List.mem_cons.mp ha).elim (· ▸ hadj) (hL a), ?_⟩
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hret

private theorem reachesAcc_pick {G : Graph} {k : ℕ} :
    ∀ (L : List ℕ), ReachesAcc G k ⟨qPick, tapeLeft L []⟩ →
      L.Pairwise (fun u w => adjIdx G u w = true)
  | [], _ => .nil
  | u :: L, h => by
    obtain ⟨r, hr, hs, hread, hnext⟩ := h.step_of_ne (by simp [qPick, qAcc])
    have hr' : r = ⟨qPick, some u, qScan k u, none, .neg⟩ := by
      grind [mem_cliqueTransitions, qPick, qRet, qWrite, qScan, tapeLeft]
    subst hr'
    simp only [SingleTapeNTMTransition.apply, step_pop_left] at hnext
    obtain ⟨huL, hret⟩ := reachesAcc_scan L [] hnext
    rw [List.append_nil] at hret
    have hpk := reachesAcc_ret L.reverse [] hret
    rw [List.reverse_reverse, List.append_nil] at hpk
    exact List.pairwise_cons.mpr ⟨huL, reachesAcc_pick L hpk⟩

private theorem reachesAcc_write {G : Graph} {k : ℕ} (d : ℕ) :
    ∀ (i : ℕ) (L : List ℕ), i + d = k → ReachesAcc G k ⟨qWrite i, tapeRight L []⟩ →
      ∃ L', L'.length = d ∧ (∀ u ∈ L', u < G.distinctVertices.length) ∧
        ReachesAcc G k ⟨qPick, tapeLeft (L' ++ L) []⟩ := by
  induction d with
  | zero =>
    intro i L hi h
    have hik : i = k := by omega
    subst hik
    obtain ⟨r, hr, hs, hread, hnext⟩ := h.step_of_ne (by simp [qWrite, qAcc]; omega)
    have hr' : r = ⟨qWrite i, none, qPick, none, .neg⟩ := by
      grind [mem_cliqueTransitions, qPick, qRet, qWrite, qScan, tapeRight]
    subst hr'
    exact ⟨[], rfl, by simp, by simpa only [SingleTapeNTMTransition.apply, step_blank_left,
      List.nil_append] using hnext⟩
  | succ d ih =>
    intro i L hi h
    obtain ⟨r, hr, hs, hread, hnext⟩ := h.step_of_ne (by simp [qWrite, qAcc]; omega)
    obtain ⟨u, hu, rfl⟩ : ∃ u < G.distinctVertices.length,
        r = ⟨qWrite i, none, qWrite (i + 1), some u, .pos⟩ := by
      grind [mem_cliqueTransitions, qPick, qRet, qWrite, qScan, tapeRight]
    simp only [SingleTapeNTMTransition.apply, step_write_right] at hnext
    obtain ⟨L', hlen, hlt, hpk⟩ := ih (i + 1) (u :: L) (by omega) hnext
    refine ⟨L' ++ [u], by simp [hlen], ?_,
      by simpa only [List.append_assoc, List.singleton_append] using hpk⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hlt a ha
    · exact (List.mem_singleton.mp ha) ▸ hu

private theorem mem_Clique_of_acceptsWithin {G : Graph} {k t : ℕ}
    (h : (cliqueMachine G k).AcceptsWithin [] t) : (⟨G, k⟩ : CliqueInstance) ∈ Clique := by
  obtain ⟨c', ⟨_, _, hrun⟩, hacc⟩ := h
  have hreach : ReachesAcc G k ⟨qWrite 0, tapeRight [] []⟩ :=
    ⟨c', hrun.reflTransGen, by simpa [cliqueMachine] using hacc⟩
  obtain ⟨L, hlen, hlt, hpk⟩ := reachesAcc_write k 0 [] (Nat.zero_add k) hreach
  rw [List.append_nil] at hpk
  have hpw := reachesAcc_pick L hpk
  let vs := G.distinctVertices
  let W := L.map (vs.getD · 0)
  have hWpw : W.Pairwise G.toSimpleGraph.Adj := by
    rw [List.pairwise_map]
    exact hpw.imp fun h => (Graph.adjBool_eq_true_iff G _ _).mp h
  have hWnodup : W.Nodup := hWpw.imp fun h => h.ne
  rw [mem_Clique_iff_mk]
  refine ⟨W.toFinset, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hult := hlt u hu
    rw [List.getD_eq_getElem _ _ hult]
    exact Graph.mem_distinctVertices.mp (List.getElem_mem hult)
  · intro a ha b hb hab
    have := G.toSimpleGraph.symm
    exact hWpw.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  · rw [List.toFinset_card_of_nodup hWnodup, List.length_map, hlen]

/-- **Correctness of `Clique.toShortTMAcceptance`.** -/
theorem toShortTMAcceptance_mem_iff (x : CliqueInstance) :
    toShortTMAcceptance x ∈ ShortTMAcceptance ↔ x ∈ Clique := by
  rcases x with ⟨G, m⟩
  simp only [toShortTMAcceptance, mem_ShortTMAcceptance]
  by_cases hm : m ≤ G.distinctVertices.length
  · simp only [hm, decide_true, ↓reduceIte, Nat.min_eq_right hm]
    exact ⟨mem_Clique_of_acceptsWithin, acceptsWithin_of_mem_Clique⟩
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, noShortTM,
      SingleTapeNTMDesc.acceptsWithin_zero_iff, List.not_mem_nil, false_iff]
    intro hcl
    have hle := Graph.le_card_of_mem_Clique hcl
    rw [← Graph.length_distinctVertices] at hle
    exact hm hle

/-! ### Polynomial-time computability -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

@[local fun_prop]
private theorem computableInPolyTime_adjIdx {G : γ → Graph} {u w : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encGraph)
    (hu : ComputableInPolyTime u encIn encUnary) (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun a => adjIdx (G a) (u a) (w a)) encIn encBool := by
  have hvs := Graph.computableInPolyTime_distinctVertices.comp hG
  exact Graph.computableInPolyTime_adjBool_comp hG
    (ComputableInPolyTime.listGetDWithInput hvs hu 0)
    (ComputableInPolyTime.listGetDWithInput hvs hw 0)

@[local fun_prop]
private theorem computableInPolyTime_cliqueTransitions {G : γ → Graph} {k : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encGraph) (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => cliqueTransitions (G a) (k a))
      encIn (encList encSingleTapeNTMTransition) := by
  have _ := ComputableInPolyTime.unary_to_binary
  polytime [cliqueTransitions, qPick, qRet, qAcc, qWrite, qScan]

end PolyTime

/-- **`Clique.toShortTMAcceptance` is polynomial-time.** -/
theorem computableInPolyTime_toShortTMAcceptance :
    ComputableInPolyTime toShortTMAcceptance encCliqueInstance encShortTMAcceptance := by
  have _ := ComputableInPolyTime.unary_to_binary
  have _ := computableInPolyTime_cliqueTransitions (encIn := encCliqueInstance)
    (G := CliqueInstance.graph) (k := fun x => min x.graph.distinctVertices.length x.m)
    (by fun_prop) (by fun_prop)
  polytime [toShortTMAcceptance, cliqueMachine]

/-- **`Clique` fpt-reduces to `ShortTMAcceptance`**, by a polynomial-time reduction whose step
bound is at most `(k + 1) * (k + 2)`. -/
theorem fptReducible_ShortTMAcceptance :
    FPTReducible encCliqueInstance encShortTMAcceptance CliqueInstance.m
      ShortTMAcceptanceInstance.steps Clique ShortTMAcceptance :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_toShortTMAcceptance
    (h := fun k => (k + 1) * (k + 2)) toShortTMAcceptance_steps_le
    fun x => (toShortTMAcceptance_mem_iff x).symm

/-! ### Concrete execution check on `toShortTMAcceptance` -/

private example :
    toShortTMAcceptance ⟨⟨[], []⟩, 0⟩ ∈ ShortTMAcceptance ∧
    toShortTMAcceptance ⟨⟨[], []⟩, 1⟩ ∉ ShortTMAcceptance ∧
    toShortTMAcceptance ⟨⟨[10, 20], [(10, 20)]⟩, 2⟩ ∈ ShortTMAcceptance ∧
    toShortTMAcceptance ⟨⟨[10, 20], [(10, 10)]⟩, 2⟩ ∉ ShortTMAcceptance ∧
    (toShortTMAcceptance ⟨⟨[10, 20], [(10, 20)]⟩, 2⟩).steps = 12 ∧
    (toShortTMAcceptance ⟨⟨[10, 20], [(10, 20)]⟩, 2⟩).machine.transitions.all
      (fun r => decide (r.move ≠ .zero ∧ r.state ≠ qAcc)) = true := by
  decide

end Clique

/-- **`ShortTMAcceptance` is `W[1]`-hard**, parameterized by the step bound `steps`. -/
theorem ShortTMAcceptance_wHard :
    WHard 1 encShortTMAcceptance ShortTMAcceptanceInstance.steps ShortTMAcceptance :=
  Clique_wHard.trans Clique.fptReducible_ShortTMAcceptance

/-- **`W[1] = FPT` exactly when `ShortTMAcceptance` is in `FPT`**, for every problem type, encoding,
and parameter. -/
theorem W_one_eq_FPT_iff_ShortTMAcceptance :
    (∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (κ : α → ℕ), W 1 enc κ = FPT enc κ) ↔
      ShortTMAcceptance ∈ FPT encShortTMAcceptance ShortTMAcceptanceInstance.steps :=
  ⟨fun h => h _ _ ▸ ShortTMAcceptance_mem_W,
    fun h _ _ _ => Set.Subset.antisymm (ShortTMAcceptance_wHard.subset_FPT h) (FPT_subset_W 1)⟩

end Cslib.Complexity
