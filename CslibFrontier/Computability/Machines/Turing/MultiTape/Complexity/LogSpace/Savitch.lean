/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Midpoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.RadixRounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Savitch's theorem for general space bounds

A nondeterministic machine whose computation paths on an input of length `n` visit at most `S`
work cells is simulated by a deterministic machine within space `O((S + log₂ n + 1) ^ 2)`: this is
Savitch's theorem [Savitch1970]. No constructibility of `S` is assumed; as in Sipser's proof of
Theorem 8.5 [Sipser2013], the simulation tries growing bounds. It runs Savitch's midpoint recursion
(`Cslib.Reachability.reach`) on the compact configuration graph of the machine
(`Turing.MultiTapeNTM.ConfigurationGraph`), whose vertices omit the input. A vertex of the graph of
radix `B` is stored as a word of `W = O(log B)` bits, so a chain of at most `W + 1` frames of the
recursion has `O(W ^ 2)` bits. The input is never copied: the edge test at the bottom of the
recursion needs exactly one input bit, at the input head of its source vertex.

No machine is built by hand, and the recursion is not specified here: it is the midpoint
recursion `Cslib.Reachability.reach`, which
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.reach` runs within the space of one chain of frames
for any
edge test of two stored words and the input. This file supplies the edge test of the graph on
words in that form (`Turing.MultiTapeNTM.SquareSavitch.inputEdge_inSpace`); it reads the one input
bit it needs at a computed position. The search over the radices is a loop of
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.loopWith` whose registers are the radix and the
answer.

The space bound `S` is not computed. The search tries the radices
`roundRadix State n j = 4 ^ j * startRadix State n` of
`Turing.MultiTapeNTM.ConfigurationGraph.roundRadix` in turn, the radices of Immerman's inductive
counting for nondeterministic space; Sipser's proof of Theorem 8.5 likewise tries the space bounds
`1, 2, 3, …` and checks whether the machine uses more. In round `j`, a first recursion asks
whether an overflowing vertex, one with a step leaving the radix, is reachable from the start
vertex; if it is, the search moves on to round `j + 1`. Otherwise every reachable view fits the
radix, and a second recursion on the same graph asks whether an accepting halted vertex is
reachable, which decides acceptance. A machine
within space `S` has no reachable overflow from round `4 * S + 1` on
(`Turing.MultiTapeNTM.ConfigurationGraph.fits_roundRadix_of_runsInSpace`), so every round has
vertices of `O(S + log₂ n + 1)` bits. To have a single target, the graph on words gains a sink, the
word of `W` ones: every target vertex steps to it
(`Turing.MultiTapeNTM.SquareSavitch.sinkReach_eq_true_iff`).

The sublinear form of Savitch's theorem is the extension stated in the final paragraph of
Section 8.4 of Sipser's third edition, just before Section 8.5 (p. 351): "We can extend Savitch's
theorem to hold for sublinear space bounds down to f(n) ≥ log n." Sipser's Theorem 8.5 itself
assumes `f(n) ≥ n`, and Arora and Barak's Theorem 4.14 assumes a space-constructible bound
`S(n) ≥ log n`. In the extension, the machine has a read-only input tape, and the configurations of
the machine on the input `w` record the state, the work tapes and the head positions but not `w`.
Here these are the vertices of the compact configuration graph, and the edge test reads the one
input bit it needs. The sources state the theorem for languages decided by
nondeterministic machines whose branches all halt; the statement here also covers machines that
only recognize the problem (branches may run forever), arbitrary per-instance bounds without
constructibility, and arbitrary instances under an encoding into `List Bool`.

## Main definitions

* `Turing.MultiTapeNTM.SquareSavitch.wordEdge`: the edges of the graph on words, given the round
  mode and the input bit at the source.
* `Turing.MultiTapeNTM.SquareSavitch.sinkReach`: the recursion from the start vertex to the sink.
* `Turing.MultiTapeNTM.SquareSavitch.search`: a round of the search over the radices.

## Main results

* `Turing.MultiTapeNTM.SquareSavitch.relatesWithinSteps_sink_iff`,
  `Turing.MultiTapeNTM.SquareSavitch.reach_sink_eq_true_iff`,
  `Turing.MultiTapeNTM.SquareSavitch.reflTransGen_sink_iff_of_pack`: general reachability to an
  all-ones sink in any packed fixed-width word graph (instantiated by both classic and time-bounded
  Savitch simulations).
* `Turing.MultiTapeNTM.SquareSavitch.sinkReach_true_iff`,
  `Turing.MultiTapeNTM.SquareSavitch.sinkReach_false_iff`: the recursion decides reachable overflow,
  and without it acceptance.
* `Turing.MultiTapeNTM.SquareSavitch.inputEdge_inSpace`: the edge test, from two stored words,
  the stored radix and the input.
* `Turing.MultiTapeNTM.SquareSavitch.reach_sink_inSpace`,
  `Turing.MultiTapeNTM.SquareSavitch.sinkReach_inSpace`: parameterized midpoint recursion to the
  all-ones sink and its specialization to a Savitch round, within the space of its frames.
* `Turing.MultiTapeNTM.SquareSavitch.decidableInTimeAndSpace_of_searchLoop`: deterministic
  space-bounded decision extracted from an invariant-bounded answer-bearing search loop.
* `Turing.MultiTapeNTM.exists_decidableInTimeAndSpace_sq`: **Savitch's theorem**: a problem
  recognized by a nondeterministic machine within space `S` is decided by a deterministic machine
  within space `O((S + log₂ n + 1) ^ 2)`.

## References

* [W. J. Savitch, *Relationships between nondeterministic and deterministic tape
  complexities*][Savitch1970]; journal text not inspected (paywalled), so no theorem number or
  page is cited.
* [M. Sipser, *Introduction to the Theory of Computation*, 3rd edition, Theorem 8.5 and its proof,
  and Section 8.4, final paragraph (p. 351)][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Theorem 4.14][AroraBarak09]
* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*][Immerman1988]
-/

public section

namespace Turing.MultiTapeNTM.SquareSavitch

open MultiTapeTM ConfigurationGraph Cslib.Reachability
open Cslib.BitString (lowBits length_lowBits lowBits_lsbValue)

/-! ### The graph on words -/

variable {k : ℕ} {State : Type} [Fintype State] (ntm : MultiTapeNTM k Bool State)

/-- The targets of a round, given the input bit `symbol` at the vertex: the overflowing vertices
in overflow mode, and the accepting halted vertices otherwise. -/
noncomputable def target (overflowMode : Bool) (B n : ℕ) (symbol : Option Bool) (u : ℕ) : Bool :=
  if overflowMode then overflow ntm B n u symbol else bad (k := k) (State := State) B n u

/-- **The edges of the graph on words**, given the round mode and the input bit `symbol` at the
source: the edges of the compact configuration graph between the values of the words, and an edge
from every target vertex to the sink, the word of ones. -/
noncomputable def wordEdge (overflowMode : Bool) (B n : ℕ) (symbol : Option Bool)
    (u v : List Bool) : Bool :=
  edgeWithSymbol ntm B n (ofBits u) (ofBits v) symbol ||
    (target ntm overflowMode B n symbol (ofBits u) && v.all id)

/-- The edges of the graph on words on the input `w`: the input bit is read at the input head of
the source. -/
noncomputable def inputEdge (overflowMode : Bool) (B : ℕ) (w : List Bool) (u v : List Bool) :
    Bool :=
  wordEdge ntm overflowMode B w.length w[queryIndex (k := k) B (ofBits u)]? u v

/-- The target test on an actual input, reading the bit at `queryIndex`. -/
def Target (overflowMode : Bool) (B : ℕ) (w : List Bool) (u : ℕ) : Prop :=
  target ntm overflowMode B w.length w[queryIndex (k := k) B u]? u = true

/-- **The recursion of a round**: Savitch's midpoint recursion at depth `W = vertexWidth k B` on
the graph on words of width `W`, from the start vertex to the sink. -/
noncomputable def sinkReach (overflowMode : Bool) (B : ℕ) (w : List Bool) : Bool :=
  reach (inputEdge ntm overflowMode B w) (vertexWidth k B) (vertexWidth k B)
    (lowBits (vertexWidth k B) (startID ntm B)) (List.replicate (vertexWidth k B) true)

/-- Some overflowing vertex is reachable in the graph of radix `B`. -/
@[expose] def OverflowReachable (B : ℕ) (w : List Bool) : Prop :=
  ∃ u, Relation.ReflTransGen (Edge ntm B w) (startID ntm B) u ∧ Overflow ntm B w u

/-! ### General sink-augmented packed-word reachability -/

section PackedSink

/-- **Bounded-step reachability to an all-ones sink in a packed word graph.** Given `Valid` states
packed at step `m` as `W`-bit words `pack v m` distinct from the all-ones sink
`List.replicate W true`, a word-edge test `stepEdge` simulating `Step` on valid states, and a goal
test `goalTest` characterizing `Goal v m`, the sink is reached within `N` word steps along
`fun a b => stepEdge a b || (goalTest a && b.all id)` iff some `Goal v m` state is reached in
`m < N` steps of `Step`. -/
theorem relatesWithinSteps_sink_iff {V : Type*} {W N : ℕ}
    {Valid : V → Prop} {pack : V → ℕ → List Bool} {Step : V → V → Prop} {Goal : V → ℕ → Prop}
    {stepEdge : List Bool → List Bool → Bool} {goalTest : List Bool → Bool} {v₀ : V}
    (hv₀ : Valid v₀)
    (hlen : ∀ v m, Valid v → (pack v m).length = W)
    (hsink : ∀ v m, Valid v → pack v m ≠ List.replicate W true)
    (hgoal : ∀ v m, Valid v → m < N → (goalTest (pack v m) = true ↔ Goal v m))
    (hstep_fwd : ∀ v m y, Valid v → m < N → y.length = W → stepEdge (pack v m) y = true →
      ∃ v', Valid v' ∧ y = pack v' (m + 1) ∧ Step v v')
    (hstep_bwd : ∀ v v' m, Valid v → m + 1 < N → Step v v' →
      Valid v' ∧ stepEdge (pack v m) (pack v' (m + 1)) = true) :
    Relation.RelatesWithinSteps
      (fun a b => a.length = W ∧ b.length = W ∧ (stepEdge a b || (goalTest a && b.all id)) = true)
      (pack v₀ 0) (List.replicate W true) N ↔
      ∃ v m, m < N ∧ Relation.RelatesInSteps Step v₀ v m ∧ Goal v m := by
  let wordStep (a b : List Bool) : Prop :=
    a.length = W ∧ b.length = W ∧ (stepEdge a b || (goalTest a && b.all id)) = true
  constructor
  · rintro ⟨n, hn, hsteps⟩
    have key : ∀ z m, m ≤ N → Relation.RelatesInSteps wordStep (pack v₀ 0) z m →
        (∃ v j, j < m ∧ Relation.RelatesInSteps Step v₀ v j ∧ Goal v j) ∨
        (∃ v, Valid v ∧ z = pack v m ∧ Relation.RelatesInSteps Step v₀ v m) := by
      intro z m hm h
      induction h with
      | refl => exact .inr ⟨v₀, hv₀, rfl, .refl _⟩
      | tail x y m' _ hxy ih =>
        rcases ih (by omega) with ⟨u, j, hj, hu, hg⟩ | ⟨v, hv, rfl, hvs⟩
        · exact .inl ⟨u, j, Nat.lt_succ_of_lt hj, hu, hg⟩
        · simp only [wordStep, Bool.or_eq_true, Bool.and_eq_true] at hxy
          rcases hxy.2.2 with hs | ⟨hg, -⟩
          · obtain ⟨v', hv', rfl, hvv'⟩ := hstep_fwd v m' y hv (by omega) hxy.2.1 hs
            exact .inr ⟨v', hv', rfl, .tail _ _ _ _ hvs hvv'⟩
          · exact .inl ⟨v, m', Nat.lt_succ_self _, hvs, (hgoal v m' hv (by omega)).mp hg⟩
    rcases key _ n hn hsteps with ⟨v, j, hj, hvs, hg⟩ | ⟨v, hv, hsink_eq, -⟩
    · exact ⟨v, j, hj.trans_le hn, hvs, hg⟩
    · exact absurd hsink_eq.symm (hsink v n hv)
  · rintro ⟨v, m, hm, hsteps, hgv⟩
    have hwalk : ∀ u j, j ≤ m → Relation.RelatesInSteps Step v₀ u j →
        Valid u ∧ Relation.RelatesInSteps wordStep (pack v₀ 0) (pack u j) j := by
      intro u j hj huj
      induction huj with
      | refl => exact ⟨hv₀, .refl _⟩
      | tail x y j' _ hxy ih =>
        obtain ⟨hx, hwx⟩ := ih (by omega)
        obtain ⟨hy, hs⟩ := hstep_bwd x y j' hx (by omega) hxy
        exact ⟨hy, .tail _ _ _ _ hwx ⟨hlen x j' hx, hlen y (j' + 1) hy, by simp [hs]⟩⟩
    obtain ⟨hv, hto⟩ := hwalk v m le_rfl hsteps
    exact ⟨m + 1, hm, .tail _ _ _ m hto
      ⟨hlen v m hv, List.length_replicate, by simp [(hgoal v m hv hm).mpr hgv]⟩⟩

/-- **Savitch's midpoint recursion to an all-ones sink in a packed word graph.** At depth `D`,
`Cslib.Reachability.reach` reaches the all-ones sink iff some `Goal v m` state is reached in
`m < 2 ^ D` steps of `Step`. -/
theorem reach_sink_eq_true_iff {V : Type*} {W D : ℕ}
    {Valid : V → Prop} {pack : V → ℕ → List Bool} {Step : V → V → Prop} {Goal : V → ℕ → Prop}
    {stepEdge : List Bool → List Bool → Bool} {goalTest : List Bool → Bool} {v₀ : V}
    (hv₀ : Valid v₀)
    (hlen : ∀ v m, Valid v → (pack v m).length = W)
    (hsink : ∀ v m, Valid v → pack v m ≠ List.replicate W true)
    (hgoal : ∀ v m, Valid v → m < 2 ^ D → (goalTest (pack v m) = true ↔ Goal v m))
    (hstep_fwd : ∀ v m y, Valid v → m < 2 ^ D → y.length = W → stepEdge (pack v m) y = true →
      ∃ v', Valid v' ∧ y = pack v' (m + 1) ∧ Step v v')
    (hstep_bwd : ∀ v v' m, Valid v → m + 1 < 2 ^ D → Step v v' →
      Valid v' ∧ stepEdge (pack v m) (pack v' (m + 1)) = true) :
    reach (fun a b => stepEdge a b || (goalTest a && b.all id)) W D (pack v₀ 0)
        (List.replicate W true) = true ↔
      ∃ v m, m < 2 ^ D ∧ Relation.RelatesInSteps Step v₀ v m ∧ Goal v m := by
  rw [reach_iff (hlen v₀ 0 hv₀) List.length_replicate]
  exact relatesWithinSteps_sink_iff hv₀ hlen hsink hgoal hstep_fwd hstep_bwd

/-- **Unbounded reachability to an all-ones sink in a packed word graph.** For a step-independent
word packing `pack : V → List Bool`, the sink is reachable in any number of word steps iff some
`Goal` state is reachable along `Step`. -/
theorem reflTransGen_sink_iff_of_pack {V : Type*} {W : ℕ}
    {Valid : V → Prop} {pack : V → List Bool} {Step : V → V → Prop} {Goal : V → Prop}
    {stepEdge : List Bool → List Bool → Bool} {goalTest : List Bool → Bool} {v₀ : V}
    (hv₀ : Valid v₀)
    (hlen : ∀ v, Valid v → (pack v).length = W)
    (hsink : ∀ v, Valid v → pack v ≠ List.replicate W true)
    (hgoal : ∀ v, Valid v → (goalTest (pack v) = true ↔ Goal v))
    (hstep_fwd : ∀ v y, Valid v → y.length = W → stepEdge (pack v) y = true →
      ∃ v', Valid v' ∧ y = pack v' ∧ Step v v')
    (hstep_bwd : ∀ v v', Valid v → Step v v' → Valid v' ∧ stepEdge (pack v) (pack v') = true) :
    Relation.ReflTransGen
      (fun a b => a.length = W ∧ b.length = W ∧ (stepEdge a b || (goalTest a && b.all id)) = true)
      (pack v₀) (List.replicate W true) ↔
      ∃ v, Relation.ReflTransGen Step v₀ v ∧ Goal v := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.relatesInSteps
    obtain ⟨v, m, -, hvm, hg⟩ :=
      (relatesWithinSteps_sink_iff (pack := fun v _ => pack v) (Goal := fun v _ => Goal v)
        hv₀ (fun v _ => hlen v) (fun v _ => hsink v) (fun v _ hv _ => hgoal v hv)
        (fun v _ y hv _ => hstep_fwd v y hv) (fun v v' _ hv _ => hstep_bwd v v' hv)).mp
        ⟨n, le_rfl, hn⟩
    exact ⟨v, hvm.reflTransGen, hg⟩
  · rintro ⟨v, hv, hg⟩
    obtain ⟨m, hm⟩ := hv.relatesInSteps
    exact ((relatesWithinSteps_sink_iff (N := m + 1) (pack := fun v _ => pack v)
      (Goal := fun v _ => Goal v)
      hv₀ (fun v _ => hlen v) (fun v _ => hsink v) (fun v _ hv _ => hgoal v hv)
      (fun v _ y hv _ => hstep_fwd v y hv) (fun v v' _ hv _ => hstep_bwd v v' hv)).mpr
      ⟨v, m, Nat.lt_succ_self m, hm, hg⟩).reflTransGen

end PackedSink

/-! ### Reachability of the sink -/

section Graph

variable {ntm} {B : ℕ} {w : List Bool}

/-- No vertex of the compact configuration graph is the all-ones sink word. -/
theorem vertexBound_le_ofBits_sink (B : ℕ) :
    vertexBound (k := k) B ≤ ofBits (List.replicate (vertexWidth k B) true) := by
  have := ofBits_replicate_true (vertexWidth k B)
  have := vertexBound_lt_two_pow_vertexWidth k B
  omega

/-- A packed configuration word `lowBits (vertexWidth k B) u` for `u < vertexBound B` is never the
all-ones sink word. -/
theorem lowBits_ne_replicate_true_of_lt_vertexBound {B u : ℕ}
    (hu : u < vertexBound (k := k) B) :
    lowBits (vertexWidth k B) u ≠ List.replicate (vertexWidth k B) true := by
  intro h
  have hval := congrArg ofBits h
  rw [ofBits_lowBits (hu.trans (vertexBound_lt_two_pow_vertexWidth k B))] at hval
  have := vertexBound_le_ofBits_sink (k := k) B
  omega

/-- **The sink is reachable exactly when a target is.** Along the graph on words of width
`W = vertexWidth k B`, from the start vertex to the word of `W` ones. -/
theorem reflTransGen_sink_iff {overflowMode : Bool}
    (hstart : startID ntm B < vertexBound (k := k) B) :
    Relation.ReflTransGen (fun a b => a.length = vertexWidth k B ∧ b.length = vertexWidth k B ∧
        inputEdge ntm overflowMode B w a b = true)
      (lowBits (vertexWidth k B) (startID ntm B)) (List.replicate (vertexWidth k B) true) ↔
      ∃ u, Relation.ReflTransGen (Edge ntm B w) (startID ntm B) u ∧
        Target ntm overflowMode B w u := by
  have hW := vertexBound_lt_two_pow_vertexWidth k B
  exact reflTransGen_sink_iff_of_pack
    (Valid := fun u => u < vertexBound (k := k) B)
    (pack := lowBits (vertexWidth k B))
    (stepEdge := fun a b =>
      edgeWithSymbol ntm B w.length (ofBits a) (ofBits b) w[queryIndex (k := k) B (ofBits a)]?)
    (goalTest := fun a =>
      target ntm overflowMode B w.length w[queryIndex (k := k) B (ofBits a)]? (ofBits a))
    hstart (fun _ _ => length_lowBits _ _)
    (fun _ hu => lowBits_ne_replicate_true_of_lt_vertexBound hu)
    (fun u hu => by rw [ofBits_lowBits (hu.trans hW)]; rfl)
    (fun u y hu hy hedge => by
      rw [ofBits_lowBits (hu.trans hW)] at hedge
      refine ⟨ofBits y, (lt_vertexBound_of_edgeWithSymbol hedge).2, ?_, hedge⟩
      rw [← hy, ofBits_eq_lsbValue, lowBits_lsbValue])
    (fun u v hu huv => by
      have hv := (lt_vertexBound_of_edgeWithSymbol huv).2
      exact ⟨hv, by rw [ofBits_lowBits (hu.trans hW), ofBits_lowBits (hv.trans hW)]; exact huv⟩)

/-- **The recursion of a round decides whether a target is reachable**, for every radix above the
finite tags. -/
theorem sinkReach_eq_true_iff {overflowMode : Bool} (hB : Fintype.card (Option State) + 1 < B) :
    sinkReach ntm overflowMode B w = true ↔
      ∃ u, Relation.ReflTransGen (Edge ntm B w) (startID ntm B) u ∧
        Target ntm overflowMode B w u := by
  have hstart := startID_lt (ntm := ntm) (k := k) hB
  have hsrc : (lowBits (vertexWidth k B) (startID ntm B)).length = vertexWidth k B :=
    length_lowBits _ _
  have hcard : {x | Relation.ReflTransGen (fun a b => a.length = vertexWidth k B ∧
      b.length = vertexWidth k B ∧ inputEdge ntm overflowMode B w a b = true)
      (lowBits (vertexWidth k B) (startID ntm B)) x}.encard ≤ 2 ^ vertexWidth k B + 1 := by
    refine (Set.encard_le_encard fun x hx => ?_).trans
      ((Cslib.BitString.encard_setOf_length_eq _).le.trans le_self_add)
    induction hx with
    | refl => exact hsrc
    | tail _ hstep _ => exact hstep.2.1
  rw [sinkReach, reach_iff hsrc List.length_replicate,
    ← Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le hcard,
    reflTransGen_sink_iff hstart]

/-- **The overflow round decides reachable overflow.** -/
theorem sinkReach_true_iff (hB : Fintype.card (Option State) + 1 < B) :
    sinkReach ntm true B w = true ↔ OverflowReachable ntm B w :=
  sinkReach_eq_true_iff hB

/-- **Without reachable overflow, the acceptance round decides acceptance.** -/
theorem sinkReach_false_iff (hB : Fintype.card (Option State) + 1 < B)
    (hno : ¬ OverflowReachable ntm B w) :
    sinkReach ntm false B w = true ↔ ntm.Accepts w := by
  rw [accepts_iff_reachable_bad
    (fits_of_not_overflow (fits_init hB) fun u hu ho => hno ⟨u, hu, ho⟩),
    sinkReach_eq_true_iff hB]
  rfl

/-- **The late rounds have no reachable overflow**: for a machine within space `S`, from round
`4 * S + 1` on. -/
theorem not_overflowReachable_of_runsInSpace {S j : ℕ} (hs : ntm.RunsInSpace w S)
    (hj : 4 * S + 1 ≤ j) : ¬ OverflowReachable ntm (roundRadix State w.length j) w :=
  fun ⟨u, hu, ho⟩ => not_overflow_of_fits
    (fun _ hv => fits_roundRadix_of_runsInSpace hs hj hv) u hu ho

end Graph

/-! ### Shared space certificates for configuration-graph midpoint search -/

section SharedSpace

open ComputableInSpaceWithOutput

/-- The vertex bit-width `vertexWidth k B` in unary, within any budget covering the radix `B`. -/
theorem vertexWidth_unary_budget {α : Type} {enc : α ↪ List Bool} {S B : α → ℕ}
    (hB : ComputableInSpaceWithOutput B enc encNat S) :
    ComputableInSpaceWithOutput (fun a => vertexWidth k (B a)) enc encUnary S :=
  (budget_comp_linear natSizeUnary (vertexBound_budget (k := k) hB)).of_enc_eq fun _ => rfl

/-- The vertex bit-width `vertexWidth k B` in binary, within any budget covering the radix `B`. -/
theorem vertexWidth_nat_budget {α : Type} {enc : α ↪ List Bool} {S B : α → ℕ}
    (hB : ComputableInSpaceWithOutput B enc encNat S) :
    ComputableInSpaceWithOutput (fun a => vertexWidth k (B a)) enc encNat S :=
  (budget_comp_linear natSize (vertexBound_budget (k := k) hB)).of_enc_eq fun _ => rfl

/-- The `vertexWidth k B`-bit start word `lowBits (vertexWidth k B) (startID ntm B)` within any
budget covering both the radix `B` and `vertexWidth k B`. -/
theorem startWord_budget {α : Type} {enc : α ↪ List Bool} {S B : α → ℕ}
    (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hW : (fun a => vertexWidth k (B a)) ≼ S) :
    ComputableInSpaceWithOutput (fun a => lowBits (vertexWidth k (B a)) (startID ntm (B a)))
      enc encBits S :=
  let hpair := budget_prod (vertexWidth_nat_budget (k := k) hB) (startID_budget ntm hB)
  budget_comp_linear listToBits
    ((lowBits_inSpace.comp hpair).weaken (.add (.refl _) (.add hW hpair.length_le)))

/-- **Midpoint reachability to the all-ones sink within the space of its frames.** For any register
encoding `encR`, unary word width `width`, binary recursion depth `depth` satisfying
`Nat.log2 (depth p) ≤ width p`, source word `src` of length `width p`, and word-edge test `edge`
computable within the stored words, registers, and `log₂ |enc a|`, Savitch's midpoint recursion to
the all-ones sink of width `width p` runs within space
`O((depth p + 1) * (width p + |encR p.1| + log₂ |enc p.2| + 1))`. -/
theorem reach_sink_inSpace {ρ α : Type} {encR : ρ ↪ List Bool} {enc : α ↪ List Bool}
    {width depth : ρ × α → ℕ} {src : ρ × α → List Bool}
    {edge : ρ × α → List Bool → List Bool → Bool}
    (hw : ComputableInSpaceWithOutput width (encProd encR enc) encUnary
      fun p => width p + (encR p.1).length + Nat.log2 (enc p.2).length)
    (hd : ComputableInSpaceWithOutput depth (encProd encR enc) encNat
      fun p => width p + (encR p.1).length + Nat.log2 (enc p.2).length)
    (hsrc : ComputableInSpaceWithOutput src (encProd encR enc) encBits
      fun p => width p + (encR p.1).length + Nat.log2 (enc p.2).length)
    (hedge : ComputableInSpaceWithOutput
      (fun q : ((List Bool × List Bool) × ρ) × α => edge (q.1.2, q.2) q.1.1.1 q.1.1.2)
      (encProd (encProd (encProd encBits encBits) encR) enc) encBool
      fun q => (encProd (encProd encBits encBits) encR q.1).length + Nat.log2 (enc q.2).length)
    (hlen : ∀ p, (src p).length = width p)
    (hlog : ∀ p, Nat.log2 (depth p) ≤ width p) :
    ComputableInSpaceWithOutput
      (fun p : ρ × α =>
        reach (edge p) (width p) (depth p) (src p) (List.replicate (width p) true))
      (encProd encR enc) encBool
      fun p =>
        (depth p + 1) * (width p + (encR p.1).length + Nat.log2 (enc p.2).length + 1) := by
  let S (p : ρ × α) : ℕ := width p + (encR p.1).length + Nat.log2 (enc p.2).length
  have hreach := reach (S := S) (edge := edge)
    (E := fun p => 9 * width p + 2 * (encR p.1).length + 2 * Nat.log2 (enc p.2).length + 8)
    hw hd hsrc (budget_bitsReplicate true hw) (assoc_context hedge)
    (fun p x y hx hy => by
      simp only [length_encProd, encBits_apply, hx, hy]
      omega)
    fun p => ⟨hlen p, List.length_replicate⟩
  refine (hreach.of_enc_eq fun _ => rfl).weaken ⟨16, fun p => ?_⟩
  have h₁ := log2_length_encProd_le encR enc p
  have h₂ := hlog p
  dsimp only [S]
  nlinarith

/-- The initial round radix `roundRadix State |enc a| 0 = startRadix State |enc a|` is computable
within `O(log₂ |enc a|)` work space. -/
theorem roundRadix_zero_inSpace {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpaceWithOutput (fun a => roundRadix State (enc a).length 0) enc encNat
      fun a => Nat.log2 (enc a).length :=
  (budget_natMul (budget_natAdd (inputLength enc) (budget_const 2))
    (budget_const _)).of_enc_eq fun a => by rw [roundRadix_zero]; rfl

/-- **Deterministic space-bounded decision from an answer-bearing search loop.** Given an initial
state `init` computable in `O(log₂ |enc a|)` space, a search step `step` computable within
`stepBudget`, an answer projection `answer` computable from the stored state, and a variant-indexed
invariant `Inv a m s` that holds on `init a`, decreases `m` on every `step (s, a) = some s'`,
bounds `stepBudget (s, a) ≤ C * F a`, ensures that `step (s, a) = none` yields `some` answer, and
certifies every `some b` answer against `a ∈ A`, the problem `A` is decidable deterministically in
space `O(F a)` whenever `1 ≤ F a` and `Nat.log2 |enc a| ≤ F a`. -/
theorem decidableInTimeAndSpace_of_searchLoop {ρ α : Type} {encR : ρ ↪ List Bool}
    {enc : α ↪ List Bool} {A : Set α} {step : ρ × α → Option ρ} {init : α → ρ}
    {answer : ρ → Option Bool} {stepBudget : ρ × α → ℕ} {F : α → ℕ} {C : ℕ}
    (Inv : α → ℕ → ρ → Prop)
    (hinit : ComputableInSpaceWithOutput init enc encR fun a => Nat.log2 (enc a).length)
    (hstep : ComputableInSpaceWithOutput step (encProd encR enc) (encSilentOption encR) stepBudget)
    (hanswer : ∀ {f : α → ρ} {B : α → ℕ}, ComputableInSpaceWithOutput f enc encR B →
      ComputableInSpaceWithOutput (fun a => answer (f a)) enc (encSilentOption encBool) B)
    (h0 : ∀ a, ∃ m, Inv a m (init a))
    (hround : ∀ a m r r', Inv a m r → step (r, a) = some r' → ∃ m' < m, Inv a m' r')
    (hstop : ∀ a r, step (r, a) = none → (answer r).isSome = true)
    (hcorr : ∀ a m r b, Inv a m r → answer r = some b → (b = true ↔ a ∈ A))
    (hT : ∀ a m r, Inv a m r → stepBudget (r, a) ≤ C * F a)
    (hF1 : ∀ a, 1 ≤ F a)
    (hFlog : ∀ a, Nat.log2 (enc a).length ≤ F a) :
    ∃ t c, DecidableInTimeAndSpace A enc t fun a => c * F a := by
  classical
  obtain ⟨f, hf, hinv, hdone⟩ := exists_loopWith_of_invariant Inv hinit hstep h0 hround hT
  have hdec : ComputableInSpaceWithOutput (fun a => decide (a ∈ A)) enc encBool F :=
    ((budget_optionGetD false (hanswer hf)).of_enc_eq fun a => by
      obtain ⟨m, hm⟩ := hinv a
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hstop a (f a) (hdone a))
      exact congrArg encBool (by
        rw [hb, Option.getD_some, Bool.eq_iff_iff, decide_eq_true_iff]
        exact (hcorr a m (f a) b hm hb).symm)).weaken
      ⟨C + 2, fun a => by
        have := hF1 a
        have := hFlog a
        dsimp only
        nlinarith⟩
  obtain ⟨t, c, h, -⟩ := hdec
  exact ⟨t, 2 * c, decidableInTimeAndSpace_iff.mpr ⟨_, h.mono (fun _ => le_rfl) fun a => by
    have := hF1 a; nlinarith, fun a => by simp⟩⟩

end SharedSpace

/-! ### A round of the search, within the space of its frames -/

/-- The registers of the search over the radices. -/
structure SearchState where
  /-- The radix of the round. -/
  radix : ℕ
  /-- The answer, once it is known. -/
  answer : Option Bool

/-- The binary radix, framed, and the optional answer, in field order. -/
enc_structure encSearch : SearchState where radix : encNat, answer : (encSilentOption encBool)

section Round

open ComputableInSpaceWithOutput

variable {α : Type} (enc : α ↪ List Bool)

/-- The registers of an edge test in a round: two stored words, framed, and the registers of the
search. -/
abbrev encEdgeRegisters : (List Bool × List Bool) × SearchState ↪ List Bool :=
  encProd (encProd encBits encBits) encSearch

attribute [local fun_prop] edgeWithSymbol_budget overflow_budget bad_budget

/-- **The edge test of the graph on words**, from two stored words, the stored radix and the
input: within the stored words and registers and the logarithm of the length of the input. The
one input bit is read at the input head of the source. -/
theorem inputEdge_inSpace (mode : Bool) :
    ComputableInSpaceWithOutput
      (fun q : ((List Bool × List Bool) × SearchState) × α =>
        inputEdge ntm mode q.1.2.radix (enc q.2) q.1.1.1 q.1.1.2)
      (encProd encEdgeRegisters enc) encBool
      fun q => (encEdgeRegisters q.1).length + Nat.log2 (enc q.2).length := by
  have hreg := budget_registers (encR := encEdgeRegisters) (encA := enc) (.refl _)
  have hn := budget_inputLength (encR := encEdgeRegisters) (encA := enc) (.refl _)
  have hbit := budget_inputBit (queryIndex_budget (k := k) (encSearch_radix_budget hreg.snd')
    (budget_ofBits hreg.fst'.fst')) (.refl _)
  space [inputEdge, wordEdge, target]

/-- The budget of a round at the radix of the registers: `W + 1` frames of `O(W)` bits for
vertices of `W` bits, the registers and the logarithm of the length of the input. -/
abbrev roundBudget (p : SearchState × α) : ℕ :=
  (vertexWidth k p.1.radix + 1) *
    (vertexWidth k p.1.radix + (encSearch p.1).length + Nat.log2 (enc p.2).length + 1)

/-- **The recursion of a round, within the space of its frames.** From the stored radix and the
input, the midpoint recursion at depth `W`, the width of the vertices, from the start vertex to
the sink is computable within space `O((W + 1) * (W + log₂ B + log₂ n + 1))`
(`Turing.MultiTapeTM.ComputableInSpaceWithOutput.reach`). -/
theorem sinkReach_inSpace (mode : Bool) :
    ComputableInSpaceWithOutput (fun p : SearchState × α => sinkReach ntm mode p.1.radix (enc p.2))
      (encProd encSearch enc) encBool (roundBudget (k := k) enc) := by
  let S (p : SearchState × α) : ℕ :=
    vertexWidth k p.1.radix + (encSearch p.1).length + Nat.log2 (enc p.2).length
  have hctx : CoversContext encSearch enc S := .of_le fun p => by dsimp only [S]; omega
  have hB := encSearch_radix_budget (budget_registers hctx)
  exact reach_sink_inSpace
    (vertexWidth_unary_budget (k := k) hB)
    (vertexWidth_nat_budget (k := k) hB)
    (startWord_budget ntm hB (.of_le fun p => by omega))
    (inputEdge_inSpace ntm enc mode)
    (fun _ => length_lowBits _ _)
    (fun p => Nat.log2_le_self (vertexWidth k p.1.radix))

/-- **A round of the search**: an overflow round that finds overflow moves to the next radix; one
that finds none is followed by the acceptance round at the same radix, whose value is the answer;
with an answer the search stops. -/
noncomputable def search (p : SearchState × α) : Option SearchState :=
  if p.1.answer.isSome then none
  else if sinkReach ntm true p.1.radix (enc p.2) then some ⟨4 * p.1.radix, none⟩
  else some ⟨p.1.radix, some (sinkReach ntm false p.1.radix (enc p.2))⟩

/-- A round of the search, within the budget of a round. -/
theorem search_inSpace : ComputableInSpaceWithOutput (search ntm enc) (encProd encSearch enc)
    (encSilentOption encSearch) (roundBudget (k := k) enc) := by
  have hreg := budget_registers (encR := encSearch) (encA := enc) (Bs := roundBudget (k := k) enc)
    (.of_le fun p => by dsimp only [roundBudget]; nlinarith)
  have hover := sinkReach_inSpace ntm enc true
  have haccept := sinkReach_inSpace ntm enc false
  space [search]

end Round

variable (k State) in
/-- The constant factor of the width of the vertices in the rounds of a run. -/
noncomputable def widthConst : ℕ :=
  Fintype.card (Register k) * (Fintype.card (Option State) + 8) + 1

/-- The binary encoding of `roundRadix State n j` has at most `2 * j + log₂ n + |Option State| + 5`
bits. -/
theorem length_encNat_roundRadix_le (n j : ℕ) :
    (encNat (roundRadix State n j)).length ≤
      2 * j + Nat.log2 n + Fintype.card (Option State) + 5 := by
  rw [length_encNat_eq_size, Nat.size_le]
  exact (roundRadix_le_two_pow (State := State) n j).trans_lt
    (Nat.pow_lt_pow_right (by norm_num) (by omega))

/-- For any round `j ≤ 4 * S + 1`, the vertex bit-width is bounded by
`widthConst k State * (S + log₂ n + 1)`. -/
theorem vertexWidth_roundRadix_le_widthConst (n : ℕ) {j S : ℕ} (hj : j ≤ 4 * S + 1) :
    vertexWidth k (roundRadix State n j) ≤ widthConst k State * (S + Nat.log2 n + 1) := by
  have hW := vertexWidth_roundRadix_le k State n j
  have hlin : 2 * j + Nat.log2 n + Fintype.card (Option State) + 4 ≤
      (Fintype.card (Option State) + 8) * (S + Nat.log2 n + 1) := by nlinarith
  have hmul := Nat.mul_le_mul_left (Fintype.card (Register k)) hlin
  unfold widthConst
  nlinarith

/-- For any round `j ≤ 4 * S + 1`, the binary radix encoding fits in
`(Fintype.card (Option State) + 9) * (S + log₂ n + 1)` bits. -/
theorem length_encNat_roundRadix_le_mul (n : ℕ) {j S : ℕ} (hj : j ≤ 4 * S + 1) :
    (encNat (roundRadix State n j)).length ≤
      (Fintype.card (Option State) + 9) * (S + Nat.log2 n + 1) := by
  have := length_encNat_roundRadix_le (State := State) n j
  nlinarith

end Turing.MultiTapeNTM.SquareSavitch

namespace Turing.MultiTapeNTM

open MultiTapeTM ConfigurationGraph SquareSavitch ComputableInSpaceWithOutput

/-- **Savitch's theorem** [Savitch1970], for general space bounds. No constructibility is assumed:
the machine tries growing bounds, as in Sipser's proof of Theorem 8.5 [Sipser2013]. A
problem recognized by a nondeterministic machine whose computation paths on `enc a` visit at most
`S a` work cells, and whose branches need not halt, is decided by a deterministic machine within
space `O((S a + log₂ |enc a| + 1) ^ 2)`: a search over the radices of the compact configuration
graph of the machine (`Turing.MultiTapeNTM.SquareSavitch.search`), whose rounds run Savitch's
midpoint recursion on a chain of frames (`Turing.MultiTapeNTM.SquareSavitch.sinkReach_inSpace`). -/
theorem exists_decidableInTimeAndSpace_sq {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k : ℕ} {State : Type} [Finite State] {ntm : MultiTapeNTM k Bool State} {S : α → ℕ}
    (hA : ntm.RecognizesInSpace enc A S) :
    ∃ t c, DecidableInTimeAndSpace A enc t
      fun a => c * (S a + Nat.log2 (enc a).length + 1) ^ 2 := by
  classical
  let : Fintype State := Fintype.ofFinite State
  let Inv (a : α) (m : ℕ) (s : SearchState) : Prop :=
    ∃ j ≤ 4 * S a + 1, s.radix = roundRadix State (enc a).length j ∧
      (∀ b, s.answer = some b → (b = true ↔ a ∈ A)) ∧
      m = if s.answer.isSome then 0 else 4 * S a + 2 - j
  have hinit : ComputableInSpaceWithOutput
      (fun a => (⟨roundRadix State (enc a).length 0, none⟩ : SearchState)) enc encSearch
      fun a => Nat.log2 (enc a).length :=
    encSearch_mk_budget (roundRadix_zero_inSpace (State := State) enc) (budget_const none)
  refine decidableInTimeAndSpace_of_searchLoop
    (C := (widthConst k State + 1) * (widthConst k State +
      2 * (Fintype.card (Option State) + 9) + 6))
    Inv hinit (search_inSpace ntm enc) (fun hf => encSearch_answer_budget hf)
    (fun a => ⟨4 * S a + 2, 0, Nat.zero_le _, rfl, (fun _ h => by cases h), rfl⟩)
    (fun a m s s' hs hstep => ?_)
    (fun a s hdone => by
      by_contra h
      simp only [search, h, ↓reduceIte] at hdone
      split_ifs at hdone)
    (fun a m s b hs hb => by rcases hs with ⟨-, -, -, hans, -⟩; exact hans b hb)
    (fun a m s hs => ?_)
    (fun a => Nat.one_le_pow _ _ (by omega))
    (fun a => (show _ ≤ S a + Nat.log2 (enc a).length + 1 by omega).trans
      (Nat.le_self_pow two_ne_zero _))
  · rcases hs with ⟨j, hj, hrad, -, rfl⟩
    by_cases hdone : s.answer.isSome
    · simp [search, hdone] at hstep
    · have hB := card_lt_roundRadix (State := State) (enc a).length j
      simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      simp only [search, hdone, Bool.false_eq_true, ↓reduceIte, hrad] at hstep
      cases ho : sinkReach ntm true (roundRadix State (enc a).length j) (enc a)
      · simp only [ho, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        have hno : ¬ OverflowReachable ntm (roundRadix State (enc a).length j) (enc a) :=
          fun h => Bool.false_ne_true (ho.symm.trans ((sinkReach_true_iff hB).mpr h))
        refine ⟨0, by omega, j, hj, rfl, fun b hb => ?_, rfl⟩
        obtain rfl := Option.some.inj hb
        exact (sinkReach_false_iff hB hno).trans (hA a).2.symm
      · simp only [ho, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        have hjlt : j < 4 * S a + 1 := by
          by_contra hge
          exact not_overflowReachable_of_runsInSpace (hA a).1 (by omega)
            ((sinkReach_true_iff hB).mp ho)
        exact ⟨4 * S a + 2 - (j + 1), by omega,
          j + 1, by omega, (roundRadix_succ _ _).symm, (fun _ h => by cases h), rfl⟩
  · rcases hs with ⟨j, hj, hrad, -, -⟩
    have hW := vertexWidth_roundRadix_le_widthConst (k := k) (State := State) (enc a).length hj
    have hBl := length_encNat_roundRadix_le_mul (State := State) (enc a).length hj
    have ho : (encSilentOption encBool s.answer).length ≤ 2 := by
      rcases s.answer with _ | b <;> simp
    simp only [roundBudget, encSearch_apply, encSearchFields, length_encProd, hrad]
    set L := S a + Nat.log2 (enc a).length + 1 with hL
    have h₁ : vertexWidth k (roundRadix State (enc a).length j) + 1 ≤
        (widthConst k State + 1) * L := by nlinarith [hL]
    have h₂ : vertexWidth k (roundRadix State (enc a).length j) +
        (2 * (encNat (roundRadix State (enc a).length j)).length + 1 +
          (encSilentOption encBool s.answer).length) + Nat.log2 (enc a).length + 1 ≤
        (widthConst k State + 2 * (Fintype.card (Option State) + 9) + 6) * L := by nlinarith [hL]
    calc _ ≤ (widthConst k State + 1) * L *
            ((widthConst k State + 2 * (Fintype.card (Option State) + 9) + 6) * L) :=
          Nat.mul_le_mul h₁ h₂
      _ = _ := by ring

end Turing.MultiTapeNTM
