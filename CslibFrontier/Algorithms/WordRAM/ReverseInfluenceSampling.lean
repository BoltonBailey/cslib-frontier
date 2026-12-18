/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ReverseInfluenceSampling.Build
public import CslibFrontier.Algorithms.WordRAM.ReverseInfluenceSampling.Greedy
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reverse influence sampling with a clocked word RAM

[BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §3, Algorithm 1 and Theorem 3.1,
p. 6. The independent cascade graph has vertices `Fin n`. Its incoming adjacency
lists are in CSR order. Each empty row has a single dummy self-slot with probability
zero. This makes every completed simulation spend at least one inspection, including
a simulation starting at an isolated vertex. The last sample is completed in full.

The machine uses the standard word operations, uniform integer sampling and a unit-cost
indexed Bernoulli instruction supplied with the real input probabilities. The budget
is an input word, as in Algorithm 1. The greedy pass scans all n candidates in each
round in increasing order, charging the scans to the budget. Its linked incidence lists
allow each hit record to be removed once. The halt returns the address of the score
array, where the selected vertices have score zero.

## Main definitions

* `risCode` combines sampling and greedy selection in one 28-register program.
* `risRun` executes that program. `risSeeds` reads the selected set from the returned address.
* `risEdgeCount` normalizes the budget by the larger of the vertex and edge counts.

## Main results

* `risRun_law` identifies the decoded output law with the online sampler for any budget B.
* `reverseInfluenceSampling_spec` proves the approximation with probability at least 3/5
  and bounds the instruction count on every supported execution by B < T_run ≤ 416 B.
  The padded slot count is at most twice `risEdgeCount`, so the constant 4096 in the
  budget suffices for the statistical bound with constant 2048 per padded slot.

## References

* [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §2, pp. 4–5 and §3, pp. 6–10.
  Algorithm 1 and Theorem 3.1 appear on p. 6. Our greedy scan uses n k inspections
  in place of the degree buckets on p. 10. The chosen budget covers all these scans.
-/

namespace Cslib.Algorithms.WordRAM

open Cslib.WordRAM DFS DFS.Reg Cslib.GameTheory.Network Cslib.OracleComp Bernoulli Finset

/-- One flat program for all inputs. The sole tagged instruction is the edge trial. -/
@[expose] public def risCode : Bernoulli.Code .standard 28 where
  program := Sampling.code ++
    (buildSeedSetCode.assemble Sampling.code.length ++ [.halt compB])
  tagged := {Sampling.trialPC}

/-- Decode the characteristic vector of selected seeds at the returned address. -/
@[expose] public def risSeeds (n e : ℕ) (x : Data 28) : Finset (Fin n) :=
  univ.filter fun v => x.mem (e + v.val) = 0

variable {n B k w : ℕ} {incoming : Fin n → List (Fin n)} {G : Digraph (Fin n)}
  (IC : IndependentCascadeModel G)

/-- Observe the machine after `ticks` instructions. The clock includes loading the input
parameters and the final halt. The inspection budget `B` controls when sampling stops. -/
@[expose] public noncomputable def risRun (incoming : Fin n → List (Fin n)) (k B w ticks : ℕ) :=
  Bernoulli.eval (rrBias IC (rrRow incoming)) w risCode ticks (State.init (risInput incoming k B))

section Machine

variable [Nonempty (Fin n)]

private theorem ris_simulates (hk : k ≤ n)
    (hw : Fits w (risWordBound n (rrCost incoming univ) B)) :
    Simulates (rrBias IC (rrRow incoming)) w risCode (State.init (risInput incoming k B))
      (evalWith IC.rrHandler (reverseInfluenceSampling incoming B k (List.finRange n)))
      fun S o time => B ≤ time ∧
        time ≤ 174 * (B + rrCost incoming univ) + 7 * n + (9 * n + 13) * k + 38 ∧
        ∃ e, WordRAM.step w risCode.program o = .halt e ∧ risSeeds n e o.data = S := by
  have hp := Program.Contains.self risCode.program
  have hb : risCode.program.Contains 0 Sampling.code := hp.append_left
  have hg := hp.append_right
  rw [Nat.zero_add] at hg
  have hh := hg.append_right
  rw [Code.length_assemble] at hh
  rw [reverseInfluenceSampling, evalWith_map, PMF.map]
  refine (Sampling.code_spec IC (k := k) hb
    (by simp [risCode, Sampling.rootPC_ne_trialPC]) (by simp [risCode]) hw).bind ?_
  rintro ω ⟨pc, x⟩ time ⟨hpc, lo, up, b, e, ls, packed, space, fit, hc0, hc1,
    hn, hb', he, hk', cov⟩
  change pc = Sampling.code.length at hpc
  subst pc
  obtain ⟨y, hy, scores, -, out, -⟩ := buildSeedSetCode_spec (x := x) hk packed fit
    hc0 hc1 hn hb' he hk'
  refine Simulates.block hg.append_left hy fun m hm => ?_
  refine .done ⟨by omega, ?_, e, ?_, ?_⟩
  · have hn : n ≤ rrCost incoming univ := by simpa using card_le_rrCost incoming univ
    rw [Nat.mul_add] at space
    rw [Nat.add_mul, Nat.mul_assoc] at hm ⊢
    omega
  · rw [step_halt hh.head]
    exact congrArg Outcome.halt out
  · unfold rrSeeds
    rw [← cov]
    ext v
    simp [risSeeds, scores v]

/-- Exact law and deterministic lower and upper clock bounds for arbitrary budgets.
The simulation works for arbitrary incoming lists. The influence guarantee uses
duplicate-free rows covering all predecessors, allowing extra nonedges. Exact rows
give the graph-size bound below.
The clock counts instructions, with the last tick paying for the halt.
A fault or a running state at the upper clock would decode to `none`. -/
public theorem risRun_law (hk : k ≤ n)
    (hw : Fits w (risWordBound n (rrCost incoming univ) B)) {ticks : ℕ}
    (hTicks : 174 * (B + rrCost incoming univ) + 7 * n + (9 * n + 13) * k + 38 < ticks) :
    (∀ c ∈ (risRun IC incoming k B w B).support, ∃ s, c = .running s) ∧
    (risRun IC incoming k B w ticks).map (Simulates.readOutput (risSeeds n)) =
      (evalWith IC.rrHandler (reverseInfluenceSampling incoming B k (List.finRange n))).map
        some := by
  have h := ris_simulates IC hk hw
  exact ⟨h.running (fun _ _ _ hp => hp.1),
    h.output _ (fun _ _ _ hp => ⟨hp.2.1.trans_lt hTicks, hp.2.2⟩)⟩

end Machine

/-- Our budget normalization `max n |E|` implements the paper's lower bound on m.
The number of slots scanned in a full traversal can be larger, since every empty
incoming row gets its own probability-zero slot. -/
@[expose] public def risEdgeCount (G : Digraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  max n (∑ v : Fin n, G.inDegree v)

variable [DecidableRel G.Adj]

private theorem slots_le (hadj : ∀ v u, u ∈ incoming v ↔ G.Adj u v)
    (hnd : ∀ v, (incoming v).Nodup) :
    rrCost incoming univ ≤ 2 * risEdgeCount G := by
  refine (rrCost_univ_le_card_add_sum_inDegree incoming hadj hnd).trans ?_
  rw [Fintype.card_fin, two_mul, risEdgeCount]
  exact Nat.add_le_add (le_max_left _ _) (le_max_right _ _)

private theorem budget_bounds {ε : ℝ} (hn : 2 ≤ n) (hk : 0 < k)
    (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hadj : ∀ v u, u ∈ incoming v ↔ G.Adj u v) (hnd : ∀ v, (incoming v).Nodup) :
    let A := (risEdgeCount G : ℝ) * k * ε⁻¹ ^ 2 * Real.log n
    let B := ⌈4096 * A⌉₊
    4096 * A ≤ B ∧ (B : ℝ) ≤ 4097 * A ∧ n * k ≤ B ∧ rrCost incoming univ ≤ B ∧
    2048 * (rrCost incoming univ : ℝ) * k * ε⁻¹ ^ 2 * Real.log (Fintype.card (Fin n)) ≤ B := by
  intro A B
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hn')
  have he : 2 ≤ ε⁻¹ := by rw [le_inv_comm₀ (by norm_num) hε]; linarith
  have hm : n ≤ risEdgeCount G := le_max_left _ _
  have hmk : risEdgeCount G ≤ risEdgeCount G * k := Nat.le_mul_of_pos_right _ hk
  have ha : (2 : ℝ) * ((risEdgeCount G : ℝ) * k) ≤ A := by
    calc
      _ = (risEdgeCount G : ℝ) * k * 2 ^ 2 * (1 / 2) := by ring
      _ ≤ _ := by
        unfold A
        gcongr
        linarith
  have ha' : 1 ≤ A := by cast_linarith only [ha, hn.trans (hm.trans hmk)]
  have hB : 4096 * A ≤ B := Nat.le_ceil _
  have hsize : 2 * (risEdgeCount G * k) ≤ B := by
    exact_mod_cast (show (2 : ℝ) * (risEdgeCount G * (k : ℝ)) ≤ B by linarith)
  have hs := slots_le hadj hnd
  refine ⟨hB, ?_, (Nat.mul_le_mul_right k hm).trans (by omega), by omega, ?_⟩
  · have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4096 * A)
    unfold B
    linarith
  · rw [Fintype.card_fin]
    refine le_trans ?_ hB
    have hs' : (rrCost incoming univ : ℝ) ≤ 2 * risEdgeCount G := by exact_mod_cast hs
    have hlog' : 0 ≤ Real.log n := by linarith
    calc
      _ ≤ 2048 * (2 * (risEdgeCount G : ℝ)) * k * ε⁻¹ ^ 2 * Real.log n := by gcongr
      _ = _ := by unfold A; ring

/-- Theorem 3.1 of [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, p. 6, for
the independent cascade model with padded incoming lists and unit-cost indexed
Bernoulli trials. For n ≥ 2, 1 ≤ k ≤ n and 0 < ε < 1/2, set `m = max n |E|`
and round the budget up with the absolute constant 4096. The clock starts with
the budget and the padded incoming CSR in memory. Forming that input and computing
the budget from ε are outside the clock.

Before padding, each row lists exactly the predecessors of its vertex, each once
in arbitrary order. Each inspected slot gets an independent trial at its exact
real bias. Even when |E| ≥ n, an empty row gets a failed self-slot. This
preserves the single-sample law but can change the stopping index. The search
that reaches the budget finishes before greedy selection starts.

At any width large enough to hold 128 B, the input fits. All executions are still
running at clock B and have halted with exactly k seeds by clock 416 B. With
probability at least 3/5 the decoded set achieves the approximation simultaneously
against every feasible comparator, hence also against an optimum. -/
public theorem reverseInfluenceSampling_spec (hadj : ∀ v u, u ∈ incoming v ↔ G.Adj u v)
    (hnd : ∀ v, (incoming v).Nodup) (hn : 2 ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    let A := (risEdgeCount G : ℝ) * k * ε⁻¹ ^ 2 * Real.log n
    let B := ⌈4096 * A⌉₊
    4096 * A ≤ B ∧ (B : ℝ) ≤ 4097 * A ∧
    ∀ w, Fits w (128 * B) →
      InputFits w (risInput incoming k B) ∧
      (∀ c ∈ (risRun IC incoming k B w B).support, ∃ s, c = .running s) ∧
      (∀ c ∈ (risRun IC incoming k B w (416 * B)).support,
        ∃ e y, c = .halted e y ∧ (risSeeds n e y).card = k) ∧
      3 / 5 ≤ ((risRun IC incoming k B w (416 * B)).toOuterMeasure
        {c | ∃ e y, c = .halted e y ∧ (risSeeds n e y).card = k ∧
          ∀ T : Finset (Fin n), T.card ≤ k →
            (1 - Real.exp (-1) - ε) * IC.influence T ≤ IC.influence (risSeeds n e y)}).toReal := by
  intro A B
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨lo, up, hnk, hSlotBound, hscale⟩ := budget_bounds hn hk hε hε' hadj hnd
  refine ⟨lo, up, fun w hw => ?_⟩
  change n * k ≤ B at hnk
  change rrCost incoming univ ≤ B at hSlotBound
  have hnB : n ≤ B := (Nat.le_mul_of_pos_right n hk).trans hnk
  have fit : Fits w (risWordBound n (rrCost incoming univ) B) := by
    unfold risWordBound
    fits
  have htime : 174 * (B + rrCost incoming univ) + 7 * n + (9 * n + 13) * k + 38 < 416 * B := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  obtain ⟨running, law⟩ := risRun_law IC (incoming := incoming) hkn fit htime
  have hxs := List.toFinset_finRange n
  have hkn' : k ≤ Fintype.card (Fin n) := by simpa
  refine ⟨Sampling.inputFits_risInput (by fits) fit, running, ?_, ?_⟩
  · intro c hc
    have hmem : Simulates.readOutput (risSeeds n) c ∈
        ((risRun IC incoming k B w (416 * B)).map (Simulates.readOutput (risSeeds n))).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨c, hc, rfl⟩
    rw [law] at hmem
    supp_cases hmem with ⟨S, hs, he⟩
    have hcard := card_reverseInfluenceSampling incoming
      (mem_support_of_mem_support_evalWith hs)
    rw [hxs, card_univ, Fintype.card_fin, min_eq_left hkn] at hcard
    cases c <;> simp only [Simulates.readOutput, Option.some.injEq, reduceCtorEq] at he
    subst S
    exact ⟨_, _, rfl, hcard⟩
  · let good (U : Finset (Fin n)) := U.card = k ∧
      ∀ T : Finset (Fin n), T.card ≤ k →
        (1 - Real.exp (-1) - ε) * IC.influence T ≤ IC.influence U
    let event := {a : Option (Finset (Fin n)) | ∃ U, a = some U ∧ good U}
    have hgood : some ⁻¹' event = {S | good S} := by ext; simp [event]
    have hread : Simulates.readOutput (risSeeds n) ⁻¹' event =
        {c | ∃ e y, c = .halted e y ∧ good (risSeeds n e y)} := by
      ext c
      cases c <;> simp [event, Simulates.readOutput]
    rw [← hread, ← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_map_apply, hgood]
    exact IC.reverseInfluenceSampling_approx incoming (fun v u => (hadj v u).mpr)
      hnd hxs hkn' hε hscale

end Cslib.Algorithms.WordRAM
