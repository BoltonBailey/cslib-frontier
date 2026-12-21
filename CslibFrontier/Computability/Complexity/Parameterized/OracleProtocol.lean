/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.CrossComposition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Combinatorics.TupleCover
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Data.List.GetD

/-!
# Bounded-communication oracle protocols and packing collapse theorems

An *oracle communication protocol* [DellVanMelkebeek2014] for a decision problem `B` consists of
two players:

* **Player 1** holds the input `b` and executes a deterministic polynomial-time step function
  `step : β × List (List Bool) → Bool ⊕ Bool`. Given `b` and the list of oracle replies received so
  far, `step` either halts and outputs a verdict `Sum.inl v` or transmits one bit `Sum.inr bit` to
  the oracle.
* **Player 2 (the oracle)** is an arbitrary, computationally unbounded function
  `oracle : List Bool → List Bool` depending only on the sequence of bits sent by Player 1 so far,
  whose replies along executions have lengths polynomially bounded in the encoded input length.

The *communication cost* is the number of bits transmitted from Player 1 to Player 2 before halting.
Every kernelization and every compression whose parameter is polynomially bounded in the input
length induces a one-bit-reply oracle communication protocol with communication cost at most the
compressed bit-length (`Cslib.Complexity.IsOracleProtocol.of_polyTime_compression`,
`Cslib.Complexity.IsKernelization.isOracleProtocol`).

## Packing collapse theorems

Because the oracle's replies depend solely on the sequence of bits sent by Player 1, every realized
transcript `(msgs, hist)` is uniquely determined by `msgs`. When a polynomial-time OR-combining map
`P : List α → β` combines `t n` pairwise equivalent instances of `A` of length `n` into an instance
of `B` whose oracle protocol has cost at most `c n` with `2 ^ (c n + 1) ≤ (s n) ^ (t n)` for
polynomially bounded `t` and `s` (covering both `< t n` bits at `s = 2` and `O(t n * log (s n))`
bits for general polynomial `s`), a packing tuple-cover argument produces a polynomial-size advice
set of realized transcripts covering all no-instances. A
nondeterministic polynomial-time verifier guesses a tuple containing the input and checks via
`OracleProtocol.verifyTranscript` that Player 1 follows an advice transcript to rejection, placing
`Aᶜ ∈ NP/poly` (`Cslib.Complexity.compl_mem_NPPoly_of_oracleProtocol_packing`, formalizing the
deterministic-Player-1 Complementary Witness Lemma [DellVanMelkebeek2014] generalized across
polynomial equivalence relations as in
[Bodlaender, Jansen, and Kratsch][BodlaenderJansenKratsch2014] and extending
[Fortnow and Santhanam][FortnowSanthanam2011]). For `NP`-hard `A`,
this yields `coNP ⊆ NP/poly` and `PH = Σ₃`
(`Cslib.Complexity.coNP_subset_NPPoly_of_oracleProtocol_packing`,
`Cslib.Complexity.PH_eq_SigmaP_three_of_oracleProtocol_packing` via Yap's theorem [Yap][Yap1983]).

We also formalize exponent-bounded kernelizations, compressions, and oracle protocols of bit-size
`O(k ^ e)` (`HasExpKernel`, `HasExpCompression`, `HasExpOracleProtocol`), extend cross-composition
lower bounds to polynomial-cost oracle protocols
(`Cslib.Complexity.coNP_subset_NPPoly_of_orCrossComposes_oracleProtocol`), and prove the general
real-exponent packing threshold (`Cslib.Complexity.exists_poly_packing_threshold`) turning any
degree-`d` packing into an `O(k ^ e)` lower bound for every real `e < d`
([DellVanMelkebeek2014]).

## Main definitions

* `Cslib.Complexity.OracleProtocol.ExecState`, `Cslib.Complexity.OracleProtocol.exec`,
  `Cslib.Complexity.OracleProtocol.reconstructHist`,
  `Cslib.Complexity.OracleProtocol.verifyTranscript`.
* `Cslib.Complexity.IsOracleProtocol`, `Cslib.Complexity.HasOracleProtocol`,
  `Cslib.Complexity.HasPolyOracleProtocol`, `Cslib.Complexity.HasExpOracleProtocol`.
* `Cslib.Complexity.HasExpCompression`, `Cslib.Complexity.HasExpKernel`.

## Main results

* `Cslib.Complexity.OracleProtocol.verifyTranscript_of_exec`,
  `Cslib.Complexity.OracleProtocol.exec_of_verifyTranscript`: completeness and soundness of
  transcript simulation.
* `Cslib.Complexity.IsOracleProtocol.of_polyTime_compression`,
  `Cslib.Complexity.IsKernelization.isOracleProtocol`: compressions and kernelizations yield
  oracle communication protocols of the same bit-cost.
* `Cslib.Complexity.compl_mem_NPPoly_of_oracleProtocol_packing`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_oracleProtocol_packing`,
  `Cslib.Complexity.PH_eq_SigmaP_three_of_oracleProtocol_packing`: bounded-communication oracle
  protocols for OR-packed instances collapse `coNP ⊆ NP/poly` and `PH = Σ₃`.
* `Cslib.Complexity.coNP_subset_NPPoly_of_orCrossComposes_oracleProtocol`: cross-composition lower
  bounds for polynomial-cost oracle protocols.
* `Cslib.Complexity.exists_poly_packing_threshold`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_packing`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_packing`: general sub-degree `O(k ^ e)`
  lower bounds (`e < d`) from degree-`d` OR-packings.

## References

* [H. L. Bodlaender, B. M. P. Jansen, and S. Kratsch, *Kernelization lower bounds by
  cross-composition*][BodlaenderJansenKratsch2014]
* [H. Dell and D. van Melkebeek, *Satisfiability allows no nontrivial sparsification unless the
  polynomial-time hierarchy collapses*][DellVanMelkebeek2014]
* [L. Fortnow and R. Santhanam, *Infeasibility of instance compression and succinct PCPs for
  NP*][FortnowSanthanam2011]
* [C. K. Yap, *Some consequences of non-uniform conditions on uniform classes*][Yap1983]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime Finset
open Cslib.ForMathlib.Finset (exists_fraction_tupleCover)

/-! ### Oracle communication protocol execution and transcript verification -/

namespace OracleProtocol

variable {β : Type*}

/-- Snapshot of a deterministic oracle communication protocol execution: `msgs` is the sequence of
bits sent by Player 1 so far, `hist` is the list of oracle replies received so far, and `verdict`
is `some v` once Player 1 has halted with verdict `v`. -/
@[ext]
structure ExecState where
  /-- Bits transmitted from Player 1 to Player 2 so far. -/
  msgs : List Bool
  /-- Oracle replies transmitted from Player 2 to Player 1 so far. -/
  hist : List (List Bool)
  /-- Final Boolean decision once Player 1 halts, or `none` while still communicating. -/
  verdict : Option Bool
  deriving DecidableEq

/-- Step-by-step execution of a deterministic oracle communication protocol for `fuel` rounds
[DellVanMelkebeek2014]. -/
@[expose] def exec (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) : ℕ → ExecState
  | 0 => ⟨[], [], none⟩
  | fuel + 1 =>
    let r := exec step oracle b fuel
    match r.verdict with
    | some _ => r
    | none =>
      match step (b, r.hist) with
      | Sum.inl v => ⟨r.msgs, r.hist, some v⟩
      | Sum.inr bit =>
        let msgs' := r.msgs ++ [bit]
        ⟨msgs', r.hist ++ [oracle msgs'], none⟩

/-- Reconstruct the sequence of oracle replies uniquely determined by Player 1's bit stream. -/
@[expose] def reconstructHist (oracle : List Bool → List Bool) (msgs : List Bool) :
    List (List Bool) :=
  (List.range msgs.length).map fun i => oracle (msgs.take (i + 1))

@[simp]
theorem length_reconstructHist (oracle : List Bool → List Bool) (msgs : List Bool) :
    (reconstructHist oracle msgs).length = msgs.length := by
  simp [reconstructHist]

theorem reconstructHist_append_singleton (oracle : List Bool → List Bool) (msgs : List Bool)
    (bit : Bool) :
    reconstructHist oracle (msgs ++ [bit]) =
      reconstructHist oracle msgs ++ [oracle (msgs ++ [bit])] := by
  simp only [reconstructHist, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.map_singleton]
  congr 1
  · exact List.map_congr_left fun i hi => congrArg oracle
      (List.take_append_of_le_length (Nat.succ_le_of_lt (List.mem_range.1 hi)))
  · rw [show msgs.length + 1 = (msgs ++ [bit]).length by simp, List.take_length]

theorem take_reconstructHist (oracle : List Bool → List Bool) (msgs : List Bool) {k : ℕ}
    (hk : k ≤ msgs.length) :
    (reconstructHist oracle msgs).take k = reconstructHist oracle (msgs.take k) := by
  refine List.ext_getElem (by simp [hk]) fun i h1 _ => ?_
  simp only [reconstructHist, List.getElem_take, List.getElem_map, List.getElem_range,
    List.take_take]
  simp only [List.length_take, length_reconstructHist] at h1
  rw [Nat.min_eq_left (by omega)]

/-- The oracle reply history produced by `exec` is always `reconstructHist oracle msgs`. -/
theorem exec_hist_eq_reconstructHist (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) :
    ∀ fuel, (exec step oracle b fuel).hist = reconstructHist oracle (exec step oracle b fuel).msgs
  | 0 => rfl
  | fuel + 1 => by
    have ih := exec_hist_eq_reconstructHist step oracle b fuel
    simp only [exec]
    split
    · exact ih
    · split <;> simp [ih, reconstructHist_append_singleton]

/-- Player 1's message length never exceeds the fuel, and once halted is strictly less than the
fuel. -/
theorem exec_msgs_length_le (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) :
    ∀ fuel, (exec step oracle b fuel).msgs.length ≤ fuel ∧
      ∀ v, (exec step oracle b fuel).verdict = some v →
        (exec step oracle b fuel).msgs.length + 1 ≤ fuel
  | 0 => ⟨Nat.zero_le _, fun _ h => by simp [exec] at h⟩
  | fuel + 1 => by
    obtain ⟨hlen, hhalt⟩ := exec_msgs_length_le step oracle b fuel
    simp only [exec]
    split
    · exact ⟨by omega, fun _ _ => (hhalt _ ‹_›).trans (Nat.le_succ _)⟩
    · split <;> simp <;> omega

/-- Once `exec` has halted, additional fuel leaves its state unchanged. -/
theorem exec_stable (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) {fuel : ℕ} {v : Bool}
    (h : (exec step oracle b fuel).verdict = some v) :
    ∀ {fuel' : ℕ}, fuel ≤ fuel' → exec step oracle b fuel' = exec step oracle b fuel := by
  intro fuel' hle
  induction hle with
  | refl => rfl
  | @step m _ ih => simp only [exec, ih, h]

/-- Two halted executions of the same protocol on the same input agree on their verdict. -/
theorem exec_verdict_unique (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) {f₁ f₂ : ℕ} {v₁ v₂ : Bool}
    (h₁ : (exec step oracle b f₁).verdict = some v₁)
    (h₂ : (exec step oracle b f₂).verdict = some v₂) : v₁ = v₂ := by
  have hEq := (exec_stable step oracle b h₁ (Nat.le_max_left f₁ f₂)).symm.trans
    (exec_stable step oracle b h₂ (Nat.le_max_right f₁ f₂))
  simpa [h₁, h₂] using congrArg ExecState.verdict hEq

/-- Stepwise consistency: every intermediate step before halting matches `msgs[i]`. -/
private theorem exec_steps_spec (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) :
    ∀ fuel,
      (∀ i, (hi : i < (exec step oracle b fuel).msgs.length) →
        step (b, (exec step oracle b fuel).hist.take i) =
          Sum.inr ((exec step oracle b fuel).msgs.getD i false)) ∧
      (∀ v, (exec step oracle b fuel).verdict = some v →
        step (b, (exec step oracle b fuel).hist) = Sum.inl v)
  | 0 => ⟨fun _ hi => by simp [exec] at hi, fun _ h => by simp [exec] at h⟩
  | fuel + 1 => by
    obtain ⟨ihs, ihv⟩ := exec_steps_spec step oracle b fuel
    simp only [exec]
    cases hres : (exec step oracle b fuel).verdict with
    | some _ => exact ⟨ihs, ihv⟩
    | none =>
      cases hstep : step (b, (exec step oracle b fuel).hist) with
      | inl v => exact ⟨ihs, fun v' hv' => Option.some_injective Bool hv' ▸ hstep⟩
      | inr bit =>
        refine ⟨fun i hi => ?_, fun _ h => by simp at h⟩
        have hlen : (exec step oracle b fuel).hist.length =
            (exec step oracle b fuel).msgs.length := by
          rw [exec_hist_eq_reconstructHist, length_reconstructHist]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | rfl
        · rw [List.take_append_of_le_length (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_append_left hlt]
          simpa [List.getD_eq_getElem?_getD] using ihs i hlt
        · rw [← hlen, List.take_left, hlen, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl]
          simpa using hstep

/-- Polynomial-time transcript verifier: checks that Player 1, given `b` and oracle replies `hist`,
emits exactly `msgs` bit by bit and then halts with verdict `v`. -/
@[expose] def verifyTranscript (step : β × List (List Bool) → Bool ⊕ Bool)
    (b : β) (msgs : List Bool) (hist : List (List Bool)) (v : Bool) : Bool :=
  decide (msgs.length = hist.length) &&
    ((List.range msgs.length).all fun i =>
      Sum.elim (fun _ => false) (fun bit => decide (bit = msgs.getD i false))
        (step (b, hist.take i))) &&
    Sum.elim (fun v' => decide (v' = v)) (fun _ => false) (step (b, hist))

/-- **Completeness of transcript verification.** Any halted execution passes `verifyTranscript`. -/
theorem verifyTranscript_of_exec (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) {fuel : ℕ} {v : Bool}
    (h : (exec step oracle b fuel).verdict = some v) :
    verifyTranscript step b (exec step oracle b fuel).msgs
      (exec step oracle b fuel).hist v = true := by
  obtain ⟨hsteps, hterm⟩ := exec_steps_spec step oracle b fuel
  have hlen : (exec step oracle b fuel).msgs.length = (exec step oracle b fuel).hist.length := by
    rw [exec_hist_eq_reconstructHist, length_reconstructHist]
  simp only [verifyTranscript, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  exact ⟨⟨hlen, fun i hi => by simp [hsteps i hi]⟩, by simp [hterm v h]⟩

/-- **Soundness of transcript verification.** If `(msgs, reconstructHist oracle msgs)` passes
`verifyTranscript` for verdict `v`, then the real protocol on `b` reaches `(msgs, hist, some v)`
in `msgs.length + 1` steps. -/
theorem exec_of_verifyTranscript (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (b : β) (msgs : List Bool) (v : Bool)
    (h : verifyTranscript step b msgs (reconstructHist oracle msgs) v = true) :
    exec step oracle b (msgs.length + 1) = ⟨msgs, reconstructHist oracle msgs, some v⟩ := by
  simp only [verifyTranscript, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨_, hsteps⟩, hterm⟩ := h
  have hprefix : ∀ k ≤ msgs.length,
      exec step oracle b k = ⟨msgs.take k, reconstructHist oracle (msgs.take k), none⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < msgs.length := by omega
      have hstepk := hsteps k hk'
      rw [take_reconstructHist oracle msgs hk'.le] at hstepk
      cases hval : step (b, reconstructHist oracle (msgs.take k)) with
      | inl _ => simp [hval] at hstepk
      | inr bit =>
        simp only [hval, Sum.elim_inr, decide_eq_true_eq, List.getD_eq_getElem _ _ hk'] at hstepk
        simp only [exec, ih hk'.le, hval, hstepk, reconstructHist_append_singleton,
          List.take_succ_eq_append_getElem hk']
  have hpre : exec step oracle b msgs.length = ⟨msgs, reconstructHist oracle msgs, none⟩ := by
    simpa using hprefix msgs.length le_rfl
  cases hval : step (b, reconstructHist oracle msgs) with
  | inr _ => simp [hval] at hterm
  | inl v' =>
    simp only [hval, Sum.elim_inl, decide_eq_true_eq] at hterm
    simp [exec, hpre, hval, hterm]

/-- Verifying a transcript for a fixed verdict `v` is computable in polynomial time whenever
Player 1's step function is computable in polynomial time. -/
theorem computableInPolyTime_verifyTranscript {β : Type} {encB : β ↪ List Bool}
    {step : β × List (List Bool) → Bool ⊕ Bool}
    (hstep : ComputableInPolyTime step (encProd encB (encList encBits)) (encSum encBool encBool))
    (v : Bool) :
    ComputableInPolyTime
      (fun p : β × (List Bool × List (List Bool)) => verifyTranscript step p.1 p.2.1 p.2.2 v)
      (encProd encB (encProd encBits (encList encBits))) encBool := by
  polytime [verifyTranscript]

end OracleProtocol

/-! ### Protocol predicates and exponent-bounded compression/kernel classes -/

section Defs

variable {α β : Type}

/-- `(step, oracle)` is an *oracle communication protocol* deciding `B` within communication cost
`cost b` bits from Player 1 to Player 2: Player 1 runs in polynomial time, oracle replies along
executions have lengths polynomially bounded in `|encB b|`, and the protocol halts within `cost b`
Player-1 bits with the exact membership verdict for `B`. -/
structure IsOracleProtocol (encB : β ↪ List Bool) (B : Set β)
    (step : β × List (List Bool) → Bool ⊕ Bool)
    (oracle : List Bool → List Bool) (cost : β → ℕ) : Prop where
  /-- Player 1's step function is computable in polynomial time. -/
  step_polyTime : ComputableInPolyTime step (encProd encB (encList encBits))
    (encSum encBool encBool)
  /-- Oracle replies read along each run have lengths polynomially bounded in the input length. -/
  reply_polyBounded : ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧
    ∀ b, ∀ ans ∈ (OracleProtocol.exec step oracle b (cost b + 1)).hist,
      ans.length ≤ q (encB b).length
  /-- The protocol halts within `cost b` transmitted bits and decides `B`. -/
  decides : ∀ b, ∃ v : Bool,
    (OracleProtocol.exec step oracle b (cost b + 1)).verdict = some v ∧ (v = true ↔ b ∈ B)

/-- The parameterized problem `(B, κ)` has an oracle communication protocol of cost at most
`h (κ b)`. -/
@[expose] def HasOracleProtocol (encB : β ↪ List Bool) (κ : β → ℕ) (B : Set β)
    (h : ℕ → ℕ) : Prop :=
  ∃ (step : β × List (List Bool) → Bool ⊕ Bool) (oracle : List Bool → List Bool)
    (cost : β → ℕ), IsOracleProtocol encB B step oracle cost ∧ ∀ b, cost b ≤ h (κ b)

/-- The parameterized problem `(B, κ)` has an oracle communication protocol of cost polynomially
bounded in `κ b`. -/
@[expose] def HasPolyOracleProtocol (encB : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  ∃ h : ℕ → ℕ, PolynomiallyBounded h ∧ HasOracleProtocol encB κ B h

/-- The parameterized problem `(B, κ)` has an oracle communication protocol of communication cost
`O((κ b + 1) ^ e)` bits for a real exponent `e`. -/
@[expose] def HasExpOracleProtocol (encB : β ↪ List Bool) (κ : β → ℕ) (B : Set β)
    (e : ℝ) : Prop :=
  ∃ (h : ℕ → ℕ) (C : ℝ), HasOracleProtocol encB κ B h ∧ ∀ k, (h k : ℝ) ≤ C * ((k : ℝ) + 1) ^ e

/-- The parameterized problem `(A, κ)` has a compression of bit-size `O((κ a + 1) ^ e)` for a real
exponent `e`. -/
@[expose] def HasExpCompression (enc : α ↪ List Bool) (κ : α → ℕ) (A : Set α) (e : ℝ) : Prop :=
  ∃ (B : Set (List Bool)) (K : α → List Bool) (h : ℕ → ℕ) (C : ℝ),
    IsCompression enc κ A encBits B K h ∧ ∀ k, (h k : ℝ) ≤ C * ((k : ℝ) + 1) ^ e

/-- The parameterized problem `(A, κ)` has a kernelization of bit-size and parameter bound
`O((κ a + 1) ^ e)` for a real exponent `e`. -/
@[expose] def HasExpKernel (enc : α ↪ List Bool) (κ : α → ℕ) (A : Set α) (e : ℝ) : Prop :=
  ∃ (K : α → α) (g : ℕ → ℕ) (C : ℝ),
    IsKernelization enc κ A K g ∧ ∀ k, (g k : ℝ) ≤ C * ((k : ℝ) + 1) ^ e

end Defs

/-! ### Bridges between compressions, kernelizations, and oracle protocols -/

section Bridges

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {κ : α → ℕ} {A : Set α}
  {B : Set β}

/-- Any function whose real cast is bounded by `C * (k + 1) ^ e` is polynomially bounded. -/
theorem polynomiallyBounded_of_rpow_le {h : ℕ → ℕ} {C e : ℝ}
    (hh : ∀ k, (h k : ℝ) ≤ C * ((k : ℝ) + 1) ^ e) : PolynomiallyBounded h := by
  refine polynomiallyBounded_iff_le.mpr ⟨⌈max C 1⌉₊, ⌈max e 0⌉₊, fun k => ?_⟩
  have hC : C ≤ ⌈max C 1⌉₊ := (le_max_left C 1).trans (Nat.le_ceil _)
  have he : e ≤ ⌈max e 0⌉₊ := (le_max_left e 0).trans (Nat.le_ceil _)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : (h k : ℝ) ≤ (⌈max C 1⌉₊ : ℝ) * ((k : ℝ) + 1) ^ (⌈max e 0⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact (hh k).trans (by gcongr)
  exact_mod_cast h1

theorem HasExpOracleProtocol.hasPolyOracleProtocol {e : ℝ}
    (h : HasExpOracleProtocol enc κ A e) : HasPolyOracleProtocol enc κ A :=
  let ⟨f, _, hf, hbound⟩ := h
  ⟨f, polynomiallyBounded_of_rpow_le hbound, hf⟩

private def compressionStep (f : β → List Bool) (emptyVerdict : Bool)
    (p : β × List (List Bool)) : Bool ⊕ Bool :=
  if p.2.length < (f p.1).length then Sum.inr ((f p.1).getD p.2.length false)
  else if (f p.1).length = 0 then Sum.inl emptyVerdict
  else Sum.inl ((p.2.reverse.getD 0 []).getD 0 false)

/-- **One-bit-reply oracle protocol from a polynomial-time compression.** Sending `f b` bit by bit
to the indicator oracle `m ↦ [decide (m ∈ Z)]` decides `B` with communication cost at most
`cost b` whenever `(f b).length ≤ cost b`. -/
theorem IsOracleProtocol.of_polyTime_compression {f : β → List Bool} {Z : Set (List Bool)}
    {cost : β → ℕ} (hf : ComputableInPolyTime f encB encBits)
    (hmem : ∀ b, f b ∈ Z ↔ b ∈ B) (hlen : ∀ b, (f b).length ≤ cost b) :
    ∃ (step : β × List (List Bool) → Bool ⊕ Bool) (oracle : List Bool → List Bool),
      IsOracleProtocol encB B step oracle cost := by
  classical
  let step := compressionStep f (decide ([] ∈ Z))
  let oracle : List Bool → List Bool := fun m => [decide (m ∈ Z)]
  have hrun (b : β) : OracleProtocol.exec step oracle b (cost b + 1) =
      ⟨f b, OracleProtocol.reconstructHist oracle (f b), some (decide (f b ∈ Z))⟩ := by
    have hfinal : OracleProtocol.exec step oracle b ((f b).length + 1) =
        ⟨f b, OracleProtocol.reconstructHist oracle (f b), some (decide (f b ∈ Z))⟩ := by
      refine OracleProtocol.exec_of_verifyTranscript step oracle b (f b) (decide (f b ∈ Z)) ?_
      simp only [OracleProtocol.verifyTranscript, OracleProtocol.length_reconstructHist,
        decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true, List.mem_range]
      refine ⟨fun i hi => by simp [step, compressionStep, hi, hi.le], ?_⟩
      simp only [step, compressionStep, OracleProtocol.length_reconstructHist, lt_self_iff_false,
        ↓reduceIte]
      cases hw : f b with
      | nil => simp
      | cons x xs =>
        simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
        rw [← List.dropLast_append_getLast (List.cons_ne_nil x xs),
          OracleProtocol.reconstructHist_append_singleton, List.dropLast_append_getLast]
        simp [oracle]
    exact (OracleProtocol.exec_stable step oracle b (by rw [hfinal])
      (Nat.add_le_add_right (hlen b) 1)).trans hfinal
  refine ⟨step, oracle, by polytime [step, compressionStep],
    ⟨fun _ => 1, by fun_prop, fun b ans hans => ?_⟩,
    fun b => ⟨decide (f b ∈ Z), by rw [hrun], by simp [hmem b]⟩⟩
  rw [hrun] at hans
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hans
  simp [oracle]

/-- Every kernelization yields an oracle communication protocol with the same bit-size bound. -/
theorem IsKernelization.isOracleProtocol {K : α → α} {g : ℕ → ℕ}
    (hK : IsKernelization enc κ A K g) : HasOracleProtocol enc κ A g := by
  obtain ⟨step, oracle, hProt⟩ := IsOracleProtocol.of_polyTime_compression (B := A) (encB := enc)
    (f := fun a => enc (K a)) (Z := enc '' A) (cost := fun a => (enc (K a)).length)
    ((of_eq (f := enc) (encIn := enc) (encOut := encBits) fun _ => rfl).comp hK.polyTime)
    (fun a => enc.injective.mem_set_image.trans (hK.mem_iff a)) fun _ => le_rfl
  exact ⟨step, oracle, _, hProt, hK.length_le⟩

theorem HasPolyKernel.hasPolyOracleProtocol (h : HasPolyKernel enc κ A) :
    HasPolyOracleProtocol enc κ A :=
  let ⟨_, g, hg, hK⟩ := h
  ⟨g, hg, hK.isOracleProtocol⟩

theorem HasExpKernel.hasExpOracleProtocol {e : ℝ} (h : HasExpKernel enc κ A e) :
    HasExpOracleProtocol enc κ A e :=
  let ⟨_, g, C, hK, hg⟩ := h
  ⟨g, C, hK.isOracleProtocol, hg⟩

/-- A compression whose parameter is polynomially bounded in the encoded input length yields an
oracle communication protocol with the same bit-size bound. -/
theorem IsCompression.hasOracleProtocol_of_polyBounded_param {K : α → β} {h : ℕ → ℕ}
    (hK : IsCompression enc κ A encB B K h)
    (hκ : PolyBounded (fun a => (enc a).length) κ) :
    HasOracleProtocol enc κ A h := by
  obtain ⟨step, oracle, hProt⟩ := IsOracleProtocol.of_polyTime_compression (B := A) (encB := enc)
    (f := fun a => encB (K a)) (Z := encB '' B) (cost := fun a => (encB (K a)).length)
    (hK.encode.computableInPolyTime_comp (id' (encIn := enc)) hκ)
    (fun a => encB.injective.mem_set_image.trans (hK.mem_iff a)) fun _ => le_rfl
  exact ⟨step, oracle, _, hProt, hK.length_le⟩

theorem HasExpCompression.hasExpOracleProtocol_of_polyBounded_param {e : ℝ}
    (h : HasExpCompression enc κ A e) (hκ : PolyBounded (fun a => (enc a).length) κ) :
    HasExpOracleProtocol enc κ A e :=
  let ⟨_, _, f, C, hK, hf⟩ := h
  ⟨f, C, hK.hasOracleProtocol_of_polyBounded_param hκ, hf⟩

/-- Pulling back an oracle communication protocol along a polynomial-time map `g`. -/
theorem IsOracleProtocol.comap {step : β × List (List Bool) → Bool ⊕ Bool}
    {oracle : List Bool → List Bool} {cost : β → ℕ}
    (hProt : IsOracleProtocol encB B step oracle cost) {g : α → β}
    (hg : ComputableInPolyTime g enc encB) (hmem : ∀ a, g a ∈ B ↔ a ∈ A) :
    IsOracleProtocol enc A (fun p => step (g p.1, p.2)) oracle (fun a => cost (g a)) := by
  obtain ⟨q, hq, hrep⟩ := hProt.reply_polyBounded
  obtain ⟨Q, hQ⟩ := hg.polyBounded_length.exists_polynomial
  obtain ⟨cq, dq, hcq⟩ := polynomiallyBounded_iff_le.1 hq
  have hexec (a : α) (fuel : ℕ) :
      OracleProtocol.exec (fun p => step (g p.1, p.2)) oracle a fuel =
        OracleProtocol.exec step oracle (g a) fuel := by
    induction fuel with
    | zero => rfl
    | succ _ ih => simp [OracleProtocol.exec, ih]
  refine ⟨by polytime, ⟨fun n => cq * (Q.eval n + 1) ^ dq, by fun_prop, fun a ans hans => ?_⟩,
    fun a => ?_⟩
  · have hQa := hQ a
    refine (hrep (g a) ans (hexec a _ ▸ hans)).trans ((hcq _).trans ?_)
    dsimp only
    gcongr
  · obtain ⟨v, hv, hiff⟩ := hProt.decides (g a)
    exact ⟨v, (hexec a _).symm ▸ hv, hiff.trans (hmem a)⟩

end Bridges

/-! ### Oracle communication protocol packing collapse theorems -/

section Collapse

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}

/-- Arithmetic helper: if `2 ^ (c + 1) ≤ s ^ t`, then `c + 1 ≤ s * t`. -/
private theorem add_one_le_mul_of_two_pow_le_pow {c s t : ℕ}
    (h : 2 ^ (c + 1) ≤ s ^ t) : c + 1 ≤ s * t := by
  have h1 : 2 ^ (c + 1) ≤ 2 ^ (s * t) := h.trans <| by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le t
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 h1

/-- Bernoulli bound in `ℕ`: `2 * (s - 1) ^ (s - 1) ≤ s ^ (s - 1)` for `s ≥ 2`. -/
private theorem two_mul_pred_pow_le_pow {s : ℕ} (hs : 2 ≤ s) :
    2 * (s - 1) ^ (s - 1) ≤ s ^ (s - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : (2 : ℝ) ≤ (1 + (m : ℝ)⁻¹) ^ m := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ (m : ℝ)⁻¹ by linarith [inv_nonneg.mpr hm.le]) m
    rwa [mul_inv_cancel₀ hm.ne', one_add_one_eq_two] at this
  have h2 : (2 : ℝ) * (m : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ m := by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ m)
    rwa [← mul_pow, add_mul, one_mul, inv_mul_cancel₀ hm.ne', ← Nat.cast_add_one] at this
  exact_mod_cast h2

/-- Iterated `1 / s`-covering step: `k` realized values shrink the uncovered subset by a factor
of `((s - 1) / s) ^ k`. -/
private theorem exists_iter_packingTupleCover {γ δ : Type*} {t s : ℕ} (hs : 2 ≤ s)
    (F : (Fin t → γ) → δ) (Y : Finset δ) (hY : #Y < s ^ t) (R : Finset γ)
    (hFY : ∀ g : Fin t → γ, (∀ i, g i ∈ R) → F g ∈ Y) (k : ℕ) :
    ∃ S₀ : Finset δ, ∃ R' ⊆ R, #S₀ ≤ k ∧ s ^ k * #R' ≤ (s - 1) ^ k * #R ∧
      (∀ y ∈ S₀, ∃ g : Fin t → γ, (∀ i, g i ∈ R) ∧ F g = y) ∧
      ∀ a ∈ R, a ∉ R' → ∃ g : Fin t → γ, (∀ i, g i ∈ R) ∧ a ∈ Set.range g ∧ F g ∈ S₀ := by
  classical
  induction k with
  | zero => exact ⟨∅, R, Subset.rfl, le_rfl, by simp, by simp, fun _ ha hna => absurd ha hna⟩
  | succ k ih =>
    obtain ⟨S₀, R', hR'R, hS₀card, hR'card, hS₀mem, hR'cov⟩ := ih
    rcases R'.eq_empty_or_nonempty with rfl | hR'
    · exact ⟨S₀, ∅, empty_subset _, hS₀card.trans (Nat.le_succ _), by simp, hS₀mem, hR'cov⟩
    · obtain ⟨y, _, C, hCR', hycov, hCmem⟩ :=
        exists_fraction_tupleCover R' hR' F Y hY fun g hg => hFY g fun i => hR'R (hg i)
      have hR'pos := card_pos.2 hR'
      obtain ⟨a₀, ha₀⟩ := card_pos.1 (by nlinarith : 0 < #C)
      obtain ⟨g₀, hg₀, -, hFg₀⟩ := hCmem a₀ ha₀
      refine ⟨insert y S₀, R' \ C, sdiff_subset.trans hR'R,
        (card_insert_le _ _).trans (Nat.add_le_add_right hS₀card 1), ?_,
        (forall_mem_insert _ _ _).2 ⟨⟨g₀, fun i => hR'R (hg₀ i), hFg₀⟩, hS₀mem⟩,
        fun a haR hanot => ?_⟩
      · have := card_sdiff_add_card_eq_card hCR'
        have : s - 1 + 1 = s := by omega
        have hstep : s * #(R' \ C) ≤ (s - 1) * #R' := by nlinarith
        rw [pow_succ, pow_succ]
        nlinarith [Nat.mul_le_mul_left (s ^ k) hstep, Nat.mul_le_mul_left (s - 1) hR'card]
      · by_cases haR' : a ∈ R'
        · obtain ⟨g, hg, hag, hFg⟩ := hCmem a (by grind)
          exact ⟨g, fun i => hR'R (hg i), hag, hFg ▸ mem_insert_self _ _⟩
        · obtain ⟨g, hg, hag, hgS⟩ := hR'cov a haR haR'
          exact ⟨g, hg, hag, mem_insert_of_mem hgS⟩

/-- **Packing tuple cover for bitstrings.** If `2 ^ (c + 1) ≤ s ^ t`, `#R < 2 ^ (n + 1)`, and `F`
maps `t`-tuples over `R` to bitstrings of length at most `c`, then at most `s * (n + 1)` realized
values of `F` cover all elements of `R`. -/
private theorem exists_packing_tupleCover_bits {γ : Type*} {t s c n : ℕ}
    (hc : 2 ^ (c + 1) ≤ s ^ t) (F : (Fin t → γ) → List Bool) (R : Finset γ)
    (hR : #R < 2 ^ (n + 1)) (hF : ∀ g : Fin t → γ, (∀ i, g i ∈ R) → (F g).length ≤ c) :
    ∃ S : Finset (List Bool), #S ≤ s * (n + 1) ∧
      (∀ w ∈ S, ∃ g : Fin t → γ, (∀ i, g i ∈ R) ∧ F g = w) ∧
      ∀ a ∈ R, ∃ g : Fin t → γ, (∀ i, g i ∈ R) ∧ a ∈ Set.range g ∧ F g ∈ S := by
  have hs : 2 ≤ s := by
    by_contra hlt
    have : 2 ≤ s ^ t := (Nat.le_self_pow (Nat.succ_ne_zero c) 2).trans hc
    have : s ^ t ≤ 1 := by simpa using Nat.pow_le_pow_left (show s ≤ 1 by omega) t
    omega
  obtain ⟨S, R', _, hScard, hR'card, hSmem, hR'cov⟩ := exists_iter_packingTupleCover hs F _
    ((Cslib.BitString.card_shortWords_lt c).trans_le hc) R
    (fun g hg => Cslib.BitString.mem_shortWords.2 (hF g hg)) ((s - 1) * (n + 1))
  have hpow : 2 ^ (n + 1) * (s - 1) ^ ((s - 1) * (n + 1)) ≤ s ^ ((s - 1) * (n + 1)) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (two_mul_pred_pow_le_pow hs) _
  have hR'0 : R' = ∅ := card_eq_zero.1 <| Nat.lt_one_iff.1 <| Nat.lt_of_mul_lt_mul_left <|
    (hR'card.trans_lt (Nat.mul_lt_mul_of_pos_left hR (Nat.pow_pos (by omega)))).trans_le
      (by simpa [mul_comm] using hpow)
  exact ⟨S, hScard.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)), hSmem,
    fun a ha => hR'cov a ha (hR'0 ▸ notMem_empty a)⟩

/-- **Advice construction for one length.** Given an oracle protocol on `B` and an OR-combining map
`P` that compresses `t n`-tuples of pairwise `r`-related length-`n` instances of `A` to at most
`c n` Player-1 bits with `2 ^ (c n + 1) ≤ (s n) ^ (t n)`, there exists a set of at most
`#T * s n * (n + 1)` realized transcripts covering all length-`n` no-instances of `A`. -/
private theorem exists_oracleProtocol_advice {r : α × α → Bool}
    (hr : Equivalence fun a b => r (a, b) = true)
    (P : List α → β)
    {step : β × List (List Bool) → Bool ⊕ Bool} {oracle : List Bool → List Bool} {cost : β → ℕ}
    (hProt : IsOracleProtocol encB B step oracle cost)
    (t s c : ℕ → ℕ) (n : ℕ) (hc : 2 ^ (c n + 1) ≤ (s n) ^ (t n))
    (hcost : ∀ l : List α, l.length = t n → (∀ a ∈ l, (enc a).length = n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → cost (P l) ≤ c n)
    (T : Finset α) (hT : ∀ a, (enc a).length ≤ n → ∃ z ∈ T, r (z, a) = true) :
    ∃ S : Finset (List Bool), #S ≤ #T * (s n * (n + 1)) ∧
      (∀ w ∈ S, w.length ≤ c n ∧ ∃ l : List α, (encList enc l).length ≤ t n * (2 * n + 1) ∧
        (OracleProtocol.exec step oracle (P l) (cost (P l) + 1)).msgs = w) ∧
      (∀ a, a ∉ A → (enc a).length = n → ∃ l : List α, a ∈ l ∧
        (∀ b ∈ l, r (a, b) = true) ∧ (∀ b ∈ l, b ∉ A) ∧
        (OracleProtocol.exec step oracle (P l) (cost (P l) + 1)).msgs ∈ S ∧
        (encList enc l).length ≤ t n * (2 * n + 1)) := by
  classical
  let R (z : α) : Finset α :=
    ((Cslib.BitString.shortWords n).preimage enc enc.injective.injOn).filter
      fun a => (enc a).length = n ∧ a ∉ A ∧ r (z, a) = true
  have hR {z a : α} : a ∈ R z ↔ (enc a).length = n ∧ a ∉ A ∧ r (z, a) = true := by
    simp only [R, mem_filter, mem_preimage, Cslib.BitString.mem_shortWords]
    exact ⟨And.right, fun h => ⟨h.1.le, h⟩⟩
  have hmem {z : α} {g : Fin (t n) → α} (hg : ∀ i, g i ∈ R z) {a : α} (ha : a ∈ List.ofFn g) :
      (enc a).length = n ∧ a ∉ A ∧ r (z, a) = true :=
    let ⟨i, hi⟩ := List.mem_ofFn.1 ha
    hi ▸ hR.1 (hg i)
  have hlen_ofFn {z : α} {g : Fin (t n) → α} (hg : ∀ i, g i ∈ R z) :
      (encList enc (List.ofFn g)).length ≤ t n * (2 * n + 1) := by
    simpa [List.length_ofFn] using length_encList_le enc (List.ofFn g) fun _ hb => (hmem hg hb).1.le
  let F : (Fin (t n) → α) → List Bool := fun g =>
    (OracleProtocol.exec step oracle (P (List.ofFn g)) (cost (P (List.ofFn g)) + 1)).msgs
  have hFlen {z : α} {g : Fin (t n) → α} (hg : ∀ i, g i ∈ R z) : (F g).length ≤ c n := by
    obtain ⟨v, hv, -⟩ := hProt.decides (P (List.ofFn g))
    have := (OracleProtocol.exec_msgs_length_le step oracle (P (List.ofFn g)) _).2 v hv
    have := hcost _ List.length_ofFn (fun _ ha => (hmem hg ha).1)
      fun _ ha _ hb => hr.trans (hr.symm (hmem hg ha).2.2) (hmem hg hb).2.2
    dsimp only [F]
    omega
  choose S' hS'card hS'mem hS'cov using fun z => exists_packing_tupleCover_bits hc F (R z)
    ((card_filter_le _ _).trans_lt <|
      (card_le_card_of_injOn enc (fun _ h => mem_preimage.1 h) enc.injective.injOn).trans_lt
        (Cslib.BitString.card_shortWords_lt n))
    fun _ hg => hFlen hg
  refine ⟨T.biUnion S', card_biUnion_le.trans <| by
      simpa using sum_le_card_nsmul T (fun z => #(S' z)) (s n * (n + 1)) fun z _ => hS'card z,
    fun w hw => ?_, fun a ha han => ?_⟩
  · obtain ⟨z, -, hwz⟩ := mem_biUnion.1 hw
    obtain ⟨g, hg, rfl⟩ := hS'mem z w hwz
    exact ⟨hFlen hg, List.ofFn g, hlen_ofFn hg, rfl⟩
  · obtain ⟨z, hzT, hz⟩ := hT a han.le
    obtain ⟨g, hg, ⟨i, hi⟩, hgS⟩ := hS'cov z a (hR.2 ⟨han, ha, hz⟩)
    exact ⟨List.ofFn g, List.mem_ofFn.2 ⟨i, hi⟩,
      fun _ hb => hr.trans (hr.symm hz) (hmem hg hb).2.2,
      fun _ hb => (hmem hg hb).2.1, mem_biUnion.2 ⟨z, hzT, hgS⟩, hlen_ofFn hg⟩

/-- Encoding-length bound for the transcript-advice list at input length `n`. -/
private theorem advice_encList_length_le (oracle : List Bool → List Bool)
    (S : Finset (List Bool)) {cardBound msgBound replyBound : ℕ}
    (hcard : #S ≤ cardBound) (hmsg : ∀ w ∈ S, w.length ≤ msgBound)
    (hrep : ∀ w ∈ S, ∀ ans ∈ OracleProtocol.reconstructHist oracle w, ans.length ≤ replyBound) :
    (encList (encProd encBits (encList encBits))
      (S.toList.map fun w => (w, OracleProtocol.reconstructHist oracle w))).length ≤
      cardBound * (2 * (2 * msgBound + 1 + msgBound * (2 * replyBound + 1)) + 1) := by
  refine (length_encList_le _ _ (b := 2 * msgBound + 1 + msgBound * (2 * replyBound + 1))
    fun e he => ?_).trans ?_
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
    have hwlen := hmsg w (Finset.mem_toList.1 hw)
    have hhist : (encList encBits (OracleProtocol.reconstructHist oracle w)).length ≤
        msgBound * (2 * replyBound + 1) := by
      refine (length_encList_le encBits _ (hrep w (Finset.mem_toList.1 hw))).trans ?_
      rw [OracleProtocol.length_reconstructHist]
      gcongr
    enc_len
  · simp only [List.length_map, Finset.length_toList]
    gcongr

open scoped Classical in
/-- `NP` membership of the transcript-advice tuple verifier used in
`compl_mem_NPPoly_of_oracleProtocol_packing`. -/
private theorem adviceCheck_mem_NP (D : Decoder enc) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {P : List α → β}
    (hP : ComputableInPolyTime P (encList enc) encB)
    {step : β × List (List Bool) → Bool ⊕ Bool}
    (hstep : ComputableInPolyTime step (encProd encB (encList encBits)) (encSum encBool encBool))
    (Q : Polynomial ℕ)
    (D' : Decoder (encList (encProd encBits (encList encBits)))) :
    {x : List Bool × α | ∃ l : List α,
      (decide (x.2 ∈ l) && l.all (fun b => r (x.2, b)) &&
        decide ((encList enc l).length ≤ Q.eval (enc x.2).length) &&
        (D'.decode x.1).any (fun entry =>
          OracleProtocol.verifyTranscript step (P l) entry.1 entry.2 false)) = true} ∈
      NP (encProd encBits enc) := by
  have _ := OracleProtocol.computableInPolyTime_verifyTranscript hstep false
  refine mem_NP_of_witness (p := Q) (check := fun p : (List Bool × α) × List α =>
    decide (p.1.2 ∈ p.2) && p.2.all (fun b => r (p.1.2, b)) &&
      decide ((encList enc p.2).length ≤ Q.eval (enc p.1.2).length) &&
      (D'.decode p.1.1).any fun entry =>
        OracleProtocol.verifyTranscript step (P p.2) entry.1 entry.2 false)
    (Decoder.list D) (by polytime) (fun _ _ => Iff.rfl) fun _ l hl => ⟨l, hl, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  exact hl.1.2.trans (Q.eval_mono (length_le_encProd_right _ _ _))

/-- **Bounded-communication oracle protocols for OR-packed tuples put the complement in `NP/poly`**
(deterministic-Player-1 Complementary Witness Lemma [DellVanMelkebeek2014]).
Let `r` be a polynomial equivalence relation on `(α, enc)`, let `P : List α → β` be a
polynomial-time OR-combiner on nonempty lists of pairwise `r`-related instances, and let `B` have
an oracle communication protocol `(step, oracle, cost)`. If for polynomially bounded `t, s`
and bounds `c n` with `2 ^ (c n + 1) ≤ (s n) ^ (t n)`, every `t n`-tuple of pairwise
`r`-related length-`n` instances satisfies `cost (P l) ≤ c n`, then `Aᶜ ∈ NPPoly enc`. -/
theorem compl_mem_NPPoly_of_oracleProtocol_packing (D : Decoder enc) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {P : List α → β}
    (hP : ComputableInPolyTime P (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {step : β × List (List Bool) → Bool ⊕ Bool} {oracle : List Bool → List Bool} {cost : β → ℕ}
    (hProt : IsOracleProtocol encB B step oracle cost)
    {t s c : ℕ → ℕ} (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hc : ∀ n, 2 ^ (c n + 1) ≤ (s n) ^ (t n))
    (hcost : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length = n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → cost (P l) ≤ c n) :
    Aᶜ ∈ NPPoly enc := by
  classical
  obtain ⟨cR, hcR, hT⟩ := hr.classes
  choose T hTc hT using hT
  choose S hScard hSsound hScomplete using fun n =>
    exists_oracleProtocol_advice (A := A) (B := B) hr.equivalence P hProt t s c n (hc n)
      (hcost n) (T n) (hT n)
  obtain ⟨Q, hQ⟩ := (PolyBounded.of_polynomiallyBounded id
    (show PolynomiallyBounded fun n => t n * (2 * n + 1) by fun_prop)).exists_polynomial
  obtain ⟨QP, hQP⟩ := hP.polyBounded_length.exists_polynomial
  obtain ⟨qRep, hqRep, hRepBound⟩ := hProt.reply_polyBounded
  obtain ⟨cq, dq, hcq⟩ := polynomiallyBounded_iff_le.1 hqRep
  let D' : Decoder (encList (encProd encBits (encList encBits))) :=
    Decoder.list (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))
  refine ⟨fun n => encList (encProd encBits (encList encBits))
      ((S n).toList.map fun w => (w, OracleProtocol.reconstructHist oracle w)),
    ?_, _, adviceCheck_mem_NP D hr hP hProt.step_polyTime Q D', fun a => ?_⟩
  · refine PolynomiallyBounded.mono_of_le
      (g := fun n => cR n * (s n * (n + 1)) * (2 * (2 * (s n * t n) + 1 +
        (s n * t n) * (2 * (cq * (QP.eval (Q.eval n) + 1) ^ dq) + 1)) + 1))
      (by fun_prop) fun n => advice_encList_length_le oracle (S n)
        ((hScard n).trans (Nat.mul_le_mul_right _ (hTc n)))
        (fun w hw => (hSsound n w hw).1.trans
          (Nat.le_of_succ_le (add_one_le_mul_of_two_pow_le_pow (hc n))))
        fun w hw ans hans => ?_
    obtain ⟨_, l, hlenl, hweq⟩ := hSsound n w hw
    have hPle : (encB (P l)).length ≤ QP.eval (Q.eval n) :=
      (hQP l).trans (QP.eval_mono (hlenl.trans (hQ n)))
    rw [← hweq, ← OracleProtocol.exec_hist_eq_reconstructHist] at hans
    exact (hRepBound (P l) ans hans).trans ((hcq _).trans (by gcongr))
  · have hpair {l : List α} (hrel : ∀ b ∈ l, r (a, b) = true) :
        ∀ b ∈ l, ∀ b' ∈ l, r (b, b') = true := fun b hb b' hb' =>
      hr.equivalence.trans (hr.equivalence.symm (hrel b hb)) (hrel b' hb')
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, D'.decode_enc, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_map, Finset.mem_toList]
    constructor
    · intro ha
      obtain ⟨l, hal, hrel, hno, hS, hlen⟩ := hScomplete (enc a).length a ha rfl
      obtain ⟨v, hv, hviff⟩ := hProt.decides (P l)
      have hvfalse : v = false := Bool.eq_false_iff.2 fun h =>
        let ⟨b, hb, hbA⟩ := (hOR l (List.ne_nil_of_mem hal) (hpair hrel)).1 (hviff.1 h)
        hno b hb hbA
      exact ⟨l, ⟨⟨⟨hal, hrel⟩, hlen.trans (hQ _)⟩, ⟨_, ⟨_, hS, rfl⟩,
        OracleProtocol.exec_hist_eq_reconstructHist step oracle (P l) _ ▸
          OracleProtocol.verifyTranscript_of_exec step oracle (P l) (hvfalse ▸ hv)⟩⟩⟩
    · rintro ⟨l, ⟨⟨⟨hal, hrel⟩, _⟩, ⟨_, ⟨w, _, rfl⟩, hvt⟩⟩⟩ haA
      obtain ⟨v, hv, hviff⟩ := hProt.decides (P l)
      have hvf := OracleProtocol.exec_verdict_unique step oracle (P l) hv
        (by rw [OracleProtocol.exec_of_verifyTranscript step oracle (P l) w false hvt])
      exact Bool.false_ne_true
        (hvf ▸ hviff.2 ((hOR l (List.ne_nil_of_mem hal) (hpair hrel)).2 ⟨a, hal, haA⟩))

/-- **Oracle communication packing collapse for `NP`-hard problems.** If an `NP`-hard problem `A`
has a polynomial-time OR-combining map `P` on `r`-equivalent instances into a problem `B` with an
oracle communication protocol whose cost `c n` on `t n`-tuples of length-`≤ n` instances satisfies
`2 ^ (c n + 1) ≤ (s n) ^ (t n)` for polynomially bounded `t, s`, then `coNP ⊆ NP/poly`
for every encoding. -/
theorem coNP_subset_NPPoly_of_oracleProtocol_packing (hA : NPHard enc A) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {P : List α → β}
    (hP : ComputableInPolyTime P (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {step : β × List (List Bool) → Bool ⊕ Bool} {oracle : List Bool → List Bool} {cost : β → ℕ}
    (hProt : IsOracleProtocol encB B step oracle cost)
    {t s c : ℕ → ℕ} (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hc : ∀ n, 2 ^ (c n + 1) ≤ (s n) ^ (t n))
    (hcost : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → cost (P l) ≤ c n)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  obtain ⟨red, hred, hSAT⟩ := hA encCNF SAT CookLevin.SAT_npComplete.1
  obtain ⟨q, hq⟩ := hred.polyBounded_length.exists_polynomial
  have hUNSAT : SATᶜ ∈ NPPoly encCNF :=
    compl_mem_NPPoly_of_oracleProtocol_packing (B := B) cnfDecoder (hr.comap hred)
      (hP.comp (ComputableInPolyTime.map hred))
      (fun l hl hrel => by
        simp only [Function.comp_apply, hOR (l.map red) (by simpa using hl) (by simpa using hrel),
          List.mem_map, exists_exists_and_eq_and, hSAT])
      hProt (t := fun n => t (q.eval n)) (s := fun n => s (q.eval n)) (c := fun n => c (q.eval n))
      (by fun_prop) (by fun_prop) (fun n => hc (q.eval n)) fun n l hlen hl hrel =>
        hcost (q.eval n) (l.map red) (by simpa using hlen)
          (fun _ hb => let ⟨a, ha, he⟩ := List.mem_map.mp hb
            he ▸ (hq a).trans (q.eval_mono (hl a ha).le))
          (by simpa using hrel)
  exact fun C hC => by simpa using (CookLevin.SAT_npComplete.2 encC Cᶜ hC).compl.mem_NPPoly hUNSAT

/-- Polynomial-hierarchy collapse `PH = Σ₃` from bounded-communication oracle packing. -/
theorem PH_eq_SigmaP_three_of_oracleProtocol_packing (hA : NPHard enc A) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {P : List α → β}
    (hP : ComputableInPolyTime P (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {step : β × List (List Bool) → Bool ⊕ Bool} {oracle : List Bool → List Bool} {cost : β → ℕ}
    (hProt : IsOracleProtocol encB B step oracle cost)
    {t s c : ℕ → ℕ} (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hc : ∀ n, 2 ^ (c n + 1) ≤ (s n) ^ (t n))
    (hcost : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → cost (P l) ≤ c n)
    {γ : Type} (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (coNP_subset_NPPoly_of_oracleProtocol_packing hA hr hP hOR hProt ht hs hc hcost)

/-! ### Cross-compositions and OR-distillations with polynomial-cost oracle protocols -/

private def dedup [DecidableEq α] (l : List α) : List α :=
  l.eraseDupsBy fun a b => decide (a = b)

private theorem log_length_dedup_le [DecidableEq α] {l : List α} {n : ℕ}
    (hl : ∀ a ∈ l, (enc a).length ≤ n) : Nat.log 2 (dedup l).length ≤ n := by
  have hlt : (dedup l).length < 2 ^ (n + 1) := by
    have := (card_le_card (t := Cslib.BitString.shortWords n) fun w hw => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
      exact Cslib.BitString.mem_shortWords.2 (hl a (List.mem_eraseDupsBy_eq.1 ha))).trans_lt
      (Cslib.BitString.card_shortWords_lt n)
    rwa [List.toFinset_card_of_nodup ((List.nodup_eraseDupsBy_eq _).map enc.injective),
      List.length_map] at this
  exact (Nat.eq_zero_or_pos _).elim (fun h0 => by simp [h0]) fun hpos =>
    Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow hpos.ne' hlt)

/-- **Cross-composition with a polynomial-cost oracle protocol collapses `coNP ⊆ NP/poly`.**
Extends cross-composition kernelization lower bounds from polynomial compressions to multi-round
oracle communication protocols of cost polynomial in the parameter. -/
theorem coNP_subset_NPPoly_of_orCrossComposes_oracleProtocol {κ : β → ℕ}
    (hA : NPHard enc A) (hAB : ORCrossComposes enc A encB κ B)
    (hB : HasPolyOracleProtocol encB κ B) {γ : Type} (encC : γ ↪ List Bool) :
    coNP encC ⊆ NPPoly encC := by
  classical
  obtain ⟨r, C, g, hr, hg, hC⟩ := hAB
  obtain ⟨h, hh, step, oracle, cost, hProt, hcostB⟩ := hB
  obtain ⟨cg, dg, hcg⟩ := polynomiallyBounded_iff_le.1 hg
  obtain ⟨ch, dh, hch⟩ := polynomiallyBounded_iff_le.1 hh
  have hne {l : List α} (hl : l ≠ []) : dedup l ≠ [] :=
    let ⟨_, ha⟩ := List.exists_mem_of_ne_nil l hl
    List.ne_nil_of_mem (List.mem_eraseDupsBy_eq.2 ha)
  have hrel' {l : List α} (h : ∀ u ∈ l, ∀ v ∈ l, r (u, v) = true) :
      ∀ u ∈ dedup l, ∀ v ∈ dedup l, r (u, v) = true :=
    fun u hu v hv => h u (List.mem_eraseDupsBy_eq.1 hu) v (List.mem_eraseDupsBy_eq.1 hv)
  refine coNP_subset_NPPoly_of_oracleProtocol_packing hA hr (P := fun l => C (dedup l))
    (hC.polyTime.comp' (eraseDupsByWithInput id' (by polytime)))
    (fun l hl hrel => ?_) hProt
    (t := fun n => ch * (cg * (2 * n + 1) ^ dg + 1) ^ dh + 1) (s := fun _ => 2)
    (c := fun n => ch * (cg * (2 * n + 1) ^ dg + 1) ^ dh) (by fun_prop) (by fun_prop)
    (fun _ => le_rfl) (fun n l hlen hl hrel => ?_) encC
  · rw [hC.mem_iff _ (hne hl) (hrel' hrel)]
    simp only [dedup, List.mem_eraseDupsBy_eq]
  · have hlog := log_length_dedup_le (enc := enc) hl
    have hκ : κ (C (dedup l)) ≤ cg * (2 * n + 1) ^ dg := by
      refine (hC.parameter_le n _ (hne (List.ne_nil_of_length_pos (hlen ▸ Nat.succ_pos _)))
        (hrel' hrel) fun u hu => hl u (List.mem_eraseDupsBy_eq.1 hu)).trans ((hcg _).trans ?_)
      gcongr
      omega
    exact (hcostB (C (dedup l))).trans ((hch _).trans (by gcongr))

/-! ### Real-exponent packing threshold and general degree-`d` packing lower bounds -/

/-- **Real-exponent packing threshold.** For any integer degree `d ≥ 1`, any real exponent `e < d`,
constant `C`, and parameter-blowup constants `K, E`, there is a polynomially bounded positive
function `r : ℕ → ℕ` such that every natural number `m` satisfying
`m ≤ C * (K * r n * (n + 1) ^ E + 1) ^ e` is strictly less than `(r n) ^ d`. -/
theorem exists_poly_packing_threshold {d : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : e < d)
    (C : ℝ) (K E : ℕ) :
    ∃ r : ℕ → ℕ, PolynomiallyBounded r ∧ (∀ n, 1 ≤ r n) ∧
      ∀ n m : ℕ, (m : ℝ) ≤ C * ((K * r n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e → m < (r n) ^ d := by
  set e' : ℝ := max e 0
  have he' : e' < d := max_lt he (by positivity)
  set ε : ℝ := (d : ℝ) - e'
  have hε : 0 < ε := sub_pos.mpr he'
  set M : ℕ := ⌈1 / ε⌉₊
  have hMε : 1 ≤ (M : ℝ) * ε :=
    (one_div_mul_cancel hε.ne').symm.trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hε.le)
  let r : ℕ → ℕ := fun n => (⌈max C 1⌉₊ * ((K + 1) * (n + 1) ^ E) ^ d + 1) ^ M
  refine ⟨r, by fun_prop, fun n => Nat.one_le_pow M _ (Nat.succ_pos _), fun n m hm => ?_⟩
  set B : ℕ := (K + 1) * (n + 1) ^ E
  set X : ℕ := ⌈max C 1⌉₊ * B ^ d + 1
  have hB1 : (1 : ℝ) ≤ B := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos K) (Nat.one_le_pow E _ (Nat.succ_pos _))
  have hr_pos : 1 ≤ r n := Nat.one_le_pow M _ (Nat.succ_pos _)
  have harg : ((K * r n * (n + 1) ^ E + 1 : ℕ) : ℝ) ≤ (B : ℝ) * (r n : ℝ) := by
    have : 1 ≤ (n + 1) ^ E * r n := Nat.mul_pos (Nat.one_le_pow E _ (Nat.succ_pos _)) hr_pos
    exact_mod_cast (show K * r n * (n + 1) ^ E + 1 ≤ (K + 1) * (n + 1) ^ E * r n by nlinarith)
  have hX_le : (X : ℝ) ≤ (r n : ℝ) ^ ε := by
    rw [← Real.rpow_one (X : ℝ)]
    refine (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos _) hMε).trans_eq ?_
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast, ← Nat.cast_pow]
  have hC : C ≤ ⌈max C 1⌉₊ := (le_max_left C 1).trans (Nat.le_ceil _)
  have he1 : e ≤ e' := le_max_left e 0
  have he0 : 0 ≤ e' := le_max_right e 0
  have hbase : (1 : ℝ) ≤ ((K * r n * (n + 1) ^ E + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hlt : (⌈max C 1⌉₊ : ℝ) * (B : ℝ) ^ d < X := by
    simp only [X, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    linarith
  have hfinal : (m : ℝ) < ((r n ^ d : ℕ) : ℝ) := by
    calc (m : ℝ)
        ≤ C * ((K * r n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e := hm
      _ ≤ (⌈max C 1⌉₊ : ℝ) * ((K * r n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ e' := by gcongr
      _ ≤ (⌈max C 1⌉₊ : ℝ) * ((B : ℝ) * (r n : ℝ)) ^ e' := by gcongr
      _ = (⌈max C 1⌉₊ : ℝ) * (B : ℝ) ^ e' * (r n : ℝ) ^ e' := by
          rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      _ ≤ (⌈max C 1⌉₊ : ℝ) * (B : ℝ) ^ (d : ℝ) * (r n : ℝ) ^ e' := by gcongr
      _ < (X : ℝ) * (r n : ℝ) ^ e' := by
          rw [Real.rpow_natCast]
          gcongr
      _ ≤ (r n : ℝ) ^ ε * (r n : ℝ) ^ e' := by gcongr
      _ = ((r n ^ d : ℕ) : ℝ) := by
          rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_natCast, ← Nat.cast_pow]
  exact_mod_cast hfinal

private theorem exists_poly_exp_cost_lt {d : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : e < d)
    {h : ℕ → ℕ} {C : ℝ} (hbound : ∀ k, (h k : ℝ) ≤ C * ((k : ℝ) + 1) ^ e) (K E : ℕ) :
    ∃ r : ℕ → ℕ, PolynomiallyBounded r ∧ (∀ n, 1 ≤ r n) ∧
      ∀ n m k : ℕ, m ≤ h k → k ≤ K * r n * (n + 1) ^ E → m < (r n) ^ d := by
  have he'd : max e 0 < d := max_lt he (by positivity)
  obtain ⟨rn, hrn_poly, hrn_pos, hthresh⟩ :=
    exists_poly_packing_threshold hd he'd (max C 0) K E
  refine ⟨rn, hrn_poly, hrn_pos, fun n m k hm hk => hthresh n m ?_⟩
  have hC : C ≤ max C 0 := le_max_left _ _
  have he' : e ≤ max e 0 := le_max_left _ _
  have he0 : 0 ≤ max e 0 := le_max_right _ _
  have hk0 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk1 : (k : ℝ) + 1 ≤ ((K * rn n * (n + 1) ^ E + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hk 1
  calc (m : ℝ) ≤ C * ((k : ℝ) + 1) ^ e := (Nat.cast_le.mpr hm).trans (hbound k)
    _ ≤ max C 0 * ((k : ℝ) + 1) ^ max e 0 := by gcongr
    _ ≤ max C 0 * ((K * rn n * (n + 1) ^ E + 1 : ℕ) : ℝ) ^ max e 0 := by gcongr

/-- **Degree-`d` OR-packing lower bound for sub-degree oracle communication protocols**
([DellVanMelkebeek2014]).
If an `NP`-hard problem `A` has a polynomial-time OR-combining map `P` on `r`-equivalent
instances such that any list of `s ^ d` (`s ≥ 1`) pairwise `r`-related instances of length `≤ n`
maps to a `B`-instance with parameter at most `K * s * (n + 1) ^ E`, then for every real `e < d`,
any `O(k ^ e)`-bit oracle communication protocol for `(B, κ)` collapses `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_packing {κ : β → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {e : ℝ} (he : e < d) (hA : NPHard enc A) {r : α × α → Bool} (hr : IsPolyEquivalence enc r)
    {P : List α → β} (hP : ComputableInPolyTime P (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {K E : ℕ}
    (hparam : ∀ n s (l : List α), 1 ≤ s → l.length = s ^ d →
      (∀ a ∈ l, (enc a).length ≤ n) → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      κ (P l) ≤ K * s * (n + 1) ^ E)
    (hB : HasExpOracleProtocol encB κ B e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  obtain ⟨h, C, ⟨step, oracle, cost, hProt, hcostB⟩, hbound⟩ := hB
  obtain ⟨rn, hrn_poly, hrn_pos, hlt⟩ := exists_poly_exp_cost_lt hd he hbound K E
  let t : ℕ → ℕ := fun n => (rn n) ^ d
  have ht_pos (n : ℕ) : 1 ≤ t n := Nat.one_le_pow d _ (hrn_pos n)
  refine coNP_subset_NPPoly_of_oracleProtocol_packing hA hr hP hOR hProt
    (t := t) (s := fun _ => 2) (c := fun n => t n - 1) (by fun_prop) (by fun_prop)
    (fun n => by simp [Nat.sub_add_cancel (ht_pos n)])
    (fun n l hlen hl hrel => Nat.le_pred_of_lt
      (hlt n _ _ (hcostB (P l)) (hparam n (rn n) l (hrn_pos n) hlen hl hrel))) encC

/-- **Degree-`d` OR-packing lower bound for sub-degree compressions.**
Same packing interface as `coNP_subset_NPPoly_of_expOracleProtocol_packing`, for `HasExpCompression`
(without requiring `κ` to be globally polynomially bounded in `|encB b|`, only along `P`). -/
theorem coNP_subset_NPPoly_of_expCompression_packing {κ : β → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {e : ℝ} (he : e < d) (hA : NPHard enc A) {r : α × α → Bool} (hr : IsPolyEquivalence enc r)
    {P : List α → β} (hP : ComputableInPolyTime P (encList enc) encB)
    (hκPoly : PolyBounded (fun l : List α => (encList enc l).length) (fun l => κ (P l)))
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (P l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {K E : ℕ}
    (hparam : ∀ n s (l : List α), 1 ≤ s → l.length = s ^ d →
      (∀ a ∈ l, (enc a).length ≤ n) → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      κ (P l) ≤ K * s * (n + 1) ^ E)
    (hB : HasExpCompression encB κ B e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  obtain ⟨Z, comp, h, C, hcomp, hbound⟩ := hB
  obtain ⟨rn, hrn_poly, hrn_pos, hlt⟩ := exists_poly_exp_cost_lt hd he hbound K E
  refine coNP_subset_NPPoly_of_orCompression (B := Z) hA hr
    (hcomp.computableInPolyTime_comp hP hκPoly)
    (fun l hl hrel => (hcomp.mem_iff (P l)).trans (hOR l hl hrel))
    (t := fun n => (rn n) ^ d) (by fun_prop)
    (fun n l hlen hl hrel => by
      simpa only [encBits_apply] using
        hlt n _ _ (hcomp.length_le (P l)) (hparam n (rn n) l (hrn_pos n) hlen hl hrel)) encC

end Collapse

end Cslib.Complexity
