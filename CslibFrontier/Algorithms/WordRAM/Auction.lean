/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Assignment.Auction
public import CslibFrontier.Algorithms.WordRAM.Auction.Instance
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Algorithms.WordRAM.Auction.Solve
import CslibFrontier.Algorithms.WordRAM.Auction.SumCost
import CslibFrontier.Algorithms.WordRAM.Auction.Workspace
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Bertsekas's auction algorithm on the word RAM

This module re-exports the public problem instances from `Auction.Instance` and exposes the uniform
standard-basis Word-RAM running-time theorems for Bertsekas's Gauss–Seidel `ε`-auction algorithm
(`Cslib.Algorithms.Lean.Assignment.auction` and `Cslib.Algorithms.Lean.Assignment.scaledAuction`).
The `Memory.Prog` implementation and proof are organized into focused submodules under
`CslibFrontier.Algorithms.WordRAM.Auction`:

* `Auction.Instance`: public `Instance` and `EpsInstance` definitions, encodings, and fit bounds.
* `Auction.Workspace`: workspace record `AuctionWS`, `AuctionMem`, `ValidWS`, and shared
  reduced-cost readout lemma `AuctionMem.redCost_read`.
* `Auction.ScanFill`: input magnitude scan `scanMaxProg` and shifted-scaled cost fill `fillCProg`.
* `Auction.RowScan`: `O(n)` row scans `findBestProg` and `findSecondProg`.
* `Auction.BidStep`: single Gauss–Seidel bid step `bidStepProg` (`≤ 4 n + 6` memory ops).
* `Auction.Loop`: workspace array initialization and bounded-while core `auctionCoreProg`.
* `Auction.Scatter`: scattering `owner` to length-prefixed output memory (`scatterProg`).
* `Auction.SumCost`: unscaling and summing the optimal cost (`sumScaledCostProg`).
* `Auction.Solve`: end-to-end clients `epsMainProg` and `scaledSolveProg`.

## Main definitions

* `Cslib.Algorithms.WordRAM.Auction.Instance`,
  `Cslib.Algorithms.WordRAM.Auction.EpsInstance`: problem instances for the exact `(n + 1)`-scaled
  integer auction and unscaled `ε`-auction, with their encodings, `maxMag`, `rowSpread`,
  `wordBound`, and outputs (`assignment`, `minCost`, `encodedMinCost`).

## Main results

* `Cslib.Algorithms.WordRAM.Auction.exists_epsAuction_program`: uniform deterministic width-blind
  `Program .standard r` (`¬ prog.ReadsWidth`, `prog.IsRandFree`) computing `EpsInstance.assignment`
  in `K * (inst.n ^ 2 * (C / inst.eps + 1) + 1)` instructions (`ExecutesList` and
  `Program.ComputesListInTime`; `n * eps`-optimal by `sum_auctionPerm_le`).
* `Cslib.Algorithms.WordRAM.Auction.exists_scaledAuction_program`: uniform deterministic width-blind
  `Program .standard r` (`¬ prog.ReadsWidth`, `prog.IsRandFree`) computing `Instance.assignment` in
  `K * (inst.n ^ 3 * C + inst.n ^ 2 + 1)` instructions (`ExecutesList` and
  `Program.ComputesListInTime`; optimal by `sum_scaledAuctionPerm_le`).
* `Cslib.Algorithms.WordRAM.Auction.exists_scaledMinCost_program`: uniform deterministic width-blind
  `Program .standard r` (`¬ prog.ReadsWidth`, `prog.IsRandFree`) computing
  `Instance.encodedMinCost` in `K * (inst.n ^ 3 * C + inst.n ^ 2 + 1)` instructions (`Executes` and
  `Program.ComputesInTime`).

## References

* [Bertsekas1979]
* [Bertsekas1988]
* [Bertsekas1998]
-/

namespace Cslib.Algorithms.WordRAM.Auction

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private def scaledMainProg (n : ℕ) : Memory.Prog ℕ := do
  let ws ← scaledSolveProg n
  pure ws.outBase

private theorem scaledMainProg_realizes :
    Realizes .exact scaledMainProg wordWords wordWords ScaledSolveSafe (fun _ _ => 0) := by
  unfold scaledMainProg
  realize [scaledSolveProg_realizes]
  exact h

private def scaledMinCostMainProg (n : ℕ) : Memory.Prog ℕ := do
  let ws ← scaledSolveProg n
  sumScaledCostProg ws

private abbrev ScaledMinCostSafe (w n : ℕ) (s₀ : Memory.State) : Prop :=
  let ws := (Memory.spec 0).clientResult s₀ (scaledSolveProg n)
  let s' := (Memory.spec 0).clientState s₀ (scaledSolveProg n)
  ScaledSolveSafe w n s₀ ∧ SumScaledCostSafe w ws s'

private theorem scaledMinCostMainProg_realizes :
    Realizes .exact scaledMinCostMainProg wordWords wordWords ScaledMinCostSafe (fun _ _ => 0) := by
  unfold scaledMinCostMainProg
  realize [scaledSolveProg_realizes, sumScaledCostProg_realizes]
  exacts [h.1, h.2]

private theorem eps_poly_bound (n C eps : ℕ) (hε : 0 < eps) :
    (n * (C + eps) / eps + 1) * (4 * n + 6) + 3 * (n * n) + 5 * n + 3 + 1 ≤
      42 * (n ^ 2 * (C / eps + 1) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hq : 1 ≤ C / eps + 1 := Nat.succ_pos _
  have hC : C + eps ≤ 2 * (C / eps + 1) * eps := by
    have := Nat.lt_div_mul_add (a := C) hε
    nlinarith
  have hdiv : n * (C + eps) / eps ≤ 2 * n * (C / eps + 1) :=
    Nat.div_le_of_le_mul (by nlinarith [Nat.mul_le_mul_left n hC])
  calc _ ≤ (2 * n * (C / eps + 1) + 1) * (4 * n + 6) + 3 * (n * n) + 5 * n + 3 + 1 := by gcongr
    _ ≤ _ := by
      nlinarith [Nat.mul_le_mul_left (n * n) hq, Nat.mul_le_mul_left (n * (C / eps + 1)) hn,
        Nat.mul_le_mul_left n hq]

private theorem scaled_poly_bound (n C : ℕ) :
    (n * ((n + 1) * C + 1) + 1) * (4 * n + 6) + 3 * (n * n) + 7 * n + 3 + 1 ≤
      34 * (n ^ 3 * C + n ^ 2 + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h : n * ((n + 1) * C + 1) + 1 ≤ 2 * n ^ 2 * C + 2 * n := by
    nlinarith [Nat.mul_le_mul_left (n * C) hn]
  calc _ ≤ (2 * n ^ 2 * C + 2 * n) * (4 * n + 6) + 3 * (n * n) + 7 * n + 3 + 1 := by gcongr
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (n ^ 2 * C) hn, Nat.mul_le_mul_left n hn]

private theorem init_words_spec {w : ℕ} (inst : Instance) (hw : Fits w inst.wordBound) :
    InputFits w inst.encode ∧
      Fits w (inst.encode.length + 1) ∧
      (∀ j : Fin 1, inst.encode.getD j.val 0 = wordWords inst.n j) ∧
      1 ≤ inst.encode.length := by
  refine ⟨inst.inputFits_encode hw,
    hw.of_le (by rw [inst.encode_length]; unfold Instance.wordBound; omega),
    ?_, by rw [inst.encode_length]; omega⟩
  rintro ⟨_ | _, hj⟩ <;> first | rfl | omega

private theorem exists_standard_basis_run {α : Type} {k : ℕ}
    {enc : α ↪ Fin k → ℕ} {p : α → Memory.Prog ℕ} {Safe : ℕ → α → Memory.State → Prop}
    (hreal : Realizes .exact p enc wordWords Safe (fun _ _ => 0)) :
    ∃ r C₁ pc : ℕ, ∃ prog : Program .standard r,
      ¬ prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {w : ℕ} (d : α) (words : List ℕ) (K₀ T : ℕ), 1 ≤ T →
        (∀ j : Fin k, words.getD j.val 0 = enc d j) →
        k ≤ words.length → Fits w (words.length + 1) → InputFits w words →
        Safe w d (.init words) →
        (Memory.spec w).ValidHistory (.init words)
          ((Memory.spec w).clientHistory (.init words) (p d)) →
        memoryCost (p d) (.init words) + 1 ≤ K₀ * T →
        ∃ y m, Runs w prog (.init words) ⟨pc, y⟩ m ∧
          step w prog ⟨pc, y⟩ = .halt ((Memory.spec 0).clientResult (.init words) (p d)) ∧
          y.mem = ((Memory.spec 0).clientState (.init words) (p d)).mem ∧
          m + 1 ≤ (K₀ * C₁ + 1) * T := by
  obtain ⟨r, C₁, pc, prog₀, hnw₀, _, _, he⟩ :=
    hreal.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, C₁, pc, stripRand prog₀, not_readsWidth_stripRand hnw₀,
    isRandFree_stripRand prog₀, fun {w} d words K₀ T hT hlayout hk hfit_len hin hsafe hv hmc => ?_⟩
  obtain ⟨y, m, hruns₀, hhalt₀, hmem, _, hsteps⟩ :=
    he w d words hlayout hk hfit_len hin hsafe hv
  rw [clientState_width w] at hmem
  simp only [clientResult_width w, wordWords] at hhalt₀
  refine ⟨y, m, runs_stripRand hruns₀, step_stripRand_of_halt hhalt₀,
    congrArg Memory.State.mem hmem, ?_⟩
  have hmul : C₁ * (memoryCost (p d) (.init words) + 0 + 1) ≤ C₁ * (K₀ * T) :=
    Nat.mul_le_mul_left C₁ (by omega)
  have hring : C₁ * (K₀ * T) + T = (K₀ * C₁ + 1) * T := by ring
  linarith only [hsteps, hmul, hT, hring]

public section

/-- **`O(n² (C / ε + 1))` Word-RAM `ε`-auction (`ExecutesList` and `Program.ComputesListInTime`).**
There is a uniform deterministic width-blind standard-basis program (`Program .standard r`,
`¬ prog.ReadsWidth`, `prog.IsRandFree`) that, on `inst.encode` for any `inst : EpsInstance` with
`0 < inst.eps`, row cost ranges bounded by `C`, and `Fits w inst.wordBound`
(`w = O(log n + log M + log ε)`), halts within `K * (inst.n ^ 2 * (C / inst.eps + 1) + 1)`
instructions returning `inst.assignment` (`n * eps`-optimal by `sum_auctionPerm_le` and
`ε`-complementary-slack by `isEpsCompSlack_auctionPerm`; [Bertsekas1988], §1). -/
theorem exists_epsAuction_program :
    ∃ r K : ℕ, 0 < K ∧ ∃ prog : Program .standard r,
      ¬ prog.ReadsWidth ∧ prog.IsRandFree ∧
      (∀ {w C : ℕ} (inst : EpsInstance),
        0 < inst.eps →
        (∀ i j k : Fin inst.n, inst.cost (i, k) - inst.cost (i, j) ≤ (C : ℤ)) →
        Fits w inst.wordBound →
        ∃ steps, ExecutesList w prog (.init inst.encode) inst.assignment steps ∧
          steps ≤ K * (inst.n ^ 2 * (C / inst.eps + 1) + 1)) ∧
      prog.ComputesListInTime (fun _ inst => inst.encode)
        (fun inst _ => K * (inst.n ^ 2 * (inst.rowSpread / inst.eps + 1) + 1))
        (fun inst w => 0 < inst.eps ∧ Fits w inst.wordBound) EpsInstance.assignment := by
  obtain ⟨r, C₁, pc, prog, hnw, hrf, hrun⟩ := exists_standard_basis_run epsMainProg_realizes
  have hmain {w C : ℕ} (inst : EpsInstance) (hε : 0 < inst.eps)
      (hC : ∀ i j k : Fin inst.n, inst.cost (i, k) - inst.cost (i, j) ≤ (C : ℤ))
      (hw : Fits w inst.wordBound) :
      ∃ steps, ExecutesList w prog (.init inst.encode) inst.assignment steps ∧
        steps ≤ (42 * C₁ + 1) * (inst.n ^ 2 * (C / inst.eps + 1) + 1) := by
    have hfit_len : Fits w (inst.encode.length + 1) :=
      hw.of_le (by rw [inst.encode_length]; unfold EpsInstance.wordBound; omega)
    have hlayout : ∀ j : Fin 2, inst.encode.getD j.val 0 = pairWords (inst.n, inst.eps) j := by
      rintro ⟨_ | _ | _, hj⟩ <;> first | rfl | omega
    have hk : 2 ≤ inst.encode.length := by rw [inst.encode_length]; omega
    obtain ⟨hsafe, hv, hmc, hout, hfit_out⟩ := epsMainProg_spec inst hε hC hw
    have hp := eps_poly_bound inst.n C inst.eps hε
    obtain ⟨y, m, hruns, hhalt, hmem, hsteps⟩ := hrun (inst.n, inst.eps) inst.encode 42
      (inst.n ^ 2 * (C / inst.eps + 1) + 1) (Nat.succ_pos _) hlayout hk hfit_len
      (inst.inputFits_encode hw) hsafe hv (by omega)
    exact ⟨m + 1, ⟨⟨pc, y⟩, m, _, hruns, hhalt, hmem ▸ hout, hfit_out, rfl⟩, hsteps⟩
  exact ⟨r, 42 * C₁ + 1, Nat.succ_pos _, prog, hnw, hrf, @hmain, fun inst w ⟨hε, hw⟩ _ =>
    hmain inst hε inst.toInstance.sub_le_rowSpread hw⟩

/-- **`O(n³ C + n²)` Word-RAM exact `(n + 1)`-scaled integer assignment (`ExecutesList` and
`Program.ComputesListInTime`).** There is a uniform deterministic width-blind standard-basis
program (`Program .standard r`, `¬ prog.ReadsWidth`, `prog.IsRandFree`) that, on `inst.encode` for
any `inst : Instance` with row cost ranges bounded by `C` and `Fits w inst.wordBound`
(`w = O(log n + log M)`), halts within `K * (inst.n ^ 3 * C + inst.n ^ 2 + 1)` instructions
returning the exact optimal assignment `inst.assignment` (`sum_scaledAuctionPerm_le`;
[Bertsekas1988], §3). -/
theorem exists_scaledAuction_program :
    ∃ r K : ℕ, 0 < K ∧ ∃ prog : Program .standard r,
      ¬ prog.ReadsWidth ∧ prog.IsRandFree ∧
      (∀ {w C : ℕ} (inst : Instance),
        (∀ i j k : Fin inst.n, inst.cost (i, k) - inst.cost (i, j) ≤ (C : ℤ)) →
        Fits w inst.wordBound →
        ∃ steps, ExecutesList w prog (.init inst.encode) inst.assignment steps ∧
          steps ≤ K * (inst.n ^ 3 * C + inst.n ^ 2 + 1)) ∧
      prog.ComputesListInTime (fun _ inst => inst.encode)
        (fun inst _ => K * (inst.n ^ 3 * inst.rowSpread + inst.n ^ 2 + 1))
        (fun inst w => Fits w inst.wordBound) Instance.assignment := by
  obtain ⟨r, C₁, pc, prog, hnw, hrf, hrun⟩ := exists_standard_basis_run scaledMainProg_realizes
  have hmain {w C : ℕ} (inst : Instance)
      (hC : ∀ i j k : Fin inst.n, inst.cost (i, k) - inst.cost (i, j) ≤ (C : ℤ))
      (hw : Fits w inst.wordBound) :
      ∃ steps, ExecutesList w prog (.init inst.encode) inst.assignment steps ∧
        steps ≤ (34 * C₁ + 1) * (inst.n ^ 3 * C + inst.n ^ 2 + 1) := by
    obtain ⟨hin, hfit_len, hlayout, hk⟩ := init_words_spec inst hw
    obtain ⟨hsafe, hv_s, hmc_s, _, hws_n, _, _, _, _, hout_s, hfit_ws⟩ :=
      scaledSolveProg_spec inst hC hw
    have hp := scaled_poly_bound inst.n C
    have hmc : memoryCost (scaledMainProg inst.n) (.init inst.encode) + 1 ≤
        34 * (inst.n ^ 3 * C + inst.n ^ 2 + 1) := by
      rw [scaledMainProg, memoryCost_bind', memoryCost_pure, Nat.add_zero]; omega
    obtain ⟨y, m, hruns, hhalt, hmem, hsteps⟩ := hrun inst.n inst.encode 34
      (inst.n ^ 3 * C + inst.n ^ 2 + 1) (Nat.succ_pos _) hlayout hk hfit_len hin hsafe
      (validHistory_bind_step hv_s (validHistory_pure w _ _)) hmc
    rw [scaledMainProg, clientState_bind, clientState_pure] at hmem
    rw [scaledMainProg, clientResult_bind, clientResult_pure] at hhalt
    refine ⟨m + 1, ⟨⟨pc, y⟩, m, _, hruns, hhalt, hmem ▸ hout_s, ?_, rfl⟩, hsteps⟩
    rw [inst.length_assignment]
    exact (hws_n ▸ hfit_ws).of_le (Nat.le_succ _)
  exact ⟨r, 34 * C₁ + 1, Nat.succ_pos _, prog, hnw, hrf, @hmain, fun inst w hw _ =>
    hmain inst inst.sub_le_rowSpread hw⟩

/-- **`O(n³ C + n²)` Word-RAM exact `(n + 1)`-scaled integer minimum assignment cost (`Executes`
and `Program.ComputesInTime`).** There is a uniform deterministic width-blind standard-basis
program (`Program .standard r`, `¬ prog.ReadsWidth`, `prog.IsRandFree`) that, on `inst.encode` for
any `inst : Instance` with row cost ranges bounded by `C` and `Fits w inst.wordBound`
(`w = O(log n + log M)`), halts within `K * (inst.n ^ 3 * C + inst.n ^ 2 + 1)` instructions
returning `inst.encodedMinCost` (`Signed.encode inst.minCost`; [Bertsekas1988], §3). -/
theorem exists_scaledMinCost_program :
    ∃ r K : ℕ, 0 < K ∧ ∃ prog : Program .standard r,
      ¬ prog.ReadsWidth ∧ prog.IsRandFree ∧
      (∀ {w C : ℕ} (inst : Instance),
        (∀ i j k : Fin inst.n, inst.cost (i, k) - inst.cost (i, j) ≤ (C : ℤ)) →
        Fits w inst.wordBound →
        ∃ steps, Executes w prog (.init inst.encode) inst.encodedMinCost steps ∧
          steps ≤ K * (inst.n ^ 3 * C + inst.n ^ 2 + 1)) ∧
      prog.ComputesInTime (fun _ inst => inst.encode)
        (fun inst _ => K * (inst.n ^ 3 * inst.rowSpread + inst.n ^ 2 + 1))
        (fun inst w => Fits w inst.wordBound) Instance.encodedMinCost := by
  obtain ⟨r, C₁, pc, prog, hnw, hrf, hrun⟩ :=
    exists_standard_basis_run scaledMinCostMainProg_realizes
  have hmain {w C : ℕ} (inst : Instance)
      (hC : ∀ i j k : Fin inst.n, inst.cost (i, k) - inst.cost (i, j) ≤ (C : ℤ))
      (hw : Fits w inst.wordBound) :
      ∃ steps, Executes w prog (.init inst.encode) inst.encodedMinCost steps ∧
        steps ≤ (34 * C₁ + 1) * (inst.n ^ 3 * C + inst.n ^ 2 + 1) := by
    obtain ⟨hin, hfit_len, hlayout, hk⟩ := init_words_spec inst hw
    obtain ⟨hsafe_s, hv_s, hmc_s, hws_s, hws_n, hws_sc, hM_le, hM_ge, hC_s, hout_s, hfit_ws⟩ :=
      scaledSolveProg_spec inst hC hw
    obtain ⟨hsafe_sum, hv_sum, hmc_sum, hres_sum⟩ :=
      sumScaledCostProg_spec inst _ _ hws_s hws_n hws_sc hM_le hM_ge hC_s hout_s hw hfit_ws
    have hp := scaled_poly_bound inst.n C
    have hmc : memoryCost (scaledMinCostMainProg inst.n) (.init inst.encode) + 1 ≤
        34 * (inst.n ^ 3 * C + inst.n ^ 2 + 1) := by
      rw [scaledMinCostMainProg, memoryCost_bind']; omega
    obtain ⟨y, m, hruns, hhalt, _, hsteps⟩ := hrun inst.n inst.encode 34
      (inst.n ^ 3 * C + inst.n ^ 2 + 1) (Nat.succ_pos _) hlayout hk hfit_len hin
      ⟨hsafe_s, hsafe_sum⟩ (validHistory_bind_step hv_s hv_sum) hmc
    rw [scaledMinCostMainProg, clientResult_bind, hres_sum] at hhalt
    exact ⟨m + 1, ⟨⟨pc, y⟩, m, hruns, hhalt, rfl⟩, hsteps⟩
  exact ⟨r, 34 * C₁ + 1, Nat.succ_pos _, prog, hnw, hrf, @hmain, fun inst w hw _ =>
    hmain inst inst.sub_le_rowSpread hw⟩

end

end Cslib.Algorithms.WordRAM.Auction
