/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.DriverCorrect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigOLe
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.BlockPebbling.Stream
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SpaceInTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Log2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-pebbling time-to-space simulation for multi-bit transducers

This module extends the Hopcroft–Paul–Valiant [HopcroftPaulValiant1977] descending-DAG pebbling
simulation from Boolean language recognition to **general multi-bit deterministic multi-tape Turing
machine computations (transducers)** `f : α → β` with arbitrary injective input and output encodings
`encIn : α ↪ List Bool`, `encOut : β ↪ List Bool`, arbitrary per-input clocks `t : α → ℕ` (requiring
neither `(encIn a).length ≤ t a` nor time-constructibility), and arbitrary block-schedule parameters
`P : OuterSearch.Parameters`.

The machine constructions live in two focused submodules under
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.BlockPebbling`:
* `BitProbe`: amortized `O(|w| + T)` LSB-first binary borrow-decrement output-bit probe machine
  `Turing.MultiTapeTM.BlockPebbling.bitProbeTM`.
* `Stream`: virtual-input streaming `QueryMachine` driver
  `Turing.MultiTapeTM.BlockPebbling.streamDriver` and its linear-space and operational specs.

## Scope

* For Boolean decision problems (`DTIME` / `DSPACE`), `Cslib.Complexity.DTIME_subset_DSPACE_sqrt`
  (in `CslibFrontier/Computability/Complexity/Classes/TimeSpace/Williams.lean`) and
  `Cslib.Complexity.DTIME_subset_DSPACE_sqrt_max`,
  `Cslib.Complexity.DTIME_subset_DSPACE_sqrt_of_eventually_le`, and
  `Cslib.Complexity.DTIME_ssubset_DSPACE_of_sqrt` (in
  `CslibFrontier/Computability/Complexity/Classes/TimeSpace/WilliamsSeparation.lean`) prove strictly
  stronger `O(√(t log₂ t))` language inclusions and separations via packed Tree Evaluation
  ([Williams2025]), while `Cslib.Complexity.DTIME_subset_DSPACE_div_log_via_pebbling` (in
  `CslibFrontier/Computability/Complexity/Classes/Space/HopcroftPaulValiant.lean`) establishes the
  pure-pebbling `DTIME ⊆ DSPACE` decision inclusion under `∀ n, n ≤ t n`.
* By contrast, for **multi-bit transducers** `f : α → β` (streaming arbitrarily long outputs up
  to `t a` onto the uncharged write-only output tape), the fixed-`hpvParameters`
  Hopcroft-Paul-Valiant div-log corollaries (`ComputableInTimeAndSpace.exists_space_div_log`,
  `ComputableInTimeAndSpaceOfLength.exists_space_div_log`, `ComputableInO.exists_space_div_log`,
  and output-charged `ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le`) give the
  workspace bound `c * (M / (Nat.log2 M + 1) + 1)` for a constant `c`, where
  `M = max (encIn a).length (t a)` (respectively `max n (t n)` or
  `max (encIn a).length (T a)`). This bound is `o(M)` as `M → ∞` (hence `o(t a)` as `t a → ∞`
  whenever `(encIn a).length ≤ O(t a)`), and `computableInSpace_div_log_of_length_le` additionally
  charges output length under the pointwise `≼` hypothesis `hlen` (meaning
  `(encOut (f a)).length ≤ c₀ * (M / (Nat.log2 M + 1) + 1)` for a constant `c₀`).
* The two generic results in this module are ingredients for those corollaries rather than
  div-log bounds themselves: `ComputableInTimeAndSpace.exists_space_of_evaluator` is a generic
  bridge giving workspace `c * S a` under supplied log-floor and evaluator driver-space premises
  (with no sublinearity premise on `S`), and
  `ComputableInTimeAndSpace.exists_space_blockPebbling` instantiates the HPV evaluator for an
  arbitrary block schedule `P : OuterSearch.Parameters`, yielding the schedule envelope
  `c * blockPebblingSpace P (encIn a).length (32 * max (encIn a).length (t a) + 32)` (which can
  be quadratic in the horizon when `P.blockWidth g = 1` and `P.horizon g = g`).

## Main definitions

* `Turing.MultiTapeTM.blockPebblingGuessSpace`: per-guess `b`-block configuration-graph pebbling and
  compressed `b`-window space functional.
* `Turing.MultiTapeTM.blockPebblingSpace`: worst-case `b`-block pebbling space envelope across time
  guesses up to horizon `H`.

## Main results

* `Turing.MultiTapeTM.blockPebblingSpace_dyadic_le`: under any dyadic Hopcroft–Paul–Valiant
  schedule (`b(g) = 2 ^ (2 * g.size / 3)`, `q(g) = g ⌈/⌉ b(g)`), `blockPebblingSpace` is bounded
  by `512 * (H / (Nat.log2 H + 1)) + 512` whenever `N ≤ H`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_of_evaluator`: evaluator-generic
  multi-bit transducer simulation on `MultiTapeTM` giving workspace `c * S a` for any
  `ScheduleSearch.Evaluator` family satisfying the supplied log-floor and driver-space premises
  (with no sublinearity premise on `S`).
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_blockPebbling`: general multi-bit
  transducer simulation on `MultiTapeTM` within
  `c * blockPebblingSpace P (encIn a).length (32 * max (encIn a).length (t a) + 32)` work-tape
  space for any `P : OuterSearch.Parameters` (the schedule envelope depends on `P` and can be
  quadratic when block width is `1` and horizon equals the guess).
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_div_log`: fixed-`hpvParameters`
  Hopcroft-Paul-Valiant transducer simulation on `MultiTapeTM` in
  `c * (M / (Nat.log2 M + 1) + 1)` work-tape space (`M = max (encIn a).length (t a)`), which is
  `o(M)` as `M → ∞` and strictly beats `ComputableInTimeAndSpace.exists_space_linear` as
  `t a → ∞` whenever `(encIn a).length ≤ O(t a)`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength.exists_space_div_log`: length-indexed
  counterpart producing a length-indexed halting clock and
  `c * (max n (t n) / (Nat.log2 (max n (t n)) + 1) + 1)` work-tape space.
* `Turing.MultiTapeTM.ComputableInO.exists_space_div_log`: uncharged asymptotic workspace
  `c * (M / (Nat.log2 M + 1) + 1)` (`M = max (encIn a).length (T a)`) for arbitrary multi-bit
  transducers.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le`: charged
  `ComputableInSpaceWithOutput` certificate under the pointwise `≼` hypothesis `hlen` (i.e.,
  `(encOut (f a)).length ≤ c₀ * (M / (Nat.log2 M + 1) + 1)` for a constant `c₀`, where
  `M = max (encIn a).length (t a)`).

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On time versus space*][HopcroftPaulValiant1977].
* [R. R. Williams, *Simulating Time With Square-Root Space*][Williams2025].
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Complexity

/-! ### 1. `b`-block configuration-graph pebbling space functional and dyadic HPV bounds -/

/-- Per-guess `b`-block configuration-graph pebbling space functional for block schedule
`P : MultiTapePTM.BlockComputation.OuterSearch.Parameters`, input length `N`, and time guess `g`:
combines the `(q + 1) ^ 2` Savitch pebbling-walk stack, the `O((q / log₂ q) * (b + log₂ q))`
Hopcroft–Paul–Valiant table of active `b`-cell block boundary views, and `b + log₂ N + 1` local
interval-replay cells, where `b = P.blockWidth g` and `q = P.horizon g`. -/
@[expose] def blockPebblingGuessSpace
    (P : MultiTapePTM.BlockComputation.OuterSearch.Parameters) (N g : ℕ) : ℕ :=
  let b := P.blockWidth g
  let q := P.horizon g
  (q + 1) ^ 2 +
    ((q + 1) / (Nat.log2 (q + 1) + 1) + 1) * (b + Nat.log2 (q + 1) + 1) +
    b + Nat.log2 N + 1

/-- Worst-case `b`-block configuration-graph pebbling space envelope across all increasing time
guesses `g ≤ H` at input length `N`, plus `Nat.log2 H + 1` bits for the binary guess counter. -/
@[expose] def blockPebblingSpace
    (P : MultiTapePTM.BlockComputation.OuterSearch.Parameters) (N H : ℕ) : ℕ :=
  (Finset.range (H + 1)).sup (blockPebblingGuessSpace P N) + Nat.log2 H + 1

/-- Under any dyadic Hopcroft–Paul–Valiant block schedule (`P.blockWidth g = 2 ^ (2 * g.size / 3)`,
`P.horizon g = g ⌈/⌉ P.blockWidth g`, e.g., `Cslib.Complexity.hpvParameters`), the `b`-block
pebbling space envelope is `O(H / (Nat.log2 H + 1) + 1)` whenever `N ≤ H`. -/
theorem blockPebblingSpace_dyadic_le
    {P : MultiTapePTM.BlockComputation.OuterSearch.Parameters}
    (hB : ∀ g, P.blockWidth g = 2 ^ (2 * g.size / 3))
    (hH : ∀ g, P.horizon g = g ⌈/⌉ P.blockWidth g)
    {N H : ℕ} (hNH : N ≤ H) :
    blockPebblingSpace P N H ≤ 512 * (H / (Nat.log2 H + 1)) + 512 := by
  have hlogH := natLog2_add_one_le_div_log2 H
  have hlogN : Nat.log2 N ≤ Nat.log2 H := Nat.log2_mono_le hNH
  have hsup : (Finset.range (H + 1)).sup (blockPebblingGuessSpace P N) ≤
      350 * (H / (Nat.log2 H + 1)) + 500 := by
    refine Finset.sup_le fun g hg => ?_
    have hPb : P.blockWidth g = hpvBlockWidth g := by rw [hB g, hpvBlockWidth_eq]
    have hPq : P.horizon g = hpvHorizon g := by rw [hH g, hPb, hpvHorizon_eq]
    have hb := hpvBlockWidth_le_div_log2 g
    have hq_sq := hpvHorizon_add_one_sq_le_div_log2 g
    have hmix := hpvHorizon_div_log2_mul_blockWidth_le g
    have hdiv_g := div_log2_le_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hg))
    set b := hpvBlockWidth g
    set q := hpvHorizon g
    have hq_le_sq : q + 1 ≤ (q + 1) ^ 2 := by nlinarith only
    have hlog_q_sq : Nat.log2 (q + 1) + 1 ≤ (q + 1) ^ 2 :=
      ((natLog2_add_one_eq_size (Nat.succ_pos q)).symm ▸ Nat.size_le_self _).trans hq_le_sq
    have hdiv_mul : ((q + 1) / (Nat.log2 (q + 1) + 1)) * (Nat.log2 (q + 1) + 1) ≤ (q + 1) ^ 2 :=
      (Nat.div_mul_le_self _ _).trans hq_le_sq
    have hexpand : ((q + 1) / (Nat.log2 (q + 1) + 1) + 1) * (b + (Nat.log2 (q + 1) + 1)) =
        ((q + 1) / (Nat.log2 (q + 1) + 1)) * b + b +
          ((q + 1) / (Nat.log2 (q + 1) + 1)) * (Nat.log2 (q + 1) + 1) +
          (Nat.log2 (q + 1) + 1) := by ring
    simp only [blockPebblingGuessSpace, hPb, hPq]
    rw [show b + Nat.log2 (q + 1) + 1 = b + (Nat.log2 (q + 1) + 1) by omega, hexpand]
    dsimp only [b, q] at *
    omega
  unfold blockPebblingSpace
  omega

/-! ### 2. Evaluator-generic transducer simulation and driver-space bridge -/

open MultiTapePTM.BlockComputation BlockPebbling in
/-- **Evaluator-generic block-search simulation of multi-bit deterministic transducers.**
Given any `ComputableInTimeAndSpace f encIn encOut t s`, block-schedule parameters
`P : OuterSearch.Parameters`, and space envelope `S : α → ℕ` (with no sublinearity premise on `S`)
that linearly dominates `Nat.log2 (32 * max (encIn a).length (t a) + 32) + 1` and bounds
`Driver.space` for a family of `ScheduleSearch.Evaluator`s on finite-state binary `MultiTapeTM`s,
`f` is computable on a binary finite-state `MultiTapeTM` streaming `encOut (f a)` onto its
write-only output tape within `c * S a` work-tape cells for a constant `c`. -/
theorem ComputableInTimeAndSpace.exists_space_of_evaluator
    (P : MultiTapePTM.BlockComputation.OuterSearch.Parameters)
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {t s S : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s)
    (hlog : ∃ C_log, ∀ a,
      Nat.log2 (32 * max (encIn a).length (t a) + 32) + 1 ≤ C_log * S a)
    (heval : ∀ (k' : ℕ) (Q' : Type) [Fintype Q'] (M' : MultiTapeTM k' Bool Q'),
      (Q' ≃ Fin (Fintype.card Q')) →
      ∃ (E : MultiTapePTM.BlockComputation.ScheduleSearch.Evaluator)
        (A : ℕ → ℕ → ℕ → ℕ) (C_drv : ℕ),
        E.Correct M' A ∧
        ∀ a N_virt T_probe,
          let H := 32 * max (encIn a).length (t a) + 32
          N_virt ≤ H → max (N_virt + 1) T_probe ≤ H →
            MultiTapePTM.BlockComputation.Driver.space k' A P N_virt T_probe ≤ C_drv * S a) :
    ∃ c : ℕ, ∃ t' : α → ℕ,
      ComputableInTimeAndSpace f encIn encOut t' (fun a => c * S a) := by
  classical
  obtain ⟨C_log, hC_log⟩ := hlog
  obtain ⟨k, Q, hfinQ, M, hM⟩ := h
  let : Finite Q := hfinQ
  let : Fintype (ProbeState Q) := Fintype.ofFinite (ProbeState Q)
  obtain ⟨E, A, C_drv, hE_p, hDrv⟩ :=
    heval (k + 1) (ProbeState Q) (bitProbeTM M) (Fintype.equivFin (ProbeState Q))
  let Input := Set.range encIn
  let inputEnc : Input ↪ List Bool := ⟨Subtype.val, Subtype.val_injective⟩
  let pickA (u : Input) : α := Classical.choose u.property
  have hpick (u : Input) : encIn (pickA u) = u.val := Classical.choose_spec u.property
  let S_target (u : Input) : ℕ := (C_log + 1) * S (pickA u)
  have hMa (u : Input) := (hM (pickA u)).runFrom_of_le le_rfl
  have hlog_u_H (u : Input) :
      Nat.log2 (32 * max u.val.length (t (pickA u)) + 32) + 1 ≤ S_target u := by
    have h1 := hC_log (pickA u)
    rw [hpick u] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ C_log))
  have hrun_u (u : Input) :=
    streamDriver_run_spec (w := u.val) (out := encOut (f (pickA u))) (S_u := S_target u)
      M E A P hE_p
      (by
        have h1 := (hMa u).1
        simp only [MultiTapeNTM.initCfg] at h1
        exact hpick u ▸ h1)
      (by
        have h2 := (hMa u).2
        simp only [MultiTapeNTM.initCfg] at h2
        rw [← hpick u]
        exact h2)
      (hlog_u_H u)
      (fun N_virt T_probe hNV hmax => by
        have h1 := hDrv (pickA u) N_virt T_probe
        rw [hpick u] at h1
        exact (h1 hNV hmax).trans (Nat.mul_le_mul_left C_drv
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos C_log))))
  choose time_u hhalt_u _ hout_u hsize_u using hrun_u
  have hlog_u (u : Input) : Nat.log2 (inputEnc u).length + 1 ≤ S_target u := by
    have hle : (inputEnc u).length ≤ max u.val.length (t (pickA u)) := le_max_left _ _
    exact (Nat.succ_le_succ (Nat.log2_mono_le (by omega))).trans (hlog_u_H u)
  have hlin := streamDriver_linearSpace E (k + 1) P
  obtain ⟨simTime, simC, k_sim, Q_sim, hfin_sim, simTM, hsimTM⟩ :=
    (streamDriver E (k + 1) P).computableInSpace (enc := inputEnc) (encOut := encBits)
      hlin.query hlin.next hlin.emit hlin.halted hlin.finish
      time_u hhalt_u hout_u S_target hlog_u ⟨64 * C_drv + 256, hsize_u⟩
  refine ⟨simC * (C_log + 1), fun a => simTime ⟨encIn a, ⟨a, rfl⟩⟩,
    k_sim, Q_sim, hfin_sim, simTM, fun a => ?_⟩
  let u_a : Input := ⟨encIn a, ⟨a, rfl⟩⟩
  have hpick_eq : pickA u_a = a := encIn.injective (hpick u_a)
  have hsim_a : simTM.ComputesInTimeAndSpace (encIn a) (encOut (f (pickA u_a)))
      (simTime u_a) (simC * S_target u_a) := hsimTM u_a
  have h_sp : simC * S_target u_a = simC * (C_log + 1) * S a := by
    dsimp only [S_target]
    rw [hpick_eq, Nat.mul_assoc]
  rwa [hpick_eq, h_sp] at hsim_a

open MultiTapePTM.BlockComputation in
private theorem driver_space_le_blockPebblingSpace (k' K : ℕ)
    (P : OuterSearch.Parameters) (N N_virt T_probe H : ℕ)
    (hNvH : N_virt ≤ H) (hmaxH : max (N_virt + 1) T_probe ≤ H) :
    Driver.space k' (hpvAllowance k' K) P N_virt T_probe ≤
      64 * (k' + 2) * ((K + 1) * (4 * ((k' * 3 + 1) * (2 * (k' * 3 + 1) + 10)) + 12)) *
        blockPebblingSpace P N H := by
  let d := k' * 3 + 1
  let c_peb := d * (2 * d + 10)
  let S_B := blockPebblingSpace P N H
  have hlogH_le : Nat.log2 H + 1 ≤ S_B := by
    dsimp only [S_B, blockPebblingSpace]
    omega
  have hNv_log : Nat.log2 N_virt ≤ S_B := (Nat.log2_mono_le hNvH).trans (by omega)
  have hsz (m : ℕ) (hm : m ≤ H) : m.size ≤ S_B := by
    rw [← length_encNat_eq_size]
    exact (length_encNat_le_log2 hm).trans hlogH_le
  let X := (K + 1) * (2 * c_peb + 6) * S_B
  have hdrv := Driver.space_le_of_le k' (hpvAllowance k' K) P N_virt T_probe X fun g hg => by
    have hg_sup : blockPebblingGuessSpace P N g ≤ S_B := by
      have hle := Finset.le_sup (f := blockPebblingGuessSpace P N)
        (Finset.mem_range.mpr (by omega : g < H + 1))
      dsimp only [S_B, blockPebblingSpace]
      omega
    set b := P.blockWidth g
    set q := P.horizon g
    change (q + 1) ^ 2 +
        ((q + 1) / (Nat.log2 (q + 1) + 1) + 1) * (b + Nat.log2 (q + 1) + 1) +
        b + Nat.log2 N + 1 ≤ S_B at hg_sup
    have hb_sz : b.size ≤ S_B := (Nat.size_le_self b).trans (by omega)
    have hq_le : q ≤ S_B := (by nlinarith only : q ≤ (q + 1) ^ 2).trans (by omega)
    have hpeb_le : hpvPebbleBudget d (q + 1) ≤
        2 * c_peb * ((q + 1) / (Nat.log2 (q + 1) + 1) + 1) :=
      (hpvPebbleBudget_le_mul_div d (q + 1)).trans (by
        dsimp only [c_peb]
        ring_nf
        omega)
    have hpeb_mul : hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) ≤ 2 * c_peb * S_B :=
      (Nat.mul_le_mul_right _ hpeb_le).trans
        ((by ring : _ = 2 * c_peb * (((q + 1) / (Nat.log2 (q + 1) + 1) + 1) *
            (b + Nat.log2 (q + 1) + 1))).trans_le (Nat.mul_le_mul_left _ (by omega)))
    have hall : hpvAllowance k' K N_virt b q ≤ (K + 1) * ((2 * c_peb + 4) * S_B) := by
      rw [hpvAllowance_eq]
      refine Nat.mul_le_mul (Nat.le_succ K) ?_
      have hqb : (q + 1) ^ 2 + b + 1 ≤ S_B := by omega
      dsimp only [d] at hpeb_mul
      linarith only [hqb, hpeb_mul, hNv_log, hlogH_le]
    have h2S : b.size + q ≤ (K + 1) * (2 * S_B) :=
      (by omega : b.size + q ≤ 2 * S_B).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
    calc hpvAllowance k' K N_virt b q + b.size + q
        ≤ (K + 1) * ((2 * c_peb + 4) * S_B) + (K + 1) * (2 * S_B) := by omega
      _ = X := by
          dsimp only [X]
          ring
  have hsum : X + N_virt.size + (max (N_virt + 1) T_probe).size + 1 ≤
      (K + 1) * (4 * c_peb + 12) * S_B := by
    have h6S : 6 * S_B ≤ (K + 1) * (6 * S_B) := Nat.le_mul_of_pos_left _ (Nat.succ_pos K)
    dsimp only [X]
    nlinarith only [hsz N_virt hNvH, hsz _ hmaxH, h6S, hlogH_le, Nat.zero_le (c_peb * S_B)]
  exact hdrv.trans ((Nat.mul_le_mul_left _ hsum).trans_eq (by ring))

/-! ### 3. Headline `MultiTapeTM` transducer bounds -/

/-- **Parameterized `b`-block pebbling simulation of general multi-bit transducers.**
Every deterministic multi-tape Turing machine computation `f : α → β` running in time `t a` (and
arbitrary workspace `s a`) can be simulated by a binary finite-state `MultiTapeTM` streaming
`encOut (f a)` onto its write-only output tape within work-tape space
`c * blockPebblingSpace P (encIn a).length (32 * max (encIn a).length (t a) + 32)` for a constant
`c` and any block schedule `P : OuterSearch.Parameters`. This bound is parameterized by `P` (for
instance, `blockPebblingSpace` is quadratic in the horizon when `P.blockWidth g = 1` and
`P.horizon g = g`); instantiating `P = hpvParameters` yields `exists_space_div_log`. -/
theorem ComputableInTimeAndSpace.exists_space_blockPebbling
    (P : MultiTapePTM.BlockComputation.OuterSearch.Parameters)
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ∃ c : ℕ, ∃ t' : α → ℕ,
      ComputableInTimeAndSpace f encIn encOut t'
        fun a => c * blockPebblingSpace P (encIn a).length
          (32 * max (encIn a).length (t a) + 32) := by
  refine h.exists_space_of_evaluator P
    ⟨1, fun a => by
      unfold blockPebblingSpace
      omega⟩
    fun k' Q' _ M' e' => ?_
  obtain ⟨K_p, hE_p⟩ := hpvEvaluator_correct M' e'
  exact ⟨hpvEvaluator M' e', hpvAllowance k' K_p,
    64 * (k' + 2) * ((K_p + 1) * (4 * ((k' * 3 + 1) * (2 * (k' * 3 + 1) + 10)) + 12)),
    hE_p, fun a N_virt T_probe hNV hmax =>
      driver_space_le_blockPebblingSpace k' K_p P (encIn a).length N_virt T_probe _ hNV hmax⟩

/-- **Hopcroft-Paul-Valiant `O(M / (Nat.log2 M + 1) + 1)` transducer space upper bound on
`MultiTapeTM` (`M = max (encIn a).length (t a)`).**
Every deterministic computation `ComputableInTimeAndSpace f encIn encOut t s` (for arbitrary output
type `β` and encoding `encOut`, without time-constructibility or `(encIn a).length ≤ t a`) admits a
`MultiTapeTM` simulator using at most `c * (M / (Nat.log2 M + 1) + 1)` work-tape cells for a
constant `c`, where `M = max (encIn a).length (t a)`. This bound is `o(M)` as `M → ∞`. Whenever
`(encIn a).length ≤ O(t a)`, the bound is `O(t a / (Nat.log2 (t a) + 1) + 1)`, which is `o(t a)`
as `t a → ∞`, strictly beating `ComputableInTimeAndSpace.exists_space_linear`. When
`t a ≤ (encIn a).length`, the stated bound is dominated by the input-length term
`c * ((encIn a).length / (Nat.log2 (encIn a).length + 1) + 1)` (exceeding `t a` when
`t a = o((encIn a).length / (Nat.log2 (encIn a).length + 1))` as `(encIn a).length → ∞`), even
though the initial input-length scan itself stores only a logarithmic-length binary counter. -/
theorem ComputableInTimeAndSpace.exists_space_div_log
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ∃ c : ℕ, ∃ t' : α → ℕ,
      ComputableInTimeAndSpace f encIn encOut t'
        fun a => c * (max (encIn a).length (t a) /
          (Nat.log2 (max (encIn a).length (t a)) + 1) + 1) := by
  obtain ⟨c₀, t', hsim⟩ := h.exists_space_blockPebbling hpvParameters
  refine ⟨c₀ * (512 * 64 + 512), t', hsim.mono (fun _ => le_rfl) fun a => ?_⟩
  set x := max (encIn a).length (t a)
  have hb := blockPebblingSpace_dyadic_le
    (fun g => (hpvParameters_blockWidth g).trans (hpvBlockWidth_eq g))
    (fun g => by rw [hpvParameters_horizon, hpvHorizon_eq, hpvParameters_blockWidth])
    (by
      have : (encIn a).length ≤ x := le_max_left _ _
      omega : (encIn a).length ≤ 32 * x + 32)
  have haff := div_log2_affine_le 32 32 x
  exact (Nat.mul_le_mul_left c₀ (by omega)).trans_eq (Nat.mul_assoc _ _ _).symm

/-- **Length-indexed Hopcroft-Paul-Valiant transducer space upper bound.**
From a length-indexed time bound `t : ℕ → ℕ`, produces both a length-indexed halting clock
`t' : ℕ → ℕ` and workspace `c * (max n (t n) / (Nat.log2 (max n (t n)) + 1) + 1)` for a constant
`c` (which is `o(max n (t n))` as `max n (t n) → ∞`). -/
theorem ComputableInTimeAndSpaceOfLength.exists_space_div_log
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {t s : ℕ → ℕ}
    (h : ComputableInTimeAndSpaceOfLength f encIn encOut t s) :
    ∃ c : ℕ, ∃ t' : ℕ → ℕ,
      ComputableInTimeAndSpaceOfLength f encIn encOut t'
        fun n => c * (max n (t n) / (Nat.log2 (max n (t n)) + 1) + 1) := by
  obtain ⟨c, t₁, h₁⟩ := ComputableInTimeAndSpace.exists_space_div_log h
  obtain ⟨t', ht'⟩ := ComputableInTimeAndSpace.exists_time_of_length
    (s := fun n => c * (max n (t n) / (Nat.log2 (max n (t n)) + 1) + 1)) h₁
  exact ⟨c, t', ht'⟩

/-- **Uncharged asymptotic `O(M / (Nat.log2 M + 1) + 1)` workspace for multi-bit transducers**
(`M = max (encIn a).length (T a)`, since `ComputableInO` pads the space bound by `+ 1`), which is
`o(M)` as `M → ∞` and reduces to `O(T a / (Nat.log2 (T a) + 1) + 1) = o(T a)` as `T a → ∞` when
`(encIn a).length ≤ O(T a)`. -/
theorem ComputableInO.exists_space_div_log
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {T S : α → ℕ}
    (h : ComputableInO f encIn encOut T S) :
    ∃ T' : α → ℕ,
      ComputableInO f encIn encOut T'
        fun a => max (encIn a).length (T a) /
          (Nat.log2 (max (encIn a).length (T a)) + 1) := by
  obtain ⟨cT, hcT⟩ := h
  obtain ⟨cS, t', hsim⟩ := hcT.exists_space_div_log
  refine ⟨t', ComputableInO.of_bounds hsim (.refl t') ⟨cS * (4 * cT + 5), fun a => ?_⟩⟩
  set x := max (encIn a).length (T a)
  have h1 := div_log2_le_of_le (max_le
    (by
      have : (encIn a).length ≤ x := le_max_left _ _
      nlinarith)
    (by
      have : T a ≤ x := le_max_right _ _
      nlinarith) :
    max (encIn a).length (cT * (T a + 1)) ≤ (cT + 1) * x + cT)
  have h2 := div_log2_affine_le (cT + 1) cT x
  have h3 : max (encIn a).length (cT * (T a + 1)) /
        (Nat.log2 (max (encIn a).length (cT * (T a + 1))) + 1) + 1 ≤
      (4 * cT + 5) * (x / (Nat.log2 x + 1) + 1) := by
    nlinarith [Nat.zero_le (x / (Nat.log2 x + 1))]
  exact (Nat.mul_le_mul_left cS h3).trans_eq (Nat.mul_assoc _ _ _).symm

/-- **Charged `ComputableInSpaceWithOutput` Hopcroft-Paul-Valiant certificate** under the
pointwise `≼` hypothesis `hlen`, i.e., `(encOut (f a)).length ≤ c * (M / (Nat.log2 M + 1) + 1)`
for a constant `c` where `M = max (encIn a).length (t a)`, yielding both workspace and encoded
output length bounded by `c' * (M / (Nat.log2 M + 1) + 1)` for a constant `c'`. -/
theorem ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s)
    (hlen : (fun a => (encOut (f a)).length) ≼
      fun a => max (encIn a).length (t a) /
        (Nat.log2 (max (encIn a).length (t a)) + 1)) :
    ComputableInSpaceWithOutput f encIn encOut
      fun a => max (encIn a).length (t a) /
        (Nat.log2 (max (encIn a).length (t a)) + 1) := by
  obtain ⟨T', hbig⟩ := (ComputableInO.of_bounds h (.refl t) (.refl s)).exists_space_div_log
  exact ComputableInSpaceWithOutput.of_inO (hbig.with_output_bound hlen)

end Turing.MultiTapeTM
