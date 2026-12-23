/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.LocalGraph.Coloring
public import CslibFrontier.Computability.Distributed.LocalGraph.LinialColoring.CoverFree
public import CslibFrontier.Foundations.Data.Nat.LogStar
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.HalvingRecurrence
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linial's `O(Δ²)` Coloring and Kuhn–Wattenhofer `O(Δ log Δ + log* C)` `(Δ + 1)`-Coloring

Deterministic synchronous `LOCAL` vertex-coloring protocols (`BroadcastProtocol`) on finite simple
graphs `G : SimpleGraph V` of maximum degree `G.maxDegree ≤ Δ` from a proper initial coloring
`x : V → ℕ` bounded below `C` (`#7505`, steps after [Linial][Linial1992] and
[Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, Theorem 5.1 & Corollary 5.2, pp. 12–13).

This module re-exports the one-round Bertrand-prime polynomial cover-free step
(`linialStepProtocol`) from
`CslibFrontier.Computability.Distributed.LocalGraph.LinialColoring.CoverFree` and builds:

1. **Iterated Linial `O(Δ²)` coloring (`linialColoring`):** running `linialRounds C`
   (`= 2 * Nat.logStar C + 4`) rounds of `linialStepColor` reduces any proper coloring `< C` to
   a proper coloring in `< max 1 (64 * Δ²)` colors (`linialColoring_isProperColoring`).
2. **Iterated Kuhn–Wattenhofer compression & `(Δ + 1)`-coloring (`kwDeltaPlusOneColoring`):**
   iterating `kwCompressProtocol` from
   `CslibFrontier/Computability/Distributed/LocalGraph/Coloring.lean`
   ([Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, Theorem 5.1) halves the excess `m - (Δ + 1)`
   every `Δ + 1` rounds, reducing any proper `m`-coloring to `Δ + 1` colors in
   `(Δ + 1) * Nat.clog 2 (m - Δ)` rounds. Composing `linialColoring` with `kwCompress` yields a
   proper `Fin (Δ + 1)`-coloring in `O(Δ log Δ + log* C)` rounds
   (`kwDeltaPlusOneColoring_isProperColoring`, `kwDeltaPlusOneRounds_le`), as a step toward
   Corollary 5.2 of [Kuhn and Wattenhofer][KuhnWattenhofer2006] (`#7505`).

## Main definitions

* `Cslib.Distributed.LocalGraph.linialDeg`, `linialPrimeOf`, `linialNextPalette`, `linialEval`,
  `linialStepColor`, `linialStepProtocol`: one-round Bertrand-prime `ZMod p` polynomial cover-free
  color reduction protocol.
* `Cslib.Distributed.LocalGraph.linialRounds`, `KWColoringState`, `kwStep`, `linialColoring`:
  iterated `O(log* C)`-round `O(Δ²)`-coloring protocol.
* `Cslib.Distributed.LocalGraph.kwCompressRounds`, `kwPhaseRounds`, `kwDeltaPlusOneRounds`,
  `kwDeltaPlusOneColoring`: Kuhn–Wattenhofer `O(Δ log Δ + log* C)` `(Δ + 1)`-coloring protocol.

## Main results

* `Cslib.Distributed.LocalGraph.linialNextPalette_le`, `linialStepProtocol_run`: one-round palette
  shrinkage and properness of Linial's cover-free step.
* `Cslib.Distributed.LocalGraph.linialColoring_isProperColoring`: `2 * Nat.logStar C + 4`-round
  proper `O(Δ²)` coloring.
* `Cslib.Distributed.LocalGraph.kwDeltaPlusOneRounds_le`,
  `kwDeltaPlusOneColoring_isProperColoring`, `kwDeltaPlusOneGraphColoring`: explicit
  `O(Δ log Δ + log* C)` round bound, proper `Fin (Δ + 1)`-coloring correctness, and bundled
  `G.Coloring (Fin (Δ + 1))` constructor (steps toward `[KuhnWattenhofer2006]`, §5,
  Corollary 5.2, `#7505`).

## References

* [F. Kuhn and R. Wattenhofer, *On the complexity of distributed graph
  coloring*][KuhnWattenhofer2006], §5, Theorem 5.1 (`Coloring.lean`) & Corollary 5.2 (pp. 12–13)
* [N. Linial, *Locality in distributed graph algorithms*][Linial1992]
-/

public section

namespace Cslib.Distributed.LocalGraph

/-! ### Iterated Linial `O(log* C)` coloring down to `O(Δ²)` colors -/

private theorem sixtyFour_mul_sq_le {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    64 * Δ ^ 2 ≤ (4 * Δ + 1) ^ 5 :=
  (show 64 * Δ ^ 2 ≤ (4 * Δ) ^ 5 by nlinarith [Nat.one_le_pow 3 Δ hΔ]).trans
    (Nat.pow_le_pow_left (by omega) 5)

private theorem iterate_linialNextPalette_le_of_le {Δ m : ℕ} (hΔ : 1 ≤ Δ)
    (hm : m ≤ (4 * Δ + 1) ^ 5) :
    ∀ t, (linialNextPalette Δ)^[t + 1] m ≤ 64 * Δ ^ 2
  | 0 => (linialNextPalette_le (m := m) hΔ).1 hm
  | t + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_linialNextPalette_le_of_le hΔ
      (((linialNextPalette_le (m := m) hΔ).1 hm).trans (sixtyFour_mul_sq_le hΔ)) t

private theorem tail_linialNextPalette_le {Δ m : ℕ} (hΔ : 1 ≤ Δ)
    (hu : Nat.clog 2 m < (linialNextPalette Δ)^[2] m) :
    (linialNextPalette Δ)^[4] m ≤ 64 * Δ ^ 2 := by
  let M₀ := (4 * Δ + 1) ^ 5
  let B := 2 * Δ
  by_cases hm₀ : m ≤ M₀
  · exact iterate_linialNextPalette_le_of_le hΔ hm₀ 3
  · by_cases hm₁ : (linialNextPalette Δ)^[1] m ≤ M₀
    · exact iterate_linialNextPalette_le_of_le hΔ hm₁ 2
    · by_cases hm₂ : (linialNextPalette Δ)^[2] m ≤ M₀
      · exact iterate_linialNextPalette_le_of_le hΔ hm₂ 1
      · let v := Nat.clog 2 (linialNextPalette Δ m)
        have hB := Nat.clog_le_self 2 B
        have hv : v ≤ 2 * Nat.clog 2 B + 2 * Nat.clog 2 (Nat.clog 2 m) :=
          (Nat.clog_mono_right 2 ((linialNextPalette_le hΔ).2 (not_le.1 hm₀))).trans (by nat_log)
        have hcu : Nat.clog 2 (Nat.clog 2 m) ≤ 2 * Nat.clog 2 B + 2 * Nat.clog 2 v := by
          have hstep := hu.le.trans ((linialNextPalette_le hΔ).2 (not_le.1 hm₁))
          rw [Function.iterate_one] at hstep
          exact (Nat.clog_mono_right 2 hstep).trans (by nat_log)
        have h8v : Nat.clog 2 v ≤ v / 8 + 3 := Nat.clog_le_of_le_pow (by
          have := Nat.lt_two_pow_self (n := v / 8)
          rw [Nat.pow_add]
          omega)
        have hvB : v ≤ 24 * B := by omega
        have hw : Nat.clog 2 ((linialNextPalette Δ)^[2] m) ≤ 10 + 4 * B := by
          have : Nat.clog 2 ((linialNextPalette Δ)^[2] m) ≤ 10 + 4 * Nat.clog 2 B :=
            (Nat.clog_mono_right 2 (((linialNextPalette_le hΔ).2 (not_le.1 hm₁)).trans
              (Nat.pow_le_pow_left (Nat.mul_le_mul_left B hvB) 2))).trans (by nat_log)
          omega
        refine iterate_linialNextPalette_le_of_le hΔ
          (((linialNextPalette_le hΔ).2 (not_le.1 hm₂)).trans
            ((Nat.pow_le_pow_left (Nat.mul_le_mul_left B hw) 2).trans ?_)) 0
        have hB4 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        calc (B * (10 + 4 * B)) ^ 2 = 16 * B ^ 4 + 80 * B ^ 3 + 100 * B ^ 2 := by ring
          _ ≤ 32 * B ^ 5 + 80 * B ^ 4 + 80 * B ^ 3 + 40 * B ^ 2 + 10 * B + 1 := by omega
          _ = (4 * Δ + 1) ^ 5 := by ring

private theorem iterate_linialNextPalette_le {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∀ k m, Nat.logStar m ≤ k → (linialNextPalette Δ)^[2 * k + 4] m ≤ 64 * Δ ^ 2
  | 0, m, hm =>
    iterate_linialNextPalette_le_of_le hΔ
      ((Nat.logStar_le_iff.1 hm).trans (Nat.one_le_pow 5 _ (by omega))) 3
  | k + 1, m, hm => by
    by_cases hdrop : (linialNextPalette Δ)^[2] m ≤ Nat.clog 2 m
    · by_cases hm2 : m ≤ 1
      · exact iterate_linialNextPalette_le_of_le hΔ
          (hm2.trans (Nat.one_le_pow 5 _ (by omega))) (2 * (k + 1) + 3)
      · rw [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega, Function.iterate_add_apply]
        have := Nat.logStar_of_two_le (show 2 ≤ m by omega)
        have := Nat.logStar_mono hdrop
        exact iterate_linialNextPalette_le hΔ k _ (by omega)
    · rw [show 2 * (k + 1) + 4 = (2 * k + 1 + 1) + 4 by omega, Function.iterate_add_apply]
      exact iterate_linialNextPalette_le_of_le hΔ
        ((tail_linialNextPalette_le hΔ (not_le.1 hdrop)).trans (sixtyFour_mul_sq_le hΔ)) (2 * k + 1)

/-- Round count for iterated Linial coloring from identifiers below `C`: `2 * Nat.logStar C + 4`
(`O(log* C)`). -/
@[expose] def linialRounds (C : ℕ) : ℕ :=
  2 * Nat.logStar C + 4

/-! ### Kuhn–Wattenhofer iterated palette compression and `(Δ + 1)`-coloring -/

/-- Round count for iterating `kwCompressProtocol Δ` from `m` colors down to `Δ + 1` colors:
`(Δ + 1) * Nat.clog 2 (m - Δ)` (`O(Δ log (m - Δ))`). -/
@[expose] def kwCompressRounds (Δ m : ℕ) : ℕ :=
  (Δ + 1) * Nat.clog 2 (m - Δ)

/-- Phase-2 Kuhn–Wattenhofer round count starting from Linial's `≤ max 1 (64 * Δ²)` palette: `0`
when `Δ = 0`, and `kwCompressRounds Δ (64 * Δ ^ 2)` (`O(Δ log Δ)`) when `1 ≤ Δ`. -/
@[expose] def kwPhaseRounds (Δ : ℕ) : ℕ :=
  if Δ = 0 then 0 else kwCompressRounds Δ (64 * Δ ^ 2)

/-- Total round count of `kwDeltaPlusOneColoring Δ C`: `linialRounds C + kwPhaseRounds Δ`
(`O(Δ log Δ + log* C)`). -/
@[expose] def kwDeltaPlusOneRounds (Δ C : ℕ) : ℕ :=
  linialRounds C + kwPhaseRounds Δ

/-- Explicit `O(Δ log Δ + log* C)` round bound for `kwDeltaPlusOneColoring Δ C`:
`kwDeltaPlusOneRounds Δ C ≤ (Δ + 1) * (2 * Nat.clog 2 (Δ + 1) + 6) + 2 * Nat.logStar C + 4`. -/
theorem kwDeltaPlusOneRounds_le (Δ C : ℕ) :
    kwDeltaPlusOneRounds Δ C ≤
      (Δ + 1) * (2 * Nat.clog 2 (Δ + 1) + 6) + 2 * Nat.logStar C + 4 := by
  unfold kwDeltaPlusOneRounds linialRounds kwPhaseRounds kwCompressRounds
  split_ifs
  · omega
  · have hclog : Nat.clog 2 (64 * Δ ^ 2 - Δ) ≤ 2 * Nat.clog 2 (Δ + 1) + 6 :=
      (Nat.clog_mono_right 2 ((Nat.sub_le _ _).trans
        (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.le_succ Δ) 2)))).trans (by nat_log)
    have := Nat.mul_le_mul_left (Δ + 1) hclog
    omega

private theorem kwBound_sub_eq (Δ m : ℕ) :
    kwBound Δ m - (Δ + 1) = ((m - (Δ + 1)) * (Δ + 1)) / (Δ + 2) := by
  unfold kwBound
  by_cases hm : m ≤ Δ + 1
  · have hle : (m * (Δ + 1) + (Δ + 1)) / (Δ + 2) ≤ Δ + 1 :=
      Nat.div_le_of_le_mul (by nlinarith)
    simp [Nat.sub_eq_zero_of_le hm, Nat.sub_eq_zero_of_le hle]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (not_le.1 hm))
    rw [show Δ + 1 + e - (Δ + 1) = e by omega,
      show (Δ + 1 + e) * (Δ + 1) + (Δ + 1) = e * (Δ + 1) + (Δ + 1) * (Δ + 2) by ring,
      Nat.add_mul_div_right _ _ (by omega), Nat.add_sub_cancel_right]

private theorem kwBound_iterate_half (Δ m : ℕ) :
    2 * ((kwBound Δ)^[Δ + 1] m - (Δ + 1)) ≤ m - (Δ + 1) := by
  have hstep (t : ℕ) : ((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 2) ^ t ≤
      (m - (Δ + 1)) * (Δ + 1) ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', kwBound_sub_eq, Nat.pow_succ', Nat.pow_succ]
      have := Nat.div_mul_le_self (((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 1)) (Δ + 2)
      nlinarith [Nat.mul_le_mul_right ((Δ + 2) ^ t) this, Nat.mul_le_mul_right (Δ + 1) ih]
  have h2 : 2 * (Δ + 1) ^ (Δ + 1) ≤ (Δ + 2) ^ (Δ + 1) := by
    simpa [Nat.add_sub_cancel, ← Nat.pow_succ', ← two_mul, Nat.add_assoc] using
      pow_add_mul_le_add_pow (a := Δ + 1) (b := 1) (Nat.zero_le _) (Nat.zero_le _) (Δ + 1)
  have hpos : 0 < (Δ + 1) ^ (Δ + 1) := Nat.pow_pos (Nat.succ_pos Δ)
  exact Nat.le_of_mul_le_mul_right
    (by linarith [hstep (Δ + 1), Nat.mul_le_mul_left ((kwBound Δ)^[Δ + 1] m - (Δ + 1)) h2]) hpos

private theorem kwBound_iterate_le {Δ m : ℕ} :
    (kwBound Δ)^[kwCompressRounds Δ m] m ≤ Δ + 1 := by
  set s := Nat.clog 2 (m - Δ)
  have hle : 2 ^ s * ((kwBound Δ)^[kwCompressRounds Δ m] m - (Δ + 1)) ≤ m - (Δ + 1) := by
    rw [kwCompressRounds, Nat.mul_comm (Δ + 1) s]
    simpa using Nat.pow_mul_le_of_step (C := fun t => (kwBound Δ)^[t * (Δ + 1)] m - (Δ + 1))
      (fun k => by
        rw [Nat.add_one_mul k (Δ + 1), Nat.add_comm (k * (Δ + 1)), Function.iterate_add_apply]
        exact kwBound_iterate_half Δ _) s
  have hpow : m - Δ ≤ 2 ^ s := Nat.le_pow_clog one_lt_two (m - Δ)
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 Nat.two_pos
  by_contra h
  have := (Nat.le_mul_of_pos_right (2 ^ s) (by omega :
    0 < (kwBound Δ)^[kwCompressRounds Δ m] m - (Δ + 1))).trans hle
  omega

/-- Local state for both `linialColoring` and `kwDeltaPlusOneColoring`: pairs the node's current
color with the common global palette upper bound `palette` (updated identically at all nodes). -/
structure KWColoringState where
  /-- Current proper color (initialized to the vertex's initial color). -/
  color : ℕ
  /-- Common global upper bound on all nodes' colors. -/
  palette : ℕ
  deriving @[expose] DecidableEq

/-- Combined step function for `linialColoring` (`useKW = false`) and `kwDeltaPlusOneColoring`
(`useKW = true`). -/
@[expose] def kwStep (useKW : Bool) (Δ C r : ℕ) (s : KWColoringState)
    (msgs : Multiset KWColoringState) : KWColoringState :=
  let T₁ := linialRounds C
  if r < T₁ then
    { color := linialStepColor Δ s.palette s.color (msgs.map KWColoringState.color).toFinset
      palette := linialNextPalette Δ s.palette }
  else if useKW ∧ r < T₁ + kwPhaseRounds Δ then
    { color := kwCompress Δ s.palette s.color (msgs.map KWColoringState.color).toFinset
      palette := kwBound Δ s.palette }
  else
    s

/-- Iterated Linial `O(log* C)`-round `O(Δ²)`-coloring protocol (`BroadcastProtocol`) from
a proper initial coloring below `C` on graphs of maximum degree `≤ Δ`. -/
@[expose] def linialColoring (Δ C : ℕ) :
    BroadcastProtocol ℕ KWColoringState KWColoringState ℕ :=
  BroadcastProtocol.fullInfo
    (fun uid => { color := uid, palette := C })
    (kwStep false Δ C)
    KWColoringState.color

/-- Kuhn–Wattenhofer `O(Δ log Δ + log* C)`-round `(Δ + 1)`-coloring protocol (`BroadcastProtocol`,
[Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, Corollary 5.2, pp. 12–13). -/
@[expose] def kwDeltaPlusOneColoring (Δ C : ℕ) :
    BroadcastProtocol ℕ KWColoringState KWColoringState (Fin (Δ + 1)) :=
  (BroadcastProtocol.fullInfo
    (fun uid => { color := uid, palette := C })
    (kwStep true Δ C)
    KWColoringState.color).mapOutput fun c => Fin.clamp c Δ

section Correctness

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev kwRawProto (useKW : Bool) (Δ C : ℕ) :
    BroadcastProtocol ℕ KWColoringState KWColoringState ℕ :=
  BroadcastProtocol.fullInfo
    (fun uid => { color := uid, palette := C })
    (kwStep useKW Δ C)
    KWColoringState.color

private abbrev kwRawRounds (useKW : Bool) (Δ C : ℕ) : ℕ :=
  if useKW then kwDeltaPlusOneRounds Δ C else linialRounds C

private theorem kwRawProto_phase_inv {useKW : Bool} {Δ C r₀ M₀ : ℕ} {x : V → ℕ}
    {f : ℕ → ℕ} {step : ℕ → ℕ → Finset ℕ → ℕ} (T : ℕ)
    (hinit : (∀ u, ((kwRawProto useKW Δ C).state G x r₀ u).palette = M₀) ∧
      (∀ u v, G.Adj u v → ((kwRawProto useKW Δ C).state G x r₀ u).color ≠
        ((kwRawProto useKW Δ C).state G x r₀ v).color) ∧
      ∀ u, ((kwRawProto useKW Δ C).state G x r₀ u).color < M₀)
    (hstep : ∀ r < T, ∀ s msgs, kwStep useKW Δ C (r₀ + r) s msgs =
      { color := step s.palette s.color (msgs.map KWColoringState.color).toFinset
        palette := f s.palette })
    (hrun : ∀ {m} {c : V → ℕ}, (∀ u v, G.Adj u v → c u ≠ c v) → (∀ u, c u < m) →
      (∀ u v, G.Adj u v → step m (c u) ((G.neighborFinset u).val.map c).toFinset ≠
        step m (c v) ((G.neighborFinset v).val.map c).toFinset) ∧
      ∀ u, step m (c u) ((G.neighborFinset u).val.map c).toFinset < f m) :
    (∀ u, ((kwRawProto useKW Δ C).state G x (r₀ + T) u).palette = f^[T] M₀) ∧
    (∀ u v, G.Adj u v → ((kwRawProto useKW Δ C).state G x (r₀ + T) u).color ≠
      ((kwRawProto useKW Δ C).state G x (r₀ + T) v).color) ∧
    ∀ u, ((kwRawProto useKW Δ C).state G x (r₀ + T) u).color < f^[T] M₀ := by
  induction T with
  | zero => exact hinit
  | succ t ih =>
    obtain ⟨hpal, hprop, hlt⟩ := ih fun r hr => hstep r (Nat.lt_succ_of_lt hr)
    have hst (w : V) : (kwRawProto useKW Δ C).state G x (r₀ + (t + 1)) w =
        { color := step (f^[t] M₀) (((kwRawProto useKW Δ C).state G x (r₀ + t) w).color)
            ((G.neighborFinset w).val.map
              (fun z => ((kwRawProto useKW Δ C).state G x (r₀ + t) z).color)).toFinset
          palette := f^[t + 1] M₀ } := by
      rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
      change kwStep useKW Δ C (r₀ + t) _ _ = _
      rw [hstep t (Nat.lt_succ_self t), hpal w, Multiset.map_map, Function.iterate_succ_apply']
      rfl
    have hres := hrun hprop hlt
    exact ⟨fun u => by rw [hst u], fun u v huv => (hst u).symm ▸ (hst v).symm ▸ hres.1 u v huv,
      fun u => (hst u).symm ▸ Function.iterate_succ_apply' f t M₀ ▸ hres.2 u⟩

private theorem state_phase1_bound {useKW : Bool} {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hC : ∀ u, x u < C) :
    (∀ u, ((kwRawProto useKW Δ C).state G x (linialRounds C) u).palette =
      (linialNextPalette Δ)^[linialRounds C] C) ∧
    (∀ u v, G.Adj u v →
      ((kwRawProto useKW Δ C).state G x (linialRounds C) u).color ≠
        ((kwRawProto useKW Δ C).state G x (linialRounds C) v).color) ∧
    (∀ u, ((kwRawProto useKW Δ C).state G x (linialRounds C) u).color <
      (linialNextPalette Δ)^[linialRounds C] C) ∧
    ((linialNextPalette Δ)^[linialRounds C] C ≤ max 1 (64 * Δ ^ 2)) := by
  obtain ⟨hpal, hprop, hlt⟩ := by
    simpa only [Nat.zero_add] using kwRawProto_phase_inv G (useKW := useKW) (Δ := Δ) (C := C)
      (r₀ := 0) (M₀ := C) (x := x) (f := linialNextPalette Δ) (step := linialStepColor Δ)
      (linialRounds C) ⟨fun _ => rfl, hx, hC⟩ (fun r hr s msgs => by simp [kwStep, hr])
      fun hc hlt => linialStepProtocol_run G hΔ hc hlt
  have hbound : (linialNextPalette Δ)^[linialRounds C] C ≤ max 1 (64 * Δ ^ 2) := by
    rcases Nat.eq_zero_or_pos Δ with rfl | hΔ1
    · rw [linialRounds, show 2 * Nat.logStar C + 4 = (2 * Nat.logStar C + 3) + 1 by omega,
        Function.iterate_succ_apply']
      simp [linialNextPalette, linialPrimeOf]
    · exact (iterate_linialNextPalette_le hΔ1 (Nat.logStar C) C le_rfl).trans (le_max_right _ _)
  exact ⟨hpal, hprop, hlt, hbound⟩

private theorem kwRawProto_state_add (useKW : Bool) (Δ C : ℕ) (x : V → ℕ) (t : ℕ) (u : V) :
    (kwRawProto useKW Δ C).state G x (kwRawRounds useKW Δ C + t) u =
      (kwRawProto useKW Δ C).state G x (kwRawRounds useKW Δ C) u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
    change kwStep useKW Δ C (kwRawRounds useKW Δ C + t) _ _ = _
    cases useKW <;>
      simpa [kwStep, kwRawRounds, kwDeltaPlusOneRounds,
        show ¬ linialRounds C + kwPhaseRounds Δ + t < linialRounds C by omega] using ih

/-- Step towards `#7505` (not the cited endpoint, after [Linial][Linial1992]): after
`r ≥ linialRounds C = 2 * Nat.logStar C + 4` rounds on a finite simple graph `G` with
`G.maxDegree ≤ Δ` and a proper initial coloring `x : V → ℕ` below `C`, `linialColoring Δ C`
outputs a proper coloring with every color strictly below `max 1 (64 * Δ²)` (`O(Δ²)`). -/
theorem linialColoring_isProperColoring {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hC : ∀ u, x u < C)
    {r : ℕ} (hr : linialRounds C ≤ r) :
    (∀ u v, G.Adj u v → (linialColoring Δ C).run G x r u ≠
      (linialColoring Δ C).run G x r v) ∧
      ∀ u, (linialColoring Δ C).run G x r u < max 1 (64 * Δ ^ 2) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨_, hprop, hlt, hM₁⟩ := state_phase1_bound G (useKW := false) hΔ hx hC
  have hrun (w : V) : (linialColoring Δ C).run G x (linialRounds C + t) w =
      ((kwRawProto false Δ C).state G x (linialRounds C) w).color :=
    congrArg KWColoringState.color (kwRawProto_state_add G false Δ C x t w)
  simpa only [hrun] using ⟨hprop, fun u => (hlt u).trans_le hM₁⟩

/-- Step towards `#7505` (not the cited endpoint, after [Kuhn and Wattenhofer][KuhnWattenhofer2006],
§5, Corollary 5.2, pp. 12–13): on any finite simple graph `G` with `G.maxDegree ≤ Δ` and a proper
initial coloring `x : V → ℕ` bounded below `C`, `kwDeltaPlusOneColoring Δ C` outputs a proper
`Fin (Δ + 1)`-coloring (`G.IsProperColoring`) in every round `r ≥ kwDeltaPlusOneRounds Δ C`
(`≤ (Δ + 1) * (2 * Nat.clog 2 (Δ + 1) + 6) + 2 * Nat.logStar C + 4`). -/
theorem kwDeltaPlusOneColoring_isProperColoring {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hC : ∀ u, x u < C)
    {r : ℕ} (hr : kwDeltaPlusOneRounds Δ C ≤ r) :
    G.IsProperColoring ((kwDeltaPlusOneColoring Δ C).run G x r) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨hpal₁, hprop₁, hlt₁, hM₁⟩ := state_phase1_bound G (useKW := true) hΔ hx hC
  obtain ⟨_, hprop₂, hlt₂⟩ := kwRawProto_phase_inv G (f := kwBound Δ) (step := kwCompress Δ)
    (kwPhaseRounds Δ) ⟨hpal₁, hprop₁, hlt₁⟩
    (fun r hr s msgs => by
      simp [kwStep, show ¬ linialRounds C + r < linialRounds C by omega, hr])
    fun hc hlt => kwCompressProtocol_run G hΔ hc hlt
  have hlt (u : V) :
      ((kwRawProto true Δ C).state G x (kwDeltaPlusOneRounds Δ C) u).color < Δ + 1 := by
    rcases Nat.eq_zero_or_pos Δ with rfl | hΔpos
    · simpa [kwDeltaPlusOneRounds, kwPhaseRounds] using (hlt₂ u).trans_le hM₁
    · have hmono : Monotone (kwBound Δ) := fun _ _ hab => Nat.div_le_div_right (by nlinarith)
      exact (hlt₂ u).trans_le ((hmono.iterate _ ((max_eq_right (by nlinarith)).subst hM₁)).trans
        (by simpa [kwPhaseRounds, hΔpos.ne'] using
          kwBound_iterate_le (Δ := Δ) (m := 64 * Δ ^ 2)))
  have hrun (w : V) :
      ((kwDeltaPlusOneColoring Δ C).run G x (kwDeltaPlusOneRounds Δ C + t) w).val =
        ((kwRawProto true Δ C).state G x (kwDeltaPlusOneRounds Δ C) w).color := by
    rw [kwDeltaPlusOneColoring, BroadcastProtocol.mapOutput_run]
    exact (congrArg (fun s => (Fin.clamp s.color Δ).val)
      (kwRawProto_state_add G true Δ C x t w)).trans
      ((Fin.val_clamp _ _).trans (Nat.min_eq_left (Nat.le_of_lt_succ (hlt w))))
  exact (G.isProperColoring_iff).2 fun u v huv h =>
    hprop₂ u v huv ((hrun u).symm.trans ((congrArg Fin.val h).trans (hrun v)))

/-- Step towards `#7505` (not the cited endpoint, after [Kuhn and Wattenhofer][KuhnWattenhofer2006],
§5, Corollary 5.2, pp. 12–13): construct a `SimpleGraph.Coloring` directly from
`kwDeltaPlusOneColoring Δ C` after `r ≥ kwDeltaPlusOneRounds Δ C` synchronous `LOCAL` rounds. -/
@[expose] def kwDeltaPlusOneGraphColoring {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hC : ∀ u, x u < C)
    {r : ℕ} (hr : kwDeltaPlusOneRounds Δ C ≤ r) :
    G.Coloring (Fin (Δ + 1)) :=
  SimpleGraph.Coloring.mk ((kwDeltaPlusOneColoring Δ C).run G x r) fun {_ _} huv =>
    (SimpleGraph.isProperColoring_iff G).1
      (kwDeltaPlusOneColoring_isProperColoring G hΔ hx hC hr) _ _ huv

end Correctness

end Cslib.Distributed.LocalGraph
