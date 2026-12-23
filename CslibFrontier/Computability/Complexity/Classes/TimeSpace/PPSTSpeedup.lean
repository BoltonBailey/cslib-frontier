/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup.Internal.ClockShift
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup.Internal.Completeness
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup.Internal.Soundness
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup.Internal.Verifier

/-!
# The PPST (1983) `Σ₄TIME` speedup for deterministic multitape Turing machines

Formalizes the `Σ₄TIME` deterministic speedup theorem of
[Paul, Pippenger, Szemerédi, and Trotter, FOCS 1983][PaulPippengerSzemerediTrotter1983]:
every deterministic multitape Turing machine running in time `t(n)` can be simulated in
four-quantifier (three-alternation) verifier-form time
`SigmaKTIME 4 encBits (fun n => n + t n / (Nat.logStar (t n) + 1))`:

* `Cslib.Complexity.PPST.DTIME_subset_SigmaFourTIME_div_logStar`:
  `DTIME encBits t ⊆ SigmaKTIME 4 encBits (fun n => n + t n / (Nat.logStar (t n) + 1))`.
* `Cslib.Complexity.PPST.DTIME_mul_logStar_subset_SigmaFourTIME_id`:
  `DTIME encBits (fun n => n * (Nat.logStar n + 1)) ⊆ SigmaKTIME 4 encBits id`
  (embedding into native `ATIME encBits id` via `Cslib.Complexity.SigmaKTIME_id_subset_ATIME`).

## Architecture

The internal development is decomposed into five privately imported submodules under
`CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup.Internal`:

* `ClockShift`: honest-time `Σ₄TIME` clocking (`mem_SigmaFourTIME_of_honest_time_le`) and
  shifted `3 * b`-bit input-window simulation (`localIntervalStepData_shift_iff`).
* `ScanLookup`: single-pass `streamFold_pair_final` scans (`findPosByVal`, `scanPosAt`,
  `scanPrevAt`), table/provider lookups (`fetchAt`, `lookupInTable`, `lookupProvider`), and
  shifted `3 * b`-bit input-window extraction (`extractXWin`).
* `Verifier`: `EpochView` encoding/decoder, local epoch checker (`checkLocalEpoch`), linear witness
  unpacking (`unpackPPST`), layered verifier (`ppstCore`/`ppstVerifier`), and honest-witness
  runtime budget (`ppstCore_inO`).
* `Soundness` and `Completeness`: canonical deterministic epoch views (`trueRun`, `trueSched`,
  `trueView`), local checker correctness, two-level soundness (`ppstVerifier_sound`), segregator
  parameter selection, and completeness (`ppstVerifier_complete_of_core`).

## References

* [W. J. Paul, N. Pippenger, E. Szemerédi, W. T. Trotter, *On Determinism Versus Non-Determinism
  and Related Problems*, FOCS 1983][PaulPippengerSzemerediTrotter1983]
* [J. Hopcroft, W. Paul, L. Valiant, *On Time Versus Space*][HopcroftPaulValiant1977]
-/

public section

namespace Cslib.Complexity.PPST

open _root_.Turing _root_.Turing.MultiTapeTM
open Cslib.Complexity

/-- **PPST (1983) `Σ₄TIME` speedup:** every language decided by a deterministic multitape Turing
machine in time `t(n)` belongs to the four-quantifier (three-alternation) verifier-form class
`SigmaKTIME 4 encBits` at bound `s(n) = n + t(n) / (Nat.logStar (t n) + 1)`
[Paul, Pippenger, Szemerédi, and Trotter, FOCS 1983][PaulPippengerSzemerediTrotter1983].

Compared with the paper's `DTIME(t(n) log* t(n)) ⊆ Σ₄TIME(t(n))` (equivalently
`DTIME(t(n)) ⊆ Σ₄TIME(t(n) / log* t(n))`) for time-constructible `t(n) ≥ n`, this theorem
requires no time-constructibility hypothesis on `t` because the existential witness supplies the
block parameters `b` and `q` directly and the verifier is clocked linearly in the encoded pair
length `|encProd encBits encBits (x, w)| = Θ(n + L)` via `mem_SigmaFourTIME_of_honest_time_le`
(which wraps `Cslib.Complexity.mem_SigmaKTIME_of_honest_time_le`), and it includes the explicit
`n +` term to absorb linear input reading without assuming `t(n) ≥ n`. Note the target model
caveat: `SigmaKTIME 4 encBits s` is a threshold-monotone 4-quantifier (3-alternation) verifier
class with externally quantified block length `L ≥ c * s(n) + c`, matching native
all-branches-halting `Σ₄`-ATM time `O(s(n))` only when `s(n) = n + t(n) / (Nat.logStar (t n) + 1)`
is time-constructible (for non-constructible `s`, `L` acts as a free unary clock); in Lean, only
the `s = id` bridge `Cslib.Complexity.SigmaKTIME_id_subset_ATIME` is currently formalized (see
`DTIME_mul_logStar_subset_SigmaFourTIME_id`). -/
theorem DTIME_subset_SigmaFourTIME_div_logStar {t : ℕ → ℕ} :
    DTIME encBits t ⊆ SigmaKTIME 4 encBits (fun n => n + t n / (Nat.logStar (t n) + 1)) := by
  intro A hA
  obtain ⟨cM, ⟨k, State, hfin, M, hM⟩, -⟩ := computableInO_indicator_of_mem_DTIME hA
  let _ : Finite State := hfin
  let _ : DecidableEq State := Classical.decEq State
  obtain ⟨Tcore, Score, hCore, Ccore, dScan, dLoc0, hCore_honest⟩ :=
    ppstCore_inO M (4 * Nat.card (Option State) + 40 * (k + 1) + 20)
  obtain ⟨K, hcomplete⟩ := ppstVerifier_complete_of_core M hM hCore_honest
  exact mem_SigmaFourTIME_of_honest_time_le (K := K) (hCore.comp unpackPPST_inO) hcomplete
    (fun x L u₁ _ hu₁ hall => ppstVerifier_sound M hM x L u₁ hu₁ hall)

/-- **PPST (1983) linear-log-star corollary:** `DTIME(n · (Nat.logStar n + 1)) ⊆ Σ₄TIME(n)`
(composing with `Cslib.Complexity.SigmaKTIME_id_subset_ATIME` lands in native
`ATIME encBits id`). -/
theorem DTIME_mul_logStar_subset_SigmaFourTIME_id :
    DTIME encBits (fun n => n * (Nat.logStar n + 1)) ⊆ SigmaKTIME 4 encBits id := by
  refine (DTIME_subset_SigmaFourTIME_div_logStar).trans ?_
  refine SigmaKTIME_mono_of_le_mul_add (C := 2) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.logStar_of_le_one]
  · have hls : Nat.logStar n + 1 ≤ Nat.logStar (n * (Nat.logStar n + 1)) + 1 :=
      Nat.add_le_add_right (Nat.logStar_mono (Nat.le_mul_of_pos_right n (Nat.succ_pos _))) 1
    have hdiv : n * (Nat.logStar n + 1) / (Nat.logStar (n * (Nat.logStar n + 1)) + 1) ≤ n := by
      have h1 := Nat.div_le_div_left (a := n * (Nat.logStar n + 1)) hls (Nat.succ_pos _)
      rw [Nat.mul_div_cancel _ (Nat.succ_pos _)] at h1
      exact h1
    simp only [id_eq]
    omega

end Cslib.Complexity.PPST
