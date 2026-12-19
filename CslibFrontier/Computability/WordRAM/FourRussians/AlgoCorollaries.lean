/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses
public import CslibFrontier.Computability.WordRAM.FourRussians.AlgoReduce
import CslibFrontier.Computability.WordRAM.FourRussians.Realize
import CslibFrontier.Computability.WordRAM.FourRussians.RealizeWitness
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic -- shake: keep
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Friendly `L = w` & Log-Space Four-Russians Corollaries and End-to-End Witness

Specializes the `n`-free Four-Russians reductions in
`CslibFrontier/Computability/WordRAM/FourRussians/AlgoReduce.lean` to friendly `logWidth` and
full-word (`L = w`) regimes, and instantiates an end-to-end witness for array popcount:

## Main definitions

* `Cslib.WordRAM.FourRussians.popcountFamily`: minimal `MixedOpFamily` containing
  `popcountBitOp` as a `FullWordFriendly` operation.

## Main results

* `Cslib.WordRAM.FourRussians.elimFriendly_space_execBounded`,
  `Cslib.WordRAM.FourRussians.elimFriendly_fullWord_execBounded`,
  `Cslib.WordRAM.FourRussians.elimFriendly_fullWord_of_space_le_time`,
  `Cslib.WordRAM.FourRussians.elimFriendly_fullWord_of_logTime`,
  `Cslib.WordRAM.FourRussians.elimFriendly_fullWord_execCodeDist`: `L = w` and `logWidth`
  space-bounded corollaries within `O_δ((max M 1)^δ)` extra words and build instructions.
* `Cslib.WordRAM.FourRussians.popcountBitOp_fullWordFriendly`: `FullWordFriendly` witness for
  `popcountBitOp`.
* `Cslib.WordRAM.FourRussians.arrayPopcount_standard`: live end-to-end standard Word-RAM witness
  computing array popcount in `n + 1 + C * (n + 1)^δ` space (`ExecBounded`) and `C * (n + 1)`
  instructions (`ExecBounded` and `Executes`) for `Cw`- and `δ`-dependent constants under
  `w ≤ logWidth Cw (n + 1)`, `wMin ≤ w`, `InputFits w input`, and `Fits w (n * w)`.

## Implementation notes

* `Cslib.WordRAM.FourRussians.exists_fits_sqrt` finds a word width `w ≥ wMin` with
  `Fits w (extra w + slack)` for any overhead bounded by `C_bd * (max M 1) ^ (1 / 2)` whenever
  `w ≤ logWidth 1 M`, shared by `AddressSpace.StateTransitionFriendly`, `ObliviousPopcountLog`, and
  `ObliviousPopcountFilter`.
* `Cslib.WordRAM.FourRussians.popcountFamily_op_eval` provides shared `capMixedOp` evaluation
  for the friendly `popcountBitOp` instruction of `popcountFamily`, used by the inline
  distributional check and by downstream `DataStructure/WordRAM/FourRussians` modules.
-/

public section

namespace Cslib.WordRAM.FourRussians

attribute [local grind =] Cslib.WordRAM.Data.set_regs_self Cslib.WordRAM.Data.set_regs_of_ne

open Cslib.WordRAM Cslib.Probability
open scoped ENNReal

/-! ## §1. Friendly `L = w` & Log-Space Corollaries -/

private theorem friendly_rpow_pair {C cMax val₁ val₂ w Cw M : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hw_log : w ≤ logWidth Cw M)
    (h0 : ((val₁ : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * 0) +
        (2 : ℝ) ^ ((min δ 1 / (max Cw 1 : ℕ)) * (w : ℝ))) ∧
      ((val₂ : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * 0) +
        (2 : ℝ) ^ ((min δ 1 / (max Cw 1 : ℕ)) * (w : ℝ)))) :
    ((val₁ : ℕ) : ℝ) ≤ ((3 * C : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ ∧
    ((val₂ : ℕ) : ℝ) ≤ ((3 * C : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ := by
  simp only [Nat.mul_zero, pow_zero] at h0
  exact ⟨bound_of_logWidth hδ hw_log h0.1, bound_of_logWidth hδ hw_log h0.2⟩

/-- Any overhead function bounded by `C_bd * (max M 1) ^ (1 / 2)` whenever `w ≤ logWidth 1 M`
admits a word width `w ≥ wMin` with `Fits w (extra w + slack)`. -/
theorem exists_fits_sqrt (wMin slack : ℕ) {C_bd : ℕ} {extra : ℕ → ℕ}
    (hbd : ∀ {w M : ℕ}, w ≤ logWidth 1 M →
      (extra w : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ)) :
    ∃ w, wMin ≤ w ∧ Fits w (extra w + slack) := by
  let k := wMin + C_bd + slack + 1
  let w := 2 * k
  have hw_log : w ≤ logWidth 1 (2 ^ w) := by
    simp [logWidth, Nat.log_pow (by decide : 1 < 2)]
  have hrpow : (max ((2 ^ w : ℕ) : ℝ) 1) ^ (1 / 2 : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    rw [max_eq_left h1, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) w,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (w : ℝ) * (1 / 2 : ℝ) = (k : ℝ) := by
      rw [show (w : ℝ) = 2 * (k : ℝ) by simp [w], mul_comm (2 : ℝ), mul_assoc,
        mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), mul_one]
    rw [hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hex_nat : extra w ≤ C_bd * 2 ^ k := by
    have h := hbd hw_log
    rw [hrpow, ← Nat.cast_mul] at h
    exact_mod_cast h
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have hlt : extra w + slack < 2 ^ k * 2 ^ k := by
    have h1 : (C_bd + 1) * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hpow : 2 ^ w = 2 ^ k * 2 ^ k := by rw [← pow_add, ← two_mul]
  exact ⟨w, by omega, show extra w + slack < 2 ^ w by rwa [hpow]⟩

/-- Friendly space-bounded corollary setting compatible-operation bit cap `Lc = 0` and friendly
bit cap `Lf = L` (with no restriction on `F.qCompat`): when `L ≤ logWidth Cw M`, extra space and
build time are `≤ C * (max M 1) ^ δ` (`Cw = 0` gives `logWidth 0 M = 0`, restricting this size
estimate to `L = 0`), while the execution clause has no `logWidth` guard and lifts
`capMixedCode 0 L c` whenever `max (aMax * L) wMin ≤ w` and `Fits w (M + extra L)`. -/
theorem elimFriendly_space_execBounded (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C : ℕ) (extra build : ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w L M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        max (aMax * L) wMin ≤ w → Fits w (M + extra L) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = 0 → d.regs ⟨r + 1, by omega⟩ = L →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode 0 L c) x y T →
        ∃ y', ExecBounded w (M + extra L) compiled d y' (K * T + build L) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  let ε : ℝ := min δ 1 / (max Cw 1 : ℕ)
  have hε : 0 < ε := div_pos (lt_min hδ zero_lt_one) (by exact_mod_cast (by omega : 0 < max Cw 1))
  obtain ⟨rAux, aMax, cMax, wMin, K, C, extra, build, compiled, hnw, _, hbd, hrun⟩ :=
    elimMixed_execBounded F c hε
  refine ⟨rAux, aMax, wMin, K, 3 * C, fun L => extra 0 L, fun L => build 0 L, compiled, hnw,
    fun hL_log => friendly_rpow_pair hδ hL_log (hbd 0 _),
    fun haw hfit hd hdr h0 hL hM hw hlt hge hex =>
      hrun haw hfit hd hdr h0 hL hM hw hlt hge hex⟩

private theorem elimMixed_widthOne_execBounded (F : MixedOpFamily)
    (h1 : ∀ j, FullWordFriendly (F.friendly j)) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lc Lf M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        max Lf wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode Lc Lf c) x y T →
        ∃ y', ExecBounded w (M + extra Lc Lf) compiled d y' (K * T + build Lc Lf) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  obtain ⟨L, haOne⟩ := F.exists_lowering_widthOne StorageBackend.wordAligned h1 hε
  obtain ⟨rAux, wMin, K', C, extra, build, compiled, hnw', _, hbd, hrun⟩ :=
    elimMixed_execBounded_of_lowering F c L
  refine ⟨rAux, L.cMax, wMin, K', C, extra, build, compiled, hnw', hbd, ?_⟩
  intro w Lc Lf M T x y d haw
  exact hrun (by simpa only [haOne, one_mul] using haw)

/-- Full-word (`Lc = 0`, `Lf = w`) specialization for any `MixedOpFamily` whose friendly
operations satisfy `FullWordFriendly`: under `w ≤ logWidth Cw M`, extra space and build time are
`≤ C * (max M 1) ^ δ` (`Cw = 0` gives `logWidth 0 M = 0`, restricting this extra-space/build
estimate to `w = 0`), while the execution clause has no `logWidth` guard and lifts
`capMixedCode 0 w c` whenever `wMin ≤ w` and `Fits w (M + extra w)`. -/
theorem elimFriendly_fullWord_execBounded (F : MixedOpFamily)
    (h1 : ∀ j, FullWordFriendly (F.friendly j)) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C : ℕ) (extra build : ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        wMin ≤ w → Fits w (M + extra w) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = 0 → d.regs ⟨r + 1, by omega⟩ = w →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode 0 w c) x y T →
        ∃ y', ExecBounded w (M + extra w) compiled d y' (K * T + build w) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  let ε : ℝ := min δ 1 / (max Cw 1 : ℕ)
  have hε : 0 < ε := div_pos (lt_min hδ zero_lt_one) (by exact_mod_cast (by omega : 0 < max Cw 1))
  obtain ⟨rAux, _, wMin, K, C, extra, build, compiled, hnw, hbd, hrun⟩ :=
    elimMixed_widthOne_execBounded F h1 c hε
  refine ⟨rAux, wMin, K, 3 * C, fun w => extra 0 w, fun w => build 0 w, compiled, hnw,
    fun hw_log => friendly_rpow_pair hδ hw_log (hbd 0 _),
    fun hw_min hfit hd hdr h0 hL hM hw hlt hge hex =>
      hrun (max_le le_rfl hw_min) hfit hd hdr h0 hL hM hw hlt hge hex⟩

private theorem fullWord_extra_le_rpow {cMax K C val M : ℕ} {ε δ w : ℝ}
    (h0 : ((val : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * 0) + (2 : ℝ) ^ (ε * w)))
    (hr : 1 + (2 : ℝ) ^ (ε * w) ≤ 3 * (max M 1 : ℝ) ^ δ) :
    ((val : ℕ) : ℝ) ≤ ((K + 3 * C : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ := by
  have h1' : ((val : ℕ) : ℝ) ≤ (C : ℝ) * (3 * (max M 1 : ℝ) ^ δ) := by
    simpa only [Nat.mul_zero, pow_zero] using
      h0.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have h2' : ((val : ℕ) : ℝ) ≤ (3 * (C : ℝ)) * (max M 1 : ℝ) ^ δ := by linarith
  exact h2'.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : 3 * C ≤ K + 3 * C)) (by positivity))

private theorem fullWord_build_le_time {cMax C b val T : ℕ} {ε w : ℝ}
    (h0 : ((b : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * 0) + (2 : ℝ) ^ (ε * w)))
    (hr : 1 + (2 : ℝ) ^ (ε * w) ≤ 3 * (max val 1 : ℝ) ^ (1 : ℝ)) (hval : val ≤ T) :
    b ≤ 3 * C * (T + 1) := by
  have hM1 : (max val 1 : ℝ) ^ (1 : ℝ) ≤ (T + 1 : ℝ) := by
    rw [Real.rpow_one]
    exact_mod_cast (by omega : max val 1 ≤ T + 1)
  have h1' : ((b : ℕ) : ℝ) ≤ ((3 * C * (T + 1) : ℕ) : ℝ) := by
    calc ((b : ℕ) : ℝ)
        ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * 0) + (2 : ℝ) ^ (ε * w)) := h0
      _ ≤ (C : ℝ) * (3 * (max val 1 : ℝ) ^ (1 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [Nat.mul_zero, pow_zero] using hr
      _ ≤ (C : ℝ) * (3 * (T + 1 : ℝ)) := by gcongr
      _ = ((3 * C * (T + 1) : ℕ) : ℝ) := by
          push_cast
          ring
  exact_mod_cast h1'

/-- Full-word (`Lc = 0`, `Lf = w`) corollary when working space `M ≤ T`: under `w ≤ logWidth Cw M`,
`wMin ≤ w`, `M ≤ T`, and `Fits w (M + extra w)`, extra space is `≤ C * (max M 1) ^ δ` and total
time is `≤ C * (T + 1)`. Both the extra-space estimate and the execution clause guard on
`w ≤ logWidth Cw M`, so `1 ≤ Cw` is the non-vacuous regime (`Cw = 0` restricts both to `w = 0`). -/
theorem elimFriendly_fullWord_of_space_le_time (F : MixedOpFamily)
    (h1 : ∀ j, FullWordFriendly (F.friendly j)) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin C : ℕ) (extra : ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        w ≤ logWidth Cw M → wMin ≤ w → M ≤ T → Fits w (M + extra w) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = 0 → d.regs ⟨r + 1, by omega⟩ = w →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode 0 w c) x y T →
        ∃ y', ExecBounded w (M + extra w) compiled d y' (C * (T + 1)) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  let ε : ℝ := min δ 1 / (max Cw 1 : ℕ)
  have hε : 0 < ε := div_pos (lt_min hδ zero_lt_one) (by exact_mod_cast (by omega : 0 < max Cw 1))
  obtain ⟨rAux, _, wMin, K, C, extra, build, compiled, hnw, hbd, hrun⟩ :=
    elimMixed_widthOne_execBounded F h1 c hε
  refine ⟨rAux, wMin, K + 3 * C, fun w => extra 0 w, compiled, hnw,
    fun hw_log => fullWord_extra_le_rpow (hbd 0 _).1 (two_pow_logWidth_rpow_le hδ hw_log), ?_⟩
  intro w M T x y d hw_log hw_min hMT hfit hd hdr h0 hL hM hw hlt hge hex
  have hε_le : ε ≤ 1 / (max Cw 1 : ℕ) :=
    div_le_div_of_nonneg_right (min_le_right δ 1) (by positivity)
  have h2w : (2 : ℝ) ^ (ε * (w : ℝ)) ≤
      (2 : ℝ) ^ ((min (1 : ℝ) 1 / (max Cw 1 : ℕ)) * (w : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by simpa only [min_self] using hε_le) (by positivity))
  have hb_nat : build 0 w ≤ 3 * C * (T + 1) :=
    fullWord_build_le_time (hbd 0 w).2
      ((add_le_add (le_refl (1 : ℝ)) h2w).trans
        (two_pow_logWidth_rpow_le (δ := 1) zero_lt_one hw_log))
      hMT
  obtain ⟨y', hy', hyr, hym⟩ :=
    hrun (max_le le_rfl hw_min) hfit hd hdr h0 hL hM hw hlt hge hex
  exact ⟨y', hy'.mono (by nlinarith), hyr, hym⟩

/-- Full-word (`Lc = 0`, `Lf = w`) corollary under `w ≤ logWidth Cw M` for extra space
(`≤ C * (max M 1) ^ δ`) and `w ≤ logWidth Ct T`, `wMin ≤ w`, `Fits w (M + extra w)` for total time
`≤ C * (T + 1)`: `Cw = 0` restricts only the extra-space estimate to `w = 0`, while `Ct = 0`
restricts the execution-time guard `w ≤ logWidth Ct T` to `w = 0`. -/
theorem elimFriendly_fullWord_of_logTime (F : MixedOpFamily)
    (h1 : ∀ j, FullWordFriendly (F.friendly j)) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (Cw Ct : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin C : ℕ) (extra : ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        w ≤ logWidth Ct T → wMin ≤ w → Fits w (M + extra w) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = 0 → d.regs ⟨r + 1, by omega⟩ = w →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixedCode 0 w c) x y T →
        ∃ y', ExecBounded w (M + extra w) compiled d y' (C * (T + 1)) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  let ε : ℝ := min (min δ 1 / (max Cw 1 : ℕ)) (1 / (max Ct 1 : ℕ))
  have hε : 0 < ε := lt_min (div_pos (lt_min hδ zero_lt_one)
    (by exact_mod_cast (by omega : 0 < max Cw 1)))
    (div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < max Ct 1)))
  obtain ⟨rAux, _, wMin, K, C, extra, build, compiled, hnw, hbd, hrun⟩ :=
    elimMixed_widthOne_execBounded F h1 c hε
  refine ⟨rAux, wMin, K + 3 * C, fun w => extra 0 w, compiled, hnw, ?_, ?_⟩
  · intro w M hwM
    have hεM : (2 : ℝ) ^ (ε * (w : ℝ)) ≤ (2 : ℝ) ^ ((min δ 1 / (max Cw 1 : ℕ)) * (w : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg w))
    exact fullWord_extra_le_rpow (hbd 0 w).1
      ((add_le_add_right hεM 1).trans (two_pow_logWidth_rpow_le hδ hwM))
  · intro w M T x y d hwT hw_min hfit hd hdr h0 hL hM hw hlt hge hex
    have hεT : (2 : ℝ) ^ (ε * (w : ℝ)) ≤ (2 : ℝ) ^ (((1 : ℝ) / (max Ct 1 : ℕ)) * (w : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg w))
    have hb_nat : build 0 w ≤ 3 * C * (T + 1) :=
      fullWord_build_le_time (hbd 0 w).2
        ((add_le_add_right hεT 1).trans
          (by simpa only [min_self] using two_pow_logWidth_rpow_le (δ := 1) zero_lt_one hwT))
        le_rfl
    obtain ⟨y', hy', hyr, hym⟩ :=
      hrun (max_le le_rfl hw_min) hfit hd hdr h0 hL hM hw hlt hge hex
    exact ⟨y', hy'.mono (by nlinarith), hyr, hym⟩

/-- Randomized full-word (`Lc = 0`, `Lf = w`) corollary via `elimMixed_execCodeDist_of_lowering`
when every friendly operation satisfies `FullWordFriendly`, guarding `opOk` operations and requiring
`w ≤ logWidth Cw M` for the `extra`/`build` estimates (`Cw = 0` restricts those estimates to
`w = 0`), while the distributional execution clause has no `logWidth` guard and applies whenever
`wMin ≤ w` and `Fits w (M + extra w)`. -/
theorem elimFriendly_fullWord_execCodeDist (F : MixedOpFamily)
    (h1 : ∀ j, FullWordFriendly (F.friendly j)) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C : ℕ) (extra build : ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ (Inv : Data r → Prop) {w M : ℕ} {x : Data r} {d : Data (r + (4 + rAux))}
        {μ : PMF (Data r)} {T : ℝ≥0∞},
        wMin ≤ w → Fits w (M + extra w) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = 0 → d.regs ⟨r + 1, by omega⟩ = w →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        (∀ a, M ≤ a → x.mem a = 0) →
        Inv x →
        (∀ z dst src v, Inv z → v ≤ z.regs src → Inv (z.set dst v)) →
        ∀ (opOk : Op (F.toBasis .standard (some 0) (some w)) r → Prop),
          Code.AllOps opOk (capMixedCode 0 w c) →
          (∀ o, opOk o → ∀ z y, Inv z → o.eval w z = some y → o.BoundedAccess M z ∧ Inv y) →
          ExecCodeDist w (capMixedCode 0 w c) x μ T →
          ∃ μ', ExecCodeDist w compiled d μ' ((K : ℝ≥0∞) * T + (build w : ℝ≥0∞)) ∧
            (μ'.map (projMixed M)) = μ := by
  let ε : ℝ := min δ 1 / (max Cw 1 : ℕ)
  have hε : 0 < ε := div_pos (lt_min hδ zero_lt_one) (by exact_mod_cast (by omega : 0 < max Cw 1))
  obtain ⟨L, haOne⟩ := F.exists_lowering_widthOne StorageBackend.wordAligned h1 hε
  obtain ⟨rAux, wMin, K', C, extra, build, compiled, hnw', _, hbd, hrun⟩ :=
    elimMixed_execCodeDist_of_lowering F c L
  refine ⟨rAux, wMin, K', 3 * C, fun w => extra 0 w, fun w => build 0 w, compiled, hnw',
    fun hwM => friendly_rpow_pair hδ hwM (hbd 0 _), ?_⟩
  intro Inv w M x d μ T hw_min hfit hd hdr h0 hL hM hw hlt hge hx_ge hIxs hIs opOk hCode hIo hcd
  obtain ⟨μ', hμ', hpmf, _⟩ := hrun Inv (by simpa only [haOne, one_mul] using max_le le_rfl hw_min)
    hfit hd hdr h0 hL hM hw hlt hge hx_ge hIxs hIs opOk hCode hIo hcd
  exact ⟨μ', hμ', hpmf⟩

/-! ## §2. End-to-End Witness (`popcountBitOp` & `arrayPopcount_standard`) -/

section

open Cslib.WordRAM.Realization Cslib.DataStructure

private structure PopChunkState where
  chunk : ℕ
  rem : ℕ
  acc : ℕ

private def popChunkEquiv : PopChunkState ≃ ℕ × ℕ × ℕ where
  toFun st := (st.chunk, st.rem, st.acc)
  invFun := fun (chunk, rem, acc) => ⟨chunk, rem, acc⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev popChunkEnc : PopChunkState ↪ (Fin 3 → ℕ) :=
  (WordEncoding.ofEquiv popChunkEquiv).encode

private theorem realizesBounded_popChunkInit (r : ℕ) :
    RealizesBounded .exact (fun p : ℕ × ℕ => (pure ⟨p.1 / (r + 1) + 1, p.2, 0⟩ :
        Memory.Prog PopChunkState))
      (WordEncoding.encode (α := ℕ × ℕ)) popChunkEnc
      (fun w p _ => Fits w (r + 1) ∧ Fits w (p.1 / (r + 1) + 1)) (fun _ _ => 0) := by
  realize
  · omega
  · exact h.2
  · exact h.1

private theorem realizesBounded_popChunkStep :
    RealizesBounded .exact
      (fun q : PopChunkState × ℕ =>
        (pure (⟨q.1.chunk, q.1.rem >>> q.1.chunk, q.1.acc + q.2⟩,
          q.1.chunk, q.1.rem &&& ((1 <<< q.1.chunk) - 1)) :
          Memory.Prog (PopChunkState × ℕ × ℕ)))
      (appendWords popChunkEnc (WordEncoding.encode (α := ℕ)))
      (appendWords popChunkEnc (WordEncoding.encode (α := ℕ × ℕ)))
      (fun w q _ => Fits w (1 <<< q.1.chunk) ∧ Fits w (q.1.acc + q.2)) (fun _ _ => 0) := by
  realize
  · rw [Nat.one_shiftLeft]
    exact Nat.one_le_two_pow
  · exact h.2
  · exact h.1

private theorem realizesBounded_popChunkFinish :
    RealizesBounded .exact (fun q : PopChunkState × ℕ => (pure (q.1.acc + q.2) : Memory.Prog ℕ))
      (appendWords popChunkEnc (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w q _ => Fits w (q.1.acc + q.2)) (fun _ _ => 0) := by
  realize
  exact h

/-- Dynamic chunking witnesses that `popcountBitOp` is `FullWordFriendly`. -/
theorem popcountBitOp_fullWordFriendly : FullWordFriendly popcountBitOp := by
  refine FriendlyAt.of_rounds ![popcountBitOp]
    (Fin.forall_fin_one.mpr popcountBitOp_lookupTableCompatible) fun r hr => ?_
  refine ⟨{
    m := r + 1
    s := 1
    w₀ := max (r + 1) 3
    State := PopChunkState
    stateWidth := 3
    stateEnc := popChunkEnc
    which := fun _ => 0
    init := fun p => pure ⟨p.1 / (r + 1) + 1, p.2, 0⟩
    step := fun _ q => pure (⟨q.1.chunk, q.1.rem >>> q.1.chunk, q.1.acc + q.2⟩,
      q.1.chunk, q.1.rem &&& ((1 <<< q.1.chunk) - 1))
    finish := fun q => pure (q.1.acc + q.2)
    initSafe := fun w p _ => Fits w (r + 1) ∧ Fits w (p.1 / (r + 1) + 1)
    stepSafe := fun _ w q _ => Fits w (1 <<< q.1.chunk) ∧ Fits w (q.1.acc + q.2)
    finishSafe := fun w q _ => Fits w (q.1.acc + q.2)
    realizes_init := realizesBounded_popChunkInit r
    realizes_step := fun _ => realizesBounded_popChunkStep
    realizes_finish := realizesBounded_popChunkFinish
    spec := fun L w x hw => ?_ }⟩
  let ch := L / (r + 1) + 1
  have hLw : L ≤ w := by omega
  have hch_lt : ch < w := by
    have hdiv : L / (r + 1) ≤ L / 2 := Nat.div_le_div_left (by omega) two_pos
    omega
  have hch_cap : ch ≤ L / r + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_left (Nat.le_succ r) hr) 1
  have hpc_le : popcountBitOp L x ≤ L := popcountBitOp_le L x
  have hL_fit : Fits w L := hLw.trans_lt Nat.lt_two_pow_self
  have hpow_fit : Fits w (1 <<< ch) := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right Nat.one_lt_two hch_lt
  refine ⟨fun j st ans => st.chunk = ch ∧ st.rem = x.val / 2 ^ (j * ch) ∧
      st.acc + ans + st.rem.bitIndices.length = popcountBitOp L x, ?_, ?_, ?_⟩
  · refine ⟨⟨(by omega : r + 1 ≤ w).trans_lt Nat.lt_two_pow_self,
      hch_lt.trans Nat.lt_two_pow_self⟩, rfl, rfl, ?_, ?_⟩
    · simp only [StateTransitionSpec.clientResult_pure, Nat.zero_mul, pow_zero, Nat.div_one]
    · simp only [StateTransitionSpec.clientResult_pure, Nat.zero_add, popcountBitOp]
  · intro j st ans ⟨hch, hrem, hsum⟩
    have hmod_eq : st.rem &&& ((1 <<< ch) - 1) = st.rem % 2 ^ ch := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    have hqx : st.rem &&& ((1 <<< ch) - 1) < 2 ^ ch :=
      hmod_eq ▸ Nat.mod_lt _ (Nat.two_pow_pos ch)
    refine ⟨⟨hch ▸ hpow_fit, (by omega : st.acc + ans ≤ L).trans_lt hL_fit⟩, rfl,
      ⟨ch, st.rem >>> ch, st.acc + ans⟩, ch, st.rem &&& ((1 <<< ch) - 1),
      by simp only [StateTransitionSpec.clientResult_pure, hch], hch_cap, hqx, ?_, rfl, ?_, ?_⟩
    · exact (popcountBitOp_le ch ⟨_, hqx⟩).trans_lt (hch_lt.trans Nat.lt_two_pow_self)
    · rw [Nat.shiftRight_eq_div_pow, hrem, Nat.div_div_eq_div_mul, ← pow_add, Nat.succ_mul]
    · have hsp := popcount_split ch st.rem
      simp only [Matrix.cons_val_zero, popcountBitOp, hmod_eq,
        Nat.shiftRight_eq_div_pow] at hsum ⊢
      omega
  · intro st ans ⟨_, hrem, hsum⟩
    have hzero : st.rem = 0 := hrem.trans <| Nat.div_eq_of_lt <|
      x.isLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.lt_mul_div_succ L (Nat.succ_pos r)).le)
    rw [hzero, Nat.bitIndices_zero, List.length_nil, Nat.add_zero] at hsum
    exact ⟨(by omega : st.acc + ans ≤ L).trans_lt hL_fit, rfl, hsum⟩

end

/-- Minimal `MixedOpFamily` containing only `popcountBitOp` as a friendly operation. -/
@[expose] def popcountFamily : MixedOpFamily where
  qCompat := 0
  qFriendly := 1
  compat := Fin.elim0
  friendly := ![popcountBitOp]
  compat_ok i := i.elim0
  friendly_ok := by
    exact Fin.forall_fin_one.mpr
      (FullWordFriendly.toLookupTableFriendly popcountBitOp_fullWordFriendly)

/-- Evaluating the friendly `popcountBitOp` instruction under `capMixedOp Lc Lf` when
`d.regs a0 = k ≤ Lf`, `d.regs a1 = v < 2 ^ k`, and `Fits w v.bitIndices.length`. -/
theorem popcountFamily_op_eval {Lc Lf w r k v : ℕ} {d : Data r}
    (dst a0 a1 : Fin r) (hk : k ≤ Lf) (h0 : d.regs a0 = k) (h1 : d.regs a1 = v)
    (hv : v < 2 ^ k) (hfit : Fits w v.bitIndices.length) :
    (capMixedOp Lc Lf (.alu (B := popcountFamily.toBasis .standard none none)
      (Sum.inr ⟨0, Nat.zero_lt_one⟩) dst ![a0, a1])).eval w d =
      some (d.set dst v.bitIndices.length) := by
  have hargs : d.regs ∘ ![a0, a1] = ![k, v] := funext fun i => by fin_cases i <;> assumption
  have hi : (popcountFamily.toBasis .standard (some Lc) (some Lf)).interp w
      (.inr ⟨0, Nat.zero_lt_one⟩) (d.regs ∘ ![a0, a1]) = some v.bitIndices.length :=
    (congrArg ((popcountFamily.toBasis .standard (some Lc) (some Lf)).interp w
      (.inr ⟨0, Nat.zero_lt_one⟩)) hargs).trans
      (extendBitOps_interp_inr_eq (fun _ hm => Option.some.inj hm ▸ hk) hv)
  exact Option.bind_eq_some_iff.mpr ⟨_, hi, Data.put_of_fits hfit⟩

private theorem exec_popcountFamily_alu {w M r v : ℕ} {d : Data r}
    (dst a0 a1 : Fin r) (h0 : d.regs a0 = w) (h1 : d.regs a1 = v) (hv : v < 2 ^ w)
    (hfit : Fits w v.bitIndices.length) :
    ExecBounded w M
      (capMixedCode 0 w (.op (.alu (B := popcountFamily.toBasis .standard none none)
        (Sum.inr ⟨0, Nat.zero_lt_one⟩)
        dst ![a0, a1])))
      d (d.set dst v.bitIndices.length) 1 :=
  ExecBounded.op trivial (popcountFamily_op_eval dst a0 a1 le_rfl h0 h1 hv hfit)

private theorem sum_map_bitIndices_le {w : ℕ} {input : List ℕ} (hif : InputFits w input) :
    ∀ l : List ℕ, (∀ v ∈ l, v ∈ input) →
      (l.map fun v => v.bitIndices.length).sum ≤ l.length * w := by
  intro l hl
  induction l with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have hv := hif.2 v (hl v List.mem_cons_self)
    have hpc : v.bitIndices.length ≤ w := popcountBitOp_le w ⟨v, hv⟩
    have hrest := ih fun z hz => hl z (List.mem_cons_of_mem v hz)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

section

open Cslib.WordRAM.Realization Cslib.DataStructure

private abbrev popWidthBasis : Basis :=
  popcountFamily.toWidthBasis (fun _ => 0) id monotone_const monotone_id

private def arrayPopcountStep : ℕ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (k, i, acc) => do
    let v ← Memory.read (i + 1)
    let c ← bitOpProg (popcountFamily.friendly ⟨0, Nat.zero_lt_one⟩) (k, v)
    pure (i + 1, acc + c)

private def arrayPopcountStepSafe (w : ℕ) : ℕ × (ℕ × ℕ) → Memory.State → Prop
  | (k, i, acc), s =>
    k ≤ w ∧ Fits w (i + 1) ∧ s.mem (i + 1) < 2 ^ k ∧ Fits w (acc + k)

private def arrayPopcountProg (k : ℕ) : Memory.Prog ℕ := do
  let n ← Memory.read 0
  let st ← iterate arrayPopcountStep k n (0, 0)
  pure st.2

private theorem one_le_memoryCost_arrayPopcountStep (p : ℕ × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (arrayPopcountStep p) s := by
  rcases p with ⟨k, i, acc⟩
  prog_cost [arrayPopcountStep]

private theorem realizesBounded_arrayPopcountStep :
    RealizesBounded popWidthBasis arrayPopcountStep
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ × ℕ))
      arrayPopcountStepSafe (fun _ _ => 0) := by
  realize [popcountFamily.baseHomWidth (fun _ => 0) id monotone_const monotone_id,
    popcountFamily.realizesBounded_widthFriendly ⟨0, Nat.zero_lt_one⟩
      (fun _ => 0) id monotone_const monotone_id]
  all_goals
    rcases d with ⟨k, i, acc⟩
    obtain ⟨hkw, hi, hv, hacc⟩ := h
    dsimp only
  · exact hi
  · exact ⟨fun _ hm => Option.some.inj hm ▸ hkw, hv,
      (popcountBitOp_le k ⟨s.mem (i + 1), hv⟩).trans_lt (hkw.trans_lt Nat.lt_two_pow_self)⟩
  · rw [clientResult_bitOpProg, dite_eq_left_of_eq_true (eq_true hv)]
    have hpc : popcountBitOp k ⟨s.mem (i + 1), hv⟩ ≤ k := popcountBitOp_le k ⟨s.mem (i + 1), hv⟩
    change Fits w (acc + popcountBitOp k ⟨s.mem (i + 1), hv⟩)
    exact (Nat.add_le_add_left hpc acc).trans_lt hacc

private theorem realizesBounded_arrayPopcountProg :
    RealizesBounded popWidthBasis arrayPopcountProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w k s => iterationSafe arrayPopcountStep arrayPopcountStepSafe w k (s.mem 0) (0, 0) s)
      (fun _ _ => 0) := by
  realize [popcountFamily.baseHomWidth (fun _ => 0) id monotone_const monotone_id,
    realizesBounded_arrayPopcountStep, one_le_memoryCost_arrayPopcountStep]
  exact h

private theorem arrayPopcountProg_spec {w : ℕ} {input : List ℕ}
    (hif : InputFits w input) (hfit_len : Fits w (input.length + 1))
    (hfit_sum : Fits w (input.length * w)) :
    let s := Memory.State.init input
    iterationSafe arrayPopcountStep arrayPopcountStepSafe w w (s.mem 0) (0, 0) s ∧
      Memory.FramedTriple w s (arrayPopcountProg w) (input.length + 1) ∅ fun res t =>
        res = (input.map fun v => v.bitIndices.length).sum ∧ t = s := by
  intro s
  have hmem0 : s.mem 0 = input.length := Data.init_mem_zero (r := 0) input
  have hfr : s.frontier = input.length + 1 := rfl
  obtain ⟨hsafe, hloop⟩ :
      iterationSafe arrayPopcountStep arrayPopcountStepSafe w w input.length (0, 0) s ∧
        Memory.FramedTriple w s (iterate arrayPopcountStep w input.length (0, 0))
          (1 * input.length) ∅ fun st t =>
            st = (input.length, (input.map fun v => v.bitIndices.length).sum) ∧ t = s := by
    refine Memory.FramedTriple.iterate
      (fun i st t => st = (i, ((input.take i).map fun v => v.bitIndices.length).sum) ∧ t = s)
      ⟨rfl, rfl⟩ (fun i hi st t ⟨hst, ht⟩ _ => ?_)
      (fun _ _ ⟨hst, ht⟩ _ => ⟨by simpa only [List.take_length] using hst, ht⟩)
    subst hst
    subst ht
    have hv_fit : input[i] < 2 ^ w := hif.2 input[i] (List.getElem_mem hi)
    have hmem_i : s.mem (i + 1) = input[i] := by
      change (Data.init (r := 0) input).mem (i + 1) = input[i]
      simp only [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some]
    have hsum_le := sum_map_bitIndices_le hif (input.take i) fun _ hv => List.mem_of_mem_take hv
    have hacc_le : ((input.take i).map fun v => v.bitIndices.length).sum + w ≤
        input.length * w := by stride_omega [hsum_le, List.length_take_le i input]
    refine ⟨⟨le_rfl, (Nat.succ_lt_succ hi).trans hfit_len, hmem_i.symm ▸ hv_fit,
      hacc_le.trans_lt hfit_sum⟩, ?_⟩
    have hbit := bitOpProg_spec (popcountFamily.friendly ⟨0, Nat.zero_lt_one⟩) w w input[i] s
    framed_triple [arrayPopcountStep, hmem_i]
    refine ⟨Prod.ext rfl ?_, rfl⟩
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hv_fit), List.take_succ_eq_append_getElem hi,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rfl
  refine ⟨hmem0.symm ▸ hsafe, ?_⟩
  framed_triple [arrayPopcountProg, hmem0]

private theorem arrayPopcount_execBounded :
    ∃ (r C : ℕ) (fr srcK out : Fin r)
      (c : Code (popcountFamily.toBasis .standard none none) r),
      srcK ≠ fr ∧
      ∀ {w : ℕ} {input : List ℕ} (x : Data r),
        InputFits w input → Fits w (input.length + 1) → Fits w (input.length * w) →
        x.Bounded w → x.regs fr = input.length + 1 → x.regs srcK = w →
        x.mem = (Data.init (r := 0) input).mem →
        ∃ y, ExecBounded w (input.length + 1) (capMixedCode 0 w c) x y
            ((C + 1) * (input.length + 2)) ∧
          y.regs out = (input.map fun v => v.bitIndices.length).sum := by
  obtain ⟨nScr, C, emit, he⟩ := realizesBounded_arrayPopcountProg
  obtain ⟨r, fr, src, tmp, hd, hf, hs⟩ := exists_standardPlacement 1 1 nScr
  obtain ⟨_, hrun⟩ := he fr src tmp tmp.injective hd hf hs
  let φ := popcountFamily.uncapWidthSim (fun _ => 0) id monotone_const monotone_id
  refine ⟨r, C, fr, src 0, tmp (Fin.castAdd (nScr + 1) 0), (emit fr src tmp).mapSimulates φ,
    hs 0, ?_⟩
  intro w input x hif hfit_len hfit_sum hxb hfr hsk hmem
  have hms₀ : memoryState fr x = Memory.State.init input := Memory.State.ext hmem hfr
  have hin : x.regs ∘ src = WordEncoding.encode w := by
    funext i
    rw [Fin.eq_zero i]
    exact hsk
  obtain ⟨hsafe, hft⟩ := arrayPopcountProg_spec hif hfit_len hfit_sum
  obtain ⟨hvh, hcost, _, hres, hst⟩ := framedTriple_iff_realization.mp hft
  obtain ⟨y, hy, hms, hout, _⟩ := hrun w w x hxb hin (hms₀.symm ▸ hsafe) (hms₀.symm ▸ hvh)
  rw [hms₀] at hy hms hout
  have hyfr : y.regs fr = input.length + 1 :=
    congrArg Memory.State.frontier (hms.trans ((clientState_width w _ _).trans hst))
  have hT : C * (memoryCost (arrayPopcountProg w) (Memory.State.init input) + 0 + 1) ≤
      (C + 1) * (input.length + 2) :=
    Nat.mul_le_mul (Nat.le_succ C) (by omega)
  exact ⟨y, popcountFamily.execBounded_capMixedCode_of_widthBasis
    ((hy.mono_bound hyfr.le).mono hT), (hout 0).trans ((clientResult_width w _ _).trans hres)⟩

end

private def arrayPopcountParamsTail {r : ℕ} (rAux : ℕ) (fr srcK : Fin r) :
    Code .standard (r + (4 + rAux)) :=
  let pLf : Fin (r + (4 + rAux)) := ⟨r + 1, by omega⟩
  let pM : Fin (r + (4 + rAux)) := ⟨r + 2, by omega⟩
  let pW : Fin (r + (4 + rAux)) := ⟨r + 3, by omega⟩
  .seq (.op (.const pW 1))
    (.seq (.op (Op.bin .add pM pM pW))
      (.seq (.op (Op.width pLf))
        (.seq (.op (.copy pW pLf))
          (.seq (.op (.copy (Fin.castAdd (4 + rAux) fr) pM))
            (.op (.copy (Fin.castAdd (4 + rAux) srcK) pLf))))))

private def arrayPopcountParamsCode {r : ℕ} (rAux : ℕ) (fr srcK : Fin r) :
    Code .standard (r + (4 + rAux)) :=
  .seq (.op (.load ⟨r + 2, by omega⟩ ⟨r, by omega⟩)) (arrayPopcountParamsTail rAux fr srcK)

private theorem arrayPopcountParams_execBounded {r rAux w : ℕ} {fr srcK : Fin r}
    {input : List ℕ} (hfs : srcK ≠ fr) (hw : 1 ≤ w)
    (hif : InputFits w input) (hfit_len : Fits w (input.length + 1)) :
    ∃ d : Data (r + (4 + rAux)),
      ExecBounded w (input.length + 1) (arrayPopcountParamsCode rAux fr srcK)
        (.init input) d 7 ∧
      d.Bounded w ∧
      d.regs (Fin.castAdd (4 + rAux) fr) = input.length + 1 ∧
      d.regs (Fin.castAdd (4 + rAux) srcK) = w ∧
      d.regs ⟨r, by omega⟩ = 0 ∧ d.regs ⟨r + 1, by omega⟩ = w ∧
      d.regs ⟨r + 2, by omega⟩ = input.length + 1 ∧ d.regs ⟨r + 3, by omega⟩ = w ∧
      d.mem = (Data.init (r := 0) input).mem := by
  have h1 : Fits w 1 := Nat.one_lt_two_pow_iff.mpr (by omega)
  have hfs_val : srcK.val ≠ fr.val := fun h => hfs (Fin.ext h)
  let s0 : Data (r + (4 + rAux)) := .init input
  let s1 := s0.set ⟨r + 2, by omega⟩ input.length
  have hload : ExecBounded w (input.length + 1)
      (.op (.load (B := .standard) ⟨r + 2, by omega⟩ ⟨r, by omega⟩)) s0 s1 1 := by
    simpa only [s0, s1, Data.init_regs, Data.init_mem_zero] using
      ExecBounded.load (B := .standard) (w := w) (L := input.length + 1)
        (x := s0) (d := ⟨r + 2, by omega⟩) (a := ⟨r, by omega⟩) (Nat.zero_lt_succ _)
  have htail : ∃ d, ExecWithin w (arrayPopcountParamsTail rAux fr srcK) s1 d 6 ∧
      d.regs (Fin.castAdd (4 + rAux) fr) = input.length + 1 ∧
      d.regs (Fin.castAdd (4 + rAux) srcK) = w ∧
      d.regs ⟨r, by omega⟩ = 0 ∧ d.regs ⟨r + 1, by omega⟩ = w ∧
      d.regs ⟨r + 2, by omega⟩ = input.length + 1 ∧ d.regs ⟨r + 3, by omega⟩ = w ∧
      d.mem = (Data.init (r := 0) input).mem := by
    wram_exec [arrayPopcountParamsTail, s1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> wram_simp [s1, s0, Data.init_regs]
  obtain ⟨d, hd, hpost⟩ := htail
  have hreg : IsRegOnlyCode (arrayPopcountParamsTail rAux fr srcK) := by
    simp only [arrayPopcountParamsTail, IsRegOnlyCode, IsRegOnlyOp, Op.bin, Op.width, and_self]
  have hex := hload.seq (ExecBounded.of_execWithin_regOnly hreg hd)
  exact ⟨d, hex, hex.bounded (Data.Bounded.init hif), hpost⟩

private theorem arrayPopcount_fits_extra {Cw C₀ n w ex : ℕ} (hw3 : 3 ≤ w)
    (hw_log : w ≤ logWidth Cw (n + 1))
    (hw_large : Cw * (Nat.log 2 (max (2 * C₀ ^ 2) 2) + 1) + 1 ≤ w)
    (hfit_sum : Fits w (n * w))
    (hbd : (ex : ℝ) ≤ (C₀ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :
    Fits w (n + 1 + ex) := by
  have hCw : 0 < Cw := by
    rcases Cw with _ | c
    · simp only [logWidth, Nat.zero_mul] at hw_log
      omega
    · exact Nat.succ_pos _
  have hlog : Nat.log 2 (max (2 * C₀ ^ 2) 2) < Nat.log 2 (n + 1) := by
    have h1 : Cw * (Nat.log 2 (max (2 * C₀ ^ 2) 2) + 1) < Cw * (Nat.log 2 (n + 1) + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (hw_large.trans hw_log)
    exact Nat.lt_sub_iff_add_lt.mpr (Nat.lt_of_mul_lt_mul_left h1)
  have hmax : max (2 * C₀ ^ 2) 2 < n + 1 := by
    by_contra hle
    exact absurd (Nat.log_mono_right (not_lt.mp hle)) (not_le_of_gt hlog)
  have he2 : (ex : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hsq_half : ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
        ((n + 1 : ℕ) : ℝ) :=
      (Real.rpow_add (by positivity : (0 : ℝ) < (n + 1 : ℕ)) _ _).symm.trans (by norm_num)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hbd 2).trans ?_
    rw [mul_pow, sq (((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)), hsq_half]
    exact_mod_cast (by nlinarith [le_max_left (2 * C₀ ^ 2) 2, le_max_right (2 * C₀ ^ 2) 2] :
      C₀ ^ 2 * (n + 1) ≤ n ^ 2)
  have he_le : ex ≤ n := by exact_mod_cast (sq_le_sq₀ (by positivity) (by positivity)).mp he2
  exact (by nlinarith [le_max_right (2 * C₀ ^ 2) 2] : n + 1 + ex ≤ n * w).trans_lt hfit_sum

/-- Live end-to-end standard Word-RAM realization of array popcount (`n = input.length`)
within `n + 1 + extra w` space (`extra w ≤ C * (max M 1) ^ δ` when `w ≤ logWidth Cw M`) and
`C * (n + 1)` instructions (`ExecBounded` and `Executes`), where `wMin`, `C`, and `extra`
depend on `Cw` and `δ`. Admissible executions require `w ≤ logWidth Cw (n + 1)`, the
threshold `wMin ≤ w`, fitting input words (`InputFits w input`), and `Fits w (n * w)`
(`n * w < 2 ^ w`), discharging table addressability `Fits w (n + 1 + extra w)` internally.
Non-vacuous `Cw` choices for the execution clause require `2 ≤ Cw`: for `Cw ≤ 1`,
`3 ≤ wMin ≤ w` and `w ≤ logWidth Cw (n + 1)` force `3 ≤ n` and
`2 ^ w ≤ 2 * n + 2 < 3 * n ≤ n * w`, contradicting `Fits w (n * w)` (the `Cw = 2` regime is
witnessed inline). -/
theorem arrayPopcount_standard (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rTot wMin C : ℕ) (extra : ℕ → ℕ) (out : Fin rTot) (code : Code .standard rTot),
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ (input : List ℕ) (w : ℕ),
        w ≤ logWidth Cw (input.length + 1) → wMin ≤ w →
        InputFits w input → Fits w (input.length * w) →
        ∃ y, ExecBounded w (input.length + 1 + extra w) code (.init input) y
            (C * (input.length + 1)) ∧
          y.regs out = (input.map fun v => v.bitIndices.length).sum ∧
          ∃ n ≤ C * (input.length + 1),
            Executes w (code.program out) (.init input)
              ((input.map fun v => v.bitIndices.length).sum) n := by
  have hff : ∀ j : Fin popcountFamily.qFriendly, FullWordFriendly (popcountFamily.friendly j) :=
    Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly
  let δ' : ℝ := min δ (1 / 2)
  obtain ⟨r, Cr, fr, srcK, outR, c₀, hfs, hc₀⟩ := arrayPopcount_execBounded
  obtain ⟨rAux, wMin₀, C₀, extra, compiled, _, hbd_ext, hrun⟩ :=
    elimFriendly_fullWord_of_space_le_time popcountFamily hff c₀ Cw (δ := δ')
      (lt_min hδ (by norm_num))
  let out : Fin (r + (4 + rAux)) := Fin.castAdd (4 + rAux) outR
  let fullCode : Code .standard (r + (4 + rAux)) :=
    .seq (arrayPopcountParamsCode rAux fr srcK) compiled
  let Ctot := (2 * Cr + 3) * C₀ + 8
  refine ⟨r + (4 + rAux),
    max 3 (max wMin₀ (Cw * (Nat.log 2 (max (2 * C₀ ^ 2) 2) + 1) + 1)),
    Ctot, extra, out, fullCode, ?_, ?_⟩
  · intro w M hw_log
    have hM1 : (1 : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ max M 1)
    have hC₀ : C₀ ≤ Ctot := (Nat.le_mul_of_pos_left C₀ (by omega)).trans (Nat.le_add_right _ 8)
    exact (hbd_ext hw_log).trans (mul_le_mul (by exact_mod_cast hC₀)
      (Real.rpow_le_rpow_of_exponent_le hM1 (min_le_left _ _))
      (by positivity) (by positivity))
  · intro input w hw_log hw_min hif hfit_sum
    have hw3 : 3 ≤ w := (le_max_left _ _).trans hw_min
    have hwm : wMin₀ ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans hw_min)
    have hw_large := (le_max_right _ _).trans ((le_max_right _ _).trans hw_min)
    have hbd_half : ((extra w : ℕ) : ℝ) ≤
        (C₀ : ℝ) * ((input.length + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have hm1 : (1 : ℝ) ≤ ((input.length + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left 1 input.length
      have hmax_eq : max ((input.length + 1 : ℕ) : ℝ) 1 = ((input.length + 1 : ℕ) : ℝ) :=
        max_eq_left hm1
      have hstep : (C₀ : ℝ) * max ((input.length + 1 : ℕ) : ℝ) 1 ^ δ' ≤
          (C₀ : ℝ) * ((input.length + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        rw [hmax_eq]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)) (Nat.cast_nonneg _)
      exact (hbd_ext hw_log).trans hstep
    have hfit_ext : Fits w (input.length + 1 + extra w) :=
      arrayPopcount_fits_extra hw3 hw_log hw_large hfit_sum hbd_half
    have hfit_len : Fits w (input.length + 1) := (Nat.le_add_right _ _).trans_lt hfit_ext
    obtain ⟨d, hd, hdbd, hdfr, hdsk, hdlc, hdlf, hdm, hdw, hdmem⟩ :=
      arrayPopcountParams_execBounded (rAux := rAux) hfs (by omega) hif hfit_len
    let x : Data r := ⟨fun i => d.regs (Fin.castAdd (4 + rAux) i), d.mem⟩
    obtain ⟨y, hy, hyOut⟩ := hc₀ x hif hfit_len hfit_sum ⟨fun _ => hdbd.1 _, hdbd.2⟩
      hdfr hdsk hdmem
    obtain ⟨y', hy', hy'r, _⟩ := hrun (T := (Cr + 1) * (input.length + 2)) hw_log hwm
      (by nlinarith) hfit_ext hdbd (fun _ => rfl) hdlc hdlf hdm hdw (fun _ _ => rfl)
      (fun addr haddr => hdmem ▸ Data.init_mem_of_length_lt (r := 0) (by omega)) hy
    obtain ⟨n, hn, hex⟩ := (hd.mono_bound (Nat.le_add_right _ _)).seq hy'
    have hmul : C₀ * ((Cr + 1) * (input.length + 2) + 1) ≤
        C₀ * ((2 * Cr + 3) * (input.length + 1)) :=
      Nat.mul_le_mul_left C₀ (by nlinarith)
    have hn_bound : 7 + C₀ * ((Cr + 1) * (input.length + 2) + 1) + 1 ≤
        Ctot * (input.length + 1) := by
      dsimp only [Ctot]
      rw [Nat.add_mul ((2 * Cr + 3) * C₀) 8 (input.length + 1),
        Nat.mul_comm (2 * Cr + 3) C₀, Nat.mul_assoc C₀ (2 * Cr + 3) (input.length + 1)]
      omega
    have hout : y'.regs out = _ := (hy'r outR).trans hyOut
    exact ⟨y', ⟨n, by omega, hex⟩, hout, n + 1, by omega, hout ▸ hex.executes out⟩

/-! ## Inline Non-Vacuous Sanity Checks -/

private def acTestInitData (rAux w M Lf : ℕ) : Data (2 + (4 + rAux)) where
  regs i :=
    if i.val = 0 then 5 else if i.val = 1 then Lf else if i.val = 2 then 0
    else if i.val = 3 then Lf else if i.val = 4 then M else if i.val = 5 then w else 0
  mem a := if a = 0 then 7 else 0

private theorem acTestInit_ok {rAux w Lf : ℕ} (hw : 4 ≤ w) (hLf : Lf ≤ w) :
    let M := 2 ^ (w - 1)
    w ≤ logWidth 1 M ∧ 2 ^ w = M + M ∧ (acTestInitData rAux w M Lf).Bounded w ∧
      ∀ a, M ≤ a → (if a = 0 then 7 else 0) = 0 := by
  intro M
  have h16 : ∀ n < 16, Fits w n := fun n hn => hn.trans_le (Nat.pow_le_pow_right two_pos hw)
  have hM : M < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  refine ⟨by simp only [M, logWidth, Nat.log_pow Nat.one_lt_two, one_mul]
             omega,
    by rw [← two_mul, ← pow_succ']
       exact congrArg (2 ^ ·) (by omega),
    ⟨fun _ => by
      dsimp only [acTestInitData]
      split_ifs <;> first
        | exact Nat.lt_two_pow_self
        | exact hLf.trans_lt Nat.lt_two_pow_self
        | exact hM
        | exact h16 _ (by decide),
     fun _ => by
      dsimp only [acTestInitData]
      split_ifs <;> exact h16 _ (by decide)⟩,
    fun _ ha => ite_eq_right_iff.mpr fun h0 =>
      absurd (h0 ▸ ha) (Nat.not_le_of_gt (Nat.two_pow_pos (w - 1)))⟩

private example :
    (0 : ℕ).bitIndices.length = 0 ∧ (13 : ℕ).bitIndices.length = 3 ∧
      (255 : ℕ).bitIndices.length = 8 ∧
      popcountBitOp 4 ⟨13, by decide⟩ = (13 : ℕ).bitIndices.length ∧
      popcountBitOp 4 ⟨13, by decide⟩ ≤ 4 ∧
      (1 : ℝ) + (2 : ℝ) ^ ((min (1 / 2 : ℝ) 1 / (max 2 1 : ℕ)) * (4 : ℝ)) ≤
        3 * (max 4 1 : ℝ) ^ (1 / 2 : ℝ) ∧
      ∃ (rAux : ℕ) (compiled : Code .standard (2 + (4 + rAux))), ¬compiled.ReadsWidth :=
  ⟨by decide, by decide, by decide, rfl, popcountBitOp_le 4 ⟨13, by decide⟩,
    two_pow_logWidth_rpow_le (L := 4) (Cw := 2) (M := 4) (δ := 1 / 2) (by norm_num) (by decide),
    match elimFriendly_fullWord_of_logTime popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly)
      (.op (.alu (.inr (0 : Fin (0 + 1))) 0 ![1, 0])) 1 1 (by norm_num : (0 : ℝ) < 1 / 2) with
    | ⟨rAux, _, _, _, compiled, hnw, _, _⟩ => ⟨rAux, compiled, hnw id⟩⟩

private example :
    ∃ (rAux aMax wMin K C : ℕ) (extra build : ℕ → ℕ) (compiled : Code .standard (2 + (4 + rAux))),
      ¬compiled.ReadsWidth ∧
      let w := max (max 4 wMin) (max (aMax * 3) (extra 3 + 2))
      let M := 2 ^ (w - 1)
      let d := acTestInitData rAux w M 3
      ((extra 3 : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) ∧
      ((build 3 : ℕ) : ℝ) ≤ (C : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) ∧
      ∃ y', ExecBounded w (M + extra 3) compiled d y' (K * 1 + build 3) ∧
        y'.regs (Fin.castAdd (4 + rAux) 0) = 2 ∧ y'.mem 0 = 7 ∧ y' ≠ d := by
  let c : Code (popcountFamily.toBasis .standard none none) 2 :=
    .op (.alu (.inr (0 : Fin (0 + 1))) 0 ![1, 0])
  obtain ⟨rAux, aMax, wMin, K, C, extra, build, compiled, hnw, hbd, hrun⟩ :=
    elimFriendly_space_execBounded popcountFamily c 1 (by norm_num : (0 : ℝ) < 1 / 2)
  let w := max (max 4 wMin) (max (aMax * 3) (extra 3 + 2))
  let M := 2 ^ (w - 1)
  have hw4 : 4 ≤ w := (le_max_left 4 wMin).trans (le_max_left _ _)
  have hlt16 : ∀ n < 16, Fits w n := fun n hn =>
    lt_of_lt_of_le hn (Nat.pow_le_pow_right two_pos hw4)
  obtain ⟨hw_log, hpow, hdb, hge0⟩ := acTestInit_ok (rAux := rAux) (Lf := 3) hw4 (by omega)
  have hw_pow : w - 1 < M := Nat.lt_two_pow_self
  let x : Data 2 := ⟨![5, 3], fun a => if a = 0 then 7 else 0⟩
  have hargs : x.regs ∘ ![1, 0] = ![3, 5] := funext fun i => by fin_cases i <;> rfl
  have hex : ExecBounded w M (capMixedCode 0 3 c) x (x.set 0 2) 1 :=
    .alu (by
      simp only [popcountFamily, MixedOpFamily.toBasis, extendBitOps, hargs]
      decide) (hlt16 2 (by decide))
  obtain ⟨he, hb⟩ := hbd (L := 3) (M := M) ((by omega : 3 ≤ w).trans hw_log)
  obtain ⟨y', hy', hyr, hym⟩ := hrun
    (max_le ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right 4 wMin).trans (le_max_left _ _)))
    (show M + extra 3 < 2 ^ w by omega) hdb (fun i => by fin_cases i <;> rfl) rfl rfl rfl rfl
    (fun _ _ => rfl) hge0 hex
  exact ⟨rAux, aMax, wMin, K, C, extra, build, compiled, hnw id, he, hb, y', hy', hyr 0,
    hym 0 (by omega), fun heq => absurd ((hyr 0).symm.trans (congrArg
      (fun z : Data _ => z.regs (Fin.castAdd (4 + rAux) 0)) heq)) (by decide : (2 : ℕ) ≠ 5)⟩

private example :
    ∃ (rTot C w m : ℕ) (extra : ℕ → ℕ) (out : Fin rTot) (code : Code .standard rTot),
      0 < m ∧ ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ∧
      (∃ y, ExecBounded w (m + 1 + extra w) code (.init (List.replicate m 5)) y (C * (m + 1)) ∧
        y.regs out = 2 * m) ∧
      ∃ n ≤ C * (m + 1), Executes w (code.program out) (.init (List.replicate m 5)) (2 * m) n := by
  obtain ⟨rTot, wMin, C, extra, out, code, hbd, hrun⟩ :=
    arrayPopcount_standard 2 (δ := 1 / 2) (by norm_num)
  let k := max 3 wMin
  let w := 2 * k
  let m := 2 ^ k
  have hk3 : 3 ≤ k := le_max_left 3 wMin
  have h2k : ∀ t, 3 ≤ t → 2 * t < 2 ^ t := fun t ht => by
    induction t with
    | zero => omega
    | succ n ih =>
      rcases le_or_gt 3 n with hn | hn
      · have := ih hn
        rw [pow_succ']
        omega
      · have : n = 2 := by omega
        subst this
        decide
  have hlog : w ≤ logWidth 2 (m + 1) := by
    have hk_log : k ≤ Nat.log 2 (m + 1) :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (Nat.succ_ne_zero m)).mpr (Nat.le_succ m)
    dsimp only [logWidth, w]
    omega
  have hw_m : wMin ≤ w := (le_max_right 3 wMin).trans (by omega)
  have hfit_sum : Fits w (m * w) := by
    refine (Nat.mul_lt_mul_of_pos_left (h2k k hk3) (Nat.two_pow_pos k)).trans_eq ?_
    dsimp only [m, w]
    rw [← pow_add, ← two_mul]
  have hmw : Fits w m := by
    dsimp only [m, w]
    exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hif : InputFits w (List.replicate m 5) := by
    refine ⟨by simpa only [List.length_replicate] using hmw, fun v hv => ?_⟩
    rw [(List.mem_replicate.mp hv).2]
    dsimp only [w]
    exact (by decide : 5 < 2 ^ 6).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have he : ((extra w : ℕ) : ℝ) ≤ (C : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    have hmax_eq : max ((m + 1 : ℕ) : ℝ) 1 = ((m + 1 : ℕ) : ℝ) :=
      max_eq_left (by exact_mod_cast Nat.le_add_left 1 m)
    exact (hbd hlog).trans_eq (by rw [hmax_eq])
  have hsum : ((List.replicate m 5).map fun v => v.bitIndices.length).sum = 2 * m := by
    rw [List.map_replicate, (by decide : (5 : ℕ).bitIndices.length = 2), List.sum_replicate,
      smul_eq_mul, mul_comm]
  obtain ⟨y, hy, hyr, n, hn, hex⟩ := hrun (List.replicate m 5) w
    (by simpa only [List.length_replicate] using hlog) hw_m hif
    (by simpa only [List.length_replicate] using hfit_sum)
  exact ⟨rTot, C, w, m, extra, out, code, Nat.two_pow_pos k, he,
    ⟨y, by simpa only [List.length_replicate] using hy, hyr.trans hsum⟩,
    n, by simpa only [List.length_replicate] using hn, hsum ▸ hex⟩

private example :
    ∃ (rAux wMin K C : ℕ) (build : ℕ → ℕ) (compiled : Code .standard (2 + (4 + rAux))),
      ¬compiled.ReadsWidth ∧
      let w := max (max 6 wMin) (2 * C + 1)
      let M := 2 ^ (w - 1)
      let x : Data 2 := ⟨![5, w], fun a => if a = 0 then 7 else 0⟩
      ∃ μ', ExecCodeDist w compiled (acTestInitData rAux w M w) μ' (K * 1 + build w) ∧
        μ'.map (projMixed M) = PMF.pure (x.set 0 2) ∧ (x.set 0 2).mem 0 = 7 ∧
        (x.set 0 2).regs 0 ≠ x.regs 0 := by
  let op0 : Op (popcountFamily.toBasis .standard none none) 2 :=
    .alu (.inr (0 : Fin (0 + 1))) 0 ![1, 0]
  obtain ⟨rAux, wMin, K, C, extra, build, compiled, hnw2, hbd, hrun⟩ :=
    elimFriendly_fullWord_execCodeDist popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) (.op op0) 1
      (by norm_num : (0 : ℝ) < 1 / 2)
  let w := max (max 6 wMin) (2 * C + 1)
  let M := 2 ^ (w - 1)
  let x : Data 2 := ⟨![5, w], fun a => if a = 0 then 7 else 0⟩
  have h6 : 6 ≤ w := (le_max_left 6 wMin).trans (le_max_left _ _)
  have h01 : ∀ n < 16, Fits w n := fun n hn =>
    hn.trans_le (Nat.pow_le_pow_right two_pos (by omega : 4 ≤ w))
  obtain ⟨hw_log, h2M, hdb, hge0⟩ := acTestInit_ok (rAux := rAux) (Lf := w) (by omega) le_rfl
  obtain ⟨he, _⟩ := hbd hw_log
  have hsq : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = M :=
    (Real.rpow_add (by positivity : (0 : ℝ) < M) _ _).symm.trans (by norm_num)
  have hcm : C ^ 2 < M := (Nat.pow_lt_pow_left Nat.lt_two_pow_self two_ne_zero).trans_le
    (pow_mul 2 C 2 ▸ Nat.pow_le_pow_right two_pos (by omega))
  have hrp : 0 < (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hex_lt : extra w < M := Nat.cast_lt.mp <| he.trans_lt <| by
    rw [max_eq_left (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ M))]
    nlinarith [show (C : ℝ) ^ 2 < M by exact_mod_cast hcm]
  obtain ⟨μ', hμ', hmap⟩ := hrun (fun z => z.regs 0 < w + 1 ∧ z.regs 1 < w + 1) (M := M) (x := x)
    (d := acTestInitData rAux w M w) (μ := PMF.pure (x.set 0 2)) (T := 1)
    ((le_max_right 6 wMin).trans (le_max_left _ _))
    (show M + extra w < 2 ^ w by omega) hdb
    (fun i => by fin_cases i <;> rfl) rfl rfl rfl rfl (fun _ _ => rfl) hge0 hge0
    ⟨show 5 < w + 1 by omega, show w < w + 1 by omega⟩
    (fun z dst src v ⟨h0, h1⟩ hv => by
      have hv' : v < w + 1 := hv.trans_lt (by fin_cases src <;> assumption)
      grind)
    (· = .alu (.inr (0 : Fin (0 + 1))) 0 ![1, 0]) rfl
    (by
      rintro _ rfl z y ⟨_, hz1⟩ ho
      obtain ⟨v, hv, hp⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨_, hx, hv'⟩ := extendBitOps_interp_inr_eq_some.mp hv
      obtain ⟨_, rfl⟩ := Data.put_eq_some.mp hp
      have hle : v ≤ z.regs 1 := hv' ▸ popcountBitOp_le (z.regs 1) ⟨z.regs 0, hx⟩
      exact ⟨trivial, by grind, by grind⟩)
    (by
      simpa only [Nat.cast_one] using (ExecCodeDist.of_execWithin (exec_popcountFamily_alu
        (w := w) (M := M) (d := x) (v := 5) 0 1 0 rfl rfl (h01 5 (by decide))
        (h01 2 (by decide))).toExecWithin :
        ExecCodeDist w (capMixedCode 0 w (.op op0)) x (PMF.pure (x.set 0 2)) ((1 : ℕ) : ℝ≥0∞)))
  exact ⟨rAux, wMin, K, C, build, compiled, hnw2 id, μ', hμ', hmap, rfl,
    show (2 : ℕ) ≠ 5 by decide⟩

end Cslib.WordRAM.FourRussians
