/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Cone
public import CslibFrontier.Languages.Digital.DualRailLeakage
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# The data-dependent supply current of a WDDL netlist

A bound `I` on the data-dependent part of the supply current of a WDDL netlist, at every time, in
the form that the attenuation theorem `LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single`
takes as its input: two load currents, continuous in time, that differ by at most `I`.

**The current model** (declared). The netlist runs over cycles of period `T`. In cycle `k`, the
wires that rise `0 → 1` from the precharge phase to the evaluation phase each draw the charge
`C w * V` from the supply at voltage `V` (`Cslib.Digital.switchingCharge`, the charge of the
capacitive model of `Cslib.Digital.switchingEnergy`). The charge `Q k` of cycle `k` is drawn with
a declared pulse shape `p`, so the supply current is the pulse train
  `i (t) = ∑ k < K, Q k * p (t - k T)`
(`Cslib.Digital.pulseTrain`, `Cslib.Digital.Netlist.supplyCurrent`). This is the model
`I(t) = Σₖ f(HDₖ) p(t − kT)` of the leakage-source milestone of the side-channel issue, with the
switching-count function `f` replaced by the capacitive charge. In the declared model `p` has
integral `1`, so that `Q k` is the charge of the cycle; the bounds below do not use this. The
supply voltage `V` is a declared constant, the same for every cycle and every data value: a
supply droop that depends on the data is outside the model. Glitches and the arrival times of
the wires within a cycle are outside it too (one pulse shape for all wires): the settled-value
semantics of `Cslib.Digital.DualRail` has no timing, and the model is "glitch-free under
declared timing".

**The data-dependent part** of the current is the difference `i₀ (t) - i₁ (t)` of the currents of
two runs of the same netlist, with the same capacitances, voltage and pulse, from two data values
(two input sequences and initial states). In a WDDL netlist with valid dual-rail inputs and
state, exactly one rail of each pair rises in every cycle, so the charges of a cycle differ by at
most `∑ pairs |C p.t - C p.f| * V` (`Cslib.Digital.DualRailNetlist.abs_sub_switchingCharge_le_sum`).
Hence (`Cslib.Digital.DualRailNetlist.abs_sub_supplyCurrent_le_sum`)
  `|i₀ (t) - i₁ (t)| ≤ (∑ pairs |C p.t - C p.f| * V) * P`
whenever `P` bounds the overlap sum `∑ k < K, |p (t - k T)|`. A pulse that vanishes outside one
cycle `[0, T)` and is at most `P` in absolute value overlaps no other cycle's pulse, so the
overlap sum is at most `P` (`Cslib.Digital.sum_abs_comp_sub_mul_le_of_support`). With the
capacitances in a declared box `[Cmin, Cmax]` the bound is
`(number of pairs) * (Cmax - Cmin) * V * P`
(`Cslib.Digital.DualRailNetlist.abs_sub_supplyCurrent_le`). A continuous pulse gives a continuous
current (`Cslib.Digital.continuous_pulseTrain`), as the attenuation theorem needs; a rectangular
pulse is not continuous. The triangular pulse `Cslib.Digital.trianglePulse T` (width `T`, height
`2 / T`, area `1`) is continuous and has overlap sum at most `2 / T`
(`Cslib.Digital.sum_abs_trianglePulse_le`).

## Main definitions

* `Cslib.Digital.switchingCharge`, `Cslib.Digital.pulseTrain`,
  `Cslib.Digital.Netlist.supplyCurrent`, `Cslib.Digital.trianglePulse`.

## Main results

* `Cslib.Digital.DualRailNetlist.abs_sub_supplyCurrent_le_sum`: the data-dependent current, pair
  by pair.
* `Cslib.Digital.DualRailNetlist.abs_sub_supplyCurrent_le`: the data-dependent current, with the
  capacitances in a box.
* `Cslib.Digital.sum_abs_comp_sub_mul_le_of_support`: a pulse within one cycle does not overlap.

## References

* [K. Tiri, I. Verbauwhede, *A Logic Level Design Methodology for a Secure DPA Resistant ASIC or
  FPGA Implementation*, §4][TiriVerbauwhede2004]
-/

public section

namespace Cslib.Digital

open Finset

-- `@[expose]` only on the definitions that downstream callers unfold: `switchingCharge`,
-- `pulseTrain` and `Netlist.supplyCurrent` are unfolded by
-- `CslibFrontier.Languages.Digital.DualRailDeclared` (`toDeclared`).

/-- **The capacitive charge model** (declared): the charge drawn from the supply at voltage `V`
when the first `n` wires go from the values `before` to the values `after`, with load capacitance
`C w` on wire `w`: `C w * V` for every rising wire. -/
@[expose] def switchingCharge {K : Type*} [CommRing K] (C : ℕ → K) (V : K) (n : ℕ)
    (before after : List Bool) : K :=
  ∑ w ∈ risingWires n before after, C w * V

/-- **The pulse train**: the charges `Q k` of the cycles `k < K` of period `T`, each drawn with the
pulse shape `p`, as a current `∑ k < K, Q k * p (t - k T)` at time `t`. -/
@[expose] def pulseTrain (Q : ℕ → ℝ) (p : ℝ → ℝ) (T : ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range K, Q k * p (t - k * T)

/-- A pulse train with a continuous pulse shape is continuous. -/
theorem continuous_pulseTrain (Q : ℕ → ℝ) {p : ℝ → ℝ} (hp : Continuous p) (T : ℝ) (K : ℕ) :
    Continuous (pulseTrain Q p T K) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (hp.comp (continuous_sub_right _))

/-- **The difference of two pulse trains.** If the charges of every cycle differ by at most `q`
and the overlap sum `∑ k < K, |p (t - k T)|` is at most `P`, the two currents differ by at most
`q * P` at time `t`. -/
theorem abs_pulseTrain_sub_le {K : ℕ} {Q₀ Q₁ : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hQ : ∀ k < K, |Q₀ k - Q₁ k| ≤ q) {p : ℝ → ℝ} {T t P : ℝ}
    (hP : ∑ k ∈ range K, |p (t - k * T)| ≤ P) :
    |pulseTrain Q₀ p T K t - pulseTrain Q₁ p T K t| ≤ q * P := by
  rw [pulseTrain, pulseTrain, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range K, |Q₀ k * p (t - k * T) - Q₁ k * p (t - k * T)|
      ≤ ∑ k ∈ range K, q * |p (t - k * T)| := sum_le_sum fun k hk => by
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hQ k (mem_range.1 hk)) (abs_nonneg _)
    _ ≤ q * P := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hP hq

/-- **A pulse within one cycle does not overlap.** If the pulse shape `p` vanishes outside
`[0, T)` and `|p| ≤ P`, then at every time at most one cycle's pulse is nonzero, so the overlap
sum `∑ k < K, |p (t - k T)|` is at most `P`. For `T ≤ 0` the interval is empty and `p` is `0`. -/
theorem sum_abs_comp_sub_mul_le_of_support {p : ℝ → ℝ} {T P : ℝ}
    (hp : ∀ s, s < 0 ∨ T ≤ s → p s = 0) (hP : ∀ s, |p s| ≤ P) (K : ℕ) (t : ℝ) :
    ∑ k ∈ range K, |p (t - k * T)| ≤ P := by
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  rcases le_or_gt T 0 with hT | hT
  · rw [sum_eq_zero fun k _ => by
      rw [hp _ ((lt_or_ge (t - k * T) 0).imp_right hT.trans), abs_zero]]
    exact hP0
  -- only the cycle `⌊t / T⌋` can contribute
  have hone : ∀ k ∈ range K, |p (t - k * T)| ≠ 0 → k = ⌊t / T⌋₊ := by
    intro k _ hk
    by_contra hne
    have hin : 0 ≤ t - k * T ∧ t - k * T < T := by
      by_contra hin
      exact hk (by rw [hp _ (by simpa only [not_and_or, not_le, not_lt] using hin), abs_zero])
    refine hne (Nat.floor_eq_iff (div_nonneg ?_ hT.le) |>.2 ⟨?_, ?_⟩).symm
    · nlinarith [hin.1, Nat.cast_nonneg (α := ℝ) k]
    · rw [le_div_iff₀ hT]; linarith [hin.1]
    · rw [div_lt_iff₀ hT]; linarith [hin.2]
  rw [← sum_filter_of_ne hone]
  refine (sum_le_card_nsmul _ _ P fun k _ => hP _).trans ?_
  have hcard : (filter (fun k => k = ⌊t / T⌋₊) (range K)).card ≤ 1 :=
    card_le_one.2 fun a ha b hb => by
      rw [mem_filter] at ha hb
      rw [ha.2, hb.2]
  rw [nsmul_eq_mul]
  nlinarith [show ((filter (fun k => k = ⌊t / T⌋₊) (range K)).card : ℝ) ≤ 1 by
    exact_mod_cast hcard]

/-- **The triangular pulse** of width `T`, height `2 / T` and area `1`:
`2 / T * max 0 (1 - |2 s / T - 1|)`, which is `0` outside `[0, T]` when `T > 0`. -/
noncomputable def trianglePulse (T s : ℝ) : ℝ := 2 / T * max 0 (1 - |2 * s / T - 1|)

/-- The triangular pulse is continuous. -/
theorem continuous_trianglePulse (T : ℝ) : Continuous (trianglePulse T) := by
  unfold trianglePulse
  fun_prop

/-- **The overlap sum of the triangular pulse** of width `T > 0` is at most its height `2 / T`. -/
theorem sum_abs_trianglePulse_le {T : ℝ} (hT : 0 < T) (K : ℕ) (t : ℝ) :
    ∑ k ∈ range K, |trianglePulse T (t - k * T)| ≤ 2 / T := by
  refine sum_abs_comp_sub_mul_le_of_support (fun s hs => ?_) (fun s => ?_) K t
  · have h1 : 1 ≤ |2 * s / T - 1| := by
      rcases hs with hs | hs
      · have : 2 * s / T < 0 := div_neg_of_neg_of_pos (by linarith) hT
        rw [abs_of_neg (by linarith)]
        linarith
      · have : 2 ≤ 2 * s / T := by rw [le_div_iff₀ hT]; linarith
        rw [abs_of_nonneg (by linarith)]
        linarith
    rw [trianglePulse, max_eq_left (by linarith), mul_zero]
  · rw [trianglePulse, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (max_le zero_le_one (by linarith [abs_nonneg (2 * s / T - 1)]))

namespace Netlist

/-- **The supply current of a run** under the declared model: the run of the netlist `N` over the
inputs `us` from the state `x`, for `K` cycles of period `T`; in cycle `k` the wires that rise
from the precharge phase to the evaluation phase draw the charge `C w * V` each, with the pulse
shape `p`. -/
@[expose] noncomputable def supplyCurrent (N : Netlist) (C : ℕ → ℝ) (V : ℝ) (p : ℝ → ℝ) (T : ℝ)
    (K : ℕ) (us : ℕ → BitString N.inputs) (x : BitString N.regs) : ℝ → ℝ :=
  pulseTrain (fun k => switchingCharge C V N.signalCount N.precharge
    (N.signals (us k) (N.run us x k))) p T K

/-- With a continuous pulse shape, the supply current is continuous. -/
theorem continuous_supplyCurrent (N : Netlist) (C : ℕ → ℝ) (V : ℝ) {p : ℝ → ℝ}
    (hp : Continuous p) (T : ℝ) (K : ℕ) (us : ℕ → BitString N.inputs) (x : BitString N.regs) :
    Continuous (N.supplyCurrent C V p T K us x) :=
  continuous_pulseTrain _ hp T K

/-- Over no cycles the supply current is `0`. -/
@[simp] theorem supplyCurrent_zero (N : Netlist) (C : ℕ → ℝ) (V : ℝ) (p : ℝ → ℝ) (T : ℝ)
    (us : ℕ → BitString N.inputs) (x : BitString N.regs) : N.supplyCurrent C V p T 0 us x = 0 := by
  funext t
  simp [supplyCurrent, pulseTrain]

end Netlist

namespace DualRailNetlist

variable {D : DualRailNetlist}

/-- **Every state of a run of a WDDL netlist is valid**: the state of cycle `k` is a valid
dual-rail value when the first state and the inputs of the cycles before `k` are. -/
theorem stateValid_run (h : D.isWDDL = true) {us : ℕ → BitString D.netlist.inputs}
    {x : BitString D.netlist.regs} (hx : D.StateValid x) :
    ∀ k, (∀ j < k, D.InputsValid (us j)) → D.StateValid (D.netlist.run us x k)
  | 0, _ => hx
  | k + 1, hu => stateValid_step h (hu k k.lt_succ_self)
      (stateValid_run h hx k fun j hj => hu j (hj.trans k.lt_succ_self))

/-- **The data-dependent charge of a WDDL netlist, pair by pair**: between two valid dual-rail
data values, the charge drawn in the evaluation phase changes by at most `|C p.t - C p.f| * V`
summed over the pairs, in any ordered ring. -/
theorem abs_sub_switchingCharge_le_sum {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (h : D.isWDDL = true) {u u' : BitString D.netlist.inputs}
    {x x' : BitString D.netlist.regs} (hu : D.InputsValid u) (hx : D.StateValid x)
    (hu' : D.InputsValid u') (hx' : D.StateValid x') (C : ℕ → R) {V : R} (hV : 0 ≤ V) :
    |switchingCharge C V D.netlist.signalCount D.netlist.precharge (D.netlist.signals u x) -
        switchingCharge C V D.netlist.signalCount D.netlist.precharge
          (D.netlist.signals u' x')| ≤
      (D.pairs.map fun p => |C p.t - C p.f| * V).sum := by
  have hE (E : List Bool) : switchingCharge C V D.netlist.signalCount D.netlist.precharge E =
      switchingEnergy (fun w => C w * V) 1 D.netlist.signalCount D.netlist.precharge E := by
    simp [switchingCharge, switchingEnergy]
  rw [hE, hE]
  refine (abs_sub_switchingEnergy_le_sum h hu hx hu' hx' _ 1).trans_eq (congrArg List.sum ?_)
  refine List.map_congr_left fun p _ => ?_
  rw [one_pow, mul_one, ← sub_mul, abs_mul, abs_of_nonneg hV]

/-- **The data-dependent supply current of a WDDL netlist, pair by pair.** Two runs of a WDDL
netlist over `K` cycles, from valid dual-rail initial states and inputs valid in the cycles
`k < K` (the only ones the currents read), draw supply currents
(`Cslib.Digital.Netlist.supplyCurrent`) that differ at time `t` by at most
`(∑ pairs |C p.t - C p.f| * V) * P`, where `P` bounds the overlap sum
`∑ k < K, |p (t - k T)|` of the pulse shape. -/
theorem abs_sub_supplyCurrent_le_sum (h : D.isWDDL = true)
    {us us' : ℕ → BitString D.netlist.inputs} {x x' : BitString D.netlist.regs}
    {K : ℕ} (hu : ∀ k < K, D.InputsValid (us k)) (hx : D.StateValid x)
    (hu' : ∀ k < K, D.InputsValid (us' k)) (hx' : D.StateValid x') (C : ℕ → ℝ) {V : ℝ}
    (hV : 0 ≤ V) {p : ℝ → ℝ} {T t P : ℝ} (hP : ∑ k ∈ range K, |p (t - k * T)| ≤ P) :
    |D.netlist.supplyCurrent C V p T K us x t - D.netlist.supplyCurrent C V p T K us' x' t| ≤
      (D.pairs.map fun p => |C p.t - C p.f| * V).sum * P :=
  abs_pulseTrain_sub_le (List.sum_nonneg fun _ hc => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
      positivity)
    (fun k hk => abs_sub_switchingCharge_le_sum h (hu k hk)
      (stateValid_run h hx k fun j hj => hu j (hj.trans hk)) (hu' k hk)
      (stateValid_run h hx' k fun j hj => hu' j (hj.trans hk)) C hV) hP

/-- **The data-dependent supply current of a WDDL netlist.** With every load capacitance in the
declared box `[Cmin, Cmax]`, two runs of a WDDL netlist from valid dual-rail initial states and
inputs valid in the cycles `k < K` draw supply currents that differ at time `t` by at most
`(number of pairs) * (Cmax - Cmin) * V * P`, where `P` bounds the overlap sum of the pulse
shape. -/
theorem abs_sub_supplyCurrent_le (h : D.isWDDL = true)
    {us us' : ℕ → BitString D.netlist.inputs} {x x' : BitString D.netlist.regs}
    {K : ℕ} (hu : ∀ k < K, D.InputsValid (us k)) (hx : D.StateValid x)
    (hu' : ∀ k < K, D.InputsValid (us' k)) (hx' : D.StateValid x') {C : ℕ → ℝ} {Cmin Cmax : ℝ}
    (hC : ∀ w < D.netlist.signalCount, Cmin ≤ C w ∧ C w ≤ Cmax) {V : ℝ} (hV : 0 ≤ V)
    {p : ℝ → ℝ} {T t P : ℝ} (hP : ∑ k ∈ range K, |p (t - k * T)| ≤ P) :
    |D.netlist.supplyCurrent C V p T K us x t - D.netlist.supplyCurrent C V p T K us' x' t| ≤
      D.pairs.length * (Cmax - Cmin) * V * P := by
  have hP0 : 0 ≤ P := (sum_nonneg fun _ _ => abs_nonneg _).trans hP
  exact (abs_sub_supplyCurrent_le_sum h hu hx hu' hx' C hV hP).trans
    (mul_le_mul_of_nonneg_right (sum_abs_sub_mul_le_of_box h hC hV) hP0)

end DualRailNetlist

end Cslib.Digital
