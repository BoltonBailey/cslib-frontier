/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ReturnRatio
public import CslibFrontier.Languages.Electrical.NetlistTolerance

/-!
# The return ratio of a controlled source over an interval of its gain

`Cslib.Electrical.Netlist.returnRatio` names a loop by a controlled source (a `G` or `E` element)
and breaks it there: the loop netlist (`Cslib.Electrical.Netlist.loopNetlist`) replaces that
source by an independent source of value `0` and keeps only its control nodes, and the return
ratio is the gain `k` of the source times a transfer function of the loop netlist. The value `k`
appears nowhere else. So changing it to `v` changes neither the loop netlist nor its probe, an
accepted loop certificate stays accepted, and the return ratio scales by `v / k`.

This is what makes the gain-interval checks of
`CslibFrontier.Algorithms.LinearAlgebra.MarginCertificate` statements about circuits. For an op-amp
macromodel whose open loop is a transconductance `G1` into an impedance, the gain–bandwidth
product and the DC gain are proportional to the value of `G1`; a phase margin checked once on
`K L₀` for `K ∈ [κ₁, κ₂]` then holds for the return ratio of **every** netlist obtained by giving
`G1` a rational value in `[κ₁ k, κ₂ k]`, each read with the same certificate.

## Main definitions

* `Cslib.Electrical.Netlist.withBranchValue`: the netlist with the value of one branch changed
  (`Cslib.Electrical.Element.withValue`).

## Main results

* `Cslib.Electrical.Netlist.loopNetlist_withBranchValue`, `loopProbe_withBranchValue`,
  `loopGain_withBranchValue`: the loop does not depend on the gain of the source that breaks it.
* `Cslib.Electrical.LoopCert.check_withBranchValue`: an accepted loop certificate is accepted for
  every gain.
* `Cslib.Electrical.Netlist.returnRatio_withBranchValue`: `k T_v = v T_k`.
* `Cslib.Electrical.LoopCert.phaseMargin_withBranchValue`: a phase margin checked over a gain
  interval holds for the return ratio of every netlist of the interval.
-/

public section

open Complex Cslib.LinearAlgebra

namespace Cslib.Electrical

namespace Element

/-- Opening a loop at a controlled source does not depend on its gain. -/
private theorem openLoop_withValue {e : Element} (h : e.isControlled = true) (v : ℚ) (k : ℕ) :
    (e.withValue v).openLoop k = e.openLoop k := by
  cases e <;> simp_all [isControlled, withValue, openLoop]

/-- The gain of a controlled source with its value set to `v` is `v`. -/
private theorem gain_withValue {e : Element} (h : e.isControlled = true) (v : ℚ) :
    (e.withValue v).gain = v := by
  cases e <;> simp_all [isControlled, withValue, gain]

/-- Setting the value keeps an element controlled (or not). -/
private theorem isControlled_withValue (e : Element) (v : ℚ) :
    (e.withValue v).isControlled = e.isControlled := by
  cases e <;> rfl

/-- The well-formedness of a controlled source does not depend on its gain. -/
private theorem check_withValue {e : Element} (h : e.isControlled = true) (v : ℚ) (n m : ℕ) :
    (e.withValue v).check n m = e.check n m := by
  cases e <;> simp_all [isControlled, withValue, check]

end Element

namespace Netlist

variable (c : Netlist) (b : ℕ) (v : ℚ)

/-- The netlist `c` with the value of branch `b` set to `v`; nothing else changes. -/
@[expose] def withBranchValue : Netlist :=
  { c with branches := c.branches.modify b fun br => { br with elem := br.elem.withValue v } }

variable {c b}

/-- The branch `b` of `c.withBranchValue b v` is that of `c` with the value `v`. -/
theorem branch_withBranchValue (hb : b < c.branches.length) :
    (c.withBranchValue b v).branch b =
      { c.branch b with elem := (c.branch b).elem.withValue v } := by
  simp [withBranchValue, branch, List.getD_eq_getElem?_getD, hb]

private theorem openBranches_modify (k : ℕ) :
    ∀ (b : ℕ) (brs : List Branch), (∀ br ∈ brs[b]?, br.elem.isControlled = true) →
      openBranches k b (brs.modify b fun br => { br with elem := br.elem.withValue v }) =
        openBranches k b brs
  | _, [], _ => by simp
  | 0, br :: brs, h => by
    simp only [List.modify_zero_cons, openBranches,
      Element.openLoop_withValue (h br (by simp)) v k]
  | b + 1, br :: brs, h => by
    simp only [List.modify_succ_cons, openBranches]
    rw [openBranches_modify k b brs (by simpa using h)]

/-- **The loop netlist does not depend on the gain of the source that breaks it.** -/
theorem loopNetlist_withBranchValue (h : (c.branch b).elem.isControlled = true) :
    (c.withBranchValue b v).loopNetlist b = c.loopNetlist b := by
  simp only [loopNetlist, withBranchValue, Netlist.mk.injEq, true_and]
  refine openBranches_modify v _ b c.branches fun br hbr => ?_
  rw [Option.mem_def] at hbr
  simp only [branch, List.getD_eq_getElem?_getD, hbr, Option.getD_some] at h
  exact h

private theorem lt_length_of_isControlled (h : (c.branch b).elem.isControlled = true) :
    b < c.branches.length := by
  by_contra hb
  have hnone : c.branches[b]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hb)
  simp only [branch, List.getD_eq_getElem?_getD, hnone, Option.getD_none] at h
  exact Bool.false_ne_true (Eq.trans (by rfl : (default : Branch).elem.isControlled = false).symm h)

/-- The probe of the loop does not depend on the gain. -/
theorem loopProbe_withBranchValue (c : Netlist) (b : ℕ) (v : ℚ) :
    (c.withBranchValue b v).loopProbe b = c.loopProbe b := by
  by_cases hb : b < c.branches.length
  · simp [loopProbe, branch_withBranchValue v hb,
      (Element.stamp_ports_withValue _ v).1, (Element.stamp_ports_withValue _ v).2.1]
  · simp [loopProbe, withBranchValue, branch, List.getD_eq_getElem?_getD, hb]

/-- The gain of the source is the new value. -/
theorem loopGain_withBranchValue (h : (c.branch b).elem.isControlled = true) :
    (c.withBranchValue b v).loopGain b = v := by
  simp [loopGain, branch_withBranchValue v (lt_length_of_isControlled h), Element.gain_withValue h]

/-- Changing the gain of a controlled source keeps the netlist well formed. -/
theorem check_withBranchValue (h : (c.branch b).elem.isControlled = true) (hc : c.check = true) :
    (c.withBranchValue b v).check = true := by
  simp only [check, withBranchValue, List.all_eq_true] at hc ⊢
  intro br hbr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hbr
  have hi' : i < c.branches.length := by simpa using hi
  simp only [List.getElem_modify]
  split_ifs with hib
  · subst hib
    have hctl : c.branches[b].elem.isControlled = true := by
      simpa [branch, List.getD_eq_getElem?_getD, hi'] using h
    have hc' := hc _ (List.getElem_mem hi')
    simpa [Element.check_withValue hctl] using hc'
  · exact hc _ (List.getElem_mem hi')

end Netlist

namespace LoopCert

variable {cert : LoopCert} {c : Netlist} {b : ℕ}

/-- **A loop certificate is accepted for every gain** of the source that names the loop. -/
theorem check_withBranchValue (h : cert.check c b = true) (v : ℚ) :
    cert.check (c.withBranchValue b v) b = true := by
  obtain ⟨hctl, hb, hc, -⟩ := check_spec h
  have hb' : b < (c.withBranchValue b v).branches.length := by
    simpa [Netlist.withBranchValue] using hb
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  rw [Netlist.loopNetlist_withBranchValue v hctl]
  refine ⟨⟨⟨⟨⟨⟨?_, hb'⟩, Netlist.check_withBranchValue v hctl hc⟩, h4⟩, h5⟩, h6⟩, h7⟩
  rw [Netlist.branch_withBranchValue v hb, Element.isControlled_withValue]
  exact hctl

end LoopCert

namespace Netlist

variable {c : Netlist} {b : ℕ}

/-- The loop transfer function depends on the loop netlist and its probe only. -/
private theorem loopTF_congr {N N' : Netlist} (hN : N = N') {p p' : Probe} (hp : p = p')
    (cert : LoopCert) (s : ℂ) (j : Fin N.inputs) (j' : Fin N'.inputs) (hj : (j : ℕ) = j') :
    (N.sparseRealization cert.dec cert.real [p]).transferFunction s ⟨0, Nat.zero_lt_one⟩ j =
      (N'.sparseRealization cert.dec cert.real [p']).transferFunction s ⟨0, Nat.zero_lt_one⟩
        j' := by
  subst hN hp
  rw [Fin.ext hj]

/-- **The return ratio scales with the gain**: with the value `k` of the controlled source `b`
changed to `v`, `k T_v (s) = v T_k (s)` for the same certificate, at every `s`. -/
theorem returnRatio_withBranchValue (h : (c.branch b).elem.isControlled = true)
    (cert : LoopCert) (v : ℚ) (s : ℂ) :
    (c.loopGain b : ℂ) * (c.withBranchValue b v).returnRatio b cert s =
      v * c.returnRatio b cert s := by
  have key := loopTF_congr (loopNetlist_withBranchValue v h) (loopProbe_withBranchValue c b v)
    cert s (Fin.last (c.withBranchValue b v).inputs) (Fin.last c.inputs) rfl
  simp only [returnRatio, loopGain_withBranchValue v h]
  rw [key]
  ring

end Netlist

namespace LoopCert

variable {cert : LoopCert} {c : Netlist} {b : ℕ}

/-- **A phase margin over a gain interval, for every netlist of the interval.** If the margin
check of `cert.loopLTI c b` accepts the gain factors `[κ₁, κ₂]`, the source `b` has a positive
value `k`, and `v ∈ [κ₁ k, κ₂ k]`, then every gain crossover `ω > 0` of the return ratio of the
netlist with the value of `b` set to `v` lies in `[ω₁, ω₂]` and has phase margin at least
`arctan t`. -/
theorem phaseMargin_withBranchValue (hk : 0 < c.loopGain b)
    {ω₁ ω₂ κ₁ κ₂ t : ℚ} (hpm : (cert.loopLTI c b).phaseMarginGe 0 0 ω₁ ω₂ κ₁ κ₂ t = true)
    {v : ℚ} (hv₁ : κ₁ * c.loopGain b ≤ v) (hv₂ : v ≤ κ₂ * c.loopGain b) {ω : ℝ} (h0 : 0 < ω)
    (hc : ‖(c.withBranchValue b v).returnRatio b cert ((ω : ℂ) * I)‖ = 1) :
    (ω₁ : ℝ) ≤ ω ∧ ω ≤ ω₂ ∧
      Real.arctan t ≤ arg (-(c.withBranchValue b v).returnRatio b cert ((ω : ℂ) * I)) := by
  have hctl : (c.branch b).elem.isControlled = true := by
    unfold Netlist.loopGain at hk
    cases he : (c.branch b).elem <;> simp_all [Element.gain, Element.isControlled]
  set K : ℝ := ((v / c.loopGain b : ℚ) : ℝ)
  have hk' : (c.loopGain b : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hT : (c.withBranchValue b v).returnRatio b cert ((ω : ℂ) * I) =
      (K : ℂ) * (cert.loopLTI c b).toSystem.transferFunction ((ω : ℂ) * I) 0 0 := by
    rw [transferFunction_loopLTI]
    have := Netlist.returnRatio_withBranchValue hctl cert v ((ω : ℂ) * I)
    simp only [K, Rat.cast_div, ofReal_div, ofReal_ratCast]
    field_simp
    linear_combination this
  rw [hT] at hc ⊢
  exact (cert.loopLTI c b).phaseMargin_of_phaseMarginGe hpm
    (by simp only [K]; exact_mod_cast (le_div_iff₀ hk).2 hv₁)
    (by simp only [K]; exact_mod_cast (div_le_iff₀ hk).2 hv₂) h0 hc

end LoopCert

/-! ### A synthetic client: an inverting amplifier with a one-pole op-amp macromodel

`V1 → R1 = 1 kΩ → inm`, `R2 = 10 kΩ` from `inm` to `out`, `CIN = 10 pF` at `inm`; the op amp is
`G1` (1 mS, controlled by `-v(inm)`) into `RP = 100 MΩ ∥ CP = 1.6 pF` and the unit buffer `E1`
(gain–bandwidth `G1 / (2π CP) ≈ 99.5 MHz`). The phase margin is checked once on the gain factors
`[1/2, 2]`, and holds for the netlist with every transconductance of `G1` in `[0.5, 2] mS`.
Numerically (untrusted): crossovers at `27.6`, `51.5` and `88.5 Mrad/s` with `75.9°`, `64.9°` and
`51.2°` for `0.5`, `1` and `2 mS`. -/

/-- The netlist of the client. -/
private abbrev invNet : Netlist where
  nodes := 4
  inputs := 1
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1000⟩, ⟨2, 3, .resistor 10000⟩,
    ⟨2, 0, .capacitor (1/100000000000)⟩, ⟨0, 4, .vccs (1/1000) 0 2⟩, ⟨4, 0, .resistor 100000000⟩,
    ⟨4, 0, .capacitor (1/625000000000)⟩, ⟨3, 0, .vcvs 1 4 0⟩]

/-- The loop certificate of `G1` (branch `4`) of `invNet`, from an untrusted generator. -/
private def invLoop : LoopCert where
  dec := {
    k := 2
    r := 10
    T := [[(7, 1)], [(10, 1)], [(9, 1)], [(0, 1)], [(1, 1)], [(5, 1)], [(2, 1)], [(6, 1)], [(3,
    1)], [(4, 1)], [(8, 1)], [(11, 1)]]
    Tᵢ := [[(3, 1)], [(4, 1)], [(6, 1)], [(8, 1)], [(9, 1)], [(5, 1)], [(7, 1)], [(0, 1)], [(10,
    1)], [(2, 1)], [(1, 1)], [(11, 1)]]
    U := [[(9, 1)], [(0, 1)], [(11, 1)], [(1, 1)], [(3, 1)], [(5, 1)], [(7, 1)], [(4, 1)], [(10,
    1)], [(2, 1)], [(8, 1)], [(6, 1)]]
    Uᵢ := [[(1, 1)], [(3, 1)], [(9, 1)], [(4, 1)], [(7, 1)], [(5, 1)], [(11, 1)], [(6, 1)], [(10,
    1)], [(0, 1)], [(8, 1)], [(2, 1)]]
    LE := [[(0, 1)], [(1, 1)]]
    UE := [[(0, (1/100000000000 : ℚ))], [(1, (1/625000000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(0, (1/100000000 : ℚ)),
    (6, 1)], [(7, 1)], [(8, 1)], [(9, 1)]]
    UF := [[(0, (-100000000))], [(1, (-1)), (3, (-1))], [(2, (-1)), (3, 1), (5, (-1))], [(3,
    (-1000)), (7, 1)], [(4, (-1)), (5, 1)], [(5, (-10000)), (9, (-1))], [(6, (-1)), (8, 1)], [(7,
    (-1))], [(8, (-1))], [(9, (-1))]]
    K := [[(1, (-1/100000000 : ℚ))], [(0, (-1/1000 : ℚ))], [(0, (11/10000 : ℚ)), (1,
    (-1/10000 : ℚ))], [(0, (1/1000 : ℚ))], [(0, (-1/10000 : ℚ)), (1, (1/10000 : ℚ))], [(0,
    (-1/10000 : ℚ)), (1, (1/10000 : ℚ))], [(1, (1/100000000 : ℚ))], [], [], [(1, (-1))]]
    A := [[-110000000, 10000000], [0, -6250]] }
  real := { W := [[], [(0, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [], [],
    [(1, (-1))], [(0, (-1))], [(1, (-1))], []]
            B := [[(0, 100000000)], [(1, 625000000000)]] }

private theorem inv_loop : invLoop.check invNet 4 = true := by decide +kernel

private theorem inv_pm :
    (invLoop.loopLTI invNet 4).phaseMarginGe 0 0 27000000 90000000 (1 / 2) 2 1 = true := by
  decide +kernel

/-- For every transconductance `v ∈ [0.5, 2] mS` of `G1`, `invLoop` remains accepted and every
gain crossover of the return ratio of the netlist with that `G1` lies in `[27, 90] Mrad/s`, with
phase margin at least `45°`. -/
private example {v : ℚ} (h₁ : 1 / 2000 ≤ v) (h₂ : v ≤ 1 / 500) {ω : ℝ} (h0 : 0 < ω)
    (hc : ‖(invNet.withBranchValue 4 v).returnRatio 4 invLoop ((ω : ℂ) * I)‖ = 1) :
    invLoop.check (invNet.withBranchValue 4 v) 4 = true ∧
      27000000 ≤ ω ∧ ω ≤ 90000000 ∧
        Real.pi / 4 ≤ arg (-(invNet.withBranchValue 4 v).returnRatio 4 invLoop ((ω : ℂ) * I)) := by
  have hg : invNet.loopGain 4 = 1 / 1000 := rfl
  have := LoopCert.phaseMargin_withBranchValue (by rw [hg]; norm_num) inv_pm
    (by rw [hg]; linarith) (by rw [hg]; linarith) h0 hc
  exact ⟨LoopCert.check_withBranchValue inv_loop v, by simpa [Real.arctan_one] using this⟩

end Cslib.Electrical
