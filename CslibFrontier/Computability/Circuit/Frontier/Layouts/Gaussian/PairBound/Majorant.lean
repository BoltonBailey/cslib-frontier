/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Analytic
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertTop
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Majorant.PlanarCert

/-!
# Soundness of the fixed-point certificate checker and `pairCost_zero_le`

This module combines the interval semantics (`Majorant.Interval`), box clamping and
non-planar leaf soundness (`Majorant.Box`), and planar leaf soundness
(`Majorant.PlanarModels`, `Majorant.PlanarCert`) to prove that the step-list checker
`Cert.runSteps` in `CertChecker.lean` is sound with respect to Gaussian measure on `E`.
Combining soundness with `Cert.rootBoxI_certified` from `CertTop.lean` and the dihedral `D_4`
reduction `exists_admissiblePair_wlog` yields the unconditional matched-pair bound

`pairCost_zero_le : IsAdmissiblePair u → pairCost u 0 ≤ 27735 / 100000`.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.pairCost_zero_le`:
  `IsAdmissiblePair u → pairCost u 0 ≤ 27735 / 100000`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.pairCost_le`:
  `IsAdmissiblePair u → ∀ t, pairCost u t ≤ 27735 / 100000`.

## Implementation notes

All interval, box, and planar-stage helper lemmas live under the internal namespace
`Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant` and are imported privately here so that the
public surface of `Majorant.lean` exposes only `pairCost_zero_le` and `pairCost_le` alongside the
re-exported analytic definitions from `Analytic.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Cslib.Circuits.Frontier.Gaussian.PairBound

open Majorant

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Subdivision proof soundness -/

omit [BorelSpace E] in
private theorem splitBox_sound {b : Cert.BoxI} (d : Nat) (m : Int)
    (hL : BoxValid (E := E) (Cert.splitBox b d m).1)
    (hR : BoxValid (E := E) (Cert.splitBox b d m).2) :
    BoxValid (E := E) b := by
  intro u hadm ho1 ho12 ⟨ha, hcd, hr, h_o1, h_o2, ht⟩
  have hcut {x : ℝ} {lo hi : Int} (h : MemI x ⟨lo, hi⟩) {P : Prop}
      (hl : MemI x ⟨lo, m⟩ → P) (hr' : MemI x ⟨m, hi⟩ → P) : P :=
    (le_total x (valI m)).elim (fun h1 => hl ⟨h.lo_le, h1⟩) (fun h1 => hr' ⟨h1, h.le_hi⟩)
  have hL' := hL u hadm ho1 ho12
  have hR' := hR u hadm ho1 ho12
  unfold Cert.splitBox at hL' hR'
  match d with
  | 0 => exact hcut ha (hL' ⟨·, hcd, hr, h_o1, h_o2, ht⟩) (hR' ⟨·, hcd, hr, h_o1, h_o2, ht⟩)
  | 1 => exact hcut hcd (hL' ⟨ha, ·, hr, h_o1, h_o2, ht⟩) (hR' ⟨ha, ·, hr, h_o1, h_o2, ht⟩)
  | 2 => exact hcut hr (hL' ⟨ha, hcd, ·, h_o1, h_o2, ht⟩) (hR' ⟨ha, hcd, ·, h_o1, h_o2, ht⟩)
  | 3 => exact hcut h_o1 (hL' ⟨ha, hcd, hr, ·, h_o2, ht⟩) (hR' ⟨ha, hcd, hr, ·, h_o2, ht⟩)
  | 4 => exact hcut h_o2 (hL' ⟨ha, hcd, hr, h_o1, ·, ht⟩) (hR' ⟨ha, hcd, hr, h_o1, ·, ht⟩)
  | _ + 5 => exact hcut ht (hL' ⟨ha, hcd, hr, h_o1, h_o2, ·⟩) (hR' ⟨ha, hcd, hr, h_o1, h_o2, ·⟩)

private theorem stepBox_sound {subs : List Cert.BoxI}
    (hsubs : ∀ c ∈ subs, BoxValid (E := E) c) {s : Cert.Step} {b : Cert.BoxI}
    {opened : List Cert.BoxI} (h : Cert.stepBox subs s b = some opened)
    (hopen : ∀ c ∈ opened, BoxValid (E := E) c) : BoxValid (E := E) b := by
  have hsplit {d : Nat} {m : Int} (h : Cert.splitStep b d m = some opened) :
      BoxValid (E := E) b := by
    by_cases hempty : Cert.isEmptyBox b = true
    · exact boxValid_of_isEmptyBox hempty
    · cases hs : Cert.splitBox b d m with
      | mk bl br =>
        simp only [Cert.splitStep, hempty, hs, evalBox_eq, Bool.false_eq_true, ite_false,
          Option.some.injEq] at h
        subst h
        exact splitBox_sound d m (hs ▸ hopen bl (by simp)) (hs ▸ hopen br (by simp))
  have hclose {ok : Bool} (h : Cert.closeIf ok = some opened) : ok = true := by
    unfold Cert.closeIf at h
    split_ifs at h with hok
    exact hok
  have hleaf {ok : Bool} (h : Cert.closeIf (!Cert.isEmptyBox b && ok) = some opened) : ok = true :=
    (Bool.and_eq_true_iff.mp (hclose h)).2
  cases s with
  | clamp =>
    cases hc : Cert.clampBox b with
    | none => simp [Cert.stepBox, hc] at h
    | some cur =>
      simp only [Cert.stepBox, hc, Option.some.injEq] at h
      exact fun u hadm ho1 ho12 hm =>
        hopen cur (h ▸ by simp) u hadm ho1 ho12 (clampBox_sound hc hadm ho1 ho12 hm)
  | split d => exact hsplit (by simpa only [Cert.stepBox, bindInt_eq] using h)
  | splitAt d m => exact hsplit h
  | empty => exact boxValid_of_isEmptyBox (hclose h)
  | schur _ => exact chkSchur_sound (hleaf h)
  | gram => exact chkGram_sound (hleaf h)
  | shep _ _ _ _ _ _ _ => exact chkShep_sound (hleaf h)
  | ext _ _ _ _ _ _ _ _ _ _ => exact chkPlanar_sound (hleaf h)
  | int _ _ _ _ _ _ _ _ _ _ => exact chkPlanar_sound (hleaf h)
  | planar _ => exact chkPlanar_sound (hleaf h)
  | sub idx =>
    cases hl : subs[idx]? with
    | none => simp [Cert.stepBox, hl] at h
    | some target =>
      exact ((boxEq_iff _ _).mp (hclose (by simpa only [Cert.stepBox, hl] using h))) ▸
        hsubs target (List.mem_of_getElem? hl)

private theorem runSteps_sound {subs : List Cert.BoxI}
    (hsubs : ∀ c ∈ subs, BoxValid (E := E) c) :
    ∀ (steps : List Cert.Step) (stack : List Cert.BoxI),
      Cert.runSteps subs steps stack = true → ∀ b ∈ stack, BoxValid (E := E) b
  | [], [], _, _, hb => nomatch hb
  | [], _ :: _, h, _, _ => nomatch h
  | _ :: _, [], _, _, hb => nomatch hb
  | s :: steps, b :: stack, h, c, hc => by
    cases hs : Cert.stepBox subs s b with
    | none => simp [Cert.runSteps, hs] at h
    | some opened =>
      have ih := runSteps_sound hsubs steps (opened ++ stack)
        (by simpa only [Cert.runSteps, hs] using h)
      exact (List.mem_cons.mp hc).elim
        (fun hcb => hcb ▸ stepBox_sound hsubs hs fun c hc => ih c (List.mem_append_left _ hc))
        (fun hc => ih c (List.mem_append_right _ hc))

private theorem boxValid_of_certified {b : Cert.BoxI} (hc : Cert.Certified b) :
    BoxValid (E := E) b := by
  induction hc with
  | run _ steps h ih => exact runSteps_sound ih steps _ h _ List.mem_cons_self

/-! ### Top-level matched-pair majorant bounds -/

/-- **Zero-threshold matched-pair Gaussian majorant.** Any admissible `4`-tuple of unit vectors has
zero-threshold matched-pair cost at most `27735 / 100000`. -/
theorem pairCost_zero_le {u : Fin 4 → E} (h : IsAdmissiblePair u) :
    pairCost u 0 ≤ 27735 / 100000 := by
  obtain ⟨v, hv_adm, hcost_eq, ho1, ho12⟩ := exists_admissiblePair_wlog h
  obtain ⟨ha0, ha1, hb0, hb1, hr0, hr1, ho10, ho11, ho20, ho21, ht0, ht1, _⟩ :=
    admissiblePair_root_bounds hv_adm ho1 ho12
  exact hcost_eq ▸ boxValid_of_certified Cert.rootBoxI_certified v hv_adm ho1 ho12
    ⟨⟨valI_sminI.le.trans ha0, ha1.trans valI_certScale.ge⟩,
     ⟨valI_sminI.le.trans hb0, hb1.trans valI_certScale.ge⟩,
     ⟨valI_cminI.le.trans hr0, hr1.trans valI_certScale.ge⟩,
     ⟨valI_zero.le.trans ho10, ho11.trans valI_maxoI.ge⟩,
     ⟨valI_zero.le.trans ho20, ho21.trans valI_maxoI.ge⟩,
     ⟨((valI_neg_int _).trans (congrArg Neg.neg valI_maxoI)).le.trans ht0, ht1.trans valI_maxoI.ge⟩⟩

/-- **All-threshold matched-pair Gaussian majorant.** Any admissible `4`-tuple of unit vectors has
matched-pair cost at most `27735 / 100000` at every threshold `t : ℝ`. -/
theorem pairCost_le {u : Fin 4 → E} (h : IsAdmissiblePair u) (t : ℝ) :
    pairCost u t ≤ 27735 / 100000 :=
  (pairCost_le_zero h.1 t).trans (pairCost_zero_le h)

end Space

end Cslib.Circuits.Frontier.Gaussian.PairBound
