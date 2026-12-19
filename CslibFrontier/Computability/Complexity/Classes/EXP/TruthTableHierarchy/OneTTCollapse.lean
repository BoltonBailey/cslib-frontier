/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Defs
import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Simulation
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Homer–Kurtz–Royer (1993) collapse of `1`-truth-table hardness on `E` and `EXP`

Every problem that is `≤ᵖ_{1-tt}`-hard for `E` (or `EXP`) is already `≤ᵖₘ`-hard for `E`
(and `EXP`).

## Main results

* `Cslib.Complexity.PolyTimeKTruthTableHard.polyTimeHard_of_E`:
  `1`-truth-table hardness for `E` collapses to many-one hardness for `E`.
* `Cslib.Complexity.PolyTimeKTruthTableHard.polyTimeHard_of_EXP`:
  `1`-truth-table hardness for `EXP` collapses to many-one hardness for `EXP`.

## References

* [S. Homer, S. A. Kurtz, J. S. Royer, *On 1-truth-table-hard languages*][HomerKurtzRoyer1993]
-/

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

public section

namespace Cslib.Complexity

open TruthTableHierarchy
open scoped TruthTableHierarchy

private noncomputable def hkrSimR (p : List Bool × ℕ) : List ℕ × Bool :=
  universal (decodeDesc (undelimit p.1), p.1.map eBit, p.2)

@[fun_prop]
private theorem computableInPolyTime_hkrSimR :
    ComputableInPolyTime hkrSimR (encProd encBits encUnary) eOut := by
  polytime [hkrSimR]

private noncomputable def hkrSimD (u : List Bool) (p : List Bool × ℕ) : List ℕ × Bool :=
  universal (decodeDesc (undelimit (dropDelimited p.1)),
    (encProd encBits encBits (p.1, u)).map eBit, p.2)

@[fun_prop]
private theorem computableInPolyTime_hkrSimD (u : List Bool) :
    ComputableInPolyTime (hkrSimD u) (encProd encBits encUnary) eOut := by
  polytime [hkrSimD]

private noncomputable def hkrTest (p : List Bool × ℕ) : Bool :=
  let b := dropDelimited (dropDelimited (dropDelimited p.1))
  let inB := decide (BoundedComputation.cappedRun (b, p.2) = ([eBit true], true))
  let out_r := hkrSimR p
  let out_0 := hkrSimD [] p
  let out_f := hkrSimD [false] p
  let out_t := hkrSimD [true] p
  if out_r.2 && decide (out_r.1.length = 0) && out_0.2 then
    !decide (out_0.1 = [eBit true])
  else if out_r.2 && decide (out_r.1.length = 1) && out_f.2 && out_t.2 then
    let c0 := decide (out_f.1 = [eBit true])
    let c1 := decide (out_t.1 = [eBit true])
    if c0 == c1 then !c0 else if c0 then !inB else inB
  else false

private noncomputable def hkrLang : Set (List Bool) :=
  {w | hkrTest (w, 2 ^ w.length) = true}

private theorem hkrLang_mem_E : hkrLang ∈ E encBits :=
  setOf_mem_E_of_computableInPolyTime_pad (by polytime [hkrTest])

private theorem hkr_oneTT_eval_iff {β : Type} {A : Set β}
    {r : List Bool → ℕ} {q : List Bool × ℕ → β} {d : List Bool × List Bool → Bool}
    {d_r d_d : Desc} {w b : List Bool} (hr1 : r w ≤ 1)
    (hdec_r : decodeDesc (undelimit w) = d_r)
    (hdec_d : decodeDesc (undelimit (dropDelimited w)) = d_d)
    (hdec_b : dropDelimited (dropDelimited (dropDelimited w)) = b)
    (hr_sim : universal (d_r, w.map eBit, 2 ^ w.length) = ((encUnary (r w)).map eBit, true))
    (hd_sim : ∀ u : List Bool, u.length ≤ 1 →
      universal (d_d, (encProd encBits encBits (w, u)).map eBit, 2 ^ w.length) =
        ([eBit (d (w, u))], true))
    (hcap : BoundedComputation.cappedRun (b, 2 ^ w.length) = BoundedComputation.run b)
    (hmem : hkrTest (w, 2 ^ w.length) = true ↔ d (w, truthTableAnswers (q ⁻¹' A) r w) = true) :
    b ∈ BoundedHalting ↔ q (w, 0) ∈ A := by
  rcases (by omega : r w = 0 ∨ r w = 1) with hr0 | hr1_eq
  · have hans : truthTableAnswers (q ⁻¹' A) r w = [] := by
      rw [List.eq_nil_iff_length_eq_zero, length_truthTableAnswers, hr0]
    exact False.elim (diag_contradiction (by
      simp only [hkrTest, hkrSimR, hkrSimD, hdec_r, hdec_d, hr_sim, hd_sim [] (by simp),
        List.length_map, encUnary_apply, List.length_replicate, hr0, decide_true, Bool.and_true,
        ↓reduceIte, decide_eBit_eq_true]) (hans ▸ hmem))
  · classical
    have hans : truthTableAnswers (q ⁻¹' A) r w = [decide (q (w, 0) ∈ A)] := by
      rw [truthTableAnswers_eq_map_range, hr1_eq]
      rfl
    rw [hans] at hmem
    simp only [hkrTest, hkrSimR, hkrSimD, hdec_r, hdec_d, hdec_b, hcap, hr_sim,
      hd_sim [false] (by simp), hd_sim [true] (by simp), List.length_map, encUnary_apply,
      List.length_replicate, hr1_eq, Nat.one_ne_zero, decide_false, decide_true, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_true, decide_eBit_eq_true] at hmem
    rw [BoundedHalting.mem_iff]
    cases hc0 : d (w, [false]) <;> cases hc1 : d (w, [true]) <;>
      cases hqA : decide (q (w, 0) ∈ A) <;>
      simp_all [decide_eq_true_eq, decide_eq_false_iff_not]

private theorem polyTimeReducible_boundedHalting_of_oneTT {β : Type} {encB : β ↪ List Bool}
    {A : Set β} (hred : PolyTimeKTruthTableReducible 1 encBits encB hkrLang A) :
    PolyTimeReducible encBits encB BoundedHalting A := by
  obtain ⟨r, q, d, ⟨hr, hq, hd, hr1⟩, hiff⟩ := hred
  obtain ⟨d_r, cr, er, hrun_r⟩ := exists_desc_of_computableInPolyTime hr
  obtain ⟨d_d, cd, ed, hrun_d⟩ := exists_desc_of_computableInPolyTime hd
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (by fun_prop : PolynomiallyBounded fun n =>
    max (cr * (n + 1) ^ er) (cd * (2 * n + 1 + 1 + 1) ^ ed)).eventually_lt_two_pow
  let pref : List Bool :=
    delimit (eDesc d_r) ++ (delimit (eDesc d_d) ++ delimit (List.replicate M false))
  let wrap : List Bool → List Bool := fun b => pref ++ b
  have hwrap_len (b : List Bool) : M ≤ (wrap b).length ∧ b.length ≤ (wrap b).length := by
    enc_len [wrap, pref]
  refine ⟨fun b => q (wrap b, 0),
    hq.comp ((ComputableInPolyTime.bitsAppend (.const pref) .id').prod (.const 0)), fun b => ?_⟩
  set w := wrap b
  have hTM := (hM w.length (hwrap_len b).1).le
  refine hkr_oneTT_eval_iff (d_r := d_r) (d_d := d_d) (hr1 w)
    (by simp only [wrap, pref, List.append_assoc, decodeDesc_undelimit_delimit_append])
    (by simp only [wrap, pref, List.append_assoc, dropDelimited_delimit_append,
          decodeDesc_undelimit_delimit_append])
    (by simp only [wrap, pref, List.append_assoc, dropDelimited_delimit_append])
    (hrun_r w (2 ^ w.length) (le_trans (le_max_left _ _) hTM))
    (fun u hu => sim_tt_decider_bound rfl hu hrun_d ((le_max_right _ _).trans hTM))
    (BoundedComputation.cappedRun_eq_run b (2 ^ w.length)
      ((BoundedComputation.binaryValue_clockOf_lt b).le.trans
        (Nat.pow_le_pow_right (by norm_num) (hwrap_len b).2)))
    (hiff w)

/-- **Homer–Kurtz–Royer (1993) for `E`** [Homer, Kurtz and Royer][HomerKurtzRoyer1993]: every
problem that is `≤ᵖ_{1-tt}`-hard for `E` is `≤ᵖₘ`-hard for `E`. -/
theorem PolyTimeKTruthTableHard.polyTimeHard_of_E {β : Type} {encB : β ↪ List Bool} {A : Set β}
    (hA : PolyTimeKTruthTableHard 1 @E encB A) : PolyTimeHard @E encB A :=
  BoundedHalting.polyTimeHard_E.trans
    (polyTimeReducible_boundedHalting_of_oneTT (hA encBits hkrLang hkrLang_mem_E))

/-- **Homer–Kurtz–Royer (1993) for `EXP`** [Homer, Kurtz and Royer][HomerKurtzRoyer1993]: every
problem that is `≤ᵖ_{1-tt}`-hard for `EXP` is `≤ᵖₘ`-hard for `EXP`. -/
theorem PolyTimeKTruthTableHard.polyTimeHard_of_EXP {β : Type} {encB : β ↪ List Bool} {A : Set β}
    (hA : PolyTimeKTruthTableHard 1 @EXP encB A) : PolyTimeHard @EXP encB A :=
  BoundedHalting.polyTimeHard_EXP.trans
    (polyTimeReducible_boundedHalting_of_oneTT (hA encBits hkrLang (E_subset_EXP hkrLang_mem_E)))

end Cslib.Complexity
