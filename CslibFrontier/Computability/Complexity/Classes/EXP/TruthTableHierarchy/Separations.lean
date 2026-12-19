/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Defs
public import CslibFrontier.Computability.Complexity.Reduction.Turing
import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Simulation
import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Tactic.PolyTime

/-!
# Watanabe (1987) completeness-hierarchy separations on `E` and `EXP`

Separates every adjacent pair of bounded truth-table completeness notions
(`≤ᵖ_{k-tt} ⊊ ≤ᵖ_{(k+1)-tt}`), bounded from unrestricted truth-table completeness
(`≤ᵖ_{btt} ⊊ ≤ᵖ_{tt}`), and nonadaptive truth-table hardness from adaptive Turing completeness
(`≤ᵖ_{tt} ⊊ ≤ᵖ_T`) on both `E` and `EXP`.

## Main results

* `Cslib.Complexity.exists_mem_E_kTruthTableComplete_not_prev`:
  for every `k : ℕ`, there exists `A ∈ E` that is `≤ᵖ_{(k+1)-tt}`-complete for `E` and `EXP`,
  yet not `≤ᵖ_{k-tt}`-hard for `E` or `EXP`.
* `Cslib.Complexity.exists_mem_E_truthTableComplete_not_bttHard`:
  there exists `A ∈ E` that is `≤ᵖ_{tt}`-complete for `E` and `EXP`, yet not `≤ᵖ_{btt}`-hard for
  `E` or `EXP`.
* `Cslib.Complexity.exists_mem_E_turingComplete_not_truthTableHard`:
  there exists `A ∈ E` that is `≤ᵖ_T`-complete for `E` and `EXP`, yet not `≤ᵖ_{tt}`-hard for
  `E` or `EXP`.

## References

* [O. Watanabe, *A comparison of polynomial time completeness notions*][Watanabe1987]
-/

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib.BitString

public section

namespace Cslib.Complexity

open TruthTableHierarchy
open scoped TruthTableHierarchy

/-! ### Unified slot construction: `≤ᵖ_{k-tt} ⊊ ≤ᵖ_{(k+1)-tt}` and `≤ᵖ_{btt} ⊊ ≤ᵖ_{tt}` -/

private noncomputable def slotSimQueries (count : ℕ) (w : List Bool) (N : ℕ) : List (List Bool) :=
  simQueries (decodeDesc (undelimit (dropDelimited w))) count w N

private noncomputable def slotPick (slotCap queryCap : ℕ → ℕ) (x : List Bool) (N : ℕ) : ℕ :=
  if x.length ≤ 4 then 0
  else
    let e := towerPred x.length
    let Le := towerVal x.length
    let Qs := slotSimQueries (queryCap Le) (diagWord e Le) (Ladner.capPow 2 Le N)
    ((List.range (slotCap x.length + 1)).find? fun i => decide (slotWord i x ∉ Qs)).getD 0

private theorem slotPick_spec {slotCap queryCap : ℕ → ℕ}
    (hle : ∀ m > 4, queryCap (towerVal m) ≤ slotCap m) {x : List Bool} {N : ℕ} :
    slotPick slotCap queryCap x N ≤ slotCap x.length ∧
    (4 < x.length →
      slotWord (slotPick slotCap queryCap x N) x ∉
        slotSimQueries (queryCap (towerVal x.length))
          (diagWord (towerPred x.length) (towerVal x.length))
          (Ladner.capPow 2 (towerVal x.length) N)) := by
  by_cases hx : x.length ≤ 4
  · simp [slotPick, hx]
  · have hqs : (slotSimQueries (queryCap (towerVal x.length))
        (diagWord (towerPred x.length) (towerVal x.length))
        (Ladner.capPow 2 (towerVal x.length) N)).length ≤ slotCap x.length := by
      have := hle x.length (by omega)
      simp only [slotSimQueries]
      grind
    have hspec := find?_notMem_range_spec (f := fun i => slotWord i x) hqs
      (fun _ _ _ _ h => (slotWord_inj h).1)
    simpa only [slotPick, hx, ↓reduceIte] using ⟨hspec.1, fun _ => hspec.2⟩

private theorem slotPick_eq_of_two_pow_le {slotCap queryCap : ℕ → ℕ} {x : List Bool} {N : ℕ}
    (hN : 2 ^ x.length ≤ N) :
    slotPick slotCap queryCap x N = slotPick slotCap queryCap x (2 ^ x.length) := by
  by_cases hx : x.length ≤ 4
  · simp [slotPick, hx]
  · simp only [slotPick, hx, ↓reduceIte,
      capPow_towerVal_eq_of_two_pow_le (by omega : 4 < x.length) hN,
      capPow_towerVal_eq_of_two_pow_le (by omega : 4 < x.length) le_rfl]

private noncomputable def slotLangTest (slotCap queryCap : ℕ → ℕ) (p : List Bool × ℕ) : Bool :=
  let i := (undelimit p.1).length
  let x := dropDelimited p.1
  (p.1 == slotWord i x) && decide (i ≤ slotCap x.length) &&
    decide (i = slotPick slotCap queryCap x p.2) &&
    decide (BoundedComputation.cappedRun (x, p.2) = ([eBit true], true))

private theorem computableInPolyTime_slotLangTest {slotCap queryCap : ℕ → ℕ}
    (hslot : ComputableInPolyTime slotCap encUnary encUnary)
    (hqcap : ComputableInPolyTime queryCap encUnary encUnary) :
    ComputableInPolyTime (slotLangTest slotCap queryCap) (encProd encBits encUnary) encBool := by
  have _ := hslot
  have _ := hqcap
  polytime [slotLangTest, slotPick, slotSimQueries]

private noncomputable def slotLang (slotCap queryCap : ℕ → ℕ) : Set (List Bool) :=
  {y | slotLangTest slotCap queryCap (y, 2 ^ y.length) = true}

private theorem slotLangTest_slotWord_iff {slotCap queryCap : ℕ → ℕ} {i : ℕ} {x : List Bool} {N : ℕ}
    (hN : 2 ^ x.length ≤ N) :
    slotLangTest slotCap queryCap (slotWord i x, N) = true ↔
      i ≤ slotCap x.length ∧ i = slotPick slotCap queryCap x (2 ^ x.length) ∧
        x ∈ BoundedHalting := by
  have hcap := BoundedComputation.cappedRun_eq_run x N
    ((BoundedComputation.binaryValue_clockOf_lt x).le.trans hN)
  simp only [slotLangTest, undelimit_slotWord, dropDelimited_slotWord, encUnary_apply,
    List.length_replicate, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, slotPick_eq_of_two_pow_le hN, hcap, BoundedHalting.mem_iff, and_assoc]

private theorem slotWord_mem_slotLang_iff {slotCap queryCap : ℕ → ℕ} {i : ℕ} {x : List Bool} :
    slotWord i x ∈ slotLang slotCap queryCap ↔
      i ≤ slotCap x.length ∧ i = slotPick slotCap queryCap x (2 ^ x.length) ∧
        x ∈ BoundedHalting :=
  slotLangTest_slotWord_iff (Nat.pow_le_pow_right (by norm_num) (by grind))

private noncomputable def slotDiagAnswer (slotCap queryCap : ℕ → ℕ)
    (p : List Bool × ℕ) (y : List Bool) : Bool :=
  let i := (undelimit y).length
  let x := dropDelimited y
  if (y == slotWord i x) && decide (x.length ≤ p.1.length) then
    slotLangTest slotCap queryCap (y, p.2)
  else false

private noncomputable def slotDiagAns (slotCap queryCap : ℕ → ℕ) (p : List Bool × ℕ) : List Bool :=
  let w := p.1
  let d_r := decodeDesc (undelimit w)
  let rval := min (universal (d_r, w.map eBit, p.2)).1.length (queryCap (towerVal (w.length + 1)))
  (slotSimQueries rval w p.2).map (slotDiagAnswer slotCap queryCap p)

private theorem computableInPolyTime_slotDiagAns {slotCap queryCap : ℕ → ℕ}
    (hslot : ComputableInPolyTime slotCap encUnary encUnary)
    (hqcap : ComputableInPolyTime queryCap encUnary encUnary) :
    ComputableInPolyTime (slotDiagAns slotCap queryCap) (encProd encBits encUnary) encBits := by
  have _ := hqcap
  have _ := computableInPolyTime_slotLangTest hslot hqcap
  polytime [slotDiagAns, slotDiagAnswer, slotSimQueries]

private theorem slotDiagAnswer_eq_decide_mem {slotCap queryCap : ℕ → ℕ}
    [DecidablePred (· ∈ slotLang slotCap queryCap)]
    (hle : ∀ m > 4, queryCap (towerVal m) ≤ slotCap m)
    {e : ℕ} {q : List Bool × ℕ → List Bool} {r : List Bool → ℕ}
    (hrw_le : r (diagWord e (tower e)) ≤ queryCap (tower e))
    (hQs_full : slotSimQueries (queryCap (tower e)) (diagWord e (tower e)) (2 ^ tower e) =
      (List.range (queryCap (tower e))).map fun j => q (diagWord e (tower e), j))
    {j : ℕ} (hj : j < r (diagWord e (tower e)))
    (hylen : (q (diagWord e (tower e), j)).length ≤ 2 ^ tower e) :
    slotDiagAnswer slotCap queryCap (diagWord e (tower e), 2 ^ tower e)
        (q (diagWord e (tower e), j)) =
      decide (q (diagWord e (tower e), j) ∈ slotLang slotCap queryCap) := by
  set L := tower e
  set w := diagWord e L
  have hw_len : w.length = L := length_diagWord_tower e
  unfold slotDiagAnswer
  dsimp only
  rw [hw_len]
  set y := q (w, j)
  set i := (undelimit y).length
  set x := dropDelimited y
  by_cases hfmt : y = slotWord i x
  · by_cases hxle : x.length ≤ L
    · rw [hfmt]
      simp only [beq_self_eq_true, hxle, decide_true, Bool.and_self, ↓reduceIte]
      rw [Bool.eq_iff_iff, slotLangTest_slotWord_iff (Nat.pow_le_pow_right (by norm_num) hxle),
        decide_eq_true_eq, slotWord_mem_slotLang_iff]
    · have hx_le_y : x.length ≤ y.length := by
        rw [hfmt]
        grind
      have hnot_in : y ∉ slotLang slotCap queryCap := by
        rw [hfmt, slotWord_mem_slotLang_iff]
        rintro ⟨_, hi_eq, _⟩
        have hpick := (slotPick_spec hle (x := x) (N := 2 ^ x.length)).2 (by grind)
        rw [← hi_eq, ← hfmt, towerPred_eq (by omega) (hx_le_y.trans hylen),
          towerVal_eq (by omega) (hx_le_y.trans hylen),
          show Ladner.capPow 2 L (2 ^ x.length) = 2 ^ L from
            min_eq_left (Nat.pow_le_pow_right (by norm_num) (by omega)), hQs_full] at hpick
        exact hpick (List.mem_map.mpr ⟨j, List.mem_range.mpr (hj.trans_le hrw_le), rfl⟩)
      simp [hxle, hnot_in]
  · have hnot_in : y ∉ slotLang slotCap queryCap := fun hy => by
      simp only [slotLang, Set.mem_ofPred_eq, slotLangTest, Bool.and_eq_true, beq_iff_eq] at hy
      exact hfmt hy.1.1.1
    simp [beq_eq_false_iff_ne.mpr hfmt, hnot_in]

private theorem not_slotDiag_reducible {slotCap queryCap : ℕ → ℕ}
    (hqcap : ComputableInPolyTime queryCap encUnary encUnary)
    (hle : ∀ m > 4, queryCap (towerVal m) ≤ slotCap m)
    {r : List Bool → ℕ} {q : List Bool × ℕ → List Bool} {d : List Bool × List Bool → Bool}
    (hr : ComputableInPolyTime r encBits encUnary)
    (hq : ComputableInPolyTime q (encProd encBits encUnary) encBits)
    (hd : ComputableInPolyTime d (encProd encBits encBits) encBool)
    {B0 : ℕ} (hrcap : ∀ w, B0 ≤ w.length → r w ≤ queryCap w.length)
    (hiff : ∀ w, w ∈ towerDiagLang (slotDiagAns slotCap queryCap) ↔
      d (w, truthTableAnswers (q ⁻¹' slotLang slotCap queryCap) r w) = true) :
    False := by
  classical
  obtain ⟨cqc, dqc, hqcap_bd⟩ := hqcap.polyBounded_length.exists_le
  have hqc_le (n : ℕ) : queryCap n ≤ cqc * (n + 1) ^ dqc := by
    simpa only [encUnary_apply, List.length_replicate] using hqcap_bd n
  refine not_towerDiagLang_ttReducible hr hq hd (cB := cqc) (dB := dqc) (B0 := B0)
    (fun w hw => (hrcap w hw).trans (hqc_le w.length)) ?_ hiff
  intro e d_r d_q L w hB0 hdec_r hdec_q _ hsim_r hsim_q
  have hw_len : w.length = L := length_diagWord_tower e
  have hrw_le : r w ≤ queryCap L := by simpa only [hw_len] using hrcap w (hw_len ▸ hB0)
  have hQs_of {m : ℕ} (hm : m ≤ queryCap L) :
      slotSimQueries m w (2 ^ L) = (List.range m).map fun j => q (w, j) := by
    rw [slotSimQueries, hdec_q]
    exact simQueries_eq_map_range fun j hj => hsim_q j (hj.le.trans (hm.trans (hqc_le L)))
  have htp2 : towerVal (L + 1) = L := towerVal_succ_tower e
  simp only [slotDiagAns, hw_len, htp2, hdec_r, min_universal_unary_length hsim_r hrw_le,
    hQs_of hrw_le, List.map_map, truthTableAnswers_eq_map_range]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  simpa only [Function.comp_apply, Set.mem_preimage] using
    slotDiagAnswer_eq_decide_mem hle hrw_le (hQs_of le_rfl) hj'
      (hsim_q j (hj'.le.trans (hrw_le.trans (hqc_le L)))).2

private theorem boundedHalting_iff_slotLang_any {slotCap queryCap : ℕ → ℕ}
    (hle : ∀ m > 4, queryCap (towerVal m) ≤ slotCap m) (x : List Bool) :
    x ∈ BoundedHalting ↔
      (truthTableAnswers ((fun p : List Bool × ℕ => slotWord p.2 p.1) ⁻¹'
        slotLang slotCap queryCap) (fun w => slotCap w.length + 1) x).any id = true := by
  classical
  rw [truthTableAnswers_eq_map_range]
  simp only [List.any_eq_true, List.mem_map, List.mem_range, id_eq, Set.mem_preimage]
  constructor
  · intro hx
    have hpick := (slotPick_spec hle (x := x) (N := 2 ^ x.length)).1
    exact ⟨true, ⟨slotPick slotCap queryCap x (2 ^ x.length), by omega,
      decide_eq_true (slotWord_mem_slotLang_iff.mpr ⟨hpick, rfl, hx⟩)⟩, rfl⟩
  · rintro ⟨_, ⟨_, -, hb⟩, rfl⟩
    exact (slotWord_mem_slotLang_iff.mp (of_decide_eq_true hb)).2.2

/-- **Watanabe (1987) strict `k`-truth-table completeness hierarchy on `E` and `EXP`**
[Watanabe][Watanabe1987]: for every `k : ℕ`, there exists a language `A ∈ E` that is
`≤ᵖ_{(k+1)-tt}`-complete for both `E` and `EXP`, yet is not `≤ᵖ_{k-tt}`-hard for `E` or `EXP`. -/
theorem exists_mem_E_kTruthTableComplete_not_prev (k : ℕ) :
    ∃ A : Set (List Bool),
      PolyTimeKTruthTableComplete (k + 1) @E encBits A ∧
      PolyTimeKTruthTableComplete (k + 1) @EXP encBits A ∧
      ¬ PolyTimeKTruthTableHard k @E encBits A ∧
      ¬ PolyTimeKTruthTableHard k @EXP encBits A := by
  let cap : ℕ → ℕ := fun _ => k
  have hcap : ComputableInPolyTime cap encUnary encUnary := .const k
  have hle : ∀ m > 4, cap (towerVal m) ≤ cap m := fun _ _ => le_rfl
  let A := slotLang cap cap
  have hAE : A ∈ E encBits :=
    setOf_mem_E_of_computableInPolyTime_pad (computableInPolyTime_slotLangTest hcap hcap)
  have hBH_red : PolyTimeKTruthTableReducible (k + 1) encBits encBits BoundedHalting A :=
    ⟨fun w => cap w.length + 1, fun p => slotWord p.2 p.1, fun p => p.2.any id,
      ⟨.const (k + 1), by polytime,
        ComputableInPolyTime.bitsAnyWithInput (by fun_prop) (by fun_prop), fun _ => le_rfl⟩,
      boundedHalting_iff_slotLang_any hle⟩
  have hnot_E : ¬ PolyTimeKTruthTableHard k @E encBits A := fun hhard => by
    obtain ⟨r, q, d, ⟨hr, hq, hd, hrk⟩, hiff⟩ :=
      hhard encBits (towerDiagLang (slotDiagAns cap cap))
        (towerDiagLang_mem_E (computableInPolyTime_slotDiagAns hcap hcap))
    exact not_slotDiag_reducible hcap hle hr hq hd (B0 := 0) (fun w _ => hrk w) hiff
  exact ⟨A,
    ⟨hAE, fun _ enc L hL => by
      simpa only [one_mul] using
        (BoundedHalting.polyTimeHard_E enc L hL).polyTimeKTruthTableReducible_one.trans hBH_red⟩,
    ⟨E_subset_EXP hAE, fun _ enc L hL => by
      simpa only [one_mul] using
        (BoundedHalting.polyTimeHard_EXP enc L hL).polyTimeKTruthTableReducible_one.trans hBH_red⟩,
    hnot_E, fun hhard => hnot_E fun _ enc L hL => hhard enc L (E_subset_EXP hL)⟩

/-- **Watanabe (1987) separation of `≤ᵖ_{tt}`-completeness from `≤ᵖ_{btt}`-hardness on `E` and
`EXP`** [Watanabe][Watanabe1987]: there exists a language `A ∈ E` that is `≤ᵖ_{tt}`-complete for
both `E` and `EXP`, yet is not `≤ᵖ_{btt}`-hard for `E` or `EXP`. -/
theorem exists_mem_E_truthTableComplete_not_bttHard :
    ∃ A : Set (List Bool),
      PolyTimeTruthTableComplete @E encBits A ∧
      PolyTimeTruthTableComplete @EXP encBits A ∧
      ¬ PolyTimeBTTHard @E encBits A ∧
      ¬ PolyTimeBTTHard @EXP encBits A := by
  have hle : ∀ m > 4, id (towerVal m) ≤ id m := fun _ hm => (towerVal_lt hm).le
  let A := slotLang id id
  have hAE : A ∈ E encBits :=
    setOf_mem_E_of_computableInPolyTime_pad (computableInPolyTime_slotLangTest .id' .id')
  have hBH_red : PolyTimeTruthTableReducible encBits encBits BoundedHalting A :=
    ⟨fun w => w.length + 1, fun p => slotWord p.2 p.1, fun p => p.2.any id,
      ⟨by fun_prop, by polytime,
        ComputableInPolyTime.bitsAnyWithInput (by fun_prop) (by fun_prop)⟩,
      boundedHalting_iff_slotLang_any hle⟩
  have hnot_E : ¬ PolyTimeBTTHard @E encBits A := fun hhard => by
    obtain ⟨k, r, q, d, ⟨hr, hq, hd, hrk⟩, hiff⟩ :=
      hhard encBits (towerDiagLang (slotDiagAns id id))
        (towerDiagLang_mem_E (computableInPolyTime_slotDiagAns .id' .id'))
    exact not_slotDiag_reducible .id' hle hr hq hd (B0 := k) (fun w hw => (hrk w).trans hw) hiff
  exact ⟨A,
    ⟨hAE, fun _ enc L hL =>
      (BoundedHalting.polyTimeHard_E enc L hL).polyTimeTruthTableReducible.trans hBH_red⟩,
    ⟨E_subset_EXP hAE, fun _ enc L hL =>
      (BoundedHalting.polyTimeHard_EXP enc L hL).polyTimeTruthTableReducible.trans hBH_red⟩,
    hnot_E, fun hhard => hnot_E fun _ enc L hL => hhard enc L (E_subset_EXP hL)⟩

/-! ### Adaptive Turing separation: `≤ᵖ_{tt} ⊊ ≤ᵖ_T` -/

@[fun_prop]
private theorem computableInPolyTime_lowBits {α : Type} {encIn : α ↪ List Bool} {fw fk : α → ℕ}
    (hw : ComputableInPolyTime fw encIn encUnary) (hk : ComputableInPolyTime fk encIn encUnary) :
    ComputableInPolyTime (fun a => lowBits (fw a) (fk a)) encIn encBits :=
  ComputableInPolyTime.bitsLow hw (ComputableInPolyTime.unary_to_binary.comp hk)

private def prefWord (j : ℕ) (x : List Bool) : List Bool := false :: slotWord j x

private def leafWord (u x : List Bool) : List Bool := true :: (u ++ x)

private theorem leafWord_inj {u₁ u₂ x₁ x₂ : List Bool} (hu₁ : u₁.length = x₁.length)
    (hu₂ : u₂.length = x₂.length) (h : leafWord u₁ x₁ = leafWord u₂ x₂) :
    u₁ = u₂ ∧ x₁ = x₂ :=
  List.append_inj (List.cons.inj h).2 (by
    have := congrArg List.length (List.cons.inj h).2
    simp only [List.length_append] at this
    omega)

private noncomputable def turingSimBatch (w : List Bool) (N : ℕ) : List (List Bool) :=
  let d_r := decodeDesc (undelimit w)
  slotSimQueries (min (universal (d_r, w.map eBit, N)).1.length N) w N

@[fun_prop]
private theorem computableInPolyTime_turingSimBatch :
    ComputableInPolyTime (fun p : List Bool × ℕ => turingSimBatch p.1 p.2)
      (encProd encBits encUnary) (encList encBits) := by
  polytime [turingSimBatch, slotSimQueries]

private def turingPickFromQs (Qs : List (List Bool)) (x : List Bool) : List Bool :=
  let pstar := ((List.range (Qs.length + 1)).find? fun p =>
    decide (leafWord (lowBits x.length p) x ∉ Qs)).getD 0
  lowBits x.length pstar

@[fun_prop]
private theorem computableInPolyTime_turingPickFromQs :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => turingPickFromQs p.1 p.2)
      (encProd (encList encBits) encBits) encBits :=
  computableInPolyTime_lowBits (by polytime) (by polytime [leafWord])

@[local simp]
private theorem length_turingPickFromQs (Qs : List (List Bool)) (x : List Bool) :
    (turingPickFromQs Qs x).length = x.length := by
  simp [turingPickFromQs, length_lowBits]

private theorem leafWord_turingPickFromQs_notMem {Qs : List (List Bool)} {x : List Bool}
    (hQs : Qs.length + 1 ≤ 2 ^ x.length) : leafWord (turingPickFromQs Qs x) x ∉ Qs :=
  (find?_notMem_range_spec le_rfl fun a ha b hb h =>
    lowBits_injective_of_lt ((Finset.mem_range.mp ha).trans_le hQs)
      ((Finset.mem_range.mp hb).trans_le hQs)
      (leafWord_inj (length_lowBits x.length a) (length_lowBits x.length b) h).1).2

private noncomputable def turingPick (x : List Bool) (N : ℕ) : List Bool :=
  if x.length ≤ 4 then List.replicate x.length false
  else
    let e := towerPred x.length
    let Le := towerVal x.length
    turingPickFromQs (turingSimBatch (diagWord e Le) (Ladner.capPow 2 Le N)) x

@[fun_prop]
private theorem computableInPolyTime_turingPick :
    ComputableInPolyTime (fun p : List Bool × ℕ => turingPick p.1 p.2)
      (encProd encBits encUnary) encBits := by
  polytime [turingPick]

@[local simp]
private theorem length_turingPick (x : List Bool) (N : ℕ) : (turingPick x N).length = x.length := by
  unfold turingPick
  split_ifs <;> simp

private theorem turingPick_eq_of_two_pow_le {x : List Bool} {N : ℕ} (hN : 2 ^ x.length ≤ N) :
    turingPick x N = turingPick x (2 ^ x.length) := by
  by_cases hx : x.length ≤ 4
  · simp [turingPick, hx]
  · simp only [turingPick, hx, ↓reduceIte,
      capPow_towerVal_eq_of_two_pow_le (by omega : 4 < x.length) hN,
      capPow_towerVal_eq_of_two_pow_le (by omega : 4 < x.length) le_rfl]

private noncomputable def turingLangTestFalse (rest : List Bool) (N : ℕ) : Bool :=
  let j := (undelimit rest).length
  let x := dropDelimited rest
  if (rest == slotWord j x) && decide (j < x.length) then (turingPick x N)[j]?.getD false
  else false

private noncomputable def turingLangTestTrue (rest : List Bool) (N : ℕ) : Bool :=
  if rest.length % 2 == 0 then
    let m := rest.length / 2
    (rest.take m == turingPick (rest.drop m) N) &&
      decide (BoundedComputation.cappedRun (rest.drop m, N) = ([eBit true], true))
  else false

private noncomputable def turingLangTest (p : List Bool × ℕ) : Bool :=
  if p.1.isEmpty then false
  else if p.1.headD false then turingLangTestTrue p.1.tail p.2
  else turingLangTestFalse p.1.tail p.2

@[local simp]
private theorem turingLangTest_false_cons (rest : List Bool) (N : ℕ) :
    turingLangTest (false :: rest, N) = turingLangTestFalse rest N := rfl

@[local simp]
private theorem turingLangTest_true_cons (rest : List Bool) (N : ℕ) :
    turingLangTest (true :: rest, N) = turingLangTestTrue rest N := rfl

@[fun_prop]
private theorem computableInPolyTime_turingLangTest :
    ComputableInPolyTime turingLangTest (encProd encBits encUnary) encBool := by
  polytime [turingLangTest, turingLangTestFalse, turingLangTestTrue]

private noncomputable def turingLang : Set (List Bool) :=
  {y | turingLangTest (y, 2 ^ y.length) = true}

private theorem turingLangTest_prefWord_iff {j : ℕ} {x : List Bool} {N : ℕ}
    (hj : j < x.length) (hN : 2 ^ x.length ≤ N) :
    turingLangTest (prefWord j x, N) = true ↔
      (turingPick x (2 ^ x.length))[j]?.getD false = true := by
  simp only [prefWord, turingLangTest_false_cons, turingLangTestFalse, undelimit_slotWord,
    dropDelimited_slotWord, encUnary_apply, List.length_replicate, beq_self_eq_true, hj,
    decide_true, Bool.and_self, ↓reduceIte, turingPick_eq_of_two_pow_le hN]

private theorem prefWord_mem_turingLang_iff {j : ℕ} {x : List Bool} (hj : j < x.length) :
    prefWord j x ∈ turingLang ↔ (turingPick x (2 ^ x.length))[j]?.getD false = true :=
  turingLangTest_prefWord_iff hj (Nat.pow_le_pow_right (by norm_num) (by
    simp only [prefWord, List.length_cons]
    grind))

private theorem turingLangTest_leafWord_iff {u x : List Bool} {N : ℕ}
    (hu : u.length = x.length) (hN : 2 ^ x.length ≤ N) :
    turingLangTest (leafWord u x, N) = true ↔
      u = turingPick x (2 ^ x.length) ∧ x ∈ BoundedHalting := by
  have hlen : (u ++ x).length = 2 * x.length := by rw [List.length_append, hu, two_mul]
  have hcap := BoundedComputation.cappedRun_eq_run x N
    ((BoundedComputation.binaryValue_clockOf_lt x).le.trans hN)
  simp only [leafWord, turingLangTest_true_cons, turingLangTestTrue, hlen,
    Nat.mul_mod_right, beq_self_eq_true, ↓reduceIte, Nat.mul_div_right _ two_pos,
    hu ▸ List.take_left' rfl, hu ▸ List.drop_left' rfl, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, turingPick_eq_of_two_pow_le hN, hcap, BoundedHalting.mem_iff]

private theorem leafWord_mem_turingLang_iff {u x : List Bool} (hu : u.length = x.length) :
    leafWord u x ∈ turingLang ↔ u = turingPick x (2 ^ x.length) ∧ x ∈ BoundedHalting :=
  turingLangTest_leafWord_iff hu (Nat.pow_le_pow_right (by norm_num) (by
    simp [leafWord]
    omega))

private theorem boundedHalting_polyTimeTuringReducible_turingLang :
    PolyTimeTuringReducible encBits encBits BoundedHalting turingLang := by
  classical
  rw [polyTimeTuringReducible_bits_iff_mem_PWithOracle]
  obtain ⟨prog1, hprog1, hprog1_eq⟩ :=
    (computableInPolyTimeWithOracle_map_mem turingLang).preprocess
      (by polytime [prefWord] : ComputableInPolyTime
        (fun x : List Bool => (List.range x.length).map fun j => prefWord j x)
        encBits (encList encBits))
  obtain ⟨prog2, hprog2, hprog2_eq⟩ :=
    (computableInPolyTimeWithOracle_mem turingLang).preprocess
      (by polytime [leafWord] : ComputableInPolyTime
        (fun p : List Bool × List Bool => leafWord p.2 p.1) (encProd encBits encBits) encBits)
  refine ⟨fun x =>
      let u := ((List.range x.length).map fun j => prefWord j x).map
        fun w => decide (w ∈ turingLang)
      decide (leafWord u x ∈ turingLang),
    ⟨fun x => do let u ← prog1 x; prog2 (x, u), hprog1.bind_with hprog2, fun x => by
      simp only [OracleComp.interpret_bind, hprog1_eq, hprog2_eq]
      rfl⟩, fun x => ?_⟩
  have hu_eq : (((List.range x.length).map fun j => prefWord j x).map
      fun w => decide (w ∈ turingLang)) = turingPick x (2 ^ x.length) := by
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
      Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (prefWord_mem_turingLang_iff hj1)),
      List.getElem?_eq_getElem hj2, Option.getD_some]
  simp [hu_eq, leafWord_mem_turingLang_iff (length_turingPick x _)]

private noncomputable def turingDiagAnswerFalse (w : List Bool) (N : ℕ) (Qs : List (List Bool))
    (y : List Bool) : Bool :=
  let rest := y.tail
  let j := (undelimit rest).length
  let x := dropDelimited rest
  if (rest == slotWord j x) && decide (j < x.length) then
    if x.length ≤ w.length then turingLangTest (y, N)
    else (turingPickFromQs Qs x)[j]?.getD false
  else false

private noncomputable def turingDiagAnswerTrue (w : List Bool) (N : ℕ) (y : List Bool) : Bool :=
  let rest := y.tail
  if rest.length % 2 == 0 then
    if (rest.drop (rest.length / 2)).length ≤ w.length then turingLangTest (y, N) else false
  else false

private noncomputable def turingDiagAnswer (w : List Bool) (N : ℕ) (Qs : List (List Bool))
    (y : List Bool) : Bool :=
  if y.isEmpty then false
  else if y.headD false then turingDiagAnswerTrue w N y
  else turingDiagAnswerFalse w N Qs y

/-- Private input record `(word, budget, batch, query)` shared by `turingDiagAnswerFalse`,
`turingDiagAnswerTrue`, and `turingDiagAnswer`. -/
private structure TuringDiagAnswerIn where
  /-- Encoded diagonalization word `w`. -/
  word : List Bool
  /-- Unary step/time budget `N`. -/
  budget : ℕ
  /-- Simulated query batch `Qs`. -/
  batch : List (List Bool)
  /-- Individual query `y` being answered. -/
  query : List Bool

/-- Private flattened right-nested `encProd` encoding of `TuringDiagAnswerIn` (`word` via `encBits`,
`budget` in unary `encUnary`, `batch` via `encList encBits`, `query` via `encBits`); purely private
helper layout (no public encoded words change). -/
private enc_structure encTuringDiagAnswerIn : TuringDiagAnswerIn where
  word : encBits,
  budget : encUnary,
  batch : (encList encBits),
  query : encBits

private noncomputable def turingDiagAns (p : List Bool × ℕ) : List Bool :=
  let Qs := turingSimBatch p.1 p.2
  Qs.map (turingDiagAnswer p.1 p.2 Qs)

private theorem computableInPolyTime_turingDiagAns :
    ComputableInPolyTime turingDiagAns (encProd encBits encUnary) encBits := by
  have hans : ComputableInPolyTime
      (fun q : TuringDiagAnswerIn => turingDiagAnswer q.word q.budget q.batch q.query)
      encTuringDiagAnswerIn encBool := by
    polytime [turingDiagAnswer, turingDiagAnswerFalse, turingDiagAnswerTrue]
  refine ComputableInPolyTime.mapToBitsWithInput computableInPolyTime_turingSimBatch
    (hans.comp (by polytime : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool =>
      let (p, y) := q
      (⟨p.1, p.2, turingSimBatch p.1 p.2, y⟩ : TuringDiagAnswerIn))
      (encProd (encProd encBits encUnary) encBits) encTuringDiagAnswerIn))

private theorem turingPick_eq_turingPickFromQs_of_tower_bracket {e : ℕ} {x : List Bool}
    (hxgt : tower e < x.length) (hxhi : x.length ≤ tower (e + 1)) :
    turingPick x (2 ^ x.length) =
      turingPickFromQs (turingSimBatch (diagWord e (tower e)) (2 ^ tower e)) x := by
  have hx4 : ¬ x.length ≤ 4 := by grind
  have hcap : Ladner.capPow 2 (tower e) (2 ^ x.length) = 2 ^ tower e :=
    min_eq_left (Nat.pow_le_pow_right (by norm_num) hxgt.le)
  simp only [turingPick, hx4, ↓reduceIte, towerPred_eq hxgt hxhi, towerVal_eq hxgt hxhi, hcap]

private theorem turingDiagAnswer_pref_eq [DecidablePred (· ∈ turingLang)]
    {e : ℕ} {rest : List Bool} (hylen : (false :: rest).length ≤ 2 ^ tower e) :
    turingDiagAnswer (diagWord e (tower e)) (2 ^ tower e)
        (turingSimBatch (diagWord e (tower e)) (2 ^ tower e)) (false :: rest) =
      decide (false :: rest ∈ turingLang) := by
  set L := tower e
  have hw_len : (diagWord e L).length = L := length_diagWord_tower e
  change turingDiagAnswerFalse (diagWord e L) (2 ^ L)
    (turingSimBatch (diagWord e L) (2 ^ L)) (false :: rest) = _
  unfold turingDiagAnswerFalse
  dsimp only [List.tail_cons]
  rw [hw_len]
  set idx := (undelimit rest).length
  set x := dropDelimited rest
  by_cases hcond : ((rest == slotWord idx x) && decide (idx < x.length)) = true
  · have hfmt : rest = slotWord idx x := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).1
    have hidx : idx < x.length := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
    have hy_eq : false :: rest = prefWord idx x := by simp [prefWord, hfmt]
    simp only [hcond, ↓reduceIte, hy_eq]
    by_cases hxle : x.length ≤ L
    · simp only [hxle, ↓reduceIte]
      rw [Bool.eq_iff_iff,
        turingLangTest_prefWord_iff hidx (Nat.pow_le_pow_right (by norm_num) hxle),
        decide_eq_true_eq, prefWord_mem_turingLang_iff hidx]
    · simp only [hxle, ↓reduceIte]
      have hxhi : x.length ≤ tower (e + 1) := (by
        simp only [prefWord, List.length_cons]
        grind : x.length ≤ (prefWord idx x).length).trans (hy_eq ▸ hylen)
      rw [Bool.eq_iff_iff, decide_eq_true_eq, prefWord_mem_turingLang_iff hidx,
        turingPick_eq_turingPickFromQs_of_tower_bracket (by omega) hxhi]
  · have hcf := Bool.eq_false_iff.mpr hcond
    have hnot : false :: rest ∉ turingLang := fun h => by
      change (if ((rest == slotWord idx x) && decide (idx < x.length)) = true then _ else false) =
        true at h
      simp [hcf] at h
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, decide_eq_false hnot]

private theorem turingDiagAnswer_leaf_eq [DecidablePred (· ∈ turingLang)]
    {e : ℕ} {rest : List Bool} (hylen : (true :: rest).length ≤ 2 ^ tower e)
    (hmemQ : true :: rest ∈ turingSimBatch (diagWord e (tower e)) (2 ^ tower e))
    (hQlen : (turingSimBatch (diagWord e (tower e)) (2 ^ tower e)).length ≤ 2 ^ tower e) :
    turingDiagAnswer (diagWord e (tower e)) (2 ^ tower e)
        (turingSimBatch (diagWord e (tower e)) (2 ^ tower e)) (true :: rest) =
      decide (true :: rest ∈ turingLang) := by
  set L := tower e
  have hw_len : (diagWord e L).length = L := length_diagWord_tower e
  change turingDiagAnswerTrue (diagWord e L) (2 ^ L) (true :: rest) = _
  unfold turingDiagAnswerTrue
  dsimp only [List.tail_cons]
  rw [hw_len]
  by_cases hmod : (rest.length % 2 == 0) = true
  · simp only [hmod, ↓reduceIte]
    set u := rest.take (rest.length / 2)
    set x := rest.drop (rest.length / 2)
    have hmod0 : rest.length % 2 = 0 := beq_iff_eq.mp hmod
    have hux_len : u.length = x.length := by
      simp only [u, x, List.length_take, List.length_drop]
      omega
    have hy_eq : true :: rest = leafWord u x := by simp [leafWord, u, x]
    by_cases hxle : x.length ≤ L
    · simp only [hxle, ↓reduceIte, hy_eq]
      rw [Bool.eq_iff_iff,
        turingLangTest_leafWord_iff hux_len (Nat.pow_le_pow_right (by norm_num) hxle),
        decide_eq_true_eq, leafWord_mem_turingLang_iff hux_len]
    · simp only [hxle, ↓reduceIte, hy_eq]
      have hxhi : x.length ≤ tower (e + 1) := (by
        simp [leafWord]
        omega : x.length ≤ (leafWord u x).length).trans (hy_eq ▸ hylen)
      have hQs_bd : (turingSimBatch (diagWord e L) (2 ^ L)).length + 1 ≤ 2 ^ x.length :=
        (Nat.add_le_add_right hQlen 1).trans ((by
          have := Nat.one_le_two_pow (n := L)
          rw [pow_succ]
          omega : 2 ^ L + 1 ≤ 2 ^ (L + 1)).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hnot_in : leafWord u x ∉ turingLang := by
        rw [leafWord_mem_turingLang_iff hux_len,
          turingPick_eq_turingPickFromQs_of_tower_bracket (by omega) hxhi]
        rintro ⟨hu_eq, _⟩
        exact leafWord_turingPickFromQs_notMem hQs_bd (hu_eq ▸ hy_eq ▸ hmemQ)
      rw [decide_eq_false hnot_in]
  · have hmf := Bool.eq_false_iff.mpr hmod
    have hnot : true :: rest ∉ turingLang := fun h => by
      change turingLangTestTrue rest (2 ^ (true :: rest).length) = true at h
      simp [turingLangTestTrue, hmf] at h
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, decide_eq_false hnot]

private theorem not_polyTimeTruthTableReducible_turingDiagLang_turingLang :
    ¬ PolyTimeTruthTableReducible encBits encBits (towerDiagLang turingDiagAns) turingLang := by
  classical
  rintro ⟨r, q, d, ⟨hr, hq, hd⟩, hiff⟩
  obtain ⟨crl, drl, hrlen⟩ := hr.polyBounded_length.exists_le
  have hr_bd (w : List Bool) : r w ≤ crl * (w.length + 1) ^ drl := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hrlen w
  refine not_towerDiagLang_ttReducible hr hq hd (cB := crl) (dB := drl) (B0 := 0)
    (fun w _ => hr_bd w) ?_ hiff
  intro e d_r d_q L w _ hdec_r hdec_q hB2 hsim_r hsim_q
  have hw_len : w.length = L := length_diagWord_tower e
  have hrw_le_B : r w ≤ crl * (L + 1) ^ drl := by simpa only [hw_len] using hr_bd w
  have hrw_le : r w ≤ 2 ^ L := hrw_le_B.trans hB2
  have hQs_eq : turingSimBatch w (2 ^ L) = (List.range (r w)).map fun j => q (w, j) := by
    simp only [turingSimBatch, slotSimQueries, hdec_r, hdec_q,
      min_universal_unary_length hsim_r hrw_le]
    exact simQueries_eq_map_range fun j hj => hsim_q j (hj.le.trans hrw_le_B)
  have hQlen : (turingSimBatch w (2 ^ L)).length ≤ 2 ^ L := by
    rw [hQs_eq]
    simpa using hrw_le
  simp only [turingDiagAns]
  rw [congrArg (List.map (turingDiagAnswer w (2 ^ L) (turingSimBatch w (2 ^ L)))) hQs_eq,
    List.map_map, truthTableAnswers_eq_map_range]
  refine List.map_congr_left fun j hj => ?_
  have hylen := (hsim_q j ((List.mem_range.mp hj).le.trans hrw_le_B)).2
  have hmemQ : q (w, j) ∈ turingSimBatch w (2 ^ L) := hQs_eq ▸ List.mem_map.mpr ⟨j, hj, rfl⟩
  simp only [Function.comp_apply, Set.mem_preimage]
  cases hy : q (w, j) with
  | nil => simp [turingDiagAnswer, turingLang, turingLangTest]
  | cons b rest =>
    cases b
    · exact turingDiagAnswer_pref_eq (hy ▸ hylen)
    · exact turingDiagAnswer_leaf_eq (hy ▸ hylen) (hy ▸ hmemQ) hQlen

/-- **Watanabe (1987) separation of `≤ᵖ_T`-completeness from `≤ᵖ_{tt}`-hardness on `E` and `EXP`**
[Watanabe][Watanabe1987]: there exists a language `A ∈ E` that is `≤ᵖ_T`-complete for both `E` and
`EXP`, yet is not `≤ᵖ_{tt}`-hard for `E` or `EXP`. -/
theorem exists_mem_E_turingComplete_not_truthTableHard :
    ∃ A : Set (List Bool),
      PolyTimeTuringComplete @E encBits A ∧
      PolyTimeTuringComplete @EXP encBits A ∧
      ¬ PolyTimeTruthTableHard @E encBits A ∧
      ¬ PolyTimeTruthTableHard @EXP encBits A := by
  have hAE : turingLang ∈ E encBits :=
    setOf_mem_E_of_computableInPolyTime_pad computableInPolyTime_turingLangTest
  have hnot_E : ¬ PolyTimeTruthTableHard @E encBits turingLang := fun hhard =>
    not_polyTimeTruthTableReducible_turingDiagLang_turingLang
      (hhard encBits (towerDiagLang turingDiagAns)
        (towerDiagLang_mem_E computableInPolyTime_turingDiagAns))
  exact ⟨turingLang,
    ⟨hAE, BoundedHalting.polyTimeHard_E.polyTimeTuringHard_of_turing
      boundedHalting_polyTimeTuringReducible_turingLang⟩,
    ⟨E_subset_EXP hAE, BoundedHalting.polyTimeHard_EXP.polyTimeTuringHard_of_turing
      boundedHalting_polyTimeTuringReducible_turingLang⟩,
    hnot_E, fun hhard => hnot_E fun _ enc L hL => hhard enc L (E_subset_EXP hL)⟩

end Cslib.Complexity
