/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.LinearValuation
public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.EnvyFree
public import Mathlib.Data.Fintype.CardEmbedding
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# VCG (Clarke-pivot) payment identification for sponsored search

On the finite outcome space `Ω = Fin k ↪ ι` of full assignments of `k` distinct bidders to `k`
slots (nonempty when `k ≤ Fintype.card ι`), each bidder `j`'s linear valuation of an assignment `ω`
with scalar value `v j` is `v j * slotAlloc μ ω j` (`Mechanism.linearProfile (slotAlloc μ) v`,
`CslibFrontier.GameTheory.Mechanism.LinearValuation`).

This module identifies the Clarke-pivot payments of the library's general VCG mechanism
`Cslib.GameTheory.Mechanism.vcg` (`CslibFrontier.GameTheory.Mechanism.VCG`) on this environment with
the minimal nonnegative locally envy-free slot prices `minEnvyFreePrice` from
`CslibFrontier.GameTheory.Mechanism.SponsoredSearch.EnvyFree` ([LahaiePennockSaberiVohra2007],
§28.3.1–28.3.2, pp. 703–706).

In particular, for a bidder in slot `i` (`i : Fin k`) under an assortative/optimal outcome `σ` and
nonnegative values `v`, the VCG payment is
`∑ r ≥ i, (μ r - μ (r + 1)) * v (σ (r + 1))` (with `μ k = 0` and the last term using
`maxUnassignedValue v σ`), and every unassigned bidder pays `0`. For the three-bidder two-slot
example (`v₁ > v₂ > v₃ ≥ 0`, `μ₁ > μ₂ > 0`), bidder 1's total VCG payment is
`(μ₁ - μ₂) * v₂ + μ₂ * v₃` (per-click charge `(1 - μ₂/μ₁) * v₂ + (μ₂/μ₁) * v₃`), contrasting with
the printed formula `(1 - μ₂/μ₁) * v₂` on p. 704 of [LahaiePennockSaberiVohra2007] which omits the
`+(μ₂/μ₁) * v₃` term when `v₃ > 0`.

## Main results

* `Cslib.GameTheory.SponsoredSearch.vcg_payment_slot_eq_minEnvyFreePrice`: for any outcome rule
  `f` choosing an assortative assignment `σ` on `linearProfile (slotAlloc μ) v`, bidder `σ i` pays
  `minEnvyFreePrice μ v σ i`.
* `Cslib.GameTheory.SponsoredSearch.vcg_payment_unassigned_eq_zero`: every unassigned bidder pays
  `0`.

## References

* [S. Lahaie, D. M. Pennock, A. Saberi, and R. V. Vohra, *Sponsored Search Auctions*, Ch. 28 in
  *Algorithmic Game Theory*][LahaiePennockSaberiVohra2007]
-/

public section

namespace Cslib.GameTheory.SponsoredSearch

open Cslib.GameTheory.Mechanism

variable {k : ℕ} {ι : Type*}

private theorem sum_erase_linearProfile [Fintype ι] [DecidableEq ι] (μ : Fin k → ℝ) (v : ι → ℝ)
    (x : ι) (ω : Fin k ↪ ι) :
    ∑ j ∈ Finset.univ.erase x, linearProfile (slotAlloc μ) v j ω =
      welfare μ (Function.update v x 0) ω := by
  rw [← sum_slotAlloc_mul, Finset.sum_apply_update_of_mem (Finset.mem_univ x)
    (fun j a => slotAlloc μ ω j * a), mul_zero, zero_add]
  simp only [linearProfile_apply, linearValuation_apply, mul_comm]

/-- The assignment obtained from `σ` by dropping slot `t`, shifting slots `t + 1, …, k - 1` up by
one position, and placing `tail` into the last slot `k - 1`. -/
private def shiftUp (σ : Fin k ↪ ι) (t : Fin k) (tail : ι)
    (htail : ∀ r : Fin k, r ≠ t → tail ≠ σ r) : Fin k ↪ ι where
  toFun r :=
    if h : r.val < t.val then σ r
    else if h2 : r.val + 1 < k then σ ⟨r.val + 1, h2⟩
    else tail
  inj' a b hab := by
    have ha_case : ∀ r : Fin k,
        (r.val < t.val ∧ (if h : r.val < t.val then σ r
          else if h2 : r.val + 1 < k then σ ⟨r.val + 1, h2⟩ else tail) = σ r) ∨
        (t.val ≤ r.val ∧ ∃ h2 : r.val + 1 < k, (if h : r.val < t.val then σ r
          else if h2 : r.val + 1 < k then σ ⟨r.val + 1, h2⟩ else tail) = σ ⟨r.val + 1, h2⟩) ∨
        (t.val ≤ r.val ∧ r.val + 1 = k ∧ (if h : r.val < t.val then σ r
          else if h2 : r.val + 1 < k then σ ⟨r.val + 1, h2⟩ else tail) = tail) := by
      intro r
      by_cases h1 : r.val < t.val
      · left; exact ⟨h1, by simp only [h1, ↓reduceDIte]⟩
      · by_cases h2 : r.val + 1 < k
        · right; left; exact ⟨by omega, h2, by simp only [h1, h2, ↓reduceDIte]⟩
        · right; right; exact ⟨by omega, by omega, by simp only [h1, h2, ↓reduceDIte]⟩
    dsimp only at hab
    rcases ha_case a with ⟨ha1, ha⟩ | ⟨ha1, ha2, ha⟩ | ⟨ha1, ha2, ha⟩ <;>
      rcases ha_case b with ⟨hb1, hb⟩ | ⟨hb1, hb2, hb⟩ | ⟨hb1, hb2, hb⟩
    · exact σ.injective (ha.symm.trans (hab.trans hb))
    · have := congrArg Fin.val (σ.injective (ha.symm.trans (hab.trans hb)))
      exact absurd this (by dsimp; omega)
    · exact absurd (ha.symm.trans (hab.trans hb)).symm
        (htail a (Fin.ne_of_val_ne (by omega)))
    · have := congrArg Fin.val (σ.injective (ha.symm.trans (hab.trans hb)))
      exact absurd this (by dsimp; omega)
    · have h := congrArg Fin.val (σ.injective (ha.symm.trans (hab.trans hb)))
      apply Fin.ext; dsimp at h; omega
    · exact absurd (ha.symm.trans (hab.trans hb)).symm
        (htail ⟨a.val + 1, ha2⟩ (Fin.ne_of_val_ne (by dsimp; omega)))
    · exact absurd (ha.symm.trans (hab.trans hb))
        (htail b (Fin.ne_of_val_ne (by omega)))
    · exact absurd (ha.symm.trans (hab.trans hb))
        (htail ⟨b.val + 1, hb2⟩ (Fin.ne_of_val_ne (by dsimp; omega)))
    · apply Fin.ext; omega

private theorem shiftUp_lt (σ : Fin k ↪ ι) (t : Fin k) (tail : ι)
    (htail : ∀ r : Fin k, r ≠ t → tail ≠ σ r) {r : Fin k} (hr : r.val < t.val) :
    shiftUp σ t tail htail r = σ r :=
  dite_eq_left hr

private theorem shiftUp_mid (σ : Fin k ↪ ι) (t : Fin k) (tail : ι)
    (htail : ∀ r : Fin k, r ≠ t → tail ≠ σ r) {r : Fin k} (hge : t.val ≤ r.val)
    (h2 : r.val + 1 < k) :
    shiftUp σ t tail htail r = σ ⟨r.val + 1, h2⟩ :=
  (dite_eq_right (Nat.not_lt.mpr hge)).trans (dite_eq_left h2)

private theorem shiftUp_last (σ : Fin k ↪ ι) (t : Fin k) (tail : ι)
    (htail : ∀ r : Fin k, r ≠ t → tail ≠ σ r) {r : Fin k} (hlast : r.val + 1 = k) :
    shiftUp σ t tail htail r = tail :=
  (dite_eq_right (by omega)).trans (dite_eq_right (by omega))

private theorem shiftUp_value [DecidableEq ι] (v : ι → ℝ) (σ : Fin k ↪ ι) (t : Fin k) (tail : ι)
    (htail : ∀ r : Fin k, r ≠ t → tail ≠ σ r) (r : Fin k) :
    Function.update v (σ t) 0 (shiftUp σ t tail htail r) =
      if r.val < t.val then v (σ r)
      else if h : r.val + 1 < k then v (σ ⟨r.val + 1, h⟩)
      else Function.update v (σ t) 0 tail := by
  by_cases h1 : r.val < t.val
  · simp only [shiftUp_lt σ t tail htail h1, h1, ↓reduceIte]
    exact Function.update_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by omega))) 0 v
  · by_cases h2 : r.val + 1 < k
    · simp only [shiftUp_mid σ t tail htail (by omega) h2, h1, h2, ↓reduceIte, ↓reduceDIte]
      exact Function.update_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))) 0 v
    · simp only [shiftUp_last σ t tail htail (r := r) (by omega), h1, h2, ↓reduceIte, ↓reduceDIte]

private theorem clarkePivot_unassigned [Fintype ι] [DecidableEq ι]
    [Fintype (Fin k ↪ ι)] [Nonempty (Fin k ↪ ι)]
    {μ : Fin k → ℝ} {v : ι → ℝ} {σ : Fin k ↪ ι}
    (hσ : IsAssortative v σ) (hμ : Antitone μ) (hμ_nonneg : ∀ i, 0 ≤ μ i)
    (hv : ∀ j, 0 ≤ v j) {x : ι} (hx : x ∉ Set.range σ) :
    clarkePivot x (linearProfile (slotAlloc μ) v) =
      ∑ j ∈ Finset.univ.erase x, linearProfile (slotAlloc μ) v j σ := by
  have hσ' : IsAssortative (Function.update v x 0) σ :=
    ⟨fun a b hab => by
      simpa only [Function.comp_apply, Function.update_of_ne (fun h => hx ⟨a, h⟩),
        Function.update_of_ne (fun h => hx ⟨b, h⟩)] using hσ.antitone hab,
     fun i j hj => by
      rw [Function.update_of_ne (fun h => hx ⟨i, h⟩)]
      rcases eq_or_ne j x with rfl | hjx
      · simpa only [Function.update_self] using hv _
      · simpa only [Function.update_of_ne hjx] using hσ.unassigned_le i j hj⟩
  refine le_antisymm (Finset.sup'_le _ _ fun ω _ => ?_)
    (Finset.le_sup' (fun ω => ∑ j ∈ Finset.univ.erase x, linearProfile (slotAlloc μ) v j ω)
      (Finset.mem_univ σ))
  simpa only [sum_erase_linearProfile] using (hσ'.isOptimal hμ hμ_nonneg) ω

private theorem welfare_shiftUp_sub [Fintype ι] [DecidableEq ι]
    (μ : Fin k → ℝ) (v : ι → ℝ) (σ : Fin k ↪ ι) (t : Fin k)
    (tail : ι) (htail : ∀ r : Fin k, r ≠ t → tail ≠ σ r)
    (hval : Function.update v (σ t) 0 tail = maxUnassignedValue v σ) :
    welfare μ (Function.update v (σ t) 0) (shiftUp σ t tail htail) -
      ∑ j ∈ Finset.univ.erase (σ t), linearProfile (slotAlloc μ) v j σ =
      minEnvyFreePrice μ v σ t := by
  let v' := Function.update v (σ t) 0
  rw [sum_erase_linearProfile μ v (σ t) σ]
  have hold_eq : welfare μ v' σ = ∑ r : Fin k, if r = t then 0 else μ r * v (σ r) :=
    Finset.sum_congr rfl fun r _ => by split_ifs with hr <;> simp [v', hr, σ.injective.eq_iff]
  have hk : 0 < k := Fin.pos t
  let last : Fin k := ⟨k - 1, by omega⟩
  have hbelow_eq : ∑ r : Fin k, (if r = t then (0 : ℝ) else μ r * v (σ r)) =
      ∑ r : Fin k,
        (if r.val < t.val then μ r * v (σ r)
         else if h : r.val + 1 < k then μ ⟨r.val + 1, h⟩ * v (σ ⟨r.val + 1, h⟩) else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase (a := last) _ _ (Finset.mem_univ last)]
    have ⟨hlast_t, hlast_k⟩ : ¬last.val < t.val ∧ ¬last.val + 1 < k := by dsimp [last]; omega
    simp only [↓reduceIte, hlast_t, hlast_k, ↓reduceDIte, zero_add]
    refine (Finset.sum_bij (fun r (hr : r ∈ Finset.univ.erase last) =>
      if r.val < t.val then r else ⟨r.val + 1, by
        have := Fin.ext_iff.not.mp (Finset.ne_of_mem_erase hr)
        dsimp [last] at this; omega⟩)
      ?_ ?_ ?_ ?_).symm
    · intro r _
      split_ifs <;>
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff] <;> omega
    · intro a _ b _ hab
      split_ifs at hab <;> simp only [Fin.ext_iff] at hab ⊢ <;> omega
    · intro b hb
      have hbt : b.val ≠ t.val := Fin.ext_iff.not.mp (Finset.ne_of_mem_erase hb)
      by_cases hlt : b.val < t.val
      · exact ⟨b, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [last]; omega),
          Finset.mem_univ b⟩, by simp [hlt]⟩
      · refine ⟨⟨b.val - 1, by omega⟩, Finset.mem_erase.mpr
          ⟨Fin.ne_of_val_ne (by dsimp [last]; omega), Finset.mem_univ _⟩, ?_⟩
        dsimp only
        split_ifs <;> simp only [Fin.ext_iff] <;> omega
    · intro r hr
      have hrne : r.val ≠ k - 1 := Fin.ext_iff.not.mp (Finset.ne_of_mem_erase hr)
      by_cases hlt : r.val < t.val
      · simp [hlt, Fin.ne_of_val_ne hlt.ne]
      · have ⟨hsucc, hne⟩ : r.val + 1 < k ∧ r.val + 1 ≠ t.val := by omega
        simp [hlt, hsucc, Fin.ext_iff, hne]
  rw [welfare, hold_eq, hbelow_eq, ← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.subset_univ (Finset.Ici t)) fun r _ hr => by
      have hlt : r.val < t.val := Nat.lt_of_not_le (Finset.mem_Ici.not.mp hr : ¬t ≤ r)
      rw [shiftUp_value v σ t tail htail r]
      simp only [hlt, ↓reduceIte, sub_self],
    minEnvyFreePrice_eq_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hnotlt : ¬(r.val < t.val) := Nat.not_lt.mpr (Finset.mem_Ici.mp hr : t ≤ r)
  rw [shiftUp_value v σ t tail htail r]
  by_cases hsucc : r.val + 1 < k <;>
    simp only [nextSlotValue, hnotlt, hsucc, ↓reduceIte, ↓reduceDIte, hval] <;> ring

private theorem shiftUp_isAssortative [DecidableEq ι] {v : ι → ℝ} {σ : Fin k ↪ ι}
    (hσ : IsAssortative v σ) (t : Fin k) (tail : ι)
    (htail : ∀ r : Fin k, r ≠ t → tail ≠ σ r)
    (htail_le : ∀ r : Fin k, Function.update v (σ t) 0 tail ≤ v (σ r))
    (hunassigned : ∀ j : ι, j ∉ Set.range (shiftUp σ t tail htail) →
      Function.update v (σ t) 0 j ≤ Function.update v (σ t) 0 tail) :
    IsAssortative (Function.update v (σ t) 0) (shiftUp σ t tail htail) := by
  refine ⟨fun a b hab => ?_, fun i j hj => ?_⟩
  · change Function.update v (σ t) 0 (shiftUp σ t tail htail b) ≤
      Function.update v (σ t) 0 (shiftUp σ t tail htail a)
    rw [shiftUp_value v σ t tail htail a, shiftUp_value v σ t tail htail b]
    have hab' : a.val ≤ b.val := hab
    split_ifs <;> try omega
    exacts [hσ.antitone hab, hσ.antitone (Nat.le_succ_of_le hab'),
      hσ.antitone (Nat.succ_le_succ hab'), htail_le a, htail_le ⟨a.val + 1, ‹_›⟩, le_rfl]
  · have hle := hunassigned j hj
    rw [shiftUp_value v σ t tail htail i]
    split_ifs with hi1 hi2
    exacts [hle.trans (htail_le i), hle.trans (htail_le ⟨i.val + 1, hi2⟩), hle]

private theorem mem_range_shiftUp_of_ne {σ : Fin k ↪ ι} {t : Fin k} {tail : ι}
    {htail : ∀ r : Fin k, r ≠ t → tail ≠ σ r} {r : Fin k} (hrt : r ≠ t) :
    σ r ∈ Set.range (shiftUp σ t tail htail) := by
  rcases lt_or_gt_of_ne hrt with hlt | hgt
  · exact ⟨r, shiftUp_lt σ t tail htail hlt⟩
  · have ht_lt : t.val < r.val := hgt
    have hj : t.val ≤ r.val - 1 ∧ r.val - 1 + 1 = r.val := by omega
    exact ⟨_, (shiftUp_mid σ t tail htail (r := ⟨r.val - 1, by omega⟩) hj.1
      (hj.2.trans_lt r.isLt)).trans (congrArg σ (Fin.ext hj.2))⟩

/-- **VCG payment equals `minEnvyFreePrice`** ([LahaiePennockSaberiVohra2007], §28.3.1–28.3.2,
pp. 703–706): on the outcome space `Ω = Fin k ↪ ι` with linear valuations
`v j * slotAlloc μ ω j`, for any outcome rule `f` returning an assortative assignment `σ` on
nonnegative values `v` with weakly decreasing nonnegative CTRs `μ`, bidder `σ t`'s Clarke-pivot
VCG payment equals `minEnvyFreePrice μ v σ t`. -/
theorem vcg_payment_slot_eq_minEnvyFreePrice [Fintype ι] [DecidableEq ι]
    [Fintype (Fin k ↪ ι)] [Nonempty (Fin k ↪ ι)]
    (f : (ι → (Fin k ↪ ι) → ℝ) → Fin k ↪ ι) {μ : Fin k → ℝ} {v : ι → ℝ} {σ : Fin k ↪ ι}
    (hfσ : f (linearProfile (slotAlloc μ) v) = σ) (hσ : IsAssortative v σ)
    (hμ : Antitone μ) (hμ_nonneg : ∀ i, 0 ≤ μ i) (hv : ∀ j, 0 ≤ v j) (t : Fin k) :
    (vcg f).payment (linearProfile (slotAlloc μ) v) (σ t) = minEnvyFreePrice μ v σ t := by
  simp only [vcg, groves, hfσ]
  have hsolve (tail : ι) (htail : ∀ r : Fin k, r ≠ t → tail ≠ σ r)
      (hval : Function.update v (σ t) 0 tail = maxUnassignedValue v σ)
      (hassort : IsAssortative (Function.update v (σ t) 0) (shiftUp σ t tail htail)) :
      clarkePivot (σ t) (linearProfile (slotAlloc μ) v) -
        ∑ j ∈ Finset.univ.erase (σ t), linearProfile (slotAlloc μ) v j σ =
        minEnvyFreePrice μ v σ t := by
    have hpivot : clarkePivot (σ t) (linearProfile (slotAlloc μ) v) =
        welfare μ (Function.update v (σ t) 0) (shiftUp σ t tail htail) :=
      le_antisymm (Finset.sup'_le _ _ fun ω _ => by
          simpa only [sum_erase_linearProfile] using hassort.isOptimal hμ hμ_nonneg ω)
        (sum_erase_linearProfile μ v (σ t) (shiftUp σ t tail htail) ▸
          Finset.le_sup' (fun ω => ∑ j ∈ Finset.univ.erase (σ t),
            linearProfile (slotAlloc μ) v j ω) (Finset.mem_univ _))
    exact hpivot.symm ▸ welfare_shiftUp_sub μ v σ t tail htail hval
  by_cases hne : (Finset.univ \ Finset.univ.map σ).Nonempty
  · obtain ⟨jstar, hjmem, hjval⟩ := Finset.exists_mem_eq_sup' hne v
    have hjrange : jstar ∉ Set.range σ := by
      simpa [Set.mem_range] using (Finset.mem_sdiff.mp hjmem).2
    have htail : ∀ r : Fin k, r ≠ t → jstar ≠ σ r := fun r _ h => hjrange ⟨r, h.symm⟩
    have hjt : jstar ≠ σ t := fun h => hjrange ⟨t, h.symm⟩
    have hval : Function.update v (σ t) 0 jstar = maxUnassignedValue v σ := by
      simp [Function.update_of_ne hjt, maxUnassignedValue, hne, hjval]
    refine hsolve jstar htail hval (shiftUp_isAssortative hσ t jstar htail ?_ ?_)
    · intro r; rw [Function.update_of_ne hjt]; exact hσ.unassigned_le r jstar hjrange
    · intro j hj
      rw [hval]
      rcases eq_or_ne j (σ t) with rfl | hje
      · simpa only [Function.update_self] using maxUnassignedValue_nonneg hv σ
      · simpa only [Function.update_of_ne hje] using le_maxUnassignedValue v σ fun ⟨r, hr⟩ =>
          hj (hr ▸ mem_range_shiftUp_of_ne fun h => hje (hr.symm.trans (congrArg σ h)))
  · have htail : ∀ r : Fin k, r ≠ t → σ t ≠ σ r := fun r hr h => hr (σ.injective h).symm
    have hval : Function.update v (σ t) 0 (σ t) = maxUnassignedValue v σ := by
      simp [maxUnassignedValue, hne]
    refine hsolve (σ t) htail hval (shiftUp_isAssortative hσ t (σ t) htail
      (fun r => by simpa only [Function.update_self] using hv (σ r)) fun j hj => ?_)
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
        (Finset.mem_univ j))
    rcases eq_or_ne r t with rfl | hrt
    · exact (hj ⟨⟨k - 1, Nat.sub_lt (Fin.pos r) Nat.one_pos⟩,
        shiftUp_last σ r (σ r) htail (Nat.sub_add_cancel (Fin.pos r))⟩).elim
    · exact (hj (mem_range_shiftUp_of_ne hrt)).elim

/-- Every unassigned bidder pays `0` under the VCG mechanism on `Fin k ↪ ι`. -/
theorem vcg_payment_unassigned_eq_zero [Fintype ι] [DecidableEq ι]
    [Fintype (Fin k ↪ ι)] [Nonempty (Fin k ↪ ι)]
    (f : (ι → (Fin k ↪ ι) → ℝ) → Fin k ↪ ι) {μ : Fin k → ℝ} {v : ι → ℝ} {σ : Fin k ↪ ι}
    (hfσ : f (linearProfile (slotAlloc μ) v) = σ) (hσ : IsAssortative v σ)
    (hμ : Antitone μ) (hμ_nonneg : ∀ i, 0 ≤ μ i) (hv : ∀ j, 0 ≤ v j)
    {x : ι} (hx : x ∉ Set.range σ) :
    (vcg f).payment (linearProfile (slotAlloc μ) v) x = 0 := by
  simp only [vcg, groves, hfσ, clarkePivot_unassigned hσ hμ hμ_nonneg hv hx, sub_self]

end Cslib.GameTheory.SponsoredSearch
