/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.RelaxedError
import CslibFrontier.Computability.Complexity.Classes.SharpP.Probability
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# Placing eventually constant-gap PPT deciders in `BPP`

Any uniform strict PPT Boolean program `D : α → ProbComp Bool` that separates members and
non-members of a language `L` by a constant probability gap `s < c` on all inputs of encoded
length at least `N₀` places `L ∈ BPP enc` (`Cslib.Complexity.mem_BPP_of_isPPTOn_eventually_gap`).
Degenerate thresholds (`1 ≤ s` or `c ≤ 0`) make `L` or `Lᶜ` finite; otherwise clamping `[s, c]` to
`[0, 1]` and shifting the seeded evaluator of `D` with one fair coin bit plus a fixed `k`-bit
dyadic threshold (`ofBits u < a`) centers the acceptance interval around `1 / 2`, after which
`Cslib.Complexity.BPPWithError_subset_BPP` amplifies the constant gap and handles short inputs.

## Main results

* `Cslib.Complexity.mem_BPP_of_isPPTOn_eventually_gap`: any uniform strict PPT Boolean program
  separating `L` with an eventual constant probability gap `s < c` places `L ∈ BPP enc`.
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.Probability Turing.MultiTapeTM

/-- Shifting a deterministic seeded evaluator `evalD` by one fair coin bit and a `k`-bit threshold
`ofBits u < a` (`a ≤ 2 ^ k`) averages its acceptance probability with `a / 2 ^ k`. -/
private theorem prob_shifted_seeded_evaluator {α : Type} (evalD : α → List Bool → Bool)
    {k a : ℕ} (ha : a ≤ 2 ^ k) (x : α) (m : ℕ) :
    let V : α × List Bool → Bool := fun p =>
      if p.2.headD false then evalD p.1 (p.2.drop (k + 1))
      else decide (ofBits ((p.2.drop 1).take k) < a)
    (acceptCount V x (1 + (k + m)) : ℝ) / (2 : ℝ) ^ (1 + (k + m)) =
      (Pr[(BitString.uniformList m).map (evalD x)] + (a : ℝ) / (2 : ℝ) ^ k) / 2 := by
  intro V
  have hval (r : Fin k → Bool) : ofBits (List.ofFn r) = (BitString.equivFin k r : ℕ) := by
    rw [← BitString.lsbValue_ofFn r, BitString.lsbValue_eq_binaryValue_reverse, ← ofBits_reverse,
      List.reverse_reverse]
  have hcard : (Finset.univ.filter fun r : Fin k → Bool =>
      decide (ofBits (List.ofFn r) < a) = true).card = a :=
    (Finset.card_bij (fun r _ => (BitString.equivFin k r : ℕ))
      (fun r hr => by simpa [hval] using hr)
      (fun _ _ _ _ h => (BitString.equivFin k).injective (Fin.ext h))
      (fun i hi => ⟨(BitString.equivFin k).symm ⟨i, (Finset.mem_range.mp hi).trans_le ha⟩,
        by simpa [hval] using hi, by simp⟩)).trans (Finset.card_range a)
  have hlaw : (BitString.uniformList (1 + (k + m))).map (fun r => V (x, r)) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        if b then (BitString.uniformList m).map (evalD x)
        else (BitString.uniformList k).map fun u => decide (ofBits u < a) := by
    rw [show 1 + (k + m) = (k + m) + 1 by omega, BitString.uniformList_succ, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    have hsplit := BitString.uniformList_bind_split k m (fun u w =>
      PMF.pure (if b then evalD x w else decide (ofBits u < a)))
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    change (BitString.uniformList (k + m)).bind (fun t =>
      PMF.pure (if b then evalD x (t.drop k) else decide (ofBits (t.take k) < a))) = _
    rw [hsplit]
    cases b <;> simp [PMF.bind_const, PMF.map, Function.comp_def]
  rw [← uniformList_acceptCount_toReal V x (1 + (k + m)), hlaw]
  change (((PMF.uniformOfFintype Bool).bind _) true).toReal = _
  simp only [PMF.bind_apply, tsum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ↓reduceIte, Bool.false_eq_true, BitString.uniformList_map_apply, hcard]
  ennreal_to_real
  ring

/-- Core case of `mem_BPP_of_isPPTOn_eventually_gap` where `0 ≤ s < c ≤ 1`. -/
private theorem mem_BPP_of_isPPTOn_eventually_gap_unit {α : Type} {enc : α ↪ List Bool}
    {L : Set α} {D : α → ProbComp Bool} {c s : ℝ} {N₀ : ℕ}
    (hD : IsPPTOn enc encBool D) (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1)
    (hyes : ∀ x, N₀ ≤ (enc x).length → x ∈ L → c ≤ Pr[D x])
    (hno : ∀ x, N₀ ≤ (enc x).length → x ∉ L → Pr[D x] ≤ s) :
    L ∈ BPP enc := by
  have hgap : 0 < c - s := sub_pos.mpr hsc
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / (c - s))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow_gt : 4 / (c - s) < (2 : ℝ) ^ k :=
    hk.trans (by exact_mod_cast Nat.lt_two_pow_self (n := k))
  let a : ℕ := Nat.floor ((1 - (c + s) / 2) * (2 : ℝ) ^ k)
  have ha_le_r : (a : ℝ) ≤ (1 - (c + s) / 2) * (2 : ℝ) ^ k :=
    Nat.floor_le (mul_nonneg (by linarith) hpow_pos.le)
  have ha_gt_r : (1 - (c + s) / 2) * (2 : ℝ) ^ k - 1 < (a : ℝ) := by
    linarith [Nat.lt_floor_add_one ((1 - (c + s) / 2) * (2 : ℝ) ^ k)]
  have ha_le : a ≤ 2 ^ k := by exact_mod_cast (ha_le_r.trans (by nlinarith) : (a : ℝ) ≤ (2 : ℝ) ^ k)
  have hlow : 1 - c + (c - s) / 4 < (a : ℝ) / (2 : ℝ) ^ k :=
    (lt_div_iff₀ hpow_pos).mpr (by
      rw [div_lt_iff₀ hgap] at hpow_gt
      nlinarith)
  have hhigh : (a : ℝ) / (2 : ℝ) ^ k ≤ 1 - s - (c - s) / 2 :=
    (div_le_iff₀ hpow_pos).mpr (by linarith)
  obtain ⟨c_e, d_e, evalD, hevalD, hlaw⟩ := hD.exists_seeded_evaluator
  let p : Polynomial ℕ := Polynomial.C (1 + k) + Polynomial.C c_e * (Polynomial.X + 1) ^ d_e
  let V : α × List Bool → Bool := fun q =>
    if q.2.headD false then evalD q.1 (q.2.drop (k + 1))
    else decide (ofBits ((q.2.drop 1).take k) < a)
  have hV : ComputableInPolyTime V (encProd enc encBits) encBool := by
    dsimp only [V]
    realize_ppt
  let ε : ℕ → ℝ := fun n => if n < N₀ then 1 else 1 / 2 - (c - s) / 8
  have hmem_err : L ∈ BPPWithError enc ε := by
    refine ⟨p, V, hV, fun x => ?_⟩
    have hp : p.eval (enc x).length = 1 + (k + c_e * ((enc x).length + 1) ^ d_e) := by
      simp [p]
      omega
    have hprob := prob_shifted_seeded_evaluator evalD ha_le x (c_e * ((enc x).length + 1) ^ d_e)
    rw [← hp, ← hlaw x] at hprob
    have hpow' : (0 : ℝ) < (2 : ℝ) ^ p.eval (enc x).length := by positivity
    by_cases hlt : (enc x).length < N₀
    · refine ⟨fun _ => by simp [ε, hlt], fun _ => ?_⟩
      simp only [ε, ite_eq_left hlt, one_mul]
      exact_mod_cast acceptCount_le_two_pow (V := V) (a := x) (n := p.eval (enc x).length)
    · simp only [ε, ite_eq_right hlt]
      exact ⟨fun hxL => (le_div_iff₀ hpow').mp (by linarith [hyes x (not_lt.mp hlt) hxL]),
        fun hxL => (div_le_iff₀ hpow').mp (by linarith [hno x (not_lt.mp hlt) hxL])⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / (c - s))
  have hMpos : 0 < M := by exact_mod_cast (div_pos (by norm_num) hgap).trans hM
  refine BPPWithError_subset_BPP (Polynomial.C M)
    (Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ⟨by simpa using hMpos, ?_⟩⟩) hmem_err
  simp only [ε, ite_eq_right (not_lt.mpr hn), Polynomial.eval_C]
  rw [div_lt_iff₀ hgap] at hM
  have : 1 / (M : ℝ) ≤ (c - s) / 8 :=
    (div_le_div_iff₀ (Nat.cast_pos.mpr hMpos) (by norm_num : (0 : ℝ) < 8)).mpr (by linarith)
  linarith

/-- **Eventually constant-gap PPT deciders place a language in `BPP`.**
If a uniform strict PPT Boolean program `D : α → ProbComp Bool` separates members and non-members
of `L` by any constant gap `s < c` on all inputs of encoded length at least `N₀`, then
`L ∈ BPP enc`. Small inputs of length `< N₀` are handled by finite lookup and any off-center
interval `[s, c]` is shifted across `1 / 2` with a constant-size dyadic bias coin. -/
theorem mem_BPP_of_isPPTOn_eventually_gap {α : Type} {enc : α ↪ List Bool}
    {L : Set α} {D : α → ProbComp Bool} {c s : ℝ} {N₀ : ℕ}
    (hD : IsPPTOn enc encBool D) (hsc : s < c)
    (hyes : ∀ x, N₀ ≤ (enc x).length → x ∈ L → c ≤ Pr[D x])
    (hno : ∀ x, N₀ ≤ (enc x).length → x ∉ L → Pr[D x] ≤ s) :
    L ∈ BPP enc := by
  by_cases hs1 : 1 ≤ s
  · have hfin : L.Finite :=
      ((List.finite_length_lt Bool N₀).preimage_embedding enc).subset fun x hx => by
        by_contra hge
        linarith [hyes x (not_lt.mp hge) hx, PMF.toReal_apply_le_one (ProbComp.eval (D x)) true]
    exact P_subset_BPP hfin.mem_P
  · by_cases hc0 : c ≤ 0
    · have hfin : Lᶜ.Finite :=
        ((List.finite_length_lt Bool N₀).preimage_embedding enc).subset fun x hx => by
          by_contra hge
          linarith [hno x (not_lt.mp hge) hx, (ENNReal.toReal_nonneg : 0 ≤ Pr[D x])]
      simpa only [compl_compl] using compl_mem_BPP (P_subset_BPP hfin.mem_P)
    · push Not at hs1 hc0
      exact mem_BPP_of_isPPTOn_eventually_gap_unit hD (le_max_left 0 s)
        (max_lt (lt_min zero_lt_one hc0) (lt_min hs1 hsc)) (min_le_left 1 c)
        (fun x hx hxL => (min_le_right 1 c).trans (hyes x hx hxL))
        (fun x hx hxL => (hno x hx hxL).trans (le_max_right 0 s))

end Cslib.Complexity
