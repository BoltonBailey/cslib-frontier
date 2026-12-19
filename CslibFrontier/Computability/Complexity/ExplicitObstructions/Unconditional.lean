/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ExplicitObstructions.Basic

import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Unconditional Sub-Threshold Explicit Obstructions

Unconditional polynomial-time explicit obstructions below the De Morgan formula (`n ^ 2`) and
Boolean circuit (`n`) sharp thresholds:

1. `hammingLayerObstruction c n`: pairs every weight-`c` string with `false` and every
   weight-`(c + 1)` string with `true`, yielding a polynomial-time explicit obstruction against
   `c * n`-leaf De Morgan formulas via Khrapchenko's bound
   (`exists_explicitFormulaObstructionAE_linear`) [Khrapchenko1971b].
2. `orSensitivityObstruction n`: pairs `0 ^ n` with `false` and each unit vector `eᵢ` with `true`
   (coinciding with `hammingLayerObstruction 0 n`), yielding a polynomial-time explicit obstruction
   against `(n - 2)`-gate Boolean circuits via essential-input counting
   (`exists_explicitCircuitObstructionAE_sublinear`).

## Main definitions

* `Cslib.Complexity.incTuples`: strictly increasing `k`-tuples of indices `< n`.
* `Cslib.Complexity.indicatorBits`: `n`-bit indicator vector of an index list.
* `Cslib.Complexity.hammingLayerObstruction`: unconditional Hamming-layer obstruction generator.
* `Cslib.Complexity.orSensitivityObstruction`: unconditional `OR`-sensitivity obstruction generator.

## References

* [L. Chen, C. Jin, R. R. Williams, *Sharp Threshold Results for Computational
  Complexity*][ChenJinWilliams2020]
* [V. M. Khrapchenko, *A method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
-/

public section

namespace Cslib.Complexity

open BitString Circuits Circuits.Boolean Filter Turing.MultiTapeTM

/-- Strictly increasing `k`-tuples of indices `< n`. -/
@[expose] def incTuples : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, n =>
    (incTuples k n).flatMap fun s =>
      ((List.range n).filter fun i => s.all fun j => decide (j < i)).map fun i => s ++ [i]

/-- Indicator bit list of length `n` for an index list `s`. -/
@[expose] def indicatorBits (n : ℕ) (s : List ℕ) : List Bool :=
  (List.range n).map fun i => s.any fun j => decide (j = i)

/-- Unconditional Hamming-layer obstruction generator: assigns `false` to every weight-`c` string
and `true` to every weight-`(c + 1)` string of length `n`. -/
@[expose] def hammingLayerObstruction (c n : ℕ) : List (List Bool × Bool) :=
  ((incTuples c n).map fun s => (indicatorBits n s, false)) ++
    ((incTuples (c + 1) n).map fun s => (indicatorBits n s, true))

private theorem incTuples_spec : ∀ k n s, s ∈ incTuples k n ↔
    s.length = k ∧ s.Pairwise (· < ·) ∧ ∀ i ∈ s, i < n
  | 0, _, s => by
      simp only [incTuples, List.mem_singleton]
      exact ⟨by rintro rfl; simp, fun ⟨h, _, _⟩ => List.eq_nil_of_length_eq_zero h⟩
  | k + 1, n, s => by
      simp only [incTuples, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        List.all_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, i, ⟨hi, hlt⟩, rfl⟩
        obtain ⟨hlen, hpw, hbd⟩ := (incTuples_spec k n t).mp ht
        refine ⟨by simp [hlen], List.pairwise_append.mpr
          ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb =>
            List.mem_singleton.mp hb ▸ hlt a ha⟩, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact hbd x hx
        · exact List.mem_singleton.mp hx ▸ hi
      · rintro ⟨hlen, hpw, hbd⟩
        rcases List.eq_nil_or_concat s with rfl | ⟨t, i, rfl⟩
        · simp at hlen
        · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
            Nat.add_right_cancel_iff] at hlen
          rw [List.concat_eq_append, List.pairwise_append] at hpw
          rw [List.concat_eq_append] at hbd
          exact ⟨t, (incTuples_spec k n t).mpr
            ⟨hlen, hpw.1, fun x hx => hbd x (List.mem_append_left _ hx)⟩, i,
            ⟨hbd i (List.mem_append_right _ (List.mem_singleton_self _)),
              fun x hx => hpw.2.2 x hx i (List.mem_singleton_self _)⟩, List.concat_eq_append.symm⟩

private theorem nodup_incTuples : ∀ k n, (incTuples k n).Nodup
  | 0, _ => by simp [incTuples]
  | k + 1, n => by
      rw [incTuples, List.nodup_flatMap]
      refine ⟨fun _ _ => (List.nodup_range.filter _).map fun _ _ h => by simpa using h,
        (nodup_incTuples k n).imp fun hne _ hx₁ hx₂ => ?_⟩
      simp only [List.mem_map] at hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := hx₁
      obtain ⟨_, _, heq⟩ := hx₂
      have hpref := congrArg List.dropLast heq
      simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
        List.dropLast_singleton, List.append_nil] at hpref
      exact hne hpref.symm

@[local simp]
private theorem indicatorBits_length (n : ℕ) (s : List ℕ) : (indicatorBits n s).length = n := by
  simp [indicatorBits]

private theorem indicatorBits_getElem {n i : ℕ} (hi : i < n) (s : List ℕ) :
    (indicatorBits n s)[i]'(by simp [hi]) = decide (i ∈ s) := by
  simp only [indicatorBits, List.getElem_map, List.getElem_range]
  exact Bool.eq_iff_iff.mpr <| by
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨_, hj, hji⟩ => hji ▸ hj, fun h => ⟨i, h, rfl⟩⟩

private theorem indicatorBits_count_true {n : ℕ} {s : List ℕ}
    (hpw : s.Pairwise (· < ·)) (hbd : ∀ i ∈ s, i < n) :
    (indicatorBits n s).count true = s.length := by
  rw [indicatorBits, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have hfilt : ((List.range n).filter
      ((fun b => b == true) ∘ fun i => s.any fun j => decide (j = i))) =
      ((List.range n).filter fun i => decide (i ∈ s)) :=
    List.filter_congr fun i _ => Bool.eq_iff_iff.mpr <| by
      simp only [Function.comp_apply, beq_true, List.any_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨_, hj, hji⟩ => hji ▸ hj, fun h => ⟨i, h, rfl⟩⟩
  rw [hfilt, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← List.toFinset_card_of_nodup (hpw.imp ne_of_lt)]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    and_iff_right_iff_imp]
  exact hbd i

private theorem eq_of_indicatorBits_eq {n : ℕ} {s₁ s₂ : List ℕ}
    (hp₁ : s₁.Pairwise (· < ·)) (hp₂ : s₂.Pairwise (· < ·))
    (hb₁ : ∀ i ∈ s₁, i < n) (hb₂ : ∀ i ∈ s₂, i < n)
    (heq : indicatorBits n s₁ = indicatorBits n s₂) : s₁ = s₂ := by
  have hmem : ∀ i, i ∈ s₁ ↔ i ∈ s₂ := fun i => by
    by_cases hi : i < n
    · have h := congrArg (fun l => l.getD i false) heq
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ (by simp [hi]),
        indicatorBits_getElem hi, indicatorBits_getElem hi] at h
      simpa using h
    · exact ⟨fun h => absurd (hb₁ i h) hi, fun h => absurd (hb₂ i h) hi⟩
  exact ((List.perm_ext_iff_of_nodup (hp₁.imp ne_of_lt) (hp₂.imp ne_of_lt)).mpr hmem).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ => (h₁.trans h₂).false.elim) hp₁ hp₂

private theorem nodup_map_indicatorBits (k n : ℕ) :
    ((incTuples k n).map (indicatorBits n)).Nodup :=
  (nodup_incTuples k n).map_on fun s₁ hs₁ s₂ hs₂ heq => by
    obtain ⟨_, hp₁, hb₁⟩ := (incTuples_spec k n s₁).mp hs₁
    obtain ⟨_, hp₂, hb₂⟩ := (incTuples_spec k n s₂).mp hs₂
    exact eq_of_indicatorBits_eq hp₁ hp₂ hb₁ hb₂ heq

/-- `hammingLayerObstruction c n` is a valid partial-function table on `n`-bit inputs. -/
theorem isValid_hammingLayerObstruction (c n : ℕ) :
    IsValidObstructionTable n (hammingLayerObstruction c n) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [hammingLayerObstruction, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩ <;> exact indicatorBits_length n s
  · simp only [hammingLayerObstruction, List.map_append, List.map_map, Function.comp_def,
      List.nodup_append]
    refine ⟨nodup_map_indicatorBits c n, nodup_map_indicatorBits (c + 1) n, ?_⟩
    rintro x hx₁ _ hx₂ rfl
    obtain ⟨s₁, hs₁, heq₁⟩ := List.mem_map.mp hx₁
    obtain ⟨s₂, hs₂, heq₂⟩ := List.mem_map.mp hx₂
    obtain ⟨hl₁, hp₁, hb₁⟩ := (incTuples_spec c n s₁).mp hs₁
    obtain ⟨hl₂, hp₂, hb₂⟩ := (incTuples_spec (c + 1) n s₂).mp hs₂
    have hc1 := indicatorBits_count_true hp₁ hb₁
    have hc2 := indicatorBits_count_true hp₂ hb₂
    rw [heq₁.trans heq₂.symm] at hc1
    omega

/-- Membership characterization of `hammingLayerObstruction`: `(x, b)` appears iff `x` has length
`n` and Hamming weight `c` (when `b = false`) or `c + 1` (when `b = true`). -/
theorem mem_hammingLayerObstruction {c n : ℕ} {x : List Bool} {b : Bool} :
    (x, b) ∈ hammingLayerObstruction c n ↔
      x.length = n ∧ x.count true = if b then c + 1 else c := by
  constructor
  · intro hmem
    simp only [hammingLayerObstruction, List.mem_append, List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with ⟨s, hs, rfl, rfl⟩ | ⟨s, hs, rfl, rfl⟩
    · obtain ⟨hlen, hpw, hbd⟩ := (incTuples_spec c n s).mp hs
      exact ⟨indicatorBits_length n s, by rw [indicatorBits_count_true hpw hbd, hlen]; rfl⟩
    · obtain ⟨hlen, hpw, hbd⟩ := (incTuples_spec (c + 1) n s).mp hs
      exact ⟨indicatorBits_length n s, by rw [indicatorBits_count_true hpw hbd, hlen]; rfl⟩
  · rintro ⟨hxlen, hcnt⟩
    let s : List ℕ := (List.range n).filter fun i => if h : i < n then x[i]'(hxlen ▸ h) else false
    have hpw : s.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hbd : ∀ i ∈ s, i < n := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
    have hind : indicatorBits n s = x := by
      refine List.ext_getElem (by simp [hxlen]) fun i hi _ => ?_
      have hin : i < n := by simpa using hi
      rw [indicatorBits_getElem hin]
      exact Bool.eq_iff_iff.mpr (by simp [s, hin])
    have hlen : s.length = if b then c + 1 else c := by
      rw [← indicatorBits_count_true hpw hbd, hind, hcnt]
    simp only [hammingLayerObstruction, List.mem_append, List.mem_map]
    cases b
    · exact Or.inl ⟨s, (incTuples_spec c n s).mpr ⟨by simpa using hlen, hpw, hbd⟩, by simp [hind]⟩
    · exact Or.inr ⟨s, (incTuples_spec (c + 1) n s).mpr ⟨by simpa using hlen, hpw, hbd⟩,
        by simp [hind]⟩

/-- **Khrapchenko lower bound on `hammingLayerObstruction c n`**: every De Morgan formula
consistent with `hammingLayerObstruction c n` has leaf size at least `(c + 1) * (n - c)`, so
`hammingLayerObstruction c n` is a formula obstruction against leaf size `S < (c + 1) * (n - c)`
[Khrapchenko1971b]. -/
theorem isFormulaObstruction_hammingLayerObstruction {c n S : ℕ}
    (hS : S < (c + 1) * (n - c)) :
    IsFormulaObstruction n S (hammingLayerObstruction c n) := by
  have hcn : c + 1 ≤ n := by
    by_contra hlt
    simp [Nat.sub_eq_zero_of_le (by omega : n ≤ c)] at hS
  refine ⟨isValid_hammingLayerObstruction c n, fun f hf hag => ?_⟩
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq f
  have hlayer (b : Bool) (a : BitString n)
      (ha : a ∈ BitString.weightLayer n (if b then c + 1 else c)) :
      F.eval interpretation a = b := by
    rw [hF]
    exact hag a b (mem_hammingLayerObstruction.mpr
      ⟨List.length_ofFn, (List.count_ofFn a true).trans (BitString.mem_weightLayer.mp ha)⟩)
  have hlb : (n - c) * (c + 1) ≤ F.leafSize :=
    F.mul_le_leafSize (A := BitString.weightLayer n (c + 1)) (B := BitString.weightLayer n c)
      (hlayer true) (hlayer false) (BitString.weightLayer_nonempty hcn)
      (fun _ => le_card_neighbors_weight_pred) (fun _ => le_card_neighbors_weight_succ)
  rw [mul_comm] at hlb
  omega

/-- Enumerating strictly increasing `k`-tuples `< n` is computable in polynomial time. -/
theorem computableInPolyTime_incTuples : ∀ k : ℕ,
    ComputableInPolyTime (incTuples k) encUnary (encList (encList encUnary))
  | 0 => ComputableInPolyTime.const [[]]
  | k + 1 => by
      have ih := computableInPolyTime_incTuples k
      have hfilt : ComputableInPolyTime
          (fun p : ℕ × List ℕ =>
            (List.range p.1).filter fun i => p.2.all fun j => decide (j < i))
          (encProd encUnary (encList encUnary)) (encList encUnary) :=
        ComputableInPolyTime.filterWithInput (by polytime) (by polytime)
      exact ComputableInPolyTime.flatMapWithInput ih
        (ComputableInPolyTime.mapWithInput hfilt (by polytime))

/-- Constructing the `n`-bit indicator vector of an index list is computable in polynomial
time. -/
theorem computableInPolyTime_indicatorBits :
    ComputableInPolyTime (fun p : ℕ × List ℕ => indicatorBits p.1 p.2)
      (encProd encUnary (encList encUnary)) encBits := by
  polytime [indicatorBits]

/-- For each constant `c : ℕ`, `hammingLayerObstruction c` is computable in polynomial time. -/
theorem computableInPolyTime_hammingLayerObstruction (c : ℕ) :
    ComputableInPolyTime (hammingLayerObstruction c) encUnary encObstruction := by
  have hmap (k : ℕ) (b : Bool) : ComputableInPolyTime
      (fun n : ℕ => (incTuples k n).map fun s => (indicatorBits n s, b))
      encUnary encObstruction := by
    have hind := computableInPolyTime_indicatorBits
    exact ComputableInPolyTime.mapWithInput (computableInPolyTime_incTuples k) (by polytime)
  unfold hammingLayerObstruction
  have hc0 := hmap c false
  have hc1 := hmap (c + 1) true
  polytime

/-- **Unconditional linear explicit obstruction for De Morgan formulas**: for every constant
`c : ℕ`, `hammingLayerObstruction c` is a polynomial-time explicit obstruction against `c * n`-leaf
De Morgan formulas. -/
theorem exists_explicitFormulaObstructionAE_linear (c : ℕ) :
    HasExplicitFormulaObstructionAE (fun n => c * n) := by
  refine ⟨hammingLayerObstruction c, computableInPolyTime_hammingLayerObstruction c,
    eventually_atTop.mpr ⟨(c + 1) * c + 1, fun n hn =>
      isFormulaObstruction_hammingLayerObstruction ?_⟩⟩
  have hcn : c ≤ n := by nlinarith
  zify [hcn]
  nlinarith

/-- Unconditional `OR`-sensitivity obstruction generator: lists `(0 ^ n, false)` together with
`(e_i, true)` for every `i < n`. -/
@[expose] def orSensitivityObstruction (n : ℕ) : List (List Bool × Bool) :=
  (List.replicate n false, false) ::
    (List.range n).map fun i => ((List.range n).map fun j => decide (j = i), true)

private theorem orSensitivityObstruction_eq_hammingLayer (n : ℕ) :
    orSensitivityObstruction n = hammingLayerObstruction 0 n := by
  simp only [orSensitivityObstruction, hammingLayerObstruction, incTuples, indicatorBits,
    List.any_nil, List.map_const', List.length_range, List.all_nil, List.filter_true,
    List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
    List.map_nil, List.cons_append, List.map_map, Function.comp_def, List.any_cons, Bool.or_false]
  congr 1
  refine List.map_congr_left fun i _ => congrArg (·, true) ?_
  exact List.map_congr_left fun j _ => by simp [eq_comm]

/-- **Unconditional essential-input circuit obstruction**: `orSensitivityObstruction n` is a valid
circuit obstruction against every gate-count bound `S` with `S + 1 < n`. -/
theorem isCircuitObstruction_orSensitivityObstruction {n S : ℕ} (hS : S + 1 < n) :
    IsCircuitObstruction n S (orSensitivityObstruction n) := by
  rw [orSensitivityObstruction_eq_hammingLayer]
  refine ⟨isValid_hammingLayerObstruction 0 n, fun f hf hag => ?_⟩
  obtain ⟨C, hC, hCsize⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  have hess : ∀ k : Fin n, EssentialAt (single f) k := fun k => by
    refine ⟨fun _ => false, fun i => decide (i = k), fun j hj => by simp [hj], fun heq => ?_⟩
    have h0 := hag (fun _ => false) false
      (mem_hammingLayerObstruction.mpr ⟨List.length_ofFn, by simp [List.count_replicate]⟩)
    have hk := hag (fun i : Fin n => decide (i = k)) true
      (mem_hammingLayerObstruction.mpr ⟨List.length_ofFn, by
        simp [Finset.filter_eq']⟩)
    have h0' := congrFun heq 0
    simp only [single_apply, h0, hk] at h0'
    exact Bool.false_ne_true h0'
  have hlb := C.essential_le_size (selected := Finset.univ) hC (fun k _ => hess k)
    (Circuit.fanInAtMost_of_arity_le Boolean.arity_le_two C)
  simp only [Finset.card_univ, Fintype.card_fin] at hlb
  omega

/-- **Unconditional sublinear explicit obstruction for Boolean circuits**:
`orSensitivityObstruction` is a polynomial-time explicit obstruction against `(n - 2)`-gate
Boolean circuits. -/
theorem exists_explicitCircuitObstructionAE_sublinear :
    HasExplicitCircuitObstructionAE (fun n => n - 2) :=
  ⟨orSensitivityObstruction,
    (computableInPolyTime_hammingLayerObstruction 0).of_enc_eq fun n =>
      congrArg encObstruction (orSensitivityObstruction_eq_hammingLayer n),
    eventually_atTop.mpr ⟨2, fun n hn =>
      isCircuitObstruction_orSensitivityObstruction (S := n - 2) (by omega)⟩⟩

end Cslib.Complexity
