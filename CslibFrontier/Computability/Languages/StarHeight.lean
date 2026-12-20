/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.DFA
public import Mathlib.Computability.RegularExpressions
import Cslib.Computability.Languages.RegularLanguage

/-!
# Star height of regular expressions and languages

The star height of an ordinary regular expression counts its maximum nesting depth of Kleene stars.
The height of a regular language is the least height among expressions denoting it. These are the
ordinary star-height definitions in [Yu1997, §3.4, p. 77]. The two checks from Example 3.5
include an expression of height two whose language has height one: `a(aaa*)*` denotes the same
language as `a + aaaa*`.

## Main definitions

* `Cslib.ForMathlib.RegularExpression.starHeight`: the maximum nesting depth of Kleene stars.
* `Cslib.Language.IsRegular.starHeight`: the least such depth for a regular language.

## Main results

* `Cslib.Language.IsRegular.starHeight_le_iff`: a language has height at most `k` exactly when it
  has an expression of height at most `k`.
* `Cslib.Language.IsRegular.starHeight_eq_zero_iff`: height zero characterizes finite languages.
-/

public section

open scoped Computability

namespace Cslib.ForMathlib.RegularExpression

variable {α : Type*}

/-- The maximum number of nested Kleene stars in a regular expression. -/
@[expose] def starHeight : RegularExpression α → ℕ
  | .zero | .epsilon | .char _ => 0
  | .plus r s | .comp r s => max (starHeight r) (starHeight s)
  | .star r => starHeight r + 1

/-- A regular expression of star height zero denotes a finite language. -/
theorem finite_matches'_of_starHeight_eq_zero (r : RegularExpression α)
    (h : starHeight r = 0) : (r.matches' : Set (List α)).Finite := by
  induction r with
  | zero => exact Set.finite_empty
  | epsilon => exact Set.finite_singleton _
  | char a => exact Set.finite_singleton _
  | plus r s hr hs =>
    change max (starHeight r) (starHeight s) = 0 at h
    have hl : starHeight r = 0 := by omega
    have hh : starHeight s = 0 := by omega
    exact (hr hl).union (hs hh)
  | comp r s hr hs =>
    change max (starHeight r) (starHeight s) = 0 at h
    have hl : starHeight r = 0 := by omega
    have hh : starHeight s = 0 := by omega
    exact (hr hl).image2 _ (hs hh)
  | star r =>
    change starHeight r + 1 = 0 at h
    omega

end Cslib.ForMathlib.RegularExpression

namespace Cslib.Language

open Cslib.ForMathlib.RegularExpression (starHeight finite_matches'_of_starHeight_eq_zero)

variable {α : Type*}

private theorem exists_starHeight_zero_singleton (w : List α) :
    ∃ r : RegularExpression α, starHeight r = 0 ∧ r.matches' = {w} := by
  induction w with
  | nil => exact ⟨.epsilon, rfl, rfl⟩
  | cons a w ih =>
    obtain ⟨r, hr, hm⟩ := ih
    refine ⟨.comp (.char a) r, ?_, ?_⟩
    · change max 0 (starHeight r) = 0
      simp only [hr, max_self]
    · change ({[a]} : Language α) * r.matches' = {a :: w}
      rw [hm, _root_.Language.mul_def]
      change Set.image2 (· ++ ·) ({[a]} : Set (List α)) {w} = {a :: w}
      exact Set.image2_singleton

/-- Every finite language has a regular expression of star height zero. -/
theorem exists_starHeight_zero_of_finite {L : Language α} (h : (L : Set (List α)).Finite) :
    ∃ r : RegularExpression α, starHeight r = 0 ∧ r.matches' = L := by
  induction L, h using Set.Finite.induction_on with
  | empty => exact ⟨.zero, rfl, rfl⟩
  | @insert w L _ _ ih =>
    obtain ⟨r, hr, hm⟩ := ih
    obtain ⟨s, hs, hn⟩ := exists_starHeight_zero_singleton w
    refine ⟨.plus s r, ?_, ?_⟩
    · change max (starHeight s) (starHeight r) = 0
      simp only [hs, hr, max_self]
    · change s.matches' + r.matches' = insert w L
      rw [hn, hm]
      exact Set.singleton_union

private theorem IsRegular.exists_starHeight [Finite α] {L : Language α}
    (h : _root_.Language.IsRegular L) :
    ∃ n, ∃ r : RegularExpression α, r.matches' = L ∧ starHeight r = n := by
  obtain ⟨r, hr⟩ := (Cslib.Language.IsRegular.iff_regex (l := L)).mp h
  exact ⟨starHeight r, r, hr.symm, rfl⟩

/-- The least star height of an expression denoting a regular language over a finite alphabet. -/
noncomputable def IsRegular.starHeight [Finite α] {L : Language α}
    (h : _root_.Language.IsRegular L) : ℕ :=
  haveI := Classical.propDecidable
  Nat.find (IsRegular.exists_starHeight h)

/-- A bound on the language's star height is witnessed by an expression within that bound. -/
theorem IsRegular.starHeight_le_iff [Finite α] {L : Language α}
    (h : _root_.Language.IsRegular L) (k : ℕ) :
    IsRegular.starHeight h ≤ k ↔
      ∃ r : RegularExpression α, r.matches' = L ∧
        Cslib.ForMathlib.RegularExpression.starHeight r ≤ k := by
  classical
  unfold IsRegular.starHeight
  constructor
  · intro hk
    obtain ⟨r, hr, hh⟩ := Nat.find_spec (IsRegular.exists_starHeight h)
    exact ⟨r, hr, hh.le.trans hk⟩
  · rintro ⟨r, hr, hk⟩
    exact (Nat.find_min' (IsRegular.exists_starHeight h) ⟨r, hr, rfl⟩).trans hk

/-- A regular language over a finite alphabet has star height zero exactly when it is finite. -/
theorem IsRegular.starHeight_eq_zero_iff [Finite α] {L : Language α}
    (h : _root_.Language.IsRegular L) :
    IsRegular.starHeight h = 0 ↔ (L : Set (List α)).Finite := by
  rw [← Nat.le_zero, IsRegular.starHeight_le_iff h]
  constructor
  · rintro ⟨r, rfl, hr⟩
    exact finite_matches'_of_starHeight_eq_zero r (Nat.le_zero.mp hr)
  · intro hfin
    obtain ⟨r, hr, hm⟩ := exists_starHeight_zero_of_finite hfin
    exact ⟨r, hm, Nat.le_zero.mpr hr⟩

-- Yu [Yu1997, §3.4, Example 3.5, p. 77], first expression.
private example (a b c : α) :
    let a := RegularExpression.char a
    let b := RegularExpression.char b
    let c := RegularExpression.char c
    let r := (c * a.star + c).star
    starHeight ((a * b * (c * b * c).star * r).star + b * r) = 3 :=
  rfl

-- Yu [Yu1997, §3.4, Example 3.5, p. 77], second expression.
private example [Finite α] (a : α) :
    let r := RegularExpression.char a
    let e := r * (r * r * r.star).star
    starHeight e = 2 ∧ IsRegular.starHeight (IsRegular.regex e) = 1 := by
  dsimp only
  let r := RegularExpression.char a
  let e := r * (r * r * r.star).star
  let h := IsRegular.regex e
  change starHeight e = 2 ∧ IsRegular.starHeight h = 1
  let A := r.matches'
  let B := A * A * A∗
  have hB : B ≤ A∗ := by
    change (A * A) * A∗ ≤ A∗
    rw [mul_assoc]
    exact (mul_right_mono mul_kstar_le_kstar).trans mul_kstar_le_kstar
  have hBB : B * B ≤ B := by
    calc
      B * B ≤ B * A∗ := mul_right_mono hB
      _ = B := by simp only [B, mul_assoc, kstar_mul_kstar]
  have hstar : B∗ = 1 + B := by
    rw [← one_add_mul_kstar (a := B)]
    have hmul : B * B∗ = B :=
      (mul_kstar_le_self hBB).antisymm (le_mul_of_one_le_right' one_le_kstar)
    rw [hmul]
  have he : (r + r * r * r * r.star).matches' = e.matches' := by
    change A + A * A * A * A∗ = A * B∗
    rw [hstar, mul_add, mul_one]
    simp only [B, mul_assoc]
  refine ⟨rfl, le_antisymm ?_ ?_⟩
  · exact (IsRegular.starHeight_le_iff h 1).mpr ⟨_, he, Nat.le_refl 1⟩
  · by_contra! hzero
    have hfin := (IsRegular.starHeight_eq_zero_iff h).mp (by omega)
    have hsub : Set.range (fun n => [a, a, a] ++ (List.replicate n [a]).flatten) ⊆
        e.matches' := by
      rintro _ ⟨n, rfl⟩
      rw [← he]
      change _ ∈ A + (A * A * A) * A∗
      refine Or.inr (_root_.Language.append_mem_mul ?_ ?_)
      · exact _root_.Language.append_mem_mul
          (_root_.Language.append_mem_mul (Set.mem_singleton _) (Set.mem_singleton _))
          (Set.mem_singleton _)
      · exact _root_.Language.join_mem_kstar (fun x hx =>
          List.eq_of_mem_replicate hx ▸ Set.mem_singleton _)
    have hinj : Function.Injective (fun n => [a, a, a] ++ (List.replicate n [a]).flatten) := by
      intro m n hm
      have hlen := congrArg List.length hm
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatten,
        List.map_replicate, List.sum_replicate, smul_eq_mul] at hlen
      omega
    exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

end Cslib.Language
