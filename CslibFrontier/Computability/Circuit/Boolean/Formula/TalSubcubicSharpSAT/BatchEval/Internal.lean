/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.Params
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Data.BitString.Agree
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared internal helpers for Tal `#FormulaSAT` batch evaluation

Privately imported by `BatchEval.{FinalStage,ShrinkRound,Trajectory,BranchBounds}` and omitted from
the public `BatchEval` barrel.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT.BatchEval.Internal

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function
open scoped BigOperators

/-- Shorthand for the Håstad shrinkage hypothesis at `p = 1 / 2 ^ talA n`. -/
abbrev HastadBound (q C_nat n : ℕ) : Prop :=
  ∀ G : DMFormula n,
    ∑ ρ : PartialAssignment (Fin n),
        rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
      ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
        (G.leafSize : ℝ) + 3

/-- Uniform-fiber counting on `BitString n`. -/
theorem card_filter_eq_two_pow_mul_of_fiber {n : ℕ} {β : Type*}
    (P : BitString n → Prop) [DecidablePred P] (t : Finset β)
    (f : BitString n → β) (F : Finset (Fin n)) (g : β → BitString n)
    (hmaps : ∀ x, P x → f x ∈ t)
    (hfib : ∀ y ∈ t, ∀ x, (P x ∧ f x = y) ↔ ∀ i ∉ F, x i = g y i) :
    #{x : BitString n | P x} = 2 ^ #F * t.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := t) fun x hx =>
    hmaps x (Finset.mem_filter.1 hx).2]
  have hc : ∀ y ∈ t, ((Finset.univ.filter P).filter fun x => f x = y).card = 2 ^ #F :=
    fun y hy => by
      have hf : (Finset.univ.filter P).filter (fun x => f x = y) =
          Finset.univ.filter fun x => ∀ i ∉ F, x i = g y i := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfib y hy]
      rw [hf, card_filter_forall_notMem_eq]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Validity predicate for NNF tokens on at most `b` variables. -/
@[expose]
def ValidNnfTok (b : ℕ) (t : NnfTok) : Prop :=
  (t.tag = 0 ∧ t.varIdx < b) ∨ (t.tag = 1 ∧ t.varIdx < b) ∨
    t = ⟨2, 0⟩ ∨ t = ⟨3, 0⟩ ∨ t = ⟨4, 0⟩ ∨ t = ⟨5, 0⟩

/-- Constant-or-constant-free `DMFormula` serializes to at most `2 * H.leafSize + 1` tokens. -/
theorem length_nnfToTokens_le_two_mul_add_one {n : ℕ} {H : DMFormula n}
    (hcf : H.IsConstOrNoConst) : (nnfToTokens H).length ≤ 2 * H.leafSize + 1 := by
  rcases hcf with ⟨c, rfl⟩ | hcf'
  · cases c <;> simp [nnfToTokens]
  · have := length_nnfToTokens_of_noConst hcf'
    omega

/-- Binary-tape encoding length bound for a single `ValidNnfTok b`. -/
theorem length_encNnfTok_le_of_valid {b : ℕ} {t : NnfTok} (ht : ValidNnfTok b t) :
    (encNnfTok t).length ≤ b.size + 11 := by
  rw [length_encNnfTok]
  rcases ht with ⟨h, hv⟩ | ⟨h, hv⟩ | rfl | rfl | rfl | rfl
  · have := Nat.size_le_size hv.le
    simp only [h]
    omega
  · have := Nat.size_le_size hv.le
    simp only [h]
    omega
  all_goals simp [Nat.size_zero]

/-- Exact semantics of `restrictNnfToks [(v, b)]` popping `v` off `v :: vs`. -/
theorem restrictNnfToks_single_cons_spec {n : ℕ} {v : ℕ} {vs : List ℕ}
    (hvlt : v < n) (b : Bool) (H : DMFormula n)
    (hvars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ v :: vs) :
    let vi : Fin n := ⟨v, hvlt⟩
    let Hb := nnfSimplify (nnfRestrict (fun i => if i = vi then some b else none) H)
    restrictNnfToks [(v, b)] (nnfToTokens H) = nnfToTokens Hb ∧
    Hb.IsConstOrNoConst ∧
    Hb.leafSize ≤ H.leafSize ∧
    (∀ i : Fin n, Hb.occ i ≤ H.occ i) ∧
    (∀ i : Fin n, Hb.occ i ≠ 0 → i.val ∈ vs) ∧
    (∀ x : BitString n, Hb.eval x = H.eval (Function.update x vi b)) := by
  intro vi Hb
  let ρ : PartialAssignment (Fin n) := fun i => if i = vi then some b else none
  have hρ : ∀ i : Fin n,
      (([(v, b)].find? fun p => decide (p.1 = i.val)).map Prod.snd) = ρ i := fun i => by
    by_cases hi : i = vi
    · subst hi
      simp [ρ, vi]
    · simp [ρ, hi, show v ≠ i.val from fun h => hi (Fin.ext h.symm)]
  have hdeg : ∀ i : Fin n, Hb.occ i ≤ H.occ i := fun i =>
    (occ_nnfSimplify_le i _).trans (occ_nnfRestrict_le ρ i H)
  have hvi0 : Hb.occ vi = 0 :=
    Nat.le_zero.1 ((occ_nnfSimplify_le vi _).trans
      (by rw [occ_nnfRestrict_eq_zero ρ (by simp [ρ])]))
  refine ⟨restrictNnfToks_eq ρ [(v, b)] hρ H, nnfSimplify_isConstOrNoConst _,
    (leafSize_nnfSimplify_le _).trans (leafSize_nnfRestrict_le _ _), hdeg, fun i hi => ?_,
    fun x => ?_⟩
  · exact (List.mem_cons.1
      (hvars i fun h0 => hi (Nat.le_zero.1 ((hdeg i).trans h0.le)))).resolve_left
      fun h => hi ((show i = vi from Fin.ext h) ▸ hvi0)
  · rw [eval_nnfSimplify, eval_nnfRestrict]
    congr 1
    funext j
    by_cases hj : j = vi <;> simp [hj, PartialAssignment.fill]

/-- `2 ^ (n - vars.length) * satCountOnVars vars (nnfToTokens H)` equals `#SAT(H)`. -/
theorem two_pow_mul_satCountOnVars {n : ℕ} :
    ∀ (vars : List ℕ) (H : DMFormula n),
      vars.Nodup → (∀ u ∈ vars, u < n) →
      (∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars) →
      2 ^ (n - vars.length) * satCountOnVars vars (nnfToTokens H) =
        #{x : BitString n | H.eval x = true} := by
  intro vars
  induction vars with
  | nil =>
    intro H _ _ hvars
    have hconst : ∀ x : BitString n, H.eval x = evalNnfToks [] (nnfToTokens H) := fun x => by
      rw [evalNnfToks_eq H (fun _ => false) [] (fun _ => by simp)]
      exact dependsOn_nnf_of_occ_zero (S := ∅)
        (fun i _ => by_contra fun h0 => List.not_mem_nil (hvars i h0)) (fun _ hi => by simp at hi)
    simp only [List.length_nil, Nat.sub_zero, satCountOnVars]
    cases hc : evalNnfToks [] (nnfToTokens H) <;> simp [hconst, hc, BitString]
  | cons v vs ih =>
    intro H hnd hlt hvars
    have hvlen := List.length_le_of_nodup_lt hnd hlt
    rw [List.nodup_cons] at hnd
    let vi : Fin n := ⟨v, hlt v (List.mem_cons_self ..)⟩
    have hpow : 2 ^ (n - vs.length) = 2 * 2 ^ (n - (v :: vs).length) := by
      have hsub : n - vs.length = n - (v :: vs).length + 1 := by
        simp only [List.length_cons] at hvlen ⊢
        omega
      rw [hsub, pow_succ']
    have hbranch : ∀ b : Bool,
        2 * 2 ^ (n - (v :: vs).length) *
            satCountOnVars vs (restrictNnfToks [(v, b)] (nnfToTokens H)) =
          #{x : BitString n | H.eval (Function.update x vi b) = true} := fun b => by
      obtain ⟨htok, _, _, _, hHb_vars, hHb_ev⟩ := restrictNnfToks_single_cons_spec vi.isLt b H hvars
      rw [← hpow, htok, ih _ hnd.2 (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hHb_vars]
      exact congrArg Finset.card (Finset.filter_congr fun x _ => by simp [hHb_ev, vi])
    have hadd : #{x : BitString n | H.eval (Function.update x vi false) = true} +
        #{x : BitString n | H.eval (Function.update x vi true) = true} =
        2 * #{x : BitString n | H.eval x = true} := by
      simpa only [Finset.card_filter, Finset.sum_add_distrib, two_mul] using
        sum_update_false_add_update_true vi
          (fun x : BitString n => if H.eval x = true then 1 else 0)
    simp only [satCountOnVars]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (by linarith [hbranch false, hbranch true, hadd])

/-- Initial `satCountOnVars` of a compiled De Morgan formula equals its exact `#SAT` count. -/
theorem satCountOnVars_init_eq (x : Σ n, Formula signature n) :
    satCountOnVars (List.range x.1) (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) =
      #{a : BitString x.1 | x.2.eval interpretation a = true} := by
  rw [formulaTokensToNnf_eq, simplifyNnfToks_eq]
  have h1 := two_pow_mul_satCountOnVars (List.range x.1) (nnfSimplify (nnfOfDeMorgan x.2))
    List.nodup_range (fun u hu => List.mem_range.1 hu) (fun i _ => List.mem_range.2 i.isLt)
  simp only [List.length_range, Nat.sub_self, pow_zero, one_mul] at h1
  rw [h1]
  exact congrArg Finset.card (Finset.filter_congr fun a _ => by
    simp only [eval_nnfSimplify, eval_nnfOfDeMorgan])

/-- Exact specification of `bruteForceWeighted` as the weighted sum of `satCountOnVars`. -/
theorem bruteForceWeighted_eq (steps : ℕ) :
    ∀ L : List WeightedNode, (∀ p ∈ L, p.vars.length = steps) →
      bruteForceWeighted steps L =
        (L.map fun p => p.weight * satCountOnVars p.vars p.toks).sum := by
  induction steps with
  | zero =>
    intro L hL
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [List.eq_nil_of_length_eq_zero (hL p hp), satCountOnVars]
    cases evalNnfToks [] p.toks <;> simp
  | succ s ih =>
    intro L hL
    have h1 := ih (branchWeightedPass L) fun q hq => by
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.1 hq
      have hpl := hL p hp
      cases hvs : p.vars with
      | nil => simp [hvs] at hpl
      | cons v vs =>
        simp only [branchWeightedStep, hvs, List.mem_cons, List.not_mem_nil, or_false] at hqp
        rcases hqp with rfl | rfl <;> simp [hvs] at hpl ⊢ <;> omega
    unfold bruteForceWeighted at h1 ⊢
    rw [Function.iterate_succ_apply, h1, branchWeightedPass, List.sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have hpl := hL p hp
    cases hvs : p.vars with
    | nil => simp [hvs] at hpl
    | cons v vs =>
      simp only [branchWeightedStep, hvs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, satCountOnVars, mul_add]

/-- Stopping predicate `roundStopFlag q h = false` unpacked into its two lower bounds. -/
theorem roundStopFlag_eq_false_iff {q : ℕ} {h : RoundHdr} :
    roundStopFlag q h = false ↔
      8 * 2 ^ talA h.env.n * talStop q h.env.n ≤ h.nCur ∧ 20 ≤ h.nCur := by
  simp only [roundStopFlag, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]

/-- Real quotient is strictly below the casted natural-number quotient plus `1`. -/
theorem div_lt_cast_natDiv_succ {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) < ((a / b : ℕ) : ℝ) + 1 :=
  (div_lt_iff₀ (by positivity)).2 (by cast_linarith [Nat.lt_mul_div_succ a hb])

/-- Two-sided bracket relating `2 ^ (2 * a - (a / (2 * q) + 1))` to
`(2 ^ a) ^ (2 - 1 / (2 * q))`. -/
theorem two_pow_eShrink_bounds {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) :
    (1 / 2 : ℝ) * (2 ^ a : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) ≤
      (2 ^ (2 * a - (a / (2 * q) + 1)) : ℝ) ∧
    (2 ^ (2 * a - (a / (2 * q) + 1)) : ℝ) ≤
      (2 ^ a : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) := by
  have hsub : a / (2 * q) + 1 ≤ 2 * a := by
    have : a / (2 * q) ≤ a / 2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have hdiv_le : ((a / (2 * q) : ℕ) : ℝ) ≤ (a : ℝ) / (2 * q : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_div_le : ((a / (2 * q) : ℕ) : ℝ) ≤ _)
  have hdiv_ge : (a : ℝ) / (2 * q : ℝ) ≤ ((a / (2 * q) : ℕ) : ℝ) + 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (div_lt_cast_natDiv_succ (a := a) (by omega : 0 < 2 * q)).le
  have hcast_e : ((2 * a - (a / (2 * q) + 1) : ℕ) : ℝ) =
      2 * (a : ℝ) - (((a / (2 * q) : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  have hlin : (a : ℝ) * ((2 : ℝ) - 1 / (2 * q : ℝ)) = 2 * (a : ℝ) - (a : ℝ) / (2 * q : ℝ) := by
    ring
  rw [← Real.rpow_natCast (2 : ℝ) (2 * a - (a / (2 * q) + 1)), ← Real.rpow_natCast (2 : ℝ) a,
    ← Real.rpow_mul (by norm_num)]
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩
  rw [one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Any Håstad shrinkage constant `C_nat` valid on `DMFormula n` (`n ≥ 1`) satisfies `1 ≤ C_nat`. -/
theorem one_le_of_hastad_bound {q C_nat n : ℕ} (hn : 1 ≤ n) (hC : HastadBound q C_nat n) :
    1 ≤ C_nat := by
  by_contra h0
  obtain rfl : C_nat = 0 := by omega
  set p : ℝ := 1 / (2 ^ talA n : ℝ)
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.one_le_two_pow)
  set c : ℝ := p ^ ((2 : ℝ) - 1 / (2 * q : ℝ))
  have hex : ∀ k : ℕ, ∃ G : DMFormula n, G.leafSize = k := fun k => by
    induction k with
    | zero => exact ⟨.const false, rfl⟩
    | succ k ih =>
      obtain ⟨G, hG⟩ := ih
      exact ⟨.and (.lit ⟨0, hn⟩ false) G, by simp [hG, Nat.add_comm]⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / c)
  obtain ⟨G, hG⟩ := hex k
  have h1 := hC G
  have hnn : 0 ≤ ∑ ρ : PartialAssignment (Fin n),
      rpWeight p ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) :=
    Finset.sum_nonneg fun ρ _ => mul_nonneg (rpWeight_nonneg hp0.le hp1 ρ) (Nat.cast_nonneg _)
  have hck : 6 < c * (k : ℝ) := by
    rwa [div_lt_iff₀ (Real.rpow_pos_of_pos hp0 _), mul_comm] at hk
  simp only [Nat.cast_zero, zero_div, zero_sub, hG] at h1
  linarith

/-- `1 ≤ talK n` unconditionally. -/
theorem one_le_talK (n : ℕ) : 1 ≤ talK n := le_max_left _ _

/-- `1 ≤ talA n` unconditionally. -/
theorem one_le_talA (n : ℕ) : 1 ≤ talA n := le_max_left _ _

/-- `talM q n ≤ talStop q n` unconditionally. -/
theorem talParams_hm_le_stop (q n : ℕ) : talM q n ≤ talStop q n :=
  (show talM q n ≤ 200 * talM q n by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (one_le_talK n)))

/-- `2 * talM q n ≤ n` from `TalParamsOK`. -/
theorem talParams_hm_le_half {q C_nat n : ℕ} (hp : TalParamsOK q C_nat n) : 2 * talM q n ≤ n := by
  have h2a : 2 ≤ 2 ^ talA n := Nat.le_self_pow (Nat.ne_of_gt (one_le_talA n)) 2
  nlinarith [talParams_hm_le_stop q n, hp.hstop_lt_n]

scoped grind_pattern talParams_hm_le_stop => talStop q n
scoped grind_pattern talParams_hm_le_half => TalParamsOK q C_nat n, talM q n

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT.BatchEval.Internal
