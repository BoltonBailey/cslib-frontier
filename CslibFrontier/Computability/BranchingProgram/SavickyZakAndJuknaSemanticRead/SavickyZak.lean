/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead.SemanticReadOne
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Savický–Žák semantic read-once vs. time-`(m + 1)` semantic read-`2` cliff

Defines `savickyZakPointer p` on `Fin (p - 1)` and proves
`savickyZakPointer_semanticReadOne_separation` (Savický and Žák 2000;
[Jukna, Chapter 16][Jukna2012]): for every prime `p ≥ 251`, `savickyZakPointer p` has a
deterministic time-`p` semantic read-`2` branching program of exact size `p * (p - 1) + 2`, whereas
every semantic read-once deterministic branching program computing it has size at least
`2 ^ ((p - 7) / 4) + 2`.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

open scoped BigOperators

namespace Cslib.BranchingPrograms

open Finset

/-- Explicit computable Savický–Žák modular pointer Boolean function on `Fin (p - 1)`: computes
`s = (∑ i, if x i then i + 1 else 0) mod p` and returns `x (s - 1)` when `1 ≤ s < p` (`false`
when `s = 0`). -/
@[expose] def savickyZakPointer (p : ℕ) (x : Fin (p - 1) → Bool) : Bool :=
  let s := (∑ i : Fin (p - 1), if x i then i.val + 1 else 0) % p
  if h : 1 ≤ s ∧ s < p then x ⟨s - 1, by omega⟩ else false

section SavickyZakUpper

private inductive SZNode (p : ℕ) where
  | start0
  | scan (l : Fin (p - 2)) (r : Fin p)
  | finalRead (j : Fin (p - 1))
  | sinkNode (b : Bool)

private def szNodeEquiv (p : ℕ) :
    SZNode p ≃ (Unit ⊕ (Fin (p - 2) × Fin p)) ⊕ (Fin (p - 1) ⊕ Bool) where
  toFun
    | .start0 => .inl (.inl ())
    | .scan l r => .inl (.inr (l, r))
    | .finalRead j => .inr (.inl j)
    | .sinkNode b => .inr (.inr b)
  invFun
    | .inl (.inl ()) => .start0
    | .inl (.inr (l, r)) => .scan l r
    | .inr (.inl j) => .finalRead j
    | .inr (.inr b) => .sinkNode b
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ((⟨⟩ | ⟨l, r⟩) | (j | b)) <;> rfl

private instance (p : ℕ) : Fintype (SZNode p) :=
  Fintype.ofEquiv _ (szNodeEquiv p).symm

private theorem card_szNode {p : ℕ} (hp : 2 ≤ p) :
    Fintype.card (SZNode p) = p * (p - 1) + 2 := by
  rw [Fintype.card_congr (szNodeEquiv p)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  zify [hp, show 1 ≤ p by omega]
  ring

private def szRank {p : ℕ} : SZNode p → ℕ
  | .sinkNode _ => 0
  | .finalRead _ => 1
  | .scan l _ => p - 1 - l.val
  | .start0 => p

private def szStepNode {p : ℕ} (l : Fin (p - 2)) (r' : Fin p) : SZNode p :=
  if hl : l.val + 1 < p - 2 then .scan ⟨l.val + 1, hl⟩ r'
  else if hr0 : r'.val = 0 then .sinkNode false
  else .finalRead ⟨r'.val - 1, by omega⟩

private def szNextNode (p : ℕ) (hp : 3 ≤ p) (l : Fin (p - 2)) (r : Fin p) (b : Bool) : SZNode p :=
  szStepNode l ⟨(r.val + if b then l.val + 2 else 0) % p, Nat.mod_lt _ (by omega)⟩

private def szGraph (p : ℕ) (hp : 3 ≤ p) :
    BranchingProgram.Graph (Fin (p - 1)) Bool (SZNode p) where
  start := .start0
  node
    | .sinkNode b => .sink b
    | .finalRead j => .branch j fun b => .sinkNode b
    | .start0 => .branch ⟨0, by omega⟩ fun b =>
        .scan ⟨0, by omega⟩ ⟨if b then 1 else 0, by split_ifs <;> omega⟩
    | .scan l r => .branch ⟨l.val + 1, by omega⟩ (szNextNode p hp l r)
  rank := szRank
  rank_lt v i next b h := by
    cases v with
    | sinkNode _ => cases h
    | finalRead j =>
      injection h with _ hnext
      subst hnext
      simp [szRank]
    | start0 =>
      injection h with _ hnext
      subst hnext
      simp only [szRank]
      omega
    | scan l r =>
      have := l.isLt
      injection h with _ hnext
      subst hnext
      dsimp only [szNextNode, szStepNode]
      split_ifs <;> simp only [szRank] <;> omega

private def szTailSum {p : ℕ} (x : Fin (p - 1) → Bool) (a : ℕ) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin (p - 1) => a ≤ i.val), if x i then i.val + 1 else 0

private def szEvalMod (p : ℕ) (x : Fin (p - 1) → Bool) (s : ℕ) : Bool :=
  if h : 1 ≤ s ∧ s < p then x ⟨s - 1, by omega⟩ else false

private theorem szTailSum_step {p : ℕ} (x : Fin (p - 1) → Bool) {a : ℕ} (ha : a < p - 1) :
    szTailSum x a = (if x ⟨a, ha⟩ then a + 1 else 0) + szTailSum x (a + 1) := by
  unfold szTailSum
  have hfilt : univ.filter (fun i : Fin (p - 1) => a ≤ i.val) =
      insert ⟨a, ha⟩ (univ.filter fun i : Fin (p - 1) => a + 1 ≤ i.val) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, sum_insert (by simp)]

private theorem szStepNode_end_spec {p : ℕ} (hp : 3 ≤ p) (l : Fin (p - 2)) (r' : Fin p)
    (hl : ¬ l.val + 1 < p - 2) (x : Fin (p - 1) → Bool) :
    (szGraph p hp).evalNode x (szStepNode l r') = szEvalMod p x r'.val ∧
    ∃ tail : List (Fin (p - 1)), tail.length ≤ 1 ∧
      (szGraph p hp).queryList x (szStepNode l r') = tail := by
  let G := szGraph p hp
  by_cases hr0 : r'.val = 0
  · have hst : szStepNode l r' = .sinkNode false := by simp [szStepNode, hl, hr0]
    have hsink : G.node (.sinkNode false) = .sink false := rfl
    refine ⟨?_, [], by simp, ?_⟩
    · rw [hst, BranchingProgram.Graph.evalNode_sink x hsink, szEvalMod]
      simp [hr0]
    · rw [hst]
      grind
  · let j_fin : Fin (p - 1) := ⟨r'.val - 1, by
      have := r'.isLt
      omega⟩
    have hst : szStepNode l r' = .finalRead j_fin := by simp [szStepNode, hl, hr0, j_fin]
    have hfinal : G.node (.finalRead j_fin) = .branch j_fin .sinkNode := rfl
    have hsink : G.node (.sinkNode (x j_fin)) = .sink (x j_fin) := rfl
    have hr_b : 1 ≤ r'.val ∧ r'.val < p := ⟨by omega, r'.isLt⟩
    refine ⟨?_, [j_fin], by simp, ?_⟩
    · rw [hst, BranchingProgram.Graph.evalNode_branch x hfinal,
        BranchingProgram.Graph.evalNode_sink x hsink]
      simp only [szEvalMod, hr_b, and_self, ↓reduceDIte, j_fin]
    · rw [hst]
      grind

private theorem szGraph_scan_spec {p : ℕ} (hp : 3 ≤ p) :
    ∀ (rem : ℕ) (l : Fin (p - 2)) (r : Fin p) (x : Fin (p - 1) → Bool),
      p - 2 - l.val = rem →
      (szGraph p hp).evalNode x (.scan l r) =
        szEvalMod p x ((r.val + szTailSum x (l.val + 1)) % p) ∧
      ∃ tail : List (Fin (p - 1)), tail.length ≤ 1 ∧
        (szGraph p hp).queryList x (.scan l r) =
          (List.finRange (p - 1)).drop (l.val + 1) ++ tail
  | 0, l, _, _, hrem => absurd l.isLt (by omega)
  | rem + 1, l, r, x, hrem => by
      let G := szGraph p hp
      let idx_l : Fin (p - 1) := ⟨l.val + 1, by omega⟩
      let r' : Fin p := ⟨(r.val + if x idx_l then l.val + 2 else 0) % p, Nat.mod_lt _ (by omega)⟩
      have hnode : G.node (.scan l r) = .branch idx_l (szNextNode p hp l r) := rfl
      have hev_step := BranchingProgram.Graph.evalNode_branch x hnode
      have hq_step := G.queryList_branch x hnode
      have hmod_eq : (r'.val + szTailSum x (l.val + 2)) % p =
          (r.val + szTailSum x (l.val + 1)) % p := by
        rw [szTailSum_step x (by omega : l.val + 1 < p - 1), ← Nat.add_assoc,
          Nat.add_mod (r.val + _) _ p]
        simp [r', idx_l]
      by_cases hl : l.val + 1 < p - 2
      · obtain ⟨he_ih, tail, htail_len, hq_ih⟩ :=
          szGraph_scan_spec hp rem ⟨l.val + 1, hl⟩ r' x (show p - 2 - (l.val + 1) = rem by omega)
        have hnxt : szNextNode p hp l r (x idx_l) = .scan ⟨l.val + 1, hl⟩ r' := by
          simp [szNextNode, szStepNode, hl, r']
        rw [hnxt] at hev_step hq_step
        refine ⟨hev_step.trans (by simpa only [hmod_eq] using he_ih), tail, htail_len, ?_⟩
        rw [hq_step, hq_ih]
        conv_rhs =>
          rw [Cslib.ForMathlib.List.drop_finRange_eq_cons (by omega : l.val + 1 < p - 1),
            List.cons_append]
      · have hl_end : p - 1 ≤ l.val + 2 := by
          have := l.isLt
          omega
        have hzero : szTailSum x (l.val + 2) = 0 := sum_eq_zero fun i hi => by
          have := i.isLt
          have := (mem_filter.mp hi).2
          omega
        have htot_eq : (r.val + szTailSum x (l.val + 1)) % p = r'.val := by
          rw [← hmod_eq, hzero, add_zero, Nat.mod_eq_of_lt r'.isLt]
        have hdrop : (List.finRange (p - 1)).drop (l.val + 1) = [idx_l] := by
          rw [Cslib.ForMathlib.List.drop_finRange_eq_cons (by omega),
            List.drop_eq_nil_of_le (by simp [hl_end])]
        obtain ⟨he_end, tail, htail_len, hq_end⟩ := szStepNode_end_spec hp l r' hl x
        refine ⟨htot_eq ▸ hev_step.trans he_end, tail, htail_len, ?_⟩
        rw [hq_step, hdrop, List.singleton_append]
        exact congrArg (idx_l :: ·) hq_end

private theorem savickyZak_upper_bound {p : ℕ} (hp : 3 ≤ p) :
    ∃ Q : BranchingProgram (Fin (p - 1)) Bool,
      (∀ x, Q.eval x = savickyZakPointer p x) ∧
      Q.RunsInTime p ∧
      Q.IsSemanticReadK 2 ∧
      Q.size = p * (p - 1) + 2 := by
  let G := szGraph p hp
  obtain ⟨Q, hsize, heval, htime, hqcnt⟩ := G.exists_bp_queryCount
  have hstart : G.node .start0 = .branch ⟨0, by omega⟩ (fun b =>
      .scan ⟨0, by omega⟩ ⟨if b then 1 else 0, by split_ifs <;> omega⟩) := rfl
  have hscan (x : Fin (p - 1) → Bool) := szGraph_scan_spec hp (p - 2) ⟨0, by omega⟩
    ⟨if x ⟨0, by omega⟩ then 1 else 0, by split_ifs <;> omega⟩ x (by simp)
  refine ⟨Q, fun x => ?_, htime, fun x idx => ?_, hsize.trans (card_szNode (by omega))⟩
  · rw [heval x]
    change G.evalNode x .start0 = savickyZakPointer p x
    rw [BranchingProgram.Graph.evalNode_branch x hstart, (hscan x).1]
    have hsum0 : (if x ⟨0, by omega⟩ then 1 else 0) + szTailSum x 1 =
        ∑ i : Fin (p - 1), if x i then i.val + 1 else 0 := by
      rw [← szTailSum_step x (by omega : 0 < p - 1)]
      simp [szTailSum]
    exact congrArg (fun k => szEvalMod p x (k % p)) hsum0
  · obtain ⟨_, tail, htail_len, hq_scan⟩ := hscan x
    have hq_full : G.queryList x G.start = List.finRange (p - 1) ++ tail := by
      change G.queryList x .start0 = _
      rw [G.queryList_branch x hstart, hq_scan, ← List.cons_append,
        ← Cslib.ForMathlib.List.drop_finRange_eq_cons (by omega : 0 < p - 1), List.drop_zero]
    rw [hqcnt x idx, hq_full, List.count_append]
    have hc1 := List.nodup_iff_count_le_one.mp (List.nodup_finRange (p - 1)) idx
    have hc2 : tail.count idx ≤ 1 := List.count_le_length.trans htail_len
    omega

end SavickyZakUpper

/-! ### Character-orthogonality subset-sum surjectivity on `ZMod p` (`p ≥ 251`) -/

section ZModSubsetSum

private theorem norm_one_add_zmodChar_sq (p : ℕ) [NeZero p] (r : ZMod p) :
    ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 =
      2 + 2 * Real.cos (2 * Real.pi * (r.val : ℝ) / (p : ℝ)) := by
  set θ : ℝ := 2 * Real.pi * (r.val : ℝ) / (p : ℝ)
  have hchar : Matrix.zmodChar p r = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [Matrix.zmodChar_eq_exp,
      show 2 * Real.pi * Complex.I * (r.val : ℂ) / (p : ℂ) = (θ : ℂ) * Complex.I by
        simp only [θ]
        push_cast
        ring,
      Complex.exp_mul_I]
  rw [hchar, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
    mul_one, sub_self, add_zero, Complex.add_im, Complex.one_im, Complex.cos_ofReal_im,
    Complex.mul_im, zero_add]
  linear_combination Real.cos_sq_add_sin_sq θ

private theorem norm_one_add_zmodChar_sq_le_three {p : ℕ} [NeZero p] {r : ZMod p}
    (hlo : p ≤ 6 * r.val) (hhi : 6 * r.val ≤ 5 * p) :
    ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 ≤ 3 := by
  rw [norm_one_add_zmodChar_sq]
  set θ : ℝ := 2 * Real.pi * (r.val : ℝ) / (p : ℝ)
  have hp_r : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_lo : Real.pi / 3 ≤ θ :=
    (div_le_div_iff₀ (by norm_num) hp_r).mpr (by cast_nlinarith only [hlo, hpi])
  have hθ_hi : θ ≤ 5 * Real.pi / 3 :=
    (div_le_div_iff₀ hp_r (by norm_num)).mpr (by cast_nlinarith only [hhi, hpi])
  have hcos : Real.cos θ ≤ 1 / 2 := by
    by_cases hle : θ ≤ Real.pi
    · rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle hθ_lo
    · rw [← Real.cos_two_pi_sub θ, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  linarith

private theorem six_q_sq_mul_three_fourths_pow_lt_one :
    ∀ m : ℕ, ((6 * (m + 42) + 4 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (m + 42) < 1
  | 0 => by norm_num
  | m + 1 => by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hstep : ((6 * (m + 43) + 4 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ≤
        ((6 * (m + 42) + 4 : ℕ) : ℝ) ^ 2 := by cast_nlinarith only [hm0]
    calc ((6 * (m + 43) + 4 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (m + 43)
        = (((6 * (m + 43) + 4 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ (m + 42) := by
            rw [show m + 43 = (m + 42) + 1 by omega, pow_succ]
            ring
      _ ≤ ((6 * (m + 42) + 4 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (m + 42) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
      _ < 1 := six_q_sq_mul_three_fourths_pow_lt_one m

private theorem subset_sum_zmod_orth_eq {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (c : ZMod p) (hno : ¬ ∃ B ⊆ S, ∑ a ∈ B, a = c) :
    (0 : ℂ) = (2 : ℂ) ^ S.card +
      ∑ t ∈ univ.erase (0 : ZMod p),
        Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a)) := by
  classical
  have hgood_empty : S.powerset.filter (fun B => ∑ a ∈ B, a = c) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun B hB =>
      hno ⟨B, mem_powerset.mp (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩
  have hprod_B (t : ZMod p) (B : Finset (ZMod p)) :
      ∏ a ∈ B, Matrix.zmodChar p (t * a) = Matrix.zmodChar p (t * ∑ a ∈ B, a) := by
    induction B using Finset.cons_induction with
    | empty => simp [Matrix.zmodChar_zero]
    | cons a U ha ih => rw [prod_cons, sum_cons ha, mul_add, Matrix.zmodChar_add, ih]
  have htotal :
      ∑ t : ZMod p,
        Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a)) = 0 := by
    calc _ = ∑ t : ZMod p, ∑ B ∈ S.powerset,
              Matrix.zmodChar p (-(t * c)) * Matrix.zmodChar p (t * ∑ a ∈ B, a) :=
            sum_congr rfl fun t _ => by
              rw [prod_one_add, sum_congr rfl fun B _ => hprod_B t B, Finset.mul_sum]
      _ = ∑ B ∈ S.powerset, ∑ t : ZMod p,
              Matrix.zmodChar p (t * (∑ a ∈ B, a - c)) := by
            rw [sum_comm]
            refine sum_congr rfl fun B _ => sum_congr rfl fun t _ => ?_
            rw [← Matrix.zmodChar_add]
            congr 1
            ring
      _ = 0 := by
            simp_rw [Matrix.sum_zmodChar, sub_eq_zero]
            rw [← sum_filter, hgood_empty, sum_empty]
  rw [← sum_erase_add univ _ (mem_univ (0 : ZMod p)), add_comm] at htotal
  simpa [Matrix.zmodChar_zero, one_add_one_eq_two] using htotal.symm

private theorem zmod_prod_one_add_char_sq_le {p : ℕ} [Fact p.Prime] (hp : 251 ≤ p)
    (T : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ T) (hcard : (p + 1) / 2 ≤ T.card) :
    (∏ r ∈ T, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2) ≤
      (4 : ℝ) ^ T.card * (3 / 4 : ℝ) ^ ((p + 1) / 6) := by
  classical
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  let Bad : Finset (ZMod p) :=
    (Icc 1 (p / 6)).image Nat.cast ∪ (Icc (p - p / 6) (p - 1)).image Nat.cast
  have hBad_card : Bad.card ≤ 2 * (p / 6) := by
    have h1 : Bad.card ≤ (Icc 1 (p / 6)).card + (Icc (p - p / 6) (p - 1)).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    simp only [Nat.card_Icc] at h1
    omega
  have hgood_r : ∀ r ∈ T \ Bad, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 ≤ 3 := fun r hr => by
    obtain ⟨hrT, hrNotBad⟩ := mem_sdiff.mp hr
    have hr_pos : 1 ≤ r.val :=
      Nat.one_le_iff_ne_zero.mpr fun h => h0 ((ZMod.val_eq_zero r).mp h ▸ hrT)
    have hr_lt := ZMod.val_lt r
    have hgt1 : p / 6 < r.val := by_contra fun hle => hrNotBad (subset_union_left
      (mem_image.mpr ⟨r.val, mem_Icc.mpr ⟨hr_pos, by omega⟩, ZMod.natCast_zmod_val r⟩))
    have hlt2 : r.val < p - p / 6 := by_contra fun hge => hrNotBad (subset_union_right
      (mem_image.mpr ⟨r.val, mem_Icc.mpr ⟨by omega, by omega⟩, ZMod.natCast_zmod_val r⟩))
    exact norm_one_add_zmodChar_sq_le_three (by omega) (by omega)
  have hcards : (T \ Bad).card + (T ∩ Bad).card = T.card := by finset_card [T, Bad]
  have hk_ge : (p + 1) / 6 ≤ (T \ Bad).card := by finset_card [T, Bad]
  have hp1 : ∏ r ∈ T \ Bad, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 ≤ (3 : ℝ) ^ (T \ Bad).card := by
    rw [← prod_const]
    gcongr with r hr
    exact hgood_r r hr
  have hp2 : ∏ r ∈ T ∩ Bad, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 ≤ (4 : ℝ) ^ (T ∩ Bad).card := by
    rw [← prod_const]
    gcongr with r _
    rw [norm_one_add_zmodChar_sq]
    linarith [Real.cos_le_one (2 * Real.pi * (r.val : ℝ) / (p : ℝ))]
  conv_lhs => rw [← sdiff_union_inter T Bad, prod_union (disjoint_sdiff_inter T Bad)]
  calc _ ≤ (3 : ℝ) ^ (T \ Bad).card * (4 : ℝ) ^ (T ∩ Bad).card :=
        mul_le_mul hp1 hp2 (prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (4 : ℝ) ^ T.card * (3 / 4 : ℝ) ^ (T \ Bad).card := by
        rw [← hcards, pow_add, div_pow]
        field_simp
    _ ≤ (4 : ℝ) ^ T.card * (3 / 4 : ℝ) ^ ((p + 1) / 6) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge) (by positivity)

private theorem subset_sum_zmod_char_term_lt {p : ℕ} [Fact p.Prime] (hp : 251 ≤ p)
    (S : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ S) (hcard : (p + 1) / 2 ≤ S.card)
    (c t : ZMod p) (ht_ne : t ≠ 0) :
    ‖Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a))‖ <
      (2 : ℝ) ^ S.card / ((p - 1 : ℕ) : ℝ) := by
  rw [norm_mul, Matrix.norm_zmodChar, one_mul, norm_prod]
  set M : ℝ := ∏ a ∈ S, ‖(1 : ℂ) + Matrix.zmodChar p (t * a)‖
  let mulT : ZMod p ↪ ZMod p := ⟨fun a => t * a, mul_right_injective₀ ht_ne⟩
  have h0_not_T : (0 : ZMod p) ∉ S.map mulT := fun hmem => by
    obtain ⟨a, haS, hta⟩ := mem_map.mp hmem
    exact (mul_eq_zero.mp hta).elim ht_ne fun ha => h0 (ha ▸ haS)
  have hprod_bound : M ^ 2 ≤ (4 : ℝ) ^ S.card * (3 / 4 : ℝ) ^ ((p + 1) / 6) := by
    have hM_sq : M ^ 2 = ∏ r ∈ S.map mulT, ‖(1 : ℂ) + Matrix.zmodChar p r‖ ^ 2 := by
      dsimp only [M]
      rw [← prod_pow, prod_map]
      rfl
    rw [hM_sq, ← card_map mulT]
    exact zmod_prod_one_add_char_sq_le hp (S.map mulT) h0_not_T ((card_map mulT).symm ▸ hcard)
  set q := (p + 1) / 6
  have htail : ((p - 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ q < 1 := by
    have hcast_le : ((p - 1 : ℕ) : ℝ) ^ 2 ≤ ((6 * ((q - 42) + 42) + 4 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : p - 1 ≤ _)) 2
    rw [show q = (q - 42) + 42 by omega]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcast_le (by positivity))
      (six_q_sq_mul_three_fourths_pow_lt_one (q - 42))
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_sq_lt : M ^ 2 < ((2 : ℝ) ^ S.card / ((p - 1 : ℕ) : ℝ)) ^ 2 := by
    rw [div_pow, show ((2 : ℝ) ^ S.card) ^ 2 = (4 : ℝ) ^ S.card by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num,
      lt_div_iff₀ (sq_pos_of_pos hp1_pos)]
    have h1 := mul_le_mul_of_nonneg_right hprod_bound (sq_nonneg ((p - 1 : ℕ) : ℝ))
    have h2 := mul_lt_mul_of_pos_left htail (by positivity : (0 : ℝ) < (4 : ℝ) ^ S.card)
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hM_sq_lt

private theorem exists_subset_sum_zmod {p : ℕ} [Fact p.Prime] (hp : 251 ≤ p)
    (S : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ S) (hcard : (p + 1) / 2 ≤ S.card)
    (c : ZMod p) : ∃ B ⊆ S, ∑ a ∈ B, a = c := by
  classical
  by_contra hno
  have horth := subset_sum_zmod_orth_eq S c hno
  have heq_neg : (2 : ℂ) ^ S.card =
      -(∑ t ∈ univ.erase (0 : ZMod p),
        Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a))) := by
    linear_combination -horth
  have hcard_erase : (univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hlt_sum :
      ‖∑ t ∈ univ.erase (0 : ZMod p),
        Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a))‖ <
      (2 : ℝ) ^ S.card := by
    calc _ ≤ ∑ t ∈ univ.erase (0 : ZMod p),
            ‖Matrix.zmodChar p (-(t * c)) * ∏ a ∈ S, ((1 : ℂ) + Matrix.zmodChar p (t * a))‖ :=
          norm_sum_le ..
      _ < ∑ _t ∈ univ.erase (0 : ZMod p), ((2 : ℝ) ^ S.card / ((p - 1 : ℕ) : ℝ)) :=
          sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun t ht =>
            subset_sum_zmod_char_term_lt hp S h0 hcard c t (ne_of_mem_erase ht)
      _ = (2 : ℝ) ^ S.card := by
          rw [sum_const, hcard_erase, nsmul_eq_mul,
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have h1 := congrArg norm heq_neg
  simp only [norm_pow, Complex.norm_ofNat, norm_neg] at h1
  linarith

end ZModSubsetSum

/-! ### Subfunction-mixedness of `savickyZakPointer` and Theorem 2 -/

section SavickyZakMixed

private def szWeight (p : ℕ) [Fact p.Prime] : Fin (p - 1) ↪ ZMod p where
  toFun i := ((i.val + 1 : ℕ) : ZMod p)
  inj' i₁ i₂ h := by
    have hv := congrArg ZMod.val h
    have h1 : i₁.val + 1 < p := by
      have := i₁.isLt
      omega
    have h2 : i₂.val + 1 < p := by
      have := i₂.isLt
      omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    exact Fin.ext (by omega)

@[local simp]
private theorem szWeight_apply {p : ℕ} [Fact p.Prime] (i : Fin (p - 1)) :
    szWeight p i = ((i.val + 1 : ℕ) : ZMod p) := rfl

private theorem zero_notMem_map_szWeight {p : ℕ} [Fact p.Prime] (W : Finset (Fin (p - 1))) :
    (0 : ZMod p) ∉ W.map (szWeight p) := fun h => by
  obtain ⟨j, _, hj⟩ := mem_map.mp h
  have hv := congrArg ZMod.val hj
  have hj_lt : j.val + 1 < p := by
    have := j.isLt
    omega
  rw [szWeight_apply, ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hj_lt] at hv
  omega

private theorem savickyZakPointer_ite_eq_of_sum {p : ℕ} [Fact p.Prime]
    (U : Finset (Fin (p - 1))) (β γ : Fin (p - 1) → Bool) (j : Fin (p - 1))
    (hsum : (∑ i ∈ U, if β i then szWeight p i else 0) +
        (∑ i ∈ Uᶜ, if γ i then szWeight p i else 0) = szWeight p j) :
    savickyZakPointer p (fun i => if i ∈ U then β i else γ i) = if j ∈ U then β j else γ j := by
  let x : Fin (p - 1) → Bool := fun i => if i ∈ U then β i else γ i
  have hx_sum : (∑ i : Fin (p - 1), if x i then szWeight p i else 0) = szWeight p j := by
    rw [← sum_add_sum_compl U]
    simpa only [x, ← hsum] using congrArg₂ (· + ·)
      (sum_congr rfl fun i hi => by simp [x, hi])
      (sum_congr rfl fun i hi => by simp [x, mem_compl.mp hi])
  have hcast : (((∑ i : Fin (p - 1), if x i then i.val + 1 else 0 : ℕ) : ZMod p)) =
      ((j.val + 1 : ℕ) : ZMod p) := by simpa [Nat.cast_sum] using hx_sum
  have hval := congrArg ZMod.val hcast
  have hj_lt : j.val + 1 < p := by
    have := j.isLt
    omega
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj_lt] at hval
  change szEvalMod p x ((∑ i : Fin (p - 1), if x i then i.val + 1 else 0) % p) = x j
  rw [hval, szEvalMod]
  have hb : 1 ≤ j.val + 1 ∧ j.val + 1 < p := ⟨Nat.succ_pos _, hj_lt⟩
  simp only [hb, and_self, ↓reduceDIte]
  exact congrArg x (Fin.ext (Nat.add_sub_cancel j.val 1))

private theorem sum_filter_map_zmod_eq {α β : Type*} [AddCommMonoid β] [DecidableEq β]
    (φ : α ↪ β) (W : Finset α) {B : Finset β} (hBW : B ⊆ W.map φ) :
    (∑ j ∈ W, if φ j ∈ B then φ j else 0) = ∑ a ∈ B, a := by
  classical
  have hmap : (W.filter fun j => φ j ∈ B).map φ = B := by
    ext a
    simp only [mem_map, mem_filter]
    refine ⟨fun ⟨_, ⟨_, hjB⟩, h⟩ => h ▸ hjB, fun haB => ?_⟩
    obtain ⟨j, hjW, h⟩ := mem_map.mp (hBW haB)
    exact ⟨j, ⟨hjW, h ▸ haB⟩, h⟩
  rw [← sum_filter, ← sum_map _ φ (fun a => a), hmap]

private theorem savickyZakPointer_mixed_of_ne_sum {p : ℕ} [Fact p.Prime] (hp : 251 ≤ p)
    {U : Finset (Fin (p - 1))} (hUc_card : (p + 5) / 2 ≤ Uᶜ.card)
    {β₁ β₂ : Fin (p - 1) → Bool}
    (hs : (∑ i ∈ U, if β₁ i then szWeight p i else 0) ≠
      ∑ i ∈ U, if β₂ i then szWeight p i else 0) :
    ∃ γ : Fin (p - 1) → Bool,
      savickyZakPointer p (fun i => if i ∈ U then β₁ i else γ i) ≠
        savickyZakPointer p (fun i => if i ∈ U then β₂ i else γ i) := by
  classical
  let φ := szWeight p
  let s₁ : ZMod p := ∑ i ∈ U, if β₁ i then φ i else 0
  let s₂ : ZMod p := ∑ i ∈ U, if β₂ i then φ i else 0
  let Δ : ZMod p := s₂ - s₁
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  let A : Finset (ZMod p) := Uᶜ.map φ
  let shiftΔ : ZMod p ↪ ZMod p := ⟨fun x => x + Δ, add_left_injective Δ⟩
  have hA_card : (p + 5) / 2 ≤ A.card := (card_map φ).symm ▸ hUc_card
  have hAshift_card : (A.map shiftΔ).card = A.card := card_map shiftΔ
  have hcard_zmod : Fintype.card (ZMod p) = p := ZMod.card p
  have hinter : (A ∩ A.map shiftΔ).Nonempty := by finset_card [A, A.map shiftΔ, hcard_zmod]
  obtain ⟨y, hy⟩ := hinter
  obtain ⟨j₂, hj₂Uc, rfl⟩ := mem_map.mp (mem_inter.mp hy).1
  obtain ⟨x₁, hx₁A, hx₁_eq⟩ := mem_map.mp (mem_inter.mp hy).2
  obtain ⟨j₁, hj₁Uc, rfl⟩ := mem_map.mp hx₁A
  have hφ_delta : φ j₁ + Δ = φ j₂ := hx₁_eq
  have hj₁_ne_j₂ : j₁ ≠ j₂ := fun h => by
    subst h
    exact hΔ (by linear_combination hφ_delta)
  let W : Finset (Fin (p - 1)) := (Uᶜ.erase j₁).erase j₂
  have hW_card : (p + 1) / 2 ≤ W.card := by
    dsimp only [W]
    finset_card [Uᶜ, {j₁}, {j₂}]
  obtain ⟨B, hBS, hBsum⟩ := exists_subset_sum_zmod hp (W.map φ) (zero_notMem_map_szWeight W)
    ((card_map φ).symm ▸ hW_card) (-s₁)
  let γ : Fin (p - 1) → Bool := fun j =>
    if j = j₁ then true else if j = j₂ then false else decide (φ j ∈ B)
  have hW_sum : (∑ j ∈ W, if γ j then φ j else 0) = -s₁ := by
    rw [← hBsum, ← sum_filter_map_zmod_eq φ W hBS]
    exact sum_congr rfl fun j hjW => by
      simp [γ, ne_of_mem_erase hjW, ne_of_mem_erase (mem_of_mem_erase hjW)]
  have hUc_decomp : Uᶜ = insert j₁ (insert j₂ W) := by
    ext j
    simp only [W, mem_insert, mem_erase]
    grind
  have hγ_Uc : (∑ j ∈ Uᶜ, if γ j then φ j else 0) = φ j₁ - s₁ := by
    rw [hUc_decomp, sum_insert (by simp [W, hj₁_ne_j₂]), sum_insert (by simp [W]), hW_sum]
    simp [γ, hj₁_ne_j₂.symm, sub_eq_add_neg]
  refine ⟨γ, ?_⟩
  rw [savickyZakPointer_ite_eq_of_sum U β₁ γ j₁ (by linear_combination hγ_Uc),
    savickyZakPointer_ite_eq_of_sum U β₂ γ j₂ (by
      dsimp only [s₁, s₂, Δ] at hγ_Uc hφ_delta
      linear_combination hγ_Uc + hφ_delta)]
  simp [mem_compl.mp hj₁Uc, mem_compl.mp hj₂Uc, γ, hj₁_ne_j₂.symm]

private theorem isSubfuncMixed_savickyZakPointer {p : ℕ} [Fact p.Prime] (hp : 251 ≤ p) :
    IsSubfuncMixed ((p - 7) / 2) (savickyZakPointer p) := by
  classical
  intro U hU β₁ β₂ ⟨i₀, hi₀U, hβ_ne⟩ _
  have hUc_card : (p + 5) / 2 ≤ (Uᶜ : Finset (Fin (p - 1))).card := by finset_card [U]
  let s₁ : ZMod p := ∑ i ∈ U, if β₁ i then szWeight p i else 0
  let s₂ : ZMod p := ∑ i ∈ U, if β₂ i then szWeight p i else 0
  by_cases hs : s₁ = s₂
  · obtain ⟨B, hBS, hBsum⟩ := exists_subset_sum_zmod hp (Uᶜ.map (szWeight p))
      (zero_notMem_map_szWeight Uᶜ) (by
        rw [card_map]
        omega) (szWeight p i₀ - s₁)
    let γ : Fin (p - 1) → Bool := fun j => decide (szWeight p j ∈ B)
    have hγ_sum : (∑ j ∈ Uᶜ, if γ j then szWeight p j else 0) = szWeight p i₀ - s₁ := by
      rw [← hBsum, ← sum_filter_map_zmod_eq (szWeight p) Uᶜ hBS]
      exact sum_congr rfl fun j _ => by simp [γ]
    have hs1_eq : s₁ + (∑ j ∈ Uᶜ, if γ j then szWeight p j else 0) = szWeight p i₀ := by
      rw [hγ_sum]
      exact add_sub_cancel s₁ _
    have hs2_eq : s₂ + (∑ j ∈ Uᶜ, if γ j then szWeight p j else 0) = szWeight p i₀ :=
      hs.symm ▸ hs1_eq
    refine ⟨γ, ?_⟩
    rw [savickyZakPointer_ite_eq_of_sum U β₁ γ i₀ hs1_eq,
      savickyZakPointer_ite_eq_of_sum U β₂ γ i₀ hs2_eq]
    simpa [hi₀U] using hβ_ne
  · exact savickyZakPointer_mixed_of_ne_sum hp hUc_card hs

end SavickyZakMixed

/-- **Savický–Žák semantic read-once vs. time-`(m + 1)` semantic read-`2` exponential cliff** for
general non-oblivious Boolean branching programs (Savický and Žák 2000;
[Jukna, Chapter 16][Jukna2012]): for every prime `p ≥ 251`, `savickyZakPointer p` on `m = p - 1`
bits is computed in time `p` by a semantic read-`2` deterministic branching program of exact size
`p * (p - 1) + 2`, whereas every semantic read-once (`IsSemanticReadK 1`) deterministic branching
program computing `savickyZakPointer p` has size at least `2 ^ ((p - 7) / 4) + 2`. -/
theorem savickyZakPointer_semanticReadOne_separation {p : ℕ} [Fact p.Prime] (hp : 251 ≤ p) :
    (∃ Q : BranchingProgram (Fin (p - 1)) Bool,
      (∀ x, Q.eval x = savickyZakPointer p x) ∧ Q.RunsInTime p ∧ Q.IsSemanticReadK 2 ∧
      Q.size = p * (p - 1) + 2) ∧
    (∀ P : BranchingProgram (Fin (p - 1)) Bool,
      P.IsSemanticReadK 1 → (∀ x, P.eval x = savickyZakPointer p x) →
      2 ^ ((p - 7) / 4) + 2 ≤ P.size) := by
  refine ⟨savickyZak_upper_bound (by omega), fun P hsem hcomp => ?_⟩
  have hmix2 := isSubfuncMixed_savickyZakPointer hp
  have hmix : IsSubfuncMixed (2 * ((p - 7) / 4)) (savickyZakPointer p) :=
    fun U hU => hmix2 U (hU.trans (by omega))
  simpa [Fintype.card_bool] using card_pow_add_two_le_size_of_isSemanticReadOne
    (α := Bool) (t := (p - 7) / 4) (m := p - 1)
    (by simp) (by omega) (by omega) hmix P hsem hcomp

end Cslib.BranchingPrograms

end
