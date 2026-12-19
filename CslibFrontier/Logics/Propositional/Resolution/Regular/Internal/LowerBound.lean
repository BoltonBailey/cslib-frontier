/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Regular.Internal.XorPath
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.Resolution.Regular.Internal.JumpTrace
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rerouting, counting bounds, parity killer, Case 1/2 bounds, and decision-DAG lower bound

Combines clean-block rerouting (`no_leaf_of_not_jump`), numeric and embedding-hitting bounds, the
`DeadRed` parity killer, the Case 1 layer-1 bit-flip injection, and the product sample-space union
bound to prove `two_pow_le_size_decisionDAG_binaryStoneCNF_aux`.

## Main results

* `Cslib.Logic.PL.Regular.Internal.card_xorDagVertex_le`,
  `Cslib.Logic.PL.Regular.Internal.stoneBits_le`: vertex-count and bit-width upper bounds for
  `r ≥ 10`.
* `Cslib.Logic.PL.Regular.Internal.two_pow_le_size_decisionDAG_binaryStoneCNF_aux`: every
  read-once `DecisionDAG` solving `Search(binaryStoneCNF ...)` on `XorDagVertex r` (`r ≥ 10`) has
  size at least `2 ^ (2 ^ (r - 7))`.
-/

public section

namespace Cslib.Logic.PL.Regular.Internal

open Cslib.Logic.PL
open scoped Finset

section LowerBound

variable {r : ℕ}

/-! ### 1. Clean-block rerouting and leaf impossibility -/

private structure RerouteWitness (r : ℕ) where
  jStar : Fin (28 * 2 ^ (r - 7))
  v_x : GridCol r
  y : GridCol r

private instance (r : ℕ) : Fintype (RerouteWitness r) :=
  Fintype.ofEquiv (Fin (28 * 2 ^ (r - 7)) × GridCol r × GridCol r)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun w => (w.jStar, w.v_x, w.y)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private theorem card_rerouteWitness (r : ℕ) :
    Fintype.card (RerouteWitness r) = 28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r := by
  change (Finset.univ.map _).card = _
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_assoc]

private def RerouteAvoids (P : XorPath r) (R : Finset (XorDagVertex r))
    (w : RerouteWitness r) : Prop :=
  2 ≤ w.jStar.val ∧ (∀ u ∈ R, blockOfVertex r u ≠ w.jStar.val) ∧
  ∀ u ∈ R, blockOfVertex r u ≤ w.jStar.val →
    isOnPath (reroutePath P w.jStar.val w.y w.v_x) u = false

open scoped Classical in
private theorem reroute_badPairs_card_le (hr : 0 < r) (P : XorPath r)
    (R : Finset (XorDagVertex r)) {jStar : ℕ} (hj2 : 2 ≤ jStar) (hjB : jStar < 2 ^ (r - 2))
    (hclean : ∀ u ∈ R, blockOfVertex r u ≠ jStar) :
    (Finset.univ.filter fun p : GridCol r × GridCol r =>
      ∃ u ∈ R, blockOfVertex r u ≤ jStar ∧
        isOnPath (reroutePath P jStar p.2 p.1) u = true).card ≤ R.card * 2 ^ r := by
  let sliceU : XorDagVertex r → Finset (GridCol r × GridCol r) := fun u =>
    Finset.univ.filter fun p =>
      blockOfVertex r u ≤ jStar ∧ isOnPath (reroutePath P jStar p.2 p.1) u = true
  have hsub : (Finset.univ.filter fun p : GridCol r × GridCol r =>
      ∃ u ∈ R, blockOfVertex r u ≤ jStar ∧
        isOnPath (reroutePath P jStar p.2 p.1) u = true) ⊆ R.biUnion sliceU := fun p hp =>
    let ⟨u, huR, hule, hon⟩ := (Finset.mem_filter.1 hp).2
    Finset.mem_biUnion.2 ⟨u, huR, Finset.mem_filter.2 ⟨Finset.mem_univ _, hule, hon⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ r) fun u huR => ?_).trans_eq (smul_eq_mul ..)
  have hcard_inj : ∀ (f : GridCol r × GridCol r → GridCol r),
      Set.InjOn f (sliceU u : Set _) → (sliceU u).card ≤ 2 ^ r := fun f hf =>
    (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hf).trans (by simp)
  by_cases hule : blockOfVertex r u ≤ jStar
  · cases u with
    | tree d i =>
      simp only [blockOfVertex_tree] at hule
      omega
    | grid l x_u =>
      have hl_lt : l.val < jStar * r :=
        Nat.lt_mul_of_div_lt (blockOfVertex_grid r l x_u ▸ lt_of_le_of_ne hule (hclean _ huR)) hr
      rcases Nat.eq_zero_or_pos l.val with hl0 | hl1
      · have hemp : sliceU (.grid l x_u) = ∅ := by
          ext p
          simp [sliceU, isOnPath_grid, hl0]
        simp [hemp]
      · by_cases hlr : l.val ≤ r
        · refine hcard_inj (fun p => (mixPairEquiv r l.val p).2) fun p₁ h1 p₂ h2 heq => ?_
          simp only [Finset.mem_coe, sliceU, Finset.mem_filter, Finset.mem_univ, true_and,
            isOnPath_grid, decide_eq_true_eq] at h1 h2
          have hf : ∀ p : GridCol r × GridCol r,
              x_u = pathGrid (reroutePath P jStar p.2 p.1) l.val →
              (mixPairEquiv r l.val p).1 = x_u := fun p hp =>
            (mixPairEquiv_fst r l.val p).trans
              ((pathGrid_reroutePath_low hr P hj2 hjB p.2 p.1 hl1 hlr).symm.trans hp.symm)
          exact (mixPairEquiv r l.val).injective
            (Prod.ext ((hf p₁ h1.2.2).trans (hf p₂ h2.2.2).symm) heq)
        · refine hcard_inj Prod.fst fun p₁ h1 p₂ h2 heq => ?_
          simp only [Finset.mem_coe, sliceU, Finset.mem_filter, Finset.mem_univ, true_and,
            isOnPath_grid, decide_eq_true_eq] at h1 h2
          have hs : ∀ p : GridCol r × GridCol r,
              x_u = pathGrid (reroutePath P jStar p.2 p.1) l.val → p.2 = x_u := fun p hp =>
            (pathGrid_reroutePath_col hr P hjB p.2 p.1 (by omega) hl_lt.le).symm.trans hp.symm
          exact Prod.ext heq ((hs p₁ h1.2.2).trans (hs p₂ h2.2.2).symm)
  · simp only [sliceU, hule, false_and, Finset.filter_false, Finset.card_empty, Nat.zero_le]

private theorem reroutePath_agree_on_trace (hr10 : 10 ≤ r) {D : StoneDAG r} {π : StoneEmb r}
    {P : XorPath r} {ρ : StoneColor r} (hnone : firstJumpTrace D π P ρ D.start [] = none)
    {w : RerouteWitness r} (hclean : ∀ u ∈ queriedRedVerts π (stoneTrace D π P ρ).2,
      blockOfVertex r u ≠ w.jStar.val)
    (havoid : ∀ u ∈ queriedRedVerts π (stoneTrace D π P ρ).2,
      blockOfVertex r u ≤ w.jStar.val →
      isOnPath (reroutePath P w.jStar.val w.y w.v_x) u = false) :
    ∀ var ∈ (stoneTrace D π P ρ).2,
      stoneAssign π (reroutePath P w.jStar.val w.y w.v_x) ρ var = stoneAssign π P ρ var := by
  intro var hvar
  cases hsv : redVertOfVar π var with
  | none => exact stoneAssign_eq_of_redVertOfVar_none π _ P ρ hsv
  | some u =>
    have hvar_eq := (redVertOfVar_eq_some_iff π).1 hsv
    subst hvar_eq
    rw [stoneAssign_inr_image, stoneAssign_inr_image]
    have huR : u ∈ queriedRedVerts π (stoneTrace D π P ρ).2 :=
      (mem_queriedRedVerts_iff π _ u).2 hvar
    rcases lt_or_gt_of_ne (hclean u huR) with hlt | hgt
    · have hjlt := w.jStar.isLt
      rw [havoid u huR hlt.le, not_isOnPath_of_firstJumpTrace_none hr10 hnone u huR (by omega)]
    · rw [isOnPath_reroutePath_gt hgt]

open scoped Classical in
private theorem exists_clean_block_and_badPairs (hr10 : 10 ≤ r) (P : XorPath r)
    (R : Finset (XorDagVertex r)) (hR_le : R.card ≤ 2 * 2 ^ (r - 7)) :
    ∃ jStar : Fin (28 * 2 ^ (r - 7)), 2 ≤ jStar.val ∧
      (∀ u ∈ R, blockOfVertex r u ≠ jStar.val) ∧
      (Finset.univ.filter fun p : GridCol r × GridCol r =>
        ∃ u ∈ R, blockOfVertex r u ≤ jStar.val ∧
          isOnPath (reroutePath P jStar.val p.2 p.1) u = true).card ≤ R.card * 2 ^ r := by
  have ht8 : 8 ≤ 2 ^ (r - 7) := Nat.pow_le_pow_right two_pos (by omega : 3 ≤ r - 7)
  have hlt : (R.image (blockOfVertex r)).card < (Finset.Ico 2 (28 * 2 ^ (r - 7))).card := by
    have h1 : (R.image (blockOfVertex r)).card ≤ R.card := Finset.card_image_le
    rw [Nat.card_Ico]
    omega
  obtain ⟨jStar, hj_int, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_Ico] at hj_int
  have hclean : ∀ u ∈ R, blockOfVertex r u ≠ jStar :=
    fun u hu heq => hj_not (Finset.mem_image.2 ⟨u, hu, heq⟩)
  have hB := two_pow_sub_two_eq hr10
  exact ⟨⟨jStar, hj_int.2⟩, hj_int.1, hclean,
    reroute_badPairs_card_le (by omega) P R hj_int.1 (by omega) hclean⟩

private theorem reroute_exists_avoiding (hr10 : 10 ≤ r) {D : StoneDAG r} (π : StoneEmb r)
    (P : XorPath r) (ρ : StoneColor r) (forbid : Finset (GridCol r))
    (hforbid : forbid.card ≤ 32 * 2 ^ (r - 7) + 1) :
    ∃ w : RerouteWitness r, w.v_x ∉ forbid ∧
      RerouteAvoids P (queriedRedVerts π (stoneTrace D π P ρ).2) w := by
  classical
  let R := queriedRedVerts π (stoneTrace D π P ρ).2
  have hR_le : R.card ≤ 2 * 2 ^ (r - 7) := (tracePrefix_stop_card_le D π (stoneAssign π P ρ)).2
  obtain ⟨jStar, hj2, hclean, hbad⟩ := exists_clean_block_and_badPairs hr10 P R hR_le
  let T : Finset (GridCol r) := Finset.univ \ forbid
  have hT_card : R.card < T.card := by
    have hW := two_pow_r_eq hr10
    have h1 : 1 ≤ 2 ^ (r - 7) := Nat.one_le_two_pow
    have hu : (Finset.univ : Finset (GridCol r)).card = 2 ^ r := by simp
    dsimp only [T]
    finset_card
  let badPairs := Finset.univ.filter fun p : GridCol r × GridCol r =>
    ∃ u ∈ R, blockOfVertex r u ≤ jStar.val ∧ isOnPath (reroutePath P jStar.val p.2 p.1) u = true
  have hgood_lt : badPairs.card < (T ×ˢ (Finset.univ : Finset (GridCol r))).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact hbad.trans_lt (Nat.mul_lt_mul_of_pos_right hT_card (Nat.two_pow_pos r))
  obtain ⟨⟨v_x, y⟩, hxy_mem, hxy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hgood_lt
  simp only [Finset.mem_product, Finset.mem_univ, and_true, T, Finset.mem_sdiff,
    true_and] at hxy_mem
  simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_and, Bool.not_eq_true] at hxy_not
  exact ⟨⟨jStar, v_x, y⟩, hxy_mem, hj2, hclean, hxy_not⟩

private theorem no_leaf_of_not_jump (hr10 : 10 ≤ r) {D : StoneDAG r}
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) {π : StoneEmb r}
    {P : XorPath r} {ρ : StoneColor r} (hnone : firstJumpTrace D π P ρ D.start [] = none) :
    stopPred D π (stoneTrace D π P ρ).1 (stoneTrace D π P ρ).2 = true := by
  classical
  have hr : 0 < r := by omega
  by_contra hnot
  obtain ⟨_, _, _, heval, hterm⟩ :=
    tracePrefix_spec D (stopPred D π) (stoneAssign π P ρ) D.start []
  obtain ⟨c, hleaf⟩ := hterm.resolve_left hnot
  have heval_c : D.eval (stoneAssign π P ρ) = c := by
    rw [DecisionDAG.eval, heval _ (fun _ _ => rfl), DecisionDAG.evalFrom,
      decisionDAGEval_leaf _ hleaf]
  obtain ⟨hc_mem, hc_false⟩ := hfind (stoneAssign π P ρ)
  rw [heval_c] at hc_mem hc_false
  obtain ⟨hl1, hmem_red, _⟩ := stoneAssign_falsifies_layer1 hr π P ρ hc_mem hc_false
  have hforb : (insert (pathGrid P 1) (touchedLayer1 (stoneTrace D π P ρ).2)).card ≤
      32 * 2 ^ (r - 7) + 1 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (tracePrefix_stop_card_le D π (stoneAssign π P ρ)).1 1)
  obtain ⟨w, hvx_forb, hj2, hclean, havoid⟩ :=
    reroute_exists_avoiding hr10 (D := D) π P ρ _ hforb
  let P' := reroutePath P w.jStar.val w.y w.v_x
  have heval_c' : D.eval (stoneAssign π P' ρ) = c := by
    rw [eval_eq_evalFrom_of_agree_trace D (stopPred D π)
      (reroutePath_agree_on_trace hr10 hnone hclean havoid),
      DecisionDAG.evalFrom, decisionDAGEval_leaf _ hleaf]
  obtain ⟨_, hc_false'⟩ := hfind (stoneAssign π P' ρ)
  have hB := two_pow_sub_two_eq hr10
  have hjlt := w.jStar.isLt
  have hgrid1 : pathGrid P' 1 = w.v_x := pathGrid_reroutePath_one hr P hj2 (by omega) w.y w.v_x
  have hc_true' : c.eval (stoneAssign π P' ρ) = true :=
    (Clause.eval_eq_true_iff _ _).2 ⟨_, hmem_red, by
      simp only [stoneAssign_inr_image, isOnPath_grid, hgrid1, Bool.not_eq_true',
        decide_eq_false_iff_not, not_and]
      exact fun _ heq => hvx_forb (heq ▸ Finset.mem_insert_self _ _)⟩
  rw [heval_c', hc_true'] at hc_false'
  exact absurd hc_false' (by decide)

/-! ### 2. Numeric and combinatorial bounds -/

private theorem descFactorial_add_right (b c k : ℕ) :
    b.descFactorial (c + k) = b.descFactorial c * (b - c).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, ih,
      show b - (c + k) = (b - c) - k by omega]
    ring

private theorem pow_sub_le_mul_pow (m d w : ℕ) (hd : d ≤ m) (hw : 0 < w) :
    m ^ w - (m - d) ^ w ≤ w * d * m ^ (w - 1) := by
  induction w with
  | zero => exact absurd hw (Nat.lt_irrefl 0)
  | succ w ih =>
    rcases Nat.eq_zero_or_pos w with rfl | hw'
    · simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, mul_one]
      omega
    · have hdiff : m ^ (w + 1) - (m - d) ^ (w + 1) =
          (m - d) * (m ^ w - (m - d) ^ w) + d * m ^ w := by
        have h1 : m ^ (w + 1) = (m - d) * m ^ w + d * m ^ w := by
          rw [pow_succ', ← add_mul, Nat.sub_add_cancel hd]
        have hpow_le : (m - d) ^ w ≤ m ^ w := Nat.pow_le_pow_left (Nat.sub_le m d) w
        rw [h1, pow_succ' (m - d), add_comm ((m - d) * m ^ w),
          Nat.add_sub_assoc (Nat.mul_le_mul_left _ hpow_le), ← Nat.mul_sub_left_distrib, add_comm]
      have hm_succ : m ^ w = m * m ^ (w - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hw', pow_succ']
      rw [hdiff]
      calc (m - d) * (m ^ w - (m - d) ^ w) + d * m ^ w
          ≤ m * (w * d * m ^ (w - 1)) + d * m ^ w :=
            Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le m d) (ih hw')) _
        _ = (w + 1) * d * m ^ w := by
            rw [show m * (w * d * m ^ (w - 1)) = w * d * m ^ w by
              rw [← mul_assoc, mul_comm m (w * d), mul_assoc, ← hm_succ]]
            ring

private theorem card_xorDagVertex_ge (r : ℕ) (hr10 : 10 ≤ r) :
    2 ^ (2 * r) ≤ Fintype.card (XorDagVertex r) := by
  rw [card_xorDagVertex]
  have h1 : 2 ^ r ≤ 2 ^ (r - 2) * r := by
    rw [show 2 ^ r = 2 ^ (r - 2) * 4 by
      rw [show r = (r - 2) + 2 by omega, pow_add]
      norm_num]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2 : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [two_mul, pow_add]
  have h3 : 2 ^ r * 2 ^ r ≤ (2 ^ (r - 2) * r + 1) * 2 ^ r :=
    Nat.mul_le_mul_right _ (h1.trans (Nat.le_add_right _ 1))
  omega

/-- Upper bound `#XorDagVertex r + 2 ≤ 2 ^ (3 * r)` for `r ≥ 10`. -/
theorem card_xorDagVertex_le (r : ℕ) (hr10 : 10 ≤ r) :
    Fintype.card (XorDagVertex r) + 2 ≤ 2 ^ (3 * r) := by
  rw [card_xorDagVertex, add_mul, one_mul]
  have h1 : 2 ^ (r - 2) * r * 2 ^ r ≤ 2 ^ (3 * r - 2) := by nat_log
  have h2 : 2 ^ r + (2 ^ r - 1) + 2 ≤ 2 ^ (3 * r - 2) :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le _ _) _) _).trans (by nat_log)
  have : (2 ^ (r - 2) * r * 2 ^ r) + (2 ^ r + (2 ^ r - 1) + 2) ≤ 2 ^ (3 * r) := by nat_log
  omega

/-- Linear upper bound `stoneBits r ≤ 12 * r + 8` for `r ≥ 10`. -/
theorem stoneBits_le (r : ℕ) (hr10 : 10 ≤ r) : stoneBits r ≤ 12 * r + 8 := by
  rw [stoneBits]
  have hclog : Nat.clog 2 (Fintype.card (XorDagVertex r) + 2) ≤ 3 * r :=
    (Nat.clog_le_iff_le_pow one_lt_two).2 (card_xorDagVertex_le r hr10)
  omega

private theorem numeric_r10_bounds (r : ℕ) (hr10 : 10 ≤ r) :
    32 * Fintype.card (XorDagVertex r) ^ 2 ≤ 2 ^ stoneBits r ∧
    (2 ^ stoneBits r) ^ (2 ^ r) ≤
      2 * (2 ^ stoneBits r - Fintype.card (XorDagVertex r)) ^ (2 ^ r) ∧
    28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r * 2 ^ (8 * 2 ^ (r - 7)) ≤
      2 ^ Fintype.card (XorDagVertex r) := by
  let N := Fintype.card (XorDagVertex r)
  have hN_ge : 2 ^ (2 * r) ≤ N := card_xorDagVertex_ge r hr10
  have hN2_le : N ^ 2 ≤ (N + 2) ^ 4 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h256 : 256 * (N + 2) ^ 4 ≤ 2 ^ stoneBits r := by
    rw [stoneBits]
    nat_log
  have h32 : 32 * N ^ 2 ≤ 2 ^ stoneBits r := (by omega : 32 * N ^ 2 ≤ 256 * (N + 2) ^ 4).trans h256
  refine ⟨h32, ?_, ?_⟩
  · have hW_pos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hWN : 2 ^ r ≤ N := (Nat.pow_le_pow_right two_pos (by omega : r ≤ 2 * r)).trans hN_ge
    have hNm : N ≤ 2 ^ stoneBits r :=
      ((Nat.le_self_pow (by norm_num) N).trans (by omega : N ^ 2 ≤ 32 * N ^ 2)).trans h32
    have hdiff := pow_sub_le_mul_pow (2 ^ stoneBits r) N (2 ^ r) hNm hW_pos
    have hmul : 2 * (2 ^ r * N) ≤ 2 ^ stoneBits r :=
      (by nlinarith only [hWN] : 2 * (2 ^ r * N) ≤ 32 * N ^ 2).trans h32
    have hm_pow : (2 ^ stoneBits r) ^ (2 ^ r) =
        2 ^ stoneBits r * (2 ^ stoneBits r) ^ (2 ^ r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hW_pos, pow_succ']
    have hle : 2 * (2 ^ r * N * (2 ^ stoneBits r) ^ (2 ^ r - 1)) ≤ (2 ^ stoneBits r) ^ (2 ^ r) := by
      rw [← mul_assoc, hm_pow]
      exact Nat.mul_le_mul_right _ hmul
    have hsub_le : (2 ^ stoneBits r - N) ^ (2 ^ r) ≤ (2 ^ stoneBits r) ^ (2 ^ r) :=
      Nat.pow_le_pow_left (Nat.sub_le _ _) _
    have h2diff := (Nat.mul_le_mul_left 2 hdiff).trans hle
    change (2 ^ stoneBits r) ^ (2 ^ r) ≤ 2 * (2 ^ stoneBits r - N) ^ (2 ^ r)
    omega
  · have h3r : 3 * r ≤ 2 ^ r := by
      have : r - 2 < 2 ^ (r - 2) := Nat.lt_two_pow_self
      have : 2 ^ r = 4 * 2 ^ (r - 2) := by
        rw [show r = (r - 2) + 2 by omega, pow_add, mul_comm]
        norm_num
      omega
    have h8t : 8 * 2 ^ (r - 7) ≤ 2 ^ r := by nat_log
    have hadd : 2 ^ r + 2 ^ r ≤ 2 ^ (2 * r) := by nat_log
    have hexp : 3 * r + 8 * 2 ^ (r - 7) ≤ N := by omega
    nat_log

private theorem card_xorDagVertex_lt_two_pow_stoneBits (r : ℕ) (hr10 : 10 ≤ r) :
    Fintype.card (XorDagVertex r) < 2 ^ stoneBits r := by
  have hN1 : 1 ≤ Fintype.card (XorDagVertex r) :=
    Nat.one_le_two_pow.trans (card_xorDagVertex_ge r hr10)
  have h32 := (numeric_r10_bounds r hr10).1
  nlinarith

private theorem card_le_card_prod_of_slices {γ α β : Type*} [Fintype α]
    (S : Finset γ) (e : γ → α × β) (he : Function.Injective e) (slice : α → Finset β)
    (hmem : ∀ g ∈ S, (e g).2 ∈ slice (e g).1) (k M : ℕ) (hk : ∀ a : α, (slice a).card * k ≤ M) :
    S.card * k ≤ Fintype.card α * M := by
  classical
  let e' : γ → Σ _ : α, β := fun g => ⟨(e g).1, (e g).2⟩
  have hle : S.card ≤ ((Finset.univ : Finset α).sigma slice).card :=
    Finset.card_le_card_of_injOn e' (fun g hg => Finset.mem_sigma.2 ⟨Finset.mem_univ _, hmem g hg⟩)
      fun _ _ _ _ h => he (Prod.ext (congrArg Sigma.fst h)
        (congrArg (fun p : (Σ _ : α, β) => p.2) h))
  refine (Nat.mul_le_mul_right k hle).trans ?_
  rw [Finset.card_sigma, Finset.sum_mul]
  exact (Finset.sum_le_card_nsmul _ _ M fun a _ => hk a).trans_eq (by simp)

private theorem card_bound_of_node_slices {α : Type*} [DecidableEq α] {n c t M : ℕ}
    {S : Finset α} {slice : Fin n → Finset α} (hsub : S ⊆ Finset.univ.biUnion slice)
    (hslice : ∀ u : Fin n, (slice u).card * 2 ^ ((c + 1) * t) ≤ M) (hn : n ≤ 2 ^ t) :
    S.card * 2 ^ (c * t) ≤ M := by
  have hmul : S.card * 2 ^ ((c + 1) * t) ≤ n * M := by
    refine (Nat.mul_le_mul_right _
      ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
    rw [Finset.sum_mul]
    exact (Finset.sum_le_card_nsmul _ _ M fun u _ => hslice u).trans_eq (by simp)
  have hle_t : S.card * 2 ^ (c * t) * 2 ^ t ≤ M * 2 ^ t := by
    rw [mul_assoc, ← pow_add, show c * t + t = (c + 1) * t by ring, mul_comm M]
    exact hmul.trans (Nat.mul_le_mul_right _ hn)
  exact Nat.le_of_mul_le_mul_right hle_t (Nat.two_pow_pos t)

private noncomputable def embHittingSet {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (S : Finset β) (k : ℕ) : Finset (α ↪ β) :=
  Finset.univ.filter fun π : α ↪ β => k ≤ (Finset.univ.filter fun x => π x ∈ S).card

private theorem card_emb_hitting_ge_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (S : Finset β) (k : ℕ) (hk : k ≤ Fintype.card α) :
    (embHittingSet (α := α) S k).card * (Fintype.card β - Fintype.card α) ^ k ≤
      (Fintype.card α * S.card) ^ k * Fintype.card (α ↪ β) := by
  classical
  let a := Fintype.card α
  let b := Fintype.card β
  let piece : Finset α → Finset (α ↪ β) := fun R => Finset.univ.filter fun π => ∀ x ∈ R, π x ∈ S
  have hcover : embHittingSet S k ⊆ ((Finset.univ : Finset α).powersetCard k).biUnion piece := by
    intro π hπ
    obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.1 hπ).2
    exact Finset.mem_biUnion.2 ⟨R, Finset.mem_powersetCard.2 ⟨Finset.subset_univ R, hR_card⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hxR => (Finset.mem_filter.1 (hR_sub hxR)).2⟩⟩
  have hpiece_le : ∀ R ∈ (Finset.univ : Finset α).powersetCard k,
      (piece R).card * (b - a) ^ k ≤ S.card ^ k * Fintype.card (α ↪ β) := fun R hR => by
    let f : {π : α ↪ β // π ∈ piece R} →
        ({x : α // x ∈ R} ↪ {y : β // y ∈ S}) × ({x : α // x ∉ R} ↪ β) := fun π =>
      (⟨fun x => ⟨π.val x.val, (Finset.mem_filter.1 π.property).2 x.val x.property⟩,
          fun _ _ h => Subtype.ext (π.val.injective (congrArg Subtype.val h))⟩,
       ⟨fun x => π.val x.val, fun _ _ h => Subtype.ext (π.val.injective h)⟩)
    have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ heq =>
      Subtype.ext (DFunLike.ext _ _ fun x =>
        if hx : x ∈ R then congrArg (fun p => (p.1 ⟨x, hx⟩).val) heq
        else congrArg (fun p => p.2 ⟨x, hx⟩) heq)
    have hcard_le : (piece R).card ≤ S.card.descFactorial k * b.descFactorial (a - k) := by
      rw [← Fintype.card_coe (piece R)]
      refine (Fintype.card_le_of_injective f hf_inj).trans ?_
      rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
        Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
        (Finset.mem_powersetCard.1 hR).2]
    have h2 : (b - a) ^ k ≤ (b - (a - k)).descFactorial k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · exact (Nat.pow_le_pow_left (by omega) k).trans
          (Nat.pow_sub_le_descFactorial (b - (a - k)) k)
    calc (piece R).card * (b - a) ^ k
        ≤ S.card ^ k * b.descFactorial (a - k) * (b - (a - k)).descFactorial k :=
          (Nat.mul_le_mul_right _ hcard_le).trans
            (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)) h2)
      _ = S.card ^ k * Fintype.card (α ↪ β) := by
          rw [mul_assoc, ← descFactorial_add_right, Nat.sub_add_cancel hk,
            Fintype.card_embedding_eq]
  calc (embHittingSet (α := α) S k).card * (b - a) ^ k
      ≤ (∑ R ∈ (Finset.univ : Finset α).powersetCard k, (piece R).card) * (b - a) ^ k :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ ≤ a.choose k * (S.card ^ k * Fintype.card (α ↪ β)) := by
        rw [Finset.sum_mul]
        exact (Finset.sum_le_sum hpiece_le).trans (by simp [Finset.card_powersetCard, a])
    _ ≤ (a * S.card) ^ k * Fintype.card (α ↪ β) := by
        rw [mul_pow, mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_pow a k)

/-! ### 3. The `DeadRed` parity killer -/

private noncomputable def rerouteWitness (hr10 : 10 ≤ r) (D : StoneDAG r)
    (π : StoneEmb r) (P : XorPath r) (ρ : StoneColor r) : RerouteWitness r :=
  (reroute_exists_avoiding hr10 (D := D) π P ρ _
    ((tracePrefix_stop_card_le D π (stoneAssign π P ρ)).1.trans (Nat.le_succ _))).choose

private theorem rerouteWitness_spec (hr10 : 10 ≤ r) (D : StoneDAG r) (π : StoneEmb r)
    (P : XorPath r) (ρ : StoneColor r) :
    (rerouteWitness hr10 D π P ρ).v_x ∉ touchedLayer1 (stoneTrace D π P ρ).2 ∧
      RerouteAvoids P (queriedRedVerts π (stoneTrace D π P ρ).2)
        (rerouteWitness hr10 D π P ρ) :=
  (reroute_exists_avoiding hr10 (D := D) π P ρ _
    ((tracePrefix_stop_card_le D π (stoneAssign π P ρ)).1.trans (Nat.le_succ _))).choose_spec

private theorem eval_overwriteAssign_eq_evalFrom (hr10 : 10 ≤ r) {D : StoneDAG r} {u : Fin D.size}
    {π : StoneEmb r} {P : XorPath r} {ρ : StoneColor r} {w : RerouteWitness r}
    {hl1 : 1 < 2 ^ (r - 2) * r + 1} {s₀ : StoneId r}
    (hnone : firstJumpTrace D π P ρ D.start [] = none) (hu : (stoneTrace D π P ρ).1 = u)
    (hvx_not : w.v_x ∉ touchedLayer1 (stoneTrace D π P ρ).2)
    (hav : RerouteAvoids P (queriedRedVerts π (stoneTrace D π P ρ).2) w) :
    let P' := reroutePath P w.jStar.val w.y w.v_x
    D.eval (overwriteAssign π P' ρ hl1 s₀) = D.evalFrom u (overwriteAssign π P' ρ hl1 s₀) := by
  obtain ⟨hj2, hclean, havoid⟩ := hav
  have hB := two_pow_sub_two_eq hr10
  have hjlt := w.jStar.isLt
  have hgrid1 : pathGrid (reroutePath P w.jStar.val w.y w.v_x) 1 = w.v_x :=
    pathGrid_reroutePath_one (by omega) P hj2 (by omega) w.y w.v_x
  have hagree := reroutePath_agree_on_trace hr10 hnone hclean havoid
  refine hu ▸ eval_eq_evalFrom_of_agree_trace D (stopPred D π) fun var hmem => ?_
  cases var with
  | inl p =>
    rcases p with ⟨v, j⟩
    have hv_ne : v ≠ .grid ⟨1, hl1⟩ (pathGrid (reroutePath P w.jStar.val w.y w.v_x) 1) := by
      intro rfl
      exact hvx_not ((mem_touchedLayer1_iff _ _).2 ⟨hl1, j, hgrid1 ▸ hmem⟩)
    simp only [overwriteAssign_inl, hv_ne, ↓reduceIte, stoneAssign_inl]
  | inr s => exact (overwriteAssign_inr ..).trans (hagree (.inr s) hmem)

private theorem deadRed_enc_inj_ordered (hr10 : 10 ≤ r) {D : StoneDAG r}
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) (u : Fin D.size)
    (π : StoneEmb r) (P : XorPath r) (F : Finset (StoneId r)) (hF_sub : F ⊆ DeadRed D u)
    (hF_disj : ∀ s ∈ F, ∀ v, π v ≠ s) {ρ₁ ρ₂ : StoneColor r}
    (hnone₁ : firstJumpTrace D π P ρ₁ D.start [] = none) (hu₁ : (stoneTrace D π P ρ₁).1 = u)
    (hnone₂ : firstJumpTrace D π P ρ₂ D.start [] = none) (hu₂ : (stoneTrace D π P ρ₂).1 = u)
    (hres_eq : (fun s : {s : StoneId r // s ∉ F} => ρ₁ s.val) = fun s => ρ₂ s.val)
    (htr_eq : rerouteWitness hr10 D π P ρ₁ = rerouteWitness hr10 D π P ρ₂)
    {s₀ : StoneId r} (hs₀F : s₀ ∈ F) (hρ₁_f : ρ₁ s₀ = false) (hρ₂_t : ρ₂ s₀ = true) : False := by
  have hl1 : 1 < 2 ^ (r - 2) * r + 1 := layer1_lt (by omega)
  have hex₁ := rerouteWitness_spec hr10 D π P ρ₁
  have hex₂ := rerouteWitness_spec hr10 D π P ρ₂
  generalize rerouteWitness hr10 D π P ρ₁ = w at hex₁ htr_eq
  rw [← htr_eq] at hex₂
  let P' := reroutePath P w.jStar.val w.y w.v_x
  let σ₁ := overwriteAssign π P' ρ₁ hl1 s₀
  let σ₂ := overwriteAssign π P' ρ₂ hl1 s₀
  have hev₁ := eval_overwriteAssign_eq_evalFrom hr10 (hl1 := hl1) (s₀ := s₀)
    hnone₁ hu₁ hex₁.1 hex₁.2
  have hev₂ := eval_overwriteAssign_eq_evalFrom hr10 (hl1 := hl1) (s₀ := s₀)
    hnone₂ hu₂ hex₂.1 hex₂.2
  have hlive : ∀ var, isLiveVar D u var → σ₁ var = σ₂ var := fun var hvar => by
    cases var with
    | inl p =>
      rcases p with ⟨v, j⟩
      by_cases hv : v = .grid ⟨1, hl1⟩ (pathGrid P' 1) <;>
        simp only [σ₁, σ₂, overwriteAssign_inl, hv, ↓reduceIte]
    | inr s =>
      by_cases hs : ∃ v, π v = s
      · obtain ⟨v, rfl⟩ := hs
        simp [σ₁, σ₂]
      · have hsF : s ∉ F := fun hsF' => (mem_deadRed_iff D u s).1 (hF_sub hsF') hvar
        have hnot_im : ∀ v, π v ≠ s := fun v hv => hs ⟨v, hv⟩
        simp only [σ₁, σ₂, overwriteAssign_inr, stoneAssign_inr_notMem π P' ρ₁ hnot_im,
          stoneAssign_inr_notMem π P' ρ₂ hnot_im]
        exact congrFun hres_eq ⟨s, hsF⟩
  have hev_eq : D.eval σ₁ = D.eval σ₂ :=
    hev₁.trans ((evalFrom_eq_of_eq_on_live D hlive).trans hev₂.symm)
  obtain ⟨hc_mem, hc₁_f⟩ := hfind σ₁
  obtain ⟨_, hc₂_f⟩ := hfind σ₂
  rw [← hev_eq] at hc₂_f
  exact deadRed_overwrite_contradiction (by omega) π P' ρ₁ ρ₂ (hF_disj s₀ hs₀F)
    hρ₁_f hρ₂_t hl1 hc_mem hc₁_f hc₂_f

open scoped Classical in
@[irreducible] private noncomputable def deadRhoSet (D : StoneDAG r) (u : Fin D.size)
    (π : StoneEmb r) (P : XorPath r) : Finset (StoneColor r) :=
  Finset.univ.filter fun ρ : StoneColor r =>
    firstJumpTrace D π P ρ D.start [] = none ∧ (stoneTrace D π P ρ).1 = u

@[local simp]
private theorem mem_deadRhoSet (D : StoneDAG r) (u : Fin D.size) (π : StoneEmb r) (P : XorPath r)
    (ρ : StoneColor r) :
    ρ ∈ deadRhoSet D u π P ↔
      firstJumpTrace D π P ρ D.start [] = none ∧ (stoneTrace D π P ρ).1 = u := by
  classical
  unfold deadRhoSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem deadRed_parity_killer (hr10 : 10 ≤ r) {D : StoneDAG r}
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) (u : Fin D.size)
    (hdead : 2 * Fintype.card (XorDagVertex r) ≤ (DeadRed D u).card) (π : StoneEmb r)
    (P : XorPath r) :
    (deadRhoSet D u π P).card * 2 ^ (8 * 2 ^ (r - 7)) ≤ 2 ^ (2 ^ stoneBits r) := by
  classical
  let F : Finset (StoneId r) := DeadRed D u \ Finset.univ.image π
  have hF_card : Fintype.card (XorDagVertex r) ≤ F.card := by
    have h3 : (Finset.univ.image π).card ≤ Fintype.card (XorDagVertex r) :=
      Finset.card_image_le.trans (by simp)
    dsimp only [F]
    finset_card
  have hF_disj : ∀ s ∈ F, ∀ v, π v ≠ s := fun s hs v heq =>
    (Finset.mem_sdiff.1 hs).2 (Finset.mem_image.2 ⟨v, Finset.mem_univ v, heq⟩)
  let enc : StoneColor r → ({s : StoneId r // s ∉ F} → Bool) × RerouteWitness r :=
    fun ρ => (fun s => ρ s.val, rerouteWitness hr10 D π P ρ)
  have henc_inj : Set.InjOn enc (deadRhoSet D u π P : Set _) := fun ρ₁ hρ₁ ρ₂ hρ₂ heq => by
    rw [Finset.mem_coe, mem_deadRhoSet] at hρ₁ hρ₂
    by_contra hne
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 hne
    have hres_eq := congrArg Prod.fst heq
    have htr_eq := congrArg Prod.snd heq
    have hs₀F : s₀ ∈ F := by_contra fun hnotF => hs₀ (congrFun hres_eq ⟨s₀, hnotF⟩)
    cases h1 : ρ₁ s₀
    · exact deadRed_enc_inj_ordered hr10 hfind u π P F Finset.sdiff_subset hF_disj
        hρ₁.1 hρ₁.2 hρ₂.1 hρ₂.2 hres_eq htr_eq hs₀F h1 (by grind)
    · exact deadRed_enc_inj_ordered hr10 hfind u π P F Finset.sdiff_subset hF_disj
        hρ₂.1 hρ₂.2 hρ₁.1 hρ₁.2 hres_eq.symm htr_eq.symm hs₀F (by grind) h1
  have hcard_target : (deadRhoSet D u π P).card ≤
      2 ^ (2 ^ stoneBits r - F.card) * (28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r) := by
    have hle := Finset.card_le_card_of_injOn enc (fun ρ _ => Finset.mem_univ (enc ρ)) henc_inj
    have hsub : Fintype.card {s : StoneId r // s ∉ F} = 2 ^ stoneBits r - F.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, hsub,
      card_rerouteWitness] using hle
  have hF_le : F.card ≤ 2 ^ stoneBits r := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ F
  calc (deadRhoSet D u π P).card * 2 ^ (8 * 2 ^ (r - 7))
      ≤ 2 ^ (2 ^ stoneBits r - F.card) *
          (28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r * 2 ^ (8 * 2 ^ (r - 7))) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hcard_target
    _ ≤ 2 ^ (2 ^ stoneBits r - F.card) * 2 ^ F.card :=
        Nat.mul_le_mul_left _ ((numeric_r10_bounds r hr10).2.2.trans
          (Nat.pow_le_pow_right two_pos hF_card))
    _ = 2 ^ (2 ^ stoneBits r) := by rw [← pow_add, Nat.sub_add_cancel hF_le]

/-! ### 4. Case 1 layer-1 bit-flip injection -/

private abbrev NonLayer1 (r : ℕ) (hl1 : 1 < 2 ^ (r - 2) * r + 1) : Type :=
  {v : XorDagVertex r // ∀ x : GridCol r, v ≠ .grid ⟨1, hl1⟩ x}

private def nonLayer1Embed (hl1 : 1 < 2 ^ (r - 2) * r + 1) (π : StoneEmb r) :
    NonLayer1 r hl1 ↪ StoneId r :=
  ⟨fun v => π v.val, fun _ _ h => Subtype.ext (π.injective h)⟩

private theorem card_nonLayer1 (r : ℕ) (hl1 : 1 < 2 ^ (r - 2) * r + 1) :
    Fintype.card (NonLayer1 r hl1) + 2 ^ r = Fintype.card (XorDagVertex r) := by
  classical
  let layer1 : Finset (XorDagVertex r) := Finset.univ.image (XorDagVertex.grid ⟨1, hl1⟩)
  have hcard1 : layer1.card = 2 ^ r := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (XorDagVertex.grid.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ v : XorDagVertex r, (∀ x : GridCol r, v ≠ .grid ⟨1, hl1⟩ x) ↔ v ∉ layer1 :=
    fun v => by simp [layer1, eq_comm]
  have heq : Fintype.card (NonLayer1 r hl1) = Fintype.card {v : XorDagVertex r // v ∉ layer1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight hmem)
  rw [heq, Fintype.card_subtype_compl, Fintype.card_coe, hcard1]
  have hle : 2 ^ r ≤ Fintype.card (XorDagVertex r) := hcard1 ▸ Finset.card_le_univ layer1
  omega

private def flipBit {q : ℕ} (s : Fin (2 ^ q)) (j : Fin q) : Fin (2 ^ q) :=
  ⟨s.val ^^^ 2 ^ j.val, Nat.xor_lt_two_pow s.isLt (Nat.pow_lt_pow_right one_lt_two j.isLt)⟩

private theorem flipBit_self {q : ℕ} (s : Fin (2 ^ q)) (j : Fin q) :
    flipBit (flipBit s j) j = s :=
  Fin.ext (by simp only [flipBit, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])

private theorem flipBit_testBit_self {q : ℕ} (s : Fin (2 ^ q)) (j : Fin q) :
    (flipBit s j).val.testBit j.val = !(s.val.testBit j.val) := by
  simp only [flipBit, Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true]

open scoped Classical in
private noncomputable def GoodCoords (hl1 : 1 < 2 ^ (r - 2) * r + 1) (D : StoneDAG r)
    (π : StoneEmb r) (P : XorPath r) (ρ : StoneColor r) : Finset (GridCol r) :=
  let R := queriedRedVerts π (stoneTrace D π P ρ).2
  let R1 := Finset.univ.filter fun w : GridCol r => .grid ⟨1, hl1⟩ w ∈ R
  let BadR := Finset.univ.filter fun w : GridCol r =>
    ¬ ∃ (jStar : Fin (28 * 2 ^ (r - 7))) (y : GridCol r), RerouteAvoids P R ⟨jStar, w, y⟩
  ((touchedLayer1 (stoneTrace D π P ρ).2) \ R1) \ BadR

private theorem card_goodCoords_ge (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    (D : StoneDAG r) (π : StoneEmb r) (P : XorPath r) (ρ : StoneColor r)
    (htb : (touchedLayer1 (stoneTrace D π P ρ).2).card = 32 * 2 ^ (r - 7)) :
    28 * 2 ^ (r - 7) ≤ (GoodCoords hl1 D π P ρ).card := by
  classical
  let R := queriedRedVerts π (stoneTrace D π P ρ).2
  have hcards := tracePrefix_stop_card_le D π (stoneAssign π P ρ)
  change (touchedLayer1 (stoneTrace D π P ρ).2).card ≤ 32 * 2 ^ (r - 7) ∧
    R.card ≤ 2 * 2 ^ (r - 7) at hcards
  let R1 := Finset.univ.filter fun w : GridCol r => .grid ⟨1, hl1⟩ w ∈ R
  have hR1_le : R1.card ≤ R.card :=
    Finset.card_le_card_of_injOn (XorDagVertex.grid ⟨1, hl1⟩)
      (fun _ hw => (Finset.mem_filter.1 hw).2) (fun _ _ _ _ h => (XorDagVertex.grid.inj h).2)
  obtain ⟨jStar, hj2, hclean, hbad⟩ := exists_clean_block_and_badPairs hr10 P R hcards.2
  let badPairs := Finset.univ.filter fun p : GridCol r × GridCol r =>
    ∃ u ∈ R, blockOfVertex r u ≤ jStar.val ∧ isOnPath (reroutePath P jStar.val p.2 p.1) u = true
  let BadR := Finset.univ.filter fun w : GridCol r =>
    ¬ ∃ (jS : Fin (28 * 2 ^ (r - 7))) (y : GridCol r), RerouteAvoids P R ⟨jS, w, y⟩
  have hBadR_le : BadR.card ≤ R.card := by
    have hprod : BadR ×ˢ (Finset.univ : Finset (GridCol r)) ⊆ badPairs := fun ⟨w, y⟩ hwy => by
      simp only [Finset.mem_product, Finset.mem_univ, and_true, BadR, Finset.mem_filter,
        true_and, RerouteAvoids, not_exists, not_and] at hwy
      have hnot := hwy jStar y hj2 hclean
      push Not at hnot
      obtain ⟨u, huR, hule, htrue⟩ := hnot
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u, huR, hule,
        Bool.eq_true_of_not_eq_false htrue⟩
    have h1 := (Finset.card_le_card hprod).trans hbad
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos r)
  change 28 * 2 ^ (r - 7) ≤ ((touchedLayer1 (stoneTrace D π P ρ).2 \ R1) \ BadR).card
  finset_card

open scoped Classical in
private noncomputable def flipLayer1Coords (hl1 : 1 < 2 ^ (r - 2) * r + 1) (D : StoneDAG r)
    (u : Fin D.size) (π : StoneEmb r) (I : Finset (GridCol r)) : GridCol r → StoneId r := fun w =>
  if w ∈ I then flipBit (π (.grid ⟨1, hl1⟩ w)) (unusedBit D u (.grid ⟨1, hl1⟩ w))
  else π (.grid ⟨1, hl1⟩ w)

private theorem case1_flipMap_inj_of_ne (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : StoneDAG r} (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) (u : Fin D.size)
    (P : XorPath r) (ρ : StoneColor r) {π₁ π₂ : StoneEmb r} {I₁ I₂ : Finset (GridCol r)}
    (hnone₁ : firstJumpTrace D π₁ P ρ D.start [] = none) (hu₁ : (stoneTrace D π₁ P ρ).1 = u)
    (hu₂ : (stoneTrace D π₂ P ρ).1 = u) (w₁ : GridCol r) (hw₁_1 : w₁ ∈ I₁) (hw₁_not2 : w₁ ∉ I₂)
    (hw₁_good : w₁ ∈ GoodCoords hl1 D π₁ P ρ)
    (heq : flipLayer1Coords hl1 D u π₁ I₁ = flipLayer1Coords hl1 D u π₂ I₂) : False := by
  classical
  simp only [GoodCoords, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    not_not] at hw₁_good
  obtain ⟨⟨hw₁_touch, _⟩, jStar, y, hj2, hclean, havoid⟩ := hw₁_good
  let P' := reroutePath P jStar.val y w₁
  obtain ⟨suff₁, hres₁, hp₁, _, _⟩ :=
    tracePrefix_spec D (stopPred D π₁) (stoneAssign π₁ P ρ) D.start []
  obtain ⟨suff₂, hres₂, hp₂, heval₂, _⟩ :=
    tracePrefix_spec D (stopPred D π₂) (stoneAssign π₂ P ρ) D.start []
  let σ₁ := stoneAssign π₁ P' ρ
  let σ₂ := fun var => if isLiveVar D u var then σ₁ var else stoneAssign π₂ P ρ var
  have hev₁ : D.eval σ₁ = D.evalFrom u σ₁ :=
    hu₁ ▸ eval_eq_evalFrom_of_agree_trace D (stopPred D π₁)
      (reroutePath_agree_on_trace hr10 hnone₁ (w := ⟨jStar, w₁, y⟩) hclean havoid)
  have hev₂ : D.eval σ₂ = D.evalFrom u σ₂ := by
    rw [DecisionDAG.eval, heval₂ σ₂ fun var hvar => by
      have hnot := hu₂ ▸ PrefixPath.not_isLiveVar hro hp₂ hvar
      simp [σ₂, hnot], hu₂]
  have hev_eq : D.eval σ₁ = D.eval σ₂ :=
    hev₁.trans ((evalFrom_eq_of_eq_on_live D fun var hlive => by simp [σ₂, hlive]).trans hev₂.symm)
  obtain ⟨hc_mem, hc_f₁⟩ := hfind σ₁
  obtain ⟨_, hc_f₂⟩ := hfind σ₂
  rw [← hev_eq] at hc_f₂
  obtain ⟨hl1', _, hneq_c⟩ := stoneAssign_falsifies_layer1 (by omega) π₁ P' ρ hc_mem hc_f₁
  have hB := two_pow_sub_two_eq hr10
  have hjlt := jStar.isLt
  have hpg1 : pathGrid P' 1 = w₁ := pathGrid_reroutePath_one (by omega) P hj2 (by omega) y w₁
  let vStar : XorDagVertex r := .grid ⟨1, hl1⟩ w₁
  rw [show XorDagVertex.grid ⟨1, hl1'⟩ (pathGrid P' 1) = vStar by simp [vStar, hpg1]] at hneq_c
  let j₁ := unusedBit D u vStar
  obtain ⟨_, j₀, hj₀_mem⟩ := (mem_touchedLayer1_iff _ w₁).1 hw₁_touch
  have hj₁_dead : ¬ isLiveVar D u (.inl (vStar, j₁)) :=
    unusedBit_not_live hro (hu₁ ▸ hp₁)
      (by rwa [hres₁, List.append_nil, List.mem_reverse] at hj₀_mem)
  have hlit_f : (π₂ vStar).val.testBit j₁.val = !(!(π₁ vStar).val.testBit j₁.val) := by
    simpa [σ₂, hj₁_dead] using
      (Clause.eval_eq_false_iff _ _).1 hc_f₂ _ (hneq_c _ (List.mem_ofFn.2 ⟨j₁, rfl⟩))
  have hflip := congrFun heq w₁
  simp only [flipLayer1Coords, hw₁_1, hw₁_not2, ↓reduceIte] at hflip
  have hbit_flip := congrArg (fun s : StoneId r => s.val.testBit j₁.val) hflip
  rw [flipBit_testBit_self, hlit_f] at hbit_flip
  revert hbit_flip
  cases (π₁ vStar).val.testBit j₁.val <;> decide

open scoped Classical in
private noncomputable def case1FiberSet (hl1 : 1 < 2 ^ (r - 2) * r + 1) (D : StoneDAG r)
    (u : Fin D.size) (π₀ : NonLayer1 r hl1 ↪ StoneId r) (P : XorPath r) (ρ : StoneColor r) :
    Finset (StoneEmb r) :=
  Finset.univ.filter fun π : StoneEmb r =>
    nonLayer1Embed hl1 π = π₀ ∧ firstJumpTrace D π P ρ D.start [] = none ∧
    (stoneTrace D π P ρ).1 = u ∧ (touchedLayer1 (stoneTrace D π P ρ).2).card = 32 * 2 ^ (r - 7)

private theorem case1_fiber_card_le (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : StoneDAG r} (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) (u : Fin D.size)
    (π₀ : NonLayer1 r hl1 ↪ StoneId r) (P : XorPath r) (ρ : StoneColor r) :
    (case1FiberSet hl1 D u π₀ P ρ).card * 2 ^ (4 * 2 ^ (r - 7)) ≤ (2 ^ stoneBits r) ^ (2 ^ r) := by
  classical
  let fiber := case1FiberSet hl1 D u π₀ P ρ
  let t := 2 ^ (r - 7)
  let pairs := fiber.sigma fun π => (GoodCoords hl1 D π P ρ).powersetCard t
  let flipMap : (Σ _ : StoneEmb r, Finset (GridCol r)) → GridCol r → StoneId r :=
    fun p => flipLayer1Coords hl1 D u p.1 p.2
  have hinj : Set.InjOn flipMap (pairs : Set _) := by
    rintro ⟨π₁, I₁⟩ h₁ ⟨π₂, I₂⟩ h₂ heq
    simp only [Finset.mem_coe, pairs, Finset.mem_sigma, fiber, case1FiberSet, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_powersetCard] at h₁ h₂
    rcases h₁ with ⟨⟨hπ₁, hnone₁, hu₁, _⟩, hI₁_sub, hI₁_card⟩
    rcases h₂ with ⟨⟨hπ₂, _, hu₂, _⟩, _, hI₂_card⟩
    by_cases hI : I₁ = I₂
    · subst hI
      refine Sigma.ext (DFunLike.ext _ _ fun v => ?_) HEq.rfl
      by_cases hv : ∃ w, v = .grid ⟨1, hl1⟩ w
      · obtain ⟨w, rfl⟩ := hv
        have hw := congrFun heq w
        simp only [flipMap, flipLayer1Coords] at hw
        by_cases hwI : w ∈ I₁
        · simp only [hwI, ↓reduceIte] at hw
          have hw' := congrArg (fun s => flipBit s (unusedBit D u (.grid ⟨1, hl1⟩ w))) hw
          rwa [flipBit_self, flipBit_self] at hw'
        · simpa only [hwI, ↓reduceIte] using hw
      · exact congrFun (congrArg DFunLike.coe (hπ₁.trans hπ₂.symm)) ⟨v, fun w h => hv ⟨w, h⟩⟩
    · have hne_sdiff : (I₁ \ I₂).Nonempty := by_contra fun hemp => by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hI (Finset.eq_of_subset_of_card_le hemp (by omega))
      obtain ⟨w₁, hw₁⟩ := hne_sdiff
      rw [Finset.mem_sdiff] at hw₁
      exact (case1_flipMap_inj_of_ne hr10 hl1 hro hfind u P ρ hnone₁ hu₁ hu₂
        w₁ hw₁.1 hw₁.2 (hI₁_sub hw₁.1) heq).elim
  have hchoose : 2 ^ (4 * t) ≤ (28 * t).choose t :=
    calc 2 ^ (4 * t) = (2 ^ 4) ^ t := by rw [pow_mul]
      _ ≤ 28 ^ t := Nat.pow_le_pow_left (by norm_num) t
      _ ≤ (28 * t).choose t := by
          simpa using _root_.Nat.pow_mul_choose_le_choose_mul (by omega : 1 ≤ 28) t t
  calc fiber.card * 2 ^ (4 * t)
      ≤ ∑ π ∈ fiber, ((GoodCoords hl1 D π P ρ).powersetCard t).card :=
        Finset.card_nsmul_le_sum _ _ _ fun π hπ => by
          obtain ⟨_, _, _, htb⟩ := (Finset.mem_filter.1 hπ).2
          rw [Finset.card_powersetCard]
          exact hchoose.trans (Nat.choose_le_choose t (card_goodCoords_ge hr10 hl1 D π P ρ htb))
    _ = pairs.card := (Finset.card_sigma _ _).symm
    _ ≤ (2 ^ stoneBits r) ^ (2 ^ r) := by
        simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
          Finset.card_le_card_of_injOn flipMap (fun p _ => Finset.mem_univ (flipMap p)) hinj

/-! ### 5. Sample space and the four bad-event bounds -/

@[ext] private structure SampleTriple (E P C : Type) where
  emb : E
  path : P
  color : C

private abbrev StoneSample (r : ℕ) : Type :=
  SampleTriple (StoneEmb r) (XorPath r) (StoneColor r)

private def stoneSampleEquiv (r : ℕ) : StoneSample r ≃ StoneEmb r × XorPath r × StoneColor r where
  toFun ω := (ω.emb, ω.path, ω.color)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

private noncomputable instance (r : ℕ) : Fintype (StoneSample r) :=
  Fintype.ofEquiv _ (stoneSampleEquiv r).symm

private theorem card_stoneSample (r : ℕ) :
    Fintype.card (StoneSample r) =
      Fintype.card (StoneEmb r) * Fintype.card (XorPath r) * 2 ^ (2 ^ stoneBits r) := by
  rw [Fintype.card_congr (stoneSampleEquiv r)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_assoc]

private theorem card_sample_le_of_slices {α β : Type*} [Fintype α] (S : Finset (StoneSample r))
    (e : StoneSample r → α × β) (he : Function.Injective e) (sl : α → Finset β)
    (hmem : ∀ ω ∈ S, (e ω).2 ∈ sl (e ω).1) {k M c : ℕ} (hk : ∀ a, (sl a).card * k ≤ M)
    (hcard : Fintype.card α * M = c * Fintype.card (StoneSample r)) :
    S.card * k ≤ c * Fintype.card (StoneSample r) :=
  (card_le_card_prod_of_slices S e he sl hmem k M hk).trans_eq hcard

private theorem card_bound_of_trace_node {D : StoneDAG r} {c M : ℕ} (S : Finset (StoneSample r))
    (hD_le : D.size ≤ 2 ^ (2 ^ (r - 7)))
    (hslice : ∀ u : Fin D.size,
      (S.filter fun ω => (stoneTrace D ω.emb ω.path ω.color).1 = u).card *
        2 ^ ((c + 1) * 2 ^ (r - 7)) ≤ M) :
    S.card * 2 ^ (c * 2 ^ (r - 7)) ≤ M := by
  classical
  exact card_bound_of_node_slices (c := c) (t := 2 ^ (r - 7))
    (slice := fun u => S.filter fun ω => (stoneTrace D ω.emb ω.path ω.color).1 = u)
    (fun ω hω => Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, Finset.mem_filter.2 ⟨hω, rfl⟩⟩)
    hslice hD_le

open scoped Classical in
private noncomputable def omegaJump (D : StoneDAG r) : Finset (StoneSample r) :=
  Finset.univ.filter fun ω => (firstJumpTrace D ω.emb ω.path ω.color D.start []).isSome = true

open scoped Classical in
private noncomputable def omegaDead (D : StoneDAG r) : Finset (StoneSample r) :=
  Finset.univ.filter fun ω =>
    firstJumpTrace D ω.emb ω.path ω.color D.start [] = none ∧
    2 * Fintype.card (XorDagVertex r) ≤ (DeadRed D (stoneTrace D ω.emb ω.path ω.color).1).card

open scoped Classical in
private noncomputable def omegaCase2 (D : StoneDAG r) : Finset (StoneSample r) :=
  Finset.univ.filter fun ω =>
    firstJumpTrace D ω.emb ω.path ω.color D.start [] = none ∧
    (DeadRed D (stoneTrace D ω.emb ω.path ω.color).1).card < 2 * Fintype.card (XorDagVertex r) ∧
    (queriedRedVerts ω.emb (stoneTrace D ω.emb ω.path ω.color).2).card = 2 * 2 ^ (r - 7)

open scoped Classical in
private noncomputable def omegaCase1 (D : StoneDAG r) : Finset (StoneSample r) :=
  Finset.univ.filter fun ω =>
    firstJumpTrace D ω.emb ω.path ω.color D.start [] = none ∧
    (touchedLayer1 (stoneTrace D ω.emb ω.path ω.color).2).card = 32 * 2 ^ (r - 7)

private theorem card_sample_le_of_emb_slices {k c : ℕ} (S : Finset (StoneSample r))
    (sl : XorPath r × StoneColor r → Finset (StoneEmb r))
    (hmem : ∀ ω ∈ S, ω.emb ∈ sl (ω.path, ω.color))
    (hk : ∀ p, (sl p).card * k ≤ c * Fintype.card (StoneEmb r)) :
    S.card * k ≤ c * Fintype.card (StoneSample r) :=
  card_sample_le_of_slices S (fun ω => ((ω.path, ω.color), ω.emb)) (by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    cases h
    rfl) sl hmem hk (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        card_stoneSample]
      ring)

private theorem deadRed_card_bound (hr10 : 10 ≤ r) {D : StoneDAG r}
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r)))
    (hD_le : D.size ≤ 2 ^ (2 ^ (r - 7))) :
    (omegaDead D).card * 2 ^ (7 * 2 ^ (r - 7)) ≤ Fintype.card (StoneSample r) := by
  classical
  refine card_bound_of_trace_node (c := 7) (omegaDead D) hD_le fun u => ?_
  by_cases hdead : 2 * Fintype.card (XorDagVertex r) ≤ (DeadRed D u).card
  · simpa only [one_mul] using card_sample_le_of_slices (c := 1) _
      (fun ω => ((ω.emb, ω.path), ω.color)) (by
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
        cases h
        rfl) (fun p => deadRhoSet D u p.1 p.2)
      (fun ω hω => by
        simp only [omegaDead, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        exact (mem_deadRhoSet D u ω.emb ω.path ω.color).2 ⟨hω.1.1, hω.2⟩)
      (fun p => deadRed_parity_killer hr10 hfind u hdead p.1 p.2)
      (by rw [Fintype.card_prod, card_stoneSample, one_mul])
  · rw [show ((omegaDead D).filter fun ω => (stoneTrace D ω.emb ω.path ω.color).1 = u) = ∅ from
      Finset.filter_eq_empty_iff.2 fun ω hω hu => hdead (hu ▸ (Finset.mem_filter.1 hω).2.2)]
    simp

private theorem case2_emb_bound (hr10 : 10 ≤ r) {D : StoneDAG r} {u : Fin D.size}
    (hdead : (DeadRed D u).card < 2 * Fintype.card (XorDagVertex r)) :
    (embHittingSet (α := XorDagVertex r) (DeadRed D u) (2 * 2 ^ (r - 7))).card *
        2 ^ (6 * 2 ^ (r - 7)) ≤ Fintype.card (StoneEmb r) := by
  let N := Fintype.card (XorDagVertex r)
  let m := 2 ^ stoneBits r
  let k := 2 * 2 ^ (r - 7)
  have hk_N : k ≤ N := (by nat_log : k ≤ 2 ^ (2 * r)).trans (card_xorDagVertex_ge r hr10)
  have h32 : 32 * N ^ 2 ≤ m := (numeric_r10_bounds r hr10).1
  have hN_lt_m : N < m := card_xorDagVertex_lt_two_pow_stoneBits r hr10
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have hpow_base : 2 ^ 3 * (N * (DeadRed D u).card) ≤ m - N := by
    have : N * (DeadRed D u).card ≤ N * (2 * N) := Nat.mul_le_mul_left _ hdead.le
    exact Nat.le_sub_of_add_le (by nlinarith)
  have hhit := card_emb_hitting_ge_le (α := XorDagVertex r) (DeadRed D u) k hk_N
  rw [Fintype.card_fin] at hhit
  have hpow6 : 2 ^ (6 * 2 ^ (r - 7)) = (2 ^ 3) ^ k := by
    rw [← pow_mul]
    congr 1
    dsimp only [k]
    ring
  have hfin : (embHittingSet (α := XorDagVertex r) (DeadRed D u) k).card *
      2 ^ (6 * 2 ^ (r - 7)) * (m - N) ^ k ≤ Fintype.card (StoneEmb r) * (m - N) ^ k :=
    calc _ = (embHittingSet (α := XorDagVertex r) (DeadRed D u) k).card * (m - N) ^ k *
              (2 ^ 3) ^ k := by rw [hpow6, mul_right_comm]
      _ ≤ ((N * (DeadRed D u).card) ^ k * Fintype.card (StoneEmb r)) * (2 ^ 3) ^ k :=
            Nat.mul_le_mul_right _ hhit
      _ = Fintype.card (StoneEmb r) * (2 ^ 3 * (N * (DeadRed D u).card)) ^ k := by ring
      _ ≤ Fintype.card (StoneEmb r) * (m - N) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_base k)
  exact Nat.le_of_mul_le_mul_right hfin (Nat.pow_pos (Nat.sub_pos_of_lt hN_lt_m))

private theorem case2_card_bound (hr10 : 10 ≤ r) {D : StoneDAG r} (hro : D.IsReadOnce)
    (hD_le : D.size ≤ 2 ^ (2 ^ (r - 7))) :
    (omegaCase2 D).card * 2 ^ (5 * 2 ^ (r - 7)) ≤ Fintype.card (StoneSample r) := by
  classical
  refine card_bound_of_trace_node (c := 5) (omegaCase2 D) hD_le fun u => ?_
  by_cases hdead : (DeadRed D u).card < 2 * Fintype.card (XorDagVertex r)
  · simpa only [one_mul] using card_sample_le_of_emb_slices (c := 1) _
      (fun _ => embHittingSet (α := XorDagVertex r) (DeadRed D u) (2 * 2 ^ (r - 7)))
      (fun ω hω => by
        simp only [omegaCase2, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        obtain ⟨⟨_, _, hrv⟩, hu⟩ := hω
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hrv ▸ Finset.card_le_card fun v hv => ?_⟩
        simp only [mem_queriedRedVerts_iff, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        obtain ⟨suff, hres, hp, _, _⟩ :=
          tracePrefix_spec D (stopPred D ω.emb) (stoneAssign ω.emb ω.path ω.color) D.start []
        exact (mem_deadRed_iff D u (ω.emb v)).2 (PrefixPath.not_isLiveVar hro (hu ▸ hp)
          (by rwa [hres, List.append_nil, List.mem_reverse] at hv)))
      fun _ => by simpa only [one_mul] using case2_emb_bound hr10 hdead
  · rw [show ((omegaCase2 D).filter fun ω => (stoneTrace D ω.emb ω.path ω.color).1 = u) = ∅ from
      Finset.filter_eq_empty_iff.2 fun ω hω hu => hdead (hu ▸ (Finset.mem_filter.1 hω).2.2.1)]
    simp

open scoped Classical in
private theorem case1_mid_card_le (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : StoneDAG r} (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) (u : Fin D.size)
    (P : XorPath r) (ρ : StoneColor r) :
    (Finset.univ.filter fun π : StoneEmb r =>
      firstJumpTrace D π P ρ D.start [] = none ∧ (stoneTrace D π P ρ).1 = u ∧
      (touchedLayer1 (stoneTrace D π P ρ).2).card = 32 * 2 ^ (r - 7)).card *
        2 ^ (4 * 2 ^ (r - 7)) ≤ 2 * Fintype.card (StoneEmb r) := by
  classical
  let N := Fintype.card (XorDagVertex r)
  let m := 2 ^ stoneBits r
  have hsum_fib := card_le_card_prod_of_slices
    (Finset.univ.filter fun π : StoneEmb r =>
      firstJumpTrace D π P ρ D.start [] = none ∧ (stoneTrace D π P ρ).1 = u ∧
      (touchedLayer1 (stoneTrace D π P ρ).2).card = 32 * 2 ^ (r - 7))
    (fun π => (nonLayer1Embed hl1 π, π)) (fun _ _ h => (Prod.mk.inj h).2)
    (fun π₀ => case1FiberSet hl1 D u π₀ P ρ)
    (fun π hπ => by
      simp only [case1FiberSet, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact hπ)
    (2 ^ (4 * 2 ^ (r - 7))) (m ^ (2 ^ r)) fun π₀ =>
      case1_fiber_card_le hr10 hl1 hro hfind u π₀ P ρ
  have hcnl := card_nonLayer1 r hl1
  have hNm : N ≤ m := (card_xorDagVertex_lt_two_pow_stoneBits r hr10).le
  have hdesc_w : (m - N) ^ (2 ^ r) ≤
      (m - Fintype.card (NonLayer1 r hl1)).descFactorial (2 ^ r) :=
    (Nat.pow_le_pow_left (by omega) (2 ^ r)).trans
      (Nat.pow_sub_le_descFactorial (m - Fintype.card (NonLayer1 r hl1)) (2 ^ r))
  calc _ ≤ Fintype.card (NonLayer1 r hl1 ↪ StoneId r) * m ^ (2 ^ r) := hsum_fib
    _ ≤ m.descFactorial (Fintype.card (NonLayer1 r hl1)) * (2 * (m - N) ^ (2 ^ r)) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (numeric_r10_bounds r hr10).2.1
    _ ≤ 2 * (m.descFactorial (Fintype.card (NonLayer1 r hl1)) *
          (m - Fintype.card (NonLayer1 r hl1)).descFactorial (2 ^ r)) := by
        have hmul := Nat.mul_le_mul_left (m.descFactorial (Fintype.card (NonLayer1 r hl1))) hdesc_w
        linarith only [hmul]
    _ = 2 * Fintype.card (StoneEmb r) := by
        rw [← descFactorial_add_right, hcnl, Fintype.card_embedding_eq, Fintype.card_fin]

private theorem case1_card_bound (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : StoneDAG r} (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r)))
    (hD_le : D.size ≤ 2 ^ (2 ^ (r - 7))) :
    (omegaCase1 D).card * 2 ^ (3 * 2 ^ (r - 7)) ≤ 2 * Fintype.card (StoneSample r) := by
  classical
  refine card_bound_of_trace_node (c := 3) (omegaCase1 D) hD_le fun u =>
    card_sample_le_of_emb_slices (c := 2) _
      (fun p => Finset.univ.filter fun π : StoneEmb r =>
        firstJumpTrace D π p.1 p.2 D.start [] = none ∧ (stoneTrace D π p.1 p.2).1 = u ∧
        (touchedLayer1 (stoneTrace D π p.1 p.2).2).card = 32 * 2 ^ (r - 7))
      (fun ω hω => by
        simp only [omegaCase1, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact ⟨hω.1.1, hω.2, hω.1.2⟩)
      fun p => case1_mid_card_le hr10 hl1 hro hfind u p.1 p.2

private theorem jump_card_bound (hr10 : 10 ≤ r) {D : StoneDAG r} (hro : D.IsReadOnce) :
    (omegaJump D).card * 63 ≤ Fintype.card (StoneSample r) := by
  classical
  simpa only [one_mul] using card_sample_le_of_slices (c := 1) (omegaJump D)
    (fun ω => ((ω.emb, ω.color), ω.path)) (by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
      cases h
      rfl)
    (fun p => Finset.univ.filter fun P : XorPath r =>
      (firstJumpTrace D p.1 P p.2 D.start []).isSome)
    (fun ω hω => by simpa only [omegaJump, Finset.mem_filter, Finset.mem_univ, true_and] using hω)
    (fun p => jumpHit_card_le hr10 hro p.1 p.2)
    (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        card_stoneSample]
      ring)

/-! ### 6. Main decision-DAG exponential lower bound -/

/-- Internal proof of the `2 ^ (2 ^ (r - 7))` read-once decision-DAG lower bound on
`binaryStoneCNF` over `XorDagVertex r`. -/
theorem two_pow_le_size_decisionDAG_binaryStoneCNF_aux (hr10 : 10 ≤ r) {D : StoneDAG r}
    (hro : D.IsReadOnce) (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) :
    2 ^ (2 ^ (r - 7)) ≤ D.size := by
  classical
  have hl1 : 1 < 2 ^ (r - 2) * r + 1 := layer1_lt (by omega)
  by_contra hlt
  have hD_le : D.size ≤ 2 ^ (2 ^ (r - 7)) := by omega
  let t := 2 ^ (r - 7)
  let N := Fintype.card (XorDagVertex r)
  have hcover : (Finset.univ : Finset (StoneSample r)) ⊆
      omegaJump D ∪ omegaDead D ∪ omegaCase2 D ∪ omegaCase1 D := fun ω _ => by
    by_cases hj : (firstJumpTrace D ω.emb ω.path ω.color D.start []).isSome = true
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (by simp [omegaJump, hj])))
    · have hnone := Option.not_isSome_iff_eq_none.1 hj
      rcases (stopPred_eq_true_iff D ω.emb _ _).1 (no_leaf_of_not_jump hr10 hfind hnone)
        with htb | hrv
      · exact Finset.mem_union_right _ (by simp [omegaCase1, hnone, htb])
      · by_cases hd : 2 * N ≤ (DeadRed D (stoneTrace D ω.emb ω.path ω.color).1).card
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp [omegaDead, hnone, hd, N])))
        · have hlt_d : (DeadRed D (stoneTrace D ω.emb ω.path ω.color).1).card <
              2 * Fintype.card (XorDagVertex r) := Nat.lt_of_not_le hd
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp [omegaCase2, hnone, hlt_d, hrv]))
  have ht8 : 8 ≤ t := Nat.pow_le_pow_right two_pos (by omega : 3 ≤ r - 7)
  have htot : Fintype.card (StoneSample r) ≤
      (omegaJump D).card + (omegaDead D).card + (omegaCase2 D).card + (omegaCase1 D).card := by
    rw [← Finset.card_univ]
    finset_card
  have hΩ_pos : 0 < Fintype.card (StoneSample r) := by
    rw [card_stoneSample, Fintype.card_embedding_eq, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.choose_pos (card_xorDagVertex_lt_two_pow_stoneBits r hr10).le))
      (Fintype.card_pos_iff.2 ⟨⟨⟨0, Nat.two_pow_pos r⟩, fun _ => false⟩⟩)) (Nat.two_pow_pos _)
  have h126 : (omegaCase1 D).card * 126 ≤ 2 * Fintype.card (StoneSample r) :=
    (Nat.mul_le_mul_left _ (by nat_log : 126 ≤ 2 ^ (3 * t))).trans
      (case1_card_bound hr10 hl1 hro hfind hD_le)
  have hdead := (Nat.mul_le_mul_left _ (by nat_log : 63 ≤ 2 ^ (7 * t))).trans
    (deadRed_card_bound hr10 hfind hD_le)
  have hcase2 := (Nat.mul_le_mul_left _ (by nat_log : 63 ≤ 2 ^ (5 * t))).trans
    (case2_card_bound hr10 hro hD_le)
  have hjump := jump_card_bound hr10 hro
  omega

end LowerBound

end Cslib.Logic.PL.Regular.Internal
