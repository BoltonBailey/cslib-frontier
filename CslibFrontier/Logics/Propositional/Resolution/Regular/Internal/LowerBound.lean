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
  let sliceU (u : XorDagVertex r) := Finset.univ.filter fun p : GridCol r × GridCol r =>
    blockOfVertex r u ≤ jStar ∧ isOnPath (reroutePath P jStar p.2 p.1) u = true
  refine (Finset.card_le_card (t := R.biUnion sliceU) fun p hp =>
    (Finset.mem_filter.1 hp).2.elim fun u ⟨huR, hule, hon⟩ =>
      Finset.mem_biUnion.2 ⟨u, huR, Finset.mem_filter.2 ⟨Finset.mem_univ _, hule, hon⟩⟩).trans <|
    Finset.card_biUnion_le.trans <| (Finset.sum_le_card_nsmul _ _ (2 ^ r) fun u huR => ?_).trans_eq
      (smul_eq_mul ..)
  by_cases hule : blockOfVertex r u ≤ jStar
  · rcases u with ⟨l, x_u⟩ | ⟨d, i⟩
    · have hl_lt := Nat.lt_mul_of_div_lt
        (blockOfVertex_grid r l x_u ▸ lt_of_le_of_ne hule (hclean _ huR)) hr
      rcases Nat.eq_zero_or_pos l.val with hl0 | hl1
      · simp [sliceU, isOnPath_grid, hl0]
      · let e : GridCol r × GridCol r ≃ GridCol r × GridCol r :=
          if l.val ≤ r then mixPairEquiv r l.val else Equiv.prodComm _ _
        have hfst (p : GridCol r × GridCol r) :
            pathGrid (reroutePath P jStar p.2 p.1) l.val = (e p).1 := by
          dsimp only [e]
          split_ifs with hlr
          · exact (pathGrid_reroutePath_low hr P hj2 hjB _ _ hl1 hlr).trans
              (mixPairEquiv_fst ..).symm
          · exact pathGrid_reroutePath_col hr P hjB _ _ (by omega) hl_lt.le
        refine (Finset.card_le_card_of_injOn (fun p => (e p).2) (fun _ _ => Finset.mem_univ _)
          fun p₁ h1 p₂ h2 heq => e.injective (Prod.ext ?_ heq)).trans (by simp)
        simp only [Finset.mem_coe, sliceU, Finset.mem_filter, isOnPath_grid,
          decide_eq_true_eq, hfst] at h1 h2
        exact h1.2.2.2.symm.trans h2.2.2.2
    · exact absurd (blockOfVertex_tree r d i ▸ hule) (by omega)
  · simp [sliceU, hule]

private theorem reroutePath_agree_on_trace (hr10 : 10 ≤ r) {D : StoneDAG r} {π : StoneEmb r}
    {P : XorPath r} {ρ : StoneColor r} (hnone : firstJumpTrace D π P ρ D.start [] = none)
    {w : RerouteWitness r} (hclean : ∀ u ∈ queriedRedVerts π (stoneTrace D π P ρ).2,
      blockOfVertex r u ≠ w.jStar.val)
    (havoid : ∀ u ∈ queriedRedVerts π (stoneTrace D π P ρ).2,
      blockOfVertex r u ≤ w.jStar.val →
      isOnPath (reroutePath P w.jStar.val w.y w.v_x) u = false) :
    ∀ var ∈ (stoneTrace D π P ρ).2,
      stoneAssign π (reroutePath P w.jStar.val w.y w.v_x) ρ var = stoneAssign π P ρ var :=
  fun var hvar => by
  cases hsv : redVertOfVar π var with
  | none => exact stoneAssign_eq_of_redVertOfVar_none π _ P ρ hsv
  | some u =>
    obtain rfl := (redVertOfVar_eq_some_iff π).1 hsv
    have huR : u ∈ queriedRedVerts π (stoneTrace D π P ρ).2 :=
      (mem_queriedRedVerts_iff π _ u).2 hvar
    simp only [stoneAssign_inr_image]
    rcases lt_or_gt_of_ne (hclean u huR) with hlt | hgt
    · rw [havoid u huR hlt.le,
        not_isOnPath_of_firstJumpTrace_none hr10 hnone u huR (hlt.trans w.jStar.isLt).le]
    · rw [isOnPath_reroutePath_gt hgt]

private theorem jStar_lt_blocks (hr10 : 10 ≤ r) (j : Fin (28 * 2 ^ (r - 7))) :
    j.val < 2 ^ (r - 2) :=
  j.isLt.trans_le (two_pow_sub_two_eq hr10 ▸ Nat.mul_le_mul_right _ (by decide))

open scoped Classical in
private noncomputable def BadR (P : XorPath r) (R : Finset (XorDagVertex r)) : Finset (GridCol r) :=
  Finset.univ.filter fun w =>
    ¬ ∃ (jStar : Fin (28 * 2 ^ (r - 7))) (y : GridCol r), RerouteAvoids P R ⟨jStar, w, y⟩

open scoped Classical in
private theorem card_badR_le (hr10 : 10 ≤ r) (P : XorPath r) (R : Finset (XorDagVertex r))
    (hR : R.card ≤ 2 * 2 ^ (r - 7)) : (BadR P R).card ≤ R.card := by
  have ht8 : 8 ≤ 2 ^ (r - 7) := Nat.pow_le_pow_right two_pos (by omega : 3 ≤ r - 7)
  have hico := Nat.card_Ico 2 (28 * 2 ^ (r - 7))
  obtain ⟨j, hj_int, hj_not⟩ : ∃ j ∈ Finset.Ico 2 (28 * 2 ^ (r - 7)),
      j ∉ R.image (blockOfVertex r) := by finset_card
  simp only [Finset.mem_Ico] at hj_int
  have hclean : ∀ u ∈ R, blockOfVertex r u ≠ j :=
    fun u hu h => hj_not (Finset.mem_image.2 ⟨u, hu, h⟩)
  have hprod : BadR P R ×ˢ (Finset.univ : Finset (GridCol r)) ⊆ Finset.univ.filter fun p =>
      ∃ u ∈ R, blockOfVertex r u ≤ j ∧ isOnPath (reroutePath P j p.2 p.1) u = true :=
    fun ⟨w, y⟩ hwy => by
    simp only [Finset.mem_product, Finset.mem_univ, and_true, BadR, Finset.mem_filter, true_and,
      RerouteAvoids, not_exists, not_and, not_forall, Bool.not_eq_false] at hwy ⊢
    simpa only [exists_prop] using hwy ⟨j, hj_int.2⟩ y hj_int.1 hclean
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos r)
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_le_card hprod).trans
      (reroute_badPairs_card_le (by omega) P R hj_int.1 (jStar_lt_blocks hr10 ⟨j, hj_int.2⟩) hclean)

open scoped Classical in
private theorem reroute_exists_avoiding (hr10 : 10 ≤ r) {D : StoneDAG r} (π : StoneEmb r)
    (P : XorPath r) (ρ : StoneColor r) (forbid : Finset (GridCol r))
    (hforbid : forbid.card ≤ 32 * 2 ^ (r - 7) + 1) :
    ∃ w : RerouteWitness r, w.v_x ∉ forbid ∧
      RerouteAvoids P (queriedRedVerts π (stoneTrace D π P ρ).2) w := by
  have hR := (tracePrefix_stop_card_le D π (stoneAssign π P ρ)).2
  have hBad := card_badR_le hr10 P _ hR
  have hW := two_pow_r_eq hr10
  have h1 : 1 ≤ 2 ^ (r - 7) := Nat.one_le_two_pow
  have hu : (Finset.univ : Finset (GridCol r)).card = 2 ^ r := by simp
  obtain ⟨v_x, hvx_f, hvx_b⟩ : ∃ v_x ∈ Finset.univ \ forbid,
      v_x ∉ BadR P (queriedRedVerts π (stoneTrace D π P ρ).2) := by finset_card
  have ⟨jStar, y, hav⟩ : ∃ jStar y,
      RerouteAvoids P (queriedRedVerts π (stoneTrace D π P ρ).2) ⟨jStar, v_x, y⟩ := by
    simpa [BadR] using hvx_b
  exact ⟨⟨jStar, v_x, y⟩, (Finset.mem_sdiff.1 hvx_f).2, hav⟩

open scoped Classical in
private theorem no_leaf_of_not_jump (hr10 : 10 ≤ r) {D : StoneDAG r}
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) {π : StoneEmb r}
    {P : XorPath r} {ρ : StoneColor r} (hnone : firstJumpTrace D π P ρ D.start [] = none) :
    stopPred D π (stoneTrace D π P ρ).1 (stoneTrace D π P ρ).2 = true := by
  by_contra hnot
  obtain ⟨_, _, _, heval, hterm⟩ := tracePrefix_spec D (stopPred D π) (stoneAssign π P ρ) D.start []
  obtain ⟨c, hleaf⟩ := hterm.resolve_left hnot
  have hev : D.eval (stoneAssign π P ρ) = c := by
    simpa [DecisionDAG.eval, DecisionDAG.evalFrom, decisionDAGEval_leaf _ hleaf] using
      heval _ fun _ _ => rfl
  obtain ⟨_, hmem_red, _⟩ :=
    stoneAssign_falsifies_layer1 (by omega) π P ρ (hev ▸ (hfind _).1) (hev ▸ (hfind _).2)
  obtain ⟨w, hvx_forb, hj2, hclean, havoid⟩ := reroute_exists_avoiding hr10 (D := D) π P ρ
    (insert (pathGrid P 1) (touchedLayer1 (stoneTrace D π P ρ).2))
    ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (tracePrefix_stop_card_le D π (stoneAssign π P ρ)).1 1))
  have hev' : D.eval (stoneAssign π (reroutePath P w.jStar.val w.y w.v_x) ρ) = c := by
    simpa [DecisionDAG.evalFrom, decisionDAGEval_leaf _ hleaf] using
      eval_eq_evalFrom_of_agree_trace D (stopPred D π)
        (reroutePath_agree_on_trace hr10 hnone hclean havoid)
  have hlit := (Clause.eval_eq_false_iff _ _).1 (hev' ▸ (hfind _).2) _ hmem_red
  exact hvx_forb ((by simpa [isOnPath_grid,
    pathGrid_reroutePath_one (by omega) P hj2 (jStar_lt_blocks hr10 w.jStar) w.y w.v_x] using hlit :
      pathGrid P 1 = w.v_x) ▸ Finset.mem_insert_self _ _)

/-! ### 2. Numeric and combinatorial bounds -/

private theorem descFactorial_add_right (b c k : ℕ) :
    b.descFactorial (c + k) = b.descFactorial c * (b - c).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_add_eq]
    ring

private theorem pow_sub_le_mul_pow (m d w : ℕ) (hd : d ≤ m) (hw : 0 < w) :
    m ^ w - (m - d) ^ w ≤ w * d * m ^ (w - 1) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  clear hw
  refine Nat.sub_le_iff_le_add'.2 ?_
  induction w with
  | zero => simp; omega
  | succ w ih =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih ⊢
    have h1 : m ^ (w + 1 + 1) = (m - d) * m ^ (w + 1) + d * m ^ (w + 1) := by
      rw [pow_succ', ← add_mul, Nat.sub_add_cancel hd]
    have h2 := Nat.mul_le_mul_left (m - d) ih
    have h3 : (m - d) * ((w + 1) * d * m ^ w) ≤ (w + 1) * d * m ^ (w + 1) :=
      (Nat.mul_le_mul_right _ (Nat.sub_le m d)).trans_eq (by rw [mul_left_comm, ← pow_succ'])
    nlinarith [pow_succ' (m - d) (w + 1)]

private theorem two_pow_r_eq_four_mul (hr10 : 10 ≤ r) : 2 ^ (r - 2) * 4 = 2 ^ r := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, Nat.sub_add_cancel (by omega)]

private theorem card_xorDagVertex_ge (r : ℕ) (hr10 : 10 ≤ r) :
    2 ^ (2 * r) ≤ Fintype.card (XorDagVertex r) := by
  have h1 : 2 ^ r ≤ 2 ^ (r - 2) * r := two_pow_r_eq_four_mul hr10 ▸ Nat.mul_le_mul_left _ (by omega)
  rw [card_xorDagVertex, two_mul, pow_add]
  exact (Nat.mul_le_mul_right _ (h1.trans (Nat.le_add_right _ 1))).trans (Nat.le_add_right _ _)

/-- Upper bound `#XorDagVertex r + 2 ≤ 2 ^ (3 * r)` for `r ≥ 10`. -/
theorem card_xorDagVertex_le (r : ℕ) (hr10 : 10 ≤ r) :
    Fintype.card (XorDagVertex r) + 2 ≤ 2 ^ (3 * r) := by
  rw [card_xorDagVertex, add_mul, one_mul]
  have : 2 ^ (r - 2) * r * 2 ^ r ≤ 2 ^ (3 * r - 2) := by nat_log
  have : 2 ^ r + (2 ^ r - 1) + 2 ≤ 2 ^ (3 * r - 2) :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le _ _) _) _).trans (by nat_log)
  have : 2 ^ (3 * r - 2) + 2 ^ (3 * r - 2) ≤ 2 ^ (3 * r) := by nat_log
  omega

/-- Linear upper bound `stoneBits r ≤ 12 * r + 8` for `r ≥ 10`. -/
theorem stoneBits_le (r : ℕ) (hr10 : 10 ≤ r) : stoneBits r ≤ 12 * r + 8 :=
  (Nat.add_le_add_right (Nat.mul_le_mul_left 4
    ((Nat.clog_le_iff_le_pow one_lt_two).2 (card_xorDagVertex_le r hr10))) 8).trans_eq (by ring)

private theorem numeric_r10_bounds (r : ℕ) (hr10 : 10 ≤ r) :
    32 * Fintype.card (XorDagVertex r) ^ 2 ≤ 2 ^ stoneBits r ∧
    (2 ^ stoneBits r) ^ (2 ^ r) ≤
      2 * (2 ^ stoneBits r - Fintype.card (XorDagVertex r)) ^ (2 ^ r) ∧
    28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r * 2 ^ (8 * 2 ^ (r - 7)) ≤
      2 ^ Fintype.card (XorDagVertex r) := by
  let N := Fintype.card (XorDagVertex r)
  have hN_ge : 2 ^ (2 * r) ≤ N := card_xorDagVertex_ge r hr10
  have h32 : 32 * N ^ 2 ≤ 2 ^ stoneBits r := by
    have : 256 * (N + 2) ^ 4 ≤ 2 ^ stoneBits r := by
      rw [stoneBits]
      nat_log
    have : N ^ 2 ≤ (N + 2) ^ 4 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  refine ⟨h32, ?_, ?_⟩
  · have hWN : 2 ^ r ≤ N := (by nat_log : 2 ^ r ≤ 2 ^ (2 * r)).trans hN_ge
    have hdiff := Nat.mul_le_mul_left 2
      (pow_sub_le_mul_pow (2 ^ stoneBits r) N (2 ^ r) (by nlinarith) (Nat.two_pow_pos r))
    have hle : 2 * (2 ^ r * N * (2 ^ stoneBits r) ^ (2 ^ r - 1)) ≤ (2 ^ stoneBits r) ^ (2 ^ r) := by
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_right _ (by nlinarith : 2 * (2 ^ r * N) ≤ 2 ^ stoneBits r)).trans_eq
        (by rw [← pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos r)])
    have := Nat.pow_le_pow_left (Nat.sub_le (2 ^ stoneBits r) N) (2 ^ r)
    change (2 ^ stoneBits r) ^ (2 ^ r) ≤ 2 * (2 ^ stoneBits r - N) ^ (2 ^ r)
    omega
  · have : 3 * r + 8 * 2 ^ (r - 7) ≤ N := by
      have : r - 2 < 2 ^ (r - 2) := Nat.lt_two_pow_self
      have := two_pow_r_eq_four_mul hr10
      have : 8 * 2 ^ (r - 7) ≤ 2 ^ r := by nat_log
      have : 2 ^ r + 2 ^ r ≤ 2 ^ (2 * r) := by nat_log
      omega
    nat_log

private theorem card_xorDagVertex_lt_two_pow_stoneBits (r : ℕ) (hr10 : 10 ≤ r) :
    Fintype.card (XorDagVertex r) < 2 ^ stoneBits r := by
  nlinarith [Nat.one_le_two_pow.trans (card_xorDagVertex_ge r hr10), (numeric_r10_bounds r hr10).1]

private theorem card_le_card_prod_of_slices {γ α β : Type*} [Fintype α]
    (S : Finset γ) (e : γ → α × β) (he : Function.Injective e) (slice : α → Finset β)
    (hmem : ∀ g ∈ S, (e g).2 ∈ slice (e g).1) (k M : ℕ) (hk : ∀ a : α, (slice a).card * k ≤ M) :
    S.card * k ≤ Fintype.card α * M := by
  classical
  refine (Nat.mul_le_mul_right k (Finset.card_le_card_of_injOn (t := Finset.univ.sigma slice)
    (fun g => ⟨(e g).1, (e g).2⟩) (fun g hg => Finset.mem_sigma.2 ⟨Finset.mem_univ _, hmem g hg⟩)
    fun _ _ _ _ h => he (Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)))).trans ?_
  rw [Finset.card_sigma, Finset.sum_mul]
  exact (Finset.sum_le_card_nsmul _ _ M fun a _ => hk a).trans_eq (by simp)

private noncomputable def embHittingSet {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (S : Finset β) (k : ℕ) : Finset (α ↪ β) :=
  Finset.univ.filter fun π : α ↪ β => k ≤ (Finset.univ.filter fun x => π x ∈ S).card

open scoped Classical in
private theorem card_emb_hitting_ge_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (S : Finset β) (k : ℕ) (hk : k ≤ Fintype.card α) :
    (embHittingSet (α := α) S k).card * (Fintype.card β - Fintype.card α) ^ k ≤
      (Fintype.card α * S.card) ^ k * Fintype.card (α ↪ β) := by
  let a := Fintype.card α
  let b := Fintype.card β
  let piece (R : Finset α) := Finset.univ.filter fun π : α ↪ β => ∀ x ∈ R, π x ∈ S
  calc _ ≤ (∑ R ∈ (Finset.univ : Finset α).powersetCard k, (piece R).card) * (b - a) ^ k :=
        Nat.mul_le_mul_right _ <| (Finset.card_le_card fun π hπ =>
          let ⟨R, hsub, hcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.1 hπ).2
          Finset.mem_biUnion.2 ⟨R, Finset.mem_powersetCard.2 ⟨Finset.subset_univ R, hcard⟩,
            Finset.mem_filter.2
              ⟨Finset.mem_univ _, fun x hx => (Finset.mem_filter.1 (hsub hx)).2⟩⟩).trans
          Finset.card_biUnion_le
    _ ≤ a.choose k * (S.card ^ k * Fintype.card (α ↪ β)) := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_card_nsmul _ _ (S.card ^ k * Fintype.card (α ↪ β))
          fun R hR => ?_).trans_eq (by simp [Finset.card_powersetCard, a])
        have hcard : (piece R).card ≤ S.card.descFactorial k * b.descFactorial (a - k) := by
          rw [← Fintype.card_coe]
          refine (Fintype.card_le_of_injective
            (fun ⟨π, hπ⟩ => (
              (⟨fun ⟨x, hx⟩ => ⟨π x, (Finset.mem_filter.1 hπ).2 _ hx⟩,
                fun _ _ h => Subtype.ext (π.injective (congrArg Subtype.val h))⟩ :
                  {x // x ∈ R} ↪ {y // y ∈ S}),
              (⟨fun x => π x.val, fun _ _ h => Subtype.ext (π.injective h)⟩ :
                {x // x ∉ R} ↪ β)))
            fun _ _ heq => Subtype.ext (DFunLike.ext _ _ fun x =>
              if hx : x ∈ R then congrArg (fun p => (p.fst ⟨x, hx⟩).val) heq
              else congrArg (fun p => p.snd ⟨x, hx⟩) heq)).trans ?_
          simp [Fintype.card_embedding_eq, Fintype.card_subtype_compl,
            (Finset.mem_powersetCard.1 hR).2, a, b]
        refine ((Nat.mul_le_mul_right _ hcard).trans <| Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _))
          ((Nat.pow_le_pow_left (by omega) k).trans
            (Nat.pow_sub_le_descFactorial (b - (a - k)) k))).trans_eq ?_
        rw [mul_assoc, ← descFactorial_add_right, Nat.sub_add_cancel hk, Fintype.card_embedding_eq]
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
  unfold deadRhoSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem eval_overwriteAssign_eq_evalFrom (hr10 : 10 ≤ r) {D : StoneDAG r} {u : Fin D.size}
    {π : StoneEmb r} {P : XorPath r} {ρ : StoneColor r} {w : RerouteWitness r}
    {hl1 : 1 < 2 ^ (r - 2) * r + 1} {s₀ : StoneId r} (hρ : ρ ∈ deadRhoSet D u π P)
    (hex : w.v_x ∉ touchedLayer1 (stoneTrace D π P ρ).2 ∧
      RerouteAvoids P (queriedRedVerts π (stoneTrace D π P ρ).2) w) :
    let P' := reroutePath P w.jStar.val w.y w.v_x
    D.eval (overwriteAssign π P' ρ hl1 s₀) = D.evalFrom u (overwriteAssign π P' ρ hl1 s₀) :=
  ((mem_deadRhoSet ..).1 hρ).2 ▸ eval_eq_evalFrom_of_agree_trace D (stopPred D π) fun var hmem => by
    rcases var with ⟨v, j⟩ | s
    · have hv_ne : v ≠ .grid ⟨1, hl1⟩ (pathGrid (reroutePath P w.jStar.val w.y w.v_x) 1) :=
        fun h => hex.1 ((mem_touchedLayer1_iff _ _).2 ⟨hl1, j,
          pathGrid_reroutePath_one (by omega) P hex.2.1 (jStar_lt_blocks hr10 w.jStar) w.y w.v_x ▸
            h ▸ hmem⟩)
      simp only [overwriteAssign_inl, hv_ne, ↓reduceIte, stoneAssign_inl]
    · exact (overwriteAssign_inr ..).trans (reroutePath_agree_on_trace hr10
        ((mem_deadRhoSet ..).1 hρ).1 hex.2.2.1 hex.2.2.2 (.inr s) hmem)

open scoped Classical in
private theorem deadRed_parity_killer (hr10 : 10 ≤ r) {D : StoneDAG r}
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) (u : Fin D.size)
    (hdead : 2 * Fintype.card (XorDagVertex r) ≤ (DeadRed D u).card) (π : StoneEmb r)
    (P : XorPath r) :
    (deadRhoSet D u π P).card * 2 ^ (8 * 2 ^ (r - 7)) ≤ 2 ^ (2 ^ stoneBits r) := by
  let F : Finset (StoneId r) := DeadRed D u \ Finset.univ.image π
  have hF_card : Fintype.card (XorDagVertex r) ≤ F.card :=
    (Nat.le_sub_of_add_le <| (Nat.add_le_add_left (Finset.card_image_le.trans_eq Finset.card_univ)
      _).trans (by omega)).trans (Finset.le_card_sdiff _ _)
  let enc (ρ : StoneColor r) : ({s : StoneId r // s ∉ F} → Bool) × RerouteWitness r :=
    (fun s => ρ s.val, rerouteWitness hr10 D π P ρ)
  have henc_inj : Set.InjOn enc (deadRhoSet D u π P : Set _) := fun ρ₁ hρ₁ ρ₂ hρ₂ heq => by
    by_contra hne
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 hne
    have hs₀F : s₀ ∈ F := by_contra fun h => hs₀ (congrFun (congrArg Prod.fst heq) ⟨s₀, h⟩)
    wlog hρ₁_f : ρ₁ s₀ = false generalizing ρ₁ ρ₂
    · exact this ρ₂ hρ₂ ρ₁ hρ₁ heq.symm (Ne.symm hne) hs₀.symm (by grind)
    let hl1 := layer1_lt (by omega : 0 < r)
    let P' := reroutePath P (rerouteWitness hr10 D π P ρ₁).jStar.val
      (rerouteWitness hr10 D π P ρ₁).y (rerouteWitness hr10 D π P ρ₁).v_x
    have htr : rerouteWitness hr10 D π P ρ₁ = rerouteWitness hr10 D π P ρ₂ := congrArg Prod.snd heq
    have hev_eq :
        D.eval (overwriteAssign π P' ρ₁ hl1 s₀) = D.eval (overwriteAssign π P' ρ₂ hl1 s₀) :=
      (eval_overwriteAssign_eq_evalFrom hr10 hρ₁ (rerouteWitness_spec hr10 D π P ρ₁)).trans <|
        (evalFrom_eq_of_eq_on_live D fun var hvar => by
          rcases var with ⟨v, j⟩ | s
          · simp only [overwriteAssign_inl]
          · by_cases hs : ∃ v, π v = s
            · exact hs.elim fun v hv => by simp [← hv]
            · simp only [overwriteAssign_inr, stoneAssign_inr_notMem _ _ _ (fun v hv => hs ⟨v, hv⟩)]
              exact congrFun (congrArg Prod.fst heq)
                ⟨s, fun hsF => (mem_deadRed_iff D u s).1 (Finset.sdiff_subset hsF) hvar⟩).trans
          (eval_overwriteAssign_eq_evalFrom hr10 hρ₂ (htr ▸ rerouteWitness_spec hr10 D π P ρ₂)).symm
    exact deadRed_overwrite_contradiction (by omega) π P' ρ₁ ρ₂
      (fun v hv => (Finset.mem_sdiff.1 hs₀F).2 (Finset.mem_image.2 ⟨v, Finset.mem_univ v, hv⟩))
      hρ₁_f (by grind) hl1 (hfind _).1 (hfind _).2 (hev_eq ▸ (hfind _).2)
  refine (((Nat.mul_le_mul_right _ (show (deadRhoSet D u π P).card ≤
      2 ^ (2 ^ stoneBits r - F.card) * (28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r) by
    simpa [Fintype.card_subtype_compl, card_rerouteWitness] using
      Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) henc_inj)).trans_eq
    (mul_assoc _ _ _)).trans <| Nat.mul_le_mul_left _
      ((numeric_r10_bounds r hr10).2.2.trans (Nat.pow_le_pow_right two_pos hF_card))).trans_eq
    (by rw [← pow_add, Nat.sub_add_cancel (by simpa using Finset.card_le_univ F)])

/-! ### 4. Case 1 layer-1 bit-flip injection -/

private abbrev NonLayer1 (r : ℕ) (hl1 : 1 < 2 ^ (r - 2) * r + 1) : Type :=
  {v : XorDagVertex r // ∀ x : GridCol r, v ≠ .grid ⟨1, hl1⟩ x}

private def nonLayer1Embed (hl1 : 1 < 2 ^ (r - 2) * r + 1) (π : StoneEmb r) :
    NonLayer1 r hl1 ↪ StoneId r :=
  ⟨fun v => π v.val, fun _ _ h => Subtype.ext (π.injective h)⟩

open scoped Classical in
private theorem card_nonLayer1 (r : ℕ) (hl1 : 1 < 2 ^ (r - 2) * r + 1) :
    Fintype.card (NonLayer1 r hl1) + 2 ^ r = Fintype.card (XorDagVertex r) := by
  let layer1 : Finset (XorDagVertex r) := Finset.univ.image (XorDagVertex.grid ⟨1, hl1⟩)
  have hcard1 : layer1.card = 2 ^ r := by
    simpa using Finset.card_image_of_injective Finset.univ fun _ _ h => (XorDagVertex.grid.inj h).2
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := (· ∉ layer1))
      fun v => by simp [layer1, eq_comm]),
    Fintype.card_subtype_compl, Fintype.card_coe, hcard1]
  exact Nat.sub_add_cancel (hcard1 ▸ Finset.card_le_univ layer1)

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
  ((touchedLayer1 (stoneTrace D π P ρ).2) \ (Finset.univ.filter fun w => .grid ⟨1, hl1⟩ w ∈ R)) \
    BadR P R

open scoped Classical in
private theorem card_goodCoords_ge (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    (D : StoneDAG r) (π : StoneEmb r) (P : XorPath r) (ρ : StoneColor r)
    (htb : (touchedLayer1 (stoneTrace D π P ρ).2).card = 32 * 2 ^ (r - 7)) :
    28 * 2 ^ (r - 7) ≤ (GoodCoords hl1 D π P ρ).card := by
  let R := queriedRedVerts π (stoneTrace D π P ρ).2
  have hR := (tracePrefix_stop_card_le D π (stoneAssign π P ρ)).2
  have hR1 : (Finset.univ.filter fun w : GridCol r => .grid ⟨1, hl1⟩ w ∈ R).card ≤ R.card :=
    Finset.card_le_card_of_injOn (XorDagVertex.grid ⟨1, hl1⟩)
      (fun _ hw => (Finset.mem_filter.1 hw).2) fun _ _ _ _ h => (XorDagVertex.grid.inj h).2
  have hBadR := card_badR_le hr10 P R hR
  dsimp only [GoodCoords]
  finset_card

open scoped Classical in
private noncomputable def flipLayer1Coords (hl1 : 1 < 2 ^ (r - 2) * r + 1) (D : StoneDAG r)
    (u : Fin D.size) (π : StoneEmb r) (I : Finset (GridCol r)) : GridCol r → StoneId r := fun w =>
  if w ∈ I then flipBit (π (.grid ⟨1, hl1⟩ w)) (unusedBit D u (.grid ⟨1, hl1⟩ w))
  else π (.grid ⟨1, hl1⟩ w)

open scoped Classical in
private theorem case1_flipMap_inj_of_ne (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : StoneDAG r} (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) (u : Fin D.size)
    (P : XorPath r) (ρ : StoneColor r) {π₁ π₂ : StoneEmb r} {I₁ I₂ : Finset (GridCol r)}
    (hnone₁ : firstJumpTrace D π₁ P ρ D.start [] = none) (hu₁ : (stoneTrace D π₁ P ρ).1 = u)
    (hu₂ : (stoneTrace D π₂ P ρ).1 = u) (w₁ : GridCol r) (hw₁_1 : w₁ ∈ I₁) (hw₁_not2 : w₁ ∉ I₂)
    (hw₁_good : w₁ ∈ GoodCoords hl1 D π₁ P ρ)
    (heq : flipLayer1Coords hl1 D u π₁ I₁ = flipLayer1Coords hl1 D u π₂ I₂) : False := by
  simp only [GoodCoords, BadR, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    not_not] at hw₁_good
  obtain ⟨⟨hw₁_touch, _⟩, jStar, y, hj2, hclean, havoid⟩ := hw₁_good
  let P' := reroutePath P jStar.val y w₁
  obtain ⟨_, hres₁, hp₁, _, _⟩ :=
    tracePrefix_spec D (stopPred D π₁) (stoneAssign π₁ P ρ) D.start []
  obtain ⟨_, _, hp₂, heval₂, _⟩ :=
    tracePrefix_spec D (stopPred D π₂) (stoneAssign π₂ P ρ) D.start []
  let σ₂ := fun var => if isLiveVar D u var then stoneAssign π₁ P' ρ var else stoneAssign π₂ P ρ var
  have hev_eq : D.eval (stoneAssign π₁ P' ρ) = D.eval σ₂ :=
    (hu₁ ▸ eval_eq_evalFrom_of_agree_trace D (stopPred D π₁)
      (reroutePath_agree_on_trace hr10 hnone₁ (w := ⟨jStar, w₁, y⟩) hclean havoid)).trans <|
      (evalFrom_eq_of_eq_on_live D fun _ h => by simp [σ₂, P', h]).trans <|
        (hu₂ ▸ heval₂ σ₂ fun v hv => by simp [σ₂, hu₂ ▸ PrefixPath.not_isLiveVar hro hp₂ hv]).symm
  obtain ⟨hl1', _, hneq_c⟩ :=
    stoneAssign_falsifies_layer1 (by omega) π₁ P' ρ (hfind _).1 (hfind _).2
  let vStar : XorDagVertex r := .grid ⟨1, hl1⟩ w₁
  rw [show XorDagVertex.grid ⟨1, hl1'⟩ (pathGrid P' 1) = vStar by
    simp [vStar, P',
      pathGrid_reroutePath_one (by omega) P hj2 (jStar_lt_blocks hr10 jStar) y w₁]] at hneq_c
  obtain ⟨_, j₀, hj₀_mem⟩ := (mem_touchedLayer1_iff _ w₁).1 hw₁_touch
  have hdead : ¬ isLiveVar D u (.inl (vStar, unusedBit D u vStar)) :=
    unusedBit_not_live hro (hu₁ ▸ hp₁)
      (by rwa [hres₁, List.append_nil, List.mem_reverse] at hj₀_mem)
  have hlit := (Clause.eval_eq_false_iff _ _).1 (hev_eq ▸ (hfind σ₂).2) _
    (hneq_c _ (List.mem_ofFn.2 ⟨unusedBit D u vStar, rfl⟩))
  simp only [σ₂, hdead, ↓reduceIte, stoneAssign_inl, Bool.not_not] at hlit
  have hflip :=
    congrArg (fun s : StoneId r => s.val.testBit (unusedBit D u vStar).val) (congrFun heq w₁)
  simp [flipLayer1Coords, hw₁_1, hw₁_not2, vStar, flipBit_testBit_self, hlit] at hflip

open scoped Classical in
private noncomputable def case1FiberSet (hl1 : 1 < 2 ^ (r - 2) * r + 1) (D : StoneDAG r)
    (u : Fin D.size) (π₀ : NonLayer1 r hl1 ↪ StoneId r) (P : XorPath r) (ρ : StoneColor r) :
    Finset (StoneEmb r) :=
  Finset.univ.filter fun π : StoneEmb r =>
    nonLayer1Embed hl1 π = π₀ ∧ firstJumpTrace D π P ρ D.start [] = none ∧
    (stoneTrace D π P ρ).1 = u ∧ (touchedLayer1 (stoneTrace D π P ρ).2).card = 32 * 2 ^ (r - 7)

open scoped Classical in
private theorem case1_fiber_card_le (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : StoneDAG r} (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) (u : Fin D.size)
    (π₀ : NonLayer1 r hl1 ↪ StoneId r) (P : XorPath r) (ρ : StoneColor r) :
    (case1FiberSet hl1 D u π₀ P ρ).card * 2 ^ (4 * 2 ^ (r - 7)) ≤ (2 ^ stoneBits r) ^ (2 ^ r) := by
  let t := 2 ^ (r - 7)
  let pairs := (case1FiberSet hl1 D u π₀ P ρ).sigma fun π => (GoodCoords hl1 D π P ρ).powersetCard t
  have hinj : Set.InjOn (fun p : (Σ _ : StoneEmb r, Finset (GridCol r)) =>
      flipLayer1Coords hl1 D u p.1 p.2) (pairs : Set _) := by
    rintro ⟨π₁, I₁⟩ h₁ ⟨π₂, I₂⟩ h₂ heq
    simp only [Finset.mem_coe, pairs, Finset.mem_sigma, case1FiberSet, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_powersetCard] at h₁ h₂
    by_cases hI : I₁ = I₂
    · subst hI
      refine Sigma.ext (DFunLike.ext _ _ fun v => ?_) HEq.rfl
      by_cases hv : ∃ w, v = .grid ⟨1, hl1⟩ w
      · obtain ⟨w, rfl⟩ := hv
        by_cases hwI : w ∈ I₁ <;>
          simpa only [flipLayer1Coords, hwI, ↓reduceIte, flipBit_self] using
            congrArg (fun s => if w ∈ I₁ then flipBit s (unusedBit D u (.grid ⟨1, hl1⟩ w)) else s)
              (congrFun heq w)
      · exact congrFun (congrArg DFunLike.coe (h₁.1.1.trans h₂.1.1.symm)) ⟨v, fun w h => hv ⟨w, h⟩⟩
    · obtain ⟨w₁, hw₁_1, hw₁_not2⟩ := Finset.not_subset.1 fun hsub =>
        hI (Finset.eq_of_subset_of_card_le hsub (h₂.2.2.trans h₁.2.2.symm).le)
      exact (case1_flipMap_inj_of_ne hr10 hl1 hro hfind u P ρ h₁.1.2.1 h₁.1.2.2.1 h₂.1.2.2.1 w₁
        hw₁_1 hw₁_not2 (h₁.2.1 hw₁_1) heq).elim
  refine ((Finset.card_nsmul_le_sum _ _ _ fun π hπ => (Finset.card_powersetCard t _).symm ▸
    (pow_mul 2 4 t ▸ (Nat.pow_le_pow_left (by decide : 2 ^ 4 ≤ 28) t).trans
      (by simpa using _root_.Nat.pow_mul_choose_le_choose_mul (by omega : 1 ≤ 28) t t)).trans
    (Nat.choose_le_choose t
      (card_goodCoords_ge hr10 hl1 D π P ρ (Finset.mem_filter.1 hπ).2.2.2.2))).trans_eq
    (Finset.card_sigma _ _).symm).trans ?_
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
    Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj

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
    (hmem : ∀ ω ∈ S, (e ω).2 ∈ sl (e ω).1) {k M M' : ℕ} (hk : ∀ a, (sl a).card * k ≤ M)
    (hcard : Fintype.card α * M = M') :
    S.card * k ≤ M' :=
  (card_le_card_prod_of_slices S e he sl hmem k M hk).trans_eq hcard

open scoped Classical in
private theorem card_bound_of_trace_node {D : StoneDAG r} {c M : ℕ} (S : Finset (StoneSample r))
    (P : Fin D.size → Prop) (hD_le : D.size ≤ 2 ^ (2 ^ (r - 7)))
    (hP : ∀ ω ∈ S, P (stoneTrace D ω.emb ω.path ω.color).1)
    (hslice : ∀ u : Fin D.size, P u →
      (S.filter fun ω => (stoneTrace D ω.emb ω.path ω.color).1 = u).card *
        2 ^ ((c + 1) * 2 ^ (r - 7)) ≤ M) :
    S.card * 2 ^ (c * 2 ^ (r - 7)) ≤ M := by
  let t := 2 ^ (r - 7)
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ t) ?_ (Nat.two_pow_pos t)
  rw [mul_assoc, ← pow_add, show c * t + t = (c + 1) * t by ring, mul_comm M]
  refine (Nat.mul_le_mul_right _ ((Finset.card_le_card (t := Finset.univ.biUnion fun u =>
    S.filter fun ω => (stoneTrace D ω.emb ω.path ω.color).1 = u) fun ω hω =>
      Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, Finset.mem_filter.2 ⟨hω, rfl⟩⟩).trans
        Finset.card_biUnion_le)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ M fun u _ => if hu : P u then hslice u hu else ?_).trans
    (by simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Nat.mul_le_mul_right M hD_le)
  simp [show (S.filter fun ω => (stoneTrace D ω.emb ω.path ω.color).1 = u) = ∅ from
    Finset.filter_eq_empty_iff.2 fun ω hω heq => hu (heq ▸ hP ω hω)]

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
  card_sample_le_of_slices S (fun ω => ((ω.path, ω.color), ω.emb))
    (fun _ _ h => SampleTriple.ext (congrArg (·.2) h) (congrArg (·.1.1) h) (congrArg (·.1.2) h))
    sl hmem hk (by simp [card_stoneSample]; ring)

open scoped Classical in
private theorem deadRed_card_bound (hr10 : 10 ≤ r) {D : StoneDAG r}
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r)))
    (hD_le : D.size ≤ 2 ^ (2 ^ (r - 7))) :
    (omegaDead D).card * 2 ^ (7 * 2 ^ (r - 7)) ≤ Fintype.card (StoneSample r) :=
  card_bound_of_trace_node (c := 7) (omegaDead D)
    (fun u => 2 * Fintype.card (XorDagVertex r) ≤ (DeadRed D u).card) hD_le
    (fun _ hω => (Finset.mem_filter.1 hω).2.2) fun u hdead =>
      card_sample_le_of_slices _ (fun ω => ((ω.emb, ω.path), ω.color))
        (fun _ _ h => SampleTriple.ext (congrArg (·.1.1) h) (congrArg (·.1.2) h) (congrArg (·.2) h))
        (fun p => deadRhoSet D u p.1 p.2)
        (fun ω hω => (mem_deadRhoSet D u ..).2
          ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hω).1).2.1, (Finset.mem_filter.1 hω).2⟩)
        (fun p => deadRed_parity_killer hr10 hfind u hdead p.1 p.2)
        (by rw [Fintype.card_prod, card_stoneSample])

private theorem case2_emb_bound (hr10 : 10 ≤ r) {D : StoneDAG r} {u : Fin D.size}
    (hdead : (DeadRed D u).card < 2 * Fintype.card (XorDagVertex r)) :
    (embHittingSet (α := XorDagVertex r) (DeadRed D u) (2 * 2 ^ (r - 7))).card *
        2 ^ (6 * 2 ^ (r - 7)) ≤ Fintype.card (StoneEmb r) := by
  let N := Fintype.card (XorDagVertex r)
  let m := 2 ^ stoneBits r
  let k := 2 * 2 ^ (r - 7)
  have h32 : 32 * N ^ 2 ≤ m := (numeric_r10_bounds r hr10).1
  have hbase : 2 ^ 3 * (N * (DeadRed D u).card) ≤ m - N := Nat.le_sub_of_add_le
    (by nlinarith [Nat.mul_le_mul_left N hdead.le, Nat.le_self_pow (by decide : 2 ≠ 0) N])
  have hhit := card_emb_hitting_ge_le (α := XorDagVertex r) (DeadRed D u) k
    ((by nat_log : k ≤ 2 ^ (2 * r)).trans (card_xorDagVertex_ge r hr10))
  rw [Fintype.card_fin] at hhit
  refine Nat.le_of_mul_le_mul_right (c := (m - N) ^ k) ?_
    (Nat.pow_pos (Nat.sub_pos_of_lt (card_xorDagVertex_lt_two_pow_stoneBits r hr10)))
  calc _ = (embHittingSet (α := XorDagVertex r) (DeadRed D u) k).card *
        (m - N) ^ k * (2 ^ 3) ^ k := by
        rw [← pow_mul, show 3 * k = 6 * 2 ^ (r - 7) by omega, mul_right_comm]
    _ ≤ Fintype.card (StoneEmb r) * (2 ^ 3 * (N * (DeadRed D u).card)) ^ k :=
        (Nat.mul_le_mul_right _ hhit).trans_eq (by ring)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase k)

open scoped Classical in
private theorem case2_card_bound (hr10 : 10 ≤ r) {D : StoneDAG r} (hro : D.IsReadOnce)
    (hD_le : D.size ≤ 2 ^ (2 ^ (r - 7))) :
    (omegaCase2 D).card * 2 ^ (5 * 2 ^ (r - 7)) ≤ Fintype.card (StoneSample r) :=
  card_bound_of_trace_node (c := 5) (omegaCase2 D)
    (fun u => (DeadRed D u).card < 2 * Fintype.card (XorDagVertex r)) hD_le
    (fun _ hω => (Finset.mem_filter.1 hω).2.2.1) fun u hdead => by
      simpa only [one_mul] using card_sample_le_of_emb_slices (c := 1) _
        (fun _ => embHittingSet (α := XorDagVertex r) (DeadRed D u) (2 * 2 ^ (r - 7)))
        (fun ω hω => by
          simp only [omegaCase2, embHittingSet, Finset.mem_filter, Finset.mem_univ,
            true_and] at hω ⊢
          obtain ⟨_, hres, hp, _, _⟩ :=
            tracePrefix_spec D (stopPred D ω.emb) (stoneAssign ω.emb ω.path ω.color) D.start []
          exact hω.1.2.2 ▸ Finset.card_le_card (s := queriedRedVerts ω.emb _) fun v hv =>
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_deadRed_iff D u (ω.emb v)).2
              (PrefixPath.not_isLiveVar hro (hω.2 ▸ hp)
                (by simpa [hres] using (mem_queriedRedVerts_iff ..).1 hv))⟩)
        fun _ => by simpa only [one_mul] using case2_emb_bound hr10 hdead

open scoped Classical in
private theorem case1_mid_card_le (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : StoneDAG r} (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) (u : Fin D.size)
    (P : XorPath r) (ρ : StoneColor r) :
    (Finset.univ.filter fun π : StoneEmb r =>
      firstJumpTrace D π P ρ D.start [] = none ∧ (stoneTrace D π P ρ).1 = u ∧
      (touchedLayer1 (stoneTrace D π P ρ).2).card = 32 * 2 ^ (r - 7)).card *
        2 ^ (4 * 2 ^ (r - 7)) ≤ 2 * Fintype.card (StoneEmb r) := by
  let N := Fintype.card (XorDagVertex r)
  let m := 2 ^ stoneBits r
  have hcnl := card_nonLayer1 r hl1
  calc _ ≤ Fintype.card (NonLayer1 r hl1 ↪ StoneId r) * m ^ (2 ^ r) :=
        card_le_card_prod_of_slices _ (fun π => (nonLayer1Embed hl1 π, π))
          (fun _ _ h => (Prod.mk.inj h).2) (fun π₀ => case1FiberSet hl1 D u π₀ P ρ)
          (fun π hπ => by simpa [case1FiberSet] using hπ) _ _ fun π₀ =>
            case1_fiber_card_le hr10 hl1 hro hfind u π₀ P ρ
    _ ≤ m.descFactorial (Fintype.card (NonLayer1 r hl1)) * (2 * (m - N) ^ (2 ^ r)) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (numeric_r10_bounds r hr10).2.1
    _ ≤ 2 * (m.descFactorial (Fintype.card (NonLayer1 r hl1)) *
          (m - Fintype.card (NonLayer1 r hl1)).descFactorial (2 ^ r)) :=
        mul_left_comm (m.descFactorial _) 2 _ ▸ Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial _ _)))
    _ = 2 * Fintype.card (StoneEmb r) := by
        rw [← descFactorial_add_right, hcnl, Fintype.card_embedding_eq, Fintype.card_fin]

open scoped Classical in
private theorem case1_card_bound (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : StoneDAG r} (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r)))
    (hD_le : D.size ≤ 2 ^ (2 ^ (r - 7))) :
    (omegaCase1 D).card * 2 ^ (3 * 2 ^ (r - 7)) ≤ 2 * Fintype.card (StoneSample r) :=
  card_bound_of_trace_node (c := 3) (omegaCase1 D) (fun _ => True) hD_le (fun _ _ => trivial)
    fun u _ => card_sample_le_of_emb_slices (c := 2) _
      (fun p => Finset.univ.filter fun π : StoneEmb r =>
        firstJumpTrace D π p.1 p.2 D.start [] = none ∧ (stoneTrace D π p.1 p.2).1 = u ∧
        (touchedLayer1 (stoneTrace D π p.1 p.2).2).card = 32 * 2 ^ (r - 7))
      (fun ω hω => by
        simp only [omegaCase1, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact ⟨hω.1.1, hω.2, hω.1.2⟩)
      fun p => case1_mid_card_le hr10 hl1 hro hfind u p.1 p.2

open scoped Classical in
private theorem jump_card_bound (hr10 : 10 ≤ r) {D : StoneDAG r} (hro : D.IsReadOnce) :
    (omegaJump D).card * 63 ≤ Fintype.card (StoneSample r) :=
  card_sample_le_of_slices (omegaJump D) (fun ω => ((ω.emb, ω.color), ω.path))
    (fun _ _ h => SampleTriple.ext (congrArg (·.1.1) h) (congrArg (·.2) h) (congrArg (·.1.2) h))
    (fun p => Finset.univ.filter fun P : XorPath r =>
      (firstJumpTrace D p.1 P p.2 D.start []).isSome)
    (fun ω hω => by simpa only [omegaJump, Finset.mem_filter, Finset.mem_univ, true_and] using hω)
    (fun p => jumpHit_card_le hr10 hro p.1 p.2)
    (by simp [card_stoneSample]; ring)

/-! ### 6. Main decision-DAG exponential lower bound -/

open scoped Classical in
/-- Internal proof of the `2 ^ (2 ^ (r - 7))` read-once decision-DAG lower bound on
`binaryStoneCNF` over `XorDagVertex r`. -/
theorem two_pow_le_size_decisionDAG_binaryStoneCNF_aux (hr10 : 10 ≤ r) {D : StoneDAG r}
    (hro : D.IsReadOnce) (hfind : D.FindsFalsifiedClause (stoneCNF (by omega : 0 < r))) :
    2 ^ (2 ^ (r - 7)) ≤ D.size := by
  by_contra hlt
  have hD_le : D.size ≤ 2 ^ (2 ^ (r - 7)) := by omega
  let t := 2 ^ (r - 7)
  have hcover : (Finset.univ : Finset (StoneSample r)) ⊆
      omegaJump D ∪ omegaDead D ∪ omegaCase2 D ∪ omegaCase1 D := fun ω _ => by
    simp only [Finset.mem_union, omegaJump, omegaDead, omegaCase2, omegaCase1,
      Finset.mem_filter, Finset.mem_univ, true_and]
    cases hj : firstJumpTrace D ω.emb ω.path ω.color D.start [] with
    | some _ => simp
    | none => grind [(stopPred_eq_true_iff D ω.emb _ _).1 (no_leaf_of_not_jump hr10 hfind hj)]
  have ht8 : 8 ≤ t := Nat.pow_le_pow_right two_pos (by omega : 3 ≤ r - 7)
  have htot : Fintype.card (StoneSample r) ≤
      (omegaJump D).card + (omegaDead D).card + (omegaCase2 D).card + (omegaCase1 D).card := by
    rw [← Finset.card_univ]
    finset_card
  have hΩ_pos : 0 < Fintype.card (StoneSample r) := by
    have : Nonempty (XorPath r) := ⟨⟨⟨0, Nat.two_pow_pos r⟩, fun _ => false⟩⟩
    have := Nat.choose_pos (card_xorDagVertex_lt_two_pow_stoneBits r hr10).le
    rw [card_stoneSample, Fintype.card_embedding_eq, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
    exact mul_pos (mul_pos (mul_pos (Nat.factorial_pos _) this) Fintype.card_pos)
      (Nat.two_pow_pos _)
  nlinarith [case1_card_bound hr10 (layer1_lt (by omega)) hro hfind hD_le,
    deadRed_card_bound hr10 hfind hD_le, case2_card_bound hr10 hro hD_le,
    jump_card_bound hr10 hro, (by nat_log : 126 ≤ 2 ^ (3 * t)),
    (by nat_log : 63 ≤ 2 ^ (5 * t)), (by nat_log : 63 ≤ 2 ^ (7 * t))]

end LowerBound

end Cslib.Logic.PL.Regular.Internal
