/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Subbotovskaya
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Block decomposition for limited-independence formula shrinkage

A De Morgan formula can be decomposed into small blocks whose connections use at most one
occurrence of a distinguished variable in each unary block. Such a block is unate in that
variable, so its restricted size can be paid for by the sizes of its two cofactors and the
size of the connected subtree, counted once. Each cofactor uses at most the block's original
leaf budget. Consequently limited independence preserves the expected cost of each block.
This is the block-decomposition strategy of [HiraharaSanthanam2017, Section 4.1], following
[ImpagliazzoMekaZuckerman2012].

## Main definitions

* `Cslib.Circuits.Boolean.BlockTree` is a tree of bounded-leaf blocks joined by unary
  substitutions and binary gates.

## Main results

* `Cslib.Circuits.Boolean.BlockTree.exists_blockTree_decomp` decomposes each formula into
  blocks with parameter `B ≥ 1` and bounds their number.
* `Cslib.Circuits.Boolean.BlockTree.formulaSize_restrict_le_sum` bounds restricted formula size
  by the total block cost.
* `Cslib.Circuits.Boolean.BlockTree.expect_restrictedCost_comp_hash_eq` transfers the
  block-cost expectation from limited-independence sampling to independent decoding.
-/

public section

namespace Cslib.Circuits

open Boolean BitString Finset Function
open scoped BigOperators

namespace Formula

variable {n : ℕ}

private theorem leafSizeIn_last_lift (G : Formula signature n) :
    G.lift.leafSizeIn {Fin.last n} = 0 := by
  induction G with
  | input i => simp [lift, rename, Fin.castSucc_ne_last]
  | gate _ _ ih => exact Finset.sum_eq_zero fun j _ => ih j

private theorem leafSizeIn_compl_lift (G : Formula signature n) :
    G.lift.leafSizeIn ({Fin.last n}ᶜ) = G.leafSize := by
  simpa only [leafSizeIn_last_lift, leafSize_lift, zero_add] using
    G.lift.leafSizeIn_add_leafSizeIn_compl {Fin.last n}

private theorem leafSizeIn_compl_last_input :
    (input (Fin.last n) : Formula signature (n + 1)).leafSizeIn ({Fin.last n}ᶜ) = 0 :=
  ite_eq_right_iff.2 fun h => absurd (Finset.mem_singleton_self _) (Finset.mem_compl.1 h)

/-- Substituting a constant for the last input leaves only the remaining input leaves. -/
@[simp] theorem leafSize_substLast_const (F : Formula signature (n + 1)) (b : Bool) :
    (F.substLast (const b)).leafSize = F.leafSizeIn ({Fin.last n}ᶜ) := by
  induction F with
  | input i => cases i using Fin.lastCases <;> simp [Fin.castSucc_ne_last]
  | gate _ _ ih => simp only [gate_substLast, leafSize_gate, leafSizeIn_gate, ih]

private theorem eval_snoc_eq_of_leafSizeIn_eq_zero {F : Formula signature (n + 1)}
    (hF : F.leafSizeIn {Fin.last n} = 0) (x : BitString n) (a b : Bool) :
    F.eval interpretation (Fin.snoc x a) = F.eval interpretation (Fin.snoc x b) :=
  dependsOn_eval_of_leafSizeIn_eq_zero hF interpretation fun j hj => by
    cases j using Fin.lastCases <;>
      [exact absurd (Finset.mem_singleton_self _) hj; simp only [Fin.snoc_castSucc]]

private theorem lastUnate_eval (F : Formula signature (n + 1))
    (hF : F.leafSizeIn {Fin.last n} ≤ 1) :
    ∃ p : Bool, ∀ x,
      F.eval interpretation (Fin.snoc x p) ≤ F.eval interpretation (Fin.snoc x (!p)) := by
  induction F with
  | input i => exact ⟨false, fun x => by cases i using Fin.lastCases <;> simp⟩
  | gate op args ih =>
    rcases Nat.eq_zero_or_pos ((gate op args).leafSizeIn {Fin.last n}) with hz | hpos
    · exact ⟨false, fun x => (eval_snoc_eq_of_leafSizeIn_eq_zero hz x false true).le⟩
    · rw [leafSizeIn_gate] at hF hpos
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k => (args k).leafSizeIn {Fin.last n}) (Finset.mem_univ j₀)
      obtain ⟨p, hp⟩ := ih j₀ (by omega)
      have hrest : ∑ k ∈ Finset.univ.erase j₀, (args k).leafSizeIn {Fin.last n} = 0 := by omega
      have harg (j) (x) : (args j).eval interpretation (Fin.snoc x p) ≤
          (args j).eval interpretation (Fin.snoc x (!p)) :=
        (eq_or_ne j j₀).elim (· ▸ hp x) fun hne => (eval_snoc_eq_of_leafSizeIn_eq_zero
          (Finset.sum_eq_zero_iff.1 hrest j (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩))
          x p (!p)).le
      cases op with
      | const _ => exact j₀.elim0
      | not => exact ⟨!p, fun x => compl_le_compl (by simpa only [Bool.not_not] using harg 0 x)⟩
      | and => exact ⟨p, fun x => inf_le_inf (harg 0 x) (harg 1 x)⟩
      | or => exact ⟨p, fun x => sup_le_sup (harg 0 x) (harg 1 x)⟩

end Formula

namespace Boolean

open Formula

/-! ### `BlockTree` `B`-decomposition -/

/-- Tree of bounded-leaf formula blocks connected via single-leaf-in-`★` unary blocks and binary
De Morgan gates. -/
inductive BlockTree (N : ℕ) : Type
  | leaf (C : Formula signature N)
  | unary (C : Formula signature (N + 1)) (t : BlockTree N)
  | binary (isOr : Bool) (t₁ t₂ : BlockTree N)

namespace BlockTree

variable {N : ℕ}

/-- Boolean evaluation of a `BlockTree`. -/
@[expose] def eval : BlockTree N → BitString N → Bool
  | leaf C, x => C.eval interpretation x
  | unary C t, x => C.eval interpretation (Fin.snoc (α := fun _ => Bool) x (t.eval x))
  | binary isOr t₁ t₂, x => if isOr then t₁.eval x || t₂.eval x else t₁.eval x && t₂.eval x

/-- Total original input leaves across all blocks of a `BlockTree`. -/
@[expose] def origLeaves : BlockTree N → ℕ
  | leaf C => C.leafSize
  | unary C t => C.leafSizeIn ({Fin.last N}ᶜ) + t.origLeaves
  | binary _ t₁ t₂ => t₁.origLeaves + t₂.origLeaves

/-- Number of blocks (both `leaf` and `unary`) in a `BlockTree`. -/
@[expose] def numBlocks : BlockTree N → ℕ
  | leaf _ => 1
  | unary _ t => 1 + t.numBlocks
  | binary _ t₁ t₂ => t₁.numBlocks + t₂.numBlocks

/-- Validity of a `BlockTree` with block leaf cap `B`. -/
@[expose] def IsValid (B : ℕ) : BlockTree N → Prop
  | leaf C => C.leafSize ≤ B
  | unary C t => C.leafSizeIn {Fin.last N} ≤ 1 ∧ C.leafSizeIn ({Fin.last N}ᶜ) ≤ B ∧ t.IsValid B
  | binary _ t₁ t₂ => t₁.IsValid B ∧ t₂.IsValid B

private def potential (B : ℕ) : BlockTree N → ℕ
  | unary C t => B * t.numBlocks + 2 * C.leafSizeIn ({Fin.last N}ᶜ) + 2 * B
  | T => B * T.numBlocks + 2 * B

private def IsDecomp (B : ℕ) (F : Formula signature N) (T : BlockTree N) : Prop :=
  T.IsValid B ∧ (∀ x, T.eval x = F.eval interpretation x) ∧
    T.origLeaves = F.leafSize ∧ potential B T ≤ 4 * F.leafSize

private theorem mul_numBlocks_add_le_potential (B : ℕ) (T : BlockTree N) :
    B * T.numBlocks + B ≤ potential B T := by
  cases T with
  | unary _ t => simp only [numBlocks, potential, Nat.mul_add, mul_one]; omega
  | leaf _ | binary _ _ _ => simp only [potential]; omega

private def mkOp {M : ℕ} (isOr : Bool) (A B : Formula signature M) : Formula signature M :=
  if isOr then A.or B else A.and B

private theorem eval_mkOp {M : ℕ} (isOr : Bool) (A B : Formula signature M)
    (x : BitString M) :
    (mkOp isOr A B).eval interpretation x =
      (if isOr then A.eval interpretation x || B.eval interpretation x
       else A.eval interpretation x && B.eval interpretation x) := by
  cases isOr <;> rfl

private theorem leafSize_mkOp {M : ℕ} (isOr : Bool) (A B : Formula signature M) :
    (mkOp isOr A B).leafSize = A.leafSize + B.leafSize := by
  cases isOr <;> simp only [mkOp, ↓reduceIte, Bool.false_eq_true, leafSize_or, leafSize_and]

private theorem leafSizeIn_mkOp {M : ℕ} (isOr : Bool) (A B : Formula signature M)
    (Y : Finset (Fin M)) :
    (mkOp isOr A B).leafSizeIn Y = A.leafSizeIn Y + B.leafSizeIn Y := by
  cases isOr <;> simp only [mkOp, ↓reduceIte, Bool.false_eq_true, leafSizeIn_or, leafSizeIn_and]

private theorem wrap_props {B : ℕ} {F : Formula signature N} {T : BlockTree N}
    (hV : T.IsValid B) (hE : ∀ x, T.eval x = F.eval interpretation x)
    (hO : T.origLeaves = F.leafSize) :
    (unary (input (Fin.last N)) T).IsValid B ∧
      (∀ x, (unary (input (Fin.last N)) T).eval x = F.eval interpretation x) ∧
      (unary (input (Fin.last N)) T).origLeaves = F.leafSize :=
  ⟨⟨(ite_eq_left_iff.2 fun h => absurd (Finset.mem_singleton_self _) h).le,
    leafSizeIn_compl_last_input ▸ Nat.zero_le B, hV⟩,
   fun x => by rw [eval, eval_input, Fin.snoc_last, hE],
   by simpa only [origLeaves, leafSizeIn_compl_last_input, zero_add] using hO⟩

private theorem exists_unary_decomp {B : ℕ} {F : Formula signature N} {T : BlockTree N}
    (hT : IsDecomp B F T) : ∃ C t, IsDecomp B F (unary C t) := by
  cases T with
  | unary C t => exact ⟨C, t, hT⟩
  | leaf _ | binary _ _ _ =>
    have ⟨hV, hE, hO⟩ := wrap_props hT.1 hT.2.1 hT.2.2.1
    exact ⟨input (Fin.last N), _, hV, hE, hO,
      by simpa only [potential, leafSizeIn_compl_last_input, mul_zero, add_zero] using hT.2.2.2⟩

private theorem isDecomp_mkOp_lift {B : ℕ} (isOr : Bool) {G H : Formula signature N}
    {C : Formula signature (N + 1)} {t : BlockTree N}
    (hV : (unary C t).IsValid B) (hE : ∀ x, (unary C t).eval x = H.eval interpretation x)
    (hO : C.leafSizeIn ({Fin.last N}ᶜ) + t.origLeaves = H.leafSize)
    (hM : G.leafSize + C.leafSizeIn ({Fin.last N}ᶜ) ≤ B)
    (hP : potential B (unary C t) + 2 * G.leafSize ≤ 4 * (G.leafSize + H.leafSize)) :
    IsDecomp B (mkOp isOr G H) (unary (mkOp isOr G.lift C) t) :=
  ⟨⟨by simp only [leafSizeIn_mkOp, leafSizeIn_last_lift, zero_add, hV.1],
    by simpa only [leafSizeIn_mkOp, leafSizeIn_compl_lift] using hM, hV.2.2⟩,
   fun x => by simp only [eval, eval_mkOp, eval_lift, Fin.snoc_castSucc, ← hE x],
   by simp only [origLeaves, leafSizeIn_mkOp, leafSizeIn_compl_lift, leafSize_mkOp, add_assoc, hO],
   by simp only [potential, leafSizeIn_mkOp, leafSizeIn_compl_lift, leafSize_mkOp] at hP ⊢; omega⟩

private theorem decomp_small_big {B : ℕ} (isOr : Bool) {G H : Formula signature N}
    (hG : G.leafSize ≤ B) {TH : BlockTree N} (hTH : IsDecomp B H TH) :
    ∃ T, IsDecomp B (mkOp isOr G H) T := by
  obtain ⟨C, t, hV, hE, hO, hP⟩ := exists_unary_decomp hTH
  by_cases hM : G.leafSize + C.leafSizeIn ({Fin.last N}ᶜ) ≤ B
  · exact ⟨_, isDecomp_mkOp_lift isOr hV hE hO hM (by omega)⟩
  · have ⟨hV', hE', hO'⟩ := wrap_props hV hE hO
    exact ⟨_, isDecomp_mkOp_lift isOr hV' hE' hO'
      (by simpa only [leafSizeIn_compl_last_input, add_zero] using hG)
      (by simp only [potential, numBlocks, leafSizeIn_compl_last_input, Nat.mul_add,
        mul_one] at hP ⊢; omega)⟩

private theorem decomp_binary {B : ℕ} (isOr : Bool) {G H : Formula signature N}
    (ihG : G.leafSize ≤ B ∨ ∃ TG, IsDecomp B G TG)
    (ihH : H.leafSize ≤ B ∨ ∃ TH, IsDecomp B H TH) :
    (mkOp isOr G H).leafSize ≤ B ∨ ∃ T, IsDecomp B (mkOp isOr G H) T := by
  refine if hAll : G.leafSize + H.leafSize ≤ B then Or.inl (by rwa [leafSize_mkOp]) else Or.inr ?_
  rcases ihG with hG | ⟨TG, hTGv, hTGe, hTGo, hTGp⟩ <;>
    rcases ihH with hH | ⟨TH, hTHv, hTHe, hTHo, hTHp⟩
  · exact ⟨binary isOr (leaf G) (leaf H), ⟨hG, hH⟩,
      fun x => (eval_mkOp isOr G H x).symm, (leafSize_mkOp isOr G H).symm,
      by simp only [potential, numBlocks, leafSize_mkOp]; omega⟩
  · exact decomp_small_big isOr hG ⟨hTHv, hTHe, hTHo, hTHp⟩
  · obtain ⟨T, hV, hE, hO, hP⟩ := decomp_small_big isOr hH ⟨hTGv, hTGe, hTGo, hTGp⟩
    exact ⟨T, hV,
      fun x => (hE x).trans (by rw [eval_mkOp, eval_mkOp, Bool.or_comm, Bool.and_comm]),
      by simpa only [leafSize_mkOp, add_comm] using hO,
      by simpa only [leafSize_mkOp, add_comm] using hP⟩
  · refine ⟨binary isOr TG TH, ⟨hTGv, hTHv⟩,
      fun x => by simp only [eval, eval_mkOp, hTGe x, hTHe x],
      by simp only [origLeaves, hTGo, hTHo, leafSize_mkOp], ?_⟩
    have := mul_numBlocks_add_le_potential B TG
    have := mul_numBlocks_add_le_potential B TH
    simp only [potential, numBlocks, leafSize_mkOp, Nat.mul_add]; omega

private theorem decomp_aux (B : ℕ) (hB : 1 ≤ B) (F : Formula signature N) :
    F.leafSize ≤ B ∨ ∃ T, IsDecomp B F T := by
  induction F with
  | input _ => exact Or.inl hB
  | gate op args ih =>
    cases op with
    | const _ => exact Or.inl (Nat.zero_le B)
    | not =>
      refine (gate_not_eq args).symm ▸ (ih 0).imp (leafSize_not _ ▸ ·) fun ⟨TG, hTG⟩ => ?_
      obtain ⟨C, t, hV, hE, hO, hP⟩ := exists_unary_decomp hTG
      exact ⟨unary C.not t,
        ⟨(leafSizeIn_not _ _).trans_le hV.1, (leafSizeIn_not _ _).trans_le hV.2.1, hV.2.2⟩,
        fun x => congrArg (!·) (hE x),
        by simpa only [origLeaves, leafSizeIn_not, leafSize_not] using hO,
        by simpa only [potential, leafSizeIn_not, leafSize_not] using hP⟩
    | and => exact (gate_and_eq args).symm ▸ decomp_binary false (ih 0) (ih 1)
    | or => exact (gate_or_eq args).symm ▸ decomp_binary true (ih 0) (ih 1)

/-- **Block-tree decomposition**: for any `B ≥ 1`, every De Morgan formula `F` decomposes into
a valid `BlockTree` `T` computing the same function with `T.origLeaves = F.leafSize` and
`B * T.numBlocks ≤ 4 * F.leafSize + B`. -/
theorem exists_blockTree_decomp {B : ℕ} (hB : 1 ≤ B) (F : Formula signature N) :
    ∃ T : BlockTree N, T.IsValid B ∧ (∀ x, T.eval x = F.eval interpretation x) ∧
      T.origLeaves = F.leafSize ∧ B * T.numBlocks ≤ 4 * F.leafSize + B := by
  rcases decomp_aux B hB F with hLe | ⟨T, hV, hE, hO, hP⟩
  · exact ⟨leaf F, hLe, fun _ => rfl, rfl, by simp only [numBlocks, mul_one]; omega⟩
  · have := mul_numBlocks_add_le_potential B T
    exact ⟨T, hV, hE, hO, by omega⟩

/-- Sum of restricted formula sizes of ordinary blocks and of both cofactors of unary
blocks. Each connected subtree is charged once. -/
@[expose] noncomputable def restrictedCost (ρ : PartialAssignment (Fin N)) : BlockTree N → ℕ
  | leaf C => formulaSize (C.eval interpretation ∘ ρ.fill)
  | unary C t =>
      formulaSize ((C.substLast (const false)).eval interpretation ∘ ρ.fill) +
        formulaSize ((C.substLast (const true)).eval interpretation ∘ ρ.fill) +
        t.restrictedCost ρ
  | binary _ t₁ t₂ => t₁.restrictedCost ρ + t₂.restrictedCost ρ

/-- Under any partial assignment `ρ`, the formula size of `(T.eval ∘ ρ.fill)` is at most
`T.restrictedCost ρ`. -/
theorem formulaSize_restrict_le_sum {B : ℕ} (T : BlockTree N) (hT : T.IsValid B)
    (ρ : PartialAssignment (Fin N)) :
    formulaSize (T.eval ∘ ρ.fill) ≤ T.restrictedCost ρ := by
  induction T with
  | leaf _ => exact le_rfl
  | unary C t ih =>
    let g (b : Bool) := (C.substLast (const b)).eval interpretation ∘ ρ.fill
    choose F hF hL using fun b => exists_computes_leafSize_eq (g b)
    obtain ⟨H, hH, hHL⟩ := exists_computes_leafSize_eq (t.eval ∘ ρ.fill)
    obtain ⟨p, hp⟩ := lastUnate_eval C hT.1
    refine (formulaSize_le (F := (F p).or ((if p then H.not else H).and (F (!p)))) fun x =>
      ?_).trans ?_
    · have hux := hp (ρ.fill x)
      simp only [eval_or, eval_and, hF _ x, g, comp_apply, eval_substLast, eval_const, eval]
      cases p <;> cases hb : t.eval (ρ.fill x) <;>
        simp only [↓reduceIte, Bool.false_eq_true, eval_not, hH x, comp_apply, hb,
          Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.or_false] at hux ⊢
      all_goals exact sup_of_le_right hux
    · have := ih hT.2.2
      cases p <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true,
        leafSize_or, leafSize_and, leafSize_not, hL, hHL, restrictedCost, g] <;> omega
  | binary isOr t₁ t₂ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hL₁⟩ := exists_computes_leafSize_eq (t₁.eval ∘ ρ.fill)
    obtain ⟨F₂, hF₂, hL₂⟩ := exists_computes_leafSize_eq (t₂.eval ∘ ρ.fill)
    refine (formulaSize_le (F := mkOp isOr F₁ F₂) fun x => by
      simp only [eval_mkOp, comp_apply, eval, hF₁ x, hF₂ x]).trans ?_
    simpa only [leafSize_mkOp, hL₁, hL₂, restrictedCost] using Nat.add_le_add (ih₁ hT.1) (ih₂ hT.2)

end BlockTree

section LimitedIndependence

variable {n : ℕ} {ι Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {d : ℕ} {h : ι → Fin n → Y}

/-- After decoding each hash word to a restriction value, the average size of a restricted
block is the same under a limited-independence hash family and a fully independent family,
provided the block has at most as many leaves as the independence order. -/
private theorem expect_formulaSize_comp_hashFill_eq
    (hh : Probability.IsKWiseIndependentHash d h) (decode : Y → Option Bool)
    (F : Formula signature n) (hF : F.leafSize ≤ d) :
    (𝔼 i, (formulaSize (F.eval interpretation ∘
      PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0)) =
    𝔼 y : Fin n → Y, (formulaSize (F.eval interpretation ∘
      PartialAssignment.fill (fun j => decode (y j))) : ℚ≥0) := by
  let S := Finset.univ.filter fun j : Fin n => 0 < F.leafSizeIn {j}
  have hcard : #S ≤ d :=
    ((Finset.card_eq_sum_ones S).trans_le (Finset.sum_le_sum fun _ hj =>
      (Finset.mem_filter.1 hj).2)).trans ((sum_leafSizeIn_singleton S F).le.trans
        ((leafSizeIn_le_leafSize S F).trans hF))
  have hzero : F.leafSizeIn Sᶜ = 0 :=
    (sum_leafSizeIn_singleton Sᶜ F).symm.trans <| Finset.sum_eq_zero fun j hj =>
      Nat.eq_zero_of_not_pos fun h => Finset.mem_compl.1 hj (Finset.mem_filter.2 ⟨mem_univ j, h⟩)
  let cost (y : Fin n → Y) : ℚ≥0 :=
    formulaSize (F.eval interpretation ∘ PartialAssignment.fill fun j => decode (y j))
  let f (q : S → Y) := cost fun j => if hj : j ∈ S then q ⟨j, hj⟩ else Classical.arbitrary Y
  have heq (y : Fin n → Y) : f (S.restrict y) = cost y :=
    congrArg (fun g => (formulaSize g : ℚ≥0)) <| funext fun z =>
      dependsOn_eval_of_leafSizeIn_eq_zero hzero interpretation fun j hj => by
        simp only [PartialAssignment.fill, not_not.1 (Finset.mem_compl.not.1 hj), ↓reduceDIte,
          Finset.restrict]
  change (𝔼 i, cost (h i)) = 𝔼 y, cost y
  simp_rw [← heq]
  exact (hh.expect_restrict hcard f).trans
    ((Probability.isKWiseIndependentHash_id d).expect_restrict hcard f).symm

/-- Each block in the sum uses at most `d` sampled inputs, so its expected cost can be evaluated
under fully independent sampling. This equality combines those block averages. -/
theorem BlockTree.expect_restrictedCost_comp_hash_eq
    (hh : Probability.IsKWiseIndependentHash d h) (decode : Y → Option Bool)
    (T : BlockTree n) (hT : T.IsValid d) :
    (𝔼 i, (T.restrictedCost (fun j => decode (h i j)) : ℚ≥0)) =
    𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℚ≥0) := by
  induction T with
  | leaf F => exact expect_formulaSize_comp_hashFill_eq hh decode F hT
  | unary F t ih =>
    have he (b) := expect_formulaSize_comp_hashFill_eq hh decode (F.substLast (const b))
      ((leafSize_substLast_const F b).trans_le hT.2.1)
    simp only [restrictedCost, Nat.cast_add, Finset.expect_add_distrib, he, ih hT.2.2]
  | binary _ t₁ t₂ ih₁ ih₂ =>
    simp only [restrictedCost, Nat.cast_add, Finset.expect_add_distrib, ih₁ hT.1, ih₂ hT.2]

/-- Express the expectation of `cost (draw y)` as a fiber sum over all values in `α`. -/
theorem expect_comp_eq_sum_fiber {α Y R : Type*} [Fintype α] [DecidableEq α] [Fintype Y]
    [Semifield R] [CharZero R] (draw : Y → α) (cost : α → R) :
    (𝔼 y, cost (draw y)) = ∑ ρ, (𝔼 y, if draw y = ρ then (1 : R) else 0) * cost ρ := by
  simp_rw [Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_congr rfl fun _ _ => by simp only [boole_mul, Fintype.sum_ite_eq]

/-- Factor the fiber probability of a product-independent decoding map into a coordinate product. -/
theorem expect_decode_fiber_eq_prod {n : ℕ} {Y R : Type*} [Fintype Y]
    [Semifield R] [CharZero R] (decode : Y → Option Bool) (ρ : PartialAssignment (Fin n)) :
    (𝔼 y : Fin n → Y, if (fun j => decode (y j)) = ρ then (1 : R) else 0) =
      ∏ j, (𝔼 y, if decode y = ρ j then (1 : R) else 0) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · cases n with
    | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty,
        eq_iff_true_of_subsingleton, ↓reduceIte, Fintype.expect_const]
    | succ k =>
      have : IsEmpty (Fin (k + 1) → Y) := ⟨fun f => hY.false (f 0)⟩
      simp only [Finset.univ_eq_empty, Finset.expect_empty, Fin.prod_univ_succ, zero_mul]
  · refine (Finset.expect_congr rfl fun _ _ => ?_).trans
      ((Probability.isKWiseIndependentHash_id n).expect_prod
        (Finset.card_univ.trans (Fintype.card_fin n)).le
        (fun j y => if decode y = ρ j then (1 : R) else 0))
    simp only [funext_iff, Finset.prod_boole, Finset.mem_univ, forall_const, id_eq]

private theorem BlockTree.expect_restrictedCost_le_of_independent {n : ℕ} {Y : Type*}
    [Fintype Y] (decode : Y → Option Bool) {c : ℝ} (hc : 0 ≤ c)
    (hind : ∀ G : Formula signature n,
      (𝔼 y : Fin n → Y, (formulaSize (G.eval interpretation ∘
        PartialAssignment.fill (fun j => decode (y j))) : ℝ)) ≤
        c * (G.leafSize : ℝ) + 1)
    (T : BlockTree n) :
    (𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℝ)) ≤
      2 * c * (T.origLeaves : ℝ) + 2 * (T.numBlocks : ℝ) := by
  induction T with
  | leaf F =>
    simp only [restrictedCost, origLeaves, numBlocks, Nat.cast_one, mul_one, two_mul, add_mul]
    exact (hind F).trans (add_le_add (le_add_of_nonneg_left (mul_nonneg hc (Nat.cast_nonneg _)))
      one_le_two)
  | unary F t ih =>
    have hF (b) := leafSize_substLast_const F b ▸ hind (F.substLast (const b))
    simp only [restrictedCost, origLeaves, numBlocks, Nat.cast_add, Nat.cast_one,
      Finset.expect_add_distrib]
    exact (add_le_add (add_le_add (hF false) (hF true)) ih).trans_eq <| by
      rw [add_add_add_comm (c * _) 1, ← two_mul, ← mul_assoc, one_add_one_eq_two,
        add_add_add_comm, ← mul_add, mul_add (2 : ℝ) 1, mul_one]
  | binary _ t₁ t₂ ih₁ ih₂ =>
    simp only [restrictedCost, origLeaves, numBlocks, Nat.cast_add, Finset.expect_add_distrib]
    exact (add_le_add ih₁ ih₂).trans_eq <| by rw [add_add_add_comm, ← mul_add, ← mul_add]

/-- Transfer any independent-sampling block shrinkage bound `c * G.leafSize + 1` through
`BlockTree.exists_blockTree_decomp` to a `d`-wise independent restriction (`1 ≤ d`). -/
theorem expect_formulaSize_comp_hashFill_le_of_independent {n : ℕ} {ι Y : Type*}
    [Fintype ι] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {h : ι → Fin n → Y} {d : ℕ} (hd : 1 ≤ d)
    (hh : Probability.IsKWiseIndependentHash d h) (decode : Y → Option Bool) {c : ℝ}
    (hind : ∀ G : Formula signature n,
      (𝔼 y : Fin n → Y, (formulaSize (G.eval interpretation ∘
        PartialAssignment.fill (fun j => decode (y j))) : ℝ)) ≤
        c * (G.leafSize : ℝ) + 1)
    (f : BooleanFunction n) :
    ((𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0) : ℚ≥0) :
        ℝ) ≤
      (2 * c + 8 / (d : ℝ)) * (formulaSize f : ℝ) + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz (g : BooleanFunction 0) : formulaSize g = 0 :=
      formulaSize_eq_zero_of_dependsOn_empty fun _ _ _ => congrArg g (Subsingleton.elim _ _)
    simp only [hz, Nat.cast_zero, Finset.expect_const_zero, NNRat.cast_zero, mul_zero, zero_add,
      zero_le_two]
  have hc : 0 ≤ c := by
    by_contra! hc_neg
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (-c))
    have h1 : 1 < -(c * k) :=
      mul_comm (k : ℝ) c ▸ mul_neg (k : ℝ) c ▸ (div_lt_iff₀ (neg_pos.2 hc_neg)).1 hk
    have hle := (Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _).trans
      (hind (Formula.orList (List.replicate k (Formula.input ⟨0, hn⟩))))
    simp only [Formula.leafSize_orList, List.map_replicate, Formula.leafSize_input,
      List.sum_replicate, smul_eq_mul, mul_one] at hle
    exact not_lt_of_ge hle ((add_lt_add_right h1 (c * k)).trans_eq (add_neg_cancel _))
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  obtain ⟨T, ht, he, hl, hblocks⟩ := BlockTree.exists_blockTree_decomp hd F
  refine le_trans (b := 2 * c * (formulaSize f : ℝ) + 2 * (T.numBlocks : ℝ)) ?_ ?_
  · have heval : T.eval = f := funext fun x => (he x).trans (hF x)
    refine (NNRat.cast_le.2 ((Finset.expect_le_expect fun i _ =>
      Nat.cast_le.2 (heval ▸ T.formulaSize_restrict_le_sum ht fun j => decode (h i j))).trans_eq
        (T.expect_restrictedCost_comp_hash_eq hh decode ht))).trans ?_
    simpa only [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, NNRat.cast_div,
      NNRat.cast_natCast, hl, hsize] using
      T.expect_restrictedCost_le_of_independent decode hc hind
  · have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
    rw [add_mul, add_assoc]
    refine add_le_add le_rfl ((mul_le_mul_iff_right₀ hdR).1 ?_)
    rw [mul_add, ← mul_assoc (d : ℝ) (8 / d), mul_div_cancel₀ _ hdR.ne']
    have h2 : d * (2 * T.numBlocks) ≤ 8 * formulaSize f + d * 2 := by
      have := Nat.mul_le_mul_left 2 (hsize ▸ hblocks)
      rwa [mul_left_comm, mul_add, ← mul_assoc 2 4, mul_comm 2 d] at this
    exact_mod_cast h2

end LimitedIndependence

end Boolean

end Cslib.Circuits
