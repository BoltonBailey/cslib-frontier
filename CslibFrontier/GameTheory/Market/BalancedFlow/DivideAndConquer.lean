/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.GameTheory.Market.BalancedFlow.Balanced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divide-and-conquer balanced-flow algorithm (`Theorem 5.8`)

Formalizes the batched divide-and-conquer balanced-flow algorithm ([Vazirani2007], Section 5.7.1,
pp. 113–115): `balancedFlowProgram` in `Cslib.FreeM` and **Lemmas 5.6–5.7 / Theorem 5.8**
(`balancedFlowProgram_satisfiesPropertyOne`, outputting a maximum equality flow satisfying
Property 1 in at most `Fintype.card G` max-flow oracle calls).

## References

* [Vazirani2007]
-/

namespace Cslib.GameTheory.Market.LinearFisherMarket

open Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut
open Cslib (FreeM)
open scoped Cslib.GameTheory.Market.LinearFisherMarket

universe u

section DivideAndConquerBalancedFlow

variable {I G : Type u}

/-! ### Uniform buyer-capacity shift via sorted prefixes -/

private theorem exists_take_gt_of_pairwise_ge :
    ∀ {vs : List ℝ}, vs.Pairwise (fun a b => b ≤ a) → ∀ X : ℝ,
      ∃ k ≤ vs.length, (∀ v ∈ vs.take k, X < v) ∧ (∀ v ∈ vs.drop k, v ≤ X)
  | [], _, _ => ⟨0, le_rfl, by simp, by simp⟩
  | a :: tl, hpw, X => by
    rw [List.pairwise_cons] at hpw
    by_cases hXa : X < a
    · obtain ⟨k, hk, htake, hdrop⟩ := exists_take_gt_of_pairwise_ge hpw.2 X
      exact ⟨k + 1, Nat.succ_le_succ hk, fun _ _ => by grind, by simpa using hdrop⟩
    · exact ⟨0, Nat.zero_le _, by simp, fun v hv => (List.mem_cons.1 (by simpa using hv)).elim
        (fun h => by linarith) fun hv' => (hpw.1 v hv').trans (not_lt.1 hXa)⟩

private theorem list_sum_map_sub_const (l : List ℝ) (X : ℝ) :
    (l.map fun v => v - X).sum = l.sum - (l.length : ℝ) * X := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private theorem foldr_max_zero_spec (xs : List ℝ) :
    0 ≤ xs.foldr max 0 ∧ (∀ x ∈ xs, x ≤ xs.foldr max 0) ∧
      (xs.foldr max 0 = 0 ∨ ∃ x ∈ xs, xs.foldr max 0 = x) := by
  induction xs with
  | nil => exact ⟨le_rfl, by simp, Or.inl rfl⟩
  | cons a tl ih =>
    exact ⟨le_max_of_le_right ih.1, fun x hx => (List.mem_cons.1 hx).elim
        (· ▸ le_max_left _ _) fun htl => le_max_of_le_right (ih.2.1 x htl),
      (max_choice a (tl.foldr max 0)).elim (fun h => Or.inr ⟨a, List.mem_cons_self, h⟩) fun h =>
        ih.2.2.elim (fun h0 => Or.inl (h.trans h0))
          fun ⟨x, hx, heq⟩ => Or.inr ⟨x, List.mem_cons_of_mem _ hx, h.trans heq⟩⟩

/-- Uniform capacity shift `X ≥ 0` making `∑ i ∈ B, max 0 (b i - X) = t` via sorted prefixes. -/
private noncomputable def uniformShift (B : Finset I) (b : I → ℝ) (t : ℝ) : ℝ :=
  open scoped Classical in
  let vs := ((B.val.map b).sort (· ≤ ·)).reverse
  ((List.range vs.length).map fun j =>
    ((vs.take (j + 1)).sum - t) / ((j + 1 : ℕ) : ℝ)).foldr max 0

private theorem uniformShift_spec {B : Finset I} {b : I → ℝ} {t : ℝ}
    (hb : ∀ i ∈ B, 0 ≤ b i) (ht0 : 0 ≤ t) (htB : t ≤ ∑ i ∈ B, b i) :
    0 ≤ uniformShift B b t ∧ ∑ i ∈ B, max 0 (b i - uniformShift B b t) = t := by
  classical
  set vs : List ℝ := ((B.val.map b).sort (· ≤ ·)).reverse
  let xs : List ℝ := (List.range vs.length).map fun j =>
    ((vs.take (j + 1)).sum - t) / ((j + 1 : ℕ) : ℝ)
  set X : ℝ := xs.foldr max 0
  change 0 ≤ X ∧ ∑ i ∈ B, max 0 (b i - X) = t
  obtain ⟨hX_nn, hX_ub, hX_att⟩ := foldr_max_zero_spec xs
  have hvs_map_sum : (vs.map fun v => max 0 (v - X)).sum = ∑ i ∈ B, max 0 (b i - X) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe,
      show (vs : Multiset ℝ) = B.val.map b by simp [vs], Multiset.map_map]
    rfl
  refine ⟨hX_nn, le_antisymm ?_ ?_⟩
  · obtain ⟨k, hk_le, htake, hdrop⟩ := exists_take_gt_of_pairwise_ge
      (List.pairwise_reverse.2 (Multiset.pairwise_sort _ (· ≤ ·))) X
    have hdrop0 : ((vs.drop k).map fun v => max 0 (v - X)).sum = 0 :=
      List.sum_eq_zero fun _ hy => let ⟨v, hv, hvy⟩ := List.mem_map.1 hy
        hvy ▸ max_eq_left (sub_nonpos.2 (hdrop v hv))
    rw [← hvs_map_sum, ← List.take_append_drop k vs, List.map_append, List.sum_append,
      List.map_congr_left (g := fun v => v - X) fun v hv =>
        max_eq_right (sub_nonneg.2 (htake v hv).le),
      hdrop0, add_zero, list_sum_map_sub_const, List.length_take_of_le hk_le]
    cases k with
    | zero => simpa using ht0
    | succ j =>
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))).1
        (hX_ub _ (List.mem_map.2 ⟨j, List.mem_range.2 hk_le, rfl⟩))]
  · rcases hX_att with hX0 | ⟨_, hmem, hXeq⟩
    · rw [show X = 0 from hX0]
      exact htB.trans_eq (Finset.sum_congr rfl fun i hi => by simp [max_eq_right (hb i hi)])
    · obtain ⟨j, hj_mem, hfj⟩ := List.mem_map.1 hmem
      have hj_le : j + 1 ≤ vs.length := Nat.succ_le_of_lt (List.mem_range.1 hj_mem)
      have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have ht_eq : t = ((vs.take (j + 1)).map fun v => v - X).sum := by
        rw [list_sum_map_sub_const, List.length_take_of_le hj_le]
        linarith [(div_eq_iff hpos.ne').1 (hfj.trans hXeq.symm)]
      rw [← hvs_map_sum, ← List.take_append_drop (j + 1) vs, List.map_append, List.sum_append]
      linarith [List.sum_le_sum (l := vs.take (j + 1)) fun v _ => le_max_right 0 (v - X),
        List.sum_nonneg (l := (vs.drop (j + 1)).map fun v => max 0 (v - X)) fun _ hy =>
          let ⟨_, _, hvy⟩ := List.mem_map.1 hy
          hvy ▸ le_max_left 0 _]

/-! ### Active pieces, batched level networks, and restriction -/

private structure BipPiece (I G : Type u) where
  goods : Finset G
  buyers : Finset I

section Pieces

variable {a : G → ℝ} {b : I → ℝ} {E : G → I → Prop} {ps : List (BipPiece I G)} {P Q : BipPiece I G}

private def ValidPiece (a : G → ℝ) (b : I → ℝ) (E : G → I → Prop) (P : BipPiece I G) : Prop :=
  P.goods.Nonempty ∧
  (∀ i ∈ P.buyers, ∃ g ∈ P.goods, E g i) ∧
  (∀ S ⊆ P.goods, ∑ g ∈ S, a g ≤ ∑ i ∈ bipNbr P.buyers E S, b i)

private noncomputable def reducedCap (a : G → ℝ) (b : I → ℝ) (P : BipPiece I G) (i : I) : ℝ :=
  max 0 (b i - uniformShift P.buyers b (∑ g ∈ P.goods, a g))

private theorem ValidPiece.uniformShift_spec (ha : ∀ g, 0 ≤ a g) (hb : ∀ i, 0 ≤ b i)
    (hP : ValidPiece a b E P) :
    0 ≤ uniformShift P.buyers b (∑ g ∈ P.goods, a g) ∧
      ∑ i ∈ P.buyers, reducedCap a b P i = ∑ g ∈ P.goods, a g := by
  classical
  exact LinearFisherMarket.uniformShift_spec (fun i _ => hb i) (Finset.sum_nonneg fun g _ => ha g)
    ((hP.2.2 P.goods Finset.Subset.rfl).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hb i))

private noncomputable def batchGoods [DecidableEq G] (ps : List (BipPiece I G)) : Finset G :=
  open scoped Classical in ps.toFinset.biUnion BipPiece.goods

private noncomputable def batchBuyers [DecidableEq I] (ps : List (BipPiece I G)) : Finset I :=
  open scoped Classical in ps.toFinset.biUnion BipPiece.buyers

@[local grind =] private theorem mem_batchGoods [DecidableEq G] {g : G} :
    g ∈ batchGoods ps ↔ ∃ P ∈ ps, g ∈ P.goods := by
  classical simp [batchGoods]

@[local grind =] private theorem mem_batchBuyers [DecidableEq I] {i : I} :
    i ∈ batchBuyers ps ↔ ∃ P ∈ ps, i ∈ P.buyers := by
  classical simp [batchBuyers]

private noncomputable def batchReducedCap [DecidableEq I] (a : G → ℝ) (b : I → ℝ)
    (ps : List (BipPiece I G)) (i : I) : ℝ :=
  match ps.find? (fun P => decide (i ∈ P.buyers)) with
  | some P => reducedCap a b P i
  | none => 0

private theorem batchReducedCap_nonneg [DecidableEq I] (a : G → ℝ) (b : I → ℝ)
    (ps : List (BipPiece I G)) (i : I) : 0 ≤ batchReducedCap a b ps i := by
  unfold batchReducedCap
  cases ps.find? (fun P => decide (i ∈ P.buyers)) <;> [exact le_rfl; exact le_max_left _ _]

private def PairwiseDisjointPieces (ps : List (BipPiece I G)) : Prop :=
  ps.Pairwise fun P Q => Disjoint P.goods Q.goods ∧ Disjoint P.buyers Q.buyers

private theorem PairwiseDisjointPieces.disjoint_of_ne (hdisj : PairwiseDisjointPieces ps)
    (hP : P ∈ ps) (hQ : Q ∈ ps) (hne : P ≠ Q) :
    Disjoint P.goods Q.goods ∧ Disjoint P.buyers Q.buyers := by
  have : Std.Symm fun P Q : BipPiece I G => Disjoint P.goods Q.goods ∧ Disjoint P.buyers Q.buyers :=
    ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  exact hdisj.forall hP hQ hne

private theorem batchReducedCap_eq_of_mem [DecidableEq I] (hdisj : PairwiseDisjointPieces ps)
    (hP : P ∈ ps) {i : I} (hi : i ∈ P.buyers) :
    batchReducedCap a b ps i = reducedCap a b P i := by
  unfold batchReducedCap
  induction ps with
  | nil => simp at hP
  | cons Q tl ih =>
    rw [PairwiseDisjointPieces, List.pairwise_cons] at hdisj
    rw [List.find?_cons]
    rcases List.mem_cons.1 hP with rfl | htl
    · simp [hi]
    · simp only [Finset.disjoint_right.1 (hdisj.1 P htl).2 hi, decide_false]
      exact ih hdisj.2 htl

private def batchEdge (E : G → I → Prop) (ps : List (BipPiece I G)) (g : G) (i : I) : Prop :=
  ∃ P ∈ ps, g ∈ P.goods ∧ i ∈ P.buyers ∧ E g i

private noncomputable def batchCap [DecidableEq I] [DecidableEq G] (a : G → ℝ) (b : I → ℝ)
    (E : G → I → Prop) (ps : List (BipPiece I G)) : FlowVertex I G → FlowVertex I G → ℝ :=
  bipCap (batchGoods ps) (batchBuyers ps) a (batchReducedCap a b ps) (batchEdge E ps)

private theorem batchCap_nonneg [DecidableEq I] [DecidableEq G] (ha : ∀ g, 0 ≤ a g)
    (u v : FlowVertex I G) : 0 ≤ batchCap a b E ps u v :=
  bipCap_nonneg (fun g _ => ha g) (fun i _ => batchReducedCap_nonneg a b ps i) u v

private theorem PairwiseDisjointPieces.eq_of_mem_goods (hdisj : PairwiseDisjointPieces ps)
    (hP : P ∈ ps) (hQ : Q ∈ ps) {g : G} (hgP : g ∈ P.goods) (hgQ : g ∈ Q.goods) : P = Q :=
  by_contra fun hne => Finset.disjoint_left.1 (hdisj.disjoint_of_ne hP hQ hne).1 hgP hgQ

private theorem PairwiseDisjointPieces.eq_of_mem_buyers (hdisj : PairwiseDisjointPieces ps)
    (hP : P ∈ ps) (hQ : Q ∈ ps) {i : I} (hiP : i ∈ P.buyers) (hiQ : i ∈ Q.buyers) : P = Q :=
  by_contra fun hne => Finset.disjoint_left.1 (hdisj.disjoint_of_ne hP hQ hne).2 hiP hiQ

private theorem batchEdge_iff_of_mem_goods (hdisj : PairwiseDisjointPieces ps)
    (hP : P ∈ ps) {g : G} (hg : g ∈ P.goods) (i : I) :
    batchEdge E ps g i ↔ i ∈ P.buyers ∧ E g i :=
  ⟨fun ⟨_, hQ, hgQ, hiQ, hE⟩ => hdisj.eq_of_mem_goods hQ hP hgQ hg ▸ ⟨hiQ, hE⟩,
    fun ⟨hiP, hE⟩ => ⟨P, hP, hg, hiP, hE⟩⟩

private theorem batchEdge_iff_of_mem_buyers (hdisj : PairwiseDisjointPieces ps)
    (hP : P ∈ ps) (g : G) {i : I} (hi : i ∈ P.buyers) :
    batchEdge E ps g i ↔ g ∈ P.goods ∧ E g i :=
  ⟨fun ⟨_, hQ, hgQ, hiQ, hE⟩ => hdisj.eq_of_mem_buyers hQ hP hiQ hi ▸ ⟨hgQ, hE⟩,
    fun ⟨hgP, hE⟩ => ⟨P, hP, hgP, hi, hE⟩⟩

private theorem reflTransGen_restrict {α : Type*} {r r' : α → α → Prop} {U : α → Prop}
    (h : ∀ x y, U x → r x y → U y ∧ r' x y) {x y : α} (hxy : Relation.ReflTransGen r x y)
    (hx : U x) : U y ∧ Relation.ReflTransGen r' x y := by
  induction hxy with
  | refl => exact ⟨hx, .refl⟩
  | tail _ hst ih => exact (h _ _ ih.1 hst).imp_right ih.2.tail

private noncomputable abbrev pieceCap (a : G → ℝ) (b : I → ℝ) (E : G → I → Prop)
    (P : BipPiece I G) : FlowVertex I G → FlowVertex I G → ℝ :=
  bipCap P.goods P.buyers a (reducedCap a b P) E

section Split

variable [DecidableEq I] [DecidableEq G] {S : Finset (FlowVertex I G)}

private noncomputable abbrev leftPiece (E : G → I → Prop)
    (S : Finset (FlowVertex I G)) (P : BipPiece I G) : BipPiece I G :=
  ⟨cutGoods P.goods S, cutBuyers P.buyers S ∩ bipNbr P.buyers E (cutGoods P.goods S)⟩

private noncomputable abbrev rightPiece (S : Finset (FlowVertex I G)) (P : BipPiece I G) :
    BipPiece I G :=
  ⟨P.goods \ cutGoods P.goods S, P.buyers \ cutBuyers P.buyers S⟩

private noncomputable def splitStep (E : G → I → Prop) (S : Finset (FlowVertex I G))
    (P : BipPiece I G) : List (BipPiece I G) :=
  if cutGoods P.goods S = P.goods ∧ cutBuyers P.buyers S = P.buyers then []
  else [leftPiece E S P, rightPiece S P]

private theorem mem_splitStep (hQ : Q ∈ splitStep E S P) :
    ¬ (cutGoods P.goods S = P.goods ∧ cutBuyers P.buyers S = P.buyers) ∧
      (Q = leftPiece E S P ∨ Q = rightPiece S P) := by
  dsimp only [splitStep] at hQ
  split_ifs at hQ with hc
  · simp at hQ
  · simpa [hc] using hQ

private theorem splitStep_sub (hQ : Q ∈ splitStep E S P) :
    Q.goods ⊆ P.goods ∧ Q.buyers ⊆ P.buyers :=
  (mem_splitStep hQ).2.elim
    (fun h => h ▸ ⟨Finset.filter_subset _ _,
      Finset.inter_subset_left.trans (Finset.filter_subset _ _)⟩)
    (fun h => h ▸ ⟨Finset.sdiff_subset, Finset.sdiff_subset⟩)

private theorem pairwiseDisjoint_flatMap_splitStep (hdisj : PairwiseDisjointPieces ps) :
    PairwiseDisjointPieces (ps.flatMap (splitStep E S)) :=
  List.pairwise_flatMap.2 ⟨fun P _ => by
    dsimp only [splitStep]
    split_ifs
    exacts [.nil, List.pairwise_pair.2
      ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff.mono_left Finset.inter_subset_left⟩],
    hdisj.imp_of_mem fun _ _ hPR _ hQ₁ _ hQ₂ =>
      ⟨hPR.1.mono (splitStep_sub hQ₁).1 (splitStep_sub hQ₂).1,
       hPR.2.mono (splitStep_sub hQ₁).2 (splitStep_sub hQ₂).2⟩⟩

private abbrev restrictFlow (P : BipPiece I G) (f : G → I → ℝ) : G → I → ℝ :=
  fun g i => if g ∈ P.goods ∧ i ∈ P.buyers then f g i else 0

private noncomputable abbrev doneFlow (S : Finset (FlowVertex I G)) (ps : List (BipPiece I G))
    (fCur : G → I → ℝ) : G → I → ℝ :=
  open scoped Classical in fun g i =>
    if ∃ R ∈ ps, cutGoods R.goods S = R.goods ∧ cutBuyers R.buyers S = R.buyers ∧
        g ∈ R.goods ∧ i ∈ R.buyers then fCur g i else 0

private theorem restrictFlow_level_eq (hdisj : PairwiseDisjointPieces ps)
    {fNext fCur : G → I → ℝ} (hnn : ∀ g i, 0 ≤ fNext g i)
    (hsupp : ∀ g i, 0 < fNext g i → ∃ Q ∈ ps.flatMap (splitStep E S), g ∈ Q.goods ∧ i ∈ Q.buyers)
    (hP : P ∈ ps) :
    (cutGoods P.goods S = P.goods ∧ cutBuyers P.buyers S = P.buyers →
      restrictFlow P (fun g i => fNext g i + doneFlow S ps fCur g i) = restrictFlow P fCur) ∧
    (¬ (cutGoods P.goods S = P.goods ∧ cutBuyers P.buyers S = P.buyers) →
      restrictFlow P (fun g i => fNext g i + doneFlow S ps fCur g i) = fun g i =>
        restrictFlow (leftPiece E S P) fNext g i + restrictFlow (rightPiece S P) fNext g i) := by
  classical
  have hfNext_supp {g : G} {i : I} (hg : g ∈ P.goods) (hpos : 0 < fNext g i) :
      ∃ Q ∈ splitStep E S P, g ∈ Q.goods ∧ i ∈ Q.buyers := by
    obtain ⟨Q, hQ, hgQ, hiQ⟩ := hsupp g i hpos
    obtain ⟨R, hR, hQR⟩ := List.mem_flatMap.1 hQ
    exact hdisj.eq_of_mem_goods hR hP ((splitStep_sub hQR).1 hgQ) hg ▸ ⟨Q, hQR, hgQ, hiQ⟩
  refine ⟨fun hc => funext₂ fun g i => ?_, fun hc => funext₂ fun g i => ?_⟩
  · by_cases hgi : g ∈ P.goods ∧ i ∈ P.buyers
    · have h0 : fNext g i = 0 := le_antisymm
        (not_lt.1 fun hpos => (mem_splitStep (hfNext_supp hgi.1 hpos).choose_spec.1).1 hc) (hnn g i)
      have hex : ∃ R ∈ ps, cutGoods R.goods S = R.goods ∧ cutBuyers R.buyers S = R.buyers ∧
          g ∈ R.goods ∧ i ∈ R.buyers := ⟨P, hP, hc.1, hc.2, hgi.1, hgi.2⟩
      simp [restrictFlow, doneFlow, hgi, h0, hex]
    · simp [restrictFlow, hgi]
  · by_cases hgi : g ∈ P.goods ∧ i ∈ P.buyers
    · have h0 : doneFlow S ps fCur g i = 0 := ite_eq_right fun ⟨R, hR, h1, h2, hgR, _⟩ =>
        hc (hdisj.eq_of_mem_goods hR hP hgR hgi.1 ▸ ⟨h1, h2⟩)
      rw [restrictFlow, ite_eq_left hgi, h0, add_zero]
      rcases (hnn g i).eq_or_lt with hzero | hpos
      · simp [restrictFlow, ← hzero]
      obtain ⟨Q, hQ, hgQ, hiQ⟩ := hfNext_supp hgi.1 hpos
      rcases (mem_splitStep hQ).2 with rfl | rfl
      · simp [restrictFlow, hgQ, hiQ]
      · simp [restrictFlow, hgQ, hiQ, (Finset.mem_sdiff.1 hgQ).2]
    · have h1 : ¬ (g ∈ (leftPiece E S P).goods ∧ i ∈ (leftPiece E S P).buyers) := by grind
      have h2 : ¬ (g ∈ (rightPiece S P).goods ∧ i ∈ (rightPiece S P).buyers) := by grind
      simp only [restrictFlow, hgi, h1, h2, ↓reduceIte, add_zero]

end Split

variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

private noncomputable abbrev pieceCut (a : G → ℝ) (b : I → ℝ) (E : G → I → Prop)
    (P : BipPiece I G) (F : FlowVertex I G × FlowVertex I G → ℝ) : Finset (FlowVertex I G) :=
  maxMinCut (pieceCap a b E P) F .sink

section BatchRestrict

variable {F : FlowVertex I G × FlowVertex I G → ℝ}

private theorem batch_no_out (hdisj : PairwiseDisjointPieces ps)
    (hF : IsFeasibleRealFlow (batchCap a b E ps) .source .sink F)
    (hP : P ∈ ps) {g : G} (hg : g ∈ P.goods) {i : I} (hi : i ∉ P.buyers) :
    ofRealFlow F g i = 0 :=
  (isBipFlow_ofRealFlow hF).1.eq_zero_of_not_support fun h =>
    hi ((batchEdge_iff_of_mem_goods hdisj hP hg i).1 h.2.2).1

private theorem batch_no_in (hdisj : PairwiseDisjointPieces ps)
    (hF : IsFeasibleRealFlow (batchCap a b E ps) .source .sink F)
    (hP : P ∈ ps) {g : G} (hg : g ∉ P.goods) {i : I} (hi : i ∈ P.buyers) :
    ofRealFlow F g i = 0 :=
  (isBipFlow_ofRealFlow hF).1.eq_zero_of_not_support fun h =>
    hg ((batchEdge_iff_of_mem_buyers hdisj hP g hi).1 h.2.2).1

private theorem restrictFlow_isFeasible (ha : ∀ g, 0 ≤ a g) (hdisj : PairwiseDisjointPieces ps)
    (hF : IsFeasibleRealFlow (batchCap a b E ps) .source .sink F) (hP : P ∈ ps) :
    IsFeasibleRealFlow (pieceCap a b E P) .source .sink
      (toRealFlow (restrictFlow P (ofRealFlow F))) := by
  obtain ⟨hfAll, -, -, -⟩ := isBipFlow_ofRealFlow hF
  have hPgoods : P.goods ⊆ batchGoods ps := fun g hg => by grind
  have hPbuyers : P.buyers ⊆ batchBuyers ps := fun i hi => by grind
  refine isFeasibleRealFlow_toRealFlow (fun g _ => ha g) (fun _ _ => le_max_left _ _)
    ⟨fun g i => by
        dsimp only [restrictFlow]
        split_ifs <;> [exact hfAll.1 g i; exact le_rfl],
      fun g i hpos => ?_,
      fun g hgP => ((Finset.sum_congr rfl fun i hi => by simp [restrictFlow, hgP, hi]).trans_le <|
        Finset.sum_le_sum_of_subset_of_nonneg hPbuyers fun _ _ _ => hfAll.1 g _).trans
        (hfAll.2.2.1 g (hPgoods hgP)),
      fun i hiP => ((Finset.sum_congr rfl fun g hg => by simp [restrictFlow, hg, hiP]).trans_le <|
        Finset.sum_le_sum_of_subset_of_nonneg hPgoods fun _ _ _ => hfAll.1 _ i).trans
        (batchReducedCap_eq_of_mem hdisj hP hiP ▸ hfAll.2.2.2 i (hPbuyers hiP))⟩
  dsimp only [restrictFlow] at hpos
  split_ifs at hpos with hgi
  · exact ⟨hgi.1, hgi.2,
      ((batchEdge_iff_of_mem_goods hdisj hP hgi.1 i).1 (hfAll.2.1 g i hpos).2.2).2⟩
  · exact (lt_irrefl (0 : ℝ) hpos).elim

private theorem restrictFlow_isMaxRealFlow (ha : ∀ g, 0 ≤ a g) (hdisj : PairwiseDisjointPieces ps)
    (hF : IsFeasibleRealFlow (batchCap a b E ps) .source .sink F)
    (hFmax : IsMaxRealFlow (batchCap a b E ps) .source .sink (realNetOut F .source))
    (hP : P ∈ ps) :
    IsMaxRealFlow (pieceCap a b E P) .source .sink
      (realNetOut (toRealFlow (restrictFlow P (ofRealFlow F))) .source) := by
  classical
  obtain ⟨hfAll, -, -, hFval⟩ := isBipFlow_ofRealFlow hF
  have hPgoods : P.goods ⊆ batchGoods ps := fun g hg => by grind
  have hPbuyers : P.buyers ⊆ batchBuyers ps := fun i hi => by grind
  refine ⟨⟨_, restrictFlow_isFeasible ha hdisj hF hP, rfl⟩, ?_⟩
  rintro _ ⟨GP, hGP, rfl⟩
  obtain ⟨hgP, -, -, hGPval⟩ := isBipFlow_ofRealFlow hGP
  let falt : G → I → ℝ := fun g i =>
    if g ∈ P.goods ∧ i ∈ P.buyers then ofRealFlow GP g i else ofRealFlow F g i
  have hfalt_bip : IsBipFlow (batchGoods ps) (batchBuyers ps) a (batchReducedCap a b ps)
      (batchEdge E ps) falt := by
    refine ⟨fun g i => by
        dsimp only [falt]
        split_ifs <;> [exact hgP.1 g i; exact hfAll.1 g i],
      fun g i hpos => by
        dsimp only [falt] at hpos
        split_ifs at hpos with hgi
        · exact ⟨hPgoods hgi.1, hPbuyers hgi.2, ⟨P, hP, hgi.1, hgi.2, (hgP.2.1 g i hpos).2.2⟩⟩
        · exact hfAll.2.1 g i hpos,
      fun g hgA => by
        by_cases hgP' : g ∈ P.goods
        · rw [← Finset.sum_subset hPbuyers fun i _ hiP => by
              simpa only [falt, hgP', hiP, and_false, ↓reduceIte] using
                batch_no_out hdisj hF hP hgP' hiP,
            Finset.sum_congr rfl (g := fun i => ofRealFlow GP g i) fun i hi => by
              simp [falt, hgP', hi]]
          exact hgP.2.2.1 g hgP'
        · exact (Finset.sum_congr rfl fun _ _ => by simp [falt, hgP']).trans_le (hfAll.2.2.1 g hgA),
      fun i hiB => by
        by_cases hiP' : i ∈ P.buyers
        · rw [← Finset.sum_subset hPgoods fun g _ hgP => by
              simpa only [falt, hgP, false_and, ↓reduceIte] using batch_no_in hdisj hF hP hgP hiP',
            Finset.sum_congr rfl (g := fun g => ofRealFlow GP g i) fun g hg => by
              simp [falt, hg, hiP'],
            batchReducedCap_eq_of_mem hdisj hP hiP']
          exact hgP.2.2.2 i hiP'
        · exact (Finset.sum_congr rfl fun _ _ => by simp [falt, hiP']).trans_le (hfAll.2.2.2 i hiB)⟩
  have hFalt_le : realNetOut (toRealFlow falt) .source ≤ realNetOut F .source :=
    hFmax.2 ⟨toRealFlow falt, isFeasibleRealFlow_toRealFlow (fun g _ => ha g)
      (fun i _ => batchReducedCap_nonneg a b ps i) hfalt_bip, rfl⟩
  have hdiff : realNetOut (toRealFlow falt) .source - realNetOut F .source =
      realNetOut GP .source - realNetOut (toRealFlow (restrictFlow P (ofRealFlow F))) .source := by
    rw [realNetOut_toRealFlow, realNetOut_toRealFlow, hFval, ← hfAll.sum_univ, hGPval,
      ← hgP.sum_univ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases hgi : g ∈ P.goods ∧ i ∈ P.buyers
        · simp [falt, restrictFlow, hgi]
        · simp [falt, restrictFlow, hgi, hgP.eq_zero_of_not_support fun h => hgi ⟨h.1, h.2.1⟩]
  linarith

private theorem batch_maxMinCut_eq (ha : ∀ g, 0 ≤ a g) (hdisj : PairwiseDisjointPieces ps)
    (hF : IsFeasibleRealFlow (batchCap a b E ps) .source .sink F)
    (hFmax : IsMaxRealFlow (batchCap a b E ps) .source .sink (realNetOut F .source))
    (hP : P ∈ ps) :
    let FP := toRealFlow (restrictFlow P (ofRealFlow F))
    cutGoods P.goods (maxMinCut (batchCap a b E ps) F .sink) =
        cutGoods P.goods (pieceCut a b E P FP) ∧
      cutBuyers P.buyers (maxMinCut (batchCap a b E ps) F .sink) =
        cutBuyers P.buyers (pieceCut a b E P FP) := by
  classical
  intro FP
  obtain ⟨hfAll, -, hFsink, -⟩ := isBipFlow_ofRealFlow hF
  have hFP_feas := restrictFlow_isFeasible ha hdisj hF hP
  have hFP_max := restrictFlow_isMaxRealFlow ha hdisj hF hFmax hP
  let inP : FlowVertex I G → Prop
    | .good g => g ∈ P.goods
    | .buyer i => i ∈ P.buyers
    | _ => False
  have hFP_sink (i : I) (hi : i ∈ P.buyers) :
      toRealFlow (restrictFlow P (ofRealFlow F)) (.buyer i, .sink) = F (.buyer i, .sink) := by
    rw [toRealFlow, hFsink i]
    exact Finset.sum_congr rfl fun g _ => by
      by_cases hg : g ∈ P.goods <;> simp [restrictFlow, hg, hi, batch_no_in hdisj hF hP]
  have hstep_iff (u : FlowVertex I G) (hu : inP u) (w : FlowVertex I G) (hw : w ≠ .source) :
      (Residual (batchCap a b E ps) F u w ↔ Residual (pieceCap a b E P) FP u w) ∧
        (Residual (batchCap a b E ps) F u w → w = .sink ∨ inP w) := by
    cases u with
    | source | sink => exact False.elim hu
    | good g =>
      change g ∈ P.goods at hu
      dsimp only [batchCap, pieceCap]
      rw [residual_bipCap_good_iff (fun _ _ => ha _) (fun _ _ => batchReducedCap_nonneg a b ps _)
          hF hw,
        residual_bipCap_good_iff (b := reducedCap a b P) (fun _ _ => ha _)
          (fun _ _ => le_max_left _ _) hFP_feas hw]
      exact ⟨exists_congr fun i => and_congr_right fun _ => by
          simp only [hu, batchEdge_iff_of_mem_goods hdisj hP hu i]
          grind,
        fun ⟨i, hw, _, _, hE⟩ => Or.inr (hw ▸ ((batchEdge_iff_of_mem_goods hdisj hP hu i).1 hE).1)⟩
    | buyer i =>
      change i ∈ P.buyers at hu
      dsimp only [batchCap, pieceCap]
      rw [residual_bipCap_buyer_iff hF, residual_bipCap_buyer_iff hFP_feas]
      refine ⟨or_congr (by simp [hu, mem_batchBuyers.2 ⟨P, hP, hu⟩,
          batchReducedCap_eq_of_mem hdisj hP hu, hFP_sink i hu])
        (exists_congr fun g => and_congr_right fun _ => by
          simp only [ofRealFlow, toRealFlow, restrictFlow, hu, and_true]
          by_cases hg : g ∈ P.goods
          · simp [hg]
          · simp [hg, show F (.good g, .buyer i) = 0 from batch_no_in hdisj hF hP hg hu]),
        fun h => h.elim (fun ⟨hw, _⟩ => Or.inl hw) fun ⟨g, hw, hpos⟩ =>
          Or.inr (hw ▸ ((batchEdge_iff_of_mem_buyers hdisj hP g hu).1 (hfAll.2.1 g i hpos).2.2).1)⟩
  have htrans {R₁ R₂ : FlowVertex I G → FlowVertex I G → Prop}
      (hno : ¬ Relation.ReflTransGen R₁ .source .sink)
      (hstep : ∀ u, inP u → ∀ w, w ≠ .source → R₁ u w → (w = .sink ∨ inP w) ∧ R₂ u w)
      {v : FlowVertex I G} (hv : Relation.ReflTransGen R₁ v .sink) (hvP : inP v) :
      Relation.ReflTransGen R₂ v .sink := by
    induction hv using Relation.ReflTransGen.head_induction_on with
    | refl => exact False.elim hvP
    | @head u w huw hws ih =>
      obtain ⟨rfl | hwP, h2⟩ := hstep u hvP w (fun h => hno (h ▸ hws)) huw
      exacts [.single h2, .head h2 (ih hwP)]
  have hreach_iff (v : FlowVertex I G) (hv : inP v) :
      Relation.ReflTransGen (Residual (batchCap a b E ps) F) v .sink ↔
        Relation.ReflTransGen (Residual (pieceCap a b E P) FP) v .sink :=
    ⟨fun h => htrans (not_resReachable_of_isMaxRealFlow hF hFmax (by simp))
        (fun u hu w hw hr => ⟨(hstep_iff u hu w hw).2 hr, (hstep_iff u hu w hw).1.1 hr⟩) h hv,
      fun h => htrans (not_resReachable_of_isMaxRealFlow hFP_feas hFP_max (by simp))
        (fun u hu w hw hr => ⟨(hstep_iff u hu w hw).2 ((hstep_iff u hu w hw).1.2 hr),
          (hstep_iff u hu w hw).1.2 hr⟩) h hv⟩
  exact ⟨Finset.ext fun g => by
      simpa only [mem_cutGoods, mem_maxMinCut] using
        and_congr_right fun hg => not_congr (hreach_iff (.good g) hg),
    Finset.ext fun i => by
      simpa only [mem_cutBuyers, mem_maxMinCut] using
        and_congr_right fun hi => not_congr (hreach_iff (.buyer i) hi)⟩

end BatchRestrict

/-! ### Piece-level balancedness and Lemmas 5.6–5.7 -/

private def IsPieceBalanced (a : G → ℝ) (b : I → ℝ) (E : G → I → Prop)
    (P : BipPiece I G) (f : G → I → ℝ) : Prop :=
  IsBipFlow P.goods P.buyers a b E f ∧
  (∀ g ∈ P.goods, ∑ i ∈ P.buyers, f g i = a g) ∧
  ∀ j ∈ P.buyers, ∀ i ∈ P.buyers,
    b j - ∑ g ∈ P.goods, f g j < b i - ∑ g ∈ P.goods, f g i →
    ¬ Relation.ReflTransGen (fun u v => ∃ g ∈ P.goods, 0 < f g u ∧ E g v) j i

section PieceCases

variable {F' : FlowVertex I G × FlowVertex I G → ℝ}

private theorem isPieceBalanced_case1 (ha : ∀ g, 0 ≤ a g) (hb : ∀ i, 0 ≤ b i)
    (hP : ValidPiece a b E P) (hF' : IsFeasibleRealFlow (pieceCap a b E P) .source .sink F')
    (hF'max : IsMaxRealFlow (pieceCap a b E P) .source .sink (realNetOut F' .source))
    (hA : cutGoods P.goods (pieceCut a b E P F') = P.goods)
    (hB : cutBuyers P.buyers (pieceCut a b E P F') = P.buyers) :
    IsPieceBalanced a b E P (ofRealFlow F') := by
  classical
  set X := uniformShift P.buyers b (∑ g ∈ P.goods, a g)
  have hX := hP.uniformShift_spec ha hb
  obtain ⟨hf'_bip, -, -, hF'val⟩ := isBipFlow_ofRealFlow hF'
  have hval_eq : ∑ g ∈ P.goods, ∑ i ∈ P.buyers, ofRealFlow F' g i = ∑ g ∈ P.goods, a g := by
    obtain ⟨hs, ht, hmc, hnc⟩ := maxMinCut_bipCap_spec (b := reducedCap a b P)
      (fun g _ => ha g) (fun _ _ => le_max_left _ _) hF' hF'max
    have hcw := cutWeight_bipCap_of_no_cross (a := a) (b := reducedCap a b P) hs ht hnc
    rw [hA, hB, Finset.sdiff_self, Finset.sum_empty, zero_add] at hcw
    rw [← hF'val, WithTop.coe_injective (((isMaxRealFlow_minRealCutBetween
      (bipCap_nonneg (A := P.goods) (B := P.buyers) (a := a) (b := reducedCap a b P) (E := E)
        (fun g _ => ha g) (fun _ _ => le_max_left _ _)) (by simp)).mp hF'max).trans hmc.symm),
      hcw, hX.2]
  have hsatB := (Finset.sum_eq_sum_iff_of_le hf'_bip.2.2.2).1
    (by rw [Finset.sum_comm, hval_eq, hX.2])
  refine ⟨⟨hf'_bip.1, hf'_bip.2.1, hf'_bip.2.2.1, fun i hi =>
      (hf'_bip.2.2.2 i hi).trans (max_le (hb i) (by linarith [hX.1]))⟩,
    (Finset.sum_eq_sum_iff_of_le hf'_bip.2.2.1).1 hval_eq, fun j hj i hi hsurp hreach => ?_⟩
  have hsurp_eq (k : I) (hk : k ∈ P.buyers) :
      b k - ∑ g ∈ P.goods, ofRealFlow F' g k = min (b k) X := by
    rw [hsatB k hk, reducedCap]
    rcases le_total (b k) X with h | h
    · rw [max_eq_left (sub_nonpos.2 h), sub_zero, min_eq_left h]
    · rw [max_eq_right (sub_nonneg.2 h), min_eq_right h]
      ring
  rw [hsurp_eq j hj, hsurp_eq i hi] at hsurp
  have hbj_lt : b j < X := not_le.1 fun h =>
    (min_le_right (b i) X).not_gt (by rwa [min_eq_right h] at hsurp)
  have hfj_zero := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => hf'_bip.1 g j).1
    (by rw [hsatB j hj, reducedCap, max_eq_left (sub_nonpos.2 hbj_lt.le)])
  rcases hreach.cases_head with rfl | ⟨_, ⟨g, hgP, hpos, -⟩, -⟩
  exacts [lt_irrefl _ hsurp, hpos.ne' (hfj_zero g hgP)]

private theorem case2_subpieces_valid (ha : ∀ g, 0 ≤ a g) (hb : ∀ i, 0 ≤ b i)
    (hP : ValidPiece a b E P) (hF' : IsFeasibleRealFlow (pieceCap a b E P) .source .sink F')
    (hF'max : IsMaxRealFlow (pieceCap a b E P) .source .sink (realNetOut F' .source))
    (hcase2 : ¬ (cutGoods P.goods (pieceCut a b E P F') = P.goods ∧
      cutBuyers P.buyers (pieceCut a b E P F') = P.buyers)) :
    let S := pieceCut a b E P F'
    ValidPiece a b E (leftPiece E S P) ∧ ValidPiece a b E (rightPiece S P) ∧
      (cutGoods P.goods S).card < P.goods.card ∧
      (P.goods \ cutGoods P.goods S).card < P.goods.card := by
  classical
  intro S
  set A₁ := cutGoods P.goods S
  set B₁ := cutBuyers P.buyers S
  have hX := hP.uniformShift_spec ha hb
  have hred_nn (i : I) : 0 ≤ reducedCap a b P i := le_max_left _ _
  have hred_le (i : I) : reducedCap a b P i ≤ b i := max_le (hb i) (by linarith [hX.1])
  obtain ⟨hsS, htS, hmc, hnc⟩ :=
    maxMinCut_bipCap_spec (fun g _ => ha g) (fun i _ => hred_nn i) hF' hF'max
  have hA₁_sub : A₁ ⊆ P.goods := Finset.filter_subset _ _
  have hA₂_ne : (P.goods \ A₁).Nonempty := Finset.sdiff_nonempty.2 fun hPA₁ => by
    obtain ⟨i, hi⟩ : (P.buyers \ B₁).Nonempty := Finset.sdiff_nonempty.2 fun h =>
      hcase2 ⟨hA₁_sub.antisymm hPA₁, (Finset.filter_subset _ _).antisymm h⟩
    obtain ⟨g, hg, hE⟩ := hP.2.1 i (Finset.mem_sdiff.1 hi).1
    exact hnc g (hPA₁ hg) i hi hE
  have hA₁_ne : A₁.Nonempty := Finset.nonempty_of_ne_empty fun h => by
    have hlt := maxMinCut_bipCap_add_lt (b := reducedCap a b P) (fun g _ => ha g)
      (fun i _ => hred_nn i) hF' hF'max (K := P.goods \ A₁) (L := P.buyers \ B₁)
      subset_rfl subset_rfl (by simp [B₁, S]) (Or.inl hA₂_ne)
    have hA₂ : ∑ g ∈ P.goods \ A₁, a g = ∑ g ∈ P.goods, a g := by rw [h, Finset.sdiff_empty]
    have hB₂ : ∑ i ∈ P.buyers \ B₁, reducedCap a b P i ≤ ∑ i ∈ P.buyers, reducedCap a b P i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ => hred_nn i
    linarith [hX.2]
  have hP₁ : ValidPiece a b E (leftPiece E S P) :=
    ⟨hA₁_ne, fun _ hi => (mem_bipNbr.1 (Finset.mem_inter.1 hi).2).2, fun T hT =>
      (hP.2.2 T (hT.trans hA₁_sub)).trans <| Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => by grind) fun i _ _ => hb i⟩
  have hP₂ : ValidPiece a b E (rightPiece S P) :=
    ⟨hA₂_ne, fun i hi => let ⟨g, hg, hE⟩ := hP.2.1 i (Finset.mem_sdiff.1 hi).1
        ⟨g, by grind, hE⟩,
      fun T hT => ((minCut_bipCap_add_le (fun g _ => ha g) (fun i _ => hred_nn i) hsS htS hmc hT
        (fun _ hi => (mem_bipNbr.1 hi).1) fun g hg i hi => by grind).2).trans
        (Finset.sum_le_sum fun i _ => hred_le i)⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hA₁_sub
  exact ⟨hP₁, hP₂, Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_left hA₂_ne.card_pos) hcard,
    Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right hA₁_ne.card_pos) hcard⟩

/-- **Lemma 5.7 (source side)**: buyers of `B₁` have surplus `≤ X` under `f₁`. -/
private theorem case2_surplus_le_shift (ha : ∀ g, 0 ≤ a g)
    (hF' : IsFeasibleRealFlow (pieceCap a b E P) .source .sink F')
    (hF'max : IsMaxRealFlow (pieceCap a b E P) .source .sink (realNetOut F' .source))
    {f₁ : G → I → ℝ} (hf₁bal : IsPieceBalanced a b E (leftPiece E (pieceCut a b E P F') P) f₁)
    {i₀ : I} (hi₀ : i₀ ∈ cutBuyers P.buyers (pieceCut a b E P F')) :
    b i₀ - ∑ g ∈ cutGoods P.goods (pieceCut a b E P F'), f₁ g i₀ ≤
      uniformShift P.buyers b (∑ g ∈ P.goods, a g) := by
  classical
  set A₁ := cutGoods P.goods (pieceCut a b E P F')
  set B₁ := cutBuyers P.buyers (pieceCut a b E P F')
  obtain ⟨hf₁, hf₁sat, hf₁P⟩ := hf₁bal
  obtain ⟨hsS, htS, hmc, -⟩ :=
    maxMinCut_bipCap_spec (fun g _ => ha g) (fun _ _ => le_max_left _ _) hF' hF'max
  refine (Finset.le_sup' (fun i => b i - ∑ g ∈ A₁, f₁ g i) hi₀).trans (not_lt.1 fun hXM => ?_)
  set M := B₁.sup' ⟨i₀, hi₀⟩ fun i => b i - ∑ g ∈ A₁, f₁ g i
  set H := B₁.filter fun i => b i - ∑ g ∈ A₁, f₁ g i = M
  set J := A₁.filter fun g => ∃ i ∈ H, E g i
  have hH_ne : H.Nonempty :=
    let ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' ⟨i₀, hi₀⟩ fun i => b i - ∑ g ∈ A₁, f₁ g i
    ⟨i, Finset.mem_filter.2 ⟨hi, h.symm⟩⟩
  have hout (g : G) (hg : g ∈ J) (i : I) (hpos : 0 < f₁ g i) : i ∈ H := by
    obtain ⟨hgA₁, i', hi'H, hE⟩ := Finset.mem_filter.1 hg
    obtain ⟨hi'B₁, hi'M⟩ := Finset.mem_filter.1 hi'H
    have hiP₁ := (hf₁.2.1 g i hpos).2.1
    have hiB₁ := (Finset.mem_inter.1 hiP₁).1
    refine Finset.mem_filter.2 ⟨hiB₁, not_not.1 fun hne => hf₁P i hiP₁ i' (by grind)
      (hi'M ▸ (Finset.le_sup' (fun i => b i - ∑ g ∈ A₁, f₁ g i) hiB₁).lt_of_ne hne)
      (.single ⟨g, hgA₁, hpos, hE⟩)⟩
  have hspent : ∑ i ∈ H, ∑ g ∈ A₁, f₁ g i = ∑ g ∈ J, a g := by
    rw [hf₁.sum_spent_eq_of_closed (Finset.filter_subset _ _) (fun g hg i hi hpos =>
      Finset.mem_filter.2 ⟨hg, i, hi, (hf₁.2.1 g i hpos).2.2⟩) hout]
    exact Finset.sum_congr rfl fun g hg => hf₁sat g (Finset.mem_filter.1 hg).1
  have hcut := minCut_bipCap_sub_le (b := reducedCap a b P) (fun g _ => ha g)
    (fun _ _ => le_max_left _ _) hsS htS hmc (J := J) (H := H)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) fun g hg i hi hE =>
      (Finset.mem_sdiff.1 hg).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hg).1, i, hi, hE⟩)
  have hlt : ∑ i ∈ H, ∑ g ∈ A₁, f₁ g i < ∑ i ∈ H, reducedCap a b P i :=
    Finset.sum_lt_sum_of_nonempty hH_ne fun i hi => by
      have hge : b i - uniformShift P.buyers b (∑ g ∈ P.goods, a g) ≤ reducedCap a b P i :=
        le_max_right _ _
      linarith [(Finset.mem_filter.1 hi).2]
  linarith

/-- **Lemma 5.7 (sink side)**: buyers of `B₂` have surplus `> X` under `f₂`. -/
private theorem case2_shift_lt_surplus (ha : ∀ g, 0 ≤ a g)
    (hF' : IsFeasibleRealFlow (pieceCap a b E P) .source .sink F')
    (hF'max : IsMaxRealFlow (pieceCap a b E P) .source .sink (realNetOut F' .source))
    {f₂ : G → I → ℝ} (hf₂bal : IsPieceBalanced a b E (rightPiece (pieceCut a b E P F') P) f₂)
    {j₀ : I} (hj₀ : j₀ ∈ P.buyers \ cutBuyers P.buyers (pieceCut a b E P F')) :
    uniformShift P.buyers b (∑ g ∈ P.goods, a g) <
      b j₀ - ∑ g ∈ P.goods \ cutGoods P.goods (pieceCut a b E P F'), f₂ g j₀ := by
  classical
  set A₂ := P.goods \ cutGoods P.goods (pieceCut a b E P F')
  set B₂ := P.buyers \ cutBuyers P.buyers (pieceCut a b E P F')
  set X := uniformShift P.buyers b (∑ g ∈ P.goods, a g)
  obtain ⟨hf₂, hf₂sat, hf₂P⟩ := hf₂bal
  have hup_lt {K L} (hK : K ⊆ A₂) (hL : L ⊆ B₂) (hKL : ∀ g ∈ K, ∀ i ∈ B₂ \ L, ¬ E g i)
      (hne : K.Nonempty ∨ L.Nonempty) :=
    maxMinCut_bipCap_add_lt (b := reducedCap a b P) (fun g _ => ha g)
      (fun _ _ => le_max_left _ _) hF' hF'max hK hL hKL hne
  have hred₂ {j : I} (hj : j ∈ B₂) : reducedCap a b P j = b j - X :=
    max_eq_right ((lt_max_iff.1 (by
      simpa only [Finset.sum_empty, Finset.sum_singleton, reducedCap] using
        hup_lt (Finset.empty_subset _) (Finset.singleton_subset_iff.2 hj)
          (by simp) (Or.inr (Finset.singleton_nonempty j)) : 0 < max 0 (b j - X))).resolve_left
      (lt_irrefl 0)).le
  refine (not_le.1 fun hmX => ?_).trans_le (Finset.inf'_le (fun j => b j - ∑ g ∈ A₂, f₂ g j) hj₀)
  set m := B₂.inf' ⟨j₀, hj₀⟩ fun j => b j - ∑ g ∈ A₂, f₂ g j
  set L := B₂.filter fun j => b j - ∑ g ∈ A₂, f₂ g j = m
  set K := A₂.filter fun g => ∃ j ∈ L, 0 < f₂ g j
  have hL_ne : L.Nonempty :=
    let ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' ⟨j₀, hj₀⟩ fun j => b j - ∑ g ∈ A₂, f₂ g j
    ⟨j, Finset.mem_filter.2 ⟨hj, h.symm⟩⟩
  have hK (g : G) (hg : g ∈ K) (j : I) (hj : j ∈ B₂ \ L) : ¬ E g j := fun hE => by
    obtain ⟨hgA₂, i, hiL, hpos⟩ := Finset.mem_filter.1 hg
    obtain ⟨hjB₂, hjL⟩ := Finset.mem_sdiff.1 hj
    exact hf₂P i (Finset.mem_filter.1 hiL).1 j hjB₂
      ((Finset.mem_filter.1 hiL).2 ▸
        (Finset.inf'_le (fun j => b j - ∑ g ∈ A₂, f₂ g j) hjB₂).lt_of_ne
        fun h => hjL (Finset.mem_filter.2 ⟨hjB₂, h.symm⟩)) (.single ⟨g, hgA₂, hpos, hE⟩)
  have hspent : ∑ j ∈ L, ∑ g ∈ A₂, f₂ g j = ∑ g ∈ K, a g := by
    rw [hf₂.sum_spent_eq_of_closed (J := K) (Finset.filter_subset _ _)
      (fun g hg j hj hpos => Finset.mem_filter.2 ⟨hg, j, hj, hpos⟩) fun g hg j hpos =>
        not_not.1 fun hjL => hK g hg j (Finset.mem_sdiff.2 ⟨(hf₂.2.1 g j hpos).2.1, hjL⟩)
          (hf₂.2.1 g j hpos).2.2]
    exact Finset.sum_congr rfl fun g hg => hf₂sat g (Finset.mem_filter.1 hg).1
  have hcut := hup_lt (Finset.filter_subset _ _) (Finset.filter_subset _ _) hK (Or.inr hL_ne)
  have hle : ∑ j ∈ L, reducedCap a b P j ≤ ∑ j ∈ L, ∑ g ∈ A₂, f₂ g j :=
    Finset.sum_le_sum fun j hj => by
      linarith [hred₂ (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2]
  linarith

/-- **Lemma 5.6**: combining piece-balanced flows on `leftPiece` and `rightPiece` yields a
piece-balanced flow on `P`. -/
private theorem case2_combine_balanced (ha : ∀ g, 0 ≤ a g) (hb : ∀ i, 0 ≤ b i)
    (hF' : IsFeasibleRealFlow (pieceCap a b E P) .source .sink F')
    (hF'max : IsMaxRealFlow (pieceCap a b E P) .source .sink (realNetOut F' .source))
    {f₁ f₂ : G → I → ℝ}
    (hf₁bal : IsPieceBalanced a b E (leftPiece E (pieceCut a b E P F') P) f₁)
    (hf₂bal : IsPieceBalanced a b E (rightPiece (pieceCut a b E P F') P) f₂) :
    IsPieceBalanced a b E P (fun g i => f₁ g i + f₂ g i) := by
  classical
  set S := pieceCut a b E P F'
  set A₁ := cutGoods P.goods S
  set B₁ := cutBuyers P.buyers S
  set A₂ := P.goods \ A₁
  set B₂ := P.buyers \ B₁
  set P₁ := leftPiece E S P
  obtain ⟨-, -, -, hnc⟩ :=
    maxMinCut_bipCap_spec (fun g _ => ha g) (fun _ _ => le_max_left _ _) hF' hF'max
  have ⟨hf₁, hf₁sat, hf₁P⟩ := hf₁bal
  have ⟨hf₂, hf₂sat, hf₂P⟩ := hf₂bal
  have hspent₁ {i : I} (hi : i ∈ B₁) : ∑ g ∈ P.goods, (f₁ g i + f₂ g i) = ∑ g ∈ A₁, f₁ g i := by
    rw [Finset.sum_add_distrib, Finset.sum_eq_zero fun g _ =>
      hf₂.eq_zero_of_notMem_buyers g (by grind), add_zero,
      hf₁.sum_goods_of_subset (Finset.filter_subset _ _)]
  have hspent₂ {i : I} (hi : i ∈ B₂) : ∑ g ∈ P.goods, (f₁ g i + f₂ g i) = ∑ g ∈ A₂, f₂ g i := by
    rw [Finset.sum_add_distrib, Finset.sum_eq_zero fun g _ =>
      hf₁.eq_zero_of_notMem_buyers g (by grind), zero_add,
      hf₂.sum_goods_of_subset Finset.sdiff_subset]
  have hsat (g : G) (hg : g ∈ P.goods) : ∑ i ∈ P.buyers, (f₁ g i + f₂ g i) = a g := by
    rw [Finset.sum_add_distrib, hf₁.sum_buyers_of_subset (fun _ hi => by grind),
      hf₂.sum_buyers_of_subset Finset.sdiff_subset]
    by_cases hg₁ : g ∈ A₁
    · rw [Finset.sum_eq_zero fun i _ => hf₂.eq_zero_of_notMem_goods (by grind) i, add_zero,
        hf₁sat g hg₁]
    · rw [Finset.sum_eq_zero fun i _ => hf₁.eq_zero_of_notMem_goods hg₁ i, zero_add,
        hf₂sat g (by grind)]
  have hnotB₂ {k : I} (hk : k ∈ P.buyers) (hk₂ : k ∉ B₂) : k ∈ B₁ :=
    not_not.1 fun hk₁ => hk₂ (Finset.mem_sdiff.2 ⟨hk, hk₁⟩)
  have hf_bip : IsBipFlow P.goods P.buyers a b E fun g i => f₁ g i + f₂ g i :=
    ⟨fun g i => add_nonneg (hf₁.1 g i) (hf₂.1 g i), fun g i hpos =>
      (hf₁.1 g i).lt_or_eq.elim
        (fun h =>
          let ⟨_, _, hE⟩ := hf₁.2.1 g i h
          ⟨by grind, by grind, hE⟩)
        (fun h =>
          let ⟨_, _, hE⟩ := hf₂.2.1 g i (by linarith)
          ⟨by grind, by grind, hE⟩),
      fun g hg => (hsat g hg).le, fun i hi => by
        by_cases hi₂ : i ∈ B₂
        · exact hspent₂ hi₂ ▸ hf₂.2.2.2 i hi₂
        · rw [hspent₁ (hnotB₂ hi hi₂)]
          exact if hi₁ : i ∈ P₁.buyers then hf₁.2.2.2 i hi₁
            else by
              rw [Finset.sum_eq_zero fun g _ => hf₁.eq_zero_of_notMem_buyers g hi₁]
              exact hb i⟩
  refine ⟨hf_bip, hsat, fun j hj i hi hsurp hreach => ?_⟩
  have hstep₁ (u v : I) (hu : u ∉ B₂) (h : ∃ g ∈ P.goods, 0 < f₁ g u + f₂ g u ∧ E g v) :
      v ∉ B₂ ∧ ∃ g ∈ A₁, 0 < f₁ g u ∧ E g v := by
    obtain ⟨g, -, hpos, hE⟩ := h
    rw [hf₂.eq_zero_of_notMem_buyers g hu, add_zero] at hpos
    exact ⟨(hnc g (hf₁.2.1 g u hpos).1 v · hE), g, (hf₁.2.1 g u hpos).1, hpos, hE⟩
  by_cases hj₂ : j ∈ B₂
  · have hi₂ : i ∈ B₂ := not_not.1 fun hi₂ => by
      have hi₁ := hnotB₂ hi hi₂
      rw [hspent₁ hi₁, hspent₂ hj₂] at hsurp
      linarith [case2_surplus_le_shift ha hF' hF'max hf₁bal hi₁,
        case2_shift_lt_surplus ha hF' hF'max hf₂bal hj₂]
    obtain ⟨-, hreach₂⟩ := reflTransGen_restrict
      (r' := fun x y => ∃ g ∈ A₂, 0 < f₂ g y ∧ E g x) (fun x y hx h => by
        have hy : y ∈ B₂ := not_not.1 fun hy => (hstep₁ y x hy h).1 hx
        obtain ⟨g, -, hpos, hE⟩ := h
        dsimp only at hpos
        rw [hf₁.eq_zero_of_notMem_buyers g fun h1 => (Finset.mem_sdiff.1 hy).2
          (Finset.mem_inter.1 h1).1, zero_add] at hpos
        exact ⟨hy, g, (hf₂.2.1 g y hpos).1, hpos, hE⟩) (Relation.reflTransGen_swap.2 hreach) hi₂
    exact hf₂P j hj₂ i hi₂ (hspent₂ hj₂ ▸ hspent₂ hi₂ ▸ hsurp)
      (Relation.reflTransGen_swap.1 hreach₂)
  · obtain ⟨hi₂, hreach₁⟩ := reflTransGen_restrict hstep₁ hreach hj₂
    have hjP₁ : j ∈ P₁.buyers := hreach₁.cases_head.elim (fun h => absurd (h ▸ hsurp) (lt_irrefl _))
      fun ⟨_, ⟨g, _, hpos, _⟩, _⟩ => (hf₁.2.1 g j hpos).2.1
    have hiP₁ : i ∈ P₁.buyers := hreach₁.cases_tail.elim (· ▸ hjP₁) fun ⟨_, _, g, hg, _, hE⟩ =>
      Finset.mem_inter.2 ⟨hnotB₂ hi hi₂, mem_bipNbr.2 ⟨hi, g, hg, hE⟩⟩
    exact hf₁P j hjP₁ i hiP₁
      (hspent₁ (hnotB₂ hj hj₂) ▸ hspent₁ (hnotB₂ hi hi₂) ▸ hsurp) hreach₁

end PieceCases

/-! ### Batched recursion and Theorem 5.8 -/

private noncomputable def balancedFlowLoop (a : G → ℝ) (b : I → ℝ) (E : G → I → Prop) :
    ℕ → List (BipPiece I G) → FreeM (MaxFlowQuery I G) (G → I → ℝ)
  | 0, _ => pure 0
  | _, [] => pure 0
  | k + 1, ps => do
      let W := batchCap a b E ps
      let F ← FreeM.lift (.maxFlow W)
      let S := maxMinCut W F .sink
      let fNext ← balancedFlowLoop a b E k (ps.flatMap (splitStep E S))
      pure fun g i => fNext g i + doneFlow S ps (ofRealFlow F) g i

private theorem balancedFlowLoop_spec {a : G → ℝ} {b : I → ℝ} {E : G → I → Prop}
    (ha : ∀ g, 0 ≤ a g) (hb : ∀ i, 0 ≤ b i)
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    ∀ (k : ℕ) (ps : List (BipPiece I G)),
      PairwiseDisjointPieces ps →
      (∀ P ∈ ps, ValidPiece a b E P ∧ P.goods.card ≤ k) →
      let f := (balancedFlowLoop a b E k ps).eval oracle
      (balancedFlowLoop a b E k ps).countQueries oracle ≤ k ∧
      (∀ g i, 0 ≤ f g i) ∧
      (∀ g i, 0 < f g i → ∃ P ∈ ps, g ∈ P.goods ∧ i ∈ P.buyers) ∧
      ∀ P ∈ ps, IsPieceBalanced a b E P (restrictFlow P f) := by
  classical
  intro k
  induction k with
  | zero =>
    intro ps _ hvalid
    obtain rfl : ps = [] := List.eq_nil_iff_forall_not_mem.2 fun P hP => by
      have := Finset.card_pos.2 (hvalid P hP).1.1
      have := (hvalid P hP).2
      omega
    simp [balancedFlowLoop]
  | succ k ih =>
    intro ps hdisj hvalid
    cases ps with
    | nil => simp [balancedFlowLoop]
    | cons P₀ tl =>
      let ps' := P₀ :: tl
      set W := batchCap a b E ps'
      set F := oracle (.maxFlow W)
      obtain ⟨hF, hFmax⟩ := horacle W (batchCap_nonneg ha)
      set S := maxMinCut W F .sink
      let nextPs := ps'.flatMap (splitStep E S)
      have hnext_valid : ∀ Q ∈ nextPs, ValidPiece a b E Q ∧ Q.goods.card ≤ k := fun Q hQ => by
        obtain ⟨P, hP, hQP⟩ := List.mem_flatMap.1 hQ
        obtain ⟨hc, hQ'⟩ := mem_splitStep hQP
        obtain ⟨hcutG, hcutB⟩ := batch_maxMinCut_eq ha hdisj hF hFmax hP
        obtain ⟨hP₁_v, hP₂_v, hlt₁, hlt₂⟩ := case2_subpieces_valid ha hb (hvalid P hP).1
          (restrictFlow_isFeasible ha hdisj hF hP) (restrictFlow_isMaxRealFlow ha hdisj hF hFmax hP)
          (by rwa [← hcutG, ← hcutB])
        simp only [leftPiece, rightPiece, ← hcutG, ← hcutB] at hP₁_v hP₂_v hlt₁ hlt₂
        rcases hQ' with rfl | rfl
        exacts [⟨hP₁_v, Nat.le_of_lt_succ (hlt₁.trans_le (hvalid P hP).2)⟩,
          ⟨hP₂_v, Nat.le_of_lt_succ (hlt₂.trans_le (hvalid P hP).2)⟩]
      obtain ⟨hih_q, hih_nn, hih_supp, hih_bal⟩ :=
        ih nextPs (pairwiseDisjoint_flatMap_splitStep hdisj) hnext_valid
      set fNext := (balancedFlowLoop a b E k nextPs).eval oracle
      simp only [balancedFlowLoop, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure,
        FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.countQueries_pure, add_zero]
      change 1 + (balancedFlowLoop a b E k nextPs).countQueries oracle ≤ k + 1 ∧
        (∀ g i, 0 ≤ fNext g i + doneFlow S ps' (ofRealFlow F) g i) ∧
        (∀ g i, 0 < fNext g i + doneFlow S ps' (ofRealFlow F) g i →
          ∃ P ∈ ps', g ∈ P.goods ∧ i ∈ P.buyers) ∧
        ∀ P ∈ ps', IsPieceBalanced a b E P
          (restrictFlow P fun g i => fNext g i + doneFlow S ps' (ofRealFlow F) g i)
      refine ⟨by omega, fun g i => add_nonneg (hih_nn g i) (by
          dsimp only [doneFlow]
          split_ifs <;> [exact hF.1 _ _; exact le_rfl]),
        fun g i hpos => ?_, fun P hP => ?_⟩
      · by_cases hex : ∃ P ∈ ps', cutGoods P.goods S = P.goods ∧
            cutBuyers P.buyers S = P.buyers ∧ g ∈ P.goods ∧ i ∈ P.buyers
        · obtain ⟨P, hP, _, _, hgP, hiP⟩ := hex
          exact ⟨P, hP, hgP, hiP⟩
        · obtain ⟨Q, hQ, hgQ, hiQ⟩ := hih_supp g i (by simpa [doneFlow, hex] using hpos)
          obtain ⟨P, hP, hQP⟩ := List.mem_flatMap.1 hQ
          exact ⟨P, hP, (splitStep_sub hQP).1 hgQ, (splitStep_sub hQP).2 hiQ⟩
      · obtain ⟨hcutG, hcutB⟩ := batch_maxMinCut_eq ha hdisj hF hFmax hP
        have hFP_feas := restrictFlow_isFeasible ha hdisj hF hP
        have hFP_max := restrictFlow_isMaxRealFlow ha hdisj hF hFmax hP
        obtain ⟨hcase1_eq, hcase2_eq⟩ := restrictFlow_level_eq hdisj hih_nn hih_supp hP
        by_cases hc : cutGoods P.goods S = P.goods ∧ cutBuyers P.buyers S = P.buyers
        · rw [hcase1_eq hc]
          exact isPieceBalanced_case1 ha hb (hvalid P hP).1 hFP_feas hFP_max
            (hcutG.symm.trans hc.1) (hcutB.symm.trans hc.2)
        · rw [hcase2_eq hc]
          have hmem (Q) (hQ : Q ∈ splitStep E S P) := hih_bal Q (List.mem_flatMap.2 ⟨P, hP, hQ⟩)
          exact case2_combine_balanced ha hb hFP_feas hFP_max
            (by simpa only [leftPiece, ← hcutG, ← hcutB] using
              hmem (leftPiece E S P) (by simp [splitStep, hc]))
            (by simpa only [rightPiece, ← hcutG, ← hcutB] using
              hmem (rightPiece S P) (by simp [splitStep, hc]))

end Pieces

public section

variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- **Divide-and-conquer balanced-flow program** ([Vazirani2007], Section 5.7.1, pp. 113–115):
runs `balancedFlowLoop` for at most `Fintype.card G` max-flow oracle queries on `N(p)`, computing
each active piece's uniform buyer-capacity shift explicitly from its sorted buyer capacities. -/
noncomputable def balancedFlowProgram (M : LinearFisherMarket I G) (p : G → ℝ) :
    FreeM (MaxFlowQuery I G) (G → I → ℝ) :=
  if (Finset.univ : Finset G).Nonempty then
    balancedFlowLoop (fun g => p g * M.supply g) M.budget (fun g i => M.IsEqualityEdge p i g)
      (Fintype.card G) [⟨Finset.univ, M.buyerNeighborhood p Finset.univ⟩]
  else pure 0

/-- **Lemmas 5.6–5.7 / Theorem 5.8 (Property 1 output)**: when `N(p)` satisfies the Invariant at
nonnegative prices `p`, `M.balancedFlowProgram p` evaluated with any valid max-flow oracle outputs
a maximum equality flow satisfying Property 1 (`M.SatisfiesPropertyOne p f`) while making at most
`Fintype.card G` max-flow oracle calls. -/
theorem balancedFlowProgram_satisfiesPropertyOne {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 ≤ p g) (hinv : M.SatisfiesInvariant p)
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    let f := (M.balancedFlowProgram p).eval oracle
    M.IsMaxEqualityFlow p f ∧
      M.SatisfiesPropertyOne p f ∧
      (M.balancedFlowProgram p).countQueries oracle ≤ Fintype.card G := by
  classical
  dsimp only [balancedFlowProgram]
  split_ifs with hG
  · let P₀ : BipPiece I G := ⟨Finset.univ, M.buyerNeighborhood p Finset.univ⟩
    obtain ⟨hq, hf_nn, hf_supp, hbal_all⟩ := balancedFlowLoop_spec
      (fun g => mul_nonneg (hp g) (M.supply_nonneg g)) M.budget_nonneg horacle
      (Fintype.card G) [P₀] (by simp [PairwiseDisjointPieces]) fun P hP => by
        rw [List.mem_singleton.1 hP]
        exact ⟨⟨hG, fun _ hi => (mem_buyerNeighborhood.1 hi).imp fun g ⟨_, hE⟩ =>
            ⟨Finset.mem_univ g, hE⟩,
          fun S _ => (bipNbr_sub_eq_buyerNeighborhood (M := M) (p := p)
              (Finset.subset_univ S)).symm ▸
            (satisfiesInvariant_iff hp).1 hinv S⟩, by simp [P₀]⟩
    set f := (balancedFlowLoop (fun g => p g * M.supply g) M.budget
      (fun g i => M.IsEqualityEdge p i g) (Fintype.card G) [P₀]).eval oracle
    have hf_eq : restrictFlow P₀ f = f := funext₂ fun g i => by
      by_cases hi : i ∈ P₀.buyers
      · simp [restrictFlow, P₀, hi]
      · simp only [restrictFlow, P₀, Finset.mem_univ, hi, and_false, ↓reduceIte]
        exact (le_antisymm (not_lt.1 fun hpos => by
          obtain ⟨_, hQ, _, hiQ⟩ := hf_supp g i hpos
          exact hi (List.mem_singleton.1 hQ ▸ hiQ)) (hf_nn g i)).symm
    have hPB := hf_eq ▸ hbal_all P₀ List.mem_cons_self
    have hf_max : M.IsMaxEqualityFlow p f :=
      ⟨⟨hPB.1.1, fun g i hpos => (hPB.1.2.1 g i hpos).2.2,
          fun g => (hPB.1.sum_buyers_of_subset (Finset.subset_univ _) g).trans_le
            (hPB.2.1 g (Finset.mem_univ g)).le,
          fun i => if hi : i ∈ P₀.buyers then hPB.1.2.2.2 i hi
            else by
              rw [Finset.sum_eq_zero fun g _ => hPB.1.eq_zero_of_notMem_buyers g hi]
              exact M.budget_nonneg i⟩,
        fun f' hf' => (Finset.sum_le_sum fun g _ => hf'.2.2.1 g).trans_eq (Finset.sum_congr rfl
          fun g _ => (hPB.2.1 g (Finset.mem_univ g)).symm.trans
            (hPB.1.sum_buyers_of_subset (Finset.subset_univ _) g).symm)⟩
    refine ⟨hf_max, fun j i hsurp hreach => ?_, hq⟩
    have hne : j ≠ i := fun h => lt_irrefl _ (h ▸ hsurp)
    have hj_in : j ∈ P₀.buyers := hreach.cases_head.elim (absurd · hne)
      fun ⟨_, ⟨g, hpos, _⟩, _⟩ => (hPB.1.2.1 g j hpos).2.1
    have hi_in : i ∈ P₀.buyers := hreach.cases_tail.elim (absurd · hne.symm)
      fun ⟨_, _, g, _, hE⟩ => mem_buyerNeighborhood.2 ⟨g, Finset.mem_univ g, hE⟩
    exact hPB.2.2 j hj_in i hi_in hsurp (by simpa [P₀, ResidualReachable] using hreach)
  · have : IsEmpty G := ⟨fun g => hG ⟨g, Finset.mem_univ g⟩⟩
    have hf0 : M.IsEqualityFlow p 0 :=
      ⟨fun _ _ => le_rfl, fun _ _ h => (lt_irrefl (0 : ℝ) h).elim,
        fun g => isEmptyElim g, fun i => by simp [M.budget_nonneg i]⟩
    exact ⟨⟨hf0, fun _ _ => by simp [flowValue]⟩,
      fun _ _ hsurp hreach => hreach.cases_head.elim (fun h => lt_irrefl _ (h ▸ hsurp))
        fun ⟨_, ⟨g, _⟩, _⟩ => isEmptyElim g, by simp⟩

end

end DivideAndConquerBalancedFlow

end Cslib.GameTheory.Market.LinearFisherMarket
