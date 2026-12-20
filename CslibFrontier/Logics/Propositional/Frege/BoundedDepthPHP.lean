/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.TreeKEval
public import CslibFrontier.Logics.Propositional.Pigeonhole
import CslibFrontier.Logics.Propositional.Frege.PHPSwitching

/-!
# Exponential lower bounds for bounded-depth Frege proofs of the pigeonhole principle

This module proves the stretched-exponential lower bound
`2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)` for bounded-depth propositional proofs of the pigeonhole
principle `PHP^{n+1}_n` [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996], for both:

1. **Canonical Hilbert–Frege proofs (`Cslib.Logic.PL.Frege.IsProof`)** of bounded alternation depth
   (`Cslib.Logic.PL.Frege.Formula.altDepth φ ≤ d`) refuting
   `(CNF.pigeonhole (n + 1) n).map Clause.toFormula`, lower-bounding the total symbol size
   `Cslib.Logic.PL.Frege.proofSize L`
   (`Cslib.Logic.PL.Frege.two_pow_le_proofSize_of_pigeonhole_refutation` and
   `Cslib.Logic.PL.Frege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`).
2. **Unbounded-fan-in De Morgan `AC⁰`-Frege proofs (`Cslib.Logic.PL.PHP.DMFrege.IsProof`)**
   refuting `(CNF.pigeonhole (n + 1) n).map DMFormula.ofClause`
   (`Cslib.Logic.PL.PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` and
   `Cslib.Logic.PL.PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`).

The proof instantiates the shared `Frege.TreeSystem` / `Frege.TreeKEval` engine
(`CslibFrontier/Logics/Propositional/Frege/TreeKEval.lean`) with `PartialMatching` /
`MatchingTree`, constructs a `k`-evaluation bottom-up across alternation levels `0, 1, ..., d`
using the Pigeonhole Switching Lemma (`Cslib.Logic.PL.PHP.exists_extension_canonTree_height_lt`),
and verifies `TreeSystem.IsValid` for all `PHP^{n+1}_n` clauses.

## Main results

* `Cslib.Logic.PL.PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` and
  `Cslib.Logic.PL.PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`:
  stretched-exponential and superpolynomial lower bounds for unbounded-fan-in `AC⁰`-Frege
  refutations of `PHP^{n+1}_n`.
* `Cslib.Logic.PL.Frege.two_pow_le_proofSize_of_pigeonhole_refutation` and
  `Cslib.Logic.PL.Frege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation`:
  stretched-exponential and superpolynomial lower bounds on `Frege.proofSize` for bounded-depth
  canonical `Frege.IsProof` refutations of `PHP^{n+1}_n`.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
-/

public section

namespace Cslib.Logic.PL.PHP

open Finset Cslib.Logic.PL.Frege

/-! ### `PHP` `TreeSystem` instance -/

private def phpTreeSystem (n : ℕ) :
    TreeSystem (PartialMatching (bipartiteGraph (n + 1) n))
      (MatchingTree (Fin (n + 1) ⊕ₗ Fin n)) where
  extendsRel := PartialMatching.Extends
  extends_refl := PartialMatching.Extends.refl
  extends_trans := PartialMatching.Extends.trans
  freeCount := fun ρ => ρ.freeRight.card
  height := MatchingTree.height
  neg := MatchingTree.neg
  leaf := MatchingTree.leaf
  leaves := MatchingTree.leaves
  height_leaf := MatchingTree.height_leaf
  height_neg := MatchingTree.height_neg
  neg_neg := MatchingTree.neg_neg
  leaves_leaf := MatchingTree.leaves_leaf
  leaves_neg := MatchingTree.leaves_neg
  extends_and_free_sub_le := fun {ρ π T _} hmem => by
    obtain ⟨hExt, hsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hmem
    have h1 := ρ.card_freeRight_add_size
    have h2 := π.card_freeRight_add_size
    exact ⟨hExt, by omega⟩
  exists_mem_leaves_of_height_le := fun {ρ _} hht => by
    have h1 := ρ.card_freeRight_add_size
    exact MatchingTree.exists_mem_leaves_of_height_le (N := n) (by omega)
      fun _ hsz v _ => PartialMatching.exists_free_adj_bipartite (Nat.le_succ n) hsz v
  leaves_of_extends_mem_leaves := MatchingTree.leaves_of_extends_mem_leaves
  exists_mem_leaves_of_mem_leaves_of_extends :=
    MatchingTree.exists_mem_leaves_of_mem_leaves_of_extends

/-! ### Bottom-up `PHP` `k`-evaluation construction and clause validity -/

private def HasLitTrees {n : ℕ}
    (tree : DMFormula (Fin (n + 1) × Fin n) → MatchingTree (Fin (n + 1) ⊕ₗ Fin n)) : Prop :=
  ∀ i j₀, tree (.lit (i, j₀) true) =
    .queryVertex (toLex (Sum.inl i)) fun v => .leaf (decide (v = toLex (Sum.inr j₀)))

private def baseTree (n : ℕ) :
    DMFormula (Fin (n + 1) × Fin n) → MatchingTree (Fin (n + 1) ⊕ₗ Fin n)
  | .lit (i, j₀) true =>
    .queryVertex (toLex (Sum.inl i)) fun v => .leaf (decide (v = toLex (Sum.inr j₀)))
  | .lit (i, j₀) false =>
    (MatchingTree.queryVertex (toLex (Sum.inl i)) fun v =>
      .leaf (decide (v = toLex (Sum.inr j₀)))).neg
  | .or _ => .leaf false
  | .and _ => .leaf true

private theorem baseTree_neg (n : ℕ) (f : DMFormula (Fin (n + 1) × Fin n)) :
    baseTree n f.neg = (baseTree n f).neg := by
  rcases f with ⟨⟨i, j₀⟩, _ | _⟩ | fs | fs <;> simp [baseTree, MatchingTree.neg]

private theorem height_baseTree_lit (n : ℕ) (i : Fin (n + 1)) (j₀ : Fin n) (pos : Bool) :
    (baseTree n (.lit (i, j₀) pos)).height = 1 := by
  cases pos <;> simp [baseTree]

private def mkBaseKEval (n s : ℕ) (hs : 1 ≤ s)
    (𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))) :
    TreeKEval (phpTreeSystem n) s 𝒮 0 where
  ρ := PartialMatching.empty
  tree := baseTree n
  heightLt := fun f _ _ => by
    cases f with
    | lit v pos =>
      rcases v with ⟨i, j₀⟩
      change (baseTree n (.lit (i, j₀) pos)).height < 2 * s
      rw [height_baseTree_lit]
      omega
    | or fs | and fs => simp [phpTreeSystem, baseTree]; omega
  treeNeg := baseTree_neg n
  treeOrNil := rfl
  evalOrIff := fun f _ hdep fs hf τ _ b hleaf => by
    subst hf
    cases fs with
    | nil =>
      simp only [phpTreeSystem, baseTree, MatchingTree.leaves_leaf, List.singleton_inj,
        Prod.mk.injEq, true_and] at hleaf
      subst hleaf
      simp
    | cons _ _ =>
      rw [DMFormula.depth_or_cons] at hdep
      omega

/-- Advance a `PHP` `k`-evaluation by one alternation level using the Pigeonhole Switching Lemma. -/
private theorem stepKEval {n s j k : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (hs : 1 ≤ s) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (E : TreeKEval (phpTreeSystem n) s 𝒮 j) (hlit : HasLitTrees E.tree)
    (hholes : stageBound 64 s (k + 1) ≤ E.ρ.freeRight.card) :
    ∃ E' : TreeKEval (phpTreeSystem n) s 𝒮 (j + 1),
      stageBound 64 s k ≤ E'.ρ.freeRight.card ∧ HasLitTrees E'.tree := by
  set ℓ := stageBound 64 s k
  set Sstage := 𝒮.filter fun f => f.IsNonemptyOr ∧ f.depth = j + 1
  set ℱ := Sstage.image fun f => E.dnfOf PartialMatching.diff f.orChildren
  have hℱwidth : ∀ F ∈ ℱ, ∀ δ ∈ F, δ.size ≤ 2 * s := by
    rintro _ hF _ hδ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hfS, hor, hdep⟩ := Finset.mem_filter.mp hf
    cases f with
    | lit _ _ | and _ => simp [DMFormula.IsNonemptyOr] at hor
    | or fs =>
      dsimp only [DMFormula.orChildren] at hδ
      obtain ⟨g, hg, π, hleaf, rfl⟩ := (E.mem_dnfOf_iff PartialMatching.diff).mp hδ
      have hgdep := DMFormula.depth_lt_of_mem_or hg
      have hht : (E.tree g).height < 2 * s := E.heightLt g (hchild fs hfS g hg) (by omega)
      obtain ⟨hExt, hsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hleaf
      rw [PartialMatching.size_diff hExt]
      omega
  obtain ⟨ρ', hρ'mem, hgood⟩ := exists_extension_canonTree_height_lt hℱwidth
    (Finset.card_image_le.trans_lt ((Finset.card_le_card fun _ hf => by grind).trans_lt hcard))
    (((Nat.le_self_pow (by decide) ℓ).trans
      (Nat.le_mul_of_pos_left _ (by positivity))).trans hholes)
    (by simpa only [stageBound, ← Nat.mul_assoc] using hholes)
  obtain ⟨hρ'Ext, hρ'Sz⟩ := PartialMatching.mem_extensions_iff.mp hρ'mem
  let E' := E.step hneg hρ'Ext (fun fs => canonTree (E.dnfOf PartialMatching.diff fs) ρ')
    (fun f hfS hor hdep => hgood _ (by grind))
    (fun fs τ hτρ' b hleaf => E.evalOrIff_of_dnfTree (consistent := PartialMatching.Consistent)
      hρ'Ext hτρ' hleaf (fun h => (canonTree_leaf_true_iff h).mp rfl)
      (fun h => (canonTree_leaf_false_iff h).mp rfl)
      PartialMatching.extends_of_extends_diff
      fun h1 h2 => PartialMatching.Consistent.of_extends h1
        (PartialMatching.extends_diff_of_extends h2))
  refine ⟨E', (TreeKEval.step_ρ ..).symm ▸ ?_, fun i j₀ => ?_⟩
  · have := ρ'.card_freeRight_add_size
    omega
  · rw [show E'.tree = E.stepTree _ from TreeKEval.step_tree ..]
    simpa [TreeKEval.stepTree] using hlit i j₀

/-- Existence of a full depth-`d` `PHP` `TreeKEval` leaving `≥ 32 * s` free holes. -/
private theorem exists_kEval {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (hs : 1 ≤ s) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (hn : stageBound 64 s d ≤ n) :
    ∃ E : TreeKEval (phpTreeSystem n) s 𝒮 d,
      32 * s ≤ E.ρ.freeRight.card ∧ HasLitTrees E.tree := by
  have haux : ∀ j ≤ d, ∃ E : TreeKEval (phpTreeSystem n) s 𝒮 j,
      stageBound 64 s (d - j) ≤ E.ρ.freeRight.card ∧ HasLitTrees E.tree := by
    intro j hj
    induction j with
    | zero => exact ⟨mkBaseKEval n s hs 𝒮, by simpa [mkBaseKEval] using hn, fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨E, hEholes, hlit⟩ := ih (by omega)
      exact stepKEval hs hneg hchild hcard E hlit (by rwa [show d - (j + 1) + 1 = d - j by omega])
  simpa [stageBound] using haux d le_rfl

private theorem leaves_lit_eq_true {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    (E : TreeKEval (phpTreeSystem n) s 𝒮 d) (hlit : HasLitTrees E.tree)
    {τ : PartialMatching (bipartiteGraph (n + 1) n)} {i : Fin (n + 1)} {j₀ j' : Fin n}
    {pos : Bool}
    (h : τ.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j')))
    (hpos : decide (j' = j₀) = pos) :
    MatchingTree.leaves τ (E.tree (.lit (i, j₀) pos)) = [(τ, true)] := by
  cases pos
  · rw [show DMFormula.lit (i, j₀) false = (DMFormula.lit (i, j₀) true).neg from
      (DMFormula.neg_lit _ true).symm, E.treeNeg]
    change MatchingTree.leaves τ (E.tree (.lit (i, j₀) true)).neg = [(τ, true)]
    simp [MatchingTree.leaves_neg, hlit i j₀, MatchingTree.leaves_queryVertex_matched h, hpos]
  · simp [hlit i j₀, MatchingTree.leaves_queryVertex_matched h, hpos]

private theorem exists_extends_toFun_notMem {n : ℕ}
    {π : PartialMatching (bipartiteGraph (n + 1) n)}
    (i : Fin (n + 1)) (bad : Finset (Fin n)) (hcard : bad.card < π.freeRight.card)
    (hnot : ∀ j ∈ bad, π.toFun (toLex (Sum.inl i)) ≠ some (toLex (Sum.inr j))) :
    ∃ (π' : PartialMatching (bipartiteGraph (n + 1) n)) (j' : Fin n),
      π'.Extends π ∧ π'.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j')) ∧ j' ∉ bad := by
  cases hi : π.toFun (toLex (Sum.inl i)) with
  | some v =>
    obtain ⟨j', rfl⟩ := bipartiteGraph_adj_inl_iff.mp (π.adj hi)
    exact ⟨π, j', .refl π, hi, fun hm => hnot j' hm hi⟩
  | none =>
    obtain ⟨j', hj'⟩ :=
      Finset.sdiff_nonempty.mpr fun hsub => (Finset.card_le_card hsub).not_gt hcard
    obtain ⟨hj'free, hj'bad⟩ := Finset.mem_sdiff.mp hj'
    exact ⟨π.insertEdge _ _ (bipartiteGraph_adj_inl_inr i j') hi
      (PartialMatching.mem_freeRight_iff.mp hj'free), j',
      PartialMatching.extends_insertEdge _ _ _, PartialMatching.insertEdge_toFun_left _ _ _ _,
      hj'bad⟩

private theorem exists_kEval_valid {n d s : ℕ} {𝒮 : Finset (DMFormula (Fin (n + 1) × Fin n))}
    {enc : Clause (Fin (n + 1) × Fin n) → DMFormula (Fin (n + 1) × Fin n)}
    (hs : 1 ≤ s) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (hn : stageBound 64 s d ≤ n)
    (henc : ∀ c l, l ∈ c → DMFormula.lit l.1 l.2 ∈ (enc c).disjuncts) :
    ∃ E : TreeKEval (phpTreeSystem n) s 𝒮 d, 32 * s ≤ (phpTreeSystem n).freeCount E.ρ ∧
      ∀ c ∈ CNF.pigeonhole (n + 1) n, enc c ∈ 𝒮 →
        (phpTreeSystem n).IsValid E.ρ (E.tree (enc c)) := by
  obtain ⟨E, hEholes, hlit⟩ := exists_kEval hs hneg hchild hcard hn
  refine ⟨E, hEholes, fun c hc hγS π b hleaf => ?_⟩
  obtain ⟨hπExt, hπfreeSub⟩ := (phpTreeSystem n).extends_and_free_sub_le hleaf
  have hht := E.heightLt _ hγS (hdepS _ hγS)
  have hfree : 2 ≤ π.freeRight.card := by
    dsimp [phpTreeSystem] at hπfreeSub hht
    omega
  have ⟨π', i, j₀, j', pos, hExt', hij', hpos, hl⟩ :
      ∃ (π' : PartialMatching (bipartiteGraph (n + 1) n)) (i : Fin (n + 1)) (j₀ j' : Fin n)
        (pos : Bool),
        π'.Extends π ∧ π'.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j')) ∧
        decide (j' = j₀) = pos ∧ ((i, j₀), pos) ∈ c := by
    rcases CNF.mem_pigeonhole.mp hc with ⟨i, rfl⟩ | ⟨i, i', j, hii', rfl⟩
    · obtain ⟨π', j, hExt', hij, -⟩ :=
        exists_extends_toFun_notMem (π := π) i ∅ (by simp only [Finset.card_empty]; omega) (by simp)
      exact ⟨π', i, j, j, true, hExt', hij, decide_eq_true rfl,
        List.mem_map_of_mem (List.mem_finRange j)⟩
    · have ⟨i₁, hi₁, hl⟩ : ∃ i₁, π.toFun (toLex (Sum.inl i₁)) ≠ some (toLex (Sum.inr j)) ∧
          ((i₁, j), false) ∈ CNF.holeClause i i' j := by
        by_cases hi : π.toFun (toLex (Sum.inl i)) = some (toLex (Sum.inr j))
        · exact ⟨i', fun h' => hii'.ne (Sum.inl.inj (toLex.injective (π.inj hi h'))),
            by simp [CNF.holeClause]⟩
        · exact ⟨i, hi, by simp [CNF.holeClause]⟩
      obtain ⟨π', j', hExt', hij', hj'⟩ :=
        exists_extends_toFun_notMem (π := π) i₁ {j} (by simp only [Finset.card_singleton]; omega)
          (by simpa using hi₁)
      exact ⟨π', i₁, j, j', false, hExt', hij', decide_eq_false (by simpa using hj'), hl⟩
  exact (E.eval_disjuncts_iff hγS (hdepS _ hγS) (hExt'.trans hπExt)
    (MatchingTree.leaves_of_extends_mem_leaves hleaf hExt')).mpr
    ⟨.lit (i, j₀) pos, henc c _ hl, leaves_lit_eq_true E hlit hij' hpos⟩

/-! ### Unbounded-fan-in De Morgan `AC⁰`-Frege (`DMFrege`) lower bound -/

namespace DMFrege

/-- **Stretched-exponential lower bound for unbounded-fan-in De Morgan `AC⁰`-Frege refutations of
`PHP^{n+1}_n`** [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
every depth-`d` `AC⁰`-Frege refutation `L` of `(CNF.pigeonhole (n + 1) n).map DMFormula.ofClause`
has total symbol size at least `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)`. -/
theorem two_pow_le_proofSize_of_pigeonhole_refutation {n d : ℕ}
    {L : List (DMFormula (Fin (n + 1) × Fin n))}
    (hproof : IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L)
    (href : .or [] ∈ L) (hdepth : ∀ f ∈ L, f.depth ≤ d) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) ≤ proofSize L :=
  two_pow_floor_div_le_of_stageBound (C := 64) (by decide)
    ((DMFormula.subSize_pos (.or [])).trans
      (List.le_sum_of_mem (List.mem_map_of_mem (f := DMFormula.subSize) href)))
    fun _ hs1 hholes =>
      two_pow_le_dmProofSize_of_treeKEval (S := phpTreeSystem n) hproof href hdepth
        fun _ hnegS hchildS hdepS hcardS => by
          simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using
            exists_kEval_valid (enc := DMFormula.ofClause) hs1 hnegS hchildS hdepS hcardS hholes
              fun _ _ hl => List.mem_map_of_mem hl

/-- **Superpolynomial lower bound for bounded-depth `AC⁰`-Frege refutations of `PHP^{n+1}_n`**
[Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
for every fixed depth `d` and polynomial degree `c`, eventually every depth-`d` `AC⁰`-Frege
refutation of `PHP^{n+1}_n` has symbol size strictly greater than `n ^ c`. -/
theorem exists_forall_pow_lt_proofSize_of_pigeonhole_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (Fin (n + 1) × Fin n)),
      IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) → n ^ c < proofSize L := by
  obtain ⟨n₀, -, hdom⟩ := exists_forall_pow_lt_two_pow_floor_div (C := 64) (by decide) d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le (two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdepth)⟩

end DMFrege

end Cslib.Logic.PL.PHP

/-! ### Canonical `Cslib.Logic.PL.Frege` lower bound for `PHP^{n+1}_n` -/

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL.PHP

/-- **Stretched-exponential lower bound for canonical bounded-alternation-depth `Frege`
refutations of `PHP^{n+1}_n`** [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
every `Frege.IsProof` refutation `L` of `(CNF.pigeonhole (n + 1) n).map Clause.toFormula` whose
lines all have alternation depth at most `d` has total symbol size
`proofSize L ≥ 2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)`. -/
theorem two_pow_le_proofSize_of_pigeonhole_refutation {n d : ℕ}
    {L : List (Formula (Fin (n + 1) × Fin n))}
    (hproof : IsProof ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L)
    (href : ⊥ ∈ L) (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) ≤ proofSize L :=
  two_pow_floor_div_le_of_stageBound (C := 64) (by decide)
    ((by simp [Proposition.size] : 1 ≤ (⊥ : Formula (Fin (n + 1) × Fin n)).size).trans
      (List.le_sum_of_mem (List.mem_map_of_mem (f := Proposition.size) href)))
    fun _ hs1 hholes =>
      two_pow_le_fregeProofSize_of_treeKEval (S := phpTreeSystem n) hproof href hdepth
        fun _ hnegS hchildS hdepS hcardS => by
          simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using
            exists_kEval_valid (enc := fun c => (Clause.toFormula c).toDM) hs1 hnegS hchildS hdepS
              hcardS hholes fun c _ hl => by
                rw [Formula.disjuncts_toDM_clause]
                exact List.mem_map_of_mem (List.mem_dedup.mpr hl)

/-- **Superpolynomial lower bound for bounded-alternation-depth canonical `Frege` refutations of
`PHP^{n+1}_n`** [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993]
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] [Fu and Urquhart][FuUrquhart1996]:
for every fixed alternation depth `d` and polynomial degree `c`, eventually every depth-`d` Frege
refutation of `PHP^{n+1}_n` has symbol size strictly greater than `n ^ c`. -/
theorem exists_forall_pow_lt_proofSize_of_pigeonhole_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (Fin (n + 1) × Fin n)),
      IsProof ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L →
      ⊥ ∈ L → (∀ φ ∈ L, Formula.altDepth φ ≤ d) → n ^ c < proofSize L := by
  obtain ⟨n₀, -, hdom⟩ := exists_forall_pow_lt_two_pow_floor_div (C := 64) (by decide) d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le (two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdepth)⟩

end Cslib.Logic.PL.Frege
