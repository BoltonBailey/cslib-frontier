/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Logics.Propositional.CountingPrinciple
public import CslibFrontier.Logics.Propositional.Frege.PHPSwitching
public import CslibFrontier.Logics.Propositional.Frege.TreeKEval
import CslibFrontier.Logics.Propositional.Frege.TseitinUpperBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stretched-exponential `AC⁰`-Frege lower bound and polynomial `Frege` upper bound for `Count₂`

This module formalizes the Ajtai (1990) / Beame–Impagliazzo–Krajíček–Pitassi–Pudlák (1994/1996)
unconditional separation between bounded-depth `AC⁰`-Frege and ordinary non-extended `Frege` on the
odd-set `MOD₂` Counting Principle `Count₂(2n + 1)` (`Cslib.Logic.PL.CNF.countTwo (2 * n + 1)`)
[Ajtai1990], [BeameEtAl1996]. The bounded-depth lower bound is stretched-exponential in `n` and the
`Frege` upper bound is polynomial, so no polynomially bounded translation exists:

1. **`Count₂` Switching Lemma (`exists_extension_canonTree_height_lt`):**
   - Instantiates the shared `PartialMatching` / `MatchingTree` / `canonTree` Razborov switching
     engine (`CslibFrontier/Logics/Propositional/Frege/PHPSwitching.lean`) on the complete graph
     `⊤ : SimpleGraph (Fin (2 * n + 1))` with free-neighbor degree bounds `d₁ = d₂ = 2 * ℓ` and
     free-edge bound `M = ℓ * (2 * ℓ + 1)`, collapsing `< 2 ^ s` disjunctions of width `≤ r` to
     height `< 2 * s` whenever `ℓ ≤ n - ρ₀.size` and `128 * r * ℓ ^ 4 ≤ n - ρ₀.size`.
2. **Stretched-exponential bounded-depth `DMFrege` and `Frege` lower bounds:**
   - Building a depth-`d` `MatchingTree` `k`-evaluation bottom-up over the shared
     `Cslib.Logic.PL.Frege.TreeKEval` engine with stage budget `Frege.stageBound 256` proves
     `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256) ≤ Frege.proofSize L` for every
     canonical `Frege.IsProof` refutation of `Count₂(2n + 1)` of alternation depth `≤ d` when
     `256 ^ (2 * 4 ^ d) ≤ n` (`Frege.two_pow_le_symbolSize_of_countTwo_refutation`), together with
     the matching unbounded-fan-in `DMFrege` lower bound
     (`CountTwo.DMFrege.two_pow_le_proofSize_of_countTwo_refutation`).
3. **Polynomial-size non-extended `Frege` upper bound and superpolynomial separation:**
   - Balanced masked disjunction trees `maskedOr` agree with balanced masked XOR trees
     (`CslibFrontier/Logics/Propositional/Frege/TseitinUpperBound.lean`) on every vertex's
     incident edges by pairwise disjointness (`atMostOneClause`), and `atLeastOneClause` forces
     every vertex's masked XOR tree to `⊤`. Folding the `2n + 1` vertex parity equations yields
     polynomial total-symbol-size pure `Frege` refutations
     (`Frege.exists_isProof_symbolSize_countTwo`) and proves that no polynomially bounded function
     simulates ordinary `Frege` in depth-`d` `Frege` on `Count₂`
     (`Frege.not_exists_polynomiallyBounded_bdFrege_simulates_countTwo`).

## Main definitions

* `Cslib.Logic.PL.CountTwo.DMFrege.countTwoHypotheses`: unbounded-fan-in De Morgan `Count₂`
  clauses.
* `Cslib.Logic.PL.Frege.countTwoFregeSizeBound`: explicit polynomial symbol-size upper bound for
  ordinary `Frege` refutations of `Count₂(2n + 1)`.

## Main results

* `Cslib.Logic.PL.CountTwo.exists_extension_canonTree_height_lt`: Ajtai / BIKPP `Count₂`
  Switching Lemma on `PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))`.
* `Cslib.Logic.PL.CountTwo.DMFrege.two_pow_le_proofSize_of_countTwo_refutation`,
  `Cslib.Logic.PL.Frege.two_pow_le_symbolSize_of_countTwo_refutation`: unconditional
  `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256)` lower bounds for bounded-depth `DMFrege` and Hilbert
  `Frege` refutations of `Count₂(2n + 1)`.
* `Cslib.Logic.PL.Frege.exists_isProof_symbolSize_countTwo`: polynomial total-symbol-size
  ordinary `Frege` refutations of `Count₂(2n + 1)`.
* `Cslib.Logic.PL.Frege.not_exists_polynomiallyBounded_bdFrege_simulates_countTwo`: unconditional
  superpolynomial separation of `Frege` from `AC⁰`-Frege on `Count₂`.

## References

* [M. Ajtai, *Parity and the Pigeonhole Principle*][Ajtai1990]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
-/

public section

namespace Cslib.Logic.PL.CountTwo

open Finset Cslib.Logic.PL Cslib.Logic.PL.PHP

/-! ### Part 1: Complete-graph `K_{2n+1}` instantiation and `Count₂` Switching Lemma -/

private theorem card_free_and_size_le {n : ℕ}
    (ρ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))) :
    ρ.free.card = 2 * (n - ρ.size) + 1 ∧ ρ.size ≤ n := by
  have h := ρ.card_free_add_two_mul_size
  rw [Fintype.card_fin] at h
  omega

private theorem exists_free_ne {n : ℕ}
    {ρ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))}
    (hsz : ρ.size < n) (v : Fin (2 * n + 1)) :
    ∃ u, (⊤ : SimpleGraph (Fin (2 * n + 1))).Adj v u ∧ ρ.toFun u = none := by
  have hcard : 3 ≤ ρ.free.card := by
    have := (card_free_and_size_le ρ).1
    omega
  have hpos : 0 < (ρ.free.erase v).card := by
    have := Finset.card_sub_one_le_card_erase (s := ρ.free) (a := v)
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hu
  exact ⟨u, hne.symm, PartialMatching.mem_free_iff.mp hmem⟩

private theorem card_freeNeighbors_top_le {n ℓ : ℕ}
    {ρ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))}
    (hfree : ρ.free.card = 2 * ℓ + 1) {v : Fin (2 * n + 1)} (hv : ρ.toFun v = none) :
    (ρ.freeNeighbors v).card ≤ 2 * ℓ := by
  have hsub : ρ.freeNeighbors v ⊆ ρ.free.erase v := fun u hu => by
    obtain ⟨hadj, hnone⟩ := PartialMatching.mem_freeNeighbors_iff.mp hu
    exact Finset.mem_erase.mpr ⟨hadj.ne', PartialMatching.mem_free_iff.mpr hnone⟩
  simpa [Finset.card_erase_of_mem (PartialMatching.mem_free_iff.mpr hv), hfree] using
    Finset.card_le_card hsub

private theorem card_freeEdges_top {n ℓ : ℕ}
    {ρ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))}
    (hfree : ρ.free.card = 2 * ℓ + 1) :
    ρ.freeEdges.card = ℓ * (2 * ℓ + 1) := by
  have hsplit : ρ.free.offDiag = ρ.freeEdges ∪ ρ.freeEdges.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [mem_offDiag, mem_union, mem_image, Prod.exists, Prod.swap_prod_mk,
      PartialMatching.mem_free_iff, PartialMatching.mem_freeEdges_iff, SimpleGraph.top_adj]
    grind
  have hdisj : Disjoint ρ.freeEdges (ρ.freeEdges.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h₁ h₂
    simp only [mem_image, Prod.exists, Prod.swap_prod_mk,
      PartialMatching.mem_freeEdges_iff] at h₁ h₂
    grind
  have hcard := congrArg Finset.card hsplit
  rw [Finset.offDiag_card, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective, hfree] at hcard
  have hmul : 2 * (ℓ * (2 * ℓ + 1)) + (2 * ℓ + 1) = (2 * ℓ + 1) * (2 * ℓ + 1) := by ring
  omega

/-- **Ajtai / BIKPP `Count₂` Switching Lemma**: for a family `ℱ` of `< 2 ^ s` disjunctions of
partial matchings of size `≤ r` on the complete graph `K_{2n+1}`, when `ℓ ≤ n - ρ₀.size` and
`128 * r * ℓ ^ 4 ≤ n - ρ₀.size`, there exists `ρ ∈ ρ₀.extensions n ℓ` collapsing every
`canonTree F ρ` to height `< 2 * s`. -/
theorem exists_extension_canonTree_height_lt {n : ℕ}
    {ρ₀ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))} {ℓ s r : ℕ}
    {ℱ : Finset (List (PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))))}
    (hℱwidth : ∀ F ∈ ℱ, ∀ π ∈ F, π.size ≤ r) (hℱcard : ℱ.card < 2 ^ s)
    (hℓ : ℓ ≤ n - ρ₀.size) (hparam : 128 * r * ℓ ^ 4 ≤ n - ρ₀.size) :
    ∃ ρ ∈ ρ₀.extensions n ℓ, ∀ F ∈ ℱ, (canonTree F ρ).height < 2 * s := by
  have hρ₀le : ρ₀.size ≤ n := (card_free_and_size_le ρ₀).2
  have hℓn : ℓ ≤ n := by omega
  have hne : (ρ₀.extensionsOfSize (n - ℓ)).Nonempty :=
    PartialMatching.extensionsOfSize_nonempty (by omega) fun τ hτ => by
      have hpos : 0 < τ.free.card := by
        have := (card_free_and_size_le τ).1
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      obtain ⟨v, hadj, hv⟩ := exists_free_ne (by omega : τ.size < n) u
      exact ⟨u, v, hadj, PartialMatching.mem_free_iff.mp hu, hv⟩
  have hfreeOf : ∀ ρ ∈ ρ₀.extensionsOfSize (n - ℓ), ρ.free.card = 2 * ℓ + 1 := fun ρ hρ => by
    have hsz := (PartialMatching.mem_extensionsOfSize_iff.mp hρ).2
    have hf := (card_free_and_size_le ρ).1
    omega
  have hdeg : ∀ ρ ∈ ρ₀.extensionsOfSize (n - ℓ), ∀ e ∈ ρ.freeEdges,
      (ρ.freeNeighbors e.1).card ≤ 2 * ℓ ∧ (ρ.freeNeighbors e.2).card ≤ 2 * ℓ := fun ρ hρ e he => by
    obtain ⟨-, -, hu, hv⟩ := PartialMatching.mem_freeEdges_iff.mp he
    exact ⟨card_freeNeighbors_top_le (hfreeOf ρ hρ) hu,
      card_freeNeighbors_top_le (hfreeOf ρ hρ) hv⟩
  have hM : ∀ ρ ∈ ρ₀.extensionsOfSize (n - ℓ), ρ.freeEdges.card ≤ ℓ * (2 * ℓ + 1) :=
    fun ρ hρ => (card_freeEdges_top (hfreeOf ρ hρ)).le
  have hbound : 4 * r * (2 * ℓ) * (2 * ℓ) * (ℓ * (2 * ℓ + 1)) ≤ n - ℓ - ρ₀.size + 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
    · simp
    have h64 : 4 * r * (2 * ℓ) * (2 * ℓ) * (ℓ * (2 * ℓ + 1)) ≤ 64 * r * ℓ ^ 4 := by
      have h4 : 2 * ℓ + 1 ≤ 4 * ℓ := by omega
      calc 4 * r * (2 * ℓ) * (2 * ℓ) * (ℓ * (2 * ℓ + 1))
          = 16 * r * ℓ ^ 3 * (2 * ℓ + 1) := by ring
        _ ≤ 16 * r * ℓ ^ 3 * (4 * ℓ) := Nat.mul_le_mul_left _ h4
        _ = 64 * r * ℓ ^ 4 := by ring
    have hℓ64 : ℓ ≤ 64 * r * ℓ ^ 4 :=
      (le_self_pow₀ hℓ1 (by decide)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have h128 : 128 * r * ℓ ^ 4 = 2 * (64 * r * ℓ ^ 4) := by ring
    omega
  rw [ρ₀.extensions_eq_extensionsOfSize hℓn]
  exact exists_extensionOfSize_canonTree_height_lt hℱwidth hℱcard hne hdeg hM hbound

/-- Concrete `Frege.TreeSystem` instance for `Count₂(2n + 1)`. -/
private def countTwoTreeSystem (n : ℕ) :
    Frege.TreeSystem (PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1))))
      (MatchingTree (Fin (2 * n + 1))) where
  extendsRel := PartialMatching.Extends
  extends_refl := PartialMatching.Extends.refl
  extends_trans := PartialMatching.Extends.trans
  freeCount := fun ρ => n - ρ.size
  height := MatchingTree.height
  neg := MatchingTree.neg
  leaf := MatchingTree.leaf
  leaves := MatchingTree.leaves
  height_leaf := MatchingTree.height_leaf
  height_neg := MatchingTree.height_neg
  neg_neg := MatchingTree.neg_neg
  leaves_leaf := MatchingTree.leaves_leaf
  leaves_neg := MatchingTree.leaves_neg
  extends_and_free_sub_le := fun {ρ π _ _} hmem => by
    obtain ⟨hExt, hsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hmem
    have h1 := (card_free_and_size_le ρ).2
    have h2 := (card_free_and_size_le π).2
    exact ⟨hExt, by omega⟩
  exists_mem_leaves_of_height_le := fun {ρ _} hht => by
    have h1 := (card_free_and_size_le ρ).2
    exact MatchingTree.exists_mem_leaves_of_height_le (N := n) (by omega)
      fun _ hsz v _ => exists_free_ne hsz v
  leaves_of_extends_mem_leaves := MatchingTree.leaves_of_extends_mem_leaves
  exists_mem_leaves_of_mem_leaves_of_extends :=
    MatchingTree.exists_mem_leaves_of_mem_leaves_of_extends

/-! ### Part 2: `k`-evaluation and exponential bounded-depth `DMFrege` & `Frege` lower bounds -/

section LowerBound

private structure CountTwoKEval (n s : ℕ) (𝒮 : Finset (DMFormula (CountEdge (2 * n + 1))))
    (j : ℕ) extends Frege.TreeKEval (countTwoTreeSystem n) s 𝒮 j where
  treeLitTrue : ∀ e : CountEdge (2 * n + 1),
    tree (.lit e true) = .queryVertex e.val.1 fun u => .leaf (decide (u = e.val.2))

private def baseTree (n : ℕ) :
    DMFormula (CountEdge (2 * n + 1)) → MatchingTree (Fin (2 * n + 1))
  | .lit e true => .queryVertex e.val.1 fun u => .leaf (decide (u = e.val.2))
  | .lit e false => (MatchingTree.queryVertex e.val.1 fun u =>
      .leaf (decide (u = e.val.2))).neg
  | .or _ => .leaf false
  | .and _ => .leaf true

private theorem baseTree_neg (n : ℕ) (f : DMFormula (CountEdge (2 * n + 1))) :
    baseTree n f.neg = (baseTree n f).neg := by
  cases f with
  | lit e pos =>
    cases pos
    · rw [DMFormula.neg_lit, Bool.not_false, baseTree, baseTree, MatchingTree.neg_neg]
    · rw [DMFormula.neg_lit]
      rfl
  | or fs =>
    rw [DMFormula.neg_or]
    rfl
  | and fs =>
    rw [DMFormula.neg_and]
    rfl

private theorem height_baseTree_lit (n : ℕ) (e : CountEdge (2 * n + 1)) (pos : Bool) :
    (baseTree n (.lit e pos)).height = 1 := by
  cases pos <;> simp [baseTree]

private def mkBaseCountTwoKEval (n s : ℕ) (hs : 1 ≤ s)
    (𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))) : CountTwoKEval n s 𝒮 0 where
  ρ := PartialMatching.empty
  tree := baseTree n
  heightLt := fun f _ _ => by
    cases f with
    | lit e pos =>
      change (baseTree n (.lit e pos)).height < 2 * s
      rw [height_baseTree_lit]
      omega
    | or _ | and _ =>
      simp only [countTwoTreeSystem, baseTree, MatchingTree.height_leaf]
      omega
  treeNeg := baseTree_neg n
  treeOrNil := rfl
  evalOrIff := fun f _ hdep fs hf τ _ b hleaf => by
    subst hf
    cases fs with
    | nil =>
      simp only [countTwoTreeSystem, baseTree, MatchingTree.leaves_leaf,
        List.singleton_inj, Prod.mk.injEq, true_and] at hleaf
      subst hleaf
      simp
    | cons _ _ =>
      rw [DMFormula.depth_or_cons] at hdep
      omega
  treeLitTrue := fun _ => rfl

private theorem stepCountTwoKEval {n s j k : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (hs : 1 ≤ s)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (E : CountTwoKEval n s 𝒮 j) (hfree : Frege.stageBound 256 s (k + 1) ≤ n - E.ρ.size) :
    ∃ E' : CountTwoKEval n s 𝒮 (j + 1), Frege.stageBound 256 s k ≤ n - E'.ρ.size := by
  set ℓ := Frege.stageBound 256 s k
  set Sstage := 𝒮.filter fun f => f.IsNonemptyOr ∧ f.depth = j + 1
  set ℱ := Sstage.image fun f => E.toTreeKEval.dnfOf PartialMatching.diff f.orChildren
  have hℱcard : ℱ.card < 2 ^ s :=
    Finset.card_image_le.trans_lt <|
      (Finset.card_le_card fun f hf => by
        obtain ⟨hfS, hor, -⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨hfS, hor⟩).trans_lt hcard
  have hℱwidth : ∀ F ∈ ℱ, ∀ δ ∈ F, δ.size ≤ 2 * s := by
    intro F hF δ hδ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hfS, hor, hdep'⟩ := Finset.mem_filter.mp hf
    cases f with
    | lit _ _ | and _ => simp [DMFormula.IsNonemptyOr] at hor
    | or fs =>
      obtain ⟨g, hg, π, hleaf, rfl⟩ :=
        (E.toTreeKEval.mem_dnfOf_iff PartialMatching.diff).mp hδ
      have hg' : g ∈ fs := hg
      have hht : (E.tree g).height < 2 * s :=
        E.heightLt g (hchild fs hfS g hg') (by
          have := DMFormula.depth_lt_of_mem_or hg'
          omega)
      obtain ⟨hExt, hsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hleaf
      rw [PartialMatching.size_diff hExt]
      omega
  have hℓ32 : 32 * s ≤ ℓ := Frege.thirtytwo_mul_le_stageBound (by omega) s k hs
  have hparam : 128 * (2 * s) * ℓ ^ 4 ≤ n - E.ρ.size :=
    (show 128 * (2 * s) * ℓ ^ 4 = Frege.stageBound 256 s (k + 1) by
      unfold Frege.stageBound
      ring).trans_le hfree
  have hℓle : ℓ ≤ n - E.ρ.size := by
    have hpow : ℓ ≤ ℓ ^ 4 := le_self_pow₀ (by omega) (by decide)
    nlinarith
  obtain ⟨ρ', hρ'mem, hgood⟩ :=
    CountTwo.exists_extension_canonTree_height_lt hℱwidth hℱcard hℓle hparam
  obtain ⟨hρ'Ext, hρ'Sz⟩ := PartialMatching.mem_extensions_iff.mp hρ'mem
  let E' := E.toTreeKEval.step hneg hρ'Ext
    (fun fs => canonTree (E.toTreeKEval.dnfOf PartialMatching.diff fs) ρ')
    (fun f hfS hor hdep =>
      hgood _ (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hfS, hor, hdep⟩, rfl⟩))
    (fun fs τ hτρ' b hleaf => E.toTreeKEval.evalOrIff_of_dnfTree
      (consistent := PartialMatching.Consistent) hρ'Ext hτρ' hleaf
      (fun h => (canonTree_leaf_true_iff h).mp rfl)
      (fun h => (canonTree_leaf_false_iff h).mp rfl)
      (fun h1 h2 h3 => PartialMatching.extends_of_extends_diff h1 h2 h3)
      (fun h1 h2 => PartialMatching.Consistent.of_extends h1
        (PartialMatching.extends_diff_of_extends h2)))
  refine ⟨{
    toTreeKEval := E'
    treeLitTrue := fun e => by
      rw [show E'.tree = E.toTreeKEval.stepTree _ from Frege.TreeKEval.step_tree ..]
      simp only [Frege.TreeKEval.stepTree, DMFormula.depth_lit, Nat.zero_ne_add_one, ↓reduceIte]
      exact E.treeLitTrue e
  }, (show E'.ρ = ρ' from Frege.TreeKEval.step_ρ ..).symm ▸ (show ℓ ≤ n - ρ'.size by omega)⟩

private theorem exists_countTwoKEval {n d s : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (hs : 1 ≤ s)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (hn : Frege.stageBound 256 s d ≤ n) :
    ∃ E : CountTwoKEval n s 𝒮 d, 32 * s ≤ n - E.ρ.size := by
  have haux : ∀ j, j ≤ d →
      ∃ E : CountTwoKEval n s 𝒮 j, Frege.stageBound 256 s (d - j) ≤ n - E.ρ.size := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨mkBaseCountTwoKEval n s hs 𝒮, ?_⟩
      simpa [mkBaseCountTwoKEval] using hn
    | succ j ih =>
      obtain ⟨E, hEfree⟩ := ih (by omega)
      rw [show d - j = (d - (j + 1)) + 1 by omega] at hEfree
      exact stepCountTwoKEval hs hneg hchild hcard E hEfree
  obtain ⟨E, hE⟩ := haux d le_rfl
  rw [Nat.sub_self] at hE
  exact ⟨E, hE⟩

private theorem leaves_lit_true_eq_true {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    {τ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))}
    {u v : Fin (2 * n + 1)} (huv : u ≠ v) (h : τ.toFun u = some v) :
    MatchingTree.leaves τ (E.tree (.lit (countEdgeOfNe u v huv) true)) = [(τ, true)] := by
  rw [E.treeLitTrue]
  have he : τ.toFun (countEdgeOfNe u v huv).val.1 = some (countEdgeOfNe u v huv).val.2 := by
    unfold countEdgeOfNe
    split_ifs
    · exact h
    · exact τ.symm h
  rw [MatchingTree.leaves_queryVertex_matched he]
  simp

private theorem leaves_lit_false_eq_true {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    {τ : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))}
    {e : CountEdge (2 * n + 1)} {w : Fin (2 * n + 1)}
    (h : τ.toFun e.val.1 = some w) (hne : w ≠ e.val.2) :
    MatchingTree.leaves τ (E.tree (.lit e false)) = [(τ, true)] := by
  have hlit : DMFormula.lit e false = (DMFormula.lit e true).neg := (DMFormula.neg_lit e true).symm
  rw [hlit, E.treeNeg]
  change MatchingTree.leaves τ (E.tree (.lit e true)).neg = [(τ, true)]
  rw [MatchingTree.leaves_neg, E.treeLitTrue, MatchingTree.leaves_queryVertex_matched h]
  simp [hne]

private theorem CountTwoKEval.extends_and_free_of_mem_leaves {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    (hfree : 32 * s ≤ n - E.ρ.size) (hs : 1 ≤ s)
    {f : DMFormula (CountEdge (2 * n + 1))} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    {π : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1)))} {b : Bool}
    (hleaf : (π, b) ∈ MatchingTree.leaves E.ρ (E.tree f)) :
    π.Extends E.ρ ∧ 2 ≤ n - π.size := by
  obtain ⟨hπExt, hπsz⟩ := MatchingTree.extends_and_size_le_of_mem_leaves hleaf
  have hht : (E.tree f).height < 2 * s := E.heightLt f hfS hfdep
  exact ⟨hπExt, by omega⟩

/-- Validity of `atLeastOneClause u` under any `CountTwoKEval` leaving `≥ 32 * s` free pairs. -/
private theorem isValid_atLeastOneClause {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    (hfree : 32 * s ≤ n - E.ρ.size) (hs : 1 ≤ s)
    {f : DMFormula (CountEdge (2 * n + 1))} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    (u : Fin (2 * n + 1))
    (hdisj : ∀ (v : Fin (2 * n + 1)) (h : u ≠ v),
      DMFormula.lit (countEdgeOfNe u v h) true ∈ f.disjuncts) :
    (countTwoTreeSystem n).IsValid E.ρ (E.tree f) := by
  intro π b hleaf
  obtain ⟨hπExt, hπfree⟩ := E.extends_and_free_of_mem_leaves hfree hs hfS hfdep hleaf
  have hstep : ∃ (π' : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1))))
      (v : Fin (2 * n + 1)) (huv : u ≠ v), π'.Extends π ∧ π'.toFun u = some v := by
    cases hu : π.toFun u with
    | some v => exact ⟨π, v, (π.adj hu).ne, .refl π, hu⟩
    | none =>
      obtain ⟨v, huv, hv'⟩ := exists_free_ne (by omega : π.size < n) u
      exact ⟨π.insertEdge u v huv hu hv', v, huv.ne,
        PartialMatching.extends_insertEdge huv hu hv',
        PartialMatching.insertEdge_toFun_left π huv hu hv'⟩
  obtain ⟨π', v, huv, hExt', huvMatch⟩ := hstep
  have hdet := MatchingTree.leaves_of_extends_mem_leaves hleaf hExt'
  exact (E.toTreeKEval.eval_disjuncts_iff hfS hfdep (hExt'.trans hπExt) hdet).mpr
    ⟨.lit (countEdgeOfNe u v huv) true, hdisj v huv, leaves_lit_true_eq_true E huv huvMatch⟩

/-- Validity of `atMostOneClause u v w` under any `CountTwoKEval` leaving `≥ 32 * s` free pairs. -/
private theorem isValid_atMostOneClause {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    (hfree : 32 * s ≤ n - E.ρ.size) (hs : 1 ≤ s)
    {f : DMFormula (CountEdge (2 * n + 1))} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    {u v w : Fin (2 * n + 1)} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hdisj₁ : DMFormula.lit (countEdgeOfNe u v huv) false ∈ f.disjuncts)
    (hdisj₂ : DMFormula.lit (countEdgeOfNe u w huw) false ∈ f.disjuncts) :
    (countTwoTreeSystem n).IsValid E.ρ (E.tree f) := by
  intro π b hleaf
  obtain ⟨hπExt, hπfree⟩ := E.extends_and_free_of_mem_leaves hfree hs hfS hfdep hleaf
  have hclose : ∀ {x : Fin (2 * n + 1)} (hux : u ≠ x), π.toFun u ≠ some x →
      DMFormula.lit (countEdgeOfNe u x hux) false ∈ f.disjuncts → b = true := by
    intro x hux hne hdisj
    set e := countEdgeOfNe u x hux
    have hnot : π.toFun e.val.1 ≠ some e.val.2 := fun hEq => by
      dsimp only [e, countEdgeOfNe] at hEq
      split_ifs at hEq
      · exact hne hEq
      · exact hne (π.symm hEq)
    have hkill : ∃ (π' : PartialMatching (⊤ : SimpleGraph (Fin (2 * n + 1))))
        (z : Fin (2 * n + 1)), π'.Extends π ∧ π'.toFun e.val.1 = some z ∧ z ≠ e.val.2 := by
      cases he1 : π.toFun e.val.1 with
      | some z => exact ⟨π, z, .refl π, he1, fun hEq => hnot (hEq ▸ he1)⟩
      | none =>
        have hcard : 5 ≤ π.free.card := by
          have := (card_free_and_size_le π).1
          omega
        have hpos : 0 < ((π.free.erase e.val.1).erase e.val.2).card := by
          have h1 := Finset.card_sub_one_le_card_erase (s := π.free) (a := e.val.1)
          have h2 := Finset.card_sub_one_le_card_erase (s := π.free.erase e.val.1) (a := e.val.2)
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        obtain ⟨hz2, hz'⟩ := Finset.mem_erase.mp hz
        obtain ⟨hz1, hzFree⟩ := Finset.mem_erase.mp hz'
        have hzNone := PartialMatching.mem_free_iff.mp hzFree
        exact ⟨π.insertEdge e.val.1 z hz1.symm he1 hzNone, z,
          PartialMatching.extends_insertEdge hz1.symm he1 hzNone,
          PartialMatching.insertEdge_toFun_left π hz1.symm he1 hzNone, hz2⟩
    obtain ⟨π', z, hExt', hz, hzne⟩ := hkill
    have hdet := MatchingTree.leaves_of_extends_mem_leaves hleaf hExt'
    exact (E.toTreeKEval.eval_disjuncts_iff hfS hfdep (hExt'.trans hπExt) hdet).mpr
      ⟨.lit e false, hdisj, leaves_lit_false_eq_true E hz hzne⟩
  by_cases hmatch : π.toFun u = some v
  · exact hclose huw (fun h' => hvw (Option.some.inj (hmatch.symm.trans h'))) hdisj₂
  · exact hclose huv hmatch hdisj₁

end LowerBound

namespace DMFrege

open Cslib.Logic.PL.PHP.DMFrege

/-- Unbounded-fan-in De Morgan `Count₂(2n + 1)` hypotheses. -/
@[expose] def countTwoHypotheses (n : ℕ) : List (DMFormula (CountEdge (2 * n + 1))) :=
  (List.finRange (2 * n + 1)).map (fun u =>
    .or ((List.finRange (2 * n + 1)).filterMap fun v =>
      if h : u ≠ v then some (.lit (countEdgeOfNe u v h) true) else none)) ++
  (List.finRange (2 * n + 1)).flatMap fun u =>
    (List.finRange (2 * n + 1)).flatMap fun v =>
      (List.finRange (2 * n + 1)).filterMap fun w =>
        if h : v < w ∧ u ≠ v ∧ u ≠ w then
          let ⟨_, huv, huw⟩ := h
          some (.or [.lit (countEdgeOfNe u v huv) false, .lit (countEdgeOfNe u w huw) false])
        else none

theorem mem_countTwoHypotheses {n : ℕ} {f : DMFormula (CountEdge (2 * n + 1))} :
    f ∈ countTwoHypotheses n ↔
      (∃ u : Fin (2 * n + 1),
        f = .or ((List.finRange (2 * n + 1)).filterMap fun v =>
          if h : u ≠ v then some (.lit (countEdgeOfNe u v h) true) else none)) ∨
      (∃ (u v w : Fin (2 * n + 1)) (_ : v < w) (huv : u ≠ v) (huw : u ≠ w),
        f = .or [.lit (countEdgeOfNe u v huv) false, .lit (countEdgeOfNe u w huw) false]) := by
  rw [countTwoHypotheses, List.mem_append]
  refine or_congr (by simp [eq_comm]) ?_
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨fun ⟨u, v, w, hw⟩ => ?_, fun ⟨u, v, w, hvw, huv, huw, hf⟩ =>
    ⟨u, v, w, by simp [hvw, huv, huw, hf]⟩⟩
  split_ifs at hw with h
  exact ⟨u, v, w, h.1, h.2.1, h.2.2, (Option.some.inj hw).symm⟩

/-- **Ajtai (1990) / BIKPP (1994/1996) exponential lower bound for unbounded-fan-in De Morgan
`AC⁰`-Frege refutations of `Count₂(2n + 1)`** [Ajtai1990], [BeameEtAl1996]. -/
theorem two_pow_le_proofSize_of_countTwo_refutation {n d : ℕ}
    {L : List (DMFormula (CountEdge (2 * n + 1)))}
    (hproof : PHP.DMFrege.IsProof (countTwoHypotheses n) L) (href : .or [] ∈ L)
    (hdepth : ∀ f ∈ L, f.depth ≤ d) (hn : 256 ^ (2 * 4 ^ d) ≤ n) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 256) ≤ PHP.DMFrege.proofSize L := by
  obtain ⟨hs1, hbd⟩ := Frege.stageBound_le_of_floor (C := 256) (by omega) n d hn
  refine Frege.two_pow_le_dmProofSize_of_treeKEval (S := countTwoTreeSystem n)
    hproof href hdepth fun 𝒮 hnegS hchildS hdepS hcardS => ?_
  obtain ⟨E, hEfree⟩ := exists_countTwoKEval hs1 hnegS hchildS hcardS hbd
  refine ⟨E.toTreeKEval, hEfree, fun γ hγ hγS => ?_⟩
  rcases mem_countTwoHypotheses.mp hγ with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
  · refine isValid_atLeastOneClause E hEfree hs1 hγS (hdepS _ hγS) u fun v huv => ?_
    simp only [DMFormula.disjuncts, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨v, by simp [huv]⟩
  · exact isValid_atMostOneClause E hEfree hs1 hγS (hdepS _ hγS) huv huw hvw.ne
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- Superpolynomial lower bound for unbounded-fan-in `AC⁰`-Frege refutations of `Count₂(2n + 1)`. -/
theorem exists_forall_pow_lt_proofSize_of_countTwo_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (CountEdge (2 * n + 1))),
      PHP.DMFrege.IsProof (countTwoHypotheses n) L → .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      n ^ c < PHP.DMFrege.proofSize L := by
  obtain ⟨n₀, hn₀, hdom⟩ := Frege.exists_forall_pow_lt_two_pow_floor_div (C := 256) (by omega) d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le
      (two_pow_le_proofSize_of_countTwo_refutation hproof href hdepth (hn₀.trans hn))⟩

end DMFrege

end Cslib.Logic.PL.CountTwo

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL Cslib.Logic.PL.PHP Cslib.Logic.PL.CountTwo

/-- **Ajtai (1990) / BIKPP (1994/1996) exponential lower bound for bounded-depth Hilbert–Frege
refutations of `Count₂(2n + 1)`** [Ajtai1990], [BeameEtAl1996]: for all `n, d` with
`256 ^ (2 * 4 ^ d) ≤ n`, every canonical `Frege.IsProof` refutation `L` with
`∀ φ ∈ L, φ.altDepth ≤ d` satisfies `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256) ≤ Frege.proofSize L`. -/
theorem two_pow_le_symbolSize_of_countTwo_refutation {n d : ℕ}
    {L : List (Formula (CountEdge (2 * n + 1)))}
    (hproof : IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L)
    (href : ⊥ ∈ L) (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d)
    (hn : 256 ^ (2 * 4 ^ d) ≤ n) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 256) ≤ proofSize L := by
  obtain ⟨hs1, hbd⟩ := stageBound_le_of_floor (C := 256) (by omega) n d hn
  refine two_pow_le_fregeProofSize_of_treeKEval (S := countTwoTreeSystem n)
    hproof href hdepth fun 𝒮 hnegS hchildS hdepS hcardS => ?_
  obtain ⟨E, hEfree⟩ := exists_countTwoKEval hs1 hnegS hchildS hcardS hbd
  refine ⟨E.toTreeKEval, hEfree, fun γ hγ hdmS => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
  rcases CNF.mem_countTwo.mp hc with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
  · refine isValid_atLeastOneClause E hEfree hs1 hdmS (hdepS _ hdmS) u fun v huv => ?_
    rw [Formula.disjuncts_toDM_clause]
    refine List.mem_map.mpr ⟨(countEdgeOfNe u v huv, true), List.mem_dedup.mpr ?_, rfl⟩
    simp only [CNF.atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨v, by simp [huv]⟩
  · refine isValid_atMostOneClause E hEfree hs1 hdmS (hdepS _ hdmS) huv huw hvw.ne ?_ ?_
    · rw [Formula.disjuncts_toDM_clause]
      exact List.mem_map.mpr ⟨(countEdgeOfNe u v huv, false),
        List.mem_dedup.mpr (by simp [CNF.atMostOneClause]), rfl⟩
    · rw [Formula.disjuncts_toDM_clause]
      exact List.mem_map.mpr ⟨(countEdgeOfNe u w huw, false),
        List.mem_dedup.mpr (by simp [CNF.atMostOneClause]), rfl⟩

/-- Superpolynomial lower bound for canonical bounded-depth Hilbert–Frege refutations of
`Count₂(2n + 1)`. -/
theorem exists_forall_pow_lt_symbolSize_of_countTwo_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (CountEdge (2 * n + 1))),
      IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L →
      ⊥ ∈ L → (∀ φ ∈ L, Formula.altDepth φ ≤ d) → n ^ c < proofSize L := by
  obtain ⟨n₀, hn₀, hdom⟩ := exists_forall_pow_lt_two_pow_floor_div (C := 256) (by omega) d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le
      (two_pow_le_symbolSize_of_countTwo_refutation hproof href hdepth (hn₀.trans hn))⟩

/-! ### Part 5: Polynomial-size non-extended `Frege` upper bound and superpolynomial separation -/

section UpperBound

open Cslib.Logic.PL.Frege.Formula

attribute [local simp] Formula.size_var Formula.size_bot Formula.size_neg subst_atom subst_falsum

private abbrev v0 : Formula (Fin 4) := var 0
private abbrev v1 : Formula (Fin 4) := var 1
private abbrev v2 : Formula (Fin 4) := var 2
private abbrev v3 : Formula (Fin 4) := var 3

private def countTautC : ℕ := 3 * 10 ^ 13

private theorem hundred_le_countTautC : 100 ≤ countTautC := by decide

private theorem derives_taut4 {V : Type*} {Γ : List (Formula V)} (ψ : Formula (Fin 4))
    (hψ : ∀ a b c d : Bool, ψ.eval ![a, b, c, d] = true)
    (hbd : ψ.size ≤ 210) (A B C D : Formula V) {M : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hC : C.size ≤ M) (hD : D.size ≤ M)
    {target : Formula V} (ht : Proposition.subst ![A, B, C, D] ψ = target := by rfl) :
    DerivableInSymbolSize Γ target (countTautC * (M + 1)) := by
  subst ht
  refine (tpl_valid ψ hbd hψ A B C D hA hB hC hD).derivableInSymbolSize.mono ?_
  rw [show 35000000 * (700000 * (M + 1)) = 24500000000000 * (M + 1) by ring]
  exact Nat.mul_le_mul_right (M + 1) (by decide : 24500000000000 ≤ countTautC)

private theorem derives_taut4_mp1 {V : Type*} {Γ : List (Formula V)}
    (ψ₁ ψ₂ : Formula (Fin 4))
    (hψ : ∀ a b c d : Bool, (imp ψ₁ ψ₂).eval ![a, b, c, d] = true)
    (hbd : (imp ψ₁ ψ₂).size ≤ 210)
    (A B C D : Formula V) {M s₁ : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hC : C.size ≤ M) (hD : D.size ≤ M)
    {P Q : Formula V} (h1 : DerivableInSymbolSize Γ P s₁)
    (hP : Proposition.subst ![A, B, C, D] ψ₁ = P := by rfl)
    (hQ : Proposition.subst ![A, B, C, D] ψ₂ = Q := by rfl) :
    DerivableInSymbolSize Γ Q (Q.size + countTautC * (M + 1) + s₁) :=
  (derives_taut4 (imp ψ₁ ψ₂) hψ hbd A B C D hA hB hC hD
    (by simp only [Proposition.subst, hP, hQ]; rfl)).dMp h1

private theorem derives_taut4_mp2 {V : Type*} {Γ : List (Formula V)}
    (ψ₁ ψ₂ ψ₃ : Formula (Fin 4))
    (hψ : ∀ a b c d : Bool, (imp ψ₁ (imp ψ₂ ψ₃)).eval ![a, b, c, d] = true)
    (hbd : (imp ψ₁ (imp ψ₂ ψ₃)).size ≤ 210)
    (A B C D : Formula V) {M s₁ s₂ : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hC : C.size ≤ M) (hD : D.size ≤ M)
    {P Q R : Formula V} (h1 : DerivableInSymbolSize Γ P s₁) (h2 : DerivableInSymbolSize Γ Q s₂)
    (hP : Proposition.subst ![A, B, C, D] ψ₁ = P := by rfl)
    (hQ : Proposition.subst ![A, B, C, D] ψ₂ = Q := by rfl)
    (hR : Proposition.subst ![A, B, C, D] ψ₃ = R := by rfl) :
    DerivableInSymbolSize Γ R (R.size + (Q.size + R.size + 1 + countTautC * (M + 1) + s₁) + s₂) :=
  ((derives_taut4 (imp ψ₁ (imp ψ₂ ψ₃)) hψ hbd A B C D hA hB hC hD
    (by simp only [Proposition.subst, hP, hQ, hR]; rfl)).dMp h1).dMp h2

private theorem derives_imp_neg_bot {V : Type*} {Γ : List (Formula V)} (e : V) :
    DerivableInSymbolSize Γ (imp (var e) (Proposition.neg ⊥)) (countTautC * 2) :=
  derives_taut4 (imp v0 (Proposition.neg ⊥)) (by decide) (by decide) (var e) ⊥ ⊥ ⊥
    (M := 1) le_rfl le_rfl le_rfl le_rfl

private theorem treeNodes_mul_pow_le {c C a b k : ℕ} (hab : a ≤ b) :
    c * C * treeNodes a * (b + 1) ^ k ≤ (2 * c) * C * (b + 1) ^ (k + 1) := by
  have hbn : treeNodes a ≤ 2 * (b + 1) := (treeNodes_le a).trans (by omega)
  calc c * C * treeNodes a * (b + 1) ^ k
      ≤ c * C * (2 * (b + 1)) * (b + 1) ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbn)
    _ = (2 * c) * C * (b + 1) ^ (k + 1) := by rw [pow_succ]; ring

/-- Balanced binary disjunction tree over `es` matching the split structure of `maskedXor`. -/
private def maskedOr {E : Type*} (p : E → Bool) (es : List E) : Formula E :=
  match es with
  | [] => ⊥
  | [e] => if p e then var e else ⊥
  | a :: b :: rest =>
    let l := a :: b :: rest
    let mid := l.length / 2
    .or (maskedOr p (l.take mid)) (maskedOr p (l.drop mid))
termination_by es.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

private theorem maskedOr_nil {E : Type*} (p : E → Bool) : maskedOr p [] = ⊥ := by
  unfold maskedOr; rfl

private theorem maskedOr_singleton {E : Type*} (p : E → Bool) (e : E) :
    maskedOr p [e] = if p e then var e else ⊥ := by
  unfold maskedOr; rfl

private theorem maskedOr_cons_cons {E : Type*} (p : E → Bool) (a b : E) (rest : List E) :
    let l := a :: b :: rest
    maskedOr p l = .or (maskedOr p (l.take (l.length / 2)))
      (maskedOr p (l.drop (l.length / 2))) := by
  intro l; conv_lhs => unfold maskedOr

private theorem balancedSplit_rec {E : Type*} {P : List E → Prop}
    (hnil : P []) (hsingle : ∀ e, P [e])
    (hsplit : ∀ (a b : E) (rest : List E),
      let l := a :: b :: rest
      let L := l.take (l.length / 2)
      let R := l.drop (l.length / 2)
      L.length < l.length → R.length < l.length →
      1 ≤ L.length → 1 ≤ R.length →
      L.length + R.length = l.length →
      treeNodes L.length + treeNodes R.length + 1 = treeNodes l.length →
      L ++ R = l → P L → P R → P l) :
    ∀ es, P es := by
  intro es
  induction hn : es.length using Nat.strong_induction_on generalizing es with
  | ind k ih =>
    match es with
    | [] => exact hnil
    | [e] => exact hsingle e
    | a :: b :: rest =>
      subst hn
      set l := a :: b :: rest
      set L := l.take (l.length / 2)
      set R := l.drop (l.length / 2)
      have hL_lt : L.length < l.length := by simp [L, l]; omega
      have hR_lt : R.length < l.length := by simp [R, l]; omega
      have hL1 : 1 ≤ L.length := by simp [L, l]; omega
      have hR1 : 1 ≤ R.length := by simp [R, l]; omega
      have hsum : L.length + R.length = l.length := by simp [L, R, l]; omega
      exact hsplit a b rest hL_lt hR_lt hL1 hR1 hsum (treeNodes_split hL1 hR1 hsum)
        (List.take_append_drop ..) (ih L.length hL_lt L rfl) (ih R.length hR_lt R rfl)

private theorem size_maskedOr_le_treeNodes {E : Type*} (p : E → Bool) (es : List E) :
    (maskedOr p es).size ≤ treeNodes es.length := by
  revert es
  refine balancedSplit_rec (by simp [maskedOr_nil, treeNodes])
    (fun e => by cases h : p e <;> simp [maskedOr_singleton, h, treeNodes])
    (fun a b rest _ _ _ _ _ hbn _ ihL ihR => ?_)
  rw [maskedOr_cons_cons]
  change (maskedOr p _).size + (maskedOr p _).size + 1 ≤ treeNodes _
  omega

private theorem size_maskedOr_le {E : Type*} (p : E → Bool) (es : List E) :
    (maskedOr p es).size ≤ 2 * es.length + 1 :=
  (size_maskedOr_le_treeNodes p es).trans (treeNodes_le es.length)

private theorem size_maskedOr_le_of_le {E : Type*} (p : E → Bool) {es : List E} {M : ℕ}
    (h : 2 * es.length + 1 ≤ M) : (maskedOr p es).size ≤ M :=
  (size_maskedOr_le p es).trans h

/-- Incidence mask of vertex `u` on `CountEdge (2 * n + 1)`. -/
private def vertexMask {n : ℕ} (u : Fin (2 * n + 1)) (e : CountEdge (2 * n + 1)) : Bool :=
  decide (e.val.1 = u ∨ e.val.2 = u)

private def otherEndpoint {m : ℕ} (u : Fin m) (e : CountEdge m) : Fin m :=
  if e.val.1 = u then e.val.2 else e.val.1

private theorem otherEndpoint_spec {n : ℕ} {u : Fin (2 * n + 1)} {e : CountEdge (2 * n + 1)}
    (hu : vertexMask u e = true) :
    ∃ hne : u ≠ otherEndpoint u e, countEdgeOfNe u (otherEndpoint u e) hne = e := by
  simp only [vertexMask, decide_eq_true_eq] at hu
  rcases hu with h1 | h2
  · have hoe : otherEndpoint u e = e.val.2 := by simp [otherEndpoint, h1]
    have hne : u ≠ otherEndpoint u e := by rw [hoe]; exact h1 ▸ e.property.ne
    exact ⟨hne, (countEdgeOfNe_eq_edge_iff hne e).mpr (Or.inl ⟨h1.symm, hoe⟩)⟩
  · have hne1 : e.val.1 ≠ u := h2 ▸ e.property.ne
    have hoe : otherEndpoint u e = e.val.1 := by simp [otherEndpoint, hne1]
    have hne : u ≠ otherEndpoint u e := by rw [hoe]; exact hne1.symm
    exact ⟨hne, (countEdgeOfNe_eq_edge_iff hne e).mpr (Or.inr ⟨h2.symm, hoe⟩)⟩

private theorem countEdgeOfNe_congr_right {m : ℕ} {u x y : Fin m} (hx : u ≠ x) (hy : u ≠ y)
    (h : x = y) : countEdgeOfNe u x hx = countEdgeOfNe u y hy := by
  subst h; rfl

private theorem atMostOneClause_mem_countTwo {n : ℕ} {u v₁ v₂ : Fin (2 * n + 1)}
    (hlt : v₁ < v₂) (hv1 : u ≠ v₁) (hv2 : u ≠ v₂)
    (hne : countEdgeOfNe u v₁ hv1 ≠ countEdgeOfNe u v₂ hv2) :
    imp (var (countEdgeOfNe u v₁ hv1)) (imp (var (countEdgeOfNe u v₂ hv2)) ⊥) ∈
      (CNF.countTwo (2 * n + 1)).map Clause.toFormula := by
  refine List.mem_map.mpr ⟨CNF.atMostOneClause u v₁ v₂ hv1 hv2,
    CNF.mem_countTwo.mpr (Or.inr ⟨u, v₁, v₂, hlt, hv1, hv2, rfl⟩), ?_⟩
  have hnd : ([(countEdgeOfNe u v₁ hv1, false), (countEdgeOfNe u v₂ hv2, false)] :
      Clause (CountEdge (2 * n + 1))).Nodup := by simp [hne]
  simp only [CNF.atMostOneClause, Clause.toFormula, hnd.dedup, List.map_cons, List.map_nil,
    Literal.negFormula, Bool.false_eq_true, ↓reduceIte, imps_cons, imps_nil]

private theorem derives_edge_imp_not_edge {n : ℕ} {u : Fin (2 * n + 1)}
    {e₁ e₂ : CountEdge (2 * n + 1)} (h1 : vertexMask u e₁ = true) (h2 : vertexMask u e₂ = true)
    (hne : e₁ ≠ e₂) :
    DerivableInSymbolSize ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (var e₁) (Proposition.neg (var e₂))) (2 * countTautC + 20) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  obtain ⟨hv1, he1⟩ := otherEndpoint_spec h1
  obtain ⟨hv2, he2⟩ := otherEndpoint_spec h2
  set v₁ := otherEndpoint u e₁
  set v₂ := otherEndpoint u e₂
  have hvne : v₁ ≠ v₂ := fun hEq =>
    hne (he1.symm.trans ((countEdgeOfNe_congr_right hv1 hv2 hEq).trans he2))
  rcases lt_or_gt_of_ne hvne with hlt | hgt
  · have hmem : imp (var e₁) (imp (var e₂) ⊥) ∈ Γ := by
      rw [← he1, ← he2]
      exact atMostOneClause_mem_countTwo hlt hv1 hv2 (he1.symm ▸ he2.symm ▸ hne)
    exact (DerivableInSymbolSize.dHyp hmem).mono (by simp [Proposition.size, countTautC])
  · have hmem : imp (var e₂) (imp (var e₁) ⊥) ∈ Γ := by
      rw [← he1, ← he2]
      exact atMostOneClause_mem_countTwo hgt hv2 hv1 (he1.symm ▸ he2.symm ▸ hne.symm)
    exact (derives_taut4_mp1 (imp v0 (imp v1 ⊥)) (imp v1 (imp v0 ⊥))
      (by decide) (by decide) (var e₂) (var e₁) ⊥ ⊥ (M := 1) le_rfl le_rfl le_rfl le_rfl
      (DerivableInSymbolSize.dHyp hmem)).mono (by simp [Proposition.size]; omega)

private theorem derives_edge_imp_not_maskedOr {n : ℕ} (u : Fin (2 * n + 1))
    {e₁ : CountEdge (2 * n + 1)} (he₁ : vertexMask u e₁ = true) :
    ∀ (R : List (CountEdge (2 * n + 1))), e₁ ∉ R →
      DerivableInSymbolSize ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (var e₁) (Proposition.neg (maskedOr (vertexMask u) R)))
        (10 * countTautC * treeNodes R.length * (R.length + 1)) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  refine balancedSplit_rec
    (fun _ => by
      rw [maskedOr_nil]
      exact (derives_imp_neg_bot e₁).mono (by simp [treeNodes, countTautC]))
    (fun e₂ hnot => by
      rw [maskedOr_singleton]
      by_cases hm2 : vertexMask u e₂ = true
      · simp only [hm2, ↓reduceIte]
        exact (derives_edge_imp_not_edge he₁ hm2 (fun h => hnot (by simp [h]))).mono
          (by simp [treeNodes, countTautC])
      · simp only [hm2, Bool.false_eq_true, ↓reduceIte]
        exact (derives_imp_neg_bot e₁).mono (by simp [treeNodes, countTautC]))
    (fun a b rest hL_lt hR_lt _ _ _ hbn _ ihL ihR hnot => ?_)
  set l := a :: b :: rest
  set L := l.take (l.length / 2)
  set R' := l.drop (l.length / 2)
  rw [maskedOr_cons_cons]
  set M := 2 * l.length + 1
  have hsL : (maskedOr (vertexMask u) L).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsR : (maskedOr (vertexMask u) R').size ≤ M := size_maskedOr_le_of_le _ (by omega)
  refine (derives_taut4_mp2 (imp v0 (Proposition.neg v1)) (imp v0 (Proposition.neg v2))
      (imp v0 (Proposition.neg (.or v1 v2))) (by decide) (by decide)
      (var e₁) (maskedOr (vertexMask u) L) (maskedOr (vertexMask u) R') ⊥ (M := M)
      (by simp [M]) hsL hsR (by simp [M])
      (ihL fun h => hnot (List.mem_of_mem_take h))
      (ihR fun h => hnot (List.mem_of_mem_drop h))).mono ?_
  have hc : 100 ≤ countTautC := hundred_le_countTautC
  generalize countTautC = C at *
  have hLle := Nat.mul_le_mul_left (10 * C * treeNodes L.length)
    (show L.length + 1 ≤ l.length + 1 by omega)
  have hRle := Nat.mul_le_mul_left (10 * C * treeNodes R'.length)
    (show R'.length + 1 ≤ l.length + 1 by omega)
  simp only [Proposition.size]
  rw [← hbn]
  dsimp only [M] at hsL hsR ⊢
  nlinarith

private theorem derives_maskedOr_imp_not_maskedOr {n : ℕ} (u : Fin (2 * n + 1))
    (R : List (CountEdge (2 * n + 1))) :
    ∀ (L : List (CountEdge (2 * n + 1))), (∀ e ∈ L, e ∉ R) →
      DerivableInSymbolSize ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (maskedOr (vertexMask u) L) (Proposition.neg (maskedOr (vertexMask u) R)))
        (20 * countTautC * treeNodes L.length * (L.length + R.length + 1) ^ 2) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  have hbot : ∀ k : ℕ, 1 ≤ treeNodes k →
      DerivableInSymbolSize Γ (imp ⊥ (Proposition.neg (maskedOr (vertexMask u) R)))
        (20 * countTautC * treeNodes k * (k + R.length + 1) ^ 2) := fun k hbk => by
    refine (derives_taut4 (Γ := Γ) (imp ⊥ (Proposition.neg v0)) (by decide) (by decide)
      (maskedOr (vertexMask u) R) ⊥ ⊥ ⊥ (M := 2 * R.length + 1) (size_maskedOr_le _ R)
      (by simp) (by simp) (by simp)).mono ?_
    have h1 : 20 * (k + R.length + 1) ^ 2 ≤ 20 * treeNodes k * (k + R.length + 1) ^ 2 := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 20 (Nat.le_mul_of_pos_left _ hbk)
    have hfac : (2 * R.length + 1) + 1 ≤ 20 * treeNodes k * (k + R.length + 1) ^ 2 :=
      ((show (2 * R.length + 1) + 1 ≤ 20 * (k + R.length + 1) by omega).trans
        (Nat.mul_le_mul_left 20 (Nat.le_self_pow (by decide) _))).trans h1
    calc countTautC * (2 * R.length + 1 + 1)
        ≤ countTautC * (20 * treeNodes k * (k + R.length + 1) ^ 2) := Nat.mul_le_mul_left _ hfac
      _ = 20 * countTautC * treeNodes k * (k + R.length + 1) ^ 2 := by ring
  refine balancedSplit_rec
    (fun _ => by rw [maskedOr_nil]; exact hbot 0 (by simp [treeNodes]))
    (fun e₁ hdisj => by
      rw [maskedOr_singleton]
      by_cases hm1 : vertexMask u e₁ = true
      · simp only [hm1, ↓reduceIte]
        refine (derives_edge_imp_not_maskedOr u hm1 R (hdisj e₁ List.mem_cons_self)).mono ?_
        have h1 : 10 * countTautC * treeNodes R.length * (R.length + 1) ≤
            20 * countTautC * (R.length + 1) ^ 2 := by
          simpa only [pow_one] using
            treeNodes_mul_pow_le (c := 10) (C := countTautC) (a := R.length) (b := R.length)
              (k := 1) le_rfl
        have h2 : 20 * countTautC * (R.length + 1) ^ 2 ≤
            20 * countTautC * (1 + R.length + 1) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        have hbn1 : treeNodes [e₁].length = 1 := rfl
        rw [hbn1, mul_one]
        exact h1.trans h2
      · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
        exact hbot 1 (by simp [treeNodes]))
    (fun a b rest hL1_lt hL2_lt _ _ _ hbn _ ih1 ih2 hdisj => ?_)
  set l := a :: b :: rest
  set L₁ := l.take (l.length / 2)
  set L₂ := l.drop (l.length / 2)
  rw [maskedOr_cons_cons]
  set M := 2 * (l.length + R.length) + 1
  have hs1 : (maskedOr (vertexMask u) L₁).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hs2 : (maskedOr (vertexMask u) L₂).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsR : (maskedOr (vertexMask u) R).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  refine (derives_taut4_mp2 (imp v0 (Proposition.neg v2)) (imp v1 (Proposition.neg v2))
      (imp (.or v0 v1) (Proposition.neg v2)) (by decide) (by decide)
      (maskedOr (vertexMask u) L₁) (maskedOr (vertexMask u) L₂) (maskedOr (vertexMask u) R) ⊥
      (M := M) hs1 hs2 hsR (by simp [M])
      (ih1 fun e he => hdisj e (List.mem_of_mem_take he))
      (ih2 fun e he => hdisj e (List.mem_of_mem_drop he))).mono ?_
  have hc : 100 ≤ countTautC := hundred_le_countTautC
  generalize countTautC = C at *
  have hsq : l.length + R.length + 1 ≤ (l.length + R.length + 1) ^ 2 :=
    Nat.le_mul_self _ |>.trans (by rw [pow_two])
  have hL1m := Nat.mul_le_mul_left (20 * C * treeNodes L₁.length)
    (Nat.pow_le_pow_left (show L₁.length + R.length + 1 ≤ l.length + R.length + 1 by omega) 2)
  have hL2m := Nat.mul_le_mul_left (20 * C * treeNodes L₂.length)
    (Nat.pow_le_pow_left (show L₂.length + R.length + 1 ≤ l.length + R.length + 1 by omega) 2)
  simp only [Proposition.size]
  rw [← hbn]
  dsimp only [M] at hs1 hs2 hsR ⊢
  nlinarith

private theorem derives_maskedOr_iff_maskedXor {n : ℕ} (u : Fin (2 * n + 1)) :
    ∀ (es : List (CountEdge (2 * n + 1))), es.Nodup →
      DerivableInSymbolSize ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (Formula.iff (maskedOr (vertexMask u) es) (maskedXor (vertexMask u) es))
        (100 * countTautC * treeNodes es.length * (es.length + 1) ^ 3) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  have hrefl : ∀ (φ : Formula (CountEdge (2 * n + 1))), φ.size ≤ 1 →
      DerivableInSymbolSize Γ (Formula.iff φ φ) (countTautC * 2) := fun φ hφ =>
    derives_taut4 (Γ := Γ) (Formula.iff v0 v0) (by decide) (by decide)
      φ ⊥ ⊥ ⊥ (M := 1) hφ le_rfl le_rfl le_rfl
  refine balancedSplit_rec
    (fun _ => by
      rw [maskedOr_nil, maskedXor_nil]
      exact (hrefl ⊥ le_rfl).mono (by simp [treeNodes, countTautC]))
    (fun e _ => by
      rw [maskedOr_singleton, maskedXor_singleton]
      exact (hrefl _ (by cases vertexMask u e <;> rfl)).mono (by simp [treeNodes, countTautC]))
    (fun a b rest hL_lt hR_lt _ _ hsum hbn hsplitEq ihL ihR hnd => ?_)
  set l := a :: b :: rest
  set L := l.take (l.length / 2)
  set R := l.drop (l.length / 2)
  rw [← hsplitEq] at hnd
  obtain ⟨hndL, hndR, hdisj⟩ := List.nodup_append.mp hnd
  have hnot := derives_maskedOr_imp_not_maskedOr u R L fun e he hR => hdisj e he e hR rfl
  rw [maskedOr_cons_cons, maskedXor_cons_cons]
  set M := 10 * (l.length + 1) ^ 3
  have hlin3 : 2 * l.length + 1 ≤ M := by
    have h1 : l.length + 1 ≤ (l.length + 1) ^ 3 :=
      (pow_one _).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    dsimp only [M]; omega
  have hsOL : (maskedOr (vertexMask u) L).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsOR : (maskedOr (vertexMask u) R).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsXL : (maskedXor (vertexMask u) L).size ≤ M :=
    (size_maskedXor_le _ L).trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 3))
  have hsXR : (maskedXor (vertexMask u) R).size ≤ M :=
    (size_maskedXor_le _ R).trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 3))
  refine ((((derives_taut4 (Γ := Γ)
      (imp (Formula.iff v0 v2) (imp (Formula.iff v1 v3) (imp (imp v0 (Proposition.neg v1))
        (Formula.iff (.or v0 v1) (xor v2 v3))))) (by decide) (by decide)
      (maskedOr (vertexMask u) L) (maskedOr (vertexMask u) R)
      (maskedXor (vertexMask u) L) (maskedXor (vertexMask u) R) hsOL hsOR hsXL hsXR).dMp
      (ihL hndL)).dMp (ihR hndR)).dMp hnot).mono ?_
  have hc : 100 ≤ countTautC := hundred_le_countTautC
  generalize countTautC = C at *
  have hm3 : 1 ≤ (l.length + 1) ^ 3 := Nat.one_le_pow 3 (l.length + 1) (Nat.succ_pos _)
  have hnot_le : 20 * C * treeNodes L.length * (L.length + R.length + 1) ^ 2 ≤
      40 * C * (l.length + 1) ^ 3 := by
    rw [hsum]
    exact treeNodes_mul_pow_le (c := 20) (C := C) (k := 2) (le_of_lt hL_lt)
  have hLle := Nat.mul_le_mul_left (100 * C * treeNodes L.length)
    (Nat.pow_le_pow_left (show L.length + 1 ≤ l.length + 1 by omega) 3)
  have hRle := Nat.mul_le_mul_left (100 * C * treeNodes R.length)
    (Nat.pow_le_pow_left (show R.length + 1 ≤ l.length + 1 by omega) 3)
  simp only [Proposition.size, Formula.size_iff, size_xor]
  rw [← hbn]
  dsimp only [M] at hsOL hsOR hsXL hsXR ⊢
  nlinarith

private theorem derives_edge_imp_maskedOr {E : Type*} {Γ : List (Formula E)} (p : E → Bool)
    {e : E} (hp : p e = true) :
    ∀ (es : List E), e ∈ es →
      DerivableInSymbolSize Γ (imp (var e) (maskedOr p es))
        (10 * countTautC * (es.length + 1) ^ 2) := by
  refine balancedSplit_rec
    (fun hmem => by cases hmem)
    (fun e' hmem => by
      simp only [List.mem_singleton] at hmem; subst hmem
      rw [maskedOr_singleton, hp]; simp only [↓reduceIte]
      have ht : DerivableInSymbolSize Γ (imp (var e) (var e)) (countTautC * (1 + 1)) :=
        derives_taut4 (Γ := Γ) (imp v0 v0) (by decide) (by decide)
          (var e) ⊥ ⊥ ⊥ (M := 1) le_rfl le_rfl le_rfl le_rfl
      exact ht.mono (by simp [countTautC]))
    (fun a b rest hL_lt hR_lt _ _ _ _ hsplit ihL ihR hmem => ?_)
  set l := a :: b :: rest
  set L := l.take (l.length / 2)
  set R := l.drop (l.length / 2)
  rw [maskedOr_cons_cons]
  set M := 2 * l.length + 1
  have hsL : (maskedOr p L).size ≤ M := size_maskedOr_le_of_le p (by omega)
  have hsR : (maskedOr p R).size ≤ M := size_maskedOr_le_of_le p (by omega)
  have hfinish : ∀ {side : List E} (hslt : side.length < l.length)
      (h : DerivableInSymbolSize Γ (imp (var e) (.or (maskedOr p L) (maskedOr p R)))
        ((imp (var e) (.or (maskedOr p L) (maskedOr p R))).size +
          countTautC * (M + 1) + 10 * countTautC * (side.length + 1) ^ 2)),
      DerivableInSymbolSize Γ (imp (var e) (.or (maskedOr p L) (maskedOr p R)))
        (10 * countTautC * (l.length + 1) ^ 2) := fun {side} hslt h => by
    refine h.mono ?_
    have hc : 100 ≤ countTautC := hundred_le_countTautC
    generalize countTautC = C at *
    have hsq : (side.length + 1) ^ 2 + (l.length + 1) ≤ (l.length + 1) ^ 2 := by
      have : side.length + 1 ≤ l.length := by omega
      nlinarith
    simp only [Proposition.size]
    dsimp only [M] at hsL hsR ⊢
    nlinarith
  rcases List.mem_append.mp (hsplit.symm ▸ hmem) with hL | hR
  · exact hfinish hL_lt (derives_taut4_mp1 (imp v0 v1) (imp v0 (.or v1 v2))
      (by decide) (by decide) (var e) (maskedOr p L) (maskedOr p R) ⊥ (M := M)
      (by simp [M]) hsL hsR (by simp [M]) (ihL hL))
  · exact hfinish hR_lt (derives_taut4_mp1 (imp v0 v2) (imp v0 (.or v1 v2))
      (by decide) (by decide) (var e) (maskedOr p L) (maskedOr p R) ⊥ (M := M)
      (by simp [M]) hsL hsR (by simp [M]) (ihR hR))

private theorem size_imps_negFormula_le {V : Type*} (ms : List (Literal V)) :
    (imps (ms.map Literal.negFormula) ⊥).size ≤ 4 * ms.length + 1 := by
  induction ms with
  | nil => simp [imps]
  | cons a t iht =>
    have ha : (Literal.negFormula a).size ≤ 3 := by
      rcases a with ⟨e, b⟩
      cases b <;> simp [Literal.negFormula, Proposition.size]
    simp only [List.map_cons, imps_cons, Proposition.size, List.length_cons]; omega

private theorem atLeastOneClause_dedup_spec {n : ℕ} (u : Fin (2 * n + 1)) :
    let ls := (CNF.atLeastOneClause u).dedup
    let es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
    (∀ l ∈ ls, l.2 = true ∧ vertexMask u l.1 = true) ∧ ls.length ≤ es.length := by
  intro ls es
  have hspec : ∀ l ∈ ls, l.2 = true ∧ vertexMask u l.1 = true := fun l hl => by
    have hmem := List.mem_dedup.mp hl
    simp only [CNF.atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and] at hmem
    obtain ⟨v, hv⟩ := hmem
    split_ifs at hv with huv
    injection hv with hl'; subst hl'
    refine ⟨rfl, ?_⟩
    simp only [vertexMask, countEdgeOfNe]
    split_ifs <;> simp
  refine ⟨hspec, ?_⟩
  have hinj : ls.toFinset.card ≤ ((ls.map Prod.fst).toFinset).card :=
    Finset.card_le_card_of_injOn Prod.fst
      (fun l hl => Finset.mem_coe.mpr (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨l, List.mem_toFinset.mp (Finset.mem_coe.mp hl), rfl⟩)))
      fun l₁ hl₁ l₂ hl₂ hEq => Prod.ext hEq
        ((hspec l₁ (List.mem_toFinset.mp (Finset.mem_coe.mp hl₁))).1.trans
          (hspec l₂ (List.mem_toFinset.mp (Finset.mem_coe.mp hl₂))).1.symm)
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup (CNF.atLeastOneClause u)),
    show es.length = (Finset.univ : Finset (CountEdge (2 * n + 1))).card from
      Finset.length_toList _]
  exact hinj.trans (Finset.card_le_univ _)

private theorem derives_strip_atLeastOneClause {n : ℕ} (u : Fin (2 * n + 1))
    (es : List (CountEdge (2 * n + 1))) (hes : ∀ e, e ∈ es)
    (ms : List (Literal (CountEdge (2 * n + 1)))) :
    (∀ l ∈ ms, l.2 = true ∧ vertexMask u l.1 = true) →
    ms.length ≤ es.length →
    DerivableInSymbolSize ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (Proposition.neg (maskedOr (vertexMask u) es)) (imps (ms.map Literal.negFormula) ⊥))
      (10 * countTautC * (es.length + 1) +
        (es.length - ms.length) * (25 * countTautC * (es.length + 1) ^ 2)) →
    DerivableInSymbolSize ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (Proposition.neg (maskedOr (vertexMask u) es)) ⊥)
      (10 * countTautC * (es.length + 1) +
        es.length * (25 * countTautC * (es.length + 1) ^ 2)) := by
  have hG_sz : (maskedOr (vertexMask u) es).size ≤ 2 * es.length + 1 := size_maskedOr_le _ es
  induction ms with
  | nil =>
    intro _ _ hder
    simpa only [List.map_nil, imps_nil, List.length_nil, Nat.sub_zero] using hder
  | cons l tl ih =>
    intro hms hlen hder
    obtain ⟨hl2, hlmask⟩ := hms l List.mem_cons_self
    have hnegF : Literal.negFormula l = Proposition.neg (var l.1) := by
      simp [Literal.negFormula, hl2]
    have hng_ne : DerivableInSymbolSize ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (Proposition.neg (maskedOr (vertexMask u) es)) (Proposition.neg (var l.1))) _ :=
      derives_taut4_mp1 (imp v0 v1) (imp (Proposition.neg v1) (Proposition.neg v0))
        (by decide) (by decide) (var l.1) (maskedOr (vertexMask u) es) ⊥ ⊥ (M := 2 * es.length + 1)
        (by simp) hG_sz (by simp) (by simp)
        (derives_edge_imp_maskedOr (Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula)
          (vertexMask u) hlmask es (hes l.1))
    set Rest := imps (tl.map Literal.negFormula) ⊥
    have hRest_sz : Rest.size ≤ 4 * es.length + 1 :=
      (size_imps_negFormula_le tl).trans (by simp only [List.length_cons] at hlen; omega)
    set M := 4 * es.length + 5
    simp only [List.map_cons, imps_cons, hnegF] at hder
    have hnext : DerivableInSymbolSize ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (Proposition.neg (maskedOr (vertexMask u) es)) Rest) _ :=
      derives_taut4_mp2 (imp v0 (imp v1 v2)) (imp v0 v1) (imp v0 v2)
        (by decide) (by decide)
        (Proposition.neg (maskedOr (vertexMask u) es)) (Proposition.neg (var l.1)) Rest ⊥ (M := M)
        (by simp only [Formula.size_neg, M]; omega)
        (by simp only [Formula.size_neg, Formula.size_var, M]; omega)
        (by dsimp only [M]; omega) (by simp [M]) hder hng_ne
    refine ih (fun x hx => hms x (List.mem_cons_of_mem _ hx)) (by simp at hlen; omega)
      (hnext.mono ?_)
    have hsubEq : es.length - tl.length = (es.length - (l :: tl).length) + 1 := by
      simp only [List.length_cons] at hlen ⊢; omega
    have hc : 100 ≤ countTautC := hundred_le_countTautC
    generalize countTautC = C at *
    have hsq : es.length + 1 ≤ (es.length + 1) ^ 2 :=
      Nat.le_mul_self _ |>.trans (by rw [pow_two])
    rw [hsubEq, Nat.add_mul, one_mul]
    simp only [Proposition.size]
    dsimp only [M]
    nlinarith

private theorem derives_neg_maskedOr_imp_bot {n : ℕ} (u : Fin (2 * n + 1)) :
    let es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
    DerivableInSymbolSize ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (Proposition.neg (maskedOr (vertexMask u) es)) ⊥)
      (10 * countTautC * (es.length + 1) +
        es.length * (25 * countTautC * (es.length + 1) ^ 2)) := by
  intro es
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  set G := maskedOr (vertexMask u) es
  have hG_sz : G.size ≤ 2 * es.length + 1 := size_maskedOr_le _ es
  set ls := (CNF.atLeastOneClause u).dedup
  obtain ⟨hls_spec, hls_len⟩ := atLeastOneClause_dedup_spec u
  change ∀ l ∈ ls, l.2 = true ∧ vertexMask u l.1 = true at hls_spec
  change ls.length ≤ es.length at hls_len
  have hcl_mem : imps (ls.map Literal.negFormula) ⊥ ∈ Γ :=
    List.mem_map.mpr ⟨CNF.atLeastOneClause u, CNF.mem_countTwo.mpr (Or.inl ⟨u, rfl⟩), rfl⟩
  have hcl_sz := size_imps_negFormula_le ls
  set M := 4 * es.length + 5
  have hlift : DerivableInSymbolSize Γ
      (imp (Proposition.neg G) (imps (ls.map Literal.negFormula) ⊥)) _ :=
    derives_taut4_mp1 v0 (imp v1 v0) (by decide) (by decide)
      (imps (ls.map Literal.negFormula) ⊥) (Proposition.neg G) ⊥ ⊥ (M := M)
      (by dsimp only [M]; omega) (by simp only [Formula.size_neg, M]; omega)
      (by simp [M]) (by simp [M]) (DerivableInSymbolSize.dHyp hcl_mem)
  refine derives_strip_atLeastOneClause u es (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))
    ls hls_spec hls_len (hlift.mono ?_)
  have hc : 100 ≤ countTautC := hundred_le_countTautC
  generalize countTautC = C at *
  simp only [Proposition.size]
  dsimp only [M]
  exact (show _ ≤ 10 * C * (es.length + 1) by nlinarith).trans (Nat.le_add_right _ _)

private theorem derives_vertex_maskedXor_true {n : ℕ} (u : Fin (2 * n + 1)) :
    let es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
    DerivableInSymbolSize ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Formula.iff (maskedXor (vertexMask u) es) (boolConst true))
      (1000 * countTautC * (es.length + 1) ^ 4) := by
  intro es
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  set G := maskedOr (vertexMask u) es
  set X := maskedXor (vertexMask u) es
  have hG_sz : G.size ≤ 2 * es.length + 1 := size_maskedOr_le _ es
  have hX_sz : X.size ≤ 10 * (es.length + 1) ^ 3 := size_maskedXor_le _ es
  have hG_der : DerivableInSymbolSize Γ G _ :=
    derives_taut4_mp1 (imp (Proposition.neg v0) ⊥) v0 (by decide) (by decide)
      G ⊥ ⊥ ⊥ (M := 2 * es.length + 1) hG_sz (by simp) (by simp) (by simp)
      (derives_neg_maskedOr_imp_bot u)
  have hGX := derives_maskedOr_iff_maskedXor u es (Finset.nodup_toList _)
  set M := 10 * (es.length + 1) ^ 3
  have hm3 : 1 ≤ (es.length + 1) ^ 3 := Nat.one_le_pow 3 (es.length + 1) (Nat.succ_pos _)
  have hG_le : G.size ≤ M := by
    have h1 : es.length + 1 ≤ (es.length + 1) ^ 3 :=
      (pow_one _).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    dsimp only [M]; omega
  refine (derives_taut4_mp2 v0 (Formula.iff v0 v1) (Formula.iff v1 (boolConst true))
      (by decide) (by decide) G X ⊥ ⊥ (M := M) hG_le hX_sz
      (by simp [M]; omega) (by simp [M]; omega) hG_der hGX).mono ?_
  have hc : 100 ≤ countTautC := hundred_le_countTautC
  generalize countTautC = C at *
  have hGX_le : 100 * C * treeNodes es.length * (es.length + 1) ^ 3 ≤
      200 * C * (es.length + 1) ^ 4 :=
    treeNodes_mul_pow_le (c := 100) (C := C) (a := es.length) (b := es.length) (k := 3) le_rfl
  have hbc := size_boolConst_le (V := CountEdge (2 * n + 1)) true
  have hpow34 : (es.length + 1) ^ 3 ≤ (es.length + 1) ^ 4 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hpow14 : es.length + 1 ≤ (es.length + 1) ^ 4 :=
    (pow_one _).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have hespow : es.length * (25 * C * (es.length + 1) ^ 2) ≤ 25 * C * (es.length + 1) ^ 4 :=
    calc es.length * (25 * C * (es.length + 1) ^ 2)
        ≤ (es.length + 1) * (25 * C * (es.length + 1) ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = 25 * C * (es.length + 1) ^ 3 := by ring
      _ ≤ 25 * C * (es.length + 1) ^ 4 := Nat.mul_le_mul_left _ hpow34
  simp only [Formula.size_iff]
  dsimp only [M, G, X] at hG_sz hG_le hX_sz ⊢
  change _ ≤ _
  nlinarith

private theorem foldl_xor_vertexMask_false {n : ℕ} (e : CountEdge (2 * n + 1)) :
    ((List.finRange (2 * n + 1)).map fun u => (vertexMask u, true)).foldl
      (fun acc pc => acc ^^ pc.1 e) false = false := by
  rw [List.foldl_map]
  have haux : ∀ (ls : List (Fin (2 * n + 1))) (b : Bool), ls.Nodup →
      ls.foldl (fun acc u => acc ^^ vertexMask u e) b =
        (b ^^ decide (e.val.1 ∈ ls) ^^ decide (e.val.2 ∈ ls)) := by
    intro ls
    induction ls with
    | nil => intro b _; simp
    | cons a t ih =>
      intro b hnd
      obtain ⟨ha, hndt⟩ := List.nodup_cons.mp hnd
      rw [List.foldl_cons, ih _ hndt]
      by_cases h1 : e.val.1 = a
      · subst h1
        have h2 : e.val.2 ≠ e.val.1 := e.property.ne.symm
        simp only [vertexMask, true_or, decide_true, List.mem_cons, h2, false_or, ha,
          decide_false]
        cases b <;> cases decide (e.val.2 ∈ t) <;> rfl
      · by_cases h2 : e.val.2 = a
        · subst h2
          simp only [vertexMask, or_true, decide_true, List.mem_cons, h1, false_or, ha,
            decide_false]
          cases b <;> cases decide (e.val.1 ∈ t) <;> rfl
        · simp only [vertexMask, h1, h2, or_self, decide_false, Bool.xor_false, List.mem_cons,
            false_or]
  rw [haux _ false (List.nodup_finRange _)]
  simp [List.mem_finRange]

private theorem foldl_xor_true_odd (n : ℕ) :
    ((List.finRange (2 * n + 1)).map fun u : Fin (2 * n + 1) => (vertexMask u, true)).foldl
      (fun acc pc => acc ^^ pc.2) false = true := by
  rw [List.foldl_map]
  have haux : ∀ (m : ℕ) (ls : List (Fin m)) (b : Bool),
      ls.foldl (fun acc _ => acc ^^ true) b = if ls.length % 2 = 0 then b else !b := by
    intro m ls
    induction ls with
    | nil => intro b; simp
    | cons _ t ih =>
      intro b
      rw [List.foldl_cons, ih, List.length_cons]
      cases b <;> rcases Nat.mod_two_eq_zero_or_one t.length with h | h <;> simp [h] <;> omega
  rw [haux _ _ false, List.length_finRange]
  have hodd : (2 * n + 1) % 2 = 1 := by omega
  simp [hodd]

private theorem treeNodes_mul_cubic_le (m a b c d : ℕ) (h : 2 * a * (b + c) ≤ d) :
    a * treeNodes m * (b * (m + 1) ^ 3 + c) ≤ d * (m + 1) ^ 4 := by
  have hm3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m)
  have htn : treeNodes m ≤ 2 * (m + 1) := (treeNodes_le m).trans (by omega)
  have hbc : b * (m + 1) ^ 3 + c ≤ (b + c) * (m + 1) ^ 3 := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right c hm3) _
  calc a * treeNodes m * (b * (m + 1) ^ 3 + c)
      ≤ a * (2 * (m + 1)) * ((b + c) * (m + 1) ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left a htn) hbc
    _ = (2 * a * (b + c)) * (m + 1) ^ 4 := by ring
    _ ≤ d * (m + 1) ^ 4 := Nat.mul_le_mul_right _ h

private theorem derives_maskedXor_false_bot {E : Type*} {Γ : List (Formula E)} (es : List E)
    (hnd : es.Nodup) :
    DerivableInSymbolSize Γ (Formula.iff (maskedXor (fun _ => false) es) ⊥)
      (600000000000000 * (es.length + 1) ^ 4) :=
  (maskedXor_false_iff_bot (Γ := Γ) es hnd).derivableInSymbolSize.mono
    (treeNodes_mul_cubic_le _ _ _ _ _ (by decide))

private theorem derives_maskedXor_xor_comb {E : Type*} {Γ : List (Formula E)}
    (p₁ p₂ : E → Bool) (es : List E) :
    DerivableInSymbolSize Γ
      (Formula.iff (xor (maskedXor p₁ es) (maskedXor p₂ es))
        (maskedXor (fun e => p₁ e ^^ p₂ e) es))
      (40000000000000000 * (es.length + 1) ^ 4) :=
  (maskedXor_xor_iff (Γ := Γ) p₁ p₂ es).derivableInSymbolSize.mono
    (treeNodes_mul_cubic_le _ _ _ _ _ (by decide))

private theorem derives_bot_of_maskedXor_handshake {E : Type*} {Γ : List (Formula E)}
    (es : List E) (hnd : es.Nodup) (items : List ((E → Bool) × Bool)) (B : ℕ)
    (hitems : ∀ pc ∈ items,
      DerivableInSymbolSize Γ (Formula.iff (maskedXor pc.1 es) (boolConst pc.2)) B)
    (hmask : ∀ e, items.foldl (fun acc pc => acc ^^ pc.1 e) false = false)
    (hcharge : items.foldl (fun acc pc => acc ^^ pc.2) false = true) :
    DerivableInSymbolSize Γ ⊥ (10 ^ 17 * (items.length + 1) * (B + (es.length + 1) ^ 4)) := by
  set m := es.length
  have hm3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m)
  have hm34 : (m + 1) ^ 3 ≤ (m + 1) ^ 4 :=
    Nat.pow_le_pow_right (Nat.succ_pos m) (by decide)
  have hfold : ∀ vs : List ((E → Bool) × Bool), (∀ pc ∈ vs, pc ∈ items) →
      let p : E → Bool := fun e => vs.foldl (fun acc pc => acc ^^ pc.1 e) false
      let c : Bool := vs.foldl (fun acc pc => acc ^^ pc.2) false
      DerivableInSymbolSize Γ (Formula.iff (maskedXor p es) (boolConst c))
        (600000000000000 * (m + 1) ^ 4 +
          vs.length * (B + 50000000000000000 * (m + 1) ^ 4)) := by
    intro vs hvs
    induction vs using List.reverseRecOn with
    | nil =>
      simpa only [List.foldl_nil, List.length_nil, zero_mul, add_zero, boolConst,
        Bool.false_eq_true, ↓reduceIte] using derives_maskedXor_false_bot (Γ := Γ) es hnd
    | append_singleton vs pc ih =>
      have ih' := ih fun x hx => hvs x (List.mem_append_left [pc] hx)
      have hpc := hitems pc (hvs pc (List.mem_append_right vs List.mem_cons_self))
      let p_vs : E → Bool := fun e => vs.foldl (fun acc q => acc ^^ q.1 e) false
      let c_vs : Bool := vs.foldl (fun acc q => acc ^^ q.2) false
      let p_next : E → Bool := fun e => (vs ++ [pc]).foldl (fun acc q => acc ^^ q.1 e) false
      have hmask_eq : (fun e => p_vs e ^^ pc.1 e) = p_next := funext fun e => by
        simp [p_vs, p_next]
      have hcomb : DerivableInSymbolSize Γ
          (Formula.iff (xor (maskedXor p_vs es) (maskedXor pc.1 es)) (maskedXor p_next es))
          (40000000000000000 * (m + 1) ^ 4) :=
        hmask_eq ▸ derives_maskedXor_xor_comb (Γ := Γ) p_vs pc.1 es
      have hA : (maskedXor p_vs es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le p_vs es
      have hB : (maskedXor pc.1 es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le pc.1 es
      have hD : (maskedXor p_next es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le p_next es
      have hsc := (tpl_stepConst (Γ := Γ) c_vs pc.2 (maskedXor p_vs es) (maskedXor pc.1 es)
          (maskedXor p_next es) hA hB hD).derivableInSymbolSize
      have hstep := ((hsc.dMp ih').dMp hpc).dMp hcomb
      have hch_eq : (c_vs ^^ pc.2) = (vs ++ [pc]).foldl (fun acc q => acc ^^ q.2) false := by
        simp [c_vs]
      rw [hch_eq] at hstep
      refine hstep.mono ?_
      have hbc2 := size_boolConst_le (V := E) pc.2
      have hbc3 := size_boolConst_le (V := E) ((vs ++ [pc]).foldl (fun acc q => acc ^^ q.2) false)
      simp only [Proposition.size, Formula.size_iff, size_xor, List.length_append,
        List.length_singleton, Nat.add_mul, one_mul]
      omega
  have htop := hfold items (fun _ h => h)
  have hmask' : (fun e => items.foldl (fun acc pc => acc ^^ pc.1 e) false) = fun _ => false :=
    funext hmask
  rw [hmask', hcharge] at htop
  have hfalse : DerivableInSymbolSize Γ (Formula.iff (maskedXor (fun _ => false) es) ⊥)
      (600000000000000 * (m + 1) ^ 4) :=
    derives_maskedXor_false_bot (Γ := Γ) es hnd
  have hFsz : (maskedXor (fun _ => false) es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le _ es
  have hcontra := (tpl_contra (Γ := Γ) (maskedXor (fun _ => false) es) hFsz).derivableInSymbolSize
  refine ((hcontra.dMp htop).dMp hfalse).mono ?_
  have hitemB : items.length * B ≤ (items.length + 1) * B :=
    Nat.mul_le_mul_right B (Nat.le_succ _)
  have h10 : 10 ^ 17 = 100000000000000000 := by decide
  rw [h10]
  simp only [Proposition.size, Formula.size_iff, Bot.bot]
  have hlin : 100000000000000000 * (items.length + 1) * (B + (m + 1) ^ 4) =
      100000000000000000 * ((items.length + 1) * B) +
      100000000000000000 * (items.length * (m + 1) ^ 4) +
      100000000000000000 * (m + 1) ^ 4 := by ring
  have hsum : items.length * (B + 50000000000000000 * (m + 1) ^ 4) =
      items.length * B + 50000000000000000 * (items.length * (m + 1) ^ 4) := by ring
  rw [hlin, hsum]
  omega

end UpperBound

/-- Explicit polynomial total-symbol-size upper bound for ordinary non-extended `Frege` refutations
of `Count₂(2n + 1)`. -/
def countTwoFregeSizeBound (n : ℕ) : ℕ :=
  10 ^ 17 * (2 * n + 2) *
    (1000 * countTautC * ((2 * n + 1) ^ 2 + 1) ^ 4 + ((2 * n + 1) ^ 2 + 1) ^ 4)

/-- `countTwoFregeSizeBound` is polynomially bounded in `n`. -/
theorem polynomiallyBounded_countTwoFregeSizeBound :
    PolynomiallyBounded countTwoFregeSizeBound := by
  unfold countTwoFregeSizeBound
  fun_prop

/-- **Polynomial-size non-extended `Frege` upper bound for `Count₂(2n + 1)`**: ordinary
Hilbert–Frege (`Frege.IsProof`) refutes `CNF.countTwo (2 * n + 1)` with total symbol size at most
`countTwoFregeSizeBound n` (`O(n ^ 9)`). -/
theorem exists_isProof_symbolSize_countTwo (n : ℕ) :
    ∃ L, IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L ∧
      ⊥ ∈ L ∧ proofSize L ≤ countTwoFregeSizeBound n := by
  set es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
  set items := (List.finRange (2 * n + 1)).map fun u => (vertexMask u, true)
  have hitems : ∀ pc ∈ items,
      DerivableInSymbolSize ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Formula.iff (maskedXor pc.1 es) (boolConst pc.2))
      (1000 * countTautC * (es.length + 1) ^ 4) := by
    intro pc hpc
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hpc
    exact derives_vertex_maskedXor_true u
  obtain ⟨L, hL, hbot, hsz⟩ :=
    derives_bot_of_maskedXor_handshake es (Finset.nodup_toList _) items
      (1000 * countTautC * (es.length + 1) ^ 4)
      hitems (fun e => foldl_xor_vertexMask_false e) (foldl_xor_true_odd n)
  refine ⟨L, hL, hbot, hsz.trans ?_⟩
  have hlen_items : items.length + 1 = 2 * n + 2 := by simp [items]
  have hlen_es : es.length ≤ (2 * n + 1) ^ 2 := by
    rw [show es.length = Fintype.card (CountEdge (2 * n + 1)) from Finset.length_toList _]
    have hle : Fintype.card (CountEdge (2 * n + 1)) ≤
        Fintype.card (Fin (2 * n + 1) × Fin (2 * n + 1)) := Fintype.card_subtype_le _
    simpa [Fintype.card_prod, Fintype.card_fin, pow_two] using hle
  have hpow4 : (es.length + 1) ^ 4 ≤ ((2 * n + 1) ^ 2 + 1) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  rw [hlen_items]
  unfold countTwoFregeSizeBound
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hpow4) hpow4)

/-- **Unconditional superpolynomial separation of `Frege` from `AC⁰`-Frege on the `MOD₂` Counting
Principle (`Count₂`)** [Ajtai1990], [BeameEtAl1996]: for every fixed alternation depth `d`, no
polynomially bounded function translates ordinary `Frege` refutations of `Count₂(2n + 1)` into
depth-`d` `Frege` refutations. The explicit bounds behind it are the stretched-exponential lower
bound `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256)` at depth `d`, for `256 ^ (2 * 4 ^ d) ≤ n`
(`two_pow_le_symbolSize_of_countTwo_refutation`), and the polynomial upper bound
`countTwoFregeSizeBound n` (`exists_isProof_symbolSize_countTwo`). -/
theorem not_exists_polynomiallyBounded_bdFrege_simulates_countTwo (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L ∧
        ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L' ∧
        ⊥ ∈ L' ∧ (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s := by
  rintro ⟨f, hf, hsim⟩
  obtain ⟨k, hfk⟩ := hf.comp polynomiallyBounded_countTwoFregeSizeBound
  rw [Filter.EventuallyLE, Filter.eventually_atTop] at hfk
  obtain ⟨n₁, hn₁⟩ := hfk
  obtain ⟨n₀, hn₀⟩ := exists_forall_pow_lt_symbolSize_of_countTwo_refutation d k
  let N := max n₀ n₁
  obtain ⟨L', hL', hbot', hdep', hsz'⟩ := hsim N (countTwoFregeSizeBound N)
    (exists_isProof_symbolSize_countTwo N)
  have hlb := hn₀ N (le_max_left ..) L' hL' hbot' hdep'
  have hub := hsz'.trans (hn₁ N (le_max_right ..))
  omega

end Cslib.Logic.PL.Frege

