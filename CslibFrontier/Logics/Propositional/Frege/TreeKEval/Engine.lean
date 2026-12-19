/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.TreeKEval.DMFrege
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parametric matching-tree `k`-evaluation interface (`TreeSystem`, `TreeKEval`) and stage budgets

Abstract matching-tree interface, inductive switching update, and stretched-exponential stage
budget arithmetic shared by bounded-depth Frege (`AC⁰`-Frege) lower bounds.

## Main definitions

* `Cslib.Logic.PL.Frege.stageBound`: backwards free-coordinate budget across switching stages.
* `Cslib.Logic.PL.Frege.TreeSystem`, `Cslib.Logic.PL.Frege.TreeSystem.IsValid`: abstract
  matching-tree system interface and validity predicate.
* `Cslib.Logic.PL.Frege.TreeKEval`, `Cslib.Logic.PL.Frege.TreeKEval.dnfOf`,
  `Cslib.Logic.PL.Frege.TreeKEval.stepTree`, `Cslib.Logic.PL.Frege.TreeKEval.step`: depth-`j`
  matching-tree `k`-evaluation and inductive switching step.

## Main results

* `Cslib.Logic.PL.Frege.stageBound_le_of_floor`,
  `Cslib.Logic.PL.Frege.two_pow_floor_div_le_of_stageBound`,
  `Cslib.Logic.PL.Frege.exists_forall_pow_lt_two_pow_floor_div`: stretched-exponential stage
  budget arithmetic and superpolynomial dominance of `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / C)`.
* `Cslib.Logic.PL.Frege.TreeKEval.evalOrIff_of_dnfTree`,
  `Cslib.Logic.PL.Frege.TreeKEval.eval_disjuncts_iff`: local `OR` soundness/completeness from
  relative DNF witnesses and top-level disjunct characterization.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
-/

public section

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL.PHP

/-! ### Stage-wise switching budget and stretched-exponential arithmetic -/

/-- Backwards free-coordinate budget across switching stages:
`stageBound C s 0 = 32 * s` and `stageBound C s (k + 1) = C * s * (stageBound C s k) ^ 4`. -/
@[expose] def stageBound (C s : ℕ) : ℕ → ℕ
  | 0 => 32 * s
  | k + 1 => C * s * (stageBound C s k) ^ 4

theorem thirtytwo_mul_le_stageBound {C : ℕ} (hC : 32 ≤ C) (s k : ℕ) (hs : 1 ≤ s) :
    32 * s ≤ stageBound C s k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (Nat.mul_le_mul_right s hC).trans
      (Nat.le_mul_of_pos_right (C * s) (Nat.pow_pos (by omega)))

private theorem stageBound_le_pow {C : ℕ} (hC : 32 ≤ C) (s k : ℕ) (hs : 1 ≤ s) :
    stageBound C s k ≤ (C * s) ^ (2 * 4 ^ k) := by
  have hCs : 1 ≤ C * s := Nat.mul_pos (by omega) hs
  have hstrong : stageBound C s k ≤ (C * s) ^ (2 * 4 ^ k - 1) := by
    induction k with
    | zero => exact (Nat.mul_le_mul_right s hC).trans (by simp)
    | succ k ih =>
      have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
      calc stageBound C s (k + 1)
          ≤ C * s * ((C * s) ^ (2 * 4 ^ k - 1)) ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih 4)
        _ = (C * s) ^ (1 + 4 * (2 * 4 ^ k - 1)) := by
            rw [← pow_mul, ← pow_succ', add_comm, mul_comm 4]
        _ ≤ (C * s) ^ (2 * 4 ^ (k + 1) - 1) :=
            Nat.pow_le_pow_right hCs (by
              rw [pow_succ]
              omega)
  exact hstrong.trans (Nat.pow_le_pow_right hCs (Nat.sub_le _ 1))

private theorem le_floor_rpow_iff {m n d : ℕ} :
    m ≤ Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) ↔ m ^ (2 * 4 ^ d) ≤ n := by
  have hkpos : 0 < 2 * 4 ^ d := by
    have := Nat.one_le_pow d 4 (by omega)
    omega
  rw [Nat.le_floor_iff (by positivity)]
  have h : m ^ (2 * 4 ^ d) ≤ n ↔ (m : ℝ) ≤ (n : ℝ) ^ (1 / ((2 * 4 ^ d : ℕ) : ℝ)) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
      Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h.symm

theorem stageBound_le_of_floor {C : ℕ} (hC : 32 ≤ C) (n d : ℕ) (hn : C ^ (2 * 4 ^ d) ≤ n) :
    let s := Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / C
    1 ≤ s ∧ stageBound C s d ≤ n := by
  set s := Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / C
  have hs1 : 1 ≤ s := Nat.div_pos (le_floor_rpow_iff.mpr hn) (by omega)
  exact ⟨hs1, (stageBound_le_pow hC s d hs1).trans (le_floor_rpow_iff.mp (Nat.mul_div_le _ C))⟩

/-- Lift a `stageBound C`-gated size lower bound to an unconditional stretched-exponential bound
`2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / C) ≤ M` (handling small `n < C ^ (2 * 4 ^ d)` via `1 ≤ M`). -/
theorem two_pow_floor_div_le_of_stageBound {C : ℕ} (hC : 32 ≤ C) {n d M : ℕ} (h1 : 1 ≤ M)
    (hmain : ∀ s, 1 ≤ s → stageBound C s d ≤ n → 2 ^ s ≤ M) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / C) ≤ M := by
  by_cases hn : C ^ (2 * 4 ^ d) ≤ n
  · obtain ⟨hs1, hbd⟩ := stageBound_le_of_floor hC n d hn
    exact hmain _ hs1 hbd
  · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge (mt le_floor_rpow_iff.mp hn)), pow_zero]
    exact h1

private theorem exists_forall_pow_lt_two_pow (A B : ℕ) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s ≥ s₀, (A * (s + 1)) ^ B < 2 ^ s := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · exact ⟨1, le_rfl, fun s hs => by simpa using Nat.one_lt_two_pow (by omega)⟩
  · let C := 4 * B * (A + 1) + 1
    refine ⟨2 * B * C + 1, by omega, fun s hs => ?_⟩
    set q := s / (2 * B)
    have hqC : C ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    have hq1 : 1 ≤ q := by
      dsimp only [C] at hqC
      omega
    have h2Bq_le : 2 * B * q ≤ s := Nat.mul_div_le s (2 * B)
    have hs_lt : s < q * (2 * B) + 2 * B := Nat.lt_div_mul_add (a := s) (b := 2 * B) (by omega)
    have hqlt : q < 2 ^ q := Nat.lt_two_pow_self
    have hbase : A * (s + 1) < 2 ^ (2 * q) := by
      have h3 : A * (s + 1) ≤ C * q :=
        (Nat.mul_le_mul_left A (show s + 1 ≤ 4 * B * q by nlinarith)).trans <| by
          dsimp only [C]
          nlinarith [Nat.mul_le_mul_left (4 * B * q) (Nat.le_succ A)]
      calc A * (s + 1) ≤ C * q := h3
        _ < 2 ^ q * 2 ^ q := Nat.mul_lt_mul_of_lt_of_lt (hqC.trans_lt hqlt) hqlt
        _ = 2 ^ (2 * q) := by rw [← pow_add, two_mul]
    calc (A * (s + 1)) ^ B < (2 ^ (2 * q)) ^ B := Nat.pow_lt_pow_left hbase (by omega)
      _ = 2 ^ (2 * B * q) := by rw [← pow_mul, show 2 * q * B = 2 * B * q by ring]
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) h2Bq_le

/-- For every constant `C ≥ 1`, depth `d`, and exponent `c`, the stretched exponential
`2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / C)` eventually dominates `n ^ c`. -/
theorem exists_forall_pow_lt_two_pow_floor_div {C : ℕ} (hC : 1 ≤ C) (d c : ℕ) :
    ∃ n₀ : ℕ, C ^ (2 * 4 ^ d) ≤ n₀ ∧
      ∀ n ≥ n₀, n ^ c < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / C) := by
  set k := 2 * 4 ^ d
  obtain ⟨s₀, hs₀1, hs₀⟩ := exists_forall_pow_lt_two_pow C (c * k)
  refine ⟨(C * s₀) ^ k, Nat.pow_le_pow_left (Nat.le_mul_of_pos_right C hs₀1) k, fun n hn => ?_⟩
  set f := Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ)))
  set s := f / C
  have hsge : s₀ ≤ s := (Nat.le_div_iff_mul_le hC).mpr <| by
    rw [mul_comm]
    exact le_floor_rpow_iff.mpr hn
  have hnlt : n < (C * (s + 1)) ^ k := by
    by_contra hge
    have hfl : C * (s + 1) ≤ f := le_floor_rpow_iff.mpr (not_lt.mp hge)
    have hdiv : f < s * C + C := Nat.lt_div_mul_add (a := f) (b := C) hC
    nlinarith
  exact (Nat.pow_le_pow_left hnlt.le c).trans_lt <| by
    rw [← pow_mul, mul_comm k c]
    exact hs₀ s hsge

/-! ### Abstract matching-tree system (`TreeSystem`) and `k`-evaluation (`TreeKEval`) -/

/-- Abstract matching-tree system interface supporting `k`-evaluations for `DMFrege` and `Frege`. -/
structure TreeSystem (R T : Type*) where
  /-- Refinement/extension preorder on partial restrictions `R`. -/
  extendsRel : R → R → Prop
  /-- Reflexivity of `extendsRel`. -/
  extends_refl : ∀ ρ, extendsRel ρ ρ
  /-- Transitivity of `extendsRel`. -/
  extends_trans : ∀ {a b c}, extendsRel a b → extendsRel b c → extendsRel a c
  /-- Remaining free capacity (free holes or free vertex pairs) of a restriction `ρ`. -/
  freeCount : R → ℕ
  /-- Query height of a decision tree `t : T`. -/
  height : T → ℕ
  /-- Output-bit negation on decision trees. -/
  neg : T → T
  /-- Constant leaf decision tree. -/
  leaf : Bool → T
  /-- List of `(leafRestriction, outputBit)` pairs reached by evaluating `t` under `ρ`. -/
  leaves : R → T → List (R × Bool)
  /-- Constant leaves have height `0`. -/
  height_leaf : ∀ b, height (leaf b) = 0
  /-- Negation preserves height. -/
  height_neg : ∀ t, height (neg t) = height t
  /-- Negation is an involution. -/
  neg_neg : ∀ t, neg (neg t) = t
  /-- Evaluating a constant leaf returns the singleton `[(ρ, b)]`. -/
  leaves_leaf : ∀ ρ b, leaves ρ (leaf b) = [(ρ, b)]
  /-- Evaluating a negated tree flips every leaf bit. -/
  leaves_neg : ∀ ρ t, leaves ρ (neg t) = (leaves ρ t).map fun p => (p.1, !p.2)
  /-- Every leaf restriction extends `ρ` and consumes at most `height t` free coordinates. -/
  extends_and_free_sub_le : ∀ {ρ π t b}, (π, b) ∈ leaves ρ t →
    extendsRel π ρ ∧ freeCount ρ - height t ≤ freeCount π
  /-- Any tree of height at most `freeCount ρ` has at least one reachable leaf. -/
  exists_mem_leaves_of_height_le : ∀ {ρ t}, height t ≤ freeCount ρ →
    ∃ π b, (π, b) ∈ leaves ρ t
  /-- Extending a reached leaf fixes the tree's output to that leaf's bit. -/
  leaves_of_extends_mem_leaves : ∀ {ρ π τ t b}, (π, b) ∈ leaves ρ t →
    extendsRel τ π → leaves τ t = [(τ, b)]
  /-- Every leaf reached from an extension `σ` of `ρ` refines a leaf reached from `ρ`. -/
  exists_mem_leaves_of_mem_leaves_of_extends : ∀ {ρ σ π t b}, extendsRel σ ρ →
    (π, b) ∈ leaves σ t → ∃ π₀, (π₀, b) ∈ leaves ρ t ∧ extendsRel π π₀

/-- A tree `t` is valid under `ρ` when every reachable leaf outputs `true`. -/
@[expose] def TreeSystem.IsValid {R T : Type*} (S : TreeSystem R T) (ρ : R) (t : T) : Prop :=
  ∀ π b, (π, b) ∈ S.leaves ρ t → b = true

theorem TreeSystem.IsValid.mono {R T : Type*} {S : TreeSystem R T} {ρ σ : R} {t : T}
    (hval : S.IsValid ρ t) (hσρ : S.extendsRel σ ρ) : S.IsValid σ t := fun _ b hmem =>
  let ⟨π₀, hπ₀, _⟩ := S.exists_mem_leaves_of_mem_leaves_of_extends hσρ hmem
  hval π₀ b hπ₀

theorem TreeSystem.not_isValid_leaf_false {R T : Type*} (S : TreeSystem R T) (ρ : R) :
    ¬ S.IsValid ρ (S.leaf false) := fun h => by
  have h1 := h ρ false (S.leaves_leaf ρ false ▸ List.mem_cons_self)
  cases h1

/-- Abstract depth-`j` matching-tree `k`-evaluation over a `TreeSystem`. -/
structure TreeKEval {V R T : Type*} (S : TreeSystem R T) (s : ℕ)
    (𝒮 : Finset (DMFormula V)) (j : ℕ) where
  /-- Base restriction reached at depth `j`. -/
  ρ : R
  /-- Decision tree assigned to each De Morgan formula. -/
  tree : DMFormula V → T
  /-- Every formula in `𝒮` of depth `≤ j` has tree height `< 2 * s`. -/
  heightLt : ∀ f ∈ 𝒮, f.depth ≤ j → S.height (tree f) < 2 * s
  /-- `tree` commutes with De Morgan negation. -/
  treeNeg : ∀ f, tree f.neg = S.neg (tree f)
  /-- The empty disjunction `⊥ = .or []` maps to `leaf false`. -/
  treeOrNil : tree (.or []) = S.leaf false
  /-- Exact local `OR` soundness/completeness on extensions of `ρ`. -/
  evalOrIff : ∀ f ∈ 𝒮, f.depth ≤ j → ∀ fs, f = .or fs →
    ∀ τ, S.extendsRel τ ρ → ∀ b, S.leaves τ (tree f) = [(τ, b)] →
      (b = true ↔ ∃ g ∈ fs, S.leaves τ (tree g) = [(τ, true)])

namespace TreeKEval

section
variable {V R T : Type*} {S : TreeSystem R T} {s j : ℕ} {𝒮 : Finset (DMFormula V)}

/-- Relative DNF formed from the `true`-leaves of the children `fs` above `E.ρ`, using `diff` to
subtract the base restriction `E.ρ`. -/
@[expose] def dnfOf (diff : R → R → R) (E : TreeKEval S s 𝒮 j) (fs : List (DMFormula V)) :
    List R :=
  fs.flatMap fun g => ((S.leaves E.ρ (E.tree g)).filter Prod.snd).map fun p => diff p.1 E.ρ

/-- Membership characterization for `TreeKEval.dnfOf`. -/
theorem mem_dnfOf_iff (diff : R → R → R) (E : TreeKEval S s 𝒮 j) {fs : List (DMFormula V)} {δ : R} :
    δ ∈ E.dnfOf diff fs ↔
      ∃ g ∈ fs, ∃ π, (π, true) ∈ S.leaves E.ρ (E.tree g) ∧ δ = diff π E.ρ := by
  simp only [dnfOf, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists]
  exact ⟨fun ⟨g, hg, π, b, ⟨hmem, hb⟩, hδ⟩ =>
    ⟨g, hg, π, by cases b <;> [cases hb; exact hmem], hδ.symm⟩,
    fun ⟨g, hg, π, hmem, hδ⟩ => ⟨g, hg, π, true, ⟨hmem, rfl⟩, hδ.symm⟩⟩

/-- Exact local `OR` soundness and completeness for a decision tree `t` whose `true`- and
`false`-leaves over `ρ'` witness the relative DNF `E.dnfOf diff fs`. -/
theorem evalOrIff_of_dnfTree (E : TreeKEval S s 𝒮 j) {diff : R → R → R}
    {consistent : R → R → Prop} {ρ' τ : R} {t : T}
    (hρ'Ext : S.extendsRel ρ' E.ρ) (hτρ' : S.extendsRel τ ρ')
    {fs : List (DMFormula V)} {b : Bool} (hleaf : S.leaves τ t = [(τ, b)])
    (htrue : ∀ {σ}, (σ, true) ∈ S.leaves ρ' t → ∃ δ ∈ E.dnfOf diff fs, S.extendsRel σ δ)
    (hfalse : ∀ {σ}, (σ, false) ∈ S.leaves ρ' t → ∀ δ ∈ E.dnfOf diff fs, ¬consistent σ δ)
    (hext_diff : ∀ {σ π}, S.extendsRel σ E.ρ → S.extendsRel π E.ρ →
      S.extendsRel σ (diff π E.ρ) → S.extendsRel σ π)
    (hcons : ∀ {σ π}, S.extendsRel τ σ → S.extendsRel τ π → consistent σ (diff π E.ρ)) :
    b = true ↔ ∃ g ∈ fs, S.leaves τ (E.tree g) = [(τ, true)] := by
  obtain ⟨σ, hσleaf, hτσ⟩ :=
    S.exists_mem_leaves_of_mem_leaves_of_extends hτρ' (hleaf ▸ List.mem_cons_self)
  constructor
  · rintro rfl
    obtain ⟨δ, hδmem, hσδ⟩ := htrue hσleaf
    obtain ⟨g, hg, π, hπleaf, rfl⟩ := (E.mem_dnfOf_iff diff).mp hδmem
    exact ⟨g, hg, S.leaves_of_extends_mem_leaves hπleaf
      (S.extends_trans hτσ (hext_diff
        (S.extends_trans (S.extends_and_free_sub_le hσleaf).1 hρ'Ext)
        (S.extends_and_free_sub_le hπleaf).1 hσδ))⟩
  · rintro ⟨g, hg, hgleaf⟩
    obtain ⟨π, hπleaf, hτπ⟩ := S.exists_mem_leaves_of_mem_leaves_of_extends
      (S.extends_trans hτρ' hρ'Ext) (hgleaf ▸ List.mem_cons_self)
    have hδmem := (E.mem_dnfOf_iff diff).mpr ⟨g, hg, π, hπleaf, rfl⟩
    cases b with
    | true => rfl
    | false => exact absurd (hcons hτσ hτπ) (hfalse hσleaf _ hδmem)

/-- One-level tree update replacing depth-`(j + 1)` disjunctions by `mkOrTree` and
depth-`(j + 1)` conjunctions by negated `mkOrTree` on their negated children. -/
@[expose] def stepTree (E : TreeKEval S s 𝒮 j) (mkOrTree : List (DMFormula V) → T)
    (f : DMFormula V) : T :=
  if f.depth = j + 1 then
    match f with
    | .or fs => mkOrTree fs
    | .and fs => S.neg (mkOrTree (fs.map DMFormula.neg))
    | .lit _ _ => E.tree f
  else E.tree f

private theorem stepTree_heightLt (E : TreeKEval S s 𝒮 j) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (mkOrTree : List (DMFormula V) → T)
    (hgood : ∀ f ∈ 𝒮, f.IsNonemptyOr → f.depth = j + 1 → S.height (mkOrTree f.orChildren) < 2 * s)
    {f : DMFormula V} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ j + 1) :
    S.height (E.stepTree mkOrTree f) < 2 * s := by
  by_cases hle : f.depth ≤ j
  · simp only [stepTree, show f.depth ≠ j + 1 by omega, ↓reduceIte]
    exact E.heightLt f hfS hle
  · have heq : f.depth = j + 1 := by omega
    cases f with
    | lit _ _ => simp at heq
    | or fs =>
      cases fs with
      | nil => simp at heq
      | cons g gs =>
        simp only [stepTree, heq, ↓reduceIte]
        exact hgood (.or (g :: gs)) hfS trivial heq
    | and fs =>
      cases fs with
      | nil => simp at heq
      | cons g gs =>
        simp only [stepTree, heq, ↓reduceIte, S.height_neg]
        exact hgood (.or ((g :: gs).map DMFormula.neg))
          (DMFormula.neg_and (g :: gs) ▸ hneg _ hfS) trivial
          (DMFormula.neg_and (g :: gs) ▸ (DMFormula.depth_neg _).trans heq)

private theorem stepTree_neg (E : TreeKEval S s 𝒮 j) (mkOrTree : List (DMFormula V) → T)
    (f : DMFormula V) : E.stepTree mkOrTree f.neg = S.neg (E.stepTree mkOrTree f) := by
  unfold stepTree
  rw [DMFormula.depth_neg]
  split_ifs
  · cases f with
    | lit v pos => simpa [DMFormula.neg_lit] using E.treeNeg (.lit v pos)
    | or fs =>
      rw [DMFormula.neg_or]
      dsimp only
      have hid : List.map (DMFormula.neg ∘ DMFormula.neg) fs = fs :=
        List.map_id'' (fun g => DMFormula.neg_neg g) fs
      rw [List.map_map, hid]
    | and fs => simp only [DMFormula.neg_and, S.neg_neg]
  · exact E.treeNeg f

private theorem stepTree_evalOrIff (E : TreeKEval S s 𝒮 j) {ρ' : R} (hρ'Ext : S.extendsRel ρ' E.ρ)
    (mkOrTree : List (DMFormula V) → T)
    (heval : ∀ fs τ, S.extendsRel τ ρ' → ∀ b, S.leaves τ (mkOrTree fs) = [(τ, b)] →
      (b = true ↔ ∃ g ∈ fs, S.leaves τ (E.tree g) = [(τ, true)]))
    {f : DMFormula V} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ j + 1) {fs : List (DMFormula V)}
    (hfEq : f = .or fs) {τ : R} (hτρ' : S.extendsRel τ ρ') {b : Bool}
    (hleaf : S.leaves τ (E.stepTree mkOrTree f) = [(τ, b)]) :
    b = true ↔ ∃ g ∈ fs, S.leaves τ (E.stepTree mkOrTree g) = [(τ, true)] := by
  subst hfEq
  have hchild : ∀ g ∈ fs, E.stepTree mkOrTree g = E.tree g := fun g hg => by
    have := DMFormula.depth_lt_of_mem_or hg
    simp only [stepTree, show g.depth ≠ j + 1 by omega, ↓reduceIte]
  have hcore : b = true ↔ ∃ g ∈ fs, S.leaves τ (E.tree g) = [(τ, true)] := by
    by_cases hle : (DMFormula.or fs).depth ≤ j
    · simp only [stepTree, show (DMFormula.or fs).depth ≠ j + 1 by omega, ↓reduceIte] at hleaf
      exact E.evalOrIff (.or fs) hfS hle fs rfl τ (S.extends_trans hτρ' hρ'Ext) b hleaf
    · simp only [stepTree, show (DMFormula.or fs).depth = j + 1 by omega, ↓reduceIte] at hleaf
      exact heval fs τ hτρ' b hleaf
  exact hcore.trans (exists_congr fun g => and_congr_right fun hg => by rw [hchild g hg])

section Step
variable (E : TreeKEval S s 𝒮 j) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) {ρ' : R}
  (hρ'Ext : S.extendsRel ρ' E.ρ) (mkOrTree : List (DMFormula V) → T)
  (hgood : ∀ f ∈ 𝒮, f.IsNonemptyOr → f.depth = j + 1 → S.height (mkOrTree f.orChildren) < 2 * s)
  (heval : ∀ fs τ, S.extendsRel τ ρ' → ∀ b, S.leaves τ (mkOrTree fs) = [(τ, b)] →
    (b = true ↔ ∃ g ∈ fs, S.leaves τ (E.tree g) = [(τ, true)]))

/-- Advance a depth-`j` `TreeKEval` to depth `j + 1` along an extension `ρ'` using a height-bounded
and locally sound disjunction tree builder `mkOrTree`. -/
def step : TreeKEval S s 𝒮 (j + 1) where
  ρ := ρ'
  tree := E.stepTree mkOrTree
  heightLt := fun _ hfS hfdep => E.stepTree_heightLt hneg mkOrTree hgood hfS hfdep
  treeNeg := E.stepTree_neg mkOrTree
  treeOrNil := by
    simp only [stepTree, DMFormula.depth_or_nil, Nat.zero_ne_add_one, ↓reduceIte]
    exact E.treeOrNil
  evalOrIff := fun _ hfS hfdep _ hfEq _ hτρ' _ hleaf =>
    E.stepTree_evalOrIff hρ'Ext mkOrTree heval hfS hfdep hfEq hτρ' hleaf

@[simp] theorem step_ρ : (E.step hneg hρ'Ext mkOrTree hgood heval).ρ = ρ' := by rfl

@[simp] theorem step_tree :
    (E.step hneg hρ'Ext mkOrTree hgood heval).tree = E.stepTree mkOrTree := by rfl

end Step
end

/-- Characterization of a leaf evaluation of `f` in terms of its top-level `disjuncts`. -/
theorem eval_disjuncts_iff {V R T : Type*} {S : TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {f : DMFormula V}
    (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {b : Bool} (hleaf : S.leaves τ (E.tree f) = [(τ, b)]) :
    b = true ↔ ∃ g ∈ f.disjuncts, S.leaves τ (E.tree g) = [(τ, true)] := by
  cases f with
  | or fs => exact E.evalOrIff (.or fs) hfS hfdep fs rfl τ hτρ b hleaf
  | lit _ _ | and _ =>
    simp only [DMFormula.disjuncts, List.mem_singleton, exists_eq_left, hleaf, List.singleton_inj,
      Prod.mk.injEq, true_and]

end TreeKEval

end Cslib.Logic.PL.Frege
