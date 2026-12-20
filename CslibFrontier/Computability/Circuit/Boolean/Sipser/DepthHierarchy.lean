/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
import CslibFrontier.Computability.Circuit.Boolean.Sipser.Switching
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-depth exponential Sipser lower bounds and the AC⁰ depth hierarchy

This file formalizes the strict depth hierarchy inside **AC⁰**: for every depth `d : ℕ`, there is
a language computable by linear-size unbounded fan-in circuits of depth `d + 1` (even counting
negations) that cannot be computed by any polynomial-size unbounded fan-in circuit of AND/OR depth
`d` (with negations free) [Sipser1983Borel], [Hastad1986], [Jukna2012], [AroraBarak09].

## Construction and lower bound

* `Cslib.Circuits.Boolean.Sipser.altTree`: bottom-up read-once alternating `AND`/`OR` trees with
  level fan-in list `w : List ℕ` (listed from bottom to top) and bottom polarity `botIsAnd`.
* `Cslib.Circuits.Boolean.Sipser.altTreeCircuit`: the canonical negation-free circuit of depth at
  most `w.length` and size at most `treeLeaves w` (when every fan-in is at least `2`).
* `Cslib.Circuits.Boolean.Sipser.sipserWidths`: the multi-stage width schedule for depth
  `d = h + 2` at security parameter `s`, built iteratively via `inflateWidths` so each stage
  satisfies the hypotheses of the block-projection switching lemma
  (`Cslib.Circuits.Boolean.Sipser.exists_blockValid_stage`).
* Multi-stage depth collapse (`two_pow_le_card_andOr_of_computes_sipser`,
  `two_pow_le_size_of_computes_sipser`, `two_rpow_le_size_of_computes_sipser`): for every `d ≥ 2`
  and `s ≥ 2`, any unbounded fan-in circuit of AND/OR depth at most `d - 1` computing the depth-`d`
  Sipser tree on `N = treeLeaves (sipserWidths s (d - 2))` inputs has at least `2 ^ s` AND/OR
  gates, yielding the explicit exponential lower bound
  `2 ^ (N ^ (1 / sipserExp (d - 2)) / sipserConst (d - 2)) ≤ C.size`, where
  `sipserExp h = 6 * 2 ^ h - 4`. As noted in
  `CslibFrontier/Computability/Circuit/Boolean/Sipser/Switching.lean`, using the unconditioned
  block-projection distribution gives exponent `1 / (6 * 2 ^ (d - 2) - 4)` rather than Håstad's
  `1 / (c * d)` [Hastad1986], while still yielding an unconditional exponential lower bound at
  every fixed depth `d` and the full strict AC⁰ depth hierarchy.

## Main definitions

* `Cslib.Circuits.Boolean.Sipser.treeLeaves`, `altTree`, `altTreeCircuit`: alternating read-once
  `AND`/`OR` trees and their canonical circuits.
* `Cslib.Circuits.Boolean.Sipser.inflateWidths`, `sipserWidths`, `sipserExp`, `sipserConst`: the
  Sipser width schedule and its explicit polynomial leaf-count parameters.
* `Cslib.Circuits.Boolean.Sipser.sipserSlice`, `sipserLang`: the depth-`d` Sipser language.
* `Cslib.Circuits.Boolean.AC0Depth`, `Cslib.Circuits.Boolean.AC0GateDepth`: the depth-`d` levels of
  AC⁰ (with negations free vs. counted).

## Main results

* `Cslib.Circuits.Boolean.Sipser.eval_altTreeCircuit`, `depth_altTreeCircuit_le`,
  `depthWith_altTreeCircuit_le`, `size_altTreeCircuit_le`: circuit upper bounds for alternating
  trees.
* `Cslib.Circuits.Boolean.Sipser.two_pow_le_card_andOr_of_computes_sipser`,
  `two_pow_le_size_of_computes_sipser`, `two_pow_le_size_of_computes_sipser_of_depth_le`,
  `two_rpow_le_size_of_computes_sipser`,
  `two_pow_le_card_andOr_of_computes_sipser_of_depthOne_shallow`,
  `two_pow_le_size_of_computes_sipser_of_depthOne_shallow`: exponential circuit size lower bounds
  for depth-`(d - 1)` circuits (and depth-`d` circuits with `s`-shallow depth-`≤ 1` gates)
  computing depth-`d` Sipser trees.
* `Cslib.Circuits.Boolean.iUnion_AC0GateDepth_eq_AC0`: `AC0` is the union of `AC0GateDepth d`.
* `Cslib.Circuits.Boolean.Sipser.sipserLang_mem_AC0GateDepth`, `sipserLang_notMem_AC0Depth`:
  separation of consecutive levels by the Sipser language.
* `Cslib.Circuits.Boolean.AC0Depth_ssubset_succ`,
  `Cslib.Circuits.Boolean.AC0GateDepth_ssubset_succ`,
  `Cslib.Circuits.Boolean.AC0Depth_ssubset_of_lt`,
  `Cslib.Circuits.Boolean.AC0GateDepth_ssubset_of_lt`: the strict AC⁰ depth hierarchy for all
  `d : ℕ`.

## References

* [M. Sipser, *Borel sets and circuit complexity*][Sipser1983Borel]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Circuits Cslib.DecisionTree Cslib.Logic.PL Finset

/-! ### Exact-depth AC⁰ hierarchy classes -/

/-- **`AC⁰_d` (AND/OR depth, negations free)**: languages decided, at every input length `n`, by
unbounded fan-in circuits of polynomially bounded size and AND/OR depth at most `d`. -/
@[expose] def AC0Depth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (L.slice n)) ∧
      C.depthWith Unbounded.andOrCost ≤ d ∧ C.size ≤ s n}

/-- **`AC⁰` at gate depth `d` (counting negations)**: languages decided, at every input length `n`,
by unbounded fan-in circuits of polynomially bounded size and gate depth at most `d`. -/
@[expose] def AC0GateDepth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (L.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ s n}

/-- Counting negations in depth gives a subset of the free-negation depth class. -/
theorem AC0GateDepth_subset_AC0Depth (d : ℕ) : AC0GateDepth d ⊆ AC0Depth d :=
  fun _ ⟨s, hs, hC⟩ => ⟨s, hs, fun n =>
    let ⟨C, hcomp, hdep, hsz⟩ := hC n
    ⟨C, hcomp, (C.depthWith_le_depth Unbounded.andOrCost_le_one).trans hdep, hsz⟩⟩

/-- `AC0Depth` is monotone in the depth bound. -/
theorem AC0Depth_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : AC0Depth d₁ ⊆ AC0Depth d₂ :=
  fun _ ⟨s, hs, hC⟩ => ⟨s, hs, fun n =>
    let ⟨C, hcomp, hdep, hsz⟩ := hC n
    ⟨C, hcomp, hdep.trans h, hsz⟩⟩

/-- `AC0GateDepth` is monotone in the depth bound. -/
theorem AC0GateDepth_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : AC0GateDepth d₁ ⊆ AC0GateDepth d₂ :=
  fun _ ⟨s, hs, hC⟩ => ⟨s, hs, fun n =>
    let ⟨C, hcomp, hdep, hsz⟩ := hC n
    ⟨C, hcomp, hdep.trans h, hsz⟩⟩

/-- Every exact gate-depth level lies inside `AC0`. -/
theorem AC0GateDepth_subset_AC0 (d : ℕ) : AC0GateDepth d ⊆ AC0 :=
  fun _ ⟨s, hs, hC⟩ => ConstDepth.mem_iff.2 ⟨d, s, hs, hC⟩

/-- **`AC0` is the union of its exact gate-depth levels.** -/
theorem iUnion_AC0GateDepth_eq_AC0 : (⋃ d, AC0GateDepth d) = AC0 :=
  Set.Subset.antisymm (Set.iUnion_subset AC0GateDepth_subset_AC0) fun _ hL =>
    let ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
    Set.mem_iUnion.2 ⟨d, s, hs, hC⟩

namespace Sipser

/-! ### Alternating read-once `AND`/`OR` trees -/

/-- Number of leaves of an alternating read-once tree whose level fan-ins from bottom to top are
given by `w`. -/
@[expose] def treeLeaves : List ℕ → ℕ
  | [] => 1
  | b :: ws => treeLeaves ws * b

/-- A single leaf tree has `1` leaf. -/
@[simp] theorem treeLeaves_nil : treeLeaves [] = 1 := rfl

/-- Adding a bottom layer of fan-in `b` multiplies the leaf count by `b`. -/
@[simp] theorem treeLeaves_cons (b : ℕ) (ws : List ℕ) :
    treeLeaves (b :: ws) = treeLeaves ws * b := rfl

/-- If every level fan-in is positive, the tree has at least one leaf. -/
theorem treeLeaves_pos {w : List ℕ} (hw : ∀ b ∈ w, 1 ≤ b) : 1 ≤ treeLeaves w := by
  induction w with
  | nil => exact le_rfl
  | cons b ws ih =>
    exact Nat.mul_pos (ih fun c hc => hw c (List.mem_cons_of_mem b hc)) (hw b List.mem_cons_self)

/-- Bottom-up alternating read-once `AND`/`OR` tree function with bottom polarity `botIsAnd`
(`true` for `AND`, `false` for `OR`) and level fan-ins `w` listed from bottom to top. -/
@[expose] def altTree (botIsAnd : Bool) : (w : List ℕ) → BitString (treeLeaves w) → Bool
  | [], x => x ⟨0, Nat.zero_lt_one⟩
  | b :: ws, x =>
    altTree (!botIsAnd) ws fun i =>
      if botIsAnd then decide (∀ j : Fin b, x (finProdFinEquiv (i, j)) = true)
      else decide (∃ j : Fin b, x (finProdFinEquiv (i, j)) = true)

/-- Canonical negation-free unbounded fan-in circuit computing `altTree botIsAnd w`. -/
@[expose] def altTreeCircuit (botIsAnd : Bool) :
    (w : List ℕ) → Circuit Unbounded.signature (treeLeaves w) 1
  | [] => Circuit.wiring Unbounded.signature fun _ => ⟨0, Nat.zero_lt_one⟩
  | b :: ws =>
    (altTreeCircuit (!botIsAnd) ws).comp
      (Circuit.pi fun i =>
        if botIsAnd then
          Circuit.oneGate (.and b) fun j => finProdFinEquiv (i, j)
        else
          Circuit.oneGate (.or b) fun j => finProdFinEquiv (i, j))

/-- `altTreeCircuit botIsAnd w` computes `altTree botIsAnd w`. -/
@[simp] theorem eval_altTreeCircuit (botIsAnd : Bool) (w : List ℕ)
    (x : BitString (treeLeaves w)) :
    (altTreeCircuit botIsAnd w).eval Unbounded.interpretation x 0 = altTree botIsAnd w x := by
  induction w generalizing botIsAnd with
  | nil => rfl
  | cons b ws ih =>
    rw [altTreeCircuit, Circuit.eval_comp, ih (!botIsAnd), Circuit.eval_pi]
    congr 1
    funext i
    cases botIsAnd <;> rfl

/-- `altTreeCircuit botIsAnd w` computes `single (altTree botIsAnd w)`. -/
theorem computes_altTreeCircuit (botIsAnd : Bool) (w : List ℕ) :
    (altTreeCircuit botIsAnd w).Computes Unbounded.interpretation
      (single (altTree botIsAnd w)) := fun x =>
  funext fun j => Subsingleton.elim j 0 ▸ eval_altTreeCircuit botIsAnd w x

/-- `altTreeCircuit botIsAnd w` has gate depth at most `w.length`. -/
theorem depth_altTreeCircuit_le (botIsAnd : Bool) (w : List ℕ) :
    (altTreeCircuit botIsAnd w).depth ≤ w.length := by
  induction w generalizing botIsAnd with
  | nil => simp [altTreeCircuit]
  | cons b ws ih =>
    refine (Circuit.depth_comp_le _ _).trans ?_
    exact Nat.add_le_add (ih (!botIsAnd))
      (Circuit.depth_pi_le _ fun _ => by cases botIsAnd <;> simp)

/-- `altTreeCircuit botIsAnd w` has AND/OR depth at most `w.length`. -/
theorem depthWith_altTreeCircuit_le (botIsAnd : Bool) (w : List ℕ) :
    (altTreeCircuit botIsAnd w).depthWith Unbounded.andOrCost ≤ w.length :=
  (Circuit.depthWith_le_depth Unbounded.andOrCost_le_one _).trans
    (depth_altTreeCircuit_le botIsAnd w)

/-- Exact gate count recurrence for `altTreeCircuit`. -/
@[simp] theorem size_altTreeCircuit_cons (botIsAnd : Bool) (b : ℕ) (ws : List ℕ) :
    (altTreeCircuit botIsAnd (b :: ws)).size =
      (altTreeCircuit (!botIsAnd) ws).size + treeLeaves ws := by
  cases botIsAnd <;>
    simp [altTreeCircuit, Circuit.size_comp, Circuit.size_pi, Nat.add_comm]

/-- Whenever every level fan-in is at least `2`, `altTreeCircuit` has at most `treeLeaves w`
gates (linear size). -/
theorem size_altTreeCircuit_le (botIsAnd : Bool) {w : List ℕ} (hw : ∀ b ∈ w, 2 ≤ b) :
    (altTreeCircuit botIsAnd w).size ≤ treeLeaves w := by
  induction w generalizing botIsAnd with
  | nil => simp [altTreeCircuit]
  | cons b ws ih =>
    have hmul := Nat.mul_le_mul_left (treeLeaves ws) (hw b List.mem_cons_self)
    have hws := ih (!botIsAnd) fun c hc => hw c (List.mem_cons_of_mem b hc)
    rw [size_altTreeCircuit_cons, treeLeaves_cons]
    omega

/-- Transport `altTree` along an equality of width lists. -/
private theorem altTree_cast {botIsAnd : Bool} {w₁ w₂ : List ℕ} (hw : w₁ = w₂)
    (x : BitString (treeLeaves w₂)) :
    altTree botIsAnd w₁ (fun i => x (Fin.cast (congrArg treeLeaves hw) i)) =
      altTree botIsAnd w₂ x := by
  subst hw
  rfl

/-! ### Depth-2 base case: narrow DNFs cannot compute alternating depth-2 trees -/

/-- Explicit `Fin b × Fin a` form of a depth-2 alternating tree with bottom fan-in `a` and top
fan-in `b`. -/
private def altTreeTwo (botIsAnd : Bool) (a b : ℕ) (x : Fin b × Fin a → Bool) : Bool :=
  if botIsAnd then decide (∃ i : Fin b, ∀ j : Fin a, x (i, j) = true)
  else decide (∀ i : Fin b, ∃ j : Fin a, x (i, j) = true)

/-- Equivalence indexing the leaves of a depth-2 alternating tree `[a, b]` by `Fin b × Fin a`. -/
private def pairToTwoEquiv (a b : ℕ) : Fin b × Fin a ≃ Fin (treeLeaves [a, b]) where
  toFun p :=
    finProdFinEquiv (m := 1 * b) (n := a)
      (finProdFinEquiv (m := 1) (n := b) (⟨0, Nat.zero_lt_one⟩, p.1), p.2)
  invFun q :=
    (((finProdFinEquiv (m := 1) (n := b)).symm
      ((finProdFinEquiv (m := 1 * b) (n := a)).symm q).1).2,
     ((finProdFinEquiv (m := 1 * b) (n := a)).symm q).2)
  left_inv := fun ⟨i, j⟩ => by
    change (((finProdFinEquiv (m := 1) (n := b)).symm
      ((finProdFinEquiv (m := 1 * b) (n := a)).symm
        (finProdFinEquiv (m := 1 * b) (n := a)
          (finProdFinEquiv (m := 1) (n := b) (⟨0, Nat.zero_lt_one⟩, i), j))).1).2,
      ((finProdFinEquiv (m := 1 * b) (n := a)).symm
        (finProdFinEquiv (m := 1 * b) (n := a)
          (finProdFinEquiv (m := 1) (n := b) (⟨0, Nat.zero_lt_one⟩, i), j))).2) = (i, j)
    simp
  right_inv q := by
    have h1 : ((finProdFinEquiv (m := 1) (n := b)).symm
        ((finProdFinEquiv (m := 1 * b) (n := a)).symm q).1).1 = ⟨0, Nat.zero_lt_one⟩ :=
      Subsingleton.elim _ _
    change finProdFinEquiv (m := 1 * b) (n := a)
      (finProdFinEquiv (m := 1) (n := b)
        (⟨0, Nat.zero_lt_one⟩,
          ((finProdFinEquiv (m := 1) (n := b)).symm
            ((finProdFinEquiv (m := 1 * b) (n := a)).symm q).1).2),
        ((finProdFinEquiv (m := 1 * b) (n := a)).symm q).2) = q
    rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply, Prod.mk.eta]
    exact (finProdFinEquiv (m := 1 * b) (n := a)).apply_symm_apply q

/-- `altTree botIsAnd [a, b]` agrees with `altTreeTwo botIsAnd a b` via `pairToTwoEquiv`. -/
private theorem altTree_two_eq (botIsAnd : Bool) (a b : ℕ) (x : BitString (treeLeaves [a, b])) :
    altTree botIsAnd [a, b] x = altTreeTwo botIsAnd a b (x ∘ pairToTwoEquiv a b) := by
  cases botIsAnd <;>
    simp only [altTree, altTreeTwo, Function.comp_apply, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;>
    rfl

/-- Flipping all inputs and negating turns `altTreeTwo true` into `altTreeTwo false`. -/
private theorem altTreeTwo_false_eq (a b : ℕ) (x : Fin b × Fin a → Bool) :
    altTreeTwo false a b x = !altTreeTwo true a b (fun p => !x p) := by
  rw [Bool.eq_iff_iff]
  simp [altTreeTwo]

/-- Flipping the polarity of every literal in a DNF corresponds to complementing the input. -/
private def flipDNF {V : Type*} (D : DNF V) : DNF V :=
  D.map fun t => t.map fun l => (l.1, !l.2)

/-- Evaluating `flipDNF D` on `y` equals evaluating `D` on the bitwise complement
`fun v => !y v`. -/
private theorem eval_flipDNF {V : Type*} (D : DNF V) (y : V → Bool) :
    DNF.eval y (flipDNF D) = DNF.eval (fun v => !y v) D := by
  simp only [flipDNF, DNF.eval, Term.eval, List.any_map, List.all_map, Function.comp_def]
  congr 1
  funext t
  congr 1
  funext ⟨v, p⟩
  dsimp only [Literal.eval]
  cases y v <;> cases p <;> rfl

/-- A DNF of width `< s` cannot compute `OR_b` of `AND_a`s (`altTreeTwo true a b`) along an
embedding when `1 ≤ s`, `s ≤ a`, `s ≤ b`. -/
private theorem not_forall_dnf_eval_eq_altTreeTwo_true {n a b s : ℕ}
    (hs : 1 ≤ s) (ha : s ≤ a) (hb : s ≤ b) (emb : Fin b × Fin a ↪ Fin n)
    {D : DNF (Fin n)} (hD : ∀ t ∈ D, t.length < s) :
    ¬ ∀ y : BitString n, DNF.eval y D = altTreeTwo true a b (y ∘ emb) := by
  intro h
  let i₀ : Fin b := ⟨0, by omega⟩
  let y : BitString n := fun v => decide (∃ j : Fin a, emb (i₀, j) = v)
  obtain ⟨t, ht, hty⟩ := (DNF.eval_eq_true_iff y D).1 <| (h y).trans <| by
    simp only [altTreeTwo, ↓reduceIte, decide_eq_true_iff, Function.comp_apply]
    exact ⟨i₀, fun j => decide_eq_true_iff.2 ⟨j, rfl⟩⟩
  obtain ⟨_, hv, hj₀⟩ := exists_mem_notMem_of_card_lt_card
    (s := (t.map Prod.fst).toFinset) (t := univ.image fun j : Fin a => emb (i₀, j)) <| by
      rw [card_image_of_injective _ fun _ _ heq => (Prod.mk.inj (emb.injective heq)).2,
        card_univ, Fintype.card_fin]
      exact (List.toFinset_card_le _).trans_lt (by simpa using (hD t ht).trans_le ha)
  obtain ⟨j₀, -, rfl⟩ := mem_image.mp hv
  have hD' : altTreeTwo true a b (Function.update y (emb (i₀, j₀)) false ∘ emb) = true :=
    (h _).symm.trans <| (DNF.eval_eq_true_iff _ D).2 ⟨t, ht,
      (Term.eval_update_of_forall_ne (fun l hl hli =>
        hj₀ (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, hli⟩))) y false).trans hty⟩
  simp only [altTreeTwo, ↓reduceIte, decide_eq_true_iff, Function.comp_apply] at hD'
  obtain ⟨i, hi⟩ := hD'
  rcases eq_or_ne i i₀ with rfl | hne
  · simpa using hi j₀
  · simpa [y, emb.injective.eq_iff, hne, hne.symm] using hi ⟨0, by omega⟩

/-- A DNF of width `< s` cannot compute the negation of `OR_b` of `AND_a`s along an embedding when
`1 ≤ s`, `s ≤ a`, `s ≤ b`. -/
private theorem not_forall_dnf_eval_eq_not_altTreeTwo_true {n a b s : ℕ}
    (hs : 1 ≤ s) (ha : s ≤ a) (hb : s ≤ b) (emb : Fin b × Fin a ↪ Fin n)
    {D : DNF (Fin n)} (hD : ∀ t ∈ D, t.length < s) :
    ¬ ∀ y : BitString n, DNF.eval y D = !altTreeTwo true a b (y ∘ emb) := by
  intro h
  obtain ⟨t, ht, hty⟩ := (DNF.eval_eq_true_iff (fun _ => false) D).1 <| (h _).trans <| by
    simp only [Bool.not_eq_true', altTreeTwo, ↓reduceIte, decide_eq_false_iff_not,
      Function.comp_apply, not_exists]
    exact fun _ hi => Bool.false_ne_true (hi ⟨0, by omega⟩)
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_notMem_of_card_lt_card
    (s := (t.filterMap fun l =>
      Function.extend emb (fun p => some p.1) (fun _ => none) l.1).toFinset)
    (t := univ) <| by
      simpa only [card_univ, Fintype.card_fin] using (List.toFinset_card_le _).trans_lt
        ((List.length_filterMap_le _ _).trans_lt ((hD t ht).trans_le hb))
  let y' : BitString n := fun v => decide (∃ j : Fin a, emb (i₀, j) = v)
  have hD' : !altTreeTwo true a b (y' ∘ emb) = true :=
    (h y').symm.trans <| (DNF.eval_eq_true_iff y' D).2
      ⟨t, ht, (Term.eval_eq_true_iff y' t).2 fun l hl =>
      (show y' l.1 = false by
        simp only [y', decide_eq_false_iff_not, not_exists]
        exact fun j hj => hi₀ (List.mem_toFinset.2 (List.mem_filterMap.2
          ⟨l, hl, by rw [← hj, emb.injective.extend_apply]⟩))).trans
        ((Term.eval_eq_true_iff (fun _ => false) t).1 hty l hl)⟩
  have : altTreeTwo true a b (y' ∘ emb) = true := by
    simp only [altTreeTwo, ↓reduceIte, decide_eq_true_iff, Function.comp_apply]
    exact ⟨i₀, fun j => decide_eq_true_iff.2 ⟨j, rfl⟩⟩
  simp [this] at hD'

/-- A DNF of width `< s` cannot compute `altTree botIsAnd [a, b]` (up to negation) along an
embedding when `1 ≤ s`, `s ≤ a`, `s ≤ b`. -/
private theorem not_forall_dnf_eval_eq_altTree_two_bne {n a b s : ℕ}
    (botIsAnd : Bool) (hs : 1 ≤ s) (ha : s ≤ a) (hb : s ≤ b)
    (emb : Fin (treeLeaves [a, b]) ↪ Fin n) {D : DNF (Fin n)} (hD : ∀ t ∈ D, t.length < s)
    (c : Bool) :
    ¬ ∀ y : BitString n, DNF.eval y D = (altTree botIsAnd [a, b] (y ∘ emb) != c) := by
  let emb₂ : Fin b × Fin a ↪ Fin n := (pairToTwoEquiv a b).toEmbedding.trans emb
  intro h
  have h2 (y : BitString n) : DNF.eval y D = (altTreeTwo botIsAnd a b (y ∘ emb₂) != c) :=
    (h y).trans (by rw [altTree_two_eq]; rfl)
  cases botIsAnd <;> cases c
  · exact not_forall_dnf_eval_eq_not_altTreeTwo_true (D := flipDNF D) hs ha hb emb₂
      (by simpa [flipDNF] using hD) fun y => by
        simpa [eval_flipDNF, altTreeTwo_false_eq, Function.comp_def] using h2 (fun v => !y v)
  · exact not_forall_dnf_eval_eq_altTreeTwo_true (D := flipDNF D) hs ha hb emb₂
      (by simpa [flipDNF] using hD) fun y => by
        simpa [eval_flipDNF, altTreeTwo_false_eq, Function.comp_def] using h2 (fun v => !y v)
  · exact not_forall_dnf_eval_eq_altTreeTwo_true hs ha hb emb₂ hD fun y => by simpa using h2 y
  · exact not_forall_dnf_eval_eq_not_altTreeTwo_true hs ha hb emb₂ hD fun y => by simpa using h2 y

/-- Every input coordinate under a partial assignment `ρ` is represented by a DNF of width `≤ 1`. -/
private theorem exists_dnf_width_le_one_of_fill {n : ℕ} (ρ : PartialAssignment (Fin n))
    (i : Fin n) :
    ∃ D : DNF (Fin n), (∀ t ∈ D, t.length ≤ 1) ∧ ∀ y : BitString n, DNF.eval y D = ρ.fill y i := by
  match hρi : ρ i with
  | none =>
    exact ⟨[[(i, true)]], by simp, fun y => by simp [hρi, DNF.eval, Term.eval, Literal.eval]⟩
  | some false => exact ⟨[], by simp, fun y => by simp [hρi, DNF.eval]⟩
  | some true => exact ⟨[[]], by simp, fun y => by simp [hρi, DNF.eval, Term.eval]⟩

/-- Under a restriction `ρ` making every gate of AND/OR depth at most `j` `s`-shallow, no wire of
AND/OR depth at most `j + 1` computes `altTree botIsAnd [a, b]` on `emb` (up to negation) when
`2 ≤ s`, `s ≤ a`, `s ≤ b`. -/
private theorem not_forall_trace_fill_eq_altTree_two_bne {n g s a b j : ℕ}
    {p : Program Unbounded.signature n g} {ρ : PartialAssignment (Fin n)}
    (botIsAnd : Bool) (hs : 2 ≤ s) (ha : s ≤ a) (hb : s ≤ b)
    (emb : Fin (treeLeaves [a, b]) ↪ Fin n)
    (h : ∀ k, p.depthsWith Unbounded.andOrCost k ≤ j →
      Shallow s ρ fun x => p.eval Unbounded.interpretation x k)
    (w : Wire n g) (hw : p.wireDepthsWith Unbounded.andOrCost w ≤ j + 1) (c : Bool) :
    ¬ ∀ y : BitString n,
      p.trace Unbounded.interpretation (ρ.fill y) w = (altTree botIsAnd [a, b] (y ∘ emb) != c) := by
  refine p.wire_induction (P := fun w => p.wireDepthsWith Unbounded.andOrCost w ≤ j + 1 → ∀ c,
    ¬ ∀ y : BitString n, p.trace Unbounded.interpretation (ρ.fill y) w =
      (altTree botIsAnd [a, b] (y ∘ emb) != c))
    (fun i _ c hi => ?_) (fun k ih hk c hk' => ?_) w hw c
  · obtain ⟨D, hD, heval⟩ := exists_dnf_width_le_one_of_fill ρ i
    exact not_forall_dnf_eval_eq_altTree_two_bne botIsAnd (by omega) ha hb emb
      (fun t ht => (hD t ht).trans_lt (by omega)) c fun y => (heval y).trans (hi y)
  · by_cases hop : (p.lines k).op = .not
    · refine ih ⟨0, by simp [hop]⟩ ((Nat.le_add_right _ _).trans
        ((p.wireDepthsWith_lines_add_le Unbounded.andOrCost k _).trans hk)) (!c) fun y => ?_
      have := ((p.trace_gate Unbounded.interpretation (ρ.fill y) k).trans
        (Unbounded.interpretation_of_op_eq_not hop _)).symm.trans (hk' y)
      grind
    · rw [Program.wireDepthsWith_gateWire] at hk
      obtain ⟨D, b', hD, heval⟩ := Unbounded.exists_dnf_of_shallow hop (ρ := ρ)
        (args := fun idx x => p.trace Unbounded.interpretation x ((p.lines k).wires idx))
        fun idx => by
          have hlt := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k idx
          rw [Unbounded.andOrCost_eq_one_of_ne_not hop] at hlt
          cases hw' : (p.lines k).wires idx with
          | input v => exact shallow_proj hs ρ v
          | gate k' =>
            exact h k' (by simp only [hw', Program.wireDepthsWith_gateWire] at hlt; omega)
      exact not_forall_dnf_eval_eq_altTree_two_bne botIsAnd (by omega) ha hb emb
        (fun t ht => (hD t ht).1) (c != b') fun y => by
          rw [heval y, (p.trace_gate Unbounded.interpretation (ρ.fill y) k).symm.trans (hk' y),
            Bool.bne_assoc]

/-! ### Sipser width schedule and single-stage depth collapse -/

/-- Inflate a width list `w₀ :: rest` by prepending a new bottom layer of fan-in `4 * r` and
multiplying `w₀` by `gSize = 32 * s * (Nat.log 2 (4 * R) + 1)`, where `R = treeLeaves (w₀ :: rest)`
and `r = R * gSize`. -/
@[expose] def inflateWidths (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | w₀ :: rest =>
    let R := treeLeaves (w₀ :: rest)
    let gSize := 32 * s * (Nat.log 2 (4 * R) + 1)
    let r := R * gSize
    (4 * r) :: (w₀ * gSize) :: rest

/-- Width schedule (from bottom to top) for the depth-`(h + 2)` Sipser alternating tree at security
parameter `s`. -/
@[expose] def sipserWidths (s : ℕ) : ℕ → List ℕ
  | 0 => [s, s]
  | h + 1 => inflateWidths s (sipserWidths s h)

/-- `sipserWidths s h` has length `h + 2`. -/
@[simp] theorem length_sipserWidths (s h : ℕ) : (sipserWidths s h).length = h + 2 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases hw : sipserWidths s h with
    | nil => simp [hw] at ih
    | cons w₀ rest => simp [sipserWidths, hw, inflateWidths] at ih ⊢; omega

/-- Every fan-in in `sipserWidths s h` is at least `2` when `2 ≤ s`. -/
theorem two_le_mem_sipserWidths {s : ℕ} (hs : 2 ≤ s) (h : ℕ) :
    ∀ b ∈ sipserWidths s h, 2 ≤ b := by
  induction h with
  | zero => simp [sipserWidths, hs]
  | succ h ih =>
    cases hw : sipserWidths s h with
    | nil => exact absurd (hw ▸ length_sipserWidths s h) (by simp)
    | cons w₀ rest =>
      rw [hw] at ih
      have hg : 0 < 32 * s * (Nat.log 2 (4 * treeLeaves (w₀ :: rest)) + 1) := by positivity
      intro b hb
      simp only [sipserWidths, hw, inflateWidths, List.mem_cons] at hb
      rcases hb with rfl | rfl | hrest
      · have := Nat.mul_pos (treeLeaves_pos fun c hc => le_trans (by decide) (ih c hc)) hg
        omega
      · exact (ih w₀ List.mem_cons_self).trans (Nat.le_mul_of_pos_right _ hg)
      · exact ih b (List.mem_cons_of_mem w₀ hrest)

/-- Exact recurrence for the leaf count of `sipserWidths s (h + 1)`. -/
theorem treeLeaves_sipserWidths_succ (s h : ℕ) :
    treeLeaves (sipserWidths s (h + 1)) =
      4 * (treeLeaves (sipserWidths s h) *
        (32 * s * (Nat.log 2 (4 * treeLeaves (sipserWidths s h)) + 1))) ^ 2 := by
  cases hw : sipserWidths s h with
  | nil => exact absurd (hw ▸ length_sipserWidths s h) (by simp)
  | cons w₀ rest =>
    simp only [sipserWidths, hw, inflateWidths, treeLeaves_cons]
    ring

/-- At `s = 0`, `sipserWidths 0 h` has `0` leaves. -/
@[simp] theorem treeLeaves_sipserWidths_zero (h : ℕ) : treeLeaves (sipserWidths 0 h) = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [treeLeaves_sipserWidths_succ, ih]

/-- The leaf count of `sipserWidths s h` is at least `1` whenever `1 ≤ s`. -/
theorem treeLeaves_sipserWidths_pos {s : ℕ} (hs : 1 ≤ s) (h : ℕ) :
    1 ≤ treeLeaves (sipserWidths s h) := by
  induction h with
  | zero => exact Nat.mul_pos (Nat.mul_pos Nat.zero_lt_one hs) hs
  | succ h ih =>
    rw [treeLeaves_sipserWidths_succ]
    exact Nat.succ_le_of_lt (by positivity)

/-- The leaf count `s ↦ treeLeaves (sipserWidths s h)` is strictly increasing on `ℕ`. -/
theorem strictMono_treeLeaves_sipserWidths (h : ℕ) :
    StrictMono fun s => treeLeaves (sipserWidths s h) := by
  induction h with
  | zero =>
    intro s₁ s₂ hlt
    simpa only [sipserWidths, treeLeaves_cons, treeLeaves_nil, one_mul] using
      Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  | succ h ih =>
    intro s₁ s₂ hlt
    rcases Nat.eq_zero_or_pos s₁ with rfl | hs₁
    · simpa only [treeLeaves_sipserWidths_zero] using
        Nat.lt_of_lt_of_le Nat.zero_lt_one (treeLeaves_sipserWidths_pos hlt (h + 1))
    dsimp only
    rw [treeLeaves_sipserWidths_succ, treeLeaves_sipserWidths_succ]
    have hRlt : treeLeaves (sipserWidths s₁ h) < treeLeaves (sipserWidths s₂ h) := ih hlt
    have hlog := Nat.log_mono_right (b := 2) (Nat.mul_le_mul_left 4 hRlt.le)
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left
      (Nat.mul_lt_mul_of_lt_of_lt hRlt
        ((Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos _)).trans_le
          (Nat.mul_le_mul_left _ (by omega)))) (by decide)) (by decide)

/-- For every fixed `h`, the Sipser leaf count `s ↦ treeLeaves (sipserWidths s h)` is polynomially
bounded in `s`. -/
theorem polynomiallyBounded_treeLeaves_sipserWidths (h : ℕ) :
    PolynomiallyBounded fun s => treeLeaves (sipserWidths s h) := by
  induction h with
  | zero => simpa [sipserWidths] using (by fun_prop : PolynomiallyBounded fun s => 1 * s * s)
  | succ h ih =>
    simp_rw [treeLeaves_sipserWidths_succ]
    fun_prop

/-- Exponent `6 * 2 ^ h - 4` in the explicit polynomial leaf-count bound for `sipserWidths s h`. -/
@[expose] def sipserExp (h : ℕ) : ℕ :=
  6 * 2 ^ h - 4

/-- Explicit constant `A_h` such that
`treeLeaves (sipserWidths s h) ≤ (sipserConst h * s) ^ sipserExp h` for all `s`. -/
@[expose] def sipserConst : ℕ → ℕ
  | 0 => 1
  | h + 1 => 32 * (3 + sipserExp h * sipserConst h)

/-- `sipserExp h ≥ 2` for every `h`. -/
theorem two_le_sipserExp (h : ℕ) : 2 ≤ sipserExp h :=
  Nat.le_sub_of_add_le (Nat.mul_le_mul_left 6 (Nat.one_le_two_pow (n := h)))

/-- `sipserConst h ≥ 1` for every `h`. -/
theorem one_le_sipserConst (h : ℕ) : 1 ≤ sipserConst h := by
  cases h <;> simp only [sipserConst] <;> omega

/-- Explicit polynomial upper bound on the leaf count of `sipserWidths s h` for every `s : ℕ`. -/
theorem treeLeaves_sipserWidths_le (s h : ℕ) :
    treeLeaves (sipserWidths s h) ≤ (sipserConst h * s) ^ sipserExp h := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  induction h with
  | zero => simp [sipserWidths, sipserConst, sipserExp, sq]
  | succ h ih =>
    set R := treeLeaves (sipserWidths s h)
    set E := sipserExp h
    set A := sipserConst h
    set B := sipserConst (h + 1)
    have hlog : Nat.log 2 (4 * R) + 1 ≤ (3 + E * A) * s := by
      have h4R : 4 * R < 2 ^ (3 + E * A * s) := by
        have := ih.trans <| (Nat.pow_le_pow_left Nat.lt_two_pow_self.le E).trans_eq
          (by rw [← pow_mul, mul_comm, ← mul_assoc])
        have : 1 ≤ 2 ^ (E * A * s) := Nat.one_le_two_pow
        rw [pow_add]
        omega
      have := Nat.log_lt_of_lt_pow
        (Nat.mul_pos (by decide) (show 0 < R from treeLeaves_sipserWidths_pos hs h)).ne' h4R
      have := Nat.le_mul_of_pos_right 3 hs
      rw [Nat.add_mul]
      omega
    have hg_le : 32 * s * (Nat.log 2 (4 * R) + 1) ≤ B * s ^ 2 :=
      (Nat.mul_le_mul_left _ hlog).trans_eq <| by
        dsimp only [B, sipserConst]
        ring
    have hhalf : 2 * (R * (32 * s * (Nat.log 2 (4 * R) + 1))) ≤ (B * s) ^ (E + 2) :=
      calc 2 * (R * (32 * s * (Nat.log 2 (4 * R) + 1)))
          ≤ 2 * ((A * s) ^ E * (B * s ^ 2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul ih hg_le)
        _ = 2 * A ^ E * B * s ^ (E + 2) := by ring
        _ ≤ B * B ^ E * B * s ^ (E + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul (show 2 ≤ 32 * (3 + E * A) by omega)
                (Nat.pow_le_pow_left
                  ((Nat.le_mul_of_pos_left A
                    (lt_of_lt_of_le (by decide) (two_le_sipserExp h))).trans
                    (show E * A ≤ 32 * (3 + E * A) by omega)) E)))
        _ = (B * s) ^ (E + 2) := by ring
    have hEsucc : sipserExp (h + 1) = (E + 2) * 2 := by
      have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      simp only [E, sipserExp, pow_succ]; omega
    rw [treeLeaves_sipserWidths_succ, hEsucc, pow_mul]
    exact (le_of_eq (by ring)).trans (Nat.pow_le_pow_left hhalf 2)

/-- `liftBlock` is monotone with respect to `PartialAssignment.Extends`. -/
private theorem liftBlock_extends_of_extends {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} {σ σ' : PartialAssignment (Fin r × Fin m)}
    (h : σ'.Extends σ) :
    (liftBlock ρ emb σ').Extends (liftBlock ρ emb σ) := fun i c hi => by
  by_cases hex : ∃ ij, emb ij = i
  · obtain ⟨ij, rfl⟩ := hex
    simpa only [liftBlock_apply_emb] using h ij c (by simpa only [liftBlock_apply_emb] using hi)
  · rw [liftBlock_apply_notMem _ _ _ (not_exists.1 hex)] at hi ⊢
    exact hi

/-- Extend a block-valid restriction `σ` by fixing every free coordinate outside the chosen
surviving pairs `(iSurv a, kSurv a)` to the killing polarity `!botIsAnd`. -/
private noncomputable def killNonSurviving {r m R : ℕ} (botIsAnd : Bool)
    (σ : PartialAssignment (Fin r × Fin m)) (iSurv : Fin R → Fin r) (kSurv : Fin R → Fin m) :
    PartialAssignment (Fin r × Fin m) := fun q =>
  if ∃ a : Fin R, q = (iSurv a, kSurv a) then none
  else match σ q with
    | some c => some c
    | none => some (!botIsAnd)

private theorem killNonSurviving_extends {r m R : ℕ} (botIsAnd : Bool)
    {σ : PartialAssignment (Fin r × Fin m)} {iSurv : Fin R → Fin r} {kSurv : Fin R → Fin m}
    (hkSurv_none : ∀ a, σ (iSurv a, kSurv a) = none) :
    (killNonSurviving botIsAnd σ iSurv kSurv).Extends σ := fun q c hq => by
  have hnot : ¬ ∃ a : Fin R, q = (iSurv a, kSurv a) := by
    rintro ⟨a, rfl⟩
    simp [hkSurv_none] at hq
  simp only [killNonSurviving, hnot, ↓reduceIte, hq]

private theorem killNonSurviving_free {r m R : ℕ} (botIsAnd : Bool)
    (σ : PartialAssignment (Fin r × Fin m)) (iSurv : Fin R → Fin r) (kSurv : Fin R → Fin m) :
    (killNonSurviving botIsAnd σ iSurv kSurv).free =
      univ.image (fun a : Fin R => (iSurv a, kSurv a)) := by
  ext q
  simp only [PartialAssignment.mem_free, mem_image, mem_univ, true_and, killNonSurviving]
  split_ifs with h
  · exact iff_of_true rfl (by simpa only [eq_comm] using h)
  · cases σ q <;> simp [eq_comm, h]

/-- Evaluate a single bottom-level block gate under a filled partial assignment `σ'`. -/
private def blockGateEval {r m : ℕ} (botIsAnd : Bool) (σ' : PartialAssignment (Fin r × Fin m))
    (z : Fin r × Fin m → Bool) (i : Fin r) : Bool :=
  if botIsAnd then decide (∀ j : Fin m, σ'.fill z (i, j) = true)
  else decide (∃ j : Fin m, σ'.fill z (i, j) = true)

/-- On a surviving block `iSurv a`, the bottom block gate reduces to the single free variable
`z (iSurv a, kSurv a)`. -/
private theorem blockGateEval_surv {r m R : ℕ} (botIsAnd : Bool)
    {σ : PartialAssignment (Fin r × Fin m)} {iSurv : Fin R → Fin r} {kSurv : Fin R → Fin m}
    (hkSurv_none : ∀ a, σ (iSurv a, kSurv a) = none)
    (hkSurv_other : ∀ a, ∀ j : Fin m, j ≠ kSurv a → σ (iSurv a, j) = some botIsAnd)
    (z : Fin r × Fin m → Bool) (a : Fin R) :
    blockGateEval botIsAnd (killNonSurviving botIsAnd σ iSurv kSurv) z (iSurv a) =
      z (iSurv a, kSurv a) := by
  set σ' := killNonSurviving botIsAnd σ iSurv kSurv
  have hnone : σ' (iSurv a, kSurv a) = none := by
    dsimp only [σ', killNonSurviving]
    exact ite_eq_left ⟨a, rfl⟩
  have hother j (hj : j ≠ kSurv a) : σ' (iSurv a, j) = some botIsAnd :=
    killNonSurviving_extends botIsAnd hkSurv_none _ _ (hkSurv_other a j hj)
  cases hbot : botIsAnd <;> simp only [blockGateEval, Bool.false_eq_true, ↓reduceIte] <;>
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
  · exact ⟨fun ⟨j, hj⟩ => by by_cases h : j = kSurv a <;> simp_all,
      fun hz => ⟨kSurv a, by simpa [hnone]⟩⟩
  · exact ⟨fun hall => by simpa [hnone] using hall (kSurv a),
      fun hz j => by by_cases h : j = kSurv a <;> simp_all⟩

/-- On every non-surviving block `i ∉ range iSurv`, the bottom block gate evaluates to
`!botIsAnd`. -/
private theorem blockGateEval_dead {r m R : ℕ} (botIsAnd : Bool)
    {σ : PartialAssignment (Fin r × Fin m)} {iSurv : Fin R → Fin r} {kSurv : Fin R → Fin m}
    (hvalid : IsBlockValid botIsAnd σ) (hnotNeutral : ∀ i : Fin r, ¬ IsAllNeutral botIsAnd σ i)
    (hkSurv_none : ∀ a, σ (iSurv a, kSurv a) = none) (z : Fin r × Fin m → Bool)
    {i : Fin r} (hdead : ∀ a : Fin R, i ≠ iSurv a) :
    blockGateEval botIsAnd (killNonSurviving botIsAnd σ iSurv kSurv) z i = !botIsAnd := by
  have ⟨k, hk⟩ :
      ∃ k : Fin m, killNonSurviving botIsAnd σ iSurv kSurv (i, k) = some (!botIsAnd) := by
    by_cases halive : IsAliveBlock σ i
    · obtain ⟨k, hk⟩ := halive
      have hnot : ¬ ∃ a : Fin R, (i, k) = (iSurv a, kSurv a) :=
        fun ⟨a, ha⟩ => hdead a (Prod.mk.inj ha).1
      exact ⟨k, by simp only [killNonSurviving, hnot, ↓reduceIte, hk]⟩
    · obtain ⟨k, hk, -⟩ := hvalid.eq_some_not_of_not_allNeutral_not_alive (hnotNeutral i) halive
      exact ⟨k, killNonSurviving_extends botIsAnd hkSurv_none _ _ hk⟩
  cases botIsAnd <;> simp only [blockGateEval, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not]
  · exact ⟨k, by simp [hk]⟩
  · exact fun hall => by simpa [hk] using hall k

/-- Equivalence grouping the `treeLeaves ((w₀ * gSize) :: rest)` blocks into
`treeLeaves (w₀ :: rest)` groups of size `gSize`. -/
private abbrev stageGroupEquiv (w₀ gSize : ℕ) (rest : List ℕ) :
    Fin (treeLeaves rest * w₀) × Fin gSize ≃ Fin (treeLeaves rest * (w₀ * gSize)) :=
  ((finProdFinEquiv (m := treeLeaves rest) (n := w₀)).symm.prodCongr (Equiv.refl (Fin gSize))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (finProdFinEquiv (m := w₀) (n := gSize))).trans
        (finProdFinEquiv (m := treeLeaves rest) (n := w₀ * gSize))))

/-- Value of the bottom block gate at group position `(u, v, t)` under `killNonSurviving`:
reduces to the surviving input when `t = tSurv`, and to the killing constant `!botIsAnd`
otherwise. -/
private theorem blockGateEval_group_eq {n w₀ gSize m : ℕ} (botIsAnd : Bool)
    (rest : List ℕ) {emb : Fin (treeLeaves (m :: (w₀ * gSize) :: rest)) ↪ Fin n}
    {σ : PartialAssignment (Fin (treeLeaves ((w₀ * gSize) :: rest)) × Fin m)}
    (hvalid : IsBlockValid botIsAnd σ)
    (hnotNeutral : ∀ i, ¬ IsAllNeutral botIsAnd σ i)
    (tSurv : Fin (treeLeaves (w₀ :: rest)) → Fin gSize)
    (kSurv : Fin (treeLeaves (w₀ :: rest)) → Fin m)
    (hkSurv_none : ∀ a, σ (stageGroupEquiv w₀ gSize rest (a, tSurv a), kSurv a) = none)
    (hkSurv_other : ∀ a j, j ≠ kSurv a →
      σ (stageGroupEquiv w₀ gSize rest (a, tSurv a), j) = some botIsAnd)
    (x : BitString n) (u : Fin (treeLeaves rest)) (v : Fin w₀) (t : Fin gSize) :
    let eBlocks := stageGroupEquiv w₀ gSize rest
    let iSurv : Fin (treeLeaves (w₀ :: rest)) → Fin (treeLeaves ((w₀ * gSize) :: rest)) :=
      fun a => eBlocks (a, tSurv a)
    let embBlock : Fin (treeLeaves ((w₀ * gSize) :: rest)) × Fin m ↪ Fin n :=
      finProdFinEquiv.toEmbedding.trans emb
    let eUV : Fin (treeLeaves rest) × Fin w₀ ≃ Fin (treeLeaves rest * w₀) := finProdFinEquiv
    let eVT : Fin w₀ × Fin gSize ≃ Fin (w₀ * gSize) := finProdFinEquiv
    blockGateEval botIsAnd (killNonSurviving botIsAnd σ iSurv kSurv) (x ∘ embBlock)
        (finProdFinEquiv (u, eVT (v, t))) =
      if t = tSurv (eUV (u, v)) then x (embBlock (iSurv (eUV (u, v)), kSurv (eUV (u, v))))
      else !botIsAnd := by
  intro eBlocks iSurv embBlock eUV eVT
  rw [show finProdFinEquiv (u, eVT (v, t)) = eBlocks (eUV (u, v), t) by simp [eBlocks, eUV, eVT]]
  by_cases ht : t = tSurv (eUV (u, v))
  · subst ht
    simp only [↓reduceIte]
    exact blockGateEval_surv botIsAnd hkSurv_none hkSurv_other (x ∘ embBlock) (eUV (u, v))
  · simp only [ht, ↓reduceIte]
    exact blockGateEval_dead botIsAnd hvalid hnotNeutral hkSurv_none (x ∘ embBlock) fun a ha =>
      let ⟨ha1, ha2⟩ := Prod.mk.inj (eBlocks.injective ha)
      ht (ha1 ▸ ha2)

/-- Under `killNonSurviving`, two bottom layers of `altTree botIsAnd (m :: (w₀ * gSize) :: rest)`
collapse to one layer of `altTree (!botIsAnd) (w₀ :: rest)`. -/
private theorem altTree_collapse_two_layers {n w₀ gSize m : ℕ} (botIsAnd : Bool)
    (rest : List ℕ) {ρ : PartialAssignment (Fin n)}
    {emb : Fin (treeLeaves (m :: (w₀ * gSize) :: rest)) ↪ Fin n}
    {σ : PartialAssignment (Fin (treeLeaves ((w₀ * gSize) :: rest)) × Fin m)}
    (hvalid : IsBlockValid botIsAnd σ)
    (hnotNeutral : ∀ i, ¬ IsAllNeutral botIsAnd σ i)
    (tSurv : Fin (treeLeaves (w₀ :: rest)) → Fin gSize)
    (kSurv : Fin (treeLeaves (w₀ :: rest)) → Fin m)
    (hkSurv_none : ∀ a, σ (stageGroupEquiv w₀ gSize rest (a, tSurv a), kSurv a) = none)
    (hkSurv_other : ∀ a j, j ≠ kSurv a →
      σ (stageGroupEquiv w₀ gSize rest (a, tSurv a), j) = some botIsAnd)
    (x : BitString n) :
    let eBlocks := stageGroupEquiv w₀ gSize rest
    let iSurv : Fin (treeLeaves (w₀ :: rest)) → Fin (treeLeaves ((w₀ * gSize) :: rest)) :=
      fun a => eBlocks (a, tSurv a)
    let embBlock : Fin (treeLeaves ((w₀ * gSize) :: rest)) × Fin m ↪ Fin n :=
      finProdFinEquiv.toEmbedding.trans emb
    let ρ' := liftBlock ρ embBlock (killNonSurviving botIsAnd σ iSurv kSurv)
    altTree botIsAnd (m :: (w₀ * gSize) :: rest) (fun q => (ρ'.fill x) (emb q)) =
      altTree (!botIsAnd) (w₀ :: rest) (fun a => x (embBlock (iSurv a, kSurv a))) := by
  intro eBlocks iSurv embBlock ρ'
  simp only [altTree, Bool.not_not]
  congr 1
  funext u
  let eUV : Fin (treeLeaves rest) × Fin w₀ ≃ Fin (treeLeaves rest * w₀) := finProdFinEquiv
  let eVT : Fin w₀ × Fin gSize ≃ Fin (w₀ * gSize) := finProdFinEquiv
  have hbot_eq (v : Fin w₀) (t : Fin gSize) :
      (if botIsAnd then
          decide (∀ j : Fin m,
            (ρ'.fill x) (emb (finProdFinEquiv (finProdFinEquiv (u, eVT (v, t)), j))) = true)
        else
          decide (∃ j : Fin m,
            (ρ'.fill x) (emb (finProdFinEquiv (finProdFinEquiv (u, eVT (v, t)), j))) = true)) =
        if t = tSurv (eUV (u, v)) then x (embBlock (iSurv (eUV (u, v)), kSurv (eUV (u, v))))
        else !botIsAnd := by
    simp_rw [show ∀ j : Fin m,
        (ρ'.fill x) (emb (finProdFinEquiv (finProdFinEquiv (u, eVT (v, t)), j))) =
          (killNonSurviving botIsAnd σ iSurv kSurv).fill (x ∘ embBlock)
            (finProdFinEquiv (u, eVT (v, t)), j) from
      fun j => fill_liftBlock_apply_emb ρ embBlock _ x (finProdFinEquiv (u, eVT (v, t)), j)]
    exact blockGateEval_group_eq botIsAnd rest (emb := emb) hvalid hnotNeutral tSurv kSurv
      hkSurv_none hkSurv_other x u v t
  cases hbot : botIsAnd <;>
    simp only [hbot, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbot_eq ⊢ <;>
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  · refine ⟨fun h v => by
      simpa only [hbot_eq v (tSurv (eUV (u, v))), ↓reduceIte] using h (eVT (v, tSurv (eUV (u, v)))),
      fun h j => ?_⟩
    obtain ⟨⟨v, t⟩, rfl⟩ := eVT.surjective j
    rcases eq_or_ne t (tSurv (eUV (u, v))) with rfl | ht
    · simpa only [hbot_eq, ↓reduceIte] using h v
    · simp only [hbot_eq, ht, ↓reduceIte]
  · refine ⟨fun ⟨j, hj⟩ => ?_, fun ⟨v, hv⟩ => ⟨eVT (v, tSurv (eUV (u, v))), by
      simpa only [hbot_eq v (tSurv (eUV (u, v))), ↓reduceIte] using hv⟩⟩
    obtain ⟨⟨v, t⟩, rfl⟩ := eVT.surjective j
    rcases eq_or_ne t (tSurv (eUV (u, v))) with rfl | ht
    · exact ⟨v, by simpa only [hbot_eq, ↓reduceIte] using hj⟩
    · simp only [hbot_eq, ht, ↓reduceIte, Bool.false_eq_true] at hj

/-- Single-stage collapse of `inflateWidths s (w₀ :: rest)` to `w₀ :: rest` while advancing
`Shallow s` from AND/OR depth `j` to `j + 1`. -/
private theorem exists_next_stage_of_inflateWidths {n g s j : ℕ}
    {p : Program Unbounded.signature n g} (hs : 2 ≤ s)
    (hsize : #{idx | (p.lines idx).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost idx = j + 1} ≤
      2 ^ s)
    (botIsAnd : Bool) (w₀ : ℕ) (rest : List ℕ)
    {ρ : PartialAssignment (Fin n)}
    {emb : Fin (treeLeaves (inflateWidths s (w₀ :: rest))) ↪ Fin n}
    (hfree : ρ.free = univ.image emb)
    (hgood : ∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j →
      Shallow s ρ fun x => p.eval Unbounded.interpretation x idx) :
    ∃ (ρ' : PartialAssignment (Fin n)) (emb' : Fin (treeLeaves (w₀ :: rest)) ↪ Fin n),
      ρ'.Extends ρ ∧
      ρ'.free = univ.image emb' ∧
      (∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 →
        Shallow s ρ' fun x => p.eval Unbounded.interpretation x idx) ∧
      (∀ x : BitString n,
        altTree botIsAnd (inflateWidths s (w₀ :: rest)) (fun q => (ρ'.fill x) (emb q)) =
          altTree (!botIsAnd) (w₀ :: rest) (fun a => x (emb' a))) := by
  let R := treeLeaves (w₀ :: rest)
  let gSize := 32 * s * (Nat.log 2 (4 * R) + 1)
  let r := treeLeaves ((w₀ * gSize) :: rest)
  let embBlock : Fin r × Fin (4 * (R * gSize)) ↪ Fin n := finProdFinEquiv.toEmbedding.trans emb
  have hfree_block : ρ.free = univ.image embBlock := by
    ext y
    simp only [hfree, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨q, hq⟩ => ⟨finProdFinEquiv.symm q,
      (congrArg emb (finProdFinEquiv.apply_symm_apply q)).trans hq⟩,
      fun ⟨ij, hij⟩ => ⟨finProdFinEquiv ij, hij⟩⟩
  let eBlocks : Fin R × Fin gSize ≃ Fin r := stageGroupEquiv w₀ gSize rest
  obtain ⟨σ, hvalid, hnotNeutral, hsurv, hshallow⟩ :=
    exists_blockValid_stage (k := s - 1) (Q := 16 * s) (b := Nat.log 2 (4 * R) + 1)
      (G := fun a => univ.image fun t : Fin gSize => eBlocks (a, t)) hfree_block botIsAnd
      (by omega) (by omega)
      (fun a => by
        rw [card_image_of_injective _ fun _ _ h => (Prod.mk.inj (eBlocks.injective h)).2,
          card_univ, Fintype.card_fin]
        change 32 * s * (Nat.log 2 (4 * R) + 1) = 2 * (16 * s) * (Nat.log 2 (4 * R) + 1)
        ring)
      (fun idx hidx => (Nat.sub_add_cancel (show 1 ≤ s by omega)).symm ▸ hgood idx hidx)
      (Nat.mul_le_mul_left 16 (Nat.sub_le s 1)) hsize
      (le_of_eq <| by
        change 4 * (treeLeaves rest * (w₀ * gSize)) = 4 * (treeLeaves rest * w₀ * gSize)
        ring)
      (Nat.lt_pow_succ_log_self one_lt_two (4 * R))
  choose tSurv htSurv using (fun a =>
    let ⟨_, hi, halive⟩ := hsurv a
    let ⟨t, _, ht⟩ := mem_image.1 hi
    ⟨t, ht ▸ halive⟩ : ∀ a : Fin R, ∃ t : Fin gSize, IsAliveBlock σ (eBlocks (a, t)))
  choose kSurv hkSurv_none hkSurv_other using fun a => hvalid.exists_unique_free_of_alive (htSurv a)
  let emb' : Fin R ↪ Fin n :=
    ⟨fun a => embBlock (eBlocks (a, tSurv a), kSurv a), fun _ _ h =>
      (Prod.mk.inj (eBlocks.injective (Prod.mk.inj (embBlock.injective h)).1)).1⟩
  refine ⟨liftBlock ρ embBlock (killNonSurviving botIsAnd σ (fun a => eBlocks (a, tSurv a)) kSurv),
    emb', extends_liftBlock (fun ij => hfree_block ▸ mem_image_of_mem embBlock (mem_univ ij)) _,
    (free_liftBlock hfree_block _).trans ((congrArg _ (killNonSurviving_free _ _ _ _)).trans
      Finset.image_image),
    fun idx hidx => (hshallow idx hidx).mono (liftBlock_extends_of_extends
      (killNonSurviving_extends botIsAnd hkSurv_none)),
    altTree_collapse_two_layers botIsAnd rest hvalid hnotNeutral tSurv kSurv
      hkSurv_none hkSurv_other⟩

/-! ### Multi-stage depth collapse and exponential circuit lower bounds -/

/-- Multi-stage induction collapsing `sipserWidths s h` down to `[s, s]` across `h` stages. -/
private theorem exists_restriction_sipser {n g s : ℕ} (hs : 2 ≤ s)
    {p : Program Unbounded.signature n g}
    (hsize : #{idx | (p.lines idx).op ≠ .not} ≤ 2 ^ s) :
    ∀ (h j : ℕ) (botIsAnd : Bool) (ρ : PartialAssignment (Fin n))
      (emb : Fin (treeLeaves (sipserWidths s h)) ↪ Fin n),
      ρ.free = univ.image emb →
      (∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j →
        Shallow s ρ fun x => p.eval Unbounded.interpretation x idx) →
      ∃ (ρ' : PartialAssignment (Fin n)) (emb' : Fin (treeLeaves [s, s]) ↪ Fin n)
        (bot' : Bool),
        ρ'.Extends ρ ∧
        ρ'.free = univ.image emb' ∧
        (∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + h →
          Shallow s ρ' fun x => p.eval Unbounded.interpretation x idx) ∧
        (∀ x : BitString n,
          altTree botIsAnd (sipserWidths s h) (fun q => (ρ'.fill x) (emb q)) =
            altTree bot' [s, s] (fun q => x (emb' q))) := by
  intro h
  induction h with
  | zero =>
    intro j botIsAnd ρ emb hfree hgood
    refine ⟨ρ, emb, botIsAnd, PartialAssignment.Extends.refl ρ, hfree,
      by simpa only [Nat.add_zero] using hgood, fun x => congrArg _ <| funext fun q =>
        PartialAssignment.fill_of_eq_none
          (PartialAssignment.mem_free.1 (hfree ▸ mem_image_of_mem emb (mem_univ q))) x⟩
  | succ h ih =>
    intro j botIsAnd ρ emb hfree hgood
    cases hw : sipserWidths s h with
    | nil => exact absurd (hw ▸ length_sipserWidths s h) (by simp)
    | cons w₀ rest =>
      have himg {k m : ℕ} (e : Fin k ≃ Fin m) (f : Fin m ↪ Fin n) :
          univ.image (e.toEmbedding.trans f) = univ.image f :=
        (Finset.image_image (g := f) (f := e)).symm.trans
          (congrArg (Finset.image f) (Finset.image_univ_of_surjective e.surjective))
      have hsucc : sipserWidths s (h + 1) = inflateWidths s (w₀ :: rest) := by
        simp only [sipserWidths, hw]
      let emb₁ := (finCongr (congrArg treeLeaves hsucc.symm)).toEmbedding.trans emb
      obtain ⟨ρ₁, emb₂, hρ₁_ext, hρ₁_free, hρ₁_good, hρ₁_tree⟩ :=
        exists_next_stage_of_inflateWidths hs
          ((card_le_card fun idx hidx =>
            mem_filter.2 ⟨mem_univ idx, (mem_filter.1 hidx).2.1⟩).trans hsize)
          botIsAnd w₀ rest (emb := emb₁) (hfree.trans (himg _ emb).symm) hgood
      let emb₂' := (finCongr (congrArg treeLeaves hw)).toEmbedding.trans emb₂
      obtain ⟨ρ', emb', bot', hρ'_ext, hρ'_free, hρ'_good, hρ'_tree⟩ :=
        ih (j + 1) (!botIsAnd) ρ₁ emb₂' (hρ₁_free.trans (himg _ emb₂).symm) hρ₁_good
      refine ⟨ρ', emb', bot', hρ'_ext.trans hρ₁_ext, hρ'_free,
        fun idx hidx => hρ'_good idx (by omega), fun x =>
          (altTree_cast hsucc.symm _).symm.trans <|
            ((congrArg _ <| funext fun q =>
              congrFun (PartialAssignment.fill_fill_of_extends hρ'_ext x).symm (emb₁ q)).trans
              (hρ₁_tree (ρ'.fill x))).trans <| (altTree_cast hw _).symm.trans (hρ'_tree x)⟩

/-- Unified multi-stage lower bound starting from any base depth `j` whose gates are `s`-shallow
under `PartialAssignment.empty`. -/
private theorem two_pow_le_card_andOr_of_computes_sipser_of_shallow {d s j : ℕ}
    (hd : 2 ≤ d) (hs : 2 ≤ s) (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ j + (d - 1))
    (hgood : ∀ idx, C.program.depthsWith Unbounded.andOrCost idx ≤ j →
      Shallow s PartialAssignment.empty fun x =>
        C.program.eval Unbounded.interpretation x idx) :
    2 ^ s ≤ #{idx | (C.program.lines idx).op ≠ .not} := by
  by_contra! hlt
  obtain ⟨ρ', emb', bot', -, -, hgood', htree'⟩ :=
    exists_restriction_sipser hs hlt.le (d - 2) j botIsAnd
      PartialAssignment.empty (Function.Embedding.refl _) (by ext; simp) hgood
  exact not_forall_trace_fill_eq_altTree_two_bne bot' hs le_rfl le_rfl emb' hgood' (C.outputs 0)
    (((C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hdepth).trans (by omega))
    false fun y => by
      rw [Bool.bne_false]
      exact (congrFun (hC (ρ'.fill y)) 0).trans (htree' y)

/-- **Block-switching exponential lower bound for Sipser trees** (counting AND/OR gates): for
`d ≥ 2` and `s ≥ 2`, any unbounded fan-in circuit of AND/OR depth at most `d - 1` computing the
depth-`d` inflated Sipser tree `altTree botIsAnd (sipserWidths s (d - 2))` has at least `2 ^ s`
AND/OR gates [Sipser1983Borel], [Jukna2012]. Note that `sipserWidths s (d - 2)` has
`N ≤ (C_d * s) ^ (6 * 2 ^ (d - 2) - 4)` leaves under unconditioned block projections (rather than
Håstad's `2 ^ Ω(N ^ (1 / (d - 1)))` bound [Hastad1986]). -/
theorem two_pow_le_card_andOr_of_computes_sipser {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ d - 1) :
    2 ^ s ≤ #{idx | (C.program.lines idx).op ≠ .not} :=
  two_pow_le_card_andOr_of_computes_sipser_of_shallow hd hs botIsAnd hC (by omega)
    fun idx hidx =>
      (Unbounded.shallow_two_trace_of_wireDepthsWith_eq_zero _ (.gate idx)
        (Nat.le_zero.1 hidx)).of_le hs

/-- **Block-switching exponential lower bound for Sipser trees** (counting all gates): for `d ≥ 2`
and `s ≥ 2`, any unbounded fan-in circuit of AND/OR depth at most `d - 1` computing the depth-`d`
inflated Sipser tree `altTree botIsAnd (sipserWidths s (d - 2))` has at least `2 ^ s` gates. -/
theorem two_pow_le_size_of_computes_sipser {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ d - 1) :
    2 ^ s ≤ C.size :=
  (two_pow_le_card_andOr_of_computes_sipser hd hs botIsAnd hC hdepth).trans
    ((card_filter_le _ _).trans (by simp))

/-- **Block-switching exponential lower bound for depth-`d` circuits with `s`-shallow depth-`1`
gates** (counting AND/OR gates), after [Sipser1983Borel] and [Hastad1986]: for `d ≥ 2` and
`s ≥ 2`, if every gate of AND/OR depth at most `1` is already `s`-shallow under
`PartialAssignment.empty` (for instance, bottom fan-in `< s`), then any unbounded fan-in circuit of
AND/OR depth at most `d` computing the depth-`d` inflated Sipser tree
`altTree botIsAnd (sipserWidths s (d - 2))` has at least `2 ^ s` AND/OR gates. As in
`two_pow_le_card_andOr_of_computes_sipser`, `sipserWidths s (d - 2)` has
`N ≤ (C_d * s) ^ (6 * 2 ^ (d - 2) - 4)` leaves under unconditioned block projections (giving a
`2 ^ Ω(N ^ (2 ^ (-Θ(d))))` size bound rather than Håstad's `2 ^ Ω(N ^ (1 / (d - 1)))` bound). -/
theorem two_pow_le_card_andOr_of_computes_sipser_of_depthOne_shallow {d s : ℕ}
    (hd : 2 ≤ d) (hs : 2 ≤ s) (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ d)
    (hdepth1 : ∀ idx, C.program.depthsWith Unbounded.andOrCost idx ≤ 1 →
      Shallow s PartialAssignment.empty fun x =>
        C.program.eval Unbounded.interpretation x idx) :
    2 ^ s ≤ #{idx | (C.program.lines idx).op ≠ .not} :=
  two_pow_le_card_andOr_of_computes_sipser_of_shallow hd hs botIsAnd hC (by omega) hdepth1

/-- **Block-switching exponential lower bound for depth-`d` circuits with `s`-shallow depth-`1`
gates** (counting all gates). -/
theorem two_pow_le_size_of_computes_sipser_of_depthOne_shallow {d s : ℕ}
    (hd : 2 ≤ d) (hs : 2 ≤ s) (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ d)
    (hdepth1 : ∀ idx, C.program.depthsWith Unbounded.andOrCost idx ≤ 1 →
      Shallow s PartialAssignment.empty fun x =>
        C.program.eval Unbounded.interpretation x idx) :
    2 ^ s ≤ C.size :=
  (two_pow_le_card_andOr_of_computes_sipser_of_depthOne_shallow hd hs botIsAnd hC hdepth
    hdepth1).trans ((card_filter_le _ _).trans (by simp))

/-- **Block-switching exponential lower bound for Sipser trees**, counting negations in depth. -/
theorem two_pow_le_size_of_computes_sipser_of_depth_le {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depth ≤ d - 1) :
    2 ^ s ≤ C.size :=
  two_pow_le_size_of_computes_sipser hd hs botIsAnd hC
    ((C.depthWith_le_depth Unbounded.andOrCost_le_one).trans hdepth)

/-- Converting the Sipser parameter `s` to a stretched-exponential lower bound in the leaf count
`N = treeLeaves (sipserWidths s h)`: `2 ^ (N ^ (1 / sipserExp h) / sipserConst h) ≤ 2 ^ s`. -/
theorem two_rpow_treeLeaves_le_two_pow (s h : ℕ) :
    (2 : ℝ) ^
      ((treeLeaves (sipserWidths s h) : ℝ) ^ ((sipserExp h : ℝ)⁻¹) / sipserConst h) ≤
      ((2 ^ s : ℕ) : ℝ) := by
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast treeLeaves_sipserWidths_le s h :
      (treeLeaves (sipserWidths s h) : ℝ) ≤ ((sipserConst h * s : ℕ) : ℝ) ^ sipserExp h)
    (by positivity : (0 : ℝ) ≤ (sipserExp h : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by have := two_le_sipserExp h; omega),
    Nat.cast_mul] at hpow
  simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      ((div_le_iff₀ (Nat.cast_pos.2 (one_le_sipserConst h))).2 (hpow.trans_eq (mul_comm _ _)))

/-- **Fixed-depth explicit `2 ^ (N ^ (1 / (6 * 2 ^ (d - 2) - 4)) / C_d)` lower bound (`Real.rpow`
form):** for every `d ≥ 2` and `s ≥ 2`, any unbounded fan-in circuit of AND/OR depth at most `d - 1`
computing the depth-`d` inflated Sipser tree on `N = treeLeaves (sipserWidths s (d - 2))` inputs has
size at least `2 ^ (N ^ (1 / sipserExp (d - 2)) / sipserConst (d - 2))`, where
`sipserExp (d - 2) = 6 * 2 ^ (d - 2) - 4` (giving an unconditional exponential lower bound at every
fixed depth `d`, with exponent `2 ^ (-Θ(d))` rather than Håstad's `1 / (d - 1)` [Hastad1986]). -/
theorem two_rpow_le_size_of_computes_sipser {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    (botIsAnd : Bool)
    {C : Circuit Unbounded.signature (treeLeaves (sipserWidths s (d - 2))) 1}
    (hC : C.Computes Unbounded.interpretation
      (single (altTree botIsAnd (sipserWidths s (d - 2)))))
    (hdepth : C.depthWith Unbounded.andOrCost ≤ d - 1) :
    (2 : ℝ) ^
      ((treeLeaves (sipserWidths s (d - 2)) : ℝ) ^ ((sipserExp (d - 2) : ℝ)⁻¹) /
        sipserConst (d - 2)) ≤ C.size :=
  (two_rpow_treeLeaves_le_two_pow s (d - 2)).trans (by
    exact_mod_cast two_pow_le_size_of_computes_sipser hd hs botIsAnd hC hdepth)

/-! ### Sipser languages and separation of AC⁰ depth levels -/

open scoped Classical in
/-- Slice function of the depth-`(h + 2)` Sipser language: evaluates
`altTree true (sipserWidths s h)` at the unique `s ≥ 2` with
`treeLeaves (sipserWidths s h) = n`, and returns `false` on all other input lengths. -/
@[expose] noncomputable def sipserSlice (h n : ℕ) (x : BitString n) : Bool :=
  if hn : ∃ s, 2 ≤ s ∧ treeLeaves (sipserWidths s h) = n then
    altTree true (sipserWidths (Classical.choose hn) h)
      (fun i => x (Fin.cast (Classical.choose_spec hn).2 i))
  else
    false

/-- On the canonical Sipser input length `treeLeaves (sipserWidths s h)` (`s ≥ 2`), `sipserSlice`
evaluates `altTree true (sipserWidths s h)`. -/
theorem sipserSlice_treeLeaves {s : ℕ} (hs : 2 ≤ s) (h : ℕ)
    (x : BitString (treeLeaves (sipserWidths s h))) :
    sipserSlice h (treeLeaves (sipserWidths s h)) x = altTree true (sipserWidths s h) x := by
  have hex : ∃ s', 2 ≤ s' ∧ treeLeaves (sipserWidths s' h) = treeLeaves (sipserWidths s h) :=
    ⟨s, hs, rfl⟩
  rw [sipserSlice, dite_eq_left hex]
  exact altTree_cast (congrArg (fun k => sipserWidths k h)
    ((strictMono_treeLeaves_sipserWidths h).injective (Classical.choose_spec hex).2)) x

/-- The depth-`d` Sipser language (`d ≥ 2`), separating `AC0Depth (d - 1)` from `AC0GateDepth d`. -/
@[expose] noncomputable def sipserLang (d : ℕ) : Language Bool :=
  Language.ofSlices (sipserSlice (d - 2))

/-- For every `d ≥ 2`, `sipserLang d` is in `AC0GateDepth d` (with linear-size circuits). -/
theorem sipserLang_mem_AC0GateDepth {d : ℕ} (hd : 2 ≤ d) : sipserLang d ∈ AC0GateDepth d := by
  refine ⟨fun n => n + 1, by fun_prop, fun n => ?_⟩
  by_cases hn : ∃ s, 2 ≤ s ∧ treeLeaves (sipserWidths s (d - 2)) = n
  · obtain ⟨s, hs, rfl⟩ := hn
    refine ⟨altTreeCircuit true (sipserWidths s (d - 2)), fun x => funext fun j => ?_,
      (depth_altTreeCircuit_le true _).trans (by rw [length_sipserWidths]; omega),
      (size_altTreeCircuit_le true (two_le_mem_sipserWidths hs (d - 2))).trans (Nat.le_succ _)⟩
    rw [Subsingleton.elim j 0, eval_altTreeCircuit]
    simp only [single, sipserLang, Language.slice_ofSlices, sipserSlice_treeLeaves hs]
  · refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, fun x => funext fun _ => ?_,
      (Unbounded.depth_constCircuit_le false).trans (by omega),
      by simp only [Unbounded.size_constCircuit]; omega⟩
    simp only [Unbounded.eval_constCircuit, single, sipserLang, Language.slice_ofSlices,
      sipserSlice, dite_eq_right hn]

/-- For every `d ≥ 1`, `sipserLang (d + 1)` is NOT in `AC0Depth d`. -/
theorem sipserLang_notMem_AC0Depth {d : ℕ} (hd : 1 ≤ d) : sipserLang (d + 1) ∉ AC0Depth d := by
  obtain ⟨h, rfl⟩ : ∃ h, d = h + 1 := ⟨d - 1, by omega⟩
  rintro ⟨size, hsize, hC⟩
  obtain ⟨s, hlt, hs⟩ :=
    ((hsize.comp (polynomiallyBounded_treeLeaves_sipserWidths h)).eventually_lt_two_pow.and
      (Filter.eventually_ge_atTop 2)).exists
  obtain ⟨C, hcomp, hdep, hsz⟩ := hC (treeLeaves (sipserWidths s h))
  have hlb := two_pow_le_size_of_computes_sipser (d := h + 2) (by omega) hs true
    (show C.Computes Unbounded.interpretation (single (altTree true (sipserWidths s h))) from
      fun x => funext fun j => by
        simpa only [single, sipserLang, Language.slice_ofSlices, show (h + 1) + 1 - 2 = h by omega,
          sipserSlice_treeLeaves hs h] using congrFun (hcomp x) j) (by omega)
  omega

end Sipser

/-! ### Depth `0` vs. depth `1` and the complete strict AC⁰ hierarchy -/

/-- Every wire of AND/OR depth `0` computes a literal `x i != b`. -/
private theorem exists_input_bne_of_wireDepthsWith_eq_zero {n g : ℕ}
    (p : Program Unbounded.signature n g) (w : Wire n g)
    (hw : p.wireDepthsWith Unbounded.andOrCost w = 0) :
    ∃ (i : Fin n) (b : Bool), ∀ x, p.trace Unbounded.interpretation x w = (x i != b) := by
  refine p.wire_induction (P := fun w => p.wireDepthsWith Unbounded.andOrCost w = 0 →
    ∃ (i : Fin n) (b : Bool), ∀ x, p.trace Unbounded.interpretation x w = (x i != b))
    (fun i _ => ⟨i, false, fun _ => by simp⟩) (fun k ih hk => ?_) w hw
  have hop : (p.lines k).op = .not := by_contra fun hne => by
    have hcost := p.cost_le_depthsWith Unbounded.andOrCost k
    rw [Unbounded.andOrCost_eq_one_of_ne_not hne] at hcost
    change p.depthsWith Unbounded.andOrCost k = 0 at hk
    omega
  obtain ⟨i, b, hi⟩ := ih ⟨0, by simp [hop]⟩ <| Nat.eq_zero_of_le_zero <|
    (Nat.le_add_right _ _).trans
      ((p.wireDepthsWith_lines_add_le Unbounded.andOrCost k _).trans hk.le)
  exact ⟨i, !b, fun x => by
    rw [p.trace_gate, Unbounded.interpretation_of_op_eq_not hop, hi x]
    cases x i <;> cases b <;> rfl⟩

/-- The all-ones language (`AND_n`), separating `AC0Depth 0` from `AC0GateDepth 1`. -/
private def allTrueLang : Language Bool :=
  Language.ofSlices fun n x => decide (∀ i : Fin n, x i = true)

private theorem allTrueLang_mem_AC0GateDepth_one : allTrueLang ∈ AC0GateDepth 1 :=
  ⟨fun _ => 1, by fun_prop, fun n =>
    ⟨Circuit.oneGate (.and n) id, fun _ => funext fun _ => by simp [allTrueLang, single],
      (Circuit.depth_oneGate _ _).le, (Circuit.size_oneGate _ _).le⟩⟩

private theorem allTrueLang_notMem_AC0Depth_zero : allTrueLang ∉ AC0Depth 0 := by
  rintro ⟨_, -, hC⟩
  obtain ⟨C, hcomp, hdep, -⟩ := hC 2
  obtain ⟨i, b, hi⟩ := exists_input_bne_of_wireDepthsWith_eq_zero C.program (C.outputs 0) <|
    Nat.eq_zero_of_le_zero
      ((C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hdep)
  have heq (x : BitString 2) : (x i != b) = decide (∀ j : Fin 2, x j = true) :=
    (hi x).symm.trans <| by
      simpa only [Circuit.eval, single, allTrueLang, Language.slice_ofSlices, Function.comp_apply]
        using congrFun (hcomp x) 0
  match i with
  | ⟨0, _⟩ => cases b <;> first | simpa using heq ![true, false] | simpa using heq ![false, true]
  | ⟨1, _⟩ => cases b <;> first | simpa using heq ![true, false] | simpa using heq ![false, true]

/-- **Strict AC⁰ depth hierarchy (AND/OR depth, negations free):** for every `d : ℕ`,
`AC0Depth d ⊂ AC0Depth (d + 1)` [Sipser1983Borel], [Hastad1986]. -/
theorem AC0Depth_ssubset_succ (d : ℕ) : AC0Depth d ⊂ AC0Depth (d + 1) :=
  Set.ssubset_iff_subset_ne.2 ⟨AC0Depth_mono (Nat.le_succ d), fun heq => match d with
    | 0 => allTrueLang_notMem_AC0Depth_zero
        (heq ▸ AC0GateDepth_subset_AC0Depth 1 allTrueLang_mem_AC0GateDepth_one)
    | d + 1 => Sipser.sipserLang_notMem_AC0Depth (Nat.succ_pos d)
        (heq ▸ AC0GateDepth_subset_AC0Depth _ (Sipser.sipserLang_mem_AC0GateDepth (by omega)))⟩

/-- **Strict AC⁰ depth hierarchy (gate depth, counting negations):** for every `d : ℕ`,
`AC0GateDepth d ⊂ AC0GateDepth (d + 1)` [Sipser1983Borel], [Hastad1986]. -/
theorem AC0GateDepth_ssubset_succ (d : ℕ) : AC0GateDepth d ⊂ AC0GateDepth (d + 1) :=
  Set.ssubset_iff_subset_ne.2 ⟨AC0GateDepth_mono (Nat.le_succ d), fun heq => match d with
    | 0 => allTrueLang_notMem_AC0Depth_zero
        (AC0GateDepth_subset_AC0Depth 0 (heq ▸ allTrueLang_mem_AC0GateDepth_one))
    | d + 1 => Sipser.sipserLang_notMem_AC0Depth (Nat.succ_pos d)
        (AC0GateDepth_subset_AC0Depth _ (heq ▸ Sipser.sipserLang_mem_AC0GateDepth (by omega)))⟩

/-- Strict inclusion `AC0Depth d₁ ⊂ AC0Depth d₂` whenever `d₁ < d₂`. -/
theorem AC0Depth_ssubset_of_lt {d₁ d₂ : ℕ} (h : d₁ < d₂) : AC0Depth d₁ ⊂ AC0Depth d₂ :=
  (AC0Depth_ssubset_succ d₁).trans_subset (AC0Depth_mono h)

/-- Strict inclusion `AC0GateDepth d₁ ⊂ AC0GateDepth d₂` whenever `d₁ < d₂`. -/
theorem AC0GateDepth_ssubset_of_lt {d₁ d₂ : ℕ} (h : d₁ < d₂) :
    AC0GateDepth d₁ ⊂ AC0GateDepth d₂ :=
  (AC0GateDepth_ssubset_succ d₁).trans_subset (AC0GateDepth_mono h)

end Cslib.Circuits.Boolean
