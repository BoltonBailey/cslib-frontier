/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AuxiliaryFormula
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Circuit.Formula.Composition
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Combinatorics.HalvingCover
import CslibFrontier.Foundations.Combinatorics.Janson
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive row summaries and strengthened restrictions for `U_m ⋄ KW_g`

This module formalizes five **original** structural and quantitative results motivated by
Question 7.3 of [ChukhinKulikovMihajlinSmal2026] (see Section 7, p. 23 of `arXiv:2611.36230v1`,
PDF p. 24). Specifically, Question 7.3 asks for the composition lower bound for **every**
sufficiently dense subset `X` of a suitable core `S^m`, whereas our main theorem
`le_ecomplexity_of_adaptive_summary` requires `X` (`X_fin`) to be a **union of adaptive
row-summary cells** (`(T, gᵐ)`-cells), so Question 7.3 itself remains open in full generality.
These results extend `CslibFrontier.Computability.Circuit.Boolean.AuxiliaryFormula` and
`CslibFrontier.Computability.Communication.DenseRestriction`.

1. **Monotone auxiliary selector-to-protocol converse (`exists_protocol_of_auxPositive`).**
   Converse to Lemma 6.1 (`exists_auxFormula`) of [ChukhinKulikovMihajlinSmal2026]: any
   De Morgan formula `φ(Z, p)` whose auxiliary variables `p_c` occur positively (`AuxSigned`)
   and which computes `p_{gᵐ(Z)}` on `X` converts back to a protocol solving `composeKW g` on
   `X × X` of depth at most `φ.depthWith binaryCost`.
2. **Two-label codeword slice reductions.** Comparable complete label fibers `c₀ < c₁` embed
   `KW_g` into `R_g(X)` with zero depth loss (`formulaDepth_le_ecomplexity_comparable_slice`), and
   incomparable fibers `c₀ ≠ c₁` reduce with at most `⌈log₂ n⌉` depth loss via a halving cover
   (`formulaDepth_le_ecomplexity_incomparable_slice`).
3. **Pointwise row-fiber bound (`card_rowFiber_le_of_hard`).** Under `(d, α)`-hardness on `S`
   (`HardSet`), any depth-`d` protocol forces every single-row fiber to size at most
   `(1/2 + α) |S|`.
4. **Adaptive row-summary density bound (`density_highCells_adaptive_le`).** For any adaptive
   row-query tree `T` making at most `b` queries per row whose leaf row conjunctions have
   `binaryCost` depth at most `d`, and any protocol of depth at most `d` under
   `HardSet g S (d + 1) α`, the union `adaptiveHighCells` of leaf cells `(R, c)` with conditional
   `X`-density at least `3/5` covers at most `(1/2 + 16 m α 2^b)^m` of `S^m`.
5. **Communication lower bound for adaptive cell unions
   (`le_ecomplexity_of_adaptive_summary`).** When `X_fin ⊆ S^m` is a union of `(T, gᵐ)`-cells with
   `|X_fin| / |S|^m ≥ 2 / 2^m` and `16 m^2 α 2^b ≤ 1/8`, every protocol for `R_g(X_fin)` has
   depth at least `d + 1` (distinct from full Question 7.3, which quantifies over arbitrary dense
   subsets of `S^m`).

## Main definitions

* `Cslib.Circuits.Boolean.AuxSigned`: syntactic sign invariant for auxiliary variables in
  `φ(Z, p)`.
* `Cslib.Circuits.Boolean.HardSet`: `(t, α)`-hard core `S ⊆ {0, 1}ⁿ` against depth-`t` formulas.
* `Cslib.Circuits.Boolean.boxSet`: axis-aligned row-filtered label cell inside `S^m`.
* `Cslib.Circuits.Boolean.RowQueryTree`: adaptive decision tree querying shallow row predicates.
* `Cslib.Circuits.Boolean.adaptiveHighCells`: union of heavy `(R, c)` leaf cells.

## Main results

* `Cslib.Circuits.Boolean.exists_protocol_of_auxPositive`: original converse to Lemma 6.1.
* `Cslib.Circuits.Boolean.formulaDepth_le_ecomplexity_comparable_slice`: lossless comparable-slice
  reduction.
* `Cslib.Circuits.Boolean.formulaDepth_le_ecomplexity_incomparable_slice`: incomparable-slice
  reduction with `Nat.clog 2 n` loss.
* `Cslib.Circuits.Boolean.card_rowFiber_le_of_hard`: pointwise row-fiber bound under `HardSet`.
* `Cslib.Circuits.Boolean.RowQueryTree.rowFormula_depth_le_of_predDepthLe`: `d₀ + ⌈log₂ b⌉`
  depth bound on leaf row conjunctions.
* `Cslib.Circuits.Boolean.density_highCells_adaptive_le`: adaptive-tree heavy-cell density bound.
* `Cslib.Circuits.Boolean.le_ecomplexity_of_adaptive_summary`: protocol depth lower bound on
  adaptive cell unions.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin, and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026], Question 7.3
  (`arXiv:2611.36230v1`, Section 7, p. 23; STOC submission 865).
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Communication Cslib.BitString Formula
open Cslib.ForMathlib.Finset (exists_cover_zero_or_one)

variable {m n : ℕ}

/-! ### 1. Exact monotone selector-to-protocol converse -/

/-- Auxiliary variables `v ≥ m * n` appear with sign `sign` along a path from the root
(`sign = true` means positive / even number of negations). Matrix variables `v < m * n` may
appear with either sign. -/
@[expose] def AuxSigned (m n : ℕ) : Formula signature (m * n + 2 ^ m) → Bool → Prop
  | .input v, sign => sign = true ∨ (v : ℕ) < m * n
  | .gate op args, sign =>
    match op, args with
    | .const _, _ => True
    | .not, args => AuxSigned m n (args 0) (!sign)
    | .and, args => AuxSigned m n (args 0) sign ∧ AuxSigned m n (args 1) sign
    | .or, args => AuxSigned m n (args 0) sign ∧ AuxSigned m n (args 1) sign

private theorem run_kwProtocol_auxSigned [NeZero (m * n + 2 ^ m)]
    (φ : Formula signature (m * n + 2 ^ m)) (onAlice : Bool)
    {x y : BitString (m * n + 2 ^ m)} (hs : AuxSigned m n φ (!onAlice))
    (hx : φ.eval interpretation x = onAlice) (hy : φ.eval interpretation y = !onAlice) :
    (((φ.kwProtocol onAlice).run x y : ℕ) < m * n) ∨
      (x ((φ.kwProtocol onAlice).run x y) = false ∧
        y ((φ.kwProtocol onAlice).run x y) = true) := by
  induction φ generalizing onAlice with
  | input v =>
    cases onAlice <;> simp_all [Formula.kwProtocol, AuxSigned]
  | gate op args ih =>
    cases op with
    | const c => cases onAlice <;> simp_all [eval_gate, interpretation]
    | not =>
      exact ih 0 (!onAlice) (by simpa [AuxSigned] using hs)
        (by simpa [interpretation] using hx) (by simpa [interpretation] using hy)
    | and =>
      cases onAlice
      · simp only [eval_gate, interpretation, Bool.not_false, Bool.and_eq_true,
          Bool.and_eq_false_iff] at hx hy
        cases h : (args 0).eval interpretation x with
        | false => simpa [Formula.kwProtocol, h] using ih 0 false hs.1 h hy.1
        | true =>
          simpa [Formula.kwProtocol, h] using ih 1 false hs.2 (hx.resolve_left (by simp [h])) hy.2
      · simp only [eval_gate, interpretation, Bool.not_true, Bool.and_eq_true,
          Bool.and_eq_false_iff] at hx hy
        cases h : (args 0).eval interpretation y with
        | false => simpa [Formula.kwProtocol, h] using ih 0 true hs.1 hx.1 h
        | true =>
          simpa [Formula.kwProtocol, h] using ih 1 true hs.2 hx.2 (hy.resolve_left (by simp [h]))
    | or =>
      cases onAlice
      · simp only [eval_gate, interpretation, Bool.not_false, Bool.or_eq_true,
          Bool.or_eq_false_iff] at hx hy
        cases h : (args 0).eval interpretation y with
        | false =>
          simpa [Formula.kwProtocol, h] using ih 1 false hs.2 hx.2 (hy.resolve_left (by simp [h]))
        | true => simpa [Formula.kwProtocol, h] using ih 0 false hs.1 hx.1 h
      · simp only [eval_gate, interpretation, Bool.not_true, Bool.or_eq_true,
          Bool.or_eq_false_iff] at hx hy
        cases h : (args 0).eval interpretation x with
        | false =>
          simpa [Formula.kwProtocol, h] using ih 1 true hs.2 (hx.resolve_left (by simp [h])) hy.2
        | true => simpa [Formula.kwProtocol, h] using ih 0 true hs.1 h hy.1

/-- **Converse to Lemma 6.1 (`exists_auxFormula` in [ChukhinKulikovMihajlinSmal2026]).** Any
formula `φ(Z, p)` whose auxiliary variables occur positively and which evaluates to `p_{gᵐ(Z)}` on
every `Z ∈ X` gives a protocol solving `composeKW g` on `X × X` of depth at most
`φ.depthWith binaryCost`. -/
theorem exists_protocol_of_auxPositive {g : BitString n → Bool}
    {X : Set (Fin m → BitString n)} {φ : Formula signature (m * n + 2 ^ m)}
    (hpos : AuxSigned m n φ true)
    (hφ : ∀ Z ∈ X, ∀ q : BitString m → Bool,
      φ.eval interpretation (auxInput Z q) = q (rowValues g Z)) :
    ∃ p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n)),
      p.Solves (composeKW g) X X ∧ p.depth ≤ φ.depthWith binaryCost := by
  have : NeZero (m * n + 2 ^ m) := ⟨by positivity⟩
  let qA (A : Fin m → BitString n) : BitString m → Bool := fun c => decide (c ≠ rowValues g A)
  let qB (B : Fin m → BitString n) : BitString m → Bool := fun c => decide (c = rowValues g B)
  let proj : Fin (m * n + 2 ^ m) → Option (Fin m × Fin n) := fun v =>
    if h : (v : ℕ) < m * n then some (finProdFinEquiv.symm ⟨v, h⟩) else none
  let p := ((φ.kwProtocol false).comap (fun A => auxInput A (qA A))
    (fun B => auxInput B (qB B))).map proj
  refine ⟨p, fun A hA B hB => ?_, by simpa [p] using Formula.depth_kwProtocol_le φ false⟩
  have hA' : φ.eval interpretation (auxInput A (qA A)) = false := by simpa [qA] using hφ A hA (qA A)
  have hB' : φ.eval interpretation (auxInput B (qB B)) = true := by simpa [qB] using hφ B hB (qB B)
  have hdiff := Formula.differsAt_run_kwProtocol φ false hA' hB'
  have hstep := run_kwProtocol_auxSigned φ false hpos hA' hB'
  dsimp only [p, proj]
  rw [Protocol.run_map, Protocol.run_comap]
  set v := (φ.kwProtocol false).run (auxInput A (qA A)) (auxInput B (qB B))
  by_cases hv : (v : ℕ) < m * n
  · simp only [hv, ↓reduceDIte, composeKW]
    have hmat : v = matrixVar (finProdFinEquiv.symm ⟨v, hv⟩).1 (finProdFinEquiv.symm ⟨v, hv⟩).2 :=
      Fin.ext (by simp only [matrixVar, Fin.val_castAdd, Prod.mk.eta, Equiv.apply_symm_apply])
    dsimp only [DiffersAt] at hdiff
    rwa [hmat, auxInput_matrixVar, auxInput_matrixVar] at hdiff
  · simp only [hv, ↓reduceDIte, composeKW]
    obtain ⟨hx0, hy1⟩ := hstep.resolve_left hv
    have haux : v = auxVar (n := n) ((equivFin m).symm ⟨v - m * n, by omega⟩) :=
      Fin.ext (by simp only [auxVar, Fin.val_natAdd, Equiv.apply_symm_apply]; omega)
    rw [haux, auxInput_auxVar] at hx0 hy1
    simp only [qA, qB, decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hx0 hy1
    exact fun i => congrFun (hx0.symm.trans hy1) i

/-! ### 2. Comparable and incomparable two-label codeword slices -/

/-- **Lossless comparable codeword slice.** If `c₀ < c₁` (componentwise `c₀ ≤ c₁` with `c₀ ≠ c₁`)
and `X` contains both complete label fibers `gᵐ = c₀` and `gᵐ = c₁`, then `D(g) ≤ CC(R_g(X))`
with zero depth loss (because `composeKW g` allows repeated rows). -/
theorem formulaDepth_le_ecomplexity_comparable_slice {g : BitString n → Bool}
    {X : Set (Fin m → BitString n)} {c₀ c₁ : BitString m} (hne : c₀ ≠ c₁)
    (hcomp : ∀ i, c₀ i = true → c₁ i = true)
    (hsub : {Z | rowValues g Z = c₀ ∨ rowValues g Z = c₁} ⊆ X) :
    (formulaDepth g : ℕ∞) ≤ Protocol.ecomplexity (composeKW g) X X := by
  by_cases h01 : (∃ x₀, g x₀ = false) ∧ ∃ x₁, g x₁ = true
  · rcases h01 with ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => by
      subst h
      exact Bool.false_ne_true (hx₀.symm.trans (Subsingleton.elim x₀ x₁ ▸ hx₁))
    let emb (x : BitString n) : Fin m → BitString n :=
      fun i => if c₀ i = c₁ i then (if c₀ i then x₁ else x₀) else x
    have hrv (x : BitString n) : rowValues g (emb x) = if g x then c₁ else c₀ := funext fun i => by
      have := hcomp i
      dsimp only [rowValues, emb]
      cases hc0 : c₀ i <;> cases hc1 : c₁ i <;> cases hgx : g x <;> simp_all
    refine Protocol.le_ecomplexity_iff.2 fun p hp => ?_
    let qKW : KWProtocol (Fin n) :=
      (p.comap emb emb).map fun o => Option.elim o ⟨0, hn_pos⟩ Prod.snd
    have hsol : qKW.Solves DiffersAt {x | g x = true} {y | g y = false} := fun x hx y hy => by
      have hrx : rowValues g (emb x) = c₁ := by rw [hrv, show g x = true from hx]; rfl
      have hry : rowValues g (emb y) = c₀ := by rw [hrv, show g y = false from hy]; rfl
      have hcompXY := hp (emb x) (hsub (Or.inr hrx)) (emb y) (hsub (Or.inl hry))
      dsimp only [qKW]
      rw [Protocol.run_map, Protocol.run_comap]
      cases hrun : p.run (emb x) (emb y) with
      | none =>
        rw [hrun] at hcompXY
        exact absurd (hry.symm.trans ((funext hcompXY).symm.trans hrx)) hne
      | some ij =>
        rw [hrun] at hcompXY
        change emb x ij.1 ij.2 ≠ emb y ij.1 ij.2 at hcompXY
        by_cases hci : c₀ ij.1 = c₁ ij.1 <;> simp only [emb, hci, ↓reduceIte] at hcompXY
        · exact absurd rfl hcompXY
        · exact hcompXY
    obtain ⟨F, hF, hFd⟩ := exists_formula_of_solves hsol
    exact_mod_cast (formulaDepth_le hF).trans (by simpa [qKW] using hFd)
  · have hb : ∀ x, g x = !decide (∃ y, g y = false) := fun x => by
      by_cases h : ∃ y, g y = false <;> cases hx : g x <;> grind
    rw [Nat.eq_zero_of_le_zero ((formulaDepth_le (F := .const (!decide (∃ y, g y = false)))
      fun x => by simp [hb x]).trans (by simp))]
    simp

private def pairSliceEmbed (c₀ c₁ : BitString m) (x₀ x₁ u v : BitString n) :
    Fin m → BitString n :=
  fun i => if c₀ i = c₁ i then (if c₀ i then x₁ else x₀)
    else if c₀ i = false then u else v

private theorem rowValues_pairSliceEmbed {g : BitString n → Bool} {c₀ c₁ : BitString m}
    {x₀ x₁ u v : BitString n} (hx₀ : g x₀ = false) (hx₁ : g x₁ = true) (b : Bool)
    (hu : g u = b) (hv : g v = !b) :
    rowValues g (pairSliceEmbed c₀ c₁ x₀ x₁ u v) = if b then c₁ else c₀ := funext fun i => by
  dsimp only [rowValues, pairSliceEmbed]
  cases hc0 : c₀ i <;> cases hc1 : c₁ i <;> cases b <;> simp_all

private noncomputable def twoBlockFormula (φ : Formula signature (m * n + 2 ^ m))
    (c₀ c₁ : BitString m) (x₀ x₁ : BitString n) : Formula signature (2 * n) :=
  φ.bind (Fin.addCases
    (fun a =>
      if c₀ (finProdFinEquiv.symm a).fst = c₁ (finProdFinEquiv.symm a).fst then
        .const (if c₀ (finProdFinEquiv.symm a).fst then x₁ (finProdFinEquiv.symm a).snd
          else x₀ (finProdFinEquiv.symm a).snd)
      else if c₀ (finProdFinEquiv.symm a).fst = false then
        .input (finProdFinEquiv (0, (finProdFinEquiv.symm a).snd))
      else .input (finProdFinEquiv (1, (finProdFinEquiv.symm a).snd)))
    (fun c => .const (decide ((equivFin m).symm c = c₁))))

private theorem depthWith_twoBlockFormula_le (φ : Formula signature (m * n + 2 ^ m))
    (c₀ c₁ : BitString m) (x₀ x₁ : BitString n) :
    (twoBlockFormula φ c₀ c₁ x₀ x₁).depthWith binaryCost ≤ φ.depthWith binaryCost :=
  (depthWith_bind_le (c := 0) (fun v => by
    cases v using Fin.addCases with
    | left _ => simp only [Fin.addCases_left]; split_ifs <;> simp
    | right _ => simp) φ).trans (by simp)

private def placePair (u v : BitString n) : BitString (2 * n) :=
  blocksEquiv.symm fun k : Fin 2 => if k = 0 then u else v

private theorem placePair_apply (u v : BitString n) (k : Fin 2) (j : Fin n) :
    placePair u v (finProdFinEquiv (k, j)) = if k = 0 then u j else v j := by
  have h := congrFun (congrFun (block_blocksEquiv_symm fun k : Fin 2 => if k = 0 then u else v) k) j
  rw [show block (blocksEquiv.symm fun k : Fin 2 => if k = 0 then u else v) k j =
      placePair u v (finProdFinEquiv (k, j)) from block_apply ..] at h
  fin_cases k <;> exact h

private theorem eval_twoBlockFormula (φ : Formula signature (m * n + 2 ^ m))
    (c₀ c₁ : BitString m) (x₀ x₁ u v : BitString n) :
    (twoBlockFormula φ c₀ c₁ x₀ x₁).eval interpretation (placePair u v) =
      φ.eval interpretation (auxInput (pairSliceEmbed c₀ c₁ x₀ x₁ u v) fun c =>
        decide (c = c₁)) := by
  rw [twoBlockFormula, eval_bind]
  refine congrArg _ (funext <| Fin.addCases (fun a => ?_) (fun c => by simp [auxInput]))
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  change _ = auxInput _ _ (matrixVar i j)
  rw [auxInput_matrixVar]
  simp only [Fin.addCases_left, Equiv.symm_apply_apply, pairSliceEmbed]
  split_ifs <;> simp [placePair_apply]

private noncomputable def specializePair (F : Formula signature (2 * n)) (side : Fin 2)
    (w : BitString n) : Formula signature n :=
  F.bind fun p => if (finProdFinEquiv.symm p).fst = side then
    .input (finProdFinEquiv.symm p).snd else .const (w (finProdFinEquiv.symm p).snd)

private theorem eval_specializePair (F : Formula signature (2 * n)) (side : Fin 2)
    (w x : BitString n) :
    (specializePair F side w).eval interpretation x =
      F.eval interpretation (if side = 0 then placePair x w else placePair w x) := by
  rw [specializePair, eval_bind]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  fin_cases side <;> fin_cases k <;> simp [placePair_apply]

private theorem depthWith_specializePair_le (F : Formula signature (2 * n)) (side : Fin 2)
    (w : BitString n) :
    (specializePair F side w).depthWith binaryCost ≤ F.depthWith binaryCost :=
  (depthWith_bind_le (c := 0) (fun p => by split_ifs <;> simp) F).trans (by simp)

/-- **Incomparable codeword slice (`O(log n)` loss).** If `c₀ ≠ c₁` and `X` contains both
complete label fibers `gᵐ = c₀` and `gᵐ = c₁`, then `D(g) ≤ CC(R_g(X)) + ⌈log₂ n⌉`. -/
theorem formulaDepth_le_ecomplexity_incomparable_slice {g : BitString n → Bool}
    {X : Set (Fin m → BitString n)} {c₀ c₁ : BitString m} (hne : c₀ ≠ c₁)
    (hsub : {Z | rowValues g Z = c₀ ∨ rowValues g Z = c₁} ⊆ X) :
    (formulaDepth g : ℕ∞) ≤ Protocol.ecomplexity (composeKW g) X X + Nat.clog 2 n := by
  by_cases h01 : (∃ x₀, g x₀ = false) ∧ ∃ x₁, g x₁ = true
  · rcases h01 with ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩
    refine le_trans (by exact_mod_cast (by omega : formulaDepth g ≤
        (formulaDepth g - Nat.clog 2 n) + Nat.clog 2 n) :
        (formulaDepth g : ℕ∞) ≤ ((formulaDepth g - Nat.clog 2 n : ℕ) : ℕ∞) + Nat.clog 2 n)
      (add_le_add (Protocol.le_ecomplexity_iff.2 fun p hp => ?_) le_rfl)
    obtain ⟨φ, hφd, -, hφ⟩ := exists_auxFormula hp
    let F := twoBlockFormula φ c₀ c₁ x₀ x₁
    let F₀ : Finset (BitString n) := Finset.univ.filter fun x => g x = false
    have hF0_card : F₀.card + 1 ≤ 2 ^ n := by
      simpa [BitString] using Finset.card_lt_card (Finset.ssubset_univ_iff (s := F₀).2
        fun h => absurd (h ▸ Finset.mem_univ x₁) (by simp [F₀, hx₁]))
    have hF01 (u v : BitString n) (b : Bool) (hu : g u = b) (hv : g v = !b) :
        F.eval interpretation (placePair u v) = b := by
      have hmem : pairSliceEmbed c₀ c₁ x₀ x₁ u v ∈ X := hsub (by
        simp only [Set.mem_ofPred_eq, rowValues_pairSliceEmbed hx₀ hx₁ b hu hv]
        cases b <;> simp)
      rw [eval_twoBlockFormula, hφ _ hmem, rowValues_pairSliceEmbed hx₀ hx₁ b hu hv]
      cases b <;> simp [hne]
    let M : BitString n → BitString n → Bool := fun u v => F.eval interpretation (placePair u v)
    obtain ⟨b, ws, hws, hlen, hcov⟩ : ∃ (b : Bool) (ws : List (BitString n)),
        (∀ w ∈ ws, w ∈ F₀) ∧ ws.length ≤ Nat.clog 2 (F₀.card + 1) ∧
          ∀ y ∈ F₀, ∃ w ∈ ws, (if b then !(M y w) else M w y) = true :=
      (exists_cover_zero_or_one M F₀ F₀).elim
        (fun ⟨ws, hws, hlen, hcov⟩ => ⟨true, ws, hws, hlen, fun y hy =>
          let ⟨w, hw, hMw⟩ := hcov y hy; ⟨w, hw, by simp [hMw]⟩⟩)
        (fun ⟨ws, hws, hlen, hcov⟩ => ⟨false, ws, hws, hlen, fun y hy =>
          let ⟨w, hw, hMw⟩ := hcov y hy; ⟨w, hw, by simp [hMw]⟩⟩)
    let item : BitString n → Formula signature n := fun w =>
      if b then (specializePair F 0 w).not else specializePair F 1 w
    let G : Formula signature n := (Formula.orList (ws.map item)).not
    have hGc : G.Computes interpretation g := fun y => by
      have hitem (w : BitString n) :
          (item w).eval interpretation y = if b then !(M y w) else M w y := by
        cases b <;> simp [item, M, eval_specializePair]
      simp only [G, eval_not, eval_orList, List.any_map]
      cases hy : g y
      · obtain ⟨w, hw, hMw⟩ := hcov y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
        exact congrArg Bool.not (List.any_eq_true.2 ⟨w, hw, by simp [hitem, hMw]⟩)
      · exact congrArg Bool.not (List.any_eq_false.2 fun w hw => by
          have hwg := (Finset.mem_filter.1 (hws w hw)).2
          cases b <;> simp [hitem, M, hF01 w y false hwg hy, hF01 y w true hy hwg])
    have hGd : G.depthWith binaryCost ≤ F.depthWith binaryCost + Nat.clog 2 n := by
      simp only [G, depthWith_not, binaryCost_not, add_zero]
      refine (depthWith_binaryCost_orList_le (d := F.depthWith binaryCost) fun H hH => by
        rcases List.mem_map.1 hH with ⟨w, -, rfl⟩
        cases b <;> simp [item, depthWith_specializePair_le]).trans ?_
      rw [List.length_map]
      exact Nat.add_le_add_left
        (Nat.clog_mono_right 2 (hlen.trans (Nat.clog_le_of_le_pow hF0_card))) _
    exact_mod_cast Nat.sub_le_of_le_add ((formulaDepth_le hGc).trans
      (hGd.trans (Nat.add_le_add_right ((depthWith_twoBlockFormula_le ..).trans hφd) _)))
  · have hb : ∀ x, g x = !decide (∃ y, g y = false) := fun x => by
      by_cases h : ∃ y, g y = false <;> cases hx : g x <;> grind
    rw [Nat.eq_zero_of_le_zero ((formulaDepth_le (F := .const (!decide (∃ y, g y = false)))
      fun x => by simp [hb x]).trans (by simp))]
    simp

/-! ### 3. Pointwise row-fiber bound and single-row conditioning -/

/-- A nonempty core `S ⊆ {0, 1}ⁿ` is `(t, α)`-hard for `g` when every De Morgan formula of
`binaryCost` depth at most `t` agrees with `g` on at most `(1/2 + α) |S|` points of `S`. -/
@[expose] def HardSet (g : BitString n → Bool) (S : Finset (BitString n))
    (t : ℕ) (α : ℝ) : Prop :=
  S.Nonempty ∧ ∀ h : Formula signature n, h.depthWith binaryCost ≤ t →
    ((S.filter fun x => h.eval interpretation x = g x).card : ℝ) ≤ (1 / 2 + α) * S.card

private theorem HardSet.nonneg {g : BitString n → Bool} {S : Finset (BitString n)}
    {t : ℕ} {α : ℝ} (hhard : HardSet g S t α) : 0 ≤ α := by
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  have h0 := hhard.2 (.const false) (by simp)
  have h1 := hhard.2 (.const true) (by simp)
  rw [show (S.filter fun x => (Formula.const true).eval interpretation x = g x) =
      S.filter fun x => ¬((Formula.const false).eval interpretation x = g x) from
    Finset.filter_congr fun x _ => by cases g x <;> simp] at h1
  have hsum : ((S.filter fun x => (Formula.const false).eval interpretation x = g x).card : ℝ) +
      ((S.filter fun x => ¬((Formula.const false).eval interpretation x = g x)).card : ℝ) =
      S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S)
      (p := fun x => (Formula.const false).eval interpretation x = g x)
  rw [add_mul] at h0 h1
  exact nonneg_of_mul_nonneg_left (by linarith) hSpos

/-- **Pointwise row-fiber bound.** Under `(d, α)`-hardness on `S`, if `R_g(X)` has a protocol of
depth at most `d`, then every single-row fiber `{x ∈ S | Z[i ← x] ∈ X}` has size at most
`(1/2 + α) |S|`. -/
theorem card_rowFiber_le_of_hard {g : BitString n → Bool} {S : Finset (BitString n)}
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)] {d : ℕ} {α : ℝ}
    (hhard : HardSet g S d α)
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ d)
    (Z : Fin m → BitString n) (i : Fin m) :
    ((S.filter fun x => Function.update Z i x ∈ X).card : ℝ) ≤ (1 / 2 + α) * S.card := by
  classical
  obtain ⟨φ, hφd, -, hφ⟩ := exists_auxFormula hp
  let h := specializeRow φ Z i fun c => c i
  have hsub : (S.filter fun x => Function.update Z i x ∈ X) ⊆
      S.filter fun x => h.eval interpretation x = g x := fun x hx =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, by
      simp [h, eval_specializeRow, hφ _ (Finset.mem_filter.1 hx).2, rowValues]⟩
  exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
    (hhard.2 h ((depthWith_specializeRow_le ..).trans (hφd.trans hpd)))

private theorem card_filter_g_bounds {g : BitString n → Bool} {S : Finset (BitString n)}
    {t : ℕ} {α : ℝ} (hhard : HardSet g S t α) {A : Formula signature n}
    (hAd : A.depthWith binaryCost ≤ t) (b : Bool) :
    ((S.filter fun x => A.eval interpretation x = true).card : ℝ) / 2 - α * S.card ≤
      (((S.filter fun x => A.eval interpretation x = true).filter fun x => g x = b).card : ℝ) ∧
    (((S.filter fun x => A.eval interpretation x = true).filter fun x => g x = b).card : ℝ) ≤
      ((S.filter fun x => A.eval interpretation x = true).card : ℝ) / 2 + α * S.card := by
  let SA := S.filter fun x => A.eval interpretation x = true
  let SC := S.filter fun x => ¬(A.eval interpretation x = true)
  have hsplit_g (U : Finset (BitString n)) (b' : Bool) :
      ((U.filter fun x => g x = b').card : ℝ) + ((U.filter fun x => g x = !b').card : ℝ) =
      U.card := by
    rw [show (U.filter fun x => g x = !b') = U.filter fun x => ¬(g x = b') from
      Finset.filter_congr fun x _ => by cases g x <;> cases b' <;> decide]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) (p := fun x => g x = b')
  have hsplit_S : (SA.card : ℝ) + SC.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (s := S) (p := fun x => A.eval interpretation x = true)
  have h_upper (b' : Bool) :
      ((SA.filter fun x => g x = b').card : ℝ) ≤ (SA.card : ℝ) / 2 + α * S.card := by
    have hsplit (H : Formula signature n) (hH : H.depthWith binaryCost ≤ t) :
        ((SA.filter fun x => H.eval interpretation x = g x).card : ℝ) +
          ((SC.filter fun x => H.eval interpretation x = g x).card : ℝ) ≤ (1 / 2 + α) * S.card := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := S.filter fun x => H.eval interpretation x = g x)
        (p := fun x => A.eval interpretation x = true)
      rw [Finset.filter_comm (p := fun x => H.eval interpretation x = g x),
          Finset.filter_comm (p := fun x => H.eval interpretation x = g x)] at hc
      exact (Nat.cast_le (α := ℝ).2 hc.le).trans_eq' (Nat.cast_add ..) |>.trans (hhard.2 H hH)
    let F : Formula signature n := if b' then A else A.not
    have h1 := hsplit F (by cases b' <;> simp [F, hAd])
    have h2 := hsplit (.const b') (by simp)
    rw [Finset.filter_congr (s := SA) (q := fun x => g x = b') fun x hx => by
          cases b' <;> cases g x <;> simp [F, (Finset.mem_filter.1 hx).2],
        Finset.filter_congr (s := SC) (q := fun x => g x = !b') fun x hx => by
          cases b' <;> cases g x <;> simp [F, Bool.eq_false_iff.2 (Finset.mem_filter.1 hx).2]] at h1
    simp only [eval_const, eq_comm (a := b')] at h2
    linarith [hsplit_g SC b', hsplit_S]
  exact ⟨by linarith [hsplit_g SA b, h_upper (!b)], h_upper b⟩

private theorem abs_cond_sub_le {g : BitString n → Bool} {S : Finset (BitString n)}
    {d : ℕ} (hm : 1 ≤ m) {α : ℝ} (hhard : HardSet g S (d + 1) α)
    {B H : Formula signature n} (hBd : B.depthWith binaryCost ≤ d)
    (hHd : H.depthWith binaryCost ≤ d)
    (hβ_pos : 0 < ((S.filter fun x => B.eval interpretation x = true).card : ℝ) / S.card)
    (hβ_lb : 32 * m * α ≤ ((S.filter fun x => B.eval interpretation x = true).card : ℝ) / S.card)
    (b₀ b₁ : Bool) :
    let SB := S.filter fun x => B.eval interpretation x = true
    (((SB.filter fun x => g x = b₀).filter fun x => H.eval interpretation x = true).card : ℝ) /
        ((SB.filter fun x => g x = b₀).card : ℝ) -
      (((SB.filter fun x => g x = b₁).filter fun x => H.eval interpretation x = true).card : ℝ) /
        ((SB.filter fun x => g x = b₁).card : ℝ) ≤ 2 / (16 * m - 1 : ℝ) := by
  intro SB
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  have hα_nonneg : 0 ≤ α := hhard.nonneg
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set β : ℝ := (SB.card : ℝ) / S.card
  have hBpos : (0 : ℝ) < SB.card := (div_pos_iff_of_pos_right hSpos).1 hβ_pos
  set SE := SB.filter fun x => H.eval interpretation x = true
  set SBE := SB.filter fun x => ¬(H.eval interpretation x = true)
  set p : ℝ := (SE.card : ℝ) / SB.card
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hBpos).2 (Nat.cast_le.2 (Finset.card_filter_le _ _))
  have hsplitE : (SE.card : ℝ) + SBE.card = SB.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (s := SB) (p := fun x => H.eval interpretation x = true)
  have hpSE : p * SB.card = SE.card := div_mul_cancel₀ _ hBpos.ne'
  have hpt (b : Bool) :
      |((SE.filter fun x => g x = b).card : ℝ) / ((SB.filter fun x => g x = b).card : ℝ) - p| ≤
        α / (β / 2 - α) := by
    have hE_b := card_filter_g_bounds hhard (A := B.and H)
      (by simp only [depthWith_and, binaryCost_and]; omega) b
    have hBE_b := card_filter_g_bounds hhard (A := B.and H.not)
      (by simp only [depthWith_and, depthWith_not, binaryCost_and, binaryCost_not, add_zero]
          omega) b
    rw [show (S.filter fun x => (B.and H).eval interpretation x = true) = SE by
      ext x; simp [SE, SB, and_assoc]] at hE_b
    rw [show (S.filter fun x => (B.and H.not).eval interpretation x = true) = SBE by
      ext x; simp [SBE, SB, and_assoc]] at hBE_b
    have hsplitEg :
        ((SE.filter fun x => g x = b).card : ℝ) + ((SBE.filter fun x => g x = b).card : ℝ) =
        ((SB.filter fun x => g x = b).card : ℝ) := by
      have hc := Finset.card_filter_add_card_filter_not (s := SB.filter fun x => g x = b)
        (p := fun x => H.eval interpretation x = true)
      rw [Finset.filter_comm (p := fun x => g x = b),
        Finset.filter_comm (p := fun x => g x = b)] at hc
      exact_mod_cast hc
    have hBg_lb : (β / 2 - α) * S.card ≤ (SB.filter fun x => g x = b).card := by
      linarith [(card_filter_g_bounds hhard (hBd.trans (Nat.le_succ d)) b).1,
        div_mul_cancel₀ (SB.card : ℝ) hSpos.ne']
    have hden_pos : 0 < (β / 2 - α) * S.card := mul_pos (by nlinarith) hSpos
    have hBg_pos : (0 : ℝ) < (SB.filter fun x => g x = b).card := hden_pos.trans_le hBg_lb
    rw [show ((SE.filter fun x => g x = b).card : ℝ) / (SB.filter fun x => g x = b).card - p =
        (((SE.filter fun x => g x = b).card : ℝ) - p * (SB.filter fun x => g x = b).card) /
          (SB.filter fun x => g x = b).card by field_simp, abs_div, abs_of_pos hBg_pos]
    exact (div_le_div₀ (by positivity)
      (abs_le.2 ⟨by nlinarith only [hp0, hp1, hpSE, hsplitE, hsplitEg, hE_b.1, hBE_b.2],
        by nlinarith only [hp0, hp1, hpSE, hsplitE, hsplitEg, hE_b.2, hBE_b.1]⟩)
      hden_pos hBg_lb).trans_eq (mul_div_mul_right _ _ hSpos.ne')
  rw [Finset.filter_comm (s := SB) (p := fun x => g x = b₀)
        (q := fun x => H.eval interpretation x = true),
      Finset.filter_comm (s := SB) (p := fun x => g x = b₁)
        (q := fun x => H.eval interpretation x = true)]
  have hbound : 2 * α / (β / 2 - α) ≤ 2 / (16 * m - 1 : ℝ) :=
    (div_le_div_iff₀ (by nlinarith) (by linarith)).2 (by nlinarith only [hβ_lb, hα_nonneg, hm1])
  linarith [(abs_le.1 (hpt b₀)).2, (abs_le.1 (hpt b₁)).1,
    show 2 * α / (β / 2 - α) = α / (β / 2 - α) + α / (β / 2 - α) by ring]

/-! ### 4. Axis-aligned cells and hybrid uniqueness -/

/-- Axis-aligned `(B, gᵐ = c)` cell in `S^m`. -/
@[expose] def boxSet (S : Finset (BitString n)) (B : Fin m → Formula signature n)
    (g : BitString n → Bool) (c : BitString m) : Finset (Fin m → BitString n) :=
  Fintype.piFinset fun i => (S.filter fun x => (B i).eval interpretation x = true).filter fun x =>
    g x = c i

private theorem prob_boxSet_eq_avg_row (S : Finset (BitString n))
    (B : Fin m → Formula signature n) (g : BitString n → Bool) (c : BitString m) (i : Fin m)
    (P : (Fin m → BitString n) → Bool) :
    let RowPart := (S.filter fun x => (B i).eval interpretation x = true).filter fun x =>
      g x = c i
    let BoxRest := Fintype.piFinset fun j : {j : Fin m // j ≠ i} =>
      (S.filter fun x => (B j.val).eval interpretation x = true).filter fun x => g x = c j.val
    (((boxSet S B g c).filter fun Z => P Z = true).card : ℝ) / (boxSet S B g c).card =
      (∑ y ∈ BoxRest, ((RowPart.filter fun x =>
        P ((Equiv.piSplitAt i fun _ : Fin m => BitString n).symm (x, y)) = true).card : ℝ) /
        RowPart.card) / BoxRest.card := by
  intro RowPart BoxRest
  let e := Equiv.piSplitAt i fun _ : Fin m => BitString n
  have hmap : boxSet S B g c = (RowPart ×ˢ BoxRest).map e.symm.toEmbedding := by
    ext Z
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_product, Fintype.mem_piFinset,
      boxSet, BoxRest]
    refine ⟨fun hZ => ⟨e Z, ⟨hZ i, fun j => hZ j.val⟩, e.symm_apply_apply Z⟩,
      fun ⟨⟨x, y⟩, ⟨hx, hy⟩, hZ⟩ j => ?_⟩
    rw [← hZ, Equiv.piSplitAt_symm_apply]
    split_ifs with hj
    · subst hj
      exact hx
    · exact hy ⟨j, hj⟩
  rw [hmap, Finset.filter_map, Finset.card_map, Finset.card_map, Finset.card_product,
    Finset.card_filter, Finset.sum_product_right]
  simp_rw [← Finset.card_filter, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul,
    mul_inv_rev, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm (BoxRest.card : ℝ)⁻¹]; rfl

private theorem hybrid_boxSet_uniqueness {g : BitString n → Bool} {S : Finset (BitString n)}
    {d : ℕ} (hm : 1 ≤ m) {α : ℝ} (hhard : HardSet g S (d + 1) α)
    {B : Fin m → Formula signature n} (hBd : ∀ i, (B i).depthWith binaryCost ≤ d)
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)]
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ d)
    {c₀ c₁ : BitString m} (hc₀_ne : (boxSet S B g c₀).Nonempty)
    (hc₀_heavy : (3 / 5 : ℝ) * (boxSet S B g c₀).card ≤ ((boxSet S B g c₀).filter fun Z =>
      Z ∈ X).card)
    (hc₁_heavy : (3 / 5 : ℝ) * (boxSet S B g c₁).card ≤ ((boxSet S B g c₁).filter fun Z =>
      Z ∈ X).card)
    (hsmall : ∀ i : Fin m,
      ((S.filter fun x => (B i).eval interpretation x = true).card : ℝ) / S.card < 32 * m * α →
        c₀ i = c₁ i) :
    c₀ = c₁ := by
  by_contra hne
  obtain ⟨φ, hφd, -, hφ⟩ := exists_auxFormula hp
  obtain ⟨Z₀, hZ₀⟩ := hc₀_ne
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hα0 : 0 ≤ α := hhard.nonneg
  let q : BitString m → Bool := fun c => decide (c = c₀)
  let ψ : (Fin m → BitString n) → Bool := fun Z => φ.eval interpretation (auxInput Z q)
  let hyb : ℕ → BitString m := fun r i => if (i : ℕ) < r then c₁ i else c₀ i
  have hhyb0 : hyb 0 = c₀ := funext fun i => by simp [hyb]
  have hhybm : hyb m = c₁ := funext fun i => by simp [hyb, i.isLt]
  let RowSet (i : Fin m) := S.filter fun x => (B i).eval interpretation x = true
  let RowPart (i : Fin m) (b : Bool) := (RowSet i).filter fun x => g x = b
  have hrow_pos (i : Fin m) : 0 < ((RowSet i).card : ℝ) / S.card := div_pos (Nat.cast_pos.2
    (Finset.card_pos.2 ⟨Z₀ i, (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hZ₀ i)).1⟩)) hSpos
  have hrow_ne (r : ℕ) (i : Fin m) : (RowPart i (hyb r i)).Nonempty := by
    by_cases hci : c₀ i = c₁ i
    · exact ⟨Z₀ i, (by simp [hyb, hci] : hyb r i = c₀ i) ▸ Fintype.mem_piFinset.1 hZ₀ i⟩
    · have hβ : 32 * m * α ≤ ((RowSet i).card : ℝ) / S.card := not_lt.1 fun h => hci (hsmall i h)
      exact Finset.card_pos.1 ((Nat.cast_pos (α := ℝ)).1 (by
        linarith [(card_filter_g_bounds hhard ((hBd i).trans (Nat.le_succ d)) (hyb r i)).1,
          (lt_div_iff₀ hSpos).1
            (by nlinarith [hrow_pos i] : 2 * α < ((RowSet i).card : ℝ) / S.card)]))
  have hbox_pos (r : ℕ) : (0 : ℝ) < (boxSet S B g (hyb r)).card := by
    rw [boxSet, Fintype.card_piFinset]
    exact Nat.cast_pos.2 (Finset.prod_pos fun i _ => (hrow_ne r i).card_pos)
  let prob (r : ℕ) : ℝ :=
    (((boxSet S B g (hyb r)).filter fun Z => ψ Z = true).card : ℝ) / (boxSet S B g (hyb r)).card
  have hrv {c : BitString m} {Z : Fin m → BitString n} (hZ : Z ∈ boxSet S B g c) :
      rowValues g Z = c := funext fun i => (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hZ i)).2
  have hprob0 : (3 / 5 : ℝ) ≤ prob 0 := by
    dsimp only [prob]
    rw [hhyb0, le_div_iff₀ (hhyb0 ▸ hbox_pos 0)]
    exact hc₀_heavy.trans (Nat.cast_le.2 (Finset.card_le_card fun Z hZ => Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 hZ).1,
        by simp [ψ, hφ Z (Finset.mem_filter.1 hZ).2, q, hrv (Finset.mem_filter.1 hZ).1]⟩))
  have hprobm : prob m ≤ 2 / 5 := by
    have hsub : ((boxSet S B g c₁).filter fun Z => Z ∈ X).card ≤
        ((boxSet S B g c₁).filter fun Z => ¬(ψ Z = true)).card := Finset.card_le_card fun Z hZ =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hZ).1, by
        simp [ψ, hφ Z (Finset.mem_filter.1 hZ).2, q, Ne.symm hne, hrv (Finset.mem_filter.1 hZ).1]⟩
    have hsplit : (((boxSet S B g c₁).filter fun Z => ψ Z = true).card : ℝ) +
        ((boxSet S B g c₁).filter fun Z => ¬(ψ Z = true)).card = (boxSet S B g c₁).card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not
        (s := boxSet S B g c₁) (p := fun Z => ψ Z = true)
    dsimp only [prob]
    rw [hhybm, div_le_iff₀ (hhybm ▸ hbox_pos m)]
    linarith [hc₁_heavy, hsplit, (Nat.cast_le (α := ℝ).2 hsub)]
  have hstep (r : ℕ) (hr : r < m) : prob r - prob (r + 1) ≤ 2 / (16 * m - 1 : ℝ) := by
    let i : Fin m := ⟨r, hr⟩
    by_cases hci : c₀ i = c₁ i
    · dsimp only [prob]
      rw [show hyb r = hyb (r + 1) from funext fun j => by
          by_cases hj : (j : ℕ) = r
          · exact (Fin.ext hj : j = i) ▸ by simp [hyb, i, hci]
          · simp only [hyb, show (j : ℕ) < r ↔ (j : ℕ) < r + 1 by omega], sub_self]
      exact div_nonneg (by norm_num) (by linarith)
    · have hβ : 32 * m * α ≤ ((RowSet i).card : ℝ) / S.card := not_lt.1 fun h => hci (hsmall i h)
      let e := Equiv.piSplitAt i fun _ : Fin m => BitString n
      dsimp only [prob]
      rw [prob_boxSet_eq_avg_row S B g (hyb r) i ψ, prob_boxSet_eq_avg_row S B g (hyb (r + 1)) i ψ,
        show hyb r i = c₀ i by simp [hyb, i], show hyb (r + 1) i = c₁ i by simp [hyb, i],
        show (Fintype.piFinset fun j : {j : Fin m // j ≠ i} => RowPart j.val (hyb (r + 1) j.val)) =
            Fintype.piFinset fun j : {j : Fin m // j ≠ i} => RowPart j.val (hyb r j.val) from
          congrArg Fintype.piFinset (funext fun j => by
            have : (j.val : ℕ) ≠ r := fun h => j.property (Fin.ext h)
            simp only [hyb, show (j.val : ℕ) < r + 1 ↔ (j.val : ℕ) < r by omega]),
        ← sub_div, div_le_iff₀ (by
          rw [Fintype.card_piFinset, Nat.cast_prod]
          exact Finset.prod_pos fun j _ => Nat.cast_pos.2 (hrow_ne r j.val).card_pos),
        ← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum fun y _ => ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
      let Z' := e.symm (hhard.1.choose, y)
      have hHy_eval (x : BitString n) :
          (specializeRow φ Z' i q).eval interpretation x = ψ (e.symm (x, y)) := by
        rw [eval_specializeRow]
        exact congrArg _ (congrArg (auxInput · q) (funext fun j => by
          by_cases hj : j = i <;> simp [Z', e, hj, Equiv.piSplitAt_symm_apply]))
      simpa only [hHy_eval] using abs_cond_sub_le hm hhard (hBd i)
        ((depthWith_specializeRow_le φ Z' i q).trans (hφd.trans hpd)) (hrow_pos i) hβ (c₀ i) (c₁ i)
  have htele : prob 0 - prob m ≤ 2 / 15 := by
    rw [← Finset.sum_range_sub' prob m]
    exact ((Finset.sum_le_sum fun r hr => hstep r (Finset.mem_range.1 hr)).trans_eq (by simp)).trans
      ((mul_div_assoc' (m : ℝ) 2 (16 * (m : ℝ) - 1)).trans_le
        ((div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)))
  linarith

private theorem leaf_highCells_mass_le {g : BitString n → Bool} {S : Finset (BitString n)}
    {d : ℕ} (hm : 1 ≤ m) {α : ℝ} (hhard : HardSet g S (d + 1) α)
    (B : Fin m → Formula signature n) (hBd : ∀ i, (B i).depthWith binaryCost ≤ d)
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)]
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ d) :
    let heavy : Finset (BitString m) := Finset.univ.filter fun c =>
      (boxSet S B g c).Nonempty ∧
      (3 / 5 : ℝ) * (boxSet S B g c).card ≤ ((boxSet S B g c).filter fun Z => Z ∈ X).card
    ∑ c ∈ heavy, ((boxSet S B g c).card : ℝ) / (S.card : ℝ) ^ m ≤
      ∏ i : Fin m, (((S.filter fun x => (B i).eval interpretation x = true).card : ℝ) / S.card / 2 +
        16 * m * α) := by
  classical
  intro heavy
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hhard.1.card_pos
  have hα_nonneg : 0 ≤ α := hhard.nonneg
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let RowSet (i : Fin m) := S.filter fun x => (B i).eval interpretation x = true
  let β (i : Fin m) : ℝ := (RowSet i).card / S.card
  let W (i : Fin m) (b : Bool) : ℝ := ((RowSet i).filter fun x => g x = b).card / S.card
  have hsplit_row_sum (i : Fin m) : W i true + W i false = β i := by
    dsimp only [W, β]
    rw [← add_div, show ((RowSet i).filter fun x => g x = false) =
        (RowSet i).filter fun x => ¬(g x = true) from
      Finset.filter_congr fun x _ => by cases g x <;> decide, ← Nat.cast_add,
      Finset.card_filter_add_card_filter_not]
  let Ismall : Finset (Fin m) := Finset.univ.filter fun i => β i < 32 * m * α
  have hlarge_le (i : Fin m) (b : Bool) : W i b ≤ β i / 2 + 16 * m * α := by
    have hdiv := div_le_div_of_nonneg_right
      (card_filter_g_bounds hhard ((hBd i).trans (Nat.le_succ d)) b).2 hSpos.le
    rw [add_div, div_right_comm, mul_div_cancel_right₀ _ hSpos.ne'] at hdiv
    dsimp only [W, β]
    nlinarith only [hdiv, hm1, hα_nonneg]
  let restrictSmall (c : BitString m) : {i : Fin m // i ∈ Ismall} → Bool := fun i => c i.val
  have hinj : Set.InjOn restrictSmall (heavy : Set (BitString m)) := fun c₀ hc₀ c₁ hc₁ hEq =>
    hybrid_boxSet_uniqueness hm hhard hBd hp hpd
      (Finset.mem_filter.1 hc₀).2.1 (Finset.mem_filter.1 hc₀).2.2 (Finset.mem_filter.1 hc₁).2.2
      fun i hi => congrFun hEq ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hsum_small_le : ∑ c ∈ heavy, ∏ i ∈ Ismall, W i (c i) ≤ ∏ i ∈ Ismall, β i :=
    calc ∑ c ∈ heavy, ∏ i ∈ Ismall, W i (c i)
        = ∑ f ∈ heavy.image restrictSmall, ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (f i) := by
          rw [Finset.sum_image fun _ h0 _ h1 h => hinj h0 h1 h]
          exact Finset.sum_congr rfl fun c _ => Finset.prod_subtype Ismall (fun _ => Iff.rfl) _
      _ ≤ ∑ f : {i : Fin m // i ∈ Ismall} → Bool, ∏ i : {i : Fin m // i ∈ Ismall}, W i.val (f i) :=
          Finset.sum_le_univ_sum_of_nonneg fun f => Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ i ∈ Ismall, β i := by
          rw [← Fintype.prod_sum]
          simp_rw [Fintype.sum_bool, hsplit_row_sum]
          exact (Finset.prod_subtype Ismall (fun _ => Iff.rfl) β).symm
  calc ∑ c ∈ heavy, ((boxSet S B g c).card : ℝ) / (S.card : ℝ) ^ m
      ≤ ∑ c ∈ heavy, (∏ i ∈ Ismallᶜ, (β i / 2 + 16 * m * α)) * (∏ i ∈ Ismall, W i (c i)) :=
        Finset.sum_le_sum fun c _ => by
          rw [boxSet, Fintype.card_piFinset, Nat.cast_prod,
            show (S.card : ℝ) ^ m = ∏ _i : Fin m, (S.card : ℝ) by simp, ← Finset.prod_div_distrib,
            ← Finset.prod_compl_mul_prod Ismall (f := fun i => W i (c i))]
          exact mul_le_mul_of_nonneg_right
            (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hlarge_le i (c i))
            (Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ (∏ i ∈ Ismallᶜ, (β i / 2 + 16 * m * α)) * ∏ i ∈ Ismall, (β i / 2 + 16 * m * α) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (hsum_small_le.trans (Finset.prod_le_prod₀ (fun _ _ => by positivity)
            fun i hi => by linarith [(Finset.mem_filter.1 hi).2]))
          (Finset.prod_nonneg fun _ _ => by positivity)
    _ = ∏ i : Fin m, (β i / 2 + 16 * m * α) := Finset.prod_compl_mul_prod Ismall _

/-! ### 5. Adaptive row-query trees and Question 7.3 density / depth bounds -/

/-- Adaptive decision tree making Boolean formula queries to individual rows `row : Fin m`. -/
inductive RowQueryTree (m n : ℕ) : Type
  | leaf
  | branch (row : Fin m) (pred : Formula signature n) (lo hi : RowQueryTree m n)

namespace RowQueryTree

/-- `T.QueriesBounded cap` asserts that along every root-to-leaf path, row `i` is queried at
most `cap i` times. -/
@[expose] def QueriesBounded : RowQueryTree m n → (Fin m → ℕ) → Prop
  | .leaf, _ => True
  | .branch row _ lo hi, cap =>
    1 ≤ cap row ∧ lo.QueriesBounded (Function.update cap row (cap row - 1)) ∧
      hi.QueriesBounded (Function.update cap row (cap row - 1))

/-- Every predicate queried in `T` has `binaryCost` depth at most `d₀`. -/
@[expose] def PredDepthLe : RowQueryTree m n → ℕ → Prop
  | .leaf, _ => True
  | .branch _ pred lo hi, d₀ =>
    pred.depthWith binaryCost ≤ d₀ ∧ lo.PredDepthLe d₀ ∧ hi.PredDepthLe d₀

/-- The list of per-row predicate lists accumulated along each root-to-leaf path of `T`. -/
@[expose] def leafPreds :
    RowQueryTree m n → (Fin m → List (Formula signature n)) →
      List (Fin m → List (Formula signature n))
  | .leaf, acc => [acc]
  | .branch row pred lo hi, acc =>
    lo.leafPreds (Function.update acc row (pred.not :: acc row)) ++
      hi.leafPreds (Function.update acc row (pred :: acc row))

/-- The conjunction formula for row `i` at a leaf predicate assignment `R`. -/
@[expose] def rowFormula (R : Fin m → List (Formula signature n)) (i : Fin m) :
    Formula signature n :=
  Formula.andList (R i)

/-- If `T` queries each row at most `b` times with predicates of depth at most `d₀`, then every
leaf row conjunction has `binaryCost` depth at most `d₀ + ⌈log₂ b⌉`. -/
theorem rowFormula_depth_le_of_predDepthLe (T : RowQueryTree m n) {b d₀ : ℕ}
    (hb : T.QueriesBounded (fun _ => b)) (hd : T.PredDepthLe d₀) :
    ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
      (rowFormula R i).depthWith binaryCost ≤ d₀ + Nat.clog 2 b := by
  have aux (T : RowQueryTree m n) : ∀ (cap : Fin m → ℕ) (acc : Fin m → List (Formula signature n)),
      T.QueriesBounded cap → T.PredDepthLe d₀ →
      (∀ i, (acc i).length + cap i ≤ b) →
      (∀ i, ∀ F ∈ acc i, F.depthWith binaryCost ≤ d₀) →
      ∀ R ∈ T.leafPreds acc, ∀ i, (rowFormula R i).depthWith binaryCost ≤ d₀ + Nat.clog 2 b := by
    induction T with
    | leaf =>
      intro cap acc _ _ hlen hacc R hR i
      rw [List.mem_singleton.1 hR]
      exact (depthWith_binaryCost_andList_le (d := d₀) (hacc i)).trans
        (Nat.add_le_add_left (Nat.clog_mono_right 2 (by have := hlen i; omega)) _)
    | branch row pred lo hi ih0 ih1 =>
      intro cap acc ⟨hcap, hlo, hhi⟩ ⟨hpd, hd0, hd1⟩ hlen hacc R hR i
      have hlen' (s : Bool) (j : Fin m) :
          (Function.update acc row ((if s then pred else pred.not) :: acc row) j).length +
            Function.update cap row (cap row - 1) j ≤ b := by
        have := hlen j
        by_cases hj : j = row
        · subst hj
          simp only [Function.update_self, List.length_cons]
          omega
        · simp only [Function.update_of_ne hj]
          omega
      have hacc' (s : Bool) (j : Fin m) (F : Formula signature n)
          (hF : F ∈ Function.update acc row ((if s then pred else pred.not) :: acc row) j) :
          F.depthWith binaryCost ≤ d₀ := by
        by_cases hj : j = row
        · rcases List.mem_cons.1 (by simpa [hj] using hF) with rfl | hF'
          · cases s <;> simpa using hpd
          · exact hacc row F hF'
        · exact hacc j F (by simpa [Function.update_of_ne hj] using hF)
      rcases List.mem_append.1 hR with hR | hR
      · exact ih0 _ _ hlo hd0 (hlen' false) (hacc' false) R hR i
      · exact ih1 _ _ hhi hd1 (hlen' true) (hacc' true) R hR i
  exact aux T (fun _ => b) (fun _ => []) hb hd (fun _ => by simp) (fun _ _ h => by cases h)

private theorem exists_leaf_of_mem_pi (T : RowQueryTree m n) :
    ∀ (acc : Fin m → List (Formula signature n)) (Z : Fin m → BitString n),
      (∀ i, (rowFormula acc i).eval interpretation (Z i) = true) →
      ∃ R ∈ T.leafPreds acc, ∀ i, (rowFormula R i).eval interpretation (Z i) = true := by
  induction T with
  | leaf => exact fun acc _ hacc => ⟨acc, by simp [leafPreds], hacc⟩
  | branch row pred lo hi ih0 ih1 =>
    intro acc Z hacc
    have hnext (s : Bool) (hp : pred.eval interpretation (Z row) = s) (i : Fin m) :
        (rowFormula (Function.update acc row ((if s then pred else pred.not) :: acc row)) i).eval
          interpretation (Z i) = true := by
      by_cases hi : i = row
      · subst hi
        cases s <;> simpa [rowFormula, eval_andList, hp] using hacc i
      · simpa [rowFormula, Function.update_of_ne hi] using hacc i
    cases hp : pred.eval interpretation (Z row)
    · exact (ih0 _ Z (hnext false hp)).imp fun _ ⟨hR, hRZ⟩ => ⟨List.mem_append_left _ hR, hRZ⟩
    · exact (ih1 _ Z (hnext true hp)).imp fun _ ⟨hR, hRZ⟩ => ⟨List.mem_append_right _ hR, hRZ⟩

private theorem sum_leaves_prod_outside_le (T : RowQueryTree m n) (S : Finset (BitString n))
    (J : Finset (Fin m)) :
    ∀ (cap : Fin m → ℕ) (acc : Fin m → List (Formula signature n)),
      T.QueriesBounded cap →
      ((T.leafPreds acc).map fun R =>
        ∏ i ∈ Jᶜ, ((S.filter fun x =>
          (rowFormula R i).eval interpretation x = true).card : ℝ) / S.card).sum ≤
      (2 : ℝ) ^ (∑ i ∈ J, cap i) *
        ∏ i ∈ Jᶜ, ((S.filter fun x =>
          (rowFormula acc i).eval interpretation x = true).card : ℝ) / S.card := by
  let β (R : Fin m → List (Formula signature n)) (i : Fin m) : ℝ :=
    ((S.filter fun x => (rowFormula R i).eval interpretation x = true).card : ℝ) / S.card
  induction T with
  | leaf =>
    intro cap acc _
    simp only [leafPreds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact le_mul_of_one_le_left
      (Finset.prod_nonneg fun _ _ => by positivity) (one_le_pow₀ (by norm_num))
  | branch row pred lo hi ih0 ih1 =>
    intro cap acc ⟨hcap, hlo, hhi⟩
    simp only [leafPreds, List.map_append, List.sum_append]
    let acc' (s : Bool) := Function.update acc row ((if s then pred else pred.not) :: acc row)
    let cap' := Function.update cap row (cap row - 1)
    have hsum_le := add_le_add (ih0 cap' (acc' false) hlo) (ih1 cap' (acc' true) hhi)
    have hcongr (s : Bool) {T' : Finset (Fin m)} (hne : row ∉ T') :
        ∏ i ∈ T', β (acc' s) i = ∏ i ∈ T', β acc i :=
      Finset.prod_congr rfl fun i hi => by
        simp [β, rowFormula, acc', Function.update_of_ne (show i ≠ row from fun h => hne (h ▸ hi))]
    by_cases hrow : row ∈ J
    · have hsum_cap : ∑ i ∈ J, cap' i + 1 = ∑ i ∈ J, cap i := by
        rw [← Finset.add_sum_erase J cap' hrow, ← Finset.add_sum_erase J cap hrow,
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
        simp only [cap', Function.update_self]
        omega
      have hne : row ∉ Jᶜ := fun h => (Finset.mem_compl.1 h) hrow
      rwa [hcongr false hne, hcongr true hne, ← two_mul, ← mul_assoc, ← pow_succ',
        hsum_cap] at hsum_le
    · have hrow' : row ∈ Jᶜ := Finset.mem_compl.2 hrow
      have hsum_cap : ∑ i ∈ J, cap' i = ∑ i ∈ J, cap i :=
        Finset.sum_congr rfl fun i hi =>
          Function.update_of_ne (fun h => by subst h; exact hrow hi) _ _
      have hsplit_row : β (acc' false) row + β (acc' true) row = β acc row := by
        dsimp only [β]
        rw [← add_div, ← Nat.cast_add, add_comm]
        have hf (s : Bool) :
            S.filter (fun x => (rowFormula (acc' s) row).eval interpretation x = true) =
            (S.filter fun x => (rowFormula acc row).eval interpretation x = true).filter
              fun x => pred.eval interpretation x = s := by
          ext x
          cases hpx : pred.eval interpretation x <;> cases s <;> simp [rowFormula, acc', hpx]
        rw [hf true, hf false,
          show ((S.filter _).filter fun x => pred.eval interpretation x = false) =
            (S.filter _).filter fun x => ¬(pred.eval interpretation x = true) from
          Finset.filter_congr fun x _ => by cases pred.eval interpretation x <;> decide,
          Finset.card_filter_add_card_filter_not]
      have hprod' (s : Bool) :
          ∏ i ∈ Jᶜ, β (acc' s) i = β (acc' s) row * ∏ i ∈ Jᶜ.erase row, β acc i := by
        rw [← Finset.mul_prod_erase Jᶜ (fun i => β (acc' s) i) hrow',
          hcongr s (Finset.notMem_erase row Jᶜ)]
      rwa [hsum_cap, hprod' false, hprod' true, ← mul_add, ← add_mul, hsplit_row,
        Finset.mul_prod_erase Jᶜ (fun i => β acc i) hrow'] at hsum_le

end RowQueryTree

/-- The union of all leaf cells `(R, c)` in which `X` has conditional density at least `3/5`. -/
@[expose] noncomputable def adaptiveHighCells (T : RowQueryTree m n) (g : BitString n → Bool)
    (S : Finset (BitString n)) (X : Set (Fin m → BitString n)) [DecidablePred (· ∈ X)] :
    Finset (Fin m → BitString n) :=
  (T.leafPreds (fun _ => [])).toFinset.biUnion fun R =>
    (Finset.univ.filter fun c : BitString m =>
      (boxSet S (RowQueryTree.rowFormula R) g c).Nonempty ∧
      (3 / 5 : ℝ) * (boxSet S (RowQueryTree.rowFormula R) g c).card ≤
        ((boxSet S (RowQueryTree.rowFormula R) g c).filter fun Z => Z ∈ X).card).biUnion
      fun c => boxSet S (RowQueryTree.rowFormula R) g c

/-- **Adaptive row-summary density bound.** Under `(d + 1, α)`-hardness on `S` and protocol
depth `p.depth ≤ d`, for any adaptive row-query tree `T` making at most `b` queries per row whose
leaf row formulas have `binaryCost` depth at most `d`, the high-density cells (`≥ 3/5`) cover at
most `(1/2 + 16 m α 2^b)^m` of `S^m`. -/
theorem density_highCells_adaptive_le {g : BitString n → Bool} {S : Finset (BitString n)}
    {d b : ℕ} {α : ℝ} (hhard : HardSet g S (d + 1) α)
    (T : RowQueryTree m n) (hb : T.QueriesBounded (fun _ => b))
    (hTd : ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
      (RowQueryTree.rowFormula R i).depthWith binaryCost ≤ d)
    {X : Set (Fin m → BitString n)} [DecidablePred (· ∈ X)]
    {p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Option (Fin m × Fin n))}
    (hp : p.Solves (composeKW g) X X) (hpd : p.depth ≤ d) :
    ((adaptiveHighCells T g S X).card : ℝ) / (S.card : ℝ) ^ m ≤
      (1 / 2 + 16 * m * α * (2 : ℝ) ^ b) ^ m := by
  cases m with
  | zero =>
    simpa using Nat.cast_le (α := ℝ).2
      ((Finset.card_le_univ (adaptiveHighCells T g S X)).trans (by simp))
  | succ m' =>
    have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
    have hα_nonneg : 0 ≤ α := hhard.nonneg
    let L := T.leafPreds (fun _ => [])
    let β (R : Fin (m' + 1) → List (Formula signature n)) (i : Fin (m' + 1)) : ℝ :=
      ((S.filter fun x => (RowQueryTree.rowFormula R i).eval interpretation x = true).card : ℝ) /
        S.card
    let heavy (R : Fin (m' + 1) → List (Formula signature n)) : Finset (BitString (m' + 1)) :=
      Finset.univ.filter fun c =>
        (boxSet S (RowQueryTree.rowFormula R) g c).Nonempty ∧
        (3 / 5 : ℝ) * (boxSet S (RowQueryTree.rowFormula R) g c).card ≤
          ((boxSet S (RowQueryTree.rowFormula R) g c).filter fun Z => Z ∈ X).card
    have hcard_le : ((adaptiveHighCells T g S X).card : ℝ) / (S.card : ℝ) ^ (m' + 1) ≤
        (L.map fun R => ∑ c ∈ heavy R, ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ) /
          (S.card : ℝ) ^ (m' + 1)).sum := by
      have h1 : ((adaptiveHighCells T g S X).card : ℝ) ≤ (L.map fun R =>
          ∑ c ∈ heavy R, ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ)).sum := by
        refine (Nat.cast_le.2 (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))).trans ?_
        rw [Nat.cast_sum, ← L.toFinset_dedup, List.sum_toFinset _ L.nodup_dedup]
        simp_rw [Nat.cast_sum]
        refine (L.dedup_sublist.map (fun R => ∑ c ∈ heavy R,
          ((boxSet S (RowQueryTree.rowFormula R) g c).card : ℝ))).sum_le_sum fun _ hx => ?_
        rcases List.mem_map.1 hx with ⟨_, -, rfl⟩
        positivity
      refine (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq ?_
      rw [div_eq_mul_inv, ← List.sum_map_mul_right]
      exact congrArg List.sum
        (List.map_congr_left fun R _ => by simp [Finset.sum_mul, div_eq_mul_inv])
    let ε₀ : ℝ := 16 * (m' + 1 : ℕ) * α
    have hexp (R : Fin (m' + 1) → List (Formula signature n)) :
        ∏ i : Fin (m' + 1), (β R i / 2 + ε₀) =
          ∑ J ∈ (Finset.univ : Finset (Fin (m' + 1))).powerset,
            ε₀ ^ J.card * (1 / 2) ^ Jᶜ.card * ∏ i ∈ Jᶜ, β R i := by
      simp_rw [add_comm (β R _ / 2) ε₀]
      rw [Finset.prod_add (s := Finset.univ)]
      exact Finset.sum_congr rfl fun J _ => by
        rw [← Finset.compl_eq_univ_sdiff, Finset.prod_const, Finset.prod_div_distrib,
          Finset.prod_const, one_div, inv_pow, div_eq_mul_inv]
        ring
    have hswap (l : List (Fin (m' + 1) → List (Formula signature n)))
        (f : (Fin (m' + 1) → List (Formula signature n)) → Finset (Fin (m' + 1)) → ℝ) :
        (l.map fun R => ∑ J ∈ (Finset.univ : Finset (Fin (m' + 1))).powerset, f R J).sum =
          ∑ J ∈ (Finset.univ : Finset (Fin (m' + 1))).powerset, (l.map fun R => f R J).sum := by
      induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    have hJ (J : Finset (Fin (m' + 1))) :
        (L.map fun R => ∏ i ∈ Jᶜ, β R i).sum ≤ (2 : ℝ) ^ (J.card * b) := by
      have hinit : ∏ i ∈ Jᶜ, β (fun _ => []) i ≤ 1 := Finset.prod_le_one₀ (fun _ _ => by positivity)
        fun _ _ => (div_le_one (Nat.cast_pos.2 hhard.1.card_pos)).2
          (Nat.cast_le.2 (Finset.card_filter_le _ _))
      simpa only [Finset.sum_const, smul_eq_mul] using
        (RowQueryTree.sum_leaves_prod_outside_le T S J (fun _ => b) (fun _ => []) hb).trans
          (mul_le_of_le_one_right (by positivity) hinit)
    calc ((adaptiveHighCells T g S X).card : ℝ) / (S.card : ℝ) ^ (m' + 1)
        ≤ (L.map fun R => ∏ i : Fin (m' + 1), (β R i / 2 + ε₀)).sum :=
          hcard_le.trans (List.sum_le_sum fun R hR =>
            leaf_highCells_mass_le hm hhard (RowQueryTree.rowFormula R) (hTd R hR) hp hpd)
      _ = ∑ J ∈ (Finset.univ : Finset (Fin (m' + 1))).powerset,
            ε₀ ^ J.card * (1 / 2) ^ Jᶜ.card * (L.map fun R => ∏ i ∈ Jᶜ, β R i).sum := by
          simp_rw [hexp, hswap, ← List.sum_map_mul_left]
      _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin (m' + 1))).powerset,
            ε₀ ^ J.card * (1 / 2) ^ Jᶜ.card * (2 : ℝ) ^ (J.card * b) :=
          Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hJ J) (by positivity)
      _ = (1 / 2 + 16 * (m' + 1 : ℕ) * α * (2 : ℝ) ^ b) ^ (m' + 1) := by
          rw [show (1 / 2 + 16 * (m' + 1 : ℕ) * α * (2 : ℝ) ^ b) ^ (m' + 1) =
              ∏ _i : Fin (m' + 1), (ε₀ * (2 : ℝ) ^ b + (1 / 2 : ℝ)) by simp [ε₀, add_comm],
            Finset.prod_add (s := Finset.univ)]
          exact Finset.sum_congr rfl fun J _ => by
            rw [← Finset.compl_eq_univ_sdiff, Finset.prod_const, Finset.prod_const, mul_pow,
              pow_mul]
            ring

/-- **Lower bound for unions of adaptive row-summary cells.** If `X_fin ⊆ S^m` is a union of
`(T, gᵐ)`-cells for an adaptive tree making at most `b` queries per row whose leaf row formulas
have depth at most `d`, `16 m² α 2^b ≤ 1/8`, and `|X_fin| / |S|^m ≥ 2 / 2^m`, then
`CC(R_g(X_fin)) ≥ d + 1`. Unlike open Question 7.3 of [ChukhinKulikovMihajlinSmal2026], this
assumes `X_fin` is a union of adaptive row-summary cells rather than an arbitrary dense subset
of `S^m`. -/
theorem le_ecomplexity_of_adaptive_summary {g : BitString n → Bool} {S : Finset (BitString n)}
    {d b : ℕ} {α : ℝ} (hhard : HardSet g S (d + 1) α)
    (T : RowQueryTree m n) (hb : T.QueriesBounded (fun _ => b))
    (hTd : ∀ R ∈ T.leafPreds (fun _ => []), ∀ i,
      (RowQueryTree.rowFormula R i).depthWith binaryCost ≤ d)
    (hα_small : 16 * (m : ℝ) ^ 2 * α * (2 : ℝ) ^ b ≤ 1 / 8)
    (X_fin : Finset (Fin m → BitString n)) (hXS : ∀ Z ∈ X_fin, ∀ i, Z i ∈ S)
    (hunion : ∀ R ∈ T.leafPreds (fun _ => []), ∀ c : BitString m,
      ((boxSet S (RowQueryTree.rowFormula R) g c).filter fun Z => Z ∈ X_fin).Nonempty →
        boxSet S (RowQueryTree.rowFormula R) g c ⊆ X_fin)
    (hdens : 2 / (2 : ℝ) ^ m ≤ (X_fin.card : ℝ) / (S.card : ℝ) ^ m) :
    ((d + 1 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (composeKW g) (X_fin : Set (Fin m → BitString n))
      (X_fin : Set (Fin m → BitString n)) := by
  have hα_nonneg : 0 ≤ α := hhard.nonneg
  cases m with
  | zero =>
    have h1 : (X_fin.card : ℝ) ≤ 1 :=
      Nat.cast_le_one.2 ((Finset.card_le_univ X_fin).trans (by simp))
    simp only [pow_zero, div_one] at hdens
    linarith
  | succ m' =>
    refine Protocol.le_ecomplexity_iff.2 fun p hp => ?_
    by_contra hlt
    have hpd : p.depth ≤ d := Nat.lt_succ_iff.1 (Nat.cast_lt.1 (not_le.1 hlt))
    have hsub : X_fin ⊆ adaptiveHighCells T g S (X_fin : Set (Fin (m' + 1) → BitString n)) := by
      intro Z hZ
      obtain ⟨R, hR, hRZ⟩ := RowQueryTree.exists_leaf_of_mem_pi T (fun _ => []) Z fun _ => by
        simp [RowQueryTree.rowFormula]
      have hZ_box : Z ∈ boxSet S (RowQueryTree.rowFormula R) g (rowValues g Z) :=
        Fintype.mem_piFinset.2 fun i =>
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hXS Z hZ i, hRZ i⟩, rfl⟩
      have hbox_sub := hunion R hR (rowValues g Z) ⟨Z, Finset.mem_filter.2 ⟨hZ_box, hZ⟩⟩
      refine Finset.mem_biUnion.2 ⟨R, List.mem_toFinset.2 hR, Finset.mem_biUnion.2
        ⟨rowValues g Z, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨Z, hZ_box⟩, ?_⟩, hZ_box⟩⟩
      rw [Finset.filter_true_of_mem fun W hW => Finset.mem_coe.2 (hbox_sub hW)]
      have : (0 : ℝ) ≤ (boxSet S (RowQueryTree.rowFormula R) g (rowValues g Z)).card :=
        Nat.cast_nonneg _
      linarith
    have hbound := (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).2 (Finset.card_le_card hsub))
      (by positivity)).trans (density_highCells_adaptive_le hhard T hb hTd
      (X := (X_fin : Set (Fin (m' + 1) → BitString n))) hp hpd)
    let ε : ℝ := 16 * (m' + 1 : ℕ) * α * (2 : ℝ) ^ b
    have hpow := Cslib.one_add_pow_le_one_add_two_mul (by positivity : 0 ≤ 2 * ε)
      (by dsimp [ε]; nlinarith only [hα_small] : (2 * ε) * (m' + 1 : ℕ) ≤ 1 / 2)
    rw [show 1 / 2 + ε = (1 + 2 * ε) / 2 by ring, div_pow] at hbound
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m' + 1) := by positivity
    have hlt2 : (1 + 2 * ε) ^ (m' + 1) / (2 : ℝ) ^ (m' + 1) < 2 / (2 : ℝ) ^ (m' + 1) :=
      div_lt_div_of_pos_right (by dsimp [ε] at hpow ⊢; nlinarith only [hpow, hα_small]) hpow_pos
    linarith

/-! ### Non-vacuity and concrete regime witnesses -/

/-- Non-vacuity witness for `exists_protocol_of_auxPositive`: a positive auxiliary selector of
depth 2 for `g x = x 0` (`m = 1, n = 1`) converts to a protocol solving `composeKW g` on
`Set.univ × Set.univ` with depth at most 2. -/
private example :
    let g : BitString 1 → Bool := fun x => x 0
    ∃ p : Protocol (Fin 1 → BitString 1) (Fin 1 → BitString 1) (Option (Fin 1 × Fin 1)),
      p.Solves (composeKW g) Set.univ Set.univ ∧ p.depth ≤ 2 := by
  intro g
  let z0 : Formula signature (1 * 1 + 2 ^ 1) := .input (matrixVar (0 : Fin 1) 0)
  let p0 : Formula signature (1 * 1 + 2 ^ 1) := .input (auxVar (n := 1) fun _ => false)
  let p1 : Formula signature (1 * 1 + 2 ^ 1) := .input (auxVar (n := 1) fun _ => true)
  let φ : Formula signature (1 * 1 + 2 ^ 1) :=
    .gate .or ![.gate .and ![.gate .not ![z0], p0], .gate .and ![z0, p1]]
  have hpos : AuxSigned 1 1 φ true := by simp [φ, AuxSigned, z0, p0, p1, matrixVar, auxVar]
  have hφ : ∀ Z ∈ (Set.univ : Set (Fin 1 → BitString 1)), ∀ q : BitString 1 → Bool,
      φ.eval interpretation (auxInput Z q) = q (rowValues g Z) := fun Z _ q => by
    have hrv : rowValues g Z = fun _ => Z 0 0 := funext fun i => by fin_cases i; rfl
    rw [hrv]
    cases hZ : Z 0 0 <;> simp [φ, z0, p0, p1, eval_gate, interpretation, auxInput_matrixVar,
      auxInput_auxVar, hZ]
  obtain ⟨p, hp, hpd⟩ := exists_protocol_of_auxPositive hpos hφ
  have hφd : φ.depthWith binaryCost ≤ 2 := by
    simp [φ, z0, p0, p1, depthWith_gate, binaryCost]
  exact ⟨p, hp, hpd.trans hφd⟩

/-- Non-vacuity witness for both codeword slice reductions on 2-bit parity (`2 ≤ formulaDepth g`):
comparable fibers (`00`, `01`) and incomparable fibers (`01`, `10`) both lower-bound `R_g`. -/
private example :
    let g : BitString 2 → Bool := fun x => xor (x 0) (x 1)
    let c₀ : BitString 2 := fun _ => false
    let c₁ : BitString 2 := fun i => i = 1
    let c₂ : BitString 2 := fun i => i = 0
    2 ≤ Protocol.ecomplexity (composeKW g)
        {Z | rowValues g Z = c₀ ∨ rowValues g Z = c₁}
        {Z | rowValues g Z = c₀ ∨ rowValues g Z = c₁} ∧
      2 ≤ Protocol.ecomplexity (composeKW g)
        {Z | rowValues g Z = c₁ ∨ rowValues g Z = c₂}
        {Z | rowValues g Z = c₁ ∨ rowValues g Z = c₂} + Nat.clog 2 2 := by
  intro g c₀ c₁ c₂
  have hgd : 2 ≤ formulaDepth g := by
    by_contra hlt
    obtain ⟨F, hFc, hFd⟩ := exists_computes_depthWith_eq_formulaDepth g
    obtain ⟨p, hp, hpd⟩ := exists_kwProtocol_of_computes hFc
    have hrun0 (q : KWProtocol (Fin 2)) (hq : q.depth = 0) (x y : BitString 2) :
        ∃ i, ∀ u v, q.run u v = i := by
      cases q with
      | output i => exact ⟨i, fun _ _ => rfl⟩
      | alice _ _ _ | bob _ _ _ => simp at hq
    let b00 : BitString 2 := ![false, false]
    let b01 : BitString 2 := ![false, true]
    let b10 : BitString 2 := ![true, false]
    let b11 : BitString 2 := ![true, true]
    cases p with
    | output i =>
      fin_cases i
      · exact hp b01 (by decide) b00 (by decide) rfl
      · exact hp b01 (by decide) b11 (by decide) rfl
    | alice s p₀ p₁ =>
      have h00 := hp b01 (by decide) b00 (by decide)
      have h11 := hp b01 (by decide) b11 (by decide)
      cases hs : s b01 <;>
        simp only [Protocol.run_alice, hs, Bool.cond_false, Bool.cond_true] at h00 h11
      · obtain ⟨i, hi⟩ := hrun0 p₀ (by simp at hpd ⊢; omega) b01 b00
        rw [hi] at h00 h11
        fin_cases i <;> [exact h00 rfl; exact h11 rfl]
      · obtain ⟨i, hi⟩ := hrun0 p₁ (by simp at hpd ⊢; omega) b01 b00
        rw [hi] at h00 h11
        fin_cases i <;> [exact h00 rfl; exact h11 rfl]
    | bob s p₀ p₁ =>
      have h01 := hp b01 (by decide) b00 (by decide)
      have h10 := hp b10 (by decide) b00 (by decide)
      cases hs : s b00 <;>
        simp only [Protocol.run_bob, hs, Bool.cond_false, Bool.cond_true] at h01 h10
      · obtain ⟨i, hi⟩ := hrun0 p₀ (by simp at hpd ⊢; omega) b01 b00
        rw [hi] at h01 h10
        fin_cases i <;> [exact h01 rfl; exact h10 rfl]
      · obtain ⟨i, hi⟩ := hrun0 p₁ (by simp at hpd ⊢; omega) b01 b00
        rw [hi] at h01 h10
        fin_cases i <;> [exact h01 rfl; exact h10 rfl]
  have h1 := formulaDepth_le_ecomplexity_comparable_slice (m := 2) (g := g)
    (X := {Z : Fin 2 → BitString 2 | rowValues g Z = c₀ ∨ rowValues g Z = c₁})
    (c₀ := c₀) (c₁ := c₁)
    (fun h => by have := congrFun h 1; simp [c₀, c₁] at this)
    (fun i hi => by simp [c₀] at hi) Set.Subset.rfl
  have h2 := formulaDepth_le_ecomplexity_incomparable_slice (m := 2) (g := g)
    (X := {Z : Fin 2 → BitString 2 | rowValues g Z = c₁ ∨ rowValues g Z = c₂})
    (c₀ := c₁) (c₁ := c₂)
    (fun h => by have := congrFun h 0; simp [c₁, c₂] at this) Set.Subset.rfl
  have hgd' : (2 : ℕ∞) ≤ formulaDepth g := by exact_mod_cast hgd
  exact ⟨hgd'.trans h1, hgd'.trans h2⟩

/-- Non-vacuity witness for `density_highCells_adaptive_le` and
`le_ecomplexity_of_adaptive_summary` on 3-bit parity (`S = Finset.univ`, `m = 2`, `b = 1`, `d = 0`,
`α = 1 / 1024`), checking the exact density RHS `(9 / 16)^2 < 1 / 2` and `CC(R_g(X_fin)) ≥ 1`. -/
private example :
    let g : BitString 3 → Bool := fun x => xor (xor (x 0) (x 1)) (x 2)
    let X_fin : Finset (Fin 2 → BitString 3) := Finset.univ.filter fun Z => g (Z 0) = g (Z 1)
    (1 / 2 + 16 * (2 : ℝ) * (1 / 1024 : ℝ) * (2 : ℝ) ^ 1 : ℝ) ^ 2 < 1 / 2 ∧
      (1 : ℕ∞) ≤ Protocol.ecomplexity (composeKW g)
        (X_fin : Set (Fin 2 → BitString 3)) (X_fin : Set (Fin 2 → BitString 3)) := by
  intro g X_fin
  let T : RowQueryTree 2 3 := .branch 0 (.input 0) .leaf .leaf
  have hq : T.QueriesBounded (fun _ => 1) := by simp [T, RowQueryTree.QueriesBounded]
  have hg {R c Y} (hY : Y ∈ boxSet Finset.univ (RowQueryTree.rowFormula R) g c) (i : Fin 2) :
      g (Y i) = c i := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hY i)).2
  have hhard : HardSet g Finset.univ 1 (1 / 1024) := by
    have hvars (F : Formula signature 3) : ∃ S : Finset (Fin 3),
        S.card ≤ 2 ^ F.depthWith binaryCost ∧
          ∀ x y, (∀ i ∈ S, x i = y i) → F.eval interpretation x = F.eval interpretation y := by
      induction F with
      | input i => exact ⟨{i}, by simp, fun _ _ h => h i (by simp)⟩
      | gate op args ih =>
        cases op with
        | const _ => exact ⟨∅, by simp, fun _ _ _ => rfl⟩
        | not =>
          obtain ⟨S, hSc, hSe⟩ := ih 0
          exact ⟨S, by simpa [binaryCost] using hSc, fun x y h => congrArg (!·) (hSe x y h)⟩
        | and | or =>
          obtain ⟨S₀, h0c, h0e⟩ := ih 0
          obtain ⟨S₁, h1c, h1e⟩ := ih 1
          have hle (j : Fin 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
            (Finset.le_sup (f := fun j => (args j).depthWith binaryCost) (Finset.mem_univ j))
          exact ⟨S₀ ∪ S₁, (Finset.card_union_le ..).trans
            ((Nat.add_le_add (h0c.trans (hle 0)) (h1c.trans (hle 1))).trans_eq
              (by simp only [depthWith_gate, binaryCost, pow_succ, mul_two])), fun x y h => by
            simp only [eval_gate, interpretation,
              h0e x y fun i hi => h i (Finset.mem_union_left _ hi),
              h1e x y fun i hi => h i (Finset.mem_union_right _ hi)]⟩
    refine ⟨Finset.univ_nonempty, fun h hd => ?_⟩
    obtain ⟨S, hSc, hSe⟩ := hvars h
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      ((hSc.trans (Nat.pow_le_pow_right (by decide) hd)).trans_lt (by decide) :
        S.card < (Finset.univ : Finset (Fin 3)).card)
    let p (x : BitString 3) : Prop := h.eval interpretation x = g x
    let flip (x : BitString 3) : BitString 3 := Function.update x k (!x k)
    have hinj : Function.Injective flip := Function.Involutive.injective fun z => funext fun i => by
      by_cases hi : i = k <;> simp [flip, hi]
    have hle : (Finset.univ.filter p).card ≤ (Finset.univ.filter fun x => ¬p x).card :=
      Finset.card_le_card_of_injOn flip (fun x hx => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, p] at hx ⊢
        rw [hSe (flip x) x fun i hi =>
          Function.update_of_ne (fun (he : i = k) => hk (he ▸ hi)) (!x k) x, hx]
        fin_cases k <;> simp [flip, g, Function.update]) (fun _ _ _ _ h => hinj h)
    have htot : (Finset.univ.filter p).card + (Finset.univ.filter fun x => ¬p x).card = 8 := by
      simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) p
    exact (by exact_mod_cast (by omega : (Finset.univ.filter p).card ≤ 4) :
      ((Finset.univ.filter p).card : ℝ) ≤ 4).trans
        (by norm_num [Finset.card_univ, Fintype.card_fun])
  refine ⟨by norm_num, ?_⟩
  simpa using le_ecomplexity_of_adaptive_summary (g := g) hhard T hq
    (fun R hR i => (RowQueryTree.rowFormula_depth_le_of_predDepthLe T (b := 1) (d₀ := 0) hq
      (by simp [T, RowQueryTree.PredDepthLe]) R hR i).trans (by decide))
    (by norm_num) X_fin (fun _ _ _ => Finset.mem_univ _)
    (fun R _ c ⟨Z, hZ⟩ W hW => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [hg hW 0, hg hW 1, ← hg (Finset.mem_filter.1 hZ).1 0, ← hg (Finset.mem_filter.1 hZ).1 1,
        (Finset.mem_filter.1 (Finset.mem_filter.1 hZ).2).2]⟩)
    (by norm_num [show X_fin.card = 32 by decide])

end Cslib.Circuits.Boolean
