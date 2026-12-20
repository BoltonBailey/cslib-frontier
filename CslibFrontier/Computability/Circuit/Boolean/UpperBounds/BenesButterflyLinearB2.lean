/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Algorithms.Lean.Yates
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT
public import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Perm.Basic

import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Simps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit `O(n log n)`-Size, `O(log n)`-Depth Universal Beneš and Zeta Butterfly `B₂` Circuits

Canonical multi-output circuit upper bounds over the full binary basis `B₂`
(`Cslib.Circuits.fullSignature 2 Bool`, `Cslib.Circuits.fullInterpretation`), formalizing
data-oblivious programmable permutation routing [Benes1964], [Waksman1968] and canonical
subset-zeta / Möbius / Yates butterfly bridges [Yates1937] in the standard circuit-complexity
setting [Jukna2012], [Savage1998], [Wegener1987]:

1. **Universal data-oblivious programmable Beneš permutation network (`benesNetwork`,
   `benesRoute`, `universalBenesCircuit`):** For every `k : ℕ` (`N = 2 ^ k`) and
   `π : Equiv.Perm (Fin (2 ^ k))`, constructs an explicit computable routing `benesRoute k π` for
   the recursive `(2k - 1)`-layer Beneš 2×2-switch network via orbit-minimum 2-coloring of the
   bipartite routing involutions [Benes1964], [Waksman1968], compiles each 2×2 switch into a
   4-gate, depth-3 `B₂` XOR-mux gadget, and builds the
   **universal data-oblivious programmable permutation circuit** `universalBenesCircuit k` (`2 ^ k`
   data + `benesSwitchCount k` control inputs, exact size
   `4 * benesSwitchCount k ≤ 4 * k * 2 ^ k`, depth `≤ 3 * (2 * k - 1)`).
2. **Canonical subset-zeta / Möbius / Yates bridge for the `B₂` XOR butterfly
   (`SparsePolyShiftFFT.hypercubeEvalB2`):** Connects the deduplicated `k * 2 ^ (k - 1)`-gate,
   exact-depth-`k` pure-XOR butterfly `SparsePolyShiftFFT.hypercubeEvalB2` directly to canonical
   `Cslib.BitString.subsetZeta`, `Cslib.BitString.subsetMobius`, and
   `Cslib.Algorithms.Lean.Yates.zeta` [Yates1937] via `Yates.maskSet` and `Yates.maskIndex`, and
   proves the matching fan-in-2 depth lower bound `(hypercubeEvalB2 k).depth = k`.

## Main definitions

* `Cslib.Circuits.Boolean.UpperBounds.benesSwitchCount`,
  `Cslib.Circuits.Boolean.UpperBounds.benesNetwork`,
  `Cslib.Circuits.Boolean.UpperBounds.benesRoute`: switch count, recursive `(2k - 1)`-layer Beneš
  network semantics, and computable bipartite 2-coloring router.
* `Cslib.Circuits.Boolean.UpperBounds.universalBenesCircuit`: universal programmable Beneš `B₂`
  circuit.

## Main results

* `Cslib.Circuits.Boolean.UpperBounds.benesSwitchCount_succ`,
  `Cslib.Circuits.Boolean.UpperBounds.benesSwitchCount_le`,
  `Cslib.Circuits.Boolean.UpperBounds.benesNetwork_benesRoute`: exact switch count, `k * 2 ^ k`
  bound, and rearrangeability of `benesNetwork`.
* `Cslib.Circuits.Boolean.UpperBounds.eval_universalBenesCircuit`,
  `Cslib.Circuits.Boolean.UpperBounds.eval_universalBenesCircuit_benesRoute`,
  `Cslib.Circuits.Boolean.UpperBounds.size_universalBenesCircuit`,
  `Cslib.Circuits.Boolean.UpperBounds.size_universalBenesCircuit_le`,
  `Cslib.Circuits.Boolean.UpperBounds.depth_universalBenesCircuit_le`: semantics, universal
  permutation routing, exact size, `4 * k * 2 ^ k` bound, and `3 * (2 * k - 1)` depth bound of
  `universalBenesCircuit`.
* `Cslib.Circuits.Boolean.UpperBounds.eval_hypercubeEvalB2_eq_subsetZeta`,
  `Cslib.Circuits.Boolean.UpperBounds.eval_hypercubeEvalB2_eq_subsetMobius`,
  `Cslib.Circuits.Boolean.UpperBounds.eval_hypercubeEvalB2_eq_yates_zeta`,
  `Cslib.Circuits.Boolean.UpperBounds.depth_hypercubeEvalB2`: canonical bridges identifying
  `SparsePolyShiftFFT.hypercubeEvalB2` with the `ZMod 2` subset zeta, subset Möbius, and Yates
  transforms in exact size `k * 2 ^ (k - 1)` and exact depth `k`.

## References

* [V. E. Beneš, *Optimal Rearrangeable Multistage Connecting Networks*][Benes1964]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [J. E. Savage, *Models of Computation: Exploring the Power of Computing*][Savage1998]
* [A. Waksman, *A Permutation Network*][Waksman1968]
* [I. Wegener, *The Complexity of Boolean Functions*][Wegener1987]
* [F. Yates, *The Design and Analysis of Factorial Experiments*][Yates1937]
-/

public section

namespace Cslib.Circuits.Boolean.UpperBounds

open Cslib.Circuits
open Cslib.Circuits.Boolean.SparsePolyShiftFFT (hypercubePolyEval hypercubeEvalB2
  eval_hypercubeEvalB2 depth_hypercubeEvalB2_le)

/-! ### Part 1: Internal 4-gate, depth-3 `B₂` 2×2 switch gadget -/

/-- Binary XOR operation in the full binary basis `B₂`. -/
private def xorOpB2 : (fullSignature 2 Bool).Op :=
  .fn fun v => xor (v 0) (v 1)

/-- Binary AND operation in the full binary basis `B₂`. -/
private def andOpB2 : (fullSignature 2 Bool).Op :=
  .fn fun v => v 0 && v 1

/-- Programmable 2×2 switch in `B₂` using 4 gates and depth 3:
given `(a, b, s)`, computes `d = a ⊕ b`, `t = s ∧ d`, and outputs `(a ⊕ t, b ⊕ t)`. -/
private def switch2B2 : Circuit (fullSignature 2 Bool) 3 2 :=
  let p0 : Program (fullSignature 2 Bool) 3 0 := .empty
  let p1 := p0.gate ⟨xorOpB2, ![.input 0, .input 1]⟩
  let p2 := p1.gate ⟨andOpB2, ![.input 2, .gate 0]⟩
  let p3 := p2.gate ⟨xorOpB2, ![.input 0, .gate 1]⟩
  let p4 := p3.gate ⟨xorOpB2, ![.input 1, .gate 1]⟩
  ⟨p4, ![.gate 2, .gate 3]⟩

/-! ### Part 2: Bipartite 2-coloring and recursive `(2k - 1)`-layer Beneš network -/

private def castHalf (k : ℕ) : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k + 2 ^ k) :=
  finCongr (by rw [Nat.pow_succ, Nat.mul_two])

private def sumLayerPerm {m : ℕ} (s : Fin m → Bool) : Equiv.Perm (Fin m ⊕ Fin m) where
  toFun
    | .inl j => if s j then .inr j else .inl j
    | .inr j => if s j then .inl j else .inr j
  invFun
    | .inl j => if s j then .inr j else .inl j
    | .inr j => if s j then .inl j else .inr j
  left_inv
    | .inl j | .inr j => by cases hs : s j <;> simp only [hs, ↓reduceIte, Bool.false_eq_true]
  right_inv
    | .inl j | .inr j => by cases hs : s j <;> simp only [hs, ↓reduceIte, Bool.false_eq_true]

private def layerPerm (m : ℕ) (s : Fin m → Bool) : Equiv.Perm (Fin (m + m)) :=
  finSumFinEquiv.symm.trans ((sumLayerPerm s).trans finSumFinEquiv)

private def orbitSet {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun k : Fin n => g^[k.val] x

private def orbitMin {n : ℕ} (hn : 0 < n) (g : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (orbitSet g x).min' ⟨x, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩

private def involutionTwoColor {n : ℕ} (hn : 0 < n)
    (f₁ f₂ : Equiv.Perm (Fin n)) (x : Fin n) : Bool :=
  let g := f₁.trans f₂
  decide (orbitMin hn g x < orbitMin hn g (f₁ x))

private theorem orbitMin_apply {n : ℕ} (hn : 0 < n) (g : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitMin hn g (g x) = orbitMin hn g x := by
  unfold orbitMin
  congr 1
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun r : Fin (n + 1) => g^[r.val] x) (by simp)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hper : g^[j.val - i.val] x = x := g.injective.iterate i.val <| by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases hk : k.val + 1 < n
    · exact Finset.mem_image.mpr
        ⟨⟨k.val + 1, hk⟩, Finset.mem_univ _, Function.iterate_succ_apply g k.val x⟩
    · refine Finset.mem_image.mpr ⟨⟨n - (j.val - i.val), by omega⟩, Finset.mem_univ _, ?_⟩
      rw [← Function.iterate_succ_apply,
        show k.val.succ = n - (j.val - i.val) + (j.val - i.val) by omega,
        Function.iterate_add_apply, hper]
  · have himg : orbitSet g (g x) = (orbitSet g x).image g := by
      simp only [orbitSet, Finset.image_image, Function.comp_def, ← Function.iterate_succ_apply,
        Function.iterate_succ_apply']
    rw [himg, Finset.card_image_of_injective _ g.injective]

private theorem involutionTwoColor_spec {n : ℕ} (hn : 0 < n) (f₁ f₂ : Equiv.Perm (Fin n))
    (hf₁ : ∀ x, f₁ (f₁ x) = x) (hf₂ : ∀ x, f₂ (f₂ x) = x)
    (hf₁_ne : ∀ x, f₁ x ≠ x) (hf₂_ne : ∀ x, f₂ x ≠ x) :
    (∀ x, involutionTwoColor hn f₁ f₂ (f₁ x) = !involutionTwoColor hn f₁ f₂ x) ∧
    (∀ x, involutionTwoColor hn f₁ f₂ (f₂ x) = !involutionTwoColor hn f₁ f₂ x) := by
  let g := f₁.trans f₂
  have hf₁s (y) : f₁.symm y = f₁ y := f₁.symm_apply_eq.mpr (hf₁ y).symm
  have hf₂s (y) : f₂.symm y = f₂ y := f₂.symm_apply_eq.mpr (hf₂ y).symm
  let rec hne_iter : ∀ k y, g^[k] y ≠ f₁ y
    | 0, y, h => hf₁_ne y h.symm
    | 1, y, h => hf₂_ne (f₁ y) h
    | k + 2, y, h =>
      hne_iter k (g y) <| by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
        simpa [g, hf₁s, hf₂s] using (g.symm_apply_apply _).symm.trans (congrArg g.symm h)
  have horb_ne (x) : orbitMin hn g x ≠ orbitMin hn g (f₁ x) := fun hmin => by
    unfold orbitMin at hmin
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.min'_mem (orbitSet g x) _)
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hmin ▸ Finset.min'_mem (orbitSet g (f₁ x)) _)
    have hsemi : Function.Semiconj f₁ g.symm g := fun y => by simp [g, hf₁, hf₁s, hf₂s]
    exact hne_iter (a.val + b.val) ((g.symm)^[b.val] x) <| by
      rw [Function.iterate_add_apply, (g.rightInverse_symm.iterate b.val) x, ha.trans hb.symm,
        ← hsemi.iterate_right b.val x]
  have hflip : ∀ u v : Fin n, u ≠ v → decide (v < u) = !decide (u < v) := by grind
  refine ⟨fun x => by simpa only [involutionTwoColor, g, hf₁] using hflip _ _ (horb_ne x),
    fun x => ?_⟩
  have hm1 : orbitMin hn g (f₂ x) = orbitMin hn g (f₁ x) := by
    rw [show f₂ x = g (f₁ x) by simp [g, hf₁], orbitMin_apply]
  have hm2 : orbitMin hn g (f₁ (f₂ x)) = orbitMin hn g x := by
    rw [← orbitMin_apply hn g (f₁ (f₂ x)), show g (f₁ (f₂ x)) = x by simp [g, hf₁, hf₂]]
  simpa only [involutionTwoColor, g, hm1, hm2] using hflip _ _ (horb_ne x)

/-- Total number of 2×2 switches in the order-`k` Beneš network: `0` for `k = 0`, `1` for `k = 1`,
and `(2k - 1) * 2 ^ (k - 1)` for `k ≥ 1`. -/
@[expose] def benesSwitchCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
    2 ^ (k + 1) + (benesSwitchCount (k + 1) + benesSwitchCount (k + 1)) + 2 ^ (k + 1)

/-- Exact switch count formula for `k + 1`: `(2k + 1) * 2 ^ k`. -/
theorem benesSwitchCount_succ (k : ℕ) :
    benesSwitchCount (k + 1) = (2 * k + 1) * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [benesSwitchCount, ih, pow_succ]
    ring

/-- The order-`k` Beneš network uses at most `k * 2 ^ k` 2×2 switches. -/
theorem benesSwitchCount_le (k : ℕ) :
    benesSwitchCount k ≤ k * 2 ^ k := by
  cases k with
  | zero => decide
  | succ k =>
    rw [benesSwitchCount_succ, pow_succ]
    calc (2 * k + 1) * 2 ^ k ≤ (2 * k + 2) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = (k + 1) * (2 ^ k * 2) := by ring

private def extractLeft {m : ℕ} : (u : Fin m ⊕ Fin m) → u.isRight = false → Fin m
  | .inl k, _ => k

private def extractRight {m : ℕ} : (u : Fin m ⊕ Fin m) → u.isRight = true → Fin m
  | .inr k, _ => k

private theorem inl_extractLeft {m : ℕ} : (u : Fin m ⊕ Fin m) → (hu : u.isRight = false) →
    Sum.inl (extractLeft u hu) = u
  | .inl _, _ => rfl

private theorem inr_extractRight {m : ℕ} : (u : Fin m ⊕ Fin m) → (hu : u.isRight = true) →
    Sum.inr (extractRight u hu) = u
  | .inr _, _ => rfl

private def restrictLeftPerm {m : ℕ} (M : Equiv.Perm (Fin m ⊕ Fin m))
    (hM : ∀ u : Fin m ⊕ Fin m, (M u).isRight = u.isRight) : Equiv.Perm (Fin m) where
  toFun j := extractLeft (M (.inl j)) (hM (.inl j))
  invFun j := extractLeft (M.symm (.inl j)) (by
    have h := hM (M.symm (.inl j))
    rw [M.apply_symm_apply] at h
    exact h.symm)
  left_inv j :=
    Sum.inl.inj <| (inl_extractLeft _ _).trans
      ((congrArg M.symm (inl_extractLeft _ _)).trans (M.symm_apply_apply _))
  right_inv j :=
    Sum.inl.inj <| (inl_extractLeft _ _).trans
      ((congrArg M (inl_extractLeft _ _)).trans (M.apply_symm_apply _))

private def restrictRightPerm {m : ℕ} (M : Equiv.Perm (Fin m ⊕ Fin m))
    (hM : ∀ u : Fin m ⊕ Fin m, (M u).isRight = u.isRight) : Equiv.Perm (Fin m) where
  toFun j := extractRight (M (.inr j)) (hM (.inr j))
  invFun j := extractRight (M.symm (.inr j)) (by
    have h := hM (M.symm (.inr j))
    rw [M.apply_symm_apply] at h
    exact h.symm)
  left_inv j :=
    Sum.inr.inj <| (inr_extractRight _ _).trans
      ((congrArg M.symm (inr_extractRight _ _)).trans (M.symm_apply_apply _))
  right_inv j :=
    Sum.inr.inj <| (inr_extractRight _ _).trans
      ((congrArg M (inr_extractRight _ _)).trans (M.apply_symm_apply _))

/-- Recursive `(2k - 1)`-layer Beneš permutation network semantics: maps a vector of
`benesSwitchCount k` switch bits to the permutation `Equiv.Perm (Fin (2 ^ k))` it routes. -/
def benesNetwork : (k : ℕ) → (Fin (benesSwitchCount k) → Bool) → Equiv.Perm (Fin (2 ^ k))
  | 0, _ => Equiv.refl _
  | 1, cfg => (castHalf 0).trans ((layerPerm 1 cfg).trans (castHalf 0).symm)
  | k + 2, cfg =>
    let m := 2 ^ (k + 1)
    let c := benesSwitchCount (k + 1)
    let sIn : Fin m → Bool := fun j => cfg (Fin.castAdd m (Fin.castAdd (c + c) j))
    let cTop : Fin c → Bool := fun j => cfg (Fin.castAdd m (Fin.natAdd m (Fin.castAdd c j)))
    let cBot : Fin c → Bool := fun j => cfg (Fin.castAdd m (Fin.natAdd m (Fin.natAdd c j)))
    let sOut : Fin m → Bool := fun j => cfg (Fin.natAdd (m + (c + c)) j)
    let pTop := benesNetwork (k + 1) cTop
    let pBot := benesNetwork (k + 1) cBot
    let mid : Equiv.Perm (Fin (m + m)) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr pTop pBot).trans finSumFinEquiv)
    (castHalf (k + 1)).trans
      (((layerPerm m sOut).trans (mid.trans (layerPerm m sIn))).trans (castHalf (k + 1)).symm)

private def benesStepColor {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m ⊕ Fin m)) :
    Fin m ⊕ Fin m → Bool :=
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let f₁ : Equiv.Perm (Fin (m + m)) := e.symm.trans ((Equiv.sumComm (Fin m) (Fin m)).trans e)
  let π' : Equiv.Perm (Fin (m + m)) := e.symm.trans (π.trans e)
  let f₂ : Equiv.Perm (Fin (m + m)) := π'.trans (f₁.trans π'.symm)
  fun u => involutionTwoColor (by omega) f₁ f₂ (e u)

private theorem benesStep_preserves_side {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m ⊕ Fin m)) :
    let col := benesStepColor hm π
    let sOut : Fin m → Bool := fun j => col (.inl j)
    let sIn : Fin m → Bool := fun j => col (π.symm (.inl j))
    let M := (sumLayerPerm sOut).trans (π.trans (sumLayerPerm sIn))
    ∀ u : Fin m ⊕ Fin m, (M u).isRight = u.isRight := by
  intro col sOut sIn M u
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let f₁ : Equiv.Perm (Fin (m + m)) := e.symm.trans ((Equiv.sumComm (Fin m) (Fin m)).trans e)
  let π' : Equiv.Perm (Fin (m + m)) := e.symm.trans (π.trans e)
  let f₂ : Equiv.Perm (Fin (m + m)) := π'.trans (f₁.trans π'.symm)
  have hf₁ : ∀ x, f₁ (f₁ x) = x := fun x => by simp [f₁]
  have hf₁_ne : ∀ x, f₁ x ≠ x := fun x h => by
    have h' : Equiv.sumComm (Fin m) (Fin m) (e.symm x) = e.symm x :=
      e.injective (by simpa [f₁] using h)
    cases hu : e.symm x <;> simp [hu] at h'
  have hf₂ : ∀ x, f₂ (f₂ x) = x := fun x => by simp [f₂, hf₁]
  have hf₂_ne : ∀ x, f₂ x ≠ x := fun x h =>
    hf₁_ne (π' x) (π'.symm.injective (by simpa [f₂] using h))
  obtain ⟨hcol1, hcol2⟩ := involutionTwoColor_spec (by omega) f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne
  have hc₁ (j) : col (.inr j) = !col (.inl j) := by
    simpa only [col, benesStepColor, f₁, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sumComm_apply, Sum.swap_inl] using hcol1 (e (.inl j))
  have hc₂ (j) : col (π.symm (.inr j)) = !col (π.symm (.inl j)) := by
    simpa only [col, benesStepColor, show f₂ (e (π.symm (.inl j))) = e (π.symm (.inr j)) by
      simp [f₂, f₁, π']] using hcol2 (e (π.symm (.inl j)))
  have hOut : ∀ v, col (sumLayerPerm sOut v) = v.isRight := by
    rintro (j | j) <;> cases h : col (.inl j) <;> simp [sumLayerPerm, sOut, h, hc₁]
  have hIn : ∀ w, (sumLayerPerm sIn w).isRight = col (π.symm w) := by
    rintro (j | j) <;> cases h : col (π.symm (.inl j)) <;> simp [sumLayerPerm, sIn, h, hc₂]
  exact (hIn _).trans ((congrArg col (π.symm_apply_apply _)).trans (hOut u))

/-- Computable recursive Beneš switch-routing algorithm: produces `benesSwitchCount k` switch bits
routing an arbitrary permutation `π : Equiv.Perm (Fin (2 ^ k))` [Benes1964], [Waksman1968]. -/
def benesRoute : (k : ℕ) → Equiv.Perm (Fin (2 ^ k)) → Fin (benesSwitchCount k) → Bool
  | 0, _ => Fin.elim0
  | 1, π => fun _ => decide (π 0 ≠ 0)
  | k + 2, π =>
    let m := 2 ^ (k + 1)
    let hm : 0 < m := Nat.two_pow_pos (k + 1)
    let eSum : Fin m ⊕ Fin m ≃ Fin (2 ^ (k + 2)) :=
      finSumFinEquiv.trans (castHalf (k + 1)).symm
    let πSum : Equiv.Perm (Fin m ⊕ Fin m) := eSum.trans (π.trans eSum.symm)
    let col := benesStepColor hm πSum
    let sOut : Fin m → Bool := fun j => col (.inl j)
    let sIn : Fin m → Bool := fun j => col (πSum.symm (.inl j))
    let M : Equiv.Perm (Fin m ⊕ Fin m) :=
      (sumLayerPerm sOut).trans (πSum.trans (sumLayerPerm sIn))
    let hM := benesStep_preserves_side hm πSum
    let cTop := benesRoute (k + 1) (restrictLeftPerm M hM)
    let cBot := benesRoute (k + 1) (restrictRightPerm M hM)
    Fin.append (Fin.append sIn (Fin.append cTop cBot)) sOut

/-- **Beneš–Waksman rearrangeability theorem:** for every `k : ℕ` and every permutation
`π : Equiv.Perm (Fin (2 ^ k))`, `benesRoute k π` routes `π` exactly through `benesNetwork k`
[Benes1964], [Waksman1968]. -/
theorem benesNetwork_benesRoute (k : ℕ) (π : Equiv.Perm (Fin (2 ^ k))) :
    benesNetwork k (benesRoute k π) = π := by
  induction k with
  | zero =>
    exact Equiv.ext fun i => Fin.ext ((Nat.lt_one_iff.mp (benesNetwork 0 _ i).isLt).trans
      (Nat.lt_one_iff.mp (π i).isLt).symm)
  | succ k ih =>
    cases k with
    | zero =>
      have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
      ext i
      dsimp only [benesRoute]
      rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> simp) with rfl | rfl <;>
        generalize π 0 = a at hne ⊢ <;> generalize π 1 = b at hne ⊢ <;>
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | decide
    | succ k =>
      have hcong {m : ℕ} (M : Equiv.Perm (Fin m ⊕ Fin m)) (hM) :
          Equiv.sumCongr (restrictLeftPerm M hM) (restrictRightPerm M hM) = M :=
        Equiv.ext fun | .inl _ => inl_extractLeft _ _ | .inr _ => inr_extractRight _ _
      have hinv {m : ℕ} (s : Fin m → Bool) (u) : sumLayerPerm s (sumLayerPerm s u) = u :=
        (sumLayerPerm s).left_inv u
      ext i
      simp only [benesNetwork, benesRoute, Fin.append_left, Fin.append_right, ih, hcong,
        layerPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, hinv, Equiv.apply_symm_apply]

/-! ### Part 3: Compiling Beneš networks to `B₂` circuits -/

private def appendPairs {σ : Signature} {n : ℕ} :
    (r : ℕ) → (Fin r → Circuit σ n 2) → Circuit σ n (2 * r)
  | 0, _ => Circuit.wiring σ Fin.elim0
  | r + 1, cs =>
    (Circuit.wiring σ (finCongr (by omega))).comp
      ((appendPairs r (fun j => cs j.castSucc)).append (cs (Fin.last r)))

private def switchLayerB2 (m : ℕ) : Circuit (fullSignature 2 Bool) (m + m + m) (m + m) :=
  let sw (j : Fin m) : Circuit (fullSignature 2 Bool) (m + m + m) 2 :=
    switch2B2.comp (Circuit.wiring (fullSignature 2 Bool)
      ![Fin.castAdd m (Fin.castAdd m j),
        Fin.castAdd m (Fin.natAdd m j),
        Fin.natAdd (m + m) j])
  let reindex : Fin (m + m) → Fin (2 * m) :=
    Fin.addCases (fun j => ⟨2 * j.val, by omega⟩) (fun j => ⟨2 * j.val + 1, by omega⟩)
  (Circuit.wiring (fullSignature 2 Bool) reindex).comp (appendPairs m sw)

/-- **Universal data-oblivious programmable Beneš `B₂` circuit:** takes `2 ^ k` data bits followed
by `benesSwitchCount k` control bits and outputs the `2 ^ k` permuted bits. -/
def universalBenesCircuit :
    (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ k + benesSwitchCount k) (2 ^ k)
  | 0 => Circuit.wiring (fullSignature 2 Bool) (Fin.castAdd 0)
  | 1 =>
    let inWire : Fin (1 + 1 + 1) → Fin (2 ^ 1 + benesSwitchCount 1) :=
      Fin.addCases (fun i => Fin.castAdd (benesSwitchCount 1) ((castHalf 0).symm i))
        (fun j => Fin.natAdd (2 ^ 1) j)
    ((Circuit.wiring (fullSignature 2 Bool) (fun i => castHalf 0 i)).comp (switchLayerB2 1)).comp
      (Circuit.wiring (fullSignature 2 Bool) inWire)
  | k + 2 =>
    let m := 2 ^ (k + 1)
    let cSub := benesSwitchCount (k + 1)
    let totIn := 2 ^ (k + 2) + benesSwitchCount (k + 2)
    let stage1In : Fin (m + m + m) → Fin totIn :=
      Fin.addCases
        (fun i => Fin.castAdd (benesSwitchCount (k + 2)) ((castHalf (k + 1)).symm i))
        (fun j => Fin.natAdd (2 ^ (k + 2)) (Fin.castAdd m (Fin.castAdd (cSub + cSub) j)))
    let passRest : Fin (cSub + cSub + m) → Fin totIn :=
      Fin.addCases
        (fun j => Fin.natAdd (2 ^ (k + 2)) (Fin.castAdd m (Fin.natAdd m j)))
        (fun j => Fin.natAdd (2 ^ (k + 2)) (Fin.natAdd (m + (cSub + cSub)) j))
    let stage1 : Circuit (fullSignature 2 Bool) totIn ((m + m) + (cSub + cSub + m)) :=
      ((switchLayerB2 m).comp (Circuit.wiring (fullSignature 2 Bool) stage1In)).append
        (Circuit.wiring (fullSignature 2 Bool) passRest)
    let midIn := (m + m) + (cSub + cSub + m)
    let topIn : Fin (m + cSub) → Fin midIn :=
      Fin.addCases
        (fun j => Fin.castAdd (cSub + cSub + m) (Fin.castAdd m j))
        (fun j => Fin.natAdd (m + m) (Fin.castAdd m (Fin.castAdd cSub j)))
    let botIn : Fin (m + cSub) → Fin midIn :=
      Fin.addCases
        (fun j => Fin.castAdd (cSub + cSub + m) (Fin.natAdd m j))
        (fun j => Fin.natAdd (m + m) (Fin.castAdd m (Fin.natAdd cSub j)))
    let outCtrlIn : Fin m → Fin midIn :=
      fun j => Fin.natAdd (m + m) (Fin.natAdd (cSub + cSub) j)
    let stage2 : Circuit (fullSignature 2 Bool) midIn (m + m + m) :=
      (((universalBenesCircuit (k + 1)).comp (Circuit.wiring (fullSignature 2 Bool) topIn)).append
        ((universalBenesCircuit (k + 1)).comp (Circuit.wiring (fullSignature 2 Bool) botIn))).append
        (Circuit.wiring (fullSignature 2 Bool) outCtrlIn)
    let stage3 : Circuit (fullSignature 2 Bool) (m + m + m) (2 ^ (k + 2)) :=
      (Circuit.wiring (fullSignature 2 Bool) (fun i => castHalf (k + 1) i)).comp (switchLayerB2 m)
    stage3.comp (stage2.comp stage1)

private theorem size_appendPairs {σ : Signature} {n : ℕ} (r : ℕ) (cs : Fin r → Circuit σ n 2) :
    (appendPairs r cs).size = ∑ j : Fin r, (cs j).size := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [appendPairs, circuit_simps, Nat.add_zero, ih, Fin.sum_univ_castSucc]

private theorem depth_appendPairs_le {σ : Signature} {n : ℕ} (r : ℕ) (cs : Fin r → Circuit σ n 2)
    {D : ℕ} (h : ∀ j, (cs j).depth ≤ D) : (appendPairs r cs).depth ≤ D := by
  induction r with
  | zero => simp only [appendPairs, circuit_simps, Nat.zero_le]
  | succ r ih =>
    have := ih _ fun j => h j.castSucc
    have := h (Fin.last r)
    circuit_bound [appendPairs]

private theorem eval_appendPairs {σ : Signature} {U : Type*} {n : ℕ}
    (I : Interpretation σ U) (r : ℕ) (cs : Fin r → Circuit σ n 2) (x : Fin n → U)
    (j : Fin r) (b : Fin 2) :
    (appendPairs r cs).eval I x ⟨2 * j.val + b.val, by omega⟩ = (cs j).eval I x b := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp only [appendPairs, circuit_simps, finCongr_apply]
    · rw [show Fin.cast _ _ = Fin.natAdd (2 * r) b from Fin.ext (by simp), Fin.append_right]
    · rw [show Fin.cast _ _ = Fin.castAdd 2 ⟨2 * j.val + b.val, by omega⟩ from Fin.ext (by simp),
        Fin.append_left, ih]

private theorem size_switchLayerB2 (m : ℕ) : (switchLayerB2 m).size = 4 * m := by
  simp only [switchLayerB2, circuit_simps, size_appendPairs, Nat.zero_add, Nat.add_zero]
  exact Nat.mul_comm m 4

private theorem depth_switchLayerB2_le (m : ℕ) : (switchLayerB2 m).depth ≤ 3 := by
  have : switch2B2.depth ≤ 3 := by decide
  refine (Circuit.depth_comp_le _ _).trans ?_
  rw [Circuit.depth_wiring, Nat.zero_add]
  exact depth_appendPairs_le m _ fun _ => by circuit_bound

private theorem eval_switchLayerB2 (m : ℕ) (v : Fin (m + m + m) → Bool) (i : Fin (m + m)) :
    (switchLayerB2 m).eval fullInterpretation v i =
      v (Fin.castAdd m (layerPerm m (fun j => v (Fin.natAdd (m + m) j)) i)) := by
  have hsw (u : Fin 3 → Bool) :
      (switch2B2.eval fullInterpretation u 0 = if u 2 then u 1 else u 0) ∧
      (switch2B2.eval fullInterpretation u 1 = if u 2 then u 0 else u 1) := by
    change (xor (u 0) (u 2 && xor (u 0) (u 1)) = _) ∧ (xor (u 1) (u 2 && xor (u 0) (u 1)) = _)
    cases u 0 <;> cases u 1 <;> cases u 2 <;> decide
  induction i using Fin.addCases <;>
    simp only [switchLayerB2, circuit_simps, Fin.addCases_left, Fin.addCases_right, layerPerm,
      Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      sumLayerPerm, Equiv.coe_fn_mk]
  · rename_i j
    rw [show (⟨2 * j.val, by omega⟩ : Fin (2 * m)) = ⟨2 * j.val + (0 : Fin 2).val, by omega⟩
      from rfl, eval_appendPairs]
    simp only [circuit_simps, (hsw _).1, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail]
    split_ifs <;> simp
  · rename_i j
    rw [show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * j.val + (1 : Fin 2).val, by omega⟩
      from rfl, eval_appendPairs]
    simp only [circuit_simps, (hsw _).2, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail]
    split_ifs <;> simp

/-- Semantic correctness of `universalBenesCircuit`: evaluates to `x ∘ benesNetwork k cfg`. -/
theorem eval_universalBenesCircuit (k : ℕ) (x : Fin (2 ^ k) → Bool)
    (cfg : Fin (benesSwitchCount k) → Bool) (i : Fin (2 ^ k)) :
    (universalBenesCircuit k).eval fullInterpretation (Fin.append x cfg) i =
      x (benesNetwork k cfg i) := by
  have hmain : ∀ (k : ℕ) (v : Fin (2 ^ k + benesSwitchCount k) → Bool) (i : Fin (2 ^ k)),
      (universalBenesCircuit k).eval fullInterpretation v i =
        v (Fin.castAdd _ (benesNetwork k (fun j => v (Fin.natAdd _ j)) i)) := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro v i
      cases k with
      | zero =>
        simp only [universalBenesCircuit, circuit_simps, eval_switchLayerB2, Fin.addCases_left,
          Fin.addCases_right, benesNetwork, Equiv.trans_apply]
        rfl
      | succ k =>
        simp only [universalBenesCircuit, circuit_simps, eval_switchLayerB2, Fin.addCases_right]
        generalize hu : layerPerm (2 ^ (k + 1)) _ (castHalf (k + 1) i) = u
        induction u using Fin.addCases <;>
          simp only [circuit_simps, ih, Fin.addCases_left, Fin.addCases_right, eval_switchLayerB2,
            benesNetwork, Equiv.trans_apply, hu, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  simpa only [Fin.append_left, Fin.append_right] using hmain k (Fin.append x cfg) i

/-- Evaluating `universalBenesCircuit k` with control vector `benesRoute k π` computes `x ∘ π`. -/
theorem eval_universalBenesCircuit_benesRoute (k : ℕ) (π : Equiv.Perm (Fin (2 ^ k)))
    (x : Fin (2 ^ k) → Bool) (i : Fin (2 ^ k)) :
    (universalBenesCircuit k).eval fullInterpretation (Fin.append x (benesRoute k π)) i =
      x (π i) := by
  rw [eval_universalBenesCircuit, benesNetwork_benesRoute]

/-- Exact gate count of `universalBenesCircuit k`: `4 * benesSwitchCount k`. -/
theorem size_universalBenesCircuit (k : ℕ) :
    (universalBenesCircuit k).size = 4 * benesSwitchCount k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [universalBenesCircuit, benesSwitchCount, circuit_simps, size_switchLayerB2]
    | succ k =>
      simp only [universalBenesCircuit, benesSwitchCount, circuit_simps, size_switchLayerB2, ih]
      ring

/-- Tight `O(N log N)` gate-count upper bound `4 * k * 2 ^ k` for `universalBenesCircuit k`. -/
theorem size_universalBenesCircuit_le (k : ℕ) :
    (universalBenesCircuit k).size ≤ 4 * k * 2 ^ k := by
  rw [size_universalBenesCircuit, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 (benesSwitchCount_le k)

/-- Depth bound of `universalBenesCircuit k`: at most `3` per switch layer (`0` for `k = 0`,
`3 * (2 * k - 1)` for all `k`). -/
theorem depth_universalBenesCircuit_le (k : ℕ) :
    (universalBenesCircuit k).depth ≤ 3 * (2 * k - 1) := by
  induction k with
  | zero => exact (Circuit.depth_wiring (Fin.castAdd 0)).le
  | succ k ih =>
    have := depth_switchLayerB2_le (2 ^ k)
    cases k <;> circuit_bound [universalBenesCircuit]

/-! ### Part 4: Canonical subset-zeta / Möbius / Yates bridges for `hypercubeEvalB2` -/

open Cslib.BitString
open Cslib.Algorithms.Lean

/-- The pure-XOR `B₂` butterfly `SparsePolyShiftFFT.hypercubeEvalB2 k` (exact size
`k * 2 ^ (k - 1)`, exact depth `k`) computes `Cslib.BitString.subsetZeta` over `ZMod 2`. -/
theorem eval_hypercubeEvalB2_eq_subsetZeta (k : ℕ) (c : BitString (2 ^ k)) (u : Fin (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation c u =
      bitEquiv (subsetZeta (fun S : Finset (Fin k) => bitEquiv.symm (c (Yates.maskIndex S)))
        (Yates.maskSet k u.val)) := by
  rw [eval_hypercubeEvalB2]
  unfold hypercubePolyEval subsetZeta
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun i => Yates.maskSet k i.val) Yates.maskIndex ?_ ?_
    (fun i _ => Yates.maskIndex_maskSet i) (fun S _ => Yates.maskSet_maskIndex S)
    (fun i _ => by rw [Yates.maskIndex_maskSet])
  · intro i hi
    simpa only [Finset.mem_powerset, Finset.subset_iff, Yates.mem_maskSet] using
      (Finset.mem_filter.mp hi).2
  · intro S hS
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← Yates.mem_maskSet,
      Yates.maskSet_maskIndex, ← Finset.subset_iff, ← Finset.mem_powerset] using hS

/-- The pure-XOR `B₂` butterfly `SparsePolyShiftFFT.hypercubeEvalB2 k` computes
`Cslib.BitString.subsetMobius` over `ZMod 2`. -/
theorem eval_hypercubeEvalB2_eq_subsetMobius (k : ℕ) (c : BitString (2 ^ k)) (u : Fin (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation c u =
      bitEquiv (subsetMobius (fun S : Finset (Fin k) => bitEquiv.symm (c (Yates.maskIndex S)))
        (Yates.maskSet k u.val)) := by
  rw [eval_hypercubeEvalB2_eq_subsetZeta]
  congr 1
  exact Finset.sum_congr rfl fun T _ => by simp [zsmul_eq_mul, CharTwo.neg_one_eq_one]

/-- The pure-XOR `B₂` butterfly `SparsePolyShiftFFT.hypercubeEvalB2 k` computes `Yates.zeta` over
`ZMod 2` [Yates1937]. -/
theorem eval_hypercubeEvalB2_eq_yates_zeta (k : ℕ) (c : BitString (2 ^ k)) (u : Fin (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation c u =
      bitEquiv ((Yates.zeta (Vector.ofFn fun i : Fin (2 ^ k) => bitEquiv.symm (c i)))[u.val]'(
        u.isLt)) := by
  rw [eval_hypercubeEvalB2_eq_subsetZeta, Yates.getElem_zeta]
  intro m hm
  simpa only [Vector.getElem_ofFn] using
    congrArg (fun j => bitEquiv.symm (c j)) (Yates.maskIndex_maskSet (⟨m, hm⟩ : Fin (2 ^ k))).symm

/-- **Exact depth of `SparsePolyShiftFFT.hypercubeEvalB2`:** `k = Nat.log 2 (2 ^ k)`.
The upper bound is `SparsePolyShiftFFT.depth_hypercubeEvalB2_le`; the matching lower bound follows
from `Program.card_wireSupport_le_pow` since the all-ones output depends on all `2 ^ k` inputs. -/
theorem depth_hypercubeEvalB2 (k : ℕ) : (hypercubeEvalB2 k).depth = k := by
  refine le_antisymm (depth_hypercubeEvalB2_le k) ?_
  let o : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) (by decide)⟩
  let S := (hypercubeEvalB2 k).program.wireSupport ((hypercubeEvalB2 k).outputs o)
  have hmem (i : Fin (2 ^ k)) : i ∈ S := by
    by_contra hi
    have heq : (hypercubeEvalB2 k).eval fullInterpretation (fun j => decide (j = i)) o =
        (hypercubeEvalB2 k).eval fullInterpretation (fun _ => false) o :=
      Program.trace_congr _ fullInterpretation _ _ _ fun j hj => by
        simp [show j ≠ i from fun h => hi (h ▸ hj)]
    rw [eval_hypercubeEvalB2, eval_hypercubeEvalB2, hypercubePolyEval, hypercubePolyEval,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun t _ hti => by simp [hti]] at heq
    simp [o] at heq
  have hfan : (hypercubeEvalB2 k).program.FanInAtMost 2 :=
    Program.fanInAtMost_of_arity_le (fun op => by cases op <;> simp [fullSignature]) _
  refine (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp ?_
  calc 2 ^ k = (Finset.univ : Finset (Fin (2 ^ k))).card := by simp
    _ ≤ S.card := Finset.card_le_card fun i _ => hmem i
    _ ≤ 2 ^ (hypercubeEvalB2 k).depth :=
      (Program.card_wireSupport_le_pow hfan _).trans
        (Nat.pow_le_pow_right (by decide) (Circuit.outputDepths_le_depth _ o))

end Cslib.Circuits.Boolean.UpperBounds
