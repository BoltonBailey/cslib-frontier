/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.Regular
public import CslibFrontier.Crypto.Primitives.PRG.INW
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary INW dyadic spine, vector expander mixing, and spine replacement

Foundational infrastructure for binary Impagliazzo–Nisan–Wigderson (INW) tower analysis on ordered
regular and permutation read-once branching programs (`ReadOnceProgram.IsRegular`,
`ReadOnceProgram.IsPermutation`):

1. **Vector expander mixing (`abs_expect_inner_neighbor_le`)**: For any regular rotation map
   `G : RotationMap V D` and vector-valued functions `F, H : V → ι → ℝ` with `𝔼 F = 0`,
   `|𝔼_{v, e} ⟨F(v), H(G.neighbor v e)⟩| ≤ λ(G) √(𝔼 ‖F‖₂²) √(𝔼 ‖H‖₂²)`.
2. **Dyadic marginals and sibling splits (`towerStepAt`, `expect_dyadicBlock_eq`,
   `expect_siblingBlocks_eq`)**: Every dyadic block `[d * 2^q, (d + 1) * 2^q)` of an `r`-level INW
   tower `T : INW.Tower X r V` has marginal distribution equal to the level-`q` subtower, and
   every sibling pair `[2d * 2^q, (2d + 1) * 2^q)` / `[(2d + 1) * 2^q, (2d + 2) * 2^q)` has joint
   distribution `(prev.blocks u, prev.blocks (G.neighbor u e))`.
3. **Dyadic spine arithmetic (`DyadicSpine`, `mkDyadicSpine`)**: Binary expansion of
   `0 < mStar < mHi ≤ 2^r` into decreasing dyadic blocks `L_0, ..., L_{s-1}` with right siblings
   covering `[a_{j+1}, mHi)`.
4. **BRRY backward martingale telescoping and sharp `|A| (w - |A|)` weight bound
   (`eval_sub_valAt_eq_sum`, `sum_abs_deltaVal_le`)**, derived directly from
   `Regular.totalWeight_le_two_mul_card`.
5. **Spine Replacement (`SpineReplacement`)**: Conditional reduction steps from the spine
   replacement property `SR(w, C, r, lam, C_bound)` to single-bit decoupling
   (`abs_expect_state_mul_bit_le_of_spineReplacement`), two-sided PRG fooling
   (`abs_expect_eval_sub_le_of_spineReplacement`), and entrywise transition-matrix error
   (`abs_genBlockMat_sub_unifBlockMat_le_of_spineReplacement`); instantiated unconditionally for
   permutation ROBPs by `spineReplacement_perm` in
   `CslibFrontier/Crypto/Primitives/PRG/RegularWidth4INW/PermutationAllWidth.lean`.

## Main definitions

* `Cslib.Crypto.PRG.RegularWidth4INW.IsBalancedBit`: balanced projection `bit : X → Bool`.
* `Cslib.Crypto.PRG.RegularWidth4INW.projBlocks`: binary string extracted from `INW.Tower.blocks`.
* `Cslib.Crypto.PRG.RegularWidth4INW.TowerStep`: bundled level-`q` subtower and expander step.
* `Cslib.Crypto.PRG.RegularWidth4INW.DyadicSpine`: dyadic block decomposition of `[0, mStar)`.
* `Cslib.Crypto.PRG.RegularWidth4INW.stateRun`, `Cslib.Crypto.PRG.RegularWidth4INW.preimage`:
  interval execution and subset preimage of a `ReadOnceProgram`.
* `Cslib.Crypto.PRG.RegularWidth4INW.SpineReplacement`: the spine replacement property `SR`.

## Main results

* `Cslib.Crypto.PRG.RegularWidth4INW.abs_expect_inner_neighbor_le`: vector expander mixing lemma.
* `Cslib.Crypto.PRG.RegularWidth4INW.expect_dyadicBlock_eq`,
  `Cslib.Crypto.PRG.RegularWidth4INW.expect_siblingBlocks_eq`: dyadic marginals and sibling splits.
* `Cslib.Crypto.PRG.RegularWidth4INW.eval_sub_valAt_eq_sum`,
  `Cslib.Crypto.PRG.RegularWidth4INW.sum_abs_deltaVal_le`: martingale telescoping and sharp
  `|A| (w - |A|)` BRRY weight bound.
* `Cslib.Crypto.PRG.RegularWidth4INW.abs_expect_state_mul_bit_le_of_spineReplacement`,
  `Cslib.Crypto.PRG.RegularWidth4INW.abs_expect_eval_sub_le_of_spineReplacement`,
  `Cslib.Crypto.PRG.RegularWidth4INW.abs_genBlockMat_sub_unifBlockMat_le_of_spineReplacement`:
  conditional intermediate steps showing that `SR` implies single-bit decoupling, two-sided PRG
  fooling on arbitrary subintervals and initial distributions, and entrywise transition-matrix
  fooling.

## References

* [R. Impagliazzo, N. Nisan, A. Wigderson, *Pseudorandomness for network
  algorithms*][ImpagliazzoNisanWigderson1994]
* [M. Braverman, A. Rao, R. Raz, A. Yehudayoff, *Pseudorandom Generators for Regular Branching
  Programs*][BRRY2014]
-/

public section

namespace Cslib.Crypto.PRG.RegularWidth4INW

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG.INW Cslib.RotationMap Finset
open scoped BigOperators

/-! ### Balanced projections and bit-string slices -/

/-- A map `bit : X → Bool` is *balanced* if each Boolean value has uniform density `1 / 2` on `X`.
In particular `id : Bool → Bool` and `Prod.fst : Bool × Bool → Bool` are balanced. -/
@[expose] def IsBalancedBit {X : Type} [Fintype X] (bit : X → Bool) : Prop :=
  ∀ b : Bool, (𝔼 x : X, if bit x = b then (1 : ℝ) else 0) = 1 / 2

theorem isBalancedBit_id : IsBalancedBit (id : Bool → Bool) := by
  intro b
  rw [Fintype.expect_bool]
  cases b <;> norm_num

theorem isBalancedBit_fst : IsBalancedBit (Prod.fst : Bool × Bool → Bool) := by
  intro b
  rw [Fintype.expect_prod_type]
  simp only [Fintype.expect_bool]
  cases b <;> norm_num

theorem IsBalancedBit.nonempty {X : Type} [Fintype X] {bit : X → Bool} (h : IsBalancedBit bit) :
    Nonempty X := by
  by_contra hne
  have : IsEmpty X := not_nonempty_iff.mp hne
  have h0 := h true
  simp only [univ_eq_empty, expect_empty] at h0
  norm_num at h0

theorem IsBalancedBit.expect_comp {X : Type} [Fintype X] {bit : X → Bool}
    (h : IsBalancedBit bit) (f : Bool → ℝ) :
    (𝔼 x : X, f (bit x)) = 𝔼 b : Bool, f b := by
  have hpt (x : X) : f (bit x) =
      f false * (if bit x = false then (1 : ℝ) else 0) +
      f true * (if bit x = true then (1 : ℝ) else 0) := by
    cases bit x <;> simp
  simp_rw [hpt, expect_add_distrib, ← mul_expect, h false, h true, Fintype.expect_bool]
  ring

/-- Binary string of length `2 ^ r` extracted from an INW tower via `bit : X → Bool`. -/
@[expose] def projBlocks {X : Type} (bit : X → Bool) {r : ℕ} {V : Type}
    (T : Tower X r V) (v : V) : BitString (2 ^ r) :=
  fun j => bit (T.blocks v j)

@[simp] theorem projBlocks_id {r : ℕ} {V : Type} (T : Tower Bool r V) (v : V) :
    projBlocks id T v = T.blocks v := rfl

/-- Contiguous slice of length `m` starting at `start` (padded with `false` past `L`). -/
@[expose] def sliceBits {L : ℕ} (x : BitString L) (start m : ℕ) : BitString m :=
  fun i => if h : start + i.val < L then x ⟨start + i.val, h⟩ else false

@[simp] theorem sliceBits_zero_self {L : ℕ} (x : BitString L) : sliceBits x 0 L = x := by
  funext i
  simp only [sliceBits, zero_add, i.isLt, ↓reduceDIte]

theorem ofFn_sliceBits_succ {L : ℕ} (x : BitString L) (a k : ℕ) (hk : a + k < L) :
    List.ofFn (sliceBits x a (k + 1)) = List.ofFn (sliceBits x a k) ++ [x ⟨a + k, hk⟩] := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_ofFn] at hi
  by_cases hik : i < k
  · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hik]), List.getElem_ofFn]
    simp only [sliceBits, show a + i < L by omega, ↓reduceDIte]
  · obtain rfl : i = k := by omega
    rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
    simp [sliceBits, hk]

/-- Predicate stating that `f : BitString L → α` depends only on coordinates in `[lo, hi)`. -/
@[expose] def DependsOnInterval {L : ℕ} {α : Type*} (lo hi : ℕ)
    (f : BitString L → α) : Prop :=
  ∀ x y : BitString L,
    (∀ i : Fin L, lo ≤ i.val → i.val < hi → x i = y i) → f x = f y

/-- Embed a length-`m` bit string into `BitString L` at offset `start` (zeros elsewhere). -/
@[expose] def embedBits (L start m : ℕ) (y : BitString m) : BitString L :=
  fun i => if h : start ≤ i.val ∧ i.val - start < m then y ⟨i.val - start, h.2⟩ else false

theorem dependsOnInterval_eq_comp_slice {L m lo hi : ℕ} {α : Type*} {f : BitString L → α}
    (hf : DependsOnInterval lo hi f) (hhi : hi ≤ lo + m) (x : BitString L) :
    f x = f (embedBits L lo m (sliceBits x lo m)) := by
  refine hf x _ fun i hlo hlt => ?_
  simp only [embedBits, sliceBits, hlo, show i.val - lo < m by omega, and_self,
    show lo + (i.val - lo) < L by omega, ↓reduceDIte]
  exact congrArg x (Fin.ext (by dsimp only; omega))

/-! ### Vector Expander Mixing Inequality -/

/-- **Vector Expander Mixing**: for any regular rotation map `G` on `V` and
maps `F, H : V → ι → ℝ` with `𝔼_v F(v) = 0`,
`|𝔼_{v, e} ⟨F(v), H(G.neighbor v e)⟩| ≤ λ(G) √(𝔼_v ‖F(v)‖₂²) √(𝔼_v ‖H(v)‖₂²)`. -/
theorem abs_expect_inner_neighbor_le {V D ι : Type*} [Fintype V] [Fintype D] [Nonempty D]
    [Fintype ι] (G : RotationMap V D) (F H : V → ι → ℝ)
    (hF0 : ∀ i, 𝔼 v, F v i = 0) :
    |𝔼 v, 𝔼 e, ∑ i, F v i * H (G.neighbor v e) i| ≤
      G.spectralExpansion * Real.sqrt (𝔼 v, ∑ i, F v i ^ 2) *
        Real.sqrt (𝔼 v, ∑ i, H v i ^ 2) := by
  have hrew : (𝔼 v, 𝔼 e, ∑ i, F v i * H (G.neighbor v e) i) =
      ∑ i, 𝔼 v, F v i * G.walk (fun u => H u i) v := by
    simp_rw [walk_apply, mul_expect, expect_sum_comm]
  have hcoord (i : ι) :
      |𝔼 v, F v i * G.walk (fun u => H u i) v| ≤
        G.spectralExpansion * (Real.sqrt (𝔼 v, F v i ^ 2) * Real.sqrt (𝔼 v, H v i ^ 2)) := by
    have hsq := G.sq_expect_mul_walk_pow_sub_le 1 (fun v => F v i) (fun u => H u i)
    simp only [pow_one, mul_one, hF0 i, zero_mul, sub_zero, zero_pow two_ne_zero] at hsq
    have hFnn : 0 ≤ 𝔼 v, F v i ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
    have hHnn : 0 ≤ 𝔼 v, H v i ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hFnn, Real.sq_sqrt hHnn, ← mul_assoc]
    exact hsq.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity))
  rw [hrew]
  calc |∑ i, 𝔼 v, F v i * G.walk (fun u => H u i) v|
      ≤ ∑ i, G.spectralExpansion * (Real.sqrt (𝔼 v, F v i ^ 2) * Real.sqrt (𝔼 v, H v i ^ 2)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hcoord i)
    _ ≤ G.spectralExpansion *
          (Real.sqrt (∑ i, 𝔼 v, F v i ^ 2) * Real.sqrt (∑ i, 𝔼 v, H v i ^ 2)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Real.sum_sqrt_mul_sqrt_le univ (fun _ => expect_nonneg fun _ _ => sq_nonneg _)
            (fun _ => expect_nonneg fun _ _ => sq_nonneg _))
          G.spectralExpansion_nonneg
    _ = G.spectralExpansion * Real.sqrt (𝔼 v, ∑ i, F v i ^ 2) *
          Real.sqrt (𝔼 v, ∑ i, H v i ^ 2) := by
        rw [← expect_sum_comm, ← expect_sum_comm, mul_assoc]

/-! ### Sub-towers, dyadic marginals, and sibling splits -/

/-- Bundled level-`q` subtower together with the level-`q` rotation map stepping to level `q + 1`.
-/
structure TowerStep (X : Type) (q : ℕ) where
  /-- Seed space at level `q`. -/
  V : Type
  /-- Edge-label space at level `q`. -/
  D : Type
  /-- Finiteness of `V`. -/
  [instFintypeV : Fintype V]
  /-- Nonemptiness of `V`. -/
  [instNonemptyV : Nonempty V]
  /-- Finiteness of `D`. -/
  [instFintypeD : Fintype D]
  /-- Nonemptiness of `D`. -/
  [instNonemptyD : Nonempty D]
  /-- The level-`q` subtower. -/
  prev : Tower X q V
  /-- The level-`q` regular rotation map on `V`. -/
  rotMap : RotationMap V D

attribute [instance] TowerStep.instFintypeV TowerStep.instNonemptyV
  TowerStep.instFintypeD TowerStep.instNonemptyD

/-- Extract the level-`q` subtower and rotation map from an `r`-level INW tower (`q < r`). -/
@[expose] def towerStepAt {X : Type} [Nonempty X] :
    {r : ℕ} → {V : Type} → Tower X r V → (q : ℕ) → q < r → TowerStep X q
  | 0, _, .base, _, hq => absurd hq (Nat.not_lt_zero _)
  | _ + 1, _, @Tower.step _ k V D hFV hFD hND prev G, q, hq =>
      if h : q = k then
        h ▸ @TowerStep.mk X k V D hFV prev.nonempty_seed hFD hND prev G
      else
        towerStepAt prev q (by omega)

private theorem towerStepAt_step_self {X : Type} [Nonempty X] {k : ℕ} {V D : Type}
    [hFV : Fintype V] [hFD : Fintype D] [hND : Nonempty D]
    (prev : Tower X k V) (G : RotationMap V D) :
    towerStepAt (prev.step G) k (Nat.lt_succ_self k) =
      @TowerStep.mk X k V D hFV prev.nonempty_seed hFD hND prev G := by
  change (if h : k = k then _ else _) = _
  rw [dite_eq_left rfl]

private theorem towerStepAt_step_lt {X : Type} [Nonempty X] {k : ℕ} {V D : Type}
    [Fintype V] [Fintype D] [Nonempty D]
    (prev : Tower X k V) (G : RotationMap V D) {q : ℕ} (hq : q < k) :
    towerStepAt (prev.step G) q (Nat.lt_succ_of_lt hq) = towerStepAt prev q hq := by
  change (if h : q = k then _ else _) = _
  rw [dite_eq_right (Nat.ne_of_lt hq)]

theorem towerStepAt_allSpectralLe {X : Type} [Nonempty X] {lam : ℝ} {r : ℕ} {V : Type}
    (T : Tower X r V) (hT : T.AllSpectralLe lam) (q : ℕ) (hq : q < r) :
    (towerStepAt T q hq).prev.AllSpectralLe lam ∧
      (towerStepAt T q hq).rotMap.spectralExpansion ≤ lam := by
  induction T with
  | base => exact absurd hq (Nat.not_lt_zero _)
  | @step k V D hFV hFD hND prev G ih =>
    obtain ⟨hprev, hG⟩ := (Tower.allSpectralLe_step_iff prev G).mp hT
    by_cases h : q = k
    · subst h
      rw [towerStepAt_step_self]
      exact ⟨hprev, hG⟩
    · have hqlt : q < k := by omega
      rw [towerStepAt_step_lt prev G hqlt]
      exact ih hprev hqlt

/-- Applying `G.neighbor u e` has the uniform marginal distribution on `V`. -/
theorem expect_neighbor_eq {V D : Type*} [Fintype V] [Fintype D] [Nonempty D]
    (G : RotationMap V D) (f : V → ℝ) :
    (𝔼 u : V, 𝔼 e : D, f (G.neighbor u e)) = 𝔼 u : V, f u :=
  G.expect_walk f

private theorem blocks_step_lt {X : Type} {k : ℕ} {V D : Type} [Fintype V] [Fintype D] [Nonempty D]
    (prev : Tower X k V) (G : RotationMap V D) (u : V) (e : D)
    (j : Fin (2 ^ (k + 1))) (m : Fin (2 ^ k)) (hj : j.val = m.val) :
    (prev.step G).blocks (u, e) j = prev.blocks u m := by
  rw [Tower.blocks_step, show j.cast (by rw [pow_succ, mul_two]) = Fin.castAdd (2 ^ k) m from
    Fin.ext hj, Fin.append_left]

private theorem blocks_step_ge {X : Type} {k : ℕ} {V D : Type} [Fintype V] [Fintype D] [Nonempty D]
    (prev : Tower X k V) (G : RotationMap V D) (u : V) (e : D)
    (j : Fin (2 ^ (k + 1))) (m : Fin (2 ^ k)) (hj : j.val = 2 ^ k + m.val) :
    (prev.step G).blocks (u, e) j = prev.blocks (G.neighbor u e) m := by
  rw [Tower.blocks_step, show j.cast (by rw [pow_succ, mul_two]) = Fin.natAdd (2 ^ k) m from
    Fin.ext hj, Fin.append_right]

private lemma two_mul_pow_add_lt {d q M i : ℕ} (hd : (2 * d + 2) * 2 ^ q ≤ M) (hi : i < 2 ^ q) :
    (2 * d) * 2 ^ q + i < M := by
  rw [Nat.add_mul] at hd
  omega

private lemma two_mul_add_one_pow_add_lt {d q M i : ℕ} (hd : (2 * d + 2) * 2 ^ q ≤ M)
    (hi : i < 2 ^ q) : (2 * d + 1) * 2 ^ q + i < M := by
  rw [Nat.add_mul] at hd ⊢
  omega

/-- **Dyadic sibling split**: the joint distribution of `T.blocks` on the
sibling pair `[2d * 2^q, (2d + 1) * 2^q)` and `[(2d + 1) * 2^q, (2d + 2) * 2^q)` equals
`(prev.blocks u, prev.blocks (G.neighbor u e))` at level `q`. -/
theorem expect_siblingBlocks_eq {X : Type} [Nonempty X] {r : ℕ} {V : Type} [Fintype V]
    (T : Tower X r V) (q : ℕ) (hq : q < r) (d : ℕ) (hd : (2 * d + 2) * 2 ^ q ≤ 2 ^ r)
    (f : (Fin (2 ^ q) → X) → (Fin (2 ^ q) → X) → ℝ) :
    (𝔼 v : V, f
        (fun i : Fin (2 ^ q) => T.blocks v ⟨(2 * d) * 2 ^ q + i.val, by
            rw [Nat.add_mul] at hd
            have := i.isLt
            omega⟩)
        (fun i : Fin (2 ^ q) => T.blocks v ⟨(2 * d + 1) * 2 ^ q + i.val, by
            rw [Nat.add_mul] at hd ⊢
            have := i.isLt
            omega⟩)) =
      𝔼 u : (towerStepAt T q hq).V, 𝔼 e : (towerStepAt T q hq).D,
        f ((towerStepAt T q hq).prev.blocks u)
          ((towerStepAt T q hq).prev.blocks ((towerStepAt T q hq).rotMap.neighbor u e)) := by
  revert ‹Fintype V› d
  induction T with
  | base => exact absurd hq (Nat.not_lt_zero _)
  | @step k V D _ _ _ prev G ih =>
    intro hFVD d hd
    obtain rfl := Subsingleton.elim hFVD (instFintypeProd V D)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hq) with rfl | hqlt
    · have hd0 : d = 0 := by
        have := Nat.le_of_mul_le_mul_right (a := 2 * d + 2) (b := 2)
          (by rw [pow_succ, mul_comm (2 ^ q) 2] at hd; exact hd) (Nat.two_pow_pos q)
        omega
      subst hd0
      rw [towerStepAt_step_self, Fintype.expect_prod_type]
      refine expect_congr rfl fun u _ => expect_congr rfl fun e _ => congrArg₂ f ?_ ?_
      · exact funext fun i => blocks_step_lt prev G u e _ i (by simp)
      · exact funext fun i => blocks_step_ge prev G u e _ i (by simp)
    · rw [towerStepAt_step_lt prev G hqlt, Fintype.expect_prod_type]
      let halfPairs := 2 ^ (k - q - 1)
      have hhalf : 2 * halfPairs * 2 ^ q = 2 ^ k := by
        rw [mul_assoc, ← pow_add, ← pow_succ']
        exact congrArg (2 ^ ·) (by omega)
      by_cases hd_side : d < halfPairs
      · have hd' : (2 * d + 2) * 2 ^ q ≤ 2 ^ k :=
          (Nat.mul_le_mul_right _ (by omega : 2 * d + 2 ≤ 2 * halfPairs)).trans_eq hhalf
        have hblk u e := congrArg₂ f
          (funext fun i : Fin (2 ^ q) =>
            blocks_step_lt prev G u e ⟨(2 * d) * 2 ^ q + i.val, two_mul_pow_add_lt hd i.isLt⟩
              ⟨(2 * d) * 2 ^ q + i.val, two_mul_pow_add_lt hd' i.isLt⟩ rfl)
          (funext fun i : Fin (2 ^ q) =>
            blocks_step_lt prev G u e
              ⟨(2 * d + 1) * 2 ^ q + i.val, two_mul_add_one_pow_add_lt hd i.isLt⟩
              ⟨(2 * d + 1) * 2 ^ q + i.val, two_mul_add_one_pow_add_lt hd' i.isLt⟩ rfl)
        simp_rw [hblk, Fintype.expect_const]
        exact ih hqlt d hd'
      · let d' := d - halfPairs
        have hd'_eq : d = halfPairs + d' := (Nat.add_sub_cancel' (not_lt.mp hd_side)).symm
        have hd' : (2 * d' + 2) * 2 ^ q ≤ 2 ^ k := by
          have h1 : (2 * (halfPairs + d') + 2) * 2 ^ q ≤ 2 ^ k + 2 ^ k := by
            rwa [← hd'_eq, ← mul_two, ← pow_succ]
          have h2 : (2 * (halfPairs + d') + 2) * 2 ^ q = 2 ^ k + (2 * d' + 2) * 2 ^ q := by
            rw [← hhalf]
            ring
          omega
        have hblk u e := congrArg₂ f
          (funext fun i : Fin (2 ^ q) =>
            blocks_step_ge prev G u e ⟨(2 * d) * 2 ^ q + i.val, two_mul_pow_add_lt hd i.isLt⟩
              ⟨(2 * d') * 2 ^ q + i.val, two_mul_pow_add_lt hd' i.isLt⟩
              (by change (2 * d) * 2 ^ q + i.val = 2 ^ k + ((2 * d') * 2 ^ q + i.val)
                  rw [hd'_eq, ← hhalf]
                  ring))
          (funext fun i : Fin (2 ^ q) =>
            blocks_step_ge prev G u e
              ⟨(2 * d + 1) * 2 ^ q + i.val, two_mul_add_one_pow_add_lt hd i.isLt⟩
              ⟨(2 * d' + 1) * 2 ^ q + i.val, two_mul_add_one_pow_add_lt hd' i.isLt⟩
              (by change (2 * d + 1) * 2 ^ q + i.val = 2 ^ k + ((2 * d' + 1) * 2 ^ q + i.val)
                  rw [hd'_eq, ← hhalf]
                  ring))
        simp_rw [hblk]
        rw [expect_neighbor_eq G (fun u => f
          (fun i => prev.blocks u ⟨(2 * d') * 2 ^ q + i.val, two_mul_pow_add_lt hd' i.isLt⟩)
          (fun i => prev.blocks u
            ⟨(2 * d' + 1) * 2 ^ q + i.val, two_mul_add_one_pow_add_lt hd' i.isLt⟩))]
        exact ih hqlt d' hd'

/-- **Dyadic marginal preservation**: every dyadic block
`[d * 2^q, (d + 1) * 2^q)` (`q < r`) of `T.blocks` has the exact distribution of
`(towerStepAt T q hq).prev.blocks`. -/
theorem expect_dyadicBlock_eq {X : Type} [Nonempty X] {r : ℕ} {V : Type} [Fintype V]
    (T : Tower X r V) (q : ℕ) (hq : q < r) (d : ℕ) (hd : (d + 1) * 2 ^ q ≤ 2 ^ r)
    (f : (Fin (2 ^ q) → X) → ℝ) :
    (𝔼 v : V, f (fun i : Fin (2 ^ q) => T.blocks v ⟨d * 2 ^ q + i.val,
        lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (Nat.add_one_mul d (2 ^ q) ▸ hd)⟩)) =
      𝔼 u : (towerStepAt T q hq).V, f ((towerStepAt T q hq).prev.blocks u) := by
  have h2 : 2 ^ r = (2 * 2 ^ (r - q - 1)) * 2 ^ q := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    exact congrArg (2 ^ ·) (by omega)
  have hd_le := Nat.le_of_mul_le_mul_right (h2 ▸ hd) (Nat.two_pow_pos q)
  have hk : (2 * (d / 2) + 2) * 2 ^ q ≤ 2 ^ r := h2 ▸ Nat.mul_le_mul_right _ (by omega)
  by_cases hpar : d % 2 = 0
  · have hsib := expect_siblingBlocks_eq T q hq (d / 2) hk (fun a _ => f a)
    simp only [Fintype.expect_const] at hsib
    exact (expect_congr rfl fun v _ => congrArg f <| funext fun i => congrArg (T.blocks v) <|
      Fin.ext (by dsimp only; rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar)])).trans hsib
  · have hsib := expect_siblingBlocks_eq T q hq (d / 2) hk (fun _ b => f b)
    rw [expect_neighbor_eq (towerStepAt T q hq).rotMap
      (fun u => f ((towerStepAt T q hq).prev.blocks u))] at hsib
    exact (expect_congr rfl fun v _ => congrArg f <| funext fun i => congrArg (T.blocks v) <|
      Fin.ext (by dsimp only; rw [show 2 * (d / 2) + 1 = d by omega])).trans hsib

/-- Every single-bit marginal of `projBlocks bit T` is uniform on `Bool`. -/
theorem expect_singleBit_eq {X : Type} [hFX₀ : Fintype X] {bit : X → Bool}
    (hbit : IsBalancedBit bit) {r : ℕ} {V : Type} [Fintype V] (T : Tower X r V)
    (j : Fin (2 ^ r)) (f : Bool → ℝ) :
    (𝔼 v : V, f (projBlocks bit T v j)) = 𝔼 b : Bool, f b := by
  have hbase {V₀ : Type} [hFV₀ : Fintype V₀] (T₀ : Tower X 0 V₀) (k : Fin (2 ^ 0)) :
      (𝔼 u : V₀, f (bit (T₀.blocks u k))) = 𝔼 b : Bool, f b := by
    cases T₀ with
    | base =>
      obtain rfl := Subsingleton.elim hFV₀ hFX₀
      simpa only [Tower.blocks_base] using hbit.expect_comp f
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact hbase T j
  · have := hbit.nonempty
    have hdy := expect_dyadicBlock_eq T 0 hr j.val
      (by simpa only [pow_zero, mul_one] using Nat.succ_le_of_lt j.isLt)
      (fun a => f (bit (a ⟨0, Nat.one_pos⟩)))
    refine (expect_congr rfl fun v _ => ?_).trans (hdy.trans (hbase _ ⟨0, Nat.one_pos⟩))
    exact congrArg (fun idx => f (bit (T.blocks v idx))) (Fin.ext (by simp))

/-- Every single-bit `±1` marginal of `projBlocks bit T` has expectation `0`. -/
theorem expect_pmOne_singleBit {X : Type} [Fintype X] {bit : X → Bool} (hbit : IsBalancedBit bit)
    {r : ℕ} {V : Type} [Fintype V] (T : Tower X r V) (j : Fin (2 ^ r)) :
    (𝔼 v : V, if projBlocks bit T v j then (-1 : ℝ) else 1) = 0 := by
  rw [expect_singleBit_eq hbit T j (fun b => if b then (-1 : ℝ) else 1), Fintype.expect_bool]
  norm_num

/-! ### Dyadic spine arithmetic -/

/-- Set-bit exponents of `m` below `r`, in strictly decreasing order. -/
@[expose] def dyadicExps (r m : ℕ) : List ℕ :=
  (List.range r).reverse.filter (fun k => m.testBit k)

/-- Sum of `2 ^ k` over a list of exponents. -/
@[expose] def sumTwoPow (l : List ℕ) : ℕ :=
  (l.map (2 ^ ·)).sum

theorem sumTwoPow_append (l₁ l₂ : List ℕ) :
    sumTwoPow (l₁ ++ l₂) = sumTwoPow l₁ + sumTwoPow l₂ := by
  simp only [sumTwoPow, List.map_append, List.sum_append]

private theorem dyadicExps_succ (r m : ℕ) :
    dyadicExps (r + 1) m =
      (if m.testBit r then [r] else []) ++ dyadicExps r m := by
  simp only [dyadicExps, List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.filter_append, List.filter_cons, List.filter_nil]

theorem sumTwoPow_dyadicExps (r m : ℕ) (hm : m < 2 ^ r) :
    sumTwoPow (dyadicExps r m) = m := by
  induction r generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ r ih =>
    rw [dyadicExps_succ, sumTwoPow_append]
    have hbits : dyadicExps r m = dyadicExps r (m % 2 ^ r) :=
      List.filter_congr fun k hk => by
        rw [List.mem_reverse, List.mem_range] at hk
        simp [Nat.testBit_mod_two_pow, hk]
    rw [hbits, ih (m % 2 ^ r) (Nat.mod_lt m (Nat.two_pow_pos r))]
    have hdiv_lt : m / 2 ^ r < 2 :=
      Nat.div_lt_of_lt_mul (by simpa only [pow_succ, mul_comm (2 ^ r) 2] using hm)
    have hdm := Nat.div_add_mod m (2 ^ r)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : m / 2 ^ r = 0 ∨ m / 2 ^ r = 1 := by
      generalize m / 2 ^ r = q at hdiv_lt
      omega
    rcases hdiv with h | h <;> simpa [h, sumTwoPow] using hdm

theorem pairwise_gt_dyadicExps (r m : ℕ) :
    (dyadicExps r m).Pairwise (· > ·) := by
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_reverse]
  simpa only [gt_iff_lt] using List.pairwise_lt_range

theorem mem_dyadicExps_lt {r m k : ℕ} (hk : k ∈ dyadicExps r m) : k < r := by
  simp only [dyadicExps, List.mem_filter, List.mem_reverse, List.mem_range] at hk
  exact hk.1

/-- Bundled dyadic spine decomposition for `0 < mStar < mHi ≤ 2 ^ r`. -/
structure DyadicSpine (r mStar mHi : ℕ) where
  /-- Number of spine blocks covering `[0, aEnd)` whose right siblings contain `[a_{j+1}, mHi)`. -/
  len : ℕ
  /-- Exponent `r_j < r` of the `j`-th spine block (`0 ≤ j < len`), strictly decreasing. -/
  exp : Fin len → ℕ
  /-- Prefix boundary `a_j` (`0 ≤ j ≤ len`), with `a 0 = 0` and `a (j + 1) = a j + 2 ^ exp j`. -/
  pref : ℕ → ℕ
  /-- `exp j < r` for every spine block. -/
  exp_lt : ∀ j : Fin len, exp j < r
  /-- `pref 0 = 0`. -/
  pref_zero : pref 0 = 0
  /-- `pref (j + 1) = pref j + 2 ^ exp j`. -/
  pref_succ : ∀ j : Fin len, pref (j.val + 1) = pref j.val + 2 ^ exp j
  /-- Dyadic alignment: `2 ^ (exp j + 1) ∣ pref j`. -/
  dvd_pref : ∀ j : Fin len, 2 ^ (exp j + 1) ∣ pref j.val
  /-- Every spine block's right dyadic sibling covers `[pref (j + 1), mHi)`. -/
  mHi_le_sibling : ∀ j : Fin len, mHi ≤ pref (j.val + 1) + 2 ^ exp j
  /-- Final spine prefix is at most `mStar`. -/
  pref_end_le : pref len ≤ mStar
  /-- When `mHi = mStar + 1`, the spine reaches `mStar` exactly. -/
  pref_end_eq_of_succ : mHi = mStar + 1 → pref len = mStar

theorem DyadicSpine.pref_mono {r mStar mHi : ℕ} (sp : DyadicSpine r mStar mHi)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ sp.len) : sp.pref i ≤ sp.pref j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (sp.pref_succ ⟨j, by omega⟩ ▸ Nat.le_add_right _ _)

theorem DyadicSpine.pref_le_mStar {r mStar mHi : ℕ} (sp : DyadicSpine r mStar mHi)
    {j : ℕ} (hj : j ≤ sp.len) : sp.pref j ≤ mStar :=
  (sp.pref_mono hj le_rfl).trans sp.pref_end_le

theorem DyadicSpine.sibling_le_two_pow {r mStar mHi : ℕ} (sp : DyadicSpine r mStar mHi)
    (j : Fin sp.len) (hmStar : mStar < 2 ^ r) :
    sp.pref (j.val + 1) + 2 ^ sp.exp j ≤ 2 ^ r := by
  obtain ⟨q, hq⟩ := sp.dvd_pref j
  obtain ⟨K, hK⟩ := Nat.pow_dvd_pow 2 (sp.exp_lt j)
  have hlt : 2 ^ (sp.exp j + 1) * q < 2 ^ (sp.exp j + 1) * K := by
    rw [← hq, ← hK]
    exact (sp.pref_le_mStar j.isLt.le).trans_lt hmStar
  have h1 : sp.pref (j.val + 1) + 2 ^ sp.exp j = 2 ^ (sp.exp j + 1) * (q + 1) := by
    rw [sp.pref_succ j, hq, pow_succ]
    ring
  rw [h1, hK]
  exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left hlt)

/-- Prefix sum recurrence for `dyadicExps r mStar`. -/
theorem dyadicExps_pref_succ (r mStar j : ℕ) (hj : j < (dyadicExps r mStar).length) :
    sumTwoPow ((dyadicExps r mStar).take (j + 1)) =
      sumTwoPow ((dyadicExps r mStar).take j) + 2 ^ (dyadicExps r mStar)[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, sumTwoPow_append]
  simp [sumTwoPow]

/-- Every prefix sum `sumTwoPow ((dyadicExps r mStar).take j)` is divisible by `2 ^ (exps[j] + 1)`.
-/
theorem dyadicExps_dvd_pref (r mStar j : ℕ) (hj : j < (dyadicExps r mStar).length) :
    2 ^ ((dyadicExps r mStar)[j] + 1) ∣ sumTwoPow ((dyadicExps r mStar).take j) := by
  set exps := dyadicExps r mStar
  refine List.dvd_sum fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  rw [List.length_take] at hi
  rw [List.getElem_take]
  have hgt := (List.pairwise_iff_getElem.mp (pairwise_gt_dyadicExps r mStar)) i j
    (by omega) hj (by omega)
  exact Nat.pow_dvd_pow 2 (by omega)

/-- Right-sibling endpoints `pref (j + 1) + 2 ^ exps[j]` are antitone in `j`. -/
theorem dyadicExps_right_mono (r mStar i j : ℕ) (hij : i ≤ j)
    (hj : j < (dyadicExps r mStar).length) :
    sumTwoPow ((dyadicExps r mStar).take (j + 1)) + 2 ^ (dyadicExps r mStar)[j] ≤
      sumTwoPow ((dyadicExps r mStar).take (i + 1)) + 2 ^ (dyadicExps r mStar)[i]'(by omega) := by
  have hpw := pairwise_gt_dyadicExps r mStar
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · refine le_trans ?_ (ih (by omega) (by omega))
      rw [dyadicExps_pref_succ r mStar (j + 1) hj]
      have hgt := (List.pairwise_iff_getElem.mp hpw) j (j + 1) (by omega) hj (Nat.lt_succ_self j)
      have hle : 2 ^ ((dyadicExps r mStar)[j + 1] + 1) ≤ 2 ^ (dyadicExps r mStar)[j]'(by omega) :=
        Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_succ, mul_two] at hle
      omega

/-- For a downward-closed boolean predicate on `0, ..., n - 1`, every index below its `countP`
satisfies the predicate. -/
private theorem countP_range_valid_lt {n : ℕ} {valid : ℕ → Bool}
    (hdown : ∀ i j, i ≤ j → valid j = true → valid i = true)
    {j : ℕ} (hj : j < (List.range n).countP valid) : valid j = true := by
  by_contra hfj
  have hs_le : (List.range n).countP valid ≤ n := by
    simpa only [List.length_range] using List.countP_le_length (p := valid) (l := List.range n)
  have hsplit : List.range n = List.range j ++ (List.range (n - j)).map (j + ·) := by
    have hadd := List.range_add (n := j) (m := n - j)
    rwa [Nat.add_sub_cancel' (by omega)] at hadd
  have hzero : ((List.range (n - j)).map (j + ·)).countP valid = 0 :=
    List.countP_eq_zero.mpr fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact fun h => hfj (hdown j (j + y) (by omega) h)
  have hle : (List.range n).countP valid ≤ j := by
    rw [hsplit, List.countP_append, hzero, add_zero]
    simpa only [List.length_range] using List.countP_le_length (p := valid) (l := List.range j)
  omega

/-- Construct the canonical `DyadicSpine` for `mStar < mHi ≤ 2 ^ r`. -/
@[expose] def mkDyadicSpine (r mStar mHi : ℕ) (hm1 : mStar < mHi) (hm2 : mHi ≤ 2 ^ r) :
    DyadicSpine r mStar mHi :=
  let exps := dyadicExps r mStar
  let pref : ℕ → ℕ := fun j => sumTwoPow (exps.take j)
  have hsum_all : sumTwoPow exps = mStar := sumTwoPow_dyadicExps r mStar (by omega)
  let valid : ℕ → Bool := fun j =>
    if h : j < exps.length then decide (mHi ≤ pref (j + 1) + 2 ^ exps[j]) else false
  let s := (List.range exps.length).countP valid
  have hvalid_down : ∀ i j, i ≤ j → valid j = true → valid i = true := by
    intro i j hij hj
    dsimp only [valid] at hj ⊢
    split_ifs at hj with hjl
    rw [dite_eq_left (by omega : i < exps.length), decide_eq_true_eq]
    rw [decide_eq_true_eq] at hj
    exact hj.trans (dyadicExps_right_mono r mStar i j hij hjl)
  have hs_le : s ≤ exps.length := by
    simpa only [List.length_range] using
      List.countP_le_length (p := valid) (l := List.range exps.length)
  { len := s
    exp := fun j => exps[j.val]'(by omega)
    pref := pref
    exp_lt := fun j => mem_dyadicExps_lt (List.getElem_mem _)
    pref_zero := by simp [pref, sumTwoPow]
    pref_succ := fun j => dyadicExps_pref_succ r mStar j.val (lt_of_lt_of_le j.isLt hs_le)
    dvd_pref := fun j => dyadicExps_dvd_pref r mStar j.val (lt_of_lt_of_le j.isLt hs_le)
    mHi_le_sibling := fun j => by
      have hv := countP_range_valid_lt hvalid_down j.isLt
      simpa only [valid, show j.val < exps.length by omega, ↓reduceDIte, decide_eq_true_eq] using hv
    pref_end_le := Nat.le.intro (by
      rw [← sumTwoPow_append, List.take_append_drop, hsum_all] :
        pref s + sumTwoPow (exps.drop s) = mStar)
    pref_end_eq_of_succ := fun hsucc => by
      have hall_valid : ∀ j ∈ List.range exps.length, valid j = true := by
        intro j hj
        rw [List.mem_range] at hj
        have hlast : valid (exps.length - 1) = true := by
          dsimp only [valid]
          rw [dite_eq_left (by omega : exps.length - 1 < exps.length), decide_eq_true_eq]
          have h1 : exps.length - 1 + 1 = exps.length := by omega
          rw [h1, show pref exps.length = mStar by simp [pref, hsum_all], hsucc]
          have : 1 ≤ 2 ^ exps[exps.length - 1]'(by omega) := Nat.one_le_two_pow
          omega
        exact hvalid_down j (exps.length - 1) (by omega) hlast
      have hs_eq : s = exps.length := by
        simpa only [List.length_range] using List.countP_eq_length.mpr hall_valid
      rw [hs_eq]
      simp only [pref, List.take_length, hsum_all] }

/-- Sibling-split expectation along spine block `j`: for any `F` depending on the `j`-th block
`[pref j, pref (j + 1))` and `H` depending on `[pref (j + 1), mHi)`, the expectation under `T`
equals the expander-coupled expectation at level `exp j`. -/
theorem expect_spine_sibling_eq {X : Type} [Fintype X] {bit : X → Bool} (hbit : IsBalancedBit bit)
    {r : ℕ} {V : Type} [Fintype V] (T : Tower X r V)
    {mStar mHi : ℕ} (hmStar : mStar < 2 ^ r) (sp : DyadicSpine r mStar mHi) (j : Fin sp.len)
    (F : BitString (2 ^ sp.exp j) → ℝ) (H : BitString (2 ^ sp.exp j) → ℝ) :
    have : Nonempty X := hbit.nonempty
    let step := towerStepAt T (sp.exp j) (sp.exp_lt j)
    (𝔼 v : V,
        F (sliceBits (projBlocks bit T v) (sp.pref j.val) (2 ^ sp.exp j)) *
        H (sliceBits (projBlocks bit T v) (sp.pref (j.val + 1)) (2 ^ sp.exp j))) =
      𝔼 u : step.V, 𝔼 e : step.D,
        F (projBlocks bit step.prev u) *
        H (projBlocks bit step.prev (step.rotMap.neighbor u e)) := by
  have := hbit.nonempty
  obtain ⟨d, hd⟩ := sp.dvd_pref j
  have hdL : sp.pref j.val = (2 * d) * 2 ^ sp.exp j := by
    rw [hd, pow_succ]
    ring
  have hdR : sp.pref (j.val + 1) = (2 * d + 1) * 2 ^ sp.exp j := by
    rw [sp.pref_succ j, hdL]
    ring
  have hd_bound : (2 * d + 2) * 2 ^ sp.exp j ≤ 2 ^ r := by
    have h1 := sp.sibling_le_two_pow j hmStar
    rw [hdR, Nat.add_mul] at h1
    rw [Nat.add_mul]
    omega
  have hslice v m k (hmk : m = k) (hk : ∀ i : Fin (2 ^ sp.exp j), k + i.val < 2 ^ r) :
      sliceBits (projBlocks bit T v) m (2 ^ sp.exp j) =
        fun i => bit (T.blocks v ⟨k + i.val, hk i⟩) := by
    subst hmk
    exact funext fun i => by simp only [sliceBits, hk i, ↓reduceDIte, projBlocks]
  exact (expect_congr rfl fun v _ => congrArg₂ (· * ·)
    (congrArg F (hslice v _ _ hdL fun i => two_mul_pow_add_lt hd_bound i.isLt))
    (congrArg H (hslice v _ _ hdR fun i => two_mul_add_one_pow_add_lt hd_bound i.isLt))).trans
    (expect_siblingBlocks_eq T (sp.exp j) (sp.exp_lt j) d hd_bound
      (fun a b => F (fun i => bit (a i)) * H (fun i => bit (b i))))

/-- Marginal expectation along spine block `j`: the distribution of `sliceBits (projBlocks bit T v)
(sp.pref j) (2 ^ sp.exp j)` equals `projBlocks bit (towerStepAt T (sp.exp j) _).prev`. -/
theorem expect_spine_block_eq {X : Type} [Fintype X] {bit : X → Bool} (hbit : IsBalancedBit bit)
    {r : ℕ} {V : Type} [Fintype V] (T : Tower X r V)
    {mStar mHi : ℕ} (hmStar : mStar < 2 ^ r) (sp : DyadicSpine r mStar mHi) (j : Fin sp.len)
    (F : BitString (2 ^ sp.exp j) → ℝ) :
    have : Nonempty X := hbit.nonempty
    let step := towerStepAt T (sp.exp j) (sp.exp_lt j)
    (𝔼 v : V, F (sliceBits (projBlocks bit T v) (sp.pref j.val) (2 ^ sp.exp j))) =
      𝔼 u : step.V, F (projBlocks bit step.prev u) := by
  have := hbit.nonempty
  simpa only [mul_one, Fintype.expect_const] using
    expect_spine_sibling_eq hbit T hmStar sp j F (fun _ => 1)

/-! ### Interval execution, preimages, and transition matrices -/

/-- State reached by running `P` from state `u` across the interval `[a, b)` of `x`. -/
@[expose] def stateRun {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (a b : ℕ) (u : Fin w) (x : BitString L) : Fin w :=
  Regular.detRun P.stepAt a (sliceBits x a (b - a)) u

@[simp] theorem stateRun_self {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (a : ℕ) (u : Fin w) (x : BitString L) :
    stateRun P a a u x = u := by
  unfold stateRun
  rw [Nat.sub_self]
  rfl

theorem stateRun_zero_length {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (u : Fin w) (x : BitString L) :
    stateRun P 0 L u x = Regular.detRun P.stepAt 0 x u := by
  unfold stateRun
  rw [Nat.sub_zero, sliceBits_zero_self]

theorem stateRun_zero_length_start {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (x : BitString L) :
    stateRun P 0 L P.start x = P.finalState x := by
  rw [stateRun_zero_length, Regular.detRun_stepAt_eq_finalState]

theorem stateRun_trans {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (u : Fin w) (x : BitString L) :
    stateRun P a c u x = stateRun P b c (stateRun P a b u x) x := by
  have hlist : List.ofFn (sliceBits x a (c - a)) =
      List.ofFn (sliceBits x a (b - a)) ++ List.ofFn (sliceBits x b (c - b)) := by
    refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append]; omega)
      fun i hi _ => ?_
    simp only [List.length_ofFn] at hi
    by_cases hlt : i < b - a
    · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      rfl
    · rw [List.getElem_ofFn, List.getElem_append_right (by simp only [List.length_ofFn]; omega),
        List.getElem_ofFn]
      simp only [sliceBits, List.length_ofFn, show b + (i - (b - a)) = a + i by omega]
  simp only [stateRun, Regular.detRun_eq_foldlIdx, hlist, List.foldlIdx_append, List.length_ofFn,
    Nat.add_sub_cancel' hab]

theorem stateRun_succ {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    {a : ℕ} (ha : a < L) (u : Fin w) (x : BitString L) :
    stateRun P a (a + 1) u x = P.step ⟨a, ha⟩ u (x ⟨a, ha⟩) := by
  have hlist : List.ofFn (sliceBits x a (a + 1 - a)) = [x ⟨a, ha⟩] := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    obtain rfl : i = 0 := by simp only [List.length_ofFn] at hi; omega
    simp [sliceBits, ha]
  simp only [stateRun, Regular.detRun_eq_foldlIdx, hlist, List.foldlIdx_cons, List.foldlIdx_nil,
    ReadOnceProgram.stepAt, dite_eq_left ha]

theorem dependsOnInterval_stateRun {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (a b : ℕ) (u : Fin w) :
    DependsOnInterval a b (fun x => stateRun P a b u x) := fun x y hxy =>
  congrArg (Regular.detRun P.stepAt a · u) <| funext fun i => by
    simp only [sliceBits]
    split_ifs with h
    · exact hxy ⟨a + i.val, h⟩ (Nat.le_add_right a i.val) (by dsimp only; have := i.isLt; omega)
    · rfl

/-- Backward preimage of a subset `S ⊆ Fin w` across `[a, b)` on input `x`. -/
@[expose] def preimage {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (a b : ℕ) (x : BitString L) (S : Finset (Fin w)) : Finset (Fin w) :=
  univ.filter fun u => stateRun P a b u x ∈ S

@[simp] theorem mem_preimage {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (a b : ℕ) (x : BitString L) (S : Finset (Fin w)) (u : Fin w) :
    u ∈ preimage P a b x S ↔ stateRun P a b u x ∈ S := by
  simp [preimage]

theorem preimage_trans {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : BitString L) (S : Finset (Fin w)) :
    preimage P a c x S = preimage P a b x (preimage P b c x S) := by
  ext u
  simp only [mem_preimage, stateRun_trans P hab hbc]

theorem preimage_compl {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (a b : ℕ) (x : BitString L) (S : Finset (Fin w)) :
    preimage P a b x Sᶜ = (preimage P a b x S)ᶜ := by
  ext u
  rw [mem_preimage, Finset.mem_compl, Finset.mem_compl, mem_preimage]

/-- Expected transition matrix of `P` on `[start, start + 2^q)` under a level-`q` INW tower. -/
@[expose] noncomputable def genBlockMat {X : Type} (bit : X → Bool) {q : ℕ} {Vq : Type}
    [Fintype Vq] (Tq : Tower X q Vq) {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (start : ℕ) (u v : Fin w) : ℝ :=
  𝔼 s : Vq, if Regular.detRun P.stepAt start (projBlocks bit Tq s) u = v then 1 else 0

/-- Expected transition matrix of `P` on `[start, start + len)` under uniform bits. -/
@[expose] noncomputable def unifBlockMat {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (start len : ℕ) (u v : Fin w) : ℝ :=
  𝔼 y : BitString len, if Regular.detRun P.stepAt start y u = v then 1 else 0

/-- Row-vector multiplication `μ M` on `Fin w → ℝ`. -/
@[expose] def vecMulMat {w : ℕ} (μ : Fin w → ℝ) (M : Fin w → Fin w → ℝ) : Fin w → ℝ :=
  fun v => ∑ u : Fin w, μ u * M u v

/-- Indicator vector `1_S : Fin w → ℝ`. -/
@[expose] def indVec {w : ℕ} (S : Finset (Fin w)) : Fin w → ℝ :=
  fun u => if u ∈ S then 1 else 0

/-- Centered indicator vector `1_S - (|S| / w) * 1 : Fin w → ℝ`. -/
@[expose] noncomputable def centeredInd {w : ℕ} (S : Finset (Fin w)) : Fin w → ℝ :=
  fun u => indVec S u - (#S : ℝ) / w

theorem sum_centeredInd {w : ℕ} (hw : 0 < w) (S : Finset (Fin w)) :
    ∑ u : Fin w, centeredInd S u = 0 := by
  simpa only [centeredInd, indVec, Fintype.card_fin] using
    @Fintype.sum_boole_mem_sub_card_div_card (Fin w) _ _ ⟨⟨0, hw⟩⟩ S

theorem sum_sq_centeredInd {w : ℕ} (hw : 0 < w) (S : Finset (Fin w)) :
    ∑ u : Fin w, centeredInd S u ^ 2 = (#S : ℝ) - (#S : ℝ) ^ 2 / w := by
  simpa only [centeredInd, indVec, Fintype.card_fin] using
    @Fintype.sum_sq_boole_mem_sub_card_div_card (Fin w) _ _ ⟨⟨0, hw⟩⟩ S

theorem sum_sq_centeredInd_le {w : ℕ} (hw : 0 < w) (S : Finset (Fin w)) :
    ∑ u : Fin w, centeredInd S u ^ 2 ≤ (w : ℝ) / 4 := by
  simpa only [centeredInd, indVec, Fintype.card_fin] using
    @Fintype.sum_sq_boole_mem_sub_card_div_card_le (Fin w) _ _ ⟨⟨0, hw⟩⟩ S

/-- Evolution of the row-vector distribution `μ_j` along the spine blocks of `sp`. -/
@[expose] noncomputable def spineDist {X : Type} [Fintype X] (bit : X → Bool)
    (hbit : IsBalancedBit bit) {r : ℕ} {V : Type} [Fintype V] (T : Tower X r V)
    {w : ℕ} (P : ReadOnceProgram (2 ^ r) (Fin w) Bool)
    {mStar mHi : ℕ} (sp : DyadicSpine r mStar mHi) (v₀ : Fin w) : ℕ → Fin w → ℝ
  | 0 => fun u => if u = v₀ then 1 else 0
  | j + 1 =>
      if h : j < sp.len then
        haveI : Nonempty X := hbit.nonempty
        let step := towerStepAt T (sp.exp ⟨j, h⟩) (sp.exp_lt ⟨j, h⟩)
        vecMulMat (spineDist bit hbit T P sp v₀ j) (genBlockMat bit step.prev P (sp.pref j))
      else
        spineDist bit hbit T P sp v₀ j

theorem spineDist_nonneg {X : Type} [Fintype X] {bit : X → Bool} (hbit : IsBalancedBit bit)
    {r : ℕ} {V : Type} [Fintype V] (T : Tower X r V)
    {w : ℕ} (P : ReadOnceProgram (2 ^ r) (Fin w) Bool)
    {mStar mHi : ℕ} (sp : DyadicSpine r mStar mHi) (v₀ : Fin w) :
    ∀ j u, 0 ≤ spineDist bit hbit T P sp v₀ j u
  | 0, u => by
    simp only [spineDist]
    split_ifs <;> norm_num
  | j + 1, u => by
      simp only [spineDist]
      split_ifs with h
      · exact sum_nonneg fun z _ => mul_nonneg (spineDist_nonneg hbit T P sp v₀ j z)
          (expect_nonneg fun _ _ => by split_ifs <;> norm_num)
      · exact spineDist_nonneg hbit T P sp v₀ j u

theorem sum_spineDist {X : Type} [Fintype X] {bit : X → Bool} (hbit : IsBalancedBit bit)
    {r : ℕ} {V : Type} [Fintype V] (T : Tower X r V)
    {w : ℕ} (P : ReadOnceProgram (2 ^ r) (Fin w) Bool)
    {mStar mHi : ℕ} (sp : DyadicSpine r mStar mHi) (v₀ : Fin w) :
    ∀ j, ∑ u : Fin w, spineDist bit hbit T P sp v₀ j u = 1
  | 0 => by simp [spineDist]
  | j + 1 => by
      simp only [spineDist]
      split_ifs with h
      · have : Nonempty X := hbit.nonempty
        simp only [vecMulMat]
        rw [sum_comm]
        have hrow (z : Fin w) :
            ∑ u : Fin w, genBlockMat bit (towerStepAt T (sp.exp ⟨j, h⟩) (sp.exp_lt ⟨j, h⟩)).prev
              P (sp.pref j) z u = 1 := by
          simp only [genBlockMat, ← expect_sum_comm, sum_ite_eq, mem_univ, ↓reduceIte,
            Fintype.expect_const]
        simp_rw [← mul_sum, hrow, mul_one]
        exact sum_spineDist hbit T P sp v₀ j
      · exact sum_spineDist hbit T P sp v₀ j

/-! ### Backward martingale telescoping and exact weight bound -/

/-- Half-difference `Δ_{t, v} = (p^{(t+1)}(δ_{t,0}(v)) - p^{(t+1)}(δ_{t,1}(v))) / 2`. -/
@[expose] noncomputable def deltaVal {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (t : Fin L) (v : Fin w) : ℝ :=
  (Regular.valAt P (t.val + 1) (P.step t v false) -
    Regular.valAt P (t.val + 1) (P.step t v true)) / 2

/-- **Pointwise backward martingale telescoping**: for every program `P`, start state
`v₀`, and input `x`,
`1[accept(st(0, L, v₀, x))] - valAt P 0 v₀ = ∑_t ∑_v Δ_{t, v} 1[st(0, t, v₀, x) = v] (-1)^{x_t}`.
-/
theorem eval_sub_valAt_eq_sum {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (v₀ : Fin w) (x : BitString L) :
    (if P.accept (stateRun P 0 L v₀ x) then (1 : ℝ) else 0) - Regular.valAt P 0 v₀ =
      ∑ t : Fin L, ∑ v : Fin w,
        deltaVal P t v * (if stateRun P 0 t.val v₀ x = v then 1 else 0) *
          (if x t then -1 else 1) := by
  have hstep (t : Fin L) :
      Regular.valAt P (t.val + 1) (stateRun P 0 (t.val + 1) v₀ x) -
        Regular.valAt P t.val (stateRun P 0 t.val v₀ x) =
      ∑ v : Fin w, deltaVal P t v * (if stateRun P 0 t.val v₀ x = v then 1 else 0) *
          (if x t then -1 else 1) := by
    set u := stateRun P 0 t.val v₀ x
    have hnext : stateRun P 0 (t.val + 1) v₀ x = P.step t u (x t) := by
      rw [stateRun_trans P (Nat.zero_le t.val) (Nat.le_succ t.val), stateRun_succ P t.isLt]
    have hval_u : Regular.valAt P t.val u =
        (Regular.valAt P (t.val + 1) (P.step t u false) +
          Regular.valAt P (t.val + 1) (P.step t u true)) / 2 := by
      rw [Regular.valAt, show L - t.val = (L - (t.val + 1)) + 1 by omega, Regular.avgRun]
      simp only [ReadOnceProgram.stepAt, dite_eq_left t.isLt, Regular.valAt]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, hnext, hval_u, deltaVal]
    cases x t <;> simp <;> ring
  have htel := (Finset.sum_range_sub (fun k => Regular.valAt P k (stateRun P 0 k v₀ x)) L).symm
  rw [← Fin.sum_univ_eq_sum_range] at htel
  simpa only [Regular.valAt, Nat.sub_self, Regular.avgRun, stateRun_self] using
    htel.trans (sum_congr rfl fun t _ => hstep t)

/-- **Sharp BRRY weight bound**: for every regular ROBP `P` with accepting set
`A = {v | P.accept v = true}`,
`∑ t, ∑ v, |Δ_{t, v}| ≤ |A| * (w - |A|)` (since `∑ |Δ_{t, v}| = Regular.totalWeight P / 2`). -/
theorem sum_abs_deltaVal_le {L w : ℕ} {P : ReadOnceProgram L (Fin w) Bool}
    (hreg : P.IsRegular) :
    let A := univ.filter fun v : Fin w => P.accept v = true
    ∑ t : Fin L, ∑ v : Fin w, |deltaVal P t v| ≤
      (#A : ℝ) * ((w : ℝ) - #A) := by
  intro A
  have heq : ∑ t : Fin L, ∑ v : Fin w, |deltaVal P t v| = Regular.totalWeight P / 2 := by
    sum_ring [Regular.totalWeight_eq, deltaVal, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [heq, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ (2 : ℝ), ← mul_assoc]
  exact Regular.totalWeight_le_two_mul_card hreg

/-! ### Spine Replacement implies decoupling and two-sided PRG fooling -/

/-- **Spine Replacement property `SR(w, ClassPred, r, lam, C)`**: for every balanced
projection `bit : X → Bool`, every `r`-level INW tower `T` with spectral expansion `≤ lam`,
every `P` in `ClassPred` of length `2 ^ r`, every `0 < mStar < mHi ≤ 2 ^ r`, every `v₀`, `S₀`,
and every `[-1, 1]`-valued function `h` depending only on `[mStar, mHi)`, replacing the prefix
`[0, sp.pref sp.len)` by the independent spine distribution `spineDist` changes
`𝔼_{G_r}[1[st(0, mStar, v₀, x) ∈ S₀] · h(x)]` by at most `C * lam`. -/
@[expose] def SpineReplacement (w : ℕ)
    (ClassPred : ∀ {L}, ReadOnceProgram L (Fin w) Bool → Prop)
    (r : ℕ) (lam C : ℝ) : Prop :=
  ∀ {X V : Type} [Fintype X] [Fintype V] [Nonempty V]
    (bit : X → Bool) (hbit : IsBalancedBit bit)
    (T : Tower X r V), T.AllSpectralLe lam →
    ∀ (P : ReadOnceProgram (2 ^ r) (Fin w) Bool), ClassPred P →
    ∀ (mStar mHi : ℕ), 0 < mStar → ∀ (hm1 : mStar < mHi) (hm2 : mHi ≤ 2 ^ r)
      (v₀ : Fin w) (S₀ : Finset (Fin w)) (h : BitString (2 ^ r) → ℝ),
      DependsOnInterval mStar mHi h → (∀ x, |h x| ≤ 1) →
      let sp := mkDyadicSpine r mStar mHi hm1 hm2
      let μs := spineDist bit hbit T P sp v₀ sp.len
      |𝔼 v : V,
          ((if stateRun P 0 mStar v₀ (projBlocks bit T v) ∈ S₀ then (1 : ℝ) else 0) -
            ∑ u : Fin w, μs u *
              (if stateRun P (sp.pref sp.len) mStar u (projBlocks bit T v) ∈ S₀ then 1 else 0)) *
          h (projBlocks bit T v)| ≤ C * lam

/-- Conditional intermediate step (not an unconditional PRG bound): assuming
`SpineReplacement w ClassPred r lam C`, derives single-bit decoupling at every step `t`. -/
theorem abs_expect_state_mul_bit_le_of_spineReplacement {w r : ℕ}
    {ClassPred : ∀ {L}, ReadOnceProgram L (Fin w) Bool → Prop}
    {lam C : ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hSR : SpineReplacement w ClassPred r lam C)
    {X V : Type} [Fintype X] [Fintype V] [Nonempty V]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (hT : T.AllSpectralLe lam)
    (P : ReadOnceProgram (2 ^ r) (Fin w) Bool) (hP : ClassPred P)
    (t : Fin (2 ^ r)) (v₀ u : Fin w) :
    |𝔼 v : V,
        (if stateRun P 0 t.val v₀ (projBlocks bit T v) = u then (1 : ℝ) else 0) *
        (if projBlocks bit T v t then -1 else 1)| ≤ C * lam := by
  by_cases ht0 : t.val = 0
  · simp_rw [ht0, stateRun_self]
    rw [← mul_expect, expect_pmOne_singleBit hbit T t, mul_zero, abs_zero]
    exact mul_nonneg hC hlam
  · let h : BitString (2 ^ r) → ℝ := fun x => if x t then -1 else 1
    have hinst := hSR bit hbit T hT P hP t.val (t.val + 1) (Nat.pos_of_ne_zero ht0)
      (Nat.lt_succ_self _) t.isLt v₀ {u} h
      (fun x y hxy => by dsimp only [h]; rw [hxy t le_rfl (Nat.lt_succ_self _)])
      (fun x => by dsimp only [h]; cases x t <;> norm_num)
    dsimp only at hinst
    set sp := mkDyadicSpine r t.val (t.val + 1) (Nat.lt_succ_self _) t.isLt
    have hpref : sp.pref sp.len = t.val := sp.pref_end_eq_of_succ rfl
    have hconst (v : V) :
        ∑ z : Fin w, spineDist bit hbit T P sp v₀ sp.len z *
          (if stateRun P (sp.pref sp.len) t.val z (projBlocks bit T v) ∈ ({u} : Finset (Fin w))
            then (1 : ℝ) else 0) =
        spineDist bit hbit T P sp v₀ sp.len u := by
      simp [hpref]
    simp_rw [hconst, mem_singleton, sub_mul] at hinst
    rwa [expect_sub_distrib, ← mul_expect, expect_pmOne_singleBit hbit T t, mul_zero, sub_zero]
      at hinst

/-- Pad a length-`n` ROBP into `[a, a + n) ⊆ [0, L)` with identity layers outside `[a, a + n)`. -/
@[expose] def padProgram {n L w : ℕ} (P : ReadOnceProgram n (Fin w) Bool) (a : ℕ) :
    ReadOnceProgram L (Fin w) Bool where
  start := P.start
  step t u b := if h : a ≤ t.val ∧ t.val - a < n then P.step ⟨t.val - a, h.2⟩ u b else u
  accept := P.accept

theorem padProgram_isPermutation {n L w : ℕ} {P : ReadOnceProgram n (Fin w) Bool}
    (hP : P.IsPermutation) (a : ℕ) : (padProgram (L := L) P a).IsPermutation := by
  intro t b
  dsimp only [padProgram]
  split_ifs with h
  · exact hP ⟨t.val - a, h.2⟩ b
  · exact Function.bijective_id

theorem padProgram_isRegular {n L w : ℕ} {P : ReadOnceProgram n (Fin w) Bool}
    (hP : P.IsRegular) (a : ℕ) : (padProgram (L := L) P a).IsRegular := by
  intro t v
  dsimp only [padProgram]
  split_ifs with h
  · exact hP ⟨t.val - a, h.2⟩ v
  · simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton]

private theorem stateRun_eq_self_of_step_id {L w : ℕ} {P : ReadOnceProgram L (Fin w) Bool}
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (hid : ∀ (t : Fin L) (z : Fin w) (c : Bool), a ≤ t.val → t.val < b → P.step t z c = z)
    (u : Fin w) (x : BitString L) : stateRun P a b u x = u := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    exact stateRun_self P 0 u x
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact stateRun_self P (b + 1) u x
    · rw [stateRun_trans P (Nat.le_of_lt_succ hlt) (Nat.le_succ b),
        ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hb)
          (fun t z c ha ht => hid t z c ha (Nat.lt_succ_of_lt ht)),
        stateRun_succ P hb, hid ⟨b, hb⟩ u (x ⟨b, hb⟩) (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self b)]

theorem stateRun_padProgram {n L w : ℕ} (P : ReadOnceProgram n (Fin w) Bool)
    {a : ℕ} (ha : a + n ≤ L) (u : Fin w) (x : BitString L) :
    stateRun (padProgram (L := L) P a) 0 L u x =
      Regular.detRun P.stepAt 0 (sliceBits x a n) u := by
  have hpre : stateRun (padProgram (L := L) P a) 0 a u x = u :=
    stateRun_eq_self_of_step_id (Nat.zero_le a) (by omega)
      (fun t z c _ ht => by simp [padProgram, show ¬ a ≤ t.val by omega]) u x
  have hmid : ∀ (k : ℕ) (hk : k ≤ n),
      stateRun (padProgram (L := L) P a) a (a + k) u x =
        Regular.detRun P.stepAt 0 (sliceBits x a k) u := by
    intro k
    induction k with
    | zero => exact fun _ => by simp
    | succ k ih =>
      intro hk
      rw [show a + (k + 1) = (a + k) + 1 by omega,
        stateRun_trans _ (Nat.le_add_right a k) (Nat.le_succ _),
        ih (by omega), stateRun_succ _ (by omega)]
      simp only [padProgram,
        dite_eq_left (⟨Nat.le_add_right a k, by omega⟩ : a ≤ a + k ∧ a + k - a < n),
        show (⟨a + k - a, by omega⟩ : Fin n) = ⟨k, by omega⟩ from
          Fin.ext (Nat.add_sub_cancel_left a k),
        Regular.detRun_eq_foldlIdx, ofFn_sliceBits_succ x a k (by omega),
        List.foldlIdx_append, List.length_ofFn, Nat.zero_add, List.foldlIdx_cons,
        List.foldlIdx_nil, ReadOnceProgram.stepAt, dite_eq_left (by omega : k < n)]
  have hpost (z : Fin w) : stateRun (padProgram (L := L) P a) (a + n) L z x = z :=
    stateRun_eq_self_of_step_id ha le_rfl
      (fun t s c ht _ => by simp [padProgram, show ¬ (a ≤ t.val ∧ t.val - a < n) by omega]) z x
  rw [stateRun_trans _ (Nat.zero_le (a + n)) ha,
    stateRun_trans _ (Nat.zero_le a) (Nat.le_add_right a n),
    hpre, hmid n le_rfl, hpost]

theorem valAt_padProgram_zero {n L w : ℕ} (P : ReadOnceProgram n (Fin w) Bool)
    {a : ℕ} (ha : a + n ≤ L) (u : Fin w) :
    Regular.valAt (padProgram (L := L) P a) 0 u = Regular.valAt P 0 u := by
  simp only [Regular.valAt, Nat.sub_zero, ← Regular.expect_detRun_eq_avgRun]
  have h1 (x : BitString L) :
      (if (padProgram (L := L) P a).accept (Regular.detRun (padProgram (L := L) P a).stepAt 0 x u)
          then (1 : ℝ) else 0) =
        (if P.accept (Regular.detRun P.stepAt 0 (sliceBits x a n) u) then 1 else 0) := by
    rw [← stateRun_zero_length, stateRun_padProgram P ha]
    rfl
  simp_rw [h1]
  let e : BitString L ≃ BitString n × BitString (L - n) :=
    { toFun := fun x =>
        (sliceBits x a n, fun j =>
          if h : j.val < a then x ⟨j.val, by omega⟩ else x ⟨j.val + n, by omega⟩)
      invFun := fun p i =>
        if h1 : i.val < a then p.2 ⟨i.val, by omega⟩
        else if h2 : i.val < a + n then p.1 ⟨i.val - a, by omega⟩
        else p.2 ⟨i.val - n, by omega⟩
      left_inv := fun x => funext fun i => by
        have := i.isLt
        dsimp only [sliceBits]
        split_ifs <;> first | exact congrArg x (Fin.ext (by grind)) | grind
      right_inv := fun p => Prod.ext
        (funext fun i => by
          have := i.isLt
          dsimp only [sliceBits]
          split_ifs <;> first | exact congrArg p.1 (Fin.ext (by grind)) | grind)
        (funext fun j => by
          have := j.isLt
          dsimp only
          split_ifs <;> first | exact congrArg p.2 (Fin.ext (by grind)) | grind) }
  rw [← Fintype.expect_equiv e.symm
      (fun p => if P.accept (Regular.detRun P.stepAt 0 p.1 u) then (1 : ℝ) else 0)
      (fun x => if P.accept (Regular.detRun P.stepAt 0 (sliceBits x a n) u) then 1 else 0)
      (fun p => by
        have hs : sliceBits (e.symm p) a n = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
        rw [hs])]
  exact Fintype.expect_comp_fst
    (fun y => if P.accept (Regular.detRun P.stepAt 0 y u) then (1 : ℝ) else 0)

/-- Conditional intermediate step (not an unconditional PRG bound): assuming
`SpineReplacement w ClassPred r lam C` and that `ClassPred` implies `IsRegular` and is closed under
identity padding, derives two-sided PRG fooling on any contiguous subinterval `[a, a + n) ⊆
[0, 2 ^ r)` and initial distribution `μ₀ ∈ Δ(Fin w)` with error `|A| (w - |A|) C lam`. -/
theorem abs_expect_eval_sub_le_of_spineReplacement {w r : ℕ}
    {ClassPred : ∀ {L}, ReadOnceProgram L (Fin w) Bool → Prop}
    (hReg : ∀ {L} {P : ReadOnceProgram L (Fin w) Bool}, ClassPred P → P.IsRegular)
    (hPad : ∀ {n L} {P : ReadOnceProgram n (Fin w) Bool} (a : ℕ),
      ClassPred P → ClassPred (padProgram (L := L) P a))
    {lam C : ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hSR : SpineReplacement w ClassPred r lam C)
    {X V : Type} [Fintype X] [Fintype V] [Nonempty V]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (hT : T.AllSpectralLe lam)
    {n : ℕ} (P : ReadOnceProgram n (Fin w) Bool) (hP : ClassPred P)
    (a : ℕ) (ha : a + n ≤ 2 ^ r)
    (μ₀ : Fin w → ℝ) (hμ0 : ∀ u, 0 ≤ μ₀ u) (hμ1 : ∑ u, μ₀ u = 1) :
    let A := univ.filter fun v : Fin w => P.accept v = true
    |(𝔼 v : V, ∑ u : Fin w, μ₀ u *
          (if P.accept (Regular.detRun P.stepAt 0 (sliceBits (projBlocks bit T v) a n) u)
            then (1 : ℝ) else 0)) -
      (𝔼 x : BitString n, ∑ u : Fin w, μ₀ u *
          (if P.accept (Regular.detRun P.stepAt 0 x u) then (1 : ℝ) else 0))| ≤
      (#A : ℝ) * ((w : ℝ) - #A) * C * lam := by
  intro A
  let P' : ReadOnceProgram (2 ^ r) (Fin w) Bool := padProgram P a
  have hP' : ClassPred P' := hPad a hP
  have hsingle (u : Fin w) :
      |(𝔼 v : V, if P.accept (Regular.detRun P.stepAt 0 (sliceBits (projBlocks bit T v) a n) u)
            then (1 : ℝ) else 0) -
        (𝔼 x : BitString n, if P.accept (Regular.detRun P.stepAt 0 x u) then (1 : ℝ) else 0)| ≤
        (#A : ℝ) * ((w : ℝ) - #A) * C * lam := by
    have h1 (v : V) :
        (if P.accept (Regular.detRun P.stepAt 0 (sliceBits (projBlocks bit T v) a n) u)
            then (1 : ℝ) else 0) =
        (if P'.accept (stateRun P' 0 (2 ^ r) u (projBlocks bit T v)) then (1 : ℝ) else 0) :=
      congrArg (fun s => if P.accept s then (1 : ℝ) else 0) (stateRun_padProgram P ha u _).symm
    have h2 :
        (𝔼 x : BitString n, if P.accept (Regular.detRun P.stepAt 0 x u) then (1 : ℝ) else 0) =
        Regular.valAt P' 0 u := by
      rw [valAt_padProgram_zero P ha u, Regular.valAt, Nat.sub_zero,
        ← Regular.expect_detRun_eq_avgRun]
    simp_rw [h1]
    rw [h2, ← Fintype.expect_const (ι := V) (Regular.valAt P' 0 u), ← expect_sub_distrib]
    simp_rw [eval_sub_valAt_eq_sum P' u]
    rw [expect_sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (g := fun t => ∑ z : Fin w, |deltaVal P' t z| * (C * lam)) fun t _ => ?_).trans
        ?_)
    · rw [expect_sum_comm]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      simp_rw [mul_assoc, ← mul_expect]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_expect_state_mul_bit_le_of_spineReplacement hlam hC hSR hbit T hT P' hP' t u z)
        (abs_nonneg _)
    · simp_rw [← sum_mul]
      rw [mul_assoc _ C lam]
      exact mul_le_mul_of_nonneg_right (sum_abs_deltaVal_le (hReg hP')) (mul_nonneg hC hlam)
  rw [expect_sum_comm, expect_sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (g := fun u => μ₀ u * ((#A : ℝ) * ((w : ℝ) - #A) * C * lam))
      fun u _ => ?_).trans_eq ?_)
  · rw [← mul_expect, ← mul_expect, ← mul_sub, abs_mul, abs_of_nonneg (hμ0 u)]
    exact mul_le_mul_of_nonneg_left (hsingle u) (hμ0 u)
  · rw [← sum_mul, hμ1, one_mul]

/-- Slice sub-program of length `len` reading `P.stepAt (start + i)`. -/
@[expose] def sliceProgram {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (start len : ℕ) (startState : Fin w) (acc : Fin w → Bool) :
    ReadOnceProgram len (Fin w) Bool where
  start := startState
  step i s b := P.stepAt (start + i.val) s b
  accept := acc

theorem sliceProgram_isPermutation {L w : ℕ} {P : ReadOnceProgram L (Fin w) Bool}
    (hP : P.IsPermutation) (start len : ℕ) (startState : Fin w) (acc : Fin w → Bool) :
    (sliceProgram P start len startState acc).IsPermutation := by
  intro i b
  dsimp only [sliceProgram, ReadOnceProgram.stepAt]
  split_ifs with h
  · exact hP ⟨start + i.val, h⟩ b
  · exact Function.bijective_id

theorem sliceProgram_isRegular {L w : ℕ} {P : ReadOnceProgram L (Fin w) Bool}
    (hP : P.IsRegular) (start len : ℕ) (startState : Fin w) (acc : Fin w → Bool) :
    (sliceProgram P start len startState acc).IsRegular := by
  intro i v
  dsimp only [sliceProgram, ReadOnceProgram.stepAt]
  split_ifs with h
  · exact hP ⟨start + i.val, h⟩ v
  · simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton]

/-- Conditional intermediate step (not an unconditional PRG bound): assuming
`SpineReplacement w ClassPred q lam C`, derives the entrywise transition-matrix error bound
(`|A| = 1`, factor `w - 1`). -/
theorem abs_genBlockMat_sub_unifBlockMat_le_of_spineReplacement {w q : ℕ}
    {ClassPred : ∀ {L}, ReadOnceProgram L (Fin w) Bool → Prop}
    (hReg : ∀ {L} {P : ReadOnceProgram L (Fin w) Bool}, ClassPred P → P.IsRegular)
    (hPad : ∀ {n L} {P : ReadOnceProgram n (Fin w) Bool} (a : ℕ),
      ClassPred P → ClassPred (padProgram (L := L) P a))
    (hSlice : ∀ {L} {P : ReadOnceProgram L (Fin w) Bool} (start len : ℕ)
      (st : Fin w) (acc : Fin w → Bool),
      ClassPred P → ClassPred (sliceProgram P start len st acc))
    {lam C : ℝ} (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hSR : SpineReplacement w ClassPred q lam C)
    {X Vq : Type} [Fintype X] [Fintype Vq] [Nonempty Vq]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (Tq : Tower X q Vq) (hTq : Tq.AllSpectralLe lam)
    {L : ℕ} (P : ReadOnceProgram L (Fin w) Bool) (hP : ClassPred P)
    (start : ℕ) (u v : Fin w) :
    |genBlockMat bit Tq P start u v - unifBlockMat P start (2 ^ q) u v| ≤
      ((w : ℝ) - 1) * C * lam := by
  let Pblk : ReadOnceProgram (2 ^ q) (Fin w) Bool :=
    sliceProgram P start (2 ^ q) u (fun s => decide (s = v))
  have hrun (y : BitString (2 ^ q)) (z : Fin w) :
      Regular.detRun Pblk.stepAt 0 y z = Regular.detRun P.stepAt start y z := by
    have haux : ∀ (m t : ℕ), t + m ≤ 2 ^ q → ∀ (y : BitString m) (z : Fin w),
        Regular.detRun Pblk.stepAt t y z = Regular.detRun P.stepAt (start + t) y z := by
      intro m
      induction m with
      | zero => exact fun _ _ _ _ => rfl
      | succ m ih =>
        intro t hm y z
        have hstep_eq : Pblk.stepAt t z (y 0) = P.stepAt (start + t) z (y 0) := by
          simp only [ReadOnceProgram.stepAt, dite_eq_left (by omega : t < 2 ^ q), Pblk,
            sliceProgram]
        rw [Regular.detRun, Regular.detRun, hstep_eq]
        simpa only [Nat.add_assoc] using ih (t + 1) (by omega) (Fin.tail y) _
    simpa only [add_zero] using haux (2 ^ q) 0 (by omega) y z
  have h := abs_expect_eval_sub_le_of_spineReplacement hReg hPad hlam hC hSR hbit Tq hTq
    Pblk (hSlice start (2 ^ q) u (fun s => decide (s = v)) hP) 0 (by simp)
    (fun z => if z = u then 1 else 0) (fun z => by split_ifs <;> norm_num) (by simp)
  have hA : (univ.filter fun s : Fin w => Pblk.accept s = true) = {v} := by
    ext s
    simp [Pblk, sliceProgram]
  simp only [hA, card_singleton, Nat.cast_one, one_mul, sliceBits_zero_self, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, hrun] at h
  simpa only [genBlockMat, unifBlockMat, Pblk, sliceProgram, decide_eq_true_eq] using h

end Cslib.Crypto.PRG.RegularWidth4INW
