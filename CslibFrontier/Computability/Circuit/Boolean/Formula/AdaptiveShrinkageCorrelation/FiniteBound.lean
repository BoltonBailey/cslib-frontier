/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.SiblingClean
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.KaneWilliamsB
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.AdaptiveTree
import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.PolishCounting
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Probability.SmallBias.Correlation
import Mathlib.Tactic.Ring

/-!
# Finite-parameter adaptive-shrinkage correlation bound on `kaneWilliamsB`

This module combines the adaptive heavy-variable restriction tree and its two finite-tree
supermartingales (`AdaptiveTree`), prefix-free Polish formula counting (`PolishCounting`), and the
small-bias Johnson list-decoding bound (`Probability.SmallBias.Correlation`) to prove the
explicit-parameter Komargodski–Raz average-case correlation upper bound for `DMFormula` on the
Kane–Williams parity-block function `kaneWilliamsB` [KomargodskiRaz2013], [KaneWilliams2016].

## Main results

* `Cslib.Circuits.Boolean.card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage`: finite-parameter
  adaptive-shrinkage correlation upper bound on `kaneWilliamsB` [KomargodskiRaz2013].

## Implementation notes

* Helper `blockCoords k ℓ j` names the coordinate finset of the `j`-th parity block,
  `zeroOn S y` zeroes out a chosen set of block-representative coordinates in a cylinder basepoint,
  and `agreeIndicator` encapsulates the pointwise agreement indicator between a prefix-substituted
  formula and `kaneWilliamsB`.
* For each message `x`, the formula `substPrefix x F` is driven through `adaptiveExpect`; terminal
  leaves that both shrink to leaf size `≤ L_T` and preserve at least one live variable per block
  project to `k`-variable formulas `projectBlocks σ z' F_T` whose correlation with shifted rows is
  controlled outside the Johnson bad-message set `BadX`.

## References

* [KaneWilliams2016]
* [KomargodskiRaz2013]
-/

public section

namespace Cslib.Circuits.Boolean

open BitString Finset Function Probability
open Cslib.Circuits.Boolean.AdaptiveShrinkage
open Cslib.Circuits.Boolean.WeightedThreshold
open Cslib.Circuits.Formula.Hastad

/-! ### Formula projections and cylinder decomposition -/

/-- Replace each literal `(i, pos)` by `f i pos`, preserving constants and gates. -/
private def substLit {n m : ℕ} (f : Fin n → Bool → DMFormula m) : DMFormula n → DMFormula m
  | .const c => .const c
  | .lit i pos => f i pos
  | .and A B => .and (substLit f A) (substLit f B)
  | .or A B => .or (substLit f A) (substLit f B)

private theorem leafSize_substLit_le {n m : ℕ} {f : Fin n → Bool → DMFormula m}
    (hf : ∀ i pos, (f i pos).leafSize ≤ 1) :
    ∀ F : DMFormula n, (substLit f F).leafSize ≤ F.leafSize
  | .const _ => le_rfl
  | .lit i pos => hf i pos
  | .and A B | .or A B =>
      Nat.add_le_add (leafSize_substLit_le hf A) (leafSize_substLit_le hf B)

private theorem eval_substLit {n m : ℕ} {f : Fin n → Bool → DMFormula m}
    {u : BitString m} {w : BitString n}
    (hf : ∀ i pos, (f i pos).eval u = (w i != pos)) :
    ∀ F : DMFormula n, (substLit f F).eval u = F.eval w
  | .const _ => rfl
  | .lit i pos => hf i pos
  | .and A B => congrArg₂ (· && ·) (eval_substLit hf A) (eval_substLit hf B)
  | .or A B => congrArg₂ (· || ·) (eval_substLit hf A) (eval_substLit hf B)

/-- Substitute the first `n` prefix inputs `x : BitString n` into a `DMFormula (n + m)`. -/
private def substPrefix {n m : ℕ} (x : BitString n) : DMFormula (n + m) → DMFormula m :=
  substLit fun i pos =>
    Fin.addCases (m := n) (n := m) (motive := fun _ => DMFormula m)
      (fun a => .const (x a != pos)) (fun b => .lit b pos) i

private theorem leafSize_substPrefix_le {n m : ℕ} (x : BitString n) (F : DMFormula (n + m)) :
    (substPrefix x F).leafSize ≤ F.leafSize :=
  leafSize_substLit_le (fun i _ => by induction i using Fin.addCases <;> simp) F

private theorem eval_substPrefix {n m : ℕ} (x : BitString n) (F : DMFormula (n + m))
    (y : BitString m) :
    (substPrefix x F).eval y = F.eval (Fin.appendEquiv n m (x, y)) :=
  eval_substLit (fun i _ => by induction i using Fin.addCases <;> simp [Fin.appendEquiv]) F

/-- Embed block index `j` at its selected representative slot `σ j` in `Fin (k * ℓ)`. -/
private def blockEmb {k ℓ : ℕ} (σ : Fin k → Fin ℓ) (j : Fin k) : Fin (k * ℓ) :=
  finProdFinEquiv (j, σ j)

private theorem blockEmb_injective {k ℓ : ℕ} (σ : Fin k → Fin ℓ) :
    Function.Injective (blockEmb σ) :=
  fun _ _ h => (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1

/-- Restrict a `(k * ℓ)`-variable NNF formula to the `k` block-representative coordinates
`j ↦ finProdFinEquiv (j, σ j)`, substituting `z'` on all other coordinates. -/
private def projectBlocks {k ℓ : ℕ} (σ : Fin k → Fin ℓ) (z' : BitString (k * ℓ)) :
    DMFormula (k * ℓ) → DMFormula k :=
  substLit fun idx pos =>
    let jt := finProdFinEquiv.symm idx
    if jt.2 = σ jt.1 then .lit jt.1 pos else .const (z' idx != pos)

private theorem leafSize_projectBlocks_le {k ℓ : ℕ} (σ : Fin k → Fin ℓ) (z' : BitString (k * ℓ))
    (F : DMFormula (k * ℓ)) :
    (projectBlocks σ z' F).leafSize ≤ F.leafSize :=
  leafSize_substLit_le (fun _ _ => by
    dsimp only
    split_ifs <;> [exact le_rfl; exact Nat.zero_le 1]) F

private theorem eval_projectBlocks {k ℓ : ℕ} (σ : Fin k → Fin ℓ) (z' : BitString (k * ℓ))
    (F : DMFormula (k * ℓ)) (u : BitString k) :
    (projectBlocks σ z' F).eval u = F.eval (embedUpdate (blockEmb σ) z' u) :=
  eval_substLit (fun idx pos => by
    obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective idx
    simp only [Equiv.symm_apply_apply]
    split_ifs with h
    · subst h
      exact congrArg (· != pos) (embedUpdate_emb (blockEmb_injective σ) z' u j).symm
    · rw [embedUpdate_of_notMem z' u fun hm =>
        let ⟨_, _, heq⟩ := mem_image.mp hm
        let ⟨h1, h2⟩ := Prod.mk.inj (finProdFinEquiv.injective heq)
        h (h1 ▸ h2.symm)]
      rfl) F

private theorem appendEquiv_embedUpdate {n k ℓ : ℕ} (σ : Fin k → Fin ℓ)
    (x : BitString n) (z' : BitString (k * ℓ)) (u : BitString k) :
    Fin.appendEquiv n (k * ℓ) (x, embedUpdate (blockEmb σ) z' u) =
      embedUpdate (kaneWilliamsLiveVar n k ℓ σ) (Fin.appendEquiv n (k * ℓ) (x, z')) u := by
  funext idx
  induction idx using Fin.addCases with
  | left a =>
    rw [embedUpdate_of_notMem _ _ fun h =>
      let ⟨j, _, hj⟩ := mem_image.mp h
      kaneWilliamsMessageIndex_ne_blockVar n k ℓ a j (σ j) hj.symm]
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left]
  | right b =>
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_right]
    by_cases hb : b ∈ Finset.univ.image (blockEmb σ)
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      rw [embedUpdate_emb (blockEmb_injective σ),
        show Fin.natAdd n (blockEmb σ j) = kaneWilliamsLiveVar n k ℓ σ j from rfl,
        embedUpdate_emb (kaneWilliamsLiveVar_injective n k ℓ σ)]
    · rw [embedUpdate_of_notMem _ _ hb, embedUpdate_of_notMem _ _ fun h =>
          let ⟨j, _, hj⟩ := mem_image.mp h
          hb (mem_image.mpr ⟨j, mem_univ j, Fin.natAdd_injective (k * ℓ) n hj⟩)]
      simp only [Fin.append_right]

/-- Coordinate finset of the `j`-th parity block inside `Fin (k * ℓ)`. -/
private def blockCoords (k ℓ : ℕ) (j : Fin k) : Finset (Fin (k * ℓ)) :=
  Finset.univ.image (fun t : Fin ℓ => finProdFinEquiv (j, t))

private theorem card_blockCoords (k ℓ : ℕ) (j : Fin k) : (blockCoords k ℓ j).card = ℓ := by
  have hinj : Function.Injective (fun t : Fin ℓ => finProdFinEquiv (j, t)) :=
    fun _ _ h => (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
  rw [blockCoords, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- Zero out coordinates in `S` from the basepoint string `y`. -/
private def zeroOn {m : ℕ} (S : Finset (Fin m)) (y : BitString m) : BitString m :=
  fun i => if i ∈ S then false else y i

/-- Pointwise agreement indicator between `F_x` and `kaneWilliamsB r_rows ℓ` at message `x`. -/
private noncomputable def agreeIndicator {n k ℓ : ℕ} (r_rows : BitString k → BitString n)
    (x : BitString n) (F_x : DMFormula (k * ℓ)) (z : BitString (k * ℓ)) : ℝ :=
  if F_x.eval z = kaneWilliamsB r_rows ℓ (Fin.appendEquiv n (k * ℓ) (x, z)) then 1 else 0

private theorem agreeIndicator_le_one {n k ℓ : ℕ} (r_rows : BitString k → BitString n)
    (x : BitString n) (F_x : DMFormula (k * ℓ)) (z : BitString (k * ℓ)) :
    agreeIndicator r_rows x F_x z ≤ 1 := by
  dsimp only [agreeIndicator]
  split_ifs <;> [exact le_rfl; exact zero_le_one]

private theorem two_pow_pos (m : ℕ) : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos zero_lt_two m

private theorem two_pow_nonneg (m : ℕ) : (0 : ℝ) ≤ (2 : ℝ) ^ m := (two_pow_pos m).le

private theorem half_pow_nonneg (m : ℕ) : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m :=
  pow_nonneg (one_div_nonneg.mpr zero_le_two) m

private theorem finishUniform_le_const {m : ℕ} {f : BitString m → ℝ} {c : ℝ}
    {live : Finset (Fin m)} {y : BitString m}
    (hf : ∀ z, (∀ i, i ∉ live → z i = y i) → f z ≤ c) :
    finishUniform f live y ≤ c := by
  have hconst (s : Finset (Fin m)) (y₀ : BitString m) :
      finishUniform (fun _ : BitString m => c) s y₀ = c := by
    induction s using Finset.induction generalizing y₀ with
    | empty =>
      rw [finishUniform, show Finset.univ.filter (fun z : BitString m =>
          ∀ i, i ∉ (∅ : Finset (Fin m)) → z i = y₀ i) = {y₀} from by
        ext z
        simp only [mem_filter, mem_univ, notMem_empty, not_false_eq_true, forall_const, true_and,
          mem_singleton, funext_iff], card_empty, pow_zero, div_one, one_mul, sum_singleton]
    | insert v s hv ih =>
      rw [← finishUniform_step _ (insert v s) y₀ (mem_insert_self v s), erase_insert hv, ih, ih,
        ← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => hf z (mem_filter.mp hz).2)
    (one_div_nonneg.mpr (two_pow_nonneg _))).trans_eq (hconst live y)

private theorem embedUpdate_cylinder_eq {k ℓ : ℕ} {emb : Fin k → Fin (k * ℓ)}
    {live : Finset (Fin (k * ℓ))} (hsub : Finset.univ.image emb ⊆ live)
    {y z' : BitString (k * ℓ)} (u : BitString k)
    (hz' : ∀ i, i ∉ live \ Finset.univ.image emb → z' i = zeroOn (Finset.univ.image emb) y i)
    {i : Fin (k * ℓ)} (hi : i ∉ live) :
    embedUpdate emb z' u i = y i := by
  have hiS : i ∉ Finset.univ.image emb := fun h => hi (hsub h)
  simpa only [embedUpdate_of_notMem z' u hiS, zeroOn, hiS, ↓reduceIte] using
    hz' i fun h => hi (mem_sdiff.mp h).1

/-- Decompose a cylinder sum over `live` into an outer sum over non-representative coordinates
`live \ image emb` and an inner sum over all `u : BitString k` on the representative coordinates. -/
private theorem sum_cylinder_eq_sum_embedUpdate {k ℓ : ℕ} (emb : Fin k → Fin (k * ℓ))
    (hemb_inj : Function.Injective emb) (live : Finset (Fin (k * ℓ)))
    (hSσ_sub : Finset.univ.image emb ⊆ live) (y : BitString (k * ℓ)) (f : BitString (k * ℓ) → ℝ) :
    ∑ z ∈ Finset.univ.filter (fun z : BitString (k * ℓ) => ∀ i, i ∉ live → z i = y i), f z =
      ∑ z' ∈ Finset.univ.filter
          (fun z' : BitString (k * ℓ) =>
            ∀ i, i ∉ live \ Finset.univ.image emb → z' i = zeroOn (Finset.univ.image emb) y i),
        ∑ u : BitString k, f (embedUpdate emb z' u) := by
  classical
  let Sσ := Finset.univ.image emb
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => embedUpdate emb p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨z', u⟩ hp
    exact mem_filter.mpr ⟨mem_univ _, fun i hi =>
      embedUpdate_cylinder_eq hSσ_sub u (mem_filter.mp (mem_product.mp hp).1).2 hi⟩
  · rintro ⟨z₁, u₁⟩ hp₁ ⟨z₂, u₂⟩ hp₂ heq
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · by_cases hiS : i ∈ Sσ
      · rw [(mem_filter.mp (mem_product.mp hp₁).1).2 i fun h => (mem_sdiff.mp h).2 hiS,
          (mem_filter.mp (mem_product.mp hp₂).1).2 i fun h => (mem_sdiff.mp h).2 hiS]
      · simpa only [embedUpdate_of_notMem _ _ hiS] using congrFun heq i
    · simpa only [embedUpdate_emb hemb_inj] using congrFun heq (emb j)
  · intro z hz
    refine ⟨(zeroOn Sσ z, fun j => z (emb j)),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩, mem_univ _⟩,
      funext fun i => ?_⟩
    · simp only [zeroOn, Sσ]
      split_ifs with hiS
      · rfl
      · exact (mem_filter.mp hz).2 i fun h => hi (mem_sdiff.mpr ⟨h, hiS⟩)
    · by_cases hiS : i ∈ Sσ
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hiS
        exact embedUpdate_emb hemb_inj _ _ j
      · simp only [embedUpdate_of_notMem _ _ hiS, zeroOn, hiS, ↓reduceIte]

/-! ### Good-leaf agreement bound and small-bias Johnson list-decoding -/

/-- On any terminal state where `F_T.leafSize ≤ L_T` and every block retains a live coordinate,
if `x` does not correlate above `1 / 2 + ε / 4` with any `(G, c)` of leaf size `≤ L_T`, then
`finishUniform` agreement for `x` is at most `1 / 2 + ε / 4`. -/
private theorem finishUniform_agree_le_of_good {n k ℓ L_T : ℕ} {ε : ℝ}
    (r_rows : BitString k → BitString n) (x : BitString n)
    (F_x F_T : DMFormula (k * ℓ)) (live : Finset (Fin (k * ℓ))) (y : BitString (k * ℓ))
    (heval : ∀ z : BitString (k * ℓ), (∀ i, i ∉ live → z i = y i) → F_T.eval z = F_x.eval z)
    (hsize : F_T.leafSize ≤ L_T)
    (hblocks : ∀ j : Fin k, (live ∩ blockCoords k ℓ j).Nonempty)
    (hnotbad : ∀ G : DMFormula k, G.leafSize ≤ L_T → ∀ c : BitString k,
      (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) ≤
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k) :
    finishUniform (agreeIndicator r_rows x F_x) live y ≤ 1 / 2 + ε / 4 := by
  classical
  have hslot (j : Fin k) : ∃ t : Fin ℓ, finProdFinEquiv (j, t) ∈ live :=
    let ⟨_, hv⟩ := hblocks j
    let ⟨hvl, hvi⟩ := mem_inter.mp hv
    let ⟨t, _, ht⟩ := mem_image.mp hvi
    ⟨t, ht ▸ hvl⟩
  let σ : Fin k → Fin ℓ := fun j => (hslot j).choose
  let Sσ := Finset.univ.image (blockEmb σ)
  have hsub : Sσ ⊆ live := fun _ hv =>
    let ⟨j, _, hj⟩ := mem_image.mp hv
    hj ▸ (hslot j).choose_spec
  have hS : Sσ.card = k := by
    rw [card_image_of_injective _ (blockEmb_injective σ), card_univ, Fintype.card_fin]
  rw [finishUniform, sum_cylinder_eq_sum_embedUpdate _ (blockEmb_injective σ) live hsub,
    ← card_sdiff_add_card_eq_card hsub, hS, pow_add, ← one_div_mul_one_div, mul_assoc, mul_sum]
  refine finishUniform_le_const (live := live \ Sσ) (y := zeroOn Sσ y) fun z' hz' => ?_
  rw [one_div_mul_eq_div, div_le_iff₀ (two_pow_pos k)]
  have hmsg : kaneWilliamsMessage n k ℓ (Fin.appendEquiv n (k * ℓ) (x, z')) = x :=
    (kaneWilliamsMessage_eq_fst n k ℓ _).trans (congrArg Prod.fst (Equiv.symm_apply_apply _ _))
  rw [sum_congr rfl fun u _ => by
      have hmem : ∀ i, i ∉ live → embedUpdate (blockEmb σ) z' u i = y i :=
        fun _ hi => embedUpdate_cylinder_eq hsub u hz' hi
      simp only [agreeIndicator, ← heval _ hmem, ← eval_projectBlocks, appendEquiv_embedUpdate,
        kaneWilliamsB_embedUpdate, hmsg]
      rfl,
    sum_boole]
  exact hnotbad _ ((leafSize_projectBlocks_le σ z' F_T).trans hsize) _

/-- Johnson list-decoding bound for agreement with shifted small-bias rows: for `3 ≤ r`,
`δ = (1 / 2) ^ (7 * r)`, and `ε = (1 / 2) ^ (3 * r)`, at most `2 ^ (6 * r + 3)` messages `x`
agree with `u ↦ g u` along `u ↦ r_rows (u + c) ⬝ᵥ x` on at least a `1 / 2 + ε / 4` fraction. -/
private theorem card_johnson_agree_le {n k r : ℕ} (hr : 3 ≤ r)
    {r_rows : BitString k → BitString n}
    (hrows : IsSmallBias ((1 / 2) ^ (7 * r))
      ((PMF.uniformOfFintype (BitString k)).map r_rows))
    (g : BooleanFunction k) (c : BitString k) :
    (#{x : BitString n |
        (1 / 2 + (1 / 2 : ℝ) ^ (3 * r) / 4) * (2 : ℝ) ^ k ≤
          (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)} : ℝ) ≤
      (2 : ℝ) ^ (6 * r + 3) := by
  let ε : ℝ := (1 / 2 : ℝ) ^ (3 * r)
  let T : BitString k → Bool := fun u => g (u + c)
  have hsub : Finset.univ.filter (fun x : BitString n =>
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k ≤ (#{u : BitString k | g u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)) ⊆
      Finset.univ.filter (fun x : BitString n =>
        (ε / 2) * (Fintype.card (BitString k) : ℝ) ≤
          |∑ u : BitString k, signVal (T u) * signVal (r_rows u ⬝ᵥ x)|) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Fintype.sum_equiv (Equiv.addRight c) _
        (fun u => signVal (g u) * signVal (r_rows (u + c) ⬝ᵥ x)) fun u => by
          simp only [T, Equiv.coe_addRight, BitString.add_cancel_right],
      BitString.sum_signVal_mul_signVal_eq_two_mul_card_sub, BitString.card,
      Nat.cast_pow, Nat.cast_ofNat]
    refine (le_sub_iff_add_le.mpr ?_).trans (le_abs_self _)
    exact (show (ε / 2) * (2 : ℝ) ^ k + (2 : ℝ) ^ k = 2 * ((1 / 2 + ε / 4) * (2 : ℝ) ^ k) by
      ring).trans_le (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 zero_le_two)
  rw [← div_le_one (two_pow_pos _), ← mul_one_div, ← one_div_pow]
  refine (mul_le_mul (Nat.cast_le.mpr (card_le_card hsub)) ?_
    (half_pow_nonneg _) (Nat.cast_nonneg _)).trans
    (BitString.card_le_abs_sum_signVal_mul_signVal_dotProduct_mul_le
      (half_pow_nonneg (7 * r)) (div_nonneg (half_pow_nonneg (3 * r)) zero_le_two) hrows T)
  rw [le_sub_iff_add_le]
  refine (add_le_add le_rfl (pow_le_pow_of_le_one (m := 6 * r + 3) (n := 7 * r)
    (one_div_nonneg.mpr zero_le_two) (half_le_self zero_le_one)
    ((Nat.add_le_add_left hr (6 * r)).trans_eq (Nat.succ_mul 6 r).symm))).trans_eq ?_
  rw [← two_mul, show 6 * r + 3 = (3 * r + 1) * 2 + 1 by ring, pow_succ', ← mul_assoc,
    mul_one_div_cancel two_ne_zero, one_mul, pow_mul]
  exact congrArg (· ^ 2) ((pow_succ ..).trans (div_eq_mul_one_div _ _).symm)

private theorem card_badMessages_lt {n r L_T : ℕ} (hr : 3 ≤ r)
    (r_rows : BitString (16 * r) → BitString n)
    (hrows : IsSmallBias ((1 / 2) ^ (7 * r))
      ((PMF.uniformOfFintype (BitString (16 * r))).map r_rows))
    (hcount : L_T * (4 + Nat.clog 2 (16 * r)) + 16 * r + 9 * r + 6 < n)
    (BadX : Finset (BitString n))
    (hBadX : ∀ x ∈ BadX, ∃ G : DMFormula (16 * r), G.leafSize ≤ L_T ∧ ∃ c : BitString (16 * r),
      (1 / 2 + (1 / 2 : ℝ) ^ (3 * r) / 4) * (2 : ℝ) ^ (16 * r) ≤
        (#{u : BitString (16 * r) | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)) :
    (#BadX : ℝ) < ((1 / 2 : ℝ) ^ (3 * r) / 2) * (2 : ℝ) ^ n := by
  classical
  let k := 16 * r
  let Pool := Finset.univ.filter fun g : BooleanFunction k =>
    ∃ G : DMFormula k, G.leafSize ≤ L_T ∧ G.eval = g
  have hsub : BadX ⊆ (Pool ×ˢ (Finset.univ : Finset (BitString k))).biUnion fun gc =>
      Finset.univ.filter fun x : BitString n =>
        (1 / 2 + (1 / 2 : ℝ) ^ (3 * r) / 4) * (2 : ℝ) ^ k ≤
          (#{u : BitString k | gc.1 u = (r_rows (u + gc.2) ⬝ᵥ x)} : ℝ) := fun x hx =>
    let ⟨G, hGL, c, hc⟩ := hBadX x hx
    mem_biUnion.mpr ⟨(G.eval, c),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, G, hGL, rfl⟩, mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  have hPool : (#Pool : ℝ) ≤ (2 : ℝ) ^ (L_T * (4 + Nat.clog 2 k) + 2) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      Nat.cast_le (α := ℝ).mpr (card_dmFormula_eval_le k L_T Pool fun _ hg => (mem_filter.mp hg).2)
  have hBad : (#BadX : ℝ) ≤ (#Pool : ℝ) * (2 : ℝ) ^ k * (2 : ℝ) ^ (6 * r + 3) :=
    ((Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans_eq (Nat.cast_sum ..)).trans
      ((sum_le_sum fun gc _ => card_johnson_agree_le hr hrows gc.1 gc.2).trans_eq (by
        rw [sum_const, nsmul_eq_mul, card_product, card_univ, BitString.card, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]))
  rw [one_div_pow, one_div, div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_mul_eq_div,
    lt_div_iff₀ (two_pow_pos _)]
  refine (mul_le_mul_of_nonneg_right
    (hBad.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPool (two_pow_nonneg _)) (two_pow_nonneg _)))
    (two_pow_nonneg _)).trans_lt ?_
  rw [← pow_add, ← pow_add, ← pow_add,
    show L_T * (4 + Nat.clog 2 k) + 2 + k + (6 * r + 3) + (3 * r + 1) =
      L_T * (4 + Nat.clog 2 k) + k + 9 * r + 6 by ring]
  exact pow_lt_pow_right₀ one_lt_two hcount

/-! ### Per-message potential bound and finite correlation theorem -/

private theorem finishUniform_le_potentials {n k ℓ L₀ M K_live L_T H_max : ℕ} {ε lam γ : ℝ}
    (hK : 1 ≤ K_live) (hLT : 1 ≤ L_T) (hε : 0 ≤ ε) (hlam : 0 < lam)
    (r_rows : BitString k → BitString n) (x : BitString n)
    (F_x F_T : DMFormula (k * ℓ)) (live_T : Finset (Fin (k * ℓ))) (y_T : BitString (k * ℓ))
    (H_T : ℕ) (hinv : AdaptiveStateInv L₀ M K_live F_x F_T live_T y_T H_T)
    (hstop : live_T.card ≤ 2 * K_live)
    (hnotbad : ∀ G : DMFormula k, G.leafSize ≤ L_T → ∀ c : BitString k,
      (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) ≤
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k) :
    finishUniform (agreeIndicator r_rows x F_x) live_T y_T ≤
      (1 / 2 + ε / 4) +
        ((L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ * shrinkPot lam γ F_T live_T +
        ∑ j : Fin k, blockPot H_max K_live (blockCoords k ℓ j) live_T H_T := by
  let cShrink : ℝ := ((L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ))⁻¹
  have hden : 0 < (L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hLT) _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _)
  have hcard_eq : live_T.card = 2 * K_live := le_antisymm hstop hinv.two_mul_le_card
  have hbase : 0 ≤ 1 / 2 + ε / 4 :=
    add_nonneg (one_div_nonneg.mpr zero_le_two) (div_nonneg hε (Nat.ofNat_nonneg 4))
  have hfu_le1 : finishUniform (agreeIndicator r_rows x F_x) live_T y_T ≤ 1 :=
    finishUniform_le_const fun z _ => agreeIndicator_le_one r_rows x F_x z
  have hsp_nn : 0 ≤ cShrink * shrinkPot lam γ F_T live_T :=
    mul_nonneg (inv_nonneg.mpr hden.le) (shrinkPot_nonneg lam γ F_T live_T)
  have hbp_nn (j : Fin k) : 0 ≤ blockPot H_max K_live (blockCoords k ℓ j) live_T H_T := by
    simp only [blockPot, hcard_eq]
    exact mul_nonneg (two_pow_nonneg _) (pow_nonneg (sub_nonneg.mpr
      ((div_le_one (Nat.cast_pos.mpr (Nat.mul_pos zero_lt_two hK))).mpr
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_left K_live zero_lt_two)))) _)
  have hsum_bp_nn : 0 ≤ ∑ j : Fin k, blockPot H_max K_live (blockCoords k ℓ j) live_T H_T :=
    sum_nonneg fun j _ => hbp_nn j
  by_cases hsize : F_T.leafSize ≤ L_T
  · by_cases hall : ∀ j : Fin k, (live_T ∩ blockCoords k ℓ j).Nonempty
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (finishUniform_agree_le_of_good r_rows x F_x F_T live_T y_T hinv.eval_eq hsize hall
          hnotbad) hsp_nn) hsum_bp_nn
    · obtain ⟨j₀, hj₀⟩ := not_forall.mp hall
      have hbp1 : 1 ≤ blockPot H_max K_live (blockCoords k ℓ j₀) live_T H_T := by
        simp only [blockPot, not_nonempty_iff_eq_empty.mp hj₀, card_empty, pow_zero, mul_one]
        exact one_le_pow₀ one_le_two
      exact (hfu_le1.trans (hbp1.trans (single_le_sum (fun j _ => hbp_nn j) (mem_univ j₀)))).trans
        (le_add_of_nonneg_left (add_nonneg hbase hsp_nn))
  · have hsp1 : 1 ≤ cShrink * shrinkPot lam γ F_T live_T := by
      have hgt : L_T < F_T.leafSize := not_le.mp hsize
      simp only [shrinkPot, not_le.mpr (lt_of_le_of_lt hLT hgt), ↓reduceIte, hcard_eq, cShrink,
        inv_mul_eq_div, one_le_div hden]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hgt.le) hlam.le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact (hfu_le1.trans hsp1).trans
      (le_add_of_le_of_nonneg (le_add_of_nonneg_left hbase) hsum_bp_nn)

private theorem sum_adaptiveExpect_blockPot_le {k ℓ L₀ M K_live : ℕ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hK2 : 2 * K_live ≤ k * ℓ) {F_x : DMFormula (k * ℓ)}
    (hinv0 : AdaptiveStateInv L₀ M K_live F_x F_x Finset.univ (fun _ => false) 0) :
    ∑ j : Fin k,
      adaptiveExpect M K_live
        (fun _ l' _ H' => blockPot ⌈(M : ℝ) * Real.log L₀⌉₊ K_live (blockCoords k ℓ j) l' H')
        F_x Finset.univ (fun _ => false) 0 ≤
      (k : ℝ) * (2 : ℝ) ^ ⌈(M : ℝ) * Real.log L₀⌉₊ * Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
  set H_max := ⌈(M : ℝ) * Real.log L₀⌉₊
  have h1sub_nn : 0 ≤ 1 - (K_live : ℝ) / ((k * ℓ : ℕ) : ℝ) :=
    sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (Nat.mul_pos hk hℓ))).mpr
      (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left K_live zero_lt_two).trans hK2)))
  have hexp :
      (1 - (K_live : ℝ) / ((k * ℓ : ℕ) : ℝ)) ^ ℓ ≤ Real.exp (-((K_live : ℝ) / (k : ℝ))) := by
    refine (pow_le_pow_left₀ h1sub_nn
      ((sub_eq_neg_add 1 _).trans_le (Real.add_one_le_exp _)) ℓ).trans_eq ?_
    rw [← Real.exp_natCast_mul, Nat.cast_mul]
    congr 1
    rw [mul_neg, ← mul_div_assoc, mul_comm (ℓ : ℝ),
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hℓ))]
  refine (sum_le_sum (g := fun _ : Fin k => (2 : ℝ) ^ H_max * Real.exp (-((K_live : ℝ) / (k : ℝ))))
    fun j _ => (adaptiveExpect_blockPot_le (blockCoords k ℓ j) hinv0).trans ?_).trans_eq ?_
  · simp only [blockPot, Nat.sub_zero, univ_inter, card_blockCoords, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hexp (two_pow_nonneg _)
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private theorem finishUniform_agree_le_of_good_msg {n k ℓ M K_live L_T : ℕ} {ε₀ ε : ℝ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hM : 2 ≤ M) (hK : 1 ≤ K_live) (hK2 : 2 * K_live ≤ k * ℓ)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1 / 2) (hε : 0 ≤ ε)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ)) (hLT : 1 ≤ L_T)
    (r_rows : BitString k → BitString n) (F : DMFormula (n + k * ℓ))
    (hshrink :
      (((max F.leafSize 2 : ℕ) : ℝ) / (L_T : ℝ)) ^ (ε₀ * (M : ℝ)) *
        (((2 * K_live + 1 : ℕ) : ℝ) / ((k * ℓ + 1 : ℕ) : ℝ)) ^
          ((3 / 2 : ℝ) * (1 - ε₀) * (ε₀ * (M : ℝ))) ≤ (1 / 8 : ℝ) * ε)
    (hblock :
      (k : ℝ) * (2 : ℝ) ^ ⌈(M : ℝ) * Real.log (max F.leafSize 2 : ℕ)⌉₊ *
        Real.exp (-((K_live : ℝ) / (k : ℝ))) ≤ (1 / 8 : ℝ) * ε)
    (x : BitString n)
    (hnotbad : ∀ G : DMFormula k, G.leafSize ≤ L_T → ∀ c : BitString k,
      (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ) ≤
        (1 / 2 + ε / 4) * (2 : ℝ) ^ k) :
    finishUniform (agreeIndicator r_rows x (substPrefix x F)) Finset.univ (fun _ => false) ≤
      1 / 2 + ε / 2 := by
  let L₀ := max F.leafSize 2
  let lam : ℝ := ε₀ * (M : ℝ)
  let γ : ℝ := (3 / 2 : ℝ) * (1 - ε₀) * lam
  let F_x := substPrefix x F
  have hlam : 0 < lam := mul_pos hε₀0 (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two hM))
  have hL₀ : F_x.leafSize ≤ L₀ := (leafSize_substPrefix_le x F).trans (le_max_left _ _)
  have hinv0 : AdaptiveStateInv L₀ M K_live F_x F_x Finset.univ (fun _ => false) 0 :=
    AdaptiveStateInv.init hK2 F_x hL₀
  have hE_mono := adaptiveExpect_mono_on
    (fun F_T live_T y_T H_T hinv hstop =>
      finishUniform_le_potentials (H_max := ⌈(M : ℝ) * Real.log L₀⌉₊) (γ := γ)
        hK hLT hε hlam r_rows x F_x F_T live_T y_T H_T hinv hstop hnotbad)
    hinv0
  rw [adaptiveExpect_finishUniform, adaptiveExpect_add, adaptiveExpect_add, adaptiveExpect_const,
    adaptiveExpect_const_mul, adaptiveExpect_sum] at hE_mono
  have hsp_le : shrinkPot lam γ F_x Finset.univ ≤
      (L₀ : ℝ) ^ lam * ((k * ℓ + 1 : ℕ) : ℝ) ^ (-γ) := by
    simp only [shrinkPot, card_univ, Fintype.card_fin]
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hL₀) hlam.le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hE_shrink' : ((L_T : ℝ) ^ lam * ((2 * K_live + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ *
      adaptiveExpect M K_live (fun F' l' _ _ => shrinkPot lam γ F' l') F_x Finset.univ
        (fun _ => false) 0 ≤ (1 / 8 : ℝ) * ε := by
    refine (mul_le_mul_of_nonneg_left
      ((adaptiveExpect_shrinkPot_le hε₀0.le (hε₀1.le.trans (half_le_self zero_le_one)) hheavy_cond
        (y := fun _ => false) (H := 0) hinv0.occ_eq_zero).trans hsp_le)
      (inv_nonneg.mpr (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)))).trans ?_
    refine le_trans (le_of_eq ?_) hshrink
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_eq_mul_inv, div_eq_mul_inv,
      Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _), mul_inv, inv_inv,
      mul_mul_mul_comm, mul_comm ((L_T : ℝ) ^ lam)⁻¹]
  refine hE_mono.trans ((add_le_add (add_le_add le_rfl hE_shrink')
    ((sum_adaptiveExpect_blockPot_le hk hℓ hK2 hinv0).trans hblock)).trans_eq ?_)
  ring

private theorem card_agree_eq_sum_finishUniform {n k ℓ : ℕ}
    (r_rows : BitString k → BitString n) (F : DMFormula (n + k * ℓ)) :
    (#{w : BitString (n + k * ℓ) | F.eval w = kaneWilliamsB r_rows ℓ w} : ℝ) =
      ∑ x : BitString n,
        (2 : ℝ) ^ (k * ℓ) *
          finishUniform (agreeIndicator r_rows x (substPrefix x F))
            Finset.univ (fun _ => false) := by
  classical
  rw [show (#{w : BitString (n + k * ℓ) | F.eval w = kaneWilliamsB r_rows ℓ w} : ℝ) =
      ∑ w, if F.eval w = kaneWilliamsB r_rows ℓ w then (1 : ℝ) else 0 from (sum_boole ..).symm,
    ← Fintype.sum_equiv (Fin.appendEquiv n (k * ℓ)) _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [finishUniform, agreeIndicator, card_univ, Fintype.card_fin, mem_univ,
    not_true_eq_false, IsEmpty.forall_iff, implies_true, filter_true, eval_substPrefix,
    ← mul_assoc, mul_one_div_cancel (pow_ne_zero (k * ℓ) (two_ne_zero (α := ℝ))), one_mul]

/-- **Finite adaptive-shrinkage correlation bound on `kaneWilliamsB`**: combines the shrinkage
supermartingale, the block-survival convexity supermartingale, prefix-free Polish counting, and
small-bias Johnson list-decoding into a single explicit-parameter upper bound on agreement
([KomargodskiRaz2013]). -/
theorem card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage
    {n r ℓ M K_live L_T : ℕ} {ε₀ : ℝ}
    (hr : 3 ≤ r) (hM : 2 ≤ M)
    (hK2 : 2 * K_live ≤ 16 * r * ℓ)
    (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1 / 2)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ))
    (hLT : 1 ≤ L_T)
    (r_rows : BitString (16 * r) → BitString n)
    (hrows : IsSmallBias ((1 / 2) ^ (7 * r))
      ((PMF.uniformOfFintype (BitString (16 * r))).map r_rows))
    (F : DMFormula (n + 16 * r * ℓ))
    (hshrink :
      (((max F.leafSize 2 : ℕ) : ℝ) / (L_T : ℝ)) ^ (ε₀ * (M : ℝ)) *
        (((2 * K_live + 1 : ℕ) : ℝ) / ((16 * r * ℓ + 1 : ℕ) : ℝ)) ^
          ((3 / 2 : ℝ) * (1 - ε₀) * (ε₀ * (M : ℝ))) ≤
        (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r))
    (hblock :
      ((16 * r : ℕ) : ℝ) * (2 : ℝ) ^ ⌈(M : ℝ) * Real.log (max F.leafSize 2 : ℕ)⌉₊ *
        Real.exp (-((K_live : ℝ) / ((16 * r : ℕ) : ℝ))) ≤
        (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (3 * r))
    (hcount : L_T * (4 + Nat.clog 2 (16 * r)) + 16 * r + 9 * r + 6 < n) :
    (#{w : BitString (n + 16 * r * ℓ) | F.eval w = kaneWilliamsB r_rows ℓ w} : ℝ) <
      (1 / 2 + (1 / 2 : ℝ) ^ (3 * r)) * (2 : ℝ) ^ (n + 16 * r * ℓ) := by
  classical
  have hK : 1 ≤ K_live := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero, Nat.cast_zero] at hheavy_cond
    exact (mul_pos (mul_pos (div_pos zero_lt_three zero_lt_two)
      (sub_pos.mpr (hε₀1.trans_le (half_le_self zero_le_one))))
      (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two hM))).not_ge hheavy_cond
  have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero fun hℓ0 =>
    Nat.not_lt.mpr (by rwa [hℓ0, mul_zero] at hK2) (Nat.mul_pos zero_lt_two hK)
  let k := 16 * r
  let ε : ℝ := (1 / 2 : ℝ) ^ (3 * r)
  have hε : 0 ≤ ε := half_pow_nonneg _
  let BadX : Finset (BitString n) := Finset.univ.filter fun x : BitString n =>
    ∃ G : DMFormula k, G.leafSize ≤ L_T ∧ ∃ c : BitString k,
      (1 / 2 + ε / 4) * (2 : ℝ) ^ k ≤
        (#{u : BitString k | G.eval u = (r_rows (u + c) ⬝ᵥ x)} : ℝ)
  have hper_x (x : BitString n) :
      finishUniform (agreeIndicator r_rows x (substPrefix x F)) Finset.univ (fun _ => false) ≤
        (1 / 2 + ε / 2) + if x ∈ BadX then (1 : ℝ) else 0 := by
    by_cases hx : x ∈ BadX
    · simp only [hx, ↓reduceIte]
      exact (finishUniform_le_const fun z _ => agreeIndicator_le_one ..).trans
        (le_add_of_nonneg_left
          (add_nonneg (one_div_nonneg.mpr zero_le_two) (div_nonneg hε zero_le_two)))
    · simp only [hx, ↓reduceIte, add_zero]
      exact finishUniform_agree_le_of_good_msg
        (Nat.mul_pos (Nat.succ_pos 15) (lt_of_lt_of_le (Nat.succ_pos 2) hr))
        hℓ hM hK hK2 hε₀0 hε₀1 hε hheavy_cond hLT r_rows F hshrink hblock x fun G hGL c =>
        not_lt.mp fun hlt => hx (mem_filter.mpr ⟨mem_univ _, G, hGL, c, hlt.le⟩)
  rw [card_agree_eq_sum_finishUniform, ← mul_sum]
  conv_rhs => rw [pow_add, mul_comm ((2 : ℝ) ^ n), mul_left_comm]
  refine mul_lt_mul_of_pos_left ((sum_le_sum fun x _ => hper_x x).trans_lt ?_) (two_pow_pos _)
  rw [sum_add_distrib, sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, sum_boole, filter_mem_eq_inter, univ_inter, mul_comm ((2 : ℝ) ^ n)]
  refine (add_lt_add_of_le_of_lt le_rfl
    (card_badMessages_lt hr r_rows hrows hcount BadX fun _ hx => (mem_filter.mp hx).2)).trans_eq ?_
  rw [← add_mul, add_assoc, add_halves]

end Cslib.Circuits.Boolean
