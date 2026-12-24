/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Tables
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Halfway
import CslibFrontier.Probability.Divergence.Finite
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Probability.Product.Resample

/-!
# Removal for tables with uniform decoys

The variable that lies halfway between a table and its true entry reveals the true entry and half of
the decoys, without
telling which is which. The paper's Lemma 3.5 reveals exactly half of the table. Here each decoy is
revealed independently
with probability `1/2`, as in Section 2.5. The bound is the same, and the tables may have any
length.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Real Cslib.Probability InformationTheory

namespace Removal

variable {J Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ] [Nonempty Λ]

/-- A table with uniform decoys is an independent product: the true entry is forced, and the
others are uniform (`Cslib.Probability.PMF.pi_update_pure`). -/
private theorem tableWith_eq_pi (y : J × Λ) : tableWith y = PMF.pi fun j =>
    if j = y.1 then PMF.pure y.2 else PMF.uniformOfFintype Λ := by
  rw [← funext (Function.update_apply (fun _ => PMF.uniformOfFintype Λ) y.1 (PMF.pure y.2)),
    PMF.pi_update_pure, PMF.pi_uniformOfFintype]
  rfl

private theorem toReal_tableWith_apply [DecidableEq Λ] (y : J × Λ) (x : J → Λ) :
    (tableWith y x).toReal = (if x y.1 = y.2 then 1 else 0) *
      (1 / Fintype.card Λ : ℝ) ^ (Fintype.card J - 1) := by
  rw [tableWith_eq_pi, PMF.pi_apply, ENNReal.toReal_prod, ← mul_prod_erase _ _ (mem_univ y.1),
    prod_congr rfl (g := fun _ => (1 / Fintype.card Λ : ℝ)) fun j hj => by
      rw [ite_eq_right (ne_of_mem_erase hj), PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_div],
    prod_const, card_erase_of_mem (mem_univ _), card_univ, ite_eq_left rfl, PMF.pure_apply]
  split_ifs <;> simp_all [eq_comm]

/-- The entries of `x` at the positions in `S`. -/
private def reveal (x : J → Λ) (S : J → Bool) : J → Option Λ :=
  fun j => if S j then some (x j) else none

/-- The halfway variable reveals `x` on a random set that contains the true position. -/
private def revealHalf (y : J × Λ) (x : J → Λ) : PMF (J → Option Λ) :=
  (tableWith (y.1, true)).map (reveal x)

omit [Fintype Λ] [Nonempty Λ] in
private theorem toReal_revealHalf_apply [DecidableEq Λ] (y : J × Λ) (x : J → Λ) (z : J → Option Λ) :
    (revealHalf y x z).toReal = if reveal x (fun j => (z j).isSome) = z then
      (tableWith (y.1, true) fun j => (z j).isSome).toReal else 0 := by
  have positions : Function.LeftInverse (fun z j => (z j).isSome) (reveal x) := fun S =>
    funext fun j => by cases h : S j <;> simp [reveal, h]
  split_ifs with consistent
  · rw [← PMF.map_apply_of_injective (tableWith (y.1, true)) positions.injective
      (fun j => (z j).isSome), consistent]
    rfl
  · rw [revealHalf, PMF.map_apply_eq_zero_of_forall_ne _ fun S _ (same : reveal x S = z) =>
      consistent (same ▸ congrArg (reveal x) (positions S)), ENNReal.toReal_zero]

variable [Nonempty J]

/-- Given the table, the position is uniform. -/
private theorem isReverse_tableWith : IsReverse (PMF.uniformOfFintype (J × Λ)) tableWith fun x =>
    (PMF.uniformOfFintype J).map fun j => (j, x j) := by
  have tableFirst (φ : J × Λ → (J → Λ) → ℝ) :
      (PMF.expect (PMF.uniformOfFintype (J × Λ)) fun y => PMF.expect (tableWith y) (φ y)) =
        PMF.expect (PMF.uniformOfFintype (J → Λ)) fun x =>
          PMF.expect (PMF.uniformOfFintype J) fun j => φ (j, x j) x := by
    rw [← PMF.uniformOfFintype_prod]
    simp only [PMF.expect, PMF.sum_bind_mul, PMF.sum_map_mul]
    simp only [← PMF.expect.eq_1]
    rw [PMF.expect_comm (PMF.uniformOfFintype (J → Λ))]
    refine PMF.sum_toReal_mul_congr_support _ fun j _ => ?_
    rw [← PMF.pi_uniformOfFintype]
    refine .trans ?_ (PMF.sum_pi_mul_update _ j _).symm
    simp only [← PMF.expect.eq_1]
    rw [PMF.expect_comm]
    simp only [tableWith, PMF.expect, PMF.sum_map_mul, Function.update_self,
      PMF.pi_uniformOfFintype]
  refine PMF.ext_of_expect_eq fun φ => ?_
  simp only [joint, PMF.expect, PMF.sum_bind_mul, PMF.sum_map_mul, Prod.swap]
  simp only [← PMF.expect.eq_1, tableFirst, PMF.expect_const]

/-- For a random set `S` that contains `j`, the mean of `|J| / |S|` is at most 2. -/
private theorem expect_card_div_size_le (j : J) :
    (PMF.expect (tableWith (j, true)) fun S =>
      Fintype.card J / ∑ i, if S i then (1 : ℝ) else 0) ≤ 2 := by
  -- Let each nonempty set share one unit among its elements. By symmetry all positions receive the
  -- same total.
  let share (i : J) (S : J → Bool) : ℝ := (if S i then 1 else 0) / ∑ i, if S i then 1 else 0
  have symmetric (i : J) : ∑ S, share i S = ∑ S, share j S :=
    Fintype.sum_equiv ((Equiv.swap i j).arrowCongr (.refl Bool)) _ _ fun S => by
      change _ = (if S (Equiv.swap i j j) then 1 else 0) / ∑ k,
          if S (Equiv.swap i j k) then (1 : ℝ) else 0
      rw [Equiv.swap_apply_right, Equiv.sum_comp (Equiv.swap i j) fun k =>
          if S k then (1 : ℝ) else 0]
  have total : Fintype.card J * ∑ S, share j S ≤ 2 ^ (Fintype.card J - 1 + 1) := calc
    _ = ∑ S, ∑ i, share i S := by rw [sum_comm, sum_congr rfl fun i _ => symmetric i]; simp
    _ ≤ ∑ _ : J → Bool, 1 := sum_le_sum fun S _ => (sum_div ..).symm.trans_le (div_self_le_one _)
    _ = _ := by simp [Nat.sub_add_cancel Fintype.card_pos]
  calc _ = (Fintype.card J * ∑ S, share j S) / 2 ^ (Fintype.card J - 1) := by
        simp only [PMF.expect, mul_sum, sum_div]
        refine sum_congr rfl fun S _ => ?_
        simp only [toReal_tableWith_apply, share, Fintype.card_bool, Nat.cast_ofNat, div_pow,
          one_pow]
        ring
    _ ≤ 2 := by rwa [div_le_iff₀ (by positivity), ← pow_succ']

/-- A random set that contains `j` tells at most one bit about `j`. -/
private theorem klAtMost_randomSet (j : J) : KLAtMost (tableWith (j, true))
    ((PMF.uniformOfFintype J).bind fun i => tableWith (i, true)) (log 2) := by
  have toReal_pos {P : PMF (J → Bool)} {S} (hS : S ∈ P.support) : 0 < (P S).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hS) (PMF.apply_ne_top _ _)
  have sub : (tableWith (j, true)).support ⊆
      ((PMF.uniformOfFintype J).bind fun i => tableWith (i, true)).support := fun S hS =>
    (PMF.mem_support_bind_iff _ _ _).2 ⟨j, PMF.mem_support_uniformOfFintype j, hS⟩
  have ratio (S) (hS : S ∈ (tableWith (j, true)).support) :
      (tableWith (j, true) S).toReal /
          (((PMF.uniformOfFintype J).bind fun i => tableWith (i, true)) S).toReal =
        Fintype.card J / ∑ i, if S i then (1 : ℝ) else 0 := by
    have contains : S j = true := by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hS
      exact Function.update_self ..
    rw [show (((PMF.uniformOfFintype J).bind fun i => tableWith (i, true)) S).toReal =
        PMF.expect (PMF.uniformOfFintype J) fun i => (tableWith (i, true) S).toReal from
      PMF.bind_apply_toReal _ _ _]
    simp only [toReal_tableWith_apply, contains, ↓reduceIte, one_mul, PMF.expect_mul_const]
    rw [PMF.expect_uniformOfFintype, Fintype.expect_eq_sum_div_card]
    have hc : (0 : ℝ) < (1 / Fintype.card Bool) ^ (Fintype.card J - 1) := by positivity
    have hs : (0 : ℝ) < ∑ i, if S i then 1 else 0 :=
      lt_of_lt_of_le (by simp [contains]) (single_le_sum (f := fun i => if S i then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (mem_univ j))
    have hn : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
    field_simp
  have pos (S) (hS : S ∈ (tableWith (j, true)).support) :
      (tableWith (j, true) S).toReal /
        (((PMF.uniformOfFintype J).bind fun i => tableWith (i, true)) S).toReal ∈ Set.Ioi 0 :=
    div_pos (toReal_pos hS) (toReal_pos (sub hS))
  obtain ⟨S, hS, below⟩ := PMF.exists_mem_support_le_expect (tableWith (j, true)) fun S =>
    (tableWith (j, true) S).toReal /
      (((PMF.uniformOfFintype J).bind fun i => tableWith (i, true)) S).toReal
  refine ⟨sub, ?_⟩
  rw [PMF.toReal_efDiv_klFun sub]
  refine (PMF.expect_comp_le_of_concaveOn strictConcaveOn_log_Ioi.concaveOn _ pos).trans
    (log_le_log ((pos S hS).trans_le below) ?_)
  exact (PMF.sum_toReal_mul_congr_support _ ratio).trans_le (expect_card_div_size_le j)

private theorem isHalfway_revealHalf :
    IsHalfway (PMF.uniformOfFintype (J × Λ)) tableWith revealHalf 0 (1 / 2) (log 2) where
  indep z := by
    classical
    -- Given `z`, the true entry is any revealed entry, and the table is any table that agrees with
    -- `z`.
    refine ⟨fun y => (PMF.uniformOfFintype (J × Λ) y).toReal * (if z y.1 = some y.2 then 1 else 0),
      fun x => if reveal x (fun j => (z j).isSome) = z then
        (1 / Fintype.card Λ * (1 / 2) : ℝ) ^ (Fintype.card J - 1) else 0, fun y x => ?_⟩
    dsimp only
    rw [toReal_revealHalf_apply, toReal_tableWith_apply, toReal_tableWith_apply, mul_pow]
    by_cases consistent : reveal x (fun j => (z j).isSome) = z
    · have entry : (if (z y.1).isSome then some (x y.1) else none) = z y.1 :=
        congrFun consistent y.1
      rw [ite_eq_left consistent, ite_eq_left consistent]
      cases revealed : z y.1 with
      | none => simp
      | some a =>
        obtain rfl : x y.1 = a := by simpa [revealed] using entry
        simp [mul_assoc]
    · simp only [ite_eq_right consistent, mul_zero]
  given_x := by
    -- Given the table, `z` tells only what its set of positions tells.
    refine ⟨_, isReverse_tableWith, fun x Q _ => ?_⟩
    have bound := ((KLAtMost.refl Q).bind fun y _ =>
      (klAtMost_randomSet y.1).map (reveal x)).2
    rw [PMF.bind_const, PMF.expect_const] at bound
    rw [show (((PMF.uniformOfFintype J).map fun j => (j, x j)).bind fun y => revealHalf y x) =
        ((PMF.uniformOfFintype J).bind fun i => tableWith (i, true)).map (reveal x) by
      simp only [revealHalf, PMF.bind_map, PMF.map_bind, Function.comp_def]]
    rwa [zero_mul]
  given_y y := by
    -- Given the true entry, `z` is the result of erasing each decoy with probability `1/2`.
    have entry (j : J) : Contracts (if j = y.1 then PMF.pure y.2 else PMF.uniformOfFintype Λ)
        (fun a => (if j = y.1 then PMF.pure true else PMF.uniformOfFintype Bool).map
          fun keep => if keep then some a else none) (1 / 2) 0 := by
      split_ifs
      · exact contracts_pure _ _ _
      · exact contracts_erase _ some none
    have all := Contracts.pi entry
    simp only [mul_zero, PMF.pi_map, ← tableWith_eq_pi y, ← tableWith_eq_pi (y.1, true)] at all
    exact all

end Removal

/-- **Lemma 3.5.** Tables with uniform decoys have the removal property, with constants that depend
neither on the lengths of the tables nor on their alphabets. -/
theorem hasRemoval_tableWith {V : Type} [Fintype V] [DecidableEq V] (J Λ : V → Type)
    [∀ u, Fintype (J u)] [∀ u, DecidableEq (J u)] [∀ u, Nonempty (J u)] [∀ u, Fintype (Λ u)]
    [∀ u, Nonempty (Λ u)] :
    HasRemoval (PMF.pi fun u => PMF.uniformOfFintype (J u × Λ u))
      (fun y => PMF.pi fun u => tableWith (y u)) (√2 ^ Fintype.card V) (1 / 4) := by
  have halfway := Removal.IsHalfway.pi fun u => Removal.isHalfway_revealHalf (J := J u) (Λ := Λ u)
  have factor : √2 ^ Fintype.card V = exp (Fintype.card V * log 2 / 2) := by
    rw [mul_div_assoc, exp_natCast_mul, ← log_sqrt zero_le_two, exp_log (sqrt_pos.2 two_pos)]
  rw [factor, show (1 / 4 : ℝ) = (1 - (0 + 1 / 2)) / 2 by norm_num]
  exact halfway.hasRemoval le_rfl (by norm_num) (by norm_num)

end MonotoneMatching

end Cslib.CryptoNotes
