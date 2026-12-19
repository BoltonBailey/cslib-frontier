/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.S2P
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Basic

import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.S2P.Cai
import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Program
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cai's theorem: `S₂P ⊆ ZPP^NP`, `MA ⊆ ZPP^NP`, and fixed-polynomial circuit lower bounds

Proves Cai's theorem ([Cai][Cai2007]) in relativized verifier form
(`Cslib.Complexity.exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier`) and its
unrelativized consequences: `S₂P ⊆ ZPP^(encCNF '' SAT) = ZPP^NP`, `MA ⊆ ZPP^NP`, `BPP ⊆ ZPP^NP`,
and the unconditional fixed-polynomial Boolean circuit lower bound
`∀ k, ZPP^NP ⊄ SIZE(O(n ^ k))` (`Cslib.Complexity.exists_mem_ZPPNP_notMem_SIZE`).

The proof pairs the `NP^O` oracle language and adaptive `WordQueryComp` algorithm from
`CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Program` with pairwise-independent subset
isolation and a per-round halving union bound over `(m + 1)` rounds of `16 * (m + mZ + 4)` trials.

## Main results

* `Cslib.Complexity.exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier`:
  relativized **Cai's theorem** (`S₂^O ⊆ ⋃ O' ∈ NP^O, ZPP^{O'}`) in verifier form [Cai2007].
* `Cslib.Complexity.S2P_subset_ZPPWithOracle_image_SAT`,
  `Cslib.Complexity.S2P_subset_ZPPNP`: **Cai's theorem** `S₂P ⊆ ZPP^SAT = ZPP^NP` [Cai2007].
* `Cslib.Complexity.MA_subset_ZPPNP`, `Cslib.Complexity.BPP_subset_ZPPNP`:
  `BPP ⊆ MA ⊆ ZPP^NP`.
* `Cslib.Complexity.ZPPNP_subset_SigmaP_two_inter_PiP_two`: `ZPP^NP ⊆ Σ₂P ∩ Π₂P`.
* `Cslib.Complexity.exists_mem_ZPPNP_notMem_SIZE`:
  unconditional fixed-polynomial Boolean circuit lower bounds in `ZPP^NP`.

## References

* [J.-Y. Cai, *S₂^p ⊆ ZPP^{NP}*][Cai2007]
-/

public section

namespace Cslib.Complexity

open Finset Probability Turing.MultiTapeTM BitString LinearHash CaiProgram
open scoped BigOperators

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-! ### Pairwise-independent subset isolation and union-bound arithmetic -/

section CaiCombinatorics

open Classical in
/-- **Pairwise-independent subset isolation bound**: for any pairwise-independent hash family
`h : ι → X → Out`, subset `G ⊆ Y` of finite sets in `X`, and target `b₀ : Out`,
`#G / |Out| - #G * (#Y - 1) / |Out|^2 ≤ dens {s | ∃ y₀ ∈ G, Y.filter (fun y => h s y = b₀) = {y₀}}`.
-/
private theorem sub_le_dens_filter_exists_unique_mem {ι X Out : Type*}
    [Fintype ι] [DecidableEq X] [Fintype Out] [DecidableEq Out]
    {h : ι → X → Out} (hh : IsPairwiseIndependentHash h)
    {G Y : Finset X} (hGY : G ⊆ Y) (b₀ : Out) :
    (#G : ℚ) / Fintype.card Out - #G * (#Y - 1 : ℚ) / Fintype.card Out ^ 2 ≤
      (Finset.dens {s : ι | ∃ y₀ ∈ G, Y.filter (fun y => h s y = b₀) = {y₀}} : ℚ) := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [card_empty, Nat.cast_zero, zero_div, zero_mul, sub_self]
    positivity
  have := hh.nonempty x₀ b₀
  have hpoint (s : ι) :
      (#{y ∈ G | h s y = b₀} : ℚ) - #{y ∈ G | h s y = b₀} * (#{y ∈ Y | h s y = b₀} - 1 : ℚ) ≤
        if ∃ y₀ ∈ G, Y.filter (fun y => h s y = b₀) = {y₀} then 1 else 0 := by
    have hle : #{y ∈ G | h s y = b₀} ≤ #{y ∈ Y | h s y = b₀} :=
      Finset.card_le_card (Finset.filter_subset_filter _ hGY)
    rcases hG1 : #{y ∈ G | h s y = b₀} with _ | _ | k
    · split_ifs <;> norm_num
    · rcases eq_or_lt_of_le (show 1 ≤ #{y ∈ Y | h s y = b₀} by omega) with hY1 | hY2
      · obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hG1
        have hy₀G : y₀ ∈ G := (mem_filter.mp (hy₀ ▸ mem_singleton_self y₀)).1
        have hYeq : Y.filter (fun y => h s y = b₀) = {y₀} :=
          (Finset.eq_of_subset_of_card_le (hy₀ ▸ Finset.filter_subset_filter _ hGY)
            (by rw [← hY1, Finset.card_singleton])).symm
        rw [ite_eq_left ⟨y₀, hy₀G, hYeq⟩, ← hY1]
        norm_num
      · have : (2 : ℚ) ≤ #{y ∈ Y | h s y = b₀} := by exact_mod_cast hY2
        simp only [Nat.cast_succ, Nat.cast_zero, zero_add]
        split_ifs <;> linarith
    · have : (2 : ℚ) ≤ #{y ∈ Y | h s y = b₀} := by exact_mod_cast (show 2 ≤ _ by omega)
      have : (2 : ℚ) ≤ (k + 2 : ℕ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
      split_ifs <;> nlinarith
  have hcell (s : ι) :
      (#{y ∈ G | h s y = b₀} : ℚ) * (#{y ∈ Y | h s y = b₀} - 1 : ℚ) =
        ∑ y₀ ∈ G, ∑ y ∈ Y.erase y₀, if h s y₀ = b₀ ∧ h s y = b₀ then (1 : ℚ) else 0 := by
    have hinner (y₀ : X) (hy₀G : y₀ ∈ G) :
        (∑ y ∈ Y.erase y₀, if h s y₀ = b₀ ∧ h s y = b₀ then (1 : ℚ) else 0) =
          if h s y₀ = b₀ then (#{y ∈ Y | h s y = b₀} : ℚ) - 1 else 0 := by
      split_ifs with hsy₀
      · have hmem : y₀ ∈ Y.filter (fun y => h s y = b₀) := mem_filter.mpr ⟨hGY hy₀G, hsy₀⟩
        simp only [hsy₀, true_and, Finset.sum_boole, Finset.filter_erase,
          Finset.card_erase_of_mem hmem, Nat.cast_sub (Finset.one_le_card.mpr ⟨y₀, hmem⟩),
          Nat.cast_one]
      · simp only [hsy₀, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hexpPair :
      𝔼 s : ι, (#{y ∈ G | h s y = b₀} : ℚ) * (#{y ∈ Y | h s y = b₀} - 1 : ℚ) =
        #G * (#Y - 1 : ℚ) / Fintype.card Out ^ 2 := by
    simp_rw [hcell]
    rw [expect_sum_comm]
    refine (Finset.sum_congr rfl fun y₀ hy₀G => ?_).trans (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc])
    rw [expect_sum_comm, Finset.sum_congr rfl fun y hy => by
      rw [Fintype.expect_boole,
        hh.dens_filter_apply_eq_and_apply_eq (Finset.ne_of_mem_erase hy).symm b₀ b₀,
        NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_natCast],
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (hGY hy₀G),
      Nat.cast_sub (Finset.one_le_card.mpr ⟨y₀, hGY hy₀G⟩), Nat.cast_one, div_eq_mul_inv]
  rw [← hh.expect_card_filter_apply_eq (𝕜 := ℚ) G b₀, ← hexpPair, ← expect_sub_distrib,
    ← Fintype.expect_boole]
  exact expect_le_expect fun s _ => hpoint s

/-- In round `t ≤ m` with hash dimension `d + 1` (`t + d = m`), if `#Y ≤ 2 ^ d` and
`#G > 2 ^ (d - 1)` (`G ⊆ Y`), then at most `15 / 16` of affine hash seeds of length
`(d + 1) * m + (d + 1)` fail to isolate a unique `y₀ ∈ G` inside `Y`. -/
private theorem card_filter_seed_not_isolates_le {m t d : ℕ} (htd : t + d = m)
    {G Y : Finset (BitString m)} (hGY : G ⊆ Y)
    (hY : 2 ^ t * Y.card ≤ 2 ^ m) (hG : 2 ^ m < 2 ^ (t + 1) * G.card) :
    16 * #{s : BitString ((d + 1) * m + (d + 1)) |
      ¬ ∃ y₀ ∈ G, Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
        {y₀}} ≤ 15 * 2 ^ ((d + 1) * m + (d + 1)) := by
  classical
  have hiso := sub_le_dens_filter_exists_unique_mem
    ((isPairwiseIndependentHash_affineHash (d + 1) m).comp_seedEquiv
      (affineSeedEquiv (d + 1) m)) hGY (0 : BitString (d + 1))
  let good : Finset (BitString ((d + 1) * m + (d + 1))) := univ.filter fun s =>
    ∃ y₀ ∈ G, Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) = {y₀}
  have hgoodEq : good = univ.filter fun s =>
      ∃ y₀ ∈ G, Y.filter (fun y => LinearHash.affineHash (affineSeedEquiv (d + 1) m s) y = 0) =
        {y₀} :=
    Finset.filter_congr fun s _ => exists_congr fun _ => and_congr_right fun _ => by
      rw [Finset.filter_congr fun y _ => hashZero_ofFn s y]
  rw [← hgoodEq, Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast,
    NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hiso
  have h2m : 2 ^ m = 2 ^ t * 2 ^ d := by rw [← htd, pow_add]
  have hYle : Y.card ≤ 2 ^ d :=
    Nat.le_of_mul_le_mul_left (h2m ▸ hY) (pow_pos (by decide) _)
  have hGgt : 2 ^ d < 2 * G.card :=
    Nat.lt_of_mul_lt_mul_left (a := 2 ^ t) (by
      rw [← pow_add, htd]
      simpa only [pow_succ, mul_assoc] using hG)
  have hD : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
  have hY_q : (#Y : ℚ) ≤ (2 : ℚ) ^ d := by exact_mod_cast hYle
  have hG_q : (2 : ℚ) ^ d < 2 * (#G : ℚ) := by exact_mod_cast hGgt
  have hquarter : (1 : ℚ) / 16 ≤ (good.card : ℚ) / (2 : ℚ) ^ ((d + 1) * m + (d + 1)) := by
    push_cast at hiso
    refine le_trans ?_ hiso
    have hOut : (2 : ℚ) ^ (d + 1) = 2 * (2 : ℚ) ^ d := by
      rw [pow_succ']
    rw [hOut, div_sub_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hG_q.le) (show (0 : ℚ) ≤ 2 * (2 : ℚ) ^ d - (#Y - 1) by
      linarith)]
  have hgood_bound : 2 ^ ((d + 1) * m + (d + 1)) ≤ 16 * good.card := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hquarter
    exact_mod_cast (by linarith : (2 : ℚ) ^ ((d + 1) * m + (d + 1)) ≤ 16 * (good.card : ℚ))
  have hcomp : good.card +
      #{s : BitString ((d + 1) * m + (d + 1)) |
        ¬ ∃ y₀ ∈ G, Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
          {y₀}} = 2 ^ ((d + 1) * m + (d + 1)) := by
    rw [Finset.card_filter_add_card_filter_not, card_univ, BitString.card]
  omega

/-- Arithmetic union bound: across all `m + 1` rounds and all `2 ^ mZ` candidate NO witnesses,
`k = 16 * (m + mZ + 4)` trials with per-trial error `15 / 16` give total failure fraction at most
`1 / 16`. -/
private theorem cai_union_arith (m mZ : ℕ) :
    16 * (m + 1) * 2 ^ mZ * 15 ^ caiTrials m mZ ≤ 16 ^ caiTrials m mZ := by
  have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self (n := m)
  have h16 : 2 * 15 ^ 16 ≤ 16 ^ 16 := by decide
  have hpow : (2 * 15 ^ 16) ^ (m + mZ + 4) ≤ (16 ^ 16) ^ (m + mZ + 4) :=
    Nat.pow_le_pow_left h16 (m + mZ + 4)
  have hlhs : 16 * (m + 1) * 2 ^ mZ * 15 ^ caiTrials m mZ ≤ (2 * 15 ^ 16) ^ (m + mZ + 4) := by
    rw [caiTrials]
    calc 16 * (m + 1) * 2 ^ mZ * 15 ^ (16 * (m + mZ + 4))
        ≤ 16 * 2 ^ m * 2 ^ mZ * 15 ^ (16 * (m + mZ + 4)) := by gcongr
      _ = 2 ^ (m + mZ + 4) * (15 ^ 16) ^ (m + mZ + 4) := by
          rw [pow_add, pow_add, show (2 : ℕ) ^ 4 = 16 from by decide, ← pow_mul]
          ring
      _ = (2 * 15 ^ 16) ^ (m + mZ + 4) := by rw [← mul_pow]
  refine hlhs.trans (hpow.trans_eq ?_)
  rw [← pow_mul, caiTrials]

end CaiCombinatorics

/-! ### Zero-error soundness and probabilistic round-halving completeness -/

section CaiAnalysis

private theorem card_filter_ofFn_congr {n m : ℕ} (h : n = m) (P : List Bool → Prop)
    [DecidablePred fun r : BitString n => P (List.ofFn r)]
    [DecidablePred fun r : BitString m => P (List.ofFn r)] :
    #{r : BitString n | P (List.ofFn r)} = #{r : BitString m | P (List.ofFn r)} := by
  subst h
  convert rfl

private theorem card_filter_ofFn_append_eq (a b : ℕ) (P : List Bool → Prop)
    [DecidablePred fun r : BitString (a + b) => P (List.ofFn r)]
    [∀ u : BitString a, DecidablePred fun v : BitString b => P (List.ofFn u ++ List.ofFn v)] :
    #{r : BitString (a + b) | P (List.ofFn r)} =
      ∑ u : BitString a, #{v : BitString b | P (List.ofFn u ++ List.ofFn v)} := by
  classical
  convert BitString.card_filter_ofFn_add a b (fun u v => P (u ++ v)) using 1
  · exact congrArg Finset.card (Finset.filter_congr fun r _ => by simp only [List.take_append_drop])
  · exact Finset.sum_congr rfl fun _ _ => by convert rfl

/-- Zero-error soundness invariant on `caiStateAt`: every counterexample in `sideZ` has length
`q(|enc a|)`, and `result` never disagrees with `a ∈ A`. -/
private theorem caiStateAt_soundness {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    {V_raw : List Bool × List Bool → Bool}
    (hagree : ∀ a w, V_raw (enc a, w) = V (a, w))
    (hS : IsS2PVerifier enc p q V A) (a : α) (coins : List Bool) (t : ℕ) :
    let st := caiStateAt enc p q V_raw a t coins
    (∀ z ∈ st.sideZ, z.length = q.eval (enc a).length) ∧
      (st.result = some true → a ∈ A) ∧
      (st.result = some false → a ∉ A) := by
  induction t with
  | zero =>
    rw [caiStateAt_zero]
    exact ⟨(fun _ h => nomatch h), (fun h => by simp at h), (fun h => by simp at h)⟩
  | succ t ih =>
    rcases ih with ⟨hzLen, htrue, hfalse⟩
    have hspec := caiStateAt_succ_spec enc p q V_raw a t coins
    dsimp only at hspec ⊢
    split_ifs at hspec with hres
    · rcases hspec with ⟨hresEq, hsideEq⟩
      rw [hresEq, hsideEq]
      exact ⟨hzLen, htrue, hfalse⟩
    · rcases hspec with ⟨hnoY, hresEq, hsideEq⟩ | ⟨T, hTlen, -, hZ⟩
      · rw [hresEq, hsideEq]
        refine ⟨hzLen, fun h => by simp at h, fun _ ha => ?_⟩
        obtain ⟨yStar, hyLen, hyStar⟩ := (hS a).1 ha
        exact hnoY ⟨yStar, hyLen, fun z hz => (hagree a _).trans (hyStar z (hzLen z hz))⟩
      · rcases hZ with ⟨hnoZ, hresEq, hsideEq⟩ | ⟨z, hzL, -, hresEq, hsideEq⟩
        · rw [hresEq, hsideEq]
          refine ⟨hzLen, fun _ => by_contra fun ha => ?_, fun h => by simp at h⟩
          obtain ⟨zStar, hzStarLen, hzStar⟩ := (hS a).2 ha
          exact hnoZ ⟨zStar, hzStarLen, fun y hy => (hagree a _).trans (hzStar y (hTlen y hy))⟩
        · rw [hresEq, hsideEq]
          refine ⟨fun w hw => (List.mem_append.mp hw).elim (hzLen w) fun hw' => ?_,
            fun h => by simp at h, fun h => by simp at h⟩
          rw [List.mem_singleton.mp hw']
          exact hzL

/-- Surviving YES-witness set `Y(S)` at state `st` for raw verifier `V_raw` and instance `a`. -/
private def survivingY (V_raw : List Bool × List Bool → Bool) (a : α)
    (enc : α ↪ List Bool) (m : ℕ) (sideZ : List (List Bool)) : Finset (BitString m) :=
  univ.filter fun y => sideZ.all fun z => V_raw (enc a, List.ofFn y ++ z)

private def goodAt (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) : Prop :=
  let st := caiStateAt enc p q V_raw a t coins
  st.result.isSome ∨
    2 ^ t * (survivingY V_raw a enc (p.eval (enc a).length) st.sideZ).card ≤
      2 ^ p.eval (enc a).length

private def blockBadForZ (enc : α ↪ List Bool)
    (V_raw : List Bool × List Bool → Bool) (a : α) (m mZ d : ℕ)
    (Y : Finset (BitString m)) (z : BitString mZ)
    (w : BitString (caiRoundBits m mZ)) : Prop :=
  ∀ i : Fin (caiTrials m mZ),
    ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
      Y.filter (fun y => hashZero (d + 1) m
        ((List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)))
        (List.ofFn y) = true) = {y₀}

open Classical in
private theorem round_step_fail_implies {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) (t : ℕ)
    (u : BitString (t * caiRoundBits (p.eval (enc a).length) (q.eval (enc a).length)))
    (w : BitString (caiRoundBits (p.eval (enc a).length) (q.eval (enc a).length)))
    (v : BitString ((p.eval (enc a).length - t) *
      caiRoundBits (p.eval (enc a).length) (q.eval (enc a).length)))
    (hfail : ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ (List.ofFn w ++ List.ofFn v))) :
    let m := p.eval (enc a).length
    let mZ := q.eval (enc a).length
    let Y := survivingY V_raw a enc m (caiStateAt enc p q V_raw a t (List.ofFn u)).sideZ
    ∃ z : BitString mZ,
      2 ^ m < 2 ^ (t + 1) *
        (Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true).card ∧
      blockBadForZ enc V_raw a m mZ (m - t) Y z w := by
  dsimp only
  let m := p.eval (enc a).length
  let mZ := q.eval (enc a).length
  let d := m - t
  set coins := List.ofFn u ++ (List.ofFn w ++ List.ofFn v)
  have hstU : caiStateAt enc p q V_raw a t coins = caiStateAt enc p q V_raw a t (List.ofFn u) :=
    caiStateAt_append_left enc p q V_raw a t (List.ofFn u) _ List.length_ofFn.ge
  have hspec := caiStateAt_succ_spec enc p q V_raw a t coins
  dsimp only at hspec
  rw [hstU] at hspec
  set st := caiStateAt enc p q V_raw a t (List.ofFn u)
  set st' := caiStateAt enc p q V_raw a (t + 1) coins
  have hnotRes : ¬ st.result.isSome = true := fun htr => by
    rw [ite_eq_left htr] at hspec
    exact hfail (Or.inl ((congrArg Option.isSome hspec.1).trans htr))
  rw [ite_eq_right hnotRes] at hspec
  rcases hspec with ⟨-, hres', -⟩ | ⟨T, -, hTcap, hZ⟩
  · exact (hfail (Or.inl (congrArg Option.isSome hres'))).elim
  rcases hZ with ⟨-, hres', -⟩ | ⟨zList, hzLen, hzKillsT, -, hside'⟩
  · exact (hfail (Or.inl (congrArg Option.isSome hres'))).elim
  let zVec : BitString mZ := BitString.ofList mZ zList
  have hzVec : List.ofFn zVec = zList := BitString.ofFn_ofList hzLen
  refine ⟨zVec, Nat.lt_of_not_le fun hle => hfail (Or.inr ?_), fun i ⟨y₀, hy₀G, hiso⟩ => ?_⟩
  · have hsurv : survivingY V_raw a enc m st'.sideZ =
        (survivingY V_raw a enc m st.sideZ).filter fun y =>
          V_raw (enc a, List.ofFn y ++ List.ofFn zVec) = true := by
      ext y
      simp only [st', hside', survivingY, mem_filter, mem_univ, true_and, List.all_append,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, hzVec]
    change 2 ^ (t + 1) * (survivingY V_raw a enc m st'.sideZ).card ≤ 2 ^ m
    rwa [hsurv]
  · have hseed : (BitString.listBlock (caiStride m)
          (BitString.listBlock (caiRoundBits m mZ) coins t) i.val).take ((d + 1) * m + (d + 1)) =
        (List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)) := by
      rw [show BitString.listBlock (caiRoundBits m mZ) coins t = List.ofFn w by
        simp only [BitString.listBlock, coins, List.drop_left' List.length_ofFn,
          List.take_left' List.length_ofFn],
        BitString.listBlock_ofFn]
    have hkill := hzKillsT (List.ofFn y₀) <|
      hTcap i.val i.isLt (List.ofFn y₀) List.length_ofFn
        (hseed.symm ▸ (mem_filter.mp (hiso.ge (mem_singleton_self y₀))).2)
        (List.all_eq_true.mp (mem_filter.mp (mem_filter.mp hy₀G).1).2)
        (fun y hyLen hyHash hyAll => by
          have hyVec : List.ofFn (BitString.ofList m y) = y := BitString.ofFn_ofList hyLen
          have hyF : BitString.ofList m y ∈ {y₀} :=
            hiso.le (mem_filter.mpr
              ⟨mem_filter.mpr ⟨mem_univ _, List.all_eq_true.mpr (hyVec.symm ▸ hyAll)⟩,
                hseed ▸ hyVec.symm ▸ hyHash⟩)
          rw [← hyVec, mem_singleton.mp hyF])
    rw [← hzVec, (mem_filter.mp hy₀G).2] at hkill
    exact Bool.noConfusion hkill

open Classical in
/-- For fixed surviving set `Y` of size `≤ 2 ^ (m - t)` and heavy counterexample `z`, at most
`(15 / 16) ^ k` of round coin blocks fail to isolate some `y₀ ∈ Y` agreeing with `z` across all
`k = caiTrials m mZ` independent trials. -/
private theorem card_filter_blockBadForZ_le {V_raw : List Bool × List Bool → Bool} (a : α)
    {t m mZ d : ℕ} (htd : t + d = m)
    {Y : Finset (BitString m)} (hYcard : 2 ^ t * Y.card ≤ 2 ^ m)
    {z : BitString mZ}
    (hz' : 2 ^ m < 2 ^ (t + 1) *
      (Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true).card) :
    16 ^ caiTrials m mZ *
        #{w : BitString (caiRoundBits m mZ) | blockBadForZ enc V_raw a m mZ d Y z w} ≤
      15 ^ caiTrials m mZ * 2 ^ caiRoundBits m mZ := by
  set k := caiTrials m mZ
  set S := caiStride m
  set sLen := (d + 1) * m + (d + 1)
  let badSeed (s : List Bool) : Prop :=
    ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
      Y.filter (fun y => hashZero (d + 1) m s (List.ofFn y) = true) = {y₀}
  have hlenTake : sLen ≤ S := by
    have : d + 1 ≤ m + 1 := by omega
    dsimp only [sLen, S, caiStride]
    nlinarith
  have hiso : 16 * #{s : BitString sLen | badSeed (List.ofFn s)} ≤ 15 * 2 ^ sLen := by
    convert card_filter_seed_not_isolates_le htd (Finset.filter_subset _ _) hYcard hz'
  have hbadS : 16 * #{s : BitString S | badSeed ((List.ofFn s).take sLen)} ≤ 15 * 2 ^ S := by
    calc 16 * #{s : BitString S | badSeed ((List.ofFn s).take sLen)}
        = 2 ^ (S - sLen) * (16 * #{s : BitString sLen | badSeed (List.ofFn s)}) := by
            rw [BitString.card_filter_take hlenTake badSeed]
            ring
      _ ≤ 2 ^ (S - sLen) * (15 * 2 ^ sLen) := Nat.mul_le_mul_left _ hiso
      _ = 15 * (2 ^ (S - sLen) * 2 ^ sLen) := by ring
      _ = 15 * 2 ^ S := by rw [← pow_add, Nat.sub_add_cancel hlenTake]
  have hblock : #{w : BitString (caiRoundBits m mZ) | blockBadForZ enc V_raw a m mZ d Y z w} =
      #{s : BitString S | badSeed ((List.ofFn s).take sLen)} ^ k := by
    rw [← BitString.card_filter_forall_block k S fun s => badSeed ((List.ofFn s).take sLen)]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  rw [hblock, ← mul_pow]
  exact (Nat.pow_le_pow_left hbadS _).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm S])

open Classical in
/-- Fixed-prefix single-round failure bound: conditioning on the coins `u` of the first `t` rounds,
at most `2 ^ mZ * (15 / 16) ^ k` of the remaining suffixes fail in round `t + 1`. -/
private theorem card_filter_round_fail_of_prefix_le {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t : ℕ} (htm : t ≤ p.eval (enc a).length)
    (u : BitString (t * caiRoundBits (p.eval (enc a).length) (q.eval (enc a).length))) :
    let m := p.eval (enc a).length
    let mZ := q.eval (enc a).length
    let R := caiRoundBits m mZ
    let d := m - t
    16 ^ caiTrials m mZ * #{wv : BitString (R + d * R) |
        goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
          ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)} ≤
      2 ^ mZ * 15 ^ caiTrials m mZ * 2 ^ (R + d * R) := by
  dsimp only
  let m := p.eval (enc a).length
  let mZ := q.eval (enc a).length
  let k := caiTrials m mZ
  let R := caiRoundBits m mZ
  let d := m - t
  let st := caiStateAt enc p q V_raw a t (List.ofFn u)
  let P (cs : List Bool) : Prop := goodAt enc p q V_raw a t cs ∧ ¬ goodAt enc p q V_raw a (t + 1) cs
  have hstU (wv : List Bool) : caiStateAt enc p q V_raw a t (List.ofFn u ++ wv) = st :=
    caiStateAt_append_left enc p q V_raw a t (List.ofFn u) wv List.length_ofFn.ge
  by_cases hactive : ¬ st.result.isSome = true ∧ goodAt enc p q V_raw a t (List.ofFn u)
  · set Y := survivingY V_raw a enc m st.sideZ
    have hYcard : 2 ^ t * Y.card ≤ 2 ^ m := hactive.2.resolve_left hactive.1
    let badZ := (univ : Finset (BitString mZ)).filter fun z =>
      2 ^ m < 2 ^ (t + 1) *
        (Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true).card
    let badW := badZ.biUnion fun z => univ.filter (blockBadForZ enc V_raw a m mZ d Y z)
    have hsumV : #{wv : BitString (R + d * R) | P (List.ofFn u ++ List.ofFn wv)} ≤
        badW.card * 2 ^ (d * R) := by
      rw [card_filter_ofFn_append_eq R (d * R) fun wv => P (List.ofFn u ++ wv)]
      refine (Finset.sum_le_sum (g := fun w => if w ∈ badW then 2 ^ (d * R) else 0)
        fun w _ => ?_).trans_eq
        (by simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul])
      split_ifs with hw
      · exact (Finset.card_le_univ _).trans_eq BitString.card
      · exact Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun v _ ⟨_, hnf⟩ => by
            obtain ⟨z, hz1, hz2⟩ := round_step_fail_implies a t u w v hnf
            exact hw (mem_biUnion.mpr
              ⟨z, mem_filter.mpr ⟨mem_univ _, hz1⟩, mem_filter.mpr ⟨mem_univ _, hz2⟩⟩)))
    have hbadW : 16 ^ k * badW.card ≤ 2 ^ mZ * 15 ^ k * 2 ^ R := by
      calc 16 ^ k * badW.card
          ≤ ∑ z ∈ badZ, 16 ^ k * #{w : BitString R | blockBadForZ enc V_raw a m mZ d Y z w} := by
            rw [← Finset.mul_sum]
            exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ badZ, 15 ^ k * 2 ^ R := Finset.sum_le_sum fun z hz =>
            card_filter_blockBadForZ_le a (Nat.add_sub_of_le htm) hYcard (mem_filter.mp hz).2
        _ ≤ 2 ^ mZ * (15 ^ k * 2 ^ R) := by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq BitString.card)
        _ = 2 ^ mZ * 15 ^ k * 2 ^ R := by ring
    calc 16 ^ k * _ ≤ (16 ^ k * badW.card) * 2 ^ (d * R) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ hsumV
      _ ≤ (2 ^ mZ * 15 ^ k * 2 ^ R) * 2 ^ (d * R) := Nat.mul_le_mul_right _ hbadW
      _ = 2 ^ mZ * 15 ^ k * 2 ^ (R + d * R) := by rw [pow_add, mul_assoc]
  · rw [Finset.filter_eq_empty_iff.mpr fun wv _ ⟨hgw, hnwv⟩ => by
        by_cases hres : st.result.isSome = true
        · have hspec := caiStateAt_succ_spec enc p q V_raw a t (List.ofFn u ++ List.ofFn wv)
          dsimp only at hspec
          rw [hstU, ite_eq_left hres] at hspec
          exact hnwv (Or.inl ((congrArg Option.isSome hspec.1).trans hres))
        · exact hactive ⟨hres, by simpa only [goodAt, hstU] using hgw⟩,
      Finset.card_empty, mul_zero]
    exact Nat.zero_le _

open Classical in
/-- Single-round failure bound across all total coin strings `r`: in any round `t ≤ m`, at most a
`2 ^ mZ * (15 / 16) ^ caiTrials m mZ` fraction of coin strings transition from `goodAt t` to
`¬ goodAt (t + 1)`. -/
private theorem card_filter_round_fail_le {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t : ℕ} (htm : t ≤ p.eval (enc a).length) :
    let m := p.eval (enc a).length
    let mZ := q.eval (enc a).length
    16 ^ caiTrials m mZ * #{r : BitString ((m + 1) * caiRoundBits m mZ) |
        goodAt enc p q V_raw a t (List.ofFn r) ∧ ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} ≤
      2 ^ mZ * 15 ^ caiTrials m mZ * 2 ^ ((m + 1) * caiRoundBits m mZ) := by
  dsimp only
  set m := p.eval (enc a).length
  set mZ := q.eval (enc a).length
  set k := caiTrials m mZ
  set R := caiRoundBits m mZ
  set d := m - t
  have hsplitLen : (m + 1) * R = t * R + (R + d * R) := by
    rw [show m + 1 = t + (1 + d) from by omega, add_mul, one_add_mul]
  rw [card_filter_ofFn_congr hsplitLen fun cs =>
      goodAt enc p q V_raw a t cs ∧ ¬ goodAt enc p q V_raw a (t + 1) cs,
    card_filter_ofFn_append_eq (t * R) (R + d * R) fun cs =>
      goodAt enc p q V_raw a t cs ∧ ¬ goodAt enc p q V_raw a (t + 1) cs,
    Finset.mul_sum]
  calc _ ≤ ∑ _u : BitString (t * R), 2 ^ mZ * 15 ^ k * 2 ^ (R + d * R) :=
        Finset.sum_le_sum fun u _ => card_filter_round_fail_of_prefix_le a htm u
    _ = 2 ^ (t * R) * (2 ^ mZ * 15 ^ k * 2 ^ (R + d * R)) := by
        rw [Finset.sum_const, smul_eq_mul, card_univ, BitString.card]
    _ = 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * R) := by
        rw [hsplitLen, pow_add]
        ring

open Classical in
private theorem card_filter_not_goodAt_le {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) :
    16 * #{r : BitString ((caiCoinPoly p q).eval (enc a).length) |
      ¬ goodAt enc p q V_raw a (p.eval (enc a).length + 1) (List.ofFn r)} ≤
      2 ^ (caiCoinPoly p q).eval (enc a).length := by
  set m := p.eval (enc a).length
  set mZ := q.eval (enc a).length
  set k := caiTrials m mZ
  set R := caiRoundBits m mZ
  have heval : (caiCoinPoly p q).eval (enc a).length = (m + 1) * R :=
    caiCoinPoly_eval p q (enc a).length
  rw [card_filter_ofFn_congr heval fun cs => ¬ goodAt enc p q V_raw a (m + 1) cs, heval]
  have hcover : (univ.filter fun r : BitString ((m + 1) * R) =>
        ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)) ⊆
      (Finset.range (m + 1)).biUnion fun t =>
        univ.filter fun r : BitString ((m + 1) * R) =>
          goodAt enc p q V_raw a t (List.ofFn r) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r) := by
    intro r hr
    by_contra hnone
    have hall : ∀ t ≤ m + 1, goodAt enc p q V_raw a t (List.ofFn r) := fun t ht => by
      induction t with
      | zero => exact Or.inr (by
          simp only [pow_zero, one_mul, caiStateAt_zero, survivingY, List.all_nil, filter_true,
            card_univ, BitString.card, le_refl])
      | succ t ih =>
        by_contra hnt
        exact hnone (mem_biUnion.mpr ⟨t, mem_range.mpr (Nat.lt_of_succ_le ht),
          mem_filter.mpr ⟨mem_univ _, ih (Nat.le_of_succ_le ht), hnt⟩⟩)
    exact (mem_filter.mp hr).2 (hall (m + 1) le_rfl)
  have hsumAll :
      16 ^ k * #{r : BitString ((m + 1) * R) | ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)} ≤
        (m + 1) * 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * R) := by
    calc _ ≤ ∑ t ∈ Finset.range (m + 1), 16 ^ k *
            #{r : BitString ((m + 1) * R) | goodAt enc p q V_raw a t (List.ofFn r) ∧
              ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} := by
          rw [← Finset.mul_sum]
          exact Nat.mul_le_mul_left _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
      _ ≤ ∑ _t ∈ Finset.range (m + 1), 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * R) :=
          Finset.sum_le_sum fun t ht =>
            card_filter_round_fail_le a (Nat.lt_succ_iff.mp (mem_range.mp ht))
      _ = (m + 1) * 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * R) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_range]
          ring
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by decide : 0 < 16) k)
  calc 16 ^ k * (16 * _) = 16 * (16 ^ k * _) := by ring
    _ ≤ 16 * ((m + 1) * 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * R)) := Nat.mul_le_mul_left _ hsumAll
    _ = (16 * (m + 1) * 2 ^ mZ * 15 ^ k) * 2 ^ ((m + 1) * R) := by ring
    _ ≤ 16 ^ k * 2 ^ ((m + 1) * R) := Nat.mul_le_mul_right _ (cai_union_arith m mZ)

private theorem caiFn_isSome_of_goodAt {p q : Polynomial ℕ} {V_raw : List Bool × List Bool → Bool}
    {a : α} {coins : List Bool}
    (hr : goodAt enc p q V_raw a (p.eval (enc a).length + 1) coins) :
    (caiFn enc p q V_raw (a, coins)).isSome = true := by
  classical
  rw [caiFn_spec]
  set m := p.eval (enc a).length
  rcases hr with hres | hYcard
  · rw [ite_eq_left hres]
    exact hres
  · split_ifs with hres hY
    · exact hres
    · obtain ⟨y, hyLen, hyAll⟩ := hY
      have hpos : 0 < (survivingY V_raw a enc m
          (caiStateAt enc p q V_raw a (m + 1) coins).sideZ).card :=
        Finset.card_pos.mpr ⟨BitString.ofList m y, mem_filter.mpr ⟨mem_univ _,
          List.all_eq_true.mpr (by simpa only [BitString.ofFn_ofList hyLen] using hyAll)⟩⟩
      rw [pow_succ, mul_assoc] at hYcard
      have h2m : 0 < 2 ^ m := pow_pos (by decide) _
      nlinarith
    · rfl

private theorem caiDecidesWithZeroError {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    {V_raw : List Bool × List Bool → Bool}
    (hagree : ∀ a w, V_raw (enc a, w) = V (a, w))
    (hS : IsS2PVerifier enc p q V A) :
    DecidesWithZeroError enc (caiCoinPoly p q) (caiFn enc p q V_raw) A := by
  classical
  intro a
  set m := p.eval (enc a).length
  set totalCoins := (caiCoinPoly p q).eval (enc a).length
  constructor
  · intro r b hb
    rw [caiFn_spec] at hb
    have hsound := caiStateAt_soundness hagree hS a (List.ofFn r) (m + 1)
    split_ifs at hb with hres hY
    · cases b
      · exact ⟨fun h => absurd h Bool.false_ne_true, fun ha => (hsound.2.2 hb ha).elim⟩
      · exact ⟨fun _ => hsound.2.1 hb, fun _ => rfl⟩
    · simp only [Option.some.injEq] at hb
      subst hb
      refine ⟨fun h => absurd h Bool.false_ne_true, fun ha => (hY ?_).elim⟩
      obtain ⟨yStar, hyLen, hyStar⟩ := (hS a).1 ha
      exact ⟨yStar, hyLen, fun z hz => (hagree a _).trans (hyStar z (hsound.1 z hz))⟩
  · have hfail_le : #{r : BitString totalCoins |
          (caiFn enc p q V_raw (a, List.ofFn r)).isSome ≠ true} ≤
        #{r : BitString totalCoins | ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)} :=
      Finset.card_le_card fun r hr => by
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        exact fun hg => hr (caiFn_isSome_of_goodAt hg)
    have hfail16 : 16 * #{r : BitString totalCoins |
        (caiFn enc p q V_raw (a, List.ofFn r)).isSome ≠ true} ≤ 2 ^ totalCoins :=
      (Nat.mul_le_mul_left 16 hfail_le).trans (card_filter_not_goodAt_le a)
    have hsum : acceptCount (fun x => (caiFn enc p q V_raw x).isSome) a totalCoins +
        #{r : BitString totalCoins | (caiFn enc p q V_raw (a, List.ofFn r)).isSome ≠ true} =
        2 ^ totalCoins := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (BitString totalCoins)))
        fun r => (caiFn enc p q V_raw (a, List.ofFn r)).isSome = true
      simp only [← ne_eq] at hc
      convert hc using 2
      · rw [acceptCount]
      · rw [Finset.card_univ, BitString.card]
    omega

end CaiAnalysis

/-! ### Main results: `S₂P ⊆ ZPP^NP`, `MA ⊆ ZPP^NP`, and `ZPP^NP ⊄ SIZE(O(n ^ k))` -/

/-- **Relativized Cai's theorem (verifier form):** every problem `A` with an `O`-oracle `S₂`
verifier `(p, q, V)` is decided in zero-error probabilistic polynomial time with some oracle
`O' ∈ NP^O`, uniformly across arbitrary instance encodings `enc` ([Cai][Cai2007]). -/
theorem exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier
    {O : Set (List Bool)} {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle O V (encProd enc encBits) encBool)
    (hS : IsS2PVerifier enc p q V A) :
    ∃ O' ∈ NPWithOracle O encBits, A ∈ ZPPWithOracle O' enc := by
  obtain ⟨g, hg, hagree⟩ := hV.exists_bool_extension
  let V_raw : List Bool × List Bool → Bool := fun x => g (encProd encBits encBits x)
  have hagree' : ∀ a w, V_raw (enc a, w) = V (a, w) := fun a w => by
    simpa only [V_raw, encProd_apply, encBits_apply] using hagree (a, w)
  exact ⟨caiOracle V_raw, caiOracle_mem_NPWithOracle hg,
    ⟨caiCoinPoly p q, caiFn enc p q V_raw,
      computableInPolyTimeWithOracle_caiFn enc p q V_raw,
      caiDecidesWithZeroError hagree' hS⟩⟩

/-- **Cai's theorem (`S₂P ⊆ ZPP^(encCNF '' SAT)`):** every problem in `S₂P` is decided in
zero-error probabilistic polynomial time with the canonical `NP`-complete oracle
`encCNF '' SAT`, uniformly across arbitrary instance encodings `enc` ([Cai][Cai2007]). -/
theorem S2P_subset_ZPPWithOracle_image_SAT (enc : α ↪ List Bool) :
    S2P enc ⊆ ZPPWithOracle (encCNF '' SAT) enc := by
  intro B ⟨p, q, V, hV, hS⟩
  obtain ⟨O', hO', hBO'⟩ :=
    exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier
      (hV.computableInPolyTimeWithOracle ∅) hS
  rw [NPWithOracle_eq_NP empty_mem_P] at hO'
  exact (ZPPNP_eq_ZPPWithOracle_image_SAT enc).subset (mem_ZPPNP.mpr ⟨O', hO', hBO'⟩)

/-- **Cai's theorem (`S₂P ⊆ ZPP^NP`):** every problem in symmetric alternation is decided in
zero-error probabilistic polynomial time with an `NP` oracle ([Cai][Cai2007]). -/
theorem S2P_subset_ZPPNP (enc : α ↪ List Bool) : S2P enc ⊆ ZPPNP enc :=
  (S2P_subset_ZPPWithOracle_image_SAT enc).trans
    (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- **`MA ⊆ ZPP^NP`**, combining Russell–Sundaram (`MA ⊆ S₂P`) with Cai's theorem
([Cai][Cai2007]). -/
theorem MA_subset_ZPPNP (enc : α ↪ List Bool) : MA enc ⊆ ZPPNP enc :=
  (MA_subset_S2P (enc := enc)).trans (S2P_subset_ZPPNP enc)

/-- **`BPP ⊆ ZPP^NP`** (via `Oracle/ZPPNP`'s Zachos–Heller theorem `BPP ⊆ ZPP^(encCNF '' SAT)`). -/
theorem BPP_subset_ZPPNP (enc : α ↪ List Bool) : BPP enc ⊆ ZPPNP enc :=
  (BPP_subset_ZPPWithOracle_image_SAT enc).trans (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- `ZPP^NP ⊆ Σ₂P ∩ Π₂P`. -/
theorem ZPPNP_subset_SigmaP_two_inter_PiP_two (enc : α ↪ List Bool) :
    ZPPNP enc ⊆ SigmaP 2 enc ∩ PiP 2 enc :=
  Set.iUnion₂_subset fun _ hO => ZPPWithOracle_subset_SigmaP_two_inter_PiP_two hO enc

/-- **Unconditional fixed-polynomial Boolean circuit lower bound in `ZPP^NP`:** for every
`k : ℕ`, `ZPP^NP ⊄ SIZE(O(n ^ k))` ([Cai][Cai2007]). -/
theorem exists_mem_ZPPNP_notMem_SIZE (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ZPPNP encBits ∧
      ∀ c, L ∉ Cslib.Circuits.Boolean.SIZE fun n => c * (n + 1) ^ k := by
  obtain ⟨L, hLS2P, hLnot⟩ := exists_mem_S2P_notMem_SIZE k
  exact ⟨L, S2P_subset_ZPPNP encBits hLS2P, hLnot⟩

end Cslib.Complexity
