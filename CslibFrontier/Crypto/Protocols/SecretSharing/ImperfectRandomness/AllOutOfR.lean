/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomness.OddSources
public import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomness.ZeroSumPads
public import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Probability.PMF.UniformImage
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# All-out-of-r sharing with imperfect randomness

The construction of STOC submission 886 [Aggarwal2026STOC], Section 5, equations
(7)–(9), Theorem 5.1 and Lemmas 5.2–5.4 (PDF pp. 10–11). An active subset is
nonempty, the pads are the actual zero-sum pads on `V^n`, and the source is the
common `OddSources.source`, with odd active subsets at indices in `T`.

## Main definitions

* `source`, `share`, `reconstruct`: the source family and the tagged sharing scheme.
* `view`, `viewKeys`, `coalitionView`: complete joint observations and equation (9).

## Main results

* `reconstruct_shares`: correctness for every ambient key.
* `view_law`, `coalition_privacy`: the exact uniform view and all proper coalitions.
* `card_keys`, `source_minEntropy_at_bit_size`: exact support size and entropy.
* `binary_separation`: existence with the four guarantees of Theorem 5.1, including sharp
  extraction bounds.

Field operations have their algebraic meaning; fixed choices of bases and
coordinate bijections carry no bit-runtime assertion.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness.AllOutOfR

open Finset
open scoped Cslib.Probability.PMF

variable {V : Type*} {n : ℕ}

/-- Every nonempty set of active parties is an ambient branch. -/
abbrev Branch (n : ℕ) := {S : Finset (Fin (n + 1)) // S.Nonempty}

/-- A key is a nonempty active set and an actual pad index. -/
abbrev Key (V : Type*) (n : ℕ) := OddSources.Key (Branch n) (Index V n)

/-- The extra Boolean is the visible activation tag (`true` means active). -/
structure Share (V : Type*) where
  /-- Whether the party added its message term to the pad. -/
  active : Bool
  /-- The field element sent to the party. -/
  value : V
  deriving DecidableEq

/-- A share represented by its activation tag and field element. -/
private def shareEquiv (V : Type*) : Bool × V ≃ Share V where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.active, x.value)
  left_inv _ := rfl
  right_inv _ := rfl

@[no_expose] instance [Fintype V] : Fintype (Share V) :=
  Fintype.ofEquiv _ (shareEquiv V)

/-- The odd class used by the common complementary source family. -/
@[expose] def oddBranches (n : ℕ) : Finset (Branch n) :=
  univ.filter fun S => Odd S.val.card

/-- Two full patterns with identical visible parts and parity are identical. -/
private theorem eq_of_pattern_parity (j : Fin (n + 1)) {S S' : Finset (Fin (n + 1))}
    (h : S.subtype (· ≠ j) = S'.subtype (· ≠ j)) (hp : Odd S.card ↔ Odd S'.card) : S = S' := by
  have he : S.erase j = S'.erase j := by
    simpa only [subtype_map, filter_ne'] using
      congrArg (·.map (Function.Embedding.subtype (· ≠ j))) h
  have hcard (R : Finset (Fin (n + 1))) : R.card = (R.erase j).card + if j ∈ R then 1 else 0 := by
    by_cases hr : j ∈ R
    · simp only [hr, ↓reduceIte, card_erase_add_one hr]
    · simp only [hr, ↓reduceIte, add_zero, erase_eq_of_notMem hr]
  have hj : j ∈ S ↔ j ∈ S' := by
    have := hcard S
    have := hcard S'
    rw [Nat.odd_iff, Nat.odd_iff] at hp
    grind
  exact Finset.ext fun i => if hij : i = j then hij ▸ hj else by
    simpa [hij, ne_comm] using Iff.of_eq (congrArg (i ∈ ·) he)

/-- Complete a visible pattern with prescribed parity by choosing the omitted tag. -/
private def completePattern (j : Fin (n + 1)) (R : Finset (Others j)) (odd : Bool) :
    Finset (Fin (n + 1)) :=
  let lifted := R.map (Function.Embedding.subtype (· ≠ j))
  if (Odd R.card ↔ odd = true) then lifted else insert j lifted

/-- Completing a pattern does not change its visible part. -/
@[simp] private theorem pattern_completePattern (j : Fin (n + 1)) (R : Finset (Others j))
    (odd : Bool) : (completePattern j R odd).subtype (· ≠ j) = R := by
  ext i
  simp only [Finset.mem_subtype, completePattern]
  split_ifs <;> simp [i.property]

/-- Completion has exactly the specified parity. -/
@[simp] private theorem odd_completePattern (j : Fin (n + 1)) (R : Finset (Others j))
    (odd : Bool) : Odd (completePattern j R odd).card ↔ odd = true := by
  simp only [completePattern]
  split_ifs with h
  · simpa using h
  · rw [card_insert_of_notMem (notMem_map_subtype_of_not_property R (by simp)), card_map,
      Nat.odd_add_one]
    tauto

/-- Completion is nonempty exactly when it can be an ambient branch. -/
private theorem completePattern_nonempty (j : Fin (n + 1)) (R : Finset (Others j))
    (odd : Bool) (h : R.Nonempty ∨ odd = true) : (completePattern j R odd).Nonempty := by
  rcases h with ⟨i, hi⟩ | rfl
  · exact ⟨i, Finset.mem_subtype.mp (by simpa only [pattern_completePattern] using hi)⟩
  · exact ne_empty_iff_nonempty.mp fun he => by
      simpa [he] using (odd_completePattern j R true).mpr rfl

/-- The odd branches are in bijection with all visible patterns. -/
theorem card_oddBranches (n : ℕ) : (oddBranches n).card = 2 ^ n := by
  classical
  let j := Fin.last n
  simpa [card_others] using card_bij (s := oddBranches n) (t := (univ : Finset (Finset (Others j))))
    (fun S _ => S.val.subtype (· ≠ j)) (fun _ _ => mem_univ _)
    (fun S hS S' hS' h => Subtype.ext <| eq_of_pattern_parity j h <| by simp_all [oddBranches])
    (fun R _ => ⟨⟨completePattern j R true, completePattern_nonempty j R true (Or.inr rfl)⟩,
      by simp [oddBranches], pattern_completePattern j R true⟩)

/-- There are exactly `2^(n+1)-1` nonempty subsets of the parties. -/
theorem card_branch (n : ℕ) : Fintype.card (Branch n) = 2 ^ (n + 1) - 1 := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.ne_empty_iff_nonempty.symm),
    Fintype.card_subtype_compl]
  simp

/-- The even class has one fewer member than the odd class. -/
theorem card_evenBranches (n : ℕ) : (univ \ oddBranches n).card = 2 ^ n - 1 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_branch, card_oddBranches, pow_succ]
  have := Nat.one_le_two_pow (n := n)
  omega

/-- Odd branches exist, including a singleton active set. -/
theorem oddBranches_nonempty (n : ℕ) : (oddBranches n).Nonempty :=
  ⟨⟨{Fin.last n}, singleton_nonempty _⟩, by simp [oddBranches]⟩

/-- A pair of active parties witnesses a nonempty even branch. -/
theorem evenBranches_nonempty (hn : 1 ≤ n) : (univ \ oddBranches n).Nonempty :=
  ⟨⟨{⟨0, by omega⟩, Fin.last n}, by simp⟩,
    by simp [oddBranches, Fin.ext_iff, show 0 ≠ n by omega]⟩

/-- The actual sources from equation (8), without extra dealer randomness. -/
@[expose] noncomputable def source [Fintype V] [DecidableEq V] [Nonempty V]
    (hn : 1 ≤ n) (T : Finset (Index V n)) : PMF (Key V n) :=
  OddSources.source (oddBranches n) (oddBranches_nonempty n) (evenBranches_nonempty hn) T

/-- Equation (7): inactive parties get their tagged pad; active parties add `γ_j m`. -/
@[expose] def share [Field V] (γ : Fin (n + 1) → V) (m : V) (k : Key V n)
    (j : Fin (n + 1)) : Share V :=
  ⟨decide (j ∈ k.branch.val), pad k.index j + if j ∈ k.branch.val then γ j * m else 0⟩

/-- Reconstruction reads the active set from the tags and divides the value sum by
its coefficient sum. -/
@[expose] def reconstruct [Field V] (γ : Fin (n + 1) → V)
    (x : Fin (n + 1) → Share V) : V :=
  (∑ j, (x j).value) / (∑ j ∈ univ.filter (fun j => (x j).active), γ j)

/-- The coefficient of a nonempty subset of an independent family cannot vanish. -/
theorem coefficient_ne_zero [Field V] [Algebra (ZMod 2) V]
    {γ : Fin (n + 1) → V} (hγ : LinearIndependent (ZMod 2) γ)
    (S : Branch n) : ∑ j ∈ S.val, γ j ≠ 0 := fun h =>
  let ⟨j, hj⟩ := S.property
  one_ne_zero (linearIndependent_iff'.mp hγ S.val (fun _ => 1) (by simpa using h) j hj)

/-- Lemma 5.2's sum identity, on every ambient key. -/
theorem sum_share [Field V] (γ : Fin (n + 1) → V) (m : V) (k : Key V n) :
    (∑ j, (share γ m k j).value) = (∑ j ∈ k.branch.val, γ j) * m := by
  simp [share, sum_add_distrib, sum_pad, ← sum_mul]

/-- All parties reconstruct for every ambient key, not merely source-supported keys. -/
theorem reconstruct_shares [Field V] [Algebra (ZMod 2) V]
    {γ : Fin (n + 1) → V} (hγ : LinearIndependent (ZMod 2) γ)
    (m : V) (k : Key V n) : reconstruct γ (share γ m k) = m := by
  rw [reconstruct, sum_share]
  simpa [share, filter_mem_eq_inter] using mul_div_cancel_left₀ m (coefficient_ne_zero hγ k.branch)

/-- A joint view consists of the observed active set and all observed values. -/
@[ext] structure View (V : Type*) {n : ℕ} (j : Fin (n + 1)) where
  /-- The observed active parties. -/
  active : Finset (Others j)
  /-- The observed field elements. -/
  values : Others j → V

/-- A view represented by its active set and observed field elements. -/
private def viewEquiv (V : Type*) (j : Fin (n + 1)) :
    Finset (Others j) × (Others j → V) ≃ View V j where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.active, x.values)
  left_inv _ := rfl
  right_inv _ := rfl

@[no_expose] instance [Fintype V] (j : Fin (n + 1)) : Fintype (View V j) :=
  Fintype.ofEquiv _ (viewEquiv V j)

@[no_expose] instance [DecidableEq V] (j : Fin (n + 1)) : DecidableEq (View V j) :=
  (viewEquiv V j).symm.decidableEq

/-- Joint observation of every party except `j`. This records every share and tag. -/
@[expose] def view [Field V] (γ : Fin (n + 1) → V) (m : V) (j : Fin (n + 1))
    (k : Key V n) : View V j :=
  ⟨k.branch.val.subtype (· ≠ j), fun i => (share γ m k i.val).value⟩

/-- A nonempty activation set invisible to the coalition is exactly the omitted singleton. -/
private theorem pattern_eq_empty_iff (j : Fin (n + 1)) (S : Branch n) :
    S.val.subtype (· ≠ j) = ∅ ↔ S.val = {j} := by
  rw [subtype_eq_empty, ← S.property.subset_singleton_iff, subset_singleton_iff']
  exact forall_congr' fun _ => not_imp_not

/-- A supported key is uniquely determined by the entire joint view. -/
theorem view_injective_on [Field V] [Fintype V] [DecidableEq V]
    (γ : Fin (n + 1) → V) (m : V) (j : Fin (n + 1)) (T : Finset (Index V n)) :
    Set.InjOn (view γ m j) (OddSources.keys (oddBranches n) T) := by
  intro k hk k' hk' h
  have hp : k.branch.val.subtype (· ≠ j) = k'.branch.val.subtype (· ≠ j) := congrArg View.active h
  have hu : k.index = k'.index := padProjection_injective j <| funext fun i => by
    have hm : i.val ∈ k.branch.val ↔ i.val ∈ k'.branch.val := by
      simpa only [Finset.mem_subtype] using Iff.of_eq (congrArg (i ∈ ·) hp)
    simpa [view, share, padProjection, hm] using congrFun (congrArg View.values h) i
  refine OddSources.Key.ext (Subtype.ext (eq_of_pattern_parity j hp ?_)) hu
  simp only [Finset.mem_coe, OddSources.mem_keys, oddBranches, mem_filter, mem_univ,
    true_and] at hk hk'
  rw [hk, hk', hu]

/-- Exactly the message-independent support in equation (9). -/
@[expose] def viewKeys [AddCommGroup V] [Fintype V] [DecidableEq V]
    (j : Fin (n + 1)) (T : Finset (Index V n)) : Finset (View V j) :=
  univ.filter fun x => x.active.Nonempty ∨
    (x.active = ∅ ∧ x.values ∈ T.image (padProjection j))

/-- A source-supported view belongs to equation (9). -/
private theorem view_mem_viewKeys [Field V] [Fintype V] [DecidableEq V]
    (γ : Fin (n + 1) → V) (m : V) (j : Fin (n + 1)) (T : Finset (Index V n))
    (k : Key V n) (hk : k ∈ OddSources.keys (oddBranches n) T) :
    view γ m j k ∈ viewKeys j T := by
  simp only [viewKeys, mem_filter, mem_univ, true_and, view]
  refine (k.branch.val.subtype (· ≠ j)).eq_empty_or_nonempty.symm.imp id fun he => ?_
  have hs := (pattern_eq_empty_iff j k.branch).mp he
  exact ⟨he, mem_image.mpr ⟨k.index, by simpa [OddSources.mem_keys, oddBranches, hs] using hk,
    funext fun i => by simp [share, hs, i.property, padProjection]⟩⟩

/-- Every point of (9) is attained by a supported key, with no message constraint. -/
private theorem exists_key_of_mem_viewKeys [Field V] [Fintype V] [DecidableEq V]
    (γ : Fin (n + 1) → V) (m : V) (j : Fin (n + 1)) (T : Finset (Index V n))
    (x : View V j) (hx : x ∈ viewKeys j T) :
    ∃ k ∈ OddSources.keys (oddBranches n) T, view γ m j k = x := by
  obtain ⟨u, hu⟩ := (padProjection_bijective (V := V) j).surjective
    fun i => x.values i - if i ∈ x.active then γ i.val * m else 0
  have hnon : x.active.Nonempty ∨ decide (u ∈ T) = true :=
    (mem_filter.mp hx).2.imp id fun ⟨he, hz⟩ => by
      obtain ⟨v, hv, hveq⟩ := mem_image.mp hz
      have huv : u = v := padProjection_injective j (by simp [hu, ← hveq, he])
      simpa [huv] using hv
  let S : Branch n := ⟨completePattern j x.active (decide (u ∈ T)),
    completePattern_nonempty j x.active _ hnon⟩
  refine ⟨⟨S, u⟩, by simp [OddSources.mem_keys, oddBranches, S],
    View.ext (pattern_completePattern j x.active _) (funext fun i => ?_)⟩
  have hi : i.val ∈ S.val ↔ i ∈ x.active := by rw [← Finset.mem_subtype, pattern_completePattern]
  simpa [view, share, padProjection, hi] using
    congrArg (· + if i ∈ x.active then γ i.val * m else 0) (congrFun hu i)

/-- Equation (9) is the bijective image of the source support under the joint view. -/
theorem image_view_keys [Field V] [Fintype V] [DecidableEq V]
    (γ : Fin (n + 1) → V) (m : V) (j : Fin (n + 1)) (T : Finset (Index V n)) :
    (OddSources.keys (oddBranches n) T).image (view γ m j) = viewKeys j T := by
  ext x
  simp only [mem_image]
  exact ⟨fun ⟨k, hk, h⟩ => h ▸ view_mem_viewKeys γ m j T k hk,
    exists_key_of_mem_viewKeys γ m j T x⟩

/-- The nonempty visible patterns supply a supported view for every index set. -/
theorem viewKeys_nonempty [AddCommGroup V] [Fintype V] [DecidableEq V]
    (hn : 1 ≤ n) (j : Fin (n + 1)) (T : Finset (Index V n)) :
    (viewKeys (V := V) j T).Nonempty := by
  have hc : 0 < (univ : Finset (Others j)).card := by
    rw [card_univ, card_others]
    omega
  exact ⟨⟨univ, fun _ => 0⟩, mem_filter.mpr ⟨mem_univ _, Or.inl (card_pos.mp hc)⟩⟩

open Cslib.Probability in
/-- Lemma 5.3 as an equality of actual PMFs: the whole joint view is uniform on (9). -/
theorem view_law [Field V] [Fintype V] [DecidableEq V]
    (hn : 1 ≤ n) (γ : Fin (n + 1) → V) (m : V) (j : Fin (n + 1))
    (T : Finset (Index V n)) :
    (source hn T).map (view γ m j) =
      PMF.uniformOfFinset (viewKeys j T) (viewKeys_nonempty hn j T) := by
  rw [source, OddSources.source, PMF.map_uniformOfFinset_of_injOn _ _
    (view_injective_on γ m j T)]
  ext x
  simp only [PMF.uniformOfFinset_apply, image_view_keys]

/-- The joint view of any `n` parties is independent of the message. -/
theorem view_privacy [Field V] [Fintype V] [DecidableEq V]
    (hn : 1 ≤ n) (γ : Fin (n + 1) → V) (j : Fin (n + 1))
    (T : Finset (Index V n)) (m m' : V) :
    (source hn T).map (view γ m j) = (source hn T).map (view γ m' j) := by
  rw [view_law, view_law]

/-- Project a joint view to a coalition avoiding the omitted party. -/
private def projectView (j : Fin (n + 1)) (J : Finset (Fin (n + 1)))
    (hj : j ∉ J) (x : View V j) : J → Share V :=
  fun i =>
    let visible : Others j := ⟨i.val, fun he => hj (he ▸ i.property)⟩
    ⟨decide (visible ∈ x.active), x.values visible⟩

/-- A proper coalition observes every one of its shares and activation tags. -/
@[expose] def coalitionView [Field V] (γ : Fin (n + 1) → V) (m : V)
    (J : Finset (Fin (n + 1))) (k : Key V n) : J → Share V :=
  fun i => share γ m k i.val

/-- All proper coalitions have joint perfect privacy, by projection from Lemma 5.3. -/
theorem coalition_privacy [Field V] [Fintype V] [DecidableEq V]
    (hn : 1 ≤ n) (γ : Fin (n + 1) → V) (T : Finset (Index V n))
    (J : Finset (Fin (n + 1))) (hJ : J ≠ univ) (m m' : V) :
    (source hn T).map (coalitionView γ m J) =
      (source hn T).map (coalitionView γ m' J) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, j ∉ J := by simpa [Finset.eq_univ_iff_forall] using hJ
  have hp (m : V) : projectView j J hj ∘ view γ m j = coalitionView γ m J :=
    funext fun k => funext fun i => by simp [projectView, view, coalitionView, share]
  simpa only [PMF.map_comp, hp] using
    congrArg (·.map (projectView j J hj)) (view_privacy hn γ j T m m')

/-- The exact key-set cardinality, before choosing a binary field. -/
theorem card_key [Fintype V] (n : ℕ) :
    Fintype.card (Key V n) = (2 ^ (n + 1) - 1) * Fintype.card V ^ n := by
  simp [Key, Index, card_branch]

/-- Equation (8): exact support size, not only upper and lower estimates. -/
theorem card_keys [Fintype V] [DecidableEq V] (T : Finset (Index V n)) :
    (OddSources.keys (oddBranches n) T).card =
      (2 ^ n - 1) * Fintype.card (Index V n) + T.card := by
  rw [OddSources.card_keys, card_oddBranches, card_branch, pow_succ]
  have h1 := Nat.one_le_two_pow (n := n)
  rw [show 2 ^ n * 2 - 1 - 2 ^ n = 2 ^ n - 1 by omega]
  zify [h1, card_le_univ T]
  ring

/-- Every flat support has between `(2^n-1)N` and `2^n N` points. -/
theorem card_keys_bounds [Fintype V] [DecidableEq V] (T : Finset (Index V n)) :
    (2 ^ n - 1) * Fintype.card (Index V n) ≤
      (OddSources.keys (oddBranches n) T).card ∧
    (OddSources.keys (oddBranches n) T).card ≤ 2 ^ n * Fintype.card (Index V n) := by
  rw [card_keys]
  have := card_le_univ T
  have := Nat.sub_add_cancel (Nat.one_le_two_pow (n := n))
  exact ⟨by omega, by nlinarith⟩

open Cslib.Probability in
/-- Flat-source min-entropy in bits, valid for the actual common source. -/
theorem source_minEntropy [Nonempty V] [Fintype V] [DecidableEq V]
    (hn : 1 ≤ n) (T : Finset (Index V n)) :
    Real.logb 2 ((2 ^ n - 1) * Fintype.card (Index V n) : ℕ) ≤
      PMF.minEntropy (source hn T) := by
  rw [source, OddSources.source, PMF.minEntropy_uniformOfFinset]
  have ha : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  exact Real.logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast Nat.mul_pos ha Fintype.card_pos)
    (by exact_mod_cast (card_keys_bounds (V := V) T).1)

/-- Theorem 5.1's exact key size over a field of `2^b` elements. -/
theorem card_key_at_bit_size [Fintype V] {b : ℕ} (hV : Fintype.card V = 2 ^ b) :
    Fintype.card (Key V n) = (2 ^ (n + 1) - 1) * 2 ^ (n * b) := by
  rw [card_key, hV, ← pow_mul, Nat.mul_comm b n]

/-- A share has exactly the cardinality of a `(b+1)`-bit string. -/
theorem card_share_at_bit_size [Fintype V] {b : ℕ} (hV : Fintype.card V = 2 ^ b) :
    Fintype.card (Share V) = 2 ^ (b + 1) := by
  rw [← Fintype.card_congr (shareEquiv V)]
  simp [hV, pow_succ, Nat.mul_comm]

open Cslib.Probability in
/-- The exact entropy lower bound of Theorem 5.1, item 2. -/
theorem source_minEntropy_at_bit_size [Nonempty V] [Fintype V] [DecidableEq V]
    (hn : 1 ≤ n) {b : ℕ} (hV : Fintype.card V = 2 ^ b)
    (T : Finset (Index V n)) :
    (n * b : ℕ) + Real.logb 2 (2 ^ n - 1 : ℕ) ≤ PMF.minEntropy (source hn T) := by
  have ha : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hc : Fintype.card (Index V n) = 2 ^ (n * b) := by
    simp [Index, hV, ← pow_mul, Nat.mul_comm]
  have h := source_minEntropy (V := V) hn T
  rw [hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_mul (by exact_mod_cast ha.ne') (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, add_comm] at h
  exact h

open Cslib.Probability in
/-- Exact source sizes and flatness on binary fields (Theorem 5.1, items 1–2). -/
theorem flat_sources_at_bit_size [Nonempty V] [Fintype V] [DecidableEq V]
    (hn : 1 ≤ n) {b : ℕ} (hV : Fintype.card V = 2 ^ b) (T : Finset (Index V n)) :
    ∃ (K : Finset (Key V n)) (hK : K.Nonempty),
      source hn T = PMF.uniformOfFinset K hK ∧
      K.card = (2 ^ n - 1) * 2 ^ (n * b) + T.card ∧
      (2 ^ n - 1) * 2 ^ (n * b) ≤ K.card ∧ K.card ≤ 2 ^ n * 2 ^ (n * b) := by
  have hc : Fintype.card (Index V n) = 2 ^ (n * b) := by
    simp [Index, hV, ← pow_mul, Nat.mul_comm]
  exact ⟨OddSources.keys (oddBranches n) T,
    OddSources.keys_nonempty _ (oddBranches_nonempty n) (evenBranches_nonempty hn) T,
    rfl, by rw [card_keys, hc], by simpa only [hc] using card_keys_bounds (V := V) T⟩

/-- The full coalition cannot be private for two distinct messages: reconstruction
recovers the secret on every key. This rules out an accidental vacuous privacy notion. -/
theorem full_view_not_private [Field V] [Algebra (ZMod 2) V]
    {γ : Fin (n + 1) → V} (hγ : LinearIndependent (ZMod 2) γ)
    (p : PMF (Key V n)) {m m' : V} (hmm' : m ≠ m') :
    p.map (share γ m) ≠ p.map (share γ m') := by
  intro h
  have hh : PMF.pure m = PMF.pure m' := by
    simpa [PMF.map_comp, Function.comp_def, reconstruct_shares hγ, Function.const_def] using
      congrArg (·.map (reconstruct γ)) h
  have hv := congrArg (· m) hh
  simp [PMF.pure_apply, hmm', eq_comm] at hv

open Cslib.Probability in
/-- Theorem 5.1, item 3: every positive-length string extractor fails on an
actual source, with the exact `1/(2(2^r-1))` error bound. -/
theorem no_string_extractor [Nonempty V] [Fintype V] [DecidableEq V]
    (hn : 1 ≤ n) (ℓ : ℕ) (hℓ : 0 < ℓ) (ext : Key V n → (Fin ℓ → Bool)) :
    ∃ T, (1 : ℝ) / (2 * (2 ^ (n + 1) - 1 : ℕ)) ≤
      dist ((source hn T).map ext) (PMF.uniformOfFintype (Fin ℓ → Bool)) := by
  simpa only [source, card_branch] using
    OddSources.no_string_extractor (oddBranches n) (oddBranches_nonempty n)
      (evenBranches_nonempty hn) ⟨2 ^ n - 1, by
        have := Nat.one_le_two_pow (n := n)
        rw [card_branch, pow_succ]
        omega⟩ ℓ hℓ ext

open Cslib.Probability in
/-- Theorem 5.1, item 4: a constructed balanced function of the actual pad index
has the matching all-source upper bound, attained on some source. -/
theorem exists_tight_index_extractor [Nonempty V] [Fintype V] [DecidableEq V]
    (hn : 1 ≤ n) {b : ℕ} (hb : 1 ≤ b) (hV : Fintype.card V = 2 ^ b) :
    ∃ g : Index V n → Bool,
      (univ.filter fun u => g u = true).card = (univ.filter fun u => g u = false).card ∧
      (∀ T, dist ((source hn T).map (fun k => g k.index))
        (PMF.uniformOfFintype Bool) ≤ (1 : ℝ) / (2 * (2 ^ (n + 1) - 1 : ℕ))) ∧
      (∃ T, dist ((source hn T).map (fun k => g k.index))
        (PMF.uniformOfFintype Bool) = (1 : ℝ) / (2 * (2 ^ (n + 1) - 1 : ℕ))) := by
  have h1 := Nat.one_le_two_pow (n := n)
  simpa only [source, card_branch] using
    OddSources.exists_tight_index_extractor (oddBranches n) (oddBranches_nonempty n)
      (evenBranches_nonempty hn) (2 ^ n - 1)
      (Or.inr ⟨by grind [card_oddBranches], card_evenBranches n⟩)
      (by simpa [Index, hV, ← pow_mul] using even_two.pow_of_ne_zero (by positivity : b * n ≠ 0))

open Cslib.Probability in
/-- The attained tight bound on literal one-bit strings, matching item 3 at `ℓ=1`. -/
theorem exists_tight_one_bit_index_extractor [Nonempty V] [Fintype V] [DecidableEq V]
    (hn : 1 ≤ n) {b : ℕ} (hb : 1 ≤ b) (hV : Fintype.card V = 2 ^ b) :
    ∃ g : Index V n → (Fin 1 → Bool),
      (univ.filter fun u => g u 0 = true).card =
        (univ.filter fun u => g u 0 = false).card ∧
      (∀ T, dist ((source hn T).map (fun k => g k.index))
        (PMF.uniformOfFintype (Fin 1 → Bool)) ≤
          (1 : ℝ) / (2 * (2 ^ (n + 1) - 1 : ℕ))) ∧
      (∃ T, dist ((source hn T).map (fun k => g k.index))
        (PMF.uniformOfFintype (Fin 1 → Bool)) =
          (1 : ℝ) / (2 * (2 ^ (n + 1) - 1 : ℕ))) := by
  classical
  obtain ⟨g, hbalance, hu, T, ht⟩ := exists_tight_index_extractor hn hb hV
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  have hd (S : Finset (Index V n)) :
      dist ((source hn S).map fun k _ => g k.index) (PMF.uniformOfFintype (Fin 1 → Bool)) =
        dist ((source hn S).map fun k => g k.index) (PMF.uniformOfFintype Bool) := by
    rw [← PMF.uniformOfFintype_map_equiv e, ← PMF.dist_map_of_injective _ _ e.injective,
      PMF.map_comp]
    rfl
  exact ⟨fun u _ => g u, hbalance, fun S => (hd S).le.trans (hu S), T, (hd T).trans ht⟩

private noncomputable def fieldScheme [Field V] [Algebra (ZMod 2) V]
    [Fintype V] [DecidableEq V] (hn : 1 ≤ n) (γ : Fin (n + 1) → V)
    (hγ : LinearIndependent (ZMod 2) γ) :
    AccessScheme V (Key V n) (Fin (n + 1)) (fun _ => Share V) where
  access := AccessStructure.all (Fin (n + 1))
  sources := Set.range (source (V := V) hn)
  share k m := share γ m k
  reconstruct J x := if hJ : J = univ then
    reconstruct γ fun j => x ⟨j, hJ.symm ▸ mem_univ j⟩ else 0
  correct k m J hJ := by
    have h := (AccessStructure.all_authorized_iff_eq_univ J).mp hJ
    subst J
    rw [dite_eq_left (rfl : (univ : Finset (Fin (n + 1))) = univ)]
    exact reconstruct_shares hγ m k
  view_indist P hP J hJ m m' := by
    obtain ⟨T, rfl⟩ := hP
    exact coalition_privacy hn γ T J
      (hJ ∘ (AccessStructure.all_authorized_iff_eq_univ J).mpr) m m'

/-- Independent coefficients exist in the specified Galois field for every `b ≥ n+1`.
They are selected from an actual finite-dimensional basis. -/
theorem exists_coefficients {b : ℕ} (hb : n + 1 ≤ b) :
    ∃ γ : Fin (n + 1) → GaloisField 2 b, LinearIndependent (ZMod 2) γ := by
  have hd : n + 1 ≤ Module.finrank (ZMod 2) (GaloisField 2 b) := by
    rw [GaloisField.finrank 2 (by omega)]
    exact hb
  exact ⟨_, (Module.finBasis (ZMod 2) (GaloisField 2 b)).linearIndependent.comp
    (Fin.castLE hd) (Fin.castLE_injective hd)⟩

open scoped Classical in
open Cslib.Probability in
/-- Existence with the four guarantees of Theorem 5.1 of STOC submission 886.
The concrete field maps satisfy `reconstruct_shares` and `coalition_privacy`.
For `r=n+1 ≥ 2` and `b ≥ r` the coefficients, literal message/share encodings,
source laws and tight index extractor all exist without linking assumptions.
Every proper coalition has joint privacy. All positive output lengths are covered
by the extraction lower bound; the matching one-bit upper bound is attained. -/
theorem binary_separation (n b : ℕ) (hn : 1 ≤ n) (hb : n + 1 ≤ b) :
    let V := GaloisField 2 b
    let : Fintype V := Fintype.ofFinite _
    ∃ scheme : AccessScheme (Fin b → Bool) (Key V n) (Fin (n + 1))
        (fun _ => Fin (b + 1) → Bool),
      scheme.access = AccessStructure.all (Fin (n + 1)) ∧
      scheme.sources = Set.range (source hn) ∧
      Fintype.card (Key V n) = (2 ^ (n + 1) - 1) * 2 ^ (n * b) ∧
      (∀ T : Finset (Index V n), ∃ (K : Finset (Key V n)) (hK : K.Nonempty),
        source hn T = PMF.uniformOfFinset K hK ∧
        K.card = (2 ^ n - 1) * 2 ^ (n * b) + T.card ∧
        (2 ^ n - 1) * 2 ^ (n * b) ≤ K.card ∧ K.card ≤ 2 ^ n * 2 ^ (n * b)) ∧
      (∀ T : Finset (Index V n),
        (n * b : ℕ) + Real.logb 2 (2 ^ n - 1 : ℕ) ≤ PMF.minEntropy (source hn T)) ∧
      (∀ ℓ : ℕ, 0 < ℓ → ∀ ext : Key V n → (Fin ℓ → Bool),
        ∃ T, (1 : ℝ) / (2 * (2 ^ (n + 1) - 1 : ℕ)) ≤
          dist ((source hn T).map ext) (PMF.uniformOfFintype (Fin ℓ → Bool))) ∧
      (∃ g : Index V n → (Fin 1 → Bool),
        (univ.filter fun u => g u 0 = true).card =
          (univ.filter fun u => g u 0 = false).card ∧
        (∀ T, dist ((source hn T).map (fun k => g k.index))
          (PMF.uniformOfFintype (Fin 1 → Bool)) ≤ (1 : ℝ) / (2 * (2 ^ (n + 1) - 1 : ℕ))) ∧
        (∃ T, dist ((source hn T).map (fun k => g k.index))
          (PMF.uniformOfFintype (Fin 1 → Bool)) = (1 : ℝ) / (2 * (2 ^ (n + 1) - 1 : ℕ)))) := by
  classical
  let V := GaloisField 2 b
  let : Fintype V := Fintype.ofFinite _
  have hV : Fintype.card V = 2 ^ b := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 b (by omega)]
  obtain ⟨γ, hγ⟩ := exists_coefficients hb
  let em : V ≃ (Fin b → Bool) := Fintype.equivOfCardEq (by simpa using hV)
  let es : Share V ≃ (Fin (b + 1) → Bool) :=
    Fintype.equivOfCardEq (by simpa using card_share_at_bit_size hV)
  exact ⟨((fieldScheme hn γ hγ).restrictSecret em.symm em em.apply_symm_apply).mapShare fun _ => es,
    rfl, rfl, card_key_at_bit_size hV, flat_sources_at_bit_size hn hV,
    source_minEntropy_at_bit_size hn hV, no_string_extractor hn,
    exists_tight_one_bit_index_extractor hn (by omega) hV⟩

end Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness.AllOutOfR
