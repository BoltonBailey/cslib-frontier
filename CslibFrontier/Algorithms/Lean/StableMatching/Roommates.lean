/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.StableMatching.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Algorithms.Lean.StableMatching.DeferredAcceptance
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Stable roommates problem

This module formalizes the non-bipartite **stable roommates** extension of two-sided stable
matching ([GaleShapley1962]; [SchummerVohra2007], Section 10.4.3, pp. 261–262;
[GusfieldIrving1989]).

`n` agents indexed by `Fin n` each hold a strict complete preference list (`RoommatesInstance.pref`)
over `Fin n`; since matchings are fixed-point-free involutions (`RoommatesMatching n`) and blocking
pairs consist of distinct agents `i ≠ j`, stability depends only on each agent's strict ranking of
the other `n - 1` agents.

## Main definitions

* `Cslib.Algorithms.Lean.StableMatching.RoommatesMatching`: a fixed-point-free involution pairing
  the `n` agents into disjoint roommate pairs.
* `Cslib.Algorithms.Lean.StableMatching.RoommatesInstance`: strict preference lists for `n` agents.
* `RoommatesInstance.IsBlockingPair`, `RoommatesInstance.IsStable`: blocking pairs and stability.
* `RoommatesMatching.ofMatching`, `Instance.toRoommates`: bipartite embedding of a two-sided
  `Instance n` into a `RoommatesInstance (2 * n)`.
* `RoommatesInstance.cyclicInstance`, `RoommatesInstance.galeShapleyFour`: the cyclic nonexistence
  family for every `n ≥ 4` and the `4`-agent example of [GaleShapley1962] and [SchummerVohra2007],
  Section 10.4.3, pp. 261–262 (with the p. 262 column `≻_4` printed typo `2, 1, 4` corrected to
  `2, 1, 3`, and noting that nonexistence holds regardless of agent `3`'s preferences).

## Main results

* `RoommatesMatching.even`, `isEmpty_roommatesMatching_of_odd`: a roommates matching exists only
  for even `n`.
* `RoommatesMatching.eq_two`, `RoommatesInstance.exists_isStable_two`: for `n = 2`, the unique
  roommates matching is stable for every preference profile.
* `Instance.isStable_toRoommates_ofMatching_iff`, `Instance.exists_isStable_toRoommates`: every
  bipartite roommates instance arising from a two-sided market `Instance n` admits a stable
  roommates matching (via Gale–Shapley deferred acceptance).
* `RoommatesInstance.isBlockingPair_cyclicInstance_zero`,
  `RoommatesInstance.isBlockingPair_cyclicInstance_one`,
  `RoommatesInstance.isBlockingPair_cyclicInstance_two`: explicit blocking pairs whenever agent
  `0`, `1`, or `2` is matched outside `{0, 1, 2}` (matching [SchummerVohra2007], p. 262).
* `RoommatesInstance.not_exists_isStable_cyclicInstance`,
  `RoommatesInstance.not_exists_isStable_galeShapleyFour`,
  `RoommatesInstance.exists_not_exists_isStable_of_four_le`: unlike bipartite stable matching, a
  stable roommates matching need not exist for any `n ≥ 4` (in particular for every even `n ≥ 4`).

## References

* [GaleShapley1962] (primary PDF unverified)
* [GusfieldIrving1989] (primary PDF unverified)
* [SchummerVohra2007], Section 10.4.3, pp. 261–262
-/

public section

namespace Cslib.Algorithms.Lean.StableMatching

/-! ### Roommates matchings -/

/-- A perfect roommates matching on `Fin n`: a fixed-point-free involution pairing agents into
disjoint pairs. -/
@[ext]
structure RoommatesMatching (n : ℕ) where
  /-- Partner assigned to agent `i`. -/
  partner : Fin n → Fin n
  /-- No agent is matched to itself. -/
  no_fixed : ∀ i, partner i ≠ i
  /-- Pairing is symmetric: if `i` is matched to `j`, then `j` is matched to `i`. -/
  involutive : Function.Involutive partner

instance {n : ℕ} : DecidableEq (RoommatesMatching n) :=
  fun μ ν => decidable_of_iff (μ.partner = ν.partner)
    ⟨RoommatesMatching.ext, congrArg RoommatesMatching.partner⟩

namespace RoommatesMatching

variable {n : ℕ}

/-- View a roommates matching as a permutation of `Fin n`. -/
@[expose] def toPerm (μ : RoommatesMatching n) : Equiv.Perm (Fin n) :=
  μ.involutive.toPerm

@[simp] theorem toPerm_apply (μ : RoommatesMatching n) (i : Fin n) :
    μ.toPerm i = μ.partner i := rfl

@[simp] theorem partner_partner (μ : RoommatesMatching n) (i : Fin n) :
    μ.partner (μ.partner i) = i :=
  μ.involutive i

theorem partner_injective (μ : RoommatesMatching n) : Function.Injective μ.partner :=
  μ.involutive.injective

theorem partner_eq_iff (μ : RoommatesMatching n) {i j : Fin n} :
    μ.partner i = j ↔ μ.partner j = i :=
  ⟨fun h => by rw [← h, μ.partner_partner], fun h => by rw [← h, μ.partner_partner]⟩

/-- Any `n` admitting a roommates matching must be even. -/
theorem even (μ : RoommatesMatching n) : Even n := by
  let A : Finset (Fin n) := Finset.univ.filter fun i => i < μ.partner i
  let B : Finset (Fin n) := Finset.univ.filter fun i => μ.partner i < i
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    exact lt_asymm hiA hiB
  have hunion : A ∪ B = Finset.univ := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (μ.no_fixed i).symm
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun i _ => μ.partner i) ?_ ?_ ?_
    · intro i hi
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [μ.partner_partner]
    · intro i₁ _ i₂ _ h
      exact μ.partner_injective h
    · intro j hj
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨μ.partner j, ?_, μ.partner_partner j⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, μ.partner_partner]
      exact hj
  refine ⟨A.card, ?_⟩
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, ← hcard_eq] at htot
  exact htot

/-- The unique roommates matching on `2` agents, pairing `0` with `1`. -/
@[expose] def two : RoommatesMatching 2 where
  partner := ![1, 0]
  no_fixed i := by fin_cases i <;> decide
  involutive i := by fin_cases i <;> rfl

/-- On `2` agents, every roommates matching equals `RoommatesMatching.two`. -/
theorem eq_two (μ : RoommatesMatching 2) : μ = two := by
  ext i
  fin_cases i
  · have h0 : μ.partner 0 ≠ 0 := μ.no_fixed 0
    have hval := (μ.partner 0).isLt
    have hne : (μ.partner 0).val ≠ 0 := fun h => h0 (Fin.ext h)
    change (μ.partner 0).val = 1
    omega
  · have h1 : μ.partner 1 ≠ 1 := μ.no_fixed 1
    have hval := (μ.partner 1).isLt
    have hne : (μ.partner 1).val ≠ 1 := fun h => h1 (Fin.ext h)
    change (μ.partner 1).val = 0
    omega

end RoommatesMatching

/-- No roommates matching exists when the number of agents is odd. -/
theorem isEmpty_roommatesMatching_of_odd {n : ℕ} (h : Odd n) :
    IsEmpty (RoommatesMatching n) :=
  ⟨fun μ => (Nat.not_even_iff_odd.mpr h) μ.even⟩

/-! ### Stable roommates instances and stability -/

/-- A stable roommates instance with `n` agents indexed by `Fin n`. `pref i k` is agent `i`'s
`k`-th choice (rank `0` is most preferred). Stability inspects only pairs of distinct agents, so
each agent's ranking of the other `n - 1` agents is strict and complete. -/
structure RoommatesInstance (n : ℕ) where
  /-- Agent `i`'s preference list, from most to least preferred. -/
  pref : Fin n → Equiv.Perm (Fin n)

namespace RoommatesInstance

variable {n : ℕ} (I : RoommatesInstance n)

/-- The rank of agent `j` in agent `i`'s preference list (`0` is most preferred). -/
@[expose] def rank (i j : Fin n) : Fin n := (I.pref i).symm j

/-- Agent `i` strictly prefers agent `j` to agent `j'`. -/
@[expose] def Prefers (i j j' : Fin n) : Prop := I.rank i j < I.rank i j'

instance (i j j' : Fin n) : Decidable (I.Prefers i j j') :=
  inferInstanceAs (Decidable (_ < _))

/-- Distinct agents `(i, j)` block `μ` when each strictly prefers the other to its assigned
roommate in `μ`. -/
@[expose] def IsBlockingPair (μ : RoommatesMatching n) (i j : Fin n) : Prop :=
  i ≠ j ∧ I.Prefers i j (μ.partner i) ∧ I.Prefers j i (μ.partner j)

/-- A roommates matching is stable when no pair of distinct agents blocks it. -/
@[expose] def IsStable (μ : RoommatesMatching n) : Prop :=
  ∀ i j, ¬ I.IsBlockingPair μ i j

instance (μ : RoommatesMatching n) (i j : Fin n) : Decidable (I.IsBlockingPair μ i j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (μ : RoommatesMatching n) : Decidable (I.IsStable μ) :=
  inferInstanceAs (Decidable (∀ _, _))

theorem rank_injective (i : Fin n) : Function.Injective (I.rank i) :=
  (I.pref i).symm.injective

theorem isBlockingPair_symm (μ : RoommatesMatching n) (i j : Fin n) :
    I.IsBlockingPair μ i j ↔ I.IsBlockingPair μ j i :=
  ⟨fun ⟨hne, hij, hji⟩ => ⟨hne.symm, hji, hij⟩,
    fun ⟨hne, hji, hij⟩ => ⟨hne.symm, hij, hji⟩⟩

variable {I} in
/-- In a stable roommates matching, if `i` strictly prefers `j ≠ i` to its partner `μ.partner i`,
then `j` strictly prefers its own partner `μ.partner j` to `i`. -/
theorem IsStable.rank_lt {μ : RoommatesMatching n} (hμ : I.IsStable μ) {i j : Fin n}
    (hne : i ≠ j) (hi : I.rank i j < I.rank i (μ.partner i)) :
    I.rank j (μ.partner j) < I.rank j i := by
  rcases lt_trichotomy (I.rank j (μ.partner j)) (I.rank j i) with h | h | h
  · exact h
  · have hji : μ.partner j = i := I.rank_injective j h
    have hij : μ.partner i = j := (μ.partner_eq_iff).mpr hji
    rw [hij] at hi
    exact absurd hi (lt_irrefl _)
  · exact absurd ⟨hne, hi, h⟩ (hμ i j)

/-! ### `n = 2`: unique stable roommates matching -/

/-- For `n = 2`, the unique roommates matching `RoommatesMatching.two` is stable for every
preference profile. -/
theorem isStable_two (I : RoommatesInstance 2) : I.IsStable RoommatesMatching.two := by
  intro i j ⟨hne, hi, _⟩
  fin_cases i <;> fin_cases j
  · exact hne rfl
  · exact lt_irrefl _ hi
  · exact lt_irrefl _ hi
  · exact hne rfl

/-- Every `2`-agent roommates instance admits a stable roommates matching. -/
theorem exists_isStable_two (I : RoommatesInstance 2) :
    ∃ μ : RoommatesMatching 2, I.IsStable μ :=
  ⟨RoommatesMatching.two, I.isStable_two⟩

end RoommatesInstance

/-! ### Bipartite embedding of two-sided stable matching -/

section BipartiteEmbedding

variable {n : ℕ}

/-- Embed proposer `p : Fin n` as index `p.val` in `Fin (2 * n)`. -/
@[expose] def proposerIdx (p : Fin n) : Fin (2 * n) := ⟨p.val, by omega⟩

/-- Embed receiver `r : Fin n` as index `n + r.val` in `Fin (2 * n)`. -/
@[expose] def receiverIdx (r : Fin n) : Fin (2 * n) := ⟨n + r.val, by omega⟩

/-- Embed a two-sided matching `μ : Matching n` as a bipartite roommates matching on `2 * n`
agents, pairing `proposerIdx p` with `receiverIdx (μ p)`. -/
@[expose] def RoommatesMatching.ofMatching (μ : Matching n) : RoommatesMatching (2 * n) where
  partner i :=
    if h : i.val < n then
      receiverIdx (μ ⟨i.val, h⟩)
    else
      proposerIdx (μ.symm ⟨i.val - n, by omega⟩)
  no_fixed i := by
    split_ifs with h
    · intro heq
      have hv := congrArg Fin.val heq
      simp only [receiverIdx] at hv
      omega
    · intro heq
      have hv := congrArg Fin.val heq
      simp only [proposerIdx] at hv
      omega
  involutive i := by
    dsimp only
    by_cases h1 : i.val < n
    · have hnot : ¬ (receiverIdx (μ ⟨i.val, h1⟩)).val < n := by simp [receiverIdx]
      simp only [h1, hnot, ↓reduceDIte]
      ext
      have heq : (⟨(receiverIdx (μ ⟨i.val, h1⟩)).val - n, by omega⟩ : Fin n) =
          μ ⟨i.val, h1⟩ := Fin.ext (by simp [receiverIdx])
      simp only [proposerIdx, heq, Equiv.symm_apply_apply]
    · have hlt : (proposerIdx (μ.symm ⟨i.val - n, by omega⟩)).val < n :=
        (μ.symm ⟨i.val - n, by omega⟩).isLt
      simp only [h1, hlt, ↓reduceDIte]
      ext
      have heq : (⟨(proposerIdx (μ.symm ⟨i.val - n, by omega⟩)).val, hlt⟩ : Fin n) =
          μ.symm ⟨i.val - n, by omega⟩ := Fin.ext rfl
      simp only [receiverIdx, heq, Equiv.apply_symm_apply]
      omega

@[simp] theorem RoommatesMatching.ofMatching_proposerIdx (μ : Matching n) (p : Fin n) :
    (RoommatesMatching.ofMatching μ).partner (proposerIdx p) = receiverIdx (μ p) := by
  simp [RoommatesMatching.ofMatching, proposerIdx]

@[simp] theorem RoommatesMatching.ofMatching_receiverIdx (μ : Matching n) (r : Fin n) :
    (RoommatesMatching.ofMatching μ).partner (receiverIdx r) = proposerIdx (μ.symm r) := by
  have hnot : ¬ (receiverIdx r).val < n := by simp [receiverIdx]
  simp only [RoommatesMatching.ofMatching, hnot, ↓reduceDIte]
  congr 1
  ext
  simp [receiverIdx]

private def proposerPerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) where
  toFun k :=
    if h : k.val < n then
      receiverIdx (π ⟨k.val, h⟩)
    else
      proposerIdx ⟨k.val - n, by omega⟩
  invFun j :=
    if h : j.val < n then
      ⟨n + j.val, by omega⟩
    else
      ⟨(π.symm ⟨j.val - n, by omega⟩).val, by omega⟩
  left_inv k := by
    dsimp only
    by_cases h1 : k.val < n
    · have hnot : ¬ (receiverIdx (π ⟨k.val, h1⟩)).val < n := by simp [receiverIdx]
      simp only [h1, hnot, ↓reduceDIte]
      ext
      have heq : (⟨(receiverIdx (π ⟨k.val, h1⟩)).val - n, by omega⟩ : Fin n) =
          π ⟨k.val, h1⟩ := Fin.ext (by simp [receiverIdx])
      simp [heq]
    · have hk := k.isLt
      have hlt : (proposerIdx (⟨k.val - n, by omega⟩ : Fin n)).val < n := by
        simp only [proposerIdx]; omega
      simp only [h1, hlt, ↓reduceDIte]
      ext
      simp only [proposerIdx]
      omega
  right_inv j := by
    dsimp only
    by_cases h1 : j.val < n
    · have hnot : ¬ n + j.val < n := by omega
      simp only [h1, hnot, ↓reduceDIte]
      ext
      simp [proposerIdx]
    · have hlt : (π.symm ⟨j.val - n, by omega⟩).val < n :=
        (π.symm ⟨j.val - n, by omega⟩).isLt
      simp only [h1, hlt, ↓reduceDIte]
      ext
      have heq : (⟨(π.symm ⟨j.val - n, by omega⟩).val, hlt⟩ : Fin n) =
          π.symm ⟨j.val - n, by omega⟩ := Fin.ext rfl
      simp only [receiverIdx, heq, Equiv.apply_symm_apply]
      omega

private def receiverPerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) where
  toFun k :=
    if h : k.val < n then
      proposerIdx (π ⟨k.val, h⟩)
    else
      receiverIdx ⟨k.val - n, by omega⟩
  invFun j :=
    if h : j.val < n then
      ⟨(π.symm ⟨j.val, h⟩).val, by omega⟩
    else
      ⟨j.val, j.isLt⟩
  left_inv k := by
    dsimp only
    by_cases h1 : k.val < n
    · have hlt : (proposerIdx (π ⟨k.val, h1⟩)).val < n := (π ⟨k.val, h1⟩).isLt
      simp only [h1, hlt, ↓reduceDIte]
      ext
      have heq : (⟨(proposerIdx (π ⟨k.val, h1⟩)).val, hlt⟩ : Fin n) =
          π ⟨k.val, h1⟩ := Fin.ext rfl
      simp [heq]
    · have hk := k.isLt
      have hnot : ¬ (receiverIdx (⟨k.val - n, by omega⟩ : Fin n)).val < n := by
        simp only [receiverIdx]; omega
      simp only [h1, hnot, ↓reduceDIte]
      ext
      simp only [receiverIdx]
      omega
  right_inv j := by
    dsimp only
    by_cases h1 : j.val < n
    · have hlt : (π.symm ⟨j.val, h1⟩).val < n := (π.symm ⟨j.val, h1⟩).isLt
      simp only [h1, hlt, ↓reduceDIte]
      ext
      have heq : (⟨(π.symm ⟨j.val, h1⟩).val, hlt⟩ : Fin n) =
          π.symm ⟨j.val, h1⟩ := Fin.ext rfl
      simp [proposerIdx, heq]
    · simp only [h1, ↓reduceDIte]
      ext
      simp only [receiverIdx]
      omega

/-- Embed a two-sided stable matching market `I : Instance n` into a bipartite
`RoommatesInstance (2 * n)`: proposers (`0 .. n - 1`) rank all receivers (`n .. 2n - 1`) in
`I.propPref` order strictly above all proposers, and receivers rank all proposers in `I.recvPref`
order strictly above all receivers. -/
def Instance.toRoommates (I : Instance n) : RoommatesInstance (2 * n) where
  pref i :=
    if h : i.val < n then
      proposerPerm (I.propPref ⟨i.val, h⟩)
    else
      receiverPerm (I.recvPref ⟨i.val - n, by omega⟩)

private theorem toRoommates_rank_proposer_receiver (I : Instance n) (p r : Fin n) :
    (I.toRoommates.rank (proposerIdx p) (receiverIdx r)).val = (I.propRank p r).val := by
  have hlt : (proposerIdx p).val < n := p.isLt
  have hnot : ¬ (receiverIdx r).val < n := by simp [receiverIdx]
  simp only [RoommatesInstance.rank, Instance.toRoommates, hlt, ↓reduceDIte, proposerPerm,
    Equiv.coe_fn_symm_mk, hnot]
  have hsub : (⟨(receiverIdx r).val - n, by omega⟩ : Fin n) = r := Fin.ext (by simp [receiverIdx])
  simp [Instance.propRank, proposerIdx, hsub]

private theorem toRoommates_rank_proposer_proposer (I : Instance n) (p p' : Fin n) :
    n ≤ (I.toRoommates.rank (proposerIdx p) (proposerIdx p')).val := by
  have hlt : (proposerIdx p).val < n := p.isLt
  have hlt' : (proposerIdx p').val < n := p'.isLt
  simp only [RoommatesInstance.rank, Instance.toRoommates, hlt, ↓reduceDIte, proposerPerm,
    Equiv.coe_fn_symm_mk, hlt']
  omega

private theorem toRoommates_rank_receiver_proposer (I : Instance n) (r p : Fin n) :
    (I.toRoommates.rank (receiverIdx r) (proposerIdx p)).val = (I.recvRank r p).val := by
  have hnot : ¬ (receiverIdx r).val < n := by simp [receiverIdx]
  have hlt : (proposerIdx p).val < n := p.isLt
  simp only [RoommatesInstance.rank, Instance.toRoommates, hnot, ↓reduceDIte, receiverPerm,
    Equiv.coe_fn_symm_mk, hlt]
  have hsub : (⟨(receiverIdx r).val - n, by omega⟩ : Fin n) = r := Fin.ext (by simp [receiverIdx])
  simp [Instance.recvRank, proposerIdx, hsub]

private theorem toRoommates_rank_receiver_receiver (I : Instance n) (r r' : Fin n) :
    n ≤ (I.toRoommates.rank (receiverIdx r) (receiverIdx r')).val := by
  have hnot : ¬ (receiverIdx r).val < n := by simp [receiverIdx]
  have hnot' : ¬ (receiverIdx r').val < n := by simp [receiverIdx]
  simp only [RoommatesInstance.rank, Instance.toRoommates, hnot, ↓reduceDIte, receiverPerm,
    Equiv.coe_fn_symm_mk, hnot']
  simp [receiverIdx]

/-- Stability of the embedded matching `RoommatesMatching.ofMatching μ` in `I.toRoommates` is
equivalent to two-sided stability of `μ` in `I`. -/
theorem Instance.isStable_toRoommates_ofMatching_iff (I : Instance n) (μ : Matching n) :
    I.toRoommates.IsStable (RoommatesMatching.ofMatching μ) ↔ I.IsStable μ := by
  constructor
  · intro hstab p r ⟨hp, hr⟩
    refine hstab (proposerIdx p) (receiverIdx r) ⟨?_, ?_, ?_⟩
    · intro h
      have hv := congrArg Fin.val h
      simp only [proposerIdx, receiverIdx] at hv
      omega
    · rw [RoommatesInstance.Prefers, RoommatesMatching.ofMatching_proposerIdx, Fin.lt_def,
        toRoommates_rank_proposer_receiver, toRoommates_rank_proposer_receiver]
      exact hp
    · rw [RoommatesInstance.Prefers, RoommatesMatching.ofMatching_receiverIdx, Fin.lt_def,
        toRoommates_rank_receiver_proposer, toRoommates_rank_receiver_proposer]
      exact hr
  · intro hstab i j ⟨_, hij, hji⟩
    by_cases hi : i.val < n
    · let p : Fin n := ⟨i.val, hi⟩
      have hip : i = proposerIdx p := Fin.ext rfl
      by_cases hj : j.val < n
      · let p' : Fin n := ⟨j.val, hj⟩
        have hjp : j = proposerIdx p' := Fin.ext rfl
        rw [hip, hjp, RoommatesInstance.Prefers, RoommatesMatching.ofMatching_proposerIdx,
          Fin.lt_def, toRoommates_rank_proposer_receiver] at hij
        have hge := toRoommates_rank_proposer_proposer I p p'
        have hlt := (I.propRank p (μ p)).isLt
        omega
      · let r : Fin n := ⟨j.val - n, by omega⟩
        have hjr : j = receiverIdx r := Fin.ext (by simp [receiverIdx, r]; omega)
        rw [hip, hjr, RoommatesInstance.Prefers, RoommatesMatching.ofMatching_proposerIdx,
          Fin.lt_def, toRoommates_rank_proposer_receiver,
          toRoommates_rank_proposer_receiver] at hij
        rw [hip, hjr, RoommatesInstance.Prefers, RoommatesMatching.ofMatching_receiverIdx,
          Fin.lt_def, toRoommates_rank_receiver_proposer,
          toRoommates_rank_receiver_proposer] at hji
        exact hstab p r ⟨hij, hji⟩
    · let r : Fin n := ⟨i.val - n, by omega⟩
      have hir : i = receiverIdx r := Fin.ext (by simp [receiverIdx, r]; omega)
      by_cases hj : j.val < n
      · let p : Fin n := ⟨j.val, hj⟩
        have hjp : j = proposerIdx p := Fin.ext rfl
        rw [hir, hjp, RoommatesInstance.Prefers, RoommatesMatching.ofMatching_receiverIdx,
          Fin.lt_def, toRoommates_rank_receiver_proposer,
          toRoommates_rank_receiver_proposer] at hij
        rw [hir, hjp, RoommatesInstance.Prefers, RoommatesMatching.ofMatching_proposerIdx,
          Fin.lt_def, toRoommates_rank_proposer_receiver,
          toRoommates_rank_proposer_receiver] at hji
        exact hstab p r ⟨hji, hij⟩
      · let r' : Fin n := ⟨j.val - n, by omega⟩
        have hjr : j = receiverIdx r' := Fin.ext (by simp [receiverIdx, r']; omega)
        rw [hir, hjr, RoommatesInstance.Prefers, RoommatesMatching.ofMatching_receiverIdx,
          Fin.lt_def, toRoommates_rank_receiver_proposer] at hij
        have hge := toRoommates_rank_receiver_receiver I r r'
        have hlt := (I.recvRank r (μ.symm r)).isLt
        omega

/-- Every bipartite roommates instance `I.toRoommates` admits a stable roommates matching,
witnessed by Gale–Shapley deferred acceptance on `I`. -/
theorem Instance.exists_isStable_toRoommates (I : Instance n) :
    ∃ μ : RoommatesMatching (2 * n), I.toRoommates.IsStable μ :=
  ⟨RoommatesMatching.ofMatching I.deferredAcceptance,
    (I.isStable_toRoommates_ofMatching_iff I.deferredAcceptance).mpr I.isStable_deferredAcceptance⟩

end BipartiteEmbedding

/-! ### Nonexistence for `n ≥ 4` (Gale–Shapley 1962; NRTV §10.4.3, pp. 261–262) -/

namespace RoommatesInstance

/-- Cyclic roommates preference family on `n ≥ 4` agents generalizing the `4`-agent example of
[GaleShapley1962] and [SchummerVohra2007], Section 10.4.3, pp. 261–262:

* agent `0` ranks `2 > 1 > {3, …, n - 1}` (via `Equiv.swap 0 2`),
* agent `1` ranks `0 > 2 > {3, …, n - 1}` (via `Equiv.swap 1 2`),
* agent `2` ranks `1 > 0 > {3, …, n - 1}` (via `Equiv.swap 0 1`),
* every agent `i ≥ 3` holds an arbitrary preference list `rest i`. -/
@[expose] def cyclicInstance (n : ℕ) (hn : 4 ≤ n)
    (rest : Fin n → Equiv.Perm (Fin n)) : RoommatesInstance n where
  pref i :=
    if i.val = 0 then Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩
    else if i.val = 1 then Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
    else if i.val = 2 then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    else rest i

private theorem swap_apply_ge_three {n : ℕ} {a b x : Fin n}
    (ha : a.val < 3) (hb : b.val < 3) (hx : 3 ≤ x.val) :
    Equiv.swap a b x = x := by
  have hxa : x ≠ a := fun h => by subst h; omega
  have hxb : x ≠ b := fun h => by subst h; omega
  exact Equiv.swap_apply_of_ne_of_ne hxa hxb

private theorem swap_lt_of_partner_ne {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin n))
    {j p : Fin n} (h0 : π.symm j = ⟨0, by omega⟩) (hp : p ≠ j) :
    π.symm j < π.symm p := by
  rw [h0, Fin.lt_def]
  have hne : π.symm p ≠ ⟨0, by omega⟩ := fun h => hp (π.symm.injective (h.trans h0.symm))
  have hne0 : (π.symm p).val ≠ 0 := fun h => hne (Fin.ext h)
  change 0 < (π.symm p).val
  omega

private theorem swap_lt_of_partner_ge_three {n : ℕ} {a b j p : Fin n}
    (ha : a.val < 3) (hb : b.val < 3) (hj : (Equiv.swap a b j).val = 1) (hp : 3 ≤ p.val) :
    (Equiv.swap a b).symm j < (Equiv.swap a b).symm p := by
  rw [Equiv.symm_swap, swap_apply_ge_three ha hb hp, Fin.lt_def, hj]
  omega

/-- In `cyclicInstance n hn rest`, any matching pairing agent `0` outside `{0, 1, 2}` is blocked
by `(0, 1)` (cf. [SchummerVohra2007], p. 262: pairing agent 1 with 4 is blocked by `(1, 2)`). -/
theorem isBlockingPair_cyclicInstance_zero {n : ℕ} (hn : 4 ≤ n)
    (rest : Fin n → Equiv.Perm (Fin n)) (μ : RoommatesMatching n)
    (h0 : 3 ≤ (μ.partner ⟨0, by omega⟩).val) :
    (cyclicInstance n hn rest).IsBlockingPair μ ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hne12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hne02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  refine ⟨hne01, ?_, ?_⟩
  · change (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩).symm ⟨1, by omega⟩ <
      (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩).symm (μ.partner ⟨0, by omega⟩)
    exact swap_lt_of_partner_ge_three (by change 0 < 3; omega) (by change 2 < 3; omega)
      (by rw [Equiv.swap_apply_of_ne_of_ne hne01.symm hne12]) h0
  · change (Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩).symm ⟨0, by omega⟩ <
      (Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩).symm (μ.partner ⟨1, by omega⟩)
    refine swap_lt_of_partner_ne hn (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) ?_ ?_
    · rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hne01 hne02]
    · intro heq
      have hv := congrArg Fin.val (μ.partner_eq_iff.mpr heq)
      dsimp at hv; omega

/-- In `cyclicInstance n hn rest`, any matching pairing agent `1` outside `{0, 1, 2}` is blocked
by `(1, 2)` (cf. [SchummerVohra2007], p. 262: pairing agent 2 with 4 is blocked by `(2, 3)`). -/
theorem isBlockingPair_cyclicInstance_one {n : ℕ} (hn : 4 ≤ n)
    (rest : Fin n → Equiv.Perm (Fin n)) (μ : RoommatesMatching n)
    (h1 : 3 ≤ (μ.partner ⟨1, by omega⟩).val) :
    (cyclicInstance n hn rest).IsBlockingPair μ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  have hne12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  refine ⟨hne12, ?_, ?_⟩
  · change (Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩).symm ⟨2, by omega⟩ <
      (Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩).symm (μ.partner ⟨1, by omega⟩)
    exact swap_lt_of_partner_ge_three (by change 1 < 3; omega) (by change 2 < 3; omega)
      (by rw [Equiv.swap_apply_right]) h1
  · change (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩).symm ⟨1, by omega⟩ <
      (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩).symm (μ.partner ⟨2, by omega⟩)
    refine swap_lt_of_partner_ne hn (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) ?_ ?_
    · rw [Equiv.symm_swap, Equiv.swap_apply_right]
    · intro heq
      have hv := congrArg Fin.val (μ.partner_eq_iff.mpr heq)
      dsimp at hv; omega

/-- In `cyclicInstance n hn rest`, any matching pairing agent `2` outside `{0, 1, 2}` is blocked
by `(2, 0)` (cf. [SchummerVohra2007], p. 262: pairing agent 3 with 4 is blocked by `(3, 1)`). -/
theorem isBlockingPair_cyclicInstance_two {n : ℕ} (hn : 4 ≤ n)
    (rest : Fin n → Equiv.Perm (Fin n)) (μ : RoommatesMatching n)
    (h2 : 3 ≤ (μ.partner ⟨2, by omega⟩).val) :
    (cyclicInstance n hn rest).IsBlockingPair μ ⟨2, by omega⟩ ⟨0, by omega⟩ := by
  have hne20 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  refine ⟨hne20, ?_, ?_⟩
  · change (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩).symm ⟨0, by omega⟩ <
      (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩).symm (μ.partner ⟨2, by omega⟩)
    exact swap_lt_of_partner_ge_three (by change 0 < 3; omega) (by change 1 < 3; omega)
      (by rw [Equiv.swap_apply_left]) h2
  · change (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩).symm ⟨2, by omega⟩ <
      (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩).symm (μ.partner ⟨0, by omega⟩)
    refine swap_lt_of_partner_ne hn (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩) ?_ ?_
    · rw [Equiv.symm_swap, Equiv.swap_apply_right]
    · intro heq
      have hv := congrArg Fin.val (μ.partner_eq_iff.mpr heq)
      dsimp at hv; omega

/-- No stable roommates matching exists for `cyclicInstance n hn rest`, for any `n ≥ 4` and any
choice of preference lists `rest` for agents `3, …, n - 1`. -/
theorem not_exists_isStable_cyclicInstance {n : ℕ} (hn : 4 ≤ n)
    (rest : Fin n → Equiv.Perm (Fin n)) :
    ¬ ∃ μ : RoommatesMatching n, (cyclicInstance n hn rest).IsStable μ := by
  rintro ⟨μ, hstab⟩
  by_cases h0 : 3 ≤ (μ.partner ⟨0, by omega⟩).val
  · exact hstab _ _ (isBlockingPair_cyclicInstance_zero hn rest μ h0)
  · by_cases h1 : 3 ≤ (μ.partner ⟨1, by omega⟩).val
    · exact hstab _ _ (isBlockingPair_cyclicInstance_one hn rest μ h1)
    · by_cases h2 : 3 ≤ (μ.partner ⟨2, by omega⟩).val
      · exact hstab _ _ (isBlockingPair_cyclicInstance_two hn rest μ h2)
      · have h0_ne : (μ.partner ⟨0, by omega⟩).val ≠ 0 :=
          fun h => μ.no_fixed ⟨0, by omega⟩ (Fin.ext h)
        have h1_ne : (μ.partner ⟨1, by omega⟩).val ≠ 1 :=
          fun h => μ.no_fixed ⟨1, by omega⟩ (Fin.ext h)
        have h2_ne : (μ.partner ⟨2, by omega⟩).val ≠ 2 :=
          fun h => μ.no_fixed ⟨2, by omega⟩ (Fin.ext h)
        have h01 : μ.partner ⟨0, by omega⟩ = ⟨1, by omega⟩ ∨
            μ.partner ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
          rcases (by omega : (μ.partner ⟨0, by omega⟩).val = 1 ∨
              (μ.partner ⟨0, by omega⟩).val = 2) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases h01 with h0eq | h0eq
        · have h10 : μ.partner ⟨1, by omega⟩ = ⟨0, by omega⟩ := μ.partner_eq_iff.mp h0eq
          have h2_ne0 : (μ.partner ⟨2, by omega⟩).val ≠ 0 := fun h => by
            have := congrArg Fin.val (μ.partner_injective ((Fin.ext h).trans h10.symm))
            dsimp at this; omega
          have h2_ne1 : (μ.partner ⟨2, by omega⟩).val ≠ 1 := fun h => by
            have := congrArg Fin.val (μ.partner_injective ((Fin.ext h).trans h0eq.symm))
            dsimp at this; omega
          omega
        · have h20 : μ.partner ⟨2, by omega⟩ = ⟨0, by omega⟩ := μ.partner_eq_iff.mp h0eq
          have h1_ne0 : (μ.partner ⟨1, by omega⟩).val ≠ 0 := fun h => by
            have := congrArg Fin.val (μ.partner_injective ((Fin.ext h).trans h20.symm))
            dsimp at this; omega
          have h1_ne2 : (μ.partner ⟨1, by omega⟩).val ≠ 2 := fun h => by
            have := congrArg Fin.val (μ.partner_injective ((Fin.ext h).trans h0eq.symm))
            dsimp at this; omega
          omega

/-- The `4`-agent stable roommates nonexistence example of [GaleShapley1962] and
[SchummerVohra2007], Section 10.4.3, pp. 261–262 (with `0, 1, 2, 3` indexing agents `1, 2, 3, 4`
and the printed p. 262 typo `2, 1, 4` in column `≻_4` corrected to `2, 1, 3`, i.e., `1 > 0 > 2`).
-/
@[expose] def galeShapleyFour : RoommatesInstance 4 :=
  cyclicInstance 4 le_rfl (fun _ => permOfInjective ![1, 0, 2, 3])

/-- Gale–Shapley's `4`-agent roommates instance admits no stable matching. -/
theorem not_exists_isStable_galeShapleyFour :
    ¬ ∃ μ : RoommatesMatching 4, galeShapleyFour.IsStable μ :=
  not_exists_isStable_cyclicInstance le_rfl _

/-- For every `n ≥ 4` (in particular, for every even market size `n ≥ 4`), there exists a
`RoommatesInstance n` admitting no stable roommates matching. -/
theorem exists_not_exists_isStable_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ I : RoommatesInstance n, ¬ ∃ μ : RoommatesMatching n, I.IsStable μ :=
  ⟨cyclicInstance n hn (fun _ => Equiv.refl _), not_exists_isStable_cyclicInstance hn _⟩

end RoommatesInstance

end Cslib.Algorithms.Lean.StableMatching
