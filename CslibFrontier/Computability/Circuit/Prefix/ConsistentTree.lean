/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Prefix.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Consistent tree pairs, segment-width recurrences, and optimal prefix circuit synthesis

Following Sergeev [Sergeev2025PrefixDepth], decomposing a zero-deficiency fanout-`k` prefix circuit
along its principal chain partitions its segments into consistent pairs of a binary interval
aggregation tree `I_d` of depth `≤ d` and a fanout-`k` prefix distribution tree `Q_d` of depth
`≤ h` (`ConsistentTree`, `ConsistentChain`, `ConsistentTreePair`).

We prove Sergeev's exact recurrence (`maxConsistentWidth_eq`, Claim (4)) for the maximum segment
width `w_k(d, h)` (`maxConsistentWidth k d h`) of consistent tree pairs, deduce the closed form
`w_2(d, h) = 2 ^ min d h` (`maxConsistentWidth_two`) and the order-`k` linear recurrence
`w_k*(D) = (∑_{i=2}^{k-1} w_k*(D - i)) + 2 * w_k*(D - k) + k` (`maxCircuitWidthUpper_recurrence`)
for `w_k*(D) = ∑_{d=0}^D w_k(d, D - d)` (`maxCircuitWidthUpper k D`), and constructively synthesize
an optimal (zero-deficiency) fanout-`k` universal prefix circuit of depth at most `D` for every
width `1 ≤ N ≤ 1 + w_k*(D - 1)` (`exists_optimalPrefixCircuit_of_le_maxCircuitWidthUpper`).

## Main definitions

* `Cslib.Circuits.Prefix.ConsistentTree`, `Cslib.Circuits.Prefix.ConsistentChain`,
  `Cslib.Circuits.Prefix.ConsistentTreePair`: consistent pairs of interval aggregation and prefix
  distribution trees.
* `Cslib.Circuits.Prefix.maxConsistentWidth`, `Cslib.Circuits.Prefix.maxCircuitWidthUpper`:
  maximum segment width `w_k(d, h)` and circuit width sum `w_k*(D)`.

## Main results

* `Cslib.Circuits.Prefix.maxConsistentWidth_eq`,
  `Cslib.Circuits.Prefix.maxConsistentWidth_two`: Sergeev's Claim (4) for `w_k(d, h)` and closed
  form `w_2(d, h) = 2 ^ min d h`.
* `Cslib.Circuits.Prefix.maxCircuitWidthUpper_recurrence`: linear recurrence
  `w_k*(D) = (∑_{i=2}^{k-1} w_k*(D - i)) + 2 * w_k*(D - k) + k` for `D ≥ k ≥ 2`.
* `Cslib.Circuits.Prefix.exists_optimalPrefixCircuit_of_le_maxCircuitWidthUpper`: constructive
  existence of optimal fanout-`k` universal prefix circuits of depth `≤ D` for all widths
  `1 ≤ N ≤ 1 + w_k*(D - 1)`.

## References

* [I. S. Sergeev, *A Note on the Depth of Optimal Fanout-Bounded Prefix
  Circuits*][Sergeev2025PrefixDepth]
-/

public section

namespace Cslib.Circuits.Prefix

mutual
/-- A consistent pair of interval aggregation and prefix distribution trees over `[a, b)` along
the left spine of an interval tree ([Sergeev2025PrefixDepth], Fig. 1 and Eq. (5)). -/
inductive ConsistentTree : ℕ → ℕ → Type
  | leaf (a : ℕ) : ConsistentTree a (a + 1)
  | buffer {a b : ℕ} (child : ConsistentTree a b) : ConsistentTree a b
  | split {a m b : ℕ} (chain : ConsistentChain a m b) : ConsistentTree a b

/-- A contiguous chain of `≥ 2` consistent tree pairs covering `[a, b)` along the left spine of an
interval tree ([Sergeev2025PrefixDepth], Fig. 1 and Eq. (5)). -/
inductive ConsistentChain : ℕ → ℕ → ℕ → Type
  | two {a m b : ℕ} (first : ConsistentTree a m) (second : ConsistentTree m b) :
      ConsistentChain a m b
  | snoc {a m₁ m₂ b : ℕ} (init : ConsistentChain a m₁ m₂) (last : ConsistentTree m₂ b) :
      ConsistentChain a m₁ b
end

mutual
/-- Depth of the binary interval aggregation tree `I` underlying a `ConsistentTree`. -/
@[expose] def ConsistentTree.inDepth : {a b : ℕ} → ConsistentTree a b → ℕ
  | _, _, .leaf _ => 0
  | _, _, .buffer c => c.inDepth
  | _, _, .split ch => ch.inDepth

/-- Depth of the left-associated binary interval aggregation tree formed by a `ConsistentChain`. -/
@[expose] def ConsistentChain.inDepth : {a m b : ℕ} → ConsistentChain a m b → ℕ
  | _, _, _, .two t₁ t₂ => max t₁.inDepth t₂.inDepth + 1
  | _, _, _, .snoc init t => max init.inDepth t.inDepth + 1
end

mutual
/-- Depth of the prefix distribution tree `Q` in a `ConsistentTree`. -/
@[expose] def ConsistentTree.outDepth : {a b : ℕ} → ConsistentTree a b → ℕ
  | _, _, .leaf _ => 0
  | _, _, .buffer c => c.outDepth + 1
  | _, _, .split ch => ch.maxOutDepth + 1

/-- Maximum `outDepth` among the children in a `ConsistentChain`. -/
@[expose] def ConsistentChain.maxOutDepth : {a m b : ℕ} → ConsistentChain a m b → ℕ
  | _, _, _, .two t₁ t₂ => max t₁.outDepth t₂.outDepth
  | _, _, _, .snoc init t => max init.maxOutDepth t.outDepth
end

/-- Number of immediate branches in a `ConsistentChain`. -/
@[expose] def ConsistentChain.arity : {a m b : ℕ} → ConsistentChain a m b → ℕ
  | _, _, _, .two _ _ => 2
  | _, _, _, .snoc init _ => init.arity + 1

mutual
/-- Fanout bound `≤ k` at every node of the prefix distribution tree `Q`. -/
@[expose] def ConsistentTree.FanoutAtMost (k : ℕ) : {a b : ℕ} → ConsistentTree a b → Prop
  | _, _, .leaf _ => 1 ≤ k
  | _, _, .buffer c => 1 ≤ k ∧ c.FanoutAtMost k
  | _, _, .split ch => ch.arity ≤ k ∧ ch.FanoutAtMost k

/-- Fanout bound `≤ k` across all subtrees in a `ConsistentChain`. -/
@[expose] def ConsistentChain.FanoutAtMost (k : ℕ) : {a m b : ℕ} → ConsistentChain a m b → Prop
  | _, _, _, .two t₁ t₂ => t₁.FanoutAtMost k ∧ t₂.FanoutAtMost k
  | _, _, _, .snoc init t => init.FanoutAtMost k ∧ t.FanoutAtMost k
end

mutual
/-- Every `ConsistentTree a b` spans a nonempty interval `a < b`. -/
theorem ConsistentTree.lt : {a b : ℕ} → (t : ConsistentTree a b) → a < b
  | _, _, .leaf a => Nat.lt_succ_self a
  | _, _, .buffer c => c.lt
  | _, _, .split ch => ch.lt

theorem ConsistentChain.lt : {a m b : ℕ} → (ch : ConsistentChain a m b) → a < b
  | _, _, _, .two t₁ t₂ => t₁.lt.trans t₂.lt
  | _, _, _, .snoc init t => init.lt.trans t.lt
end

/-- A pair of consistent trees `(I, Q)` of input-tree depth `≤ d`, output-tree depth `≤ h`, and
output-tree fanout `≤ k` ([Sergeev2025PrefixDepth], p. 3). -/
structure ConsistentTreePair (k d h : ℕ) where
  /-- Left endpoint of the input/output interval `[a, b)`. -/
  a : ℕ
  /-- Right endpoint of the input/output interval `[a, b)`. -/
  b : ℕ
  /-- Underlying consistent pair of interval and prefix trees. -/
  tree : ConsistentTree a b
  /-- Input binary tree `I` has depth at most `d`. -/
  inDepth_le : tree.inDepth ≤ d
  /-- Output `k`-ary tree `Q` has depth at most `h`. -/
  outDepth_le : tree.outDepth ≤ h
  /-- Output tree `Q` has fanout bounded by `k`. -/
  fanout_le : tree.FanoutAtMost k

/-- Width `w = b - a` of a `ConsistentTreePair`. -/
@[expose] def ConsistentTreePair.width {k d h : ℕ} (p : ConsistentTreePair k d h) : ℕ :=
  p.b - p.a

/-- Maximum width `w_k(d, h)` of a consistent tree pair with input depth `≤ d`, output depth `≤ h`,
and fanout `≤ k` ([Sergeev2025PrefixDepth], p. 3). -/
@[expose] noncomputable def maxConsistentWidth (k d h : ℕ) : ℕ :=
  sSup {w : ℕ | ∃ p : ConsistentTreePair k d h, p.width = w}

/-- Sum of maximum segment widths `w_k*(D) = ∑_{d=0}^D w_k(d, D - d)` ([Sergeev2025PrefixDepth],
p. 3). -/
@[expose] noncomputable def maxCircuitWidthUpper (k D : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (D + 1), maxConsistentWidth k d (D - d)

/-! #### Closed-form recurrence helper `segmentWidth` and equivalence with `maxConsistentWidth` -/

private def segmentWidth (k : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 1
  | d + 1, h + 1 =>
      let l := min (d + 1) (k - 1)
      (∑ i ∈ Finset.Ico 1 l, segmentWidth k (d + 1 - i) h) + 2 * segmentWidth k (d + 1 - l) h

private theorem segmentWidth_zero_right (k d : ℕ) : segmentWidth k d 0 = 1 := by
  cases d <;> rfl

private theorem segmentWidth_zero_left (k h : ℕ) : segmentWidth k 0 h = 1 := by
  cases h <;> rfl

private theorem segmentWidth_pos (k : ℕ) : ∀ d h : ℕ, 1 ≤ segmentWidth k d h
  | _, 0 | 0, _ + 1 => le_rfl
  | d + 1, h + 1 => by
    have := segmentWidth_pos k (d + 1 - min (d + 1) (k - 1)) h
    simp only [segmentWidth]
    omega

/-- Peels off the `i = 1` term from `∑ i ∈ Finset.Ico 1 (l + 1), g (n + 1 - i)` and shifts the
remaining indices down by `1`. -/
theorem sum_Ico_one_succ_shift {M : Type*} [AddCommMonoid M] {l : ℕ} (hl : 1 ≤ l)
    (n : ℕ) (g : ℕ → M) :
    ∑ i ∈ Finset.Ico 1 (l + 1), g (n + 1 - i) =
      g n + ∑ j ∈ Finset.Ico 1 l, g (n - j) := by
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < l + 1), Nat.add_sub_cancel,
    ← Finset.sum_Ico_add' (fun i => g (n + 1 - i)) 1 l 1]
  simp only [Nat.succ_sub_succ_eq_sub]

private theorem segmentWidth_succ_add {k d h : ℕ} (hle : d + 2 ≤ k - 1) :
    segmentWidth k (d + 2) (h + 1) =
      segmentWidth k (d + 1) h + segmentWidth k (d + 1) (h + 1) := by
  simp only [segmentWidth, Nat.min_eq_left hle, Nat.min_eq_left (by omega : d + 1 ≤ k - 1),
    Nat.sub_self, ← Nat.add_assoc]
  rw [sum_Ico_one_succ_shift (by omega) (d + 1) (fun x => segmentWidth k x h)]

private theorem segmentWidth_mono_right (k : ℕ) :
    ∀ d h : ℕ, segmentWidth k d h ≤ segmentWidth k d (h + 1)
  | d, 0 => by
    rw [segmentWidth_zero_right]
    exact segmentWidth_pos k d 1
  | 0, _ + 1 => le_rfl
  | d + 1, h + 1 => by
    simp only [segmentWidth]
    gcongr <;> exact segmentWidth_mono_right k _ h

private theorem segmentWidth_mono_left (k : ℕ) :
    ∀ d h : ℕ, segmentWidth k d h ≤ segmentWidth k (d + 1) h
  | _, 0 => by simp only [segmentWidth_zero_right, le_rfl]
  | 0, h + 1 => segmentWidth_pos k 1 (h + 1)
  | d + 1, h + 1 => by
    by_cases hle : d + 2 ≤ k - 1
    · rw [segmentWidth_succ_add hle]
      omega
    · simp only [segmentWidth, Nat.min_eq_right (by omega : k - 1 ≤ d + 1),
        Nat.min_eq_right (by omega : k - 1 ≤ d + 2)]
      gcongr with i hi
      · have := (Finset.mem_Ico.mp hi).2
        rw [show d + 2 - i = (d + 1 - i) + 1 by omega]
        exact segmentWidth_mono_left k _ h
      · rw [show d + 2 - (k - 1) = (d + 1 - (k - 1)) + 1 by omega]
        exact segmentWidth_mono_left k _ h

private theorem segmentWidth_le_two_mul {k : ℕ} (hk : 2 ≤ k) :
    ∀ d h : ℕ, segmentWidth k (d + 1) h ≤ 2 * segmentWidth k d h
  | d, 0 => by simp only [segmentWidth_zero_right, Nat.mul_one, Nat.one_le_ofNat]
  | 0, h + 1 => by
    simp only [segmentWidth, Nat.min_eq_left (by omega : 1 ≤ k - 1), Finset.Ico_self,
      Finset.sum_empty, Nat.sub_self, Nat.zero_add, segmentWidth_zero_left, le_rfl]
  | d + 1, h + 1 => by
    by_cases hle : d + 2 ≤ k - 1
    · rw [segmentWidth_succ_add hle]
      have := segmentWidth_mono_right k (d + 1) h
      omega
    · simp only [segmentWidth, Nat.min_eq_right (by omega : k - 1 ≤ d + 1),
        Nat.min_eq_right (by omega : k - 1 ≤ d + 2), Nat.mul_add, Finset.mul_sum]
      gcongr with i hi
      · have := (Finset.mem_Ico.mp hi).2
        rw [show d + 2 - i = (d + 1 - i) + 1 by omega]
        exact segmentWidth_le_two_mul hk _ h
      · rw [show d + 2 - (k - 1) = (d + 1 - (k - 1)) + 1 by omega]
        exact segmentWidth_le_two_mul hk _ h

private def chainWidthBound (k d h r : ℕ) : ℕ :=
  let l := min d (r - 1)
  (∑ i ∈ Finset.Ico 1 l, segmentWidth k (d - i) h) + 2 * segmentWidth k (d - l) h

private theorem chainWidthBound_two {k d h : ℕ} (hd : 1 ≤ d) :
    chainWidthBound k d h 2 = 2 * segmentWidth k (d - 1) h := by
  simp only [chainWidthBound, Nat.min_eq_right hd, Finset.Ico_self, Finset.sum_empty, Nat.zero_add]

private theorem chainWidthBound_snoc {k d h r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    chainWidthBound k (d - 1) h r + segmentWidth k (d - 1) h =
      chainWidthBound k d h (r + 1) := by
  simp only [chainWidthBound, Nat.add_sub_cancel,
    show min d r = min (d - 1) (r - 1) + 1 by omega,
    show d - (min (d - 1) (r - 1) + 1) = d - 1 - min (d - 1) (r - 1) by omega]
  have hsplit : ∑ i ∈ Finset.Ico 1 (min (d - 1) (r - 1) + 1), segmentWidth k (d - i) h =
      segmentWidth k (d - 1) h +
        ∑ j ∈ Finset.Ico 1 (min (d - 1) (r - 1)), segmentWidth k (d - 1 - j) h := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    exact sum_Ico_one_succ_shift (by omega) (d - 1) (fun x => segmentWidth k x h)
  rw [hsplit]
  omega

private theorem chainWidthBound_mono_arity {k d h r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    chainWidthBound k d h r ≤ chainWidthBound k d h (r + 1) := by
  simp only [chainWidthBound, Nat.add_sub_cancel]
  by_cases hle : d ≤ r - 1
  · rw [Nat.min_eq_left hle, Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega : r - 1 ≤ d), Nat.min_eq_right (by omega : r ≤ d)]
    have hsplit :=
      Finset.sum_Ico_succ_top (by omega : 1 ≤ r - 1) (fun i => segmentWidth k (d - i) h)
    rw [show r - 1 + 1 = r by omega] at hsplit
    have htwo := segmentWidth_le_two_mul hk (d - r) h
    rw [show d - r + 1 = d - (r - 1) by omega] at htwo
    omega

private theorem chainWidthBound_mono_arity_le {k d h r₁ r₂ : ℕ} (hk : 2 ≤ k)
    (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂) :
    chainWidthBound k d h r₁ ≤ chainWidthBound k d h r₂ := by
  induction r₂, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r₂ hle ih => exact ih.trans (chainWidthBound_mono_arity hk (hr₁.trans hle))

private theorem ConsistentChain.two_le_arity :
    {a m b : ℕ} → (ch : ConsistentChain a m b) → 2 ≤ ch.arity
  | _, _, _, .two _ _ => le_rfl
  | _, _, _, .snoc init _ => Nat.le_succ_of_le init.two_le_arity

private theorem ConsistentChain.one_le_inDepth {a m b : ℕ} (ch : ConsistentChain a m b) :
    1 ≤ ch.inDepth := by
  cases ch <;> simp only [ConsistentChain.inDepth] <;> omega

mutual
private theorem ConsistentTree.width_le_segmentWidth {k : ℕ} (hk : 2 ≤ k) :
    ∀ {a b : ℕ} (t : ConsistentTree a b) (d h : ℕ),
      t.inDepth ≤ d → t.outDepth ≤ h → t.FanoutAtMost k →
      b - a ≤ segmentWidth k d h
  | _, _, .leaf a, d, h, _, _, _ => (Nat.add_sub_cancel_left a 1).trans_le (segmentWidth_pos k d h)
  | _, _, .buffer _, _, 0, _, hh, _ | _, _, .split _, _, 0, _, hh, _ =>
    absurd hh (Nat.not_succ_le_zero _)
  | _, _, .buffer c, d, h + 1, hd, hh, hfan =>
    (c.width_le_segmentWidth hk d h hd (Nat.le_of_succ_le_succ hh) hfan.2).trans
      (segmentWidth_mono_right k d h)
  | _, _, .split ch, 0, _ + 1, hd, _, _ => absurd (ch.one_le_inDepth.trans hd) (by decide)
  | _, _, .split ch, d + 1, h + 1, hd, hh, hfan =>
    (ch.width_le_chainWidthBound hk (d + 1) h hd (Nat.le_of_succ_le_succ hh) hfan.2).trans
      (chainWidthBound_mono_arity_le hk ch.two_le_arity hfan.1)

private theorem ConsistentChain.width_le_chainWidthBound {k : ℕ} (hk : 2 ≤ k) :
    ∀ {a m b : ℕ} (ch : ConsistentChain a m b) (d h : ℕ),
      ch.inDepth ≤ d → ch.maxOutDepth ≤ h → ch.FanoutAtMost k →
      b - a ≤ chainWidthBound k d h ch.arity
  | _, _, _, .two t₁ t₂, d, h, hd, hh, hfan => by
    simp only [ConsistentChain.inDepth, ConsistentChain.maxOutDepth] at hd hh
    have := t₁.width_le_segmentWidth hk (d - 1) h (by omega) (by omega) hfan.1
    have := t₂.width_le_segmentWidth hk (d - 1) h (by omega) (by omega) hfan.2
    have := t₁.lt
    have := t₂.lt
    rw [ConsistentChain.arity, chainWidthBound_two (by omega)]
    omega
  | _, _, _, .snoc init t, d, h, hd, hh, hfan => by
    have := init.one_le_inDepth
    simp only [ConsistentChain.inDepth, ConsistentChain.maxOutDepth] at hd hh
    have := init.width_le_chainWidthBound hk (d - 1) h (by omega) (by omega) hfan.1
    have := t.width_le_segmentWidth hk (d - 1) h (by omega) (by omega) hfan.2
    have := init.lt
    have := t.lt
    rw [ConsistentChain.arity, ← chainWidthBound_snoc (by omega) init.two_le_arity]
    omega
end

private theorem exists_consistentChain_of_le_chainWidthBound {k h : ℕ} (hk : 2 ≤ k)
    (ihTree : ∀ (a d w : ℕ), 1 ≤ w → w ≤ segmentWidth k d h →
      ∃ t : ConsistentTree a (a + w), t.inDepth ≤ d ∧ t.outDepth ≤ h ∧ t.FanoutAtMost k) :
    ∀ (m a d w : ℕ), 1 ≤ m → m ≤ d → m + 1 ≤ k → 2 ≤ w → w ≤ chainWidthBound k d h (m + 1) →
      ∃ (mid : ℕ) (ch : ConsistentChain a mid (a + w)),
        ch.inDepth ≤ d ∧ ch.maxOutDepth ≤ h ∧ ch.arity ≤ m + 1 ∧ ch.FanoutAtMost k
  | 0, _, _, _, hm1, _, _, _, _ => by omega
  | 1, a, d, w, _, hmd, _, hw2, hwB => by
    rw [chainWidthBound_two hmd] at hwB
    have := segmentWidth_pos k (d - 1) h
    let w₁ := min (w - 1) (segmentWidth k (d - 1) h)
    obtain ⟨t₁, hd₁, hh₁, hf₁⟩ := ihTree a (d - 1) w₁ (by omega) (Nat.min_le_right _ _)
    obtain ⟨t₂, hd₂, hh₂, hf₂⟩ := ihTree (a + w₁) (d - 1) (w - w₁) (by omega) (by omega)
    rw [show a + w = a + w₁ + (w - w₁) by omega]
    exact ⟨a + w₁, .two t₁ t₂, Nat.succ_le_of_lt (max_lt (by omega) (by omega)),
      Nat.max_le.mpr ⟨hh₁, hh₂⟩, le_rfl, ⟨hf₁, hf₂⟩⟩
  | m + 2, a, d, w, _, hmd, hmk, hw2, hwB => by
    by_cases hw_eq : w = 2
    · subst hw_eq
      exact ⟨a + 1, .two (.leaf a) (.leaf (a + 1)), (by omega : 1 ≤ d), Nat.zero_le _,
        (by omega : 2 ≤ m + 2 + 1), ⟨(by omega : 1 ≤ k), (by omega : 1 ≤ k)⟩⟩
    · rw [← chainWidthBound_snoc (by omega) (by omega)] at hwB
      have := segmentWidth_pos k (d - 1) h
      have hcb2 : 2 ≤ chainWidthBound k (d - 1) h (m + 2) :=
        (Nat.le_mul_of_pos_right 2 (segmentWidth_pos k (d - 1 - 1) h)).trans
          ((chainWidthBound_two (by omega)).symm.trans_le
            (chainWidthBound_mono_arity_le hk le_rfl (by omega)))
      let w₁ := min (w - 1) (chainWidthBound k (d - 1) h (m + 2))
      obtain ⟨mid, init, hd_i, hh_i, har_i, hf_i⟩ :=
        exists_consistentChain_of_le_chainWidthBound hk ihTree (m + 1) a (d - 1) w₁
          (by omega) (by omega) (by omega) (by omega) (Nat.min_le_right _ _)
      obtain ⟨last, hd_l, hh_l, hf_l⟩ := ihTree (a + w₁) (d - 1) (w - w₁) (by omega) (by omega)
      rw [show a + w = a + w₁ + (w - w₁) by omega]
      exact ⟨mid, .snoc init last, Nat.succ_le_of_lt (max_lt (by omega) (by omega)),
        Nat.max_le.mpr ⟨hh_i, hh_l⟩, Nat.succ_le_succ har_i, ⟨hf_i, hf_l⟩⟩

private theorem exists_consistentTree_of_le_segmentWidth {k : ℕ} (hk : 2 ≤ k) :
    ∀ (h a d w : ℕ), 1 ≤ w → w ≤ segmentWidth k d h →
      ∃ t : ConsistentTree a (a + w), t.inDepth ≤ d ∧ t.outDepth ≤ h ∧ t.FanoutAtMost k
  | _, _, _, 0, hw1, _ => by omega
  | _, a, _, 1, _, _ => ⟨.leaf a, Nat.zero_le _, Nat.zero_le _, (by omega : 1 ≤ k)⟩
  | 0, _, _, _ + 2, _, hwB => by
    rw [segmentWidth_zero_right] at hwB
    omega
  | _ + 1, _, 0, _ + 2, _, hwB => by
    rw [segmentWidth_zero_left] at hwB
    omega
  | h + 1, a, d + 1, w + 2, _, hwB => by
    let l := min (d + 1) (k - 1)
    have hB : w + 2 ≤ chainWidthBound k (d + 1) h (l + 1) := by
      simpa only [chainWidthBound, segmentWidth, Nat.add_sub_cancel, l,
        Nat.min_eq_right (Nat.min_le_left (d + 1) (k - 1))] using hwB
    obtain ⟨_, ch, hd_c, hh_c, har_c, hf_c⟩ :=
      exists_consistentChain_of_le_chainWidthBound hk
        (exists_consistentTree_of_le_segmentWidth hk h) l a (d + 1) (w + 2)
        (by omega) (Nat.min_le_left _ _) (by omega) (by omega) hB
    exact ⟨.split ch, hd_c, Nat.succ_le_succ hh_c, ⟨by omega, hf_c⟩⟩

private theorem maxConsistentWidth_eq_segmentWidth {k : ℕ} (hk : 2 ≤ k) (d h : ℕ) :
    maxConsistentWidth k d h = segmentWidth k d h := by
  obtain ⟨t, hd, hh, hf⟩ := exists_consistentTree_of_le_segmentWidth hk h 0 d
    (segmentWidth k d h) (segmentWidth_pos k d h) le_rfl
  let p₀ : ConsistentTreePair k d h := ⟨0, 0 + segmentWidth k d h, t, hd, hh, hf⟩
  have hp₀ : p₀.width = segmentWidth k d h := by simp [ConsistentTreePair.width, p₀]
  have hub : ∀ w ∈ {w : ℕ | ∃ p : ConsistentTreePair k d h, p.width = w},
      w ≤ segmentWidth k d h := by
    rintro _ ⟨p, rfl⟩
    exact p.tree.width_le_segmentWidth hk d h p.inDepth_le p.outDepth_le p.fanout_le
  exact le_antisymm (csSup_le ⟨_, p₀, hp₀⟩ hub) (le_csSup ⟨_, hub⟩ ⟨p₀, hp₀⟩)

/-- Boundary value `w_k(d, 0) = 1` ([Sergeev2025PrefixDepth], p. 4). -/
theorem maxConsistentWidth_zero_right {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    maxConsistentWidth k d 0 = 1 := by
  rw [maxConsistentWidth_eq_segmentWidth hk, segmentWidth_zero_right]

/-- Boundary value `w_k(0, h) = 1` ([Sergeev2025PrefixDepth], p. 4). -/
theorem maxConsistentWidth_zero_left {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    maxConsistentWidth k 0 h = 1 := by
  rw [maxConsistentWidth_eq_segmentWidth hk, segmentWidth_zero_left]

/-- Monotonicity `w_k(d, h) ≤ w_k(d + 1, h)` ([Sergeev2025PrefixDepth], Eq. (6)). -/
theorem maxConsistentWidth_mono_left {k : ℕ} (hk : 2 ≤ k) (d h : ℕ) :
    maxConsistentWidth k d h ≤ maxConsistentWidth k (d + 1) h := by
  rw [maxConsistentWidth_eq_segmentWidth hk, maxConsistentWidth_eq_segmentWidth hk]
  exact segmentWidth_mono_left k d h

/-- Halving bound `w_k(d, h) ≤ 2 * w_k(d - 1, h)` for `d ≥ 1` ([Sergeev2025PrefixDepth],
Eq. (7)). -/
theorem maxConsistentWidth_le_two_mul {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (h : ℕ) :
    maxConsistentWidth k d h ≤ 2 * maxConsistentWidth k (d - 1) h := by
  rw [maxConsistentWidth_eq_segmentWidth hk, maxConsistentWidth_eq_segmentWidth hk]
  cases d with
  | zero => omega
  | succ d => exact segmentWidth_le_two_mul hk d h

/-- Sergeev's Claim (4) ([Sergeev2025PrefixDepth], p. 3, Eq. (4)): for `d, h > 0` and
`l = min d (k - 1)`,
`w_k(d, h) = (∑_{i=1}^{l-1} w_k(d - i, h - 1)) + 2 * w_k(d - l, h - 1)`. -/
theorem maxConsistentWidth_eq {k d h : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hh : 0 < h) :
    maxConsistentWidth k d h =
      (∑ i ∈ Finset.Ico 1 (min d (k - 1)), maxConsistentWidth k (d - i) (h - 1)) +
        2 * maxConsistentWidth k (d - min d (k - 1)) (h - 1) := by
  cases d with
  | zero => omega
  | succ d =>
    cases h with
    | zero => omega
    | succ h =>
      simp only [maxConsistentWidth_eq_segmentWidth hk, Nat.add_sub_cancel]
      rfl

/-- Exact closed form `w_2(d, h) = 2 ^ min d h` at fanout `k = 2`. -/
theorem maxConsistentWidth_two (d h : ℕ) :
    maxConsistentWidth 2 d h = 2 ^ min d h := by
  rw [maxConsistentWidth_eq_segmentWidth (by omega)]
  induction h generalizing d with
  | zero => simp [segmentWidth_zero_right]
  | succ h ih =>
    cases d with
    | zero => simp [segmentWidth_zero_left]
    | succ d =>
      simp only [segmentWidth, Nat.min_eq_right (by omega : 2 - 1 ≤ d + 1), Finset.Ico_self,
        Finset.sum_empty, Nat.zero_add, Nat.add_sub_cancel, ih d, Nat.succ_min_succ, Nat.pow_succ,
        Nat.mul_comm]

/-- Order-`k` linear recurrence for the diagonal sum `∑_{d=0}^D f d (D - d)` of any two-parameter
sequence `f` satisfying `f 0 h = 1` and the Sergeev segment-width recurrence. -/
theorem diagSum_recurrence {R : Type*} [CommSemiring R] {k D : ℕ}
    (hk : 2 ≤ k) (hD : k ≤ D) (f : ℕ → ℕ → R)
    (hf0 : ∀ h, f 0 h = 1)
    (hfrec : ∀ d h, f (d + 1) (h + 1) =
      (∑ j ∈ Finset.Ico 1 (min (d + 1) (k - 1)), f (d + 1 - j) h) +
        2 * f (d + 1 - min (d + 1) (k - 1)) h) :
    (∑ d ∈ Finset.range (D + 1), f d (D - d)) =
      (∑ i ∈ Finset.Ico 2 k, ∑ m ∈ Finset.range (D - i + 1), f m (D - i - m)) +
        2 * (∑ m ∈ Finset.range (D - k + 1), f m (D - k - m)) +
        f D 0 + ((k - 1 : ℕ) : R) := by
  have hreidx (a : ℕ) (ha : a < D) :
      ∑ d ∈ Finset.Ico a D, f (d - a) (D - d - 1) =
        ∑ m ∈ Finset.range (D - (a + 1) + 1), f m (D - (a + 1) - m) := by
    rw [Finset.sum_Ico_eq_sum_range, show D - (a + 1) + 1 = D - a by omega]
    exact Finset.sum_congr rfl fun m _ => by
      rw [Nat.add_sub_cancel_left, show D - (a + m) - 1 = D - (a + 1) - m by omega]
  have h0 : ∑ d ∈ Finset.range D, f d (D - d) = 1 + ∑ d ∈ Finset.Ico 1 D, f d (D - d) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < D), Nat.sub_zero, hf0]
  have hterm : ∀ d ∈ Finset.Ico 1 D,
      f d (D - d) =
        (∑ j ∈ Finset.Ico 1 (min (d + 1) (k - 1)), f (d - j) (D - d - 1)) +
          if d < k - 1 then 1 else 2 * f (d - (k - 1)) (D - d - 1) := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨h', hh'⟩ : ∃ h', D - (d' + 1) = h' + 1 := ⟨D - (d' + 1) - 1, by omega⟩
    rw [hh', Nat.add_sub_cancel, hfrec]
    split_ifs with hlt
    · rw [Nat.min_eq_left (by omega : d' + 1 ≤ k - 1),
        Nat.min_eq_left (by omega : d' + 1 + 1 ≤ k - 1),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ d' + 1), Nat.sub_self, hf0]
      ring
    · rw [Nat.min_eq_right (by omega : k - 1 ≤ d' + 1),
        Nat.min_eq_right (by omega : k - 1 ≤ d' + 1 + 1)]
  have hfub :
      (∑ d ∈ Finset.Ico 1 D, ∑ j ∈ Finset.Ico 1 (min (d + 1) (k - 1)), f (d - j) (D - d - 1)) =
        ∑ i ∈ Finset.Ico 2 k, ∑ m ∈ Finset.range (D - i + 1), f m (D - i - m) := by
    rw [Finset.sum_comm' (t' := Finset.Ico 1 (k - 1)) (s' := fun j => Finset.Ico j D) fun d j => by
      simp only [Finset.mem_Ico]
      omega]
    rw [Finset.sum_congr rfl fun j hj =>
      hreidx j (Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (by omega))]
    simpa only [show k - 1 + 1 = k by omega] using
      Finset.sum_Ico_add' (fun i => ∑ m ∈ Finset.range (D - i + 1), f m (D - i - m)) 1 (k - 1) 1
  have hrem :
      (∑ d ∈ Finset.Ico 1 D, if d < k - 1 then (1 : R) else 2 * f (d - (k - 1)) (D - d - 1)) =
        ((k - 2 : ℕ) : R) + 2 * ∑ m ∈ Finset.range (D - k + 1), f m (D - k - m) := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ D),
      Finset.sum_congr rfl fun d hd =>
        ite_eq_left_iff.mpr fun h => absurd (Finset.mem_Ico.mp hd).2 h,
      Finset.sum_congr rfl fun d hd =>
        ite_eq_right_iff.mpr fun h => absurd (Finset.mem_Ico.mp hd).1 (not_le.mpr h),
      Finset.sum_const, Nat.card_Ico, nsmul_one, show k - 1 - 1 = k - 2 by omega,
      ← Finset.mul_sum, hreidx (k - 1) (by omega), show k - 1 + 1 = k by omega]
  rw [Finset.sum_range_succ, Nat.sub_self, h0, Finset.sum_congr rfl hterm,
    Finset.sum_add_distrib, hfub, hrem, show ((k - 1 : ℕ) : R) = ((k - 2 : ℕ) : R) + 1 by
      rw [show k - 1 = (k - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]]
  ring

/-- Sergeev's order-`k` linear recurrence ([Sergeev2025PrefixDepth], p. 4): for `k ≥ 2` and
`D ≥ k`, `w_k*(D) = (∑_{i=2}^{k-1} w_k*(D - i)) + 2 * w_k*(D - k) + k`. -/
theorem maxCircuitWidthUpper_recurrence {k D : ℕ} (hk : 2 ≤ k) (hD : k ≤ D) :
    maxCircuitWidthUpper k D =
      (∑ i ∈ Finset.Ico 2 k, maxCircuitWidthUpper k (D - i)) +
        2 * maxCircuitWidthUpper k (D - k) + k := by
  have hW (m : ℕ) : maxCircuitWidthUpper k m =
      ∑ d ∈ Finset.range (m + 1), segmentWidth k d (m - d) :=
    Finset.sum_congr rfl fun d _ => maxConsistentWidth_eq_segmentWidth hk d (m - d)
  rw [hW D, hW (D - k), Finset.sum_congr rfl (fun i _ => hW (D - i)),
    diagSum_recurrence hk hD (segmentWidth k) (segmentWidth_zero_left k) (fun _ _ => rfl),
    segmentWidth_zero_right]
  simp only [Nat.cast_id]
  omega

/-! #### Constructive compilation of optimal fanout-bounded prefix circuits -/

private theorem wire_cases_castSucc_or_last {N g : ℕ} (w : Wire N (g + 1)) :
    w = .gate (Fin.last g) ∨ ∃ u : Wire N g, w = u.castSucc := by
  cases w with
  | input i => exact Or.inr ⟨.input i, rfl⟩
  | gate k => exact Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨.gate j, rfl⟩) k

private theorem castSucc_ne_lastGate {N g : ℕ} (u : Wire N g) :
    u.castSucc ≠ .gate (Fin.last g) := by
  cases u <;> simp [Wire.castSucc, Fin.castSucc_ne_last]

private def lineUses {N g : ℕ} (l : Line prefixSignature N g) (w : Wire N g) : ℕ :=
  (Finset.univ.filter fun a : Fin (prefixSignature.Arity l.op) => l.wires a = w).card

private theorem lineUses_mapWires_last {N g : ℕ} (l : Line prefixSignature N g) :
    lineUses (l.mapWires Wire.Renaming.castSucc) (.gate (Fin.last g)) = 0 := by
  simp [lineUses, castSucc_ne_lastGate]

private theorem lineUses_mapWires_castSucc {N g : ℕ} (l : Line prefixSignature N g) (u : Wire N g) :
    lineUses (l.mapWires Wire.Renaming.castSucc) u.castSucc = lineUses l u := by
  simp only [lineUses, Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
    Wire.castSucc_injective.eq_iff]
  rfl

private def progOutDeg {N g : ℕ} (p : Program prefixSignature N g) (w : Wire N g) : ℕ :=
  ∑ k : Fin g, lineUses (p.lines k) w

private theorem progOutDeg_empty {N : ℕ} (w : Wire N 0) :
    progOutDeg (.empty : Program prefixSignature N 0) w = 0 := rfl

private theorem progOutDeg_gate_last {N g : ℕ} (p : Program prefixSignature N g)
    (line : Line prefixSignature N g) :
    progOutDeg (p.gate line) (.gate (Fin.last g)) = 0 := by
  rw [progOutDeg, Fin.sum_univ_castSucc, Program.lines_gate_last]
  simp only [Program.lines_gate_castSucc, lineUses_mapWires_last, Finset.sum_const_zero]

private theorem progOutDeg_gate_castSucc {N g : ℕ} (p : Program prefixSignature N g)
    (line : Line prefixSignature N g) (u : Wire N g) :
    progOutDeg (p.gate line) u.castSucc = progOutDeg p u + lineUses line u := by
  rw [progOutDeg, Fin.sum_univ_castSucc, Program.lines_gate_last]
  simp only [Program.lines_gate_castSucc, lineUses_mapWires_castSucc, progOutDeg]

private theorem progOutDeg_eq_circuit_outDeg {N m : ℕ} (c : Circuit prefixSignature N m)
    (w : Wire N c.size) :
    c.outDeg w = progOutDeg c.program w := by
  rw [c.outDeg_eq_card_filter, progOutDeg]
  simp only [lineUses]
  rw [← Finset.card_sigma]
  congr 1
  ext ⟨k, a⟩
  rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Circuit.slotWire]

/-- Interval validity of a line under the current endpoints. -/
private abbrev ValidPrefixLine {N g : ℕ} (lo hi : Wire N g → ℕ)
    (gateLo gateHi : ℕ) : Line prefixSignature N g → Prop
  | ⟨.id, wires⟩ => gateLo = lo (wires 0) ∧ gateHi = hi (wires 0)
  | ⟨.mul, wires⟩ =>
    lo (wires 0) < hi (wires 0) ∧ hi (wires 0) = lo (wires 1) ∧
    lo (wires 1) < hi (wires 1) ∧ gateLo = lo (wires 0) ∧ gateHi = hi (wires 1)

private structure PrefixBuilder (N g : ℕ) where
  program : Program prefixSignature N g
  outs : ℕ → Option (Wire N g)
  lo : Wire N g → ℕ
  hi : Wire N g → ℕ
  validInputs : ∀ i : Fin N, lo (.input i) = i.val ∧ hi (.input i) = i.val + 1
  validGates : ∀ k : Fin g, ValidPrefixLine lo hi (lo (.gate k)) (hi (.gate k)) (program.lines k)

private def PrefixBuilder.mulCost {N g : ℕ} (B : PrefixBuilder N g) : ℕ :=
  B.program.cost fun | .mul => 1 | .id => 0

private def PrefixBuilder.uses {N g : ℕ} (B : PrefixBuilder N g) (w : Wire N g) : ℕ :=
  progOutDeg B.program w + ((Finset.range N).filter fun j => B.outs j = some w).card

private structure BuilderExt {N g g' : ℕ} (B : PrefixBuilder N g) (B' : PrefixBuilder N g') where
  emb : Wire N g → Wire N g'
  emb_injective : Function.Injective emb
  emb_input : ∀ i : Fin N, emb (.input i) = .input i
  lo_emb : ∀ u, B'.lo (emb u) = B.lo u
  hi_emb : ∀ u, B'.hi (emb u) = B.hi u
  depth_emb : ∀ u, B'.program.wireDepths (emb u) = B.program.wireDepths u
  outs_old : ∀ j w, B.outs j = some w → B'.outs j = some (emb w)

private def BuilderExt.trans {N g₀ g₁ g₂ : ℕ} {B₀ : PrefixBuilder N g₀}
    {B₁ : PrefixBuilder N g₁} {B₂ : PrefixBuilder N g₂}
    (e₁ : BuilderExt B₀ B₁) (e₂ : BuilderExt B₁ B₂) : BuilderExt B₀ B₂ where
  emb := e₂.emb ∘ e₁.emb
  emb_injective := e₂.emb_injective.comp e₁.emb_injective
  emb_input i := by simp only [Function.comp_apply, e₁.emb_input, e₂.emb_input]
  lo_emb u := by simp only [Function.comp_apply, e₂.lo_emb, e₁.lo_emb]
  hi_emb u := by simp only [Function.comp_apply, e₂.hi_emb, e₁.hi_emb]
  depth_emb u := by simp only [Function.comp_apply, e₂.depth_emb, e₁.depth_emb]
  outs_old j w h := e₂.outs_old j (e₁.emb w) (e₁.outs_old j w h)

/-- Output `j` of `B` is assigned a wire computing the prefix `[0, j + 1)` at depth `≤ D`. -/
private def PrefixBuilder.HasOut {N g : ℕ} (B : PrefixBuilder N g) (j D : ℕ) : Prop :=
  ∃ w, B.outs j = some w ∧ B.lo w = 0 ∧ B.hi w = j + 1 ∧ B.program.wireDepths w ≤ D

private theorem PrefixBuilder.HasOut.mono {N g : ℕ} {B : PrefixBuilder N g} {j D D' : ℕ}
    (h : B.HasOut j D) (hD : D ≤ D') : B.HasOut j D' :=
  let ⟨w, hw, hlo, hhi, hd⟩ := h
  ⟨w, hw, hlo, hhi, hd.trans hD⟩

/-- An extension keeps every assigned output, with its interval and depth. -/
private theorem BuilderExt.hasOut {N g g' : ℕ} {B : PrefixBuilder N g} {B' : PrefixBuilder N g'}
    (e : BuilderExt B B') {j D : ℕ} (h : B.HasOut j D) : B'.HasOut j D :=
  let ⟨w, hw, hlo, hhi, hd⟩ := h
  ⟨e.emb w, e.outs_old j w hw, (e.lo_emb w).trans hlo, (e.hi_emb w).trans hhi,
    (e.depth_emb w).trans_le hd⟩

private def PrefixBuilder.empty (N : ℕ) : PrefixBuilder N 0 where
  program := .empty
  outs _ := none
  lo | .input i => i.val | .gate k => k.elim0
  hi | .input i => i.val + 1 | .gate k => k.elim0
  validInputs _ := ⟨rfl, rfl⟩
  validGates k := k.elim0

private theorem PrefixBuilder.uses_empty {N : ℕ} (w : Wire N 0) :
    (PrefixBuilder.empty N).uses w = 0 := by
  simp [PrefixBuilder.uses, PrefixBuilder.empty, progOutDeg_empty]

private def PrefixBuilder.assignOut {N g : ℕ} (B : PrefixBuilder N g) (j₀ : ℕ)
    (w₀ : Wire N g) : PrefixBuilder N g where
  program := B.program
  outs j := if j = j₀ then some w₀ else B.outs j
  lo := B.lo
  hi := B.hi
  validInputs := B.validInputs
  validGates := B.validGates

private def PrefixBuilder.assignOutExt {N g : ℕ} (B : PrefixBuilder N g) (j₀ : ℕ)
    (w₀ : Wire N g) (hnone : B.outs j₀ = none) :
    BuilderExt B (B.assignOut j₀ w₀) where
  emb := id
  emb_injective := Function.injective_id
  emb_input _ := rfl
  lo_emb _ := rfl
  hi_emb _ := rfl
  depth_emb _ := rfl
  outs_old j w hw := by
    have hj : j ≠ j₀ := fun heq => by simp [heq, hnone] at hw
    simp only [PrefixBuilder.assignOut, id_eq, hj, ↓reduceIte, hw]

private theorem PrefixBuilder.hasOut_assignOut {N g : ℕ} (B : PrefixBuilder N g) {j D : ℕ}
    {w : Wire N g} (hlo : B.lo w = 0) (hhi : B.hi w = j + 1) (hd : B.program.wireDepths w ≤ D) :
    (B.assignOut j w).HasOut j D :=
  ⟨w, by simp only [PrefixBuilder.assignOut, ↓reduceIte], hlo, hhi, hd⟩

private theorem PrefixBuilder.uses_assignOut {N g : ℕ} (B : PrefixBuilder N g) {j₀ : ℕ}
    (hj₀ : j₀ < N) (w₀ u : Wire N g) (hnone : B.outs j₀ = none) :
    (B.assignOut j₀ w₀).uses u = B.uses u + if u = w₀ then 1 else 0 := by
  rw [PrefixBuilder.uses, PrefixBuilder.uses, Finset.card_filter, Finset.card_filter,
    ← Finset.add_sum_erase (Finset.range N) _ (Finset.mem_range.mpr hj₀),
    ← Finset.add_sum_erase (Finset.range N) (fun j => if B.outs j = some u then 1 else 0)
      (Finset.mem_range.mpr hj₀)]
  have hrest : ∑ j ∈ (Finset.range N).erase j₀,
      (if (B.assignOut j₀ w₀).outs j = some u then 1 else 0) =
      ∑ j ∈ (Finset.range N).erase j₀, if B.outs j = some u then 1 else 0 :=
    Finset.sum_congr rfl fun j hj => by simp [PrefixBuilder.assignOut, (Finset.mem_erase.mp hj).1]
  rw [hrest]
  simp only [PrefixBuilder.assignOut, ↓reduceIte, Option.some.injEq, hnone, reduceCtorEq, eq_comm]
  omega

private def liftWireVal {N g : ℕ} (f : Wire N g → ℕ) (lastVal : ℕ) : Wire N (g + 1) → ℕ
  | .input i => f (.input i)
  | .gate k => Fin.lastCases lastVal (fun j => f (.gate j)) k

private theorem liftWireVal_castSucc {N g : ℕ} (f : Wire N g → ℕ) (lastVal : ℕ) (u : Wire N g) :
    liftWireVal f lastVal u.castSucc = f u := by
  cases u <;> simp [Wire.castSucc, liftWireVal]

private theorem liftWireVal_last {N g : ℕ} (f : Wire N g → ℕ) (lastVal : ℕ) :
    liftWireVal f lastVal (.gate (Fin.last g)) = lastVal := by
  simp only [liftWireVal, Fin.lastCases_last]

private theorem ValidPrefixLine.castSucc {N g : ℕ} {lo hi : Wire N g → ℕ}
    {l : Line prefixSignature N g} {a b newLo newHi : ℕ} (h : ValidPrefixLine lo hi a b l) :
    ValidPrefixLine (liftWireVal lo newLo) (liftWireVal hi newHi) a b
      (l.mapWires Wire.Renaming.castSucc) := by
  rcases l with ⟨op, wires⟩
  cases op <;> simpa [ValidPrefixLine, Line.mapWires, liftWireVal_castSucc] using h

private def PrefixBuilder.addLine {N g : ℕ} (B : PrefixBuilder N g)
    (l : Line prefixSignature N g) (a b : ℕ) (h : ValidPrefixLine B.lo B.hi a b l) :
    PrefixBuilder N (g + 1) where
  program := B.program.gate l
  outs j := (B.outs j).map Wire.castSucc
  lo := liftWireVal B.lo a
  hi := liftWireVal B.hi b
  validInputs i := B.validInputs i
  validGates := by
    refine Fin.lastCases ?_ (fun j => ?_)
    · rw [Program.lines_gate_last, liftWireVal_last, liftWireVal_last]
      exact h.castSucc
    · rw [Program.lines_gate_castSucc]
      change ValidPrefixLine _ _ (liftWireVal B.lo a (Wire.gate j).castSucc)
        (liftWireVal B.hi b (Wire.gate j).castSucc) _
      rw [liftWireVal_castSucc, liftWireVal_castSucc]
      exact (B.validGates j).castSucc

private def PrefixBuilder.addLineExt {N g : ℕ} (B : PrefixBuilder N g)
    (l : Line prefixSignature N g) (a b : ℕ) (h : ValidPrefixLine B.lo B.hi a b l) :
    BuilderExt B (B.addLine l a b h) where
  emb := Wire.castSucc
  emb_injective := Wire.castSucc_injective
  emb_input _ := rfl
  lo_emb u := liftWireVal_castSucc B.lo a u
  hi_emb u := liftWireVal_castSucc B.hi b u
  depth_emb u := Program.wireDepths_gate_castSucc B.program l u
  outs_old j w hw := by simp only [PrefixBuilder.addLine, hw, Option.map_some]

private theorem PrefixBuilder.uses_addLine_last {N g : ℕ} (B : PrefixBuilder N g)
    (l : Line prefixSignature N g) (a b : ℕ) (h : ValidPrefixLine B.lo B.hi a b l) :
    (B.addLine l a b h).uses (.gate (Fin.last g)) = 0 := by
  simp [PrefixBuilder.uses, PrefixBuilder.addLine, progOutDeg_gate_last, castSucc_ne_lastGate]

private theorem PrefixBuilder.uses_addLine_castSucc {N g : ℕ} (B : PrefixBuilder N g)
    (l : Line prefixSignature N g) (a b : ℕ) (h : ValidPrefixLine B.lo B.hi a b l) (u : Wire N g) :
    (B.addLine l a b h).uses u.castSucc = B.uses u + lineUses l u := by
  unfold PrefixBuilder.uses PrefixBuilder.addLine
  dsimp only
  have hout : ((Finset.range N).filter fun j => (B.outs j).map Wire.castSucc = some u.castSucc) =
      (Finset.range N).filter fun j => B.outs j = some u := by
    ext j
    simp [Wire.castSucc_injective.eq_iff]
  rw [progOutDeg_gate_castSucc, hout, Nat.add_right_comm]

private def PrefixBuilder.addId {N g : ℕ} (B : PrefixBuilder N g) (w₀ : Wire N g) :
    PrefixBuilder N (g + 1) :=
  B.addLine ⟨.id, fun _ => w₀⟩ (B.lo w₀) (B.hi w₀) ⟨rfl, rfl⟩

private def PrefixBuilder.addIdExt {N g : ℕ} (B : PrefixBuilder N g) (w₀ : Wire N g) :
    BuilderExt B (B.addId w₀) :=
  B.addLineExt _ _ _ _

private theorem PrefixBuilder.uses_addId_castSucc {N g : ℕ} (B : PrefixBuilder N g)
    (w₀ u : Wire N g) : (B.addId w₀).uses u.castSucc = B.uses u + if u = w₀ then 1 else 0 := by
  rw [PrefixBuilder.addId, PrefixBuilder.uses_addLine_castSucc]
  simp only [lineUses, Finset.card_filter, Fin.sum_univ_one, eq_comm]

private theorem PrefixBuilder.depth_addId_last {N g : ℕ} (B : PrefixBuilder N g)
    (w₀ : Wire N g) :
    (B.addId w₀).program.wireDepths (.gate (Fin.last g)) =
      B.program.wireDepths w₀ + 1 := by
  rw [PrefixBuilder.addId, PrefixBuilder.addLine,
    wireDepths_gate_id _ (Fin.last g) (fun _ => w₀.castSucc)
      (by rw [Program.lines_gate_last]; rfl),
    Program.wireDepths_gate_castSucc]

private theorem PrefixBuilder.lo_addId_last {N g : ℕ} (B : PrefixBuilder N g) (w₀ : Wire N g) :
    (B.addId w₀).lo (.gate (Fin.last g)) = B.lo w₀ := liftWireVal_last _ _

private theorem PrefixBuilder.hi_addId_last {N g : ℕ} (B : PrefixBuilder N g) (w₀ : Wire N g) :
    (B.addId w₀).hi (.gate (Fin.last g)) = B.hi w₀ := liftWireVal_last _ _

private theorem PrefixBuilder.mulCost_addId {N g : ℕ} (B : PrefixBuilder N g) (w₀ : Wire N g) :
    (B.addId w₀).mulCost = B.mulCost := by
  simp only [PrefixBuilder.mulCost, PrefixBuilder.addId, PrefixBuilder.addLine,
    Program.cost_gate, Nat.add_zero]

private def mulWires {N g : ℕ} (w₀ w₁ : Wire N g) : Fin 2 → Wire N g
  | 0 => w₀
  | 1 => w₁

private def PrefixBuilder.addMul {N g : ℕ} (B : PrefixBuilder N g) (w₀ w₁ : Wire N g)
    (h0 : B.lo w₀ < B.hi w₀) (hmid : B.hi w₀ = B.lo w₁) (h1 : B.lo w₁ < B.hi w₁) :
    PrefixBuilder N (g + 1) :=
  B.addLine ⟨.mul, mulWires w₀ w₁⟩ (B.lo w₀) (B.hi w₁) ⟨h0, hmid, h1, rfl, rfl⟩

private def PrefixBuilder.addMulExt {N g : ℕ} (B : PrefixBuilder N g) (w₀ w₁ : Wire N g)
    (h0 : B.lo w₀ < B.hi w₀) (hmid : B.hi w₀ = B.lo w₁) (h1 : B.lo w₁ < B.hi w₁) :
    BuilderExt B (B.addMul w₀ w₁ h0 hmid h1) :=
  B.addLineExt _ _ _ _

private theorem PrefixBuilder.uses_addMul_castSucc {N g : ℕ} (B : PrefixBuilder N g)
    (w₀ w₁ : Wire N g) (h0 : B.lo w₀ < B.hi w₀) (hmid : B.hi w₀ = B.lo w₁)
    (h1 : B.lo w₁ < B.hi w₁) (u : Wire N g) :
    (B.addMul w₀ w₁ h0 hmid h1).uses u.castSucc =
      B.uses u + (if u = w₀ then 1 else 0) + (if u = w₁ then 1 else 0) := by
  rw [PrefixBuilder.addMul, PrefixBuilder.uses_addLine_castSucc]
  simp only [lineUses, Finset.card_filter, Fin.sum_univ_two, mulWires, eq_comm, Nat.add_assoc]

private theorem PrefixBuilder.depth_addMul_last {N g : ℕ} (B : PrefixBuilder N g)
    (w₀ w₁ : Wire N g) (h0 : B.lo w₀ < B.hi w₀) (hmid : B.hi w₀ = B.lo w₁)
    (h1 : B.lo w₁ < B.hi w₁) :
    (B.addMul w₀ w₁ h0 hmid h1).program.wireDepths (.gate (Fin.last g)) =
      max (B.program.wireDepths w₀) (B.program.wireDepths w₁) + 1 := by
  simp only [PrefixBuilder.addMul, PrefixBuilder.addLine]
  rw [wireDepths_gate_mul _ (Fin.last g) (Wire.Renaming.castSucc ∘ mulWires w₀ w₁)
      (by rw [Program.lines_gate_last]; rfl)]
  simp only [Function.comp_apply, mulWires, Wire.Renaming.castSucc_apply,
    Program.wireDepths_gate_castSucc]

private theorem PrefixBuilder.lo_addMul_last {N g : ℕ} (B : PrefixBuilder N g)
    (w₀ w₁ : Wire N g) (h0 : B.lo w₀ < B.hi w₀) (hmid : B.hi w₀ = B.lo w₁)
    (h1 : B.lo w₁ < B.hi w₁) :
    (B.addMul w₀ w₁ h0 hmid h1).lo (.gate (Fin.last g)) = B.lo w₀ := liftWireVal_last _ _

private theorem PrefixBuilder.hi_addMul_last {N g : ℕ} (B : PrefixBuilder N g)
    (w₀ w₁ : Wire N g) (h0 : B.lo w₀ < B.hi w₀) (hmid : B.hi w₀ = B.lo w₁)
    (h1 : B.lo w₁ < B.hi w₁) :
    (B.addMul w₀ w₁ h0 hmid h1).hi (.gate (Fin.last g)) = B.hi w₁ := liftWireVal_last _ _

private theorem PrefixBuilder.mulCost_addMul {N g : ℕ} (B : PrefixBuilder N g)
    (w₀ w₁ : Wire N g) (h0 : B.lo w₀ < B.hi w₀) (hmid : B.hi w₀ = B.lo w₁)
    (h1 : B.lo w₁ < B.hi w₁) :
    (B.addMul w₀ w₁ h0 hmid h1).mulCost = B.mulCost + 1 := by
  simp only [PrefixBuilder.mulCost, PrefixBuilder.addMul, PrefixBuilder.addLine, Program.cost_gate]

private theorem PrefixBuilder.toCircuit_spec {N g k D : ℕ} (B : PrefixBuilder N g)
    (houts : ∀ j : Fin N, B.HasOut j.val D)
    (huses : ∀ w : Wire N g, B.uses w ≤ k) :
    ∃ c : PrefixCircuit N,
      IsIntervalPrefixCircuit c ∧
      IsUniversalPrefixCircuit c ∧
      FanoutAtMost c k ∧
      binaryComplexity c = B.mulCost ∧
      c.depth ≤ D ∧
      (∀ j : Fin N, ∀ w, B.outs j.val = some w →
        c.outputDepths j = B.program.wireDepths w) := by
  choose outWire hout_eq hout_lo hout_hi hout_depth using houts
  let c : PrefixCircuit N := ⟨B.program, outWire⟩
  have hint : IsIntervalPrefixCircuit c :=
    ⟨B.lo, B.hi, B.validInputs, fun k => by
      have hk := B.validGates k
      cases h : B.program.lines k with
      | mk op _ => cases op <;> simpa only [c, h, ValidPrefixLine] using hk,
      fun j => ⟨hout_lo j, hout_hi j⟩⟩
  refine ⟨c, hint, hint.isUniversalPrefixCircuit, fun w => ?_, rfl,
    (Circuit.depth_le_iff c).mpr hout_depth, fun j w hw => by
      simp [Circuit.outputDepths, c, Option.some.inj ((hout_eq j).symm.trans hw)]⟩
  have hfan_eq : wireFanout c w = B.uses w := by
    simp only [wireFanout, PrefixBuilder.uses, progOutDeg_eq_circuit_outDeg c w, Finset.card_filter,
      Finset.sum_fin_eq_sum_range]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      have hlt := Finset.mem_range.mp hj
      simp [c, hlt, hout_eq ⟨j, hlt⟩]
  exact hfan_eq ▸ huses w

private theorem PrefixBuilder.uses_assignOut_le {N g k : ℕ} (B : PrefixBuilder N g) {j₀ : ℕ}
    (hj₀ : j₀ < N) (w₀ : Wire N g) (hnone : B.outs j₀ = none)
    (hw₀ : B.uses w₀ + 1 ≤ k) (hall : ∀ w : Wire N g, B.uses w ≤ k) :
    ∀ w' : Wire N g, (B.assignOut j₀ w₀).uses w' ≤ k := by
  intro w'
  rw [B.uses_assignOut hj₀ w₀ w' hnone]
  have := hall w'
  split_ifs with h <;> subst_vars <;> omega

private theorem PrefixBuilder.uses_addId_le {N g k : ℕ} (B : PrefixBuilder N g) (w₀ : Wire N g)
    (hw₀ : B.uses w₀ + 1 ≤ k) (hall : ∀ w : Wire N g, B.uses w ≤ k) :
    ∀ w' : Wire N (g + 1), (B.addId w₀).uses w' ≤ k := by
  intro w'
  rcases wire_cases_castSucc_or_last w' with rfl | ⟨u, rfl⟩
  · exact (B.uses_addLine_last _ _ _ _).trans_le (Nat.zero_le k)
  · rw [B.uses_addId_castSucc]
    have := hall u
    split_ifs with h <;> subst_vars <;> omega

private theorem PrefixBuilder.uses_addMul_of_disjoint {N g : ℕ} (B : PrefixBuilder N g)
    {w₀ w₁ u : Wire N g} (h0 : B.lo w₀ < B.hi w₀) (hmid : B.hi w₀ = B.lo w₁)
    (h1 : B.lo w₁ < B.hi w₁) (hdisj : B.hi u ≤ B.lo w₀ ∨ B.hi w₁ ≤ B.lo u) :
    (B.addMul w₀ w₁ h0 hmid h1).uses u.castSucc = B.uses u := by
  have hne₀ : u ≠ w₀ :=
    hdisj.elim (fun h => ne_of_apply_ne B.hi (by omega)) (fun h => ne_of_apply_ne B.lo (by omega))
  have hne₁ : u ≠ w₁ :=
    hdisj.elim (fun h => ne_of_apply_ne B.hi (by omega)) (fun h => ne_of_apply_ne B.lo (by omega))
  simp only [B.uses_addMul_castSucc, hne₀, hne₁, ↓reduceIte, Nat.add_zero]

private theorem PrefixBuilder.uses_addMul_le {N g k : ℕ} (B : PrefixBuilder N g)
    (w₀ w₁ : Wire N g) (h0 : B.lo w₀ < B.hi w₀) (hmid : B.hi w₀ = B.lo w₁)
    (h1 : B.lo w₁ < B.hi w₁) (hw₀ : B.uses w₀ + 1 ≤ k) (hw₁ : B.uses w₁ + 1 ≤ k)
    (hall : ∀ w : Wire N g, B.uses w ≤ k) :
    ∀ w' : Wire N (g + 1), (B.addMul w₀ w₁ h0 hmid h1).uses w' ≤ k := by
  intro w'
  rcases wire_cases_castSucc_or_last w' with rfl | ⟨u, rfl⟩
  · exact (B.uses_addLine_last _ _ _ _).trans_le (Nat.zero_le k)
  · rw [B.uses_addMul_castSucc]
    have := hall u
    split_ifs <;> subst_vars <;> omega

/-- Compilation specification for a `ConsistentTree a b` on a `PrefixBuilder`: given a `[0, a)`
prefix wire `v` of sufficient depth and zero remaining uses, produces a `[a, b)` root `u` and
fills outputs `[a - 1, b - 1)`. -/
private abbrev CompileTreeSpec (N k : ℕ) {a b : ℕ} (t : ConsistentTree a b) : Prop :=
  ∀ {g : ℕ} (B : PrefixBuilder N g) (v : Wire N g),
    1 ≤ a → b ≤ N → t.FanoutAtMost k →
    B.lo v = 0 → B.hi v = a → B.uses v = 0 →
    t.inDepth ≤ B.program.wireDepths v →
    (∀ j, a - 1 ≤ j → B.outs j = none) →
    (∀ i : Fin N, a ≤ i.val → i.val < b → B.uses (.input i) = 0) →
    (∀ w : Wire N g, B.uses w ≤ k) →
    ∃ (g' : ℕ) (B' : PrefixBuilder N g') (e : BuilderExt B B') (u : Wire N g'),
      B'.lo u = a ∧ B'.hi u = b ∧
      B'.program.wireDepths u ≤ t.inDepth ∧
      B'.uses u = 0 ∧
      B'.mulCost = B.mulCost + 2 * (b - a - 1) ∧
      (∀ j, a - 1 ≤ j → j < b - 1 → B'.HasOut j (B.program.wireDepths v + t.outDepth)) ∧
      (∀ j, b - 1 ≤ j → B'.outs j = none) ∧
      (∀ w : Wire N g, w ≠ v → (B.hi w ≤ a ∨ b ≤ B.lo w) → B'.uses (e.emb w) = B.uses w) ∧
      (∀ w' : Wire N g', B'.uses w' ≤ k)

/-- Buffer wire `v` with an `id` gate and compile `t` from the buffered wire. Shared by the
`.buffer` case of `compileTree_exists`, the `.two` case of `compileChain_exists`, and
`exists_optimalPrefixCircuit_of_segmentWidths`. -/
private theorem compileTreeAfterId {N k a b : ℕ} (t : ConsistentTree a b)
    (ht : CompileTreeSpec N k t) {g : ℕ} (B : PrefixBuilder N g) (v : Wire N g)
    (ha : 1 ≤ a) (hbN : b ≤ N) (hfan : t.FanoutAtMost k)
    (hv_lo : B.lo v = 0) (hv_hi : B.hi v = a) (hv_uses : B.uses v + 1 ≤ k)
    (hv_d : t.inDepth ≤ B.program.wireDepths v + 1)
    (houts : ∀ j, a - 1 ≤ j → B.outs j = none)
    (hin : ∀ i : Fin N, a ≤ i.val → i.val < b → B.uses (.input i) = 0)
    (hall : ∀ w : Wire N g, B.uses w ≤ k) :
    ∃ (g' : ℕ) (B' : PrefixBuilder N g') (e : BuilderExt B B') (u : Wire N g'),
      B'.lo u = a ∧ B'.hi u = b ∧
      B'.program.wireDepths u ≤ t.inDepth ∧
      B'.uses u = 0 ∧
      B'.uses (e.emb v) = B.uses v + 1 ∧
      B'.mulCost = B.mulCost + 2 * (b - a - 1) ∧
      (∀ j, a - 1 ≤ j → j < b - 1 → B'.HasOut j (B.program.wireDepths v + t.outDepth + 1)) ∧
      (∀ j, b - 1 ≤ j → B'.outs j = none) ∧
      (∀ w : Wire N g, w ≠ v → (B.hi w ≤ a ∨ b ≤ B.lo w) → B'.uses (e.emb w) = B.uses w) ∧
      (∀ w' : Wire N g', B'.uses w' ≤ k) := by
  let B₁ := B.addId v
  let e₁ := B.addIdExt v
  obtain ⟨g₂, B₂, e₂, u, hu_lo, hu_hi, hu_d, hu_u, hcost, hout_in, hout_none, hold, hall₂⟩ :=
    ht B₁ (.gate (Fin.last g)) ha hbN hfan ((B.lo_addId_last v).trans hv_lo)
      ((B.hi_addId_last v).trans hv_hi) (B.uses_addLine_last _ _ _ _)
      (by
        rw [B.depth_addId_last]
        omega)
      (fun j hj => by simp [B₁, PrefixBuilder.addId, PrefixBuilder.addLine, houts j hj])
      (fun i hi1 hi2 => by
        have hne : (Wire.input i : Wire N g) ≠ v :=
          ne_of_apply_ne B.lo ((B.validInputs i).1.trans_ne (by omega))
        simpa only [show (Wire.input i : Wire N (g + 1)) = (Wire.input i).castSucc from rfl,
          B₁, B.uses_addId_castSucc, hne, ↓reduceIte, Nat.add_zero] using hin i hi1 hi2)
      (B.uses_addId_le v hv_uses hall)
  refine ⟨g₂, B₂, e₁.trans e₂, u, hu_lo, hu_hi, hu_d, hu_u, ?_,
    hcost.trans (by rw [B.mulCost_addId]),
    fun j hj1 hj2 => (hout_in j hj1 hj2).mono (by
      rw [B.depth_addId_last]
      omega),
    hout_none, fun w hw_ne hw_rng => ?_, hall₂⟩
  · simpa only [BuilderExt.trans, Function.comp_apply, e₁, B₁, PrefixBuilder.addIdExt,
      PrefixBuilder.addLineExt, B.uses_addId_castSucc, ↓reduceIte] using
      hold (e₁.emb v) (castSucc_ne_lastGate v) (Or.inl ((e₁.hi_emb v).trans_le hv_hi.le))
  · simpa only [BuilderExt.trans, Function.comp_apply, e₁, B₁, PrefixBuilder.addIdExt,
      PrefixBuilder.addLineExt, B.uses_addId_castSucc, hw_ne, ↓reduceIte, Nat.add_zero] using
      hold (e₁.emb w) (castSucc_ne_lastGate w)
        (hw_rng.imp ((e₁.hi_emb w).trans_le) (fun h => h.trans_eq (e₁.lo_emb w).symm))

/-- Final step shared by both cases of `compileChain_exists`. Given the builder `B₁` compiled from
`B` for every tree of a chain except the last, whose root `u_init` covers `[a, m₂)`, multiply the
spine wire by `u_init`, compile `last` from the product, and multiply `u_init` by the root of
`last`. -/
private theorem compileChain_snoc {N k a m₂ b : ℕ} (hk : 2 ≤ k) (last : ConsistentTree m₂ b)
    (hlast : CompileTreeSpec N k last)
    {g g₁ : ℕ} (B : PrefixBuilder N g) (v : Wire N g) (B₁ : PrefixBuilder N g₁)
    (e₁ : BuilderExt B B₁) (u_init : Wire N g₁) (r dIn dOut : ℕ)
    (ha : 1 ≤ a) (hbN : b ≤ N) (ham : a < m₂) (hmb : m₂ < b) (hfan : last.FanoutAtMost k)
    (hv_lo : B.lo v = 0) (hv_hi : B.hi v = a) (hv_uses : B.uses v + (r + 1) ≤ k)
    (hv_depth : max dIn last.inDepth + 1 ≤ B.program.wireDepths v)
    (hin_free : ∀ i : Fin N, a ≤ i.val → i.val < b → B.uses (.input i) = 0)
    (hui_lo : B₁.lo u_init = a) (hui_hi : B₁.hi u_init = m₂)
    (hui_d : B₁.program.wireDepths u_init ≤ dIn) (hui_u : B₁.uses u_init = 0)
    (hv_B₁_uses : B₁.uses (e₁.emb v) = B.uses v + r)
    (hcost₁ : B₁.mulCost = B.mulCost + 2 * (m₂ - a - 1))
    (hout₁_in : ∀ j, a - 1 ≤ j → j < m₂ - 1 →
      B₁.HasOut j (B.program.wireDepths v + dOut + 1))
    (hout₁_none : ∀ j, m₂ - 1 ≤ j → B₁.outs j = none)
    (hold₁ : ∀ w : Wire N g, w ≠ v → (B.hi w ≤ a ∨ m₂ ≤ B.lo w) → B₁.uses (e₁.emb w) = B.uses w)
    (hall₁ : ∀ w' : Wire N g₁, B₁.uses w' ≤ k) :
    ∃ (g' : ℕ) (B' : PrefixBuilder N g') (e : BuilderExt B B') (u : Wire N g'),
      B'.lo u = a ∧ B'.hi u = b ∧
      B'.program.wireDepths u ≤ max dIn last.inDepth + 1 ∧
      B'.uses u = 0 ∧
      B'.uses (e.emb v) = B.uses v + (r + 1) ∧
      B'.mulCost = B.mulCost + 2 * (b - a - 1) ∧
      (∀ j, a - 1 ≤ j → j < b - 1 →
        B'.HasOut j (B.program.wireDepths v + max dOut last.outDepth + 1)) ∧
      (∀ j, b - 1 ≤ j → B'.outs j = none) ∧
      (∀ w : Wire N g, w ≠ v → (B.hi w ≤ a ∨ b ≤ B.lo w) → B'.uses (e.emb w) = B.uses w) ∧
      (∀ w' : Wire N g', B'.uses w' ≤ k) := by
  let v₁ := e₁.emb v
  have hv₁_lo : B₁.lo v₁ = 0 := (e₁.lo_emb v).trans hv_lo
  have hv₁_hi : B₁.hi v₁ = a := (e₁.hi_emb v).trans hv_hi
  have hv₁_u : B₁.uses v₁ = B.uses v + r := hv_B₁_uses
  have hv₁_ne_ui : v₁ ≠ u_init := ne_of_apply_ne B₁.lo (by omega)
  let B₂ := B₁.addMul v₁ u_init (by omega) (by omega) (by omega)
  let e₂ := B₁.addMulExt v₁ u_init (by omega) (by omega) (by omega)
  have hv₂_d : B₂.program.wireDepths (.gate (Fin.last g₁)) = B.program.wireDepths v + 1 := by
    rw [B₁.depth_addMul_last, e₁.depth_emb]
    omega
  obtain ⟨g₃, B₃, e₃, u_last, hul_lo, hul_hi, hul_d, hul_u, hcost₃, hout₃_in, hout₃_none, hold₃,
      hall₃⟩ :=
    hlast B₂ (.gate (Fin.last g₁)) (by omega) hbN hfan ((B₁.lo_addMul_last ..).trans hv₁_lo)
      ((B₁.hi_addMul_last ..).trans hui_hi) (B₁.uses_addLine_last _ _ _ _) (by omega)
      (fun j hj => by simp [B₂, PrefixBuilder.addMul, PrefixBuilder.addLine, hout₁_none j hj])
      (fun i hi1 hi2 =>
        (B₁.uses_addMul_of_disjoint (u := .input i) _ _ _
          (Or.inr ((B₁.validInputs i).1.symm ▸ hui_hi ▸ hi1))).trans
          ((e₁.emb_input i ▸ hold₁ (.input i)
            (ne_of_apply_ne B.lo ((B.validInputs i).1.trans_ne (by omega)))
            (Or.inr ((B.validInputs i).1.symm ▸ hi1))).trans (hin_free i (by omega) hi2)))
      (B₁.uses_addMul_le v₁ u_init _ _ _ (by omega) (by omega) hall₁)
  let e₂₃ := e₂.trans e₃
  let ui₃ := e₂₃.emb u_init
  have hui₃_lo : B₃.lo ui₃ = a := (e₂₃.lo_emb _).trans hui_lo
  have hui₃_hi : B₃.hi ui₃ = m₂ := (e₂₃.hi_emb _).trans hui_hi
  have hui₃_u : B₃.uses ui₃ = 1 := by
    simpa only [ui₃, e₂₃, BuilderExt.trans, Function.comp_apply, e₂, B₂, PrefixBuilder.addMulExt,
      PrefixBuilder.addLineExt, B₁.uses_addMul_castSucc, hv₁_ne_ui.symm, ↓reduceIte, hui_u] using
      hold₃ (e₂.emb u_init) (castSucc_ne_lastGate u_init)
        (Or.inl ((e₂.hi_emb _).trans_le hui_hi.le))
  let B₄ := B₃.addMul ui₃ u_last (by omega) (by omega) (by omega)
  let e₄ := B₃.addMulExt ui₃ u_last (by omega) (by omega) (by omega)
  refine ⟨g₃ + 1, B₄, (e₁.trans e₂₃).trans e₄, .gate (Fin.last g₃),
    (B₃.lo_addMul_last ..).trans hui₃_lo, (B₃.hi_addMul_last ..).trans hul_hi, ?_,
    B₃.uses_addLine_last _ _ _ _, ?_, ?_,
    fun j hj1 hj2 => if hjm : j < m₂ - 1 then
      ((e₂₃.trans e₄).hasOut (hout₁_in j hj1 hjm)).mono (by omega)
    else (e₄.hasOut (hout₃_in j (by omega) hj2)).mono (by omega),
    fun j hj => by simp [B₄, PrefixBuilder.addMul, PrefixBuilder.addLine, hout₃_none j hj],
    fun w hw_ne hw_rng => ?_, B₃.uses_addMul_le ui₃ u_last _ _ _ (by omega) (by omega) hall₃⟩
  · rw [B₃.depth_addMul_last, e₂₃.depth_emb]
    omega
  · have hv₃_u : B₃.uses (e₂₃.emb v₁) = B.uses v + (r + 1) := by
      simpa only [e₂₃, BuilderExt.trans, Function.comp_apply, e₂, B₂, PrefixBuilder.addMulExt,
        PrefixBuilder.addLineExt, B₁.uses_addMul_castSucc, hv₁_ne_ui, ↓reduceIte, hv₁_u,
        Nat.add_zero, Nat.add_assoc] using
        hold₃ (e₂.emb v₁) (castSucc_ne_lastGate v₁) (Or.inl ((e₂.hi_emb _).trans_le (by omega)))
    exact (B₃.uses_addMul_of_disjoint (u := e₂₃.emb v₁) _ _ _
      (Or.inl (((e₂₃.hi_emb v₁).trans hv₁_hi).trans_le hui₃_lo.ge))).trans hv₃_u
  · rw [B₃.mulCost_addMul, hcost₃, B₁.mulCost_addMul, hcost₁]
    omega
  · let w₁ := e₁.emb w
    have hne_ui₁ : w₁ ≠ u_init := hw_rng.elim
      (fun h => ne_of_apply_ne B₁.hi (((e₁.hi_emb w).trans_le h).trans_lt (by omega)).ne)
      (fun h => ne_of_apply_ne B₁.lo ((e₁.lo_emb w).symm ▸ (by omega : B.lo w ≠ B₁.lo u_init)))
    exact (B₃.uses_addMul_of_disjoint (u := e₂₃.emb w₁) _ _ _
      (hw_rng.imp (fun h => ((e₂₃.hi_emb w₁).trans (e₁.hi_emb w)).trans_le (by omega))
        (fun h => (by omega : B₃.hi u_last ≤ B.lo w).trans_eq
          ((e₂₃.lo_emb w₁).trans (e₁.lo_emb w)).symm))).trans <|
      (hold₃ (e₂.emb w₁) (castSucc_ne_lastGate w₁)
        (hw_rng.imp (fun h => ((e₂.hi_emb w₁).trans (e₁.hi_emb w)).trans_le (by omega))
          (fun h => h.trans_eq ((e₂.lo_emb w₁).trans (e₁.lo_emb w)).symm))).trans
        (by simpa only [e₂, B₂, PrefixBuilder.addMulExt, PrefixBuilder.addLineExt,
          B₁.uses_addMul_castSucc, hne_ui₁, w₁, v₁, e₁.emb_injective.ne hw_ne, ↓reduceIte,
          Nat.add_zero] using hold₁ w hw_ne (hw_rng.imp_right fun h => by omega))

mutual
private theorem compileTree_exists {N k : ℕ} (hk : 2 ≤ k) :
    ∀ {a b : ℕ} (t : ConsistentTree a b), CompileTreeSpec N k t
  | _, _, .leaf a, g, B, v, ha, hbN, _, hv_lo, hv_hi, hv_uses, _, houts_free, hin_free,
      hall_uses => by
    have hnone : B.outs (a - 1) = none := houts_free (a - 1) le_rfl
    let u : Wire N g := .input ⟨a, hbN⟩
    have hvu : u ≠ v :=
      ne_of_apply_ne B.lo ((B.validInputs ⟨a, hbN⟩).1.trans_ne (hv_lo.symm ▸ Nat.ne_of_gt ha))
    refine ⟨g, B.assignOut (a - 1) v, B.assignOutExt (a - 1) v hnone, u,
      (B.validInputs ⟨a, hbN⟩).1, (B.validInputs ⟨a, hbN⟩).2, le_rfl,
      by simpa only [B.uses_assignOut (by omega) v u hnone, hvu, ↓reduceIte, Nat.add_zero] using
        hin_free ⟨a, hbN⟩ le_rfl (Nat.lt_succ_self a),
      by simp [PrefixBuilder.mulCost, PrefixBuilder.assignOut],
      fun j hj1 hj2 => by
        obtain rfl : j = a - 1 := by omega
        exact B.hasOut_assignOut hv_lo (by omega) (Nat.le_add_right _ _),
      fun j hj => by
        simp [PrefixBuilder.assignOut, show j ≠ a - 1 by omega, houts_free j (by omega)],
      fun w hw_ne _ => by
        simp [PrefixBuilder.assignOutExt, B.uses_assignOut (by omega) v w hnone, hw_ne],
      B.uses_assignOut_le (by omega) v hnone (by omega) hall_uses⟩
  | _, _, .buffer c, _, B, v, ha, hbN, hfan, hv_lo, hv_hi, hv_uses, hv_depth, houts_free,
      hin_free, hall_uses => by
    obtain ⟨g', B', e, u, h1, h2, h3, h4, -, h5, h6, h7, h8, h9⟩ :=
      compileTreeAfterId c (compileTree_exists hk c) B v ha hbN hfan.2 hv_lo hv_hi (by omega)
        (Nat.le_succ_of_le hv_depth) houts_free hin_free hall_uses
    exact ⟨g', B', e, u, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | _, _, .split ch, _, B, v, ha, hbN, hfan, hv_lo, hv_hi, hv_uses, hv_depth, houts_free,
      hin_free, hall_uses => by
    have := hfan.1
    obtain ⟨g', B', e, u, h1, h2, h3, h4, -, h5, h6, h7, h8, h9⟩ :=
      compileChain_exists hk ch B v ha hbN hfan.2 hv_lo hv_hi (by omega) hv_depth
        houts_free hin_free hall_uses
    exact ⟨g', B', e, u, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem compileChain_exists {N k : ℕ} (hk : 2 ≤ k) :
    ∀ {a m₀ b : ℕ} (ch : ConsistentChain a m₀ b) {g : ℕ} (B : PrefixBuilder N g) (v : Wire N g),
      1 ≤ a → b ≤ N → ch.FanoutAtMost k →
      B.lo v = 0 → B.hi v = a → B.uses v + ch.arity ≤ k →
      ch.inDepth ≤ B.program.wireDepths v →
      (∀ j, a - 1 ≤ j → B.outs j = none) →
      (∀ i : Fin N, a ≤ i.val → i.val < b → B.uses (.input i) = 0) →
      (∀ w : Wire N g, B.uses w ≤ k) →
      ∃ (g' : ℕ) (B' : PrefixBuilder N g') (e : BuilderExt B B') (u : Wire N g'),
        B'.lo u = a ∧ B'.hi u = b ∧
        B'.program.wireDepths u ≤ ch.inDepth ∧
        B'.uses u = 0 ∧
        B'.uses (e.emb v) = B.uses v + ch.arity ∧
        B'.mulCost = B.mulCost + 2 * (b - a - 1) ∧
        (∀ j, a - 1 ≤ j → j < b - 1 →
          B'.HasOut j (B.program.wireDepths v + ch.maxOutDepth + 1)) ∧
        (∀ j, b - 1 ≤ j → B'.outs j = none) ∧
        (∀ w : Wire N g, w ≠ v → (B.hi w ≤ a ∨ b ≤ B.lo w) → B'.uses (e.emb w) = B.uses w) ∧
        (∀ w' : Wire N g', B'.uses w' ≤ k)
  | _, _, _, .two t₁ t₂, _, B, v, ha, hbN, hfan, hv_lo, hv_hi, hv_uses, hv_depth, houts_free,
      hin_free, hall_uses => by
    have := t₁.lt
    have := t₂.lt
    simp only [ConsistentChain.arity, ConsistentChain.inDepth] at hv_uses hv_depth
    obtain ⟨_, B₁, e₁, u₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      compileTreeAfterId t₁ (compileTree_exists hk t₁) B v ha (by omega) hfan.1 hv_lo hv_hi
        (by omega) (by omega) houts_free (fun i hi1 hi2 => hin_free i hi1 (by omega)) hall_uses
    exact compileChain_snoc hk t₂ (compileTree_exists hk t₂) B v B₁ e₁ u₁ 1 t₁.inDepth t₁.outDepth
      ha hbN t₁.lt t₂.lt hfan.2 hv_lo hv_hi hv_uses hv_depth hin_free
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | _, _, _, .snoc init last, _, B, v, ha, hbN, hfan, hv_lo, hv_hi, hv_uses, hv_depth,
      houts_free, hin_free, hall_uses => by
    have := init.lt
    have := last.lt
    simp only [ConsistentChain.arity, ConsistentChain.inDepth] at hv_uses hv_depth
    obtain ⟨_, B₁, e₁, u_init, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      compileChain_exists hk init B v ha (by omega) hfan.1 hv_lo hv_hi (by omega) (by omega)
        houts_free (fun i hi1 hi2 => hin_free i hi1 (by omega)) hall_uses
    exact compileChain_snoc hk last (compileTree_exists hk last) B v B₁ e₁ u_init init.arity
      init.inDepth init.maxOutDepth ha hbN init.lt last.lt hfan.2 hv_lo hv_hi hv_uses hv_depth
      hin_free h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
end

/-- Synthesis from a choice of segment widths: given widths `1 ≤ w d ≤ w_k(d, D - 1 - d)` for
`d < D` summing to `N - 1`, segment `d` compiles a consistent tree over the next `w d` inputs and
multiplies its root into the running prefix, giving an optimal fanout-`k` universal prefix circuit
of depth exactly `D` ([Sergeev2025PrefixDepth], p. 3). -/
private theorem exists_optimalPrefixCircuit_of_segmentWidths {N k D : ℕ} (hk : 2 ≤ k)
    (hN : 1 ≤ N) (w : ℕ → ℕ) (hw : ∀ d < D, 1 ≤ w d ∧ w d ≤ segmentWidth k d (D - 1 - d))
    (hw_sum : 1 + ∑ d ∈ Finset.range D, w d = N) :
    ∃ c : PrefixCircuit N, IsOptimalPrefixCircuit c ∧ FanoutAtMost c k ∧ c.depth = D := by
  let prefSum (r : ℕ) : ℕ := 1 + ∑ d ∈ Finset.range r, w d
  have hloop : ∀ r ≤ D,
      ∃ (g : ℕ) (B : PrefixBuilder N g) (v : Wire N g),
        B.lo v = 0 ∧ B.hi v = prefSum r ∧ B.program.wireDepths v = r ∧
        B.uses v = 0 ∧ B.mulCost + r = 2 * (prefSum r - 1) ∧
        (∀ j < prefSum r - 1, B.HasOut j D) ∧
        (∀ j, prefSum r - 1 ≤ j → B.outs j = none) ∧
        (∀ i : Fin N, prefSum r ≤ i.val → B.uses (.input i) = 0) ∧
        (∀ w' : Wire N g, B.uses w' ≤ k) := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨0, PrefixBuilder.empty N, .input ⟨0, hN⟩, rfl, rfl, rfl,
        PrefixBuilder.uses_empty _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl,
        fun _ _ => PrefixBuilder.uses_empty _,
        fun _ => (PrefixBuilder.uses_empty _).trans_le (Nat.zero_le k)⟩
    | succ d ih =>
      intro hdD
      obtain ⟨g, B, v, hv_lo, hv_hi, hv_d, hv_u, hcost, hout_lt, hout_ge, hin_ge, hall⟩ :=
        ih (by omega)
      obtain ⟨hw_pos, hw_ub⟩ := hw d hdD
      have hsucc : prefSum (d + 1) = prefSum d + w d := by
        simp [prefSum, Finset.sum_range_succ, Nat.add_assoc]
      have hbN : prefSum d + w d ≤ N :=
        hsucc ▸ hw_sum ▸ Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono hdD)) 1
      rw [hsucc]
      set a := prefSum d
      have ha1 : 1 ≤ a := Nat.le_add_right 1 _
      obtain ⟨t, ht_in, ht_out, ht_fan⟩ :=
        exists_consistentTree_of_le_segmentWidth hk (D - 1 - d) a d (w d) hw_pos hw_ub
      obtain ⟨g₂, B₂, e, u, hu_lo, hu_hi, hu_d, hu_u, hv2_u, hcost₂, hout₂_in, hout₂_none, hold₂,
          hall₂⟩ :=
        compileTreeAfterId t (compileTree_exists hk t) B v ha1 hbN ht_fan
          hv_lo hv_hi (by omega) (by omega) hout_ge (fun i hi _ => hin_ge i hi) hall
      have hv2_lo : B₂.lo (e.emb v) = 0 := (e.lo_emb v).trans hv_lo
      have hv2_hi : B₂.hi (e.emb v) = a := (e.hi_emb v).trans hv_hi
      let B₃ := B₂.addMul (e.emb v) u (by omega) (by omega) (by omega)
      refine ⟨g₂ + 1, B₃, .gate (Fin.last g₂), (B₂.lo_addMul_last ..).trans hv2_lo,
        (B₂.hi_addMul_last ..).trans hu_hi, ?_, B₂.uses_addLine_last _ _ _ _, ?_,
        fun j hj => if hja : j < a - 1 then
          (e.trans (B₂.addMulExt (e.emb v) u _ _ _)).hasOut (hout_lt j hja)
        else (B₂.addMulExt (e.emb v) u _ _ _).hasOut ((hout₂_in j (by omega) hj).mono (by omega)),
        fun j hj => by simp [B₃, PrefixBuilder.addMul, PrefixBuilder.addLine, hout₂_none j hj],
        fun i hi => (B₂.uses_addMul_of_disjoint (u := .input i) _ _ _
          (Or.inr ((B₂.validInputs i).1.symm ▸ hu_hi ▸ hi))).trans
          ((e.emb_input i ▸ hold₂ (.input i)
            (ne_of_apply_ne B.lo ((B.validInputs i).1.trans_ne (by omega)))
            (Or.inr ((B.validInputs i).1.symm ▸ hi))).trans (hin_ge i (by omega))),
        B₂.uses_addMul_le (e.emb v) u _ _ _ (by omega) (by omega) hall₂⟩
      · rw [B₂.depth_addMul_last, e.depth_emb, hv_d]
        omega
      · rw [B₂.mulCost_addMul, hcost₂]
        omega
  obtain ⟨g, B, v, hv_lo, hv_hi, hv_d, hv_u, hcost, hout_lt, hout_ge, -, hall⟩ := hloop D le_rfl
  rw [show prefSum D = N from hw_sum] at hv_hi hcost hout_lt hout_ge
  have hnone := hout_ge (N - 1) le_rfl
  obtain ⟨c, -, huniv, hfan, hbc, hdepth_le, hout_d⟩ :=
    (B.assignOut (N - 1) v).toCircuit_spec (D := D)
      (fun j => if hjeq : j.val = N - 1 then hjeq ▸ B.hasOut_assignOut hv_lo (by omega) hv_d.le
        else (B.assignOutExt (N - 1) v hnone).hasOut (hout_lt j.val (by omega)))
      (B.uses_assignOut_le (by omega) v hnone (by omega) hall)
  have hdepth : c.depth = D := le_antisymm hdepth_le <|
    hv_d ▸ hout_d ⟨N - 1, by omega⟩ v (by simp [PrefixBuilder.assignOut]) ▸
      c.outputDepths_le_depth ⟨N - 1, by omega⟩
  refine ⟨c, ⟨huniv, ?_⟩, hfan, hdepth⟩
  rw [hbc, hdepth]
  exact hcost.trans (Nat.mul_sub 2 N 1)

/-- The ripple-carry circuit: `N - 1` segments of width one give an optimal fanout-`k` universal
prefix circuit of depth `N - 1`. -/
theorem exists_rippleOptimalPrefixCircuit {N k : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    ∃ c : PrefixCircuit N, IsOptimalPrefixCircuit c ∧ FanoutAtMost c k ∧ c.depth = N - 1 :=
  exists_optimalPrefixCircuit_of_segmentWidths hk hN (fun _ => 1)
    (fun d _ => ⟨le_rfl, segmentWidth_pos k d _⟩)
    (by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]
      omega)

/-- Constructive existence of an optimal (zero-deficiency) fanout-`k` universal prefix circuit of
depth at most `D` for every width `1 ≤ N ≤ 1 + w_k*(D - 1)` when `k ≥ 2` and `D ≥ 1`
([Sergeev2025PrefixDepth], p. 3, Eq. (3)). -/
theorem exists_optimalPrefixCircuit_of_le_maxCircuitWidthUpper {N k D : ℕ}
    (hk : 2 ≤ k) (hD : 1 ≤ D) (hN : 1 ≤ N) (hN_ub : N ≤ 1 + maxCircuitWidthUpper k (D - 1)) :
    ∃ c : PrefixCircuit N, IsOptimalPrefixCircuit c ∧ FanoutAtMost c k ∧ c.depth ≤ D := by
  by_cases hND : N ≤ D
  · obtain ⟨c, hopt, hfan, hdepth⟩ := exists_rippleOptimalPrefixCircuit hk hN
    exact ⟨c, hopt, hfan, by omega⟩
  · let f (d : ℕ) : ℕ := segmentWidth k d (D - 1 - d)
    let R := N - 1 - D
    let S (m : ℕ) : ℕ := ∑ d ∈ Finset.range m, (f d - 1)
    let w (d : ℕ) : ℕ := 1 + (min R (S (d + 1)) - min R (S d))
    have hS_step (d : ℕ) : S (d + 1) = S d + (f d - 1) := Finset.sum_range_succ _ d
    have hSD : S D + D = maxCircuitWidthUpper k (D - 1) := by
      rw [maxCircuitWidthUpper, Nat.sub_add_cancel hD]
      simpa only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Nat.mul_one] using Finset.sum_congr (rfl : Finset.range D = Finset.range D) fun d _ =>
        (Nat.sub_add_cancel (segmentWidth_pos k d (D - 1 - d))).trans
          (maxConsistentWidth_eq_segmentWidth hk d (D - 1 - d)).symm
    have htele (m : ℕ) : ∑ d ∈ Finset.range m, (min R (S (d + 1)) - min R (S d)) = min R (S m) := by
      induction m with
      | zero => simp [S]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have := hS_step m
        omega
    obtain ⟨c, hopt, hfan, hdepth⟩ := exists_optimalPrefixCircuit_of_segmentWidths (D := D) hk hN w
      (fun d _ => by
        have := hS_step d
        have : 1 ≤ f d := segmentWidth_pos k d (D - 1 - d)
        exact ⟨Nat.le_add_right _ _, show 1 + (min R (S (d + 1)) - min R (S d)) ≤ f d by omega⟩)
      (by
        simp only [w, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Nat.mul_one, htele D]
        omega)
    exact ⟨c, hopt, hfan, hdepth.le⟩

end Cslib.Circuits.Prefix
