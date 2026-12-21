/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BitString
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Probability.PMF.Pointwise

/-!
# Discrete distribution generating trees

A discrete distribution generating (DDG) tree reads independent fair bits and eventually commits to
an outcome. Following [KnuthYao1976] and [CoverThomas2006], Section 5.11, it is a possibly infinite
complete binary tree whose leaves carry outcomes. Here such a tree is presented by its prefix
labelling `output : List Bool → Option α`: `output w = some a` means that the walk along `w` has
reached a leaf labelled `a`, and `none` means it is still at an internal node. Leaves are absorbing.

Running on `n` fair bits gives `run T n : PMF (Option α)`. `run T n none` is the probability
`P(T > n)` that more than `n` flips are needed. The output law is the monotone limit
`outputProb T a = ⨆ n, run T n (some a)`. The expected number of flips is the tail sum
`expectedFlips T = ∑ₙ P(T > n)`. `expectedFlips_eq_tsum_mul` identifies it with
`∑ₖ (k + 1) P(T = k + 1)` whenever the tree halts almost surely, as every tree generating a `PMF`
distribution does (`tendsto_run_none_of_generates`). `expectedFlips_eq_top` covers trees that
fail to halt with positive probability.

## Main definitions

* `Cslib.Probability.DDGTree`: binary decision trees over fair bits with outcome-labelled leaves.
* `Cslib.Probability.DDGTree.run`: the outcome after reading `n` fair bits, or `none`.
* `Cslib.Probability.DDGTree.outputProb`, `.Generates`: the distribution of the eventual output.
* `Cslib.Probability.DDGTree.expectedFlips`: the expected number of fair bits read.
* `Cslib.Probability.DDGTree.ofCounts`: a tree with a prescribed number of depth-`k` positions
  lying at or below a leaf labelled `a`, for every depth `k` and outcome `a`.

## Main results

* `Cslib.Probability.DDGTree.run_ofCounts`: `ofCounts t` stops with outcome `a` within `n` flips
  with probability `t n a / 2 ^ n`, provided the counts are inherited (`2 * t k a ≤ t (k + 1) a`)
  and fit the Kraft-type budget `∑ₐ t k a ≤ 2 ^ k`.
* `Cslib.Probability.DDGTree.expectedFlips_eq_tsum_mul`: tail-sum formula for the expected
  stopping time.
* `Cslib.Probability.DDGTree.tendsto_run_none_of_generates`: generators of `PMF` distributions halt
  almost surely.

## References

* [D. E. Knuth, A. C. Yao, *The complexity of nonuniform random number generation*][KnuthYao1976].
* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], Section 5.11.
-/

public section

open scoped ENNReal
open Filter Topology

namespace Cslib.Probability

/-- A discrete distribution generating tree, given by its prefix labelling. `output w = some a`
when reading the bits `w` reaches a leaf labelled `a`, and `output w = none` while the walk is at an
internal node. Leaves are absorbing: further bits do not change the outcome. The tree may be
infinite. -/
@[ext] structure DDGTree (α : Type*) where
  /-- The outcome reached after reading a finite bit string, if any. -/
  output : List Bool → Option α
  /-- Once a leaf is reached, later bits are ignored. -/
  output_append_singleton : ∀ (w : List Bool) (a : α) (b : Bool),
    output w = some a → output (w ++ [b]) = some a

namespace DDGTree

variable {α : Type*}

/-- The result of running the tree on `n` independent fair bits: `some a` if it has reached a leaf
labelled `a`, and `none` if it needs more than `n` bits. -/
@[expose] noncomputable def run (T : DDGTree α) (n : ℕ) : PMF (Option α) :=
  (BitString.uniformList n).map T.output

/-- Probability that the tree eventually outputs `a`. -/
@[expose] noncomputable def outputProb (T : DDGTree α) (a : α) : ℝ≥0∞ :=
  ⨆ n, T.run n (some a)

/-- The tree generates `p` when its eventual output has law `p`. -/
@[expose] def Generates (T : DDGTree α) (p : PMF α) : Prop :=
  ∀ a, T.outputProb a = p a

/-- Expected number of fair bits read before a leaf is reached: the tail sum `∑ₙ P(T > n)` of the
stopping time `T`. It is `⊤` when the tree fails to halt with positive probability. -/
@[expose] noncomputable def expectedFlips (T : DDGTree α) : ℝ≥0∞ :=
  ∑' n, T.run n none

/-- A leaf is never left. -/
theorem output_append {T : DDGTree α} {w : List Bool} {a : α} (h : T.output w = some a)
    (v : List Bool) : T.output (w ++ v) = some a := by
  induction v using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton v b ih => exact List.append_assoc w v [b] ▸ T.output_append_singleton _ a b ih

/-- If the root is a leaf, every bit string reaches it. -/
theorem output_eq_of_output_nil {T : DDGTree α} {a : α} (h : T.output [] = some a)
    (w : List Bool) : T.output w = some a := by
  simpa using output_append h w

/-- The subtree reached after reading `b` first. -/
@[expose] def child (T : DDGTree α) (b : Bool) : DDGTree α where
  output w := T.output (b :: w)
  output_append_singleton w a c h := by
    simpa using T.output_append_singleton (b :: w) a c h

@[simp] theorem child_output (T : DDGTree α) (b : Bool) (w : List Bool) :
    (T.child b).output w = T.output (b :: w) := rfl

/-- With no bits, the tree reports its root. -/
@[simp] theorem run_zero (T : DDGTree α) : T.run 0 = PMF.pure (T.output []) := by
  simp [run]

/-- One more bit: flip a fair coin, then run the chosen subtree. -/
theorem run_succ (T : DDGTree α) (n : ℕ) :
    T.run (n + 1) = (PMF.uniformOfFintype Bool).bind (fun b => (T.child b).run n) := by
  simp only [run, BitString.uniformList_succ, PMF.map_bind, PMF.map_comp]
  rfl

/-- A tree whose root is a leaf labelled `a` outputs `a` without reading any bit. -/
theorem run_eq_pure_of_output_nil {T : DDGTree α} {a : α} (h : T.output [] = some a) (n : ℕ) :
    T.run n = PMF.pure (some a) := by
  rw [run, show T.output = Function.const _ (some a) from funext (output_eq_of_output_nil h),
    PMF.map_const]

/-- Probabilities of a fixed outcome increase with the number of bits. -/
theorem run_le_run_succ (T : DDGTree α) (n : ℕ) (a : α) :
    T.run n (some a) ≤ T.run (n + 1) (some a) := by
  rw [run, run, BitString.uniformList_snoc, PMF.map_bind, PMF.map_apply, PMF.bind_apply]
  refine tsum_le_tsum fun w => ?_
  split_ifs with hw
  · rw [PMF.map_comp, show T.output ∘ (w ++ [·]) = Function.const _ (some a) from
      funext (T.output_append_singleton w a · hw.symm), PMF.map_const, PMF.pure_apply_self, mul_one]
  · exact bot_le

theorem monotone_run (T : DDGTree α) (a : α) : Monotone fun n => T.run n (some a) :=
  monotone_nat_of_le_succ fun n => T.run_le_run_succ n a

theorem run_le_outputProb (T : DDGTree α) (n : ℕ) (a : α) : T.run n (some a) ≤ T.outputProb a :=
  le_iSup (fun n => T.run n (some a)) n

theorem tendsto_run_outputProb (T : DDGTree α) (a : α) :
    Tendsto (fun n => T.run n (some a)) atTop (𝓝 (T.outputProb a)) :=
  tendsto_atTop_iSup (T.monotone_run a)

/-- After `n` fair bits every event has dyadic probability `c / 2 ^ n`. -/
theorem exists_run_eq_div (T : DDGTree α) (n : ℕ) (o : Option α) :
    ∃ c : ℕ, T.run n o = c / 2 ^ n := by
  classical
  exact ⟨_, BitString.uniformList_map_apply T.output n o⟩

theorem run_none_add_sum [Fintype α] (T : DDGTree α) (n : ℕ) :
    T.run n none + ∑ a, T.run n (some a) = 1 := by
  rw [← Fintype.sum_option (fun o => T.run n o),
    ← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe]

/-- The probability `P(T > n)` of needing more than `n` bits is nonincreasing in `n`. -/
theorem run_succ_none_le (T : DDGTree α) (n : ℕ) : T.run (n + 1) none ≤ T.run n none := by
  rw [run, run, BitString.uniformList_snoc, PMF.map_bind, PMF.map_apply, PMF.bind_apply]
  refine tsum_le_tsum fun w => ?_
  split_ifs with hw
  · exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (Ne.symm hw)
    simp [PMF.map_comp, PMF.map_apply, T.output_append_singleton w a _ ha]

theorem antitone_run_none (T : DDGTree α) : Antitone fun n => T.run n none :=
  antitone_nat_of_succ_le T.run_succ_none_le

/-- A tree generating a `PMF` distribution halts almost surely. -/
theorem tendsto_run_none_of_generates {T : DDGTree α} {p : PMF α}
    (hT : T.Generates p) : Tendsto (fun n => T.run n none) atTop (𝓝 0) := by
  classical
  have h1 : (⨅ n, T.run n none) + 1 ≤ 1 := by
    conv_lhs => rw [← p.tsum_coe, tsum_eq_iSup_sum, ENNReal.add_iSup]
    refine iSup_le fun s => le_of_tendsto (tendsto_const_nhds.add
      (tendsto_finsetSum s fun a _ => hT a ▸ T.tendsto_run_outputProb a))
      (Eventually.of_forall fun n => ?_)
    have hsum : T.run n none + ∑ a ∈ s, T.run n (some a) =
        ∑ o ∈ insert none (s.map ⟨Option.some, Option.some_injective α⟩), T.run n o := by
      simp [Finset.sum_insert]
    exact (add_le_add (iInf_le (fun k => T.run k none) n) le_rfl).trans
      (hsum.le.trans ((T.run n).tsum_coe ▸ sum_le_tsum _))
  have h0 : ⨅ n, T.run n none = 0 :=
    (ENNReal.add_left_inj ENNReal.one_ne_top).1
      ((le_antisymm h1 le_add_self).trans (zero_add 1).symm)
  simpa only [h0] using tendsto_atTop_iInf T.antitone_run_none

/-! ## The tail-sum formula -/

section TailSum

variable {f : ℕ → ℝ≥0∞}

private theorem tsum_eq_tsum_mul_tsub (hf : Antitone f) (h0 : Tendsto f atTop (𝓝 0)) :
    ∑' n, f n = ∑' k : ℕ, ((k : ℝ≥0∞) + 1) * (f k - f (k + 1)) := by
  have htail (n : ℕ) : ∑' k, (if n ≤ k then f k - f (k + 1) else 0) = f n := by
    have hsum (m : ℕ) : ∑ k ∈ Finset.range m, (if n ≤ k then f k - f (k + 1) else 0) =
        f n - f (max n m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        split_ifs with h
        · rw [max_eq_right h, max_eq_right (by omega),
            tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ m))]
        · rw [max_eq_left (by omega), max_eq_left (by omega), add_zero]
    refine tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _) ?_
    simpa only [← hsum, tsub_zero] using ENNReal.Tendsto.sub (a := f n) tendsto_const_nhds
      (h0.congr' (Filter.eventually_atTop.2 ⟨n, fun m hm => congrArg f (max_eq_right hm).symm⟩))
      (Or.inr ENNReal.zero_ne_top)
  calc ∑' n, f n = ∑' n, ∑' k, if n ≤ k then f k - f (k + 1) else 0 :=
        tsum_congr fun n => (htail n).symm
    _ = ∑' k, ∑' n, if n ≤ k then f k - f (k + 1) else 0 := tsum_comm
    _ = ∑' k : ℕ, ((k : ℝ≥0∞) + 1) * (f k - f (k + 1)) := tsum_congr fun k => by
        rw [tsum_eq_sum (s := Finset.Iic k) fun n hn => ite_eq_right (by simpa using hn),
          Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_Iic.mp hn)]
        simp [Nat.card_Iic]

end TailSum

/-- For a tree that halts almost surely, `expectedFlips` is the expectation
`∑ₖ (k + 1) P(T = k + 1)` of the stopping time, where
`P(T = k + 1) = P(T > k) - P(T > k + 1)`. -/
theorem expectedFlips_eq_tsum_mul (T : DDGTree α)
    (h : Tendsto (fun n => T.run n none) atTop (𝓝 0)) :
    T.expectedFlips = ∑' k : ℕ, ((k : ℝ≥0∞) + 1) * (T.run k none - T.run (k + 1) none) :=
  tsum_eq_tsum_mul_tsub T.antitone_run_none h

/-- A tree that fails to halt with positive probability reads infinitely many bits in
expectation. -/
theorem expectedFlips_eq_top (T : DDGTree α) (h : ⨅ n, T.run n none ≠ 0) :
    T.expectedFlips = ⊤ :=
  top_unique <| (ENNReal.tsum_const_eq_top_of_ne_zero h).symm.le.trans <|
    tsum_le_tsum fun n => iInf_le (fun n => T.run n none) n

/-! ## Realizing a depth profile -/

/-- Assign the first `d a₁` indices to `a₁`, the next `d a₂` to `a₂`, and so on. -/
private def pick (d : α → ℕ) : List α → ℕ → Option α
  | [], _ => none
  | a :: l, i => if i < d a then some a else pick d l (i - d a)

private theorem pick_lt {d : α → ℕ} {l : List α} {i : ℕ} {a : α} (h : pick d l i = some a) :
    i < (l.map d).sum := by
  induction l generalizing i with
  | nil => simp [pick] at h
  | cons b l ih =>
    simp only [pick, List.map_cons, List.sum_cons] at h ⊢
    split_ifs at h with hi
    · omega
    · exact Nat.add_comm (d b) _ ▸ (Nat.sub_lt_iff_lt_add (not_lt.mp hi)).mp (ih h)

private theorem sum_pick [DecidableEq α] (d : α → ℕ) {l : List α} (hl : l.Nodup) (a : α) {N : ℕ}
    (hN : (l.map d).sum ≤ N) :
    ∑ i ∈ Finset.range N, (if pick d l i = some a then 1 else 0) = if a ∈ l then d a else 0 := by
  induction l generalizing N with
  | nil => simp [pick]
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.nodup_cons] at hN hl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show d b ≤ N by omega)
    rw [Finset.sum_range_add,
      Finset.sum_congr (s₁ := Finset.range (d b)) rfl (g := fun _ => if b = a then 1 else 0)
        fun i hi => by simp [pick, Finset.mem_range.mp hi],
      Finset.sum_congr (s₁ := Finset.range k) rfl
        (g := fun i => if pick d l i = some a then 1 else 0) fun i _ => by simp [pick],
      ih hl.2 (by omega)]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_ite, mul_one, mul_zero,
      List.mem_cons]
    grind

/-- Number of labelled depth-`k` positions, i.e. those at or below a leaf. -/
private def total [Fintype α] (t : ℕ → α → ℕ) (k : ℕ) : ℕ := ∑ a, t k a

/-- Label of position `y` at depth `k`: `none` for an internal node. Depth `k` lists the positions
below earlier leaves (each duplicated from depth `k - 1`), then the new leaves, then the internal
nodes. -/
private noncomputable def label [Fintype α] (t : ℕ → α → ℕ) : ℕ → ℕ → Option α
  | 0, y => pick (t 0) Finset.univ.toList y
  | k + 1, y =>
    if y < 2 * total t k then label t k (y / 2)
    else pick (fun a => t (k + 1) a - 2 * t k a) Finset.univ.toList (y - 2 * total t k)

section Profile

variable [Fintype α] {t : ℕ → α → ℕ}

private theorem total_succ (hmono : ∀ k a, 2 * t k a ≤ t (k + 1) a) (k : ℕ) :
    total t (k + 1) = 2 * total t k + ∑ a, (t (k + 1) a - 2 * t k a) := by
  simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => (Nat.add_sub_of_le (hmono k a)).symm

private theorem label_lt (hmono : ∀ k a, 2 * t k a ≤ t (k + 1) a) {k y : ℕ} {a : α}
    (h : label t k y = some a) : y < total t k := by
  cases k with
  | zero => simpa [total, Finset.sum_map_toList] using pick_lt h
  | succ k =>
    simp only [label] at h
    rw [total_succ hmono]
    split_ifs at h with hy
    · omega
    · exact (Nat.sub_lt_iff_lt_add' (not_lt.mp hy)).mp
        (by simpa [Finset.sum_map_toList] using pick_lt h)

private theorem sum_label [DecidableEq α] (hmono : ∀ k a, 2 * t k a ≤ t (k + 1) a) (k : ℕ)
    (a : α) :
    ∑ y ∈ Finset.range (total t k), (if label t k y = some a then 1 else 0) = t k a := by
  induction k with
  | zero =>
    change ∑ y ∈ Finset.range (total t 0),
      (if pick (t 0) Finset.univ.toList y = some a then 1 else 0) = t 0 a
    simpa only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte] using
      sum_pick (t 0) (Finset.nodup_toList Finset.univ) a (N := total t 0) (by simp [total])
  | succ k ih =>
    rw [total_succ hmono, Finset.sum_range_add,
      Finset.sum_congr rfl (g := fun y => if label t k (y / 2) = some a then 1 else 0) fun y hy =>
        by simp [label, Finset.mem_range.mp hy],
      Finset.sum_range_mul_div (fun y => if label t k y = some a then 1 else 0),
      Nat.nsmul_eq_mul, ih,
      Finset.sum_congr rfl
        (g := fun y => if pick (fun a => t (k + 1) a - 2 * t k a) Finset.univ.toList y = some a
          then 1 else 0) fun y _ => by simp [label],
      sum_pick _ (Finset.nodup_toList _) a (by rw [Finset.sum_map_toList])]
    simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte]
    exact Nat.add_sub_of_le (hmono k a)

private theorem label_succ_of_eq_some (hmono : ∀ k a, 2 * t k a ≤ t (k + 1) a) {k x : ℕ} {a : α}
    (h : label t k x = some a) (b : Bool) : label t (k + 1) (2 * x + b.toNat) = some a := by
  have hx := label_lt hmono h
  rw [label, ite_eq_left (by cases b <;> simp <;> omega),
    show (2 * x + b.toNat) / 2 = x by
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega, h]

/-- Walk from position `x` at depth `k`, reading bits. -/
private noncomputable def walk (t : ℕ → α → ℕ) : ℕ → ℕ → List Bool → Option α
  | k, x, [] => label t k x
  | k, x, b :: w => (label t k x).or (walk t (k + 1) (2 * x + b.toNat) w)

private theorem walk_of_label_eq_some {k x : ℕ} {a : α} (h : label t k x = some a)
    (w : List Bool) : walk t k x w = some a := by
  cases w <;> simp [walk, h]

private theorem walk_append_singleton {k x : ℕ} {w : List Bool} {a : α}
    (h : walk t k x w = some a) (b : Bool) : walk t k x (w ++ [b]) = some a := by
  induction w generalizing k x with
  | nil => simp [walk, show label t k x = some a from h]
  | cons c w ih =>
    cases hl : label t k x with
    | some _ => simpa [walk, hl] using h
    | none => simp [walk, hl, ih (by simpa [walk, hl] using h)]

/-- The subtree at position `x` of depth `k`. -/
private noncomputable def node (t : ℕ → α → ℕ) (k x : ℕ) : DDGTree α where
  output := walk t k x
  output_append_singleton _ _ b h := walk_append_singleton h b

private theorem walk_cons (hmono : ∀ k a, 2 * t k a ≤ t (k + 1) a) (k x : ℕ) (b : Bool)
    (w : List Bool) : walk t k x (b :: w) = walk t (k + 1) (2 * x + b.toNat) w := by
  cases hl : label t k x with
  | some a =>
    rw [walk_of_label_eq_some hl, walk_of_label_eq_some (label_succ_of_eq_some hmono hl b)]
  | none => simp [walk, hl]

private theorem child_node (hmono : ∀ k a, 2 * t k a ≤ t (k + 1) a) (k x : ℕ) (b : Bool) :
    (node t k x).child b = node t (k + 1) (2 * x + b.toNat) :=
  DDGTree.ext (funext (walk_cons hmono k x b))

private theorem run_node [DecidableEq α] (hmono : ∀ k a, 2 * t k a ≤ t (k + 1) a) (n k x : ℕ)
    (a : α) :
    (node t k x).run n (some a) =
      (∑ i ∈ Finset.range (2 ^ n),
        (if label t (k + n) (x * 2 ^ n + i) = some a then 1 else 0) : ℕ) * 2⁻¹ ^ n := by
  induction n generalizing k x with
  | zero =>
    simp only [run_zero, node, walk, PMF.pure_apply, pow_zero, mul_one, Finset.range_one,
      Finset.sum_singleton, add_zero, eq_comm]
    split_ifs <;> simp
  | succ n ih =>
    rw [run_succ, PMF.uniformOfFintype_bool_bind_apply, child_node hmono, child_node hmono, ih, ih]
    simp only [Bool.toNat_true, Bool.toNat_false, add_zero,
      show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add, Nat.cast_add,
      show k + 1 + n = k + (n + 1) by ring,
      show ∀ i, (2 * x + 1) * 2 ^ n + i = x * (2 ^ n + 2 ^ n) + (2 ^ n + i) from fun _ => by ring,
      show ∀ i, 2 * x * 2 ^ n + i = x * (2 ^ n + 2 ^ n) + i from fun _ => by ring]
    ring

/-- A tree in which `t k a` of the `2 ^ k` depth-`k` positions lie at or below a leaf labelled `a`,
provided `t` is inherited (`2 * t k a ≤ t (k + 1) a`) and fits the Kraft-type budget
`∑ₐ t k a ≤ 2 ^ k` (see `run_ofCounts`). A leaf at depth `j ≤ k` accounts for `2 ^ (k - j)` of them,
so `t k a / 2 ^ k` is the probability of having output `a` within `k` flips. The depth-`k` positions
are ordered so that positions below leaves of depth `< k` come first, then the new leaves of depth
`k`, then the internal nodes. -/
noncomputable def ofCounts (t : ℕ → α → ℕ) : DDGTree α := node t 0 0

/-- If the counts are inherited along each level (`2 * t k a ≤ t (k + 1) a`: both children of a
position at or below an `a`-leaf are again such positions) and fit at every depth
(`∑ₐ t k a ≤ 2 ^ k`, a Kraft-type budget), then `ofCounts t` reaches a leaf labelled `a` within
`n` flips with probability exactly `t n a / 2 ^ n`. -/
theorem run_ofCounts (hmono : ∀ k a, 2 * t k a ≤ t (k + 1) a)
    (hkraft : ∀ k, ∑ a, t k a ≤ 2 ^ k) (n : ℕ) (a : α) :
    (ofCounts t).run n (some a) = t n a / 2 ^ n := by
  classical
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show total t n ≤ 2 ^ n from hkraft n)
  rw [ofCounts, run_node hmono, hr, Finset.sum_range_add]
  simp only [zero_add, zero_mul, sum_label hmono,
    Finset.sum_eq_zero fun i _ => ite_eq_right fun h =>
      (label_lt hmono h).not_ge (Nat.le_add_right _ _),
    add_zero, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow, mul_comm]

end Profile

end DDGTree

end Cslib.Probability
