/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Density
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Regular and permutation read-once branching programs and the BRRY weight potential

A layered read-once branching program `P : ReadOnceProgram L (Fin w) Bool` is *regular*
(`ReadOnceProgram.IsRegular`) if at every layer `t : Fin L`, every vertex `v : Fin w` has total
in-degree `2` across the `false`- and `true`-transitions (`[BRRY2014, §2]`). In particular, every
*permutation* read-once branching program (`ReadOnceProgram.IsPermutation`, where each bit induces
a bijection on `Fin w`, covering read-once `Equiv.Perm (Fin w)` group permutation programs as in
`[KNP2011]`) is regular (`ReadOnceProgram.IsPermutation.isRegular`,
`ReadOnceProgram.exists_isPermutation_of_readOnceMonoidProgram`).

## Main definitions

* `Cslib.BranchingPrograms.ReadOnceProgram.IsRegular`: total in-degree `2` at every layer/state.
* `Cslib.BranchingPrograms.ReadOnceProgram.IsPermutation`: bijective transition at every layer/bit.
* `Cslib.BranchingPrograms.ReadOnceProgram.ofPerm`: read-once program built from layered
  permutations `Fin L → Bool → Equiv.Perm (Fin w)`.
* `Cslib.BranchingPrograms.Regular.detRun`, `Cslib.BranchingPrograms.Regular.avgRun`: deterministic
  run on a slice and backward uniform expectation of a terminal payoff vector `q : Fin w → ℝ`.
* `Cslib.BranchingPrograms.Regular.valAt`: backward uniform acceptance probability from state `v`
  at layer `t`.
* `Cslib.BranchingPrograms.Regular.sliceWeight`, `Cslib.BranchingPrograms.Regular.totalWeight`:
  the BRRY edge-weight measure summing `|q_{t+1}(δ_t(v, false)) - q_{t+1}(δ_t(v, true))|`.

## Main results

* `Cslib.BranchingPrograms.ReadOnceProgram.IsPermutation.isRegular`: every permutation ROBP is
  regular.
* `Cslib.BranchingPrograms.ReadOnceProgram.exists_isPermutation_of_readOnceMonoidProgram`: every
  read-once `MonoidProgram` over `Equiv.Perm (Fin w)` compiles to a permutation (hence regular)
  `ReadOnceProgram` with the specified acceptance predicate and final state.
* `Cslib.BranchingPrograms.Regular.abs_detRun_sub_avgRun_le`: pointwise backward-telescoping
  deviation bound `|q (detRun δ t y v) - avgRun δ t m q v| ≤ sliceWeight δ t m q / 2` for every
  string `y : BitString m` and state `v : Fin w`.
* `Cslib.BranchingPrograms.Regular.sliceWeight_le_half_sq`,
  `Cslib.BranchingPrograms.Regular.totalWeight_le_two_mul_card`, and
  `Cslib.BranchingPrograms.Regular.totalWeight_le_half_sq`: the BRRY §3 pebble-game potential
  bounds `totalWeight P ≤ 2 * #A * (w - #A) ≤ w ^ 2 / 2` (completely independent of length `L`),
  proved via comonotone `{0, 1}` threshold-cut decomposition of the pairwise-variation potential
  `Ψ(q) = ∑ i, ∑ j, |q i - q j|`.

## References

* [M. Braverman, A. Rao, R. Raz, A. Yehudayoff, *Pseudorandom Generators for Regular Branching
  Programs*, §2–§3][BRRY2014]
* [M. Koucký, P. Nimbhorkar, P. Pudlák, *Pseudorandom Generators for Group Products*][KNP2011]
-/

public section

namespace Cslib.BranchingPrograms

open Cslib.BitString Finset
open scoped BigOperators

/-! ### Section 1: Regularity and permutation branching programs -/

/-- A layered read-once branching program `P : ReadOnceProgram L (Fin w) Bool` is *regular* if at
every layer `t : Fin L`, every vertex `v : Fin w` has total in-degree `2` across the `false`- and
`true`-transitions [BRRY2014, §2]. -/
@[expose] def ReadOnceProgram.IsRegular {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool) : Prop :=
  ∀ (t : Fin L) (v : Fin w),
    #{u : Fin w | P.step t u false = v} + #{u : Fin w | P.step t u true = v} = 2

/-- A layered read-once branching program `P : ReadOnceProgram L (Fin w) Bool` is a *permutation
branching program* if at every layer `t : Fin L` and every input bit `b : Bool`, the transition map
`u ↦ P.step t u b` is a bijection on `Fin w` [KNP2011]. -/
@[expose] def ReadOnceProgram.IsPermutation {L w : ℕ}
    (P : ReadOnceProgram L (Fin w) Bool) : Prop :=
  ∀ (t : Fin L) (b : Bool), Function.Bijective (fun u : Fin w => P.step t u b)

private lemma card_filter_eq_one_of_bijective {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → α} (hf : Function.Bijective f) (v : α) :
    #{u : α | f u = v} = 1 := by
  obtain ⟨u₀, rfl⟩ := hf.2 v
  exact Finset.card_eq_one.2 ⟨u₀, by ext u; simp [hf.1.eq_iff]⟩

/-- Every permutation read-once branching program is regular (`1 + 1 = 2` incoming edges per
vertex at every layer) [KNP2011], [BRRY2014]. -/
theorem ReadOnceProgram.IsPermutation.isRegular {L w : ℕ} {P : ReadOnceProgram L (Fin w) Bool}
    (hperm : P.IsPermutation) : P.IsRegular := fun t v => by
  rw [card_filter_eq_one_of_bijective (hperm t false) v,
    card_filter_eq_one_of_bijective (hperm t true) v]

/-- Construct a permutation read-once branching program from layered permutations
`perm : Fin L → Bool → Equiv.Perm (Fin w)`. -/
@[expose] def ReadOnceProgram.ofPerm {L w : ℕ} (start : Fin w)
    (perm : Fin L → Bool → Equiv.Perm (Fin w)) (accept : Fin w → Bool) :
    ReadOnceProgram L (Fin w) Bool where
  start := start
  step t s b := perm t b s
  accept := accept

/-- `ReadOnceProgram.ofPerm` is always a permutation branching program. -/
theorem ReadOnceProgram.isPermutation_ofPerm {L w : ℕ} (start : Fin w)
    (perm : Fin L → Bool → Equiv.Perm (Fin w)) (accept : Fin w → Bool) :
    (ReadOnceProgram.ofPerm start perm accept).IsPermutation :=
  fun t b => (perm t b).bijective

private theorem prod_perm_ofFn_rev_apply {w : ℕ} :
    ∀ {m : ℕ} (g : Fin m → Equiv.Perm (Fin w)) (s : Fin w),
      (List.ofFn fun i : Fin m => g i.rev).prod s = Fin.foldl m (fun s i => g i s) s
  | 0, _, _ => rfl
  | m + 1, g, s => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      Equiv.Perm.mul_apply, Fin.foldl_succ]
    simp only [Fin.rev_castSucc, Fin.rev_last]
    exact prod_perm_ofFn_rev_apply (fun i => g i.succ) (g 0 s)

/-- **Permutation `MonoidProgram` bridge**: every read-once `MonoidProgram` over
`Equiv.Perm (Fin w)` whose `i`-th instruction from the end queries position `i` (covering read-once
`S_5` permutation programs, the read-once specialization of width-5 permutation programs) yields a
permutation `ReadOnceProgram` (hence regular by `ReadOnceProgram.IsPermutation.isRegular`) with
acceptance predicate `accept` computing the same final state (and hence `P.eval x = accept
(M.eval x start)`) [KNP2011]. -/
theorem ReadOnceProgram.exists_isPermutation_of_readOnceMonoidProgram {L w : ℕ}
    (M : MonoidProgram (Fin L) Bool (Equiv.Perm (Fin w))) (hlen : M.toList.length = L)
    (hvar : ∀ i : Fin L, (M.toList[i.rev.val]'(by omega)).var = i)
    (start : Fin w) (accept : Fin w → Bool) :
    ∃ P : ReadOnceProgram L (Fin w) Bool,
      P.IsPermutation ∧ P.accept = accept ∧
        ∀ x : BitString L, P.finalState x = M.eval x start := by
  let perm : Fin L → Bool → Equiv.Perm (Fin w) := fun i b =>
    (M.toList[i.rev.val]'(by omega)).select b
  refine ⟨ReadOnceProgram.ofPerm start perm accept,
    ReadOnceProgram.isPermutation_ofPerm start perm accept, rfl, fun x => ?_⟩
  rw [MonoidProgram.eval_eq_prod]
  have hmap : M.toList.map (·.eval x) = List.ofFn fun i : Fin L => perm i.rev (x i.rev) :=
    List.ext_getElem (by simp [hlen]) fun j _ hj₂ => by
      have hjL : j < L := by simpa using hj₂
      have hrev : ((⟨j, hjL⟩ : Fin L).rev.rev).val = j := congrArg Fin.val (Fin.rev_rev ⟨j, hjL⟩)
      simp only [List.getElem_map, List.getElem_ofFn, Instruction.eval, perm, hrev,
        show (M.toList[j]'(by omega)).var = (⟨j, hjL⟩ : Fin L).rev by
          simpa only [hrev] using hvar (⟨j, hjL⟩ : Fin L).rev]
  exact hmap ▸ (prod_perm_ofFn_rev_apply (fun i => perm i (x i)) start).symm

/-! ### Section 2: Slice runs, backward expectations, and pointwise telescoping -/

namespace Regular

/-- Deterministic execution of a time-dependent transition function `δ` on a bit string `y` of
length `m`, starting from state `v` at layer `t`. -/
@[expose] def detRun {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) :
    ℕ → {m : ℕ} → BitString m → Fin w → Fin w
  | _, 0, _, v => v
  | t, _ + 1, y, v => detRun δ (t + 1) (Fin.tail y) (δ t v (y 0))

@[simp] theorem detRun_zero {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) (t : ℕ)
    (y : BitString 0) (v : Fin w) : detRun δ t y v = v :=
  rfl

theorem detRun_eq_foldlIdx {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) :
    ∀ (m t : ℕ) (y : BitString m) (v : Fin w),
      detRun δ t y v = (List.ofFn y).foldlIdx δ v t
  | 0, _, _, _ => rfl
  | m + 1, t, y, v => by
    rw [detRun, List.ofFn_succ, List.foldlIdx_cons, detRun_eq_foldlIdx δ m (t + 1)]
    rfl

/-- Splitting `detRun` across a concatenated bit string `Fin.append y₁ y₂`. -/
theorem detRun_append {w a b : ℕ} (δ : ℕ → Fin w → Bool → Fin w) (t : ℕ)
    (y₁ : BitString a) (y₂ : BitString b) (v : Fin w) :
    detRun δ t (Fin.append y₁ y₂) v = detRun δ (t + a) y₂ (detRun δ t y₁ v) := by
  rw [detRun_eq_foldlIdx, List.ofFn_fin_append, List.foldlIdx_append, List.length_ofFn,
    ← detRun_eq_foldlIdx, ← detRun_eq_foldlIdx]

/-- Running `P.stepAt` from layer `0` and `P.start` produces `P.finalState x`. -/
theorem detRun_stepAt_eq_finalState {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (x : BitString L) :
    detRun P.stepAt 0 x P.start = P.finalState x := by
  rw [detRun_eq_foldlIdx, P.finalState_eq]

/-- Backward uniform expectation of a terminal payoff vector `q : Fin w → ℝ` over `m` uniform
random bits starting from layer `t` and state `v`. -/
@[expose] noncomputable def avgRun {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) :
    ℕ → ℕ → (Fin w → ℝ) → Fin w → ℝ
  | _, 0, q, v => q v
  | t, m + 1, q, v =>
    (avgRun δ (t + 1) m q (δ t v false) + avgRun δ (t + 1) m q (δ t v true)) / 2

@[simp] theorem avgRun_zero {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) (t : ℕ)
    (q : Fin w → ℝ) (v : Fin w) : avgRun δ t 0 q v = q v :=
  rfl

/-- Semigroup property of backward uniform expectations across adjacent slices. -/
theorem avgRun_add {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) :
    ∀ (a b t : ℕ) (q : Fin w → ℝ) (v : Fin w),
      avgRun δ t (a + b) q v = avgRun δ t a (avgRun δ (t + a) b q) v
  | 0, b, t, q, v => by simp [avgRun]
  | a + 1, b, t, q, v => by
    rw [show a + 1 + b = (a + b) + 1 by omega, avgRun, avgRun,
      avgRun_add δ a b (t + 1) q (δ t v false), avgRun_add δ a b (t + 1) q (δ t v true),
      show t + 1 + a = t + (a + 1) by omega]

/-- `avgRun δ t m q v` is the exact uniform expectation of `q (detRun δ t y v)` over
`y : BitString m`. -/
theorem expect_detRun_eq_avgRun {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) :
    ∀ (m t : ℕ) (q : Fin w → ℝ) (v : Fin w),
      𝔼 y : BitString m, q (detRun δ t y v) = avgRun δ t m q v
  | 0, _, q, v => Fintype.expect_const (q v)
  | m + 1, t, q, v => by
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
    rw [← Fintype.expect_equiv e (fun p => q (detRun δ t (e p) v)) _ (fun _ => rfl),
      Fintype.expect_prod_type]
    simp_rw [show ∀ (b : Bool) (y : BitString m),
        detRun δ t (e (b, y)) v = detRun δ (t + 1) y (δ t v b) from fun b y => by
      simp only [detRun, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons],
      expect_detRun_eq_avgRun δ m (t + 1)]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_bool, Fintype.sum_bool, add_comm]
    rfl

/-- Backward uniform acceptance probability from state `v` at layer `t` of `P`. -/
@[expose] noncomputable def valAt {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (t : ℕ) (v : Fin w) : ℝ :=
  avgRun P.stepAt t (L - t) (fun s => if P.accept s then 1 else 0) v

/-- At layer `0` and `P.start`, `valAt P 0 P.start` equals the uniform acceptance density of `P`. -/
theorem valAt_zero_start {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool) :
    valAt P 0 P.start = dens {x : BitString L | P.eval x = true} := by
  rw [valAt, Nat.sub_zero, ← expect_detRun_eq_avgRun]
  simp_rw [detRun_stepAt_eq_finalState]
  exact Fintype.expect_boole (fun x : BitString L => P.eval x = true)

/-- The BRRY edge weight of slice `[t, t + m)` with respect to terminal payoff vector `q`
[BRRY2014, §3]. -/
@[expose] noncomputable def sliceWeight {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) (t m : ℕ)
    (q : Fin w → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ v : Fin w,
    |avgRun δ (t + i.val + 1) (m - 1 - i.val) q (δ (t + i.val) v false) -
     avgRun δ (t + i.val + 1) (m - 1 - i.val) q (δ (t + i.val) v true)|

/-- Total BRRY edge weight of a read-once branching program `P` [BRRY2014, §3]. -/
@[expose] noncomputable def totalWeight {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool) : ℝ :=
  sliceWeight P.stepAt 0 L (fun s => if P.accept s then 1 else 0)

/-- `totalWeight P` equals the sum over layers `t : Fin L` and states `v : Fin w` of
`|valAt P (t + 1) (P.step t v false) - valAt P (t + 1) (P.step t v true)|`. -/
theorem totalWeight_eq {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool) :
    totalWeight P = ∑ t : Fin L, ∑ v : Fin w,
      |valAt P (t.val + 1) (P.step t v false) - valAt P (t.val + 1) (P.step t v true)| := by
  unfold totalWeight sliceWeight valAt
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => ?_
  have h2 : L - 1 - t.val = L - (t.val + 1) := by omega
  simp only [Nat.zero_add, h2, ReadOnceProgram.stepAt, t.isLt, ↓reduceDIte]

theorem sliceWeight_nonneg {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) (t m : ℕ) (q : Fin w → ℝ) :
    0 ≤ sliceWeight δ t m q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp] theorem sliceWeight_zero {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) (t : ℕ) (q : Fin w → ℝ) :
    sliceWeight δ t 0 q = 0 := by
  simp [sliceWeight]

/-- Additivity of `sliceWeight` across adjacent slices `[t, t + a)` and `[t + a, t + a + b)`. -/
theorem sliceWeight_add {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) (t a b : ℕ) (q : Fin w → ℝ) :
    sliceWeight δ t (a + b) q =
      sliceWeight δ t a (avgRun δ (t + a) b q) + sliceWeight δ (t + a) b q := by
  unfold sliceWeight
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [Fin.val_castAdd, show a + b - 1 - i.val = (a - 1 - i.val) + b by omega]
    rw [avgRun_add, avgRun_add, show t + i.val + 1 + (a - 1 - i.val) = t + a by omega]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [Fin.val_natAdd, show t + (a + j.val) = t + a + j.val by omega,
      show a + b - 1 - (a + j.val) = b - 1 - j.val by omega]

/-- **Pointwise backward-telescoping deviation bound**: for EVERY bit string `y : BitString m` and
EVERY start state `v : Fin w`, the realized terminal value `q (detRun δ t y v)` differs from its
uniform expectation `avgRun δ t m q v` by at most `sliceWeight δ t m q / 2`. This holds without
any assumption on the distribution generating `y`. -/
theorem abs_detRun_sub_avgRun_le {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) :
    ∀ (m t : ℕ) (y : BitString m) (q : Fin w → ℝ) (v : Fin w),
      |q (detRun δ t y v) - avgRun δ t m q v| ≤ sliceWeight δ t m q / 2
  | 0, _, _, _, _ => by simp
  | m + 1, t, y, q, v => by
    set q' := avgRun δ (t + 1) m q
    have hstep : sliceWeight δ t (m + 1) q =
        (∑ u : Fin w, |q' (δ t u false) - q' (δ t u true)|) + sliceWeight δ (t + 1) m q := by
      rw [Nat.add_comm m 1, sliceWeight_add]
      simp only [sliceWeight, Fin.sum_univ_one, Fin.val_zero, add_zero, Nat.sub_self,
        avgRun_zero, q']
    have hih := abs_detRun_sub_avgRun_le δ m (t + 1) (Fin.tail y) q (δ t v (y 0))
    have hlayer :
        |q' (δ t v (y 0)) - (q' (δ t v false) + q' (δ t v true)) / 2| =
          |q' (δ t v false) - q' (δ t v true)| / 2 := by
      have hsub : q' (δ t v (y 0)) - (q' (δ t v false) + q' (δ t v true)) / 2 =
          (if y 0 then -(q' (δ t v false) - q' (δ t v true))
           else q' (δ t v false) - q' (δ t v true)) / 2 := by
        cases y 0 <;> simp <;> ring
      rw [hsub, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      cases y 0 <;> simp [abs_sub_comm]
    have hsingle : |q' (δ t v false) - q' (δ t v true)| ≤
        ∑ u : Fin w, |q' (δ t u false) - q' (δ t u true)| :=
      Finset.single_le_sum (f := fun u : Fin w => |q' (δ t u false) - q' (δ t u true)|)
        (fun _ _ => abs_nonneg _) (mem_univ v)
    have htri : |q (detRun δ t y v) - avgRun δ t (m + 1) q v| ≤
        |q (detRun δ (t + 1) (Fin.tail y) (δ t v (y 0))) - q' (δ t v (y 0))| +
        |q' (δ t v (y 0)) - (q' (δ t v false) + q' (δ t v true)) / 2| := by
      simpa only [detRun, avgRun, q'] using abs_sub_le _ (q' (δ t v (y 0))) _
    rw [hstep, hlayer] at *
    linarith

/-! ### Section 3: BRRY pebble-game potential and comonotone cut decomposition -/

/-- Pairwise total-variation potential `Ψ(q) = ∑ i, ∑ j, |q i - q j|` on `Fin w → ℝ`. -/
private def potential {w : ℕ} (q : Fin w → ℝ) : ℝ :=
  ∑ i : Fin w, ∑ j : Fin w, |q i - q j|

private lemma potential_nonneg {w : ℕ} (q : Fin w → ℝ) : 0 ≤ potential q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Any `[0, 1]`-valued vector `q : Fin w → ℝ` has `Ψ(q) ≤ w² / 2`. -/
private lemma potential_le_half_sq {w : ℕ} {q : Fin w → ℝ}
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    potential q ≤ (w : ℝ) ^ 2 / 2 := by
  have hpair (i j : Fin w) : |q i - q j| ≤ q i + q j - 2 * q i * q j := by
    have hi0 := hq0 i; have hi1 := hq1 i; have hj0 := hq0 j; have hj1 := hq1 j
    rw [abs_le]
    constructor <;> nlinarith
  have hsum : potential q ≤ ∑ i : Fin w, ∑ j : Fin w, (q i + q j - 2 * q i * q j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  set S : ℝ := ∑ i : Fin w, q i
  have hcalc : ∑ i : Fin w, ∑ j : Fin w, (q i + q j - 2 * q i * q j) =
      2 * (w : ℝ) * S - 2 * S ^ 2 := by
    sum_ring [S, Fintype.card_fin]
  rw [hcalc] at hsum
  nlinarith [sq_nonneg (S - (w : ℝ) / 2)]

/-- Pairwise total-variation potential of a binary indicator `χ_S` is `2 * #S * (w - #S)`. -/
private lemma potential_indicator_eq {w : ℕ} (S : Finset (Fin w)) :
    potential (fun v : Fin w => if v ∈ S then (1 : ℝ) else 0) =
      2 * (#S : ℝ) * ((w : ℝ) - #S) := by
  let χ : Fin w → ℝ := fun v => if v ∈ S then 1 else 0
  have hcardC : (#Sᶜ : ℝ) = (w : ℝ) - #S := by
    have : #S + #Sᶜ = w := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    cast_linarith
  have hrow (i : Fin w) :
      ∑ j : Fin w, |χ i - χ j| = if i ∈ S then (#Sᶜ : ℝ) else (#S : ℝ) := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, Finset.sum_congr rfl fun j _ =>
        show |χ i - χ j| = if j ∈ Sᶜ then 1 else 0 by
          by_cases hj : j ∈ S <;> simp [χ, hi, hj],
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [ite_eq_right hi, Finset.sum_congr rfl fun j _ =>
        show |χ i - χ j| = if j ∈ S then 1 else 0 by
          by_cases hj : j ∈ S <;> simp [χ, hi, hj],
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  change ∑ i : Fin w, ∑ j : Fin w, |χ i - χ j| = _
  simp_rw [hrow]
  rw [← Finset.sum_add_sum_compl S,
    Finset.sum_congr rfl fun _ hi => ite_eq_left hi,
    Finset.sum_congr rfl fun _ hi => ite_eq_right (mem_compl.1 hi),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcardC]
  ring

/-- Single-layer regular potential drop on a binary indicator `χ(v) = 1_{v ∈ S}`:
`Ψ(A χ) + W(χ) ≤ Ψ(χ)` (with exact drop `b² / 2 ≥ b` where `b` is the even number of split
vertices). -/
private lemma potential_step_add_weight_le_of_indicator {w : ℕ}
    {f₀ f₁ : Fin w → Fin w}
    (hreg : ∀ y : Fin w, #{v : Fin w | f₀ v = y} + #{v : Fin w | f₁ v = y} = 2)
    (S : Finset (Fin w)) :
    let χ : Fin w → ℝ := fun v => if v ∈ S then 1 else 0
    potential (fun v => (χ (f₀ v) + χ (f₁ v)) / 2) + ∑ v : Fin w, |χ (f₀ v) - χ (f₁ v)| ≤
      potential χ := by
  intro χ
  let S₀ := univ.filter fun v : Fin w => f₀ v ∈ S
  let S₁ := univ.filter fun v : Fin w => f₁ v ∈ S
  let A := S₀ ∩ S₁
  let B := (S₀ ∪ S₁) \ A
  let C := (S₀ ∪ S₁)ᶜ
  have hdisjAB : Disjoint A B := disjoint_sdiff
  have hAB : A ∪ B = S₀ ∪ S₁ := union_sdiff_of_subset inter_subset_union
  have hdisjAB_C : Disjoint (A ∪ B) C := hAB ▸ disjoint_compl_right
  have hunion : A ∪ B ∪ C = univ := hAB ▸ union_compl (S₀ ∪ S₁)
  have hsplit3 {M : Type} [AddCommMonoid M] (f : Fin w → M) :
      ∑ i : Fin w, f i = ∑ i ∈ A, f i + ∑ i ∈ B, f i + ∑ i ∈ C, f i := by
    rw [← hunion, Finset.sum_union hdisjAB_C, Finset.sum_union hdisjAB]
  have hcard_sum : #A + #B + #C = w := by
    rw [← Finset.card_union_of_disjoint hdisjAB, ← Finset.card_union_of_disjoint hdisjAB_C,
      hunion, Finset.card_univ, Fintype.card_fin]
  have hdeg_count : 2 * #A + #B = 2 * #S := by
    have hS01 : #S₀ + #S₁ = 2 * #S := by
      rw [← Finset.sum_card_fiberwise_eq_card_filter univ S f₀,
        ← Finset.sum_card_fiberwise_eq_card_filter univ S f₁, ← Finset.sum_add_distrib]
      simp [hreg, mul_comm]
    calc 2 * #A + #B = (#A + #B) + #A := by ring
      _ = #(S₀ ∪ S₁) + #(S₀ ∩ S₁) := by rw [← Finset.card_union_of_disjoint hdisjAB, hAB]
      _ = 2 * #S := (Finset.card_union_add_card_inter S₀ S₁).trans hS01
  have hb_sq : (#B : ℝ) ≤ (#B : ℝ) ^ 2 / 2 := by
    rcases (by omega : #B = 0 ∨ 2 ≤ #B) with hb0 | hb2
    · simp [hb0]
    · cast_nlinarith
  have hwt : ∑ v : Fin w, |χ (f₀ v) - χ (f₁ v)| = (#B : ℝ) := by
    rw [Finset.sum_congr rfl fun v _ => show |χ (f₀ v) - χ (f₁ v)| = if v ∈ B then 1 else 0 by
      simp only [χ, B, A, S₀, S₁, mem_sdiff, mem_union, mem_inter, mem_filter, mem_univ, true_and]
      by_cases h0 : f₀ v ∈ S <;> by_cases h1 : f₁ v ∈ S <;> simp [h0, h1]]
    simp
  set g : Fin w → ℝ := fun v => (χ (f₀ v) + χ (f₁ v)) / 2
  have hgA (v : Fin w) (hv : v ∈ A) : g v = 1 := by
    simp only [A, S₀, S₁, mem_inter, mem_filter, mem_univ, true_and] at hv
    simp [g, χ, hv.1, hv.2]
  have hgB (v : Fin w) (hv : v ∈ B) : g v = 1 / 2 := by
    simp only [B, A, S₀, S₁, mem_sdiff, mem_union, mem_inter, mem_filter, mem_univ, true_and] at hv
    by_cases h0 : f₀ v ∈ S <;> by_cases h1 : f₁ v ∈ S <;> simp_all [g, χ]
  have hgC (v : Fin w) (hv : v ∈ C) : g v = 0 := by
    simp only [C, S₀, S₁, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hv
    simp [g, χ, hv.1, hv.2]
  have hpot_g : potential g =
      2 * (#A : ℝ) * (#C : ℝ) + (#A : ℝ) * (#B : ℝ) + (#B : ℝ) * (#C : ℝ) := by
    have hblock (T : Finset (Fin w)) (c₁ c₂ : ℝ) (i : Fin w) (hi : g i = c₁)
        (hT : ∀ j ∈ T, g j = c₂) : ∑ j ∈ T, |g i - g j| = (#T : ℝ) * |c₁ - c₂| := by
      rw [Finset.sum_congr rfl fun j hj => by rw [hi, hT j hj], Finset.sum_const, nsmul_eq_mul]
    have hrow (S₁ : Finset (Fin w)) (c : ℝ) (hS₁ : ∀ i ∈ S₁, g i = c) :
        ∑ i ∈ S₁, ∑ j : Fin w, |g i - g j| =
          (#S₁ : ℝ) * ((#A : ℝ) * |c - 1| + (#B : ℝ) * |c - 1 / 2| + (#C : ℝ) * |c - 0|) := by
      rw [Finset.sum_congr rfl fun i hi => by
        rw [hsplit3, hblock A c 1 i (hS₁ i hi) hgA, hblock B c (1 / 2) i (hS₁ i hi) hgB,
          hblock C c 0 i (hS₁ i hi) hgC], Finset.sum_const, nsmul_eq_mul]
    unfold potential
    rw [hsplit3, hrow A 1 hgA, hrow B (1 / 2) hgB, hrow C 0 hgC]
    norm_num
    ring
  rw [show potential (fun v => (χ (f₀ v) + χ (f₁ v)) / 2) = potential g from rfl, hpot_g, hwt,
    potential_indicator_eq S]
  cast_nlinarith

/-- Telescoping identity on `Fin (w' + 1)` for a sorted sequence `y`. -/
private lemma sorted_eq_add_sum_cuts {w' : ℕ} (y : Fin (w' + 1) → ℝ) (k : Fin (w' + 1)) :
    y k = y 0 + ∑ r : Fin w', (y r.succ - y r.castSucc) * (if r.val < k.val then 1 else 0) := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    have hsplit :
        ∑ r : Fin w', (y r.succ - y r.castSucc) * (if r.val < k.succ.val then (1 : ℝ) else 0) =
        (∑ r : Fin w', (y r.succ - y r.castSucc) * (if r.val < k.val then 1 else 0)) +
          (y k.succ - y k.castSucc) := by
      have hsingle : y k.succ - y k.castSucc =
          ∑ r : Fin w', if r = k then y r.succ - y r.castSucc else 0 := by
        rw [Finset.sum_ite_eq' univ k, ite_eq_left (mem_univ k)]
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r = k
      · subst hr
        simp
      · have : r.val ≠ k.val := fun h => hr (Fin.ext h)
        have hiff : r.val < k.val + 1 ↔ r.val < k.val := by omega
        simp [hr, hiff]
    simp only [Fin.val_castSucc] at ih
    rw [hsplit]
    linarith

/-- Single-layer regular potential drop for ANY real vector `q : Fin w → ℝ` via comonotone
`{0, 1}` threshold-cut decomposition [BRRY2014, §3]. -/
private lemma potential_step_add_weight_le {w : ℕ} {f₀ f₁ : Fin w → Fin w}
    (hreg : ∀ y : Fin w, #{v : Fin w | f₀ v = y} + #{v : Fin w | f₁ v = y} = 2)
    (q : Fin w → ℝ) :
    potential (fun v => (q (f₀ v) + q (f₁ v)) / 2) + ∑ v : Fin w, |q (f₀ v) - q (f₁ v)| ≤
      potential q := by
  cases w with
  | zero => simp [potential]
  | succ w' =>
    let σ : Equiv.Perm (Fin (w' + 1)) := Tuple.sort q
    have hmono : Monotone (q ∘ σ) := Tuple.monotone_sort q
    let y : Fin (w' + 1) → ℝ := q ∘ σ
    let Δ : Fin w' → ℝ := fun r => y r.succ - y r.castSucc
    have hΔ_nonneg (r : Fin w') : 0 ≤ Δ r :=
      sub_nonneg.2 (hmono (Fin.mk_le_mk.2 (Nat.le_succ r.val)))
    let S : Fin w' → Finset (Fin (w' + 1)) := fun r =>
      univ.filter fun v => r.val < (σ.symm v).val
    let χ : Fin w' → Fin (w' + 1) → ℝ := fun r v => if v ∈ S r then 1 else 0
    have hq_decomp (v : Fin (w' + 1)) :
        q v = y 0 + ∑ r : Fin w', Δ r * χ r v := by
      have h := sorted_eq_add_sum_cuts y (σ.symm v)
      rw [show y (σ.symm v) = q v from congrArg q (σ.apply_symm_apply v)] at h
      simpa only [Δ, χ, S, mem_filter, mem_univ, true_and] using h
    have hpair_ge {i j : Fin (w' + 1)} (hji : (σ.symm j).val ≤ (σ.symm i).val) :
        |q i - q j| = ∑ r : Fin w', Δ r * |χ r i - χ r j| := by
      have hsub : q i - q j = ∑ r : Fin w', Δ r * (χ r i - χ r j) := by sum_ring [hq_decomp]
      have hge (r : Fin w') : 0 ≤ χ r i - χ r j := by
        simp only [χ, S, mem_filter, mem_univ, true_and]
        split_ifs <;> first | (norm_num; done) | (exfalso; omega)
      have hnonneg : 0 ≤ q i - q j :=
        hsub ▸ Finset.sum_nonneg fun r _ => mul_nonneg (hΔ_nonneg r) (hge r)
      rw [abs_of_nonneg hnonneg, hsub]
      exact Finset.sum_congr rfl fun r _ => by rw [abs_of_nonneg (hge r)]
    have hpair_eq (i j : Fin (w' + 1)) :
        |q i - q j| = ∑ r : Fin w', Δ r * |χ r i - χ r j| := by
      rcases le_total (σ.symm j).val (σ.symm i).val with h | h
      · exact hpair_ge h
      · rw [abs_sub_comm, hpair_ge h]
        exact Finset.sum_congr rfl fun r _ => by rw [abs_sub_comm]
    have hpot_step_le :
        potential (fun v => (q (f₀ v) + q (f₁ v)) / 2) ≤
          ∑ r : Fin w', Δ r * potential (fun v => (χ r (f₀ v) + χ r (f₁ v)) / 2) :=
      calc potential (fun v => (q (f₀ v) + q (f₁ v)) / 2)
          ≤ ∑ i : Fin (w' + 1), ∑ j : Fin (w' + 1), ∑ r : Fin w',
              Δ r * |(χ r (f₀ i) + χ r (f₁ i)) / 2 - (χ r (f₀ j) + χ r (f₁ j)) / 2| :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [show (q (f₀ i) + q (f₁ i)) / 2 - (q (f₀ j) + q (f₁ j)) / 2 =
                ∑ r : Fin w', Δ r * ((χ r (f₀ i) + χ r (f₁ i)) / 2 - (χ r (f₀ j) + χ r (f₁ j)) / 2)
                by sum_ring [hq_decomp]]
              exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => by
                rw [abs_mul, abs_of_nonneg (hΔ_nonneg r)])
        _ = ∑ r : Fin w', Δ r * potential (fun v => (χ r (f₀ v) + χ r (f₁ v)) / 2) := by
            sum_ring [potential]
    calc potential (fun v => (q (f₀ v) + q (f₁ v)) / 2) + ∑ v : Fin (w' + 1), |q (f₀ v) - q (f₁ v)|
        ≤ (∑ r : Fin w', Δ r * potential (fun v => (χ r (f₀ v) + χ r (f₁ v)) / 2)) +
            (∑ r : Fin w', Δ r * ∑ v : Fin (w' + 1), |χ r (f₀ v) - χ r (f₁ v)|) :=
          add_le_add hpot_step_le (le_of_eq (by sum_ring [hpair_eq]))
      _ = ∑ r : Fin w', Δ r * (potential (fun v => (χ r (f₀ v) + χ r (f₁ v)) / 2) +
            ∑ v : Fin (w' + 1), |χ r (f₀ v) - χ r (f₁ v)|) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => (mul_add ..).symm
      _ ≤ ∑ r : Fin w', Δ r * potential (χ r) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (potential_step_add_weight_le_of_indicator hreg (S r))
              (hΔ_nonneg r)
      _ = potential q := by sum_ring [potential, hpair_eq]

private lemma potential_avgRun_add_sliceWeight_le {w : ℕ} (δ : ℕ → Fin w → Bool → Fin w) :
    ∀ (m t : ℕ) (q : Fin w → ℝ),
      (∀ i < m, ∀ y : Fin w,
        #{v : Fin w | δ (t + i) v false = y} + #{v : Fin w | δ (t + i) v true = y} = 2) →
      potential (avgRun δ t m q) + sliceWeight δ t m q ≤ potential q
  | 0, _, _, _ => by simp [avgRun]
  | m + 1, t, q, hreg => by
    have hih := potential_avgRun_add_sliceWeight_le δ m (t + 1) q fun i hi y => by
      simpa only [show t + 1 + i = t + (i + 1) by omega] using hreg (i + 1) (by omega) y
    have hlayer := potential_step_add_weight_le
      (fun y => by simpa only [add_zero] using hreg 0 (Nat.zero_lt_succ m) y)
      (avgRun δ (t + 1) m q)
    have hsplit : sliceWeight δ t (m + 1) q =
        (∑ v : Fin w, |avgRun δ (t + 1) m q (δ t v false) - avgRun δ (t + 1) m q (δ t v true)|) +
          sliceWeight δ (t + 1) m q := by
      rw [Nat.add_comm m 1, sliceWeight_add]
      simp only [sliceWeight, Fin.sum_univ_one, Fin.val_zero, add_zero, Nat.sub_self, avgRun_zero]
    rw [hsplit]
    change potential (fun v => (avgRun δ (t + 1) m q (δ t v false) +
      avgRun δ (t + 1) m q (δ t v true)) / 2) + _ ≤ _
    linarith

/-- **BRRY §3 Slice Weight Bound**: for any regular slice `[t, t + m)` and any `[0, 1]`-valued
terminal payoff vector `q : Fin w → ℝ`, `sliceWeight δ t m q ≤ w ^ 2 / 2` — completely independent
of the slice length `m` [BRRY2014, §3]. -/
theorem sliceWeight_le_half_sq {w : ℕ} {δ : ℕ → Fin w → Bool → Fin w} {t m : ℕ} {q : Fin w → ℝ}
    (hreg : ∀ i < m, ∀ y : Fin w,
      #{v : Fin w | δ (t + i) v false = y} + #{v : Fin w | δ (t + i) v true = y} = 2)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    sliceWeight δ t m q ≤ (w : ℝ) ^ 2 / 2 := by
  linarith [potential_avgRun_add_sliceWeight_le δ m t q hreg,
    potential_nonneg (avgRun δ t m q), potential_le_half_sq hq0 hq1]

/-- **Sharp BRRY §3 Pebble-Game Weight Potential Theorem** [BRRY2014, §3]: for every regular
read-once branching program `P : ReadOnceProgram L (Fin w) Bool` of arbitrary length `L` with
accepting set `A = {v | P.accept v = true}`, `totalWeight P ≤ 2 * #A * (w - #A)`. -/
theorem totalWeight_le_two_mul_card {L w : ℕ} {P : ReadOnceProgram L (Fin w) Bool}
    (hreg : P.IsRegular) :
    let A := univ.filter fun v : Fin w => P.accept v = true
    totalWeight P ≤ 2 * (#A : ℝ) * ((w : ℝ) - #A) := by
  intro A
  have h1 := potential_avgRun_add_sliceWeight_le P.stepAt L 0
    (fun s => if s ∈ A then (1 : ℝ) else 0) fun i hi y => by
      simp only [Nat.zero_add, ReadOnceProgram.stepAt, hi, ↓reduceDIte]
      exact hreg ⟨i, hi⟩ y
  have h2 := potential_nonneg (avgRun P.stepAt 0 L (fun s => if s ∈ A then (1 : ℝ) else 0))
  have hq : (fun s : Fin w => if P.accept s then (1 : ℝ) else 0) =
      (fun s : Fin w => if s ∈ A then (1 : ℝ) else 0) := funext fun s => by simp [A]
  rw [totalWeight, hq, ← potential_indicator_eq A]
  linarith

/-- **BRRY §3 Pebble-Game Weight Potential Theorem** [BRRY2014, §3]: for every regular read-once
branching program `P : ReadOnceProgram L (Fin w) Bool` of arbitrary length `L`,
`totalWeight P ≤ w ^ 2 / 2`. -/
theorem totalWeight_le_half_sq {L w : ℕ} {P : ReadOnceProgram L (Fin w) Bool}
    (hreg : P.IsRegular) :
    totalWeight P ≤ (w : ℝ) ^ 2 / 2 := by
  refine sliceWeight_le_half_sq (fun i hi y => ?_) (fun v => by split_ifs <;> norm_num)
    (fun v => by split_ifs <;> norm_num)
  simp only [Nat.zero_add, ReadOnceProgram.stepAt, hi, ↓reduceDIte]
  exact hreg ⟨i, hi⟩ y

end Regular

end Cslib.BranchingPrograms
