/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.CrossingSequence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic time–space lower bounds for `SAT` and `1-SAT` on multi-tape Turing machines

Proves unconditional quadratic time–space lower bounds `T(n) · S(n) = Ω(n²)` for `SAT` (and already
for unit-clause `1-SAT`) on canonical deterministic multi-tape Turing machines
(`Cslib.Complexity.TISP` with `Cslib.Complexity.encCNF`), using the crossing-sequence and
cut-and-paste framework of
`CslibFrontier/Computability/Machines/Turing/MultiTape/CrossingSequence.lean`.

## Construction and sharp constants

For every `j ≥ 1` and `x, y < 2 ^ (11 * j)`, we form the 1-CNF formula
`oneSATFamily j x y := [[(2^(11j) + x, true)]] ++ replicate (16j) [(0, true)] ++`
`[[(2^(11j) + y, false)]]`.
Then:
* `oneSATFamily j x y ∈ SAT ↔ x ≠ y` (and every clause has length `1`).
* Under `encCNF`, `oneSATFamily j x y` has constant encoding length `n_j = 352 * j + 38`, with
  left and right unit clauses of length `88 * j + 19` separated by a fixed buffer of length
  `176 * j`, supporting exact splicing across all `K_j = 176 * j + 1` buffer cuts.
* Pure-`ℕ` crossing-sequence counting (zero Markov averaging, zero `log₂` loss) yields
  `(176 * j + 1) * (11 * j - Nat.size (176 * j + 1)) ≤ T_move * B_M(S_eff) ≤ T(n_j) * B_M(S_eff)`
  for every `j ≥ 1`, hence `n_j ^ 2 ≤ 70 * (T(n_j) * B_M(S_eff))` for `j ≥ 30` and
  `n_j ^ 2 ≤ 66 * (T(n_j) * B_M(S_eff))` for `j ≥ 100`.

In particular, `SAT ∉ TISP encCNF t s` whenever `t(n) * (s(n) + 1) = o(n²)`, including:
* `SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)` for all `0 ≤ β` and
  `α + β < 2`;
* `SAT ∉ TISP encCNF t (fun n => ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊)` for every `t(n) = o(n^(199/100))`;
* `SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => (Nat.log 2 n + 1) ^ d)` for all `α < 2`.

## Model scope

Because `Turing.MultiTapeTM` (`Cslib.Complexity.TISP`) has a **single sequential read-only input
tape**, Cobham's (1966) crossing-sequence argument already yields `T(n) · S(n) = Ω(n²)` for
inequality embedded in 2-variable `UnitClauseSAT` (`oneSATFamily j x y ∈ SAT ↔ x ≠ y`). By
contrast, on random-access machines (`RAM` / indexed input access), `oneSATFamily` is decidable in
`O(n log n)` time and `O(log n)` space, so random-access time–space lower bounds for `SAT` (such
as the alternation-trading bounds of [Williams2008]) are strictly incomparable with the
sequential-input lower bounds proved here.

## Main definitions

* `Cslib.Complexity.UnitClauseSAT`: satisfiable 1-CNF formulas (every clause has length `1`).
* `Cslib.Complexity.oneSATVar`, `Cslib.Complexity.oneSATFamily`: the 2-variable huge-index
  1-CNF family with constant `encCNF` length `352 * j + 38`.

## Main results

* `Cslib.Complexity.oneSATFamily_mem_SAT_iff`, `Cslib.Complexity.length_encCNF_oneSATFamily`,
  `Cslib.Complexity.splice_encCNF_oneSATFamily`: semantics, exact lengths, and buffer splicing.
* `Cslib.Complexity.time_space_mul_ge_of_decides_oneSATFamily`,
  `Cslib.Complexity.SAT_time_space_quadratic_70`,
  `Cslib.Complexity.SAT_time_space_quadratic_66`: exact pure-`ℕ` quadratic time–space product
  lower bounds on any `MultiTapeTM` deciding `SAT` under `encCNF`.
* `Cslib.Complexity.SAT_notMem_TISP_of_mul_littleO_sq_nat`,
  `Cslib.Complexity.SAT_notMem_TISP_of_mul_littleO_sq`: `SAT ∉ TISP encCNF t s` for all
  `t(n) * (s(n) + 1) = o(n²)`.
* `Cslib.Complexity.SAT_notMem_TISP_rpow_of_add_lt_two`,
  `Cslib.Complexity.SAT_notMem_TISP_sub_199_100`,
  `Cslib.Complexity.SAT_notMem_TISP_rpow_one_hundredth`,
  `Cslib.Complexity.SAT_notMem_TISP_rpow_polylog`: concrete real-exponent and polylog-space
  separations, together with their `UnitClauseSAT` counterparts.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [R. Williams, *Time-Space Tradeoffs for Counting NP Solutions Modulo Integers*][Williams2008]
  (random-access alternation-trading context, contrasted in `Model scope` above)
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Logic.PL Filter Asymptotics

/-! ### The 2-clause huge-variable `1-SAT` family -/

/-- Satisfiable 1-CNF formulas (every clause is a unit clause). -/
@[expose] def UnitClauseSAT : Set (CNF ℕ) :=
  {φ | φ.Satisfiable ∧ ∀ c ∈ φ, c.length = 1}

/-- The `(11 * j + 1)`-bit variable index `2 ^ (11 * j) + x` for `x < 2 ^ (11 * j)`. -/
@[expose] def oneSATVar (j x : ℕ) : ℕ :=
  2 ^ (11 * j) + x

/-- The unit-clause CNF formula with left clause `[(2^(11j) + x, true)]`, a buffer of `16 * j`
copies of `[(0, true)]`, and right clause `[(2^(11j) + y, false)]`. -/
@[expose] def oneSATFamily (j x y : ℕ) : CNF ℕ :=
  [[(oneSATVar j x, true)]] ++ List.replicate (16 * j) [(0, true)] ++ [[(oneSATVar j y, false)]]

lemma oneSATFamily_isOneCNF (j x y : ℕ) : ∀ c ∈ oneSATFamily j x y, c.length = 1 := by
  intro c hc
  simp only [oneSATFamily, List.mem_append, List.mem_singleton, List.mem_replicate] at hc
  rcases hc with (rfl | ⟨_, rfl⟩) | rfl <;> rfl

/-- Exact satisfiability semantics of `oneSATFamily`: satisfiable iff `x ≠ y`. -/
theorem oneSATFamily_mem_SAT_iff {j x y : ℕ} :
    oneSATFamily j x y ∈ SAT ↔ x ≠ y := by
  constructor
  · rintro ⟨σ, hσ⟩ rfl
    simp only [CNF.eval_eq_true_iff, oneSATFamily, List.mem_append, List.mem_singleton,
      List.mem_replicate, Clause.eval_eq_true_iff] at hσ
    obtain ⟨_, h1m, h1⟩ := hσ [(oneSATVar j x, true)] (by simp)
    obtain ⟨_, h2m, h2⟩ := hσ [(oneSATVar j x, false)] (by simp)
    simp_all
  · intro hne
    refine ⟨fun v => decide (v ≠ oneSATVar j y), (CNF.eval_eq_true_iff ..).mpr fun c hc => ?_⟩
    simp only [oneSATFamily, List.mem_append, List.mem_singleton, List.mem_replicate] at hc
    rcases hc with (rfl | ⟨_, rfl⟩) | rfl
    · simp [oneSATVar, hne]
    · simp [oneSATVar, (Nat.add_pos_left (Nat.two_pow_pos (11 * j)) y).ne]
    · simp

theorem oneSATFamily_mem_UnitClauseSAT_iff {j x y : ℕ} :
    oneSATFamily j x y ∈ UnitClauseSAT ↔ x ≠ y :=
  ⟨fun h => oneSATFamily_mem_SAT_iff.mp h.1,
    fun h => ⟨oneSATFamily_mem_SAT_iff.mpr h, oneSATFamily_isOneCNF j x y⟩⟩

/-! ### Exact `encCNF` decomposition, lengths, and buffer splicing -/

lemma size_oneSATVar {j x : ℕ} (hx : x < 2 ^ (11 * j)) :
    (oneSATVar j x).size = 11 * j + 1 :=
  le_antisymm
    (Nat.size_le.mpr <| by dsimp only [oneSATVar]; linarith [hx, pow_succ (2 : ℕ) (11 * j)])
    (Nat.lt_size.mpr (Nat.le_add_right _ _))

lemma length_encCNF_singleton_unit (v : ℕ) (b : Bool) :
    (encCNF [[(v, b)]]).length = 8 * v.size + 11 := by
  change (encList (encList (encProd encNat encBool)) [[(v, b)]]).length = _
  simp only [length_encList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    length_encProd, encNat_apply, encBool_apply, List.length_singleton, Nat.size_eq_bits_len]
  omega

lemma length_encCNF_buffer (j : ℕ) :
    (encCNF (List.replicate (16 * j) [(0, true)])).length = 176 * j := by
  change (encList (encList (encProd encNat encBool)) _).length = _
  simp only [length_encList, List.map_replicate, List.sum_replicate, smul_eq_mul,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, length_encProd,
    encNat_apply, encBool_apply, List.length_singleton, Nat.size_eq_bits_len, Nat.size_zero]
  omega

lemma encCNF_oneSATFamily_eq (j x y : ℕ) :
    encCNF (oneSATFamily j x y) =
      encCNF [[(oneSATVar j x, true)]] ++
        encCNF (List.replicate (16 * j) [(0, true)]) ++
        encCNF [[(oneSATVar j y, false)]] := by
  unfold oneSATFamily encCNF
  rw [encList_append, encList_append]

/-- Every formula `oneSATFamily j x y` (`x, y < 2 ^ (11 * j)`) has exact `encCNF` length
`352 * j + 38`. -/
theorem length_encCNF_oneSATFamily {j x y : ℕ}
    (hx : x < 2 ^ (11 * j)) (hy : y < 2 ^ (11 * j)) :
    (encCNF (oneSATFamily j x y)).length = 352 * j + 38 := by
  rw [encCNF_oneSATFamily_eq, List.length_append, List.length_append,
    length_encCNF_singleton_unit, length_encCNF_buffer, length_encCNF_singleton_unit,
    size_oneSATVar hx, size_oneSATVar hy]
  omega

/-- Exact splicing across all `176 * j + 1` cuts in the buffer `88 * j + 19 ≤ p ≤ 264 * j + 19`. -/
theorem splice_encCNF_oneSATFamily {j x x' p : ℕ}
    (hx : x < 2 ^ (11 * j)) (hx' : x' < 2 ^ (11 * j))
    (hp1 : 88 * j + 19 ≤ p) (hp2 : p ≤ 264 * j + 19) :
    (encCNF (oneSATFamily j x x)).take p ++ (encCNF (oneSATFamily j x' x')).drop p =
      encCNF (oneSATFamily j x x') := by
  have hu {z : ℕ} (hz : z < 2 ^ (11 * j)) :
      (encCNF [[(oneSATVar j z, true)]]).length = 88 * j + 19 := by
    simp only [length_encCNF_singleton_unit, size_oneSATVar hz]; omega
  have hbuf := length_encCNF_buffer j
  rw [encCNF_oneSATFamily_eq, encCNF_oneSATFamily_eq, encCNF_oneSATFamily_eq,
    List.append_assoc, List.append_assoc, List.take_append, List.drop_append,
    List.take_of_length_le (hu hx ▸ hp1), List.drop_eq_nil_of_le (hu hx' ▸ hp1), List.nil_append,
    hu hx, hu hx', List.take_append_of_le_length (by omega),
    List.drop_append_of_le_length (by omega), List.append_assoc, ← List.append_assoc (List.take ..),
    List.take_append_drop, List.append_assoc]

/-! ### Pure-`ℕ` counting helpers -/

private lemma sum_pow_le_two_mul_pow {I : ℕ} (hI : 2 ≤ I) (c : ℕ) :
    ∑ ℓ ∈ Finset.range (c + 1), I ^ ℓ ≤ 2 * I ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, pow_succ']
    nlinarith [Nat.mul_le_mul_right (I ^ c) hI]

private lemma exists_le_div_of_sum_le {α : Type*} {P : Finset α} (hP : P.Nonempty)
    {f : α → ℕ} {M : ℕ} (hsum : ∑ p ∈ P, f p ≤ M) :
    ∃ p ∈ P, f p ≤ M / P.card := by
  by_contra h
  push Not at h
  have hge : P.card * (M / P.card + 1) ≤ ∑ p ∈ P, f p := by
    simpa [smul_eq_mul] using Finset.card_nsmul_le_sum P f (M / P.card + 1) h
  nlinarith [Nat.div_add_mod M P.card, Nat.mod_lt M hP.card_pos]

private lemma computes_output_unique {k : ℕ} {Symbol State : Type*}
    (tm : MultiTapeTM k Symbol State) {w out₁ out₂ : List Symbol}
    (h₁ : tm.Computes w out₁) (h₂ : tm.Computes w out₂) : out₁ = out₂ := by
  rcases h₁ with ⟨u₁, hh₁, ho₁⟩
  rcases h₂ with ⟨u₂, hh₂, ho₂⟩
  rcases le_total u₁ u₂ with h | h
  · rw [← ho₁, ← ho₂, runFrom_eq_of_halt tm _ h hh₁]
  · rw [← ho₁, ← ho₂, runFrom_eq_of_halt tm _ h hh₂]

/-! ### Master pure-`ℕ` crossing-sequence lower bound -/

/-- **Master pure-`ℕ` time–space product lower bound.**
If `tm : MultiTapeTM k Bool State` (`[Finite State]`) decides any language `L : Set (CNF ℕ)` that
agrees with `SAT` on `oneSATFamily j` within time `T` and space `S` under `encCNF`, then for
`n = 352 * j + 38` and `S_eff = min (S n) (k * (T n + 1))`, the worst-case move count `T_move ≤ T n`
over diagonal instances satisfies
`(176 * j + 1) * (11 * j - Nat.size (176 * j + 1)) ≤ T_move * B_M(S_eff) ≤ T n * B_M(S_eff)`. -/
theorem time_space_mul_ge_of_decides_oneSATFamily {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {L : Set (CNF ℕ)} {T S : ℕ → ℕ}
    (hdec : ∀ φ : CNF ℕ, tm.ComputesInTimeAndSpace (encCNF φ) [indicator L φ]
      (T (encCNF φ).length) (S (encCNF φ).length))
    {j : ℕ} (hj : 1 ≤ j)
    (hL : ∀ x y, x < 2 ^ (11 * j) → y < 2 ^ (11 * j) → (oneSATFamily j x y ∈ L ↔ x ≠ y)) :
    let n := 352 * j + 38
    let S_eff := min (S n) (k * (T n + 1))
    let T_move := (Finset.univ : Finset (Fin (2 ^ (11 * j)))).sup fun x =>
      moveStepCount tm (encCNF (oneSATFamily j x.val x.val)) (T n)
    (176 * j + 1) * (11 * j - Nat.size (176 * j + 1)) ≤
        T_move * snapshotBitBudget k State S_eff ∧
      T_move ≤ T n := by
  classical
  let _ : Fintype State := Fintype.ofFinite State
  set n := 352 * j + 38
  set m := 11 * j
  set K := 176 * j + 1
  set S_eff := min (S n) (k * (T n + 1))
  set B := snapshotBitBudget k State S_eff
  set T_move := (Finset.univ : Finset (Fin (2 ^ m))).sup fun x =>
    moveStepCount tm (encCNF (oneSATFamily j x.val x.val)) (T n)
  set P : Finset ℕ := Finset.Icc (88 * j + 19) (264 * j + 19)
  have hP_card : P.card = K := by simp only [P, Nat.card_Icc, K]; omega
  have hw_len (x : Fin (2 ^ m)) : (encCNF (oneSATFamily j x.val x.val)).length = n :=
    length_encCNF_oneSATFamily x.isLt x.isLt
  have hcomp_diag (x : Fin (2 ^ m)) :
      tm.ComputesInTimeAndSpace (encCNF (oneSATFamily j x.val x.val)) [false] (T n) (S n) := by
    simpa [hw_len x, indicator, hL x.val x.val x.isLt x.isLt] using
      hdec (oneSATFamily j x.val x.val)
  have hex_cut (x : Fin (2 ^ m)) :
      ∃ p ∈ P, crossingCount tm (encCNF (oneSATFamily j x.val x.val)) (T n) p ≤ T_move / K :=
    hP_card ▸ exists_le_div_of_sum_le (Finset.card_pos.mp (by omega)) <|
      (sum_crossingCount_le_moveStepCount tm _ (T n) P).trans
        (Finset.le_sup (f := fun y : Fin (2 ^ m) =>
          moveStepCount tm (encCNF (oneSATFamily j y.val y.val)) (T n)) (Finset.mem_univ x))
  choose pStar hpStar_mem hpStar_cnt using hex_cut
  set c_max := T_move / K
  let Cod := {p : ℕ // p ∈ P} ×
    (ℓ : Fin (c_max + 1)) × (Fin ℓ.val → CanonicalSnapshot k State S_eff)
  let snaps (x : Fin (2 ^ m)) : List {s : WorkOutputSnap k Bool State // SnapshotFits S_eff s} :=
    (crossingTimes tm (encCNF (oneSATFamily j x.val x.val)) (T n) (pStar x)).map fun t =>
      ⟨(tm.runFrom (tm.initCfg (encCNF (oneSATFamily j x.val x.val))) (t + 1)).workOutputSnap,
        snapshotFits_runFrom tm (hcomp_diag x) _⟩
  let F : Fin (2 ^ m) → Cod := fun x =>
    (⟨pStar x, hpStar_mem x⟩,
      ⟨⟨(snaps x).length, Nat.lt_succ_of_le (by simpa [snaps, crossingCount] using hpStar_cnt x)⟩,
        fun r => encodeSnap S_eff ((snaps x)[r.val]'r.isLt)⟩)
  have hF_inj : Function.Injective F := by
    intro x x' heq
    have hp_eq : pStar x = pStar x' := congrArg (fun z : Cod => z.1.val) heq
    have hmap : (snaps x).map (encodeSnap S_eff) = (snaps x').map (encodeSnap S_eff) := by
      simpa [F, ← List.map_ofFn] using congrArg (fun z : Cod => List.ofFn z.2.2) heq
    have hcs_eq :
        crossingSeq tm (encCNF (oneSATFamily j x.val x.val)) (T n) (pStar x) =
          crossingSeq tm (encCNF (oneSATFamily j x'.val x'.val)) (T n) (pStar x) := by
      simpa [snaps, crossingSeq, hp_eq, Function.comp_def] using
        congrArg (List.map Subtype.val)
          (List.map_injective_iff.mpr (encodeSnap_injective S_eff) hmap)
    have ⟨hp1, hp2⟩ := Finset.mem_Icc.mp (hpStar_mem x)
    have hT_x := (hcomp_diag x).runFrom_of_le le_rfl
    have hT_x' := (hcomp_diag x').runFrom_of_le le_rfl
    have hcut := cutAndPaste_computes tm ((hw_len x).trans (hw_len x').symm)
      (by omega) (hw_len x ▸ (by omega : pStar x < n)) hT_x.1 hT_x.2 hT_x'.1 hT_x'.2 hcs_eq
    rw [splice_encCNF_oneSATFamily x.isLt x'.isLt hp1 hp2] at hcut
    have hfalse : indicator L (oneSATFamily j x.val x'.val) = false :=
      (List.cons.inj (computes_output_unique tm (hdec _).1 hcut)).1
    exact Fin.ext <| not_ne_iff.mp fun hne => by
      simp [indicator, (hL x.val x'.val x.isLt x'.isLt).mpr hne] at hfalse
  set I := Fintype.card (CanonicalSnapshot k State S_eff)
  have hI_ge : 2 ≤ I :=
    two_le_card_canonicalSnapshot (runsInSpace_effective tm (hcomp_diag ⟨0, Nat.two_pow_pos m⟩)).2
  have hI_lt : I < 2 ^ B := card_canonicalSnapshot_lt_two_pow k S_eff State
  have hcard_le : 2 ^ m ≤ K * ∑ ℓ ∈ Finset.range (c_max + 1), I ^ ℓ := by
    have hcard := Fintype.card_le_of_injective F hF_inj
    simp only [Cod, Fintype.card_prod, Fintype.card_coe, hP_card, Fintype.card_sigma,
      Fintype.card_fun, Fintype.card_fin, Finset.sum_fin_eq_sum_range] at hcard
    exact hcard.trans_eq <| congrArg (K * ·) <|
      Finset.sum_congr rfl fun ℓ hℓ => by simp [Finset.mem_range.mp hℓ, I]
  have hpow_lt : 2 ^ m < 2 ^ (1 + Nat.size K + B * c_max) := by
    calc 2 ^ m ≤ K * (2 * I ^ c_max) :=
          hcard_le.trans (Nat.mul_le_mul_left K (sum_pow_le_two_mul_pow hI_ge c_max))
      _ ≤ K * (2 * 2 ^ (B * c_max)) :=
          Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 <|
            (Nat.pow_le_pow_left hI_lt.le _).trans_eq (pow_mul ..).symm)
      _ < 2 ^ Nat.size K * (2 * 2 ^ (B * c_max)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self K) (by positivity)
      _ = 2 ^ (1 + Nat.size K + B * c_max) := by simp only [pow_add, pow_one]; ring
  have := (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow_lt
  refine ⟨?_, Finset.sup_le fun x _ => moveStepCount_le tm _ (T n)⟩
  calc K * (m - Nat.size K) ≤ K * (B * c_max) := Nat.mul_le_mul_left K (by omega)
    _ = K * (T_move / K) * B := by ring
    _ ≤ T_move * B := Nat.mul_le_mul_right B (Nat.mul_div_le T_move K)

/-! ### Explicit quadratic constants (`1 / 70` for `j ≥ 30`, `1 / 66` for `j ≥ 100`) -/

private lemma cut_count_lt_two_pow_div (step j₀ : ℕ) (hstep : 0 < step)
    (hbase : ∀ j, j₀ ≤ j → j < j₀ + step → 176 * j + 1 < 2 ^ (j / step))
    (hstep_le : 176 * step ≤ 176 * j₀ + 1) :
    ∀ j : ℕ, j₀ ≤ j → 176 * j + 1 < 2 ^ (j / step) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases h : j < j₀ + step
    · exact hbase j hj h
    · have hrec := ih (j - step) (by omega) (by omega)
      have hdiv : j / step = (j - step) / step + 1 := by
        rw [← Nat.add_div_right _ hstep, Nat.sub_add_cancel (by omega)]
      rw [hdiv, pow_succ]
      omega

private lemma quadratic_const_of_decides_oneSATFamily {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {L : Set (CNF ℕ)} {T S : ℕ → ℕ}
    (hdec : ∀ φ : CNF ℕ, tm.ComputesInTimeAndSpace (encCNF φ) [indicator L φ]
      (T (encCNF φ).length) (S (encCNF φ).length))
    {j C step : ℕ} (hj : 1 ≤ j) (hstep : 0 < step)
    (hL : ∀ x y, x < 2 ^ (11 * j) → y < 2 ^ (11 * j) → (oneSATFamily j x y ∈ L ↔ x ≠ y))
    (hsize_lt : 176 * j + 1 < 2 ^ (j / step))
    (harith : step * (352 * j + 38) ^ 2 ≤ C * (176 * j + 1) * ((11 * step - 1) * j)) :
    (352 * j + 38) ^ 2 ≤
      C * (T (352 * j + 38) *
        snapshotBitBudget k State (min (S (352 * j + 38)) (k * (T (352 * j + 38) + 1)))) := by
  obtain ⟨hmain, hTle⟩ := time_space_mul_ge_of_decides_oneSATFamily tm hdec (j := j) hj hL
  have hmul : step * Nat.size (176 * j + 1) ≤ j :=
    (Nat.mul_le_mul_left step (Nat.size_le.mpr hsize_lt)).trans (Nat.mul_div_le j step)
  have hsm : (11 * step - 1) * j ≤ step * (11 * j - Nat.size (176 * j + 1)) := by
    rw [Nat.sub_mul, one_mul, Nat.mul_sub_left_distrib,
      show step * (11 * j) = 11 * step * j by ring]
    omega
  have hC : (352 * j + 38) ^ 2 ≤ C * ((176 * j + 1) * (11 * j - Nat.size (176 * j + 1))) :=
    Nat.le_of_mul_le_mul_left
      (by linarith [harith, Nat.mul_le_mul_left (C * (176 * j + 1)) hsm]) hstep
  exact hC.trans (Nat.mul_le_mul_left C (hmain.trans (Nat.mul_le_mul_right _ hTle)))

/-- Concrete `1 / 70` quadratic time–space lower bound for `SAT` (valid for all `j ≥ 30`,
`n_j = 352 * j + 38 ≥ 10598`). -/
theorem SAT_time_space_quadratic_70 {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {T S : ℕ → ℕ}
    (hdec : ∀ φ : CNF ℕ, tm.ComputesInTimeAndSpace (encCNF φ) [indicator SAT φ]
      (T (encCNF φ).length) (S (encCNF φ).length))
    {j : ℕ} (hj : 30 ≤ j) :
    (352 * j + 38) ^ 2 ≤
      70 * (T (352 * j + 38) *
        snapshotBitBudget k State (min (S (352 * j + 38)) (k * (T (352 * j + 38) + 1)))) :=
  quadratic_const_of_decides_oneSATFamily tm hdec (by omega) (step := 2) (by omega)
    (fun _ _ _ _ => oneSATFamily_mem_SAT_iff)
    (cut_count_lt_two_pow_div 2 30 (by omega) (fun n hn1 hn2 => by interval_cases n <;> norm_num)
      (by omega) j hj)
    (by nlinarith)

/-- General sharp `1 / 66` quadratic lower bound for any language agreeing with `SAT` on
`oneSATFamily j` (`j ≥ 100`, `n_j = 352 * j + 38 ≥ 35238`). -/
theorem quadratic_66_of_decides_oneSATFamily {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {L : Set (CNF ℕ)} {T S : ℕ → ℕ}
    (hdec : ∀ φ : CNF ℕ, tm.ComputesInTimeAndSpace (encCNF φ) [indicator L φ]
      (T (encCNF φ).length) (S (encCNF φ).length))
    {j : ℕ} (hj : 100 ≤ j)
    (hL : ∀ x y, x < 2 ^ (11 * j) → y < 2 ^ (11 * j) → (oneSATFamily j x y ∈ L ↔ x ≠ y)) :
    (352 * j + 38) ^ 2 ≤
      66 * (T (352 * j + 38) *
        snapshotBitBudget k State (min (S (352 * j + 38)) (k * (T (352 * j + 38) + 1)))) :=
  quadratic_const_of_decides_oneSATFamily tm hdec (by omega) (step := 5) (by omega) hL
    (cut_count_lt_two_pow_div 5 100 (by omega) (fun n hn1 hn2 => by interval_cases n <;> norm_num)
      (by omega) j hj)
    (by nlinarith)

/-- Sharp concrete `1 / 66` quadratic time–space lower bound for `SAT` (valid for all `j ≥ 100`,
`n_j = 352 * j + 38 ≥ 35238`). -/
theorem SAT_time_space_quadratic_66 {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {T S : ℕ → ℕ}
    (hdec : ∀ φ : CNF ℕ, tm.ComputesInTimeAndSpace (encCNF φ) [indicator SAT φ]
      (T (encCNF φ).length) (S (encCNF φ).length))
    {j : ℕ} (hj : 100 ≤ j) :
    (352 * j + 38) ^ 2 ≤
      66 * (T (352 * j + 38) *
        snapshotBitBudget k State (min (S (352 * j + 38)) (k * (T (352 * j + 38) + 1)))) :=
  quadratic_66_of_decides_oneSATFamily tm hdec hj (fun _ _ _ _ => oneSATFamily_mem_SAT_iff)

/-! ### Unconditional `TISP` separations for `SAT` and `1-SAT` -/

/-- Pure-`ℕ` `TISP` lower bound for any language agreeing with `SAT` on `oneSATFamily`: whenever
`t(n) * (s(n) + 1) = o(n²)` (including degenerate `t(n) = 0, s(n) = n²`), `L ∉ TISP encCNF t s`. -/
theorem notMem_TISP_of_decides_oneSATFamily {L : Set (CNF ℕ)}
    (hL : ∀ j x y, 1 ≤ j → x < 2 ^ (11 * j) → y < 2 ^ (11 * j) →
      (oneSATFamily j x y ∈ L ↔ x ≠ y))
    {t s : ℕ → ℕ}
    (ho : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * (t n * (s n + 1)) < n ^ 2) :
    L ∉ TISP encCNF t s := by
  intro hmem
  obtain ⟨c, ⟨k, State, hFin, tm, htm⟩, -⟩ := mem_TISP_iff_computableInO.mp hmem
  let T (n : ℕ) := c * (t n + 1)
  let S (n : ℕ) := c * (s n + 1)
  let D₀ := c * snapshotBitBudget k State (k * (c + 1))
  let D₁ := 2 * c * (Nat.size (3 * (Nat.card State + 1)) + (3 * k + 2) * (c + 1))
  have hbound (n : ℕ) :
      T n * snapshotBitBudget k State (min (S n) (k * (T n + 1))) ≤
        D₀ + D₁ * (t n * (s n + 1)) := by
    rcases Nat.eq_zero_or_pos (t n) with ht0 | htpos
    · have hTn : T n = c := by simp [T, ht0]
      rw [hTn]
      exact (Nat.mul_le_mul_left c (snapshotBitBudget_mono k State (min_le_right _ _))).trans
        (Nat.le_add_right _ _)
    · have hTn : T n ≤ 2 * c * t n := by dsimp only [T]; nlinarith
      have hB : snapshotBitBudget k State (min (S n) (k * (T n + 1))) ≤
          (Nat.size (3 * (Nat.card State + 1)) + (3 * k + 2) * (c + 1)) * (s n + 1) := by
        have h1 := snapshotBitBudget_le k State (min (S n) (k * (T n + 1)))
        have h2 : min (S n) (k * (T n + 1)) ≤ c * (s n + 1) := min_le_left _ _
        nlinarith [Nat.le_mul_of_pos_right (Nat.size (3 * (Nat.card State + 1)))
          (Nat.succ_pos (s n))]
      exact ((Nat.mul_le_mul hTn hB).trans_eq (by dsimp only [D₁]; ring)).trans
        (Nat.le_add_left _ _)
  obtain ⟨N, hN⟩ := ho (132 * D₁ + 1)
  set j := max 100 (max N (132 * D₀ + 1))
  have hlb := quadratic_66_of_decides_oneSATFamily tm (T := T) (S := S) (j := j)
    (fun φ => by simpa only [encBool_apply] using htm φ) (le_max_left _ _)
    (fun x y hx hy => hL j x y (by omega) hx hy)
  have hub := hbound (352 * j + 38)
  have hsmall := hN (352 * j + 38) (by omega)
  have hjD0 : 132 * D₀ < (352 * j + 38) ^ 2 := by
    have : 132 * D₀ + 1 ≤ j := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith
  nlinarith

/-- Pure-`ℕ` `TISP` lower bound for `SAT`: whenever `∀ C, ∃ N, ∀ n ≥ N, C * (t n * (s n + 1)) < n²`,
`SAT ∉ TISP encCNF t s`. -/
theorem SAT_notMem_TISP_of_mul_littleO_sq_nat {t s : ℕ → ℕ}
    (ho : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * (t n * (s n + 1)) < n ^ 2) :
    SAT ∉ TISP encCNF t s :=
  notMem_TISP_of_decides_oneSATFamily (fun _ _ _ _ _ _ => oneSATFamily_mem_SAT_iff) ho

/-- Pure-`ℕ` `TISP` lower bound for unit-clause `1-SAT`. -/
theorem UnitClauseSAT_notMem_TISP_of_mul_littleO_sq_nat {t s : ℕ → ℕ}
    (ho : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * (t n * (s n + 1)) < n ^ 2) :
    UnitClauseSAT ∉ TISP encCNF t s :=
  notMem_TISP_of_decides_oneSATFamily (fun _ _ _ _ _ _ => oneSATFamily_mem_UnitClauseSAT_iff) ho

private lemma littleO_sq_nat_of_isLittleO {t s : ℕ → ℕ}
    (ho : (fun n : ℕ => ((t n * (s n + 1) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ))) :
    ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * (t n * (s n + 1)) < n ^ 2 := by
  intro C
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ho.bound (show (0 : ℝ) < 1 / (C + 1) by positivity))
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hbound := hN₀ n ((le_max_left _ _).trans hn)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbound
  have hmul : ((C : ℝ) + 1) * ((t n * (s n + 1) : ℕ) : ℝ) ≤ (n ^ 2 : ℕ) := by
    rwa [one_div, inv_mul_eq_div, le_div_iff₀' (by positivity)] at hbound
  rcases Nat.eq_zero_or_pos (t n * (s n + 1)) with hz | hpos
  · rw [hz, mul_zero]
    have : 1 ≤ n := (le_max_right _ _).trans hn
    positivity
  · have : (0 : ℝ) < (t n * (s n + 1) : ℕ) := by exact_mod_cast hpos
    exact_mod_cast (by linarith [Nat.cast_mul (α := ℝ) C (t n * (s n + 1))] :
      ((C * (t n * (s n + 1)) : ℕ) : ℝ) < (n ^ 2 : ℕ))

/-- Asymptotic `IsLittleO` `TISP` lower bound for `SAT`: whenever `t(n) * (s(n) + 1) = o(n²)`,
`SAT ∉ TISP encCNF t s`. -/
theorem SAT_notMem_TISP_of_mul_littleO_sq {t s : ℕ → ℕ}
    (ho : (fun n : ℕ => ((t n * (s n + 1) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ))) :
    SAT ∉ TISP encCNF t s :=
  SAT_notMem_TISP_of_mul_littleO_sq_nat (littleO_sq_nat_of_isLittleO ho)

/-- Asymptotic `IsLittleO` `TISP` lower bound for unit-clause `1-SAT`. -/
theorem UnitClauseSAT_notMem_TISP_of_mul_littleO_sq {t s : ℕ → ℕ}
    (ho : (fun n : ℕ => ((t n * (s n + 1) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ))) :
    UnitClauseSAT ∉ TISP encCNF t s :=
  UnitClauseSAT_notMem_TISP_of_mul_littleO_sq_nat (littleO_sq_nat_of_isLittleO ho)

private lemma isLittleO_rpow_of_lt {γ : ℝ} (hγ : γ < 2) :
    (fun n : ℕ => (n : ℝ) ^ γ) =o[atTop] (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ)) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (by positivity)
  · refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, neg_sub, Real.rpow_sub (by positivity : (0 : ℝ) < n),
      Real.rpow_two, Nat.cast_pow]

private lemma isBigO_floor_rpow (α : ℝ) :
    (fun n : ℕ => (⌊(n : ℝ) ^ α⌋₊ : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n _
  have hnn : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn, one_mul]
  exact Nat.floor_le hnn

private lemma isBigO_floor_rpow_add_one {β : ℝ} (hβ : 0 ≤ β) :
    (fun n : ℕ => ((⌊(n : ℝ) ^ β⌋₊ + 1 : ℕ) : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ β) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast hn) hβ
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  push_cast
  linarith [Nat.floor_le (by linarith : 0 ≤ (n : ℝ) ^ β)]

private lemma mul_isLittleO_sq_of_rpow {f g : ℕ → ℕ} {α β : ℝ} (hsum : α + β < 2)
    (hf : (fun n : ℕ => (f n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α))
    (hg : (fun n : ℕ => ((g n + 1 : ℕ) : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ β)) :
    (fun n : ℕ => ((f n * (g n + 1) : ℕ) : ℝ)) =o[atTop] (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ)) := by
  refine ((hf.mul hg).congr' (Eventually.of_forall fun _ => by simp only [Nat.cast_mul])
    ?_).trans_isLittleO (isLittleO_rpow_of_lt hsum)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (Real.rpow_add (by exact_mod_cast (by omega : 0 < n)) α β).symm

private lemma mul_rpow_isLittleO_sq {α β : ℝ} (hβ : 0 ≤ β) (hsum : α + β < 2) :
    (fun n : ℕ => ((⌊(n : ℝ) ^ α⌋₊ * (⌊(n : ℝ) ^ β⌋₊ + 1) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ)) :=
  mul_isLittleO_sq_of_rpow hsum (isBigO_floor_rpow α) (isBigO_floor_rpow_add_one hβ)

/-- For every `α, β : ℝ` with `0 ≤ β` and `α + β < 2`,
`SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)`. -/
theorem SAT_notMem_TISP_rpow_of_add_lt_two {α β : ℝ} (hβ : 0 ≤ β) (hsum : α + β < 2) :
    SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊) :=
  SAT_notMem_TISP_of_mul_littleO_sq (mul_rpow_isLittleO_sq hβ hsum)

/-- For every `α, β : ℝ` with `0 ≤ β` and `α + β < 2`,
`UnitClauseSAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)`. -/
theorem UnitClauseSAT_notMem_TISP_rpow_of_add_lt_two {α β : ℝ} (hβ : 0 ≤ β) (hsum : α + β < 2) :
    UnitClauseSAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊) :=
  UnitClauseSAT_notMem_TISP_of_mul_littleO_sq (mul_rpow_isLittleO_sq hβ hsum)

private lemma mul_one_hundredth_isLittleO_sq {t : ℕ → ℕ}
    (ht : (fun n : ℕ => (t n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((199 : ℝ) / 100))) :
    (fun n : ℕ => ((t n * (⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊ + 1) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ)) := by
  refine (ht.mul_isBigO (isBigO_floor_rpow_add_one (β := (1 : ℝ) / 100) (by norm_num))).congr'
    (Eventually.of_forall fun _ => by simp only [Nat.cast_mul]) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n)),
    show (199 : ℝ) / 100 + 1 / 100 = 2 by norm_num, Real.rpow_two, Nat.cast_pow]

/-- Concrete `δ = 1 / 100` separation: for every `t : ℕ → ℕ` with `t(n) = o(n^(199/100))`,
`SAT ∉ TISP encCNF t (fun n => ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊)`. -/
theorem SAT_notMem_TISP_sub_199_100 {t : ℕ → ℕ}
    (ht : (fun n : ℕ => (t n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((199 : ℝ) / 100))) :
    SAT ∉ TISP encCNF t (fun n => ⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊) :=
  SAT_notMem_TISP_of_mul_littleO_sq (mul_one_hundredth_isLittleO_sq ht)

/-- Concrete `δ = 1 / 100` separation for unit-clause `1-SAT`. -/
theorem UnitClauseSAT_notMem_TISP_sub_199_100 {t : ℕ → ℕ}
    (ht : (fun n : ℕ => (t n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((199 : ℝ) / 100))) :
    UnitClauseSAT ∉ TISP encCNF t (fun n => ⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊) :=
  UnitClauseSAT_notMem_TISP_of_mul_littleO_sq (mul_one_hundredth_isLittleO_sq ht)

/-- For every `α < 199 / 100`,
`SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊)`. -/
theorem SAT_notMem_TISP_rpow_one_hundredth {α : ℝ} (hα : α < (199 : ℝ) / 100) :
    SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊) :=
  SAT_notMem_TISP_rpow_of_add_lt_two (by norm_num) (by linarith)

/-- For every `α < 2` and every polylogarithmic space degree `d : ℕ`,
`SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => (Nat.log 2 n + 1) ^ d)`. -/
theorem SAT_notMem_TISP_rpow_polylog {α : ℝ} (hα : α < 2) (d : ℕ) :
    SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => (Nat.log 2 n + 1) ^ d) := by
  set β := (2 - α) / 2
  have hβ : 0 < β := by dsimp only [β]; linarith
  refine SAT_notMem_TISP_of_mul_littleO_sq <|
    mul_isLittleO_sq_of_rpow (β := β) (by dsimp only [β]; linarith) (isBigO_floor_rpow α) ?_
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog := ((isLittleO_log_rpow_rpow_atTop (d : ℝ) hβ).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show (0 : ℝ) < (Real.log 2 / 2) ^ d by positivity)
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [hlog, eventually_ge_atTop 2] with n hbn hn
  dsimp only [Function.comp_apply] at hbn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_n : ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log 2 / 2) ≤ Real.log (n : ℝ) := by
    have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    have h2 : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log two_pos (by exact_mod_cast hn)
    push_cast
    linarith
  have hpow : ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ d * (Real.log 2 / 2) ^ d ≤
      (Real.log 2 / 2) ^ d * (n : ℝ) ^ β := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hn1) _),
      Real.norm_of_nonneg (by positivity), Real.rpow_natCast] at hbn
    exact ((mul_pow ..).symm.trans_le (pow_le_pow_left₀ (by positivity) hlog_n d)).trans hbn
  have h1β : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  push_cast at hpow ⊢
  nlinarith [le_of_mul_le_mul_right (hpow.trans_eq (mul_comm _ _))
    (by positivity : (0 : ℝ) < (Real.log 2 / 2) ^ d)]

end Cslib.Complexity
