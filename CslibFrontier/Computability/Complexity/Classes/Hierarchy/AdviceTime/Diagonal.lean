/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime.Defs
public import CslibFrontier.Computability.Complexity.Problems.MissingString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.Enumeration

import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime.Round
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.RecursionTree
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# Dyadic-block local `Missing-String` diagonal (`adviceTimeDiagonal`) and runtime bound

Defines the dyadic-block local `Missing-String` diagonal function
`Cslib.Complexity.adviceTimeDiagonal`, proves its equational interface
(`adviceTimeDiagonal_eq_false_of_lt`, `adviceTimeDiagonal_nil`, `adviceTimeDiagonal_congr`,
`adviceTimeDiagonal_eq_of_le`), and establishes its native `MultiTapeTM` time and space upper bound
(`exists_computableInO_adviceTimeDiagonal`).

Candidate enumeration reuses `computableInO_allMasks` (bridged to `Cslib.BitString.enumList`) and
`ComputableInOWithOutput.unaryToNat`, while the `2 ^ r` halving rounds are delegated to
`AdviceTime.exists_computableInO_dyadicBlockRun`.

## Main definitions

* `Cslib.Complexity.adviceTimeDiagonal`: dyadic-block local `Missing-String` diagonal function.

## Main results

* `Cslib.Complexity.adviceTimeDiagonal_eq_false_of_lt`,
  `Cslib.Complexity.adviceTimeDiagonal_nil`,
  `Cslib.Complexity.adviceTimeDiagonal_congr`,
  `Cslib.Complexity.adviceTimeDiagonal_eq_of_le`: equational specification of `adviceTimeDiagonal`.
* `Cslib.Complexity.exists_computableInO_adviceTimeDiagonal`: native `MultiTapeTM` complexity bound.
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Cslib.Complexity.MissingString Cslib.Complexity.AdviceTime

/-! ### 1. Dyadic-block diagonal definition and equational interface -/

/-- The dyadic-block local `Missing-String` diagonal function for clock `J`, advice excess `α`,
and description-length cap `β` ([Vyas and Williams][VyasWilliams2023]). -/
def adviceTimeDiagonal (J α β : ℕ → ℕ) (x : List Bool) : Bool :=
  let n := x.length
  let a := α n
  let b := β n
  let r := dyadicBlockExp a b
  if decide (r ≤ n) then
    let g := x.take (n - r)
    let posBits := x.drop (n - r)
    let ra := r + a
    let w := ra + b + 1
    let init : RoundState :=
      ⟨⟨g, posBits, ra, J n⟩, List.replicate r false, Cslib.BitString.enumList w, false⟩
    (dyadicRoundStep^[2 ^ r] init).answer
  else
    false

/-- Below the dyadic-block length threshold `dyadicBlockExp (α x.length) (β x.length)`,
`adviceTimeDiagonal J α β x` evaluates to `false`. -/
theorem adviceTimeDiagonal_eq_false_of_lt {J α β : ℕ → ℕ} {x : List Bool}
    (h : x.length < dyadicBlockExp (α x.length) (β x.length)) :
    adviceTimeDiagonal J α β x = false := by
  unfold adviceTimeDiagonal
  simp only [decide_eq_true_eq, Nat.not_le.mpr h, ↓reduceIte]

/-- On the empty input `[]`, `adviceTimeDiagonal J α β []` evaluates to `false` since
`dyadicBlockExp (α 0) (β 0) ≥ 2`. -/
@[simp] theorem adviceTimeDiagonal_nil (J α β : ℕ → ℕ) :
    adviceTimeDiagonal J α β [] = false := by
  have h2 : 2 ≤ dyadicBlockExp (α 0) (β 0) := by
    unfold dyadicBlockExp
    omega
  exact adviceTimeDiagonal_eq_false_of_lt (by simp; omega)

/-- `adviceTimeDiagonal J α β x` depends on `J`, `α`, and `β` only at `x.length`. -/
theorem adviceTimeDiagonal_congr {J J' α α' β β' : ℕ → ℕ} {x : List Bool}
    (hJ : J x.length = J' x.length) (hα : α x.length = α' x.length)
    (hβ : β x.length = β' x.length) :
    adviceTimeDiagonal J α β x = adviceTimeDiagonal J' α' β' x := by
  unfold adviceTimeDiagonal
  simp only [hJ, hα, hβ]

/-- Active-branch defining equation for `adviceTimeDiagonal`: when
`r := dyadicBlockExp (α x.length) (β x.length) ≤ x.length`, `adviceTimeDiagonal J α β x` equals
bit `Cslib.BitString.lsbValue (x.drop (x.length - r))` of `greedyMinorityRun` over all
length-`(r + α x.length + β x.length + 1)` candidate bitstrings simulated for `J x.length` steps of
the universal Turing machine. -/
theorem adviceTimeDiagonal_eq_of_le {J α β : ℕ → ℕ} {x : List Bool}
    (h : dyadicBlockExp (α x.length) (β x.length) ≤ x.length) :
    adviceTimeDiagonal J α β x =
      (greedyMinorityRun
        ((List.range (2 ^ dyadicBlockExp (α x.length) (β x.length))).map fun i u =>
          AdviceTime.candEval
            (x.take (x.length - dyadicBlockExp (α x.length) (β x.length)))
            (Cslib.BitString.increment^[i]
              (List.replicate (dyadicBlockExp (α x.length) (β x.length)) false))
            (dyadicBlockExp (α x.length) (β x.length) + α x.length) (J x.length) u)
        (Cslib.BitString.enumList
          (dyadicBlockExp (α x.length) (β x.length) +
            α x.length + β x.length + 1))).1.getD
        (Cslib.BitString.lsbValue
          (x.drop (x.length - dyadicBlockExp (α x.length) (β x.length)))) false := by
  set n := x.length
  set a := α n
  set b := β n
  set r := dyadicBlockExp a b
  set posBits := x.drop (n - r)
  set j := Cslib.BitString.lsbValue posBits
  have hpos_len : posBits.length = r := by
    simp only [posBits, List.length_drop]
    omega
  have hj_lt : j < 2 ^ r := by
    simpa only [hpos_len] using Cslib.BitString.lsbValue_lt posBits
  have huniq : ∀ i < 2 ^ r,
      Cslib.BitString.increment^[i] (List.replicate r false) = posBits ↔ i = j := by
    intro i hi
    constructor
    · intro heq
      have hi_v := (Cslib.BitString.iterate_increment r i hi).1
      rw [heq] at hi_v
      exact hi_v.symm
    · rintro rfl
      simpa only [j, hpos_len] using Cslib.BitString.iterate_increment_lsbValue posBits
  unfold adviceTimeDiagonal
  simp only [n, a, b, r, decide_eq_true h, ↓reduceIte]
  exact (dyadicRoundStep_iterate_eq_greedyMinorityRun
    ⟨x.take (n - r), posBits, r + a, J n⟩
    (List.replicate r false) (Cslib.BitString.enumList (r + a + b + 1)) false (2 ^ r)).2
    j hj_lt huniq

/-! ### 2. Shared enumeration, arithmetic, and state-initialization bounds -/

private theorem allMasks_eq_enumList (w : ℕ) : allMasks w = Cslib.BitString.enumList w := by
  rw [allMasks_eq]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map, List.getElem_range, Cslib.BitString.enumList_eq_ofFn,
    List.getElem_ofFn]
  exact Cslib.BitString.lowBits_eq_ofFn_equivFin_symm w ⟨i, by simpa using hi⟩

private theorem exists_computableInO_enumList :
    ∃ D : ℕ, ComputableInOWithOutput Cslib.BitString.enumList encUnary (encList encBits)
      (fun w => (w + 1) ^ D * 2 ^ w) (fun w => (w + 1) ^ D * 2 ^ w) := by
  obtain ⟨D, hmasks⟩ := computableInO_allMasks
  have hcomp := (hmasks.comp ComputableInOWithOutput.unaryToNat).of_enc_eq
    (g := Cslib.BitString.enumList) fun w =>
      congrArg (encList encBits) (allMasks_eq_enumList w).symm
  refine ⟨D + 1, hcomp.weaken_same 2 fun w => ?_⟩
  have h1 : w ≤ (w + 1) ^ (D + 1) * 2 ^ w :=
    (Nat.le_succ w).trans ((Nat.le_self_pow (by omega) _).trans
      (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))
  have h2 : 2 ^ w * (w + 1) ^ D ≤ (w + 1) ^ (D + 1) * 2 ^ w := by
    rw [mul_comm (2 ^ w)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos w) (Nat.le_succ D))
  omega

private theorem computableInO_unary_add :
    ComputableInOWithOutput (fun p : ℕ × ℕ => p.1 + p.2) (encProd encUnary encUnary) encUnary
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) :=
  ((ComputableInDegree.fst encUnary encUnary).unaryAdd
    (ComputableInDegree.snd encUnary encUnary) le_rfl le_rfl).inO_one.weaken_same 4 fun p => by
    enc_len

private theorem dyadicBlockExp_le (a b : ℕ) : dyadicBlockExp a b ≤ a + b + 3 := by
  unfold dyadicBlockExp
  have := Nat.log_lt_self 2 (by omega : a + b + 2 ≠ 0)
  omega

private theorem dyadicBlock_two_pow_w_le (a b : ℕ) :
    let r := dyadicBlockExp a b
    let u := a + b + 2
    2 ^ (r + a + b + 1) ≤ 8 * u * 2 ^ (a + b) := by
  dsimp only
  have h1 : 2 ^ (dyadicBlockExp a b + a + b + 1) =
      2 * 2 ^ dyadicBlockExp a b * 2 ^ (a + b) := by
    rw [show dyadicBlockExp a b + a + b + 1 = 1 + dyadicBlockExp a b + (a + b) by omega,
      pow_add, pow_add]
    ring
  have h2 : 2 * 2 ^ dyadicBlockExp a b ≤ 8 * (a + b + 2) := by
    have := dyadicBlockLen_le a b
    unfold dyadicBlockLen at this
    omega
  rw [h1]
  exact (Nat.mul_le_mul_right (2 ^ (a + b)) h2).trans_eq (by ring)

private def diagInitState (J α β : ℕ → ℕ) (x : List Bool) : RoundState :=
  let n := x.length
  let a := α n
  let b := β n
  let r := dyadicBlockExp a b
  ⟨⟨x.take (n - r), x.drop (n - r), r + a, J n⟩,
    List.replicate r false, Cslib.BitString.enumList (r + a + b + 1), false⟩

private def diagInitB (J α β : ℕ → ℕ) (x : List Bool) : ℕ :=
  let n := x.length
  let a := α n
  let b := β n
  let r := dyadicBlockExp a b
  let w := r + a + b + 1
  32 * ((x.take (n - r)).length + (x.drop (n - r)).length +
    (List.replicate r false).length + (r + a) + (Nat.log 2 (J n + 1) + 1) +
    ((Cslib.BitString.enumList w).length + 1) *
      (listMax List.length (Cslib.BitString.enumList w) + 1) + 8)

private theorem diagInitZ_le (Da Dr Dlog : ℕ) (J α β : ℕ → ℕ) (x : List Bool) :
    let k := Da + Dr + Dlog + 3
    let n := x.length; let a := α n; let b := β n; let u := a + b + 2
    let Y := (J n + 1) * (Nat.log 2 (J n + 1) + 1)
    roundStateWeight Dr (diagInitState J α β x) ≤
      (8 ^ Dr + 2 ^ Dr + 32) * (n + u ^ k + (b + 1) ^ k * Y) := by
  intro k n a b u Y
  set r := dyadicBlockExp a b
  set w := r + a + b + 1
  have hr_le : r ≤ u + 1 := dyadicBlockExp_le a b
  have hlog_all : Nat.log 2 ((Cslib.BitString.enumList w).length + 1) ≤ w + 1 := by
    rw [Cslib.BitString.length_enumList]
    have h2w_ge : 2 ≤ 2 ^ w :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt : 2 ^ w + 1 < 2 ^ (w + 1) := by
      have hpow : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
      omega
    exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hlt)
  have hmax_all : listMax List.length (Cslib.BitString.enumList w) ≤ w :=
    listMax_le fun v hv => (Cslib.BitString.mem_enumList.mp hv).le
  have hdrop_all :
      listMax (fun v => (v.drop (r + a)).length) (Cslib.BitString.enumList w) ≤ b + 1 :=
    listMax_le fun v hv => by
      have hvlen := Cslib.BitString.mem_enumList.mp hv
      simp only [List.length_drop, hvlen, w]
      omega
  have hW_bound : (Nat.log 2 ((Cslib.BitString.enumList w).length + 1) +
      listMax List.length (Cslib.BitString.enumList w) + 1) ^ Dr ≤ 8 ^ Dr * u ^ k :=
    ((Nat.pow_le_pow_left (by omega) Dr).trans_eq (mul_pow 8 u Dr)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hB_bound :
      (listMax (fun v => (v.drop (r + a)).length) (Cslib.BitString.enumList w) + 1) ^ Dr * Y ≤
        2 ^ Dr * ((b + 1) ^ k * Y) :=
    (Nat.mul_le_mul_right Y
      (((Nat.pow_le_pow_left (by omega) Dr).trans_eq (mul_pow 2 (b + 1) Dr)).trans
        (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega : 1 ≤ b + 1) (by omega : Dr ≤ k))))).trans_eq
      (by ring)
  have hu_k : u ≤ u ^ k := Nat.le_self_pow (by omega) u
  have h1_uk : 1 ≤ u ^ k := Nat.one_le_pow _ _ (by omega)
  have hpos_len : (x.drop (n - r)).length ≤ r := by simp only [List.length_drop]; omega
  have hg_len : (x.take (n - r)).length ≤ n := by simp only [List.length_take]; omega
  have hs_len0 : (List.replicate r false).length = r := List.length_replicate
  have hsum : roundStateWeight Dr (diagInitState J α β x) ≤
      n + 8 ^ Dr * u ^ k + 2 ^ Dr * ((b + 1) ^ k * Y) + 16 * u ^ k := by
    dsimp only [roundStateWeight, diagInitState]
    change (x.take (n - r)).length + (x.drop (n - r)).length + (List.replicate r false).length +
        (r + a) + (Nat.log 2 ((Cslib.BitString.enumList w).length + 1) +
          listMax List.length (Cslib.BitString.enumList w) + 1) ^ Dr +
        (listMax (fun v => (v.drop (r + a)).length) (Cslib.BitString.enumList w) + 1) ^ Dr * Y + 8
        ≤ _
    omega
  have h8Dr : 1 ≤ 8 ^ Dr := Nat.one_le_pow _ _ (by decide)
  have h2Dr : 1 ≤ 2 ^ Dr := Nat.one_le_pow _ _ (by decide)
  have hdist : (8 ^ Dr + 2 ^ Dr + 32) * (n + u ^ k + (b + 1) ^ k * Y) =
      (8 ^ Dr + 2 ^ Dr + 32) * n + 8 ^ Dr * u ^ k + 2 ^ Dr * u ^ k + 32 * u ^ k +
      8 ^ Dr * ((b + 1) ^ k * Y) + 2 ^ Dr * ((b + 1) ^ k * Y) + 32 * ((b + 1) ^ k * Y) := by ring
  have hn_le : n ≤ (8 ^ Dr + 2 ^ Dr + 32) * n := Nat.le_mul_of_pos_left n (by omega)
  rw [hdist]
  omega

private theorem diagInitB_le (Da Dr Dlog : ℕ) (J α β : ℕ → ℕ) (x : List Bool) :
    let k := Da + Dr + Dlog + 3
    let n := x.length; let a := α n; let b := β n; let u := a + b + 2
    let Y := (J n + 1) * (Nat.log 2 (J n + 1) + 1)
    let T := u * 2 ^ (a + b) * (n + u ^ k + (b + 1) ^ k * Y)
    diagInitB J α β x ≤ 1600 * T := by
  intro k n a b u Y T
  set r := dyadicBlockExp a b
  set w := r + a + b + 1
  have h1_u2 : 1 ≤ u * 2 ^ (a + b) := Nat.mul_pos (by omega) Nat.one_le_two_pow
  have hr_le : r ≤ u + 1 := dyadicBlockExp_le a b
  have hu_k : u ≤ u ^ k := Nat.le_self_pow (by omega) u
  have h1_uk : 1 ≤ u ^ k := Nat.one_le_pow _ _ (by omega)
  have hlogY_bk : Nat.log 2 (J n + 1) + 1 ≤ (b + 1) ^ k * Y :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left Y (Nat.one_le_pow _ _ (Nat.succ_pos b)))
  have h2w_succ : 2 ^ w + 1 ≤ 9 * (u * 2 ^ (a + b)) := by
    have h1 : 2 ^ w ≤ 8 * u * 2 ^ (a + b) := dyadicBlock_two_pow_w_le a b
    have hEq : 8 * u * 2 ^ (a + b) = 8 * (u * 2 ^ (a + b)) := by ring
    omega
  have hmax_all : listMax List.length (Cslib.BitString.enumList w) ≤ w :=
    listMax_le fun v hv => (Cslib.BitString.mem_enumList.mp hv).le
  have h2w_prod : ((Cslib.BitString.enumList w).length + 1) *
      (listMax List.length (Cslib.BitString.enumList w) + 1) ≤ 36 * T := by
    rw [Cslib.BitString.length_enumList]
    calc _ ≤ (9 * (u * 2 ^ (a + b))) * (4 * u ^ k) :=
          Nat.mul_le_mul h2w_succ (by clear * - hmax_all hr_le hu_k h1_uk; omega)
      _ = 36 * (u * 2 ^ (a + b) * u ^ k) := by ring
      _ ≤ 36 * T := Nat.mul_le_mul_left 36 (Nat.mul_le_mul_left _ (by omega))
  have hpos_len : (x.drop (n - r)).length ≤ r := by simp only [List.length_drop]; omega
  have hg_len : (x.take (n - r)).length ≤ n := by simp only [List.length_take]; omega
  have hs_len0 : (List.replicate r false).length = r := List.length_replicate
  have hT_ge : n + u ^ k + (b + 1) ^ k * Y ≤ T := Nat.le_mul_of_pos_left _ h1_u2
  have hsum_in : (x.take (n - r)).length + (x.drop (n - r)).length +
      (List.replicate r false).length + (r + a) + (Nat.log 2 (J n + 1) + 1) +
      ((Cslib.BitString.enumList w).length + 1) *
        (listMax List.length (Cslib.BitString.enumList w) + 1) + 8 ≤
      50 * T := by
    clear * - hg_len hpos_len hs_len0 hr_le hu_k h1_uk hlogY_bk hT_ge h2w_prod
    omega
  unfold diagInitB
  exact (Nat.mul_le_mul_left 32 hsum_in).trans_eq (by ring)

private theorem diagBranch_combine {IH X B M C T m : ℕ}
    (hIH : IH ≤ 2 * T) (hX : X ≤ 256 * m * M * T) (hB : B ≤ 1600 * T) (hT1 : 1 ≤ T)
    (hm : m ≤ 36) (hC : 256 * 36 * M + 256 * 256 ≤ 2 * C) :
    IH + (X + B + 1) ≤ (2 * C) * (T + 1) := by
  have hmM : 256 * m * M * T ≤ 256 * 36 * M * T :=
    Nat.mul_le_mul_right T (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 256 hm))
  have hCT : (256 * 36 * M + 256 * 256) * T ≤ (2 * C) * (T + 1) :=
    (Nat.mul_le_mul_right T hC).trans (Nat.mul_le_mul_left (2 * C) (Nat.le_succ T))
  have hsplit : (256 * 36 * M + 256 * 256) * T = 256 * 36 * M * T + 256 * 256 * T := by ring
  omega

private theorem adviceTimeDiagonal_branch_bounds (Da Dr Dlog : ℕ)
    (J α β : ℕ → ℕ) (x : List Bool) :
    let k := Da + Dr + Dlog + 3
    let C := 256 * 64 * (8 ^ Dr + 2 ^ Dr + 3 ^ Da + 32)
    let n := x.length; let a := α n; let b := β n; let r := dyadicBlockExp a b
    let u := a + b + 2; let w := r + a + b + 1
    let Y := (J n + 1) * (Nat.log 2 (J n + 1) + 1)
    let T := u * 2 ^ (a + b) * (n + u ^ k + (b + 1) ^ k * Y)
    let Z0 := roundStateWeight Dr (diagInitState J α β x)
    let B0 := diagInitB J α β x
    let I0 := u * 2 ^ (a + b) * (n + u ^ (Da + Dlog + 1) + J n)
    let H0 := n + u ^ (Dlog + 2)
    (I0 + H0) + ((∑ i ∈ Finset.range (2 ^ r),
        256 * ((Cslib.BitString.enumList w).length / 2 ^ i + 1) * Z0) + B0 + 1) ≤
      (2 * C) * (T + 1) ∧
    (I0 + H0) + (256 * ((Cslib.BitString.enumList w).length + 1) * Z0 + B0 + 1) ≤
      (2 * C) * (T + 1) := by
  intro k C n a b r u w Y T Z0 B0 I0 H0
  set M := 8 ^ Dr + 2 ^ Dr + 32
  have h1_u2 : 1 ≤ u * 2 ^ (a + b) := Nat.mul_pos (by omega) Nat.one_le_two_pow
  have h2w_le : 2 ^ w ≤ 8 * u * 2 ^ (a + b) := dyadicBlock_two_pow_w_le a b
  have h2w_succ : 2 ^ w + 1 ≤ 9 * (u * 2 ^ (a + b)) := by
    have hEq : 8 * u * 2 ^ (a + b) = 8 * (u * 2 ^ (a + b)) := by ring
    omega
  have hprod_T : (u * 2 ^ (a + b)) * Z0 ≤ M * T :=
    (Nat.mul_le_mul_left _ (diagInitZ_le Da Dr Dlog J α β x)).trans_eq (by dsimp only [T, M]; ring)
  have hscale_Z {m s : ℕ} (hs : s ≤ m * (u * 2 ^ (a + b))) :
      256 * s * Z0 ≤ 256 * m * M * T :=
    calc 256 * s * Z0 ≤ 256 * (m * (u * 2 ^ (a + b))) * Z0 :=
          Nat.mul_le_mul_right Z0 (Nat.mul_le_mul_left 256 hs)
      _ = 256 * m * ((u * 2 ^ (a + b)) * Z0) := by ring
      _ ≤ 256 * m * (M * T) := Nat.mul_le_mul_left _ hprod_T
      _ = 256 * m * M * T := by ring
  have hsum_T : ∑ i ∈ Finset.range (2 ^ r),
      256 * ((Cslib.BitString.enumList w).length / 2 ^ i + 1) * Z0 ≤ 256 * 24 * M * T := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine hscale_Z ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      Cslib.BitString.length_enumList]
    have hsd := Nat.sum_div_two_pow_le (2 ^ w) (2 ^ r)
    have h2r_le_2w : 2 ^ r ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    have h24 : 24 * (u * 2 ^ (a + b)) = 3 * (8 * u * 2 ^ (a + b)) := by ring
    omega
  have hQ_T : 256 * ((Cslib.BitString.enumList w).length + 1) * Z0 ≤ 256 * 9 * M * T := by
    rw [Cslib.BitString.length_enumList]
    exact hscale_Z h2w_succ
  have hJY_bk : J n ≤ (b + 1) ^ k * Y :=
    (by have : J n + 1 ≤ Y := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega : J n ≤ Y).trans
      (Nat.le_mul_of_pos_left Y (Nat.one_le_pow _ _ (Nat.succ_pos b)))
  have hIH : I0 + H0 ≤ 2 * T := by
    have h1 : I0 ≤ T := Nat.mul_le_mul_left _ (by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ u) (by omega : Da + Dlog + 1 ≤ k)
      omega)
    have h2 : H0 ≤ T := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ u) (by omega : Dlog + 2 ≤ k)
      exact (by omega : H0 ≤ n + u ^ k + (b + 1) ^ k * Y).trans (Nat.le_mul_of_pos_left _ h1_u2)
    exact (Nat.add_le_add h1 h2).trans_eq (by rw [two_mul])
  have hT1 : 1 ≤ T := Nat.mul_pos h1_u2 (by have := Nat.one_le_pow k u (by omega); omega)
  have hC : 256 * 36 * M + 256 * 256 ≤ 2 * C := by
    have h1 : 256 * 36 * M ≤ C := by
      have h3Da : 1 ≤ 3 ^ Da := Nat.one_le_pow _ _ (by decide)
      exact Nat.mul_le_mul (by decide) (by dsimp only [M]; omega)
    have h2 : 256 * 256 ≤ C := (by decide : 256 * 256 ≤ 256 * 64 * 32).trans
      (Nat.mul_le_mul_left (256 * 64) (Nat.le_add_left 32 _))
    exact (Nat.add_le_add h1 h2).trans_eq (by rw [two_mul])
  exact ⟨diagBranch_combine hIH hsum_T (diagInitB_le Da Dr Dlog J α β x) hT1 (by decide) hC,
    diagBranch_combine hIH hQ_T (diagInitB_le Da Dr Dlog J α β x) hT1 (by decide) hC⟩

/-! ### 3. Native `MultiTapeTM` complexity of `adviceTimeDiagonal` -/

private theorem computableInO_dyadicBlockExp {Dlog eDlog : ℕ}
    (hlog_deg : ComputableInDegree (Nat.log 2) encUnary encUnary Dlog eDlog)
    {α β : ℕ → ℕ}
    (hα : ComputableInOWithOutput (fun x : List Bool => α x.length) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length))
    (hβ : ComputableInOWithOutput (fun x : List Bool => β x.length) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length)) :
    ComputableInOWithOutput (fun x : List Bool => Nat.log 2 (α x.length + β x.length + 2) + 1)
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) ∧
    ComputableInOWithOutput (fun x : List Bool => dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
  have hab := (computableInO_unary_add.comp (hα.prod hβ)).weaken_same
    (T' := fun x => x.length + α x.length + β x.length) 4 fun _ => by omega
  have hab2 :=
    (computableInO_unary_add.comp (hab.prod (ComputableInOWithOutput.const 2))).weaken_same
      (T' := fun x => x.length + α x.length + β x.length) 4 fun _ => by
        enc_len [Function.comp_apply]
  have hr1 :
    ComputableInOWithOutput (fun x : List Bool => Nat.log 2 (α x.length + β x.length + 2) + 1)
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
    refine ((computableInO_unary_add.comp
      ((hlog_deg.inO.comp hab2).prod (ComputableInOWithOutput.const 1))).of_enc_eq
        fun _ => rfl).weaken_same
      (16 * 2 ^ Dlog + 16) fun x => ?_
    simp only [Function.comp_apply]
    set u := α x.length + β x.length + 2
    have h2D : 1 ≤ 2 ^ Dlog := Nat.one_le_pow _ _ (by decide)
    have hu1 : u ≤ u ^ (Dlog + 1) := Nat.le_self_pow (by omega) u
    have hpow : (u + 1) ^ Dlog ≤ 2 ^ Dlog * u ^ (Dlog + 1) :=
      ((Nat.pow_le_pow_left (by omega : u + 1 ≤ 2 * u) Dlog).trans_eq (mul_pow 2 u Dlog)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
    have hlog_le : Nat.log 2 u ≤ u := Nat.log_le_self 2 u
    have hdist : (16 * 2 ^ Dlog + 16) * (x.length + u ^ (Dlog + 1) + 1) =
        16 * (2 ^ Dlog * x.length) + 16 * (2 ^ Dlog * u ^ (Dlog + 1)) + 16 * 2 ^ Dlog +
        16 * x.length + 16 * u ^ (Dlog + 1) + 16 := by ring
    rw [hdist]
    enc_len [Function.comp_apply]
  refine ⟨hr1, ?_⟩
  have h2' := (computableInO_unary_add.comp (hr1.prod (ComputableInOWithOutput.const 1))).of_enc_eq
    (g := fun x : List Bool => dyadicBlockExp (α x.length) (β x.length))
    fun x => congrArg encUnary (by simp only [Function.comp_apply, dyadicBlockExp])
  exact h2'.weaken_same 8 fun x => by
    have hlog_le : Nat.log 2 (α x.length + β x.length + 2) ≤ α x.length + β x.length + 2 :=
      Nat.log_le_self 2 _
    have hu1 : α x.length + β x.length + 2 ≤ (α x.length + β x.length + 2) ^ (Dlog + 1) :=
      Nat.le_self_pow (by omega) _
    enc_len

private theorem computableInO_dyadicBlock_cond_and_cuts {Dlog : ℕ} {α β : ℕ → ℕ}
    (hr1 :
      ComputableInOWithOutput (fun x : List Bool => Nat.log 2 (α x.length + β x.length + 2) + 1)
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)))
    (hr : ComputableInOWithOutput (fun x : List Bool => dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))) :
    ComputableInOWithOutput
      (fun x : List Bool => decide (dyadicBlockExp (α x.length) (β x.length) ≤ x.length))
      encBits encBool
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) ∧
    ComputableInOWithOutput
      (fun x : List Bool => x.take (x.length - dyadicBlockExp (α x.length) (β x.length)))
      encBits encBits
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) ∧
    ComputableInOWithOutput
      (fun x : List Bool => x.drop (x.length - dyadicBlockExp (α x.length) (β x.length)))
      encBits encBits
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
  have hcond : ComputableInOWithOutput
      (fun x : List Bool => decide (dyadicBlockExp (α x.length) (β x.length) ≤ x.length))
      encBits encBool
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
    have hnotEmpty := ComputableInOWithOutput.not'
      ((ComputableInDegree.isEmpty (enc₁ := encBool) (enc := encBits)).inO_one.comp_linear
        ((ComputableInOWithOutput.id' (encMid := encBits)).bitsDrop' hr1))
    have hne := hnotEmpty.of_enc_eq (encC := encBool)
      (g := fun x : List Bool => decide (dyadicBlockExp (α x.length) (β x.length) ≤ x.length))
      fun x => by
        refine congrArg encBool ?_
        simp only [Function.comp_apply, dyadicBlockExp]
        cases h : (x.drop (Nat.log 2 (α x.length + β x.length + 2) + 1)).isEmpty
        · have hne' := List.isEmpty_eq_false_iff.mp h
          have hlt : Nat.log 2 (α x.length + β x.length + 2) + 1 < x.length := by
            by_contra hle
            exact hne' (List.drop_eq_nil_of_le (by omega))
          simp [show Nat.log 2 (α x.length + β x.length + 2) + 2 ≤ x.length by omega]
        · have hle := List.drop_eq_nil_iff.mp (List.isEmpty_iff.mp h)
          simp [show ¬ Nat.log 2 (α x.length + β x.length + 2) + 2 ≤ x.length by omega]
    exact hne.weaken_same 32 fun x => by
      have hlog := Nat.log_le_self 2 (α x.length + β x.length + 2)
      have hu1 : α x.length + β x.length + 2 ≤ (α x.length + β x.length + 2) ^ (Dlog + 1) :=
        Nat.le_self_pow (by omega) _
      enc_len
  have hnr : ComputableInOWithOutput
      (fun x : List Bool => x.length - dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
    have hlen :=
      (((ComputableInOWithOutput.id' (encMid := encBits)).bitsDrop' hr).bitsLengthUnary').of_enc_eq
        (encC := encUnary)
        (g := fun x : List Bool => x.length - dyadicBlockExp (α x.length) (β x.length))
        fun x => by simp
    exact hlen.weaken_same 16 fun x => by
      have hlog := dyadicBlockExp_le (α x.length) (β x.length)
      have hu1 : α x.length + β x.length + 2 ≤ (α x.length + β x.length + 2) ^ (Dlog + 1) :=
        Nat.le_self_pow (by omega) _
      enc_len
  refine ⟨hcond,
    ((ComputableInOWithOutput.id' (encMid := encBits)).bitsTake' hnr).weaken_same 16
      fun _ => by enc_len,
    ((ComputableInOWithOutput.id' (encMid := encBits)).bitsDrop' hnr).weaken_same 16
      fun _ => by enc_len⟩

private theorem computableInO_dyadicBlock_initState {Da Dlog : ℕ}
    (hall : ComputableInOWithOutput Cslib.BitString.enumList encUnary (encList encBits)
      (fun w => (w + 1) ^ Da * 2 ^ w) (fun w => (w + 1) ^ Da * 2 ^ w))
    {J α β : ℕ → ℕ} (hJ : TimeConstructible J)
    (hα : ComputableInOWithOutput (fun x : List Bool => α x.length) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length))
    (hβ : ComputableInOWithOutput (fun x : List Bool => β x.length) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length))
    (hr : ComputableInOWithOutput (fun x : List Bool => dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)))
    (hg : ComputableInOWithOutput
      (fun x : List Bool => x.take (x.length - dyadicBlockExp (α x.length) (β x.length)))
      encBits encBits
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)))
    (hpos : ComputableInOWithOutput
      (fun x : List Bool => x.drop (x.length - dyadicBlockExp (α x.length) (β x.length)))
      encBits encBits
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))) :
    ComputableInOWithOutput (diagInitState J α β) encBits encRoundState
      (fun x => (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
        (x.length + (α x.length + β x.length + 2) ^ (Da + Dlog + 1) + J x.length))
      (fun x => (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
        (x.length + (α x.length + β x.length + 2) ^ (Da + Dlog + 1) + J x.length)) := by
  have hr_bd (x : List Bool) :
      dyadicBlockExp (α x.length) (β x.length) ≤ α x.length + β x.length + 3 ∧
      α x.length + β x.length + 2 ≤ (α x.length + β x.length + 2) ^ (Dlog + 1) :=
    ⟨dyadicBlockExp_le _ _, Nat.le_self_pow (by omega) _⟩
  have hra := (computableInO_unary_add.comp (hr.prod hα)).weaken_same
    (T' := fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) 8 fun x => by
    have := hr_bd x
    omega
  have hw := (computableInO_unary_add.comp
    ((computableInO_unary_add.comp (hra.prod hβ)).prod
      (ComputableInOWithOutput.const 1))).weaken_same
    (T' := fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
    16 fun x => by
      have := hr_bd x
      enc_len [Function.comp_apply]
  have hallBits := (hall.comp hw).weaken_same
    (T' := fun x => x.length + (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
      (α x.length + β x.length + 2) ^ (Da + Dlog + 1)) (8 * 3 ^ Da + 8) fun x => by
    simp only [Function.comp_apply]
    set u := α x.length + β x.length + 2
    set M := u * 2 ^ (α x.length + β x.length) * u ^ (Da + Dlog + 1)
    have hr_le := dyadicBlockExp_le (α x.length) (β x.length)
    have hDlog_le : u ^ (Dlog + 1) ≤ M :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) Nat.one_le_two_pow))
    have hprod : (dyadicBlockExp (α x.length) (β x.length) + α x.length + β x.length + 1 + 1) ^ Da *
        2 ^ (dyadicBlockExp (α x.length) (β x.length) + α x.length + β x.length + 1) ≤
        (8 * 3 ^ Da) * M :=
      calc _ ≤ (3 ^ Da * u ^ Da) * (8 * u * 2 ^ (α x.length + β x.length)) :=
            Nat.mul_le_mul (pow_scale_le_of_pos (by decide) (by omega) le_rfl (by omega))
              (dyadicBlock_two_pow_w_le _ _)
        _ = (8 * 3 ^ Da) * (u * 2 ^ (α x.length + β x.length) * u ^ Da) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by omega) (by omega)))
    have h1 := Nat.mul_le_mul_right x.length (Nat.le_add_left 8 (8 * 3 ^ Da))
    have h2 : 8 * M + (8 * 3 ^ Da) * M = (8 * 3 ^ Da + 8) * M := by ring
    calc _ ≤ 8 * x.length + (8 * M + (8 * 3 ^ Da) * M) := by omega
      _ ≤ (8 * 3 ^ Da + 8) * x.length + (8 * 3 ^ Da + 8) * M + (8 * 3 ^ Da + 8) := by omega
      _ = (8 * 3 ^ Da + 8) * (x.length + M + 1) := by ring
  have h1 := encRoundState_mk_inO (encBlockParams_mk_inO hg hpos hra hJ.computableInO)
    ((ComputableInDegree.bitsReplicate false).inO_one.comp_linear hr) hallBits
    (ComputableInOWithOutput.const (encMid := encBool) false)
  refine (h1.of_enc_eq (g := diagInitState J α β) fun _ => rfl).weaken_same 16 fun x => ?_
  set u := α x.length + β x.length + 2
  have h1_le : 1 ≤ u * 2 ^ (α x.length + β x.length) := Nat.mul_pos (by omega) Nat.one_le_two_pow
  have hx_le := Nat.le_mul_of_pos_left x.length h1_le
  have hJ_le := Nat.le_mul_of_pos_left (J x.length) h1_le
  have hu_le : u ^ (Dlog + 1) ≤ u * 2 ^ (α x.length + β x.length) * u ^ (Da + Dlog + 1) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_left _ h1_le)
  have hdist : u * 2 ^ (α x.length + β x.length) * (x.length + u ^ (Da + Dlog + 1) + J x.length) =
      u * 2 ^ (α x.length + β x.length) * x.length +
      u * 2 ^ (α x.length + β x.length) * u ^ (Da + Dlog + 1) +
      u * 2 ^ (α x.length + β x.length) * J x.length := by ring
  enc_len

/-- **Native `MultiTapeTM` complexity of `adviceTimeDiagonal`**:
there is an absolute exponent `k` such that for any time-constructible clock `J` and any unary
bounds `α, β` computable within `O(n + α n + β n)`, `adviceTimeDiagonal J α β` runs in time and
space `O((α n + β n + 2) * 2 ^ (α n + β n) *
  (n + (α n + β n + 2) ^ k + (β n + 1) ^ k * ((J n + 1) * (log₂ (J n + 1) + 1))))`. -/
theorem exists_computableInO_adviceTimeDiagonal :
    ∃ k : ℕ, ∀ {J α β : ℕ → ℕ},
      TimeConstructible J →
      ComputableInOWithOutput (fun x : List Bool => α x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      ComputableInOWithOutput (fun x : List Bool => β x.length) encBits encUnary
        (fun x => x.length + α x.length + β x.length)
        (fun x => x.length + α x.length + β x.length) →
      ComputableInOWithOutput (adviceTimeDiagonal J α β) encBits encBool
        (fun x => (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
          (x.length + (α x.length + β x.length + 2) ^ k +
            (β x.length + 1) ^ k * ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1))))
        (fun x => (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
          (x.length + (α x.length + β x.length + 2) ^ k +
            (β x.length + 1) ^ k * ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1)))) := by
  obtain ⟨Da, hall⟩ := exists_computableInO_enumList
  obtain ⟨Dr, _, hiter_gen⟩ := exists_computableInO_dyadicBlockRun
  obtain ⟨Dlog, _, hlog_deg⟩ := ComputableInPolyTime.unary_log_two.exists_degree
  let k : ℕ := Da + Dr + Dlog + 3
  refine ⟨k, fun {J α β} hJ hα hβ => ?_⟩
  obtain ⟨hr1, hr⟩ := computableInO_dyadicBlockExp hlog_deg hα hβ
  obtain ⟨hcond, hg, hpos⟩ := computableInO_dyadicBlock_cond_and_cuts hr1 hr
  have hinit := computableInO_dyadicBlock_initState hall hJ hα hβ hr hg hpos
  have h2r :
    ComputableInOWithOutput (fun x : List Bool => 2 ^ dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 2))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 2)) := by
    refine (ComputableInOWithOutput.unary_two_pow.comp hr).mono 16 (fun x => ?_) fun x => ?_
    all_goals
      set u := α x.length + β x.length + 2
      have hlen2r : 2 ^ dyadicBlockExp (α x.length) (β x.length) ≤ 4 * u :=
        dyadicBlockLen_le (α x.length) (β x.length)
      have hr_le : dyadicBlockExp (α x.length) (β x.length) ≤ u + 1 := dyadicBlockExp_le _ _
      have hu1 : u ^ (Dlog + 1) ≤ u ^ (Dlog + 2) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      have hu2 : u ^ 2 ≤ u ^ (Dlog + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hprod : (dyadicBlockExp (α x.length) (β x.length) + 1) *
          2 ^ dyadicBlockExp (α x.length) (β x.length) ≤ 12 * u ^ 2 :=
        (Nat.mul_le_mul (by omega : _ ≤ 3 * u) hlen2r).trans_eq (by ring)
      have h2u : 4 * u ≤ 4 * u ^ (Dlog + 2) := Nat.mul_le_mul_left 4 (Nat.le_self_pow (by omega) u)
      omega
  let C : ℕ := 256 * 64 * (8 ^ Dr + 2 ^ Dr + 3 ^ Da + 32)
  have hbranch := (encRoundState_answer_inO.comp_linear
      (hiter_gen.comp (hinit.prod h2r))).mono (2 * C)
    (fun x => (adviceTimeDiagonal_branch_bounds Da Dr Dlog J α β x).1)
    (fun x => (adviceTimeDiagonal_branch_bounds Da Dr Dlog J α β x).2)
  refine ((hcond.ite hbranch (ComputableInOWithOutput.const false)).weaken_same 4
    fun x => ?_).of_enc_eq (g := adviceTimeDiagonal J α β) fun _ => rfl
  set u := α x.length + β x.length + 2
  have hpre_le : x.length + u ^ (Dlog + 1) ≤ u * 2 ^ (α x.length + β x.length) *
      (x.length + u ^ k +
        (β x.length + 1) ^ k * ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1))) :=
    (by have := Nat.pow_le_pow_right (by omega : 1 ≤ u) (by omega : Dlog + 1 ≤ k); omega :
      x.length + u ^ (Dlog + 1) ≤ _).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) Nat.one_le_two_pow))
  dsimp only [k] at hpre_le ⊢
  simp only [encBits_apply]
  split_ifs <;> omega

end Cslib.Complexity
