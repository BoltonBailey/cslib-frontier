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
import Mathlib.Tactic.Positivity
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
  simp only [adviceTimeDiagonal, decide_eq_true_eq, Nat.not_le.mpr h, ↓reduceIte]

/-- On the empty input `[]`, `adviceTimeDiagonal J α β []` evaluates to `false` since
`dyadicBlockExp (α 0) (β 0) ≥ 2`. -/
@[simp] theorem adviceTimeDiagonal_nil (J α β : ℕ → ℕ) :
    adviceTimeDiagonal J α β [] = false :=
  adviceTimeDiagonal_eq_false_of_lt (by simp [dyadicBlockExp])

/-- `adviceTimeDiagonal J α β x` depends on `J`, `α`, and `β` only at `x.length`. -/
theorem adviceTimeDiagonal_congr {J J' α α' β β' : ℕ → ℕ} {x : List Bool}
    (hJ : J x.length = J' x.length) (hα : α x.length = α' x.length)
    (hβ : β x.length = β' x.length) :
    adviceTimeDiagonal J α β x = adviceTimeDiagonal J' α' β' x := by
  simp only [adviceTimeDiagonal, hJ, hα, hβ]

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
  set r := dyadicBlockExp (α x.length) (β x.length)
  have hpos : (x.drop (x.length - r)).length = r := by grind
  unfold adviceTimeDiagonal
  simp only [r, decide_eq_true h, ↓reduceIte]
  refine (dyadicRoundStep_iterate_eq_greedyMinorityRun
    ⟨x.take (x.length - r), x.drop (x.length - r), r + α x.length, J x.length⟩
    (List.replicate r false) (Cslib.BitString.enumList (r + α x.length + β x.length + 1)) false
    (2 ^ r)).2 (Cslib.BitString.lsbValue (x.drop (x.length - r)))
    (by simpa only [hpos] using Cslib.BitString.lsbValue_lt (x.drop (x.length - r))) fun i hi => ?_
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · have hv := (Cslib.BitString.iterate_increment r i hi).1
    rw [heq] at hv
    exact hv.symm
  · subst heq
    simpa only [hpos] using Cslib.BitString.iterate_increment_lsbValue (x.drop (x.length - r))

/-! ### 2. Shared enumeration, arithmetic, and state-initialization bounds -/

private theorem exists_computableInO_enumList :
    ∃ D : ℕ, ComputableInOWithOutput Cslib.BitString.enumList encUnary (encList encBits)
      (fun w => (w + 1) ^ D * 2 ^ w) (fun w => (w + 1) ^ D * 2 ^ w) := by
  obtain ⟨D, hmasks⟩ := computableInO_allMasks
  have hcomp := (hmasks.comp ComputableInOWithOutput.unaryToNat).of_enc_eq
    (g := Cslib.BitString.enumList) fun w => congrArg (encList encBits) (by
      dsimp only [Function.comp_apply]
      rw [allMasks_eq]
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simpa only [List.getElem_map, List.getElem_range, Cslib.BitString.enumList_eq_ofFn,
        List.getElem_ofFn] using
        (Cslib.BitString.lowBits_eq_ofFn_equivFin_symm w ⟨i, by simpa using hi⟩).symm)
  refine ⟨D + 1, hcomp.weaken_same 1 fun w => ?_⟩
  set P := (w + 1) ^ D * 2 ^ w
  have hP : 0 < P := by positivity
  have hcomm : 2 ^ w * (w + 1) ^ D = P := mul_comm ..
  have hsucc : (w + 1) ^ (D + 1) * 2 ^ w = (w + 1) * P := by
    rw [pow_succ]
    ring
  nlinarith [Nat.zero_le w]

private theorem computableInO_unary_add :
    ComputableInOWithOutput (fun p : ℕ × ℕ => p.1 + p.2) (encProd encUnary encUnary) encUnary
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) :=
  ((ComputableInDegree.fst encUnary encUnary).unaryAdd
    (ComputableInDegree.snd encUnary encUnary) le_rfl le_rfl).inO_one.weaken_same 4 fun p => by
    enc_len

private theorem dyadicBlockExp_le (a b : ℕ) : dyadicBlockExp a b ≤ a + b + 3 :=
  Nat.succ_le_succ (Nat.log_lt_self 2 (Nat.succ_ne_zero _))

private theorem dyadicBlock_two_pow_w_le (a b : ℕ) :
    2 ^ (dyadicBlockExp a b + a + b + 1) ≤ 8 * (a + b + 2) * 2 ^ (a + b) := by
  have h : 2 ^ dyadicBlockExp a b ≤ 4 * (a + b + 2) := dyadicBlockLen_le a b
  rw [show dyadicBlockExp a b + a + b + 1 = dyadicBlockExp a b + (a + b) + 1 by omega,
    pow_succ, pow_add]
  nlinarith [Nat.mul_le_mul_right (2 ^ (a + b)) h]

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
    have h2w : 2 ≤ 2 ^ w :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt : 2 ^ w + 1 < 2 ^ (w + 1) := by
      rw [pow_succ 2 w]
      omega
    exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hlt)
  have hmax_all : listMax List.length (Cslib.BitString.enumList w) ≤ w :=
    listMax_le fun v hv => (Cslib.BitString.mem_enumList.mp hv).le
  have hdrop_all :
      listMax (fun v => (v.drop (r + a)).length) (Cslib.BitString.enumList w) ≤ b + 1 :=
    listMax_le fun v hv => by
      have := Cslib.BitString.mem_enumList.mp hv
      grind
  have hW_bound : (Nat.log 2 ((Cslib.BitString.enumList w).length + 1) +
      listMax List.length (Cslib.BitString.enumList w) + 1) ^ Dr ≤ 8 ^ Dr * u ^ k := by
    calc _ ≤ (8 * u) ^ Dr := Nat.pow_le_pow_left (by omega) Dr
      _ = 8 ^ Dr * u ^ Dr := mul_pow ..
      _ ≤ 8 ^ Dr * u ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hB_bound :
      (listMax (fun v => (v.drop (r + a)).length) (Cslib.BitString.enumList w) + 1) ^ Dr * Y ≤
        2 ^ Dr * ((b + 1) ^ k * Y) := by
    calc _ ≤ (2 * (b + 1)) ^ Dr * Y :=
          Nat.mul_le_mul_right Y (Nat.pow_le_pow_left (by omega) Dr)
      _ = 2 ^ Dr * ((b + 1) ^ Dr * Y) := by
        rw [mul_pow]
        ring
      _ ≤ 2 ^ Dr * ((b + 1) ^ k * Y) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right Y (Nat.pow_le_pow_right (by omega) (by omega)))
  have hu_k : u ≤ u ^ k := Nat.le_self_pow (by omega) u
  have hpos_len : (x.drop (n - r)).length ≤ r := by grind
  have hg_len : (x.take (n - r)).length ≤ n := List.length_take_le' ..
  have hu_def : u = a + b + 2 := rfl
  rw [show diagInitState J α β x =
    ⟨⟨x.take (n - r), x.drop (n - r), r + a, J n⟩,
      List.replicate r false, Cslib.BitString.enumList w, false⟩ from rfl]
  dsimp only [roundStateWeight]
  rw [List.length_replicate, show (J n + 1) * (Nat.log 2 (J n + 1) + 1) = Y from rfl]
  nlinarith [Nat.zero_le (8 ^ Dr), Nat.zero_le (2 ^ Dr), Nat.zero_le (8 ^ Dr * n),
    Nat.zero_le (2 ^ Dr * n), Nat.zero_le (8 ^ Dr * ((b + 1) ^ k * Y)),
    Nat.zero_le (2 ^ Dr * u ^ k), Nat.zero_le ((b + 1) ^ k * Y)]

private theorem diagInitB_le (Da Dr Dlog : ℕ) (J α β : ℕ → ℕ) (x : List Bool) :
    let k := Da + Dr + Dlog + 3
    let n := x.length; let a := α n; let b := β n; let u := a + b + 2
    let Y := (J n + 1) * (Nat.log 2 (J n + 1) + 1)
    let T := u * 2 ^ (a + b) * (n + u ^ k + (b + 1) ^ k * Y)
    diagInitB J α β x ≤ 1600 * T := by
  intro k n a b u Y T
  set r := dyadicBlockExp a b
  set w := r + a + b + 1
  have h1_u2 : 0 < u * 2 ^ (a + b) := by positivity
  have hr_le : r ≤ u + 1 := dyadicBlockExp_le a b
  have hu_k : u ≤ u ^ k := Nat.le_self_pow (by omega) u
  have hlogY_bk : Nat.log 2 (J n + 1) + 1 ≤ (b + 1) ^ k * Y := by
    have h1 : 0 < (b + 1) ^ k := by positivity
    have h2 : Nat.log 2 (J n + 1) + 1 ≤ Y := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    nlinarith
  have h2w_succ : 2 ^ w + 1 ≤ 9 * (u * 2 ^ (a + b)) := by
    have h1 : 2 ^ w ≤ 8 * u * 2 ^ (a + b) := dyadicBlock_two_pow_w_le a b
    linarith
  have hmax_all : listMax List.length (Cslib.BitString.enumList w) ≤ w :=
    listMax_le fun v hv => (Cslib.BitString.mem_enumList.mp hv).le
  have h2w_prod : ((Cslib.BitString.enumList w).length + 1) *
      (listMax List.length (Cslib.BitString.enumList w) + 1) ≤ 36 * T := by
    rw [Cslib.BitString.length_enumList]
    calc _ ≤ (9 * (u * 2 ^ (a + b))) * (4 * u ^ k) :=
          Nat.mul_le_mul h2w_succ (by omega)
      _ = 36 * (u * 2 ^ (a + b) * u ^ k) := by ring
      _ ≤ 36 * T := by
        dsimp only [T]
        gcongr
        omega
  have hpos_len : (x.drop (n - r)).length ≤ r := by grind
  have hg_len : (x.take (n - r)).length ≤ n := List.length_take_le' ..
  have hT_ge : n + u ^ k + (b + 1) ^ k * Y ≤ T := Nat.le_mul_of_pos_left _ h1_u2
  change 32 * ((x.take (n - r)).length + (x.drop (n - r)).length +
    (List.replicate r false).length + (r + a) + (Nat.log 2 (J n + 1) + 1) +
    ((Cslib.BitString.enumList w).length + 1) *
      (listMax List.length (Cslib.BitString.enumList w) + 1) + 8) ≤ 1600 * T
  rw [List.length_replicate]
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
  have h1_u2 : 0 < u * 2 ^ (a + b) := by positivity
  have h2w_le : 2 ^ w ≤ 8 * u * 2 ^ (a + b) := dyadicBlock_two_pow_w_le a b
  have hZ0 := diagInitZ_le Da Dr Dlog J α β x
  have hscale_Z {m s : ℕ} (hs : s ≤ m * (u * 2 ^ (a + b))) :
      256 * s * Z0 ≤ 256 * m * M * T := by
    calc 256 * s * Z0
        ≤ 256 * (m * (u * 2 ^ (a + b))) * (M * (n + u ^ k + (b + 1) ^ k * Y)) := by gcongr
      _ = 256 * m * M * T := by
        dsimp only [T]
        ring
  have hsum_T : ∑ i ∈ Finset.range (2 ^ r),
      256 * ((Cslib.BitString.enumList w).length / 2 ^ i + 1) * Z0 ≤ 256 * 24 * M * T := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine hscale_Z ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      Cslib.BitString.length_enumList]
    have hsd := Cslib.ForMathlib.Nat.sum_div_two_pow_le (2 ^ w) (2 ^ r)
    have h2r_le_2w : 2 ^ r ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    linarith
  have hQ_T : 256 * ((Cslib.BitString.enumList w).length + 1) * Z0 ≤ 256 * 9 * M * T := by
    rw [Cslib.BitString.length_enumList]
    exact hscale_Z (by linarith)
  have hIH : I0 + H0 ≤ 2 * T := by
    have h1 : u ^ (Da + Dlog + 1) ≤ u ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : u ^ (Dlog + 2) ≤ u ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : J n ≤ (b + 1) ^ k * Y := by
      have hbk : 0 < (b + 1) ^ k := by positivity
      have hJY : J n + 1 ≤ Y := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      nlinarith
    have hI : I0 ≤ T := by
      dsimp only [I0, T]
      gcongr
    have hH : H0 ≤ T := (by
      dsimp only [H0]
      omega : H0 ≤ n + u ^ k + (b + 1) ^ k * Y).trans (Nat.le_mul_of_pos_left _ h1_u2)
    omega
  have hcomb {X m : ℕ} (hX : X ≤ 256 * m * M * T) (hm : m ≤ 36) :
      (I0 + H0) + (X + B0 + 1) ≤ (2 * C) * (T + 1) := by
    have hB0 : B0 ≤ 1600 * T := diagInitB_le Da Dr Dlog J α β x
    have hT1 : 0 < T := by positivity
    have hC : 256 * 36 * M + 256 * 256 ≤ 2 * C := by
      dsimp only [C, M]
      linarith [Nat.zero_le (8 ^ Dr), Nat.zero_le (2 ^ Dr), Nat.zero_le (3 ^ Da)]
    have hmM : 256 * m * M * T ≤ 256 * 36 * M * T := by gcongr
    nlinarith
  exact ⟨hcomb hsum_T (by decide), hcomb hQ_T (by decide)⟩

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
    ComputableInOWithOutput (fun x : List Bool => dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) := by
  have hab := (computableInO_unary_add.comp (hα.prod hβ)).weaken_same
    (T' := fun x => x.length + α x.length + β x.length) 4 fun _ => by omega
  have hab2 := ComputableInOWithOutput.unarySucc'.comp_linear
    (ComputableInOWithOutput.unarySucc'.comp_linear hab)
  have hr := (ComputableInOWithOutput.unarySucc'.comp_linear
    (ComputableInOWithOutput.unarySucc'.comp_linear (hlog_deg.inO.comp hab2))).of_enc_eq
    (g := fun x : List Bool => dyadicBlockExp (α x.length) (β x.length)) fun _ => rfl
  refine hr.weaken_same (2 ^ Dlog + 2) fun x => ?_
  set u := α x.length + β x.length + 2
  have hpow : (u + 1) ^ Dlog ≤ 2 ^ Dlog * u ^ (Dlog + 1) := by
    calc (u + 1) ^ Dlog ≤ (2 * u) ^ Dlog := Nat.pow_le_pow_left (by omega) Dlog
      _ = 2 ^ Dlog * u ^ Dlog := mul_pow ..
      _ ≤ 2 ^ Dlog * u ^ (Dlog + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have hu1 : u ≤ u ^ (Dlog + 1) := Nat.le_self_pow (by omega) u
  have hu_def : u = α x.length + β x.length + 2 := rfl
  simp only [Function.comp_apply, encUnary_apply, List.length_replicate]
  change x.length + α x.length + β x.length + (u + 1) ^ Dlog ≤ _
  nlinarith [Nat.zero_le (2 ^ Dlog), Nat.zero_le (2 ^ Dlog * x.length)]

private theorem computableInO_dyadicBlock_cond_and_cuts {Dlog : ℕ} {α β : ℕ → ℕ}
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
  have hcond :=
    ((((ComputableInDegree.isEmpty (enc₁ := encBool) (enc := encBits)).inO_one.comp_linear
      ((ComputableInOWithOutput.id' (encMid := encBits)).bitsDrop'
        (ComputableInOWithOutput.unaryPred'.comp_linear hr))).not').of_enc_eq
      (encC := encBool)
      (g := fun x : List Bool => decide (dyadicBlockExp (α x.length) (β x.length) ≤ x.length))
      fun x => congrArg encBool (by
        simp only [Function.comp_apply, dyadicBlockExp]
        cases h : (x.drop (Nat.log 2 (α x.length + β x.length + 2) + 2 - 1)).isEmpty
        · rw [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff] at h
          exact decide_eq_true (by omega)
        · rw [List.isEmpty_iff, List.drop_eq_nil_iff] at h
          exact decide_eq_false (by omega))).weaken_same
      (T' := fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) 2 fun _ => by enc_len
  have hnr :=
    ((((ComputableInOWithOutput.id' (encMid := encBits)).bitsDrop' hr).bitsLengthUnary').of_enc_eq
      (encC := encUnary)
      (g := fun x : List Bool => x.length - dyadicBlockExp (α x.length) (β x.length))
      fun _ => by simp).weaken_same
      (T' := fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) 2 fun _ => by enc_len
  exact ⟨hcond,
    ((ComputableInOWithOutput.id' (encMid := encBits)).bitsTake' hnr).weaken_same 2
      fun _ => by enc_len,
    ((ComputableInOWithOutput.id' (encMid := encBits)).bitsDrop' hnr).weaken_same 2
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
  have hw := (ComputableInOWithOutput.unarySucc'.comp_linear
    (computableInO_unary_add.comp (hra.prod hβ))).weaken_same
    (T' := fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 1)) 8 fun x => by
    have := hr_bd x
    simp only [Function.comp_apply]
    omega
  have hallBits := (hall.comp hw).weaken_same
    (T' := fun x => x.length + (α x.length + β x.length + 2) * 2 ^ (α x.length + β x.length) *
      (α x.length + β x.length + 2) ^ (Da + Dlog + 1)) (8 * 3 ^ Da + 8) fun x => by
    simp only [Function.comp_apply]
    set u := α x.length + β x.length + 2
    set M := u * 2 ^ (α x.length + β x.length) * u ^ (Da + Dlog + 1)
    have hr_le := dyadicBlockExp_le (α x.length) (β x.length)
    have hDlog_le : u ^ (Dlog + 1) ≤ M :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hprod : (dyadicBlockExp (α x.length) (β x.length) + α x.length + β x.length + 1 + 1) ^ Da *
        2 ^ (dyadicBlockExp (α x.length) (β x.length) + α x.length + β x.length + 1) ≤
        (8 * 3 ^ Da) * M := by
      calc _ ≤ (3 ^ Da * u ^ Da) * (8 * u * 2 ^ (α x.length + β x.length)) :=
            Nat.mul_le_mul (pow_scale_le_of_pos (by decide) (by omega) le_rfl (by omega))
              (dyadicBlock_two_pow_w_le _ _)
        _ = (8 * 3 ^ Da) * (u * 2 ^ (α x.length + β x.length) * u ^ Da) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by omega) (by omega)))
    nlinarith [Nat.zero_le (3 ^ Da), Nat.zero_le (3 ^ Da * x.length)]
  have h1 := encRoundState_mk_inO (encBlockParams_mk_inO hg hpos hra hJ.computableInO)
    ((ComputableInDegree.bitsReplicate false).inO_one.comp_linear hr) hallBits
    (ComputableInOWithOutput.const (encMid := encBool) false)
  refine (h1.of_enc_eq (g := diagInitState J α β) fun _ => rfl).weaken_same 16 fun x => ?_
  set u := α x.length + β x.length + 2
  set F := u * 2 ^ (α x.length + β x.length)
  have h1_le : 0 < F := by positivity
  have hx_le := Nat.le_mul_of_pos_left x.length h1_le
  have hJ_le := Nat.le_mul_of_pos_left (J x.length) h1_le
  have hu_le : u ^ (Dlog + 1) ≤ F * u ^ (Da + Dlog + 1) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_left _ h1_le)
  have hdist : F * (x.length + u ^ (Da + Dlog + 1) + J x.length) =
      F * x.length + F * u ^ (Da + Dlog + 1) + F * J x.length := by ring
  simp only [encBits_apply]
  omega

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
  have hr := computableInO_dyadicBlockExp hlog_deg hα hβ
  obtain ⟨hcond, hg, hpos⟩ := computableInO_dyadicBlock_cond_and_cuts hr
  have hinit := computableInO_dyadicBlock_initState hall hJ hα hβ hr hg hpos
  have h2r :
    ComputableInOWithOutput (fun x : List Bool => 2 ^ dyadicBlockExp (α x.length) (β x.length))
      encBits encUnary
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 2))
      (fun x => x.length + (α x.length + β x.length + 2) ^ (Dlog + 2)) := by
    have hbd (x : List Bool) :
        x.length + (α x.length + β x.length + 2) ^ (Dlog + 1) +
          (dyadicBlockExp (α x.length) (β x.length) + 1) *
            2 ^ dyadicBlockExp (α x.length) (β x.length) ≤
        16 * (x.length + (α x.length + β x.length + 2) ^ (Dlog + 2) + 1) := by
      set u := α x.length + β x.length + 2
      have h1 : 2 ^ dyadicBlockExp (α x.length) (β x.length) ≤ 4 * u := dyadicBlockLen_le _ _
      have h2 : dyadicBlockExp (α x.length) (β x.length) ≤ u + 1 := dyadicBlockExp_le _ _
      have h3 : u ^ (Dlog + 1) ≤ u ^ (Dlog + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : u ^ 2 ≤ u ^ (Dlog + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : (dyadicBlockExp (α x.length) (β x.length) + 1) *
          2 ^ dyadicBlockExp (α x.length) (β x.length) ≤ 12 * u ^ 2 :=
        (Nat.mul_le_mul (by omega : dyadicBlockExp (α x.length) (β x.length) + 1 ≤ 3 * u)
          h1).trans_eq (by ring)
      omega
    exact (ComputableInOWithOutput.unary_two_pow.comp hr).mono 16 hbd fun x =>
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _).trans (hbd x)
  let C : ℕ := 256 * 64 * (8 ^ Dr + 2 ^ Dr + 3 ^ Da + 32)
  have hbranch := (encRoundState_answer_inO.comp_linear
      (hiter_gen.comp (hinit.prod h2r))).mono (2 * C)
    (fun x => (adviceTimeDiagonal_branch_bounds Da Dr Dlog J α β x).1)
    (fun x => (adviceTimeDiagonal_branch_bounds Da Dr Dlog J α β x).2)
  refine ((hcond.ite hbranch (ComputableInOWithOutput.const false)).weaken_same 4
    fun x => ?_).of_enc_eq (g := adviceTimeDiagonal J α β) fun _ => rfl
  set u := α x.length + β x.length + 2
  set F := u * 2 ^ (α x.length + β x.length)
  have hu : u ^ (Dlog + 1) ≤ u ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hpre : x.length + u ^ (Dlog + 1) ≤
      F * (x.length + u ^ k +
        (β x.length + 1) ^ k * ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1))) :=
    (by omega : x.length + u ^ (Dlog + 1) ≤ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  dsimp only [k] at hpre ⊢
  simp only [encBits_apply]
  split_ifs <;> omega

end Cslib.Complexity
