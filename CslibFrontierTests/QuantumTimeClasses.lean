/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Circuit.Quantum.PhaseOracle
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.BQP.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Constructible.TwoPow
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Padding.Tally
import CslibFrontier.Computability.Complexity.Classes.PostBQP
import CslibFrontier.Computability.Circuit.Quantum.RandomTag
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputPrefix
import CslibFrontierTests.BQPTensorContraction

/-! Nondeterministic, exact and postselected quantum time: circuits accepting with probability
strictly between `0` and `1`, exact circuits whose paths interfere, a postselected circuit that
accepts only after postselection, the classes they witness, and the containments applied to them.
-/

namespace CslibFrontierTests.QuantumTimeClasses

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Complexity.QuantumContraction Turing.MultiTapeTM
  CslibFrontierTests.BQPTensorContraction

/-- The encoding of the single instance of `Unit` as the empty word. -/
def encUnit : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩

/-- The family running the fixed gate codes `gs` on `n + k` qubits for inputs of length `n`. -/
def constFamily (k : ℕ) (hk : 0 < k) (gs : List GateCode)
    (hgs : ∀ g ∈ gs, ∀ n, g.WellFormed (n + k)) : UniformCircuitFamily where
  width n := n + k
  gates _ := gs
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := ComputableInPolyTime.const _
  le_width n := Nat.le_add_right n k
  width_pos n := by omega
  wellFormed n g hg := hgs g hg n

/-- Every `constFamily` is `t`-time uniform for every `t`: both its ancilla count and its gate list
are constant. -/
private theorem constFamily_isTimeUniform (k : ℕ) (hk : 0 < k) (gs : List GateCode)
    (hgs : ∀ g ∈ gs, ∀ n, g.WellFormed (n + k)) (t : ℕ → ℕ) :
    (constFamily k hk gs hgs).toCircuitFamily.IsTimeUniform t :=
  ⟨by simpa only [UniformCircuitFamily.toCircuitFamily, constFamily, Nat.add_sub_cancel_left] using
      const_mem_FTIME (encOut := encUnary) k t,
    const_mem_FTIME (encOut := encList encGateCode) gs t⟩

/-! ### Nonzero but not exact -/

/-- One Hadamard gate on qubit `0`. -/
def coin : UniformCircuitFamily :=
  constFamily 1 (by norm_num) [⟨true, 0, []⟩] fun g hg n => by
    obtain rfl := List.mem_singleton.mp hg
    simp [GateCode.WellFormed]

-- The coin accepts with probability `1 / 2`: positive, but neither `0` nor `1`.
theorem acceptProb_coin : coin.acceptProb [] = 1 / 2 := by
  change acceptProb 1 [⟨true, 0, []⟩] [] = 1 / 2
  rw [acceptProb_eq_acceptGap _ (by decide), show List.ofFn (inputState 1 []) = [false] by decide,
    show acceptGap [⟨true, 0, []⟩] [false] = 1 by decide]
  norm_num [hadamardCount]

example : 0 < coin.acceptProb [] ∧ coin.acceptProb [] ≠ 1 := by
  rw [acceptProb_coin]
  norm_num

-- Opposite phases on the two equally likely outputs cancel the return amplitude.
example : (Circuit.run (Circuit.ofCodes 1 (GateCode.phaseOracleCodes [⟨true, 0, []⟩] 0))
    (inputState 1 [])).ofLp (inputState 1 []) = 0 := by
  rw [Circuit.run_phaseOracleCodes_input (by decide) (by decide)]
  change 1 - 2 * (coin.acceptProb [] : ℂ) = 0
  rw [acceptProb_coin]
  norm_num

/-- The coin puts the instance into `NQTIME`. -/
theorem univ_mem_NQTIME : (Set.univ : Set Unit) ∈ NQTIME encUnit fun _ => 1 :=
  ⟨coin.toCircuitFamily, constFamily_isTimeUniform .., fun _ => by
    change _ ↔ 0 < coin.acceptProb []
    rw [acceptProb_coin]
    norm_num⟩

-- A fair coin has enough acceptance probability for NQP on the singleton universe.
example : (Set.univ : Set Unit) ∈ NQP encUnit :=
  NQP_eq_iUnion_NQTIME ▸ Set.mem_iUnion.mpr ⟨0, by simpa using univ_mem_NQTIME⟩

example : (Set.univ : Set Unit) ∈ ⋃ C, DTIME encUnit fun n =>
    2 ^ (C * (n + 2) / Nat.sqrt (Nat.log 2 (n + 2))) :=
  NQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two (T := fun n => n + 2)
    (fun n => max_le (by omega) (by omega))
    (show (Set.univ : Set Unit) ∈ NQTIME encUnit fun n => n + 2 from
      ⟨coin.toCircuitFamily, constFamily_isTimeUniform .., fun _ => by
        change _ ↔ 0 < coin.acceptProb []
        rw [acceptProb_coin]
        norm_num⟩)

/-! ### Exact -/

/-- Two Hadamard gates on qubit `0`, after a NOT gate when `flip` holds. Their paths interfere, so
the circuit accepts exactly when `flip` holds. -/
def twice (flip : Bool) : UniformCircuitFamily :=
  constFamily 1 (by norm_num)
    ((if flip then [⟨false, 0, []⟩] else []) ++ [⟨true, 0, []⟩, ⟨true, 0, []⟩]) fun g hg n => by
    cases flip <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      rcases hg with rfl | rfl | rfl <;> simp [GateCode.WellFormed]

-- From `|0⟩` the four accepting pairs of paths cancel; after the NOT gate they add up to `2 ^ 2`.
theorem acceptProb_twice_false : (twice false).acceptProb [] = 0 := by
  change acceptProb 1 [⟨true, 0, []⟩, ⟨true, 0, []⟩] [] = 0
  rw [acceptProb_eq_acceptGap _ (by decide), show List.ofFn (inputState 1 []) = [false] by decide,
    show acceptGap [⟨true, 0, []⟩, ⟨true, 0, []⟩] [false] = 0 by decide]
  norm_num

theorem acceptProb_twice_true : (twice true).acceptProb [] = 1 := by
  change acceptProb 1 [⟨false, 0, []⟩, ⟨true, 0, []⟩, ⟨true, 0, []⟩] [] = 1
  rw [acceptProb_eq_acceptGap _ (by decide), show List.ofFn (inputState 1 []) = [false] by decide,
    show acceptGap [⟨false, 0, []⟩, ⟨true, 0, []⟩, ⟨true, 0, []⟩] [false] = 4 by decide]
  norm_num [hadamardCount]

example : (∅ : Set Unit) ∈ EQTIME encUnit fun _ => 1 :=
  ⟨(twice false).toCircuitFamily, constFamily_isTimeUniform .., fun _ =>
    ⟨fun h => absurd h (Set.notMem_empty _), fun _ => acceptProb_twice_false⟩⟩

example : (Set.univ : Set Unit) ∈ EQTIME encUnit fun _ => 1 :=
  ⟨(twice true).toCircuitFamily, constFamily_isTimeUniform .., fun _ =>
    ⟨fun _ => acceptProb_twice_true, fun h => absurd (Set.mem_univ _) h⟩⟩

/-- Deciding the first bit takes no gates, exactly. -/
theorem firstBit_mem_EQTIME (t : ℕ → ℕ) : FirstBit ∈ EQTIME encBits t := by
  refine ⟨readFirst.toCircuitFamily, isTimeUniform_readFirst t,
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [UniformCircuitFamily.toCircuitFamily_acceptProb, encBits_apply, acceptProb_readFirst]
    simp only [show x.headD false = true from hx, ite_true]
  · rw [UniformCircuitFamily.toCircuitFamily_acceptProb, encBits_apply, acceptProb_readFirst]
    simp only [show x.headD false = false from Bool.eq_false_iff.mpr hx, Bool.false_eq_true,
      ite_false]

example : FirstBit ∈ NQTIME encBits fun _ => 0 :=
  EQTIME_subset_NQTIME _ (firstBit_mem_EQTIME _)

-- Non-constant witness in `NQP`: `FirstBit` separates YES `[true]` from NO `[false]` and `[]`.
example :
    [true] ∈ FirstBit ∧ [false] ∉ FirstBit ∧ ([] : List Bool) ∉ FirstBit ∧
    readFirst.acceptProb [true] = 1 ∧ readFirst.acceptProb [false] = 0 ∧
    FirstBit ∈ NQP encBits ∧ FirstBit ∈ coCeqP encBits := by
  have hNQP : FirstBit ∈ NQP encBits :=
    NQP_eq_iUnion_NQTIME ▸ Set.mem_iUnion.mpr ⟨0, EQTIME_subset_NQTIME _ (firstBit_mem_EQTIME _)⟩
  exact ⟨rfl, by simp [FirstBit], by simp [FirstBit],
    by simp [acceptProb_readFirst], by simp [acceptProb_readFirst],
    hNQP, NQP_eq_coCeqP ▸ hNQP⟩

example : FirstBit ∈ ⋃ C, DTIME encBits fun n =>
    2 ^ (C * (n + 2) / Nat.sqrt (Nat.log 2 (n + 2))) :=
  EQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two (T := fun n => n + 2)
    (fun n => max_le (by omega) (by omega)) (firstBit_mem_EQTIME _)

/-! ### Postselection -/

/-- The gate codes of `postselect`: two fair coins on qubits `2` and `3`, and their conjunction
written into qubits `0` and `1`. -/
def postselectCodes : List GateCode :=
  [⟨true, 2, []⟩, ⟨true, 3, []⟩, ⟨false, 0, [2, 3]⟩, ⟨false, 1, [2, 3]⟩]

/-- Two fair coins whose conjunction is written into qubits `0` and `1`: qubit `0` reads `1` with
probability `1 / 4`, but always once qubit `1` reads `1`. -/
def postselect : UniformCircuitFamily :=
  constFamily 4 (by norm_num) postselectCodes fun g hg n => by
    simp only [postselectCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [GateCode.WellFormed]

theorem onesProb_postselect (S : List ℕ) :
    postselect.onesProb S [] =
      (onesGap S postselectCodes [false, false, false, false] : ℝ) / 4 := by
  change onesProb 4 postselectCodes S [] = _
  rw [onesProb_eq_onesGap _ (by decide),
    show List.ofFn (inputState 4 []) = [false, false, false, false] by decide,
    show hadamardCount postselectCodes = 2 by decide]
  norm_num

-- Without postselection the circuit rejects: it accepts with probability `1 / 4`.
example : postselect.acceptProb [] = 1 / 4 := by
  rw [UniformCircuitFamily.acceptProb_eq_onesProb, onesProb_postselect,
    show onesGap [0] postselectCodes [false, false, false, false] = 1 by decide]
  norm_num

-- Qubit `1` reads `1` with probability `1 / 4`, and then so does qubit `0`.
theorem onesProb_postselect_one : postselect.onesProb [1] [] = 1 / 4 := by
  rw [onesProb_postselect, show onesGap [1] postselectCodes [false, false, false, false] = 1 by
    decide]
  norm_num

theorem postselectedAcceptProb_postselect : postselect.postselectedAcceptProb [] = 1 := by
  rw [UniformCircuitFamily.postselectedAcceptProb, onesProb_postselect_one, onesProb_postselect,
    show onesGap [0, 1] postselectCodes [false, false, false, false] = 1 by decide]
  norm_num

-- The simulator computes both projected gaps.
example : gapValue [0, 1] postselectCodes [false, false, false, false] = 1 := by
  rw [gapValue_eq _ (by decide)]
  decide
example : gapValue [1] postselectCodes [false, false, false, false] = 1 := by
  rw [gapValue_eq _ (by decide)]
  decide

/-- Postselection puts the instance into `PostBQTIME`. -/
theorem univ_mem_PostBQTIME (t : ℕ → ℕ) : (Set.univ : Set Unit) ∈ PostBQTIME encUnit t := by
  refine ⟨postselect.toCircuitFamily, constFamily_isTimeUniform ..,
    fun _ => ⟨?_, fun _ => ?_, fun h => absurd (Set.mem_univ _) h⟩⟩
  · change 0 < postselect.onesProb [1] []
    rw [onesProb_postselect_one]
    norm_num
  · change 2 / 3 ≤ postselect.postselectedAcceptProb []
    rw [postselectedAcceptProb_postselect]
    norm_num

example : (Set.univ : Set Unit) ∈ ⋃ C, DTIME encUnit fun n =>
    2 ^ (C * (n + 2) / Nat.sqrt (Nat.log 2 (n + 2))) :=
  PostBQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two (T := fun n => n + 2)
    (fun n => max_le (by omega) (by omega)) (univ_mem_PostBQTIME _)

-- With no payload and an empty circuit, selecting the copied decision selects exactly the true tag.
example : (constFamily 1 (by decide) [] (by simp)).randomTag.postselectedAcceptProb [] = 1 := by
  let F := constFamily 1 (by decide) [] (by simp)
  have h (b : Bool) : F.acceptProb [b] = if b then 1 else 0 := by
    change acceptProb 2 [] [b] = _
    rw [acceptProb_eq_acceptGap _ (by simp)]
    cases b <;> norm_num [hadamardCount, acceptGap_nil, inputState]
  change F.randomTag.postselectedAcceptProb [] = 1
  rw [UniformCircuitFamily.postselectedAcceptProb, UniformCircuitFamily.jointProb_randomTag,
    UniformCircuitFamily.onesProb_randomTag, h, h]
  norm_num

example : (Set.univ : Set Unit) ∈ PP encUnit :=
  PostBQP_subset_PP (Set.mem_iUnion.mpr ⟨0, univ_mem_PostBQTIME _⟩)

/-- Gate codes on `n + 3` qubits: a fair coin on wire `1`, a copy of input wire `0` onto ancilla
wire `2`, clearing wire `0`, and writing the conjunction of wires `1` and `2` back to wire `0`.
On a 1-bit input `[b]`, wire `0` becomes `b ∧ c` while postselection wire `1` holds `c`. -/
private def postselectBitCodes : List GateCode :=
  [⟨true, 1, []⟩, ⟨false, 2, [0]⟩, ⟨false, 0, [2]⟩, ⟨false, 0, [1, 2]⟩]

/-- Concrete 1-input-bit postselecting circuit deciding `{true} : Set Bool` under `encBool`:
without postselection `[true]` accepts with probability `1 / 2` (below `2 / 3`), while conditioned
on postselection wire `1` reading `1` (probability `1 / 2` on both inputs), `[true]` accepts with
probability `1` and `[false]` with probability `0`. -/
private def postselectBit : UniformCircuitFamily :=
  constFamily 3 (by norm_num) postselectBitCodes fun g hg n => by
    simp only [postselectBitCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [GateCode.WellFormed]

private theorem onesProb_postselectBit (S : List ℕ) (b : Bool) :
    postselectBit.onesProb S [b] =
      (onesGap S postselectBitCodes [b, false, false, false] : ℝ) / 2 := by
  change onesProb 4 postselectBitCodes S [b] = _
  rw [onesProb_eq_onesGap _ (by decide),
    show List.ofFn (inputState 4 [b]) = [b, false, false, false] by cases b <;> decide,
    show hadamardCount postselectBitCodes = 1 by decide]
  norm_num

private theorem acceptProb_postselectBit_true : postselectBit.acceptProb [true] = 1 / 2 := by
  rw [UniformCircuitFamily.acceptProb_eq_onesProb, onesProb_postselectBit,
    show onesGap [0] postselectBitCodes [true, false, false, false] = 1 by decide]
  norm_num

private theorem acceptProb_postselectBit_false : postselectBit.acceptProb [false] = 0 := by
  rw [UniformCircuitFamily.acceptProb_eq_onesProb, onesProb_postselectBit,
    show onesGap [0] postselectBitCodes [false, false, false, false] = 0 by decide]
  norm_num

private theorem onesProb_postselectBit_one (b : Bool) :
    postselectBit.onesProb [1] [b] = 1 / 2 := by
  rw [onesProb_postselectBit]
  cases b
  · rw [show onesGap [1] postselectBitCodes [false, false, false, false] = 1 by decide]
    norm_num
  · rw [show onesGap [1] postselectBitCodes [true, false, false, false] = 1 by decide]
    norm_num

private theorem postselectedAcceptProb_postselectBit_true :
    postselectBit.postselectedAcceptProb [true] = 1 := by
  rw [UniformCircuitFamily.postselectedAcceptProb, onesProb_postselectBit_one,
    onesProb_postselectBit,
    show onesGap [0, 1] postselectBitCodes [true, false, false, false] = 1 by decide]
  norm_num

private theorem postselectedAcceptProb_postselectBit_false :
    postselectBit.postselectedAcceptProb [false] = 0 := by
  rw [UniformCircuitFamily.postselectedAcceptProb, onesProb_postselectBit_one,
    onesProb_postselectBit,
    show onesGap [0, 1] postselectBitCodes [false, false, false, false] = 0 by decide]
  norm_num

/-- `postselectBit` witnesses `{true} ∈ PostBQTIME encBool t` non-vacuously on both YES (`true`)
and NO (`false`) inputs. -/
private theorem singletonTrue_mem_PostBQTIME (t : ℕ → ℕ) :
    ({true} : Set Bool) ∈ PostBQTIME encBool t := by
  refine ⟨postselectBit.toCircuitFamily, constFamily_isTimeUniform ..,
    fun b => ?_⟩
  cases b with
  | false =>
    refine ⟨?_, fun h => by simp at h, fun _ => ?_⟩
    · rw [UniformCircuitFamily.toCircuitFamily_onesProb, encBool_apply, onesProb_postselectBit_one]
      norm_num
    · rw [UniformCircuitFamily.toCircuitFamily_postselectedAcceptProb, encBool_apply,
        postselectedAcceptProb_postselectBit_false]
      norm_num
  | true =>
    refine ⟨?_, fun _ => ?_, fun h => by simp at h⟩
    · rw [UniformCircuitFamily.toCircuitFamily_onesProb, encBool_apply, onesProb_postselectBit_one]
      norm_num
    · rw [UniformCircuitFamily.toCircuitFamily_postselectedAcceptProb, encBool_apply,
        postselectedAcceptProb_postselectBit_true]
      norm_num

-- Non-constant 1-input-bit witnesses for `PostBQTIME`, `PostBQP`, `PP`, `NQP`, and the DTIME
-- simulation, exercising both YES (`true`) and NO (`false`) inputs.
example :
    true ∈ ({true} : Set Bool) ∧ false ∉ ({true} : Set Bool) ∧
    postselectBit.acceptProb [true] = 1 / 2 ∧ postselectBit.acceptProb [false] = 0 ∧
    postselectBit.postselectedAcceptProb [true] = 1 ∧
    postselectBit.postselectedAcceptProb [false] = 0 ∧
    ({true} : Set Bool) ∈ PostBQTIME encBool (fun _ => 1) ∧
    ({true} : Set Bool) ∈ PostBQP encBool ∧
    ({true} : Set Bool) ∈ PP encBool ∧
    ({true} : Set Bool) ∈ NQP encBool ∧
    ({true} : Set Bool) ∈ ⋃ C, DTIME encBool fun n =>
      2 ^ (C * (n + 2) / Nat.sqrt (Nat.log 2 (n + 2))) := by
  have hPostBQP : ({true} : Set Bool) ∈ PostBQP encBool :=
    Set.mem_iUnion.mpr ⟨0, singletonTrue_mem_PostBQTIME _⟩
  have hNQP : ({true} : Set Bool) ∈ NQP encBool := ⟨postselectBit, fun b => by
    cases b
    · rw [encBool_apply, acceptProb_postselectBit_false]; simp
    · rw [encBool_apply, acceptProb_postselectBit_true]; norm_num⟩
  exact ⟨rfl, by simp, acceptProb_postselectBit_true, acceptProb_postselectBit_false,
    postselectedAcceptProb_postselectBit_true, postselectedAcceptProb_postselectBit_false,
    singletonTrue_mem_PostBQTIME _, hPostBQP, PostBQP_subset_PP hPostBQP, hNQP,
    PostBQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two (T := fun n => n + 2)
      (fun n => max_le (by omega) (by omega)) (singletonTrue_mem_PostBQTIME _)⟩

/-! ### Non-collapse at `t = 0` -/

private theorem onesProb_of_width_le {w₁ w₂ : ℕ} (hle : w₁ ≤ w₂) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed w₁) {S : List ℕ} (hS : ∀ j ∈ S, j < w₁) (u : List Bool) :
    onesProb w₂ gs S u = onesProb w₁ gs S u := by
  have h0 : 0 + w₁ ≤ w₂ := by omega
  have hmap : Circuit.ofCodes w₂ gs = Circuit.mapWires (blockEmb 0 h0) (Circuit.ofCodes w₁ gs) := by
    have h := Circuit.ofCodes_map_shift h0 hgs
    rwa [show GateCode.shift 0 = id from funext GateCode.shift_zero, List.map_id] at h
  have hmem (y : Fin w₂ → Bool) : y ∈ onesAt w₂ S ↔ y ∘ blockEmb 0 h0 ∈ onesAt w₁ S := by
    simp only [mem_onesAt_iff]
    refine ⟨fun h j hj => ⟨hS j hj, ?_⟩, fun h j hj => ⟨by have := hS j hj; omega, ?_⟩⟩
    · have hj2 : j < w₂ := by have := hS j hj; omega
      simpa [readBit_of_lt _ (hS j hj), readBit_of_lt _ hj2, blockEmb] using (h j hj).2
    · have hj2 : j < w₂ := by have := hS j hj; omega
      simpa [readBit_of_lt _ (hS j hj), readBit_of_lt _ hj2, blockEmb] using (h j hj).2
  have hsum {w : ℕ} (f : (Fin w → Bool) → ℝ) :
      ∑ y ∈ onesAt w S, f y = ∑ y : Fin w → Bool, if y ∈ onesAt w S then f y else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcomp : inputState w₂ u ∘ blockEmb 0 h0 = inputState w₁ u :=
    funext fun i => by simp [inputState, blockEmb]
  rw [onesProb, onesProb, Circuit.run, Circuit.run, hmap]
  conv_lhs => rw [← glue_self (blockEmb 0 h0) (inputState w₂ u)]
  rw [← embedState_ket, Circuit.eval_mapWires_embedState, hcomp, measureProb, measureProb,
    hsum, hsum]
  refine (Finset.sum_congr rfl fun y _ => ?_).trans
    (sum_agreeOff_comp (blockEmb 0 h0) (inputState w₂ u) fun z =>
      if z ∈ onesAt w₁ S then
        ‖(Circuit.eval (Circuit.ofCodes w₁ gs) (ket (inputState w₁ u))).ofLp z‖ ^ 2
      else 0)
  rw [embedState_apply, if_congr (hmem y) rfl rfl]
  split_ifs <;> simp

private theorem exists_const_onesProb_of_isTimeUniform_zero {F : CircuitFamily}
    (hF : F.IsTimeUniform fun _ => 0) :
    ∃ N, ∀ n, N ≤ n → ∀ S : List ℕ, (∀ j ∈ S, j < 2) →
      F.onesProb S (encUnary n) = F.onesProb S (encUnary N) := by
  obtain ⟨_, c₂, _, k, State, _, tm, htm⟩ := hF.2
  have hgates : ∀ n, c₂ ≤ n → F.gates n = F.gates c₂ := by
    intro n hn
    have hsplit : encUnary n = encUnary c₂ ++ List.replicate (n - c₂) true := by
      simp [encUnary_apply, show c₂ + (n - c₂) = n by omega]
    have hm := matches_runFrom_append tm (encUnary c₂) (List.replicate (n - c₂) true) (t := c₂)
      (by simp [encUnary_apply])
    have hout {m : ℕ} :
        (tm.runFrom (tm.initCfg (encUnary m)) c₂).output = encList encGateCode (F.gates m) := by
      obtain ⟨⟨u, hu, ho⟩, ht, -⟩ := htm m
      simp only [mul_zero, zero_add] at ht
      have hct := runsInTime_iff_halted.mp ht
      rcases le_total u c₂ with huc | hcu
      · rw [tm.runFrom_eq_of_halt _ huc hu, ho]
      · rw [← ho, tm.runFrom_eq_of_halt _ hcu hct]
    apply (encList encGateCode).injective
    rw [← hout, ← hout, hsplit]
    exact hm.output.symm
  let m := max (F.width c₂) 2
  refine ⟨max c₂ m, fun n hn S hS => ?_⟩
  have heval : ∀ r, max c₂ m ≤ r →
      F.onesProb S (encUnary r) = onesProb m (F.gates c₂) S (List.replicate m true) := by
    intro r hr
    have hmr : m ≤ F.width r := (le_max_right c₂ m |>.trans hr).trans (F.le_width r)
    rw [CircuitFamily.onesProb, encUnary_apply, List.length_replicate,
      hgates r ((le_max_left c₂ m).trans hr),
      onesProb_of_width_le hmr (fun g hg => (F.wellFormed c₂ g hg).mono (le_max_left _ _))
        (fun j hj => (hS j hj).trans_le (le_max_right _ _)),
      onesProb, onesProb, Circuit.run, Circuit.run]
    congr 3
    funext i
    simp [inputState, i.isLt, lt_of_lt_of_le i.isLt ((le_max_right c₂ m).trans hr)]
  rw [heval n hn, heval _ le_rfl]

private theorem even_mem_P_encUnary : {n : ℕ | Even n} ∈ P encUnary := by
  refine ⟨fun n => !n.bits.headD false, ?_, fun n => ?_⟩
  · have hbits : ComputableInPolyTime Nat.bits encUnary encBits :=
      (ComputableInPolyTime.of_eq (f := encNat) (encIn := encNat) (encOut := encBits)
        fun _ => rfl).comp ComputableInPolyTime.unary_to_binary
    fun_prop
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp [← two_mul, Nat.bit0_bits k hk]
    · simp

-- Unary parity is in `P encUnary`, yet excluded from all four zero-time quantum classes.
example :
    ¬ P encUnary ⊆ BQTIME encUnary (fun _ => 0) ∧
    ¬ P encUnary ⊆ NQTIME encUnary (fun _ => 0) ∧
    ¬ P encUnary ⊆ EQTIME encUnary (fun _ => 0) ∧
    ¬ P encUnary ⊆ PostBQTIME encUnary (fun _ => 0) := by
  have not_BQ : {n : ℕ | Even n} ∉ BQTIME encUnary (fun _ => 0) := by
    rintro ⟨F, hF, hacc⟩
    obtain ⟨N, hN⟩ := exists_const_onesProb_of_isTimeUniform_zero hF
    have h0 := hN (2 * N) (by omega) [0] (by simp)
    have h1 := hN (2 * N + 1) (by omega) [0] (by simp)
    have he := (hacc (2 * N)).1 ⟨N, by omega⟩
    have ho := (hacc (2 * N + 1)).2 (by simp [Nat.even_iff])
    rw [CircuitFamily.acceptProb_eq_onesProb] at he ho
    linarith
  refine ⟨fun h => not_BQ (h even_mem_P_encUnary), ?_,
    fun h => not_BQ (EQTIME_subset_BQTIME _ (h even_mem_P_encUnary)), ?_⟩
  · intro h
    obtain ⟨F, hF, hacc⟩ := h even_mem_P_encUnary
    obtain ⟨N, hN⟩ := exists_const_onesProb_of_isTimeUniform_zero hF
    have h0 := hN (2 * N) (by omega) [0] (by simp)
    have h1 := hN (2 * N + 1) (by omega) [0] (by simp)
    have he : 0 < F.acceptProb (encUnary (2 * N)) := (hacc (2 * N)).mp ⟨N, by omega⟩
    have ho : ¬ 0 < F.acceptProb (encUnary (2 * N + 1)) :=
      mt (hacc (2 * N + 1)).mpr (by simp [Nat.even_iff])
    rw [CircuitFamily.acceptProb_eq_onesProb] at he ho
    exact ho (by linarith)
  · intro h
    obtain ⟨F, hF, hacc⟩ := h even_mem_P_encUnary
    obtain ⟨N, hN⟩ := exists_const_onesProb_of_isTimeUniform_zero hF
    have hp (r : ℕ) (hr : N ≤ r) :
        F.postselectedAcceptProb (encUnary r) = F.postselectedAcceptProb (encUnary N) := by
      rw [CircuitFamily.postselectedAcceptProb, CircuitFamily.postselectedAcceptProb,
        hN r hr [0, 1] (by simp), hN r hr [1] (by simp)]
    have he := (hacc (2 * N)).2.1 ⟨N, by omega⟩
    have ho := (hacc (2 * N + 1)).2.2 (by simp [Nat.even_iff])
    rw [hp (2 * N) (by omega)] at he
    rw [hp (2 * N + 1) (by omega)] at ho
    linarith

/-! ### Super-polynomial uniformity and non-collapse of `BQTIME` into `BQP` -/

/-- A circuit family whose width grows exponentially (`n + 2 ^ n`) with an empty gate list. -/
private def expWidthFamily : CircuitFamily where
  width n := n + 2 ^ n
  gates _ := []
  le_width n := Nat.le_add_right n (2 ^ n)
  width_pos n := by positivity
  wellFormed _ _ h := nomatch h

-- `expWidthFamily` is `((n + 1) * 2 ^ n)`-time uniform, yet its width function is not
-- polynomial-time computable, so `IsTimeUniform` genuinely exceeds `UniformCircuitFamily`.
example :
    expWidthFamily.IsTimeUniform (fun n => (n + 1) * 2 ^ n) ∧
    ¬ ComputableInPolyTime expWidthFamily.width encUnary encUnary := by
  constructor
  · refine ⟨?_, const_mem_FTIME (encOut := encList encGateCode) [] _⟩
    obtain ⟨c, hcomp, -⟩ := ComputableInOWithOutput.unary_two_pow
    refine ⟨c, c, fun n => c * (2 ^ n + 1), ?_⟩
    have heq : (fun n : ℕ => expWidthFamily.width n - n) = (2 ^ ·) :=
      funext fun n => Nat.add_sub_cancel_left n (2 ^ n)
    rw [heq]
    exact hcomp.mono (fun n => by simp [encUnary_apply, Nat.mul_add])
      (fun n => by simp [encUnary_apply])
  · rintro ⟨t, _, ht, -, hcomp⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (PolynomiallyBounded.eventually_lt_two_pow ht)
    have hlen := hcomp.length_le N
    simp only [expWidthFamily, encUnary_apply, List.length_replicate] at hlen
    have hlt := hN N le_rfl
    omega

private theorem acceptProb_flipBit (n : ℕ) (flip : Bool) :
    acceptProb (n + 1) (if flip then [⟨false, 0, []⟩] else []) (encUnary n) =
      if (flip != decide (0 < n)) then 1 else 0 := by
  rw [acceptProb_eq_onesProb]
  have hwf : ∀ g ∈ (if flip then ([⟨false, 0, []⟩] : List GateCode) else []),
      g.WellFormed 1 := by
    cases flip <;> simp [GateCode.WellFormed]
  rw [onesProb_of_width_le (w₁ := 1) (w₂ := n + 1) (by omega) hwf (by simp)]
  have hin : List.ofFn (inputState 1 (encUnary n)) = [decide (0 < n)] := by
    cases n with
    | zero => decide
    | succ m =>
      simp only [List.ofFn_succ, List.ofFn_zero, inputState, encUnary_apply, Fin.val_zero,
        List.getD_eq_getElem?_getD, List.replicate_succ, List.getElem?_cons_zero, Option.getD_some,
        Nat.succ_pos, decide_true]
  rw [onesProb_eq_onesGap _ hwf, hin]
  cases flip <;> cases decide (0 < n) <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, bne_self_eq_false, bne_iff_ne, ne_eq,
      not_false_eq_true]
  · rw [show onesGap [0] [] [false] = 0 by decide]; norm_num [hadamardCount]
  · rw [show onesGap [0] [] [true] = 1 by decide]; norm_num [hadamardCount]
  · rw [show onesGap [0] [⟨false, 0, []⟩] [false] = 1 by decide]; norm_num [hadamardCount]
  · rw [show onesGap [0] [⟨false, 0, []⟩] [true] = 0 by decide]; norm_num [hadamardCount]

private theorem DTIME_encUnary_subset_EQTIME {t : ℕ → ℕ}
    (ht : ∀ d, ∀ᶠ n in Filter.atTop, (n + 1) ^ d ≤ t n) :
    DTIME encUnary t ⊆ EQTIME encUnary t := by
  intro A hA
  have hind := computableInO_indicator_of_mem_DTIME hA
  have hpos_poly : ComputableInPolyTime (fun n : ℕ => decide (0 < n)) encUnary encBool := by
    have hhead : ComputableInPolyTime (fun l : List Bool => l.headD false) encBits encBool := by
      fun_prop
    have henc : ComputableInPolyTime encUnary encUnary encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have heq : (fun n : ℕ => (encUnary n).headD false) = (fun n => decide (0 < n)) := by
      funext n
      cases n <;> simp [encUnary_apply, List.headD, List.replicate_succ]
    exact heq ▸ hhead.comp henc
  obtain ⟨Tpos, Spos, hTpos, hSpos, hposO⟩ := hpos_poly.exists_computableInO
  obtain ⟨c₁, d₁, h₁⟩ := hTpos.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hSpos.exists_le
  have hpos_le : ∀ᶠ n in Filter.atTop, max (Tpos n) (Spos n) ≤ (c₁ + c₂ + 1) * t n := by
    filter_upwards [ht (max d₁ d₂)] with n hn
    have hp1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
    have hp2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    have h1' : Tpos n ≤ c₁ * t n :=
      (by simpa [encUnary_apply] using h₁ n : Tpos n ≤ c₁ * (n + 1) ^ d₁).trans
        (Nat.mul_le_mul_left c₁ (hp1.trans hn))
    have h2' : Spos n ≤ c₂ * t n :=
      (by simpa [encUnary_apply] using h₂ n : Spos n ≤ c₂ * (n + 1) ^ d₂).trans
        (Nat.mul_le_mul_left c₂ (hp2.trans hn))
    rw [max_le_iff]
    constructor <;> nlinarith
  obtain ⟨Kpos, hKpos⟩ := Nat.exists_le_mul_add_of_eventually_le hpos_le
  have hpos_t : ComputableInOWithOutput (fun n : ℕ => decide (0 < n)) encUnary encBool t t :=
    hposO.mono (Kpos * (c₁ + c₂ + 1) + Kpos + 1)
      (fun n => by have := (le_max_left _ _).trans (hKpos n); nlinarith)
      (fun n => by have := (le_max_right _ _).trans (hKpos n); nlinarith)
  have hpair : ComputableInOWithOutput (fun n : ℕ => (indicator A n, decide (0 < n)))
      encUnary (encProd encBool encBool) t t :=
    (hind.prod hpos_t).mono 2
      (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
      (fun n => by simp only [encUnary_apply, List.length_replicate]; omega)
  let gateMap : Bool × Bool → List GateCode :=
    fun p => if (p.1 != p.2) then [⟨false, 0, []⟩] else []
  have hmap_poly :
      ComputableInPolyTime gateMap (encProd encBool encBool) (encList encGateCode) := by
    have h1 : ComputableInPolyTime (fun p : Bool × Bool => p.1 != p.2)
        (encProd encBool encBool) encBool := by fun_prop
    exact ComputableInPolyTime.ite h1 (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
  obtain ⟨Tm, Sm, _, _, hmO⟩ := hmap_poly.exists_computableInO
  let M := max (max (Tm (false, false)) (Tm (false, true)))
      (max (Tm (true, false)) (Tm (true, true))) +
    max (max (Sm (false, false)) (Sm (false, true)))
      (max (Sm (true, false)) (Sm (true, true)))
  have hgatesO : ComputableInOWithOutput (gateMap ∘ fun n => (indicator A n, decide (0 < n)))
      encUnary (encList encGateCode) t t := by
    refine (hmO.comp hpair).mono (M + 1) (fun n => ?_) (fun n => ?_)
    · have hle : Tm (indicator A n, decide (0 < n)) ≤ M := by
        cases indicator A n <;> cases decide (0 < n) <;> dsimp only [M] <;> omega
      nlinarith
    · have hle : Sm (indicator A n, decide (0 < n)) ≤ M := by
        cases indicator A n <;> cases decide (0 < n) <;> dsimp only [M] <;> omega
      nlinarith
  let F : CircuitFamily :=
    { width := fun n => n + 1
      gates := fun n => gateMap (indicator A n, decide (0 < n))
      le_width := fun n => Nat.le_add_right n 1
      width_pos := fun n => Nat.succ_pos n
      wellFormed := fun n g hg => by
        dsimp only [gateMap] at hg
        split_ifs at hg
        · obtain rfl := List.mem_singleton.mp hg
          simp [GateCode.WellFormed]
        · exact nomatch hg }
  refine ⟨F, ⟨?_, ?_⟩, fun n => ?_⟩
  · simpa only [F, Nat.add_sub_cancel_left] using const_mem_FTIME (encOut := encUnary) 1 t
  · obtain ⟨c, hc, -⟩ := hgatesO
    refine ⟨c, c, fun n => c * (t n + 1), ?_⟩
    exact hc.mono (fun n => by simp [encUnary_apply, Nat.mul_add])
      (fun n => by simp [encUnary_apply])
  · rw [CircuitFamily.acceptProb, encUnary_apply, List.length_replicate]
    dsimp only [F, gateMap]
    rw [← encUnary_apply, acceptProb_flipBit]
    have hxor : ((indicator A n != decide (0 < n)) != decide (0 < n)) = indicator A n := by
      cases indicator A n <;> cases decide (0 < n) <;> rfl
    rw [hxor]
    constructor <;> intro hn <;> simp [indicator, hn]

-- Genuine class-level non-collapse: for `t n = (n + 1) ^ 5 * (2 ^ (2 ^ (2 ^ n)) + 1) ^ 3`,
-- neither `EQTIME encUnary t` nor `BQTIME encUnary t` is contained in `BQP encUnary`.
theorem eqtime_and_bqtime_not_subset_BQP :
    ∃ t : ℕ → ℕ,
      ¬ EQTIME encUnary t ⊆ BQP encUnary ∧
      ¬ BQTIME encUnary t ⊆ BQP encUnary := by
  let J : ℕ → ℕ := fun n => 2 ^ (2 ^ (2 ^ n))
  let t : ℕ → ℕ := fun n => (n + 1) ^ 5 * (J n + 1) ^ 3
  have hJ : TimeConstructible J := by
    simpa [J] using timeConstructible_two_pow_two_pow.two_pow_div (k := 1) one_pos
  let B : Set (List Bool) := {x | timeDiagonal J x = true}
  let A : Set ℕ := {n | n.bits.dropLast ∈ B}
  have hpoly_t (d : ℕ) : ∀ᶠ n in Filter.atTop, (n + 1) ^ d ≤ t n := by
    filter_upwards [PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => (n + 1) ^ d) (by fun_prop)] with n hn
    have h2 : 2 ^ n ≤ J n := (Nat.le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt Nat.lt_two_pow_self))
    have hJle : J n ≤ t n := (Nat.le_succ _).trans ((Nat.le_self_pow (by norm_num) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos n))))
    omega
  have hA_EQ : A ∈ EQTIME encUnary t := by
    refine DTIME_encUnary_subset_EQTIME hpoly_t ?_
    have hdrop : ComputableInPolyTime (fun n : ℕ => n.bits.dropLast) encUnary encBits := by
      have _ : ComputableInPolyTime Nat.bits encUnary encBits :=
        (ComputableInPolyTime.of_eq (f := encNat) (encIn := encNat) (encOut := encBits)
          fun _ => rfl).comp ComputableInPolyTime.unary_to_binary
      exact (funext fun n => by simp only [List.tail_reverse, List.reverse_reverse] :
        (fun n : ℕ => n.bits.reverse.tail.reverse) = fun n => n.bits.dropLast) ▸ (by fun_prop)
    obtain ⟨Td, _, hTd, _, hdO⟩ := hdrop.exists_computableInO
    obtain ⟨cd, dd, hdd⟩ := hTd.exists_le
    have hTd_le : ∀ᶠ n in Filter.atTop, Td n + t n.bits.dropLast.length ≤ (cd + 1) * t n := by
      filter_upwards [hpoly_t dd] with n hn
      have hlen : n.bits.dropLast.length ≤ n := by
        have h1 : n.bits.length ≤ n := Nat.size_eq_bits_len n ▸ Nat.size_le_self n
        have h2 : n.bits.dropLast.length ≤ n.bits.length := by simp
        omega
      have ht_mono : t n.bits.dropLast.length ≤ t n := by
        dsimp only [t, J]
        gcongr
      have hTd_n : Td n ≤ cd * t n := (by simpa [encUnary_apply] using hdd n :
        Td n ≤ cd * (n + 1) ^ dd).trans (Nat.mul_le_mul_left cd hn)
      nlinarith
    obtain ⟨C, hC⟩ := Nat.exists_le_mul_add_of_eventually_le hTd_le
    refine preimage_mem_DTIME (C := C * (cd + 1) + C) (setOf_timeDiagonal_mem_DTIME hJ) hdO
      fun n => ?_
    have := hC n
    simp only [encBits_apply, encUnary_apply, List.length_replicate]
    change Td n + t n.bits.dropLast.length ≤ _
    nlinarith
  have hA_not_BQP : A ∉ BQP encUnary := by
    intro hBQP
    obtain ⟨k, hk⟩ := mem_EXP_iff.mp (PSPACE_subset_EXP (BQP_subset_PSPACE hBQP))
    have hcode_unary : ComputableInOWithOutput tallyCode encBits encUnary
        (fun u => 2 ^ (u.length + 1)) (fun u => 2 ^ (u.length + 1)) := by
      have hcode_nat : ComputableInOWithOutput tallyCode encBits encNat
          (fun u => u.length) (fun u => u.length) :=
        ((((ComputableInOWithOutput.of_eq (f := id) (encIn := encBits) (encMid := encBits)
            fun _ => rfl).append (ComputableInOWithOutput.const (encIn := encBits)
              (encMid := encBits) [true]) (encOut := encBits) (g := fun u => u ++ [true])
            fun _ => rfl).of_enc_eq (encC := encNat) (g := tallyCode) fun u => by
              simpa [encNat_apply, encBits_apply] using bits_tallyCode u)).mono 2
          (fun _ => by simp only [encBits_apply]; omega)
          (fun _ => by simp only [encBits_apply]; omega)
      refine (ComputableInOWithOutput.natToUnary.comp hcode_nat).mono 2 (fun u => ?_) (fun u => ?_)
      all_goals
        have h1 := tallyCode_lt u
        have h2 : u.length ≤ 2 ^ (u.length + 1) := (Nat.le_of_lt u.length.lt_two_pow_self).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
        omega
    have hB_exp : B ∈ DTIME encBits (fun m => 2 ^ (2 ^ (m + 1)) ^ (k + 1)) := by
      rw [show B = tallyCode ⁻¹' A from Set.ext fun u => by simp [A, bits_tallyCode]]
      refine preimage_mem_DTIME (C := 2) (DTIME_mono_of_eventually_le (Filter.eventually_atTop.mpr
        ⟨1, fun n hn => Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right hn (by omega : k ≤ k + 1))⟩) hk) hcode_unary fun u => ?_
      simp only [encUnary_apply, encBits_apply, List.length_replicate]
      have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2)
        (Nat.pow_le_pow_left (tallyCode_lt u).le (k + 1))
      have hbase : 2 ^ (u.length + 1) ≤ 2 ^ (2 ^ (u.length + 1)) ^ (k + 1) :=
        (Nat.le_of_lt Nat.lt_two_pow_self).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (Nat.succ_ne_zero k) _))
      omega
    refine setOf_timeDiagonal_notMem_DTIME (f := fun m => 2 ^ (2 ^ (m + 1)) ^ (k + 1)) (J := J)
      (fun c => ?_) hB_exp
    filter_upwards [PolynomiallyBounded.eventually_lt_two_pow
      (f := fun m => (m + 1) * (k + 1) + (2 * c + 1)) (by fun_prop)] with m hm
    set X := (m + 1) * (k + 1)
    have hpow_eq : (2 ^ (m + 1)) ^ (k + 1) = 2 ^ X := (pow_mul 2 (m + 1) (k + 1)).symm
    have hexp : 2 ^ X + 2 * c ≤ 2 ^ (2 ^ m) :=
      ((Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos X)) _).trans_eq
        (by ring : 2 ^ X + 2 ^ X * (2 * c) = 2 ^ X * (2 * c + 1))).trans
        (((Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)).trans_eq
          (pow_add 2 X (2 * c + 1)).symm).trans (Nat.pow_le_pow_right (by norm_num) hm.le))
    calc c * 2 ^ (2 ^ (m + 1)) ^ (k + 1) + c
        ≤ c * 2 ^ (2 ^ X) + c * 2 ^ (2 ^ X) :=
          hpow_eq ▸ Nat.add_le_add_left (Nat.le_mul_of_pos_right c (Nat.two_pow_pos _)) _
      _ = (2 * c) * 2 ^ (2 ^ X) := by ring
      _ ≤ 2 ^ (2 * c) * 2 ^ (2 ^ X) := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = 2 ^ (2 ^ X + 2 * c) := by rw [← pow_add, Nat.add_comm]
      _ ≤ 2 ^ (2 ^ (2 ^ m)) := Nat.pow_le_pow_right (by norm_num) hexp
  exact ⟨t, fun h => hA_not_BQP (h hA_EQ), fun h => hA_not_BQP (h (EQTIME_subset_BQTIME t hA_EQ))⟩

end CslibFrontierTests.QuantumTimeClasses
