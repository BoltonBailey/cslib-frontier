/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Complexity.Classes.BQP.TensorContraction
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-! Quantum circuits by tensor contraction: the bipartition and admissibility of the network of a
circuit, the value the simulator computes on small circuits, a member of `BQTIME`, and the class
containment applied to it. -/

namespace CslibFrontierTests.BQPTensorContraction

open Cslib Cslib.Quantum Cslib.Quantum.PathNetwork Cslib.Complexity
  Cslib.Complexity.QuantumContraction Turing.MultiTapeTM

/-! ### The bipartition -/

-- A Hadamard gate copied by a CNOT: every edge joins a row to a column.
example :
    (network (-1 : ℤ) [0] [false, false] [⟨true, 1, []⟩, ⟨false, 0, [1]⟩]).2.IsRowsFirstBipartite
      (network (-1 : ℤ) [0] [false, false] [⟨true, 1, []⟩, ⟨false, 0, [1]⟩]).1 := by decide

example :
    (network (-1 : ℤ) [0] [false, false] [⟨true, 1, []⟩, ⟨false, 0, [1]⟩]).2.IsRowsFirstBipartite
      (network (-1 : ℤ) [0] [false, false] [⟨true, 1, []⟩, ⟨false, 0, [1]⟩]).1 :=
  isRowsFirstBipartite_network _ _ _ (by decide)

-- The hypothesis that the qubits of a gate are distinct is needed: a CNOT whose control is its
-- target reads the same link edge twice.
example :
    ¬(network (-1 : ℤ) [0] [false, false] [⟨true, 0, []⟩, ⟨false, 0, [0]⟩]).2.IsRowsFirstBipartite
      (network (-1 : ℤ) [0] [false, false] [⟨true, 0, []⟩, ⟨false, 0, [0]⟩]).1 := by decide

-- A Toffoli gate: three occurrences, so twelve edges, admissible at size twelve.
example : CountingSimulation.ExplicitAdmissible 6 12
    (network 7 [0] [false, false, false] [⟨false, 2, [0, 1]⟩]) :=
  explicitAdmissible_network 7 [0] [false, false, false] (by decide) (by decide)

/-! ### The simulator -/

-- One Hadamard gate on `|0⟩`: the gap is `1`, so the acceptance probability is `1 / 2`.
example : gapValue [0] [⟨true, 0, []⟩] [false] = 1 := by decide

example : acceptProb 1 [⟨true, 0, []⟩] [false] = 1 / 2 := by
  rw [acceptProb_eq_onesProb, onesProb_eq_gapValue (by decide) [0] (by decide)]
  rw [show gapValue [0] [⟨true, 0, []⟩] ([false] ++ List.replicate (1 - [false].length) false) = 1
    by decide]
  norm_num [hadamardCount]

-- Without gates, the simulator reads the measured qubits.
example : gapValue [0] [] [true, false] = 1 := by decide
example : gapValue [0] [] [false, true] = 0 := by decide
example : gapValue [0, 1] [] [true, true] = 1 := by decide

-- Two Hadamard gates on `|1⟩` interfere: the gap is `2 ^ 2`.
example : gapValue [0] [⟨true, 0, []⟩, ⟨true, 0, []⟩] [true] = 4 := by
  rw [gapValue_eq _ (by decide)]
  decide

-- Measuring no qubit gives `2 ^ h`, the denominator of the bounded-error rule.
example : gapValue [] [⟨true, 0, []⟩, ⟨true, 0, []⟩] [true] = 4 := by
  rw [gapValue_eq _ (by decide)]
  decide

/-! ### A member of `BQTIME` -/

/-- The family with one qubit more than the input and no gates: it measures the first input bit. -/
def readFirst : UniformCircuitFamily where
  width n := n + 1
  gates _ := []
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := ComputableInPolyTime.const _
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  wellFormed _ _ h := by simp at h

theorem acceptProb_readFirst (x : List Bool) :
    readFirst.acceptProb x = if x.headD false then 1 else 0 := by
  change measureProb (Circuit.run (Circuit.ofCodes (x.length + 1) []) (inputState _ x))
    (accepting _) = _
  simp only [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
    mem_accepting (Nat.succ_pos _), inputState]
  cases x <;> rfl

/-- The words whose first bit is one. -/
def FirstBit : Set (List Bool) := {x | x.headD false = true}

/-- Constant functions on unary inputs lie in `FTIME` for every time bound. -/
theorem const_mem_FTIME {β : Type} {encOut : β ↪ List Bool} (b : β) (t : ℕ → ℕ) :
    (fun _ : ℕ => b) ∈ FTIME encUnary encOut t :=
  let ⟨c, h⟩ := computableInTimeAndSpace_of_const (α := ℕ) (encIn := encUnary) (encOut := encOut) b
  ⟨0, c, fun _ => 0, h.mono (fun _ => by simp) fun _ => le_rfl⟩

/-- `readFirst` is `t`-time uniform for every `t`: both its single ancilla and its empty gate list
are constant. -/
theorem isTimeUniform_readFirst (t : ℕ → ℕ) : readFirst.toCircuitFamily.IsTimeUniform t :=
  ⟨by simpa only [UniformCircuitFamily.toCircuitFamily, readFirst, Nat.add_sub_cancel_left] using
      const_mem_FTIME (encOut := encUnary) 1 t,
    const_mem_FTIME (encOut := encList encGateCode) [] t⟩

/-- Deciding the first bit takes no gates. -/
theorem firstBit_mem_BQTIME (t : ℕ → ℕ) : FirstBit ∈ BQTIME encBits t := by
  refine ⟨readFirst.toCircuitFamily, isTimeUniform_readFirst t,
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [UniformCircuitFamily.toCircuitFamily_acceptProb, encBits_apply, acceptProb_readFirst]
    simp only [show x.headD false = true from hx, ite_true]
    norm_num
  · rw [UniformCircuitFamily.toCircuitFamily_acceptProb, encBits_apply, acceptProb_readFirst]
    simp only [show x.headD false = false from Bool.eq_false_iff.mpr hx, Bool.false_eq_true,
      ite_false]
    norm_num

example : FirstBit ∈ BQP encBits :=
  BQTIME_subset_BQP (by fun_prop) (firstBit_mem_BQTIME fun _ => 0)

example : FirstBit ∈ BQP encBits :=
  BQP_eq_iUnion_BQTIME ▸ Set.mem_iUnion.mpr ⟨1, firstBit_mem_BQTIME _⟩

-- The containment applies with the clock `T n = n + 2`, which satisfies `max n 2 ≤ T n`.
example : FirstBit ∈ ⋃ C, DTIME encBits fun n =>
    2 ^ (C * (n + 2) / Nat.sqrt (Nat.log 2 (n + 2))) :=
  BQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two (T := fun n => n + 2)
    (fun n => max_le (by omega) (by omega)) (firstBit_mem_BQTIME _)

example : ∃ C d : ℕ, DecidableInTimeAndSpace FirstBit encBits
    (fun x => 2 ^ (C * ((encBits x).length + 2) / Nat.sqrt (Nat.log 2 ((encBits x).length + 2))))
    (fun x => ((encBits x).length + 2) ^ d) :=
  exists_decidableInTimeAndSpace_of_mem_BQTIME (T := fun n => n + 2)
    (fun n => max_le (by omega) (by omega)) (firstBit_mem_BQTIME _)

/-! ### Decoupled linear-gate witness (PARITY) vs. unary `BQTIME` active-qubit collapse -/

/-- The `n`-bit parity language: words with an odd number of `true` bits. -/
def Parity : Set (List Bool) := {x | x.foldl Bool.xor false = true}

/-- `n - 1` CNOT gates XORing qubits `1, ..., n - 1` into qubit `0` on `n + 1` qubits. -/
def parityFamily : UniformCircuitFamily where
  width n := n + 1
  gates n := (List.range (n - 1)).map fun i => ⟨false, 0, [i + 1]⟩
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := by
    have _ : ComputableInPolyTime (fun p : ℕ × ℕ => (⟨false, 0, [p.2 + 1]⟩ : GateCode))
        (encProd encUnary encUnary) encGateCode := by polytime
    polytime
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  wellFormed n g hg := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hi
    exact GateCode.wellFormed_cnot (Nat.succ_pos n) (by omega) (by omega)

/-- `parityFamily` accepts `x` with probability `1` if `x` has odd parity and `0` otherwise. -/
theorem acceptProb_parityFamily (x : List Bool) :
    parityFamily.acceptProb x = if x.foldl Bool.xor false then 1 else 0 := by
  have hH : hadamardCount (parityFamily.gates x.length) = 0 := by
    rw [hadamardCount_eq_countP, List.countP_eq_zero]
    intro g hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    simp
  rw [UniformCircuitFamily.acceptProb, acceptProb_eq_onesProb,
    onesProb_eq_onesGap (parityFamily.gates x.length) (parityFamily.wellFormed x.length),
    onesGap, hH]
  set X := List.ofFn (inputState (parityFamily.width x.length) x)
  have hXlen : X.length = x.length + 1 := List.length_ofFn
  have hXget (j : ℕ) (hj : j < x.length) : X.getD j false = x[j] := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [X, List.getElem_ofFn, inputState, List.getD_eq_getElem _ _ hj]
  have hhead : (pathRun (parityFamily.gates x.length) X []).1.getD 0 false =
      x.foldl Bool.xor false := by
    cases x with
    | nil =>
      simp [parityFamily, pathRun, X, inputState]
    | cons b bs =>
      have hfold (k : ℕ) (hk : k ≤ bs.length) :
          (((List.range k).map fun i => (⟨false, 0, [i + 1]⟩ : GateCode)).foldl pathStep
            (X, [], false)) =
            (X.set 0 (((b :: bs).take (k + 1)).foldl Bool.xor false), [], false) := by
        induction k with
        | zero =>
          simp only [List.range_zero, List.map_nil, List.foldl_nil, List.take_succ_cons,
            List.take_zero, List.foldl_cons, Bool.false_xor]
          refine Prod.ext (List.ext_getElem (by simp) fun j hj _ => ?_) rfl
          by_cases h0 : j = 0
          · subst h0
            simp [X, inputState]
          · simp [List.getElem_set_ne (Ne.symm h0)]
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
            List.foldl_cons, List.foldl_nil, ih (by omega)]
          have hk1 : k + 1 < (b :: bs).length := by
            simp only [List.length_cons]
            omega
          simp only [pathStep, List.all_cons, List.all_nil, Bool.and_true, List.set_set,
            Cslib.ForMathlib.List.getD_set_self (by omega : 0 < X.length),
            Cslib.ForMathlib.List.getD_set_ne (Nat.succ_ne_zero k).symm, hXget (k + 1) hk1,
            List.take_add_one, List.getElem?_eq_getElem hk1, Option.toList_some,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hrun := hfold bs.length le_rfl
      rw [show (b :: bs).take (bs.length + 1) = b :: bs from List.take_of_length_le le_rfl] at hrun
      simp only [pathRun, parityFamily, List.length_cons, Nat.add_sub_cancel, hrun,
        Cslib.ForMathlib.List.getD_set_self (by omega : 0 < X.length)]
  simp only [pow_zero, div_one, Finset.univ_unique, Finset.sum_singleton, onesTerm,
    List.ofFn_zero, List.all_cons, List.all_nil, Bool.and_true, true_and, Bool.xor_self,
    Bool.false_eq_true, ↓reduceIte, hhead]
  cases x.foldl Bool.xor false <;> norm_num

/-- **Positive witness (linear-gate, `n`-qubit PARITY):** `parityFamily` has `n - 1` CNOT gates
touching all `n` input qubits, is `poly(n)`-uniform, and decides `Parity` exactly; the decoupled
theorem `exists_decidableInTimeAndSpace_of_boundedError` simulates it at `T n = n + 2` in time
`2 ^ O(n / √log n)` and polynomial space. -/
example :
    (∀ n, (parityFamily.gates n).length = n - 1) ∧
    (∀ n ≥ 2, ∀ q < n, q ∈ (parityFamily.gates n).flatMap GateCode.qubits) ∧
    ∃ C d : ℕ, DecidableInTimeAndSpace Parity encBits
      (fun x => 2 ^ (C * ((encBits x).length + 2) / Nat.sqrt (Nat.log 2 ((encBits x).length + 2))))
      (fun x => ((encBits x).length + 2) ^ d) := by
  obtain ⟨k, hk⟩ := parityFamily.exists_polynomial_timeUniform
  have hunif : parityFamily.toCircuitFamily.IsTimeUniform fun n => (n + 2) ^ k :=
    hk.mono fun n => Nat.pow_le_pow_left (Nat.le_add_right n 2) k
  refine ⟨fun n => by simp [parityFamily], fun n hn q hq => ?_,
    exists_decidableInTimeAndSpace_of_boundedError (T := fun n => n + 2)
      (fun n => max_le (by omega) (by omega)) hunif (c₁ := 1) (c₂ := 0) (fun n => by
        simp only [UniformCircuitFamily.toCircuitFamily_gates, parityFamily, List.length_map,
          List.length_range]
        omega) fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [List.mem_flatMap]
    rcases q with _ | q
    · exact ⟨⟨false, 0, [1]⟩, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
        by simp [GateCode.qubits]⟩
    · exact ⟨⟨false, 0, [q + 1]⟩, List.mem_map.mpr ⟨q, List.mem_range.mpr (by omega), rfl⟩,
        by simp [GateCode.qubits]⟩
  · rw [UniformCircuitFamily.toCircuitFamily_acceptProb, encBits_apply, acceptProb_parityFamily]
    simp only [show x.foldl Bool.xor false = true from hx, ↓reduceIte]
    norm_num
  · rw [UniformCircuitFamily.toCircuitFamily_acceptProb, encBits_apply, acceptProb_parityFamily]
    simp only [show x.foldl Bool.xor false = false from Bool.eq_false_iff.mpr hx,
      Bool.false_eq_true, ↓reduceIte]
    norm_num

/-- Because `encGateCode` writes wire indices in unary, the sum of all qubit indices appearing in
`gs` is bounded by the length of `encList encGateCode gs`. -/
theorem sum_qubits_le_length_encList (gs : List GateCode) :
    (gs.flatMap GateCode.qubits).sum ≤ (encList encGateCode gs).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hlen : (encGateCode g).length =
        2 * (encBool g.isHadamard).length + 1 +
          (2 * (encUnary g.target).length + 1 + (encList encUnary g.controls).length) := by
      change (encProd encBool (encProd encUnary (encList encUnary))
        (g.isHadamard, g.target, g.controls)).length = _
      simp only [length_encProd]
    have hcs : g.controls.sum ≤ (encList encUnary g.controls).length := by
      induction g.controls with
      | nil => simp
      | cons c cs ihc =>
        simp only [List.sum_cons, encList_cons, List.length_append, Cslib.Encoding.length_delimit,
          encUnary_apply, List.length_replicate]
        omega
    simp only [List.flatMap_cons, List.sum_append, encList_cons, List.length_append,
      Cslib.Encoding.length_delimit, GateCode.qubits, List.sum_cons, hlen, encUnary_apply,
      List.length_replicate]
    omega

/-- Path simulation commutes with modifying an untouched qubit `i`, and preserves both its value and
the register length. -/
theorem foldl_pathStep_untouched (gs : List GateCode) (i : ℕ) (b : Bool)
    (hi : ∀ g ∈ gs, i ∉ g.qubits) (s π : List Bool) (σ : Bool) :
    gs.foldl pathStep (s.set i b, π, σ) =
      ((gs.foldl pathStep (s, π, σ)).1.set i b,
        (gs.foldl pathStep (s, π, σ)).2.1,
        (gs.foldl pathStep (s, π, σ)).2.2) ∧
    (gs.foldl pathStep (s, π, σ)).1.getD i false = s.getD i false ∧
    (gs.foldl pathStep (s, π, σ)).1.length = s.length := by
  induction gs generalizing s π σ with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons g gs ih =>
    have hg := hi g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, i ∉ g'.qubits := fun g' hg' => hi g' (List.mem_cons_of_mem g hg')
    have hne : i ≠ g.target := fun h => hg (by simp [GateCode.qubits, h])
    obtain ⟨_ | _, t, cs⟩ := g
    · have hcs : (cs.all fun c => (s.set i b).getD c false) = cs.all fun c => s.getD c false := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall_congr' fun c => imp_congr_right fun hc => ?_
        rw [Cslib.ForMathlib.List.getD_set_ne fun h => hg (by simp [GateCode.qubits, h, hc])]
      have hrec := ih hgs (s.set t (s.getD t false ^^ cs.all fun c => s.getD c false)) π σ
      simpa only [List.foldl_cons, pathStep, Cslib.ForMathlib.List.getD_set_ne hne, hcs,
        List.set_comm _ _ hne, Cslib.ForMathlib.List.getD_set_ne hne.symm, List.length_set] using
        hrec
    · have hrec := ih hgs (s.set t (π.headD false)) π.tail (σ ^^ (s.getD t false && π.headD false))
      simpa only [List.foldl_cons, pathStep, Cslib.ForMathlib.List.getD_set_ne hne,
        List.set_comm _ _ hne, Cslib.ForMathlib.List.getD_set_ne hne.symm, List.length_set] using
        hrec

/-- Flipping an untouched input qubit `i ≥ 1` does not change acceptance probability. -/
theorem acceptProb_set_untouched {m : ℕ} {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed m)
    {x : List Bool} {i : ℕ} (hi1 : 1 ≤ i) (hix : i < x.length)
    (hunt : ∀ g ∈ gs, i ∉ g.qubits) :
    acceptProb m gs (x.set i true) = acceptProb m gs x := by
  rw [acceptProb_eq_onesProb, acceptProb_eq_onesProb, onesProb_eq_onesGap _ hgs,
    onesProb_eq_onesGap _ hgs]
  congr 2
  let X := List.ofFn (inputState m x)
  have hX' : List.ofFn (inputState m (x.set i true)) = X.set i true := by
    refine List.ext_getElem (by simp [X]) fun j hj _ => ?_
    by_cases hji : j = i
    · subst hji
      simp [X, inputState, hix, List.getElem_set_self]
    · simp only [List.getElem_ofFn, List.getElem_set_ne (Ne.symm hji), X, inputState]
      by_cases hjx : j < x.length
      · simp [hjx, List.getElem_set_ne (Ne.symm hji)]
      · simp [hjx]
  rw [hX']
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun π' _ => ?_
  have h1 := foldl_pathStep_untouched gs i true hunt X (List.ofFn π) false
  have h2 := foldl_pathStep_untouched gs i true hunt X (List.ofFn π') false
  simp only [onesTerm, pathRun, h1.1, h2.1, List.all_cons, List.all_nil, Bool.and_true,
    Cslib.ForMathlib.List.getD_set_ne (by omega : i ≠ 0)]
  have heq : ((gs.foldl pathStep (X, List.ofFn π, false)).1.set i true =
        (gs.foldl pathStep (X, List.ofFn π', false)).1.set i true) ↔
      ((gs.foldl pathStep (X, List.ofFn π, false)).1 =
        (gs.foldl pathStep (X, List.ofFn π', false)).1) := by
    refine ⟨fun h => List.ext_getElem (h1.2.2.trans h2.2.2.symm) fun j hj1 hj2 => ?_,
      fun h => congrArg (fun l => l.set i true) h⟩
    by_cases hji : j = i
    · subst hji
      have hsame := h1.2.1.trans h2.2.1.symm
      rwa [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2] at hsame
    · have hget := congrArg (fun l => l[j]?) h
      simp only [List.getElem?_eq_getElem (List.length_set.symm ▸ hj1),
        List.getElem?_eq_getElem (List.length_set.symm ▸ hj2), Option.some.injEq,
        List.getElem_set_ne (Ne.symm hji)] at hget
      exact hget
  simp only [heq]
  rfl

/-- **Negative witness (unary `BQTIME` collapse):** `Parity ∉ BQTIME encBits (fun n => n + 2)`,
confirming that unary wire-index serialization caps active qubits at `O(√(T n))` and excludes
linear-gate `n`-qubit languages at `T n = n + 2`. -/
example : Parity ∉ BQTIME encBits (fun n => n + 2) := by
  rintro ⟨F, hF, hacc⟩
  obtain ⟨c₁, c₂, _, hg⟩ := hF.2
  let n := 2 * c₁ + c₂ + 6
  have hlen : (encList encGateCode (F.gates n)).length ≤ c₁ * (n + 2) + c₂ := by
    simpa [encUnary_apply] using hg.length_le n
  have hex : ∃ i, 1 ≤ i ∧ i < n ∧ i ∉ (F.gates n).flatMap GateCode.qubits := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.range n).erase 0 ⊆ ((F.gates n).flatMap GateCode.qubits).toFinset :=
      fun i hi => List.mem_toFinset.mpr (hall i (by
        rw [Finset.mem_erase, Finset.mem_range] at hi
        omega) (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)))
    have htoFinset (l : List ℕ) : ∑ i ∈ l.toFinset, i ≤ l.sum := by
      induction l with
      | nil => simp
      | cons a l ih =>
        by_cases ha : a ∈ l.toFinset <;>
          simp only [List.toFinset_cons, Finset.insert_eq_of_mem, Finset.sum_insert, List.sum_cons,
            ha, not_false_eq_true] <;> omega
    have hrange : ∑ i ∈ Finset.range n, i = ∑ i ∈ (Finset.range n).erase 0, i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n)), zero_add]
    have hsum1 : ∑ i ∈ Finset.range n, i ≤ ((F.gates n).flatMap GateCode.qubits).sum :=
      hrange ▸ (Finset.sum_le_sum_of_subset hsub).trans (htoFinset _)
    have htri := Finset.sum_range_id_mul_two n
    have hbound := hsum1.trans ((sum_qubits_le_length_encList (F.gates n)).trans hlen)
    have hn : n = 2 * c₁ + c₂ + 6 := rfl
    have hn1 : n - 1 = 2 * c₁ + c₂ + 5 := by omega
    nlinarith
  obtain ⟨i, hi1, hin, hnot⟩ := hex
  have hunt : ∀ g ∈ F.gates n, i ∉ g.qubits := fun g hg hmem =>
    hnot (List.mem_flatMap.mpr ⟨g, hg, hmem⟩)
  let x := List.replicate n false
  let x' := x.set i true
  have hfalse (m : ℕ) (b : Bool) : (List.replicate m false).foldl Bool.xor b = b := by
    induction m with
    | zero => rfl
    | succ m ih => simpa [List.replicate_succ] using ih
  have hset (m j : ℕ) (hj : j < m) (b : Bool) :
      ((List.replicate m false).set j true).foldl Bool.xor b = !b := by
    induction m generalizing j b with
    | zero => omega
    | succ m ih =>
      cases j with
      | zero => simp [List.replicate_succ, hfalse]
      | succ j => simpa [List.replicate_succ] using ih j (by omega) b
  have hx_not : x ∉ Parity := by simp [Parity, x, hfalse]
  have hx'_mem : x' ∈ Parity := by simpa [Parity, x', x] using hset n i hin false
  have hprob : F.acceptProb x' = F.acceptProb x := by
    have hx'len : x'.length = n := by simp [x', x]
    have hxlen : x.length = n := List.length_replicate
    simpa only [CircuitFamily.acceptProb, hx'len, hxlen] using
      acceptProb_set_untouched (F.wellFormed n) hi1 (hxlen ▸ hin) hunt
  have h1 := (hacc x').1 hx'_mem
  have h2 := (hacc x).2 hx_not
  rw [encBits_apply, hprob] at h1
  rw [encBits_apply] at h2
  linarith

end CslibFrontierTests.BQPTensorContraction
