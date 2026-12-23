/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Staged
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Tactic.PolyTime

/-!
# Amplifying a verifiable quantum search

A uniform family of quantum circuits **solves a search problem** on the input `x` with
probability `p` when measuring its circuit for inputs of length `|x|`, started on `|x 0…0⟩`, leaves
on the first `|x|` qubits a word `y` with `ok (x, y)`
(`Cslib.Quantum.UniformCircuitFamily.searchProb`). When `ok` is decided in polynomial time, `c`
runs of the circuit in a row followed by a check reach success probability `1 - (1 - p) ^ c`
(`Cslib.Quantum.UniformCircuitFamily.exists_searchAmplify`).

On inputs of length `n` the register holds the input, `c` blocks of the circuit's width `W`, `n`
output qubits and the ancillas of a reversible check:

1. for `j < c`, CNOT gates copy the input into block `j`, and the circuit runs there;
2. Bennett's reversible simulation (`Cslib.Quantum.exists_reversibleXorFamily_param`) writes
   `x ⊕ y` on the output qubits for the first output `y` of a block with `ok (x, y)`;
3. CNOT gates add the output qubits onto the input, which leaves `y` there.

Each run is a stage (`CslibFrontier/Computability/Circuit/Quantum/Staged.lean`): its block holds
the input, so every outcome of the earlier runs leads to a failure of run `j` with probability at
most `1 - p` (`Cslib.Quantum.Circuit.measureProb_stage_le_mul`), and all `c` runs fail with
probability at most `(1 - p) ^ c`.

## Main definitions

* `Cslib.Quantum.UniformCircuitFamily.searchProb`: the success probability of a search.

## Main results

* `Cslib.Quantum.UniformCircuitFamily.exists_searchAmplify`: amplification of a verifiable search.
-/

public section

namespace Cslib.Quantum

open Finset GateCode

namespace UniformCircuitFamily

/-- The probability that the circuit of `F` for inputs of length `|x|`, started on `|x 0…0⟩`,
ends with first `|x|` qubits `y` such that `ok (x, y)`. -/
@[expose] noncomputable def searchProb (F : UniformCircuitFamily)
    (ok : List Bool × List Bool → Bool) (x : List Bool) : ℝ :=
  measureProb (Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
      (inputState (F.width x.length) x))
    (univ.filter fun Y => ok (x, List.ofFn fun i : Fin x.length => readBit Y i) = true)

end UniformCircuitFamily

namespace SearchAmplify

/-- CNOT gates copying the qubits `0, …, n - 1` onto `o, …, o + n - 1`. -/
private def copyCodes (n o : ℕ) : List GateCode := (List.range n).map fun i => ⟨false, o + i, [i]⟩

/-- Run `j`: the input copied to the block of `W` qubits from `n + j W` on, and `gs` run there. -/
private def stageCodes (n W : ℕ) (gs : List GateCode) (j : ℕ) : List GateCode :=
  copyCodes n (n + j * W) ++ gs.map (GateCode.shift (n + j * W))

/-- The first `c` runs. -/
private def stagesCodes (n W c : ℕ) (gs : List GateCode) : List GateCode :=
  (List.range c).flatMap (stageCodes n W gs)

/-- The output of run `j`: the first `n` bits of its block. -/
private def blockOut (n W j : ℕ) (bits : List Bool) : List Bool := (bits.drop (n + j * W)).take n

/-- The first output `y` of the `c` runs with `ok (x, y)` for the input `x`, the first `n` bits,
padded or cut to `n` bits; `n` zeros when there is none. -/
private def select (ok : List Bool × List Bool → Bool) (n W c : ℕ) (bits : List Bool) : List Bool :=
  ((((List.range c).map fun j => blockOut n W j bits).find? fun y => ok (bits.take n, y)).getD [] ++
    List.replicate n false).take n

private theorem length_select (ok : List Bool × List Bool → Bool) (n W c : ℕ)
    (bits : List Bool) : (select ok n W c bits).length = n := by
  simp [select]

/-- The amplified codes: `c` runs, the reversible check `R`, and CNOT gates onto the input. -/
private def codes (n W c : ℕ) (gs R : List GateCode) : List GateCode :=
  stagesCodes n W c gs ++ R ++ (List.range n).map fun i => ⟨false, i, [n + c * W + i]⟩

/-- The CNOT copy writes the input onto a zero block. -/
private theorem classicalRun_copyCodes {n o W V : ℕ} (hno : n ≤ o) (hnW : n ≤ W)
    (h : o + W ≤ V) (X : Fin V → Bool) (hX : ZeroFrom o X) :
    classicalRun (copyCodes n o) X =
      glue (blockEmb o h) (fun i => if (i : ℕ) < n then readBit X i else false) X := by
  have hc := readBit_classicalRun_cnotCopy (m := V) (k := n) (fun i => o + i) (fun i => i)
    (fun i hi => by omega) (fun i _ j _ h => by omega) (fun i hi j hj => by omega) X
  dsimp only at hc
  refine funext_readBit fun q => ?_
  rw [readBit_glue_blockEmb, copyCodes]
  split_ifs with hq hqn
  · have := hc.1 (q - o) hqn
    rw [show o + (q - o) = q by omega] at this
    rw [this, zeroFrom_iff_readBit.mp hX q (by omega), Bool.false_xor]
  · have hqn' : ¬ q - o < n := hqn
    rw [hc.2 q fun i hi => by omega]
    exact zeroFrom_iff_readBit.mp hX q (by omega)
  · exact hc.2 q fun i hi => by omega

/-- The outcomes on which the first `j` runs all fail. -/
private def failAll (ok : List Bool × List Bool → Bool) (x : List Bool) (n W j V : ℕ) :
    Finset (Fin V → Bool) :=
  univ.filter fun Y => ∀ j' < j,
    ok (x, List.ofFn fun i : Fin n => readBit Y (n + j' * W + i)) = false

private theorem stagesCodes_succ (n W j : ℕ) (gs : List GateCode) :
    stagesCodes n W (j + 1) gs = stagesCodes n W j gs ++ stageCodes n W gs j := by
  simp [stagesCodes, List.range_succ, List.flatMap_append]

/-- The run of the codes `A ++ B` followed by `C` on a block. -/
private theorem run_append_shift {V W o : ℕ} (h : o + W ≤ V) (A B : List GateCode)
    {C : List GateCode} (hC : ∀ g ∈ C, g.WellFormed W) (X : Fin V → Bool) :
    Circuit.run (Circuit.ofCodes V (A ++ (B ++ C.map (GateCode.shift o)))) X =
      Circuit.eval (Circuit.mapWires (blockEmb o h) (Circuit.ofCodes W C))
        (Circuit.eval (Circuit.ofCodes V B) (Circuit.run (Circuit.ofCodes V A) X)) := by
  simp only [Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.ofCodes_map_shift h hC]

private theorem isClassical_copyCodes {n o V : ℕ} (hno : n ≤ o) (h : o + n ≤ V) :
    IsClassical V (copyCodes n o) :=
  isClassical_cnotCopy _ _ (fun i hi => by omega) (fun i hi => by omega) fun i hi => by omega

/-- Run `j + 1` is a stage on the block from `n + j W` on. -/
private theorem run_stagesCodes_succ {n W j V : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed W) (h : n + j * W + W ≤ V) (x : Fin V → Bool) :
    Circuit.run (Circuit.ofCodes V (stagesCodes n W (j + 1) gs)) x =
      Circuit.eval (Circuit.mapWires (blockEmb (n + j * W) h) (Circuit.ofCodes W gs))
        (Circuit.eval (Circuit.ofCodes V (copyCodes n (n + j * W)))
          (Circuit.run (Circuit.ofCodes V (stagesCodes n W j gs)) x)) := by
  rw [stagesCodes_succ, stageCodes]
  exact run_append_shift h _ _ hgs _

/-- After `j` runs, the state is supported on strings that hold the input and are zero after the
blocks. -/
private theorem stages_support {n W c V : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed W) (hnW : n ≤ W) (hV : n + c * W ≤ V) {x : List Bool}
    (hx : x.length = n) (j : ℕ) (hj : j ≤ c) (Y : Fin V → Bool)
    (hY : (Circuit.run (Circuit.ofCodes V (stagesCodes n W j gs)) (inputState V x)).ofLp Y ≠ 0) :
    ZeroFrom (n + j * W) Y ∧ ∀ i < n, readBit Y i = x.getD i false := by
  induction j generalizing Y with
  | zero =>
    have hxV : x.length ≤ V := by nlinarith
    simp only [stagesCodes, List.range_zero, List.flatMap_nil, Circuit.ofCodes_nil,
      Circuit.run, Circuit.eval_nil, ket_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hY
    subst hY
    exact ⟨zeroFrom_iff_readBit.mpr fun q hq => readBit_inputState_of_le (by omega),
      fun i hi => readBit_inputState hxV i⟩
  | succ j ih =>
    have hjW : (j + 1) * W ≤ c * W := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hjW
    have hblock : n + j * W + W ≤ V := by omega
    have hRg (X : Fin V → Bool) (hX : ZeroFrom (n + j * W) X) :=
      classicalRun_copyCodes (by omega) hnW hblock X hX
    have hψ (X : Fin V → Bool) hX := (ih (by omega) X hX).1
    have hcl := isClassical_copyCodes (n := n) (o := n + j * W) (V := V) (by omega) (by omega)
    rw [run_stagesCodes_succ hgs hblock] at hY
    refine ⟨?_, fun i hi => ?_⟩
    · rw [show n + (j + 1) * W = n + j * W + W by ring]
      exact Circuit.zeroFrom_of_eval_stage hblock hcl hRg _ hψ Y hY
    · have h0 := (ih (by omega) _
        (Circuit.ofLp_ne_zero_of_eval_stage hblock hcl hRg _ hψ Y hY)).2 i hi
      rwa [readBit_glue_blockEmb, dite_eq_right (by omega)] at h0

/-- **The runs fail together rarely**: all of the first `j` runs fail with probability at most
`(1 - p) ^ j`. -/
private theorem stages_fail {ok : List Bool × List Bool → Bool} {n W c V : ℕ}
    {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed W) (hnW : n ≤ W) (hV : n + c * W ≤ V)
    {x : List Bool} (hx : x.length = n) {p : ℝ}
    (hp : p ≤ measureProb (Circuit.run (Circuit.ofCodes W gs) (inputState W x))
      (univ.filter fun Y => ok (x, List.ofFn fun i : Fin n => readBit Y i) = true))
    (j : ℕ) (hj : j ≤ c) :
    measureProb (Circuit.run (Circuit.ofCodes V (stagesCodes n W j gs)) (inputState V x))
      (failAll ok x n W j V) ≤ (1 - p) ^ j := by
  induction j with
  | zero =>
    simp only [stagesCodes, List.range_zero, List.flatMap_nil, Circuit.ofCodes_nil,
      Circuit.run, Circuit.eval_nil, pow_zero]
    exact (measureProb_le_measureProb_univ _ _).trans (by simp [measureProb_univ])
  | succ j ih =>
    have hjW : (j + 1) * W ≤ c * W := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hjW
    have hblock : n + j * W + W ≤ V := by omega
    have hsupp := stages_support hgs hnW hV hx j (by omega)
    have hRg (X : Fin V → Bool) (hX : ZeroFrom (n + j * W) X) :=
      classicalRun_copyCodes (by omega) hnW hblock X hX
    have hin (X : Fin V → Bool)
        (hX : (Circuit.run (Circuit.ofCodes V (stagesCodes n W j gs)) (inputState V x)).ofLp X ≠ 0)
        (_ : X ∈ failAll ok x n W j V) :
        (fun i : Fin W => if (i : ℕ) < n then readBit X i else false) = inputState W x := by
      funext i
      simp only [inputState]
      split_ifs with hi
      · exact (hsupp X hX).2 i hi
      · simp [List.getD_eq_getElem?_getD, show x.length ≤ i by omega]
    rw [run_stagesCodes_succ hgs hblock]
    refine (Circuit.measureProb_stage_le_mul hblock (isClassical_copyCodes (by omega) (by omega))
      hRg _ (fun X hX => (hsupp X hX).1) (B := (univ.filter fun z =>
        ok (x, List.ofFn fun i : Fin n => readBit z i) = true)ᶜ) (fun X z _ hz => ?_) hin).trans ?_
    · simp only [failAll, mem_filter, mem_univ, true_and, mem_compl] at hz ⊢
      refine ⟨fun j' hj' => ?_, ?_⟩
      · have : j' * W + W ≤ j * W := by nlinarith
        have h' := hz j' (by omega)
        rwa [ofFn_readBit_glue_blockEmb_of_le hblock z X (by omega)] at h'
      · have h' := hz j (by omega)
        rw [ofFn_readBit_glue_blockEmb_self hblock z X hnW] at h'
        simp [h']
    · have hp1 : p ≤ 1 := hp.trans ((measureProb_le_measureProb_univ _ _).trans
        (by simp [measureProb_univ]))
      rw [measureProb_compl, Circuit.norm_run, one_pow, pow_succ']
      exact mul_le_mul (by linarith) (ih (by omega)) (measureProb_nonneg _ _) (by linarith)

/-- **The selection finds a success** when the first `n` bits are the input `x` and the output
of some run succeeds. -/
private theorem ok_select {ok : List Bool × List Bool → Bool} {n W c : ℕ} {bits x : List Bool}
    (hx : bits.take n = x) (hlen : ∀ j < c, (blockOut n W j bits).length = n)
    (h : ∃ j < c, ok (x, blockOut n W j bits) = true) : ok (x, select ok n W c bits) = true := by
  obtain ⟨j, hj, hok⟩ := h
  have hsome : (((List.range c).map fun j => blockOut n W j bits).find?
      fun y => ok (bits.take n, y)).isSome := by
    rw [List.find?_isSome]
    exact ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, by rwa [hx]⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  have hyok := List.find?_some hy
  obtain ⟨j', hj', rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hy)
  have hl := hlen j' (List.mem_range.mp hj')
  rw [select, hy, Option.getD_some, List.take_append_of_le_length hl.ge,
    List.take_of_length_le hl.le, ← hx]
  exact hyok

/-- **The amplified codes succeed** with probability at least `1 - (1 - p) ^ c` when each run
succeeds with probability at least `p`. -/
private theorem le_measureProb_codes {ok : List Bool × List Bool → Bool} {n W c V : ℕ}
    {gs R : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed W) (hnW : n ≤ W)
    (hV : n + c * W + n ≤ V) (hR : IsClassical V R)
    (hRrun : ∀ (b : BitString (n + c * W)) (y : BitString n),
      (Circuit.ofCodes V R).eval (ket (inputState V (List.ofFn b ++ List.ofFn y))) =
        ket (inputState V (List.ofFn b ++ List.ofFn (y + Cslib.BitString.ofList n
          (List.zipWith xor ((List.ofFn b).take n) (select ok n W c (List.ofFn b)))))))
    {x : List Bool} (hx : x.length = n) {p : ℝ}
    (hp : p ≤ measureProb (Circuit.run (Circuit.ofCodes W gs) (inputState W x))
      (univ.filter fun Y => ok (x, List.ofFn fun i : Fin n => readBit Y i) = true)) :
    1 - (1 - p) ^ c ≤ measureProb (Circuit.run (Circuit.ofCodes V (codes n W c gs R))
      (inputState V x))
      (univ.filter fun Y => ok (x, List.ofFn fun i : Fin n => readBit Y i) = true) := by
  have hsupp := stages_support hgs hnW (V := V) (by omega) hx c le_rfl
  have hfail := stages_fail (ok := ok) (V := V) hgs hnW (by omega) hx hp c le_rfl
  set ψ := Circuit.run (Circuit.ofCodes V (stagesCodes n W c gs)) (inputState V x)
  have hT : IsClassical V (R ++ (List.range n).map fun i => ⟨false, i, [n + c * W + i]⟩) :=
    IsClassical.append.mpr ⟨hR, isClassical_cnotCopy _ _ (fun i hi => by omega)
      (fun i hi => by omega) fun i hi => by omega⟩
  have hrun : Circuit.run (Circuit.ofCodes V (codes n W c gs R)) (inputState V x) =
      Circuit.eval (Circuit.ofCodes V
        (R ++ (List.range n).map fun i => ⟨false, i, [n + c * W + i]⟩)) ψ := by
    simp only [codes, List.append_assoc, Circuit.run, Circuit.ofCodes_append,
      Circuit.eval_append, ψ]
  rw [hrun]
  refine le_trans ?_ (Circuit.measureProb_le_eval_ofCodes hT ψ (failAll ok x n W c V)ᶜ _
    fun Y hY hG => ?_)
  · rw [measureProb_compl, Circuit.norm_run, one_pow]
    linarith
  · obtain ⟨hz, hbits⟩ := hsupp Y hY
    have hout := ofFn_readBit_classicalRun_xorCopy (ℓ := n + c * W) (F := select ok n W c)
      (by omega) (by omega) hR (fun b => length_select ..) hRrun Y (zeroFrom_iff_readBit.mp hz)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hout]
    have hblk (j : ℕ) (hj : j < c) : blockOut n W j
        (List.ofFn fun i : Fin (n + c * W) => readBit Y i) =
          List.ofFn fun i : Fin n => readBit Y (n + j * W + i) := by
      have : (j + 1) * W ≤ c * W := Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at this
      exact take_drop_ofFn_readBit (by omega) Y
    refine ok_select ?_ (fun j hj => by rw [hblk j hj, List.length_ofFn]) ?_
    · rw [← List.drop_zero (l := List.ofFn _), take_drop_ofFn_readBit (by omega)]
      refine List.ext_getElem (by simp [hx]) fun i hi _ => ?_
      have hi' : i < n := by simpa using hi
      simp only [List.getElem_ofFn, Nat.zero_add, hbits i hi']
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < x.length by omega)]
    · simp only [failAll, mem_compl, mem_filter, mem_univ, true_and, not_forall,
        Bool.not_eq_false, exists_prop] at hG
      obtain ⟨j, hj, hok⟩ := hG
      exact ⟨j, hj, by rwa [hblk j hj]⟩

/-- The amplified codes are well formed. -/
private theorem wellFormed_codes {n W c V : ℕ} {gs R : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed W) (hV : n + c * W + n ≤ V)
    (hR : IsClassical V R) : ∀ g ∈ codes n W c gs R, g.WellFormed V := by
  intro g hg
  simp only [codes, stagesCodes, stageCodes, copyCodes, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map] at hg
  rcases hg with (⟨j, hj, ⟨i, hi, rfl⟩ | ⟨g', hg', rfl⟩⟩ | hg) | ⟨i, hi, rfl⟩
  · have : (j + 1) * W ≤ c * W := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    exact wellFormed_cnot (by omega) (by omega) (by omega)
  · have : (j + 1) * W ≤ c * W := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    exact GateCode.WellFormed.shift (by omega) (hgs g' hg')
  · exact (hR g hg).2
  · exact wellFormed_cnot (by omega) (by omega) (by omega)

end SearchAmplify

open Turing.MultiTapeTM ComputableInPolyTime in
/-- **Amplification of a verifiable quantum search.** When the circuits of `F` solve the search
problem `ok`, decided in polynomial time, with probability at least `p` on the input `x`, some
uniform family solves it with probability at least `1 - (1 - p) ^ c |x|`. -/
theorem UniformCircuitFamily.exists_searchAmplify (F : UniformCircuitFamily)
    {ok : List Bool × List Bool → Bool}
    (hok : ComputableInPolyTime ok (encProd encBits encBits) encBool)
    {c : ℕ → ℕ} (hc : ComputableInPolyTime c encUnary encUnary) :
    ∃ G : UniformCircuitFamily, ∀ (x : List Bool) (p : ℝ), p ≤ F.searchProb ok x →
      1 - (1 - p) ^ c x.length ≤ G.searchProb ok x := by
  have hW := F.computableInPolyTime_width
  have hpost : ComputableInPolyTime (fun q : ℕ × List Bool => List.zipWith xor (q.2.take q.1)
      (SearchAmplify.select ok q.1 (F.width q.1) (c q.1) q.2))
      (encProd encUnary encBits) encBits := by
    polytime [SearchAmplify.select, SearchAmplify.blockOut]
  obtain ⟨wR, R, -, hwR, hR, hwRle, -, hRcl, hRrun⟩ :=
    exists_reversibleXorFamily_param (enc := encUnary) (n := fun n => n + c n * F.width n)
      (m := id) (by polytime) id' hpost
  have hV (n : ℕ) : n + c n * F.width n + n ≤ wR n + 1 := (hwRle n).trans (Nat.le_succ _)
  have hRcl' (n : ℕ) : IsClassical (wR n + 1) (R n) := fun g hg =>
    ⟨(hRcl n g hg).1, (hRcl n g hg).2.mono (Nat.le_succ _)⟩
  have hG := F.computableInPolyTime_gates
  refine ⟨{ width := fun n => wR n + 1
            gates := fun n => SearchAmplify.codes n (F.width n) (c n) (F.gates n) (R n)
            computableInPolyTime_width := by polytime
            computableInPolyTime_gates := by
              polytime [SearchAmplify.codes, SearchAmplify.stagesCodes,
                SearchAmplify.stageCodes, SearchAmplify.copyCodes, GateCode.shift,
                GateCode.relabel]
            le_width := fun n => (by omega : n ≤ n + c n * F.width n + n).trans (hV n)
            width_pos := fun n => Nat.succ_pos _
            wellFormed := fun n => SearchAmplify.wellFormed_codes (F.wellFormed n)
              (hV n) (hRcl' n) }, fun x p hp => ?_⟩
  exact SearchAmplify.le_measureProb_codes (F.wellFormed _) (F.le_width _) (hV _) (hRcl' _)
    (hRrun _ _ le_self_add) rfl hp

end Cslib.Quantum
