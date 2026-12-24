/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.CoherentAffineQFT
public import CslibFrontier.Computability.Circuit.Quantum.GaussianStatePrep
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.Synthesis.RealRotation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Probability.StatisticalDistance.QuantumMeasurement
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform compilation of dyadic quantum circuits to Hadamard and Toffoli gates

**Intermediate step toward `#1213` (`ROADMAP.md` line 45, Regev's worst-case to average-case LWE
reduction after `[Regev2009]`) and `#3350`, not a registered cited result in
`CslibFrontierResults/`.**

This module compiles arbitrary circuits over the unbounded-precision dyadic gate set
`Cslib.Quantum.DyadicGateCode` (`CslibFrontier/Computability/Circuit/Quantum/DyadicCode.lean`) into
the native finite universal gate set `Cslib.Quantum.GateCode` (`{H, NOT, CNOT, Toffoli}`) via the
real encoding `Cslib.Quantum.realEncode` (after `[BernsteinVazirani1997]` and `[Aharonov2003]`) and
the computable two-reflection real-rotation synthesis `Cslib.Quantum.Synthesis.dyadicRealRotCodes`
(`CslibFrontier/Computability/Circuit/Quantum/Synthesis/RealRotation.lean`, after `[Shi2003]`,
§4.2).

## Register layout and gate compilation

An `m`-qubit dyadic circuit is compiled onto `dyadicCompileWidth m k = m + 1 + realRotAncillas 2 k`
`= m + 4 * k + 5` qubits:

* wires `0 .. m - 1`: the `m` data qubits;
* wire `m`: the real-encoding qubit storing real (`|0⟩`) and imaginary (`|1⟩`) parts;
* wires `m + 1 .. m + 4 * k + 4`: clean ancillas initialized to `|0⟩` and restored to `|0⟩`
  (within the `ℓ²` approximation error).

Each `DyadicGateCode` constructor compiles uniformly (`compileDyadicGate`):

* `.base c`: exact `PhaseGateCode.realCodes m c` (`1` or `4` gates, zero ancillas, zero error);
* `.rotY t num logDen`: real rotation `dyadicRealRotCodes [] t (m + 1) k num (logDen + 1)`
  directly on data wire `t` (since `rotY` has real entries and commutes with `realEncode`);
* `.ctrlPhase c t num logDen`: `2`-controlled real rotation
  `dyadicRealRotCodes [c, t] m (m + 1) k num logDen` on the encoding qubit `m`;
* `.rotZ t num logDen`: `CNOT(t → m)` conjugating `dyadicRealRotCodes [] m (m + 1) k (-num)
  (logDen + 1)` on the encoding qubit `m` (since `CNOT(t → m)` swaps real and imaginary parts when
  `x_t = 1`, conjugating `exp(-i θ/2)` to `exp(+i θ/2)` with a single uncontrolled rotation).

Choosing precision `k = dyadicCompilePrec invEps gs.length = Nat.clog 2 (invEps * gs.length) + 4`
(`compileDyadicCodesInvEps`) gives total `ℓ²` error at most `ε * ‖ψ‖` whenever `1 ≤ invEps * ε`,
with `O(log(invEps * |gs|))` clean ancillas, `O(|gs|² · invEps · log(invEps · |gs|))` native
gates, and polynomial-time classical generation (`ComputableInPolyTime`) from unary `m`, unary
`invEps`, and `encList encDyadicGateCode`.

## Scope

This module provides constructive `poly(1 / ε)`-gate, `O(log(|gs| / ε))`-ancilla uniform
compilation into `GateCode` (not ancilla-free `polylog(1 / ε)` Solovay–Kitaev compilation) and
instantiates it on `qftNDCodes`, `exists_coherentAffineQFTCodes`, and
`exists_gaussianStatePrepFamily`. End-to-end assembly of Regev's full `GapSVP`/`SIVP` lattice
reduction remains open in `#1213`.

## Main definitions

* `Cslib.Quantum.Synthesis.embedRealEncode`: embeds `realEncode ψ` on wires `0 .. m` with clean
  `|0⟩` ancillas on wires `m + 1 .. W - 1`.
* `Cslib.Quantum.Synthesis.dyadicCompileWidth`, `Cslib.Quantum.Synthesis.dyadicCompilePrec`:
  total register width `m + 1 + realRotAncillas 2 k` and `ε`-accuracy precision selector.
* `Cslib.Quantum.Synthesis.compileDyadicGate`, `Cslib.Quantum.Synthesis.compileDyadicCodes`,
  `Cslib.Quantum.Synthesis.compileDyadicCodesInvEps`: uniform compiler from `DyadicGateCode` to
  `GateCode`.
* `Cslib.Quantum.Synthesis.compileDyadicToUniformFamily`: compiles a polynomial-time uniform
  `DyadicGateCode` family into a native `UniformCircuitFamily`.

## Main results

* `Cslib.Quantum.Synthesis.wellFormed_compileDyadicCodes`,
  `Cslib.Quantum.Synthesis.length_compileDyadicCodes_le`,
  `Cslib.Quantum.Synthesis.length_compileDyadicCodesInvEps_le`: well-formedness and explicit
  gate-count bounds.
* `Cslib.Quantum.Synthesis.norm_eval_compileDyadicGate_sub_le`,
  `Cslib.Quantum.Synthesis.norm_eval_compileDyadicCodes_sub_le`,
  `Cslib.Quantum.Synthesis.norm_eval_compileDyadicCodesInvEps_sub_le`,
  `Cslib.Quantum.Synthesis.norm_run_compileDyadicCodesInvEps_sub_le`: gate-by-gate and full-circuit
  `ℓ²` approximation bounds with clean-ancilla restoration.
* `Cslib.Quantum.Synthesis.abs_measureProb_eval_compileDyadicCodesInvEps_sub_le`,
  `Cslib.Quantum.Synthesis.closeTo_measureOut_compileDyadicCodesInvEps`,
  `Cslib.Quantum.Synthesis.closeTo_measureOut_run_compileDyadicCodesInvEps`: measurement-probability
  and total-variation (`CloseTo`) transfer on the `m` data qubits.
* `Cslib.Quantum.Synthesis.computableInPolyTime_compileDyadicCodes`,
  `Cslib.Quantum.Synthesis.computableInPolyTime_compileDyadicCodesInvEps`,
  `Cslib.Quantum.Synthesis.compileDyadicToUniformFamily_width`,
  `Cslib.Quantum.Synthesis.compileDyadicToUniformFamily_gates`,
  `Cslib.Quantum.Synthesis.abs_acceptProb_compileDyadicToUniformFamily_sub_le`: native multi-tape
  `ComputableInPolyTime` uniformity, family projections, and acceptance-probability closeness.
* `Cslib.Quantum.Synthesis.compileDyadicCodesInvEps_qftNDCodes_spec`,
  `Cslib.Quantum.Synthesis.exists_gateCode_coherentAffineQFT`,
  `Cslib.Quantum.Synthesis.exists_gateCode_gaussianStatePrepFamily`: native `{H, NOT, CNOT,
  Toffoli}` instantiations for the `n`-D QFT, the coherent affine-shift QFT pipeline, and 1-D
  discrete Gaussian state preparation.

## References

* [D. Aharonov, *A simple proof that Toffoli and Hadamard are quantum universal*][Aharonov2003],
  arXiv:quant-ph/0301040v1
* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
* [Y. Shi, *Both Toffoli and Controlled-NOT need little help to do universal quantum
  computation*][Shi2003], §4.2 (arXiv:quant-ph/0205115v2)
-/

namespace Cslib.Quantum.Synthesis

open GateCode Turing.MultiTapeTM Cslib.Probability

public section

/-! ### 1. Real-encoded clean-ancilla state embedding -/

/-- Embed the real encoding of an `m`-qubit state `ψ` into wires `0 .. m` of a `W`-qubit register
(`m + 1 ≤ W`), setting every ancilla wire `m + 1 .. W - 1` to `|0⟩`. -/
@[expose] noncomputable def embedRealEncode {m W : ℕ} (hW : m + 1 ≤ W) (ψ : Qubits m) : Qubits W :=
  embedState (blockEmb 0 (by omega : 0 + (m + 1) ≤ W)) (fun _ => false) (realEncode ψ)

private theorem agreeOff_blockEmb_zero_iff {p W : ℕ} (h : 0 + p ≤ W) (y : Fin W → Bool) :
    AgreeOff (blockEmb 0 h) y (fun _ => false) ↔ ∀ j : Fin W, p ≤ j.val → y j = false := by
  refine ⟨fun hA j hj => hA j fun i hi => by
    have := congrArg Fin.val hi
    simp only [blockEmb_apply_val, Nat.add_zero] at this
    omega, fun hF j hj => hF j (by
      by_contra hlt
      exact hj ⟨j.val, by omega⟩ (Fin.ext (by simp)))⟩

private theorem agreeOff_blockEmb_zero_update {p W : ℕ} (h : 0 + p ≤ W) {q : Fin W}
    (hq : q.val < p) (y : Fin W → Bool) (b : Bool) :
    AgreeOff (blockEmb 0 h) (Function.update y q b) (fun _ => false) ↔
      AgreeOff (blockEmb 0 h) y (fun _ => false) := by
  rw [agreeOff_blockEmb_zero_iff, agreeOff_blockEmb_zero_iff]
  exact forall₂_congr fun j hj => by
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by omega))]

private theorem readBit_eq_false_of_embedRealEncode_ne_zero {m W : ℕ} (hW : m + 1 ≤ W)
    {ψ : Qubits m} {y : Fin W → Bool} (hy : (embedRealEncode hW ψ).ofLp y ≠ 0) {i : ℕ}
    (hi : m + 1 ≤ i) : readBit y i = false := by
  have hA : AgreeOff (blockEmb 0 (by omega : 0 + (m + 1) ≤ W)) y (fun _ => false) := by
    by_contra hnot
    exact hy (by simp [embedRealEncode, embedState_apply, hnot])
  by_cases hiW : i < W
  · rw [readBit_of_lt y hiW]
    exact (agreeOff_blockEmb_zero_iff _ y).mp hA ⟨i, hiW⟩ hi
  · exact readBit_of_le y (Nat.le_of_not_lt hiW)

/-- `embedRealEncode` preserves the Euclidean norm: `‖embedRealEncode hW ψ‖ = ‖ψ‖`. -/
theorem norm_embedRealEncode {m W : ℕ} (hW : m + 1 ≤ W) (ψ : Qubits m) :
    ‖embedRealEncode hW ψ‖ = ‖ψ‖ := by
  rw [embedRealEncode, LinearIsometry.norm_map]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [← measureProb_univ, ← measureProb_univ, ← measureProb_realEncode ψ Finset.univ]
  simp

/-- `embedRealEncode` is additive and preserves differences. -/
theorem embedRealEncode_sub {m W : ℕ} (hW : m + 1 ≤ W) (ψ φ : Qubits m) :
    embedRealEncode hW (ψ - φ) = embedRealEncode hW ψ - embedRealEncode hW φ := by
  rw [embedRealEncode, embedRealEncode, embedRealEncode, ← map_sub]
  congr 1
  ext z
  simp only [WithLp.ofLp_sub, Pi.sub_apply, realEncode_apply]
  split_ifs <;> simp

/-- On a basis input state `|x 0…0⟩` with `x.length ≤ m`, `embedRealEncode` yields `|x 0…0⟩` on
`W` qubits. -/
theorem embedRealEncode_ket_inputState {m W : ℕ} (hW : m + 1 ≤ W) {x : List Bool}
    (hx : x.length ≤ m) :
    embedRealEncode hW (ket (inputState m x)) = ket (inputState W x) := by
  rw [embedRealEncode, realEncode_ket, embedState_ket]
  congr 1
  funext j
  by_cases hj : j.val < m + 1
  · have hjeq : j = blockEmb 0 (by omega : 0 + (m + 1) ≤ W) ⟨j.val, hj⟩ := Fin.ext (by simp)
    conv_lhs => rw [hjeq, glue_apply_emb]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
    · have : (⟨j.val, hj⟩ : Fin (m + 1)) = (⟨j.val, hlt⟩ : Fin m).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
      rfl
    · have : (⟨j.val, hj⟩ : Fin (m + 1)) = Fin.last m := Fin.ext heq
      rw [this, Fin.snoc_last, inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), Option.getD_none]
  · rw [glue_of_not _ _ _ fun i hi => hj (by
        have := congrArg Fin.val hi
        simp only [blockEmb_apply_val, Nat.add_zero] at this
        omega), inputState, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega), Option.getD_none]

/-- On any real-amplitude superposition of computational-basis input states fitting into `m` qubits,
`embedRealEncode` leaves the real-encoding qubit `m` and all ancillas in `|0⟩`. -/
theorem embedRealEncode_sum_ofReal_smul {ι : Type*} {m W : ℕ} (hW : m + 1 ≤ W) (S : Finset ι)
    (c : ι → ℝ) (f : ι → List Bool) (hf : ∀ i ∈ S, (f i).length ≤ m) :
    embedRealEncode hW (∑ i ∈ S, (c i : ℂ) • ket (inputState m (f i))) =
      ∑ i ∈ S, (c i : ℂ) • ket (inputState W (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    ext y
    simp [embedRealEncode, embedState_apply, realEncode_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : ∀ ψ φ : Qubits m,
        embedRealEncode hW (ψ + φ) = embedRealEncode hW ψ + embedRealEncode hW φ := fun ψ φ => by
      rw [embedRealEncode, embedRealEncode, embedRealEncode, ← map_add]
      congr 1
      ext z
      simp only [WithLp.ofLp_add, Pi.add_apply, realEncode_apply]
      split_ifs <;> simp
    have hsmul : embedRealEncode hW ((c a : ℂ) • ket (inputState m (f a))) =
        (c a : ℂ) • ket (inputState W (f a)) := by
      rw [← embedRealEncode_ket_inputState hW (hf a (Finset.mem_insert_self a s)),
        embedRealEncode, embedRealEncode, ← map_smul]
      congr 1
      ext z
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, realEncode_apply, ket_apply]
      by_cases hx : Fin.init z = inputState m (f a) <;> cases z (Fin.last m) <;> simp [hx]
    rw [hadd, hsmul, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Measuring the first `m` qubits of `embedRealEncode hW ψ` gives the exact same event
probabilities as measuring `ψ`. -/
theorem measureProb_embedRealEncode {m W : ℕ} (hW : m + 1 ≤ W) (ψ : Qubits m)
    (S : Finset (Fin m → Bool)) :
    measureProb (embedRealEncode hW ψ)
        (Finset.univ.filter fun y => y ∘ Fin.castLE (Nat.le_of_succ_le hW) ∈ S) =
      measureProb ψ S := by
  set e : Fin (m + 1) ↪ Fin W := blockEmb 0 (by omega : 0 + (m + 1) ≤ W)
  have hinit (y : Fin W → Bool) : Fin.init (y ∘ e) = y ∘ Fin.castLE (Nat.le_of_succ_le hW) :=
    funext fun i => congrArg y (Fin.ext (by simp [e]))
  rw [measureProb, Finset.sum_filter]
  have hrew : (∑ y : Fin W → Bool,
      if y ∘ Fin.castLE (Nat.le_of_succ_le hW) ∈ S then ‖(embedRealEncode hW ψ).ofLp y‖ ^ 2
      else 0) =
    ∑ y : Fin W → Bool,
      if AgreeOff e y (fun _ => false) then
        if Fin.init (y ∘ e) ∈ S then ‖(realEncode ψ).ofLp (y ∘ e)‖ ^ 2 else 0
      else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [embedRealEncode, embedState_apply, ← hinit y]
    split_ifs <;> simp [e]
  rw [hrew, sum_agreeOff_comp e (fun _ => false)
    (fun z => if Fin.init z ∈ S then ‖(realEncode ψ).ofLp z‖ ^ 2 else 0),
    ← Finset.sum_filter, ← measureProb, measureProb_realEncode]

/-- Any classical readout of the first `m` qubits has the exact same distribution on
`embedRealEncode hW ψ` as on `ψ`. -/
theorem measureOut_embedRealEncode {β : Type*} {m W : ℕ} (hW : m + 1 ≤ W)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) (out : (Fin m → Bool) → β) :
    measureOut (embedRealEncode hW ψ) (by rw [norm_embedRealEncode, hψ])
        (fun y => out (y ∘ Fin.castLE (Nat.le_of_succ_le hW))) =
      measureOut ψ hψ out := by
  classical
  ext b
  rw [measureOut_eq_ofReal_measureProb, measureOut_eq_ofReal_measureProb]
  congr 1
  have hfilt : (Finset.univ.filter fun y : Fin W → Bool =>
      out (y ∘ Fin.castLE (Nat.le_of_succ_le hW)) = b) =
    Finset.univ.filter fun y =>
      y ∘ Fin.castLE (Nat.le_of_succ_le hW) ∈ Finset.univ.filter fun x => out x = b := by
    ext y
    simp
  rw [hfilt]
  exact measureProb_embedRealEncode hW ψ _

/-! ### 2. Compiler definitions, well-formedness, wire footprint, and gate counts -/

/-- Total qubit width required to compile an `m`-qubit `DyadicGateCode` circuit at precision `k`:
`m` data qubits (`0 .. m - 1`), `1` real-encoding qubit (`m`), and `realRotAncillas 2 k = 4 * k + 4`
clean ancillas (`m + 1 .. m + 4 * k + 4`). -/
@[expose] def dyadicCompileWidth (m k : ℕ) : ℕ :=
  m + 1 + realRotAncillas 2 k

/-- The compiled register always has at least `m + 1` qubits (the `m` data qubits plus the
real-encoding qubit `m`). -/
theorem le_dyadicCompileWidth (m k : ℕ) : m + 1 ≤ dyadicCompileWidth m k := by
  simp only [dyadicCompileWidth, realRotAncillas]
  omega

/-- Precision exponent `k = Nat.clog 2 (invEps * numGates) + 4` giving total `ℓ²` error at most
`1 / invEps` across `numGates` compiled dyadic gates. -/
@[expose] def dyadicCompilePrec (invEps numGates : ℕ) : ℕ :=
  Nat.clog 2 (invEps * numGates) + 4

/-- Compile a single `DyadicGateCode` on `m` data qubits (encoding qubit `m`, clean ancillas
starting at `m + 1`) into native `GateCode` (`{H, NOT, CNOT, Toffoli}`) at precision `k`. -/
def compileDyadicGate (m k : ℕ) : DyadicGateCode → List GateCode
  | .base c => PhaseGateCode.realCodes m c
  | .rotZ t num logDen =>
      [⟨false, m, [t]⟩] ++
        dyadicRealRotCodes [] m (m + 1) k (-num) (logDen + 1) ++
        [⟨false, m, [t]⟩]
  | .rotY t num logDen =>
      dyadicRealRotCodes [] t (m + 1) k num (logDen + 1)
  | .ctrlPhase c t num logDen =>
      dyadicRealRotCodes [c, t] m (m + 1) k num logDen

/-- Compile a `List DyadicGateCode` on `m` data qubits into native `GateCode` at precision `k`. -/
def compileDyadicCodes (m k : ℕ) (gs : List DyadicGateCode) : List GateCode :=
  gs.flatMap (compileDyadicGate m k)

/-- Compile a `List DyadicGateCode` on `m` data qubits into native `GateCode` with target inverse
error `invEps` (selecting `k = dyadicCompilePrec invEps gs.length`). -/
def compileDyadicCodesInvEps (m invEps : ℕ) (gs : List DyadicGateCode) : List GateCode :=
  compileDyadicCodes m (dyadicCompilePrec invEps gs.length) gs

/-- Every gate emitted by `compileDyadicGate` for a well-formed dyadic gate on `m` qubits is well
formed on `W ≥ dyadicCompileWidth m k` qubits. -/
theorem wellFormed_compileDyadicGate {m k W : ℕ} {g : DyadicGateCode} (hg : g.WellFormed m)
    (hW : dyadicCompileWidth m k ≤ W) :
    ∀ gc ∈ compileDyadicGate m k g, gc.WellFormed W := by
  have hW1 : m + 1 ≤ W := (le_dyadicCompileWidth m k).trans hW
  have hanc0 : m + 1 + realRotAncillas ([] : List ℕ).length k ≤ W := by
    simp only [dyadicCompileWidth, realRotAncillas, List.length_nil] at hW ⊢
    omega
  have hanc2 : m + 1 + realRotAncillas ([0, 1] : List ℕ).length k ≤ W := by
    simpa only [dyadicCompileWidth, List.length_cons, List.length_nil] using hW
  cases g with
  | base c =>
    intro gc hgc
    have hwf := PhaseGateCode.wellFormed_toRealCodes (m := m) (gs := [c])
      (fun c' hc' => (List.mem_singleton.mp hc').symm ▸ hg) gc
      (by simpa [compileDyadicGate, PhaseGateCode.toRealCodes] using hgc)
    exact hwf.mono hW1
  | rotZ t num logDen =>
    intro gc hgc
    have ht : t < m := hg
    have hcnot : GateCode.WellFormed W ⟨false, m, [t]⟩ :=
      GateCode.wellFormed_cnot (by omega) (by omega) (by omega)
    simp only [compileDyadicGate, List.mem_append, List.mem_singleton] at hgc
    rcases hgc with (rfl | hrot) | rfl
    · exact hcnot
    · exact wellFormed_dyadicRealRotCodes (-num) (logDen + 1) (by omega) (by simp) hanc0 gc hrot
    · exact hcnot
  | rotY t num logDen =>
    have ht : t < m := hg
    exact wellFormed_dyadicRealRotCodes num (logDen + 1) (by omega) (by simp) hanc0
  | ctrlPhase c t num logDen =>
    obtain ⟨hc, ht, _⟩ := hg
    exact wellFormed_dyadicRealRotCodes num logDen (by omega) (by simp; omega)
      (by simpa only [List.length_cons, List.length_nil] using hanc2)

/-- Every gate emitted by `compileDyadicCodes` for well-formed dyadic codes on `m` qubits is well
formed on `W ≥ dyadicCompileWidth m k` qubits. -/
theorem wellFormed_compileDyadicCodes {m k W : ℕ} {gs : List DyadicGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) (hW : dyadicCompileWidth m k ≤ W) :
    ∀ gc ∈ compileDyadicCodes m k gs, gc.WellFormed W := by
  intro gc hgc
  obtain ⟨g, hg, hmem⟩ := List.mem_flatMap.mp hgc
  exact wellFormed_compileDyadicGate (hgs g hg) hW gc hmem

/-- Every gate emitted by `compileDyadicCodesInvEps` for well-formed dyadic codes on `m` qubits is
well formed on `W ≥ dyadicCompileWidth m (dyadicCompilePrec invEps gs.length)` qubits. -/
theorem wellFormed_compileDyadicCodesInvEps {m invEps W : ℕ} {gs : List DyadicGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m)
    (hW : dyadicCompileWidth m (dyadicCompilePrec invEps gs.length) ≤ W) :
    ∀ gc ∈ compileDyadicCodesInvEps m invEps gs, gc.WellFormed W :=
  wellFormed_compileDyadicCodes hgs hW

/-- Per-gate length bound for `compileDyadicGate`: at most `132 * (k + 1) * 2 ^ k + 24` native
gates. -/
theorem length_compileDyadicGate_le (m k : ℕ) (g : DyadicGateCode) :
    (compileDyadicGate m k g).length ≤ 132 * (k + 1) * 2 ^ k + 24 := by
  cases g with
  | base c =>
    have h4 : (PhaseGateCode.realCodes m c).length ≤ 4 := by
      have := PhaseGateCode.length_toRealCodes_le m [c]
      simpa [PhaseGateCode.toRealCodes] using this
    exact h4.trans (by omega)
  | rotZ t num logDen =>
    have h := length_dyadicRealRotCodes_le [] m (m + 1) k (-num) (logDen + 1)
    simp only [compileDyadicGate, List.length_append, List.length_singleton, List.length_nil] at h ⊢
    omega
  | rotY t num logDen =>
    have h := length_dyadicRealRotCodes_le [] t (m + 1) k num (logDen + 1)
    simp only [compileDyadicGate, List.length_nil] at h ⊢
    omega
  | ctrlPhase c t num logDen =>
    have h := length_dyadicRealRotCodes_le [c, t] m (m + 1) k num logDen
    simpa only [compileDyadicGate, List.length_cons, List.length_nil] using h

/-- Full-circuit gate-count bound for `compileDyadicCodes`. -/
theorem length_compileDyadicCodes_le (m k : ℕ) (gs : List DyadicGateCode) :
    (compileDyadicCodes m k gs).length ≤ gs.length * (132 * (k + 1) * 2 ^ k + 24) :=
  List.length_flatMap_le fun g _ => length_compileDyadicGate_le m k g

/-- Explicit polynomial gate-count bound `O(|gs|² · invEps · log(|gs| · invEps))` for
`compileDyadicCodesInvEps`. -/
theorem length_compileDyadicCodesInvEps_le (m : ℕ) {invEps : ℕ} (hN : 0 < invEps)
    (gs : List DyadicGateCode) :
    (compileDyadicCodesInvEps m invEps gs).length ≤
      gs.length * (4224 * (Nat.clog 2 (invEps * gs.length) + 5) * (invEps * gs.length) + 24) := by
  rcases Nat.eq_zero_or_pos gs.length with h0 | hpos
  · rw [List.length_eq_zero_iff.mp h0]
    simp [compileDyadicCodesInvEps, compileDyadicCodes]
  · have hM : 0 < invEps * gs.length := Nat.mul_pos hN hpos
    refine List.length_flatMap_le fun g _ => ?_
    cases g with
    | base c =>
      have h4 : (PhaseGateCode.realCodes m c).length ≤ 4 := by
        have := PhaseGateCode.length_toRealCodes_le m [c]
        simpa [PhaseGateCode.toRealCodes] using this
      exact h4.trans (by omega)
    | rotZ t num logDen =>
      have h := length_dyadicRealRotCodes_invEps_le [] m (m + 1) hM (-num) (logDen + 1)
      simp only [compileDyadicGate, dyadicCompilePrec, List.length_append, List.length_singleton,
        List.length_nil] at h ⊢
      omega
    | rotY t num logDen =>
      have h := length_dyadicRealRotCodes_invEps_le [] t (m + 1) hM num (logDen + 1)
      simp only [compileDyadicGate, dyadicCompilePrec, List.length_nil] at h ⊢
      omega
    | ctrlPhase c t num logDen =>
      have h := length_dyadicRealRotCodes_invEps_le [c, t] m (m + 1) hM num logDen
      simpa only [compileDyadicGate, dyadicCompilePrec, List.length_cons, List.length_nil] using h

/-! ### 3. Gate-by-gate and full-circuit `ℓ²` and measurement-distribution accuracy -/

private theorem two_mul_dyadicAngle_succ (num : ℤ) (logDen : ℕ) :
    2 * dyadicAngle num (logDen + 1) = dyadicAngle num logDen := by
  simp only [dyadicAngle, pow_succ]
  ring

private theorem realEncode_exp_mul (θ : ℝ) (a : ℂ) (b : Bool) :
    (if b then ((Complex.exp (Complex.I * (θ : ℂ)) * a).im : ℂ)
      else ((Complex.exp (Complex.I * (θ : ℂ)) * a).re : ℂ)) =
      if b then (Real.sin θ : ℂ) * (a.re : ℂ) + (Real.cos θ : ℂ) * (a.im : ℂ)
      else (Real.cos θ : ℂ) * (a.re : ℂ) - (Real.sin θ : ℂ) * (a.im : ℂ) := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, zero_add, sub_zero, Complex.ofReal_sub, Complex.ofReal_mul]
  · simp only [↓reduceIte, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add, sub_zero, Complex.ofReal_add, Complex.ofReal_mul]
    ring

/-- Rotating the real-encoding qubit `m` by `2 * α` under controls `ctrls` below `m` multiplies
each active basis amplitude of `ψ` by `exp(i α)` through `embedRealEncode`. -/
private theorem ctrlRotY_last_embedRealEncode {m W : ℕ} (hW : m + 1 ≤ W) {ctrls : List ℕ}
    (hctrls : ∀ c ∈ ctrls, c < m) (α : ℝ) (ψ : Qubits m) :
    ctrlRotY ctrls ⟨m, by omega⟩ (2 * α) (embedRealEncode hW ψ) =
      embedRealEncode hW (WithLp.toLp 2 fun x =>
        (if ctrls.all (readBit x) then Complex.exp (Complex.I * (α : ℂ)) else 1) * ψ.ofLp x) := by
  set e : Fin (m + 1) ↪ Fin W := blockEmb 0 (by omega : 0 + (m + 1) ≤ W)
  have hm_not : m ∉ ctrls := fun h => (hctrls m h).ne rfl
  ext y
  rw [ctrlRotY_apply hm_not, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), embedRealEncode,
    embedRealEncode]
  simp only [embedState_apply,
    agreeOff_blockEmb_zero_update _ (by simp : (⟨m, by omega⟩ : Fin W).val < m + 1)]
  by_cases hA : AgreeOff e y (fun _ => false)
  · simp only [e] at hA
    simp only [hA, ↓reduceIte]
    set x : Fin m → Bool := Fin.init (y ∘ e)
    have hupd (b : Bool) : Function.update y ⟨m, by omega⟩ b ∘ e = Fin.snoc x b := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [e, show e (Fin.last m) = ⟨m, by omega⟩ from Fin.ext (by simp [e])]
      · have hne : e j.castSucc ≠ ⟨m, by omega⟩ := by simp [Fin.ext_iff, e, j.isLt.ne]
        simp only [Function.comp_apply, Function.update_of_ne hne, Fin.snoc_castSucc]
        rfl
    have hall : ctrls.all (readBit y) = ctrls.all (readBit x) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall₂_congr fun c hc => ?_
      have hcm := hctrls c hc
      rw [readBit_of_lt y (by omega : c < W), readBit_of_lt x hcm]
      exact Eq.congr_left (congrArg y (Fin.ext (by simp [e])))
    have hlast : (y ∘ e) (Fin.last m) = y ⟨m, by omega⟩ := congrArg y (Fin.ext (by simp [e]))
    change (if ctrls.all (readBit y) = true then
        if y ⟨m, by omega⟩ = true then
          (Real.sin α : ℂ) * (realEncode ψ).ofLp (Function.update y ⟨m, by omega⟩ false ∘ e) +
            (Real.cos α : ℂ) * (realEncode ψ).ofLp (Function.update y ⟨m, by omega⟩ true ∘ e)
        else
          (Real.cos α : ℂ) * (realEncode ψ).ofLp (Function.update y ⟨m, by omega⟩ false ∘ e) -
            (Real.sin α : ℂ) * (realEncode ψ).ofLp (Function.update y ⟨m, by omega⟩ true ∘ e)
      else (realEncode ψ).ofLp (y ∘ e)) =
      (realEncode (WithLp.toLp 2 fun x =>
        (if ctrls.all (readBit x) then Complex.exp (Complex.I * (α : ℂ)) else 1) * ψ.ofLp x)).ofLp
        (y ∘ e)
    rw [hupd false, hupd true, realEncode_apply_snoc, realEncode_apply_snoc, realEncode_apply,
      realEncode_apply, hlast, hall, WithLp.ofLp_toLp]
    change (if ctrls.all (readBit x) = true then
        if y ⟨m, by omega⟩ = true then
          (Real.sin α : ℂ) * ((ψ.ofLp x).re : ℂ) + (Real.cos α : ℂ) * ((ψ.ofLp x).im : ℂ)
        else
          (Real.cos α : ℂ) * ((ψ.ofLp x).re : ℂ) - (Real.sin α : ℂ) * ((ψ.ofLp x).im : ℂ)
      else if y ⟨m, by omega⟩ = true then ((ψ.ofLp x).im : ℂ) else ((ψ.ofLp x).re : ℂ)) =
      if y ⟨m, by omega⟩ = true then
        (((if ctrls.all (readBit x) = true then Complex.exp (Complex.I * (α : ℂ)) else 1) *
          ψ.ofLp x).im : ℂ)
      else
        (((if ctrls.all (readBit x) = true then Complex.exp (Complex.I * (α : ℂ)) else 1) *
          ψ.ofLp x).re : ℂ)
    cases ctrls.all (readBit x)
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    · simpa only [↓reduceIte] using (realEncode_exp_mul α (ψ.ofLp x) (y ⟨m, by omega⟩)).symm
  · simp only [e] at hA
    simp [hA]

private theorem eval_cnot_embedRealEncode {m W t : ℕ} (ht : t < m) (hW : m + 1 ≤ W)
    (ψ : Qubits m) :
    Circuit.eval (Circuit.ofCodes W [⟨false, m, [t]⟩]) (embedRealEncode hW ψ) =
      embedRealEncode hW (WithLp.toLp 2 fun x =>
        if x ⟨t, ht⟩ then ⟨(ψ.ofLp x).im, (ψ.ofLp x).re⟩ else ψ.ofLp x) := by
  have hmW : m < W := by omega
  have htW : t < W := by omega
  have hwf : GateCode.WellFormed W ⟨false, m, [t]⟩ := GateCode.wellFormed_cnot hmW htW (by omega)
  obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf)
  have hne : (⟨t, htW⟩ : Fin W) ≠ ⟨m, hmW⟩ := by simp [Fin.ext_iff, ht.ne]
  have hinv : Function.Involutive
      (fun z : Fin W → Bool => Function.update z ⟨m, hmW⟩ (z ⟨m, hmW⟩ ^^ z ⟨t, htW⟩)) := fun z => by
    funext i
    by_cases hi : i = ⟨m, hmW⟩
    · subst hi
      simp [Function.update_of_ne hne]
    · simp [hi]
  have hket (z : Fin W → Bool) : pg.eval (ket z) =
      ket (Function.update z ⟨m, hmW⟩ (z ⟨m, hmW⟩ ^^ z ⟨t, htW⟩)) := by
    rw [GateCode.eval_toPlacedGate_ket hpg hmW]
    simp [List.getD_eq_getElem?_getD, htW]
  set e : Fin (m + 1) ↪ Fin W := blockEmb 0 (by omega : 0 + (m + 1) ≤ W)
  ext y
  simp only [Circuit.ofCodes, List.filterMap_cons, hpg, List.filterMap_nil, Circuit.eval_cons,
    Circuit.eval_nil]
  rw [pg.eval_apply_of_involutive hinv hket, embedRealEncode, embedRealEncode]
  simp only [embedState_apply,
    agreeOff_blockEmb_zero_update _ (by simp : (⟨m, hmW⟩ : Fin W).val < m + 1)]
  by_cases hA : AgreeOff e y (fun _ => false)
  · simp only [e] at hA
    simp only [hA, ↓reduceIte, realEncode_apply]
    set y' : Fin W → Bool := Function.update y ⟨m, hmW⟩ (y ⟨m, hmW⟩ ^^ y ⟨t, htW⟩)
    have hinit : Fin.init (y' ∘ e) = Fin.init (y ∘ e) := funext fun j => by
      have hne' : e j.castSucc ≠ ⟨m, hmW⟩ := by simp [Fin.ext_iff, e, j.isLt.ne]
      simp only [Fin.init, Function.comp_apply, y', Function.update_of_ne hne']
    have hlast : (y ∘ e) (Fin.last m) = y ⟨m, hmW⟩ := congrArg y (Fin.ext (by simp [e]))
    have hlast' : (y' ∘ e) (Fin.last m) = (y ⟨m, hmW⟩ ^^ y ⟨t, htW⟩) := by
      simp [y', show e (Fin.last m) = ⟨m, hmW⟩ from Fin.ext (by simp [e])]
    have hyt : Fin.init (y ∘ e) ⟨t, ht⟩ = y ⟨t, htW⟩ := congrArg y (Fin.ext (by simp [e]))
    change (if (y' ∘ e) (Fin.last m) = true then ((ψ.ofLp (Fin.init (y' ∘ e))).im : ℂ)
        else ((ψ.ofLp (Fin.init (y' ∘ e))).re : ℂ)) =
      if (y ∘ e) (Fin.last m) = true
      then ((if Fin.init (y ∘ e) ⟨t, ht⟩ = true
          then (⟨(ψ.ofLp (Fin.init (y ∘ e))).im, (ψ.ofLp (Fin.init (y ∘ e))).re⟩ : ℂ)
          else ψ.ofLp (Fin.init (y ∘ e))).im : ℂ)
      else ((if Fin.init (y ∘ e) ⟨t, ht⟩ = true
          then (⟨(ψ.ofLp (Fin.init (y ∘ e))).im, (ψ.ofLp (Fin.init (y ∘ e))).re⟩ : ℂ)
          else ψ.ofLp (Fin.init (y ∘ e))).re : ℂ)
    rw [hinit, hlast, hlast', hyt]
    cases y ⟨t, htW⟩ <;> cases y ⟨m, hmW⟩ <;> simp
  · simp only [e] at hA
    simp [hA]

private theorem eval_compileDyadicGate_base {m k W : ℕ} {c : PhaseGateCode} (hc : c.WellFormed m)
    (hW : dyadicCompileWidth m k ≤ W) (ψ : Qubits m) :
    Circuit.eval (Circuit.ofCodes W (compileDyadicGate m k (.base c)))
        (embedRealEncode ((le_dyadicCompileWidth m k).trans hW) ψ) =
      embedRealEncode ((le_dyadicCompileWidth m k).trans hW)
        (Circuit.eval (Circuit.ofDyadicCodes m [.base c]) ψ) := by
  have hW1 : 0 + (m + 1) ≤ W := by
    have := (le_dyadicCompileWidth m k).trans hW
    omega
  have hwf := PhaseGateCode.wellFormed_toRealCodes (m := m) (gs := [c]) (by simpa using hc)
  have hshift := Circuit.ofCodes_map_shift (o := 0) hW1 hwf
  have hmap0 : (PhaseGateCode.toRealCodes m [c]).map (GateCode.shift 0) =
      PhaseGateCode.toRealCodes m [c] :=
    (List.map_congr_left fun g _ => GateCode.shift_zero g).trans (List.map_id _)
  rw [hmap0] at hshift
  have hto : PhaseGateCode.toRealCodes m [c] = PhaseGateCode.realCodes m c := by
    simp [PhaseGateCode.toRealCodes]
  rw [compileDyadicGate, ← hto, hshift, embedRealEncode, Circuit.eval_mapWires_embedState,
    (PhaseGateCode.realSimulates_toRealCodes (gs := [c]) (by simpa using hc)).eval_realEncode ψ]
  rfl

private theorem eval_rotY_ideal {m W : ℕ} {t : ℕ} (ht : t < m) (hW : m + 1 ≤ W)
    (num : ℤ) (logDen : ℕ) (ψ : Qubits m) :
    ctrlRotY [] ⟨t, by omega⟩ (2 * dyadicAngle num (logDen + 1)) (embedRealEncode hW ψ) =
      embedRealEncode hW (Circuit.eval (Circuit.ofDyadicCodes m [.rotY t num logDen]) ψ) := by
  rw [two_mul_dyadicAngle_succ, ctrlRotY_nil]
  let pg : PlacedGate m := ⟨1, rotY (dyadicAngle num logDen), wire1 ⟨t, ht⟩⟩
  have hreal : ∀ y x, ((pg.gate : Matrix (Fin pg.arity → Bool) (Fin pg.arity → Bool) ℂ) y x).im =
      0 := fun y x => by
    simp only [pg, rotY_apply]
    split_ifs <;> simp only [Complex.ofReal_im, Complex.neg_im, neg_zero]
  have hemb : ((wire1 ⟨t, ht⟩).trans Fin.castSuccEmb).trans
      (blockEmb 0 (by omega : 0 + (m + 1) ≤ W)) = wire1 ⟨t, by omega⟩ :=
    Function.Embedding.ext fun i => Fin.ext (by simp [wire1_apply, blockEmb])
  have hmw := Circuit.eval_mapWires_embedState [pg.mapWires Fin.castSuccEmb]
    (blockEmb 0 (by omega : 0 + (m + 1) ≤ W)) (fun _ => false) (realEncode ψ)
  rw [(pg.realSimulates_mapWires_castSuccEmb hreal).eval_realEncode ψ] at hmw
  simpa [embedRealEncode, Circuit.ofDyadicCodes, DyadicGateCode.toPlacedGate?, ht, pg,
    PlacedGate.mapWires, PlacedGate.eval, PlacedGate.matrix, hemb] using hmw

private theorem eval_ctrlPhase_ideal {m W : ℕ} {c t : ℕ} {num : ℤ} {logDen : ℕ}
    (hg : DyadicGateCode.WellFormed m (.ctrlPhase c t num logDen)) (hW : m + 1 ≤ W)
    (ψ : Qubits m) :
    ctrlRotY [c, t] ⟨m, by omega⟩ (2 * dyadicAngle num logDen) (embedRealEncode hW ψ) =
      embedRealEncode hW
        (Circuit.eval (Circuit.ofDyadicCodes m [.ctrlPhase c t num logDen]) ψ) := by
  rw [ctrlRotY_last_embedRealEncode hW (by simp [hg.1, hg.2.1])]
  congr 1
  ext x
  rw [Circuit.ofDyadicCodes_singleton hg, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
    unitaryEquiv_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp]
  simp_rw [DyadicGateCode.matrix_toPlacedGate_ctrlPhase hg, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq _ x, ite_eq_left (Finset.mem_univ x), List.all_cons, List.all_cons,
    List.all_nil, Bool.and_true, readBit_of_lt x hg.1, readBit_of_lt x hg.2.1]

private theorem eval_rotZ_ideal {m W : ℕ} {t : ℕ} (ht : t < m) (hW : m + 1 ≤ W)
    (num : ℤ) (logDen : ℕ) (ψ : Qubits m) :
    let cnot := Circuit.ofCodes W [⟨false, m, [t]⟩]
    cnot.eval (ctrlRotY [] ⟨m, by omega⟩ (2 * dyadicAngle (-num) (logDen + 1))
        (cnot.eval (embedRealEncode hW ψ))) =
      embedRealEncode hW (Circuit.eval (Circuit.ofDyadicCodes m [.rotZ t num logDen]) ψ) := by
  intro cnot
  set θ : ℝ := dyadicAngle num logDen with hθ
  rw [two_mul_dyadicAngle_succ, dyadicAngle_neg, show -θ = 2 * (-(θ / 2)) by ring,
    eval_cnot_embedRealEncode ht hW, ctrlRotY_last_embedRealEncode hW (by simp),
    eval_cnot_embedRealEncode ht hW]
  congr 1
  ext x
  rw [Circuit.ofDyadicCodes_singleton (g := .rotZ t num logDen) ht, Circuit.eval_cons,
    Circuit.eval_nil, PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    WithLp.ofLp_toLp, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · simp only [DyadicGateCode.toPlacedGate, DyadicGateCode.toPlacedGate?, ht, ↓reduceDIte,
      Option.get_some, PlacedGate.matrix_apply, rotZ_apply, Function.comp_apply, wire1_apply,
      implies_true, List.all_nil, ↓reduceIte, ← hθ]
    by_cases hxt : x ⟨t, ht⟩ = true
    · simp only [hxt, ↓reduceIte]
      rw [mul_comm Complex.I ((-(θ / 2) : ℝ) : ℂ),
        show Complex.I * ((θ : ℂ) / 2) = ((θ / 2 : ℝ) : ℂ) * Complex.I by simp [mul_comm],
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
    · simp [hxt, mul_neg]
  · intro z _ hzx
    simp only [DyadicGateCode.toPlacedGate, DyadicGateCode.toPlacedGate?, ht, ↓reduceDIte,
      Option.get_some, PlacedGate.matrix_apply, rotZ_apply, Function.comp_apply, wire1_apply,
      exists_const]
    by_cases h1 : ∀ j : Fin m, ¬⟨t, ht⟩ = j → x j = z j
    · simp only [↓reduceIte, ite_self, zero_mul, show x ⟨t, ht⟩ ≠ z ⟨t, ht⟩ from fun h => hzx (
        funext fun j => if q : j = ⟨t, ht⟩ then q ▸ h.symm else (h1 j (Ne.symm q)).symm)]
    · simp only [h1, ↓reduceIte, zero_mul]

/-- **Single-gate `ℓ²` approximation bound for `compileDyadicGate`**: on any `m`-qubit state `ψ`,
compiling a well-formed dyadic gate `g` at precision `k` approximates `g` through
`embedRealEncode` within `(14 / 2 ^ k) * ‖ψ‖` (and restores clean ancillas to `|0⟩`). -/
theorem norm_eval_compileDyadicGate_sub_le {m k W : ℕ} {g : DyadicGateCode} (hg : g.WellFormed m)
    (hW : dyadicCompileWidth m k ≤ W) (ψ : Qubits m) :
    ‖Circuit.eval (Circuit.ofCodes W (compileDyadicGate m k g))
        (embedRealEncode ((le_dyadicCompileWidth m k).trans hW) ψ) -
      embedRealEncode ((le_dyadicCompileWidth m k).trans hW)
        (Circuit.eval (Circuit.ofDyadicCodes m [g]) ψ)‖ ≤
      (14 / (2 : ℝ) ^ k) * ‖ψ‖ := by
  have hW1 : m + 1 ≤ W := (le_dyadicCompileWidth m k).trans hW
  have hanc0 : m + 1 + realRotAncillas ([] : List ℕ).length k ≤ W :=
    Nat.le_trans (Nat.add_le_add_left (by simp [realRotAncillas]) _) hW
  have hclean (φ : Qubits m) {n : ℕ} (y) (hy : (embedRealEncode hW1 φ).ofLp y ≠ 0) (i)
      (hi : m + 1 ≤ i) (_ : i < n) := readBit_eq_false_of_embedRealEncode_ne_zero hW1 hy hi
  cases g with
  | base c =>
    rw [eval_compileDyadicGate_base hg hW ψ, sub_self, norm_zero]
    positivity
  | rotZ t num logDen =>
    rw [compileDyadicGate, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.eval_append, ← eval_rotZ_ideal hg hW1 num logDen ψ, ← map_sub, Circuit.norm_eval,
      ← norm_embedRealEncode hW1 ψ,
      ← Circuit.norm_eval (Circuit.ofCodes W [⟨false, m, [t]⟩]) (embedRealEncode hW1 ψ),
      eval_cnot_embedRealEncode hg hW1]
    exact norm_eval_dyadicRealRotCodes_sub_le (ctrls := []) (q := m) (base := m + 1) (k := k)
      (-num) (logDen + 1) (by simp) (by omega) (by simp) hanc0 (embedRealEncode hW1 _) (hclean _)
  | rotY t num logDen =>
    rw [compileDyadicGate, ← eval_rotY_ideal hg hW1 num logDen ψ, ← norm_embedRealEncode hW1 ψ]
    exact norm_eval_dyadicRealRotCodes_sub_le (ctrls := []) (q := t) (base := m + 1) (k := k)
      num (logDen + 1) (by simp) (Nat.lt_succ_of_lt hg) (by simp) hanc0
      (embedRealEncode hW1 ψ) (hclean ψ)
  | ctrlPhase c t num logDen =>
    rw [compileDyadicGate, ← eval_ctrlPhase_ideal hg hW1 ψ, ← norm_embedRealEncode hW1 ψ]
    exact norm_eval_dyadicRealRotCodes_sub_le (ctrls := [c, t]) (q := m) (base := m + 1) (k := k)
      num logDen (by simp [hg.1.ne', hg.2.1.ne']) (by omega)
      (List.forall_mem_cons.mpr ⟨Nat.lt_succ_of_lt hg.1,
        List.forall_mem_singleton.mpr (Nat.lt_succ_of_lt hg.2.1)⟩)
      (by simpa only [dyadicCompileWidth, List.length_cons, List.length_nil] using hW)
      (embedRealEncode hW1 ψ) (hclean ψ)

/-- **Full-circuit `ℓ²` approximation bound for `compileDyadicCodes`**: compiling a well-formed
dyadic circuit `gs` on `m` qubits at precision `k` approximates `Circuit.ofDyadicCodes m gs`
through `embedRealEncode` within `gs.length * (14 / 2 ^ k) * ‖ψ‖` in `ℓ²` norm, restoring all
clean ancillas to `|0⟩`. -/
theorem norm_eval_compileDyadicCodes_sub_le {m k W : ℕ} {gs : List DyadicGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) (hW : dyadicCompileWidth m k ≤ W) (ψ : Qubits m) :
    ‖Circuit.eval (Circuit.ofCodes W (compileDyadicCodes m k gs))
        (embedRealEncode ((le_dyadicCompileWidth m k).trans hW) ψ) -
      embedRealEncode ((le_dyadicCompileWidth m k).trans hW)
        (Circuit.eval (Circuit.ofDyadicCodes m gs) ψ)‖ ≤
      (gs.length : ℝ) * (14 / (2 : ℝ) ^ k) * ‖ψ‖ := by
  have hW1 : m + 1 ≤ W := (le_dyadicCompileWidth m k).trans hW
  induction gs generalizing ψ with
  | nil =>
    simp [compileDyadicCodes, Circuit.ofDyadicCodes]
  | cons g rest ih =>
    have hcons : compileDyadicCodes m k (g :: rest) =
        compileDyadicGate m k g ++ compileDyadicCodes m k rest := rfl
    rw [hcons, Circuit.ofCodes_append, Circuit.eval_append, Circuit.ofDyadicCodes_cons,
      Circuit.eval_append]
    set Cg := Circuit.ofCodes W (compileDyadicGate m k g)
    set Cr := Circuit.ofCodes W (compileDyadicCodes m k rest)
    set Dg := Circuit.ofDyadicCodes m [g]
    set Dr := Circuit.ofDyadicCodes m rest
    have hsplit : Cr.eval (Cg.eval (embedRealEncode hW1 ψ)) -
        embedRealEncode hW1 (Dr.eval (Dg.eval ψ)) =
      Cr.eval (Cg.eval (embedRealEncode hW1 ψ) - embedRealEncode hW1 (Dg.eval ψ)) +
        (Cr.eval (embedRealEncode hW1 (Dg.eval ψ)) -
          embedRealEncode hW1 (Dr.eval (Dg.eval ψ))) := by
      rw [map_sub]
      abel
    rw [hsplit]
    have h1 : ‖Cr.eval (Cg.eval (embedRealEncode hW1 ψ) - embedRealEncode hW1 (Dg.eval ψ))‖ ≤
        (14 / (2 : ℝ) ^ k) * ‖ψ‖ := by
      rw [Circuit.norm_eval]
      exact norm_eval_compileDyadicGate_sub_le (hgs g List.mem_cons_self) hW ψ
    have h2 : ‖Cr.eval (embedRealEncode hW1 (Dg.eval ψ)) -
        embedRealEncode hW1 (Dr.eval (Dg.eval ψ))‖ ≤
        (rest.length : ℝ) * (14 / (2 : ℝ) ^ k) * ‖ψ‖ := by
      have := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) (Dg.eval ψ)
      rwa [Circuit.norm_eval] at this
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    simp only [List.length_cons, Nat.cast_succ]
    ring

private theorem length_mul_fourteen_div_two_pow_prec_le {invEps L : ℕ} {ε : ℝ}
    (hN : 1 ≤ (invEps : ℝ) * ε) :
    (L : ℝ) * (14 / (2 : ℝ) ^ dyadicCompilePrec invEps L) ≤ ε := by
  have hNpos : (0 : ℝ) < (invEps : ℝ) := by
    rcases Nat.eq_zero_or_pos invEps with rfl | h
    · norm_num at hN
    · exact Nat.cast_pos.mpr h
  have hεpos : 0 < ε := by nlinarith
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [hεpos.le]
  · have hclog : ((invEps * L : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (invEps * L) := by
      exact_mod_cast Nat.le_pow_clog one_lt_two (invEps * L)
    rw [Nat.cast_mul] at hclog
    rw [dyadicCompilePrec, mul_div_assoc', div_le_iff₀ (by positivity), pow_add]
    norm_num
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    nlinarith

/-- **`ε`-accuracy `ℓ²` bound for `compileDyadicCodesInvEps`**: whenever `1 ≤ invEps * ε`,
compiling `gs` on `m` qubits at `invEps` approximates `Circuit.ofDyadicCodes m gs` through
`embedRealEncode` within `ε * ‖ψ‖` in `ℓ²` norm. -/
theorem norm_eval_compileDyadicCodesInvEps_sub_le {m invEps W : ℕ} {ε : ℝ}
    (hN : 1 ≤ (invEps : ℝ) * ε) {gs : List DyadicGateCode} (hgs : ∀ g ∈ gs, g.WellFormed m)
    (hW : dyadicCompileWidth m (dyadicCompilePrec invEps gs.length) ≤ W) (ψ : Qubits m) :
    ‖Circuit.eval (Circuit.ofCodes W (compileDyadicCodesInvEps m invEps gs))
        (embedRealEncode ((le_dyadicCompileWidth m _).trans hW) ψ) -
      embedRealEncode ((le_dyadicCompileWidth m _).trans hW)
        (Circuit.eval (Circuit.ofDyadicCodes m gs) ψ)‖ ≤ ε * ‖ψ‖ :=
  (norm_eval_compileDyadicCodes_sub_le hgs hW ψ).trans
    (mul_le_mul_of_nonneg_right (length_mul_fourteen_div_two_pow_prec_le hN) (norm_nonneg ψ))

/-- Basis-input `ε`-accuracy `ℓ²` bound for `compileDyadicCodesInvEps`: starting from `|x 0…0⟩`
(`x.length ≤ m`), the compiled native `GateCode` circuit ends within `ε` in `ℓ²` norm of
`embedRealEncode` applied to the dyadic circuit's output. -/
theorem norm_run_compileDyadicCodesInvEps_sub_le {m invEps W : ℕ} {ε : ℝ}
    (hN : 1 ≤ (invEps : ℝ) * ε) {gs : List DyadicGateCode} (hgs : ∀ g ∈ gs, g.WellFormed m)
    (hW : dyadicCompileWidth m (dyadicCompilePrec invEps gs.length) ≤ W)
    {x : List Bool} (hx : x.length ≤ m) :
    ‖Circuit.run (Circuit.ofCodes W (compileDyadicCodesInvEps m invEps gs)) (inputState W x) -
      embedRealEncode ((le_dyadicCompileWidth m _).trans hW)
        (Circuit.run (Circuit.ofDyadicCodes m gs) (inputState m x))‖ ≤ ε := by
  have hW1 : m + 1 ≤ W := (le_dyadicCompileWidth m _).trans hW
  rw [Circuit.run, Circuit.run, ← embedRealEncode_ket_inputState hW1 hx]
  simpa only [norm_ket, mul_one] using
    norm_eval_compileDyadicCodesInvEps_sub_le hN hgs hW (ket (inputState m x))

/-- **Measurement-probability closeness on the `m` data qubits**: for any unit state `ψ` and any
event `S` on the first `m` qubits, the compiled `GateCode` circuit agrees with the dyadic circuit
within `ε`. -/
theorem abs_measureProb_eval_compileDyadicCodesInvEps_sub_le {m invEps W : ℕ} {ε : ℝ}
    (hN : 1 ≤ (invEps : ℝ) * ε) {gs : List DyadicGateCode} (hgs : ∀ g ∈ gs, g.WellFormed m)
    (hW : dyadicCompileWidth m (dyadicCompilePrec invEps gs.length) ≤ W)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) (S : Finset (Fin m → Bool)) :
    |measureProb
        (Circuit.eval (Circuit.ofCodes W (compileDyadicCodesInvEps m invEps gs))
          (embedRealEncode ((le_dyadicCompileWidth m _).trans hW) ψ))
        (Finset.univ.filter fun y =>
          y ∘ Fin.castLE (Nat.le_of_succ_le ((le_dyadicCompileWidth m _).trans hW)) ∈ S) -
      measureProb (Circuit.eval (Circuit.ofDyadicCodes m gs) ψ) S| ≤ ε := by
  have hW1 : m + 1 ≤ W := (le_dyadicCompileWidth m _).trans hW
  rw [← measureProb_embedRealEncode hW1 (Circuit.eval (Circuit.ofDyadicCodes m gs) ψ) S]
  refine (abs_measureProb_sub_le_norm_sub
    (by rw [Circuit.norm_eval, norm_embedRealEncode, hψ])
    (by rw [norm_embedRealEncode, Circuit.norm_eval, hψ]) _).trans ?_
  simpa only [hψ, mul_one] using norm_eval_compileDyadicCodesInvEps_sub_le hN hgs hW ψ

/-- **Total-variation (`CloseTo`) closeness on any classical readout of the `m` data qubits**: for
any unit state `ψ` and readout `out : (Fin m → Bool) → β`, measuring the compiled `GateCode`
circuit on wires `0 .. m - 1` is `CloseTo` measuring the dyadic circuit within `ε`. -/
theorem closeTo_measureOut_compileDyadicCodesInvEps {β : Type*} {m invEps W : ℕ} {ε : ℝ}
    (hN : 1 ≤ (invEps : ℝ) * ε) {gs : List DyadicGateCode} (hgs : ∀ g ∈ gs, g.WellFormed m)
    (hW : dyadicCompileWidth m (dyadicCompilePrec invEps gs.length) ≤ W)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) (out : (Fin m → Bool) → β) :
    CloseTo
      (measureOut
        (Circuit.eval (Circuit.ofCodes W (compileDyadicCodesInvEps m invEps gs))
          (embedRealEncode ((le_dyadicCompileWidth m _).trans hW) ψ))
        (by rw [Circuit.norm_eval, norm_embedRealEncode, hψ])
        (fun y => out (y ∘ Fin.castLE (Nat.le_of_succ_le ((le_dyadicCompileWidth m _).trans hW)))))
      (measureOut (Circuit.eval (Circuit.ofDyadicCodes m gs) ψ)
        (by rw [Circuit.norm_eval, hψ]) out)
      (ENNReal.ofReal ε) := by
  have hW1 : m + 1 ≤ W := (le_dyadicCompileWidth m _).trans hW
  rw [← measureOut_embedRealEncode hW1 (by rw [Circuit.norm_eval, hψ]) out]
  exact closeTo_measureOut_of_norm_sub_le _ _ _
    (by simpa only [hψ, mul_one] using norm_eval_compileDyadicCodesInvEps_sub_le hN hgs hW ψ)

/-- Basis-input specialization of `closeTo_measureOut_compileDyadicCodesInvEps` starting from
`|x 0…0⟩` (`x.length ≤ m`). -/
theorem closeTo_measureOut_run_compileDyadicCodesInvEps {β : Type*} {m invEps W : ℕ} {ε : ℝ}
    (hN : 1 ≤ (invEps : ℝ) * ε) {gs : List DyadicGateCode} (hgs : ∀ g ∈ gs, g.WellFormed m)
    (hW : dyadicCompileWidth m (dyadicCompilePrec invEps gs.length) ≤ W)
    {x : List Bool} (hx : x.length ≤ m) (out : (Fin m → Bool) → β) :
    CloseTo
      (measureOut
        (Circuit.run (Circuit.ofCodes W (compileDyadicCodesInvEps m invEps gs)) (inputState W x))
        (Circuit.norm_run _ _)
        (fun y => out (y ∘ Fin.castLE (Nat.le_of_succ_le ((le_dyadicCompileWidth m _).trans hW)))))
      (measureOut (Circuit.run (Circuit.ofDyadicCodes m gs) (inputState m x))
        (Circuit.norm_run _ _) out)
      (ENNReal.ofReal ε) := by
  have hW1 : m + 1 ≤ W := (le_dyadicCompileWidth m _).trans hW
  have h := closeTo_measureOut_compileDyadicCodesInvEps hN hgs hW (norm_ket (inputState m x)) out
  simpa only [Circuit.run, embedRealEncode_ket_inputState hW1 hx] using h

/-! ### 4. Polynomial-time uniformity and `UniformCircuitFamily` bridge -/

private theorem computableInPolyTime_compileDyadicGate_pair :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × DyadicGateCode => compileDyadicGate p.1.1 (Nat.log 2 p.1.2) p.2)
      (encProd (encProd encUnary encUnary) encDyadicGateCode) (encList encGateCode) := by
  have hpow : ComputableInPolyTime (fun n : ℕ => 2 ^ Nat.log 2 n) encUnary encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded
      (ComputableInPolyTime.binary_two_pow.comp ComputableInPolyTime.unary_log_two)
      (bound := fun n => n + 1) (by polytime) fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact (Nat.pow_log_le_self 2 hn.ne').trans (Nat.le_succ n)
  have hbase : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PhaseGateCode => PhaseGateCode.realCodes p.1.1 p.2)
      (encProd (encProd encUnary encUnary) encPhaseGateCode) (encList encGateCode) := by
    have h := PhaseGateCode.computableInPolyTime_toRealCodes
      (enc := encProd (encProd encUnary encUnary) encPhaseGateCode)
      (r := fun p => p.1.1) (gs := fun p => [p.2]) (by polytime) (by polytime)
    exact h.of_enc_eq fun p => congrArg (encList encGateCode) (by simp [PhaseGateCode.toRealCodes])
  have hrotZ : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℤ × ℕ) =>
        [⟨false, p.1.1, [p.2.1]⟩] ++
          dyadicRealRotCodes [] p.1.1 (p.1.1 + 1) (Nat.log 2 p.1.2) (-p.2.2.1) (p.2.2.2 + 1) ++
          [⟨false, p.1.1, [p.2.1]⟩])
      (encProd (encProd encUnary encUnary) (encProd encUnary (encProd encIntBin encUnary)))
      (encList encGateCode) := by
    have hmid := computableInPolyTime_dyadicRealRotCodes
      (enc := encProd (encProd encUnary encUnary) (encProd encUnary (encProd encIntBin encUnary)))
      (ctrls := fun _ => []) (q := fun p => p.1.1) (base := fun p => p.1.1 + 1)
      (k := fun p => Nat.log 2 p.1.2) (num := fun p => -p.2.2.1) (logDen := fun p => p.2.2.2 + 1)
      (by polytime) (by polytime) (by polytime) (hpow.comp (by polytime))
      (ComputableInPolyTime.intBin_neg.comp (by polytime)) (by polytime)
    polytime
  have hrotY : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℤ × ℕ) =>
        dyadicRealRotCodes [] p.2.1 (p.1.1 + 1) (Nat.log 2 p.1.2) p.2.2.1 (p.2.2.2 + 1))
      (encProd (encProd encUnary encUnary) (encProd encUnary (encProd encIntBin encUnary)))
      (encList encGateCode) :=
    computableInPolyTime_dyadicRealRotCodes (by polytime) (by polytime) (by polytime)
      (hpow.comp (by polytime)) (by polytime) (by polytime)
  have hctrl : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℤ × ℕ) =>
        dyadicRealRotCodes [p.2.1, p.2.2.1] p.1.1 (p.1.1 + 1) (Nat.log 2 p.1.2)
          p.2.2.2.1 p.2.2.2.2)
      (encProd (encProd encUnary encUnary)
        (encProd encUnary (encProd encUnary (encProd encIntBin encUnary))))
      (encList encGateCode) :=
    computableInPolyTime_dyadicRealRotCodes (by polytime) (by polytime) (by polytime)
      (hpow.comp (by polytime)) (by polytime) (by polytime)
  exact (encDyadicGateCode_elim_polyTime hbase hrotZ hrotY hctrl).of_enc_eq fun ⟨p, g⟩ =>
    congrArg (encList encGateCode) (by cases g <;> rfl)

/-- `compileDyadicCodes` runs in polynomial time from unary `m`, unary inverse-error scale `2 ^ k`,
and `encList encDyadicGateCode`. -/
theorem computableInPolyTime_compileDyadicCodes {γ : Type} {enc : γ ↪ List Bool}
    {m k : γ → ℕ} {gs : γ → List DyadicGateCode}
    (hm : ComputableInPolyTime m enc encUnary)
    (hpow : ComputableInPolyTime (fun a => 2 ^ k a) enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encDyadicGateCode)) :
    ComputableInPolyTime (fun a => compileDyadicCodes (m a) (k a) (gs a))
      enc (encList encGateCode) := by
  have harg : ComputableInPolyTime
      (fun p : γ × DyadicGateCode => ((m p.1, 2 ^ k p.1), p.2))
      (encProd enc encDyadicGateCode) (encProd (encProd encUnary encUnary) encDyadicGateCode) := by
    polytime
  have hstep : ComputableInPolyTime
      (fun p : γ × DyadicGateCode => compileDyadicGate (m p.1) (Nat.log 2 (2 ^ k p.1)) p.2)
      (encProd enc encDyadicGateCode) (encList encGateCode) :=
    computableInPolyTime_compileDyadicGate_pair.comp harg
  have hfm := ComputableInPolyTime.flatMapWithInput
    (f := fun a g => compileDyadicGate (m a) (Nat.log 2 (2 ^ k a)) g) hgs hstep
  exact hfm.of_enc_eq fun a =>
    congrArg (encList encGateCode) (by simp [compileDyadicCodes, Nat.log_pow one_lt_two])

/-- **Uniform `poly(1 / ε)` compilation**: `compileDyadicCodesInvEps` runs in polynomial time from
unary `m`, unary `invEps`, and `encList encDyadicGateCode`. -/
theorem computableInPolyTime_compileDyadicCodesInvEps {γ : Type} {enc : γ ↪ List Bool}
    {m invEps : γ → ℕ} {gs : γ → List DyadicGateCode}
    (hm : ComputableInPolyTime m enc encUnary)
    (hinvEps : ComputableInPolyTime invEps enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encDyadicGateCode)) :
    ComputableInPolyTime (fun a => compileDyadicCodesInvEps (m a) (invEps a) (gs a))
      enc (encList encGateCode) := by
  have hprod : ComputableInPolyTime (fun a => invEps a * (gs a).length) enc encUnary := by
    have := ComputableInPolyTime.length_list' hgs
    polytime
  have hc := ComputableInPolyTime.unary_pow_clog_const hprod 2 2
  have h16 : ComputableInPolyTime
      (fun a => 2 ^ Nat.clog 2 (invEps a * (gs a).length) * 16) enc encUnary := by polytime
  have hpow : ComputableInPolyTime
      (fun a => 2 ^ dyadicCompilePrec (invEps a) (gs a).length) enc encUnary :=
    h16.of_enc_eq fun _ => by simp [dyadicCompilePrec, pow_add]
  exact computableInPolyTime_compileDyadicCodes hm hpow hgs

/-- Compiled register width `dyadicCompileWidth (m a) (dyadicCompilePrec (invEps a) (gs a).length)`
is computable in polynomial time in unary. -/
theorem computableInPolyTime_dyadicCompileWidthInvEps {γ : Type} {enc : γ ↪ List Bool}
    {m invEps : γ → ℕ} {gs : γ → List DyadicGateCode}
    (hm : ComputableInPolyTime m enc encUnary)
    (hinvEps : ComputableInPolyTime invEps enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encDyadicGateCode)) :
    ComputableInPolyTime
      (fun a => dyadicCompileWidth (m a) (dyadicCompilePrec (invEps a) (gs a).length))
      enc encUnary := by
  have hlen : ComputableInPolyTime (fun a => (gs a).length) enc encUnary :=
    ComputableInPolyTime.length_list' hgs
  have hclog : ComputableInPolyTime (fun a => Nat.clog 2 (invEps a * (gs a).length))
      enc encUnary :=
    (ComputableInPolyTime.unary_clog_const 2).comp (by polytime)
  polytime [dyadicCompileWidth, dyadicCompilePrec, realRotAncillas]

/-- Compile any polynomial-time uniform family of well-formed `DyadicGateCode` circuits into a
native `UniformCircuitFamily` over `{H, NOT, CNOT, Toffoli}` at inverse error `invEps n`. -/
def compileDyadicToUniformFamily (width : ℕ → ℕ) (gates : ℕ → List DyadicGateCode)
    (invEps : ℕ → ℕ)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hgates : ComputableInPolyTime gates encUnary (encList encDyadicGateCode))
    (hinvEps : ComputableInPolyTime invEps encUnary encUnary)
    (hle : ∀ n, n ≤ width n)
    (hwf : ∀ n, ∀ g ∈ gates n, g.WellFormed (width n)) : UniformCircuitFamily where
  width n := dyadicCompileWidth (width n) (dyadicCompilePrec (invEps n) (gates n).length)
  gates n := compileDyadicCodesInvEps (width n) (invEps n) (gates n)
  computableInPolyTime_width := computableInPolyTime_dyadicCompileWidthInvEps hwidth hinvEps hgates
  computableInPolyTime_gates := computableInPolyTime_compileDyadicCodesInvEps hwidth hinvEps hgates
  le_width n := (hle n).trans (Nat.le_of_succ_le (le_dyadicCompileWidth _ _))
  width_pos _ := Nat.lt_of_lt_of_le (Nat.succ_pos _) (le_dyadicCompileWidth _ _)
  wellFormed n := wellFormed_compileDyadicCodes (hwf n) le_rfl

/-- Compiled register width of `compileDyadicToUniformFamily`. -/
@[simp] theorem compileDyadicToUniformFamily_width
    {width : ℕ → ℕ} {gates : ℕ → List DyadicGateCode} {invEps : ℕ → ℕ}
    {hwidth : ComputableInPolyTime width encUnary encUnary}
    {hgates : ComputableInPolyTime gates encUnary (encList encDyadicGateCode)}
    {hinvEps : ComputableInPolyTime invEps encUnary encUnary}
    {hle : ∀ n, n ≤ width n} {hwf : ∀ n, ∀ g ∈ gates n, g.WellFormed (width n)} (n : ℕ) :
    (compileDyadicToUniformFamily width gates invEps hwidth hgates hinvEps hle hwf).width n =
      dyadicCompileWidth (width n) (dyadicCompilePrec (invEps n) (gates n).length) := by
  rfl

/-- Compiled native `GateCode` list of `compileDyadicToUniformFamily`. -/
@[simp] theorem compileDyadicToUniformFamily_gates
    {width : ℕ → ℕ} {gates : ℕ → List DyadicGateCode} {invEps : ℕ → ℕ}
    {hwidth : ComputableInPolyTime width encUnary encUnary}
    {hgates : ComputableInPolyTime gates encUnary (encList encDyadicGateCode)}
    {hinvEps : ComputableInPolyTime invEps encUnary encUnary}
    {hle : ∀ n, n ≤ width n} {hwf : ∀ n, ∀ g ∈ gates n, g.WellFormed (width n)} (n : ℕ) :
    (compileDyadicToUniformFamily width gates invEps hwidth hgates hinvEps hle hwf).gates n =
      compileDyadicCodesInvEps (width n) (invEps n) (gates n) := by
  rfl

/-- Acceptance probability of `compileDyadicToUniformFamily` is within `ε` of the dyadic circuit's
qubit-`0` acceptance probability whenever `1 ≤ invEps x.length * ε` (with both probabilities `0`
when `width x.length = 0`). -/
theorem abs_acceptProb_compileDyadicToUniformFamily_sub_le
    {width : ℕ → ℕ} {gates : ℕ → List DyadicGateCode} {invEps : ℕ → ℕ}
    {hwidth : ComputableInPolyTime width encUnary encUnary}
    {hgates : ComputableInPolyTime gates encUnary (encList encDyadicGateCode)}
    {hinvEps : ComputableInPolyTime invEps encUnary encUnary}
    {hle : ∀ n, n ≤ width n} {hwf : ∀ n, ∀ g ∈ gates n, g.WellFormed (width n)}
    (x : List Bool) {ε : ℝ} (hN : 1 ≤ (invEps x.length : ℝ) * ε) :
    |(compileDyadicToUniformFamily width gates invEps hwidth hgates hinvEps hle hwf).acceptProb x -
      measureProb (Circuit.run (Circuit.ofDyadicCodes (width x.length) (gates x.length))
        (inputState (width x.length) x)) (accepting (width x.length))| ≤ ε := by
  set m := width x.length
  set gs := gates x.length
  set W := dyadicCompileWidth m (dyadicCompilePrec (invEps x.length) gs.length)
  have hW1 : m + 1 ≤ W := le_dyadicCompileWidth _ _
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · have hx0 : x = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hm0 ▸ hle x.length))
    have hgs0 : gs = [] := List.eq_nil_iff_forall_not_mem.mpr fun g hg => by
      have hwf0 : g.WellFormed 0 := hm0 ▸ hwf x.length g hg
      rcases g with ⟨_ | _, ⟨_ | _, _, _⟩⟩ | _ | _ | _ <;> first
        | exact absurd hwf0 (Nat.not_lt_zero _)
        | exact absurd hwf0.1 (Nat.not_lt_zero _)
        | exact absurd (hwf0.2.2 _ List.mem_cons_self) (Nat.not_lt_zero _)
    have hε : 0 ≤ ε := by
      rcases Nat.eq_zero_or_pos (invEps x.length) with h0 | hpos
      · norm_num [h0] at hN
      · have : (0 : ℝ) < invEps x.length := Nat.cast_pos.mpr hpos
        nlinarith
    have hdyad0 : measureProb (Circuit.run (Circuit.ofDyadicCodes m gs) (inputState m x))
        (accepting m) = 0 := by
      simp [hm0, measureProb, accepting, onesAt]
    have hcomp0 :
        (compileDyadicToUniformFamily width gates invEps hwidth hgates hinvEps hle hwf).acceptProb x
          = 0 := by
      change measureProb (Circuit.run
        (Circuit.ofCodes W (compileDyadicCodesInvEps m (invEps x.length) gs)) (inputState W x))
        (accepting W) = 0
      have hnil : compileDyadicCodesInvEps m (invEps x.length) [] = [] := by
        simp [compileDyadicCodesInvEps, compileDyadicCodes]
      rw [hgs0, hnil, hx0, Circuit.ofCodes, List.filterMap_nil, Circuit.run, Circuit.eval_nil,
        measureProb_ket]
      have hnot : inputState W [] ∉ accepting W := by
        simp [accepting, onesAt, show 0 < W by omega, inputState]
      simp [hnot]
    rw [hcomp0, hdyad0, sub_zero, abs_zero]
    exact hε
  · have hacc : accepting W =
        Finset.univ.filter fun y : Fin W → Bool =>
          y ∘ Fin.castLE (Nat.le_of_succ_le hW1) ∈ accepting m := by
      ext y
      simp [accepting, onesAt, hm, show 0 < W by omega]
    have h := abs_measureProb_eval_compileDyadicCodesInvEps_sub_le (W := W) hN (hwf x.length) le_rfl
      (norm_ket (inputState m x)) (accepting m)
    rw [embedRealEncode_ket_inputState hW1 (hle x.length), ← hacc] at h
    exact h

/-! ### 5. `#1213` instantiations: `n`-D QFT, coherent affine QFT, and 1-D Gaussian state prep -/

/-- **Uniform native `GateCode` compilation of the `n`-D QFT (`qftNDCodes`)**: compiling
`qftNDCodes k n` at inverse error `invEps` is polynomial-time computable in unary `(k, n, invEps)`,
well formed on `dyadicCompileWidth (n * k) (dyadicCompilePrec invEps (qftNDCodes k n).length)`
qubits, approximates `qftNDCodes k n` within `ε * ‖ψ‖` in `ℓ²` norm, and preserves the
`bitsEquivZModVec` measurement distribution within `CloseTo` distance `ε`. -/
theorem compileDyadicCodesInvEps_qftNDCodes_spec :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        dyadicCompileWidth (p.1.2 * p.1.1)
          (dyadicCompilePrec p.2 (qftNDCodes p.1.1 p.1.2).length))
      (encProd (encProd encUnary encUnary) encUnary) encUnary ∧
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => compileDyadicCodesInvEps (p.1.2 * p.1.1) p.2 (qftNDCodes p.1.1 p.1.2))
      (encProd (encProd encUnary encUnary) encUnary) (encList encGateCode) ∧
    (∀ k n invEps W,
      dyadicCompileWidth (n * k) (dyadicCompilePrec invEps (qftNDCodes k n).length) ≤ W →
      ∀ gc ∈ compileDyadicCodesInvEps (n * k) invEps (qftNDCodes k n), gc.WellFormed W) ∧
    (∀ (k n invEps W : ℕ) (ε : ℝ), 1 ≤ (invEps : ℝ) * ε →
      (hW : dyadicCompileWidth (n * k) (dyadicCompilePrec invEps (qftNDCodes k n).length) ≤ W) →
      ∀ (ψ : Qubits (n * k)) (hψ : ‖ψ‖ = 1),
        ‖Circuit.eval (Circuit.ofCodes W (compileDyadicCodesInvEps (n * k) invEps (qftNDCodes k n)))
            (embedRealEncode ((le_dyadicCompileWidth _ _).trans hW) ψ) -
          embedRealEncode ((le_dyadicCompileWidth _ _).trans hW)
            (Circuit.eval (Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)) ψ)‖ ≤ ε ∧
        CloseTo
          (measureOut
            (Circuit.eval
              (Circuit.ofCodes W (compileDyadicCodesInvEps (n * k) invEps (qftNDCodes k n)))
              (embedRealEncode ((le_dyadicCompileWidth _ _).trans hW) ψ))
            (by rw [Circuit.norm_eval, norm_embedRealEncode, hψ])
            (fun y => bitsEquivZModVec k n
              (y ∘ Fin.castLE (Nat.le_of_succ_le ((le_dyadicCompileWidth _ _).trans hW)))))
          (measureOut (Circuit.eval (Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)) ψ)
            (by rw [Circuit.norm_eval, hψ]) (bitsEquivZModVec k n))
          (ENNReal.ofReal ε)) := by
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => qftNDCodes p.1.1 p.1.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList encDyadicGateCode) :=
    computableInPolyTime_qftNDCodes.comp (by polytime)
  refine ⟨computableInPolyTime_dyadicCompileWidthInvEps (by polytime) (by polytime) hq,
    computableInPolyTime_compileDyadicCodesInvEps (by polytime) (by polytime) hq,
    fun k n invEps W hW => wellFormed_compileDyadicCodes (wellFormed_qftNDCodes k n) hW,
    fun k n invEps W ε hN hW ψ hψ => ⟨?_,
      closeTo_measureOut_compileDyadicCodesInvEps hN (wellFormed_qftNDCodes k n) hW hψ _⟩⟩
  simpa only [hψ, mul_one] using
    norm_eval_compileDyadicCodesInvEps_sub_le hN (wellFormed_qftNDCodes k n) hW ψ

/-- **Uniform native `GateCode` coherent affine-shift QFT family**: compiling
`exists_coherentAffineQFTCodes` at unary inverse error `invEps a` produces a polynomial-time
uniform family of native `{H, NOT, CNOT, Toffoli}` circuits whose `ℓ²` error against the ideal
good-branch `n`-D QFT state is at most `√(∑ x ∉ S, ‖amp x‖²) + ε * √(∑ x, ‖amp x‖²)`. -/
theorem exists_gateCode_coherentAffineQFT {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance} {dec : α × List Bool → List Bool} {invEps : α → ℕ}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hdec : ComputableInPolyTime dec (encProd enc encBits) encBits)
    (hinvEps : ComputableInPolyTime invEps enc encUnary) :
    ∃ (w₀ w : α → ℕ) (G : α → List GateCode) (hw : ∀ a, w₀ a + 1 ≤ w a),
      ComputableInPolyTime w₀ enc encUnary ∧
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime G enc (encList encGateCode) ∧
      (∀ a, ((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth +
        (inst a).basis.numRows * (inst a).bitWidth ≤ w₀ a) ∧
      (∀ a, ∀ g ∈ G a, g.WellFormed (w a)) ∧
      ∀ a W (hW : w a ≤ W) (ε : ℝ), 1 ≤ (invEps a : ℝ) * ε →
        ∀ (S : Finset (BitString
            (((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth)))
          (amp : BitString
            (((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth) → ℂ),
          (∀ x ∈ S,
            BitString.ofList _ (dec (a, affineShiftModPow2Bits (inst a) (List.ofFn x))) = x) →
          ‖(Circuit.ofCodes W (G a)).eval
              (embedRealEncode ((hw a).trans hW)
                (∑ x, amp x • ket (inputState (w₀ a) (List.ofFn x ++
                  List.ofFn (0 : BitString ((inst a).basis.numRows * (inst a).bitWidth)))))) -
            embedRealEncode ((hw a).trans hW)
              ((Circuit.ofDyadicCodes (w₀ a)
                (qftNDCodes (inst a).bitWidth (inst a).basis.numRows)).eval
                (∑ x ∈ S, amp x • ket (inputState (w₀ a) (List.ofFn
                  ((bitsEquivZModVec (inst a).bitWidth (inst a).basis.numRows).symm
                    (affineShiftVec (inst a) (List.ofFn x)))))))‖ ≤
            Real.sqrt (∑ x ∈ Sᶜ, ‖amp x‖ ^ 2) + ε * Real.sqrt (∑ x, ‖amp x‖ ^ 2) := by
  obtain ⟨w₀, C, hw₀, hC, hle, hwf, hsem⟩ := exists_coherentAffineQFTCodes hinst hdec
  let w : α → ℕ := fun a => dyadicCompileWidth (w₀ a) (dyadicCompilePrec (invEps a) (C a).length)
  let G : α → List GateCode := fun a => compileDyadicCodesInvEps (w₀ a) (invEps a) (C a)
  have hw_le (a : α) : w₀ a + 1 ≤ w a := le_dyadicCompileWidth _ _
  refine ⟨w₀, w, G, hw_le, hw₀, computableInPolyTime_dyadicCompileWidthInvEps hw₀ hinvEps hC,
    computableInPolyTime_compileDyadicCodesInvEps hw₀ hinvEps hC, hle,
    fun a => wellFormed_compileDyadicCodes (hwf a) le_rfl, fun a W hW ε hN S amp hinv => ?_⟩
  have hW1 : w₀ a + 1 ≤ W := (hw_le a).trans hW
  set ψIn : Qubits (w₀ a) := ∑ x, amp x • ket (inputState (w₀ a) (List.ofFn x ++
    List.ofFn (0 : BitString ((inst a).basis.numRows * (inst a).bitWidth))))
  set ψGood : Qubits (w₀ a) := (Circuit.ofDyadicCodes (w₀ a)
    (qftNDCodes (inst a).bitWidth (inst a).basis.numRows)).eval
    (∑ x ∈ S, amp x • ket (inputState (w₀ a) (List.ofFn
      ((bitsEquivZModVec (inst a).bitWidth (inst a).basis.numRows).symm
        (affineShiftVec (inst a) (List.ofFn x))))))
  have hcomp : ‖(Circuit.ofCodes W (G a)).eval (embedRealEncode hW1 ψIn) -
      embedRealEncode hW1 ((Circuit.ofDyadicCodes (w₀ a) (C a)).eval ψIn)‖ ≤ ε * ‖ψIn‖ :=
    norm_eval_compileDyadicCodesInvEps_sub_le hN (hwf a) hW ψIn
  have hdyad := hsem a (w₀ a) le_rfl S amp hinv
  have hnorm_in : ‖ψIn‖ = Real.sqrt (∑ x, ‖amp x‖ ^ 2) := by
    refine norm_sum_smul_ket_of_injOn (S := Finset.univ) (fun x₁ _ x₂ _ h => funext fun i => ?_) amp
    simpa [readBit_inputState_append (hle a), i.isLt] using congrArg (fun X => readBit X i.val) h
  have hdiff : ‖embedRealEncode hW1 ((Circuit.ofDyadicCodes (w₀ a) (C a)).eval ψIn) -
      embedRealEncode hW1 ψGood‖ = Real.sqrt (∑ x ∈ Sᶜ, ‖amp x‖ ^ 2) := by
    rw [← embedRealEncode_sub, norm_embedRealEncode, hdyad]
  have htri := norm_add_le
    ((Circuit.ofCodes W (G a)).eval (embedRealEncode hW1 ψIn) -
      embedRealEncode hW1 ((Circuit.ofDyadicCodes (w₀ a) (C a)).eval ψIn))
    (embedRealEncode hW1 ((Circuit.ofDyadicCodes (w₀ a) (C a)).eval ψIn) -
      embedRealEncode hW1 ψGood)
  rw [sub_add_sub_cancel, hdiff] at htri
  rw [hnorm_in] at hcomp
  linarith

/-- **Uniform native `GateCode` 1-D discrete Gaussian state preparation**: compiling
`exists_gaussianStatePrepFamily` at unary inverse error `invEps` yields a polynomial-time uniform
family of native `{H, NOT, CNOT, Toffoli}` circuits with polynomial qubit and gate counts preparing
`truncatedGaussianState` directly (with all real-encoding and rotation ancillas restored to `|0⟩`)
within `L²` error `gaussianStatePrepError inst + ε`. -/
theorem exists_gateCode_gaussianStatePrepFamily :
    ∃ (width : GaussianStatePrepInstance × ℕ → ℕ)
      (gates : GaussianStatePrepInstance × ℕ → List GateCode)
      (polyWidth polyGates : Polynomial ℕ),
      ComputableInPolyTime width (encProd encGaussianStatePrepInstance encUnary) encUnary ∧
      ComputableInPolyTime gates (encProd encGaussianStatePrepInstance encUnary)
        (encList encGateCode) ∧
      (∀ p, p.1.depth + (p.1.prec + 1) + 1 ≤ width p) ∧
      (∀ p, width p ≤ polyWidth.eval (encProd encGaussianStatePrepInstance encUnary p).length) ∧
      (∀ p, (gates p).length ≤
        polyGates.eval (encProd encGaussianStatePrepInstance encUnary p).length) ∧
      (∀ p, ∀ g ∈ gates p, g.WellFormed (width p)) ∧
      (∀ (inst : GaussianStatePrepInstance) (invEps : ℕ) (ε : ℝ),
        1 ≤ inst.sSq → 1 ≤ inst.tail → 1 ≤ inst.quadPoints → 1 ≤ inst.depth →
        1 ≤ (invEps : ℝ) * ε →
        ‖Circuit.run (Circuit.ofCodes (width (inst, invEps)) (gates (inst, invEps)))
            (inputState (width (inst, invEps)) []) -
          truncatedGaussianState (width (inst, invEps)) (inst.sSq : ℝ) inst.depth‖ ≤
          gaussianStatePrepError inst + ε) := by
  obtain ⟨w₀, g₀, _, _, hw₀, hg₀, hle₀, _, _, hwf₀, hacc₀⟩ := exists_gaussianStatePrepFamily
  let encP := encProd encGaussianStatePrepInstance encUnary
  let width : GaussianStatePrepInstance × ℕ → ℕ := fun p =>
    dyadicCompileWidth (w₀ p.1) (dyadicCompilePrec p.2 (g₀ p.1).length)
  let gates : GaussianStatePrepInstance × ℕ → List GateCode := fun p =>
    compileDyadicCodesInvEps (w₀ p.1) p.2 (g₀ p.1)
  have hw_pt : ComputableInPolyTime width encP encUnary :=
    computableInPolyTime_dyadicCompileWidthInvEps (hw₀.comp (by polytime)) (by polytime)
      (hg₀.comp (by polytime))
  have hg_pt : ComputableInPolyTime gates encP (encList encGateCode) :=
    computableInPolyTime_compileDyadicCodesInvEps (hw₀.comp (by polytime)) (by polytime)
      (hg₀.comp (by polytime))
  obtain ⟨polyWidth, hpolyWidth⟩ := (ComputableInPolyTime.polyBounded hw_pt).exists_polynomial
  obtain ⟨polyGates, hpolyGates⟩ := (ComputableInPolyTime.polyBounded
    ((ComputableInPolyTime.length_list encGateCode).comp hg_pt)).exists_polynomial
  refine ⟨width, gates, polyWidth, polyGates, hw_pt, hg_pt,
    fun p => by
      dsimp only [width]
      have := hle₀ p.1
      have := le_dyadicCompileWidth (w₀ p.1) (dyadicCompilePrec p.2 (g₀ p.1).length)
      omega,
    hpolyWidth, hpolyGates,
    fun p => wellFormed_compileDyadicCodes (hwf₀ p.1) le_rfl,
    fun inst invEps ε hsSq htail hquad hdepth hN => ?_⟩
  have hW1 : w₀ inst + 1 ≤ width (inst, invEps) := le_dyadicCompileWidth _ _
  have hd_le : inst.depth ≤ w₀ inst := (Nat.le_add_right _ _).trans (hle₀ inst)
  have hcomp := norm_run_compileDyadicCodesInvEps_sub_le (W := width (inst, invEps)) hN
    (hwf₀ inst) le_rfl (x := []) (Nat.zero_le _)
  have hg_err := hacc₀ inst hsSq htail hquad hdepth
  have hemb_gauss : embedRealEncode hW1 (truncatedGaussianState (w₀ inst) (inst.sSq : ℝ) inst.depth)
      = truncatedGaussianState (width (inst, invEps)) (inst.sSq : ℝ) inst.depth :=
    embedRealEncode_sum_ofReal_smul hW1 Finset.univ _ _ fun x _ => by simp [hd_le]
  have hemb_err : ‖embedRealEncode hW1 (Circuit.run (Circuit.ofDyadicCodes (w₀ inst) (g₀ inst))
        (inputState (w₀ inst) [])) -
      truncatedGaussianState (width (inst, invEps)) (inst.sSq : ℝ) inst.depth‖ ≤
      gaussianStatePrepError inst := by
    rw [← hemb_gauss, ← embedRealEncode_sub, norm_embedRealEncode]
    exact hg_err
  have htri := norm_add_le
    (Circuit.run (Circuit.ofCodes (width (inst, invEps)) (gates (inst, invEps)))
        (inputState (width (inst, invEps)) []) -
      embedRealEncode hW1 (Circuit.run (Circuit.ofDyadicCodes (w₀ inst) (g₀ inst))
        (inputState (w₀ inst) [])))
    (embedRealEncode hW1 (Circuit.run (Circuit.ofDyadicCodes (w₀ inst) (g₀ inst))
        (inputState (w₀ inst) [])) -
      truncatedGaussianState (width (inst, invEps)) (inst.sSq : ℝ) inst.depth)
  rw [sub_add_sub_cancel] at htri
  linarith

end

/-! ### 6. Checked inline witnesses -/

section Witnesses

/-- Small `2`-qubit circuit exercising every `DyadicGateCode` constructor (`base` Hadamard, `rotY`,
`rotZ`, `ctrlPhase`) compiled to native `GateCode` at `k = 10` (`47` qubits): well-formedness,
explicit gate count, and `ℓ²` error `< 1 / 16` from `|0 0⟩`. -/
private example :
    let gs : List DyadicGateCode :=
      [.base ⟨false, ⟨true, 0, []⟩⟩, .rotY 1 1 3, .rotZ 0 (-1) 4, .ctrlPhase 0 1 1 3]
    let compiled := compileDyadicCodes 2 10 gs
    (∀ g ∈ compiled, g.WellFormed 47) ∧
      compiled.length ≤ 5947488 ∧
      ‖Circuit.run (Circuit.ofCodes 47 compiled) (inputState 47 []) -
        embedRealEncode (by omega : 2 + 1 ≤ 47)
          (Circuit.run (Circuit.ofDyadicCodes 2 gs) (inputState 2 []))‖ < 1 / 16 := by
  let gs : List DyadicGateCode :=
    [.base ⟨false, ⟨true, 0, []⟩⟩, .rotY 1 1 3, .rotZ 0 (-1) 4, .ctrlPhase 0 1 1 3]
  have hwf : ∀ g ∈ gs, g.WellFormed 2 := by decide
  have hW : dyadicCompileWidth 2 10 ≤ 47 := by decide
  refine ⟨wellFormed_compileDyadicCodes hwf hW,
    (length_compileDyadicCodes_le 2 10 gs).trans (by norm_num [gs]), ?_⟩
  have h := norm_eval_compileDyadicCodes_sub_le hwf hW (ket (inputState 2 []))
  rw [embedRealEncode_ket_inputState (by omega : 2 + 1 ≤ 47) (by simp), norm_ket, mul_one] at h
  exact h.trans_lt (by norm_num [gs])

/-- `2`-qubit QFT `qftCodes 2` compiled via `compileDyadicCodesInvEps` at `invEps = 4` (`43`
qubits): well-formedness, gate count, `L²` error `≤ 1 / 4`, and `CloseTo` distance `≤ 1 / 4` on
measuring `bitsEquivZMod 2`. -/
private example :
    let compiled := compileDyadicCodesInvEps 2 4 (qftCodes 2)
    (∀ g ∈ compiled, g.WellFormed 43) ∧
      compiled.length ≤ 8 * (4224 * 10 * 32 + 24) ∧
      ‖Circuit.run (Circuit.ofCodes 43 compiled) (inputState 43 [false, true]) -
        embedRealEncode (by omega : 2 + 1 ≤ 43)
          (Circuit.run (Circuit.ofDyadicCodes 2 (qftCodes 2)) (inputState 2 [false, true]))‖ ≤
        1 / 4 ∧
      CloseTo
        (measureOut (Circuit.run (Circuit.ofCodes 43 compiled) (inputState 43 [false, true]))
          (Circuit.norm_run _ _) (fun y => bitsEquivZMod 2 (y ∘ Fin.castLE (by omega : 2 ≤ 43))))
        (measureOut
          (Circuit.run (Circuit.ofDyadicCodes 2 (qftCodes 2)) (inputState 2 [false, true]))
          (Circuit.norm_run _ _) (bitsEquivZMod 2))
        (ENNReal.ofReal (1 / 4)) := by
  have hlen : (qftCodes 2).length ≤ 8 := (length_qftCodes_le 2).trans (by norm_num)
  have hclog : Nat.clog 2 (4 * (qftCodes 2).length) ≤ 5 :=
    (Nat.clog_mono_right 2 (by omega : 4 * (qftCodes 2).length ≤ 32)).trans (by decide)
  have hW : dyadicCompileWidth 2 (dyadicCompilePrec 4 (qftCodes 2).length) ≤ 43 := by
    simp only [dyadicCompileWidth, dyadicCompilePrec, realRotAncillas]
    omega
  refine ⟨wellFormed_compileDyadicCodes (wellFormed_qftCodes 2) hW, ?_,
    norm_run_compileDyadicCodesInvEps_sub_le (ε := 1 / 4) (by norm_num) (wellFormed_qftCodes 2) hW
      (by simp),
    closeTo_measureOut_run_compileDyadicCodesInvEps (ε := 1 / 4) (by norm_num)
      (wellFormed_qftCodes 2) hW (by simp) (bitsEquivZMod 2)⟩
  have h := length_compileDyadicCodesInvEps_le 2 (by omega : 0 < 4) (qftCodes 2)
  have h1 : 4224 * (Nat.clog 2 (4 * (qftCodes 2).length) + 5) * (4 * (qftCodes 2).length) + 24 ≤
      4224 * 10 * 32 + 24 :=
    Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4224 (by omega)) (by omega)) 24
  exact h.trans (Nat.mul_le_mul hlen h1)

/-- Boundary & uniformity witness: empty dyadic circuit compiles to `[]` at `invEps = 1`, the
`n`-D QFT compiler is polynomial-time uniform, and `exists_gateCode_gaussianStatePrepFamily` yields
a well-formed native `GateCode` circuit preparing `truncatedGaussianState W 16 4` within
`gaussianStatePrepError ⟨16, 2, 14, 8, 4⟩ + 1 / 10`. -/
private example :
    compileDyadicCodesInvEps 1 1 [] = [] ∧
      ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ =>
          compileDyadicCodesInvEps (p.1.2 * p.1.1) p.2 (qftNDCodes p.1.1 p.1.2))
        (encProd (encProd encUnary encUnary) encUnary) (encList encGateCode) ∧
      ∃ (W : ℕ) (gs : List GateCode), (∀ g ∈ gs, g.WellFormed W) ∧
        ‖Circuit.run (Circuit.ofCodes W gs) (inputState W []) -
          truncatedGaussianState W 16 4‖ ≤ gaussianStatePrepError ⟨16, 2, 14, 8, 4⟩ + 1 / 10 := by
  obtain ⟨w, gs, _, _, -, -, -, -, -, hwf, hacc⟩ := exists_gateCode_gaussianStatePrepFamily
  refine ⟨rfl, compileDyadicCodesInvEps_qftNDCodes_spec.2.1,
    w (⟨16, 2, 14, 8, 4⟩, 10), gs (⟨16, 2, 14, 8, 4⟩, 10), hwf _, ?_⟩
  have h := hacc ⟨16, 2, 14, 8, 4⟩ 10 (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  simpa using h

/-- Zero-width boundary witness for `compileDyadicToUniformFamily` and
`abs_acceptProb_compileDyadicToUniformFamily_sub_le`: at `width n = n`, `gates _ = []`, and
`invEps _ = 2`, input `[]` has `width [].length = 0`, compiled width `21`, compiled circuit `[]`,
and acceptance-probability error at most `1 / 2`. -/
private example :
    let F := compileDyadicToUniformFamily (fun n => n) (fun _ => []) (fun _ => 2)
      (by polytime) (by polytime) (by polytime) (fun _ => le_rfl) (by simp)
    F.width 0 = 21 ∧ F.gates 0 = [] ∧
      |F.acceptProb [] - measureProb (Circuit.run (Circuit.ofDyadicCodes 0 [])
        (inputState 0 [])) (accepting 0)| ≤ 1 / 2 := by
  refine ⟨?_, ?_, abs_acceptProb_compileDyadicToUniformFamily_sub_le [] (ε := 1 / 2)
    (by norm_num)⟩
  · simp [dyadicCompileWidth, dyadicCompilePrec, realRotAncillas]
  · simp [compileDyadicCodesInvEps, compileDyadicCodes]

end Witnesses

end Cslib.Quantum.Synthesis
