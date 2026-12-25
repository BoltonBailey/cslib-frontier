/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games.PolyRounds
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Complexity.Classes.QIP
public import CslibFrontier.Computability.Complexity.Classes.Space

import CslibFrontier.Computability.Complexity.Classes.IP.Games.Oracle
import CslibFrontier.Computability.Complexity.Classes.IP.Shamir
import CslibFrontier.Computability.Complexity.Classes.QMA.NP
import CslibFrontier.Foundations.Quantum.Bell
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# `AM[poly] ⊆ QIP`, `IP ⊆ QIP`, and `PSPACE ⊆ QIP`

This module proves intermediate inclusions toward the open `QIP = PSPACE` landmark
(`ROADMAP.md`): every polynomial-round public-coin Arthur–Merlin game
(`Cslib.Complexity.AMPolyGameClass`, `Cslib.Complexity.AMPolyRounds`) is simulated by a
polynomial-time uniform quantum interactive proof (`Cslib.Quantum.UniformInteractiveVerifier`) over
a single-qubit message register, giving:

* `PSPACE ⊆ IP` (`Cslib.Complexity.PSPACE_subset_IP` in
  `CslibFrontier.Computability.Complexity.Classes.IP.Shamir`, [Shamir1992]);
* `IP ⊆ AM[poly]` (`Cslib.Complexity.IP_subset_AMPolyRounds` in
  `CslibFrontier.Computability.Complexity.Classes.IP.Games.Oracle`, via the polynomial-round
  Goldwasser–Sipser simulation [GoldwasserSipser1986], §4.2, pp. 64–67, as mapped in
  `CslibFrontier.Computability.Complexity.Classes.IP.Games.PolyRounds`);
* `AM[poly] ⊆ QIP` (`Cslib.Complexity.AMPolyGameClass_subset_QIP`,
  `Cslib.Complexity.AMPolyRounds_subset_QIP`), proved directly from the library's uniform quantum
  interactive proof model [Watrous2008, §VI.1, pp. 25–26].

These results are unregistered intermediate milestone steps (not recorded in
`CslibFrontierResults/`) on the path to `QIP = PSPACE`; the reverse inclusion `QIP ⊆ PSPACE`
remains open.

## Model conventions

* **`QIP` (`Cslib.Complexity.QIP` in `CslibFrontier.Computability.Complexity.Classes.QIP`,
  `UniformInteractiveVerifier` in `CslibFrontier.Computability.Circuit.Quantum.Interactive`,
  [Watrous2008, §VI.1]):** uniform polynomial-time generated `PhaseGateCode` verifier circuits
  on `privateWidth` private qubits and `messageWidth` message qubits (here `1` message qubit),
  starting in `|x 0^...⟩` and accepting by measuring qubit `0`, with completeness `2 / 3` and
  soundness `1 / 3` against every finite private-register width `p : ℕ` and arbitrary
  `(1 + p)`-qubit prover unitaries per round. As in
  `CslibFrontier.Computability.Complexity.Classes.QIP`, `QIP = ⋃_m QIP(m)` allows any polynomially
  bounded number of messages.
* **`AM[poly]` (`AMPolyGameClass`, `AMPolyRounds` in
  `CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games.PolyRounds`):** public-coin
  games whose `GameShape` move pattern and bit counts are polynomial-time computable from unary
  input length, with thresholds `(2 / 3, 1 / 3)`.
* **`IP` (`CslibFrontier.Computability.Complexity.Classes.IP.Games.Oracle`) and `PSPACE`
  (`CslibFrontier.Computability.Complexity.Classes.IP.Shamir`):** private-coin oracle-PPT
  interactive proofs and polynomial-space deterministic Turing machines over any encoding `enc`.

## Construction

Given a polynomial-time dynamic game shape `g : ℕ → GameShape` and a uniform circuit family
`F : UniformCircuitFamily` acting on `delimit x ++ t`, the verifier
`Cslib.Quantum.UniformInteractiveVerifier.ofAMGame g hg F` expands `g n` into its bit-by-bit move
pattern `pls` of length `L = transcriptLength (g n)` and runs `L` exchanges over a `1`-qubit
message register `M`:

* Qubits `0, …, n - 1` hold the input `x`.
* Qubits `n, …, n + L - 1` form a private classical transcript tape, initialized to `0`.
* Qubits `n + L, …, W₀ - 1` hold the spare qubit and workspace of `F` on words of length
  `2 n + 1 + L` (matching `Cslib.Quantum.NPVerifier.frameCodes`).
* Qubits `W₀, …, W₀ + L - 1` are private trash qubits, initialized to `0`.

Before bit `i < L`, the verifier swaps `M` with the fresh trash qubit `W₀ + i` to reset `M` to
`|0⟩`. If `pls[i] = .verifier`, the verifier applies a Hadamard gate to `n + i` and copies it into
`M` with a CNOT gate, producing `(|00⟩ + |11⟩) / √2` while retaining the classical coin copy in
`n + i`. If `pls[i] = .prover`, the verifier leaves `M` in `|0⟩`, receives the prover's response,
and copies `M` into `n + i` with a CNOT gate at the start of the next verifier turn (or the final
turn when `i = L - 1`). After all `L` bits are recorded, the final turn frames `delimit x ++ t`
into the workspace, runs the shifted circuit of `F`, and swaps its output qubit into qubit `0`.

## Main definitions

* `Cslib.Quantum.UniformInteractiveVerifier.ofAMGame`: the single-qubit-message uniform quantum
  interactive verifier simulating a dynamic public-coin game shape with a uniform final verifier
  circuit family.

## Main results

* `Cslib.Quantum.UniformInteractiveVerifier.acceptProb_ofAMGame_le`: soundness of `ofAMGame`
  against every quantum prover strategy, regardless of private-register width.
* `Cslib.Quantum.UniformInteractiveVerifier.exists_strategy_ofAMGame`: proves existence of a
  prover strategy using `transcriptLength (g |x|)` private qubits that attains the exact
  extensive-form game value (via a `noncomputable` `Gate.ofPerm` involution over classical
  optimal response bits, used strictly as a proof witness).
* `Cslib.Complexity.AMPolyGameClass_subset_QIP`, `Cslib.Complexity.AMPolyRounds_subset_QIP`:
  every polynomial-round public-coin game class is contained in `QIP`.
* `Cslib.Complexity.IP_subset_QIP`: `IP ⊆ QIP`, via `Cslib.Complexity.IP_subset_AMPolyRounds`.
* `Cslib.Complexity.PSPACE_subset_QIP`: `PSPACE ⊆ QIP`, via `Cslib.Complexity.PSPACE_subset_IP`.

## References

* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [J. Watrous, *Quantum computational complexity*][Watrous2008] (§VI.1, pp. 25–26)
-/

public section

namespace Cslib.Quantum

open Finset Turing.MultiTapeTM
open Complexity (GamePlayer GameShape encGamePlayer encGameShape)
open Complexity.GameShape (transcriptLength)

/-! ### Bit-level game expansion and evaluation -/

/-- Expand a bit-block game shape into its bit-by-bit player sequence. -/
private def bitPattern (g : GameShape) : List GamePlayer :=
  g.flatMap fun x => List.replicate x.2 x.1

private theorem length_bitPattern (g : GameShape) :
    (bitPattern g).length = transcriptLength g := by
  simp [bitPattern, transcriptLength]

/-- Bit-by-bit extensive-form value of a real-valued payoff, averaging on verifier bits and
maximizing on prover bits. -/
private noncomputable def evalBits (f : List Bool → ℝ) : List GamePlayer → List Bool → ℝ
  | [], pre => f pre
  | .verifier :: suf, pre =>
      (evalBits f suf (pre ++ [false]) + evalBits f suf (pre ++ [true])) / 2
  | .prover :: suf, pre =>
      max (evalBits f suf (pre ++ [false])) (evalBits f suf (pre ++ [true]))

private theorem evalBits_mono {f₁ f₂ : List Bool → ℝ} (pls : List GamePlayer) (pre : List Bool)
    (h : ∀ t, t.length = pre.length + pls.length → f₁ t ≤ f₂ t) :
    evalBits f₁ pls pre ≤ evalBits f₂ pls pre := by
  induction pls generalizing pre with
  | nil => exact h pre rfl
  | cons pl suf ih =>
    have hb (b : Bool) : evalBits f₁ suf (pre ++ [b]) ≤ evalBits f₂ suf (pre ++ [b]) :=
      ih (pre ++ [b]) fun t ht => h t <| by
        simp only [List.length_append, List.length_cons, List.length_nil] at ht ⊢
        omega
    cases pl
    · exact div_le_div_of_nonneg_right (add_le_add (hb false) (hb true)) (by norm_num)
    · exact max_le_max (hb false) (hb true)

private theorem evalBits_congr {f₁ f₂ : List Bool → ℝ} (pls : List GamePlayer) (pre : List Bool)
    (h : ∀ t, t.length = pre.length + pls.length → f₁ t = f₂ t) :
    evalBits f₁ pls pre = evalBits f₂ pls pre :=
  le_antisymm (evalBits_mono pls pre fun t ht => (h t ht).le)
    (evalBits_mono pls pre fun t ht => (h t ht).ge)

private theorem evalBits_shift (f : List Bool → ℝ) (pls : List GamePlayer) (pre : List Bool) :
    evalBits f pls pre = evalBits (fun t => f (pre ++ t)) pls [] := by
  induction pls generalizing f pre with
  | nil => simp [evalBits]
  | cons pl suf ih =>
    cases pl <;> simp only [evalBits, List.nil_append]
    · rw [ih f (pre ++ [false]), ih f (pre ++ [true]),
        ih (fun t => f (pre ++ t)) [false], ih (fun t => f (pre ++ t)) [true]]
      simp only [List.append_assoc]
    · rw [ih f (pre ++ [false]), ih f (pre ++ [true]),
        ih (fun t => f (pre ++ t)) [false], ih (fun t => f (pre ++ t)) [true]]
      simp only [List.append_assoc]

private theorem evalRat_one_bit_verifier (g : GameShape) (f : List Bool → ℚ) :
    Complexity.GameShape.evalRat true ((.verifier, 1) :: g) f =
      (Complexity.GameShape.evalRat true g (fun t => f (false :: t)) +
        Complexity.GameShape.evalRat true g (fun t => f (true :: t))) / 2 := by
  rw [Complexity.GameShape.evalRat_verifier, pow_one]
  congr 1
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
    (fun b => Complexity.GameShape.evalRat true g (fun t => f (b :: t))),
    Fintype.sum_bool, add_comm]
  intro r
  simp [List.ofFn_succ, Equiv.funUnique_apply]

private theorem evalRat_one_bit_prover (g : GameShape) (f : List Bool → ℚ) :
    Complexity.GameShape.evalRat true ((.prover, 1) :: g) f =
      max (Complexity.GameShape.evalRat true g (fun t => f (false :: t)))
        (Complexity.GameShape.evalRat true g (fun t => f (true :: t))) := by
  rw [Complexity.GameShape.evalRat_prover_true]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine sup'_le _ _ fun r _ => ?_
    have hr : List.ofFn r = [r 0] := by simp [List.ofFn_succ]
    rw [hr]
    cases r 0 <;> simp
  · exact le_sup'_of_le _ (mem_univ fun _ : Fin 1 => false) (by simp [List.ofFn_succ])
  · exact le_sup'_of_le _ (mem_univ fun _ : Fin 1 => true) (by simp [List.ofFn_succ])

private theorem evalBits_eq_evalRat_unit (pls : List GamePlayer) (f : List Bool → ℚ) :
    evalBits (fun t => (f t : ℝ)) pls [] =
      (Complexity.GameShape.evalRat true (pls.map fun pl => (pl, 1)) f : ℝ) := by
  induction pls generalizing f with
  | nil => simp [evalBits]
  | cons pl suf ih =>
    cases pl
    · simp only [evalBits, List.nil_append, List.map_cons, evalRat_one_bit_verifier, Rat.cast_div,
        Rat.cast_add, Rat.cast_ofNat]
      rw [evalBits_shift _ suf [false], evalBits_shift _ suf [true], ih, ih]
      rfl
    · simp only [evalBits, List.nil_append, List.map_cons, evalRat_one_bit_prover, Rat.cast_max]
      rw [evalBits_shift _ suf [false], evalBits_shift _ suf [true], ih, ih]
      rfl

private theorem evalRat_replicate_unit (pl : GamePlayer) (k : ℕ) (f : List Bool → ℚ) :
    Complexity.GameShape.evalRat true (List.replicate k (pl, 1)) f =
      Complexity.GameShape.evalRat true [(pl, k)] f := by
  induction k generalizing f with
  | zero =>
    simpa only [List.replicate_zero, List.nil_append] using
      (Complexity.GameShape.evalRat_insert_zero true [] [] pl f).symm
  | succ k ih =>
    rw [List.replicate_succ, show (pl, 1) :: List.replicate k (pl, 1) =
        [(pl, 1)] ++ List.replicate k (pl, 1) from rfl,
      Complexity.GameShape.evalRat_append]
    simp_rw [ih]
    rw [← Complexity.GameShape.evalRat_append, List.singleton_append]
    cases pl
    · simpa [Nat.add_comm] using
        Complexity.GameShape.evalRat_merge_verifier true [] [] 1 k f
    · simpa [Nat.add_comm] using
        Complexity.GameShape.evalRat_merge_prover true [] [] 1 k f

private theorem evalBits_eq_evalRat (g : GameShape) (f : List Bool → ℚ) :
    evalBits (fun t => (f t : ℝ)) (bitPattern g) [] =
      (Complexity.GameShape.evalRat true g f : ℝ) := by
  rw [evalBits_eq_evalRat_unit]
  congr 1
  induction g generalizing f with
  | nil => rfl
  | cons x g ih =>
    obtain ⟨pl, k⟩ := x
    rw [bitPattern, List.flatMap_cons, List.map_append, List.map_replicate,
      Complexity.GameShape.evalRat_append]
    simp_rw [show (g.flatMap fun y => List.replicate y.2 y.1) = bitPattern g from rfl, ih]
    rw [evalRat_replicate_unit, ← Complexity.GameShape.evalRat_append, List.singleton_append]

/-! ### Gate-code layout for `ofAMGame` -/

/-- Width of the input, transcript, spare qubit, and shifted final-circuit workspace. -/
private def evalWidth (F : UniformCircuitFamily) (n L : ℕ) : ℕ :=
  n + L + 1 + F.width (2 * n + 1 + L)

/-- Transcript length `L` of the expanded game shape at input length `n`. -/
private abbrev amL (g : ℕ → GameShape) (n : ℕ) : ℕ := (bitPattern (g n)).length

/-- Low-block width `W₀` (input, transcript, spare qubit, and `F`'s workspace). -/
private abbrev amW0 (g : ℕ → GameShape) (F : UniformCircuitFamily) (n : ℕ) : ℕ :=
  evalWidth F n (amL g n)

/-- Index `M = W₀ + L` of the single message qubit. -/
private abbrev amM (g : ℕ → GameShape) (F : UniformCircuitFamily) (n : ℕ) : ℕ :=
  amW0 g F n + amL g n

/-- Gate codes implementing the final transcript framing, shifted verifier circuit `F`, and output
swap on the framed evaluation register. -/
private def evalGateCodes (F : UniformCircuitFamily) (n L : ℕ) : List GateCode :=
  NPVerifier.frameCodes n L (n + L + 1) ++
    ((F.gates (2 * n + 1 + L)).map (GateCode.shift (n + L + 1)) ++
      GateCode.swapCodes (n + L + 1))

/-- Verifier preparation codes before bit `i`: swap message qubit `M` with trash qubit `W₀ + i`,
and on a verifier bit apply Hadamard to `n + i` and copy it into `M`. -/
private def prepCodes (n W0 M i : ℕ) (pl : GamePlayer) : List GateCode :=
  GateCode.swapWireCodes (W0 + i) M ++
    match pl with
    | .verifier => [⟨true, n + i, []⟩, ⟨false, M, [n + i]⟩]
    | .prover => []

/-- Verifier recording codes after bit `i`: on a prover bit, copy message qubit `M` into the fresh
transcript qubit `n + i`. -/
private def recordCodes (n M i : ℕ) (pl : GamePlayer) : List GateCode :=
  match pl with
  | .verifier => []
  | .prover => [⟨false, n + i, [M]⟩]

/-- Gate codes for exchange turn `i` before lifting to `PhaseGateCode`. -/
private def exchangeTurnCodes (n W0 M : ℕ) (pls : List GamePlayer) (i : ℕ) : List GateCode :=
  (if decide (0 < i) then recordCodes n M (i - 1) (pls.getD (i - 1) .verifier) else []) ++
    prepCodes n W0 M i (pls.getD i .verifier)

/-- Gate codes for the final turn before lifting to `PhaseGateCode`. -/
private def finalTurnCodes (F : UniformCircuitFamily) (n M : ℕ) (pls : List GamePlayer) :
    List GateCode :=
  (if decide (0 < pls.length) then
    recordCodes n M (pls.length - 1) (pls.getD (pls.length - 1) .verifier)
  else []) ++ evalGateCodes F n pls.length

/-! ### Polynomial-time uniformity of the gate-code layout -/

private theorem computableInPolyTime_bitPattern {g : ℕ → GameShape}
    (hg : ComputableInPolyTime g encUnary encGameShape) :
    ComputableInPolyTime (fun n => bitPattern (g n)) encUnary (encList encGamePlayer) := by
  unfold bitPattern
  exact ComputableInPolyTime.flatMapWithInput hg (by fun_prop)

private theorem computableInPolyTime_prepCodes {γ : Type} {enc : γ ↪ List Bool}
    {n W0 M i : γ → ℕ} {pl : γ → GamePlayer}
    (hn : ComputableInPolyTime n enc encUnary) (hW0 : ComputableInPolyTime W0 enc encUnary)
    (hM : ComputableInPolyTime M enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hpl : ComputableInPolyTime pl enc encGamePlayer) :
    ComputableInPolyTime (fun c => prepCodes (n c) (W0 c) (M c) (i c) (pl c))
      enc (encList encGateCode) := by
  refine GamePlayer.computableInPolyTime_cases hpl ?_ ?_
  · unfold prepCodes GateCode.swapWireCodes
    fun_prop
  · unfold prepCodes GateCode.swapWireCodes
    fun_prop

private theorem computableInPolyTime_recordCodes {γ : Type} {enc : γ ↪ List Bool}
    {n M i : γ → ℕ} {pl : γ → GamePlayer}
    (hn : ComputableInPolyTime n enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hpl : ComputableInPolyTime pl enc encGamePlayer) :
    ComputableInPolyTime (fun c => recordCodes (n c) (M c) (i c) (pl c))
      enc (encList encGateCode) := by
  refine GamePlayer.computableInPolyTime_cases hpl ?_ ?_
  · unfold recordCodes
    fun_prop
  · unfold recordCodes
    fun_prop

private theorem computableInPolyTime_evalGateCodes (F : UniformCircuitFamily) {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ComputableInPolyTime (fun n => evalGateCodes F n (L n)) encUnary (encList encGateCode) := by
  have hF := F.computableInPolyTime_gates
  have hfc := NPVerifier.computableInPolyTime_frameCodes (enc := encUnary) (n := fun n => n)
    (p := L) (o := fun n => n + L n + 1) (by fun_prop) hL (by fun_prop)
  unfold evalGateCodes GateCode.shift GateCode.relabel GateCode.swapCodes GateCode.swapWireCodes
  fun_prop

private theorem computableInPolyTime_exchangeTurns_aux {g : ℕ → GameShape}
    (hg : ComputableInPolyTime g encUnary encGameShape) (F : UniformCircuitFamily) :
    ComputableInPolyTime
      (fun n => (List.range (amL g n)).map fun i =>
        (exchangeTurnCodes n (amW0 g F n) (amM g F n) (bitPattern (g n)) i).map
          (PhaseGateCode.mk false))
      encUnary (encList (encList encPhaseGateCode)) := by
  have hpls := computableInPolyTime_bitPattern hg
  have hL : ComputableInPolyTime (amL g) encUnary encUnary := by
    unfold amL
    fun_prop
  have hF := F.computableInPolyTime_width
  have hW0 : ComputableInPolyTime (amW0 g F) encUnary encUnary := by
    unfold amW0 evalWidth
    fun_prop
  have hM : ComputableInPolyTime (amM g F) encUnary encUnary := by
    unfold amM
    fun_prop
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.mapWithInput ?_
    (f := fun (_ : ℕ × ℕ) (c : GateCode) => PhaseGateCode.mk false c) (by fun_prop)
  have hfst : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have hsnd : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have hsub : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 - 1)
      (encProd encUnary encUnary) encUnary := by polytime
  have hgetPrev := ComputableInPolyTime.listGetDWithInput (hpls.comp hfst) hsub .verifier
  have hgetCur := ComputableInPolyTime.listGetDWithInput (hpls.comp hfst) hsnd .verifier
  have hrec := ComputableInPolyTime.ite (by fun_prop : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (0 < p.2)) (encProd encUnary encUnary) encBool)
    (computableInPolyTime_recordCodes hfst (hM.comp hfst) hsub hgetPrev)
    (ComputableInPolyTime.const [])
  have hprep := computableInPolyTime_prepCodes hfst (hW0.comp hfst) (hM.comp hfst) hsnd hgetCur
  exact ((ComputableInPolyTime.listAppend encGateCode).comp (hrec.prod hprep)).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_finalTurn_aux {g : ℕ → GameShape}
    (hg : ComputableInPolyTime g encUnary encGameShape) (F : UniformCircuitFamily) :
    ComputableInPolyTime
      (fun n => (finalTurnCodes F n (amM g F n) (bitPattern (g n))).map (PhaseGateCode.mk false))
      encUnary (encList encPhaseGateCode) := by
  have hpls := computableInPolyTime_bitPattern hg
  have hL : ComputableInPolyTime (amL g) encUnary encUnary := by
    unfold amL
    fun_prop
  have hF := F.computableInPolyTime_width
  have hM : ComputableInPolyTime (amM g F) encUnary encUnary := by
    unfold amM amW0 evalWidth
    fun_prop
  refine ComputableInPolyTime.mapWithInput ?_
    (f := fun (_ : ℕ) (c : GateCode) => PhaseGateCode.mk false c) (by fun_prop)
  have hsub : ComputableInPolyTime (fun n => amL g n - 1) encUnary encUnary := by
    have : ComputableInPolyTime (fun n => (bitPattern (g n)).length) encUnary encUnary := hL
    unfold amL
    polytime
  have hid : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := ComputableInPolyTime.id'
  have hgetLast := ComputableInPolyTime.listGetDWithInput hpls hsub .verifier
  have hrec := ComputableInPolyTime.ite (by fun_prop : ComputableInPolyTime
      (fun n => decide (0 < amL g n)) encUnary encBool)
    (computableInPolyTime_recordCodes hid hM hsub hgetLast)
    (ComputableInPolyTime.const [])
  exact ((ComputableInPolyTime.listAppend encGateCode).comp
    (hrec.prod (computableInPolyTime_evalGateCodes F hL))).of_enc_eq fun _ => rfl

/-! ### Well-formedness and circuit embedding helpers -/

private theorem wellFormed_evalGateCodes (F : UniformCircuitFamily) (n L : ℕ) :
    ∀ g ∈ evalGateCodes F n L, g.WellFormed (evalWidth F n L) := by
  have h := (UniformVerifierFamily.ofNP F (Polynomial.C L)).wellFormed n
  simp only [UniformVerifierFamily.ofNP, NPVerifier.gates, NPVerifier.width,
    Polynomial.eval_C] at h
  exact h

private theorem wellFormed_prepCodes {n L W0 M i : ℕ} (hW0 : n + L < W0) (hM : M = W0 + L)
    (hi : i < L) (pl : GamePlayer) :
    ∀ g ∈ prepCodes n W0 M i pl, g.WellFormed (M + 1) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact (GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega) g hg).2
  cases pl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨by omega, rfl⟩
    · exact GateCode.wellFormed_cnot (by omega) (by omega) (by omega)
  · simp at hg

private theorem wellFormed_recordCodes {n L W0 M i : ℕ} (hW0 : n + L < W0) (hM : M = W0 + L)
    (hi : i < L) (pl : GamePlayer) :
    ∀ g ∈ recordCodes n M i pl, g.WellFormed (M + 1) := by
  intro g hg
  cases pl
  · simp [recordCodes] at hg
  · obtain rfl : g = ⟨false, n + i, [M]⟩ := List.mem_singleton.mp hg
    exact GateCode.wellFormed_cnot (by omega) (by omega) (by omega)

private theorem wellFormed_optRecord (n W0 M : ℕ) (pls : List GamePlayer)
    (hW0 : n + pls.length < W0) (hM : M = W0 + pls.length) {k : ℕ} (hk : k ≤ pls.length) :
    ∀ c ∈ (if decide (0 < k) then
        recordCodes n M (k - 1) (pls.getD (k - 1) .verifier) else []),
      c.WellFormed (M + 1) := by
  intro c hc
  split_ifs at hc with hpos
  · have hp : 0 < k := of_decide_eq_true hpos
    exact wellFormed_recordCodes hW0 hM (by omega) _ c hc
  · simp at hc

private theorem wellFormed_exchangeTurnCodes (g : ℕ → GameShape) (F : UniformCircuitFamily)
    (n : ℕ) {i : ℕ} (hi : i < amL g n) :
    ∀ c ∈ exchangeTurnCodes n (amW0 g F n) (amM g F n) (bitPattern (g n)) i,
      c.WellFormed (amM g F n + 1) := by
  have hW0 : n + amL g n < amW0 g F n := by
    unfold amW0 evalWidth
    omega
  exact List.forall_mem_append.mpr
    ⟨wellFormed_optRecord n _ _ _ hW0 rfl hi.le, wellFormed_prepCodes hW0 rfl hi _⟩

private theorem wellFormed_finalTurnCodes (g : ℕ → GameShape) (F : UniformCircuitFamily) (n : ℕ) :
    ∀ c ∈ finalTurnCodes F n (amM g F n) (bitPattern (g n)),
      c.WellFormed (amM g F n + 1) := by
  have hW0 : n + amL g n < amW0 g F n := by
    unfold amW0 evalWidth
    omega
  exact List.forall_mem_append.mpr ⟨wellFormed_optRecord n _ _ _ hW0 rfl le_rfl,
    fun c hc => (wellFormed_evalGateCodes F n (amL g n) c hc).mono (by
      unfold amM amW0
      omega)⟩

private theorem ofPhaseCodes_map_castAdd {m p : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) :
    (Circuit.ofPhaseCodes m (gs.map (PhaseGateCode.mk false))).mapWires (Fin.castAddEmb p) =
      Circuit.ofCodes (m + p) gs := by
  rw [Circuit.ofPhaseCodes_map, ← Circuit.ofCodes_map_relabel (Fin.castAddEmb p) id
    (fun _ => rfl) hgs]
  congr 1
  exact List.map_id'' (fun c : GateCode => by
    rcases c with ⟨_, _, _⟩
    simp [GateCode.relabel]) gs

/-! ### Regrouping the interactive circuit -/

private theorem flatten_regroup {α : Type*} (k : ℕ) (rec_ prep : ℕ → List α)
    (mid : Fin k → List α) (tail : List α) :
    (List.ofFn fun i : Fin k =>
      ((if decide (0 < (i : ℕ)) then rec_ ((i : ℕ) - 1) else []) ++ prep i) ++ mid i).flatten ++
      ((if decide (0 < k) then rec_ (k - 1) else []) ++ tail) =
    (List.ofFn fun i : Fin k => prep i ++ mid i ++ rec_ i).flatten ++ tail := by
  induction k generalizing tail with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
      List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.zero_lt_succ, decide_true, ↓reduceIte,
      Nat.add_sub_cancel, List.append_assoc]
    simpa only [List.append_assoc] using
      ih (fun i => mid i.castSucc) (prep k ++ mid (Fin.last k) ++ rec_ k ++ tail)

private theorem flatten_ofFn_drop {α : Type*} {L : ℕ} (f : Fin L → List α) (i : ℕ) (hi : i < L) :
    ((List.ofFn f).drop i).flatten = f ⟨i, hi⟩ ++ ((List.ofFn f).drop (i + 1)).flatten := by
  have hlen : i < (List.ofFn f).length := by simp [hi]
  rw [List.drop_eq_getElem_cons hlen, List.flatten_cons, List.getElem_ofFn]

/-! ### Wire preservation and disjoint-support measurement -/

/-- A circuit preserves computational-basis value `b` on wire `q`. -/
private def PreservesWire {N : ℕ} (q : ℕ) (C : Circuit N) : Prop :=
  ∀ (b : Bool) (ψ : Qubits N), (∀ x, readBit x q ≠ b → ψ.ofLp x = 0) →
    ∀ y, readBit y q ≠ b → (C.eval ψ).ofLp y = 0

private theorem preservesWire_nil {N : ℕ} (q : ℕ) : PreservesWire q ([] : Circuit N) :=
  fun _ _ hψ y hy => by simpa [Circuit.eval_nil] using hψ y hy

private theorem preservesWire_append {N : ℕ} {q : ℕ} {C₁ C₂ : Circuit N}
    (h₁ : PreservesWire q C₁) (h₂ : PreservesWire q C₂) :
    PreservesWire q (C₁ ++ C₂) := by
  intro b ψ hψ y hy
  rw [Circuit.eval_append]
  exact h₂ b _ (h₁ b ψ hψ) y hy

private theorem preservesWire_flatten {N q : ℕ} {cs : List (Circuit N)}
    (hcs : ∀ c ∈ cs, PreservesWire q c) : PreservesWire q cs.flatten := by
  induction cs with
  | nil => exact preservesWire_nil q
  | cons c cs ih =>
    rw [List.flatten_cons]
    exact preservesWire_append (hcs c List.mem_cons_self)
      (ih fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))

private theorem preservesWire_placedGate {N : ℕ} {q : ℕ} {g : PlacedGate N}
    (hg : ∀ i, (g.wires i : ℕ) ≠ q) : PreservesWire q [g] := by
  intro b ψ hψ y hy
  simp only [Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, unitaryEquiv_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hq : q < N
  · by_cases hxy : y ⟨q, hq⟩ = x ⟨q, hq⟩
    · have hx : readBit x q ≠ b := by simpa [readBit_of_lt _ hq, ← hxy] using hy
      rw [hψ x hx, mul_zero]
    · rw [PlacedGate.matrix_apply,
        ite_eq_right fun hall => hxy (hall ⟨q, hq⟩ fun ⟨i, hi⟩ => hg i (congrArg Fin.val hi)),
        zero_mul]
  · have hx : readBit x q ≠ b := by simpa [readBit_of_le _ (not_lt.mp hq)] using hy
    rw [hψ x hx, mul_zero]

private theorem preservesWire_ofCodes {N : ℕ} {q : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.target ≠ q) :
    PreservesWire q (Circuit.ofCodes N gs) := by
  induction gs with
  | nil => exact preservesWire_nil q
  | cons g gs ih =>
    rw [Circuit.ofCodes, List.filterMap_cons]
    have hg := hgs g List.mem_cons_self
    have ih' := ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    cases hpg : GateCode.toPlacedGate? N g with
    | none => exact ih'
    | some pg =>
      dsimp only
      refine preservesWire_append (C₁ := [pg]) (C₂ := Circuit.ofCodes N gs) ?_ ih'
      have hwf : g.WellFormed N := GateCode.isSome_toPlacedGate?_iff.mp (by simp [hpg])
      cases hh : g.isHadamard
      · obtain ⟨pg', hpg', happly⟩ := GateCode.exists_toPlacedGate?_eval_apply hh hwf
        obtain rfl : pg' = pg := Option.some.inj (hpg'.symm.trans hpg)
        intro b ψ hψ y hy
        simp only [Circuit.eval_cons, Circuit.eval_nil, happly]
        exact hψ _ (by simpa [GateCode.readBit_classicalStep, hg.symm] using hy)
      · rcases g with ⟨_ | _, t, cs⟩
        · simp at hh
        · obtain ⟨ht, rfl⟩ := hwf
          simp only [GateCode.toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at hpg
          subst hpg
          refine preservesWire_placedGate fun i => ?_
          obtain rfl : i = 0 := Subsingleton.elim i 0
          exact hg

private theorem measureProb_add_of_disjoint {N : ℕ} (q : ℕ) {φ₀ φ₁ : Qubits N}
    (h₀ : ∀ x, readBit x q ≠ false → φ₀.ofLp x = 0)
    (h₁ : ∀ x, readBit x q ≠ true → φ₁.ofLp x = 0)
    (S : Finset (Fin N → Bool)) :
    measureProb (φ₀ + φ₁) S = measureProb φ₀ S + measureProb φ₁ S := by
  simp only [measureProb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases hy : readBit y q
  · simp [h₁ y (by simp [hy])]
  · simp [h₀ y (by simp [hy])]

private theorem measureProb_eval_swapCodes {N o : ℕ} (ho : 0 < o) (hoN : o < N) (ψ : Qubits N) :
    measureProb ((Circuit.ofCodes N (GateCode.swapCodes o)).eval ψ) (accepting N) =
      measureProb ψ (univ.filter fun y => readBit y o = true) := by
  rw [Circuit.measureProb_eval_ofCodes (GateCode.isClassical_swapCodes ho hoN), measureProb,
    ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_accepting (by omega : 0 < N),
    ← readBit_fin (GateCode.classicalRun _ y)]
  exact Iff.of_eq (congrArg (· = true) (GateCode.readBit_classicalRun_swapCodes ho hoN y))

/-! ### Base-case evaluation on a fixed low block -/

private theorem measureProb_eq_sum_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (S : Finset ι) :
    measureProb ψ S = ∑ y, if y ∈ S then ‖ψ.ofLp y‖ ^ 2 else 0 := by
  rw [measureProb, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem eval_mapWires_apply_of_fixed {m N : ℕ} (e : Fin m ↪ Fin N)
    (C : Circuit m) (X₀ : Fin m → Bool) (φ : Qubits N)
    (hφ : ∀ z, z ∘ e ≠ X₀ → φ.ofLp z = 0) (y : Fin N → Bool) :
    ((C.mapWires e).eval φ).ofLp y =
      (C.eval (ket X₀)).ofLp (y ∘ e) * φ.ofLp (glue e X₀ y) := by
  simp only [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Circuit.matrix_mapWires]
  rw [Finset.sum_eq_single (glue e X₀ y)]
  · rw [ite_eq_left (agreeOff_glue e X₀ y).symm, glue_comp]
    simp [ket_apply]
  · intro z _ hz
    by_cases hoff : AgreeOff e y z
    · have hne : z ∘ e ≠ X₀ := fun hcomp =>
        hz ((hcomp ▸ glue_comp_of_agreeOff hoff.symm).symm)
      rw [hφ z hne, mul_zero]
    · rw [ite_eq_right (fun h => absurd h hoff), zero_mul]
  · intro h
    exact absurd (mem_univ _) h

private theorem measureProb_eval_mapWires_of_fixed {m N : ℕ} (hm : 0 < m) (hmN : 0 + m ≤ N)
    (C : Circuit m) (X₀ : Fin m → Bool) (φ : Qubits N)
    (hφ : ∀ z, z ∘ blockEmb 0 hmN ≠ X₀ → φ.ofLp z = 0) :
    measureProb ((C.mapWires (blockEmb 0 hmN)).eval φ) (accepting N) =
      measureProb (C.eval (ket X₀)) (accepting m) * ‖φ‖ ^ 2 := by
  let e := blockEmb 0 hmN
  have hacc (y : Fin N → Bool) : y ∈ accepting N ↔ y ∘ e ∈ accepting m := by
    rw [mem_accepting (by omega), mem_accepting hm, Function.comp_apply]
    exact Iff.of_eq (congrArg (· = true) (congrArg y (Fin.ext rfl)))
  have hsum1 : (∑ y : Fin N → Bool,
        if y ∈ accepting N then ‖((C.mapWires e).eval φ).ofLp y‖ ^ 2 else 0) =
      ∑ p : (Fin m → Bool) × ({j : Fin N // ¬∃ i, e i = j} → Bool),
        if p.1 ∈ accepting m then
          ‖(C.eval (ket X₀)).ofLp p.1‖ ^ 2 * ‖φ.ofLp ((splitEquiv e).symm (X₀, p.2))‖ ^ 2
        else 0 := by
    refine Fintype.sum_equiv (splitEquiv e) _ _ fun y => ?_
    have hglue : glue e X₀ y = (splitEquiv e).symm (X₀, (splitEquiv e y).2) := by
      rw [Equiv.eq_symm_apply, Prod.ext_iff, splitEquiv_apply_fst, glue_comp]
      exact ⟨rfl, funext fun ⟨j, hj⟩ => glue_of_not e X₀ y (forall_not_of_not_exists hj)⟩
    simp only [hacc, splitEquiv_apply_fst, eval_mapWires_apply_of_fixed e C X₀ φ hφ,
      norm_mul, mul_pow, hglue]
    rfl
  have hsum2 : (∑ y : Fin N → Bool, ‖φ.ofLp y‖ ^ 2) =
      ∑ p : (Fin m → Bool) × ({j : Fin N // ¬∃ i, e i = j} → Bool),
        ‖φ.ofLp ((splitEquiv e).symm p)‖ ^ 2 :=
    Fintype.sum_equiv (splitEquiv e) _ _ fun y => by simp
  have hnorm : (∑ u : Fin m → Bool, ∑ v : {j : Fin N // ¬∃ i, e i = j} → Bool,
        ‖φ.ofLp ((splitEquiv e).symm (u, v))‖ ^ 2) =
      ∑ v : {j : Fin N // ¬∃ i, e i = j} → Bool, ‖φ.ofLp ((splitEquiv e).symm (X₀, v))‖ ^ 2 := by
    rw [Finset.sum_eq_single X₀]
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      have hc : (splitEquiv e).symm (u, v) ∘ e = u :=
        funext fun i => splitEquiv_symm_apply_wire e u v i
      rw [hφ _ (hc.symm ▸ hu), norm_zero, zero_pow two_ne_zero]
    · intro h
      exact absurd (mem_univ _) h
  rw [measureProb_eq_sum_ite, measureProb_eq_sum_ite, EuclideanSpace.norm_sq_eq, hsum1, hsum2,
    Fintype.sum_prod_type, Fintype.sum_prod_type, hnorm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp [Finset.mul_sum]

private theorem measureProb_evalGateCodes_base (F : UniformCircuitFamily) {n L N : ℕ}
    (hN : evalWidth F n L ≤ N) {x pre : List Bool} (hx : x.length = n) (hpre : pre.length = L)
    (φ : Qubits N)
    (hxφ : ∀ z q, q < n → φ.ofLp z ≠ 0 → readBit z q = x.getD q false)
    (hpφ : ∀ z j, j < L → φ.ofLp z ≠ 0 → readBit z (n + j) = pre.getD j false)
    (hwφ : ∀ z q, n + L ≤ q → q < evalWidth F n L → φ.ofLp z ≠ 0 → readBit z q = false) :
    measureProb ((Circuit.ofCodes N (evalGateCodes F n L)).eval φ) (accepting N) =
      F.acceptProb (delimit x ++ pre) * ‖φ‖ ^ 2 := by
  let W0 := evalWidth F n L
  let o := n + L + 1
  have hWdef : W0 = o + F.width (2 * n + 1 + L) := rfl
  have hle : 0 + W0 ≤ N := by omega
  have hmap : Circuit.ofCodes N (evalGateCodes F n L) =
      (Circuit.ofCodes W0 (evalGateCodes F n L)).mapWires (blockEmb 0 hle) := by
    rw [← Circuit.ofCodes_map_shift hle (wellFormed_evalGateCodes F n L),
      List.map_id'' (fun c => GateCode.shift_zero c)]
  rw [hmap, measureProb_eval_mapWires_of_fixed (by omega) hle _ (inputState W0 (x ++ pre)) φ]
  · subst hx
    have hnp := UniformVerifierFamily.measureProb_ofNP_inputState F (Polynomial.C L) x pre
      (by simp [hpre])
    have hWnp : NPVerifier.width F (Polynomial.C L) x.length = W0 := by
      simp [NPVerifier.width, W0, evalWidth]
    have hGnp : NPVerifier.gates F (Polynomial.C L) x.length = evalGateCodes F x.length L := by
      simp [NPVerifier.gates, evalGateCodes]
    have hcongr : ∀ {a b : ℕ} (_ : a = b) {gs : List GateCode} {w : List Bool},
        measureProb ((Circuit.ofCodes a gs).eval (ket (inputState a w))) (accepting a) =
        measureProb ((Circuit.ofCodes b gs).eval (ket (inputState b w))) (accepting b) := by
      rintro a _ rfl _ _
      rfl
    rw [hGnp, hcongr hWnp] at hnp
    exact congrArg (· * ‖φ‖ ^ 2) hnp
  · intro z hz
    by_contra hnz
    refine hz <| funext fun i => ?_
    rw [Function.comp_apply, ← readBit_fin z]
    change readBit z i.val = (x ++ pre).getD i.val false
    by_cases h1 : i.val < n
    · rw [hxφ z i.val h1 hnz, List.getD_append _ _ _ _ (by omega)]
    · by_cases h2 : i.val < n + L
      · rw [show i.val = n + (i.val - n) by omega, hpφ z (i.val - n) (by omega) hnz,
          List.getD_append_right _ _ _ _ (by omega), hx, Nat.add_sub_cancel_left]
      · rw [hwφ z i.val (by omega) i.isLt hnz, List.getD_eq_default]
        simp only [List.length_append, hx, hpre]
        omega

/-! ### Single-bit coin preparation and basis-state invariants -/

/-- Basis-state invariant before processing bit `i` of a transcript with prefix `pre`. -/
private def ValidBasis (n L W0 N i : ℕ) (x pre : List Bool) (y : Fin N → Bool) : Prop :=
  (∀ q < n, readBit y q = x.getD q false) ∧
  (∀ j < i, readBit y (n + j) = pre.getD j false) ∧
  (∀ j, i ≤ j → j < L → readBit y (n + j) = false) ∧
  (∀ q, n + L ≤ q → q < W0 → readBit y q = false) ∧
  (∀ j, i ≤ j → j < L → readBit y (W0 + j) = false)

/-- Basis-state invariant during bit `i`, leaving wires `n + i` and `W₀ + i` unconstrained. -/
private def ValidMid (n L W0 N i : ℕ) (x pre : List Bool) (y : Fin N → Bool) : Prop :=
  (∀ q < n, readBit y q = x.getD q false) ∧
  (∀ j < i, readBit y (n + j) = pre.getD j false) ∧
  (∀ j, i + 1 ≤ j → j < L → readBit y (n + j) = false) ∧
  (∀ q, n + L ≤ q → q < W0 → readBit y q = false) ∧
  (∀ j, i + 1 ≤ j → j < L → readBit y (W0 + j) = false)

private theorem validMid_of_agree {n L W0 N i : ℕ} (hW0 : n + L < W0) (hi : i < L)
    {x pre : List Bool} {y z : Fin N → Bool} (hz : ValidMid n L W0 N i x pre z)
    (hag : ∀ q < W0 + L, q ≠ n + i → q ≠ W0 + i → readBit y q = readBit z q) :
    ValidMid n L W0 N i x pre y :=
  ⟨fun q hq => (hag q (by omega) (by omega) (by omega)).trans (hz.1 q hq),
   fun j hj => (hag _ (by omega) (by omega) (by omega)).trans (hz.2.1 j hj),
   fun j h1 h2 => (hag _ (by omega) (by omega) (by omega)).trans (hz.2.2.1 j h1 h2),
   fun q h1 h2 => (hag q (by omega) (by omega) (by omega)).trans (hz.2.2.2.1 q h1 h2),
   fun j h1 h2 => (hag _ (by omega) (by omega) (by omega)).trans (hz.2.2.2.2 j h1 h2)⟩

private theorem validBasis_succ_of_mid {n L W0 N i : ℕ} {x pre : List Bool} (hpre : pre.length = i)
    {c : Bool} {y : Fin N → Bool} (hm : ValidMid n L W0 N i x pre y) (hc : readBit y (n + i) = c) :
    ValidBasis n L W0 N (i + 1) x (pre ++ [c]) y := by
  refine ⟨hm.1, fun j hj => ?_, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
  by_cases hji : j < i
  · rw [hm.2.1 j hji, List.getD_append _ _ _ _ (by omega)]
  · obtain rfl : j = i := by omega
    rw [hc, List.getD_append_right _ _ _ _ (by omega), hpre, Nat.sub_self]
    rfl

private theorem validMid_bit_preserved {n L W0 N i : ℕ} (hW0 : n + L < W0) (hi : i < L)
    (pg : PlacedGate N) (hpg : ∀ j, W0 + L ≤ (pg.wires j : ℕ))
    {x pre : List Bool} {c : Bool} {ψ : Qubits N}
    (hψ : ∀ z, ψ.ofLp z ≠ 0 → ValidMid n L W0 N i x pre z ∧ readBit z (n + i) = c)
    (y : Fin N → Bool) (hy : (pg.eval ψ).ofLp y ≠ 0) :
    ValidMid n L W0 N i x pre y ∧ readBit y (n + i) = c := by
  have hfix (q : ℕ) (hq : q < W0 + L) (b : Bool) (hb : ∀ z, ψ.ofLp z ≠ 0 → readBit z q = b) :
      readBit y q = b := by
    by_contra hne
    have hwire : ∀ j, (pg.wires j : ℕ) ≠ q := fun j => by
      have hj := hpg j
      omega
    have h0 := preservesWire_placedGate hwire b ψ
      (fun z hz => by_contra fun hnz => hz (hb z hnz)) y hne
    exact hy (by simpa [Circuit.eval_cons, Circuit.eval_nil] using h0)
  exact ⟨⟨fun q hq => hfix q (by omega) _ fun z hz => (hψ z hz).1.1 q hq,
    fun j hj => hfix (n + j) (by omega) _ fun z hz => (hψ z hz).1.2.1 j hj,
    fun j h1 h2 => hfix (n + j) (by omega) false fun z hz => (hψ z hz).1.2.2.1 j h1 h2,
    fun q h1 h2 => hfix q (by omega) false fun z hz => (hψ z hz).1.2.2.2.1 q h1 h2,
    fun j h1 h2 => hfix (W0 + j) (by omega) false fun z hz => (hψ z hz).1.2.2.2.2 j h1 h2⟩,
    hfix (n + i) (by omega) c fun z hz => (hψ z hz).2⟩

private theorem isClassical_cnot {N dst src : ℕ} (hd : dst < N) (hs : src < N) (hne : dst ≠ src) :
    GateCode.IsClassical N [⟨false, dst, [src]⟩] := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  exact ⟨rfl, GateCode.wellFormed_cnot hd hs hne⟩

private theorem eval_bellPairCodes_ket {N t M : ℕ} (ht : t < N) (hM : M < N) (hne : t ≠ M)
    (z : Fin N → Bool) (hzt : z ⟨t, ht⟩ = false) (hzM : z ⟨M, hM⟩ = false) :
    (Circuit.ofCodes N [⟨true, t, []⟩, ⟨false, M, [t]⟩]).eval (ket z) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket z + ket (GateCode.classicalRun (GateCode.flipCodes [t, M]) z)) := by
  obtain ⟨pg, hpg⟩ : ∃ pg, GateCode.toPlacedGate? N ⟨true, t, []⟩ = some pg :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
  rw [Circuit.ofCodes, List.filterMap_cons, hpg, Circuit.eval_cons,
    GateCode.eval_toPlacedGate_hadamard_ket hpg ht, Fintype.sum_bool, add_comm]
  change (Circuit.ofCodes N [⟨false, M, [t]⟩]).eval _ = _
  simp only [hzt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, map_add, map_smul,
    Circuit.eval_ofCodes_ket (isClassical_cnot hM ht hne.symm), smul_add]
  have h0 : GateCode.classicalRun [⟨false, M, [t]⟩] (Function.update z ⟨t, ht⟩ false) = z := by
    have hzt' : readBit (Function.update z ⟨t, ht⟩ false) t = false := by
      simp [readBit_update]
    refine funext_readBit fun k => ?_
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    simp only [List.all_cons, List.all_nil, Bool.and_true, hzt', Bool.and_false, Bool.xor_false,
      readBit_update]
    split_ifs with hkt
    · subst hkt
      exact ((readBit_of_lt z ht).trans hzt).symm
    · rfl
  have h1 : GateCode.classicalRun [⟨false, M, [t]⟩] (Function.update z ⟨t, ht⟩ true) =
      GateCode.classicalRun (GateCode.flipCodes [t, M]) z := by
    refine funext_readBit fun k => ?_
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep,
      GateCode.readBit_classicalRun_flipCodes (by simp [hne]) (fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> assumption)]
    simp only [List.all_cons, List.all_nil, Bool.and_true, readBit_update, readBit_of_lt _ ht,
      Function.update_self, Bool.and_true, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hkM : k = M
    · subst hkM
      simp [hM, hne.symm, readBit_of_lt _ hM, hzM]
    · by_cases hkt : k = t
      · subst hkt
        simp [hkM, readBit_of_lt _ ht, hzt]
      · simp [hkM, hkt]
  rw [h0, h1]

private theorem eval_bellPairCodes {N t M : ℕ} (ht : t < N) (hM : M < N) (hne : t ≠ M)
    (ψ : Qubits N) (hψt : ∀ z, readBit z t ≠ false → ψ.ofLp z = 0)
    (hψM : ∀ z, readBit z M ≠ false → ψ.ofLp z = 0) :
    (Circuit.ofCodes N [⟨true, t, []⟩, ⟨false, M, [t]⟩]).eval ψ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ψ + (Circuit.ofCodes N (GateCode.flipCodes [t, M])).eval ψ) := by
  rw [← sum_smul_ket ψ, map_sum, map_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hnz : ψ.ofLp z = 0
  · simp [hnz]
  · have hzt : z ⟨t, ht⟩ = false := by
      by_contra hc
      exact hnz (hψt z (by rwa [readBit_of_lt _ ht]))
    have hzM : z ⟨M, hM⟩ = false := by
      by_contra hc
      exact hnz (hψM z (by rwa [readBit_of_lt _ hM]))
    have hfl : GateCode.IsClassical N (GateCode.flipCodes [t, M]) :=
      GateCode.isClassical_flipCodes fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> assumption
    rw [map_smul, map_smul, eval_bellPairCodes_ket ht hM hne z hzt hzM,
      Circuit.eval_ofCodes_ket hfl, smul_add, smul_add, smul_add,
      smul_comm (ψ.ofLp z), smul_comm (ψ.ofLp z)]

private theorem wellFormed_ofAMGame (g : ℕ → GameShape) (F : UniformCircuitFamily) (n : ℕ) :
    ∀ gates ∈ ((List.range (amL g n)).map fun i =>
        (exchangeTurnCodes n (amW0 g F n) (amM g F n) (bitPattern (g n)) i).map
          (PhaseGateCode.mk false)) ++
        [(finalTurnCodes F n (amM g F n) (bitPattern (g n))).map (PhaseGateCode.mk false)],
      ∀ c ∈ gates,
        c.WellFormed (evalWidth F n (transcriptLength (g n)) + transcriptLength (g n) + 1) := by
  intro gates hgates c hc
  have hlen : amL g n = transcriptLength (g n) := length_bitPattern (g n)
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hgates
  rcases hgates with ⟨i, hi, rfl⟩ | rfl
  · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hc
    change gc.WellFormed _
    rw [← hlen]
    exact wellFormed_exchangeTurnCodes g F n hi gc hgc
  · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hc
    change gc.WellFormed _
    rw [← hlen]
    exact wellFormed_finalTurnCodes g F n gc hgc

/-! ### Main definition: `UniformInteractiveVerifier.ofAMGame` -/

namespace UniformInteractiveVerifier

/-- The single-qubit-message uniform quantum interactive verifier simulating a polynomial-time
dynamic public-coin game shape `g` with final verifier circuit family `F`. -/
def ofAMGame (g : ℕ → GameShape) (hg : ComputableInPolyTime g encUnary encGameShape)
    (F : UniformCircuitFamily) : UniformInteractiveVerifier where
  privateWidth n := evalWidth F n (transcriptLength (g n)) + transcriptLength (g n)
  messageWidth _ := 1
  exchangeTurns n :=
    (List.range (amL g n)).map fun i =>
      (exchangeTurnCodes n (amW0 g F n) (amM g F n) (bitPattern (g n)) i).map
        (PhaseGateCode.mk false)
  finalTurn n :=
    (finalTurnCodes F n (amM g F n) (bitPattern (g n))).map (PhaseGateCode.mk false)
  computableInPolyTime_privateWidth := by
    have hL := Complexity.GameShape.computableInPolyTime_transcriptLength hg
    have hF := F.computableInPolyTime_width
    unfold evalWidth
    fun_prop
  computableInPolyTime_messageWidth := ComputableInPolyTime.const 1
  computableInPolyTime_exchangeTurns := computableInPolyTime_exchangeTurns_aux hg F
  computableInPolyTime_finalTurn := computableInPolyTime_finalTurn_aux hg F
  le_privateWidth n := by
    unfold evalWidth
    omega
  privateWidth_pos n := by
    unfold evalWidth
    omega
  wellFormed := wellFormed_ofAMGame g F

/-! ### Grouped round circuits and tail structure -/

section Analysis

variable (g : ℕ → GameShape) (hg : ComputableInPolyTime g encUnary encGameShape)
variable (F : UniformCircuitFamily) (n p : ℕ)

private abbrev amN := (ofAMGame g hg F).privateWidth n + (ofAMGame g hg F).messageWidth n + p

private theorem length_exchangeTurns_ofAMGame :
    ((ofAMGame g hg F).exchangeTurns n).length = amL g n := by
  simp [ofAMGame]

private theorem privateWidth_ofAMGame_eq : (ofAMGame g hg F).privateWidth n = amM g F n := by
  simp [ofAMGame, amM, amW0, amL, length_bitPattern]

private theorem amN_eq : amN g hg F n p = amM g F n + 1 + p := by
  rw [amN, privateWidth_ofAMGame_eq]
  rfl

private theorem amM_eq : amM g F n = amW0 g F n + amL g n := rfl

private theorem amW0_gt : n + amL g n < amW0 g F n := by
  unfold amW0 evalWidth
  omega

/-- The final circuit without its trailing output swap. -/
private noncomputable def evalBodyCircuit : Circuit (amN g hg F n p) :=
  Circuit.ofCodes (amN g hg F n p)
    (NPVerifier.frameCodes n (amL g n) (n + amL g n + 1) ++
      (F.gates (2 * n + 1 + amL g n)).map (GateCode.shift (n + amL g n + 1)))

/-- One grouped exchange round (preparation, prover unitary, and optional prover-bit recording). -/
private noncomputable def roundCircuit
    (strategy : (ofAMGame g hg F).Strategy n p) (i : Fin (amL g n)) :
    Circuit (amN g hg F n p) :=
  Circuit.ofCodes (amN g hg F n p)
      (prepCodes n (amW0 g F n) (amM g F n) i.val ((bitPattern (g n)).getD i.val .verifier)) ++
    [⟨_, strategy (i.cast (length_exchangeTurns_ofAMGame g hg F n).symm),
      (ofAMGame g hg F).proverWires n p⟩] ++
    Circuit.ofCodes (amN g hg F n p)
      (recordCodes n (amM g F n) i.val ((bitPattern (g n)).getD i.val .verifier))

/-- The protocol circuit from round `k` through the end of the unswapped final circuit. -/
private noncomputable def tailCircuit
    (strategy : (ofAMGame g hg F).Strategy n p) (k : ℕ) : Circuit (amN g hg F n p) :=
  ((List.ofFn (roundCircuit g hg F n p strategy)).drop k).flatten ++ evalBodyCircuit g hg F n p

private theorem tailCircuit_cons (strategy : (ofAMGame g hg F).Strategy n p)
    {i : ℕ} (hi : i < amL g n) :
    tailCircuit g hg F n p strategy i =
      roundCircuit g hg F n p strategy ⟨i, hi⟩ ++ tailCircuit g hg F n p strategy (i + 1) := by
  simp only [tailCircuit, flatten_ofFn_drop _ i hi, List.append_assoc]

/-- The measurement event before the trailing swap: qubit `n + L + 1` reads `true`. -/
private def acceptBeforeSwap : Finset (Fin (amN g hg F n p) → Bool) :=
  univ.filter fun y => readBit y (n + amL g n + 1) = true

private theorem liftV_map_ofAMGame {gs : List GateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed (amM g F n + 1)) :
    (Circuit.ofPhaseCodes ((ofAMGame g hg F).privateWidth n + (ofAMGame g hg F).messageWidth n)
      (gs.map (PhaseGateCode.mk false))).mapWires ((ofAMGame g hg F).verifierWires n p) =
      Circuit.ofCodes (amN g hg F n p) gs := by
  have hgs' : ∀ c ∈ gs,
      c.WellFormed ((ofAMGame g hg F).privateWidth n + (ofAMGame g hg F).messageWidth n) := by
    rwa [privateWidth_ofAMGame_eq]
  exact ofPhaseCodes_map_castAdd hgs'

private theorem finalTurn_mapWires_eq :
    (Circuit.ofPhaseCodes _ ((ofAMGame g hg F).finalTurn n)).mapWires
        ((ofAMGame g hg F).verifierWires n p) =
      ((if decide (0 < amL g n) then
          Circuit.ofCodes (amN g hg F n p)
            (recordCodes n (amM g F n) (amL g n - 1)
              ((bitPattern (g n)).getD (amL g n - 1) .verifier))
        else []) ++ evalBodyCircuit g hg F n p) ++
        Circuit.ofCodes (amN g hg F n p) (GateCode.swapCodes (n + amL g n + 1)) := by
  have hwf_f := wellFormed_finalTurnCodes g F n
  change (Circuit.ofPhaseCodes _
      ((finalTurnCodes F n (amM g F n) (bitPattern (g n))).map (PhaseGateCode.mk false))).mapWires
      ((ofAMGame g hg F).verifierWires n p) = _
  rw [liftV_map_ofAMGame g hg F n p hwf_f, finalTurnCodes, Circuit.ofCodes_append, evalGateCodes,
    Circuit.ofCodes_append, Circuit.ofCodes_append, evalBodyCircuit, Circuit.ofCodes_append]
  split_ifs <;> simp [List.append_assoc]

private theorem interaction_ofAMGame_eq (strategy : (ofAMGame g hg F).Strategy n p) :
    (ofAMGame g hg F).interaction n strategy =
      tailCircuit g hg F n p strategy 0 ++
        Circuit.ofCodes (amN g hg F n p) (GateCode.swapCodes (n + amL g n + 1)) := by
  have hlen := length_exchangeTurns_ofAMGame g hg F n
  have hfn : (List.ofFn fun i : Fin ((ofAMGame g hg F).exchangeTurns n).length =>
        (Circuit.ofPhaseCodes _ ((ofAMGame g hg F).exchangeTurns n)[i]).mapWires
            ((ofAMGame g hg F).verifierWires n p) ++
          [⟨_, strategy i, (ofAMGame g hg F).proverWires n p⟩]) =
      List.ofFn fun i : Fin (amL g n) =>
        ((if decide (0 < (i : ℕ)) then
            Circuit.ofCodes (amN g hg F n p)
              (recordCodes n (amM g F n) ((i : ℕ) - 1)
                ((bitPattern (g n)).getD ((i : ℕ) - 1) .verifier))
          else []) ++
          Circuit.ofCodes (amN g hg F n p)
            (prepCodes n (amW0 g F n) (amM g F n) i ((bitPattern (g n)).getD i .verifier))) ++
          [⟨_, strategy (i.cast hlen.symm), (ofAMGame g hg F).proverWires n p⟩] := by
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    have hi : i < amL g n := by simpa using h₂
    simp only [List.getElem_ofFn, Fin.cast_mk]
    congr 1
    have hwf_i := wellFormed_exchangeTurnCodes g F n hi
    have hturn : ((ofAMGame g hg F).exchangeTurns n)[(⟨i, by simpa using h₁⟩ : Fin _)] =
        (exchangeTurnCodes n (amW0 g F n) (amM g F n) (bitPattern (g n)) i).map
          (PhaseGateCode.mk false) := by
      simp [ofAMGame]
    rw [hturn, liftV_map_ofAMGame g hg F n p hwf_i, exchangeTurnCodes, Circuit.ofCodes_append]
    split_ifs <;> simp
  rw [interaction, interactionCircuit]
  dsimp only
  rw [← verifierWires, ← proverWires, hfn, finalTurn_mapWires_eq, ← List.append_assoc,
    flatten_regroup (amL g n)
    (fun i => Circuit.ofCodes (amN g hg F n p)
      (recordCodes n (amM g F n) i ((bitPattern (g n)).getD i .verifier)))
    (fun i => Circuit.ofCodes (amN g hg F n p)
      (prepCodes n (amW0 g F n) (amM g F n) i ((bitPattern (g n)).getD i .verifier)))
    (fun i => [⟨_, strategy (i.cast hlen.symm), (ofAMGame g hg F).proverWires n p⟩])
    (evalBodyCircuit g hg F n p)]
  rfl

private theorem preservesWire_roundCircuit (strategy : (ofAMGame g hg F).Strategy n p)
    (i : Fin (amL g n)) {q : ℕ} (hq : q < n + i.val) :
    PreservesWire q (roundCircuit g hg F n p strategy i) := by
  have hM := privateWidth_ofAMGame_eq g hg F n
  have hMeq := amM_eq g F n
  have hW0 := amW0_gt g F n
  refine preservesWire_append (preservesWire_append ?_ ?_) ?_
  · refine preservesWire_ofCodes fun c hc => ?_
    rcases List.mem_append.mp hc with hc | hc
    · simp only [GateCode.swapWireCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        exact Nat.ne_of_gt (by
          dsimp
          omega)
    · cases hpl : (bitPattern (g n)).getD i.val .verifier
      · rw [hpl] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;>
          exact Nat.ne_of_gt (by
            dsimp
            omega)
      · rw [hpl] at hc
        simp at hc
  · refine preservesWire_placedGate fun j => ?_
    simp only [proverWires, interactionProverWires, blockEmb_apply_val]
    have hi := i.isLt
    omega
  · refine preservesWire_ofCodes fun c hc => ?_
    cases hpl : (bitPattern (g n)).getD i.val .verifier
    · rw [hpl] at hc
      simp [recordCodes] at hc
    · rw [hpl] at hc
      obtain rfl : c = ⟨false, n + i.val, [amM g F n]⟩ := List.mem_singleton.mp hc
      dsimp
      omega

private theorem preservesWire_tailCircuit (strategy : (ofAMGame g hg F).Strategy n p)
    (k : ℕ) {q : ℕ} (hq : q < n + k) (hqL : q < n + amL g n) :
    PreservesWire q (tailCircuit g hg F n p strategy k) := by
  refine preservesWire_append (preservesWire_flatten fun c hc => ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    simp only [List.getElem_drop, List.getElem_ofFn, List.length_drop, List.length_ofFn] at hj ⊢
    exact preservesWire_roundCircuit g hg F n p strategy ⟨k + j, by omega⟩ (by
      dsimp
      omega)
  · refine preservesWire_ofCodes fun c hc => ?_
    rcases List.mem_append.mp hc with hc | hc
    · rcases NPVerifier.mem_frameCodes.mp hc with ⟨i, _, rfl | rfl⟩ | ⟨j, _, rfl⟩ <;>
        exact Nat.ne_of_gt (by
          dsimp
          omega)
    · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hc
      dsimp [GateCode.shift, GateCode.relabel]
      omega

private theorem clearCodes_valid {i : ℕ} (hi : i < amL g n) {x pre : List Bool}
    {z : Fin (amN g hg F n p) → Bool}
    (hz : ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) i x pre z) :
    let z' := GateCode.classicalRun (GateCode.swapWireCodes (amW0 g F n + i) (amM g F n)) z
    readBit z' (amM g F n) = false ∧ readBit z' (n + i) = false ∧
      ValidMid n (amL g n) (amW0 g F n) (amN g hg F n p) i x pre z' := by
  have hW0 := amW0_gt g F n
  have hMeq := amM_eq g F n
  have hN := amN_eq g hg F n p
  have hne : amW0 g F n + i ≠ amM g F n := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [GateCode.readBit_classicalRun_swapWireCodes_right hne (by omega) (by omega)]
    exact hz.2.2.2.2 i le_rfl hi
  · rw [GateCode.readBit_classicalRun_swapWireCodes_of_ne (by omega) (by omega)]
    exact hz.2.2.1 i le_rfl hi
  · exact validMid_of_agree hW0 hi
      ⟨hz.1, hz.2.1, fun j h1 h2 => hz.2.2.1 j (by omega) h2, hz.2.2.2.1,
        fun j h1 h2 => hz.2.2.2.2 j (by omega) h2⟩
      fun q hq _ hqw => GateCode.readBit_classicalRun_swapWireCodes_of_ne hqw (by omega) z

private theorem tailCircuit_base_measureProb (strategy : (ofAMGame g hg F).Strategy n p)
    {x pre : List Bool} (hx : x.length = n) (hpre : pre.length = amL g n)
    (φ : Qubits (amN g hg F n p))
    (hφ : ∀ z, ¬ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) (amL g n) x pre z →
      φ.ofLp z = 0) :
    measureProb ((tailCircuit g hg F n p strategy (amL g n)).eval φ)
      (acceptBeforeSwap g hg F n p) = F.acceptProb (delimit x ++ pre) * ‖φ‖ ^ 2 := by
  have hW0 := amW0_gt g F n
  have hWdef : evalWidth F n (amL g n) = amW0 g F n := rfl
  have hMeq := amM_eq g F n
  have hN := amN_eq g hg F n p
  rw [tailCircuit, List.drop_of_length_le (by simp), List.flatten_nil, List.nil_append,
    acceptBeforeSwap, ← measureProb_eval_swapCodes (by omega) (by omega), ← Circuit.eval_append,
    evalBodyCircuit, ← Circuit.ofCodes_append, List.append_assoc]
  exact measureProb_evalGateCodes_base F (by omega) hx hpre φ
    (fun z q hq hnz => (of_not_not fun h => hnz (hφ z h)).1 q hq)
    (fun z j hj hnz => (of_not_not fun h => hnz (hφ z h)).2.1 j hj)
    (fun z q h1 h2 hnz => (of_not_not fun h => hnz (hφ z h)).2.2.2.1 q h1 h2)

private theorem valid_after_clear {i : ℕ} (hi : i < amL g n) {x pre : List Bool}
    {φ : Qubits (amN g hg F n p)}
    (hφ : ∀ z, ¬ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) i x pre z → φ.ofLp z = 0)
    (y : Fin (amN g hg F n p) → Bool)
    (hy : ((Circuit.ofCodes (amN g hg F n p)
      (GateCode.swapWireCodes (amW0 g F n + i) (amM g F n))).eval φ).ofLp y ≠ 0) :
    readBit y (amM g F n) = false ∧ readBit y (n + i) = false ∧
      ValidMid n (amL g n) (amW0 g F n) (amN g hg F n p) i x pre y := by
  have hMeq := amM_eq g F n
  have hN := amN_eq g hg F n p
  have hcl := GateCode.isClassical_swapWireCodes
    (left := amW0 g F n + i) (right := amM g F n) (width := amN g hg F n p)
    (by omega) (by omega) (by omega)
  rw [Circuit.eval_ofCodes_apply hcl] at hy
  have hrun := clearCodes_valid g hg F n p hi (of_not_not fun h => hy (hφ _ h))
  dsimp only at hrun
  rwa [GateCode.classicalRun_classicalUnrun hcl] at hrun

private theorem valid_after_flip2 {i : ℕ} (hi : i < amL g n) {x pre : List Bool}
    {φ₁ : Qubits (amN g hg F n p)}
    (hφ₁ : ∀ z, φ₁.ofLp z ≠ 0 → readBit z (n + i) = false ∧
      ValidMid n (amL g n) (amW0 g F n) (amN g hg F n p) i x pre z)
    (y : Fin (amN g hg F n p) → Bool)
    (hy : ((Circuit.ofCodes (amN g hg F n p)
      (GateCode.flipCodes [n + i, amM g F n])).eval φ₁).ofLp y ≠ 0) :
    ValidMid n (amL g n) (amW0 g F n) (amN g hg F n p) i x pre y ∧
      readBit y (n + i) = true := by
  have hW0 := amW0_gt g F n
  have hMeq := amM_eq g F n
  have hN := amN_eq g hg F n p
  have hS : ∀ j ∈ [n + i, amM g F n], j < amN g hg F n p := fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> omega
  have hcl := GateCode.isClassical_flipCodes hS
  rw [Circuit.eval_ofCodes_apply hcl] at hy
  obtain ⟨hbit, hmid⟩ := hφ₁ _ hy
  let x₀ := GateCode.classicalUnrun (GateCode.flipCodes [n + i, amM g F n]) y
  have hy_eq : GateCode.classicalRun (GateCode.flipCodes [n + i, amM g F n]) x₀ = y :=
    GateCode.classicalRun_classicalUnrun hcl y
  have hnodup : ([n + i, amM g F n] : List ℕ).Nodup := by simp [show n + i ≠ amM g F n by omega]
  have hflip (q : ℕ) :
      readBit y q = (readBit x₀ q ^^ decide (q ∈ ([n + i, amM g F n] : List ℕ))) := by
    simpa [hy_eq] using GateCode.readBit_classicalRun_flipCodes hnodup hS x₀ q
  refine ⟨validMid_of_agree hW0 hi hmid fun q hq hqi _ => ?_, ?_⟩
  · have hnot : q ∉ ([n + i, amM g F n] : List ℕ) := by simp [hqi, show q ≠ amM g F n by omega]
    simpa [hnot] using hflip q
  · have hmem : n + i ∈ ([n + i, amM g F n] : List ℕ) := by simp
    rw [hflip (n + i), decide_eq_true hmem, Bool.xor_true,
      show readBit x₀ (n + i) = false from hbit]
    rfl

private theorem valid_after_cnot_split {i : ℕ} (hi : i < amL g n) {x pre : List Bool}
    (hpre : pre.length = i) {φ₂ : Qubits (amN g hg F n p)}
    (hφ₂ : ∀ z, φ₂.ofLp z ≠ 0 → ValidMid n (amL g n) (amW0 g F n) (amN g hg F n p) i x pre z)
    (c : Bool) (pred : (Fin (amN g hg F n p) → Bool) → Prop) [DecidablePred pred]
    (hpred : ∀ y, pred y → readBit y (n + i) = c)
    (y : Fin (amN g hg F n p) → Bool)
    (hy : ¬ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) (i + 1) x (pre ++ [c]) y) :
    (projOutcomes pred
      ((Circuit.ofCodes (amN g hg F n p) [⟨false, n + i, [amM g F n]⟩]).eval φ₂)).ofLp y =
      0 := by
  have hW0 := amW0_gt g F n
  have hMeq := amM_eq g F n
  have hN := amN_eq g hg F n p
  by_cases hp : pred y
  · have hyc := hpred y hp
    simp only [projOutcomes_apply, hp, ↓reduceIte]
    by_contra hnz
    rw [Circuit.eval_ofCodes_apply (isClassical_cnot (by omega) (by omega) (by omega))] at hnz
    exact hy (validBasis_succ_of_mid hpre (validMid_of_agree hW0 hi (hφ₂ _ hnz) fun q _ hqi _ =>
      by simp [GateCode.classicalUnrun, GateCode.readBit_classicalStep, hqi]) hyc)
  · simp [projOutcomes_apply, hp]

private theorem readBit_append_last {N q : ℕ} {pre : List Bool} {i : ℕ} (hpre : pre.length = i)
    {c : Bool} {y : Fin N → Bool} (h : readBit y q = (pre ++ [c]).getD i false) :
    readBit y q = c := by
  simpa [List.getD_append_right _ _ _ _ (le_of_eq hpre), hpre] using h

private theorem soundness_step_verifier (strategy : (ofAMGame g hg F).Strategy n p)
    {x pre : List Bool} {i : ℕ} (hi : i < amL g n) (hpre : pre.length = i)
    (hpl : (bitPattern (g n)).getD i .verifier = .verifier) {payoff : List Bool → ℝ}
    (ih : ∀ (c : Bool) (ψ : Qubits (amN g hg F n p)),
      (∀ z, ¬ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) (i + 1) x (pre ++ [c]) z →
        ψ.ofLp z = 0) →
      measureProb ((tailCircuit g hg F n p strategy (i + 1)).eval ψ) (acceptBeforeSwap g hg F n p) ≤
        evalBits payoff ((bitPattern (g n)).drop (i + 1)) (pre ++ [c]) * ‖ψ‖ ^ 2)
    (φ : Qubits (amN g hg F n p))
    (hφ : ∀ z, ¬ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) i x pre z → φ.ofLp z = 0) :
    measureProb ((tailCircuit g hg F n p strategy i).eval φ) (acceptBeforeSwap g hg F n p) ≤
      (evalBits payoff ((bitPattern (g n)).drop (i + 1)) (pre ++ [false]) +
        evalBits payoff ((bitPattern (g n)).drop (i + 1)) (pre ++ [true])) / 2 * ‖φ‖ ^ 2 := by
  have hW0 := amW0_gt g F n
  have hMeq := amM_eq g F n
  have hN := amN_eq g hg F n p
  have hM := privateWidth_ofAMGame_eq g hg F n
  set φ₁ := (Circuit.ofCodes (amN g hg F n p)
    (GateCode.swapWireCodes (amW0 g F n + i) (amM g F n))).eval φ
  set φ₁' := (Circuit.ofCodes (amN g hg F n p) (GateCode.flipCodes [n + i, amM g F n])).eval φ₁
  let pg : PlacedGate (amN g hg F n p) :=
    ⟨_, strategy ((⟨i, hi⟩ : Fin (amL g n)).cast (length_exchangeTurns_ofAMGame g hg F n).symm),
      (ofAMGame g hg F).proverWires n p⟩
  have hpg : ∀ j, amW0 g F n + amL g n ≤ (pg.wires j : ℕ) := fun j => by
    simp only [pg, proverWires, interactionProverWires, blockEmb_apply_val]
    omega
  have hφ₁ (z : Fin (amN g hg F n p) → Bool) (hz : φ₁.ofLp z ≠ 0) :=
    valid_after_clear g hg F n p hi hφ z hz
  have hψ0 : ∀ y, ¬ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) (i + 1) x
      (pre ++ [false]) y → (pg.eval φ₁).ofLp y = 0 := fun y hy => by_contra fun hnz =>
    let hv := validMid_bit_preserved hW0 hi pg hpg
      (fun z hz => ⟨(hφ₁ z hz).2.2, (hφ₁ z hz).2.1⟩) y hnz
    hy (validBasis_succ_of_mid hpre hv.1 hv.2)
  have hψ1 : ∀ y, ¬ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) (i + 1) x
      (pre ++ [true]) y → (pg.eval φ₁').ofLp y = 0 := fun y hy => by_contra fun hnz =>
    let hv := validMid_bit_preserved hW0 hi pg hpg (valid_after_flip2 g hg F n p hi
      fun z hz => ⟨(hφ₁ z hz).2.1, (hφ₁ z hz).2.2⟩) y hnz
    hy (validBasis_succ_of_mid hpre hv.1 hv.2)
  have hbell := eval_bellPairCodes (by omega) (by omega) (by omega : n + i ≠ amM g F n) φ₁
    (fun z hz => by_contra fun hnz => hz (hφ₁ z hnz).2.1)
    (fun z hz => by_contra fun hnz => hz (hφ₁ z hnz).1)
  have hpw := preservesWire_tailCircuit g hg F n p strategy (i + 1) (q := n + i) (by omega)
    (by omega)
  rw [tailCircuit_cons g hg F n p strategy hi, Circuit.eval_append, roundCircuit, hpl, prepCodes,
    recordCodes, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, Circuit.ofCodes_nil,
    Circuit.eval_nil]
  change measureProb ((tailCircuit g hg F n p strategy (i + 1)).eval
    (Circuit.eval ([pg] : Circuit _) ((Circuit.ofCodes _ _).eval φ₁))) _ ≤ _
  rw [hbell, Circuit.eval_cons, Circuit.eval_nil, map_smul, map_add, map_smul, map_add,
    measureProb_smul, norm_inv_sqrt_sq zero_le_two, measureProb_add_of_disjoint (n + i)
      (hpw false _ fun y hy => hψ0 y fun hv => hy (readBit_append_last hpre (hv.2.1 i (by omega))))
      (hpw true _ fun y hy => hψ1 y fun hv => hy (readBit_append_last hpre (hv.2.1 i (by omega))))]
  have hb0 := ih false (pg.eval φ₁) hψ0
  have hb1 := ih true (pg.eval φ₁') hψ1
  rw [pg.eval.norm_map, Circuit.norm_eval] at hb0
  rw [pg.eval.norm_map, Circuit.norm_eval, Circuit.norm_eval] at hb1
  linarith

private theorem soundness_step_prover (strategy : (ofAMGame g hg F).Strategy n p)
    {x pre : List Bool} {i : ℕ} (hi : i < amL g n) (hpre : pre.length = i)
    (hpl : (bitPattern (g n)).getD i .verifier = .prover) {payoff : List Bool → ℝ}
    (ih : ∀ (c : Bool) (ψ : Qubits (amN g hg F n p)),
      (∀ z, ¬ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) (i + 1) x (pre ++ [c]) z →
        ψ.ofLp z = 0) →
      measureProb ((tailCircuit g hg F n p strategy (i + 1)).eval ψ) (acceptBeforeSwap g hg F n p) ≤
        evalBits payoff ((bitPattern (g n)).drop (i + 1)) (pre ++ [c]) * ‖ψ‖ ^ 2)
    (φ : Qubits (amN g hg F n p))
    (hφ : ∀ z, ¬ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) i x pre z → φ.ofLp z = 0) :
    measureProb ((tailCircuit g hg F n p strategy i).eval φ) (acceptBeforeSwap g hg F n p) ≤
      max (evalBits payoff ((bitPattern (g n)).drop (i + 1)) (pre ++ [false]))
        (evalBits payoff ((bitPattern (g n)).drop (i + 1)) (pre ++ [true])) * ‖φ‖ ^ 2 := by
  have hW0 := amW0_gt g F n
  have hMeq := amM_eq g F n
  have hM := privateWidth_ofAMGame_eq g hg F n
  set φ₁ := (Circuit.ofCodes (amN g hg F n p)
    (GateCode.swapWireCodes (amW0 g F n + i) (amM g F n))).eval φ
  let pg : PlacedGate (amN g hg F n p) :=
    ⟨_, strategy ((⟨i, hi⟩ : Fin (amL g n)).cast (length_exchangeTurns_ofAMGame g hg F n).symm),
      (ofAMGame g hg F).proverWires n p⟩
  have hpg : ∀ j, amW0 g F n + amL g n ≤ (pg.wires j : ℕ) := fun j => by
    simp only [pg, proverWires, interactionProverWires, blockEmb_apply_val]
    omega
  set φ₂ := pg.eval φ₁
  set φ₃ := (Circuit.ofCodes (amN g hg F n p) [⟨false, n + i, [amM g F n]⟩]).eval φ₂
  have hφ₂ : ∀ z, φ₂.ofLp z ≠ 0 → ValidMid n (amL g n) (amW0 g F n) (amN g hg F n p) i x pre z :=
    fun z hz => (validMid_bit_preserved hW0 hi pg hpg (fun w hw =>
      let h := valid_after_clear g hg F n p hi hφ w hw
      ⟨h.2.2, h.2.1⟩) z hz).1
  rw [tailCircuit_cons g hg F n p strategy hi, Circuit.eval_append, roundCircuit, hpl, prepCodes,
    recordCodes, List.append_nil, Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons,
    Circuit.eval_nil]
  change measureProb ((tailCircuit g hg F n p strategy (i + 1)).eval φ₃) _ ≤ _
  let pred : (Fin (amN g hg F n p) → Bool) → Prop := fun z => readBit z (n + i) = false
  conv_lhs => rw [← projOutcomes_add_projOutcomes_not pred φ₃]
  have hpw := preservesWire_tailCircuit g hg F n p strategy (i + 1) (q := n + i) (by omega)
    (by omega)
  rw [map_add, measureProb_add_of_disjoint (n + i)
    (hpw false _ fun _ hy => by simp [projOutcomes_apply, pred, hy])
    (hpw true _ fun _ hy => by simp [projOutcomes_apply, pred, Bool.eq_false_iff.mpr hy])]
  have hnorm : ‖projOutcomes pred φ₃‖ ^ 2 + ‖projOutcomes (fun z => ¬pred z) φ₃‖ ^ 2 =
      ‖φ‖ ^ 2 := by
    have hfilt : univ.filter (fun z => ¬pred z) = (univ.filter pred)ᶜ := by
      ext z
      simp
    rw [norm_projOutcomes_sq, norm_projOutcomes_sq, hfilt, measureProb_compl,
      Circuit.norm_eval, pg.eval.norm_map, Circuit.norm_eval]
    ring
  have hb0 := ih false (projOutcomes pred φ₃)
    (valid_after_cnot_split g hg F n p hi hpre hφ₂ false pred fun _ h => h)
  have hb1 := ih true (projOutcomes (fun z => ¬pred z) φ₃)
    (valid_after_cnot_split g hg F n p hi hpre hφ₂ true (fun z => ¬pred z)
      fun _ h => Bool.eq_true_of_not_eq_false h)
  have hle0 := le_max_left (evalBits payoff ((bitPattern (g n)).drop (i + 1)) (pre ++ [false]))
    (evalBits payoff ((bitPattern (g n)).drop (i + 1)) (pre ++ [true]))
  have hle1 := le_max_right (evalBits payoff ((bitPattern (g n)).drop (i + 1)) (pre ++ [false]))
    (evalBits payoff ((bitPattern (g n)).drop (i + 1)) (pre ++ [true]))
  have hmul0 := mul_le_mul_of_nonneg_right hle0 (sq_nonneg ‖projOutcomes pred φ₃‖)
  have hmul1 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg ‖projOutcomes (fun z => ¬pred z) φ₃‖)
  rw [← hnorm, mul_add]
  linarith

private theorem soundness_tail (strategy : (ofAMGame g hg F).Strategy n p)
    {x : List Bool} (hx : x.length = n) (d : ℕ) :
    ∀ (pre : List Bool), pre.length = amL g n - d →
      ∀ (φ : Qubits (amN g hg F n p)),
      (∀ z, ¬ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) (amL g n - d) x pre z →
        φ.ofLp z = 0) →
      measureProb ((tailCircuit g hg F n p strategy (amL g n - d)).eval φ)
        (acceptBeforeSwap g hg F n p) ≤
        evalBits (fun t => F.acceptProb (delimit x ++ t))
          ((bitPattern (g n)).drop (amL g n - d)) pre * ‖φ‖ ^ 2 := by
  induction d with
  | zero =>
    intro pre hpre φ hφ
    simp only [Nat.sub_zero, List.drop_length, evalBits] at hpre hφ ⊢
    exact (tailCircuit_base_measureProb g hg F n p strategy hx hpre φ hφ).le
  | succ d ih =>
    by_cases hd : d < amL g n
    · set i := amL g n - (d + 1) with hi_def
      have hi : i < amL g n := by omega
      have hsucc : i + 1 = amL g n - d := by omega
      intro pre hpre φ hφ
      have hih : ∀ (c : Bool) (ψ : Qubits (amN g hg F n p)),
          (∀ z, ¬ValidBasis n (amL g n) (amW0 g F n) (amN g hg F n p) (i + 1) x (pre ++ [c]) z →
            ψ.ofLp z = 0) →
          measureProb ((tailCircuit g hg F n p strategy (i + 1)).eval ψ)
            (acceptBeforeSwap g hg F n p) ≤
            evalBits (fun t => F.acceptProb (delimit x ++ t))
              ((bitPattern (g n)).drop (i + 1)) (pre ++ [c]) * ‖ψ‖ ^ 2 := fun c ψ hψ => by
        simpa only [← hsucc] using ih (pre ++ [c]) (by simp [hpre, hsucc]) ψ
          (by simpa only [← hsucc] using hψ)
      rw [List.drop_eq_getElem_cons hi]
      have hget : (bitPattern (g n))[i] = (bitPattern (g n)).getD i .verifier := by
        simp [List.getD_eq_getElem?_getD, hi]
      cases hpl : (bitPattern (g n)).getD i .verifier
      · rw [hget, hpl, evalBits]
        exact soundness_step_verifier g hg F n p strategy hi hpre hpl hih φ hφ
      · rw [hget, hpl, evalBits]
        exact soundness_step_prover g hg F n p strategy hi hpre hpl hih φ hφ
    · have heq : amL g n - (d + 1) = amL g n - d := by omega
      simpa only [heq] using ih

end Analysis

/-! ### Completeness: noncomputable reversible prover witness -/

section Completeness

open scoped Classical in
/-- Choose a maximizing prover bit for extending `pre` over remaining turns `suf`. -/
private noncomputable def optBit (f : List Bool → ℝ) (suf : List GamePlayer)
    (pre : List Bool) : Bool :=
  decide (evalBits f suf (pre ++ [false]) ≤ evalBits f suf (pre ++ [true]))

private theorem evalBits_optBit (f : List Bool → ℝ) (suf : List GamePlayer) (pre : List Bool) :
    evalBits f suf (pre ++ [optBit f suf pre]) =
      max (evalBits f suf (pre ++ [false])) (evalBits f suf (pre ++ [true])) := by
  unfold optBit
  by_cases h : evalBits f suf (pre ++ [false]) ≤ evalBits f suf (pre ++ [true])
  · rw [decide_eq_true h, max_eq_right h]
  · rw [decide_eq_false h, max_eq_left (le_of_not_ge h)]

/-- Extract the recorded `i`-bit transcript prefix from the prover's private qubits `1, …, i`. -/
private def proverPrefix {L i : ℕ} (hi : i < L) (u : Fin (1 + L) → Bool) : List Bool :=
  List.ofFn fun j : Fin i => u ⟨1 + j.val, by omega⟩

/-- The honest prover's involution on `(message, prover-tape)` in round `i`. -/
private noncomputable def honestPerm (pls : List GamePlayer) (f : List Bool → ℝ)
    (i : Fin pls.length) (u : Fin (1 + pls.length) → Bool) : Fin (1 + pls.length) → Bool :=
  match pls.getD i.val .verifier with
  | .verifier =>
      Function.update u ⟨1 + i.val, by omega⟩ (u ⟨1 + i.val, by omega⟩ ^^ u 0)
  | .prover =>
      let b := optBit f (pls.drop (i.val + 1)) (proverPrefix i.isLt u)
      Function.update (Function.update u 0 (u 0 ^^ b))
        ⟨1 + i.val, by omega⟩ (u ⟨1 + i.val, by omega⟩ ^^ b)

private theorem proverPrefix_update {L i : ℕ} (hi : i < L) (u : Fin (1 + L) → Bool)
    (k : Fin (1 + L)) (hk : k.val = 0 ∨ k.val = 1 + i) (c : Bool) :
    proverPrefix hi (Function.update u k c) = proverPrefix hi u := by
  simp only [proverPrefix]
  congr 1
  funext j
  have hne : (⟨1 + j.val, by omega⟩ : Fin (1 + L)) ≠ k := fun h => by
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  exact Function.update_of_ne hne c u

private theorem honestPerm_involutive (pls : List GamePlayer) (f : List Bool → ℝ)
    (i : Fin pls.length) : Function.Involutive (honestPerm pls f i) := by
  intro u
  unfold honestPerm
  cases pls.getD i.val .verifier
  · funext k
    by_cases hk : k = ⟨1 + i.val, by omega⟩
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  · dsimp only
    rw [proverPrefix_update i.isLt _ _ (Or.inr rfl), proverPrefix_update i.isLt _ _ (Or.inl rfl)]
    funext k
    by_cases hk1 : k = ⟨1 + i.val, by omega⟩
    · subst hk1
      simp
    · by_cases hk0 : k = 0
      · subst hk0
        simp
      · simp [Function.update_of_ne hk1, Function.update_of_ne hk0]

private noncomputable def honestEquiv (g : ℕ → GameShape) (F : UniformCircuitFamily)
    (x : List Bool) (i : Fin (amL g x.length)) :
    Equiv.Perm (Fin (1 + transcriptLength (g x.length)) → Bool) :=
  let c : (Fin (1 + transcriptLength (g x.length)) → Bool) ≃ (Fin (1 + amL g x.length) → Bool) :=
    Equiv.arrowCongr (finCongr (by rw [amL, length_bitPattern])) (Equiv.refl Bool)
  (c.trans ((honestPerm_involutive (bitPattern (g x.length))
    (fun t => F.acceptProb (delimit x ++ t)) i).toPerm _)).trans c.symm

private noncomputable def honestStrategy (g : ℕ → GameShape)
    (hg : ComputableInPolyTime g encUnary encGameShape) (F : UniformCircuitFamily)
    (x : List Bool) :
    (ofAMGame g hg F).Strategy x.length (transcriptLength (g x.length)) :=
  fun i => Gate.ofPerm (honestEquiv g F x (i.cast (length_exchangeTurns_ofAMGame g hg F x.length)))

/-- Prover private-tape invariant before round `i`. -/
private def ProverTape (M L N i : ℕ) (pre : List Bool) (y : Fin N → Bool) : Prop :=
  (∀ j < i, readBit y (M + 1 + j) = pre.getD j false) ∧
  (∀ j, i ≤ j → j < L → readBit y (M + 1 + j) = false)

/-- Joint basis-state invariant for the honest prover before round `i`. -/
private def HonestBasis (n L W0 N i : ℕ) (x pre : List Bool) (y : Fin N → Bool) : Prop :=
  ValidBasis n L W0 N i x pre y ∧ ProverTape (W0 + L) L N i pre y

private theorem eval_honestGate_ket (g : ℕ → GameShape)
    (hg : ComputableInPolyTime g encUnary encGameShape) (F : UniformCircuitFamily)
    (x : List Bool) (i : Fin (amL g x.length))
    (z : Fin (amN g hg F x.length (transcriptLength (g x.length))) → Bool) :
    ∃ w : Fin (amN g hg F x.length (transcriptLength (g x.length))) → Bool,
      (PlacedGate.mk _
        (honestStrategy g hg F x (i.cast (length_exchangeTurns_ofAMGame g hg F x.length).symm))
        ((ofAMGame g hg F).proverWires x.length (transcriptLength (g x.length)))).eval (ket z) =
        ket w ∧
      (∀ q < amM g F x.length, readBit w q = readBit z q) ∧
      (∀ k : Fin (1 + amL g x.length), readBit w (amM g F x.length + k.val) =
        honestPerm (bitPattern (g x.length)) (fun t => F.acceptProb (delimit x ++ t)) i
          (fun r : Fin (1 + amL g x.length) => readBit z (amM g F x.length + r.val)) k) := by
  have hLT : amL g x.length = transcriptLength (g x.length) := length_bitPattern (g x.length)
  have hM := privateWidth_ofAMGame_eq g hg F x.length
  have hmw : (ofAMGame g hg F).messageWidth x.length = 1 := rfl
  let e : Fin (1 + transcriptLength (g x.length)) ↪
      Fin (amN g hg F x.length (transcriptLength (g x.length))) :=
    (ofAMGame g hg F).proverWires x.length (transcriptLength (g x.length))
  have he (k : Fin (1 + transcriptLength (g x.length))) : (e k : ℕ) = amM g F x.length + k.val := by
    change (k : ℕ) + (ofAMGame g hg F).privateWidth x.length = _
    rw [hM, Nat.add_comm]
  have hidx : (i.cast (length_exchangeTurns_ofAMGame g hg F x.length).symm).cast
      (length_exchangeTurns_ofAMGame g hg F x.length) = i := Fin.ext rfl
  let σ := honestEquiv g F x i
  refine ⟨(splitEquiv e).symm (σ (z ∘ e), (splitEquiv e z).2), ?_, ?_, ?_⟩
  · simp only [honestStrategy, hidx]
    exact PlacedGate.eval_ofPerm_ket σ e z
  · intro q hq
    by_cases hqN : q < amN g hg F x.length (transcriptLength (g x.length))
    · rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN]
      have hnot : ¬∃ k, e k = ⟨q, hqN⟩ := fun ⟨k, hk⟩ => by
        have hkv : amM g F x.length + k.val = q :=
          (he k).symm.trans (congrArg Fin.val hk)
        omega
      exact splitEquiv_symm_apply_of_not e _ _ ⟨q, hqN⟩ hnot
    · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]
  · intro k
    let k' : Fin (1 + transcriptLength (g x.length)) := ⟨k.val, k.isLt.trans_eq (by omega)⟩
    have hlt : amM g F x.length + k.val < amN g hg F x.length (transcriptLength (g x.length)) := by
      rw [← he k']
      exact (e k').isLt
    rw [readBit_of_lt _ hlt, show (⟨amM g F x.length + k.val, hlt⟩ : Fin _) = e k' from
        Fin.ext (he k').symm,
      splitEquiv_symm_apply_wire]
    dsimp only [σ, honestEquiv, Equiv.trans_apply, Function.Involutive.coe_toPerm]
    change honestPerm (bitPattern (g x.length)) (fun t => F.acceptProb (delimit x ++ t)) i
      (((finCongr _).arrowCongr (Equiv.refl Bool)) (z ∘ e)) k = _
    congr 1
    funext r
    simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
    rw [← readBit_fin z]
    exact congrArg (readBit z)
      ((he ((finCongr _).symm r)).trans (congrArg (amM g F x.length + ·) rfl))

private theorem proverTape_succ {M L N i : ℕ} {pre : List Bool} (hpre : pre.length = i) (c : Bool)
    {z₀ w : Fin N → Bool} (ht : ProverTape M L N i pre z₀)
    (hhi : ∀ j < L, readBit w (M + 1 + j) = if j = i then readBit z₀ (M + 1 + i) ^^ c
      else readBit z₀ (M + 1 + j)) (hi : i < L) :
    ProverTape M L N (i + 1) (pre ++ [c]) w := by
  refine ⟨fun j hj => ?_, fun j h1 h2 => ?_⟩
  · rw [hhi j (by omega)]
    by_cases hji : j < i
    · rw [ite_eq_right (by omega), ht.1 j hji, List.getD_append _ _ _ _ (by omega)]
    · obtain rfl : j = i := by omega
      rw [ite_eq_left rfl, ht.2 j le_rfl hi, Bool.false_xor,
        List.getD_append_right _ _ _ _ (by omega), hpre, Nat.sub_self]
      rfl
  · rw [hhi j h2, ite_eq_right (by omega)]
    exact ht.2 j (by omega) h2

private theorem honest_verifier_branch (g : ℕ → GameShape)
    (hg : ComputableInPolyTime g encUnary encGameShape) (F : UniformCircuitFamily)
    (x pre : List Bool) {i : ℕ} (hi : i < amL g x.length) (hpre : pre.length = i)
    (hpl : (bitPattern (g x.length)).getD i .verifier = .verifier) (c : Bool)
    {z₀ u w : Fin (amN g hg F x.length (transcriptLength (g x.length))) → Bool}
    (hmid : ValidMid x.length (amL g x.length) (amW0 g F x.length) _ i x pre z₀)
    (htape : ProverTape (amM g F x.length) (amL g x.length) _ i pre z₀)
    (hut : readBit u (x.length + i) = c) (huM : readBit u (amM g F x.length) = c)
    (hune : ∀ q, q ≠ x.length + i → q ≠ amM g F x.length → readBit u q = readBit z₀ q)
    (hlo : ∀ q < amM g F x.length, readBit w q = readBit u q)
    (hhi : ∀ k : Fin (1 + amL g x.length), readBit w (amM g F x.length + k.val) =
      honestPerm (bitPattern (g x.length)) (fun t => F.acceptProb (delimit x ++ t)) ⟨i, hi⟩
        (fun r : Fin (1 + amL g x.length) => readBit u (amM g F x.length + r.val)) k) :
    HonestBasis x.length (amL g x.length) (amW0 g F x.length) _ (i + 1) x (pre ++ [c]) w := by
  have hW0 := amW0_gt g F x.length
  have hMeq := amM_eq g F x.length
  refine ⟨validBasis_succ_of_mid hpre (validMid_of_agree hW0 hi hmid fun q hq hqi _ => by
      rw [hlo q hq, hune q hqi (by omega)]) (by rw [hlo _ (by omega), hut]),
    proverTape_succ hpre c htape (fun j hj => ?_) hi⟩
  rw [show amM g F x.length + 1 + j =
        amM g F x.length + (⟨1 + j, by omega⟩ : Fin (1 + amL g x.length)).val from
          Nat.add_assoc _ _ _,
    hhi ⟨1 + j, by omega⟩]
  simp only [honestPerm, hpl]
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self, ite_eq_left rfl, Fin.val_zero, Nat.add_zero, huM,
      show amM g F x.length + (1 + j) = amM g F x.length + 1 + j by omega,
      hune _ (by omega) (by omega)]
  · rw [Function.update_of_ne (fun h => hji <| by
          have hv := congrArg Fin.val h
          dsimp at hv
          omega),
      ite_eq_right hji, show amM g F x.length + (1 + j) = amM g F x.length + 1 + j by omega,
      hune _ (by omega) (by omega)]

private theorem proverTape_after_clear {L W0 N i : ℕ} (hi : i < L) {pre : List Bool}
    {z : Fin N → Bool} (ht : ProverTape (W0 + L) L N i pre z) :
    ProverTape (W0 + L) L N i pre
      (GateCode.classicalRun (GateCode.swapWireCodes (W0 + i) (W0 + L)) z) :=
  ⟨fun j hj => (GateCode.readBit_classicalRun_swapWireCodes_of_ne (by omega) (by omega) z).trans
      (ht.1 j hj),
   fun j h1 h2 => (GateCode.readBit_classicalRun_swapWireCodes_of_ne (by omega) (by omega) z).trans
      (ht.2 j h1 h2)⟩

private theorem honest_prover_branch (g : ℕ → GameShape)
    (hg : ComputableInPolyTime g encUnary encGameShape) (F : UniformCircuitFamily)
    (x pre : List Bool) {i : ℕ} (hi : i < amL g x.length) (hpre : pre.length = i)
    (hpl : (bitPattern (g x.length)).getD i .verifier = .prover)
    {z₀ w : Fin (amN g hg F x.length (transcriptLength (g x.length))) → Bool}
    (hz₀M : readBit z₀ (amM g F x.length) = false)
    (hz₀t : readBit z₀ (x.length + i) = false)
    (hz₀mid : ValidMid x.length (amL g x.length) (amW0 g F x.length) _ i x pre z₀)
    (hz₀tape : ProverTape (amM g F x.length) (amL g x.length) _ i pre z₀)
    (hw_lo : ∀ q < amM g F x.length, readBit w q = readBit z₀ q)
    (hw_hi : ∀ k : Fin (1 + amL g x.length), readBit w (amM g F x.length + k.val) =
      honestPerm (bitPattern (g x.length)) (fun t => F.acceptProb (delimit x ++ t)) ⟨i, hi⟩
        (fun r : Fin (1 + amL g x.length) => readBit z₀ (amM g F x.length + r.val)) k) :
    HonestBasis x.length (amL g x.length) (amW0 g F x.length) _ (i + 1) x
      (pre ++ [optBit (fun t => F.acceptProb (delimit x ++ t))
        ((bitPattern (g x.length)).drop (i + 1)) pre])
      (GateCode.classicalRun [⟨false, x.length + i, [amM g F x.length]⟩] w) := by
  have hW0 := amW0_gt g F x.length
  have hMeq := amM_eq g F x.length
  have hN := amN_eq g hg F x.length (transcriptLength (g x.length))
  let b := optBit (fun t => F.acceptProb (delimit x ++ t))
    ((bitPattern (g x.length)).drop (i + 1)) pre
  have hpref : proverPrefix hi (fun r => readBit z₀ (amM g F x.length + r.val)) = pre :=
    List.ext_getElem (by simp [proverPrefix, hpre]) fun j _ h₂ => by
      simpa [proverPrefix, Nat.add_assoc, List.getD_eq_getElem?_getD, h₂] using
        hz₀tape.1 j (by omega)
  have hwM : readBit w (amM g F x.length) = b := by
    have h0 := hw_hi 0
    have hne0 : (0 : Fin (1 + amL g x.length)) ≠ ⟨1 + i, by omega⟩ :=
      Fin.ne_of_val_ne (by
        dsimp
        omega)
    simp only [Fin.val_zero, Nat.add_zero, honestPerm, hpl, hpref] at h0
    rw [h0, Function.update_of_ne hne0, Function.update_self]
    change (readBit z₀ (amM g F x.length) ^^ b) = b
    rw [hz₀M, Bool.false_xor]
  refine ⟨validBasis_succ_of_mid hpre (validMid_of_agree hW0 hi hz₀mid fun q hq hqi _ => by
      simp [GateCode.readBit_classicalStep, hqi, hw_lo q hq])
    (by simp [GateCode.readBit_classicalStep,
      show x.length + i < amN g hg F x.length (transcriptLength (g x.length)) by omega,
      hw_lo (x.length + i) (by omega), hz₀t, hwM, b]),
    proverTape_succ hpre b hz₀tape (fun j hj => ?_) hi⟩
  rw [show readBit (GateCode.classicalRun [⟨false, x.length + i, [amM g F x.length]⟩] w)
        (amM g F x.length + 1 + j) = readBit w (amM g F x.length + 1 + j) by
      simp [GateCode.readBit_classicalStep,
        show amM g F x.length + 1 + j ≠ x.length + i by omega],
    show amM g F x.length + 1 + j =
      amM g F x.length + (⟨1 + j, by omega⟩ : Fin (1 + amL g x.length)).val from
        Nat.add_assoc _ _ _,
    hw_hi ⟨1 + j, by omega⟩]
  simp only [honestPerm, hpl, hpref]
  by_cases hji : j = i
  · subst hji
    simp [Function.update_self, Nat.add_assoc, b]
  · rw [Function.update_of_ne (fun h => hji <| by
        have hv := congrArg Fin.val h
        dsimp at hv
        omega),
      Function.update_of_ne (fun h => by
        have hv := congrArg Fin.val h
        dsimp at hv
        omega),
      ite_eq_right hji, Nat.add_assoc]

private theorem completeness_step_verifier (g : ℕ → GameShape)
    (hg : ComputableInPolyTime g encUnary encGameShape) (F : UniformCircuitFamily)
    (x pre : List Bool) {i : ℕ} (hi : i < amL g x.length) (hpre : pre.length = i)
    (hpl : (bitPattern (g x.length)).getD i .verifier = .verifier)
    (ih : ∀ (c : Bool) (z : Fin (amN g hg F x.length (transcriptLength (g x.length))) → Bool),
      HonestBasis x.length (amL g x.length) (amW0 g F x.length) _ (i + 1) x (pre ++ [c]) z →
      measureProb ((tailCircuit g hg F x.length (transcriptLength (g x.length))
          (honestStrategy g hg F x) (i + 1)).eval (ket z))
        (acceptBeforeSwap g hg F x.length (transcriptLength (g x.length))) =
        evalBits (fun t => F.acceptProb (delimit x ++ t))
          ((bitPattern (g x.length)).drop (i + 1)) (pre ++ [c]))
    {z : Fin (amN g hg F x.length (transcriptLength (g x.length))) → Bool}
    (hz : HonestBasis x.length (amL g x.length) (amW0 g F x.length) _ i x pre z) :
    measureProb ((tailCircuit g hg F x.length (transcriptLength (g x.length))
        (honestStrategy g hg F x) i).eval (ket z))
      (acceptBeforeSwap g hg F x.length (transcriptLength (g x.length))) =
      (evalBits (fun t => F.acceptProb (delimit x ++ t))
          ((bitPattern (g x.length)).drop (i + 1)) (pre ++ [false]) +
        evalBits (fun t => F.acceptProb (delimit x ++ t))
          ((bitPattern (g x.length)).drop (i + 1)) (pre ++ [true])) / 2 := by
  have hW0 := amW0_gt g F x.length
  have hMeq := amM_eq g F x.length
  have hN := amN_eq g hg F x.length (transcriptLength (g x.length))
  have hcl_sw := GateCode.isClassical_swapWireCodes (left := amW0 g F x.length + i)
    (right := amM g F x.length) (width := amN g hg F x.length (transcriptLength (g x.length)))
    (by omega) (by omega) (by omega)
  obtain ⟨hz₀M, hz₀t, hz₀mid⟩ := clearCodes_valid g hg F x.length
    (transcriptLength (g x.length)) hi hz.1
  have hz₀tape := proverTape_after_clear hi hz.2
  set z₀ := GateCode.classicalRun (GateCode.swapWireCodes (amW0 g F x.length + i)
    (amM g F x.length)) z
  set z₁ := GateCode.classicalRun (GateCode.flipCodes [x.length + i, amM g F x.length]) z₀
  have hS₁ : ∀ j ∈ [x.length + i, amM g F x.length],
      j < amN g hg F x.length (transcriptLength (g x.length)) := fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> omega
  have hz₁ (q : ℕ) : readBit z₁ q =
      (readBit z₀ q ^^ decide (q ∈ ([x.length + i, amM g F x.length] : List ℕ))) := by
    have hnd : ([x.length + i, amM g F x.length] : List ℕ).Nodup := by
      simp [show x.length + i ≠ amM g F x.length by omega]
    exact GateCode.readBit_classicalRun_flipCodes hnd hS₁ z₀ q
  obtain ⟨w₀, hw₀_eq, hw₀_lo, hw₀_hi⟩ := eval_honestGate_ket g hg F x ⟨i, hi⟩ z₀
  obtain ⟨w₁, hw₁_eq, hw₁_lo, hw₁_hi⟩ := eval_honestGate_ket g hg F x ⟨i, hi⟩ z₁
  have hw0_hb := honest_verifier_branch g hg F x pre hi hpre hpl false hz₀mid hz₀tape
    hz₀t hz₀M (fun _ _ _ => rfl) hw₀_lo hw₀_hi
  have hw1_hb := honest_verifier_branch g hg F x pre hi hpre hpl true hz₀mid hz₀tape
    (by simp [hz₁, hz₀t]) (by simp [hz₁, hz₀M, show amM g F x.length ≠ x.length + i by omega])
    (fun q h1 h2 => by simp [hz₁, h1, h2]) hw₁_lo hw₁_hi
  have hbell := eval_bellPairCodes_ket (N := amN g hg F x.length (transcriptLength (g x.length)))
    (t := x.length + i) (M := amM g F x.length) (by omega) (by omega) (by omega) z₀
    (by rwa [readBit_of_lt _ (by omega)] at hz₀t) (by rwa [readBit_of_lt _ (by omega)] at hz₀M)
  rw [tailCircuit_cons g hg F x.length _ (honestStrategy g hg F x) hi, Circuit.eval_append,
    roundCircuit, hpl, prepCodes, recordCodes, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, Circuit.ofCodes_nil,
    Circuit.eval_nil, Circuit.eval_ofCodes_ket hcl_sw, hbell, Circuit.eval_cons, Circuit.eval_nil,
    map_smul, map_add, hw₀_eq, hw₁_eq, map_smul, map_add, measureProb_smul,
    norm_inv_sqrt_sq zero_le_two]
  have hpw := preservesWire_tailCircuit g hg F x.length (transcriptLength (g x.length))
    (honestStrategy g hg F x) (i + 1) (q := x.length + i) (by omega) (by omega)
  rw [measureProb_add_of_disjoint (x.length + i)
    (hpw false _ fun y hy => by
      rw [ket_apply]
      exact ite_eq_right_iff.mpr fun h =>
        absurd (h ▸ readBit_append_last hpre (hw0_hb.1.2.1 i (by omega))) hy)
    (hpw true _ fun y hy => by
      rw [ket_apply]
      exact ite_eq_right_iff.mpr fun h =>
        absurd (h ▸ readBit_append_last hpre (hw1_hb.1.2.1 i (by omega))) hy),
    ih false w₀ hw0_hb, ih true w₁ hw1_hb, div_eq_inv_mul]

private theorem completeness_step_prover (g : ℕ → GameShape)
    (hg : ComputableInPolyTime g encUnary encGameShape) (F : UniformCircuitFamily)
    (x pre : List Bool) {i : ℕ} (hi : i < amL g x.length) (hpre : pre.length = i)
    (hpl : (bitPattern (g x.length)).getD i .verifier = .prover)
    (ih : ∀ (c : Bool) (z : Fin (amN g hg F x.length (transcriptLength (g x.length))) → Bool),
      HonestBasis x.length (amL g x.length) (amW0 g F x.length) _ (i + 1) x (pre ++ [c]) z →
      measureProb ((tailCircuit g hg F x.length (transcriptLength (g x.length))
          (honestStrategy g hg F x) (i + 1)).eval (ket z))
        (acceptBeforeSwap g hg F x.length (transcriptLength (g x.length))) =
        evalBits (fun t => F.acceptProb (delimit x ++ t))
          ((bitPattern (g x.length)).drop (i + 1)) (pre ++ [c]))
    {z : Fin (amN g hg F x.length (transcriptLength (g x.length))) → Bool}
    (hz : HonestBasis x.length (amL g x.length) (amW0 g F x.length) _ i x pre z) :
    measureProb ((tailCircuit g hg F x.length (transcriptLength (g x.length))
        (honestStrategy g hg F x) i).eval (ket z))
      (acceptBeforeSwap g hg F x.length (transcriptLength (g x.length))) =
      max (evalBits (fun t => F.acceptProb (delimit x ++ t))
          ((bitPattern (g x.length)).drop (i + 1)) (pre ++ [false]))
        (evalBits (fun t => F.acceptProb (delimit x ++ t))
          ((bitPattern (g x.length)).drop (i + 1)) (pre ++ [true])) := by
  have hW0 := amW0_gt g F x.length
  have hMeq := amM_eq g F x.length
  have hN := amN_eq g hg F x.length (transcriptLength (g x.length))
  have hcl_sw := GateCode.isClassical_swapWireCodes (left := amW0 g F x.length + i)
    (right := amM g F x.length) (width := amN g hg F x.length (transcriptLength (g x.length)))
    (by omega) (by omega) (by omega)
  have hcl_rec := isClassical_cnot (N := amN g hg F x.length (transcriptLength (g x.length)))
    (dst := x.length + i) (src := amM g F x.length) (by omega) (by omega) (by omega)
  obtain ⟨hz₀M, hz₀t, hz₀mid⟩ := clearCodes_valid g hg F x.length
    (transcriptLength (g x.length)) hi hz.1
  have hz₀tape := proverTape_after_clear hi hz.2
  set z₀ := GateCode.classicalRun (GateCode.swapWireCodes (amW0 g F x.length + i)
    (amM g F x.length)) z
  obtain ⟨w, hw_eq, hw_lo, hw_hi⟩ := eval_honestGate_ket g hg F x ⟨i, hi⟩ z₀
  have hw'_hb := honest_prover_branch g hg F x pre hi hpre hpl hz₀M hz₀t hz₀mid hz₀tape hw_lo hw_hi
  rw [tailCircuit_cons g hg F x.length _ (honestStrategy g hg F x) hi, Circuit.eval_append,
    roundCircuit, hpl, prepCodes, recordCodes, List.append_nil,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_ofCodes_ket hcl_sw,
    Circuit.eval_cons, Circuit.eval_nil, hw_eq, Circuit.eval_ofCodes_ket hcl_rec,
    ih _ _ hw'_hb, evalBits_optBit]

private theorem completeness_tail (g : ℕ → GameShape)
    (hg : ComputableInPolyTime g encUnary encGameShape) (F : UniformCircuitFamily)
    (x : List Bool) (d : ℕ) :
    ∀ (pre : List Bool), pre.length = amL g x.length - d →
      ∀ (z : Fin (amN g hg F x.length (transcriptLength (g x.length))) → Bool),
      HonestBasis x.length (amL g x.length) (amW0 g F x.length) _ (amL g x.length - d) x pre z →
      measureProb ((tailCircuit g hg F x.length (transcriptLength (g x.length))
          (honestStrategy g hg F x) (amL g x.length - d)).eval (ket z))
        (acceptBeforeSwap g hg F x.length (transcriptLength (g x.length))) =
        evalBits (fun t => F.acceptProb (delimit x ++ t))
          ((bitPattern (g x.length)).drop (amL g x.length - d)) pre := by
  induction d with
  | zero =>
    intro pre hpre z hz
    simp only [Nat.sub_zero, List.drop_length, evalBits] at hpre hz ⊢
    simpa [norm_ket] using tailCircuit_base_measureProb g hg F x.length _ (honestStrategy g hg F x)
      rfl hpre (ket z) fun y hy => by
        rw [ket_apply]
        exact ite_eq_right_iff.mpr fun h => absurd (h ▸ hz.1) hy
  | succ d ih =>
    by_cases hd : d < amL g x.length
    · set i := amL g x.length - (d + 1)
      have hi : i < amL g x.length := by omega
      have hsucc : i + 1 = amL g x.length - d := by omega
      intro pre hpre z hz
      have hih : ∀ (c : Bool)
          (w : Fin (amN g hg F x.length (transcriptLength (g x.length))) → Bool),
          HonestBasis x.length (amL g x.length) (amW0 g F x.length) _ (i + 1) x (pre ++ [c]) w →
          measureProb ((tailCircuit g hg F x.length (transcriptLength (g x.length))
              (honestStrategy g hg F x) (i + 1)).eval (ket w))
            (acceptBeforeSwap g hg F x.length (transcriptLength (g x.length))) =
            evalBits (fun t => F.acceptProb (delimit x ++ t))
              ((bitPattern (g x.length)).drop (i + 1)) (pre ++ [c]) := fun c w hw => by
        simpa only [← hsucc] using ih (pre ++ [c]) (by simp [hpre, hsucc]) w
          (by simpa only [← hsucc] using hw)
      rw [List.drop_eq_getElem_cons hi]
      have hget : (bitPattern (g x.length))[i] = (bitPattern (g x.length)).getD i .verifier := by
        simp [List.getD_eq_getElem?_getD, hi]
      cases hpl : (bitPattern (g x.length)).getD i .verifier
      · rw [hget, hpl, evalBits]
        exact completeness_step_verifier g hg F x pre hi hpre hpl hih hz
      · rw [hget, hpl, evalBits]
        exact completeness_step_prover g hg F x pre hi hpre hpl hih hz
    · have heq : amL g x.length - (d + 1) = amL g x.length - d := by omega
      simpa only [heq] using ih

end Completeness

private theorem inputState_valid {L W0 N : ℕ} (x : List Bool) (hxN : x.length ≤ N)
    (hxW : x.length ≤ W0) :
    ValidBasis x.length L W0 N 0 x [] (inputState N x) :=
  ⟨fun q hq => readBit_of_lt (inputState N x) (by omega),
   fun _ hj => absurd hj (Nat.not_lt_zero _),
   fun _ _ _ => readBit_inputState_of_le (by omega),
   fun _ h1 _ => readBit_inputState_of_le (by omega),
   fun _ _ _ => readBit_inputState_of_le (by omega)⟩

/-- **Soundness of `ofAMGame`**: every quantum prover strategy, regardless of private-register
width, is accepted with probability at most the extensive-form game value. -/
theorem acceptProb_ofAMGame_le (g : ℕ → GameShape)
    (hg : ComputableInPolyTime g encUnary encGameShape) (F : UniformCircuitFamily)
    (x : List Bool) {payoff : List Bool → ℚ}
    (hpayoff : ∀ t : List Bool, t.length = transcriptLength (g x.length) →
      F.acceptProb (delimit x ++ t) ≤ (payoff t : ℝ))
    {p : ℕ} (strategy : (ofAMGame g hg F).Strategy x.length p) :
    (ofAMGame g hg F).acceptProb x strategy ≤
      (Complexity.GameShape.evalRat true (g x.length) payoff : ℝ) := by
  have hW0 := amW0_gt g F x.length
  have hMeq := amM_eq g F x.length
  have hN := amN_eq g hg F x.length p
  have ho_lt : x.length + amL g x.length + 1 < amN g hg F x.length p := by omega
  rw [acceptProb_eq_measureProb, Circuit.run, interaction_ofAMGame_eq, Circuit.eval_append,
    measureProb_eval_swapCodes (by omega) ho_lt]
  have hinit := inputState_valid (L := amL g x.length) (W0 := amW0 g F x.length)
    (N := amN g hg F x.length p) x (by omega) (by omega)
  have hbound := soundness_tail g hg F x.length p strategy rfl (amL g x.length) []
    (by simp) (ket (inputState _ x)) fun z hz => by
      rw [Nat.sub_self] at hz
      rw [ket_apply]
      exact ite_eq_right_iff.mpr fun h => absurd (h ▸ hinit) hz
  simp only [Nat.sub_self, List.drop_zero, norm_ket, one_pow, mul_one] at hbound
  refine hbound.trans ?_
  rw [← evalBits_eq_evalRat]
  exact evalBits_mono (bitPattern (g x.length)) [] fun t ht =>
    hpayoff t (by simpa [length_bitPattern] using ht)

/-- **Completeness of `ofAMGame`**: proves existence of a prover strategy using
`transcriptLength (g |x|)` private qubits that attains the exact extensive-form game value
(via a `noncomputable` `Gate.ofPerm` involution over classical optimal response bits, used strictly
as a proof witness). -/
theorem exists_strategy_ofAMGame (g : ℕ → GameShape)
    (hg : ComputableInPolyTime g encUnary encGameShape) (F : UniformCircuitFamily)
    (x : List Bool) {payoff : List Bool → ℚ}
    (hpayoff : ∀ t : List Bool, t.length = transcriptLength (g x.length) →
      F.acceptProb (delimit x ++ t) = (payoff t : ℝ)) :
    ∃ strategy : (ofAMGame g hg F).Strategy x.length (transcriptLength (g x.length)),
      (ofAMGame g hg F).acceptProb x strategy =
        (Complexity.GameShape.evalRat true (g x.length) payoff : ℝ) := by
  refine ⟨honestStrategy g hg F x, ?_⟩
  have hW0 := amW0_gt g F x.length
  have hMeq := amM_eq g F x.length
  have hN := amN_eq g hg F x.length (transcriptLength (g x.length))
  have ho_lt : x.length + amL g x.length + 1 <
      amN g hg F x.length (transcriptLength (g x.length)) := by omega
  rw [acceptProb_eq_measureProb, Circuit.run, interaction_ofAMGame_eq, Circuit.eval_append,
    measureProb_eval_swapCodes (by omega) ho_lt]
  have hinit : HonestBasis x.length (amL g x.length) (amW0 g F x.length)
      (amN g hg F x.length (transcriptLength (g x.length))) 0 x [] (inputState _ x) :=
    ⟨inputState_valid x (by omega) (by omega), fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ _ => readBit_inputState_of_le (by omega)⟩
  have heq := completeness_tail g hg F x (amL g x.length) [] (by simp)
    (inputState _ x) (by simpa using hinit)
  simp only [Nat.sub_self, List.drop_zero] at heq
  change measureProb _ (acceptBeforeSwap g hg F x.length (transcriptLength (g x.length))) = _
  rw [heq, ← evalBits_eq_evalRat]
  exact evalBits_congr (bitPattern (g x.length)) [] fun t ht =>
    hpayoff t (by simpa [length_bitPattern] using ht)

end UniformInteractiveVerifier

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

private theorem acceptProb_toNat_rat {V : α × List Bool → Bool} {F : UniformCircuitFamily}
    (hF : ∀ p, F.acceptProb (encProd enc encBits p) = if V p then 1 else 0)
    (a : α) (t : List Bool) :
    F.acceptProb (delimit (enc a) ++ t) = (((V (a, t)).toNat : ℚ) : ℝ) := by
  have h := hF (a, t)
  change F.acceptProb (delimit (enc a) ++ t) = if V (a, t) then 1 else 0 at h
  rw [h]
  cases V (a, t) <;> simp

/-- **`AMPolyGameClass ⊆ QIP`**: every polynomial-round public-coin game class (with arbitrary
input-length-dependent move pattern `π`) is contained in `QIP`. -/
theorem AMPolyGameClass_subset_QIP (π : ℕ → List GamePlayer) :
    AMPolyGameClass enc π ⊆ QIP enc := by
  rintro A ⟨g, V, _, hg, hV, hA⟩
  obtain ⟨F, hF⟩ := exists_uniformCircuitFamily hV
  rw [isAMPolyGameVerifier_iff_value] at hA
  refine ⟨UniformInteractiveVerifier.ofAMGame g hg F, fun a ha => ?_, fun a ha _ strategy => ?_⟩
  · obtain ⟨strategy, hprob⟩ := UniformInteractiveVerifier.exists_strategy_ofAMGame g hg F (enc a)
      fun t _ => acceptProb_toNat_rat hF a t
    have hval : (2 : ℝ) ≤ 3 * (GameShape.evalRat true (g (enc a).length)
        fun t => ((V (a, t)).toNat : ℚ) : ℝ) := by
      exact_mod_cast (hA a).1 ha
    exact ⟨_, strategy, by linarith⟩
  · have hprob := UniformInteractiveVerifier.acceptProb_ofAMGame_le g hg F (enc a)
      (fun t _ => (acceptProb_toNat_rat hF a t).le) strategy
    have hval : 3 * (GameShape.evalRat true (g (enc a).length)
        fun t => ((V (a, t)).toNat : ℚ) : ℝ) ≤ 1 := by
      exact_mod_cast (hA a).2 ha
    linarith

/-- **`AM[k(n)] ⊆ QIP`**: every alternating polynomial-round Arthur–Merlin class is contained in
`QIP` (unregistered intermediate step toward `QIP = PSPACE`). -/
theorem AMPolyRounds_subset_QIP (k : ℕ → ℕ) : AMPolyRounds enc k ⊆ QIP enc :=
  AMPolyGameClass_subset_QIP _

/-- **`IP ⊆ QIP`**: every classical interactive proof is contained in `QIP`, via
`Cslib.Complexity.IP_subset_AMPolyRounds`
(`CslibFrontier.Computability.Complexity.Classes.IP.Games.Oracle`, following
[GoldwasserSipser1986], §4.2, pp. 64–67 as mapped in
`CslibFrontier.Computability.Complexity.Classes.IP.Games.PolyRounds`). This is an unregistered
intermediate step toward `QIP = PSPACE` (`ROADMAP.md`), where `QIP ⊆ PSPACE` remains open. -/
theorem IP_subset_QIP : IP enc ⊆ QIP enc := by
  intro A hA
  obtain ⟨k, _, hk⟩ := IP_subset_AMPolyRounds hA
  exact AMPolyRounds_subset_QIP k hk

/-- **`PSPACE ⊆ QIP`**: every language in `PSPACE` has a quantum interactive proof, via Shamir's
theorem `Cslib.Complexity.PSPACE_subset_IP`
(`CslibFrontier.Computability.Complexity.Classes.IP.Shamir`, [Shamir1992]). This is an unregistered
intermediate step toward `QIP = PSPACE` (`ROADMAP.md`), where `QIP ⊆ PSPACE` remains open. -/
theorem PSPACE_subset_QIP : PSPACE enc ⊆ QIP enc :=
  fun _ hA => IP_subset_QIP (PSPACE_subset_IP enc hA)

end Cslib.Complexity
