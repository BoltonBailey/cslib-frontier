/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BQP.Time
public import CslibFrontier.Computability.Circuit.Quantum.PathNetworkPolyTime
public import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.FastLeaves
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace
import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.ContractionCall
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Foundations.Data.Nat.SqrtLog.Linear

/-!
# Quantum circuits by tensor contraction: quantum time `T` in `DTIME[2 ^ O(T / √log T)]`

The probability that the final measurement of a circuit of `L` gates over the Hadamard, NOT, CNOT
and Toffoli gates finds every qubit of a list `S` in state `1` is `onesGap S / 2 ^ h`, where `h` is
the number of Hadamard gates (`Cslib.Quantum.onesProb_eq_onesGap`); acceptance is the case
`S = [0]`. The projected gap is the contraction of the network of the circuit and its mirror copy
(`Cslib.Quantum.PathNetwork.contraction_network`), and over `ℕ`, with the Hadamard sign
`2 ^ (h + 1) - 1`, its residue modulo `2 ^ (h + 1)`
(`Cslib.Quantum.PathNetwork.contraction_network_mod`). The network has `s = 4 N` edges for
`N ≤ 3 L` occurrences of qubits in gates, degree at most six and a bipartition, so it is admissible
for the contraction algorithm of Theorem D.1 of [OpenAI2026ETH]
(`CountingSimulation.fastContractionAlgorithm`) at size `s`, which contracts it in time
`2 ^ O(s / √⌊log₂ s⌋)` times a polynomial and in polynomial space. The width of the circuit does
not enter the exponent: qubits that no gate touches cost nothing.

So the projected gaps of polynomial-time computed circuits are computed by one machine in time
`2 ^ (A (L + 1) / √⌊log₂ (L + 2)⌋)` times a polynomial in the input length, and in polynomial space
(`QuantumContraction.exists_computableInO_gapValue`), and so is any polynomial-time rule applied to
two of them (`QuantumContraction.exists_computableInO_rule`). The gaps are exact, so a rule can
test a probability for zero or compare two probabilities. For a `T`-time uniform family with
`max n 2 ≤ T n`, a problem decided by such a rule lies in `⋃ C, DTIME[2 ^ (C T / √⌊log₂ T⌋)]`,
with a joint polynomial space bound `T ^ d`
(`QuantumContraction.exists_decidableInTimeAndSpace_of_onesProb`):

* `BQTIME[T]`: the acceptance gap `g` against the gap `2 ^ h` of no condition, `2 ^ h < 2 g`;
* `NQTIME[T]`: the acceptance gap is positive;
* `EQTIME[T]`, which lies in `NQTIME[T]`;
* `PostBQTIME[T]`: the gap `g` of qubits `0` and `1` against the gap `g'` of qubit `1`, `g' < 2 g`.

No time-constructibility of `T` is needed, since the machine never computes `T`. The textbook
characterizations `NQP = coC₌P` [FennerGreenHomerPruim1999] and `PostBQP = PP`
[Aaronson2005Postselection] would lose a polynomial in `T`. The novelty of these bounds has not
been established; a limited search found no direct simulation of these classes in this time.

## Main definitions

* `Cslib.Complexity.QuantumContraction.gapValue`: the projected gap as the simulator computes it.

## Main results

* `Cslib.Quantum.PathNetwork.explicitAdmissible_network`: the network is admissible.
* `Cslib.Complexity.QuantumContraction.gapValue_eq`: the simulator computes the projected gap.
* `Cslib.Complexity.QuantumContraction.exists_computableInO_gapValue`,
  `Cslib.Complexity.QuantumContraction.exists_computableInO_rule`: the simulator and its
  resources.
* `Cslib.Complexity.QuantumContraction.exists_decidableInTimeAndSpace_of_onesProb`: deciding by two
  projected gaps.
* `Cslib.Complexity.QuantumContraction.BQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two`,
  `Cslib.Complexity.QuantumContraction.NQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two`,
  `Cslib.Complexity.QuantumContraction.EQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two`,
  `Cslib.Complexity.QuantumContraction.PostBQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two`,
  with the joint forms `exists_decidableInTimeAndSpace_of_mem_BQTIME`, `…_NQTIME` and
  `…_PostBQTIME`: the class containments.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem D.1 (p. 53).
* [S. Fenner, F. Green, S. Homer, R. Pruim, *Determining acceptance possibility for a quantum
  computation is hard for the polynomial hierarchy*][FennerGreenHomerPruim1999]
* [S. Aaronson, *Quantum computing, postselection, and probabilistic
  polynomial-time*][Aaronson2005Postselection]
-/

public section

namespace Cslib.Quantum.PathNetwork

open GateCode (qubits)

open Cslib.Circuits.Frontier Cslib.Complexity.CountingSimulation

/-- The qubits of a well-formed gate code are distinct. -/
theorem nodup_qubits {m : ℕ} {g : GateCode} (h : g.WellFormed m) : (qubits g).Nodup := by
  obtain ⟨_ | _, t, cs⟩ := g
  · exact h.2.1
  · simp [qubits, h.2]

/-- **The network is admissible** at size `4 N`, its number of edges, with constant `6`, for a
nonempty list of well-formed gate codes and any measured qubits. -/
theorem explicitAdmissible_network (neg : ℕ) (S : List ℕ) (X : List Bool) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed X.length) (hne : gs ≠ []) :
    ExplicitAdmissible 6 (4 * (occurrences gs).length) (network neg S X gs) := by
  have h3 : ∀ g ∈ gs, (qubits g).length ≤ 3 := fun g hg => (hgs g hg).length_qubits_le
  have hL : 1 ≤ gs.length := List.length_pos_iff.mpr hne
  have hLN := length_le_length_occurrences gs
  have hlog : 1 ≤ Nat.log 2 (4 * (occurrences gs).length) := Nat.log_pos (by norm_num) (by omega)
  refine ⟨isRowsFirstBipartite_network neg S X fun g hg => nodup_qubits (hgs g hg), ?_, ?_, ?_,
    length_table_network neg S X h3, ?_⟩
  · rw [numEdges_network]
    omega
  · exact (maxDegree_network_le neg S X h3).trans (by omega)
  · rw [length_vertices_network]
    omega
  · rw [numEdges_network]
    omega

end Cslib.Quantum.PathNetwork

namespace Cslib.Complexity.QuantumContraction

open Quantum Quantum.PathNetwork Cslib.Circuits.Frontier Turing.MultiTapeTM Cslib.GenericRAM
  CountingSimulation ComputableInPolyTime
open Cslib.ForMathlib.Nat (mul_succ_div_sqrt_log_two_le_of_le
  add_one_pow_le_two_pow_div_sqrt_log_two)

/-! ### The simulator -/

/-- The circuits handed to the contraction algorithm: those with at least one gate. -/
@[expose] def guard (gs : List GateCode) : Bool := !gs.isEmpty

/-- The input of the contraction algorithm: the precision `h + 1`, for `h` Hadamard gates, and the
network with the measured qubits `S` and Hadamard sign `2 ^ (h + 1) - 1` on the input register
`X`. -/
@[expose] def contractionInput (S : List ℕ) (gs : List GateCode) (X : List Bool) :
    ℕ × ℕ × ExplicitTensorNetwork ℕ :=
  (hadamardCount gs + 1, network (2 ^ (hadamardCount gs + 1) - 1 : ℕ) S X gs)

/-- The answer for a circuit without gates: whether every qubit of `S` reads one in `X`. -/
@[expose] def fallback (S : List ℕ) (X : List Bool) : ℕ :=
  if S.all fun j => X.getD j false then 1 else 0

/-- **The projected gap as the simulator computes it**: the residue of the contraction of the
network modulo `2 ^ (h + 1)`, or the bits of the qubits of `S` for a circuit without gates. -/
@[expose] def gapValue (S : List ℕ) (gs : List GateCode) (X : List Bool) : ℕ :=
  if guard gs then
    let (precision, _, network) := contractionInput S gs X
    network.contraction % 2 ^ precision
  else fallback S X

/-- **The simulator computes the projected gap** of well-formed gate codes on the register `X`. -/
theorem gapValue_eq (S : List ℕ) {X : List Bool} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed X.length) : gapValue S gs X = (onesGap S gs X).toNat := by
  unfold gapValue
  split
  · exact contraction_network_mod S X gs hgs (Nat.lt_succ_self _)
  · next hg =>
    obtain rfl : gs = [] := by simpa [guard] using hg
    simp only [fallback, onesGap, hadamardCount_nil, onesTerm, pathRun, List.ofFn_zero,
      List.foldl_nil, true_and, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

/-! ### Resources -/

/-- The exponent of the contraction is at most `12 K (L + 1) / √⌊log₂ (L + 2)⌋` for `L` gates. -/
private theorem exponent_le (K : ℕ) {gs : List GateCode} {m : ℕ}
    (hgs : ∀ g ∈ gs, g.WellFormed m) (hne : gs ≠ []) :
    K * (4 * (occurrences gs).length) / Nat.sqrt (Nat.log 2 (4 * (occurrences gs).length)) ≤
      12 * K * (gs.length + 1) / Nat.sqrt (Nat.log 2 (gs.length + 2)) := by
  have hL : 1 ≤ gs.length := List.length_pos_iff.mpr hne
  have hLN := length_le_length_occurrences gs
  have hN3 := length_occurrences_le hgs
  refine Nat.div_le_div ?_ (Nat.sqrt_le_sqrt (Nat.log_mono_right (by omega))) ?_
  · have : K * (4 * (occurrences gs).length) ≤ K * (12 * (gs.length + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · exact Nat.sqrt_eq_zero.not.mpr (Nat.log_pos (by norm_num) (by omega)).ne'

section Machine

variable {α : Type} {enc : α ↪ List Bool} {gs : α → List GateCode} {X : α → List Bool}

/-- **The simulator as a certificate**: for polynomial-time computed measured qubits `S a` and
gate codes `gs a`, well formed on the polynomial-time computed register `X a`, the projected gap
is computed in time `2 ^ (A (L + 1) / √⌊log₂ (L + 2)⌋)` times a polynomial and in polynomial
space. -/
theorem exists_expTimePolySpace_gapValue {S : α → List ℕ}
    (hS : ComputableInPolyTime S enc (encList encUnary))
    (hgs : ComputableInPolyTime gs enc (encList encGateCode))
    (hX : ComputableInPolyTime X enc encBits) (hwf : ∀ a, ∀ g ∈ gs a, g.WellFormed (X a).length) :
    ∃ (A : ℕ) (c : NativeCertificate (fun a => gapValue (S a) (gs a) (X a)) enc encNat),
      c.ExpTimePolySpace fun a =>
        A * ((gs a).length + 1) / Nat.sqrt (Nat.log 2 ((gs a).length + 2)) := by
  -- the polynomial-time parts
  have hh : ComputableInPolyTime (fun a => hadamardCount (gs a)) enc encUnary := by
    simp only [hadamardCount_eq_countP]
    fun_prop
  have hguard : ComputableInPolyTime (fun a => guard (gs a)) enc encBool := by
    unfold guard
    fun_prop
  have hinput : ComputableInPolyTime (fun a => contractionInput (S a) (gs a) (X a)) enc
      (encProd encNat (encProd encNat ExplicitTensorNetwork.encExplicitNetwork)) :=
    (unary_to_binary.comp (unary_add' hh (const 1))).prod (computableInPolyTime_network
      (binary_sub' (binary_pow' (const 2) (unary_add' hh (const 1))) (const 1)) hS hX hgs)
  have hfb : ComputableInPolyTime (fun a => fallback (S a) (X a)) enc encNat :=
    ite_decide (decide_eq' (allWithInput hS (bitsGetDWithInput (hX.comp (fst _ _)) (snd _ _)
      false)) (const true)) (const 1) (const 0)
  -- the machine: the guard, then the contraction algorithm on the network or the direct answer
  obtain ⟨K, h⟩ := fastContractionAlgorithm.expTimePolySpace_branch hguard hinput hfb 6 1
    (fun a => 4 * (occurrences (gs a)).length) fun a hga => by
      have hne : gs a ≠ [] := by simpa [guard] using hga
      have hL : 1 ≤ (gs a).length := List.length_pos_iff.mpr hne
      have hLN := length_le_length_occurrences (gs a)
      have hhL : hadamardCount (gs a) ≤ (gs a).length := by
        rw [hadamardCount_eq_countP]
        exact List.countP_le_length
      dsimp only [contractionInput]
      exact ⟨by omega, by omega, by omega, explicitAdmissible_network _ (S a) (X a) (hwf a) hne⟩
  exact ⟨12 * K, _, h _ fun a hga => exponent_le K (hwf a) (by simpa [guard] using hga)⟩

/-- **The simulator.** For polynomial-time computed measured qubits `S a` and gate codes `gs a`,
well formed on the polynomial-time computed register `X a`, one machine computes
`gapValue (S a) (gs a) (X a)`, the projected gap (`QuantumContraction.gapValue_eq`), in time
`2 ^ (A (L + 1) / √⌊log₂ (L + 2)⌋)` times a polynomial in the input length and in polynomial
space, where `L` is the number of gates. -/
theorem exists_computableInO_gapValue {S : α → List ℕ}
    (hS : ComputableInPolyTime S enc (encList encUnary))
    (hgs : ComputableInPolyTime gs enc (encList encGateCode))
    (hX : ComputableInPolyTime X enc encBits)
    (hwf : ∀ a, ∀ g ∈ gs a, g.WellFormed (X a).length) :
    ∃ A e : ℕ, ComputableInOWithOutput (fun a => gapValue (S a) (gs a) (X a)) enc encNat
      (fun a => 2 ^ (A * ((gs a).length + 1) / Nat.sqrt (Nat.log 2 ((gs a).length + 2))) *
        ((enc a).length + 1) ^ e)
      (fun a => ((enc a).length + 1) ^ e) := by
  obtain ⟨A, c, hc⟩ := exists_expTimePolySpace_gapValue hS hgs hX hwf
  obtain ⟨e, he⟩ := hc.computableInO
  exact ⟨A, e, he⟩

/-- **Two projected gaps with polynomial-time postprocessing.** For polynomial-time computed lists
`S a` and `P a` of measured qubits and gate codes `gs a`, well formed on the polynomial-time
computed register `X a`, one machine computes `rule (gapValue (S a) …, gapValue (P a) …)`, for a
polynomial-time `rule`, in time `2 ^ (A (L + 1) / √⌊log₂ (L + 2)⌋)` times a polynomial in the
input length and in polynomial space, where `L` is the number of gates. With `P a = []`, whose
projected gap is `2 ^ h` (`Cslib.Quantum.onesGap_nil_eq_two_pow`), the rule sees a probability
and its denominator; with `P a` a postselected event, a conditional probability. -/
theorem exists_computableInO_rule {S P : α → List ℕ}
    (hS : ComputableInPolyTime S enc (encList encUnary))
    (hP : ComputableInPolyTime P enc (encList encUnary))
    (hgs : ComputableInPolyTime gs enc (encList encGateCode))
    (hX : ComputableInPolyTime X enc encBits) (hwf : ∀ a, ∀ g ∈ gs a, g.WellFormed (X a).length)
    {β : Type} {encβ : β ↪ List Bool} {rule : ℕ × ℕ → β}
    (hrule : ComputableInPolyTime rule (encProd encNat encNat) encβ) :
    ∃ A e : ℕ, ComputableInOWithOutput
      (fun a => rule (gapValue (S a) (gs a) (X a), gapValue (P a) (gs a) (X a))) enc encβ
      (fun a => 2 ^ (A * ((gs a).length + 1) / Nat.sqrt (Nat.log 2 ((gs a).length + 2))) *
        ((enc a).length + 1) ^ e)
      (fun a => ((enc a).length + 1) ^ e) := by
  obtain ⟨A, c, hc⟩ := exists_expTimePolySpace_gapValue hS hgs hX hwf
  obtain ⟨A', c', hc'⟩ := exists_expTimePolySpace_gapValue hP hgs hX hwf
  have hcc := ((hc.prod hc').mono (E' := fun a =>
    (A + A') * ((gs a).length + 1) / Nat.sqrt (Nat.log 2 ((gs a).length + 2))) fun a =>
      Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right (by rw [Nat.add_mul]))).comp_ofPolyTime
    hrule
  obtain ⟨e, he⟩ := hcc.computableInO
  exact ⟨A + A', e, he⟩

end Machine

/-- **Probabilities from the simulator**: for well-formed codes on `m` qubits and an input `x` of
length at most `m`, the probability that every qubit of `S` reads `1` is `gapValue S / 2 ^ h` on the
padded register. -/
theorem onesProb_eq_gapValue {m : ℕ} {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed m)
    (S : List ℕ) {x : List Bool} (hx : x.length ≤ m) :
    onesProb m gs S x =
      (gapValue S gs (x ++ List.replicate (m - x.length) false) : ℝ) / 2 ^ hadamardCount gs := by
  have hlen : (x ++ List.replicate (m - x.length) false).length = m := by simp; omega
  have hgs' : ∀ g ∈ gs, g.WellFormed (x ++ List.replicate (m - x.length) false).length := by
    rw [hlen]
    exact hgs
  rw [onesProb_eq_onesGap gs hgs, ofFn_inputState hx, gapValue_eq S hgs']
  congr 1
  have := Int.toNat_of_nonneg (onesGap_nonneg_and_le S gs hgs').1
  exact_mod_cast this.symm

/-! ### The class containments -/

variable {α : Type} {enc : α ↪ List Bool} {T : ℕ → ℕ}

private theorem computableInOWithOutput_of_mem_FTIME {β : Type} {encOut : β ↪ List Bool}
    {f : ℕ → β} {t : ℕ → ℕ} (hf : f ∈ FTIME encUnary encOut t) :
    ComputableInOWithOutput f encUnary encOut t t := by
  obtain ⟨c₁, c₂, _, hcomp⟩ := hf
  obtain ⟨c, hc⟩ := hcomp.exists_space_linear
  refine ⟨max (c₁ + c₂) (c * (c₁ + c₂) + c), hc.mono (fun n => ?_) (fun n => ?_), fun n => ?_⟩
  · simp only [encUnary_apply, List.length_replicate]
    have hle : c₁ + c₂ ≤ max (c₁ + c₂) (c * (c₁ + c₂) + c) := le_max_left _ _
    nlinarith
  · simp only [encUnary_apply, List.length_replicate]
    have hle : c * (c₁ + c₂) + c ≤ max (c₁ + c₂) (c * (c₁ + c₂) + c) := le_max_right _ _
    have hmul : c * (c₁ * t n + c₂) + c ≤ (c * (c₁ + c₂) + c) * (t n + 1) := by
      have : c * (c₁ * t n + c₂) ≤ c * ((c₁ + c₂) * (t n + 1)) :=
        Nat.mul_le_mul_left c (by nlinarith)
      nlinarith
    exact hmul.trans (Nat.mul_le_mul_right _ hle)
  · have hlen := hcomp.length_le n
    simp only [encUnary_apply, List.length_replicate] at hlen
    have hle : c₁ + c₂ ≤ max (c₁ + c₂) (c * (c₁ + c₂) + c) := le_max_left _ _
    nlinarith

private abbrev WfCircuit :=
  {p : List GateCode × List Bool // ∀ g ∈ p.1, g.WellFormed p.2.length}

private def encWfCircuit : WfCircuit ↪ List Bool :=
  (Function.Embedding.subtype _).trans (encProd (encList encGateCode) encBits)

/-- **Deciding by two projected gaps in time `2 ^ O(T / √log T)` and space `T ^ O(1)`.** For `T`
with `max n 2 ≤ T n`, a `T`-time uniform family and lists `S` and `P` of measured qubits, a
problem is decided by one deterministic machine within time `2 ^ (C T n / √⌊log₂ (T n)⌋)` and
workspace `T n ^ d` when a polynomial-time `rule` decides it from any two numerators `g` and `g'`
over a common power of two of the probabilities that the qubits of `S` and of `P` read `1`. -/
theorem exists_decidableInTimeAndSpace_of_onesProb (hTn : ∀ n, max n 2 ≤ T n)
    {F : CircuitFamily} (hF : F.IsTimeUniform T)
    (S P : List ℕ) {rule : ℕ × ℕ → Bool}
    (hrule : ComputableInPolyTime rule (encProd encNat encNat) encBool) {L : Set α}
    (hL : ∀ a (g g' r : ℕ), F.onesProb S (enc a) = g / 2 ^ r →
      F.onesProb P (enc a) = g' / 2 ^ r → (a ∈ L ↔ rule (g, g') = true)) :
    ∃ C d : ℕ, DecidableInTimeAndSpace L enc
      (fun a => 2 ^ (C * T (enc a).length / Nat.sqrt (Nat.log 2 (T (enc a).length))))
      (fun a => T (enc a).length ^ d) := by
  obtain ⟨c₁, c₂, hgates⟩ := hF.exists_gate_bound
  let gs : α → List GateCode := fun a => F.gates (enc a).length
  let X : α → List Bool := fun a =>
    enc a ++ List.replicate (F.width (enc a).length - (enc a).length) false
  have hwf (a : α) : ∀ g ∈ gs a, g.WellFormed (X a).length :=
    (by simp only [X, List.length_append, List.length_replicate,
      Nat.add_sub_of_le (F.le_width _)] : (X a).length = F.width (enc a).length) ▸ F.wellFormed _
  let prep : α → WfCircuit := fun a => ⟨(gs a, X a), hwf a⟩
  have hadd_le (a : α) : (enc a).length + T (enc a).length ≤ 2 * (T (enc a).length + 1) := by
    have := (le_max_left _ _).trans (hTn (enc a).length)
    omega
  have hlenO : ComputableInOWithOutput (fun a : α => (enc a).length) enc encUnary
      (fun a => (enc a).length) (fun a => (enc a).length) :=
    (ComputableInOWithOutput.lengthUnary.comp (ComputableInOWithOutput.of_eq
      (f := enc) (encMid := encBits) fun _ => rfl)).mono 2
        (fun _ => by omega) (fun _ => by omega)
  have hgsO : ComputableInOWithOutput gs enc (encList encGateCode)
      (fun a => T (enc a).length) (fun a => T (enc a).length) :=
    ((computableInOWithOutput_of_mem_FTIME hF.2).comp hlenO).mono 2 hadd_le hadd_le
  have hpadO := (ComputableInOWithOutput.of_linear (ComputableInDegree.bitsReplicate false)
    ).comp_linear (((computableInOWithOutput_of_mem_FTIME hF.1).comp hlenO).mono 2 hadd_le hadd_le)
  have hXO : ComputableInOWithOutput X enc encBits
      (fun a => T (enc a).length) (fun a => T (enc a).length) :=
    ((ComputableInOWithOutput.of_eq (f := enc) (encMid := encBits) fun _ => rfl).append hpadO
      fun _ => rfl).mono 2 hadd_le hadd_le
  have hprepO : ComputableInOWithOutput prep enc encWfCircuit
      (fun a => T (enc a).length) (fun a => T (enc a).length) :=
    ((hgsO.prod hXO).of_enc_eq (encC := encWfCircuit) (g := prep) fun _ => rfl).mono 2
      (fun _ => by omega) (fun _ => by omega)
  obtain ⟨A, e, hsim⟩ := exists_computableInO_rule (enc := encWfCircuit) (const S) (const P)
    ((ComputableInPolyTime.fst (encList encGateCode) encBits).comp
      (ComputableInPolyTime.of_eq fun _ => rfl))
    ((ComputableInPolyTime.snd (encList encGateCode) encBits).comp
      (ComputableInPolyTime.of_eq fun _ => rfl))
    (fun p => p.property) hrule
  obtain ⟨M, hM⟩ := hprepO.length_le
  obtain ⟨K, hK, -⟩ := hsim.comp hprepO
  have hcorrect (a : α) :
      a ∈ L ↔ rule (gapValue S (gs a) (X a), gapValue P (gs a) (X a)) = true :=
    hL a _ _ _ (onesProb_eq_gapValue (F.wellFormed _) S (F.le_width _))
      (onesProb_eq_gapValue (F.wellFormed _) P (F.le_width _))
  set e' := max e 1
  set B₀ := (M + 1) ^ e'
  set C₀ := 2 * A * (c₁ + c₂ + 2) + 2 * e'
  set D₀ := 2 * A * (c₁ + c₂ + 2) + 3 * A
  refine ⟨(K * (B₀ + 1) * 2 ^ D₀ + K + 1) * (C₀ + 1), K * (B₀ + 1) + K + 2 * e',
    decidableInTimeAndSpace_iff.mpr ⟨_, hK.mono (fun a => ?_) (fun a => ?_), hcorrect⟩⟩
  all_goals
    have hT2 : 2 ≤ T (enc a).length := (le_max_right _ _).trans (hTn _)
    have hT_le_pow : T (enc a).length ≤ (T (enc a).length + 1) ^ e' :=
      (Nat.le_succ _).trans (Nat.le_self_pow (by omega : e' ≠ 0) _)
    have hlen_le : (encWfCircuit (prep a)).length + 1 ≤ (M + 1) * (T (enc a).length + 1) := by
      have := hM a
      nlinarith
    have hpow_le : ((encWfCircuit (prep a)).length + 1) ^ e ≤ B₀ * (T (enc a).length + 1) ^ e' :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left e 1)).trans
        ((Nat.pow_le_pow_left hlen_le e').trans_eq (mul_pow _ _ _))
  · set Q := T (enc a).length / Nat.sqrt (Nat.log 2 (T (enc a).length))
    have hE := mul_succ_div_sqrt_log_two_le_of_le A c₁ c₂ hT2 (hgates (enc a).length)
    have hY := add_one_pow_le_two_pow_div_sqrt_log_two e' hT2 le_rfl
    have h1 : T (enc a).length ≤ 2 ^ D₀ * 2 ^ (C₀ * Q) :=
      ((hT_le_pow.trans hY).trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_right Q (by omega)))).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    have h2 : 2 ^ (A * ((gs a).length + 1) / Nat.sqrt (Nat.log 2 ((gs a).length + 2))) *
        ((encWfCircuit (prep a)).length + 1) ^ e ≤ B₀ * 2 ^ D₀ * 2 ^ (C₀ * Q) :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hE)
        (hpow_le.trans (Nat.mul_le_mul_left B₀ hY))).trans_eq (by
          rw [mul_left_comm, ← pow_add, mul_assoc B₀, ← pow_add]
          congr 2
          simp only [C₀]
          ring)
    have hZ : T (enc a).length +
        2 ^ (A * ((gs a).length + 1) / Nat.sqrt (Nat.log 2 ((gs a).length + 2))) *
          ((encWfCircuit (prep a)).length + 1) ^ e ≤ (B₀ + 1) * 2 ^ D₀ * 2 ^ (C₀ * Q) :=
      (Nat.add_le_add h1 h2).trans_eq (by ring)
    calc K * (T (enc a).length +
          2 ^ (A * ((gs a).length + 1) / Nat.sqrt (Nat.log 2 ((gs a).length + 2))) *
            ((encWfCircuit (prep a)).length + 1) ^ e + 1)
        ≤ K * ((B₀ + 1) * 2 ^ D₀ * 2 ^ (C₀ * T (enc a).length /
            Nat.sqrt (Nat.log 2 (T (enc a).length))) + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (hZ.trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le_mul_div_assoc _ _ _)))) _)
      _ = K * (B₀ + 1) * 2 ^ D₀ * 2 ^ (C₀ * T (enc a).length /
            Nat.sqrt (Nat.log 2 (T (enc a).length))) + K := by ring
      _ ≤ _ := Nat.mul_two_pow_div_sqrt_log_two_add_le
          (a := K * (B₀ + 1) * 2 ^ D₀) (b := K) (C := C₀) hT2
  · have hsum : T (enc a).length + ((encWfCircuit (prep a)).length + 1) ^ e ≤
        (B₀ + 1) * (T (enc a).length + 1) ^ e' :=
      (Nat.add_le_add_left hpow_le _).trans (by
        rw [Nat.add_mul, one_mul, Nat.add_comm]
        exact Nat.add_le_add_left hT_le_pow _)
    calc K * (T (enc a).length + ((encWfCircuit (prep a)).length + 1) ^ e + 1)
        ≤ K * ((B₀ + 1) * (T (enc a).length + 1) ^ e' + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hsum 1)
      _ = K * (B₀ + 1) * (T (enc a).length + 1) ^ e' + K := by ring
      _ ≤ T (enc a).length ^ (K * (B₀ + 1) + K + 2 * e') :=
        Nat.mul_add_one_pow_add_le_pow (a := K * (B₀ + 1)) (b := K) (d := e') hT2

/-- **The bounded-error rule**: when `g / g'` is at least `2 / 3` on members and at most `1 / 3`
otherwise, for `g' > 0`, membership is `g' < 2 g`. -/
private theorem iff_lt_two_mul {L : Set α} {a : α} {g g' : ℕ} (hg' : 0 < g')
    (h₁ : a ∈ L → (2 : ℝ) / 3 ≤ g / g') (h₂ : a ∉ L → (g : ℝ) / g' ≤ 1 / 3) :
    a ∈ L ↔ decide (g' < 2 * g) = true := by
  have hpos : (0 : ℝ) < g' := by exact_mod_cast hg'
  rw [decide_eq_true_iff]
  by_cases ha : a ∈ L
  · have := h₁ ha
    rw [le_div_iff₀ hpos] at this
    have : 2 * g' ≤ 3 * g := by exact_mod_cast (by linarith : (2 : ℝ) * g' ≤ 3 * g)
    exact ⟨fun _ => by omega, fun _ => ha⟩
  · have := h₂ ha
    rw [div_le_iff₀ hpos] at this
    have : 3 * g ≤ g' := by exact_mod_cast (by linarith : (3 : ℝ) * g ≤ g')
    exact ⟨fun h => absurd h ha, fun h => by omega⟩

/-- **Bounded-error quantum time `T` in time `2 ^ O(T / √log T)` and space `T ^ O(1)`.** For `T`
with `max n 2 ≤ T n`, every problem in `BQTIME[T]` is decided by one deterministic machine within
time `2 ^ (C T n / √⌊log₂ (T n)⌋)` and workspace `T n ^ d`: the machine computes the acceptance gap
`g` of the circuit and the projected gap `2 ^ h` of no condition by tensor contraction and accepts
when `2 ^ h < 2 g`. -/
theorem exists_decidableInTimeAndSpace_of_mem_BQTIME (hTn : ∀ n, max n 2 ≤ T n) {L : Set α}
    (hL : L ∈ BQTIME enc T) :
    ∃ C d : ℕ, DecidableInTimeAndSpace L enc
      (fun a => 2 ^ (C * T (enc a).length / Nat.sqrt (Nat.log 2 (T (enc a).length))))
      (fun a => T (enc a).length ^ d) := by
  obtain ⟨F, hunif, hF⟩ := hL
  refine exists_decidableInTimeAndSpace_of_onesProb hTn hunif [0] []
    (rule := fun p => decide (p.2 < 2 * p.1)) (by fun_prop) fun a g g' r h h' => ?_
  rw [CircuitFamily.onesProb, onesProb_nil] at h'
  have hg' : (g' : ℝ) = 2 ^ r := by
    rw [eq_div_iff (by positivity), one_mul] at h'
    exact h'.symm
  have hp : F.acceptProb (enc a) = g / g' := by rw [hg']; exact h
  exact iff_lt_two_mul (by exact_mod_cast hg' ▸ (by positivity : (0 : ℝ) < 2 ^ r))
    (fun ha => hp ▸ (hF a).1 ha) fun ha => hp ▸ (hF a).2 ha

/-- **`BQTIME[T] ⊆ ⋃ C, DTIME[2 ^ (C T / √⌊log₂ T⌋)]`** for `T` with `max n 2 ≤ T n`. -/
theorem BQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two (hTn : ∀ n, max n 2 ≤ T n) :
    BQTIME enc T ⊆ ⋃ C, DTIME enc fun n => 2 ^ (C * T n / Nat.sqrt (Nat.log 2 (T n))) :=
  fun _ hL =>
    let ⟨C, _, h⟩ := exists_decidableInTimeAndSpace_of_mem_BQTIME hTn hL
    Set.mem_iUnion.mpr ⟨C, mem_DTIME_of_decidableInTimeAndSpace h⟩

/-- **Nondeterministic quantum time `T` in time `2 ^ O(T / √log T)` and space `T ^ O(1)`.** For
`T` with `max n 2 ≤ T n`, every problem in `NQTIME[T]` is decided by one deterministic machine
within time `2 ^ (C T n / √⌊log₂ (T n)⌋)` and workspace `T n ^ d`: the machine computes the
acceptance gap of the circuit by tensor contraction and accepts when it is positive. -/
theorem exists_decidableInTimeAndSpace_of_mem_NQTIME (hTn : ∀ n, max n 2 ≤ T n) {L : Set α}
    (hL : L ∈ NQTIME enc T) :
    ∃ C d : ℕ, DecidableInTimeAndSpace L enc
      (fun a => 2 ^ (C * T (enc a).length / Nat.sqrt (Nat.log 2 (T (enc a).length))))
      (fun a => T (enc a).length ^ d) := by
  obtain ⟨F, hunif, hF⟩ := hL
  refine exists_decidableInTimeAndSpace_of_onesProb hTn hunif [0] []
    (rule := fun p => decide (0 < p.1)) (by fun_prop) fun a g g' r h _ => ?_
  rw [hF a, decide_eq_true_iff, CircuitFamily.acceptProb_eq_onesProb, h]
  constructor
  · intro hpos
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ r)).mp hpos
  · intro hg
    exact div_pos (by exact_mod_cast hg) (by positivity)

/-- **`NQTIME[T] ⊆ ⋃ C, DTIME[2 ^ (C T / √⌊log₂ T⌋)]`** for `T` with `max n 2 ≤ T n`. -/
theorem NQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two (hTn : ∀ n, max n 2 ≤ T n) :
    NQTIME enc T ⊆ ⋃ C, DTIME enc fun n => 2 ^ (C * T n / Nat.sqrt (Nat.log 2 (T n))) :=
  fun _ hL =>
    let ⟨C, _, h⟩ := exists_decidableInTimeAndSpace_of_mem_NQTIME hTn hL
    Set.mem_iUnion.mpr ⟨C, mem_DTIME_of_decidableInTimeAndSpace h⟩

/-- **Exact quantum time `T` in time `2 ^ O(T / √log T)`**: exact quantum time lies in
nondeterministic quantum time (`Cslib.Complexity.EQTIME_subset_NQTIME`). -/
theorem EQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two (hTn : ∀ n, max n 2 ≤ T n) :
    EQTIME enc T ⊆ ⋃ C, DTIME enc fun n => 2 ^ (C * T n / Nat.sqrt (Nat.log 2 (T n))) :=
  (EQTIME_subset_NQTIME T).trans (NQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two hTn)

/-- **Postselected bounded-error quantum time `T` in time `2 ^ O(T / √log T)` and space
`T ^ O(1)`.** For `T` with `max n 2 ≤ T n`, every problem in `PostBQTIME[T]` is decided by one
deterministic machine within time `2 ^ (C T n / √⌊log₂ (T n)⌋)` and workspace `T n ^ d`: the
machine computes the projected gaps `g` of qubits `0` and `1` and `g'` of qubit `1` by tensor
contraction and accepts when `g' < 2 g`, that is, when the postselected acceptance probability
exceeds `1 / 2`. -/
theorem exists_decidableInTimeAndSpace_of_mem_PostBQTIME (hTn : ∀ n, max n 2 ≤ T n) {L : Set α}
    (hL : L ∈ PostBQTIME enc T) :
    ∃ C d : ℕ, DecidableInTimeAndSpace L enc
      (fun a => 2 ^ (C * T (enc a).length / Nat.sqrt (Nat.log 2 (T (enc a).length))))
      (fun a => T (enc a).length ^ d) := by
  obtain ⟨F, hunif, hF⟩ := hL
  refine exists_decidableInTimeAndSpace_of_onesProb hTn hunif [0, 1] [1]
    (rule := fun p => decide (p.2 < 2 * p.1)) (by fun_prop) fun a g g' r h h' => ?_
  obtain ⟨hpost, h₁, h₂⟩ := hF a
  have hr : (0 : ℝ) < 2 ^ r := by positivity
  have hg' : 0 < g' := by
    rw [h'] at hpost
    exact_mod_cast (div_pos_iff_of_pos_right hr).mp hpost
  have hp : F.postselectedAcceptProb (enc a) = g / g' := by
    rw [CircuitFamily.postselectedAcceptProb, h, h', div_div_div_cancel_right₀ hr.ne']
  exact iff_lt_two_mul hg' (fun ha => hp ▸ h₁ ha) fun ha => hp ▸ h₂ ha

/-- **`PostBQTIME[T] ⊆ ⋃ C, DTIME[2 ^ (C T / √⌊log₂ T⌋)]`** for `T` with `max n 2 ≤ T n`. -/
theorem PostBQTIME_subset_iUnion_DTIME_two_pow_div_sqrt_log_two (hTn : ∀ n, max n 2 ≤ T n) :
    PostBQTIME enc T ⊆ ⋃ C, DTIME enc fun n => 2 ^ (C * T n / Nat.sqrt (Nat.log 2 (T n))) :=
  fun _ hL =>
    let ⟨C, _, h⟩ := exists_decidableInTimeAndSpace_of_mem_PostBQTIME hTn hL
    Set.mem_iUnion.mpr ⟨C, mem_DTIME_of_decidableInTimeAndSpace h⟩

end Cslib.Complexity.QuantumContraction
