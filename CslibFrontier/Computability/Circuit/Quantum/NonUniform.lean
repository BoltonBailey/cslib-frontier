/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.Oracle

import CslibFrontier.Computability.Circuit.Quantum.Reversible.Resources
import CslibFrontier.Computability.Circuit.Quantum.WidthCompaction
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Complexity.Classes.BQP.Time
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Non-uniform bounded-error quantum circuits (`BQPSIZE` and `BQP/poly`)

This module defines non-uniform bounded-error quantum circuit classes over the library's native
finite Hadamard–Toffoli gate set `Cslib.Quantum.GateCode` (`{H, NOT, CNOT, Toffoli}`) with
**unconstrained ancilla width** (`max n 1 ≤ w`):

* `Cslib.Complexity.BQPSIZE s`: bitstring languages `L` such that at each length `n`, some
  well-formed `GateCode` circuit of length `≤ s n` on arbitrary width `w ≥ max n 1` decides `L`
  with acceptance probability `≥ 2 / 3` on members and `≤ 1 / 3` on non-members.
* `Cslib.Complexity.BQPPoly`: polynomial-size non-uniform quantum circuits (`∃ s` polynomially
  bounded with `L ∈ BQPSIZE s`, equivalently `⋃ c, BQPSIZE (fun n => c * (n + 1) ^ c)`).
* `Cslib.Complexity.BQPPolyOn enc`: decision problems on an arbitrary encoded type agreeing with a
  language in `BQPPoly` along `enc`.

## Main results

* `Cslib.Complexity.SIZE_subset_BQPSIZE`: `SIZE s ⊆ BQPSIZE (fun n => 3 * s n + 3)` via exact
  reversible compilation (`Cslib.Quantum.Reversible.circuitCodes`).
* `Cslib.Complexity.PPoly_subset_BQPPoly`, `Cslib.Complexity.PPolyOn_subset_BQPPolyOn`,
  `Cslib.Complexity.BQP_subset_BQPPoly`: classical and uniform quantum inclusions.
* `Cslib.Complexity.BQPSIZE_compl`, `Cslib.Complexity.BQPPoly.compl`,
  `Cslib.Complexity.BQPPolyOn.compl`: complement closure.
* `Cslib.Complexity.exists_compact_gateCodes_of_mem_BQPSIZE`: width compaction to
  `w ≤ max n 1 + 3 * s n` via `Cslib.Quantum.compactGateCodes_exists`.
* `Cslib.Complexity.exists_amplified_gateCodes_of_mem_BQPSIZE`: exponential error amplification to
  two-sided error `≤ (2 ^ k)⁻¹` via majority-vote repetition.
* `Cslib.Complexity.PWithOracle_subset_BQPPoly`,
  `Cslib.Complexity.PWithOracle_subset_BQPPolyOn_of_mem_BQPPolyOn`: **Turing closure of
  `BQP/poly`**: if `A ∈ BQP/poly`, then `P^A ⊆ BQP/poly`.

## References

* [S. Aaronson, *Oracles Are Subtle But Not Malicious*][Aaronson2006Oracles]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Chapter 10][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Finset Quantum Quantum.GateCode Turing.MultiTapeTM

/-! ### 1. `BQPSIZE`, `BQPPoly`, and `BQPPolyOn` -/

/-- **Non-uniform bounded-error quantum circuit size `BQPSIZE(s)`** over native `GateCode`
(`{H, NOT, CNOT, Toffoli}`) with unconstrained ancilla width `w ≥ max n 1`: at each input length
`n`, some well-formed circuit of at most `s n` gates accepts every `n`-bit member of `L` with
probability at least `2 / 3` and every `n`-bit non-member with probability at most `1 / 3`. -/
@[expose] def BQPSIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ n, ∃ (w : ℕ) (gs : List GateCode),
    max n 1 ≤ w ∧ gs.length ≤ s n ∧ (∀ g ∈ gs, g.WellFormed w) ∧
    ∀ x : List Bool, x.length = n →
      (x ∈ L → 2 / 3 ≤ Quantum.acceptProb w gs x) ∧
      (x ∉ L → Quantum.acceptProb w gs x ≤ 1 / 3)}

/-- `BQPSIZE` is monotone in the gate-count bound. -/
theorem BQPSIZE_mono : Monotone BQPSIZE := fun _ _ h _ hL n =>
  let ⟨w, gs, hw, hlen, hwf, hdec⟩ := hL n
  ⟨w, gs, hw, hlen.trans (h n), hwf, hdec⟩

/-- **Non-uniform polynomial-size quantum circuits (`BQP/poly`)**: bitstring languages belonging to
`BQPSIZE s` for some polynomially bounded function `s`. -/
@[expose] def BQPPoly : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ L ∈ BQPSIZE s}

/-- `BQP/poly` is the union of `BQPSIZE (fun n => c * (n + 1) ^ c)`. -/
theorem mem_BQPPoly_iff_exists_mem_BQPSIZE {L : Language Bool} :
    L ∈ BQPPoly ↔ ∃ c, L ∈ BQPSIZE fun n => c * (n + 1) ^ c :=
  ⟨fun ⟨_, hs, hL⟩ =>
    let ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hs
    ⟨max c d, BQPSIZE_mono (fun n => (hcd n).trans <|
      Nat.mul_le_mul (le_max_left c d) (Nat.pow_le_pow_right n.succ_pos (le_max_right c d))) hL⟩,
   fun ⟨c, hL⟩ => ⟨fun n => c * (n + 1) ^ c, by fun_prop, hL⟩⟩

/-- **Encoded problems with polynomial-size quantum circuits**: `A ∈ BQPPolyOn enc` when some
language `L ∈ BQPPoly` agrees with `A` along `enc`. -/
@[expose] def BQPPolyOn {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ L ∈ BQPPoly, ∀ a, a ∈ A ↔ enc a ∈ L}

/-- Over bitstrings (`encBits`), membership in `BQPPolyOn encBits` is membership in `BQPPoly`. -/
@[simp] theorem mem_BQPPolyOn_encBits_iff {A : Language Bool} :
    (A : Set (List Bool)) ∈ BQPPolyOn encBits ↔ A ∈ BQPPoly :=
  ⟨fun ⟨L, hL, h⟩ => (Language.ext fun w => h w : A = L) ▸ hL,
    fun hA => ⟨A, hA, fun _ => Iff.rfl⟩⟩

/-- Complementing a `BQPSIZE s` circuit costs one NOT gate on qubit `0`. -/
theorem BQPSIZE_compl {s : ℕ → ℕ} {L : Language Bool} (hL : L ∈ BQPSIZE s) :
    Lᶜ ∈ BQPSIZE fun n => s n + 1 := fun n =>
  let ⟨w, gs, hw, hlen, hwf, hdec⟩ := hL n
  have hw0 : 0 < w := by omega
  ⟨w, gs ++ [⟨false, 0, []⟩], hw, by simpa using Nat.add_le_add_right hlen 1,
    List.forall_mem_append.mpr ⟨hwf, by simp [WellFormed, hw0]⟩, fun x hx => by
      rw [acceptProb_append_not hw0 gs x]
      exact ⟨fun h => by linarith [(hdec x hx).2 h],
        fun h => by linarith [(hdec x hx).1 (Set.notMem_compl_iff.mp h)]⟩⟩

/-- `BQPPoly` is closed under complement. -/
theorem BQPPoly.compl {L : Language Bool} (hL : L ∈ BQPPoly) : Lᶜ ∈ BQPPoly := by
  obtain ⟨s, hs, hLs⟩ := hL
  exact ⟨fun n => s n + 1, hs.add (.const 1), BQPSIZE_compl hLs⟩

/-- `BQPPolyOn` is closed under complement. -/
theorem BQPPolyOn.compl {α : Type*} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ BQPPolyOn enc) : Aᶜ ∈ BQPPolyOn enc := by
  obtain ⟨L, hL, h⟩ := hA
  exact ⟨Lᶜ, BQPPoly.compl hL, fun a => not_congr (h a)⟩

@[simp] theorem compl_mem_BQPPolyOn_iff {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    Aᶜ ∈ BQPPolyOn enc ↔ A ∈ BQPPolyOn enc :=
  ⟨fun h => by simpa using BQPPolyOn.compl h, BQPPolyOn.compl⟩

/-- **Classical circuits embed into quantum circuits**: `SIZE s ⊆ BQPSIZE (fun n => 3 * s n + 3)`
via exact reversible compilation (`Cslib.Quantum.Reversible.circuitCodes`). -/
theorem SIZE_subset_BQPSIZE (s : ℕ → ℕ) : SIZE s ⊆ BQPSIZE fun n => 3 * s n + 3 := by
  intro L hL n
  obtain ⟨C, hCcomp, hCsize⟩ := exists_computes_size_eq_complexity
    (I := Boolean.interpretation) (f := single (L.slice n))
  refine ⟨n + C.code.1.length + 1, Reversible.circuitCodes n C.code, by omega,
    (Reversible.length_circuitCodes_le n C.code).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (C.length_code_fst ▸ hCsize ▸ hL n)) 3),
    fun g hg => (Reversible.isClassical_circuitCodes n C.code g hg).2, fun x hx => ?_⟩
  have hof : List.ofFn (inputState n x) = x := by simp [ofFn_inputState (m := n) hx.le, hx]
  have hval : evalOutput x C.code.1 (C.code.2.getD 0 0) = true ↔ x ∈ L := by
    have hev : evalOutput x C.code.1 (C.code.2.getD 0 0) =
        C.eval Boolean.interpretation (inputState n x) 0 := by
      rw [C.eval_eq_evalOutput, hof]
      rfl
    rw [hev, hCcomp]
    simp [single, Language.slice_eq_true_iff, hof]
  rw [Reversible.acceptProb_circuitCodes C.code hx]
  split_ifs with hb
  · exact ⟨fun _ => by norm_num, fun h => absurd (hval.mp hb) h⟩
  · exact ⟨fun h => absurd (hval.mpr h) hb, fun _ => by norm_num⟩

/-- **`P/poly ⊆ BQP/poly`**. -/
theorem PPoly_subset_BQPPoly : PPoly ⊆ BQPPoly := by
  intro L hL
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hL
  exact ⟨fun n => 3 * (c * (n + 1) ^ c) + 3, by fun_prop, SIZE_subset_BQPSIZE _ hc⟩

/-- **`PPolyOn enc ⊆ BQPPolyOn enc`** for every encoding `enc`. -/
theorem PPolyOn_subset_BQPPolyOn {α : Type*} (enc : α ↪ List Bool) :
    PPolyOn enc ⊆ BQPPolyOn enc := fun _ ⟨L, hL, h⟩ => ⟨L, PPoly_subset_BQPPoly hL, h⟩

/-- **`BQP encBits ⊆ BQPPoly`**: uniform polynomial-time quantum circuits are non-uniform. -/
theorem BQP_subset_BQPPoly : BQP encBits ⊆ BQPPoly := by
  rintro L ⟨F, hF⟩
  obtain ⟨d, c₁, c₂, hbound⟩ := F.exists_polynomial_gate_bound
  exact ⟨fun n => c₁ * n ^ d + c₂, by fun_prop, fun n =>
    ⟨F.width n, F.gates n, max_le (F.le_width n) (F.width_pos n), hbound n, F.wellFormed n,
      fun x hx => hx ▸ hF x⟩⟩

/-! ### 2. Width compaction -/

/-- **Active-qubit width compaction for `BQPSIZE`**: every circuit of size `≤ s n` on unconstrained
width compresses to width `w ≤ max n 1 + 3 * s n` with the same gate count and acceptance
probabilities. -/
theorem exists_compact_gateCodes_of_mem_BQPSIZE {s : ℕ → ℕ} {L : Language Bool}
    (hL : L ∈ BQPSIZE s) (n : ℕ) :
    ∃ (w : ℕ) (gs : List GateCode),
      max n 1 ≤ w ∧ w ≤ max n 1 + 3 * s n ∧ gs.length ≤ s n ∧
      (∀ g ∈ gs, g.WellFormed w) ∧
      ∀ x : List Bool, x.length = n →
        (x ∈ L → 2 / 3 ≤ Quantum.acceptProb w gs x) ∧
        (x ∉ L → Quantum.acceptProb w gs x ≤ 1 / 3) := by
  obtain ⟨w, gs, hw, hlen, hwf, hdec⟩ := hL n
  obtain ⟨w', gs', hw'1, hw'2, hglen, hwf', hprob⟩ :=
    Quantum.compactGateCodes_exists (le_trans (le_max_right n 1) hw) hwf
  exact ⟨w', gs', hw'1, hw'2.trans (by omega), hglen.symm ▸ hlen, hwf',
    fun x hx => hprob x hx.le ▸ hdec x hx⟩

/-- **Exponential error amplification for `BQPSIZE`**: for any error parameter `k : ℕ`, a
`BQPSIZE s` language admits at length `n` a well-formed circuit of size at most
`12 * k * n + 12 * k * s n + 36 * k * (6 * k + 1) + 4` achieving two-sided error at most
`(2 ^ k : ℝ)⁻¹`. -/
theorem exists_amplified_gateCodes_of_mem_BQPSIZE {s : ℕ → ℕ} {L : Language Bool}
    (hL : L ∈ BQPSIZE s) (n k : ℕ) :
    ∃ (w : ℕ) (gs : List GateCode),
      max n 1 ≤ w ∧
      gs.length ≤ 12 * k * n + 12 * k * s n + 36 * k * (6 * k + 1) + 4 ∧
      (∀ g ∈ gs, g.WellFormed w) ∧
      ∀ x : List Bool, x.length = n →
        (x ∈ L → 1 - ((2 : ℝ) ^ k)⁻¹ ≤ Quantum.acceptProb w gs x) ∧
        (x ∉ L → Quantum.acceptProb w gs x ≤ ((2 : ℝ) ^ k)⁻¹) := by
  obtain ⟨w0, gs0, hw0, hlen0, hwf0, hdec0⟩ := hL n
  obtain ⟨hn_le, hw0_pos⟩ := max_le_iff.mp hw0
  refine ⟨Amplify.width w0 (2 * (6 * k)) (6 * k), Amplify.codes n w0 (2 * (6 * k)) (6 * k) gs0,
    (hw0.trans Amplify.le_base).trans Amplify.base_lt_width.le,
    le_of_eq_of_le (Amplify.length_codes ..) (by nlinarith),
    Amplify.wellFormed_codes hw0_pos hn_le hwf0, fun x hx =>
      ⟨fun hxL => by
          linarith [one_sub_le_acceptProb_amplify_codes (r := 6 * k) hw0_pos hn_le hwf0 hx
            ((hdec0 x hx).1 hxL), eight_ninths_pow_le k],
       fun hxL => (acceptProb_amplify_codes_le (r := 6 * k) hw0_pos hn_le hwf0 hx
          ((hdec0 x hx).2 hxL)).trans (eight_ninths_pow_le k)⟩⟩

/-! ### 3. Turing closure `P^{BQP/poly} ⊆ BQP/poly` -/

/-- Fixed-length `10*`-delimited padded language of `A`: bitstrings whose canonical query
decoding `Cslib.Quantum.decodeQueryWord` yields `some w` with `w ∈ A`. -/
private def paddedLang (A : Language Bool) : Language Bool :=
  {u | ∃ w ∈ A, decodeQueryWord u = some w}

private theorem mem_paddedLang_of_decode {A : Language Bool} {u w : List Bool}
    (h : decodeQueryWord u = some w) : u ∈ paddedLang A ↔ w ∈ A :=
  ⟨fun ⟨_, hw, h'⟩ => Option.some.inj (h.symm.trans h') ▸ hw, fun hw => ⟨w, hw, h⟩⟩

private theorem eval_ofCodes_append_classical {N : ℕ} {gs₁ gs₂ : List GateCode}
    (hcl : IsClassical N gs₁) (X : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N (gs₁ ++ gs₂)) (ket X) =
      Circuit.eval (Circuit.ofCodes N gs₂) (ket (classicalRun gs₁ X)) := by
  rw [Circuit.ofCodes_append, Quantum.Circuit.eval_append, Circuit.eval_ofCodes_ket hcl]

private theorem exists_polyBound_circuitFamily {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} (f : α × List Bool → List Bool)
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hf : ComputableInPolyTime f (encProd enc encBits) encBits) :
    ∃ (C : (a : α) → Circuits.Circuit signature (n a) (m a)) (c d : ℕ),
      (∀ a x j, (C a).eval interpretation x j = (f (a, List.ofFn x)).getD j.val false) ∧
      ∀ a, (C a).code.1.length ≤ c * ((enc a).length + 1) ^ d := by
  obtain ⟨C, _, hC_sem⟩ := CircuitValue.exists_uniformCircuitFamily hn hm hf
  obtain ⟨c, d, hbd⟩ := (show ComputableInPolyTime (fun a => (C a).code.1.length) enc encUnary
    by fun_prop).polyBounded_length.exists_le
  exact ⟨C, c, d, hC_sem, fun a => by simpa [encUnary_apply] using hbd a⟩

private theorem comp_blockEmb_eq_inputState {N o W : ℕ} (ho : o + W ≤ N)
    {X : Fin N → Bool} {w : List Bool} (hw : w.length ≤ W)
    (hblk : ∀ r < W, readBit X (o + r) = w.getD r false) :
    X ∘ blockEmb o ho = inputState W w := by
  refine funext_readBit fun r => ?_
  by_cases hr : r < W
  · rw [readBit_of_lt _ hr, Function.comp_apply, ← readBit_fin X (blockEmb o ho ⟨r, hr⟩),
      blockEmb_apply_val, Nat.add_comm, hblk r hr, readBit_inputState hw]
  · rw [readBit_of_le _ (not_lt.mp hr), readBit_of_le _ (not_lt.mp hr)]

private abbrev DisjBlock (base W : ℕ) (gs : List GateCode) : Prop :=
  ∀ g ∈ gs, ∀ q ∈ GateCode.qubits g, q < base ∨ base + W ≤ q

/-! #### Shifted reversible circuit evaluation on wires `0 .. M - 1` -/

/-- Shifted multi-output reversible compilation of a De Morgan circuit reading inputs `0 .. M - 1`,
using workspace `ws .. ws + M + code.1.length`, and XORing `outW` outputs into
`out0 .. out0 + outW - 1`. -/
private def evalRevCodes (M out0 outW ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let z := M + code.1.length
  ((List.range M).map fun i => ⟨false, ws + i, [i]⟩) ++
    (Reversible.codes M z code.1).map (shift ws) ++
    ((List.range outW).map fun j =>
      ⟨false, out0 + j, [ws + Reversible.outQubit z (code.2.getD j 0)]⟩)

private theorem isClassical_cnotCopy_add {N k d : ℕ} {src : ℕ → ℕ} (hd : d + k ≤ N)
    (hsrc : ∀ i < k, src i < N) (hne : ∀ i < k, d + i ≠ src i) :
    IsClassical N ((List.range k).map fun i => ⟨false, d + i, [src i]⟩) :=
  isClassical_cnotCopy (fun i => d + i) src (fun _ hi => by omega) hsrc hne

private theorem readBit_classicalRun_cnotCopy_zero {N k d : ℕ} {src : ℕ → ℕ} (hd : d + k ≤ N)
    (hdisj : ∀ i < k, ∀ j < k, d + i ≠ src j) (X : Fin N → Bool)
    (hzero : ∀ i < k, readBit X (d + i) = false) :
    let Y := classicalRun ((List.range k).map fun i => ⟨false, d + i, [src i]⟩) X
    (∀ i < k, readBit Y (d + i) = readBit X (src i)) ∧
    (∀ p, (p < d ∨ d + k ≤ p) → readBit Y p = readBit X p) := by
  have h := readBit_classicalRun_cnotCopy (m := N) (k := k) (fun i => d + i) src
    (fun _ hi => by omega) (fun _ _ _ _ h => by omega) hdisj X
  exact ⟨fun i hi => by rw [h.1 i hi, hzero i hi, Bool.false_xor],
    fun p hp => h.2 p fun _ hi => by omega⟩

private theorem length_evalRevCodes_le (M out0 outW ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ) :
    (evalRevCodes M out0 outW ws code).length ≤ M + 3 * code.1.length + outW := by
  have := Reversible.length_codes_le M (M + code.1.length) code.1
  simp only [evalRevCodes, List.length_append, List.length_map, List.length_range]
  omega

private theorem outQubit_le (z q : ℕ) : Reversible.outQubit z q ≤ z := Nat.min_le_left z q

local grind_pattern outQubit_le => Reversible.outQubit z q

private theorem isClassical_evalRevCodes {N M : ℕ} (out0 outW ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ)
    (hM_ws : M ≤ ws) (hws : ws + M + code.1.length < N) (hout_lt : out0 + outW ≤ N)
    (hout_disj : out0 + outW ≤ ws ∨ ws + M + code.1.length < out0) :
    IsClassical N (evalRevCodes M out0 outW ws code) :=
  IsClassical.append.mpr ⟨IsClassical.append.mpr
    ⟨isClassical_cnotCopy_add (by omega) (fun _ hi => by omega) (fun _ hi => by omega),
     isClassical_map_shift (by omega)
       (Reversible.isClassical_codes (W := M + code.1.length + 1) le_rfl (by omega))⟩,
    isClassical_cnotCopy_add hout_lt (fun _ _ => by grind) (fun _ _ => by grind)⟩

private theorem qubits_disj_evalRevCodes {M out0 outW ws base W : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (hM : M ≤ base) (hws : base + W ≤ ws) (hout : base + W ≤ out0) :
    DisjBlock base W (evalRevCodes M out0 outW ws code) := by
  intro g hg q hq
  simp only [evalRevCodes, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with (⟨_, hi, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
  case inl.inr =>
    simp only [qubits_shift, List.mem_map] at hq
    grind
  all_goals
    simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
    omega

private theorem readBit_classicalRun_evalRevCodes {N M outW : ℕ}
    (C : Circuits.Circuit signature M outW) (out0 ws : ℕ)
    (hM_ws : M ≤ ws) (hws : ws + M + C.code.1.length < N) (hout_lt : out0 + outW ≤ N)
    (hout_disj : out0 + outW ≤ ws ∨ ws + M + C.code.1.length < out0)
    (X : Fin N → Bool)
    (hXws : ∀ k ≤ M + C.code.1.length, readBit X (ws + k) = false)
    (hXout : ∀ j < outW, readBit X (out0 + j) = false) :
    let Y := classicalRun (evalRevCodes M out0 outW ws C.code) X
    (∀ j : Fin outW, readBit Y (out0 + j.val) =
      C.eval interpretation (fun i : Fin M => readBit X i.val) j) ∧
    (∀ p, (p < out0 ∨ out0 + outW ≤ p) → (p < ws ∨ ws + M + C.code.1.length < p) →
      readBit Y p = readBit X p) := by
  set z := M + C.code.1.length
  have hcopyIn := readBit_classicalRun_cnotCopy_zero (d := ws) (k := M) (src := fun i => i)
    (by omega) (fun _ _ _ hi => by omega) X (fun i hi => hXws i (by omega))
  let w : List Bool := List.ofFn fun i : Fin M => readBit X i.val
  set X1 := classicalRun ((List.range M).map fun i => ⟨false, ws + i, [i]⟩) X
  obtain ⟨hX2_out, hX2_fin⟩ :=
    Reversible.readBit_shiftedCodes_outQubit (W := N) (xB := ws) (w := w) (Y₀ := X1) C
      (by omega) List.length_ofFn fun p hp1 hp2 => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp1
        rw [Nat.add_sub_cancel_left]
        by_cases hk : k < M
        · simp [hcopyIn.1 k hk, w, List.getD_eq_getElem?_getD, hk]
        · simp [hcopyIn.2 (ws + k) (Or.inr (by omega)), hXws k (by omega), w,
            List.getD_eq_getElem?_getD, hk]
  have hX2_ext (p : ℕ) (hp : p < ws ∨ ws + M + C.code.1.length < p) :
      readBit (classicalRun ((Reversible.codes M z C.code.1).map (shift ws)) X1) p = readBit X p :=
    (hX2_out p (by omega)).trans (hcopyIn.2 p (by omega))
  have hcopyOut := readBit_classicalRun_cnotCopy_zero (d := out0) (k := outW)
    (src := fun j => ws + Reversible.outQubit z (C.code.2.getD j 0)) hout_lt
    (fun _ hi j _ => by grind) _ (fun j hj => (hX2_ext _ (by omega)).trans (hXout j hj))
  simp only [evalRevCodes, classicalRun_append]
  exact ⟨fun j => by simpa [w] using (hcopyOut.1 j.val j.isLt).trans (hX2_fin j),
    fun p hp_out hp_ws => (hcopyOut.2 p hp_out).trans (hX2_ext p hp_ws)⟩

private theorem eval_evalRevCodes_swap {N M ws outW : ℕ}
    (C : Circuits.Circuit signature M 1)
    (hM_ws : M ≤ ws) (hws_out : ws + M + C.code.1.length < outW) (hout_N : outW < N)
    (X : Fin N → Bool) (hXws : ∀ p, ws ≤ p → p < N → readBit X p = false) :
    measureProb (Circuit.eval (Circuit.ofCodes N
        (evalRevCodes M outW 1 ws C.code ++ swapCodes outW)) (ket X)) (accepting N) =
      if C.eval interpretation (fun i : Fin M => readBit X i.val) 0 then 1 else 0 := by
  rw [Circuit.eval_ofCodes_ket (IsClassical.append.mpr
      ⟨isClassical_evalRevCodes outW 1 ws C.code hM_ws (by omega) (by omega) (Or.inr hws_out),
        isClassical_swapCodes (by omega) hout_N⟩),
    measureProb_ket, classicalRun_append]
  refine if_congr ?_ rfl rfl
  rw [mem_accepting_classicalRun_swapCodes (by omega) hout_N]
  exact iff_of_eq (congrArg (· = true) (by
    simpa using (readBit_classicalRun_evalRevCodes C outW ws hM_ws (by omega) (by omega)
      (Or.inr hws_out) X (fun _ _ => hXws _ (by omega) (by omega))
      (fun _ _ => hXws _ (by omega) (by omega))).1 0))

/-! #### Parallel-block prefix-padded closure (`paddedLang_mem_BQPPoly`) -/

/-- For `u` of length `n`, outputs `2 * n` bits: `n` one-hot length indicators for
`decodeQueryWord (u.take n)` followed by the `n` unframed word bits padded with `false`. -/
private def padDecodeFn : ℕ × List Bool → List Bool := fun ⟨n, u⟩ =>
  (List.range n).map (fun ℓ =>
      (decodeQueryWord (u.take n)).elim false fun w => decide (w.length = ℓ)) ++
    (List.range n).map fun r =>
      (decodeQueryWord (u.take n)).elim false fun w => w.getD r false

/-- **Fixed-length prefix-padded closure of `BQP/poly`**: if `A ∈ BQP/poly`, then
`paddedLang A ∈ BQP/poly`. -/
private theorem paddedLang_mem_BQPPoly {A : Language Bool} (hA : A ∈ BQPPoly) :
    paddedLang A ∈ BQPPoly := by
  obtain ⟨c, hc⟩ := mem_BQPPoly_iff_exists_mem_BQPSIZE.mp hA
  let s : ℕ → ℕ := fun n => c * (n + 1) ^ c
  have hs_mono : Monotone s := fun _ _ hab =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hab) c)
  obtain ⟨decC, cf, df, hdecC_sem, hdec_bd⟩ := exists_polyBound_circuitFamily
    (enc := encUnary) (n := fun n => n) (m := fun n => 2 * n)
    padDecodeFn (by fun_prop) (by fun_prop) (by
      have _ := @computableInPolyTime_decodeQueryWord
      polytime [padDecodeFn])
  refine ⟨fun n => 4 * n + 3 * (cf * (n + 1) ^ df) + n * n + n * s n + 3, by fun_prop, fun n => ?_⟩
  choose wB gB hcirc using exists_compact_gateCodes_of_mem_BQPSIZE hc
  set W : ℕ := 2 * n + 3 * s n + (decC n).code.1.length + 3
  set blk0 : ℕ := 2 * n + 2 + W
  set N : ℕ := blk0 + n * W
  have hN_base : 2 * n + 2 + Amplify.base W n ≤ N := Amplify.base_eq W n ▸ by omega
  have hwB_le (ℓ : Fin n) : wB ℓ.val ≤ W := by grind [(hcirc ℓ.val).2.1, hs_mono ℓ.isLt.le]
  have hgB_wf (ℓ : Fin n) : ∀ g ∈ gB ℓ.val, g.WellFormed W := fun g hg =>
    ((hcirc ℓ.val).2.2.2.1 g hg).mono (hwB_le ℓ)
  let decCodes := evalRevCodes n (n + 2) (2 * n) (3 * n + 2) (decC n).code
  let copyCodes := (Amplify.copyCodes n W n).map (shift (2 * n + 2))
  have hdec_cl : IsClassical N decCodes := isClassical_evalRevCodes (n + 2) (2 * n) (3 * n + 2)
    (decC n).code (by omega) (by omega) (by omega) (Or.inl (by omega))
  have hcopy_cl0 := Amplify.isClassical_copyCodes (n := n) (w := W) (k := n) (by omega) le_rfl
  have hcopy_cl : IsClassical N copyCodes := isClassical_map_shift hN_base hcopy_cl0
  refine ⟨N, decCodes ++ copyCodes ++
      parallelSelectCodes n W blk0 (n + 1) (fun ℓ => n + 2 + ℓ) fun ℓ => gB ℓ.val,
    by omega, ?_,
    List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨fun g hg => (hdec_cl g hg).2,
      fun g hg => (hcopy_cl g hg).2⟩, wellFormed_parallelSelectCodes (by omega) (by omega)
      (by omega) le_rfl (fun _ _ => by omega) (fun _ _ => by omega) hgB_wf⟩, fun u hu => ?_⟩
  · have := length_evalRevCodes_le n (n + 2) (2 * n) (3 * n + 2) (decC n).code
    have : (decC n).code.1.length ≤ cf * (n + 1) ^ df := by simpa [encUnary_apply] using hdec_bd n
    have : ∑ ℓ : Fin n, (gB ℓ.val).length ≤ n * s n :=
      (Finset.sum_le_sum fun ℓ _ =>
        (hcirc ℓ.val).2.2.1.trans (hs_mono ℓ.isLt.le)).trans_eq (by simp)
    simp only [decCodes, copyCodes, List.length_append, List.length_map,
      Amplify.length_copyCodes, length_parallelSelectCodes]
    omega
  set X0 := classicalRun decCodes (inputState N u)
  have hrev := readBit_classicalRun_evalRevCodes (decC n) (n + 2) (3 * n + 2) (by omega) (by omega)
    (by omega) (Or.inl (by omega)) (inputState N u) (fun _ _ => readBit_inputState_of_le (by omega))
    (fun _ _ => readBit_inputState_of_le (by omega))
  have hX0_dec (j : Fin (2 * n)) :
      readBit X0 (n + 2 + j.val) = (padDecodeFn (n, u)).getD j.val false := by
    simpa [X0, decCodes, show (fun i : Fin n => readBit (inputState N u) i.val) = inputState n u
      from funext fun i => readBit_inputState (by omega) i.val, hu,
      ofFn_inputState (m := n) hu.le] using (hrev.1 j).trans (hdecC_sem n _ j)
  have hX0_off {p : ℕ} (hp : p = n + 1 ∨ blk0 ≤ p) : readBit X0 p = false :=
    (hrev.2 p (by omega) (by omega)).trans (readBit_inputState_of_le (by omega))
  set X1 := classicalRun copyCodes X0
  have hX1_pre {p : ℕ} (hp : p < 2 * n + 2) : readBit X1 p = readBit X0 p :=
    (congrArg (readBit · p) (classicalRun_map_shift hN_base hcopy_cl0 X0)).trans <|
      readBit_glue_of_forall_ne (blockEmb (2 * n + 2) hN_base) _ X0 fun i => by
        rw [blockEmb_apply_val]
        omega
  have hX1_flag {ℓ : ℕ} (hℓ : ℓ < n) :
      readBit X1 (n + 2 + ℓ) = (decodeQueryWord u).elim false fun w => decide (w.length = ℓ) := by
    simpa [padDecodeFn, List.take_of_length_le hu.le, List.getD_eq_getElem?_getD,
      List.getElem?_append, hℓ] using
      (hX1_pre (p := n + 2 + ℓ) (by omega)).trans (hX0_dec ⟨ℓ, by omega⟩)
  rw [Quantum.acceptProb, Circuit.run, List.append_assoc, eval_ofCodes_append_classical hdec_cl,
    eval_ofCodes_append_classical hcopy_cl]
  have hsel_eval (sel : Option (Fin n))
      (hs : ∀ ℓ < n, readBit X1 (n + 2 + ℓ) = decide (sel.map Fin.val = some ℓ)) :=
    measureProb_parallelSelectCodes (W := W) (blk0 := blk0) (outW := n + 1) (by omega) (by omega)
      (by omega) le_rfl (flag := fun ℓ => n + 2 + ℓ) (fun _ _ => by omega) (fun _ _ => by omega)
      hgB_wf X1 (by rw [hX1_pre (by omega), hX0_off (Or.inl rfl)]) sel hs
  cases hdec : decodeQueryWord u with
  | none =>
    exact ⟨fun ⟨_, _, hd⟩ => by simp [hdec] at hd,
      fun _ => (hsel_eval none fun _ hℓ => by simp [hX1_flag hℓ, hdec]).trans_le (by norm_num)⟩
  | some w =>
    set ℓ₀ : Fin n := ⟨w.length, hu ▸ length_lt_of_decodeQueryWord_eq_some hdec⟩
    have hblk : 2 * n + 2 + (ℓ₀.val + 1) * W = blk0 + ℓ₀.val * W :=
      Nat.add_mul ℓ₀.val 1 W ▸ by omega
    have hX1_blk (h : blk0 + ℓ₀.val * W + W ≤ N) :
        X1 ∘ blockEmb (blk0 + ℓ₀.val * W) h = inputState W w :=
      (congrArg (X1 ∘ ·)
        (funext fun i => Fin.ext (by simp only [blockEmb_apply_val, hblk]))).trans <|
        Amplify.classicalRun_copyCodes_comp_blockEmb (o := 2 * n + 2) (j := ℓ₀) (by omega)
          le_rfl hN_base ℓ₀.isLt.le (hblk ▸ h) (fun i hi => by
            rw [show 2 * n + 2 + i = n + 2 + (n + i) by omega, hX0_dec ⟨n + i, by omega⟩]
            simp [padDecodeFn, List.take_of_length_le hu.le, hdec, List.getD_eq_getElem?_getD, hi])
          fun _ _ => hX0_off (Or.inr (by omega))
    rw [hsel_eval (some ℓ₀) fun _ hℓ => by simp [hX1_flag hℓ, hdec, ℓ₀], Option.elim_some,
      hX1_blk, ← Quantum.acceptProb, acceptProb_of_width_le
        (lt_of_lt_of_le (by omega) (hcirc w.length).1) (hwB_le ℓ₀) (hcirc w.length).2.2.2.1,
      mem_paddedLang_of_decode hdec]
    exact (hcirc w.length).2.2.2.2 w rfl

/-! #### Sequential adaptive oracle-circuit compiler -/

/-- Single-step Bernoulli error accumulation for a query step with target reply bit `b`. -/
private theorem abs_bernoulli_sub_le {p At Af ε : ℝ} {m : ℕ} (b c : Bool)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hAt0 : 0 ≤ At) (hAt1 : At ≤ 1) (hAf0 : 0 ≤ Af) (hAf1 : Af ≤ 1)
    (hgood : (if b then |At - if c then 1 else 0| else |Af - if c then 1 else 0|) ≤ (m : ℝ) * ε)
    (herr : (if b then 1 - p else p) ≤ ε) :
    |p * At + (1 - p) * Af - if c then 1 else 0| ≤ ((m + 1 : ℕ) : ℝ) * ε := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, abs_le]
  cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le] at hgood herr ⊢ <;>
    constructor <;> nlinarith

/-- Wire-layout parameters for chaining `K` adaptive `Q`-bit oracle queries on `n`-bit inputs,
each prepared by a Boolean circuit of at most `Gp` gates and answered by a `Wq`-qubit circuit. -/
private structure SeqLayout where
  n : ℕ
  K : ℕ
  Q : ℕ
  Gp : ℕ
  Wq : ℕ

private abbrev SeqLayout.Wp (L : SeqLayout) : ℕ := L.n + L.K + L.Gp + 1
private abbrev SeqLayout.stepWidth (L : SeqLayout) : ℕ := L.Wp + L.Wq
private def SeqLayout.base (L : SeqLayout) (i : ℕ) : ℕ := L.n + L.K + i * L.stepWidth
private abbrev SeqLayout.qOff (L : SeqLayout) (i : ℕ) : ℕ := L.base i + L.Wp
private abbrev SeqLayout.finBase (L : SeqLayout) : ℕ := L.base L.K
private abbrev SeqLayout.finOut (L : SeqLayout) : ℕ := L.finBase + L.Wp
private abbrev SeqLayout.width (L : SeqLayout) : ℕ := L.finOut + 1

private theorem SeqLayout.le_base (L : SeqLayout) (i : ℕ) : L.n + L.K ≤ L.base i :=
  Nat.le_add_right _ _

private theorem SeqLayout.base_succ (L : SeqLayout) (i : ℕ) :
    L.base (i + 1) = L.base i + L.stepWidth :=
  (congrArg (L.n + L.K + ·) (Nat.succ_mul i L.stepWidth)).trans (Nat.add_assoc _ _ _).symm

private theorem SeqLayout.base_mono (L : SeqLayout) {i j : ℕ} (hij : i ≤ j) :
    L.base i ≤ L.base j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right L.stepWidth hij) _

private theorem SeqLayout.base_add_stepWidth_le (L : SeqLayout) {i j : ℕ} (hij : i < j) :
    L.base i + L.stepWidth ≤ L.base j :=
  L.base_succ i ▸ L.base_mono hij

local grind_pattern SeqLayout.le_base => L.base i
local grind_pattern SeqLayout.base_add_stepWidth_le => L.base i, L.base j

/-- Ideal low-wire register state after `k` adaptive oracle replies `ans 0, …, ans (k - 1)`. -/
private def seqState (L : SeqLayout) (x : List Bool) (ans : ℕ → Bool) (k : ℕ) :
    Fin (L.n + L.K) → Bool := fun a =>
  if a.val < L.n then x.getD a.val false
  else if a.val - L.n < k then ans (a.val - L.n) else false

private def seqStepPrep (L : SeqLayout) (prepCode : ℕ → List (Op × List ℕ) × List ℕ)
    (i : ℕ) : List GateCode :=
  evalRevCodes (L.n + L.K) (L.qOff i) L.Q (L.base i) (prepCode i)

private def seqStepCodes (L : SeqLayout) (prepCode : ℕ → List (Op × List ℕ) × List ℕ)
    (gsq : List GateCode) (i : ℕ) : List GateCode :=
  seqStepPrep L prepCode i ++ gsq.map (shift (L.qOff i)) ++ [⟨false, L.n + i, [L.qOff i]⟩]

private def seqFinCodes (L : SeqLayout) (finCode : List (Op × List ℕ) × List ℕ) : List GateCode :=
  evalRevCodes (L.n + L.K) L.finOut 1 L.finBase finCode ++ swapCodes L.finOut

private def seqSuffixCodes (L : SeqLayout) (prepCode : ℕ → List (Op × List ℕ) × List ℕ)
    (finCode : List (Op × List ℕ) × List ℕ) (gsq : List GateCode) (i : ℕ) : List GateCode :=
  (List.range' i (L.K - i)).flatMap (seqStepCodes L prepCode gsq) ++ seqFinCodes L finCode

private def seqOracleCodes (L : SeqLayout) (prepCode : ℕ → List (Op × List ℕ) × List ℕ)
    (finCode : List (Op × List ℕ) × List ℕ) (gsq : List GateCode) : List GateCode :=
  (List.range L.K).flatMap (seqStepCodes L prepCode gsq) ++ seqFinCodes L finCode

private theorem isClassical_seqStepPrep (L : SeqLayout)
    (prepCode : ℕ → List (Op × List ℕ) × List ℕ)
    (hQ : L.Q ≤ L.Wq) {i : ℕ} (hi : i < L.K) (hprep : (prepCode i).1.length ≤ L.Gp) :
    IsClassical L.width (seqStepPrep L prepCode i) :=
  isClassical_evalRevCodes (L.qOff i) L.Q (L.base i) (prepCode i)
    (L.le_base i) (by grind) (by grind) (Or.inr (by grind))

private theorem length_seqOracleCodes_le (L : SeqLayout)
    (prepCode : ℕ → List (Op × List ℕ) × List ℕ) (finCode : List (Op × List ℕ) × List ℕ)
    (gsq : List GateCode) (hprep : ∀ i < L.K, (prepCode i).1.length ≤ L.Gp)
    (hfin : finCode.1.length ≤ L.Gp) :
    (seqOracleCodes L prepCode finCode gsq).length ≤
      L.K * ((L.n + L.K + 3 * L.Gp + L.Q) + gsq.length + 1) + (L.n + L.K + 3 * L.Gp + 1 + 3) := by
  have : ((List.range L.K).flatMap (seqStepCodes L prepCode gsq)).length ≤
      L.K * ((L.n + L.K + 3 * L.Gp + L.Q) + gsq.length + 1) :=
    (List.length_flatMap_le (k := (L.n + L.K + 3 * L.Gp + L.Q) + gsq.length + 1) fun i hi => by
      have := length_evalRevCodes_le (L.n + L.K) (L.qOff i) L.Q (L.base i) (prepCode i)
      have := hprep i (List.mem_range.mp hi)
      simp only [seqStepCodes, seqStepPrep, List.length_append, List.length_map,
        List.length_singleton]
      omega).trans_eq (by rw [List.length_range])
  have := length_evalRevCodes_le (L.n + L.K) L.finOut 1 L.finBase finCode
  simp only [seqOracleCodes, seqFinCodes, List.length_append, swapCodes, length_swapWireCodes]
  omega

private theorem wellFormed_seqOracleCodes (L : SeqLayout)
    (prepCode : ℕ → List (Op × List ℕ) × List ℕ) (finCode : List (Op × List ℕ) × List ℕ)
    (gsq : List GateCode) (hQ : L.Q ≤ L.Wq) (hWq : 0 < L.Wq)
    (hprep : ∀ i < L.K, (prepCode i).1.length ≤ L.Gp) (hfin : finCode.1.length ≤ L.Gp)
    (hgsq : ∀ g ∈ gsq, g.WellFormed L.Wq) :
    ∀ g ∈ seqOracleCodes L prepCode finCode gsq, g.WellFormed L.width := by
  intro g hg
  simp only [seqOracleCodes, seqStepCodes, seqFinCodes, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map, List.mem_singleton] at hg
  rcases hg with ⟨i, hin, (hg | ⟨g₀, hg₀, rfl⟩) | rfl⟩ | hg | hg
  · exact (isClassical_seqStepPrep L prepCode hQ hin (hprep i hin) g hg).2
  · exact (hgsq g₀ hg₀).shift (by grind)
  · exact wellFormed_cnot (by grind) (by grind) (by grind)
  · exact (isClassical_evalRevCodes L.finOut 1 L.finBase finCode (L.le_base L.K)
      (by grind) (by grind) (Or.inr (by grind)) g hg).2
  · exact (isClassical_swapCodes (by grind) (by grind) g hg).2

private theorem disjBlock_seqSuffixCodes (L : SeqLayout)
    (prepCode : ℕ → List (Op × List ℕ) × List ℕ) (finCode : List (Op × List ℕ) × List ℕ)
    (gsq : List GateCode) {i : ℕ} (hi : i < L.K) :
    DisjBlock (L.qOff i) L.Wq (seqSuffixCodes L prepCode finCode gsq (i + 1)) := by
  intro g hg q hq
  simp only [seqSuffixCodes, seqStepCodes, seqStepPrep, seqFinCodes, List.mem_append,
    List.mem_flatMap, List.mem_range'_1, List.mem_map, swapCodes, swapWireCodes,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ⟨j, ⟨hj1, hj2⟩, (hg | ⟨_, _, rfl⟩) | rfl⟩ | hg | rfl | rfl | rfl
  · exact qubits_disj_evalRevCodes (by grind) (by grind) (by grind) g hg q hq
  · simp only [qubits_shift, List.mem_map] at hq
    grind
  case inr.inl => exact qubits_disj_evalRevCodes (by grind) (by grind) (by grind) g hg q hq
  all_goals
    simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
    grind

/-- **Adaptive sequential oracle-circuit error bound**: chaining `K` Boolean query-preparation
circuits with an `ε`-accurate quantum oracle circuit `gsq` and a final Boolean circuit `finC`
deviates from the ideal acceptance bit by at most `K * ε`. -/
private theorem abs_acceptProb_seqOracleCodes_sub_le (L : SeqLayout)
    (hQ : L.Q ≤ L.Wq) (hWq : 0 < L.Wq)
    (prepC : ℕ → Circuits.Circuit signature (L.n + L.K) L.Q)
    (finC : Circuits.Circuit signature (L.n + L.K) 1)
    (gsq : List GateCode)
    (hprep : ∀ i < L.K, (prepC i).code.1.length ≤ L.Gp) (hfin : finC.code.1.length ≤ L.Gp)
    (hgsq : ∀ g ∈ gsq, g.WellFormed L.Wq)
    (x : List Bool) (hx : x.length = L.n) (ans : ℕ → Bool) {ε : ℝ}
    (hacc : ∀ i < L.K,
      let p := Quantum.acceptProb L.Wq gsq
        (List.ofFn ((prepC i).eval interpretation (seqState L x ans i)))
      (if ans i then 1 - p else p) ≤ ε) :
    |Quantum.acceptProb L.width (seqOracleCodes L (fun i => (prepC i).code) finC.code gsq) x -
        if finC.eval interpretation (seqState L x ans L.K) 0 then 1 else 0| ≤ (L.K : ℝ) * ε := by
  set pCode := fun i => (prepC i).code
  set cBit : Bool := finC.eval interpretation (seqState L x ans L.K) 0
  have hind : ∀ (m i : ℕ), i + m = L.K → ∀ (X : Fin L.width → Bool),
      (∀ a : Fin (L.n + L.K), readBit X a.val = seqState L x ans i a) →
      (∀ p, L.base i ≤ p → p < L.width → readBit X p = false) →
      |measureProb (Circuit.eval (Circuit.ofCodes L.width
          (seqSuffixCodes L pCode finC.code gsq i)) (ket X)) (accepting L.width) -
          if cBit then 1 else 0| ≤ (m : ℝ) * ε := by
    intro m
    induction m with
    | zero =>
      rintro _ rfl X hX_low hX_base
      rw [show seqSuffixCodes L pCode finC.code gsq L.K = seqFinCodes L finC.code by
          simp [seqSuffixCodes],
        seqFinCodes, eval_evalRevCodes_swap finC (L.le_base L.K) (by grind) (by grind) X hX_base,
        funext hX_low]
      simp [cBit]
    | succ m ih =>
      intro i hi X hX_low hX_base
      have hin : i < L.K := by omega
      rw [show seqSuffixCodes L pCode finC.code gsq i = seqStepPrep L pCode i ++
          (gsq.map (shift (L.qOff i)) ++
            ⟨false, L.n + i, [L.qOff i]⟩ :: seqSuffixCodes L pCode finC.code gsq (i + 1)) by
          simp only [seqSuffixCodes, show L.K - i = m + 1 by omega, show L.K - (i + 1) = m by omega,
            List.range'_succ, List.flatMap_cons, seqStepCodes, List.append_assoc,
            List.cons_append, List.nil_append],
        eval_ofCodes_append_classical (isClassical_seqStepPrep L pCode hQ hin (hprep i hin))]
      set X1 := classicalRun (seqStepPrep L pCode i) X
      have hrev := readBit_classicalRun_evalRevCodes (prepC i) (L.qOff i) (L.base i) (L.le_base i)
        (by grind) (by grind) (Or.inr (by grind)) X (fun _ _ => hX_base _ (by omega) (by grind))
        (fun _ _ => hX_base _ (by grind) (by grind))
      have hX1_off {p : ℕ} (hp : p < L.base i ∨ L.qOff i + L.Q ≤ p) : readBit X1 p = readBit X p :=
        hrev.2 p (by grind) (by grind)
      have hni_lt : L.n + i < L.width := by grind
      have hX1_ni : X1 ⟨L.n + i, hni_lt⟩ = false := by
        simpa [seqState] using (readBit_of_lt X1 hni_lt).symm.trans <|
          (hX1_off (Or.inl (by grind))).trans (hX_low ⟨L.n + i, by omega⟩)
      rw [measureProb_disjoint_oracle_step hWq (by grind) (by grind) hni_lt hgsq
          (disjBlock_seqSuffixCodes L pCode finC.code gsq hin) X1 hX1_ni,
        comp_blockEmb_eq_inputState
          (w := List.ofFn ((prepC i).eval interpretation (seqState L x ans i)))
          (by grind) (by simp [hQ]) fun r _ => by
            by_cases hr1 : r < L.Q
            · simpa [X1, seqStepPrep, hr1, funext hX_low] using hrev.1 ⟨r, hr1⟩
            · rw [hX1_off (Or.inr (by omega)), hX_base _ (by grind) (by grind),
                List.getD_eq_default _ _ ((List.length_ofFn ..).symm ▸ Nat.not_lt.mp hr1)]]
      have hgood := ih (i + 1) (by omega)
        (Function.update X1 ⟨L.n + i, hni_lt⟩ (ans i)) (fun a => by
        by_cases ha : a.val = L.n + i
        · simp [readBit_update, ha, seqState]
        · rw [readBit_update, Fin.val_mk, ite_eq_right ha, hX1_off (Or.inl (by grind)), hX_low a]
          grind [seqState]) (fun p hp1 hp2 => by
        rw [readBit_update, Fin.val_mk, ite_eq_right (by grind),
          hX1_off (Or.inr (by grind [L.base_succ])), hX_base p (by grind [L.base_succ]) hp2])
      have hmp_le (Y : Fin L.width → Bool) :=
        (measureProb_le_measureProb_univ (Circuit.run (Circuit.ofCodes L.width
          (seqSuffixCodes L pCode finC.code gsq (i + 1))) Y) (accepting L.width)).trans_eq
          (by rw [measureProb_univ, Circuit.norm_run, one_pow])
      refine abs_bernoulli_sub_le (ans i) cBit (acceptProb_nonneg _ _ _) (acceptProb_le_one _ _ _)
        (measureProb_nonneg _ _) (hmp_le _) (measureProb_nonneg _ _) (hmp_le _) ?_ (hacc i hin)
      cases hb : ans i <;>
        simpa [hb, show Function.update X1 ⟨L.n + i, hni_lt⟩ false = X1 by
          rw [← hX1_ni, Function.update_eq_self]] using hgood
  rw [Quantum.acceptProb, Circuit.run, show seqOracleCodes L pCode finC.code gsq =
      seqSuffixCodes L pCode finC.code gsq 0 by
        simp [seqSuffixCodes, seqOracleCodes, List.range_eq_range']]
  refine hind L.K 0 (zero_add _) (inputState L.width x) (fun a => ?_)
    (fun p hp1 _ => readBit_inputState_of_le (by grind))
  by_cases ha : a.val < L.n
  · rw [readBit_inputState (by grind)]
    simp [seqState, ha]
  · simp [readBit_inputState_of_le (by omega : x.length ≤ a.val), seqState, ha]

/-! #### Turing-machine replay instantiation for `P^{BQP/poly} ⊆ BQP/poly` -/

/-- Per-step query preparation function for replaying `M` on `x ++ ans`: returns the
`10*`-delimited query word when `M` is at a query state, or all-`false` otherwise. -/
private def replayStepFn {k : ℕ} {Control : Type} (M : Turing.MultiTapePTM k Bool Control Unit)
    (T : ℕ → ℕ) : (ℕ × ℕ) × List Bool → List Bool := fun ⟨⟨n, i⟩, w⟩ =>
  let cfg := M.replayPrefix (w.take n) (((w.drop n).take (T n)).take i) i
  if (M.pendingQuery cfg).isSome then encodeQueryWord (T n + 1) (M.pendingRequest cfg)
  else List.replicate (T n + 1) false

/-- Final acceptance output function for replaying `M` on `x ++ ans`. -/
private def replayFinFn {k : ℕ} {Control : Type} (M : Turing.MultiTapePTM k Bool Control Unit)
    (T : ℕ → ℕ) : ℕ × List Bool → List Bool := fun ⟨n, w⟩ =>
  [decide (M.replayOutput (w.take n) ((w.drop n).take (T n)) = [true])]

private theorem replayStep_mem_paddedLang_iff {k : ℕ} {Control : Type}
    (M : Turing.MultiTapePTM k Bool Control Unit) (A : Set (List Bool)) (T : ℕ → ℕ)
    (g : List Bool → Bool) (hg_def : ∀ w, g w = true ↔ w ∈ A)
    {n i : ℕ} (hi : i < T n) {x : List Bool} (w : List Bool)
    (hw_x : w.take n = x)
    (hw_c : ((w.drop n).take (T n)).take i = (M.oracleReplies g (T n) x).take i) :
    replayStepFn M T ((n, i), w) ∈ paddedLang A ↔
      (M.oracleReplies g (T n) x).getD i false = true := by
  rw [M.getD_oracleReplies g (T n) x i hi]
  simp only [replayStepFn, hw_x, hw_c,
    show M.replayPrefix x ((M.oracleReplies g (T n) x).take i) i =
      M.replayPrefix x (M.oracleReplies g (T n) x) i by
        simp only [Turing.MultiTapePTM.replayPrefix, List.take_take, min_self]]
  cases (M.pendingQuery (M.replayPrefix x (M.oracleReplies g (T n) x) i)).isSome
  · exact ⟨fun ⟨_, _, hd⟩ => by simp at hd, by simp⟩
  · have := (M.length_pendingRequest_replayPrefix_le x (M.oracleReplies g (T n) x) i).trans
      (min_le_left _ _)
    simp only [↓reduceIte, hg_def]
    exact mem_paddedLang_of_decode (decodeQueryWord_encodeQueryWord (by omega))

/-- Per-length quantum circuit construction simulating a deterministic polynomial-time oracle
machine `M` making at most `T n` queries against `A`. -/
private theorem pWithOracle_circuit_at_length {k : ℕ} {Control : Type}
    (M : Turing.MultiTapePTM k Bool Control Unit) (A L : Set (List Bool))
    (T Gp sA : ℕ → ℕ)
    (g : List Bool → Bool) (hg_def : ∀ w, g w = true ↔ w ∈ A)
    (hL_iff : ∀ x : List Bool,
      x ∈ L ↔ M.replayOutput x (M.oracleReplies g (T x.length) x) = [true])
    (prepC : (p : ℕ × ℕ) → Circuits.Circuit signature (p.1 + T p.1) (T p.1 + 1))
    (hprepC_sem : ∀ (p : ℕ × ℕ) (x : Fin (p.1 + T p.1) → Bool) (j : Fin (T p.1 + 1)),
      (prepC p).eval interpretation x j = (replayStepFn M T (p, List.ofFn x)).getD j.val false)
    (finC : (n : ℕ) → Circuits.Circuit signature (n + T n) 1)
    (hfinC_sem : ∀ (n : ℕ) (x : Fin (n + T n) → Bool) (j : Fin 1),
      (finC n).eval interpretation x j = (replayFinFn M T (n, List.ofFn x)).getD j.val false)
    (hprep_le : ∀ n i, i < T n → (prepC (n, i)).code.1.length ≤ Gp n)
    (hfin_le : ∀ n, (finC n).code.1.length ≤ Gp n)
    (hpadA : paddedLang A ∈ BQPSIZE sA) (n : ℕ) :
    ∃ (N : ℕ) (allCodes : List GateCode),
      max n 1 ≤ N ∧
      allCodes.length ≤ T n * ((n + T n + 3 * Gp n + (T n + 1)) +
          (12 * (T n + 3) * (T n + 1) + 12 * (T n + 3) * sA (T n + 1) +
            36 * (T n + 3) * (6 * (T n + 3) + 1) + 4) + 1) +
        (n + T n + 3 * Gp n + 1 + 3) ∧
      (∀ g ∈ allCodes, g.WellFormed N) ∧
      ∀ x : List Bool, x.length = n →
        (x ∈ L → 2 / 3 ≤ Quantum.acceptProb N allCodes x) ∧
        (x ∉ L → Quantum.acceptProb N allCodes x ≤ 1 / 3) := by
  obtain ⟨Wq, gsq, hWq_lo, hgsq_le, hgsq_wf, hgsq_dec⟩ :=
    exists_amplified_gateCodes_of_mem_BQPSIZE hpadA (T n + 1) (T n + 3)
  have hWq_ge : T n + 1 ≤ Wq := le_trans (le_max_left _ _) hWq_lo
  let lay : SeqLayout := ⟨n, T n, T n + 1, Gp n, Wq⟩
  refine ⟨lay.width, seqOracleCodes lay (fun i => (prepC (n, i)).code) (finC n).code gsq,
    by grind,
    (length_seqOracleCodes_le lay _ _ gsq (hprep_le n) (hfin_le n)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left (T n) (by grind)) _),
    wellFormed_seqOracleCodes lay _ _ gsq hWq_ge (by grind) (hprep_le n) (hfin_le n) hgsq_wf,
    fun x hx => ?_⟩
  set canon := M.oracleReplies g (T n) x
  have hcanon_len : canon.length = T n := M.length_oracleReplies g (T n) x
  let ans (i : ℕ) : Bool := canon.getD i false
  have htake_x (m : ℕ) : (List.ofFn (seqState lay x ans m)).take n = x :=
    List.ext_getElem (by simp [lay, hx]) fun j _ hj => by
      simp [seqState, lay, hx ▸ hj, List.getElem?_eq_getElem hj]
  have hdrop_take (m : ℕ) (hm : m ≤ T n) :
      ((List.ofFn (seqState lay x ans m)).drop n).take m = canon.take m :=
    List.ext_getElem (by simp [lay, hcanon_len, hm]) fun j _ hj => by
      have hjm : j < m := lt_of_lt_of_le hj (List.length_take_le m canon)
      simp [seqState, lay, ans, hjm, List.getElem?_eq_getElem (by omega : j < canon.length)]
  have h0 := abs_acceptProb_seqOracleCodes_sub_le lay hWq_ge (by grind)
    (fun i => prepC (n, i)) (finC n) gsq (hprep_le n) (hfin_le n) hgsq_wf x hx ans fun i hi => by
      set w := List.ofFn (seqState lay x ans i)
      have hq_len : (replayStepFn M T ((n, i), w)).length = T n + 1 := by
        dsimp only [replayStepFn]
        split_ifs <;> simp [length_encodeQueryWord]
      have hq_eq : List.ofFn ((prepC (n, i)).eval interpretation (seqState lay x ans i)) =
          replayStepFn M T ((n, i), w) :=
        List.ext_getElem (by simp [hq_len]) fun j _ hj => by
          rw [List.getElem_ofFn, hprepC_sem (n, i) _ ⟨j, hq_len ▸ hj⟩, List.getD_eq_getElem _ _ hj]
      have hmem : replayStepFn M T ((n, i), w) ∈ paddedLang A ↔ ans i = true :=
        replayStep_mem_paddedLang_iff M A T g hg_def hi w (htake_x i) (by
          rw [List.take_take, min_eq_left hi.le]
          exact hdrop_take i hi.le)
      dsimp only
      rw [hq_eq]
      cases hb : ans i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (hgsq_dec _ hq_len).2 (by simp [hmem, hb])
      · linarith [(hgsq_dec _ hq_len).1 (hmem.mpr hb)]
  have hfin_eq : (finC n).eval interpretation (seqState lay x ans lay.K) 0 = true ↔ x ∈ L := by
    simp [hfinC_sem, replayFinFn, htake_x, hdrop_take _ le_rfl,
      List.take_of_length_le hcanon_len.le, hL_iff x, hx, canon, lay]
  have herr_le : (T n : ℝ) * ((2 : ℝ) ^ (T n + 3))⁻¹ ≤ 1 / 3 := by
    have : 3 * T n ≤ 2 ^ (T n + 3) :=
      (show 3 * T n ≤ 2 ^ T n * 8 by linarith [Nat.lt_two_pow_self (n := T n)]).trans_eq
        (pow_add 2 (T n) 3).symm
    rw [mul_inv_le_iff₀ (by positivity)]
    cast_linarith [this]
  have habs := abs_le.mp (h0.trans herr_le)
  cases hb : (finC n).eval interpretation (seqState lay x ans lay.K) 0 <;>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at habs
  · exact ⟨fun h => absurd (hfin_eq.mpr h) (by simp [hb]), fun _ => by linarith⟩
  · exact ⟨fun _ => by linarith, fun h => absurd (hfin_eq.mp hb) h⟩

/-- Polynomial-time uniform Boolean circuit families `(prepC, finC)` and uniform size upper bound
`Gp` for replaying an oracle machine `M` for `T n` steps. -/
private theorem exists_oracleReplay_circuits {k : ℕ} {Control : Type} [Finite Control]
    (M : Turing.MultiTapePTM k Bool Control Unit) {T : ℕ → ℕ}
    (hT_pt : ComputableInPolyTime T encUnary encUnary)
    (hT_pb : PolynomiallyBounded T) :
    ∃ (prepC : (p : ℕ × ℕ) → Circuits.Circuit signature (p.1 + T p.1) (T p.1 + 1))
      (finC : (n : ℕ) → Circuits.Circuit signature (n + T n) 1)
      (Gp : ℕ → ℕ),
      (∀ (p : ℕ × ℕ) (x : Fin (p.1 + T p.1) → Bool) (j : Fin (T p.1 + 1)),
        (prepC p).eval interpretation x j = (replayStepFn M T (p, List.ofFn x)).getD j.val false) ∧
      (∀ (n : ℕ) (x : Fin (n + T n) → Bool) (j : Fin 1),
        (finC n).eval interpretation x j = (replayFinFn M T (n, List.ofFn x)).getD j.val false) ∧
      PolynomiallyBounded Gp ∧
      (∀ n i, i < T n → (prepC (n, i)).code.1.length ≤ Gp n) ∧
      (∀ n, (finC n).code.1.length ≤ Gp n) := by
  obtain ⟨prepC, cp, dp, hprepC_sem, hprep_bd⟩ := exists_polyBound_circuitFamily
    (enc := encProd encUnary encUnary) (n := fun p : ℕ × ℕ => p.1 + T p.1)
    (m := fun p : ℕ × ℕ => T p.1 + 1) (replayStepFn M T) (by fun_prop) (by fun_prop) (by
      have _ := M.replayPrefix_pendingRequest_pt
      have _ := M.replayPrefix_isQuery_pt
      have _ := @computableInPolyTime_encodeQueryWord
      polytime [replayStepFn])
  obtain ⟨finC, cf, df, hfinC_sem, hfin_bd⟩ := exists_polyBound_circuitFamily
    (enc := encUnary) (n := fun n => n + T n) (m := fun _ => 1) (replayFinFn M T)
    (by fun_prop) (by fun_prop) (by
      have _ := M.computableInPolyTime_replayOutput
      polytime [replayFinFn])
  refine ⟨prepC, finC, fun n => cp * (2 * n + T n + 2) ^ dp + cf * (n + 1) ^ df,
    hprepC_sem, hfinC_sem, by fun_prop, fun n i hi => ?_,
    fun n => ((hfin_bd n).trans_eq (by simp [encUnary_apply])).trans (Nat.le_add_left _ _)⟩
  refine ((hprep_bd (n, i)).trans (Nat.mul_le_mul_left cp
    (Nat.pow_le_pow_left ?_ dp))).trans (Nat.le_add_right _ _)
  simp only [length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- **Turing closure of `BQP/poly` on bitstrings (`A ∈ BQP/poly → P^A ⊆ BQP/poly`)**:
a deterministic polynomial-time oracle machine making up to `T(n)` adaptive queries to `A` is
simulated by chaining `T(n)` copies of an error-amplified quantum circuit for `paddedLang A`
(error `≤ 2 ^ (-(T(n) + 3))`) interleaved with reversible replay steps. -/
theorem PWithOracle_subset_BQPPoly {A : Set (List Bool)} (hA : A ∈ BQPPoly) :
    PWithOracle A encBits ⊆ BQPPoly := by
  classical
  rintro L ⟨f, ⟨prog, hcert, hprog⟩, hfL⟩
  obtain ⟨k, Control, hfin, M, c, d, hM⟩ := hcert.isOraclePPTOn.exists_run_pure_false
  let T : ℕ → ℕ := fun n => c * (n + 1) ^ d
  have hT_pb : PolynomiallyBounded T :=
    show PolynomiallyBounded fun n => c * (n + 1) ^ d by fun_prop
  let g : List Bool → Bool := fun w => decide (w ∈ A)
  have hL_iff (x : List Bool) :
      x ∈ L ↔ M.replayOutput x (M.oracleReplies g (T x.length) x) = [true] := by
    have hMx := hM x (languageOracle A)
    simp only [encBits_apply] at hMx
    rw [hfL x, M.replayOutput_oracleReplies,
      show (fun q : Unit × List Bool => [g q.2]) = languageOracle A from rfl, hMx, hprog x]
    cases f x <;> simp [encBool_apply]
  obtain ⟨prepC, finC, Gp, hprepC_sem, hfinC_sem, hGp_pb, hprep_le, hfin_le⟩ :=
    exists_oracleReplay_circuits M (T := T)
      (show ComputableInPolyTime (fun n => c * (n + 1) ^ d) encUnary encUnary by fun_prop) hT_pb
  obtain ⟨sA, hsA_pb, hpadA⟩ := paddedLang_mem_BQPPoly hA
  exact ⟨fun n => T n * ((n + T n + 3 * Gp n + (T n + 1)) +
        (12 * (T n + 3) * (T n + 1) + 12 * (T n + 3) * sA (T n + 1) +
          36 * (T n + 3) * (6 * (T n + 3) + 1) + 4) + 1) +
      (n + T n + 3 * Gp n + 1 + 3),
    by fun_prop,
    pWithOracle_circuit_at_length M A L T Gp sA g (fun _ => decide_eq_true_iff) hL_iff prepC
      hprepC_sem finC hfinC_sem hprep_le hfin_le hpadA⟩

/-- **Encoded Turing closure of `BQP/poly`**: if `A ∈ BQPPolyOn encBits`, then
`PWithOracle A enc ⊆ BQPPolyOn enc` for every encoding `enc`. -/
theorem PWithOracle_subset_BQPPolyOn_of_mem_BQPPolyOn {α : Type} {A : Set (List Bool)}
    (hA : A ∈ BQPPolyOn encBits) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ BQPPolyOn enc := by
  rintro B ⟨f, hf, hBf⟩
  obtain ⟨g, hg, hgf⟩ := hf.exists_bool_extension
  exact ⟨{w | g w = true},
    PWithOracle_subset_BQPPoly (mem_BQPPolyOn_encBits_iff.mp hA) ⟨g, hg, fun _ => Iff.rfl⟩,
    fun a => (hBf a).trans (hgf a ▸ Iff.rfl)⟩

end Cslib.Complexity
