/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DeMorgan
public import CslibFrontier.Computability.Complexity.Classes.RangeAvoidance.Uniform
public import CslibFrontier.Computability.MCSP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Hard Truth Tables in `APEPP`

Following [Korten, Section 3.1, Definitions 4–5 and Theorem 1][Korten2021], a bit string `x` of
length `N` is *computed by a De Morgan circuit of size `s`*
(`Cslib.Complexity.ComputedByCircuitOfSize`) when some circuit over cslib's De Morgan basis
(`Cslib.Circuits.Boolean.signature`, which includes Boolean constants alongside `∧`, `∨`, `¬`) on
`⌈log₂ N⌉` inputs with at most `s` gates evaluates to `x[i]` on the binary index
`Cslib.BitString.indexBits i` for every `i : Fin N` (leaving inputs `≥ N` unconstrained when `N`
is not a power of `2`). On powers of `2`, this coincides identically with `Cslib.MCSP`
(`Cslib.Complexity.computedByCircuitOfSize_truthTable_iff`).

The **Hard Truth Table** search problem (`Cslib.Complexity.HardTruthTable`) formalizes the
rounded-cutoff, constant-gate variant: given `1 ^ N`, find an `N`-bit string not computed by any
circuit over `Boolean.signature` of size at most
`hardTruthTableThreshold N = N / (2 * Nat.log 2 N)`. Both differences from Korten's exact source
formulation — rounding the denominator down from `2 * Real.logb 2 N` to `2 * Nat.log 2 N` before
dividing (so every natural gate count `s ≤ N / (2 * Real.logb 2 N)` satisfies
`s ≤ hardTruthTableThreshold N`, with agreement on powers of `2` and strict inequality at lengths
such as `N = 272`, where `hardTruthTableThreshold 272 = 17` whereas
`⌊272 / (2 * Real.logb 2 272)⌋ = 16`), and allowing Boolean constant gates in addition to
`{∧, ∨, ¬}` (`Boolean.DeMorgan.signature`) — make the witness requirement at least as strong on
every `2 ≤ N`. Consequently, every witness to `HardTruthTable N x` automatically satisfies Korten's
exact source condition (`HardTruthTable.not_computedByCircuitOfSize_of_le_real_logb`,
`HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb`).

As in [Korten, Section 3, p. 9][Korten2021], small lengths `N` can fail to be total (for instance,
at `N = 2` the threshold is `1` and every `2`-bit string has a `1`-gate De Morgan circuit); on the
admitted large-length domain `Cslib.Complexity.HardTruthTableInstance` (`256 ≤ N`, encoded in unary
`1 ^ N` via `Cslib.Complexity.encHardTruthTable`), compact fixed-width binary circuit coding
(`3 + 2 * ⌈log₂ (n + s)⌉` bits per gate plus `⌈log₂ (n + s)⌉` bits for the output wire) strictly
stretches (`compactCodeLen < N`) for every `N ≥ 256` and surjects onto precisely the `N`-bit
strings computed by size-`s` De Morgan circuits.

Consequently, `Cslib.Complexity.HardTruthTableSearch` coincides identically with `avoidRel` of this
uniform polynomial-time stretching truth-table generator (`HardTruthTableSearch_eq_avoidRel`),
placing `HardTruthTableSearch` in `TFΣ₂^P` (`HardTruthTableSearch_mem_TFSigma2P`) and proving
[Korten, Section 3.1, Theorem 1][Korten2021]: `HardTruthTableSearch` reduces in polynomial time to
`RangeAvoidance` (`HardTruthTableSearch_searchReducible_RangeAvoidance`) and belongs to `APEPP`
(`HardTruthTableSearch_mem_APEPP`).

## Main definitions

* `Cslib.Complexity.ComputedByCircuitOfSize`: whether a bit string `x` is computed by a circuit
  over cslib's De Morgan basis with constants (`Boolean.signature`) on `⌈log₂ x.length⌉` inputs
  with at most `s` gates (library variant of [Korten, Section 3.1, Definition 4][Korten2021]).
* `Cslib.Complexity.hardTruthTableThreshold`: the rounded-denominator integer threshold
  `N / (2 * Nat.log 2 N)`, which upper-bounds every natural gate count
  `s ≤ N / (2 * Real.logb 2 N)` for `2 ≤ N`.
* `Cslib.Complexity.HardTruthTable`: the rounded-cutoff, constant-gate hard truth-table search
  relation on `ℕ` (variant of [Korten, Section 3.1, Definition 5][Korten2021]).
* `Cslib.Complexity.HardTruthTableInstance`, `Cslib.Complexity.encHardTruthTable`,
  `Cslib.Complexity.HardTruthTableSearch`: the admitted large-length domain (`256 ≤ N`) encoded in
  unary `1 ^ N` and its restricted search relation.

## Main results

* `Cslib.Complexity.computedByCircuitOfSize_truthTable_iff`: on powers of `2`,
  `ComputedByCircuitOfSize` coincides with `Cslib.MCSP`.
* `Cslib.Complexity.le_hardTruthTableThreshold_of_le_real_logb`,
  `Cslib.Complexity.HardTruthTable.not_computedByCircuitOfSize_of_le_real_logb`,
  `Cslib.Complexity.HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb`: every witness to
  `HardTruthTable N x` (for `2 ≤ N`) satisfies Korten's exact real-logarithm cutoff
  `N / (2 * Real.logb 2 N)` over the constant-free `{∧, ∨, ¬}` basis (`Boolean.DeMorgan.signature`).
* `Cslib.Complexity.isTotalSearch_HardTruthTableSearch`: every `N ≥ 256` admits a hard truth table.
* `Cslib.Complexity.HardTruthTableSearch_mem_TFSigma2P`: `HardTruthTableSearch ∈ TFSigma2P`.
* `Cslib.Complexity.HardTruthTableSearch_searchReducible_RangeAvoidance`,
  `Cslib.Complexity.HardTruthTableSearch_mem_APEPP`: **Theorem 1 of
  [Korten, Section 3.1][Korten2021]** (`Hard Truth Table ≤_p RangeAvoidance`, hence in `APEPP`).

## References

* [O. Korten, *The Hardest Explicit Construction*, Section 3.1][Korten2021]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Hard Truth Table definitions and MCSP bridge -/

/-- A bit string `x` of length `N` is **computed by a De Morgan circuit of size at most `s`**
([Korten, Section 3.1, Definition 4][Korten2021]): some De Morgan circuit on `⌈log₂ N⌉` inputs with
at most `s` gates outputs `x[i]` on the binary numeral `BitString.indexBits i` for every
`i : Fin N`. When `N` is not a power of `2`, outputs on inputs `≥ N` are unconstrained. -/
def ComputedByCircuitOfSize (x : List Bool) (s : ℕ) : Prop :=
  ∃ c : Circuit signature (Nat.clog 2 x.length) 1,
    c.size ≤ s ∧
    ∀ i : Fin x.length, c.eval interpretation (BitString.indexBits i) 0 = x[i.val]

private theorem computedByCircuitOfSize_iff_of_length {x : List Bool} {N s : ℕ}
    (h : x.length = N) :
    ComputedByCircuitOfSize x s ↔
      ∃ c : Circuit signature (Nat.clog 2 N) 1,
        c.size ≤ s ∧
        ∀ i : Fin N,
          c.eval interpretation (BitString.indexBits i) 0 = x[i.val]'(h.symm ▸ i.isLt) := by
  subst h
  rfl

private theorem cast_exists_circuit {m k s : ℕ} (hmk : m = k)
    (P : ∀ n, Circuit signature n 1 → Prop) :
    (∃ c : Circuit signature m 1, c.size ≤ s ∧ P m c) ↔
      (∃ c : Circuit signature k 1, c.size ≤ s ∧ P k c) := by
  subst hmk
  rfl

/-- On powers of `2`, `ComputedByCircuitOfSize` coincides identically with `Cslib.MCSP`. -/
theorem computedByCircuitOfSize_truthTable_iff {k s : ℕ} (f : BooleanFunction k) :
    ComputedByCircuitOfSize (List.ofFn (MCSP.truthTable k f)) s ↔
      ⟨k, MCSP.truthTable k f, s⟩ ∈ MCSP := by
  rw [computedByCircuitOfSize_iff_of_length List.length_ofFn, MCSP.mem_iff_exists_circuit]
  have hcast := cast_exists_circuit (s := s) (Nat.clog_pow 2 k one_lt_two) fun n c =>
    ∀ i : Fin (2 ^ k), c.eval interpretation
      (fun j : Fin n => i.val.testBit j.val) 0 = (MCSP.truthTable k f) i
  have h1 :
      (∃ c : Circuit signature (Nat.clog 2 (2 ^ k)) 1, c.size ≤ s ∧
        ∀ i : Fin (2 ^ k), c.eval interpretation (BitString.indexBits i) 0 =
          (List.ofFn (MCSP.truthTable k f))[i.val]'(List.length_ofFn.symm ▸ i.isLt)) ↔
      (∃ c : Circuit signature (Nat.clog 2 (2 ^ k)) 1, c.size ≤ s ∧
        ∀ i : Fin (2 ^ k), c.eval interpretation
          (fun j : Fin (Nat.clog 2 (2 ^ k)) => i.val.testBit j.val) 0 =
            (MCSP.truthTable k f) i) := by
    refine exists_congr fun c => and_congr_right fun _ => forall_congr' fun i => ?_
    have hidx : BitString.indexBits i =
        fun j : Fin (Nat.clog 2 (2 ^ k)) => i.val.testBit j.val := by
      funext j
      simp [BitString.indexBits, BitString.equivFin_symm_apply]
    simp only [hidx, List.getElem_ofFn]
  rw [h1, hcast]
  refine exists_congr fun c => ?_
  rw [and_comm]
  refine and_congr_left fun _ => ?_
  rw [Circuit.computes_single_iff]
  constructor
  · intro h x
    have hx := h (BitString.equivFin k x)
    have hbits : (fun j : Fin k => (BitString.equivFin k x : ℕ).testBit j.val) = x :=
      funext fun j => BitString.testBit_equivFin x j
    simpa only [hbits, MCSP.Instance.function, MCSP.truthTable_apply,
      Equiv.symm_apply_apply] using hx
  · intro h i
    have hi := h ((BitString.equivFin k).symm i)
    have hbits : (fun j : Fin k => i.val.testBit j.val) = (BitString.equivFin k).symm i :=
      funext fun j => (BitString.equivFin_symm_apply i j).symm
    simpa only [hbits, MCSP.Instance.function, MCSP.truthTable_apply,
      Equiv.symm_apply_apply] using hi

/-- The rounded-denominator integer circuit-size threshold `N / (2 * Nat.log 2 N)`. For every
`2 ≤ N`, every natural gate count `s ≤ N / (2 * Real.logb 2 N)` satisfies
`s ≤ hardTruthTableThreshold N` (`le_hardTruthTableThreshold_of_le_real_logb`). -/
def hardTruthTableThreshold (N : ℕ) : ℕ :=
  N / (2 * Nat.log 2 N)

/-- **Hard Truth Table** (rounded-cutoff, constant-gate variant of
[Korten, Section 3.1, Definition 5][Korten2021]): given `N`, find an `N`-bit string not computed by
any circuit over `Boolean.signature` of size at most `hardTruthTableThreshold N`. By
`HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb`, every witness for `2 ≤ N` satisfies
Korten's exact real-logarithm cutoff over the constant-free `{∧, ∨, ¬}` basis. -/
def HardTruthTable (N : ℕ) (x : List Bool) : Prop :=
  x.length = N ∧ ¬ComputedByCircuitOfSize x (hardTruthTableThreshold N)

/-- Monotonicity of `ComputedByCircuitOfSize` in the circuit-size bound. -/
theorem ComputedByCircuitOfSize.mono {x : List Bool} {s₁ s₂ : ℕ}
    (h : ComputedByCircuitOfSize x s₁) (hs : s₁ ≤ s₂) :
    ComputedByCircuitOfSize x s₂ := by
  obtain ⟨c, hc, heval⟩ := h
  exact ⟨c, hc.trans hs, heval⟩

/-- Every natural gate count `s` at most Korten's real-logarithm cutoff `N / (2 * Real.logb 2 N)`
is at most the integer threshold `hardTruthTableThreshold N = N / (2 * Nat.log 2 N)` for `2 ≤ N`. -/
theorem le_hardTruthTableThreshold_of_le_real_logb {N s : ℕ} (hN : 2 ≤ N)
    (hs : (s : ℝ) ≤ (N : ℝ) / (2 * Real.logb 2 (N : ℝ))) :
    s ≤ hardTruthTableThreshold N := by
  have hk_pos : 0 < Nat.log 2 N := Nat.log_pos one_lt_two hN
  have hlog_le : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := Real.natLog_le_logb N 2
  have hlog_pos : (0 : ℝ) < Real.logb 2 (N : ℝ) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hk_pos) hlog_le
  have h2log_pos : (0 : ℝ) < 2 * Real.logb 2 (N : ℝ) := mul_pos two_pos hlog_pos
  have hmul_real : (s : ℝ) * (2 * Real.logb 2 (N : ℝ)) ≤ (N : ℝ) :=
    (le_div_iff₀ h2log_pos).mp hs
  have hmul_nat_real : (s : ℝ) * (2 * (Nat.log 2 N : ℝ)) ≤ (N : ℝ) :=
    le_trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le zero_le_two)
        (Nat.cast_nonneg s))
      hmul_real
  have hmul_nat : s * (2 * Nat.log 2 N) ≤ N := by
    exact_mod_cast hmul_nat_real
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * Nat.log 2 N)).mpr hmul_nat

/-- Every witness to `HardTruthTable N x` (for `2 ≤ N`) avoids all circuits over
`Boolean.signature` of size at most Korten's real-logarithm cutoff `N / (2 * Real.logb 2 N)`. -/
theorem HardTruthTable.not_computedByCircuitOfSize_of_le_real_logb {N s : ℕ} {x : List Bool}
    (hN : 2 ≤ N) (hx : HardTruthTable N x)
    (hs : (s : ℝ) ≤ (N : ℝ) / (2 * Real.logb 2 (N : ℝ))) :
    ¬ComputedByCircuitOfSize x s :=
  fun h => hx.2 (h.mono (le_hardTruthTableThreshold_of_le_real_logb hN hs))

/-- Every witness to `HardTruthTable N x` (for `2 ≤ N`) satisfies Korten's exact source condition
([Korten, Section 3.1, Definitions 4–5][Korten2021]): no constant-free De Morgan circuit over
`{∧, ∨, ¬}` (`DeMorgan.signature`) of size at most `N / (2 * Real.logb 2 N)` computes `x` on
`0, …, N - 1`. -/
theorem HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb {N : ℕ} {x : List Bool}
    (hN : 2 ≤ N) (hx : HardTruthTable N x) :
    ¬∃ c : Circuit DeMorgan.signature (Nat.clog 2 x.length) 1,
      (c.size : ℝ) ≤ (N : ℝ) / (2 * Real.logb 2 (N : ℝ)) ∧
      ∀ i : Fin x.length,
        c.eval DeMorgan.interpretation (BitString.indexBits i) 0 = x[i.val] := by
  rintro ⟨c, hsize, heval⟩
  refine hx.not_computedByCircuitOfSize_of_le_real_logb hN hsize
    ⟨c.mapOp DeMorgan.toBoolean, by rw [Circuit.size_mapOp], fun i => ?_⟩
  rw [Circuit.eval_mapOp (I := DeMorgan.interpretation)]
  exact heval i

/-- Admitted large-length instances (`256 ≤ N`) for `HardTruthTableSearch`, matching the
sufficiently-large-`N` regime of [Korten, Section 3.1, Theorem 1][Korten2021]. -/
abbrev HardTruthTableInstance : Type := {N : ℕ // 256 ≤ N}

/-- Unary `1 ^ N` encoding of admitted `HardTruthTableInstance` lengths. -/
def encHardTruthTable : HardTruthTableInstance ↪ List Bool where
  toFun N := encUnary N.val
  inj' _ _ h := Subtype.val_injective (encUnary.injective h)

@[fun_prop]
theorem computableInPolyTime_HardTruthTableInstance_val :
    ComputableInPolyTime (Subtype.val : HardTruthTableInstance → ℕ)
      encHardTruthTable encUnary :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The **Hard Truth Table** total search problem on admitted lengths `256 ≤ N`
([Korten, Section 3.1, Definition 5 and Theorem 1][Korten2021]). -/
def HardTruthTableSearch : HardTruthTableInstance → List Bool → Prop :=
  fun N => HardTruthTable N.val

/-! ### Compact fixed-width De Morgan circuit coding -/

/-- Bit width of a wire index in a circuit on `n` inputs with `s` gates: `⌈log₂ (n + s)⌉`. -/
private def wireBits (n s : ℕ) : ℕ :=
  Nat.clog 2 (n + s)

/-- Bit width of one gate record: `3` bits for the De Morgan operation and `2 * wireBits n s`
bits for its up to two input wire indices. -/
private def gateWidth (n s : ℕ) : ℕ :=
  3 + 2 * wireBits n s

/-- Total bit length of the compact fixed-width encoding of a size-`s` De Morgan circuit on `n`
inputs (`s` gate records plus one output wire index). -/
private def compactCodeLen (n s : ℕ) : ℕ :=
  s * gateWidth n s + wireBits n s

private def decodeOp (p : Bool × (Bool × Bool)) : Op :=
  match p with
  | (false, false, false) => .const false
  | (true, false, false) => .const true
  | (false, true, false) => .not
  | (true, true, false) => .and
  | (false, false, true) => .or
  | _ => .const false

private def encodeOpBits : Op → List Bool
  | .const false => [false, false, false]
  | .const true => [true, false, false]
  | .not => [false, true, false]
  | .and => [true, true, false]
  | .or => [false, false, true]

private theorem decodeOp_encodeOpBits (op : Op) :
    decodeOp ((encodeOpBits op).getD 0 false,
      ((encodeOpBits op).getD 1 false, (encodeOpBits op).getD 2 false)) = op := by
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

private def gateInputs (op : Op) (a b : ℕ) : List ℕ :=
  if op == .not then [a]
  else if op == .and || op == .or then [a, b]
  else []

private theorem length_gateInputs (op : Op) (a b : ℕ) :
    (gateInputs op a b).length = signature.Arity op := by
  cases op with
  | const _ => rfl
  | not => rfl
  | and => rfl
  | or => rfl

private theorem mem_gateInputs_lt {op : Op} {a b m : ℕ} (ha : a < m) (hb : b < m) :
    ∀ i ∈ gateInputs op a b, i < m := by
  cases op with
  | const _ => simp [gateInputs]
  | not => simpa [gateInputs] using ha
  | and =>
    intro i hi
    change i ∈ [a, b] at hi
    rw [List.mem_pair] at hi
    rcases hi with rfl | rfl <;> assumption
  | or =>
    intro i hi
    change i ∈ [a, b] at hi
    rw [List.mem_pair] at hi
    rcases hi with rfl | rfl <;> assumption

private def decodeCompactGate (n s : ℕ) (u : List Bool) (j : ℕ) : Op × List ℕ :=
  let w := wireBits n s
  let row := listRow (gateWidth n s) j u
  let op := decodeOp (row.getD 0 false, (row.getD 1 false, row.getD 2 false))
  let rawA := binaryValue ((row.drop 3).take w)
  let rawB := binaryValue ((row.drop (3 + w)).take w)
  let a := if rawA < n + j then rawA else 0
  let b := if rawB < n + j then rawB else 0
  (op, gateInputs op a b)

private def compactGates (n s : ℕ) (u : List Bool) : List (Op × List ℕ) :=
  (List.range s).map (decodeCompactGate n s u)

private def compactOutput (n s : ℕ) (u : List Bool) : ℕ :=
  let w := wireBits n s
  let rawOut := binaryValue ((u.drop (s * gateWidth n s)).take w)
  if rawOut < n + s then rawOut else 0

/-- Decode a compact fixed-width circuit description `u` and evaluate its `N`-bit truth table. -/
private def compactTruthTable (N s : ℕ) (u : List Bool) : List Bool :=
  let n := Nat.clog 2 N
  let gates := compactGates n s u
  let out := compactOutput n s u
  (List.range N).map fun i => evalOutput (lowBits n i) gates out

private theorem length_compactTruthTable (N s : ℕ) (u : List Bool) :
    (compactTruthTable N s u).length = N := by
  simp [compactTruthTable]

/-! ### Exact equivalence between `ComputedByCircuitOfSize` and `compactTruthTable` -/

private theorem lowBits_eq_ofFn_indexBits {N : ℕ} (i : Fin N) :
    lowBits (Nat.clog 2 N) i.val = List.ofFn (BitString.indexBits i) := by
  simpa only [BitString.indexBits, Fin.val_castLE] using
    lowBits_eq_ofFn_equivFin_symm (Nat.clog 2 N) (Fin.castLE (Nat.le_pow_clog one_lt_two N) i)

/-- Every compact bit string `u` decodes to a genuine De Morgan circuit of size `s` on `n > 0`
inputs. -/
private theorem computedByCircuitOfSize_compactTruthTable {N s : ℕ} (hN : 2 ≤ N) (u : List Bool) :
    ComputedByCircuitOfSize (compactTruthTable N s u) s := by
  rw [computedByCircuitOfSize_iff_of_length (length_compactTruthTable N s u)]
  let n := Nat.clog 2 N
  have hn : 0 < n := Nat.clog_pos one_lt_two (by omega)
  let gates := compactGates n s u
  let out := compactOutput n s u
  have hgates_len : gates.length = s := by simp [gates, compactGates]
  have hvalid_gates : Program.IsCodeFrom signature n 0 gates := by
    refine Program.isCodeFrom_of_getElem fun j hj => ?_
    have hget : gates[j] = decodeCompactGate n s u j := by
      simp [gates, compactGates]
    rw [hget]
    dsimp only [decodeCompactGate]
    refine ⟨length_gateInputs _ _ _, mem_gateInputs_lt ?_ ?_⟩ <;> split <;> omega
  have hout_lt : out < n + gates.length := by
    rw [hgates_len]
    dsimp only [out, compactOutput]
    split <;> omega
  have hsome : (Circuit.ofCode n 1 (gates, [out]) : Option (Circuit signature n 1)).isSome := by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨hvalid_gates, rfl, fun i hi => ?_⟩
    simp only [List.mem_singleton] at hi
    exact hi ▸ hout_lt
  let c : Circuit signature n 1 := (Circuit.ofCode n 1 (gates, [out])).get hsome
  have hc_code : c.code = (gates, [out]) := Circuit.code_of_ofCode_eq_some (Option.get_mem hsome)
  have hc_size : c.size = s := by
    rw [← Circuit.length_code_fst c, hc_code, hgates_len]
  have hc_out : (c.outputs 0).toNat = out := by
    have h2 : c.code.2 = [out] := congrArg Prod.snd hc_code
    simpa [Circuit.code] using congrArg (fun l => l.getD 0 0) h2
  refine ⟨c, hc_size.le, fun i => ?_⟩
  have hev := c.eval_eq_evalOutput (BitString.indexBits i) 0
  rw [← lowBits_eq_ofFn_indexBits i, hc_code, hc_out] at hev
  have hget : (compactTruthTable N s u)[i.val]'(by rw [length_compactTruthTable]; exact i.isLt) =
      evalOutput (lowBits n i.val) gates out := by
    simp [compactTruthTable, n, gates, out]
  exact hev.trans hget.symm

private def encodeCompactGate (w : ℕ) (g : Op × List ℕ) : List Bool :=
  encodeOpBits g.1 ++ binaryWord w (g.2.getD 0 0) ++ binaryWord w (g.2.getD 1 0)

private theorem length_encodeCompactGate {w : ℕ} {g : Op × List ℕ}
    (h0 : g.2.getD 0 0 < 2 ^ w) (h1 : g.2.getD 1 0 < 2 ^ w) :
    (encodeCompactGate w g).length = 3 + 2 * w := by
  have hop : (encodeOpBits g.1).length = 3 := by
    cases g.1 with
    | const b => cases b <;> rfl
    | not => rfl
    | and => rfl
    | or => rfl
  simp only [encodeCompactGate, List.length_append, hop, length_binaryWord h0, length_binaryWord h1]
  omega

private theorem gateInputs_eq_of_arity {g : Op × List ℕ} (har : g.2.length = signature.Arity g.1) :
    gateInputs g.1 (g.2.getD 0 0) (g.2.getD 1 0) = g.2 := by
  rcases g with ⟨op, ws⟩
  cases op with
  | const _ =>
    simp only [List.length_eq_zero_iff] at har
    subst har
    rfl
  | not =>
    rcases List.length_eq_one_iff.mp har with ⟨a, rfl⟩
    rfl
  | and =>
    rcases List.length_eq_two.mp har with ⟨a, b, rfl⟩
    rfl
  | or =>
    rcases List.length_eq_two.mp har with ⟨a, b, rfl⟩
    rfl

private theorem decodeCompactGate_encodeCompactGate {n s j : ℕ} {g : Op × List ℕ}
    (hn : 0 < n) (hj : j < s) (har : g.2.length = signature.Arity g.1)
    (hwires : ∀ i ∈ g.2, i < n + j) (u : List Bool)
    (hrow : listRow (gateWidth n s) j u = encodeCompactGate (wireBits n s) g) :
    decodeCompactGate n s u j = g := by
  let w := wireBits n s
  have hpow : n + s ≤ 2 ^ w := Nat.le_pow_clog one_lt_two (n + s)
  have h0_lt : g.2.getD 0 0 < n + j :=
    (List.getD_mem_or g.2 0 0).elim (hwires _) fun h0 => by rw [h0]; omega
  have h1_lt : g.2.getD 1 0 < n + j :=
    (List.getD_mem_or g.2 1 0).elim (hwires _) fun h0 => by rw [h0]; omega
  have h0_pow : g.2.getD 0 0 < 2 ^ w := lt_of_lt_of_le h0_lt (by omega)
  have h1_pow : g.2.getD 1 0 < 2 ^ w := lt_of_lt_of_le h1_lt (by omega)
  have hop_len : (encodeOpBits g.1).length = 3 := by
    cases g.1 with
    | const b => cases b <;> rfl
    | not => rfl
    | and => rfl
    | or => rfl
  have hA_len : (binaryWord w (g.2.getD 0 0)).length = w := length_binaryWord h0_pow
  have hB_len : (binaryWord w (g.2.getD 1 0)).length = w := length_binaryWord h1_pow
  dsimp only [decodeCompactGate]
  rw [hrow]
  have hop_eq :
      decodeOp ((encodeCompactGate w g).getD 0 false,
        ((encodeCompactGate w g).getD 1 false, (encodeCompactGate w g).getD 2 false)) = g.1 := by
    have hget (k : ℕ) (hk : k < 3) :
        (encodeCompactGate w g).getD k false = (encodeOpBits g.1).getD k false := by
      simp only [encodeCompactGate, List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (hop_len.symm ▸ hk)]
    rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide)]
    exact decodeOp_encodeOpBits g.1
  have hdrop3 : ((encodeCompactGate w g).drop 3).take w = binaryWord w (g.2.getD 0 0) := by
    simp only [encodeCompactGate, List.append_assoc]
    rw [List.drop_left' hop_len, List.take_left' hA_len]
  have hdrop3w : ((encodeCompactGate w g).drop (3 + w)).take w = binaryWord w (g.2.getD 1 0) := by
    simp only [encodeCompactGate]
    rw [List.drop_left' (by rw [List.length_append, hop_len, hA_len]),
      List.take_of_length_le hB_len.le]
  rw [hop_eq, hdrop3, hdrop3w, binaryValue_binaryWord, binaryValue_binaryWord]
  simp only [h0_lt, h1_lt, ↓reduceIte, gateInputs_eq_of_arity har]

/-- Every `N`-bit string (`2 ≤ N`) computed by a size-`s` De Morgan circuit is hit by
`compactTruthTable N s` on some bit string of length `compactCodeLen (Nat.clog 2 N) s`. -/
private theorem exists_compactTruthTable_eq {N s : ℕ} (hN : 2 ≤ N) {x : List Bool}
    (hx : x.length = N) (hcomp : ComputedByCircuitOfSize x s) :
    ∃ u : List Bool, u.length = compactCodeLen (Nat.clog 2 N) s ∧
      compactTruthTable N s u = x := by
  obtain ⟨c, hsize, heval⟩ := hcomp
  subst hx
  let n := Nat.clog 2 x.length
  have hn : 0 < n := Nat.clog_pos one_lt_two (by omega)
  let w := wireBits n s
  have hpow : n + s ≤ 2 ^ w := Nat.le_pow_clog one_lt_two (n + s)
  let padded : List (Op × List ℕ) :=
    c.code.1 ++ List.replicate (s - c.size) (.const false, [])
  have hpadded_len : padded.length = s := by
    have hcl : c.code.1.length = c.size := Circuit.length_code_fst c
    simp only [padded, List.length_append, hcl, List.length_replicate]
    omega
  have hc_isCode : Program.IsCodeFrom signature n 0 c.code.1 := by
    have := Circuit.isSome_ofCode_iff.mp (by simp : (Circuit.ofCode n 1 c.code).isSome)
    exact this.1
  have hpadded_isCode : Program.IsCodeFrom signature n 0 padded := by
    rw [Program.isCodeFrom_append]
    refine ⟨hc_isCode, Program.isCodeFrom_of_getElem fun j hj => ?_⟩
    simp [List.getElem_replicate]
  have hpadded_elem (j : ℕ) (hj : j < s) :
      padded[j].2.length = signature.Arity padded[j].1 ∧
        ∀ i ∈ padded[j].2, i < n + j := by
    simpa only [Nat.add_zero] using hpadded_isCode.getElem j (hpadded_len.symm ▸ hj)
  have hgate_len (g : Op × List ℕ) (hg : g ∈ padded) :
      (encodeCompactGate w g).length = gateWidth n s := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hjs : j < s := hpadded_len ▸ hj
    obtain ⟨_, hwires⟩ := hpadded_elem j hjs
    have hwires_pow : ∀ i ∈ padded[j].2, i < 2 ^ w := fun i hi =>
      lt_of_lt_of_le (hwires i hi) (by omega)
    exact length_encodeCompactGate
      ((List.getD_mem_or padded[j].2 0 0).elim (hwires_pow _) fun h0 => by rw [h0]; omega)
      ((List.getD_mem_or padded[j].2 1 0).elim (hwires_pow _) fun h0 => by rw [h0]; omega)
  let outWire : ℕ := (c.outputs 0).toNat
  have hout_lt_c : outWire < n + c.size := Wire.toNat_lt (c.outputs 0)
  have hout_lt_s : outWire < n + s := by omega
  have hout_pow : outWire < 2 ^ w := lt_of_lt_of_le hout_lt_s hpow
  let u : List Bool := padded.flatMap (encodeCompactGate w) ++ binaryWord w outWire
  have hflat_len : (padded.flatMap (encodeCompactGate w)).length = s * gateWidth n s := by
    rw [List.length_flatMap, List.map_congr_left hgate_len, List.map_const', List.sum_replicate,
      smul_eq_mul, hpadded_len]
  have hu_len : u.length = compactCodeLen n s := by
    simp only [u, List.length_append, hflat_len, length_binaryWord hout_pow, compactCodeLen, w]
  have hgates_eq : compactGates n s u = padded := by
    refine List.ext_getElem (by simp [compactGates, hpadded_len]) fun j hj _ => ?_
    have hjs : j < s := by simpa [compactGates] using hj
    simp only [compactGates, List.getElem_map, List.getElem_range]
    have hrow : listRow (gateWidth n s) j u = encodeCompactGate w padded[j] :=
      listRow_flatMap_append (encodeCompactGate w) padded hgate_len (binaryWord w outWire) j
        (hpadded_len.symm ▸ hjs)
    obtain ⟨har, hwires⟩ := hpadded_elem j hjs
    exact decodeCompactGate_encodeCompactGate hn hjs har hwires u hrow
  have hout_eq : compactOutput n s u = outWire := by
    dsimp only [compactOutput]
    rw [show u.drop (s * gateWidth n s) = binaryWord w outWire from
      List.drop_left' hflat_len,
      List.take_of_length_le (length_binaryWord hout_pow).le, binaryValue_binaryWord]
    simp only [hout_lt_s, ↓reduceIte]
  refine ⟨u, hu_len, List.ext_getElem (length_compactTruthTable x.length s u) fun i _ hi' => ?_⟩
  simp only [compactTruthTable, List.getElem_map, List.getElem_range]
  change evalOutput (lowBits n i) (compactGates n s u) (compactOutput n s u) = x[i]
  rw [hgates_eq, hout_eq]
  have htail :
      evalOutput (lowBits n i) padded outWire = evalOutput (lowBits n i) c.code.1 outWire := by
    dsimp only [evalOutput, padded]
    rw [evalCode_append, getD_evalCode_of_lt]
    rw [length_evalCode, length_lowBits, Circuit.length_code_fst]
    exact hout_lt_c
  rw [htail, lowBits_eq_ofFn_indexBits ⟨i, hi'⟩,
    ← c.eval_eq_evalOutput (BitString.indexBits ⟨i, hi'⟩) 0]
  exact heval ⟨i, hi'⟩

/-- Exact characterization of `ComputedByCircuitOfSize` via the compact truth-table generator. -/
private theorem computedByCircuitOfSize_iff_exists_compactTruthTable {N s : ℕ} (hN : 2 ≤ N)
    {x : List Bool} (hx : x.length = N) :
    ComputedByCircuitOfSize x s ↔
      ∃ u : List Bool, u.length = compactCodeLen (Nat.clog 2 N) s ∧
        compactTruthTable N s u = x := by
  constructor
  · exact exists_compactTruthTable_eq hN hx
  · rintro ⟨u, -, rfl⟩
    exact computedByCircuitOfSize_compactTruthTable hN u

/-! ### Stretching inequality for `N ≥ 256` -/

private theorem add_one_le_two_pow_sub_three {k : ℕ} (hk : 8 ≤ k) : k + 1 ≤ 2 ^ (k - 3) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ]
    omega

private theorem two_mul_mul_pred_le_two_pow {k : ℕ} (hk : 8 ≤ k) : 2 * k * (k - 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h4 : 4 * k ≤ 2 ^ k := by
      have h1 := add_one_le_two_pow_sub_three hk
      have h2 : 8 * 2 ^ (k - 3) = 2 ^ k := by
        calc 8 * 2 ^ (k - 3) = 2 ^ 3 * 2 ^ (k - 3) := by norm_num
          _ = 2 ^ (3 + (k - 3)) := (pow_add 2 3 (k - 3)).symm
          _ = 2 ^ k := by congr 1; omega
      omega
    rw [pow_succ, show k + 1 - 1 = k by omega]
    have hexp : 2 * (k + 1) * k = 2 * k * (k - 1) + 4 * k := by
      zify [show 1 ≤ k by omega]
      ring
    omega

/-- **Stretching bound** ([Korten, Section 3.1, Theorem 1][Korten2021]): for every `N ≥ 256`, the
compact De Morgan circuit encoding at threshold `s = N / (2 * Nat.log 2 N)` uses strictly fewer
than `N` bits. -/
private theorem compactCodeLen_lt_self {N : ℕ} (hN : 256 ≤ N) :
    compactCodeLen (Nat.clog 2 N) (hardTruthTableThreshold N) < N := by
  set k := Nat.log 2 N
  have hk : 8 ≤ k := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by norm_num; exact hN)
  have hpow_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  set n := Nat.clog 2 N
  set s := hardTruthTableThreshold N
  have hn_le : n ≤ k + 1 := Nat.clog_le_of_le_pow hlt_pow.le
  have h2ks : 2 * k * s ≤ N := Nat.mul_div_le N (2 * k)
  have hs_lt : s < 2 ^ (k - 3) := by
    have h16 : 16 * s < 16 * 2 ^ (k - 3) := by
      have hpow16 : 16 * 2 ^ (k - 3) = 2 ^ (k + 1) := by
        calc 16 * 2 ^ (k - 3) = 2 ^ 4 * 2 ^ (k - 3) := by norm_num
          _ = 2 ^ (4 + (k - 3)) := (pow_add 2 4 (k - 3)).symm
          _ = 2 ^ (k + 1) := by congr 1; omega
      calc 16 * s ≤ 2 * k * s := Nat.mul_le_mul_right s (by omega)
        _ ≤ N := h2ks
        _ < 2 ^ (k + 1) := hlt_pow
        _ = 16 * 2 ^ (k - 3) := hpow16.symm
    omega
  have hns_le : n + s ≤ 2 ^ (k - 2) := by
    have h1 := add_one_le_two_pow_sub_three hk
    rw [show k - 2 = (k - 3) + 1 by omega, pow_succ]
    omega
  have hw_le : wireBits n s ≤ k - 2 := Nat.clog_le_of_le_pow hns_le
  have hk_lt_s : k - 1 ≤ s := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr ?_
    rw [Nat.mul_comm]
    exact (two_mul_mul_pred_le_two_pow hk).trans hpow_le
  dsimp only [compactCodeLen, gateWidth]
  have hmul : s * (3 + 2 * wireBits n s) ≤ s * (2 * k - 1) :=
    Nat.mul_le_mul_left s (by omega)
  have h2ks' : s * (2 * k - 1) + s = 2 * k * s := by
    zify [show 1 ≤ 2 * k by omega]
    ring
  omega

/-! ### Polynomial-time certification -/

private theorem computableInPolyTime_hardTruthTableThreshold :
    ComputableInPolyTime hardTruthTableThreshold encUnary encUnary := by
  unfold hardTruthTableThreshold
  fun_prop

private theorem computableInPolyTime_wireBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => wireBits p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold wireBits
  fun_prop

private theorem computableInPolyTime_gateWidth :
    ComputableInPolyTime (fun p : ℕ × ℕ => gateWidth p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold gateWidth wireBits
  fun_prop

private theorem computableInPolyTime_compactCodeLen :
    ComputableInPolyTime (fun p : ℕ × ℕ => compactCodeLen p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold compactCodeLen gateWidth wireBits
  fun_prop

private theorem computableInPolyTime_decodeOp :
    ComputableInPolyTime decodeOp (encPair encBool (encPair encBool encBool)) encOp :=
  of_finite decodeOp

private theorem computableInPolyTime_gateInputs :
    ComputableInPolyTime (fun p : Op × (ℕ × ℕ) => gateInputs p.1 p.2.1 p.2.2)
      (encPair encOp (encPair encNat encNat)) (encList encNat) := by
  unfold gateInputs
  have hOpEq (op : Op) :
      ComputableInPolyTime (fun p : Op × (ℕ × ℕ) => p.1 == op)
        (encPair encOp (encPair encNat encNat)) encBool :=
    (of_finite fun x : Op => x == op).comp (fst encOp (encPair encNat encNat))
  have ha : ComputableInPolyTime (fun p : Op × (ℕ × ℕ) => p.2.1)
      (encPair encOp (encPair encNat encNat)) encNat :=
    (fst encNat encNat).comp (snd encOp (encPair encNat encNat))
  have hb : ComputableInPolyTime (fun p : Op × (ℕ × ℕ) => p.2.2)
      (encPair encOp (encPair encNat encNat)) encNat :=
    (snd encNat encNat).comp (snd encOp (encPair encNat encNat))
  have h1 : ComputableInPolyTime (fun p : Op × (ℕ × ℕ) => [p.2.1])
      (encPair encOp (encPair encNat encNat)) (encList encNat) := by
    fun_prop
  have h2 : ComputableInPolyTime (fun p : Op × (ℕ × ℕ) => [p.2.1, p.2.2])
      (encPair encOp (encPair encNat encNat)) (encList encNat) := by
    fun_prop
  have hor : ComputableInPolyTime (fun p : Op × (ℕ × ℕ) => (p.1 == .and) || (p.1 == .or))
      (encPair encOp (encPair encNat encNat)) encBool :=
    (of_finite fun x : Op => (x == .and) || (x == .or)).comp (fst encOp (encPair encNat encNat))
  exact (hOpEq .not).ite h1 (hor.ite h2 (const []))

private theorem computableInPolyTime_decodeCompactGate :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ => decodeCompactGate p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encGate := by
  let encP := encPair (encPair (encPair encUnary encUnary) encBits) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.1.1) encP encUnary := by
    fun_prop
  have hs : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.1.2) encP encUnary := by
    fun_prop
  have hu : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.2) encP encBits := by
    fun_prop
  have hj : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.2) encP encUnary := by
    fun_prop
  have hw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => wireBits p.1.1.1 p.1.1.2)
      encP encUnary := computableInPolyTime_wireBits.comp (hn.prod hs)
  have hgw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => gateWidth p.1.1.1 p.1.1.2)
      encP encUnary := computableInPolyTime_gateWidth.comp (hn.prod hs)
  have hrow : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ => listRow (gateWidth p.1.1.1 p.1.1.2) p.2 p.1.2)
      encP encBits := bitsRowWithInput hgw hj hu
  have hbit (k : ℕ) : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
        (listRow (gateWidth p.1.1.1 p.1.1.2) p.2 p.1.2).getD k false) encP encBool := by
    fun_prop
  have hop : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
        decodeOp ((listRow (gateWidth p.1.1.1 p.1.1.2) p.2 p.1.2).getD 0 false,
          ((listRow (gateWidth p.1.1.1 p.1.1.2) p.2 p.1.2).getD 1 false,
            (listRow (gateWidth p.1.1.1 p.1.1.2) p.2 p.1.2).getD 2 false))) encP encOp :=
    computableInPolyTime_decodeOp.comp ((hbit 0).prod ((hbit 1).prod (hbit 2)))
  have hrawA : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
        binaryValue (((listRow (gateWidth p.1.1.1 p.1.1.2) p.2 p.1.2).drop 3).take
          (wireBits p.1.1.1 p.1.1.2))) encP encNat :=
    bitsBinaryValue.comp (bitsTakeWithInput (bitsDropWithInput hrow (const 3)) hw)
  have hrawB : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
        binaryValue (((listRow (gateWidth p.1.1.1 p.1.1.2) p.2 p.1.2).drop
          (3 + wireBits p.1.1.1 p.1.1.2)).take (wireBits p.1.1.1 p.1.1.2))) encP encNat :=
    bitsBinaryValue.comp (bitsTakeWithInput (bitsDropWithInput hrow (by fun_prop)) hw)
  have hlim : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.1.1 + p.2)
      encP encNat := unary_to_binary.comp (by fun_prop)
  have ha : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
        let r := binaryValue (((listRow (gateWidth p.1.1.1 p.1.1.2) p.2 p.1.2).drop 3).take
          (wireBits p.1.1.1 p.1.1.2))
        if r < p.1.1.1 + p.2 then r else 0) encP encNat := by
    simpa only [decide_eq_true_eq] using (binary_lt' hrawA hlim).ite hrawA (const 0)
  have hb : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
        let r := binaryValue (((listRow (gateWidth p.1.1.1 p.1.1.2) p.2 p.1.2).drop
          (3 + wireBits p.1.1.1 p.1.1.2)).take (wireBits p.1.1.1 p.1.1.2))
        if r < p.1.1.1 + p.2 then r else 0) encP encNat := by
    simpa only [decide_eq_true_eq] using (binary_lt' hrawB hlim).ite hrawB (const 0)
  have hws : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ => (decodeCompactGate p.1.1.1 p.1.1.2 p.1.2 p.2).2)
      encP (encList encNat) :=
    computableInPolyTime_gateInputs.comp (hop.prod (ha.prod hb))
  exact hop.prod hws

private theorem computableInPolyTime_compactGates :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => compactGates p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList encGate) := by
  unfold compactGates
  exact mapWithInput (range.comp ((snd encUnary encUnary).comp (fst _ _)))
    computableInPolyTime_decodeCompactGate

private theorem computableInPolyTime_compactOutput :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => compactOutput p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encNat := by
  let encP := encPair (encPair encUnary encUnary) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1) encP encUnary := by
    fun_prop
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2) encP encUnary := by
    fun_prop
  have hu : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2) encP encBits := by
    fun_prop
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => wireBits p.1.1 p.1.2)
      encP encUnary := computableInPolyTime_wireBits.comp (hn.prod hs)
  have hgw : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => gateWidth p.1.1 p.1.2)
      encP encUnary := computableInPolyTime_gateWidth.comp (hn.prod hs)
  have hraw : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        binaryValue ((p.2.drop (p.1.2 * gateWidth p.1.1 p.1.2)).take (wireBits p.1.1 p.1.2)))
      encP encNat :=
    bitsBinaryValue.comp (bitsTakeWithInput (bitsDropWithInput hu (by fun_prop)) hw)
  have hlim : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1 + p.1.2)
      encP encNat := unary_to_binary.comp (by fun_prop)
  simpa only [compactOutput, decide_eq_true_eq] using (binary_lt' hraw hlim).ite hraw (const 0)

private theorem computableInPolyTime_compactTruthTable_raw :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => compactTruthTable p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
  have hN : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1)
      (encPair (encPair encUnary encUnary) encBits) encUnary :=
    (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encBits)
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2)
      (encPair (encPair encUnary encUnary) encBits) encUnary :=
    (snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encBits)
  have hu : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2)
      (encPair (encPair encUnary encUnary) encBits) encBits :=
    snd (encPair encUnary encUnary) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => Nat.clog 2 p.1.1)
      (encPair (encPair encUnary encUnary) encBits) encUnary :=
    (unary_clog_const 2).comp hN
  have harg := (hn.prod hs).prod hu
  have hgates := computableInPolyTime_compactGates.comp harg
  have hout := computableInPolyTime_compactOutput.comp harg
  have heval : ComputableInPolyTime
      (fun r : List Bool × (List (Op × List ℕ) × ℕ) => evalOutput r.1 r.2.1 r.2.2)
      (encPair encBits (encPair (encList encGate) encNat)) encBool :=
    computableInPolyTime_evalOutput (fst encBits _)
      ((fst (encList encGate) encNat).comp (snd encBits _))
      ((snd (encList encGate) encNat).comp (snd encBits _))
  have hfst := fst (encPair (encPair encUnary encUnary) encBits) encUnary
  have hi := unary_to_binary.comp (snd (encPair (encPair encUnary encUnary) encBits) encUnary)
  have hstep :=
    heval.comp ((bitsLow (hn.comp hfst) hi).prod ((hgates.comp hfst).prod (hout.comp hfst)))
  have hstep' : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
        evalOutput (lowBits (Nat.clog 2 q.1.1.1) q.2)
          (compactGates (Nat.clog 2 q.1.1.1) q.1.1.2 q.1.2)
          (compactOutput (Nat.clog 2 q.1.1.1) q.1.1.2 q.1.2))
      (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encBool :=
    hstep.of_enc_eq fun _ => rfl
  have hmap := mapToBitsWithInput
    (f := fun (p : (ℕ × ℕ) × List Bool) (i : ℕ) =>
      evalOutput (lowBits (Nat.clog 2 p.1.1) i)
        (compactGates (Nat.clog 2 p.1.1) p.1.2 p.2)
        (compactOutput (Nat.clog 2 p.1.1) p.1.2 p.2))
    (range.comp hN) hstep'
  exact hmap.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_compactTruthTable :
    ComputableInPolyTime
      (fun p : HardTruthTableInstance × List Bool =>
        compactTruthTable p.1.val (hardTruthTableThreshold p.1.val) p.2)
      (encPair encHardTruthTable encBits) encBits := by
  have hN : ComputableInPolyTime (fun p : HardTruthTableInstance × List Bool => p.1.val)
      (encPair encHardTruthTable encBits) encUnary :=
    computableInPolyTime_HardTruthTableInstance_val.comp (fst encHardTruthTable encBits)
  have hs : ComputableInPolyTime
      (fun p : HardTruthTableInstance × List Bool => hardTruthTableThreshold p.1.val)
      (encPair encHardTruthTable encBits) encUnary :=
    computableInPolyTime_hardTruthTableThreshold.comp hN
  exact computableInPolyTime_compactTruthTable_raw.comp
    ((hN.prod hs).prod (snd encHardTruthTable encBits))

/-! ### Main results: totality, `TFΣ₂^P`, and Korten Section 3.1 Theorem 1 (`APEPP`) -/

private def httInputLen (N : HardTruthTableInstance) : ℕ :=
  compactCodeLen (Nat.clog 2 N.val) (hardTruthTableThreshold N.val)

private def httFamily (p : HardTruthTableInstance × List Bool) : List Bool :=
  compactTruthTable p.1.val (hardTruthTableThreshold p.1.val) p.2

private theorem computableInPolyTime_httInputLen :
    ComputableInPolyTime httInputLen encHardTruthTable encUnary := by
  unfold httInputLen
  exact computableInPolyTime_compactCodeLen.comp
    (((unary_clog_const 2).comp computableInPolyTime_HardTruthTableInstance_val).prod
      (computableInPolyTime_hardTruthTableThreshold.comp
        computableInPolyTime_HardTruthTableInstance_val))

/-- On admitted lengths (`256 ≤ N`), `HardTruthTableSearch` coincides identically with `avoidRel`
of the compact polynomial-time stretching truth-table generator. -/
private theorem HardTruthTableSearch_eq_avoidRel :
    HardTruthTableSearch = avoidRel httInputLen Subtype.val httFamily := by
  funext N x
  apply propext
  constructor
  · rintro ⟨hlen, hnot⟩
    refine ⟨hlen, fun u hu heq => hnot ?_⟩
    exact (computedByCircuitOfSize_iff_exists_compactTruthTable (by omega : 2 ≤ N.val) hlen).mpr
      ⟨u, hu, heq⟩
  · rintro ⟨hlen, havoid⟩
    refine ⟨hlen, fun hcomp => ?_⟩
    obtain ⟨u, hu, heq⟩ :=
      (computedByCircuitOfSize_iff_exists_compactTruthTable (by omega : 2 ≤ N.val) hlen).mp hcomp
    exact havoid u hu heq

/-- Every admitted length `256 ≤ N` admits a hard truth table. -/
theorem isTotalSearch_HardTruthTableSearch : IsTotalSearch HardTruthTableSearch := by
  rw [HardTruthTableSearch_eq_avoidRel]
  exact isTotalSearch_avoidRel fun N => compactCodeLen_lt_self N.property

/-- `HardTruthTableSearch` belongs to `TFΣ₂^P`. -/
theorem HardTruthTableSearch_mem_TFSigma2P :
    HardTruthTableSearch ∈ TFSigma2P encHardTruthTable := by
  rw [HardTruthTableSearch_eq_avoidRel]
  exact avoidRel_mem_TFSigma2P computableInPolyTime_httInputLen
    computableInPolyTime_HardTruthTableInstance_val
    computableInPolyTime_compactTruthTable
    fun N => compactCodeLen_lt_self N.property

/-- **Theorem 1 of [Korten, Section 3.1][Korten2021]**: `Hard Truth Table` reduces in polynomial
time to `RangeAvoidance` (preserving hard truth-table witnesses identically). -/
theorem HardTruthTableSearch_searchReducible_RangeAvoidance :
    SearchReducible encHardTruthTable encRangeAvoidance HardTruthTableSearch RangeAvoidance := by
  rw [HardTruthTableSearch_eq_avoidRel]
  exact avoidRel_searchReducible_RangeAvoidance computableInPolyTime_httInputLen
    computableInPolyTime_HardTruthTableInstance_val
    computableInPolyTime_compactTruthTable
    (fun N => compactCodeLen_lt_self N.property)
    fun N _ _ => length_compactTruthTable N.val _ _

/-- **Theorem 1 of [Korten, Section 3.1][Korten2021]**: `Hard Truth Table` belongs to `APEPP`. -/
theorem HardTruthTableSearch_mem_APEPP :
    HardTruthTableSearch ∈ APEPP encHardTruthTable :=
  HardTruthTableSearch_searchReducible_RangeAvoidance

end Cslib.Complexity
