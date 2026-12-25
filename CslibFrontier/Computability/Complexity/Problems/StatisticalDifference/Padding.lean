/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Reducible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Circuit.Boolean.WordConstant.PolyTime
import CslibFrontier.Probability.StatisticalDistance.Pushforward
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Padding and distance for general-arity Statistical Difference

`Cslib.Complexity.SDInstance` and `Cslib.Complexity.StatisticalDifference` (in
`Problems.StatisticalDifference`) require the two De Morgan circuits to share a common input count
and a common output count, and `Problems.StatisticalDifference.PolyTime` already proves
polynomial-time polarization on `encSDInstance` (`SDInstance.exists_computableInPolyTime_polarize`,
`SDInstance.exists_computableInPolyTime_polarize_length`).

This module extends that interface to pairs of De Morgan circuits with arbitrary, independent input
and output counts (`BooleanSampler`, `GeneralSDInstance`, `GeneralStatisticalDifference`), read as
samplers of distributions on `List Bool`. It adds:

* **Distance-preserving padding (`BooleanSampler.pad`, `GeneralSDInstance.pad`):** Given target
  bounds `N ≥ s.inputs` and `M ≥ s.outputs`, extra inputs are ignored through a prefix wiring, and
  outputs are padded to length `M + 1` by appending a single `true` sentinel followed by
  `M - s.outputs` copies of `false` (via `wordConstCircuit`). When two circuits have distinct
  output counts `m₀ ≠ m₁`, their output distributions on `List Bool` are supported on disjoint
  lengths and sit at statistical distance `1` (`GeneralSDInstance.distance_eq_one_of_outputs_ne`).
  Plain `false`-padding would collapse `[]` onto `[false]`; the `true` sentinel makes the embedding
  injective on all words of length at most `M`, so `x.pad.distance = x.distance` holds for every
  pair of circuits, including zero-input, zero-output, and mismatched-arity pairs
  (`GeneralSDInstance.distance_pad`).
* **Polynomial-time equivalence and polarization:** Padding is polynomial-time
  (`GeneralSDInstance.computableInPolyTime_pad`), giving bidirectional polynomial-time reductions
  between `GeneralStatisticalDifference α β` and `StatisticalDifference α β` for all `α, β : ℝ`,
  and polynomial-time polarization of `GeneralSDInstance` to error `2 ^ (-(|x| + 1))` (and to error
  `2 ^ (-(k + 1))` for unary `k`) whenever `0 ≤ β < α ^ 2` and `0 ≤ α ≤ 1`, matching the domain
  hypotheses of `SDInstance.exists_polarize` (after [SahaiVadhan2003]).

This module is an independent library formulation of the padding layout for `List Bool` semantics
rather than copied from a specific passage of [SahaiVadhan2003].

## Main definitions

* `Cslib.Complexity.BooleanSampler`, `Cslib.Complexity.encBooleanSampler`: a De Morgan circuit
  bundled with its input and output counts, with `BooleanSampler.outputDist` and
  `BooleanSampler.pad`.
* `Cslib.Complexity.GeneralSDInstance`, `Cslib.Complexity.encGeneralSDInstance`: a pair of
  arbitrary-arity De Morgan samplers, with `GeneralSDInstance.distance`,
  `GeneralSDInstance.ofSDInstance`, and `GeneralSDInstance.pad`.
* `Cslib.Complexity.GeneralStatisticalDifference`: the promise problem `SD^{α,β}` on
  `GeneralSDInstance`.

## Main results

* `Cslib.Complexity.BooleanSampler.eval_pad`, `Cslib.Complexity.BooleanSampler.outputDist_pad`:
  pointwise and distributional semantics of sentinel padding.
* `Cslib.Complexity.GeneralSDInstance.closeTo_iff_distance_le`,
  `Cslib.Complexity.GeneralSDInstance.distance_eq_one_of_outputs_ne`,
  `Cslib.Complexity.GeneralSDInstance.distance_mk_same_outputs`,
  `Cslib.Complexity.GeneralSDInstance.distance_ofSDInstance`: characterization of `List Bool`
  statistical distance on general pairs.
* `Cslib.Complexity.GeneralSDInstance.distance_pad`,
  `Cslib.Complexity.GeneralSDInstance.computableInPolyTime_pad`: padding preserves statistical
  distance and runs in polynomial time.
* `Cslib.Complexity.GeneralStatisticalDifference.polyTimeReducible_statisticalDifference`,
  `Cslib.Complexity.StatisticalDifference.polyTimeReducible_generalStatisticalDifference`,
  `Cslib.Complexity.GeneralStatisticalDifference.mem_PromiseReducibleToSD`: polynomial-time
  interreducibility with `StatisticalDifference` and membership in `PromiseReducibleToSD`.
* `Cslib.Complexity.GeneralSDInstance.exists_computableInPolyTime_polarize_unary`,
  `Cslib.Complexity.GeneralSDInstance.exists_computableInPolyTime_polarize_length`: polynomial-time
  polarization of general-arity instances.

## References

* [A. Sahai, S. Vadhan, *A Complete Problem for Statistical Zero Knowledge*][SahaiVadhan2003]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open scoped ENNReal Cslib.Probability.PMF

/-! ### Arbitrary-arity De Morgan circuit samplers -/

/-- A De Morgan circuit bundled with its input and output counts, read as a sampler of a
distribution over `List Bool` on uniformly random inputs. -/
structure BooleanSampler where
  /-- The number of input wires. -/
  inputs : ℕ
  /-- The number of output wires. -/
  outputs : ℕ
  /-- The underlying De Morgan circuit. -/
  circuit : Circuit signature inputs outputs

/-- Encode a `BooleanSampler` as its input count in unary (framed), its output count in unary
(framed), and the binary code `encCode` of its circuit. -/
enc_structure encBooleanSampler : BooleanSampler where
  inputs : encUnary,
  outputs : encUnary,
  circuit : (fun c : Circuit signature inputs outputs => encCode c.code)
    using (fun {_ _} h => Circuit.code_injective (encCode.injective h))

namespace BooleanSampler

/-- The output distribution of `s` on `List Bool` when fed a uniformly random input. -/
@[expose] noncomputable def outputDist (s : BooleanSampler) : PMF (List Bool) :=
  (s.circuit.outputDist interpretation).map List.ofFn

/-- Every word in the support of `s.outputDist` has length `s.outputs`. -/
private theorem length_of_mem_support_outputDist {s : BooleanSampler} {w : List Bool}
    (hw : w ∈ s.outputDist.support) : w.length = s.outputs := by
  obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  exact List.length_ofFn

/-- Extract the circuit code of a polynomial-time computed `BooleanSampler` under `encCode`. -/
private theorem computableInPolyTime_code {α : Type} {enc : α ↪ List Bool}
    {s : α → BooleanSampler} (hs : ComputableInPolyTime s enc encBooleanSampler) :
    ComputableInPolyTime (fun a => (s a).circuit.code) enc encCode :=
  (encBooleanSampler_circuit_polyTime hs).of_enc_eq fun _ => rfl

/-- Pad a sampler with `s.inputs ≤ N` and `s.outputs ≤ M` to a De Morgan circuit on `N` inputs and
`M + 1` outputs: ignore inputs from `s.inputs` onward, and append a `true` sentinel followed by
`M - s.outputs` copies of `false`. -/
def pad (s : BooleanSampler) {N M : ℕ} (hN : s.inputs ≤ N) (hM : s.outputs ≤ M) :
    Circuit signature N (M + 1) :=
  let widened := s.circuit.comp (Circuit.wiring signature (Fin.castLE hN))
  let tail := wordConstCircuit N (fun i : Fin (M + 1 - s.outputs) => (1 : ℕ).testBit i.val)
  let app := widened.append tail
  ⟨app.program, fun i => app.outputs (Fin.cast (by omega) i)⟩

/-- Bit `k` of `1` is `true` exactly at `k = 0`. -/
private theorem one_testBit (k : ℕ) : (1 : ℕ).testBit k = decide (k = 0) := by
  simpa [eq_comm] using @Nat.testBit_two_pow 0 k

/-- Evaluating `s.pad hN hM` on `x` runs `s.circuit` on the first `s.inputs` bits of `x` and appends
`true` followed by trailing `false` bits up to length `M + 1`. -/
theorem eval_pad (s : BooleanSampler) {N M : ℕ} (hN : s.inputs ≤ N) (hM : s.outputs ≤ M)
    (x : BitString N) :
    (s.pad hN hM).eval interpretation x =
      BitString.ofList (M + 1)
        (List.ofFn (s.circuit.eval interpretation (x ∘ Fin.castLE hN)) ++ [true]) := by
  funext i
  let widened := s.circuit.comp (Circuit.wiring signature (Fin.castLE hN))
  let tail := wordConstCircuit N (fun j : Fin (M + 1 - s.outputs) => (1 : ℕ).testBit j.val)
  have hlen : M + 1 = s.outputs + (M + 1 - s.outputs) := by omega
  have hcast : (s.pad hN hM).eval interpretation x i =
      (widened.append tail).eval interpretation x (Fin.cast hlen i) := rfl
  rw [hcast, Circuit.eval_append, BitString.ofList]
  by_cases hi : i.val < s.outputs
  · have hidx : Fin.cast hlen i = Fin.castAdd (M + 1 - s.outputs) ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hidx, Fin.append_left, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa only [List.length_ofFn] using hi)]
    simp only [widened, Circuit.eval_comp, Circuit.eval_wiring, List.getElem?_ofFn, hi, ↓reduceDIte,
      Option.getD_some]
  · have hsub : i.val - s.outputs < M + 1 - s.outputs := by omega
    have hidx : Fin.cast hlen i = Fin.natAdd s.outputs ⟨i.val - s.outputs, hsub⟩ :=
      Fin.ext (by
        dsimp only [Fin.val_cast, Fin.val_natAdd]
        omega)
    rw [hidx, Fin.append_right, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simpa only [List.length_ofFn] using Nat.le_of_not_lt hi),
      List.length_ofFn]
    simp only [tail, eval_wordConstCircuit, one_testBit]
    rcases eq_or_ne (i.val - s.outputs) 0 with h0 | h0 <;> simp [h0]

/-- The output distribution of `s.pad hN hM` is `s.outputDist` pushed forward by sentinel padding
`w ↦ BitString.ofList (M + 1) (w ++ [true])`. -/
theorem outputDist_pad (s : BooleanSampler) {N M : ℕ} (hN : s.inputs ≤ N) (hM : s.outputs ≤ M) :
    (s.pad hN hM).outputDist interpretation =
      s.outputDist.map (fun w => BitString.ofList (M + 1) (w ++ [true])) := by
  have hres : (PMF.uniformOfFintype (Fin N → Bool)).map (fun x => x ∘ Fin.castLE hN) =
      PMF.uniformOfFintype (Fin s.inputs → Bool) :=
    Probability.PMF.uniformOfFintype_pi_map_comp_embedding ⟨Fin.castLE hN, Fin.castLE_injective hN⟩
  rw [Circuit.outputDist, outputDist, Circuit.outputDist, PMF.map_comp, PMF.map_comp,
    ← hres, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext (s.eval_pad hN hM))

/-- Exact raw code of `s.pad hN hM` in terms of `compCode`, `appendCode`, and `wordConstCode`. -/
private theorem code_pad (s : BooleanSampler) {N M : ℕ} (hN : s.inputs ≤ N) (hM : s.outputs ≤ M) :
    (s.pad hN hM).code =
      appendCode N (compCode N s.circuit.code ([], List.range s.inputs))
        (wordConstCode N (M + 1 - s.outputs) 1) := by
  let widened := s.circuit.comp (Circuit.wiring signature (Fin.castLE hN))
  let tail := wordConstCircuit N (fun i : Fin (M + 1 - s.outputs) => (1 : ℕ).testBit i.val)
  have hreidx : (s.pad hN hM).code = (widened.append tail).code := by
    refine Prod.ext rfl (List.ext_getElem (by
      simp only [pad, Circuit.code, List.length_ofFn]
      omega) fun i hi _ => ?_)
    simp only [pad, Circuit.code, List.getElem_ofFn, Fin.cast_mk, widened, tail]
  have hwir : (Circuit.wiring signature (Fin.castLE hN)).code = ([], List.range s.inputs) := by
    simpa only [List.map_id] using
      Circuit.code_wiring_eq_map (σ := signature) (f := Fin.castLE hN) (g := _root_.id)
        (fun _ => rfl)
  rw [hreidx, ← appendCode_code, ← compCode_code, hwir, ← wordConstCode_eq_bits]

/-- Generating the code of `s.pad` is polynomial-time from a sampler and unary target bounds. -/
private theorem computableInPolyTime_pad_code {α : Type} {enc : α ↪ List Bool}
    {s : α → BooleanSampler} {N M : α → ℕ}
    (hs : ComputableInPolyTime s enc encBooleanSampler)
    (hN : ComputableInPolyTime N enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hNs : ∀ a, (s a).inputs ≤ N a) (hMs : ∀ a, (s a).outputs ≤ M a) :
    ComputableInPolyTime (fun a => ((s a).pad (hNs a) (hMs a)).code) enc encCode := by
  have hin := encBooleanSampler_inputs_polyTime hs
  have hout := encBooleanSampler_outputs_polyTime hs
  have hNbin := unary_to_binary.comp hN
  have hrange : ComputableInPolyTime (fun a => List.range (s a).inputs) enc (encList encNat) :=
    (unary_to_binary.map.comp (range.comp hin)).of_enc_eq fun _ => by simp [Function.comp_apply]
  have hwir : ComputableInPolyTime (fun a => (([] : List (Op × List ℕ)), List.range (s a).inputs))
      enc encCode := (const []).prod hrange
  have htail : ComputableInPolyTime
      (fun a => wordConstCode (N a) (M a + 1 - (s a).outputs) 1) enc encCode :=
    computableInPolyTime_wordConstCode hNbin (by polytime) (const 1)
  have hraw := computableInPolyTime_appendCode hNbin
    (computableInPolyTime_compCode hNbin (computableInPolyTime_code hs) hwir) htail
  exact hraw.of_enc_eq fun a => congrArg encCode (code_pad (s a) (hNs a) (hMs a))

end BooleanSampler

/-! ### Sentinel-padding injectivity -/

/-- Sentinel padding `w ↦ BitString.ofList (M + 1) (w ++ [true])` is injective on all words of
length at most `M`. -/
private theorem injOn_sentinelPad (M : ℕ) :
    Set.InjOn (fun w : List Bool => BitString.ofList (M + 1) (w ++ [true]))
      {w | w.length ≤ M} := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hbit (w : List Bool) (j : ℕ) (hj : j < M + 1) :
      BitString.ofList (M + 1) (w ++ [true]) ⟨j, hj⟩ = (w ++ [true]).getD j false := rfl
  have hlen_le {u v : List Bool} (hv : v.length ≤ M)
      (h : BitString.ofList (M + 1) (u ++ [true]) = BitString.ofList (M + 1) (v ++ [true])) :
      v.length ≤ u.length := by
    by_contra hlt
    have hlt' : u.length < v.length := Nat.lt_of_not_ge hlt
    have hj := congrFun h ⟨v.length, Nat.lt_succ_of_le hv⟩
    rw [hbit, hbit, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by
        simp only [List.length_append, List.length_singleton]
        omega),
      List.getElem?_append_right le_rfl, Nat.sub_self] at hj
    simp at hj
  have hlen : w₁.length = w₂.length := le_antisymm (hlen_le hw₁ heq.symm) (hlen_le hw₂ heq)
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hj := congrFun heq ⟨i, Nat.lt_succ_of_lt (lt_of_lt_of_le hi₁ hw₁)⟩
  dsimp only at hj
  rw [hbit, hbit, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi₁, List.getElem?_append_left hi₂,
    List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hj
  simpa using hj

/-! ### General-arity Statistical Difference instances and padding -/

/-- A general instance of Statistical Difference: two De Morgan circuit samplers with independent
input and output counts, read as distributions on `List Bool`. -/
structure GeneralSDInstance where
  /-- The first circuit sampler. -/
  left : BooleanSampler
  /-- The second circuit sampler. -/
  right : BooleanSampler

/-- Encode a `GeneralSDInstance` as the framed left `BooleanSampler` followed by the right
`BooleanSampler`. -/
enc_structure encGeneralSDInstance : GeneralSDInstance where
  left : encBooleanSampler, right : encBooleanSampler

namespace GeneralSDInstance

/-- The statistical distance between the `List Bool` output distributions of the two samplers,
expressed as the positive-part mass sum `(∑' w, (μ w - ν w)).toReal`. -/
@[expose] noncomputable def distance (x : GeneralSDInstance) : ℝ :=
  (∑' w : List Bool, (x.left.outputDist w - x.right.outputDist w)).toReal

/-- The statistical distance of a general instance is nonnegative. -/
theorem distance_nonneg (x : GeneralSDInstance) : 0 ≤ x.distance :=
  ENNReal.toReal_nonneg

/-- `CloseTo` on the two `List Bool` output distributions matches `x.distance ≤ ε` for every
nonnegative real `ε`. -/
theorem closeTo_iff_distance_le (x : GeneralSDInstance) {ε : ℝ} (hε : 0 ≤ ε) :
    CloseTo x.left.outputDist x.right.outputDist (ENNReal.ofReal ε) ↔ x.distance ≤ ε := by
  rw [closeTo_iff_tsum_tsub_le, distance,
    ← ENNReal.ofReal_le_ofReal_iff hε,
    ENNReal.ofReal_toReal (Probability.PMF.tsum_tsub_ne_top _ _)]

/-- View a common-arity `SDInstance` as a `GeneralSDInstance`. -/
@[expose] def ofSDInstance (x : SDInstance) : GeneralSDInstance :=
  ⟨⟨x.inputs, x.outputs, x.left⟩, ⟨x.inputs, x.outputs, x.right⟩⟩

/-- Pad a general instance to a common-arity `SDInstance` with
`max x.left.inputs x.right.inputs` inputs and `max x.left.outputs x.right.outputs + 1` outputs. -/
def pad (x : GeneralSDInstance) : SDInstance :=
  ⟨max x.left.inputs x.right.inputs, max x.left.outputs x.right.outputs + 1,
    x.left.pad (le_max_left _ _) (le_max_left _ _),
    x.right.pad (le_max_right _ _) (le_max_right _ _)⟩

/-- The common input count of `x.pad` is `max x.left.inputs x.right.inputs`. -/
@[simp] theorem inputs_pad (x : GeneralSDInstance) :
    x.pad.inputs = max x.left.inputs x.right.inputs := by rw [pad]

/-- The common output count of `x.pad` is `max x.left.outputs x.right.outputs + 1`. -/
@[simp] theorem outputs_pad (x : GeneralSDInstance) :
    x.pad.outputs = max x.left.outputs x.right.outputs + 1 := by rw [pad]

/-- Sentinel padding preserves statistical distance for every pair of De Morgan circuits, including
zero-input, zero-output, and mismatched-arity pairs. -/
theorem distance_pad (x : GeneralSDInstance) : x.pad.distance = x.distance := by
  let M := max x.left.outputs x.right.outputs
  have htsum : ENNReal.ofReal x.pad.distance =
      ∑' w : List Bool, (x.left.outputDist w - x.right.outputDist w) := by
    rw [SDInstance.distance, Probability.PMF.ofReal_dist, pad,
      BooleanSampler.outputDist_pad, BooleanSampler.outputDist_pad]
    exact Probability.PMF.tsum_tsub_map_of_injOn (S := {w | w.length ≤ M})
      (fun w hw => (BooleanSampler.length_of_mem_support_outputDist hw).le.trans (le_max_left _ _))
      (fun w hw => (BooleanSampler.length_of_mem_support_outputDist hw).le.trans (le_max_right _ _))
      (injOn_sentinelPad M)
  rw [distance, ← htsum, ENNReal.toReal_ofReal x.pad.distance_nonneg]

/-- The statistical distance of a general instance is at most `1`. -/
theorem distance_le_one (x : GeneralSDInstance) : x.distance ≤ 1 :=
  x.distance_pad ▸ x.pad.distance_le_one

/-- Two samplers with the same output count have `GeneralSDInstance.distance` equal to the finite
statistical distance `dist` of their `BitString m` output distributions, even when their input
counts differ. -/
theorem distance_mk_same_outputs {n₀ n₁ m : ℕ} (C₀ : Circuit signature n₀ m)
    (C₁ : Circuit signature n₁ m) :
    (GeneralSDInstance.mk ⟨n₀, m, C₀⟩ ⟨n₁, m, C₁⟩).distance =
      dist (C₀.outputDist interpretation) (C₁.outputDist interpretation) := by
  rw [distance, BooleanSampler.outputDist, BooleanSampler.outputDist,
    Probability.PMF.tsum_tsub_map_of_injOn (S := Set.univ) (Set.subset_univ _) (Set.subset_univ _)
      (List.ofFn_injective.injOn),
    ← Probability.PMF.ofReal_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- Embedding a common-arity `SDInstance` preserves its statistical distance. -/
theorem distance_ofSDInstance (x : SDInstance) : (ofSDInstance x).distance = x.distance :=
  distance_mk_same_outputs x.left x.right

/-- Two samplers with different output counts have disjoint supports in `List Bool`, so their
statistical distance is `1`. -/
theorem distance_eq_one_of_outputs_ne {x : GeneralSDInstance}
    (h : x.left.outputs ≠ x.right.outputs) : x.distance = 1 := by
  rw [distance]
  have hsum : ∑' w : List Bool, (x.left.outputDist w - x.right.outputDist w) =
      ∑' w : List Bool, x.left.outputDist w := by
    refine tsum_congr fun w => ?_
    by_cases hw : w ∈ x.left.outputDist.support
    · have hnr : w ∉ x.right.outputDist.support := fun hr =>
        h ((BooleanSampler.length_of_mem_support_outputDist hw).symm.trans
          (BooleanSampler.length_of_mem_support_outputDist hr))
      rw [(PMF.apply_eq_zero_iff _ _).mpr hnr, tsub_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hw, zero_tsub]
  rw [hsum, x.left.outputDist.tsum_coe, ENNReal.toReal_one]

/-- Padding a general instance to a common-arity `SDInstance` is computable in polynomial time. -/
theorem computableInPolyTime_pad :
    ComputableInPolyTime pad encGeneralSDInstance encSDInstance := by
  have hl := encGeneralSDInstance_left_polyTime (id' (encIn := encGeneralSDInstance))
  have hr := encGeneralSDInstance_right_polyTime (id' (encIn := encGeneralSDInstance))
  have hN : ComputableInPolyTime (fun x : GeneralSDInstance =>
      max x.left.inputs x.right.inputs) encGeneralSDInstance encUnary :=
    unary_max.comp ((encBooleanSampler_inputs_polyTime hl).prod
      (encBooleanSampler_inputs_polyTime hr))
  have hM : ComputableInPolyTime (fun x : GeneralSDInstance =>
      max x.left.outputs x.right.outputs) encGeneralSDInstance encUnary :=
    unary_max.comp ((encBooleanSampler_outputs_polyTime hl).prod
      (encBooleanSampler_outputs_polyTime hr))
  have hM1 : ComputableInPolyTime (fun x : GeneralSDInstance =>
      max x.left.outputs x.right.outputs + 1) encGeneralSDInstance encUnary := by polytime
  have hcl := BooleanSampler.computableInPolyTime_pad_code hl hN hM
    (fun _ => le_max_left _ _) (fun _ => le_max_left _ _)
  have hcr := BooleanSampler.computableInPolyTime_pad_code hr hN hM
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
  exact ((hN.prod hM1).prod (hcl.prod hcr)).of_enc_eq fun x => encSDInstance_apply x.pad

/-- Embedding a common-arity `SDInstance` into `GeneralSDInstance` is computable in polynomial
time. -/
theorem computableInPolyTime_ofSDInstance :
    ComputableInPolyTime ofSDInstance encSDInstance encGeneralSDInstance := by
  have hparts := SDInstance.computableInPolyTime_parts (id' (encIn := encSDInstance))
  have hn := hparts.fst'.fst'
  have hm := hparts.fst'.snd'
  have hcl : ComputableInPolyTime (fun x : SDInstance => encCode x.left.code)
      encSDInstance encBits := hparts.snd'.fst'.of_enc_eq fun _ => rfl
  have hcr : ComputableInPolyTime (fun x : SDInstance => encCode x.right.code)
      encSDInstance encBits := hparts.snd'.snd'.of_enc_eq fun _ => rfl
  polytime [ofSDInstance]

/-- Polynomial-time polarization of general-arity instances with the error parameter `k` in unary,
for constant thresholds `0 ≤ β < α ^ 2` and `0 ≤ α ≤ 1`. -/
theorem exists_computableInPolyTime_polarize_unary {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α ^ 2)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ f : GeneralSDInstance × ℕ → SDInstance,
      ComputableInPolyTime f (encProd encGeneralSDInstance encUnary) encSDInstance ∧
      ∀ (x : GeneralSDInstance) (k : ℕ),
        (α ≤ x.distance → 1 - (1 / 2) ^ (k + 1) ≤ (f (x, k)).distance) ∧
        (x.distance ≤ β → (f (x, k)).distance ≤ (1 / 2) ^ (k + 1)) := by
  obtain ⟨m, b, -, -, -, h⟩ := SDInstance.exists_polarize hβ hβα hα hα1
  have hpad : ComputableInPolyTime (fun p : GeneralSDInstance × ℕ => p.1.pad)
      (encProd encGeneralSDInstance encUnary) encSDInstance :=
    computableInPolyTime_pad.comp (by polytime)
  have hk : ComputableInPolyTime (fun p : GeneralSDInstance × ℕ => p.2)
      (encProd encGeneralSDInstance encUnary) encUnary := by polytime
  refine ⟨_, SDInstance.computableInPolyTime_polarize_log m b hpad hk, fun x k => ?_⟩
  simpa only [distance_pad] using h x.pad k

/-- Polynomial-time polarization of general-arity instances to error `2 ^ (-(|x| + 1))`, where `|x|`
is the length of `encGeneralSDInstance x`, for constant thresholds `0 ≤ β < α ^ 2` and
`0 ≤ α ≤ 1`. -/
theorem exists_computableInPolyTime_polarize_length {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α ^ 2)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ f : GeneralSDInstance → SDInstance,
      ComputableInPolyTime f encGeneralSDInstance encSDInstance ∧
      ∀ x : GeneralSDInstance,
        (α ≤ x.distance → 1 - (1 / 2) ^ ((encGeneralSDInstance x).length + 1) ≤ (f x).distance) ∧
        (x.distance ≤ β → (f x).distance ≤ (1 / 2) ^ ((encGeneralSDInstance x).length + 1)) := by
  obtain ⟨m, b, -, -, -, h⟩ := SDInstance.exists_polarize hβ hβα hα hα1
  refine ⟨_, SDInstance.computableInPolyTime_polarize_log m b computableInPolyTime_pad
    (encoding_length encGeneralSDInstance), fun x => ?_⟩
  simpa only [distance_pad] using h x.pad (encGeneralSDInstance x).length

end GeneralSDInstance

/-! ### General-arity Statistical Difference promise problem -/

/-- **General-arity Statistical Difference** `SD^{α,β}` on pairs of De Morgan circuits with
independent input and output counts: yes-instances have `List Bool` statistical distance at least
`α`, and (when `β < α`) no-instances have distance at most `β`. -/
@[expose] noncomputable def GeneralStatisticalDifference (α β : ℝ) :
    PromiseProblem GeneralSDInstance :=
  PromiseProblem.gapMax GeneralSDInstance.distance (fun _ => α) (fun _ => β)

/-- When `β < α`, the no-instances of `GeneralStatisticalDifference α β` are precisely those of
distance at most `β`. -/
theorem mem_no_generalStatisticalDifference {α β : ℝ} (h : β < α) {x : GeneralSDInstance} :
    x ∈ (GeneralStatisticalDifference α β).no ↔ x.distance ≤ β :=
  PromiseProblem.mem_no_gapMax_of_lt h

/-- `GeneralStatisticalDifference α β` reduces in polynomial time to `StatisticalDifference α β` by
sentinel padding, for all thresholds `α, β : ℝ`. -/
theorem GeneralStatisticalDifference.polyTimeReducible_statisticalDifference (α β : ℝ) :
    PromiseProblem.PolyTimeReducible encGeneralSDInstance encSDInstance
      (GeneralStatisticalDifference α β) (StatisticalDifference α β) :=
  ⟨GeneralSDInstance.pad, GeneralSDInstance.computableInPolyTime_pad,
    fun x hx => by
      simpa only [GeneralStatisticalDifference, StatisticalDifference,
        PromiseProblem.mem_yes_gapMax, GeneralSDInstance.distance_pad] using hx,
    fun x hx => by
      simpa only [GeneralStatisticalDifference, StatisticalDifference,
        PromiseProblem.mem_no_gapMax, GeneralSDInstance.distance_pad] using hx⟩

/-- `StatisticalDifference α β` reduces in polynomial time to `GeneralStatisticalDifference α β` by
forgetting that the two arities match, for all thresholds `α, β : ℝ`. -/
theorem StatisticalDifference.polyTimeReducible_generalStatisticalDifference (α β : ℝ) :
    PromiseProblem.PolyTimeReducible encSDInstance encGeneralSDInstance
      (StatisticalDifference α β) (GeneralStatisticalDifference α β) :=
  ⟨GeneralSDInstance.ofSDInstance, GeneralSDInstance.computableInPolyTime_ofSDInstance,
    fun x hx => by
      simpa only [GeneralStatisticalDifference, StatisticalDifference,
        PromiseProblem.mem_yes_gapMax, GeneralSDInstance.distance_ofSDInstance] using hx,
    fun x hx => by
      simpa only [GeneralStatisticalDifference, StatisticalDifference,
        PromiseProblem.mem_no_gapMax, GeneralSDInstance.distance_ofSDInstance] using hx⟩

/-- For all constant thresholds `0 ≤ β < α ^ 2` with `0 ≤ α ≤ 1`,
`GeneralStatisticalDifference α β` lies in `PromiseReducibleToSD encGeneralSDInstance`. -/
theorem GeneralStatisticalDifference.mem_PromiseReducibleToSD {α β : ℝ} (hβ : 0 ≤ β)
    (hβα : β < α ^ 2) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    GeneralStatisticalDifference α β ∈ PromiseReducibleToSD encGeneralSDInstance :=
  (polyTimeReducible_statisticalDifference α β).trans
    (StatisticalDifference.polyTimeReducible hβ hβα hα hα1
      (by norm_num) (by norm_num) (by norm_num))

end Cslib.Complexity
