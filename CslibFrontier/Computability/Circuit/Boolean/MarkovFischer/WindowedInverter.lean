/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DeMorgan
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.Inversion.Markov
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter.Batcher
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter.BinaryWeight
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter.Primitives
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.BitString.Weight.ZeroExtend
import CslibFrontier.Tactic.FinIndex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Windowed truncated Markov–Fischer inverters

Assembles the four-stage windowed truncated Markov–Fischer inverter over the canonical De Morgan
basis with constants (`Cslib.Circuits.Boolean.signature`) from its internal stage submodules
(`Primitives`, `Batcher`, `BinaryWeight`), together with exact Markov pigeonhole sharpness and
classical special cases:

1. **Stage 1 (`WindowedInverter.Batcher.sortLevels`)**: pads the `n`-bit input with `false` to
   `P = 2 ^ Nat.clog 2 n` and computes all `p + 1` descending Batcher-sorted levels (`0` `NOT`s).
2. **Stages 2 & 3 (`WindowedInverter.BinaryWeight.binaryWeightInverter`)**: slices the root sorted
   array on `[t₁, t₂)` (width `w = t₂ - t₁`) and computes the indicator `[weight x ≤ t₁]` and the
   descending complement unary vector using exactly `Nat.clog 2 w` `NOT` gates.
3. **Stage 4 (`WindowedInverter.Batcher.topDownInvert`)**: propagates the complement vector
   top-down through the Batcher levels to invert every coordinate `i < n` whenever
   `t₁ ≤ weight x < t₂` (`0` `NOT`s).

## Main definitions

* `Cslib.Circuits.Boolean.MarkovFischer.windowedInverterBinaryBound`,
  `windowedInverterDepthBound`: closed-form `O(n log² n)` binary-gate and `O(log² n)` depth bounds.
* `Cslib.Circuits.Boolean.MarkovFischer.windowedInverterBundle`: shared circuit outputting the `n`
  inverted bits, both boundary weight indicators, and the descending sorted root array.
* `Cslib.Circuits.Boolean.MarkovFischer.windowedInverter`: the `n`-output windowed truncated
  inverter `INV_{n, [t₁, t₂)}`, shortcutting boundary slices `(0, 1)` and `(n, n + 1)` to a single
  constant gate.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverterBundleSpec`, `WindowedInverterSpec`,
  `MarkovFischerInverterSpec`: structured specifications with named fields for all cost, depth,
  and evaluation guarantees.

## Main results

* `Cslib.Circuits.Boolean.MarkovFischer.windowedInverterBundle_spec`: full specification of
  `windowedInverterBundle` (exact `notCost`, `O(n log² n)` binary cost, exact size, `O(log² n)`
  depth, pointwise inversion, weight indicators, and descending sorted root array).
* `Cslib.Circuits.Boolean.MarkovFischer.windowedInverter_spec`: full specification of
  `windowedInverter`.
* `Cslib.Circuits.Boolean.MarkovFischer.clog_le_notCost_of_chain_drop`,
  `clog_le_notCost_of_invertsOn`: exact `⌈log₂(t₂ - t₁)⌉` Markov pigeonhole negation lower bounds
  [Markov1958].
* `Cslib.Circuits.Boolean.MarkovFischer.berkowitz_slice_inverter`: `0`-`NOT` single-slice
  inversion over `Boolean.signature` (with constants) [Berkowitz1982].
* `Cslib.Circuits.Boolean.MarkovFischer.one_le_deMorgan_notCost_of_inverts_const`: `≥ 1` `NOT`
  gate is required over constant-free `Boolean.DeMorgan.signature` to invert `0^n` or `1^n`.
* `Cslib.Circuits.Boolean.MarkovFischer.markovFischer_inverter`: full `[0, n + 1)` inverter
  achieving `MarkovFischerInverterSpec` [Fischer1975], [Batcher1968], [BealsNishinoTanaka1998].

## Implementation notes

* Internal stage gadgets in `Primitives`, `Batcher`, and `BinaryWeight` are imported privately so
  this module keeps the exact public import surface of the original monolith and defines all six
  result-registry theorems in one module.
* The inter-stage wiring functions (`bundlePadWiring`, `bundleFeed2Wiring`, `bundleFeedDownWiring`)
  are factored out as private definitions so `bundleWithWidth` and its stage-correctness proofs
  share the exact same index maps without repeating `Fin.addCases` expressions. The closed-form
  bounds `windowedInverterBinaryBound` and `windowedInverterDepthBound` are `@[expose] abbrev`s so
  callers receive definitionally transparent formulas without `let` bindings inside theorem
  statements.
* `clog_le_notCost_of_chain_drop` bridges directly to `decrease_lt_two_pow_notCost` in
  `CslibFrontier.Computability.Circuit.Boolean.Inversion.Markov` by converting any `Fin w`-indexed
  chain into a `List` via `List.ofFn`, avoiding duplicate pigeonhole arguments.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [S. J. Berkowitz, *On Some Relationships Between Monotone and Non-Monotone Circuit
  Complexity*][Berkowitz1982]
* [M. J. Fischer, *The Complexity of Negation-Limited Networks — A Brief Survey*][Fischer1975]
* [A. A. Markov, *On the Inversion Complexity of a System of Functions*][Markov1958]
-/

public section

namespace Cslib.Circuits.Boolean.MarkovFischer

open Cslib.BitString Finset WindowedInverter

/-! ### Closed-form resource bounds -/

/-- Binary-gate upper bound for the Batcher-based windowed inverter on `n` inputs and
Hamming-weight window width `w`:
`(5 * P * p ^ 2 + 3 * P * p) / 2 + 6 * P + (w - 1) * (k + 3)`,
where `p = Nat.clog 2 n`, `P = 2 ^ p`, and `k = Nat.clog 2 w`. -/
abbrev windowedInverterBinaryBound (n w : ℕ) : ℕ :=
  (5 * 2 ^ Nat.clog 2 n * (Nat.clog 2 n) ^ 2 + 3 * 2 ^ Nat.clog 2 n * Nat.clog 2 n) / 2 +
    6 * 2 ^ Nat.clog 2 n + (w - 1) * (Nat.clog 2 w + 3)

/-- Depth upper bound for the Batcher-based windowed inverter on `n` inputs and Hamming-weight
window width `w`: `p ^ 2 + 2 * p + k * (k + 7) / 2 + 1`, where `p = Nat.clog 2 n` and
`k = Nat.clog 2 w`. -/
abbrev windowedInverterDepthBound (n w : ℕ) : ℕ :=
  (Nat.clog 2 n) ^ 2 + 2 * Nat.clog 2 n + Nat.clog 2 w * (Nat.clog 2 w + 7) / 2 + 1

/-! ### Inter-stage wirings and shared inverter bundle -/

private def bundlePadWiring (n : ℕ) :
    Fin (2 + 2 ^ Nat.clog 2 n) → Fin (n + 2) :=
  Fin.addCases
    (fun b : Fin 2 => Fin.natAdd n b)
    (fun i : Fin (2 ^ Nat.clog 2 n) =>
      if h : i.val < n then Fin.castAdd 2 ⟨i.val, h⟩
      else Fin.natAdd n 0)

private def bundleFeed2Wiring (n t₁ w : ℕ) :
    Fin (1 + (w - 1)) → Fin (2 + (Nat.clog 2 n + 1) * 2 ^ Nat.clog 2 n) :=
  Fin.addCases
    (fun _ => ⟨1, by omega⟩)
    (fun d : Fin (w - 1) =>
      if h : t₁ + d.val < 2 ^ Nat.clog 2 n then
        ⟨2 + Nat.clog 2 n * 2 ^ Nat.clog 2 n + (t₁ + d.val), by
          rw [Nat.succ_mul]
          omega⟩
      else ⟨0, by omega⟩)

private def bundleFeedDownWiring (n t₂ w : ℕ) :
    Fin (1 + Nat.clog 2 n * 2 ^ Nat.clog 2 n + 2 ^ Nat.clog 2 n) →
      Fin ((2 + (Nat.clog 2 n + 1) * 2 ^ Nat.clog 2 n) + (1 + (w - 1))) :=
  Fin.addCases
    (Fin.addCases
      (fun _ => ⟨0, by positivity⟩)
      (fun i : Fin (Nat.clog 2 n * 2 ^ Nat.clog 2 n) =>
        ⟨2 + i.val, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt 2)
          (Nat.le_trans (Nat.add_le_add_left
            (Nat.mul_le_mul_right (2 ^ Nat.clog 2 n) (Nat.le_succ (Nat.clog 2 n))) 2)
            (Nat.le_add_right _ _))⟩))
    (fun i : Fin (2 ^ Nat.clog 2 n) =>
      if i.val < 2 ^ Nat.clog 2 n + 1 - t₂ then ⟨1, by omega⟩
      else if h : i.val - (2 ^ Nat.clog 2 n + 1 - t₂) < w - 1 then
        ⟨(2 + (Nat.clog 2 n + 1) * 2 ^ Nat.clog 2 n) + 1 +
          (i.val - (2 ^ Nat.clog 2 n + 1 - t₂)), by omega⟩
      else ⟨0, by positivity⟩)

private def bundleWithWidth (n t₁ t₂ w : ℕ) :
    Circuit signature n (n + 2 + 2 ^ Nat.clog 2 n) :=
  let p := Nat.clog 2 n
  let P := 2 ^ p
  let pad : Circuit signature (n + 2) (2 + P) :=
    Circuit.wiring signature (bundlePadWiring n)
  let s1 : Circuit signature (2 + P) (2 + (p + 1) * P) :=
    (Circuit.id signature 2).parallel (sortLevels p p le_rfl)
  let feed2 : Circuit signature (2 + (p + 1) * P) (1 + (w - 1)) :=
    Circuit.wiring signature (bundleFeed2Wiring n t₁ w)
  let s2 : Circuit signature (2 + (p + 1) * P) ((2 + (p + 1) * P) + (1 + (w - 1))) :=
    (Circuit.id signature (2 + (p + 1) * P)).append ((binaryWeightInverter w).comp feed2)
  let feedDown :
      Circuit signature ((2 + (p + 1) * P) + (1 + (w - 1))) (1 + p * P + P) :=
    Circuit.wiring signature (bundleFeedDownWiring n t₂ w)
  let keepMeta :
      Circuit signature ((2 + (p + 1) * P) + (1 + (w - 1))) (2 + P) :=
    Circuit.wiring signature (Fin.addCases
      (fun b : Fin 2 =>
        if b.val = 0 then ⟨2 + (p + 1) * P, by omega⟩
        else if h : 0 < w - 1 then ⟨2 + (p + 1) * P + 1, by omega⟩
        else ⟨0, by positivity⟩)
      (fun i : Fin P =>
        ⟨2 + p * P + i.val, by
          have := i.isLt
          dsimp only [P] at this ⊢
          rw [Nat.succ_mul]
          omega⟩))
  let s3 : Circuit signature ((2 + (p + 1) * P) + (1 + (w - 1))) (P + (2 + P)) :=
    ((topDownInvert p p le_rfl).comp feedDown).append keepMeta
  let proj : Circuit signature (P + (2 + P)) (n + 2 + P) :=
    Circuit.wiring signature (Fin.addCases
      (Fin.addCases
        (fun i : Fin n =>
          Fin.castAdd (2 + P) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by decide) n)⟩)
        (fun b : Fin 2 => Fin.natAdd P (Fin.castAdd P b)))
      (fun i : Fin P => Fin.natAdd P (Fin.natAdd 2 i)))
  proj.comp (s3.comp (s2.comp (s1.comp (pad.comp (constPair n)))))

/-- Shared canonical De Morgan circuit outputting `(inv, a0, z1, sRoot)` of width
`n + 2 + 2 ^ Nat.clog 2 n` on Hamming-weight window `[t₁, t₂)`:
* wires `0, …, n - 1`: inverted bits `!(x i)` whenever `t₁ ≤ weight x < t₂`;
* wire `n`: `decide (weight x ≤ t₁)` (when `2 ≤ t₂ - t₁`);
* wire `n + 1`: `decide (weight x ≤ t₂ - 2)` (when `2 ≤ t₂ - t₁`);
* wires `n + 2, …, n + 2 + P - 1`: descending sorted array `decide (i < weight x)`. -/
def windowedInverterBundle (n t₁ t₂ : ℕ) :
    Circuit signature n (n + 2 + 2 ^ Nat.clog 2 n) :=
  bundleWithWidth n t₁ t₂ (max 1 (t₂ - t₁))

/-- Specification of a shared windowed inverter bundle circuit on `n` inputs and Hamming-weight
window `[t₁, t₂)`. -/
structure WindowedInverterBundleSpec (n t₁ t₂ : ℕ)
    (c : Circuit signature n (n + 2 + 2 ^ Nat.clog 2 n)) : Prop where
  /-- Exact negation count `⌈log₂(t₂ - t₁)⌉`. -/
  notCost_eq : c.program.cost notCost = Nat.clog 2 (t₂ - t₁)
  /-- `O(n log² n)` binary-gate upper bound. -/
  binaryCost_le : c.program.cost binaryCost ≤ windowedInverterBinaryBound n (t₂ - t₁)
  /-- Exact gate count: binary gates plus `NOT` gates plus the two shared constants. -/
  size_eq : c.size = c.program.cost binaryCost + Nat.clog 2 (t₂ - t₁) + 2
  /-- `O(log² n)` circuit depth bound. -/
  depth_le : c.depth ≤ windowedInverterDepthBound n (t₂ - t₁)
  /-- Wires `0, …, n - 1` invert every input of Hamming weight in `[t₁, t₂)`. -/
  eval_inv : ∀ x : BitString n, t₁ ≤ weight x → weight x < t₂ →
    ∀ i : Fin n, c.eval interpretation x
      ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right n 2)
        (Nat.le_add_right _ _))⟩ = !(x i)
  /-- Wire `n` indicates `weight x ≤ t₁` whenever `2 ≤ t₂ - t₁`. -/
  eval_le_lower : 2 ≤ t₂ - t₁ → ∀ x : BitString n,
    c.eval interpretation x
      ⟨n, lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _)⟩ =
      decide (weight x ≤ t₁)
  /-- Wire `n + 1` indicates `weight x ≤ t₂ - 2` whenever `2 ≤ t₂ - t₁`. -/
  eval_le_upper : 2 ≤ t₂ - t₁ → ∀ x : BitString n,
    c.eval interpretation x
      ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self (n + 1)) (Nat.le_add_right _ _)⟩ =
      decide (weight x ≤ t₂ - 2)
  /-- Wires `n + 2, …, n + 2 + 2 ^ ⌈log₂ n⌉ - 1` hold the descending sorted bits of `x`. -/
  eval_sorted : ∀ (x : BitString n) (i : Fin (2 ^ Nat.clog 2 n)),
    c.eval interpretation x ⟨n + 2 + i.val, Nat.add_lt_add_left i.isLt (n + 2)⟩ =
      decide (i.val < weight x)

section BundleCorrectness

variable {n t₁ t₂ : ℕ}

private structure BundleStage1Eval (n t₁ t₂ : ℕ) (x : BitString n) : Prop where
  pad_eval : (constPair n).eval interpretation x ∘ bundlePadWiring n =
    Fin.append ![false, true] (zeroExtend (d' := 2 ^ Nat.clog 2 n) x)
  s1_eval : ((Circuit.id signature 2).parallel
      (sortLevels (Nat.clog 2 n) (Nat.clog 2 n) le_rfl)).eval interpretation
      (Fin.append ![false, true] (zeroExtend (d' := 2 ^ Nat.clog 2 n) x)) =
    Fin.append ![false, true]
      ((sortLevels (Nat.clog 2 n) (Nat.clog 2 n) le_rfl).eval interpretation
        (zeroExtend (d' := 2 ^ Nat.clog 2 n) x))
  feed2_eval : (Fin.append ![false, true]
      ((sortLevels (Nat.clog 2 n) (Nat.clog 2 n) le_rfl).eval interpretation
        (zeroExtend (d' := 2 ^ Nat.clog 2 n) x))) ∘
      bundleFeed2Wiring n t₁ (t₂ - t₁) =
    Fin.append (fun _ => true)
      (fun d : Fin (t₂ - t₁ - 1) => decide (d.val + 1 ≤ min (t₂ - t₁ - 1) (weight x - t₁)))
  weight_pad : weight (zeroExtend (d' := 2 ^ Nat.clog 2 n) x) = weight x
  root_sorted : ∀ j : Fin (2 ^ Nat.clog 2 n),
    (sortLevels (Nat.clog 2 n) (Nat.clog 2 n) le_rfl).eval interpretation
      (zeroExtend (d' := 2 ^ Nat.clog 2 n) x)
      ⟨Nat.clog 2 n * 2 ^ Nat.clog 2 n + j.val, by
        have := j.isLt
        rw [Nat.succ_mul]
        omega⟩ = decide (j.val < weight x)

private theorem bundle_stage1_eval (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1)
    (x : BitString n) : BundleStage1Eval n t₁ t₂ x := by
  set p := Nat.clog 2 n
  set P := 2 ^ p
  set w := t₂ - t₁
  have hnP : n ≤ P := Nat.le_pow_clog (by decide) n
  have hS := sortLevels_spec p p le_rfl
  let xPad : BitString P := zeroExtend (d' := P) x
  have hwt : weight xPad = weight x := weight_zeroExtend hnP x
  let lvls := (sortLevels p p le_rfl).eval interpretation xPad
  have hsRoot : ∀ j : Fin P,
      lvls ⟨p * 2 ^ p + j.val, by
        have := j.isLt
        dsimp only [P] at this
        rw [Nat.succ_mul]
        omega⟩ = decide (j.val < weight x) := fun j => by
    have h := hS.eval_levelSorted xPad p le_rfl 0 j (by simp)
    simp only [Nat.zero_mul, Nat.zero_add, blockWeight_full, hwt] at h
    exact h
  let u := min (w - 1) (weight x - t₁)
  let gVec : BitString (w - 1) := fun d => decide (d.val + 1 ≤ u)
  refine
    { pad_eval := ?_
      s1_eval := by simp [Circuit.id]
      feed2_eval := ?_
      weight_pad := hwt
      root_sorted := hsRoot }
  · -- Padding wiring produces `(![false, true], zeroExtend x)`
    funext j
    cases j using Fin.addCases with
    | left b =>
      simp only [bundlePadWiring, Function.comp_apply, Fin.addCases_left, Fin.append_left]
      fin_cases b
      · exact eval_constPair_false n x
      · exact eval_constPair_true n x
    | right j =>
      simp only [bundlePadWiring, Function.comp_apply, Fin.addCases_right, Fin.append_right,
        zeroExtend]
      split_ifs with hjn
      · exact eval_constPair_left n x ⟨j.val, hjn⟩
      · exact eval_constPair_false n x
  · -- Window slice wiring extracts `(true, gVec)` from the root sorted array
    funext j
    cases j using Fin.addCases with
    | left _ =>
      simp only [bundleFeed2Wiring, Function.comp_apply, Fin.addCases_left, Fin.append_left]
      exact Fin.append_left ![false, true] lvls 1
    | right d =>
      simp only [bundleFeed2Wiring, Function.comp_apply, Fin.addCases_right, Fin.append_right]
      have hlt : t₁ + d.val < P := by
        have := d.isLt
        omega
      have hmatch : lvls ⟨p * 2 ^ p + (t₁ + d.val), by
          dsimp only [P] at hlt
          rw [Nat.succ_mul]
          omega⟩ = gVec d := by
        rw [hsRoot ⟨t₁ + d.val, hlt⟩]
        refine decide_eq_decide.2 ?_
        dsimp only [u]
        omega
      have hlt' : t₁ + d.val < 2 ^ Nat.clog 2 n := hlt
      simp only [hlt', ↓reduceDIte]
      have hidx : (⟨2 + p * 2 ^ p + (t₁ + d.val), by
            dsimp only [P] at hlt
            rw [Nat.succ_mul]
            omega⟩ : Fin (2 + (p + 1) * 2 ^ p)) =
          Fin.natAdd 2 ⟨p * 2 ^ p + (t₁ + d.val), by
            dsimp only [P] at hlt
            rw [Nat.succ_mul]
            omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      rw [hidx, Fin.append_right]
      exact hmatch

private def bundleDownInp (n t₁ t₂ : ℕ) (x : BitString n) :
    BitString (1 + Nat.clog 2 n * 2 ^ Nat.clog 2 n + 2 ^ Nat.clog 2 n) :=
  let p := Nat.clog 2 n
  let w := t₂ - t₁
  let xPad : BitString (2 ^ p) := zeroExtend (d' := 2 ^ p) x
  let lvls := (sortLevels p p le_rfl).eval interpretation xPad
  let u := min (w - 1) (weight x - t₁)
  let gVec : BitString (w - 1) := fun d => decide (d.val + 1 ≤ u)
  let bOut := (binaryWeightInverter w).eval interpretation (Fin.append (fun _ => true) gVec)
  Fin.append (Fin.append ![false, true] lvls) bOut ∘ bundleFeedDownWiring n t₂ w

private theorem bundle_downInp_top_comp (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1)
    (x : BitString n) (hlo : t₁ ≤ weight x) (hhi : weight x < t₂) :
    CompSorted (zeroExtend (d' := 2 ^ Nat.clog 2 n) x)
      (fun j => bundleDownInp n t₁ t₂ x
        ⟨1 + Nat.clog 2 n * 2 ^ Nat.clog 2 n + j.val, by omega⟩)
      (Nat.clog 2 n) := by
  intro b k hbk
  set w := t₂ - t₁
  have hnP : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hB := binaryWeightInverter_spec w (by omega)
  have hS1 := bundle_stage1_eval ht₁ ht₂ x
  have hk_lt := k.isLt
  obtain rfl : b = 0 := by
    by_contra hne
    have : 1 * 2 ^ Nat.clog 2 n ≤ b * 2 ^ Nat.clog 2 n :=
      Nat.mul_le_mul_right (2 ^ Nat.clog 2 n) (by omega)
    omega
  dsimp only [bundleDownInp, bundleFeedDownWiring, Function.comp_apply]
  have hk1 : (⟨1 + Nat.clog 2 n * 2 ^ Nat.clog 2 n + (0 * 2 ^ Nat.clog 2 n + k.val), by omega⟩ :
      Fin (1 + Nat.clog 2 n * 2 ^ Nat.clog 2 n + 2 ^ Nat.clog 2 n)) =
      Fin.natAdd (1 + Nat.clog 2 n * 2 ^ Nat.clog 2 n) k := by
    apply Fin.ext
    simp only [Fin.val_natAdd, Nat.zero_mul, Nat.zero_add]
  rw [hk1, Fin.addCases_right, blockWeight_full, hS1.weight_pad]
  split_ifs with h1 h2
  · -- Prefix region `k < P + 1 - t₂` is always `true`
    have hfi : (⟨1, by omega⟩ : Fin ((2 + (Nat.clog 2 n + 1) * 2 ^ Nat.clog 2 n) + (1 + (w - 1)))) =
        Fin.castAdd (1 + (w - 1)) (Fin.castAdd ((Nat.clog 2 n + 1) * 2 ^ Nat.clog 2 n) 1) :=
      Fin.ext rfl
    rw [hfi, Fin.append_left, Fin.append_left]
    exact Bool.eq_iff_iff.2 (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, decide_eq_true_eq, true_iff]
      omega)
  · -- Active window region reads the complement unary output of `binaryWeightInverter`
    have hfi : (⟨2 + (Nat.clog 2 n + 1) * 2 ^ Nat.clog 2 n + 1 +
          (k.val - (2 ^ Nat.clog 2 n + 1 - t₂)), by omega⟩ :
        Fin ((2 + (Nat.clog 2 n + 1) * 2 ^ Nat.clog 2 n) + (1 + (w - 1)))) =
        Fin.natAdd (2 + (Nat.clog 2 n + 1) * 2 ^ Nat.clog 2 n)
          (Fin.natAdd 1 ⟨k.val - (2 ^ Nat.clog 2 n + 1 - t₂), h2⟩) := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    rw [hfi, Fin.append_right]
    rw [hB.eval_comp _ (min (w - 1) (weight x - t₁)) (by omega) (fun _ => rfl)]
    refine decide_eq_decide.2 ?_
    dsimp only
    omega
  · -- Suffix region `k ≥ P - t₁` is always `false`
    have hfi : (⟨0, by positivity⟩ :
        Fin ((2 + (Nat.clog 2 n + 1) * 2 ^ Nat.clog 2 n) + (1 + (w - 1)))) =
        Fin.castAdd (1 + (w - 1)) (Fin.castAdd ((Nat.clog 2 n + 1) * 2 ^ Nat.clog 2 n) 0) :=
      Fin.ext rfl
    rw [hfi, Fin.append_left, Fin.append_left]
    exact Bool.eq_iff_iff.2 (by
      simp only [Matrix.cons_val_zero, Bool.false_eq_true, decide_eq_true_eq, false_iff]
      omega)

private theorem bundle_s2_eval (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1) (x : BitString n) :
    let p := Nat.clog 2 n
    let P := 2 ^ p
    let w := t₂ - t₁
    let xPad : BitString P := zeroExtend (d' := P) x
    let lvls := (sortLevels p p le_rfl).eval interpretation xPad
    let gVec : BitString (w - 1) := fun d => decide (d.val + 1 ≤ min (w - 1) (weight x - t₁))
    let bOut := (binaryWeightInverter w).eval interpretation (Fin.append (fun _ => true) gVec)
    let pad : Circuit signature (n + 2) (2 + P) := Circuit.wiring signature (bundlePadWiring n)
    let s1 : Circuit signature (2 + P) (2 + (p + 1) * P) :=
      (Circuit.id signature 2).parallel (sortLevels p p le_rfl)
    let feed2 : Circuit signature (2 + (p + 1) * P) (1 + (w - 1)) :=
      Circuit.wiring signature (bundleFeed2Wiring n t₁ w)
    let s2 : Circuit signature (2 + (p + 1) * P) ((2 + (p + 1) * P) + (1 + (w - 1))) :=
      (Circuit.id signature (2 + (p + 1) * P)).append ((binaryWeightInverter w).comp feed2)
    (s2.comp (s1.comp (pad.comp (constPair n)))).eval interpretation x =
      Fin.append (Fin.append ![false, true] lvls) bOut := by
  have hS1 := bundle_stage1_eval ht₁ ht₂ x
  dsimp only
  rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_wiring,
    hS1.pad_eval, hS1.s1_eval, Circuit.eval_append, Circuit.id, Circuit.eval_wiring,
    Function.comp_id, Circuit.eval_comp, Circuit.eval_wiring, hS1.feed2_eval]

private theorem bundle_inv_eval (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1)
    (x : BitString n) (hlo : t₁ ≤ weight x) (hhi : weight x < t₂) (i : Fin n) :
    (windowedInverterBundle n t₁ t₂).eval interpretation x
      ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right n 2)
        (Nat.le_add_right _ _))⟩ = !(x i) := by
  set p := Nat.clog 2 n
  set P := 2 ^ p
  set w := t₂ - t₁
  have hw_eq : max 1 (t₂ - t₁) = w := Nat.max_eq_right (by omega)
  have hnP : n ≤ P := Nat.le_pow_clog (by decide) n
  have hS := sortLevels_spec p p le_rfl
  have hD := topDownInvert_spec p p le_rfl
  let xPad : BitString P := zeroExtend (d' := P) x
  -- Propagate `CompSorted` from root level `p` down to single-bit level `0`
  have hDown := hD.eval_compSorted xPad (bundleDownInp n t₁ t₂ x)
    (by
      dsimp only [bundleDownInp, bundleFeedDownWiring, Function.comp_apply]
      have h0 : (⟨0, by positivity⟩ : Fin (1 + p * 2 ^ p + 2 ^ p)) =
          Fin.castAdd (2 ^ p) (Fin.castAdd (p * 2 ^ p) 0) := Fin.ext rfl
      have h0' : (⟨0, by positivity⟩ : Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
          Fin.castAdd (1 + (w - 1)) (Fin.castAdd ((p + 1) * 2 ^ p) 0) := Fin.ext rfl
      rw [h0, Fin.addCases_left, Fin.addCases_left, h0', Fin.append_left, Fin.append_left]
      rfl)
    (fun ℓ hℓ b k hbk => by
      dsimp only [bundleDownInp, bundleFeedDownWiring, Function.comp_apply]
      have hltp : ℓ * 2 ^ p + (b * 2 ^ ℓ + k.val) < p * 2 ^ p := by
        have := Nat.mul_le_mul_right (2 ^ p) hℓ
        rw [Nat.succ_mul] at this
        omega
      have hi1 : (⟨1 + ℓ * 2 ^ p + (b * 2 ^ ℓ + k.val), by omega⟩ :
          Fin (1 + p * 2 ^ p + 2 ^ p)) =
          Fin.castAdd (2 ^ p) (Fin.natAdd 1 ⟨ℓ * 2 ^ p + (b * 2 ^ ℓ + k.val), hltp⟩) := by
        fin_index
      have h2 : (⟨2 + (ℓ * 2 ^ p + (b * 2 ^ ℓ + k.val)), by
            rw [Nat.succ_mul]
            omega⟩ :
          Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
          Fin.castAdd (1 + (w - 1)) (Fin.natAdd 2 ⟨ℓ * 2 ^ p + (b * 2 ^ ℓ + k.val), by
            rw [Nat.succ_mul]
            omega⟩) := Fin.ext rfl
      rw [hi1, Fin.addCases_left, Fin.addCases_right, h2, Fin.append_left, Fin.append_right]
      exact hS.eval_levelSorted xPad ℓ (Nat.le_of_lt hℓ) b k hbk)
    (bundle_downInp_top_comp ht₁ ht₂ x hlo hhi)
    i.val 0 (by simpa only [pow_zero, Nat.mul_one, Fin.val_zero, Nat.add_zero] using
      lt_of_lt_of_le i.isLt hnP)
  simp only [Nat.mul_one, pow_zero, Nat.add_zero, Fin.val_zero,
    blockWeight_zero xPad ⟨i.val, lt_of_lt_of_le i.isLt hnP⟩] at hDown
  have hxPad_i : xPad ⟨i.val, lt_of_lt_of_le i.isLt hnP⟩ = x i := by
    simp only [xPad, zeroExtend, i.isLt, ↓reduceDIte]
  rw [hxPad_i] at hDown
  have hres : (windowedInverterBundle n t₁ t₂).eval interpretation x
      ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right n 2)
        (Nat.le_add_right _ _))⟩ =
      (topDownInvert p p le_rfl).eval interpretation (bundleDownInp n t₁ t₂ x)
        ⟨i.val, lt_of_lt_of_le i.isLt hnP⟩ := by
    rw [windowedInverterBundle, hw_eq]
    dsimp only [bundleWithWidth]
    rw [Circuit.eval_comp, Circuit.eval_comp, bundle_s2_eval ht₁ ht₂ x, Circuit.eval_wiring,
      Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring]
    have hidx : (⟨i.val, _⟩ : Fin (n + 2 + P)) = Fin.castAdd P (Fin.castAdd 2 i) := Fin.ext rfl
    rw [hidx, Function.comp_apply, Fin.addCases_left, Fin.addCases_left, Fin.append_left]
    rfl
  rw [hres, hDown]
  cases x i <;> decide

private theorem bundle_ind_lower_eval (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1)
    (hw2 : 2 ≤ t₂ - t₁) (x : BitString n) :
    (windowedInverterBundle n t₁ t₂).eval interpretation x
      ⟨n, lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _)⟩ =
      decide (weight x ≤ t₁) := by
  set p := Nat.clog 2 n
  set P := 2 ^ p
  set w := t₂ - t₁
  have hw_eq : max 1 (t₂ - t₁) = w := Nat.max_eq_right (by omega)
  have hB := binaryWeightInverter_spec w (by omega)
  rw [windowedInverterBundle, hw_eq]
  dsimp only [bundleWithWidth]
  rw [Circuit.eval_comp, Circuit.eval_comp, bundle_s2_eval ht₁ ht₂ x, Circuit.eval_wiring,
    Circuit.eval_append, Circuit.eval_wiring]
  have h1 : (⟨n, _⟩ : Fin (n + 2 + P)) = Fin.castAdd P (Fin.natAdd n 0) := Fin.ext rfl
  have h3 : (⟨2 + (p + 1) * 2 ^ p, by omega⟩ :
      Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
      Fin.natAdd (2 + (p + 1) * 2 ^ p) (Fin.castAdd (w - 1) 0) := Fin.ext rfl
  rw [h1, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_right,
    Function.comp_apply, Fin.addCases_left, Fin.val_zero]
  simp only [↓reduceIte]
  change Fin.append _ _ ⟨2 + (p + 1) * 2 ^ p, _⟩ = _
  rw [h3, Fin.append_right, hB.eval_zero _ (min (w - 1) (weight x - t₁)) (by omega) (fun _ => rfl)]
  exact decide_eq_decide.2 (by omega)

private theorem bundle_ind_upper_eval (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1)
    (hw2 : 2 ≤ t₂ - t₁) (x : BitString n) :
    (windowedInverterBundle n t₁ t₂).eval interpretation x
      ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self (n + 1)) (Nat.le_add_right _ _)⟩ =
      decide (weight x ≤ t₂ - 2) := by
  set p := Nat.clog 2 n
  set P := 2 ^ p
  set w := t₂ - t₁
  have hw_eq : max 1 (t₂ - t₁) = w := Nat.max_eq_right (by omega)
  have hB := binaryWeightInverter_spec w (by omega)
  rw [windowedInverterBundle, hw_eq]
  dsimp only [bundleWithWidth]
  rw [Circuit.eval_comp, Circuit.eval_comp, bundle_s2_eval ht₁ ht₂ x, Circuit.eval_wiring,
    Circuit.eval_append, Circuit.eval_wiring]
  have h1 : (⟨n + 1, _⟩ : Fin (n + 2 + P)) = Fin.castAdd P (Fin.natAdd n 1) := Fin.ext rfl
  have hwp : 0 < w - 1 := by omega
  have h3 : (⟨2 + (p + 1) * 2 ^ p + 1, by omega⟩ :
      Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
      Fin.natAdd (2 + (p + 1) * 2 ^ p) (Fin.natAdd 1 ⟨0, hwp⟩) := by
    apply Fin.ext
    simp only [Fin.val_natAdd]
  rw [h1, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_right,
    Function.comp_apply, Fin.addCases_left, Fin.val_one]
  simp only [one_ne_zero, ↓reduceIte, hwp, ↓reduceDIte]
  change Fin.append _ _ ⟨2 + (p + 1) * 2 ^ p + 1, _⟩ = _
  rw [h3, Fin.append_right,
    hB.eval_comp _ (min (w - 1) (weight x - t₁)) (by omega) (fun _ => rfl) ⟨0, hwp⟩]
  exact decide_eq_decide.2 (by dsimp only; omega)

/-- Full specification of `windowedInverterBundle`: exact `Nat.clog 2 (t₂ - t₁)` `NOT` gates,
`O(n log² n)` binary gates, at most two shared constant gates, `O(log² n)` depth, pointwise
inversion on `[t₁, t₂)`, global weight indicators, and descending sorted root array. -/
theorem windowedInverterBundle_spec (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1) :
    WindowedInverterBundleSpec n t₁ t₂ (windowedInverterBundle n t₁ t₂) := by
  set p := Nat.clog 2 n
  set P := 2 ^ p
  set w := t₂ - t₁
  set k := Nat.clog 2 w
  have hw_eq : max 1 (t₂ - t₁) = w := Nat.max_eq_right (by omega)
  obtain ⟨hsS, hbS, hnS, hdS, _⟩ := sortLevels_spec p p le_rfl
  obtain ⟨hnB, hbB, hsB, hdB, _, _⟩ := binaryWeightInverter_spec w (by omega)
  obtain ⟨hsD, hbD, hnD, hdD, _⟩ := topDownInvert_spec p p le_rfl
  -- Decompose additive gate costs and total size across the four stages
  have cost_bundle (f : Op → ℕ) :
      (windowedInverterBundle n t₁ t₂).program.cost f =
        f (.const false) + f (.const true) +
          (sortLevels p p le_rfl).program.cost f +
          (binaryWeightInverter w).program.cost f +
          (topDownInvert p p le_rfl).program.cost f := by
    rw [windowedInverterBundle, hw_eq]
    simp only [bundleWithWidth, Circuit.id, circuit_simps, Circuit.cost_program_parallel]
    simp only [cost_constPair, Nat.zero_add, Nat.add_zero]
    rfl
  have size_bundle :
      (windowedInverterBundle n t₁ t₂).size =
        2 + (sortLevels p p le_rfl).size + (binaryWeightInverter w).size +
          (topDownInvert p p le_rfl).size := by
    rw [windowedInverterBundle, hw_eq]
    simp only [bundleWithWidth, Circuit.id, circuit_simps, Circuit.size_parallel,
      size_constPair, Nat.zero_add, Nat.add_zero]
    rfl
  refine
    { notCost_eq := by
        rw [cost_bundle notCost, notCost_const, notCost_const, hnS, hnB, hnD]
        simp only [Nat.zero_add, Nat.add_zero]
        rfl
      binaryCost_le := by
        rw [cost_bundle binaryCost, binaryCost_const, binaryCost_const, hbS, hbD]
        have hsum := batcher_size_sum_le p
        change 0 + 0 + _ + _ + _ ≤
          (5 * 2 ^ p * p ^ 2 + 3 * 2 ^ p * p) / 2 + 6 * 2 ^ p + (w - 1) * (k + 3)
        linarith [hsum, hbB]
      size_eq := size_bundle.trans (by
        rw [cost_bundle binaryCost, binaryCost_const, binaryCost_const, hbS, hbD, hsS, hsD]
        linarith [hsB])
      depth_le := by
        rw [windowedInverterBundle, hw_eq]
        have := depth_constPair_le n
        have := batcher_depth_sum_le p
        circuit_bound [bundleWithWidth, Circuit.parallel, Circuit.id]
      eval_inv := fun x hlo hhi i => bundle_inv_eval ht₁ ht₂ x hlo hhi i
      eval_le_lower := fun hw2 x => bundle_ind_lower_eval ht₁ ht₂ hw2 x
      eval_le_upper := fun hw2 x => bundle_ind_upper_eval ht₁ ht₂ hw2 x
      eval_sorted := ?_ }
  -- Sorted root array passes directly from Stage 1 through `keepMeta` and `proj`
  intro x i
  have hS1 := bundle_stage1_eval ht₁ ht₂ x
  rw [windowedInverterBundle, hw_eq]
  dsimp only [bundleWithWidth]
  rw [Circuit.eval_comp, Circuit.eval_comp, bundle_s2_eval ht₁ ht₂ x, Circuit.eval_wiring,
    Circuit.eval_append, Circuit.eval_wiring]
  have h1 : (⟨n + 2 + i.val, _⟩ : Fin (n + 2 + P)) = Fin.natAdd (n + 2) i := Fin.ext rfl
  have hi2 : p * 2 ^ p + i.val < (p + 1) * 2 ^ p := by
    have hi : i.val < 2 ^ p := i.isLt
    rw [Nat.succ_mul]
    omega
  have h3 : (⟨2 + p * 2 ^ p + i.val, by omega⟩ :
      Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
      Fin.castAdd (1 + (w - 1)) (Fin.natAdd 2 ⟨p * 2 ^ p + i.val, hi2⟩) := by
    fin_index
  rw [h1, Function.comp_apply, Fin.addCases_right, Fin.append_right, Function.comp_apply,
    Fin.addCases_right]
  change Fin.append _ _ ⟨2 + p * 2 ^ p + i.val, _⟩ = _
  rw [h3, Fin.append_left, Fin.append_right]
  exact hS1.root_sorted i

end BundleCorrectness

/-! ### Truncated `n`-output windowed inverter -/

/-- Explicit `n`-output windowed truncated Markov–Fischer inverter `INV_{n, [t₁, t₂)}` over
`Boolean.signature` (with constants), shortcutting the boundary slices `(0, 1)` and `(n, n + 1)`
to a single constant gate (`0` binary gates, `0` `NOT` gates). -/
def windowedInverter (n t₁ t₂ : ℕ) : Circuit signature n n :=
  if n = 0 then
    Circuit.id signature n
  else if t₂ - t₁ = 1 ∧ t₁ = 0 then
    (Circuit.wiring signature fun _ => (0 : Fin 1)).comp
      ((constGate true).comp (Circuit.wiring signature Fin.elim0))
  else if t₂ - t₁ = 1 ∧ t₁ = n then
    (Circuit.wiring signature fun _ => (0 : Fin 1)).comp
      ((constGate false).comp (Circuit.wiring signature Fin.elim0))
  else
    (windowedInverterBundle n t₁ t₂).comapOutputs fun i =>
      ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right n 2) (Nat.le_add_right _ _))⟩

/-- Specification of an `n`-output windowed truncated inverter `c` on Hamming-weight window
`[t₁, t₂)`. -/
structure WindowedInverterSpec (n t₁ t₂ : ℕ) (c : Circuit signature n n) : Prop where
  /-- Exact negation count `⌈log₂(t₂ - t₁)⌉`. -/
  notCost_eq : c.program.cost notCost = Nat.clog 2 (t₂ - t₁)
  /-- `O(n log² n)` binary-gate upper bound. -/
  binaryCost_le : c.program.cost binaryCost ≤ windowedInverterBinaryBound n (t₂ - t₁)
  /-- Total gate count is bounded by binary gates plus `NOT` gates plus at most two constants. -/
  size_le : c.size ≤ c.program.cost binaryCost + Nat.clog 2 (t₂ - t₁) + 2
  /-- `O(log² n)` circuit depth bound. -/
  depth_le : c.depth ≤ windowedInverterDepthBound n (t₂ - t₁)
  /-- Pointwise inversion on all inputs with Hamming weight in `[t₁, t₂)`. -/
  eval_inv : ∀ x : BitString n, t₁ ≤ weight x → weight x < t₂ →
    ∀ i : Fin n, c.eval interpretation x i = !(x i)

/-- Full specification of `windowedInverter`: exact `Nat.clog 2 (t₂ - t₁)` `NOT` gates,
`O(n log² n)` binary gates, `size ≤ binaryCost + notCost + 2`, `O(log² n)` depth, and pointwise
inversion on `{x : BitString n | t₁ ≤ weight x ∧ weight x < t₂}`. -/
theorem windowedInverter_spec {n t₁ t₂ : ℕ} (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1) :
    WindowedInverterSpec n t₁ t₂ (windowedInverter n t₁ t₂) := by
  unfold windowedInverter
  split_ifs with hn h0 h1
  · -- Degenerate `n = 0` case
    subst hn
    have hw : t₂ - t₁ = 1 := by omega
    exact
      { notCost_eq := by simp only [hw, Circuit.id, circuit_simps, Nat.clog_one_right]
        binaryCost_le := by simp only [Circuit.id, circuit_simps, Nat.zero_le]
        size_le := by simp [Circuit.id]
        depth_le := by simp [Circuit.id]
        eval_inv := fun _ _ _ i => i.elim0 }
  · -- Boundary slice `[0, 1)`: constant-`true` output
    rcases h0 with ⟨hw, rfl⟩
    refine
      { notCost_eq := by
          simp only [hw, circuit_simps, cost_constGate, notCost_const, Nat.add_zero,
            Nat.clog_one_right]
        binaryCost_le := by
          simp only [circuit_simps, cost_constGate, binaryCost_const, Nat.add_zero, Nat.zero_le]
        size_le := by simp [circuit_simps]
        depth_le := by circuit_bound [depth_constGate]
        eval_inv := fun x _ hhi i => ?_ }
    have hxi : x i = false := by
      by_contra h
      have : 0 < weight x := Finset.card_pos.2
        ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h⟩⟩
      omega
    simp [hxi]
  · -- Boundary slice `[n, n + 1)`: constant-`false` output
    rcases h1 with ⟨hw, rfl⟩
    refine
      { notCost_eq := by
          simp only [hw, circuit_simps, cost_constGate, notCost_const, Nat.add_zero,
            Nat.clog_one_right]
        binaryCost_le := by
          simp only [circuit_simps, cost_constGate, binaryCost_const, Nat.add_zero, Nat.zero_le]
        size_le := by simp [circuit_simps]
        depth_le := by circuit_bound [depth_constGate]
        eval_inv := fun x hlo _ i => ?_ }
    have hxi : x i = true := by
      by_contra h
      have hcard := card_filter_eq_false_eq_card_sub_weight x
      have hpos : 0 < (Finset.univ.filter fun j => x j = false).card :=
        Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Bool.eq_false_iff.2 h⟩⟩
      have := weight_le_length x
      rw [Fintype.card_fin] at hcard
      omega
    simp [hxi]
  · -- General interior/multi-slice case: project the first `n` wires of `windowedInverterBundle`
    have hB := windowedInverterBundle_spec (n := n) ht₁ ht₂
    refine
      { notCost_eq := hB.notCost_eq
        binaryCost_le := hB.binaryCost_le
        size_le := by
          simpa only [Circuit.comapOutputs_size, Circuit.comapOutputs_program] using hB.size_eq.le
        depth_le := by
          refine ((Circuit.depth_le_iff _).2 fun i => ?_).trans hB.depth_le
          exact (windowedInverterBundle n t₁ t₂).outputDepths_le_depth
            ⟨i.val, lt_of_lt_of_le i.isLt
              (Nat.le_trans (Nat.le_add_right n 2) (Nat.le_add_right _ _))⟩
        eval_inv := fun x hlo hhi i => hB.eval_inv x hlo hhi i }

/-! ### Markov pigeonhole lower bounds -/

section ChainLowerBound

variable {n m : ℕ}

private theorem isChain_ofFn_le :
    ∀ {w : ℕ} (chain : Fin w → BitString n),
      (∀ a b : Fin w, a.val < b.val → ∀ i : Fin n, chain a i = true → chain b i = true) →
      (List.ofFn chain).IsChain (· ≤ ·)
  | 0, _, _ => List.IsChain.nil
  | 1, _, _ => List.IsChain.singleton _
  | w + 2, chain, hmono => by
    rw [List.ofFn_succ, List.ofFn_succ, List.isChain_cons_cons]
    refine ⟨fun i => ?_, ?_⟩
    · cases h0 : chain 0 i with
      | false => exact Bool.false_le _
      | true => rw [hmono 0 (Fin.succ 0) (by simp) i h0]
    · have htail : chain (Fin.succ 0) :: List.ofFn (fun i : Fin w => chain i.succ.succ) =
          List.ofFn (fun j : Fin (w + 1) => chain j.succ) :=
        (List.ofFn_succ (f := fun j : Fin (w + 1) => chain j.succ)).symm
      rw [htail]
      exact isChain_ofFn_le (fun j => chain j.succ)
        (fun a b hab => hmono a.succ b.succ (Nat.succ_lt_succ hab))

private theorem chainDecrease_ofFn_eq (target : BitString n → BitString m) :
    ∀ {w : ℕ} (chain : Fin w → BitString n),
      (∀ a b : Fin w, a.val < b.val → ∃ j : Fin m, target (chain a) j = true ∧
        target (chain b) j = false) →
      chainDecrease target (List.ofFn chain) = w - 1
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | w + 2, chain, hdrop => by
    rw [List.ofFn_succ, List.ofFn_succ, chainDecrease]
    have hnotle : ¬ target (chain 0) ≤ target (chain (Fin.succ 0)) := by
      intro hle
      obtain ⟨j, h0, h1⟩ := hdrop 0 (Fin.succ 0) (by simp)
      have hj := hle j
      rw [h0, h1] at hj
      exact Bool.noConfusion (le_antisymm hj (Bool.false_le true))
    have htail : chain (Fin.succ 0) :: List.ofFn (fun i : Fin w => chain i.succ.succ) =
        List.ofFn (fun j : Fin (w + 1) => chain j.succ) :=
      (List.ofFn_succ (f := fun j : Fin (w + 1) => chain j.succ)).symm
    simp only [hnotle, ↓reduceIte, htail]
    rw [chainDecrease_ofFn_eq target (fun j => chain j.succ)
      (fun a b hab => hdrop a.succ b.succ (Nat.succ_lt_succ hab))]
    omega

/-- **Markov pigeonhole lower bound along a monotone chain** [Markov1958]: if every strictly ordered
pair `a < b` on a pointwise-increasing `w`-element chain drops from `true` to `false` on some output
coordinate of `c`, then `Nat.clog 2 w ≤ c.program.cost notCost`. -/
theorem clog_le_notCost_of_chain_drop {w : ℕ} (c : Circuit signature n m)
    (chain : Fin w → BitString n)
    (hmono : ∀ a b : Fin w, a.val < b.val → ∀ i : Fin n, chain a i = true → chain b i = true)
    (hdrop : ∀ a b : Fin w, a.val < b.val →
      ∃ j : Fin m, c.eval interpretation (chain a) j = true ∧
        c.eval interpretation (chain b) j = false) :
    Nat.clog 2 w ≤ c.program.cost notCost := by
  have hlt : w - 1 < 2 ^ c.program.cost notCost := by
    rw [← chainDecrease_ofFn_eq (c.eval interpretation) chain hdrop]
    exact (chainDecrease_le_decrease (c.eval interpretation) (isChain_ofFn_le chain hmono)).trans_lt
      (decrease_lt_two_pow_notCost c)
  exact (Nat.clog_le_iff_le_pow (by decide)).2 (by omega)

end ChainLowerBound

/-- **Markov pigeonhole sharpness** [Markov1958]: every canonical `Circuit Boolean.signature n n`
inverting all coordinates on `{x : BitString n | t₁ ≤ weight x ∧ weight x < t₂}` uses at least
`Nat.clog 2 (t₂ - t₁)` negation gates. -/
theorem clog_le_notCost_of_invertsOn {n t₁ t₂ : ℕ} (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1)
    (c : Circuit signature n n)
    (hinv : ∀ x : BitString n, t₁ ≤ weight x → weight x < t₂ →
      ∀ i : Fin n, c.eval interpretation x i = !(x i)) :
    Nat.clog 2 (t₂ - t₁) ≤ c.program.cost notCost := by
  let chain : Fin (t₂ - t₁) → BitString n := fun r i => decide (i.val < t₁ + r.val)
  refine clog_le_notCost_of_chain_drop c chain (fun a b hab i hi => ?_) (fun a b hab => ?_)
  · simp only [chain, decide_eq_true_eq] at hi ⊢
    omega
  · refine ⟨⟨t₁ + a.val, by omega⟩, ?_, ?_⟩
    · have hwa : weight (chain a) = t₁ + a.val := weight_decide_lt (by omega)
      rw [hinv (chain a) (by omega) (by omega)]
      simp [chain]
    · have hwb : weight (chain b) = t₁ + b.val := weight_decide_lt (by omega)
      rw [hinv (chain b) (by omega) (by omega)]
      simp [chain, hab]

/-! ### Classical special cases and constant-free boundary -/

/-- **Berkowitz (1982) single-slice recovery** [Berkowitz1982]: over `Boolean.signature` (with
constants), `windowedInverter n t₁ (t₁ + 1)` inverts all inputs of a fixed Hamming weight `t₁ ≤ n`
and uses `0` `NOT` gates. -/
theorem berkowitz_slice_inverter {n t₁ : ℕ} (ht₁ : t₁ ≤ n) :
    (windowedInverter n t₁ (t₁ + 1)).program.cost notCost = 0 ∧
    ∀ x : BitString n, weight x = t₁ →
      ∀ i : Fin n, (windowedInverter n t₁ (t₁ + 1)).eval interpretation x i = !(x i) := by
  have h := windowedInverter_spec (n := n) (t₁ := t₁) (t₂ := t₁ + 1) (by omega) (by omega)
  refine ⟨by simpa using h.notCost_eq, fun x hx i => h.eval_inv x (by omega) (by omega) i⟩

/-- **Constant-free boundary caveat:** over the strictly constant-free De Morgan basis
`Boolean.DeMorgan.signature` (`{∧, ∨, ¬}` with no constants), every `0`-`NOT` program maps any
constant vector `fun _ => b` to `b`, so inverting `0^n` or `1^n` (`n ≥ 1`) requires at least `1`
`NOT` gate (unlike `berkowitz_slice_inverter`, which uses `.const` at `t₁ = 0` and `t₁ = n`). -/
theorem one_le_deMorgan_notCost_of_inverts_const {n : ℕ} (hn : 1 ≤ n) (b : Bool)
    (c : Circuit DeMorgan.signature n n)
    (hinv : ∀ i : Fin n, c.eval DeMorgan.interpretation (fun _ => b) i = !b) :
    1 ≤ c.program.cost (notCost ∘ DeMorgan.toBoolean) := by
  by_contra hlt
  have h0 : c.program.cost (notCost ∘ DeMorgan.toBoolean) = 0 := by omega
  -- Every wire of a `0`-`NOT` constant-free De Morgan program preserves constant `b`
  have hconst : ∀ {g : ℕ} (p : Program DeMorgan.signature n g),
      p.cost (notCost ∘ DeMorgan.toBoolean) = 0 →
      ∀ w : Wire n g, p.trace DeMorgan.interpretation (fun _ => b) w = b := by
    intro g p hp w
    induction p with
    | empty =>
      cases w with
      | input _ => rfl
      | gate j => exact j.elim0
    | gate q line ih =>
      rw [Program.cost_gate] at hp
      cases w with
      | input _ => rfl
      | gate j =>
        induction j using Fin.lastCases with
        | cast j' =>
          exact (Program.trace_gate_castSucc (interpretation := DeMorgan.interpretation)
            q line _ (.gate j')).trans (ih (by omega) (.gate j'))
        | last =>
          rcases line with ⟨op, ws⟩
          cases op with
          | not =>
            change q.cost (notCost ∘ DeMorgan.toBoolean) + notCost .not = 0 at hp
            rw [notCost_not] at hp
            omega
          | and | or =>
            simp only [Program.trace_gate_last, DeMorgan.interpretation, ih (by omega),
              Bool.and_self, Bool.or_self]
  have h := hconst c.program h0 (c.outputs ⟨0, hn⟩)
  change c.eval DeMorgan.interpretation (fun _ => b) ⟨0, hn⟩ = b at h
  rw [hinv ⟨0, hn⟩] at h
  cases b <;> cases h

/-- Specification of a full `n`-bit negation-limited inverter `c` over `Boolean.signature`. -/
structure MarkovFischerInverterSpec (n : ℕ) (c : Circuit signature n n) : Prop where
  /-- Exact optimal negation count `⌈log₂(n + 1)⌉` [Markov1958]. -/
  notCost_eq : c.program.cost notCost = Nat.clog 2 (n + 1)
  /-- `O(n log² n)` binary-gate upper bound from the Batcher-network construction [Batcher1968]. -/
  binaryCost_le : c.program.cost binaryCost ≤ windowedInverterBinaryBound n (n + 1)
  /-- Total gate count bounded by binary gates plus `NOT` gates plus at most two constants. -/
  size_le : c.size ≤ c.program.cost binaryCost + Nat.clog 2 (n + 1) + 2
  /-- `O(log² n)` circuit depth bound. -/
  depth_le : c.depth ≤ windowedInverterDepthBound n (n + 1)
  /-- Semantic inversion on every `n`-bit input. -/
  computes : c.Computes interpretation (fun x i => !(x i))

/-- **Full negation-limited inverter** (`windowedInverter n 0 (n + 1)`): inverts every `n`-bit
string using exactly `Nat.clog 2 (n + 1)` `NOT` gates (achieving the optimal bound of
[Markov1958]), together with `O(n log² n)` binary gates and `O(log² n)` depth from this
formalization's monotone Batcher sorting-network construction [Batcher1968]. This improves on the
quadratic-size inverter of [Fischer1975] and matches the `O(n log² n)`-size, `O(log² n)`-depth
Batcher-based construction of Tanaka–Nishino (STOC 1994); the journal version
[BealsNishinoTanaka1998] further achieves `O(n log n)` size and `O(log n)` depth via AKS sorting
networks. -/
theorem markovFischer_inverter (n : ℕ) :
    MarkovFischerInverterSpec n (windowedInverter n 0 (n + 1)) := by
  have h := windowedInverter_spec (n := n) (t₁ := 0) (t₂ := n + 1) (by omega) le_rfl
  exact
    { notCost_eq := by simpa using h.notCost_eq
      binaryCost_le := by simpa using h.binaryCost_le
      size_le := by simpa using h.size_le
      depth_le := by simpa using h.depth_le
      computes := fun x => funext fun i =>
        h.eval_inv x (Nat.zero_le _) (Nat.lt_succ_of_le (weight_le_length x)) i }

end Cslib.Circuits.Boolean.MarkovFischer
