/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter
public import CslibFrontier.Computability.Circuit.Monotone.DualRail
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.BitString.Weight.ZeroExtend
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Fischer's negation-limited circuit compilation and Hamming-weight band compilation

This module lifts the canonical windowed truncated inverter
(`Cslib.Circuits.Boolean.MarkovFischer.windowedInverter` / `windowedInverterBundle`) to general
De Morgan circuits over `Cslib.Circuits.Boolean.signature` by reusing the existing canonical
dual-rail translation `Cslib.Circuits.Monotone.dualRail` and monotone embedding
`Cslib.Circuits.Monotone.toDeMorgan` [Goldschlager1977].

Every result works directly on `Cslib.Circuits.Circuit Boolean.signature` (the full De Morgan
basis `{false, true, ∧, ∨, ¬}`, with constants included and counted in `size` while excluded from
`binaryCost` and `notCost`).

The dual-rail compilation scheme follows [Fischer1975] (whose original quadratic-size inverter
yielded size `2 * c.size + O(n² log² n)`); instantiating it with this formalization's monotone
Batcher-network inverter (`WindowedInverter.lean`, [Batcher1968]) yields exact `Nat.clog 2 (n + 1)`
negation gates [Markov1958], `2 * c.size + O(n log² n)` size, and `c.depth + O(log² n)` depth
(matching Tanaka–Nishino, STOC 1994; the journal version [BealsNishinoTanaka1998] further achieves
`2 * c.size + O(n log n)` size and `c.depth + O(log n)` depth via AKS sorting networks).

## Main definitions

* `Cslib.Circuits.Boolean.MarkovFischer.fischerCompile`: compiles any `n`-input `m`-output
  canonical De Morgan circuit into an equivalent circuit with exactly `Nat.clog 2 (n + 1)`
  negation gates [Markov1958], combining [Fischer1975]'s dual-rail compilation scheme with this
  formalization's Batcher-network inverter.
* `Cslib.Circuits.Boolean.MarkovFischer.FischerCompileSpec`: structured specification bundling
  exact `NOT` cost, binary cost, size, depth, and semantic equivalence for `fischerCompile`.
* `Cslib.Circuits.Boolean.MarkovFischer.bandLowerExt`,
  `Cslib.Circuits.Boolean.MarkovFischer.bandUpperExt`,
  `Cslib.Circuits.Boolean.MarkovFischer.bandEval`,
  `Cslib.Circuits.Boolean.MarkovFischer.compileBand`: compiles a single-output De Morgan circuit
  on a Hamming-weight band `[t₁, t₂)` with arbitrary constant boundary polarities `(cLo, cHi)`
  using a single extended `windowedInverterBundle` and two binary combiner gates.
* `Cslib.Circuits.Boolean.MarkovFischer.CompileBandSpec`: structured specification bundling exact
  extended-window `NOT` cost, binary cost, size, depth, and pointwise evaluation for `compileBand`.

## Main results

* `Cslib.Circuits.Boolean.MarkovFischer.fischerCompile_spec`: exact `notCost = Nat.clog 2 (n + 1)`
  [Markov1958] via [Fischer1975]'s dual-rail scheme (originally `2 * c.size + O(n² log² n)` size),
  with `2 * c.size + O(n log² n)` size/binary cost and `c.depth + O(log² n)` depth from this
  formalization's Batcher-network inverter [Batcher1968] (matching Tanaka–Nishino STOC 1994; cf.
  [BealsNishinoTanaka1998] for `O(n log n)` / `O(log n)` via AKS), and semantic equivalence for
  every `n m : ℕ` (including `n = 0`).
* `Cslib.Circuits.Boolean.MarkovFischer.compileBand_spec`: exact extended-window `notCost`,
  size/binary-cost/depth bounds, and correctness across all four boundary polarities `(cLo, cHi)`.
* `Cslib.Circuits.Boolean.MarkovFischer.clog_le_notCost_of_maskedBandInverter`: Markov pigeonhole
  sharpness for an `n`-output inverter forced to `false` on weight `t₂`.

## Implementation notes

Both `fischerCompile_spec` and `compileBand_spec` return `Prop`-valued structures
(`FischerCompileSpec` and `CompileBandSpec`) reusing the `@[expose] abbrev` bounds
`windowedInverterBinaryBound` and `windowedInverterDepthBound`, so callers inspect every resource
and correctness guarantee by field name without positional conjunction projections or `let`
bindings inside theorem statements.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
* [L. M. Goldschlager, *The monotone and planar circuit value problems are log space complete
  for P*][Goldschlager1977]
* [A. A. Markov, *On the inversion complexity of a system of functions*][Markov1958]
-/

public section

namespace Cslib.Circuits.Boolean.MarkovFischer

open Cslib.BitString
open Cslib.Circuits
open Cslib.Circuits.Boolean

/-! ### Cost and wiring helpers for `Monotone.dualRail` -/

/-- Embedding a monotone program into the De Morgan basis introduces no NOT gates. -/
theorem cost_notCost_mapOp_toDeMorgan {n g : ℕ} (p : Program Monotone.signature n g) :
    (p.mapOp Monotone.toDeMorgan).cost notCost = 0 := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    rw [Program.mapOp_gate, Program.cost_gate, ih, Nat.zero_add, Line.mapOp_op]
    cases line.op <;> rfl

/-- Interleave positive and negative signals after a leading true wire. -/
def mkRailWiring (n : ℕ) : Fin (2 * n + 1) → Fin (n + n + 1) := fun j =>
  if hj0 : j.val = 0 then ⟨n + n, by omega⟩
  else if j.val % 2 = 1 then ⟨(j.val - 1) / 2, by omega⟩
  else ⟨n + (j.val - 1) / 2, by omega⟩

/-- With exact complements this wiring produces the canonical dual-rail input. -/
theorem eval_mkRailWiring {n : ℕ} (x inv : BitString n)
    (hinv : ∀ i : Fin n, inv i = !(x i)) :
    Fin.append (Fin.append x inv) (fun _ : Fin 1 => true) ∘ mkRailWiring n =
      Monotone.railBitString x := by
  funext j
  simp only [Function.comp_apply, mkRailWiring, Monotone.railBitString]
  split_ifs with hj0 hodd
  · have h1 : (⟨n + n, by omega⟩ : Fin (n + n + 1)) = Fin.natAdd (n + n) 0 := Fin.ext rfl
    rw [h1, Fin.append_right, hj0, Monotone.getD_railBits_zero]
  · have hi : (j.val - 1) / 2 < n := by omega
    have hiLen : (j.val - 1) / 2 < (List.ofFn x).length := by rwa [List.length_ofFn]
    have h1 : (⟨(j.val - 1) / 2, by omega⟩ : Fin (n + n + 1)) =
        Fin.castAdd 1 (Fin.castAdd n ⟨(j.val - 1) / 2, hi⟩) := Fin.ext rfl
    have hj : j.val = Monotone.railWire true ((j.val - 1) / 2) := by
      simp only [Monotone.railWire, ↓reduceIte]
      omega
    rw [h1, Fin.append_left, Fin.append_left]
    conv_rhs => rw [hj]
    rw [Monotone.getD_railBits_true (List.ofFn x) hiLen,
      List.getD_eq_getElem _ _ hiLen, List.getElem_ofFn]
  · have hi : (j.val - 1) / 2 < n := by omega
    have hiLen : (j.val - 1) / 2 < (List.ofFn x).length := by rwa [List.length_ofFn]
    have h1 : (⟨n + (j.val - 1) / 2, by omega⟩ : Fin (n + n + 1)) =
        Fin.castAdd 1 (Fin.natAdd n ⟨(j.val - 1) / 2, hi⟩) := Fin.ext rfl
    have hj : j.val = Monotone.railWire false ((j.val - 1) / 2) := by
      simp only [Monotone.railWire, Bool.false_eq_true, ↓reduceIte]
      omega
    rw [h1, Fin.append_left, Fin.append_right, hinv]
    conv_rhs => rw [hj]
    rw [Monotone.getD_railBits_false (List.ofFn x) hiLen,
      List.getD_eq_getElem _ _ hiLen, List.getElem_ofFn]

private structure DualRailMapOpStats {n m : ℕ} (c : Circuit signature n m) : Prop where
  size_eq : ((Monotone.dualRail c).mapOp Monotone.toDeMorgan).size = 2 * c.size
  notCost_eq : ((Monotone.dualRail c).mapOp Monotone.toDeMorgan).program.cost notCost = 0
  binaryCost_le : ((Monotone.dualRail c).mapOp Monotone.toDeMorgan).program.cost binaryCost ≤
    2 * c.size
  depth_eq : ((Monotone.dualRail c).mapOp Monotone.toDeMorgan).depth = c.depth

private theorem dualRail_mapOp_stats {n m : ℕ} (c : Circuit signature n m) :
    DualRailMapOpStats c :=
  { size_eq := by rw [Circuit.size_mapOp, Monotone.size_dualRail]
    notCost_eq := cost_notCost_mapOp_toDeMorgan _
    binaryCost_le :=
      (((Monotone.dualRail c).program.mapOp Monotone.toDeMorgan).cost_binaryCost_le).trans_eq
        (Monotone.size_dualRail c)
    depth_eq := by rw [Circuit.depth_mapOp, Monotone.depth_dualRail] }

/-! ### General multi-output dual-rail negation-limited circuit compilation -/

/-- **Dual-rail negation-limited circuit compilation** (following [Fischer1975]'s dual-rail
compilation scheme): replaces all negations in any canonical De Morgan circuit
`c : Circuit Boolean.signature n m` with a single full inverter `windowedInverter n 0 (n + 1)`
feeding the dual-rail monotone translation `Monotone.dualRail c` embedded back into
`Boolean.signature` via `Monotone.toDeMorgan` [Goldschlager1977]. -/
def fischerCompile {n m : ℕ} (c : Circuit signature n m) : Circuit signature n m :=
  let inv := windowedInverter n 0 (n + 1)
  let cTrue : Circuit signature n 1 :=
    (Circuit.oneGate (σ := signature) (.const true) id).comp (Circuit.wiring signature Fin.elim0)
  let prep : Circuit signature n (n + n + 1) :=
    ((Circuit.id signature n).append inv).append cTrue
  let mono : Circuit signature (2 * n + 1) m :=
    (Monotone.dualRail c).mapOp Monotone.toDeMorgan
  mono.comp ((Circuit.wiring signature (mkRailWiring n)).comp prep)

/-- Specification of a dual-rail negation-limited compiled circuit `f` equivalent to `c`. -/
structure FischerCompileSpec {n m : ℕ} (c f : Circuit signature n m) : Prop where
  /-- Exact optimal negation count `⌈log₂(n + 1)⌉` [Markov1958]. -/
  notCost_eq : f.program.cost notCost = Nat.clog 2 (n + 1)
  /-- `2 * c.size + O(n log² n)` binary-gate upper bound. -/
  binaryCost_le : f.program.cost binaryCost ≤ 2 * c.size + windowedInverterBinaryBound n (n + 1)
  /-- Total gate count bounded by `2 * c.size + O(n log² n) + ⌈log₂(n + 1)⌉ + 3`. -/
  size_le :
    f.size ≤ 2 * c.size + windowedInverterBinaryBound n (n + 1) + Nat.clog 2 (n + 1) + 3
  /-- `c.depth + O(log² n)` circuit depth bound. -/
  depth_le : f.depth ≤ c.depth + windowedInverterDepthBound n (n + 1)
  /-- Exact semantic equivalence with `c`. -/
  computes : f.Computes interpretation (c.eval interpretation)

/-- Full specification of `fischerCompile`: for every canonical De Morgan circuit
`c : Circuit Boolean.signature n m` (including `n = 0`), `fischerCompile c` computes the exact
same Boolean function with exactly `Nat.clog 2 (n + 1)` negation gates (matching [Markov1958]),
`2 * c.size + O(n log² n)` binary gates and total size, and `c.depth + O(log² n)` depth.

The dual-rail compilation scheme follows [Fischer1975] (whose original quadratic-size inverter gave
size `2 * c.size + O(n² log² n)`); the `O(n log² n)` additive size and `O(log² n)` additive depth
come from this formalization's Batcher-network inverter (`windowedInverter`, [Batcher1968]),
matching Tanaka–Nishino (STOC 1994) (whose journal version [BealsNishinoTanaka1998] further
achieves `2 * c.size + O(n log n)` size and `c.depth + O(log n)` depth via AKS sorting networks).
-/
theorem fischerCompile_spec {n m : ℕ} (c : Circuit signature n m) :
    FischerCompileSpec c (fischerCompile c) := by
  obtain ⟨hnot, hbin, hsz, hd, hev⟩ := markovFischer_inverter n
  obtain ⟨hmono_sz, hmono_not, hmono_bin, hmono_d⟩ := dualRail_mapOp_stats c
  have cost_fc (f : Boolean.Op → ℕ) :
      (fischerCompile c).program.cost f =
        (windowedInverter n 0 (n + 1)).program.cost f + f (.const true) +
          ((Monotone.dualRail c).mapOp Monotone.toDeMorgan).program.cost f := by
    simp only [fischerCompile, Circuit.id, circuit_simps, Nat.zero_add, Nat.add_zero]
  refine
    { notCost_eq := by
        rw [cost_fc notCost, notCost_const, hnot, hmono_not]
        simp only [Nat.add_zero]
      binaryCost_le := by
        rw [cost_fc binaryCost, binaryCost_const]
        linarith [hbin, hmono_bin]
      size_le := by
        simp only [fischerCompile, Circuit.id, circuit_simps, hmono_sz]
        omega
      depth_le := by circuit_bound [fischerCompile, Circuit.id]
      computes := ?_ }
  intro x
  funext j
  simp only [fischerCompile, Circuit.id, circuit_simps, Function.comp_id]
  have hct : (Circuit.oneGate (σ := signature) (.const true) id).eval interpretation
      (x ∘ Fin.elim0) = fun _ => true :=
    funext fun i => by
      fin_cases i
      simp [Circuit.eval_oneGate, interpretation]
  rw [hct, eval_mkRailWiring x _ (fun i => congrFun (hev x) i),
    Circuit.eval_mapOp (I := Monotone.interpretation), Monotone.eval_dualRail]

/-! ### Four-polarity Hamming-weight band compilation -/

/-- Extended lower endpoint needed when forcing constant `cLo = true` below a nonempty prefix
`t₁ ≥ 1`. -/
@[expose] def bandLowerExt (t₁ : ℕ) (cLo : Bool) : ℕ :=
  if cLo && decide (1 ≤ t₁) then t₁ - 1 else t₁

/-- Extended upper endpoint needed when forcing constant `cHi = false` above a nonempty suffix
`t₂ ≤ n`. -/
@[expose] def bandUpperExt (n t₂ : ℕ) (cHi : Bool) : ℕ :=
  if !cHi && decide (t₂ ≤ n) then t₂ + 1 else t₂

section BandEval

variable {n : ℕ} (cLo cHi : Bool)

/-- Piecewise Hamming-weight band function: `cLo` for `weight x < t₁`, `h x` for
`t₁ ≤ weight x < t₂`, and `cHi` for `t₂ ≤ weight x`. -/
@[expose] def bandEval (t₁ t₂ : ℕ) (h : BooleanFunction n) (x : BitString n) : Bool :=
  if weight x < t₁ then cLo else if weight x < t₂ then h x else cHi

/-- Below the lower threshold `t₁`, `bandEval` returns `cLo`. -/
@[simp] theorem bandEval_of_weight_lt {t₁ t₂ : ℕ}
    (h : BooleanFunction n) {x : BitString n} (hx : weight x < t₁) :
    bandEval cLo cHi t₁ t₂ h x = cLo := by
  simp only [bandEval, hx, ↓reduceIte]

/-- Inside the Hamming-weight band `[t₁, t₂)`, `bandEval` returns `h x`. -/
@[simp] theorem bandEval_of_le_of_lt {t₁ t₂ : ℕ}
    (h : BooleanFunction n) {x : BitString n} (hlo : t₁ ≤ weight x) (hhi : weight x < t₂) :
    bandEval cLo cHi t₁ t₂ h x = h x := by
  simp only [bandEval, not_lt.mpr hlo, hhi, ↓reduceIte]

/-- At or above the upper threshold `t₂` (with `t₁ ≤ t₂`), `bandEval` returns `cHi`. -/
@[simp] theorem bandEval_of_le_weight {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (h : BooleanFunction n) {x : BitString n} (hx : t₂ ≤ weight x) :
    bandEval cLo cHi t₁ t₂ h x = cHi := by
  have h1 : ¬ weight x < t₁ := by omega
  have h2 : ¬ weight x < t₂ := by omega
  simp only [bandEval, h1, h2, ↓reduceIte]

end BandEval

/-- Zero-gate selection of the monotone threshold bit `decide (k ≤ weight x)` from
`(x, bundle, false, true)` where `bundle` carries the descending sorted root array at offset
`n + 2`. -/
private def thrWire (n k : ℕ) : Fin (n + (n + 2 + 2 ^ Nat.clog 2 n) + 2) :=
  let P := 2 ^ Nat.clog 2 n
  if k = 0 then ⟨n + (n + 2 + P) + 1, by omega⟩
  else if hk : k ≤ P then ⟨n + (n + 2 + (k - 1)), by omega⟩
  else ⟨n + (n + 2 + P), by omega⟩

/-- Two-gate monotone combiner wiring `(a0, z1, thr1, thr2, rH)` into the exact boundary
combination for `(needLo, needHi)`. -/
private def bandCombiner (needLo needHi : Bool) : Circuit signature 5 1 :=
  let gAnd : Circuit signature 2 1 := Circuit.oneGate (σ := signature) .and id
  let gOr : Circuit signature 2 1 := Circuit.oneGate (σ := signature) .or id
  match needLo, needHi with
  | false, false =>
      let inner := gAnd.comp (Circuit.wiring signature ![2, 4])
      gOr.comp ((Circuit.wiring signature fun _ : Fin 1 => (3 : Fin 5)).append inner)
  | false, true =>
      let inner := gAnd.comp (Circuit.wiring signature ![1, 4])
      gAnd.comp ((Circuit.wiring signature fun _ : Fin 1 => (2 : Fin 5)).append inner)
  | true, false =>
      let inner := gOr.comp (Circuit.wiring signature ![3, 4])
      gOr.comp ((Circuit.wiring signature fun _ : Fin 1 => (0 : Fin 5)).append inner)
  | true, true =>
      let inner := gAnd.comp (Circuit.wiring signature ![1, 4])
      gOr.comp ((Circuit.wiring signature fun _ : Fin 1 => (0 : Fin 5)).append inner)

private structure BandCombinerSpec (needLo needHi : Bool) (c : Circuit signature 5 1) : Prop where
  size_eq : c.size = 2
  binaryCost_eq : c.program.cost binaryCost = 2
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ 2
  eval_eq : ∀ v : BitString 5, c.eval interpretation v 0 =
    match needLo, needHi with
    | false, false => v 3 || (v 2 && v 4)
    | false, true => v 2 && (v 1 && v 4)
    | true, false => v 0 || (v 3 || v 4)
    | true, true => v 0 || (v 1 && v 4)

private theorem bandCombiner_spec (needLo needHi : Bool) :
    BandCombinerSpec needLo needHi (bandCombiner needLo needHi) := by
  cases needLo <;> cases needHi <;>
    refine
      { size_eq := by decide
        binaryCost_eq := by decide
        notCost_eq := by decide
        depth_le := by decide
        eval_eq := fun v => ?_ }
  all_goals
    simp only [bandCombiner, circuit_simps, interpretation, id_eq]
    have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 0 := rfl
    have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
    rw [h0, Fin.append_left, h1, Fin.append_right]
    simp only [circuit_simps, interpretation, id_eq, Matrix.cons_val_fin_one]

private theorem bandCombiner_correct (cLo cHi : Bool) {n t₁ t₂ wt : ℕ}
    (ht₁ : t₁ < t₂) (hwt : wt ≤ n) (a0 z1 rH hVal : Bool)
    (ha0 : cLo = true → 1 ≤ t₁ → a0 = decide (wt < t₁))
    (hz1 : cHi = false → t₂ ≤ n → z1 = decide (wt < t₂))
    (hrH : t₁ ≤ wt → wt < t₂ → rH = hVal) :
    (match cLo && decide (1 ≤ t₁), !cHi && decide (t₂ ≤ n) with
    | false, false => decide (t₂ ≤ wt) || (decide (t₁ ≤ wt) && rH)
    | false, true => decide (t₁ ≤ wt) && (z1 && rH)
    | true, false => a0 || (decide (t₂ ≤ wt) || rH)
    | true, true => a0 || (z1 && rH)) =
      if wt < t₁ then cLo else if wt < t₂ then hVal else cHi := by
  by_cases h1 : wt < t₁
  · -- Below lower threshold `t₁`
    have h1t : 1 ≤ t₁ := by omega
    have hlt1 : decide (t₁ ≤ wt) = false := decide_eq_false (by omega)
    have hlt2 : decide (t₂ ≤ wt) = false := decide_eq_false (by omega)
    cases cLo <;> cases cHi <;> by_cases ht2n : t₂ ≤ n <;>
      simp [h1, h1t, hlt1, hlt2, ht2n]
    all_goals simp [ha0 rfl h1t, h1]
  · by_cases h2 : wt < t₂
    · -- Inside the Hamming-weight band `[t₁, t₂)`
      have hge1 : decide (t₁ ≤ wt) = true := decide_eq_true (by omega)
      have hlt2 : decide (t₂ ≤ wt) = false := decide_eq_false (by omega)
      have hr : rH = hVal := hrH (by omega) h2
      cases cLo <;> cases cHi <;> by_cases h1t : 1 ≤ t₁ <;> by_cases ht2n : t₂ ≤ n <;>
        simp [h1, h2, hge1, hlt2, h1t, ht2n, hr]
      all_goals try simp [ha0 rfl h1t, h1]
      all_goals simp [hz1 rfl ht2n, h2]
    · -- At or above upper threshold `t₂`
      have ht2n : t₂ ≤ n := by omega
      have hge1 : decide (t₁ ≤ wt) = true := decide_eq_true (by omega)
      have hge2 : decide (t₂ ≤ wt) = true := decide_eq_true (by omega)
      cases cLo <;> cases cHi <;> by_cases h1t : 1 ≤ t₁ <;>
        simp [h1, h2, ht2n, hge1, hge2, h1t]
      all_goals try simp [ha0 rfl h1t, h1]
      all_goals simp [hz1 rfl ht2n, h2]

private def bandToDualWiring (n : ℕ) :
    Fin (2 * n + 1) → Fin (n + (n + 2 + 2 ^ Nat.clog 2 n) + 2) :=
  let P := 2 ^ Nat.clog 2 n
  fun j =>
    if hj0 : j.val = 0 then Fin.natAdd (n + (n + 2 + P)) 1
    else if j.val % 2 = 1 then
      Fin.castAdd 2 (Fin.castAdd (n + 2 + P) ⟨(j.val - 1) / 2, by omega⟩)
    else
      Fin.castAdd 2 (Fin.natAdd n
        (Fin.castAdd P (Fin.castAdd 2 ⟨(j.val - 1) / 2, by omega⟩)))

private theorem eval_thrWire {n : ℕ} (x : BitString n)
    (bv : BitString (n + 2 + 2 ^ Nat.clog 2 n))
    (hroot : ∀ i : Fin (2 ^ Nat.clog 2 n),
      bv ⟨n + 2 + i.val, Nat.add_lt_add_left i.isLt (n + 2)⟩ = decide (i.val < weight x))
    (k : ℕ) :
    Fin.append (Fin.append x bv) ![false, true] (thrWire n k) = decide (k ≤ weight x) := by
  have hnP : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  dsimp only [thrWire]
  split_ifs with hk0 hkP
  · subst hk0
    have h1 : (⟨n + (n + 2 + 2 ^ Nat.clog 2 n) + 1, by omega⟩ :
        Fin (n + (n + 2 + 2 ^ Nat.clog 2 n) + 2)) =
        Fin.natAdd (n + (n + 2 + 2 ^ Nat.clog 2 n)) 1 := Fin.ext rfl
    rw [h1, Fin.append_right]
    simp
  · have hkm : k - 1 < 2 ^ Nat.clog 2 n := by omega
    have h1 : (⟨n + (n + 2 + (k - 1)), by omega⟩ :
        Fin (n + (n + 2 + 2 ^ Nat.clog 2 n) + 2)) =
        Fin.castAdd 2 (Fin.natAdd n ⟨n + 2 + (k - 1), Nat.add_lt_add_left hkm (n + 2)⟩) :=
      Fin.ext rfl
    rw [h1, Fin.append_left, Fin.append_right, hroot ⟨k - 1, hkm⟩]
    refine decide_eq_decide.2 ?_
    dsimp only
    omega
  · have h1 : (⟨n + (n + 2 + 2 ^ Nat.clog 2 n), by omega⟩ :
        Fin (n + (n + 2 + 2 ^ Nat.clog 2 n) + 2)) =
        Fin.natAdd (n + (n + 2 + 2 ^ Nat.clog 2 n)) 0 := Fin.ext rfl
    rw [h1, Fin.append_right]
    simp only [Matrix.cons_val_zero]
    have := weight_le_length x
    exact Bool.eq_iff_iff.2 (by
      simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff, not_le]
      omega)

private theorem eval_bandToDualWiring {n : ℕ} (x : BitString n)
    (bv : BitString (n + 2 + 2 ^ Nat.clog 2 n))
    (hinv : ∀ i : Fin n,
      bv ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right n 2)
        (Nat.le_add_right _ _))⟩ = !(x i)) :
    Fin.append (Fin.append x bv) ![false, true] ∘ bandToDualWiring n =
      Monotone.railBitString x := by
  let inv : BitString n := fun i =>
    bv ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right n 2)
      (Nat.le_add_right _ _))⟩
  rw [← eval_mkRailWiring x inv hinv]
  set P := 2 ^ Nat.clog 2 n
  funext j
  simp only [Function.comp_apply, bandToDualWiring, mkRailWiring]
  split_ifs with hj0 hodd
  · have h2 : (⟨n + n, by omega⟩ : Fin (n + n + 1)) = Fin.natAdd (n + n) 0 := Fin.ext rfl
    rw [h2]
    simp
  · have hi : (j.val - 1) / 2 < n := by
      have := j.isLt
      omega
    have h2 : (⟨(j.val - 1) / 2, by omega⟩ : Fin (n + n + 1)) =
        Fin.castAdd 1 (Fin.castAdd n ⟨(j.val - 1) / 2, hi⟩) := Fin.ext rfl
    rw [h2]
    simp only [Fin.append_left]
  · have hi : (j.val - 1) / 2 < n := by
      have := j.isLt
      omega
    have h2 : (⟨n + (j.val - 1) / 2, by omega⟩ : Fin (n + n + 1)) =
        Fin.castAdd 1 (Fin.natAdd n ⟨(j.val - 1) / 2, hi⟩) := Fin.ext rfl
    rw [h2]
    simp only [Fin.append_left, Fin.append_right, inv]
    rfl

/-- **Four-polarity Hamming-weight band compiler**: compiles a single-output De Morgan circuit `cH`
to compute `bandEval cLo cHi t₁ t₂ (fun x => cH.eval interpretation x 0)` using a single extended
`windowedInverterBundle n (bandLowerExt t₁ cLo) (bandUpperExt n t₂ cHi)`, the dual-rail monotone
translation `Monotone.dualRail cH`, two shared constants, and two binary combiner gates. -/
def compileBand {n : ℕ} (cLo cHi : Bool) (t₁ t₂ : ℕ) (cH : Circuit signature n 1) :
    Circuit signature n 1 :=
  let needLo := cLo && decide (1 ≤ t₁)
  let needHi := !cHi && decide (t₂ ≤ n)
  let t₁' := bandLowerExt t₁ cLo
  let t₂' := bandUpperExt n t₂ cHi
  let P := 2 ^ Nat.clog 2 n
  let bundle := windowedInverterBundle n t₁' t₂'
  let consts : Circuit signature n 2 :=
    ((Circuit.oneGate (σ := signature) (.const false) id).comp
        (Circuit.wiring signature Fin.elim0)).append
      ((Circuit.oneGate (σ := signature) (.const true) id).comp
        (Circuit.wiring signature Fin.elim0))
  let base : Circuit signature n (n + (n + 2 + P) + 2) :=
    ((Circuit.id signature n).append bundle).append consts
  let rH : Circuit signature (n + (n + 2 + P) + 2) 1 :=
    ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).comp
      (Circuit.wiring signature (bandToDualWiring n))
  let meta4 : Circuit signature (n + (n + 2 + P) + 2) 4 :=
    Circuit.wiring signature ![
      Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 0))),
      Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 1))),
      thrWire n t₁,
      thrWire n t₂]
  (bandCombiner needLo needHi).comp ((meta4.append rH).comp base)

private theorem bandExt_bounds {n t₁ t₂ : ℕ} (cLo cHi : Bool)
    (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1) :
    bandLowerExt t₁ cLo ≤ t₁ ∧ t₂ ≤ bandUpperExt n t₂ cHi ∧
    bandLowerExt t₁ cLo < bandUpperExt n t₂ cHi ∧ bandUpperExt n t₂ cHi ≤ n + 1 := by
  have h1 : bandLowerExt t₁ cLo ≤ t₁ := by
    dsimp only [bandLowerExt]
    split_ifs <;> omega
  have h2 : t₂ ≤ bandUpperExt n t₂ cHi := by
    dsimp only [bandUpperExt]
    split_ifs <;> omega
  have h3 : bandUpperExt n t₂ cHi ≤ n + 1 := by
    dsimp only [bandUpperExt]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    · omega
  exact ⟨h1, h2, by omega, h3⟩

private theorem compileBand_eval {n : ℕ} (cLo cHi : Bool) {t₁ t₂ : ℕ}
    (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1) (cH : Circuit signature n 1) (x : BitString n) :
    (compileBand cLo cHi t₁ t₂ cH).eval interpretation x 0 =
      bandEval cLo cHi t₁ t₂ (fun y => cH.eval interpretation y 0) x := by
  set needLo := cLo && decide (1 ≤ t₁)
  set needHi := !cHi && decide (t₂ ≤ n)
  set t₁' := bandLowerExt t₁ cLo
  set t₂' := bandUpperExt n t₂ cHi
  obtain ⟨ht1'_le, ht2_le, ht12', ht2'_le⟩ := bandExt_bounds cLo cHi ht₁ ht₂
  have hbundle := windowedInverterBundle_spec (n := n) (t₁ := t₁') (t₂ := t₂') ht12' ht2'_le
  have hcomb := bandCombiner_spec needLo needHi
  set P := 2 ^ Nat.clog 2 n
  let bv := (windowedInverterBundle n t₁' t₂').eval interpretation x
  let baseVec : BitString (n + (n + 2 + P) + 2) := Fin.append (Fin.append x bv) ![false, true]
  have hcv : Fin.append
      ((Circuit.oneGate (σ := signature) (.const false) id).eval interpretation (x ∘ Fin.elim0))
      ((Circuit.oneGate (σ := signature) (.const true) id).eval interpretation (x ∘ Fin.elim0)) =
      ![false, true] := by
    funext i
    fin_cases i <;> rfl
  let rHVal : Bool :=
    ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).eval interpretation
      (baseVec ∘ bandToDualWiring n) 0
  let vOut : BitString 5 :=
    Fin.append
      (baseVec ∘ ![
        Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 0))),
        Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 1))),
        thrWire n t₁, thrWire n t₂])
      (fun _ : Fin 1 => rHVal)
  -- Reduce `compileBand` evaluation to the 5-input combiner fed with `vOut`
  have hstep : (compileBand cLo cHi t₁ t₂ cH).eval interpretation x 0 =
      (bandCombiner needLo needHi).eval interpretation vOut 0 := by
    dsimp only [compileBand]
    simp only [Circuit.eval_comp, Circuit.eval_append, Circuit.id, Circuit.eval_wiring,
      Function.comp_id]
    rw [hcv]
    congr 1
    funext k
    cases k using Fin.addCases with
    | left k =>
      simp only [vOut, Fin.append_left, Function.comp_apply]
      rfl
    | right k =>
      fin_cases k
      simp only [vOut, Fin.append_right]
      rfl
  rw [hstep, hcomb.eval_eq]
  have hcorr := bandCombiner_correct cLo cHi ht₁ (weight_le_length x)
    (vOut 0) (vOut 1) rHVal (cH.eval interpretation x 0)
    (fun hcLo h1t => by
      have ht1' : t₁' = t₁ - 1 := by simp [t₁', bandLowerExt, hcLo, h1t]
      change baseVec (Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 0)))) = _
      dsimp only [baseVec]
      rw [Fin.append_left, Fin.append_right]
      exact (hbundle.eval_le_lower (by omega) x).trans
        (decide_eq_decide.2 (ht1'.symm ▸ Nat.le_sub_one_iff_lt h1t)))
    (fun hcHi ht2n => by
      have ht2' : t₂' = t₂ + 1 := by simp [t₂', bandUpperExt, hcHi, ht2n]
      change baseVec (Fin.castAdd 2 (Fin.natAdd n (Fin.castAdd P (Fin.natAdd n 1)))) = _
      dsimp only [baseVec]
      rw [Fin.append_left, Fin.append_right]
      exact (hbundle.eval_le_upper (by omega) x).trans (decide_eq_decide.2 (by omega)))
    (fun hlo hhi => by
      dsimp only [rHVal, baseVec]
      rw [eval_bandToDualWiring x bv (fun i => hbundle.eval_inv x (by omega) (by omega) i),
        Circuit.eval_mapOp (I := Monotone.interpretation), Monotone.eval_dualRail])
  have hv2 : vOut 2 = decide (t₁ ≤ weight x) := eval_thrWire x bv (hbundle.eval_sorted x) t₁
  have hv3 : vOut 3 = decide (t₂ ≤ weight x) := eval_thrWire x bv (hbundle.eval_sorted x) t₂
  have hv4 : vOut 4 = rHVal := rfl
  simpa only [needLo, needHi, hv2, hv3, hv4, bandEval] using hcorr

/-- Specification of a four-polarity Hamming-weight band compiled circuit `c` for `cH` on
`[t₁, t₂)` with boundary polarities `(cLo, cHi)`. -/
structure CompileBandSpec {n : ℕ} (cLo cHi : Bool) (t₁ t₂ : ℕ)
    (cH c : Circuit signature n 1) : Prop where
  /-- Exact extended-window negation count `⌈log₂(t₂' - t₁')⌉`. -/
  notCost_eq :
    c.program.cost notCost = Nat.clog 2 (bandUpperExt n t₂ cHi - bandLowerExt t₁ cLo)
  /-- `2 * cH.size + O(n log² n) + 2` binary-gate upper bound. -/
  binaryCost_le :
    c.program.cost binaryCost ≤
      2 * cH.size + windowedInverterBinaryBound n (bandUpperExt n t₂ cHi - bandLowerExt t₁ cLo) + 2
  /-- Total gate count upper bound including constants and combiner gates. -/
  size_le :
    c.size ≤
      2 * cH.size + windowedInverterBinaryBound n (bandUpperExt n t₂ cHi - bandLowerExt t₁ cLo) +
        Nat.clog 2 (bandUpperExt n t₂ cHi - bandLowerExt t₁ cLo) + 6
  /-- `cH.depth + O(log² n) + 2` circuit depth bound. -/
  depth_le :
    c.depth ≤
      cH.depth + windowedInverterDepthBound n (bandUpperExt n t₂ cHi - bandLowerExt t₁ cLo) + 2
  /-- Exact pointwise evaluation equal to `bandEval cLo cHi t₁ t₂`. -/
  eval_eq : ∀ x : BitString n,
    c.eval interpretation x 0 =
      bandEval cLo cHi t₁ t₂ (fun y => cH.eval interpretation y 0) x

/-- Full specification of `compileBand` across all four boundary polarities `(cLo, cHi)`: exact
extended-window `notCost = Nat.clog 2 (bandUpperExt n t₂ cHi - bandLowerExt t₁ cLo)`,
`O(cH.size + n log² n)` binary cost and total size, `O(cH.depth + log² n)` depth, and exact
evaluation equal to `bandEval cLo cHi t₁ t₂`. -/
theorem compileBand_spec {n : ℕ} (cLo cHi : Bool) {t₁ t₂ : ℕ}
    (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1) (cH : Circuit signature n 1) :
    CompileBandSpec cLo cHi t₁ t₂ cH (compileBand cLo cHi t₁ t₂ cH) := by
  set needLo := cLo && decide (1 ≤ t₁)
  set needHi := !cHi && decide (t₂ ≤ n)
  set t₁' := bandLowerExt t₁ cLo
  set t₂' := bandUpperExt n t₂ cHi
  obtain ⟨_, _, ht12', ht2'_le⟩ := bandExt_bounds cLo cHi ht₁ ht₂
  obtain ⟨hnot, hbin, hsz, hd, _, _, _, _⟩ :=
    windowedInverterBundle_spec (n := n) (t₁ := t₁') (t₂ := t₂') ht12' ht2'_le
  obtain ⟨hcsz, hcbin, hcnot, hcd, _⟩ := bandCombiner_spec needLo needHi
  obtain ⟨hmono_sz, hmono_not, hmono_bin, hmono_d⟩ := dualRail_mapOp_stats cH
  have cost_cb (f : Boolean.Op → ℕ) :
      (compileBand cLo cHi t₁ t₂ cH).program.cost f =
        (windowedInverterBundle n t₁' t₂').program.cost f +
          (f (.const false) + f (.const true)) +
          ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).program.cost f +
          (bandCombiner needLo needHi).program.cost f := by
    simp only [compileBand, Circuit.id, circuit_simps, Nat.zero_add]
    rfl
  refine
    { notCost_eq := by
        rw [cost_cb notCost, notCost_const, notCost_const, hnot, hmono_not, hcnot]
        simp only [Nat.add_zero]
        rfl
      binaryCost_le := by
        rw [cost_cb binaryCost, binaryCost_const, binaryCost_const, hcbin]
        linarith [hbin, hmono_bin]
      size_le := by
        simp only [compileBand, Circuit.id, circuit_simps]
        change 0 + (windowedInverterBundle n t₁' t₂').size + (0 + 1 + (0 + 1)) +
            (0 + (0 + ((Monotone.dualRail cH).mapOp Monotone.toDeMorgan).size)) +
            (bandCombiner needLo needHi).size ≤ _
        rw [hcsz, hmono_sz, hsz]
        linarith [hbin]
      depth_le := by circuit_bound [compileBand, Circuit.id, hmono_d]
      eval_eq := fun x => compileBand_eval cLo cHi ht₁ ht₂ cH x }

/-! ### Masked-band Markov pigeonhole sharpness -/

/-- **Markov pigeonhole sharpness for masked band inverters** [Markov1958]: any canonical
`n`-output circuit `c : Circuit Boolean.signature n n` that inverts every bit on
`t₁ ≤ weight x < t₂` and outputs `false` on every bit at weight `t₂` (`t₂ ≤ n`) requires at least
`Nat.clog 2 (t₂ - t₁ + 1)` negation gates. This matches the negation count of the extended
`[t₁, t₂ + 1)` `windowedInverterBundle` used internally by `compileBand false false t₁ t₂`
(`compileBand` itself is single-output, whereas this lower bound applies to `n`-output masked band
inverters). -/
theorem clog_le_notCost_of_maskedBandInverter {n t₁ t₂ : ℕ} (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n)
    (c : Circuit signature n n)
    (hinv : ∀ x : BitString n, t₁ ≤ weight x → weight x < t₂ →
      ∀ i : Fin n, c.eval interpretation x i = !(x i))
    (hzero : ∀ x : BitString n, weight x = t₂ →
      ∀ i : Fin n, c.eval interpretation x i = false) :
    Nat.clog 2 (t₂ - t₁ + 1) ≤ c.program.cost notCost := by
  let chain : Fin (t₂ - t₁ + 1) → BitString n := fun r i => decide (i.val < t₁ + r.val)
  have hwt (r : Fin (t₂ - t₁ + 1)) : weight (chain r) = t₁ + r.val :=
    weight_decide_lt (by omega)
  refine clog_le_notCost_of_chain_drop c chain (fun _ _ hab _ hi => ?_) (fun a b hab => ?_)
  · have := of_decide_eq_true hi
    exact decide_eq_true (by omega)
  · refine ⟨⟨t₁ + a.val, by omega⟩, ?_, ?_⟩
    · have hwa := hwt a
      rw [hinv (chain a) (by omega) (by omega)]
      simp [chain]
    · have hwb := hwt b
      by_cases hlt : t₁ + b.val < t₂
      · rw [hinv (chain b) (by omega) (by omega)]
        simp [chain, hab]
      · exact hzero (chain b) (by omega) _

end Cslib.Circuits.Boolean.MarkovFischer
