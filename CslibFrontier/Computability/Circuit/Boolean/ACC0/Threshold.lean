/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Decoding
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Muroga
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import Mathlib.Tactic.Positivity

/-!
# `ACC⁰ ∘ THR` circuits: linear threshold bottom layers, weight-counting codes, and simulation

An **`ACC⁰ ∘ THR` circuit** consists of a bottom layer of linear threshold gates (`IntLTF` for
integer weights, `RealLTF` for arbitrary real weights) feeding into a top circuit over the
extended unbounded fan-in basis `Unbounded.extSignature` (`NOT`, unbounded `AND`/`OR`, and `MOD_m`
gates), as in [MurrayWilliams2018], Theorem 1.3.

## Main definitions

* `Cslib.Circuits.Boolean.IntLTF`, `Cslib.Circuits.Boolean.RealLTF`: integer- and real-weight
  linear threshold gates on `n` Boolean inputs, with `eval` (ties accept) and `maxWeightBits`.
* `Cslib.Circuits.Boolean.AccThrCircuit`, `Cslib.Circuits.Boolean.RealAccThrCircuit`: `ACC⁰ ∘ THR`
  circuits with `bottomCount` bottom threshold gates and a top `Unbounded.extSignature` circuit.
* `Cslib.Circuits.Boolean.AccThrCircuit.hardwirePrefix`, `compTop`, `evalTable`, `copyExpand`,
  `orExpand`: structural combinators preserving the `ACC⁰ ∘ THR` layer structure. Prefix hardwiring
  absorbs fixed bits into bottom-gate thresholds with zero extra gates and zero extra top depth.
* `Cslib.Circuits.Boolean.IntLTFCode`, `Cslib.Circuits.Boolean.AccThrCode`,
  `Cslib.Circuits.Boolean.encIntLTFCode`, `Cslib.Circuits.Boolean.decIntLTFCode`,
  `Cslib.Circuits.Boolean.encAccThrCode`, `Cslib.Circuits.Boolean.decAccThrCode`,
  `Cslib.Circuits.Boolean.encAccThrCircuit`: weight-counting binary encodings and total
  polynomial-time decoders charging every weight bit via `encIntBin`.

## Main results

* `Cslib.Circuits.Boolean.RealAccThrCircuit.exists_intLTF_equiv`: every `RealAccThrCircuit` has an
  equivalent `AccThrCircuit` with the same `bottomCount`, `size`, and `topDepth`, and all weights
  and thresholds bounded in absolute value by `(n + 1)!` via Muroga's Hadamard–Cramer theorem
  (`WeightedThreshold.exists_intLtfEval_eq_ltfEval`, [Muroga, §9.3.2][Muroga1971]).
* `Cslib.Circuits.Boolean.AccThrCircuit.exists_length_encCode_le`,
  `Cslib.Circuits.Boolean.RealAccThrCircuit.exists_length_encAccThrCircuit_le`: fan-in
  normalization of the top circuit gives an equivalent `AccThrCircuit` whose weight-counting code
  has polynomial length in `n`, `size`, `m_out`, `q`, and the weight bit-width (at most
  `O(n log n)` for real circuits).
* `Cslib.Circuits.Boolean.AccThrCircuit.exists_deMorgan_simulation`,
  `Cslib.Circuits.Boolean.RealAccThrCircuit.exists_deMorgan_simulation`: De Morgan fan-in-two
  simulation of size `O(bottomCount * n^3 * (log(n + 2))^2 + top_deMorgan_size)` and logarithmic
  depth, combining carry-save integer threshold circuits (`IntThreshold.Op.deMorganCircuit`) with
  `Unbounded.exists_deMorgan_simulation_modGate`.

## References

* [S. Muroga, *Threshold Logic and Its Applications*, §9.3.2][Muroga1971]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*, Theorem 1.3][MurrayWilliams2018]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString Turing.MultiTapeTM

/-! ### Linear threshold gates (`IntLTF` and `RealLTF`) -/

/-- An integer-weight linear threshold gate on `n` Boolean inputs, accepting when
`threshold ≤ ∑ i, if x i then weights i else 0`. -/
structure IntLTF (n : ℕ) where
  /-- Integer weight assigned to each of the `n` input bits. -/
  weights : Fin n → ℤ
  /-- Integer threshold (ties accept). -/
  threshold : ℤ

namespace IntLTF

variable {k n : ℕ}

/-- Evaluate an integer-weight linear threshold gate on a Boolean input `x` (ties accept). -/
@[expose] def eval (g : IntLTF n) (x : Fin n → Bool) : Bool :=
  decide (g.threshold ≤ ∑ i, if x i then g.weights i else 0)

/-- Maximum binary sign-magnitude bit-length (`Nat.size ·.natAbs + 1`, matching `encIntBin`) across
the threshold and all weights of `g`. Always at least `1`. -/
@[expose] def maxWeightBits (g : IntLTF n) : ℕ :=
  max (g.threshold.natAbs.size + 1) (Finset.univ.sup fun i => (g.weights i).natAbs.size + 1)

/-- Every weight's `encIntBin` length is at most `g.maxWeightBits`. -/
theorem length_encIntBin_weight_le (g : IntLTF n) (i : Fin n) :
    (encIntBin (g.weights i)).length ≤ g.maxWeightBits :=
  (length_encIntBin _).trans_le <|
    (le_sup (f := fun j => (g.weights j).natAbs.size + 1) (mem_univ i)).trans (le_max_right _ _)

/-- The threshold's `encIntBin` length is at most `g.maxWeightBits`. -/
theorem length_encIntBin_threshold_le (g : IntLTF n) :
    (encIntBin g.threshold).length ≤ g.maxWeightBits :=
  (length_encIntBin _).trans_le (le_max_left _ _)

/-- A uniform absolute bound `B` on weights and threshold implies `maxWeightBits ≤ B.size + 1`. -/
theorem maxWeightBits_le_of_abs_le (g : IntLTF n) {B : ℕ}
    (hw : ∀ i, |g.weights i| ≤ B) (ht : |g.threshold| ≤ B) :
    g.maxWeightBits ≤ B.size + 1 :=
  have h (z : ℤ) (hz : |z| ≤ B) : z.natAbs.size + 1 ≤ B.size + 1 :=
    Nat.add_le_add_right (Nat.size_le_size (Int.ofNat_le.mp (Int.abs_eq_natAbs z ▸ hz))) 1
  max_le (h _ ht) (Finset.sup_le fun i _ => h _ (hw i))

/-- Hardwire the first `k` inputs of `g : IntLTF (k + n)` to `p : BitString k` by shifting the
threshold down by the active prefix weight sum. -/
@[expose] def hardwirePrefix (p : BitString k) (g : IntLTF (k + n)) : IntLTF n where
  weights i := g.weights (Fin.natAdd k i)
  threshold := g.threshold - ∑ i : Fin k, if p i then g.weights (Fin.castAdd n i) else 0

/-- Hardwiring a prefix into an `IntLTF` evaluates the original gate on `Fin.append p x`. -/
@[simp] theorem eval_hardwirePrefix (p : BitString k) (g : IntLTF (k + n)) (x : BitString n) :
    (g.hardwirePrefix p).eval x = g.eval (Fin.append p x) := by
  simp only [eval, hardwirePrefix, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    sub_le_iff_le_add']

/-- Hardwiring `k` prefix bits increases `maxWeightBits` by at most `(k + 1).size`. -/
theorem maxWeightBits_hardwirePrefix_le (p : BitString k) (g : IntLTF (k + n)) :
    (g.hardwirePrefix p).maxWeightBits ≤ g.maxWeightBits + (k + 1).size := by
  set W := g.maxWeightBits
  have hW1 : 1 ≤ W := le_trans (Nat.le_add_left 1 _) (le_max_left _ _)
  have hlt (z : ℤ) (hz : (encIntBin z).length ≤ W) : z.natAbs < 2 ^ (W - 1) :=
    Nat.size_le.mp (Nat.le_sub_of_add_le (length_encIntBin z ▸ hz))
  have htsize : (g.hardwirePrefix p).threshold.natAbs.size ≤ (k + 1).size + (W - 1) :=
    Nat.size_le.mpr <| ((Int.natAbs_sub_le _ _).trans_lt <|
      (Nat.add_lt_add_of_lt_of_le (hlt _ g.length_encIntBin_threshold_le)
        ((Int.natAbs_sum_le _ _).trans <| (sum_le_sum (g := fun _ => 2 ^ (W - 1)) fun i _ => by
          cases p i <;> simp [(hlt _ (g.length_encIntBin_weight_le _)).le]).trans_eq
          (by simp))).trans_eq
        (Nat.add_comm _ _ ▸ (Nat.succ_mul k (2 ^ (W - 1))).symm)).trans <|
      pow_add 2 _ _ ▸ Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self (k + 1)) (by positivity)
  refine max_le (by omega) (Finset.sup_le fun i _ => ((length_encIntBin _).symm.trans_le
    (g.length_encIntBin_weight_le (Fin.natAdd k i))).trans (Nat.le_add_right _ _))

end IntLTF

/-- A real-weight linear threshold gate on `n` Boolean inputs, accepting when
`threshold ≤ ∑ i, if x i then weights i else 0`. -/
structure RealLTF (n : ℕ) where
  /-- Real weight assigned to each of the `n` input bits. -/
  weights : Fin n → ℝ
  /-- Real threshold (ties accept). -/
  threshold : ℝ

/-- Evaluate a real-weight linear threshold gate on a Boolean input `x` (ties accept). -/
@[expose] noncomputable def RealLTF.eval {n : ℕ} (g : RealLTF n) (x : Fin n → Bool) : Bool :=
  decide (g.threshold ≤ ∑ i, if x i then g.weights i else 0)

/-! ### `ACC⁰ ∘ THR` circuits (`AccThrCircuit` and `RealAccThrCircuit`) -/

/-- An `ACC⁰ ∘ THR` circuit with `bottomCount` integer-weight linear threshold gates at the bottom
and a top circuit over `Unbounded.extSignature` (`NOT`, unbounded `AND`/`OR`, and `MOD_m`). -/
structure AccThrCircuit (n m_out : ℕ) where
  /-- Number of bottom-layer integer linear threshold gates. -/
  bottomCount : ℕ
  /-- Bottom layer of integer-weight linear threshold gates on the `n` inputs. -/
  bottom : Fin bottomCount → IntLTF n
  /-- Top `Unbounded.extSignature` circuit reading the `bottomCount` threshold outputs. -/
  top : Circuit Unbounded.extSignature bottomCount m_out

namespace AccThrCircuit

variable {k n r m_out : ℕ}

/-- Evaluate an `AccThrCircuit` with `MOD_m` semantics for the top circuit. -/
@[expose] def eval (C : AccThrCircuit n m_out) (m : ℕ) (x : Fin n → Bool) : Fin m_out → Bool :=
  C.top.eval (Unbounded.extInterpretation (modGate m)) fun j => (C.bottom j).eval x

/-- Total gate count of an `AccThrCircuit`: bottom threshold gates plus top `ACC⁰` gates. -/
@[expose] def size (C : AccThrCircuit n m_out) : ℕ :=
  C.bottomCount + C.top.size

/-- Depth of the top `Unbounded.extSignature` circuit (not counting the bottom `THR` layer). -/
@[expose] def topDepth (C : AccThrCircuit n m_out) : ℕ :=
  C.top.depth

/-- Maximum `IntLTF.maxWeightBits` across all bottom gates of `C` (`0` when `bottomCount = 0`). -/
@[expose] def maxWeightBits (C : AccThrCircuit n m_out) : ℕ :=
  Finset.univ.sup fun j => (C.bottom j).maxWeightBits

/-- Every bottom gate's `maxWeightBits` is bounded by `C.maxWeightBits`. -/
theorem maxWeightBits_bottom_le (C : AccThrCircuit n m_out) (j : Fin C.bottomCount) :
    (C.bottom j).maxWeightBits ≤ C.maxWeightBits :=
  Finset.le_sup (f := fun j => (C.bottom j).maxWeightBits) (Finset.mem_univ j)

/-! #### Structural combinators: prefix hardwiring, top composition, evaluation tables, expansion -/

/-- Hardwire the first `k` inputs of `C : AccThrCircuit (k + n) m_out` to `p : BitString k` by
shifting each bottom threshold gate's threshold: zero extra gates and zero extra top depth. -/
@[expose] def hardwirePrefix (p : BitString k) (C : AccThrCircuit (k + n) m_out) :
    AccThrCircuit n m_out where
  bottomCount := C.bottomCount
  bottom j := (C.bottom j).hardwirePrefix p
  top := C.top

/-- Evaluating `C.hardwirePrefix p` at `x` equals evaluating `C` at `Fin.append p x`. -/
@[simp] theorem eval_hardwirePrefix (p : BitString k) (C : AccThrCircuit (k + n) m_out)
    (m : ℕ) (x : BitString n) :
    (C.hardwirePrefix p).eval m x = C.eval m (Fin.append p x) := by
  simp only [eval, hardwirePrefix, IntLTF.eval_hardwirePrefix]

/-- Hardwiring a prefix preserves `bottomCount`. -/
@[simp] theorem bottomCount_hardwirePrefix (p : BitString k) (C : AccThrCircuit (k + n) m_out) :
    (C.hardwirePrefix p).bottomCount = C.bottomCount := rfl

/-- Hardwiring a prefix adds zero gates. -/
@[simp] theorem size_hardwirePrefix (p : BitString k) (C : AccThrCircuit (k + n) m_out) :
    (C.hardwirePrefix p).size = C.size := rfl

/-- Hardwiring a prefix adds zero top depth. -/
@[simp] theorem topDepth_hardwirePrefix (p : BitString k) (C : AccThrCircuit (k + n) m_out) :
    (C.hardwirePrefix p).topDepth = C.topDepth := rfl

/-- Hardwiring `k` prefix bits increases `C.maxWeightBits` by at most `(k + 1).size`. -/
theorem maxWeightBits_hardwirePrefix_le (p : BitString k) (C : AccThrCircuit (k + n) m_out) :
    (C.hardwirePrefix p).maxWeightBits ≤ C.maxWeightBits + (k + 1).size :=
  Finset.sup_le fun j _ => ((C.bottom j).maxWeightBits_hardwirePrefix_le p).trans
    (Nat.add_le_add_right (C.maxWeightBits_bottom_le j) _)

/-- Compose an `Unbounded.extSignature` circuit `T` on top of `C`, keeping the bottom threshold
layer unchanged. -/
@[expose] def compTop (C : AccThrCircuit n r) (T : Circuit Unbounded.extSignature r m_out) :
    AccThrCircuit n m_out where
  bottomCount := C.bottomCount
  bottom := C.bottom
  top := T.comp C.top

/-- Evaluating `C.compTop T` applies `T` to the output of `C`. -/
@[simp] theorem eval_compTop (C : AccThrCircuit n r) (T : Circuit Unbounded.extSignature r m_out)
    (m : ℕ) (x : BitString n) :
    (C.compTop T).eval m x = T.eval (Unbounded.extInterpretation (modGate m)) (C.eval m x) := by
  simp only [eval, compTop, Circuit.eval_comp]

/-- Top composition preserves `bottomCount`. -/
@[simp] theorem bottomCount_compTop (C : AccThrCircuit n r)
    (T : Circuit Unbounded.extSignature r m_out) :
    (C.compTop T).bottomCount = C.bottomCount := rfl

/-- Top composition adds `T.size` gates. -/
@[simp] theorem size_compTop (C : AccThrCircuit n r)
    (T : Circuit Unbounded.extSignature r m_out) :
    (C.compTop T).size = C.size + T.size := by
  simp only [size, compTop, Circuit.size_comp, Nat.add_left_comm, Nat.add_comm]

/-- Top composition adds top depths: `(C.compTop T).topDepth ≤ T.depth + C.topDepth`. -/
theorem topDepth_compTop_le (C : AccThrCircuit n r)
    (T : Circuit Unbounded.extSignature r m_out) :
    (C.compTop T).topDepth ≤ T.depth + C.topDepth :=
  Circuit.depth_comp_le T C.top

/-- Top composition preserves `maxWeightBits`. -/
@[simp] theorem maxWeightBits_compTop (C : AccThrCircuit n r)
    (T : Circuit Unbounded.extSignature r m_out) :
    (C.compTop T).maxWeightBits = C.maxWeightBits := rfl

/-- Parallel evaluation table of `C : AccThrCircuit (k + n) 1` on `P` hardwired prefixes
`bits : Fin P → BitString k`: duplicates shifted bottom gates (`P * C.bottomCount`) and runs `P`
copies of `C.top` in parallel with zero extra top depth. -/
@[expose] def evalTable (C : AccThrCircuit (k + n) 1) (P : ℕ) (bits : Fin P → BitString k) :
    AccThrCircuit n P where
  bottomCount := P * C.bottomCount
  bottom idx :=
    let p := finProdFinEquiv.symm idx
    (C.bottom p.2).hardwirePrefix (bits p.1)
  top := Circuit.pi fun a : Fin P =>
    C.top.comp (Circuit.wiring Unbounded.extSignature fun j => finProdFinEquiv (a, j))

/-- Output `a` of `C.evalTable P bits` is `C` evaluated on `Fin.append (bits a) x`. -/
@[simp] theorem eval_evalTable (C : AccThrCircuit (k + n) 1) (P : ℕ)
    (bits : Fin P → BitString k) (m : ℕ) (x : BitString n) (a : Fin P) :
    (C.evalTable P bits).eval m x a = C.eval m (Fin.append (bits a) x) 0 := by
  simp only [eval, evalTable, Circuit.eval_pi, Circuit.eval_comp, Circuit.eval_wiring,
    Function.comp_def, Equiv.symm_apply_apply, IntLTF.eval_hardwirePrefix]

/-- `C.evalTable P bits` has `P * C.bottomCount` bottom gates. -/
@[simp] theorem bottomCount_evalTable (C : AccThrCircuit (k + n) 1) (P : ℕ)
    (bits : Fin P → BitString k) :
    (C.evalTable P bits).bottomCount = P * C.bottomCount := rfl

/-- `C.evalTable P bits` has size `P * C.size`. -/
@[simp] theorem size_evalTable (C : AccThrCircuit (k + n) 1) (P : ℕ)
    (bits : Fin P → BitString k) :
    (C.evalTable P bits).size = P * C.size := by
  simp only [size, evalTable, Circuit.size_pi, Circuit.size_comp, Circuit.size_wiring, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_add]

/-- `C.evalTable P bits` adds zero top depth. -/
theorem topDepth_evalTable_le (C : AccThrCircuit (k + n) 1) (P : ℕ)
    (bits : Fin P → BitString k) :
    (C.evalTable P bits).topDepth ≤ C.topDepth := by
  dsimp only [topDepth, evalTable]
  exact Circuit.depth_pi_le _ fun _ =>
    (Circuit.depth_comp_le C.top _).trans_eq (by rw [Circuit.depth_wiring, add_zero])

/-- `C.evalTable P bits` increases `maxWeightBits` by at most `(k + 1).size`. -/
theorem maxWeightBits_evalTable_le (C : AccThrCircuit (k + n) 1) (P : ℕ)
    (bits : Fin P → BitString k) :
    (C.evalTable P bits).maxWeightBits ≤ C.maxWeightBits + (k + 1).size :=
  Finset.sup_le fun i _ =>
    ((C.bottom (finProdFinEquiv.symm i).2).maxWeightBits_hardwirePrefix_le _).trans
      (Nat.add_le_add_right (C.maxWeightBits_bottom_le _) _)

/-- Parallel copy expansion of `C : AccThrCircuit (k + n) 1` over all `2 ^ k` prefix assignments
(for exact `#SAT` counting): `2 ^ k` outputs with zero extra top depth. -/
@[expose] def copyExpand (C : AccThrCircuit (k + n) 1) : AccThrCircuit n (2 ^ k) :=
  C.evalTable (2 ^ k) (BitString.equivFin k).symm

/-- Output `a` of `C.copyExpand` is `C` evaluated on the prefix encoded by `a` followed by `x`. -/
@[simp] theorem eval_copyExpand (C : AccThrCircuit (k + n) 1) (m : ℕ) (x : BitString n)
    (a : Fin (2 ^ k)) :
    C.copyExpand.eval m x a = C.eval m (Fin.append ((BitString.equivFin k).symm a) x) 0 :=
  C.eval_evalTable (2 ^ k) (BitString.equivFin k).symm m x a

/-- `C.copyExpand` has `2 ^ k * C.bottomCount` bottom gates. -/
@[simp] theorem bottomCount_copyExpand (C : AccThrCircuit (k + n) 1) :
    C.copyExpand.bottomCount = 2 ^ k * C.bottomCount := rfl

/-- `C.copyExpand` has size `2 ^ k * C.size`. -/
@[simp] theorem size_copyExpand (C : AccThrCircuit (k + n) 1) :
    C.copyExpand.size = 2 ^ k * C.size :=
  C.size_evalTable (2 ^ k) _

/-- `C.copyExpand` adds zero top depth. -/
theorem topDepth_copyExpand_le (C : AccThrCircuit (k + n) 1) :
    C.copyExpand.topDepth ≤ C.topDepth :=
  C.topDepth_evalTable_le (2 ^ k) _

/-- `C.copyExpand` increases `maxWeightBits` by at most `(k + 1).size`. -/
theorem maxWeightBits_copyExpand_le (C : AccThrCircuit (k + n) 1) :
    C.copyExpand.maxWeightBits ≤ C.maxWeightBits + (k + 1).size :=
  C.maxWeightBits_evalTable_le (2 ^ k) _

/-- Exact `#SAT` preservation: the total number of satisfying assignments of `C` equals the sum of
Hamming weights of `C.copyExpand` over all `x : BitString n`. -/
theorem card_sat_eq_sum_weight_copyExpand (C : AccThrCircuit (k + n) 1) (m : ℕ) :
    #{y : BitString (k + n) | C.eval m y 0 = true} =
      ∑ x : BitString n, BitString.weight (C.copyExpand.eval m x) := by
  let e := (Equiv.prodCongr (BitString.equivFin k).symm (Equiv.refl (BitString n))).trans
    (Fin.appendEquiv k n)
  rw [Finset.card_filter,
    (Fintype.sum_equiv e (fun p => (C.eval m (e p) 0).toNat) _ fun p => by
      cases C.eval m (e p) 0 <;> rfl).symm,
    Fintype.sum_prod_type_right]
  simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
    BitString.weight_eq_sum_toNat, eval_copyExpand]
  rfl

/-- Prefix OR-expansion of `C : AccThrCircuit (k + n) 1`: duplicates shifted bottom gates
`2 ^ k * C.bottomCount` and combines the `2 ^ k` top copies with a single unbounded `OR` gate,
increasing top depth by at most `1`. -/
@[expose] def orExpand (C : AccThrCircuit (k + n) 1) : AccThrCircuit n 1 :=
  C.copyExpand.compTop (Circuit.oneGate (.ac (.or (2 ^ k))) id)

/-- `C.orExpand` accepts `x` iff `C` accepts `Fin.append p x` for some `k`-bit prefix `p`. -/
theorem eval_orExpand (C : AccThrCircuit (k + n) 1) (m : ℕ) (x : BitString n) :
    C.orExpand.eval m x 0 = true ↔ ∃ p : BitString k, C.eval m (Fin.append p x) 0 = true := by
  simp only [orExpand, eval_compTop, Circuit.eval_oneGate, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or, id_eq, eval_copyExpand, decide_eq_true_eq]
  exact ((BitString.equivFin k).exists_congr_left
    (p := fun p => C.eval m (Fin.append p x) 0 = true)).symm

/-- `C.orExpand` preserves satisfiability. -/
theorem exists_eval_orExpand_iff (C : AccThrCircuit (k + n) 1) (m : ℕ) :
    (∃ x : BitString n, C.orExpand.eval m x 0 = true) ↔
      ∃ y : BitString (k + n), C.eval m y 0 = true := by
  simp only [eval_orExpand]
  exact ⟨fun ⟨x, p, h⟩ => ⟨Fin.append p x, h⟩,
    fun ⟨y, hy⟩ => ⟨BitString.sndBits y, BitString.fstBits y, by
      rwa [BitString.append_fstBits_sndBits]⟩⟩

/-- `C.orExpand` has `2 ^ k * C.bottomCount` bottom gates. -/
@[simp] theorem bottomCount_orExpand (C : AccThrCircuit (k + n) 1) :
    C.orExpand.bottomCount = 2 ^ k * C.bottomCount := rfl

/-- `C.orExpand` has size `2 ^ k * C.size + 1`. -/
@[simp] theorem size_orExpand (C : AccThrCircuit (k + n) 1) :
    C.orExpand.size = 2 ^ k * C.size + 1 := by
  simp only [orExpand, size_compTop, size_copyExpand, Circuit.size_oneGate]

/-- `C.orExpand` increases top depth by at most `1`. -/
theorem topDepth_orExpand_le (C : AccThrCircuit (k + n) 1) :
    C.orExpand.topDepth ≤ C.topDepth + 1 :=
  (C.copyExpand.topDepth_compTop_le _).trans <|
    (Nat.add_le_add_left C.topDepth_copyExpand_le _).trans_eq
      (by rw [Circuit.depth_oneGate, Nat.add_comm])

/-- `C.orExpand` increases `maxWeightBits` by at most `(k + 1).size`. -/
theorem maxWeightBits_orExpand_le (C : AccThrCircuit (k + n) 1) :
    C.orExpand.maxWeightBits ≤ C.maxWeightBits + (k + 1).size :=
  C.maxWeightBits_copyExpand_le

end AccThrCircuit

/-- An `ACC⁰ ∘ THR` circuit with arbitrary real-weight linear threshold gates at the bottom and a
top circuit over `Unbounded.extSignature` (`NOT`, unbounded `AND`/`OR`, and `MOD_m`). -/
structure RealAccThrCircuit (n m_out : ℕ) where
  /-- Number of bottom-layer real linear threshold gates. -/
  bottomCount : ℕ
  /-- Bottom layer of real-weight linear threshold gates on the `n` inputs. -/
  bottom : Fin bottomCount → RealLTF n
  /-- Top `Unbounded.extSignature` circuit reading the `bottomCount` threshold outputs. -/
  top : Circuit Unbounded.extSignature bottomCount m_out

namespace RealAccThrCircuit

variable {n m_out : ℕ}

/-- Evaluate a `RealAccThrCircuit` with `MOD_m` semantics for the top circuit. -/
@[expose] noncomputable def eval (C : RealAccThrCircuit n m_out) (m : ℕ)
    (x : Fin n → Bool) : Fin m_out → Bool :=
  C.top.eval (Unbounded.extInterpretation (modGate m)) fun j => (C.bottom j).eval x

/-- Total gate count of a `RealAccThrCircuit`: bottom threshold gates plus top `ACC⁰` gates. -/
@[expose] def size (C : RealAccThrCircuit n m_out) : ℕ :=
  C.bottomCount + C.top.size

/-- Depth of the top `Unbounded.extSignature` circuit (not counting the bottom `THR` layer). -/
@[expose] def topDepth (C : RealAccThrCircuit n m_out) : ℕ :=
  C.top.depth

/-- **Small-integer discretization of `RealAccThrCircuit`**: every real-weight `ACC⁰ ∘ THR`
circuit has an equivalent integer-weight `AccThrCircuit` with the same `bottomCount`, `size`, and
`topDepth`, and all bottom weights and thresholds bounded in absolute value by `(n + 1)!` via
Muroga's theorem (`WeightedThreshold.exists_intLtfEval_eq_ltfEval`,
[Muroga, §9.3.2][Muroga1971]). -/
theorem exists_intLTF_equiv (C : RealAccThrCircuit n m_out) :
    ∃ C' : AccThrCircuit n m_out,
      (∀ m x, C'.eval m x = C.eval m x) ∧
      C'.bottomCount = C.bottomCount ∧
      C'.size = C.size ∧
      C'.topDepth = C.topDepth ∧
      (∀ j i, |(C'.bottom j).weights i| ≤ (n + 1).factorial) ∧
      (∀ j, |(C'.bottom j).threshold| ≤ (n + 1).factorial) := by
  choose w t heq _ _ hw ht _ using fun j =>
    WeightedThreshold.exists_intLtfEval_eq_ltfEval (C.bottom j).weights (C.bottom j).threshold
  refine ⟨⟨C.bottomCount, fun j => ⟨w j, t j⟩, C.top⟩,
    fun m x => congrArg (C.top.eval (Unbounded.extInterpretation (modGate m))) (funext fun j => ?_),
    rfl, rfl, rfl,
    fun j i => Int.abs_eq_natAbs _ ▸ Int.ofNat_le.mpr (hw j i),
    fun j => Int.abs_eq_natAbs _ ▸ Int.ofNat_le.mpr (ht j)⟩
  have hite {α : Type} [Semiring α] (f : Fin n → α) :
      (∑ i, if x i then f i else 0) = ∑ i, f i * (x i).toNat :=
    Finset.sum_congr rfl fun i _ => by cases x i <;> simp
  simpa only [IntLTF.eval, RealLTF.eval, WeightedThreshold.intLtfEval, WeightedThreshold.ltfEval,
    hite] using heq j x

end RealAccThrCircuit

/-! ### Weight-counting binary encoding, decoding, and code-length bounds -/

/-- Serialized raw code of an integer-weight linear threshold gate: list of integer weights in
index order paired with the integer threshold. -/
structure IntLTFCode where
  /-- Integer weights in input index order `0, …, n - 1`. -/
  weights : List ℤ
  /-- Integer threshold (ties accept). -/
  threshold : ℤ
  deriving DecidableEq

/-- Weight-counting binary encoding of `IntLTFCode`: framed list of binary sign-magnitude weights
(`encList encIntBin`) followed by the binary sign-magnitude threshold (`encIntBin`). -/
enc_structure encIntLTFCode : IntLTFCode where
  weights : (encList encIntBin), threshold : encIntBin

/-- Total polynomial-time decoder for `encIntLTFCode`. -/
def decIntLTFCode : Decoder encIntLTFCode :=
  (Decoder.pair (Decoder.list Decoder.intBin) Decoder.intBin).map
    (fun p => ⟨p.1, p.2⟩) (fun s => (s.weights, s.threshold)) (fun _ => rfl) (fun _ => rfl)

/-- Raw serialized code of an `IntLTF n`. -/
@[expose] def IntLTF.code {n : ℕ} (g : IntLTF n) : IntLTFCode :=
  ⟨List.ofFn g.weights, g.threshold⟩

/-- Serialized raw code of an `AccThrCircuit`: the list of bottom threshold gate codes (whose
length equals `bottomCount`) and the raw `Unbounded.extSignature` top circuit code. -/
structure AccThrCode where
  /-- Bottom-layer threshold gate codes in index order `0, …, bottomCount - 1`. -/
  bottom : List IntLTFCode
  /-- Raw `Unbounded.extSignature` circuit code `(gates, outputs)` of the top circuit. -/
  top : List (Unbounded.ExtOp × List ℕ) × List ℕ
  deriving DecidableEq

/-- Weight-counting binary encoding of `AccThrCode`: framed list of bottom threshold gate codes
(`encList encIntLTFCode`) followed by the top circuit code (`Circuit.encCode Unbounded.encExtOp`).
-/
enc_structure encAccThrCode : AccThrCode where
  bottom : (encList encIntLTFCode), top : (Circuit.encCode Unbounded.encExtOp)

/-- Total polynomial-time decoder for `encAccThrCode`. -/
def decAccThrCode : Decoder encAccThrCode :=
  (Decoder.pair (Decoder.list decIntLTFCode) Unbounded.decExtCode).map
    (fun p => ⟨p.1, p.2⟩) (fun s => (s.bottom, s.top)) (fun _ => rfl) (fun _ => rfl)

namespace AccThrCircuit

variable {n m_out : ℕ}

/-- Serialize an `AccThrCircuit` to its raw `AccThrCode`. -/
@[expose] def code (C : AccThrCircuit n m_out) : AccThrCode :=
  ⟨List.ofFn fun j => (C.bottom j).code, C.top.code⟩

/-- Decode a raw `AccThrCode` into an `AccThrCircuit n m_out`, validating that every bottom gate
has exactly `n` weights and the top circuit code decodes with `code.bottom.length` inputs and
`m_out` outputs. -/
@[expose] def ofCode (n m_out : ℕ) (c : AccThrCode) : Option (AccThrCircuit n m_out) :=
  if h : ∀ g ∈ c.bottom, g.weights.length = n then
    (Circuit.ofCode (σ := Unbounded.extSignature) c.bottom.length m_out c.top).map fun top =>
      { bottomCount := c.bottom.length
        bottom := fun j =>
          let g := c.bottom[j.val]
          have hlen : g.weights.length = n := h g (List.getElem_mem _)
          ⟨fun i => g.weights[i.val]'(i.isLt.trans_eq hlen.symm), g.threshold⟩
        top := top }
  else none

/-- Decoding inverts coding for `AccThrCircuit`. -/
@[simp] theorem ofCode_code (C : AccThrCircuit n m_out) : ofCode n m_out C.code = some C := by
  rcases C with ⟨b, bot, top⟩
  have hw : ∀ g ∈ (List.ofFn fun j => (bot j).code), g.weights.length = n := by simp [IntLTF.code]
  have hlen : (List.ofFn fun j => (bot j).code).length = b := List.length_ofFn
  have hbot (j : Fin b) : (List.ofFn fun j => (bot j).code)[j.val]'(hlen.symm ▸ j.isLt) =
      (bot j).code := by simp
  rw [ofCode, code]
  dsimp only
  rw [dite_eq_left hw]
  generalize (List.ofFn fun j => (bot j).code) = L at hw hlen hbot ⊢
  subst hlen
  simp only [Circuit.ofCode_code, Option.map_some, Option.some.injEq, AccThrCircuit.mk.injEq,
    heq_eq_eq, true_and, and_true]
  exact funext fun j => by simp only [hbot j, IntLTF.code, List.getElem_ofFn]

/-- Any `AccThrCode` accepted by `ofCode` equals the code of the decoded circuit. -/
theorem code_of_ofCode_eq_some {c : AccThrCode} {C : AccThrCircuit n m_out}
    (h : ofCode n m_out c = some C) : C.code = c := by
  rw [ofCode] at h
  split_ifs at h with hw
  obtain ⟨top, htop, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases c with ⟨bottom, topCode⟩
  simp only [code, AccThrCode.mk.injEq]
  refine ⟨List.ext_getElem (by simp) fun j _ hj => ?_, Circuit.code_of_ofCode_eq_some htop⟩
  rcases hg : bottom[j] with ⟨ws, th⟩
  have hws : ws.length = n := by simpa [hg] using hw _ (List.getElem_mem hj)
  simp only [List.getElem_ofFn, IntLTF.code, hg, IntLTFCode.mk.injEq, and_true]
  exact List.ext_getElem (by simp [hws]) fun _ _ _ => by simp

/-- Coding of `AccThrCircuit` is injective. -/
theorem code_injective : Function.Injective (code : AccThrCircuit n m_out → AccThrCode) :=
  fun C₁ C₂ h => Option.some.inj ((ofCode_code C₁).symm.trans (h ▸ ofCode_code C₂))

end AccThrCircuit

/-- **Weight-counting binary encoding of `ACC⁰ ∘ THR` circuits** with `m_out` outputs and any
number `n` of inputs: `n` in unary followed by the circuit's `AccThrCode` (bottom weights and
thresholds in binary sign-magnitude form via `encIntBin`, then the top `Unbounded.extSignature`
circuit code). -/
@[expose] def encAccThrCircuit (m_out : ℕ) : (Σ n, AccThrCircuit n m_out) ↪ List Bool :=
  encSigma encUnary fun n =>
    (⟨AccThrCircuit.code, AccThrCircuit.code_injective⟩ : AccThrCircuit n m_out ↪ _).trans
      encAccThrCode

/-- Unfolding formula for `encAccThrCircuit m_out c`. -/
@[simp] theorem encAccThrCircuit_apply {m_out : ℕ} (c : Σ n, AccThrCircuit n m_out) :
    encAccThrCircuit m_out c = encProd encUnary encAccThrCode (c.1, c.2.code) := rfl

/-- Exact length formula for `encAccThrCircuit`. -/
theorem length_encAccThrCircuit_eq {m_out : ℕ} (c : Σ n, AccThrCircuit n m_out) :
    (encAccThrCircuit m_out c).length = 2 * c.1 + 1 + (encAccThrCode c.2.code).length := by
  rw [encAccThrCircuit_apply, length_encProd, encUnary_apply, List.length_replicate]

/-- The encoding length is at least the number of inputs `c.1`. -/
theorem le_length_encAccThrCircuit {m_out : ℕ} (c : Σ n, AccThrCircuit n m_out) :
    c.1 ≤ (encAccThrCircuit m_out c).length :=
  length_encAccThrCircuit_eq c ▸ by omega

/-- The encoding length is at least the total gate count `c.2.size`. -/
theorem size_le_length_encAccThrCircuit {m_out : ℕ} (c : Σ n, AccThrCircuit n m_out) :
    c.2.size ≤ (encAccThrCircuit m_out c).length := by
  have hb := SizedListEncoding.length_le (encA := encIntLTFCode)
    (encL := encList encIntLTFCode) c.2.code.bottom
  have ht := Circuit.length_code_fst c.2.top ▸
    SizedListEncoding.length_le (encA := Circuit.encGate Unbounded.encExtOp)
      (encL := encList (Circuit.encGate Unbounded.encExtOp)) c.2.top.code.1
  simp only [length_encAccThrCircuit_eq, encAccThrCode_apply, encAccThrCodeFields,
    Circuit.encCode, length_encProd, AccThrCircuit.size, AccThrCircuit.code,
    List.length_ofFn] at hb ht ⊢
  omega

/-- The encoding length is at least `c.2.maxWeightBits` (faithfully charging weight bit-lengths). -/
theorem maxWeightBits_le_length_encAccThrCircuit {m_out : ℕ} (c : Σ n, AccThrCircuit n m_out) :
    c.2.maxWeightBits ≤ (encAccThrCircuit m_out c).length :=
  Finset.sup_le fun j _ =>
    have hgate : (encIntLTFCode (c.2.bottom j).code).length ≤ (encAccThrCircuit m_out c).length :=
      (SizedListEncoding.length_elem_le (encA := encIntLTFCode) (encL := encList encIntLTFCode)
        c.2.code.bottom (c.2.bottom j).code (by simp [AccThrCircuit.code])).trans <|
        (encAccThrCode_bottom_length_le c.2.code).trans <| by
          rw [length_encAccThrCircuit_eq]
          omega
    max_le ((length_encIntBin _ ▸ encIntLTFCode_threshold_length_le _).trans hgate)
      (Finset.sup_le fun i _ => ((length_encIntBin _ ▸ SizedListEncoding.length_elem_le
        (encA := encIntBin) (encL := encList encIntBin) (c.2.bottom j).code.weights
        ((c.2.bottom j).weights i) (by simp [IntLTF.code])).trans
          (encIntLTFCode_weights_length_le _)).trans hgate)

/-- The top `Unbounded.extSignature` circuit's `encExtCircuit` encoding is no longer than
`encAccThrCircuit`. -/
theorem length_encExtCircuit_top_le_encAccThrCircuit {m_out : ℕ}
    (c : Σ n, AccThrCircuit n m_out) :
    (Unbounded.encExtCircuit m_out ⟨c.2.bottomCount, c.2.top⟩).length ≤
      (encAccThrCircuit m_out c).length := by
  have hb := SizedListEncoding.length_le (encA := encIntLTFCode)
    (encL := encList encIntLTFCode) (List.ofFn fun j => (c.2.bottom j).code)
  simp only [Unbounded.encExtCircuit, Circuit.encCircuit_apply, length_encAccThrCircuit_eq,
    encAccThrCode_apply, encAccThrCodeFields, Circuit.encCode, length_encProd, encUnary_apply,
    List.length_replicate, AccThrCircuit.code, List.length_ofFn] at hb ⊢
  omega

/-- Bit-size bound on Muroga's factorial weight bound `(n + 1)!`:
`((n + 1)!).size ≤ (n + 1) * (log₂ (n + 1) + 1)`. -/
theorem size_weightBound_le (n : ℕ) :
    (n + 1).factorial.size ≤ (n + 1) * (Nat.log 2 (n + 1) + 1) :=
  Nat.size_le.mpr <| (WeightedThreshold.factorial_succ_le_two_pow n).trans_lt
    (Nat.pow_lt_pow_right one_lt_two (by nlinarith))

/-- Weight-bit bound on an `AccThrCircuit` whose bottom weights and thresholds are bounded in
absolute value by Muroga's factorial bound `(n + 1).factorial`. -/
theorem maxWeightBits_le_of_weightBound {n m_out : ℕ} (C : AccThrCircuit n m_out)
    (hw : ∀ j i, |(C.bottom j).weights i| ≤ (n + 1).factorial)
    (ht : ∀ j, |(C.bottom j).threshold| ≤ (n + 1).factorial) :
    C.maxWeightBits ≤ (n + 1) * (Nat.log 2 (n + 1) + 1) + 1 :=
  Finset.sup_le fun j _ => ((C.bottom j).maxWeightBits_le_of_abs_le (hw j) (ht j)).trans
    (Nat.add_le_add_right (size_weightBound_le n) 1)

/-- Bound the `encIntLTFCode` length of a bottom gate in terms of `n` and `maxWeightBits`. -/
private theorem length_encIntLTFCode_le {n : ℕ} (g : IntLTF n) :
    (encIntLTFCode g.code).length ≤ (4 * n + 1) * (g.maxWeightBits + 1) := by
  have hws := length_encList_le encIntBin g.code.weights (b := g.maxWeightBits) fun w hw =>
    let ⟨i, hi⟩ := List.mem_ofFn.mp hw
    hi ▸ g.length_encIntBin_weight_le i
  simp only [encIntLTFCode_apply, encIntLTFCodeFields, length_encProd, IntLTF.code,
    List.length_ofFn] at hws ⊢
  nlinarith [g.length_encIntBin_threshold_le]

/-- Replace `MOD_0` gates by unbounded `OR` and deduplicate every wire list. -/
private def modZeroToAcLine {n g : ℕ} :
    Line Unbounded.extSignature n g → Line Unbounded.signature n g
  | ⟨.ac op, w⟩ => ⟨op, w⟩
  | ⟨.gate k, w⟩ => ⟨.or k, w⟩

private def modZeroNormLine {n g : ℕ} (line : Line Unbounded.extSignature n g) :
    Line Unbounded.extSignature n g :=
  let l := Unbounded.dedupLine (modZeroToAcLine line)
  ⟨.ac l.op, l.wires⟩

private theorem exists_top_length_encCode_le {b m_out : ℕ} (q : ℕ)
    (T : Circuit Unbounded.extSignature b m_out) :
    ∃ T' : Circuit Unbounded.extSignature b m_out,
      T'.eval (Unbounded.extInterpretation (modGate q)) =
        T.eval (Unbounded.extInterpretation (modGate q)) ∧
      T'.size = T.size ∧
      T'.depth ≤ T.depth ∧
      (Circuit.encCode Unbounded.encExtOp T'.code).length ≤
        32 * (max q 1 * (b + T.size) + 1) * (b + T.size + 1) * (T.size + m_out + 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨T.mapLines modZeroNormLine,
      Circuit.eval_mapLines (fun ⟨op, w⟩ x g => by
        cases op <;> simpa [modZeroNormLine, modZeroToAcLine, Line.eval,
          Unbounded.extInterpretation_gate, modGate_zero] using
          Unbounded.eval_dedupLine (modZeroToAcLine ⟨_, w⟩) x g) T,
      rfl, Circuit.depth_mapLines_le (fun ⟨op, w⟩ d => by
        cases op <;> exact Unbounded.depth_dedupLine_le (modZeroToAcLine ⟨_, w⟩) d) T,
      by simpa using Unbounded.length_encCode_le_of_arity_le (T.mapLines modZeroNormLine) fun k =>
        Program.arity_lines_mapLines_le (B := id) (fun _ _ h => h) (fun ⟨op, w⟩ => by
          cases op <;> exact Unbounded.arity_dedupLine_le (modZeroToAcLine ⟨_, w⟩)) T.program k⟩
  · simpa [Nat.max_eq_left hq] using Unbounded.exists_length_encCode_le hq T

/-- **Short weight-counting codes for `AccThrCircuit`**: for any modulus `q : ℕ`, normalizing the
top circuit's fan-in (via `Unbounded.exists_length_encCode_le` for `0 < q`, or `Unbounded.dedupLine`
and `modGate_zero` for `q = 0`) produces an equivalent `AccThrCircuit` of the same `bottomCount`,
`size`, `maxWeightBits`, and no larger `topDepth`, whose `encAccThrCode` length is polynomially
bounded in `n`, `bottomCount`, `top.size`, `maxWeightBits`, `m_out`, and `max q 1`. -/
theorem AccThrCircuit.exists_length_encCode_le {n m_out : ℕ} (q : ℕ)
    (C : AccThrCircuit n m_out) :
    ∃ C' : AccThrCircuit n m_out,
      C'.eval q = C.eval q ∧
      C'.bottomCount = C.bottomCount ∧
      C'.size = C.size ∧
      C'.topDepth ≤ C.topDepth ∧
      C'.maxWeightBits = C.maxWeightBits ∧
      (encAccThrCode C'.code).length ≤
        20 * C.bottomCount * (n + 1) * (C.maxWeightBits + 1) + 1 +
          32 * (max q 1 * C.size + 1) * (C.size + 1) * (C.top.size + m_out + 1) := by
  obtain ⟨T', hTe, hTs, hTd, hTc⟩ := exists_top_length_encCode_le q C.top
  refine ⟨⟨C.bottomCount, C.bottom, T'⟩, funext fun x => by simp only [eval, hTe], rfl,
    by simp [size, hTs], hTd, rfl, ?_⟩
  have hbot := length_encList_le encIntLTFCode (List.ofFn fun j => (C.bottom j).code)
    (b := (4 * n + 1) * (C.maxWeightBits + 1)) fun g hg =>
      let ⟨j, hj⟩ := List.mem_ofFn.mp hg
      hj ▸ (length_encIntLTFCode_le (C.bottom j)).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (C.maxWeightBits_bottom_le j) 1))
  rw [List.length_ofFn] at hbot
  rw [encAccThrCode_apply, encAccThrCodeFields, length_encProd, code]
  rw [← size] at hTc
  nlinarith [Nat.mul_le_mul_left C.bottomCount
    (show 2 * ((4 * n + 1) * (C.maxWeightBits + 1)) + 1 ≤ 10 * (n + 1) * (C.maxWeightBits + 1) by
      nlinarith)]

/-- **Short weight-counting codes for `RealAccThrCircuit`**: discretizing via Muroga's factorial
weight bound (`exists_intLTF_equiv`) and normalizing the top fan-in
produces an equivalent `AccThrCircuit` with weight bit-width `O(n log n)` and weight-counting
`encAccThrCircuit` length polynomial in `n`, `C.size`, `m_out`, and `max q 1`. -/
theorem RealAccThrCircuit.exists_length_encAccThrCircuit_le {n m_out : ℕ} (q : ℕ)
    (C : RealAccThrCircuit n m_out) :
    ∃ C' : AccThrCircuit n m_out,
      C'.eval q = C.eval q ∧
      C'.bottomCount = C.bottomCount ∧
      C'.size = C.size ∧
      C'.topDepth ≤ C.topDepth ∧
      C'.maxWeightBits ≤ (n + 1) * (Nat.log 2 (n + 1) + 1) + 1 ∧
      (encAccThrCircuit m_out ⟨n, C'⟩).length ≤
        2 * n + 2 +
          20 * C.bottomCount * (n + 1) * ((n + 1) * (Nat.log 2 (n + 1) + 1) + 2) +
          32 * (max q 1 * C.size + 1) * (C.size + 1) * (C.top.size + m_out + 1) := by
  obtain ⟨C₀, he₀, hb₀, hs₀, hd₀, hw₀, ht₀⟩ := C.exists_intLTF_equiv
  obtain ⟨C', he', hb', hs', hd', hm', hlen⟩ := C₀.exists_length_encCode_le q
  have hbits := maxWeightBits_le_of_weightBound C₀ hw₀ ht₀
  refine ⟨C', he'.trans (funext fun x => he₀ q x), hb'.trans hb₀, hs'.trans hs₀,
    hd'.trans hd₀.le, hm'.symm ▸ hbits, ?_⟩
  rw [length_encAccThrCircuit_eq]
  dsimp only
  rw [show C₀.top.size = C.top.size from by grind [AccThrCircuit.size, size], hs₀, hb₀] at hlen
  have := Nat.mul_le_mul_left (20 * C.bottomCount * (n + 1))
    (show C₀.maxWeightBits + 1 ≤ (n + 1) * (Nat.log 2 (n + 1) + 1) + 2 by omega)
  omega

/-! ### De Morgan simulation of `AccThrCircuit` and `RealAccThrCircuit` -/

/-- View `g : IntLTF n` as a strict integer threshold gate (`threshold - 1 < ∑ w_i x_i`). -/
private abbrev IntLTF.toIntThresholdOp {n : ℕ} (g : IntLTF n) : IntThreshold.Op :=
  ⟨n, g.weights, g.threshold - 1⟩

private theorem IntLTF.width_toIntThresholdOp_le {n : ℕ} (g : IntLTF n) :
    g.toIntThresholdOp.width ≤ g.maxWeightBits + Nat.log 2 (n + 1) + 3 := by
  set W := g.maxWeightBits
  have hlt (z : ℤ) (hz : (encIntBin z).length ≤ W) : |z| < (2 ^ W : ℕ) :=
    Int.abs_eq_natAbs z ▸
      Int.ofNat_lt.mpr (Nat.size_le.mp ((Nat.le_add_right _ 1).trans (length_encIntBin z ▸ hz)))
  refine (g.toIntThresholdOp.width_le (B := 2 ^ W)
    (fun i => (hlt _ (g.length_encIntBin_weight_le i)).le)
    (by grind [abs_lt.mp (hlt _ g.length_encIntBin_threshold_le), abs_le])).trans
    (Nat.size_le.mpr ?_)
  have h1 : 2 * n + 2 < 2 ^ (Nat.log 2 (n + 1) + 2) := by
    rw [pow_succ]
    grind [Nat.lt_pow_succ_log_self one_lt_two (n + 1)]
  simpa only [← pow_add, show Nat.log 2 (n + 1) + 2 + (W + 1) = W + Nat.log 2 (n + 1) + 3 by omega]
    using (Nat.mul_le_mul_left (2 * n + 2)
      (by linarith [Nat.one_le_two_pow (n := W), pow_succ 2 W] : 2 ^ W + 1 ≤ 2 ^ (W + 1))).trans_lt
      (Nat.mul_lt_mul_of_pos_right h1 (by positivity))

/-- **De Morgan simulation of `AccThrCircuit`**: every `AccThrCircuit` has an equivalent fan-in-two
De Morgan circuit of size polynomial in `n`, `bottomCount`, `top.size`, `maxWeightBits`, and `m`,
and depth logarithmic in those parameters times `topDepth`. -/
theorem AccThrCircuit.exists_deMorgan_simulation {n m_out : ℕ} (m : ℕ)
    (C : AccThrCircuit n m_out) :
    ∃ D : Circuit Boolean.signature n m_out,
      D.eval Boolean.interpretation = C.eval m ∧
      D.size ≤
        C.bottomCount * (70 * (n + 1) * (C.maxWeightBits + Nat.log 2 (n + 1) + 5) ^ 2) +
          C.top.size * (70 * (max m 1 * C.size + 1) ^ 2) ∧
      D.depth ≤
        (2 + 21 * Nat.clog 2 (max m 1 * C.size + 1)) * C.topDepth +
          (9 + 2 * Nat.clog 2 (C.maxWeightBits + Nat.log 2 (n + 1) + 5) +
            12 * Nat.clog 2 (n + 1)) := by
  obtain ⟨T, hTe, hTs, hTd⟩ := Unbounded.exists_deMorgan_simulation_modGate m C.top
  have hw (j : Fin C.bottomCount) : (C.bottom j).toIntThresholdOp.width + 2 ≤
      C.maxWeightBits + Nat.log 2 (n + 1) + 5 := by
    grind [(C.bottom j).width_toIntThresholdOp_le, C.maxWeightBits_bottom_le j]
  refine ⟨T.comp (Circuit.pi fun j => (C.bottom j).toIntThresholdOp.deMorganCircuit),
    funext fun x => (Circuit.eval_comp ..).trans <| hTe ▸ congrArg _ (funext fun j => by
      simp only [Circuit.eval_pi, IntThreshold.Op.eval_deMorganCircuit, IntThreshold.interpretation,
        IntLTF.toIntThresholdOp, IntLTF.eval,
        show (∑ i, (C.bottom j).weights i * ((x i).toNat : ℤ)) =
          ∑ i, if x i then (C.bottom j).weights i else 0 from
          Finset.sum_congr rfl fun i _ => by cases x i <;> simp]
      exact decide_eq_decide.mpr (by omega)),
    (Circuit.size_comp ..).trans_le <| Nat.add_le_add ((Circuit.size_pi ..).trans_le <|
      (Finset.sum_le_sum (g := fun _ =>
        70 * (n + 1) * (C.maxWeightBits + Nat.log 2 (n + 1) + 5) ^ 2) fun j _ =>
          (IntThreshold.Op.size_deMorganCircuit_le _).trans <|
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hw j) 2)).trans_eq (by simp)) hTs,
    (Circuit.depth_comp_le T _).trans <| Nat.add_le_add hTd (Circuit.depth_pi_le _ fun j =>
      (IntThreshold.Op.depth_deMorganCircuit_le _).trans <|
        Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 (hw j))) 9) _)⟩

/-- **De Morgan simulation of `RealAccThrCircuit`**: discretizing bottom real weights to `(n + 1)!`
via `exists_intLTF_equiv` and simulating via `AccThrCircuit.exists_deMorgan_simulation` yields a
fan-in-two De Morgan circuit of size
`O(bottomCount * n ^ 3 * (log₂ (n + 2)) ^ 2 + top_deMorgan_size)` and logarithmic depth. -/
theorem RealAccThrCircuit.exists_deMorgan_simulation {n m_out : ℕ} (m : ℕ)
    (C : RealAccThrCircuit n m_out) :
    ∃ D : Circuit Boolean.signature n m_out,
      D.eval Boolean.interpretation = C.eval m ∧
      D.size ≤
        C.bottomCount * (3430 * (n + 1) ^ 3 * (Nat.log 2 (n + 2) + 1) ^ 2) +
          C.top.size * (70 * (max m 1 * C.size + 1) ^ 2) ∧
      D.depth ≤
        (2 + 21 * Nat.clog 2 (max m 1 * C.size + 1)) * C.topDepth +
          (9 + 2 * Nat.clog 2 (7 * (n + 1) * (Nat.log 2 (n + 2) + 1)) +
            12 * Nat.clog 2 (n + 1)) := by
  obtain ⟨C', he', hb', hs', hd', hw', ht'⟩ := C.exists_intLTF_equiv
  obtain ⟨D, hDe, hDs, hDd⟩ := C'.exists_deMorgan_simulation m
  have hW : C'.maxWeightBits + Nat.log 2 (n + 1) + 5 ≤
      7 * (n + 1) * (Nat.log 2 (n + 2) + 1) := by
    have := maxWeightBits_le_of_weightBound C' hw' ht'
    nlinarith [Nat.mul_le_mul_left (n + 1)
      (Nat.add_le_add_right (Nat.log_mono_right (b := 2) (by omega : n + 1 ≤ n + 2)) 1)]
  rw [show C'.top.size = C.top.size from by grind [AccThrCircuit.size, size], hs', hb'] at hDs
  rw [hs', hd'] at hDd
  exact ⟨D, hDe.trans (funext fun x => he' m x),
    hDs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 2)).trans_eq (by ring))) _),
    hDd.trans (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hW)) 9) _) _)⟩

/-! ### Checked boundary and semantics witnesses -/

/-- Concrete `IntLTF` with negative weights: tie accepts, strictly-below rejects, and
`hardwirePrefix` matches `Fin.append`. -/
private example :
    let g : IntLTF 3 := ⟨![-2, 3, -1], 1⟩
    g.eval ![false, true, false] = true ∧
    g.eval ![true, true, false] = true ∧
    g.eval ![true, true, true] = false ∧
    (g.hardwirePrefix ![true]).eval ![true, false] = true ∧
    (g.hardwirePrefix ![true]).eval ![true, true] = false := by
  decide

/-- Concrete `RealLTF` with non-integer real weights: both accepting and rejecting inputs. -/
private example :
    let g : RealLTF 2 := ⟨![(-3 / 2 : ℝ), 5 / 2], 1⟩
    g.eval ![true, true] = true ∧ g.eval ![true, false] = false := by
  simp only [RealLTF.eval, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not]
  norm_num

/-- Concrete non-trivial `AccThrCircuit` (`MOD_2` over two negative-weight `IntLTF` gates):
both accepting and rejecting inputs, `hardwirePrefix`, `orExpand` (accepting and rejecting),
and `ofCode`/`decAccThrCode` roundtrip. -/
private example :
    let g₀ : IntLTF 2 := ⟨![2, -1], 1⟩
    let g₁ : IntLTF 2 := ⟨![-1, 2], 1⟩
    let C : AccThrCircuit 2 1 := ⟨2, ![g₀, g₁], Circuit.oneGate (.gate 2) id⟩
    let C₀ : AccThrCircuit 2 1 := ⟨1, ![⟨![-1, 2], 2⟩], Circuit.oneGate (.ac (.and 1)) id⟩
    C.eval 2 ![true, false] 0 = true ∧
    C.eval 2 ![true, true] 0 = false ∧
    (C.hardwirePrefix (k := 1) ![true]).eval 2 ![false] 0 = true ∧
    (C.orExpand (k := 1)).eval 2 ![false] 0 = true ∧
    (C₀.orExpand (k := 1)).eval 2 ![false] 0 = false ∧
    AccThrCircuit.ofCode 2 1 (decAccThrCode.decode (encAccThrCode C.code)) = some C := by
  refine ⟨by decide, by decide, by decide,
    (AccThrCircuit.eval_orExpand _ 2 ![false]).mpr ⟨![true], by decide⟩, ?_,
    by rw [decAccThrCode.decode_enc, AccThrCircuit.ofCode_code]⟩
  rw [Bool.eq_false_iff, ne_eq, AccThrCircuit.eval_orExpand]
  rintro ⟨p, hp⟩
  have hp' : p = ![p 0] := funext (Fin.cases rfl fun j => j.elim0)
  cases h0 : p 0 <;> rw [hp', h0] at hp <;> exact absurd hp (by decide)

end Cslib.Circuits.Boolean
