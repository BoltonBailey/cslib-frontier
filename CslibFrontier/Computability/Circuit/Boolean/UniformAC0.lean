/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC0
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy
public import CslibFrontier.Computability.Complexity.Classes.Time

import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Degree
import Mathlib.Tactic.Ring

/-!
# `DLOGTIME`-uniform `AC⁰`, `LH ⊆ DLOGTIME-uniform AC⁰`, and strict separations

This module defines `DLOGTIME`-uniform `AC⁰` (`Cslib.Circuits.Boolean.DLOGTIMEUniformAC0`) over the
library's canonical unbounded-fan-in Boolean basis `Unbounded.signature` and binary direct
connection language encoding `encTC0DCLQuery` (following [BarringtonImmermanStraubing1990] and
[Vollmer1999, Definition 4.28]), proves its structural inclusions into `AC0` and
`DLOGTIMEUniformTC0`, proves the forward `FO(≤, BIT)`-to-`AC⁰` compilation step
`LH ⊆ DLOGTIMEUniformAC0` of the Barrington–Immerman–Straubing characterization
`LH = DLOGTIME-uniform AC⁰` (following [BarringtonImmermanStraubing1990] and [Vollmer1999,
Definition 4.28] for binary-DCL `DLOGTIME`-uniformity; cf. [Immerman1999, Theorems 5.22 and 5.30,
Corollary 5.32], which states `AC⁰` with FO-uniformity as in Definitions 5.16–5.17; the converse
`DLOGTIMEUniformAC0 ⊆ LH` remains open, tracked in #15177), and derives the strict separations
`DLOGTIMEUniformAC0 ⊂ DLOGTIMEUniformTC0` and `DLOGTIMEUniformAC0 ⊂ AC0`.

## Proof outline

1. **Basis embedding into `DLOGTIMEUniformTC0`** (`DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0`):
   translating an `Unbounded.signature` circuit family along `Unbounded.toExt` preserves circuit
   semantics, size, depth, fan-in, and the binary direct connection language verbatim because
   `AC0GateKind.toNat` aligns codes `0 = not`, `1 = and`, `2 = or` with `TC0GateKind.toNat`.
2. **Forward `FO(≤, BIT)`-to-`AC⁰` compilation (`LH_subset_DLOGTIMEUniformAC0`)**:
   every ordered first-order sentence `φ` over `language (wordLanguage Bool)` is compiled in
   post-order into a fixed flat table of `M` nodes of maximum bound-variable arity `K`. For
   `n ≥ 2`, letting `w := Nat.size n` (so `n < 2 ^ w ≤ 2 * n`), gate index
   `g = id * 2 ^ (K * w) + ∑_{r < K} v_r * 2 ^ (r * w)` puts the post-order node index `id < M` in
   the high bits above the `K` fixed-width `w`-bit variable slots, making topological order
   (`childGate < parentGate`), depth `≤ M`, polynomial size `M * 2 ^ (K * w)`, and fan-in `≤ n + 2`
   automatic. Because all coordinate extractions, shifts, comparisons, and `Nat.testBit` run in
   strict linear time (`ComputableInDegree ... 1 1` via `degree` and
   `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear`), the direct
   connection language lies in `DTIME encTC0DCLQuery id`. Finite lengths `n = 0, 1` use 1-gate
   circuits.
3. **Strict separations**:
   `majority_notMem_AC0` and `majority_mem_DLOGTIMEUniformTC0` separate
   `DLOGTIMEUniformAC0 ⊂ DLOGTIMEUniformTC0`; countability of `P` (`countable_P`) via
   `DLOGTIMEUniformAC0 ⊆ DLOGTIMEUniformTC0 ⊆ P` against the uncountably many unary-slice
   languages in `AC0` yields `DLOGTIMEUniformAC0 ⊂ AC0`.

## Main definitions

* `Cslib.Circuits.Boolean.AC0GateKind`, `AC0GateKind.ofOp`, `AC0GateKind.toNat`: gate tags in
  `Unbounded.signature` aligned with `TC0GateKind`.
* `Cslib.Circuits.Boolean.ac0DirectConnectionLanguage`: binary direct connection language for
  single-output `Unbounded.signature` circuit families.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0`: `DLOGTIME`-uniform `AC⁰`.

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_AC0`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0`: structural inclusions.
* `Cslib.Circuits.Boolean.LH_subset_DLOGTIMEUniformAC0`: forward compilation step
  `LH ⊆ DLOGTIMEUniformAC0` of `LH = DLOGTIME-uniform AC⁰` (converse tracked in #15177).
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_ssubset_DLOGTIMEUniformTC0`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_ssubset_AC0`: strict separations.

## References

* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
* [H. Vollmer, *Introduction to Circuit Complexity*, Definition 4.28][Vollmer1999]
* [N. Immerman, *Descriptive Complexity*, Definitions 5.16–5.17, Theorems 5.22 and 5.30,
  Corollary 5.32][Immerman1999]
* [E. Allender, *The Permanent Requires Large Uniform Threshold Circuits*][Allender1999]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [M. Furst, J. B. Saxe, M. Sipser, *Parity, circuits, and the polynomial-time hierarchy*]
  [FurstSaxeSipser1984]
-/

public section

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open FirstOrder Language

namespace Cslib.Circuits.Boolean

/-! ### `DLOGTIME`-uniform `AC⁰` definitions, inclusions, and separations -/

/-- Gate operation tag in the unbounded-fan-in `AC⁰` basis `Unbounded.signature`. -/
inductive AC0GateKind where
  /-- Unary negation gate (`Unbounded.Op.not`). -/
  | not
  /-- Unbounded-fan-in conjunction gate (`Unbounded.Op.and m`). -/
  | and
  /-- Unbounded-fan-in disjunction gate (`Unbounded.Op.or m`). -/
  | or
  deriving DecidableEq, Repr

/-- Extract the `AC0GateKind` of an unbounded-fan-in gate operation. -/
@[expose] def AC0GateKind.ofOp : Unbounded.Op → AC0GateKind
  | .not => .not
  | .and _ => .and
  | .or _ => .or

/-- Natural code of an `AC0GateKind`: `0` = `not`, `1` = `and`, `2` = `or`, matching
`TC0GateKind.toNat`. -/
@[expose] def AC0GateKind.toNat : AC0GateKind → ℕ
  | .not => 0
  | .and => 1
  | .or => 2

/-- Direct connection language for single-output `Unbounded.signature` circuit families, reusing
`TC0DCLQuery` (`not` = 0, `and` = 1, `or` = 2) so inclusions into `DLOGTIMEUniformTC0` keep the
same binary query encoding (after [BarringtonImmermanStraubing1990], [Vollmer1999,
Definition 4.28]). -/
@[expose] def ac0DirectConnectionLanguage (C : ∀ n, Circuit Unbounded.signature n 1) :
    Set TC0DCLQuery :=
  {q | match q.tag with
    | 0 => q.arg0 = ((C q.inputLen).outputs 0).toNat ∧ q.arg1 = 0 ∧ q.arg2 = 0
    | 1 => ∃ hg : q.arg0 < (C q.inputLen).size,
        (AC0GateKind.ofOp ((C q.inputLen).program.lines ⟨q.arg0, hg⟩).op).toNat = q.arg1 ∧
        q.arg2 = 0
    | 2 => ∃ (hg : q.arg0 < (C q.inputLen).size)
        (hj : q.arg1 < ((C q.inputLen).program.lines ⟨q.arg0, hg⟩).op.arity),
        (((C q.inputLen).program.lines ⟨q.arg0, hg⟩).wires ⟨q.arg1, hj⟩).toNat = q.arg2
    | _ => False}

/-- **`DLOGTIME`-uniform `AC⁰`** (after [BarringtonImmermanStraubing1990], [Vollmer1999,
Definition 4.28]): constant-depth, polynomial-size/fan-in single-output `Unbounded.signature`
circuit families whose binary direct connection language lies in
`Complexity.DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformAC0 : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.signature n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    ac0DirectConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id ∧
    ∀ n, (C n).Computes Unbounded.interpretation (single (L.slice n)) ∧
      (C n).depth ≤ d ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n)}

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ AC⁰`**. -/
theorem DLOGTIMEUniformAC0_subset_AC0 : DLOGTIMEUniformAC0 ⊆ AC0 := by
  rintro L ⟨C, d, s, hs, -, hC⟩
  exact ConstDepth.mem_iff.mpr ⟨d, s, hs, fun n => ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2.1⟩⟩

/-- Translating an `Unbounded.signature` circuit family into `Unbounded.extSignature` via
`Unbounded.toExt` preserves its binary direct connection language verbatim. -/
theorem directConnectionLanguage_mapOp_toExt
    (C : ∀ n, Circuit Unbounded.signature n 1) :
    directConnectionLanguage (fun n => (C n).mapOp Unbounded.toExt) =
      ac0DirectConnectionLanguage C := by
  ext ⟨tag, n, a0, a1, a2⟩
  simp only [directConnectionLanguage, ac0DirectConnectionLanguage, Set.mem_ofPred_eq]
  match tag with
  | 0 => simp [Circuit.mapOp_outputs]
  | 1 =>
    simp only [Circuit.size_mapOp, Circuit.mapOp_program, Program.lines_mapOp, Line.mapOp_op]
    exact exists_congr fun hg => by cases ((C n).program.lines ⟨a0, hg⟩).op <;> rfl
  | 2 =>
    simp only [Circuit.size_mapOp, Circuit.mapOp_program]
    exact exists_congr fun hg => exists_wires_mapOp Unbounded.toExt (C n).program ⟨a0, hg⟩ a1 a2
  | _ + 3 => exact Iff.rfl

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ DLOGTIME`-uniform `TC⁰`**: embedding `Unbounded.signature` into
`Unbounded.extSignature` via `Unbounded.toExt` preserves the binary direct connection language
verbatim. -/
theorem DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0 :
    DLOGTIMEUniformAC0 ⊆ DLOGTIMEUniformTC0 := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  exact ⟨fun n => (C n).mapOp Unbounded.toExt, d, s, hs,
    (directConnectionLanguage_mapOp_toExt C).symm ▸ hDCL, fun n =>
      ⟨(hC n).1.mapOp, (Circuit.depth_mapOp ..).trans_le (hC n).2.1,
        (Circuit.size_mapOp ..).trans_le (hC n).2.2.1,
        by simpa only [Circuit.fanInAtMost_mapOp] using (hC n).2.2.2⟩⟩

/-- **`DLOGTIME`-uniform `AC⁰ ⊂ DLOGTIME`-uniform `TC⁰`**: witnessed unconditionally by
`Language.ofSlices majority` (from `majority_mem_DLOGTIMEUniformTC0` and
`majority_notMem_AC0`). -/
theorem DLOGTIMEUniformAC0_ssubset_DLOGTIMEUniformTC0 :
    DLOGTIMEUniformAC0 ⊂ DLOGTIMEUniformTC0 :=
  (Set.ssubset_iff_of_subset DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0).2
    ⟨Language.ofSlices majority, majority_mem_DLOGTIMEUniformTC0,
      fun h => majority_notMem_AC0 (DLOGTIMEUniformAC0_subset_AC0 h)⟩

/-- **`DLOGTIME`-uniform `AC⁰ ⊂ AC⁰`**: every unary-slice language `{w | w.length ∈ S}` lies in
non-uniform `AC⁰` (by a 1-gate constant circuit at each length), giving uncountably many languages
in `AC⁰`, whereas `DLOGTIMEUniformAC0 ⊆ DLOGTIMEUniformTC0 ⊆ P encBits` is countable. -/
theorem DLOGTIMEUniformAC0_ssubset_AC0 : DLOGTIMEUniformAC0 ⊂ AC0 := by
  classical
  refine (Set.ssubset_iff_of_subset DLOGTIMEUniformAC0_subset_AC0).2 ?_
  by_contra! hnot
  have hunary (S : Set ℕ) :
      ({w : List Bool | w.length ∈ S} : Language Bool) ∈ Complexity.P encBits :=
    DLOGTIMEUniformTC0_subset_P (DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0 (hnot _
      (ConstDepth.mem_iff.mpr ⟨1, fun _ => 1, by fun_prop, fun n =>
        ⟨Unbounded.constCircuit (Signature.Hom.id _) (decide (n ∈ S)),
          fun x => funext fun _ => by
            rw [Unbounded.eval_constCircuit, single, Bool.eq_iff_iff,
              Language.slice_eq_true_iff (L := ({w | w.length ∈ S} : Language Bool)),
              decide_eq_true_eq]
            change n ∈ S ↔ (List.ofFn x).length ∈ S
            rw [List.length_ofFn],
          Unbounded.depth_constCircuit_le _, (Unbounded.size_constCircuit _).le⟩⟩)))
  have : Countable (Complexity.P encBits) := (Complexity.countable_P encBits).to_subtype
  have : Countable (Set ℕ) := Function.Injective.countable
    (f := fun S : Set ℕ => (⟨{w | w.length ∈ S}, hunary S⟩ : Complexity.P encBits))
    fun S T hST => Set.ext fun n => by
      simpa using Set.ext_iff.mp (congrArg Subtype.val hST) (List.replicate n false)
  obtain ⟨f, hf⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective f hf

/-! ### `LH ⊆ DLOGTIMEUniformAC0`: ordered `FO(≤, BIT)` compilation -/

private def evalTermNat (n : ℕ) (env : ℕ → ℕ) {m : ℕ} :
    (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m) → ℕ
  | .var (.inl e) => e.elim
  | .var (.inr i) => env i.val
  | .func (.inl f) _ => f.elim
  | .func (.inr c) _ => c.index n

private theorem evalTermNat_eq_realize {w : List Bool} (hw : 2 ≤ w.length) {m : ℕ}
    (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))
    (v : Fin m → Fin w.length) (env : ℕ → ℕ)
    (henv : ∀ r : Fin m, env r.val = (v r).val) :
    evalTermNat w.length env t =
      (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _
        (Sum.elim Empty.elim v) t).val := by
  rcases t with (e | i) | ⟨f | c, _⟩
  exacts [e.elim, henv i, f.elim, by cases c <;> rfl]

/-- Input-independent numeric/logical atomic formulas over ordered binary words with `m` bound
variables. -/
private inductive StaticAtom (m : ℕ) where
  | falsum
  | eq (t₁ t₂ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))
  | lt (t₁ t₂ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))
  | le (t₁ t₂ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))
  | bit (t₁ t₂ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))

private def StaticAtom.eval (n : ℕ) (env : ℕ → ℕ) {m : ℕ} : StaticAtom m → Bool
  | .falsum => false
  | .eq t₁ t₂ => decide (evalTermNat n env t₁ = evalTermNat n env t₂)
  | .lt t₁ t₂ => decide (evalTermNat n env t₁ < evalTermNat n env t₂)
  | .le t₁ t₂ => decide (evalTermNat n env t₁ ≤ evalTermNat n env t₂)
  | .bit t₁ t₂ => (evalTermNat n env t₁).testBit (evalTermNat n env t₂)

/-- Post-order compiled node of an ordered first-order formula. -/
private inductive FlatNode where
  | static (m : ℕ) (a : StaticAtom m)
  | letter (m : ℕ) (b : Bool)
      (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
        (Empty ⊕ Fin m))
  | not (m : ℕ) (child : ℕ)
  | or (m : ℕ) (left right : ℕ)
  | all (m : ℕ) (body : ℕ)

private def FlatNode.maxArity : FlatNode → ℕ
  | .static m _ | .letter m _ _ | .not m _ | .or m _ _ => m
  | .all m _ => m + 1

/-- Well-formedness of a flat post-order node at index `idx` under arity ceiling `K`. -/
private def FlatNode.Valid (K idx : ℕ) : FlatNode → Prop
  | .static m _ | .letter m _ _ => m ≤ K
  | .not m c => m ≤ K ∧ c < idx
  | .or m l r => m ≤ K ∧ l < idx ∧ r < idx
  | .all m b => m + 1 ≤ K ∧ b < idx

private def compileAcc (acc : List FlatNode) :
    {m : ℕ} →
      (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).BoundedFormula
        Empty m → List FlatNode
  | m, .falsum => acc ++ [.static m .falsum]
  | m, .equal t₁ t₂ => acc ++ [.static m (.eq t₁ t₂)]
  | m, .rel (.inl .lt) ts => acc ++ [.static m (.lt (ts 0) (ts 1))]
  | m, .rel (.inl (.letter b)) ts => acc ++ [.letter m b (ts 0)]
  | m, .rel (.inr .le) ts => acc ++ [.static m (.le (ts 0) (ts 1))]
  | m, .rel (.inr .bit) ts => acc ++ [.static m (.bit (ts 0) (ts 1))]
  | m, .imp φ₁ φ₂ =>
    let acc₁ := compileAcc acc φ₁
    let acc₂ := acc₁ ++ [.not m (acc₁.length - 1)]
    let acc₃ := compileAcc acc₂ φ₂
    acc₃ ++ [.or m (acc₂.length - 1) (acc₃.length - 1)]
  | m, .all ψ =>
    let acc₁ := compileAcc acc ψ
    acc₁ ++ [.all m (acc₁.length - 1)]

private def maxListArity (nodes : List FlatNode) : ℕ :=
  nodes.foldl (fun acc node => max acc node.maxArity) 0

/-! #### Bit-packed gate arithmetic -/

private abbrev gateCoord (w g r : ℕ) : ℕ :=
  (g / 2 ^ (r * w)) % 2 ^ w

private theorem gateCoord_mul_two_pow_add {w M r a b : ℕ} (hr : r < M) :
    gateCoord w (a * 2 ^ (M * w) + b) r = gateCoord w b r := by
  have hpow : a * 2 ^ (M * w) = 2 ^ (r * w) * (2 ^ w * (a * 2 ^ ((M - 1 - r) * w))) := by
    rw [show M * w = r * w + (w + (M - 1 - r) * w) by
      have : M = r + 1 + (M - 1 - r) := by omega
      nlinarith, pow_add, pow_add]
    ring
  rw [gateCoord, gateCoord, hpow, Nat.mul_add_div (by positivity), Nat.mul_add_mod]

private theorem gateCoord_mod_two_pow {w M r g : ℕ} (hr : r < M) :
    gateCoord w (g % 2 ^ (M * w)) r = gateCoord w g r := by
  simpa only [Nat.mul_comm, Nat.div_add_mod] using
    (gateCoord_mul_two_pow_add (w := w) (M := M) (a := g / 2 ^ (M * w))
      (b := g % 2 ^ (M * w)) hr).symm

private theorem childGate_lt_parent {w K c id lo g : ℕ} (hc : c < id) (hid : id = g / 2 ^ (K * w))
    (hlo : lo < 2 ^ (K * w)) : c * 2 ^ (K * w) + lo < g := by
  have h1 := Nat.mul_le_mul_right (2 ^ (K * w)) (show c + 1 ≤ g / 2 ^ (K * w) by omega)
  rw [Nat.add_mul, one_mul] at h1
  have h2 := Nat.div_add_mod' g (2 ^ (K * w))
  omega

private theorem allChildGate_low_lt {w K m j g : ℕ} (hm : m + 1 ≤ K) (hj : j < 2 ^ w) :
    j * 2 ^ (m * w) + g % 2 ^ (m * w) < 2 ^ (K * w) := by
  have := Nat.mod_lt g (by positivity : 0 < 2 ^ (m * w))
  have := Nat.mul_le_mul_right (2 ^ (m * w)) (show j + 1 ≤ 2 ^ w by omega)
  have hpow : 2 ^ w * 2 ^ (m * w) ≤ 2 ^ (K * w) :=
    pow_add 2 w (m * w) ▸ Nat.pow_le_pow_right (by decide) (by nlinarith)
  nlinarith

private theorem gateCoord_allChild {w K m b j g : ℕ} (hm : m + 1 ≤ K) (hj : j < 2 ^ w)
    (r : Fin (m + 1)) :
    gateCoord w (b * 2 ^ (K * w) + (j * 2 ^ (m * w) + g % 2 ^ (m * w))) r.val =
      Function.update (gateCoord w g) m j r.val := by
  refine Fin.lastCases ?_ (fun r' => ?_) r
  · simp only [Fin.val_last, Function.update_self]
    rw [gateCoord_mul_two_pow_add (by omega : m < K), gateCoord,
      Nat.mul_add_div_of_lt _ (Nat.mod_lt _ (by positivity)), Nat.mod_eq_of_lt hj]
  · simp only [Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt r'.isLt)]
    rw [show b * 2 ^ (K * w) + (j * 2 ^ (m * w) + g % 2 ^ (m * w)) =
        (b * 2 ^ ((K - m) * w) + j) * 2 ^ (m * w) + g % 2 ^ (m * w) by
      rw [show K * w = (K - m) * w + m * w by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)],
        pow_add]
      ring, gateCoord_mul_two_pow_add r'.isLt, gateCoord_mod_two_pow r'.isLt]

/-! #### Flat-table `AC⁰` circuit construction for `n ≥ 2` -/

private def nodeKindCode (n g : ℕ) : FlatNode → ℕ
  | .static _ a => if a.eval n (gateCoord (Nat.size n) g) then 1 else 2
  | .letter _ b t =>
    if evalTermNat n (gateCoord (Nat.size n) g) t < n then (if b then 1 else 0) else 2
  | .not _ _ => 0
  | .or _ _ _ => 2
  | .all _ _ => 1

private def nodeEdgeMatch (K n g j v : ℕ) : FlatNode → Bool
  | .static _ _ => false
  | .letter _ _ t =>
    let pos := evalTermNat n (gateCoord (Nat.size n) g) t
    decide (pos < n) && decide (j = 0) && decide (v = pos)
  | .not _ c =>
    decide (j = 0) && decide (v = n + (c * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n)))
  | .or _ l r =>
    (decide (j = 0) && decide (v = n + (l * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n)))) ||
    (decide (j = 1) && decide (v = n + (r * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n))))
  | .all m b =>
    decide (j < n) &&
    decide (v = n + (b * 2 ^ (K * Nat.size n) +
      (j * 2 ^ (m * Nat.size n) + g % 2 ^ (m * Nat.size n))))

private def flatGateLineOfNode (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    Line Unbounded.signature n g :=
  let w := Nat.size n
  let stride := 2 ^ (K * w)
  match node, hv with
  | .static _ a, _ =>
    if a.eval n (gateCoord w g) then ⟨.and 0, Fin.elim0⟩ else ⟨.or 0, Fin.elim0⟩
  | .letter _ b t, _ =>
    let pos := evalTermNat n (gateCoord w g) t
    if hpos : pos < n then
      if b then ⟨.and 1, fun _ => .input ⟨pos, hpos⟩⟩
      else ⟨.not, fun _ => .input ⟨pos, hpos⟩⟩
    else ⟨.or 0, Fin.elim0⟩
  | .not _ c, hv =>
    ⟨.not, fun _ => .gate ⟨c * stride + g % stride,
      childGate_lt_parent hv.2 rfl (Nat.mod_lt _ (by positivity))⟩⟩
  | .or _ l r, hv =>
    ⟨.or 2, fun j =>
      if j.val = 0 then .gate ⟨l * stride + g % stride,
        childGate_lt_parent hv.2.1 rfl (Nat.mod_lt _ (by positivity))⟩
      else .gate ⟨r * stride + g % stride,
        childGate_lt_parent hv.2.2 rfl (Nat.mod_lt _ (by positivity))⟩⟩
  | .all m b, hv =>
    ⟨.and n, fun j =>
      .gate ⟨b * stride + (j.val * 2 ^ (m * w) + g % 2 ^ (m * w)),
        childGate_lt_parent hv.2 rfl
          (allChildGate_low_lt hv.1 (lt_trans j.isLt (Nat.lt_size_self n)))⟩⟩

private theorem flatGateLineOfNode_arity_le (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (flatGateLineOfNode K n g node hv).op.arity ≤ n + 2 := by
  cases node <;> dsimp only [flatGateLineOfNode]
  all_goals try split_ifs
  all_goals simp only [Unbounded.Op.arity]
  all_goals omega

private theorem flatGateLineOfNode_kind (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (AC0GateKind.ofOp (flatGateLineOfNode K n g node hv).op).toNat = nodeKindCode n g node := by
  cases node with
  | static _ _ =>
    dsimp only [flatGateLineOfNode, nodeKindCode]
    split_ifs <;> rfl
  | letter _ b _ =>
    dsimp only [flatGateLineOfNode, nodeKindCode]
    split_ifs <;> cases b <;> rfl
  | not _ _ | or _ _ _ | all _ _ => rfl

private theorem flatGateLineOfNode_edge_iff (K n g j v : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (∃ hj : j < (flatGateLineOfNode K n g node hv).op.arity,
      ((flatGateLineOfNode K n g node hv).wires ⟨j, hj⟩).toNat = v) ↔
      nodeEdgeMatch K n g j v node = true := by
  cases node with
  | static _ _ =>
    dsimp only [flatGateLineOfNode]
    simp only [nodeEdgeMatch, Bool.false_eq_true, iff_false, not_exists]
    split_ifs <;> (intro hj; simp only [Unbounded.Op.arity] at hj; omega)
  | letter _ b t =>
    dsimp only [flatGateLineOfNode]
    by_cases hpos : evalTermNat n (gateCoord (Nat.size n) g) t < n
    · rw [dite_eq_left hpos]
      cases b <;>
        simp only [nodeEdgeMatch, ↓reduceIte, Bool.false_eq_true, Unbounded.Op.arity, hpos,
          true_and, Bool.and_eq_true, decide_eq_true_eq] <;>
        exact ⟨fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩⟩
    · rw [dite_eq_right hpos]
      simp only [nodeEdgeMatch, Unbounded.Op.arity, decide_eq_false hpos, Bool.false_and,
        Bool.false_eq_true, iff_false, not_exists]
      intro hj
      omega
  | not _ _ =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Wire.toNat_gate,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩⟩
  | all _ _ =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Wire.toNat_gate,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hj, hw⟩ => ⟨hj, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨hj, hw.symm⟩⟩
  | or _ _ _ =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨hj, hw⟩ => by
      by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte, Wire.toNat_gate] at hw <;> grind,
      by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by decide, rfl⟩⟩

private theorem flatGateLineOfNode_gate_div_lt (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n)))
    (a : Fin (flatGateLineOfNode K n g node hv).op.arity) (j : Fin g)
    (hw : (flatGateLineOfNode K n g node hv).wires a = .gate j) :
    j.val / 2 ^ (K * Nat.size n) < g / 2 ^ (K * Nat.size n) := by
  have he := (flatGateLineOfNode_edge_iff K n g a.val (n + j.val) node hv).1
    ⟨a.isLt, by simp [hw]⟩
  cases node <;>
    simp only [nodeEdgeMatch, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Nat.add_left_cancel_iff] at he
  · cases he
  · omega
  · rw [he.2, Nat.mul_add_div_of_lt _ (Nat.mod_lt _ (by positivity))]
    exact hv.2
  · rcases he with ⟨_, hj⟩ | ⟨_, hj⟩ <;>
      rw [hj, Nat.mul_add_div_of_lt _ (Nat.mod_lt _ (by positivity))]
    · exact hv.2.1
    · exact hv.2.2
  · rw [he.2, Nat.mul_add_div_of_lt _
      (allChildGate_low_lt hv.1 (lt_trans he.1 (Nat.lt_size_self n)))]
    exact hv.2

private def flatGateLine (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (n : ℕ) (k : Fin (nodes.length * 2 ^ (K * Nat.size n))) :
    Line Unbounded.signature n k.val :=
  have hid : k.val / 2 ^ (K * Nat.size n) < nodes.length :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr k.isLt
  flatGateLineOfNode K n k.val nodes[k.val / 2 ^ (K * Nat.size n)] (hvalid _ hid)

private def flatCircuit (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) : Circuit Unbounded.signature n 1 where
  size := nodes.length * 2 ^ (K * Nat.size n)
  program := Program.ofLines (flatGateLine nodes K hvalid n)
  outputs := fun _ =>
    .gate ⟨(nodes.length - 1) * 2 ^ (K * Nat.size n),
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩

private theorem flatCircuit_fanInAtMost (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) :
    (flatCircuit nodes K hvalid hne n).FanInAtMost (n + 2) :=
  (Program.fanInAtMost_iff ..).2 fun k => by
    dsimp only [flatCircuit] at k ⊢
    rw [Program.lines_ofLines]
    exact flatGateLineOfNode_arity_le K n k.val _ _

private theorem flatCircuit_depth_le (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) :
    (flatCircuit nodes K hvalid hne n).depth ≤ nodes.length := by
  have hgate : ∀ id : ℕ, ∀ k : Fin (nodes.length * 2 ^ (K * Nat.size n)),
      k.val / 2 ^ (K * Nat.size n) = id →
      (Program.ofLines (flatGateLine nodes K hvalid n)).depths k ≤ id + 1 :=
    fun id => Nat.strong_induction_on id fun id ih k hk => by
      rw [Program.depths_eq_depth_lines, Program.lines_ofLines, ← Line.depthWith_one,
        Line.depthWith_eq_sup]
      simp only [Line.mapWires, Function.comp_apply]
      refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
      cases hwf : (flatGateLine nodes K hvalid n k).wires a with
      | input _ => simp [Wire.castLE]
      | gate j' =>
        have hlt := hk ▸ flatGateLineOfNode_gate_div_lt K n k.val _ _ a j' hwf
        have := ih _ hlt (j'.castLE k.isLt.le) rfl
        simp only [Wire.castLE, Program.wireDepths_gateWire]
        omega
  exact (Circuit.depth_le_iff _).2 fun _ => by
    have := hgate (nodes.length - 1) ⟨(nodes.length - 1) * 2 ^ (K * Nat.size n),
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩
      (Nat.mul_div_cancel _ (by positivity))
    simp only [flatCircuit, Circuit.outputDepths, Function.comp_apply, Program.wireDepths_gateWire]
    omega

/-! #### Compilation correctness and semantic equivalence -/

private theorem compileAcc_spec (acc : List FlatNode) {m : ℕ}
    (φ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).BoundedFormula
      Empty m) :
    acc <+: compileAcc acc φ ∧ acc.length < (compileAcc acc φ).length ∧
      ((∀ i (hi : i < acc.length), FlatNode.Valid (maxListArity acc) i acc[i]) →
        ∀ i (hi : i < (compileAcc acc φ).length),
          FlatNode.Valid (maxListArity (compileAcc acc φ)) i (compileAcc acc φ)[i]) := by
  have hmono {K₁ K₂ idx : ℕ} {node : FlatNode} (hK : K₁ ≤ K₂) (hv : node.Valid K₁ idx) :
      node.Valid K₂ idx := by
    cases node <;> first | exact hv.trans hK | exact ⟨hv.1.trans hK, hv.2⟩
  have happend (l : List FlatNode) (node : FlatNode)
      (hl : ∀ i (hi : i < l.length), FlatNode.Valid (maxListArity l) i l[i])
      (hnode : FlatNode.Valid node.maxArity l.length node)
      (i : ℕ) (hi : i < (l ++ [node]).length) :
      FlatNode.Valid (maxListArity (l ++ [node])) i (l ++ [node])[i] := by
    rw [show maxListArity (l ++ [node]) = max (maxListArity l) node.maxArity by
      simp [maxListArity] ]
    by_cases hlt : i < l.length
    · exact List.getElem_append_left hlt ▸ hmono (le_max_left _ _) (hl i hlt)
    · obtain rfl : i = l.length := by grind [List.length_append, List.length_singleton]
      simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] using
        hmono (le_max_right _ _) hnode
  induction φ generalizing acc with
  | falsum | equal _ _ =>
    exact ⟨List.prefix_append _ _, by simp [compileAcc], fun hl => happend acc _ hl le_rfl⟩
  | rel r _ => rcases r with (_ | _) | (_ | _) <;>
    exact ⟨List.prefix_append _ _, by simp [compileAcc], fun hl => happend acc _ hl le_rfl⟩
  | @imp m φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨hp₁, hl₁, hv₁⟩ := ih₁ acc
    obtain ⟨hp₂, hl₂, hv₂⟩ :=
      ih₂ (compileAcc acc φ₁ ++ [FlatNode.not m ((compileAcc acc φ₁).length - 1)])
    exact ⟨hp₁.trans ((List.prefix_append _ _).trans (hp₂.trans (List.prefix_append _ _))),
      by grind [compileAcc, List.length_append, List.length_singleton], fun hacc =>
        happend _ (.or m _ _)
          (hv₂ (happend _ (.not m _) (hv₁ hacc) ⟨le_rfl, by omega⟩))
          ⟨le_rfl, by grind [List.length_append, List.length_singleton],
            by grind [List.length_append, List.length_singleton]⟩⟩
  | @all m ψ ih =>
    obtain ⟨hp, hl, hv⟩ := ih acc
    exact ⟨hp.trans (List.prefix_append _ _),
      by grind [compileAcc, List.length_append, List.length_singleton],
      fun hacc => happend _ (.all m _) (hv hacc) ⟨le_rfl, by omega⟩⟩

private theorem flatCircuit_trace_node {nodes : List FlatNode} {K : ℕ}
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    {n : ℕ} (x : BitString n) {l : List FlatNode} {node : FlatNode}
    (hpref : l ++ [node] <+: nodes)
    (g : Fin (nodes.length * 2 ^ (K * Nat.size n)))
    (hgid : g.val / 2 ^ (K * Nat.size n) = (l ++ [node]).length - 1) :
    ∃ hv : node.Valid K (g.val / 2 ^ (K * Nat.size n)),
      ∀ line : Line Unbounded.signature n g.val,
        flatGateLineOfNode K n g.val node hv = line →
        (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate g) =
          Unbounded.interpretation line.op fun a =>
            (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
              (Wire.castLE g.isLt.le (line.wires a)) := by
  have hgid' : g.val / 2 ^ (K * Nat.size n) = l.length := by
    grind [List.length_append, List.length_singleton]
  have hlt := (Nat.div_lt_iff_lt_mul (by positivity)).mpr g.isLt
  have hnode : nodes[g.val / 2 ^ (K * Nat.size n)]'hlt = node := by
    have hget := List.IsPrefix.getElem hpref (i := l.length) (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hget
    simpa only [hgid'] using hget.symm
  refine ⟨hnode ▸ hvalid _ hlt, fun line hline => ?_⟩
  rw [Program.trace_gate, Program.lines_ofLines, show flatGateLine nodes K hvalid n g = line from
    ((show ∀ nd h₁, nd = node → flatGateLineOfNode K n g.val nd h₁ =
        flatGateLineOfNode K n g.val node (hnode ▸ hvalid _ hlt) by
      rintro _ _ rfl
      rfl) _ _ hnode).trans hline]
  rfl

private theorem flatCircuit_trace_static {nodes : List FlatNode} {K : ℕ}
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    {n m : ℕ} (x : BitString n) (a : StaticAtom m) {acc : List FlatNode}
    (hpref : acc ++ [FlatNode.static m a] <+: nodes)
    {g : Fin (nodes.length * 2 ^ (K * Nat.size n))}
    (hgid : g.val / 2 ^ (K * Nat.size n) = (acc ++ [FlatNode.static m a]).length - 1) :
    (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x (.gate g) =
      a.eval n (gateCoord (Nat.size n) g.val) := by
  obtain ⟨_, htr⟩ := flatCircuit_trace_node hvalid x hpref g hgid
  cases ha : a.eval n (gateCoord (Nat.size n) g.val)
  · simp [htr ⟨.or 0, Fin.elim0⟩ (by simp [flatGateLineOfNode, ha])]
  · simp [htr ⟨.and 0, Fin.elim0⟩ (by simp [flatGateLineOfNode, ha])]

private theorem flatCircuit_eval_compileAcc {nodes : List FlatNode} {K : ℕ}
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    {n : ℕ} (x : BitString n) (hw : 2 ≤ (List.ofFn x).length) :
    ∀ {m : ℕ}
      (φ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).BoundedFormula
        Empty m)
      (acc : List FlatNode),
      compileAcc acc φ <+: nodes →
      ∀ (v : Fin m → Fin (List.ofFn x).length) (g : Fin (nodes.length * 2 ^ (K * Nat.size n))),
        g.val / 2 ^ (K * Nat.size n) = (compileAcc acc φ).length - 1 →
        (∀ r : Fin m, gateCoord (Nat.size n) g.val r.val = (v r).val) →
        ((Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate g) = true ↔
          @BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord (List.ofFn x) hw) _ _ _ φ
            Empty.elim v) := by
  have hlen_w : (List.ofFn x).length = n := List.length_ofFn
  let rt {m : ℕ} (v : Fin m → Fin (List.ofFn x).length)
      (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
        (Empty ⊕ Fin m)) :=
    @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord (List.ofFn x) hw) _ _ (Sum.elim Empty.elim v) t
  let mkChild (c : ℕ) (g : Fin _) (hc : c < g.val / 2 ^ (K * Nat.size n)) :
      Fin (nodes.length * 2 ^ (K * Nat.size n)) :=
    ⟨c * 2 ^ (K * Nat.size n) + g.val % 2 ^ (K * Nat.size n),
      lt_trans (childGate_lt_parent hc rfl (Nat.mod_lt _ (by positivity))) g.isLt⟩
  have hdiv (c g : ℕ) :=
    Nat.mul_add_div_of_lt (m := 2 ^ (K * Nat.size n)) c (Nat.mod_lt g (by positivity))
  have hterm {m} (v : Fin m → _) (g : Fin (nodes.length * 2 ^ (K * Nat.size n))) henv t :=
    hlen_w ▸ evalTermNat_eq_realize hw t v (gateCoord (Nat.size n) g.val) henv
  have hcoord {m : ℕ} (hvm : m ≤ K) (g c : ℕ) (r : Fin m) :
      gateCoord (Nat.size n) (c * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n)) r.val =
        gateCoord (Nat.size n) g r.val := by
    rw [gateCoord_mul_two_pow_add (lt_of_lt_of_le r.isLt hvm),
      gateCoord_mod_two_pow (lt_of_lt_of_le r.isLt hvm)]
  intro m φ
  induction φ with
  | falsum =>
    intro acc hpref _ g hgid _
    simp [flatCircuit_trace_static hvalid x .falsum hpref hgid, StaticAtom.eval,
      BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro acc hpref v g hgid henv
    simp [flatCircuit_trace_static hvalid x (.eq t₁ t₂) hpref hgid, StaticAtom.eval,
      BoundedFormula.Realize, hterm v g henv, Fin.val_inj]
  | rel r ts =>
    intro acc hpref v g hgid henv
    rcases r with (_ | b) | (_ | _)
    · rw [flatCircuit_trace_static hvalid x (.lt (ts 0) (ts 1)) hpref hgid, StaticAtom.eval,
        decide_eq_true_eq, hterm v g henv, hterm v g henv]
      exact Fin.lt_def.symm.trans
        (Cslib.Logic.WordMSO.wordStructure.relMap_ltSymb (List.ofFn x) fun i => rt v (ts i)).symm
    · obtain ⟨_, htr⟩ := flatCircuit_trace_node hvalid x hpref g hgid
      have hpos : evalTermNat n (gateCoord (Nat.size n) g.val) (ts 0) < n := by
        rw [hterm v g henv]
        exact Nat.lt_of_lt_of_eq (rt v (ts 0)).isLt hlen_w
      rw [show (Program.ofLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
            (.gate g) = decide (x ⟨_, hpos⟩ = b) by
          cases b
          · simp [htr ⟨.not, fun _ => .input ⟨_, hpos⟩⟩ (by simp [flatGateLineOfNode, hpos]),
              Wire.castLE]
          · simp [htr ⟨.and 1, fun _ => .input ⟨_, hpos⟩⟩ (by simp [flatGateLineOfNode, hpos]),
              Wire.castLE],
        decide_eq_true_eq,
        show x ⟨_, hpos⟩ = (List.ofFn x)[(rt v (ts 0)).val]'(rt v (ts 0)).isLt from
          (congrArg x (Fin.ext (hterm v g henv (ts 0)))).trans
            (List.getElem_ofFn (f := x) (h := (rt v (ts 0)).isLt)).symm]
      exact (Cslib.Logic.WordMSO.wordStructure.relMap_letterSymb (List.ofFn x) b
        fun i => rt v (ts i)).symm
    · rw [flatCircuit_trace_static hvalid x (.le (ts 0) (ts 1)) hpref hgid, StaticAtom.eval,
        decide_eq_true_eq, hterm v g henv, hterm v g henv]
      exact Fin.le_def.symm
    · rw [flatCircuit_trace_static hvalid x (.bit (ts 0) (ts 1)) hpref hgid, StaticAtom.eval,
        hterm v g henv, hterm v g henv]
      exact Iff.rfl
  | @imp m φ₁ φ₂ ih₁ ih₂ =>
    intro acc hpref v g hgid henv
    let acc₁ := compileAcc acc φ₁
    let acc₂ := acc₁ ++ [FlatNode.not m (acc₁.length - 1)]
    have hpref₃ := (List.prefix_append _ _).trans hpref
    have hpref₂ := (compileAcc_spec acc₂ φ₂).1.trans hpref₃
    obtain ⟨hv, htr_or⟩ := flatCircuit_trace_node hvalid x hpref g hgid
    let g₂ := mkChild (acc₂.length - 1) g hv.2.1
    obtain ⟨hv₂, htr_not⟩ := flatCircuit_trace_node hvalid x hpref₂ g₂ (hdiv _ g.val)
    have h₁ := ih₁ acc ((List.prefix_append _ _).trans hpref₂) v
      (mkChild (acc₁.length - 1) g₂ hv₂.2) (hdiv _ g₂.val)
      fun r => (hcoord hv₂.1 g₂.val _ r).trans ((hcoord hv.1 g.val _ r).trans (henv r))
    have h₂ := ih₂ acc₂ hpref₃ v (mkChild ((compileAcc acc₂ φ₂).length - 1) g hv.2.2)
      (hdiv _ g.val) fun r => (hcoord hv.1 g.val _ r).trans (henv r)
    dsimp only [mkChild] at h₁ h₂ htr_not
    simp only [htr_or _ rfl, flatGateLineOfNode, Unbounded.interpretation_or, decide_eq_true_eq,
      Fin.exists_fin_two, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, Wire.castLE,
      Fin.castLE_mk, BoundedFormula.Realize]
    rw [htr_not _ rfl]
    simp only [flatGateLineOfNode, Unbounded.interpretation_not, Wire.castLE, Fin.castLE_mk,
      Bool.not_eq_true', Bool.eq_false_iff]
    tauto
  | @all m ψ ih =>
    intro acc hpref v g hgid henv
    obtain ⟨hv, htr_all⟩ := flatCircuit_trace_node hvalid x hpref g hgid
    simp only [htr_all _ rfl, flatGateLineOfNode, Unbounded.interpretation_and, Wire.castLE,
      Fin.castLE_mk, decide_eq_true_eq, BoundedFormula.Realize]
    have hchild (j : Fin n) :=
      ih acc ((List.prefix_append _ _).trans hpref)
        (Fin.snoc v ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen_w.symm⟩)
        ⟨((compileAcc acc ψ).length - 1) * 2 ^ (K * Nat.size n) +
          (j.val * 2 ^ (m * Nat.size n) + g.val % 2 ^ (m * Nat.size n)),
          lt_trans (childGate_lt_parent hv.2 rfl
            (allChildGate_low_lt hv.1 (lt_trans j.isLt (Nat.lt_size_self n)))) g.isLt⟩
        (Nat.mul_add_div_of_lt _
          (allChildGate_low_lt hv.1 (lt_trans j.isLt (Nat.lt_size_self n))))
        fun r => (gateCoord_allChild hv.1 (lt_trans j.isLt (Nat.lt_size_self n)) r).trans
          (Fin.lastCases (by simp) (fun r' => by simp [Nat.ne_of_lt r'.isLt, henv r']) r)
    exact ⟨fun h j => (hchild ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen_w⟩).1 (h _),
      fun h j => (hchild j).2 (h ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen_w.symm⟩)⟩

/-! #### Linear-time DCL decider for compiled `FlatNode` circuits -/

private theorem deg_evalTerm {m : ℕ}
    (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m)) :
    ComputableInDegree
      (fun q : TC0DCLQuery => evalTermNat q.inputLen (gateCoord (Nat.size q.inputLen) q.arg0) t)
      encTC0DCLQuery encNat 1 1 := by
  rcases t with (e | i) | ⟨f | c, _⟩
  · exact e.elim
  · dsimp only [evalTermNat, gateCoord]; degree
  · exact f.elim
  · cases c <;> (dsimp only [evalTermNat, Cslib.Logic.FO.Ordered.NumericFunction.index]; degree)

private theorem deg_evalStaticAtom {m : ℕ} (a : StaticAtom m) :
    ComputableInDegree
      (fun q : TC0DCLQuery => a.eval q.inputLen (gateCoord (Nat.size q.inputLen) q.arg0))
      encTC0DCLQuery encBool 1 1 := by
  cases a with
  | falsum => degree [StaticAtom.eval]
  | eq t₁ t₂ | lt t₁ t₂ | le t₁ t₂ | bit t₁ t₂ =>
    have := deg_evalTerm t₁; have := deg_evalTerm t₂; degree [StaticAtom.eval]

private def dclNodeList (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool) :
    List (FlatNode × ℕ) → TC0DCLQuery → Bool
  | [], _ => false
  | (node, idx) :: rest, q =>
    (decide (q.arg0 / 2 ^ (K * Nat.size q.inputLen) = idx) && matchNode node q) ||
    dclNodeList K matchNode rest q

private abbrev dclKindList (K : ℕ) : List (FlatNode × ℕ) → TC0DCLQuery → Bool :=
  dclNodeList K fun node q => decide (nodeKindCode q.inputLen q.arg0 node = q.arg1)

private abbrev dclEdgeList (K : ℕ) : List (FlatNode × ℕ) → TC0DCLQuery → Bool :=
  dclNodeList K fun node q => nodeEdgeMatch K q.inputLen q.arg0 q.arg1 q.arg2 node

private theorem deg_nodeKindEq (node : FlatNode) :
    ComputableInDegree
      (fun q : TC0DCLQuery => decide (nodeKindCode q.inputLen q.arg0 node = q.arg1))
      encTC0DCLQuery encBool 1 1 := by
  cases node with
  | static _ a => have := deg_evalStaticAtom a; degree [nodeKindCode]
  | letter _ _ t => have := deg_evalTerm t; degree [nodeKindCode]
  | not _ _ | or _ _ _ | all _ _ => degree [nodeKindCode]

private theorem deg_nodeEdgeMatch (K : ℕ) (node : FlatNode) :
    ComputableInDegree
      (fun q : TC0DCLQuery => nodeEdgeMatch K q.inputLen q.arg0 q.arg1 q.arg2 node)
      encTC0DCLQuery encBool 1 1 := by
  cases node with
  | letter _ _ t => have := deg_evalTerm t; degree [nodeEdgeMatch]
  | static _ _ | not _ _ | or _ _ _ | all _ _ => degree [nodeEdgeMatch]

private theorem deg_dclNodeList (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool)
    (hm : ∀ node, ComputableInDegree (matchNode node) encTC0DCLQuery encBool 1 1)
    (pairs : List (FlatNode × ℕ)) :
    ComputableInDegree (dclNodeList K matchNode pairs) encTC0DCLQuery encBool 1 1 := by
  induction pairs with
  | nil =>
    dsimp only [dclNodeList]
    degree
  | cons p rest ih =>
    have := hm p.1
    dsimp only [dclNodeList]
    degree

private theorem dclNodeList_eq_true_iff (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool)
    (pairs : List (FlatNode × ℕ)) (q : TC0DCLQuery) :
    dclNodeList K matchNode pairs q = true ↔
      ∃ p ∈ pairs, q.arg0 / 2 ^ (K * Nat.size q.inputLen) = p.2 ∧ matchNode p.1 q = true := by
  induction pairs with
  | nil => simp [dclNodeList]
  | cons p rest ih =>
    simp only [dclNodeList, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    grind

/-! #### Small-length (`n = 0, 1`) single-gate circuits and per-length DCL specifications -/

private def circuitLen0 (b0 : Bool) : Circuit Unbounded.signature 0 1 :=
  if b0 then Circuit.oneGate (σ := Unbounded.signature) (.and 0) Fin.elim0
  else Circuit.oneGate (σ := Unbounded.signature) (.or 0) Fin.elim0

private def circuitLen1 (b10 b11 : Bool) : Circuit Unbounded.signature 1 1 :=
  match b10, b11 with
  | false, false => Circuit.oneGate (σ := Unbounded.signature) (.or 0) Fin.elim0
  | true, true => Circuit.oneGate (σ := Unbounded.signature) (.and 0) Fin.elim0
  | false, true => Circuit.oneGate (σ := Unbounded.signature) (.and 1) fun _ => 0
  | true, false => Circuit.oneGate (σ := Unbounded.signature) .not fun _ => 0

private def dclOneGate (n kindCode : ℕ) (hasEdge : Bool) (q : TC0DCLQuery) : Bool :=
  (decide (q.tag = 0) && decide (q.arg0 = n) && decide (q.arg1 = 0) && decide (q.arg2 = 0)) ||
  (decide (q.tag = 1) && decide (q.arg0 = 0) && decide (q.arg1 = kindCode) &&
    decide (q.arg2 = 0)) ||
  (hasEdge && decide (q.tag = 2) && decide (q.arg0 = 0) && decide (q.arg1 = 0) &&
    decide (q.arg2 = 0))

private theorem dcl_oneGate_iff {n : ℕ} (op : Unbounded.Op) (wires : Fin op.arity → Fin n)
    (har : op.arity ≤ 1) (hw : ∀ i, (wires i).val = 0) (tag a0 a1 a2 : ℕ) :
    let C₁ := Circuit.oneGate (σ := Unbounded.signature) op wires
    (match tag with
      | 0 => a0 = (C₁.outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < C₁.size,
          (AC0GateKind.ofOp (C₁.program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < C₁.size)
          (hj : a1 < (C₁.program.lines ⟨a0, hg⟩).op.arity),
          ((C₁.program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    dclOneGate n (AC0GateKind.ofOp op).toNat (decide (op.arity = 1))
      ⟨tag, n, a0, a1, a2⟩ = true := by
  intro C₁
  simp only [C₁, dclOneGate, Circuit.oneGate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  match tag with
  | 0 =>
    simp only [Wire.toNat_gate, Nat.zero_ne_one, Nat.reduceEqDiff, false_and, and_false, or_false,
      true_and, and_assoc]
    tauto
  | 1 =>
    simp only [Nat.one_ne_zero, Nat.reduceEqDiff, and_false, false_and, false_or, or_false,
      true_and]
    refine ⟨fun ⟨hg, hk, ha2⟩ => ?_, fun ⟨⟨h0, h1⟩, h2⟩ => ?_⟩
    · obtain rfl : a0 = 0 := Nat.lt_one_iff.1 hg
      exact ⟨⟨rfl, hk.symm⟩, ha2⟩
    · subst h0 h1
      exact ⟨Nat.zero_lt_one, rfl, h2⟩
  | 2 =>
    simp only [Nat.reduceEqDiff, false_and, false_or]
    refine ⟨fun ⟨hg, hj, hw'⟩ => ?_, fun ⟨⟨⟨⟨har1, _⟩, ha0⟩, ha1⟩, ha2⟩ => ?_⟩
    · obtain rfl : a0 = 0 := Nat.lt_one_iff.1 hg
      change a1 < op.arity at hj
      obtain rfl : a1 = 0 := by omega
      exact ⟨⟨⟨⟨by omega, trivial⟩, rfl⟩, rfl⟩, hw'.symm.trans (hw ⟨0, hj⟩)⟩
    · subst ha0 ha1 ha2
      exact ⟨Nat.zero_lt_one, show 0 < op.arity by omega, hw _⟩
  | _ + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and, or_false,
      Nat.reduceEqDiff]

private def kindCodeLen1 (b10 b11 : Bool) : ℕ :=
  match b10, b11 with
  | false, false => 2
  | true, true | false, true => 1
  | true, false => 0

private def dclFlat (nodes : List FlatNode) (K : ℕ) (q : TC0DCLQuery) : Bool :=
  (decide (q.tag = 0) &&
    decide (q.arg0 = q.inputLen + (nodes.length - 1) * 2 ^ (K * Nat.size q.inputLen)) &&
    decide (q.arg1 = 0) && decide (q.arg2 = 0)) ||
  (decide (q.tag = 1) && dclKindList K nodes.zipIdx q && decide (q.arg2 = 0)) ||
  (decide (q.tag = 2) && dclEdgeList K nodes.zipIdx q)

private theorem dcl_flatCircuit_iff (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (m tag a0 a1 a2 : ℕ) :
    let C := flatCircuit nodes K hvalid hne m
    (match tag with
      | 0 => a0 = (C.outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < C.size,
          (AC0GateKind.ofOp (C.program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < C.size)
          (hj : a1 < (C.program.lines ⟨a0, hg⟩).op.arity),
          ((C.program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    dclFlat nodes K ⟨tag, m, a0, a1, a2⟩ = true := by
  have hlookup (P : FlatNode → Prop) :
      (∃ p ∈ nodes.zipIdx, a0 / 2 ^ (K * Nat.size m) = p.2 ∧ P p.1) ↔
      ∃ hg : a0 < nodes.length * 2 ^ (K * Nat.size m),
        P (nodes[a0 / 2 ^ (K * Nat.size m)]'((Nat.div_lt_iff_lt_mul (by positivity)).mpr hg)) := by
    simp only [Prod.exists, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    exact ⟨fun ⟨_, _, ⟨hi, hget⟩, hdiv, hP⟩ =>
        ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mp (hdiv ▸ hi),
          by simpa only [hdiv, hget] using hP⟩,
      fun ⟨hg, hP⟩ => ⟨_, _, ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mpr hg, rfl⟩, rfl, hP⟩⟩
  simp only [flatCircuit, dclFlat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  match tag with
  | 0 =>
    simp only [Wire.toNat_gate, Nat.zero_ne_one, Nat.reduceEqDiff, false_and, or_false, true_and,
      and_assoc]
  | 1 =>
    simp only [Nat.one_ne_zero, false_and, true_and, Nat.reduceEqDiff, false_or, or_false,
      dclKindList, dclNodeList_eq_true_iff, decide_eq_true_eq,
      hlookup (fun node => nodeKindCode m a0 node = a1), Program.lines_ofLines, Line.mapWires_op,
      flatGateLine, flatGateLineOfNode_kind]
    tauto
  | 2 =>
    simp only [Nat.reduceEqDiff, false_and, false_or, true_and, dclEdgeList,
      dclNodeList_eq_true_iff, hlookup (fun node => nodeEdgeMatch K m a0 a1 a2 node = true)]
    refine exists_congr fun hg => ?_
    rw [Program.lines_ofLines]
    simpa only [Line.mapWires, Function.comp_apply, Wire.toNat_castLE, flatGateLine] using
      flatGateLineOfNode_edge_iff K m a0 a1 a2 _ _
  | _ + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and, or_false,
      Nat.reduceEqDiff]

/-- Forward inclusion `Complexity.LH encBits ⊆ DLOGTIMEUniformAC0`: the uniform
`FO(≤, BIT)`-to-`AC⁰` compilation step of the Barrington–Immerman–Straubing characterization
`LH = DLOGTIME-uniform AC⁰` (following [BarringtonImmermanStraubing1990] and [Vollmer1999,
Definition 4.28] for binary-DCL `DLOGTIME`-uniformity; cf. [Immerman1999, Theorems 5.22 and 5.30,
Corollary 5.32], which states `AC⁰` with FO-uniformity as in Definitions 5.16–5.17; the converse
`DLOGTIMEUniformAC0 ⊆ LH` remains open, tracked in #15177). Every ordered first-order sentence over
`FO(≤, BIT)` on binary words compiles to a `DLOGTIME`-uniform `AC⁰` circuit family, with finite
lengths `n = 0, 1` handled by 1-gate circuits. -/
theorem LH_subset_DLOGTIMEUniformAC0 :
    Complexity.LH encBits ⊆ DLOGTIMEUniformAC0 := by
  classical
  rintro (A : Language Bool) ⟨φ, hφ⟩
  let nodes : List FlatNode := compileAcc [] φ
  let K : ℕ := maxListArity nodes
  have hne : 0 < nodes.length := (compileAcc_spec [] φ).2.1
  have hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i] :=
    (compileAcc_spec [] φ).2.2 fun _ hi => absurd hi (Nat.not_lt_zero _)
  obtain ⟨b0, hb0⟩ : ∃ b, (b = true ↔ [] ∈ A) := ⟨decide ([] ∈ A), decide_eq_true_iff⟩
  obtain ⟨b10, hb10⟩ : ∃ b, (b = true ↔ [false] ∈ A) := ⟨decide ([false] ∈ A), decide_eq_true_iff⟩
  obtain ⟨b11, hb11⟩ : ∃ b, (b = true ↔ [true] ∈ A) := ⟨decide ([true] ∈ A), decide_eq_true_iff⟩
  let C : ∀ n, Circuit Unbounded.signature n 1
    | 0 => circuitLen0 b0
    | 1 => circuitLen1 b10 b11
    | n + 2 => flatCircuit nodes K hvalid hne (n + 2)
  refine ⟨C, max 1 nodes.length, fun n => nodes.length * (2 * n + 2) ^ K + n + 2, by fun_prop,
    ?_, fun n => ?_⟩
  · let dec : TC0DCLQuery → Bool := fun q =>
      if decide (q.inputLen = 0) then dclOneGate 0 (if b0 then 1 else 2) false q
      else if decide (q.inputLen = 1) then dclOneGate 1 (kindCodeLen1 b10 b11) (b10 != b11) q
      else dclFlat nodes K q
    have hdec : ComputableInDegree dec encTC0DCLQuery encBool 1 1 := by
      have := deg_dclNodeList K _ deg_nodeKindEq nodes.zipIdx
      have := deg_dclNodeList K _ (deg_nodeEdgeMatch K) nodes.zipIdx
      degree [dec, dclOneGate, dclFlat, dclKindList, dclEdgeList]
    refine (show ac0DirectConnectionLanguage C = {q | dec q = true} from ?_).symm ▸
      Complexity.setOf_mem_DTIME_of_computableInO hdec.inO_one fun _ => le_rfl
    ext ⟨tag, n, a0, a1, a2⟩
    simp only [ac0DirectConnectionLanguage, Set.mem_ofPred_eq]
    match n with
    | 0 => cases b0 <;> exact dcl_oneGate_iff _ _ (by decide) (fun i => i.elim0) tag a0 a1 a2
    | 1 => cases b10 <;> cases b11 <;>
        exact dcl_oneGate_iff _ _ (by decide) (fun i => by first | exact i.elim0 | rfl) tag a0 a1 a2
    | n + 2 =>
      simp only [dec, show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte, C]
      exact dcl_flatCircuit_iff nodes K hvalid hne (n + 2) tag a0 a1 a2
  · refine ⟨fun x => funext fun o => ?_, ?_⟩
    · rw [Subsingleton.elim o 0, single, Bool.eq_iff_iff, Language.slice_eq_true_iff]
      match n with
      | 0 =>
        rw [List.eq_nil_of_length_eq_zero List.length_ofFn, ← hb0]
        cases b0 <;> simp [C, circuitLen0, Circuit.eval_oneGate]
      | 1 =>
        rw [List.ofFn_succ, List.ofFn_zero]
        cases hx : x 0 <;> (first | rw [← hb10] | rw [← hb11]) <;>
          cases b10 <;> cases b11 <;> simp [C, circuitLen1, Circuit.eval_oneGate, hx]
      | n + 2 =>
        have hge2 : 2 ≤ (List.ofFn x).length :=
          (List.length_ofFn (f := x)).symm ▸ Nat.le_add_left 2 n
        refine Iff.trans ?_ (hφ (List.ofFn x) hge2).symm
        simp only [C, flatCircuit, Circuit.eval, Function.comp_apply, Sentence.Realize,
          Formula.Realize, Subsingleton.elim (default : Fin 0 → _) Fin.elim0,
          Subsingleton.elim (default : Empty → _) Empty.elim]
        exact flatCircuit_eval_compileAcc hvalid x hge2 φ [] (List.prefix_refl _) Fin.elim0
          ⟨(nodes.length - 1) * 2 ^ (K * Nat.size (n + 2)),
            Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩
          (Nat.mul_div_cancel _ (by positivity)) (fun r => r.elim0)
    · have hone {m : ℕ} (op : Unbounded.Op) (wires : Fin op.arity → Fin m) (har : op.arity ≤ 1) :
          let C₁ := Circuit.oneGate (σ := Unbounded.signature) op wires
          C₁.depth ≤ max 1 nodes.length ∧ C₁.size ≤ nodes.length * (2 * m + 2) ^ K + m + 2 ∧
            C₁.FanInAtMost (nodes.length * (2 * m + 2) ^ K + m + 2) :=
        ⟨(Circuit.depth_oneGate _ _).le.trans (le_max_left 1 _), Nat.le_add_left 1 _,
          (Circuit.fanInAtMost_oneGate _ _ _).mpr (har.trans (by omega))⟩
      match n with
      | 0 => cases b0 <;> exact hone _ _ (by decide)
      | 1 => cases b10 <;> cases b11 <;> exact hone _ _ (by decide)
      | n + 2 =>
        have hpow : 2 ^ (K * Nat.size (n + 2)) ≤ (2 * (n + 2) + 2) ^ K := by
          have h := two_pow_length_encNat_le (n + 2)
          rw [encNat_apply, Nat.size_eq_bits_len] at h
          rw [Nat.mul_comm, pow_mul]
          exact Nat.pow_le_pow_left (by omega) K
        exact ⟨(flatCircuit_depth_le nodes K hvalid hne (n + 2)).trans (le_max_right 1 _),
          ((Nat.mul_le_mul_left nodes.length hpow).trans (Nat.le_add_right ..)).trans
            (Nat.le_add_right ..),
          (flatCircuit_fanInAtMost nodes K hvalid hne (n + 2)).mono (Nat.le_add_left _ _)⟩

end Cslib.Circuits.Boolean
