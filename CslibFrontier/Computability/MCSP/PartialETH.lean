/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ReadOnce
public import CslibFrontier.Computability.Complexity.FineGrained.PermutationIndependentSet
public import CslibFrontier.Computability.MCSP.PartialNP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UpdateSimp

/-!
# Ilango's reduction to Partial-Function MCSP (`PartialMCSP`)

This module formalizes Rahul Ilango's reduction from Bipartite Permutation Independent Set to the
partial-function Minimum Circuit Size Problem (`MCSP*` / `PartialMCSP`), the reduction behind his
lower bound [Ilango2020FOCS, Theorem I.3, pp. 424, 427–428; ECCC TR20-183, Section 1.2.2,
Theorem 3, p. 6, and Section 3, Theorem 11 (p. 20) & Lemma 12 (p. 22), construction and proof
pp. 21–26]. Ilango's model is `PartialMCSP.BinaryGate`, which counts binary AND/OR gates on a
full partial truth table. The all-gate `PartialMCSP` and the monotone read-once
`PartialMCSP.MonotoneReadOnce` are library variants to which the same reduction applies. The
source concludes, under the Exponential Time Hypothesis (`ETH`), that the problem on partial
Boolean functions of arity $m$ (truth-table size $N = 2^m$) is not decidable in time
$2^{o(m \log m)} = N^{o(\log \log N)}$. `Cslib.Complexity.CountingNativeEndpoint.not_ETH` refutes
that hypothesis, so this module proves no lower bound.

It states the transfer of upper bounds along the reduction instead, with the quantifiers of
`DecidableInSubexpTime`. Suppose that for every $\delta > 0$ one of the three problems is decidable
within time $2^{\delta m \log_2 m}$ times a polynomial in the length of the encoded instance, where
the machine and the polynomial may depend on $\delta$. Then the same holds for
`BipartitePermutationIndependentSet` with $n \log_2 n$ in place of $m \log_2 m$
(`Cslib.PartialMCSP.decidableInSubexpTime_bpis_of_ilangoReduction`), and hence for `ThreeColoring`
with $|V|$
(`Cslib.Complexity.DecidableInSubexpTime.threeColoring_of_bipartitePermutationIndependentSet`).

## Overview of the reduction and faithfulness

1. **Source problem** (`BipartitePermutationIndependentSet`):
   Given an instance $G = (n, E)$ of `$2n \times 2n$ Bipartite Permutation Independent Set` with
   parameter $n$ and directed pair-edges $E \subseteq ([n] \times [n])^2$, decide whether there
   exist permutations $\sigma_1, \sigma_2 \in S_n$ (equivalently, a block-preserving permutation
   $\pi \in S_{2n}$ on $[0, n) \cup [n, 2n)$) avoiding all conflict edges in $E$. The
   Lokshtanov–Marx–Saurabh theorem [LokshtanovMarxSaurabh2018, Theorem 2.11]; [Ilango2020FOCS,
   Section III.B, p. 427; ECCC TR20-183, Section 3, Theorem 10, p. 20] rules out
   $2^{o(n \log n)}$-time algorithms for it under `ETH`; this library formalizes the reduction from
   3-coloring behind that theorem
   (`Cslib.Complexity.DecidableInSubexpTime.threeColoring_of_bipartitePermutationIndependentSet`).

2. **Ilango's partial Boolean function $\gamma_G$** (`PartialMCSP.ilangoGamma`,
   [Ilango2020FOCS, Section III.B, p. 428; ECCC TR20-183, Section 3, p. 21]):
   For $n = G.n$, $\gamma_G : \{0, 1\}^{6n} \to \mathrm{Option\ Bool}$ views a $6n$-bit input as a
   triple $(x, y, z) \in \{0, 1\}^{2n} \times \{0, 1\}^{2n} \times \{0, 1\}^{2n}$ and is defined by
   seven clauses:
   * (1) If $x = 0^{2n}$: $\bigvee_{i \in [2n]} (y_i \wedge z_i)$.
   * (2) If $x = 1^{2n}$: $\bigvee_{i \in [2n]} z_i$.
   * (3) If $z = 1^{2n}$: $\bigvee_{i \in [2n]} (x_i \vee y_i)$.
   * (4) If $z = 0^{2n}$: $0$ (`false`).
   * (5) If $z = 1^n 0^n$ and $y = 0^{2n}$: $\bigvee_{i < n} x_i$.
   * (6) If $z = 0^n 1^n$ and $y = 0^{2n}$: $\bigvee_{n \le i < 2n} x_i$.
   * (7) If $\exists ((j, k), (j', k')) \in E$ with $(x, y, z) = (\overline{e_k}\,\overline{e_{k'}},
     0^{2n}, e_j\,e_{j'})$: $1$ (`true`).
   * Otherwise: $?$ (`none`).

3. **Rigidity of read-once formulas for Clauses 1–3**
   (`PosFormula.exists_perm_of_agreesWith_ilango`,
   [ECCC TR20-183, Section 3, Lemma 12, pp. 22, 24–26]):
   Any read-once positive formula $F$ on $6n$ variables ($n \ge 1$) of leaf size $6n$ (i.e., binary
   gate size $6n - 1$) that agrees with Clauses (1)–(3) computes
   $(x, y, z) \mapsto \bigvee_{i \in [2n]} ((x_{\pi(i)} \vee y_i) \wedge z_i)$ for some permutation
   $\pi \in S_{2n}$.

4. **Equivalence across circuit and formula models**
   ([ECCC TR20-183, Section 3, Theorem 11, p. 20, construction and proof pp. 21–24]):
   For $n \ge 2$, the instance `ilangoInstance G` of arity $6n$ and threshold $s = 6n - 1$ has all
   $6n$ variables positively essential (`ilangoInstance_posEssential`). By
   `Circuit.exists_posFormula_of_cost_binaryCost_le`, any circuit $c$ with at most $6n - 1$ binary
   (`AND`/`OR`) gates agreeing with $\gamma_G$ unfolds into a read-once positive formula of size
   $6n - 1$. Conversely, any satisfying permutation $\pi \in S_{2n}$ yields an explicit read-once
   positive formula $\bigvee_{i \in [2n]} ((x_{\pi(i)} \vee y_i) \wedge z_i)$ of gate size $6n - 1$
   whose compiled circuit has all-gates size $6n - 1$. Thus for $n \ge 2$:
   $$G \in \mathrm{BipartitePermutationIndependentSet}
     \iff \mathrm{ilangoInstance}\, G \in \mathrm{PartialMCSP}
     \iff \mathrm{ilangoInstance}\, G \in \mathrm{PartialMCSP.BinaryGate}
     \iff \mathrm{ilangoInstance}\, G \in \mathrm{PartialMCSP.MonotoneReadOnce}.$$

## Main definitions

* `Cslib.PartialMCSP.MonotoneReadOnce`: partial-function MCSP restricted to read-once positive
  formulas.
* `Cslib.PartialMCSP.ilangoGamma`, `Cslib.PartialMCSP.ilangoInstance`: Ilango's partial Boolean
  function $\gamma_G$ on $6n$ bits and the `PartialMCSP` instance $(\gamma_G, 6n - 1)$.
* `Cslib.PartialMCSP.ilangoReduction`: total reduction from `BipartitePermutationGraph` to
  `PartialMCSP` running in time $2^{O(n)} \cdot \mathrm{poly}(|G|)$.

## Main results

* `Cslib.PartialMCSP.ilangoGamma_packXYZ_antiUnitPair`,
  `Cslib.PartialMCSP.ilangoGamma_congr_of_forall_packXYZ_ne`: the table of $\gamma_G$ reads the
  edge list at one word for each potential edge and nowhere else.
* `Cslib.Circuits.Boolean.PosFormula.exists_perm_of_agreesWith_ilango`: Ilango's Lemma 12
  [ECCC TR20-183, Section 3, Lemma 12, pp. 22, 24–26].
* `Cslib.PartialMCSP.mem_BipartitePermutationIndependentSet_iff_ilangoInstance_mem`: correctness of
  `ilangoInstance` for $2 \le G.n$ across `PartialMCSP`, `PartialMCSP.BinaryGate`, and
  `PartialMCSP.MonotoneReadOnce` [ECCC TR20-183, Section 3, Theorem 11, p. 20, proof pp. 21–24].
* `Cslib.PartialMCSP.exists_computableInO_ilangoReduction`: `ilangoReduction` runs in time
  $2^{O(n)} \cdot \mathrm{poly}(|G|)$.
* `Cslib.PartialMCSP.decidableInSubexpTime_bpis_of_ilangoReduction`: subexponential time in
  $m \log_2 m$ for any of the three `PartialMCSP` variants gives subexponential time in
  $n \log_2 n$ for `BipartitePermutationIndependentSet`, in the rate-by-rate sense of
  `DecidableInSubexpTime`. It transfers an upper bound and proves no lower bound.

## References

* [R. Ilango, *Constant Depth Formula and Partial Function Versions of MCSP are
  Hard*][Ilango2020FOCS]
* [D. Lokshtanov, D. Marx, S. Saurabh, *Slightly Superexponential Parameterized
  Problems*][LokshtanovMarxSaurabh2018]
-/

public section

namespace Cslib

open Circuits Circuits.Boolean Complexity Turing.MultiTapeTM

namespace PartialMCSP

/-! ### Read-once monotone formula variant of `PartialMCSP` -/

/-- **Read-once positive formula variant of `PartialMCSP`** [Ilango2020FOCS, Section III.B; ECCC
TR20-183, Section 3, Theorem 11, p. 20]: instances `x : PartialMCSP.Instance` that agree with some
read-once positive Boolean formula `F : PosFormula x.arity` with at most `x.threshold` binary
gates. -/
@[expose] def MonotoneReadOnce : Set Instance :=
  {x | ∃ F : PosFormula x.arity, F.IsReadOnce ∧ F.size ≤ x.threshold ∧ x.AgreesWith F.eval}

theorem mem_monotoneReadOnce_iff {x : Instance} :
    x ∈ MonotoneReadOnce ↔
      ∃ F : PosFormula x.arity, F.IsReadOnce ∧ F.size ≤ x.threshold ∧ x.AgreesWith F.eval :=
  Iff.rfl

/-- Every yes-instance of `PartialMCSP.MonotoneReadOnce` is a yes-instance of all-gates
`PartialMCSP`, since `F.toCircuit` has `F.toCircuit.size = F.size`. -/
theorem mem_of_mem_monotoneReadOnce {x : Instance} (h : x ∈ MonotoneReadOnce) :
    x ∈ PartialMCSP :=
  let ⟨F, _, hsize, hagree⟩ := h
  mem_iff_exists_circuit.mpr ⟨F.toCircuit, by simpa using hsize, fun y b hy => by
    simpa using hagree y b hy⟩

theorem monotoneReadOnce_subset : MonotoneReadOnce ⊆ PartialMCSP :=
  fun _ => mem_of_mem_monotoneReadOnce

theorem monotoneReadOnce_subset_binaryGate : MonotoneReadOnce ⊆ BinaryGate :=
  fun _ h => mem_binaryGate_of_mem (mem_of_mem_monotoneReadOnce h)

/-! ### Block-of-three-$2n$ coordinates `(x, y, z)` on `Fin (6 * n)` -/

variable {n : ℕ}

/-- Coordinate `i : Fin (2 * n)` of the first block `x` in `Fin (6 * n)`. -/
@[expose] def xVar (i : Fin (2 * n)) : Fin (6 * n) :=
  ⟨i.val, by omega⟩

/-- Coordinate `i : Fin (2 * n)` of the second block `y` in `Fin (6 * n)`. -/
@[expose] def yVar (i : Fin (2 * n)) : Fin (6 * n) :=
  ⟨2 * n + i.val, by omega⟩

/-- Coordinate `i : Fin (2 * n)` of the third block `z` in `Fin (6 * n)`. -/
@[expose] def zVar (i : Fin (2 * n)) : Fin (6 * n) :=
  ⟨4 * n + i.val, by omega⟩

private theorem zVar_injective : Function.Injective (zVar (n := n)) := by
  fin_index [zVar]

@[simp] private theorem xVar_inj {i j : Fin (2 * n)} : xVar i = xVar j ↔ i = j :=
  ⟨fun h => by fin_index [xVar], congrArg xVar⟩

@[simp] private theorem yVar_inj {i j : Fin (2 * n)} : yVar i = yVar j ↔ i = j :=
  ⟨fun h => by fin_index [yVar], congrArg yVar⟩

@[simp] private theorem zVar_inj {i j : Fin (2 * n)} : zVar i = zVar j ↔ i = j :=
  zVar_injective.eq_iff

private theorem xVar_ne_yVar (i j : Fin (2 * n)) : xVar i ≠ yVar j := by
  fin_index [xVar, yVar]

private theorem xVar_ne_zVar (i j : Fin (2 * n)) : xVar i ≠ zVar j := by
  fin_index [xVar, zVar]

private theorem yVar_ne_zVar (i j : Fin (2 * n)) : yVar i ≠ zVar j := by
  fin_index [yVar, zVar]

/-- Every coordinate in `Fin (6 * n)` belongs to the `x`, `y`, or `z` block. -/
private theorem eq_xVar_or_yVar_or_zVar (v : Fin (6 * n)) :
    (∃ i, v = xVar i) ∨ (∃ i, v = yVar i) ∨ (∃ i, v = zVar i) := by
  by_cases h₁ : v.val < 2 * n
  · exact .inl ⟨⟨v.val, h₁⟩, rfl⟩
  · by_cases h₂ : v.val < 4 * n
    · exact .inr (.inl ⟨⟨v.val - 2 * n, by omega⟩, by fin_index [yVar]⟩)
    · exact .inr (.inr ⟨⟨v.val - 4 * n, by omega⟩, by fin_index [zVar]⟩)

/-- The finset of `z`-coordinates in `Fin (6 * n)`. -/
private def zSet (n : ℕ) : Finset (Fin (6 * n)) :=
  Finset.univ.image zVar

private theorem mem_zSet {v : Fin (6 * n)} : v ∈ zSet n ↔ ∃ i, v = zVar i := by
  simp [zSet, eq_comm]

@[simp] private theorem zVar_mem_zSet (i : Fin (2 * n)) : zVar i ∈ zSet n :=
  mem_zSet.mpr ⟨i, rfl⟩

@[simp] private theorem card_zSet (n : ℕ) : (zSet n).card = 2 * n := by
  rw [zSet, Finset.card_image_of_injective _ zVar_injective, Finset.card_univ, Fintype.card_fin]

/-- Extract the `x`-block of a $6n$-bit string. -/
@[expose] def unpackX (w : BitString (6 * n)) : BitString (2 * n) :=
  fun i => w (xVar i)

/-- Extract the `y`-block of a $6n$-bit string. -/
@[expose] def unpackY (w : BitString (6 * n)) : BitString (2 * n) :=
  fun i => w (yVar i)

/-- Extract the `z`-block of a $6n$-bit string. -/
@[expose] def unpackZ (w : BitString (6 * n)) : BitString (2 * n) :=
  fun i => w (zVar i)

/-- Pack three $2n$-bit strings `(x, y, z)` into a single $6n$-bit string. -/
@[expose] def packXYZ (x y z : BitString (2 * n)) (v : Fin (6 * n)) : Bool :=
  if h₁ : v.val < 2 * n then x ⟨v.val, h₁⟩
  else if h₂ : v.val < 4 * n then y ⟨v.val - 2 * n, by omega⟩
  else z ⟨v.val - 4 * n, by omega⟩

@[simp] private theorem packXYZ_xVar (x y z : BitString (2 * n)) (i : Fin (2 * n)) :
    packXYZ x y z (xVar i) = x i := by
  simp [packXYZ, xVar, i.isLt]

@[simp] private theorem packXYZ_yVar (x y z : BitString (2 * n)) (i : Fin (2 * n)) :
    packXYZ x y z (yVar i) = y i := by
  grind [packXYZ, yVar]

@[simp] private theorem packXYZ_zVar (x y z : BitString (2 * n)) (i : Fin (2 * n)) :
    packXYZ x y z (zVar i) = z i := by
  grind [packXYZ, zVar]

@[simp] private theorem unpackX_packXYZ (x y z : BitString (2 * n)) :
    unpackX (packXYZ x y z) = x :=
  funext (packXYZ_xVar x y z)

@[simp] private theorem unpackY_packXYZ (x y z : BitString (2 * n)) :
    unpackY (packXYZ x y z) = y :=
  funext (packXYZ_yVar x y z)

@[simp] private theorem unpackZ_packXYZ (x y z : BitString (2 * n)) :
    unpackZ (packXYZ x y z) = z :=
  funext (packXYZ_zVar x y z)

@[simp] private theorem packXYZ_unpack (w : BitString (6 * n)) :
    packXYZ (unpackX w) (unpackY w) (unpackZ w) = w :=
  funext fun v => by
    rcases eq_xVar_or_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [unpackX, unpackY, unpackZ]

private theorem update_packXYZ_xVar (x y z : BitString (2 * n)) (i : Fin (2 * n)) (b : Bool) :
    Function.update (packXYZ x y z) (xVar i) b = packXYZ (Function.update x i b) y z :=
  funext fun v => by
    rcases eq_xVar_or_yVar_or_zVar v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      grind [packXYZ, xVar, yVar, zVar, Function.update_apply]

private theorem update_packXYZ_yVar (x y z : BitString (2 * n)) (i : Fin (2 * n)) (b : Bool) :
    Function.update (packXYZ x y z) (yVar i) b = packXYZ x (Function.update y i b) z :=
  funext fun v => by
    rcases eq_xVar_or_yVar_or_zVar v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      grind [packXYZ, xVar, yVar, zVar, Function.update_apply]

private theorem update_packXYZ_zVar (x y z : BitString (2 * n)) (i : Fin (2 * n)) (b : Bool) :
    Function.update (packXYZ x y z) (zVar i) b = packXYZ x y (Function.update z i b) :=
  funext fun v => by
    rcases eq_xVar_or_yVar_or_zVar v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      grind [packXYZ, xVar, yVar, zVar, Function.update_apply]

/-! ### Special $2n$-bit vectors and Ilango's partial function $\gamma_G$ -/

/-- All-zeros vector $0^{2n}$. -/
@[expose] def zeros2n : BitString (2 * n) := fun _ => false

/-- All-ones vector $1^{2n}$. -/
@[expose] def ones2n : BitString (2 * n) := fun _ => true

/-- Left-half indicator $1^n 0^n$. -/
@[expose] def leftHalfOnes : BitString (2 * n) := fun i => decide (i.val < n)

/-- Right-half indicator $0^n 1^n$. -/
@[expose] def rightHalfOnes : BitString (2 * n) := fun i => decide (n ≤ i.val)

/-- Pair-of-units vector $e_j e_{j'} \in \{0, 1\}^{2n}$ with ones at $j$ and $n + j'$. -/
@[expose] def unitPair (j j' : Fin n) : BitString (2 * n) :=
  fun i => decide (i.val = j.val ∨ i.val = n + j'.val)

/-- Complemented pair-of-units vector $\overline{e_k}\,\overline{e_{k'}} \in \{0, 1\}^{2n}$ with
zeros at $k$ and $n + k'$ and ones elsewhere. -/
@[expose] def antiUnitPair (k k' : Fin n) : BitString (2 * n) :=
  fun i => !decide (i.val = k.val ∨ i.val = n + k'.val)

@[simp] private theorem zeros2n_apply (i : Fin (2 * n)) : zeros2n i = false := rfl
@[simp] private theorem ones2n_apply (i : Fin (2 * n)) : ones2n i = true := rfl
@[simp] private theorem leftHalfOnes_apply (i : Fin (2 * n)) :
    leftHalfOnes i = decide (i.val < n) :=
  rfl
@[simp] private theorem rightHalfOnes_apply (i : Fin (2 * n)) :
    rightHalfOnes i = decide (n ≤ i.val) := rfl

/-- **Ilango's partial Boolean function $\gamma_G$** [Ilango2020FOCS, Section III.B, p. 428; ECCC
TR20-183, Section 3, p. 21] on $6n$ variables for a `BipartitePermutationGraph` $G = (n, E)$. -/
@[expose] def ilangoGamma (G : BipartitePermutationGraph) (w : BitString (6 * G.n)) : Option Bool :=
  let n := G.n
  let x := unpackX w
  let y := unpackY w
  let z := unpackZ w
  if x = zeros2n then
    some (decide (∃ i : Fin (2 * n), y i = true ∧ z i = true))
  else if x = ones2n then
    some (decide (∃ i : Fin (2 * n), z i = true))
  else if z = ones2n then
    some (decide (∃ i : Fin (2 * n), x i = true ∨ y i = true))
  else if z = zeros2n then
    some false
  else if z = leftHalfOnes ∧ y = zeros2n then
    some (decide (∃ i : Fin (2 * n), i.val < n ∧ x i = true))
  else if z = rightHalfOnes ∧ y = zeros2n then
    some (decide (∃ i : Fin (2 * n), n ≤ i.val ∧ x i = true))
  else if decide (∃ j j' k k' : Fin n,
      ((j.val, k.val), (j'.val, k'.val)) ∈ G.edges ∧
      x = antiUnitPair k k' ∧ y = zeros2n ∧ z = unitPair j j') then
    some true
  else
    none

/-- **Ilango's `PartialMCSP` instance** [Ilango2020FOCS, Section III.B, p. 428; ECCC TR20-183,
Section 3, Theorem 11, pp. 20–21]: partial truth table $\gamma_G$ on $6n$ variables with size
threshold $s = 6n - 1$. -/
@[expose] def ilangoInstance (G : BipartitePermutationGraph) : Instance where
  arity := 6 * G.n
  table i := ilangoGamma G ((BitString.equivFin (6 * G.n)).symm i)
  threshold := 6 * G.n - 1

@[simp] theorem ilangoInstance_arity (G : BipartitePermutationGraph) :
    (ilangoInstance G).arity = 6 * G.n := rfl

@[simp] theorem ilangoInstance_threshold (G : BipartitePermutationGraph) :
    (ilangoInstance G).threshold = 6 * G.n - 1 := rfl

@[simp] theorem ilangoInstance_partialFunction (G : BipartitePermutationGraph) :
    (ilangoInstance G).partialFunction = ilangoGamma G := by
  funext w
  exact congrArg (ilangoGamma G) (Equiv.symm_apply_apply _ w)

/-! ### Evaluation of `ilangoGamma` on each of the seven clauses -/

private theorem ones2n_ne_zeros2n (hn : 0 < n) : ones2n (n := n) ≠ zeros2n :=
  fun h => Bool.false_ne_true (congrFun h ⟨0, by omega⟩).symm

/-- Clause (1): when $x = 0^{2n}$, $\gamma_G(0^{2n}, y, z) = \bigvee_i (y_i \wedge z_i)$. -/
@[simp] private theorem ilangoGamma_zeros2n_x (G : BipartitePermutationGraph)
    (y z : BitString (2 * G.n)) :
    ilangoGamma G (packXYZ zeros2n y z) =
      some (decide (∃ i : Fin (2 * G.n), y i = true ∧ z i = true)) := by
  simp [ilangoGamma]

/-- Clause (2): when $x = 1^{2n}$, $\gamma_G(1^{2n}, y, z) = \bigvee_i z_i$. -/
private theorem ilangoGamma_ones2n_x {G : BipartitePermutationGraph} (hn : 0 < G.n)
    (y z : BitString (2 * G.n)) :
    ilangoGamma G (packXYZ ones2n y z) =
      some (decide (∃ i : Fin (2 * G.n), z i = true)) := by
  simp [ilangoGamma, ones2n_ne_zeros2n hn]

/-- Clause (3): when $z = 1^{2n}$, $\gamma_G(x, y, 1^{2n}) = \bigvee_i (x_i \vee y_i)$. -/
@[simp] private theorem ilangoGamma_ones2n_z (G : BipartitePermutationGraph)
    (x y : BitString (2 * G.n)) :
    ilangoGamma G (packXYZ x y ones2n) =
      some (decide (∃ i : Fin (2 * G.n), x i = true ∨ y i = true)) := by
  simp only [ilangoGamma, unpackX_packXYZ, unpackY_packXYZ, unpackZ_packXYZ, ite_true]
  split_ifs with hx0 hx1
  · simp [hx0]
  · subst hx1
    rw [Option.some.injEq, decide_eq_decide]
    simp
  · rfl

/-- Clause (4): when $z = 0^{2n}$, $\gamma_G(x, y, 0^{2n}) = 0$. -/
private theorem ilangoGamma_zeros2n_z {G : BipartitePermutationGraph} (hn : 0 < G.n)
    (x y : BitString (2 * G.n)) :
    ilangoGamma G (packXYZ x y zeros2n) = some false := by
  simp only [ilangoGamma, unpackX_packXYZ, unpackY_packXYZ, unpackZ_packXYZ,
    (ones2n_ne_zeros2n hn).symm, ite_false, ite_true]
  split_ifs <;> simp

/-- Clause (5): when $z = 1^n 0^n$ and $y = 0^{2n}$, $\gamma_G(x, 0^{2n}, 1^n 0^n) =
\bigvee_{i < n} x_i$. -/
private theorem ilangoGamma_leftHalfOnes {G : BipartitePermutationGraph} (hn : 0 < G.n)
    (x : BitString (2 * G.n)) :
    ilangoGamma G (packXYZ x zeros2n leftHalfOnes) =
      some (decide (∃ i : Fin (2 * G.n), i.val < G.n ∧ x i = true)) := by
  have h1 : leftHalfOnes (n := G.n) ≠ ones2n := fun h => by
    simpa [leftHalfOnes] using congrFun h ⟨G.n, by omega⟩
  have h0 : leftHalfOnes (n := G.n) ≠ zeros2n := fun h => by
    simpa [leftHalfOnes, hn] using congrFun h ⟨0, by omega⟩
  simp only [ilangoGamma, unpackX_packXYZ, unpackY_packXYZ, unpackZ_packXYZ, h1, h0, and_true,
    ite_false, ite_true]
  split_ifs <;> simp_all

/-- `unitPair` determines both of its indices. -/
private theorem unitPair_inj {j j' a b : Fin n} (h : unitPair j j' = unitPair a b) :
    j = a ∧ j' = b := by
  have h₁ := congrFun h ⟨j.val, by omega⟩
  have h₂ := congrFun h ⟨n + j'.val, by omega⟩
  grind [unitPair, Fin.ext_iff]

/-- Clause (7): for $2 \le G.n$, at the word of a potential edge $((j, k), (j', k'))$ the value
$\gamma_G(\overline{e_k}\,\overline{e_{k'}}, 0^{2n}, e_j\,e_{j'})$ is $1$ if $G$ has the edge and
undefined if it does not. -/
theorem ilangoGamma_packXYZ_antiUnitPair {G : BipartitePermutationGraph} (hn : 2 ≤ G.n)
    (j j' k k' : Fin G.n) :
    ilangoGamma G (packXYZ (antiUnitPair k k') zeros2n (unitPair j j')) =
      if ((j.val, k.val), (j'.val, k'.val)) ∈ G.edges then some true else none := by
  have hne {f g : BitString (2 * G.n)} (i : Fin (2 * G.n)) (h : f i ≠ g i) : f ≠ g :=
    fun heq => h (congrFun heq i)
  have hx0 : antiUnitPair k k' ≠ zeros2n :=
    hne ⟨1 - k.val, by omega⟩ (by grind [antiUnitPair, zeros2n])
  have hx1 : antiUnitPair k k' ≠ ones2n := hne ⟨k.val, by omega⟩ (by simp [antiUnitPair])
  have hz1 : unitPair j j' ≠ ones2n := hne ⟨1 - j.val, by omega⟩ (by grind [unitPair, ones2n])
  have hz0 : unitPair j j' ≠ zeros2n := hne ⟨j.val, by omega⟩ (by simp [unitPair])
  have hzl : unitPair j j' ≠ leftHalfOnes := hne ⟨G.n + j'.val, by omega⟩ (by simp [unitPair])
  have hzr : unitPair j j' ≠ rightHalfOnes :=
    hne ⟨j.val, by omega⟩ (by simp [unitPair, Nat.not_le.mpr j.isLt])
  simp only [ilangoGamma, unpackX_packXYZ, unpackY_packXYZ, unpackZ_packXYZ, hx0, hx1, hz1, hz0,
    hzl, hzr, and_true, true_and, ite_false, decide_eq_true_eq]
  refine if_congr ⟨fun ⟨a, b, c, d, hm, hx, hz⟩ => ?_, fun hm => ⟨j, j', k, k', hm, rfl, rfl⟩⟩
    rfl rfl
  obtain ⟨rfl, rfl⟩ := unitPair_inj (funext fun i => Bool.not_inj (congrFun hx i))
  obtain ⟨rfl, rfl⟩ := unitPair_inj hz
  exact hm

/-- Away from the words $(\overline{e_k}\,\overline{e_{k'}}, 0^{2n}, e_j\,e_{j'})$ of the
potential edges, $\gamma_{(n, E)}$ does not depend on the edge list $E$. -/
theorem ilangoGamma_congr_of_forall_packXYZ_ne (E E' : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (w : BitString (6 * n))
    (hw : ∀ j j' k k' : Fin n, packXYZ (antiUnitPair k k') zeros2n (unitPair j j') ≠ w) :
    ilangoGamma ⟨n, E⟩ w = ilangoGamma ⟨n, E'⟩ w := by
  have h (F : List ((ℕ × ℕ) × (ℕ × ℕ))) : ¬∃ j j' k k' : Fin n,
      ((j.val, k.val), (j'.val, k'.val)) ∈ F ∧ unpackX w = antiUnitPair k k' ∧
        unpackY w = zeros2n ∧ unpackZ w = unitPair j j' :=
    fun ⟨j, j', k, k', _, hx, hy, hz⟩ => hw j j' k k' (by rw [← hx, ← hy, ← hz, packXYZ_unpack])
  simp only [ilangoGamma, h, decide_false]

/-! ### Positive essentiality of all $6n$ variables (`Claim 13`) -/

private theorem eval_update_packXYZ_ones2n {g : BitString (6 * n) → Bool}
    (hg : ∀ x y : BitString (2 * n),
      g (packXYZ x y ones2n) = decide (∃ i, x i = true ∨ y i = true))
    {v : Fin (6 * n)} (hv : v ∉ zSet n) :
    g (Function.update (packXYZ zeros2n zeros2n ones2n) v false) = false ∧
      g (Function.update (packXYZ zeros2n zeros2n ones2n) v true) = true := by
  rcases eq_xVar_or_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [update_packXYZ_xVar, hg, Function.update_apply]
  · simp [update_packXYZ_yVar, hg, Function.update_apply]
  · exact absurd (zVar_mem_zSet i) hv

/-- **Claim 13** [ECCC TR20-183, Section 3, p. 24]: when $1 \le G.n$, every variable $v \in
\mathrm{Fin}\,(6n)$ is positively essential for any total function $f$ agreeing with
`ilangoInstance G`. -/
private theorem ilangoInstance_posEssential {G : BipartitePermutationGraph} (hn : 0 < G.n)
    {f : BitString (6 * G.n) → Bool} (hf : (ilangoInstance G).AgreesWith f)
    (v : Fin (6 * G.n)) :
    ∃ y₀ y₁ : BitString (6 * G.n), (∀ k, k ≠ v → y₀ k = y₁ k) ∧
      y₀ v = false ∧ y₁ v = true ∧ f y₀ = false ∧ f y₁ = true := by
  suffices ∃ w : BitString (6 * G.n),
      f (Function.update w v false) = false ∧ f (Function.update w v true) = true by
    obtain ⟨w, h0, h1⟩ := this
    exact ⟨_, _, fun k hk => by update_simp, by simp, by simp, h0, h1⟩
  by_cases hv : v ∈ zSet G.n
  · obtain ⟨i, rfl⟩ := mem_zSet.mp hv
    exact ⟨packXYZ ones2n zeros2n zeros2n,
      hf _ false (by
        rw [ilangoInstance_partialFunction, update_packXYZ_zVar,
          show Function.update zeros2n i false = zeros2n from Function.update_eq_self i zeros2n,
          ilangoGamma_zeros2n_z hn]),
      hf _ true (by simp [update_packXYZ_zVar, ilangoGamma_ones2n_x hn, Function.update_apply])⟩
  · exact ⟨packXYZ zeros2n zeros2n ones2n, eval_update_packXYZ_ones2n (fun x y =>
      hf _ _ (by simp)) hv⟩

/-! ### Ilango's Lemma 12: Structural characterization of read-once formulas for Clauses 1–3 -/

/-- **Claim 14** [ECCC TR20-183, Section 3, p. 25]: any read-once positive formula `F` on $6n$
variables with `F.leafSize = 6 * n` agreeing with Clause (3) has `F.numAnd ≤ 2 * n`. -/
private theorem numAnd_le_two_mul_of_clause3 {F : PosFormula (6 * n)} (hro : F.IsReadOnce)
    (hleaf : F.leafSize = 6 * n)
    (hC3 : ∀ x y : BitString (2 * n),
      F.eval (packXYZ x y ones2n) = decide (∃ i, x i = true ∨ y i = true)) :
    F.numAnd ≤ 2 * n := by
  have hsupp : F.leafSupport = Finset.univ := Finset.eq_univ_of_card _
    (by simpa using (F.isReadOnce_iff_card_leafSupport_eq_leafSize.mp hro).trans hleaf)
  have hsub : (zSet n)ᶜ ⊆ PosFormula.flipSensitive (packXYZ zeros2n zeros2n ones2n) F :=
    fun v hv => by
      simpa [PosFormula.flipSensitive, hsupp, hC3] using
        (eval_update_packXYZ_ones2n hC3 (Finset.mem_compl.mp hv)).2
  have hor : 4 * n ≤ F.numOr + 1 := by
    have hcard :=
      (Finset.card_le_card hsub).trans (PosFormula.card_flipSensitive_le_numOr_add_one _ hro)
    have hcompl : (zSet n)ᶜ.card = 4 * n := by
      have h := Finset.card_add_card_compl (zSet n)
      rw [card_zSet, Fintype.card_fin] at h
      exact Nat.add_left_cancel (h.trans (by ring))
    exact hcompl ▸ hcard
  have := F.numAnd_add_numOr_add_one
  omega

/-- For any `i : Fin (2 * n)` and any coordinate `u`, Clauses (1) and (3) provide an input
`w` with `w (zVar i) = true` on which flipping `u` from `false` to `true` flips `F.eval` from
`false` to `true`. -/
private theorem exists_flip_with_zVar_true {F : PosFormula (6 * n)}
    (hC1 : ∀ y z : BitString (2 * n),
      F.eval (packXYZ zeros2n y z) = decide (∃ j, y j = true ∧ z j = true))
    (hC3 : ∀ x y : BitString (2 * n),
      F.eval (packXYZ x y ones2n) = decide (∃ j, x j = true ∨ y j = true))
    (i : Fin (2 * n)) (u : Fin (6 * n)) :
    ∃ w : BitString (6 * n),
      w (zVar i) = true ∧
      F.eval (Function.update w u false) = false ∧
      F.eval (Function.update w u true) = true := by
  by_cases huz : u ∈ zSet n
  · obtain ⟨j, rfl⟩ := mem_zSet.mp huz
    exact ⟨packXYZ zeros2n (Function.update zeros2n j true) (Function.update zeros2n i true),
      by simp, by simp [update_packXYZ_zVar, hC1, Function.update_apply],
      by simp [update_packXYZ_zVar, hC1, Function.update_apply]⟩
  · exact ⟨packXYZ zeros2n zeros2n ones2n, by simp, eval_update_packXYZ_ones2n hC3 huz⟩

/-- **Claim 15** [ECCC TR20-183, Section 3, p. 25]: no `zVar i` leaf is either child of an
`or` subformula of `F`. -/
private theorem not_isSubformula_or_zVar {F L R : PosFormula (6 * n)} (hro : F.IsReadOnce)
    (hC1 : ∀ y z : BitString (2 * n),
      F.eval (packXYZ zeros2n y z) = decide (∃ j, y j = true ∧ z j = true))
    (hC3 : ∀ x y : BitString (2 * n),
      F.eval (packXYZ x y ones2n) = decide (∃ j, x j = true ∨ y j = true))
    (hsub : PosFormula.IsSubformula (.or L R) F) (i : Fin (2 * n)) :
    L ≠ .var (zVar i) ∧ R ≠ .var (zVar i) := by
  have go {A : PosFormula (6 * n)} (hsubA : A.leafSupport ⊆ (PosFormula.or L R).leafSupport)
      (hdisj : Disjoint ({zVar i} : Finset (Fin (6 * n))) A.leafSupport)
      (h1 : ∀ w : BitString (6 * n), w (zVar i) = true → (PosFormula.or L R).eval w = true) :
      False := by
    obtain ⟨u, huA⟩ := A.leafSupport_nonempty
    have hu_ne : u ≠ zVar i := fun h =>
      Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self _) (h ▸ huA)
    obtain ⟨w, hwz, hf0, hf1⟩ := exists_flip_with_zVar_true hC1 hC3 i u
    have heq : F.eval (Function.update w u false) = F.eval (Function.update w u true) :=
      PosFormula.eval_eq_of_isSubformula_of_eval_eq hsub hro
        (fun v hv => by
          have : v ≠ u := fun h => hv (h ▸ hsubA huA)
          update_simp)
        (by rw [h1 _ (by update_simp using hwz), h1 _ (by update_simp using hwz)])
    exact Bool.false_ne_true (hf0.symm.trans (heq.trans hf1))
  refine ⟨fun hL => ?_, fun hR => ?_⟩
  · subst hL
    exact go Finset.subset_union_right (hsub.isReadOnce hro).2.2 fun _ hw => by simp [hw]
  · subst hR
    exact go Finset.subset_union_left (hsub.isReadOnce hro).2.2.symm fun _ hw => by simp [hw]

/-- **Claim 16** [ECCC TR20-183, Section 3, p. 25]: if `.and L R` is a subformula of `F` with one
child `.var (zVar i)`, then the other child reads no `z`-variable. -/
private theorem not_mem_leafSupport_zVar_of_and {F L R : PosFormula (6 * n)} (hro : F.IsReadOnce)
    (hC1 : ∀ y z : BitString (2 * n),
      F.eval (packXYZ zeros2n y z) = decide (∃ j, y j = true ∧ z j = true))
    (hsub : PosFormula.IsSubformula (.and L R) F) {i j : Fin (2 * n)} :
    (L = .var (zVar i) → zVar j ∉ R.leafSupport) ∧
      (R = .var (zVar i) → zVar j ∉ L.leafSupport) := by
  have go {A : PosFormula (6 * n)} (hsubA : A.leafSupport ⊆ (PosFormula.and L R).leafSupport)
      (hdisj : Disjoint ({zVar i} : Finset (Fin (6 * n))) A.leafSupport)
      (h0 : ∀ w : BitString (6 * n), w (zVar i) = false → (PosFormula.and L R).eval w = false) :
      zVar j ∉ A.leafSupport := fun hjA => by
    have hji' : zVar i ≠ zVar j := zVar_inj.not.mpr fun h =>
      Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self _) (h ▸ hjA)
    let y₀ := Function.update (zeros2n (n := n)) j true
    let w₀ := packXYZ zeros2n y₀ zeros2n
    have hw₀i : w₀ (zVar i) = false := by simp [w₀]
    have heq : F.eval w₀ = F.eval (Function.update w₀ (zVar j) true) :=
      PosFormula.eval_eq_of_isSubformula_of_eval_eq hsub hro
        (fun v hv => by
          have : v ≠ zVar j := fun h => hv (h ▸ hsubA hjA)
          update_simp)
        (by rw [h0 _ hw₀i, h0 _ (by update_simp using hw₀i)])
    have hf₀ : F.eval w₀ = false := by simpa [w₀] using hC1 y₀ zeros2n
    have hf₁ : F.eval (Function.update w₀ (zVar j) true) = true := by
      simp [w₀, update_packXYZ_zVar, hC1, y₀, Function.update_apply]
    exact Bool.false_ne_true (hf₀.symm.trans (heq.trans hf₁))
  refine ⟨fun hL => ?_, fun hR => ?_⟩
  · subst hL
    exact go Finset.subset_union_right (hsub.isReadOnce hro).2.2 fun _ hw => by simp [hw]
  · subst hR
    exact go Finset.subset_union_left (hsub.isReadOnce hro).2.2.symm fun _ hw => by simp [hw]

/-- Number of `z`-variables in `S.leafSupport`. -/
private def zCount (S : PosFormula (6 * n)) : ℕ :=
  (S.leafSupport ∩ zSet n).card

/-- Predicate stating that `S` is not a bare `z`-variable leaf `.var (zVar i)`. -/
private def NotZLeaf (S : PosFormula (6 * n)) : Prop :=
  ∀ i : Fin (2 * n), S ≠ .var (zVar i)

@[simp] private theorem zCount_var_zVar (i : Fin (2 * n)) :
    zCount (.var (zVar i) : PosFormula (6 * n)) = 1 := by
  simp [zCount]

private theorem zCount_union_of_disjoint {L R : PosFormula (6 * n)}
    (hdisj : Disjoint L.leafSupport R.leafSupport) :
    ((L.leafSupport ∪ R.leafSupport) ∩ zSet n).card = zCount L + zCount R := by
  rw [Finset.union_inter_distrib_right,
    Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
  rfl

/-- Variables appearing above all `and` gates in `S` (the set $I$ in Claim 17 of
[ECCC TR20-183, p. 25]). -/
private def topOrVars : PosFormula (6 * n) → Finset (Fin (6 * n))
  | .var v => {v}
  | .or L R => topOrVars L ∪ topOrVars R
  | .and _ _ => ∅

/-- Variables paired with `zVar i` inside an `and` gate of `S` (the set $I_i$ in
[ECCC TR20-183, p. 26]). -/
private def zPartnerVars (i : Fin (2 * n)) : PosFormula (6 * n) → Finset (Fin (6 * n))
  | .var _ => ∅
  | .or L R => zPartnerVars i L ∪ zPartnerVars i R
  | .and L R =>
    if L = .var (zVar i) then R.leafSupport
    else if R = .var (zVar i) then L.leafSupport
    else ∅

private theorem zPartnerVars_subset_leafSupport (i : Fin (2 * n)) (S : PosFormula (6 * n)) :
    zPartnerVars i S ⊆ S.leafSupport := by
  induction S with
  | var _ => exact Finset.empty_subset _
  | or _ _ ihL ihR => exact Finset.union_subset_union ihL ihR
  | and L R =>
    dsimp [zPartnerVars]
    split_ifs <;> simp

/-- Structural decomposition of a subformula `S` of `F` into top-level `or`-variables
`topOrVars S` and `z`-partner variable sets `zPartnerVars i S`
[ECCC TR20-183, Section 3, pp. 25–26]. -/
private structure ZDecomp (S : PosFormula (6 * n)) : Prop where
  disjoint_top : Disjoint (topOrVars S) (zSet n)
  disjoint_partner : ∀ i, Disjoint (zPartnerVars i S) (zSet n)
  disjoint_ij : ∀ i j, i ≠ j → Disjoint (zPartnerVars i S) (zPartnerVars j S)
  eval_eq : ∀ w : BitString (6 * n),
    S.eval w =
      decide ((∃ v ∈ topOrVars S, w v = true) ∨
        (∃ i : Fin (2 * n), w (zVar i) = true ∧ ∃ v ∈ zPartnerVars i S, w v = true))

private theorem ZDecomp.of_or {L R : PosFormula (6 * n)}
    (hroS : (PosFormula.or L R).IsReadOnce) (hL : ZDecomp L) (hR : ZDecomp R) :
    ZDecomp (.or L R) where
  disjoint_top := Finset.disjoint_union_left.mpr ⟨hL.disjoint_top, hR.disjoint_top⟩
  disjoint_partner i :=
    Finset.disjoint_union_left.mpr ⟨hL.disjoint_partner i, hR.disjoint_partner i⟩
  disjoint_ij i j hij := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hL.disjoint_ij i j hij, hroS.2.2.mono
      (zPartnerVars_subset_leafSupport i L) (zPartnerVars_subset_leafSupport j R)⟩,
     Finset.disjoint_union_right.mpr ⟨hroS.2.2.symm.mono
      (zPartnerVars_subset_leafSupport i R) (zPartnerVars_subset_leafSupport j L),
      hR.disjoint_ij i j hij⟩⟩
  eval_eq w := by
    rw [PosFormula.eval_or, hL.eval_eq w, hR.eval_eq w, ← Bool.decide_or, decide_eq_decide]
    simp only [topOrVars, zPartnerVars, Finset.mem_union, or_and_right, and_or_left, exists_or]
    exact or_or_or_comm

private theorem zDecomp_of_and_zVar {S A : PosFormula (6 * n)} {i₀ : Fin (2 * n)}
    (hA : ∀ j, zVar j ∉ A.leafSupport) (htop : topOrVars S = ∅)
    (hpart : ∀ i, Disjoint A.leafSupport (zSet n) →
      zPartnerVars i S = if i = i₀ then A.leafSupport else ∅)
    (heval : ∀ w : BitString (6 * n), S.eval w = (w (zVar i₀) && A.eval w))
    (hzc : zCount S = 1 + zCount A) (hna : S.numAnd = A.numAnd + 1) :
    zCount S ≤ S.numAnd ∧ (zCount S = S.numAnd → ZDecomp S) := by
  have hdisj : Disjoint A.leafSupport (zSet n) := Finset.disjoint_left.mpr fun _ hvA hvz =>
    let ⟨j, hj⟩ := mem_zSet.mp hvz
    hA j (hj ▸ hvA)
  have hz0 : zCount A = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
  refine ⟨by omega, fun _ =>
    ⟨htop ▸ Finset.disjoint_empty_left _,
      fun i => by
        rw [hpart i hdisj]
        split_ifs <;> simp [hdisj],
      fun i j hij => by
        rw [hpart i hdisj, hpart j hdisj]
        split_ifs <;> simp_all,
      fun w => by
        rw [heval w, PosFormula.eval_eq_decide_exists_of_numAnd_eq_zero (by omega) w,
          ← Bool.decide_coe (w (zVar i₀)), ← Bool.decide_and, decide_eq_decide]
        simp only [htop, Finset.notMem_empty, false_and, exists_false, false_or, hpart _ hdisj]
        grind⟩⟩

private theorem zPartnerVars_and_var {A : PosFormula (6 * n)} {i₀ i : Fin (2 * n)}
    (hdisj : Disjoint A.leafSupport (zSet n)) :
    zPartnerVars i (.and (.var (zVar i₀)) A) = (if i = i₀ then A.leafSupport else ∅) ∧
      zPartnerVars i (.and A (.var (zVar i₀))) = (if i = i₀ then A.leafSupport else ∅) := by
  have hne : A ≠ .var (zVar i) := fun h =>
    Finset.disjoint_left.mp hdisj (h ▸ Finset.mem_singleton_self _) (zVar_mem_zSet i)
  exact ⟨by simp [zPartnerVars, hne, eq_comm], by simp [zPartnerVars, hne, eq_comm]⟩

/-- Every subformula `S` of `F` with `NotZLeaf S` satisfies `zCount S ≤ S.numAnd`, and when
`zCount S = S.numAnd` admits a structural decomposition `ZDecomp S`
[ECCC TR20-183, Section 3, pp. 25–26]. -/
private theorem zCount_le_numAnd_and_zDecomp {F S : PosFormula (6 * n)} (hro : F.IsReadOnce)
    (hC1 : ∀ y z : BitString (2 * n),
      F.eval (packXYZ zeros2n y z) = decide (∃ j, y j = true ∧ z j = true))
    (hC3 : ∀ x y : BitString (2 * n),
      F.eval (packXYZ x y ones2n) = decide (∃ j, x j = true ∨ y j = true))
    (hsub : PosFormula.IsSubformula S F) (hnotZ : NotZLeaf S) :
    zCount S ≤ S.numAnd ∧ (zCount S = S.numAnd → ZDecomp S) := by
  induction S with
  | var v =>
    have hv : v ∉ zSet n := fun h => let ⟨i, hi⟩ := mem_zSet.mp h; hnotZ i (by rw [hi])
    exact ⟨by simp [zCount, Finset.singleton_inter_of_notMem hv], fun _ =>
      ⟨by simpa [topOrVars], fun _ => Finset.disjoint_empty_left _,
        fun _ _ _ => Finset.disjoint_empty_left _, fun _ => by simp [topOrVars, zPartnerVars]⟩⟩
  | or L R ihL ihR =>
    have hroS := hsub.isReadOnce hro
    have ⟨_, hLd⟩ := ihL hsub.of_or_left fun i => (not_isSubformula_or_zVar hro hC1 hC3 hsub i).1
    have ⟨_, hRd⟩ := ihR hsub.of_or_right fun i => (not_isSubformula_or_zVar hro hC1 hC3 hsub i).2
    rw [show zCount (.or L R) = zCount L + zCount R from zCount_union_of_disjoint hroS.2.2,
      PosFormula.numAnd_or]
    exact ⟨by omega, fun _ => ZDecomp.of_or hroS (hLd (by omega)) (hRd (by omega))⟩
  | and L R ihL ihR =>
    have hzc : zCount (.and L R) = zCount L + zCount R :=
      zCount_union_of_disjoint (hsub.isReadOnce hro).2.2
    by_cases hL : ∃ i, L = .var (zVar i)
    · obtain ⟨i₀, rfl⟩ := hL
      exact zDecomp_of_and_zVar (fun _ => (not_mem_leafSupport_zVar_of_and hro hC1 hsub).1 rfl) rfl
        (fun _ h => (zPartnerVars_and_var h).1) (fun _ => rfl) (by simp [hzc]) (by simp)
    · by_cases hR : ∃ i, R = .var (zVar i)
      · obtain ⟨i₀, rfl⟩ := hR
        exact zDecomp_of_and_zVar (fun _ => (not_mem_leafSupport_zVar_of_and hro hC1 hsub).2 rfl)
          rfl (fun _ h => (zPartnerVars_and_var h).2) (fun _ => Bool.and_comm _ _)
          (by simp [hzc, add_comm]) (by simp)
      · have := (ihL hsub.of_and_left fun i hi => hL ⟨i, hi⟩).1
        have := (ihR hsub.of_and_right fun i hi => hR ⟨i, hi⟩).1
        rw [hzc, PosFormula.numAnd_and]
        exact ⟨by omega, fun _ => by omega⟩

/-- **Claim 17** [ECCC TR20-183, Section 3, p. 25]: under `ZDecomp F` and
`F.eval (packXYZ ones2n ones2n zeros2n) = false`, `topOrVars F = ∅`, so `F.eval (packXYZ x y z)`
is determined by the partner sets `zPartnerVars i F`. -/
private theorem ZDecomp.eval_packXYZ_of_clause4 {F : PosFormula (6 * n)} (hd : ZDecomp F)
    (h0 : F.eval (packXYZ ones2n ones2n zeros2n) = false) :
    (∀ x y z : BitString (2 * n),
      F.eval (packXYZ x y z) =
        decide (∃ i : Fin (2 * n), z i = true ∧
          ∃ v ∈ zPartnerVars i F, packXYZ x y z v = true)) ∧
    (∀ x y : BitString (2 * n), ∀ i : Fin (2 * n),
      F.eval (packXYZ x y (Function.update zeros2n i true)) =
        decide (∃ v ∈ zPartnerVars i F,
          packXYZ x y (Function.update zeros2n i true) v = true)) := by
  have htop : topOrVars F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
    have hwv : packXYZ ones2n ones2n zeros2n v = true := by
      rcases eq_xVar_or_yVar_or_zVar v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp
      · simp
      · exact absurd (zVar_mem_zSet i) (Finset.disjoint_left.mp hd.disjoint_top hv)
    exact Bool.false_ne_true
      (h0.symm.trans ((hd.eval_eq _).trans (decide_eq_true (.inl ⟨v, hv, hwv⟩))))
  have heval' (x y z : BitString (2 * n)) : F.eval (packXYZ x y z) =
      decide (∃ i : Fin (2 * n), z i = true ∧ ∃ v ∈ zPartnerVars i F, packXYZ x y z v = true) := by
    simpa [htop] using hd.eval_eq (packXYZ x y z)
  exact ⟨heval', fun x y i => by simp [heval', Function.update_apply]⟩

private theorem exists_perm_and_mem_iff_of_disjoint
    {P : Fin (2 * n) → Finset (Fin (6 * n))}
    (hd_ij : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {var : Fin (2 * n) → Fin (6 * n)}
    (hex : ∀ i, ∃ k, var k ∈ P i) :
    ∃ π : Equiv.Perm (Fin (2 * n)), ∀ i k, var k ∈ P i ↔ k = π i := by
  choose f hf_mem using hex
  have hf_inj : Function.Injective f := fun i j hij => by_contra fun hne =>
    Finset.disjoint_left.mp (hd_ij i j hne) (hf_mem i) (hij ▸ hf_mem j)
  let π : Equiv.Perm (Fin (2 * n)) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hπ_mem (i : Fin (2 * n)) : var (π i) ∈ P i := hf_mem i
  refine ⟨π, fun i k => ⟨fun hk => by_contra fun hne => ?_, fun h => h ▸ hπ_mem i⟩⟩
  exact Finset.disjoint_left.mp (hd_ij i (π.symm k) fun h => hne (by simp [h])) hk
    (by simpa using hπ_mem (π.symm k))

/-- Clauses (1) and (2) identify the `x`- and `y`-variables in each `zPartnerVars i F`:
`zPartnerVars i F = {xVar (π i), yVar i}` for some permutation `π`
[ECCC TR20-183, Section 3, p. 26]. -/
private theorem ZDecomp.exists_perm_zPartnerVars {F : PosFormula (6 * n)} (hd : ZDecomp F)
    (heval_unit : ∀ x y : BitString (2 * n), ∀ i : Fin (2 * n),
      F.eval (packXYZ x y (Function.update zeros2n i true)) =
        decide (∃ v ∈ zPartnerVars i F,
          packXYZ x y (Function.update zeros2n i true) v = true))
    (hC1 : ∀ y z : BitString (2 * n),
      F.eval (packXYZ zeros2n y z) = decide (∃ i, y i = true ∧ z i = true))
    (hC2 : ∀ y z : BitString (2 * n),
      F.eval (packXYZ ones2n y z) = decide (∃ i, z i = true)) :
    ∃ π : Equiv.Perm (Fin (2 * n)), ∀ i, zPartnerVars i F = {xVar (π i), yVar i} := by
  have hy_mem (i : Fin (2 * n)) : yVar i ∈ zPartnerVars i F := by
    obtain ⟨v, hv, hwv⟩ := of_decide_eq_true
      ((heval_unit zeros2n (Function.update zeros2n i true) i).symm.trans
        (by simp [hC1, Function.update_apply]))
    rcases eq_xVar_or_yVar_or_zVar v with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp at hwv
    · exact (by simpa [Function.update_apply] using hwv : k = i) ▸ hv
    · exact absurd (zVar_mem_zSet k) (Finset.disjoint_left.mp (hd.disjoint_partner i) hv)
  have hx_exists (i : Fin (2 * n)) : ∃ k : Fin (2 * n), xVar k ∈ zPartnerVars i F := by
    obtain ⟨v, hv, hwv⟩ := of_decide_eq_true
      ((heval_unit ones2n zeros2n i).symm.trans (by simp [hC2, Function.update_apply]))
    rcases eq_xVar_or_yVar_or_zVar v with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, hv⟩
    · simp at hwv
    · exact absurd (zVar_mem_zSet k) (Finset.disjoint_left.mp (hd.disjoint_partner i) hv)
  obtain ⟨π, hx_iff⟩ := exists_perm_and_mem_iff_of_disjoint hd.disjoint_ij hx_exists
  refine ⟨π, fun i => Finset.ext fun v => ?_⟩
  rcases eq_xVar_or_yVar_or_zVar v with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [hx_iff, xVar_ne_yVar]
  · simp only [Finset.mem_insert, Finset.mem_singleton, (xVar_ne_yVar _ _).symm, false_or, yVar_inj]
    exact ⟨fun hk => by_contra fun hne => Finset.disjoint_left.mp (hd.disjoint_ij k i hne)
      (hy_mem k) hk, fun h => h ▸ hy_mem i⟩
  · simp [(xVar_ne_zVar _ _).symm, (yVar_ne_zVar _ _).symm,
      Finset.disjoint_right.mp (hd.disjoint_partner i) (zVar_mem_zSet k)]

/-- **Ilango's Lemma 12** [ECCC TR20-183, Section 3, Lemma 12, pp. 22, 24–26]: if
`F : PosFormula (6 * n)` is a read-once positive formula of leaf size $6n$ that agrees with
Clauses (1)–(3) of $\gamma_G$, then there exists a permutation $\pi \in S_{2n}$ such that for all
$x, y, z \in \{0, 1\}^{2n}$,
$$F.\mathrm{eval}(\mathrm{packXYZ}\, x\, y\, z) =
  \mathrm{decide}(\exists i \in \mathrm{Fin}\,(2n),\; (x(\pi(i)) \vee y(i)) \wedge z(i)).$$ -/
theorem _root_.Cslib.Circuits.Boolean.PosFormula.exists_perm_of_agreesWith_ilango
    {F : PosFormula (6 * n)} (hro : F.IsReadOnce) (hleaf : F.leafSize = 6 * n)
    (hC1 : ∀ y z : BitString (2 * n),
      F.eval (packXYZ zeros2n y z) = decide (∃ i, y i = true ∧ z i = true))
    (hC2 : ∀ y z : BitString (2 * n),
      F.eval (packXYZ ones2n y z) = decide (∃ i, z i = true))
    (hC3 : ∀ x y : BitString (2 * n),
      F.eval (packXYZ x y ones2n) = decide (∃ i, x i = true ∨ y i = true)) :
    ∃ π : Equiv.Perm (Fin (2 * n)), ∀ x y z : BitString (2 * n),
      F.eval (packXYZ x y z) =
        decide (∃ i : Fin (2 * n), (x (π i) || y i) && z i) := by
  have hsupp : F.leafSupport = Finset.univ := Finset.eq_univ_of_card _
    (by simpa using (F.isReadOnce_iff_card_leafSupport_eq_leafSize.mp hro).trans hleaf)
  have hnotZF : NotZLeaf F := fun i hF => by
    rw [hF, PosFormula.leafSize_var] at hleaf
    omega
  have hzF : zCount F = 2 * n := by simp [zCount, hsupp]
  have hand_le := numAnd_le_two_mul_of_clause3 hro hleaf hC3
  have ⟨hz_le, hd⟩ := zCount_le_numAnd_and_zDecomp hro hC1 hC3 (.refl F) hnotZF
  obtain ⟨heval', heval_unit⟩ := (hd (by omega)).eval_packXYZ_of_clause4
    (by simpa using hC2 ones2n zeros2n)
  obtain ⟨π, hpart⟩ := (hd (by omega)).exists_perm_zPartnerVars heval_unit hC1 hC2
  exact ⟨π, fun x y z => by simp [heval', hpart, and_comm, and_or_left, exists_or]⟩

/-! ## Section 5: Ilango's Theorem 11 (Exact Equivalence for $n \ge 2$) -/

/-- The read-once positive formula $\bigvee_{i=1}^{2n} ((x_{\pi(i)} \vee y_i) \wedge z_i)$ of
gate size $6n - 1$ corresponding to a permutation $\pi \in S_{2n}$ [ECCC TR20-183, Section 3,
p. 22]. -/
@[expose] def ilangoPosFormula (hn : 0 < n) (π : Equiv.Perm (Fin (2 * n))) : PosFormula (6 * n) :=
  PosFormula.orFin (2 * n) (by omega) fun i =>
    .and (.or (.var (xVar (π i))) (.var (yVar i))) (.var (zVar i))

private theorem eval_ilangoPosFormula (hn : 0 < n) (π : Equiv.Perm (Fin (2 * n)))
    (x y z : BitString (2 * n)) :
    (ilangoPosFormula hn π).eval (packXYZ x y z) =
      decide (∃ i : Fin (2 * n), (x (π i) || y i) && z i) := by
  simp [ilangoPosFormula, PosFormula.eval_orFin, PosFormula.eval]

/-- For any block-preserving permutation $\pi \in S_{2n}$ and indices
$j, j', k, k' \in \mathrm{Fin}\, n$, evaluating $\bigvee_i ((x_{\pi(i)} \vee y_i) \wedge z_i)$ on
$(\overline{e_k}\,\overline{e_{k'}}, 0^{2n}, e_j\,e_{j'})$ tests whether $\pi$ avoids mapping
both $j \mapsto k$ and $n + j' \mapsto n + k'$. -/
private theorem eval_antiUnitPair_unitPair_of_isBlockPreserving
    {π : Equiv.Perm (Fin (2 * n))} (hblock : BipartitePermutationGraph.IsBlockPreserving π)
    (j j' k k' : Fin n) :
    (∃ i : Fin (2 * n),
      ((antiUnitPair k k' (π i) || zeros2n i) && unitPair j j' i) = true) ↔
    ((π ⟨j.val, by omega⟩).val = k.val → (π ⟨n + j'.val, by omega⟩).val ≠ n + k'.val) := by
  let j₁ : Fin (2 * n) := ⟨j.val, by omega⟩
  let j₂ : Fin (2 * n) := ⟨n + j'.val, by omega⟩
  have hj : (π j₁).val < n := (hblock j₁).mp j.isLt
  have hj' : n ≤ (π j₂).val := not_lt.mp (mt (hblock j₂).mpr (by simp [j₂]))
  simp only [zeros2n, Bool.or_false, Bool.and_eq_true, unitPair, decide_eq_true_eq,
    show ∀ i : Fin (2 * n), i.val = j.val ↔ i = j₁ from fun i => by simp [Fin.ext_iff, j₁],
    show ∀ i : Fin (2 * n), i.val = n + j'.val ↔ i = j₂ from fun i => by simp [Fin.ext_iff, j₂],
    and_or_left, exists_or, exists_eq_right, antiUnitPair, Bool.not_eq_true',
    decide_eq_false_iff_not, not_or]
  change _ ↔ (π j₁).val = k.val → (π j₂).val ≠ n + k'.val
  omega

/-- If $\pi \in S_{2n}$ satisfies `G.SatisfiesUndirected π`, then the read-once positive formula
`ilangoPosFormula hn π` agrees with `ilangoInstance G` on every defined entry
[ECCC TR20-183, Section 3, Theorem 11 (easy direction), pp. 23–24]. -/
theorem agreesWith_ilangoPosFormula_of_satisfiesUndirected {G : BipartitePermutationGraph}
    (hn : 0 < G.n) {π : Equiv.Perm (Fin (2 * G.n))} (hπ : G.SatisfiesUndirected π) :
    (ilangoInstance G).AgreesWith (ilangoPosFormula hn π).eval := by
  intro w b hwb
  rw [ilangoInstance_partialFunction, ← packXYZ_unpack w] at hwb
  rw [← packXYZ_unpack w, eval_ilangoPosFormula]
  generalize unpackX w = x, unpackY w = y, unpackZ w = z at hwb ⊢
  simp only [ilangoGamma, unpackX_packXYZ, unpackY_packXYZ, unpackZ_packXYZ] at hwb
  split_ifs at hwb with hx0 hx1 hz1 hz0 hleft hright hedge
  · exact Option.some.inj hwb ▸ by simp [hx0]
  · exact Option.some.inj hwb ▸ by simp [hx1]
  · rw [← Option.some.inj hwb, hz1, decide_eq_decide]
    simp only [ones2n, Bool.and_true, Bool.or_eq_true, exists_or]
    exact or_congr_left (π.surjective.exists (p := fun j => x j = true)).symm
  · exact Option.some.inj hwb ▸ by simp [hz0]
  · rw [← Option.some.inj hwb, hleft.1, hleft.2, decide_eq_decide]
    simp only [zeros2n, leftHalfOnes, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
    exact (exists_congr fun i => (and_congr_right fun _ => hπ.1 i).trans and_comm).trans
      (π.surjective.exists (p := fun j => j.val < G.n ∧ x j = true)).symm
  · rw [← Option.some.inj hwb, hright.1, hright.2, decide_eq_decide]
    simp only [zeros2n, rightHalfOnes, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, ← not_lt]
    exact (exists_congr fun i => (and_congr_right fun _ => (hπ.1 i).not).trans and_comm).trans
      (π.surjective.exists (p := fun j => ¬j.val < G.n ∧ x j = true)).symm
  · obtain ⟨j, j', k, k', he, rfl, rfl, rfl⟩ := of_decide_eq_true hedge
    rw [← Option.some.inj hwb, decide_eq_true_iff,
      eval_antiUnitPair_unitPair_of_isBlockPreserving hπ.1]
    exact hπ.2 j.val k.val j'.val k'.val he j.isLt k.isLt j'.isLt k'.isLt

/-- **Backward direction of Ilango's Theorem 11**: if $1 \le G.n$ and
`G ∈ BipartitePermutationIndependentSet`, then `ilangoInstance G ∈ PartialMCSP.MonotoneReadOnce`. -/
private theorem ilangoInstance_mem_monotoneReadOnce_of_mem {G : BipartitePermutationGraph}
    (hn : 0 < G.n) (hG : G ∈ BipartitePermutationIndependentSet) :
    ilangoInstance G ∈ PartialMCSP.MonotoneReadOnce := by
  obtain ⟨π, hπ⟩ :=
    (BipartitePermutationIndependentSet.mem_iff_exists_satisfiesUndirected G).mp hG
  have hleaf : (ilangoPosFormula hn π).leafSize = 6 * G.n := by
    rw [ilangoPosFormula, PosFormula.leafSize_orFin_of_eq (2 * G.n) (by omega) _ 3 fun _ => rfl]
    omega
  have hsupp : (ilangoPosFormula hn π).leafSupport = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v => by
      rw [ilangoPosFormula, PosFormula.mem_leafSupport_orFin]
      rcases eq_xVar_or_yVar_or_zVar v with ⟨k, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨π.symm k, by simp⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp⟩
  have hsz := (ilangoPosFormula hn π).size_add_one
  exact ⟨ilangoPosFormula hn π,
    (ilangoPosFormula hn π).isReadOnce_iff_card_leafSupport_eq_leafSize.mpr
      (by simp [hsupp, hleaf]),
    show (ilangoPosFormula hn π).size ≤ 6 * G.n - 1 by omega,
    agreesWith_ilangoPosFormula_of_satisfiesUndirected hn hπ⟩

/-- **Forward direction of Ilango's Theorem 11** [ECCC TR20-183, Section 3, Theorem 11, pp. 21–24]:
if $2 \le G.n$ and `ilangoInstance G ∈ PartialMCSP.BinaryGate`, then
`G ∈ BipartitePermutationIndependentSet`. -/
private theorem mem_BipartitePermutationIndependentSet_of_ilangoInstance_mem_binaryGate
    {G : BipartitePermutationGraph} (hG : 2 ≤ G.n)
    (hmem : ilangoInstance G ∈ PartialMCSP.BinaryGate) :
    G ∈ BipartitePermutationIndependentSet := by
  obtain ⟨c, hc_cost, hc_agrees⟩ := hmem
  dsimp only [ilangoInstance] at hc_cost
  obtain ⟨F, hro, hleaf, _, _, hF_eval⟩ :=
    c.exists_posFormula_of_cost_binaryCost_le (show 0 < 6 * G.n by omega) (by omega)
      (ilangoInstance_posEssential (by omega) hc_agrees)
  have hF_agrees (w : BitString (6 * G.n)) (b : Bool) (hwb : ilangoGamma G w = some b) :
      F.eval w = b :=
    (hF_eval w).trans (hc_agrees w b (by rwa [ilangoInstance_partialFunction]))
  obtain ⟨π, hF_π⟩ := PosFormula.exists_perm_of_agreesWith_ilango hro hleaf
    (fun y z => hF_agrees _ _ (ilangoGamma_zeros2n_x G y z))
    (fun y z => hF_agrees _ _ (ilangoGamma_ones2n_x (by omega) y z))
    (fun x y => hF_agrees _ _ (ilangoGamma_ones2n_z G x y))
  have hblock : BipartitePermutationGraph.IsBlockPreserving π := fun i => by
    have h1 := (hF_π (Function.update zeros2n (π i) true) zeros2n leftHalfOnes).symm.trans
      (hF_agrees _ _ (ilangoGamma_leftHalfOnes (by omega) _))
    simpa [zeros2n, leftHalfOnes, Function.update_apply, π.injective.eq_iff] using
      decide_eq_decide.mp h1
  refine (BipartitePermutationIndependentSet.mem_iff_exists_satisfiesUndirected G).mpr
    ⟨π, hblock, fun u₁ u₂ v₁ v₂ he hu₁ hu₂ hv₁ hv₂ => ?_⟩
  have h7 := hF_agrees _ _
    ((ilangoGamma_packXYZ_antiUnitPair hG ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩ ⟨u₂, hu₂⟩ ⟨v₂, hv₂⟩).trans
      (ite_eq_left he))
  rwa [hF_π, decide_eq_true_iff, eval_antiUnitPair_unitPair_of_isBlockPreserving hblock] at h7

/-- **Ilango's Theorem 11 (monotone read-once equivalence for $n \ge 2$)**
[ECCC TR20-183, Section 3, Theorem 11, p. 20, proof pp. 21–24]: for $2 \le G.n$,
`G ∈ BipartitePermutationIndependentSet ↔ ilangoInstance G ∈ PartialMCSP.MonotoneReadOnce`. -/
theorem mem_BipartitePermutationIndependentSet_iff_ilangoInstance_mem_monotoneReadOnce
    {G : BipartitePermutationGraph} (hG : 2 ≤ G.n) :
    G ∈ BipartitePermutationIndependentSet ↔ ilangoInstance G ∈ PartialMCSP.MonotoneReadOnce :=
  ⟨ilangoInstance_mem_monotoneReadOnce_of_mem (by omega), fun h =>
    mem_BipartitePermutationIndependentSet_of_ilangoInstance_mem_binaryGate hG
      (monotoneReadOnce_subset_binaryGate h)⟩

/-- **Ilango's Theorem 11 (binary-gate equivalence for $n \ge 2$)**
[ECCC TR20-183, Section 3, Theorem 11, p. 20, proof pp. 21–24]: for $2 \le G.n$,
`G ∈ BipartitePermutationIndependentSet ↔ ilangoInstance G ∈ PartialMCSP.BinaryGate`. -/
theorem mem_BipartitePermutationIndependentSet_iff_ilangoInstance_mem_binaryGate
    {G : BipartitePermutationGraph} (hG : 2 ≤ G.n) :
    G ∈ BipartitePermutationIndependentSet ↔ ilangoInstance G ∈ PartialMCSP.BinaryGate :=
  ⟨fun h => monotoneReadOnce_subset_binaryGate
    (ilangoInstance_mem_monotoneReadOnce_of_mem (by omega) h),
    mem_BipartitePermutationIndependentSet_of_ilangoInstance_mem_binaryGate hG⟩

/-- **Ilango's Theorem 11 (all-gates equivalence for $n \ge 2$)**
[ECCC TR20-183, Section 3, Theorem 11, p. 20, proof pp. 21–24]: for $2 \le G.n$,
`G ∈ BipartitePermutationIndependentSet ↔ ilangoInstance G ∈ PartialMCSP`. -/
theorem mem_BipartitePermutationIndependentSet_iff_ilangoInstance_mem
    {G : BipartitePermutationGraph} (hG : 2 ≤ G.n) :
    G ∈ BipartitePermutationIndependentSet ↔ ilangoInstance G ∈ PartialMCSP :=
  ⟨fun h => monotoneReadOnce_subset
    (ilangoInstance_mem_monotoneReadOnce_of_mem (by omega) h),
    fun h => mem_BipartitePermutationIndependentSet_of_ilangoInstance_mem_binaryGate hG
      (mem_binaryGate_of_mem h)⟩

/-! ## Section 6: Total Reduction `ilangoReduction` and $2^{O(n)}$-Time Computability -/

/-- Trivial yes-instance of `PartialMCSP` on 1 variable with threshold 0 and all entries
undefined (`none`). -/
private def trivialYesInstance : Instance where
  arity := 1
  table _ := none
  threshold := 0

/-- Trivial no-instance of `PartialMCSP` on 2 variables with threshold 0 and truth table for
$x_0 \wedge x_1$. -/
private def trivialNoInstance : Instance where
  arity := 2
  table i := some (i.val == 3)
  threshold := 0

private theorem trivialYesInstance_mem_monotoneReadOnce :
    trivialYesInstance ∈ PartialMCSP.MonotoneReadOnce :=
  ⟨.var ⟨0, Nat.zero_lt_one⟩, trivial, le_rfl, fun _ _ h => by cases h⟩

private theorem trivialNoInstance_not_mem_binaryGate :
    trivialNoInstance ∉ PartialMCSP.BinaryGate :=
  not_mem_binaryGate_of_threshold_lt (fun j => by
    fin_cases j
    · exact ⟨fun i => decide (i.val = 1), fun _ => true, false, true,
        by decide, by decide, by decide, by decide⟩
    · exact ⟨fun i => decide (i.val = 0), fun _ => true, false, true,
        by decide, by decide, by decide, by decide⟩) (by decide)

/-- Direct decision procedure for `BipartitePermutationIndependentSet` when $G.n < 2$. -/
private def decideSmallBPIS (G : BipartitePermutationGraph) : Bool :=
  if G.n == 0 then true
  else !(G.edges.any fun e => e.1.1 == 0 && e.1.2 == 0 && e.2.1 == 0 && e.2.2 == 0)

private theorem decideSmallBPIS_eq_true_iff {G : BipartitePermutationGraph} (hG : G.n < 2) :
    decideSmallBPIS G = true ↔ G ∈ BipartitePermutationIndependentSet := by
  rcases G with ⟨n, E⟩
  dsimp only at hG
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · exact iff_of_true rfl ⟨1, 1, fun _ _ _ _ _ hu₁ => absurd hu₁ (Nat.not_lt_zero _)⟩
  · simp only [decideSmallBPIS, show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun h => ⟨1, 1, fun u₁ u₂ v₁ v₂ he hu₁ hu₂ hv₁ hv₂ _ _ =>
        h ((u₁, u₂), (v₁, v₂)) he ⟨⟨⟨Nat.lt_one_iff.mp hu₁, Nat.lt_one_iff.mp hu₂⟩,
          Nat.lt_one_iff.mp hv₁⟩, Nat.lt_one_iff.mp hv₂⟩⟩,
      fun ⟨_, _, hSat⟩ ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ he ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => by
        rcases h1, h2, h3, h4 with ⟨rfl, rfl, rfl, rfl⟩
        exact hSat 0 0 0 0 he Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one
          (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- **Total reduction from `BipartitePermutationIndependentSet` to `PartialMCSP`**
[Ilango2020FOCS, Section III.B, p. 428; ECCC TR20-183, Section 3, Theorem 11, pp. 20–21]: maps $G$
to `ilangoInstance G` when $2 \le G.n$, and to `trivialYesInstance` / `trivialNoInstance` when
$G.n < 2$. -/
def ilangoReduction (G : BipartitePermutationGraph) : Instance :=
  if G.n < 2 then
    if decideSmallBPIS G then trivialYesInstance else trivialNoInstance
  else
    ilangoInstance G

private theorem mem_BipartitePermutationIndependentSet_iff_ilangoReduction_of
    {S : Set Instance} (hyes : trivialYesInstance ∈ S) (hno : trivialNoInstance ∉ S)
    (hil : ∀ {G : BipartitePermutationGraph},
      2 ≤ G.n → (G ∈ BipartitePermutationIndependentSet ↔ ilangoInstance G ∈ S))
    (G : BipartitePermutationGraph) :
    G ∈ BipartitePermutationIndependentSet ↔ ilangoReduction G ∈ S := by
  unfold ilangoReduction
  split_ifs with hG hsmall
  · simp [(decideSmallBPIS_eq_true_iff hG).mp hsmall, hyes]
  · simp [mt (decideSmallBPIS_eq_true_iff hG).mpr hsmall, hno]
  · exact hil (by omega)

theorem mem_BipartitePermutationIndependentSet_iff_ilangoReduction_mem_monotoneReadOnce
    (G : BipartitePermutationGraph) :
    G ∈ BipartitePermutationIndependentSet ↔
      ilangoReduction G ∈ PartialMCSP.MonotoneReadOnce :=
  mem_BipartitePermutationIndependentSet_iff_ilangoReduction_of
    trivialYesInstance_mem_monotoneReadOnce
    (fun h => trivialNoInstance_not_mem_binaryGate (monotoneReadOnce_subset_binaryGate h))
    mem_BipartitePermutationIndependentSet_iff_ilangoInstance_mem_monotoneReadOnce G

theorem mem_BipartitePermutationIndependentSet_iff_ilangoReduction_mem_binaryGate
    (G : BipartitePermutationGraph) :
    G ∈ BipartitePermutationIndependentSet ↔
      ilangoReduction G ∈ PartialMCSP.BinaryGate :=
  mem_BipartitePermutationIndependentSet_iff_ilangoReduction_of
    (monotoneReadOnce_subset_binaryGate trivialYesInstance_mem_monotoneReadOnce)
    trivialNoInstance_not_mem_binaryGate
    mem_BipartitePermutationIndependentSet_iff_ilangoInstance_mem_binaryGate G

theorem mem_BipartitePermutationIndependentSet_iff_ilangoReduction_mem
    (G : BipartitePermutationGraph) :
    G ∈ BipartitePermutationIndependentSet ↔ ilangoReduction G ∈ PartialMCSP :=
  mem_BipartitePermutationIndependentSet_iff_ilangoReduction_of
    (monotoneReadOnce_subset trivialYesInstance_mem_monotoneReadOnce)
    (fun h => trivialNoInstance_not_mem_binaryGate (mem_binaryGate_of_mem h))
    mem_BipartitePermutationIndependentSet_iff_ilangoInstance_mem G

/-! ### Bitwise list evaluator and $2^{O(n)}$-time computability of `ilangoReduction` -/

/-- Bitwise list evaluator for the $m$-th truth-table entry of `ilangoInstance G`. -/
private def ilangoEntry (G : BipartitePermutationGraph) (m : ℕ) : Option Bool :=
  let n := G.n
  let idx := List.range (2 * n)
  if idx.all fun i => !m.testBit i then
    some (idx.any fun i => m.testBit (2 * n + i) && m.testBit (4 * n + i))
  else if idx.all fun i => m.testBit i then
    some (idx.any fun i => m.testBit (4 * n + i))
  else if idx.all fun i => m.testBit (4 * n + i) then
    some (idx.any fun i => m.testBit i || m.testBit (2 * n + i))
  else if idx.all fun i => !m.testBit (4 * n + i) then
    some false
  else if (idx.all fun i => m.testBit (4 * n + i) == decide (i < n)) &&
      (idx.all fun i => !m.testBit (2 * n + i)) then
    some (idx.any fun i => decide (i < n) && m.testBit i)
  else if (idx.all fun i => m.testBit (4 * n + i) == decide (n ≤ i)) &&
      (idx.all fun i => !m.testBit (2 * n + i)) then
    some (idx.any fun i => decide (n ≤ i) && m.testBit i)
  else if G.edges.any fun e =>
      decide (e.1.1 < n) && decide (e.1.2 < n) && decide (e.2.1 < n) && decide (e.2.2 < n) &&
      (idx.all fun i => m.testBit i == !(i == e.1.2 || i == n + e.2.2)) &&
      (idx.all fun i => !m.testBit (2 * n + i)) &&
      (idx.all fun i => m.testBit (4 * n + i) == (i == e.1.1 || i == n + e.2.1)) then
    some true
  else
    none

private theorem ilangoEntry_eq_table (G : BipartitePermutationGraph) (k : Fin (2 ^ (6 * G.n))) :
    ilangoEntry G k.val = (ilangoInstance G).table k := by
  dsimp only [ilangoEntry, ilangoInstance, ilangoGamma]
  have hbool {b : Bool} {P : Prop} [Decidable P] (h : (b = true) ↔ P) :
      some b = some (decide P) := congrArg some (Bool.eq_iff_iff.mpr (by simpa using h))
  repeat' apply if_congr
  all_goals try first
    | rfl
    | exact hbool (by
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, unpackX, unpackY, unpackZ, xVar, yVar, zVar, Fin.exists_iff,
          BitString.equivFin_symm_apply]
        grind)
    | solve | simp [List.all_eq_true, funext_iff, Fin.forall_iff, unpackX, unpackY, unpackZ, xVar,
        yVar, zVar, zeros2n, ones2n, leftHalfOnes, rightHalfOnes]
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, funext_iff, Fin.forall_iff, Fin.exists_iff,
    unpackX, unpackY, unpackZ, xVar, yVar, zVar, antiUnitPair, zeros2n, unitPair,
    BitString.equivFin_symm_apply, beq_eq_decide, Bool.decide_or]
  exact ⟨fun ⟨e, he, ⟨⟨⟨⟨⟨⟨hj, hk₀⟩, hj'⟩, hk₀'⟩, hx⟩, hy⟩, hz⟩⟩ =>
      ⟨e.1.1, hj, e.2.1, hj', e.1.2, hk₀, e.2.2, hk₀', he, hx, hy, hz⟩,
    fun ⟨j, hj, j', hj', k₀, hk₀, k₀', hk₀', he, hx, hy, hz⟩ =>
      ⟨((j, k₀), (j', k₀')), he, ⟨⟨⟨⟨⟨⟨hj, hk₀⟩, hj'⟩, hk₀'⟩, hx⟩, hy⟩, hz⟩⟩⟩

private theorem ofFn_ilangoInstance_table (G : BipartitePermutationGraph) :
    List.ofFn (ilangoInstance G).table =
      (List.range (2 ^ (6 * G.n))).map (ilangoEntry G) :=
  List.ext_getElem (by simp [ilangoInstance]) fun i hi _ => by
    simpa [ilangoInstance] using
      (ilangoEntry_eq_table G ⟨i, by simpa [ilangoInstance] using hi⟩).symm

/-- Raw pair representation `(List.ofFn (ilangoReduction G).table, (ilangoReduction G).threshold)`
computed from `(G, 2 ^ (6 * G.n))`. -/
private def ilangoRawFromFuel (p : BipartitePermutationGraph × ℕ) : List (Option Bool) × ℕ :=
  if decide (p.1.n < 2) then
    if decideSmallBPIS p.1 then
      ([none, none], 0)
    else
      ([some false, some false, some false, some true], 0)
  else
    ((List.range p.2).map (ilangoEntry p.1), 6 * p.1.n - 1)

private theorem ilangoRawFromFuel_eq (G : BipartitePermutationGraph) :
    ilangoRawFromFuel (G, 2 ^ (6 * G.n)) =
      (List.ofFn (ilangoReduction G).table, (ilangoReduction G).threshold) := by
  change ilangoRawFromFuel (G, 2 ^ (6 * G.n)) =
    (fun I : Instance => (List.ofFn I.table, I.threshold)) (ilangoReduction G)
  by_cases hG : G.n < 2
  · rw [show ilangoReduction G =
      if decideSmallBPIS G then trivialYesInstance else trivialNoInstance from ite_eq_left hG]
    cases hsmall : decideSmallBPIS G <;>
      simp [ilangoRawFromFuel, hG, hsmall, trivialYesInstance, trivialNoInstance]
  · rw [show ilangoReduction G = ilangoInstance G from ite_eq_right hG]
    simp [ilangoRawFromFuel, hG, ← ofFn_ilangoInstance_table]

attribute [local fun_prop] ComputableInPolyTime.unary_range'
  encBipartitePermutationGraph_n_polyTime encBipartitePermutationGraph_edges_polyTime

@[local fun_prop] private theorem computableInPolyTime_decideSmallBPIS :
    ComputableInPolyTime decideSmallBPIS encBipartitePermutationGraph encBool := by
  polytime [decideSmallBPIS]

@[local fun_prop] private theorem computableInPolyTime_ilangoEntry :
    ComputableInPolyTime (fun p : BipartitePermutationGraph × ℕ => ilangoEntry p.1 p.2)
      (encProd encBipartitePermutationGraph encUnary) (encSilentOption encBool) := by
  polytime [ilangoEntry]

private theorem computableInPolyTime_ilangoRawFromFuel :
    ComputableInPolyTime ilangoRawFromFuel
      (encProd encBipartitePermutationGraph encUnary)
      (encProd (encList (encSilentOption encBool)) encUnary) := by
  polytime [ilangoRawFromFuel]

private theorem ilangoReduction_time_bound (d₁ d₂ : ℕ) (G : BipartitePermutationGraph) :
    (encBipartitePermutationGraph G).length +
      (((encBipartitePermutationGraph G).length + 1) ^ d₁ + 2 ^ (2 * (6 * G.n))) +
      ((encProd encBipartitePermutationGraph encUnary (G, 2 ^ (6 * G.n))).length + 1) ^ d₂ ≤
      (3 ^ d₂ + 3) *
        (2 ^ ((12 + 6 * d₂) * G.n) *
          ((encBipartitePermutationGraph G).length + 1) ^ (d₁ + d₂ + 1) + 1) := by
  set L := (encBipartitePermutationGraph G).length
  set W := 2 ^ ((12 + 6 * d₂) * G.n) * (L + 1) ^ (d₁ + d₂ + 1)
  have hpair : (encProd encBipartitePermutationGraph encUnary (G, 2 ^ (6 * G.n))).length + 1 ≤
      3 * 2 ^ (6 * G.n) * (L + 1) := by
    simp only [length_encProd, encUnary_apply, List.length_replicate, L]
    nlinarith [Nat.one_le_two_pow (n := 6 * G.n)]
  have hpow : ((encProd encBipartitePermutationGraph encUnary (G, 2 ^ (6 * G.n))).length + 1) ^ d₂ ≤
      3 ^ d₂ * W :=
    calc _ ≤ (3 * 2 ^ (6 * G.n) * (L + 1)) ^ d₂ := Nat.pow_le_pow_left hpair d₂
      _ = 3 ^ d₂ * (2 ^ (6 * G.n * d₂) * (L + 1) ^ d₂) := by
          simp only [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ 3 ^ d₂ * W := Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Nat.pow_le_pow_right two_pos (by nlinarith))
          (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)))
  have h1 : L ≤ W :=
    ((Nat.le_succ L).trans (Nat.le_self_pow (by omega) _)).trans
      (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
  have h2 : (L + 1) ^ d₁ ≤ W :=
    (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)).trans
      (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
  have h3 : 2 ^ (2 * (6 * G.n)) ≤ W :=
    (Nat.pow_le_pow_right two_pos (by nlinarith)).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos L)))
  calc L + ((L + 1) ^ d₁ + 2 ^ (2 * (6 * G.n))) + _
      ≤ W + (W + W) + 3 ^ d₂ * W := Nat.add_le_add (Nat.add_le_add h1 (Nat.add_le_add h2 h3)) hpow
    _ = (3 ^ d₂ + 3) * W := by ring
    _ ≤ (3 ^ d₂ + 3) * (W + 1) := Nat.mul_le_mul_left _ (Nat.le_succ W)

/-- **Plain $2^{O(n)}$-time computability of Ilango's reduction** under unary threshold encoding
(`PartialMCSP.enc`) [Ilango2020FOCS, Section III.B, p. 428; ECCC TR20-183, Section 3, Theorem 11,
pp. 20–21]. -/
theorem exists_computableInO_ilangoReduction :
    ∃ C D : ℕ, ComputableInOWithOutput ilangoReduction
      encBipartitePermutationGraph PartialMCSP.enc
      (fun G => 2 ^ (C * G.n) * ((encBipartitePermutationGraph G).length + 1) ^ D)
      (fun G => 2 ^ (C * G.n) * ((encBipartitePermutationGraph G).length + 1) ^ D) := by
  obtain ⟨d₁, _, hd₁⟩ := (show ComputableInPolyTime (fun G : BipartitePermutationGraph => 6 * G.n)
    encBipartitePermutationGraph encUnary by fun_prop).exists_degree
  obtain ⟨d₂, _, hd₂⟩ := computableInPolyTime_ilangoRawFromFuel.exists_degree
  have htwo := ComputableInOWithOutput.unary_two_pow.mono 2
    (T' := fun m => 2 ^ (2 * m)) (S' := fun m => 2 ^ (2 * m))
    (fun m => by
      have : (m + 1) * 2 ^ m ≤ 2 * 2 ^ (2 * m) := by nat_log
      omega)
    (fun m => by nat_log)
  have hId := ComputableInOWithOutput.of_eq (f := fun G : BipartitePermutationGraph => G)
    (encIn := encBipartitePermutationGraph) (encMid := encBipartitePermutationGraph) fun _ => rfl
  exact ⟨12 + 6 * d₂, d₁ + d₂ + 1,
    ((hd₂.inO.comp (hId.prod (htwo.comp hd₁.inO))).mono (3 ^ d₂ + 3)
      (ilangoReduction_time_bound d₁ d₂) (ilangoReduction_time_bound d₁ d₂)).of_enc_eq fun G =>
      congrArg (encProd encTable encUnary) (ilangoRawFromFuel_eq G).symm⟩

/-! ## Section 7: Truth-Table Size and the Subexponential-Time Transfer -/

/-- The truth-table size $N = 2^m$ of a `PartialMCSP.Instance` of arity $m$
[Ilango2020FOCS, Theorem I.3, p. 424; ECCC TR20-183, Section 1.2.2, Theorem 3, p. 6]. -/
@[expose] def Instance.tableSize (x : Instance) : ℕ :=
  2 ^ x.arity

@[simp] theorem Instance.log_tableSize (x : Instance) :
    Nat.log 2 x.tableSize = x.arity :=
  Nat.log_pow Nat.one_lt_two x.arity

/-- The arity measure $m \log_2 m$ on `ilangoReduction G` is at most $24 n \log_2 n + 2$. -/
private theorem arity_mul_log_ilangoReduction_le (G : BipartitePermutationGraph) :
    (ilangoReduction G).arity * Nat.log 2 (ilangoReduction G).arity ≤
      24 * (G.n * Nat.log 2 G.n) + 2 := by
  unfold ilangoReduction
  split_ifs with hG hsmall
  · simp [trivialYesInstance]
  · simp [trivialNoInstance, show Nat.log 2 2 = 1 by decide]
  · have hlog : Nat.log 2 (6 * G.n) ≤ 4 * Nat.log 2 G.n := by nat_log
    simp only [ilangoInstance]
    nlinarith

/-- **Subexponential-time transfer along Ilango's $2^{O(n)}$-time reduction** (unary threshold
encoding `PartialMCSP.enc`): this transfers an upper bound and proves no lower bound. Let
`ilangoReduction` reduce `BipartitePermutationIndependentSet` to a problem `B` on
`PartialMCSP.Instance`. If for every $\delta > 0$ the problem `B` is decidable within time
$2^{\delta m \log_2 m}$ times a polynomial in the encoding length, with machine and polynomial
allowed to depend on $\delta$, then so is `BipartitePermutationIndependentSet` with $n \log_2 n$ in
place of $m \log_2 m$. The reduction is correct for Ilango's `B = PartialMCSP.BinaryGate` and for
the library variants `PartialMCSP` and `PartialMCSP.MonotoneReadOnce`
(`mem_BipartitePermutationIndependentSet_iff_ilangoReduction_mem` and its `_binaryGate` and
`_monotoneReadOnce` variants). For `PartialMCSP.BinaryGate`, Ilango's Theorem I.3
[Ilango2020FOCS, pp. 424, 427–428; ECCC TR20-183, Section 1.2.2, Theorem 3, p. 6, and Section 3,
Theorem 11, pp. 20–21] uses this reduction, together with the Lokshtanov–Marx–Saurabh lower bound,
to prove a lower bound under the exponential time hypothesis, which
`Cslib.Complexity.CountingNativeEndpoint.not_ETH` refutes. -/
theorem decidableInSubexpTime_bpis_of_ilangoReduction
    {B : Set Instance}
    (hiff : ∀ G, G ∈ BipartitePermutationIndependentSet ↔ ilangoReduction G ∈ B)
    (hsub : DecidableInSubexpTime B PartialMCSP.enc fun I => I.arity * Nat.log 2 I.arity) :
    DecidableInSubexpTime BipartitePermutationIndependentSet encBipartitePermutationGraph
      fun G => G.n * Nat.log 2 G.n :=
  hsub.of_expReduction exists_computableInO_ilangoReduction hiff
    (c := 24) fun G => (arity_mul_log_ilangoReduction_le G).trans (by omega)

end PartialMCSP
end Cslib
