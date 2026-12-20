/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
import Cslib.Computability.Circuit.Depth
import Mathlib.FieldTheory.Finite.Basic

/-!
# Complete 256-function `NC⁰_3` partition and deterministic Tier-I `Avoid`

This module formalizes two original results on 3-juntas and `NC⁰_3` range avoidance:

* **Complete 256-function / 14-NPN-class partition of 3-juntas:** under input
  permutations, input negations, and output negation (NPN equivalence), all `256` Boolean
  functions `{0, 1}^3 → {0, 1}` partition into exactly `14` invariant NPN classes
  `{0, 1, 3, 6, 7, 15, 22, 23, 24, 25, 27, 30, 60, 105}` across four exact tiers:
  - **Tier I (one-sided affine-fiber, `8` classes, `88` functions):** `4` affine classes
    (`0, 15, 60, 105`; `16` functions), `2` unate `AND` classes (`1, 3`; `40` functions), and
    **`2` non-unate, non-affine classes**: `canon = 6` (`(x₁ ⊕ x₂) ∧ ¬x₃`, `24` functions,
    `|L| = 1`) and `canon = 24` (`EQ_3 / NAE_3`, `8` functions, `|L| = 0`).
  - **Tier II (unate non-affine-fiber, `2` classes `7, 23`, `56` functions).**
  - **Tier III (balanced non-unate quadratic with `|L| ≥ 1`, `2` classes `27` (`MUX`, `|L| = 1`)
    and `30` (`g_3`, `|L| = 2`), `48` functions).**
  - **Tier IV (unbalanced non-unate cubic with `|L| = 0`, `2` classes `22, 25`, `64` functions).**
  Total: `88 + 56 + 48 + 64 = 256`, with NPN invariance of unateness, one-sided affine-fiber
  status, and linearizer count `|L(f)|` verified across all `256` truth tables by kernel `decide`
  (zero `native_decide`).
* **Executable greedy affine-fiber rank-climbing `Avoid` solver at minimal stretch `m = n + 1`:**
  for any `n, m` with `n + 1 ≤ m` and any `NC⁰_3` circuit `C : 𝔽_2^n → 𝔽_2^m`
  whose gates all lie in Tier I (allowing arbitrary mixes of non-unate `canon = 6` and
  `EQ_3 / NAE_3` `canon = 24` gates, as well as repeated input wires), `solveTier1Avoid C` computes
  an output vector `y : Fin m → ZMod 2` proved to lie strictly outside
  `Set.range (evalNC03Circuit C)` (`solveTier1Avoid_not_mem_range`).

Note on scope: `NC03Circuit` is a local flat 3-junta circuit model for `1 ≤ n` inputs (when
`1 ≤ m`, `wires : Fin 3 → Fin n` inherently forces `1 ≤ n`, proved in `NC03Circuit.one_le_inputs`),
bridged directly to canonical `Cslib.Circuits.Circuit (Cslib.Circuits.fullSignature 3 (ZMod 2))`
via `NC03Circuit.toCircuit` (size `m`, fan-in `≤ 3`, depth `≤ 1`, identical evaluation). We prove
functional correctness (`y ∉ Set.range (evalNC03Circuit C)` and
`y ∉ Set.range (C.toCircuit.eval Cslib.Circuits.fullInterpretation)`) of the executable sorted
row-echelon algorithm (which performs at most `n + 1` row-echelon insertions; lowering
`solveTier1Avoid` to a canonical `WordRAM` / `MultiTapeTM` runtime bound remains tracked in issue
#1231). Valiant linear-rank rigidity, `PH^{cc}` separation, and `P ≠ NP` remain open.

## Main definitions

* `Cslib.KrawtchoukRigidity.JuntaTier`: the four 3-junta tiers (`tierI`, `tierII`, `tierIII`,
  `tierIV`).
* `Cslib.KrawtchoukRigidity.evalJunta3`, `Cslib.KrawtchoukRigidity.evalJunta3Vec`: evaluation of a
  truth table `tt : Fin 256` on `Bool` / `Fin 3 → ZMod 2`.
* `Cslib.KrawtchoukRigidity.isUnate3`, `Cslib.KrawtchoukRigidity.hasAffineFiber3`,
  `Cslib.KrawtchoukRigidity.linearizerCount3`, `Cslib.KrawtchoukRigidity.tierOfJunta3`:
  computable NPN-invariant classifiers.
* `Cslib.KrawtchoukRigidity.NC03Gate`, `Cslib.KrawtchoukRigidity.NC03Circuit`,
  `Cslib.KrawtchoukRigidity.evalNC03Circuit`: local flat `NC⁰_3` circuit model over `ZMod 2` (with
  arbitrary wire reuse), bridged via `Cslib.KrawtchoukRigidity.NC03Circuit.toCircuit` to canonical
  `Cslib.Circuits.Circuit (Cslib.Circuits.fullSignature 3 (ZMod 2))`.
* `Cslib.KrawtchoukRigidity.solveTier1Avoid`: executable sorted row-echelon affine-fiber
  rank-climbing `Avoid` solver.

## Main results

* `Cslib.KrawtchoukRigidity.junta3_tier_counts`: `88 + 56 + 48 + 64 = 256`.
* `Cslib.KrawtchoukRigidity.junta3_npnCanons14_pairwise_inequiv`,
  `Cslib.KrawtchoukRigidity.junta3_npnCanons14_orbit_sizes`,
  `Cslib.KrawtchoukRigidity.junta3_npn_partition_14`: the `14` canonical representatives
  `[0, 1, 3, 6, 7, 15, 22, 23, 24, 25, 27, 30, 60, 105]` are pairwise NPN-inequivalent, uniquely
  partition all `256` truth tables (`∀ tt : Fin 256, ∃! c, c ∈ npnCanons14 ∧ isNpnEquiv3 c tt`),
  and have orbit sizes summing to `256`.
* `Cslib.KrawtchoukRigidity.junta3_nonunate_tierI_and_tierIII_classes`: exact verification of the
  two non-unate non-affine Tier-I NPN classes `canon = 6` (`24` functions) and `canon = 24`
  (`EQ_3 / NAE_3`, `8` functions), alongside affine `XOR_2` (`6`), `XOR_3` (`2`), total `40`
  non-unate Tier-I functions, and Tier-III classes `canon = 27` (`24`) and `canon = 30` (`24`).
* `Cslib.KrawtchoukRigidity.junta3_npn_generators_invariant`: NPN invariance of `isUnate3`,
  `hasAffineFiber3`, `linearizerCount3`, and `tierOfJunta3` under all NPN generators.
* `Cslib.KrawtchoukRigidity.NC03Circuit.toCircuit_eval`,
  `Cslib.KrawtchoukRigidity.NC03Circuit.toCircuit_depth_le_one`,
  `Cslib.KrawtchoukRigidity.NC03Circuit.toCircuit_fanInAtMost`: semantic and depth/fan-in bridge
  from `NC03Circuit` to canonical `Cslib.Circuits.Circuit`.
* `Cslib.KrawtchoukRigidity.solveTier1Avoid_not_mem_range`,
  `Cslib.KrawtchoukRigidity.solveTier1Avoid_not_mem_range_toCircuit`: unconditional soundness of
  `solveTier1Avoid` for all mixed Tier-I circuits with `n + 1 ≤ m` (including via canonical
  `Cslib.Circuits.Circuit.eval`).
-/

public section

namespace Cslib.KrawtchoukRigidity

open Finset

/-! ### 3-junta truth tables, NPN symmetries, and computable classifiers -/

/-- The four `NC⁰_3` 3-junta tiers. -/
inductive JuntaTier : Type
  | tierI
  | tierII
  | tierIII
  | tierIV
  deriving DecidableEq, Repr

/-- Read bit `x ∈ {0..7}` of a 3-junta truth table `tt : Fin 256`. -/
@[expose] def evalJunta3Bit (tt : Fin 256) (x : Nat) : Bool :=
  ((tt.val >>> x) &&& 1) == 1

/-- Evaluate a 3-junta truth table `tt : Fin 256` on three Booleans `(b₀, b₁, b₂)`. -/
@[expose] def evalJunta3 (tt : Fin 256) (b₀ b₁ b₂ : Bool) : Bool :=
  let idx : Nat := (if b₀ then 1 else 0) + (if b₁ then 2 else 0) + (if b₂ then 4 else 0)
  evalJunta3Bit tt idx

/-- Evaluate a 3-junta truth table `tt : Fin 256` on `x : Fin 3 → ZMod 2`. -/
@[expose] def evalJunta3Vec (tt : Fin 256) (x : Fin 3 → ZMod 2) : ZMod 2 :=
  if evalJunta3 tt (x 0 == 1) (x 1 == 1) (x 2 == 1) then 1 else 0

/-- Hamming weight of a 3-junta truth table `tt : Fin 256`. -/
@[expose] def weight3 (tt : Fin 256) : Nat :=
  (List.range 8).countP (evalJunta3Bit tt)

/-- Exact unateness check on a 3-junta truth table `tt : Fin 256`: there exists an input-negation
mask `flips ∈ {0..7}` making `x ↦ tt(x ⊕ flips)` monotone on `{0, 1}^3`. -/
@[expose] def isUnate3 (tt : Fin 256) : Bool :=
  (List.range 8).any fun flips =>
    (List.range 8).all fun x =>
      let fx := evalJunta3Bit tt (x ^^^ flips)
      (List.range 3).all fun b =>
        if (x &&& (1 <<< b)) == 0 then
          !fx || evalJunta3Bit tt ((x ||| (1 <<< b)) ^^^ flips)
        else
          true

/-- Count single-variable linearizers `v ∈ {0, 1, 2}` such that both restrictions `x_v = 0` and
`x_v = 1` are `𝔽_2`-affine (equivalently, have even parity across all 4 assignments). -/
@[expose] def linearizerCount3 (tt : Fin 256) : Nat :=
  let remPairs : List (Nat × Nat × Nat) := [(0, 1, 2), (1, 0, 2), (2, 0, 1)]
  remPairs.countP fun (v, r0, r1) =>
    [0, 1].all fun val =>
      let b0 := evalJunta3Bit tt (val <<< v)
      let b1 := evalJunta3Bit tt ((val <<< v) ||| (1 <<< r0))
      let b2 := evalJunta3Bit tt ((val <<< v) ||| (1 <<< r1))
      let b3 := evalJunta3Bit tt ((val <<< v) ||| (1 <<< r0) ||| (1 <<< r1))
      xor (xor b0 b1) (xor b2 b3) == false

/-- Exact `𝔽_2`-affine subspace test for a duplicate-free (`Nodup`) list of points in `{0..7}`
(such as `(List.range 8).filter ...`); lists containing duplicates may return `false`. -/
@[expose] def isAffinePts3 (pts : List Nat) : Bool :=
  match pts with
  | [] => true
  | p0 :: _ =>
      let len := pts.length
      (len == 1 || len == 2 || len == 4 || len == 8) &&
        pts.all fun a => pts.all fun b => pts.contains (a ^^^ b ^^^ p0)

/-- Exact check whether a 3-junta `tt : Fin 256` is one-sided affine-fiber (`f⁻¹(0)` or `f⁻¹(1)`
is an `𝔽_2`-affine subspace of `{0, 1}^3`, possibly empty). -/
@[expose] def hasAffineFiber3 (tt : Fin 256) : Bool :=
  [false, true].any fun r =>
    isAffinePts3 ((List.range 8).filter fun x => evalJunta3Bit tt x == r)

/-- Exact degree-3 ANF check: a 3-junta has `𝔽_2`-degree `3` iff its truth table has odd weight. -/
@[expose] def isCubic3 (tt : Fin 256) : Bool :=
  weight3 tt % 2 == 1

/-- Tier classification of every 3-junta `tt : Fin 256`. -/
@[expose] def tierOfJunta3 (tt : Fin 256) : JuntaTier :=
  if hasAffineFiber3 tt then .tierI
  else if isUnate3 tt then .tierII
  else if !isCubic3 tt && weight3 tt == 4 && linearizerCount3 tt ≥ 1 then .tierIII
  else .tierIV

/-! ### NPN group action and 14 canonical representatives -/

/-- The 6 permutations of `{0, 1, 2}` encoded as triples `(p₀, p₁, p₂)`. -/
private def perms3 : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- Apply an NPN symmetry `(perm, inFlip, outFlip)` to a 3-junta truth table `tt : Fin 256`. -/
@[expose] def applyNpn3 (perm : Nat × Nat × Nat) (inFlip : Nat) (outFlip : Bool)
    (tt : Fin 256) : Fin 256 :=
  let (p0, p1, p2) := perm
  let bitOf (x : Nat) : Nat :=
    let b0 := ((x >>> p0) &&& 1) ^^^ (inFlip &&& 1)
    let b1 := ((x >>> p1) &&& 1) ^^^ ((inFlip >>> 1) &&& 1)
    let b2 := ((x >>> p2) &&& 1) ^^^ ((inFlip >>> 2) &&& 1)
    let y := b0 + 2 * b1 + 4 * b2
    let v := xor (evalJunta3Bit tt y) outFlip
    if v then (1 <<< x) else 0
  let val := bitOf 0 + bitOf 1 + bitOf 2 + bitOf 3 + bitOf 4 + bitOf 5 + bitOf 6 + bitOf 7
  ⟨val % 256, Nat.mod_lt _ (by omega)⟩

/-- Check whether `tt₁` and `tt₂` are NPN-equivalent (`∃` perm, input flip, output flip). -/
def isNpnEquiv3 (tt₁ tt₂ : Fin 256) : Bool :=
  perms3.any fun perm =>
    (List.range 8).any fun inFlip =>
      [false, true].any fun outFlip =>
        applyNpn3 perm inFlip outFlip tt₁ == tt₂

/-- The 14 canonical NPN representatives of all 256 3-juntas. -/
@[expose] def npnCanons14 : List (Fin 256) :=
  [0, 1, 3, 6, 7, 15, 22, 23, 24, 25, 27, 30, 60, 105]

/-- Depth-`d` binary-tree universal check over `[lo, lo + 2^d)`. -/
private def allPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | d + 1, lo => allPow2 p d lo && allPow2 p d (lo + 2 ^ d)

private theorem allPow2_spec (p : Nat → Bool) :
    ∀ (d lo : Nat), allPow2 p d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → p k = true
  | 0, lo, h, k, hlo, hhi => (show k = lo by omega) ▸ h
  | d + 1, lo, h, k, hlo, hhi => by
      rw [allPow2, Bool.and_eq_true] at h
      rw [Nat.pow_succ] at hhi
      by_cases hlt : k < lo + 2 ^ d
      · exact allPow2_spec p d lo h.1 k hlo hlt
      · exact allPow2_spec p d (lo + 2 ^ d) h.2 k (by omega) (by omega)

private theorem forall_fin256_of_allPow2 (p : Fin 256 → Bool)
    (h : allPow2 (fun k => if hk : k < 256 then p ⟨k, hk⟩ else false) 8 0 = true) :
    ∀ x : Fin 256, p x = true := fun x => by
  simpa [x.isLt] using allPow2_spec _ 8 0 h x.val (Nat.zero_le _) (by simp)

/-- Depth-`d` binary-tree count over `[lo, lo + 2^d)`. -/
private def countPow2 (p : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => if p lo then 1 else 0
  | d + 1, lo => countPow2 p d lo + countPow2 p d (lo + 2 ^ d)

private theorem countPow2_eq (p : Nat → Bool) :
    ∀ (d lo : Nat),
      countPow2 p d lo = #((Finset.Ico lo (lo + 2 ^ d)).filter fun k => p k = true)
  | 0, lo => by
      simp only [countPow2, Nat.pow_zero, Nat.Ico_succ_singleton, Finset.filter_singleton]
      split_ifs <;> simp
  | d + 1, lo => by
      rw [countPow2, countPow2_eq p d lo, countPow2_eq p d (lo + 2 ^ d),
        ← Finset.card_union_of_disjoint
          ((Finset.Ico_disjoint_Ico_consecutive lo (lo + 2 ^ d) _).mono
            (filter_subset _ _) (filter_subset _ _)),
        ← Finset.filter_union,
        Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
      congr 3
      rw [Nat.pow_succ, Nat.mul_two, add_assoc]

private theorem card_filter_fin256_eq_countPow2 (p : Fin 256 → Bool) :
    #(univ.filter fun x : Fin 256 => p x = true) =
      countPow2 (fun k => if hk : k < 256 then p ⟨k, hk⟩ else false) 8 0 := by
  rw [countPow2_eq, zero_add, show 2 ^ 8 = 256 by rfl, Nat.Ico_zero_eq_range,
    card_filter, card_filter, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun x _ => by simp [x.isLt]

private theorem testBit_foldl_or {α : Type*} (L : List α) (f : α → Nat) (init k : Nat) :
    (L.foldl (fun acc a => acc ||| f a) init).testBit k =
      (init.testBit k || L.any fun a => (f a).testBit k) := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Bool.or_assoc]

/-- 256-bit bitmask encoding the forward NPN orbit of a 3-junta `c : Fin 256`. -/
private def npnOrbitMask3 (c : Fin 256) : Nat :=
  perms3.foldl (fun acc perm =>
    acc ||| ((List.range 8).foldl (fun acc2 inFlip =>
      acc2 ||| ([false, true].foldl (fun acc3 outFlip =>
        acc3 ||| (1 <<< (applyNpn3 perm inFlip outFlip c).val)) 0)) 0)) 0

private theorem testBit_npnOrbitMask3 (c tt : Fin 256) :
    (npnOrbitMask3 c).testBit tt.val = isNpnEquiv3 c tt := by
  have hbeq (x y : Fin 256) : decide (x.val = y.val) = (x == y) :=
    Bool.eq_iff_iff.2 (by simp [Fin.ext_iff])
  simp only [npnOrbitMask3, isNpnEquiv3, testBit_foldl_or, Nat.zero_testBit, Bool.false_or,
    Nat.one_shiftLeft, Nat.testBit_two_pow, hbeq]

private theorem card_filter_isNpnEquiv3_eq (c : Fin 256) :
    #(univ.filter fun tt : Fin 256 => isNpnEquiv3 c tt = true) =
      countPow2 (fun k => (npnOrbitMask3 c).testBit k) 8 0 := by
  rw [card_filter_fin256_eq_countPow2, countPow2_eq, countPow2_eq]
  refine congrArg Finset.card (filter_congr fun k hk => ?_)
  have hlt : k < 256 := by simpa using (Finset.mem_Ico.mp hk).2
  simp [hlt, testBit_npnOrbitMask3 c ⟨k, hlt⟩]

/-- Exact tier sizes `88 + 56 + 48 + 64 = 256` across all 3-juntas. -/
theorem junta3_tier_counts :
    #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = .tierI) = 88 ∧
      #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = .tierII) = 56 ∧
      #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = .tierIII) = 48 ∧
      #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = .tierIV) = 64 := by
  have h (t : JuntaTier) :
      #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = t) =
        countPow2 (fun k => if hk : k < 256 then tierOfJunta3 ⟨k, hk⟩ == t else false) 8 0 := by
    simpa only [beq_iff_eq] using card_filter_fin256_eq_countPow2 (fun tt => tierOfJunta3 tt == t)
  rw [h .tierI, h .tierII, h .tierIII, h .tierIV]
  decide

/-- Every Tier-IV 3-junta is unbalanced (`wt ∈ {3, 5}`), non-unate, cubic (`deg = 3`), and has
zero single-variable linearizers (`|L(f)| = 0`). -/
theorem junta3_tierIV_characterization :
    ∀ tt : Fin 256, tierOfJunta3 tt = .tierIV →
      isUnate3 tt = false ∧ isCubic3 tt = true ∧
        (weight3 tt = 3 ∨ weight3 tt = 5) ∧ linearizerCount3 tt = 0 := fun tt htt => by
  have h := forall_fin256_of_allPow2 (fun tt =>
    !(tierOfJunta3 tt == .tierIV) ||
      (!isUnate3 tt && isCubic3 tt &&
        (weight3 tt == 3 || weight3 tt == 5) && linearizerCount3 tt == 0)) (by decide) tt
  simp only [htt, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- NPN invariance of all classifiers under NPN group generators:
`swap01`, `swap12`, `flipIn0`, and `flipOut` generate the full `6 × 8 × 2 = 96`-element NPN group
and preserve `isUnate3`, `hasAffineFiber3`, `linearizerCount3`, and `tierOfJunta3` on all `256`
truth tables. -/
theorem junta3_npn_generators_invariant :
    let gens : List ((Nat × Nat × Nat) × Nat × Bool) :=
      [((1, 0, 2), 0, false), ((0, 2, 1), 0, false), ((0, 1, 2), 1, false), ((0, 1, 2), 0, true)]
    ∀ tt : Fin 256, gens.all (fun (perm, inFlip, outFlip) =>
      let tt' := applyNpn3 perm inFlip outFlip tt
      isUnate3 tt' == isUnate3 tt &&
        hasAffineFiber3 tt' == hasAffineFiber3 tt &&
        linearizerCount3 tt' == linearizerCount3 tt &&
        tierOfJunta3 tt' == tierOfJunta3 tt) = true := by
  exact forall_fin256_of_allPow2 _ (by decide)

/-- Pairwise NPN-inequivalence of the 14 canonical representatives. -/
theorem junta3_npnCanons14_pairwise_inequiv :
    npnCanons14.length = 14 ∧
      npnCanons14.all (fun c₁ =>
        npnCanons14.all fun c₂ =>
          if c₁ == c₂ then true else !isNpnEquiv3 c₁ c₂) = true := by
  decide

/-- Exact non-unate Tier-I and Tier-III NPN classes:
- `canon = 6` (`(x₁ ⊕ x₂) ∧ ¬x₃`): size `24`, non-unate, non-affine, one-sided affine-fiber,
  `|L| = 1`.
- `canon = 24` (`EQ_3 / NAE_3`): size `8`, non-unate, non-affine, one-sided affine-fiber, `|L| = 0`.
- Total non-unate Tier-I functions: `40 = 24 + 8 + 6 + 2` (`32` non-affine plus `6` `XOR_2`
  in `canon = 60` and `2` `XOR_3` in `canon = 105`).
- Tier-III representatives: `canon = 27` (`MUX`, `|L| = 1`, size `24`) and `canon = 30`
  (`g_3`, `|L| = 2`, size `24`). -/
theorem junta3_nonunate_tierI_and_tierIII_classes :
    isUnate3 6 = false ∧ hasAffineFiber3 6 = true ∧ linearizerCount3 6 = 1 ∧
      #(univ.filter fun tt : Fin 256 => isNpnEquiv3 6 tt = true) = 24 ∧
    isUnate3 24 = false ∧ hasAffineFiber3 24 = true ∧ linearizerCount3 24 = 0 ∧
      #(univ.filter fun tt : Fin 256 => isNpnEquiv3 24 tt = true) = 8 ∧
    #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = .tierI ∧ isUnate3 tt = false) = 40 ∧
    #(univ.filter fun tt : Fin 256 => isNpnEquiv3 60 tt = true) = 6 ∧
    #(univ.filter fun tt : Fin 256 => isNpnEquiv3 105 tt = true) = 2 ∧
    linearizerCount3 27 = 1 ∧
      #(univ.filter fun tt : Fin 256 => isNpnEquiv3 27 tt = true) = 24 ∧
    linearizerCount3 30 = 2 ∧
      #(univ.filter fun tt : Fin 256 => isNpnEquiv3 30 tt = true) = 24 := by
  have h40 : #(univ.filter fun tt : Fin 256 => tierOfJunta3 tt = .tierI ∧ isUnate3 tt = false) =
      countPow2 (fun k => if hk : k < 256 then
        (tierOfJunta3 ⟨k, hk⟩ == .tierI) && !isUnate3 ⟨k, hk⟩ else false) 8 0 := by
    simpa only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] using
      card_filter_fin256_eq_countPow2 (fun tt => (tierOfJunta3 tt == .tierI) && !isUnate3 tt)
  rw [h40, card_filter_isNpnEquiv3_eq 6, card_filter_isNpnEquiv3_eq 24,
    card_filter_isNpnEquiv3_eq 60, card_filter_isNpnEquiv3_eq 105,
    card_filter_isNpnEquiv3_eq 27, card_filter_isNpnEquiv3_eq 30]
  decide

/-- Complete coverage: summing the exact NPN orbit sizes of the 14 canonical representatives in
`npnCanons14` gives `256` (every 3-junta lies in one of the 14 orbits). -/
theorem junta3_npnCanons14_orbit_sizes :
    npnCanons14.map (fun c => #(univ.filter fun tt : Fin 256 => isNpnEquiv3 c tt = true)) =
      [2, 16, 24, 24, 48, 6, 16, 8, 8, 48, 24, 24, 6, 2] := by
  simp_rw [card_filter_isNpnEquiv3_eq]
  decide

/-- **Unique NPN orbit partition of all 256 3-juntas:** every 3-junta truth table `tt : Fin 256`
belongs to the forward NPN orbit of a unique canonical representative `c ∈ npnCanons14`. -/
theorem junta3_npn_partition_14 :
    ∀ tt : Fin 256, ∃! c, c ∈ npnCanons14 ∧ isNpnEquiv3 c tt = true := by
  have hcover : npnCanons14.foldl (fun acc c => acc ||| npnOrbitMask3 c) 0 = 2 ^ 256 - 1 := by
    decide
  have hdisj : npnCanons14.all (fun c₁ => npnCanons14.all fun c₂ =>
      if c₁ == c₂ then true else (npnOrbitMask3 c₁ &&& npnOrbitMask3 c₂) == 0) = true := by
    decide
  intro tt
  have hbit := congrArg (fun m => m.testBit tt.val) hcover
  simp only [testBit_foldl_or, Nat.zero_testBit, Bool.false_or, Nat.testBit_two_pow_sub_one,
    testBit_npnOrbitMask3, tt.isLt, decide_true, List.any_eq_true] at hbit
  obtain ⟨c, hc_mem, hc_eq⟩ := hbit
  refine ⟨c, ⟨hc_mem, hc_eq⟩, fun c' ⟨hc'_mem, hc'_eq⟩ => by_contra fun hne => ?_⟩
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp hdisj c' hc'_mem) c hc_mem
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hpair
  have hand := congrArg (fun m => m.testBit tt.val) hpair
  simp [Nat.testBit_and, testBit_npnOrbitMask3, hc'_eq, hc_eq] at hand

/-! ### Exact affine-fiber extractor for Tier-I 3-juntas -/

/-- Exact affine-fiber specification of a Tier-I 3-junta:
- `.impossible r`: the function never takes value `r` (it is constant `r + 1`),
- `.affine r eqs`: `f(x) = r ↔ ∀ (mask, rhs) ∈ eqs, ⟨mask, x⟩ = rhs` over `ZMod 2`. -/
private inductive FiberSpec3 : Type
  | impossible (r : ZMod 2)
  | affine (r : ZMod 2) (eqs : List (Nat × ZMod 2))
  deriving DecidableEq, Repr

/-- Inner product modulo 2 of a 3-bit mask `m ∈ {0..7}` and `x ∈ {0..7}`. -/
private def dotMask3 (m x : Nat) : ZMod 2 :=
  let b0 : ZMod 2 := if ((m &&& x) &&& 1) == 1 then 1 else 0
  let b1 : ZMod 2 := if (((m &&& x) >>> 1) &&& 1) == 1 then 1 else 0
  let b2 : ZMod 2 := if (((m &&& x) >>> 2) &&& 1) == 1 then 1 else 0
  b0 + b1 + b2

/-- Computable affine-fiber extractor returning `some spec` iff `hasAffineFiber3 tt = true`. -/
private def fiberSpec3 (tt : Fin 256) : Option FiberSpec3 :=
  let pts0 := (List.range 8).filter fun x => evalJunta3Bit tt x == false
  if pts0.isEmpty then
    some (.impossible 0)
  else if isAffinePts3 pts0 then
    match pts0 with
    | [] => some (.impossible 0)
    | p0 :: _ =>
        let eqs := [1, 2, 3, 4, 5, 6, 7].filterMap fun m =>
          let rhs := dotMask3 m p0
          if pts0.all (fun x => dotMask3 m x == rhs) then some (m, rhs) else none
        some (.affine 0 eqs)
  else
    let pts1 := (List.range 8).filter fun x => evalJunta3Bit tt x == true
    if pts1.isEmpty then
      some (.impossible 1)
    else if isAffinePts3 pts1 then
      match pts1 with
      | [] => some (.impossible 1)
      | p0 :: _ =>
          let eqs := [1, 2, 3, 4, 5, 6, 7].filterMap fun m =>
            let rhs := dotMask3 m p0
            if pts1.all (fun x => dotMask3 m x == rhs) then some (m, rhs) else none
          some (.affine 1 eqs)
    else
      none

/-- Decode a 3-bit mask `m` into its coordinate vector `Fin 3 → ZMod 2`. -/
private def maskToVec3 (m : Nat) : Fin 3 → ZMod 2 :=
  fun j => if ((m >>> j.val) &&& 1) == 1 then 1 else 0

private def vec3ToNat (x : Fin 3 → ZMod 2) : Nat :=
  (if x 0 == 1 then 1 else 0) + (if x 1 == 1 then 2 else 0) + (if x 2 == 1 then 4 else 0)

private def fiberSpec3Ok (tt : Fin 256) : Bool :=
  match fiberSpec3 tt with
  | none => !hasAffineFiber3 tt
  | some (.impossible r) =>
      hasAffineFiber3 tt &&
        (List.range 8).all fun x => (if evalJunta3Bit tt x then (1 : ZMod 2) else 0) != r
  | some (.affine r eqs) =>
      hasAffineFiber3 tt &&
        eqs.all (fun e => decide (e.1 < 8)) &&
        (List.range 8).all fun x =>
          ((if evalJunta3Bit tt x then (1 : ZMod 2) else 0) == r) ==
            eqs.all fun e => dotMask3 e.1 x == e.2

private theorem fiberSpec3_check_all : ∀ tt : Fin 256, fiberSpec3Ok tt = true :=
  forall_fin256_of_allPow2 fiberSpec3Ok (by decide)

private theorem dotMask3_eq_sum_fin :
    ∀ (m : Fin 8) (b0 b1 b2 : ZMod 2),
      dotMask3 m.val (vec3ToNat ![b0, b1, b2]) =
        ∑ j : Fin 3, maskToVec3 m.val j * ![b0, b1, b2] j := by
  decide

private theorem dotMask3_eq_sum {m : Nat} (hm : m < 8) (x : Fin 3 → ZMod 2) :
    dotMask3 m (vec3ToNat x) = ∑ j : Fin 3, maskToVec3 m j * x j :=
  have hx : ![x 0, x 1, x 2] = x := funext fun j => by fin_cases j <;> rfl
  hx ▸ dotMask3_eq_sum_fin ⟨m, hm⟩ (x 0) (x 1) (x 2)

private theorem vec3ToNat_lt (x : Fin 3 → ZMod 2) : vec3ToNat x < 8 := by
  dsimp only [vec3ToNat]
  split_ifs <;> omega

private theorem fiberSpec3_isSome_of_tierI {tt : Fin 256} (ht : tierOfJunta3 tt = .tierI) :
    (fiberSpec3 tt).isSome = true := by
  have haff : hasAffineFiber3 tt = true := by
    unfold tierOfJunta3 at ht
    split_ifs at ht with h
    exact h
  have hall := fiberSpec3_check_all tt
  cases hs : fiberSpec3 tt <;> simp [fiberSpec3Ok, hs, haff] at hall ⊢

private theorem fiberSpec3_impossible_sound {tt : Fin 256} {r : ZMod 2}
    (hs : fiberSpec3 tt = some (.impossible r)) (x : Fin 3 → ZMod 2) :
    evalJunta3Vec tt x ≠ r := by
  have hall := fiberSpec3_check_all tt
  simp only [fiberSpec3Ok, hs, Bool.and_eq_true, List.all_eq_true] at hall
  simpa [evalJunta3Vec, evalJunta3, vec3ToNat] using
    hall.2 (vec3ToNat x) (List.mem_range.mpr (vec3ToNat_lt x))

private theorem fiberSpec3_affine_sound {tt : Fin 256} {r : ZMod 2} {eqs : List (Nat × ZMod 2)}
    (hs : fiberSpec3 tt = some (.affine r eqs)) (x : Fin 3 → ZMod 2) :
    evalJunta3Vec tt x = r ↔ ∀ e ∈ eqs, (∑ j : Fin 3, maskToVec3 e.1 j * x j) = e.2 := by
  have hall := fiberSpec3_check_all tt
  simp only [fiberSpec3Ok, hs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hall
  have hx := beq_iff_eq.mp (hall.2 (vec3ToNat x) (List.mem_range.mpr (vec3ToNat_lt x)))
  have hiff : evalJunta3Vec tt x = r ↔ ∀ e ∈ eqs, dotMask3 e.1 (vec3ToNat x) = e.2 := by
    simpa [evalJunta3Vec, evalJunta3, vec3ToNat, List.all_eq_true] using congrArg (· = true) hx
  exact hiff.trans (forall₂_congr fun e he => by rw [dotMask3_eq_sum (hall.1.2 e he)])

/-! ### `NC⁰_3` circuits over `ZMod 2` -/

/-- A single `NC⁰_3` gate reading three (not necessarily distinct) input wires `v0, v1, v2 : Fin n`
and computing the 3-junta with truth table `tt : Fin 256`. -/
structure NC03Gate (n : ℕ) : Type where
  /-- Truth table of the 3-junta gate. -/
  tt : Fin 256
  /-- Wire tuple `(v₀, v₁, v₂)` in `Fin n` (repeated wires are permitted). -/
  wires : Fin 3 → Fin n
  deriving DecidableEq

/-- An `NC⁰_3` circuit `C : 𝔽_2^n → 𝔽_2^m`. Because each gate stores `wires : Fin 3 → Fin n`,
`NC03Circuit 0 m` is uninhabited whenever `1 ≤ m`. -/
structure NC03Circuit (n m : ℕ) : Type where
  /-- Output gates indexed by `Fin m`. -/
  gates : Fin m → NC03Gate n

/-- Evaluate an `NC⁰_3` circuit on input `x : Fin n → ZMod 2`. -/
@[expose] def evalNC03Circuit {n m : ℕ} (C : NC03Circuit n m) (x : Fin n → ZMod 2) :
    Fin m → ZMod 2 :=
  fun i => evalJunta3Vec (C.gates i).tt (fun j => x ((C.gates i).wires j))

/-- Any nonempty-output `NC03Circuit n m` (`1 ≤ m`) necessarily has `1 ≤ n` inputs. -/
theorem NC03Circuit.one_le_inputs {n m : ℕ} (C : NC03Circuit n m) (hm : 1 ≤ m) : 1 ≤ n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  exact Fin.elim0 ((C.gates ⟨0, hm⟩).wires 0)

/-- Build a flat depth-`≤ 1` straight-line program of `k` 3-junta gates directly from inputs. -/
private def nc03Program {n m : ℕ} (C : NC03Circuit n m) :
    (k : ℕ) → k ≤ m → Cslib.Circuits.Program (Cslib.Circuits.fullSignature 3 (ZMod 2)) n k
  | 0, _ => .empty
  | k + 1, hk =>
      .gate (nc03Program C k (Nat.le_of_succ_le hk))
        ⟨.fn (evalJunta3Vec (C.gates ⟨k, hk⟩).tt),
         fun j => .input ((C.gates ⟨k, hk⟩).wires j)⟩

private theorem nc03Program_fanInAtMost {n m : ℕ} (C : NC03Circuit n m) :
    ∀ (k : ℕ) (hk : k ≤ m), (nc03Program C k hk).FanInAtMost 3
  | 0, _ => trivial
  | k + 1, hk => ⟨nc03Program_fanInAtMost C k (Nat.le_of_succ_le hk), le_rfl⟩

private theorem nc03Program_depth_le_one {n m : ℕ} (C : NC03Circuit n m) :
    ∀ (k : ℕ) (hk : k ≤ m), (nc03Program C k hk).depth ≤ 1
  | 0, _ => Nat.zero_le 1
  | k + 1, hk => by
      rw [nc03Program, Cslib.Circuits.Program.depth_gate, max_le_iff]
      exact ⟨nc03Program_depth_le_one C k (Nat.le_of_succ_le hk),
        (Cslib.Circuits.Line.depth_le_add_one_iff _ _).mpr fun _ => le_rfl⟩

private theorem nc03Program_eval {n m : ℕ} (C : NC03Circuit n m) (x : Fin n → ZMod 2) :
    ∀ (k : ℕ) (hk : k ≤ m) (i : Fin k),
      (nc03Program C k hk).eval Cslib.Circuits.fullInterpretation x i =
        evalNC03Circuit C x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i => by
      cases i using Fin.lastCases with
      | last =>
          simp only [nc03Program, Cslib.Circuits.Program.eval_gate_last, Cslib.Circuits.Line.eval,
            Cslib.Circuits.fullInterpretation, evalNC03Circuit]
          rfl
      | cast j =>
          simpa [nc03Program, Cslib.Circuits.Program.eval_gate_castSucc] using
            nc03Program_eval C x k (Nat.le_of_succ_le hk) j

/-- Canonical `Cslib.Circuits.Circuit` realization of an `NC03Circuit n m` over
`Cslib.Circuits.fullSignature 3 (ZMod 2)` with size `m`, fan-in `≤ 3`, and depth `≤ 1`. -/
def NC03Circuit.toCircuit {n m : ℕ} (C : NC03Circuit n m) :
    Cslib.Circuits.Circuit (Cslib.Circuits.fullSignature 3 (ZMod 2)) n m where
  size := m
  program := nc03Program C m le_rfl
  outputs := fun i => .gate i

theorem NC03Circuit.toCircuit_size {n m : ℕ} (C : NC03Circuit n m) :
    C.toCircuit.size = m := by
  simp [NC03Circuit.toCircuit]

theorem NC03Circuit.toCircuit_fanInAtMost {n m : ℕ} (C : NC03Circuit n m) :
    C.toCircuit.FanInAtMost 3 :=
  nc03Program_fanInAtMost C m le_rfl

theorem NC03Circuit.toCircuit_depth_le_one {n m : ℕ} (C : NC03Circuit n m) :
    C.toCircuit.depth ≤ 1 :=
  C.toCircuit.depth_le_program_depth.trans (nc03Program_depth_le_one C m le_rfl)

theorem NC03Circuit.toCircuit_eval {n m : ℕ} (C : NC03Circuit n m) (x : Fin n → ZMod 2) :
    C.toCircuit.eval Cslib.Circuits.fullInterpretation x = evalNC03Circuit C x := by
  funext i
  exact nc03Program_eval C x m le_rfl i

/-! ### Executable sorted row-echelon basis over `ZMod 2` -/

/-- A single reduced row-echelon equation `∑ u, coeff u * x u = rhs` over `ZMod 2` with leading
pivot index `piv : Fin n`. -/
private structure EchelonRow (n : ℕ) : Type where
  /-- Smallest index `u : Fin n` with `coeff u ≠ 0`. -/
  piv : Fin n
  /-- Linear coefficient vector over `ZMod 2`. -/
  coeff : Fin n → ZMod 2
  /-- Right-hand side bit over `ZMod 2`. -/
  rhs : ZMod 2

/-- Outcome of attempting to insert a batch of affine equations into an `EchelonRow` basis. -/
private inductive InsertOutcome (n : ℕ) : Type
  | inconsistent
  | redundant
  | extended (basis : List (EchelonRow n))

/-- Standard inner product `∑ u : Fin n, c u * x u` over `ZMod 2`. -/
private def dotZMod2 {n : ℕ} (c x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ u : Fin n, c u * x u

/-- Lift a 3-variable equation `(mask, rhs)` along a wire tuple `w : Fin 3 → Fin n`, correctly
summing coefficients whenever input wires repeat. -/
private def liftEq3 {n : ℕ} (w : Fin 3 → Fin n) (e : Nat × ZMod 2) :
    (Fin n → ZMod 2) × ZMod 2 :=
  (fun u => ∑ j : Fin 3, if w j = u then maskToVec3 e.1 j else 0, e.2)

private theorem dotZMod2_liftEq3 {n : ℕ} (w : Fin 3 → Fin n) (e : Nat × ZMod 2)
    (x : Fin n → ZMod 2) :
    dotZMod2 (liftEq3 w e).1 x = ∑ j : Fin 3, maskToVec3 e.1 j * x (w j) := by
  simp only [dotZMod2, liftEq3, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

private theorem dotZMod2_add {n : ℕ} (c₁ c₂ x : Fin n → ZMod 2) :
    dotZMod2 (fun u => c₁ u + c₂ u) x = dotZMod2 c₁ x + dotZMod2 c₂ x := by
  simp only [dotZMod2, add_mul, sum_add_distrib]

/-- Single-pass reduction of an affine equation `(c, r)` against a pivot-sorted echelon basis. -/
private def reduceEq {n : ℕ} (E : List (EchelonRow n)) (c : Fin n → ZMod 2) (r : ZMod 2) :
    (Fin n → ZMod 2) × ZMod 2 :=
  E.foldl (fun (acc : (Fin n → ZMod 2) × ZMod 2) row =>
    if acc.1 row.piv = 1 then
      (fun u => acc.1 u + row.coeff u, acc.2 + row.rhs)
    else
      acc) (c, r)

/-- Find the smallest coordinate `u : Fin n` with `c u ≠ 0`. -/
private def firstNonzero {n : ℕ} (c : Fin n → ZMod 2) : Option (Fin n) :=
  (List.finRange n).find? fun u => decide (c u ≠ 0)

/-- Insert a new echelon row into a strictly pivot-sorted list. -/
private def insertSortedRow {n : ℕ} (row : EchelonRow n) :
    List (EchelonRow n) → List (EchelonRow n)
  | [] => [row]
  | h :: t => if row.piv < h.piv then row :: h :: t else h :: insertSortedRow row t

/-- Recursive worker for `insertEqs`, reducing and inserting equations sequentially into `cur`
while tracking whether at least one new pivot was added (`grew`). -/
private def insertEqsGo {n : ℕ} (cur : List (EchelonRow n)) (grew : Bool) :
    List ((Fin n → ZMod 2) × ZMod 2) → InsertOutcome n
  | [] => if grew then .extended cur else .redundant
  | (c, r) :: rest =>
      let (c', r') := reduceEq cur c r
      match firstNonzero c' with
      | none =>
          if r' = 0 then insertEqsGo cur grew rest else .inconsistent
      | some p =>
          insertEqsGo (insertSortedRow ⟨p, c', r'⟩ cur) true rest

/-- Insert a list of equations into a pivot-sorted echelon basis, tracking whether the system
becomes inconsistent, stays at unchanged rank (redundant), or strictly gains rank. -/
private def insertEqs {n : ℕ} (E : List (EchelonRow n))
    (eqs : List ((Fin n → ZMod 2) × ZMod 2)) : InsertOutcome n :=
  insertEqsGo E false eqs

/-- Predicate that an input `x : Fin n → ZMod 2` satisfies every equation in `E`. -/
private def SatisfiesBasis {n : ℕ} (E : List (EchelonRow n)) (x : Fin n → ZMod 2) : Prop :=
  ∀ row ∈ E, dotZMod2 row.coeff x = row.rhs

/-- Invariant of a strictly pivot-sorted row-echelon basis over `ZMod 2`. -/
private def ValidBasis {n : ℕ} (E : List (EchelonRow n)) : Prop :=
  (E.map EchelonRow.piv).Pairwise (· < ·) ∧
    ∀ row ∈ E, row.coeff row.piv = 1 ∧ ∀ j : Fin n, j < row.piv → row.coeff j = 0

private theorem zmod2_add_cancel_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem reduceEq_equiv {n : ℕ} {E : List (EchelonRow n)} {x : Fin n → ZMod 2}
    (hx : SatisfiesBasis E x) (c : Fin n → ZMod 2) (r : ZMod 2) :
    (dotZMod2 (reduceEq E c r).1 x = (reduceEq E c r).2) ↔ dotZMod2 c x = r := by
  unfold reduceEq
  induction E generalizing c r with
  | nil => simp
  | cons row rest ih =>
      simp only [List.foldl_cons]
      have hrow : dotZMod2 row.coeff x = row.rhs := hx row List.mem_cons_self
      have hrest : SatisfiesBasis rest x := fun e he => hx e (List.mem_cons_of_mem row he)
      split_ifs with h1
      · refine (ih hrest _ _).trans ?_
        rw [dotZMod2_add, hrow]
        exact ⟨fun h => add_right_cancel h, fun h => congrArg (· + row.rhs) h⟩
      · exact ih hrest c r

private theorem reduceEq_zero_at_pivots {n : ℕ} {E : List (EchelonRow n)} (hE : ValidBasis E)
    (c : Fin n → ZMod 2) (r : ZMod 2) :
    ∀ row ∈ E, (reduceEq E c r).1 row.piv = 0 := by
  have hpres (L : List (EchelonRow n)) (u : Fin n) :
      ∀ c₀ r₀, (∀ e ∈ L, u < e.piv ∧ ∀ j, j < e.piv → e.coeff j = 0) →
        (reduceEq L c₀ r₀).1 u = c₀ u := by
    induction L with
    | nil => exact fun _ _ _ => rfl
    | cons e es ih =>
        intro c₀ r₀ hL
        have he := hL e List.mem_cons_self
        have hes := fun e' h => hL e' (List.mem_cons_of_mem _ h)
        simp only [reduceEq, List.foldl_cons]
        split_ifs
        · exact (ih _ _ hes).trans (by rw [he.2 u he.1, add_zero])
        · exact ih c₀ r₀ hes
  induction E generalizing c r with
  | nil => exact fun _ h => nomatch h
  | cons hd tl ih =>
      rcases hE with ⟨hpw, hrows⟩
      simp only [List.map_cons, List.pairwise_cons] at hpw
      have htl : ValidBasis tl := ⟨hpw.2, fun e he => hrows e (List.mem_cons_of_mem hd he)⟩
      intro row hmem
      simp only [reduceEq, List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem_tl
      · have hL : ∀ e ∈ tl, row.piv < e.piv ∧ ∀ j, j < e.piv → e.coeff j = 0 := fun e he =>
          ⟨hpw.1 e.piv (List.mem_map_of_mem he), (hrows e (List.mem_cons_of_mem row he)).2⟩
        split_ifs with h1
        · exact (hpres tl row.piv _ _ hL).trans
            (by rw [h1, (hrows row List.mem_cons_self).1, zmod2_add_cancel_self])
        · exact (hpres tl row.piv c r hL).trans
            ((by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ h1)
      · split_ifs <;> exact ih htl _ _ row hmem_tl

private theorem firstNonzero_none_iff {n : ℕ} (c : Fin n → ZMod 2) :
    firstNonzero c = none → ∀ u : Fin n, c u = 0 := fun h u => by
  simpa using List.find?_eq_none.mp h u (List.mem_finRange u)

private theorem firstNonzero_some_spec {n : ℕ} {c : Fin n → ZMod 2} {p : Fin n}
    (h : firstNonzero c = some p) :
    c p = 1 ∧ ∀ j : Fin n, j < p → c j = 0 := by
  have hp_ne : c p ≠ 0 := by simpa using List.find?_some h
  refine ⟨(by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hp_ne,
    fun j hj => by_contra fun hj_ne => ?_⟩
  obtain ⟨_, idx, _, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp h
  have hp_eq : idx = p.val := by simpa [List.getElem_finRange] using congrArg Fin.val hget
  have hjb := hbefore j.val (hp_eq ▸ hj)
  simp [List.getElem_finRange, hj_ne] at hjb

private theorem insertSortedRow_length {n : ℕ} (row : EchelonRow n) (E : List (EchelonRow n)) :
    (insertSortedRow row E).length = E.length + 1 := by
  induction E with
  | nil => rfl
  | cons h t ih =>
      simp only [insertSortedRow]
      split_ifs <;> simp [ih]

private theorem mem_insertSortedRow {n : ℕ} (row e : EchelonRow n) (E : List (EchelonRow n)) :
    e ∈ insertSortedRow row E ↔ e = row ∨ e ∈ E := by
  induction E with
  | nil => simp [insertSortedRow]
  | cons h t ih =>
      simp only [insertSortedRow]
      split_ifs <;> simp [ih, or_left_comm]

private theorem insertSortedRow_valid {n : ℕ} {E : List (EchelonRow n)} {row : EchelonRow n}
    (hE : ValidBasis E)
    (hrow : row.coeff row.piv = 1 ∧ ∀ j : Fin n, j < row.piv → row.coeff j = 0)
    (hne : ∀ e ∈ E, row.piv ≠ e.piv) :
    ValidBasis (insertSortedRow row E) := by
  refine ⟨?_, fun e he => (mem_insertSortedRow row e E).mp he |>.elim (· ▸ hrow) (hE.2 e)⟩
  have hpw := hE.1
  induction E with
  | nil => simp [insertSortedRow]
  | cons h t ih =>
      simp only [insertSortedRow, List.map_cons, List.pairwise_cons] at hpw ⊢
      split_ifs with hlt
      · simp only [List.map_cons, List.pairwise_cons]
        exact ⟨fun p hp => (List.mem_cons.mp hp).elim (· ▸ hlt) fun hpt => hlt.trans (hpw.1 p hpt),
          hpw.1, hpw.2⟩
      · simp only [List.map_cons, List.pairwise_cons]
        have hgt : h.piv < row.piv :=
          lt_of_le_of_ne (not_lt.mp hlt) (hne h List.mem_cons_self).symm
        refine ⟨fun p hp => ?_, ih ⟨hpw.2, fun e he => hE.2 e (List.mem_cons_of_mem h he)⟩
          (fun e he => hne e (List.mem_cons_of_mem h he)) hpw.2⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        exact (mem_insertSortedRow row e t).mp he |>.elim (· ▸ hgt)
          fun het => hpw.1 e.piv (List.mem_map_of_mem het)

private theorem validBasis_length_le {n : ℕ} {E : List (EchelonRow n)} (hE : ValidBasis E) :
    E.length ≤ n := by
  have hcard : (E.map EchelonRow.piv).toFinset.card ≤ Fintype.card (Fin n) := card_le_univ _
  rwa [List.toFinset_card_of_nodup (hE.1.imp fun h => ne_of_lt h), List.length_map,
    Fintype.card_fin] at hcard

private theorem insertEqs_sound {n : ℕ} (E : List (EchelonRow n)) (hE : ValidBasis E)
    (eqs : List ((Fin n → ZMod 2) × ZMod 2)) :
    match insertEqs E eqs with
    | .inconsistent =>
        ∀ x : Fin n → ZMod 2, SatisfiesBasis E x → ¬ (∀ e ∈ eqs, dotZMod2 e.1 x = e.2)
    | .redundant =>
        ∀ x : Fin n → ZMod 2, SatisfiesBasis E x → ∀ e ∈ eqs, dotZMod2 e.1 x = e.2
    | .extended E' =>
        ValidBasis E' ∧ E.length + 1 ≤ E'.length ∧
          ∀ x : Fin n → ZMod 2, SatisfiesBasis E x → (∀ e ∈ eqs, dotZMod2 e.1 x = e.2) →
            SatisfiesBasis E' x := by
  suffices hgo : ∀ (rest : List ((Fin n → ZMod 2) × ZMod 2)) (cur : List (EchelonRow n))
      (grew : Bool), ValidBasis cur →
      match insertEqsGo cur grew rest with
      | .inconsistent =>
          ∀ x : Fin n → ZMod 2, SatisfiesBasis cur x → ¬ (∀ e ∈ rest, dotZMod2 e.1 x = e.2)
      | .redundant =>
          grew = false ∧ ∀ x : Fin n → ZMod 2, SatisfiesBasis cur x →
            ∀ e ∈ rest, dotZMod2 e.1 x = e.2
      | .extended E' =>
          ValidBasis E' ∧ cur.length + (if grew then 0 else 1) ≤ E'.length ∧
            ∀ x : Fin n → ZMod 2, SatisfiesBasis cur x → (∀ e ∈ rest, dotZMod2 e.1 x = e.2) →
              SatisfiesBasis E' x by
    have h := hgo eqs E false hE
    dsimp only [insertEqs]
    cases ho : insertEqsGo E false eqs <;> rw [ho] at h
    · exact h
    · exact h.2
    · exact h
  intro rest
  induction rest with
  | nil =>
      intro cur grew hcur
      cases grew <;> simp only [insertEqsGo, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨trivial, fun _ _ _ he => nomatch he⟩
      · exact ⟨hcur, by omega, fun _ hx _ => hx⟩
  | cons hd tl ih =>
      intro cur grew hcur
      rcases hd with ⟨c, r⟩
      simp only [insertEqsGo]
      set cr := reduceEq cur c r
      cases hfn : firstNonzero cr.1 with
      | none =>
          dsimp only
          have hdot0 (x : Fin n → ZMod 2) : dotZMod2 cr.1 x = 0 := by
            simp [dotZMod2, firstNonzero_none_iff cr.1 hfn]
          by_cases hr0 : cr.2 = 0
          · simp only [hr0, ↓reduceIte]
            have hsub := ih cur grew hcur
            cases ho : insertEqsGo cur grew tl <;> rw [ho] at hsub
            · exact fun x hx hall => hsub x hx fun e he => hall e (List.mem_cons_of_mem _ he)
            · refine ⟨hsub.1, fun x hx e he => (List.mem_cons.mp he).elim ?_ (hsub.2 x hx e)⟩
              rintro rfl
              exact (reduceEq_equiv hx c r).mp (by rw [hdot0, hr0])
            · exact ⟨hsub.1, hsub.2.1, fun x hx hall =>
                hsub.2.2 x hx fun e he => hall e (List.mem_cons_of_mem _ he)⟩
          · simp only [hr0, ↓reduceIte]
            intro x hx hall
            exact hr0 (((reduceEq_equiv hx c r).mpr (hall (c, r) List.mem_cons_self)).symm.trans
              (hdot0 x))
      | some p =>
          dsimp only
          have hp_spec := firstNonzero_some_spec hfn
          have hp_ne : ∀ e ∈ cur, p ≠ e.piv := fun e he heq =>
            one_ne_zero (hp_spec.1.symm.trans (heq ▸ reduceEq_zero_at_pivots hcur c r e he))
          set cur' := insertSortedRow ⟨p, cr.1, cr.2⟩ cur
          have hsub := ih cur' true (insertSortedRow_valid hcur hp_spec hp_ne)
          have hstep (x : Fin n → ZMod 2) (hx : SatisfiesBasis cur x) (hhd : dotZMod2 c x = r) :
              SatisfiesBasis cur' x := fun row hrow =>
            (mem_insertSortedRow _ row cur).mp hrow |>.elim
              (· ▸ (reduceEq_equiv hx c r).mpr hhd) (hx row)
          cases ho : insertEqsGo cur' true tl <;> rw [ho] at hsub
          · exact fun x hx hall => hsub x (hstep x hx (hall (c, r) List.mem_cons_self))
              fun e he => hall e (List.mem_cons_of_mem _ he)
          · exact nomatch hsub.1
          · refine ⟨hsub.1, ?_, fun x hx hall =>
              hsub.2.2 x (hstep x hx (hall (c, r) List.mem_cons_self))
                fun e he => hall e (List.mem_cons_of_mem _ he)⟩
            have hlen : cur'.length = cur.length + 1 := insertSortedRow_length ⟨p, cr.1, cr.2⟩ cur
            have hsub_len := hsub.2.1
            have : (if grew = true then 0 else 1) ≤ 1 := by split_ifs <;> omega
            omega

/-! ### Executable Tier-I `Avoid` solver and soundness proof -/

/-- Auxiliary loop for `solveTier1Avoid`, scanning outputs `i = 0, 1, ..., m - 1`. -/
private def solveTier1AvoidAux {n m : ℕ} (C : NC03Circuit n m) :
    (i : ℕ) → List (EchelonRow n) → (Fin m → ZMod 2) → Fin m → ZMod 2
  | i, E, y =>
      if hi : i < m then
        let g := C.gates ⟨i, hi⟩
        match fiberSpec3 g.tt with
        | none => y
        | some (.impossible r) => Function.update y ⟨i, hi⟩ r
        | some (.affine r eqs3) =>
            let lifted := eqs3.map (liftEq3 g.wires)
            match insertEqs E lifted with
            | .inconsistent => Function.update y ⟨i, hi⟩ r
            | .redundant => Function.update y ⟨i, hi⟩ (r + 1)
            | .extended E' =>
                solveTier1AvoidAux C (i + 1) E' (Function.update y ⟨i, hi⟩ r)
      else
        y
termination_by i _ _ => m - i

/-- **Executable deterministic greedy affine-fiber rank-climbing `Avoid` solver** (original).
Given any `NC⁰_3` circuit `C : 𝔽_2^n → 𝔽_2^m`, returns an output vector `y : Fin m → ZMod 2`.
Whenever `n + 1 ≤ m` and every gate of `C` is in Tier I (including arbitrary mixes of non-unate
`canon = 6`, `EQ_3 / NAE_3` `canon = 24`, and repeated wires), `y` is proved outside
`Set.range (evalNC03Circuit C)`. -/
def solveTier1Avoid {n m : ℕ} (C : NC03Circuit n m) : Fin m → ZMod 2 :=
  solveTier1AvoidAux C 0 [] (fun _ => 0)

/-- **Unconditional functional soundness of `solveTier1Avoid` at minimal stretch `m = n + 1`**
(original result; optional machine-model runtime lowering is tracked in #1231).
For every `n, m : ℕ` with `n + 1 ≤ m` and every `NC⁰_3` circuit `C : 𝔽_2^n → 𝔽_2^m` whose gates
all belong to Tier I (`88` functions, `8` NPN classes, including non-unate `canon = 6` and
`EQ_3 / NAE_3` `canon = 24` and repeated input wires),
`solveTier1Avoid C ∉ Set.range (evalNC03Circuit C)`. -/
theorem solveTier1Avoid_not_mem_range {n m : ℕ} (C : NC03Circuit n m)
    (hm : n + 1 ≤ m) (hT1 : ∀ i : Fin m, tierOfJunta3 (C.gates i).tt = .tierI) :
    solveTier1Avoid C ∉ Set.range (evalNC03Circuit C) := by
  suffices haux : ∀ (rem i : ℕ) (E : List (EchelonRow n)) (y : Fin m → ZMod 2),
      m - i = rem → i ≤ m → ValidBasis E → i ≤ E.length →
      (∀ x : Fin n → ZMod 2,
        (∀ j : Fin m, j.val < i → evalNC03Circuit C x j = y j) → SatisfiesBasis E x) →
      solveTier1AvoidAux C i E y ∉ Set.range (evalNC03Circuit C) by
    exact haux m 0 [] (fun _ => 0) (by omega) (by omega)
      ⟨by simp, fun _ h => nomatch h⟩ (by simp) (fun _ _ _ h => nomatch h)
  intro rem
  induction rem with
  | zero =>
      intro i E y hrem him hvalid hlen _
      have := validBasis_length_le hvalid
      omega
  | succ rem ih =>
      intro i E y hrem him hvalid hlen hpref
      have hi : i < m := by omega
      rw [solveTier1AvoidAux]
      simp only [hi, ↓reduceDIte]
      set g := C.gates ⟨i, hi⟩
      have hisSome := fiberSpec3_isSome_of_tierI (hT1 ⟨i, hi⟩)
      cases hs : fiberSpec3 g.tt with
      | none =>
          rw [hs] at hisSome
          cases hisSome
      | some spec =>
          cases spec with
          | impossible r =>
              rintro ⟨x, hx⟩
              exact fiberSpec3_impossible_sound hs (fun j => x (g.wires j))
                (by simpa [evalNC03Circuit, g] using congrFun hx ⟨i, hi⟩)
          | affine r eqs3 =>
              dsimp only
              have hsat_of {v : ZMod 2} {x : Fin n → ZMod 2}
                  (h : ∀ j : Fin m, j.val < i →
                    evalNC03Circuit C x j = Function.update y ⟨i, hi⟩ v j) :
                  SatisfiesBasis E x :=
                hpref x fun j hj => by
                  have hne : j ≠ ⟨i, hi⟩ := fun he => Nat.ne_of_lt hj (congrArg Fin.val he)
                  simpa [Function.update_of_ne hne] using h j hj
              have heqs_iff (x : Fin n → ZMod 2) :
                  evalNC03Circuit C x ⟨i, hi⟩ = r ↔
                    ∀ e ∈ eqs3.map (liftEq3 g.wires), dotZMod2 e.1 x = e.2 := by
                simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
                  dotZMod2_liftEq3]
                exact fiberSpec3_affine_sound hs (fun j => x (g.wires j))
              have hins := insertEqs_sound E hvalid (eqs3.map (liftEq3 g.wires))
              cases ho : insertEqs E (eqs3.map (liftEq3 g.wires)) <;> rw [ho] at hins
              · rintro ⟨x, hx⟩
                exact hins x (hsat_of fun j _ => congrFun hx j)
                  ((heqs_iff x).mp (by simpa using congrFun hx ⟨i, hi⟩))
              · rintro ⟨x, hx⟩
                have h1 : evalNC03Circuit C x ⟨i, hi⟩ = r :=
                  (heqs_iff x).mpr (hins x (hsat_of fun j _ => congrFun hx j))
                have h2 : evalNC03Circuit C x ⟨i, hi⟩ = r + 1 := by
                  simpa using congrFun hx ⟨i, hi⟩
                have h01 : (0 : ZMod 2) = 1 := by
                  simpa [← add_assoc, zmod2_add_cancel_self] using
                    congrArg (r + ·) (h1.symm.trans h2)
                exact zero_ne_one h01
              · refine ih (i + 1) _ (Function.update y ⟨i, hi⟩ r) (by omega) (by omega)
                  hins.1 (by omega) fun x hx =>
                    hins.2.2 x (hsat_of fun j hj => hx j (by omega))
                      ((heqs_iff x).mp (by simpa using hx ⟨i, hi⟩ (Nat.lt_succ_self i)))

/-- Canonical `Cslib.Circuits.Circuit` form of `solveTier1Avoid_not_mem_range`:
`solveTier1Avoid C` lies outside the range of `C.toCircuit.eval Cslib.Circuits.fullInterpretation`
(functional soundness only; machine-model runtime lowering is tracked in #1231). -/
theorem solveTier1Avoid_not_mem_range_toCircuit {n m : ℕ} (C : NC03Circuit n m)
    (hm : n + 1 ≤ m) (hT1 : ∀ i : Fin m, tierOfJunta3 (C.gates i).tt = .tierI) :
    solveTier1Avoid C ∉ Set.range (C.toCircuit.eval Cslib.Circuits.fullInterpretation) :=
  funext C.toCircuit_eval ▸ solveTier1Avoid_not_mem_range C hm hT1

end Cslib.KrawtchoukRigidity
