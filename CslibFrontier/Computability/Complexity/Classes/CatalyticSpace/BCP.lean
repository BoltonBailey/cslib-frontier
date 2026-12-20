/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CPrL
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSExt
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.TreeReach
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic Borodin–Cook–Pippenger & Savitch (KMPS Theorems 3 & 6)

Formalizes Theorems 3 and 6 of Koucký–Mertz–Pyne–Sami ([KouckyMertzPyneSami2025],
arXiv:2504.08444v1, §1.3 & §3.1): for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)`
(without any space-constructibility assumption on `s` or `c`),

`CPrSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))` and `CNSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`.

Note that `CPrSPACE` uses the ties-at-`1/2`-reject convention of `CPrL.lean` (matching
`CompressOrCompute.lean`: acceptance probability `> 1/2` on `a ∈ A` and `≤ 1/2` on `a ∉ A`), which
is at least as broad as the strict-tie convention of KMPS §2 Definition 2; hence
`CPrSPACE_subset_CSPACE_sq` is at least as strong as the strict-tie statement and immediately yields
`CNSPACE_subset_CSPACE_sq` via `CNSPACE_subset_CPrSPACE`.

## Proof architecture

1. **One-register carry propagation for binary matrix powering (`carryAt`, `bitAt`, `bcpCol`)**:
   On a small tree (`|treeFinset σ| < K = 2 ^ (2 * b)`), the `K × K` submatrix `C = ptmTreeSub`
   has entries in `{0, 1, 2}` and row sums `≤ 2`, so `(C ^ (2 ^ d)) i j ≤ 2 ^ (2 ^ d)`. For each
   squaring level `d + 1`, the `r`-th binary convolution column
   `bcpCol C d i j r = ∑ k < K, ∑ a ≤ r, bit_a(C^(2^d) i k) * bit_{r-a}(C^(2^d) k j)`
   is bounded by `K * (lPow + 1) ≤ B * (B + 1) = 2 ^ O(s)`, so propagating a single integer carry
   `carry_{r+1} = (carry_r + col_r) / 2 ≤ K * (lPow + 1)` extracts `bit_p((C ^ (2 ^ (d + 1))) i j)`
   using `O(s)` clean bits per recursion level and `dPow = O(s)` stack levels (`O(s^2)` total clean
   space and zero extra catalytic space).
2. **Unified two-phase outer carry loop (`BCPExtra`, `bcpSolveStep`)**:
   Plugs into the lifted `KMPSExt` general-loop harness (`modes 26..29, 36`) at
   `m = lPow = 2 ^ dPow ≥ K`:
   - **Phase 0 (`outerPhase = false`)**: propagates bit columns of
     `Y = ((C ^ lPow) *ᵥ 1) iStart ≤ 2 ^ lPow` up to bit `lPow`; since
     `Y = 2 ^ lPow ↔ Y.testBit lPow = true`, this certifies full stay
     (and rejects invalid `s'` to `mode 51` with `tBit = false`).
   - **Phase 1 (`outerPhase = true`)**: propagates bit columns of
     `X = ((C ^ lPow) *ᵥ e) iStart ≤ 2 ^ lPow` and tests
     `2 ^ (lPow - 1) < X ↔ X.testBit lPow || (X.testBit (lPow - 1) && ∃ r < lPow - 1, X.testBit r)`,
     exiting to `mode 51` with `tBit = true` and exact decision bit `decide (a ∈ A)` via
     `ptmTreeMatrix_cprspace_iff`.
3. **Compilation into `CSPACE` and Savitch corollary**:
   Combines `reaches_ext_genSLoop`, `stayCount_full_of_valid`, `acceptProb_stay_bounds`,
   `ptmTreeMatrix_cprspace_iff`, and `kmpsExtMachine_mem_CSPACE_sq` to prove
   `CPrSPACE_subset_CSPACE_sq`, and composes with `CNSPACE_subset_CPrSPACE` for
   `CNSPACE_subset_CSPACE_sq`.

## Main results

* `Cslib.Complexity.CPrSPACE_subset_CSPACE_sq`:
  **`CPrSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`** for all `log n ≤ s ≤ c ≤ 2 ^ s`.
* `Cslib.Complexity.CNSPACE_subset_CSPACE_sq`:
  **`CNSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`** for all `log n ≤ s ≤ c ≤ 2 ^ s`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §1.3 & §3.1, Theorems 3 & 6, 2025][KouckyMertzPyneSami2025]
* [A. Borodin, S. Cook, N. Pippenger, *Parallel computation for well-endowed rings and
  space-bounded probabilistic machines*, Inf. Control 58(1–3):113–136,
  1983][BorodinCookPippenger1983]
* [W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*,
  J. Comput. System Sci. 4(2):177–192, 1970][Savitch1970]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Pure `Nat` carry propagation and binary bit-convolution for matrix squaring -/

/-- Carry entering bit position `n` when summing binary column totals `col : ℕ → ℕ`. -/
private def carryAt (col : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => (carryAt col r + col r) / 2

/-- Output bit at position `r` produced by carry propagation on column totals `col`. -/
private def bitAt (col : ℕ → ℕ) (r : ℕ) : Bool :=
  decide ((carryAt col r + col r) % 2 = 1)

private theorem carryAt_le {col : ℕ → ℕ} {M n : ℕ} (hcol : ∀ r < n, col r ≤ M) :
    carryAt col n ≤ M := by
  induction n with
  | zero => exact Nat.zero_le M
  | succ r ih =>
    have h1 := ih fun j hj => hcol j (Nat.lt_succ_of_lt hj)
    have h2 := hcol r (Nat.lt_succ_self r)
    dsimp only [carryAt]
    omega

private theorem sum_bits_lt_two_pow (f : ℕ → Bool) (n : ℕ) :
    ∑ r ∈ Finset.range n, (f r).toNat * 2 ^ r < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hb : (f n).toNat ≤ 1 := by cases f n <;> decide
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    nlinarith

private theorem sum_col_eq (col : ℕ → ℕ) (n : ℕ) :
    ∑ r ∈ Finset.range n, col r * 2 ^ r =
      (∑ r ∈ Finset.range n, (bitAt col r).toNat * 2 ^ r) + carryAt col n * 2 ^ n := by
  induction n with
  | zero => simp [carryAt]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hdm : carryAt col n + col n =
        (bitAt col n).toNat + 2 * carryAt col (n + 1) := by
      dsimp only [bitAt, carryAt]
      have hmod : (carryAt col n + col n) % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases h : (carryAt col n + col n) % 2 <;> simp <;> omega
    calc (∑ r ∈ Finset.range n, (bitAt col r).toNat * 2 ^ r) + carryAt col n * 2 ^ n +
          col n * 2 ^ n
        = (∑ r ∈ Finset.range n, (bitAt col r).toNat * 2 ^ r) +
          (carryAt col n + col n) * 2 ^ n := by ring
      _ = (∑ r ∈ Finset.range n, (bitAt col r).toNat * 2 ^ r) +
          ((bitAt col n).toNat + 2 * carryAt col (n + 1)) * 2 ^ n := by rw [hdm]
      _ = (∑ r ∈ Finset.range n, (bitAt col r).toNat * 2 ^ r) + (bitAt col n).toNat * 2 ^ n +
          carryAt col (n + 1) * 2 ^ (n + 1) := by rw [pow_succ]; ring

private theorem bitAt_eq_testBit {col : ℕ → ℕ} {X N p : ℕ} (hp : p < N)
    (hX : X = ∑ r ∈ Finset.range N, col r * 2 ^ r) :
    bitAt col p = X.testBit p := by
  have hsplit : ∑ r ∈ Finset.range N, col r * 2 ^ r =
      (∑ r ∈ Finset.range (p + 1), col r * 2 ^ r) +
        ∑ j ∈ Finset.range (N - (p + 1)), col (p + 1 + j) * 2 ^ (p + 1 + j) := by
    have hN : p + 1 + (N - (p + 1)) = N := by omega
    conv_lhs => rw [← hN, Finset.sum_range_add]
  have hhi : ∃ Q, ∑ j ∈ Finset.range (N - (p + 1)), col (p + 1 + j) * 2 ^ (p + 1 + j) =
      Q * 2 ^ (p + 1) := by
    refine ⟨∑ j ∈ Finset.range (N - (p + 1)), col (p + 1 + j) * 2 ^ j, ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  obtain ⟨Q, hQ⟩ := hhi
  set lo := ∑ r ∈ Finset.range p, (bitAt col r).toNat * 2 ^ r
  have hlo : lo < 2 ^ p := sum_bits_lt_two_pow (bitAt col) p
  have hdecomp : X = lo + ((bitAt col p).toNat + 2 * (carryAt col (p + 1) + Q)) * 2 ^ p := by
    rw [hX, hsplit, hQ, sum_col_eq col (p + 1), Finset.sum_range_succ, pow_succ]
    ring
  have hdiv : X / 2 ^ p = (bitAt col p).toNat + 2 * (carryAt col (p + 1) + Q) := by
    rw [hdecomp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos p), Nat.div_eq_of_lt hlo, zero_add]
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  cases bitAt col p <;> simp

private theorem eq_sum_testBit {x L : ℕ} (hx : x < 2 ^ L) :
    x = ∑ i ∈ Finset.range L, (x.testBit i).toNat * 2 ^ i := by
  induction L generalizing x with
  | zero =>
    have h0 : x = 0 := by rw [pow_zero] at hx; omega
    subst h0; simp
  | succ L ih =>
    have hdiv : x / 2 < 2 ^ L := by rw [pow_succ] at hx; omega
    have hrec := ih hdiv
    rw [Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range L, (x.testBit (k + 1)).toNat * 2 ^ (k + 1) =
        2 * ∑ k ∈ Finset.range L, ((x / 2).testBit k).toNat * 2 ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.testBit_succ, pow_succ]; ring
    rw [hshift, ← hrec, pow_zero, mul_one, Nat.testBit_zero]
    have hmod : x % 2 < 2 := Nat.mod_lt x (by decide)
    interval_cases h : x % 2 <;> simp <;> omega

private theorem mul_eq_sum_conv {a b L : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    a * b = ∑ r ∈ Finset.range (2 * L),
      (∑ i ∈ Finset.range (r + 1), (a.testBit i && b.testBit (r - i)).toNat) * 2 ^ r := by
  have hzero {x i : ℕ} (hx : x < 2 ^ L) (hi : L ≤ i) : x.testBit i = false :=
    Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) hi))
  have hterm (i j : ℕ) : (a.testBit i && b.testBit j).toNat * 2 ^ (i + j) =
      ((a.testBit i).toNat * 2 ^ i) * ((b.testBit j).toNat * 2 ^ j) := by
    rw [pow_add]
    cases a.testBit i <;> cases b.testBit j <;> simp
  conv_lhs => rw [eq_sum_testBit ha, eq_sum_testBit hb, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
    (t := Finset.range (2 * L)) fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul, show (Finset.range L ×ˢ Finset.range L).filter (fun p => p.1 + p.2 = r) =
      ((Finset.range (r + 1)).filter fun i => i < L ∧ r - i < L).map
        ⟨fun i => (i, r - i), fun _ _ h => congrArg Prod.fst h⟩ by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_map]
    exact ⟨fun ⟨⟨hi, hj⟩, he⟩ => ⟨i, ⟨by omega, hi, by omega⟩,
        Prod.ext rfl (by change r - i = j; omega)⟩,
      fun ⟨a, ⟨_, hi, hj⟩, h⟩ => by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨hi, hj⟩, by omega⟩⟩,
    Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  split_ifs with h
  · exact (hterm i (r - i)).symm.trans (by rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hi))])
  · by_cases hiL : i < L
    · simp [hzero hb (show L ≤ r - i by omega)]
    · simp [hzero ha (Nat.not_lt.mp hiL)]

private theorem matPow_entry_le {K : ℕ} {C : Matrix (Fin K) (Fin K) ℕ}
    (hrow : ∀ u : Fin K, ∑ v : Fin K, C u v ≤ 2) (m : ℕ) (u v : Fin K) :
    (C ^ m) u v ≤ 2 ^ m := by
  have h1 : (C ^ m) u v ≤ ∑ w : Fin K, (C ^ m) u w :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have h2 : ∑ w : Fin K, (C ^ m) u w = (C ^ m *ᵥ fun _ => 1) u := by
    simp [Matrix.mulVec, dotProduct]
  exact h1.trans (h2 ▸ matPow_rowSum_le hrow m u)

/-- Bit-convolution column sum for squaring `C ^ (2 ^ d)` at entry `(i, j)` and bit position `r`. -/
private def bcpCol {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K) (r : ℕ) : ℕ :=
  ∑ k : Fin K, ∑ a ∈ Finset.range (r + 1),
    (((C ^ (2 ^ d)) i k).testBit a && ((C ^ (2 ^ d)) k j).testBit (r - a)).toNat

private theorem bcpCol_le {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K) (r : ℕ) :
    bcpCol C d i j r ≤ K * (r + 1) := by
  unfold bcpCol
  calc ∑ k : Fin K, ∑ a ∈ Finset.range (r + 1),
        (((C ^ (2 ^ d)) i k).testBit a && ((C ^ (2 ^ d)) k j).testBit (r - a)).toNat
      ≤ ∑ _k : Fin K, ∑ _a ∈ Finset.range (r + 1), 1 :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun a _ => by
          cases ((C ^ (2 ^ d)) i k).testBit a <;> cases ((C ^ (2 ^ d)) k j).testBit (r - a) <;>
            decide
    _ = K * (r + 1) := by simp

private theorem bitAt_bcpCol_eq {K : ℕ} {C : Matrix (Fin K) (Fin K) ℕ}
    (hrow : ∀ u : Fin K, ∑ v : Fin K, C u v ≤ 2) (d : ℕ) (i j : Fin K) (p : ℕ) :
    bitAt (bcpCol C d i j) p = ((C ^ (2 ^ (d + 1))) i j).testBit p := by
  let L := max (2 ^ d + 1) (p + 1)
  have hlt (u v : Fin K) : (C ^ (2 ^ d)) u v < 2 ^ L :=
    ((matPow_entry_le hrow (2 ^ d) u v).trans_lt (Nat.pow_lt_pow_right (by decide)
      (Nat.lt_succ_self _))).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  refine bitAt_eq_testBit (N := 2 * L) (by have := le_max_right (2 ^ d + 1) (p + 1); omega) ?_
  rw [show C ^ (2 ^ (d + 1)) = C ^ (2 ^ d) * C ^ (2 ^ d) by rw [← pow_add, pow_succ, mul_two],
    Matrix.mul_apply]
  simp_rw [fun k => mul_eq_sum_conv (hlt i k) (hlt k j)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => by rw [bcpCol, Finset.sum_mul]

/-- Outer bit-column sum at position `r` for `Y = (C ^ (2 ^ d) *ᵥ 1) iStart` (`outerPhase = false`)
and `X = (C ^ (2 ^ d) *ᵥ e) iStart` (`outerPhase = true`). -/
private def bcpOuterCol {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (e : Fin K → ℕ)
    (outerPhase : Bool) (d : ℕ) (iStart : Fin K) (r : ℕ) : ℕ :=
  ∑ j : Fin K,
    if outerPhase then (decide (e j % 2 = 1) && ((C ^ (2 ^ d)) iStart j).testBit r).toNat
    else (((C ^ (2 ^ d)) iStart j).testBit r).toNat

private theorem bcpOuterCol_le {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (e : Fin K → ℕ)
    (outerPhase : Bool) (d : ℕ) (iStart : Fin K) (r : ℕ) :
    bcpOuterCol C e outerPhase d iStart r ≤ K := by
  unfold bcpOuterCol
  calc _ ≤ ∑ _j : Fin K, 1 := Finset.sum_le_sum fun j _ => by
        cases outerPhase <;> cases decide (e j % 2 = 1) <;>
          cases ((C ^ (2 ^ d)) iStart j).testBit r <;> decide
    _ = K := by simp

private theorem bitAt_bcpOuterCol_eq {K : ℕ} {C : Matrix (Fin K) (Fin K) ℕ} {e : Fin K → ℕ}
    (hrow : ∀ u : Fin K, ∑ v : Fin K, C u v ≤ 2) (he01 : ∀ j, e j ≤ 1)
    (outerPhase : Bool) (d : ℕ) (iStart : Fin K) (p : ℕ) :
    bitAt (bcpOuterCol C e outerPhase d iStart) p =
      ((C ^ (2 ^ d) *ᵥ (if outerPhase then e else fun _ => 1)) iStart).testBit p := by
  let L := max (2 ^ d + 1) (p + 1)
  have hL : 2 ^ d + 1 ≤ L := le_max_left _ _
  have hpL : p < L := by have : p + 1 ≤ L := le_max_right _ _; omega
  refine bitAt_eq_testBit hpL ?_
  have hlt (j : Fin K) : (C ^ (2 ^ d)) iStart j < 2 ^ L := by
    have h1 := matPow_entry_le hrow (2 ^ d) iStart j
    have h2 : 2 ^ (2 ^ d) < 2 ^ (2 ^ d + 1) := by
      rw [pow_succ]; have := Nat.two_pow_pos (2 ^ d); omega
    exact (h1.trans_lt h2).trans_le (Nat.pow_le_pow_right (by decide) hL)
  simp only [Matrix.mulVec, dotProduct]
  have hterm (j : Fin K) : (C ^ (2 ^ d)) iStart j * (if outerPhase then e else fun _ => 1) j =
      ∑ r ∈ Finset.range L,
        (if outerPhase then (decide (e j % 2 = 1) && ((C ^ (2 ^ d)) iStart j).testBit r).toNat
         else (((C ^ (2 ^ d)) iStart j).testBit r).toNat) * 2 ^ r := by
    cases outerPhase with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      exact eq_sum_testBit (hlt j)
    | true =>
      simp only [↓reduceIte]
      have hj := he01 j
      interval_cases h : e j
      · simp
      · simp only [mul_one, show 1 % 2 = 1 by decide, decide_true, Bool.true_and]
        exact eq_sum_testBit (hlt j)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [bcpOuterCol, Finset.sum_mul]

private theorem eq_two_pow_iff_testBit {Y m : ℕ} (hY : Y ≤ 2 ^ m) :
    Y = 2 ^ m ↔ Y.testBit m = true := by
  constructor
  · rintro rfl; simp
  · intro ht
    have hge : 2 ^ m ≤ Y := by
      by_contra hlt
      rw [Nat.testBit_eq_false_of_lt (not_le.mp hlt)] at ht
      cases ht
    omega

private theorem two_pow_pred_lt_iff_testBit {X m : ℕ} (hm : 1 ≤ m) (hX : X ≤ 2 ^ m) :
    2 ^ (m - 1) < X ↔
      X.testBit m = true ∨ (X.testBit (m - 1) = true ∧ ∃ r < m - 1, X.testBit r = true) := by
  rw [Cslib.Catalytic.two_pow_lt_iff_testBit (m := m + 1)
    (lt_of_le_of_lt hX (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)))]
  exact or_congr_left ⟨fun ⟨j, hj1, hj2, htb⟩ => (show j = m by omega) ▸ htb,
    fun htb => ⟨m, Nat.lt_succ_self m, by omega, htb⟩⟩

/-! ### Stack frames, extra clean state, and `O(s^2)` encoding length bounds -/

/-- One stack frame of the carry-propagating binary matrix-squaring evaluator. -/
private structure BCPFrame where
  lvl : ℕ
  i : ℕ
  j : ℕ
  p : ℕ
  r : ℕ
  carry : ℕ
  k : ℕ
  a : ℕ
  colSum : ℕ
  stage : Bool

private enc_structure eBCPFrame : BCPFrame where
  lvl : encNat, i : encNat, j : encNat, p : encNat, r : encNat, carry : encNat, k : encNat,
  a : encNat, colSum : encNat, stage : encBool

private def bcpDefaultFrame : BCPFrame :=
  { lvl := 0, i := 0, j := 0, p := 0, r := 0, carry := 0, k := 0, a := 0, colSum := 0,
    stage := false }

/-- Extra clean-tape state for the catalytic BCP solver (`O(s^2)` bits). -/
private structure BCPExtra where
  outerPhase : Bool
  outR : ℕ
  outCarry : ℕ
  outColSum : ℕ
  outJ : ℕ
  seenLo : Bool
  bitHi : Bool
  qryTag : ℕ
  curD : ℕ
  curI : ℕ
  curJ : ℕ
  curP : ℕ
  ret : Bool
  stack : List BCPFrame

private enc_structure eBCPExtra : BCPExtra where
  outerPhase : encBool, outR : encNat, outCarry : encNat, outColSum : encNat, outJ : encNat,
  seenLo : encBool, bitHi : encBool, qryTag : encNat, curD : encNat, curI : encNat,
  curJ : encNat, curP : encNat, ret : encBool, stack : (encList eBCPFrame)

private def bcpInitExtra : BCPExtra :=
  { outerPhase := false, outR := 0, outCarry := 0, outColSum := 0, outJ := 0, seenLo := false,
    bitHi := false, qryTag := 0, curD := 0, curI := 0, curJ := 0, curP := 0, ret := false,
    stack := [] }

/-- Register ceiling on a `BCPFrame`: indices `≤ B`, carry/column sums `≤ B * (B + 1)`. -/
private structure BCPFrame.Bounded (fr : BCPFrame) (B : ℕ) : Prop where
  lvl : fr.lvl ≤ B
  i : fr.i ≤ B
  j : fr.j ≤ B
  p : fr.p ≤ B
  r : fr.r ≤ B
  carry : fr.carry ≤ B * (B + 1)
  k : fr.k ≤ B
  a : fr.a ≤ B
  colSum : fr.colSum ≤ B * (B + 1)

/-- Register and stack-depth bound on `BCPExtra`. -/
private structure BCPExtra.Bounded (ex : BCPExtra) (B Dmax : ℕ) : Prop where
  len : ex.stack.length ≤ Dmax
  mem : ∀ fr ∈ ex.stack, fr.Bounded B
  outR : ex.outR ≤ B
  outCarry : ex.outCarry ≤ B
  outColSum : ex.outColSum ≤ B
  outJ : ex.outJ ≤ B
  qryTag : ex.qryTag ≤ B
  curD : ex.curD ≤ B
  curI : ex.curI ≤ B
  curJ : ex.curJ ≤ B
  curP : ex.curP ≤ B

private theorem bcpInitExtra_bounded (B Dmax : ℕ) : bcpInitExtra.Bounded B Dmax :=
  ⟨Nat.zero_le _, fun _ h => by simp [bcpInitExtra] at h,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

private theorem length_encNat_le_two_mul_of_le_mul_succ {x B : ℕ} (hx : x ≤ B * (B + 1)) :
    (encNat x).length ≤ 2 * (encNat B).length := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  rcases eq_or_ne B 0 with rfl | hB0
  · have h0 : x = 0 := by rw [zero_mul] at hx; omega
    subst h0; simp
  · refine Nat.size_le.mpr ?_
    have hlt : B < 2 ^ B.size := Nat.lt_size_self B
    have hmul : B * (B + 1) < 2 ^ B.size * 2 ^ B.size :=
      Nat.mul_lt_mul_of_lt_of_le hlt (by omega) (Nat.two_pow_pos _)
    rw [← pow_add, ← two_mul] at hmul
    exact hx.trans_lt hmul

private theorem length_eBCPFrame_le {fr : BCPFrame} {B : ℕ} (hB : fr.Bounded B) :
    (eBCPFrame fr).length ≤ 256 * ((encNat B).length + 1) := by
  rcases hB with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have l1 := length_encNat_mono h1
  have l2 := length_encNat_mono h2
  have l3 := length_encNat_mono h3
  have l4 := length_encNat_mono h4
  have l5 := length_encNat_mono h5
  have l6 := length_encNat_le_two_mul_of_le_mul_succ h6
  have l7 := length_encNat_mono h7
  have l8 := length_encNat_mono h8
  have l9 := length_encNat_le_two_mul_of_le_mul_succ h9
  enc_len [eBCPFrame_apply]

private theorem length_encList_bcpFrame_le {l : List BCPFrame} {B : ℕ}
    (hl : ∀ fr ∈ l, fr.Bounded B) :
    (encList eBCPFrame l).length ≤ l.length * (512 * ((encNat B).length + 1) + 2) + 1 := by
  induction l with
  | nil => simp [encList_nil]
  | cons fr rest ih =>
    have hfr := length_eBCPFrame_le (hl fr (List.mem_cons_self ..))
    have hrest := ih fun x hx => hl x (List.mem_cons_of_mem fr hx)
    simp only [encList_cons, List.length_append, List.length_cons, length_delimit]
    nlinarith

private theorem length_bcpState_le {st : KMPSState} {ex : BCPExtra} {B Dmax : ℕ}
    (hB : st.Bounded B) (hEx : ex.Bounded B Dmax) :
    (encProd eKMPSState eBCPExtra (st, ex)).length ≤
      2048 * (Dmax + 1) * ((encNat B).length + 1) + 1024 := by
  rcases hEx with ⟨hlen, hstk, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hk := length_eKMPSState_le hB
  have hs := length_encList_bcpFrame_le hstk
  have hs' : (encList eBCPFrame ex.stack).length ≤
      Dmax * (512 * ((encNat B).length + 1) + 2) + 1 :=
    hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
  have l1 := length_encNat_mono h1
  have l2 := length_encNat_mono h2
  have l3 := length_encNat_mono h3
  have l4 := length_encNat_mono h4
  have l5 := length_encNat_mono h5
  have l6 := length_encNat_mono h6
  have l7 := length_encNat_mono h7
  have l8 := length_encNat_mono h8
  have l9 := length_encNat_mono h9
  have hexLen : (eBCPExtra ex).length ≤
      2 * (encList eBCPFrame ex.stack).length + 256 * ((encNat B).length + 1) + 400 := by
    enc_len [eBCPExtra_apply]
  have hprod : (encProd eKMPSState eBCPExtra (st, ex)).length =
      2 * (eKMPSState st).length + 1 + (eBCPExtra ex).length :=
    length_encProd eKMPSState eBCPExtra (st, ex)
  nlinarith

/-! ### Carry-propagating BCP solver transition (`modes 26..29, 36`) -/

/-- One solver transition of the catalytic BCP evaluator on aligned `modes 26..29, 36`:
- `mode 36`: initialize `BCPExtra` and enter outer loop (`mode 26`).
- `mode 26`: outer carry loop over `outR = 0..lPow`, `outJ = 0..K` in Phase 0 (`Y` stay check)
  and Phase 1 (`X` accept check).
- `mode 28`: `matPowBit curD curI curJ curP` call dispatch (base `curD = 0` queries `C[i, j]` via
  `mode 18` when `curP < 2`; recursive `curD = l + 1` pushes a `BCPFrame` and calls `(l, i, 0, 0)`).
- `mode 27`: receives `st.query.val` from `reaches_ext_queryEntry` (`qryTag = 0` base entry bit,
  `qryTag = 1` outer `e[outJ]` filter).
- `mode 29`: `matPowBit` return handler (updates outer accumulator when `stack = []`, else
  advances `(stage, a, k, r)` or pops the completed frame with `ret := bit`). -/
private def bcpSolveStep (x : StepInput (KMPSState × BCPExtra)) :
    StepAction (KMPSState × BCPExtra) :=
  let st := x.state.1
  let ex := x.state.2
  let K := st.params.kThr
  let L := st.params.lPow
  let go (st' : KMPSState) (ex' : BCPExtra) : StepAction (KMPSState × BCPExtra) :=
    .cont (st', ex') .stay false .stay
  if st.head.mode = 36 then
    go { st with head := { st.head with mode := 26 } } bcpInitExtra
  else if st.head.mode = 26 then
    if ex.outJ < K then
      if !ex.outerPhase then
        go { st with head := { st.head with mode := 28 } }
          { ex with
            stack := [], curD := st.params.dPow, curI := st.stream.iStart, curJ := ex.outJ,
            curP := ex.outR, ret := false }
      else
        go { st with
          head := { st.head with mode := 18 },
          query := { st.query with u := ex.outJ, v := K } } { ex with qryTag := 1 }
    else
      let tot := ex.outCarry + ex.outColSum
      let bit := decide (tot % 2 = 1)
      if ex.outR < L then
        let seen' := ex.seenLo || (decide (ex.outR + 1 < L) && bit)
        let hi' := if ex.outR + 1 = L then bit else ex.bitHi
        go st { ex with
          outR := ex.outR + 1, outCarry := tot / 2, outColSum := 0, outJ := 0,
          seenLo := seen', bitHi := hi' }
      else if !ex.outerPhase then
        if bit then
          go st { ex with
            outerPhase := true, outR := 0, outCarry := 0, outColSum := 0, outJ := 0,
            seenLo := false, bitHi := false }
        else
          go { st with
            head := { st.head with mode := 51 },
            comp := { st.comp with ans := false },
            stream := { st.stream with tBit := false } } bcpInitExtra
      else
        go { st with
          head := { st.head with mode := 51 },
          comp := { st.comp with ans := bit || (ex.bitHi && ex.seenLo) },
          stream := { st.stream with tBit := true } } bcpInitExtra
  else if st.head.mode = 27 then
    if ex.qryTag = 0 then
      let b := if ex.curP = 0 then decide (st.query.val % 2 = 1) else decide (st.query.val / 2 = 1)
      go { st with head := { st.head with mode := 29 } } { ex with ret := b }
    else
      if st.query.val % 2 = 1 then
        go { st with head := { st.head with mode := 28 } }
          { ex with
            stack := [], curD := st.params.dPow, curI := st.stream.iStart, curJ := ex.outJ,
            curP := ex.outR, ret := false }
      else
        go { st with head := { st.head with mode := 26 } } { ex with outJ := ex.outJ + 1 }
  else if st.head.mode = 28 then
    if ex.curD = 0 then
      if ex.curP < 2 then
        go { st with
          head := { st.head with mode := 18 },
          query := { st.query with u := ex.curI, v := ex.curJ } } { ex with qryTag := 0 }
      else
        go { st with head := { st.head with mode := 29 } } { ex with ret := false }
    else
      let l := ex.curD - 1
      let fr : BCPFrame :=
        { lvl := l, i := ex.curI, j := ex.curJ, p := ex.curP, r := 0, carry := 0, k := 0, a := 0,
          colSum := 0, stage := false }
      go st { ex with stack := fr :: ex.stack, curD := l, curJ := 0, curP := 0 }
  else
    if ex.stack.isEmpty then
      go { st with head := { st.head with mode := 26 } }
        { ex with outColSum := ex.outColSum + ex.ret.toNat, outJ := ex.outJ + 1 }
    else
      let fr := ex.stack.headD bcpDefaultFrame
      let rest := ex.stack.tail
      if !fr.stage && ex.ret then
        go { st with head := { st.head with mode := 28 } }
          { ex with
            stack := { fr with stage := true } :: rest,
            curD := fr.lvl, curI := fr.k, curJ := fr.j, curP := fr.r - fr.a }
      else
        let cs' := fr.colSum + (if fr.stage && ex.ret then 1 else 0)
        if fr.a < fr.r then
          go { st with head := { st.head with mode := 28 } }
            { ex with
              stack := { fr with a := fr.a + 1, colSum := cs', stage := false } :: rest,
              curD := fr.lvl, curI := fr.i, curJ := fr.k, curP := fr.a + 1 }
        else if fr.k + 1 < K then
          go { st with head := { st.head with mode := 28 } }
            { ex with
              stack := { fr with k := fr.k + 1, a := 0, colSum := cs', stage := false } :: rest,
              curD := fr.lvl, curI := fr.i, curJ := fr.k + 1, curP := 0 }
        else
          let tot := fr.carry + cs'
          let bit := decide (tot % 2 = 1)
          if fr.r < fr.p then
            go { st with head := { st.head with mode := 28 } }
              { ex with
                stack := { fr with
                  r := fr.r + 1, carry := tot / 2, k := 0, a := 0,
                  colSum := 0, stage := false } :: rest,
                curD := fr.lvl, curI := fr.i, curJ := 0, curP := 0 }
          else
            go st { ex with stack := rest, ret := bit }

private theorem bcpSolveStep_inSpace :
    ComputableInSpaceWithOutput bcpSolveStep
      (encStepInput (encProd eKMPSState eBCPExtra))
      (encStepAction (encProd eKMPSState eBCPExtra))
      fun x => (encStepInput (encProd eKMPSState eBCPExtra) x).length := by
  have h1 := computableInSpace_kmpsExt_fst eBCPExtra
  have h2 := computableInSpace_kmpsExt_snd eBCPExtra
  have hcont := @computableInSpace_kmpsExt_cont _ eBCPExtra
  space [bcpSolveStep, bcpInitExtra, bcpDefaultFrame]

/-! ### Reachability proofs for `bcpSolveStep` -/

/-- Shared context for BCP solver proofs on a fixed small tree at candidate window `s'`. -/
private structure BCPCtx {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w cat : List Bool) (s' c B L Dmax cTot : ℕ) (p : KMPSParams) (actOff : ℕ) : Prop where
  hlenCat : cat.length = cTot
  hp : KMPSCoreParamsOk M eS w s' c p B
  hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice cat actOff c)).card < p.kThr
  hoffB : actOff + c ≤ B
  hoffC : actOff + c ≤ cTot
  hDmax : p.dPow ≤ Dmax
  hlPow_eq : p.lPow = 2 ^ p.dPow
  hlPow_le_B : p.lPow ≤ B
  hL : 2048 * (Dmax + 1) * ((encNat B).length + 1) + 1024 ≤ L

private theorem BCPCtx.enc_le {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    {st : KMPSState} {ex : BCPExtra} (hB : st.Bounded B) (hEx : ex.Bounded B Dmax) :
    (encProd eKMPSState eBCPExtra (st, ex)).length ≤ L :=
  (length_bcpState_le hB hEx).trans ctx.hL

private theorem bcp_step {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    {st : KMPSState} (st' : KMPSState) {ex : BCPExtra} (ex' : BCPExtra)
    {hin : st.head.inPos < w.length + 2}
    (hsol : isKMPSExtSolverMode st = true)
    (hstep : bcpSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
      catalyticTape cat (st.head.catPos : ℤ)⟩ = .cont (st', ex') .stay false .stay)
    (hB : st.Bounded B) (hEx : ex.Bounded B Dmax) (hcp : st.head.catPos ≤ cTot)
    (hinEq : st'.head.inPos = st.head.inPos := by rfl)
    (hcatEq : st'.head.catPos = st.head.catPos := by rfl) :
    KMPSExtReaches eBCPExtra
      (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
      w L cTot (extCfg w st ex hin cat) (extCfg w st' ex' (hinEq ▸ hin) cat) :=
  KMPSExtReaches.singleSolver hsol hstep (ctx.enc_le hB hEx) hcp hinEq hcatEq

private theorem BCPExtra.Bounded.pushFrame {ex : BCPExtra} {B Dmax : ℕ}
    (hEx : ex.Bounded B Dmax) {fr : BCPFrame} {rest : List BCPFrame}
    (hlen : rest.length + 1 ≤ Dmax) (hfr : fr.Bounded B) (hrest : ∀ f ∈ rest, f.Bounded B)
    {cd ci cj cp : ℕ} (hcd : cd ≤ B) (hci : ci ≤ B) (hcj : cj ≤ B) (hcp : cp ≤ B) :
    ({ ex with stack := fr :: rest, curD := cd, curI := ci, curJ := cj, curP := cp } :
      BCPExtra).Bounded B Dmax :=
  { hEx with
    len := by simpa using hlen
    mem := fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact hfr
      · exact hrest f hm
    curD := hcd, curI := hci, curJ := hcj, curP := hcp }

private theorem ptmTreeAcceptVec_le_one {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s' c : ℕ) (τFn : Fin c → Bool) (K : ℕ) (j : Fin K) :
    ptmTreeAcceptVec M eS w s' c τFn K j ≤ 1 := by
  dsimp only [ptmTreeAcceptVec, ptmTreeMatrix]
  simp only [Matrix.of_apply, Fin.val_castSucc, j.isLt, ↓reduceIte, Fin.val_last, lt_irrefl]
  cases rankVertex (ptmForest M eS w s' c) τFn j.val with
  | none => exact Nat.zero_le 1
  | some x =>
    dsimp only
    cases x.1 with
    | none => exact Nat.zero_le 1
    | some _ => dsimp only; split_ifs <;> decide

/-- Single product-bit summand `(((C^(2^d)) i k).testBit a && ((C^(2^d)) k j).testBit (r - a))`. -/
private def bcpBitProd {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (k : Fin K) (a : ℕ) : ℕ :=
  (((C ^ (2 ^ d)) i k).testBit a && ((C ^ (2 ^ d)) k j).testBit (r - a)).toNat

/-- Partial column sum inside `bcpCol C d i j r` strictly before `(kIdx, aIdx)`. -/
private def bcpColPart {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (kIdx : Fin K) (aIdx : ℕ) : ℕ :=
  (∑ k' : Fin K,
      if k'.val < kIdx.val then ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r k' a' else 0) +
    ∑ a' ∈ Finset.range aIdx, bcpBitProd C d i j r kIdx a'

private theorem bcpColPart_succ_a {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (kIdx : Fin K) (aIdx : ℕ) :
    bcpColPart C d i j r kIdx (aIdx + 1) =
      bcpColPart C d i j r kIdx aIdx + bcpBitProd C d i j r kIdx aIdx := by
  simp [bcpColPart, Finset.sum_range_succ, add_assoc]

private theorem bcpColPart_succ_k {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (kIdx : Fin K) (hk1 : kIdx.val + 1 < K) :
    bcpColPart C d i j r ⟨kIdx.val + 1, hk1⟩ 0 =
      bcpColPart C d i j r kIdx r + bcpBitProd C d i j r kIdx r := by
  simp only [bcpColPart, Finset.range_zero, Finset.sum_empty, add_zero, add_assoc,
    ← Finset.sum_range_succ]
  simpa [Finset.sum_filter] using Fin.sum_filter_val_lt_succ kIdx.isLt (fun _ => True)
    (fun k' => ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r k' a')

private theorem bcpColPart_last {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (kIdx : Fin K) (hlast : kIdx.val + 1 = K) :
    bcpColPart C d i j r kIdx r + bcpBitProd C d i j r kIdx r = bcpCol C d i j r := by
  simp only [bcpColPart, bcpCol, add_assoc, ← Finset.sum_range_succ]
  have h := (Fin.sum_filter_val_lt_succ kIdx.isLt (fun _ => True)
    (fun k' => ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r k' a')).symm
  simp only [Finset.sum_filter, and_true, ↓reduceIte] at h
  rw [h]
  exact Finset.sum_congr rfl fun k' _ => by simp [hlast, k'.isLt, bcpBitProd]

private theorem bcpColPart_le {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (kIdx : Fin K) {aIdx : ℕ} (ha : aIdx ≤ r) :
    bcpColPart C d i j r kIdx aIdx + bcpBitProd C d i j r kIdx aIdx ≤ bcpCol C d i j r := by
  simp only [bcpColPart, bcpCol, bcpBitProd, add_assoc, ← Finset.sum_range_succ]
  have hsubA : ∑ a' ∈ Finset.range (aIdx + 1), bcpBitProd C d i j r kIdx a' ≤
      ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r kIdx a' :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  calc _ ≤ (∑ k' : Fin K, if k'.val < kIdx.val then
          ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r k' a' else 0) +
        ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r kIdx a' := Nat.add_le_add_left hsubA _
    _ = ∑ k' : Fin K, if k'.val < kIdx.val + 1 then
          ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r k' a' else 0 := by
        simpa [Finset.sum_filter] using (Fin.sum_filter_val_lt_succ kIdx.isLt (fun _ => True)
          (fun k' => ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r k' a')).symm
    _ ≤ _ := Finset.sum_le_sum fun k' _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]

/-- Preservation of all seven outer-loop registers across a recursive `matPowBit` call. -/
private structure BCPOuterEq (ex1 ex2 : BCPExtra) : Prop where
  outerPhase : ex1.outerPhase = ex2.outerPhase
  outR : ex1.outR = ex2.outR
  outCarry : ex1.outCarry = ex2.outCarry
  outColSum : ex1.outColSum = ex2.outColSum
  outJ : ex1.outJ = ex2.outJ
  seenLo : ex1.seenLo = ex2.seenLo
  bitHi : ex1.bitHi = ex2.bitHi

private theorem BCPOuterEq.refl (ex : BCPExtra) : BCPOuterEq ex ex :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem BCPOuterEq.trans {a b c : BCPExtra} (h1 : BCPOuterEq a b) (h2 : BCPOuterEq b c) :
    BCPOuterEq a c :=
  ⟨h1.outerPhase.trans h2.outerPhase, h1.outR.trans h2.outR, h1.outCarry.trans h2.outCarry,
    h1.outColSum.trans h2.outColSum, h1.outJ.trans h2.outJ, h1.seenLo.trans h2.seenLo,
    h1.bitHi.trans h2.bitHi⟩

/-- Bundled aligned-solver preconditions for `bcpSolveStep` at `mode = m`. -/
private structure BCPAligned {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (_ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) (m : ℕ)
    (st : KMPSState) (ex : BCPExtra) : Prop where
  hp : st.params = p
  hoff : st.comp.actOff = actOff
  hm : st.head.mode = m
  hi : st.head.inPos = st.head.tgtIn
  hc : st.head.catPos = st.head.tgtCat
  hcp : st.head.catPos ≤ cTot
  hB : st.Bounded B
  hEx : ex.Bounded B Dmax

/-- Bundled reachability from `(st, ex)` to aligned `mode = m` satisfying `P ex'`. -/
private def BCPReach {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (_ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) (m : ℕ)
    (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2)
    (P : BCPExtra → Prop) : Prop :=
  ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
    (ex' : BCPExtra),
    cat' ≤ cTot ∧ P ex' ∧ ex'.Bounded B Dmax ∧
    KMPSExtReaches eBCPExtra
      (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
      w L cTot (extCfg w st ex hin cat)
      (extCfg w (st.atMode m in' cat' q' tr') ex' hin' cat) ∧
    (st.atMode m in' cat' q' tr').Bounded B

private theorem BCPReach.refl {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot m : ℕ} {p : KMPSParams} {actOff : ℕ}
    {ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff}
    {st : KMPSState} {ex : BCPExtra} {hin : st.head.inPos < w.length + 2} {P : BCPExtra → Prop}
    (hal : BCPAligned ctx m st ex) (hP : P ex) : BCPReach ctx m st ex hin P := by
  have hstEq := st.with_head_eq_self hal.hm hal.hi hal.hc
  refine ⟨st.head.inPos, st.head.catPos, st.query, st.tour, hin, ex, hal.hcp, hP, hal.hEx, ?_,
    hstEq.symm ▸ hal.hB⟩
  rw [extCfg_congr_state hstEq ex hin hin cat]
  exact KMPSExtReaches.refl (Nat.cast_nonneg _) (Int.ofNat_le.mpr hal.hcp)

private theorem BCPReach.bind {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot m₀ m₁ m₂ : ℕ} {p : KMPSParams} {actOff : ℕ}
    {ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff}
    {st : KMPSState} {ex : BCPExtra} {hin : st.head.inPos < w.length + 2}
    {P Q : BCPExtra → Prop} (hal : BCPAligned ctx m₀ st ex) (h1 : BCPReach ctx m₁ st ex hin P)
    (h2 : ∀ (in1 cat1 : ℕ) (q1 : KMPSQuery) (tr1 : KMPSTour) (hin1 : in1 < w.length + 2)
      (ex1 : BCPExtra), P ex1 → BCPAligned ctx m₁ (st.atMode m₁ in1 cat1 q1 tr1) ex1 →
      BCPReach ctx m₂ (st.atMode m₁ in1 cat1 q1 tr1) ex1 hin1 Q) :
    BCPReach ctx m₂ st ex hin Q := by
  obtain ⟨in1, cat1, q1, tr1, hin1, ex1, hcat1, hP1, hEx1, hr1, hB1⟩ := h1
  obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, hQ2, hEx2, hr2, hB2⟩ :=
    h2 in1 cat1 q1 tr1 hin1 ex1 hP1 ⟨hal.hp, hal.hoff, rfl, rfl, rfl, hcat1, hB1, hEx1⟩
  exact ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, hQ2, hEx2,
    hr1.trans (by simpa [KMPSState.atMode] using hr2), by simpa [KMPSState.atMode] using hB2⟩

/-- Bundled reachability from `(st, ex)` to aligned `mode = m`, preserving outer registers and
satisfying `P ex'`. -/
private def BCPToMode {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (_ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) (m : ℕ)
    (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2)
    (P : BCPExtra → Prop) : Prop :=
  ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
    (ex' : BCPExtra),
    cat' ≤ cTot ∧ BCPOuterEq ex' ex ∧ P ex' ∧ ex'.Bounded B Dmax ∧
    KMPSExtReaches eBCPExtra
      (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
      w L cTot (extCfg w st ex hin cat)
      (extCfg w (st.atMode m in' cat' q' tr') ex' hin' cat) ∧
    (st.atMode m in' cat' q' tr').Bounded B

private theorem BCPToMode.bind {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot m₀ m₁ m₂ : ℕ} {p : KMPSParams} {actOff : ℕ}
    {ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff}
    {st : KMPSState} {ex : BCPExtra} {hin : st.head.inPos < w.length + 2}
    {P Q : BCPExtra → Prop} (hal : BCPAligned ctx m₀ st ex)
    (h1 : BCPToMode ctx m₁ st ex hin P)
    (h2 : ∀ (in1 cat1 : ℕ) (q1 : KMPSQuery) (tr1 : KMPSTour) (hin1 : in1 < w.length + 2)
      (ex1 : BCPExtra), P ex1 → BCPOuterEq ex1 ex →
      BCPAligned ctx m₁ (st.atMode m₁ in1 cat1 q1 tr1) ex1 →
      BCPToMode ctx m₂ (st.atMode m₁ in1 cat1 q1 tr1) ex1 hin1 Q) :
    BCPToMode ctx m₂ st ex hin Q := by
  obtain ⟨in1, cat1, q1, tr1, hin1, ex1, hcat1, ho1, hP1, hEx1, hr1, hB1⟩ := h1
  obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, ho2, hQ2, hEx2, hr2, hB2⟩ :=
    h2 in1 cat1 q1 tr1 hin1 ex1 hP1 ho1
      ⟨hal.hp, hal.hoff, rfl, rfl, rfl, hcat1, hB1, hEx1⟩
  exact ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, ho2.trans ho1, hQ2, hEx2,
    hr1.trans (by simpa [KMPSState.atMode] using hr2), by simpa [KMPSState.atMode] using hB2⟩

private theorem BCPToMode.stepThen {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot m₀ m₁ m₂ : ℕ} {p : KMPSParams} {actOff : ℕ}
    {ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff}
    {st : KMPSState} {ex ex' : BCPExtra} {hin : st.head.inPos < w.length + 2}
    {Q : BCPExtra → Prop} (hal : BCPAligned ctx m₀ st ex)
    (hsol : isKMPSExtSolverMode st = true)
    (hstep : bcpSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
      catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont ({ st with head := { st.head with mode := m₁ } }, ex') .stay false .stay)
    (ho : BCPOuterEq ex' ex)
    (hrest : BCPToMode ctx m₂ { st with head := { st.head with mode := m₁ } } ex' hin Q) :
    BCPToMode ctx m₂ st ex hin Q := by
  obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, ho2, hQ2, hEx2, hr2, hB2⟩ := hrest
  exact ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, ho2.trans ho, hQ2, hEx2,
    (bcp_step ctx _ ex' hsol hstep hal.hB hal.hEx hal.hcp).trans
      (by simpa [KMPSState.atMode] using hr2),
    by simpa [KMPSState.atMode] using hB2⟩

/-- Recursive evaluator specification at squaring depth `d`: from aligned `mode 28`, reaches aligned
`mode 29` with `exOut.ret = ((C ^ (2 ^ d)) i j).testBit bitP`, restoring `stack` and outer state. -/
private def BCPEvalSpec {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) (d : ℕ) : Prop :=
  ∀ (i j : Fin p.kThr) (bitP : ℕ) (st : KMPSState) (ex : BCPExtra)
    (hin : st.head.inPos < w.length + 2),
    d + ex.stack.length ≤ Dmax → bitP ≤ p.lPow → BCPAligned ctx 28 st ex →
    ex.curD = d → ex.curI = i.val → ex.curJ = j.val → ex.curP = bitP →
    BCPToMode ctx 29 st ex hin fun exOut =>
      exOut.stack = ex.stack ∧
      exOut.ret = ((ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr ^ (2 ^ d)) i j).testBit
        bitP

private theorem bcpEval_zero {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) :
    BCPEvalSpec ctx 0 := by
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  have h64 := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have hrow := ptmTreeSub_rowSum_le_two M eS w s' c (catSlice cat actOff c) p.kThr
  intro i j bitP st ex hin _ _ hal hcd hci hcj hcpE
  have hsol28 : isKMPSExtSolverMode st = true := by
    simp [isKMPSExtSolverMode, hal.hi, hal.hc, hal.hm]
  have hC_le2 : C i j ≤ 2 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hrow i)
  by_cases hlt2 : bitP < 2
  · let st18 : KMPSState :=
      { st with
        head := { st.head with mode := 18 }, query := { st.query with u := i.val, v := j.val } }
    let ex18 : BCPExtra := { ex with qryTag := 0 }
    have hEx18 : ex18.Bounded B Dmax := { hal.hEx with qryTag := Nat.zero_le _ }
    obtain ⟨_, _, hq3, hq4, hq5, hq6⟩ := hal.hB.query_le
    obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrQ, hB27⟩ :=
      reaches_ext_querySub (D_c := kmpsGenCatFactor k (Fintype.card State))
        (initEx := bcpInitExtra) (encEx := eBCPExtra) (solveStep := bcpSolveStep)
        st18 ex18 i j ctx.hlenCat ctx.hp hal.hp hal.hoff rfl rfl rfl ctx.hsmall ctx.hoffB ctx.hoffC
        ((hal.hB.with_head_mode (by omega)).with_query (i.isLt.le.trans hKB) (j.isLt.le.trans hKB)
          hq3 hq4 hq5 hq6) (fun _ hB' => ctx.enc_le hB' hEx18) hin (hal.hi ▸ hin) hal.hcp
        (hal.hc ▸ hal.hcp)
    let bBit := if bitP = 0 then decide (q27.val % 2 = 1) else decide (q27.val / 2 = 1)
    have hbitEq : bBit = ((C ^ 1) i j).testBit bitP := by
      simp only [pow_one, bBit, hval27]
      change (if bitP = 0 then decide (C i j % 2 = 1) else decide (C i j / 2 = 1)) =
        (C i j).testBit bitP
      interval_cases bitP <;> interval_cases h : C i j <;> decide
    let st27 := st18.atMode 27 in27 cat27 q27 tr27
    exact ⟨in27, cat27, q27, tr27, hin27, { ex18 with ret := bBit }, hcat27,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, hbitEq⟩, { hEx18 with },
      ((bcp_step ctx st18 ex18 hsol28
        (by simp [bcpSolveStep, hal.hm, hcd, hlt2, hci, hcj, hcpE, st18, ex18])
        hal.hB hal.hEx hal.hcp).trans hrQ).trans
        (bcp_step ctx (st := st27) (st.atMode 29 in27 cat27 q27 tr27)
          (ex := ex18) { ex18 with ret := bBit } (by simp [isKMPSExtSolverMode, st27])
          (by simp [bcpSolveStep, st27, st18, ex18, hcpE, bBit, KMPSState.atMode]) hB27 hEx18
          hcat27),
      by simpa [KMPSState.atMode, st27, st18] using hB27.with_head_mode (by omega)⟩
  · have hfalse : false = ((C ^ 1) i j).testBit bitP := by
      rw [pow_one, Nat.testBit_eq_false_of_lt]
      have h4 : 4 ≤ 2 ^ bitP :=
        (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    exact ⟨st.head.inPos, st.head.catPos, st.query, st.tour, hin, { ex with ret := false }, hal.hcp,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, hfalse⟩, { hal.hEx with },
      bcp_step ctx (st.atMode 29 st.head.inPos st.head.catPos st.query st.tour)
        { ex with ret := false } hsol28
        (by
          rw [st.with_head_same 29 hal.hi hal.hc]
          simp [bcpSolveStep, hal.hm, hcd, hlt2, hcpE])
        hal.hB hal.hEx hal.hcp,
      by
        rw [st.with_head_same 29 hal.hi hal.hc]
        exact hal.hB.with_head_mode (by omega)⟩

/-- Evaluate one product-bit pair `(kIdx, aIdx)` inside frame `fr` (`stage = false`),
short-circuiting when the first bit is `false` and otherwise querying the second bit with
`stage = true`. -/
private theorem bcpEval_pair {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) {d : ℕ} (ih : BCPEvalSpec ctx d)
    (i j kIdx : Fin p.kThr) {r aIdx : ℕ} (har : aIdx ≤ r) (hrL : r ≤ p.lPow)
    {fr : BCPFrame} {rest : List BCPFrame}
    (hfr_lvl : fr.lvl = d) (hfr_j : fr.j = j.val) (hfr_r : fr.r = r)
    (hfr_k : fr.k = kIdx.val) (hfr_a : fr.a = aIdx) (hfr_st : fr.stage = false)
    (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2)
    (hdep : d + rest.length + 1 ≤ Dmax) (hal : BCPAligned ctx 28 st ex)
    (hstk : ex.stack = fr :: rest)
    (hcd : ex.curD = d) (hci : ex.curI = i.val) (hcj : ex.curJ = kIdx.val) (hcpE : ex.curP = aIdx) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    BCPToMode ctx 29 st ex hin fun ex' =>
      ∃ stF retF : Bool, ex'.stack = { fr with stage := stF } :: rest ∧ ex'.ret = retF ∧
        ¬ (!stF && retF) ∧ (if stF && retF then 1 else 0) = bcpBitProd C d i j r kIdx aIdx := by
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  have h64 := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  refine (ih i kIdx aIdx st ex hin (by rw [hstk]; simp; omega) (by omega) hal hcd hci hcj hcpE).bind
    hal fun inA catA qA trA hinA exA ⟨hstkA, hretA⟩ _ halA => ?_
  cases hbitA : ((C ^ (2 ^ d)) i kIdx).testBit aIdx with
  | false =>
    have hfrEq : { fr with stage := false } = fr := by
      cases fr
      dsimp only at hfr_st
      subst hfr_st
      rfl
    exact ⟨inA, catA, qA, trA, hinA, exA, halA.hcp, .refl _,
      ⟨false, false, by rw [hfrEq, hstkA, hstk], hbitA ▸ hretA, by decide,
        by simp [bcpBitProd, C, hbitA]⟩, halA.hEx,
      by simpa [KMPSState.atMode] using
        KMPSExtReaches.refl (Nat.cast_nonneg _) (Int.ofNat_le.mpr halA.hcp),
      by simpa [KMPSState.atMode] using halA.hB⟩
  | true =>
    let exB0 : BCPExtra :=
      { exA with
        stack := { fr with stage := true } :: rest,
        curD := d, curI := kIdx.val, curJ := j.val, curP := r - aIdx }
    have hfrB := hal.hEx.mem fr (hstk ▸ List.mem_cons_self ..)
    have hExB0 : exB0.Bounded B Dmax :=
      halA.hEx.pushFrame (fr := { fr with stage := true }) (by omega)
        ⟨hfrB.lvl, hfrB.i, hfrB.j, hfrB.p, hfrB.r, hfrB.carry, hfrB.k, hfrB.a, hfrB.colSum⟩
        (fun f hf => hal.hEx.mem f (hstk ▸ List.mem_cons_of_mem fr hf))
        (hfr_lvl ▸ hfrB.lvl) (kIdx.isLt.le.trans hKB) (j.isLt.le.trans hKB)
        ((Nat.sub_le r aIdx).trans (hrL.trans ctx.hlPow_le_B))
    refine BCPToMode.stepThen halA (m₁ := 28) (ex' := exB0) (by simp [isKMPSExtSolverMode])
      (by simp [bcpSolveStep, exB0, hstkA, hstk, hbitA ▸ hretA, hfr_lvl, hfr_j, hfr_r, hfr_k,
        hfr_a, hfr_st, KMPSState.atMode]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    obtain ⟨inB, catB, qB, trB, hinB, exB, hcatB, hoB, ⟨hstkB, hretB⟩, hExB, hrB, hBB⟩ :=
      ih kIdx j (r - aIdx) (st.atMode 28 inA catA qA trA) exB0 hinA (by simp [exB0]; omega)
        (by omega)
        ⟨hal.hp, hal.hoff, rfl, rfl, rfl, halA.hcp, halA.hB.with_head_mode (by omega), hExB0⟩
        rfl rfl rfl rfl
    exact ⟨inB, catB, qB, trB, hinB, exB, hcatB, hoB,
      ⟨true, _, by simpa [exB0] using hstkB, hretB, by simp,
        by
          dsimp only [bcpBitProd, C]
          rw [hbitA]
          cases ((C ^ 2 ^ d) kIdx j).testBit (r - aIdx) <;> rfl⟩,
      hExB, hrB, hBB⟩

/-- Run the inner `a = aIdx..r` loop for fixed `(r, kIdx)`, stopping at aligned `mode 29` right
after evaluating `(kIdx, r)`. -/
private theorem bcpEval_aLoop {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) {d : ℕ} (ih : BCPEvalSpec ctx d)
    (i j kIdx : Fin p.kThr) {r : ℕ} (hrL : r ≤ p.lPow)
    {frBase : BCPFrame} {rest : List BCPFrame}
    (hfr_lvl : frBase.lvl = d) (hfr_i : frBase.i = i.val) (hfr_j : frBase.j = j.val)
    (hfr_r : frBase.r = r) (hfr_k : frBase.k = kIdx.val)
    (hdep : d + rest.length + 1 ≤ Dmax) (hrestB : ∀ f ∈ rest, f.Bounded B) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    ∀ (remA aIdx : ℕ), aIdx + remA = r →
      ∀ (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2),
        BCPAligned ctx 28 st ex →
        ex.stack = { frBase with
          a := aIdx, colSum := bcpColPart C d i j r kIdx aIdx, stage := false } :: rest →
        ex.curD = d → ex.curI = i.val → ex.curJ = kIdx.val → ex.curP = aIdx →
        BCPToMode ctx 29 st ex hin fun ex' =>
          ∃ stF retF : Bool,
            ex'.stack = { frBase with
              a := r, colSum := bcpColPart C d i j r kIdx r, stage := stF } :: rest ∧
            ex'.ret = retF ∧ ¬ (!stF && retF) ∧
            bcpColPart C d i j r kIdx r + (if stF && retF then 1 else 0) =
              bcpColPart C d i j r kIdx r + bcpBitProd C d i j r kIdx r := by
  intro C
  have h64 := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have hcolB : bcpCol C d i j r ≤ B * (B + 1) :=
    (bcpCol_le C d i j r).trans (Nat.mul_le_mul hKB (by have := ctx.hlPow_le_B; omega))
  intro remA
  induction remA with
  | zero =>
    intro aIdx haEq st ex hin hal hstk hcd hci hcj hcpE
    obtain rfl : r = aIdx := by omega
    obtain ⟨in', cat', q', tr', hin', ex', hcat', ho', ⟨stF, retF, h1, h2, h3, h4⟩, hEx', hr',
      hB'⟩ :=
      bcpEval_pair ctx ih i j kIdx le_rfl hrL
        (fr := { frBase with a := r, colSum := bcpColPart C d i j r kIdx r, stage := false })
        hfr_lvl hfr_j hfr_r hfr_k rfl rfl st ex hin hdep hal hstk hcd hci hcj hcpE
    exact ⟨in', cat', q', tr', hin', ex', hcat', ho',
      ⟨stF, retF, h1, h2, h3, congrArg (bcpColPart C d i j r kIdx r + ·) h4⟩, hEx', hr', hB'⟩
  | succ remA ihA =>
    intro aIdx haEq st ex hin hal hstk hcd hci hcj hcpE
    have haLt : aIdx < r := by omega
    refine (bcpEval_pair ctx ih i j kIdx haLt.le hrL
      (fr := { frBase with a := aIdx, colSum := bcpColPart C d i j r kIdx aIdx, stage := false })
      hfr_lvl hfr_j hfr_r hfr_k rfl rfl st ex hin hdep hal hstk hcd hci hcj hcpE).bind hal
      fun in1 cat1 q1 tr1 hin1 ex1 ⟨stF, retF, hstk1, hret1, hnotB, hbit⟩ _ hal1 => ?_
    let frN : BCPFrame :=
      { frBase with a := aIdx + 1, colSum := bcpColPart C d i j r kIdx (aIdx + 1), stage := false }
    let exN : BCPExtra :=
      { ex1 with
        stack := frN :: rest, curD := d, curI := i.val, curJ := kIdx.val, curP := aIdx + 1 }
    have hfrB := hal.hEx.mem _ (hstk ▸ List.mem_cons_self ..)
    have hExN : exN.Bounded B Dmax :=
      hal1.hEx.pushFrame (fr := frN) (by omega)
        ⟨hfrB.lvl, hfrB.i, hfrB.j, hfrB.p, hfrB.r, hfrB.carry, hfrB.k,
          (by omega : aIdx + 1 ≤ r).trans (hrL.trans ctx.hlPow_le_B),
          (bcpColPart_succ_a C d i j r kIdx aIdx ▸
            bcpColPart_le C d i j r kIdx haLt.le).trans hcolB⟩
        hrestB (hfr_lvl ▸ hfrB.lvl) (i.isLt.le.trans hKB) (kIdx.isLt.le.trans hKB)
        ((by omega : aIdx + 1 ≤ r).trans (hrL.trans ctx.hlPow_le_B))
    refine BCPToMode.stepThen hal1 (m₁ := 28) (ex' := exN) (by simp [isKMPSExtSolverMode]) (by
        simp [bcpSolveStep, exN, hstk1, hret1, hnotB, hfr_lvl, hfr_i, hfr_r, hfr_k, haLt, frN,
          KMPSState.atMode]
        simpa [bcpColPart_succ_a] using congrArg (bcpColPart C d i j r kIdx aIdx + ·) hbit)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (ihA (aIdx + 1) (by omega) _ exN hin1
        ⟨hal.hp, hal.hoff, rfl, rfl, rfl, hal1.hcp, hal1.hB.with_head_mode (by omega), hExN⟩
        rfl rfl rfl rfl rfl)

/-- Run the `k = kIdx..K-1` loop for fixed bit column `r`, stopping at aligned `mode 29` right
after evaluating `(K - 1, r)` with total column sum `bcpCol C d i j r`. -/
private theorem bcpEval_kLoop {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) {d : ℕ} (ih : BCPEvalSpec ctx d)
    (i j : Fin p.kThr) {r : ℕ} (hrL : r ≤ p.lPow)
    {frBase : BCPFrame} {rest : List BCPFrame}
    (hfr_lvl : frBase.lvl = d) (hfr_i : frBase.i = i.val) (hfr_j : frBase.j = j.val)
    (hfr_r : frBase.r = r) (hdep : d + rest.length + 1 ≤ Dmax)
    (hrestB : ∀ f ∈ rest, f.Bounded B) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    ∀ (remK : ℕ) (kIdx : Fin p.kThr), kIdx.val + 1 + remK = p.kThr →
      ∀ (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2),
        BCPAligned ctx 28 st ex →
        ex.stack = { frBase with
          k := kIdx.val, a := 0, colSum := bcpColPart C d i j r kIdx 0, stage := false } :: rest →
        ex.curD = d → ex.curI = i.val → ex.curJ = kIdx.val → ex.curP = 0 →
        BCPToMode ctx 29 st ex hin fun ex' =>
          ∃ (stF retF : Bool) (kLast : Fin p.kThr), kLast.val + 1 = p.kThr ∧
            ex'.stack = { frBase with
              k := kLast.val, a := r, colSum := bcpColPart C d i j r kLast r,
              stage := stF } :: rest ∧
            ex'.ret = retF ∧ ¬ (!stF && retF) ∧
            bcpColPart C d i j r kLast r + (if stF && retF then 1 else 0) = bcpCol C d i j r := by
  intro C
  have h64 := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have hcolB : bcpCol C d i j r ≤ B * (B + 1) :=
    (bcpCol_le C d i j r).trans (Nat.mul_le_mul hKB (by have := ctx.hlPow_le_B; omega))
  intro remK
  induction remK with
  | zero =>
    intro kIdx hkEq st ex hin hal hstk hcd hci hcj hcpE
    have hlast : kIdx.val + 1 = p.kThr := by omega
    obtain ⟨in', cat', q', tr', hin', ex', hcat', ho', ⟨stF, retF, h1, h2, h3, h4⟩, hEx', hr',
      hB'⟩ :=
      bcpEval_aLoop ctx ih i j kIdx hrL (frBase := { frBase with k := kIdx.val })
        hfr_lvl hfr_i hfr_j hfr_r rfl hdep hrestB r 0 (Nat.zero_add _) st ex hin hal hstk hcd hci
        hcj hcpE
    exact ⟨in', cat', q', tr', hin', ex', hcat', ho',
      ⟨stF, retF, kIdx, hlast, h1, h2, h3, h4.trans (bcpColPart_last C d i j r kIdx hlast)⟩,
      hEx', hr', hB'⟩
  | succ remK ihK =>
    intro kIdx hkEq st ex hin hal hstk hcd hci hcj hcpE
    have hk1 : kIdx.val + 1 < p.kThr := by omega
    let kNext : Fin p.kThr := ⟨kIdx.val + 1, hk1⟩
    refine (bcpEval_aLoop ctx ih i j kIdx hrL (frBase := { frBase with k := kIdx.val })
      hfr_lvl hfr_i hfr_j hfr_r rfl hdep hrestB r 0 (Nat.zero_add _) st ex hin hal hstk hcd hci
      hcj hcpE).bind hal fun in1 cat1 q1 tr1 hin1 ex1 ⟨stF, retF, hstk1, hret1, hnotB, hsum1⟩ _
        hal1 => ?_
    let frN : BCPFrame :=
      { frBase with k := kNext.val, a := 0, colSum := bcpColPart C d i j r kNext 0, stage := false }
    let exN : BCPExtra :=
      { ex1 with stack := frN :: rest, curD := d, curI := i.val, curJ := kNext.val, curP := 0 }
    have hfrB := hal.hEx.mem _ (hstk ▸ List.mem_cons_self ..)
    have hExN : exN.Bounded B Dmax :=
      hal1.hEx.pushFrame (fr := frN) (by omega)
        ⟨hfrB.lvl, hfrB.i, hfrB.j, hfrB.p, hfrB.r, hfrB.carry, hk1.le.trans hKB, Nat.zero_le _, by
          dsimp only [frN, kNext]
          rw [bcpColPart_succ_k C d i j r kIdx hk1]
          exact (bcpColPart_le C d i j r kIdx le_rfl).trans hcolB⟩
        hrestB (hfr_lvl ▸ hfrB.lvl) (i.isLt.le.trans hKB) (hk1.le.trans hKB) (Nat.zero_le _)
    refine BCPToMode.stepThen hal1 (m₁ := 28) (ex' := exN) (by simp [isKMPSExtSolverMode]) (by
        simp [bcpSolveStep, exN, hal.hp, hstk1, hret1, hnotB, hfr_lvl, hfr_i, hfr_r, hk1, frN,
          kNext, KMPSState.atMode]
        simpa using hsum1.trans (bcpColPart_succ_k C d i j r kIdx hk1).symm)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (ihK kNext (by dsimp only [kNext]; omega) _ exN hin1
        ⟨hal.hp, hal.hoff, rfl, rfl, rfl, hal1.hcp, hal1.hB.with_head_mode (by omega), hExN⟩
        rfl rfl rfl rfl rfl)

/-- Recursive carry-propagating evaluator correctness for all squaring depths `d`: evaluates
`((C ^ (2 ^ d)) i j).testBit bitP` using stack depth `≤ d`. -/
private theorem reaches_bcpEval {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) (d : ℕ) :
    BCPEvalSpec ctx d := by
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  have h64 := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have hKpos : 0 < p.kThr := lt_of_lt_of_le (by decide) ctx.hp.kThr_ge
  have hrow := ptmTreeSub_rowSum_le_two M eS w s' c (catSlice cat actOff c) p.kThr
  induction d with
  | zero => exact bcpEval_zero ctx
  | succ d ih =>
    intro i j bitP st ex hin hdep hbitP hal hcd hci hcj hcpE
    have hcarB (r : ℕ) (hr : r ≤ p.lPow) : carryAt (bcpCol C d i j) r ≤ B * (B + 1) :=
      carryAt_le fun r' hr' => (bcpCol_le C d i j r').trans (Nat.mul_le_mul hKB
        (Nat.add_le_add_right ((by omega : r' ≤ p.lPow).trans ctx.hlPow_le_B) 1))
    let fr0 : BCPFrame :=
      { lvl := d, i := i.val, j := j.val, p := bitP, r := 0, carry := 0, k := 0, a := 0,
        colSum := 0, stage := false }
    have hdB : d ≤ B := (Nat.le_succ d).trans (show d + 1 ≤ B from hcd ▸ hal.hEx.curD)
    have hbitPB : bitP ≤ B := hbitP.trans ctx.hlPow_le_B
    let exPush : BCPExtra :=
      { ex with stack := fr0 :: ex.stack, curD := d, curI := i.val, curJ := 0, curP := 0 }
    have hfrB (r : ℕ) (hr : r ≤ bitP) :
        ({ fr0 with r := r, carry := carryAt (bcpCol C d i j) r } : BCPFrame).Bounded B :=
      ⟨hdB, i.isLt.le.trans hKB, j.isLt.le.trans hKB, hbitPB, hr.trans hbitPB,
        hcarB r (hr.trans hbitP), Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    have hkStep (r : ℕ) (hr : r ≤ bitP) (stR : KMPSState) (exR : BCPExtra)
        (hinR : stR.head.inPos < w.length + 2) (halR : BCPAligned ctx 28 stR exR)
        (hstkR : exR.stack = { fr0 with r := r, carry := carryAt (bcpCol C d i j) r } :: ex.stack)
        (hcdR : exR.curD = d) (hciR : exR.curI = i.val) (hcjR : exR.curJ = 0)
        (hcpER : exR.curP = 0) :=
      bcpEval_kLoop ctx ih i j (hr.trans hbitP)
        (frBase := { fr0 with r := r, carry := carryAt (bcpCol C d i j) r })
        rfl rfl rfl rfl (by omega) hal.hEx.mem (p.kThr - 1) ⟨0, hKpos⟩ (by dsimp only; omega)
        stR exR hinR halR (by simpa [bcpColPart] using hstkR) hcdR hciR hcjR hcpER
    have hRLoop : ∀ (remR r : ℕ), r + remR = bitP →
        ∀ (stR : KMPSState) (exR : BCPExtra) (hinR : stR.head.inPos < w.length + 2),
          BCPAligned ctx 28 stR exR →
          exR.stack = { fr0 with r := r, carry := carryAt (bcpCol C d i j) r } :: ex.stack →
          exR.curD = d → exR.curI = i.val → exR.curJ = 0 → exR.curP = 0 →
          BCPToMode ctx 29 stR exR hinR fun exOut =>
            exOut.stack = ex.stack ∧ exOut.ret = bitAt (bcpCol C d i j) bitP := by
      intro remR
      induction remR with
      | zero =>
        intro r hrEq stR exR hinR halR hstkR hcdR hciR hcjR hcpER
        obtain rfl : r = bitP := by omega
        refine (hkStep r le_rfl stR exR hinR halR hstkR hcdR hciR hcjR hcpER).bind halR
          fun in1 cat1 q1 tr1 hin1 ex1
            ⟨stF, retF, kLast, hlast, hstk1, hret1, hnotB, hsum1⟩ _ hal1 => ?_
        let exOut : BCPExtra := { ex1 with stack := ex.stack, ret := bitAt (bcpCol C d i j) r }
        exact ⟨in1, cat1, q1, tr1, hin1, exOut, hal1.hcp, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl⟩, { hal1.hEx with len := hal.hEx.len, mem := hal.hEx.mem },
          bcp_step ctx (st := stR.atMode 29 in1 cat1 q1 tr1) _ exOut
            (by simp [isKMPSExtSolverMode]) (by
              simp only [bcpSolveStep, KMPSState.atMode, halR.hp, hstk1, hret1, hnotB, hlast,
                exOut, bitAt, fr0, C, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                Bool.false_eq_true, lt_irrefl, ↓reduceIte, Nat.reduceEqDiff]
              congr 3
              rw [hsum1]) hal1.hB hal1.hEx hal1.hcp,
          by simpa [KMPSState.atMode] using hal1.hB⟩
      | succ remR ihR =>
        intro r hrEq stR exR hinR halR hstkR hcdR hciR hcjR hcpER
        have hrLt : r < bitP := by omega
        refine (hkStep r hrLt.le stR exR hinR halR hstkR hcdR hciR hcjR hcpER).bind halR
          fun in1 cat1 q1 tr1 hin1 ex1
            ⟨stF, retF, kLast, hlast, hstk1, hret1, hnotB, hsum1⟩ _ hal1 => ?_
        let frN : BCPFrame := { fr0 with r := r + 1, carry := carryAt (bcpCol C d i j) (r + 1) }
        let exN : BCPExtra :=
          { ex1 with stack := frN :: ex.stack, curD := d, curI := i.val, curJ := 0, curP := 0 }
        have hExN : exN.Bounded B Dmax := hal1.hEx.pushFrame (by omega)
          (hfrB (r + 1) (by omega)) hal.hEx.mem hdB (i.isLt.le.trans hKB) (Nat.zero_le _)
          (Nat.zero_le _)
        refine BCPToMode.stepThen hal1 (m₁ := 28) (ex' := exN) (by simp [isKMPSExtSolverMode]) (by
            simp only [bcpSolveStep, KMPSState.atMode, halR.hp, hstk1, hret1, hnotB, hlast, hrLt,
              exN, frN, carryAt, fr0, C, List.isEmpty_cons, List.headD_cons, List.tail_cons,
              Bool.false_eq_true, lt_irrefl, ↓reduceIte, Nat.reduceEqDiff]
            congr 4
            rw [hsum1])
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (ihR (r + 1) (by omega) _ exN hin1
            ⟨halR.hp, halR.hoff, rfl, rfl, rfl, hal1.hcp, hal1.hB.with_head_mode (by omega), hExN⟩
            rfl rfl rfl rfl rfl)
    have hExPush : exPush.Bounded B Dmax :=
      hal.hEx.pushFrame (by omega) (hfrB 0 (Nat.zero_le _)) hal.hEx.mem hdB
        (i.isLt.le.trans hKB) (Nat.zero_le _) (Nat.zero_le _)
    have hst28 : ({ st with head := { st.head with mode := 28 } } : KMPSState) = st :=
      (st.with_head_same 28 hal.hi hal.hc).symm.trans (st.with_head_eq_self hal.hm hal.hi hal.hc)
    obtain ⟨in', cat', q', tr', hin', exOut, hcat', ho', ⟨hstk', hret'⟩, hEx', hr', hB'⟩ :=
      BCPToMode.stepThen hal (m₁ := 28) (ex' := exPush)
        (by simp [isKMPSExtSolverMode, hal.hi, hal.hc, hal.hm])
        (by rw [hst28]; simp [bcpSolveStep, hal.hm, hcd, hci, hcj, hcpE, exPush, fr0])
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (hRLoop bitP 0 (Nat.zero_add _) { st with head := { st.head with mode := 28 } } exPush hin
          ⟨hal.hp, hal.hoff, rfl, hal.hi, hal.hc, hal.hcp, hst28.symm ▸ hal.hB,
            hExPush⟩ rfl rfl rfl rfl rfl)
    exact ⟨in', cat', q', tr', hin', exOut, hcat', ho',
      ⟨hstk', hret'.trans (bitAt_bcpCol_eq hrow d i j bitP)⟩, hEx', hr', hB'⟩

/-! ### Outer carry-propagating loops (`mode 26`) and KMPS Theorem 6 -/

/-- One outer-loop summand for vertex `j` at column `r`. -/
private def bcpOuterTerm {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (e : Fin K → ℕ)
    (outerPhase : Bool) (d : ℕ) (iStart j : Fin K) (r : ℕ) : ℕ :=
  if outerPhase then (decide (e j % 2 = 1) && ((C ^ (2 ^ d)) iStart j).testBit r).toNat
  else (((C ^ (2 ^ d)) iStart j).testBit r).toNat

/-- Shared outer-loop step launcher (used by both `outerPhase = false` and `outerPhase = true`
in `reaches_bcpOuterJ`): transitions to `mode 28`, evaluates bit `r` of `(C ^ (2 ^ d)) iStart j`,
and accumulates into `outColSum` back at `mode 26`. -/
private theorem bcpOuterJ_launch {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot mP : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart : Fin p.kThr) (outerPhase : Bool) (r : ℕ) (hr : r ≤ p.lPow)
    {j : ℕ} (hj : j < p.kThr) (st : KMPSState) (exP : BCPExtra)
    (hinP : st.head.inPos < w.length + 2) (halP : BCPAligned ctx mP st exP)
    (hphP : exP.outerPhase = outerPhase) (hRP : exP.outR = r) (hJP : exP.outJ = j)
    (hCSP : exP.outColSum = ∑ u : Fin p.kThr, if u.val < j then
      bcpOuterTerm (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
        (ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr)
        outerPhase p.dPow iStart u r else 0)
    (hsolP : isKMPSExtSolverMode st = true)
    (hstepP : bcpSolveStep ⟨(st, exP), inputSymAt w ⟨st.head.inPos, hinP⟩,
      catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont ({ st with head := { st.head with mode := 28 } },
        { exP with
          stack := [], curD := p.dPow, curI := iStart.val, curJ := j, curP := r,
          ret := false }) .stay false .stay)
    (heOdd : outerPhase = true →
      ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr ⟨j, hj⟩ % 2 = 1) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    BCPReach ctx 26 st exP hinP fun ex' =>
      ex'.outerPhase = outerPhase ∧ ex'.outR = r ∧ ex'.outCarry = exP.outCarry ∧
      ex'.outColSum = (∑ u : Fin p.kThr, if u.val < j + 1 then
        bcpOuterTerm C e outerPhase p.dPow iStart u r else 0) ∧
      ex'.outJ = j + 1 ∧ ex'.seenLo = exP.seenLo ∧ ex'.bitHi = exP.bitHi := by
  intro C e
  have h64 := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have hdB : p.dPow ≤ B :=
    (Nat.lt_two_pow_self (n := p.dPow)).le.trans (ctx.hlPow_eq ▸ ctx.hlPow_le_B)
  let st28 : KMPSState := { st with head := { st.head with mode := 28 } }
  let ex28 : BCPExtra :=
    { exP with stack := [], curD := p.dPow, curI := iStart.val, curJ := j, curP := r, ret := false }
  obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, ho2, ⟨hstk2, hret2⟩, hEx2, hrE, hB2⟩ :=
    reaches_bcpEval ctx p.dPow iStart ⟨j, hj⟩ r st28 ex28 hinP (by simpa [ex28] using ctx.hDmax) hr
      ⟨halP.hp, halP.hoff, rfl, halP.hi, halP.hc, halP.hcp, halP.hB.with_head_mode (by omega),
        { halP.hEx with
          len := Nat.zero_le _, mem := fun _ h => by simp [ex28] at h,
          curD := hdB, curI := iStart.isLt.le.trans hKB, curJ := hj.le.trans hKB,
          curP := hr.trans ctx.hlPow_le_B }⟩ rfl rfl rfl rfl
  let st2 := st28.atMode 29 in2 cat2 q2 tr2
  let exN : BCPExtra := { ex2 with outColSum := ex2.outColSum + ex2.ret.toNat, outJ := j + 1 }
  have hcsN : exN.outColSum = ∑ u : Fin p.kThr, if u.val < j + 1 then
      bcpOuterTerm C e outerPhase p.dPow iStart u r else 0 := by
    have hstep := (Fin.sum_filter_val_lt_succ hj (fun _ => True)
      (bcpOuterTerm C e outerPhase p.dPow iStart · r)).symm
    simp only [Finset.sum_filter, and_true, ↓reduceIte] at hstep
    dsimp only [exN]
    rw [ho2.outColSum, hCSP, hret2, ← hstep]
    cases outerPhase <;> simp [bcpOuterTerm, heOdd, C, e]
  have hcsLe : exN.outColSum ≤ B := hcsN.symm ▸
    (Finset.sum_le_sum fun u _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]).trans
      ((show (∑ u : Fin p.kThr, bcpOuterTerm C e outerPhase p.dPow iStart u r) ≤ p.kThr by
        simpa [bcpOuterCol, bcpOuterTerm] using bcpOuterCol_le C e outerPhase p.dPow iStart r).trans
        hKB)
  exact ⟨in2, cat2, q2, tr2, hin2, exN, hcat2,
    ⟨ho2.outerPhase.trans hphP, ho2.outR.trans hRP, ho2.outCarry, hcsN, rfl, ho2.seenLo, ho2.bitHi⟩,
    { hEx2 with outColSum := hcsLe, outJ := (Nat.succ_le_of_lt hj).trans hKB },
    ((bcp_step ctx st28 ex28 hsolP hstepP halP.hB halP.hEx halP.hcp).trans hrE).trans
      (bcp_step ctx (st := st2) (st.atMode 26 in2 cat2 q2 tr2) (ex := ex2) exN (hin := hin2)
        (by simp [isKMPSExtSolverMode, st2])
        (by simp [bcpSolveStep, st2, st28, ex28, exN, hstk2, ho2.outJ, hJP, KMPSState.atMode])
        hB2 hEx2 hcat2),
    by simpa [st2, st28, KMPSState.atMode] using hB2.with_head_mode (by omega)⟩

/-- Inner `outJ = 0..K` loop at aligned `mode 26` for fixed `(outerPhase, r)`, accumulating
`outColSum = bcpOuterCol C e outerPhase p.dPow iStart r`. -/
private theorem reaches_bcpOuterJ {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart : Fin p.kThr) (outerPhase : Bool) (r : ℕ) (hr : r ≤ p.lPow)
    (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2)
    (hal : BCPAligned ctx 26 st ex) (his : st.stream.iStart = iStart.val)
    (hph : ex.outerPhase = outerPhase) (hR : ex.outR = r) (hCS0 : ex.outColSum = 0)
    (hJ0 : ex.outJ = 0) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    BCPReach ctx 26 st ex hin fun ex' =>
      ex'.outerPhase = outerPhase ∧ ex'.outR = r ∧ ex'.outCarry = ex.outCarry ∧
      ex'.outColSum = bcpOuterCol C e outerPhase p.dPow iStart r ∧ ex'.outJ = p.kThr ∧
      ex'.seenLo = ex.seenLo ∧ ex'.bitHi = ex.bitHi := by
  intro C e
  have h64 := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have hpref : ∀ j ≤ p.kThr, BCPReach ctx 26 st ex hin fun ex' =>
      ex'.outerPhase = outerPhase ∧ ex'.outR = r ∧ ex'.outCarry = ex.outCarry ∧
      ex'.outColSum = (∑ u : Fin p.kThr, if u.val < j then
        bcpOuterTerm C e outerPhase p.dPow iStart u r else 0) ∧
      ex'.outJ = j ∧ ex'.seenLo = ex.seenLo ∧ ex'.bitHi = ex.bitHi := by
    intro j
    induction j with
    | zero => exact fun _ => BCPReach.refl hal ⟨hph, hR, rfl, by simp [hCS0], hJ0, rfl, rfl⟩
    | succ j ih =>
      intro hj
      have hjLt : j < p.kThr := hj
      refine (ih (by omega)).bind hal fun in1 cat1 q1 tr1 hin1 ex1
        ⟨hph1, hR1, hCar1, hCS1, hJ1, hSL1, hBH1⟩ hal1 => ?_
      let st1 := st.atMode 26 in1 cat1 q1 tr1
      cases outerPhase with
      | false =>
        obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, ⟨hph2, hR2, hCar2, hCS2, hJ2, hSL2, hBH2⟩,
          hEx2, hr2, hB2⟩ := bcpOuterJ_launch ctx iStart false r hr hjLt st1 ex1 hin1 hal1 hph1 hR1
            hJ1 hCS1 (by simp [isKMPSExtSolverMode, st1])
            (by simp [bcpSolveStep, st1, hal.hp, hJ1, hjLt, hph1, hR1, his, KMPSState.atMode])
            (fun h => by cases h)
        exact ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2,
          ⟨hph2, hR2, hCar2.trans hCar1, hCS2, hJ2, hSL2.trans hSL1, hBH2.trans hBH1⟩,
          hEx2, hr2, hB2⟩
      | true =>
        let st18 : KMPSState :=
          { st1 with
            head := { st1.head with mode := 18 }, query := { st1.query with u := j, v := p.kThr } }
        let ex18 : BCPExtra := { ex1 with qryTag := 1 }
        have hEx18 : ex18.Bounded B Dmax :=
          { hal1.hEx with qryTag := (by decide : 1 ≤ 64).trans h64 }
        obtain ⟨_, _, hq3, hq4, hq5, hq6⟩ := hal1.hB.query_le
        have hrTo18 := bcp_step ctx (st := st1) st18 (ex := ex1) ex18 (hin := hin1)
          (by simp [isKMPSExtSolverMode, st1])
          (by simp [bcpSolveStep, st1, st18, ex18, hal.hp, hJ1, hjLt, hph1])
          hal1.hB hal1.hEx hal1.hcp
        obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrQ, hB27⟩ :=
          reaches_ext_queryAccept (D_c := kmpsGenCatFactor k (Fintype.card State))
            (initEx := bcpInitExtra) (encEx := eBCPExtra) (solveStep := bcpSolveStep)
            st18 ex18 ⟨j, hjLt⟩ ctx.hlenCat ctx.hp hal.hp hal.hoff rfl rfl rfl ctx.hsmall ctx.hoffB
            ctx.hoffC
            ((hal1.hB.with_head_mode (by omega)).with_query (hjLt.le.trans hKB) hKB hq3 hq4 hq5 hq6)
            (fun _ hB' => ctx.enc_le hB' hEx18) hin1 hin1 hal1.hcp hal1.hcp
        let st27 := st1.atMode 27 in27 cat27 q27 tr27
        by_cases hodd : e ⟨j, hjLt⟩ % 2 = 1
        · obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, ⟨hph2, hR2, hCar2, hCS2, hJ2, hSL2, hBH2⟩,
            hEx2, hr2, hB2⟩ := bcpOuterJ_launch ctx iStart true r hr hjLt st27 ex18 hin27
              ⟨hal.hp, hal.hoff, rfl, rfl, rfl, hcat27,
                by simpa [st27, st18, st1, KMPSState.atMode] using hB27, hEx18⟩
              hph1 hR1 hJ1 hCS1 (by simp [isKMPSExtSolverMode, st27])
              (by simp [bcpSolveStep, st27, st1, ex18, hal.hp, hval27, hodd, hJ1, hR1, his, e,
                KMPSState.atMode]) (fun _ => hodd)
          exact ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2,
            ⟨hph2, hR2, hCar2.trans hCar1, hCS2, hJ2, hSL2.trans hSL1, hBH2.trans hBH1⟩, hEx2,
            (hrTo18.trans hrQ).trans (by simpa [st27, st18, st1, KMPSState.atMode] using hr2),
            by simpa [st27, st18, st1, KMPSState.atMode] using hB2⟩
        · have hsumStep := (Fin.sum_filter_val_lt_succ hjLt (fun _ => True)
            (bcpOuterTerm C e true p.dPow iStart · r)).symm
          simp only [Finset.sum_filter, and_true, ↓reduceIte] at hsumStep
          exact ⟨in27, cat27, q27, tr27, hin27, { ex18 with outJ := j + 1 }, hcat27,
            ⟨hph1, hR1, hCar1, by simpa [ex18, bcpOuterTerm, hodd, hCS1] using hsumStep, rfl, hSL1,
              hBH1⟩, { hEx18 with outJ := hj.trans hKB },
            (hrTo18.trans hrQ).trans (bcp_step ctx (st := st27) (st1.atMode 26 in27 cat27 q27 tr27)
              (ex := ex18) { ex18 with outJ := j + 1 } (hin := hin27)
              (by simp [isKMPSExtSolverMode, st27])
              (by simp [bcpSolveStep, st27, st1, ex18, hval27, hodd, hJ1, e, KMPSState.atMode])
              (by simpa [st27, st18, st1, KMPSState.atMode] using hB27) hEx18 hcat27),
            by simpa [st18, st1, KMPSState.atMode] using hB27.with_head_mode (by omega)⟩
  obtain ⟨in', cat', q', tr', hin', ex', hcat', ⟨hph', hR', hCar', hCS', hJ', hSL', hBH'⟩,
    hEx', hr', hB'⟩ := hpref p.kThr le_rfl
  exact ⟨in', cat', q', tr', hin', ex', hcat',
    ⟨hph', hR', hCar', by rw [hCS']; simp [bcpOuterCol, bcpOuterTerm], hJ', hSL', hBH'⟩,
    hEx', hr', hB'⟩

/-- Complete outer carry-propagating phase (`outR = 0..lPow`, including the final column sum at
`outR = p.lPow`) at aligned `mode 26` for fixed `outerPhase`. -/
private theorem reaches_bcpOuterR {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart : Fin p.kThr) (outerPhase : Bool)
    (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2)
    (hal : BCPAligned ctx 26 st ex) (his : st.stream.iStart = iStart.val)
    (hph : ex.outerPhase = outerPhase) (hR0 : ex.outR = 0) (hCar0 : ex.outCarry = 0)
    (hCS0 : ex.outColSum = 0) (hJ0 : ex.outJ = 0) (hSL0 : ex.seenLo = false) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    let col := bcpOuterCol C e outerPhase p.dPow iStart
    BCPReach ctx 26 st ex hin fun ex' =>
      ex'.outerPhase = outerPhase ∧ ex'.outR = p.lPow ∧ ex'.outCarry = carryAt col p.lPow ∧
      ex'.outColSum = col p.lPow ∧ ex'.outJ = p.kThr ∧
      (ex'.seenLo = true ↔ ∃ r < p.lPow - 1, bitAt col r = true) ∧
      ex'.bitHi = bitAt col (p.lPow - 1) := by
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
  let col := bcpOuterCol C e outerPhase p.dPow iStart
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have hlPos : 1 ≤ p.lPow := ctx.hlPow_eq ▸ Nat.two_pow_pos _
  have hiter : ∀ (r : ℕ), r ≤ p.lPow → BCPReach ctx 26 st ex hin fun ex' =>
      ex'.outerPhase = outerPhase ∧ ex'.outR = r ∧ ex'.outCarry = carryAt col r ∧
      ex'.outColSum = 0 ∧ ex'.outJ = 0 ∧
      (ex'.seenLo = true ↔ ∃ r' < r, r' + 1 < p.lPow ∧ bitAt col r' = true) ∧
      (r = p.lPow → ex'.bitHi = bitAt col (p.lPow - 1)) := by
    intro r
    induction r with
    | zero =>
      exact fun _ =>
        BCPReach.refl hal ⟨hph, hR0, hCar0, hCS0, hJ0, by simp [hSL0], fun _ => by omega⟩
    | succ r ih =>
      intro hr
      refine ((ih (by omega)).bind hal fun in1 cat1 q1 tr1 hin1 ex1
        ⟨hph1, hR1, hCar1, hCS1, hJ1, hSL1, _⟩ hal1 =>
        (reaches_bcpOuterJ ctx iStart outerPhase r (by omega) _ ex1 hin1 hal1
          (by simpa [KMPSState.atMode] using his) hph1 hR1 hCS1 hJ1).bind hal1
          fun in2 cat2 q2 tr2 hin2 ex2 ⟨hph2, hR2, hCar2, hCS2, hJ2, hSL2, _⟩ hal2 => ?_)
      let bBit := bitAt col r
      let exN : BCPExtra :=
        { ex2 with
          outR := r + 1, outCarry := carryAt col (r + 1), outColSum := 0, outJ := 0,
          seenLo := ex2.seenLo || (decide (r + 1 < p.lPow) && bBit),
          bitHi := if r + 1 = p.lPow then bBit else ex2.bitHi }
      have hSLN : exN.seenLo = true ↔ ∃ r' < r + 1, r' + 1 < p.lPow ∧ bitAt col r' = true := by
        simp only [exN, hSL2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hSL1, bBit]
        exact ⟨fun h => h.elim (fun ⟨r', hr', h1, h2⟩ => ⟨r', by omega, h1, h2⟩)
            fun ⟨h1, h2⟩ => ⟨r, Nat.lt_succ_self r, h1, h2⟩,
          fun ⟨r', hr', h1, h2⟩ => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr')).elim
            (fun hlt => .inl ⟨r', hlt, h1, h2⟩) (fun heq => .inr (heq ▸ ⟨h1, h2⟩))⟩
      exact ⟨in2, cat2, q2, tr2, hin2, exN, hal2.hcp,
        ⟨hph2, rfl, rfl, rfl, rfl, hSLN,
          fun hEq => by simp [exN, hEq, bBit, show p.lPow - 1 = r by omega]⟩,
        { hal2.hEx with
          outR := hr.trans ctx.hlPow_le_B,
          outCarry := (carryAt_le fun r' _ => bcpOuterCol_le C e outerPhase p.dPow iStart r').trans
            hKB, outColSum := Nat.zero_le _, outJ := Nat.zero_le _ },
        bcp_step ctx (st := (st.atMode 26 in1 cat1 q1 tr1).atMode 26 in2 cat2 q2 tr2)
          ((st.atMode 26 in1 cat1 q1 tr1).atMode 26 in2 cat2 q2 tr2) (ex := ex2) exN (hin := hin2)
          (by simp [isKMPSExtSolverMode, KMPSState.atMode])
          (by simp [bcpSolveStep, hal.hp, hJ2, hR2, show r < p.lPow by omega, hCar2, hCar1, hCS2,
            exN, bBit, bitAt, carryAt, col, C, e, KMPSState.atMode]) hal2.hB hal2.hEx hal2.hcp,
        by simpa [KMPSState.atMode] using hal2.hB⟩
  refine (hiter p.lPow le_rfl).bind hal fun in1 cat1 q1 tr1 hin1 ex1
    ⟨hph1, hR1, hCar1, hCS1, hJ1, hSL1, hBH1⟩ hal1 => ?_
  obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, ⟨hph2, hR2, hCar2, hCS2, hJ2, hSL2, hBH2⟩,
    hEx2, hrJ, hB2⟩ := reaches_bcpOuterJ ctx iStart outerPhase p.lPow le_rfl _ ex1 hin1 hal1
      (by simpa [KMPSState.atMode] using his) hph1 hR1 hCS1 hJ1
  exact ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2,
    ⟨hph2, hR2, hCar2.trans hCar1, hCS2, hJ2,
      (hSL2 ▸ hSL1).trans ⟨fun ⟨r, _, h1, h2⟩ => ⟨r, by omega, h2⟩,
        fun ⟨r, hr, h2⟩ => ⟨r, by omega, by omega, h2⟩⟩, hBH2.trans (hBH1 rfl)⟩,
    hEx2, hrJ, hB2⟩

/-- Complete small-tree BCP solver (`mode 36 → 51`): checks `Y = 2 ^ lPow` in Phase 0 (exiting with
`tBit = false` if not) and otherwise decides `2 ^ (lPow - 1) < X` in Phase 1 (exiting with
`tBit = true`). -/
private theorem reaches_bcpSolve {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart : Fin p.kThr) (st36 : KMPSState) (hin36 : st36.head.inPos < w.length + 2)
    (hal36 : BCPAligned ctx 36 st36 bcpInitExtra) (his : st36.stream.iStart = iStart.val) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    let Y := ((C ^ p.lPow) *ᵥ fun _ => 1) iStart
    let X := ((C ^ p.lPow) *ᵥ e) iStart
    ∃ (in51 cat51 : ℕ) (q51 : KMPSQuery) (tr51 : KMPSTour) (hin51 : in51 < w.length + 2),
      cat51 ≤ cTot ∧
      let tBit := decide (Y = 2 ^ p.lPow)
      let ans := decide (Y = 2 ^ p.lPow) && decide (2 ^ (p.lPow - 1) < X)
      let st51 : KMPSState :=
        { st36.atMode 51 in51 cat51 q51 tr51 with
          comp := { st36.comp with ans := ans },
          stream := { st36.stream with tBit := tBit } }
      KMPSExtReaches eBCPExtra
        (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
        w L cTot (extCfg w st36 bcpInitExtra hin36 cat) (extCfg w st51 bcpInitExtra hin51 cat) ∧
      st51.Bounded B := by
  intro C e Y X
  have h64 := ctx.hp.sixtyfour_le_B
  have hrow := ptmTreeSub_rowSum_le_two M eS w s' c (catSlice cat actOff c) p.kThr
  have he01 := ptmTreeAcceptVec_le_one M eS w s' c (catSlice cat actOff c) p.kThr
  have hYle : Y ≤ 2 ^ p.lPow := matPow_rowSum_le hrow p.lPow iStart
  let st26 := { st36 with head := { st36.head with mode := 26 } }
  have hr36 := bcp_step ctx (st := st36) st26 (ex := bcpInitExtra) bcpInitExtra (hin := hin36)
    (by simp [isKMPSExtSolverMode, hal36.hi, hal36.hc, hal36.hm])
    (by simp [bcpSolveStep, hal36.hm, st26]) hal36.hB hal36.hEx hal36.hcp
  obtain ⟨in0, cat0, q0, tr0, hin0, ex0, hcat0, ⟨hph0, hR0, hCar0, hCS0, hJ0, _, _⟩, hEx0, hrR0,
    hB0⟩ := reaches_bcpOuterR ctx iStart false st26 bcpInitExtra hin36
      ⟨hal36.hp, hal36.hoff, rfl, hal36.hi, hal36.hc, hal36.hcp, hal36.hB.with_head_mode (by omega),
        hal36.hEx⟩ his rfl rfl rfl rfl rfl rfl
  let st0 := st26.atMode 26 in0 cat0 q0 tr0
  have hbitY : bitAt (bcpOuterCol C e false p.dPow iStart) p.lPow = Y.testBit p.lPow := by
    simpa [Y, ctx.hlPow_eq] using bitAt_bcpOuterCol_eq hrow he01 false p.dPow iStart p.lPow
  by_cases hfull : Y = 2 ^ p.lPow
  · have hbt : decide ((ex0.outCarry + ex0.outColSum) % 2 = 1) = true :=
      hCar0 ▸ hCS0 ▸ hbitY.trans ((eq_two_pow_iff_testBit hYle).mp hfull)
    let exP1 : BCPExtra :=
      { ex0 with
        outerPhase := true, outR := 0, outCarry := 0, outColSum := 0,
        outJ := 0, seenLo := false, bitHi := false }
    obtain ⟨in1, cat1, q1, tr1, hin1, ex1, hcat1, ⟨hph1, hR1, hCar1, hCS1, hJ1, hSL1, hBH1⟩, hEx1,
      hrR1, hB1⟩ := reaches_bcpOuterR ctx iStart true st0 exP1 hin0
        ⟨hal36.hp, hal36.hoff, rfl, rfl, rfl, hcat0, hB0,
          { hEx0 with
            outR := Nat.zero_le _, outCarry := Nat.zero_le _, outColSum := Nat.zero_le _,
            outJ := Nat.zero_le _ }⟩ his rfl rfl rfl rfl rfl rfl
    have hbitX (r : ℕ) : bitAt (bcpOuterCol C e true p.dPow iStart) r = X.testBit r := by
      simpa [X, ctx.hlPow_eq] using bitAt_bcpOuterCol_eq hrow he01 true p.dPow iStart r
    have hansEq : (decide ((ex1.outCarry + ex1.outColSum) % 2 = 1) || (ex1.bitHi && ex1.seenLo)) =
        decide (2 ^ (p.lPow - 1) < X) := Bool.eq_iff_iff.mpr <| by
      have hXle : X ≤ 2 ^ p.lPow :=
        (Finset.sum_le_sum (s := Finset.univ) fun u _ =>
          Nat.mul_le_mul_left _ (he01 u) : X ≤ Y).trans hYle
      rw [decide_eq_true_eq, two_pow_pred_lt_iff_testBit (ctx.hlPow_eq ▸ Nat.two_pow_pos _) hXle,
        show decide ((ex1.outCarry + ex1.outColSum) % 2 = 1) = X.testBit p.lPow from
          hCar1 ▸ hCS1 ▸ hbitX p.lPow, hBH1, hbitX (p.lPow - 1)]
      simp only [Bool.or_eq_true, Bool.and_eq_true, hSL1, hbitX, C, e]
    exact ⟨in1, cat1, q1, tr1, hin1, hcat1,
      (((hr36.trans hrR0).trans
          (bcp_step ctx (st := st0) st0 (ex := ex0) exP1 (hin := hin0)
            (by simp [isKMPSExtSolverMode, st0])
            (by simp [bcpSolveStep, st0, st26, hal36.hp, hJ0, hR0, hph0, hbt, exP1])
            hB0 hEx0 hcat0)).trans hrR1).trans
        (bcp_step ctx (st := st0.atMode 26 in1 cat1 q1 tr1) _ (ex := ex1) bcpInitExtra
          (by simp [isKMPSExtSolverMode, st0])
          (by simp [bcpSolveStep, st0, st26, hal36.hp, hJ1, hR1, hph1, hansEq, decide_eq_true hfull,
            KMPSState.atMode]) hB1 hEx1 hcat1),
      by
        simpa [KMPSState.Bounded, st26, st0, KMPSState.atMode] using
          hB1.with_head_mode (m := 51) (by omega)⟩
  · have hbf : decide ((ex0.outCarry + ex0.outColSum) % 2 = 1) = false :=
      hCar0 ▸ hCS0 ▸ Bool.eq_false_iff.mpr fun ht =>
        hfull ((eq_two_pow_iff_testBit hYle).mpr (hbitY ▸ ht))
    exact ⟨in0, cat0, q0, tr0, hin0, hcat0, (hr36.trans hrR0).trans
        (bcp_step ctx (st := st0) _ (ex := ex0) bcpInitExtra (by simp [isKMPSExtSolverMode, st0])
          (by simp [bcpSolveStep, st0, st26, hal36.hp, hJ0, hR0, hph0, hbf, decide_eq_false hfull,
            KMPSState.atMode]) hB0 hEx0 hcat0),
      by
        simpa [KMPSState.Bounded, st26, st0, KMPSState.atMode] using
          hB0.with_head_mode (m := 51) (by omega)⟩

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open CatalyticStep Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-- **KMPS Theorem 6 (Catalytic Borodin–Cook–Pippenger Theorem)**
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §1.3 & §3.1, Theorem 6):
for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n)` (with `c(n) ≤ 2 ^ s(n)` supplied by `CPrSPACE`
and no space-constructibility assumption on `s` or `c`),
`CPrSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`.

Under `CPrSPACE`'s tie rule (`CPrL.lean`), yes instances have acceptance probability `p > 1/2`
and no instances have `p ≤ 1/2` (ties reject); this makes Lean's admitted class `CPrSPACE` at
least as large—and the implication into `CSPACE(O(s^2), O(c))` at least as strong—as KMPS's
strict `> 1/2` correctness threshold on both sides. -/
theorem CPrSPACE_subset_CSPACE_sq {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ CPrSPACE enc s c) :
    ∃ D D_c : ℕ, A ∈ CSPACE enc (fun n => D * (s n + 1) ^ 2) (fun n => D_c * (c n + 1)) := by
  classical
  rcases hA with ⟨haddr, k, State, hFin, M, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  let eS := Fintype.equivFin State
  let cardS := Fintype.card State
  let D_c := kmpsGenCatFactor k cardS
  obtain ⟨C_B, hB_enc⟩ := kmpsGen_encNat_regBound_le k cardS hlog haddr
  let DmaxFn (n : ℕ) : ℕ := 2 * (kmpsGenBConst k cardS * (s n + 1)) + 4
  let BFn (n : ℕ) : ℕ := D_c * (c n + 1) + kmpsGenRegBound k cardS n (s n) (c n)
  let LFn (n : ℕ) : ℕ := 2048 * (DmaxFn n + 1) * (C_B * (s n + 1) + 2) + 1024
  have hL_bound (n : ℕ) : 2048 * (DmaxFn n + 1) * ((encNat (BFn n)).length + 1) + 1024 ≤ LFn n :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hB_enc n) 1)) _
  let A_L := 2048 * (2 * kmpsGenBConst k cardS + 5) * (C_B + 2) + 1025
  have hLFn_le (n : ℕ) : LFn n + 1 ≤ A_L * (s n + 1) ^ 2 := by
    have h1 : DmaxFn n + 1 ≤ (2 * kmpsGenBConst k cardS + 5) * (s n + 1) := by
      dsimp only [DmaxFn]
      nlinarith
    have hm := Nat.mul_le_mul h1 (show C_B * (s n + 1) + 2 ≤ (C_B + 2) * (s n + 1) by nlinarith)
    have hsq : 1 ≤ (s n + 1) ^ 2 := by nlinarith
    dsimp only [LFn, A_L]
    nlinarith
  obtain ⟨D, hD⟩ := kmpsExtMachine_mem_CSPACE_sq (enc := enc) (A := A) (s := s) (c := c) (L := LFn)
    (D_c := D_c) (A_L := A_L) eBCPExtra (kmpsExtMachine M eS D_c bcpInitExtra bcpSolveStep)
    haddr hLFn_le (kmpsExtMachine_inSpace M eS D_c bcpInitExtra eBCPExtra bcpSolveStep_inSpace)
    (fun a τ hlen => by
      let n := (enc a).length
      exact reaches_ext_genSLoop (M := M) (eS := eS) (initEx := bcpInitExtra)
        (encEx := eBCPExtra) (solveStep := bcpSolveStep) (outBit := decide (a ∈ A))
        hlen ((hlog n).trans (hsc n)) (hsc n) le_rfl
        (fun st hBst => (length_bcpState_le hBst (bcpInitExtra_bounded _ _)).trans (hL_bound n))
        (fun τAct hτ => let ⟨T, hV, _, _⟩ := hdec a τAct hτ; ⟨T, hV⟩)
        (fun s' hs' st36 hin36 catMid T hvalMid iStart tStart hlenM hm36 hi36 hc36 hcp36 hp36
            hex36 his36 _ hB36 hsmM htStart heqStart hcntStart => by
          have hpComp := kmpsGenParams_compOk M eS ((hlog n).trans (hsc n)) (hs'.trans (hsc n))
            (kmpsGenRegBound_le_uniform hs') le_rfl
          have hctx : BCPCtx M eS (enc a) catMid s' (c n) (BFn n) (LFn n) (DmaxFn n)
              (D_c * (c n + 1)) st36.params st36.comp.actOff :=
            { hlenCat := hlenM, hp := hp36.symm ▸ hpComp.toKMPSCoreParamsOk, hsmall := hsmM,
              hoffB := hex36.trans (hp36.symm ▸ hpComp.extraBase_le_B),
              hoffC := hex36.trans (hp36.symm ▸ hpComp.extraBase_le_cTot),
              hDmax := hp36.symm ▸ kmpsGenParams_dPow_le (hlog n) hs' (haddr n),
              hlPow_eq := hp36 ▸ rfl,
              hlPow_le_B := hp36.symm ▸ (show (kmpsGenParams k cardS n s' (c n) 0).lPow ≤
                kmpsGenRegBound k cardS n s' (c n) by
                  dsimp only [kmpsGenRegBound]
                  omega).trans (kmpsGenRegBound_le_uniform hs'),
              hL := hL_bound n }
          obtain ⟨in51, cat51, q51, tr51, hin51, hcat51, hrSol, hB51⟩ :=
            reaches_bcpSolve hctx iStart st36 hin36
              ⟨rfl, rfl, hm36, hi36, hc36, hcp36, hB36, bcpInitExtra_bounded _ _⟩ his36
          let τAct := List.ofFn (catSlice catMid st36.comp.actOff (c n))
          have hτEnc := encodeCatTape_catalyticTape_ofFn (catSlice catMid st36.comp.actOff (c n))
          have hKm : st36.params.kThr ≤ st36.params.lPow := hctx.hlPow_eq ▸ hp36.symm ▸
            kmpsGenParams_kThr_le_two_pow_dPow k cardS n s' (c n) _
          refine ⟨in51, cat51, _, tr51, q51, _, st36.pow, st36.rip, hin51, hcat51, fun ht => ?_,
            fun hsEq => ?_, hrSol, hB51⟩
          · dsimp only [n] at hτEnc ht ⊢
            rw [← hτEnc] at hsmM htStart hcntStart ht
            have hiff := ptmTreeMatrix_cprspace_iff M eS hdec a τAct (by simp [τAct, n])
              hsmM hKm htStart (by rwa [hτEnc]) hcntStart (of_decide_eq_true ht)
            rw [hτEnc] at ht hiff
            simp [of_decide_eq_true ht, hiff]
          · subst hsEq
            rw [← hτEnc] at hsmM htStart hcntStart
            have hstay := stayCount_full_of_valid M eS hvalMid hsmM htStart
              (by rwa [hτEnc]) hcntStart (m := st36.params.lPow)
            rw [hτEnc] at hstay
            exact decide_eq_true hstay))
  exact ⟨D, D_c, hD⟩

/-- **KMPS Theorem 3 (Catalytic Savitch Theorem)**
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §1.3 & §3.1, Theorem 3):
for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n)` (with `c(n) ≤ 2 ^ s(n)` supplied by `CNSPACE`
and no space-constructibility assumption on `s` or `c`),
`CNSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`, obtained directly by composing `CNSPACE_subset_CPrSPACE`
with `CPrSPACE_subset_CSPACE_sq`. -/
theorem CNSPACE_subset_CSPACE_sq {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ CNSPACE enc s c) :
    ∃ D D_c : ℕ, A ∈ CSPACE enc (fun n => D * (s n + 1) ^ 2) (fun n => D_c * (c n + 1)) :=
  CPrSPACE_subset_CSPACE_sq hlog hsc (CNSPACE_subset_CPrSPACE hA)

-- Concrete non-vacuity checks: KMPS Theorems 3 & 6 apply to `s(n) = n + 1`, `c(n) = 2 ^ n`.
private example {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ CPrSPACE enc (fun n => n + 1) (fun n => 2 ^ n)) :
    ∃ D D_c : ℕ, A ∈ CSPACE enc (fun n => D * (n + 2) ^ 2) (fun n => D_c * (2 ^ n + 1)) :=
  CPrSPACE_subset_CSPACE_sq (s := fun n => n + 1) (c := fun n => 2 ^ n)
    (fun n => (Nat.log2_le_self n).trans (Nat.le_succ n))
    (fun _ => Nat.lt_two_pow_self) hA

private example {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ CNSPACE enc (fun n => n + 1) (fun n => 2 ^ n)) :
    ∃ D D_c : ℕ, A ∈ CSPACE enc (fun n => D * (n + 2) ^ 2) (fun n => D_c * (2 ^ n + 1)) :=
  CNSPACE_subset_CSPACE_sq (s := fun n => n + 1) (c := fun n => 2 ^ n)
    (fun n => (Nat.log2_le_self n).trans (Nat.le_succ n))
    (fun _ => Nat.lt_two_pow_self) hA

end Cslib.Complexity
