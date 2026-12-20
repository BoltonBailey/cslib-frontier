/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.QueryMachineProb
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unified Logspace Matrix-Walk Query Machine (`matWalkNQM`)

Defines the canonical bitstring encoding `encMatWalkQuery` of a `(K + 1) × (K + 1)` small-tree
transition matrix `(tag, K, iStart, A)` with entries in `{0, 1, 2}` together with the unified
binary-choice logspace query machine `matWalkNQM` compiled into a native fair-coin `MultiTapePTM`
via `NondeterministicQueryMachine.exists_routines`, `Routines.exists_logSpace_polyClock`, and
`table_acceptCoins_ratio`. On any valid query `encMatWalkQuery tag K iStart A` whose submatrix `C`
has row sums `≤ 2`, one walk trial follows the exact 2-out-degree Markov transition `C / 2` for
`K` steps, so stay probability equals `((C ^ K *ᵥ 1) iStart) / 2 ^ K` and accept-and-stay
probability equals `((C ^ K *ᵥ e) iStart) / 2 ^ K`. Downstream `MatWalkOracles.lean` packages the
four oracle classes (`NL`, `coNL`, `PromiseBPL`, `PL`) for Koucký–Mertz–Pyne–Sami Theorem 7
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3).

## Main definitions

* `Cslib.Complexity.matWalkQueryLen`, `Cslib.Complexity.matEntryBits`,
  `Cslib.Complexity.encMatWalkQuery`, `Cslib.Complexity.matWalkTag`: fixed-length query format of
  length `1 + K + 2 * (K + 1) ^ 2`.
* `Cslib.Complexity.binTail`: exact binomial tail probability `P(Bin(r, p) ≥ θ)` for `PromiseBPL`
  amplification.
* `Cslib.Complexity.WalkVariant`, `Cslib.Complexity.WalkState`, `Cslib.Complexity.walkStart`,
  `Cslib.Complexity.walkFuel`, `Cslib.Complexity.matWalkNQM`: unified binary-choice matrix-walk
  query machine.

## Main results

* `Cslib.Complexity.matWalkNQM_compiled`: uniform logspace + polynomial-time native `MultiTapePTM`
  compilation with exact acceptance-ratio agreement `acceptCoins / 2 ^ fuel = nqmProb`.
* `Cslib.Complexity.nqmProb_encMatWalkQuery`: exact evaluation on `encMatWalkQuery tag K iStart A`
  in terms of `(C ^ K *ᵥ 1) iStart` and `(C ^ K *ᵥ e) iStart`.
* `Cslib.Complexity.nqmProb_bpAmp_eq_bpSingle`: universal amplification identity on every input
  string `w : List Bool` relating `matWalkNQM .bpAmp` to `matWalkNQM .bpSingle`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §3, Theorem 7, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity

open Matrix _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
  _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
  _root_.Turing.NondeterministicQueryMachine

/-! ### Canonical bitstring query encoding `encMatWalkQuery` -/

/-- Exact bit length `1 + K + 2 * (K + 1) ^ 2` of an encoded `K`-vertex matrix-walk query. -/
@[expose] def matWalkQueryLen (K : ℕ) : ℕ :=
  1 + K + 2 * (K + 1) ^ 2

/-- Strict monotonicity of `matWalkQueryLen`. -/
private theorem matWalkQueryLen_strictMono : StrictMono matWalkQueryLen := fun a b hab => by
  dsimp only [matWalkQueryLen]
  have hsq : (a + 1) ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- `matWalkQueryLen` uniquely determines `K`. -/
private theorem matWalkQueryLen_injective : Function.Injective matWalkQueryLen :=
  matWalkQueryLen_strictMono.injective

/-- Lower bound `K + 1 ≤ matWalkQueryLen K`. -/
theorem succ_le_matWalkQueryLen (K : ℕ) : K + 1 ≤ matWalkQueryLen K := by
  dsimp only [matWalkQueryLen]
  omega

/-- Two-bit little-endian encoding of an entry `e ∈ {0, 1, 2}`: `[e % 2 = 1, e / 2 = 1]`. -/
@[expose] def matEntryBits (e : ℕ) : List Bool :=
  [decide (e % 2 = 1), decide (e / 2 = 1)]

@[simp, scoped grind =]
theorem length_matEntryBits (e : ℕ) : (matEntryBits e).length = 2 := rfl

/-- Decoding `matEntryBits e` recovers `e` for every `e < 3`. -/
@[local simp]
private theorem decode_matEntryBits {e : ℕ} (he : e < 3) :
    (decide (e % 2 = 1)).toNat + 2 * (decide (e / 2 = 1)).toNat = e := by
  interval_cases e <;> rfl

/-- Bit offset of entry `(u, v)` in an encoded `K`-vertex matrix-walk query. -/
private def matWalkEntryOff (K u v : ℕ) : ℕ :=
  1 + K + 2 * (u * (K + 1) + v)

/-- Encoded matrix-walk query for `(tag, K, iStart, A)`:
bit `0` is `tag`; bits `1 .. K` are `decide (j < iStart)` (`j < K`);
bits `1 + K + 2 * (u * (K + 1) + v) .. +1` are the 2-bit entry `(A u v).val`. -/
@[expose] def encMatWalkQuery (tag : Bool) (K iStart : ℕ)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3) : List Bool :=
  tag :: (List.ofFn fun j : Fin K => decide (j.val < iStart)) ++
    (List.range ((K + 1) * (K + 1))).flatMap fun idx =>
      let u := idx / (K + 1)
      let v := idx % (K + 1)
      let val :=
        if hu : u < K + 1 then
          if hv : v < K + 1 then (A ⟨u, hu⟩ ⟨v, hv⟩).val else 0
        else 0
      matEntryBits val

@[simp, scoped grind =]
theorem length_encMatWalkQuery (tag : Bool) (K iStart : ℕ)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3) :
    (encMatWalkQuery tag K iStart A).length = matWalkQueryLen K := by
  have hflat :
      ((List.range ((K + 1) * (K + 1))).flatMap fun idx =>
        let u := idx / (K + 1)
        let v := idx % (K + 1)
        let val :=
          if hu : u < K + 1 then
            if hv : v < K + 1 then (A ⟨u, hu⟩ ⟨v, hv⟩).val else 0
          else 0
        matEntryBits val).length = 2 * (K + 1) ^ 2 := by
    rw [List.length_flatMap]
    simp only [length_matEntryBits, List.map_const', List.sum_replicate, List.length_range,
      smul_eq_mul]
    ring
  simp only [encMatWalkQuery, List.cons_append, List.length_cons, List.length_append,
    List.length_ofFn, hflat, matWalkQueryLen]
  omega

/-- Bit `1 + j` (`j < K`) of `encMatWalkQuery` is `decide (j < iStart)`. -/
@[local simp, local grind =]
private theorem getElem?_encMatWalkQuery_start (tag : Bool) (K iStart : ℕ)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3) {j : ℕ} (hj : j < K) :
    (encMatWalkQuery tag K iStart A)[1 + j]? = some (decide (j < iStart)) := by
  simp only [encMatWalkQuery, List.cons_append, show 1 + j = j + 1 by omega,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp [hj]), List.getElem?_ofFn]
  simp [hj]

private theorem getElem?_flatMap_pair {n : ℕ} (f : ℕ → Bool × Bool) {idx : ℕ} (hidx : idx < n) :
    ((List.range n).flatMap fun i => [(f i).1, (f i).2])[2 * idx]? = some (f idx).1 ∧
    ((List.range n).flatMap fun i => [(f i).1, (f i).2])[2 * idx + 1]? = some (f idx).2 := by
  induction n generalizing idx with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range n).flatMap fun i => [(f i).1, (f i).2]).length = 2 * n := by
      rw [List.length_flatMap]
      simp [List.map_const', List.sum_replicate, Nat.mul_comm]
    by_cases hlt : idx < n
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact ih hlt
    · have heq : idx = n := by omega
      subst heq
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      simp [hlen]

/-- Bits `matWalkEntryOff K u v` and `+ 1` of `encMatWalkQuery` encode `(A u v).val`. -/
private theorem getElem?_encMatWalkQuery_entry (tag : Bool) (K iStart : ℕ)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3) (u v : Fin (K + 1)) :
    (encMatWalkQuery tag K iStart A)[matWalkEntryOff K u.val v.val]? =
      some (decide ((A u v).val % 2 = 1)) ∧
    (encMatWalkQuery tag K iStart A)[matWalkEntryOff K u.val v.val + 1]? =
      some (decide ((A u v).val / 2 = 1)) := by
  let idx := u.val * (K + 1) + v.val
  have hidx : idx < (K + 1) * (K + 1) :=
    calc u.val * (K + 1) + v.val < u.val * (K + 1) + (K + 1) := Nat.add_lt_add_left v.isLt _
      _ = (u.val + 1) * (K + 1) := by ring
      _ ≤ (K + 1) * (K + 1) := Nat.mul_le_mul_right _ u.isLt
  have hdiv : idx / (K + 1) = u.val := by
    dsimp only [idx]
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos K), Nat.div_eq_of_lt v.isLt, add_zero]
  have hmod : idx % (K + 1) = v.val := by
    dsimp only [idx]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  let f : ℕ → Bool × Bool := fun i =>
    let val :=
      if hu : i / (K + 1) < K + 1 then
        if hv : i % (K + 1) < K + 1 then (A ⟨i / (K + 1), hu⟩ ⟨i % (K + 1), hv⟩).val else 0
      else 0
    (decide (val % 2 = 1), decide (val / 2 = 1))
  have hf := getElem?_flatMap_pair f hidx
  have htail (off : ℕ) :
      (encMatWalkQuery tag K iStart A)[1 + K + off]? =
        ((List.range ((K + 1) * (K + 1))).flatMap fun i => [(f i).1, (f i).2])[off]? := by
    rw [show 1 + K + off = (K + off) + 1 by omega]
    simp only [encMatWalkQuery, List.cons_append, List.getElem?_cons_succ, matEntryBits, f]
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [show matWalkEntryOff K u.val v.val + 1 = 1 + K + (2 * idx + 1) by
      dsimp only [matWalkEntryOff, idx]; omega,
    show matWalkEntryOff K u.val v.val = 1 + K + 2 * idx from rfl,
    htail, htail, hf.1, hf.2]
  simp [f, hdiv, hmod, u.isLt, v.isLt]

/-- First bit (`tag`) of any query string `w`. -/
@[expose] def matWalkTag (w : List Bool) : Bool :=
  w[0]?.getD false

@[simp, scoped grind =]
theorem matWalkTag_encMatWalkQuery (tag : Bool) (K iStart : ℕ)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3) :
    matWalkTag (encMatWalkQuery tag K iStart A) = tag := rfl

/-- Decoded two-bit matrix entry `(u, v)` at `matWalkEntryOff K u v` in bitstring `w`. -/
private def matWalkEntry (w : List Bool) (K u v : ℕ) : ℕ :=
  let pos := matWalkEntryOff K u v
  (decide (w[pos]? = some true)).toNat + 2 * (decide (w[pos + 1]? = some true)).toNat

@[local simp, local grind =]
private theorem matWalkEntry_encMatWalkQuery (tag : Bool) (K iStart : ℕ)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3) (u v : Fin (K + 1)) :
    matWalkEntry (encMatWalkQuery tag K iStart A) K u.val v.val = (A u v).val := by
  have ⟨h0, h1⟩ := getElem?_encMatWalkQuery_entry tag K iStart A u v
  simp only [matWalkEntry, h0, h1, Option.some.injEq, decide_eq_true_iff]
  exact decode_matEntryBits (A u v).isLt

/-! ### Binomial tail probability for `PromiseBPL` amplification (`R = 11, θ = 5`) -/

/-- Exact binomial tail probability `P(Bin(r, p) ≥ θ)` defined recursively on `ℚ`. -/
@[expose] def binTail : ℕ → ℕ → ℚ → ℚ
  | 0, θ, _ => if θ = 0 then 1 else 0
  | r + 1, θ, p => p * binTail r (θ - 1) p + (1 - p) * binTail r θ p

/-- `binTail r 0 p = 1` for every `r` and `p`. -/
@[local simp, local grind =]
private theorem binTail_zero (r : ℕ) (p : ℚ) : binTail r 0 p = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [binTail, Nat.zero_sub, ih, mul_one]
    ring

/-- `binTail r θ p` is antitone in the threshold `θ` for `0 ≤ p ≤ 1`. -/
private theorem binTail_anti_thr {r : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {θ₁ θ₂ : ℕ}
    (hθ : θ₁ ≤ θ₂) : binTail r θ₂ p ≤ binTail r θ₁ p := by
  induction r generalizing θ₁ θ₂ with
  | zero =>
    simp only [binTail]
    split_ifs <;> first | omega | norm_num
  | succ r ih =>
    simp only [binTail]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.sub_le_sub_right hθ 1)) hp0)
      (mul_le_mul_of_nonneg_left (ih hθ) (sub_nonneg.mpr hp1))

/-- `binTail r θ p` is monotone in `p ∈ [0, 1]`. -/
theorem binTail_mono {r θ : ℕ} {p q : ℚ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    binTail r θ p ≤ binTail r θ q := by
  induction r generalizing θ with
  | zero => simp [binTail]
  | succ r ih =>
    simp only [binTail]
    have hstep : p * binTail r (θ - 1) p + (1 - p) * binTail r θ p ≤
        p * binTail r (θ - 1) q + (1 - p) * binTail r θ q :=
      add_le_add (mul_le_mul_of_nonneg_left ih hp0)
        (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hpq.trans hq1)))
    have hdiff : 0 ≤ (q - p) * (binTail r (θ - 1) q - binTail r θ q) :=
      mul_nonneg (sub_nonneg.mpr hpq)
        (sub_nonneg.mpr (binTail_anti_thr (hp0.trans hpq) hq1 (Nat.sub_le θ 1)))
    have hre : q * binTail r (θ - 1) q + (1 - q) * binTail r θ q -
        (p * binTail r (θ - 1) q + (1 - p) * binTail r θ q) =
        (q - p) * (binTail r (θ - 1) q - binTail r θ q) := by ring
    exact hstep.trans (sub_nonneg.mp (hre ▸ hdiff))

private theorem binTail_eq_zero_of_lt {r θ : ℕ} (h : r < θ) (p : ℚ) : binTail r θ p = 0 := by
  induction r generalizing θ with
  | zero => simp [binTail, show θ ≠ 0 by omega]
  | succ r ih =>
    simp [binTail, ih (by omega : r < θ - 1), ih (by omega : r < θ)]

/-- `binTail r r p = p ^ r` for every `r` and `p`. -/
private theorem binTail_self_pow (r : ℕ) (p : ℚ) : binTail r r p = p ^ r := by
  induction r with
  | zero => simp [binTail]
  | succ r ih =>
    simp only [binTail, Nat.add_sub_cancel, ih, binTail_eq_zero_of_lt (Nat.lt_succ_self r),
      mul_zero, add_zero, pow_succ']

/-- `binTail r θ 0 = 0` for every positive threshold `0 < θ`. -/
private theorem binTail_zero_prob (r : ℕ) {θ : ℕ} (hθ : 0 < θ) : binTail r θ 0 = 0 := by
  induction r with
  | zero => simp [binTail, show θ ≠ 0 by omega]
  | succ r ih => simp [binTail, ih]

/-- Closed-form binomial sum for `binTail r θ p`. -/
private theorem binTail_eq_sum (r θ : ℕ) (p : ℚ) :
    binTail r θ p =
      ∑ k ∈ Finset.range (r + 1), if θ ≤ k then (r.choose k : ℚ) * p ^ k * (1 - p) ^ (r - k)
        else 0 := by
  induction r generalizing θ with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, mul_one, Nat.sub_zero, binTail, Nat.le_zero]
  | succ r ih =>
    let term (n k : ℕ) : ℚ :=
      if θ ≤ k then (n.choose k : ℚ) * p ^ k * (1 - p) ^ (n - k) else 0
    rw [binTail, ih (θ - 1), ih θ, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_range_succ' (term (r + 1)),
      Finset.sum_range_succ' (fun k => (1 - p) * term r k)]
    have h0 : term (r + 1) 0 = (1 - p) * term r 0 := by
      dsimp only [term]
      split_ifs <;> simp [pow_succ']
    have hdrop : ∑ k ∈ Finset.range (r + 1), (1 - p) * term r (k + 1) =
        ∑ k ∈ Finset.range r, (1 - p) * term r (k + 1) := by
      rw [Finset.sum_range_succ]
      simp [term]
    have hsplit : ∑ k ∈ Finset.range (r + 1), term (r + 1) (k + 1) =
        (∑ k ∈ Finset.range (r + 1),
          p * if θ - 1 ≤ k then (r.choose k : ℚ) * p ^ k * (1 - p) ^ (r - k) else 0) +
        ∑ k ∈ Finset.range (r + 1), (1 - p) * term r (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hiff : θ ≤ k + 1 ↔ θ - 1 ≤ k := by omega
      dsimp only [term]
      by_cases hθ : θ ≤ k + 1
      · simp only [hθ, hiff.mp hθ, ↓reduceIte, Nat.choose_succ_succ, Nat.cast_add,
          Nat.succ_sub_succ_eq_sub]
        rcases hkr.eq_or_lt with rfl | hlt
        · simp
          ring
        · rw [show r - k = (r - (k + 1)) + 1 by omega, pow_succ, pow_succ]
          ring
      · simp [hθ, mt hiff.mpr hθ]
    rw [h0, hsplit, hdrop]
    ring

/-- `binTail 11 5 (1 / 2) ≥ 2 / 3` (`1486 / 2048 ≥ 2 / 3`). -/
theorem binTail_11_5_half : (2 : ℚ) / 3 ≤ binTail 11 5 (1 / 2) := by
  rw [binTail_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- `binTail 11 5 (1 / 3) ≤ 1 / 3` (`51195 / 177147 ≤ 1 / 3`). -/
theorem binTail_11_5_third : binTail 11 5 (1 / 3) ≤ (1 : ℚ) / 3 := by
  rw [binTail_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-! ### Unified logspace matrix-walk query machine `matWalkNQM` -/

/-- Operational variant of the unified logspace matrix-walk machine `matWalkNQM`. -/
inductive WalkVariant : Type where
  /-- Single walk: `tag = false` accepts on escape; `tag = true` accepts on stay+accept. -/
  | reach
  /-- Unbounded-error: `tag = false` accepts with prob `(1 + escProb) / 2`; `tag = true` with
  `accStayProb`. -/
  | pr
  /-- Single walk returning `stayProb` (`tag = false`) or `accStayProb` (`tag = true`). -/
  | bpSingle
  /-- Amplified bounded-error: `7` trials all-stay (`tag = false`) or `11` trials `≥ 5` accept
  (`tag = true`). -/
  | bpAmp
  deriving DecidableEq

/-- Abstract register state of the unified logspace matrix-walk query machine. -/
structure WalkState where
  /-- Control mode `0 .. 11` (`10` = accept, `11` = reject). -/
  mode : ℕ
  /-- Input bitstring length `len = w.length`. -/
  len : ℕ
  /-- Decoded matrix dimension `K`. -/
  K : ℕ
  /-- Decoded start vertex `iStart < K`. -/
  iStart : ℕ
  /-- Current walk vertex `u < K`. -/
  u : ℕ
  /-- Current column / scan index `v ≤ K`. -/
  v : ℕ
  /-- Remaining walk steps in the current trial (`0 .. K`). -/
  stepRem : ℕ
  /-- Cumulative row sum seen so far while scanning row `u` (capped at `2`). -/
  cum : ℕ
  /-- Selected half-edge target `0` or `1` for the current walk step. -/
  tgt : ℕ
  /-- Low bit `0` or `1` read for matrix entry `(u, v)`. -/
  b0 : ℕ
  /-- Remaining independent walk trials (`0 .. 11`). -/
  repsRem : ℕ
  /-- Count of successful walk trials (`0 .. 11`). -/
  hits : ℕ
  /-- Query tag bit (`false` = escape/stay check, `true` = accept check). -/
  tag : Bool

private enc_structure encWalkState : WalkState where
  mode : encNat, len : encNat, K : encNat, iStart : encNat, u : encNat, v : encNat,
  stepRem : encNat, cum : encNat, tgt : encNat, b0 : encNat, repsRem : encNat, hits : encNat,
  tag : encBool

/-- Initial register state of `matWalkNQM` on input `w`. -/
@[expose] def walkStart (w : List Bool) : WalkState :=
  ⟨0, w.length, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩

/-- Uniform polynomial abstract fuel bounding every branch of `matWalkNQM` on inputs of length
`len`. -/
@[expose] def walkFuel (len : ℕ) : ℕ :=
  12 * (len * (2 * len + 3) + 5) + 2 * len + 20

/-- Input query index requested by `matWalkNQM` in state `s`. -/
private def walkQuery (s : WalkState) : ℕ :=
  if s.mode = 1 then 0
  else if s.mode = 2 then 1 + s.v
  else if s.mode = 6 then matWalkEntryOff s.K s.u s.v
  else if s.mode = 7 then matWalkEntryOff s.K s.u s.v + 1
  else if s.mode = 8 then matWalkEntryOff s.K s.u s.K
  else 0

/-- Whether an escaped trial counts as a hit for variant `var` and query `tag`. -/
private def walkEscapeIsHit (var : WalkVariant) (tag : Bool) : Bool :=
  !tag && (decide (var = .reach) || decide (var = .pr))

/-- Whether a stayed trial (with final-column bit0 `sym`) counts as a hit. -/
private def walkStayIsHit (var : WalkVariant) (tag : Bool) (sym : Option Bool) : Bool :=
  if tag then decide (sym = some true)
  else decide (var = .bpSingle) || decide (var = .bpAmp)

/-- One-step transition of `matWalkNQM var`. -/
private def walkNext (var : WalkVariant) (s : WalkState) (sym : Option Bool)
    (choice : Bool) : WalkState :=
  if s.mode = 0 then
    if matWalkQueryLen s.K < s.len then { s with K := s.K + 1 }
    else if 1 ≤ s.K ∧ matWalkQueryLen s.K = s.len then { s with mode := 1 }
    else { s with mode := 11 }
  else if s.mode = 1 then
    { s with mode := 2, tag := decide (sym = some true), v := 0 }
  else if s.mode = 2 then
    if s.v < s.K ∧ sym = some true then { s with v := s.v + 1 }
    else if s.v < s.K then { s with mode := 3, iStart := s.v }
    else { s with mode := 11 }
  else if s.mode = 3 then
    if decide (var = .pr) = true ∧ s.tag = false then
      if choice = false then { s with mode := 10 }
      else { s with mode := 4, repsRem := 1, hits := 0 }
    else
      let reps := if decide (var = .bpAmp) then (if s.tag then 11 else 7) else 1
      { s with mode := 4, repsRem := reps, hits := 0 }
  else if s.mode = 4 then
    if s.repsRem = 0 then { s with mode := 9 }
    else { s with mode := 5, u := s.iStart, stepRem := s.K }
  else if s.mode = 5 then
    if s.stepRem = 0 then { s with mode := 8 }
    else { s with mode := 6, tgt := choice.toNat, v := 0, cum := 0 }
  else if s.mode = 6 then
    { s with mode := 7, b0 := (decide (sym = some true)).toNat }
  else if s.mode = 7 then
    let e := s.b0 + 2 * (decide (sym = some true)).toNat
    if s.cum ≤ s.tgt ∧ s.tgt < s.cum + e then
      { s with mode := 5, u := s.v, stepRem := s.stepRem - 1 }
    else if s.v + 1 < s.K then
      { s with mode := 6, v := s.v + 1, cum := min (s.cum + e) 2 }
    else
      let hits' := if walkEscapeIsHit var s.tag then s.hits + 1 else s.hits
      { s with mode := 4, repsRem := s.repsRem - 1, hits := hits' }
  else if s.mode = 8 then
    let hits' := if walkStayIsHit var s.tag sym then s.hits + 1 else s.hits
    { s with mode := 4, repsRem := s.repsRem - 1, hits := hits' }
  else if s.mode = 9 then
    let pass :=
      if decide (var = .bpAmp) then
        if s.tag then decide (5 ≤ s.hits) else decide (7 ≤ s.hits)
      else decide (1 ≤ s.hits)
    { s with mode := if pass then 10 else 11 }
  else s

/-- The unified logspace binary-choice matrix-walk query machine. -/
def matWalkNQM (var : WalkVariant) : NondeterministicQueryMachine WalkState where
  init := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
  query := walkQuery
  next := fun (s, sym, ch) => walkNext var s sym ch
  halted s := decide (10 ≤ s.mode)
  accept s := decide (s.mode = 10)

/-! ### Reachable invariants, polynomial termination, and native logspace compilation -/

/-- Register-bound invariant preserved by every reachable state of `matWalkNQM var`. -/
private structure WalkInv (len : ℕ) (s : WalkState) : Prop where
  /-- Control mode lies in `0 .. 11`. -/
  mode_le : s.mode ≤ 11
  /-- Stored length matches input bitstring length. -/
  len_eq : s.len = len
  /-- Decoded dimension `K` does not exceed input length. -/
  K_le : s.K ≤ len
  /-- Start rank `iStart` is at most `K`. -/
  iStart_le : s.iStart ≤ s.K
  /-- Current vertex `u` is at most `K`. -/
  u_le : s.u ≤ s.K
  /-- Current column index `v` is at most `K`. -/
  v_le : s.v ≤ s.K
  /-- Remaining walk steps `stepRem` are at most `K`. -/
  stepRem_le : s.stepRem ≤ s.K
  /-- Cumulative row sum `cum` is capped at `2`. -/
  cum_le : s.cum ≤ 2
  /-- Half-edge target `tgt` lies in `{0, 1}`. -/
  tgt_le : s.tgt ≤ 1
  /-- Low entry bit `b0` lies in `{0, 1}`. -/
  b0_le : s.b0 ≤ 1
  /-- Remaining trials `repsRem` are at most `11`. -/
  reps_le : s.repsRem ≤ 11
  /-- Accumulated hits are at most `11`. -/
  hits_le : s.hits ≤ 11
  /-- Active walk modes `5 .. 8` have at least one trial remaining. -/
  reps_pos : 5 ≤ s.mode → s.mode ≤ 8 → 1 ≤ s.repsRem
  /-- Row-scan modes `6 .. 7` have at least one walk step remaining. -/
  step_pos : 6 ≤ s.mode → s.mode ≤ 7 → 1 ≤ s.stepRem
  /-- Trial modes `4 .. 9` satisfy `repsRem + hits ≤ 11`. -/
  reps_hits : 4 ≤ s.mode → s.mode ≤ 9 → s.repsRem + s.hits ≤ 11

/-- Every step of `matWalkNQM var` preserves `WalkInv w.length`. -/
private theorem walkInv_step (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hs : WalkInv w.length s) (choice : Bool) :
    WalkInv w.length ((matWalkNQM var).step w s choice) := by
  rcases s with ⟨mode, len, K, iStart, u, v, stepRem, cum, tgt, b0, repsRem, hits, tag⟩
  obtain ⟨hm, hl, hK, hiS, hu, hv, hsr, hcm, htg, hb0, hrp, hht, hrpPos, hstPos, hrh⟩ := hs
  dsimp only at hm hl hK hiS hu hv hsr hcm htg hb0 hrp hht hrpPos hstPos hrh
  have hch : choice.toNat ≤ 1 := by cases choice <;> decide
  have hKl := succ_le_matWalkQueryLen K
  dsimp only [NondeterministicQueryMachine.step]
  generalize (matWalkNQM var).read w _ = sym
  have hsym : (decide (sym = some true)).toNat ≤ 1 := by cases decide (sym = some true) <;> decide
  dsimp only [matWalkNQM]
  interval_cases mode
  all_goals dsimp only [walkNext]
  all_goals norm_num only
  all_goals simp only [decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
  all_goals
    try have := hrpPos (by omega) (by omega)
    try have := hstPos (by omega) (by omega)
    try have := hrh (by omega) (by omega)
    try split_ifs
  all_goals
    refine ⟨?_, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  all_goals
    dsimp only at *
    first | assumption | omega

private theorem walkInv_replay (var : WalkVariant) (w : List Bool) (choices : List Bool)
    {s : WalkState} (hs : WalkInv w.length s) :
    WalkInv w.length ((matWalkNQM var).replay w choices s) := by
  induction choices generalizing s with
  | nil => exact hs
  | cons b rest ih =>
    rw [NondeterministicQueryMachine.replay_cons]
    exact ih (walkInv_step var w hs b)

private theorem walkInv_start (w : List Bool) : WalkInv w.length (walkStart w) :=
  ⟨by simp [walkStart], rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, by simp [walkStart], by simp [walkStart], by simp [walkStart],
    by simp [walkStart], by simp [walkStart], fun h _ => by simp [walkStart] at h,
    fun h _ => by simp [walkStart] at h, fun h _ => by simp [walkStart] at h⟩

/-- Strictly decreasing potential function proving uniform polynomial halting of `matWalkNQM`. -/
private def walkRank (s : WalkState) : ℕ :=
  let L := s.len
  let T := L * (2 * L + 3) + 5
  match s.mode with
  | 0 => 2 + 11 * T + 2 + L + 2 + (L - s.K)
  | 1 => 2 + 11 * T + 2 + L + 1
  | 2 => 2 + 11 * T + 2 + (L - s.v)
  | 3 => 2 + 11 * T + 1
  | 4 => 2 + s.repsRem * T
  | 5 => 2 + (s.repsRem - 1) * T + 2 + s.stepRem * (2 * L + 3)
  | 6 => 2 + (s.repsRem - 1) * T + 2 + (s.stepRem - 1) * (2 * L + 3) + 2 * (L - s.v) + 2
  | 7 => 2 + (s.repsRem - 1) * T + 2 + (s.stepRem - 1) * (2 * L + 3) + 2 * (L - s.v) + 1
  | 8 => 2 + (s.repsRem - 1) * T + 1
  | 9 => 1
  | _ => 0

/-- Every non-halted step of `matWalkNQM var` strictly decreases `walkRank`. -/
private theorem walkRank_step_lt (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hs : WalkInv w.length s) (hh : ¬ 10 ≤ s.mode) (choice : Bool) :
    walkRank ((matWalkNQM var).step w s choice) < walkRank s := by
  rcases s with ⟨mode, len, K, iStart, u, v, stepRem, cum, tgt, b0, repsRem, hits, tag⟩
  obtain ⟨hm, hl, hK, _, _, hv, hsr, _, _, _, hrp, _, hrpPos, hstPos, _⟩ := hs
  dsimp only at hm hl hK hv hsr hrp hrpPos hstPos hh
  dsimp only [NondeterministicQueryMachine.step]
  generalize (matWalkNQM var).read w _ = sym
  dsimp only [matWalkNQM]
  have h1 := Nat.le_mul_of_pos_left (len * (2 * len + 3) + 5) (by decide : 0 < 11)
  have h7 := Nat.mul_le_mul_right (len * (2 * len + 3) + 5) (by decide : 7 ≤ 11)
  have hKlen : K * (2 * len + 3) ≤ len * (2 * len + 3) := Nat.mul_le_mul_right _ (by omega)
  have hQ := succ_le_matWalkQueryLen K
  interval_cases mode
  all_goals try omega
  all_goals dsimp only [walkNext]
  all_goals norm_num only
  all_goals simp only [decide_false, Bool.false_eq_true, ↓reduceIte]
  all_goals try split_ifs
  all_goals simp only [walkRank]
  all_goals try omega
  · have hT : repsRem * (len * (2 * len + 3) + 5) =
        (repsRem - 1) * (len * (2 * len + 3) + 5) + (len * (2 * len + 3) + 5) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  · have hS : stepRem * (2 * len + 3) = (stepRem - 1) * (2 * len + 3) + (2 * len + 3) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega

private theorem walkRank_start_le_fuel (w : List Bool) :
    walkRank (walkStart w) ≤ walkFuel w.length := by
  simp only [walkRank, walkStart, walkFuel, Nat.sub_zero]
  have h1 : 2 * w.length ≤ w.length * (2 * w.length + 3) := by
    calc 2 * w.length = w.length * 2 := Nat.mul_comm 2 w.length
      _ ≤ w.length * (2 * w.length + 3) := Nat.mul_le_mul_left w.length (by omega)
  have : 12 * (w.length * (2 * w.length + 3) + 5) =
      11 * (w.length * (2 * w.length + 3) + 5) + (w.length * (2 * w.length + 3) + 5) := by ring
  omega

private theorem matWalkNQM_haltsWithin (var : WalkVariant) (w : List Bool) :
    ((matWalkNQM var).withInit (walkStart w)).HaltsWithin w (walkFuel w.length) := by
  have haux : ∀ (choices : List Bool) (s : WalkState),
      WalkInv w.length s → walkRank s ≤ choices.length →
        (matWalkNQM var).halted ((matWalkNQM var).replay w choices s) = true := fun choices => by
    induction choices with
    | nil =>
      intro s hs hr
      simp only [NondeterministicQueryMachine.replay, List.foldl_nil, matWalkNQM,
        decide_eq_true_eq]
      have hm := hs.mode_le
      interval_cases hm' : s.mode <;> simp [walkRank, hm'] at hr <;> omega
    | cons b rest ih =>
      intro s hs hr
      rw [NondeterministicQueryMachine.replay_cons]
      by_cases hh : 10 ≤ s.mode
      · rw [show (matWalkNQM var).step w s b = s by
          simp [NondeterministicQueryMachine.step, matWalkNQM, hh]]
        have hm := hs.mode_le
        have hr0 : walkRank s = 0 := by interval_cases hm' : s.mode <;> simp [walkRank, hm']
        exact ih s hs (by omega)
      · have hlt := walkRank_step_lt var w hs hh b
        refine ih _ (walkInv_step var w hs b) ?_
        simp only [List.length_cons] at hr
        omega
  exact fun choices hlen =>
    haux choices (walkStart w) (walkInv_start w) (hlen ▸ walkRank_start_le_fuel w)

private theorem matWalkNQM_enc_length_le (var : WalkVariant) :
    ∃ C, ∀ (w : List Bool) (choices : List Bool),
      (encWalkState (((matWalkNQM var).withInit (walkStart w)).run w choices)).length ≤
        C * (Nat.log2 w.length + 1) := by
  refine ⟨128, fun w choices => ?_⟩
  have hinv := walkInv_replay var w choices (walkInv_start w)
  set s := (matWalkNQM var).replay w choices (walkStart w)
  set L := Nat.log2 w.length + 1
  have hN {x : ℕ} (hx : x ≤ w.length) : (encNat x).length ≤ L := length_encNat_le_log2 hx
  have hS {x : ℕ} (hx : x ≤ 11) : (encNat x).length ≤ 4 :=
    length_encNat_le_of_lt_two_pow (by omega : x < 2 ^ 4)
  have hP {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) : 2 * a + 1 + b ≤ 2 * c + 1 + d := by omega
  change (encWalkState s).length ≤ 128 * L
  simp only [encWalkState_apply, encWalkStateFields, length_encProd, encBool_apply,
    List.length_singleton]
  exact (hP (hS hinv.mode_le) (hP (hN hinv.len_eq.le) (hP (hN hinv.K_le)
    (hP (hN (hinv.iStart_le.trans hinv.K_le)) (hP (hN (hinv.u_le.trans hinv.K_le))
    (hP (hN (hinv.v_le.trans hinv.K_le)) (hP (hN (hinv.stepRem_le.trans hinv.K_le))
    (hP (hS (by have := hinv.cum_le; omega)) (hP (hS (by have := hinv.tgt_le; omega))
    (hP (hS (by have := hinv.b0_le; omega)) (hP (hS hinv.reps_le) (hP (hS hinv.hits_le)
    le_rfl)))))))))))).trans (by have : 1 ≤ L := Nat.succ_pos _; omega)

private theorem matWalkNQM_exists_routines (var : WalkVariant) :
    Nonempty (Routines (matWalkNQM var) walkStart encBits fun w => Nat.log2 w.length + 1) := by
  let Q := matWalkNQM var
  have hquery : ComputableInSpaceWithOutput Q.query encWalkState encNat
      fun s => (encWalkState s).length := by
    space [Q, matWalkNQM, walkQuery, matWalkEntryOff]
  have hnext : ComputableInSpaceWithOutput Q.next (encProd encWalkState encReadChoice) encWalkState
      fun p => (encProd encWalkState encReadChoice p).length := by
    have hstep {β : Type} {encB : β ↪ List Bool} {SB : β → ℕ}
        {s : β → WalkState} {sym : β → Option Bool} {ch : β → Bool}
        (hs : ComputableInSpaceWithOutput s encB encWalkState SB)
        (hsym : ComputableInSpaceWithOutput sym encB (encSilentOption encBool) SB)
        (hch : ComputableInSpaceWithOutput ch encB encBool SB) :
        ComputableInSpaceWithOutput (fun x => walkNext var (s x) (sym x) (ch x))
          encB encWalkState SB := by
      have hsymT : ComputableInSpaceWithOutput (fun x => decide (sym x = some true))
          encB encBool SB := by space
      have hsymNat : ComputableInSpaceWithOutput (fun x => (decide (sym x = some true)).toNat)
          encB encNat SB := budget_finite (encC := encNat) Bool.toNat hsymT
      have hchNat : ComputableInSpaceWithOutput (fun x => (ch x).toNat) encB encNat SB :=
        budget_finite (encC := encNat) Bool.toNat hch
      have hesc : ComputableInSpaceWithOutput (fun x => walkEscapeIsHit var (s x).tag)
          encB encBool SB :=
        budget_finite (encC := encBool) (walkEscapeIsHit var) (by space)
      have hstay : ComputableInSpaceWithOutput (fun x => walkStayIsHit var (s x).tag (sym x))
          encB encBool SB :=
        budget_finite (encC := encBool) (fun p : Bool × Option Bool => walkStayIsHit var p.1 p.2)
          (budget_prod (by space) (budget_finite (encC := encOption encBool) id hsym))
      have hpr : ComputableInSpaceWithOutput (fun _ : β => decide (var = .pr)) encB encBool SB :=
        budget_const _
      have hbp : ComputableInSpaceWithOutput (fun _ : β => decide (var = .bpAmp)) encB encBool SB :=
        budget_const _
      space [walkNext, matWalkQueryLen]
    have hrc := snd encWalkState encReadChoice
    exact (hstep (fst encWalkState encReadChoice) (fst' hrc) (snd' hrc)).of_enc_eq
      fun ⟨_, _, _⟩ => rfl
  have hstart : ComputableInSpaceWithOutput walkStart encBits encWalkState
      fun w => Nat.log2 w.length + 1 :=
    encWalkState_mk_budget (budget_const 0) (inputLength_inSpace encBits) (budget_const 0)
      (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)
      (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0) (budget_const false)
  exact Q.exists_routines hquery hnext (by space [Q, matWalkNQM]) (by space [Q, matWalkNQM])
    walkStart (fun w => Nat.log2 w.length + 1) (fun _ => le_rfl) hstart
    (matWalkNQM_enc_length_le var)

/-- Compiled native fair-coin logspace Turing machine whose acceptance ratio equals
`nqmProb (matWalkNQM var) w (walkStart w) (walkFuel w.length)` on every input `w`. -/
theorem matWalkNQM_compiled (var : WalkVariant) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (P : MultiTapePTM k Bool State) (c : ℕ),
      ∀ w : List Bool,
        P.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)) ∧
          ∃ fuel, P.toNTM.RunsInTime w fuel ∧
            (P.acceptCoins w fuel : ℚ) / 2 ^ fuel =
              nqmProb (matWalkNQM var) w (walkStart w) (walkFuel w.length) := by
  obtain ⟨R⟩ := matWalkNQM_exists_routines var
  obtain ⟨L, d, hLd⟩ := R.exists_logSpace_polyClock (matWalkNQM_haltsWithin var)
  let : Finite R.SI := R.finiteI
  let : ∀ b', Finite (R.SP b') := R.finiteP
  let : Finite R.SF := R.finiteF
  refine ⟨R.k, Native.State R.SI R.SP R.SF, inferInstance, Native.table R.I R.P R.F R.C, L,
    fun w => ?_⟩
  obtain ⟨hspace, htime⟩ := hLd w
  exact ⟨hspace, polyClock d w.length, htime,
    table_acceptCoins_ratio R w htime (matWalkNQM_haltsWithin var w)⟩

/-! ### Pure functional semantics and exact `nqmProb` analysis -/

/-- Pure functional specification of the row-`u` half-edge scan (`modes 6..7`). -/
private def rowScan (w : List Bool) (K u tgt : ℕ) : ℕ → ℕ → Option ℕ
  | v, cum =>
    let e := matWalkEntry w K u v
    if cum ≤ tgt ∧ tgt < cum + e then some v
    else if v + 1 < K then rowScan w K u tgt (v + 1) (min (cum + e) 2)
    else none
termination_by v _ => K - v

private theorem rowScan_lt {w : List Bool} {K u tgt v cum B vNext : ℕ}
    (h : rowScan w K u tgt v cum = some vNext) (hv : v < B) (hK : K ≤ B) : vNext < B := by
  rw [rowScan.eq_def] at h
  dsimp only at h
  split_ifs at h with h1 h2
  · exact Option.some.inj h ▸ hv
  · exact rowScan_lt h (h2.trans_le hK) hK
termination_by K - v

/-- Pure functional single-trial hit probability from vertex `u` with `m` steps remaining. -/
private def walkTrialProb (var : WalkVariant) (w : List Bool) (K : ℕ) (tag : Bool) : ℕ → ℕ → ℚ
  | u, 0 => if walkStayIsHit var tag (w[matWalkEntryOff K u K]?) then 1 else 0
  | u, m + 1 =>
    let br (tgt : ℕ) : ℚ :=
      match rowScan w K u tgt 0 0 with
      | some vNext => walkTrialProb var w K tag vNext m
      | none => if walkEscapeIsHit var tag then 1 else 0
    (br 0 + br 1) / 2

/-- Single-trial walk probability always lies in `[0, 1]`. -/
private theorem walkTrialProb_bounds (var : WalkVariant) (w : List Bool) (K : ℕ) (tag : Bool)
    (u m : ℕ) : 0 ≤ walkTrialProb var w K tag u m ∧ walkTrialProb var w K tag u m ≤ 1 := by
  induction m generalizing u with
  | zero =>
    dsimp only [walkTrialProb]
    split_ifs <;> norm_num
  | succ m ih =>
    dsimp only [walkTrialProb]
    let br (tgt : ℕ) : ℚ := match rowScan w K u tgt 0 0 with
      | some vNext => walkTrialProb var w K tag vNext m
      | none => if walkEscapeIsHit var tag then 1 else 0
    have hbr (tgt : ℕ) : 0 ≤ br tgt ∧ br tgt ≤ 1 := by
      dsimp only [br]
      cases rowScan w K u tgt 0 0 with
      | some vNext => exact ih vNext
      | none => split_ifs <;> norm_num
    exact ⟨div_nonneg (add_nonneg (hbr 0).1 (hbr 1).1) (by norm_num),
      (div_le_one (by norm_num)).mpr ((add_le_add (hbr 0).2 (hbr 1).2).trans (by norm_num))⟩

/-- Required trial hits for `matWalkNQM var` to accept at `mode = 9`. -/
private def walkTargetHits (var : WalkVariant) (tag : Bool) : ℕ :=
  if var = .bpAmp then if tag then 5 else 7 else 1

/-- Initial number of walk trials launched at `mode = 3` (except `.pr` + `tag = false`). -/
private def walkInitReps (var : WalkVariant) (tag : Bool) : ℕ :=
  if var = .bpAmp then if tag then 11 else 7 else 1

private theorem walkRank_pos_of_lt {s : WalkState} (hm : s.mode ≤ 11) (hh : ¬ 10 ≤ s.mode) :
    0 < walkRank s := by
  interval_cases hm' : s.mode <;> simp [walkRank, hm']

private theorem nqmProb_det_step {σ : Type*} (Q : NondeterministicQueryMachine σ) (w : List Bool)
    {s s' : σ} (hh : Q.halted s = false) (hstep : ∀ b, Q.step w s b = s') (fuel : ℕ) :
    nqmProb Q w s (fuel + 1) = nqmProb Q w s' fuel := by
  rw [nqmProb_succ_of_not_halted Q w hh fuel, hstep false, hstep true]
  ring

private theorem nqmProb_det_step_eq (var : WalkVariant) (w : List Bool) {s s' : WalkState}
    (hh : ¬ 10 ≤ s.mode) (hstep : ∀ b, (matWalkNQM var).step w s b = s') (f : ℕ) :
    nqmProb (matWalkNQM var) w s (f + 1) = nqmProb (matWalkNQM var) w s' f :=
  nqmProb_det_step (matWalkNQM var) w (by simp [matWalkNQM, hh]) hstep f

private theorem nqmProb_fuel_indep (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hs : WalkInv w.length s) {f₁ f₂ : ℕ} (hf₁ : walkRank s ≤ f₁) (hf₂ : walkRank s ≤ f₂) :
    nqmProb (matWalkNQM var) w s f₁ = nqmProb (matWalkNQM var) w s f₂ := by
  generalize hr : walkRank s = r
  induction r using Nat.strong_induction_on generalizing s f₁ f₂ with
  | ind r ih =>
    by_cases hh : 10 ≤ s.mode
    · have hht : (matWalkNQM var).halted s = true := by simp [matWalkNQM, hh]
      rw [nqmProb_of_halted _ _ hht, nqmProb_of_halted _ _ hht]
    · have hhf : (matWalkNQM var).halted s = false := by simp [matWalkNQM, hh]
      have hpos : 0 < walkRank s := walkRank_pos_of_lt hs.mode_le hh
      obtain ⟨f₁, rfl⟩ : ∃ k, f₁ = k + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨f₂, rfl⟩ : ∃ k, f₂ = k + 1 := ⟨f₂ - 1, by omega⟩
      rw [nqmProb_succ_of_not_halted _ _ hhf, nqmProb_succ_of_not_halted _ _ hhf]
      have hsub (b : Bool) : nqmProb (matWalkNQM var) w ((matWalkNQM var).step w s b) f₁ =
          nqmProb (matWalkNQM var) w ((matWalkNQM var).step w s b) f₂ := by
        have hlt := walkRank_step_lt var w hs hh b
        exact ih _ (by omega) (walkInv_step var w hs b) (by omega) (by omega) rfl
      rw [hsub false, hsub true]

private theorem nqmProb_step_eq_of_det (var : WalkVariant) (w : List Bool) {s : WalkState}
    (s' : WalkState) (hs : WalkInv w.length s) (hh : ¬ 10 ≤ s.mode)
    (hstep : ∀ b, (matWalkNQM var).step w s b = s') {fuel : ℕ} (hf : walkRank s ≤ fuel) :
    nqmProb (matWalkNQM var) w s fuel = nqmProb (matWalkNQM var) w s' fuel := by
  have hpos : 0 < walkRank s := walkRank_pos_of_lt hs.mode_le hh
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  rw [nqmProb_det_step_eq var w hh hstep]
  have hlt := hstep false ▸ walkRank_step_lt var w hs hh false
  exact nqmProb_fuel_indep var w (hstep false ▸ walkInv_step var w hs false) (by omega) (by omega)

/-- Bundled invariant, rank, and `nqmProb` transport across one deterministic transition step. -/
private theorem nqmProb_det_step_inv (var : WalkVariant) (w : List Bool) {s : WalkState}
    (s' : WalkState) (hs : WalkInv w.length s) (hh : ¬ 10 ≤ s.mode)
    (hstep : ∀ b, (matWalkNQM var).step w s b = s') {fuel : ℕ} (hf : walkRank s ≤ fuel) :
    WalkInv w.length s' ∧ walkRank s' ≤ fuel ∧
      nqmProb (matWalkNQM var) w s fuel = nqmProb (matWalkNQM var) w s' fuel :=
  ⟨hstep false ▸ walkInv_step var w hs false,
    (hstep false ▸ (walkRank_step_lt var w hs hh false).le).trans hf,
    nqmProb_step_eq_of_det var w s' hs hh hstep hf⟩

private theorem step_mode4 (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hm : s.mode = 4) (b : Bool) :
    (matWalkNQM var).step w s b =
      if s.repsRem = 0 then { s with mode := 9 }
      else { s with mode := 5, u := s.iStart, stepRem := s.K } := by
  simp only [NondeterministicQueryMachine.step, matWalkNQM, walkNext, hm]
  norm_num only
  simp only [decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem step_mode5 (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hm : s.mode = 5) (b : Bool) :
    (matWalkNQM var).step w s b =
      if s.stepRem = 0 then { s with mode := 8 }
      else { s with mode := 6, tgt := b.toNat, v := 0, cum := 0 } := by
  simp only [NondeterministicQueryMachine.step, matWalkNQM, walkNext, hm]
  norm_num only
  simp only [decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem step_mode6 (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hm : s.mode = 6) (b : Bool) :
    (matWalkNQM var).step w s b =
      { s with mode := 7, b0 := (decide (w[matWalkEntryOff s.K s.u s.v]? = some true)).toNat } := by
  simp only [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, matWalkNQM,
    walkNext, walkQuery, hm]
  norm_num only
  simp only [decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem step_mode7 (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hm : s.mode = 7) (b : Bool) :
    let e := s.b0 + 2 * (decide (w[matWalkEntryOff s.K s.u s.v + 1]? = some true)).toNat
    (matWalkNQM var).step w s b =
      if s.cum ≤ s.tgt ∧ s.tgt < s.cum + e then
        { s with mode := 5, u := s.v, stepRem := s.stepRem - 1 }
      else if s.v + 1 < s.K then
        { s with mode := 6, v := s.v + 1, cum := min (s.cum + e) 2 }
      else
        { s with
          mode := 4, repsRem := s.repsRem - 1,
          hits := if walkEscapeIsHit var s.tag then s.hits + 1 else s.hits } := by
  simp only [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, matWalkNQM,
    walkNext, walkQuery, hm]
  norm_num only
  simp only [decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem step_mode8 (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hm : s.mode = 8) (b : Bool) :
    (matWalkNQM var).step w s b =
      { s with
        mode := 4, repsRem := s.repsRem - 1,
        hits := if walkStayIsHit var s.tag (w[matWalkEntryOff s.K s.u s.K]?) then s.hits + 1
          else s.hits } := by
  simp only [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, matWalkNQM,
    walkNext, walkQuery, hm]
  norm_num only
  simp only [decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem step_mode9 (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hm : s.mode = 9) (b : Bool) :
    (matWalkNQM var).step w s b =
      { s with mode := if decide (walkTargetHits var s.tag ≤ s.hits) then 10 else 11 } := by
  simp only [NondeterministicQueryMachine.step, matWalkNQM, walkNext, walkTargetHits, hm]
  norm_num only
  simp only [decide_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl

private theorem nqmProb_mode45_irrel (var : WalkVariant) (w : List Bool) (fuel : ℕ) :
    (∀ {s₁ s₂ : WalkState}, s₁.mode = 5 → s₂.mode = 5 →
      s₁.len = s₂.len → s₁.K = s₂.K → s₁.iStart = s₂.iStart → s₁.u = s₂.u →
      s₁.stepRem = s₂.stepRem → s₁.repsRem = s₂.repsRem → s₁.hits = s₂.hits → s₁.tag = s₂.tag →
      nqmProb (matWalkNQM var) w s₁ fuel = nqmProb (matWalkNQM var) w s₂ fuel) ∧
    (∀ {s₁ s₂ : WalkState}, s₁.mode = 4 → s₂.mode = 4 →
      s₁.len = s₂.len → s₁.K = s₂.K → s₁.iStart = s₂.iStart →
      s₁.repsRem = s₂.repsRem → s₁.hits = s₂.hits → s₁.tag = s₂.tag →
      nqmProb (matWalkNQM var) w s₁ fuel = nqmProb (matWalkNQM var) w s₂ fuel) := by
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    cases fuel with
    | zero =>
      constructor <;>
        exact fun hm1 hm2 _ _ _ _ => by intros; simp [nqmProb, matWalkNQM, hm1, hm2]
    | succ f =>
      constructor
      · intro s₁ s₂ hm1 hm2 hlen hK hiS hu hsr hrp hht htag
        by_cases h0 : s₁.stepRem = 0
        · rw [nqmProb_det_step_eq var w (by omega)
              (fun b => (step_mode5 var w hm1 b).trans (ite_eq_left h0)),
            nqmProb_det_step_eq var w (by omega)
              (fun b => (step_mode5 var w hm2 b).trans (ite_eq_left (hsr ▸ h0)))]
          cases f with
          | zero => simp [nqmProb, matWalkNQM]
          | succ f' =>
            rw [nqmProb_det_step_eq var w (s := { s₁ with mode := 8 }) (by simp)
                (step_mode8 var w rfl),
              nqmProb_det_step_eq var w (s := { s₂ with mode := 8 }) (by simp)
                (step_mode8 var w rfl)]
            exact (ih f' (by omega)).2 rfl rfl hlen hK hiS (congrArg (· - 1) hrp)
              (by dsimp only; rw [hK, hu, htag, hht]) htag
        · rw [nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM, hm1]),
            nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM, hm2])]
          have h6 (b : Bool) :
              nqmProb (matWalkNQM var) w ((matWalkNQM var).step w s₁ b) f =
              nqmProb (matWalkNQM var) w ((matWalkNQM var).step w s₂ b) f := by
            rw [(step_mode5 var w hm1 b).trans (ite_eq_right h0),
              (step_mode5 var w hm2 b).trans (ite_eq_right (hsr ▸ h0))]
            cases f with
            | zero => simp [nqmProb, matWalkNQM]
            | succ f₁ =>
              rw [nqmProb_det_step_eq var w
                  (s := { s₁ with mode := 6, tgt := b.toNat, v := 0, cum := 0 }) (by simp)
                  (step_mode6 var w rfl),
                nqmProb_det_step_eq var w
                  (s := { s₂ with mode := 6, tgt := b.toNat, v := 0, cum := 0 }) (by simp)
                  (step_mode6 var w rfl)]
              congr 1
              cases s₁
              cases s₂
              simp_all
          rw [h6 false, h6 true]
      · intro s₁ s₂ hm1 hm2 hlen hK hiS hrp hht htag
        by_cases h0 : s₁.repsRem = 0
        · rw [nqmProb_det_step_eq var w (by omega)
              (fun b => (step_mode4 var w hm1 b).trans (ite_eq_left h0)),
            nqmProb_det_step_eq var w (by omega)
              (fun b => (step_mode4 var w hm2 b).trans (ite_eq_left (hrp ▸ h0)))]
          cases f with
          | zero => simp [nqmProb, matWalkNQM]
          | succ f' =>
            rw [nqmProb_det_step_eq var w (s := { s₁ with mode := 9 }) (by simp)
                (step_mode9 var w rfl),
              nqmProb_det_step_eq var w (s := { s₂ with mode := 9 }) (by simp)
                (step_mode9 var w rfl), htag, hht]
            cases decide (walkTargetHits var s₂.tag ≤ s₂.hits) <;>
              simp [nqmProb_of_halted, matWalkNQM]
        · rw [nqmProb_det_step_eq var w (by omega)
              (fun b => (step_mode4 var w hm1 b).trans (ite_eq_right h0)),
            nqmProb_det_step_eq var w (by omega)
              (fun b => (step_mode4 var w hm2 b).trans (ite_eq_right (hrp ▸ h0)))]
          exact (ih f (Nat.lt_succ_self f)).1 rfl rfl hlen hK hiS hiS hK hrp hht htag

/-- Exact `nqmProb` reduction for the row-scan loop (`modes 6..7`) via `rowScan`. -/
private theorem nqmProb_mode6_eq (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hs : WalkInv w.length s) (hm : s.mode = 6) {fuel : ℕ} (hf : walkRank s ≤ fuel) :
    nqmProb (matWalkNQM var) w s fuel =
      match rowScan w s.K s.u s.tgt s.v s.cum with
      | some vNext =>
        nqmProb (matWalkNQM var) w { s with mode := 5, u := vNext, stepRem := s.stepRem - 1 } fuel
      | none =>
        let hits' := if walkEscapeIsHit var s.tag then s.hits + 1 else s.hits
        nqmProb (matWalkNQM var) w { s with mode := 4, repsRem := s.repsRem - 1, hits := hits' }
          fuel := by
  generalize hrem : s.K - s.v = rem
  induction rem using Nat.strong_induction_on generalizing s fuel with
  | ind rem ih =>
    let b0 := (decide (w[matWalkEntryOff s.K s.u s.v]? = some true)).toNat
    let s7 : WalkState := { s with mode := 7, b0 := b0 }
    obtain ⟨hs7inv, hr7, hprob6⟩ :=
      nqmProb_det_step_inv var w s7 hs (by omega) (step_mode6 var w hm) hf
    have hEeq : b0 + 2 * (decide (w[matWalkEntryOff s.K s.u s.v + 1]? = some true)).toNat =
        matWalkEntry w s.K s.u s.v := rfl
    rw [hprob6, rowScan.eq_def]
    dsimp only
    by_cases hmatch : s.cum ≤ s.tgt ∧ s.tgt < s.cum + matWalkEntry w s.K s.u s.v
    · rw [ite_eq_left hmatch, nqmProb_step_eq_of_det var w
        { s7 with mode := 5, u := s.v, stepRem := s.stepRem - 1 } hs7inv (by simp [s7])
        (fun b => (step_mode7 var w (s := s7) rfl b).trans (ite_eq_left hmatch)) hr7]
      exact (nqmProb_mode45_irrel var w fuel).1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · by_cases hvLt : s.v + 1 < s.K
      · simp only [hmatch, hvLt, ↓reduceIte]
        let s6' : WalkState :=
          { s with
            mode := 6, v := s.v + 1,
            cum := min (s.cum + matWalkEntry w s.K s.u s.v) 2, b0 := b0 }
        obtain ⟨hs6'inv, hr6', hprob7⟩ := nqmProb_det_step_inv var w s6' hs7inv (by simp [s7])
          (fun b => by
            simp only [step_mode7 var w (s := s7) rfl b, s7, s6', hEeq, hmatch, hvLt, ↓reduceIte])
          hr7
        rw [hprob7, ih (s6'.K - s6'.v) (by dsimp only [s6']; omega) hs6'inv rfl hr6' rfl]
        cases rowScan w s.K s.u s.tgt (s.v + 1) (min (s.cum + matWalkEntry w s.K s.u s.v) 2) with
        | some vNext =>
          exact (nqmProb_mode45_irrel var w fuel).1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        | none =>
          exact (nqmProb_mode45_irrel var w fuel).2 rfl rfl rfl rfl rfl rfl rfl rfl
      · simp only [hmatch, hvLt, ↓reduceIte]
        rw [nqmProb_step_eq_of_det var w
          { s7 with
            mode := 4, repsRem := s.repsRem - 1,
            hits := if walkEscapeIsHit var s.tag then s.hits + 1 else s.hits }
          hs7inv (by simp [s7])
          (fun b => by
            simp only [step_mode7 var w (s := s7) rfl b, s7, hEeq, hmatch, hvLt, ↓reduceIte]) hr7]
        exact (nqmProb_mode45_irrel var w fuel).2 rfl rfl rfl rfl rfl rfl rfl rfl

/-- Exact `nqmProb` reduction for a single `stepRem`-step random-walk trial (`mode 5`). -/
private theorem nqmProb_mode5_eq (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hs : WalkInv w.length s) (hm : s.mode = 5) {fuel : ℕ} (hf : walkRank s ≤ fuel) :
    let p := walkTrialProb var w s.K s.tag s.u s.stepRem
    let pHit := nqmProb (matWalkNQM var) w
      { s with mode := 4, repsRem := s.repsRem - 1, hits := s.hits + 1 } fuel
    let pMiss := nqmProb (matWalkNQM var) w
      { s with mode := 4, repsRem := s.repsRem - 1 } fuel
    nqmProb (matWalkNQM var) w s fuel = p * pHit + (1 - p) * pMiss := by
  generalize hsr : s.stepRem = m
  induction m generalizing s fuel with
  | zero =>
    let s8 : WalkState := { s with mode := 8 }
    obtain ⟨hs8inv, hr8, hprob5⟩ := nqmProb_det_step_inv var w s8 hs (by omega)
      (fun b => by simp only [step_mode5 var w hm b, hsr, ↓reduceIte, s8]) hf
    rw [hprob5, nqmProb_step_eq_of_det var w _ hs8inv (by simp [s8]) (step_mode8 var w rfl) hr8]
    dsimp only [walkTrialProb, s8]
    by_cases hhit : walkStayIsHit var s.tag (w[matWalkEntryOff s.K s.u s.K]?) = true <;>
      simp [hhit, hsr]
  | succ m ih =>
    have hpos : 0 < walkRank s := by simp [walkRank, hm]
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    dsimp only
    conv_lhs => rw [nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM, hm])]
    have hbranch (b : Bool) :
        let br : ℚ :=
          match rowScan w s.K s.u b.toNat 0 0 with
          | some vNext => walkTrialProb var w s.K s.tag vNext m
          | none => if walkEscapeIsHit var s.tag then 1 else 0
        nqmProb (matWalkNQM var) w ((matWalkNQM var).step w s b) f' =
          br * nqmProb (matWalkNQM var) w
            { s with mode := 4, repsRem := s.repsRem - 1, hits := s.hits + 1 } (f' + 1) +
          (1 - br) * nqmProb (matWalkNQM var) w
            { s with mode := 4, repsRem := s.repsRem - 1 } (f' + 1) := by
      have hst : (matWalkNQM var).step w s b =
          { s with mode := 6, tgt := b.toNat, v := 0, cum := 0 } := by
        simp only [step_mode5 var w hm b, hsr, Nat.add_one_ne_zero, ↓reduceIte]
      have hs6inv : WalkInv w.length { s with mode := 6, tgt := b.toNat, v := 0, cum := 0 } :=
        hst ▸ walkInv_step var w hs b
      have hr6 : walkRank { s with mode := 6, tgt := b.toNat, v := 0, cum := 0 } ≤ f' := by
        have := walkRank_step_lt var w hs (by omega) b
        rw [hst] at this
        omega
      rw [hst, nqmProb_fuel_indep var w hs6inv hr6 (hr6.trans (Nat.le_succ _)),
        nqmProb_mode6_eq var w hs6inv rfl (hr6.trans (Nat.le_succ _))]
      cases hsc : rowScan w s.K s.u b.toNat 0 0 with
      | some vNext =>
        have hinv5 : WalkInv w.length { s with mode := 5, u := vNext, stepRem := m } :=
          ⟨by dsimp; omega, hs.len_eq, hs.K_le, hs.iStart_le,
            Nat.lt_succ_iff.mp (rowScan_lt hsc (Nat.zero_lt_succ _) (Nat.le_succ _)), hs.v_le,
            by dsimp; have := hs.stepRem_le; omega, hs.cum_le, hs.tgt_le, hs.b0_le, hs.reps_le,
            hs.hits_le, fun _ _ => hs.reps_pos (by omega) (by omega),
            fun h _ => by dsimp at h; omega, fun _ _ => hs.reps_hits (by omega) (by omega)⟩
        have hr5 : walkRank { s with mode := 5, u := vNext, stepRem := m } ≤ f' + 1 := by
          simp only [walkRank, hm, hsr] at hf ⊢
          have := Nat.mul_le_mul_right (2 * s.len + 3) (Nat.le_add_right m 1)
          omega
        have h5eq := ih hinv5 rfl hr5 rfl
        let s5' : WalkState := { s with mode := 5, u := vNext, stepRem := m }
        dsimp only at h5eq ⊢
        rw [show s.stepRem - 1 = m by omega]
        refine ((nqmProb_mode45_irrel var w (f' + 1)).1
          (s₁ := { s with mode := 5, u := vNext, v := 0, stepRem := m, cum := 0, tgt := b.toNat })
          (s₂ := s5') rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (h5eq.trans ?_)
        congr 1 <;> apply congrArg <;>
          exact (nqmProb_mode45_irrel var w (f' + 1)).2 rfl rfl rfl rfl rfl rfl rfl rfl
      | none =>
        cases walkEscapeIsHit var s.tag <;>
          simp only [↓reduceIte, Bool.false_eq_true, one_mul, sub_self, zero_mul, add_zero,
            sub_zero, zero_add] <;>
          exact (nqmProb_mode45_irrel var w (f' + 1)).2 rfl rfl rfl rfl rfl rfl rfl rfl
    dsimp only [walkTrialProb]
    rw [hbranch false, hbranch true]
    simp only [Bool.toNat_false, Bool.toNat_true, ← hsr]
    ring

/-- Exact `nqmProb` reduction for the independent-trials loop (`mode 4`) via `binTail`. -/
private theorem nqmProb_mode4_eq (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hs : WalkInv w.length s) (hm : s.mode = 4) {fuel : ℕ} (hf : walkRank s ≤ fuel) :
    nqmProb (matWalkNQM var) w s fuel =
      binTail s.repsRem (walkTargetHits var s.tag - s.hits)
        (walkTrialProb var w s.K s.tag s.iStart s.K) := by
  generalize hr : s.repsRem = r
  induction r generalizing s fuel with
  | zero =>
    let s9 : WalkState := { s with mode := 9 }
    obtain ⟨hs9inv, hr9, hprob4⟩ := nqmProb_det_step_inv var w s9 hs (by omega)
      (fun b => by simp only [step_mode4 var w hm b, hr, ↓reduceIte, s9]) hf
    rw [hprob4, nqmProb_step_eq_of_det var w _ hs9inv (by simp [s9]) (step_mode9 var w rfl) hr9]
    have hpass : walkTargetHits var s.tag - s.hits = 0 ↔
        decide (walkTargetHits var s.tag ≤ s.hits) = true := by
      simp [Nat.sub_eq_zero_iff_le]
    cases hp : decide (walkTargetHits var s.tag ≤ s.hits) <;>
      rw [nqmProb_of_halted _ _ (by simp [matWalkNQM])]
    · have hne : walkTargetHits var s.tag - s.hits ≠ 0 := fun h => by
        rw [hpass.mp h] at hp
        cases hp
      simp [matWalkNQM, binTail, hne]
    · simp [matWalkNQM, binTail, hpass.mpr hp]
  | succ r ih =>
    let s5 : WalkState := { s with mode := 5, u := s.iStart, stepRem := s.K }
    obtain ⟨hs5inv, hr5, hprob4⟩ := nqmProb_det_step_inv var w s5 hs (by omega)
      (fun b => by simp only [step_mode4 var w hm b, hr, Nat.add_one_ne_zero, ↓reduceIte, s5]) hf
    rw [hprob4, nqmProb_mode5_eq var w hs5inv rfl hr5]
    have hrepLe := hs.reps_le
    have hrh := hs.reps_hits (by omega) (by omega)
    have hinvNext (h' : ℕ) (hh' : h' ≤ 11) (hrh' : r + h' ≤ 11) :
        WalkInv w.length { s5 with mode := 4, repsRem := r, hits := h' } :=
      ⟨by dsimp; omega, hs.len_eq, hs.K_le, hs.iStart_le, hs.iStart_le, hs.v_le, le_rfl, hs.cum_le,
        hs.tgt_le, hs.b0_le, by dsimp; omega, hh', fun h _ => by dsimp at h; omega,
        fun h _ => by dsimp at h; omega, fun _ _ => hrh'⟩
    have hrankR (h' : ℕ) : walkRank { s5 with mode := 4, repsRem := r, hits := h' } ≤ fuel := by
      simp only [walkRank, hm, hr, s5] at hf ⊢
      have := Nat.mul_le_mul_right (s.len * (2 * s.len + 3) + 5) (Nat.le_add_right r 1)
      omega
    rw [show s5.repsRem - 1 = r by dsimp only [s5]; omega,
      ih (hinvNext (s.hits + 1) (by omega) (by omega)) rfl (hrankR _) rfl,
      ih (hinvNext s.hits hs.hits_le (by omega)) rfl (hrankR _) rfl]
    simp only [s5, binTail, show walkTargetHits var s.tag - (s.hits + 1) =
      (walkTargetHits var s.tag - s.hits) - 1 by omega]

private theorem nqmProb_mode0_loop (var : WalkVariant) (w : List Bool) (k : ℕ)
    (hlt : ∀ j < k, matWalkQueryLen j < w.length) :
    let sk : WalkState := { walkStart w with K := k }
    WalkInv w.length sk ∧ walkRank sk ≤ walkFuel w.length ∧
      nqmProb (matWalkNQM var) w (walkStart w) (walkFuel w.length) =
        nqmProb (matWalkNQM var) w sk (walkFuel w.length) := by
  induction k with
  | zero => exact ⟨walkInv_start w, walkRank_start_le_fuel w, rfl⟩
  | succ k ih =>
    obtain ⟨hinvK, hrK, heqK⟩ := ih fun j hj => hlt j (by omega)
    obtain ⟨hinv', hr', hprob'⟩ := nqmProb_det_step_inv var w { walkStart w with K := k + 1 }
      hinvK (by simp [walkStart])
      (fun _ => by
        simp [NondeterministicQueryMachine.step, matWalkNQM, walkStart, walkNext,
          hlt k (Nat.lt_succ_self k)]) hrK
    exact ⟨hinv', hr', heqK.trans hprob'⟩

private theorem nqmProb_mode2_loop (var : WalkVariant) (w : List Bool) {s2 : WalkState}
    (hs2 : WalkInv w.length s2) (hm : s2.mode = 2) (hv0 : s2.v = 0)
    (hr2 : walkRank s2 ≤ walkFuel w.length) (j : ℕ) (hjK : j ≤ s2.K)
    (htr : ∀ i < j, w[1 + i]? = some true) :
    let sj : WalkState := { s2 with v := j }
    WalkInv w.length sj ∧ walkRank sj ≤ walkFuel w.length ∧
      nqmProb (matWalkNQM var) w s2 (walkFuel w.length) =
        nqmProb (matWalkNQM var) w sj (walkFuel w.length) := by
  induction j with
  | zero =>
    have heq : { s2 with v := 0 } = s2 := by
      rcases s2 with ⟨_, _, _, _, _, v, _, _, _, _, _, _, _⟩; dsimp only at hv0; subst hv0; rfl
    exact heq.symm ▸ ⟨hs2, hr2, rfl⟩
  | succ j ih =>
    obtain ⟨hinvJ, hrJ, heqJ⟩ := ih (by omega) fun i hi => htr i (by omega)
    obtain ⟨hinv', hr', hprob'⟩ := nqmProb_det_step_inv var w { s2 with v := j + 1 }
      hinvJ (by simp [hm])
      (fun _ => by
        simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext,
          NondeterministicQueryMachine.read, walkQuery, show j < s2.K by omega,
          htr j (Nat.lt_succ_self j)]) hrJ
    exact ⟨hinv', hr', heqJ.trans hprob'⟩

/-- Exact `nqmProb` reduction for the trial-launch dispatch (`mode 3`). -/
private theorem nqmProb_mode3_eq (var : WalkVariant) (w : List Bool) {s3 : WalkState}
    (hs3 : WalkInv w.length s3) (hm : s3.mode = 3) {fuel : ℕ} (hf : walkRank s3 ≤ fuel) :
    nqmProb (matWalkNQM var) w s3 fuel =
      let p := walkTrialProb var w s3.K s3.tag s3.iStart s3.K
      if var = .pr ∧ s3.tag = false then (1 + p) / 2
      else binTail (walkInitReps var s3.tag) (walkTargetHits var s3.tag) p := by
  by_cases hpr : var = .pr ∧ s3.tag = false
  · rcases hpr with ⟨rfl, htag⟩
    simp only [htag, and_self, ↓reduceIte]
    have hpos3 : 0 < walkRank s3 := by simp [walkRank, hm]
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    rw [nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM, hm])]
    have h3f : (matWalkNQM .pr).step w s3 false = { s3 with mode := 10 } := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, htag]
    have h3t : (matWalkNQM .pr).step w s3 true =
        { s3 with mode := 4, repsRem := 1, hits := 0 } := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, htag]
    have hinv4 : WalkInv w.length { s3 with mode := 4, repsRem := 1, hits := 0 } :=
      h3t ▸ walkInv_step .pr w hs3 true
    have hr4 : walkRank { s3 with mode := 4, repsRem := 1, hits := 0 } ≤ f' := by
      have := walkRank_step_lt .pr w hs3 (by omega) true
      rw [h3t] at this
      omega
    rw [h3f, h3t, nqmProb_of_halted _ _ (by simp [matWalkNQM]),
      nqmProb_mode4_eq .pr w hinv4 rfl hr4]
    simp [matWalkNQM, walkTargetHits, binTail, htag]
  · simp only [hpr, ↓reduceIte]
    let s4 : WalkState :=
      { s3 with mode := 4, repsRem := walkInitReps var s3.tag, hits := 0 }
    obtain ⟨hinv4, hr4, hprob3⟩ := nqmProb_det_step_inv var w s4 hs3 (by omega)
      (fun _ => by
        simp [NondeterministicQueryMachine.step, matWalkNQM, hm, s4, walkNext, hpr,
          walkInitReps, decide_eq_true_eq])
      hf
    rw [hprob3, nqmProb_mode4_eq var w hinv4 rfl hr4]
    simp [s4]

/-- Exact prefix-parsing and walk-probability decomposition of `matWalkNQM var`. -/
private theorem nqmProb_prefix_decomp (var : WalkVariant) (w : List Bool) :
    (¬ ∃ K ≥ 1, w.length = matWalkQueryLen K ∧ ∃ j < K, w[1 + j]? ≠ some true) ∧
      nqmProb (matWalkNQM var) w (walkStart w) (walkFuel w.length) = 0 ∨
    ∃ (K iStart : ℕ), 1 ≤ K ∧ w.length = matWalkQueryLen K ∧ iStart < K ∧
      (∀ j < iStart, w[1 + j]? = some true) ∧ w[1 + iStart]? ≠ some true ∧
      nqmProb (matWalkNQM var) w (walkStart w) (walkFuel w.length) =
        let p := walkTrialProb var w K (matWalkTag w) iStart K
        if var = .pr ∧ matWalkTag w = false then (1 + p) / 2
        else binTail (walkInitReps var (matWalkTag w)) (walkTargetHits var (matWalkTag w)) p := by
  have hP : ∃ k, w.length ≤ matWalkQueryLen k :=
    ⟨w.length, (Nat.le_succ _).trans (succ_le_matWalkQueryLen w.length)⟩
  let K := Nat.find hP
  have hKle : w.length ≤ matWalkQueryLen K := Nat.find_spec hP
  have hKmin : ∀ j < K, matWalkQueryLen j < w.length := fun j hj => not_le.mp (Nat.find_min hP hj)
  obtain ⟨hinvK, hrK, heqK⟩ := nqmProb_mode0_loop var w K hKmin
  by_cases hvalidK : 1 ≤ K ∧ matWalkQueryLen K = w.length
  · let s1 : WalkState := { walkStart w with mode := 1, K := K }
    obtain ⟨hinv1, hr1, hprob0⟩ := nqmProb_det_step_inv var w s1 hinvK (by simp [walkStart])
      (fun _ => by
        simp [NondeterministicQueryMachine.step, matWalkNQM, walkStart, walkNext, hvalidK, s1]) hrK
    let s2 : WalkState := { s1 with mode := 2, tag := matWalkTag w, v := 0 }
    obtain ⟨hinv2, hr2, hprob1⟩ := nqmProb_det_step_inv var w s2 hinv1 (by simp [s1])
      (fun _ => by
        have htag : decide (w[0]? = some true) = matWalkTag w := by
          rcases h : w[0]? with _ | (_ | _) <;> simp [matWalkTag, h]
        simp [NondeterministicQueryMachine.step, matWalkNQM, s1, s2, walkNext,
          NondeterministicQueryMachine.read, walkQuery, htag]) hr1
    by_cases hexFalse : ∃ j < K, w[1 + j]? ≠ some true
    · right
      let iStart := Nat.find hexFalse
      have hiSpec : iStart < K ∧ w[1 + iStart]? ≠ some true := Nat.find_spec hexFalse
      have hiPrev : ∀ j < iStart, w[1 + j]? = some true := fun j hj =>
        by_contra fun hne => Nat.find_min hexFalse hj ⟨hj.trans hiSpec.1, hne⟩
      obtain ⟨hinvI, hrI, heqI⟩ :=
        nqmProb_mode2_loop var w hinv2 rfl rfl hr2 iStart hiSpec.1.le hiPrev
      let s3 : WalkState := { s2 with mode := 3, v := iStart, iStart := iStart }
      obtain ⟨hinv3, hr3, hprob2⟩ := nqmProb_det_step_inv var w s3 hinvI (by simp [s2])
        (fun _ => by
          simp [NondeterministicQueryMachine.step, matWalkNQM, s2, s1, s3, walkNext,
            NondeterministicQueryMachine.read, walkQuery, hiSpec.1, hiSpec.2]) hrI
      exact ⟨K, iStart, hvalidK.1, hvalidK.2.symm, hiSpec.1, hiPrev, hiSpec.2, by
        rw [heqK, hprob0, hprob1, heqI, hprob2, nqmProb_mode3_eq var w hinv3 rfl hr3]⟩
    · left
      obtain ⟨hinvEnd, hrEnd, heqEnd⟩ := nqmProb_mode2_loop var w hinv2 rfl rfl hr2 K le_rfl
        fun j hj => by_contra fun hne => hexFalse ⟨j, hj, hne⟩
      refine ⟨fun ⟨K', _, hlen', hex'⟩ => hexFalse
          (matWalkQueryLen_injective (hlen'.symm.trans hvalidK.2.symm) ▸ hex'), ?_⟩
      rw [heqK, hprob0, hprob1, heqEnd,
        nqmProb_step_eq_of_det var w { s2 with mode := 11, v := K } hinvEnd (by simp [s2])
          (fun _ => by simp [NondeterministicQueryMachine.step, matWalkNQM, s2, s1, walkNext])
          hrEnd,
        nqmProb_of_halted _ _ (by simp [matWalkNQM])]
      simp [matWalkNQM]
  · left
    refine ⟨fun ⟨K', hK1, hlen', _⟩ => hvalidK ?_, ?_⟩
    · have hKK : K' = K := le_antisymm
        (not_lt.mp fun hgt => not_le.mpr (matWalkQueryLen_strictMono hgt) (hlen' ▸ hKle))
        (not_lt.mp fun hlt => not_lt.mpr (hlen' ▸ le_rfl) (hKmin K' hlt))
      exact ⟨hKK ▸ hK1, hKK ▸ hlen'.symm⟩
    · rw [heqK, nqmProb_step_eq_of_det var w { walkStart w with mode := 11, K := K } hinvK
          (by simp [walkStart])
          (fun _ => by
            simp [NondeterministicQueryMachine.step, matWalkNQM, walkStart, walkNext,
              not_lt.mpr hKle, hvalidK]) hrK,
        nqmProb_of_halted _ _ (by simp [matWalkNQM])]
      simp [matWalkNQM]

/-! ### Exact matrix-power evaluation on `encMatWalkQuery tag K iStart A` -/

/-- Value assigned to a `rowScan` result by vertex continuation `f` and escape value `esc`. -/
private def rowScanVal {K : ℕ} (w : List Bool) (u : Fin K) (f : Fin K → ℚ) (esc : ℚ)
    (tgt v cum : ℕ) : ℚ :=
  match rowScan w K u.val tgt v cum with
  | some j => if hj : j < K then f ⟨j, hj⟩ else esc
  | none => esc

/-- One-column algebraic step for the two-branch half-edge scan (`c + e ≤ 2`). -/
private theorem rowScan_step_split {c e : ℕ} (hce : c + e ≤ 2) (fv g0 g1 : ℚ) :
    (if c ≤ 0 then if c ≤ 0 ∧ 0 < c + e then fv else g0 else 0) +
      (if c ≤ 1 then if c ≤ 1 ∧ 1 < c + e then fv else g1 else 0) =
    (e : ℚ) * fv + ((if c + e ≤ 0 then g0 else 0) + if c + e ≤ 1 then g1 else 0) := by
  have hc : c ≤ 2 := by omega
  have he : e ≤ 2 := by omega
  interval_cases c <;> interval_cases e <;> first | omega | (norm_num; done) | (norm_num; ring)

/-- Exact two-branch expectation identity for `rowScan` on any row with sum `≤ 2`. -/
private theorem rowScan_sum_eq {K : ℕ} (w : List Bool) (u : Fin K)
    (hrow : ∑ j : Fin K, matWalkEntry w K u.val j.val ≤ 2) (f : Fin K → ℚ) (esc : ℚ) :
    rowScanVal w u f esc 0 0 0 + rowScanVal w u f esc 1 0 0 =
      (∑ j : Fin K, (matWalkEntry w K u.val j.val : ℚ) * f j) +
        (2 - (∑ j : Fin K, (matWalkEntry w K u.val j.val : ℚ))) * esc := by
  have htot : ∑ j ∈ Finset.range K, matWalkEntry w K u.val j ≤ 2 := by
    rwa [← Fin.sum_univ_eq_sum_range (fun j => matWalkEntry w K u.val j) K]
  let tail (tgt v c : ℕ) : ℚ := if v < K then rowScanVal w u f esc tgt v c else esc
  have hstepVal (v c tgt : ℕ) (hv : v < K) (hce : c + matWalkEntry w K u.val v ≤ 2) :
      tail tgt v c =
        if c ≤ tgt ∧ tgt < c + matWalkEntry w K u.val v then f ⟨v, hv⟩
        else tail tgt (v + 1) (c + matWalkEntry w K u.val v) := by
    simp only [tail, hv, ↓reduceIte, rowScanVal]
    rw [rowScan.eq_def]
    dsimp only
    split_ifs with h1 h2
    · simp [hv]
    · simp [Nat.min_eq_left hce]
    · simp
  let term (i : ℕ) : ℚ :=
    if hi : i < K then (matWalkEntry w K u.val i : ℚ) * f ⟨i, hi⟩ else 0
  have haux : ∀ (rem v : ℕ) (hv : v ≤ K), K - v = rem →
      let c := ∑ i ∈ Finset.range v, matWalkEntry w K u.val i
      (if c ≤ 0 then tail 0 v c else 0) + (if c ≤ 1 then tail 1 v c else 0) =
        (∑ i ∈ Finset.Ico v K, term i) +
          (2 - (∑ i ∈ Finset.range K, (matWalkEntry w K u.val i : ℚ))) * esc := by
    intro rem
    induction rem with
    | zero =>
      intro v hv hrem
      have hvK : v = K := by omega
      subst v
      set c := ∑ i ∈ Finset.range K, matWalkEntry w K u.val i
      have hcast : (∑ i ∈ Finset.range K, (matWalkEntry w K u.val i : ℚ)) = (c : ℚ) :=
        (Nat.cast_sum ..).symm
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add, tail, lt_irrefl, ↓reduceIte, hcast]
      change (if c ≤ 0 then esc else 0) + (if c ≤ 1 then esc else 0) = (2 - (c : ℚ)) * esc
      have hc : c ≤ 2 := htot
      interval_cases c <;> simp <;> ring
    | succ rem ih =>
      intro v hv hrem
      have hvLt : v < K := by omega
      set c := ∑ i ∈ Finset.range v, matWalkEntry w K u.val i
      set e := matWalkEntry w K u.val v
      have hpref : ∑ i ∈ Finset.range (v + 1), matWalkEntry w K u.val i = c + e :=
        Finset.sum_range_succ _ _
      have hce : c + e ≤ 2 :=
        hpref ▸ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans htot
      have hih := ih (v + 1) (by omega) (by omega)
      dsimp only at hih ⊢
      rw [hpref] at hih
      rw [← Finset.insert_Ico_succ_left_eq_Ico hvLt, Finset.sum_insert (by simp),
        Order.succ_eq_add_one, add_assoc, ← hih, hstepVal v c 0 hvLt hce, hstepVal v c 1 hvLt hce]
      dsimp only [term]
      rw [dite_eq_left hvLt]
      exact rowScan_step_split hce (f ⟨v, hvLt⟩) (tail 0 (v + 1) (c + e)) (tail 1 (v + 1) (c + e))
  have h0 := haux K 0 (Nat.zero_le K) (Nat.sub_zero K)
  simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le, ↓reduceIte, tail, Fin.pos u] at h0
  rw [h0, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range _ K,
    ← Fin.sum_univ_eq_sum_range (fun i => (matWalkEntry w K u.val i : ℚ)) K]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp [term, j.isLt]

/-- Closed-form matrix-power evaluation of `walkTrialProb` for any submatrix `C` with row sums
`≤ 2`. -/
private theorem walkTrialProb_eq_matrix (var : WalkVariant) {K : ℕ} (w : List Bool) (tag : Bool)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, matWalkEntry w K u.val v.val ≤ 2) (m : ℕ) (u : Fin K) :
    let C : Matrix (Fin K) (Fin K) ℕ := Matrix.of fun i j => matWalkEntry w K i.val j.val
    let stayVec : Fin K → ℕ :=
      fun i => if walkStayIsHit var tag (w[matWalkEntryOff K i.val K]?) then 1 else 0
    walkTrialProb var w K tag u.val m =
      if walkEscapeIsHit var tag then
        ((C ^ m *ᵥ stayVec) u : ℚ) / 2 ^ m + (1 - ((C ^ m *ᵥ fun _ => 1) u : ℚ) / 2 ^ m)
      else
        ((C ^ m *ᵥ stayVec) u : ℚ) / 2 ^ m := by
  intro C stayVec
  let esc : ℚ := if walkEscapeIsHit var tag then 1 else 0
  suffices h : ∀ m (u : Fin K), walkTrialProb var w K tag u.val m =
      ((C ^ m *ᵥ stayVec) u : ℚ) / 2 ^ m + esc * (1 - ((C ^ m *ᵥ fun _ => 1) u : ℚ) / 2 ^ m) by
    rw [h m u]
    dsimp only [esc]
    split_ifs <;> ring
  intro m
  induction m with
  | zero =>
    intro u
    simp only [walkTrialProb, pow_zero, Matrix.one_mulVec, stayVec, Nat.cast_one, div_one, sub_self,
      mul_zero, add_zero]
    split_ifs <;> simp
  | succ m ih =>
    intro u
    dsimp only [walkTrialProb]
    let f : Fin K → ℚ := fun v => walkTrialProb var w K tag v.val m
    have hbr (tgt : ℕ) :
        (match rowScan w K u.val tgt 0 0 with
          | some vNext => walkTrialProb var w K tag vNext m
          | none => esc) = rowScanVal w u f esc tgt 0 0 := by
      dsimp only [rowScanVal]
      cases hsc : rowScan w K u.val tgt 0 0 with
      | none => rfl
      | some vNext => simp [rowScan_lt hsc (Fin.pos u) le_rfl, f]
    rw [hbr 0, hbr 1, rowScan_sum_eq w u (hrow u) f esc]
    have h2m : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hmul (g : Fin K → ℕ) :
        ((C ^ (m + 1) *ᵥ g) u : ℚ) =
          ∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ) * ((C ^ m *ᵥ g) v : ℚ) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, C, Matrix.of_apply, Nat.cast_sum, Nat.cast_mul]
    have hsumF : ∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ) * f v =
        ((C ^ (m + 1) *ᵥ stayVec) u : ℚ) / 2 ^ m +
          esc * ((∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ)) -
            ((C ^ (m + 1) *ᵥ fun _ => 1) u : ℚ) / 2 ^ m) := by
      simp only [f, ih, mul_add, mul_left_comm _ esc, mul_sub, mul_one, mul_div_assoc',
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        ← hmul, mul_comm _ esc]
    rw [hsumF, pow_succ']
    field_simp [h2m]
    ring

/-- Uniqueness of the decoded prefix `(K, iStart)` on any valid query bitstring `w`. -/
private theorem matWalk_prefix_unique {w : List Bool} {K₁ K₂ i₁ i₂ : ℕ}
    (hlen : matWalkQueryLen K₁ = matWalkQueryLen K₂)
    (hprev₁ : ∀ j < i₁, w[1 + j]? = some true) (hfalse₁ : w[1 + i₁]? ≠ some true)
    (hprev₂ : ∀ j < i₂, w[1 + j]? = some true) (hfalse₂ : w[1 + i₂]? ≠ some true) :
    K₁ = K₂ ∧ i₁ = i₂ :=
  ⟨matWalkQueryLen_injective hlen, by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd (hprev₂ i₁ hlt) hfalse₁
    · rfl
    · exact absurd (hprev₁ i₂ hgt) hfalse₂⟩

/-- Exact `nqmProb` of `matWalkNQM var` on a well-formed encoded matrix-walk query
`encMatWalkQuery tag K iStart A` whose `K × K` submatrix `C` has row sums `≤ 2`. -/
theorem nqmProb_encMatWalkQuery (var : WalkVariant) (tag : Bool) {K : ℕ}
    (iStart : Fin K) (A : Fin (K + 1) → Fin (K + 1) → Fin 3)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, (A u.castSucc v.castSucc).val ≤ 2) :
    let w := encMatWalkQuery tag K iStart.val A
    let C : Matrix (Fin K) (Fin K) ℕ := Matrix.of fun i j => (A i.castSucc j.castSucc).val
    let e : Fin K → ℕ := fun i => (A i.castSucc (Fin.last K)).val % 2
    let pStay : ℚ := ((C ^ K *ᵥ fun _ => 1) iStart : ℚ) / 2 ^ K
    let pAcc : ℚ := ((C ^ K *ᵥ e) iStart : ℚ) / 2 ^ K
    nqmProb (matWalkNQM var) w (walkStart w) (walkFuel w.length) =
      match var with
      | .reach => if tag then pAcc else 1 - pStay
      | .pr => if tag then pAcc else (1 + (1 - pStay)) / 2
      | .bpSingle => if tag then pAcc else pStay
      | .bpAmp => if tag then binTail 11 5 pAcc else binTail 7 7 pStay := by
  intro w C e pStay pAcc
  rcases nqmProb_prefix_decomp var w with ⟨hno, _⟩ |
    ⟨K', iStart', _, hlen', _, hiPrev', hiFalse', hprob⟩
  · exact absurd ⟨K, Fin.pos iStart, length_encMatWalkQuery tag K iStart.val A, iStart.val,
      iStart.isLt, by simp [w, iStart.isLt]⟩ hno
  · obtain ⟨hK, hi⟩ := matWalk_prefix_unique (i₂ := iStart.val)
      (hlen'.symm.trans (length_encMatWalkQuery ..)) hiPrev' hiFalse'
      (fun j hj => by simp [w, hj.trans iStart.isLt, hj]) (by simp [w, iStart.isLt])
    subst K'
    subst iStart'
    have hCeq : (Matrix.of fun i j : Fin K => matWalkEntry w K i.val j.val) = C :=
      Matrix.ext fun i j => matWalkEntry_encMatWalkQuery tag K iStart.val A i.castSucc j.castSucc
    have hrow' : ∀ u : Fin K, ∑ v : Fin K, matWalkEntry w K u.val v.val ≤ 2 := fun u => by
      have h : ∀ v : Fin K, matWalkEntry w K u.val v.val = (A u.castSucc v.castSucc).val :=
        fun v => matWalkEntry_encMatWalkQuery tag K iStart.val A u.castSucc v.castSucc
      simpa only [h] using hrow u
    have htrial := walkTrialProb_eq_matrix var w tag hrow' K iStart
    dsimp only at htrial
    rw [hCeq] at htrial
    have hstayVec : (fun i : Fin K =>
        if walkStayIsHit var tag (w[matWalkEntryOff K i.val K]?) then 1 else 0) =
        if tag then e
        else if var = .bpSingle ∨ var = .bpAmp then (fun _ => 1) else (fun _ => 0) := by
      funext i
      have h0 := (getElem?_encMatWalkQuery_entry tag K iStart.val A i.castSucc (Fin.last K)).1
      simp only [Fin.val_castSucc, Fin.val_last] at h0
      cases tag with
      | true =>
        simp only [walkStayIsHit, ↓reduceIte, w, h0, e]
        have hlt : (A i.castSucc (Fin.last K)).val % 2 < 2 := Nat.mod_lt _ (by decide)
        interval_cases (A i.castSucc (Fin.last K)).val % 2 <;> simp
      | false => cases var <;> simp [walkStayIsHit]
    rw [hprob, matWalkTag_encMatWalkQuery, htrial, hstayVec]
    have hmul0 : ((C ^ K *ᵥ fun _ : Fin K => (0 : ℕ)) iStart) = 0 := by
      simp [Matrix.mulVec, dotProduct]
    cases var <;> cases tag <;>
      simp [walkEscapeIsHit, walkInitReps, walkTargetHits, binTail, pStay, pAcc, hmul0]

/-- Exact amplification identity relating `matWalkNQM .bpAmp` to `matWalkNQM .bpSingle` on EVERY
bitstring `w : List Bool` (valid or malformed). -/
theorem nqmProb_bpAmp_eq_bpSingle (w : List Bool) :
    let p := nqmProb (matWalkNQM .bpSingle) w (walkStart w) (walkFuel w.length)
    0 ≤ p ∧ p ≤ 1 ∧
      nqmProb (matWalkNQM .bpAmp) w (walkStart w) (walkFuel w.length) =
        if matWalkTag w then binTail 11 5 p else p ^ 7 := by
  rcases nqmProb_prefix_decomp .bpSingle w with ⟨hno, h0⟩ |
    ⟨K, iStart, hK1, hlen, hiLt, hiPrev, hiFalse, hps⟩
  · rcases nqmProb_prefix_decomp .bpAmp w with ⟨_, h0A⟩ |
      ⟨K, iStart, hK1, hlen, hiLt, _, hiFalse, _⟩
    · refine ⟨by rw [h0], by rw [h0]; norm_num, ?_⟩
      rw [h0, h0A]
      cases matWalkTag w <;> simp [binTail_zero_prob]
    · exact absurd ⟨K, hK1, hlen, iStart, hiLt, hiFalse⟩ hno
  · rcases nqmProb_prefix_decomp .bpAmp w with ⟨hnoA, _⟩ |
      ⟨K', iStart', _, hlen', _, hiPrev', hiFalse', hpa⟩
    · exact absurd ⟨K, hK1, hlen, iStart, hiLt, hiFalse⟩ hnoA
    · obtain ⟨hK, hi⟩ := matWalk_prefix_unique (hlen'.symm.trans hlen) hiPrev' hiFalse'
        hiPrev hiFalse
      subst K'
      subst iStart'
      have hwtEq (u m : ℕ) : walkTrialProb .bpAmp w K (matWalkTag w) u m =
          walkTrialProb .bpSingle w K (matWalkTag w) u m := by
        induction m generalizing u with
        | zero => simp [walkTrialProb, walkStayIsHit]
        | succ m ih =>
          simp only [walkTrialProb, walkEscapeIsHit, reduceCtorEq, decide_false, Bool.or_self,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          cases rowScan w K u 0 0 0 <;> cases rowScan w K u 1 0 0 <;> simp [ih]
      have hpB := walkTrialProb_bounds .bpSingle w K (matWalkTag w) iStart K
      simp only [reduceCtorEq, false_and, ↓reduceIte, walkInitReps, walkTargetHits] at hps hpa
      have hps' : nqmProb (matWalkNQM .bpSingle) w (walkStart w) (walkFuel w.length) =
          walkTrialProb .bpSingle w K (matWalkTag w) iStart K := by
        simpa [binTail_self_pow] using hps
      refine ⟨hps' ▸ hpB.1, hps' ▸ hpB.2, ?_⟩
      rw [hpa, hwtEq, ← hps']
      cases matWalkTag w <;> simp [binTail_self_pow]

end Cslib.Complexity
