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
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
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
private theorem matWalkQueryLen_strictMono : StrictMono matWalkQueryLen := by
  intro a b hab
  dsimp only [matWalkQueryLen]
  nlinarith

/-- `matWalkQueryLen` uniquely determines `K`. -/
private theorem matWalkQueryLen_injective : Function.Injective matWalkQueryLen :=
  matWalkQueryLen_strictMono.injective

/-- Lower bound `K + 1 ≤ matWalkQueryLen K`. -/
theorem succ_le_matWalkQueryLen (K : ℕ) : K + 1 ≤ matWalkQueryLen K := by
  dsimp only [matWalkQueryLen]
  nlinarith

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
  have hidx : idx < (K + 1) * (K + 1) := by
    have hu : u.val + 1 ≤ K + 1 := u.isLt
    have hv : v.val < K + 1 := v.isLt
    dsimp only [idx]
    nlinarith
  have hdiv : idx / (K + 1) = u.val := by
    dsimp only [idx]
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos K), Nat.div_eq_of_lt v.isLt, add_zero]
  have hmod : idx % (K + 1) = v.val := by
    dsimp only [idx]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  let f : ℕ → Bool × Bool := fun i =>
    let ui := i / (K + 1)
    let vi := i % (K + 1)
    let val :=
      if hu : ui < K + 1 then
        if hv : vi < K + 1 then (A ⟨ui, hu⟩ ⟨vi, hv⟩).val else 0
      else 0
    (decide (val % 2 = 1), decide (val / 2 = 1))
  have hf := getElem?_flatMap_pair f hidx
  have h1 : matWalkEntryOff K u.val v.val = (K + 2 * idx) + 1 := by
    dsimp only [matWalkEntryOff, idx]; omega
  have h2 : matWalkEntryOff K u.val v.val + 1 = (K + (2 * idx + 1)) + 1 := by
    dsimp only [matWalkEntryOff, idx]; omega
  have htail :
      (encMatWalkQuery tag K iStart A)[matWalkEntryOff K u.val v.val]? =
        ((List.range ((K + 1) * (K + 1))).flatMap fun i => [(f i).1, (f i).2])[2 * idx]? ∧
      (encMatWalkQuery tag K iStart A)[matWalkEntryOff K u.val v.val + 1]? =
        ((List.range ((K + 1) * (K + 1))).flatMap fun i => [(f i).1, (f i).2])[2 * idx + 1]? := by
    rw [h2, h1]
    simp only [encMatWalkQuery, List.cons_append, List.getElem?_cons_succ, matEntryBits, f]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    simp
  rw [htail.1, htail.2, hf.1, hf.2]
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
    have h1 := ih (Nat.sub_le_sub_right hθ 1)
    have h2 := ih hθ
    nlinarith

/-- `binTail r θ p` is monotone in `p ∈ [0, 1]`. -/
theorem binTail_mono {r θ : ℕ} {p q : ℚ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    binTail r θ p ≤ binTail r θ q := by
  induction r generalizing θ with
  | zero => simp [binTail]
  | succ r ih =>
    simp only [binTail]
    have h1 : binTail r (θ - 1) p ≤ binTail r (θ - 1) q := ih
    have h2 : binTail r θ p ≤ binTail r θ q := ih
    have hanti : binTail r θ q ≤ binTail r (θ - 1) q :=
      binTail_anti_thr (hp0.trans hpq) hq1 (Nat.sub_le θ 1)
    nlinarith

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

/-- `binTail 11 5 (1 / 2) ≥ 2 / 3` (`1486 / 2048 ≥ 2 / 3`). -/
theorem binTail_11_5_half : (2 : ℚ) / 3 ≤ binTail 11 5 (1 / 2) := by
  norm_num [binTail]

/-- `binTail 11 5 (1 / 3) ≤ 1 / 3` (`51195 / 177147 ≤ 1 / 3`). -/
theorem binTail_11_5_third : binTail 11 5 (1 / 3) ≤ (1 : ℚ) / 3 := by
  norm_num [binTail]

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
    if var = .pr ∧ s.tag = false then
      if choice = false then { s with mode := 10 }
      else { s with mode := 4, repsRem := 1, hits := 0 }
    else
      let reps := if var = .bpAmp then (if s.tag then 11 else 7) else 1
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
      if var = .bpAmp then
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
  have hlow {m K' iS' u' v' sr' cm' tg' b0' rp' ht' : ℕ} {t' : Bool}
      (hm' : m ≤ 3 ∨ m = 10 ∨ m = 11) (hK' : K' ≤ w.length) (hi' : iS' ≤ K') (hu' : u' ≤ K')
      (hv' : v' ≤ K') (hs' : sr' ≤ K') (hc' : cm' ≤ 2) (htg' : tg' ≤ 1) (hb' : b0' ≤ 1)
      (hrp' : rp' ≤ 11) (hht' : ht' ≤ 11) :
      WalkInv w.length ⟨m, len, K', iS', u', v', sr', cm', tg', b0', rp', ht', t'⟩ :=
    ⟨by dsimp; omega, hl, hK', hi', hu', hv', hs', hc', htg', hb', hrp', hht',
      fun h1 h2 => by dsimp at h1 h2; omega, fun h1 h2 => by dsimp at h1 h2; omega,
      fun h1 h2 => by dsimp at h1 h2; omega⟩
  have hvac {m a b : ℕ} (h : m < a ∨ b < m) {P : Prop} : a ≤ m → m ≤ b → P := fun h1 h2 => by omega
  dsimp only [NondeterministicQueryMachine.step]
  generalize (matWalkNQM var).read w _ = sym
  dsimp only [matWalkNQM]
  interval_cases mode
  all_goals dsimp only [walkNext]
  all_goals norm_num only
  all_goals simp only [decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
  · by_cases h1 : matWalkQueryLen K < len
    · rw [ite_eq_left h1]
      have := succ_le_matWalkQueryLen K
      exact hlow (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) hcm htg hb0
        hrp hht
    · rw [ite_eq_right h1]
      by_cases h2 : 1 ≤ K ∧ matWalkQueryLen K = len <;> simp only [h2, ↓reduceIte] <;>
        exact hlow (by decide) hK hiS hu hv hsr hcm htg hb0 hrp hht
  · exact hlow (by decide) hK hiS hu (Nat.zero_le _) hsr hcm htg hb0 hrp hht
  · by_cases h1 : v < K ∧ sym = some true
    · rw [ite_eq_left h1]
      exact hlow (by decide) hK hiS hu (by omega) hsr hcm htg hb0 hrp hht
    · rw [ite_eq_right h1]
      by_cases h2 : v < K <;> simp only [h2, ↓reduceIte] <;>
        exact hlow (by decide) hK (by omega) hu hv hsr hcm htg hb0 hrp hht
  · by_cases h1 : var = .pr ∧ tag = false
    · rw [ite_eq_left h1]
      by_cases h2 : choice = false
      · rw [ite_eq_left h2]
        exact hlow (by decide) hK hiS hu hv hsr hcm htg hb0 hrp hht
      · rw [ite_eq_right h2]
        exact ⟨by dsimp; omega, hl, hK, hiS, hu, hv, hsr, hcm, htg, hb0, by dsimp; omega,
          by dsimp; omega, hvac (by dsimp; omega), hvac (by dsimp; omega),
          fun _ _ => by dsimp; omega⟩
    · rw [ite_eq_right h1]
      have hreps : (if var = .bpAmp then if tag = true then 11 else 7 else 1) ≤ 11 := by
        cases var <;> cases tag <;> decide
      exact ⟨by dsimp; omega, hl, hK, hiS, hu, hv, hsr, hcm, htg, hb0, hreps, by dsimp; omega,
        hvac (by dsimp; omega), hvac (by dsimp; omega), fun _ _ => by dsimp; omega⟩
  · by_cases h1 : repsRem = 0
    · rw [ite_eq_left h1]
      exact ⟨by dsimp; omega, hl, hK, hiS, hu, hv, hsr, hcm, htg, hb0, hrp, hht,
        hvac (by dsimp; omega), hvac (by dsimp; omega), fun _ _ => hrh (by omega) (by omega)⟩
    · rw [ite_eq_right h1]
      exact ⟨by dsimp; omega, hl, hK, hiS, hiS, hv, le_rfl, hcm, htg, hb0, hrp, hht,
        fun _ _ => by dsimp; omega, hvac (by dsimp; omega), fun _ _ => hrh (by omega) (by omega)⟩
  · by_cases h1 : stepRem = 0
    · rw [ite_eq_left h1]
      exact ⟨by dsimp; omega, hl, hK, hiS, hu, hv, hsr, hcm, htg, hb0, hrp, hht,
        fun _ _ => hrpPos (by omega) (by omega), hvac (by dsimp; omega),
        fun _ _ => hrh (by omega) (by omega)⟩
    · rw [ite_eq_right h1]
      exact ⟨by dsimp; omega, hl, hK, hiS, hu, Nat.zero_le _, hsr, by dsimp; omega,
        by dsimp; cases choice <;> decide, hb0, hrp, hht,
        fun _ _ => hrpPos (by omega) (by omega), fun _ _ => by dsimp; omega,
        fun _ _ => hrh (by omega) (by omega)⟩
  · exact ⟨by dsimp; omega, hl, hK, hiS, hu, hv, hsr, hcm, htg,
      by dsimp; cases decide (sym = some true) <;> decide, hrp, hht,
      fun _ _ => hrpPos (by omega) (by omega), fun _ _ => hstPos (by omega) (by omega),
      fun _ _ => hrh (by omega) (by omega)⟩
  · set e := b0 + 2 * (decide (sym = some true)).toNat
    by_cases h1 : cum ≤ tgt ∧ tgt < cum + e
    · rw [ite_eq_left h1]
      exact ⟨by dsimp; omega, hl, hK, hiS, hv, hv, by dsimp; omega, hcm, htg, hb0, hrp, hht,
        fun _ _ => hrpPos (by omega) (by omega), hvac (by dsimp; omega),
        fun _ _ => hrh (by omega) (by omega)⟩
    · rw [ite_eq_right h1]
      by_cases h2 : v + 1 < K
      · rw [ite_eq_left h2]
        exact ⟨by dsimp; omega, hl, hK, hiS, hu, by dsimp; omega, hsr, by dsimp; omega, htg, hb0,
          hrp, hht, fun _ _ => hrpPos (by omega) (by omega),
          fun _ _ => hstPos (by omega) (by omega), fun _ _ => hrh (by omega) (by omega)⟩
      · rw [ite_eq_right h2]
        have := hrpPos (by omega) (by omega); have := hrh (by omega) (by omega)
        refine ⟨by dsimp; omega, hl, hK, hiS, hu, hv, hsr, hcm, htg, hb0, by dsimp; omega, ?_,
          hvac (by dsimp; omega), hvac (by dsimp; omega), fun _ _ => ?_⟩
        all_goals dsimp only; cases walkEscapeIsHit var tag <;> simp <;> omega
  · have := hrpPos (by omega) (by omega); have := hrh (by omega) (by omega)
    refine ⟨by dsimp; omega, hl, hK, hiS, hu, hv, hsr, hcm, htg, hb0, by dsimp; omega, ?_,
      hvac (by dsimp; omega), hvac (by dsimp; omega), fun _ _ => ?_⟩
    all_goals dsimp only; cases walkStayIsHit var tag sym <;> simp <;> omega
  · cases (if var = .bpAmp then if tag = true then decide (5 ≤ hits) else decide (7 ≤ hits)
      else decide (1 ≤ hits)) <;>
      exact hlow (by decide) hK hiS hu hv hsr hcm htg hb0 hrp hht
  all_goals exact hlow (by decide) hK hiS hu hv hsr hcm htg hb0 hrp hht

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
  interval_cases mode
  all_goals try omega
  all_goals dsimp only [walkNext]
  all_goals norm_num only
  all_goals simp only [decide_false, Bool.false_eq_true, ↓reduceIte]
  · by_cases h1 : matWalkQueryLen K < len
    · rw [ite_eq_left h1]
      have := succ_le_matWalkQueryLen K
      simp only [walkRank]
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : 1 ≤ K ∧ matWalkQueryLen K = len
      · rw [ite_eq_left h2]
        simp only [walkRank]
        omega
      · rw [ite_eq_right h2]
        simp only [walkRank]
        omega
  · simp only [walkRank]
    omega
  · by_cases h1 : v < K ∧ sym = some true
    · rw [ite_eq_left h1]
      simp only [walkRank]
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : v < K
      · rw [ite_eq_left h2]
        simp only [walkRank]
        omega
      · rw [ite_eq_right h2]
        simp only [walkRank]
        omega
  · by_cases h1 : var = .pr ∧ tag = false
    · rw [ite_eq_left h1]
      by_cases h2 : choice = false
      · rw [ite_eq_left h2]
        simp only [walkRank]
        omega
      · rw [ite_eq_right h2]
        simp only [walkRank]
        nlinarith
    · rw [ite_eq_right h1]
      cases var <;> cases tag <;> simp [walkRank]
  · by_cases h1 : repsRem = 0
    · rw [ite_eq_left h1]
      simp only [walkRank]
      omega
    · rw [ite_eq_right h1]
      simp only [walkRank]
      have hKlen : K * (2 * len + 3) ≤ len * (2 * len + 3) := Nat.mul_le_mul_right _ (by omega)
      have hT : repsRem * (len * (2 * len + 3) + 5) =
          (repsRem - 1) * (len * (2 * len + 3) + 5) + (len * (2 * len + 3) + 5) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
  · by_cases h1 : stepRem = 0
    · rw [ite_eq_left h1]
      simp only [walkRank]
      omega
    · rw [ite_eq_right h1]
      simp only [walkRank]
      have hS : stepRem * (2 * len + 3) = (stepRem - 1) * (2 * len + 3) + (2 * len + 3) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
  · simp only [walkRank]
    omega
  · set e := b0 + 2 * (decide (sym = some true)).toNat
    by_cases h1 : cum ≤ tgt ∧ tgt < cum + e
    · rw [ite_eq_left h1]
      simp only [walkRank]
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : v + 1 < K
      · rw [ite_eq_left h2]
        simp only [walkRank]
        omega
      · rw [ite_eq_right h2]
        simp only [walkRank]
        omega
  · simp only [walkRank]
    omega
  · cases (if var = .bpAmp then if tag = true then decide (5 ≤ hits) else decide (7 ≤ hits)
      else decide (1 ≤ hits)) <;> simp [walkRank]

private theorem matWalkNQM_haltsWithin (var : WalkVariant) (w : List Bool) :
    ((matWalkNQM var).withInit (walkStart w)).HaltsWithin w (walkFuel w.length) := by
  have haux : ∀ (r : ℕ) (s : WalkState), WalkInv w.length s → walkRank s ≤ r →
      ∀ choices : List Bool, choices.length = r →
        (matWalkNQM var).halted ((matWalkNQM var).replay w choices s) = true := by
    intro r
    induction r with
    | zero =>
      intro s hs hr choices hlen
      cases choices with
      | nil =>
        simp only [NondeterministicQueryMachine.replay, List.foldl_nil, matWalkNQM,
          decide_eq_true_eq]
        have hm := hs.mode_le
        interval_cases hm' : s.mode <;> simp [walkRank, hm'] at hr <;> omega
      | cons _ _ => simp at hlen
    | succ r ih =>
      intro s hs hr choices hlen
      cases choices with
      | nil => simp at hlen
      | cons b rest =>
        rw [NondeterministicQueryMachine.replay_cons]
        by_cases hh : 10 ≤ s.mode
        · have hfix : (matWalkNQM var).step w s b = s := by
            simp [NondeterministicQueryMachine.step, matWalkNQM, hh]
          rw [hfix]
          have hm := hs.mode_le
          have hr0 : walkRank s = 0 := by
            interval_cases hm' : s.mode <;> simp [walkRank, hm']
          exact ih s hs (by omega) rest (by simpa using hlen)
        · have hlt := walkRank_step_lt var w hs hh b
          exact ih _ (walkInv_step var w hs b) (by omega) rest (by simpa using hlen)
  intro choices hlen
  refine haux (walkFuel w.length) (walkStart w) (walkInv_start w) ?_ choices hlen
  simp only [walkRank, walkStart, walkFuel, Nat.sub_zero]
  nlinarith

private theorem matWalkNQM_enc_length_le (var : WalkVariant) :
    ∃ C, ∀ (w : List Bool) (choices : List Bool),
      (encWalkState (((matWalkNQM var).withInit (walkStart w)).run w choices)).length ≤
        C * (Nat.log2 w.length + 1) := by
  refine ⟨128, fun w choices => ?_⟩
  have hinv := walkInv_replay var w choices (walkInv_start w)
  set s := (matWalkNQM var).replay w choices (walkStart w)
  have hN (x : ℕ) (hx : x ≤ w.length) : (encNat x).length ≤ Nat.log2 w.length + 1 :=
    length_encNat_le_log2 hx
  have hS (x : ℕ) (hx : x ≤ 11) : (encNat x).length ≤ 4 :=
    length_encNat_le_of_lt_two_pow (by omega : x < 2 ^ 4)
  have := hS s.mode hinv.mode_le
  have := hN s.len hinv.len_eq.le
  have := hN s.K hinv.K_le
  have := hN s.iStart (hinv.iStart_le.trans hinv.K_le)
  have := hN s.u (hinv.u_le.trans hinv.K_le)
  have := hN s.v (hinv.v_le.trans hinv.K_le)
  have := hN s.stepRem (hinv.stepRem_le.trans hinv.K_le)
  have := hS s.cum (by have := hinv.cum_le; omega)
  have := hS s.tgt (by have := hinv.tgt_le; omega)
  have := hS s.b0 (by have := hinv.b0_le; omega)
  have := hS s.repsRem hinv.reps_le
  have := hS s.hits hinv.hits_le
  change (encWalkState s).length ≤ _
  enc_len [encWalkState_apply, encWalkStateFields]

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
          encB encNat SB :=
        budget_finite (encC := encNat) Bool.toNat hsymT
      have hchNat : ComputableInSpaceWithOutput (fun x => (ch x).toNat) encB encNat SB :=
        budget_finite (encC := encNat) Bool.toNat hch
      have hesc : ComputableInSpaceWithOutput (fun x => walkEscapeIsHit var (s x).tag)
          encB encBool SB := by
        cases var <;> space [walkEscapeIsHit]
      have hstay : ComputableInSpaceWithOutput (fun x => walkStayIsHit var (s x).tag (sym x))
          encB encBool SB := by
        cases var <;> space [walkStayIsHit]
      cases var <;> space [walkNext, matWalkQueryLen]
    have hrc := snd encWalkState encReadChoice
    exact (hstep (fst encWalkState encReadChoice) (fst' hrc) (snd' hrc)).of_enc_eq
      fun ⟨_, _, _⟩ => rfl
  have hstart : ComputableInSpaceWithOutput walkStart encBits encWalkState
      fun w => Nat.log2 w.length + 1 := by
    have hlen : ComputableInSpaceWithOutput (fun w : List Bool => w.length) encBits encNat
        fun w => Nat.log2 w.length + 1 := inputLength_inSpace encBits
    have h0 : ComputableInSpaceWithOutput (fun _ : List Bool => (0 : ℕ)) encBits encNat
        fun w => Nat.log2 w.length + 1 := budget_const 0
    have hf : ComputableInSpaceWithOutput (fun _ : List Bool => false) encBits encBool
        fun w => Nat.log2 w.length + 1 := budget_const false
    exact encWalkState_mk_budget h0 hlen h0 h0 h0 h0 h0 h0 h0 h0 h0 h0 hf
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
  by_cases h1 : cum ≤ tgt ∧ tgt < cum + matWalkEntry w K u v
  · rw [ite_eq_left h1] at h
    cases h
    exact hv
  · rw [ite_eq_right h1] at h
    by_cases h2 : v + 1 < K
    · rw [ite_eq_left h2] at h
      exact rowScan_lt h (h2.trans_le hK) hK
    · rw [ite_eq_right h2] at h
      cases h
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
    have hbr (tgt : ℕ) :
        0 ≤ (match rowScan w K u tgt 0 0 with
          | some vNext => walkTrialProb var w K tag vNext m
          | none => if walkEscapeIsHit var tag then (1 : ℚ) else 0) ∧
        (match rowScan w K u tgt 0 0 with
          | some vNext => walkTrialProb var w K tag vNext m
          | none => if walkEscapeIsHit var tag then (1 : ℚ) else 0) ≤ 1 := by
      cases rowScan w K u tgt 0 0 with
      | some vNext => exact ih vNext
      | none => split_ifs <;> norm_num
    have h0 := hbr 0
    have h1 := hbr 1
    constructor <;> linarith

/-- Required trial hits for `matWalkNQM var` to accept at `mode = 9`. -/
private def walkTargetHits (var : WalkVariant) (tag : Bool) : ℕ :=
  if var = .bpAmp then if tag then 5 else 7 else 1

/-- Initial number of walk trials launched at `mode = 3` (except `.pr` + `tag = false`). -/
private def walkInitReps (var : WalkVariant) (tag : Bool) : ℕ :=
  if var = .bpAmp then if tag then 11 else 7 else 1

private theorem nqmProb_det_step {σ : Type*} (Q : NondeterministicQueryMachine σ) (w : List Bool)
    {s s' : σ} (hh : Q.halted s = false) (hstep : ∀ b, Q.step w s b = s') (fuel : ℕ) :
    nqmProb Q w s (fuel + 1) = nqmProb Q w s' fuel := by
  rw [nqmProb_succ_of_not_halted Q w hh fuel, hstep false, hstep true]
  ring

private theorem nqmProb_fuel_indep (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hs : WalkInv w.length s) {f₁ f₂ : ℕ} (hf₁ : walkRank s ≤ f₁) (hf₂ : walkRank s ≤ f₂) :
    nqmProb (matWalkNQM var) w s f₁ = nqmProb (matWalkNQM var) w s f₂ := by
  suffices ∀ (n : ℕ) (s : WalkState), WalkInv w.length s → walkRank s < n →
      ∀ f₁ f₂, walkRank s ≤ f₁ → walkRank s ≤ f₂ →
        nqmProb (matWalkNQM var) w s f₁ = nqmProb (matWalkNQM var) w s f₂ by
    exact this (walkRank s + 1) s hs (Nat.lt_succ_self _) f₁ f₂ hf₁ hf₂
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ n ih =>
    intro s hs hn f₁ f₂ hf₁ hf₂
    by_cases hh : 10 ≤ s.mode
    · have hht : (matWalkNQM var).halted s = true := by simp [matWalkNQM, hh]
      rw [nqmProb_of_halted _ _ hht, nqmProb_of_halted _ _ hht]
    · have hhf : (matWalkNQM var).halted s = false := by simp [matWalkNQM, hh]
      have hpos : 0 < walkRank s := by
        have hm := hs.mode_le
        interval_cases hm' : s.mode <;> simp [walkRank, hm']
      cases f₁ with
      | zero => omega
      | succ f₁ =>
        cases f₂ with
        | zero => omega
        | succ f₂ =>
          rw [nqmProb_succ_of_not_halted _ _ hhf, nqmProb_succ_of_not_halted _ _ hhf]
          have hlt (b : Bool) := walkRank_step_lt var w hs hh b
          rw [ih _ (walkInv_step var w hs false) (by have := hlt false; omega) f₁ f₂
              (by have := hlt false; omega) (by have := hlt false; omega),
            ih _ (walkInv_step var w hs true) (by have := hlt true; omega) f₁ f₂
              (by have := hlt true; omega) (by have := hlt true; omega)]

private theorem nqmProb_step_eq_of_det (var : WalkVariant) (w : List Bool) {s s' : WalkState}
    (hs : WalkInv w.length s) (hh : ¬ 10 ≤ s.mode)
    (hstep : ∀ b, (matWalkNQM var).step w s b = s') {fuel : ℕ} (hf : walkRank s ≤ fuel) :
    nqmProb (matWalkNQM var) w s fuel = nqmProb (matWalkNQM var) w s' fuel := by
  have hpos : 0 < walkRank s := by
    have hm := hs.mode_le
    interval_cases hm' : s.mode <;> simp [walkRank, hm']
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  rw [nqmProb_det_step _ _ (by simp [matWalkNQM, hh]) hstep]
  have hlt := walkRank_step_lt var w hs hh false
  rw [hstep false] at hlt
  have hs' : WalkInv w.length s' := hstep false ▸ walkInv_step var w hs false
  exact nqmProb_fuel_indep var w hs' (by omega) (by omega)

private theorem nqmProb_mode45_irrel (var : WalkVariant) (w : List Bool) (fuel : ℕ) :
    (∀ s : WalkState, s.mode = 5 → ∀ v' cum' tgt' b0',
      nqmProb (matWalkNQM var) w { s with v := v', cum := cum', tgt := tgt', b0 := b0' } fuel =
        nqmProb (matWalkNQM var) w s fuel) ∧
    (∀ s : WalkState, s.mode = 4 → ∀ u' v' sr' cum' tgt' b0',
      nqmProb (matWalkNQM var) w
        { s with u := u', v := v', stepRem := sr', cum := cum', tgt := tgt', b0 := b0' } fuel =
        nqmProb (matWalkNQM var) w s fuel) := by
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    cases fuel with
    | zero =>
      constructor <;> (intro s hm; intros; simp [nqmProb, matWalkNQM, hm])
    | succ f =>
      constructor
      · intro s hm v' cum' tgt' b0'
        rw [nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM, hm]),
          nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM, hm])]
        by_cases hsr : s.stepRem = 0
        · have h8 (v₁ c₁ t₁ b₁ : ℕ) (b : Bool) :
              (matWalkNQM var).step w { s with v := v₁, cum := c₁, tgt := t₁, b0 := b₁ } b =
                { s with mode := 8, v := v₁, cum := c₁, tgt := t₁, b0 := b₁ } := by
            simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, hsr]
          rw [h8, h8, h8 s.v s.cum s.tgt s.b0, h8 s.v s.cum s.tgt s.b0]
          cases f with
          | zero => simp [nqmProb, matWalkNQM]
          | succ f' =>
            rw [nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM]),
              nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM])]
            have hstep8 (v₁ c₁ t₁ b₁ : ℕ) (b : Bool) :
                (matWalkNQM var).step w
                  { s with mode := 8, v := v₁, cum := c₁, tgt := t₁, b0 := b₁ } b =
                  { s with
                    mode := 4, v := v₁, cum := c₁, tgt := t₁, b0 := b₁,
                    repsRem := s.repsRem - 1,
                    hits := if walkStayIsHit var s.tag (w[matWalkEntryOff s.K s.u s.K]?)
                      then s.hits + 1 else s.hits } := by
              simp [NondeterministicQueryMachine.step, matWalkNQM, walkNext,
                NondeterministicQueryMachine.read, walkQuery]
            rw [hstep8, hstep8, hstep8 s.v s.cum s.tgt s.b0, hstep8 s.v s.cum s.tgt s.b0]
            have h4 := (ih f' (by omega)).2
              { s with
                mode := 4, repsRem := s.repsRem - 1,
                hits := if walkStayIsHit var s.tag (w[matWalkEntryOff s.K s.u s.K]?)
                  then s.hits + 1 else s.hits } rfl s.u v' s.stepRem cum' tgt' b0'
            rw [h4]
        · have h6 (b : Bool) :
              (matWalkNQM var).step w { s with v := v', cum := cum', tgt := tgt', b0 := b0' } b =
                { s with mode := 6, tgt := b.toNat, v := 0, cum := 0, b0 := b0' } := by
            simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, hsr]
          have h6' (b : Bool) :
              (matWalkNQM var).step w s b =
                { s with mode := 6, tgt := b.toNat, v := 0, cum := 0 } := by
            simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, hsr]
          have hb0 (s6 : WalkState) (hm6 : s6.mode = 6) (b₁ : ℕ) (f₀ : ℕ) :
              nqmProb (matWalkNQM var) w { s6 with b0 := b₁ } f₀ =
                nqmProb (matWalkNQM var) w s6 f₀ := by
            cases f₀ with
            | zero => simp [nqmProb, matWalkNQM, hm6]
            | succ f₁ =>
              rw [nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM, hm6]),
                nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM, hm6])]
              simp [NondeterministicQueryMachine.step, matWalkNQM, hm6, walkNext,
                NondeterministicQueryMachine.read, walkQuery]
          rw [h6 false, h6 true, h6' false, h6' true,
            hb0 { s with mode := 6, tgt := false.toNat, v := 0, cum := 0 } rfl b0' f,
            hb0 { s with mode := 6, tgt := true.toNat, v := 0, cum := 0 } rfl b0' f]
      · intro s hm u' v' sr' cum' tgt' b0'
        rw [nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM, hm]),
          nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM, hm])]
        by_cases hr : s.repsRem = 0
        · have h9 (u₁ v₁ sr₁ c₁ t₁ b₁ : ℕ) (b : Bool) :
              (matWalkNQM var).step w
                { s with u := u₁, v := v₁, stepRem := sr₁, cum := c₁, tgt := t₁, b0 := b₁ } b =
                { s with
                  mode := 9, u := u₁, v := v₁, stepRem := sr₁, cum := c₁, tgt := t₁,
                  b0 := b₁ } := by
            simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, hr]
          rw [h9, h9, h9 s.u s.v s.stepRem s.cum s.tgt s.b0,
            h9 s.u s.v s.stepRem s.cum s.tgt s.b0]
          cases f with
          | zero => simp [nqmProb, matWalkNQM]
          | succ f' =>
            rw [nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM]),
              nqmProb_succ_of_not_halted _ _ (by simp [matWalkNQM])]
            dsimp only [NondeterministicQueryMachine.step, matWalkNQM, walkNext]
            norm_num only
            simp only [decide_false, Bool.false_eq_true, ↓reduceIte]
            set pass : Bool :=
              if var = .bpAmp then if s.tag then decide (5 ≤ s.hits) else decide (7 ≤ s.hits)
              else decide (1 ≤ s.hits)
            cases pass <;> simp [nqmProb_of_halted]
        · have h5 (u₁ v₁ sr₁ c₁ t₁ b₁ : ℕ) (b : Bool) :
              (matWalkNQM var).step w
                { s with u := u₁, v := v₁, stepRem := sr₁, cum := c₁, tgt := t₁, b0 := b₁ } b =
                { s with
                  mode := 5, u := s.iStart, v := v₁, stepRem := s.K, cum := c₁, tgt := t₁,
                  b0 := b₁ } := by
            simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, hr]
          rw [h5, h5, h5 s.u s.v s.stepRem s.cum s.tgt s.b0, h5 s.u s.v s.stepRem s.cum s.tgt s.b0,
            (ih f (Nat.lt_succ_self f)).1 { s with mode := 5, u := s.iStart, stepRem := s.K }
              rfl v' cum' tgt' b0']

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
  suffices ∀ (rem : ℕ), ∀ s : WalkState, WalkInv w.length s → s.mode = 6 → s.K - s.v = rem →
      ∀ fuel, walkRank s ≤ fuel →
      nqmProb (matWalkNQM var) w s fuel =
        match rowScan w s.K s.u s.tgt s.v s.cum with
        | some vNext =>
          nqmProb (matWalkNQM var) w { s with mode := 5, u := vNext, stepRem := s.stepRem - 1 } fuel
        | none =>
          let hits' := if walkEscapeIsHit var s.tag then s.hits + 1 else s.hits
          nqmProb (matWalkNQM var) w
            { s with mode := 4, repsRem := s.repsRem - 1, hits := hits' } fuel by
    exact this (s.K - s.v) s hs hm rfl fuel hf
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro s hs hm hrem fuel hf
    let b0 := (decide (w[matWalkEntryOff s.K s.u s.v]? = some true)).toNat
    let s7 : WalkState := { s with mode := 7, b0 := b0 }
    have hs6 (b : Bool) : (matWalkNQM var).step w s b = s7 := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, s7, b0,
        NondeterministicQueryMachine.read, walkQuery]
    have hs7inv : WalkInv w.length s7 := hs6 false ▸ walkInv_step var w hs false
    have hr7 : walkRank s7 ≤ fuel :=
      (hs6 false ▸ (walkRank_step_lt var w hs (by omega) false).le).trans hf
    have hEeq : b0 + 2 * (decide (w[matWalkEntryOff s.K s.u s.v + 1]? = some true)).toNat =
        matWalkEntry w s.K s.u s.v := rfl
    rw [nqmProb_step_eq_of_det var w hs (by omega) hs6 hf, rowScan.eq_def]
    dsimp only
    by_cases hmatch : s.cum ≤ s.tgt ∧ s.tgt < s.cum + matWalkEntry w s.K s.u s.v
    · rw [ite_eq_left hmatch]
      have hs7 (b : Bool) : (matWalkNQM var).step w s7 b =
          { s with mode := 5, u := s.v, stepRem := s.stepRem - 1, b0 := b0 } := by
        simp [NondeterministicQueryMachine.step, matWalkNQM, s7, walkNext,
          NondeterministicQueryMachine.read, walkQuery, hEeq, hmatch]
      rw [nqmProb_step_eq_of_det var w hs7inv (by simp [s7]) hs7 hr7]
      exact (nqmProb_mode45_irrel var w fuel).1
        { s with mode := 5, u := s.v, stepRem := s.stepRem - 1 } rfl s.v s.cum s.tgt b0
    · by_cases hvLt : s.v + 1 < s.K
      · simp only [hmatch, hvLt, ↓reduceIte]
        let s6' : WalkState :=
          { s with
            mode := 6, v := s.v + 1, cum := min (s.cum + matWalkEntry w s.K s.u s.v) 2,
            b0 := b0 }
        have hs7 (b : Bool) : (matWalkNQM var).step w s7 b = s6' := by
          simp [NondeterministicQueryMachine.step, matWalkNQM, s7, s6', walkNext,
            NondeterministicQueryMachine.read, walkQuery, hEeq, hmatch, hvLt]
        have hs6'inv : WalkInv w.length s6' := hs7 false ▸ walkInv_step var w hs7inv false
        have hr6' : walkRank s6' ≤ fuel :=
          (hs7 false ▸ (walkRank_step_lt var w hs7inv (by simp [s7]) false).le).trans hr7
        rw [nqmProb_step_eq_of_det var w hs7inv (by simp [s7]) hs7 hr7,
          ih (s6'.K - s6'.v) (by dsimp only [s6']; omega) s6' hs6'inv rfl rfl fuel hr6']
        cases rowScan w s.K s.u s.tgt (s.v + 1) (min (s.cum + matWalkEntry w s.K s.u s.v) 2) with
        | some vNext =>
          exact (nqmProb_mode45_irrel var w fuel).1
            { s with mode := 5, u := vNext, stepRem := s.stepRem - 1 }
            rfl (s.v + 1) (min (s.cum + matWalkEntry w s.K s.u s.v) 2) s.tgt b0
        | none =>
          exact (nqmProb_mode45_irrel var w fuel).2
            { s with
              mode := 4, repsRem := s.repsRem - 1,
              hits := if walkEscapeIsHit var s.tag then s.hits + 1 else s.hits }
            rfl s.u (s.v + 1) s.stepRem (min (s.cum + matWalkEntry w s.K s.u s.v) 2) s.tgt b0
      · simp only [hmatch, hvLt, ↓reduceIte]
        have hs7 (b : Bool) : (matWalkNQM var).step w s7 b =
            { s with
              mode := 4, b0 := b0, repsRem := s.repsRem - 1,
              hits := if walkEscapeIsHit var s.tag then s.hits + 1 else s.hits } := by
          simp [NondeterministicQueryMachine.step, matWalkNQM, s7, walkNext,
            NondeterministicQueryMachine.read, walkQuery, hEeq, hmatch, hvLt]
        rw [nqmProb_step_eq_of_det var w hs7inv (by simp [s7]) hs7 hr7]
        exact (nqmProb_mode45_irrel var w fuel).2
          { s with
            mode := 4, repsRem := s.repsRem - 1,
            hits := if walkEscapeIsHit var s.tag then s.hits + 1 else s.hits }
          rfl s.u s.v s.stepRem s.cum s.tgt b0

/-- Exact `nqmProb` reduction for a single `stepRem`-step random-walk trial (`mode 5`). -/
private theorem nqmProb_mode5_eq (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hs : WalkInv w.length s) (hm : s.mode = 5) {fuel : ℕ} (hf : walkRank s ≤ fuel) :
    let p := walkTrialProb var w s.K s.tag s.u s.stepRem
    let pHit := nqmProb (matWalkNQM var) w
      { s with mode := 4, repsRem := s.repsRem - 1, hits := s.hits + 1 } fuel
    let pMiss := nqmProb (matWalkNQM var) w
      { s with mode := 4, repsRem := s.repsRem - 1 } fuel
    nqmProb (matWalkNQM var) w s fuel = p * pHit + (1 - p) * pMiss := by
  suffices ∀ (m : ℕ) (s : WalkState), WalkInv w.length s → s.mode = 5 → s.stepRem = m →
      ∀ fuel, walkRank s ≤ fuel →
      let p := walkTrialProb var w s.K s.tag s.u m
      let pHit := nqmProb (matWalkNQM var) w
        { s with mode := 4, repsRem := s.repsRem - 1, hits := s.hits + 1 } fuel
      let pMiss := nqmProb (matWalkNQM var) w
        { s with mode := 4, repsRem := s.repsRem - 1 } fuel
      nqmProb (matWalkNQM var) w s fuel = p * pHit + (1 - p) * pMiss by
    exact this s.stepRem s hs hm rfl fuel hf
  intro m
  induction m with
  | zero =>
    intro s hs hm hsr fuel hf
    let s8 : WalkState := { s with mode := 8 }
    have hs5 (b : Bool) : (matWalkNQM var).step w s b = s8 := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, hsr, s8]
    have hs8inv : WalkInv w.length s8 := hs5 false ▸ walkInv_step var w hs false
    have hr8 : walkRank s8 ≤ fuel :=
      (hs5 false ▸ (walkRank_step_lt var w hs (by omega) false).le).trans hf
    have hs8 (b : Bool) : (matWalkNQM var).step w s8 b =
        { s with
          mode := 4, repsRem := s.repsRem - 1,
          hits := if walkStayIsHit var s.tag (w[matWalkEntryOff s.K s.u s.K]?) then s.hits + 1
            else s.hits } := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, s8, walkNext,
        NondeterministicQueryMachine.read, walkQuery]
    rw [nqmProb_step_eq_of_det var w hs (by omega) hs5 hf,
      nqmProb_step_eq_of_det var w hs8inv (by simp [s8]) hs8 hr8]
    dsimp only [walkTrialProb]
    split_ifs <;> ring
  | succ m ih =>
    intro s hs hm hsr fuel hf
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
        simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, hsr]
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
            fun h _ => by dsimp at h; omega,
            fun _ _ => hs.reps_hits (by omega) (by omega)⟩
        have hr5 : walkRank { s with mode := 5, u := vNext, stepRem := m } ≤ f' + 1 := by
          simp only [walkRank, hm, hsr] at hf ⊢
          nlinarith
        have h5eq := ih { s with mode := 5, u := vNext, stepRem := m } hinv5 rfl rfl (f' + 1) hr5
        have hirr := (nqmProb_mode45_irrel var w (f' + 1)).1
          { s with mode := 5, u := vNext, stepRem := m } rfl 0 0 b.toNat s.b0
        have hsub : s.stepRem - 1 = m := by omega
        dsimp only at h5eq ⊢
        rw [hsub, hirr, h5eq]
        congr 2
        · exact (nqmProb_mode45_irrel var w (f' + 1)).2
            { s with mode := 4, repsRem := s.repsRem - 1, hits := s.hits + 1 }
            rfl vNext s.v m s.cum s.tgt s.b0
        · exact (nqmProb_mode45_irrel var w (f' + 1)).2
            { s with mode := 4, repsRem := s.repsRem - 1 } rfl vNext s.v m s.cum s.tgt s.b0
      | none =>
        have hirrH := (nqmProb_mode45_irrel var w (f' + 1)).2
          { s with mode := 4, repsRem := s.repsRem - 1, hits := s.hits + 1 }
          rfl s.u 0 s.stepRem 0 b.toNat s.b0
        have hirrM := (nqmProb_mode45_irrel var w (f' + 1)).2
          { s with mode := 4, repsRem := s.repsRem - 1 } rfl s.u 0 s.stepRem 0 b.toNat s.b0
        cases hflag : walkEscapeIsHit var s.tag <;> simp [hirrH, hirrM]
    dsimp only [walkTrialProb]
    rw [hbranch false, hbranch true]
    simp only [Bool.toNat_false, Bool.toNat_true]
    ring

/-- Exact `nqmProb` reduction for the independent-trials loop (`mode 4`) via `binTail`. -/
private theorem nqmProb_mode4_eq (var : WalkVariant) (w : List Bool) {s : WalkState}
    (hs : WalkInv w.length s) (hm : s.mode = 4) {fuel : ℕ} (hf : walkRank s ≤ fuel) :
    nqmProb (matWalkNQM var) w s fuel =
      binTail s.repsRem (walkTargetHits var s.tag - s.hits)
        (walkTrialProb var w s.K s.tag s.iStart s.K) := by
  suffices ∀ (r : ℕ) (s : WalkState), WalkInv w.length s → s.mode = 4 → s.repsRem = r →
      ∀ fuel, walkRank s ≤ fuel →
      nqmProb (matWalkNQM var) w s fuel =
        binTail r (walkTargetHits var s.tag - s.hits)
          (walkTrialProb var w s.K s.tag s.iStart s.K) by
    exact this s.repsRem s hs hm rfl fuel hf
  intro r
  induction r with
  | zero =>
    intro s hs hm hr fuel hf
    let s9 : WalkState := { s with mode := 9 }
    have hs4 (b : Bool) : (matWalkNQM var).step w s b = s9 := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, hr, s9]
    have hs9inv : WalkInv w.length s9 := hs4 false ▸ walkInv_step var w hs false
    have hr9 : walkRank s9 ≤ fuel :=
      (hs4 false ▸ (walkRank_step_lt var w hs (by omega) false).le).trans hf
    let pass : Bool := decide (walkTargetHits var s.tag ≤ s.hits)
    have hs9 (b : Bool) : (matWalkNQM var).step w s9 b =
        { s with mode := if pass then 10 else 11 } := by
      dsimp only [NondeterministicQueryMachine.step, matWalkNQM, s9, walkNext, pass, walkTargetHits]
      norm_num only
      simp only [decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmode : ∀ (v : WalkVariant) (t : Bool) (h : ℕ),
          (if (if v = .bpAmp then if t then decide (5 ≤ h) else decide (7 ≤ h)
            else decide (1 ≤ h)) then 10 else 11) =
          if decide ((if v = .bpAmp then if t then 5 else 7 else 1) ≤ h) then 10 else 11 := by
        intro v t h
        cases v <;> cases t <;> rfl
      rw [hmode]
      rfl
    rw [nqmProb_step_eq_of_det var w hs (by omega) hs4 hf,
      nqmProb_step_eq_of_det var w hs9inv (by simp [s9]) hs9 hr9]
    have hpass : walkTargetHits var s.tag - s.hits = 0 ↔ pass = true := by
      simp [pass, Nat.sub_eq_zero_iff_le]
    cases hp : pass with
    | true =>
      rw [nqmProb_of_halted _ _ (by simp [matWalkNQM])]
      simp [matWalkNQM, binTail, hpass.mpr hp]
    | false =>
      rw [nqmProb_of_halted _ _ (by simp [matWalkNQM])]
      have hne : walkTargetHits var s.tag - s.hits ≠ 0 := fun h => by
        rw [hpass.mp h] at hp
        cases hp
      simp [matWalkNQM, binTail, hne]
  | succ r ih =>
    intro s hs hm hr fuel hf
    let s5 : WalkState := { s with mode := 5, u := s.iStart, stepRem := s.K }
    have hs4 (b : Bool) : (matWalkNQM var).step w s b = s5 := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext, hr, s5]
    have hs5inv : WalkInv w.length s5 := hs4 false ▸ walkInv_step var w hs false
    have hr5 : walkRank s5 ≤ fuel :=
      (hs4 false ▸ (walkRank_step_lt var w hs (by omega) false).le).trans hf
    rw [nqmProb_step_eq_of_det var w hs (by omega) hs4 hf,
      nqmProb_mode5_eq var w hs5inv rfl hr5]
    have hrepLe := hs.reps_le
    have hrh := hs.reps_hits (by omega) (by omega)
    have hinvHit : WalkInv w.length { s5 with mode := 4, repsRem := r, hits := s.hits + 1 } :=
      ⟨by dsimp; omega, hs.len_eq, hs.K_le, hs.iStart_le, hs.iStart_le, hs.v_le, le_rfl, hs.cum_le,
        hs.tgt_le, hs.b0_le, by dsimp; omega, by dsimp; omega, fun h _ => by dsimp at h; omega,
        fun h _ => by dsimp at h; omega, fun _ _ => by dsimp; omega⟩
    have hinvMiss : WalkInv w.length { s5 with mode := 4, repsRem := r } :=
      ⟨by dsimp; omega, hs.len_eq, hs.K_le, hs.iStart_le, hs.iStart_le, hs.v_le, le_rfl, hs.cum_le,
        hs.tgt_le, hs.b0_le, by dsimp; omega, hs.hits_le, fun h _ => by dsimp at h; omega,
        fun h _ => by dsimp at h; omega, fun _ _ => by dsimp [s5]; omega⟩
    have hrankR (h' : ℕ) : walkRank { s5 with mode := 4, repsRem := r, hits := h' } ≤ fuel := by
      simp only [walkRank, hm, hr] at hf ⊢
      nlinarith
    have hsub : s5.repsRem - 1 = r := by
      dsimp only [s5]
      omega
    rw [hsub, ih _ hinvHit rfl rfl fuel (hrankR _), ih _ hinvMiss rfl rfl fuel (hrankR _)]
    have hsub2 : walkTargetHits var s.tag - (s.hits + 1) =
        (walkTargetHits var s.tag - s.hits) - 1 := by omega
    simp only [s5, binTail, hsub2]

private theorem nqmProb_mode0_loop (var : WalkVariant) (w : List Bool) (k : ℕ)
    (hlt : ∀ j < k, matWalkQueryLen j < w.length) :
    let sk : WalkState := { walkStart w with K := k }
    WalkInv w.length sk ∧ walkRank sk ≤ walkFuel w.length ∧
      nqmProb (matWalkNQM var) w (walkStart w) (walkFuel w.length) =
        nqmProb (matWalkNQM var) w sk (walkFuel w.length) := by
  induction k with
  | zero =>
    refine ⟨walkInv_start w, ?_, rfl⟩
    simp only [walkRank, walkStart, walkFuel, Nat.sub_zero]
    nlinarith
  | succ k ih =>
    obtain ⟨hinvK, hrK, heqK⟩ := ih fun j hj => hlt j (by omega)
    have hltK : matWalkQueryLen k < w.length := hlt k (Nat.lt_succ_self k)
    have hstep (b : Bool) : (matWalkNQM var).step w { walkStart w with K := k } b =
        { walkStart w with K := k + 1 } := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, walkStart, walkNext, hltK]
    refine ⟨hstep false ▸ walkInv_step var w hinvK false,
      (hstep false ▸ (walkRank_step_lt var w hinvK (by simp [walkStart]) false).le).trans hrK,
      heqK.trans (nqmProb_step_eq_of_det var w hinvK (by simp [walkStart]) hstep hrK)⟩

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
      rcases s2 with ⟨md, ln, K, iS, u, v, sr, cm, tg, b0, rp, ht, t⟩
      dsimp only at hv0
      subst hv0
      rfl
    rw [heq]
    exact ⟨hs2, hr2, rfl⟩
  | succ j ih =>
    obtain ⟨hinvJ, hrJ, heqJ⟩ := ih (by omega) fun i hi => htr i (by omega)
    have hstep (b : Bool) : (matWalkNQM var).step w { s2 with v := j } b =
        { s2 with v := j + 1 } := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, hm, walkNext,
        NondeterministicQueryMachine.read, walkQuery, show j < s2.K by omega,
        htr j (Nat.lt_succ_self j)]
    refine ⟨hstep false ▸ walkInv_step var w hinvJ false,
      (hstep false ▸ (walkRank_step_lt var w hinvJ (by simp [hm]) false).le).trans hrJ,
      heqJ.trans (nqmProb_step_eq_of_det var w hinvJ (by simp [hm]) hstep hrJ)⟩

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
    have hs3Step (b : Bool) : (matWalkNQM var).step w s3 b = s4 := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, hm, s4, walkNext, hpr, walkInitReps]
    have hinv4 : WalkInv w.length s4 := hs3Step false ▸ walkInv_step var w hs3 false
    have hr4 : walkRank s4 ≤ fuel :=
      (hs3Step false ▸ (walkRank_step_lt var w hs3 (by omega) false).le).trans hf
    rw [nqmProb_step_eq_of_det var w hs3 (by omega) hs3Step hf,
      nqmProb_mode4_eq var w hinv4 rfl hr4]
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
  let fuel := walkFuel w.length
  have hP : ∃ k, w.length ≤ matWalkQueryLen k :=
    ⟨w.length, (Nat.le_succ _).trans (succ_le_matWalkQueryLen w.length)⟩
  let K := Nat.find hP
  have hKle : w.length ≤ matWalkQueryLen K := Nat.find_spec hP
  have hKmin : ∀ j < K, matWalkQueryLen j < w.length := fun j hj => not_le.mp (Nat.find_min hP hj)
  obtain ⟨hinvK, hrK, heqK⟩ := nqmProb_mode0_loop var w K hKmin
  by_cases hvalidK : 1 ≤ K ∧ matWalkQueryLen K = w.length
  · let s1 : WalkState := { walkStart w with mode := 1, K := K }
    have hs0 (b : Bool) : (matWalkNQM var).step w { walkStart w with K := K } b = s1 := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, walkStart, walkNext, hvalidK, s1]
    have hinv1 : WalkInv w.length s1 := hs0 false ▸ walkInv_step var w hinvK false
    have hr1 : walkRank s1 ≤ fuel :=
      (hs0 false ▸ (walkRank_step_lt var w hinvK (by simp [walkStart]) false).le).trans hrK
    let s2 : WalkState := { s1 with mode := 2, tag := matWalkTag w, v := 0 }
    have hs1 (b : Bool) : (matWalkNQM var).step w s1 b = s2 := by
      have htag : decide (w[0]? = some true) = matWalkTag w := by
        cases h : w[0]? with
        | none => simp [matWalkTag, h]
        | some b => cases b <;> simp [matWalkTag, h]
      simp [NondeterministicQueryMachine.step, matWalkNQM, s1, s2, walkNext,
        NondeterministicQueryMachine.read, walkQuery, htag]
    have hinv2 : WalkInv w.length s2 := hs1 false ▸ walkInv_step var w hinv1 false
    have hr2 : walkRank s2 ≤ fuel :=
      (hs1 false ▸ (walkRank_step_lt var w hinv1 (by simp [s1]) false).le).trans hr1
    by_cases hexFalse : ∃ j < K, w[1 + j]? ≠ some true
    · right
      let iStart := Nat.find hexFalse
      have hiSpec : iStart < K ∧ w[1 + iStart]? ≠ some true := Nat.find_spec hexFalse
      have hiPrev : ∀ j < iStart, w[1 + j]? = some true := fun j hj =>
        by_contra fun hne => Nat.find_min hexFalse hj ⟨hj.trans hiSpec.1, hne⟩
      obtain ⟨hinvI, hrI, heqI⟩ :=
        nqmProb_mode2_loop var w hinv2 rfl rfl hr2 iStart hiSpec.1.le hiPrev
      let s3 : WalkState := { s2 with mode := 3, v := iStart, iStart := iStart }
      have hs2 (b : Bool) : (matWalkNQM var).step w { s2 with v := iStart } b = s3 := by
        simp [NondeterministicQueryMachine.step, matWalkNQM, s2, s1, s3, walkNext,
          NondeterministicQueryMachine.read, walkQuery, hiSpec.1, hiSpec.2]
      have hinv3 : WalkInv w.length s3 := hs2 false ▸ walkInv_step var w hinvI false
      have hr3 : walkRank s3 ≤ fuel :=
        (hs2 false ▸ (walkRank_step_lt var w hinvI (by simp [s2]) false).le).trans hrI
      refine ⟨K, iStart, hvalidK.1, hvalidK.2.symm, hiSpec.1, hiPrev, hiSpec.2, ?_⟩
      rw [heqK, nqmProb_step_eq_of_det var w hinvK (by simp [walkStart]) hs0 hrK,
        nqmProb_step_eq_of_det var w hinv1 (by simp [s1]) hs1 hr1, heqI,
        nqmProb_step_eq_of_det var w hinvI (by simp [s2]) hs2 hrI,
        nqmProb_mode3_eq var w hinv3 rfl hr3]
    · left
      have hall : ∀ j < K, w[1 + j]? = some true := fun j hj =>
        by_contra fun hne => hexFalse ⟨j, hj, hne⟩
      obtain ⟨hinvEnd, hrEnd, heqEnd⟩ := nqmProb_mode2_loop var w hinv2 rfl rfl hr2 K le_rfl hall
      have hs2end (b : Bool) : (matWalkNQM var).step w { s2 with v := K } b =
          { s2 with mode := 11, v := K } := by
        simp [NondeterministicQueryMachine.step, matWalkNQM, s2, s1, walkNext]
      refine ⟨fun ⟨K', _, hlen', hex'⟩ => hexFalse ?_, ?_⟩
      · have hKK : K' = K := matWalkQueryLen_injective (hlen'.symm.trans hvalidK.2.symm)
        rwa [← hKK]
      · rw [heqK, nqmProb_step_eq_of_det var w hinvK (by simp [walkStart]) hs0 hrK,
          nqmProb_step_eq_of_det var w hinv1 (by simp [s1]) hs1 hr1, heqEnd,
          nqmProb_step_eq_of_det var w hinvEnd (by simp [s2]) hs2end hrEnd,
          nqmProb_of_halted _ _ (by simp [matWalkNQM])]
        simp [matWalkNQM]
  · left
    have hs0fail (b : Bool) : (matWalkNQM var).step w { walkStart w with K := K } b =
        { walkStart w with mode := 11, K := K } := by
      simp [NondeterministicQueryMachine.step, matWalkNQM, walkStart, walkNext, not_lt.mpr hKle,
        hvalidK]
    refine ⟨fun ⟨K', hK1, hlen', _⟩ => hvalidK ?_, ?_⟩
    · have hKK : K' = K := by
        rcases lt_trichotomy K' K with hlt | rfl | hgt
        · have := hKmin K' hlt
          omega
        · rfl
        · have := matWalkQueryLen_strictMono hgt
          omega
      exact ⟨hKK ▸ hK1, hKK ▸ hlen'.symm⟩
    · rw [heqK, nqmProb_step_eq_of_det var w hinvK (by simp [walkStart]) hs0fail hrK,
        nqmProb_of_halted _ _ (by simp [matWalkNQM])]
      simp [matWalkNQM]

/-! ### Exact matrix-power evaluation on `encMatWalkQuery tag K iStart A` -/

/-- Value assigned to a `rowScan` result by vertex continuation `f` and escape value `esc`. -/
private def rowScanVal {K : ℕ} (w : List Bool) (u : Fin K) (f : Fin K → ℚ) (esc : ℚ)
    (tgt v cum : ℕ) : ℚ :=
  match rowScan w K u.val tgt v cum with
  | some j => if hj : j < K then f ⟨j, hj⟩ else esc
  | none => esc

/-- Exact two-branch expectation identity for `rowScan` on any row with sum `≤ 2`. -/
private theorem rowScan_sum_eq {K : ℕ} (w : List Bool) (u : Fin K)
    (hrow : ∑ j : Fin K, matWalkEntry w K u.val j.val ≤ 2) (f : Fin K → ℚ) (esc : ℚ) :
    rowScanVal w u f esc 0 0 0 + rowScanVal w u f esc 1 0 0 =
      (∑ j : Fin K, (matWalkEntry w K u.val j.val : ℚ) * f j) +
        (2 - (∑ j : Fin K, (matWalkEntry w K u.val j.val : ℚ))) * esc := by
  have hK : 0 < K := Nat.pos_of_ne_zero (Fin.pos u).ne'
  have htot : ∑ j ∈ Finset.range K, matWalkEntry w K u.val j ≤ 2 := by
    rwa [← Fin.sum_univ_eq_sum_range (fun j => matWalkEntry w K u.val j) K]
  have hstepVal (v c tgt : ℕ) (hv : v < K) (hce : c + matWalkEntry w K u.val v ≤ 2) :
      rowScanVal w u f esc tgt v c =
        if c ≤ tgt ∧ tgt < c + matWalkEntry w K u.val v then f ⟨v, hv⟩
        else if v + 1 < K then rowScanVal w u f esc tgt (v + 1) (c + matWalkEntry w K u.val v)
        else esc := by
    dsimp only [rowScanVal]
    rw [rowScan.eq_def]
    dsimp only
    by_cases h1 : c ≤ tgt ∧ tgt < c + matWalkEntry w K u.val v
    · rw [ite_eq_left h1, ite_eq_left h1]
      simp [hv]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : v + 1 < K
      · rw [ite_eq_left h2, ite_eq_left h2, Nat.min_eq_left hce]
      · rw [ite_eq_right h2, ite_eq_right h2]
  have haux : ∀ (rem v : ℕ) (hv : v < K), K - 1 - v = rem →
      let c := ∑ i ∈ Finset.range v, matWalkEntry w K u.val i
      (if c ≤ 0 then rowScanVal w u f esc 0 v c else 0) +
        (if c ≤ 1 then rowScanVal w u f esc 1 v c else 0) =
      (∑ i ∈ Finset.Ico v K,
          if hi : i < K then (matWalkEntry w K u.val i : ℚ) * f ⟨i, hi⟩ else 0) +
        (2 - (∑ i ∈ Finset.range K, (matWalkEntry w K u.val i : ℚ))) * esc := by
    intro rem
    induction rem with
    | zero =>
      intro v hv hrem
      let c := ∑ i ∈ Finset.range v, matWalkEntry w K u.val i
      let e := matWalkEntry w K u.val v
      have hsumK : ∑ i ∈ Finset.range K, matWalkEntry w K u.val i = c + e := by
        have h : Finset.range K = Finset.range (v + 1) := congrArg Finset.range (by omega)
        rw [h, Finset.sum_range_succ]
      have hce : c + e ≤ 2 := hsumK ▸ htot
      have hIco : Finset.Ico v K = {v} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      have hsumQ : (∑ i ∈ Finset.range K, (matWalkEntry w K u.val i : ℚ)) = (c : ℚ) + (e : ℚ) := by
        rw [← Nat.cast_sum, hsumK, Nat.cast_add]
      have hnotLt : ¬ v + 1 < K := by omega
      dsimp only
      change (if c ≤ 0 then rowScanVal w u f esc 0 v c else 0) +
          (if c ≤ 1 then rowScanVal w u f esc 1 v c else 0) = _
      rw [hIco, Finset.sum_singleton, dite_eq_left hv, hsumQ, hstepVal v c 0 hv hce,
        hstepVal v c 1 hv hce, ite_eq_right hnotLt, ite_eq_right hnotLt]
      have hc2 : c ≤ 2 := by omega
      have he2 : e ≤ 2 := by omega
      change (if c ≤ 0 then if c ≤ 0 ∧ 0 < c + e then f ⟨v, hv⟩ else esc else 0) +
          (if c ≤ 1 then if c ≤ 1 ∧ 1 < c + e then f ⟨v, hv⟩ else esc else 0) =
        (e : ℚ) * f ⟨v, hv⟩ + (2 - ((c : ℚ) + (e : ℚ))) * esc
      interval_cases c <;> interval_cases e <;>
        first | omega | (norm_num; done) | (norm_num; ring)
    | succ rem ih =>
      intro v hv hrem
      have hvLt : v + 1 < K := by omega
      let c := ∑ i ∈ Finset.range v, matWalkEntry w K u.val i
      let e := matWalkEntry w K u.val v
      have hpref1 : ∑ i ∈ Finset.range (v + 1), matWalkEntry w K u.val i = c + e :=
        Finset.sum_range_succ _ _
      have hce : c + e ≤ 2 :=
        hpref1 ▸ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans htot
      have hih := ih (v + 1) hvLt (by omega)
      dsimp only at hih
      rw [hpref1] at hih
      have hIco : ∑ i ∈ Finset.Ico v K,
          (if hi : i < K then (matWalkEntry w K u.val i : ℚ) * f ⟨i, hi⟩ else 0) =
          (e : ℚ) * f ⟨v, hv⟩ + ∑ i ∈ Finset.Ico (v + 1) K,
            (if hi : i < K then (matWalkEntry w K u.val i : ℚ) * f ⟨i, hi⟩ else 0) := by
        rw [← Finset.insert_Ico_succ_left_eq_Ico hv, Finset.sum_insert (by simp), dite_eq_left hv]
        rfl
      dsimp only
      change (if c ≤ 0 then rowScanVal w u f esc 0 v c else 0) +
          (if c ≤ 1 then rowScanVal w u f esc 1 v c else 0) = _
      rw [hIco, add_assoc, ← hih, hstepVal v c 0 hv hce, hstepVal v c 1 hv hce,
        ite_eq_left hvLt, ite_eq_left hvLt]
      have hc2 : c ≤ 2 := by omega
      have he2 : e ≤ 2 := by omega
      change (if c ≤ 0 then if c ≤ 0 ∧ 0 < c + e then f ⟨v, hv⟩
            else rowScanVal w u f esc 0 (v + 1) (c + e) else 0) +
          (if c ≤ 1 then if c ≤ 1 ∧ 1 < c + e then f ⟨v, hv⟩
            else rowScanVal w u f esc 1 (v + 1) (c + e) else 0) =
        (e : ℚ) * f ⟨v, hv⟩ +
          ((if c + e ≤ 0 then rowScanVal w u f esc 0 (v + 1) (c + e) else 0) +
            if c + e ≤ 1 then rowScanVal w u f esc 1 (v + 1) (c + e) else 0)
      interval_cases c <;> interval_cases e <;>
        first | omega | (norm_num; done) | (norm_num; ring)
  have h0 := haux (K - 1) 0 hK (by omega)
  simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le, ↓reduceIte] at h0
  rw [h0, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range _ K,
    ← Fin.sum_univ_eq_sum_range (fun i => (matWalkEntry w K u.val i : ℚ)) K]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]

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
  induction m generalizing u with
  | zero =>
    simp only [walkTrialProb, pow_zero, Matrix.one_mulVec, stayVec, Nat.cast_one, div_one]
    split_ifs <;> simp
  | succ m ih =>
    dsimp only [walkTrialProb]
    let f : Fin K → ℚ := fun v => walkTrialProb var w K tag v.val m
    let esc : ℚ := if walkEscapeIsHit var tag then 1 else 0
    have hbr (tgt : ℕ) :
        (match rowScan w K u.val tgt 0 0 with
          | some vNext => walkTrialProb var w K tag vNext m
          | none => esc) = rowScanVal w u f esc tgt 0 0 := by
      dsimp only [rowScanVal]
      cases hsc : rowScan w K u.val tgt 0 0 with
      | none => rfl
      | some vNext =>
        have hvLt : vNext < K := rowScan_lt hsc (Fin.pos u) le_rfl
        simp [hvLt, f]
    rw [hbr 0, hbr 1, rowScan_sum_eq w u (hrow u) f esc]
    have hpow : (2 : ℚ) ^ (m + 1) = 2 * (2 : ℚ) ^ m := by rw [pow_succ, mul_comm]
    have h2m : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hmul_step (g : Fin K → ℕ) :
        ((C ^ (m + 1) *ᵥ g) u : ℚ) =
          ∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ) * ((C ^ m *ᵥ g) v : ℚ) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, C, Matrix.of_apply, Nat.cast_sum, Nat.cast_mul]
    cases hesc : walkEscapeIsHit var tag with
    | true =>
      simp only [hesc, ↓reduceIte, esc] at ih ⊢
      have hsumF : ∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ) * f v =
          ((C ^ (m + 1) *ᵥ stayVec) u : ℚ) / 2 ^ m +
            (∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ)) -
            ((C ^ (m + 1) *ᵥ fun _ => 1) u : ℚ) / 2 ^ m := by
        calc ∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ) * f v
            = ∑ v : Fin K, ((matWalkEntry w K u.val v.val : ℚ) *
                (((C ^ m *ᵥ stayVec) v : ℚ) / 2 ^ m) +
              (matWalkEntry w K u.val v.val : ℚ) -
              (matWalkEntry w K u.val v.val : ℚ) *
                (((C ^ m *ᵥ fun _ => 1) v : ℚ) / 2 ^ m)) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              dsimp only [f]
              rw [ih v]
              ring
          _ = (∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ) *
                ((C ^ m *ᵥ stayVec) v : ℚ)) / 2 ^ m +
              (∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ)) -
              (∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ) *
                ((C ^ m *ᵥ fun _ => 1) v : ℚ)) / 2 ^ m := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_div,
                mul_div_assoc']
          _ = _ := by rw [hmul_step stayVec, hmul_step (fun _ => 1)]
      rw [hsumF, hpow]
      field_simp [h2m]
      ring
    | false =>
      simp only [hesc, Bool.false_eq_true, ↓reduceIte, esc, mul_zero, add_zero] at ih ⊢
      have hsumF : ∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ) * f v =
          ((C ^ (m + 1) *ᵥ stayVec) u : ℚ) / 2 ^ m := by
        calc ∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ) * f v
            = (∑ v : Fin K, (matWalkEntry w K u.val v.val : ℚ) *
                ((C ^ m *ᵥ stayVec) v : ℚ)) / 2 ^ m := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun v _ => ?_
              dsimp only [f]
              rw [ih v, mul_div_assoc']
          _ = _ := by rw [hmul_step stayVec]
      rw [hsumF, hpow]
      field_simp [h2m]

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
  have hK : 1 ≤ K := Fin.pos iStart
  rcases nqmProb_prefix_decomp var w with ⟨hno, _⟩ |
    ⟨K', iStart', _, hlen', hiLt', hiPrev', hiFalse', hprob⟩
  · exfalso
    apply hno
    refine ⟨K, hK, length_encMatWalkQuery tag K iStart.val A, iStart.val, iStart.isLt, ?_⟩
    rw [getElem?_encMatWalkQuery_start tag K iStart.val A iStart.isLt]
    simp
  · have hKK : K' = K := matWalkQueryLen_injective (hlen'.symm.trans (length_encMatWalkQuery ..))
    subst K'
    have hiEq : iStart' = iStart.val := by
      rcases lt_trichotomy iStart' iStart.val with hlt | heq | hgt
      · exfalso
        apply hiFalse'
        rw [getElem?_encMatWalkQuery_start tag K iStart.val A hiLt']
        simp [hlt]
      · exact heq
      · have htrue := hiPrev' iStart.val hgt
        rw [getElem?_encMatWalkQuery_start tag K iStart.val A iStart.isLt] at htrue
        simp at htrue
    subst iStart'
    have hCeq : (Matrix.of fun i j : Fin K => matWalkEntry w K i.val j.val) = C := by
      ext i j
      exact matWalkEntry_encMatWalkQuery tag K iStart.val A i.castSucc j.castSucc
    have hrow' : ∀ u : Fin K, ∑ v : Fin K, matWalkEntry w K u.val v.val ≤ 2 := fun u => by
      have : (∑ v : Fin K, matWalkEntry w K u.val v.val) =
          ∑ v : Fin K, (A u.castSucc v.castSucc).val :=
        Finset.sum_congr rfl fun v _ =>
          matWalkEntry_encMatWalkQuery tag K iStart.val A u.castSucc v.castSucc
      rw [this]
      exact hrow u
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
        interval_cases h : (A i.castSucc (Fin.last K)).val % 2 <;> simp
      | false =>
        cases var <;> simp [walkStayIsHit]
    rw [hstayVec] at htrial
    rw [hprob, matWalkTag_encMatWalkQuery, htrial]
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
      cases matWalkTag w <;> norm_num [binTail]
    · exact absurd ⟨K, hK1, hlen, iStart, hiLt, hiFalse⟩ hno
  · rcases nqmProb_prefix_decomp .bpAmp w with ⟨hnoA, _⟩ |
      ⟨K', iStart', _, hlen', hiLt', hiPrev', hiFalse', hpa⟩
    · exact absurd ⟨K, hK1, hlen, iStart, hiLt, hiFalse⟩ hnoA
    · have hKK : K' = K := matWalkQueryLen_injective (hlen'.symm.trans hlen)
      subst K'
      have hiEq : iStart' = iStart := by
        rcases lt_trichotomy iStart' iStart with hlt | heq | hgt
        · exact absurd (hiPrev iStart' hlt) hiFalse'
        · exact heq
        · exact absurd (hiPrev' iStart hgt) hiFalse
      subst iStart'
      have hwtEq : ∀ u m, walkTrialProb .bpAmp w K (matWalkTag w) u m =
          walkTrialProb .bpSingle w K (matWalkTag w) u m := by
        intro u m
        induction m generalizing u with
        | zero => simp [walkTrialProb, walkStayIsHit]
        | succ m ih =>
          have hescA : walkEscapeIsHit .bpAmp (matWalkTag w) = false := by
            cases matWalkTag w <;> rfl
          have hescS : walkEscapeIsHit .bpSingle (matWalkTag w) = false := by
            cases matWalkTag w <;> rfl
          simp only [walkTrialProb, hescA, hescS, Bool.false_eq_true, ↓reduceIte]
          cases rowScan w K u 0 0 0 <;> cases rowScan w K u 1 0 0 <;> simp [ih]
      have hpB := walkTrialProb_bounds .bpSingle w K (matWalkTag w) iStart K
      simp only [show ¬ (WalkVariant.bpSingle = .pr ∧ matWalkTag w = false) by simp,
        show ¬ (WalkVariant.bpAmp = .pr ∧ matWalkTag w = false) by simp, ↓reduceIte,
        walkInitReps, walkTargetHits] at hps hpa
      have hps' : nqmProb (matWalkNQM .bpSingle) w (walkStart w) (walkFuel w.length) =
          walkTrialProb .bpSingle w K (matWalkTag w) iStart K := by
        simpa [binTail_self_pow] using hps
      refine ⟨hps' ▸ hpB.1, hps' ▸ hpB.2, ?_⟩
      rw [hpa, hwtEq, ← hps']
      cases htag : matWalkTag w with
      | true => simp
      | false => simp [binTail_self_pow]

end Cslib.Complexity
