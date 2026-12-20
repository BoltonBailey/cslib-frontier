/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Ring

/-!
# Berlekamp–Massey LFSR Synthesis and Hankel Matrix Rank

Purely algebraic, zero-`Real`, zero-`Complex` development of linear feedback shift register (LFSR)
synthesis over arbitrary fields: Massey's discrepancy length-change lower bound, the computable
Berlekamp–Massey recurrence, exact minimal-length optimality, Massey's complete uniqueness
biconditional (`↔ 2 * L ≤ N`), and the Kronecker–Massey rectangular Hankel matrix rank theorem
(`rank = L` for every `m × (N + 1 - m)` Hankel matrix with `L ≤ m` and `L + m ≤ N + 1`).

## Main definitions

* `Cslib.Code.BerlekampMasseyBCHForney.LFSRConfig`,
  `Cslib.Code.BerlekampMasseyBCHForney.lfsrDiscrepancy`,
  `Cslib.Code.BerlekampMasseyBCHForney.GeneratesSeqPrefix`: computable LFSR configurations,
  discrepancies, and prefix-generation predicate.
* `Cslib.Code.BerlekampMasseyBCHForney.BMState`,
  `Cslib.Code.BerlekampMasseyBCHForney.bmInitState`,
  `Cslib.Code.BerlekampMasseyBCHForney.bmStep`,
  `Cslib.Code.BerlekampMasseyBCHForney.berlekampMasseyRun`,
  `Cslib.Code.BerlekampMasseyBCHForney.berlekampMasseyLFSR`,
  `Cslib.Code.BerlekampMasseyBCHForney.seqHankelMatrix`: computable Berlekamp–Massey synthesis
  and sequence Hankel matrices.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.massey_length_lower_bound`: Massey's length-change lower
  bound over any commutative ring.
* `Cslib.Code.BerlekampMasseyBCHForney.bmStep_len_eq`: exact per-step length recurrence.
* `Cslib.Code.BerlekampMasseyBCHForney.berlekampMasseyLFSR_generates_and_minimal`: prefix
  generation and minimal-length optimality of `berlekampMasseyLFSR`.
* `Cslib.Code.BerlekampMasseyBCHForney.berlekampMasseyLFSR_unique_iff`: uniqueness of the
  minimal-length LFSR if and only if `2 * L ≤ N`.
* `Cslib.Code.BerlekampMasseyBCHForney.seqHankelMatrix_rank_eq_bmLen`: Kronecker–Massey
  rectangular Hankel rank identity.

## Implementation notes

* `bmStep` materializes updated connection coefficients in a finite `Array F` so that kernel
  reduction (`decide +kernel`) evaluates `berlekampMasseyLFSR` in polynomial time without building
  deep closure chains over `ℕ → F`.
* The inductive invariant `BMInv` separates the pre-jump (`BMNoJumpInv`) and post-jump
  (`BMHasJumpInv`) regimes into named `Prop`-valued structures, avoiding positional conjunction
  projections throughout the step and uniqueness proofs.

## References

* E. R. Berlekamp, *Algebraic Coding Theory*, McGraw-Hill, 1968.
* J. L. Massey, *Shift-register synthesis and BCH decoding*, IEEE Trans. Inform. Theory 15 (1969),
  122–127.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

open scoped BigOperators

universe u

/-! ### LFSR configurations, discrepancies, and Massey's lower bound -/

/-- A computable LFSR configuration `(L, conn)` over `F` with constant term `conn 0 = 1` and
support contained in `{0, …, L}`, encoding `Λ(X) = ∑_{j = 0}^L conn j * X ^ j`. -/
structure LFSRConfig (F : Type u) [Semiring F] where
  /-- Register length `L`. -/
  len : ℕ
  /-- Connection coefficients `c_0, c_1, …, c_L`. -/
  conn : ℕ → F
  /-- Normalized leading/constant connection coefficient `c_0 = 1`. -/
  conn_zero : conn 0 = 1
  /-- Vanishing of connection coefficients strictly above `len`. -/
  conn_eq_zero_of_gt : ∀ j : ℕ, len < j → conn j = 0

section Semiring

variable {F : Type u} [Semiring F]

/-- The `m`-th LFSR discrepancy `Δ_m = ∑_{j = 0}^L c_j * s (m - j)`. -/
@[expose] def lfsrDiscrepancy (R : LFSRConfig F) (s : ℕ → F) (m : ℕ) : F :=
  ∑ j ∈ Finset.range (R.len + 1), R.conn j * s (m - j)

/-- `R` generates the length-`N` prefix `(s 0, …, s (N - 1))` if `Δ_m = 0` for all `L ≤ m < N`. -/
@[expose] def GeneratesSeqPrefix (R : LFSRConfig F) (s : ℕ → F) (N : ℕ) : Prop :=
  ∀ m : ℕ, R.len ≤ m → m < N → lfsrDiscrepancy R s m = 0

/-- Padding the summation range of `lfsrDiscrepancy` to any `K ≥ R.len` leaves the discrepancy
unchanged because `R.conn j = 0` for `j > R.len`. -/
theorem lfsrDiscrepancy_eq_sum_of_le (R : LFSRConfig F) (s : ℕ → F) (m K : ℕ) (hK : R.len ≤ K) :
    lfsrDiscrepancy R s m = ∑ j ∈ Finset.range (K + 1), R.conn j * s (m - j) := by
  unfold lfsrDiscrepancy
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hK)) fun j _ hnot => ?_
  have hgt : R.len < j := by
    rw [Finset.mem_range] at hnot
    omega
  rw [R.conn_eq_zero_of_gt j hgt, zero_mul]

end Semiring

private theorem sum_range_shift_of_zero_lt {M : Type u} [AddCommMonoid M]
    {L r : ℕ} (hr : r ≤ L) (f : ℕ → M) (hzero : ∀ u < r, f u = 0) :
    (∑ u ∈ Finset.range (L + 1), f u) = ∑ i ∈ Finset.range (L - r + 1), f (i + r) := by
  have hlen : L + 1 = r + (L - r + 1) := by omega
  rw [hlen, Finset.sum_range_add,
    Finset.sum_eq_zero fun u hu => hzero u (Finset.mem_range.mp hu), zero_add]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]

section CommRing

variable {F : Type u} [CommRing F]

/-- **Massey's length-change lower bound (1969):** if `R` generates `(s 0, …, s (m - 1))`
with `R.len ≤ m` but has nonzero `m`-th discrepancy, then every LFSR `R'` generating
`(s 0, …, s m)` over a commutative ring satisfies `m + 1 - R.len ≤ R'.len`. -/
theorem massey_length_lower_bound (R R' : LFSRConfig F) (s : ℕ → F) (m : ℕ)
    (hlen : R.len ≤ m) (hgen : GeneratesSeqPrefix R s m)
    (hdisc : lfsrDiscrepancy R s m ≠ 0) (hgen' : GeneratesSeqPrefix R' s (m + 1)) :
    m + 1 - R.len ≤ R'.len := by
  by_contra hlt
  have hsum_le : R.len + R'.len ≤ m := by omega
  -- Evaluate the double convolution sum row-by-row using `hgen'` to obtain `0`.
  have hS0 :
      (∑ i ∈ Finset.range (R.len + 1),
        ∑ j ∈ Finset.range (R'.len + 1), R.conn i * R'.conn j * s (m - i - j)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ R.len := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hinner :
        (∑ j ∈ Finset.range (R'.len + 1), R.conn i * R'.conn j * s (m - i - j)) =
          R.conn i * lfsrDiscrepancy R' s (m - i) := by
      unfold lfsrDiscrepancy
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hinner, hgen' (m - i) (by omega) (by omega), mul_zero]
  -- Evaluate the same double sum column-by-column using `hgen` to isolate `Δ_m`.
  have hS1 :
      (∑ i ∈ Finset.range (R.len + 1),
        ∑ j ∈ Finset.range (R'.len + 1), R.conn i * R'.conn j * s (m - i - j)) =
        lfsrDiscrepancy R s m := by
    rw [Finset.sum_comm]
    have hswap :
        (∑ j ∈ Finset.range (R'.len + 1),
          ∑ i ∈ Finset.range (R.len + 1), R.conn i * R'.conn j * s (m - i - j)) =
          ∑ j ∈ Finset.range (R'.len + 1), R'.conn j * lfsrDiscrepancy R s (m - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold lfsrDiscrepancy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.sub_right_comm]
      ring
    rw [hswap, Finset.sum_range_succ']
    have hrest :
        (∑ k ∈ Finset.range R'.len, R'.conn (k + 1) * lfsrDiscrepancy R s (m - (k + 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_lt : k < R'.len := Finset.mem_range.mp hk
      rw [hgen (m - (k + 1)) (by omega) (by omega), mul_zero]
    rw [hrest, zero_add, R'.conn_zero, one_mul, Nat.sub_zero]
  exact hdisc (hS1.symm.trans hS0)

private theorem lfsrDiscrepancy_linear_comb
    (cur prev nextCfg : LFSRConfig F) (s : ℕ → F) (shift : ℕ) (scale : F)
    (hcur_le : cur.len ≤ nextCfg.len) (hprev_le : prev.len + shift ≤ nextCfg.len)
    (hconn : ∀ j ≤ nextCfg.len,
      nextCfg.conn j =
        cur.conn j - (if shift ≤ j then scale * prev.conn (j - shift) else 0)) (k : ℕ) :
    lfsrDiscrepancy nextCfg s k =
      lfsrDiscrepancy cur s k - scale * lfsrDiscrepancy prev s (k - shift) := by
  change (∑ j ∈ Finset.range (nextCfg.len + 1), nextCfg.conn j * s (k - j)) = _
  have hsub :
      (∑ j ∈ Finset.range (nextCfg.len + 1), nextCfg.conn j * s (k - j)) =
        (∑ j ∈ Finset.range (nextCfg.len + 1), cur.conn j * s (k - j)) -
          ∑ j ∈ Finset.range (nextCfg.len + 1),
            (if shift ≤ j then scale * prev.conn (j - shift) else 0) * s (k - j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hconn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), sub_mul]
  rw [hsub, ← lfsrDiscrepancy_eq_sum_of_le cur s k nextCfg.len hcur_le]
  congr 1
  have hshift_sum :
      (∑ j ∈ Finset.range (nextCfg.len + 1),
          (if shift ≤ j then scale * prev.conn (j - shift) else 0) * s (k - j)) =
        ∑ r ∈ Finset.range (nextCfg.len - shift + 1),
          scale * prev.conn r * s (k - shift - r) := by
    rw [sum_range_shift_of_zero_lt (by omega : shift ≤ nextCfg.len) _ fun u hu => by
      rw [ite_eq_right (Nat.not_le_of_gt hu), zero_mul]]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ite_eq_left (Nat.le_add_left shift r), Nat.add_sub_cancel, Nat.add_comm r shift,
      ← Nat.sub_sub]
  rw [hshift_sum]
  have hfac :
      (∑ r ∈ Finset.range (nextCfg.len - shift + 1), scale * prev.conn r * s (k - shift - r)) =
        scale * ∑ r ∈ Finset.range (nextCfg.len - shift + 1), prev.conn r * s (k - shift - r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hfac, ← lfsrDiscrepancy_eq_sum_of_le prev s (k - shift) (nextCfg.len - shift) (by omega)]

end CommRing

/-! ### Computable Berlekamp–Massey synthesis and optimality -/

/-- Internal state of the computable Berlekamp–Massey algorithm over a field `F`. -/
structure BMState (F : Type u) [Field F] where
  /-- Current minimal LFSR. -/
  cur : LFSRConfig F
  /-- Reference LFSR saved at the most recent strict length increase. -/
  prev : LFSRConfig F
  /-- Steps elapsed since the most recent strict length increase. -/
  shift : ℕ
  /-- Positivity of `shift`, guaranteeing `conn 0 = 1` across every update step. -/
  shift_pos : 1 ≤ shift
  /-- Nonzero discrepancy recorded at the most recent strict length increase. -/
  prevDisc : F
  /-- Whether at least one strict length increase has occurred. -/
  hadJump : Bool

/-- Initial Berlekamp–Massey state before reading `s 0` (`L = 0, Λ = 1, shift = 1, b = 1`). -/
@[expose] def bmInitState (F : Type u) [Field F] : BMState F where
  cur :=
    ⟨0, fun j => if j = 0 then 1 else 0, ite_eq_left rfl,
      fun _ hj => ite_eq_right (Nat.ne_of_gt hj)⟩
  prev :=
    ⟨0, fun j => if j = 0 then 1 else 0, ite_eq_left rfl,
      fun _ hj => ite_eq_right (Nat.ne_of_gt hj)⟩
  shift := 1
  shift_pos := Nat.le_refl 1
  prevDisc := 1
  hadJump := false

section Field

variable {F : Type u} [Field F]

/-- One computable Berlekamp–Massey update processing `s m` at step `m`. -/
@[expose] def bmStep [DecidableEq F] (st : BMState F) (s : ℕ → F) (m : ℕ) : BMState F :=
  let d := lfsrDiscrepancy st.cur s m
  if d = 0 then
    { cur := st.cur, prev := st.prev, shift := st.shift + 1,
      shift_pos := Nat.succ_le_succ (Nat.zero_le st.shift),
      prevDisc := st.prevDisc, hadJump := st.hadJump }
  else
    let newLen := max st.cur.len (m + 1 - st.cur.len)
    let scale := d * st.prevDisc⁻¹
    let coeffs : Array F := Array.ofFn (n := newLen + 1) fun j =>
      st.cur.conn j.val - (if st.shift ≤ j.val then scale * st.prev.conn (j.val - st.shift) else 0)
    let newConn : ℕ → F := fun j =>
      if h : j < coeffs.size then coeffs[j] else 0
    let nextCfg : LFSRConfig F :=
      { len := newLen
        conn := newConn
        conn_zero := by
          have h0 : 0 < coeffs.size := by
            rw [Array.size_ofFn]
            exact Nat.zero_lt_succ newLen
          dsimp only [newConn]
          rw [dite_eq_left h0]
          dsimp only [coeffs]
          rw [Array.getElem_ofFn, ite_eq_right (Nat.not_le_of_gt st.shift_pos),
            st.cur.conn_zero, sub_zero]
        conn_eq_zero_of_gt := fun j hj => by
          have hnot : ¬ j < coeffs.size := by
            rw [Array.size_ofFn]
            omega
          dsimp only [newConn]
          rw [dite_eq_right hnot] }
    if 2 * st.cur.len ≤ m then
      { cur := nextCfg, prev := st.cur, shift := 1, shift_pos := Nat.le_refl 1,
        prevDisc := d, hadJump := true }
    else
      { cur := nextCfg, prev := st.prev, shift := st.shift + 1,
        shift_pos := Nat.succ_le_succ (Nat.zero_le st.shift),
        prevDisc := st.prevDisc, hadJump := st.hadJump }

/-- Run computable Berlekamp–Massey for `N` steps on `(s 0, …, s (N - 1))`. -/
@[expose] def berlekampMasseyRun [DecidableEq F] (s : ℕ → F) : ℕ → BMState F
  | 0 => bmInitState F
  | m + 1 => bmStep (berlekampMasseyRun s m) s m

/-- Minimal-length LFSR synthesized by Berlekamp–Massey for `(s 0, …, s (N - 1))`. -/
@[expose] def berlekampMasseyLFSR [DecidableEq F] (s : ℕ → F) (N : ℕ) : LFSRConfig F :=
  (berlekampMasseyRun s N).cur

/-- **Massey's exact length-update recurrence (1969):** at step `m`, `L_{m+1} = L_m` if
the discrepancy vanishes and `L_{m+1} = max L_m (m + 1 - L_m)` otherwise. -/
theorem bmStep_len_eq [DecidableEq F] (s : ℕ → F) (m : ℕ) :
    (berlekampMasseyLFSR s (m + 1)).len =
      if lfsrDiscrepancy (berlekampMasseyLFSR s m) s m = 0 then
        (berlekampMasseyLFSR s m).len
      else
        max (berlekampMasseyLFSR s m).len (m + 1 - (berlekampMasseyLFSR s m).len) := by
  unfold berlekampMasseyLFSR
  rw [berlekampMasseyRun, bmStep]
  dsimp only
  by_cases hd : lfsrDiscrepancy (berlekampMasseyRun s m).cur s m = 0
  · rw [ite_eq_left hd, ite_eq_left hd]
  · rw [ite_eq_right hd, ite_eq_right hd]
    split_ifs <;> rfl

/-- Pre-jump invariant before any nonzero term of `s` has been seen. -/
private structure BMNoJumpInv (s : ℕ → F) (m : ℕ) (st : BMState F) : Prop where
  cur_len_zero : st.cur.len = 0
  prev_len_zero : st.prev.len = 0
  shift_eq : st.shift = m + 1
  prefix_zero : ∀ k < m, s k = 0

/-- Post-jump invariant tracking the reference LFSR saved at the last strict length increase. -/
private structure BMHasJumpInv (s : ℕ → F) (m : ℕ) (st : BMState F) : Prop where
  shift_le : st.shift ≤ m
  prev_len_le : st.prev.len ≤ m - st.shift
  prev_gen : GeneratesSeqPrefix st.prev s (m - st.shift)
  prev_disc_eq : lfsrDiscrepancy st.prev s (m - st.shift) = st.prevDisc
  len_sum : st.cur.len + st.prev.len = m - st.shift + 1

/-- Full inductive invariant maintained by `berlekampMasseyRun`. -/
private structure BMInv (s : ℕ → F) (m : ℕ) (st : BMState F) : Prop where
  len_le : st.cur.len ≤ m
  gen : GeneratesSeqPrefix st.cur s m
  prevDisc_ne : st.prevDisc ≠ 0
  noJump : st.hadJump = false → BMNoJumpInv s m st
  hasJump : st.hadJump = true → BMHasJumpInv s m st

private theorem BMInv.length_balance {s : ℕ → F} {m : ℕ} {st : BMState F} (h : BMInv s m st) :
    st.cur.len + st.prev.len + st.shift = m + 1 := by
  cases hj : st.hadJump
  · have h0 := h.noJump hj
    rw [h0.cur_len_zero, h0.prev_len_zero, h0.shift_eq, zero_add, zero_add]
  · have h1 := h.hasJump hj
    rw [h1.len_sum]
    have := h1.shift_le
    omega

private theorem BMHasJumpInv.step_shift {s : ℕ → F} {m : ℕ} {st st' : BMState F}
    (h : BMHasJumpInv s m st) (hlen : st'.cur.len = st.cur.len)
    (hprev : st'.prev = st.prev) (hsh : st'.shift = st.shift + 1)
    (hdisc : st'.prevDisc = st.prevDisc) :
    BMHasJumpInv s (m + 1) st' := by
  have hsub : m + 1 - st'.shift = m - st.shift := by rw [hsh, Nat.succ_sub_succ]
  exact
    { shift_le := hsh ▸ Nat.succ_le_succ h.shift_le
      prev_len_le := hprev ▸ hsub ▸ h.prev_len_le
      prev_gen := hprev ▸ hsub ▸ h.prev_gen
      prev_disc_eq := hprev ▸ hsub ▸ hdisc ▸ h.prev_disc_eq
      len_sum := hlen ▸ hprev ▸ hsub ▸ h.len_sum }

private theorem bmStep_zero_inv [DecidableEq F] {s : ℕ → F} {m : ℕ} {st : BMState F}
    (ih : BMInv s m st) (hd : lfsrDiscrepancy st.cur s m = 0) :
    BMInv s (m + 1) (bmStep st s m) := by
  unfold bmStep
  dsimp only
  rw [ite_eq_left hd]
  refine
    { len_le := Nat.le_succ_of_le ih.len_le
      gen := fun k hk_ge hk_lt => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_lt) with hlt | rfl
        · exact ih.gen k hk_ge hlt
        · exact hd
      prevDisc_ne := ih.prevDisc_ne
      noJump := fun hnj => by
        have h := ih.noJump hnj
        refine
          { cur_len_zero := h.cur_len_zero
            prev_len_zero := h.prev_len_zero
            shift_eq := by
              have hsh := h.shift_eq
              dsimp only
              omega
            prefix_zero := fun k hk => by
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | hkm
              · exact h.prefix_zero k hlt
              · rw [hkm]
                have hd0 : lfsrDiscrepancy st.cur s m = s m := by
                  unfold lfsrDiscrepancy
                  rw [h.cur_len_zero, Finset.sum_range_one, st.cur.conn_zero, one_mul, Nat.sub_zero]
                exact hd0.symm.trans hd }
      hasJump := fun hhj => (ih.hasJump hhj).step_shift rfl rfl rfl rfl }

private theorem bmStep_nonzero_inv [DecidableEq F] {s : ℕ → F} {m : ℕ} {st : BMState F}
    (ih : BMInv s m st) (hd : lfsrDiscrepancy st.cur s m ≠ 0) :
    BMInv s (m + 1) (bmStep st s m) := by
  unfold bmStep
  extract_lets d newLen scale coeffs newConn nextCfg
  rw [ite_eq_right hd]
  -- Verify that `nextCfg` accommodates the shifted previous LFSR and cancels the discrepancy.
  have hprev_le : st.prev.len + st.shift ≤ newLen := by
    have := ih.length_balance
    have : m + 1 - st.cur.len ≤ newLen := le_max_right _ _
    omega
  have hnext_disc : ∀ k : ℕ,
      lfsrDiscrepancy nextCfg s k =
        lfsrDiscrepancy st.cur s k - scale * lfsrDiscrepancy st.prev s (k - st.shift) := by
    intro k
    refine lfsrDiscrepancy_linear_comb st.cur st.prev nextCfg s st.shift scale
      (le_max_left _ _) hprev_le (fun j hj => ?_) k
    have hj_lt : j < coeffs.size := by
      rw [Array.size_ofFn]
      exact Nat.lt_succ_of_le hj
    dsimp only [nextCfg, newConn]
    rw [dite_eq_left hj_lt]
    dsimp only [coeffs]
    rw [Array.getElem_ofFn]
  have hnext_gen : GeneratesSeqPrefix nextCfg s (m + 1) := by
    intro k hk_ge hk_lt
    cases hbj : st.hadJump
    · have h := ih.noJump hbj
      have hnew : newLen = m + 1 := by simp [newLen, h.cur_len_zero]
      change newLen ≤ k at hk_ge
      omega
    · have h := ih.hasJump hbj
      rw [hnext_disc k]
      have hk_ge' : newLen ≤ k := hk_ge
      have hcur_le_k : st.cur.len ≤ k := le_trans (le_max_left _ _) hk_ge'
      have hprev_le_ksub : st.prev.len ≤ k - st.shift := by
        have hle : m + 1 - st.cur.len ≤ newLen := le_max_right _ _
        have hsh := h.shift_le
        have hsum := h.len_sum
        omega
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_lt) with hlt | rfl
      · have hsh_pos := st.shift_pos
        rw [ih.gen k hcur_le_k hlt,
          h.prev_gen (k - st.shift) hprev_le_ksub (by omega), mul_zero, sub_zero]
      · rw [h.prev_disc_eq]
        dsimp only [scale, d]
        rw [mul_assoc, inv_mul_cancel₀ ih.prevDisc_ne, mul_one, sub_self]
  -- Split on whether the register length strictly increases (`2 * L ≤ m`).
  by_cases hjump : 2 * st.cur.len ≤ m
  · rw [ite_eq_left hjump]
    have hnew_eq : newLen = m + 1 - st.cur.len := max_eq_right (by omega)
    refine
      { len_le := by
          change newLen ≤ m + 1
          omega
        gen := hnext_gen
        prevDisc_ne := hd
        noJump := fun h => Bool.noConfusion h
        hasJump := fun _ =>
          { shift_le := Nat.le_add_left 1 m
            prev_len_le := (Nat.add_sub_cancel m 1).symm ▸ ih.len_le
            prev_gen := (Nat.add_sub_cancel m 1).symm ▸ ih.gen
            prev_disc_eq := congrArg (lfsrDiscrepancy st.cur s) (Nat.add_sub_cancel m 1)
            len_sum := by
              change newLen + st.cur.len = m + 1 - 1 + 1
              have hlen_le := ih.len_le
              omega } }
  · rw [ite_eq_right hjump]
    have hnew_eq : newLen = st.cur.len := max_eq_left (by omega)
    have hhj : st.hadJump = true := by
      cases hbj : st.hadJump
      · have hcur0 := (ih.noJump hbj).cur_len_zero
        omega
      · rfl
    exact
      { len_le := by
          change newLen ≤ m + 1
          have hlen_le := ih.len_le
          omega
        gen := hnext_gen
        prevDisc_ne := ih.prevDisc_ne
        noJump := fun hfalse => Bool.noConfusion (hhj.symm.trans hfalse)
        hasJump := fun _ => (ih.hasJump hhj).step_shift hnew_eq rfl rfl rfl }

private theorem berlekampMasseyRun_inv [DecidableEq F] (s : ℕ → F) :
    ∀ m : ℕ, BMInv s m (berlekampMasseyRun s m)
  | 0 =>
      { len_le := Nat.le_refl 0
        gen := fun k _ hk => absurd hk (Nat.not_lt_zero k)
        prevDisc_ne := one_ne_zero
        noJump := fun _ =>
          { cur_len_zero := rfl
            prev_len_zero := rfl
            shift_eq := rfl
            prefix_zero := fun k hk => absurd hk (Nat.not_lt_zero k) }
        hasJump := fun h => absurd h Bool.false_ne_true }
  | m + 1 => by
      have ih := berlekampMasseyRun_inv s m
      change BMInv s (m + 1) (bmStep (berlekampMasseyRun s m) s m)
      by_cases hd : lfsrDiscrepancy (berlekampMasseyRun s m).cur s m = 0
      · exact bmStep_zero_inv ih hd
      · exact bmStep_nonzero_inv ih hd

/-- The current length and the shifted reference length always sum to the prefix
length plus one. This controls the support of the next connection update. -/
theorem berlekampMasseyRun_length_balance [DecidableEq F] (s : ℕ → F) (m : ℕ) :
    let st := berlekampMasseyRun s m
    st.cur.len + st.prev.len + st.shift = m + 1 :=
  (berlekampMasseyRun_inv s m).length_balance

/-- **Berlekamp–Massey optimality theorem (1968/1969):** `berlekampMasseyLFSR s N`
generates `(s 0, …, s (N - 1))`, has length `≤ N`, and minimizes length among all LFSRs generating
`(s 0, …, s (N - 1))`. -/
theorem berlekampMasseyLFSR_generates_and_minimal [DecidableEq F] (s : ℕ → F) (N : ℕ) :
    (berlekampMasseyLFSR s N).len ≤ N ∧
      GeneratesSeqPrefix (berlekampMasseyLFSR s N) s N ∧
      ∀ R' : LFSRConfig F, GeneratesSeqPrefix R' s N →
        (berlekampMasseyLFSR s N).len ≤ R'.len := by
  have hinv := berlekampMasseyRun_inv s N
  refine ⟨hinv.len_le, hinv.gen, fun R' hR' => ?_⟩
  cases hbj : (berlekampMasseyRun s N).hadJump
  · have hcur0 := (hinv.noJump hbj).cur_len_zero
    unfold berlekampMasseyLFSR
    rw [hcur0]
    exact Nat.zero_le _
  · have h := hinv.hasJump hbj
    set mp := N - (berlekampMasseyRun s N).shift
    have hpos := (berlekampMasseyRun s N).shift_pos
    have hsh := h.shift_le
    have hsum := h.len_sum
    have hR'_mp : GeneratesSeqPrefix R' s (mp + 1) :=
      fun k hk1 hk2 => hR' k hk1 (by omega)
    have hlb := massey_length_lower_bound (berlekampMasseyRun s N).prev R' s mp
      h.prev_len_le h.prev_gen (h.prev_disc_eq.symm ▸ hinv.prevDisc_ne) hR'_mp
    unfold berlekampMasseyLFSR
    omega

/-! ### Uniqueness dichotomy and Hankel matrix rank -/

private theorem bmLen_ge_sub_of_generates_prefix [DecidableEq F]
    (s : ℕ → F) (N M : ℕ) (R' : LFSRConfig F)
    (hlt : R'.len < (berlekampMasseyLFSR s N).len) (hgen : GeneratesSeqPrefix R' s M) :
    M + 1 - R'.len ≤ (berlekampMasseyLFSR s N).len := by
  obtain ⟨_, hBM_gen, hBM_min⟩ := berlekampMasseyLFSR_generates_and_minimal s N
  have hnot_gen : ¬ GeneratesSeqPrefix R' s N := fun h =>
    not_le_of_gt hlt (hBM_min R' h)
  have hfail_ne : Set.Nonempty
      {k : ℕ | R'.len ≤ k ∧ k < N ∧ lfsrDiscrepancy R' s k ≠ 0} := by
    by_contra hempty
    apply hnot_gen
    intro k hk1 hk2
    by_contra hd0
    exact hempty ⟨k, hk1, hk2, hd0⟩
  let k₀ := WellFounded.min Nat.lt_wfRel.wf _ hfail_ne
  obtain ⟨hk₀_ge, hk₀_lt, hk₀_disc⟩ := WellFounded.min_mem Nat.lt_wfRel.wf _ hfail_ne
  have hk₀_gen : GeneratesSeqPrefix R' s k₀ := fun k hk1 hk2 => by
    by_contra hd0
    exact WellFounded.not_lt_min Nat.lt_wfRel.wf
      {u : ℕ | R'.len ≤ u ∧ u < N ∧ lfsrDiscrepancy R' s u ≠ 0}
      ⟨hk1, lt_trans hk2 hk₀_lt, hd0⟩ hk2
  have hk₀_ge_M : M ≤ k₀ := by
    by_contra hltM
    exact hk₀_disc (hgen k₀ hk₀_ge (by omega))
  have hR_gen_k₀ : GeneratesSeqPrefix (berlekampMasseyLFSR s N) s (k₀ + 1) :=
    fun k hk1 hk2 => hBM_gen k hk1 (by omega)
  have hlb := massey_length_lower_bound R' (berlekampMasseyLFSR s N) s k₀ hk₀_ge hk₀_gen
    hk₀_disc hR_gen_k₀
  omega

/-- When `N < 2 * L`, shifting the saved reference LFSR yields a second distinct minimal-length
LFSR generating `(s 0, …, s (N - 1))`. -/
private theorem exists_distinct_minimal_lfsr_of_gt [DecidableEq F]
    (s : ℕ → F) (N : ℕ) (hgt : ¬ 2 * (berlekampMasseyLFSR s N).len ≤ N) :
    ∃ R' : LFSRConfig F, R'.len = (berlekampMasseyLFSR s N).len ∧
      GeneratesSeqPrefix R' s N ∧
      ∃ j : ℕ, R'.conn j ≠ (berlekampMasseyLFSR s N).conn j := by
  set st := berlekampMasseyRun s N
  set R := berlekampMasseyLFSR s N
  have hinv := berlekampMasseyRun_inv s N
  obtain ⟨_, hBM_gen, _⟩ := berlekampMasseyLFSR_generates_and_minimal s N
  have hL_pos : 1 ≤ R.len := by omega
  have hhj : st.hadJump = true := by
    cases hbj : st.hadJump
    · have hlen0 : R.len = 0 := (hinv.noJump hbj).cur_len_zero
      omega
    · rfl
  have h := hinv.hasJump hhj
  have hsh : st.shift ≤ N := h.shift_le
  have hsum : st.cur.len + st.prev.len = N - st.shift + 1 := h.len_sum
  have hpos := st.shift_pos
  have hprev_sh : st.prev.len + st.shift ≤ R.len := by
    have hgt' : ¬ 2 * st.cur.len ≤ N := hgt
    change st.prev.len + st.shift ≤ st.cur.len
    omega
  -- Perturb `R` by adding `X ^ st.shift * st.prev`.
  let R' : LFSRConfig F :=
    { len := R.len
      conn := fun j =>
        if R.len < j then 0
        else R.conn j - (if st.shift ≤ j then (-1 : F) * st.prev.conn (j - st.shift) else 0)
      conn_zero := by
        rw [ite_eq_right (Nat.not_lt_zero R.len),
          ite_eq_right (Nat.not_le_of_gt st.shift_pos), R.conn_zero, sub_zero]
      conn_eq_zero_of_gt := fun _ hj => ite_eq_left hj }
  have hR'_gen : GeneratesSeqPrefix R' s N := by
    intro k hk_ge hk_lt
    have hdisc := lfsrDiscrepancy_linear_comb R st.prev R' s st.shift (-1 : F)
      (le_refl R.len) hprev_sh (fun j hj => ite_eq_right (Nat.not_lt.mpr hj)) k
    have hk_ge' : R.len ≤ k := hk_ge
    have hprev_k : st.prev.len ≤ k - st.shift := by omega
    have hk_sh_lt : k - st.shift < N - st.shift := by omega
    rw [hdisc, hBM_gen k hk_ge' hk_lt, h.prev_gen (k - st.shift) hprev_k hk_sh_lt,
      mul_zero, sub_zero]
  have hsh_le : st.shift ≤ R.len := by omega
  have hR'_sh : R'.conn st.shift = R.conn st.shift + 1 := by
    dsimp only [R']
    rw [ite_eq_right (Nat.not_lt.mpr hsh_le), ite_eq_left (le_refl st.shift),
      Nat.sub_self, st.prev.conn_zero]
    ring
  refine ⟨R', rfl, hR'_gen, st.shift, fun heq => ?_⟩
  rw [hR'_sh] at heq
  have h10 : (1 : F) = 0 := by
    have := congrArg (fun x => x - R.conn st.shift) heq
    simp only [add_sub_cancel_left, sub_self] at this
    exact this
  exact one_ne_zero h10

/-- When `2 * L ≤ N`, any minimal-length LFSR generating `(s 0, …, s (N - 1))` agrees with
`berlekampMasseyLFSR s N` at every coefficient. -/
private theorem conn_eq_of_two_mul_len_le [DecidableEq F] (s : ℕ → F) (N : ℕ)
    (h2L : 2 * (berlekampMasseyLFSR s N).len ≤ N) (R' : LFSRConfig F)
    (hlen' : R'.len = (berlekampMasseyLFSR s N).len) (hgen' : GeneratesSeqPrefix R' s N)
    (j : ℕ) : R'.conn j = (berlekampMasseyLFSR s N).conn j := by
  set R := berlekampMasseyLFSR s N
  obtain ⟨_, hBM_gen, _⟩ := berlekampMasseyLFSR_generates_and_minimal s N
  by_contra hne
  -- Take the least index `r ≥ 1` where `R'.conn r ≠ R.conn r`.
  have hne_set : Set.Nonempty {r : ℕ | R'.conn r ≠ R.conn r} := ⟨j, hne⟩
  let r := WellFounded.min Nat.lt_wfRel.wf _ hne_set
  have hr_ne : R'.conn r ≠ R.conn r := WellFounded.min_mem Nat.lt_wfRel.wf _ hne_set
  have hr_min : ∀ i < r, R'.conn i = R.conn i := fun i hi => by
    by_contra h
    exact WellFounded.not_lt_min Nat.lt_wfRel.wf {u : ℕ | R'.conn u ≠ R.conn u} h hi
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, R'.conn_zero, R.conn_zero] at hr_ne
    exact hr_ne rfl
  have hr_le : r ≤ R.len := by
    by_contra hgt
    have hgt' : R.len < r := by omega
    rw [R'.conn_eq_zero_of_gt r (hlen'.symm ▸ hgt'), R.conn_eq_zero_of_gt r hgt'] at hr_ne
    exact hr_ne rfl
  -- Normalize the shifted difference `(R' - R) / X ^ r` into a shorter LFSR of length `L - r`.
  set a := R'.conn r - R.conn r
  have ha_ne : a ≠ 0 := sub_ne_zero.mpr hr_ne
  let R'' : LFSRConfig F :=
    { len := R.len - r
      conn := fun i => a⁻¹ * (R'.conn (i + r) - R.conn (i + r))
      conn_zero := by
        rw [zero_add]
        exact inv_mul_cancel₀ ha_ne
      conn_eq_zero_of_gt := fun i hi => by
        have hgt' : R.len < i + r := by omega
        rw [R'.conn_eq_zero_of_gt (i + r) (hlen'.symm ▸ hgt'),
          R.conn_eq_zero_of_gt (i + r) hgt', sub_self, mul_zero] }
  have hR''_gen : GeneratesSeqPrefix R'' s (N - r) := by
    intro k hk_ge hk_lt
    have hk_ge' : R.len - r ≤ k := hk_ge
    have hm_ge : R.len ≤ k + r := by omega
    have hm_lt : k + r < N := by omega
    have hd1 : lfsrDiscrepancy R' s (k + r) = 0 := hgen' (k + r) (hlen'.symm ▸ hm_ge) hm_lt
    have hd2 : lfsrDiscrepancy R s (k + r) = 0 := hBM_gen (k + r) hm_ge hm_lt
    have hdiff :
        (∑ u ∈ Finset.range (R.len + 1), (R'.conn u - R.conn u) * s (k + r - u)) = 0 := by
      have h1 : lfsrDiscrepancy R' s (k + r) =
          ∑ u ∈ Finset.range (R.len + 1), R'.conn u * s (k + r - u) := by
        unfold lfsrDiscrepancy
        rw [hlen']
      have hsub : (∑ u ∈ Finset.range (R.len + 1), (R'.conn u - R.conn u) * s (k + r - u)) =
          lfsrDiscrepancy R' s (k + r) - lfsrDiscrepancy R s (k + r) := by
        rw [h1]
        unfold lfsrDiscrepancy
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => sub_mul _ _ _
      rw [hsub, hd1, hd2, sub_self]
    have hshift :
        (∑ i ∈ Finset.range (R.len - r + 1),
            (R'.conn (i + r) - R.conn (i + r)) * s (k - i)) =
          ∑ u ∈ Finset.range (R.len + 1), (R'.conn u - R.conn u) * s (k + r - u) := by
      rw [sum_range_shift_of_zero_lt hr_le _ fun u hu => by rw [hr_min u hu, sub_self, zero_mul]]
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_add_right]
    unfold lfsrDiscrepancy
    dsimp only [R'']
    have hfac :
        (∑ i ∈ Finset.range (R.len - r + 1),
            a⁻¹ * (R'.conn (i + r) - R.conn (i + r)) * s (k - i)) =
          a⁻¹ * ∑ i ∈ Finset.range (R.len - r + 1),
            (R'.conn (i + r) - R.conn (i + r)) * s (k - i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hfac, hshift, hdiff, mul_zero]
  have hlb := bmLen_ge_sub_of_generates_prefix s N (N - r) R''
    (by
      change R.len - r < R.len
      omega) hR''_gen
  change N - r + 1 - (R.len - r) ≤ R.len at hlb
  omega

/-- **Massey's uniqueness criterion (1969, complete `iff`):** the minimal-length LFSR
for `(s 0, …, s (N - 1))` has unique connection coefficients if and only if `2 * L ≤ N`. -/
theorem berlekampMasseyLFSR_unique_iff [DecidableEq F] (s : ℕ → F) (N : ℕ) :
    (∀ R' : LFSRConfig F, R'.len = (berlekampMasseyLFSR s N).len →
      GeneratesSeqPrefix R' s N →
      ∀ j : ℕ, R'.conn j = (berlekampMasseyLFSR s N).conn j) ↔
      2 * (berlekampMasseyLFSR s N).len ≤ N := by
  constructor
  · intro huniq
    by_contra hgt
    obtain ⟨R', hlen', hgen', j, hne⟩ := exists_distinct_minimal_lfsr_of_gt s N hgt
    exact hne (huniq R' hlen' hgen' j)
  · exact conn_eq_of_two_mul_len_le s N

end Field

/-- Computable `r × c` Hankel matrix `H_{i, j} = s (i + j)` attached to a sequence `s : ℕ → F`. -/
@[expose] def seqHankelMatrix {F : Type u} (s : ℕ → F) (r c : ℕ) : Matrix (Fin r) (Fin c) F :=
  fun i j => s (i.val + j.val)

section Hankel

variable {F : Type u} [Field F] [DecidableEq F]

/-- Every row of the `m × (N + 1 - m)` Hankel matrix lies in the span of its first `L` rows. -/
private theorem seqHankelMatrix_row_mem_span_first
    (s : ℕ → F) (N m : ℕ) (hm₁ : (berlekampMasseyLFSR s N).len ≤ m) (i : Fin m) :
    (fun j : Fin (N + 1 - m) => seqHankelMatrix s m (N + 1 - m) i j) ∈
      Submodule.span F (Set.range fun k : Fin (berlekampMasseyLFSR s N).len =>
        fun j : Fin (N + 1 - m) =>
          seqHankelMatrix s m (N + 1 - m) ⟨k.val, lt_of_lt_of_le k.isLt hm₁⟩ j) := by
  set R := berlekampMasseyLFSR s N
  set L := R.len
  set c := N + 1 - m
  let row : Fin m → (Fin c → F) := fun r j => seqHankelMatrix s m c r j
  let S : Submodule F (Fin c → F) :=
    Submodule.span F (Set.range fun k : Fin L => row ⟨k.val, lt_of_lt_of_le k.isLt hm₁⟩)
  obtain ⟨_, hBM_gen, _⟩ := berlekampMasseyLFSR_generates_and_minimal s N
  change row i ∈ S
  induction hval : i.val using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    by_cases hd : d < L
    · exact Submodule.subset_span ⟨⟨d, hd⟩, congrArg row (Fin.ext hval.symm)⟩
    · have hd_ge : L ≤ d := Nat.le_of_not_lt hd
      have hcomb :
          row i = - ∑ r : Fin L, R.conn (r.val + 1) • row ⟨d - (r.val + 1), by omega⟩ := by
        ext j
        have hij_ge : L ≤ d + j.val := by omega
        have hij_lt : d + j.val < N := by omega
        have hzero := hBM_gen (d + j.val) hij_ge hij_lt
        unfold lfsrDiscrepancy at hzero
        rw [Finset.sum_range_succ', R.conn_zero, one_mul, Nat.sub_zero] at hzero
        have hsum_eq :
            (∑ r : Fin L, R.conn (r.val + 1) * s (d - (r.val + 1) + j.val)) =
              ∑ r ∈ Finset.range L, R.conn (r + 1) * s (d + j.val - (r + 1)) := by
          rw [Fin.sum_univ_eq_sum_range (fun r => R.conn (r + 1) * s (d - (r + 1) + j.val))]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_lt : r < L := Finset.mem_range.mp hr
          congr 2
          omega
        have hs_eq : s (d + j.val) =
            - ∑ r : Fin L, R.conn (r.val + 1) * s (d - (r.val + 1) + j.val) := by
          rw [hsum_eq]
          exact eq_neg_of_add_eq_zero_right hzero
        simpa [row, seqHankelMatrix, hval] using hs_eq
      rw [hcomb]
      refine Submodule.neg_mem S (Submodule.sum_mem S fun r _ => ?_)
      exact Submodule.smul_mem S _
        (ih (d - (r.val + 1)) (by omega) ⟨d - (r.val + 1), by omega⟩ rfl)

/-- The first `L` rows of the `m × (N + 1 - m)` Hankel matrix are linearly independent whenever
`L ≤ m` and `L + m ≤ N + 1`. -/
private theorem seqHankelMatrix_firstRows_linearIndependent
    (s : ℕ → F) (N m : ℕ) (hm₁ : (berlekampMasseyLFSR s N).len ≤ m)
    (hm₂ : (berlekampMasseyLFSR s N).len + m ≤ N + 1) :
    LinearIndependent F (fun k : Fin (berlekampMasseyLFSR s N).len =>
      fun j : Fin (N + 1 - m) =>
        seqHankelMatrix s m (N + 1 - m) ⟨k.val, lt_of_lt_of_le k.isLt hm₁⟩ j) := by
  set L := (berlekampMasseyLFSR s N).len
  set c := N + 1 - m
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra hne
  -- Locate the highest index `t < L` with `a t ≠ 0` in the nontrivial linear dependence.
  have hex : ∃ k : Fin L, a k ≠ 0 := by
    by_contra hall
    exact hne fun k => by_contra fun hk => hall ⟨k, hk⟩
  have hfilt_ne : (Finset.univ.filter fun k : Fin L => a k ≠ 0).Nonempty := by
    rcases hex with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let kmax := (Finset.univ.filter fun k : Fin L => a k ≠ 0).max' hfilt_ne
  have hkmax_mem := Finset.max'_mem _ hfilt_ne
  have hkmax_ne : a kmax ≠ 0 := (Finset.mem_filter.mp hkmax_mem).right
  have hkmax_top : ∀ k : Fin L, kmax < k → a k = 0 := fun k hk => by
    by_contra hne'
    have hle := Finset.le_max' (Finset.univ.filter fun u : Fin L => a u ≠ 0) k
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne'⟩)
    exact not_lt_of_ge hle hk
  set t := kmax.val
  have ht_lt_L : t < L := kmax.isLt
  set ctop := a kmax
  -- Reverse and normalize `a` into a length-`t` LFSR generating `s` up to `t + c`.
  let R' : LFSRConfig F :=
    { len := t
      conn := fun r => if hr : r ≤ t then ctop⁻¹ * a ⟨t - r, by omega⟩ else 0
      conn_zero := by
        rw [dite_eq_left (Nat.zero_le t)]
        have hfin : (⟨t - 0, by omega⟩ : Fin L) = kmax := Fin.ext (Nat.sub_zero t)
        rw [hfin]
        exact inv_mul_cancel₀ hkmax_ne
      conn_eq_zero_of_gt := fun r hr => dite_eq_right (Nat.not_le_of_gt hr) }
  have hR'_gen : GeneratesSeqPrefix R' s (t + c) := by
    intro k hk_ge hk_lt
    have hk_ge' : t ≤ k := hk_ge
    set j : Fin c := ⟨k - t, by omega⟩
    have hj_eq : (∑ u : Fin L, a u * s (u.val + j.val)) = 0 := by
      have h0 := congrFun ha j
      simpa [seqHankelMatrix] using h0
    have htrunc :
        (∑ u ∈ Finset.range (t + 1),
            if h : u < L then a ⟨u, h⟩ * s (u + j.val) else 0) =
          ∑ u : Fin L, a u * s (u.val + j.val) := by
      have h1 : (∑ u : Fin L, a u * s (u.val + j.val)) =
          ∑ u ∈ Finset.range L, if h : u < L then a ⟨u, h⟩ * s (u + j.val) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun u _ => by rw [dite_eq_left u.isLt]
      rw [h1]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt ht_lt_L))
        fun u hu hnot => ?_
      have hu_lt : u < L := Finset.mem_range.mp hu
      rw [dite_eq_left hu_lt]
      have hu_gt : kmax < ⟨u, hu_lt⟩ := by
        rw [Finset.mem_range] at hnot
        change t < u
        omega
      rw [hkmax_top ⟨u, hu_lt⟩ hu_gt, zero_mul]
    unfold lfsrDiscrepancy
    dsimp only [R']
    have hrev :
        (∑ r ∈ Finset.range (t + 1),
            (if hr : r ≤ t then ctop⁻¹ * a ⟨t - r, by omega⟩ else 0) * s (k - r)) =
          ctop⁻¹ * ∑ u ∈ Finset.range (t + 1),
            if h : u < L then a ⟨u, h⟩ * s (u + j.val) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun u =>
        ctop⁻¹ * if h : u < L then a ⟨u, h⟩ * s (u + j.val) else 0) (t + 1)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have htr_lt : t - r < L := by omega
      have hidx : k - r = t - r + j.val := by
        dsimp only [j]
        omega
      rw [Nat.add_sub_cancel, dite_eq_left hr_le, dite_eq_left htr_lt, hidx]
      ring
    rw [hrev, htrunc, hj_eq, mul_zero]
  have hlb := bmLen_ge_sub_of_generates_prefix s N (t + c) R' ht_lt_L hR'_gen
  change t + c + 1 - t ≤ L at hlb
  omega

/-- **Kronecker–Massey Hankel rank theorem:** whenever `L = (berlekampMasseyLFSR s N).len`
satisfies `L ≤ m` and `L + m ≤ N + 1`, the `m × (N + 1 - m)` Hankel matrix on
`(s 0, …, s (N - 1))` has exact rank `L`. -/
theorem seqHankelMatrix_rank_eq_bmLen
    (s : ℕ → F) (N m : ℕ) (hm₁ : (berlekampMasseyLFSR s N).len ≤ m)
    (hm₂ : (berlekampMasseyLFSR s N).len + m ≤ N + 1) :
    (seqHankelMatrix s m (N + 1 - m)).rank = (berlekampMasseyLFSR s N).len := by
  set L := (berlekampMasseyLFSR s N).len
  set c := N + 1 - m
  set H := seqHankelMatrix s m c
  let row : Fin m → (Fin c → F) := fun i j => H i j
  let firstRows : Fin L → (Fin c → F) := fun k => row ⟨k.val, lt_of_lt_of_le k.isLt hm₁⟩
  let S : Submodule F (Fin c → F) := Submodule.span F (Set.range firstRows)
  have hrange_eq : LinearMap.range H.transpose.mulVecLin = S := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : H.transpose.mulVecLin v = ∑ i : Fin m, v i • row i := by
        ext j
        simp [Matrix.vecMul, dotProduct, row]
      rw [hv]
      exact Submodule.sum_mem S fun i _ =>
        Submodule.smul_mem S (v i) (seqHankelMatrix_row_mem_span_first s N m hm₁ i)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single ⟨k.val, lt_of_lt_of_le k.isLt hm₁⟩ 1, ?_⟩
      ext j
      simp [Matrix.vecMul, dotProduct, firstRows, row, Pi.single_apply]
  have hli : LinearIndependent F firstRows :=
    seqHankelMatrix_firstRows_linearIndependent s N m hm₁ hm₂
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin, hrange_eq,
    finrank_span_eq_card hli, Fintype.card_fin]

end Hankel

end Cslib.Code.BerlekampMasseyBCHForney
