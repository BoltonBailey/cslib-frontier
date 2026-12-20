/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank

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
    lfsrDiscrepancy R s m = ∑ j ∈ Finset.range (K + 1), R.conn j * s (m - j) :=
  Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hK)) fun j _ hnot => by
    rw [R.conn_eq_zero_of_gt j (Nat.not_lt.mp (Finset.mem_range.not.mp hnot)), zero_mul]

end Semiring

private theorem sum_range_shift_of_zero_lt {M : Type u} [AddCommMonoid M]
    {L r : ℕ} (hr : r ≤ L) (f : ℕ → M) (hzero : ∀ u < r, f u = 0) :
    (∑ u ∈ Finset.range (L + 1), f u) = ∑ i ∈ Finset.range (L - r + 1), f (i + r) := by
  rw [show L + 1 = r + (L - r + 1) by omega, Finset.sum_range_add,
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
  -- Evaluate the double convolution sum row-by-row using `hgen'` to obtain `0`.
  have hS0 :
      (∑ i ∈ Finset.range (R.len + 1),
        ∑ j ∈ Finset.range (R'.len + 1), R.conn i * R'.conn j * s (m - i - j)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hi_le : i ≤ R.len := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc (∑ j ∈ Finset.range (R'.len + 1), R.conn i * R'.conn j * s (m - i - j))
          = R.conn i * lfsrDiscrepancy R' s (m - i) := by
            simp only [lfsrDiscrepancy, Finset.mul_sum, mul_assoc]
        _ = 0 := by rw [hgen' (m - i) (by omega) (by omega), mul_zero]
  -- Evaluate the same double sum column-by-column using `hgen` to isolate `Δ_m`.
  have hS1 :
      (∑ i ∈ Finset.range (R.len + 1),
        ∑ j ∈ Finset.range (R'.len + 1), R.conn i * R'.conn j * s (m - i - j)) =
        lfsrDiscrepancy R s m := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => show
          (∑ i ∈ Finset.range (R.len + 1), R.conn i * R'.conn j * s (m - i - j)) =
            R'.conn j * lfsrDiscrepancy R s (m - j) by
          rw [lfsrDiscrepancy, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Nat.sub_right_comm, mul_comm (R.conn i), mul_assoc],
      Finset.sum_range_succ', Finset.sum_eq_zero fun k hk => by
        have hk_lt : k < R'.len := Finset.mem_range.mp hk
        rw [hgen (m - (k + 1)) (by omega) (by omega), mul_zero],
      zero_add, R'.conn_zero, one_mul, Nat.sub_zero]
  exact hdisc (hS1.symm.trans hS0)

private theorem lfsrDiscrepancy_linear_comb
    (cur prev nextCfg : LFSRConfig F) (s : ℕ → F) (shift : ℕ) (scale : F)
    (hcur_le : cur.len ≤ nextCfg.len) (hprev_le : prev.len + shift ≤ nextCfg.len)
    (hconn : ∀ j ≤ nextCfg.len,
      nextCfg.conn j =
        cur.conn j - (if shift ≤ j then scale * prev.conn (j - shift) else 0)) (k : ℕ) :
    lfsrDiscrepancy nextCfg s k =
      lfsrDiscrepancy cur s k - scale * lfsrDiscrepancy prev s (k - shift) := by
  rw [lfsrDiscrepancy, Finset.sum_congr rfl fun j hj => by
      rw [hconn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), sub_mul],
    Finset.sum_sub_distrib, ← lfsrDiscrepancy_eq_sum_of_le cur s k nextCfg.len hcur_le]
  congr 1
  rw [sum_range_shift_of_zero_lt (by omega : shift ≤ nextCfg.len) _ fun u hu => by
      rw [ite_eq_right (Nat.not_le_of_gt hu), zero_mul],
    lfsrDiscrepancy_eq_sum_of_le prev s (k - shift) (nextCfg.len - shift) (by omega),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by
    rw [ite_eq_left (Nat.le_add_left shift r), Nat.add_sub_cancel, Nat.add_comm r shift,
      ← Nat.sub_sub, mul_assoc]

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
  · obtain ⟨h1, h2, h3, _⟩ := h.noJump hj
    omega
  · obtain ⟨h1, _, _, _, h2⟩ := h.hasJump hj
    omega

private theorem BMHasJumpInv.step_shift {s : ℕ → F} {m : ℕ} {st st' : BMState F}
    (h : BMHasJumpInv s m st) (hlen : st'.cur.len = st.cur.len)
    (hprev : st'.prev = st.prev) (hsh : st'.shift = st.shift + 1)
    (hdisc : st'.prevDisc = st.prevDisc) :
    BMHasJumpInv s (m + 1) st' := by
  have hsub : m + 1 - st'.shift = m - st.shift := by rw [hsh, Nat.succ_sub_succ]
  exact ⟨hsh ▸ Nat.succ_le_succ h.shift_le, hprev ▸ hsub ▸ h.prev_len_le,
    hprev ▸ hsub ▸ h.prev_gen, hprev ▸ hsub ▸ hdisc ▸ h.prev_disc_eq,
    hlen ▸ hprev ▸ hsub ▸ h.len_sum⟩

private theorem bmStep_zero_inv [DecidableEq F] {s : ℕ → F} {m : ℕ} {st : BMState F}
    (ih : BMInv s m st) (hd : lfsrDiscrepancy st.cur s m = 0) :
    BMInv s (m + 1) (bmStep st s m) := by
  unfold bmStep
  dsimp only
  rw [ite_eq_left hd]
  refine ⟨Nat.le_succ_of_le ih.len_le,
    fun k hk_ge hk_lt =>
      (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_lt)).elim (ih.gen k hk_ge) (· ▸ hd),
    ih.prevDisc_ne, fun hnj => ?_, fun hhj => (ih.hasJump hhj).step_shift rfl rfl rfl rfl⟩
  have h := ih.noJump hnj
  exact ⟨h.cur_len_zero, h.prev_len_zero, congrArg (· + 1) h.shift_eq, fun k hk =>
    (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk)).elim (h.prefix_zero k) fun hkm => by
      rw [hkm]
      simpa only [lfsrDiscrepancy, h.cur_len_zero, Nat.zero_add, Finset.sum_range_one,
        st.cur.conn_zero, one_mul, Nat.sub_zero] using hd⟩

private theorem bmStep_nonzero_inv [DecidableEq F] {s : ℕ → F} {m : ℕ} {st : BMState F}
    (ih : BMInv s m st) (hd : lfsrDiscrepancy st.cur s m ≠ 0) :
    BMInv s (m + 1) (bmStep st s m) := by
  unfold bmStep
  extract_lets d newLen scale coeffs newConn nextCfg
  rw [ite_eq_right hd]
  have hbal := ih.length_balance
  have hlen_le := ih.len_le
  have hnew_le : newLen ≤ m + 1 := by omega
  have hprev_le : st.prev.len + st.shift ≤ nextCfg.len := by
    have : m + 1 - st.cur.len ≤ nextCfg.len := le_max_right _ _
    omega
  have hnext_disc : ∀ k, lfsrDiscrepancy nextCfg s k =
      lfsrDiscrepancy st.cur s k - scale * lfsrDiscrepancy st.prev s (k - st.shift) :=
    lfsrDiscrepancy_linear_comb st.cur st.prev nextCfg s st.shift scale
      (le_max_left _ _) hprev_le fun j hj => by
        simp only [nextCfg, newConn, coeffs, Array.size_ofFn, Nat.lt_succ_of_le hj, ↓reduceDIte,
          Array.getElem_ofFn]
  have hnext_gen : GeneratesSeqPrefix nextCfg s (m + 1) := by
    intro k hk_ge hk_lt
    change newLen ≤ k at hk_ge
    cases hbj : st.hadJump
    · have := (ih.noJump hbj).cur_len_zero
      omega
    · obtain ⟨hsh, _, hpgen, hpdisc, hsum⟩ := ih.hasJump hbj
      rw [hnext_disc k]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_lt) with hlt | rfl
      · have := st.shift_pos
        rw [ih.gen k (le_trans (le_max_left _ _) hk_ge) hlt,
          hpgen (k - st.shift) (by omega) (by omega), mul_zero, sub_zero]
      · simp only [hpdisc, scale, d, mul_assoc, inv_mul_cancel₀ ih.prevDisc_ne, mul_one, sub_self]
  by_cases hjump : 2 * st.cur.len ≤ m
  · rw [ite_eq_left hjump]
    exact ⟨hnew_le, hnext_gen, hd, fun h => Bool.noConfusion h, fun _ =>
      ⟨Nat.le_add_left 1 m, (Nat.add_sub_cancel m 1).symm ▸ hlen_le,
        (Nat.add_sub_cancel m 1).symm ▸ ih.gen,
        congrArg (lfsrDiscrepancy st.cur s) (Nat.add_sub_cancel m 1), by
          change newLen + st.cur.len = m + 1 - 1 + 1
          omega⟩⟩
  · rw [ite_eq_right hjump]
    have hhj : st.hadJump = true := by
      cases hbj : st.hadJump
      · exact absurd (ih.noJump hbj).cur_len_zero (by omega)
      · rfl
    exact ⟨hnew_le, hnext_gen, ih.prevDisc_ne, fun h => Bool.noConfusion (hhj.symm.trans h),
      fun _ => (ih.hasJump hhj).step_shift (max_eq_left (by omega)) rfl rfl rfl⟩

private theorem berlekampMasseyRun_inv [DecidableEq F] (s : ℕ → F) :
    ∀ m : ℕ, BMInv s m (berlekampMasseyRun s m)
  | 0 =>
      ⟨Nat.le_refl 0, fun _ _ hk => absurd hk (Nat.not_lt_zero _), one_ne_zero,
        fun _ => ⟨rfl, rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
        fun h => absurd h Bool.false_ne_true⟩
  | m + 1 => by
      have ih := berlekampMasseyRun_inv s m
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
  · rw [berlekampMasseyLFSR, (hinv.noJump hbj).cur_len_zero]
    exact Nat.zero_le _
  · obtain ⟨hsh, hplen, hpgen, hpdisc, hsum⟩ := hinv.hasJump hbj
    have hpos := (berlekampMasseyRun s N).shift_pos
    have hlb := massey_length_lower_bound (berlekampMasseyRun s N).prev R' s
      (N - (berlekampMasseyRun s N).shift) hplen hpgen (hpdisc.symm ▸ hinv.prevDisc_ne)
      fun k hk1 hk2 => hR' k hk1 (by omega)
    change (berlekampMasseyRun s N).cur.len ≤ R'.len
    omega

/-! ### Uniqueness dichotomy and Hankel matrix rank -/

private theorem bmLen_ge_sub_of_generates_prefix [DecidableEq F]
    (s : ℕ → F) (N M : ℕ) (R' : LFSRConfig F)
    (hlt : R'.len < (berlekampMasseyLFSR s N).len) (hgen : GeneratesSeqPrefix R' s M) :
    M + 1 - R'.len ≤ (berlekampMasseyLFSR s N).len := by
  obtain ⟨_, hBM_gen, hBM_min⟩ := berlekampMasseyLFSR_generates_and_minimal s N
  have hex : ∃ k, R'.len ≤ k ∧ k < N ∧ lfsrDiscrepancy R' s k ≠ 0 := by
    by_contra h
    push Not at h
    exact not_le_of_gt hlt (hBM_min R' h)
  let k₀ := Nat.find hex
  obtain ⟨hk₀_ge, hk₀_lt, hk₀_disc⟩ := Nat.find_spec hex
  have hk₀_gen : GeneratesSeqPrefix R' s k₀ := fun k hk1 hk2 =>
    by_contra fun hd0 => Nat.find_min hex hk2 ⟨hk1, lt_trans hk2 hk₀_lt, hd0⟩
  have hk₀_ge_M : M ≤ k₀ := by_contra fun hltM => hk₀_disc (hgen k₀ hk₀_ge (by omega))
  have hlb := massey_length_lower_bound R' (berlekampMasseyLFSR s N) s k₀ hk₀_ge hk₀_gen
    hk₀_disc fun k hk1 hk2 => hBM_gen k hk1 (by omega)
  omega

/-- When `N < 2 * L`, shifting the saved reference LFSR yields a second distinct minimal-length
LFSR generating `(s 0, …, s (N - 1))`. -/
private theorem exists_distinct_minimal_lfsr_of_gt [DecidableEq F]
    (s : ℕ → F) (N : ℕ) (hgt : ¬ 2 * (berlekampMasseyLFSR s N).len ≤ N) :
    ∃ R' : LFSRConfig F, R'.len = (berlekampMasseyLFSR s N).len ∧
      GeneratesSeqPrefix R' s N ∧
      ∃ j : ℕ, R'.conn j ≠ (berlekampMasseyLFSR s N).conn j := by
  dsimp only [berlekampMasseyLFSR] at hgt ⊢
  set st := berlekampMasseyRun s N
  have hinv : BMInv s N st := berlekampMasseyRun_inv s N
  have hhj : st.hadJump = true := by
    cases hbj : st.hadJump
    · have := (hinv.noJump hbj).cur_len_zero
      omega
    · rfl
  obtain ⟨hsh, _, hpgen, _, hsum⟩ := hinv.hasJump hhj
  have hpos := st.shift_pos
  have hprev_sh : st.prev.len + st.shift ≤ st.cur.len := by omega
  -- Perturb `st.cur` by adding `X ^ st.shift * st.prev`.
  let R' : LFSRConfig F :=
    { len := st.cur.len
      conn := fun j =>
        if st.cur.len < j then 0
        else st.cur.conn j - (if st.shift ≤ j then (-1 : F) * st.prev.conn (j - st.shift) else 0)
      conn_zero := by
        rw [ite_eq_right (Nat.not_lt_zero st.cur.len),
          ite_eq_right (Nat.not_le_of_gt st.shift_pos), st.cur.conn_zero, sub_zero]
      conn_eq_zero_of_gt := fun _ hj => ite_eq_left hj }
  have hR'_gen : GeneratesSeqPrefix R' s N := fun k hk_ge hk_lt => by
    change st.cur.len ≤ k at hk_ge
    rw [lfsrDiscrepancy_linear_comb st.cur st.prev R' s st.shift (-1) le_rfl hprev_sh
        (fun j hj => ite_eq_right (Nat.not_lt.mpr hj)) k,
      hinv.gen k hk_ge hk_lt, hpgen (k - st.shift) (by omega) (by omega), mul_zero, sub_zero]
  refine ⟨R', rfl, hR'_gen, st.shift, fun heq => one_ne_zero (α := F) ?_⟩
  have hsh_le : st.shift ≤ st.cur.len := by omega
  simp only [R', ite_eq_right (Nat.not_lt.mpr hsh_le), ite_eq_left le_rfl, Nat.sub_self,
    st.prev.conn_zero, mul_one, sub_neg_eq_add, add_eq_left] at heq
  exact heq

/-- When `2 * L ≤ N`, any minimal-length LFSR generating `(s 0, …, s (N - 1))` agrees with
`berlekampMasseyLFSR s N` at every coefficient. -/
private theorem conn_eq_of_two_mul_len_le [DecidableEq F] (s : ℕ → F) (N : ℕ)
    (h2L : 2 * (berlekampMasseyLFSR s N).len ≤ N) (R' : LFSRConfig F)
    (hlen' : R'.len = (berlekampMasseyLFSR s N).len) (hgen' : GeneratesSeqPrefix R' s N)
    (j : ℕ) : R'.conn j = (berlekampMasseyLFSR s N).conn j := by
  set R := berlekampMasseyLFSR s N
  have hBM_gen : GeneratesSeqPrefix R s N := (berlekampMasseyLFSR_generates_and_minimal s N).2.1
  by_contra hne
  -- Take the least index `r ≥ 1` where `R'.conn r ≠ R.conn r`.
  have hex : ∃ r, R'.conn r ≠ R.conn r := ⟨j, hne⟩
  let r := Nat.find hex
  have hr_ne : R'.conn r ≠ R.conn r := Nat.find_spec hex
  have hr_min : ∀ i < r, R'.conn i = R.conn i := fun i hi =>
    not_ne_iff.mp (Nat.find_min hex hi)
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 =>
    hr_ne (by rw [h0, R'.conn_zero, R.conn_zero])
  have hr_le : r ≤ R.len := not_lt.mp fun hgt =>
    hr_ne (by rw [R'.conn_eq_zero_of_gt r (hlen'.symm ▸ hgt), R.conn_eq_zero_of_gt r hgt])
  -- Normalize the shifted difference `(R' - R) / X ^ r` into a shorter LFSR of length `L - r`.
  set a := R'.conn r - R.conn r
  let R'' : LFSRConfig F :=
    { len := R.len - r
      conn := fun i => a⁻¹ * (R'.conn (i + r) - R.conn (i + r))
      conn_zero := by rw [zero_add, inv_mul_cancel₀ (sub_ne_zero.mpr hr_ne)]
      conn_eq_zero_of_gt := fun i hi => by
        rw [R'.conn_eq_zero_of_gt (i + r) (by omega), R.conn_eq_zero_of_gt (i + r) (by omega),
          sub_self, mul_zero] }
  have hR''_gen : GeneratesSeqPrefix R'' s (N - r) := fun k hk_ge hk_lt => by
    change R.len - r ≤ k at hk_ge
    have hdiff :
        (∑ u ∈ Finset.range (R.len + 1), (R'.conn u - R.conn u) * s (k + r - u)) = 0 := by
      rw [Finset.sum_congr rfl fun u _ => sub_mul _ _ _, Finset.sum_sub_distrib,
        ← lfsrDiscrepancy_eq_sum_of_le R' s (k + r) R.len hlen'.le,
        ← lfsrDiscrepancy, hgen' (k + r) (by omega) (by omega),
        hBM_gen (k + r) (by omega) (by omega), sub_self]
    calc lfsrDiscrepancy R'' s k
        = a⁻¹ * ∑ i ∈ Finset.range (R.len - r + 1),
            (R'.conn (i + r) - R.conn (i + r)) * s (k + r - (i + r)) := by
          simp only [lfsrDiscrepancy, R'', Finset.mul_sum, mul_assoc, Nat.add_sub_add_right]
      _ = a⁻¹ * ∑ u ∈ Finset.range (R.len + 1), (R'.conn u - R.conn u) * s (k + r - u) := by
          rw [sum_range_shift_of_zero_lt hr_le _ fun u hu => by
            rw [hr_min u hu, sub_self, zero_mul]]
      _ = 0 := by rw [hdiff, mul_zero]
  have hlb := bmLen_ge_sub_of_generates_prefix s N (N - r) R'' (Nat.sub_lt (by omega) hr_pos)
    hR''_gen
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
  let row : Fin m → (Fin (N + 1 - m) → F) := seqHankelMatrix s m (N + 1 - m)
  let S : Submodule F (Fin (N + 1 - m) → F) :=
    Submodule.span F (Set.range fun k : Fin L => row ⟨k.val, lt_of_lt_of_le k.isLt hm₁⟩)
  have hBM_gen : GeneratesSeqPrefix R s N := (berlekampMasseyLFSR_generates_and_minimal s N).2.1
  change row i ∈ S
  induction hval : i.val using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    by_cases hd : d < L
    · exact Submodule.subset_span ⟨⟨d, hd⟩, congrArg row (Fin.ext hval.symm)⟩
    · have hcomb :
          row i = - ∑ r : Fin L, R.conn (r.val + 1) • row ⟨d - (r.val + 1), by omega⟩ := by
        ext j
        have hzero := hBM_gen (d + j.val) (by omega) (by omega)
        rw [lfsrDiscrepancy, Finset.sum_range_succ', R.conn_zero, one_mul, Nat.sub_zero,
          ← Fin.sum_univ_eq_sum_range] at hzero
        have hsum : (∑ r : Fin L, R.conn (r.val + 1) * s (d + j.val - (r.val + 1))) =
            ∑ r : Fin L, R.conn (r.val + 1) * s (d - (r.val + 1) + j.val) :=
          Finset.sum_congr rfl fun r _ => by rw [Nat.sub_add_comm (by omega : r.val + 1 ≤ d)]
        rw [hsum] at hzero
        simpa only [row, seqHankelMatrix, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, hval] using eq_neg_of_add_eq_zero_right hzero
      rw [hcomb]
      exact Submodule.neg_mem S (Submodule.sum_mem S fun r _ =>
        Submodule.smul_mem S _ (ih (d - (r.val + 1)) (by omega) ⟨d - (r.val + 1), by omega⟩ rfl))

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
  have hfilt_ne : (Finset.univ.filter fun k : Fin L => a k ≠ 0).Nonempty := by
    obtain ⟨k, hk⟩ := not_forall.mp hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let kmax := (Finset.univ.filter fun k : Fin L => a k ≠ 0).max' hfilt_ne
  have hkmax_ne : a kmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hfilt_ne)).2
  have hkmax_top : ∀ k : Fin L, kmax < k → a k = 0 := fun k hk =>
    by_contra fun h =>
      (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)).not_gt hk
  -- Reverse and normalize `a` into a length-`kmax` LFSR generating `s` up to `kmax + c`.
  let R' : LFSRConfig F :=
    { len := kmax.val
      conn := fun r => if hr : r ≤ kmax.val then (a kmax)⁻¹ * a ⟨kmax.val - r, by omega⟩ else 0
      conn_zero := by
        simpa only [dite_eq_left (Nat.zero_le _), Nat.sub_zero, Fin.eta] using
          inv_mul_cancel₀ hkmax_ne
      conn_eq_zero_of_gt := fun _ hr => dite_eq_right (Nat.not_le_of_gt hr) }
  have hR'_gen : GeneratesSeqPrefix R' s (kmax.val + c) := fun k hk_ge hk_lt => by
    change kmax.val ≤ k at hk_ge
    let g (u : ℕ) : F := if h : u < L then a ⟨u, h⟩ * s (u + (k - kmax.val)) else 0
    have hj_eq : (∑ u : Fin L, a u * s (u.val + (k - kmax.val))) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        seqHankelMatrix] using congrFun ha ⟨k - kmax.val, by omega⟩
    calc lfsrDiscrepancy R' s k
        = (a kmax)⁻¹ * ∑ r ∈ Finset.range (kmax.val + 1), g (kmax.val - r) := by
          rw [lfsrDiscrepancy, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_le : r ≤ kmax.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hidx : k - r = kmax.val - r + (k - kmax.val) := by omega
          simp only [R', g, dite_eq_left hr_le,
            dite_eq_left (Nat.lt_of_le_of_lt (Nat.sub_le _ _) kmax.isLt),
            hidx, mul_assoc]
      _ = (a kmax)⁻¹ * ∑ u ∈ Finset.range (kmax.val + 1), g u := by
          rw [← Finset.sum_range_reflect g (kmax.val + 1)]
          simp only [Nat.add_sub_cancel]
      _ = (a kmax)⁻¹ * ∑ u ∈ Finset.range L, g u := by
          congr 1
          refine Finset.sum_subset (Finset.range_mono kmax.isLt) fun u hu hnot => ?_
          have hu_lt : u < L := Finset.mem_range.mp hu
          have hu_gt : kmax < ⟨u, hu_lt⟩ := Nat.not_lt.mp (Finset.mem_range.not.mp hnot)
          simp only [g, dite_eq_left hu_lt, hkmax_top ⟨u, hu_lt⟩ hu_gt, zero_mul]
      _ = 0 := by
          rw [← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl fun u _ => dite_eq_left u.isLt,
            hj_eq, mul_zero]
  have hlb := bmLen_ge_sub_of_generates_prefix s N (kmax.val + c) R' kmax.isLt hR'_gen
  change kmax.val + c + 1 - kmax.val ≤ L at hlb
  omega

/-- **Kronecker–Massey Hankel rank theorem:** whenever `L = (berlekampMasseyLFSR s N).len`
satisfies `L ≤ m` and `L + m ≤ N + 1`, the `m × (N + 1 - m)` Hankel matrix on
`(s 0, …, s (N - 1))` has exact rank `L`. -/
theorem seqHankelMatrix_rank_eq_bmLen
    (s : ℕ → F) (N m : ℕ) (hm₁ : (berlekampMasseyLFSR s N).len ≤ m)
    (hm₂ : (berlekampMasseyLFSR s N).len + m ≤ N + 1) :
    (seqHankelMatrix s m (N + 1 - m)).rank = (berlekampMasseyLFSR s N).len := by
  set L := (berlekampMasseyLFSR s N).len
  set H := seqHankelMatrix s m (N + 1 - m)
  let firstRows : Fin L → (Fin (N + 1 - m) → F) :=
    fun k => H ⟨k.val, lt_of_lt_of_le k.isLt hm₁⟩
  have hrange_eq :
      LinearMap.range H.transpose.mulVecLin = Submodule.span F (Set.range firstRows) := by
    rw [Matrix.range_mulVecLin]
    exact le_antisymm
      (Submodule.span_le.mpr
        (Set.range_subset_iff.mpr (seqHankelMatrix_row_mem_span_first s N m hm₁)))
      (Submodule.span_mono
        (Set.range_subset_iff.mpr fun k => ⟨⟨k.val, lt_of_lt_of_le k.isLt hm₁⟩, rfl⟩))
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin, hrange_eq,
    finrank_span_eq_card (seqHankelMatrix_firstRows_linearIndependent s N m hm₁ hm₂),
    Fintype.card_fin]

end Hankel

end Cslib.Code.BerlekampMasseyBCHForney
