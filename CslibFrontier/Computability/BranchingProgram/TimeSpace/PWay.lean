/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.TimeSpace.Execution
public import CslibFrontier.Computability.BranchingProgram.TimeSpace.ZModLindsey
import CslibFrontier.Computability.BranchingProgram.TimeSpace.EpochCover
import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General non-oblivious `p`-way time–space tradeoffs over `𝔽_p`

Composes `exists_balancedRectangle_of_runsInTime` with `ZMod p` balanced-rectangle bounds to obtain
unconditional general (non-oblivious, multi-read) `p`-way branching-program lower bounds for:

1. **Per-`k` `k`-indexed Reed–Solomon code families** (`reedSolomonCode_timeSpace_lower_bound`,
   `reedSolomonCode_timeSpace_exp_lower_bound`, `reedSolomonCode_timeSpace_space_lower_bound`,
   `reedSolomonCodeFamily_timeSpace_log_lower_bound`).
2. **Fixed-problem (`k`-independent) explicit Cauchy quadratic forms** (`cauchyMatrix`,
   `cauchyMatrix_blockRank_eq`, `cauchyQuadForm_timeSpace_lower_bound`,
   `cauchyQuadForm_timeSpace_exp_lower_bound`, `cauchyQuadForm_timeSpace_space_lower_bound`,
   `cauchyQuadForm_timeSpace_log_lower_bound`), giving `T = Ω(m * log (m / (S + 1)))`.

## Main definitions

* `Cslib.BranchingPrograms.cauchyMatrix`: explicit symmetric Cauchy matrix
  `((i + j + 1) : ZMod p)⁻¹`.

## Main results

* `Cslib.BranchingPrograms.reedSolomonCode_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.reedSolomonCode_timeSpace_exp_lower_bound`,
  `Cslib.BranchingPrograms.reedSolomonCode_timeSpace_space_lower_bound`,
  `Cslib.BranchingPrograms.reedSolomonCodeFamily_timeSpace_log_lower_bound`: per-`k` Reed–Solomon
  code family time–space bounds.
* `Cslib.BranchingPrograms.cauchyMatrix_blockRank_eq`,
  `Cslib.BranchingPrograms.cauchyQuadForm_not_runsInTime_zero`,
  `Cslib.BranchingPrograms.cauchyQuadForm_pow_le_of_balancedRectangle`,
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_exp_lower_bound`,
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_space_lower_bound`,
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_log_lower_bound`: full submatrix rank of
  `cauchyMatrix` and fixed-problem `T = Ω(m * log (m / (S + 1)))` time–space tradeoffs.

## References

* [P. Beame, M. E. Saks, X. Sun, E. Vee, *Time-Space Trade-Off Lower Bounds for Randomized
  Computation of Decision Problems*][BeameSaksSunVee2003]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Matrix
open scoped BigOperators

/-! ### Shared exponential, space, and logarithmic arithmetic reductions -/

private theorem pow_256_eq (k : ℕ) : 256 ^ k = 2 ^ (8 * k) := by
  rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]

private theorem exp_lower_bound_of_pow_mul {m k e rhs : ℕ}
    (hm_s : 16 * 256 ^ k ≤ m)
    (h2_le : 2 ^ (m / (16 * 256 ^ k)) * (32 * 256 ^ k) ^ (2 * (m / (16 * 256 ^ k))) ≤ e)
    (hmain : e * (m / (16 * 256 ^ k)) ^ (2 * (m / (16 * 256 ^ k))) ≤
      m ^ (2 * (m / (16 * 256 ^ k))) * rhs) :
    2 ^ (m / (16 * 256 ^ k)) ≤ rhs := by
  set s' : ℕ := m / (16 * 256 ^ k)
  have hm_le_s' : m ≤ 32 * 256 ^ k * s' := by
    have hlt : m < 16 * 256 ^ k * (s' + 1) := Nat.lt_mul_div_succ m (by positivity)
    have hpos : 1 ≤ s' := Nat.div_pos hm_s (by positivity)
    nlinarith
  have hm_pow : m ^ (2 * s') ≤ (32 * 256 ^ k) ^ (2 * s') * s' ^ (2 * s') := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hm_le_s' (2 * s')
  have hprod : ((32 * 256 ^ k) ^ (2 * s') * s' ^ (2 * s')) * 2 ^ s' ≤
      ((32 * 256 ^ k) ^ (2 * s') * s' ^ (2 * s')) * rhs := calc
    ((32 * 256 ^ k) ^ (2 * s') * s' ^ (2 * s')) * 2 ^ s'
        = (2 ^ s' * (32 * 256 ^ k) ^ (2 * s')) * s' ^ (2 * s') := by ring
    _ ≤ e * s' ^ (2 * s') := Nat.mul_le_mul_right _ h2_le
    _ ≤ m ^ (2 * s') * rhs := hmain
    _ ≤ ((32 * 256 ^ k) ^ (2 * s') * s' ^ (2 * s')) * rhs := Nat.mul_le_mul_right rhs hm_pow
  exact Nat.le_of_mul_le_mul_left hprod
    (Nat.mul_pos (by positivity) (pow_pos (Nat.div_pos hm_s (by positivity)) _))

private theorem space_bound_of_exp_bound {s' k S c sz : ℕ} (hS : sz ≤ 2 ^ S)
    (hexp : 2 ^ s' ≤ 2 ^ c * sz ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) :
    s' ≤ (32 * k ^ 2 + 1) * S + 32 * k ^ 2 + c := by
  have h2pow : 2 ^ s' ≤ 2 ^ ((32 * k ^ 2 + 1) * S + 32 * k ^ 2 + c) := calc
    2 ^ s' ≤ 2 ^ c * sz ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2) := hexp
    _ ≤ 2 ^ c * (2 ^ S) ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _))
    _ = 2 ^ ((32 * k ^ 2 + 1) * S + 32 * k ^ 2 + c) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2pow

private theorem nat_log_div_le_of_space_bound {m k S c : ℕ} (hc : c ≤ 3)
    (hsp : m / (16 * 256 ^ k) ≤ (32 * k ^ 2 + 1) * S + 32 * k ^ 2 + c) :
    Nat.log 2 (m / (S + 1)) ≤ 11 * k + 11 := by
  have hdiv_le : m ≤ 16 * 256 ^ k * ((32 * k ^ 2 + 1) * S + 32 * k ^ 2 + c + 1) := by
    have hlt := Nat.lt_mul_div_succ m (by positivity : 0 < 16 * 256 ^ k)
    have hmul := Nat.mul_le_mul_left (16 * 256 ^ k) hsp
    nlinarith
  have hk2 : k ^ 2 ≤ 2 ^ (2 * k) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans_eq (by rw [← pow_mul, mul_comm])
  have h32 : 32 * k ^ 2 + 4 ≤ 64 * 2 ^ (2 * k) := by
    have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ 2 (by omega)
    nlinarith
  have h256 : 16 * 256 ^ k * (64 * 2 ^ (2 * k)) ≤ 2 ^ (11 * k + 11) := calc
    16 * 256 ^ k * (64 * 2 ^ (2 * k)) = 2 ^ 4 * 2 ^ (8 * k) * (2 ^ 6 * 2 ^ (2 * k)) := by
      rw [pow_256_eq]
      norm_num
    _ = 2 ^ (10 * k + 10) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ 2 ^ (11 * k + 11) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbound : m ≤ (S + 1) * 2 ^ (11 * k + 11) := calc
    m ≤ 16 * 256 ^ k * ((32 * k ^ 2 + 4) * (S + 1)) :=
        hdiv_le.trans (Nat.mul_le_mul_left _ (by nlinarith))
    _ ≤ (S + 1) * (16 * 256 ^ k * (64 * 2 ^ (2 * k))) :=
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h32)).trans_eq (by ring)
    _ ≤ (S + 1) * 2 ^ (11 * k + 11) := Nat.mul_le_mul_left _ h256
  exact (Nat.log_mono_right (Nat.div_le_of_le_mul hbound)).trans
    (by rw [Nat.log_pow (by omega : 1 < 2)])

/-! ### Non-oblivious `p`-way bounds for `k`-indexed Reed–Solomon code families -/

/-- **General (non-oblivious, multi-read) `p`-way branching program time–space lower bound for a
`k`-indexed family of Reed–Solomon codes** (in the style of
[Beame, Saks, Sun and Vee][BeameSaksSunVee2003]): for a given time factor `k ≥ 1`, every
unrestricted deterministic `p`-way branching program `P : BranchingProgram (Fin m) (ZMod p)`
recognizing the `k`-dependent code `reedSolomonCode p m (m - s')` in time `T ≤ k * m`
(`32 * k ≤ m`, `s' = m / (16 * 256 ^ k)`, `p` prime with `m ≤ p`) satisfies
`p ^ s' * s' ^ (2 * s') ≤ m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))`.

Because the code dimension `m - s'` depends on `k`, this proves a per-`k` lower bound
(`∀ k, ∃ code C_k`) rather than a tradeoff curve for a single fixed code; for a `k`-independent
fixed-problem tradeoff in this module, see `cauchyQuadForm_timeSpace_lower_bound` and
`cauchyQuadForm_timeSpace_log_lower_bound`. -/
theorem reedSolomonCode_timeSpace_lower_bound {p m T k : ℕ} [Fact p.Prime]
    (hmp : m ≤ p) (hk : 1 ≤ k) (hm : 32 * k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = true ↔ x ∈ reedSolomonCode p m (m - m / (16 * 256 ^ k))) :
    let s' := m / (16 * 256 ^ k)
    p ^ s' * s' ^ (2 * s') ≤
      m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := by
  classical
  dsimp only
  set s' : ℕ := m / (16 * 256 ^ k)
  have h2s' : 2 * s' ≤ m := by
    have h1 : 1 ≤ 256 ^ k := Nat.one_le_pow k 256 (by omega)
    have h2 : s' ≤ m / 16 := Nat.div_le_div_left (by omega) (by omega)
    omega
  let W : Finset (Fin m → ZMod p) := (reedSolomonCode p m (m - s')).toFinset
  have hW_card : W.card = p ^ (m - s') := by
    rw [← Set.ncard_eq_toFinset_card']
    exact card_reedSolomonCode (Nat.sub_le m s') hmp
  obtain ⟨R, hRsub, hRcard⟩ := P.exists_balancedRectangle_of_runsInTime hrun hT hk hm W
    fun x hx => (hP x).mpr ((Set.mem_toFinset).mp hx)
  have hR_le : R.toSet.ncard ≤ p ^ (m - 2 * s') :=
    R.card_le_of_subset_reedSolomonCode h2s' hmp fun x hx => (hP x).mp (hRsub hx)
  have hpow_split : p ^ (m - s') = p ^ (m - 2 * s') * p ^ s' := by
    rw [← pow_add]
    congr 1
    omega
  have hineq : p ^ (m - 2 * s') * (p ^ s' * s' ^ (2 * s')) ≤
      p ^ (m - 2 * s') * (m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))) := calc
    p ^ (m - 2 * s') * (p ^ s' * s' ^ (2 * s'))
        = s' ^ (2 * s') * W.card := by
            rw [hW_card, hpow_split]
            ring
    _ ≤ p ^ (m - 2 * s') * m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) :=
        hRcard.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR_le))
    _ = p ^ (m - 2 * s') * (m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))) := by
        ring
  exact Nat.le_of_mul_le_mul_left hineq (pow_pos (Fact.out : p.Prime).pos _)

/-- **Per-`k` exponential size lower bound for the `k`-indexed Reed–Solomon code family**: whenever
`p` is prime with `max m (2 * (32 * 256 ^ k) ^ 2) ≤ p` and `max (32 * k) (16 * 256 ^ k) ≤ m`, every
unrestricted `p`-way branching program recognizing `reedSolomonCode p m (m - m / (16 * 256 ^ k))`
in time `T ≤ k * m` satisfies
`2 ^ (m / (16 * 256 ^ k)) ≤ P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)`. Both the code dimension
and the prime lower bound depend on `k` (for a fixed-problem bound, see
`cauchyQuadForm_timeSpace_exp_lower_bound`). -/
theorem reedSolomonCode_timeSpace_exp_lower_bound {p m T k : ℕ} [Fact p.Prime]
    (hmp : m ≤ p) (hp_k : 2 * (32 * 256 ^ k) ^ 2 ≤ p) (hk : 1 ≤ k)
    (hm_k : 32 * k ≤ m) (hm_s : 16 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = true ↔ x ∈ reedSolomonCode p m (m - m / (16 * 256 ^ k))) :
    2 ^ (m / (16 * 256 ^ k)) ≤ P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2) :=
  exp_lower_bound_of_pow_mul hm_s
    (by
      rw [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hp_k _)
    (reedSolomonCode_timeSpace_lower_bound hmp hk hm_k P hrun hT hP)

/-- **Per-`k` space lower bound `S = Ω(m / (k ^ 2 * 256 ^ k))`** for general non-oblivious `p`-way
branching programs recognizing the `k`-indexed code `reedSolomonCode p m (m - m / (16 * 256 ^ k))`
in time `T ≤ k * m` and size `P.size ≤ 2 ^ S`. Because the code dimension depends on `k`, this is
a per-`k` family bound rather than a tradeoff curve for a fixed code (see
`cauchyQuadForm_timeSpace_space_lower_bound` for a fixed-problem statement). -/
theorem reedSolomonCode_timeSpace_space_lower_bound {p m T k S : ℕ} [Fact p.Prime]
    (hmp : m ≤ p) (hp_k : 2 * (32 * 256 ^ k) ^ 2 ≤ p) (hk : 1 ≤ k)
    (hm_k : 32 * k ≤ m) (hm_s : 16 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = true ↔ x ∈ reedSolomonCode p m (m - m / (16 * 256 ^ k))) :
    m / (16 * 256 ^ k) ≤ (32 * k ^ 2 + 1) * S + 32 * k ^ 2 := by
  simpa using space_bound_of_exp_bound (c := 0) hS
    (by simpa using reedSolomonCode_timeSpace_exp_lower_bound hmp hp_k hk hm_k hm_s P hrun hT hP)

/-- **Per-`k` logarithmic form of the `k`-indexed Reed–Solomon code family bound**: for a given
`k ≥ 1`, if `P : BranchingProgram (Fin m) (ZMod p)` recognizes the `k`-dependent code
`reedSolomonCode p m (m - m / (16 * 256 ^ k))` in time `T ≤ k * m` and size `P.size ≤ 2 ^ S`, then
`Nat.log 2 (m / (S + 1)) ≤ 11 * k + 11`.

Because the code dimension depends on `k`, a fixed Reed–Solomon code satisfies the hypotheses (in
particular `hm_s` and `hP`) for at most one `k`, so this does **not** give a fixed-problem
`T = Ω(m * log (m / (S + 1)))` tradeoff curve. For a genuine `k`-independent fixed-problem
logarithmic tradeoff in this module, see `cauchyQuadForm_timeSpace_log_lower_bound`. -/
theorem reedSolomonCodeFamily_timeSpace_log_lower_bound {p m T k S : ℕ} [Fact p.Prime]
    (hmp : m ≤ p) (hp_k : 2 * (32 * 256 ^ k) ^ 2 ≤ p) (hk : 1 ≤ k)
    (hm_k : 32 * k ≤ m) (hm_s : 16 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = true ↔ x ∈ reedSolomonCode p m (m - m / (16 * 256 ^ k))) :
    Nat.log 2 (m / (S + 1)) ≤ 11 * k + 11 :=
  nat_log_div_le_of_space_bound (by omega : (0 : ℕ) ≤ 3)
    (reedSolomonCode_timeSpace_space_lower_bound hmp hp_k hk hm_k hm_s P hrun hT hS hP)

/-! ### Explicit Cauchy matrices and fixed-problem `𝔽_p` quadratic-form tradeoffs -/

/-- Explicit symmetric Cauchy matrix `C_{i, j} = (i + j + 1)⁻¹` over `ZMod p`. -/
@[expose]
def cauchyMatrix (p m : ℕ) : Matrix (Fin m) (Fin m) (ZMod p) :=
  Matrix.of fun i j => ((i.val + j.val + 1 : ℕ) : ZMod p)⁻¹

/-- **Full submatrix rank of the symmetric Cauchy polar matrix**: for any odd prime `p` with
`2 * m ≤ p`, every pair of subsets `A, B : Finset (Fin m)` of equal size `s` satisfies
`((cauchyMatrix p m + (cauchyMatrix p m)ᵀ).blockRank A B) = s` (proved via
`Matrix.isTotallyRegular_cauchy` from `CslibFrontier.Foundations.Data.Matrix.TotallyRegular`). -/
theorem cauchyMatrix_blockRank_eq {p m s : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (hmp : 2 * m ≤ p)
    (A B : Finset (Fin m)) (hA : A.card = s) (hB : B.card = s) :
    (cauchyMatrix p m + (cauchyMatrix p m)ᵀ).blockRank
      (↑A : Set (Fin m)) (↑B : Set (Fin m)) = s := by
  have hsym : cauchyMatrix p m + (cauchyMatrix p m)ᵀ = (2 : ZMod p) • cauchyMatrix p m := by
    ext i j
    simp only [Matrix.add_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, cauchyMatrix,
      Matrix.of_apply]
    rw [show j.val + i.val + 1 = i.val + j.val + 1 by omega, two_mul]
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 => by
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  rw [(cauchyMatrix p m + (cauchyMatrix p m)ᵀ).blockRank_eq_rank, hsym]
  change ((2 : ZMod p) • (cauchyMatrix p m).submatrix (Subtype.val : A → Fin m)
    (Subtype.val : B → Fin m)).rank = s
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h2ne)]
  let xNode : A → ZMod p := fun i => (i.val.val : ZMod p)
  let yNode : B → ZMod p := fun j => -((j.val.val + 1 : ℕ) : ZMod p)
  have hsub_eq :
      (cauchyMatrix p m).submatrix (Subtype.val : A → Fin m) (Subtype.val : B → Fin m) =
      Matrix.cauchy xNode yNode := by
    ext i j
    simp only [submatrix_apply, cauchyMatrix, Matrix.of_apply, Matrix.cauchy_apply, xNode, yNode,
      sub_neg_eq_add]
    rw [show i.val.val + j.val.val + 1 = i.val.val + (j.val.val + 1) by omega, Nat.cast_add]
  have hcast {a b : ℕ} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = b) : a = b := by
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  have hreg : (Matrix.cauchy xNode yNode).IsTotallyRegular :=
    Matrix.isTotallyRegular_cauchy
      (fun i j h => Subtype.ext (Fin.ext (hcast (i.val.isLt.trans_le (by omega))
        (j.val.isLt.trans_le (by omega)) h)))
      (fun i j h => Subtype.ext (Fin.ext (by
        have hi := i.val.isLt
        have hj := j.val.isLt
        have := hcast (by omega : i.val.val + 1 < p) (by omega : j.val.val + 1 < p) (neg_inj.mp h)
        omega)))
      (fun i j heq => by
        have hsum : ((i.val.val + j.val.val + 1 : ℕ) : ZMod p) = (0 : ℕ) := by
          rw [show i.val.val + j.val.val + 1 = i.val.val + (j.val.val + 1) by omega, Nat.cast_add,
            Nat.cast_zero]
          dsimp only [xNode, yNode] at heq
          linear_combination heq
        have hi := i.val.isLt
        have hj := j.val.isLt
        have := hcast (by omega : i.val.val + j.val.val + 1 < p) (Fact.out : p.Prime).pos hsum
        omega)
  have hker : LinearMap.ker (Matrix.cauchy xNode yNode).mulVecLin = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun v hv =>
      hreg.eq_zero_of_mulVec_eq_zero (rows := univ) (cols := univ)
        (by simp [hA, hB]) (fun _ hj => absurd (mem_univ _) hj) fun i _ => congrFun hv i
  have hrn := Matrix.rank_add_finrank_ker_mulVecLin (Matrix.cauchy xNode yNode)
  rw [hsub_eq]
  rw [hker, finrank_bot, add_zero, Fintype.card_coe, hB] at hrn
  exact hrn

/-- No deterministic branching program computing `quadFormZMod (cauchyMatrix p m)` with `1 ≤ m`
can halt in `0` queries: a `0`-query program is constant, whereas `0` evaluates to `true` and
the first standard basis vector evaluates to `false` (since `(cauchyMatrix p m) 0 0 = 1 ≠ 0`). -/
theorem cauchyQuadForm_not_runsInTime_zero {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p))
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    ¬ P.RunsInTime 0 := by
  intro hrun
  have hsink : ∀ x, P.stepOf P.start = .sink (P.eval x) := fun x => by
    simpa [BranchingProgram.iterStep_zero, BranchingProgram.eval] using
      P.stepOf_iterStep_eq_sink_of_evalTime_le x 0 P.start (hrun x)
  let e0 : Fin m → ZMod p := Pi.single ⟨0, hm⟩ (1 : ZMod p)
  have heq : P.eval (0 : Fin m → ZMod p) = P.eval e0 :=
    BranchingProgram.Step.sink.inj ((hsink 0).symm.trans (hsink e0))
  rw [hP, hP] at heq
  have hdot : e0 ⬝ᵥ cauchyMatrix p m *ᵥ e0 = (1 : ZMod p) := by
    simp [e0, cauchyMatrix, Matrix.mulVec_single]
  simp [quadFormZMod, hdot] at heq

/-- General balanced-rectangle reduction for the explicit Cauchy quadratic form over `𝔽_p`:
whenever `p` is prime with `2 * m ≤ p`, `8 ≤ m`, and `1 ≤ s'`, any balanced rectangle
`R : BalancedRectangle m (ZMod p) s'` inside `{x | quadFormZMod (cauchyMatrix p m) x = true}`
satisfying `a * W.card ≤ R.toSet.ncard * b` (where `W` is the accepting set of
`quadFormZMod (cauchyMatrix p m)`) yields `p ^ (s' - 1) * a ≤ 8 * b`. -/
theorem cauchyQuadForm_pow_le_of_balancedRectangle {p m s' a b : ℕ} [Fact p.Prime]
    (hmp : 2 * m ≤ p) (hm8 : 8 ≤ m) (hs' : 1 ≤ s')
    (R : BalancedRectangle m (ZMod p) s')
    (hRsub : R.toSet ⊆ {x | quadFormZMod (cauchyMatrix p m) x = true})
    (hRcard : a * (univ.filter fun x : Fin m → ZMod p =>
        quadFormZMod (cauchyMatrix p m) x = true).card ≤ R.toSet.ncard * b) :
    p ^ (s' - 1) * a ≤ 8 * b := by
  classical
  have hp_odd : p ≠ 2 := by omega
  obtain ⟨A4, hA4sub, hA4⟩ := exists_subset_card_eq
    (by simp [hm8.trans' (by decide : 4 ≤ 8)] : 4 ≤ (univ : Finset (Fin m)).card)
  have hdiff4 : 4 ≤ ((univ : Finset (Fin m)) \ A4).card := by
    rw [card_sdiff_of_subset hA4sub, card_univ, Fintype.card_fin, hA4]
    omega
  obtain ⟨B4, hB4sub, hB4⟩ := exists_subset_card_eq hdiff4
  have hW_ge : p ^ (m - 1) ≤ 2 * (univ.filter fun x : Fin m → ZMod p =>
      quadFormZMod (cauchyMatrix p m) x = true).card :=
    card_quadFormZMod_true_ge (by omega) (cauchyMatrix p m) A4 B4
      (disjoint_sdiff_self_right.mono_right hB4sub)
      (by rw [cauchyMatrix_blockRank_eq hp_odd hmp A4 B4 hA4 hB4])
  obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq R.card_left
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq R.card_right
  have hR_rank : s' ≤ (cauchyMatrix p m + (cauchyMatrix p m)ᵀ).blockRank
      (↑R.left : Set (Fin m)) (↑R.right : Set (Fin m)) := by
    have hmono := Matrix.blockRank_mono (cauchyMatrix p m + (cauchyMatrix p m)ᵀ)
      (Finset.coe_subset.mpr hA'sub) (Finset.coe_subset.mpr hB'sub)
    rwa [cauchyMatrix_blockRank_eq hp_odd hmp A' B' hA'card hB'card] at hmono
  have hR_le : R.toSet.ncard * p ^ s' ≤ 4 * p ^ m :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).one_le hR_rank)).trans
      (R.card_mul_pow_blockRank_le_of_subset_quadFormZMod (cauchyMatrix p m) hRsub)
  have hpm : p ^ (m - 1) * p ^ s' = p ^ m * p ^ (s' - 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hineq : p ^ m * (p ^ (s' - 1) * a) ≤ p ^ m * (8 * b) := calc
    p ^ m * (p ^ (s' - 1) * a) = p ^ (m - 1) * p ^ s' * a := by rw [← mul_assoc, ← hpm]
    _ ≤ 2 * (a * (univ.filter fun x : Fin m → ZMod p =>
          quadFormZMod (cauchyMatrix p m) x = true).card) * p ^ s' :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hW_ge)).trans_eq (by ring)
    _ ≤ 2 * (R.toSet.ncard * p ^ s') * b :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hRcard)).trans_eq (by ring)
    _ ≤ p ^ m * (8 * b) :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hR_le)).trans_eq (by ring)
  exact Nat.le_of_mul_le_mul_left hineq (pow_pos (Fact.out : p.Prime).pos m)

/-- **Unconditional general (non-oblivious, multi-read) `p`-way time–space lower bound for explicit
Cauchy quadratic forms over `𝔽_p`**: for any prime `p` with `2 * m ≤ p`, `16 * 256 ^ k ≤ m`, and
`s' = m / (16 * 256 ^ k) ≥ 1`, every unrestricted deterministic `p`-way branching program computing
`quadFormZMod (cauchyMatrix p m)` in time `T ≤ k * m` satisfies
`p ^ (s' - 1) * s' ^ (2 * s') ≤`
`8 * m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))`. -/
theorem cauchyQuadForm_timeSpace_lower_bound {p m T k : ℕ} [Fact p.Prime]
    (hmp : 2 * m ≤ p) (hm_s : 16 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    let s' := m / (16 * 256 ^ k)
    p ^ (s' - 1) * s' ^ (2 * s') ≤
      8 * m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := by
  classical
  dsimp only
  have hm16 : 16 ≤ m := by
    have : 1 ≤ 256 ^ k := Nat.one_le_pow k 256 (by decide)
    omega
  by_cases hk0 : k = 0
  · subst hk0
    exact absurd (fun x => (hrun x).trans (by omega : T ≤ 0))
      (cauchyQuadForm_not_runsInTime_zero (by omega) P hP)
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hm_k : 32 * k ≤ m := by
    have hpow : 2 ^ (k + 1) ≤ 256 ^ k :=
      (Nat.pow_le_pow_right (by omega) (by omega : k + 1 ≤ 8 * k)).trans_eq (pow_256_eq k).symm
    have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    rw [pow_succ'] at hpow
    omega
  obtain ⟨R, hRsub, hRcard⟩ := P.exists_balancedRectangle_of_runsInTime hrun hT hk hm_k
    (univ.filter fun x => quadFormZMod (cauchyMatrix p m) x = true)
    (fun x hx => (hP x).trans (mem_filter.mp hx).2)
  have hbd := cauchyQuadForm_pow_le_of_balancedRectangle hmp (by omega)
    (Nat.div_pos hm_s (by positivity)) R
    (fun x hx => (hP x).symm.trans (hRsub hx))
    (by simpa only [mul_assoc] using hRcard)
  simpa only [mul_assoc] using hbd

-- Non-vacuity and nontrivial-regime check for `cauchyQuadForm_timeSpace_lower_bound`: the
-- underflow witness `(k = 1, m = 32)` fails `hm_s`, while `(k = 1, m = 8192)` with a prime
-- `p ≥ 10 ^ 27` satisfies every hypothesis with `s' = 2` and forces `2 ≤ P.size`.
private example :
    ¬ (16 * 256 ^ 1 ≤ 32) ∧
    ∃ (p : ℕ) (_ : Fact p.Prime),
      2 * 8192 ≤ p ∧
      ∀ (P : BranchingProgram (Fin 8192) (ZMod p)) (T : ℕ),
        P.RunsInTime T → T ≤ 1 * 8192 →
        (∀ x, P.eval x = quadFormZMod (cauchyMatrix p 8192) x) →
        2 ≤ P.size := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (10 ^ 27)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨by decide, p, ⟨hp⟩, by omega, fun P T hrun hT hP => ?_⟩
  have hbd := cauchyQuadForm_timeSpace_lower_bound (p := p) (m := 8192) (T := T) (k := 1)
    (by omega) (by decide) P hrun hT hP
  dsimp only at hbd
  rw [show 8192 / (16 * 256 ^ 1) = 2 by decide] at hbd
  by_contra hsize
  have hrhs := Nat.mul_le_mul_left (8 * 8192 ^ (2 * 2))
    (Nat.mul_le_mul_right (2 ^ (32 * 1 ^ 2))
      ((Nat.pow_le_pow_left (by omega : P.size ≤ 1) (32 * 1 ^ 2 + 1)).trans_eq (one_pow _)))
  have hcmp : 8 * 8192 ^ (2 * 2) * (1 * 2 ^ (32 * 1 ^ 2)) < 10 ^ 27 * 16 := by norm_num
  have : 10 ^ 27 * 16 ≤ p ^ (2 - 1) * 2 ^ (2 * 2) := by
    simpa only [show 2 - 1 = 1 by decide, pow_one, show 2 ^ (2 * 2) = 16 by decide] using
      Nat.mul_le_mul_right 16 hp_ge
  omega

/-- **Exponential size lower bound for general non-oblivious `p`-way branching programs computing
explicit Cauchy quadratic forms over `𝔽_p`**: whenever `p` is prime with `2 * m ≤ p`,
`4 * (32 * 256 ^ k) ^ 4 ≤ p`, and `32 * 256 ^ k ≤ m`, every unrestricted `p`-way branching program
running in time `T ≤ k * m` satisfies
`2 ^ (m / (16 * 256 ^ k)) ≤ 8 * P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)`. -/
theorem cauchyQuadForm_timeSpace_exp_lower_bound {p m T k : ℕ} [Fact p.Prime]
    (hmp : 2 * m ≤ p) (hp_k : 4 * (32 * 256 ^ k) ^ 4 ≤ p) (hm_s : 32 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    2 ^ (m / (16 * 256 ^ k)) ≤ 8 * P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2) := by
  set s' : ℕ := m / (16 * 256 ^ k)
  have hs'_ge2 : 2 ≤ s' := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hm_s' : 16 * 256 ^ k ≤ m := by omega
  have h2_le_p : 2 ^ s' * (32 * 256 ^ k) ^ (2 * s') ≤ p ^ (s' - 1) := calc
    2 ^ s' * (32 * 256 ^ k) ^ (2 * s')
        ≤ 2 ^ (2 * (s' - 1)) * (32 * 256 ^ k) ^ (4 * (s' - 1)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_right (by positivity) (by omega))
    _ = (4 * (32 * 256 ^ k) ^ 4) ^ (s' - 1) := by
          rw [pow_mul, pow_mul, ← mul_pow]
          norm_num
    _ ≤ p ^ (s' - 1) := Nat.pow_le_pow_left hp_k (s' - 1)
  have hmain := cauchyQuadForm_timeSpace_lower_bound hmp hm_s' P hrun hT hP
  dsimp only at hmain
  exact exp_lower_bound_of_pow_mul hm_s' h2_le_p (hmain.trans_eq (by ring))

/-- **Space lower bound `S = Ω(m / (k ^ 2 * 256 ^ k))`** for general non-oblivious `p`-way
branching programs computing the fixed (`k`-independent) explicit Cauchy quadratic form
`quadFormZMod (cauchyMatrix p m)` over `𝔽_p`. -/
theorem cauchyQuadForm_timeSpace_space_lower_bound {p m T k S : ℕ} [Fact p.Prime]
    (hmp : 2 * m ≤ p) (hp_k : 4 * (32 * 256 ^ k) ^ 4 ≤ p) (hm_s : 32 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    m / (16 * 256 ^ k) ≤ (32 * k ^ 2 + 1) * S + 32 * k ^ 2 + 3 :=
  space_bound_of_exp_bound (c := 3) hS
    (cauchyQuadForm_timeSpace_exp_lower_bound hmp hp_k hm_s P hrun hT hP)

/-- **Fixed-problem logarithmic time–space tradeoff `T = Ω(m * log (m / (S + 1)))`** for general
non-oblivious `p`-way branching programs computing the `k`-independent explicit Cauchy quadratic
form `quadFormZMod (cauchyMatrix p m)` over `𝔽_p`: for any fixed `(p, m)` with `p` prime satisfying
`4 * m ^ 4 ≤ p`, every unrestricted `p`-way branching program `P` computing
`quadFormZMod (cauchyMatrix p m)` in time `T` and size `P.size ≤ 2 ^ S` satisfies
`m * Nat.log 2 (m / (S + 1)) ≤ 11 * T + 22 * m`.

Unlike the `k`-indexed Reed–Solomon family bounds above, both the target problem and the alphabet
bound `4 * m ^ 4 ≤ p` are completely independent of `T` and `S`. -/
theorem cauchyQuadForm_timeSpace_log_lower_bound {p m T S : ℕ} [Fact p.Prime]
    (hmp : 4 * m ^ 4 ≤ p)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    m * Nat.log 2 (m / (S + 1)) ≤ 11 * T + 22 * m := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  set k : ℕ := T / m + 1
  have hT : T ≤ k * m := by
    have hlt : T < m * k := Nat.lt_mul_div_succ T hm_pos
    nlinarith
  have hlog : Nat.log 2 (m / (S + 1)) ≤ 11 * k + 11 := by
    by_cases hm_s : 32 * 256 ^ k ≤ m
    · have hmp2 : 2 * m ≤ p := by
        have hm4 : m ≤ m ^ 4 := le_self_pow₀ hm_pos (by omega : 4 ≠ 0)
        omega
      have hp_k : 4 * (32 * 256 ^ k) ^ 4 ≤ p :=
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm_s 4)).trans hmp
      exact nat_log_div_le_of_space_bound le_rfl
        (cauchyQuadForm_timeSpace_space_lower_bound hmp2 hp_k hm_s P hrun hT hS hP)
    · have h256 : 32 * 256 ^ k ≤ 2 ^ (11 * k + 11) := by
        rw [pow_256_eq, show (32 : ℕ) = 2 ^ 5 by decide, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.log_mono_right
        ((Nat.div_le_self m (S + 1)).trans ((Nat.le_of_not_ge hm_s).trans h256))).trans
        (by rw [Nat.log_pow (by omega : 1 < 2)])
  have hmul_div : m * (T / m) ≤ T := Nat.mul_div_le T m
  calc m * Nat.log 2 (m / (S + 1))
      ≤ m * (11 * k + 11) := Nat.mul_le_mul_left m hlog
    _ = 11 * (m * (T / m)) + 22 * m := by
        dsimp only [k]
        ring
    _ ≤ 11 * T + 22 * m := by omega

end Cslib.BranchingPrograms
