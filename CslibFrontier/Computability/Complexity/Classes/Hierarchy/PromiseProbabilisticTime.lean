/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicTime
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.PromiseLazyDiagonal
import CslibFrontier.Computability.Complexity.Classes.BPP.Exp
import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.CountingClasses
import CslibFrontier.Computability.Complexity.Classes.Promise.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat -- shake: keep
import CslibFrontier.Tactic.EncLen

/-!
# A coarse `PromiseBPTIME` hierarchy by delayed diagonalization

For every degree `d`, bounded-error probabilistic promise time `O((n + 1) ^ d)` is strictly
contained in `O((n + 1) ^ e)` on bit strings whenever `6 * d + 14 ≤ e`
(`Cslib.Complexity.PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le`). The separating
promise problem is explicit: `Cslib.Complexity.promiseLazyDiagonal d`. This formalizes the
coarse polynomial step of Žák's delayed diagonalization [Žák][Zak1983] adapted to promise
bounded-error probabilistic time [He, Theorem 1][He2025].

The advice-free hierarchy for **languages**, `BPTIME(n ^ a) ⊊ BPTIME(n ^ b)`, is open and is not
claimed here. As an honest exponential-gap language corollary, we also record
`Cslib.Complexity.BPTIME_ssubset_BPTIME_two_pow`: `BPTIME[T] ⊊ BPTIME[2 ^ T]` for time-constructible
`T` with `max n 2 ≤ T n`, combining `DTIME_subset_BPTIME` and `BPTIME_ssubset_DTIME_two_pow`.

## The promise lazy diagonal

`Cslib.Complexity.promiseLazyDiagonal d` reuses the exact coin length
`LazyDiagonal.certLen d m = (m + 1) ^ (d + 2)`, simulation clock and interval horizon
`LazyDiagonal.clock d m = (m + 1) ^ (d + 3)`, universal simulation `LazyDiagonal.accepts d`,
branch-sensitive verifier assembly, and sample-and-verify arithmetic budget from
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicTime`. At the end of an
interval, existential search over certificates is replaced by the deterministic strict-minority
accepting-count test `2 * acceptCount < 2 ^ L` (`Diagonal.exists_computableInO_promiseLazyBrute`).

## Main definitions

* `Cslib.Complexity.PromiseLazyDiagonal.verifier`: the verifier of the promise lazy diagonal for
  degree `d`.
* `Cslib.Complexity.promiseLazyDiagonal`: the explicit separating promise problem for degree `d`.

## Main results

* `Cslib.Complexity.promiseLazyDiagonal_restrict_notMem_PromiseBPTIME`: no machine in
  `PromiseBPTIME ((n + 1) ^ d)` solves `promiseLazyDiagonal d` even on inputs of length `≥ N₀`.
* `Cslib.Complexity.promiseLazyDiagonal_notMem_PromiseBPTIME`: `promiseLazyDiagonal d` is not in
  `PromiseBPTIME ((n + 1) ^ d)`.
* `Cslib.Complexity.promiseLazyDiagonal_mem_PromiseBPTIME`: `promiseLazyDiagonal d` is in
  `PromiseBPTIME ((n + 1) ^ (6 * d + 14))`.
* `Cslib.Complexity.PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le`: the coarse
  `PromiseBPTIME` hierarchy.
* `Cslib.Complexity.BPTIME_ssubset_BPTIME_two_pow`: the exponential-gap language hierarchy
  `BPTIME[T] ⊊ BPTIME[2 ^ T]`.

## References

* [S. He, *A note on a hierarchy theorem for promise-BPTIME*][He2025]
* [S. Žák, *A Turing machine time hierarchy*][Zak1983]
-/

@[expose] public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM LazyDiagonal

namespace PromiseLazyDiagonal

/-- **The verifier of the promise lazy diagonal** (`Cslib.Complexity.Diagonal.promiseLazyVerifier`)
with simulation budget `clock d y.length`, coin length `certLen d`, and horizon `clock d`. -/
def verifier (d : ℕ) : List Bool × List Bool → Bool :=
  Diagonal.promiseLazyVerifier (fun y _ => clock d y.length) (certLen d) (clock d)

end PromiseLazyDiagonal

/-- **The promise lazy diagonal problem** for degree `d`: `x` is a yes-instance when at least two
thirds of coin strings of length `(x.length + 2) ^ (d + 2)` are accepted by
`Cslib.Complexity.PromiseLazyDiagonal.verifier d`, and a no-instance when at least two thirds are
rejected. -/
def promiseLazyDiagonal (d : ℕ) : PromiseProblem (List Bool) :=
  Diagonal.promiseLazyProblem (fun y _ => clock d y.length) (certLen d) (clock d)

/-! ### Lower bound: `promiseLazyDiagonal d ∉ PromiseBPTIME ((n + 1) ^ d)` -/

/-- **No machine in `PromiseBPTIME ((n + 1) ^ d)` solves `promiseLazyDiagonal d` on inputs of
length at least `N₀`.** -/
theorem promiseLazyDiagonal_restrict_notMem_PromiseBPTIME (d N₀ : ℕ) :
    (promiseLazyDiagonal d).restrict {y | N₀ ≤ y.length} ∉
      PromiseBPTIME encBits fun n => (n + 1) ^ d :=
  Diagonal.promiseLazyProblem_restrict_notMem_PromiseBPTIME
    (fun c => (LazyDiagonal.exists_le_certLen_clock d c 0).imp fun _ h m hm => (h m hm).1)
    (fun c₂ => (LazyDiagonal.exists_le_certLen_clock d 0 c₂).imp fun _ h y v hy hv => by
      have := (h y.length hy).2
      enc_len [hv])
    (fun P => (Nat.le_self_pow (by omega) (P + 1)).trans_lt Nat.lt_two_pow_self)
    N₀

/-- **The promise lazy diagonal is not solvable in `PromiseBPTIME ((n + 1) ^ d)`.** -/
theorem promiseLazyDiagonal_notMem_PromiseBPTIME (d : ℕ) :
    promiseLazyDiagonal d ∉ PromiseBPTIME encBits fun n => (n + 1) ^ d :=
  fun hQ => promiseLazyDiagonal_restrict_notMem_PromiseBPTIME d 0
    (mem_PromiseBPTIME_of_subset hQ Set.inter_subset_left Set.inter_subset_left)

/-! ### Upper bound: `promiseLazyDiagonal d ∈ PromiseBPTIME ((n + 1) ^ (6 * d + 14))` -/

/-- The deterministic minority accepting-count test at the end of an interval runs within time and
space exponential in the description, the input, and the coin length. -/
private theorem exists_computableInO_promiseBrute (d : ℕ) : ∃ K, ComputableInOWithOutput
    (fun q : List Bool × List Bool =>
      decide (2 * acceptCount (fun r : (List Bool × List Bool) × List Bool =>
        Diagonal.lazyAccepts (fun y _ => clock d y.length) r.1.1 r.1.2 r.2) q
        (certLen d q.2.length) < 2 ^ certLen d q.2.length))
    (encProd encBits encBits) encBool
    (fun q => 2 ^ (K * ((encProd encBits encBits q).length + certLen d q.2.length)))
    (fun q => 2 ^ (K * ((encProd encBits encBits q).length + certLen d q.2.length))) :=
  Diagonal.exists_computableInO_promiseLazyBrute
    (β := fun y _ => clock d y.length) (param := id)
    (LazyDiagonal.computableInPolyTime_accepts d) ComputableInPolyTime.id' (by fun_prop [certLen])

/-- **The promise lazy diagonal is solvable in `PromiseBPTIME ((n + 1) ^ (6 * d + 14))`.** Sample a
coin string of length `(n + 2) ^ (d + 2)` and run `PromiseLazyDiagonal.verifier d`
(`Cslib.Complexity.mem_PromiseBPTIME_of_verifier`). -/
theorem promiseLazyDiagonal_mem_PromiseBPTIME (d : ℕ) :
    promiseLazyDiagonal d ∈ PromiseBPTIME encBits fun n => (n + 1) ^ (6 * d + 14) := by
  obtain ⟨K, hbrute⟩ := exists_computableInO_promiseBrute d
  obtain ⟨D, S, hV⟩ := LazyDiagonal.exists_computableInO_verifier_of_endBranch d K hbrute
  obtain ⟨Tℓ, Sℓ, C, hℓ, ht⟩ := LazyDiagonal.exists_sampleVerify_bound d D K
  refine mem_PromiseBPTIME_of_verifier hℓ (hV.of_enc_eq fun p => congrArg encBool ?_) ht
    (fun _ h => h) (fun _ h => h)
  simp only [Diagonal.promiseLazyVerifier, accepts, length_delimit]
  split_ifs <;> rfl

/-! ### The coarse `PromiseBPTIME` hierarchy and exponential-gap language corollary -/

/-- **A coarse `PromiseBPTIME` hierarchy for polynomial degrees.** For every degree `d`,
bounded-error probabilistic promise time `O((n + 1) ^ d)` is strictly contained in
`O((n + 1) ^ e)` on bit strings whenever `6 * d + 14 ≤ e`. The promise lazy diagonal
`Cslib.Complexity.promiseLazyDiagonal d` separates them [He, Theorem 1][He2025]. -/
theorem PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le {d e : ℕ}
    (h : 6 * d + 14 ≤ e) :
    PromiseBPTIME encBits (fun n => (n + 1) ^ d) ⊂
      PromiseBPTIME encBits fun n => (n + 1) ^ e := by
  have hsub : ∀ {a b : ℕ}, a ≤ b →
      PromiseBPTIME encBits (fun n => (n + 1) ^ a) ⊆
        PromiseBPTIME encBits fun n => (n + 1) ^ b :=
    fun hab => PromiseBPTIME_mono fun n => Nat.pow_le_pow_right (by omega) hab
  exact (Set.ssubset_iff_of_subset (hsub (by omega))).mpr
    ⟨promiseLazyDiagonal d, hsub h (promiseLazyDiagonal_mem_PromiseBPTIME d),
      promiseLazyDiagonal_notMem_PromiseBPTIME d⟩

/-- **An exponential-gap language hierarchy for `BPTIME`**: for every time-constructible `T` with
`max n 2 ≤ T n`, `BPTIME[T] ⊊ BPTIME[2 ^ T]`. This follows from `BPTIME[T] ⊊ DTIME[2 ^ T]`
(`Cslib.Complexity.CountingSimulation.BPTIME_ssubset_DTIME_two_pow`) and `DTIME ⊆ BPTIME`
(`Cslib.Complexity.DTIME_subset_BPTIME`); it does not claim the open polynomial language hierarchy
`BPTIME(n ^ a) ⊊ BPTIME(n ^ b)`. -/
theorem BPTIME_ssubset_BPTIME_two_pow {T : ℕ → ℕ} (hT : TimeConstructible T)
    (hTn : ∀ n, max n 2 ≤ T n) :
    BPTIME encBits T ⊂ BPTIME encBits fun n => 2 ^ T n :=
  (CountingSimulation.BPTIME_ssubset_DTIME_two_pow hT hTn).trans_subset DTIME_subset_BPTIME

private example :
    PromiseBPTIME encBits (fun n => (n + 1) ^ 0) ⊂
      PromiseBPTIME encBits fun n => (n + 1) ^ 14 :=
  PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le (by omega)

private example :
    PromiseBPTIME encBits (fun n => n ^ 1) ⊂ PromiseBPTIME encBits fun n => n ^ 20 := by
  simpa only [PromiseBPTIME_succ_pow_eq] using
    PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le (d := 1) (e := 20) (by omega)

private example :
    promiseLazyDiagonal 1 ∈ PromiseBPTIME encBits (fun n => (n + 1) ^ 20) ∧
      (promiseLazyDiagonal 1).restrict {y | 10 ≤ y.length} ∉
        PromiseBPTIME encBits fun n => (n + 1) ^ 1 :=
  ⟨promiseLazyDiagonal_mem_PromiseBPTIME 1,
    promiseLazyDiagonal_restrict_notMem_PromiseBPTIME 1 10⟩

private example :
    BPTIME encBits (fun n => n + 1 + 1) ⊂ BPTIME encBits fun n => 2 ^ (n + 1 + 1) :=
  BPTIME_ssubset_BPTIME_two_pow timeConstructible_succ.succ fun n => by omega

end Cslib.Complexity
