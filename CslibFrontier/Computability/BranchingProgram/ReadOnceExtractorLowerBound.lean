/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Probability.Extractor.Basic
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.LinarithCast

/-!
# One-way factorization and source-first ROBP lower bounds for strong extractors

A strong `(k, ε)`-extractor `ext : Input → Seed → Output` ([Vadhan2012], Definition 6.16) cannot
factor through a small intermediate state or one-way message space `S` as
`ext x s = g (st x) s`: whenever `ε < 1 - 1 / |Output|`, every such factorization satisfies
`|Input| / 2 ^ k < |S|` (`card_div_rpow_lt_card_of_isStrongExtractor_factorization`). The proof is
purely pigeonhole over the fibers of `st`: if `|S| ≤ |Input| / 2 ^ k`, some fiber `st ⁻¹' {q}` has
size at least `2 ^ k`, so the flat distribution on that fiber is a `k`-source on which
`ext x s = g q s` is a deterministic function of the seed `s` alone, forcing statistical distance
`1 - 1 / |Output|` from uniform on `Seed × Output`. No read-once constraint within the source or
seed is used.

Specializing to a standard-order read-once branching program `ReadOnceProgram (N + r) S Bool`
([HatamiHoza2024], Definition 1.5) reading `N` source bits before `r` seed bits (`Fin.append x s`)
and outputting `1` bit (`Bool`, giving threshold `1 - 1 / |Bool| = 1 / 2`) yields
`2 ^ (N - k) < Fintype.card S` whenever `ε < 1 / 2`
(`rpow_lt_card_state_of_isStrongExtractor_sourceFirst_readOnce`). Source-first ordering is
essential: a seed-first standard-order ROBP only needs to factor through the seed, which for
short-seed extractors allows width exponential only in the seed length `r` rather than `N - k`.

Both theorems hold for all `k : ℝ`; the non-vacuous parameter regime is `0 < k ≤ log₂ |Input|`
(i.e., `0 < k ≤ N` for `BitString N`) and `2 ≤ |Output|`. For `k > log₂ |Input|`,
`IsStrongExtractor ext k ε` is vacuous (every source on `Input` has min-entropy at most
`log₂ |Input|`) and the bound reduces to `|Input| / 2 ^ k < 1 ≤ |S|`. For `k ≤ 0` (or
`|Output| = 1`), `IsStrongExtractor ext k ε` and `ε < 1 - 1 / |Output|` are contradictory (every
point mass has min-entropy `0 ≥ k` and graph distance `1 - 1 / |Output|`).

## Main results

* `Cslib.BranchingPrograms.card_div_rpow_lt_card_of_isStrongExtractor_factorization`:
  `Fintype.card Input / 2 ^ k < Fintype.card S` for any one-way factorization
  `ext x s = g (st x) s` of a strong `(k, ε)`-extractor with `ε < 1 - 1 / Fintype.card Output`.
* `Cslib.BranchingPrograms.rpow_lt_card_state_of_isStrongExtractor_sourceFirst_readOnce`:
  `2 ^ (N - k) < Fintype.card S` for any source-first standard-order `ReadOnceProgram` computing a
  1-bit (`Bool`) strong `(k, ε)`-extractor with `ε < 1 / 2`.

## References

* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012], Section 6.2.1, Definition 6.16 (printed p. 178 /
  PDF p. 181)
* [P. Hatami and W. M. Hoza, *Paradigms for Unconditional Pseudorandom Generators*][HatamiHoza2024],
  Section 1.5, Definition 1.5 (p. 17) and Section 3.4.1, Definitions 3.7–3.8 (pp. 89–90)
-/

public section

namespace Cslib.BranchingPrograms

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

private theorem readOnceProgram_eval_append {N r : ℕ} {S : Type*}
    (prog : ReadOnceProgram (N + r) S Bool) (x : BitString N) (s : BitString r) :
    prog.eval (Fin.append x s) =
      prog.accept ((List.ofFn s).foldlIdx prog.stepAt
        ((List.ofFn x).foldlIdx prog.stepAt prog.start) N) := by
  rw [ReadOnceProgram.eval, ReadOnceProgram.finalState_eq]
  have hsplit : List.ofFn (Fin.append x s) =
      (List.ofFn (Fin.append x s)).take N ++ (List.ofFn (Fin.append x s)).drop N :=
    (List.take_append_drop N _).symm
  have htake : (List.ofFn (Fin.append x s)).take N = List.ofFn x := by
    refine List.ext_getElem (by
      rw [List.length_take, List.length_ofFn, List.length_ofFn,
        min_eq_left (Nat.le_add_right N r)]) fun i _ hi₂ => ?_
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    have hiN : i < N := by simpa only [List.length_ofFn] using hi₂
    exact Fin.append_left x s ⟨i, hiN⟩
  have hdrop : (List.ofFn (Fin.append x s)).drop N = List.ofFn s := by
    refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn,
      Nat.add_sub_cancel_left]) fun i _ hi₂ => ?_
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    have hir : i < r := by simpa only [List.length_ofFn] using hi₂
    exact Fin.append_right x s ⟨i, hir⟩
  rw [hsplit, htake, hdrop, List.foldlIdx_append, Nat.zero_add, List.length_ofFn]

private theorem dist_uniform_graph_eq {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] (f : Seed → Output) :
    dist ((PMF.uniformOfFintype Seed).map fun s => (s, f s))
      (PMF.uniformOfFintype (Seed × Output)) = 1 - 1 / (Fintype.card Output : ℝ) := by
  have hlhs : ((PMF.uniformOfFintype Seed).map fun s => (s, f s)) =
      (PMF.uniformOfFintype Seed).bind fun s => (PMF.pure (f s)).map (s, ·) := by
    simp only [PMF.map, PMF.pure_bind, Function.comp_def]
  have hconst : ∀ s : Seed,
      dist (PMF.pure (f s)) (PMF.uniformOfFintype Output) = 1 - 1 / (Fintype.card Output : ℝ) :=
    fun s => by rw [dist_pure_left, uniformOfFintype_apply_toReal, one_div]
  rw [hlhs, ← uniformOfFintype_prod, dist_bind_pair]
  simp only [hconst, ← Finset.sum_mul, sum_toReal, one_mul]

/-- **One-Way Factorization Lower Bound from `IsStrongExtractor`**: if a strong `(k, ε)`-extractor
`ext : Input → Seed → Output` ([Vadhan2012], Definition 6.16) with `ε < 1 - 1 / |Output|` factors
through a finite state or one-way message space `S` as `ext x s = g (st x) s`, then
`|Input| / 2 ^ k < |S|`.

Holds for all `k : ℝ`; the non-vacuous parameter regime is `0 < k ≤ log₂ |Input|` and
`2 ≤ |Output|`. The argument uses only pigeonhole on the fibers of `st` and requires no read-once
structure within `Input` or `Seed`. -/
theorem card_div_rpow_lt_card_of_isStrongExtractor_factorization
    {Input Seed Output S : Type*} [Fintype Input] [Nonempty Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [Fintype S]
    (ext : Input → Seed → Output) {k ε : ℝ}
    (hExt : IsStrongExtractor ext k ε) (hε : ε < 1 - 1 / (Fintype.card Output : ℝ))
    (st : Input → S) (g : S → Seed → Output)
    (hfac : ∀ (x : Input) (s : Seed), ext x s = g (st x) s) :
    (Fintype.card Input : ℝ) / (2 : ℝ) ^ k < Fintype.card S := by
  classical
  by_contra hle
  push Not at hle
  obtain ⟨x₀⟩ := ‹Nonempty Input›
  have hS_ne : (univ : Finset S).Nonempty := ⟨st x₀, mem_univ _⟩
  have hfib_exists : ∃ q : S, (2 : ℝ) ^ k ≤ (#{x : Input | st x = q} : ℝ) := by
    by_contra hno
    push Not at hno
    have hsum_nat : ∑ q : S, #{x : Input | st x = q} = Fintype.card Input := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := st) (s := (univ : Finset Input))
        (t := (univ : Finset S)) (fun _ _ => mem_univ _)
      rw [card_univ] at h1
      exact h1.symm
    have hsum_lt : (∑ q : S, (#{x : Input | st x = q} : ℝ)) <
        (Fintype.card S : ℝ) * (2 : ℝ) ^ k :=
      calc ∑ q : S, (#{x : Input | st x = q} : ℝ)
          < ∑ _q : S, (2 : ℝ) ^ k := Finset.sum_lt_sum_of_nonempty hS_ne fun q _ => hno q
        _ = (Fintype.card S : ℝ) * (2 : ℝ) ^ k := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hrhs_le : (Fintype.card S : ℝ) * (2 : ℝ) ^ k ≤ Fintype.card Input :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hle
    cast_linarith [hsum_nat]
  obtain ⟨q, hq_card⟩ := hfib_exists
  set Fq : Finset Input := univ.filter fun x => st x = q
  have hFq_pos : 0 < #Fq := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hq_card : (0 : ℝ) < #Fq)
  have hFq_ne : Fq.Nonempty := Finset.card_pos.mp hFq_pos
  have hk_ent : k ≤ minEntropy (PMF.uniformOfFinset Fq hFq_ne) := by
    rw [minEntropy_uniformOfFinset,
      Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hFq_pos)]
    exact hq_card
  have hdist := hExt (PMF.uniformOfFinset Fq hFq_ne) hk_ent
  have hdet :
      ((PMF.uniformOfFinset Fq hFq_ne).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => (s, ext x s)) =
      (PMF.uniformOfFintype Seed).map fun s => (s, g q s) := by
    ext p
    rw [PMF.bind_apply]
    have hcongr : ∀ x : Input,
        (PMF.uniformOfFinset Fq hFq_ne) x *
          ((PMF.uniformOfFintype Seed).map fun s => (s, ext x s)) p =
        (PMF.uniformOfFinset Fq hFq_ne) x *
          ((PMF.uniformOfFintype Seed).map fun s => (s, g q s)) p := fun x => by
      by_cases hx : x ∈ Fq
      · have hfn : (fun s : Seed => (s, ext x s)) = (fun s : Seed => (s, g q s)) :=
          funext fun s => by rw [hfac x s, (mem_filter.mp hx).2]
        rw [hfn]
      · rw [(PMF.apply_eq_zero_iff _ x).mpr (by rwa [PMF.mem_support_uniformOfFinset_iff]),
          zero_mul, zero_mul]
    rw [tsum_congr hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hdet, dist_uniform_graph_eq] at hdist
  linarith

/-- **Source-First Standard-Order `ReadOnceProgram` Width Lower Bound from `IsStrongExtractor`**:
any standard-order read-once branching program ([HatamiHoza2024], Definition 1.5) reading `N`
source bits before `r` seed bits (`Fin.append x s`) that computes a 1-bit (`Bool`) strong
`(k, ε)`-extractor ([Vadhan2012], Definition 6.16) with `ε < 1 / 2` has strictly more than
`2 ^ (N - k)` states.

Corollary of `card_div_rpow_lt_card_of_isStrongExtractor_factorization` via the source-prefix
state map `x ↦ (List.ofFn x).foldlIdx prog.stepAt prog.start`. Holds for all `k : ℝ`; the
non-vacuous parameter regime is `0 < k ≤ N`. Source-first ordering is essential: reading a short
seed before the source allows width exponential only in the seed length `r` rather than `N - k`. -/
theorem rpow_lt_card_state_of_isStrongExtractor_sourceFirst_readOnce {N r : ℕ} {S : Type*}
    [Fintype S] (ext : BitString N → BitString r → Bool) {k ε : ℝ}
    (hExt : IsStrongExtractor ext k ε) (hε : ε < 1 / 2)
    (prog : ReadOnceProgram (N + r) S Bool)
    (hComp : ∀ (x : BitString N) (s : BitString r),
      prog.eval (Fin.append x s) = ext x s) :
    (2 : ℝ) ^ ((N : ℝ) - k) < Fintype.card S := by
  have hε' : ε < 1 - 1 / (Fintype.card Bool : ℝ) := by
    rw [Fintype.card_bool]
    norm_num
    exact hε
  have hlb := card_div_rpow_lt_card_of_isStrongExtractor_factorization ext hExt hε'
    (fun x => (List.ofFn x).foldlIdx prog.stepAt prog.start)
    (fun q s => prog.accept ((List.ofFn s).foldlIdx prog.stepAt q N))
    (fun x s => by rw [← hComp x s, readOnceProgram_eval_append])
  have hlhs : (Fintype.card (BitString N) : ℝ) / (2 : ℝ) ^ k = (2 : ℝ) ^ ((N : ℝ) - k) := by
    rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) N,
      Real.rpow_sub two_pos]
  rwa [hlhs] at hlb

end Cslib.BranchingPrograms
