/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
public import CslibFrontier.Foundations.Combinatorics.Expander.Walk
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Foundations.Combinatorics.Expander.Harmonic
import CslibFrontier.Foundations.Combinatorics.Expander.Spectrum
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# Visit counts of random walks on connected regular multigraphs

On a connected `d`-regular multigraph on `n` vertices, the number of visits of a `t`-step random
walk to a fixed vertex `v` is close to `t / n` with high probability, for all large `t`
(`eventually_visits_mem_Icc`). This is
[Arora and Barak, Chapter 7, Exercise 9(b)(ii)][AroraBarak07].
No aperiodicity is needed: on a bipartite graph the walk alternates sides, but the fraction of
time spent at `v` still converges.

The proof has two steps.

* **Mean ergodic theorem.** The walk operator is a contraction of `EuclideanSpace ℝ V` whose
  fixed vectors are the constants on a connected graph (the maximum principle
  `Cslib.RotationMap.eq_of_walk_eq_self` of `Expander.Harmonic`). By von Neumann's mean ergodic
  theorem (`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`), the Cesàro averages
  `(1 / N) ∑_{j < N} Pʲ f` of a function `f` of total `0` tend to `0`, uniformly in the start
  vertex (`exists_abs_sum_walk_pow_le`).
* **Second moment.** For `f = 1_v - 1 / n`, the sum `S_t = ∑_{i=1}^{t} f(X_i)` is the number of
  visits minus `t / n`. Conditioning on the first step gives recursions for its first and second
  moments over the `d ^ t` label sequences (`expect_visitSum_sq_succ`), from which
  `𝔼 S_t² = o(t²)`. Chebyshev's inequality finishes the proof.

## Main definitions

* `Cslib.RotationMap.visits`: the number of visits to `v` at times `1, …, t` of the walk along a
  label sequence.

## Main results

* `Cslib.RotationMap.visits_eq`: the defining count of `visits`.
* `Cslib.RotationMap.exists_abs_sum_walk_pow_le`: uniform Cesàro convergence.
* `Cslib.RotationMap.eventually_visits_mem_Icc`: Arora and Barak, Exercise 7.9(b)(ii), for all
  large `t`; `Cslib.RotationMap.exists_visits_mem_Icc` is the existential form of the source with
  positive walk length `t > 0`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, 2007 draft][AroraBarak07]
-/

public section

namespace Cslib.RotationMap

open Finset Filter Topology
open scoped BigOperators

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [Nonempty D] {G : RotationMap V D}

/-! ### The mean ergodic step -/

omit [DecidableEq V] in
/-- **Uniform Cesàro convergence.** On a connected regular multigraph, for a function `f` of total
`0` the sums `∑_{j < N} Pʲ f` are eventually at most `ε N` in absolute value at every vertex. -/
theorem exists_abs_sum_walk_pow_le (hG : G.toSimpleGraph.Preconnected) {f : V → ℝ}
    (hf : ∑ v, f v = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀, ∀ N ≥ N₀, ∀ v, |∑ j ∈ range N, (G.walk ^ j) f v| ≤ ε * N := by
  set W := LinearMap.toContinuousLinearMap G.walkEuclidean
  have hW : ‖W‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (G.norm_walkEuclidean_le x).trans_eq (one_mul _).symm
  have hlim := W.tendsto_birkhoffAverage_orthogonalProjection hW (WithLp.toLp 2 f)
  have hproj : (W.eqLocus (1 : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
      ).orthogonalProjectionOnto (WithLp.toLp 2 f) = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr fun c hc => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      rcases isEmpty_or_nonempty V with hV | ⟨⟨u⟩⟩
      · simp [dotProduct]
      simp only [dotProduct,
        fun x => eq_of_walk_eq_self hG (congrArg WithLp.ofLp (hc : W c = c)) x u,
        star_trivial, ← sum_mul, hf, zero_mul]
  rw [hproj, ZeroMemClass.coe_zero] at hlim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max N₀ 1, fun N hN v => ?_⟩
  have hiter (j : ℕ) (x : EuclideanSpace ℝ V) : (W^[j] x).ofLp = (G.walk ^ j) x.ofLp := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp, ← ih]
      rfl
  have hcoord := (PiLp.norm_apply_le (birkhoffAverage ℝ W _root_.id N (WithLp.toLp 2 f)) v).trans
    (by simpa only [dist_zero_right] using (hN₀ N (le_of_max_le_left hN)).le)
  simp only [birkhoffAverage, birkhoffSum, id, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
    Finset.sum_apply, hiter, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
    Nat.abs_cast] at hcoord
  rw [inv_mul_le_iff₀ (by cast_linarith [le_of_max_le_right hN])] at hcoord
  linarith

/-! ### Visit counts and their moments -/

/-- The number of visits to `v` at times `1, …, t` of the walk from `u` along the labels `k`. -/
@[expose] def visits (G : RotationMap V D) (u v : V) {t : ℕ} (k : Fin t → D) : ℕ :=
  #{i ∈ range t | G.walkAt (u, k) (i + 1) = v}

omit [Fintype V] [Fintype D] [Nonempty D] in
/-- The defining equation of `visits`: the count of times `1, …, t` at which the walk is at `v`. -/
theorem visits_eq (u v : V) {t : ℕ} (k : Fin t → D) :
    G.visits u v k = #{i ∈ range t | G.walkAt (u, k) (i + 1) = v} :=
  rfl

/-- The sum of `f` over the vertices at times `1, …, t` of a walk. -/
private def visitSum (G : RotationMap V D) (f : V → ℝ) (u : V) {t : ℕ} (k : Fin t → D) : ℝ :=
  ∑ i ∈ range t, f (G.walkAt (u, k) (i + 1))

omit [Fintype V] [DecidableEq V] [Fintype D] [Nonempty D] in
private theorem visitSum_cons (f : V → ℝ) (u : V) {t : ℕ} (a : D) (k : Fin t → D) :
    visitSum G f u (Fin.cons a k : Fin (t + 1) → D) =
      f (G.neighbor u a) + visitSum G f (G.neighbor u a) k := by
  simp only [visitSum, sum_range_succ', walkAt_cons_succ, walkAt_zero, add_comm]

omit [Fintype V] [DecidableEq V] in
private theorem expect_visitSum (f : V → ℝ) :
    ∀ (t : ℕ) (u : V), 𝔼 k : Fin t → D, visitSum G f u k =
      ∑ j ∈ range t, (G.walk ^ (j + 1)) f u
  | 0, u => by simp [visitSum]
  | t + 1, u => by
    rw [Fin.expect_univ_cons]
    simp_rw [visitSum_cons, expect_add_distrib, Fintype.expect_const, expect_visitSum f t]
    rw [← walk_apply, sum_range_succ', pow_one, add_comm,
      show (𝔼 a, ∑ j ∈ range t, (G.walk ^ (j + 1)) f (G.neighbor u a)) =
        G.walk (∑ j ∈ range t, (G.walk ^ (j + 1)) f) u by simp only [walk_apply, Finset.sum_apply],
      map_sum, Finset.sum_apply]
    exact congrArg (· + _) (sum_congr rfl fun j _ => by
      rw [pow_succ' G.walk (j + 1), mul_apply_eq_comp])

omit [Fintype V] [DecidableEq V] in
private theorem expect_visitSum_sq_succ (f : V → ℝ) (t : ℕ) (u : V) :
    𝔼 k : Fin (t + 1) → D, visitSum G f u k ^ 2 =
      G.walk (fun w => f w ^ 2 + 2 * f w * (𝔼 k : Fin t → D, visitSum G f w k) +
        𝔼 k : Fin t → D, visitSum G f w k ^ 2) u := by
  rw [Fin.expect_univ_cons, walk_apply]
  refine expect_congr rfl fun a _ => ?_
  simp [visitSum_cons, add_sq, expect_add_distrib, ← mul_expect]

omit [Fintype V] [DecidableEq V] in
/-- The second moment of `S_t` is at most `t (1 + 2 M)` if `|f| ≤ 1` and the first moments of
`S_s` for `s < t` are at most `M` in absolute value. -/
private theorem expect_visitSum_sq_le (f : V → ℝ) (hf : ∀ x, |f x| ≤ 1) (M : ℕ → ℝ)
    (hM : ∀ s w, |𝔼 k : Fin s → D, visitSum G f w k| ≤ M s) :
    ∀ (t : ℕ) (u : V), 𝔼 k : Fin t → D, visitSum G f u k ^ 2 ≤ ∑ s ∈ range t, (1 + 2 * M s)
  | 0, u => by simp [visitSum]
  | t + 1, u => by
    rw [expect_visitSum_sq_succ, sum_range_succ, walk_apply]
    refine expect_le univ_nonempty fun a _ => ?_
    set w := G.neighbor u a
    have h2 : |f w * 𝔼 k : Fin t → D, visitSum G f w k| ≤ M t := by
      rw [abs_mul]
      nlinarith only [hf w, hM t w, abs_nonneg (f w),
        abs_nonneg (𝔼 k : Fin t → D, visitSum G f w k)]
    linarith [(sq_le_one_iff_abs_le_one _).mpr (hf w), expect_visitSum_sq_le f hf M hM t w,
      le_abs_self (f w * 𝔼 k : Fin t → D, visitSum G f w k)]

/-! ### Concentration -/

/-- **Arora–Barak, Exercise 7.9(b)(ii).** On a connected `d`-regular multigraph on `n` vertices,
for every `u`, `v` and `ε > 0`, for all large `t`, at least a `1 - ε` fraction of the `d ^ t`
label sequences give a walk from `u` whose number of visits to `v` at times `1, …, t` lies in
`[(1 - ε) t / n, (1 + ε) t / n]`. -/
theorem eventually_visits_mem_Icc (hG : G.toSimpleGraph.Connected) (u v : V) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in atTop, (1 - ε) * (Fintype.card D : ℝ) ^ t ≤
      #{k : Fin t → D | (G.visits u v k : ℝ) ∈
        Set.Icc ((1 - ε) * t / Fintype.card V) ((1 + ε) * t / Fintype.card V)} := by
  set n := Fintype.card V
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hG.nonempty)
  set f : V → ℝ := fun x => (if x = v then 1 else 0) - 1 / n
  have hf0 : ∑ x, f x = 0 := by simp [f, sum_sub_distrib, n, hn.ne']
  have hf1 (x : V) : |f x| ≤ 1 := by
    simp only [f, abs_le]
    split_ifs <;> constructor <;> linarith [show (0 : ℝ) < 1 / n by positivity,
      div_le_one_of_le₀ (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr hG.nonempty)) hn.le]
  set η := ε ^ 3 / (4 * n ^ 2) with hη
  obtain ⟨N₀, hN₀⟩ := exists_abs_sum_walk_pow_le hG.preconnected hf0 (by positivity : 0 < η)
  have hM (s : ℕ) (w : V) : |𝔼 k : Fin s → D, visitSum G f w k| ≤ η * (s + 1) + (N₀ + 1) := by
    rw [expect_visitSum, show ∑ j ∈ range s, (G.walk ^ (j + 1)) f w =
      ∑ j ∈ range (s + 1), (G.walk ^ j) f w - f w by
        simp only [sum_range_succ', pow_zero, one_apply_eq_self, add_sub_cancel_right]]
    refine (abs_sub _ _).trans ?_
    by_cases h : N₀ ≤ s + 1
    · cast_linarith [hN₀ (s + 1) h w, hf1 w]
    · have h1 : |∑ j ∈ range (s + 1), (G.walk ^ j) f w| ≤ (s + 1 : ℕ) := by
        simpa using (abs_sum_le_sum_abs _ _).trans
          (sum_le_card_nsmul (range (s + 1)) _ 1 fun j _ => G.abs_walk_pow_le hf1 j w)
      cast_linarith [Nat.lt_of_not_le h, hf1 w, show 0 ≤ η * (s + 1) by positivity]
  filter_upwards [eventually_ge_atTop (⌈2 * n ^ 2 * (3 + 2 * N₀) / ε ^ 3⌉₊ + 1)] with t ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) ht
  set a : ℝ := ε * t / n with ha
  have hq' : 𝔼 k : Fin t → D, visitSum G f u k ^ 2 ≤ ε * a ^ 2 := by
    refine (expect_visitSum_sq_le f hf1 _ hM t u).trans <|
      (sum_le_card_nsmul _ _ ((3 + 2 * N₀) + 2 * η * t) fun s hs => by
        nlinarith only [show (s : ℝ) + 1 ≤ t from by exact_mod_cast mem_range.mp hs,
          show 0 ≤ η by positivity]).trans ?_
    have htT : 2 * n ^ 2 * (3 + 2 * N₀) ≤ t * ε ^ 3 := (div_le_iff₀ (by positivity)).mp <|
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) ht)
    rw [card_range, nsmul_eq_mul, ha, hη]
    field_simp
    nlinarith only [htT, ht0]
  have hbad := (Fintype.mul_dens_filter_le_expect
    (fun k : Fin t → D => sq_nonneg (visitSum G f u k)) (a ^ 2)).trans hq'
  rw [nnratCast_dens, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_div_assoc',
    div_le_iff₀ (by positivity)] at hbad
  have hbad' := le_of_mul_le_mul_left
    (hbad.trans_eq ((mul_assoc _ _ _).trans (mul_left_comm _ _ _))) (by positivity : 0 < a ^ 2)
  have htot : Fintype.card D ^ t ≤ #{k : Fin t → D | a ^ 2 ≤ visitSum G f u k ^ 2} +
      #{k : Fin t → D | (G.visits u v k : ℝ) ∈ Set.Icc ((1 - ε) * t / n) ((1 + ε) * t / n)} := by
    rw [show Fintype.card D ^ t = #{k : Fin t → D | a ^ 2 ≤ visitSum G f u k ^ 2} +
        #{k : Fin t → D | ¬ a ^ 2 ≤ visitSum G f u k ^ 2} by
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_fin]]
    refine Nat.add_le_add_left (card_le_card fun k hk => ?_) _
    have habs := abs_le.mp (abs_le_of_sq_le_sq (not_le.mp (mem_filter.mp hk).right).le
      (by positivity : 0 ≤ a))
    simp only [visitSum, f, sum_sub_distrib, sum_boole, sum_const, card_range,
      nsmul_eq_mul, mul_one_div] at habs
    simp only [mem_filter, mem_univ, true_and, Set.mem_Icc, visits, sub_mul, add_mul, one_mul,
      sub_div, add_div, ← ha]
    exact ⟨by linarith, by linarith⟩
  cast_linarith

/-- **Arora–Barak, Exercise 7.9(b)(ii)**, in the source's existential form with positive walk
length `t > 0` (excluding the degenerate `t = 0` witness, where `visits = 0 ∈ Set.Icc 0 0` holds
tautologically for every `ε > 0` without using connectivity): for every `u`, `v` and `ε > 0`
there is `t > 0` such that, with probability at least `1 - ε` over the `d ^ t` label sequences,
the number of visits to `v` of the `t`-step walk from `u` lies in
`[(1 - ε) t / n, (1 + ε) t / n]`. -/
theorem exists_visits_mem_Icc (hG : G.toSimpleGraph.Connected) (u v : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ t > 0, (1 - ε) * (Fintype.card D : ℝ) ^ t ≤
      #{k : Fin t → D | (G.visits u v k : ℝ) ∈
        Set.Icc ((1 - ε) * t / Fintype.card V) ((1 + ε) * t / Fintype.card V)} :=
  ((eventually_gt_atTop 0).and (eventually_visits_mem_Icc hG u v hε)).exists

-- Connected 2-vertex `1`-regular positive witness (`Equiv.swap 0 1`, `u = 0`, `v = 1`,
-- `ε = 1 / 2`): instantiates `exists_visits_mem_Icc` to produce a positive walk length `t > 0`.
private example :
    let G₂ : RotationMap (Fin 2) Unit := ofInvolutive (Equiv.swap (0 : Fin 2) 1)
      (by decide : ∀ x : Fin 2, Equiv.swap (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1 x) = x)
    ∃ t > 0, (1 - (1 / 2 : ℝ)) * (Fintype.card Unit : ℝ) ^ t ≤
      #{k : Fin t → Unit | (G₂.visits 0 1 k : ℝ) ∈
        Set.Icc ((1 - (1 / 2 : ℝ)) * t / Fintype.card (Fin 2))
          ((1 + (1 / 2 : ℝ)) * t / Fintype.card (Fin 2))} := by
  let G₂ : RotationMap (Fin 2) Unit := ofInvolutive (Equiv.swap (0 : Fin 2) 1)
    (by decide : ∀ x : Fin 2, Equiv.swap (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1 x) = x)
  have hconn : G₂.toSimpleGraph.Connected :=
    { preconnected := fun u v =>
        if huv : u = v then huv ▸ SimpleGraph.Reachable.refl u
        else SimpleGraph.Adj.reachable ⟨huv, (),
          (by decide : ∀ a b : Fin 2, a ≠ b → Equiv.swap (0 : Fin 2) 1 a = b) u v huv⟩ }
  exact exists_visits_mem_Icc hconn 0 1 (by norm_num : (0 : ℝ) < 1 / 2)

-- Disconnected boundary witness (`Fin 2` with two isolated self-loops, `u = 0`, `v = 1`,
-- `ε = 1 / 2`): `t = 0` satisfies the unguarded concentration inequality tautologically, whereas
-- no `t > 0` satisfies it because every walk from `0` remains at `0` (`visits 0 1 k = 0`).
private example :
    let G₀ : RotationMap (Fin 2) Unit := ofInvolutive (id : Fin 2 → Fin 2) fun _ => rfl
    ((1 - (1 / 2 : ℝ)) * (Fintype.card Unit : ℝ) ^ (0 : ℕ) ≤
      #{k : Fin 0 → Unit | (G₀.visits 0 1 k : ℝ) ∈
        Set.Icc ((1 - (1 / 2 : ℝ)) * (0 : ℕ) / Fintype.card (Fin 2))
          ((1 + (1 / 2 : ℝ)) * (0 : ℕ) / Fintype.card (Fin 2))}) ∧
    ¬ ∃ t > 0, (1 - (1 / 2 : ℝ)) * (Fintype.card Unit : ℝ) ^ t ≤
      #{k : Fin t → Unit | (G₀.visits 0 1 k : ℝ) ∈
        Set.Icc ((1 - (1 / 2 : ℝ)) * t / Fintype.card (Fin 2))
          ((1 + (1 / 2 : ℝ)) * t / Fintype.card (Fin 2))} := by
  let G₀ : RotationMap (Fin 2) Unit := ofInvolutive (id : Fin 2 → Fin 2) fun _ => rfl
  have hunit : Fintype.card Unit = 1 := by decide
  have hfin2 : Fintype.card (Fin 2) = 2 := by decide
  refine ⟨?_, ?_⟩
  · have hcard : #{k : Fin 0 → Unit | (G₀.visits 0 1 k : ℝ) ∈
        Set.Icc ((1 - (1 / 2 : ℝ)) * (0 : ℕ) / Fintype.card (Fin 2))
          ((1 + (1 / 2 : ℝ)) * (0 : ℕ) / Fintype.card (Fin 2))} = 1 := by
      rw [Finset.filter_true_of_mem fun k _ => ?_]
      · exact card_univ.trans (Fintype.card_fun.trans (by decide))
      · simp only [visits, range_zero, filter_empty, card_empty, Nat.cast_zero, mul_zero,
          zero_div, Set.mem_Icc, le_refl, and_self]
    rw [hcard, hunit]
    norm_num
  · rintro ⟨t, ht, hle⟩
    have hwalk (k : Fin t → Unit) : ∀ i, G₀.walkAt (0, k) i = 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        by_cases hi : i < t
        · rw [G₀.walkAt_succ_of_lt (0, k) hi, ih]
          rfl
        · rw [G₀.walkAt_succ_of_le (0, k) (Nat.not_lt.mp hi), ih]
    have hemp : ({k : Fin t → Unit | (G₀.visits 0 1 k : ℝ) ∈
        Set.Icc ((1 - (1 / 2 : ℝ)) * t / Fintype.card (Fin 2))
          ((1 + (1 / 2 : ℝ)) * t / Fintype.card (Fin 2))} : Finset (Fin t → Unit)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun k _ hmem => ?_
      have hvis : G₀.visits 0 1 k = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h1 =>
          absurd ((hwalk k (i + 1)).symm.trans h1) (by decide))
      rw [hvis, Nat.cast_zero, hfin2] at hmem
      have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      linarith [hmem.1]
    rw [hemp, card_empty, Nat.cast_zero, hunit] at hle
    norm_num at hle

end Cslib.RotationMap
