/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Errors
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.LinarithCast

/-!
# Accounting of the certificate procedure (Lemma 3.1)

The accounting of §3.6 of [Khanna, Putterman and Song][KhannaPuttermanSong2026] (pp. 22–24) for
the program `Cslib.Query.Certificate.certificate`: the comparisons it makes outside its exact
minimum spanning forest calls, and the total size of those calls. With the correctness results
of `Cslib.Query.Certificate.card_unsupported_add_sum_absorbed_le` (Lemma 3.7), this proves their
Lemma 3.1 (§3.1, p. 13) for any schedule and estimator satisfying two hypotheses, which
`Cslib.Query.Certificate.card_errors_le` and `Cslib.Query.Certificate.sum_countQueries_estimator_le`
discharge for the paper's schedule (Lemma 3.11) and estimator (§3.5),
`Cslib.Query.Certificate.Config.derandomized`:

* (i) `Cslib.Query.Certificate.ErrorBound`: every call `c` has at most
  `A t_c² √(m_c n_c) + 4 m_c / t_c` edges with an error (§3.6, p. 23);
* (ii) `Cslib.Query.Certificate.EstCostBound`: the estimator of every call `c` with an edge makes
  at most `B (t_c² n_c + t_c² √(m_c n_c))` comparisons (§3.5, p. 22).

Here `n_c`, `m_c`, `d_c` are the vertices, edges and level of the call and `t_c = γ d_c³`. All
results are steps in the proof of [KhannaPuttermanSong2026] Theorem 4.1 (#8325).

## Comparisons (p. 24)

The comparisons of a call decompose into those of its rounds: the estimator
(`Cslib.Query.Certificate.estCost`), the child call, the exact call of line 19 and, at the end of
a block, the batch (`Cslib.Query.Certificate.batch`) and the recomputation of the first invalid
levels of the rejected edges. `Cslib.Query.Certificate.countQueries_batch_le` bounds the batch by
`408 |B| + n`, at most `2 (d - 1)` comparisons for each of at most `r² √(8 n |B|)` successful
tests, and `2 (k + 1)` for the failed test of an edge whose first invalid index is `k`; the
recomputation costs another `2 (k + 1)`.

**Failed tests.** The paper charges the failed test of a rejected edge, `O(ℓ)` for its first
invalid level `ℓ`, to the error the edge has at level `ℓ` (Lemma 3.7). The formal proof does this
by a potential: a call holds `4 (k + 1)` for each edge it rejects, with first invalid index `k`.
An edge rejected by a child and not absorbed keeps its index, so the potential passes up
unchanged; an absorbed edge (an edge of `R''`) has `k + 1 = d`, the level of the call, and is paid
there, `4 d` per edge, against the errors of the call (since the `R''` sets of different rounds
are disjoint and every absorbed edge has an error in the call). The root rejects nothing.

## Sums over the recursion (Claim 3.13, p. 23)

Sums over the calls (`Cslib.Query.Certificate.calls`) are bounded by level potentials rather than
by levels: a potential `Φ(d) μ` of the root pays for a quantity of every call whenever the
potential of a call pays for the call and for the potentials of its children. Two masses decay
along the recursion:

* the edges, `∑ m_child ≤ m` (`Cslib.Query.Certificate.sum_card_child_edges_le`); with
  `Φ(d) = 2a / (γ d)` this sums `a m_c / t_c` and `a d_c m_c / t_c` to at most `2 a m / γ`
  (`Cslib.Query.Certificate.sum_calls_mul_card_edges_le`). So the error terms `4 m_c / t_c` sum
  to at most `8 m / γ` (the paper's `∑ 4 m_d / (γ d³) ≤ 8 m / γ`), and the failed tests
  `16 d_c m_c / t_c` to `32 m / γ`;
* the mass `n + √(m n)`, which halves (`Cslib.Query.Certificate.sum_mass_child_le`: children
  have at most `n / 4` vertices, and Cauchy–Schwarz); with `Φ(d) = 4 K (3/2)^d` this sums
  `p(d_c) (n_c + √(m_c n_c))` for any `p(d) ≤ K (3/2)^d`, in particular any polynomial in `d`
  (`Cslib.Query.Certificate.sum_calls_mul_mass_le_of_le_three_halves_pow`). This is Claim 3.13.

Each edge enters at most one batch in the whole recursion, so the `408 |B|` terms sum to `408 m`.

## Exact calls (p. 24)

`Cslib.Query.Certificate.msfInputs` lists the inputs of the exact calls of a call: `F ∪ F' ∪ R''`
in each round and `F ∪ D` at the end of each block. They are root edges
(`Cslib.Query.Certificate.subset_edges_of_mem_msfInputs`), and by
`Cslib.Query.Certificate.card_roundInput_le` and `Cslib.Query.Certificate.card_blockInput_le` a
call's inputs have at most `t² (3 + r²) n` edges besides the absorbed ones.

## Main results

* `Cslib.Query.Certificate.certificate_derandomized_accounting`: **Lemma 3.1** for the
  derandomized configuration, and
  `Cslib.Query.Certificate.countQueries_certificate_derandomized_le`, the form used for
  Theorem 4.1 (§4, pp. 25–26).
* `Cslib.Query.Certificate.certificate_root_accounting`: Lemma 3.1 under (i) and (ii): on a
  root instance with `n ≤ 2 m`, `|F| + |U(F)| + ∑ |E_i| ≤ 8 m / γ + C √(m n)`, the comparisons
  are at most `C' m` plus those of the exact calls, and the exact calls work on root edges.

## Deviations from §3.6

* The bound has `8 m / γ` where the paper has `16 m / γ`: the paper bounds `|U(F)|` and the
  rejected edges by the errors separately, while
  `Cslib.Query.Certificate.card_unsupported_add_sum_absorbed_le` bounds them together.
* A block costs `n` comparisons and its exact call `(n - 1) + r² n` edges; the formal sums
  charge these to every round rather than to the `t` block ends, which changes only the
  polynomial in `d` of Claim 3.13. Likewise the successful tests are bounded per block by
  `r² √(8 n m)` rather than by Cauchy–Schwarz over the blocks.
* The level polynomials are bounded by `d^25` and then by `K (3/2)^d`, rather than summed level by
  level with `n_d ≤ 4^{-(d-1)} n`.

No step of §3.6 needed repair.

## References

* [S. Khanna, A. Putterman and J. Song, *A Deterministic Linear Time Algorithm for Minimum
  Spanning Tree*][KhannaPuttermanSong2026], §3.1, p. 13, and §3.5–3.6, pp. 22–24.
-/

public section

namespace Cslib.Query.Certificate

open Finset Multigraph

variable {V E W : Type} [DecidableEq V] [DecidableEq E]

/-! ### Sums over the calls of the recursion -/

section Sums

variable (cfg : Config V E) (o : {ι : Type} → LEQuery E ι → ι)

/-- **Sums over calls by a level potential.** Let `g` be a quantity of a call and `μ` a mass, and
let the potential `Φ d · μ` of a call at level `d` pay for `g` and for the potential
`Φ (d + 1) · μ` of its children. Then it pays for `g` over all the calls of the recursion. -/
private theorem sum_calls_le_of_potential {g μ : Instance V E → ℝ} {Φ : ℕ → ℝ}
    (hpos : ∀ c, 0 ≤ Φ c.level * μ c)
    (hleaf : ∀ c, c.edges = ∅ → g c ≤ Φ c.level * μ c)
    (hstep : ∀ c, c.edges ≠ ∅ → g c + Φ (c.level + 1) *
      ∑ i ∈ range (levelT cfg.γ c.level ^ 2), μ (child cfg o c i) ≤ Φ c.level * μ c)
    (inst : Instance V E) :
    ((calls cfg o inst).map g).sum ≤ Φ inst.level * μ inst := by
  induction h : #inst.vertices using Nat.strong_induction_on generalizing inst with | _ n ih =>
  subst h
  by_cases hS : inst.edges = ∅
  · rw [calls_eq]
    simpa [hS] using hleaf inst hS
  rcases inst.vertices.eq_empty_or_nonempty with hX | hX
  · have h2 : 0 ≤ Φ (inst.level + 1) * ∑ i ∈ range (levelT cfg.γ inst.level ^ 2),
        μ (child cfg o inst i) := by
      rw [mul_sum]
      exact sum_nonneg fun i _ => by simpa using hpos (child cfg o inst i)
    have hcalls : calls cfg o inst = [inst] := by
      rw [calls_eq]
      simp [hS, hX]
    simp only [hcalls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith [hstep inst hS]
  · rw [sum_map_calls cfg o g inst hX hS]
    have hsub := sum_le_sum fun i hi => by
      simpa using ih _ (card_child_vertices_lt cfg o inst hX (mem_range.1 hi)) _ rfl
    rw [← mul_sum] at hsub
    linarith [hstep inst hS]

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): the mass `n + √(m n)`
halves from a call to its children (Claim 3.13, §3.6, p. 23). The children have at most `n / 4`
vertices in total, at most `m` edges in total, and `∑ √(mᵢ nᵢ) ≤ √(∑ mᵢ · ∑ nᵢ)` by Cauchy–Schwarz.
-/
theorem sum_mass_child_le (inst : Instance V E) :
    ∑ i ∈ range (levelT cfg.γ inst.level ^ 2), ((#(child cfg o inst i).vertices : ℝ) +
      √(#(child cfg o inst i).edges * #(child cfg o inst i).vertices)) ≤
    (#inst.vertices + √(#inst.edges * #inst.vertices)) / 2 := by
  set T := range (levelT cfg.γ inst.level ^ 2)
  have hcs : ∑ i ∈ T, √((#(child cfg o inst i).edges : ℝ) * #(child cfg o inst i).vertices) ≤
      √(#inst.edges * #inst.vertices) / 2 := by
    have h1 := (Real.sum_sqrt_mul_sqrt_le T (f := fun i => (#(child cfg o inst i).edges : ℝ))
      (g := fun i => (#(child cfg o inst i).vertices : ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun _ => Nat.cast_nonneg _)).trans_eq
      (Real.sqrt_mul (sum_nonneg fun _ _ => Nat.cast_nonneg _) _).symm
    simp_rw [← Real.sqrt_mul (Nat.cast_nonneg _)] at h1
    refine h1.trans ((Real.sqrt_le_sqrt (mul_le_mul (d := (#inst.vertices : ℝ) / 4)
      (by exact_mod_cast sum_card_child_edges_le cfg o inst)
      (by cast_linarith [four_mul_sum_card_child_vertices_le cfg o inst])
      (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_)
    rw [mul_div_assoc', Real.sqrt_div' _ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [sum_add_distrib]
  cast_linarith [four_mul_sum_card_child_vertices_le cfg o inst, hcs]

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): sums over calls of the
edges against a level weight (Claim 3.13 and "Bounding the number of errors", §3.6, p. 23). If
`q d + Φ (d + 1) ≤ Φ d` at every level, then `∑_c q(d_c) m_c ≤ Φ(d) m`, since each edge enters at
most one child. -/
theorem sum_calls_mul_card_edges_le {q Φ : ℕ → ℝ} (hΦ : ∀ d, 0 ≤ Φ d)
    (hq : ∀ d, 1 ≤ d → q d + Φ (d + 1) ≤ Φ d) (inst : Instance V E) :
    ((calls cfg o inst).map fun c => q c.level * #c.edges).sum ≤ Φ inst.level * #inst.edges := by
  refine sum_calls_le_of_potential cfg o (μ := fun c => (#c.edges : ℝ))
    (fun c => mul_nonneg (hΦ _) (Nat.cast_nonneg _)) (fun c hc => by simp [hc])
    (fun c _ => ?_) inst
  cast_nlinarith [sum_card_child_edges_le cfg o c, hq c.level c.level.pos, hΦ (c.level + 1)]

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): sums over calls of the
mass against a level weight (Claim 3.13, §3.6, p. 23). If `p d + Φ (d + 1) / 2 ≤ Φ d` at every
level, then `∑_c p(d_c) (n_c + √(m_c n_c)) ≤ Φ(d) (n + √(m n))`, since the mass halves from a call
to its children (`Cslib.Query.Certificate.sum_mass_child_le`). -/
private theorem sum_calls_mul_mass_le {p Φ : ℕ → ℝ} (hΦ : ∀ d, 0 ≤ Φ d)
    (hp : ∀ d, 1 ≤ d → p d + Φ (d + 1) / 2 ≤ Φ d) (inst : Instance V E) :
    ((calls cfg o inst).map fun c =>
        p c.level * (#c.vertices + √(#c.edges * #c.vertices))).sum ≤
      Φ inst.level * (#inst.vertices + √(#inst.edges * #inst.vertices)) := by
  refine sum_calls_le_of_potential cfg o (μ := fun c => (#c.vertices : ℝ) +
      √(#c.edges * #c.vertices)) (fun c => mul_nonneg (hΦ _) (by positivity))
    (fun c _ => mul_le_mul_of_nonneg_right
      (by linarith [hp c.level c.level.pos, hΦ (c.level + 1)]) (by positivity))
    (fun c _ => by
      nlinarith [sum_mass_child_le cfg o c, hp c.level c.level.pos, hΦ (c.level + 1),
        show (0 : ℝ) ≤ #c.vertices + √(#c.edges * #c.vertices) by positivity])
    inst

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): the paper's Claim 3.13
(§3.6, p. 23), in potential form. A level weight `p d ≤ K (3/2)^d` (for instance a polynomial in
`d`) summed against the mass `n_c + √(m_c n_c)` over all calls is at most
`4 K (3/2)^d (n + √(m n))`, for a call at level `d`. -/
theorem sum_calls_mul_mass_le_of_le_three_halves_pow {p : ℕ → ℝ} {K : ℝ}
    (hp : ∀ d, 1 ≤ d → p d ≤ K * (3 / 2) ^ d) (hK : 0 ≤ K) (inst : Instance V E) :
    ((calls cfg o inst).map fun c =>
        p c.level * (#c.vertices + √(#c.edges * #c.vertices))).sum ≤
      4 * K * (3 / 2) ^ (inst.level : ℕ) *
        (#inst.vertices + √(#inst.edges * #inst.vertices)) := by
  refine sum_calls_mul_mass_le cfg o (Φ := fun d => 4 * K * (3 / 2) ^ d) (fun d => by positivity)
    (fun d hd => by
      rw [pow_succ]
      nlinarith [hp d hd, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) d])
    inst

end Sums

/-- A power of `d` grows slower than `(3/2)^d`. -/
private theorem exists_pow_le_mul_three_halves_pow (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, (d : ℝ) ^ N ≤ K * (3 / 2) ^ d := by
  obtain ⟨K, hK⟩ := (tendsto_pow_const_div_const_pow_of_one_lt N
    (by norm_num : (1 : ℝ) < 3 / 2)).bddAbove_range
  exact ⟨K, le_trans (by positivity) (hK ⟨0, rfl⟩), fun d =>
    (div_le_iff₀ (by positivity)).1 (hK ⟨d, rfl⟩)⟩

/-! ### The comparisons of a call -/

section Cost

variable (cfg : Config V E) (o : {ι : Type} → LEQuery E ι → ι)

/-- The comparisons of the preference estimator over the rounds of the call on `inst` (line 10;
§3.5, p. 22). -/
@[expose] noncomputable def estCost (inst : Instance V E) : ℕ :=
  ∑ i ∈ range (levelT cfg.γ inst.level ^ 2),
    (cfg.est inst (snapshot cfg o inst i).state (acting cfg inst i)).countQueries o

/-- The inputs of the exact minimum spanning forest calls made by the call on `inst` itself, in
order: in round `i`, the input `F ∪ F' ∪ R''` of line 19 and, when `i` ends a block, the input
`F ∪ D` of line 21. A call without edges makes none (lines 1–2). -/
@[expose] noncomputable def msfInputs (inst : Instance V E) : List (Finset E) :=
  if inst.edges = ∅ then [] else
    (List.range (levelT cfg.γ inst.level ^ 2)).flatMap fun i =>
      roundInput cfg o inst i :: if (i + 1) % levelT cfg.γ inst.level = 0 then
        [(afterRound cfg o inst i).state.forest ∪ (batchResult cfg o inst i).declared] else []

/-- The comparisons of round `i`: the estimator, the child call, the exact call of line 19 and,
when `i` ends a block, the batch and the recomputation of the first invalid levels. -/
private theorem countQueries_roundStep (inst : Instance V E) (i : ℕ) :
    (roundStep cfg (childCall cfg inst) inst i (snapshot cfg o inst i)).countQueries o =
      (cfg.est inst (snapshot cfg o inst i).state (acting cfg inst i)).countQueries o +
      (childCall cfg inst (child cfg o inst i)).countQueries o +
      (cfg.msfSub inst.ends (roundInput cfg o inst i)).countQueries o +
      if (i + 1) % levelT cfg.γ inst.level = 0 then
        (batch (fun e => admissibilityTest (inst.record e) e) (cfg.msfSub inst.ends)
          (levelR cfg.γ inst.level) (afterRound cfg o inst i).state
          (afterRound cfg o inst i).batch).countQueries o +
        (FreeM.tabulateList (fun e => findInvalid e (inst.record e))
          (batchResult cfg o inst i).rejected.toList).countQueries o
      else 0 := by
  simp only [roundStep, FreeM.countQueries_bind, FreeM.countQueries_ite, FreeM.countQueries_pure,
    blockEnd, add_assoc]
  rfl

private theorem countQueries_runRounds (inst : Instance V E) (j : ℕ) :
    (runRounds cfg (childCall cfg inst) inst j).countQueries o =
      ∑ i ∈ range j,
        (roundStep cfg (childCall cfg inst) inst i (snapshot cfg o inst i)).countQueries o := by
  induction j with
  | zero => simp [runRounds]
  | succ j ih =>
    rw [sum_range_succ, ← ih]
    simp only [runRounds, FreeM.countQueries_bind]
    rfl

/-- The comparisons of a call with an edge are those of its `t²` rounds. -/
private theorem countQueries_certificate (inst : Instance V E) (hS : inst.edges ≠ ∅) :
    (certificate cfg inst).countQueries o = ∑ i ∈ range (levelT cfg.γ inst.level ^ 2),
      (roundStep cfg (childCall cfg inst) inst i (snapshot cfg o inst i)).countQueries o := by
  rw [certificate_eq]
  simp only [hS, ↓reduceIte, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
    countQueries_runRounds]

/-- Every record has one entry of at most two spokes per preceding level, for every edge (not
only the edges of the call, as in `Cslib.Query.Certificate.Instance.WellFormed`):
`Cslib.Query.Certificate.countQueries_batch_le` quantifies its test-cost bounds over all edges. -/
private def RecordShape (inst : Instance V E) : Prop :=
  ∀ e, (inst.record e).length + 1 = inst.level ∧ ∀ P ∈ inst.record e, #P ≤ 2

omit [DecidableEq V] [DecidableEq E] in
private theorem recordShape_root (X : Finset V) (ends : E → Sym2 V) (S : Finset E) :
    RecordShape (Instance.root X ends S) := fun e => by simp

private theorem recordShape_child {inst : Instance V E} (h : RecordShape inst) (i : ℕ) :
    RecordShape (child cfg o inst i) := fun e =>
  ⟨by simp [record_child, level_child, ← (h e).1], fun P hP => by
    simp only [record_child, List.mem_append, List.mem_singleton] at hP
    exact hP.elim ((h e).2 P) fun hP => hP ▸ card_spokes_le _ e⟩

/-- The comparison overhead of processing the batch at the end of block-ending round `i`:
`408 |B| + n` plus at most `2 (d - 1)` comparisons per successful admissibility test. -/
private noncomputable def blockCost (c : Instance V E) (i : ℕ) : ℝ :=
  408 * #(afterRound cfg o c i).batch + #c.vertices +
    ((2 * ((c.level : ℕ) - 1) : ℕ) : ℝ) * ((levelR cfg.γ c.level : ℝ) ^ 2 *
      √(8 * #c.vertices * #(afterRound cfg o c i).batch))

end Cost

/-! ### Failed tests -/

section Failed

variable {W : Type} [LinearOrder W] (cfg : Config V E) (w : E → W)

/-- The comparisons charged to an edge rejected in a call: its failed test and the recomputation
of its first invalid level, at most `2 (k + 1)` each when its first invalid index is `k` (p. 24).
-/
private def failCost (inst : Instance V E) (e : E) : ℕ :=
  4 * ((firstInvalid w (inst.record e) e).getD 0 + 1)

/-- The failure costs of round `i`: the edges rejected by the child call and, at a block end, by
the batch. -/
private noncomputable def roundFailCost (inst : Instance V E) (i : ℕ) : ℕ :=
  ∑ e ∈ (childResult cfg (LEQuery.keyOracle w) inst i).rejected,
      failCost w (child cfg (LEQuery.keyOracle w) inst i) e +
    if (i + 1) % levelT cfg.γ inst.level = 0 then
      ∑ e ∈ (batchResult cfg (LEQuery.keyOracle w) inst i).rejected, failCost w inst e
    else 0

variable {cfg w}

/-- An edge absorbed in round `i` (an edge of `R''`) is charged `4 d` in the child, for the level
`d` of the call. -/
private theorem failCost_child_of_mem_absorbed (hw : Function.Injective w)
    (hmsf : cfg.ExactMsf w) {inst : Instance V E} (hwf : inst.WellFormed) {i : ℕ} {e : E}
    (he : e ∈ absorbed cfg (LEQuery.keyOracle w) inst i) :
    failCost w (child cfg (LEQuery.keyOracle w) inst i) e = 4 * inst.level := by
  have ⟨hr, hlen⟩ := mem_filter.1 he
  have hc := sound_childResult hw hmsf hwf i
  have hinv := hc.firstInvalid_rejected e hr
  rw [hlen, hwf.length_record e (child_edges_subset (hc.rejected_subset hr))] at hinv
  rw [failCost, hinv, Option.getD_some, Nat.sub_add_cancel inst.level.pos]

/-- A rejected edge of the child that is not absorbed is charged the same in the call. -/
private theorem failCost_child_of_notMem_absorbed (hw : Function.Injective w)
    (hmsf : cfg.ExactMsf w) {inst : Instance V E} (hwf : inst.WellFormed) {i : ℕ} {e : E}
    (hr : e ∈ (childResult cfg (LEQuery.keyOracle w) inst i).rejected)
    (he : e ∉ absorbed cfg (LEQuery.keyOracle w) inst i) :
    failCost w (child cfg (LEQuery.keyOracle w) inst i) e = failCost w inst e := by
  have hinv := (sound_childResult hw hmsf hwf i).firstInvalid_rejected e hr
  rw [record_child] at hinv
  have hfi := firstInvalid_of_append_eq_some hinv fun h => he (mem_filter.2 ⟨hr, h⟩)
  rw [failCost, failCost, record_child, hinv, hfi]

/-- **The comparisons at the end of a block** (lines 20–21), by
`Cslib.Query.Certificate.countQueries_batch_le` with the test costs of the record scans:
`408 |B| + n` comparisons, at most `2 (d - 1)` per successful test, `failCost` per rejected edge
for its failed test and the recomputation of its first invalid level, and the exact call. -/
private theorem countQueries_blockEnd_le (hw : Function.Injective w) {inst : Instance V E}
    (hrs : RecordShape inst) (i : ℕ) :
    (((batch (fun e => admissibilityTest (inst.record e) e) (cfg.msfSub inst.ends)
          (levelR cfg.γ inst.level) (afterRound cfg (LEQuery.keyOracle w) inst i).state
          (afterRound cfg (LEQuery.keyOracle w) inst i).batch).countQueries
            (LEQuery.keyOracle w) +
        (FreeM.tabulateList (fun e => findInvalid e (inst.record e))
          (batchResult cfg (LEQuery.keyOracle w) inst i).rejected.toList
          ).countQueries (LEQuery.keyOracle w) : ℕ) : ℝ) ≤
      blockCost cfg (LEQuery.keyOracle w) inst i +
        (cfg.msfSub inst.ends ((afterRound cfg (LEQuery.keyOracle w) inst i).state.forest ∪
          (batchResult cfg (LEQuery.keyOracle w) inst i).declared)).countQueries
            (LEQuery.keyOracle w) +
        ∑ e ∈ (batchResult cfg (LEQuery.keyOracle w) inst i).rejected, (failCost w inst e : ℝ) := by
  have htest : ∀ e, (admissibilityTest (inst.record e) e).eval (LEQuery.keyOracle w) =
      decide (Admissible w (inst.record e) e) := fun e => eval_admissibilityTest w _ e
  have hfi : ∀ e, ¬Admissible w (inst.record e) e →
      firstInvalid w (inst.record e) e = some ((firstInvalid w (inst.record e) e).getD 0) :=
    fun e he => match h : firstInvalid w (inst.record e) e with
      | none => absurd (firstInvalid_eq_none_iff.1 h) he
      | some _ => rfl
  have hb := countQueries_batch_le (msfSub := cfg.msfSub inst.ends) (r := levelR cfg.γ inst.level)
    (cs := 2 * (inst.level - 1)) (st := (afterRound cfg (LEQuery.keyOracle w) inst i).state)
    (B := (afterRound cfg (LEQuery.keyOracle w) inst i).batch) hw htest
    (fun e _ => countQueries_admissibilityTest _ _ _ ▸
      (countQueries_findInvalid_le _ e (hrs e).2).trans (by have := (hrs e).1; omega))
    (fun e he => countQueries_admissibilityTest _ _ _ ▸
      countQueries_findInvalid_le_of_eq_some w e (hrs e).2 (hfi e he))
  have hinv : (FreeM.tabulateList (fun e => findInvalid e (inst.record e))
      (batchResult cfg (LEQuery.keyOracle w) inst i).rejected.toList).countQueries
        (LEQuery.keyOracle w) ≤
      ∑ e ∈ (batchResult cfg (LEQuery.keyOracle w) inst i).rejected,
        2 * ((firstInvalid w (inst.record e) e).getD 0 + 1) := by
    rw [FreeM.countQueries_eq_cost_one, FreeM.cost_tabulateList]
    simp only [← FreeM.countQueries_eq_cost_one, Finset.sum_map_toList]
    exact sum_le_sum fun e he => countQueries_findInvalid_le_of_eq_some w e (hrs e).2
      (hfi e (not_adm_of_mem_rejected_batch hw htest he))
  simp only [vertices_afterRound, blockCost, failCost, batchResult, Nat.cast_mul, Nat.cast_ofNat,
    ← mul_sum] at hb hinv ⊢
  cast_linarith [hb, hinv]

/-- **The failed tests of a call, by a potential on its rejected edges.** Over the first `j`
rounds, the failure costs of the edges rejected by the children and by the batches are the cost
`4 d` of each absorbed edge plus the failure costs of the rejected edges of the call so far:
an edge rejected below and not absorbed keeps its first invalid index. Along the way, the batch
and the rejected edges are disjoint edges that acted before round `j`. -/
private theorem failCost_snapshot (hw : Function.Injective w) (hmsf : cfg.ExactMsf w)
    {inst : Instance V E} (hwf : inst.WellFormed) (j : ℕ) :
    ∑ i ∈ range j, roundFailCost cfg w inst i =
      ∑ i ∈ range j, 4 * inst.level * #(absorbed cfg (LEQuery.keyOracle w) inst i) +
        ∑ e ∈ (snapshot cfg (LEQuery.keyOracle w) inst j).rejected, failCost w inst e ∧
    Disjoint (snapshot cfg (LEQuery.keyOracle w) inst j).batch
      (snapshot cfg (LEQuery.keyOracle w) inst j).rejected ∧
    (snapshot cfg (LEQuery.keyOracle w) inst j).batch ⊆
      {e ∈ inst.edges | (cfg.sched inst e : ℕ) < j} ∧
    (snapshot cfg (LEQuery.keyOracle w) inst j).rejected ⊆
      {e ∈ inst.edges | (cfg.sched inst e : ℕ) < j} := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hEq, hD, hB, hR⟩ := ih
    let o : {ι : Type} → LEQuery _ ι → ι := LEQuery.keyOracle w
    have hc := sound_childResult hw hmsf hwf j
    have hRc : (childResult cfg o inst j).rejected ⊆ acting cfg inst j :=
      hc.rejected_subset.trans (edges_child cfg o inst j ▸ filter_subset _ _)
    have hfa : finds cfg o inst j ⊆ acting cfg inst j := filter_subset _ _
    have hfc : Disjoint (finds cfg o inst j) (childResult cfg o inst j).rejected :=
      disjoint_left.2 fun e hf hr => by
        have h2 := (mem_filter.1 (edges_child cfg o inst j ▸ hc.rejected_subset hr)).2
        exact Action.noConfusion ((mem_filter.1 hf).2.symm.trans h2)
    have hdis : Disjoint (acting cfg inst j) {e ∈ inst.edges | (cfg.sched inst e : ℕ) < j} :=
      disjoint_left.2 fun e he he' => (mem_filter.1 he').2.ne (mem_filter.1 he).2
    have hact : acting cfg inst j ⊆ {e ∈ inst.edges | (cfg.sched inst e : ℕ) < j + 1} :=
      fun _ he => mem_filter.2 ⟨(mem_filter.1 he).1, Nat.lt_succ_of_le (mem_filter.1 he).2.le⟩
    have hmono : {e ∈ inst.edges | (cfg.sched inst e : ℕ) < j} ⊆
        {e ∈ inst.edges | (cfg.sched inst e : ℕ) < j + 1} :=
      fun _ he => mem_filter.2 ⟨(mem_filter.1 he).1, Nat.lt_succ_of_lt (mem_filter.1 he).2⟩
    set a := afterRound cfg o inst j
    set A := absorbed cfg o inst j
    have hsplit : ∑ e ∈ (childResult cfg o inst j).rejected, failCost w (child cfg o inst j) e =
        4 * inst.level * #A + ∑ e ∈ (childResult cfg o inst j).rejected \ A, failCost w inst e := by
      rw [← sum_sdiff (show A ⊆ (childResult cfg o inst j).rejected from filter_subset _ _),
        add_comm, sum_congr rfl fun _ he => failCost_child_of_mem_absorbed hw hmsf hwf he,
        sum_congr rfl fun _ he => failCost_child_of_notMem_absorbed hw hmsf hwf
          (mem_sdiff.1 he).1 (mem_sdiff.1 he).2, sum_const, smul_eq_mul, mul_comm]
    have haRsum :=
      sum_union (f := failCost w inst) (hdis.mono (sdiff_subset (t := A).trans hRc) hR).symm
    have haD : Disjoint a.batch a.rejected := by
      simp only [a, afterRound, disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hD, hdis.mono hfa hR⟩,
        ⟨(hdis.mono hRc hB).symm.mono_right sdiff_subset, hfc.mono_right sdiff_subset⟩⟩
    have haBs := union_subset (hB.trans hmono) (hfa.trans hact)
    have haRs := union_subset (hR.trans hmono) ((sdiff_subset (t := A).trans hRc).trans hact)
    rw [sum_range_succ, sum_range_succ, hEq, roundFailCost, hsplit]
    by_cases hbe : (j + 1) % levelT cfg.γ inst.level = 0 <;>
      simp only [snapshot_succ, hbe, ↓reduceIte, eval_blockEnd]
    · have hrej : (batchResult cfg o inst j).rejected ⊆ a.batch :=
        rejected_subset_batch hw (fun e => eval_admissibilityTest w _ e)
      simp only [batchResult] at hrej ⊢
      rw [sum_union (haD.mono_left hrej).symm]
      dsimp only [a, afterRound]
      rw [haRsum]
      exact ⟨by ring, disjoint_empty_left _, empty_subset _, union_subset haRs (hrej.trans haBs)⟩
    · dsimp only [a, afterRound] at haD ⊢
      rw [haRsum]
      exact ⟨by ring, haD, haBs, haRs⟩

end Failed

/-- **Each edge enters at most one batch** of a call: the batches processed at the ends of the
blocks of the first `j` rounds, and the current batch, have at most as many edges as the rounds
sent to them. -/
private theorem sum_card_batch_le (cfg : Config V E) (o : {ι : Type} → LEQuery E ι → ι)
    (inst : Instance V E) (j : ℕ) :
    ∑ i ∈ range j, (if (i + 1) % levelT cfg.γ inst.level = 0 then
        #(afterRound cfg o inst i).batch else 0) + #(snapshot cfg o inst j).batch ≤
      ∑ i ∈ range j, #(finds cfg o inst i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ha : #(afterRound cfg o inst j).batch ≤
        #(snapshot cfg o inst j).batch + #(finds cfg o inst j) := card_union_le _ _
    rw [sum_range_succ, sum_range_succ]
    by_cases hbe : (j + 1) % levelT cfg.γ inst.level = 0 <;>
      simp only [snapshot_succ, hbe, ↓reduceIte, eval_blockEnd, card_empty] <;> omega

/-! ### The comparisons of the recursion -/

section Recursion

variable (cfg : Config V E) (o : {ι : Type} → LEQuery E ι → ι)

/-- The bound of §3.6 (p. 24) on the comparisons of a call outside its child calls and its exact
minimum spanning forest calls: the estimator; `4 d` for each edge absorbed in a round (its failed
test and the recomputation of its first invalid level, charged to the level where its first
invalid projection was made); and at the end of each block, `408 |B| + n` comparisons and at most
`2 (d - 1)` comparisons for each of at most `r² √(8 n |B|)` successful tests. -/
private noncomputable def outsideBound (c : Instance V E) : ℝ :=
  if c.edges = ∅ then 0 else
    estCost cfg o c + ∑ i ∈ range (levelT cfg.γ c.level ^ 2),
      (((4 * c.level * #(absorbed cfg o c i) : ℕ) : ℝ) +
        if (i + 1) % levelT cfg.γ c.level = 0 then blockCost cfg o c i else 0)

/-- The comparisons of the exact minimum spanning forest calls made by a call itself. -/
private noncomputable def msfCost (c : Instance V E) : ℝ :=
  ((msfInputs cfg o c).map fun S => ((cfg.msfSub c.ends S).countQueries o : ℝ)).sum

/-- A sum over the exact calls of a call with an edge is a sum over its rounds. -/
private theorem sum_map_msfInputs {M : Type*} [AddCommMonoid M] (f : Finset E → M)
    (c : Instance V E) (hS : c.edges ≠ ∅) :
    ((msfInputs cfg o c).map f).sum = ∑ i ∈ range (levelT cfg.γ c.level ^ 2),
      (f (roundInput cfg o c i) +
        if (i + 1) % levelT cfg.γ c.level = 0 then
          f ((afterRound cfg o c i).state.forest ∪ (batchResult cfg o c i).declared)
        else 0) := by
  rw [msfInputs]
  simp only [hS, ↓reduceIte, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
    Finset.sum_eq_multiset_sum, Finset.range_val]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  split_ifs with h <;> simp [h]

variable {W : Type} [LinearOrder W] {cfg} {w : E → W}

/-- **The comparisons of a call**, by induction on the recursion: at most the bound outside the
calls and the exact calls, summed over all the calls of the recursion, plus the failure costs of
the edges the call rejects (paid by the call that absorbs them). -/
private theorem countQueries_certificate_le_aux (hw : Function.Injective w)
    (hmsf : cfg.ExactMsf w) (inst : Instance V E) (hwf : inst.WellFormed)
    (hrs : RecordShape inst) :
    ((certificate cfg inst).countQueries (LEQuery.keyOracle w) : ℝ) ≤
      ((calls cfg (LEQuery.keyOracle w) inst).map fun c =>
        outsideBound cfg (LEQuery.keyOracle w) c + msfCost cfg (LEQuery.keyOracle w) c).sum +
      ∑ e ∈ ((certificate cfg inst).eval (LEQuery.keyOracle w)).rejected,
        (failCost w inst e : ℝ) := by
  induction hn : #inst.vertices using Nat.strong_induction_on generalizing inst with | _ n ih =>
  subst hn
  by_cases hS : inst.edges = ∅
  · rw [certificate_eq, calls_eq]
    simp [hS, outsideBound, msfCost, msfInputs]
  have hX := hwf.vertices_nonempty (ne_empty_iff_nonempty.1 hS).choose_spec
  let o : {ι : Type} → LEQuery _ ι → ι := LEQuery.keyOracle w
  set F : Instance V E → ℝ := fun c => outsideBound cfg o c + msfCost cfg o c
  have hsum : ((certificate cfg inst).countQueries o : ℝ) ≤
      ∑ i ∈ range (levelT cfg.γ inst.level ^ 2),
        ((cfg.est inst (snapshot cfg o inst i).state (acting cfg inst i)).countQueries o +
          (((calls cfg o (child cfg o inst i)).map F).sum +
            (((cfg.msfSub inst.ends (roundInput cfg o inst i)).countQueries o : ℝ) +
            if (i + 1) % levelT cfg.γ inst.level = 0 then
              ((cfg.msfSub inst.ends ((afterRound cfg o inst i).state.forest ∪
                (batchResult cfg o inst i).declared)).countQueries o : ℝ) else 0)) +
          (if (i + 1) % levelT cfg.γ inst.level = 0 then blockCost cfg o inst i else 0) +
          (roundFailCost cfg w inst i : ℝ)) := by
    rw [countQueries_certificate cfg o inst hS, Nat.cast_sum]
    refine sum_le_sum fun i hi => ?_
    have hiT := mem_range.1 hi
    have hih := ih _ (card_child_vertices_lt cfg o inst hX hiT) _
      (wellFormed_child hw hmsf hwf i) (recordShape_child cfg o hrs i) rfl
    rw [show (certificate cfg (child cfg o inst i)).eval o = childResult cfg o inst i by
      rw [childResult, childCall_child cfg o inst hX hiT]] at hih
    rw [countQueries_roundStep, childCall_child cfg o inst hX hiT]
    have hb := countQueries_blockEnd_le (cfg := cfg) hw hrs i
    by_cases hbe : (i + 1) % levelT cfg.γ inst.level = 0 <;>
      simp only [roundFailCost, hbe, ↓reduceIte] at * <;> cast_linarith [hih, hb]
  have hpot : ∑ i ∈ range (levelT cfg.γ inst.level ^ 2), (roundFailCost cfg w inst i : ℝ) =
      ∑ i ∈ range (levelT cfg.γ inst.level ^ 2),
        ((4 * inst.level * #(absorbed cfg o inst i) : ℕ) : ℝ) +
        ∑ e ∈ ((certificate cfg inst).eval o).rejected, (failCost w inst e : ℝ) := by
    rw [eval_certificate]
    simp only [hS, ↓reduceIte]
    exact_mod_cast (failCost_snapshot hw hmsf hwf (levelT cfg.γ inst.level ^ 2)).1
  rw [sum_map_calls cfg o F inst hX hS]
  simp only [F, outsideBound, hS, ↓reduceIte, msfCost, sum_map_msfInputs cfg o _ inst hS,
    estCost, sum_add_distrib] at hsum ⊢
  cast_linarith [hsum, hpot]

/-- **The absorbed edges of a call have errors in it** (Lemma 3.7, second claim, p. 18), and the
sets `R''` of its rounds are disjoint: `∑_i |R''_i| ≤ |errors|`. -/
private theorem sum_card_absorbed_le_card_errors (hw : Function.Injective w) (hmsf : cfg.ExactMsf w)
    {inst : Instance V E} (hwf : inst.WellFormed) :
    ∑ i ∈ range (levelT cfg.γ inst.level ^ 2), #(absorbed cfg (LEQuery.keyOracle w) inst i) ≤
      #(errors cfg w inst) := by
  rw [← card_biUnion ((pairwiseDisjoint_acting inst _).mono fun i =>
    absorbed_subset_acting hw hmsf hwf i)]
  refine card_le_card fun e he => ?_
  obtain ⟨i, -, hei⟩ := mem_biUnion.1 he
  exact mem_errors.2 ⟨(mem_filter.1 (absorbed_subset_acting hw hmsf hwf i hei)).1,
    hasError_of_mem_absorbed hw hmsf hwf hei⟩

/-- The bound outside the calls, per call (§3.6, p. 24): the estimator, `4 d` per error, `408`
per edge sent to a batch, and per round at most `n` comparisons and `2 d r² √(8 n m)` for the
successful tests. -/
private theorem outsideBound_le (hw : Function.Injective w) (hmsf : cfg.ExactMsf w)
    {c : Instance V E} (hwf : c.WellFormed) (hS : c.edges ≠ ∅) :
    outsideBound cfg (LEQuery.keyOracle w) c ≤ estCost cfg (LEQuery.keyOracle w) c +
      4 * (c.level : ℕ) * #(errors cfg w c) +
      408 * ∑ i ∈ range (levelT cfg.γ c.level ^ 2), (#(finds cfg (LEQuery.keyOracle w) c i) : ℝ) +
      ((levelT cfg.γ c.level ^ 2 : ℕ) : ℝ) * (#c.vertices + 2 * (c.level : ℕ) *
        ((levelR cfg.γ c.level : ℝ) ^ 2 * √(8 * #c.vertices * #c.edges))) := by
  let o : {ι : Type} → LEQuery _ ι → ι := LEQuery.keyOracle w
  set T := range (levelT cfg.γ c.level ^ 2)
  have hB' : ∑ i ∈ T, (if (i + 1) % levelT cfg.γ c.level = 0 then
      (#(afterRound cfg o c i).batch : ℝ) else 0) ≤
      ∑ i ∈ T, (#(finds cfg o c i) : ℝ) := by
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using (Nat.cast_le (α := ℝ)).2
      (Nat.le_of_add_right_le (sum_card_batch_le cfg o c (levelT cfg.γ c.level ^ 2)))
  have hround : ∑ i ∈ T, (if (i + 1) % levelT cfg.γ c.level = 0 then blockCost cfg o c i else 0) ≤
      408 * ∑ i ∈ T, (if (i + 1) % levelT cfg.γ c.level = 0 then
        (#(afterRound cfg o c i).batch : ℝ) else 0) +
      ((levelT cfg.γ c.level ^ 2 : ℕ) : ℝ) * (#c.vertices + 2 * (c.level : ℕ) *
        ((levelR cfg.γ c.level : ℝ) ^ 2 * √(8 * #c.vertices * #c.edges))) := by
    rw [mul_sum, ← nsmul_eq_mul, ← card_range (n := levelT cfg.γ c.level ^ 2), ← sum_const,
      ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · have hd : ((2 * ((c.level : ℕ) - 1) : ℕ) : ℝ) ≤ 2 * (c.level : ℕ) := by
        exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
      have hBm : (#(afterRound cfg o c i).batch : ℝ) ≤ #c.edges := by
        exact_mod_cast card_le_card (invariant_afterRound hw hmsf hwf i).batch_subset
      rw [blockCost, add_assoc]
      gcongr
    · rw [mul_zero, zero_add]
      positivity
  simp only [outsideBound, hS, ↓reduceIte, sum_add_distrib, Nat.cast_mul, ← mul_sum]
  cast_nlinarith [sum_card_absorbed_le_card_errors hw hmsf hwf, hB', hround]

/-- **The inputs of a call's exact calls** (§3.6, p. 24): over its rounds, at most `2 (n - 1)`
forest edges and the absorbed edges per round, and `(n - 1) + r² n` per block. -/
private theorem sum_card_msfInputs_le (hw : Function.Injective w) (hmsf : cfg.ExactMsf w)
    {c : Instance V E} (hwf : c.WellFormed) :
    ((msfInputs cfg (LEQuery.keyOracle w) c).map fun S => (#S : ℝ)).sum ≤
      ∑ i ∈ range (levelT cfg.γ c.level ^ 2), (#(absorbed cfg (LEQuery.keyOracle w) c i) : ℝ) +
      ((levelT cfg.γ c.level ^ 2 : ℕ) : ℝ) * ((3 + (levelR cfg.γ c.level : ℝ) ^ 2) *
        #c.vertices) := by
  by_cases hS : c.edges = ∅
  · simp only [msfInputs, hS, ↓reduceIte, List.map_nil, List.sum_nil]
    exact add_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  rw [sum_map_msfInputs cfg _ _ c hS]
  set T := range (levelT cfg.γ c.level ^ 2)
  rw [← nsmul_eq_mul, ← card_range (n := levelT cfg.γ c.level ^ 2), ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split <;> cast_nlinarith [card_roundInput_le hw hmsf hwf i, card_blockInput_le hw hmsf hwf i,
    Nat.sub_le #c.vertices 1]

/-- **Every exact call works on edges of the call**, hence of the root. -/
theorem subset_edges_of_mem_msfInputs (hw : Function.Injective w) (hmsf : cfg.ExactMsf w)
    {c : Instance V E} (hwf : c.WellFormed) {S : Finset E}
    (hS : S ∈ msfInputs cfg (LEQuery.keyOracle w) c) : S ⊆ c.edges := by
  simp only [msfInputs] at hS
  split at hS
  · cases hS
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hS
  have hc := sound_childResult hw hmsf hwf i
  rcases List.mem_cons.1 hi with rfl | hi
  · exact union_subset (union_subset (invariant_snapshot hw hmsf hwf i).forest_subset
      (hc.forest_subset.trans child_edges_subset))
      ((filter_subset _ _).trans (hc.rejected_subset.trans child_edges_subset))
  · split at hi
    · have ha := invariant_afterRound hw hmsf hwf i
      exact (List.mem_singleton.1 hi).symm ▸ union_subset ha.forest_subset
        ((declared_subset_batch hw (fun e => eval_admissibilityTest w _ e)).trans ha.batch_subset)
    · cases hi

end Recursion

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): each edge enters at
most one batch in the whole recursion ("Bounding the number of comparisons", §3.6, p. 24). The edges
sent to batches, over all calls, number at most the edges of the root call. -/
private theorem sum_calls_sum_card_finds_le (cfg : Config V E) (o : {ι : Type} → LEQuery E ι → ι)
    (inst : Instance V E) :
    ((calls cfg o inst).map fun c =>
      ∑ i ∈ range (levelT cfg.γ c.level ^ 2), (#(finds cfg o c i) : ℝ)).sum ≤ #inst.edges := by
  simpa using sum_calls_le_of_potential cfg o (Φ := fun _ => 1) (μ := fun c => (#c.edges : ℝ))
    (g := fun c => ∑ i ∈ range (levelT cfg.γ c.level ^ 2), (#(finds cfg o c i) : ℝ))
    (fun _ => by simp)
    (fun c hc => by
      have hem : ∀ i, finds cfg o c i = ∅ := fun i => eq_empty_of_forall_notMem fun e he => by
        simpa [hc] using (mem_filter.1 (mem_filter.1 he).1).1
      simp [hem, hc])
    (fun c _ => by
      simp only [one_mul, ← sum_add_distrib]
      exact_mod_cast (sum_card_finds_add_card_child_edges cfg o c).le)
    inst

/-! ### The level polynomials -/

/-- Claim 3.13 applied to the level polynomials `t² (a + b d + c d r²) ≤ ((a + b) γ² + 64 c γ⁸) d²⁵`
over the calls of a root instance. -/
private theorem sum_calls_poly_mul_mass_le (cfg : Config V E) (o : {ι : Type} → LEQuery E ι → ι)
    (X : Finset V) (ends : E → Sym2 V) (S : Finset E) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ d : ℕ, (d : ℝ) ^ 25 ≤ K * (3 / 2) ^ d) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    ((calls cfg o (Instance.root X ends S)).map fun inst =>
        (levelT cfg.γ inst.level : ℝ) ^ 2 * (a + b * (inst.level : ℕ) +
          c * (inst.level : ℕ) * (levelR cfg.γ inst.level : ℝ) ^ 2) *
          (#inst.vertices + √(#inst.edges * #inst.vertices))).sum ≤
      6 * (((a + b) * cfg.γ ^ 2 + 64 * c * cfg.γ ^ 8) * K) * (#X + √(#S * #X)) := by
  set C : ℝ := (a + b) * cfg.γ ^ 2 + 64 * c * cfg.γ ^ 8
  have h := sum_calls_mul_mass_le_of_le_three_halves_pow cfg o (K := C * K) (fun d hd => by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : (levelT cfg.γ d : ℝ) ^ 2 * (a + b * d + c * d * (levelR cfg.γ d : ℝ) ^ 2) ≤
          C * (d : ℝ) ^ 25 := by
        have h6 : (d : ℝ) ^ 6 ≤ (d : ℝ) ^ 25 := pow_le_pow_right₀ hd' (by norm_num)
        have h7 : (d : ℝ) ^ 7 ≤ (d : ℝ) ^ 25 := pow_le_pow_right₀ hd' (by norm_num)
        simp only [levelR, levelT, C]
        cast_nlinarith [mul_nonneg ha (sq_nonneg (cfg.γ : ℝ)),
          mul_nonneg hb (sq_nonneg (cfg.γ : ℝ))]
      exact h1.trans (mul_assoc C K _ ▸ mul_le_mul_of_nonneg_left (hK d) (by positivity)))
    (by positivity) (Instance.root X ends S)
  simp only [Instance.root_level, PNat.one_coe, pow_one, Instance.root_edges,
    Instance.root_vertices] at h
  exact h.trans_eq (by ring)

/-- The level weights `a d^k / t` (`k ≤ 1`) summed against the edges of every call of a root
instance are at most `2 a m / γ` (`k = 0` for errors, `k = 1` for failed tests). -/
private theorem sum_calls_div_levelT_le (cfg : Config V E) (o : {ι : Type} → LEQuery E ι → ι)
    (X : Finset V) (ends : E → Sym2 V) (S : Finset E) (a : ℝ) (ha : 0 ≤ a) (k : ℕ) (hk : k ≤ 1) :
    ((calls cfg o (Instance.root X ends S)).map fun c =>
        a * ((c.level : ℕ) : ℝ) ^ k / levelT cfg.γ c.level * #c.edges).sum ≤
      2 * a * #S / cfg.γ := by
  have h := sum_calls_mul_card_edges_le cfg o (q := fun d => a * (d : ℝ) ^ k / levelT cfg.γ d)
    (Φ := fun d => 2 * a / (cfg.γ * (d : ℝ))) (fun d => by positivity) (fun d hd => by
      rcases Nat.eq_zero_or_pos cfg.γ with hγ | hγ
      · simp [levelT, hγ]
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hdk : (d : ℝ) ^ k ≤ d := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl <;> simp [hd']
      simp only [levelT, Nat.cast_mul, Nat.cast_pow]
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have : (0 : ℝ) ≤ a * cfg.γ ^ 2 * d ^ 2 * (d - 1) := by
        have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
        positivity
      nlinarith [mul_nonneg (mul_nonneg ha (by positivity : (0 : ℝ) ≤ cfg.γ * (d + 1)))
        (by positivity : (0 : ℝ) ≤ cfg.γ * d)])
    (Instance.root X ends S)
  simp only [Instance.root_level, PNat.one_coe, Nat.cast_one, mul_one, Instance.root_edges] at h
  exact h.trans_eq (by ring)

/-! ### Lemma 3.1 -/

section Lemma31

variable {W : Type} [LinearOrder W]

/-- **Hypothesis (i)**, the error bound of each call (§3.6, p. 23, from Lemmas 3.10 and 3.11 and
§3.5): every call `c` of the recursion rooted at `inst` has at most
`A t_c² √(m_c n_c) + 4 m_c / t_c` edges with an error (`Cslib.Query.Certificate.errors`), where
`t_c = γ d_c³`. It is a property of the schedule and the estimator of `cfg`; it holds with
`A = 11` for the schedule of Lemma 3.11 and the estimator of §3.5
(`Cslib.Query.Certificate.errorBound_derandomized`). -/
@[expose] def ErrorBound (cfg : Config V E) (w : E → W) (inst : Instance V E) (A : ℝ) : Prop :=
  ∀ c ∈ calls cfg (LEQuery.keyOracle w) inst,
    (#(errors cfg w c) : ℝ) ≤ A * (levelT cfg.γ c.level : ℝ) ^ 2 * √(#c.edges * #c.vertices) +
      4 * #c.edges / levelT cfg.γ c.level

/-- **Hypothesis (ii)**, the cost of the estimator (§3.5, p. 22): every call `c` with an edge of
the recursion rooted at `inst` spends at most `B (t_c² n_c + t_c² √(m_c n_c))` comparisons in its
estimator (`Cslib.Query.Certificate.estCost`). It is a property of the estimator of `cfg`; it
holds with `B = 49` for the estimator of §3.5 (`Cslib.Query.Certificate.estCostBound_derandomized`).
-/
@[expose] def EstCostBound (cfg : Config V E) (w : E → W) (inst : Instance V E) (B : ℝ) : Prop :=
  ∀ c ∈ calls cfg (LEQuery.keyOracle w) inst, c.edges ≠ ∅ →
    (estCost cfg (LEQuery.keyOracle w) c : ℝ) ≤
      B * ((levelT cfg.γ c.level : ℝ) ^ 2 * #c.vertices +
        (levelT cfg.γ c.level : ℝ) ^ 2 * √(#c.edges * #c.vertices))

/-- `√(8 n m) ≤ 3 √(m n)`. -/
private theorem sqrt_eight_mul_le (n m : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    √(8 * n * m) ≤ 3 * √(m * n) := by
  calc √(8 * n * m) ≤ √(9 * (m * n)) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hn hm])
    _ = 3 * √(m * n) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]

variable {cfg : Config V E} {w : E → W}

/-- The comparisons of a call outside its child calls and exact calls, under hypotheses (i) and
(ii) for the call: a level polynomial times the mass `n + √(m n)`, `408` per edge sent to a
batch, and `16 d m / t` for the failed tests of the edges with an error. -/
private theorem outsideBound_le_of_bounds (hw : Function.Injective w) (hmsf : cfg.ExactMsf w)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {c : Instance V E} (hwf : c.WellFormed)
    (hi : (#(errors cfg w c) : ℝ) ≤ A * (levelT cfg.γ c.level : ℝ) ^ 2 *
      √(#c.edges * #c.vertices) + 4 * #c.edges / levelT cfg.γ c.level)
    (hii : c.edges ≠ ∅ → (estCost cfg (LEQuery.keyOracle w) c : ℝ) ≤
      B * ((levelT cfg.γ c.level : ℝ) ^ 2 * #c.vertices +
        (levelT cfg.γ c.level : ℝ) ^ 2 * √(#c.edges * #c.vertices))) :
    outsideBound cfg (LEQuery.keyOracle w) c ≤
      (levelT cfg.γ c.level : ℝ) ^ 2 * ((B + 1) + 4 * A * (c.level : ℕ) +
        6 * (c.level : ℕ) * (levelR cfg.γ c.level : ℝ) ^ 2) *
          (#c.vertices + √(#c.edges * #c.vertices)) +
      408 * ∑ i ∈ range (levelT cfg.γ c.level ^ 2), (#(finds cfg (LEQuery.keyOracle w) c i) : ℝ) +
      16 * ((c.level : ℕ) : ℝ) ^ 1 / levelT cfg.γ c.level * #c.edges := by
  by_cases hS : c.edges = ∅
  · simp only [outsideBound, hS, ↓reduceIte]
    have : (0 : ℝ) ≤ ∑ i ∈ range (levelT cfg.γ c.level ^ 2),
        (#(finds cfg (LEQuery.keyOracle w) c i) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    positivity
  have h1 := outsideBound_le hw hmsf hwf hS
  have h2 := hii hS
  have h3 := sqrt_eight_mul_le (#c.vertices : ℝ) #c.edges (by positivity) (by positivity)
  simp only [Nat.cast_pow] at h1
  have h4 : (0 : ℝ) ≤ 4 * (c.level : ℕ) := by positivity
  have h5 : (0 : ℝ) ≤ (levelT cfg.γ c.level : ℝ) ^ 2 * (2 * (c.level : ℕ) *
      (levelR cfg.γ c.level : ℝ) ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hi h4, mul_le_mul_of_nonneg_left h3 h5,
    show 4 * ((c.level : ℕ) : ℝ) * (4 * #c.edges / levelT cfg.γ c.level) =
      16 * ((c.level : ℕ) : ℝ) ^ 1 / levelT cfg.γ c.level * #c.edges by ring,
    show (0 : ℝ) ≤ (levelT cfg.γ c.level : ℝ) ^ 2 * √(#c.edges * #c.vertices) by positivity,
    show (0 : ℝ) ≤ (levelT cfg.γ c.level : ℝ) ^ 2 * #c.vertices by positivity,
    show (0 : ℝ) ≤ A * (c.level : ℕ) by positivity]

/-- The inputs of the exact calls of a call and its errors, under hypothesis (i) for the call:
a level polynomial times the mass `n + √(m n)`, `4 m / t`, and the absorbed edges. -/
private theorem sum_card_msfInputs_add_card_errors_le (hw : Function.Injective w)
    (hmsf : cfg.ExactMsf w) {A : ℝ} (hA : 0 ≤ A) {c : Instance V E} (hwf : c.WellFormed)
    (hi : (#(errors cfg w c) : ℝ) ≤ A * (levelT cfg.γ c.level : ℝ) ^ 2 *
      √(#c.edges * #c.vertices) + 4 * #c.edges / levelT cfg.γ c.level) :
    ((msfInputs cfg (LEQuery.keyOracle w) c).map fun S => (#S : ℝ)).sum + #(errors cfg w c) ≤
      ∑ i ∈ range (levelT cfg.γ c.level ^ 2), (#(absorbed cfg (LEQuery.keyOracle w) c i) : ℝ) +
      ((levelT cfg.γ c.level : ℝ) ^ 2 * ((A + 3) + 0 * (c.level : ℕ) +
        1 * (c.level : ℕ) * (levelR cfg.γ c.level : ℝ) ^ 2) *
          (#c.vertices + √(#c.edges * #c.vertices)) +
      4 * ((c.level : ℕ) : ℝ) ^ 0 / levelT cfg.γ c.level * #c.edges) := by
  refine (add_le_add (by simpa only [Nat.cast_pow] using sum_card_msfInputs_le hw hmsf hwf)
    hi).trans ?_
  have : (0 : ℝ) ≤ ((c.level : ℕ) : ℝ) - 1 := by cast_linarith [c.level.pos]
  rw [← sub_nonneg, show _ - _ = 3 * (levelT cfg.γ c.level : ℝ) ^ 2 * √(#c.edges * #c.vertices) +
    (levelT cfg.γ c.level : ℝ) ^ 2 * (c.level : ℕ) * (levelR cfg.γ c.level : ℝ) ^ 2 *
      √(#c.edges * #c.vertices) + (levelT cfg.γ c.level : ℝ) ^ 2 * A * #c.vertices +
    (levelT cfg.γ c.level : ℝ) ^ 2 * (((c.level : ℕ) : ℝ) - 1) * (levelR cfg.γ c.level : ℝ) ^ 2 *
      #c.vertices by ring]
  positivity

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): the paper's Lemma 3.1
(§3.1, p. 13, proved in §3.6, pp. 22–24) for the certificate procedure with any schedule and
estimator satisfying hypotheses (i) (`Cslib.Query.Certificate.ErrorBound`) and (ii)
(`Cslib.Query.Certificate.EstCostBound`). The paper's schedule and estimator are
`Cslib.Query.Certificate.certificate_derandomized_accounting`.

For every `γ` and constants `A, B ≥ 0` there are `C, C'` such that on a root instance with `n`
vertices, `m` edges and `n ≤ 2 m` (no isolated vertices), with injective weights and exact
minimum spanning forest calls:

* `|F| + |U(F)| + ∑ |E_i| ≤ 8 m / γ + C √(m n)`, where `F` is the returned forest, `U(F)` the
  root edges it does not support, and `E_i` ranges over the inputs of the exact calls of all the
  calls of the recursion (`Cslib.Query.Certificate.msfInputs`). The paper has `16 m / γ`; the
  unsupported and the rejected edges are counted together here
  (`Cslib.Query.Certificate.card_unsupported_add_sum_absorbed_le`), which saves a factor `2`.
  Taking `γ ≥ 8 / ε` gives the paper's `ε m + C_ε √(m n)`.
* The comparisons are at most `C' m` plus those of the exact calls.
* Every exact call works on root edges. -/
theorem certificate_root_accounting (γ : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C C' : ℝ, ∀ {V E W : Type} [DecidableEq V] [DecidableEq E] [LinearOrder W]
      (cfg : Config V E) (w : E → W) (X : Finset V) (ends : E → Sym2 V) (S : Finset E),
      cfg.γ = γ → Function.Injective w → cfg.ExactMsf w → (∀ e ∈ S, ∀ v ∈ ends e, v ∈ X) →
      #X ≤ 2 * #S → ErrorBound cfg w (Instance.root X ends S) A →
      EstCostBound cfg w (Instance.root X ends S) B →
      (#((certificate cfg (Instance.root X ends S)).eval (LEQuery.keyOracle w)).forest +
          #(unsupported ends w
            ↑((certificate cfg (Instance.root X ends S)).eval (LEQuery.keyOracle w)).forest S) +
          ((calls cfg (LEQuery.keyOracle w) (Instance.root X ends S)).map fun c =>
            ((msfInputs cfg (LEQuery.keyOracle w) c).map fun S' => (#S' : ℝ)).sum).sum ≤
        8 * #S / γ + C * √(#S * #X)) ∧
      ((certificate cfg (Instance.root X ends S)).countQueries (LEQuery.keyOracle w) : ℝ) ≤
        C' * #S + ((calls cfg (LEQuery.keyOracle w) (Instance.root X ends S)).map fun c =>
          ((msfInputs cfg (LEQuery.keyOracle w) c).map fun S' =>
            ((cfg.msfSub c.ends S').countQueries (LEQuery.keyOracle w) : ℝ)).sum).sum ∧
      ∀ c ∈ calls cfg (LEQuery.keyOracle w) (Instance.root X ends S),
        ∀ S' ∈ msfInputs cfg (LEQuery.keyOracle w) c, S' ⊆ S := by
  obtain ⟨K, hK0, hK⟩ := exists_pow_le_mul_three_halves_pow 25
  set Ko : ℝ := (B + 1 + 4 * A) * γ ^ 2 + 64 * 6 * γ ^ 8
  set Ks : ℝ := (A + 3 + 0) * γ ^ 2 + 64 * 1 * γ ^ 8
  refine ⟨2 + 18 * (Ks * K), 24 * (Ko * K) + 408 + 32 / γ,
    fun cfg w X ends S hγ hw hmsf hS hn hi hii => ?_⟩
  subst hγ
  have hwf := Instance.wellFormed_root hS
  have hwfc := wellFormed_of_mem_calls hw hmsf hwf
  have hsqm : √((#S : ℝ) * #X) ≤ 2 * #S :=
    (Real.sqrt_le_left (by positivity)).2 (by cast_nlinarith [hn])
  have hnsq : (#X : ℝ) ≤ 2 * √((#S : ℝ) * #X) := by
    linarith [(Real.le_sqrt (by positivity) (by positivity)).2
      (by cast_nlinarith [hn] : ((#X : ℝ) / 2) ^ 2 ≤ #S * #X)]
  refine ⟨?_, ?_, fun c hc S' hS' => (subset_edges_of_mem_msfInputs hw hmsf (hwfc c hc)
    hS').trans (edges_subset_of_mem_calls cfg _ hc)⟩
  · have hs := sound_certificate hw hmsf _ hwf
    have hF : (#((certificate cfg (Instance.root X ends S)).eval
        (LEQuery.keyOracle w)).forest : ℝ) ≤ #X := by
      exact_mod_cast (hs.forest_acyclic.card_le (X := X)
        fun f hf v hv => hS f (hs.forest_subset hf) v hv).trans (Nat.sub_le _ _)
    have hU' := (Nat.cast_le (α := ℝ)).2 (card_unsupported_add_sum_absorbed_le hw hmsf hS)
    simp only [Nat.cast_add, Nat.cast_list_sum, List.map_map, Function.comp_def,
      Nat.cast_sum] at hU'
    have hper := List.sum_le_sum fun c hc =>
      sum_card_msfInputs_add_card_errors_le hw hmsf hA (hwfc c hc) (hi c hc)
    rw [List.sum_map_add, List.sum_map_add, List.sum_map_add] at hper
    nlinarith [show (0 : ℝ) ≤ Ks * K by positivity,
      sum_calls_poly_mul_mass_le cfg (LEQuery.keyOracle w) X ends S hK0 hK
        (A + 3) 0 1 (by positivity) le_rfl (by norm_num),
      sum_calls_div_levelT_le cfg (LEQuery.keyOracle w) X ends S 4 (by norm_num) 0 (by simp)]
  · have hmain := countQueries_certificate_le_aux hw hmsf _ hwf (recordShape_root X ends S)
    rw [rejected_certificate_root hw hmsf hS, sum_empty, add_zero] at hmain
    simp only [msfCost] at hmain
    rw [List.sum_map_add] at hmain
    have hper := List.sum_le_sum fun c hc =>
      outsideBound_le_of_bounds hw hmsf hA hB (hwfc c hc) (hi c hc) (hii c hc)
    rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left] at hper
    have hfi := Instance.root_edges X ends S ▸
      sum_calls_sum_card_finds_le cfg (LEQuery.keyOracle w) (Instance.root X ends S)
    have e32 : 2 * 16 * (#S : ℝ) / cfg.γ = 32 / cfg.γ * #S := by ring
    cast_nlinarith [hn, show (0 : ℝ) ≤ Ko * K by positivity, hmain, hper, hfi, hsqm, e32,
      sum_calls_poly_mul_mass_le cfg (LEQuery.keyOracle w) X ends S hK0 hK
        (B + 1) (4 * A) 6 (by positivity) (by positivity) (by norm_num),
      sum_calls_div_levelT_le cfg (LEQuery.keyOracle w) X ends S 16 (by norm_num) 1 le_rfl]

/-- **Hypothesis (i) holds for the derandomized configuration** (Lemma 3.11, Claim 3.12, §3.6,
p. 23), with `A = 11`, by `Cslib.Query.Certificate.card_errors_le` at every call. -/
theorem errorBound_derandomized (γ : ℕ) (hγ : 0 < γ)
    (msfSub : (E → Sym2 V) → Finset E → FreeM (LEQuery E) (Finset E)) {w : E → W}
    (hw : Function.Injective w) (hmsf : (Config.derandomized γ hγ msfSub).ExactMsf w)
    {inst : Instance V E} (hwf : inst.WellFormed) :
    ErrorBound (Config.derandomized γ hγ msfSub) w inst 11 := fun c hc =>
  card_errors_le γ hγ msfSub hw hmsf (wellFormed_of_mem_calls hw hmsf hwf c hc)

/-- **Hypothesis (ii) holds for the derandomized configuration** (§3.5, p. 22), with `B = 49`, by
`Cslib.Query.Certificate.sum_countQueries_estimator_le` at every call. -/
theorem estCostBound_derandomized (γ : ℕ) (hγ : 0 < γ)
    (msfSub : (E → Sym2 V) → Finset E → FreeM (LEQuery E) (Finset E)) {w : E → W}
    (hw : Function.Injective w) (hmsf : (Config.derandomized γ hγ msfSub).ExactMsf w)
    {inst : Instance V E} (hwf : inst.WellFormed) :
    EstCostBound (Config.derandomized γ hγ msfSub) w inst 49 := fun c hc _ => by
  rw [estCost]
  push_cast
  have h := sum_countQueries_estimator_le _ w hw hmsf (wellFormed_of_mem_calls hw hmsf hwf c hc)
  exact h.trans (by
    linarith [show (0 : ℝ) ≤ (levelT (Config.derandomized γ hγ msfSub).γ c.level : ℝ) ^ 2 *
      #c.vertices by positivity])

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): the paper's Lemma 3.1
(§3.1, p. 13, proved in §3.6, pp. 22–24) for the certificate procedure with the schedule of Lemma
3.11 and the estimator of §3.5 (`Cslib.Query.Certificate.Config.derandomized`). For every `γ > 0`
there are `C, C'` such that on a root instance with `n` vertices, `m` edges and `n ≤ 2 m` (no
isolated vertices), with injective weights and exact minimum spanning forest calls,

* `|F| + |U(F)| + ∑ |E_i| ≤ 8 m / γ + C √(m n)` (the paper has `16 m / γ`; taking `γ ≥ 8 / ε`
  gives the paper's `ε m + C_ε √(m n)`),
* the comparisons are at most `C' m` plus those of the exact calls,
* every exact call works on root edges.

The paper's lemma assumes no isolated vertices, which gives `n ≤ 2 m`; only `n ≤ 2 m` is used. -/
theorem certificate_derandomized_accounting (γ : ℕ) (hγ : 0 < γ) :
    ∃ C C' : ℝ, ∀ {V E W : Type} [DecidableEq V] [DecidableEq E] [LinearOrder W]
      (msfSub : (E → Sym2 V) → Finset E → FreeM (LEQuery E) (Finset E)) (w : E → W)
      (X : Finset V) (ends : E → Sym2 V) (S : Finset E),
      Function.Injective w → (Config.derandomized γ hγ msfSub).ExactMsf w →
      (∀ e ∈ S, ∀ v ∈ ends e, v ∈ X) → #X ≤ 2 * #S →
      (#((certificate (Config.derandomized γ hγ msfSub) (Instance.root X ends S)).eval
            (LEQuery.keyOracle w)).forest +
          #(unsupported ends w ↑((certificate (Config.derandomized γ hγ msfSub)
            (Instance.root X ends S)).eval (LEQuery.keyOracle w)).forest S) +
          ((calls (Config.derandomized γ hγ msfSub) (LEQuery.keyOracle w)
            (Instance.root X ends S)).map fun c =>
            ((msfInputs (Config.derandomized γ hγ msfSub) (LEQuery.keyOracle w) c).map
              fun S' => (#S' : ℝ)).sum).sum ≤
        8 * #S / γ + C * √(#S * #X)) ∧
      ((certificate (Config.derandomized γ hγ msfSub) (Instance.root X ends S)).countQueries
          (LEQuery.keyOracle w) : ℝ) ≤
        C' * #S + ((calls (Config.derandomized γ hγ msfSub) (LEQuery.keyOracle w)
          (Instance.root X ends S)).map fun c =>
          ((msfInputs (Config.derandomized γ hγ msfSub) (LEQuery.keyOracle w) c).map fun S' =>
            ((msfSub c.ends S').countQueries (LEQuery.keyOracle w) : ℝ)).sum).sum ∧
      ∀ c ∈ calls (Config.derandomized γ hγ msfSub) (LEQuery.keyOracle w)
          (Instance.root X ends S),
        ∀ S' ∈ msfInputs (Config.derandomized γ hγ msfSub) (LEQuery.keyOracle w) c, S' ⊆ S := by
  obtain ⟨C, C', h⟩ := certificate_root_accounting γ (A := 11) (B := 49) (by norm_num)
    (by norm_num)
  refine ⟨C, C', fun msfSub w X ends S hw hmsf hS hn => ?_⟩
  have hwf := Instance.wellFormed_root hS
  exact h _ w X ends S rfl hw hmsf hS hn (errorBound_derandomized γ hγ msfSub hw hmsf hwf)
    (estCostBound_derandomized γ hγ msfSub hw hmsf hwf)

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): the cost of the
certificate procedure with a linear exact subroutine, for the derandomized configuration: the form
of the paper's Lemma 3.1 (§3.1, p. 13) used in the proof of Theorem 4.1 (§4, pp. 25–26) by strong
induction on the number of edges. Every exact call works on at most `8 m / γ + C √(m n)` root edges,
and if each costs at most `κ` comparisons per input edge, the procedure makes at most
`C' m + κ (8 m / γ + C √(m n))` comparisons. -/
theorem countQueries_certificate_derandomized_le (γ : ℕ) (hγ : 0 < γ) :
    ∃ C C' : ℝ, ∀ {V E W : Type} [DecidableEq V] [DecidableEq E] [LinearOrder W]
      (msfSub : (E → Sym2 V) → Finset E → FreeM (LEQuery E) (Finset E)) (w : E → W)
      (X : Finset V) (ends : E → Sym2 V) (S : Finset E),
      Function.Injective w → (Config.derandomized γ hγ msfSub).ExactMsf w →
      (∀ e ∈ S, ∀ v ∈ ends e, v ∈ X) → #X ≤ 2 * #S →
      (∀ c ∈ calls (Config.derandomized γ hγ msfSub) (LEQuery.keyOracle w)
          (Instance.root X ends S),
        ∀ S' ∈ msfInputs (Config.derandomized γ hγ msfSub) (LEQuery.keyOracle w) c,
          S' ⊆ S ∧ (#S' : ℝ) ≤ 8 * #S / γ + C * √(#S * #X)) ∧
      ∀ κ : ℝ, 0 ≤ κ →
        (∀ c ∈ calls (Config.derandomized γ hγ msfSub) (LEQuery.keyOracle w)
            (Instance.root X ends S),
          ∀ S' ∈ msfInputs (Config.derandomized γ hγ msfSub) (LEQuery.keyOracle w) c,
            ((msfSub c.ends S').countQueries (LEQuery.keyOracle w) : ℝ) ≤ κ * #S') →
        ((certificate (Config.derandomized γ hγ msfSub) (Instance.root X ends S)).countQueries
            (LEQuery.keyOracle w) : ℝ) ≤
          C' * #S + κ * (8 * #S / γ + C * √(#S * #X)) := by
  obtain ⟨C, C', h⟩ := certificate_derandomized_accounting γ hγ
  refine ⟨C, C', fun msfSub w X ends S hw hmsf hS hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h msfSub w X ends S hw hmsf hS hn
  set cfg := Config.derandomized (V := _) γ hγ msfSub
  let o : {ι : Type} → LEQuery _ ι → ι := LEQuery.keyOracle w
  have hsum : ((calls cfg o (Instance.root X ends S)).map fun c =>
      ((msfInputs cfg o c).map fun S' => (#S' : ℝ)).sum).sum ≤
      8 * #S / γ + C * √(#S * #X) := by
    linarith [h1, show (0 : ℝ) ≤ #((certificate cfg (Instance.root X ends S)).eval o).forest +
      #(unsupported ends w ↑((certificate cfg (Instance.root X ends S)).eval o).forest S) by
      positivity]
  refine ⟨fun c hc S' hS' => ⟨h3 c hc S' hS',
    (List.single_le_sum_map (fun _ _ => Nat.cast_nonneg _) hS').trans <|
      (List.single_le_sum_map (fun _ _ => List.sum_map_nonneg fun _ _ => by simp) hc).trans hsum⟩,
    fun κ hκ hK => ?_⟩
  have hmsfK := (List.sum_le_sum fun c hc =>
    (List.sum_le_sum fun S' hS' => hK c hc S' hS').trans_eq
      (List.sum_map_mul_left _ _ _)).trans_eq (List.sum_map_mul_left _ _ _)
  nlinarith

end Lemma31

end Cslib.Query.Certificate
