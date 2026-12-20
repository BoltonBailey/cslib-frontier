/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Correctness
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.History
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.PathMaxima
import CslibFrontier.Foundations.Combinatorics.SeparatingCoordinates
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.LinarithCast

/-!
# Estimating preferred actions

The preference estimator of [Khanna, Putterman and Song][KhannaPuttermanSong2026] (§3.5, Claim 3.12,
p. 22) as a comparison program `Cslib.Query.Certificate.estimator`, with its error count and its
comparison count. These are steps in the proof of [KhannaPuttermanSong2026] Theorem 4.1 (#8325),
not results of their own.

In a round with state `st` (spokes `σ`, forest `F`) and acting edges `I` (`mᵢ = |I|`), the
estimator

1. takes the family `A = prefFamily st I` of preference vectors that `σ` and `F` allow
   (`Cslib.Query.Certificate.prefFamily`, at most `C(mᵢ + 2n, 2n)` of them);
2. picks, without comparisons, a set `S* ⊆ I` of at most `⌈2t log |A|⌉` edges such that two vectors
   of `A` that agree on `S*` differ in at most `mᵢ / t` edges of `I`
   (from `Cslib.exists_separating_coordinates`);
3. computes the true preferences on `S*`: one call of `Cslib.Query.pathMaxima` on `F` with the ends
   of the edges of `S*` as queries, then at most two comparisons per edge. An edge that is not
   projectable prefers *find*; a projectable edge whose ends `F` does not join (path maximum
   `none`) prefers *project*; otherwise, with path maximum `f`, it prefers *find* exactly when `f`
   is no heavier than one of its spokes;
4. returns a vector of `A` consistent with these answers. The true vector is one, so the estimate
   differs from it in at most `mᵢ / t` edges
   (`Cslib.Query.Certificate.card_estimator_ne_pref_le`).

The comparisons of a round number at most `16 |F| + 7 |S*|`, so at most `16 n + 49 t √(mᵢ n)`
(`Cslib.Query.Certificate.countQueries_estimator_le_real`), and over the `t²` rounds of a call at
most `16 t² n + 49 t² √(m n)` by Cauchy–Schwarz
(`Cslib.Query.Certificate.sum_countQueries_estimator_le`). Over a call, at most `m / t` edges act
with a wrong estimate (`Cslib.Query.Certificate.card_estimate_ne_prefSeq_le`).

**Deviations from the paper.** The paper samples `k = 2t (log |A| + 1)` edges;
`Cslib.exists_separating_coordinates` gives `⌈2t log |A|⌉` without `+ 1`. A round with no acting
edge has `S* = ∅` and makes only the comparisons of `pathMaxima` on `F` with no query; the paper's
`O(n)` covers them. The paper omits the at most two spoke comparisons per edge of `S*`; they are
counted here.

## Main definitions

* `Cslib.Query.Certificate.estimator`: the preference estimator of §3.5.

## Main results

* `Cslib.Query.Certificate.card_estimator_ne_pref_le`: **Claim 3.12** and its use, at most
  `mᵢ / t` errors per round.
* `Cslib.Query.Certificate.countQueries_estimator_le_real`: at most `16 n + 49 t √(mᵢ n)`
  comparisons per round.
* `Cslib.Query.Certificate.sum_countQueries_estimator_le`,
  `Cslib.Query.Certificate.card_estimate_ne_prefSeq_le`: the totals over a call (p. 22).

## References

* [S. Khanna, A. Putterman and J. Song, *A Deterministic Linear Time Algorithm for Minimum
  Spanning Tree*][KhannaPuttermanSong2026], §3.5, p. 22.
-/

public section

namespace Cslib.Query.Certificate

open Finset Multigraph

variable {V E W : Type} [DecidableEq V] [DecidableEq E]

/-! ### The program -/

/-- The ends of `e` as an ordered pair: a fixed representative of `st.ends e`. -/
private noncomputable def endsPair (st : State V E) (e : E) : V × V :=
  Quot.out (st.ends e)

omit [DecidableEq V] [DecidableEq E] in
private theorem ends_eq_endsPair (st : State V E) (e : E) :
    st.ends e = s((endsPair st e).1, (endsPair st e).2) :=
  (Quot.out_eq _).symm

/-- Whether some edge of the list weighs at least `f`, one comparison per edge, stopping at the
first such edge. -/
private def anyGe (f : E) : List E → FreeM (LEQuery E) Bool
  | [] => pure false
  | s :: l => do if ← LEQuery.ask f s then pure true else anyGe f l

open scoped Classical in
/-- **The true preference of an edge** `e` (p. 22), from the path maxima `pm` of the forest:
*find* when `e` is not projectable; otherwise *project* when the forest does not join its ends,
and else *find* exactly when the path maximum is no heavier than one of the spokes of `e`. -/
private noncomputable def queryPref (st : State V E) (pm : V → V → Option E) (e : E) :
    FreeM (LEQuery E) Action :=
  if Projectable st e then
    match pm (endsPair st e).1 (endsPair st e).2 with
    | none => pure .project
    | some f => do if ← anyGe f (spokes st e).toList then pure .find else pure .project
  else pure .find

open scoped Classical in
/-- **The separating set** `S*` of Claim 3.12 (p. 22): edges of `I`, at most `⌈2t log |A|⌉` of
them, on which two vectors of `A` agreeing differ in at most `|I| / t` edges of `I`. It is chosen
by `Cslib.exists_separating_coordinates`, without comparisons; it is empty when `t = 0`. -/
private noncomputable def separatingSet (t : ℕ) (I : Finset E) (A : Finset (E → Action)) :
    Finset E :=
  if ht : 0 < t then
    (exists_separating_coordinates I A (t := (t : ℝ)) (by exact_mod_cast ht)).choose
  else ∅

open scoped Classical in
/-- A vector of `A` consistent with the answers `ans` on `S` (p. 22), if any. -/
private noncomputable def consistentWith (A : Finset (E → Action)) (S : Finset E)
    (ans : E → Option Action) : E → Action :=
  if h : ∃ b ∈ A, ∀ e ∈ S, ans e = some (b e) then h.choose else fun _ => .find

/-- **The preference estimator** (§3.5, p. 22): compute the true preferences on the separating set
`S*` of the family `prefFamily st I`, by one path maxima computation on the forest and at most two
comparisons per edge, and return a vector of the family consistent with them. -/
noncomputable def estimator (γ : ℕ) (inst : Instance V E) (st : State V E) (I : Finset E) :
    FreeM (LEQuery E) (E → Action) := do
  let S := separatingSet (levelT γ inst.level) I (prefFamily st I)
  let pm ← pathMaxima st.ends st.forest (S.toList.map (endsPair st))
  let ans ← FreeM.tabulateList (queryPref st pm) S.toList
  pure (consistentWith (prefFamily st I) S ans)

/-! ### Correctness -/

section Correctness

variable [LinearOrder W] {w : E → W}

omit [DecidableEq V] [DecidableEq E] in
private theorem eval_anyGe (w : E → W) (f : E) (l : List E) :
    (anyGe f l).eval (LEQuery.keyOracle w) = decide (∃ s ∈ l, w f ≤ w s) := by
  induction l with
  | nil => simp [anyGe]
  | cons s l ih =>
    by_cases h : w f ≤ w s <;> simp [anyGe, h, ih]

omit [DecidableEq V] [DecidableEq E] [LinearOrder W] in
private theorem countQueries_anyGe_le (o : {ι : Type} → LEQuery E ι → ι) (f : E) (l : List E) :
    (anyGe f l).countQueries o ≤ l.length := by
  induction l with
  | nil => simp [anyGe]
  | cons s l ih =>
    simp only [anyGe, FreeM.countQueries_bind, FreeM.countQueries_lift, List.length_cons]
    split
    · simp only [FreeM.countQueries_pure]
      omega
    · omega

/-- **The queried preferences are the true ones** (p. 22): for injective weights and an acyclic
forest, when the ends of `e` are among the queries of the path maxima computation. -/
private theorem eval_queryPref (hw : Function.Injective w) {st : State V E}
    (hF : IsAcyclic st.ends (st.forest : Set E)) {qs : List (V × V)} {e : E}
    (hq : endsPair st e ∈ qs) :
    (queryPref st ((pathMaxima st.ends st.forest qs).eval (LEQuery.keyOracle w)) e).eval
      (LEQuery.keyOracle w) = pref w st e := by
  classical
  have huv := ends_eq_endsPair st e
  unfold queryPref
  by_cases hp : Projectable st e
  · simp only [hp, ↓reduceIte]
    obtain ⟨su, sv, hsu, hsv, hne⟩ := hp.exists_spokes huv
    have hpf := prefersFind_iff (w := w) huv hsu hsv
    rcases hpm : (pathMaxima st.ends st.forest qs).eval (LEQuery.keyOracle w)
        (endsPair st e).1 (endsPair st e).2 with _ | f
    · have hnj := ((pathMaxima_eq_none_iff hw (LEQuery.keyOracle_le w) hF hq).1 hpm).resolve_left
        fun h => hne (h ▸ rfl)
      simp only [FreeM.eval_pure]
      exact (pref_eq_project_iff.2 fun h => (hpf.1 h).elim hne fun h =>
        hnj (h.mono (T := (st.forest : Set E)) fun _ => And.left)).symm
    · obtain ⟨-, hle, hlt⟩ := (pathMaxima_eq_some_iff hw (LEQuery.keyOracle_le w) hF hq f).1 hpm
      have key : PrefersFind w st e ↔ w f ≤ w su ∨ w f ≤ w sv := by
        rw [hpf, or_iff_right hne, ← le_max_iff]
        refine ⟨fun h => by_contra fun hfm =>
            hlt (h.mono fun _ => And.imp_right (·.trans_lt (not_le.1 hfm))),
          fun h => hle.mono fun _ => And.imp_right (·.trans h)⟩
      have hex : (∃ s ∈ spokes st e, w f ≤ w s) ↔ PrefersFind w st e := by
        simpa [spokes_eq huv, hsu, hsv, eq_comm] using key.symm
      rw [FreeM.eval_bind, eval_anyGe]
      by_cases hf : PrefersFind w st e <;>
        simp [hex, hf, pref_eq_find_iff.2, pref_eq_project_iff.2]
  · simp only [hp, ↓reduceIte, FreeM.eval_pure,
      pref_eq_find_iff.2 (prefersFind_of_not_projectable hp)]

omit [LinearOrder W] in
/-- At most two comparisons per queried edge. -/
private theorem countQueries_queryPref_le (o : {ι : Type} → LEQuery E ι → ι) (st : State V E)
    (pm : V → V → Option E) (e : E) : (queryPref st pm e).countQueries o ≤ 2 := by
  classical
  unfold queryPref
  split
  · split
    · simp
    · rename_i f _
      have := (countQueries_anyGe_le o f (spokes st e).toList).trans_eq (length_toList _)
      have := card_spokes_le st e
      simp only [FreeM.countQueries_bind]
      split <;> simp only [FreeM.countQueries_pure] <;> omega
  · simp

omit [DecidableEq V] [DecidableEq E] in
/-- The separating set has the properties of Claim 3.12 (p. 22). -/
private theorem separatingSet_spec {t : ℕ} (ht : 0 < t) (I : Finset E) (A : Finset (E → Action)) :
    separatingSet t I A ⊆ I ∧ #(separatingSet t I A) ≤ ⌈2 * t * Real.log #A⌉₊ ∧
      ∀ a ∈ A, ∀ b ∈ A, (∀ e ∈ separatingSet t I A, a e = b e) →
        (#{e ∈ I | a e ≠ b e} : ℝ) ≤ #I / t := by
  classical
  simp only [separatingSet, ht, ↓reduceDIte]
  exact (exists_separating_coordinates I A (t := (t : ℝ)) (by exact_mod_cast ht)).choose_spec

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): the estimation errors
of a round (§3.5, Claim 3.12 and its use, p. 22). For injective weights, an acyclic forest and
`t > 0`, the estimate differs from the true preferences in at most `|I| / t` edges of `I`. -/
theorem card_estimator_ne_pref_le (hw : Function.Injective w) {γ : ℕ} {inst : Instance V E}
    (ht : 0 < levelT γ inst.level) {st : State V E} (hF : IsAcyclic st.ends (st.forest : Set E))
    (I : Finset E) :
    (#{e ∈ I | (estimator γ inst st I).eval (LEQuery.keyOracle w) e ≠ pref w st e} : ℝ) ≤
      #I / levelT γ inst.level := by
  classical
  simp only [estimator, FreeM.eval_bind, FreeM.eval_tabulateList, FreeM.eval_pure, mem_toList]
  obtain ⟨hSI, -, hsep⟩ := separatingSet_spec ht I (prefFamily st I)
  have hmem := prefVector_mem_prefFamily hw hF I
  set S := separatingSet (levelT γ inst.level) I (prefFamily st I)
  set ans : E → Option Action := fun e => if e ∈ S then
    some ((queryPref st ((pathMaxima st.ends st.forest (S.toList.map (endsPair st))).eval
      (LEQuery.keyOracle w)) e).eval (LEQuery.keyOracle w)) else none
  have hans : ∀ e ∈ S, ans e = some (prefVector w st I e) := fun e he => by
    simp only [ans, he, ↓reduceIte, prefVector_of_mem (hSI he),
      eval_queryPref hw hF (List.mem_map_of_mem (mem_toList.2 he))]
  have hex : ∃ b ∈ prefFamily st I, ∀ e ∈ S, ans e = some (b e) := ⟨_, hmem, hans⟩
  change (#{e ∈ I | consistentWith (prefFamily st I) S ans e ≠ pref w st e} : ℝ) ≤ _
  simp only [consistentWith, hex, ↓reduceDIte]
  obtain ⟨hbA, hbS⟩ := hex.choose_spec
  convert hsep _ hbA _ hmem fun e he => Option.some.inj ((hbS e he).symm.trans (hans e he)) using 3
  exact filter_congr fun e he => by rw [prefVector_of_mem he]

end Correctness

/-! ### Comparisons -/

section Cost

variable [LinearOrder W]

/-- **The comparisons of a round** (p. 22): one path maxima computation, at most `16 |F| + 5 |S*|`
comparisons by `Cslib.Query.countQueries_pathMaxima_le`, and at most two comparisons per edge
of `S*`. -/
private theorem countQueries_estimator_le (w : E → W) (γ : ℕ) (inst : Instance V E)
    {st : State V E} (hF : IsAcyclic st.ends (st.forest : Set E)) (I : Finset E) :
    (estimator γ inst st I).countQueries (LEQuery.keyOracle w) ≤
      16 * #st.forest + 7 * #(separatingSet (levelT γ inst.level) I (prefFamily st I)) := by
  simp only [estimator, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  rw [FreeM.countQueries_eq_cost_one _ (FreeM.tabulateList _ _), FreeM.cost_tabulateList]
  simp only [← FreeM.countQueries_eq_cost_one, Finset.sum_map_toList]
  set S := separatingSet (levelT γ inst.level) I (prefFamily st I)
  have hpm := countQueries_pathMaxima_le (w := w) (LEQuery.keyOracle_le w) hF
    (S.toList.map (endsPair st))
  rw [List.length_map, length_toList] at hpm
  have h2 := Finset.sum_le_card_nsmul S
    (fun a => (queryPref st ((pathMaxima st.ends st.forest (S.toList.map (endsPair st))).eval
      (LEQuery.keyOracle w)) a).countQueries (LEQuery.keyOracle w)) 2
    fun a _ => countQueries_queryPref_le _ st _ a
  simp only [smul_eq_mul] at h2
  omega

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): the comparison count
of one round of the preference estimator (§3.5, p. 22). With `n` vertices carrying the spokes, a
forest of at most `n` edges, and `t = γ d³`, the round makes at most `16 n + 49 t √(|I| n)`
comparisons. -/
theorem countQueries_estimator_le_real (w : E → W) (γ : ℕ) (inst : Instance V E)
    {st : State V E} (hF : IsAcyclic st.ends (st.forest : Set E))
    (hFX : #st.forest ≤ #st.vertices) (hσ : ∀ v s, st.spoke v = some s → v ∈ st.vertices)
    (I : Finset E) :
    ((estimator γ inst st I).countQueries (LEQuery.keyOracle w) : ℝ) ≤
      16 * #st.vertices + 49 * levelT γ inst.level * √(#I * #st.vertices) := by
  set t := levelT γ inst.level
  set n := #st.vertices
  set S := separatingSet t I (prefFamily st I)
  have hS : (#S : ℝ) ≤ 7 * t * √(#I * n) := by
    rcases S.eq_empty_or_nonempty with hS0 | ⟨e, he⟩
    · simp only [hS0, card_empty, Nat.cast_zero]
      positivity
    have ht : 0 < t := Nat.pos_of_ne_zero fun h => by simp [S, separatingSet, h] at he
    obtain ⟨hSI, hScard, -⟩ := separatingSet_spec ht I (prefFamily st I)
    have hcardA := card_prefFamily_le_choose hσ hFX I
    have hn : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 => by
      have hlog0 : Real.log #(prefFamily st I) = 0 :=
        (Nat.le_one_iff_eq_zero_or_eq_one.1 (by simpa [n, hn0] using hcardA)).elim
          (by simp [·]) (by simp [·])
      have := card_pos.2 ⟨e, he⟩
      have : #S ≤ 0 := by simpa [S, hlog0] using hScard
      omega
    have hlogA : Real.log #(prefFamily st I) ≤ 3 * √(#I * n) := by
      have h1 : Real.log #(prefFamily st I) ≤ 2 * √(#I * (2 * n : ℕ)) :=
        ((Nat.eq_zero_or_pos #(prefFamily st I)).elim
          (fun h => by simp [h, Real.log_natCast_nonneg])
          fun h => Real.log_le_log (by positivity) (by exact_mod_cast hcardA)).trans
          (Cslib.log_add_choose_le_two_mul_sqrt #I (2 * n))
      rw [show (#I : ℝ) * ((2 * n : ℕ) : ℝ) = 2 * (#I * n) by push_cast; ring,
        Real.sqrt_mul (by norm_num)] at h1
      nlinarith [Real.sqrt_le_iff.2 (show (0 : ℝ) ≤ 3 / 2 ∧ 2 ≤ (3 / 2) ^ 2 by norm_num),
        Real.sqrt_nonneg ((#I : ℝ) * n)]
    cast_nlinarith [ht, hScard, hlogA,
      Nat.ceil_lt_add_one (show 0 ≤ 2 * (t : ℝ) * Real.log #(prefFamily st I) by positivity),
      Real.one_le_sqrt.2 (show (1 : ℝ) ≤ #I * n by cast_nlinarith [card_pos.2 ⟨e, hSI he⟩, hn])]
  cast_linarith [countQueries_estimator_le w γ inst hF I, hFX, hS]

end Cost

/-! ### Totals over a call -/

section Call

variable [LinearOrder W] (cfg : Config V E) (w : E → W)

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): the total comparison
count of the preference estimator over a call (§3.5, p. 22). Over the `t²` rounds of a call on `n`
vertices and `m` edges, the estimator at the states of the run makes at most
`16 t² n + 49 t² √(m n)` comparisons, by Cauchy–Schwarz on `∑ᵢ √mᵢ`. -/
theorem sum_countQueries_estimator_le (hw : Function.Injective w) (hmsf : cfg.ExactMsf w)
    {inst : Instance V E} (hwf : inst.WellFormed) :
    ∑ i ∈ range (levelT cfg.γ inst.level ^ 2),
      ((estimator cfg.γ inst (snapshot cfg (LEQuery.keyOracle w) inst i).state
        (acting cfg inst i)).countQueries (LEQuery.keyOracle w) : ℝ) ≤
      16 * (levelT cfg.γ inst.level : ℝ) ^ 2 * #inst.vertices +
        49 * (levelT cfg.γ inst.level : ℝ) ^ 2 * √(#inst.edges * #inst.vertices) := by
  set t := levelT cfg.γ inst.level
  have hle := sum_le_sum fun i (_ : i ∈ range (t ^ 2)) => by
    have hinv := invariant_snapshot hw hmsf hwf i
    simpa only [vertices_snapshot, Real.sqrt_mul (Nat.cast_nonneg _)] using
      countQueries_estimator_le_real w cfg.γ inst hinv.state.forest_acyclic
        (hinv.state.card_forest_le.trans (Nat.sub_le _ _)) hinv.state.mem_vertices_of_spoke
        (acting cfg inst i)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul] at hle
  have hcs := Real.sum_sqrt_mul_sqrt_le (range (t ^ 2)) (f := fun i => (#(acting cfg inst i) : ℝ))
    (g := fun _ => 1) (fun _ => Nat.cast_nonneg _) (fun _ => zero_le_one)
  simp only [Real.sqrt_one, mul_one, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg _), show ∑ i ∈ range (t ^ 2), (#(acting cfg inst i) : ℝ) =
      #inst.edges by exact_mod_cast sum_card_acting cfg inst] at hcs
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  cast_nlinarith [hle, mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg (#inst.vertices : ℝ))]

open scoped Classical in
/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): the total estimation
errors over a call (§3.5, p. 22). When the configuration uses the estimator and `γ > 0`, at most
`m / t` edges of a call act with an estimate that differs from their true preference,
`∑ᵢ mᵢ / t = m / t`. -/
theorem card_estimate_ne_prefSeq_le (hw : Function.Injective w) (hmsf : cfg.ExactMsf w)
    {inst : Instance V E} (hwf : inst.WellFormed) (hγ : 0 < cfg.γ)
    (he : cfg.est = estimator cfg.γ) :
    (#{e ∈ inst.edges | estimate cfg (LEQuery.keyOracle w) inst (cfg.sched inst e) e ≠
        prefSeq cfg w inst e (cfg.sched inst e)} : ℝ) ≤
      #inst.edges / levelT cfg.γ inst.level := by
  have ht : 0 < levelT cfg.γ inst.level := Nat.mul_pos hγ (pow_pos inst.level.pos 3)
  rw [card_eq_sum_card_fiberwise (f := fun e => (cfg.sched inst e : ℕ))
    (t := range (levelT cfg.γ inst.level ^ 2)) (fun e _ => mem_range.2 (cfg.sched inst e).isLt),
    Nat.cast_sum, ← sum_card_acting cfg inst, Nat.cast_sum, div_eq_mul_inv, sum_mul]
  simp only [← div_eq_mul_inv]
  refine sum_le_sum fun i _ => le_trans (Nat.cast_le.2 (card_le_card fun e hx => ?_))
    (card_estimator_ne_pref_le hw ht
      (invariant_snapshot hw hmsf hwf i).state.forest_acyclic (acting cfg inst i))
  simp only [mem_filter] at hx
  exact mem_filter.2 ⟨mem_filter.2 ⟨hx.1.1, hx.2⟩,
    he ▸ ne_of_maskAction_ne (by simpa only [estimate, hx.2, prefSeq_eq] using hx.1.2)⟩

end Call

end Cslib.Query.Certificate
