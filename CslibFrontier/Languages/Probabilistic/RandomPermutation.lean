/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomPermutation.Basic
public import CslibFrontier.Languages.Probabilistic.RandomPermutation.Dedup
public import CslibFrontier.Languages.Probabilistic.RandomPermutation.Lazy
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Lazy sampling of random permutations and the PRP/PRF switching lemma

Top-level theorems connecting the core bidirectional permutation definitions
(`RandomPermutation.Basic`), query deduplication (`RandomPermutation.Dedup`), and exact/forgetful
lazy samplers (`RandomPermutation.Lazy`):

1. **Exact eager/lazy equivalence**: adaptive execution against `answer` followed by `complete` has
   the exact same joint distribution as sampling `π ← PMF.uniformOfFintype (Equiv.Perm α)` eagerly
   (`answer_complete`, `run_interpret_answer_complete`, `uniform_interpret_eq_lazy`).
2. **Bidirectional deduplication and forward-only memoization**: running `bidirDedup` against
   i.i.d. uniform answers coincides with `forgetfulAnswer`
   (`interpret_bidirDedup_uniformOfFintype`), and `forgetfulAnswer` on `liftForward` coincides with
   `RandomOracle.memoize` (`run_interpret_forgetfulAnswer_liftForward`).
3. **Switching bounds and uniform-permutation invariance**: quadratic birthday collision bound
   (`toOuterMeasure_bad_forgetfulWithBad_le`), bidirectional switching bounds
   (`uniformPerm_bind_apply_le_forgetful`, `forgetfulAnswer_bind_apply_le_uniformPerm`,
   `toOuterMeasure_forgetfulAnswer_le_pairwise_and_length_le_add`,
   `abs_sub_uniformPerm_forgetful_le`), the ideal-experiment PRP/PRF switching lemma
   (`abs_sub_uniformPerm_uniformFunc_le`, [BonehShoup2023], Section 4.4.3, Attack Game 4.3 and
   Theorem 4.6), and uniform-permutation rerandomization/marginal uniformity
   (`uniformPerm_swap_eq_uniform`, `uniformPerm_map_apply_eq_uniform`).

## Main results

* `Cslib.RandomPermutation.answer_complete`,
  `Cslib.RandomPermutation.run_interpret_answer_complete`,
  `Cslib.RandomPermutation.uniform_interpret_eq_lazy`: exact eager/lazy equivalence for
  bidirectional random permutations.
* `Cslib.RandomPermutation.interpret_bidirDedup_uniformOfFintype`,
  `Cslib.RandomPermutation.run_interpret_forgetfulAnswer_liftForward`: correspondence with
  `bidirDedup` and forward-only `memoize`.
* `Cslib.RandomPermutation.toOuterMeasure_bad_forgetfulWithBad_le`,
  `Cslib.RandomPermutation.uniformPerm_bind_apply_le_forgetful`,
  `Cslib.RandomPermutation.forgetfulAnswer_bind_apply_le_uniformPerm`,
  `Cslib.RandomPermutation.toOuterMeasure_forgetfulAnswer_le_pairwise_and_length_le_add`,
  `Cslib.RandomPermutation.abs_sub_uniformPerm_forgetful_le`: bidirectional random-permutation
  switching bounds (`Q.choose 2 / |α|`).
* `Cslib.RandomPermutation.abs_sub_uniformPerm_uniformFunc_le`: the ideal-experiment PRP/PRF
  switching lemma ([BonehShoup2023], Section 4.4.3, Attack Game 4.3 and Theorem 4.6).
* `Cslib.RandomPermutation.uniformPerm_swap_eq_uniform`,
  `Cslib.RandomPermutation.uniformPerm_map_apply_eq_uniform`: left-swap invariance and marginal
  uniformity of a uniformly random permutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.4.3 (Attack Game 4.3, Theorem 4.6, and Theorem 4.7,
  printed pp. 135–136) and Section 4.7.
-/

public section

namespace Cslib.RandomPermutation

open Probability OracleComp
open scoped ENNReal BigOperators

section Finite

variable {α : Type} [DecidableEq α] [Fintype α] [Nonempty α]

/-! ### Exact eager/lazy equivalence -/

private theorem map_pair_apply {β γ : Type*} [DecidableEq β]
    (p : PMF γ) (f : γ → β) (b : β) (c : γ) :
    (p.map fun x => (f x, x)) (b, c) = if b = f c then p c else 0 := by
  classical
  rw [PMF.map_apply, tsum_eq_single c]
  · simp
  · exact fun _ hxc => ite_eq_right fun h => hxc (Prod.mk.inj h).2.symm

/-- Answering one bidirectional query lazily and then completing the partial bijection has the exact
same joint distribution on `(answer, π)` as completing first and evaluating `evalPerm π q`. -/
theorem answer_complete (q : PermQuery α) (cache : Cache α) (hcache : IsPartialBijection cache) :
    (answer q cache).bind (fun (a, cache') => (complete cache').map (a, ·)) =
      (complete cache).map (fun π => (evalPerm π q, π)) := by
  have hext_ne : (extPerms cache).Nonempty := extPerms_nonempty_iff.mpr hcache
  cases hq : cachedAnswer cache q with
  | some b =>
    rw [answer_of_cachedAnswer_eq_some hq, PMF.pure_bind]
    ext ⟨a, π⟩
    rw [map_pair_apply, map_pair_apply, complete_of_nonempty hext_ne, PMF.uniformOfFinset_apply]
    by_cases hmem : π ∈ extPerms cache
    · rw [(mem_extPerms_iff.mp hmem).evalPerm_eq_of_cachedAnswer_eq_some hq]
    · simp [hmem]
  | none =>
    have hne := hcache.freshAnswers_nonempty hq
    rw [answer_of_cachedAnswer_eq_none hq hne]
    simp only [PMF.bind_map, Function.comp_def]
    ext ⟨a, π⟩
    rw [map_pair_apply, Probability.PMF.bind_apply_eq_of_unique _ (a₀ := a) fun b _ hba => by
      rw [map_pair_apply, ite_eq_right fun h => hba h.symm], map_pair_apply, ite_eq_left rfl,
      complete_of_nonempty hext_ne, PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply]
    by_cases hπ : π ∈ extPerms cache ∧ a = evalPerm π q
    · obtain ⟨hπ_mem, rfl⟩ := hπ
      have ha := (mem_extPerms_iff.mp hπ_mem).evalPerm_mem_freshAnswers hq
      have hcons : π ∈ extPerms (PermQuery.toCacheEntry ⟨q, evalPerm π q⟩ :: cache) :=
        mem_extPerms_iff.mpr
          (agreesWith_cons_toCacheEntry_iff.mpr ⟨rfl, mem_extPerms_iff.mp hπ_mem⟩)
      have hcons_ne : (extPerms (PermQuery.toCacheEntry ⟨q, evalPerm π q⟩ :: cache)).Nonempty :=
        ⟨π, hcons⟩
      rw [complete_of_nonempty hcons_ne, PMF.uniformOfFinset_apply,
        ite_eq_left ha, ite_eq_left hcons, ite_eq_left rfl, ite_eq_left hπ_mem,
        card_extPerms_eq_card_freshAnswers_mul hq ha, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hne.card_pos.ne'))
          (Or.inl (ENNReal.natCast_ne_top _))]
    · rw [ite_eq_right_iff.mpr fun h => ite_eq_right fun hm => hπ ⟨hm, h⟩]
      by_cases ha : a ∈ freshAnswers cache q
      · rw [complete_of_nonempty (extPerms_nonempty_iff.mpr (hcache.cons_toCacheEntry hq ha)),
          PMF.uniformOfFinset_apply, ite_eq_left ha, ite_eq_right fun h => by
            obtain ⟨h1, h2⟩ := agreesWith_cons_toCacheEntry_iff.mp (mem_extPerms_iff.mp h)
            exact hπ ⟨mem_extPerms_iff.mpr h2, h1.symm⟩, mul_zero]
      · simp [ha]

/-- **Eager/lazy equivalence for bidirectional permutations**: running an adaptive program against
`answer` from any partial bijection `cache` and then completing `cache'` to a full permutation gives
the same joint distribution on `(result, π)` as completing `cache` first and answering queries via
`evalPerm π`. -/
theorem run_interpret_answer_complete {β : Type}
    (program : OracleComp (PermOracleSpec α) β) (cache : Cache α)
    (hcache : IsPartialBijection cache) :
    (do
      let (result, cache') ← (OracleComp.interpret answer program).run cache
      (complete cache').map (result, ·)) =
    (do
      let π ← complete cache
      (OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) program).map (·, π)) := by
  simp only [PMF.monad_bind_eq_bind]
  refine (OracleComp.run_interpret_simulation_of_invariant answer
    (fun q π => (·, π) <$> PMF.pure (evalPerm π q)) complete IsPartialBijection
    answer_preserve_isPartialBijection
    (fun q c hc => by simpa only [pmf_norm, PMF.map] using answer_complete q c hc)
    program cache hcache).trans (congrArg ((complete cache).bind) (funext fun π => ?_))
  simpa only [PMF.monad_map_eq_map] using OracleComp.run_interpret_readOnly
    (fun q (π : Equiv.Perm α) => PMF.pure (evalPerm π q)) program π

/-- **Uniform random permutation equals lazy bidirectional sampling**: sampling a uniform
permutation `π ← PMF.uniformOfFintype (Equiv.Perm α)` and answering bidirectional queries via
`evalPerm π` has the exact same output distribution as running `answer` from the empty cache
`[]`. -/
theorem uniform_interpret_eq_lazy {β : Type} (program : OracleComp (PermOracleSpec α) β) :
    (do
      let π ← PMF.uniformOfFintype (Equiv.Perm α)
      OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) program) =
    ((OracleComp.interpret answer program).run []).map Prod.fst := by
  have h := congrArg (PMF.map Prod.fst)
    (run_interpret_answer_complete program [] isPartialBijection_nil)
  simpa only [pmf_norm, complete_nil, PMF.map, PMF.bind_const] using h.symm

/-! ### Deduplication and forward-only memoization correspondences -/

/-- Interpreting a `bidirDedupStep`-wrapped program against i.i.d. uniform answers from `α` produces
the exact same joint result and cache distribution as `forgetfulAnswer`. -/
theorem interpret_run_bidirDedupStep_uniformOfFintype {β : Type}
    (program : OracleComp (PermOracleSpec α) β) (cache : Cache α) :
    OracleComp.interpret (fun _ : PermQuery α => PMF.uniformOfFintype α)
      ((OracleComp.interpret bidirDedupStep program).run cache) =
    (OracleComp.interpret forgetfulAnswer program).run cache := by
  induction program using OracleComp.induction generalizing cache with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    simp only [interp_norm, StateT.run_bind, Probability.PMF.monad_bind_eq_bind,
      show (bidirDedupStep q).run cache = bidirDedupStep q cache from rfl,
      show (forgetfulAnswer q).run cache = forgetfulAnswer q cache from rfl]
    cases h : cachedAnswer cache q
    · simp only [bidirDedupStep_of_cachedAnswer_eq_none h,
        forgetfulAnswer_of_cachedAnswer_eq_none h, interp_norm, pmf_norm]
      exact congrArg _ (funext fun a => ih a _)
    · simp only [bidirDedupStep_of_cachedAnswer_eq_some h,
        forgetfulAnswer_of_cachedAnswer_eq_some h, interp_norm, pmf_norm]
      exact ih _ _

/-- Interpreting `bidirDedup program` against i.i.d. uniform answers from `α` produces the exact
same joint result and cache distribution as `(OracleComp.interpret forgetfulAnswer program).run []`.
-/
theorem interpret_bidirDedup_uniformOfFintype {β : Type}
    (program : OracleComp (PermOracleSpec α) β) :
    OracleComp.interpret (fun _ : PermQuery α => PMF.uniformOfFintype α)
      (bidirDedup program) =
    (OracleComp.interpret forgetfulAnswer program).run [] :=
  interpret_run_bidirDedupStep_uniformOfFintype program []

/-- On forward-only programs (`liftForward`), `forgetfulAnswer` never queries `invLookup`, so its
joint result and cache distribution is identical to `memoize (fun _ => PMF.uniformOfFintype α)`. -/
theorem run_interpret_forgetfulAnswer_liftForward {β : Type}
    (program : OracleComp (fun _ : α => α) β) (cache : Cache α) :
    (OracleComp.interpret forgetfulAnswer (liftForward program)).run cache =
      (OracleComp.interpret (memoize (fun _ : α => PMF.uniformOfFintype α)) program).run cache := by
  rw [liftForward, OracleComp.interpret_interpret]
  congr 2
  funext x c
  cases h : c.lookup x
  · simp [forgetfulAnswer_forward_of_none h, memoize_of_none, h, PMF.map, pmf_norm]
  · simp [forgetfulAnswer_forward_of_some h, memoize_of_some, h]

/-! ### Quadratic collision bound and bidirectional switching lemma -/

/-- Over an `n`-query-bounded program starting from `(cache, false)`, `forgetfulWithBad` reaches
`bad = true` with probability at most `(n * cache.length + n.choose 2) * |α|⁻¹`. -/
theorem toOuterMeasure_bad_forgetfulWithBad_le {β : Type}
    {program : OracleComp (PermOracleSpec α) β} {n : ℕ}
    (hn : IsQueryBounded program n) (cache : Cache α) :
    ((OracleComp.interpret forgetfulWithBad program).run (cache, false)).toOuterMeasure
      {x | let (_, _, bad) := x; bad = true} ≤
      (n * cache.length + n.choose 2 : ℕ) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  refine OracleComp.toOuterMeasure_bad_choose_two_le (bad := fun st : Cache α × Bool => st.2 = true)
    (fun st : Cache α × Bool => st.1.length) (Fintype.card α : ℝ≥0∞)⁻¹ ?_ ?_ hn Bool.false_ne_true
  · rintro q ⟨c, _ | _⟩ hb
    · exact toOuterMeasure_bad_forgetfulWithBad_step_le q c
    · exact (hb rfl).elim
  · rintro q ⟨c, b⟩ _ ⟨a, c', b'⟩ hp _
    rcases mem_support_forgetfulWithBad hp with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp

private theorem toOuterMeasure_bad_forgetfulWithBad_nil_le {β : Type}
    {program : OracleComp (PermOracleSpec α) β} {Q : ℕ} (hQ : IsQueryBounded program Q) :
    ((OracleComp.interpret forgetfulWithBad program).run ([], false)).toOuterMeasure
      {x | let (_, _, bad) := x; bad = true} ≤
      (Q.choose 2 : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simpa only [List.length_nil, mul_zero, zero_add] using
    toOuterMeasure_bad_forgetfulWithBad_le hQ []

/-- **Bidirectional random-permutation switching inequality (`ℝ≥0∞`, one-sided)**: for any
`Q`-query adaptive program, evaluating against a uniform permutation accepts within
`Q.choose 2 * |α|⁻¹` of evaluating against `forgetfulAnswer`. -/
theorem uniformPerm_bind_apply_le_forgetful {β γ : Type}
    {program : OracleComp (PermOracleSpec α) β} {Q : ℕ}
    (hQ : IsQueryBounded program Q) (next : β → PMF γ) (c : γ) :
    ((do
      let π ← PMF.uniformOfFintype (Equiv.Perm α)
      OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) program).bind next) c ≤
    ((((OracleComp.interpret forgetfulAnswer program).run []).map Prod.fst).bind next) c +
      (Q.choose 2 : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniform_interpret_eq_lazy, ← run_interpret_exactWithBad_map_fst program [] false,
    ← run_interpret_forgetfulWithBad_map_fst program [] false]
  simp only [pmf_norm]
  exact ((identicalUntilBad_exactWithBad_forgetfulWithBad.bind_apply_le program ([], false)
    (fun x => next x.1) c).trans_eq
    (by rw [identicalUntilBad_exactWithBad_forgetfulWithBad.bad_eq])).trans
    (add_le_add le_rfl (toOuterMeasure_bad_forgetfulWithBad_nil_le hQ))

/-- **Reverse bidirectional random-permutation switching inequality (`ℝ≥0∞`, one-sided)**: for any
`Q`-query adaptive program, evaluating against `forgetfulAnswer` accepts within
`Q.choose 2 * |α|⁻¹` of evaluating against a uniform permutation. -/
theorem forgetfulAnswer_bind_apply_le_uniformPerm {β γ : Type}
    {program : OracleComp (PermOracleSpec α) β} {Q : ℕ}
    (hQ : IsQueryBounded program Q) (next : β → PMF γ) (c : γ) :
    ((((OracleComp.interpret forgetfulAnswer program).run []).map Prod.fst).bind next) c ≤
    ((do
      let π ← PMF.uniformOfFintype (Equiv.Perm α)
      OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) program).bind next) c +
      (Q.choose 2 : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniform_interpret_eq_lazy, ← run_interpret_exactWithBad_map_fst program [] false,
    ← run_interpret_forgetfulWithBad_map_fst program [] false]
  simp only [pmf_norm]
  exact (identicalUntilBad_exactWithBad_forgetfulWithBad.symm.bind_apply_le program ([], false)
    (fun x => next x.1) c).trans (add_le_add le_rfl (toOuterMeasure_bad_forgetfulWithBad_nil_le hQ))

private theorem forgetfulWithBad_step_good (q : PermQuery α) (c c' : Cache α) (a : α)
    (hmem : (a, (c', false)) ∈ (forgetfulWithBad q (c, false)).support)
    (hp1 : c.Pairwise (fun x y => x.1 ≠ y.1)) (hp2 : c.Pairwise (fun x y => x.2 ≠ y.2)) :
    c'.Pairwise (fun x y => x.1 ≠ y.1) ∧ c'.Pairwise (fun x y => x.2 ≠ y.2) ∧
      c'.length ≤ c.length + 1 := by
  rcases mem_support_forgetfulWithBad hmem with ⟨_, rfl, _⟩ | ⟨hq, rfl, hbad⟩
  · exact ⟨hp1, hp2, Nat.le_succ _⟩
  · obtain ⟨h1, h2⟩ := lookup_and_invLookup_toCacheEntry_eq_none hq (by simpa using hbad.symm)
    exact ⟨List.pairwise_cons.mpr ⟨fun e he => (lookup_eq_none_iff.mp h1 e he).symm, hp1⟩,
      List.pairwise_cons.mpr ⟨fun e he => (invLookup_eq_none_iff.mp h2 e he).symm, hp2⟩, le_rfl⟩

private theorem forgetfulWithBad_pairwise_and_length_le {β : Type}
    {program : OracleComp (PermOracleSpec α) β} {n : ℕ}
    (hn : IsQueryBounded program n) {c c' : Cache α} {a : β}
    (hp1 : c.Pairwise (fun x y => x.1 ≠ y.1)) (hp2 : c.Pairwise (fun x y => x.2 ≠ y.2))
    (hmem : (a, (c', false)) ∈
      ((OracleComp.interpret forgetfulWithBad program).run (c, false)).support) :
    c'.Pairwise (fun x y => x.1 ≠ y.1) ∧ c'.Pairwise (fun x y => x.2 ≠ y.2) ∧
      c'.length ≤ c.length + n := by
  induction hn generalizing c with
  | pure b n =>
    supp_cases hmem [OracleComp.run_interpret_pure]
    exact ⟨hp1, hp2, Nat.le_add_right _ _⟩
  | liftBind q cont n _ ih =>
    supp_cases hmem [interp_norm, pmf_norm] with ⟨⟨r, c₁, false | true⟩, hstep, hcont⟩
    · obtain ⟨hp1', hp2', hlen₁⟩ := forgetfulWithBad_step_good q c c₁ r hstep hp1 hp2
      obtain ⟨hp1'', hp2'', hlen₂⟩ := ih r hp1' hp2' hcont
      exact ⟨hp1'', hp2'', by omega⟩
    · exact Bool.noConfusion (bad_of_mem_support_run
        identicalUntilBad_exactWithBad_forgetfulWithBad.absorb_second (cont r) rfl _ hcont)

/-- Any final-cache event `P` under `forgetfulAnswer` on a `Q`-query-bounded program has
probability at most that of `(c.Pairwise (fun a b => a.1 ≠ b.1) ∧ c.Pairwise (fun a b => a.2 ≠ b.2)
∧ c.length ≤ Q) ∧ P c` plus the `Q.choose 2 * |α|⁻¹` collision probability of
`forgetfulWithBad`. -/
theorem toOuterMeasure_forgetfulAnswer_le_pairwise_and_length_le_add {β : Type}
    {program : OracleComp (PermOracleSpec α) β} {Q : ℕ}
    (hQ : IsQueryBounded program Q) (P : Cache α → Prop) :
    ((OracleComp.interpret forgetfulAnswer program).run []).toOuterMeasure {x | P x.2} ≤
      ((OracleComp.interpret forgetfulAnswer program).run []).toOuterMeasure
        {x | (x.2.Pairwise (fun a b => a.1 ≠ b.1) ∧
          x.2.Pairwise (fun a b => a.2 ≠ b.2) ∧ x.2.length ≤ Q) ∧ P x.2} +
      (Q.choose 2 : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [← run_interpret_forgetfulWithBad_map_fst program [] false,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (add_le_add le_rfl (toOuterMeasure_bad_forgetfulWithBad_nil_le hQ))
  refine (PMF.toOuterMeasure_mono _ ?_).trans (MeasureTheory.measure_union_le _ _)
  rintro ⟨a, c, false | true⟩ ⟨hP, hmem⟩
  · obtain ⟨hp1, hp2, hlen⟩ := forgetfulWithBad_pairwise_and_length_le hQ .nil .nil hmem
    exact Or.inl ⟨⟨hp1, hp2, by simpa using hlen⟩, hP⟩
  · exact Or.inr rfl

/-- **Bidirectional random-permutation switching bound (`ℝ`, two-sided, [BonehShoup2023],
Section 4.7)**: for any `Q`-query adaptive program, the output distributions under a uniform
permutation `π ← PMF.uniformOfFintype (Equiv.Perm α)` and under the forgetful lazy sampler
`forgetfulAnswer` differ in probability on every event by at most `Q.choose 2 / |α|`. -/
theorem abs_sub_uniformPerm_forgetful_le {β γ : Type}
    {program : OracleComp (PermOracleSpec α) β} {Q : ℕ}
    (hQ : IsQueryBounded program Q) (next : β → PMF γ) (c : γ) :
    |(((do
        let π ← PMF.uniformOfFintype (Equiv.Perm α)
        OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) program).bind next) c).toReal -
      (((((OracleComp.interpret forgetfulAnswer program).run []).map
        Prod.fst).bind next) c).toReal| ≤
      (Q.choose 2 : ℝ) * (Fintype.card α : ℝ)⁻¹ := by
  have h1 := uniformPerm_bind_apply_le_forgetful hQ next c
  have h2 := forgetfulAnswer_bind_apply_le_uniformPerm hQ next c
  ennreal_to_real at h1 h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **The ideal-experiment PRP/PRF switching lemma (`ℝ`, two-sided, [BonehShoup2023], Section 4.4.3,
Attack Game 4.3 and Theorem 4.6)**: for any `Q`-query forward-only adaptive program
`program : OracleComp (fun _ : α => α) β`, the acceptance probabilities under a uniformly random
permutation `π ← PMF.uniformOfFintype (Equiv.Perm α)` and under a uniformly random function
`f ← PMF.uniformOfFintype (α → α)` differ by at most `Q.choose 2 / |α|`. -/
theorem abs_sub_uniformPerm_uniformFunc_le {β γ : Type}
    {program : OracleComp (fun _ : α => α) β} {Q : ℕ}
    (hQ : IsQueryBounded program Q) (next : β → PMF γ) (c : γ) :
    |(((do
        let π ← PMF.uniformOfFintype (Equiv.Perm α)
        OracleComp.interpret (fun x => PMF.pure (π x)) program).bind next) c).toReal -
      (((do
        let f ← PMF.uniformOfFintype (α → α)
        OracleComp.interpret (fun x => PMF.pure (f x)) program).bind next) c).toReal| ≤
      (Q.choose 2 : ℝ) * (Fintype.card α : ℝ)⁻¹ := by
  have hfunc : ((OracleComp.interpret forgetfulAnswer (liftForward program)).run []).map Prod.fst =
      (do
        let f ← PMF.uniformOfFintype (α → α)
        OracleComp.interpret (fun x => PMF.pure (f x)) program) := by
    rw [run_interpret_forgetfulAnswer_liftForward, ← RandomOracle.interpret_eq_memoize,
      Probability.PMF.pi_uniformOfFintype]
  simpa only [interpret_evalPerm_liftForward, hfunc] using
    abs_sub_uniformPerm_forgetful_le (isQueryBounded_liftForward hQ) next c

/-! ### Uniform-permutation rerandomization and marginal uniformity -/

/-- Swapping `π x₀` with an independent uniform element `y` leaves a uniformly random permutation
invariant in distribution. -/
theorem uniformPerm_swap_eq_uniform (x₀ : α) :
    ((PMF.uniformOfFintype (Equiv.Perm α)).bind fun π =>
      (PMF.uniformOfFintype α).map fun y => Equiv.swap (π x₀) y * π) =
      PMF.uniformOfFintype (Equiv.Perm α) := by
  let swap : Equiv.Perm α × α → Equiv.Perm α × α := fun p => (Equiv.swap (p.1 x₀) p.2 * p.1, p.1 x₀)
  have hswap : Function.Involutive swap := fun ⟨π, y⟩ => by
    simp [swap, Equiv.swap_comm, ← mul_assoc]
  exact Probability.PMF.uniformOfFintype_bind_map_fst_equiv hswap.toPerm

/-- Evaluating a uniformly random permutation at a fixed point `x₀` yields a uniformly random
element of `α`. -/
theorem uniformPerm_map_apply_eq_uniform (x₀ : α) :
    (PMF.uniformOfFintype (Equiv.Perm α)).map (fun π => π x₀) = PMF.uniformOfFintype α := by
  rw [← uniformPerm_swap_eq_uniform x₀, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    PMF.bind_const]
  exact PMF.map_id _

end Finite

end Cslib.RandomPermutation
