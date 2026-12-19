/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.RandomPermutation.Basic
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomPermutation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind

/-!
# Hitting a hidden target through a uniformly random permutation

A program making at most `t` queries `(x, c)` answered by `H (π x, c)`, where `π` is a uniformly
random permutation of a finite type `α`, makes some query with `π x = target` with probability at
most `t / Fintype.card α`. The bound holds for every `t`, including `t ≥ Fintype.card α`. The proof
simulates `π` lazily with `Cslib.RandomPermutation.answer` and charges each fresh answer the
probability `1 / |unusedRange cache|` of equalling `target`.

## Main definitions

* `Cslib.RandomPermutation.permHitOracle`: the oracle answering `(x, c)` with `H (π x, c)` and
  raising its sticky bad flag once `π x = target`.

## Main results

* `Cslib.RandomPermutation.unusedRange_cons`: recording `(x, y)` removes `y` from the unused range.
* `Cslib.RandomPermutation.perm_hit_le`: averaged over a uniform `π`, a `t`-query program raises
  the bad flag of `permHitOracle H π target` with probability at most `t / Fintype.card α`.
-/

public section

namespace Cslib.RandomPermutation

open Probability OracleComp
open scoped ENNReal

variable {α β γ δ : Type} [Fintype α] [DecidableEq α]

/-- Recording `(x, y)` removes `y` from the unused range. -/
theorem unusedRange_cons (cache : Cache α) (x y : α) :
    unusedRange ((x, y) :: cache) = (unusedRange cache).erase y := by
  ext z
  simp [invLookup_eq_none_iff, ne_comm]

/-- Answer `(x, c)` with `H (π x, c)` and raise the sticky bad flag once `π x = target`. -/
@[expose] noncomputable def permHitOracle (H : α × β → γ) (π : Equiv.Perm α) (target : α) :
    (q : α × β) → StateT (Unit × Bool) PMF γ :=
  withBadFlag fun q _ => PMF.pure (H (π q.1, q.2), ((), decide (π q.1 = target)))

variable [Nonempty α]

/-- `permHitOracle` with the permutation sampled lazily by `answer`. -/
private noncomputable def lazyHitOracle (H : α × β → γ) (target : α) :
    (q : α × β) → StateT (Cache α × Bool) PMF γ
  | (x, c), (cache, bad) =>
    (answer (.forward x) cache).map fun (y, cache') =>
      (H (y, c), (cache', bad || decide (y = target)))

/-- The lazy oracle raises its flag with the same law as `permHitOracle` under a uniform `π`. -/
private theorem runWith_lazyHitOracle_eq_perm (H : α × β → γ) (target : α)
    (prog : ProbOracleComp (fun _ : α × β => γ) δ) :
    (ProbOracleComp.runWith (lazyHitOracle H target) prog ([], false)).map (fun z => z.2.2) =
      (PMF.uniformOfFintype (Equiv.Perm α)).bind fun π =>
        (ProbOracleComp.runWith (permHitOracle H π target) prog ((), false)).map
          (fun z => z.2.2) := by
  let oracle' : (α × β) → StateT (Bool × Equiv.Perm α) PMF γ :=
    fun q (b, π) => PMF.pure (H (π q.1, q.2), (b || decide (π q.1 = target), π))
  let relate : Cache α × Bool → PMF (Bool × Equiv.Perm α) :=
    fun (cache, b) => (complete cache).map fun π => (b, π)
  have hsim := ProbOracleComp.runWith_simulation_of_invariant (lazyHitOracle H target) oracle'
    relate (fun st => IsPartialBijection st.1)
    (fun ⟨x, _⟩ ⟨cache, _⟩ hbij _ ⟨cache', _⟩ hmem => by
      simp only [lazyHitOracle, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨_, ha, heq⟩
      cases heq
      exact answer_preserve_isPartialBijection (.forward x) cache hbij _ _ ha)
    (fun ⟨x, c⟩ ⟨cache, b⟩ hbij => by
      simpa only [lazyHitOracle, relate, oracle', PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, evalPerm] using congrArg (PMF.map fun
          p : α × Equiv.Perm α => (H (p.1, c), (b || decide (p.1 = target), p.2)))
        (answer_complete (.forward x) cache hbij))
    prog ([], false) isPartialBijection_nil
  have hproj := congrArg (PMF.map fun (_, b, _) => b) hsim
  simp only [relate, complete_nil, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def, show ∀ (p : PMF (Equiv.Perm α)) (b : Bool),
      p.map (fun _ => b) = PMF.pure b from fun p b => p.map_const b] at hproj
  refine hproj.trans (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun π _ => ?_)
  simpa only [PMF.map_comp, Function.comp_def] using congrArg (PMF.map fun (_, _, b) => b)
    (ProbOracleComp.runWith_map_state_of_invariant oracle' (permHitOracle H π target)
      (fun st => ((), st.1)) (fun st => st.2 = π)
      (fun _ _ hπ _ _ hmem => by
        simp only [oracle', PMF.mem_support_pure_iff] at hmem
        cases hmem
        exact hπ)
      (fun q ⟨b, _⟩ hπ => by
        dsimp only at hπ
        subst hπ
        simp [oracle', permHitOracle, withBadFlag]) prog (false, π) rfl)

/-- From a partial bijection whose range avoids `target`, a `t`-query program raises the lazy
oracle's flag with probability at most `t / |unusedRange cache|`. -/
private theorem lazyHitOracle_hit_le (H : α × β → γ) (target : α)
    (prog : ProbOracleComp (fun _ : α × β => γ) δ) :
    ∀ (t : ℕ) (_ : prog.IsQueryBounded t)
      (cache : Cache α) (_ : IsPartialBijection cache) (_ : ∀ e ∈ cache, e.2 ≠ target),
      (ProbOracleComp.runWith (lazyHitOracle H target) prog (cache, false)).toOuterMeasure
          {z | z.2.2 = true} ≤ (t : ℝ≥0∞) / ((unusedRange cache).card : ℝ≥0∞) := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro t _ cache _ _
    simp [ProbOracleComp.runWith_pure]
  | sample_bind k cont ih =>
    intro t ht cache hbij hmiss
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_unifFin,
      PMF.bind_map]
    rw [ProbOracleComp.sample_unifFin] at ht
    exact Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun i =>
      ih i t (by simpa using (OracleComp.IsCostBounded.liftBind_iff.mp ht).2 i) cache hbij hmiss
  | query_bind q cont ih =>
    rcases q with ⟨x, ch⟩
    intro t ht cache hbij hmiss
    rcases OracleComp.IsCostBounded.liftBind_iff.mp ht with ⟨h1t, hcont⟩
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (by simpa using h1t)
    have ht' : ∀ d, ProbOracleComp.IsQueryBounded (cont d) t' := by simpa using hcont
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    cases hlook : cache.lookup x with
    | some y =>
      simp only [lazyHitOracle, answer_of_cachedAnswer_eq_some (q := .forward x) hlook,
        PMF.pure_map, PMF.pure_bind, Bool.false_or,
        decide_eq_false (hmiss (x, y) (mem_of_lookup_eq_some hlook))]
      exact (ih (H (y, ch)) t' (ht' _) cache hbij hmiss).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
    | none =>
      let rem := unusedRange cache
      have hi : target ∈ rem := mem_unusedRange_iff.mpr (invLookup_eq_none_iff.mpr hmiss)
      simp only [lazyHitOracle, answer_of_cachedAnswer_eq_none (q := .forward x) hlook
        (hbij.unusedRange_nonempty hlook), PMF.map_comp, Function.comp_def, PMF.bind_map,
        Bool.false_or, PMF.toOuterMeasure_bind_apply, tsum_fintype, freshAnswers,
        PMF.uniformOfFinset_apply, ite_mul, zero_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
      rw [← Finset.add_sum_erase rem _ hi]
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (PMF.toOuterMeasure_le_one _ _)
        (Finset.sum_le_sum (g := fun _ => (t' : ℝ≥0∞) / ((rem.card - 1 : ℕ) : ℝ≥0∞))
          fun y hy => by
            rw [show (rem.card - 1 : ℕ) = (unusedRange ((x, y) :: cache)).card by
              rw [unusedRange_cons, Finset.card_erase_of_mem (Finset.mem_of_mem_erase hy)]]
            simpa [Finset.ne_of_mem_erase hy] using ih (H (y, ch)) t' (ht' _) ((x, y) :: cache)
              (hbij.cons_of_lookup_eq_none hlook
                (mem_unusedRange_iff.mp (Finset.mem_of_mem_erase hy)))
              (List.forall_mem_cons.mpr ⟨Finset.ne_of_mem_erase hy, hmiss⟩))) zero_le) ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul,
        ENNReal.div_eq_inv_mul (a := ((t' + 1 : ℕ) : ℝ≥0∞)), add_comm 1 _]
      refine mul_le_mul_of_nonneg_left (le_trans (add_le_add_left ?_ 1)
        (by simp : (t' : ℝ≥0∞) + 1 ≤ ((t' + 1 : ℕ) : ℝ≥0∞))) zero_le
      by_cases h0 : rem.card - 1 = 0
      · simp [h0]
      · rw [mul_comm, ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top _)]

/-- Averaged over a uniformly random permutation `π` of `α`, a program making at most `t` queries
to `permHitOracle H π target` raises its bad flag with probability at most `t / Fintype.card α`. -/
theorem perm_hit_le (H : α × β → γ) (target : α) (prog : ProbOracleComp (fun _ : α × β => γ) δ)
    (t : ℕ) (ht : prog.IsQueryBounded t) :
    ((PMF.uniformOfFintype (Equiv.Perm α)).bind fun π =>
      ProbOracleComp.runWith (permHitOracle H π target) prog ((), false)).toOuterMeasure
        {z | FlagBad z.2} ≤ (t : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  rw [show {z : δ × Unit × Bool | FlagBad z.2} = (fun z => z.2.2) ⁻¹' {true} from rfl,
    ← PMF.toOuterMeasure_map_apply, PMF.map_bind, ← runWith_lazyHitOracle_eq_perm H target,
    PMF.toOuterMeasure_map_apply]
  exact (lazyHitOracle_hit_le H target prog t ht [] isPartialBijection_nil (by simp)).trans_eq
    (by simp [unusedRange])

end Cslib.RandomPermutation
