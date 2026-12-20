/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Sampler
public import CslibFrontier.Languages.Probabilistic.ExpectReal
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixed-rate replica analysis for `#NFA`

Under a deterministic rate schedule `rates : ℕ → Fin x.states → ℚ`, a single replica of the
`#NFA` sampler in `Cslib.Complexity.SharpNFA` propagates word lists layer by layer using
independent per-extension thinning (`normalize`) from each word's unique canonical predecessor
(`Instance.predecessor`). Coupling these fixed-rate bounds to `runClippedCore` is tracked in
cslib-frontier #9669.

## Main definitions

* `Cslib.Complexity.SharpNFA.stateWords`, `Cslib.Complexity.SharpNFA.stateWordCount`: exact set
  and count of length-`t` words reaching state `j`.
* `Cslib.Complexity.SharpNFA.canonicalAncestor`,
  `Cslib.Complexity.SharpNFA.canonicalPrefixExtensions`: canonical predecessor chain and prefix
  fibers.
* `Cslib.Complexity.SharpNFA.ValidRateSchedule`: positivity, unit-interval, initial-rate, and
  transition-monotonicity invariants for a fixed rate schedule.
* `Cslib.Complexity.SharpNFA.fixedCandidates`, `Cslib.Complexity.SharpNFA.fixedLayerUncapped`,
  `Cslib.Complexity.SharpNFA.fixedReplicaPrefix`,
  `Cslib.Complexity.SharpNFA.fixedReplicaUncapped`, `Cslib.Complexity.SharpNFA.clipPi`,
  `Cslib.Complexity.SharpNFA.fixedReplicaClippedPrefix`,
  `Cslib.Complexity.SharpNFA.fixedReplicaClipped`,
  `Cslib.Complexity.SharpNFA.totalReplicaSamples`: uncapped and per-replica clipped fixed-rate
  samplers matching `sampleState` and `clippedLayer`.

## Main results

* `Cslib.Complexity.SharpNFA.prefix_ext_card_mul_le`: canonical-prefix fiber counting inequality.
* `Cslib.Complexity.SharpNFA.mem_support_fixedReplicaUncapped`: `Nodup` and `stateWords` support
  invariant for `fixedReplicaUncapped`.
* `Cslib.Complexity.SharpNFA.mem_prob_fixedReplicaUncapped`,
  `Cslib.Complexity.SharpNFA.expectReal_length_fixedReplicaUncapped`: fixed-rate marginal and
  expected list length (step toward [MeelDeColnet2025, §5, Lemma 5.1]).
* `Cslib.Complexity.SharpNFA.pair_prob_fixedReplicaUncapped`,
  `Cslib.Complexity.SharpNFA.variance_fixedReplicaUncapped_le`: canonical-prefix pairwise
  inclusion identity and variance bound (step toward [MeelDeColnet2025, §5, Lemma 5.3]).
* `Cslib.Complexity.SharpNFA.prob_cap_le_totalReplicaSamples_le`,
  `Cslib.Complexity.SharpNFA.abs_prob_fixedReplicaClipped_sub_uncapped_le`: per-replica sample-count
  Markov bound ([MitzenmacherUpfal2017, §3.1]) and event-probability perturbation bound.

## References

* [MeelDeColnet2025] Kuldeep S. Meel and Alexis de Colnet, *Towards Practical FPRAS for #NFA:
  Exploiting the Power of Dependence*, PACMMOD 3(2), 2025, §5 (Lemmas 5.1 and 5.3).
* [MitzenmacherUpfal2017] Michael Mitzenmacher and Eli Upfal, *Probability and Computing:
  Randomization and Probabilistic Techniques in Algorithms and Data Analysis*, 2nd ed.,
  Cambridge University Press, 2017, §3.1.
-/

public section

namespace Cslib.Complexity.SharpNFA

open scoped BigOperators ENNReal
open Cslib.Automata

/-! ### State-level word counts and canonical ancestors -/

/-- All Boolean words of length `t` reaching state `j`. -/
@[expose] def stateWords (x : Instance) (t : ℕ) (j : Fin x.states) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin t → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩).filter
    fun w => x.reachable w j

/-- A word belongs to `stateWords x t j` iff it has length `t` and reaches `j`. -/
@[simp] theorem mem_stateWords {x : Instance} {t : ℕ} {j : Fin x.states} {w : List Bool} :
    w ∈ stateWords x t j ↔ w.length = t ∧ x.reachable w j = true := by
  simp only [stateWords, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact and_congr_left fun _ => ⟨fun ⟨_, hf⟩ => hf ▸ List.length_ofFn, fun hlen =>
    ⟨fun i => w[i.val]'(hlen.symm ▸ i.isLt), List.ext_getElem (by simp [hlen]) (by simp)⟩⟩

/-- Number of distinct words of length `t` reaching state `j`. -/
@[expose] def stateWordCount (x : Instance) (t : ℕ) (j : Fin x.states) : ℕ :=
  (stateWords x t j).card

/-- Function-indexed representation of `stateWordCount`. -/
theorem stateWordCount_eq_filter_card (x : Instance) (t : ℕ) (j : Fin x.states) :
    stateWordCount x t j =
      (Finset.univ.filter fun w : Fin t → Bool => x.reachable (List.ofFn w) j).card := by
  simp [stateWordCount, stateWords, Finset.filter_map]

/-- At length `x.length` and state `x.accept`, `stateWordCount` equals `acceptedWordCount`. -/
theorem stateWordCount_accept (x : Instance) :
    stateWordCount x x.length x.accept = acceptedWordCount x :=
  stateWordCount_eq_filter_card x x.length x.accept

/-- At length zero, only `x.start` is reached, and only by the empty word. -/
theorem stateWords_zero (x : Instance) (j : Fin x.states) :
    stateWords x 0 j = if j = x.start then {[]} else ∅ := by
  ext w
  split_ifs with hj
  · subst hj
    cases w <;> simp [Instance.reachable]
  · cases w <;> simp [Instance.reachable, Ne.symm hj]

/-- At length zero, `stateWordCount` is `1` at `x.start` and `0` elsewhere. -/
theorem stateWordCount_zero (x : Instance) (j : Fin x.states) :
    stateWordCount x 0 j = if j = x.start then 1 else 0 := by
  rw [stateWordCount, stateWords_zero]
  split_ifs <;> simp

/-- `stateWordCount x t j` is positive iff `x.reachableAtLength t j` holds. -/
theorem stateWordCount_pos_iff (x : Instance) (t : ℕ) (j : Fin x.states) :
    0 < stateWordCount x t j ↔ x.reachableAtLength t j = true := by
  rw [stateWordCount, Finset.card_pos, Instance.reachableAtLength_iff]
  simp only [Finset.Nonempty, mem_stateWords, Instance.reachable_iff]

/-- Walk `d` steps backward from state `j` along the canonical first-predecessor chain of `w`. -/
@[expose] def canonicalAncestor (x : Instance) :
    List Bool → Fin x.states → ℕ → Option (Fin x.states)
  | _, j, 0 => some j
  | w, j, d + 1 =>
    match w.getLast? with
    | none => none
    | some b =>
      (x.predecessor (x.reachable w.dropLast) b j).bind fun i =>
        canonicalAncestor x w.dropLast i d

private theorem exists_canonical_pred {x : Instance} {t : ℕ} {j : Fin x.states} {w : List Bool}
    (hw : w ∈ stateWords x (t + 1) j) :
    ∃ u b i, w = u ++ [b] ∧ x.predecessor (x.reachable u) b j = some i ∧
      u ∈ stateWords x t i ∧ x.transition i b j = true := by
  obtain ⟨hlen, hreach⟩ := mem_stateWords.mp hw
  have hne : w ≠ [] := List.ne_nil_of_length_pos (hlen ▸ Nat.succ_pos t)
  have hsplit := (List.dropLast_append_getLast hne).symm
  rw [hsplit, Instance.reachable_append] at hreach
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hreach
  have hs : x.reachable w.dropLast i = true ∧ x.transition i (w.getLast hne) j = true := by
    simpa only [Bool.and_eq_true] using List.find?_some hi
  exact ⟨w.dropLast, w.getLast hne, i, hsplit, hi, mem_stateWords.mpr ⟨by simp [hlen], hs.1⟩, hs.2⟩

/-- Every word in `stateWords x t j` has a unique canonical ancestor at every prefix length
`k ≤ t`, reached by `w.take k`, with an automaton run along `w.drop k` to `j`. -/
theorem exists_canonicalAncestor {x : Instance} {t : ℕ} {j : Fin x.states} {w : List Bool}
    (hw : w ∈ stateWords x t j) {k : ℕ} (hk : k ≤ t) :
    ∃ u : Fin x.states, canonicalAncestor x w j (t - k) = some u ∧
      w.take k ∈ stateWords x k u ∧ x.automaton.MTr u (w.drop k) j := by
  induction t generalizing j w with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (mem_stateWords.mp hw).1
    exact ⟨j, rfl, hw, LTS.MTr.refl⟩
  | succ t ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hlen := (mem_stateWords.mp hw).1.le
      exact ⟨j, by simp [canonicalAncestor], by rwa [List.take_of_length_le hlen],
        by rw [List.drop_of_length_le hlen, LTS.MTr.nil_iff]⟩
    · obtain ⟨u, b, i, rfl, hpred, hu, htr⟩ := exists_canonical_pred hw
      obtain ⟨v, hv_anc, hv_take, hv_mtr⟩ := ih hu (Nat.lt_succ_iff.mp hlt)
      have hulen : k ≤ u.length := (mem_stateWords.mp hu).1.symm ▸ Nat.lt_succ_iff.mp hlt
      refine ⟨v,
        by simpa [Nat.succ_sub (Nat.lt_succ_iff.mp hlt), canonicalAncestor, hpred] using hv_anc,
        by simpa [List.take_append_of_le_length hulen] using hv_take, ?_⟩
      rw [List.drop_append_of_le_length hulen, LTS.MTr.append_iff]
      exact ⟨i, hv_mtr, by simpa [LTS.MTr.singleton_iff, Instance.automaton] using htr⟩

/-- Words in `stateWords x t j` with length-`k` prefix `p` and canonical ancestor `u` at `k`. -/
@[expose] def canonicalPrefixExtensions (x : Instance) (t : ℕ) (j : Fin x.states)
    (k : ℕ) (p : List Bool) (u : Fin x.states) : Finset (List Bool) :=
  (stateWords x t j).filter fun w => w.take k = p ∧ canonicalAncestor x w j (t - k) = some u

/-- Canonical-prefix fiber counting inequality: splicing any word reaching `(k, u)` with any
suffix in `canonicalPrefixExtensions x t j k p u` yields distinct words reaching `(t, j)`. -/
theorem prefix_ext_card_mul_le {x : Instance} {t k : ℕ} (hk : k ≤ t) {j u : Fin x.states}
    {p : List Bool} :
    (canonicalPrefixExtensions x t j k p u).card * stateWordCount x k u ≤ stateWordCount x t j := by
  rw [stateWordCount, stateWordCount, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun pair => pair.2 ++ pair.1.drop k) ?_ ?_
  · rintro ⟨w, q⟩ hp
    simp only [Finset.mem_coe, Finset.mem_product, canonicalPrefixExtensions,
      Finset.mem_filter] at hp
    obtain ⟨v, hv_anc, _, hv_mtr⟩ := exists_canonicalAncestor hp.1.1 hk
    obtain rfl := Option.some.inj (hv_anc.symm.trans hp.1.2.2)
    exact Finset.mem_coe.mpr (mem_stateWords.mpr
      ⟨by simp [(mem_stateWords.mp hp.2).1, (mem_stateWords.mp hp.1.1).1]; omega,
        (Instance.reachable_iff ..).mpr ((LTS.MTr.append_iff ..).mpr
          ⟨v, (Instance.reachable_iff x q v).mp (mem_stateWords.mp hp.2).2, hv_mtr⟩)⟩)
  · rintro ⟨w1, q1⟩ h1 ⟨w2, q2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, canonicalPrefixExtensions,
      Finset.mem_filter] at h1 h2
    obtain ⟨rfl, hdrop⟩ := List.append_inj heq
      ((mem_stateWords.mp h1.2).1.trans (mem_stateWords.mp h2.2).1.symm)
    exact Prod.ext (by rw [← List.take_append_drop k w1, ← List.take_append_drop k w2,
      h1.1.2.1, h2.1.2.1, hdrop]) rfl

/-! ### Fixed rate schedules and single-replica samplers -/

/-- A valid deterministic rate schedule starts at `1`, stays in `(0, 1]`, and never increases
along automaton transitions. -/
structure ValidRateSchedule (x : Instance) (rates : ℕ → Fin x.states → ℚ) : Prop where
  /-- Initial thinning rate is `1` at every state. -/
  zero : ∀ j, rates 0 j = 1
  /-- Every scheduled rate is strictly positive. -/
  pos : ∀ t j, 0 < rates t j
  /-- Every scheduled rate is at most `1`. -/
  le_one : ∀ t j, rates t j ≤ 1
  /-- Thinning rates are non-increasing along automaton transitions. -/
  mono : ∀ t i b j, x.transition i b j = true → rates (t + 1) j ≤ rates t i

/-- Eligible single-bit extensions into state `j` from one replica's previous layer `prev`
under fixed rates `prevRate`, specializing `candidates` to a single replica. -/
@[expose] def fixedCandidates (x : Instance) (j : Fin x.states) (prevRate : Fin x.states → ℚ)
    (prev : Fin x.states → List (List Bool)) : List (List Bool × ℚ) :=
  candidates x j (Array.ofFn fun i => ⟨prevRate i, #[prev i]⟩) 0

/-- Single uncapped layer transition sampling each state independently via `OracleComp.pi`. -/
@[expose] def fixedLayerUncapped (x : Instance) (prevRate nextRate : Fin x.states → ℚ)
    (prev : Fin x.states → List (List Bool)) : ProbComp (Fin x.states → List (List Bool)) :=
  OracleComp.pi fun j => normalize (nextRate j) (fixedCandidates x j prevRate prev)

/-- Run one uncapped fixed-rate replica for `steps` layers, returning `[]` past `steps`. -/
@[expose] def fixedReplicaPrefix (x : Instance) (rates : ℕ → Fin x.states → ℚ) :
    ℕ → ProbComp (ℕ → Fin x.states → List (List Bool))
  | 0 => pure fun t j => if t = 0 ∧ j = x.start then [[]] else []
  | k + 1 => do
    let trace ← fixedReplicaPrefix x rates k
    let next ← fixedLayerUncapped x (rates k) (rates (k + 1)) (trace k)
    pure fun t => if t = k + 1 then next else trace t

/-- Full uncapped fixed-rate single-replica trace through layer `x.length`. -/
@[expose] def fixedReplicaUncapped (x : Instance) (rates : ℕ → Fin x.states → ℚ) :
    ProbComp (ℕ → Fin x.states → List (List Bool)) :=
  fixedReplicaPrefix x rates x.length

/-- Clipped coordinatewise sampling matching `clippedLayer`: evaluates coordinates `0, …, m - 1`
in order and discards all remaining coordinates once cumulative sample usage reaches `cap`. -/
@[expose] def clipPi (cap : ℕ) : {m : ℕ} → (Fin m → ProbComp (List (List Bool))) → ℕ →
    ProbComp ((Fin m → List (List Bool)) × ℕ)
  | 0, _, used => pure (Fin.elim0, used)
  | _ + 1, progs, used =>
    if used < cap then do
      let ws ← progs 0
      if used + ws.length < cap then
        let (rest, u') ← clipPi cap (fun i => progs i.succ) (used + ws.length)
        pure (Fin.cons ws rest, u')
      else pure (fun _ => [], cap)
    else pure (fun _ => [], cap)

/-- Run one clipped fixed-rate replica for `steps` layers, tracking cumulative usage from `1`. -/
@[expose] def fixedReplicaClippedPrefix (x : Instance) (cap : ℕ)
    (rates : ℕ → Fin x.states → ℚ) :
    ℕ → ProbComp ((ℕ → Fin x.states → List (List Bool)) × ℕ)
  | 0 => pure (fun t j => if t = 0 ∧ j = x.start then [[]] else [], 1)
  | k + 1 => do
    let (trace, used) ← fixedReplicaClippedPrefix x cap rates k
    let (next, used') ← clipPi cap
      (fun j => normalize (rates (k + 1) j) (fixedCandidates x j (rates k) (trace k))) used
    pure (fun t => if t = k + 1 then next else trace t, used')

/-- Full clipped fixed-rate single-replica trace through layer `x.length`. -/
@[expose] def fixedReplicaClipped (x : Instance) (cap : ℕ) (rates : ℕ → Fin x.states → ℚ) :
    ProbComp (ℕ → Fin x.states → List (List Bool)) :=
  Prod.fst <$> fixedReplicaClippedPrefix x cap rates x.length

/-- Total cumulative samples across layers `0, …, x.length` (including `[[]]` at layer `0`). -/
@[expose] def totalReplicaSamples (x : Instance) (S : ℕ → Fin x.states → List (List Bool)) : ℕ :=
  1 + ∑ t ∈ Finset.range x.length, ∑ j : Fin x.states, (S (t + 1) j).length

/-! ### Support invariants and coordinate marginal -/

private theorem normalize_cons (rho : ℚ) (w : List Bool) (prior : ℚ)
    (tl : List (List Bool × ℚ)) :
    normalize rho ((w, prior) :: tl) = (do
      let keep ← ProbComp.bernoulliRat (rho / prior)
      let rest ← normalize rho tl
      pure (if keep then w :: rest else rest)) := by
  rw [normalize, List.filterMapM_cons, bind_assoc]
  exact congrArg _ (funext fun keep => by cases keep <;> simp [normalize, bind_pure_comp])

private theorem nodup_of_mem_support_normalize {rho : ℚ} {extensions : List (List Bool × ℚ)}
    (hnodup : (extensions.map Prod.fst).Nodup) {ws : List (List Bool)}
    (hws : ws ∈ (ProbComp.eval (normalize rho extensions)).support) : ws.Nodup := by
  induction extensions generalizing ws with
  | nil =>
    rw [normalize, List.filterMapM_nil] at hws
    supp_cases hws
    exact List.nodup_nil
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [normalize_cons] at hws
    supp_cases hws with ⟨keep, _, rest, hrest, rfl⟩
    cases keep with
    | false => exact ih hnodup.2 hrest
    | true => exact List.nodup_cons.mpr ⟨fun hmem =>
        let ⟨p, hp⟩ := mem_of_mem_support_normalize hrest hmem
        hnodup.1 (List.mem_map.mpr ⟨(hd.1, p), hp, rfl⟩), ih hnodup.2 hrest⟩

private theorem fixedCandidates_eq (x : Instance) (j : Fin x.states) (prevRate : Fin x.states → ℚ)
    (prev : Fin x.states → List (List Bool)) :
    fixedCandidates x j prevRate prev =
      (List.finRange x.states).flatMap fun i =>
        (prev i).flatMap fun w =>
          [false, true].filterMap fun b =>
            if x.predecessor (x.reachable w) b j == some i then
              some (w ++ [b], prevRate i)
            else none := by
  simp [fixedCandidates, candidates]

private theorem mem_fixedCandidates_iff {x : Instance} {j : Fin x.states}
    {prevRate : Fin x.states → ℚ} {prev : Fin x.states → List (List Bool)}
    {w : List Bool} {p : ℚ} :
    (w, p) ∈ fixedCandidates x j prevRate prev ↔
      ∃ i u b, w = u ++ [b] ∧ p = prevRate i ∧ u ∈ prev i ∧
        x.predecessor (x.reachable u) b j = some i := by
  simp only [fixedCandidates_eq, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨?_, fun ⟨i, u, b, hw, hp, hu, hpred⟩ =>
    ⟨i, u, hu, b, by cases b <;> simp, by simp [hpred, hw, hp]⟩⟩
  rintro ⟨i, u, hu, b, _, hc⟩
  split_ifs at hc with heq
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  exact ⟨i, u, b, hc.1.symm, hc.2.symm, hu, beq_iff_eq.mp heq⟩

private theorem mem_fixedCandidates_of_pred {x : Instance} {j i : Fin x.states}
    {u : List Bool} {b : Bool} (hpred : x.predecessor (x.reachable u) b j = some i)
    {prevRate : Fin x.states → ℚ} {prev : Fin x.states → List (List Bool)} {p : ℚ} :
    (u ++ [b], p) ∈ fixedCandidates x j prevRate prev ↔ p = prevRate i ∧ u ∈ prev i :=
  ⟨fun hm => by
      obtain ⟨i', u', b', hwu, hp, hu', hpred'⟩ := mem_fixedCandidates_iff.mp hm
      obtain ⟨rfl, hb⟩ := List.append_inj' hwu rfl
      obtain rfl := List.singleton_injective hb
      exact Option.some.inj (hpred'.symm.trans hpred) ▸ ⟨hp, hu'⟩,
    fun ⟨hp, hu⟩ => mem_fixedCandidates_iff.mpr ⟨i, u, b, rfl, hp, hu, hpred⟩⟩

private theorem nodup_fst_fixedCandidates {x : Instance} {j : Fin x.states}
    {prevRate : Fin x.states → ℚ} {prev : Fin x.states → List (List Bool)}
    (hprev : ∀ i, (prev i).Nodup) :
    ((fixedCandidates x j prevRate prev).map Prod.fst).Nodup := by
  have hnd : ((List.finRange x.states).flatMap fun i => (prev i).flatMap fun w =>
      [(i, w, false), (i, w, true)]).Nodup :=
    List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_flatMap.mpr ⟨fun _ _ => by simp,
      (hprev i).imp fun _ => List.disjoint_left.mpr fun _ ha hb => by simp at ha hb; grind⟩,
      (List.nodup_finRange _).imp fun _ => List.disjoint_left.mpr fun _ ha hb => by
        simp at ha hb; grind⟩
  have heq : (fixedCandidates x j prevRate prev).map Prod.fst =
      ((List.finRange x.states).flatMap fun i => (prev i).flatMap fun w =>
        [(i, w, false), (i, w, true)]).filterMap fun t =>
          if x.predecessor (x.reachable t.2.1) t.2.2 j == some t.1 then
            some (t.2.1 ++ [t.2.2]) else none := by
    rw [fixedCandidates_eq, List.map_flatMap, List.filterMap_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.map_flatMap, List.filterMap_flatMap]
    exact List.flatMap_congr fun w _ => by
      simp only [List.filterMap_cons, List.filterMap_nil]
      split_ifs <;> simp
  rw [heq]
  refine hnd.filterMap fun ⟨i1, w1, b1⟩ ⟨i2, w2, b2⟩ u h1 h2 => ?_
  simp only [Option.mem_def] at h1 h2
  split_ifs at h1 h2 with hp1 hp2
  obtain ⟨rfl, hb⟩ := List.append_inj' ((Option.some.inj h1).trans (Option.some.inj h2).symm) rfl
  obtain rfl := List.singleton_injective hb
  exact Prod.ext (Option.some.inj ((beq_iff_eq.mp hp1).symm.trans (beq_iff_eq.mp hp2))) rfl

private theorem mem_support_fixedReplicaPrefix {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    {k : ℕ} {S : ℕ → Fin x.states → List (List Bool)}
    (hS : S ∈ (ProbComp.eval (fixedReplicaPrefix x rates k)).support) :
    (∀ t ≤ k, ∀ j : Fin x.states, (S t j).Nodup ∧ ∀ w ∈ S t j, w ∈ stateWords x t j) ∧
      (∀ t, k < t → S t = fun _ => []) := by
  induction k generalizing S with
  | zero =>
    rw [fixedReplicaPrefix] at hS
    supp_cases hS
    refine ⟨fun t ht j => ?_, fun t ht => funext fun _ => by simp [Nat.ne_of_gt ht]⟩
    obtain rfl := Nat.eq_zero_of_le_zero ht
    simp only [true_and, stateWords_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [fixedReplicaPrefix] at hS
    supp_cases hS with ⟨trace, htrace, next, hnext, rfl⟩
    obtain ⟨hinv, htail⟩ := ih htrace
    rw [fixedLayerUncapped, ProbComp.mem_support_pi_iff] at hnext
    refine ⟨fun t ht j => (eq_or_lt_of_le ht).elim (fun h => h ▸ ?_) fun hlt => ?_,
      fun t ht => (ite_eq_right (Nat.ne_of_gt ht)).trans
        (htail t (Nat.lt_trans (Nat.lt_succ_self k) ht))⟩
    · simp only [ite_true]
      refine ⟨nodup_of_mem_support_normalize
          (nodup_fst_fixedCandidates fun i => (hinv k le_rfl i).1) (hnext j), fun w hw => ?_⟩
      obtain ⟨_, hp⟩ := mem_of_mem_support_normalize (hnext j) hw
      obtain ⟨i, u, b, rfl, _, hu, hpred⟩ := mem_fixedCandidates_iff.mp hp
      exact mem_stateWords.mpr ⟨by simp [h, (mem_stateWords.mp ((hinv k le_rfl i).2 u hu)).1],
        by simp [Instance.reachable_append, hpred]⟩
    · simpa [Nat.ne_of_lt hlt] using hinv t (Nat.lt_succ_iff.mp hlt) j

/-- Support invariant for `fixedReplicaUncapped`: at every layer `t` and state `j`,
the sampled list is duplicate-free and contains only words in `stateWords x t j`. -/
theorem mem_support_fixedReplicaUncapped {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    {S : ℕ → Fin x.states → List (List Bool)}
    (hS : S ∈ (ProbComp.eval (fixedReplicaUncapped x rates)).support)
    (t : ℕ) (j : Fin x.states) :
    (S t j).Nodup ∧ ∀ w ∈ S t j, w ∈ stateWords x t j := by
  by_cases ht : t ≤ x.length
  · exact (mem_support_fixedReplicaPrefix hS).1 t ht j
  · simp [congrFun ((mem_support_fixedReplicaPrefix hS).2 t (not_le.mp ht)) j]

private theorem toReal_bernoulliRat_rate {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    (hr : ValidRateSchedule x rates) {t : ℕ} {i j : Fin x.states} {b : Bool}
    (htr : x.transition i b j = true) :
    (ProbComp.eval (ProbComp.bernoulliRat (rates (t + 1) j / rates t i)) true).toReal =
      (rates (t + 1) j : ℝ) / (rates t i : ℝ) := by
  rw [ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc
    (div_nonneg (hr.pos (t + 1) j).le (hr.pos t i).le)
    ((div_le_one (hr.pos t i)).mpr (hr.mono t i b j htr)), Rat.cast_div]

private theorem expectReal_normalize_cons (rho : ℚ) (w0 : List Bool) (p0 : ℚ)
    (tl : List (List Bool × ℚ)) (f : List (List Bool) → ℝ) :
    (normalize rho ((w0, p0) :: tl)).expectReal f =
      (ProbComp.eval (ProbComp.bernoulliRat (rho / p0)) true).toReal *
        (normalize rho tl).expectReal (fun rest => f (w0 :: rest)) +
      (1 - (ProbComp.eval (ProbComp.bernoulliRat (rho / p0)) true).toReal) *
        (normalize rho tl).expectReal f := by
  rw [normalize_cons, ProbComp.expectReal_bind,
    ProbComp.expectReal_eq_finset_sum _ Finset.univ (fun _ _ => Finset.mem_univ _),
    Fintype.sum_bool]
  simp [ProbComp.expectReal_map, ProbComp.toReal_eval_bernoulliRat_false,
    ProbComp.toReal_eval_bernoulliRat_true]

private theorem expectReal_finset_mem_normalize {rho : ℚ} {extensions : List (List Bool × ℚ)}
    (hnodup : (extensions.map Prod.fst).Nodup) {S : Finset (List Bool × ℚ)}
    (huniq : ∀ e ∈ S, ∀ p, (e.1, p) ∈ extensions → p = e.2) :
    (normalize rho extensions).expectReal (fun xs => if ∀ e ∈ S, e.1 ∈ xs then 1 else 0) =
      if ∀ e ∈ S, e ∈ extensions then
        ∏ e ∈ S, (ProbComp.eval (ProbComp.bernoulliRat (rho / e.2)) true).toReal
      else 0 := by
  by_cases hS : ∀ e ∈ S, e ∈ extensions
  · rw [ite_eq_left hS]
    clear huniq
    induction extensions generalizing S with
    | nil =>
      simp [Finset.eq_empty_of_forall_notMem fun e he => List.not_mem_nil (hS e he),
        normalize, ProbComp.expectReal_pure]
    | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      rw [expectReal_normalize_cons]
      have hnot : ∀ e ∈ S, e ≠ hd → e ∈ tl ∧ e.1 ≠ hd.1 := fun e he hne =>
        let htl := (List.mem_cons.mp (hS e he)).resolve_left hne
        ⟨htl, fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨e, htl, rfl⟩)⟩
      have hcons : ∀ rest, (∀ e ∈ S, e.1 ∈ hd.1 :: rest) ↔ ∀ e ∈ S.erase hd, e.1 ∈ rest :=
        fun rest => ⟨fun h e he =>
            (List.mem_cons.mp (h e (Finset.mem_of_mem_erase he))).resolve_left
              (hnot e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)).2,
          fun h e he => if h' : e = hd then h' ▸ List.mem_cons_self else
            List.mem_cons_of_mem _ (h e (Finset.mem_erase.mpr ⟨h', he⟩))⟩
      simp_rw [hcons]
      rw [ih hnodup.2 fun e he =>
        (hnot e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)).1]
      by_cases hhd : hd ∈ S
      · rw [ProbComp.expectReal_indicator_eq_zero (fun _ hxs h =>
            let ⟨q, hq⟩ := mem_of_mem_support_normalize (ProbComp.support_eval _ ▸ hxs) (h hd hhd)
            hnodup.1 (List.mem_map.mpr ⟨(hd.1, q), hq, rfl⟩)),
          mul_zero, add_zero]
        exact Finset.mul_prod_erase S
          (fun e => (ProbComp.eval (ProbComp.bernoulliRat (rho / e.2)) true).toReal) hhd
      · rw [Finset.erase_eq_of_notMem hhd, ih hnodup.2 fun e he =>
          (hnot e he fun h => hhd (h ▸ he)).1]
        ring
  · rw [ite_eq_right hS]
    push Not at hS
    obtain ⟨⟨w, p₀⟩, he, hne⟩ := hS
    exact ProbComp.expectReal_indicator_eq_zero fun _ hxs h =>
      let ⟨p, hp⟩ := mem_of_mem_support_normalize (ProbComp.support_eval _ ▸ hxs) (h _ he)
      hne ((show p = p₀ from huniq _ he p hp) ▸ hp)

private theorem expectReal_fixedReplicaPrefix_of_le {x : Instance}
    {rates : ℕ → Fin x.states → ℚ} {t k : ℕ} (htk : t ≤ k)
    (f : (Fin x.states → List (List Bool)) → ℝ) :
    (fixedReplicaPrefix x rates k).expectReal (fun S => f (S t)) =
      (fixedReplicaPrefix x rates t).expectReal (fun S => f (S t)) := by
  induction k with
  | zero => exact Nat.eq_zero_of_le_zero htk ▸ rfl
  | succ k ih =>
    rcases eq_or_lt_of_le htk with rfl | hlt
    · rfl
    · simp [fixedReplicaPrefix, ProbComp.expectReal_bind, ProbComp.expectReal_map,
        ProbComp.expectReal_const, Nat.ne_of_lt hlt, ih (Nat.lt_succ_iff.mp hlt)]

private theorem expectReal_fixedReplicaPrefix_succ (x : Instance) (rates : ℕ → Fin x.states → ℚ)
    (t : ℕ) (f : (Fin x.states → List (List Bool)) → ℝ) :
    (fixedReplicaPrefix x rates (t + 1)).expectReal (fun S => f (S (t + 1))) =
      (fixedReplicaPrefix x rates t).expectReal fun trace =>
        (fixedLayerUncapped x (rates t) (rates (t + 1)) (trace t)).expectReal f := by
  rw [fixedReplicaPrefix, ProbComp.expectReal_bind]
  simp_rw [ProbComp.expectReal_bind, ProbComp.expectReal_pure, ite_true]

private theorem expectReal_normalize_cand_mem {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    (hr : ValidRateSchedule x rates) (t : ℕ) {j i : Fin x.states} {u : List Bool} {b : Bool}
    (hpred : x.predecessor (x.reachable u) b j = some i) (htr : x.transition i b j = true)
    {prev : Fin x.states → List (List Bool)} (hprev : ∀ s, (prev s).Nodup) :
    (normalize (rates (t + 1) j) (fixedCandidates x j (rates t) prev)).expectReal
      (fun xs => if u ++ [b] ∈ xs then 1 else 0) =
      if u ∈ prev i then (rates (t + 1) j : ℝ) / (rates t i : ℝ) else 0 := by
  have h := expectReal_finset_mem_normalize (rho := rates (t + 1) j) (S := {(u ++ [b], rates t i)})
    (nodup_fst_fixedCandidates (prevRate := rates t) hprev) fun _ h _ hp =>
      Finset.mem_singleton.mp h ▸ ((mem_fixedCandidates_of_pred hpred).mp
        (Finset.mem_singleton.mp h ▸ hp)).1
  simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton,
    mem_fixedCandidates_of_pred hpred, true_and, toReal_bernoulliRat_rate hr htr] at h
  convert h

private theorem mem_prob_fixedReplicaPrefix {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    (hr : ValidRateSchedule x rates) {t : ℕ} {j : Fin x.states} {w : List Bool}
    (hw : w ∈ stateWords x t j) :
    (fixedReplicaPrefix x rates t).expectReal (fun S => if w ∈ S t j then 1 else 0) =
      (rates t j : ℝ) := by
  induction t generalizing j w with
  | zero =>
    rw [stateWords_zero] at hw
    split_ifs at hw with hj
    · subst hj
      simp [Finset.mem_singleton.mp hw, fixedReplicaPrefix, ProbComp.expectReal_pure, hr.zero]
    · cases hw
  | succ t ih =>
    obtain ⟨u, b, i, rfl, hpred, hu, htr⟩ := exists_canonical_pred hw
    rw [expectReal_fixedReplicaPrefix_succ x rates t (fun L => if u ++ [b] ∈ L j then 1 else 0),
      ProbComp.expectReal_congr_on_support fun trace htrace => by
        rw [fixedLayerUncapped, ProbComp.expectReal_pi_coord (α := fun _ => List (List Bool))
          _ j (fun xs => if u ++ [b] ∈ xs then 1 else 0),
          expectReal_normalize_cand_mem hr t hpred htr fun s =>
            ((mem_support_fixedReplicaPrefix (ProbComp.support_eval _ ▸ htrace)).1 t le_rfl s).1,
          ← mul_boole],
      ProbComp.expectReal_mul_left, ih hu]
    field_simp [Rat.cast_ne_zero.mpr (hr.pos t i).ne']

/-- Exact single-word marginal under a valid fixed rate schedule: every word reaching state `j`
at layer `t ≤ x.length` appears in `S t j` with probability `rates t j`.
This is a fixed-rate step toward [MeelDeColnet2025, §5, Lemma 5.1]. -/
theorem mem_prob_fixedReplicaUncapped {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    (hr : ValidRateSchedule x rates) {t : ℕ} (ht : t ≤ x.length) {j : Fin x.states}
    {w : List Bool} (hw : w ∈ stateWords x t j) :
    (fixedReplicaUncapped x rates).expectReal (fun S => if w ∈ S t j then 1 else 0) =
      (rates t j : ℝ) := by
  rw [fixedReplicaUncapped,
    expectReal_fixedReplicaPrefix_of_le ht (fun L => if w ∈ L j then 1 else 0)]
  exact mem_prob_fixedReplicaPrefix hr hw

private theorem length_eq_sum_indicator {α : Type*} {xs : List α} {W : Finset α}
    [∀ a, Decidable (a ∈ xs)] (hnd : xs.Nodup) (hsub : ∀ w ∈ xs, w ∈ W) :
    (xs.length : ℝ) = ∑ w ∈ W, if w ∈ xs then (1 : ℝ) else 0 := by
  classical
  rw [Finset.sum_boole, ← List.toFinset_card_of_nodup hnd]
  exact congrArg (Nat.cast ∘ Finset.card) (Finset.ext fun w => by simpa using fun h => hsub w h)

/-- Exact expected sample-list length at state `j` of layer `t ≤ x.length`:
`E[(S t j).length] = rates t j * stateWordCount x t j`. -/
theorem expectReal_length_fixedReplicaUncapped {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    (hr : ValidRateSchedule x rates) {t : ℕ} (ht : t ≤ x.length) (j : Fin x.states) :
    (fixedReplicaUncapped x rates).expectReal (fun S => ((S t j).length : ℝ)) =
      (rates t j : ℝ) * (stateWordCount x t j : ℝ) := by
  rw [ProbComp.expectReal_congr_on_support fun S hS =>
      let ⟨hnd, hsub⟩ := mem_support_fixedReplicaUncapped (ProbComp.support_eval _ ▸ hS) t j
      length_eq_sum_indicator hnd hsub,
    ProbComp.expectReal_sum,
    Finset.sum_congr rfl fun _ hw => mem_prob_fixedReplicaUncapped hr ht hw,
    Finset.sum_const, nsmul_eq_mul, mul_comm, stateWordCount]

/-! ### Canonical-prefix pairwise marginal and variance bound -/

private theorem expectReal_step_pair {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    (hr : ValidRateSchedule x rates) (t : ℕ) {j1 j2 i1 i2 : Fin x.states}
    {u1 u2 : List Bool} {b1 b2 : Bool} (hne : (u1 ++ [b1], j1) ≠ (u2 ++ [b2], j2))
    (hpred1 : x.predecessor (x.reachable u1) b1 j1 = some i1) (htr1 : x.transition i1 b1 j1 = true)
    (hpred2 : x.predecessor (x.reachable u2) b2 j2 = some i2) (htr2 : x.transition i2 b2 j2 = true)
    {prev : Fin x.states → List (List Bool)} (hprev : ∀ s, (prev s).Nodup) :
    (fixedLayerUncapped x (rates t) (rates (t + 1)) prev).expectReal
      (fun next => if u1 ++ [b1] ∈ next j1 ∧ u2 ++ [b2] ∈ next j2 then 1 else 0) =
      ((rates (t + 1) j1 : ℝ) / (rates t i1 : ℝ)) *
        ((rates (t + 1) j2 : ℝ) / (rates t i2 : ℝ)) *
        (if u1 ∈ prev i1 ∧ u2 ∈ prev i2 then 1 else 0) := by
  by_cases hj : j1 = j2
  · subst hj
    have hne' : (u1 ++ [b1], rates t i1) ≠ (u2 ++ [b2], rates t i2) :=
      fun h => hne (Prod.ext (Prod.mk.inj h).1 rfl)
    rw [fixedLayerUncapped, ProbComp.expectReal_pi_coord (α := fun _ => List (List Bool)) _ j1
      (fun xs => if u1 ++ [b1] ∈ xs ∧ u2 ++ [b2] ∈ xs then 1 else 0)]
    have h := expectReal_finset_mem_normalize (rho := rates (t + 1) j1)
      (S := {(u1 ++ [b1], rates t i1), (u2 ++ [b2], rates t i2)})
      (nodup_fst_fixedCandidates hprev) fun _ he _ hp =>
        (Finset.mem_insert.mp he).elim
          (fun h => h ▸ ((mem_fixedCandidates_of_pred hpred1).mp (h ▸ hp)).1)
          (fun h => Finset.mem_singleton.mp h ▸
            ((mem_fixedCandidates_of_pred hpred2).mp (Finset.mem_singleton.mp h ▸ hp)).1)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      Finset.prod_pair hne', mem_fixedCandidates_of_pred hpred1,
      mem_fixedCandidates_of_pred hpred2, true_and, toReal_bernoulliRat_rate hr htr1,
      toReal_bernoulliRat_rate hr htr2] at h
    rw [h]
    split_ifs <;> ring
  · rw [fixedLayerUncapped,
      show (fun next : Fin x.states → List (List Bool) =>
        if u1 ++ [b1] ∈ next j1 ∧ u2 ++ [b2] ∈ next j2 then (1 : ℝ) else 0) =
        fun next => (if u1 ++ [b1] ∈ next j1 then 1 else 0) *
          (if u2 ++ [b2] ∈ next j2 then 1 else 0) from
        funext fun _ => (ite_and ..).trans (boole_mul ..).symm,
      ProbComp.expectReal_pi_two_coords (α := fun _ => List (List Bool)) _ hj
        (fun xs => if u1 ++ [b1] ∈ xs then 1 else 0)
        (fun xs => if u2 ++ [b2] ∈ xs then 1 else 0),
      expectReal_normalize_cand_mem hr t hpred1 htr1 hprev,
      expectReal_normalize_cand_mem hr t hpred2 htr2 hprev]
    split_ifs <;> simp_all

private theorem pair_prob_fixedReplicaPrefix {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    (hr : ValidRateSchedule x rates) {t : ℕ} {j1 j2 : Fin x.states} {w1 w2 : List Bool}
    (hw1 : w1 ∈ stateWords x t j1) (hw2 : w2 ∈ stateWords x t j2) :
    ∃ ℓ ≤ t, ∃ u : Fin x.states,
      ((w1, j1) ≠ (w2, j2) → ℓ < t) ∧ w1.take ℓ = w2.take ℓ ∧
      canonicalAncestor x w1 j1 (t - ℓ) = some u ∧
      canonicalAncestor x w2 j2 (t - ℓ) = some u ∧
      (fixedReplicaPrefix x rates t).expectReal
        (fun S => if w1 ∈ S t j1 ∧ w2 ∈ S t j2 then 1 else 0) =
        (rates t j1 : ℝ) * (rates t j2 : ℝ) / (rates ℓ u : ℝ) := by
  have hne0 (k s) : (rates k s : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (hr.pos k s).ne'
  induction t generalizing j1 j2 w1 w2 with
  | zero =>
    rw [stateWords_zero] at hw1 hw2
    split_ifs at hw1 hw2 with hj1 hj2
    · subst hj1 hj2
      obtain rfl := Finset.mem_singleton.mp hw1
      obtain rfl := Finset.mem_singleton.mp hw2
      exact ⟨0, le_rfl, x.start, fun h => (h rfl).elim, rfl, rfl, rfl, by
        simp [fixedReplicaPrefix, ProbComp.expectReal_pure, hr.zero]⟩
    all_goals cases hw1 <;> cases hw2
  | succ t ih =>
    by_cases heq : (w1, j1) = (w2, j2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨t + 1, le_rfl, j1, fun h => (h rfl).elim, rfl, by simp [canonicalAncestor],
        by simp [canonicalAncestor], ?_⟩
      simp only [and_self, mem_prob_fixedReplicaPrefix hr hw1]
      field_simp [hne0 (t + 1) j1]
    · obtain ⟨u1, b1, i1, rfl, hpred1, hu1, htr1⟩ := exists_canonical_pred hw1
      obtain ⟨u2, b2, i2, rfl, hpred2, hu2, htr2⟩ := exists_canonical_pred hw2
      obtain ⟨ℓ, hℓ, u, _, htake, hanc1, hanc2, hpair⟩ := ih hu1 hu2
      refine ⟨ℓ, Nat.le_succ_of_le hℓ, u, fun _ => Nat.lt_succ_of_le hℓ,
        by rwa [List.take_append_of_le_length ((mem_stateWords.mp hu1).1.symm ▸ hℓ),
          List.take_append_of_le_length ((mem_stateWords.mp hu2).1.symm ▸ hℓ)],
        by simpa [Nat.succ_sub hℓ, canonicalAncestor, hpred1] using hanc1,
        by simpa [Nat.succ_sub hℓ, canonicalAncestor, hpred2] using hanc2, ?_⟩
      rw [expectReal_fixedReplicaPrefix_succ x rates t
            (fun L => if u1 ++ [b1] ∈ L j1 ∧ u2 ++ [b2] ∈ L j2 then 1 else 0),
        ProbComp.expectReal_congr_on_support fun trace htrace =>
          expectReal_step_pair hr t heq hpred1 htr1 hpred2 htr2 fun s =>
            ((mem_support_fixedReplicaPrefix
              (ProbComp.support_eval _ ▸ htrace)).1 t le_rfl s).1,
        ProbComp.expectReal_mul_left, hpair]
      field_simp [hne0 t i1, hne0 t i2, hne0 ℓ u]

/-- Canonical-prefix pairwise inclusion identity: for distinct words `w ≠ w'` reaching state `j`
at layer `t ≤ x.length`, their canonical chains meet at some strictly earlier layer `ℓ < t` and
state `u`, with joint probability `(rates t j) ^ 2 / rates ℓ u`. -/
theorem pair_prob_fixedReplicaUncapped {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    (hr : ValidRateSchedule x rates) {t : ℕ} (ht : t ≤ x.length) {j : Fin x.states}
    {w w' : List Bool} (hw : w ∈ stateWords x t j) (hw' : w' ∈ stateWords x t j)
    (hne : w ≠ w') :
    ∃ ℓ < t, ∃ u : Fin x.states,
      w.take ℓ = w'.take ℓ ∧
      canonicalAncestor x w j (t - ℓ) = some u ∧
      canonicalAncestor x w' j (t - ℓ) = some u ∧
      (fixedReplicaUncapped x rates).expectReal
        (fun S => if w ∈ S t j ∧ w' ∈ S t j then 1 else 0) =
        (rates t j : ℝ) ^ 2 / (rates ℓ u : ℝ) := by
  obtain ⟨ℓ, _, u, hlt, htake, hanc1, hanc2, hpair⟩ := pair_prob_fixedReplicaPrefix hr hw hw'
  exact ⟨ℓ, hlt fun h => hne (Prod.mk.inj h).1, u, htake, hanc1, hanc2, by
    rw [fixedReplicaUncapped,
      expectReal_fixedReplicaPrefix_of_le ht (fun L => if w ∈ L j ∧ w' ∈ L j then 1 else 0),
      hpair, sq]⟩

private def pairLayerBound (x : Instance) (rates : ℕ → Fin x.states → ℚ) (t : ℕ)
    (j : Fin x.states) (k : ℕ) (w w' : List Bool) : ℝ :=
  match canonicalAncestor x w j (t - k) with
  | some u =>
    if w'.take k = w.take k ∧ canonicalAncestor x w' j (t - k) = some u then
      2 * (rates t j : ℝ) ^ 2 * (stateWordCount x k u : ℝ)
    else 0
  | none => 0

private theorem pairLayerBound_nonneg {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    {t : ℕ} {j : Fin x.states} (k : ℕ) (w w' : List Bool) :
    0 ≤ pairLayerBound x rates t j k w w' := by
  unfold pairLayerBound
  split <;> try split_ifs
  all_goals positivity

private theorem pair_prob_le_sum_pairLayerBound {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    (hr : ValidRateSchedule x rates) {t : ℕ} (ht : t ≤ x.length) {j : Fin x.states}
    (hfloor : ∀ k, 1 ≤ k → k < t → ∀ u : Fin x.states, 0 < stateWordCount x k u →
      (1 : ℝ) / (2 * (stateWordCount x k u : ℝ)) ≤ (rates k u : ℝ))
    {w w' : List Bool} (hw : w ∈ stateWords x t j) (hw' : w' ∈ stateWords x t j)
    (hne : w ≠ w') :
    (fixedReplicaUncapped x rates).expectReal
      (fun S => if w ∈ S t j ∧ w' ∈ S t j then 1 else 0) ≤
      ∑ k ∈ Finset.range t, pairLayerBound x rates t j k w w' := by
  obtain ⟨ℓ, hℓ, u, htake, hanc1, hanc2, hpair⟩ := pair_prob_fixedReplicaUncapped hr ht hw hw' hne
  obtain ⟨v, hv_anc, hv_take, _⟩ := exists_canonicalAncestor hw hℓ.le
  obtain rfl := Option.some.inj (hv_anc.symm.trans hanc1)
  have hcnt : 0 < stateWordCount x ℓ v := Finset.card_pos.mpr ⟨w.take ℓ, hv_take⟩
  have hinv : (1 : ℝ) / (rates ℓ v : ℝ) ≤ 2 * (stateWordCount x ℓ v : ℝ) := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · rw [hr.zero v, Rat.cast_one, div_one]
      cast_linarith
    · have hfl := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (stateWordCount x ℓ v : ℝ))).mp
        (hfloor ℓ hℓ_pos hℓ v hcnt)
      exact (div_le_iff₀ (Rat.cast_pos.mpr (hr.pos ℓ v))).mpr (by linarith)
  rw [hpair, div_eq_mul_one_div]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => pairLayerBound_nonneg k w w')
    (Finset.mem_range.mpr hℓ))
  simp only [pairLayerBound, hanc1, htake.symm, hanc2, and_self, ite_true]
  linarith [mul_le_mul_of_nonneg_left hinv (sq_nonneg (rates t j : ℝ))]

private theorem sum_offdiag_pair_prob_le {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    (hr : ValidRateSchedule x rates) {t : ℕ} (ht : t ≤ x.length) (j : Fin x.states)
    (hfloor : ∀ k, 1 ≤ k → k < t → ∀ u : Fin x.states, 0 < stateWordCount x k u →
      (1 : ℝ) / (2 * (stateWordCount x k u : ℝ)) ≤ (rates k u : ℝ)) :
    ∑ w ∈ stateWords x t j, ∑ w' ∈ (stateWords x t j).erase w,
        (fixedReplicaUncapped x rates).expectReal
          (fun S => if w ∈ S t j ∧ w' ∈ S t j then 1 else 0) ≤
      2 * (t : ℝ) * ((rates t j : ℝ) * (stateWordCount x t j : ℝ)) ^ 2 := by
  let W := stateWords x t j
  let g := pairLayerBound x rates t j
  calc _ ≤ ∑ w ∈ W, ∑ w' ∈ W.erase w, ∑ k ∈ Finset.range t, g k w w' :=
        Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun w' hw' =>
          pair_prob_le_sum_pairLayerBound hr ht hfloor hw (Finset.mem_of_mem_erase hw')
            (Finset.ne_of_mem_erase hw').symm
    _ ≤ ∑ w ∈ W, ∑ w' ∈ W, ∑ k ∈ Finset.range t, g k w w' :=
        Finset.sum_le_sum fun w _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset w _) fun w' _ _ =>
            Finset.sum_nonneg fun k _ => pairLayerBound_nonneg k w w'
    _ = ∑ k ∈ Finset.range t, ∑ w ∈ W, ∑ w' ∈ W, g k w w' := by
        simp_rw [Finset.sum_comm (s := W) (t := Finset.range t)]
    _ ≤ ∑ _k ∈ Finset.range t, ∑ _w ∈ W, (2 * (rates t j : ℝ) ^ 2 * (stateWordCount x t j : ℝ)) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun w hw => by
          obtain ⟨u, hanc, _, _⟩ := exists_canonicalAncestor hw (Finset.mem_range.mp hk).le
          simp only [g, pairLayerBound, hanc]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard := prefix_ext_card_mul_le (x := x) (j := j) (u := u) (p := w.take k)
            (Finset.mem_range.mp hk).le
          change ((canonicalPrefixExtensions x t j k (w.take k) u).card : ℝ) * _ ≤ _
          cast_nlinarith [hcard, sq_nonneg (rates t j : ℝ)]
    _ = 2 * (t : ℝ) * ((rates t j : ℝ) * (stateWordCount x t j : ℝ)) ^ 2 := by
        simp only [W, Finset.sum_const, Finset.card_range, nsmul_eq_mul, stateWordCount]
        ring

/-- Second-moment variance bound under a valid fixed rate schedule and strictly-earlier
positive-layer lower rate floor (`1 ≤ k < t`): `Var((S t j).length) ≤ 2 * t * μ ^ 2 + μ`, where
`μ = rates t j * stateWordCount x t j`.
This is a fixed-rate step toward [MeelDeColnet2025, §5, Lemma 5.3]. -/
theorem variance_fixedReplicaUncapped_le {x : Instance} {rates : ℕ → Fin x.states → ℚ}
    (hr : ValidRateSchedule x rates) {t : ℕ} (ht : t ≤ x.length) (j : Fin x.states)
    (hfloor : ∀ k, 1 ≤ k → k < t → ∀ u : Fin x.states, 0 < stateWordCount x k u →
      (1 : ℝ) / (2 * (stateWordCount x k u : ℝ)) ≤ (rates k u : ℝ)) :
    (fixedReplicaUncapped x rates).expectReal
        (fun S => (((S t j).length : ℝ) - (rates t j : ℝ) * (stateWordCount x t j : ℝ)) ^ 2) ≤
      2 * (t : ℝ) * ((rates t j : ℝ) * (stateWordCount x t j : ℝ)) ^ 2 +
        (rates t j : ℝ) * (stateWordCount x t j : ℝ) := by
  let μ : ℝ := (rates t j : ℝ) * (stateWordCount x t j : ℝ)
  calc (fixedReplicaUncapped x rates).expectReal (fun S => (((S t j).length : ℝ) - μ) ^ 2)
      = (fixedReplicaUncapped x rates).expectReal (fun S => ((S t j).length : ℝ) ^ 2) - μ ^ 2 := by
        simp_rw [sub_sq, show ∀ a : ℝ, 2 * a * μ = (2 * μ) * a from fun _ => by ring]
        rw [ProbComp.expectReal_add, ProbComp.expectReal_sub, ProbComp.expectReal_mul_left,
          ProbComp.expectReal_const, expectReal_length_fixedReplicaUncapped hr ht j]
        ring
    _ = μ + (∑ w ∈ stateWords x t j, ∑ w' ∈ (stateWords x t j).erase w,
          (fixedReplicaUncapped x rates).expectReal
            (fun S => if w ∈ S t j ∧ w' ∈ S t j then 1 else 0)) - μ ^ 2 := by
        congr 1
        rw [ProbComp.expectReal_congr_on_support
            (g := fun S => ∑ w ∈ stateWords x t j, ∑ w' ∈ stateWords x t j,
              if w ∈ S t j ∧ w' ∈ S t j then (1 : ℝ) else 0)
            fun S hS => by
              obtain ⟨hnd, hsub⟩ :=
                mem_support_fixedReplicaUncapped (ProbComp.support_eval _ ▸ hS) t j
              rw [length_eq_sum_indicator hnd hsub, sq, Finset.sum_mul_sum]
              simp_rw [boole_mul, ← ite_and],
            ProbComp.expectReal_sum]
        simp_rw [ProbComp.expectReal_sum]
        rw [Finset.sum_congr rfl fun w hw => (Finset.add_sum_erase _ _ hw).symm,
          Finset.sum_add_distrib,
          Finset.sum_congr rfl (g := fun _ => (rates t j : ℝ)) fun w hw => by
            simp only [and_self, mem_prob_fixedReplicaUncapped hr ht hw],
          Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl
    _ ≤ 2 * (t : ℝ) * μ ^ 2 + μ := by
        linarith [sum_offdiag_pair_prob_le hr ht j hfloor, sq_nonneg μ]

/-! ### Per-replica clipping coupling and Markov tail bound -/

private def clipVec (cap : ℕ) : {m : ℕ} → (Fin m → List (List Bool)) → ℕ →
    (Fin m → List (List Bool)) × ℕ
  | 0, _, used => (Fin.elim0, used)
  | _ + 1, v, used =>
    if used + (v 0).length < cap then
      let p := clipVec cap (fun i => v i.succ) (used + (v 0).length)
      (Fin.cons (v 0) p.1, p.2)
    else (fun _ => [], cap)

private def clipTracePrefix (x : Instance) (cap : ℕ) :
    ℕ → (ℕ → Fin x.states → List (List Bool)) → (ℕ → Fin x.states → List (List Bool)) × ℕ
  | 0, S => (fun t => if t = 0 then S 0 else fun _ => [], 1)
  | k + 1, S =>
    let p := clipTracePrefix x cap k S
    let q := clipVec cap (S (k + 1)) p.2
    (fun t => if t = k + 1 then q.1 else p.1 t, q.2)

private theorem eval_clipPi (cap : ℕ) :
    ∀ {m : ℕ} (progs : Fin m → ProbComp (List (List Bool))) (used : ℕ),
      ProbComp.eval (clipPi cap progs used) =
        (ProbComp.eval (OracleComp.pi progs)).map fun v => clipVec cap v used
  | 0, _, _ => by simp [clipPi, clipVec]
  | _ + 1, progs, used => by
    simp only [clipPi, OracleComp.pi_succ, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    split_ifs with hused
    · rw [ProbComp.eval_bind]
      refine congrArg _ (funext fun ws => ?_)
      split_ifs with hstep
      · rw [ProbComp.eval_bind, eval_clipPi cap (fun i => progs i.succ)]
        simp [clipVec, hstep, PMF.map, Function.comp_def]
      · simp only [ProbComp.eval_pure, clipVec, Fin.cons_zero, hstep, ite_false]
        exact (PMF.map_const _ _).symm
    · simp only [ProbComp.eval_pure, clipVec, Fin.cons_zero,
        show ∀ n, ¬ (used + n < cap) by omega, ite_false, PMF.bind_const]
      exact (PMF.map_const _ _).symm

private theorem clipVec_of_ge {cap : ℕ} :
    ∀ {m : ℕ} (_ : 0 < m) (v : Fin m → List (List Bool)) {used : ℕ},
      cap ≤ used → clipVec cap v used = (fun _ => [], cap)
  | 0, hm, _, _, _ => (Nat.lt_irrefl 0 hm).elim
  | _ + 1, _, v, used, hge => by simp [clipVec, show ¬ (used + (v 0).length < cap) by omega]

private theorem clipVec_of_lt {cap : ℕ} :
    ∀ {m : ℕ} (v : Fin m → List (List Bool)) (used : ℕ),
      used + ∑ j : Fin m, (v j).length < cap →
      clipVec cap v used = (v, used + ∑ j : Fin m, (v j).length)
  | 0, _, _, _ => Prod.ext (funext fun i => i.elim0) (by simp [clipVec])
  | _ + 1, v, used, hlt => by
    rw [Fin.sum_univ_succ, ← add_assoc] at hlt
    simp only [clipVec, show used + (v 0).length < cap by omega, ite_true,
      clipVec_of_lt (fun i => v i.succ) (used + (v 0).length) hlt, Fin.sum_univ_succ, add_assoc]
    exact Prod.ext (Fin.cons_self_tail v) rfl

private theorem clipVec_ge_of_ge {cap : ℕ} :
    ∀ {m : ℕ} (v : Fin m → List (List Bool)) (used : ℕ),
      cap ≤ used + ∑ j : Fin m, (v j).length → cap ≤ (clipVec cap v used).2
  | 0, _, _, h => by simpa [clipVec] using h
  | _ + 1, v, used, h => by
    unfold clipVec
    split_ifs
    · exact clipVec_ge_of_ge _ _ (by rw [Fin.sum_univ_succ] at h; omega)
    · exact le_rfl

private theorem clipTracePrefix_congr {x : Instance} {cap k : ℕ}
    {S1 S2 : ℕ → Fin x.states → List (List Bool)} (h : ∀ t ≤ k, S1 t = S2 t) :
    clipTracePrefix x cap k S1 = clipTracePrefix x cap k S2 := by
  induction k with
  | zero => simp [clipTracePrefix, h 0 le_rfl]
  | succ k ih => simp [clipTracePrefix, ih fun t ht => h t (Nat.le_succ_of_le ht), h (k + 1) le_rfl]

private theorem clipTracePrefix_of_total_lt {x : Instance} {cap k : ℕ}
    {S : ℕ → Fin x.states → List (List Bool)}
    (htot : 1 + ∑ t ∈ Finset.range k, ∑ j : Fin x.states, (S (t + 1) j).length < cap) :
    clipTracePrefix x cap k S =
      (fun t => if t ≤ k then S t else fun _ => [],
       1 + ∑ t ∈ Finset.range k, ∑ j : Fin x.states, (S (t + 1) j).length) := by
  induction k with
  | zero =>
    exact Prod.ext (funext fun t => by by_cases ht : t = 0 <;> simp [clipTracePrefix, ht])
      (by simp [clipTracePrefix])
  | succ k ih =>
    rw [Finset.sum_range_succ] at htot ⊢
    dsimp only [clipTracePrefix]
    rw [ih (by omega), clipVec_of_lt _ _ (by omega)]
    exact Prod.ext (funext fun t => by by_cases h1 : t = k + 1 <;> simp [h1, Nat.le_succ_iff])
      (by omega)

private theorem eval_fixedReplicaClippedPrefix (x : Instance) (cap : ℕ)
    (rates : ℕ → Fin x.states → ℚ) (k : ℕ) :
    ProbComp.eval (fixedReplicaClippedPrefix x cap rates k) =
      (ProbComp.eval (fixedReplicaPrefix x rates k)).map (clipTracePrefix x cap k) := by
  induction k with
  | zero =>
    simp only [fixedReplicaClippedPrefix, fixedReplicaPrefix, ProbComp.eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (Prod.ext (funext fun t => funext fun j => by
      by_cases ht : t = 0 <;> simp [clipTracePrefix, ht]) rfl)
  | succ k ih =>
    simp only [fixedReplicaClippedPrefix, fixedReplicaPrefix, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, ih, PMF.bind_map, eval_clipPi]
    refine congrArg _ (funext fun trace => ?_)
    simp only [clipTracePrefix, ite_true, clipTracePrefix_congr (S2 := trace) fun t ht =>
      ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le ht))]
    by_cases hlt : (clipTracePrefix x cap k trace).2 < cap
    · have hcur : (clipTracePrefix x cap k trace).1 k = trace k := by
        cases k with
        | zero => rfl
        | succ k => simp [clipTracePrefix, clipVec_of_lt _ _
            (lt_of_not_ge fun hge => not_le_of_gt hlt (clipVec_ge_of_ge _ _ hge))]
      simp [fixedLayerUncapped, hcur, Function.comp_def]
    · simp [clipVec_of_ge x.start.pos _ (not_lt.mp hlt), Function.comp_def]

/-- Per-replica sample-count Markov bound ([MitzenmacherUpfal2017, §3.1]): under the per-state
upper rate bound `rates k s * stateWordCount x k s ≤ 2` for `1 ≤ k ≤ x.length`, the probability
that `totalReplicaSamples x S` reaches `cap` (`cap ≤ totalReplicaSamples x S`) is at most
`2 * (1 + x.length * x.states) / cap`. -/
theorem prob_cap_le_totalReplicaSamples_le {x : Instance} {cap : ℕ} (hcap : 0 < cap)
    {rates : ℕ → Fin x.states → ℚ} (hr : ValidRateSchedule x rates)
    (hub : ∀ k, 1 ≤ k → k ≤ x.length → ∀ s : Fin x.states,
      (rates k s : ℝ) * (stateWordCount x k s : ℝ) ≤ 2) :
    ((ProbComp.eval (fixedReplicaUncapped x rates)).toOuterMeasure
        {S | cap ≤ totalReplicaSamples x S}).toReal ≤
      2 * ((1 + x.length * x.states : ℕ) : ℝ) / (cap : ℝ) := by
  let P := fixedReplicaUncapped x rates
  have hexp : P.expectReal (fun S => (totalReplicaSamples x S : ℝ)) ≤
      2 * ((1 + x.length * x.states : ℕ) : ℝ) := by
    simp_rw [totalReplicaSamples, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    rw [ProbComp.expectReal_add, ProbComp.expectReal_const, ProbComp.expectReal_sum]
    simp_rw [ProbComp.expectReal_sum]
    have hsum := Finset.sum_le_sum (s := Finset.range x.length) fun k hk =>
      Finset.sum_le_sum (s := Finset.univ) fun (j : Fin x.states) _ =>
        (expectReal_length_fixedReplicaUncapped hr (Finset.mem_range.mp hk) j).trans_le
          (hub (k + 1) (Nat.succ_pos k) (Finset.mem_range.mp hk) j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
      nsmul_eq_mul] at hsum
    cast_linarith
  have hmarkov := Probability.PMF.mul_toOuterMeasure_le_tsum (ProbComp.eval P)
    (fun S => ENNReal.ofReal (totalReplicaSamples x S : ℝ)) (ENNReal.ofReal (cap : ℝ))
  rw [show {S | ENNReal.ofReal (cap : ℝ) ≤ ENNReal.ofReal (totalReplicaSamples x S : ℝ)} =
        {S | cap ≤ totalReplicaSamples x S} from Set.ext fun _ => by simp,
      show (∑' S, (ProbComp.eval P) S * ENNReal.ofReal (totalReplicaSamples x S : ℝ)) =
        ENNReal.ofReal (P.expectReal fun S => (totalReplicaSamples x S : ℝ)) from
        (ProbComp.ofReal_expectReal _ _ fun _ _ => Nat.cast_nonneg _).symm] at hmarkov
  have hexp_nn : 0 ≤ P.expectReal (fun S => (totalReplicaSamples x S : ℝ)) :=
    (ProbComp.expectReal_const P 0).symm.trans_le
      (ProbComp.expectReal_mono_on_support fun _ _ => Nat.cast_nonneg _)
  ennreal_to_real at hmarkov
  rw [le_div_iff₀ (Nat.cast_pos.mpr hcap), mul_comm]
  exact hmarkov.trans hexp

/-- Event-probability difference between `fixedReplicaClipped` and `fixedReplicaUncapped`: for any
trace event `E`, clipping perturbs its probability by at most
`2 * (1 + x.length * x.states) / cap`. -/
theorem abs_prob_fixedReplicaClipped_sub_uncapped_le {x : Instance} {cap : ℕ} (hcap : 0 < cap)
    {rates : ℕ → Fin x.states → ℚ} (hr : ValidRateSchedule x rates)
    (hub : ∀ k, 1 ≤ k → k ≤ x.length → ∀ s : Fin x.states,
      (rates k s : ℝ) * (stateWordCount x k s : ℝ) ≤ 2)
    (E : Set (ℕ → Fin x.states → List (List Bool))) :
    |((ProbComp.eval (fixedReplicaClipped x cap rates)).toOuterMeasure E).toReal -
        ((ProbComp.eval (fixedReplicaUncapped x rates)).toOuterMeasure E).toReal| ≤
      2 * ((1 + x.length * x.states : ℕ) : ℝ) / (cap : ℝ) := by
  let P := ProbComp.eval (fixedReplicaUncapped x rates)
  let B : Set (ℕ → Fin x.states → List (List Bool)) := {S | cap ≤ totalReplicaSamples x S}
  let clip := fun S => (clipTracePrefix x cap x.length S).1
  have hdiff : P.toOuterMeasure {S | clip S ≠ S} ≤ P.toOuterMeasure B :=
    P.toOuterMeasure_mono fun S ⟨hne, hS⟩ => show cap ≤ totalReplicaSamples x S from
      not_lt.mp fun hlt => hne <| (congrArg Prod.fst (clipTracePrefix_of_total_lt hlt)).trans <|
        funext fun t => if ht : t ≤ x.length then ite_eq_left ht
          else (ite_eq_right ht).trans ((mem_support_fixedReplicaPrefix hS).2 t (not_le.mp ht)).symm
  rw [show ProbComp.eval (fixedReplicaClipped x cap rates) = P.map clip by
    simp only [fixedReplicaClipped, ProbComp.eval_map, eval_fixedReplicaClippedPrefix,
      PMF.map_comp, Function.comp_def]
    rfl]
  exact ((Probability.PMF.CoupledWithin.closeTo ⟨P.map fun S => (clip S, S),
      PMF.map_comp .., (PMF.map_comp ..).trans P.map_id,
      (PMF.toOuterMeasure_map_apply _ _ _).trans_le hdiff⟩).mono <|
      (ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top P B)).symm.trans_le
        (ENNReal.ofReal_le_ofReal
          (prob_cap_le_totalReplicaSamples_le hcap hr hub))).abs_toReal_sub_le
    (by positivity) E

/-! ### Non-vacuity and boundary witnesses -/

private example :
    ∃ (x : Instance) (rates : ℕ → Fin x.states → ℚ),
      ValidRateSchedule x rates ∧ stateWordCount x x.length x.accept = 3 ∧
      (fixedReplicaUncapped x rates).expectReal (fun S => ((S x.length x.accept).length : ℝ)) =
        3 / 2 ∧
      (fixedReplicaUncapped x rates).expectReal
          (fun S => (((S x.length x.accept).length : ℝ) - 3 / 2) ^ 2) ≤ 21 / 2 ∧
      ((ProbComp.eval (fixedReplicaUncapped x rates)).toOuterMeasure
        {S | 20 ≤ totalReplicaSamples x S}).toReal ≤ 1 / 2 := by
  let x : Instance :=
    { states := 2, length := 2, start := 0, accept := 1
      transition := fun i b j => if i = 0 then (j = 0) || (!b && j = 1) else j = 1 }
  let rates : ℕ → Fin 2 → ℚ := fun t j =>
    if t = 0 then 1 else if t = 1 ∧ j = 1 then 1 else 1 / 2
  have hvalid : ValidRateSchedule x rates := by
    refine ⟨fun _ => rfl, fun _ _ => ?_, fun _ _ => ?_, fun t _ _ _ _ => ?_⟩
    · dsimp only [rates]
      split_ifs <;> norm_num
    · dsimp only [rates]
      split_ifs <;> norm_num
    · rcases t with _ | _ | t <;> simp [rates] <;> split_ifs <;> norm_num
  have hcnt : stateWordCount x 2 1 = 3 := (stateWordCount_eq_filter_card ..).trans (by decide)
  have hc10 : stateWordCount x 1 0 = 2 := (stateWordCount_eq_filter_card ..).trans (by decide)
  have hc11 : stateWordCount x 1 1 = 1 := (stateWordCount_eq_filter_card ..).trans (by decide)
  have hc20 : stateWordCount x 2 0 = 4 := (stateWordCount_eq_filter_card ..).trans (by decide)
  refine ⟨x, rates, hvalid, hcnt,
    by rw [expectReal_length_fixedReplicaUncapped hvalid le_rfl x.accept]
       norm_num [x, rates, hcnt], ?_, ?_⟩
  · have hv := variance_fixedReplicaUncapped_le hvalid le_rfl x.accept fun k hk1 hk2 u _ => by
      obtain rfl : k = 1 := by dsimp only [x] at hk2; omega
      fin_cases u <;> norm_num [rates, hc10, hc11]
    norm_num [x, rates, hcnt] at hv ⊢
    exact hv
  · have hm := prob_cap_le_totalReplicaSamples_le (cap := 20) (by decide) hvalid
      fun k hk1 hk2 s => by
      rcases (show k = 1 ∨ k = 2 by dsimp only [x] at hk2; omega) with rfl | rfl <;>
        fin_cases s <;> norm_num [rates, hc10, hc11, hc20, hcnt]
    norm_num [x] at hm ⊢
    exact hm

private example :
    ∃ (x : Instance) (rates : ℕ → Fin x.states → ℚ),
      (∀ j, rates 0 j = 1) ∧ (∀ t j, 0 < rates t j ∧ rates t j ≤ 1) ∧
      ¬ ValidRateSchedule x rates := by
  let x : Instance :=
    { states := 2, length := 1, start := 0, accept := 1, transition := fun i _ j => i = 0 && j = 1 }
  let rates : ℕ → Fin 2 → ℚ := fun t j =>
    if t = 0 then 1 else if t = 1 ∧ j = 0 then 1 / 2 else 1
  refine ⟨x, rates, fun _ => rfl, fun t j => ?_, fun hv => ?_⟩
  · dsimp only [rates]
    split_ifs <;> norm_num
  · have hmono := hv.mono 1 0 false 1 (by decide)
    norm_num [rates] at hmono

end Cslib.Complexity.SharpNFA
