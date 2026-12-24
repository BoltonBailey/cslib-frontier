/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CellProbe.Randomized.ObliviousSequence
public import CslibFrontier.DataStructure.PrefixSums.Spec
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.Amortized
import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.Randomized
import CslibFrontier.Foundations.Data.List.Blocks

/-!
# Certified `PrefixSums.spec (ZMod 2)` bridges for update-prefix chronogram bounds

Pulls back certified deterministic `DataStructure.CellProbe.StateTransitionImpl`, randomized
`DataStructure.CellProbe.Randomized.StateTransitionImpl`, and `ObliviousSequenceImpl`
implementations of `PrefixSums.spec (ZMod 2)` to dynamic prefix parity `Op n`, yielding
**update-prefix variants** of the chronogram lower bound directly on `PrefixSums.spec (ZMod 2)`
(crediting the chronogram method of [FredmanSaks1989] and [PatrascuDemaine2006], §3.1; using
bit-reversed update-only prefixes, update-probe counting, separate single-query conclusions, and
finite-horizon two-budget averaging [Yao1977], rather than [FredmanSaks1989]'s STOC 1989 Section 4
Theorem 3'/Eq. (2) mixed-history write count with `log (b w log n)` denominator or
[PatrascuDemaine2006] Section 3.1's regime where word width is at least `log n`).

All three bridges allow reads and writes during queries, read `C.charge` only on `.add` operations
(`htu`), leave `C.charge` on `.sum` unused, and impose a pointwise bound (`htq`) on **actual
post-update single-query probes** (or expected actual probes), so an amortized query charge alone
does not give the required probe bound. For example, the `n = 4` buffered witness
`bufferedPrefix4Impl` (`witness_buffered_sum_charge_lt_postUpdate_probes` in the
`FredmanSaksRandomized` test suite) spends saved potential during queries, satisfies the
deterministic bridge's query premise at `tq = 10`, and fails it at its amortized `.sum` charge
`tq = 2`.

## Main results

* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_det_stateTransitionImpl`:
  deterministic update-prefix chronogram lower bound for certified `StateTransitionImpl`
  (`C.charge` read on `.add` only; `htq` bounds actual post-update `.sum` probes).
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_rand_stateTransitionImpl`:
  Las Vegas randomized update-prefix chronogram lower bound for certified
  `Randomized.StateTransitionImpl` (`C.charge` read on `.add` only; `htq` bounds actual expected
  post-update `.sum` probes).
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_obliviousSequenceImpl`:
  Las Vegas randomized update-prefix chronogram lower bound for certified `ObliviousSequenceImpl`
  (`C.charge` read on `.add` only; `htq` bounds actual expected post-update `.sum` probes).

## References

* [M. L. Fredman and M. E. Saks, *The cell probe complexity of dynamic data
  structures*][FredmanSaks1989]
* [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe
  Model*][PatrascuDemaine2006]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/

public section

namespace Cslib.DataStructure.PrefixSums.CellProbe

open Finset Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.PrefixSums Cslib.Radix
open scoped ENNReal

private def opToSpec (n : ℕ) : Op n → PrefixSums.Op (ZMod 2)
  | .update i b => .add i.val b
  | .query i => .sum (i.val + 1)

private theorem opToSpec_injective (n : ℕ) : Function.Injective (opToSpec n) := by
  intro o₁ o₂ h
  cases o₁ <;> cases o₂ <;> simp only [opToSpec, PrefixSums.Op.add.injEq, PrefixSums.Op.sum.injEq,
    reduceCtorEq] at h
  · exact congrArg₂ Op.update (Fin.ext h.1) h.2
  · exact congrArg Op.query (Fin.ext (Nat.succ.inj h))

private def resultToSpecEquiv (n : ℕ) :
    ∀ o : Op n, PrefixSums.Op.Result (ZMod 2) (opToSpec n o) ≃ Result o
  | .update _ _ => Equiv.refl PUnit
  | .query _ => Equiv.refl (ZMod 2)

private abbrev labelToSpec {n : ℕ} :
    Sigma (Result (n := n)) → Sigma (PrefixSums.Op.Result (ZMod 2)) :=
  Cslib.CellProbe.pullbackLabel (opToSpec n) (resultToSpecEquiv n)

private theorem labelToSpec_injective {n : ℕ} : Function.Injective (labelToSpec (n := n)) :=
  Cslib.CellProbe.pullbackLabel_injective (opToSpec_injective n) (resultToSpecEquiv n)

private theorem sum_take_eq_sum_range (s : List (ZMod 2)) {m : ℕ} (hm : m ≤ s.length) :
    (s.take m).sum = ∑ k ∈ range m, s.getD k 0 := by
  have h := (List.sum_range_getD_eq_sum_map (s.take m) 0 id).symm
  rw [List.map_id, List.length_take, Nat.min_eq_left hm] at h
  exact h.trans (sum_congr rfl fun k hk => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (mem_range.mp hk)])

private def updateIndices {n : ℕ} (ops : List (Op n)) : List (Fin n) :=
  ops.filterMap fun
    | .update i _ => some i
    | .query _ => none

private theorem nodup_updateIndices_fsPrefix {β L n : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (X : FSInput β L) (t : Fin (β ^ L)) :
    (updateIndices (fsPrefix hβ hn X t)).Nodup := by
  have hof : (updateIndices (fsUpdates hβ hn X)).Nodup := by
    have hmap : updateIndices (fsUpdates hβ hn X) =
        List.ofFn fun s : Fin (β ^ L) => (⟨rev β L s, (rev_lt hβ L s).trans_le hn⟩ : Fin n) := by
      unfold updateIndices fsUpdates
      rw [List.ofFn_eq_map, List.filterMap_map, List.ofFn_eq_map]
      simp
    rw [hmap, List.nodup_ofFn]
    exact fun s₁ s₂ heq => Fin.ext (rev_injOn hβ s₁.isLt s₂.isLt (congrArg Fin.val heq))
  exact hof.sublist ((List.take_sublist t.val _).filterMap _)

private theorem run_prefixSums_map_opToSpec {n : ℕ} (ops : List (Op n))
    (hnodup : (updateIndices ops).Nodup) :
    ∀ (s : List (ZMod 2)) (A : Fin n → ZMod 2),
      s.length = n → (∀ j : Fin n, s.getD j.val 0 = A j) →
      (∀ i b, Op.update i b ∈ ops → A i = 0) →
      ((PrefixSums.spec (ZMod 2)).run s (ops.map (opToSpec n))).1.length = n ∧
      (∀ j : Fin n,
        ((PrefixSums.spec (ZMod 2)).run s (ops.map (opToSpec n))).1.getD j.val 0 =
          ops.foldl applyOp A j) := by
  induction ops with
  | nil => exact fun _ _ hs hA _ => ⟨hs, hA⟩
  | cons o rest ih =>
    intro s A hs hA hzero
    cases o with
    | update i b =>
      change (i :: updateIndices rest).Nodup at hnodup
      rw [List.nodup_cons] at hnodup
      have hA' : ∀ j : Fin n,
          (PrefixSums.addAt s i.val b).getD j.val 0 = Function.update A i b j := fun j => by
        rw [PrefixSums.getD_addAt s b (hs ▸ i.isLt)]
        split_ifs with hj
        · cases Fin.ext hj
          simpa [List.getD_eq_getElem?_getD] using (hA i).trans (hzero i b List.mem_cons_self)
        · simp only [Function.update_of_ne (fun h => hj (congrArg Fin.val h)), hA j]
      have hzero' : ∀ i' b', Op.update i' b' ∈ rest → Function.update A i b i' = 0 :=
        fun i' b' hm => by
          have hne : i' ≠ i := fun heq => hnodup.1 (heq ▸ List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
          rw [Function.update_of_ne hne]
          exact hzero i' b' (List.mem_cons_of_mem _ hm)
      simpa only [List.map_cons, StateTransitionSpec.run_cons, StateTransitionSpec.stepFn,
        PrefixSums.spec, PrefixSums.step, opToSpec, List.foldl_cons, applyOp] using
        ih hnodup.2 (PrefixSums.addAt s i.val b) (Function.update A i b)
          (by rw [PrefixSums.length_addAt, hs]) hA' hzero'
    | query q =>
      change (updateIndices rest).Nodup at hnodup
      simpa only [List.map_cons, StateTransitionSpec.run_cons, StateTransitionSpec.stepFn,
        PrefixSums.spec, PrefixSums.step, opToSpec, List.foldl_cons, applyOp] using
        ih hnodup s A hs hA fun i' b' hm => hzero i' b' (List.mem_cons_of_mem _ hm)

private theorem run_prefixSums_fsFullSeq {β L n : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (X : FSInput β L) (t q : Fin (β ^ L)) :
    ((PrefixSums.spec (ZMod 2)).run (List.replicate n 0)
        ((fsFullSeq hβ hn X t q).map (opToSpec n))).2.getLast? =
      some ⟨.sum ((fsQueryIdx hn q).val + 1), fsAnswer t X q⟩ := by
  obtain ⟨hpref_len, hpref_get⟩ := run_prefixSums_map_opToSpec (fsPrefix hβ hn X t)
    (nodup_updateIndices_fsPrefix hβ hn X t) (List.replicate n 0) 0 List.length_replicate
    (fun _ => by simp [List.getD_eq_getElem?_getD]) (fun _ _ _ => rfl)
  unfold fsFullSeq
  rw [List.map_append, StateTransitionSpec.run_append, List.map_singleton,
    StateTransitionSpec.run_cons, StateTransitionSpec.run_nil]
  simp only [StateTransitionSpec.stepFn, PrefixSums.spec, PrefixSums.step, opToSpec,
    List.getLast?_append, List.getLast?_singleton, Option.some_or]
  refine congrArg (fun x : ZMod 2 =>
    some (⟨PrefixSums.Op.sum ((fsQueryIdx hn q).val + 1), x⟩ :
      Sigma (PrefixSums.Op.Result (ZMod 2)))) ?_
  rw [sum_take_eq_sum_range _ (hpref_len.symm ▸ (fsQueryIdx hn q).isLt),
    ← prefixParity_fsPrefix hβ hn X t q, prefixParity_eq_sum_range]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k < n := (mem_range.mp hk).trans_le (fsQueryIdx hn q).isLt
  rw [dite_eq_left hkn, hpref_get ⟨k, hkn⟩]
  rfl

private theorem validHistory_prefixSums_zmod2 (s : List (ZMod 2))
    (ops : List (PrefixSums.Op (ZMod 2))) :
    (PrefixSums.spec (ZMod 2)).ValidHistory s ops :=
  (PrefixSums.spec (ZMod 2)).validHistory_of_forall_valid (fun _ _ => trivial) s ops

private theorem validOpSeq_prefixSums_zmod2 (n : ℕ) (ops : List (PrefixSums.Op (ZMod 2))) :
    ((PrefixSums.spec (ZMod 2)).toObliviousSequenceSpec (List.replicate n 0)).ValidOpSeq ops :=
  ((PrefixSums.spec (ZMod 2)).validOpSeq_iff_validHistory _ _).mpr
    (validHistory_prefixSums_zmod2 _ _)

private theorem mem_map_opToSpec_of_isUpdate {n : ℕ} {ops : List (Op n)}
    (hops : ∀ o ∈ ops, ∃ j b, o = .update j b) {o : PrefixSums.Op (ZMod 2)}
    (ho : o ∈ ops.map (opToSpec n)) :
    ∃ pos δ, pos < n ∧ o = .add pos δ := by
  obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
  obtain ⟨j, b, rfl⟩ := hops o' ho'
  exact ⟨j.val, b, j.isLt, rfl⟩

private theorem totalCost_prefixSums_le {n : ℕ} (c : List (ZMod 2) → PrefixSums.Op (ZMod 2) → ℕ)
    {tu : ℕ} (htu : ∀ s pos δ, pos < n → c s (.add pos δ) ≤ tu)
    {β L : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (X : FSInput β L) :
    (PrefixSums.spec (ZMod 2)).totalCost c (List.replicate n 0)
        ((fsUpdates hβ hn X).map (opToSpec n)) ≤
      β ^ L * tu := by
  have hgen : ∀ (s : List (ZMod 2)) (l : List (Op n)),
      (∀ o ∈ l, ∃ i b, o = .update i b) →
      (PrefixSums.spec (ZMod 2)).totalCost c s (l.map (opToSpec n)) ≤ l.length * tu := by
    intro s l hl
    induction l generalizing s with
    | nil => simp
    | cons o rest ih =>
      obtain ⟨i, b, rfl⟩ := hl o List.mem_cons_self
      have hrec := ih ((PrefixSums.spec (ZMod 2)).stepFn s (.add i.val b)).1
        fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')
      have hstep := htu s i.val b i.isLt
      simp only [List.map_cons, StateTransitionSpec.totalCost_cons, List.length_cons, Nat.succ_mul,
        opToSpec]
      omega
  simpa only [length_fsUpdates] using
    hgen (List.replicate n 0) (fsUpdates hβ hn X) (fun _ ho => mem_fsUpdates_isUpdate hβ hn X ho)

/-- **Deterministic update-prefix chronogram lower bound on `PrefixSums.spec (ZMod 2)`**
(update-prefix variant of the chronogram method of [FredmanSaks1989] and [PatrascuDemaine2006],
§3.1): any certified deterministic `DataStructure.CellProbe.StateTransitionImpl` on an `n`-bit
array with `S ≤ 2 ^ (c * w)` cells of `w` bits, update charge `≤ tu` on in-bounds `.add`
operations (`C.charge` on `.sum` is unused), and actual single-query probes
`(P.step (.sum len)).probes (P.runSeq ops).2 ≤ tq` on memories reachable after in-bounds
`.add`-only sequences `ops` satisfies
`Nat.log (max 32 (32 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 1024 * tq`. Reads and writes
are allowed during queries, and `htq` bounds actual query probes, so an amortized `.sum` charge
alone does not give `htq` (for example, `bufferedPrefix4Impl` spends saved potential during queries,
satisfies `htq` at `tq = 10`, and fails it at `tq = 2`); the public name is preserved for API
stability. -/
theorem log_le_of_prefixSums_det_stateTransitionImpl {n S c w tu tq : ℕ}
    (hS : S ≤ 2 ^ (c * w))
    {P : Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod 2)) (PrefixSums.Op.Result (ZMod 2)) S w}
    (C : Cslib.DataStructure.CellProbe.StateTransitionImpl (PrefixSums.spec (ZMod 2)) P
      (List.replicate n 0))
    (htu : ∀ s pos δ, pos < n → C.charge s (.add pos δ) ≤ tu)
    (htq : ∀ ops : List (PrefixSums.Op (ZMod 2)),
      (∀ o ∈ ops, ∃ pos δ, pos < n ∧ o = .add pos δ) →
      ∀ len, 1 ≤ len → len ≤ n → (P.step (.sum len)).probes (P.runSeq ops).2 ≤ tq) :
    Nat.log (max 32 (32 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 1024 * tq :=
  FredmanSaksInternal.log_le_of_fs_params (k := 16) (Tu := C.initPotential + tu) hS
    fun hβ hn hβ32 hβ2 hH => by
      let D := P.toIndexed.pullback (opToSpec n) (resultToSpecEquiv n)
      refine FredmanSaksInternal.le_mul_of_query_probe_bound hβ hn D hβ32 hβ2
        (fun t X q => ?_) ?_ (fun X t q => ?_) hH
      · have hrun := C.runSeq_ofFn ((fsFullSeq hβ hn X t q).map (opToSpec n))
          (validHistory_prefixSums_zmod2 _ _)
        obtain ⟨hpb_tr, _, _⟩ := P.toIndexed.runSeq_pullback (opToSpec n) (resultToSpecEquiv n)
          (fsFullSeq hβ hn X t q)
        have hlast := congrArg List.getLast? (hpb_tr.trans hrun.1)
        rw [runSeq_fsFullSeq_fst hβ hn D X t q, List.map_append, List.map_singleton,
          run_prefixSums_fsFullSeq hβ hn X t q] at hlast
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.some.injEq] at hlast
        exact eq_of_heq (Sigma.ext_iff.mp hlast).2
      · exact (sum_le_sum fun X _ => by
          obtain ⟨_, _, hpb_pr⟩ := P.toIndexed.runSeq_pullback (opToSpec n) (resultToSpecEquiv n)
            (fsUpdates hβ hn X)
          exact ((hpb_pr.trans (P.toIndexed_seqProbes _)).trans_le
            ((C.seqProbes_le_ofFn ((fsUpdates hβ hn X).map (opToSpec n))
              (validHistory_prefixSums_zmod2 _ _)).trans
              (Nat.add_le_add_left (totalCost_prefixSums_le C.charge htu hβ hn X) _))).trans
            (FredmanSaksInternal.initPot_add_pow_mul_le hβ)).trans_eq
          (by rw [sum_const, card_univ, smul_eq_mul])
      · obtain ⟨_, hmem, _⟩ := P.toIndexed.runSeq_pullback (opToSpec n) (resultToSpecEquiv n)
          (fsPrefix hβ hn X t)
        rw [hmem, P.toIndexed_runSeq]
        dsimp only [D, IndexedScheme.pullback, Scheme.toIndexed]
        rw [ProbeTree.probes_map]
        exact htq _ (fun _ ho => mem_map_opToSpec_of_isUpdate
          (fun _ => mem_fsPrefix_isUpdate hβ hn X t) ho)
          ((fsQueryIdx hn q).val + 1) (Nat.succ_pos _) (fsQueryIdx hn q).isLt

private theorem log_le_of_prefixSums_rand_aux {n S c w initPot tu tq : ℕ}
    (hS : S ≤ 2 ^ (c * w))
    (P : Cslib.CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod 2))
      (PrefixSums.Op.Result (ZMod 2)) S w)
    (hcorr : ∀ ops : List (PrefixSums.Op (ZMod 2)),
      ∀ tr ∈ ((P.runSeq ops).map Prod.fst).support,
        tr = ((PrefixSums.spec (ZMod 2)).run (List.replicate n 0) ops).2)
    (htu_seq : ∀ (β L : ℕ) (hβ : 0 < β) (hn : β ^ L ≤ n) (X : FSInput β L),
      P.expectedSeqProbes ((fsUpdates hβ hn X).map (opToSpec n)) ≤
        ((initPot + β ^ L * tu : ℕ) : ℝ≥0∞))
    (htq : ∀ ops : List (PrefixSums.Op (ZMod 2)),
      (∀ o ∈ ops, ∃ pos δ, pos < n ∧ o = .add pos δ) →
      ∀ len, 1 ≤ len → len ≤ n → P.expectedStepProbes ops (.sum len) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq :=
  FredmanSaksInternal.log_le_of_randomized_fsUpdates
    (P.pullback (opToSpec n) (resultToSpecEquiv n)) hS
    (fun hβ hn t X q tr htr => by
      have htr' : tr.map labelToSpec ∈
          ((P.runSeq ((fsFullSeq hβ hn X t q).map (opToSpec n))).map Prod.fst).support := by
        rw [← P.runSeq_pullback (opToSpec n) (resultToSpecEquiv n), PMF.map_comp,
          PMF.mem_support_map_iff]
        obtain ⟨tr', htr'', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htr
        exact ⟨tr', htr'', rfl⟩
      have hlast : (tr.map labelToSpec).getLast? =
          some (labelToSpec ⟨.query (fsQueryIdx hn q), fsAnswer t X q⟩) := by
        rw [hcorr _ _ htr', run_prefixSums_fsFullSeq hβ hn X t q]
        rfl
      rw [List.getLast?_map, Option.map_eq_some_iff] at hlast
      obtain ⟨l, hl, hle⟩ := hlast
      rw [hl, labelToSpec_injective hle])
    (fun hβ hn X => by
      rw [P.expectedSeqProbes_pullback]
      exact htu_seq _ _ hβ hn X)
    (fun ops hops i => by
      rw [P.expectedStepProbes_pullback]
      exact htq _ (fun _ ho => mem_map_opToSpec_of_isUpdate hops ho)
        (i.val + 1) (Nat.succ_pos _) i.isLt)

/-- **Las Vegas randomized update-prefix chronogram lower bound on `PrefixSums.spec (ZMod 2)`**
(update-prefix variant of the chronogram method of [FredmanSaks1989] and [PatrascuDemaine2006],
§3.1, via finite-horizon scheme-law fixing and simultaneous two-budget averaging [Yao1977]): any
certified `Randomized.StateTransitionImpl` on an `n`-bit array with `S ≤ 2 ^ (c * w)` cells of `w`
bits, update charge `≤ tu` on in-bounds `.add` operations (`C.charge` on `.sum` is unused), and
actual expected single-query probes `P.expectedStepProbes ops (.sum len) ≤ tq` (averaged over
`P.init` and all internal coins) after every in-bounds `.add`-only sequence `ops` satisfies
`Nat.log (max 32 (64 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq`. Reads and writes
are allowed during queries, and `htq` bounds actual expected query probes, so an amortized `.sum`
charge alone does not give `htq`; the public name is preserved for API stability. -/
theorem log_le_of_prefixSums_rand_stateTransitionImpl {n S c w tu tq : ℕ}
    (hS : S ≤ 2 ^ (c * w))
    {P : Cslib.CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod 2))
      (PrefixSums.Op.Result (ZMod 2)) S w}
    (C : Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl (PrefixSums.spec (ZMod 2))
      P (List.replicate n 0))
    (htu : ∀ s pos δ, pos < n → C.charge s (.add pos δ) ≤ tu)
    (htq : ∀ ops : List (PrefixSums.Op (ZMod 2)),
      (∀ o ∈ ops, ∃ pos δ, pos < n ∧ o = .add pos δ) →
      ∀ len, 1 ≤ len → len ≤ n → P.expectedStepProbes ops (.sum len) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq :=
  log_le_of_prefixSums_rand_aux hS P
    (fun ops tr htr =>
      (C.seq_expected_amortized_ofFn ops (validHistory_prefixSums_zmod2 _ _)).2.1 tr htr)
    (fun _ _ hβ hn X =>
      (C.expectedSeqProbes_le_ofFn ((fsUpdates hβ hn X).map (opToSpec n))
        (validHistory_prefixSums_zmod2 _ _)).trans
        (by exact_mod_cast Nat.add_le_add_left (totalCost_prefixSums_le C.charge htu hβ hn X) _))
    htq

/-- **Las Vegas randomized update-prefix chronogram lower bound on `ObliviousSequenceImpl`**
(update-prefix variant of the chronogram method of [FredmanSaks1989] and [PatrascuDemaine2006],
§3.1, via finite-horizon scheme-law fixing and simultaneous two-budget averaging [Yao1977]): any
certified `ObliviousSequenceImpl` of
`(PrefixSums.spec (ZMod 2)).toObliviousSequenceSpec (List.replicate n 0)` with `S ≤ 2 ^ (c * w)`
cells of `w` bits, update charge `≤ tu` on in-bounds `.add` operations (`C.charge` on `.sum` is
unused), and actual expected single-query probes `P.expectedStepProbes ops (.sum len) ≤ tq`
(averaged over `P.init` and all internal coins) after every in-bounds `.add`-only sequence `ops`
satisfies `Nat.log (max 32 (64 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq`. Reads
and writes are allowed during queries, and `htq` bounds actual expected query probes, so an
amortized `.sum` charge alone does not give `htq`; the public name is preserved for API
stability. -/
theorem log_le_of_prefixSums_obliviousSequenceImpl {n S c w tu tq : ℕ}
    (hS : S ≤ 2 ^ (c * w))
    {P : Cslib.CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod 2))
      (PrefixSums.Op.Result (ZMod 2)) S w}
    (C : Cslib.DataStructure.CellProbe.Randomized.ObliviousSequenceImpl
      ((PrefixSums.spec (ZMod 2)).toObliviousSequenceSpec (List.replicate n 0)) P)
    (htu : ∀ pos δ, pos < n → C.charge (.add pos δ) ≤ tu)
    (htq : ∀ ops : List (PrefixSums.Op (ZMod 2)),
      (∀ o ∈ ops, ∃ pos δ, pos < n ∧ o = .add pos δ) →
      ∀ len, 1 ≤ len → len ≤ n → P.expectedStepProbes ops (.sum len) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * (C.initPotential + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq :=
  log_le_of_prefixSums_rand_aux hS P
    (fun ops tr htr =>
      (((PrefixSums.spec (ZMod 2)).toObliviousSequenceSpec_contract_iff_of_hasStepFn
        (List.replicate n 0) (validHistory_prefixSums_zmod2 _ _) _).mp
        (C.contract_runSeq (validOpSeq_prefixSums_zmod2 n ops))) tr htr)
    (fun β L hβ hn X => by
      have hcost : (((fsUpdates hβ hn X).map (opToSpec n)).map C.charge).sum ≤ β ^ L * tu := by
        simpa only [List.length_map, length_fsUpdates, smul_eq_mul] using
          List.sum_le_length_nsmul (((fsUpdates hβ hn X).map (opToSpec n)).map C.charge) tu
            fun x hx => by
              obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
              obtain ⟨pos, δ, hpos, rfl⟩ := mem_map_opToSpec_of_isUpdate
                (fun _ => mem_fsUpdates_isUpdate hβ hn X) ho
              exact htu pos δ hpos
      exact (C.expectedSeqProbes_le (validOpSeq_prefixSums_zmod2 n _)).trans
        (by exact_mod_cast Nat.add_le_add_left hcost _))
    htq

end Cslib.DataStructure.PrefixSums.CellProbe
