/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeBasic
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeInv

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Probability.PMF.WeightedCoupling
import CslibFrontier.Tactic.SuppCases

/-!
# Sponge Construction Indifferentiability

This module proves fixed-output-length (`k + 1` rate blocks) indifferentiability upper bounds for
the sponge construction with any non-empty injective padding whose last block is nonzero
(`IsSpongePadding`, instantiated with `Cslib.BitString.pad10star`, which is *not* prefix-free)
after [BertoniDaemenPeetersVanAssche2008] (#5293):

* **Random Transformation (`spongeRF_indifferentiable`)**: distinguishing advantage at most
  `Q² / |C|` for total primitive-call budget `Q` and fixed `k + 1` rate-block output.
* **Random Permutation (`spongeRP_indifferentiable`)**: distinguishing advantage at most
  `Q² / |C| + Q (Q - 1) / (2 |R| |C|)` (proved via the sharper bound `Q² / |C|`) for bidirectional
  `(P, P⁻¹)` queries of total budget `Q` and fixed `k + 1` rate-block output.

Both theorems share a single weighted consistency proof (`spongeCoupled_weighted_init`) over the
unified two-phase coupling from `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeSim`
and `SpongeInv` (imported privately so internal coupling invariants are not re-exported).

## Scope

* **Fixed-output-length model (not VOF/XOF):** `spongeRF_indifferentiable`,
  `spongeRP_indifferentiable`, `spongeRF_pad10star_indifferentiable`, and
  `spongeRP_pad10star_indifferentiable` model fixed `Fin (k + 1) → R` outputs (`k + 1` rate blocks)
  rather than arbitrary-length variable-output / extendable-output functions (VOF/XOF).
* **Information-theoretic / query-bounded model:** These bounds hold against arbitrary probabilistic
  distinguishers of primitive-call cost at most `Q` (`IndiffDistinguisher.CostBounded`), with no
  computational runtime assumption on `D` or `padInv`.
* **Simulator efficiency witness:** `simSpongeRF_queryBounded` and `simSpongeRP_queryBounded`
  certify `IndiffSimulator.QueryBounded 1` (at most `1` ideal-functionality `F`-query **per
  `P`-call**, ignoring private uniform draws).
* **Citation status (unregistered steps):** Tracked under `#5293`;
  `[BertoniDaemenPeetersVanAssche2008]` is cited as background from bibliographic metadata in
  `references.bib` only, without primary PDF inspection, internal theorem/page locators, or
  `CslibFrontierResults/` entries.

## Main results

* `Cslib.Crypto.spongeRF_indifferentiable`: random-transformation sponge indifferentiability bound
  `Q² / |C|`.
* `Cslib.Crypto.spongeRP_indifferentiable`: random-permutation sponge indifferentiability bound
  `Q² / |C| + Q (Q - 1) / (2 |R| |C|)`.
* `Cslib.Crypto.spongeRF_pad10star_indifferentiable`: random-transformation instantiation with
  `Cslib.BitString.pad10star`.
* `Cslib.Crypto.spongeRP_pad10star_indifferentiable`: random-permutation instantiation with
  `Cslib.BitString.pad10star`.

## References

* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.Sponge Cslib.RandomPermutation
open scoped ENNReal

section SpongeWeighted

/-! ### Weight function and pending-count transitions -/

private noncomputable def spongeWeight {M R C : Type} [AddGroup R] [Fintype R] [Zero C] [Fintype C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} (pad : M → List R)
    (st : SpongeCoupledState M R C k) : ℝ≥0∞ :=
  (Fintype.card (R × C) : ℝ≥0∞) ^ st.table.length *
    (Fintype.card R : ℝ≥0∞) ^ spongePending pad st

private theorem spongeCard_inv_mul_rc {R C : Type} [Fintype R] [Nonempty R]
    [Fintype C] [Nonempty C] :
    (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ * (Fintype.card (R × C) : ℝ≥0∞) = 1 := by
  rw [Fintype.card_prod, Nat.cast_mul, mul_assoc, mul_left_comm (Fintype.card C : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    mul_one,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

private theorem spongeFilter_length_flip_one {α β : Type}
    {l : List (α × β)} (hnd : l.Pairwise (fun a b => a.1 ≠ b.1))
    {P Q : α × β → Bool} {p : α × β} (hp : p ∈ l) (hP : P p = true) (hQ : Q p = false)
    (hother : ∀ q ∈ l, q.1 ≠ p.1 → Q q = P q) :
    (l.filter Q).length + 1 = (l.filter P).length := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hnd with ⟨ha, hrest⟩
    rcases List.mem_cons.mp hp with rfl | hr
    · have hflt := List.filter_congr fun q hq =>
        hother q (List.mem_cons_of_mem _ hq) (Ne.symm (ha q hq))
      simp [hP, hQ, hflt]
    · have hih := ih hrest hr (fun q hq => hother q (List.mem_cons_of_mem _ hq))
      simp only [List.filter_cons, hother a List.mem_cons_self (ha p hr)]
      cases P a <;> simp <;> omega

private theorem spongeWalk_cons_fwd_isNone_of_ne {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    {m' : M} {j' : Fin (k + 1)}
    (hne : ∀ prevR pref, st.capTree x.2 = some (prevR, pref) →
      pad m' ++ List.replicate j'.val 0 ≠ pref ++ [-prevR + x.1]) :
    (spongeWalk ((x, y) :: st.table) (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone =
      (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone := by
  cases hw : spongeWalk st.table (0, 0) (pad m' ++ List.replicate j'.val 0) with
  | some v => simp [spongeWalk_cons_preserve hx hw]
  | none =>
    cases hw2 : spongeWalk ((x, y) :: st.table) (0, 0) (pad m' ++ List.replicate j'.val 0) with
    | none => rfl
    | some v =>
      rcases spongeWalk_cons_fwd hinv hfresh hw2 with hold | ⟨pR, pr, hct', hblks', _⟩
      · cases hw.symm.trans hold
      · exact absurd hblks' (hne pR pr hct')

private theorem spongeWalk_cons_fwd_isNone_other {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    (hpad : IsSpongePadding pad) {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    {prevR : R} {pref : List R} {m : M} {j : Fin (k + 1)}
    (hct : st.capTree x.2 = some (prevR, pref))
    (hblks : pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1])
    {m' : M} {j' : Fin (k + 1)} (hne : (m', j') ≠ (m, j)) :
    (spongeWalk ((x, y) :: st.table) (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone =
      (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone :=
  spongeWalk_cons_fwd_isNone_of_ne hinv hx hfresh fun _ _ hct' hblks' => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hct.symm.trans hct'))
    obtain ⟨rfl, hj⟩ := spongePad_replicate_inj hpad (hblks'.trans hblks.symm)
    exact hne (Prod.ext rfl (Fin.ext hj))

private theorem spongePending_stepH {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    (m : M) (d : Fin (k + 1) → R) :
    spongePending pad (spongeStepH st m d) =
      spongePending pad st +
        (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card := by
  let P : (M × Fin (k + 1)) × R → Bool := fun ((m', j'), _) =>
    (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone
  let step (acc : List ((M × Fin (k + 1)) × R)) (j : Fin (k + 1)) :=
    match acc.lookup (m, j) with | some _ => acc | none => ((m, j), d j) :: acc
  have hfold : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
      js.Nodup → (∀ j ∈ js, acc.lookup (m, j) = none →
        spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) = none) →
      ((js.foldl step acc).filter P).length =
        (acc.filter P).length + (js.filter fun j => (acc.lookup (m, j)).isNone).length := by
    intro js
    induction js with
    | nil => intro _ _ _; simp
    | cons j₀ js ih =>
      intro acc hnd hnone
      rcases List.nodup_cons.mp hnd with ⟨hj₀, hnd_js⟩
      rw [List.foldl_cons, List.filter_cons]
      have hother : ∀ j ∈ js, (step acc j₀).lookup (m, j) = acc.lookup (m, j) := fun j hj => by
        dsimp only [step]
        cases acc.lookup (m, j₀) with
        | some _ => rfl
        | none => exact List.lookup_cons_of_ne fun h => hj₀ ((Prod.mk.inj h).2 ▸ hj)
      have hjs : js.filter (fun j => ((step acc j₀).lookup (m, j)).isNone) =
          js.filter (fun j => (acc.lookup (m, j)).isNone) :=
        List.filter_congr fun j hj => by rw [hother j hj]
      rw [ih (step acc j₀) hnd_js (fun j hj hl =>
          hnone j (List.mem_cons_of_mem _ hj) (hother j hj ▸ hl)), hjs]
      dsimp only [step]
      cases hlu : acc.lookup (m, j₀) with
      | some _ => simp
      | none =>
        have hp : P ((m, j₀), d j₀) = true := by simp [P, hnone j₀ List.mem_cons_self hlu]
        simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, Option.isNone_none]
        omega
  have hnone0 : ∀ j ∈ List.finRange (k + 1), st.cacheF.lookup (m, j) = none →
      spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) = none := fun j _ hl => by
    cases hw : spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) with
    | none => rfl
    | some v => have := hinv.completed_eq_cache m j v hw; rw [hl] at this; cases this
  have hcard : ((List.finRange (k + 1)).filter fun j => (st.cacheF.lookup (m, j)).isNone).length =
      (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (k + 1)).filter _)]
    congr 1; ext j; simp
  rw [spongePending, spongeStepH, spongeInsertMissing, ← hcard]
  exact hfold (List.finRange (k + 1)) st.cacheF (List.nodup_finRange (k + 1)) hnone0

/-! ### Uniform-draw weighted cancellation and forward-step weighted lemma -/

open scoped Classical in
private theorem spongeWeighted_uniformRC_single {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (eval : PermQuery (R × C) → R × C)
    (dist : PMF ((R × C) × SpongeCoupledState M R C k))
    (y0 : R × C) (st : SpongeCoupledState M R C k)
    (F : R × C → SpongeCoupledState M R C k) (c : ℝ≥0∞)
    (g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞)
    (heq : dist = (PMF.uniformOfFintype R).bind fun yr =>
      (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F (yr, yc)))
    (hg : ∀ y ∈ dist.support, spongeConsistent pad eval y.2 → y.1 = y0 →
      g y ≤ c * spongeWeight pad y.2)
    (hlen : (F y0).table.length = st.table.length + 1)
    (hpend : spongeConsistent pad eval (F y0) →
      spongePending pad (F y0) = spongePending pad st) :
    Probability.PMF.weightedSupportSum dist
        (fun y => spongeConsistent pad eval y.2 ∧ y.1 = y0) g ≤
      c * spongeWeight pad st := by
  rw [heq]
  refine (Probability.PMF.weightedSupportSum_bind_le (PMF.uniformOfFintype R) _
    (fun yr => yr = y0.1) _ g (fun _ => c * spongeWeight pad st * (Fintype.card R : ℝ≥0∞))
    (fun yr _ y hy hq => by
      supp_cases hy with ⟨yc, rfl⟩
      exact congrArg Prod.fst hq.2)
    (fun yr _ hyr => ?_)).trans ?_
  · subst hyr
    refine Probability.PMF.weightedSupportSum_uniformOfFintype_map_le _ _ g y0.2 _
      (fun yc hne hq => hne (congrArg Prod.snd hq.2)) fun hq => ?_
    have hcons : spongeConsistent pad eval (F y0) := by simpa using hq.1
    have hmem : (y0, F y0) ∈ dist.support := heq ▸ by
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        PMF.mem_support_uniformOfFintype, true_and]
      exact ⟨y0.1, y0.2, rfl⟩
    refine (hg _ hmem hcons rfl).trans_eq ?_
    have hwt : (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ * spongeWeight pad (F y0) =
        spongeWeight pad st := by
      unfold spongeWeight
      rw [hlen, hpend hcons, pow_succ', ← mul_assoc, ← mul_assoc, spongeCard_inv_mul_rc, one_mul]
    rw [← hwt]
    calc
      c * spongeWeight pad (F y0)
          = c * ((Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card R : ℝ≥0∞) *
              ((Fintype.card C : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞) *
                spongeWeight pad (F y0))) := by
            rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
                (ENNReal.natCast_ne_top _),
              ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
                (ENNReal.natCast_ne_top _), one_mul, one_mul]
      _ = _ := by ring
  · unfold Probability.PMF.weightedSupportSum
    rw [tsum_eq_single y0.1]
    · simp only [↓reduceIte, PMF.uniformOfFintype_apply]
      rw [mul_left_comm, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]
    · intro yr hyr
      simp [hyr]

private theorem spongeFresh_of_or_false {R C : Type} [Zero C] [DecidableEq C]
    {T : List ((R × C) × (R × C))} {b : Bool} {c : C}
    (hb : b = false) (h : (b || spongeTouchedCapBool T c) = false) :
    ¬spongeTouchedCap T c := by
  rw [← spongeTouchedCapBool_eq_true_iff]
  simp only [hb, Bool.false_or] at h
  simp [h]

open scoped Classical in
private theorem spongeFwdStep_weighted {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (x : R × C) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) (c : ℝ≥0∞)
    (g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : ∀ y ∈ (spongeCoupledFwdStep k padInv x st).support,
      spongeConsistent pad eval y.2 → y.1 = eval (.forward x) → g y ≤ c * spongeWeight pad y.2) :
    Probability.PMF.weightedSupportSum (spongeCoupledFwdStep k padInv x st)
        (fun y => spongeConsistent pad eval y.2 ∧ y.1 = eval (.forward x)) g ≤
      c * spongeWeight pad st := by
  cases hl : st.table.lookup x with
  | some y =>
    simp only [spongeCoupledFwdStep, hl, Probability.PMF.weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (by simp [spongeCoupledFwdStep, hl]) h.1 h.2
    · exact zero_le
  | none =>
    cases hct : st.capTree x.2 with
    | none =>
      refine spongeWeighted_uniformRC_single eval _ _ st (spongeStepFwdOffTree st x) c g
        (by simp [spongeCoupledFwdStep, hl, hct]) hg rfl fun hcons =>
        congrArg List.length (List.filter_congr fun _ _ =>
          spongeWalk_cons_fwd_isNone_of_ne hc.2.1 hl (spongeFresh_of_or_false hc.1 hcons.1)
            fun _ _ h => by cases hct.symm.trans h)
    | some pair =>
      let blks := pair.2 ++ [-pair.1 + x.1]
      cases hdec : spongeDecodePos k padInv blks with
      | none =>
        refine spongeWeighted_uniformRC_single eval _ _ st (spongeStepFwdOnTree st x blks) c g
          (by simp [spongeCoupledFwdStep, hl, hct, hdec, blks]) hg rfl fun hcons =>
          congrArg List.length (List.filter_congr fun ⟨⟨m, j⟩, _⟩ _ =>
            spongeWalk_cons_fwd_isNone_of_ne hc.2.1 hl (spongeFresh_of_or_false hc.1 hcons.1)
              fun _ _ h1 h2 => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hct.symm.trans h1))
                cases hdec.symm.trans
                  ((spongeDecodePos_eq_some_iff hpad hpadInv k _ m j).mpr h2.symm))
      | some mj =>
        have hblks : pad mj.1 ++ List.replicate mj.2.val 0 = blks :=
          ((spongeDecodePos_eq_some_iff hpad hpadInv k _ mj.1 mj.2).mp hdec).symm
        have hnew (y : R × C) : spongeWalk ((x, y) :: st.table) (0, 0) blks = some y := by
          simp [blks, spongeWalk_concat, add_neg_cancel_left,
            spongeWalk_cons_preserve hl (hc.2.1.capTree_walk x.2 pair.1 pair.2 hct)]
        cases hcm : st.cacheF.lookup (mj.1, mj.2) with
        | some yr =>
          simp only [spongeCoupledFwdStep, hl, hct, hdec, hcm, blks]
          refine Probability.PMF.weightedSupportSum_uniformOfFintype_map_le _ _ g
            (eval (.forward x)).2 _ (fun _ hne hq => hne (congrArg Prod.snd hq.2)) fun hq => ?_
          have hp : spongePending pad (spongeStepFwdOnTree st x blks (yr, (eval (.forward x)).2)) +
              1 = spongePending pad st :=
            spongeFilter_length_flip_one hc.2.1.cacheF_nodup (List.mem_of_lookup_eq_some hcm)
              (by simp [hblks, blks, spongeWalk_concat, hc.2.1.capTree_walk x.2 pair.1 pair.2 hct,
                add_neg_cancel_left, hl])
              (by simp [spongeStepFwdOnTree, hblks, hnew]) fun _ _ hne =>
              spongeWalk_cons_fwd_isNone_other hpad hc.2.1 hl
                (spongeFresh_of_or_false hc.1 hq.1.1) hct hblks hne
          refine (hg _ (by simp [spongeCoupledFwdStep, hl, hct, hdec, hcm, blks])
            hq.1 hq.2).trans_eq ?_
          simp only [spongeWeight, spongeStepFwdOnTree, List.length_cons, pow_succ',
            Fintype.card_prod, Nat.cast_mul, ← hp]
          ring
        | none =>
          refine spongeWeighted_uniformRC_single eval _ _ st
            (spongeStepFwdDecodeMiss st x blks mj.1 mj.2) c g
            (by simp [spongeCoupledFwdStep, hl, hct, hdec, hcm, blks]) hg rfl fun hcons => by
            simp only [spongePending, spongeStepFwdDecodeMiss, List.filter_cons, hblks, hnew,
              Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            exact congrArg List.length (List.filter_congr fun _ hq =>
              spongeWalk_cons_fwd_isNone_other hpad hc.2.1 hl (spongeFresh_of_or_false hc.1 hcons.1)
                hct hblks (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm _ hq))))

/-! ### Phase 2 and Phase 1 weighted steps -/

open scoped Classical in
private theorem spongePhase2Blocks_weighted {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (cur : R × C) (suf : List R)
    (st : SpongeCoupledState M R C k) (hc : spongeConsistent pad eval st)
    (g : SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : ∀ x ∈ ((spongePhase2Blocks k padInv cur suf).run st).support,
      spongeConsistent pad eval x.2 → g x.2 ≤ spongeWeight pad x.2) :
    Probability.PMF.weightedSupportSum ((spongePhase2Blocks k padInv cur suf).run st)
        (fun x => spongeConsistent pad eval x.2) (fun x => g x.2) ≤
      spongeWeight pad st := by
  induction suf generalizing cur st with
  | nil =>
    simp only [spongePhase2Blocks, StateT.run_pure, PMF.monad_pure_eq_pure,
      Probability.PMF.weightedSupportSum_pure, ite_eq_left_iff.mpr fun h => absurd hc h]
    exact hg (cur, st) (by simp [spongePhase2Blocks, StateT.run_pure]) hc
  | cons b bs ih =>
    simp only [spongePhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (Probability.PMF.weightedSupportSum_bind_le _ _
      (fun y : (R × C) × SpongeCoupledState M R C k =>
        spongeConsistent pad eval y.2 ∧ y.1 = eval (.forward (cur.1 + b, cur.2)))
      (fun x : (R × C) × SpongeCoupledState M R C k => spongeConsistent pad eval x.2)
      (fun x => g x.2) (fun y => spongeWeight pad y.2)
      (fun y hy1 x hx2 hxcons => by
        have hg1 := spongeFwdStep_grow k padInv (cur.1 + b, cur.2) st y hy1
        have hg2 := spongePhase2Blocks_grow k padInv y.1 bs y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hg2.2.1 hb).symm.trans hxcons.1)
        exact ⟨⟨hybad, spongeFwdStep_preserves_goodInv hpad hpadInv (cur.1 + b, cur.2) st
            hc.1 hc.2.1 y.1 y.2 hy1 hybad, fun e he => hxcons.2.2.1 e (hg2.2.2.1 e he),
            fun e he => hxcons.2.2.2 e (hg2.2.2.2.1 e he)⟩,
          (hxcons.2.2.1 _ (hg2.2.2.1 _ hg1.2.2.2.1)).symm⟩)
      (fun y hy1 hy => ih y.1 y.2 hy.1 fun x hx2 hxcons =>
        hg x ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy1, hx2⟩) hxcons)).trans ?_
    simpa only [one_mul] using spongeFwdStep_weighted hpad hpadInv eval (cur.1 + b, cur.2)
      st hc 1 (fun y => spongeWeight pad y.2) fun _ _ _ _ => by rw [one_mul]

open scoped Classical in
private theorem spongePhase2All_weighted {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (ms : List M) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st)
    (hpend : ∀ m (j : Fin (k + 1)), (st.cacheF.lookup (m, j)).isSome →
      (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone → m ∈ ms) :
    Probability.PMF.weightedSupportSum ((spongePhase2All pad k padInv ms).run st)
        (fun x => spongeConsistent pad eval x.2)
        (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length) ≤
      spongeWeight pad st := by
  induction ms generalizing st with
  | nil =>
    have hp0 : spongePending pad st = 0 := by
      unfold spongePending
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro ⟨⟨m', j'⟩, _⟩ hp hnone
      exact List.not_mem_nil (hpend m' j'
        (by simp [(List.lookup_eq_some_iff_mem (List.nodup_iff_pairwise_ne.mpr
          (List.pairwise_map.mpr hc.2.1.cacheF_nodup))).mpr hp]) hnone)
    simp [spongePhase2All, StateT.run_pure, hc, spongeWeight, hp0]
  | cons m ms ih =>
    simp only [spongePhase2All, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (Probability.PMF.weightedSupportSum_bind_le _ _
      (fun y : (R × C) × SpongeCoupledState M R C k => spongeConsistent pad eval y.2)
      (fun x : Unit × SpongeCoupledState M R C k => spongeConsistent pad eval x.2)
      (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length)
      (fun y => spongeWeight pad y.2)
      (fun y hy1 x hx2 hxcons => by
        have hmon := spongePhase2All_mono pad k padInv ms y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hmon.1 hb).symm.trans hxcons.1)
        exact ⟨hybad, (spongePhase2Blocks_preserves_goodInv hpad hpadInv (pref := [])
            (suf := pad m ++ List.replicate k 0) hc.1 hc.2.1 rfl hy1 hybad).1,
          fun e he => hxcons.2.2.1 e (hmon.2.1 e he),
          fun e he => hxcons.2.2.2 e (hmon.2.2.1 e he)⟩)
      (fun y hy1 hycons => by
        obtain ⟨hyinv, hypre⟩ := spongePhase2Blocks_preserves_goodInv hpad hpadInv (pref := [])
          (suf := pad m ++ List.replicate k 0) hc.1 hc.2.1 rfl hy1 hycons.1
        have hgrow := spongePhase2Blocks_grow k padInv (0, 0) (pad m ++ List.replicate k 0) st y hy1
        refine ih y.2 hycons fun m' j hcf hnone => ?_
        have hne : m' ≠ m := fun heq => by
          subst heq
          have hpre : pad m' ++ List.replicate j.val 0 <+: [] ++ (pad m' ++ List.replicate k 0) :=
            ⟨List.replicate (k - j.val) 0, by
              rw [List.nil_append, List.append_assoc, ← List.replicate_add,
                Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]⟩
          have := hypre _ hpre
          simp only [Option.isNone_iff_eq_none] at hnone
          simp [hnone] at this
        have hcf0 := hc.2.1.hQueries_in_cache m' (hgrow.2.2.2.2 ▸ hyinv.pending_in_hQueries m' j
          hcf hnone) j
        have hn0 : (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j.val 0)).isNone := by
          cases hw : spongeWalk st.table (0, 0) (pad m' ++ List.replicate j.val 0) with
          | none => rfl
          | some v => simp [spongeWalk_mono_of_sub hgrow.2.2.1 hyinv.table_nodup_dom hw] at hnone
        exact (List.mem_cons.mp (hpend m' j hcf0 hn0)).resolve_left hne)).trans ?_
    exact spongePhase2Blocks_weighted hpad hpadInv eval (0, 0) (pad m ++ List.replicate k 0)
      st hc (fun s => spongeWeight pad s) fun _ _ _ => le_rfl

open scoped Classical in
private theorem spongeWeighted_H_step {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C) (m : M) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) (c : ℝ≥0∞)
    (g : (Fin (k + 1) → R) × SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : ∀ y ∈ (spongePhase1Handler k padInv (.inr (.inl m)) st).support,
      spongeConsistent pad eval y.2 → y.1 = spongeEval (fun x => eval (.forward x)) pad k m →
      g y ≤ c * spongeWeight pad y.2) :
    Probability.PMF.weightedSupportSum (spongePhase1Handler k padInv (.inr (.inl m)) st)
        (fun y => spongeConsistent pad eval y.2 ∧
          y.1 = spongeEval (fun x => eval (.forward x)) pad k m) g ≤
      c * spongeWeight pad st := by
  let d0 := spongeEval (fun x => eval (.forward x)) pad k m
  have hagree0 : ∀ j r, st.cacheF.lookup (m, j) = some r → d0 j = r := fun j r hl => by
    simpa [d0] using hc.2.2.2 _ (List.mem_of_lookup_eq_some hl)
  have hfill : spongeFillMsg st.cacheF m d0 = (Fintype.card R : ℝ≥0∞)⁻¹ ^
      (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card := by
    rw [spongeFillMsg, Probability.PMF.pi_apply, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases hl : st.cacheF.lookup (m, j) with
    | some r => simp [hagree0 j r hl]
    | none => simp
  have hstep : spongePhase1Handler k padInv (.inr (.inl m)) st =
      (spongeFillMsg st.cacheF m).map fun d => (d, spongeStepH st m d) := rfl
  rw [hstep, Probability.PMF.weightedSupportSum_map]
  unfold Probability.PMF.weightedSupportSum
  rw [tsum_eq_single d0]
  · split_ifs with h
    · have hsupp : d0 ∈ (spongeFillMsg st.cacheF m).support := by
        rw [PMF.mem_support_iff, hfill]
        exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      have hgb := hg (d0, spongeStepH st m d0)
        (hstep ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨d0, hsupp, rfl⟩) h.1 h.2
      refine (mul_le_mul_of_nonneg_left hgb zero_le).trans_eq ?_
      rw [hfill]
      unfold spongeWeight
      rw [spongePending_stepH hc.2.1 m d0, pow_add, spongeStepH]
      set u := (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card
      have hp : (Fintype.card R : ℝ≥0∞)⁻¹ ^ u * (Fintype.card R : ℝ≥0∞) ^ u = 1 := by
        rw [← mul_pow, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_pow]
      calc
        _ = c * ((Fintype.card (R × C) : ℝ≥0∞) ^ st.table.length *
              (Fintype.card R : ℝ≥0∞) ^ spongePending pad st) *
              ((Fintype.card R : ℝ≥0∞)⁻¹ ^ u * (Fintype.card R : ℝ≥0∞) ^ u) := by ring
        _ = _ := by rw [hp, mul_one]
    · simp
  · intro d hd
    split_ifs with h
    · exact absurd h.2 hd
    · exact mul_zero _

open scoped Classical in
private theorem spongeWeighted_inv_step {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C) (y : R × C) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) (c : ℝ≥0∞)
    (g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : ∀ z ∈ (spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st).support,
      spongeConsistent pad eval z.2 → z.1 = eval (.inverse y) → g z ≤ c * spongeWeight pad z.2) :
    Probability.PMF.weightedSupportSum (spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st)
        (fun z => spongeConsistent pad eval z.2 ∧ z.1 = eval (.inverse y)) g ≤
      c * spongeWeight pad st := by
  cases hi : invLookup st.table y with
  | some x =>
    have hstep : spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st = PMF.pure (x, st) := by
      simp [spongePhase1Handler, hi]
    rw [hstep, Probability.PMF.weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (hstep ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    exact spongeWeighted_uniformRC_single eval _ (eval (.inverse y)) st
      (fun x => spongeStepInv st x y) c g (by simp [spongePhase1Handler, hi]) hg
      (by simp [spongeStepInv]) fun hcons =>
      congrArg List.length (List.filter_congr fun ⟨⟨_, _⟩, _⟩ _ => by
        dsimp only [spongeStepInv]
        rw [spongeWalk_cons_inv hc.2.1 (spongeFresh_of_or_false hc.1 hcons.1)])

end SpongeWeighted

/-! ### Sponge RF and Sponge RP Indifferentiability -/

open scoped Classical in
private theorem one_le_card_pow_mul_extPerms {α : Type} [Fintype α] [DecidableEq α]
    (T : List (α × α)) (hdom : T.Pairwise (fun a b => a.1 ≠ b.1))
    (hrng : T.Pairwise (fun a b => a.2 ≠ b.2)) :
    1 ≤ (Fintype.card α : ℝ≥0∞) ^ T.length *
      (PMF.uniformOfFintype (Equiv.Perm α)).toOuterMeasure {π | AgreesWith T π} := by
  have hcard : Fintype.card (Equiv.Perm α) ≤ Fintype.card α ^ T.length * (extPerms T).card := by
    induction T with
    | nil => simp
    | cons p T ih =>
      rcases List.pairwise_cons.mp hdom with ⟨hdx, hdom'⟩
      rcases List.pairwise_cons.mp hrng with ⟨hry, hrng'⟩
      have hx : T.lookup p.1 = none :=
        List.lookup_eq_none_iff.mpr fun q hq => bne_iff_ne.mpr (hdx q hq)
      have hy : p.2 ∈ unusedRange T :=
        mem_unusedRange_iff.mpr (invLookup_eq_none_iff.mpr fun q hq => (hry q hq).symm)
      have hrec := card_extPerms_eq_card_unusedRange_mul hx hy
      have hu : (unusedRange T).card ≤ Fintype.card α := Finset.card_le_univ _
      calc
        Fintype.card (Equiv.Perm α)
            ≤ Fintype.card α ^ T.length * (extPerms T).card := ih hdom' hrng'
        _ = Fintype.card α ^ T.length * ((unusedRange T).card * (extPerms (p :: T)).card) := by
            rw [hrec]
        _ ≤ Fintype.card α ^ T.length * (Fintype.card α * (extPerms (p :: T)).card) := by gcongr
        _ = Fintype.card α ^ (p :: T).length * (extPerms (p :: T)).card := by
            simp only [List.length_cons, pow_succ']; ring
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
  have heq : (Finset.univ.filter (· ∈ {π : Equiv.Perm α | AgreesWith T π})).card =
      (extPerms T).card := congrArg Finset.card (Finset.ext fun _ => by simp [mem_extPerms_iff])
  rw [heq]
  calc
    (1 : ℝ≥0∞)
        = (Fintype.card (Equiv.Perm α) : ℝ≥0∞) * (Fintype.card (Equiv.Perm α) : ℝ≥0∞)⁻¹ :=
          (ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _)).symm
    _ ≤ ((Fintype.card α : ℝ≥0∞) ^ T.length * ((extPerms T).card : ℝ≥0∞)) *
          (Fintype.card (Equiv.Perm α) : ℝ≥0∞)⁻¹ := by gcongr; exact_mod_cast hcard
    _ = _ := mul_assoc _ _ _

private def spongeLiftRF {M R C : Type} {k : ℕ}
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    ProbOracleComp (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool :=
  interpret (fun q : ℕ ⊕ (M ⊕ (R × C)) =>
    match q with
    | .inl n => query (spec := probOracleSpec
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) (.inl n)
    | .inr (.inl m) => query (spec := probOracleSpec
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) (.inr (.inl m))
    | .inr (.inr x) => query (spec := probOracleSpec
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)))
        (.inr (.inr (.forward x)))) D

private theorem spongeLiftRF_no_inverse {M R C : Type} {k : ℕ}
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    QueriesSatisfy
      (Sum.elim (fun _ => True) fun q : M ⊕ PermQuery (R × C) =>
        match q with | .inr (.inverse _) => False | _ => True)
      (spongeLiftRF D) := by
  induction D using OracleComp.induction with
  | pure a => rw [spongeLiftRF, interpret_pure]; exact QueriesSatisfy.pure _
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, spongeLiftRF, interpret_bind, interpret_query]
    rcases q with n | (m | x) <;>
      exact QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun a => by simpa [spongeLiftRF] using ih a⟩

private theorem costBounded_spongeLiftRF {M R C : Type} {pad : M → List R} {k Q : ℕ}
    {D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)}
    (hQ : D.CostBounded (spongeRFCost pad k) Q) :
    IndiffDistinguisher.CostBounded (spongeRPCost pad k) (spongeLiftRF D) Q := by
  induction hQ with
  | pure a n => rw [spongeLiftRF, interpret_pure]; exact IsCostBounded.pure a n
  | liftBind q cont n _ ih =>
    rw [spongeLiftRF, interpret_bind, interpret_query]
    rcases q with r | (m | x)
    · exact IsCostBounded.liftBind (Sum.inl r) _ n ih
    · exact IsCostBounded.liftBind (Sum.inr (Sum.inl m)) _ n ih
    · exact IsCostBounded.liftBind (Sum.inr (Sum.inr (PermQuery.forward x))) _ n ih

private theorem indiffRealFixed_spongeLiftRF {M R C : Type} [AddGroup R] [Zero C]
    (pad : M → List R) (k : ℕ) (f : R × C → R × C) (eval : PermQuery (R × C) → R × C)
    (heval : ∀ x, eval (.forward x) = f x)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    indiffRealFixed (spongeRPConstruction pad k) eval (spongeLiftRF D) =
      indiffRealFixed (spongeRFConstruction pad k) f D := by
  unfold indiffRealFixed spongeLiftRF
  rw [interpret_interpret]
  congr 1 with q
  rcases q with n | (m | x)
  · simp [sumHandler]
  · simp only [interpret_query, sumHandler, interpret_spongeRPConstruction_pure,
      interpret_spongeRFConstruction_pure, show (fun x => eval (.forward x)) = f from funext heval]
  · simp only [interpret_query, sumHandler, heval]

private theorem indiffIdealGame_simSpongeRF_eq_simSpongeRP_liftRF {M R C : Type}
    [DecidableEq M] [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    indiffIdealGame (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRF k padInv) D =
      indiffIdealGame (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
        (spongeLiftRF D) := by
  unfold indiffIdealGame spongeLiftRF
  congr 1
  funext f₀
  rw [interpret_interpret]
  have hact : indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRF k padInv) =
      fun q => interpret (indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R))
        (simSpongeRP k padInv)) (match q with
          | .inl n => query (spec := probOracleSpec
              (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) (Sum.inl n)
          | .inr (.inl m) => query (spec := probOracleSpec
              (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) (Sum.inr (Sum.inl m))
          | .inr (.inr x) => query (spec := probOracleSpec
              (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)))
              (Sum.inr (Sum.inr (.forward x)))) := by
    funext q
    rcases q with n | (m | x)
    · dsimp only
      rw [interpret_query]
      rfl
    · dsimp only
      rw [interpret_query]
      rfl
    · dsimp only
      rw [interpret_query]
      rfl
  rw [hact]
  rfl

open scoped Classical in
private theorem spongeCoupled_weighted_init {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {pad : M → List R} (hpad : IsSpongePadding pad) {k : ℕ}
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (ValidQ : M ⊕ PermQuery (R × C) → Prop)
    (hD : QueriesSatisfy (Sum.elim (fun _ => True) ValidQ) D)
    (hinv_ok : ∀ y, ValidQ (.inr (.inverse y)) → ∀ x, eval (.forward x) = y ↔ x = eval (.inverse y))
    (b : Bool) :
    Probability.PMF.weightedSupportSum (spongeCoupledRun pad k padInv D)
        (fun x => x.1 = b ∧ spongeConsistent pad eval x.2)
        (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval D b := by
  have hc0 : spongeConsistent pad eval (spongeCoupledInit (k := k)) :=
    ⟨rfl, spongeGoodInv_init pad hpad, fun _ h => by simp [spongeCoupledInit] at h,
      fun _ h => by simp [spongeCoupledInit] at h⟩
  have hw := indiffCoupled_weighted (spongeRPConstruction pad k) eval
    (fun m => spongeEval (fun x => eval (.forward x)) pad k m)
    (fun m => interpret_spongeRPConstruction_pure eval pad k m)
    (spongePhase1Handler k padInv) (fun st => (spongePhase2All pad k padInv st.hQueries).run st)
    (spongeConsistent pad eval) (fun s => (Fintype.card (R × C) : ℝ≥0∞) ^ s.table.length)
    (spongeWeight pad) ValidQ (fun _ => rfl)
    (fun st hc => spongePhase2All_weighted hpad hpadInv eval st.hQueries st hc
      hc.2.1.pending_in_hQueries)
    (fun q' st hc hvalid y1 y2 hy cont b' x2 hx hxcons => by
      have hmon := spongeCoupled_run_mono pad k padInv (cont y1) y2 x2 b' hx
      have hybad : y2.bad = false := Bool.eq_false_iff.mpr fun hb =>
        Bool.noConfusion ((hmon.1 hb).symm.trans hxcons.1)
      refine ⟨⟨hybad, spongePhase1_preserves_goodInv hpad hpadInv (.inr q') st hc.1 hc.2.1 y1 y2 hy
          hybad, fun e he => hxcons.2.2.1 e (hmon.2.1 e he),
        fun e he => hxcons.2.2.2 e (hmon.2.2 e he)⟩, ?_⟩
      rcases q' with m | (x | y)
      · supp_cases hy [spongePhase1Handler] with ⟨d, hd, rfl, rfl⟩
        funext j
        have hagree : ∀ j r, st.cacheF.lookup (m, j) = some r → d j = r := fun j r hl => by
          simpa [hl] using (Probability.PMF.mem_support_pi_iff _ _).mp hd j
        exact (by simpa using hxcons.2.2.2 _ (hmon.2.2 _ (List.mem_of_lookup_eq_some
          ((spongeInsertMissing_lookup m d st.cacheF hagree).1 j))) : _ = d j).symm
      · exact (hxcons.2.2.1 _ (hmon.2.1 _
          (spongeFwdStep_grow k padInv x st (y1, y2) hy).2.2.2.1)).symm
      · unfold spongePhase1Handler at hy
        cases hi : invLookup st.table y <;> simp only [hi] at hy
        · supp_cases hy
          exact (hinv_ok y hvalid _).mp (hxcons.2.2.1 _ (hmon.2.1 _ List.mem_cons_self))
        · supp_cases hy
          exact (hinv_ok y hvalid _).mp (hc.2.2.1 _ (mem_of_invLookup_eq_some hi)))
    (fun q' st hc _ c g hg => by
      rcases q' with m | (x | y)
      · exact spongeWeighted_H_step eval m st hc c g hg
      · exact spongeFwdStep_weighted hpad hpadInv eval x st hc c g hg
      · exact spongeWeighted_inv_step eval y st hc c g hg)
    D hD b spongeCoupledInit hc0
  simpa only [spongeCoupledRun, spongeCoupledFrom, spongeWeight, spongeCoupledInit, spongePending,
    List.length_nil, List.filter_nil, pow_zero, mul_one] using hw

open scoped Classical in
/-- Fixed-output-length random-transformation sponge indifferentiability upper bound
(unregistered step after [BertoniDaemenPeetersVanAssche2008], `#5293`): the fixed-output (`k + 1`
rate blocks) sponge construction over a random transformation `f : R × C → R × C` with any
non-empty injective last-nonzero padding `pad` (not required to be prefix-free) is indifferentiable
from a random oracle `M → (Fin (k + 1) → R)` via `simSpongeRF`, with advantage at most `Q² / |C|`
for primitive-call budget `Q`. This is an information-theoretic query-bounded result with no
computational runtime assumption on `D` or `padInv`. -/
theorem spongeRF_indifferentiable {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (hpad : IsSpongePadding pad) (k : ℕ)
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRFCost pad k) Q) :
    indiffAdvantage (spongeRFConstruction pad k) (indiffEagerUniformFunc (R × C) (R × C))
      (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRF k padInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card C := by
  let evalF : (R × C → R × C) → PermQuery (R × C) → R × C := fun f q =>
    match q with | .forward x => f x | .inverse _ => (0, 0)
  refine indiffAdvantage_le_of_coupled (spongeRFConstruction pad k)
    (PMF.uniformOfFintype (R × C → R × C)) (fun f p => f p)
    (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRF k padInv) D
    (spongeCoupledRun pad k padInv (spongeLiftRF D)) (fun s => s.bad = true)
    (fun f s => ∀ p ∈ s.table, f p.1 = p.2) (fun f s => spongeConsistent pad (evalF f) s)
    (fun s => (Fintype.card (R × C) : ℝ≥0∞) ^ s.table.length) Fintype.card_pos
    ((spongeCoupledRun_map_fst pad k padInv (spongeLiftRF D)).trans
      (indiffIdealGame_simSpongeRF_eq_simSpongeRP_liftRF k padInv D).symm)
    (fun _ s hsupp hgood => by
      have hinv := (spongeCoupledRun_good_inv_and_done hpad hpadInv (spongeLiftRF D) hsupp
        (Bool.eq_false_iff.mpr hgood)).1
      rw [Probability.PMF.toOuterMeasure_uniformOfFintype_forall_mem s.table hinv.table_nodup_dom,
        ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))])
    (fun _ s f hsupp hgood =>
      (spongeCoupledRun_good_inv_and_done hpad hpadInv (spongeLiftRF D) hsupp
        (Bool.eq_false_iff.mpr hgood)).2 (evalF f))
    (fun f b => by
      rw [← indiffRealFixed_spongeLiftRF pad k f (evalF f) (fun _ => rfl) D]
      exact spongeCoupled_weighted_init hpad padInv hpadInv (evalF f) (spongeLiftRF D) _
        (spongeLiftRF_no_inverse D) (fun _ h => h.elim) b)
    (spongeCoupledRun_bad_le pad k padInv (costBounded_spongeLiftRF hQ))

open scoped Classical in
/-- Fixed-output-length random-permutation sponge indifferentiability upper bound
(unregistered step after [BertoniDaemenPeetersVanAssche2008], `#5293`): the fixed-output (`k + 1`
rate blocks) sponge construction over an invertible random permutation `(P, P⁻¹)` on `R × C` with
any non-empty injective last-nonzero padding `pad` is indifferentiable from a random oracle
`M → (Fin (k + 1) → R)` via `simSpongeRP`, with advantage at most
`Q² / |C| + Q (Q - 1) / (2 |R| |C|)` for total query budget `Q`. -/
theorem spongeRP_indifferentiable {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (hpad : IsSpongePadding pad) (k : ℕ)
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRPCost pad k) Q) :
    indiffAdvantage (spongeRPConstruction pad k) (indiffEagerUniformPerm (R × C))
      (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card C +
        (Q : ℝ) * ((Q : ℝ) - 1) / (2 * Fintype.card R * Fintype.card C) := by
  have hsharp : indiffAdvantage (spongeRPConstruction pad k) (indiffEagerUniformPerm (R × C))
      (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card C :=
    indiffAdvantage_le_of_coupled (spongeRPConstruction pad k)
      (PMF.uniformOfFintype (Equiv.Perm (R × C))) evalPerm
      (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) D
      (spongeCoupledRun pad k padInv D) (fun s => s.bad = true)
      (fun π s => RandomPermutation.AgreesWith s.table π)
      (fun π s => spongeConsistent pad (evalPerm π) s)
      (fun s => (Fintype.card (R × C) : ℝ≥0∞) ^ s.table.length) Fintype.card_pos
      (spongeCoupledRun_map_fst pad k padInv D)
      (fun _ s hsupp hgood => by
        have hinv := (spongeCoupledRun_good_inv_and_done hpad hpadInv D hsupp
          (Bool.eq_false_iff.mpr hgood)).1
        exact one_le_card_pow_mul_extPerms s.table hinv.table_nodup_dom hinv.table_nodup_rng)
      (fun _ s π hsupp hgood =>
        (spongeCoupledRun_good_inv_and_done hpad hpadInv D hsupp
          (Bool.eq_false_iff.mpr hgood)).2 (evalPerm π))
      (fun π b => spongeCoupled_weighted_init hpad padInv hpadInv (evalPerm π) D (fun _ => True)
        (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) D)
        (fun y _ x => π.eq_symm_apply.symm) b)
      (spongeCoupledRun_bad_le pad k padInv hQ)
  have hnonneg : (0 : ℝ) ≤ (Q : ℝ) * ((Q : ℝ) - 1) / (2 * Fintype.card R * Fintype.card C) := by
    refine div_nonneg ?_ (by positivity)
    cases Q with
    | zero => simp
    | succ q =>
      have h2 : ((q + 1 : ℕ) : ℝ) - 1 = (q : ℝ) := by
        push_cast
        ring
      rw [h2]
      positivity
  linarith

/-! ### Instantiation with `pad10star` (non-prefix-free standard sponge padding) -/

/-- Fixed-output-length random-transformation sponge indifferentiability upper bound instantiated
with `Cslib.BitString.pad10star` (unregistered step after [BertoniDaemenPeetersVanAssche2008],
`#5293`): the fixed-output (`k + 1` rate blocks) sponge over a random transformation on
`BitString r × BitString c` with `r > 0` has indifferentiability advantage at most `Q² / 2^c`. -/
theorem spongeRF_pad10star_indifferentiable {r c : ℕ} (hr : 0 < r) (k : ℕ)
    (D : IndiffDistinguisher (List Bool) (Fin (k + 1) → BitString r)
      (BitString r × BitString c) (BitString r × BitString c)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRFCost (spongePad10Star r) k) Q) :
    indiffAdvantage (spongeRFConstruction (spongePad10Star r) k)
      (indiffEagerUniformFunc (BitString r × BitString c) (BitString r × BitString c))
      (indiffLazyUniformRO (List Bool) (Fin (k + 1) → BitString r))
      (simSpongeRF k (spongeUnpad10Star r)) D ≤
      (Q : ℝ) ^ 2 / Fintype.card (BitString c) :=
  spongeRF_indifferentiable (spongePad10Star r) (isSpongePadding_pad10star hr) k
    (spongeUnpad10Star r) (spongeUnpad10Star_eq_some_iff hr) D Q hQ

/-- Fixed-output-length random-permutation sponge indifferentiability upper bound instantiated with
`Cslib.BitString.pad10star` (unregistered step after [BertoniDaemenPeetersVanAssche2008], `#5293`):
the fixed-output (`k + 1` rate blocks) sponge over an invertible random permutation `(P, P⁻¹)` on
`BitString r × BitString c` with `r > 0` has indifferentiability advantage at most
`Q² / 2^c + Q (Q - 1) / (2 · 2^r · 2^c)`. -/
theorem spongeRP_pad10star_indifferentiable {r c : ℕ} (hr : 0 < r) (k : ℕ)
    (D : IndiffDistinguisher (List Bool) (Fin (k + 1) → BitString r)
      (PermQuery (BitString r × BitString c)) (BitString r × BitString c)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRPCost (spongePad10Star r) k) Q) :
    indiffAdvantage (spongeRPConstruction (spongePad10Star r) k)
      (indiffEagerUniformPerm (BitString r × BitString c))
      (indiffLazyUniformRO (List Bool) (Fin (k + 1) → BitString r))
      (simSpongeRP k (spongeUnpad10Star r)) D ≤
      (Q : ℝ) ^ 2 / Fintype.card (BitString c) +
        (Q : ℝ) * ((Q : ℝ) - 1) /
          (2 * Fintype.card (BitString r) * Fintype.card (BitString c)) :=
  spongeRP_indifferentiable (spongePad10Star r) (isSpongePadding_pad10star hr) k
    (spongeUnpad10Star r) (spongeUnpad10Star_eq_some_iff hr) D Q hQ

end Cslib.Crypto
