/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CellProbe.Randomized
public import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.Instance

import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.Amortized
import CslibFrontier.Probability.Minimax
import Mathlib.Tactic.Ring

/-!
# Las Vegas randomized Fredman–Saks lower bound via two-budget Yao averaging

Lifts the deterministic amortized Fredman–Saks lower bound
(`CslibFrontier/DataStructure/PrefixSums/CellProbe/FredmanSaksRandomized/Amortized.lean`) to
zero-error (Las Vegas) randomized cell-probe schemes `Cslib.CellProbe.Randomized.Scheme` via
cell-probe Yao averaging (`Cslib.CellProbe.Randomized.Scheme.runSeq_eq_indexedSchemeLaw_bind`,
[Yao1977]) with simultaneous two-budget Markov coin fixing on update and query probes.

## Main definitions

* `Cslib.DataStructure.PrefixSums.CellProbe.AnswersQueriesRandomized`: zero-error (Las Vegas)
  correctness for a randomized cell-probe scheme on dynamic prefix parity.

## Main results

* `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_expectedProbes_of_randomized`: expected-probe
  Las Vegas Fredman–Saks lower bound.
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_randomized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_randomized_word`: logarithmic Las Vegas
  Fredman–Saks lower bounds on `Op n`.

## References

* [M. L. Fredman and M. E. Saks, *The cell probe complexity of dynamic data
  structures*][FredmanSaks1989]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/

public section

namespace Cslib.DataStructure.PrefixSums.CellProbe

open Finset Cslib.CellProbe
open scoped ENNReal

private def opUniv (n : ℕ) : Finset (Op n) :=
  (univ.image fun p : Fin n × ZMod 2 => Op.update p.1 p.2) ∪ (univ.image Op.query)

private theorem mem_opUniv {n : ℕ} (o : Op n) : o ∈ opUniv n := by
  cases o <;> simp [opUniv]

private theorem tsum_mul_finsetSum {α ι : Type*} (s : Finset ι) (μ : α → ℝ≥0∞)
    (f : α → ι → ℝ≥0∞) :
    (∑' a, μ a * ∑ i ∈ s, f a i) = ∑ i ∈ s, ∑' a, μ a * f a i :=
  (tsum_congr fun _ => Finset.mul_sum ..).trans
    (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable)

/-- **Zero-error (Las Vegas) correctness** for a randomized cell-probe scheme on dynamic prefix
parity: every supported transcript of `P.runSeq (ops ++ [.query i])` outputs
`prefixParity (arrayOf ops) i` on its final query. -/
@[expose] def AnswersQueriesRandomized {n S w : ℕ}
    (P : Randomized.Scheme (Op n) Result S w) : Prop :=
  ∀ (ops : List (Op n)) (i : Fin n),
    ∀ tr ∈ ((P.runSeq (ops ++ [.query i])).map Prod.fst).support,
      tr.getLast? = some ⟨.query i, prefixParity (arrayOf ops) i⟩

private theorem fsAnswersOn_of_mem_indexedSchemeLaw {β L n S w : ℕ} (hβ : 0 < β)
    (hn : β ^ L ≤ n) [∀ o : Op n, Inhabited (Result o)]
    (P : Randomized.Scheme (Op n) Result S w)
    (hP : ∀ (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)),
      ∀ tr ∈ ((P.runSeq (fsFullSeq hβ hn X t q)).map Prod.fst).support,
        tr.getLast? = some ⟨.query (fsQueryIdx hn q), fsAnswer t X q⟩)
    {D : IndexedScheme (Op n) Result S w}
    (hD : D ∈ (P.indexedSchemeLaw (β ^ L + 1) (opUniv n)).support)
    (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)) :
    FSAnswersOn hβ hn D t X q := by
  have hlaw := P.runSeq_eq_indexedSchemeLaw_bind
    ((length_fsFullSeq hβ hn X t q).trans_le (Nat.add_le_add_right t.isLt.le 1))
    (fun o _ => mem_opUniv o)
  have htr : (D.runSeq (fsFullSeq hβ hn X t q)).1 ∈
      ((P.runSeq (fsFullSeq hβ hn X t q)).map Prod.fst).support := by
    rw [hlaw, PMF.mem_support_map_iff]
    exact ⟨(_, D.seqProbes (fsFullSeq hβ hn X t q)),
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨D, hD, by simp⟩, rfl⟩
  have hlast := hP t X q _ htr
  rw [runSeq_fsFullSeq_fst hβ hn D X t q] at hlast
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.some.injEq] at hlast
  exact eq_of_heq (Sigma.ext_iff.mp hlast).2

/-- **Las Vegas randomized Fredman–Saks lower bound (expected-probe form):**
if `P : Randomized.Scheme (Op n) Result S w` answers all `(t, X, q)` instances with zero error,
has `E[P.seqProbes (fsUpdates X)] ≤ β ^ L * Tu` on average over `X`, and has expected query
probes `P.expectedStepProbes (fsPrefix X t) (.query q) ≤ tq` on average over `(X, t, q)`, then
`L ≤ 2048 * tq`. -/
theorem le_mul_expectedProbes_of_randomized {β L n S w Tu tq : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)
    (hβ32 : 32 ≤ β) (hβ2 : 2 ∣ β)
    (P : Randomized.Scheme (Op n) Result S w)
    (hP : ∀ (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)),
      ∀ tr ∈ ((P.runSeq (fsFullSeq hβ hn X t q)).map Prod.fst).support,
        tr.getLast? = some ⟨.query (fsQueryIdx hn q), fsAnswer t X q⟩)
    (htu : ∑ X : FSInput β L, P.expectedSeqProbes (fsUpdates hβ hn X) ≤
      ((Fintype.card (FSInput β L) * (β ^ L * Tu) : ℕ) : ℝ≥0∞))
    (htq : ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
      P.expectedStepProbes (fsPrefix hβ hn X t) (.query (fsQueryIdx hn q)) ≤
      ((Fintype.card (FSInput β L) * (β ^ L) ^ 2 * tq : ℕ) : ℝ≥0∞))
    (hH : (S * 2 ^ w + 1) ^ (32 * Tu) ≤ 2 ^ (β / 2)) :
    L ≤ 2048 * tq := by
  have : ∀ o : Op n, Inhabited (Result o) := fun
    | .update _ _ => ⟨()⟩
    | .query _ => ⟨0⟩
  let μ := P.indexedSchemeLaw (β ^ L + 1) (opUniv n)
  let f₁ : IndexedScheme (Op n) Result S w → ℝ≥0∞ := fun D =>
    ((∑ X : FSInput β L, D.seqProbes (fsUpdates hβ hn X) : ℕ) : ℝ≥0∞)
  let f₂ : IndexedScheme (Op n) Result S w → ℝ≥0∞ := fun D =>
    ((∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
      (D.step t.val (.query (fsQueryIdx hn q))).probes
        (D.runSeq (fsPrefix hβ hn X t)).2 : ℕ) : ℝ≥0∞)
  have hfin_pref : ∀ (X : FSInput β L) (t : Fin (β ^ L)),
      P.expectedSeqProbes (fsPrefix hβ hn X t) ≠ ⊤ := fun X t =>
    ne_top_of_le_ne_top (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
      ((Finset.single_le_sum (fun _ _ => zero_le) (mem_univ X)).trans htu))
      (by simpa only [fsPrefix, List.take_append_drop] using
        P.expectedSeqProbes_le_append (fsPrefix hβ hn X t) ((fsUpdates hβ hn X).drop t.val))
  have htsum₁ : (∑' D, μ D * f₁ D) =
      ∑ X : FSInput β L, P.expectedSeqProbes (fsUpdates hβ hn X) := by
    simp_rw [f₁, Nat.cast_sum, tsum_mul_finsetSum]
    exact sum_congr rfl fun X _ => (P.expectedSeqProbes_eq_indexedSchemeLaw_tsum
      (horizon := β ^ L + 1) (opsAlphabet := opUniv n)
      (by simp only [length_fsUpdates, Nat.le_succ]) (fun o _ => mem_opUniv o)).symm
  have htsum₂ : (∑' D, μ D * f₂ D) =
      ∑ X : FSInput β L, ∑ t : Fin (β ^ L), ∑ q : Fin (β ^ L),
        P.expectedStepProbes (fsPrefix hβ hn X t) (.query (fsQueryIdx hn q)) := by
    simp_rw [f₂, Nat.cast_sum, tsum_mul_finsetSum]
    exact sum_congr rfl fun X _ => sum_congr rfl fun t _ => sum_congr rfl fun q _ => by
      simpa only [length_fsPrefix] using P.tsum_indexedSchemeLaw_stepProbes
        (Nat.add_le_add_right ((length_fsPrefix hβ hn X t).trans_le t.isLt.le) 1)
        (fun o _ => mem_opUniv o) (hfin_pref X t)
  obtain ⟨D_det, hD_mem, hD₁, hD₂⟩ :=
    Cslib.Probability.PMF.exists_mem_support_two_bounds μ f₁ f₂
      (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
      (htsum₁.trans_le htu) (htsum₂.trans_le htq)
  dsimp only [f₁, f₂] at hD₁ hD₂
  have hsum := card_fs_mul_le_sum_probes (tu := 2 * Tu) hβ hn D_det hβ32 hβ2
    (fsAnswersOn_of_mem_indexedSchemeLaw hβ hn P hP hD_mem)
    ((show _ ≤ 2 * (Fintype.card (FSInput β L) * (β ^ L * Tu)) by exact_mod_cast hD₁).trans_eq
      (by ring))
    (by simpa [show 16 * (2 * Tu) = 32 * Tu by ring] using hH)
  exact Nat.le_of_mul_le_mul_left
    (hsum.trans ((Nat.mul_le_mul_left 1024
      (show _ ≤ 2 * (Fintype.card (FSInput β L) * (β ^ L) ^ 2 * tq) by
        exact_mod_cast hD₂)).trans_eq (by ring)))
    (Nat.mul_pos Fintype.card_pos (pow_pos (pow_pos hβ L) 2))

/-- Logarithmic Las Vegas Fredman–Saks lower bound assuming pointwise chronogram correctness and
expected amortized update cost on `fsUpdates`. -/
theorem FredmanSaksInternal.log_le_of_randomized_fsUpdates {n S c w initPot tu tq : ℕ}
    (P : Randomized.Scheme (Op n) Result S w) (hS : S ≤ 2 ^ (c * w))
    (hP : ∀ {β L : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (t : Fin (β ^ L)) (X : FSInput β L)
      (q : Fin (β ^ L)),
      ∀ tr ∈ ((P.runSeq (fsFullSeq hβ hn X t q)).map Prod.fst).support,
        tr.getLast? = some ⟨.query (fsQueryIdx hn q), fsAnswer t X q⟩)
    (htu : ∀ {β L : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (X : FSInput β L),
      P.expectedSeqProbes (fsUpdates hβ hn X) ≤ ((initPot + β ^ L * tu : ℕ) : ℝ≥0∞))
    (htq : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ j b, o = .update j b) →
      ∀ i, P.expectedStepProbes ops (.query i) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq :=
  FredmanSaksInternal.log_le_of_fs_params (k := 32) (Tu := initPot + tu) hS
    fun {β L} hβ hn hβ32 hβ2 hH =>
      le_mul_expectedProbes_of_randomized hβ hn hβ32 hβ2 P (hP hβ hn)
        ((sum_le_sum fun X _ => (htu hβ hn X).trans
          (Nat.cast_le.mpr (FredmanSaksInternal.initPot_add_pow_mul_le hβ))).trans_eq
          (by rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.cast_mul]))
        ((sum_le_sum fun X _ => sum_le_sum fun t _ => sum_le_sum fun q _ =>
          htq (fsPrefix hβ hn X t) (fun _ ho => mem_fsPrefix_isUpdate hβ hn X t ho)
            (fsQueryIdx hn q)).trans_eq (by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul]
          congr 1
          ring))
        hH

/-- **Las Vegas randomized Fredman–Saks lower bound** [FredmanSaks1989] [Yao1977]:
any zero-error randomized scheme `P : Randomized.Scheme (Op n) Result S w` with
`S ≤ 2 ^ (c * w)` cells of `w` bits, expected amortized update probes
`≤ initPot + ops.length * tu` on update-only sequences, and expected query probes
`P.expectedStepProbes ops (.query i) ≤ tq` (averaged over `P.init` and all internal coins of
`ops` and `.query i`) after every update-only sequence `ops` satisfies
`Nat.log (max 32 (64 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq`. -/
theorem log_le_of_randomized {n S c w initPot tu tq : ℕ}
    (P : Randomized.Scheme (Op n) Result S w) (hP : AnswersQueriesRandomized P)
    (hS : S ≤ 2 ^ (c * w))
    (htu : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ i b, o = .update i b) →
      P.expectedSeqProbes ops ≤ ((initPot + ops.length * tu : ℕ) : ℝ≥0∞))
    (htq : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ j b, o = .update j b) →
      ∀ i, P.expectedStepProbes ops (.query i) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * (initPot + tu) * ((c + 1) * w + 1))) n ≤ 2048 * tq :=
  FredmanSaksInternal.log_le_of_randomized_fsUpdates P hS
    (fun hβ hn t X q tr htr => by
      have h := hP (fsPrefix hβ hn X t) (fsQueryIdx hn q) tr htr
      rwa [prefixParity_fsPrefix] at h)
    (fun hβ hn X => by
      simpa only [length_fsUpdates] using
        htu (fsUpdates hβ hn X) (fun _ ho => mem_fsUpdates_isUpdate hβ hn X ho))
    htq

/-- Word-sized (`S ≤ 2 ^ w`, zero initial potential) specialization of `log_le_of_randomized`,
assuming expected query probes `P.expectedStepProbes ops (.query i) ≤ tq` (averaged over `P.init`
and all internal coins) after every update-only sequence `ops`. -/
theorem log_le_of_randomized_word {n S w tu tq : ℕ}
    (P : Randomized.Scheme (Op n) Result S w) (hP : AnswersQueriesRandomized P)
    (hS : S ≤ 2 ^ w)
    (htu : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ i b, o = .update i b) →
      P.expectedSeqProbes ops ≤ ((ops.length * tu : ℕ) : ℝ≥0∞))
    (htq : ∀ ops : List (Op n), (∀ o ∈ ops, ∃ j b, o = .update j b) →
      ∀ i, P.expectedStepProbes ops (.query i) ≤ (tq : ℝ≥0∞)) :
    Nat.log (max 32 (64 * tu * (2 * w + 1))) n ≤ 2048 * tq := by
  simpa only [zero_add, one_mul] using
    log_le_of_randomized (c := 1) (initPot := 0) P hP (by simpa only [one_mul] using hS)
      (fun ops hops => by simpa only [zero_add] using htu ops hops) htq

end Cslib.DataStructure.PrefixSums.CellProbe
