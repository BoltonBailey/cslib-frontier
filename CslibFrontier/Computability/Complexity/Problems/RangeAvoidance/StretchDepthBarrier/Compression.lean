/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive-Round Range-Union Compression Barrier

Formalizes transcript consistency, finite-product live-set sampling over `BitString n → Fin D`,
and the core live-set range-union compression theorem (`exists_liveSet_rangeUnion_card_le`)
following [Korten2026Stretch].

## Main definitions

* `Cslib.Complexity.RangeAvoidance.rangeUnionOverLiveSet`: union of `H.rangeSet G` over all
  oracles `G` agreeing with `G₀` outside a live set `P`.
* `Cslib.Complexity.RangeAvoidance.stretchOverhead`, `stretchBound`: depth-overhead constant
  `s(d) = ⌈log₂(4 d + 1)⌉ + 3` and effective output-length bound
  `(m + s(d) + 1) * (N / n') ^ d`.

## Main results

* `Cslib.Complexity.RangeAvoidance.mem_rangeUnionOverLiveSet`: membership characterization of
  `rangeUnionOverLiveSet`.
* `Cslib.Complexity.RangeAvoidance.lt_of_sixteen_mul_pow_le`: strict width bound `n' < n` from
  `16 * max A n * q * 2 ^ n' ≤ 2 ^ n`.
* `Cslib.Complexity.RangeAvoidance.exists_liveSet_rangeUnion_card_le`: existence of a live set `P`
  of size `≥ T` whose range union across all completions agreeing with `G₀` outside `P` has size
  at most `2 ^ (stretchBound m d N n' - 2)`.

## References

* [O. Korten, *Tight Depth Lower Bounds for Stretch Amplification*][Korten2026Stretch]
-/

public section

namespace Cslib.Complexity.RangeAvoidance

open Cslib Finset

@[instance_reducible]
private def fintypeRoundTranscript (m q N : ℕ) :
    ∀ r : ℕ, Fintype (RoundTranscript m q N r)
  | 0 => inferInstanceAs (Fintype (BitString m))
  | r + 1 =>
    let _ : Fintype (RoundTranscript m q N r) := fintypeRoundTranscript m q N r
    inferInstanceAs (Fintype (RoundTranscript m q N r × AnswerBatch q N))

private instance instFintypeRoundTranscript (m q N r : ℕ) :
    Fintype (RoundTranscript m q N r) :=
  fintypeRoundTranscript m q N r

namespace StretchOracleCircuit

variable {n N m M d q : ℕ}

/-- Set of all oracle inputs queried during rounds `0, ..., r - 1` along transcript `σ`. -/
private def prevQueries (H : StretchOracleCircuit n N m M d q) :
    ∀ (r : ℕ), r ≤ d → RoundTranscript m q N r → Finset (BitString n)
  | 0, _, _ => ∅
  | r + 1, hr, (σ, _) =>
    H.prevQueries r (Nat.le_of_succ_le hr) σ ∪ Finset.univ.image (H.roundQueries ⟨r, hr⟩ σ)

/-- Set of fresh oracle inputs queried in round `r` along transcript `σ` that were not queried
in any earlier round `< r`. -/
private def freshQueries (H : StretchOracleCircuit n N m M d q) (r : Fin d)
    (σ : RoundTranscript m q N r.val) : Finset (BitString n) :=
  Finset.univ.image (H.roundQueries r σ) \ H.prevQueries r.val (Nat.le_of_lt r.isLt) σ

/-- Two oracles agreeing on all queries in `prevQueries r (H.trace G x r hr)` produce identical
round-`r` transcripts. -/
private theorem trace_eq_of_agrees_on_prevQueries (H : StretchOracleCircuit n N m M d q)
    {G₁ G₂ : OracleFn n N} {x : BitString m} :
    ∀ (r : ℕ) (hr : r ≤ d),
      (∀ u ∈ H.prevQueries r hr (H.trace G₁ x r hr), G₁ u = G₂ u) →
      H.trace G₁ x r hr = H.trace G₂ x r hr
  | 0, _, _ => rfl
  | r + 1, hr, hag => by
    have ih := H.trace_eq_of_agrees_on_prevQueries r (Nat.le_of_succ_le hr) fun u hu =>
      hag u (mem_union_left _ hu)
    simp only [trace, ih]
    exact Prod.ext rfl (funext fun j =>
      ih ▸ hag _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))

/-- Two oracles producing the same round-`r` transcript must agree on every input in
`prevQueries r σ`. -/
private theorem agrees_on_prevQueries_of_trace_eq (H : StretchOracleCircuit n N m M d q)
    {G₁ G₂ : OracleFn n N} {x : BitString m} :
    ∀ (r : ℕ) (hr : r ≤ d),
      H.trace G₁ x r hr = H.trace G₂ x r hr →
      ∀ u ∈ H.prevQueries r hr (H.trace G₁ x r hr), G₁ u = G₂ u
  | 0, _, _, _, hu => absurd hu (notMem_empty _)
  | r + 1, hr, heq, u, hu => by
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
    rcases mem_union.mp hu with hu | hu
    · exact H.agrees_on_prevQueries_of_trace_eq r (Nat.le_of_succ_le hr) hfst u hu
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hu
      simpa only [hfst] using congrFun hsnd j

end StretchOracleCircuit

/-! ### Live-Set Agreements, Consistent & Truncated Transcripts -/

/-- The union of `H.rangeSet G` over all oracles `G` agreeing with `G₀` outside the live set `P`. -/
noncomputable def rangeUnionOverLiveSet {n N m M d q : ℕ} (H : StretchOracleCircuit n N m M d q)
    (G₀ : OracleFn n N) (P : Finset (BitString n)) : Finset (BitString M) :=
  letI := Classical.decPred fun y : BitString M =>
    ∃ G : OracleFn n N, AgreesOutside P G₀ G ∧ y ∈ H.rangeSet G
  Finset.univ.filter fun y : BitString M =>
    ∃ G : OracleFn n N, AgreesOutside P G₀ G ∧ y ∈ H.rangeSet G

/-- Membership characterization of `rangeUnionOverLiveSet`. -/
theorem mem_rangeUnionOverLiveSet {n N m M d q : ℕ} {H : StretchOracleCircuit n N m M d q}
    {G₀ : OracleFn n N} {P : Finset (BitString n)} {y : BitString M} :
    y ∈ rangeUnionOverLiveSet H G₀ P ↔
      ∃ G : OracleFn n N, AgreesOutside P G₀ G ∧ y ∈ H.rangeSet G := by
  simp [rangeUnionOverLiveSet]

/-- A round-`r` transcript `σ` is consistent with base oracle `G₀` and live set `P` if some oracle
`G` agreeing with `G₀` outside `P` realizes `σ` on `seedOfTranscript σ`. -/
private def ConsistentTranscript {n N m M d q : ℕ} (H : StretchOracleCircuit n N m M d q)
    (G₀ : OracleFn n N) (P : Finset (BitString n)) (r : ℕ) (hr : r ≤ d)
    (σ : RoundTranscript m q N r) : Prop :=
  ∃ G : OracleFn n N, AgreesOutside P G₀ G ∧ H.trace G (seedOfTranscript σ) r hr = σ

/-- Locality of `ConsistentTranscript`: consistency of `σ` depends only on
`P ∩ H.prevQueries r hr σ`. -/
private theorem consistentTranscript_iff_of_inter_eq {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    {P₁ P₂ : Finset (BitString n)} {r : ℕ} {hr : r ≤ d} {σ : RoundTranscript m q N r}
    (hinter : P₁ ∩ H.prevQueries r hr σ = P₂ ∩ H.prevQueries r hr σ) :
    ConsistentTranscript H G₀ P₁ r hr σ ↔ ConsistentTranscript H G₀ P₂ r hr σ := by
  suffices ∀ {Q₁ Q₂ : Finset (BitString n)},
      Q₁ ∩ H.prevQueries r hr σ = Q₂ ∩ H.prevQueries r hr σ →
      ConsistentTranscript H G₀ Q₁ r hr σ → ConsistentTranscript H G₀ Q₂ r hr σ from
    ⟨this hinter, this hinter.symm⟩
  rintro Q₁ Q₂ hQ ⟨G, hGout, hGtr⟩
  classical
  refine ⟨fun u => if u ∈ H.prevQueries r hr σ then G u else G₀ u, fun u huQ₂ => ?_, ?_⟩
  · dsimp only
    split_ifs with huQ
    · exact hGout u fun h => huQ₂ (mem_inter.mp (hQ ▸ mem_inter.mpr ⟨h, huQ⟩)).1
    · rfl
  · rw [← H.trace_eq_of_agrees_on_prevQueries (G₁ := G) r hr fun u hu => by simp [hGtr ▸ hu], hGtr]

/-- Branching bound: a fixed consistent round-`r` transcript `σ` extends to at most
`2 ^ ((H.freshQueries r σ ∩ P).card * N)` consistent round-`(r + 1)` transcripts `(σ, a)`. -/
private theorem card_consistentExtensions_le {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (P : Finset (BitString n))
    (r : ℕ) (hr : r + 1 ≤ d) (σ : RoundTranscript m q N r)
    (hσ : ConsistentTranscript H G₀ P r (Nat.le_of_succ_le hr) σ) :
    letI := Classical.decPred fun a : AnswerBatch q N =>
      ConsistentTranscript H G₀ P (r + 1) hr (σ, a)
    (Finset.univ.filter fun a : AnswerBatch q N =>
        ConsistentTranscript H G₀ P (r + 1) hr (σ, a)).card ≤
      2 ^ ((H.freshQueries ⟨r, hr⟩ σ ∩ P).card * N) := by
  classical
  obtain ⟨G₁, -, hG₁⟩ := hσ
  set F : Finset (BitString n) := H.freshQueries ⟨r, hr⟩ σ ∩ P
  let lift (f : F → BitString N) : AnswerBatch q N := fun j =>
    let u := H.roundQueries ⟨r, hr⟩ σ j
    if hu : u ∈ F then f ⟨u, hu⟩
    else if u ∈ H.prevQueries r (Nat.le_of_succ_le hr) σ then G₁ u else G₀ u
  have hsub : (Finset.univ.filter fun a => ConsistentTranscript H G₀ P (r + 1) hr (σ, a)) ⊆
      Finset.univ.image lift := by
    intro a ha
    obtain ⟨G, hGout, hGtr⟩ := (mem_filter.mp ha).2
    refine mem_image.mpr ⟨fun u => G u.val, mem_univ _, funext fun j => ?_⟩
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hGtr
    simp only [seedOfTranscript] at hfst hsnd
    have hj : G (H.roundQueries ⟨r, hr⟩ σ j) = a j := by
      simpa only [hfst] using congrFun hsnd j
    rw [← hj]
    dsimp only [lift]
    split_ifs with huF huprev
    · rfl
    · exact H.agrees_on_prevQueries_of_trace_eq r (Nat.le_of_succ_le hr)
        (hG₁.trans hfst.symm) _ (hG₁.symm ▸ huprev)
    · exact (hGout _ fun huP => huF (mem_inter.mpr ⟨mem_sdiff.mpr
        ⟨mem_image_of_mem _ (mem_univ j), huprev⟩, huP⟩)).symm
  calc _ ≤ (Finset.univ.image lift).card := card_le_card hsub
    _ ≤ (Finset.univ : Finset (F → BitString N)).card := card_image_le
    _ = 2 ^ (F.card * N) := by simp [BitString, ← pow_mul, Nat.mul_comm]

/-- Truncated consistency: a transcript is consistent with `(G₀, P)` and hits at most `thresh i`
fresh live inputs in every round `i < r`. -/
private def TruncConsistent {n N m M d q : ℕ} (H : StretchOracleCircuit n N m M d q)
    (G₀ : OracleFn n N) (P : Finset (BitString n)) (thresh : Fin d → ℕ) :
    ∀ (r : ℕ), r ≤ d → RoundTranscript m q N r → Prop
  | 0, _, _ => True
  | r + 1, hr, (σ, a) =>
    TruncConsistent H G₀ P thresh r (Nat.le_of_succ_le hr) σ ∧
      ConsistentTranscript H G₀ P (r + 1) hr (σ, a) ∧
      (H.freshQueries ⟨r, hr⟩ σ ∩ P).card ≤ thresh ⟨r, hr⟩

/-- Locality of `TruncConsistent`: it depends only on `P ∩ H.prevQueries r hr σ`. -/
private theorem truncConsistent_iff_of_inter_eq {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (thresh : Fin d → ℕ)
    {P₁ P₂ : Finset (BitString n)} :
    ∀ (r : ℕ) (hr : r ≤ d) (σ : RoundTranscript m q N r),
      P₁ ∩ H.prevQueries r hr σ = P₂ ∩ H.prevQueries r hr σ →
      (TruncConsistent H G₀ P₁ thresh r hr σ ↔ TruncConsistent H G₀ P₂ thresh r hr σ)
  | 0, _, _, _ => Iff.rfl
  | r + 1, hr, (σ, a), hinter => by
    have hsub {S} (hS : S ⊆ H.prevQueries (r + 1) hr (σ, a)) : P₁ ∩ S = P₂ ∩ S := by
      rw [← inter_eq_right.mpr hS, ← inter_assoc, hinter, inter_assoc]
    have hfresh : H.freshQueries ⟨r, hr⟩ σ ∩ P₁ = H.freshQueries ⟨r, hr⟩ σ ∩ P₂ := by
      rw [inter_comm, inter_comm _ P₂]
      exact hsub (sdiff_subset.trans subset_union_right)
    simp only [TruncConsistent,
      truncConsistent_iff_of_inter_eq H G₀ thresh r (Nat.le_of_succ_le hr) σ
        (hsub subset_union_left),
      consistentTranscript_iff_of_inter_eq H G₀ hinter, hfresh]

/-- Every truncated-consistent transcript is consistent. -/
private theorem truncConsistent_imp_consistent {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (P : Finset (BitString n))
    (thresh : Fin d → ℕ) :
    ∀ (r : ℕ) (hr : r ≤ d) (σ : RoundTranscript m q N r),
      TruncConsistent H G₀ P thresh r hr σ → ConsistentTranscript H G₀ P r hr σ
  | 0, _, _, _ => ⟨G₀, fun _ _ => rfl, rfl⟩
  | _ + 1, _, (_, _), h => h.2.1

/-- If no truncated-consistent transcript ever overflows its round threshold, then every consistent
transcript is truncated-consistent. -/
private theorem consistent_imp_truncConsistent_of_no_overflow {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (P : Finset (BitString n))
    (thresh : Fin d → ℕ)
    (hno : ∀ (r : Fin d) (σ : RoundTranscript m q N r.val),
      TruncConsistent H G₀ P thresh r.val (Nat.le_of_lt r.isLt) σ →
      (H.freshQueries r σ ∩ P).card ≤ thresh r) :
    ∀ (r : ℕ) (hr : r ≤ d) (σ : RoundTranscript m q N r),
      ConsistentTranscript H G₀ P r hr σ → TruncConsistent H G₀ P thresh r hr σ
  | 0, _, _, _ => trivial
  | r + 1, hr, (σ, _), hcon =>
    have ⟨G, hGout, hGtr⟩ := hcon
    have hσ := consistent_imp_truncConsistent_of_no_overflow H G₀ P thresh hno r
      (Nat.le_of_succ_le hr) σ ⟨G, hGout, congrArg Prod.fst hGtr⟩
    ⟨hσ, hcon, hno ⟨r, hr⟩ σ hσ⟩

/-- Canonical finset of round-`r` truncated-consistent transcripts for `(G₀, P, thresh)`. -/
private noncomputable def truncSet {n N m M d q : ℕ} (H : StretchOracleCircuit n N m M d q)
    (G₀ : OracleFn n N) (P : Finset (BitString n)) (thresh : Fin d → ℕ)
    (r : ℕ) (hr : r ≤ d) : Finset (RoundTranscript m q N r) :=
  letI := Classical.decPred (TruncConsistent H G₀ P thresh r hr)
  Finset.univ.filter (TruncConsistent H G₀ P thresh r hr)

private theorem mem_truncSet {n N m M d q : ℕ} {H : StretchOracleCircuit n N m M d q}
    {G₀ : OracleFn n N} {P : Finset (BitString n)} {thresh : Fin d → ℕ}
    {r : ℕ} {hr : r ≤ d} {σ : RoundTranscript m q N r} :
    σ ∈ truncSet H G₀ P thresh r hr ↔ TruncConsistent H G₀ P thresh r hr σ := by
  simp [truncSet]

/-- Under no-overflow, `rangeUnionOverLiveSet H G₀ P` is covered by the image of `truncSet` at
round `d` under `H.finalOutput`. -/
private theorem card_rangeUnionOverLiveSet_le_truncSet {n N m M d q : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N) (P : Finset (BitString n))
    (thresh : Fin d → ℕ)
    (hno : ∀ (r : Fin d) (σ : RoundTranscript m q N r.val),
      TruncConsistent H G₀ P thresh r.val (Nat.le_of_lt r.isLt) σ →
      (H.freshQueries r σ ∩ P).card ≤ thresh r) :
    (rangeUnionOverLiveSet H G₀ P).card ≤ (truncSet H G₀ P thresh d le_rfl).card := by
  classical
  refine (card_le_card (t := (truncSet H G₀ P thresh d le_rfl).image H.finalOutput)
    fun y hy => ?_).trans card_image_le
  obtain ⟨G, hGout, hyG⟩ := mem_rangeUnionOverLiveSet.mp hy
  obtain ⟨x, -, rfl⟩ := mem_image.mp hyG
  exact mem_image.mpr ⟨H.trace G x d le_rfl, mem_truncSet.mpr <|
    consistent_imp_truncConsistent_of_no_overflow H G₀ P thresh hno d le_rfl _
      ⟨G, hGout, by rw [H.seedOfTranscript_trace]⟩, rfl⟩

/-! ### Exact Finite-Product Sampling Over `BitString n → Fin D` -/

section ProductSampling

/-- The sample space `BitString n → Fin D` defining independent `1 / D` live sets. -/
private abbrev SampleSpace (n D : ℕ) : Type :=
  BitString n → Fin D

/-- The live set `P(ω) = {u | ω u = 0}` induced by a sample `ω : BitString n → Fin D`. -/
private def liveSet {n D : ℕ} [NeZero D] (ω : SampleSpace n D) : Finset (BitString n) :=
  Finset.univ.filter fun u => ω u = 0

/-- Exact independence counting lemma: if `Φ` depends only on `A` and `S` is disjoint from `A`,
then requiring `S ⊆ liveSet ω` divides the number of satisfying samples by exactly `D ^ S.card`. -/
private theorem card_filter_subset_liveSet_mul {n D : ℕ} [NeZero D]
    (A S : Finset (BitString n)) (hdisj : Disjoint A S)
    (Φ : SampleSpace n D → Prop) [DecidablePred Φ]
    (hΦ : ∀ ω₁ ω₂ : SampleSpace n D, (∀ u ∈ A, ω₁ u = ω₂ u) → (Φ ω₁ ↔ Φ ω₂)) :
    (Finset.univ.filter fun ω : SampleSpace n D => Φ ω ∧ S ⊆ liveSet ω).card * D ^ S.card =
      (Finset.univ.filter Φ).card := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun u : BitString n => u ∈ S) (fun _ => Fin D)
  let Ψ (q : {u // u ∉ S} → Fin D) := Φ (e.symm (0, q))
  have hΦ_eq (p) : Φ (e.symm p) ↔ Ψ p.2 :=
    hΦ _ _ fun u hu => by
      have huS : u ∉ S := Finset.disjoint_left.mp hdisj hu
      simp [e, huS]
  have hsub (p) : S ⊆ liveSet (e.symm p) ↔ p.1 = 0 := by
    simp only [liveSet, subset_iff, mem_filter, mem_univ, true_and, funext_iff, Pi.zero_apply, e,
      Equiv.piEquivPiSubtypeProd_symm_apply]
    exact ⟨fun h a => by simpa [a.property] using h a.property,
      fun h x hx => by simp [hx, h ⟨x, hx⟩]⟩
  have h1 : (Finset.univ.filter Φ).card = D ^ S.card * (Finset.univ.filter Ψ).card := by
    rw [card_filter, Fintype.sum_equiv e _ (fun p => if Ψ p.2 then 1 else 0)
      (fun ω => by simp [← hΦ_eq (e ω)]), Fintype.sum_prod_type]
    simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      smul_eq_mul, ← card_filter]
  have h2 : (Finset.univ.filter fun ω => Φ ω ∧ S ⊆ liveSet ω).card =
      (Finset.univ.filter Ψ).card := by
    rw [card_filter, Fintype.sum_equiv e _
      (fun p => if p.1 = 0 then (if Ψ p.2 then 1 else 0) else 0)
      (fun ω => by by_cases h : S ⊆ liveSet ω <;> simp [← hΦ_eq (e ω), ← hsub (e ω), h]),
      Fintype.sum_prod_type_right, card_filter]
    simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  rw [h1, h2, Nat.mul_comm]

/-- Tail bound for disjoint fresh queries: requiring at least `k` elements of `F₀` (disjoint from
`A`) to lie in `liveSet ω` reduces the count by at least `D ^ k / F₀.card ^ k`. -/
private theorem card_filter_inter_liveSet_ge_mul_le {n D : ℕ} [NeZero D]
    (A F₀ : Finset (BitString n)) (hdisj : Disjoint A F₀) (k : ℕ)
    (Φ : SampleSpace n D → Prop) [DecidablePred Φ]
    (hΦ : ∀ ω₁ ω₂ : SampleSpace n D, (∀ u ∈ A, ω₁ u = ω₂ u) → (Φ ω₁ ↔ Φ ω₂)) :
    (Finset.univ.filter fun ω : SampleSpace n D =>
        Φ ω ∧ k ≤ (F₀ ∩ liveSet ω).card).card * D ^ k ≤
      F₀.card ^ k * (Finset.univ.filter Φ).card := by
  classical
  have hsub : (Finset.univ.filter fun ω : SampleSpace n D =>
        Φ ω ∧ k ≤ (F₀ ∩ liveSet ω).card) ⊆
      (F₀.powersetCard k).biUnion fun S =>
        Finset.univ.filter fun ω : SampleSpace n D => Φ ω ∧ S ⊆ liveSet ω := by
    intro ω hω
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (mem_filter.mp hω).2.2
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨hSsub.trans inter_subset_left, hScard⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.1, hSsub.trans inter_subset_right⟩⟩
  calc _ ≤ (∑ S ∈ F₀.powersetCard k,
          (Finset.univ.filter fun ω : SampleSpace n D => Φ ω ∧ S ⊆ liveSet ω).card) * D ^ k :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ S ∈ F₀.powersetCard k, (Finset.univ.filter Φ).card := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S hS => ?_
        obtain ⟨hSF, hSk⟩ := mem_powersetCard.mp hS
        exact hSk ▸ card_filter_subset_liveSet_mul A S (Disjoint.mono_right hSF hdisj) Φ hΦ
    _ ≤ F₀.card ^ k * (Finset.univ.filter Φ).card := by
        simpa only [Finset.sum_const, card_powersetCard, smul_eq_mul] using
          Nat.mul_le_mul_right _ (Nat.choose_le_pow F₀.card k)

/-- Chebyshev lower bound on `|liveSet ω|`: when `16 * T * D ≤ 2 ^ n` and `1 ≤ T`, at most
`1 / 4` of samples `ω : SampleSpace n D` satisfy `|liveSet ω| < T`. -/
private theorem card_filter_liveSet_lt_le {n D T : ℕ} [NeZero D]
    (hT : 1 ≤ T) (hDT : 16 * T * D ≤ 2 ^ n) :
    ((Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T).card : ℝ) ≤
      (Fintype.card (SampleSpace n D) : ℝ) / 4 := by
  classical
  set Ω := (Fintype.card (SampleSpace n D) : ℝ)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hDT' : 16 * (T : ℝ) * (D : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hDT
  have hsub (S : Finset (BitString n)) :
      ((Finset.univ.filter fun ω : SampleSpace n D => S ⊆ liveSet ω).card : ℝ) *
        (D : ℝ) ^ S.card = Ω := by
    have h := card_filter_subset_liveSet_mul (D := D) ∅ S (Finset.disjoint_empty_left _)
      (fun _ => True) (fun _ _ _ => Iff.rfl)
    simpa only [Nat.cast_mul, Nat.cast_pow, true_and, filter_true, card_univ] using
      congrArg (Nat.cast (R := ℝ)) h
  let ind (u : BitString n) (ω : SampleSpace n D) : ℝ := if ω u = 0 then (D : ℝ) else 0
  let Y (u : BitString n) (ω : SampleSpace n D) : ℝ := ind u ω - 1
  have hY1 (u : BitString n) : ∑ ω : SampleSpace n D, ind u ω = Ω := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simpa [liveSet] using hsub {u}
  have hcov (u v : BitString n) :
      ∑ ω : SampleSpace n D, Y u ω * Y v ω = if u = v then ((D : ℝ) - 1) * Ω else 0 := by
    have h2 : ∑ ω : SampleSpace n D, ind u ω * ind v ω = if u = v then (D : ℝ) * Ω else Ω := by
      have hmul (ω : SampleSpace n D) : ind u ω * ind v ω =
          if ({u, v} : Finset (BitString n)) ⊆ liveSet ω then (D : ℝ) ^ 2 else 0 := by
        simp only [ind, liveSet, insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ,
          true_and]
        split_ifs <;> simp_all [sq]
      simp_rw [hmul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h := hsub {u, v}
      split_ifs with huv
      · subst huv
        simp only [pair_eq_singleton, card_singleton, pow_one] at h ⊢
        nlinarith
      · simpa only [card_pair huv] using h
    simp only [Y, sub_mul, mul_sub, one_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
      card_univ, nsmul_eq_mul, h2, hY1, Ω]
    split_ifs <;> ring
  have hsumY (ω : SampleSpace n D) :
      ∑ u : BitString n, Y u ω = (D : ℝ) * (liveSet ω).card - 2 ^ n := by
    simp only [Y, ind, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, card_univ,
      nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, liveSet, mul_comm (D : ℝ)]
  have hvar : ∑ ω : SampleSpace n D, ((D : ℝ) * (liveSet ω).card - 2 ^ n) ^ 2 =
      (2 ^ n : ℝ) * ((D : ℝ) - 1) * Ω := by
    simp_rw [← hsumY, sq, Finset.sum_mul_sum]
    rw [show (∑ ω : SampleSpace n D, ∑ u : BitString n, ∑ v : BitString n, Y u ω * Y v ω) =
        ∑ u : BitString n, ∑ v : BitString n, ∑ ω : SampleSpace n D, Y u ω * Y v ω by sum_ring]
    simp only [hcov, Finset.sum_ite_eq, mem_univ, ↓reduceIte, Finset.sum_const, card_univ,
      nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc]
  have hmarkov : ((Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T).card : ℝ) *
      ((2 ^ n : ℝ) / 2) ^ 2 ≤ ∑ ω : SampleSpace n D, ((D : ℝ) * (liveSet ω).card - 2 ^ n) ^ 2 :=
    Finset.card_filter_mul_le_sum Finset.univ _ _ (fun _ _ => sq_nonneg _) fun ω _ hω => by
      have hlt : ((liveSet ω).card : ℝ) < T := by exact_mod_cast hω
      have hle : (D : ℝ) * (liveSet ω).card ≤ (2 ^ n : ℝ) / 2 := by
        nlinarith [mul_lt_mul_of_pos_right hlt hDpos, Nat.cast_nonneg (α := ℝ) (liveSet ω).card]
      nlinarith [mul_nonneg hDpos.le (Nat.cast_nonneg (α := ℝ) (liveSet ω).card)]
  have hΩpos : 0 < Ω := Nat.cast_pos.mpr Fintype.card_pos
  have h16D : 16 * (D : ℝ) ≤ (2 ^ n : ℝ) := by nlinarith
  nlinarith [hmarkov.trans_eq hvar,
    Nat.cast_nonneg (α := ℝ)
      (Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T).card,
    show 4 * ((2 ^ n : ℝ) * (D : ℝ)) ≤ ((2 ^ n : ℝ) / 2) ^ 2 by nlinarith]

/-- Bernoulli geometric-series ratio bound: when `2 * n' + 1 ≤ 2 ^ (N - n')` and `1 ≤ n' < N`,
we have `r / (r - 1) ≤ 2 ^ ((N : ℝ) / n' - 1)` for `r = 2 ^ (N - n')`. -/
private theorem geo_ratio_le_two_rpow {n' N : ℕ} (hn' : 1 ≤ n') (hN : n' < N)
    (hgap : 2 * n' + 1 ≤ 2 ^ (N - n')) :
    let r : ℝ := (2 : ℝ) ^ (N - n')
    r / (r - 1) ≤ (2 : ℝ) ^ ((N : ℝ) / (n' : ℝ) - 1) := by
  intro r
  have hr_ge : 2 * (n' : ℝ) + 1 ≤ r := by
    dsimp only [r]
    exact_mod_cast hgap
  have hn'1 : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
  have hr_pos : 0 < r := by positivity
  have hbern : (1 : ℝ) / 2 ≤ ((r - 1) / r) ^ n' := by
    have h0 := one_add_mul_le_pow (a := -(1 / r))
      (by linarith [(div_le_one hr_pos).mpr (by linarith : (1 : ℝ) ≤ r)]) n'
    rw [show (1 : ℝ) + -(1 / r) = (r - 1) / r by
      field_simp [hr_pos.ne']
      ring] at h0
    have h2 : (n' : ℝ) / r ≤ 1 / 2 := (div_le_div_iff₀ hr_pos (by norm_num)).mpr (by linarith)
    linarith [show (n' : ℝ) * -(1 / r) = -((n' : ℝ) / r) by ring]
  have hpow : (r / (r - 1)) ^ n' ≤ r := by
    rw [div_pow] at hbern ⊢
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (pow_pos hr_pos n')] at hbern
    exact ((div_le_iff₀ (pow_pos (by linarith : 0 < r - 1) n')).mpr (by linarith)).trans
      (by linarith : (2 : ℝ) ≤ r)
  refine le_of_pow_le_pow_left₀ (by omega : n' ≠ 0) (by positivity) (hpow.trans_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show ((N : ℝ) / (n' : ℝ) - 1) * (n' : ℝ) = ((N - n' : ℕ) : ℝ) by
      rw [Nat.cast_sub hN.le]
      field_simp [show (n' : ℝ) ≠ 0 by linarith],
    Real.rpow_natCast]

open scoped Classical in
/-- Per-transcript fresh-hit tail bound over `SampleSpace n D`. -/
private theorem card_filter_truncConsistent_fresh_ge_le {n N m M d q D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (thresh : Fin d → ℕ) (r : Fin d) (σ : RoundTranscript m q N r.val) (k : ℕ) :
    ((Finset.univ.filter fun ω : SampleSpace n D =>
        TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
        k ≤ (H.freshQueries r σ ∩ liveSet ω).card).card : ℝ) ≤
      ((Finset.univ.filter fun ω : SampleSpace n D =>
        TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ).card : ℝ) *
        ((q : ℝ) / (D : ℝ)) ^ k := by
  classical
  have hnat := card_filter_inter_liveSet_ge_mul_le (D := D)
    (H.prevQueries r.val (Nat.le_of_lt r.isLt) σ) (H.freshQueries r σ) disjoint_sdiff k
    (fun ω => TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ)
    fun ω₁ ω₂ hne => truncConsistent_iff_of_inter_eq H G₀ thresh _ _ σ <| by
      ext u
      simp only [mem_inter, liveSet, mem_filter, mem_univ, true_and]
      exact and_congr_left fun hu => by rw [hne u hu]
  have hfq : (H.freshQueries r σ).card ≤ q :=
    (card_le_card sdiff_subset).trans (card_image_le.trans (by simp))
  have hcast : ((Finset.univ.filter fun ω : SampleSpace n D =>
        TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
        k ≤ (H.freshQueries r σ ∩ liveSet ω).card).card : ℝ) * (D : ℝ) ^ k ≤
      ((Finset.univ.filter fun ω : SampleSpace n D =>
        TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ).card : ℝ) *
        (q : ℝ) ^ k := by
    rw [mul_comm _ ((q : ℝ) ^ k)]
    exact_mod_cast hnat.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfq k))
  rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos D)) k)]
  exact hcast

open scoped Classical in
/-- Double-counting swap between transcripts `σ` and live-set samples `ω`. -/
private theorem sum_card_truncConsistent_eq_sum_card_truncSet {n N m M d q D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (thresh : Fin d → ℕ) (r : ℕ) (hr : r ≤ d) :
    (∑ σ : RoundTranscript m q N r,
      ((Finset.univ.filter fun ω : SampleSpace n D =>
        TruncConsistent H G₀ (liveSet ω) thresh r hr σ).card : ℝ)) =
      ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh r hr).card : ℕ) : ℝ) := by
  classical
  norm_cast
  simp only [truncSet, card_filter]
  exact Finset.sum_comm

/-- One-step truncated transcript count expectation bound over `SampleSpace n D`. -/
private theorem sum_truncSet_succ_le {n N m M d q D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (thresh : Fin d → ℕ) (r : ℕ) (hr : r + 1 ≤ d) :
    ((∑ ω : SampleSpace n D, (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card : ℕ) : ℝ) ≤
      ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr)).card : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1), (((q : ℝ) * (2 : ℝ) ^ N) / (D : ℝ)) ^ k := by
  classical
  have hnat : (∑ ω : SampleSpace n D, (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card) ≤
      ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
        (Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
          k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card * 2 ^ (k * N) := by
    refine (Finset.sum_le_sum
        (g := fun ω => ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
          if TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
              k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card
          then 2 ^ (k * N) else 0)
        fun ω _ => ?_).trans_eq
      (by sum_ring [Finset.card_filter, ite_mul, one_mul, zero_mul])
    rw [truncSet, Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [← Finset.card_filter]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hσ : TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
        (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card ≤ thresh ⟨r, hr⟩
    · refine ((card_le_card fun a ha =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.2.1⟩).trans
        (card_consistentExtensions_le H G₀ (liveSet ω) r hr σ
          (truncConsistent_imp_consistent _ _ _ _ _ _ _ hσ.1))).trans ?_
      simpa only [hσ.1, le_rfl, and_self, ↓reduceIte] using Finset.single_le_sum
        (f := fun k => if TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
            k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card then 2 ^ (k * N) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hσ.2))
    · rw [Finset.filter_eq_empty_iff.mpr fun a _ ⟨h1, _, h3⟩ => hσ ⟨h1, h3⟩, card_empty]
      exact Nat.zero_le _
  calc ((∑ ω : SampleSpace n D, (truncSet H G₀ (liveSet ω) thresh (r + 1) hr).card : ℕ) : ℝ)
      ≤ ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
          ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ ∧
            k ≤ (H.freshQueries ⟨r, hr⟩ σ ∩ liveSet ω).card).card : ℝ) * ((2 : ℝ) ^ N) ^ k := by
        simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Nat.mul_comm _ N, pow_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
    _ ≤ ∑ σ : RoundTranscript m q N r, ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1),
          ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r (Nat.le_of_succ_le hr) σ).card : ℝ) *
            (((q : ℝ) * (2 : ℝ) ^ N) / (D : ℝ)) ^ k :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun k _ => by
          have := mul_le_mul_of_nonneg_right
            (card_filter_truncConsistent_fresh_ge_le (D := D) H G₀ thresh ⟨r, hr⟩ σ k)
            (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N) ^ k)
          refine this.trans_eq ?_
          rw [div_pow, div_pow, mul_pow]
          ring
    _ = _ := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [sum_card_truncConsistent_eq_sum_card_truncSet]

/-- Canonical finset of samples `ω` overflowing at round `r`. -/
private noncomputable def overflowSet {n N m M d q D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (thresh : Fin d → ℕ) (r : Fin d) : Finset (SampleSpace n D) :=
  letI := Classical.decPred fun ω : SampleSpace n D =>
    ∃ σ : RoundTranscript m q N r.val,
      TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
      thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card
  Finset.univ.filter fun ω : SampleSpace n D =>
    ∃ σ : RoundTranscript m q N r.val,
      TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
      thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card

private theorem mem_overflowSet {n N m M d q D : ℕ} [NeZero D]
    {H : StretchOracleCircuit n N m M d q} {G₀ : OracleFn n N}
    {thresh : Fin d → ℕ} {r : Fin d} {ω : SampleSpace n D} :
    ω ∈ overflowSet (D := D) H G₀ thresh r ↔
      ∃ σ : RoundTranscript m q N r.val,
        TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
        thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card := by
  simp [overflowSet]

/-- Overflow count bound at round `r`: the number of samples `ω` admitting a truncated-consistent
round-`r` transcript with `≥ thresh r + 1` fresh live queries is bounded by
`(q / D) ^ (thresh r + 1)` times the total count of truncated-consistent round-`r` transcripts. -/
private theorem card_overflowSet_le {n N m M d q D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (thresh : Fin d → ℕ) (r : Fin d) :
    ((overflowSet (D := D) H G₀ thresh r).card : ℝ) ≤
      ((∑ ω : SampleSpace n D,
        (truncSet H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt)).card : ℕ) : ℝ) *
        ((q : ℝ) / (D : ℝ)) ^ (thresh r + 1) := by
  classical
  have h1 : (overflowSet (D := D) H G₀ thresh r).card ≤
      ∑ σ : RoundTranscript m q N r.val,
        (Finset.univ.filter fun ω : SampleSpace n D =>
          TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ ∧
          thresh r + 1 ≤ (H.freshQueries r σ ∩ liveSet ω).card).card :=
    (card_le_card fun ω hω => by
      obtain ⟨σ, h1, h2⟩ := mem_overflowSet.mp hω
      exact mem_biUnion.mpr ⟨σ, mem_univ _, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩).trans
      card_biUnion_le
  calc ((overflowSet (D := D) H G₀ thresh r).card : ℝ)
      ≤ ∑ σ : RoundTranscript m q N r.val,
          ((Finset.univ.filter fun ω : SampleSpace n D =>
            TruncConsistent H G₀ (liveSet ω) thresh r.val (Nat.le_of_lt r.isLt) σ).card : ℝ) *
            ((q : ℝ) / (D : ℝ)) ^ (thresh r + 1) :=
        (by exact_mod_cast h1 : _ ≤ ∑ σ, _).trans
          (Finset.sum_le_sum fun σ _ =>
            card_filter_truncConsistent_fresh_ge_le (D := D) H G₀ thresh r σ (thresh r + 1))
    _ = _ := by rw [← Finset.sum_mul, sum_card_truncConsistent_eq_sum_card_truncSet]

end ProductSampling

/-! ### Core Live-Set Range-Union Compression Theorem -/

/-- Additive depth-overhead constant `s(d) = ⌈log₂(4 d + 1)⌉ + 3` used in the live-set compression
bound. -/
@[expose] def stretchOverhead (d : ℕ) : ℕ :=
  Nat.clog 2 (4 * d + 1) + 3

/-- The effective upper bound `(m + stretchOverhead d + 1) * (N / n') ^ d` on the output length `M`
of a `d`-round stretch amplifier with effective input width `n'`. -/
@[expose] noncomputable def stretchBound (m d N n' : ℕ) : ℝ :=
  ((m + stretchOverhead d + 1 : ℕ) : ℝ) * ((N : ℝ) / (n' : ℝ)) ^ d

/-- Strict width bound `n' < n` from the live-set sampling inequality
`16 * max A n * q * 2 ^ n' ≤ 2 ^ n`. -/
theorem lt_of_sixteen_mul_pow_le {n n' q A : ℕ} (hq : 1 ≤ q) (hA : 1 ≤ A)
    (hD_le : 16 * max A n * q * 2 ^ n' ≤ 2 ^ n) : n' < n := by
  by_contra hge
  have hpow : 2 ^ n ≤ 2 ^ n' := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
  have hmul : 16 * 2 ^ n' ≤ 16 * max A n * q * 2 ^ n' :=
    Nat.mul_le_mul_right _ (by nlinarith [le_max_left A n])
  linarith [Nat.two_pow_pos n']

/-- Inductive expectation bound on truncated transcript counts across all rounds `r ≤ d`: for
`B k = (m + s + 1) * (N / n') ^ k - (s + 1)` and `thresh k = ⌊(B k + s) / n'⌋₊`, the total
truncated transcript count over `SampleSpace n D` (`D = q * 2 ^ n'`) is at most
`|SampleSpace n D| * 2 ^ (B r)`. -/
private theorem sum_truncSet_le_budget {n N m M d q n' s D : ℕ} [NeZero D]
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (hq : 1 ≤ q) (hn' : 1 ≤ n') (hn'N : n' < N)
    (hgap : 2 * n' + 1 ≤ 2 ^ (N - n')) (hD : D = q * 2 ^ n')
    (r : ℕ) (hr : r ≤ d) :
    let α : ℝ := (N : ℝ) / (n' : ℝ)
    let B : ℕ → ℝ := fun k => ((m + s + 1 : ℕ) : ℝ) * α ^ k - ((s + 1 : ℕ) : ℝ)
    let thresh : Fin d → ℕ := fun k => Nat.floor ((B k.val + (s : ℝ)) / (n' : ℝ))
    ((∑ ω : SampleSpace n D, (truncSet H G₀ (liveSet ω) thresh r hr).card : ℕ) : ℝ) ≤
      (Fintype.card (SampleSpace n D) : ℝ) * (2 : ℝ) ^ (B r) := by
  intro α B thresh
  have hn'pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'
  have hα_ge1 : 1 ≤ α := (one_le_div hn'pos).mpr (by exact_mod_cast hn'N.le)
  let rg : ℝ := (2 : ℝ) ^ (N - n')
  have hratio : ((q : ℝ) * (2 : ℝ) ^ N) / (D : ℝ) = rg := by
    rw [hD, show N = (N - n') + n' from (Nat.sub_add_cancel hn'N.le).symm, pow_add]
    push_cast
    dsimp only [rg]
    field_simp [show (q : ℝ) ≠ 0 by positivity, (pow_pos (by norm_num : (0 : ℝ) < 2) n').ne']
  have hrg_gt1 : 1 < rg := one_lt_pow₀ (by norm_num) (by omega)
  induction r with
  | zero =>
    have hcard (ω : SampleSpace n D) :
        (truncSet H G₀ (liveSet ω) thresh 0 (Nat.zero_le d)).card = 2 ^ m := by
      rw [show truncSet H G₀ (liveSet ω) thresh 0 (Nat.zero_le d) = Finset.univ from
        eq_univ_of_forall fun _ => mem_truncSet.mpr trivial]
      simp
    have hB0 : B 0 = (m : ℝ) := by
      simp only [B, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
      ring
    simp [hcard, hB0]
  | succ r ih =>
    have hstep := sum_truncSet_succ_le (D := D) H G₀ thresh r hr
    simp_rw [hratio] at hstep
    have hgeo : ∑ k ∈ Finset.range (thresh ⟨r, hr⟩ + 1), rg ^ k ≤
        (rg / (rg - 1)) * rg ^ thresh ⟨r, hr⟩ := by
      rw [geom_sum_eq hrg_gt1.ne', div_mul_eq_mul_div,
        div_le_div_iff_of_pos_right (sub_pos.mpr hrg_gt1), pow_succ']
      linarith
    have hpow_thresh : rg ^ thresh ⟨r, hr⟩ ≤ (2 : ℝ) ^ ((B r + (s : ℝ)) * (α - 1)) := by
      rw [show rg ^ thresh ⟨r, hr⟩ = (2 : ℝ) ^ (((N - n') * thresh ⟨r, hr⟩ : ℕ) : ℝ) by
        rw [← pow_mul, Real.rpow_natCast]]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hBs : 0 ≤ B r + (s : ℝ) := by
        simp only [B, Nat.cast_add, Nat.cast_one]
        nlinarith [one_le_pow₀ hα_ge1 (n := r)]
      have hfl := Nat.floor_le (div_nonneg hBs hn'pos.le)
      have hsub : ((N - n' : ℕ) : ℝ) = (n' : ℝ) * (α - 1) := by
        rw [Nat.cast_sub hn'N.le]
        dsimp only [α]
        field_simp [hn'pos.ne']
      rw [Nat.cast_mul, hsub]
      exact (mul_le_mul_of_nonneg_left hfl
        (mul_nonneg hn'pos.le (sub_nonneg.mpr hα_ge1))).trans_eq (by field_simp [hn'pos.ne'])
    refine (hstep.trans (mul_le_mul (ih (Nat.le_of_succ_le hr))
      (hgeo.trans (mul_le_mul (geo_ratio_le_two_rpow hn' hn'N hgap) hpow_thresh
        (by positivity) (by positivity)))
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 2
    simp only [B, α, pow_succ, Nat.cast_add, Nat.cast_one]
    ring

/-- **Core Live-Set Range-Union Compression Theorem** ([Korten2026Stretch]):
For every `d`-round adaptive oracle circuit `H : StretchOracleCircuit n N m M d q` (`q ≥ 1`,
`n < N`, seed length `m`, output length `M`), every base oracle `G₀ : OracleFn n N`, and every
live-set size `T ≥ 1` and effective width `n' ≥ 1` satisfying `16 * max T n * q * 2 ^ n' ≤ 2 ^ n`,
there exists a live set `P ⊆ BitString n` of cardinality at least `T` such that the union of
`H.rangeSet G` over all completions `G` agreeing with `G₀` outside `P` has cardinality at most
`2 ^ (stretchBound m d N n' - 2)`. -/
theorem exists_liveSet_rangeUnion_card_le {n N m M d q T n' : ℕ}
    (H : StretchOracleCircuit n N m M d q) (G₀ : OracleFn n N)
    (hq : 1 ≤ q) (hT : 1 ≤ T) (hn' : 1 ≤ n') (hnN : n < N)
    (hD_le : 16 * max T n * q * 2 ^ n' ≤ 2 ^ n) :
    ∃ P : Finset (BitString n),
      T ≤ P.card ∧
      ((rangeUnionOverLiveSet H G₀ P).card : ℝ) ≤
        (2 : ℝ) ^ (stretchBound m d N n' - 2) := by
  classical
  set D : ℕ := q * 2 ^ n'
  have : NeZero D := ⟨Nat.ne_of_gt (Nat.mul_pos hq (Nat.two_pow_pos n'))⟩
  have hn'pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'
  have hn'_lt_n : n' < n := lt_of_sixteen_mul_pow_le hq hT hD_le
  have hn'N : n' < N := lt_trans hn'_lt_n hnN
  have hgap : 2 * n' + 1 ≤ 2 ^ (N - n') := by
    have h1 : 16 * n * 2 ^ n' ≤ 2 ^ (N - n') * 2 ^ n' := by
      rw [← pow_add, Nat.sub_add_cancel hn'N.le]
      exact ((Nat.mul_le_mul_right _ (by nlinarith [le_max_right T n])).trans hD_le).trans
        (Nat.pow_le_pow_right (by decide) hnN.le)
    have := Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos n')
    omega
  set s : ℕ := stretchOverhead d
  set α : ℝ := (N : ℝ) / (n' : ℝ)
  let B : ℕ → ℝ := fun r => ((m + s + 1 : ℕ) : ℝ) * α ^ r - ((s + 1 : ℕ) : ℝ)
  let thresh : Fin d → ℕ := fun r => Nat.floor ((B r.val + (s : ℝ)) / (n' : ℝ))
  set Ω : ℝ := (Fintype.card (SampleSpace n D) : ℝ)
  have hΩpos : 0 < Ω := Nat.cast_pos.mpr Fintype.card_pos
  let badSize := Finset.univ.filter fun ω : SampleSpace n D => (liveSet ω).card < T
  have hbad1 : (badSize.card : ℝ) ≤ Ω / 4 := card_filter_liveSet_lt_le hT <|
    (Nat.mul_assoc (16 * T) q (2 ^ n')).symm.trans_le <|
      (Nat.mul_le_mul_right _ (by nlinarith [le_max_left T n])).trans hD_le
  let badOver := (Finset.univ : Finset (Fin d)).biUnion fun r => overflowSet (D := D) H G₀ thresh r
  have hbad2 : (badOver.card : ℝ) < Ω / 4 := by
    have hqD : (q : ℝ) / (D : ℝ) = ((2 : ℝ) ^ n')⁻¹ := by
      push_cast [D]
      field_simp [show (q : ℝ) ≠ 0 by positivity]
    have hround (r : Fin d) :
        ((overflowSet (D := D) H G₀ thresh r).card : ℝ) ≤ Ω * (2 : ℝ) ^ (-(s : ℝ)) := by
      have ho := (card_overflowSet_le (D := D) H G₀ thresh r).trans
        (mul_le_mul_of_nonneg_right (sum_truncSet_le_budget (s := s) H G₀ hq hn' hn'N hgap rfl
          r.val r.isLt.le) (by positivity))
      have hlt := (div_lt_iff₀ hn'pos).mp (Nat.lt_floor_add_one ((B r.val + (s : ℝ)) / (n' : ℝ)))
      refine ho.trans ?_
      rw [hqD, inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        mul_assoc, ← Real.rpow_add (by norm_num)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hΩpos.le
      dsimp only [B, thresh, α] at hlt ⊢
      push_cast at hlt ⊢
      linarith
    have hsum_le : (badOver.card : ℝ) ≤ (d : ℝ) * (Ω * (2 : ℝ) ^ (-(s : ℝ))) := by
      have h1 : (badOver.card : ℝ) ≤ ∑ r : Fin d, ((overflowSet (D := D) H G₀ thresh r).card : ℝ) :=
        by exact_mod_cast card_biUnion_le
      exact h1.trans <| (Finset.sum_le_sum fun r _ => hround r).trans_eq (by simp)
    have h4d : (4 * d : ℝ) < (2 : ℝ) ^ (s : ℝ) := by
      rw [Real.rpow_natCast]
      have := Nat.le_pow_clog (by decide : 1 < 2) (4 * d + 1)
      exact_mod_cast show 4 * d < 2 ^ (Nat.clog 2 (4 * d + 1) + 3) by
        rw [pow_add]
        omega
    have hinv : (d : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) < 1 / 4 := by
      rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
        div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      linarith
    nlinarith
  let badCard := Finset.univ.filter fun ω : SampleSpace n D =>
    4 * (2 : ℝ) ^ (B d) < ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ)
  have hbad3 : (badCard.card : ℝ) ≤ Ω / 4 := by
    have hmarkov := Finset.card_filter_mul_le_sum (Finset.univ : Finset (SampleSpace n D))
      (fun ω => 4 * (2 : ℝ) ^ (B d) < ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ))
      (fun ω => ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (fun _ _ => le_of_lt)
    have htot : (∑ ω : SampleSpace n D, ((truncSet H G₀ (liveSet ω) thresh d le_rfl).card : ℝ)) ≤
        Ω * (2 : ℝ) ^ (B d) := by
      simpa only [Nat.cast_sum] using
        sum_truncSet_le_budget (s := s) H G₀ hq hn' hn'N hgap rfl d le_rfl
    nlinarith [hmarkov.trans htot, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (B d)]
  have hunion_lt : (badSize ∪ badOver ∪ badCard).card <
      (Finset.univ : Finset (SampleSpace n D)).card := by
    rw [card_univ]
    have h1 : ((badSize ∪ badOver ∪ badCard).card : ℝ) ≤
        badSize.card + badOver.card + badCard.card := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have hlt : ((badSize ∪ badOver ∪ badCard).card : ℝ) < Ω := by linarith
    exact Nat.cast_lt.mp hlt
  obtain ⟨ω, -, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  simp only [mem_union, not_or, badSize, badOver, badCard, mem_filter, mem_univ, true_and,
    not_lt, mem_biUnion, not_exists, mem_overflowSet, not_and, not_le] at hω
  refine ⟨liveSet ω, hω.1.1,
    (((Nat.cast_le (α := ℝ)).mpr <| card_rangeUnionOverLiveSet_le_truncSet H G₀ (liveSet ω)
      thresh fun r σ hσ => Nat.le_of_lt_succ (hω.1.2 r σ hσ)).trans hω.2).trans ?_⟩
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  dsimp only [B, stretchBound, α, s, stretchOverhead]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (4 * d + 1))]

end Cslib.Complexity.RangeAvoidance
