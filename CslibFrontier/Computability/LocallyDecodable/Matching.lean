/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LocallyDecodable.Smoothing
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith

/-!
# Hypergraph matching extraction from smooth decoders

Every non-adaptive `(q, c, ε)` smooth decoder for a code `C : (ι → Bool) → P → Γ` induces, for each
message bit `i`, a `q`-bounded hypergraph matching of pairwise-disjoint nonempty query sets whose
deterministic predictors each recover `x i` with advantage at least `ε / 2` over a uniformly random
message `x` [KatzTrevisan2000], [Yekhanin2012].

The argument filters the supported query plans of the decoder to the *good* plans whose average
decoding accuracy over uniform messages is at least `1 / 2 + η` (for `0 < η < ε`). By an averaging
bound, good plans occur with probability at least `2 (ε - η)`, and every good plan queries at least
one position (a zero-query plan has accuracy exactly `1 / 2` on a uniform bit). Any maximal
matching `M` in the resulting hypergraph of good query sets hits every good plan, so its vertex set
`V(M)` (of size at most `q |M|`) is hit with probability at least `2 (ε - η)`. Smoothness bounds
each vertex's query probability by `c / |P|`, yielding `2 (ε - η) |P| ≤ q c |M|`. Setting
`η = ε / 2` gives `ε |P| ≤ q c |M|`.

Combined with `Cslib.Code.isSmoothDecoder_mask_nonadaptivePlan` and
`Cslib.Code.IsLocalDecoder.isSmoothDecoder_adaptive`, this extracts linear-size decoding matchings
both from non-adaptive local decoders (with no advantage loss) and from arbitrary adaptive local
decoders (with the `|Γ| ^ -(q - 1)` reduction factor).

## Main definitions

* `Cslib.Code.DecodingMatching`: a pairwise-disjoint collection of nonempty subsets of `P` of size
  at most `q`, each equipped with a deterministic predictor for bit `i` of accuracy `1 / 2 + η`.

## Main results

* `Cslib.Code.exists_decodingMatching_of_nonadaptivePlan`: hypergraph matching extraction from a
  smooth distribution over non-adaptive query plans.
* `Cslib.Code.IsSmoothDecoder.exists_decodingMatching`,
  `Cslib.Code.IsSmoothCode.exists_decodingMatching`: extraction from `(q, c, ε)` smooth decoders
  and smooth codes.
* `Cslib.Code.IsLocalDecoder.exists_decodingMatching_of_nonadaptivePlan`,
  `Cslib.Code.IsLocalDecoder.exists_decodingMatching`: extraction from non-adaptive and general
  adaptive local decoders.

## References

* [J. Katz, L. Trevisan, *On the efficiency of local decoding procedures for error-correcting
  codes*][KatzTrevisan2000]
* [S. Yekhanin, *Locally decodable codes*][Yekhanin2012]
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Cslib.Code

open Probability

variable {ι P Γ : Type}

/-- A decoding matching for message bit `i` of `C : (ι → Bool) → P → Γ`: a pairwise-disjoint
family `edges` of nonempty subsets of `P` of size at most `q`, together with a deterministic
predictor for each edge `e` that reads only `C x` restricted to `e` and recovers `x i` with
probability at least `1 / 2 + η` over a uniformly random message `x`. -/
structure DecodingMatching [Fintype ι] [DecidableEq ι] (C : (ι → Bool) → P → Γ) (i : ι) (q : ℕ)
    (η : ℝ) where
  /-- Pairwise-disjoint query sets (hyperedges). -/
  edges : Finset (Finset P)
  /-- The hyperedges are pairwise disjoint. -/
  pairwiseDisjoint : (edges : Set (Finset P)).PairwiseDisjoint id
  /-- Every hyperedge is nonempty. -/
  nonempty_of_mem : ∀ e ∈ edges, e.Nonempty
  /-- Every hyperedge has cardinality at most `q`. -/
  card_le_of_mem : ∀ e ∈ edges, e.card ≤ q
  /-- Deterministic predictor for each hyperedge, reading only the codeword on that edge. -/
  predict : (e : Finset P) → (e → Γ) → Bool
  /-- Each hyperedge predictor recovers bit `i` with probability at least `1 / 2 + η` on a
  uniformly random message. -/
  correct : ∀ e ∈ edges,
    1 / 2 + η ≤ ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure
      {x | predict e (e.restrict (C x)) = x i}).toReal

/-- **Maximal matching in a finite hypergraph**: every finite family `H` of nonempty finite sets
contains a pairwise-disjoint subfamily `M ⊆ H` such that every `e ∈ H` meets some vertex of
`M.biUnion id`. -/
private theorem exists_maximal_matching [DecidableEq P] (H : Finset (Finset P))
    (hne : ∀ e ∈ H, e.Nonempty) :
    ∃ M ⊆ H, (M : Set (Finset P)).PairwiseDisjoint id ∧
      ∀ e ∈ H, ∃ j ∈ M.biUnion id, j ∈ e := by
  classical
  let matchings := H.powerset.filter fun M : Finset (Finset P) =>
    (M : Set (Finset P)).PairwiseDisjoint id
  obtain ⟨M, hM, hmax⟩ := matchings.exists_max_image Finset.card ⟨∅, by simp [matchings]⟩
  simp only [matchings, mem_filter, mem_powerset] at hM
  refine ⟨M, hM.1, hM.2, fun e he => ?_⟩
  by_contra! hmiss
  have hdisj : ∀ e' ∈ M, Disjoint e e' := fun e' he' =>
    Finset.disjoint_left.mpr fun j hje hje' =>
      hmiss j (mem_biUnion.mpr ⟨e', he', hje'⟩) hje
  have heM : e ∉ M := by
    intro heM
    obtain ⟨_, hj⟩ := hne e he
    exact Finset.disjoint_left.mp (hdisj e heM) hj hj
  have hle := hmax (insert e M) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hM.1),
    coe_insert e M ▸ hM.2.insert fun e' he' _ => hdisj e' he'⟩)
  rw [Finset.card_insert_of_notMem heM] at hle
  omega

/-- A constant bit equals a uniformly random coordinate `x i` with probability `1 / 2`. -/
private theorem toReal_uniformOfFintype_eq_const [Fintype ι] [DecidableEq ι] (i : ι) (b : Bool) :
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | b = x i}).toReal = 1 / 2 := by
  have hU : PMF.uniformOfFintype (ι → Bool) =
      Probability.PMF.pi fun _ : ι => PMF.uniformOfFintype Bool := by
    ext x
    simp [PMF.uniformOfFintype_apply, Probability.PMF.pi_apply, ENNReal.inv_pow]
  have hmap : (PMF.uniformOfFintype (ι → Bool)).map (fun x => x i) = PMF.uniformOfFintype Bool := by
    rw [hU, Probability.PMF.pi_map_eval]
  rw [show {x : ι → Bool | b = x i} = {x | x i = b} from Set.ext fun _ => eq_comm,
    ← Probability.PMF.map_apply_eq_toOuterMeasure, hmap, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-- A non-adaptive plan with empty query set has accuracy exactly `1 / 2` on a uniform bit. -/
private theorem acc_eq_half_of_querySet_eq_empty [Fintype ι] [DecidableEq ι] [DecidableEq P]
    {C : (ι → Bool) → P → Γ} {q : ℕ} (i : ι) (plan : NonadaptivePlan P Γ q)
    (he : plan.querySet = ∅) :
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | plan.eval (C x) = x i}).toReal =
      1 / 2 := by
  have hconst (x : ι → Bool) : plan.eval (C x) = plan.eval (C fun _ => false) :=
    plan.eval_eq_of_eqOn fun j hj => by rw [he] at hj; exact absurd hj (notMem_empty j)
  simp_rw [hconst]
  exact toReal_uniformOfFintype_eq_const i (plan.eval (C fun _ => false))

/-- **Hypergraph matching extraction from a smooth non-adaptive plan distribution**
[KatzTrevisan2000], [Yekhanin2012]: if a distribution `planLaw` over `q`-query non-adaptive plans
recovers bit `i` of a uniform message with probability at least `1 / 2 + ε` and queries each
position with probability at most `c / |P|`, then for every threshold `0 < η` there is a
`DecodingMatching` for bit `i` with accuracy `1 / 2 + η` and `2 (ε - η) |P| ≤ q c |M|`. -/
theorem exists_decodingMatching_of_nonadaptivePlan [Fintype ι] [DecidableEq ι] [Fintype P]
    [DecidableEq P] [Finite Γ] {C : (ι → Bool) → P → Γ} {q : ℕ} {c ε η : ℝ} (i : ι)
    (planLaw : PMF (NonadaptivePlan P Γ q)) (hη : 0 < η)
    (hacc : 1 / 2 + ε ≤ ∑' plan, (planLaw plan).toReal *
      ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | plan.eval (C x) = x i}).toReal)
    (hsmooth : ∀ j : P, (planLaw.toOuterMeasure {plan | j ∈ plan.querySet}).toReal ≤
      c / Fintype.card P) :
    ∃ M : DecodingMatching C i q η,
      2 * (ε - η) * Fintype.card P ≤ q * c * M.edges.card := by
  classical
  let := Fintype.ofFinite (NonadaptivePlan P Γ q)
  let acc (plan : NonadaptivePlan P Γ q) : ℝ :=
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | plan.eval (C x) = x i}).toReal
  let good : Set (NonadaptivePlan P Γ q) := {plan | 1 / 2 + η ≤ acc plan}
  -- Step 1: good plans have total probability at least `2 (ε - η)`.
  have hgood_prob : 2 * (ε - η) ≤ (planLaw.toOuterMeasure good).toReal := by
    rw [tsum_fintype] at hacc
    have hpt (plan : NonadaptivePlan P Γ q) :
        acc plan ≤ (1 / 2 + η) + (1 / 2) * (if plan ∈ good then (1 : ℝ) else 0) := by
      by_cases h : plan ∈ good
      · have hle : acc plan ≤ 1 := Probability.PMF.toOuterMeasure_toReal_le_one _ _
        rw [ite_eq_left h]
        linarith
      · rw [ite_eq_right h, mul_zero, add_zero]
        exact le_of_not_ge h
    have havg : ∑ plan, (planLaw plan).toReal * acc plan ≤
        (1 / 2 + η) + (1 / 2) * (planLaw.toOuterMeasure good).toReal := by
      calc ∑ plan, (planLaw plan).toReal * acc plan
          ≤ ∑ plan, (planLaw plan).toReal *
              ((1 / 2 + η) + (1 / 2) * (if plan ∈ good then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun plan _ =>
              mul_le_mul_of_nonneg_left (hpt plan) ENNReal.toReal_nonneg
        _ = (1 / 2 + η) + (1 / 2) * (planLaw.toOuterMeasure good).toReal := by
            simp only [mul_add, Finset.sum_add_distrib, Probability.PMF.sum_toReal_mul_const]
            rw [Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
            exact congrArg _ (Finset.sum_congr rfl fun plan _ => mul_left_comm _ _ _)
    change 1 / 2 + ε ≤ ∑ plan, (planLaw plan).toReal * acc plan at hacc
    linarith
  -- Step 2: form the hypergraph `H` of query sets of good plans.
  let goodPlans : Finset (NonadaptivePlan P Γ q) := Finset.univ.filter fun plan => plan ∈ good
  let H : Finset (Finset P) := goodPlans.image NonadaptivePlan.querySet
  have hH_ne : ∀ e ∈ H, e.Nonempty := fun e he => by
    obtain ⟨plan, hplan, rfl⟩ := mem_image.mp he
    by_contra hemp
    have hge : 1 / 2 + η ≤ acc plan := (mem_filter.mp hplan).2
    dsimp only [acc] at hge
    linarith [acc_eq_half_of_querySet_eq_empty (C := C) i plan
      (Finset.not_nonempty_iff_eq_empty.mp hemp)]
  have hH_card : ∀ e ∈ H, e.card ≤ q := fun e he => by
    obtain ⟨plan, _, rfl⟩ := mem_image.mp he
    exact plan.card_querySet_le
  -- Step 3: extract a maximal matching `M ⊆ H`.
  obtain ⟨M, hMH, hMpd, hMhit⟩ := exists_maximal_matching H hH_ne
  -- Choose a witness good plan for each edge `e ∈ M`.
  let predict (e : Finset P) : (e → Γ) → Bool :=
    if h : e ∈ H then
      let plan := (mem_image.mp h).choose
      let heq : plan.querySet = e := (mem_image.mp h).choose_spec.2
      fun w => plan.restrictEval fun j => w ⟨j.val, heq ▸ j.property⟩
    else fun _ => false
  have hpredict_correct : ∀ e ∈ M,
      1 / 2 + η ≤ ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure
        {x | predict e (e.restrict (C x)) = x i}).toReal := fun e heM => by
    have heH : e ∈ H := hMH heM
    have heval (x : ι → Bool) :
        predict e (e.restrict (C x)) = (mem_image.mp heH).choose.eval (C x) := by
      simp only [predict, dite_eq_left heH]
      exact (mem_image.mp heH).choose.restrictEval_restrict (C x)
    have hg : 1 / 2 + η ≤ acc (mem_image.mp heH).choose :=
      (mem_filter.mp (mem_image.mp heH).choose_spec.1).2
    simpa only [acc, heval] using hg
  refine ⟨⟨M, hMpd, fun e he => hH_ne e (hMH he), fun e he => hH_card e (hMH he),
    predict, hpredict_correct⟩, ?_⟩
  -- Step 4: bound `2 (ε - η) |P| ≤ q c |M|` via smoothness and the union bound on `V = ⋃ M`.
  rcases Nat.eq_zero_or_pos (Fintype.card P) with hP0 | hPpos
  · obtain rfl : M = ∅ := eq_empty_iff_forall_notMem.mpr fun e heM => by
      obtain ⟨j, _⟩ := hH_ne e (hMH heM)
      exact absurd (Fintype.card_pos_iff.mpr ⟨j⟩) (by omega)
    simp [hP0]
  · set V : Finset P := M.biUnion id
    have hV_card : V.card ≤ q * M.card := by
      calc V.card ≤ ∑ e ∈ M, e.card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ M, q := Finset.sum_le_sum fun e he => hH_card e (hMH he)
        _ = q * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hn : (0 : ℝ) < Fintype.card P := by exact_mod_cast hPpos
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hPpos
    have hc_nonneg : 0 ≤ c := by
      have h1 := (mul_nonneg ENNReal.toReal_nonneg hn.le).trans
        (mul_le_mul_of_nonneg_right (hsmooth j₀) hn.le)
      rwa [div_mul_cancel₀ _ hn.ne'] at h1
    have hbound : 2 * (ε - η) ≤ (V.card : ℝ) * (c / Fintype.card P) :=
      hgood_prob.trans <| Probability.PMF.toOuterMeasure_toReal_le_card_mul planLaw V
        (fun j => {plan | j ∈ plan.querySet})
        (fun plan hp => hMhit plan.querySet (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hp⟩)))
        (fun j _ => hsmooth j)
    have hmul : 2 * (ε - η) * Fintype.card P ≤ (V.card : ℝ) * c := by
      have h := mul_le_mul_of_nonneg_right hbound hn.le
      rwa [mul_assoc (V.card : ℝ), div_mul_cancel₀ _ hn.ne'] at h
    have hV_real : (V.card : ℝ) ≤ (q : ℝ) * M.card := by exact_mod_cast hV_card
    calc 2 * (ε - η) * Fintype.card P ≤ (V.card : ℝ) * c := hmul
      _ ≤ ((q : ℝ) * M.card) * c := mul_le_mul_of_nonneg_right hV_real hc_nonneg
      _ = q * c * M.card := mul_right_comm _ _ _

/-- The probability that a non-adaptive plan queries position `j` is at most its expected number of
reads of `j`. -/
private theorem toReal_toOuterMeasure_mem_querySet_le_expectedReads [DecidableEq P]
    {q : ℕ} (planLaw : ProbComp (NonadaptivePlan P Γ q)) (y : P → Γ) (j : P) :
    ((ProbComp.eval planLaw).toOuterMeasure {plan | j ∈ plan.querySet}).toReal ≤
      (expectedReads (nonadaptivePlan planLaw) y j).toReal := by
  refine ENNReal.toReal_mono (expectedReads_ne_top (isQueryBounded_nonadaptivePlan planLaw) y j) ?_
  rw [Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, expectedReads_nonadaptivePlan]
  refine tsum_le_tsum fun plan => ?_
  gcongr
  by_cases hj : j ∈ plan.querySet
  · rw [Set.indicator_of_mem (show plan ∈ {plan | j ∈ plan.querySet} from hj), Pi.one_apply]
    obtain ⟨k, hk⟩ := (plan.mem_querySet_iff j).mp hj
    have hle := Finset.single_le_sum (f := fun k' : Fin q =>
        if plan.queries k' = some j then (1 : ℝ≥0∞) else 0)
      (fun _ _ => zero_le) (Finset.mem_univ k)
    simpa only [hk, ↓reduceIte] using hle
  · rw [Set.indicator_of_notMem (show plan ∉ {plan | j ∈ plan.querySet} from hj)]
    exact zero_le

/-- Average accuracy of a non-adaptive plan decoder on uniform messages. -/
private theorem average_acc_of_isSmoothDecoder [Fintype ι] [DecidableEq ι] [Fintype P]
    [DecidableEq P] [Finite Γ] {C : (ι → Bool) → P → Γ} {q : ℕ} {c ε : ℝ}
    {planLaw : ι → ProbComp (NonadaptivePlan P Γ q)}
    (hA : IsSmoothDecoder C q c ε fun i => nonadaptivePlan (planLaw i)) (i : ι) :
    1 / 2 + ε ≤ ∑' plan, (ProbComp.eval (planLaw i) plan).toReal *
      ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | plan.eval (C x) = x i}).toReal := by
  classical
  let := Fintype.ofFinite (NonadaptivePlan P Γ q)
  let U := PMF.uniformOfFintype (ι → Bool)
  rw [tsum_fintype]
  have hswap : ∑ plan, (ProbComp.eval (planLaw i) plan).toReal *
      (U.toOuterMeasure {x | plan.eval (C x) = x i}).toReal =
      ∑ x : ι → Bool, (U x).toReal *
        (decodeLaw (nonadaptivePlan (planLaw i)) (C x) (x i)).toReal := by
    simp_rw [Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [decodeLaw_nonadaptivePlan, Probability.PMF.map_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun plan _ => ?_
    by_cases hx : plan.eval (C x) = x i
    · simp [hx, eq_comm, mul_comm]
    · have hx' : x ∉ {x | plan.eval (C x) = x i} := hx
      simp [hx', Ne.symm hx]
  rw [hswap]
  exact Probability.PMF.le_sum_toReal_mul_of_support U fun x _ => hA.correct x i

/-- **Hypergraph matching extraction from a smooth decoder** [KatzTrevisan2000], [Yekhanin2012]:
every `(q, c, ε)` smooth decoder (`IsSmoothDecoder`) yields, for every message bit `i`, a
`DecodingMatching` of accuracy `1 / 2 + ε / 2` and size satisfying `ε |P| ≤ q c |M|`. -/
theorem IsSmoothDecoder.exists_decodingMatching [Fintype ι] [DecidableEq ι] [Fintype P]
    [DecidableEq P] [Finite Γ] {C : (ι → Bool) → P → Γ} {q : ℕ} {c ε : ℝ}
    {A : LocalDecoder ι P Γ} (hA : IsSmoothDecoder C q c ε A) (hε : 0 < ε) (i : ι) :
    ∃ M : DecodingMatching C i q (ε / 2),
      ε * Fintype.card P ≤ q * c * M.edges.card := by
  choose planLaw htrace using fun i => (hA.isNonadaptive i).2
  have hA' : IsSmoothDecoder C q c ε fun i => nonadaptivePlan (planLaw i) :=
    { isQueryBounded := fun i => isQueryBounded_nonadaptivePlan (planLaw i)
      isNonadaptive := fun i => isNonadaptive_nonadaptivePlan (planLaw i)
      correct := fun x i => by
        simpa only [← decodeLaw_eq_of_decodeTraceLaw_eq (C x) (htrace i (C x))] using
          hA.correct x i
      smooth := fun x i j => by
        simpa only [← expectedReads_eq_of_decodeTraceLaw_eq (htrace i (C x)) j] using
          hA.smooth x i j }
  obtain ⟨M, hM⟩ := Code.exists_decodingMatching_of_nonadaptivePlan (C := C) (c := c) (ε := ε)
    (η := ε / 2) i (ProbComp.eval (planLaw i)) (by linarith)
    (average_acc_of_isSmoothDecoder hA' i) fun j =>
      (toReal_toOuterMeasure_mem_querySet_le_expectedReads (planLaw i)
        (C fun _ => false) j).trans (hA'.smooth _ i j)
  exact ⟨M, by linarith⟩

/-- **Hypergraph matching extraction from a smooth code** [KatzTrevisan2000], [Yekhanin2012]:
every `(q, c, ε)` smooth code yields, for every message bit `i`, a `DecodingMatching` of accuracy
`1 / 2 + ε / 2` and size satisfying `ε |P| ≤ q c |M|`. -/
theorem IsSmoothCode.exists_decodingMatching [Fintype ι] [DecidableEq ι] [Fintype P]
    [DecidableEq P] [Finite Γ] {C : (ι → Bool) → P → Γ} {q : ℕ} {c ε : ℝ}
    (hC : IsSmoothCode C q c ε) (hε : 0 < ε) (i : ι) :
    ∃ M : DecodingMatching C i q (ε / 2),
      ε * Fintype.card P ≤ q * c * M.edges.card := by
  obtain ⟨A, hA⟩ := isSmoothCode_iff.mp hC
  exact hA.exists_decodingMatching hε i

/-- Hypergraph matching extraction from a non-adaptive `(q, δ, ε)` local decoder: smooths with no
advantage loss (`c = q / δ`) to obtain a matching with `δ ε |P| ≤ q ^ 2 |M|`. -/
theorem IsLocalDecoder.exists_decodingMatching_of_nonadaptivePlan [Fintype ι] [DecidableEq ι]
    [Fintype P] [Finite Γ] [DecidableEq Γ] {C : (ι → Bool) → P → Γ} {q : ℕ} {δ ε : ℝ}
    {planLaw : ι → ProbComp (NonadaptivePlan P Γ q)}
    (hA : IsLocalDecoder C q δ ε fun i => nonadaptivePlan (planLaw i))
    (hδ : 0 < δ) (hε : 0 < ε) (i : ι) :
    ∃ M : DecodingMatching C i q (ε / 2),
      δ * ε * Fintype.card P ≤ (q : ℝ) ^ 2 * M.edges.card := by
  classical
  obtain ⟨M, hM⟩ := (isSmoothDecoder_mask_nonadaptivePlan hA hδ
    (C fun _ => false)).exists_decodingMatching hε i
  refine ⟨M, ?_⟩
  have h := mul_le_mul_of_nonneg_left hM hδ.le
  rw [← mul_assoc δ ε, ← mul_assoc δ ((q : ℝ) * _), mul_left_comm δ (q : ℝ),
    mul_div_cancel₀ _ hδ.ne', ← sq] at h
  exact h

/-- **Hypergraph matching extraction from an arbitrary (possibly adaptive) `(q, δ, ε)` local
decoder**: reduces adaptivity with factor `|Γ| ^ -(q - 1)`, smooths heavy positions, and extracts
a decoding matching for bit `i` of accuracy `1 / 2 + ε / (2 |Γ| ^ (q - 1))` and size satisfying
`δ ε |P| ≤ q ^ 2 |Γ| ^ (q - 1) |M|`. -/
theorem IsLocalDecoder.exists_decodingMatching [Fintype ι] [DecidableEq ι] [Fintype P]
    [Fintype Γ] [Nonempty Γ] [DecidableEq Γ] {C : (ι → Bool) → P → Γ} {q : ℕ} {δ ε : ℝ}
    {A : LocalDecoder ι P Γ} (hA : IsLocalDecoder C q δ ε A)
    (hδ : 0 < δ) (hε : 0 < ε) (i : ι) :
    ∃ M : DecodingMatching C i q (ε / (2 * (Fintype.card Γ : ℝ) ^ (q - 1))),
      δ * ε * Fintype.card P ≤ (q : ℝ) ^ 2 * (Fintype.card Γ : ℝ) ^ (q - 1) * M.edges.card := by
  classical
  have hΓ : (0 : ℝ) < (Fintype.card Γ : ℝ) ^ (q - 1) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  obtain ⟨M, hM⟩ := (hA.isSmoothDecoder_adaptive hδ
    (C fun _ => false)).exists_decodingMatching (div_pos hε hΓ) i
  refine ⟨⟨M.edges, M.pairwiseDisjoint, M.nonempty_of_mem, M.card_le_of_mem, M.predict,
    fun e he => by simpa only [div_div, mul_comm _ (2 : ℝ)] using M.correct e he⟩, ?_⟩
  have h := mul_le_mul_of_nonneg_left hM (mul_pos hδ hΓ).le
  rw [← mul_assoc (δ * _), mul_assoc δ ((Fintype.card Γ : ℝ) ^ (q - 1)),
    mul_div_cancel₀ _ hΓ.ne', ← mul_assoc (δ * _),
    mul_right_comm δ ((Fintype.card Γ : ℝ) ^ (q - 1)),
    mul_left_comm δ (q : ℝ), mul_div_cancel₀ _ hδ.ne', ← sq] at h
  exact h

end Cslib.Code
