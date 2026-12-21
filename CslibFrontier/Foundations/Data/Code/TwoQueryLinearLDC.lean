/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, bounds for simple 2-query linear LDCs and LCCs)

public import CslibFrontier.Foundations.Combinatorics.Additive.MatchingCut
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.DesignMatrixRank

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Bounds for simple 2-query linear LDCs and LCCs

Formalizes Section 2.2 of Brakensiek, Conlon, Guruswami, He, Nie, Sankar, and Yu
[BrakensiekConlonGuruswamiHeNieSankar2026, Definitions 2.7–2.8 and Lemmas 2.9 & 2.11]:
1. **Simple 2-query linear LDCs over any field `K`** (`SimpleTwoQueryLinearLDC`) and the
   logarithmic bound `k ≤ log₂ n / δ` (`messageLength_le_log_div_delta_of_simpleTwoQueryLinearLDC`,
   Lemma 2.9; cf. [DvirShpilka2005]), proved via the connected-component entropy potential
   `Φ(G_s) = ∑_ℓ |V_ℓ^(s)| log₂ |V_ℓ^(s)|` using a two-case binary-entropy step argument
   (repairing a sign-of-concavity slip in the `t ≥ 2` step of
   [BrakensiekConlonGuruswamiHeNieSankar2026, p. 8]).
2. **Simple 2-query linear LCCs over any field `K`** (`SimpleTwoQueryLinearLCC`), their `(3, d, 3)`-
   design constraint matrix (`lccConstraintMatrix`, `isDesignMatrix_lccConstraintMatrix`), and the
   constant bound `k ≤ 36 / δ` over `ℝ` (`messageLength_le_of_simpleTwoQueryLinearLCC_real`,
   Lemma 2.11), proved via
   `Cslib.LinearAlgebra.DesignMatrixRank.rank_ge_of_isDesignMatrix_three_three`
   ([DvirSarafWigderson2014, Corollary 1.4]).

## Main definitions

* `Cslib.Code.TwoQueryLinearLDC.SimpleTwoQueryLinearLDC`: simple 2-query linear locally decodable
  code over a field `K` ([BrakensiekConlonGuruswamiHeNieSankar2026, Definition 2.7]).
* `Cslib.Code.TwoQueryLinearLDC.SimpleTwoQueryLinearLCC`: simple 2-query linear locally
  correctable code over a field `K` ([BrakensiekConlonGuruswamiHeNieSankar2026, Definition 2.8]).
* `Cslib.Code.TwoQueryLinearLDC.lccConstraintMatrix`: linear-dependence constraint matrix
  associated to a `SimpleTwoQueryLinearLCC` over any field `K`.

## Main results

* `Cslib.Code.TwoQueryLinearLDC.messageLength_le_log_div_delta_of_simpleTwoQueryLinearLDC`: over
  any field `K`, `k ≤ Real.logb 2 n / δ`
  ([BrakensiekConlonGuruswamiHeNieSankar2026, Lemma 2.9]; [DvirShpilka2005]).
* `Cslib.Code.TwoQueryLinearLDC.lccConstraintMatrix_mul_vecs_eq_zero`,
  `Cslib.Code.TwoQueryLinearLDC.isDesignMatrix_lccConstraintMatrix`: the constraint matrix of a
  simple 2-query linear LCC annihilates the code vectors and is a `(3, d, 3)`-design matrix.
* `Cslib.Code.TwoQueryLinearLDC.messageLength_le_of_simpleTwoQueryLinearLCC_real`: over `ℝ`,
  `k ≤ 36 / δ` ([BrakensiekConlonGuruswamiHeNieSankar2026, Lemma 2.11]).

## References

* [J. Brakensiek, D. Conlon, V. Guruswami, X. He, J. Nie, M. Sankar, and H.-H. H. Yu, *Upper
  Bounds for CSP Non-redundancy via Locally Decodable
  Codes*][BrakensiekConlonGuruswamiHeNieSankar2026],
  Section 2.2 (Definitions 2.7–2.8, Lemmas 2.9, 2.10, 2.11)
* [Z. Dvir and A. Shpilka, *Locally decodable codes with 2 queries and polynomial identity testing
  for depth 3 circuits*][DvirShpilka2005]
* [Z. Dvir, S. Saraf, and A. Wigderson, *Improved rank bounds for design matrices and a new proof
  of Kelly's theorem*][DvirSarafWigderson2014], Corollary 1.4
-/

public section

namespace Cslib.Code.TwoQueryLinearLDC

open Finset Cslib.Combinatorics.Additive Cslib.LinearAlgebra.DesignMatrixRank
open scoped BigOperators

/-! ### Simple 2-query linear LDCs (Section 2.2, Definition 2.7 & Lemma 2.9) -/

/-- **Simple 2-query linear locally decodable code** over a field `K` with error `δ`, block length
`n`, and message length `k` ([BrakensiekConlonGuruswamiHeNieSankar2026, Definition 2.7]):
vectors `v₁, ..., v_n ∈ K^k` whose first `k` vectors span `K^k`, together with matchings `M_i` of
size at least `δ * n / 2` such that `v_a - v_b` is a nonzero multiple of `v_i` for every
`{a, b} ∈ M_i`. (Omitting the self-avoidance restriction `i ∉ e` strictly strengthens Lemma 2.9 and
admits the exact `δ = 1` Hadamard tightness witness on `𝔽₂^k` noted on p. 8.) -/
structure SimpleTwoQueryLinearLDC (K : Type*) [Field K] (n k : ℕ) (δ : ℝ) where
  /-- Message length is at most block length (`v₁, ..., v_k` are the first `k` vectors). -/
  hk_le : k ≤ n
  /-- The `n` vectors `v₁, ..., v_n ∈ K^k`. -/
  vecs : Fin n → (Fin k → K)
  /-- The first `k` vectors `v₁, ..., v_k` span `K^k`. -/
  span_first : Submodule.span K (Set.range fun i : Fin k => vecs (Fin.castLE hk_le i)) = ⊤
  /-- For each message coordinate `i ∈ Fin k`, a matching `M_i` on `Fin n`. -/
  matching : Fin k → Finset (Sym2 (Fin n))
  /-- Each `M_i` is a valid matching on `Fin n`. -/
  isMatching : ∀ i : Fin k, IsSym2Matching (matching i)
  /-- Each matching `M_i` has size at least `δ * n / 2`. -/
  card_ge : ∀ i : Fin k, δ * (n : ℝ) / 2 ≤ ((matching i).card : ℝ)
  /-- On every edge `{a, b} ∈ M_i`, `v_a - v_b` is a nonzero scalar multiple of `v_i`. -/
  diff_mem : ∀ i : Fin k, ∀ a b : Fin n, s(a, b) ∈ matching i →
    ∃ α : K, α ≠ 0 ∧ vecs a - vecs b = α • vecs (Fin.castLE hk_le i)

private def ldcGraph {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLDC K n k δ) (s : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ∃ i : Fin k, i.val < s ∧ s(a, b) ∈ C.matching i
  symm := ⟨fun _ _ ⟨hne, i, hi, hmem⟩ => ⟨hne.symm, i, hi, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private noncomputable def compFinset {n : ℕ} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) : Finset (Fin n) :=
  letI := Classical.decPred fun v : Fin n => G.connectedComponentMk v = c
  Finset.univ.filter fun v => G.connectedComponentMk v = c

private lemma mem_compFinset {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.ConnectedComponent}
    {v : Fin n} : v ∈ compFinset G c ↔ G.connectedComponentMk v = c := by
  simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma compFinset_pairwiseDisjoint {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Set G.ConnectedComponent) : Set.PairwiseDisjoint S (compFinset G) :=
  fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
    hne ((mem_compFinset.mp h1).symm.trans (mem_compFinset.mp h2))

private noncomputable def compEntropy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  letI := Classical.decEq G.ConnectedComponent
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  ∑ c : G.ConnectedComponent, ((compFinset G c).card : ℝ) * Real.logb 2 ((compFinset G c).card : ℝ)

private lemma compEntropy_eq {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.ConnectedComponent] :
    compEntropy G =
      ∑ c : G.ConnectedComponent,
        ((compFinset G c).card : ℝ) * Real.logb 2 ((compFinset G c).card : ℝ) :=
  Finset.sum_congr (congrArg (@Finset.univ G.ConnectedComponent) (Subsingleton.elim _ _))
    fun _ _ => rfl

private lemma ldcGraph_reachable_sub_mem_span {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLDC K n k δ) (s : ℕ) {a b : Fin n}
    (hreach : (ldcGraph C s).Reachable a b) :
    C.vecs a - C.vecs b ∈
      Submodule.span K (Set.image (fun i : Fin k => C.vecs (Fin.castLE C.hk_le i))
        {i : Fin k | i.val < s}) := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | @cons u v w hadj _ ih =>
    rcases hadj with ⟨_, i, hi, hmem⟩
    rcases C.diff_mem i u v hmem with ⟨α, _, hdiff⟩
    rw [show C.vecs u - C.vecs w = (C.vecs u - C.vecs v) + (C.vecs v - C.vecs w) by abel]
    exact Submodule.add_mem _ (hdiff ▸ Submodule.smul_mem _ α (Submodule.subset_span ⟨i, hi, rfl⟩))
      ih

private lemma compEntropy_zero {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLDC K n k δ) : compEntropy (ldcGraph C 0) = 0 := by
  classical
  rw [compEntropy_eq]
  refine Finset.sum_eq_zero fun c _ => ?_
  obtain ⟨v₀, hv₀⟩ := Quot.exists_rep c
  have hmk : (ldcGraph C 0).connectedComponentMk v₀ = c := hv₀
  have hsing : compFinset (ldcGraph C 0) c = {v₀} := by
    ext v
    rw [mem_compFinset, ← hmk, Finset.mem_singleton, SimpleGraph.ConnectedComponent.eq]
    refine ⟨fun ⟨p⟩ => ?_, fun h => h ▸ SimpleGraph.Reachable.refl v⟩
    cases p with
    | nil => rfl
    | cons hadj _ => exact absurd hadj.2.choose_spec.1 (Nat.not_lt_zero _)
  rw [hsing, Finset.card_singleton, Nat.cast_one, Real.logb_one, mul_zero]

private lemma compEntropy_le_mul_logb {n : ℕ} (G : SimpleGraph (Fin n)) :
    compEntropy G ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by
  classical
  rw [compEntropy_eq]
  rcases eq_or_ne n 0 with rfl | hn0
  · have : IsEmpty G.ConnectedComponent := ⟨fun c => Fin.elim0 (Quot.exists_rep c).choose⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, le_refl]
  have hsum_cards : ∑ c : G.ConnectedComponent, ((compFinset G c).card : ℝ) = (n : ℝ) := by
    have hbiU :
        (Finset.univ : Finset G.ConnectedComponent).biUnion (compFinset G) = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compFinset, exists_eq']
    exact_mod_cast (Finset.card_biUnion (compFinset_pairwiseDisjoint G _)).symm.trans
      (by rw [hbiU, Finset.card_univ, Fintype.card_fin])
  calc ∑ c : G.ConnectedComponent,
          ((compFinset G c).card : ℝ) * Real.logb 2 ((compFinset G c).card : ℝ)
      ≤ ∑ c : G.ConnectedComponent, ((compFinset G c).card : ℝ) * Real.logb 2 (n : ℝ) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le
          (by norm_num) (Nat.cast_pos.mpr (Finset.card_pos.mpr
            ⟨(Quot.exists_rep c).choose, mem_compFinset.mpr (Quot.exists_rep c).choose_spec⟩))
          (by simpa only [Fintype.card_fin] using
            Nat.cast_le (α := ℝ).mpr (Finset.card_le_univ (compFinset G c)))) (Nat.cast_nonneg _)
    _ = (n : ℝ) * Real.logb 2 (n : ℝ) := by rw [← Finset.sum_mul, hsum_cards]

private lemma ldcGraph_no_inner_edge {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLDC K n k δ) (s : Fin k) {a b : Fin n}
    (hmem : s(a, b) ∈ C.matching s) : ¬ (ldcGraph C s.val).Reachable a b := by
  intro hreach
  have hfin : Fintype.card (Fin k) = Module.finrank K (Fin k → K) := by
    rw [Module.finrank_fin_fun, Fintype.card_fin]
  have hli : LinearIndependent K (fun i : Fin k => C.vecs (Fin.castLE C.hk_le i)) := by
    simpa only [coe_basisOfTopLeSpanOfCardEqFinrank] using
      (basisOfTopLeSpanOfCardEqFinrank (fun i : Fin k => C.vecs (Fin.castLE C.hk_le i))
        C.span_first.ge hfin).linearIndependent
  rcases C.diff_mem s a b hmem with ⟨α, hα, hdiff⟩
  have hvs := Submodule.smul_mem _ α⁻¹ (ldcGraph_reachable_sub_mem_span C s.val hreach)
  rw [hdiff, inv_smul_smul₀ hα] at hvs
  have hsub : {i : Fin k | i.val < s.val} ⊆ Set.univ \ {s} :=
    fun i hi => ⟨Set.mem_univ i, fun h => Nat.lt_irrefl s.val (h ▸ hi)⟩
  exact (linearIndependent_iff_notMem_span.mp hli s) (Submodule.span_mono (Set.image_mono hsub) hvs)

private lemma compEntropy_step_ge {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLDC K n k δ) (s : Fin k) :
    compEntropy (ldcGraph C s.val) + 2 * ((C.matching s).card : ℝ) ≤
      compEntropy (ldcGraph C (s.val + 1)) := by
  classical
  let G0 := ldcGraph C s.val
  let G1 := ldcGraph C (s.val + 1)
  let mapC := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE
    (show G0 ≤ G1 from fun _ _ ⟨hne, i, hi, hmem⟩ => ⟨hne, i, Nat.lt_succ_of_lt hi, hmem⟩))
  let subComps (c1 : G1.ConnectedComponent) := Finset.univ.filter fun c0 => mapC c0 = c1
  let M_in (c1 : G1.ConnectedComponent) :=
    (C.matching s).filter fun e => G1.connectedComponentMk (Quot.out e).1 = c1
  let a0 (c0 : G0.ConnectedComponent) : ℝ := ((compFinset G0 c0).card : ℝ)
  have hedge_in_comp : ∀ e ∈ C.matching s, ∀ v ∈ e,
      G1.connectedComponentMk v = G1.connectedComponentMk (Quot.out e).1 := fun e he v hv => by
    have hout := Sym2.mk_fst_out_snd_out e
    have hadj : G1.Adj (Quot.out e).1 (Quot.out e).2 :=
      ⟨fun h => (C.isMatching s).1 e he (hout ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl),
       s, Nat.lt_succ_self s.val, hout.symm ▸ he⟩
    exact (Sym2.mem_iff.mp (hout.symm ▸ hv)).elim (congrArg _)
      (fun h => h ▸ (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm)
  have hM_sum : ∑ c1 : G1.ConnectedComponent, ((M_in c1).card : ℝ) = ((C.matching s).card : ℝ) := by
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter (s := C.matching s) (t := Finset.univ)
      (g := fun e => G1.connectedComponentMk (Quot.out e).1)).trans
      (congrArg Finset.card (Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _))
  have hcomp_sum : ∑ c1 : G1.ConnectedComponent,
      ∑ c0 ∈ subComps c1, a0 c0 * Real.logb 2 (a0 c0) = compEntropy G0 :=
    (compEntropy_eq G0).symm ▸ Finset.sum_fiberwise_of_maps_to (g := mapC)
      (fun _ _ => Finset.mem_univ _) _
  have hlocal : ∀ c1 : G1.ConnectedComponent,
      (∑ c0 ∈ subComps c1, a0 c0 * Real.logb 2 (a0 c0)) + 2 * ((M_in c1).card : ℝ) ≤
      ((compFinset G1 c1).card : ℝ) * Real.logb 2 ((compFinset G1 c1).card : ℝ) := fun c1 => by
    have hbiU : (subComps c1).biUnion (compFinset G0) = compFinset G1 c1 := by
      ext v
      simp only [Finset.mem_biUnion, subComps, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_compFinset]
      exact ⟨fun ⟨_, hc0, hv⟩ => (SimpleGraph.ConnectedComponent.map_mk _ _).symm.trans
        ((congrArg mapC hv).trans hc0), fun hv => ⟨G0.connectedComponentMk v, hv, rfl⟩⟩
    have hcard_sum : ∑ c0 ∈ subComps c1, a0 c0 = ((compFinset G1 c1).card : ℝ) := by
      simpa only [a0, Nat.cast_sum] using congrArg (Nat.cast (R := ℝ))
        ((Finset.card_biUnion (compFinset_pairwiseDisjoint G0 _)).symm.trans
          (congrArg Finset.card hbiU))
    have hM_match : IsSym2Matching (M_in c1) := (C.isMatching s).subset _ (Finset.filter_subset _ _)
    have hM_in : ∀ e ∈ M_in c1, ∀ v ∈ e, v ∈ compFinset G1 c1 := fun e he v hv =>
      mem_compFinset.mpr ((hedge_in_comp e (Finset.mem_filter.mp he).1 v hv).trans
        (Finset.mem_filter.mp he).2)
    have hdrop := entropy_drop_ge_two_mul (subComps c1) a0
      (fun _ _ => Nat.cast_nonneg _) (m := ((M_in c1).card : ℝ))
      (hcard_sum.symm ▸ by exact_mod_cast two_mul_card_le_of_isSym2Matching hM_match hM_in)
      fun c0 hc0 => by
        have hnat := card_add_card_le_of_isSym2Matching_not_subset
          (hbiU ▸ Finset.subset_biUnion_of_mem (compFinset G0) hc0) hM_match hM_in
          fun e he hall => e.inductionOn (fun a b he hall =>
            ldcGraph_no_inner_edge C s (Finset.mem_filter.mp he).1
              (SimpleGraph.ConnectedComponent.eq.mp
                ((mem_compFinset.mp (hall a (Sym2.mem_mk_left a b))).trans
                  (mem_compFinset.mp (hall b (Sym2.mem_mk_right a b))).symm))) he hall
        exact hcard_sum.symm ▸ le_sub_iff_add_le.mpr
          (by simpa only [a0, Nat.cast_add] using Nat.cast_le (α := ℝ).mpr hnat)
    exact (add_comm _ _).trans_le (hcard_sum ▸ hdrop)
  rw [compEntropy_eq G1, ← hM_sum, Finset.mul_sum, ← hcomp_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c1 _ => hlocal c1

/-- **Lemma 2.9 of [BrakensiekConlonGuruswamiHeNieSankar2026]** (cf. [DvirShpilka2005]):
over any field `K`, every simple 2-query linear LDC with error `δ > 0`, block length `n ≥ 1`, and
message length `k` satisfies `k ≤ Real.logb 2 n / δ`. -/
theorem messageLength_le_log_div_delta_of_simpleTwoQueryLinearLDC
    {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ : 0 < δ) (C : SimpleTwoQueryLinearLDC K n k δ) :
    (k : ℝ) ≤ Real.logb 2 (n : ℝ) / δ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htelescope : ∀ s : ℕ, s ≤ k → (s : ℝ) * (δ * (n : ℝ)) ≤ compEntropy (ldcGraph C s) := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [compEntropy_zero]
      simp only [Nat.cast_zero, zero_mul, le_refl]
    | succ s ih =>
      intro hs
      have hih := ih (Nat.le_of_succ_le hs)
      have hstep := compEntropy_step_ge C ⟨s, hs⟩
      have hcard := C.card_ge ⟨s, hs⟩
      cast_linarith
  have hfinal := (htelescope k le_rfl).trans (compEntropy_le_mul_logb (ldcGraph C k))
  exact (le_div_iff₀ hδ).mpr (le_of_mul_le_mul_right (by linarith) hnR)

/-! ### Simple 2-query linear LCCs (Section 2.2, Definition 2.8 & Lemma 2.11) -/

/-- **Simple 2-query linear locally correctable code** over a field `K` with error `δ`, block
length `n`, and message length `k` ([BrakensiekConlonGuruswamiHeNieSankar2026, Definition 2.8]):
vectors `v₁, ..., v_n ∈ K^k` spanning `K^k`, together with pairwise edge-disjoint matchings
`M_i` on `Fin n \ {i}` of size at least `δ * n / 2` such that `v_i ∈ span {v_a, v_b}` for every
`{a, b} ∈ M_i`. -/
structure SimpleTwoQueryLinearLCC (K : Type*) [Field K] (n k : ℕ) (δ : ℝ) where
  /-- The `n` vectors `v₁, ..., v_n ∈ K^k`. -/
  vecs : Fin n → (Fin k → K)
  /-- The vectors `v₁, ..., v_n` span `K^k`. -/
  span_all : Submodule.span K (Set.range vecs) = ⊤
  /-- For each coordinate `i ∈ Fin n`, a matching `M_i` on `Fin n \ {i}`. -/
  matching : Fin n → Finset (Sym2 (Fin n))
  /-- Each `M_i` is a valid matching on `Fin n`. -/
  isMatching : ∀ i : Fin n, IsSym2Matching (matching i)
  /-- Each matching `M_i` avoids coordinate `i`. -/
  avoids_self : ∀ i : Fin n, ∀ e ∈ matching i, i ∉ e
  /-- Each matching `M_i` has size at least `δ * n / 2`. -/
  card_ge : ∀ i : Fin n, δ * (n : ℝ) / 2 ≤ ((matching i).card : ℝ)
  /-- Every edge `{a, b} ∈ M_i` satisfies `v_i ∈ span {v_a, v_b}`. -/
  mem_span_pair : ∀ i : Fin n, ∀ a b : Fin n, s(a, b) ∈ matching i →
    vecs i ∈ Submodule.span K ({vecs a, vecs b} : Set (Fin k → K))
  /-- No edge appears in two distinct matchings. -/
  edge_disjoint : ∀ i j : Fin n, i ≠ j → Disjoint (matching i) (matching j)

private noncomputable def lccEdgeCoeffs {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLCC K n k δ) (i : Fin n)
    (e : {e : Sym2 (Fin n) // e ∈ C.matching i}) :
    {p : K × K // p.1 • C.vecs (Quot.out e.val).1 + p.2 • C.vecs (Quot.out e.val).2 = C.vecs i} :=
  have h := Submodule.mem_span_pair.mp
    (C.mem_span_pair i (Quot.out e.val).1 (Quot.out e.val).2
      ((Sym2.mk_fst_out_snd_out e.val).symm ▸ e.property))
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩

/-- The constraint matrix of a simple 2-query linear LCC `C` over any field `K`, with one row per
matching edge `(i, {a, b})` encoding the linear dependence `-v_i + α v_a + β v_b = 0`. -/
noncomputable def lccConstraintMatrix {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLCC K n k δ) :
    Matrix (Σ i : Fin n, {e : Sym2 (Fin n) // e ∈ C.matching i}) (Fin n) K :=
  Matrix.of fun r j =>
    let p := (lccEdgeCoeffs C r.1 r.2).val
    (if j = r.1 then (-1 : K) else 0) +
    (if j = (Quot.out r.2.val).1 then p.1 else 0) +
    (if j = (Quot.out r.2.val).2 then p.2 else 0)

/-- The LCC constraint matrix annihilates the matrix whose rows are the code vectors `C.vecs`. -/
theorem lccConstraintMatrix_mul_vecs_eq_zero {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLCC K n k δ) :
    lccConstraintMatrix C * Matrix.of C.vecs = 0 := by
  ext r t
  simp only [Matrix.mul_apply, Matrix.zero_apply, lccConstraintMatrix, Matrix.of_apply, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hrt := congrFun (lccEdgeCoeffs C r.1 r.2).property t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrt
  rw [← hrt]
  ring

private lemma lccConstraintMatrix_ne_zero_imp {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLCC K n k δ)
    (r : Σ i : Fin n, {e : Sym2 (Fin n) // e ∈ C.matching i}) (j : Fin n)
    (hj : lccConstraintMatrix C r j ≠ 0) : j = r.1 ∨ j ∈ r.2.val := by
  simp only [lccConstraintMatrix, Matrix.of_apply] at hj
  by_cases h1 : j = r.1
  · exact Or.inl h1
  · by_cases h2 : j = (Quot.out r.2.val).1
    · exact Or.inr (Sym2.mk_fst_out_snd_out r.2.val ▸ h2 ▸ Sym2.mem_mk_left _ _)
    · by_cases h3 : j = (Quot.out r.2.val).2
      · exact Or.inr (Sym2.mk_fst_out_snd_out r.2.val ▸ h3 ▸ Sym2.mem_mk_right _ _)
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero, ne_eq,
          not_true_eq_false] at hj

/-- If every matching of a simple 2-query linear LCC `C` has cardinality at least `d`, then
`lccConstraintMatrix C` is a `(3, d, 3)`-design matrix over `K`. -/
theorem isDesignMatrix_lccConstraintMatrix {K : Type*} [Field K] {n k d : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLCC K n k δ) (hd : ∀ i : Fin n, d ≤ (C.matching i).card) :
    IsDesignMatrix (lccConstraintMatrix C) 3 d 3 := by
  classical
  let A := lccConstraintMatrix C
  have hRext {r₁ r₂ : Σ i : Fin n, {e : Sym2 (Fin n) // e ∈ C.matching i}}
      (h1 : r₁.1 = r₂.1) (h2 : r₁.2.val = r₂.2.val) : r₁ = r₂ :=
    Sigma.ext h1 ((Subtype.heq_iff_coe_eq fun _ => by rw [h1]).mpr h2)
  refine ⟨fun r => ?_, fun i => ?_, fun i₁ i₂ hne => ?_⟩
  · have hsub : rowSupport A r ⊆ {r.1, (Quot.out r.2.val).1, (Quot.out r.2.val).2} := fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact (lccConstraintMatrix_ne_zero_imp C r j ((mem_rowSupport A r j).mp hj)).imp_right
        fun h2 => Sym2.mem_iff.mp ((Sym2.mk_fst_out_snd_out r.2.val).symm ▸ h2)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
  · let f : {e : Sym2 (Fin n) // e ∈ C.matching i} ↪ colSupport A i :=
      ⟨fun e => ⟨⟨i, e⟩, (mem_colSupport A i ⟨i, e⟩).mpr (by
          have hnot1 : i ≠ (Quot.out e.val).1 := fun h => C.avoids_self i e.val e.property
            (Sym2.mk_fst_out_snd_out e.val ▸ h ▸ Sym2.mem_mk_left _ _)
          have hnot2 : i ≠ (Quot.out e.val).2 := fun h => C.avoids_self i e.val e.property
            (Sym2.mk_fst_out_snd_out e.val ▸ h ▸ Sym2.mem_mk_right _ _)
          simp only [A, lccConstraintMatrix, Matrix.of_apply, ↓reduceIte, ite_eq_right hnot1,
            ite_eq_right hnot2, add_zero, neg_ne_zero]
          exact one_ne_zero)⟩,
       fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2⟩
    exact (hd i).trans (Fintype.card_coe _ ▸ Fintype.card_coe _ ▸
      Fintype.card_le_of_injective f f.injective)
  · let S1 := (colInterSupport A i₁ i₂).filter fun r => r.1 = i₁
    let S2 := (colInterSupport A i₁ i₂).filter fun r => r.1 = i₂
    let S3 := (colInterSupport A i₁ i₂).filter fun r => r.1 ≠ i₁ ∧ r.1 ≠ i₂
    have hScov : colInterSupport A i₁ i₂ ⊆ S1 ∪ (S2 ∪ S3) := fun r hr => by
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
      tauto
    have hS_head : ∀ a b : Fin n, a ≠ b →
        ((colInterSupport A a b).filter fun r => r.1 = a).card ≤ 1 := fun a b hab =>
      Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => by
        rcases Finset.mem_filter.mp hr₁ with ⟨h1S, h1a⟩
        rcases Finset.mem_filter.mp hr₂ with ⟨h2S, h2a⟩
        have hb (r : Σ i : Fin n, {e : Sym2 (Fin n) // e ∈ C.matching i})
            (hr : r ∈ colInterSupport A a b) (hra : r.1 = a) : b ∈ r.2.val :=
          (lccConstraintMatrix_ne_zero_imp C r b ((mem_colInterSupport A a b r).mp hr).2)
            |>.resolve_left fun h => hab (hra.symm.trans h.symm)
        have heq : r₁.2.val = r₂.2.val := by_contra fun hne_e =>
          (C.isMatching a).2 r₁.2.val (h1a ▸ r₁.2.property)
            r₂.2.val (h2a ▸ r₂.2.property) hne_e b ⟨hb r₁ h1S h1a, hb r₂ h2S h2a⟩
        exact hRext (h1a.trans h2a.symm) heq
    have hS3_le : S3.card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => by
      have hpair : ∀ r ∈ S3, r.2.val = s(i₁, i₂) := fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨hrS, hne1, hne2⟩
        rcases (mem_colInterSupport A i₁ i₂ r).mp hrS with ⟨hc1, hc2⟩
        exact (Sym2.mem_and_mem_iff hne).mp
          ⟨(lccConstraintMatrix_ne_zero_imp C r i₁ hc1).resolve_left hne1.symm,
           (lccConstraintMatrix_ne_zero_imp C r i₂ hc2).resolve_left hne2.symm⟩
      have he1 := hpair r₁ hr₁
      have he2 := hpair r₂ hr₂
      have hj : r₁.1 = r₂.1 := by_contra fun hne_j =>
        Finset.disjoint_left.mp (C.edge_disjoint r₁.1 r₂.1 hne_j)
          (he1 ▸ r₁.2.property) (he2 ▸ r₂.2.property)
      exact hRext hj (he1.trans he2.symm)
    have hS2_le : S2.card ≤ 1 := by
      simpa only [S2, colInterSupport_comm A i₁ i₂] using hS_head i₂ i₁ hne.symm
    finset_card [hScov, hS_head i₁ i₂ hne, hS2_le, hS3_le]

/-- **Lemma 2.11 of [BrakensiekConlonGuruswamiHeNieSankar2026]**: over `ℝ`, every simple 2-query
linear LCC with error `δ > 0`, block length `n`, and message length `k` satisfies `k ≤ 36 / δ`. -/
theorem messageLength_le_of_simpleTwoQueryLinearLCC_real {n k : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (C : SimpleTwoQueryLinearLCC ℝ n k δ) :
    (k : ℝ) ≤ 36 / δ := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · have hfin : Module.finrank ℝ (Fin k → ℝ) = 0 := by
      rw [← finrank_top ℝ (Fin k → ℝ), ← C.span_all, Set.range_eq_empty, Submodule.span_empty,
        finrank_bot]
    rw [Module.finrank_fin_fun] at hfin
    rw [hfin, Nat.cast_zero]
    positivity
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hne_n : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp (by rwa [Finset.card_univ, Fintype.card_fin])
  let d : ℕ := Finset.univ.inf' hne_n fun i : Fin n => (C.matching i).card
  have hd_ge_delta : δ * (n : ℝ) / 2 ≤ (d : ℝ) := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne_n fun i : Fin n => (C.matching i).card
    rw [show d = (C.matching i₀).card from hi₀]
    exact C.card_ge i₀
  have hd_pos : 1 ≤ d := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hd_ge_delta)
  have hrankA := rank_ge_of_isDesignMatrix_three_three (lccConstraintMatrix C) hd_pos
    (isDesignMatrix_lccConstraintMatrix C fun i =>
      Finset.inf'_le (fun j => (C.matching j).card) (Finset.mem_univ i))
  rw [Fintype.card_fin] at hrankA
  have hBrank : (Matrix.of C.vecs).rank = k := by
    rw [← Matrix.finrank_span_range_row, show Set.range (Matrix.of C.vecs).row = Set.range C.vecs
      from rfl, C.span_all, finrank_top, Module.finrank_fin_fun]
  have hrank_sum := Matrix.rank_add_rank_le_card_of_mul_eq_zero
    (lccConstraintMatrix_mul_vecs_eq_zero C)
  rw [Fintype.card_fin, hBrank] at hrank_sum
  have hk_le_sub : (k : ℝ) ≤ (n : ℝ) - ((lccConstraintMatrix C).rank : ℝ) := by
    cast_linarith [hrank_sum]
  have hdiv_le : 18 * (n : ℝ) / (d : ℝ) ≤ 36 / δ := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hd_ge_delta).trans_eq ?_
    field_simp [hδ.ne', hnR.ne']
    ring
  linarith

/-! ### Non-vacuity and tightness witnesses -/

private example (K : Type*) [Field K] :
    ∃ _ : SimpleTwoQueryLinearLDC K 4 2 1,
      ((2 : ℕ) : ℝ) ≤ Real.logb 2 ((4 : ℕ) : ℝ) / 1 ∧ Real.logb 2 ((4 : ℕ) : ℝ) / 1 = 2 := by
  let C : SimpleTwoQueryLinearLDC K 4 2 1 :=
    { hk_le := by decide
      vecs := fun x j =>
        match x.val, j.val with
        | 0, 0 => 1
        | 1, 1 => 1
        | 3, _ => 1
        | _, _ => 0
      span_first := by
        rw [eq_top_iff]
        intro w _
        have hw : w = w 0 • (fun j : Fin 2 => if j.val = 0 then (1 : K) else 0) +
            w 1 • (fun j : Fin 2 => if j.val = 1 then (1 : K) else 0) := by
          ext j
          fin_cases j <;> simp
        rw [hw]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ (w 0) (Submodule.subset_span ⟨0, funext fun j => by
            fin_cases j <;> rfl⟩))
          (Submodule.smul_mem _ (w 1) (Submodule.subset_span ⟨1, funext fun j => by
            fin_cases j <;> rfl⟩))
      matching := fun i => if i.val = 0 then {s(0, 2), s(3, 1)} else {s(1, 2), s(3, 0)}
      isMatching := fun i => by
        fin_cases i <;>
        · refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v hv => ?_⟩
          · simp only [↓reduceIte, one_ne_zero, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> decide
          · simp only [↓reduceIte, one_ne_zero, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
            rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
            all_goals first | exact hne rfl | (fin_cases v <;> simp_all)
      card_ge := fun i => by
        fin_cases i
        · simp only [↓reduceIte, Finset.card_pair (by decide : s((0 : Fin 4), 2) ≠ s(3, 1))]
          norm_num
        · simp only [one_ne_zero, ↓reduceIte,
            Finset.card_pair (by decide : s((1 : Fin 4), 2) ≠ s(3, 0))]
          norm_num
      diff_mem := fun i a b hab => by
        fin_cases i <;>
        · simp only [↓reduceIte, one_ne_zero, Finset.mem_insert, Finset.mem_singleton,
            Sym2.eq_iff] at hab
          rcases hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨1, one_ne_zero, funext fun j => by fin_cases j <;> simp⟩
          · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, funext fun j => by fin_cases j <;> simp⟩
          · exact ⟨1, one_ne_zero, funext fun j => by fin_cases j <;> simp⟩
          · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, funext fun j => by fin_cases j <;> simp⟩ }
  refine ⟨C, messageLength_le_log_div_delta_of_simpleTwoQueryLinearLDC
    (by norm_num) (by norm_num) C, ?_⟩
  rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

private example :
    ∃ _ : SimpleTwoQueryLinearLCC ℝ 5 2 (2 / 5), ((2 : ℕ) : ℝ) ≤ 36 / (2 / 5 : ℝ) := by
  let C : SimpleTwoQueryLinearLCC ℝ 5 2 (2 / 5) :=
    { vecs := fun i j => if j.val = 0 then 1 else (i.val : ℝ)
      span_all := by
        rw [eq_top_iff]
        intro w _
        have hw : w = (w 0 - w 1) • (fun j : Fin 2 => if j.val = 0 then (1 : ℝ) else 0) +
            w 1 • (fun j : Fin 2 => if j.val = 0 then (1 : ℝ) else 1) := by
          ext j
          fin_cases j <;> simp
        rw [hw]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by
            ext j
            fin_cases j <;> simp⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by
            ext j
            fin_cases j <;> simp⟩))
      matching := fun i => {s(i + 1, i + 2)}
      isMatching := fun i =>
        ⟨fun e he => by
          rw [Finset.mem_singleton.mp he]
          fin_cases i <;> decide,
         fun e₁ he₁ e₂ he₂ hne => by
          rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂] at hne
          exact absurd rfl hne⟩
      avoids_self := fun i e he => by
        rw [Finset.mem_singleton.mp he]
        fin_cases i <;> decide
      card_ge := fun _ => by
        rw [Finset.card_singleton]
        norm_num
      mem_span_pair := fun i a b hab => by
        have heq : s(a, b) = s(i + 1, i + 2) := Finset.mem_singleton.mp hab
        have hne : a ≠ b := fun h => by
          subst h
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact absurd (h1.symm.trans h2) (by fin_cases i <;> decide)
        have hdiff : ((b.val : ℝ) - (a.val : ℝ)) ≠ 0 := fun h0 =>
          hne (Fin.ext (by exact_mod_cast (sub_eq_zero.mp h0).symm))
        rw [Submodule.mem_span_pair]
        refine ⟨((b.val : ℝ) - (i.val : ℝ)) / ((b.val : ℝ) - (a.val : ℝ)),
          ((i.val : ℝ) - (a.val : ℝ)) / ((b.val : ℝ) - (a.val : ℝ)), ?_⟩
        ext j
        fin_cases j
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, mul_one]
          field_simp [hdiff]
          ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_ne_zero, ↓reduceIte]
          field_simp [hdiff]
          ring
      edge_disjoint := fun i j hij => by
        rw [Finset.disjoint_singleton]
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide }
  exact ⟨C, messageLength_le_of_simpleTwoQueryLinearLCC_real (by norm_num) C⟩

end Cslib.Code.TwoQueryLinearLDC
