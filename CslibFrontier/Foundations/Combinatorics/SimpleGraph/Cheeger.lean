/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import CslibFrontier.Probability.MarkovChain.Conductance
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized graph Laplacian and discrete Cheeger inequalities

For a finite simple graph `G : SimpleGraph V` (not necessarily regular), this module formalizes
Fan Chung's normalized Laplacian `𝓛_G = T^{-1/2} L T^{-1/2}`, vertex-set volume `vol(S)`,
conductance (Cheeger constant) `h_G`, spectral gap `λ_G = λ_1`, explicit sweep-cut rounding, and
both the general-degree normalized Cheeger inequality ([Chung1997], Chapters 1–2) and the
combinatorial-Laplacian Cheeger inequality ([Chung1997], §2.5; [AlonMilman1985]):

1. **Normalized Laplacian and Rayleigh quotient** ([Chung1997], §1.2, pp. 2–5):
   * `SimpleGraph.degInvSqrtMatrix` (`T^{-1/2}`, with convention `T^{-1}(v, v) = 0` at isolated
     vertices `d_v = 0`) and `SimpleGraph.normLapMatrix` (`𝓛_G = T^{-1/2} L T^{-1/2}`), proved
     symmetric and positive semidefinite with kernel vector `v ↦ √(d_v)` and quadratic form
     `f ⬝ᵥ (L *ᵥ f) = (1 / 2) ∑_{u, v : G.Adj u v} (f u - f v)²`.
   * `SimpleGraph.normSpectralGap` (`λ_G`, [Chung1997], Eq. (1.2), p. 4): infimum of
     `SimpleGraph.normRayleigh` over `f : V → ℝ` with `∑ v, f v * d_v = 0` and
     `0 < ∑ v, f v ^ 2 * d_v` (`0` on edgeless graphs `G = ⊥`; equal to the second eigenvalue
     `λ_1` of `SimpleGraph.normLapMatrix` when `G` has no isolated vertices, whereas isolated
     vertices contribute extra `0` eigenvalues to `normLapMatrix` while `normRayleigh` ignores
     `d_v = 0` coordinates), satisfying `0 ≤ λ_G ≤ 2`, `λ_{K_n} = n / (n - 1)` for `2 ≤ n`
     (Example 1.1, p. 6), and `λ_G ≤ 1` when two positive-degree vertices are nonadjacent
     (Lemma 1.7(iii), p. 7).
2. **Conductance, sweep-cut rounding, and normalized Cheeger inequality** ([Chung1997], §§2.2–2.3,
   pp. 24–28):
   * `SimpleGraph.vol`, `SimpleGraph.totalVol`, `SimpleGraph.setConductance` (`h_G(S)` in Eq. (2.1),
     p. 24), and `SimpleGraph.conductance` (`h_G` in Eq. (2.2), p. 24).
   * **Upper bound** (`SimpleGraph.normSpectralGap_le_two_mul_conductance`, Lemma 2.1, p. 25):
     `λ_G ≤ 2 h_G`.
   * **Sweep-cut rounding** (`SimpleGraph.exists_sweep_cut_le`, proof of Theorems 2.2–2.3,
     pp. 26–28): for every `f` with `∑ v, f v * d_v = 0` and `0 < ∑ v, f v ^ 2 * d_v`, there is an
     explicit threshold cut `S` (`0 < vol S ≤ vol(G) / 2`) satisfying
     `1 - √(1 - h_G(S)²) ≤ R_G(f)` and `h_G(S) ≤ √(2 R_G(f))`.
   * **Lower bounds** (`SimpleGraph.one_sub_sqrt_one_sub_conductance_sq_le_normSpectralGap`,
     Theorem 2.3, p. 27; `SimpleGraph.conductance_sq_div_two_le_normSpectralGap` and
     `SimpleGraph.conductance_sq_div_two_lt_normSpectralGap`, Theorem 2.2, p. 26):
     `h_G² / 2 ≤ 1 - √(1 - h_G²) ≤ λ_G`, with strict inequality `h_G² / 2 < λ_G` whenever
     `0 < h_G` (in particular for every connected graph on at least two vertices).
3. **Combinatorial Laplacian / Fiedler algebraic connectivity** ([Chung1997], §2.5, pp. 34–35;
   [AlonMilman1985]):
   * `SimpleGraph.isoperimetricNum` (`h'_G`) and `SimpleGraph.algConnectivity` (`λ'_1`), with
     `λ'_1 ≤ 2 h'_G` (`algConnectivity_le_two_mul_isoperimetricNum`), explicit cardinality
     sweep-cut rounding (`exists_card_sweep_cut_le`), and `(h'_G)² ≤ 2 Δ λ'_1`
     (`isoperimetricNum_sq_le_two_mul_maxDegree_mul_algConnectivity`).

For port-labeled `d`-regular multigraphs (`Cslib.RotationMap`), see
`CslibFrontier.Foundations.Combinatorics.Expander.Cheeger`.

## Main definitions

* `SimpleGraph.vol`, `SimpleGraph.totalVol`: degree-sum volume of a vertex set and of the graph.
* `SimpleGraph.setConductance`, `SimpleGraph.conductance`: cut conductance `h_G(S)` and Cheeger
  constant `h_G`.
* `SimpleGraph.degInvSqrtMatrix`, `SimpleGraph.normLapMatrix`: inverse-square-root degree matrix
  `T^{-1/2}` and normalized Laplacian `𝓛_G = T^{-1/2} L T^{-1/2}`.
* `SimpleGraph.normRayleigh`, `SimpleGraph.normSpectralGap`: normalized Rayleigh quotient and
  spectral gap `λ_G = λ_1`.
* `SimpleGraph.isoperimetricNum`, `SimpleGraph.algConnectivity`: vertex-cardinality isoperimetric
  number `h'_G` and combinatorial-Laplacian algebraic connectivity `λ'_1`.

## Main results

* `SimpleGraph.normLapMatrix_apply`, `SimpleGraph.isSymm_normLapMatrix`,
  `SimpleGraph.posSemidef_normLapMatrix`, `SimpleGraph.normLapMatrix_mulVec_sqrt_degree`:
  matrix properties of `𝓛_G`.
* `SimpleGraph.normSpectralGap_top`, `SimpleGraph.normSpectralGap_le_two`,
  `SimpleGraph.normSpectralGap_le_one_of_ne_top`: exact `K_n` value and general upper bounds.
* `SimpleGraph.normSpectralGap_le_two_mul_conductance`: easy half `λ_G ≤ 2 h_G`
  ([Chung1997], Lemma 2.1).
* `SimpleGraph.exists_sweep_cut_le`: explicit threshold sweep-cut rounding for any vector
  orthogonal to degrees.
* `SimpleGraph.one_sub_sqrt_one_sub_conductance_sq_le_normSpectralGap`: strengthened Cheeger lower
  bound `1 - √(1 - h_G²) ≤ λ_G` ([Chung1997], Theorem 2.3).
* `SimpleGraph.conductance_sq_div_two_le_normSpectralGap`,
  `SimpleGraph.conductance_sq_div_two_lt_normSpectralGap`,
  `SimpleGraph.conductance_sq_div_two_lt_normSpectralGap_of_connected`: Cheeger lower bound
  `h_G² / 2 ≤ λ_G` and strict inequality `h_G² / 2 < λ_G` ([Chung1997], Theorem 2.2).
* `SimpleGraph.algConnectivity_le_two_mul_isoperimetricNum`,
  `SimpleGraph.exists_card_sweep_cut_le`,
  `SimpleGraph.isoperimetricNum_sq_le_two_mul_maxDegree_mul_algConnectivity`,
  `SimpleGraph.isoperimetricNum_sq_div_two_mul_maxDegree_le_algConnectivity`: combinatorial
  Laplacian Cheeger inequality ([Chung1997], §2.5; [AlonMilman1985]).
* `SimpleGraph.IsRegularOfDegree.conductance_eq`,
  `SimpleGraph.IsRegularOfDegree.normSpectralGap_eq`: specialization to `d`-regular graphs.

## References

* [F. R. K. Chung, *Spectral Graph Theory*][Chung1997], Chapters 1–2.
* [N. Alon and V. D. Milman, *λ₁, Isoperimetric Inequalities for Graphs, and
  Superconcentrators*][AlonMilman1985].
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Interedge summation helpers -/

section InteredgeSums

omit [Fintype V] in
private theorem card_interedges_comm' (s t : Finset V) :
    #(G.interedges s t) = #(G.interedges t s) :=
  card_bij (fun e _ => e.swap) (fun _ he => G.swap_mem_interedges_iff.2 he)
    (fun _ _ _ _ h => Prod.swap_injective h)
    (fun e he => ⟨e.swap, G.swap_mem_interedges_iff.2 he, e.swap_swap⟩)

private theorem sum_interedges_univ_eq (h : V → V → ℝ) :
    (∑ e ∈ G.interedges univ univ, h e.1 e.2) =
      ∑ u : V, ∑ v : V, if G.Adj u v then h u v else 0 := by
  rw [SimpleGraph.interedges, Rel.interedges, sum_filter, sum_product]

private theorem sum_interedges_univ_fst (g : V → ℝ) :
    (∑ e ∈ G.interedges univ univ, g e.1) = ∑ u : V, g u * G.degree u := by
  rw [sum_interedges_univ_eq G (fun u _ => g u)]
  refine sum_congr rfl fun u _ => ?_
  rw [G.degree_eq_sum_if_adj (R := ℝ) u, mul_sum]
  exact sum_congr rfl fun v _ => by split_ifs <;> ring

private theorem sum_interedges_univ_snd (g : V → ℝ) :
    (∑ e ∈ G.interedges univ univ, g e.2) = ∑ v : V, g v * G.degree v := by
  rw [← sum_interedges_univ_fst G]
  exact sum_bij (fun e _ => e.swap) (fun _ he => G.swap_mem_interedges_iff.2 he)
    (fun _ _ _ _ h => Prod.swap_injective h)
    (fun e he => ⟨e.swap, G.swap_mem_interedges_iff.2 he, e.swap_swap⟩) fun _ _ => rfl

omit [Fintype V] in
private theorem sum_adjWeight_interedges (A B : Finset V) :
    ∑ u ∈ A, ∑ v ∈ B, (if G.Adj u v then (1 : ℝ) else 0) = #(G.interedges A B) := by
  rw [SimpleGraph.interedges, Rel.interedges, card_filter, Nat.cast_sum, sum_product]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> simp

end InteredgeSums

/-! ### Volume and conductance (`h_G`) -/

section Conductance

/-- **Volume** `vol(S)` of a vertex subset `S ⊆ V` ([Chung1997], §2.2, p. 24): sum of the degrees
of the vertices in `S`. -/
@[expose]
def vol (S : Finset V) : ℕ := ∑ v ∈ S, G.degree v

/-- **Total volume** `vol(G) = ∑_{v ∈ V} d_v` ([Chung1997], §1.2, p. 5). -/
@[expose]
def totalVol : ℕ := G.vol univ

@[simp]
theorem vol_empty : G.vol ∅ = 0 := sum_empty

@[simp]
theorem vol_singleton (v : V) : G.vol {v} = G.degree v := sum_singleton _ _

theorem vol_mono {S T : Finset V} (hST : S ⊆ T) : G.vol S ≤ G.vol T :=
  sum_le_sum_of_subset hST

theorem totalVol_eq_two_mul_card_edgeFinset : G.totalVol = 2 * #G.edgeFinset := by
  classical
  exact G.sum_degrees_eq_twice_card_edges

@[simp]
theorem totalVol_eq_zero_iff : G.totalVol = 0 ↔ G = ⊥ := by
  classical
  rw [G.totalVol_eq_two_mul_card_edgeFinset, Nat.mul_eq_zero, or_iff_right (by omega),
    card_eq_zero, edgeFinset_eq_empty]

theorem IsRegularOfDegree.vol_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (S : Finset V) :
    G.vol S = d * #S := by
  simp only [vol, hd.degree_eq, sum_const, smul_eq_mul, Nat.mul_comm]

private theorem degree_pos_of_adj {u v : V} (h : G.Adj u v) : 0 < G.degree u :=
  (G.degree_pos_iff_exists_adj u).2 ⟨v, h⟩

private theorem degree_eq_zero_of_eq_bot (hbot : G = ⊥) (v : V) : G.degree v = 0 :=
  Nat.eq_zero_of_not_pos ((G.degree_pos_iff_exists_adj v).not.2 fun ⟨_, hw⟩ => by
    rw [hbot] at hw; exact hw)

variable [DecidableEq V]

theorem vol_add_vol_compl (S : Finset V) : G.vol S + G.vol Sᶜ = G.totalVol :=
  sum_add_sum_compl S _

omit [DecidableEq V] in
/-- In any loopless simple graph, every vertex `u` satisfies `2 * d_u ≤ vol(G)`, since each of the
`d_u` neighbors of `u` lies outside `{u}` and has degree at least `1`. -/
theorem two_mul_degree_le_totalVol (u : V) : 2 * G.degree u ≤ G.totalVol := by
  classical
  have hsub : G.neighborFinset u ⊆ ({u} : Finset V)ᶜ := fun w hw =>
    mem_compl.2 (mem_singleton.not.2 (G.ne_of_adj ((G.mem_neighborFinset u w).1 hw)).symm)
  have hdeg : G.degree u ≤ G.vol ({u} : Finset V)ᶜ :=
    (show G.degree u = ∑ _w ∈ G.neighborFinset u, 1 by simp).trans_le
      ((sum_le_sum fun w hw => G.degree_pos_of_adj ((G.mem_neighborFinset u w).1 hw).symm).trans
        (G.vol_mono hsub))
  have := G.vol_add_vol_compl {u}
  rw [vol_singleton] at this
  omega

/-- Every edge in `G.interedges S Sᶜ` starts in `S`, so `#(G.interedges S Sᶜ) ≤ vol(S)`. -/
theorem card_interedges_compl_le_vol (S : Finset V) : #(G.interedges S Sᶜ) ≤ G.vol S := by
  let f (u : V) : V ↪ V × V := ⟨(u, ·), fun _ _ h => (Prod.mk.inj h).2⟩
  have hsub : G.interedges S Sᶜ ⊆ S.biUnion fun u => (G.neighborFinset u).map (f u) := by
    rintro ⟨u, v⟩ he
    obtain ⟨hu, _, hadj⟩ := G.mem_interedges_iff.1 he
    exact mem_biUnion.2 ⟨u, hu, mem_map.2 ⟨v, (G.mem_neighborFinset u v).2 hadj, rfl⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans_eq (by
    simp only [card_map, card_neighborFinset_eq_degree, vol]))

/-- **Set conductance** `h_G(S) = |E(S, Sᶜ)| / min(vol S, vol Sᶜ)` ([Chung1997], §2.2, Eq. (2.1),
p. 24). -/
noncomputable def setConductance (S : Finset V) : ℝ :=
  (#(G.interedges S Sᶜ) : ℝ) / (min (G.vol S) (G.vol Sᶜ) : ℕ)

theorem setConductance_def (S : Finset V) :
    G.setConductance S = (#(G.interedges S Sᶜ) : ℝ) / (min (G.vol S) (G.vol Sᶜ) : ℕ) := by
  rfl

@[simp]
theorem setConductance_compl (S : Finset V) : G.setConductance Sᶜ = G.setConductance S := by
  simp only [setConductance, compl_compl, card_interedges_comm' G Sᶜ S, min_comm]

theorem setConductance_eq_of_two_mul_vol_le {S : Finset V} (hS : 2 * G.vol S ≤ G.totalVol) :
    G.setConductance S = (#(G.interedges S Sᶜ) : ℝ) / G.vol S := by
  have hcompl := G.vol_add_vol_compl S
  rw [setConductance, min_eq_left (by omega)]

/-- **Cheeger constant (conductance)** `h_G` ([Chung1997], §2.2, Eq. (2.2), p. 24): infimum of
`|E(S, Sᶜ)| / vol(S)` over vertex subsets `S` with `0 < vol(S)` and `2 * vol(S) ≤ vol(G)` (`0` on
edgeless graphs `G = ⊥`). Equivalent to `inf_{0 < min(vol S, vol Sᶜ)} h_G(S)` via
`conductance_eq_iInf_setConductance`. -/
noncomputable def conductance : ℝ :=
  ⨅ S : {S : Finset V // 0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol},
    (#(G.interedges S.val S.valᶜ) : ℝ) / G.vol S.val

theorem conductance_def :
    G.conductance =
      ⨅ S : {S : Finset V // 0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol},
        (#(G.interedges S.val S.valᶜ) : ℝ) / G.vol S.val := by
  rfl

theorem conductance_nonneg : 0 ≤ G.conductance := by
  exact Real.iInf_nonneg fun _ => by positivity

theorem conductance_eq_zero_of_eq_bot (hbot : G = ⊥) : G.conductance = 0 := by
  have hempty : IsEmpty {S : Finset V // 0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol} :=
    ⟨fun ⟨S, hpos, _⟩ => by
      simp only [vol, degree_eq_zero_of_eq_bot G hbot, sum_const_zero, lt_irrefl] at hpos⟩
  exact Real.iInf_of_isEmpty _

@[simp]
theorem conductance_bot : (⊥ : SimpleGraph V).conductance = 0 :=
  (⊥ : SimpleGraph V).conductance_eq_zero_of_eq_bot rfl

private theorem ciInf_le_of_nonneg {ι : Sort*} (f : ι → ℝ) (i : ι) (hf : ∀ j, 0 ≤ f j) :
    (⨅ j, f j) ≤ f i :=
  ciInf_le ⟨0, Set.forall_mem_range.2 hf⟩ i

theorem conductance_mul_vol_le {S : Finset V} (hS : 2 * G.vol S ≤ G.totalVol) :
    G.conductance * G.vol S ≤ #(G.interedges S Sᶜ) := by
  rcases Nat.eq_zero_or_pos (G.vol S) with h0 | hpos
  · simp [h0]
  · rw [← le_div_iff₀ (Nat.cast_pos.2 hpos), conductance]
    exact ciInf_le_of_nonneg
      (fun T : {T : Finset V // 0 < G.vol T ∧ 2 * G.vol T ≤ G.totalVol} =>
        (#(G.interedges T.val T.valᶜ) : ℝ) / G.vol T.val)
      ⟨S, hpos, hS⟩ fun _ => by positivity

theorem conductance_le_setConductance {S : Finset V} (hpos : 0 < min (G.vol S) (G.vol Sᶜ)) :
    G.conductance ≤ G.setConductance S := by
  have key (T : Finset V) (hT : 0 < G.vol T) (h2 : 2 * G.vol T ≤ G.totalVol) :
      G.conductance ≤ G.setConductance T := by
    rw [G.setConductance_eq_of_two_mul_vol_le h2, le_div_iff₀ (Nat.cast_pos.2 hT)]
    exact G.conductance_mul_vol_le h2
  have := G.vol_add_vol_compl S
  rcases le_total (G.vol S) (G.vol Sᶜ) with hle | hle
  · exact key S (by omega) (by omega)
  · exact (G.setConductance_compl S).symm ▸ key Sᶜ (by omega) (by omega)

omit [DecidableEq V] in
private theorem nonempty_validCut_of_ne_bot (hG : G ≠ ⊥) :
    Nonempty {S : Finset V // 0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol} := by
  classical
  obtain ⟨e, he⟩ := edgeFinset_nonempty.2 hG
  induction e using Sym2.ind with | _ u w =>
  exact ⟨⟨{u}, by simpa only [vol_singleton] using G.degree_pos_of_adj (mem_edgeFinset.1 he),
    by simpa only [vol_singleton] using G.two_mul_degree_le_totalVol u⟩⟩

/-- Equivalence with [Chung1997], Eq. (2.2): `h_G = ⨅_{0 < min(vol S, vol Sᶜ)} h_G(S)`. -/
theorem conductance_eq_iInf_setConductance :
    G.conductance =
      ⨅ S : {S : Finset V // 0 < min (G.vol S) (G.vol Sᶜ)}, G.setConductance S.val := by
  by_cases hbot : G = ⊥
  · have : IsEmpty {S : Finset V // 0 < min (G.vol S) (G.vol Sᶜ)} :=
      ⟨fun ⟨S, hpos⟩ => by
        simp only [vol, degree_eq_zero_of_eq_bot G hbot, sum_const_zero, min_self,
          lt_irrefl] at hpos⟩
    rw [G.conductance_eq_zero_of_eq_bot hbot, Real.iInf_of_isEmpty]
  · obtain ⟨⟨S₀, hS₀_pos, hS₀_2⟩⟩ := nonempty_validCut_of_ne_bot G hbot
    have : Nonempty {S : Finset V // 0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol} :=
      ⟨⟨S₀, hS₀_pos, hS₀_2⟩⟩
    have : Nonempty {S : Finset V // 0 < min (G.vol S) (G.vol Sᶜ)} :=
      ⟨⟨S₀, by have := G.vol_add_vol_compl S₀; omega⟩⟩
    refine le_antisymm (le_ciInf fun S => G.conductance_le_setConductance S.property)
      (le_ciInf fun ⟨S, hpos, h2⟩ => ?_)
    have hmin_pos : 0 < min (G.vol S) (G.vol Sᶜ) := by have := G.vol_add_vol_compl S; omega
    exact (ciInf_le_of_nonneg
      (fun T : {T : Finset V // 0 < min (G.vol T) (G.vol Tᶜ)} => G.setConductance T.val)
      ⟨S, hmin_pos⟩ fun _ => by unfold setConductance; positivity).trans_eq
      (G.setConductance_eq_of_two_mul_vol_le h2)

theorem le_conductance_iff (hG : G ≠ ⊥) {c : ℝ} :
    c ≤ G.conductance ↔
      ∀ S : Finset V, 0 < G.vol S → 2 * G.vol S ≤ G.totalVol →
        c * G.vol S ≤ #(G.interedges S Sᶜ) := by
  have := nonempty_validCut_of_ne_bot G hG
  exact ⟨fun h S _ h2 =>
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans (G.conductance_mul_vol_le h2),
    fun h => le_ciInf fun ⟨S, hpos, h2⟩ => (le_div_iff₀ (Nat.cast_pos.2 hpos)).2 (h S hpos h2)⟩

/-- For every finite simple graph, `h_G ≤ 1` (witnessed by a singleton positive-degree vertex when
`G ≠ ⊥`). -/
theorem conductance_le_one : G.conductance ≤ 1 := by
  by_cases hbot : G = ⊥
  · simp [G.conductance_eq_zero_of_eq_bot hbot]
  · obtain ⟨⟨S, hS_pos, hS_2⟩⟩ := nonempty_validCut_of_ne_bot G hbot
    have hreal : (#(G.interedges S Sᶜ) : ℝ) ≤ G.vol S := mod_cast G.card_interedges_compl_le_vol S
    exact le_of_mul_le_mul_right (((G.conductance_mul_vol_le hS_2).trans hreal).trans_eq
      (one_mul _).symm) (Nat.cast_pos.2 hS_pos)

/-- For any connected simple graph on at least two vertices, `2 / vol(G) ≤ h_G`
([Chung1997], §2.3, p. 28). -/
theorem two_div_totalVol_le_conductance [Nontrivial V] (hconn : G.Connected) :
    2 / (G.totalVol : ℝ) ≤ G.conductance := by
  have hne_bot : G ≠ ⊥ := fun hbot =>
    (hconn.preconnected.degree_pos_of_nontrivial (Classical.arbitrary V)).ne'
      (G.degree_eq_zero_of_eq_bot hbot _)
  have htot_pos : (0 : ℝ) < G.totalVol :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.totalVol_eq_zero_iff.not.2 hne_bot))
  refine (G.le_conductance_iff hne_bot).2 fun S hpos h2 => ?_
  have hne (T : Finset V) (hT : 0 < G.vol T) : T.Nonempty :=
    T.nonempty_of_ne_empty fun h => by simp [h] at hT
  obtain ⟨u, huS⟩ := hne S hpos
  obtain ⟨w, hwS⟩ := hne Sᶜ (by have := G.vol_add_vol_compl S; omega)
  obtain ⟨p⟩ := hconn u w
  obtain ⟨d, -, hdS, hdS'⟩ := p.exists_boundary_dart (S : Set V) huS (mem_compl.1 hwS)
  have hmem : (d.fst, d.snd) ∈ G.interedges S Sᶜ :=
    G.mk_mem_interedges_iff.2 ⟨hdS, mem_compl.2 hdS', d.adj⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ htot_pos]
  cast_nlinarith [Finset.card_pos.2 ⟨_, hmem⟩]

/-- On at least two vertices with no isolated vertices, `G` is connected iff `0 < h_G`
([Chung1997], §2.2, p. 24). -/
theorem connected_iff_conductance_pos [Nontrivial V] (hiso : ∀ v, 0 < G.degree v) :
    G.Connected ↔ 0 < G.conductance := by
  refine ⟨fun hconn => ?_, fun hpos => ?_⟩
  · obtain ⟨u, _, _⟩ := exists_pair_ne V
    have htot_pos : (0 : ℝ) < G.totalVol :=
      Nat.cast_pos.2 (lt_of_lt_of_le (hiso u) (G.vol_mono (subset_univ {u})))
    exact (div_pos zero_lt_two htot_pos).trans_le (G.two_div_totalVol_le_conductance hconn)
  · obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
    refine G.connected_iff_exists_forall_reachable.2 ⟨u₀, fun w => by_contra fun hnr => ?_⟩
    set S : Finset V := univ.filter (G.Reachable u₀ ·)
    have hvolS : 0 < G.vol S := (hiso u₀).trans_le (G.vol_mono (singleton_subset_iff.2
      (mem_filter.2 ⟨mem_univ u₀, .refl u₀⟩)))
    have hvolSc : 0 < G.vol Sᶜ := (hiso w).trans_le (G.vol_mono (singleton_subset_iff.2
      (mem_compl.2 (by simp [S, hnr]))))
    have hempty_inter : G.interedges S Sᶜ = ∅ := by
      ext ⟨x, y⟩
      simp only [G.mem_interedges_iff, mem_compl, S, mem_filter, mem_univ, true_and,
        notMem_empty, iff_false, not_and]
      exact fun hx hny hxy => hny (hx.trans ⟨Walk.cons hxy .nil⟩)
    have hle := G.conductance_le_setConductance (S := S) (by omega)
    simp only [setConductance, hempty_inter, card_empty, Nat.cast_zero, zero_div] at hle
    linarith

end Conductance

/-! ### Normalized Laplacian `𝓛_G` and normalized spectral gap `λ_G` -/

section NormalizedLaplacian

variable [DecidableEq V]

/-- Inverse-square-root degree matrix `T^{-1/2}` ([Chung1997], §1.2, p. 2), with convention
`T^{-1/2}(v, v) = 0` at isolated vertices `d_v = 0` (since `Real.sqrt 0 = 0` and `0⁻¹ = 0`). -/
noncomputable def degInvSqrtMatrix : Matrix V V ℝ :=
  diagonal fun v => (Real.sqrt (G.degree v))⁻¹

theorem degInvSqrtMatrix_def :
    G.degInvSqrtMatrix = diagonal fun v => (Real.sqrt (G.degree v))⁻¹ := by
  rfl

/-- **Normalized Laplacian matrix** `𝓛_G = T^{-1/2} L T^{-1/2}` ([Chung1997], §1.2, p. 2). -/
noncomputable def normLapMatrix : Matrix V V ℝ :=
  G.degInvSqrtMatrix * G.lapMatrix ℝ * G.degInvSqrtMatrix

theorem normLapMatrix_def :
    G.normLapMatrix = G.degInvSqrtMatrix * G.lapMatrix ℝ * G.degInvSqrtMatrix := by
  rfl

/-- Entrywise formula for `𝓛_G` ([Chung1997], §1.2, p. 2):
`1` on the diagonal when `d_v ≠ 0`, `-1 / √(d_u d_v)` when `G.Adj u v`, and `0` otherwise. -/
theorem normLapMatrix_apply (u v : V) :
    G.normLapMatrix u v =
      if u = v then (if G.degree v = 0 then 0 else 1)
      else if G.Adj u v then -(Real.sqrt (G.degree u * G.degree v))⁻¹
      else 0 := by
  simp only [normLapMatrix, degInvSqrtMatrix, diagonal_mul, mul_diagonal, lapMatrix,
    degMatrix, Matrix.sub_apply, diagonal_apply, adjMatrix_apply]
  rcases eq_or_ne u v with rfl | huv
  · simp only [↓reduceIte, G.loopless.irrefl u, sub_zero]
    rcases Nat.eq_zero_or_pos (G.degree u) with h0 | hpos
    · simp only [h0, ↓reduceIte, Nat.cast_zero, Real.sqrt_zero, _root_.inv_zero, zero_mul]
    · have hcast_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.2 hpos
      simp only [hpos.ne', ↓reduceIte]
      field_simp [(Real.sqrt_pos.2 hcast_pos).ne']
      exact (Real.sq_sqrt hcast_pos.le).symm
  · simp only [huv, ↓reduceIte]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, Real.sqrt_mul (Nat.cast_nonneg _), _root_.mul_inv_rev]
      ring
    · simp only [hadj, ↓reduceIte, sub_zero, mul_zero, zero_mul]

theorem isSymm_degInvSqrtMatrix : G.degInvSqrtMatrix.IsSymm := by
  exact isSymm_diagonal _

theorem isSymm_normLapMatrix : G.normLapMatrix.IsSymm := by
  rw [IsSymm, normLapMatrix, transpose_mul, transpose_mul, G.isSymm_degInvSqrtMatrix.eq,
    (G.isSymm_lapMatrix ℝ).eq, Matrix.mul_assoc]

theorem isHermitian_normLapMatrix : G.normLapMatrix.IsHermitian :=
  (conjTranspose_eq_transpose_of_trivial _).trans G.isSymm_normLapMatrix

/-- `𝓛_G` is positive semidefinite ([Chung1997], §1.2, p. 3). -/
theorem posSemidef_normLapMatrix : G.normLapMatrix.PosSemidef := by
  have hconj : G.degInvSqrtMatrixᴴ = G.degInvSqrtMatrix :=
    (conjTranspose_eq_transpose_of_trivial _).trans G.isSymm_degInvSqrtMatrix
  rw [normLapMatrix]
  nth_rw 1 [← hconj]
  exact (G.posSemidef_lapMatrix ℝ).conjTranspose_mul_mul_same G.degInvSqrtMatrix

/-- For a `d`-regular graph with `0 < d`, `𝓛_G = I - (1 / d) A` ([Chung1997], §1.2, p. 3). -/
theorem IsRegularOfDegree.normLapMatrix_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd_pos : 0 < d) :
    G.normLapMatrix = 1 - (d : ℝ)⁻¹ • G.adjMatrix ℝ := by
  ext u v
  rw [G.normLapMatrix_apply]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, adjMatrix_apply, smul_eq_mul]
  rcases eq_or_ne u v with rfl | huv
  · simp only [↓reduceIte, hd.degree_eq u, hd_pos.ne', G.loopless.irrefl u, mul_zero, sub_zero]
  · simp only [huv, ↓reduceIte, hd.degree_eq u, hd.degree_eq v]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, ← sq, Real.sqrt_sq (Nat.cast_nonneg d), mul_one, zero_sub]
    · simp only [hadj, ↓reduceIte, mul_zero, sub_zero]

private theorem degInvSqrtMatrix_mulVec_sqrt_mul (f : V → ℝ) :
    (G.degInvSqrtMatrix *ᵥ fun v => Real.sqrt (G.degree v) * f v) =
      fun v => if G.degree v = 0 then 0 else f v := by
  ext v
  simp only [degInvSqrtMatrix, mulVec_diagonal]
  rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
  · simp [h0]
  · simp only [hpos.ne', ↓reduceIte,
      inv_mul_cancel_left₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hpos)).ne']

/-- `T^{1/2} 1 = (v ↦ √(d_v))` lies in the kernel of `𝓛_G` ([Chung1997], §1.2, p. 4). -/
theorem normLapMatrix_mulVec_sqrt_degree :
    G.normLapMatrix *ᵥ (fun v => Real.sqrt (G.degree v)) = 0 := by
  have hproj : G.degInvSqrtMatrix *ᵥ (fun v => Real.sqrt (G.degree v)) =
      fun v => if G.degree v = 0 then 0 else 1 := by
    simpa only [mul_one] using G.degInvSqrtMatrix_mulVec_sqrt_mul (fun _ => 1)
  have hlap : G.lapMatrix ℝ *ᵥ (fun v => if G.degree v = 0 then (0 : ℝ) else 1) = 0 :=
    G.lapMatrix_mulVec_eq_zero_iff_forall_adj.2 fun _ _ hadj => by
      simp only [(G.degree_pos_of_adj hadj).ne', (G.degree_pos_of_adj hadj.symm).ne', ↓reduceIte]
  rw [normLapMatrix, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hproj, hlap, mulVec_zero]

end NormalizedLaplacian

end SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Combinatorial Dirichlet identity:
`f ⬝ᵥ (L *ᵥ f) = (1 / 2) ∑_{e ∈ interedges univ univ} (f e.1 - f e.2)²`. -/
theorem dotProduct_mulVec_lapMatrix (f : V → ℝ) :
    f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) =
      (∑ e ∈ G.interedges univ univ, (f e.1 - f e.2) ^ 2) / 2 := by
  rw [← toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ f,
    ← sum_interedges_univ_eq G (fun u v => (f u - f v) ^ 2)]

end Cslib.ForMathlib.SimpleGraph

namespace SimpleGraph

open Cslib.ForMathlib.SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

section NormalizedLaplacian

variable [DecidableEq V]

/-- Change-of-variables identity ([Chung1997], Eq. (1.1), p. 3): when `g v = √(d_v) * f v`,
`g ⬝ᵥ (𝓛_G *ᵥ g) = f ⬝ᵥ (L *ᵥ f)`. -/
theorem dotProduct_mulVec_normLapMatrix_mul_sqrt (f : V → ℝ) :
    (fun v => Real.sqrt (G.degree v) * f v) ⬝ᵥ
        (G.normLapMatrix *ᵥ fun v => Real.sqrt (G.degree v) * f v) =
      f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
  set g : V → ℝ := fun v => Real.sqrt (G.degree v) * f v
  have hvec : g ᵥ* G.degInvSqrtMatrix = G.degInvSqrtMatrix *ᵥ g := by
    ext v
    simp only [degInvSqrtMatrix, vecMul_diagonal, mulVec_diagonal, mul_comm]
  rw [normLapMatrix, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, hvec, ← mulVec_mulVec,
    dotProduct_mulVec_lapMatrix G, dotProduct_mulVec_lapMatrix G,
    G.degInvSqrtMatrix_mulVec_sqrt_mul]
  congr 1
  refine sum_congr rfl fun e he => ?_
  have hadj := (G.mem_interedges_iff.1 he).2.2
  simp only [(G.degree_pos_of_adj hadj).ne', (G.degree_pos_of_adj hadj.symm).ne', ↓reduceIte]

/-- **Normalized Rayleigh quotient** `R_G(f) = (f ⬝ᵥ L f) / ∑_v f(v)² d_v`
([Chung1997], Eq. (1.1), p. 3). -/
noncomputable def normRayleigh (f : V → ℝ) : ℝ :=
  (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (∑ v, f v ^ 2 * G.degree v)

theorem normRayleigh_def (f : V → ℝ) :
    G.normRayleigh f = (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (∑ v, f v ^ 2 * G.degree v) := by
  rfl

theorem normRayleigh_nonneg (f : V → ℝ) : 0 ≤ G.normRayleigh f := by
  rw [normRayleigh, dotProduct_mulVec_lapMatrix G]
  exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem normRayleigh_le_two (f : V → ℝ) : G.normRayleigh f ≤ 2 := by
  rw [normRayleigh, dotProduct_mulVec_lapMatrix G]
  have hN_nn : 0 ≤ ∑ v, f v ^ 2 * (G.degree v : ℝ) :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rcases hN_nn.eq_or_lt with hN | hN
  · rw [← hN, div_zero]
    exact zero_le_two
  · rw [div_le_iff₀ hN, div_le_iff₀ zero_lt_two]
    have hle : (∑ e ∈ G.interedges univ univ, (f e.1 - f e.2) ^ 2) ≤
        2 * ((∑ e ∈ G.interedges univ univ, f e.1 ^ 2) +
          ∑ e ∈ G.interedges univ univ, f e.2 ^ 2) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun e _ => by nlinarith [sq_nonneg (f e.1 + f e.2)]
    rw [sum_interedges_univ_fst G (fun v => f v ^ 2),
      sum_interedges_univ_snd G (fun v => f v ^ 2)] at hle
    linarith

/-- **Normalized spectral gap** `λ_G` ([Chung1997], Eq. (1.2), p. 4): infimum of
`G.normRayleigh f` over `f : V → ℝ` orthogonal to degrees (`∑ v, f v * d_v = 0`) with
`0 < ∑ v, f v ^ 2 * d_v` (`0` on edgeless graphs `G = ⊥`). When `G` has no isolated vertices,
`normSpectralGap` equals the second eigenvalue `λ_1` of `G.normLapMatrix`; isolated vertices
contribute additional `0` eigenvalues to `G.normLapMatrix` while `G.normRayleigh` ignores
`d_v = 0` coordinates. -/
noncomputable def normSpectralGap : ℝ :=
  ⨅ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ 0 < ∑ v, f v ^ 2 * G.degree v},
    G.normRayleigh f.val

theorem normSpectralGap_def :
    G.normSpectralGap =
      ⨅ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ 0 < ∑ v, f v ^ 2 * G.degree v},
        G.normRayleigh f.val := by
  rfl

theorem normSpectralGap_nonneg : 0 ≤ G.normSpectralGap := by
  exact Real.iInf_nonneg fun f => G.normRayleigh_nonneg f.val

theorem normSpectralGap_eq_zero_of_eq_bot (hbot : G = ⊥) : G.normSpectralGap = 0 := by
  have hempty : IsEmpty
      {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ 0 < ∑ v, f v ^ 2 * G.degree v} :=
    ⟨fun ⟨_, _, hpos⟩ => by
      simp only [degree_eq_zero_of_eq_bot G hbot, Nat.cast_zero, mul_zero, sum_const_zero,
        lt_irrefl] at hpos⟩
  exact Real.iInf_of_isEmpty _

@[simp]
theorem normSpectralGap_bot : (⊥ : SimpleGraph V).normSpectralGap = 0 :=
  (⊥ : SimpleGraph V).normSpectralGap_eq_zero_of_eq_bot rfl

/-- Degree-weighted sums of `g ∘ f` for the two-point test vector `f` (`d_b` at `a`, `-d_a` at
`b`, `0` elsewhere) only see the two points `a` and `b`. -/
private theorem sum_pair_test {a b : V} (hab : a ≠ b) (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ v, g (if v = a then (G.degree b : ℝ) else if v = b then -(G.degree a : ℝ) else 0) *
      G.degree v = g (G.degree b) * G.degree a + g (-(G.degree a : ℝ)) * G.degree b := by
  rw [← sum_subset (subset_univ ({a, b} : Finset V)), sum_pair hab]
  · simp only [hab.symm, ↓reduceIte]
  · intro v _ hv
    rw [mem_insert, mem_singleton, not_or] at hv
    simp only [hv.1, hv.2, ↓reduceIte, hg, zero_mul]

private theorem pair_orthog_sum {a b : V} (hab : a ≠ b) :
    ∑ v, (if v = a then (G.degree b : ℝ) else if v = b then -(G.degree a : ℝ) else 0) *
      G.degree v = 0 :=
  (G.sum_pair_test hab (fun x => x) rfl).trans (by ring)

omit [DecidableEq V] in
private theorem nonempty_orthog_of_ne_bot (hG : G ≠ ⊥) :
    Nonempty {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ 0 < ∑ v, f v ^ 2 * G.degree v} := by
  classical
  obtain ⟨e, he⟩ := edgeFinset_nonempty.2 hG
  induction e using Sym2.ind with | _ u w =>
  have hadj : G.Adj u w := mem_edgeFinset.1 he
  have hdu : (0 : ℝ) < G.degree u := Nat.cast_pos.2 (G.degree_pos_of_adj hadj)
  have hdw : (0 : ℝ) < G.degree w := Nat.cast_pos.2 (G.degree_pos_of_adj hadj.symm)
  let f : V → ℝ := fun v => if v = u then G.degree w else if v = w then -(G.degree u : ℝ) else 0
  exact ⟨⟨f, pair_orthog_sum G (G.ne_of_adj hadj),
    lt_of_lt_of_le (by simp only [f, ↓reduceIte]; positivity)
      (single_le_sum (f := fun v => f v ^ 2 * (G.degree v : ℝ))
        (fun v _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (mem_univ u))⟩⟩

theorem normSpectralGap_le_normRayleigh {f : V → ℝ}
    (horth : ∑ v, f v * G.degree v = 0) (hpos : 0 < ∑ v, f v ^ 2 * G.degree v) :
    G.normSpectralGap ≤ G.normRayleigh f :=
  ciInf_le_of_nonneg
    (fun g : {g : V → ℝ // ∑ v, g v * G.degree v = 0 ∧ 0 < ∑ v, g v ^ 2 * G.degree v} =>
      G.normRayleigh g.val)
    ⟨f, horth, hpos⟩ fun g => G.normRayleigh_nonneg g.val

theorem le_normSpectralGap_iff (hG : G ≠ ⊥) {c : ℝ} :
    c ≤ G.normSpectralGap ↔
      ∀ f : V → ℝ, ∑ v, f v * G.degree v = 0 → 0 < ∑ v, f v ^ 2 * G.degree v →
        c ≤ G.normRayleigh f := by
  have := nonempty_orthog_of_ne_bot G hG
  exact ⟨fun hc f hf hpos => hc.trans (G.normSpectralGap_le_normRayleigh hf hpos),
    fun h => le_ciInf fun ⟨f, hf, hpos⟩ => h f hf hpos⟩

/-- `λ_G ≤ 2` for every finite simple graph ([Chung1997], Lemma 1.7(v), p. 7). -/
theorem normSpectralGap_le_two : G.normSpectralGap ≤ 2 := by
  by_cases hbot : G = ⊥
  · simp [G.normSpectralGap_eq_zero_of_eq_bot hbot]
  · obtain ⟨⟨f, hf, hpos⟩⟩ := nonempty_orthog_of_ne_bot G hbot
    exact (G.normSpectralGap_le_normRayleigh hf hpos).trans (G.normRayleigh_le_two f)

/-- For the complete graph `K_n` (`⊤ : SimpleGraph V`) on `n ≥ 2` vertices,
`λ_{K_n} = n / (n - 1)` ([Chung1997], Example 1.1 & Lemma 1.7(ii), p. 6). -/
theorem normSpectralGap_top (hn : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).normSpectralGap = (Fintype.card V : ℝ) / (Fintype.card V - 1) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hd_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by cast_linarith
  have hd_nat (v : V) : ((⊤ : SimpleGraph V).degree v : ℝ) = (Fintype.card V : ℝ) - 1 := by
    simp [Nat.cast_sub (show 1 ≤ Fintype.card V by omega)]
  have hray (f : V → ℝ) (horth : ∑ v, f v * ((⊤ : SimpleGraph V).degree v : ℝ) = 0)
      (hpos : 0 < ∑ v, f v ^ 2 * ((⊤ : SimpleGraph V).degree v : ℝ)) :
      (⊤ : SimpleGraph V).normRayleigh f = (Fintype.card V : ℝ) / (Fintype.card V - 1) := by
    simp_rw [hd_nat, ← sum_mul] at horth hpos
    have hsum_f : ∑ v, f v = 0 := (mul_eq_zero.1 horth).resolve_right hd_pos.ne'
    have hsq_pos : 0 < ∑ v, f v ^ 2 := pos_of_mul_pos_left hpos hd_pos.le
    rw [normRayleigh, dotProduct_mulVec_lapMatrix (⊤ : SimpleGraph V),
      sum_interedges_univ_eq (⊤ : SimpleGraph V) (fun u v => (f u - f v) ^ 2)]
    simp_rw [show ∀ u v : V, (if (⊤ : SimpleGraph V).Adj u v then (f u - f v) ^ 2 else 0) =
        (f u - f v) ^ 2 from fun u v => by rcases eq_or_ne u v with rfl | huv <;> simp [*],
      hd_nat, ← sum_mul]
    rw [show (∑ u : V, ∑ v : V, (f u - f v) ^ 2) / 2 = (Fintype.card V : ℝ) * ∑ v, f v ^ 2 by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_f, mul_zero,
        sum_const, card_univ, nsmul_eq_mul, sub_zero]
      ring, mul_comm (Fintype.card V : ℝ), mul_div_mul_left _ _ hsq_pos.ne']
  obtain ⟨⟨f₀, hf₀, hpos₀⟩⟩ := nonempty_orthog_of_ne_bot (⊤ : SimpleGraph V) top_ne_bot
  exact le_antisymm
    (((⊤ : SimpleGraph V).normSpectralGap_le_normRayleigh hf₀ hpos₀).trans_eq (hray f₀ hf₀ hpos₀))
    ((le_normSpectralGap_iff _ top_ne_bot).2 fun f hf hp => (hray f hf hp).ge)

/-- If `G` contains two distinct nonadjacent positive-degree vertices, then `λ_G ≤ 1`
([Chung1997], Lemma 1.7(iii), p. 7). -/
theorem normSpectralGap_le_one_of_ne_top {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (hda : 0 < G.degree a) (hdb : 0 < G.degree b) :
    G.normSpectralGap ≤ 1 := by
  let f : V → ℝ := fun v =>
    if v = a then G.degree b else if v = b then -(G.degree a : ℝ) else 0
  have hda' : (0 : ℝ) < G.degree a := Nat.cast_pos.2 hda
  have hdb' : (0 : ℝ) < G.degree b := Nat.cast_pos.2 hdb
  have hpos : 0 < ∑ v, f v ^ 2 * G.degree v := by
    rw [(G.sum_pair_test hab (· ^ 2) (zero_pow two_ne_zero))]
    positivity
  refine (G.normSpectralGap_le_normRayleigh (pair_orthog_sum G hab) hpos).trans ?_
  rw [normRayleigh, div_le_one hpos, dotProduct_mulVec_lapMatrix G]
  have hsq : ∀ e ∈ G.interedges univ univ, (f e.1 - f e.2) ^ 2 = f e.1 ^ 2 + f e.2 ^ 2 := by
    rintro ⟨x, y⟩ he
    have hadj : G.Adj x y := (G.mem_interedges_iff.1 he).2.2
    have hcross : f x * f y = 0 := by
      dsimp only [f]
      split_ifs <;> subst_vars <;>
        first | exact mul_zero _ | exact zero_mul _ | exact absurd hadj hnadj |
          exact absurd hadj.symm hnadj | exact absurd rfl (G.ne_of_adj hadj)
    nlinarith
  rw [sum_congr rfl hsq, sum_add_distrib, sum_interedges_univ_fst G (fun v => f v ^ 2),
    sum_interedges_univ_snd G (fun v => f v ^ 2)]
  linarith

end NormalizedLaplacian

/-! ### Normalized Cheeger inequality and sweep-cut rounding -/

section NormalizedCheeger

open Cslib.Probability

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem adjWeight_nonneg (u v : V) :
    0 ≤ if G.Adj u v then (1 : ℝ) else 0 := by
  split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
private theorem adjWeight_symm (u v : V) :
    (if G.Adj u v then (1 : ℝ) else 0) = if G.Adj v u then 1 else 0 := by
  simp only [G.adj_comm]

omit [DecidableEq V] in
private theorem sum_adjWeight_le {w : V → ℝ} (hw : ∀ u, (G.degree u : ℝ) ≤ w u) (u : V) :
    ∑ v, (if G.Adj u v then (1 : ℝ) else 0) ≤ w u := by
  rw [← G.degree_eq_sum_if_adj (R := ℝ) u]
  exact hw u

private theorem half_sum_adjWeight_sub_sq (f : V → ℝ) :
    (1 / 2) * ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * (f u - f v) ^ 2 =
      f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
  rw [dotProduct_mulVec_lapMatrix G, sum_interedges_univ_eq G (fun u v => (f u - f v) ^ 2),
    one_div, inv_mul_eq_div]
  congr 1
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> ring

open MarkovChain in
private theorem weighted_ratio_identities {w : V → ℝ} (hw : ∀ u, (G.degree u : ℝ) ≤ w u)
    (hW : 0 < ∑ u, w u) :
    ∃ (P : MarkovChain V) (π : PMF V),
      P.IsReversible π ∧
      (∀ v : V, π v ≠ 0 ↔ w v ≠ 0) ∧
      (∀ A : Finset V, ∑ v ∈ A, (π v).toReal = (∑ v ∈ A, w v) / ∑ z, w z) ∧
      (∀ A : Finset V, P.edgeFlow π A Aᶜ / ∑ v ∈ A, (π v).toReal =
        (#(G.interedges A Aᶜ) : ℝ) / ∑ v ∈ A, w v) ∧
      (∀ f : V → ℝ, ∑ v, (π v).toReal * f v = (∑ v, f v * w v) / ∑ z, w z) ∧
      (∀ f : V → ℝ, ∑ v, (π v).toReal * f v ^ 2 = (∑ v, f v ^ 2 * w v) / ∑ z, w z) ∧
      (∀ f : V → ℝ, P.dirichletForm π f / ∑ v, (π v).toReal * f v ^ 2 =
        (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / ∑ v, f v ^ 2 * w v) := by
  let hw_nn u := (sum_nonneg fun v _ => G.adjWeight_nonneg u v).trans (G.sum_adjWeight_le hw u)
  let π := stationaryOfWeights w hw_nn hW
  have hmass A : ∑ v ∈ A, (π v).toReal = (∑ v ∈ A, w v) / ∑ z, w z := by
    simp_rw [π, stationaryOfWeights_apply_toReal, sum_div]
  have hlin (f : V → ℝ) : ∑ v, (π v).toReal * f v = (∑ v, f v * w v) / ∑ z, w z := by
    simp_rw [π, stationaryOfWeights_apply_toReal, div_mul_eq_mul_div, ← sum_div, mul_comm (w _)]
  exact ⟨ofSymmetricWeights _ w G.adjWeight_nonneg (G.sum_adjWeight_le hw), π,
    isReversible_ofSymmetricWeights _ w G.adjWeight_nonneg G.adjWeight_symm _ hW,
    stationaryOfWeights_ne_zero_iff w hw_nn hW, hmass,
    fun A => by rw [edgeFlow_ofSymmetricWeights_of_disjoint _ _ _ _ _ disjoint_compl_right,
      G.sum_adjWeight_interedges, hmass, div_div_div_cancel_right₀ hW.ne'],
    hlin, fun f => hlin (f · ^ 2), fun f => by rw [dirichletForm_ofSymmetricWeights,
      G.half_sum_adjWeight_sub_sq, hlin (f · ^ 2), div_div_div_cancel_right₀ hW.ne']⟩

private theorem nat_div_le_half_iff {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ 1 / 2 ↔ 2 * a ≤ b := by
  rw [div_le_div_iff₀ (Nat.cast_pos.2 hb) zero_lt_two]
  exact_mod_cast (show (a : ℝ) * 2 ≤ 1 * b ↔ (2 * a : ℝ) ≤ b by constructor <;> intro <;> linarith)

private theorem degWalk_identities (hG : G ≠ ⊥) :
    ∃ (P : MarkovChain V) (π : PMF V),
      P.IsReversible π ∧
      (∀ v : V, π v ≠ 0 ↔ G.degree v ≠ 0) ∧
      (∀ A : Finset V, ∑ v ∈ A, (π v).toReal = (G.vol A : ℝ) / G.totalVol) ∧
      (∀ A : Finset V, P.edgeFlow π A Aᶜ / ∑ v ∈ A, (π v).toReal =
        (#(G.interedges A Aᶜ) : ℝ) / G.vol A) ∧
      (∀ f : V → ℝ, ∑ v, (π v).toReal * f v = (∑ v, f v * G.degree v) / G.totalVol) ∧
      (∀ f : V → ℝ, ∑ v, (π v).toReal * f v ^ 2 = (∑ v, f v ^ 2 * G.degree v) / G.totalVol) ∧
      (∀ f : V → ℝ, P.dirichletForm π f / ∑ v, (π v).toReal * f v ^ 2 = G.normRayleigh f) := by
  have hvol_eq (A : Finset V) : ∑ v ∈ A, (G.degree v : ℝ) = G.vol A := by
    simp only [vol, Nat.cast_sum]
  have htot_eq : ∑ z : V, (G.degree z : ℝ) = G.totalVol := hvol_eq univ
  have hW : 0 < ∑ u, (G.degree u : ℝ) := htot_eq ▸
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.totalVol_eq_zero_iff.not.2 hG))
  obtain ⟨P, π, hrev, hnz, hmass, hcut, hlin, hsq, hray⟩ :=
    G.weighted_ratio_identities (w := fun u => (G.degree u : ℝ)) (fun _ => le_rfl) hW
  exact ⟨P, π, hrev, fun v => (hnz v).trans Nat.cast_ne_zero,
    fun A => by rw [hmass, hvol_eq, htot_eq], fun A => by rw [hcut, hvol_eq],
    fun f => by rw [hlin, htot_eq], fun f => by rw [hsq, htot_eq],
    fun f => by rw [hray, normRayleigh]⟩

private theorem degWalk_eq_conductance_and_spectralGap (hG : G ≠ ⊥) :
    ∃ (P : MarkovChain V) (π : PMF V),
      P.IsReversible π ∧ P.conductance π = G.conductance ∧
        P.spectralGap π = G.normSpectralGap := by
  obtain ⟨P, π, hrev, hπ_nz, hmass, hcut, hlin, hsq, hray⟩ := G.degWalk_identities hG
  have htot_pos : 0 < G.totalVol := Nat.pos_of_ne_zero (G.totalVol_eq_zero_iff.not.2 hG)
  have hW_pos : (0 : ℝ) < G.totalVol := Nat.cast_pos.2 htot_pos
  have hsupp : π.support.Nontrivial := by
    obtain ⟨e, he⟩ := edgeFinset_nonempty.2 hG
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := mem_edgeFinset.1 he
    exact ⟨u, (PMF.mem_support_iff π u).2 ((hπ_nz u).2 hadj.degree_pos_left.ne'),
      v, (PMF.mem_support_iff π v).2 ((hπ_nz v).2 hadj.degree_pos_right.ne'), G.ne_of_adj hadj⟩
  refine ⟨P, π, hrev, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine (G.le_conductance_iff hG).2 fun S hpos h2 => ?_
    have hmass_pos : 0 < ∑ v ∈ S, (π v).toReal := by rw [hmass]; positivity
    have hle := (le_div_iff₀ hmass_pos).2
      (P.conductance_mul_le π ((hmass S).symm ▸ (nat_div_le_half_iff htot_pos).2 h2))
    rwa [hcut, le_div_iff₀ (Nat.cast_pos.2 hpos)] at hle
  · refine (P.le_conductance_iff hsupp).2 fun S hpos hhalf => ?_
    have hvol_pos : 0 < G.vol S := Nat.cast_pos.1 ((div_pos_iff_of_pos_right hW_pos).1
      (hmass S ▸ hpos))
    have h2 : 2 * G.vol S ≤ G.totalVol := (nat_div_le_half_iff htot_pos).1 (hmass S ▸ hhalf)
    rw [← le_div_iff₀ hpos, hcut, le_div_iff₀ (Nat.cast_pos.2 hvol_pos)]
    exact G.conductance_mul_vol_le h2
  · refine (G.le_normSpectralGap_iff hG).2 fun f horth hpos => ?_
    have hpoinc := P.spectralGap_mul_le_dirichletForm π f
    rw [hlin f, horth, zero_div] at hpoinc
    simp only [sub_zero] at hpoinc
    have hpos' : 0 < ∑ v, (π v).toReal * f v ^ 2 := by rw [hsq]; positivity
    exact ((le_div_iff₀ hpos').2 hpoinc).trans_eq (hray f)
  · refine (MarkovChain.le_spectralGap_iff_of_support_nontrivial hsupp).2 fun f horth hpos => ?_
    rw [hlin, div_eq_zero_iff] at horth
    rw [hsq, div_pos_iff_of_pos_right hW_pos] at hpos
    rw [hray f]
    exact G.normSpectralGap_le_normRayleigh (horth.resolve_right hW_pos.ne') hpos

/-- **Upper bound of Cheeger's inequality** ([Chung1997], §2.3, Lemma 2.1, p. 25):
`λ_G ≤ 2 h_G` for every finite simple graph `G`. -/
theorem normSpectralGap_le_two_mul_conductance :
    G.normSpectralGap ≤ 2 * G.conductance := by
  by_cases hbot : G = ⊥
  · rw [G.normSpectralGap_eq_zero_of_eq_bot hbot, G.conductance_eq_zero_of_eq_bot hbot, mul_zero]
  · obtain ⟨_, _, hrev, hcond, hgap⟩ := G.degWalk_eq_conductance_and_spectralGap hbot
    rw [← hgap, ← hcond]
    exact hrev.spectralGap_le_two_mul_conductance

/-- **Explicit sweep-cut rounding** ([Chung1997], §2.3, proof of Theorems 2.2 and 2.3, pp. 26–28):
for every `f : V → ℝ` with `∑ v, f v * d_v = 0` and `0 < ∑ v, f v ^ 2 * d_v`, there exists an
explicit threshold cut `S` (either `{v | d_v ≠ 0 ∧ t ≤ f v}` or `{v | d_v ≠ 0 ∧ f v ≤ t}`) with
`0 < vol(S)`, `2 * vol(S) ≤ vol(G)`, `1 - √(1 - h_G(S)²) ≤ R_G(f)`, and `h_G(S) ≤ √(2 R_G(f))`. -/
theorem exists_sweep_cut_le {f : V → ℝ} (horth : ∑ v, f v * G.degree v = 0)
    (hpos : 0 < ∑ v, f v ^ 2 * G.degree v) :
    ∃ S : Finset V,
      ((∃ t : ℝ, S = univ.filter fun v => G.degree v ≠ 0 ∧ t ≤ f v) ∨
        ∃ t : ℝ, S = univ.filter fun v => G.degree v ≠ 0 ∧ f v ≤ t) ∧
      0 < G.vol S ∧ 2 * G.vol S ≤ G.totalVol ∧
      1 - Real.sqrt (1 - G.setConductance S ^ 2) ≤ G.normRayleigh f ∧
      G.setConductance S ≤ Real.sqrt (2 * G.normRayleigh f) := by
  have hG : G ≠ ⊥ := fun hbot => by
    simp only [degree_eq_zero_of_eq_bot G hbot, Nat.cast_zero, mul_zero, sum_const_zero,
      lt_irrefl] at hpos
  have htot_pos : 0 < G.totalVol := Nat.pos_of_ne_zero (G.totalVol_eq_zero_iff.not.2 hG)
  obtain ⟨P, π, hrev, hπ_nz, hmass, hcut, hlin, hsq, hray⟩ := G.degWalk_identities hG
  obtain ⟨S, hthresh, hS_pos, hS_half, h1, h2⟩ := hrev.exists_sweep_cut_le
    (by rw [hlin, horth, zero_div]) (by rw [hsq]; positivity)
  have hv_pos : 0 < G.vol S :=
    Nat.cast_pos.1 ((div_pos_iff_of_pos_right (Nat.cast_pos.2 htot_pos)).1 (hmass S ▸ hS_pos))
  have hv_2 : 2 * G.vol S ≤ G.totalVol := (nat_div_le_half_iff htot_pos).1 (hmass S ▸ hS_half)
  rw [hcut, ← G.setConductance_eq_of_two_mul_vol_le hv_2, hray] at h1 h2
  refine ⟨S, hthresh.imp (fun ⟨t, h⟩ => ⟨t, by simpa only [hπ_nz] using h⟩)
    (fun ⟨t, h⟩ => ⟨t, by simpa only [hπ_nz] using h⟩), hv_pos, hv_2, h1, h2⟩

/-- **Strengthened Cheeger lower bound** ([Chung1997], §2.3, Theorem 2.3, p. 27):
`1 - √(1 - h_G²) ≤ λ_G` for every finite simple graph `G`. -/
theorem one_sub_sqrt_one_sub_conductance_sq_le_normSpectralGap :
    1 - Real.sqrt (1 - G.conductance ^ 2) ≤ G.normSpectralGap := by
  by_cases hbot : G = ⊥
  · rw [G.conductance_eq_zero_of_eq_bot hbot, G.normSpectralGap_eq_zero_of_eq_bot hbot]
    norm_num
  · obtain ⟨_, _, hrev, hcond, hgap⟩ := G.degWalk_eq_conductance_and_spectralGap hbot
    rw [← hcond, ← hgap]
    exact hrev.one_sub_sqrt_one_sub_conductance_sq_le_spectralGap

/-- **Cheeger lower bound** ([Chung1997], §2.3, Theorem 2.2, p. 26):
`h_G² / 2 ≤ λ_G` for every finite simple graph `G`. -/
theorem conductance_sq_div_two_le_normSpectralGap :
    G.conductance ^ 2 / 2 ≤ G.normSpectralGap := by
  by_cases hbot : G = ⊥
  · rw [G.conductance_eq_zero_of_eq_bot hbot, G.normSpectralGap_eq_zero_of_eq_bot hbot]
    norm_num
  · obtain ⟨_, _, hrev, hcond, hgap⟩ := G.degWalk_eq_conductance_and_spectralGap hbot
    rw [← hcond, ← hgap]
    exact hrev.conductance_sq_div_two_le_spectralGap

/-- **Strict Cheeger lower bound** ([Chung1997], §2.3, Theorem 2.2, pp. 26–27):
whenever `0 < h_G`, `h_G² / 2 < λ_G`. -/
theorem conductance_sq_div_two_lt_normSpectralGap (hpos : 0 < G.conductance) :
    G.conductance ^ 2 / 2 < G.normSpectralGap := by
  have hG : G ≠ ⊥ := fun hbot => hpos.ne' (G.conductance_eq_zero_of_eq_bot hbot)
  obtain ⟨_, _, hrev, hcond, hgap⟩ := G.degWalk_eq_conductance_and_spectralGap hG
  rw [← hcond] at hpos ⊢
  rw [← hgap]
  exact hrev.conductance_sq_div_two_lt_spectralGap hpos

/-- **Strict Cheeger lower bound for connected graphs** ([Chung1997], §2.3, Theorem 2.2, p. 26):
for any connected graph `G` on at least two vertices, `h_G² / 2 < λ_G`. -/
theorem conductance_sq_div_two_lt_normSpectralGap_of_connected [Nontrivial V]
    (hconn : G.Connected) :
    G.conductance ^ 2 / 2 < G.normSpectralGap := by
  have hiso : ∀ v, 0 < G.degree v := fun v => hconn.preconnected.degree_pos_of_nontrivial v
  exact G.conductance_sq_div_two_lt_normSpectralGap ((G.connected_iff_conductance_pos hiso).1 hconn)

/-- On at least two vertices with no isolated vertices, `G` is connected iff `0 < λ_G`
([Chung1997], Lemma 1.7(iv), p. 7). -/
theorem connected_iff_normSpectralGap_pos [Nontrivial V] (hiso : ∀ v, 0 < G.degree v) :
    G.Connected ↔ 0 < G.normSpectralGap := by
  rw [G.connected_iff_conductance_pos hiso]
  refine ⟨fun h => lt_of_le_of_lt (by positivity) (G.conductance_sq_div_two_lt_normSpectralGap h),
    fun h => ?_⟩
  have hle := G.normSpectralGap_le_two_mul_conductance
  linarith

end NormalizedCheeger

/-! ### Combinatorial Laplacian (`h'_G` and `λ'_1`, [Chung1997], §2.5; [AlonMilman1985]) -/

section CombinatorialCheeger

variable [DecidableEq V]

/-- **Isoperimetric number (modified Cheeger constant)**
`h'_G = inf_{0 < |S| ≤ |V| / 2} |E(S, Sᶜ)| / |S|` ([Chung1997], §2.5, p. 34; [AlonMilman1985]).
Equals `0` when `|V| ≤ 1`. -/
noncomputable def isoperimetricNum : ℝ :=
  ⨅ S : {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V},
    (#(G.interedges S.val S.valᶜ) : ℝ) / #S.val

theorem isoperimetricNum_def :
    G.isoperimetricNum =
      ⨅ S : {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V},
        (#(G.interedges S.val S.valᶜ) : ℝ) / #S.val := by
  rfl

/-- **Algebraic connectivity (Fiedler value)** `λ'_1 = inf_{∑ f = 0, f ≠ 0} (f ⬝ᵥ L f) / (f ⬝ᵥ f)`
([Chung1997], §2.5, p. 34; [AlonMilman1985]). Equals `0` when `|V| ≤ 1`. -/
noncomputable def algConnectivity : ℝ :=
  ⨅ f : {f : V → ℝ // ∑ v, f v = 0 ∧ ∃ v, f v ≠ 0},
    (f.val ⬝ᵥ (G.lapMatrix ℝ *ᵥ f.val)) / (f.val ⬝ᵥ f.val)

theorem algConnectivity_def :
    G.algConnectivity =
      ⨅ f : {f : V → ℝ // ∑ v, f v = 0 ∧ ∃ v, f v ≠ 0},
        (f.val ⬝ᵥ (G.lapMatrix ℝ *ᵥ f.val)) / (f.val ⬝ᵥ f.val) := by
  rfl

theorem isoperimetricNum_nonneg : 0 ≤ G.isoperimetricNum := by
  exact Real.iInf_nonneg fun _ => by positivity

private theorem lapRayleigh_nonneg (f : V → ℝ) :
    0 ≤ (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (f ⬝ᵥ f) := by
  rw [dotProduct_mulVec_lapMatrix G]
  exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
    (sum_nonneg fun v _ => mul_self_nonneg (f v))

theorem algConnectivity_nonneg : 0 ≤ G.algConnectivity :=
  Real.iInf_nonneg fun f => G.lapRayleigh_nonneg f.val

theorem isoperimetricNum_eq_zero_of_subsingleton [Subsingleton V] : G.isoperimetricNum = 0 := by
  have : IsEmpty {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V} :=
    ⟨fun ⟨S, hne, h2⟩ => by
      have := Fintype.card_le_one_iff_subsingleton.2 ‹_›
      have := hne.card_pos
      omega⟩
  exact Real.iInf_of_isEmpty _

theorem algConnectivity_eq_zero_of_subsingleton [Subsingleton V] : G.algConnectivity = 0 := by
  have : IsEmpty {f : V → ℝ // ∑ v, f v = 0 ∧ ∃ v, f v ≠ 0} :=
    ⟨fun ⟨f, hsum, v, hv⟩ => by
      have hall : univ = ({v} : Finset V) := by ext w; simp [Subsingleton.elim w v]
      rw [hall, sum_singleton] at hsum
      exact hv hsum⟩
  exact Real.iInf_of_isEmpty _

theorem isoperimetricNum_mul_card_le {S : Finset V} (h2 : 2 * #S ≤ Fintype.card V) :
    G.isoperimetricNum * #S ≤ #(G.interedges S Sᶜ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [← le_div_iff₀ (Nat.cast_pos.2 hne.card_pos), isoperimetricNum]
    exact ciInf_le_of_nonneg
      (fun T : {T : Finset V // T.Nonempty ∧ 2 * #T ≤ Fintype.card V} =>
        (#(G.interedges T.val T.valᶜ) : ℝ) / #T.val)
      ⟨S, hne, h2⟩ fun _ => by positivity

theorem le_isoperimetricNum_iff [Nontrivial V] {c : ℝ} :
    c ≤ G.isoperimetricNum ↔
      ∀ S : Finset V, S.Nonempty → 2 * #S ≤ Fintype.card V →
        c * #S ≤ #(G.interedges S Sᶜ) := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have : Nonempty {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V} :=
    ⟨⟨{v₀}, singleton_nonempty v₀, by simpa using Nat.succ_le_of_lt Fintype.one_lt_card⟩⟩
  exact ⟨fun h S _ h2 => (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
      (G.isoperimetricNum_mul_card_le h2),
    fun h => le_ciInf fun ⟨S, hne, h2⟩ =>
      (le_div_iff₀ (Nat.cast_pos.2 hne.card_pos)).2 (h S hne h2)⟩

theorem algConnectivity_le_rayleigh {f : V → ℝ} (horth : ∑ v, f v = 0) (hne : ∃ v, f v ≠ 0) :
    G.algConnectivity ≤ (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (f ⬝ᵥ f) :=
  ciInf_le_of_nonneg
    (fun g : {g : V → ℝ // ∑ v, g v = 0 ∧ ∃ v, g v ≠ 0} =>
      (g.val ⬝ᵥ (G.lapMatrix ℝ *ᵥ g.val)) / (g.val ⬝ᵥ g.val))
    ⟨f, horth, hne⟩ fun g => G.lapRayleigh_nonneg g.val

omit [DecidableEq V] G [DecidableRel G.Adj] in
private theorem dotProduct_self_pos_iff (f : V → ℝ) : 0 < f ⬝ᵥ f ↔ ∃ v, f v ≠ 0 := by
  refine ⟨fun h => by_contra fun hall => ?_, fun ⟨v, hv⟩ =>
    (mul_self_pos.2 hv).trans_le (single_le_sum (fun w _ => mul_self_nonneg (f w)) (mem_univ v))⟩
  push Not at hall
  simp only [dotProduct, hall, mul_zero, sum_const_zero, lt_irrefl] at h

omit [DecidableEq V] G [DecidableRel G.Adj] in
private theorem nonempty_zeroSum_of_nontrivial [Nontrivial V] :
    Nonempty {f : V → ℝ // ∑ v, f v = 0 ∧ ∃ v, f v ≠ 0} := by
  classical
  obtain ⟨u₀, w₀, huw₀⟩ := exists_pair_ne V
  let f₀ : V → ℝ := fun v => if v = u₀ then 1 else if v = w₀ then -1 else 0
  refine ⟨⟨f₀, ?_, u₀, by simp [f₀]⟩⟩
  rw [← sum_subset (subset_univ ({u₀, w₀} : Finset V)) fun v _ hv => by
    simp only [mem_insert, mem_singleton, not_or] at hv
    simp [f₀, hv.1, hv.2], sum_pair huw₀]
  simp [f₀, huw₀.symm]

omit [DecidableEq V] G [DecidableRel G.Adj] in
private theorem sum_sq_eq_dotProduct (f : V → ℝ) : ∑ v, f v ^ 2 = f ⬝ᵥ f :=
  sum_congr rfl fun _ _ => sq _

/-- Ratio identities for the constant-weight held reversible walk (`w v = d`) on a nonempty graph
with `0 < d` and `G.maxDegree ≤ d`. -/
private theorem maxDegreeWalk_identities [Nonempty V] {d : ℕ} (hd : 0 < d) (hΔ : G.maxDegree ≤ d) :
    ∃ (P : Cslib.Probability.MarkovChain V) (π : PMF V),
      P.IsReversible π ∧
      (∀ v : V, π v ≠ 0) ∧
      (∀ A : Finset V, ∑ v ∈ A, (π v).toReal = (#A : ℝ) / Fintype.card V) ∧
      (∀ A : Finset V, P.edgeFlow π A Aᶜ / ∑ v ∈ A, (π v).toReal =
        (#(G.interedges A Aᶜ) : ℝ) / (#A * d)) ∧
      (∀ f : V → ℝ, ∑ v, (π v).toReal * f v = (∑ v, f v) / Fintype.card V) ∧
      (∀ f : V → ℝ, ∑ v, (π v).toReal * f v ^ 2 = (f ⬝ᵥ f) / Fintype.card V) ∧
      (∀ f : V → ℝ, P.dirichletForm π f / ∑ v, (π v).toReal * f v ^ 2 =
        (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / ((f ⬝ᵥ f) * d)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hwA_eq (A : Finset V) : ∑ _v ∈ A, (d : ℝ) = #A * d := by rw [sum_const, nsmul_eq_mul]
  have hW_eq : ∑ _z : V, (d : ℝ) = Fintype.card V * d := by simpa only [card_univ] using hwA_eq univ
  have hW : 0 < ∑ _u : V, (d : ℝ) := hW_eq ▸ mul_pos (Nat.cast_pos.2 Fintype.card_pos) hd_pos
  obtain ⟨P, π, hrev, hnz, hmass, hcut, hlin, hsq, hray⟩ := G.weighted_ratio_identities
    (w := fun _ => (d : ℝ)) (fun u => Nat.cast_le.2 ((G.degree_le_maxDegree u).trans hΔ)) hW
  exact ⟨P, π, hrev, fun v => (hnz v).2 hd_pos.ne',
    fun A => by rw [hmass, hwA_eq, hW_eq, mul_div_mul_right _ _ hd_pos.ne'],
    fun A => by rw [hcut, hwA_eq],
    fun f => by rw [hlin, ← sum_mul, hW_eq, mul_div_mul_right _ _ hd_pos.ne'],
    fun f => by rw [hsq, ← sum_mul, hW_eq, mul_div_mul_right _ _ hd_pos.ne', sum_sq_eq_dotProduct],
    fun f => by rw [hray, ← sum_mul, sum_sq_eq_dotProduct]⟩

/-- **Combinatorial Cheeger upper bound** ([Chung1997], §2.5, p. 35; [AlonMilman1985]):
`λ'_1 ≤ 2 h'_G` for every finite simple graph `G`. -/
theorem algConnectivity_le_two_mul_isoperimetricNum :
    G.algConnectivity ≤ 2 * G.isoperimetricNum := by
  open Cslib.Probability in
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · simp [G.algConnectivity_eq_zero_of_subsingleton, G.isoperimetricNum_eq_zero_of_subsingleton]
  · let d : ℕ := max G.maxDegree 1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.lt_of_lt_of_le one_pos (le_max_right _ _))
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
    obtain ⟨P, π, hrev, hπ_nz, hmass, hcut, hlin, hsq, hray⟩ :=
      G.maxDegreeWalk_identities (d := d) (Nat.lt_of_lt_of_le one_pos (le_max_right _ _))
        (le_max_left _ _)
    have hsupp : π.support.Nontrivial :=
      let ⟨a, b, hab⟩ := exists_pair_ne V
      ⟨a, (PMF.mem_support_iff π a).2 (hπ_nz a), b, (PMF.mem_support_iff π b).2 (hπ_nz b), hab⟩
    have hgap_lb : G.algConnectivity / d ≤ P.spectralGap π :=
      (MarkovChain.le_spectralGap_iff_of_support_nontrivial hsupp).2 fun f horth hpos => by
        rw [hlin, div_eq_zero_iff] at horth
        rw [hsq, div_pos_iff_of_pos_right hcard_pos] at hpos
        rw [hray f, ← div_div]
        exact div_le_div_of_nonneg_right
          (G.algConnectivity_le_rayleigh (horth.resolve_right hcard_pos.ne')
            ((dotProduct_self_pos_iff f).1 hpos)) hd_pos.le
    have hcond_le : P.conductance π ≤ G.isoperimetricNum / d := by
      rw [le_div_iff₀ hd_pos]
      refine G.le_isoperimetricNum_iff.2 fun A hA_ne hA_2 => ?_
      have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.2 hA_ne.card_pos
      have hrat := (le_div_iff₀ (show 0 < ∑ v ∈ A, (π v).toReal by rw [hmass]; positivity)).2
        (P.conductance_mul_le π ((hmass A).symm ▸ (nat_div_le_half_iff Fintype.card_pos).2 hA_2))
      rw [hcut, le_div_iff₀ (mul_pos hA_pos hd_pos)] at hrat
      linarith
    have hcheeger := hgap_lb.trans (hrev.spectralGap_le_two_mul_conductance.trans
      (mul_le_mul_of_nonneg_left hcond_le zero_le_two))
    rwa [mul_div_assoc', div_le_div_iff_of_pos_right hd_pos] at hcheeger

/-- **Explicit cardinality sweep-cut rounding** ([Chung1997], §2.5, p. 35; [AlonMilman1985]):
for every nonzero `f : V → ℝ` with `∑ v, f v = 0`, there is a sweep threshold cut `S`
(`{v | t ≤ f v}` or `{v | f v ≤ t}`) with `S.Nonempty`, `2 * #S ≤ Fintype.card V`, and
`(#(G.interedges S Sᶜ) / #S : ℝ) ^ 2 ≤ 2 * G.maxDegree * ((f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (f ⬝ᵥ f))`.
-/
theorem exists_card_sweep_cut_le {f : V → ℝ} (horth : ∑ v, f v = 0) (hne : ∃ v, f v ≠ 0) :
    ∃ S : Finset V,
      ((∃ t : ℝ, S = univ.filter fun v => t ≤ f v) ∨
        ∃ t : ℝ, S = univ.filter fun v => f v ≤ t) ∧
      S.Nonempty ∧ 2 * #S ≤ Fintype.card V ∧
      ((#(G.interedges S Sᶜ) : ℝ) / #S) ^ 2 ≤
        2 * G.maxDegree * ((f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (f ⬝ᵥ f)) := by
  open Cslib.Probability in
  have : Nonempty V := ⟨hne.choose⟩
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hnorm_pos : 0 < f ⬝ᵥ f := (dotProduct_self_pos_iff f).2 hne
  let d : ℕ := max G.maxDegree 1
  obtain ⟨P, π, hrev, hπ_nz, hmass, hcut, hlin, hsq, hray⟩ :=
    G.maxDegreeWalk_identities (d := d) (Nat.lt_of_lt_of_le one_pos (le_max_right _ _))
      (le_max_left _ _)
  obtain ⟨S, hthresh, hS_pos, hS_half, -, h2⟩ := hrev.exists_sweep_cut_le
    (by rw [hlin, horth, zero_div]) (by rw [hsq]; positivity)
  refine ⟨S, hthresh.imp (fun ⟨t, h⟩ => ⟨t, by simpa [hπ_nz] using h⟩)
      (fun ⟨t, h⟩ => ⟨t, by simpa [hπ_nz] using h⟩),
    card_pos.1 (Nat.cast_pos.1 ((div_pos_iff_of_pos_right hcard_pos).1 (hmass S ▸ hS_pos))),
    (nat_div_le_half_iff Fintype.card_pos).1 (hmass S ▸ hS_half), ?_⟩
  rcases Nat.eq_zero_or_pos G.maxDegree with hΔ0 | hΔ
  · have hemp : G.interedges S Sᶜ = ∅ := eq_empty_of_forall_notMem fun e he => by
      have := G.degree_pos_of_adj (G.mem_interedges_iff.1 he).2.2
      have := G.degree_le_maxDegree e.1
      omega
    simp [hemp, hΔ0]
  · have hd_eq : d = G.maxDegree := max_eq_left hΔ
    have hΔ_pos : (0 : ℝ) < G.maxDegree := Nat.cast_pos.2 hΔ
    rw [hcut, hray, hd_eq, ← div_div, ← div_div] at h2
    have hsq_le := pow_le_pow_left₀ (by positivity) h2 2
    rw [Real.sq_sqrt (by rw [dotProduct_mulVec_lapMatrix G]; positivity),
      div_pow, div_le_iff₀ (sq_pos_of_pos hΔ_pos)] at hsq_le
    exact hsq_le.trans_eq (by field_simp [hΔ_pos.ne'])

/-- **Combinatorial Cheeger lower bound (product form)** ([Chung1997], §2.5, p. 35;
[AlonMilman1985]): `(h'_G)² ≤ 2 Δ λ'_1` for every finite simple graph `G`. -/
theorem isoperimetricNum_sq_le_two_mul_maxDegree_mul_algConnectivity :
    G.isoperimetricNum ^ 2 ≤ 2 * G.maxDegree * G.algConnectivity := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · simp [G.isoperimetricNum_eq_zero_of_subsingleton, G.algConnectivity_eq_zero_of_subsingleton]
  · have := nonempty_zeroSum_of_nontrivial (V := V)
    rw [algConnectivity, Real.mul_iInf_of_nonneg (by positivity)]
    refine le_ciInf fun ⟨f, horth, hne⟩ => ?_
    obtain ⟨S, -, hne_S, h2_S, hc_S⟩ := G.exists_card_sweep_cut_le horth hne
    exact (pow_le_pow_left₀ G.isoperimetricNum_nonneg
      ((le_div_iff₀ (Nat.cast_pos.2 hne_S.card_pos)).2
        (G.isoperimetricNum_mul_card_le h2_S)) 2).trans hc_S

/-- **Combinatorial Cheeger lower bound (ratio form)** ([Chung1997], §2.5, p. 35; [AlonMilman1985]):
when `0 < G.maxDegree`, `(h'_G)² / (2 Δ) ≤ λ'_1`. -/
theorem isoperimetricNum_sq_div_two_mul_maxDegree_le_algConnectivity (hd : 0 < G.maxDegree) :
    G.isoperimetricNum ^ 2 / (2 * G.maxDegree) ≤ G.algConnectivity :=
  (div_le_iff₀ (by positivity)).2
    (by simpa only [mul_comm (2 * (G.maxDegree : ℝ))] using
      G.isoperimetricNum_sq_le_two_mul_maxDegree_mul_algConnectivity)

/-- For a `d`-regular graph with `0 < d`, `h_G = h'_G / d`. -/
theorem IsRegularOfDegree.conductance_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd_pos : 0 < d) :
    G.conductance = G.isoperimetricNum / d := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [G.conductance_eq_zero_of_eq_bot (Subsingleton.elim _ _),
      G.isoperimetricNum_eq_zero_of_subsingleton, zero_div]
  · have htot : G.totalVol = d * Fintype.card V := by
      simpa only [totalVol, card_univ] using hd.vol_eq univ
    have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
    have hne_bot : G ≠ ⊥ := fun h => hd_pos.ne'
      ((hd.degree_eq _).symm.trans (G.degree_eq_zero_of_eq_bot h (Classical.arbitrary V)))
    refine le_antisymm ((le_div_iff₀ hd_real).2 (G.le_isoperimetricNum_iff.2 fun S _ h2 => ?_))
      ((G.le_conductance_iff hne_bot).2 fun S _ h2 => ?_)
    · have h := G.conductance_mul_vol_le (S := S)
        (by rw [hd.vol_eq, htot, Nat.mul_left_comm]; exact Nat.mul_le_mul_left d h2)
      rw [hd.vol_eq, Nat.cast_mul] at h
      linarith
    · rw [hd.vol_eq, htot, Nat.mul_left_comm] at h2
      have h := G.isoperimetricNum_mul_card_le (Nat.le_of_mul_le_mul_left h2 hd_pos)
      rw [hd.vol_eq, Nat.cast_mul, div_mul_eq_mul_div, div_le_iff₀ hd_real]
      nlinarith

/-- For a `d`-regular graph with `0 < d`, `λ_G = λ'_1 / d`. -/
theorem IsRegularOfDegree.normSpectralGap_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd_pos : 0 < d) :
    G.normSpectralGap = G.algConnectivity / d := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [G.normSpectralGap_eq_zero_of_eq_bot (Subsingleton.elim _ _),
      G.algConnectivity_eq_zero_of_subsingleton, zero_div]
  · have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
    have hne_bot : G ≠ ⊥ := fun h => hd_pos.ne'
      ((hd.degree_eq _).symm.trans (G.degree_eq_zero_of_eq_bot h (Classical.arbitrary V)))
    have := nonempty_zeroSum_of_nontrivial (V := V)
    have hray (f : V → ℝ) : G.normRayleigh f = (f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)) / (f ⬝ᵥ f) / d := by
      simp only [normRayleigh, hd.degree_eq, ← sum_mul, div_div, dotProduct, sq]
    refine le_antisymm ((le_div_iff₀ hd_real).2 (le_ciInf fun ⟨f, horth, hne⟩ => ?_))
      ((G.le_normSpectralGap_iff hne_bot).2 fun f horth_d hpos_d => ?_)
    · have hle := G.normSpectralGap_le_normRayleigh (f := f)
        (by simp only [hd.degree_eq, ← sum_mul, horth, zero_mul])
        (by simp only [hd.degree_eq, ← sum_mul, sum_sq_eq_dotProduct]
            exact mul_pos ((dotProduct_self_pos_iff f).2 hne) hd_real)
      rwa [hray, le_div_iff₀ hd_real] at hle
    · simp only [hd.degree_eq, ← sum_mul, sum_sq_eq_dotProduct] at horth_d hpos_d
      rw [hray]
      exact div_le_div_of_nonneg_right (G.algConnectivity_le_rayleigh
        ((mul_eq_zero.1 horth_d).resolve_right hd_real.ne')
        ((dotProduct_self_pos_iff f).1 (pos_of_mul_pos_left hpos_d hd_real.le))) hd_real.le

end CombinatorialCheeger

end SimpleGraph
