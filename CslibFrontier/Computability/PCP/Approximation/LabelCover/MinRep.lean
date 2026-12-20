/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CMMSA
public import CslibFrontier.Computability.PCP.Approximation.LabelCover
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import CslibFrontier.Foundations.Data.Finset.Average
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Weighted Min-Rep: from Label Cover to CMMSA

A library reduction, adapting the Min-Rep problem [Kortsarz2001], turns a Label Cover instance into
an instance of CMMSA [Hirahara2022, Section II.B, p. 974] (`Cslib.Complexity.GapCMMSA`). For an
instance with `m` edges, left labels `β` and right labels `γ`:

* there is a variable `x_{u,a}` for each left end `u` of an edge and each label `a : β`, of weight
  the degree of `u`, and a variable `y_{v,b}` for each right end `v` and each `b : γ`, of weight
  the degree of `v` (with padding, described below);
* each edge `e` from `u` to `v` with projection `π` gives the monotone DNF
  `φ_e = ⋁_a (x_{u,a} ∧ y_{v,π a})`, with `2 |β|` literals;
* the threshold is `θ = 2m`.

A labelling satisfying every edge selects one variable per vertex, of total weight `2m`
(`minRep_mem_yes`). Conversely, let an assignment of weight at most `2gm` satisfy every `φ_e`, and
let `A_u` and `B_v` be the labels it selects at the vertices. Labelling every vertex uniformly at
random from its selected labels satisfies each edge `e` from `u` to `v` with probability at least
`1 / (|A_u| |B_v|)`. The degree weights make `∑_e (|A_u| + |B_v|)` at most the weight `2gm`, and
the tangent line of `t ↦ 4 / t²` at `t = 2g` turns this into an expected `m / g²` satisfied edges.
So a Label Cover instance of value at most `δ < 1 / g²` gives a no-instance (`minRep_mem_no`).

**Variable layout.** The left ends of the edges are listed with multiplicity (`srcs`), and so are
the right ends (`dsts`). Every entry of these lists gets a block of `nβ` (respectively `nγ`)
variables, so the instance has `m (nβ + nγ)` variables: a vertex of degree `d` gets `d` blocks.
The formulas use only the block at the vertex's first occurrence (`blockVar`). The other `d - 1`
blocks are padding: their variables weigh `d` like the used ones, appear in no formula and are
never needed. Only ends of edges get variables, so every weight is positive, as
`CMMSAInstance.WellFormed` requires. An instance with no edges maps to a fixed yes-instance with
threshold `1`. Labels are numbered through fixed equivalences `β ≃ Fin nβ` and `γ ≃ Fin nγ`.

The construction and the gap-preservation argument are library results adapting the Min-Rep idea
to CMMSA, with proportion `σ = 1` and a constant gap `g`. The paper's hardness of CMMSA, for
`g = Δ^ε` and `σ = Δ^{-ε}`, needs Label Cover with polynomially small soundness [Hirahara2022,
Section II.B] and is not proved here.

## Main definitions

* `Cslib.PCP.Encoded.LabelCoverMinRep.minRep`: the CMMSA instance of a Label Cover instance.

## Main results

* `Cslib.PCP.Encoded.LabelCoverMinRep.wellFormed_minRep`: the output is well formed, with at most
  `2 nβ` literals per formula.
* `Cslib.PCP.Encoded.LabelCoverMinRep.minRep_mem_yes`: satisfiable instances give yes-instances.
* `Cslib.PCP.Encoded.LabelCoverMinRep.minRep_mem_no`: instances of value at most `δ < 1 / g²`
  give no-instances for the gap `g` and the proportion `1`.
* `Cslib.PCP.Encoded.LabelCoverMinRep.isPolyTime_minRep`: the construction is polynomial-time.
* `Cslib.Complexity.polyTimeReducible_GapLabelCover_GapCMMSA`: the reduction.
* `Cslib.Complexity.exists_GapCMMSA_npHard`: for every constant gap `g ≥ 1` some literal bound `Δ`
  makes `GapCMMSA Δ g 1` NP-hard.

## References

* [G. Kortsarz, *On the hardness of approximating spanners*][Kortsarz2001]
* [S. Hirahara, *NP-Hardness of Learning Programs and Partial MCSP*][Hirahara2022]
-/

public section

namespace Cslib.PCP.Encoded.LabelCoverMinRep

open Cslib.Complexity Cslib.Logic.PL Finset Turing.MultiTapeTM

/-! ### The construction -/

/-- The variable of the label `a` of the vertex `u` in the block of the vertex list `L` starting
at `off`, with `n` labels per entry: the block at the first occurrence of `u` in `L`. -/
@[expose] def blockVar (L : List ℕ) (off n u a : ℕ) : ℕ :=
  off + L.idxOf u * n + a

/-- The weights of the blocks of the vertex list `L`, with `n` labels per entry: one block of `n`
variables for every entry of `L`, repeated vertices included, each weighing the number of
occurrences of its vertex in `L`. Only the block at a vertex's first occurrence is used by
`blockVar`. -/
@[expose] def blockWeights (L : List ℕ) (n : ℕ) : List ℕ :=
  (List.range (L.length * n)).map fun k => L.count (L.getD (k / n) 0)

section Ends

variable {C : Type}

/-- The left ends of the edges, with multiplicity. -/
@[expose] def srcs (G : Graph C) : List ℕ :=
  G.edges.map Edge.src

/-- The right ends of the edges, with multiplicity. -/
@[expose] def dsts (G : Graph C) : List ℕ :=
  G.edges.map Edge.dst

end Ends

variable {β γ : Type} {nβ nγ : ℕ} (eβ : β ≃ Fin nβ) (eγ : γ ≃ Fin nγ)

/-- The formula `⋁_a (x_{u,a} ∧ y_{v,π a})` of an edge from `u` to `v` with projection `π`. -/
@[expose] def formula (G : Graph (β → γ)) (d : Edge (β → γ)) : DNF ℕ :=
  (List.finRange nβ).map fun a : Fin nβ =>
    [(blockVar (srcs G) 0 nβ d.src a, true),
      (blockVar (dsts G) ((srcs G).length * nβ) nγ d.dst (eγ (d.constraint (eβ.symm a))), true)]

/-- The **weighted Min-Rep** instance of a Label Cover instance: one block of degree-weighted
variables per edge end (so `m (nβ + nγ)` variables, the blocks after a vertex's first occurrence
appearing in no formula), one formula per edge and the threshold `2m` (or `1` without edges). -/
@[expose] def minRep (G : Graph (β → γ)) : CMMSAInstance where
  weights := blockWeights (srcs G) nβ ++ blockWeights (dsts G) nγ
  threshold := max (2 * G.edges.length) 1
  formulas := G.edges.map (formula eβ eγ G)

/-! ### Variables and weights -/

theorem length_blockWeights (L : List ℕ) (n : ℕ) : (blockWeights L n).length = L.length * n := by
  simp [blockWeights]

theorem length_srcs {C : Type} (G : Graph C) : (srcs G).length = G.edges.length :=
  List.length_map _

theorem length_dsts {C : Type} (G : Graph C) : (dsts G).length = G.edges.length :=
  List.length_map _

/-- The weight of the variable of the label `a` of the `k`-th vertex is that vertex's degree. -/
theorem getD_blockWeights {L : List ℕ} {n k a : ℕ} (hk : k < L.length) (ha : a < n) :
    (blockWeights L n).getD (k * n + a) 0 = L.count L[k] := by
  rw [List.getD_eq_getElem _ _ (by nlinarith [length_blockWeights L n])]
  simp only [blockWeights, List.getElem_map, List.getElem_range, Nat.mul_add_div_of_lt _ ha,
    List.getD_eq_getElem _ _ hk]

theorem pos_of_mem_blockWeights {L : List ℕ} {n w : ℕ} (hw : w ∈ blockWeights L n) : 0 < w := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
  rw [List.getD_eq_getElem _ _
    (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using List.mem_range.1 hk))]
  exact List.count_pos_iff.2 (List.getElem_mem _)

theorem blockVar_lt {L : List ℕ} {off n u a : ℕ} (hu : u ∈ L) (ha : a < n) :
    blockVar L off n u a < off + L.length * n := by
  unfold blockVar
  nlinarith [List.idxOf_lt_length_of_mem hu]

theorem mem_srcs {C : Type} {G : Graph C} {d : Edge C} (hd : d ∈ G.edges) : d.src ∈ srcs G :=
  List.mem_map_of_mem hd

theorem mem_dsts {C : Type} {G : Graph C} {d : Edge C} (hd : d ∈ G.edges) : d.dst ∈ dsts G :=
  List.mem_map_of_mem hd

/-- A left variable weighs the degree of its vertex. -/
theorem getD_weights_left {G : Graph (β → γ)} {u a : ℕ} (hu : u ∈ srcs G) (ha : a < nβ) :
    (minRep eβ eγ G).weights.getD (blockVar (srcs G) 0 nβ u a) 0 = (srcs G).count u := by
  rw [minRep, List.getD_append _ _ _ _
    (by simpa [length_blockWeights] using blockVar_lt (off := 0) hu ha)]
  simpa only [blockVar, zero_add, List.getElem_idxOf] using
    getD_blockWeights (List.idxOf_lt_length_of_mem hu) ha

/-- A right variable weighs the degree of its vertex. -/
theorem getD_weights_right {G : Graph (β → γ)} {v b : ℕ} (hv : v ∈ dsts G) (hb : b < nγ) :
    (minRep eβ eγ G).weights.getD (blockVar (dsts G) ((srcs G).length * nβ) nγ v b) 0 =
      (dsts G).count v := by
  rw [minRep, List.getD_append_right _ _ _ _
    (length_blockWeights .. ▸ Nat.le_add_right_of_le (Nat.le_add_right ..))]
  simpa only [length_blockWeights, blockVar, add_assoc, Nat.add_sub_cancel_left,
    List.getElem_idxOf] using getD_blockWeights (List.idxOf_lt_length_of_mem hv) hb

/-- The formula of an edge holds exactly when some label of its left end and its projection at its
right end are both selected. -/
theorem eval_formula (G : Graph (β → γ)) (d : Edge (β → γ)) (T : Finset ℕ) :
    (formula eβ eγ G d).eval (fun i => decide (i ∈ T)) = true ↔ ∃ a : Fin nβ,
      blockVar (srcs G) 0 nβ d.src a ∈ T ∧
        blockVar (dsts G) ((srcs G).length * nβ) nγ d.dst (eγ (d.constraint (eβ.symm a))) ∈ T := by
  simp [formula, DNF.eval_eq_true_iff, Term.eval_eq_true_iff]

/-! ### Well-formedness and completeness -/

theorem length_flatten_formula (G : Graph (β → γ)) (d : Edge (β → γ)) :
    (formula eβ eγ G d).flatten.length = 2 * nβ := by
  simp [formula, List.length_flatten, Function.comp_def, List.sum_replicate, Nat.mul_comm]

/-- **The output is well formed**, with `2 nβ` literal occurrences per formula. -/
theorem wellFormed_minRep [Nonempty β] (G : Graph (β → γ)) :
    (minRep eβ eγ G).WellFormed (2 * nβ) where
  weight_pos _ hw := (List.mem_append.1 hw).elim pos_of_mem_blockWeights pos_of_mem_blockWeights
  threshold_pos := lt_max_of_lt_right Nat.zero_lt_one
  formula_ne_nil := by
    simp [minRep, formula, (Fin.pos_iff_nonempty.2 ⟨eβ (Classical.arbitrary β)⟩).ne']
  term_ne_nil := by simp [minRep, formula]
  monotone := by simp [minRep, formula]
  var_lt _ hφ _ ht _ hl := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hφ
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
    simp only [minRep, List.length_append, length_blockWeights, List.mem_cons, List.not_mem_nil,
      or_false] at hl ⊢
    rcases hl with rfl | rfl
    · exact (blockVar_lt (off := 0) (mem_srcs hd) a.isLt).trans_le (by omega)
    · exact blockVar_lt (mem_dsts hd) (eγ (d.constraint (eβ.symm a))).isLt
  length_flatten_le _ hφ :=
    let ⟨_, _, h⟩ := List.mem_map.1 hφ
    h ▸ (length_flatten_formula ..).le

/-- **Completeness.** A satisfiable Label Cover instance gives a yes-instance: selecting the
variable of the label of every end of an edge costs `2m`. -/
theorem minRep_mem_yes [Nonempty β] [DecidableEq γ] {G : Graph (β → γ)} {Δ : ℕ} {g σ : ℝ}
    (hG : (G.toGraph projectionEval).Satisfiable) (hΔ : 2 * nβ ≤ Δ) :
    minRep eβ eγ G ∈ (GapCMMSA Δ g σ).yes := by
  obtain ⟨ℓ, r, h⟩ := (satisfiable_toGraph_projectionEval_iff G).1 hG
  let left := (srcs G).toFinset.image fun u => blockVar (srcs G) 0 nβ u (eβ (ℓ u))
  let right := (dsts G).toFinset.image fun v =>
    blockVar (dsts G) ((srcs G).length * nβ) nγ v (eγ (r v))
  refine mem_yes_GapCMMSA.2 ⟨(wellFormed_minRep eβ eγ G).mono hΔ, left ∪ right, ?_, ?_, ?_⟩
  · intro x hx
    simp only [minRep, Finset.mem_range, List.length_append, length_blockWeights, left, right,
      Finset.mem_union, Finset.mem_image, List.mem_toFinset] at hx ⊢
    rcases hx with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
    · exact (blockVar_lt (off := 0) hu (eβ (ℓ u)).isLt).trans_le (by omega)
    · exact blockVar_lt hv (eγ (r v)).isLt
  · refine ((Nat.le_add_right _ _).trans_eq (Finset.sum_union_inter ..)).trans
      (le_max_of_le_left (two_mul G.edges.length ▸ Nat.add_le_add
        ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans_eq <| by
          rw [Finset.sum_congr rfl fun u hu => getD_weights_left eβ eγ (List.mem_toFinset.1 hu)
            (eβ (ℓ u)).isLt, List.sum_toFinset_count_eq_length, length_srcs])
        ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans_eq <| by
          rw [Finset.sum_congr rfl fun v hv => getD_weights_right eβ eγ (List.mem_toFinset.1 hv)
            (eγ (r v)).isLt, List.sum_toFinset_count_eq_length, length_dsts])))
  · simp only [minRep, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      eval_formula]
    exact fun d hd => ⟨eβ (ℓ d.src),
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 (mem_srcs hd))),
      Finset.mem_union_right _ (by
        rw [Equiv.symm_apply_apply, h d hd]
        exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 (mem_dsts hd)))⟩

/-! ### Soundness -/

/-- The labels of the vertex `u` that the assignment `T` selects in a block. -/
private def labels (T : Finset ℕ) (L : List ℕ) (off n u : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun a => blockVar L off n u a ∈ T

/-- Summed with degree multiplicities, the selected labels of a block weigh at most the selected
variables of the block. -/
private theorem sum_count_mul_card_labels_le (T : Finset ℕ) (L : List ℕ) (off n : ℕ)
    (w : ℕ → ℕ) (hw : ∀ u ∈ L, ∀ a < n, w (blockVar L off n u a) = L.count u) :
    ∑ u ∈ L.toFinset, L.count u * #(labels T L off n u) ≤
      ∑ x ∈ T.filter fun x => off ≤ x ∧ x < off + L.length * n, w x := by
  let S := L.toFinset.sigma (labels T L off n)
  calc ∑ u ∈ L.toFinset, L.count u * #(labels T L off n u)
      = ∑ u ∈ L.toFinset, ∑ a ∈ labels T L off n u, w (blockVar L off n u a) :=
        Finset.sum_congr rfl fun u hu => by
          rw [Finset.sum_congr rfl fun (a : Fin n) _ => hw u (List.mem_toFinset.1 hu) a a.isLt,
            Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ p ∈ S, w (blockVar L off n p.1 p.2) :=
        (Finset.sum_sigma L.toFinset (labels T L off n) fun p => w (blockVar L off n p.1 p.2)).symm
    _ = ∑ x ∈ S.image fun p => blockVar L off n p.1 p.2, w x :=
        (Finset.sum_image fun ⟨u, a⟩ hua ⟨v, b⟩ _ h => by
          obtain ⟨hidx, hab⟩ := Nat.mul_add_inj_right (a₁ := L.idxOf u) (a₂ := L.idxOf v)
            a.isLt b.isLt (Nat.add_left_cancel (by simpa only [blockVar, Nat.add_assoc] using h))
          exact Sigma.ext ((List.idxOf_inj (List.mem_toFinset.1 (Finset.mem_sigma.1 hua).1)).1 hidx)
            (heq_of_eq (Fin.ext hab))).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset fun x hx => by
        obtain ⟨⟨u, a⟩, hp, rfl⟩ := Finset.mem_image.1 hx
        simp only [S, Finset.mem_sigma, List.mem_toFinset, labels, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp
        exact Finset.mem_filter.2 ⟨hp.2, Nat.le_add_right_of_le (Nat.le_add_right ..),
          blockVar_lt hp.1 a.isLt⟩

/-- A sum over the edges of a function of their left ends, grouped by vertex. -/
private theorem sum_edges_eq {C : Type} (G : Graph C) (p : Edge C → ℕ) (F : ℕ → ℕ) :
    ∑ i : Fin G.edges.length, F (p (G.edges.get i)) =
      ∑ u ∈ (G.edges.map p).toFinset, (G.edges.map p).count u * F u :=
  (Fin.sum_univ_fun_getElem G.edges fun d => F (p d)).trans
    (by simpa only [List.map_map, Function.comp_def, smul_eq_mul] using
      Finset.sum_list_map_count (G.edges.map p) F)

/-- **The degree weights pay for the selected labels**: the selected labels at the two ends of
the edges, summed over the edges, weigh at most the assignment. -/
private theorem sum_card_labels_le (G : Graph (β → γ)) (T : Finset ℕ) :
    ∑ i : Fin G.edges.length, (#(labels T (srcs G) 0 nβ (G.edges.get i).src) +
      #(labels T (dsts G) ((srcs G).length * nβ) nγ (G.edges.get i).dst)) ≤
        (minRep eβ eγ G).weight T := by
  let w x := (minRep eβ eγ G).weights.getD x 0
  rw [Finset.sum_add_distrib, sum_edges_eq G Edge.src (fun u => #(labels T (srcs G) 0 nβ u)),
    sum_edges_eq G Edge.dst (fun v => #(labels T (dsts G) ((srcs G).length * nβ) nγ v))]
  refine (add_le_add
    (sum_count_mul_card_labels_le T (srcs G) 0 nβ w fun _ hu _ ha => getD_weights_left eβ eγ hu ha)
    (sum_count_mul_card_labels_le T (dsts G) ((srcs G).length * nβ) nγ w
      fun _ hv _ hb => getD_weights_right eβ eγ hv hb)).trans ?_
  rw [CMMSAInstance.weight,
    ← Finset.sum_filter_add_sum_filter_not T fun x => 0 ≤ x ∧ x < 0 + (srcs G).length * nβ]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset
    (Finset.monotone_filter_right T fun _ _ => by omega))

/-- **Averaging over random labellings.** If every index `i` has a pair of labels in `A (s i)`
and `B (t i)` satisfying `P i`, some choice of labels satisfies at least
`∑ 1 / (|A (s i)| |B (t i)|)` of the indices. -/
private theorem exists_labelling_ge {ι V W α α' : Type} [Fintype ι] [Finite α] [Nonempty α]
    [Finite α'] [Nonempty α'] (s : ι → V) (t : ι → W)
    (A : V → Finset α) (B : W → Finset α')
    (P : ι → α → α' → Prop) [∀ i a b, Decidable (P i a b)]
    (hP : ∀ i, ∃ a ∈ A (s i), ∃ b ∈ B (t i), P i a b) :
    ∃ (f : V → α) (h : W → α'), ∑ i, (1 / (#(A (s i)) * #(B (t i))) : ℝ) ≤
      #(Finset.univ.filter fun i => P i (f (s i)) (h (t i))) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite α'
  let unif {X : Type} (S : Finset X) (x : X) : ℝ := if x ∈ S then 1 / (#S : ℝ) else 0
  have hsum {X : Type} [Fintype X] (S : Finset X) : ∑ x : X, unif S x ≤ 1 := by
    simpa [unif, Finset.sum_ite_mem, div_eq_mul_inv] using
      div_le_one_of_le₀ (le_refl (#S : ℝ)) (Nat.cast_nonneg _)
  let W₁ (i : ι) (a : α) : ℝ := ∑ b : α', unif (B (t i)) b * if P i a b then 1 else 0
  obtain ⟨f, hf⟩ := Finset.exists_choice_sum_le s W₁ (fun _ _ => by positivity)
    (fun v => unif (A v)) (fun _ _ => by positivity) fun _ => hsum _
  obtain ⟨h, hh⟩ := Finset.exists_choice_sum_le t (fun i b => if P i (f (s i)) b then 1 else 0)
    (fun _ _ => by positivity) (fun w => unif (B w)) (fun _ _ => by positivity) fun _ => hsum _
  refine ⟨f, h, (Finset.sum_le_sum fun i _ => ?_).trans (hf.trans hh) |>.trans_eq (by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero])⟩
  obtain ⟨a, ha, b, hb, hPab⟩ := hP i
  calc (1 / (#(A (s i)) * #(B (t i))) : ℝ)
      = unif (A (s i)) a * (unif (B (t i)) b * if P i a b then 1 else 0) := by
        simp [unif, ha, hb, hPab, mul_comm]
    _ ≤ unif (A (s i)) a * W₁ i a := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun b' => unif (B (t i)) b' * if P i a b' then 1 else 0)
          (fun _ _ => by positivity) (Finset.mem_univ b)) (by positivity)
    _ ≤ ∑ a' : α, unif (A (s i)) a' * W₁ i a' :=
        Finset.single_le_sum (f := fun a' => unif (A (s i)) a' * W₁ i a')
          (fun _ _ => by positivity) (Finset.mem_univ a)

/-- **Jensen's inequality for `1 / (ab)`, through its tangent line**: positive pairs whose sums
add up to at most `2gm` have `∑ 1 / (a_i b_i) ≥ m / g²`. -/
private theorem card_div_le_sum_one_div {ι : Type} [Fintype ι] {a b : ι → ℝ} {g : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hg : 0 < g)
    (hsum : ∑ i, (a i + b i) ≤ g * (2 * Fintype.card ι)) :
    Fintype.card ι / g ^ 2 ≤ ∑ i, 1 / (a i * b i) := by
  refine le_trans (b := ∑ i, (3 * g - (a i + b i)) / g ^ 3) ?_ (Finset.sum_le_sum fun i _ => ?_)
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hg 2]
  · rw [div_le_div_iff₀ (by positivity) (mul_pos (ha i) (hb i))]
    rcases le_or_gt (a i + b i) (3 * g) with h | h
    · nlinarith [mul_nonneg (sq_nonneg (a i + b i - 2 * g))
          (by linarith [ha i, hb i] : (0 : ℝ) ≤ a i + b i + g),
        mul_nonneg (sq_nonneg (a i - b i)) (sub_nonneg.2 h)]
    · nlinarith [mul_pos (ha i) (hb i), pow_pos hg 3]

/-- **Soundness.** A Label Cover instance of value at most `δ < 1 / g²` gives a no-instance with
gap `g` and proportion `1`: every assignment of weight at most `2gm` falsifies some formula. -/
theorem minRep_mem_no [Nonempty β] [Nonempty γ] [DecidableEq γ] {G : Graph (β → γ)} {Δ : ℕ}
    {g δ : ℝ}
    (hΔ : 2 * nβ ≤ Δ) (hg : 1 ≤ g) (hδ : δ < 1 / g ^ 2)
    (hG : 1 - (G.toGraph projectionEval).unsatVal ≤ δ) :
    minRep eβ eγ G ∈ (GapCMMSA Δ g 1).no := by
  refine mem_no_GapCMMSA_one.2 ⟨(wellFormed_minRep eβ eγ G).mono hΔ, hg, fun T _ hT => ?_⟩
  by_contra hall
  simp only [not_exists, not_and, Bool.not_eq_false] at hall
  let A := labels T (srcs G) 0 nβ
  let B := labels T (dsts G) ((srcs G).length * nβ) nγ
  have hsat (i : Fin G.edges.length) : ∃ a ∈ A (G.edges.get i).src, ∃ b ∈ B (G.edges.get i).dst,
      (G.edges.get i).constraint (eβ.symm a) = eγ.symm b :=
    let ⟨a, ha, hb⟩ := (eval_formula eβ eγ G _ T).1
      (hall _ (List.mem_map_of_mem (List.get_mem G.edges i)))
    ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, (eγ.symm_apply_apply _).symm⟩
  rcases Nat.eq_zero_or_pos G.edges.length with hm | hm
  · have : IsEmpty (Fin G.edges.length) := ⟨fun i => (Nat.not_lt_zero i.val (hm ▸ i.isLt)).elim⟩
    rw [ConstraintGraph.unsatVal_of_isEmpty (G.toGraph projectionEval)] at hG
    linarith [div_le_one_of_le₀ (one_le_pow₀ hg) (by positivity : (0 : ℝ) ≤ g ^ 2)]
  have : Nonempty (Fin nβ) := ⟨eβ (Classical.arbitrary β)⟩
  have : Nonempty (Fin nγ) := ⟨eγ (Classical.arbitrary γ)⟩
  obtain ⟨f, h, hfh⟩ := exists_labelling_ge (fun i : Fin G.edges.length => (G.edges.get i).src)
    (fun i => (G.edges.get i).dst) A B
    (fun i a b => (G.edges.get i).constraint (eβ.symm a) = eγ.symm b) hsat
  have hsat_le := (card_filter_satisfies_le_mul_one_sub_unsatVal G
      (fun x => eβ.symm (f x)) (fun x => eγ.symm (h x))).trans
    (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _))
  have hweight : ((minRep eβ eγ G).weight T : ℝ) ≤ g * (2 * G.edges.length) := by
    simpa [minRep, max_eq_left (by omega : 1 ≤ 2 * G.edges.length)] using hT
  have hjensen := card_div_le_sum_one_div (ι := Fin G.edges.length) (g := g)
    (a := fun i => (#(A (G.edges.get i).src) : ℝ)) (b := fun i => (#(B (G.edges.get i).dst) : ℝ))
    (fun i => match hsat i with | ⟨a, ha, _⟩ => Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, ha⟩))
    (fun i => match hsat i with | ⟨_, _, b, hb, _⟩ => Nat.cast_pos.2 (Finset.card_pos.2 ⟨b, hb⟩))
    (by linarith)
    (Fintype.card_fin _ ▸ le_trans (by exact_mod_cast sum_card_labels_le eβ eγ G T) hweight)
  exact (mul_one_div (G.edges.length : ℝ) (g ^ 2) ▸
      mul_lt_mul_of_pos_left hδ (Nat.cast_pos.2 hm)).not_ge
    ((Fintype.card_fin _ ▸ hjensen).trans (hfh.trans hsat_le))

/-! ### Running time -/

section Runtime

variable [Finite β] [Finite γ] {encC : (β → γ) ↪ List Bool}

/-- **The Min-Rep construction is polynomial-time** for fixed finite label sets. The unary vertex
numbers of the input bound the variable numbers, and the input's edge list bounds the unary
weights and threshold. -/
@[fun_prop]
theorem isPolyTime_minRep :
    ComputableInPolyTime (minRep eβ eγ) (Graph.encoding encC) CMMSAInstance.encoding := by
  have hbw (L : Graph (β → γ) → List ℕ)
      (hL : ComputableInPolyTime L (Graph.encoding encC) (encList encUnary)) (n : ℕ) :
      ComputableInPolyTime (fun G => blockWeights (L G) n) (Graph.encoding encC)
        (encList encUnary) := by
    simp only [blockWeights, List.count_eq_countP]
    polytime
  have hformula :
      ComputableInPolyTime (fun p : Graph (β → γ) × Edge (β → γ) => formula eβ eγ p.1 p.2)
      (encProd (Graph.encoding encC) (Edge.encoding encC)) (encDNFOver encNat) :=
    ComputableInPolyTime.mapConst _ fun a _ => by
      have := (ComputableInPolyTime.of_finite (encIn := encC) (encOut := encUnary)
        fun π : β → γ => (eγ (π (eβ.symm a)) : ℕ)).comp
        (by polytime : ComputableInPolyTime (fun p : Graph (β → γ) × Edge (β → γ) => p.2.constraint)
          (encProd (Graph.encoding encC) (Edge.encoding encC)) encC)
      polytime [blockVar, srcs, dsts]
  have := hbw (srcs (C := β → γ)) (by polytime [srcs]) nβ
  have := hbw (dsts (C := β → γ)) (by polytime [dsts]) nγ
  polytime [minRep]

end Runtime

end Cslib.PCP.Encoded.LabelCoverMinRep

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- **Weighted Min-Rep reduction**, a library reduction adapting the Min-Rep problem
[Kortsarz2001]: perfect-completeness Label Cover of soundness
`δ < 1 / g²` reduces to CMMSA with at most `2 |β|` literals per formula, gap `g` and proportion
`1`. -/
theorem polyTimeReducible_GapLabelCover_GapCMMSA {β γ : Type} [Fintype β] [Finite γ]
    [Nonempty β] [Nonempty γ] [DecidableEq γ] (encC : (β → γ) ↪ List Bool) {g δ : ℝ}
    (hg : 1 ≤ g) (hδ : δ < 1 / g ^ 2) :
    PromiseProblem.PolyTimeReducible (Graph.encoding encC) CMMSAInstance.encoding
      (GapLabelCover β γ 1 δ) (GapCMMSA (2 * Fintype.card β) g 1) := by
  let eβ := Fintype.equivFin β
  let eγ := Finite.equivFin γ
  refine ⟨LabelCoverMinRep.minRep eβ eγ, LabelCoverMinRep.isPolyTime_minRep eβ eγ,
    fun G hG => LabelCoverMinRep.minRep_mem_yes eβ eγ
      ((ConstraintGraph.unsatVal_eq_zero_iff _).1 (le_antisymm
        (by linarith [PromiseProblem.mem_yes_gapMax.mp hG]) (ConstraintGraph.unsatVal_nonneg _)))
      le_rfl,
    fun G hG => LabelCoverMinRep.minRep_mem_no eβ eγ le_rfl hg hδ
      (PromiseProblem.mem_no_gapMax.mp hG).1⟩

/-- **CMMSA is NP-hard for every constant gap**: for every `g ≥ 1` there is a bound `Δ` on the
literals of each formula for which `GapCMMSA Δ g 1` is NP-hard, by weighted Min-Rep from
small-soundness Label Cover (`exists_GapLabelCover_npHard`). -/
theorem exists_GapCMMSA_npHard {g : ℝ} (hg : 1 ≤ g) :
    ∃ Δ : ℕ, PromiseProblem.NPHard CMMSAInstance.encoding (GapCMMSA Δ g 1) := by
  have hg2 : 1 ≤ g ^ 2 := one_le_pow₀ hg
  obtain ⟨k, -, hk⟩ := exists_GapLabelCover_npHard (δ := 1 / (2 * g ^ 2)) (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith))
  exact ⟨_, hk.trans (polyTimeReducible_GapLabelCover_GapCMMSA _ hg
    ((div_lt_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)))⟩

end Cslib.Complexity
