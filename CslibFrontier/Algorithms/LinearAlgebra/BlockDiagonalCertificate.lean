/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate
public import CslibFrontier.Foundations.Analysis.ODE.TransferFunction
import Mathlib.Data.List.GetD

/-!
# Transfer functions of block-diagonal realizations, with a kernel-checked partition

If the state matrix `A` of an LTI system `ẋ = A x + B u`, `y = C x + D u` is block diagonal for a
partition of the states, the system is a parallel connection of its blocks: they share the input,
their outputs add, and the transfer function is

  `H s = D + Σₖ Cₖ (s I - Aₖ)⁻¹ Bₖ`,

where `Aₖ`, `Bₖ` and `Cₖ` are the rows and columns of `A`, `B` and `C` on the states of block `k`
(`LTISystem.transferFunction_eq_sum_restrict`). No condition is needed on `B`, `C` or `D`. The
identity holds wherever `s I - A` is invertible; at an eigenvalue of `A` the inverse in
`LTISystem.transferFunction` is the junk value `0`, and the two sides differ in general.

A partition is a list `parts` of lists of states. Each part is listed in an order of its own
choosing (`LTISystem.restrict`), so a realization that is block diagonal only after a permutation
of its states is handled by listing the permutation as data, without reordering the realization.

## The kernel check

For a rational model `G : Cslib.LinearAlgebra.RatLTI n m p`, `RatLTI.blockCheck G parts` checks
that every state occurs exactly once in `parts` and that the nonzero entries of each row of `A` of
a state of a part lie in the columns of that part. It reads each row of `A` once and compares
indices only; there is no matrix arithmetic. Acceptance gives the identity above for
`G.toSystem`, with the blocks `G.restrict` read from the rows of `G`
(`RatLTI.transferFunction_eq_sum_restrict`).

Blocks with equal data have equal transfer functions. `RatLTI.groupCheck G groups` checks, in
addition, that the parts of each `RatLTI.BlockGroup` restrict to its model, so that
`H s = D + Σ_g m_g • H_g s` with `m_g` the number of parts of the group
(`RatLTI.transferFunction_eq_sum_groups`). The degree of each `H_g` is the size of its block, not
the size of `A`.

## Main definitions

* `Cslib.ForMathlib.LTISystem.restrict`: the subsystem on a list of states, without feedthrough.
* `Cslib.LinearAlgebra.RatLTI.restrict`, `RatLTI.blockCheck`, `RatLTI.BlockGroup`,
  `RatLTI.groupCheck`.

## Main results

* `Cslib.ForMathlib.LTISystem.transferFunction_eq_sum_restrict`: the block decomposition of the
  transfer function.
* `Cslib.LinearAlgebra.RatLTI.toSystem_restrict`, `RatLTI.transferFunction_eq_sum_restrict`,
  `RatLTI.transferFunction_eq_sum_groups`: the checked forms.
-/

public section

open Matrix LTISystem

namespace Cslib.ForMathlib.LTISystem

variable {σ m p : Type*} [Fintype σ] [DecidableEq σ]

/-- The **subsystem on the states listed in `b`**, in that order: the rows and columns of `A`, the
rows of `B` and the columns of `C` on those states, and no feedthrough. -/
@[expose] noncomputable def restrict (S : LTISystem σ m p) (b : List σ) :
    LTISystem (Fin b.length) m p where
  A := S.A.submatrix b.get b.get
  B := S.B.submatrix b.get id
  C := S.C.submatrix id b.get
  D := 0

/-- The selection matrix of the states listed in `b`. -/
private abbrev sel (b : List σ) : Matrix (Fin b.length) σ ℂ := (1 : Matrix σ σ ℂ).submatrix b.get id

private theorem sel_mul {τ : Type*} (b : List σ) (N : Matrix σ τ ℂ) :
    sel b * N = N.submatrix b.get id := by
  simpa using (submatrix_mul (1 : Matrix σ σ ℂ) N b.get id id Function.bijective_id).symm

private theorem mul_sel_transpose {τ : Type*} (b : List σ) (N : Matrix τ σ ℂ) :
    N * (sel b)ᵀ = N.submatrix id b.get := by
  rw [transpose_submatrix, transpose_one]
  simpa using (submatrix_mul N (1 : Matrix σ σ ℂ) id id b.get Function.bijective_id).symm

private theorem sel_mul_sel_transpose {b : List σ} (hb : b.Nodup) : sel b * (sel b)ᵀ = 1 := by
  rw [mul_sel_transpose, submatrix_submatrix]
  exact submatrix_one _ (List.nodup_iff_injective_get.1 hb)

omit [Fintype σ] in
private theorem transpose_sel_mul_sel (b : List σ) :
    (sel b)ᵀ * sel b = diagonal fun i => ((b.count i : ℕ) : ℂ) := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [transpose_apply, submatrix_apply, id_eq, Matrix.one_apply, List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem b fun x => (if x = i then (1 : ℂ) else 0) * if x = j then 1 else 0]
  split_ifs with hij
  · subst hij
    have e : ∀ x, ((if x = i then (1 : ℂ) else 0) * if x = i then 1 else 0) =
        if x = i then 1 else 0 := fun x => by split_ifs <;> simp
    simp only [e]
    simpa using List.sum_map_ite_eq b (fun _ => (1 : ℂ)) (fun _ => 0) i
  · refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    by_cases hy : y = i
    · subst hy; simp [hij]
    · simp [hy]

omit [Fintype σ] in
private theorem list_sum_diagonal {ι : Type*} (L : List ι) (d : ι → σ → ℂ) :
    (L.map fun b => diagonal (d b)).sum = diagonal fun i => (L.map fun b => d b i).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [ih, diagonal_add]

omit [DecidableEq σ] in
private theorem mul_list_sum_mul {ι τ υ : Type*} (L : List ι)
    (f : ι → Matrix σ σ ℂ) (P : Matrix τ σ ℂ) (Q : Matrix σ υ ℂ) :
    P * (L.map f).sum * Q = (L.map fun b => P * f b * Q).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [Matrix.mul_add, Matrix.add_mul, ih]

/-- Helper for block-diagonal realizations: on each block `b ∈ parts`, `s I - A_b` intertwines
with `s I - A` via `sel b` and has right inverse `sel b * M⁻¹ * (sel b)ᵀ` (hence is invertible). -/
private theorem block_intertwine (S : LTISystem σ m p) {parts : List (List σ)}
    (hcount : ∀ i, parts.flatten.count i = 1)
    (hblock : ∀ b ∈ parts, ∀ i ∈ b, ∀ j, S.A i j ≠ 0 → j ∈ b) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix σ σ ℂ) - S.A.map (algebraMap ℝ ℂ)))
    {b : List σ} (hb : b ∈ parts) :
    let M := s • (1 : Matrix σ σ ℂ) - S.A.map (algebraMap ℝ ℂ)
    let Mb := s • (1 : Matrix (Fin b.length) (Fin b.length) ℂ) -
      (restrict S b).A.map (algebraMap ℝ ℂ)
    Mb * sel b = sel b * M ∧ Mb * (sel b * M⁻¹ * (sel b)ᵀ) = 1 := by
  intro M Mb
  obtain ⟨hnodup, hdisj⟩ :=
    List.nodup_flatten.1 (List.nodup_iff_count_le_one.2 fun i => (hcount i).le)
  have hiff : ∀ i j, S.A i j ≠ 0 → (i ∈ b ↔ j ∈ b) := by
    intro i j hij
    refine ⟨fun hi => hblock b hb i hi j hij, fun hj => ?_⟩
    obtain ⟨b', hb', hi'⟩ := List.mem_flatten.1 (List.count_pos_iff.1 (by rw [hcount i]; omega))
    by_cases e : b = b'
    · exact e ▸ hi'
    · exact absurd (hblock b' hb' i hi' j hij) (hdisj.forall hb hb' e hj)
  have hcomm : M * ((sel b)ᵀ * sel b) = (sel b)ᵀ * sel b * M := by
    rw [transpose_sel_mul_sel]
    ext i j
    rw [mul_diagonal, diagonal_mul, (hnodup b hb).count, (hnodup b hb).count]
    by_cases hij : i = j
    · subst hij; ring
    · by_cases hA : S.A i j = 0
      · simp [M, hij, hA]
      · have := hiff i j hA
        by_cases hi : i ∈ b
        · simp [hi, this.1 hi]
        · simp [hi, mt this.2 hi]
  have hMinv : M * M⁻¹ = 1 := mul_nonsing_inv M ((isUnit_iff_isUnit_det M).1 hs)
  have hinj := List.nodup_iff_injective_get.1 (hnodup b hb)
  have hMb : Mb = sel b * M * (sel b)ᵀ := by
    rw [mul_sel_transpose, sel_mul, submatrix_submatrix]
    ext k l
    have hinj' : ∀ k l : Fin b.length, b[(k : ℕ)] = b[(l : ℕ)] ↔ k = l :=
      fun k l => hinj.eq_iff
    simp [Mb, M, restrict, Matrix.one_apply, hinj']
  have hint : Mb * sel b = sel b * M := by
    rw [hMb, Matrix.mul_assoc (sel b * M), Matrix.mul_assoc (sel b) M, hcomm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, sel_mul_sel_transpose (hnodup b hb), Matrix.one_mul]
  refine ⟨hint, ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hint, Matrix.mul_assoc (sel b), hMinv,
    Matrix.mul_one, sel_mul_sel_transpose (hnodup b hb)]

/-- **The transfer function of a block-diagonal realization is the sum of those of its blocks.**
If every state occurs exactly once in `parts` and every nonzero entry `A i j` with `i` in a part
has `j` in the same part, then at every `s` where `s I - A` is invertible,
`H s = D + Σₖ Hₖ s`, with `Hₖ` the transfer function of the subsystem `S.restrict bₖ` on the
`k`-th part. -/
theorem transferFunction_eq_sum_restrict (S : LTISystem σ m p) {parts : List (List σ)}
    (hcount : ∀ i, parts.flatten.count i = 1)
    (hblock : ∀ b ∈ parts, ∀ i ∈ b, ∀ j, S.A i j ≠ 0 → j ∈ b) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix σ σ ℂ) - S.A.map (algebraMap ℝ ℂ))) :
    S.transferFunction s = S.D.map (algebraMap ℝ ℂ) +
      (parts.map fun b => (restrict S b).transferFunction s).sum := by
  set M := s • (1 : Matrix σ σ ℂ) - S.A.map (algebraMap ℝ ℂ) with hM
  have hMinv : M * M⁻¹ = 1 := mul_nonsing_inv M ((isUnit_iff_isUnit_det M).1 hs)
  -- Each block of `s I - A` is invertible, and the selection intertwines the inverses.
  have hkey : ∀ b ∈ parts, sel b * M⁻¹ =
      (s • (1 : Matrix (Fin b.length) (Fin b.length) ℂ) -
        (restrict S b).A.map (algebraMap ℝ ℂ))⁻¹ * sel b := by
    intro b hb
    set Mb := s • (1 : Matrix (Fin b.length) (Fin b.length) ℂ) -
      (restrict S b).A.map (algebraMap ℝ ℂ)
    obtain ⟨hint, hright⟩ := block_intertwine S hcount hblock hs hb
    have hleft : Mb⁻¹ * Mb = 1 := nonsing_inv_mul Mb (isUnit_det_of_right_inverse hright)
    calc sel b * M⁻¹ = Mb⁻¹ * Mb * sel b * M⁻¹ := by rw [hleft, Matrix.one_mul]
      _ = Mb⁻¹ * sel b := by
        rw [Matrix.mul_assoc Mb⁻¹, hint, ← Matrix.mul_assoc, Matrix.mul_assoc _ M, hMinv,
          Matrix.mul_one]
  -- The projections sum to the identity.
  have hsum : (parts.map fun b => (sel b)ᵀ * sel b).sum = 1 := by
    simp_rw [transpose_sel_mul_sel]
    rw [list_sum_diagonal, ← diagonal_one]
    congr 1
    funext i
    have := congrArg (Nat.cast (R := ℂ)) (List.count_flatten.symm.trans (hcount i))
    simpa [Nat.cast_list_sum, List.map_map, Function.comp_def] using this
  have hC := mul_list_sum_mul parts (fun b => (sel b)ᵀ * sel b) (S.C.map (algebraMap ℝ ℂ))
    (M⁻¹ * S.B.map (algebraMap ℝ ℂ))
  rw [hsum] at hC
  rw [transferFunction, add_comm]
  congr 1
  simp only [Matrix.mul_one, ← Matrix.mul_assoc] at hC
  change S.C.map (algebraMap ℝ ℂ) * M⁻¹ * S.B.map (algebraMap ℝ ℂ) = _
  rw [hC]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  rw [Matrix.mul_assoc (S.C.map _ * (sel b)ᵀ) (sel b) M⁻¹, hkey b hb, mul_sel_transpose,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (sel b), sel_mul]
  simp [transferFunction, restrict, submatrix_map]

end Cslib.ForMathlib.LTISystem

namespace Cslib.LinearAlgebra.RatLTI

open Cslib.ForMathlib.LTISystem (block_intertwine)

variable {n m p : ℕ}

/-- The **submodel of `G` on the states listed in `b`**, in that order: the rows of `A`, `B` and
the columns of `A`, `C` on those states, and no feedthrough. -/
@[expose] def restrict (G : RatLTI n m p) (b : List (Fin n)) : RatLTI b.length m p where
  A := b.map fun i => b.map fun j => (G.A.getD i.val []).getD j.val 0
  B := b.map fun i => G.B.getD i.val []
  C := G.C.map fun row => b.map fun j => row.getD j.val 0
  D := []

/-- The real system of the submodel is the subsystem of the real system. -/
theorem toSystem_restrict (G : RatLTI n m p) (b : List (Fin n)) :
    (G.restrict b).toSystem = Cslib.ForMathlib.LTISystem.restrict G.toSystem b := by
  simp only [toSystem, restrict, Cslib.ForMathlib.LTISystem.restrict, LTISystem.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j
  · simp [List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD]
  · simp only [map_apply, Mathlib.Tactic.Matrix.ofLists_apply,
      Mathlib.Tactic.Matrix.ofList_apply, submatrix_apply, id_eq, List.get_eq_getElem,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases G.C[(i : ℕ)]? <;> simp
  · simp

/-- **The block-structure check.** Every state occurs exactly once in `parts`, and for every state
`i` of a part `b`, every nonzero entry of the row `i` of `A` is in a column of `b`. -/
@[expose] def blockCheck (G : RatLTI n m p) (parts : List (List (Fin n))) : Bool :=
  (List.finRange n).all (fun i => parts.flatten.count i == 1) &&
    parts.all fun b => b.all fun i =>
      (G.A.getD i.val []).zipIdx.all fun e => e.1 == 0 || b.any fun j => j.val == e.2

private theorem of_blockCheck {G : RatLTI n m p} {parts : List (List (Fin n))}
    (h : G.blockCheck parts = true) :
    (∀ i, parts.flatten.count i = 1) ∧
      ∀ b ∈ parts, ∀ i ∈ b, ∀ j, G.toSystem.A i j ≠ 0 → j ∈ b := by
  simp only [blockCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq, Bool.or_eq_true, List.any_eq_true] at h
  refine ⟨h.1, fun b hb i hi j hj => ?_⟩
  simp only [toSystem, map_apply, Mathlib.Tactic.Matrix.ofLists_apply,
    Mathlib.Tactic.Matrix.ofList_apply, ne_eq, Rat.cast_eq_zero] at hj
  rw [List.getD_eq_getElem?_getD (l := G.A.getD i.val [])] at hj
  cases ha : (G.A.getD i [])[(j : ℕ)]? with
  | none => rw [ha, Option.getD_none] at hj; exact absurd rfl hj
  | some a =>
  rw [ha, Option.getD_some] at hj
  rcases h.2 b hb i hi (a, j) (List.mem_zipIdx_iff_getElem?.2 ha) with h0 | ⟨j', hj', e⟩
  · exact absurd h0 hj
  · exact (Fin.ext e) ▸ hj'

/-- **The transfer function of a model accepted by `blockCheck` is the sum of those of its
blocks**, at every `s` where `s I - A` is invertible: `H s = D + Σₖ Hₖ s`, with `Hₖ` the
transfer function of the submodel `G.restrict` on the `k`-th part. -/
theorem transferFunction_eq_sum_restrict (G : RatLTI n m p) {parts : List (List (Fin n))}
    (h : G.blockCheck parts = true) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) - G.toSystem.A.map (algebraMap ℝ ℂ))) :
    G.toSystem.transferFunction s = G.toSystem.D.map (algebraMap ℝ ℂ) +
      (parts.map fun b => (G.restrict b).toSystem.transferFunction s).sum := by
  obtain ⟨hcount, hblock⟩ := of_blockCheck h
  simp only [toSystem_restrict]
  exact Cslib.ForMathlib.LTISystem.transferFunction_eq_sum_restrict G.toSystem hcount hblock hs

/-- A **group of blocks with a common model**: parts of the state of a model, each of which should
restrict to `model`, a model with `k` states. -/
structure BlockGroup (n m p : ℕ) where
  /-- The number of states of each block of the group. -/
  k : ℕ
  /-- The common model of the blocks. -/
  model : RatLTI k m p
  /-- The parts of the state, one per block. -/
  parts : List (List (Fin n))

/-- **The group check.** `blockCheck` for the parts of all groups, and every part `b` of a group
has `k` states and its submodel `G.restrict b` has the rows of the group's model. The submodel
has `b.length` states and the model `k`; the rows are compared only once `b.length = k` is
checked. -/
@[expose] def groupCheck (G : RatLTI n m p) (groups : List (BlockGroup n m p)) : Bool :=
  G.blockCheck (groups.flatMap BlockGroup.parts) &&
    groups.all fun g => g.parts.all fun b =>
      b.length == g.k && (G.restrict b).A == g.model.A && (G.restrict b).B == g.model.B &&
        (G.restrict b).C == g.model.C && (G.restrict b).D == g.model.D

/-- **Equal blocks add up.** If `groupCheck` accepts, then at every `s` where `s I - A` is
invertible, `H s = D + Σ_g m_g • H_g s`, where `H_g` is the transfer function of the model of the
group `g` and `m_g` its number of parts. -/
theorem transferFunction_eq_sum_groups (G : RatLTI n m p) {groups : List (BlockGroup n m p)}
    (h : G.groupCheck groups = true) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) - G.toSystem.A.map (algebraMap ℝ ℂ))) :
    G.toSystem.transferFunction s = G.toSystem.D.map (algebraMap ℝ ℂ) +
      (groups.map fun g => g.parts.length • g.model.toSystem.transferFunction s).sum := by
  simp only [groupCheck, Bool.and_eq_true] at h
  rw [G.transferFunction_eq_sum_restrict h.1 hs]
  simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  simp only [Function.comp_apply]
  rw [← List.sum_replicate, ← List.map_const']
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hk, hA⟩, hB⟩, hC⟩, hD⟩ := h.2 g hg b hb
  obtain ⟨k, ⟨A, B, C, D⟩, parts⟩ := g
  simp only at hk hA hB hC hD ⊢
  subst hk hA hB hC hD
  rfl

/-- **Invertibility of a group's model.** If `groupCheck` accepts and `s I - A` is invertible,
then `s I - A_g` is invertible for every nonempty group `g ∈ groups`. -/
theorem isUnit_model_of_groupCheck (G : RatLTI n m p) {groups : List (BlockGroup n m p)}
    (h : G.groupCheck groups = true) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) - G.toSystem.A.map (algebraMap ℝ ℂ)))
    {g : BlockGroup n m p} (hg : g ∈ groups) (hne : g.parts ≠ []) :
    IsUnit (s • (1 : Matrix (Fin g.k) (Fin g.k) ℂ) - g.model.toSystem.A.map (algebraMap ℝ ℂ)) := by
  simp only [groupCheck, Bool.and_eq_true] at h
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil g.parts hne
  obtain ⟨hcount, hblock⟩ := of_blockCheck h.1
  have hunit : IsUnit (s • (1 : Matrix (Fin b.length) (Fin b.length) ℂ) -
      (Cslib.ForMathlib.LTISystem.restrict G.toSystem b).A.map (algebraMap ℝ ℂ)) :=
    (isUnit_iff_isUnit_det _).2
      (isUnit_det_of_right_inverse
        (block_intertwine G.toSystem hcount hblock hs (List.mem_flatMap.2 ⟨g, hg, hb⟩)).2)
  rw [← toSystem_restrict] at hunit
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hk, hA⟩, -⟩, -⟩, -⟩ := h.2 g hg b hb
  obtain ⟨k, ⟨A, B, C, D⟩, parts⟩ := g
  simp only at hk hA ⊢
  subst hk
  simpa only [toSystem, hA] using hunit

end Cslib.LinearAlgebra.RatLTI
