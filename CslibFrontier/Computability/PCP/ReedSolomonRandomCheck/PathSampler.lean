/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonProofTree
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.FieldTheory.Finite.Coordinates
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Probability.PMF.Uniform

/-!
# Fair-bit path sampler for additive Reed–Solomon proof trees

Defines the tape budget `reedSolomonTapeBudget` and the recursive fair-bit path sampler
`AdditiveReedSolomonPath.sampler` for additive Reed–Solomon proof trees, together with its
fair-coin query-cost bounds (`isCostBounded_sampler`, `queriesSatisfy_sampler`,
`isQueryBounded_sampler`), equivalence with the uniform recursive law (`sample_of_large`), and
full support (`mem_support_sample`).
The complete fixed-width tape space has size at most `2^k * (2 * (k + 1))^4`.
-/

public section

namespace Cslib.PCP

open Code Module

/-- Fair-bit budget for the additive Reed–Solomon verifier at root rank `k`.
The same width suffices for encoded replay on a uniform tape. -/
@[expose] def reedSolomonTapeBudget (k : ℕ) : ℕ := k + 4 * Nat.clog 2 (k - 5)

/-- The complete tape space for the rank-`k` sampler is at most a quartic factor larger
than the field of size `2 ^ k`. This also bounds the padded tape space at small ranks. -/
theorem two_pow_reedSolomonTapeBudget_le (k : ℕ) :
    2 ^ reedSolomonTapeBudget k ≤ 2 ^ k * (2 * (k + 1)) ^ 4 := by
  rw [reedSolomonTapeBudget, pow_add, Nat.mul_comm 4, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    ((Nat.two_pow_clog_two_le _).trans (Nat.mul_le_mul_left _ (by omega))) _)

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

namespace AdditiveReedSolomonPath

/-- Draw one fair coefficient per basis vector and add the selected vectors. -/
@[expose] noncomputable def uniformBasisBits {S : Submodule (ZMod 2) F} {n : ℕ}
    (basis : Basis (Fin n) (ZMod 2) S) : ProbComp S :=
  PFunctor.FreeM.map (BinaryField.fieldOfBits basis) (BitString.sampleList n)

/-- Sampling fair bits and decoding them is exactly uniform on the label space. -/
theorem eval_uniformBasisBits {S : Submodule (ZMod 2) F} [Fintype S] {n : ℕ}
    (basis : Basis (Fin n) (ZMod 2) S) :
    ProbComp.eval (uniformBasisBits basis) = Probability.PMF.uniformOfFintype S := by
  unfold uniformBasisBits
  rw [ProbComp.eval_freeMMap, BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
  let decode := (BitString.toZModSpace (Fin n)).toEquiv.trans basis.equivFun.symm.toEquiv
  have hdecode : (decode : BitString n → S) = BinaryField.fieldOfBits basis ∘ List.ofFn := by
    funext bits
    rw [Function.comp_apply, BinaryField.fieldOfBits, BinaryField.ofBits]
    simp only [List.getD_ofFn]
    exact basis.equivFun_symm_apply (BitString.toZModSpace (Fin n) bits)
  rw [← hdecode]
  exact Probability.PMF.uniformOfFintype_map_equiv decode

/-- Basis of the selected coordinates of an independent family, ordered by parent index. -/
@[expose] noncomputable def basisSpanIndices {k : ℕ} {v : Fin k → F}
    (hv : LinearIndependent (ZMod 2) v) (indices : Finset (Fin k)) :
    Basis (Fin indices.card) (ZMod 2) (Submodule.span (ZMod 2) (v '' (indices : Set (Fin k)))) :=
  let restricted := Basis.span (hv.comp _ Subtype.val_injective)
  let ordered := restricted.reindex (indices.orderIsoOfFin rfl).toEquiv.symm
  ordered.map (LinearEquiv.ofEq _ _ (congrArg (Submodule.span (ZMod 2))
    (Set.image_eq_range v (indices : Set (Fin k))).symm))

/-- The basis vector at a label coordinate is the corresponding selected parent vector. -/
theorem coe_basisSpanIndices_apply {k : ℕ} {v : Fin k → F}
    (hv : LinearIndependent (ZMod 2) v) (indices : Finset (Fin k)) (i : Fin indices.card) :
    (basisSpanIndices hv indices i : F) = v (indices.orderEmbOfFin rfl i) := by
  simp [basisSpanIndices, Basis.reindex_apply]

/-- At each internal node, sample a fair row-or-column choice, then a uniformly random
label of that kind from the corresponding segment of the current ordered basis. -/
@[expose] noncomputable def sampler [FiniteDimensional (ZMod 2) F] (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) : ProbComp (AdditiveReedSolomonPath bases L) :=
  open Classical in
  if hsmall : finrank (ZMod 2) L ≤ 6 then pure (.leaf hsmall) else
    have hlarge : 7 ≤ finrank (ZMod 2) L := by omega
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    let k := finrank (ZMod 2) L
    let v : Fin k → F := Subtype.val ∘ bases L
    have hv : LinearIndependent (ZMod 2) v :=
      (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    let rowBasis := basisSpanIndices hv (Finset.Ici (⟨k / 2, by omega⟩ : Fin k))
    let columnBasis := basisSpanIndices hv (Finset.Iio (⟨k / 2 + 2, by omega⟩ : Fin k))
    PFunctor.FreeM.bind (ProbComp.uniform Bool) fun row =>
      if row then
        PFunctor.FreeM.bind (uniformBasisBits (S := split.rowLabels) rowBasis) fun label =>
          AdditiveReedSolomonPath.row hlarge label <$> sampler bases (split.rowSpace label)
      else
        PFunctor.FreeM.bind (uniformBasisBits (S := split.columnLabels) columnBasis) fun x =>
          AdditiveReedSolomonPath.column hlarge x <$> sampler bases split.columnSpace
termination_by finrank (ZMod 2) L
decreasing_by
  · exact (finrank_children_lt_of_reedSolomonSplitOfSubmodule bases L hlarge).1 label
  · exact (finrank_children_lt_of_reedSolomonSplitOfSubmodule bases L hlarge).2

private theorem uniform_basis_cost {G : Type} [Field G] [Algebra (ZMod 2) G]
    (cost : ℕ → ℕ) {S : Submodule (ZMod 2) G} {n : ℕ} (basis : Basis (Fin n) (ZMod 2) S) :
    OracleComp.IsCostBounded cost (uniformBasisBits basis) (finrank (ZMod 2) S * cost 1) := by
  rw [uniformBasisBits, PFunctor.FreeM.map_eq_map, OracleComp.isCostBounded_map_iff,
    finrank_eq_card_basis basis, Fintype.card_fin]
  exact BitString.isCostBounded_sampleList cost _

/-- The logarithmic depth bound drops by at least one at a child of a recursive split. -/
theorem child_clog_lt {k d : ℕ} (hk : 7 ≤ k) (hd : d ≤ k / 2 + 3) :
    Nat.clog 2 (d - 5) + 1 ≤ Nat.clog 2 (k - 5) := by
  rw [Nat.clog_of_two_le (by decide : 1 < 2) (show 2 ≤ k - 5 by omega)]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) _

/-- After the branch bit, the remaining budget pays for `m` label bits and a child of
dimension `d`. The drop in the depth bound pays for at most four extra bits at this split. -/
theorem label_add_child_budget_le {k d m : ℕ} (hk : 7 ≤ k) (hd : d ≤ k / 2 + 3)
    (hlocal : 1 + m + d ≤ k + 4) :
    m + reedSolomonTapeBudget d ≤ reedSolomonTapeBudget k - 1 := by
  have hdepth := child_clog_lt hk hd
  unfold reedSolomonTapeBudget
  omega

/-- Charge each sampling request by its index. Every request has index `1` and draws a fair bit. -/
theorem isCostBounded_sampler {G : Type} [Field G] [Algebra (ZMod 2) G]
    (cost : ℕ → ℕ)
    [FiniteDimensional (ZMod 2) G] (bases : ReedSolomonBases G) (L : Submodule (ZMod 2) G) :
    OracleComp.IsCostBounded cost (sampler bases L)
      (reedSolomonTapeBudget (finrank (ZMod 2) L) * cost 1) := by
  classical
  fun_induction sampler bases L with
  | case1 L hsmall => exact .pure _ _
  | case2 L hsmall hk split k v hv rowBasis columnBasis ihRow ihCol =>
    obtain ⟨hrowLabels, hcolLabels⟩ := finrank_reedSolomonSplitOfBasis_labels v hv (by omega)
    obtain ⟨_, _, _, _, hrows, hcolumns⟩ :=
      reedSolomon_row_column_domains_of_submodule bases L hk
    have hb : OracleComp.IsCostBounded cost (ProbComp.uniform Bool) (cost 1) :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query 1)
    simp only [PFunctor.FreeM.bind_eq_bind]
    have hbudget : reedSolomonTapeBudget k = 1 + (reedSolomonTapeBudget k - 1) := by
      unfold reedSolomonTapeBudget
      omega
    rw [hbudget, Nat.add_mul, Nat.one_mul]
    refine hb.bind fun row => ?_
    cases row
    · simp only [Bool.false_eq_true, ite_false]
      refine ((uniform_basis_cost cost _).bind fun _ =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr ihCol).mono ?_
      rw [show finrank (ZMod 2) split.columnLabels = _ from hcolLabels,
        show finrank (ZMod 2) split.columnSpace = k - k / 2 from hcolumns, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (label_add_child_budget_le hk (by omega) (by omega))
    · simp only [ite_true]
      have hrec (label : split.rowLabels) :
          OracleComp.IsCostBounded cost
            (AdditiveReedSolomonPath.row hk label <$> sampler bases (split.rowSpace label))
            (reedSolomonTapeBudget (k / 2 + 3) * cost 1) := by
        apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
        have h := ihRow label
        rwa [show finrank (ZMod 2) (split.rowSpace label) = k / 2 + 3 from hrows label] at h
      refine ((uniform_basis_cost cost _).bind hrec).mono ?_
      rw [show finrank (ZMod 2) split.rowLabels = _ from hrowLabels, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (label_add_child_budget_le hk le_rfl (by omega))

/-- The sampler makes only binary requests, each of which draws one fair bit. -/
theorem queriesSatisfy_sampler {G : Type} [Field G] [Algebra (ZMod 2) G]
    [FiniteDimensional (ZMod 2) G] (bases : ReedSolomonBases G) (L : Submodule (ZMod 2) G) :
    OracleComp.QueriesSatisfy (· = 1) (sampler bases L) := by
  classical
  simpa only [OracleComp.QueriesSatisfy, ite_true, Nat.mul_zero] using
    isCostBounded_sampler (fun q => @ite ℕ (q = 1) (Classical.propDecidable _) 0 1) bases L

/-- Along any path the sampler draws at most `k + 4 * clog₂(k - 5)` fair bits,
where `k` is the input dimension. -/
theorem isQueryBounded_sampler {G : Type} [Field G] [Algebra (ZMod 2) G]
    [FiniteDimensional (ZMod 2) G] (bases : ReedSolomonBases G) (L : Submodule (ZMod 2) G) :
    (sampler bases L).IsQueryBounded (reedSolomonTapeBudget (finrank (ZMod 2) L)) := by
  simpa only [Nat.mul_one] using isCostBounded_sampler (fun _ => 1) bases L

/-- The law of the recursive fair-branch and uniform-label sampler. -/
@[expose] noncomputable def sample [FiniteDimensional (ZMod 2) F] (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) : PMF (AdditiveReedSolomonPath bases L) :=
  ProbComp.eval (sampler bases L)

/-- At an internal node the fair-bit implementation agrees with the recursive
finite-uniform law of Definition 6.7. -/
theorem sample_of_large [FiniteDimensional (ZMod 2) F] (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F)
    (hlarge : 7 ≤ finrank (ZMod 2) L) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    sample bases L = (Probability.PMF.uniformOfFintype Bool).bind fun row =>
      if row then
        (Probability.PMF.uniformOfFintype split.rowLabels).bind fun label =>
          (sample bases (split.rowSpace label)).map (.row hlarge label)
      else
        (Probability.PMF.uniformOfFintype split.columnLabels).bind fun x =>
          (sample bases split.columnSpace).map (.column hlarge x) := by
  classical
  intro split
  let : Finite F := Module.finite_of_finite (ZMod 2)
  unfold sample
  conv_lhs => rw [sampler]
  rw [dite_eq_right (by omega : ¬finrank (ZMod 2) L ≤ 6)]
  simp only [ProbComp.eval_freeMBind, ProbComp.eval_uniform]
  congr 1
  funext row
  cases row
  · simp only [Bool.false_eq_true, ite_false, ProbComp.eval_freeMBind, ProbComp.eval_map]
    congr 1
    exact @eval_uniformBasisBits F _ _ split.columnLabels (Fintype.ofFinite _) _ _
  · simp only [ite_true, ProbComp.eval_freeMBind, ProbComp.eval_map]
    congr 1
    exact @eval_uniformBasisBits F _ _ split.rowLabels (Fintype.ofFinite _) _ _

/-- Every valid path has positive probability under the recursive sampler. -/
theorem mem_support_sample [FiniteDimensional (ZMod 2) F] {bases : ReedSolomonBases F}
    {L : Submodule (ZMod 2) F} (path : AdditiveReedSolomonPath bases L) :
    path ∈ (sample bases L).support := by
  let : Finite F := Module.finite_of_finite (ZMod 2)
  induction path with
  | leaf hsmall =>
    unfold sample
    rw [sampler, dite_eq_left hsmall, ProbComp.eval_pure]
    exact PMF.mem_support_pure_iff _ _ |>.mpr rfl
  | row hlarge label path ih =>
    rw [sample_of_large bases _ hlarge, PMF.mem_support_bind_iff]
    refine ⟨true, Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    simp only [ite_true, PMF.mem_support_bind_iff]
    exact ⟨label, @Probability.PMF.mem_support_uniformOfFintype _ (Fintype.ofFinite _) _ label,
      (PMF.mem_support_map_iff _ _ _).2 ⟨path, ih, rfl⟩⟩
  | column hlarge x path ih =>
    rw [sample_of_large bases _ hlarge, PMF.mem_support_bind_iff]
    refine ⟨false, Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    simp only [Bool.false_eq_true, ite_false, PMF.mem_support_bind_iff]
    exact ⟨x, @Probability.PMF.mem_support_uniformOfFintype _ (Fintype.ofFinite _) _ x,
      (PMF.mem_support_map_iff _ _ _).2 ⟨path, ih, rfl⟩⟩

end AdditiveReedSolomonPath

end Cslib.PCP
