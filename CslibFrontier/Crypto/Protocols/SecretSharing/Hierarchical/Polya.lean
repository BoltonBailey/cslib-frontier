/-
Copyright (c) 2026 Phillipp Schoppmann, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical
public import CslibFrontier.Foundations.Data.Polynomial.BirkhoffInterpolation
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Real-Field Pólya Characterization for Birkhoff Hierarchical Secret Sharing

This module is a real-field intermediate step toward Tassa's finite-field Birkhoff hierarchical
threshold secret-sharing scheme (TCC 2004 / *Journal of Cryptology*, 2007; #10772). It bridges the
real Birkhoff homogeneous-uniqueness step
(`Cslib.ForMathlib.Polynomial.Birkhoff.eq_zero_of_polya_no_supported_odd`) to the algebraic and
`MonotoneSpanProgram` core in `CslibFrontier/Crypto/Protocols/SecretSharing/Hierarchical.lean`.

## Scope

This module proves the general combinatorial Pólya subset/violation lemmas, the field-agnostic
minimal-violation kernel-polynomial rejection step, real Birkhoff matrix nonsingularity, and the
exact `MonotoneSpanProgram` acceptance characterization over `ℝ`. Because Tassa's scheme operates
over a finite prime field `GF(p)`, the results here are intermediate steps (not a registered cited
headline); finite-field prime-threshold determinant bounds and `AccessScheme` / `PMF` privacy
bridges are in
`CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical.PrimeField`,
and sharing/reconstruction efficiency certificates in
`CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical.Efficiency`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.polyaAccessStructure`: monotone
  `AccessStructure Party` of coalitions satisfying `PolyaSatisfied k level`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.singleRowIncidence`: the `m × k` binary
  incidence matrix with a single `true` entry per row at column `level i`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.polyaCondition_singleRowIncidence_iff`:
  equivalence between `Cslib.ForMathlib.Polynomial.Birkhoff.PolyaCondition` on `singleRowIncidence`
  and `PolyaSatisfied`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.noSupportedOdd_singleRowIncidence`:
  monotone levels produce no supported odd sequences.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.polyaSatisfied_comp_equiv`: transfer of
  `PolyaSatisfied k` along an equivalence `α ≃ T`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.det_birkhoffMatrix_ne_zero_real`:
  single-row (`singleRowIncidence`) real Birkhoff matrix nonsingularity under Pólya + no supported
  odd sequences (a step toward #10772, not multi-condition Atkinson–Sharma).
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.det_birkhoffMatrix_ne_zero_real_monotone`:
  real Birkhoff matrix nonsingularity for injective points with monotone levels.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.exists_card_subset_polyaSatisfied`:
  every `PolyaSatisfied k level` coalition contains a size-`k` subset satisfying
  `PolyaSatisfied k level`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.exists_minimal_polya_violation`:
  every Pólya-violating coalition has a minimal violating threshold `r < k` whose prefix
  `S.filter (level · ≤ r)` has exact cardinality `r` and satisfies `PolyaSatisfied r`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.polyaSatisfied_cons_zero`:
  prepending a level-`0` node to a `PolyaSatisfied r` tuple satisfies `PolyaSatisfied (r + 1)`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.not_accepts_birkhoffMSP_of_isUnit_cons_zero`:
  over any field `F`, invertibility of the `(r + 1) × (r + 1)` Birkhoff matrix obtained by
  prepending `(0, 0)` to `S.filter (level · ≤ r)` certifies
  `¬ (birkhoffMSP tailDim pt level).Accepts S`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.accepts_birkhoffMSP_real_of_polya`:
  real-field Pólya sufficiency for `birkhoffMSP` (no positivity required; step toward #10772).
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.accepts_birkhoffMSP_real_iff_polya`:
  real-field `PolyaSatisfied` acceptance characterization for `birkhoffMSP` over positive monotone
  points (step toward #10772).
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMSP_accessStructure_real_eq_polya`:
  `birkhoffMSP` over positive monotone real points recognizes `polyaAccessStructure` (step toward
  #10772).

## References

Plain-prose references (no primary-source section or theorem locators verified directly; not
registered as a cited headline):

* K. Atkinson and A. Sharma, *A partial characterization of poised Hermite–Birkhoff interpolation
  problems*, 1969.
* T. Tassa, *Hierarchical Threshold Secret Sharing*, TCC 2004 / *Journal of Cryptology*, 2007.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Hierarchical

open Cslib.Circuits Polynomial Cslib.ForMathlib.Polynomial.Birkhoff
open scoped Matrix

/-! ### Pólya access structure and single-row incidence matrices -/

/-- The monotone access structure of coalitions satisfying the Pólya condition
`PolyaSatisfied k level`. -/
@[expose] def polyaAccessStructure {Party : Type*} (k : ℕ) (level : Party → ℕ) :
    AccessStructure Party where
  authorized := PolyaSatisfied k level
  mono _ _ hst h r hr := (h r hr).trans (Finset.card_le_card (Finset.filter_subset_filter _ hst))

@[simp]
theorem polyaAccessStructure_authorized_iff {Party : Type*} (k : ℕ) (level : Party → ℕ)
    (S : Finset Party) :
    (polyaAccessStructure k level).authorized S ↔ PolyaSatisfied k level S :=
  Iff.rfl

/-- The `m × k` binary Birkhoff incidence matrix assigning each row `i` a single `true` entry at
column `level i` (if `level i < k`). -/
@[expose] def singleRowIncidence {m : ℕ} (k : ℕ) (level : Fin m → ℕ) : Fin m → Fin k → Bool :=
  fun i j => decide (j.val = level i)

/-- `PolyaCondition` for `singleRowIncidence k level` is equivalent to `PolyaSatisfied k level` on
`Finset.univ`. -/
theorem polyaCondition_singleRowIncidence_iff {m k : ℕ} (level : Fin m → ℕ) :
    PolyaCondition (singleRowIncidence k level) ↔ PolyaSatisfied k level Finset.univ :=
  forall₂_congr fun r hr => iff_of_eq <| congrArg (r + 1 ≤ ·) <|
    Finset.card_bij (fun p _ => p.1)
      (fun p hp => by grind [singleRowIncidence])
      (fun p₁ hp₁ p₂ hp₂ heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, singleRowIncidence,
          decide_eq_true_eq] at hp₁ hp₂
        exact Prod.ext heq (Fin.ext (hp₁.2.trans (heq ▸ hp₂.2).symm)))
      (fun i hi => ⟨(i, ⟨level i, by grind⟩), by grind [singleRowIncidence], rfl⟩)

/-- When `level : Fin m → ℕ` is monotone non-decreasing, `singleRowIncidence k level` has no
supported sequences at all, and in particular satisfies `NoSupportedOddSequences`. -/
theorem noSupportedOdd_singleRowIncidence {m k : ℕ} {level : Fin m → ℕ}
    (hmono : Monotone level) :
    NoSupportedOddSequences (singleRowIncidence k level) := by
  rintro i j₁ j₂ ⟨hjle, htrue, _, _⟩ ⟨_, ⟨i₂, r₂, hi₂, hr₂, hE₂⟩⟩
  have hE1 := htrue j₁ le_rfl hjle
  have := hmono hi₂.le
  grind [singleRowIncidence, Fin.lt_def]

/-- Transfer of `PolyaSatisfied` along an equivalence `e : α ≃ T` enumerating a coalition
`T : Finset Party`. -/
theorem polyaSatisfied_comp_equiv {Party α : Type*} [Fintype α] {k : ℕ} {level : Party → ℕ}
    {T : Finset Party} (e : α ≃ T) (hT : PolyaSatisfied k level T) :
    PolyaSatisfied k (fun j => level (e j).val) Finset.univ := fun s hs =>
  (hT s hs).trans_eq (Finset.card_bij (fun j _ => (e j).val)
    (fun j hj => Finset.mem_filter.mpr ⟨(e j).property, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h => e.injective (Subtype.ext h))
    (fun i hi => ⟨e.symm ⟨i, (Finset.mem_filter.mp hi).1⟩,
      by simpa using (Finset.mem_filter.mp hi).2, by simp⟩)).symm

/-! ### Real Birkhoff matrix nonsingularity -/

/-- Single-row (`singleRowIncidence`) real Birkhoff matrix nonsingularity (a step toward #10772
via `Cslib.ForMathlib.Polynomial.Birkhoff.eq_zero_of_polya_no_supported_odd`, not the general
multi-condition Atkinson–Sharma theorem): if `pt : Fin k → ℝ` is strictly increasing,
`PolyaSatisfied k level Finset.univ` holds, and `singleRowIncidence k level` has no supported odd
sequences, then `(birkhoffMatrix k pt level).det` is nonzero. -/
theorem det_birkhoffMatrix_ne_zero_real {k : ℕ}
    {pt : Fin k → ℝ} (hpt : StrictMono pt) {level : Fin k → ℕ}
    (hpolya : PolyaSatisfied k level Finset.univ)
    (hno_odd : NoSupportedOddSequences (singleRowIncidence k level)) :
    (birkhoffMatrix k pt level).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let f := (Polynomial.degreeLTEquiv ℝ k).symm c
  have hfdeg : f.val.degree < k := Polynomial.mem_degreeLT.mp f.property
  have hfcoeff : (fun j : Fin k => f.val.coeff j.val) = c :=
    (Polynomial.degreeLTEquiv ℝ k).apply_symm_apply c
  have hzero : f.val = 0 := eq_zero_of_polya_no_supported_odd hpt
    ((polyaCondition_singleRowIncidence_iff level).mpr hpolya) hno_odd hfdeg fun i j hE => by
      simp only [singleRowIncidence, decide_eq_true_eq] at hE
      simpa [birkhoffShare, hE, hfcoeff, hmul] using
        (congrFun (birkhoffMatrix_mulVec_coeff pt level hfdeg) i).symm
  exact hc0 (hfcoeff ▸ funext fun j => by simp [hzero])

/-- Unordered monotone-level nonsingularity over `ℝ`: if `pt : Fin k → ℝ` is injective, levels are
non-decreasing in `pt` (`pt i < pt j → level i ≤ level j`), and `PolyaSatisfied k level Finset.univ`
holds, then `(birkhoffMatrix k pt level).det ≠ 0`. -/
theorem det_birkhoffMatrix_ne_zero_real_monotone {k : ℕ}
    {pt : Fin k → ℝ} (hinj : Function.Injective pt) {level : Fin k → ℕ}
    (hmono : ∀ i j, pt i < pt j → level i ≤ level j)
    (hpolya : PolyaSatisfied k level Finset.univ) :
    (birkhoffMatrix k pt level).det ≠ 0 := by
  let σ := Tuple.sort pt
  have hptσ : StrictMono (pt ∘ σ) :=
    (Tuple.monotone_sort pt).strictMono_of_injective (hinj.comp σ.injective)
  have hdetσ : ((birkhoffMatrix k pt level).submatrix σ id).det ≠ 0 :=
    det_birkhoffMatrix_ne_zero_real hptσ
      (polyaSatisfied_comp_equiv (σ.trans (Equiv.subtypeUnivEquiv Finset.mem_univ).symm) hpolya)
      (noSupportedOdd_singleRowIncidence fun a b hab =>
        hab.eq_or_lt.elim (fun h => h ▸ le_rfl) fun hlt => hmono _ _ (hptσ hlt))
  exact right_ne_zero_of_mul (Matrix.det_permute σ (birkhoffMatrix k pt level) ▸ hdetσ)

/-! ### Combinatorial Pólya subset/violation lemmas and field-agnostic rejection -/

/-- Any coalition `S` satisfying `PolyaSatisfied k level S` contains a sub-coalition `T ⊆ S` of
cardinality exactly `k` that still satisfies `PolyaSatisfied k level T`. -/
theorem exists_card_subset_polyaSatisfied {Party : Type*} {k : ℕ} {level : Party → ℕ}
    {S : Finset Party} (hpolya : PolyaSatisfied k level S) :
    ∃ T ⊆ S, T.card = k ∧ PolyaSatisfied k level T := by
  classical
  induction hn : S.card - k generalizing S with
  | zero =>
    have hkS : k ≤ S.card := k.eq_zero_or_pos.elim (fun h => h ▸ Nat.zero_le _) fun hk =>
      (by omega : k ≤ k - 1 + 1).trans <| (hpolya (k - 1) (by omega)).trans <|
        Finset.card_le_card (Finset.filter_subset _ S)
    exact ⟨S, Finset.Subset.rfl, by omega, hpolya⟩
  | succ n ih =>
    obtain ⟨a, haS, hmax⟩ := S.exists_max_image level (Finset.card_pos.mp (by omega))
    have hcard' : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem haS
    have hp' : PolyaSatisfied k level (S.erase a) := fun r hr => by
      by_cases har : level a ≤ r
      · rw [Finset.filter_true_of_mem fun i hi => (hmax i (Finset.mem_of_mem_erase hi)).trans har]
        omega
      · simpa [Finset.filter_erase, Finset.erase_eq_of_notMem, har] using hpolya r hr
    obtain ⟨T, hTS', hTcard, hTp⟩ := ih hp' (by omega)
    exact ⟨T, hTS'.trans (Finset.erase_subset a S), hTcard, hTp⟩

/-- Any coalition `S` failing `PolyaSatisfied k level S` has a minimal violating threshold `r < k`
whose prefix `Sr := S.filter (level · ≤ r)` has exact cardinality `r` and satisfies
`PolyaSatisfied r level Sr`. -/
theorem exists_minimal_polya_violation {Party : Type*} {k : ℕ} {level : Party → ℕ}
    {S : Finset Party} (hnp : ¬ PolyaSatisfied k level S) :
    ∃ r < k, (S.filter fun i => level i ≤ r).card = r ∧
      PolyaSatisfied r level (S.filter fun i => level i ≤ r) := by
  classical
  have hex : ∃ r, r < k ∧ (S.filter fun i => level i ≤ r).card < r + 1 := by
    simpa [PolyaSatisfied] using hnp
  set r := Nat.find hex
  have hr_spec : r < k ∧ (S.filter fun i => level i ≤ r).card < r + 1 := Nat.find_spec hex
  have hrmin : ∀ s < r, s + 1 ≤ (S.filter fun i => level i ≤ s).card := fun s hs =>
    not_lt.mp fun hlt => Nat.find_min hex hs ⟨hs.trans hr_spec.1, hlt⟩
  refine ⟨r, hr_spec.1, ?_, fun s hs => ?_⟩
  · have hlt := hr_spec.2
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · omega
    · have := hrmin (r - 1) (by omega)
      have := Finset.card_le_card (s := S.filter (level · ≤ r - 1)) (t := S.filter (level · ≤ r))
        fun i hi => by grind
      omega
  · simpa [Finset.filter_filter, show ∀ i, (level i ≤ r ∧ level i ≤ s) ↔ level i ≤ s by grind]
      using hrmin s hs

/-- Prepending a level-`0` node to a `PolyaSatisfied r` tuple `lvl : Fin r → ℕ` yields a tuple
satisfying `PolyaSatisfied (r + 1)`. -/
theorem polyaSatisfied_cons_zero {r : ℕ} {lvl : Fin r → ℕ}
    (hpolya : PolyaSatisfied r lvl Finset.univ) :
    PolyaSatisfied (r + 1) (Fin.cons 0 lvl) Finset.univ := fun s hs => by
  let lvl' : Fin (r + 1) → ℕ := Fin.cons 0 lvl
  have h0 : (0 : Fin (r + 1)) ∈ Finset.univ.filter fun a => lvl' a ≤ s := by simp [lvl']
  cases s with
  | zero => exact Finset.card_pos.mpr ⟨0, h0⟩
  | succ t =>
    have hle := (hpolya t (by omega)).trans (Finset.card_le_card_of_injOn Fin.succ
      (t := (Finset.univ.filter fun a => lvl' a ≤ t + 1).erase 0)
      (fun j hj => by grind [Fin.cons_succ, Fin.succ_ne_zero])
      (fun _ _ _ _ h => Fin.succ_injective _ h))
    have := Finset.card_erase_add_one h0
    grind

/-- Field-agnostic minimal-violation rejection for `birkhoffMSP`: over any field `F`, if `r <
tailDim + 1` and prepending the secret node `(0, 0)` to an enumeration `e : Fin r ≃ Sr` of
`Sr := S.filter (level · ≤ r)` yields an invertible `(r + 1) × (r + 1)` Birkhoff matrix, then `S`
is not accepted by `birkhoffMSP tailDim pt level`. -/
theorem not_accepts_birkhoffMSP_of_isUnit_cons_zero {F Party : Type*} [Field F] {tailDim r : ℕ}
    {pt : Party → F} {level : Party → ℕ} {S : Finset Party} (hr : r < tailDim + 1)
    (e : Fin r ≃ {i // i ∈ S.filter fun i => level i ≤ r})
    (hunit : IsUnit (birkhoffMatrix (r + 1) (Fin.cons 0 fun j => pt (e j).val)
      (Fin.cons 0 fun j => level (e j).val)).det) :
    ¬ (birkhoffMSP tailDim pt level).Accepts S := by
  classical
  let pt' : Fin (r + 1) → F := Fin.cons 0 fun j => pt (e j).val
  let lvl' : Fin (r + 1) → ℕ := Fin.cons 0 fun j => level (e j).val
  let h := (Polynomial.degreeLTEquiv F (r + 1)).symm
    ((birkhoffMatrix (r + 1) pt' lvl')⁻¹ *ᵥ Pi.single 0 (1 : F))
  have hhdeg : h.val.degree < (r + 1 : ℕ) := Polynomial.mem_degreeLT.mp h.property
  have hhcoeff : (fun j : Fin (r + 1) => h.val.coeff j.val) =
      (birkhoffMatrix (r + 1) pt' lvl')⁻¹ *ᵥ Pi.single 0 (1 : F) :=
    (Polynomial.degreeLTEquiv F (r + 1)).apply_symm_apply _
  have hmul : (fun a => birkhoffShare h.val (pt' a) (lvl' a)) = Pi.single 0 (1 : F) := by
    rw [← birkhoffMatrix_mulVec_coeff pt' lvl' hhdeg, hhcoeff,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  refine not_accepts_birkhoffMSP_of_kernel_poly (hhdeg.trans_le (WithBot.coe_le_coe.mpr hr)) ?_ ?_
  · simpa [birkhoffShare, pt', lvl'] using congrFun hmul 0
  · intro i hiS
    by_cases hi : level i ≤ r
    · simpa [pt', lvl', Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using
        congrFun hmul (e.symm ⟨i, Finset.mem_filter.mpr ⟨hiS, hi⟩⟩).succ
    · have hle : h.val.natDegree ≤ r := by
        rcases eq_or_ne h.val 0 with h0 | h0
        · simp [h0]
        · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h0).mpr hhdeg)
      rw [birkhoffShare, iterate_derivative_eq_zero (by omega), eval_zero]

/-! ### `MonotoneSpanProgram` characterization over `ℝ` -/

/-- Pólya sufficiency for `birkhoffMSP` over `ℝ`: any coalition `S` satisfying
`PolyaSatisfied (tailDim + 1) level S` on injective monotone-level real evaluation points is
accepted by `birkhoffMSP tailDim pt level` (no positivity assumption is needed for acceptance). -/
theorem accepts_birkhoffMSP_real_of_polya {Party : Type*} {tailDim : ℕ}
    {pt : Party → ℝ} {level : Party → ℕ} {S : Finset Party}
    (hinj : Set.InjOn pt S)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hpolya : PolyaSatisfied (tailDim + 1) level S) :
    (birkhoffMSP tailDim pt level).Accepts S := by
  classical
  obtain ⟨T, hTS, hTcard, hTpolya⟩ := exists_card_subset_polyaSatisfied hpolya
  let e : Fin (tailDim + 1) ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
  let idx : Fin (tailDim + 1) ↪ Party := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hdet : (birkhoffMatrix (tailDim + 1) (pt ∘ idx) (level ∘ idx)).det ≠ 0 :=
    det_birkhoffMatrix_ne_zero_real_monotone
      (fun a b hab => idx.injective (hinj (hTS (e a).property) (hTS (e b).property) hab))
      (fun a b hab => hmono _ (hTS (e a).property) _ (hTS (e b).property) hab)
      (polyaSatisfied_comp_equiv e hTpolya)
  exact (birkhoffMSP tailDim pt level).accepts_mono
    (Finset.image_subset_iff.mpr fun a _ => hTS (e a).property)
    (accepts_birkhoffMSP_of_isUnit_det idx (isUnit_iff_ne_zero.mpr hdet))

/-- Exact rejection of Pólya-violating coalitions over positive monotone real evaluation points. -/
private theorem not_accepts_birkhoffMSP_real_of_not_polya {Party : Type*} {tailDim : ℕ}
    {pt : Party → ℝ} {level : Party → ℕ} {S : Finset Party}
    (hinj : Set.InjOn pt S) (hpos : ∀ i ∈ S, 0 < pt i)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hnp : ¬ PolyaSatisfied (tailDim + 1) level S) :
    ¬ (birkhoffMSP tailDim pt level).Accepts S := by
  classical
  obtain ⟨r, hr, hSr_card, hSr_polya⟩ := exists_minimal_polya_violation hnp
  let e : Fin r ≃ {i // i ∈ S.filter fun i => level i ≤ r} :=
    (Fintype.equivFinOfCardEq (by simpa using hSr_card)).symm
  have hmem (j : Fin r) : (e j).val ∈ S := (Finset.mem_filter.mp (e j).property).1
  refine not_accepts_birkhoffMSP_of_isUnit_cons_zero hr e
    (isUnit_iff_ne_zero.mpr (det_birkhoffMatrix_ne_zero_real_monotone ?_ ?_
      (polyaSatisfied_cons_zero (polyaSatisfied_comp_equiv e hSr_polya))))
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;>
      simp only [Fin.cons_zero, Fin.cons_succ]
    · exact fun _ => trivial
    · exact fun h => absurd h (hpos _ (hmem b')).ne
    · exact fun h => absurd h (hpos _ (hmem a')).ne'
    · exact fun h => congrArg Fin.succ (e.injective (Subtype.ext (hinj (hmem a') (hmem b') h)))
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;>
      simp only [Fin.cons_zero, Fin.cons_succ]
    · exact fun _ => le_rfl
    · exact fun _ => Nat.zero_le _
    · exact fun h => absurd h (hpos _ (hmem a')).not_gt
    · exact hmono _ (hmem a') _ (hmem b')

/-- Real-field intermediate step toward #10772 (not Tassa's finite-field theorem): over positive
monotone real evaluation points, a coalition `S` is accepted by `birkhoffMSP tailDim pt level` iff
it satisfies `PolyaSatisfied (tailDim + 1) level S`. -/
theorem accepts_birkhoffMSP_real_iff_polya {Party : Type*} {tailDim : ℕ}
    {pt : Party → ℝ} {level : Party → ℕ} {S : Finset Party}
    (hinj : Set.InjOn pt S) (hpos : ∀ i ∈ S, 0 < pt i)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j) :
    (birkhoffMSP tailDim pt level).Accepts S ↔ PolyaSatisfied (tailDim + 1) level S :=
  ⟨fun hacc => by_contra fun hnp =>
      not_accepts_birkhoffMSP_real_of_not_polya hinj hpos hmono hnp hacc,
    accepts_birkhoffMSP_real_of_polya hinj hmono⟩

/-- Real-field intermediate step toward #10772 (not Tassa's finite-field theorem): over injective
positive real evaluation points with monotone levels, `birkhoffMSP` recognizes
`polyaAccessStructure (tailDim + 1) level`. -/
theorem birkhoffMSP_accessStructure_real_eq_polya {Party : Type*} {tailDim : ℕ}
    {pt : Party → ℝ} {level : Party → ℕ}
    (hinj : Function.Injective pt) (hpos : ∀ i, 0 < pt i)
    (hmono : ∀ i j, pt i < pt j → level i ≤ level j) :
    (birkhoffMSP tailDim pt level).accessStructure = polyaAccessStructure (tailDim + 1) level := by
  ext S
  exact accepts_birkhoffMSP_real_iff_polya hinj.injOn (fun i _ => hpos i) fun i _ j _ => hmono i j

/-! ### Concrete hierarchical witnesses and hypothesis counterexamples -/

private theorem succReal_strictMono (n : ℕ) : StrictMono (fun i : Fin n => (i.val + 1 : ℝ)) :=
  fun _ _ hij => by simpa using hij

/-- Two-level `(1, 3)` conjunctive hierarchical threshold over `ℝ`: five parties at positive points
`1, 2, 3, 4, 5` with levels `![0, 0, 1, 1, 1]` and threshold `3` (requiring `≥ 1` level-`0` party
and `≥ 3` parties in total). Coalitions `{0, 1, 2}` and `{0, 2, 3}` are accepted and reconstruct
any secret via `linearReconstruct`; `{2, 3, 4}` (no level-`0` party) and `{0, 1}` (size `2`) are
rejected. -/
private example (r : Fin 2 → ℝ) (secret : ℝ) :
    let pt : Fin 5 → ℝ := fun i => (i.val + 1 : ℝ)
    let lvl : Fin 5 → ℕ := ![0, 0, 1, 1, 1]
    let P := birkhoffMSP 2 pt lvl
    P.accessStructure = polyaAccessStructure 3 lvl ∧
    P.Accepts ({0, 1, 2} : Finset (Fin 5)) ∧
    P.Accepts ({0, 2, 3} : Finset (Fin 5)) ∧
    ¬ P.Accepts ({2, 3, 4} : Finset (Fin 5)) ∧
    ¬ P.Accepts ({0, 1} : Finset (Fin 5)) ∧
    linearReconstruct P ({0, 2, 3} : Finset (Fin 5)) (fun i => linearShare P r secret i.val) =
      secret := by
  intro pt lvl P
  have hst := succReal_strictMono 5
  have hmono : ∀ i j : Fin 5, pt i < pt j → lvl i ≤ lvl j := fun i j hij => by
    have hlt : i < j := hst.lt_iff_lt.mp hij
    fin_cases i <;> fin_cases j <;> simp [lvl] at hlt ⊢
  have hiff : ∀ S : Finset (Fin 5), P.Accepts S ↔ PolyaSatisfied 3 lvl S := fun _ =>
    accepts_birkhoffMSP_real_iff_polya hst.injective.injOn (fun i _ => by positivity)
      (fun i _ j _ h => hmono i j h)
  have hacc2 : P.Accepts ({0, 2, 3} : Finset (Fin 5)) := (hiff _).mpr (by decide)
  exact ⟨birkhoffMSP_accessStructure_real_eq_polya hst.injective (fun i => by positivity) hmono,
    (hiff _).mpr (by decide), hacc2, (hiff _).not.mpr (by decide), (hiff _).not.mpr (by decide),
    linearReconstruct_linearShare P r secret hacc2⟩

/-- Three-level conjunctive hierarchical threshold over `ℝ`: seven parties at positive points
`1, …, 7` with levels `![0, 0, 1, 2, 2, 2, 2]` and threshold `4`. Coalition `{0, 2, 3, 4}` (one
level-0, one level-1, two level-2) is accepted, whereas `{0, 3, 4, 5}` (one level-0, zero level-1,
three level-2; violates Pólya at `r = 1`) is rejected. -/
private example :
    let pt : Fin 7 → ℝ := fun i => (i.val + 1 : ℝ)
    let lvl : Fin 7 → ℕ := ![0, 0, 1, 2, 2, 2, 2]
    let P := birkhoffMSP 3 pt lvl
    P.Accepts ({0, 2, 3, 4} : Finset (Fin 7)) ∧
    ¬ P.Accepts ({0, 3, 4, 5} : Finset (Fin 7)) := by
  intro pt lvl P
  have hst := succReal_strictMono 7
  have hmono : ∀ i j : Fin 7, pt i < pt j → lvl i ≤ lvl j := fun i j hij => by
    have hlt : i < j := hst.lt_iff_lt.mp hij
    fin_cases i <;> fin_cases j <;> simp [lvl] at hlt ⊢
  have hiff : ∀ S : Finset (Fin 7), P.Accepts S ↔ PolyaSatisfied 4 lvl S := fun _ =>
    accepts_birkhoffMSP_real_iff_polya hst.injective.injOn (fun i _ => by positivity)
      (fun i _ j _ h => hmono i j h)
  exact ⟨(hiff _).mpr (by decide), (hiff _).not.mpr (by decide)⟩

/-- Necessity of positivity (`0 < pt i`) for the `→` direction of
`accepts_birkhoffMSP_real_iff_polya`: if party `0` sits at `pt 0 = 0` with `level 0 = 0`, then
`{0}` is accepted for threshold `2` even though `¬ PolyaSatisfied 2`. -/
private example :
    let pt : Fin 2 → ℝ := ![0, 1]
    let lvl : Fin 2 → ℕ := ![0, 0]
    (birkhoffMSP 1 pt lvl).Accepts ({0} : Finset (Fin 2)) ∧
      ¬ PolyaSatisfied 2 lvl ({0} : Finset (Fin 2)) := by
  intro pt lvl
  refine ⟨?_, by decide⟩
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun _ _ => 1, funext fun j => ?_⟩
  rw [Finset.sum_apply, MonotoneSpanProgram.target, Pi.single_apply]
  change (∑ p : ({0} : Finset (Fin 2)),
    ∑ _ : Fin 1, (1 : ℝ) * birkhoffEntry (pt p.val) (lvl p.val) j.val) =
      if j = 0 then 1 else 0
  simp only [Fin.sum_univ_one, Fin.ext_iff, Fin.val_zero]
  rw [Finset.sum_coe_sort ({0} : Finset (Fin 2))
    fun p => (1 : ℝ) * birkhoffEntry (pt p) (lvl p) j.val, Finset.sum_singleton]
  rcases j with ⟨j, hj⟩
  dsimp only [birkhoffMSP] at hj
  interval_cases j <;> simp [birkhoffEntry, pt, lvl]

/-- Necessity of monotone levels (`hmono`) for the `→` direction of
`accepts_birkhoffMSP_real_iff_polya`: for positive points `pt = ![1, 2]` and decreasing levels
`lvl = ![1, 0]` at threshold `3`, coalition `{0, 1}` recovers `f(0) = f(2) - 2 f'(1)` even though
`¬ PolyaSatisfied 3 lvl {0, 1}`. -/
private example :
    let pt : Fin 2 → ℝ := ![1, 2]
    let lvl : Fin 2 → ℕ := ![1, 0]
    (birkhoffMSP 2 pt lvl).Accepts ({0, 1} : Finset (Fin 2)) ∧
      ¬ PolyaSatisfied 3 lvl ({0, 1} : Finset (Fin 2)) := by
  intro pt lvl
  refine ⟨?_, by decide⟩
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun p _ => if p.val = (0 : Fin 2) then (-2 : ℝ) else 1, funext fun j => ?_⟩
  rw [Finset.sum_apply, MonotoneSpanProgram.target, Pi.single_apply]
  change (∑ p : ({0, 1} : Finset (Fin 2)),
    ∑ _ : Fin 1, (if p.val = (0 : Fin 2) then (-2 : ℝ) else 1) *
      birkhoffEntry (pt p.val) (lvl p.val) j.val) =
      if j = 0 then 1 else 0
  simp only [Fin.sum_univ_one, Fin.ext_iff, Fin.val_zero]
  rw [Finset.sum_coe_sort ({0, 1} : Finset (Fin 2))
    fun p => (if p.val = 0 then (-2 : ℝ) else 1) * birkhoffEntry (pt p) (lvl p) j.val,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  rcases j with ⟨j, hj⟩
  dsimp only [birkhoffMSP] at hj
  interval_cases j
  · simp [birkhoffEntry, pt, lvl]
  · simp [birkhoffEntry, pt, lvl]
  · simp [birkhoffEntry, pt, lvl]
    norm_num

end Cslib.Crypto.Protocols.SecretSharing.Hierarchical
