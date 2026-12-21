/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MartonConditionalTransport.OneDim
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling

/-!
# Marton–Samson–Dembo conditional $T_2$ transportation-entropy inequalities

Builds atop `CslibFrontier.Probability.MartonTransportation` and
`CslibFrontier.Probability.MartonConditionalTransport.OneDim` (re-exported via `public import`) to
formalize the coordinate-ordered sequential conditional transport-entropy hierarchy on finite
product spaces `∀ i : ι, α i` relative to any product reference law `PMF.pi p` with
`P.support ⊆ (PMF.pi p).support`:

1. **1D conditional $T_2$ functionals, Marton–Dembo bounds, and optimal-coupling diagonal
   identities** (`CslibFrontier.Probability.MartonConditionalTransport.OneDim`): `oneDimT2`,
   `oneDimT2_add_swap_le_two_mul_klSum`, `oneDimT2_le_dembo_klSum`, `oneDimT2_swap_le_dembo_klSum`,
   `oneDimT2_uniformBool_sandwich`, `optimal_coupling_diag_eq_min`,
   `optimal_coupling_condDisagreeSq_left`, `optimal_coupling_condDisagreeSq_right`.
2. **Coordinate-ordered sequential optimal coupling and tensorized $T_1$/$T_2$ bounds** (this
   module): constructs the universal sequential optimal coupling along any ordering
   `σ : Fin n ≃ ι`, establishing `expectedCondTVSq_le_half_klSum`,
   `seqCondT2Left_add_rightUpper_le_two_mul_klSum`, `seqCondT2Left_le_dembo_klSum`,
   `seqCondT2RightUpper_le_dembo_klSum`, `exists_martonSeqCoupling_along`,
   `exists_isCoupling_condDisagreeSq_le_dembo`, `sq_weightedWasserstein1_pi_le_expectedCondTVSq`,
   and `uniformBool_marton_sandwich`.

## Main definitions

* `Cslib.Probability.PMF.condDisagreeSqLeft`, `Cslib.Probability.PMF.condDisagreeSqRight`:
  coupling-level `X`- and `Y`-conditioned quadratic disagreement expectations.
* `Cslib.Probability.PMF.finPrefix`, `Cslib.Probability.PMF.condCoordPMF`: coordinate prefix
  projections and conditional coordinate laws.
* `Cslib.Probability.PMF.expectedCondTVSq`, `Cslib.Probability.PMF.seqCondT2Left`,
  `Cslib.Probability.PMF.seqCondT2RightUpper`: coordinate-ordered sequential `TV²`, `T_2^{σ, X}`,
  and `T̃_2^{σ, Y}` functionals along any `σ : Fin n ≃ ι`.

## Main results

* `Cslib.Probability.PMF.expectedCondTVSq_le_half_klSum`,
  `Cslib.Probability.PMF.seqCondT2Left_add_rightUpper_le_two_mul_klSum`,
  `Cslib.Probability.PMF.seqCondT2Left_le_dembo_klSum`,
  `Cslib.Probability.PMF.seqCondT2RightUpper_le_dembo_klSum`: tensorized Marton–Samson–Dembo
  bounds along any ordering `σ : Fin n ≃ ι`.
* `Cslib.Probability.PMF.exists_martonSeqCoupling_along`,
  `Cslib.Probability.PMF.exists_isCoupling_condDisagreeSq_le_dembo`: universal sequential optimal
  coupling along `σ : Fin n ≃ ι` witnessing the full `T_1`/`T_2` chain simultaneously.
* `Cslib.Probability.PMF.sq_weightedWasserstein1_pi_le_expectedCondTVSq`: sharp intermediate
  weighted `W_{1, w}²` bound via `expectedCondTVSq`.
* `Cslib.Probability.PMF.uniformBool_marton_sandwich`: sharp factor-1 hypercube sandwich on
  `ι → Bool`.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
* [S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*,
  2013][BoucheronLugosiMassart2013]
* [A. Dembo, *Information Inequalities and Concentration of Measure*, 1997][Dembo1997]
* [K. Marton, *Bounding $\bar{d}$-Distance by Informational Divergence: A Method to Prove Measure
  Concentration*, 1996][Marton1996]
* [P.-M. Samson, *Concentration of Measure Inequalities for Markov Chains and $\Phi$-Mixing
  Processes*, 2000][Samson2000]
-/

public section

namespace Cslib.Probability.PMF

open Finset Set InformationTheory Cslib.Probability
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Coordinate-ordered prefix conditioning and sequential $T_1$/$T_2$ functionals -/

section SequentialTensorization

/-- `X`-conditioned quadratic disagreement `E_{X ~ P}[∑ i, Pr_ω[X i ≠ Y i | X]²]` of a joint
coupling `ω` on a finite product space. -/
@[expose] noncomputable def condDisagreeSqLeft {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (ω : PMF ((∀ i, α i) × (∀ i, α i))) : ℝ :=
  ∑ u, ((ω.map Prod.fst) u).toReal *
    ∑ i : ι, ((conditionalSnd ω u).toOuterMeasure {v | u i ≠ v i}).toReal ^ 2

/-- `Y`-conditioned quadratic disagreement `E_{Y ~ Q}[∑ i, Pr_ω[X i ≠ Y i | Y]²]` of a joint
coupling `ω` on a finite product space. -/
@[expose] noncomputable def condDisagreeSqRight {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (ω : PMF ((∀ i, α i) × (∀ i, α i))) : ℝ :=
  condDisagreeSqLeft (ω.map Prod.swap)

theorem condDisagreeSqLeft_nonneg {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (ω : PMF ((∀ i, α i) × (∀ i, α i))) :
    0 ≤ condDisagreeSqLeft ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem condDisagreeSqRight_nonneg {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (ω : PMF ((∀ i, α i) × (∀ i, α i))) :
    0 ≤ condDisagreeSqRight ω :=
  condDisagreeSqLeft_nonneg _

/-- Prefix projection of a `Fin n`-indexed tuple onto coordinates `< k`. -/
@[expose] def finPrefix {n : ℕ} {δ : Fin n → Type*} (k : Fin n) (u : ∀ i : Fin n, δ i) :
    ∀ j : Fin k.val, δ ⟨j.val, lt_trans j.isLt k.isLt⟩ :=
  fun j => u ⟨j.val, lt_trans j.isLt k.isLt⟩

/-- Conditional law of coordinate `k` given the prefix `finPrefix k u = pref`. -/
@[expose] noncomputable def condCoordPMF {n : ℕ} {δ : Fin n → Type*} (P : PMF (∀ i : Fin n, δ i))
    (k : Fin n) (pref : ∀ j : Fin k.val, δ ⟨j.val, lt_trans j.isLt k.isLt⟩) : PMF (δ k) :=
  conditionalSnd (P.map fun u => (finPrefix k u, u k)) pref

private noncomputable def seqCondSumFin {n : ℕ} {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
    (F : ∀ k : Fin n, PMF (δ k) → PMF (δ k) → ℝ)
    (P : PMF (∀ i : Fin n, δ i)) (p : ∀ i : Fin n, PMF (δ i)) : ℝ :=
  ∑ k : Fin n, ∑ pref, ((P.map (finPrefix k)) pref).toReal *
    F k (condCoordPMF P k pref) (p k)

/-- Expected squared conditional statistical distance `∑ k, E_{X_{<k}^σ}[dist(P_{k | <k}, p_k)²]`
along an explicit coordinate ordering `σ : Fin n ≃ ι`. -/
noncomputable def expectedCondTVSq {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) : ℝ :=
  seqCondSumFin (fun _ μ ν => dist μ ν ^ 2)
    (P.map (Equiv.piCongrLeft α σ).symm) (fun k => p (σ k))

theorem expectedCondTVSq_eq {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) :
    expectedCondTVSq σ P p =
      ∑ k : Fin n, ∑ pref,
        (((P.map (Equiv.piCongrLeft α σ).symm).map (finPrefix k)) pref).toReal *
          dist (condCoordPMF (P.map (Equiv.piCongrLeft α σ).symm) k pref) (p (σ k)) ^ 2 := by
  rw [expectedCondTVSq, seqCondSumFin]

/-- Sequential `X`-conditioned $T_2$ functional
`T_2^{σ, X}(P ‖ pi p) = ∑ k, E_{X_{<k}^σ}[oneDimT2 P_{k | <k} p_k]` along `σ : Fin n ≃ ι`. -/
noncomputable def seqCondT2Left {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) : ℝ :=
  seqCondSumFin (fun _ μ ν => oneDimT2 μ ν)
    (P.map (Equiv.piCongrLeft α σ).symm) (fun k => p (σ k))

theorem seqCondT2Left_eq {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) :
    seqCondT2Left σ P p =
      ∑ k : Fin n, ∑ pref,
        (((P.map (Equiv.piCongrLeft α σ).symm).map (finPrefix k)) pref).toReal *
          oneDimT2 (condCoordPMF (P.map (Equiv.piCongrLeft α σ).symm) k pref) (p (σ k)) := by
  rw [seqCondT2Left, seqCondSumFin]

/-- Sequential upper `Y`-conditioned $T_2$ functional
`T̃_2^{σ, Y}(P ‖ pi p) = ∑ k, E_{X_{<k}^σ}[oneDimT2 p_k P_{k | <k}]` along `σ : Fin n ≃ ι`. -/
noncomputable def seqCondT2RightUpper {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) : ℝ :=
  seqCondSumFin (fun _ μ ν => oneDimT2 ν μ)
    (P.map (Equiv.piCongrLeft α σ).symm) (fun k => p (σ k))

theorem seqCondT2RightUpper_eq {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) :
    seqCondT2RightUpper σ P p =
      ∑ k : Fin n, ∑ pref,
        (((P.map (Equiv.piCongrLeft α σ).symm).map (finPrefix k)) pref).toReal *
          oneDimT2 (p (σ k)) (condCoordPMF (P.map (Equiv.piCongrLeft α σ).symm) k pref) := by
  rw [seqCondT2RightUpper, seqCondSumFin]

private def splitPrefixSucc {n : ℕ} (δ : Fin (n + 1) → Type*) (j : Fin n) :
    (∀ m : Fin j.succ.val, δ ⟨m.val, lt_trans m.isLt j.succ.isLt⟩) ≃
      δ 0 × (∀ m : Fin j.val, δ (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin n).succ) where
  toFun pref := (pref ⟨0, Nat.succ_pos j.val⟩, fun m => pref m.succ)
  invFun pair m := Fin.cases pair.1 pair.2 m
  left_inv _ := funext fun m => Fin.cases rfl (fun _ => rfl) m
  right_inv _ := rfl

private theorem splitPrefixSucc_finPrefix_symm {n : ℕ} {δ : Fin (n + 1) → Type*} (j : Fin n)
    (x₀ : δ 0) (ut : ∀ k : Fin n, δ k.succ) :
    splitPrefixSucc δ j (finPrefix j.succ ((splitFinSucc δ).symm (x₀, ut))) =
      (x₀, finPrefix j ut) :=
  Prod.ext rfl (funext fun _ => rfl)

private theorem condCoordPMF_zero {n : ℕ} {δ : Fin (n + 1) → Type*}
    (P : PMF (∀ i : Fin (n + 1), δ i))
    (pref : ∀ j : Fin (0 : Fin (n + 1)).val,
      δ ⟨j.val, lt_trans j.isLt (0 : Fin (n + 1)).isLt⟩) :
    condCoordPMF P 0 pref = (P.map (splitFinSucc δ)).map Prod.fst := by
  have hpair : (P.map fun u => (finPrefix 0 u, u 0)) =
      (PMF.pure pref).bind fun c => ((P.map (splitFinSucc δ)).map Prod.fst).map (c, ·) := by
    rw [PMF.pure_bind, PMF.map_comp, PMF.map_comp]
    exact congrArg P.map (funext fun u => Prod.ext (funext fun j => j.elim0) rfl)
  rw [condCoordPMF, hpair,
    conditionalSnd_bind_pair _ _ pref (PMF.support_pure pref ▸ Set.mem_singleton pref)]

private theorem map_eq_bind_splitFinSucc {n : ℕ} {δ : Fin (n + 1) → Type*} {β : Type*}
    (P : PMF (∀ i : Fin (n + 1), δ i)) (f : (∀ i : Fin (n + 1), δ i) → β) :
    P.map f = ((P.map (splitFinSucc δ)).map Prod.fst).bind fun x₀ =>
      (conditionalSnd (P.map (splitFinSucc δ)) x₀).map fun ut =>
        f ((splitFinSucc δ).symm (x₀, ut)) := by
  conv_lhs => rw [show P = (P.map (splitFinSucc δ)).map (splitFinSucc δ).symm by
    rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id], ← bind_conditionalSnd (P.map _)]
  simp only [PMF.map_bind, PMF.map_comp]
  rfl

private theorem map_finPrefix_succ {n : ℕ} {δ : Fin (n + 1) → Type*}
    (P : PMF (∀ i : Fin (n + 1), δ i)) (j : Fin n)
    (a₀ : δ 0) (pt : ∀ m : Fin j.val, δ (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin n).succ) :
    (P.map (finPrefix j.succ)) ((splitPrefixSucc δ j).symm (a₀, pt)) =
      ((P.map (splitFinSucc δ)).map Prod.fst) a₀ *
        ((conditionalSnd (P.map (splitFinSucc δ)) a₀).map (finPrefix j)) pt := by
  have hmap : (P.map (finPrefix j.succ)).map (splitPrefixSucc δ j) =
      ((P.map (splitFinSucc δ)).map Prod.fst).bind fun x₀ =>
        ((conditionalSnd (P.map (splitFinSucc δ)) x₀).map (finPrefix j)).map (x₀, ·) := by
    rw [PMF.map_comp, map_eq_bind_splitFinSucc]
    exact congrArg _ (funext fun x₀ => (congrArg (conditionalSnd _ x₀).map (funext fun ut =>
      splitPrefixSucc_finPrefix_symm j x₀ ut)).trans (PMF.map_comp ..).symm)
  simpa only [map_equiv_apply, bind_map_prodMk_apply] using congrArg (· (a₀, pt)) hmap

private theorem map_pair_finPrefix_succ {n : ℕ} {δ : Fin (n + 1) → Type*}
    (P : PMF (∀ i : Fin (n + 1), δ i)) (j : Fin n) (a₀ : δ 0)
    (pt : ∀ m : Fin j.val, δ (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin n).succ) (b : δ j.succ) :
    (P.map fun u => (finPrefix j.succ u, u j.succ)) ((splitPrefixSucc δ j).symm (a₀, pt), b) =
      ((P.map (splitFinSucc δ)).map Prod.fst) a₀ *
        ((conditionalSnd (P.map (splitFinSucc δ)) a₀).map fun ut => (finPrefix j ut, ut j))
          (pt, b) := by
  have hmap : (P.map fun u => (finPrefix j.succ u, u j.succ)).map
      (Equiv.prodCongr (splitPrefixSucc δ j) (Equiv.refl (δ j.succ))) =
      ((P.map (splitFinSucc δ)).map Prod.fst).bind fun x₀ =>
        ((conditionalSnd (P.map (splitFinSucc δ)) x₀).map fun ut => (finPrefix j ut, ut j)).map
          (fun pb => ((x₀, pb.1), pb.2)) := by
    rw [PMF.map_comp, map_eq_bind_splitFinSucc]
    refine congrArg _ (funext fun x₀ => ?_)
    rw [PMF.map_comp]
    exact congrArg (conditionalSnd _ x₀).map (funext fun ut =>
      Prod.ext (splitPrefixSucc_finPrefix_symm j x₀ ut) rfl)
  have he := congrArg (· ((a₀, pt), b)) hmap
  rw [map_equiv_apply] at he
  exact he.trans (bind_map_apply_eq_of_unique _ rfl fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩)

private theorem condCoordPMF_succ {n : ℕ} {δ : Fin (n + 1) → Type*}
    (P : PMF (∀ i : Fin (n + 1), δ i)) (j : Fin n) (a₀ : δ 0)
    (pt : ∀ m : Fin j.val, δ (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin n).succ)
    (ha₀ : a₀ ∈ ((P.map (splitFinSucc δ)).map Prod.fst).support)
    (hpt : pt ∈ ((conditionalSnd (P.map (splitFinSucc δ)) a₀).map (finPrefix j)).support) :
    condCoordPMF P j.succ ((splitPrefixSucc δ j).symm (a₀, pt)) =
      condCoordPMF (conditionalSnd (P.map (splitFinSucc δ)) a₀) j pt := by
  refine conditionalSnd_eq_of_scaled_slices _ _ _ _ 1
    (((P.map (splitFinSucc δ)).map Prod.fst) a₀) ?_ one_ne_zero ENNReal.one_ne_top fun b => by
    rw [one_mul, map_pair_finPrefix_succ]
  rw [show (P.map fun u => (finPrefix j.succ u, u j.succ)).map Prod.fst = P.map (finPrefix j.succ)
      from PMF.map_comp .., PMF.mem_support_iff, map_finPrefix_succ]
  exact mul_ne_zero ((PMF.mem_support_iff _ _).mp ha₀) ((PMF.mem_support_iff _ _).mp hpt)

private theorem seqCondSumFin_succ {n : ℕ} {δ : Fin (n + 1) → Type*} [∀ i, Fintype (δ i)]
    (F : ∀ k : Fin (n + 1), PMF (δ k) → PMF (δ k) → ℝ)
    (P : PMF (∀ i : Fin (n + 1), δ i)) (p : ∀ i : Fin (n + 1), PMF (δ i)) :
    seqCondSumFin F P p =
      F 0 ((P.map (splitFinSucc δ)).map Prod.fst) (p 0) +
        ∑ a₀, (((P.map (splitFinSucc δ)).map Prod.fst) a₀).toReal *
          seqCondSumFin (fun j => F j.succ) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
            (fun j => p j.succ) := by
  rw [seqCondSumFin, Fin.sum_univ_succ]
  congr 1
  · have : Unique (∀ j : Fin (0 : Fin (n + 1)).val,
        δ ⟨j.val, lt_trans j.isLt (0 : Fin (n + 1)).isLt⟩) :=
      ⟨⟨fun j => j.elim0⟩, fun _ => funext fun j => j.elim0⟩
    rw [Fintype.sum_unique, condCoordPMF_zero,
      show ((P.map (finPrefix 0)) default).toReal = 1 from by
        simpa only [Fintype.sum_unique] using sum_toReal (P.map (finPrefix 0)), one_mul]
  · simp_rw [seqCondSumFin, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (splitPrefixSucc δ j).symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [map_finPrefix_succ, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
    exact sum_toReal_mul_congr_support _ fun a₀ ha₀ =>
      sum_toReal_mul_congr_support _ fun pt hpt => by rw [condCoordPMF_succ P j a₀ pt ha₀ hpt]

private theorem support_condCoordPMF_subset {n : ℕ} {δ : Fin n → Type*} [∀ i, Finite (δ i)]
    {P : PMF (∀ i : Fin n, δ i)} {p : ∀ i : Fin n, PMF (δ i)}
    (hsupp : P.support ⊆ (pi p).support) (k : Fin n)
    {pref : ∀ j : Fin k.val, δ ⟨j.val, lt_trans j.isLt k.isLt⟩}
    (hpref : pref ∈ (P.map (finPrefix k)).support) :
    (condCoordPMF P k pref).support ⊆ (p k).support := by
  intro a ha
  obtain ⟨u, hu, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp
    ((mem_support_conditionalSnd_iff _ pref (by rwa [PMF.map_comp]) a).mp ha)
  exact (show u k = a from congrArg Prod.snd heq) ▸ (mem_support_pi_iff p u).mp (hsupp hu) k

private theorem support_map_splitFinSucc_subset {n : ℕ} {δ : Fin (n + 1) → Type*}
    [∀ i, Finite (δ i)] {P : PMF (∀ i : Fin (n + 1), δ i)} {p : ∀ i : Fin (n + 1), PMF (δ i)}
    (hsupp : P.support ⊆ (pi p).support) :
    (P.map (splitFinSucc δ)).support ⊆
      ((p 0).bind fun a₀ => (pi fun j : Fin n => p j.succ).map (a₀, ·)).support := by
  let _ (i : Fin (n + 1)) := Fintype.ofFinite (δ i)
  rw [← pi_map_splitFinSucc p, PMF.support_map, PMF.support_map]
  exact Set.image_mono hsupp

private theorem klSum_pi_eq_seqCondSumFin :
    ∀ {n : ℕ} {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
      (P : PMF (∀ i : Fin n, δ i)) (p : ∀ i : Fin n, PMF (δ i)),
      P.support ⊆ (pi p).support →
      klSum P (pi p) = seqCondSumFin (fun _ => klSum) P p
  | 0, δ, _, P, p, _ => by
      have : Subsingleton (∀ i : Fin 0, δ i) := ⟨fun _ _ => funext fun i => i.elim0⟩
      rw [eq_of_subsingleton P (pi p), klSum_self]
      simp [seqCondSumFin]
  | n + 1, δ, _, P, p, hsupp => by
      have hsupp' := support_map_splitFinSucc_subset hsupp
      obtain ⟨_, hsuppt⟩ := support_fst_and_conditionalSnd_of_pair_bind hsupp'
      rw [seqCondSumFin_succ, ← klSum_map_equiv P (pi p) (splitFinSucc δ), pi_map_splitFinSucc,
        klSum_pair_bind_eq _ (p 0) _ hsupp']
      exact congrArg _ (sum_toReal_mul_congr_support _ fun a₀ ha₀ =>
        klSum_pi_eq_seqCondSumFin _ _ (hsuppt a₀ ha₀))

private theorem seqCondSumFin_mono_on_support {n : ℕ} {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
    {F G : ∀ k : Fin n, PMF (δ k) → PMF (δ k) → ℝ}
    {P : PMF (∀ i : Fin n, δ i)} {p : ∀ i : Fin n, PMF (δ i)}
    (hsupp : P.support ⊆ (pi p).support)
    (hle : ∀ k (μ : PMF (δ k)), μ.support ⊆ (p k).support → F k μ (p k) ≤ G k μ (p k)) :
    seqCondSumFin F P p ≤ seqCondSumFin G P p :=
  Finset.sum_le_sum fun k _ => sum_toReal_mul_mono_support _ fun pref hpref =>
    hle k (condCoordPMF P k pref) (support_condCoordPMF_subset hsupp k hpref)

private theorem seqCondSumFin_add {n : ℕ} {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
    (F G : ∀ k : Fin n, PMF (δ k) → PMF (δ k) → ℝ)
    (P : PMF (∀ i : Fin n, δ i)) (p : ∀ i : Fin n, PMF (δ i)) :
    seqCondSumFin F P p + seqCondSumFin G P p =
      seqCondSumFin (fun k μ ν => F k μ ν + G k μ ν) P p := by
  simp only [seqCondSumFin, ← Finset.sum_add_distrib, ← mul_add]

private theorem seqCondSumFin_const_mul {n : ℕ} {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
    (c : ℝ) (F : ∀ k : Fin n, PMF (δ k) → PMF (δ k) → ℝ)
    (P : PMF (∀ i : Fin n, δ i)) (p : ∀ i : Fin n, PMF (δ i)) :
    c * seqCondSumFin F P p = seqCondSumFin (fun k μ ν => c * F k μ ν) P p := by
  simp only [seqCondSumFin, Finset.mul_sum, mul_left_comm c]

/-! ### Sequential optimal coupling and conditional $T_1$/$T_2$ tensorization -/

private theorem map_swap_apply {β γ : Type*} (μ : PMF (β × γ)) (y : γ) (x : β) :
    (μ.map Prod.swap) (y, x) = μ (x, y) :=
  map_equiv_apply μ (Equiv.prodComm β γ) (y, x)

section SeqCouplingStep

variable {n : ℕ} {δ : Fin (n + 1) → Type*}
  {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)}
  {ω₀ : PMF (δ 0 × δ 0)}
  {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}

private theorem seqCouplingFinSucc_apply (u v : ∀ i : Fin (n + 1), δ i) :
    seqCouplingFinSucc ω₀ ωt (u, v) =
      ω₀ (u 0, v 0) * (ωt (u 0)) (fun j => u j.succ, fun j => v j.succ) := by
  classical
  let e := Equiv.prodCongr (splitFinSucc δ).symm (splitFinSucc δ).symm
  change ((ω₀.bind fun ab₀ => (ωt ab₀.1).map fun uvt => ((ab₀.1, uvt.1), (ab₀.2, uvt.2))).map e)
      (u, v) = _
  rw [map_equiv_apply]
  exact bind_map_apply_eq_of_unique _ rfl fun _ _ _ _ h =>
    ⟨Prod.ext (congrArg (·.1.1) h) (congrArg (·.2.1) h),
      Prod.ext (congrArg (·.1.2) h) (congrArg (·.2.2) h)⟩

private theorem conditionalSnd_eq_bind_splitFinSucc {α : Type*}
    {J : PMF (α × ∀ i : Fin (n + 1), δ i)} {u : α}
    {μ₀ : PMF (δ 0)} {μt : δ 0 → PMF (∀ j : Fin n, δ j.succ)}
    (h : ∀ v, J (u, v) = (J.map Prod.fst) u * (μ₀ (v 0) * μt (v 0) (fun j => v j.succ)))
    (hu : u ∈ (J.map Prod.fst).support) :
    conditionalSnd J u = (μ₀.bind fun b₀ => (μt b₀).map (b₀, ·)).map (splitFinSucc δ).symm := by
  ext v
  apply (ENNReal.mul_right_inj ((PMF.mem_support_iff _ _).mp hu) (PMF.apply_ne_top _ _)).mp
  rw [marginal_mul_conditionalSnd, h v, map_equiv_apply, Equiv.symm_symm, bind_map_prodMk_apply]
  rfl

section
variable [∀ i, Finite (δ i)]

private theorem conditionalSnd_seqCouplingFinSucc_eq
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {u : ∀ i, δ i} (hu : u ∈ P.support) :
    conditionalSnd (seqCouplingFinSucc ω₀ ωt) u =
      ((conditionalSnd ω₀ (u 0)).bind fun b₀ =>
        (conditionalSnd (ωt (u 0)) (fun j => u j.succ)).map (b₀, ·)).map
        (splitFinSucc δ).symm := by
  have hc := isCoupling_seqCouplingFinSucc hω₀ hωt
  refine conditionalSnd_eq_bind_splitFinSucc (fun v => ?_) (hc.1.symm ▸ hu)
  have hPu : P u = ((P.map (splitFinSucc δ)).map Prod.fst) (u 0) *
      conditionalSnd (P.map (splitFinSucc δ)) (u 0) (fun j => u j.succ) := by
    rw [marginal_mul_conditionalSnd, map_equiv_apply]
    exact congrArg P ((splitFinSucc δ).left_inv u).symm
  rw [seqCouplingFinSucc_apply, hc.1, hPu, ← marginal_mul_conditionalSnd ω₀, hω₀.1,
    ← marginal_mul_conditionalSnd (ωt (u 0)), (hωt (u 0)).1]
  ac_rfl

omit [∀ i, Finite (δ i)] in
private theorem map_zero_of_bind_splitFinSucc (μ₀ : PMF (δ 0))
    (μt : δ 0 → PMF (∀ j : Fin n, δ j.succ)) :
    ((μ₀.bind fun a₀ => (μt a₀).map (a₀, ·)).map (splitFinSucc δ).symm).map
      (fun v => v 0) = μ₀ := by
  rw [PMF.map_comp, PMF.map_bind]
  refine (congrArg μ₀.bind (funext fun a₀ => ?_)).trans (PMF.bind_pure μ₀)
  rw [PMF.map_comp]
  exact PMF.map_const (μt a₀) a₀

omit [∀ i, Finite (δ i)] in
private theorem map_tail_of_bind_splitFinSucc (μ₀ : PMF (δ 0))
    (μt : δ 0 → PMF (∀ j : Fin n, δ j.succ)) :
    ((μ₀.bind fun a₀ => (μt a₀).map (a₀, ·)).map (splitFinSucc δ).symm).map
      (fun v (m : Fin n) => v m.succ) = μ₀.bind μt := by
  rw [PMF.map_comp, PMF.map_bind]
  exact congrArg μ₀.bind (funext fun a₀ => (PMF.map_comp ..).trans (PMF.map_id _))

private theorem condDisagree_zero_left
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {u : ∀ i, δ i} (hu : u ∈ P.support) :
    ((conditionalSnd (seqCouplingFinSucc ω₀ ωt) u).toOuterMeasure {v | u 0 ≠ v 0}).toReal =
      ((conditionalSnd ω₀ (u 0)).toOuterMeasure {b₀ | u 0 ≠ b₀}).toReal := by
  change ((conditionalSnd (seqCouplingFinSucc ω₀ ωt) u).toOuterMeasure
    ((fun v => v 0) ⁻¹' {b₀ | u 0 ≠ b₀})).toReal = _
  rw [← PMF.toOuterMeasure_map_apply, conditionalSnd_seqCouplingFinSucc_eq hω₀ hωt hu,
    map_zero_of_bind_splitFinSucc]

private theorem condDisagree_succ_left
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {u : ∀ i, δ i} (hu : u ∈ P.support) (j : Fin n) :
    ((conditionalSnd (seqCouplingFinSucc ω₀ ωt) u).toOuterMeasure
        {v | u j.succ ≠ v j.succ}).toReal =
      ((conditionalSnd (ωt (u 0)) (fun m => u m.succ)).toOuterMeasure
        {vt | u j.succ ≠ vt j}).toReal := by
  change ((conditionalSnd (seqCouplingFinSucc ω₀ ωt) u).toOuterMeasure
    ((fun v (m : Fin n) => v m.succ) ⁻¹' {vt | u j.succ ≠ vt j})).toReal = _
  rw [← PMF.toOuterMeasure_map_apply, conditionalSnd_seqCouplingFinSucc_eq hω₀ hωt hu,
    map_tail_of_bind_splitFinSucc, PMF.bind_const]

private theorem conditionalSnd_swap_seqCouplingFinSucc_eq
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {v : ∀ i, δ i} (hv : v ∈ (pi p).support) :
    conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap) v =
      ((conditionalSnd (ω₀.map Prod.swap) (v 0)).bind fun a₀ =>
        (conditionalSnd ((ωt a₀).map Prod.swap) (fun j => v j.succ)).map (a₀, ·)).map
        (splitFinSucc δ).symm := by
  have hc := isCoupling_seqCouplingFinSucc hω₀ hωt
  refine conditionalSnd_eq_bind_splitFinSucc (fun u => ?_) (hc.symm.1.symm ▸ hv)
  rw [map_swap_apply, seqCouplingFinSucc_apply, hc.symm.1, pi_apply, Fin.prod_univ_succ,
    ← pi_apply, ← map_swap_apply ω₀, ← marginal_mul_conditionalSnd (ω₀.map Prod.swap), hω₀.symm.1,
    ← map_swap_apply (ωt (u 0)), ← marginal_mul_conditionalSnd ((ωt (u 0)).map Prod.swap),
    (hωt (u 0)).symm.1]
  ac_rfl

private theorem condDisagree_zero_right
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {v : ∀ i, δ i} (hv : v ∈ (pi p).support) :
    ((conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap) v).toOuterMeasure
        {u | v 0 ≠ u 0}).toReal =
      ((conditionalSnd (ω₀.map Prod.swap) (v 0)).toOuterMeasure {a₀ | a₀ ≠ v 0}).toReal := by
  have hset : {u : ∀ i, δ i | v 0 ≠ u 0} = (fun u => u 0) ⁻¹' {a₀ | a₀ ≠ v 0} :=
    Set.ext fun _ => ne_comm
  rw [hset, ← PMF.toOuterMeasure_map_apply, conditionalSnd_swap_seqCouplingFinSucc_eq hω₀ hωt hv,
    map_zero_of_bind_splitFinSucc]

private theorem pi_splitFinSucc_symm (b₀ : δ 0) (vt : ∀ j : Fin n, δ j.succ) :
    pi p ((splitFinSucc δ).symm (b₀, vt)) = p 0 b₀ * pi (fun j : Fin n => p j.succ) vt := by
  rw [pi_apply, pi_apply, Fin.prod_univ_succ]
  rfl

end

section
variable [∀ i, Fintype (δ i)]

private theorem sum_splitFinSucc_toReal_mul_eq (μ : PMF (∀ i, δ i))
    {μ₀ : PMF (δ 0)} {μt : δ 0 → PMF (∀ j : Fin n, δ j.succ)}
    (hfac : ∀ a₀ ut, μ ((splitFinSucc δ).symm (a₀, ut)) = μ₀ a₀ * μt a₀ ut)
    {f : (∀ i, δ i) → ℝ} {g : δ 0 → (∀ j : Fin n, δ j.succ) → ℝ}
    (hfg : ∀ a₀ ut, (splitFinSucc δ).symm (a₀, ut) ∈ μ.support →
      f ((splitFinSucc δ).symm (a₀, ut)) = g a₀ ut) :
    ∑ u, (μ u).toReal * f u = ∑ a₀, (μ₀ a₀).toReal * ∑ ut, (μt a₀ ut).toReal * g a₀ ut := by
  rw [← (splitFinSucc δ).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ut _ => ?_
  rw [hfac a₀ ut, ENNReal.toReal_mul, mul_assoc]
  by_cases hu : (splitFinSucc δ).symm (a₀, ut) ∈ μ.support
  · rw [hfg a₀ ut hu]
  · rw [PMF.mem_support_iff, Classical.not_not, hfac a₀ ut] at hu
    rcases mul_eq_zero.mp hu with h0 | h0 <;> simp [h0]

private theorem condDisagreeSqLeft_seqCouplingFinSucc
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hdis₀ : (ω₀.toOuterMeasure {ab₀ | ab₀.1 ≠ ab₀.2}).toReal =
      dist ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ)) :
    condDisagreeSqLeft (seqCouplingFinSucc ω₀ ωt) =
      oneDimT2 ((P.map (splitFinSucc δ)).map Prod.fst) (p 0) +
        ∑ a₀, (((P.map (splitFinSucc δ)).map Prod.fst) a₀).toReal *
          condDisagreeSqLeft (ωt a₀) := by
  set P' := P.map (splitFinSucc δ)
  have hfac (a₀ : δ 0) (ut : ∀ j : Fin n, δ j.succ) :
      P ((splitFinSucc δ).symm (a₀, ut)) = (P'.map Prod.fst) a₀ * conditionalSnd P' a₀ ut := by
    rw [marginal_mul_conditionalSnd, map_equiv_apply]
  unfold condDisagreeSqLeft
  rw [(isCoupling_seqCouplingFinSucc hω₀ hωt).1]
  simp_rw [Fin.sum_univ_succ, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← optimal_coupling_condDisagreeSq_left hω₀ hdis₀,
      sum_splitFinSucc_toReal_mul_eq P hfac
        (g := fun a₀ _ => ((conditionalSnd ω₀ a₀).toOuterMeasure {b₀ | a₀ ≠ b₀}).toReal ^ 2)
        fun a₀ ut hu => by rw [condDisagree_zero_left hω₀ hωt hu]; rfl]
    simp_rw [← Finset.sum_mul, sum_toReal, one_mul]
  · rw [sum_splitFinSucc_toReal_mul_eq P hfac
      (g := fun a₀ ut => ∑ j : Fin n,
        ((conditionalSnd (ωt a₀) ut).toOuterMeasure {vt | ut j ≠ vt j}).toReal ^ 2)
      fun a₀ ut hu => Finset.sum_congr rfl fun j _ => by
        rw [condDisagree_succ_left hω₀ hωt hu j]; rfl]
    exact Finset.sum_congr rfl fun a₀ _ => by rw [(hωt a₀).1]

private theorem condDisagree_succ_right
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {v : ∀ i, δ i} (hv : v ∈ (pi p).support) (j : Fin n) :
    ((conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap) v).toOuterMeasure
        {u | v j.succ ≠ u j.succ}).toReal =
      ∑ a₀, (conditionalSnd (ω₀.map Prod.swap) (v 0) a₀).toReal *
        ((conditionalSnd ((ωt a₀).map Prod.swap) (fun m => v m.succ)).toOuterMeasure
          {ut | v j.succ ≠ ut j}).toReal := by
  change ((conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap) v).toOuterMeasure
    ((fun u (m : Fin n) => u m.succ) ⁻¹' {ut | v j.succ ≠ ut j})).toReal = _
  rw [← PMF.toOuterMeasure_map_apply, conditionalSnd_swap_seqCouplingFinSucc_eq hω₀ hωt hv,
    map_tail_of_bind_splitFinSucc, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (toOuterMeasure_ne_top _ _)]
  exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul

private theorem condDisagreeSqRight_tail_le
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ)) :
    ∑ v, (pi p v).toReal *
        ∑ j : Fin n, ((conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap) v).toOuterMeasure
          {u | v j.succ ≠ u j.succ}).toReal ^ 2 ≤
      ∑ a₀, (((P.map (splitFinSucc δ)).map Prod.fst) a₀).toReal *
        condDisagreeSqRight (ωt a₀) := by
  set pt : ∀ j : Fin n, PMF (δ j.succ) := fun j => p j.succ
  let g (a₀ : δ 0) (vt : ∀ j : Fin n, δ j.succ) (j : Fin n) : ℝ :=
    ((conditionalSnd ((ωt a₀).map Prod.swap) vt).toOuterMeasure {ut | vt j ≠ ut j}).toReal
  rw [← (splitFinSucc δ).symm.sum_comp, Fintype.sum_prod_type]
  have hterm (b₀ : δ 0) (vt : ∀ j : Fin n, δ j.succ) :
      (pi p ((splitFinSucc δ).symm (b₀, vt))).toReal *
        ∑ j : Fin n, ((conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap)
          ((splitFinSucc δ).symm (b₀, vt))).toOuterMeasure
            {u | vt j ≠ u j.succ}).toReal ^ 2 ≤
      ∑ a₀, (ω₀ (a₀, b₀)).toReal * ((pi pt vt).toReal * ∑ j : Fin n, g a₀ vt j ^ 2) := by
    by_cases hv : (splitFinSucc δ).symm (b₀, vt) ∈ (pi p).support
    · refine (mul_le_mul_of_nonneg_left
        ((Finset.sum_congr rfl fun j _ =>
          congrArg (· ^ 2) (condDisagree_succ_right hω₀ hωt hv j)).trans_le
          (sum_sq_sum_toReal_mul_le (conditionalSnd (ω₀.map Prod.swap) b₀) (fun a₀ j => g a₀ vt j)))
        ENNReal.toReal_nonneg).trans_eq ?_
      rw [pi_splitFinSucc_symm, ENNReal.toReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [← mul_assoc, mul_right_comm _ (pi pt vt).toReal, ← ENNReal.toReal_mul, ← hω₀.symm.1,
        marginal_mul_conditionalSnd, map_swap_apply, mul_assoc]
    · rw [PMF.mem_support_iff, Classical.not_not] at hv
      rw [hv, ENNReal.toReal_zero, zero_mul]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine (Finset.sum_le_sum fun b₀ _ => Finset.sum_le_sum fun vt _ => hterm b₀ vt).trans_eq ?_
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  rw [condDisagreeSqRight, condDisagreeSqLeft, (hωt a₀).symm.1, ← hω₀.1, map_fst_apply,
    tsum_fintype, ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rfl

private theorem condDisagreeSqRight_seqCouplingFinSucc
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hdis₀ : (ω₀.toOuterMeasure {ab₀ | ab₀.1 ≠ ab₀.2}).toReal =
      dist ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ)) :
    condDisagreeSqRight (seqCouplingFinSucc ω₀ ωt) ≤
      oneDimT2 (p 0) ((P.map (splitFinSucc δ)).map Prod.fst) +
        ∑ a₀, (((P.map (splitFinSucc δ)).map Prod.fst) a₀).toReal *
          condDisagreeSqRight (ωt a₀) := by
  unfold condDisagreeSqRight condDisagreeSqLeft
  rw [(isCoupling_seqCouplingFinSucc hω₀ hωt).symm.1]
  simp_rw [Fin.sum_univ_succ, mul_add, Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) (condDisagreeSqRight_tail_le hω₀ hωt)
  rw [← optimal_coupling_condDisagreeSq_right hω₀ hdis₀,
    sum_splitFinSucc_toReal_mul_eq (pi p) pi_splitFinSucc_symm
      (g := fun b₀ _ => ((conditionalSnd (ω₀.map Prod.swap) b₀).toOuterMeasure
        {a₀ | a₀ ≠ b₀}).toReal ^ 2)
      fun b₀ vt hv => by rw [condDisagree_zero_right hω₀ hωt hv]; rfl]
  simp_rw [← Finset.sum_mul, sum_toReal, one_mul]

private theorem seqCouplingFinSucc_sum_sq_disagree_le_etv
    (hω₀_fst : ω₀.map Prod.fst = (P.map (splitFinSucc δ)).map Prod.fst)
    (hω₀_dis : (ω₀.toOuterMeasure {ab₀ | ab₀.1 ≠ ab₀.2}).toReal =
      dist ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt_etv : ∀ a₀ ∈ ((P.map (splitFinSucc δ)).map Prod.fst).support,
      ∑ j : Fin n, ((ωt a₀).toOuterMeasure {uvt | uvt.1 j ≠ uvt.2 j}).toReal ^ 2 ≤
        seqCondSumFin (fun _ μ ν => dist μ ν ^ 2)
          (conditionalSnd (P.map (splitFinSucc δ)) a₀) (fun j => p j.succ)) :
    ∑ i : Fin (n + 1),
        ((seqCouplingFinSucc ω₀ ωt).toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ≤
      seqCondSumFin (fun _ μ ν => dist μ ν ^ 2) P p := by
  set P₀ := (P.map (splitFinSucc δ)).map Prod.fst
  rw [Fin.sum_univ_succ, disagree_zero_seqCouplingFinSucc, hω₀_dis, seqCondSumFin_succ]
  simp_rw [disagree_succ_seqCouplingFinSucc, hω₀_fst]
  exact add_le_add le_rfl ((sum_sq_sum_toReal_mul_le P₀ _).trans
    (sum_toReal_mul_mono_support P₀ hωt_etv))

end

end SeqCouplingStep

private theorem exists_martonSeqCoupling_fin :
    ∀ (n : ℕ) {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
      (P : PMF (∀ i : Fin n, δ i)) (p : ∀ i : Fin n, PMF (δ i)),
      P.support ⊆ (pi p).support →
      ∃ ω, IsCoupling ω P (pi p) ∧
        ∑ i : Fin n, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ≤
          seqCondSumFin (fun _ μ ν => dist μ ν ^ 2) P p ∧
        condDisagreeSqLeft ω = seqCondSumFin (fun _ μ ν => oneDimT2 μ ν) P p ∧
        condDisagreeSqRight ω ≤ seqCondSumFin (fun _ μ ν => oneDimT2 ν μ) P p
  | 0, δ, _, P, p, _ => by
      have : Subsingleton (∀ i : Fin 0, δ i) := ⟨fun _ _ => funext fun i => i.elim0⟩
      refine ⟨P.map fun u => (u, u),
        by simpa only [← eq_of_subsingleton P (pi p)] using IsCoupling.refl P,
        by simp [seqCondSumFin],
        by
          rw [condDisagreeSqLeft, seqCondSumFin]
          simp,
        by
          rw [condDisagreeSqRight, condDisagreeSqLeft, seqCondSumFin]
          simp⟩
  | n + 1, δ, _, P, p, hsupp => by
      classical
      set P' := P.map (splitFinSucc δ)
      set P₀ := P'.map Prod.fst
      set pt : ∀ j : Fin n, PMF (δ j.succ) := fun j => p j.succ
      obtain ⟨_, hsuppt⟩ :=
        support_fst_and_conditionalSnd_of_pair_bind (support_map_splitFinSucc_subset hsupp)
      obtain ⟨ω₀, hω₀_fst, hω₀_snd, hω₀_dis⟩ := exists_coupling_toReal_eq_dist P₀ (p 0)
      let hih (a₀ : δ 0) (ha₀ : a₀ ∈ P₀.support) :=
        exists_martonSeqCoupling_fin n (conditionalSnd P' a₀) pt (hsuppt a₀ ha₀)
      let ωt (a₀ : δ 0) :=
        if ha₀ : a₀ ∈ P₀.support then (hih a₀ ha₀).choose
        else indepCoupling (conditionalSnd P' a₀) (pi pt)
      have hωt_coup (a₀ : δ 0) : IsCoupling (ωt a₀) (conditionalSnd P' a₀) (pi pt) := by
        by_cases ha₀ : a₀ ∈ P₀.support
        · rw [show ωt a₀ = (hih a₀ ha₀).choose from dite_eq_left ha₀]
          exact (hih a₀ ha₀).choose_spec.1
        · rw [show ωt a₀ = indepCoupling (conditionalSnd P' a₀) (pi pt) from dite_eq_right ha₀]
          exact isCoupling_indepCoupling _ _
      have hωt_spec (a₀ : δ 0) (ha₀ : a₀ ∈ P₀.support) :=
        (show ωt a₀ = (hih a₀ ha₀).choose from dite_eq_left ha₀).symm ▸ (hih a₀ ha₀).choose_spec.2
      refine ⟨seqCouplingFinSucc ω₀ ωt, isCoupling_seqCouplingFinSucc ⟨hω₀_fst, hω₀_snd⟩ hωt_coup,
        seqCouplingFinSucc_sum_sq_disagree_le_etv hω₀_fst hω₀_dis fun a₀ ha₀ =>
          (hωt_spec a₀ ha₀).1, ?_, ?_⟩
      · rw [condDisagreeSqLeft_seqCouplingFinSucc ⟨hω₀_fst, hω₀_snd⟩ hω₀_dis hωt_coup,
          seqCondSumFin_succ]
        exact congrArg _ (sum_toReal_mul_congr_support P₀ fun a₀ ha₀ => (hωt_spec a₀ ha₀).2.1)
      · refine (condDisagreeSqRight_seqCouplingFinSucc
            ⟨hω₀_fst, hω₀_snd⟩ hω₀_dis hωt_coup).trans ?_
        rw [seqCondSumFin_succ]
        exact add_le_add le_rfl
          (sum_toReal_mul_mono_support P₀ fun a₀ ha₀ => (hωt_spec a₀ ha₀).2.2)

private theorem condDisagreeSqLeft_map_piCongrLeft {n : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (σ : Fin n ≃ ι)
    (ωf : PMF ((∀ k : Fin n, α (σ k)) × (∀ k : Fin n, α (σ k)))) :
    condDisagreeSqLeft
        (ωf.map (Prod.map (Equiv.piCongrLeft α σ) (Equiv.piCongrLeft α σ))) =
      condDisagreeSqLeft ωf := by
  classical
  let ePi := Equiv.piCongrLeft α σ
  let ω := ωf.map (Prod.map ePi ePi)
  have hfst : ω.map Prod.fst = (ωf.map Prod.fst).map ePi := by
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  have hcond (u : ∀ k : Fin n, α (σ k)) (hu : u ∈ (ωf.map Prod.fst).support) :
      conditionalSnd ω (ePi u) = (conditionalSnd ωf u).map ePi := by
    ext v
    rw [conditionalSnd_apply ω (ePi u) (hfst ▸ (PMF.support_map .. ▸ ⟨u, hu, rfl⟩)), hfst,
      map_equiv_apply _ ePi, Equiv.symm_apply_apply,
      show ω (ePi u, v) = ωf (u, ePi.symm v) by
        simpa only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.symm_apply_apply] using map_equiv_apply ωf (Equiv.prodCongr ePi ePi) (ePi u, v),
      map_equiv_apply _ ePi, conditionalSnd_apply ωf u hu]
  rw [condDisagreeSqLeft, condDisagreeSqLeft, ← ePi.sum_comp]
  change ∑ u, ((ω.map Prod.fst) (ePi u)).toReal * _ = _
  simp_rw [hfst, map_equiv_apply (ωf.map Prod.fst) ePi, Equiv.symm_apply_apply]
  refine sum_toReal_mul_congr_support (ωf.map Prod.fst) fun u hu => ?_
  rw [hcond u hu, ← σ.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PMF.toOuterMeasure_map_apply]
  congr 3
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ePi, Equiv.piCongrLeft_apply_apply]

private theorem support_map_piCongrLeft_symm_subset {n : ℕ} {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (σ : Fin n ≃ ι)
    {P : PMF (∀ i, α i)} {p : ∀ i, PMF (α i)} (h : P.support ⊆ (pi p).support) :
    (P.map (Equiv.piCongrLeft α σ).symm).support ⊆ (pi fun k => p (σ k)).support := by
  let _ (i : ι) := Fintype.ofFinite (α i)
  rw [← pi_map_piCongrLeft_symm p σ, PMF.support_map, PMF.support_map]
  exact Set.image_mono h

private theorem seqCondSumFin_le_const_mul_klSum_along {n : ℕ} {ι : Type*} [DecidableEq ι]
    [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)] (σ : Fin n ≃ ι)
    (F : ∀ k : Fin n, PMF (α (σ k)) → PMF (α (σ k)) → ℝ) (c : ℝ)
    {P : PMF (∀ i, α i)} {p : ∀ i, PMF (α i)} (h : P.support ⊆ (pi p).support)
    (hF : ∀ k μ, μ.support ⊆ (p (σ k)).support → F k μ (p (σ k)) ≤ c * klSum μ (p (σ k))) :
    seqCondSumFin F (P.map (Equiv.piCongrLeft α σ).symm) (fun k => p (σ k)) ≤
      c * klSum P (pi p) := by
  have hsupp := support_map_piCongrLeft_symm_subset σ h
  rw [← klSum_map_equiv P (pi p) (Equiv.piCongrLeft α σ).symm, pi_map_piCongrLeft_symm p σ,
    klSum_pi_eq_seqCondSumFin _ _ hsupp, seqCondSumFin_const_mul]
  exact seqCondSumFin_mono_on_support hsupp hF

section PublicTheorems

variable {n : ℕ} {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- **Expected conditional squared TV bound**: along any ordering `σ : Fin n ≃ ι`,
`expectedCondTVSq σ P p ≤ klSum P (pi p) / 2`. -/
theorem expectedCondTVSq_le_half_klSum [DecidableEq ι] (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    expectedCondTVSq σ P p ≤ klSum P (pi p) / 2 := by
  rw [expectedCondTVSq]
  linarith [seqCondSumFin_le_const_mul_klSum_along σ (fun _ μ ν => dist μ ν ^ 2) (1 / 2) h
    fun _ _ hsub => by linarith [two_mul_dist_sq_le_klSum hsub]]

/-- `expectedCondTVSq σ P p ≤ seqCondT2Left σ P p` along any coordinate ordering `σ`. -/
theorem expectedCondTVSq_le_seqCondT2Left (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    expectedCondTVSq σ P p ≤ seqCondT2Left σ P p :=
  seqCondSumFin_mono_on_support (support_map_piCongrLeft_symm_subset σ h) fun _ μ _ =>
    dist_sq_le_oneDimT2 μ _

/-- `expectedCondTVSq σ P p ≤ seqCondT2RightUpper σ P p` along any coordinate ordering `σ`. -/
theorem expectedCondTVSq_le_seqCondT2RightUpper (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    expectedCondTVSq σ P p ≤ seqCondT2RightUpper σ P p :=
  seqCondSumFin_mono_on_support (support_map_piCongrLeft_symm_subset σ h) fun _ μ _ =>
    dist_sq_le_oneDimT2_swap μ _

/-- **Marton–Samson joint conditional $T_2$ tensorization** [Marton1996, Samson2000,
BoucheronLugosiMassart2013]: along any coordinate ordering `σ : Fin n ≃ ι`,
`seqCondT2Left σ P p + seqCondT2RightUpper σ P p ≤ 2 * klSum P (pi p)`. -/
theorem seqCondT2Left_add_rightUpper_le_two_mul_klSum [DecidableEq ι] (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    seqCondT2Left σ P p + seqCondT2RightUpper σ P p ≤ 2 * klSum P (pi p) := by
  rw [seqCondT2Left, seqCondT2RightUpper, seqCondSumFin_add]
  exact seqCondSumFin_le_const_mul_klSum_along σ (fun _ μ ν => oneDimT2 μ ν + oneDimT2 ν μ) 2 h
    fun _ _ hsub => oneDimT2_add_swap_le_two_mul_klSum hsub

/-- **Dembo's `2 * (1 - θ)` tensorized $X$-conditioned $T_2$ inequality** [Dembo1997]:
if `θ` lower-bounds `(p i a).toReal` on `(p i).support` for every `i`, then
`seqCondT2Left σ P p ≤ 2 * (1 - θ) * klSum P (pi p)`. -/
theorem seqCondT2Left_le_dembo_klSum [DecidableEq ι] (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support)
    {θ : ℝ} (hθ : ∀ i, ∀ a ∈ (p i).support, θ ≤ (p i a).toReal) :
    seqCondT2Left σ P p ≤ 2 * (1 - θ) * klSum P (pi p) :=
  seqCondSumFin_le_const_mul_klSum_along σ (fun _ μ ν => oneDimT2 μ ν) (2 * (1 - θ)) h
    fun k _ hsub => oneDimT2_le_dembo_klSum hsub (hθ (σ k))

/-- **Dembo's `2 * (1 - θ)` tensorized $Y$-conditioned $T_2$ inequality** [Dembo1997]:
if `θ` lower-bounds `(p i a).toReal` on `(p i).support` for every `i`, then
`seqCondT2RightUpper σ P p ≤ 2 * (1 - θ) * klSum P (pi p)`. -/
theorem seqCondT2RightUpper_le_dembo_klSum [DecidableEq ι] (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support)
    {θ : ℝ} (hθ : ∀ i, ∀ a ∈ (p i).support, θ ≤ (p i a).toReal) :
    seqCondT2RightUpper σ P p ≤ 2 * (1 - θ) * klSum P (pi p) :=
  seqCondSumFin_le_const_mul_klSum_along σ (fun _ μ ν => oneDimT2 ν μ) (2 * (1 - θ)) h
    fun k _ hsub => oneDimT2_swap_le_dembo_klSum hsub (hθ (σ k))

/-- **Full Marton–Samson sequential coupling theorem along an arbitrary ordering `σ : Fin n ≃ ι`**:
constructs a single joint coupling `ω` of `P` and `pi p` witnessing simultaneously:
1. `∑ i, dist (P.map (· i)) (p i) ^ 2 ≤ ∑ i, Pr_ω[u i ≠ v i] ^ 2 ≤ expectedCondTVSq σ P p`,
2. `condDisagreeSqLeft ω = seqCondT2Left σ P p`,
3. `condDisagreeSqRight ω ≤ seqCondT2RightUpper σ P p`, and
4. `condDisagreeSqLeft ω + condDisagreeSqRight ω ≤ 2 * klSum P (pi p)`. -/
theorem exists_martonSeqCoupling_along [DecidableEq ι] (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    ∃ ω, IsCoupling ω P (pi p) ∧
      ∑ i : ι, dist (P.map fun u => u i) (p i) ^ 2 ≤
        ∑ i : ι, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ∧
      ∑ i : ι, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ≤
        expectedCondTVSq σ P p ∧
      condDisagreeSqLeft ω = seqCondT2Left σ P p ∧
      condDisagreeSqRight ω ≤ seqCondT2RightUpper σ P p ∧
      condDisagreeSqLeft ω + condDisagreeSqRight ω ≤ 2 * klSum P (pi p) := by
  let ePi := (Equiv.piCongrLeft α σ).symm
  obtain ⟨ωf, hωf_coup, hωf_etv, hωf_left, hωf_right⟩ :=
    exists_martonSeqCoupling_fin n (P.map ePi) (fun k => p (σ k))
      (support_map_piCongrLeft_symm_subset σ h)
  let ω := ωf.map (Prod.map ePi.symm ePi.symm)
  have hω_coup : IsCoupling ω P (pi p) := isCoupling_map_piCongrLeft σ hωf_coup
  have hdis_sum : ∑ i : ι, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 =
      ∑ k : Fin n, (ωf.toOuterMeasure {uv | uv.1 k ≠ uv.2 k}).toReal ^ 2 := by
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    congr 3
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd, ePi,
      Equiv.symm_symm, Equiv.piCongrLeft_apply_apply]
  have hright_le : condDisagreeSqRight ω ≤ seqCondT2RightUpper σ P p := by
    have hswap : ω.map Prod.swap =
        (ωf.map Prod.swap).map (Prod.map (Equiv.piCongrLeft α σ) (Equiv.piCongrLeft α σ)) := by
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    rw [condDisagreeSqRight, hswap, condDisagreeSqLeft_map_piCongrLeft]
    exact hωf_right
  have hleft : condDisagreeSqLeft ω = seqCondT2Left σ P p :=
    (condDisagreeSqLeft_map_piCongrLeft σ ωf).trans hωf_left
  refine ⟨ω, hω_coup, Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg
      (pi_map_eval p i ▸ dist_map_eval_le_disagree i hω_coup) 2,
    hdis_sum ▸ hωf_etv, hleft, hright_le, ?_⟩
  rw [hleft]
  exact (add_le_add le_rfl hright_le).trans (seqCondT2Left_add_rightUpper_le_two_mul_klSum σ P p h)

/-- **Dembo conditional $T_2$ coupling existence**: under a uniform coordinate support floor
`θ ≤ p i a` on `(p i).support`, there exists a single coupling `ω` of `P` and `pi p` with
`condDisagreeSqLeft ω ≤ 2 * (1 - θ) * klSum P (pi p)`,
`condDisagreeSqRight ω ≤ 2 * (1 - θ) * klSum P (pi p)`, and
`condDisagreeSqLeft ω + condDisagreeSqRight ω ≤ 2 * klSum P (pi p)`. -/
theorem exists_isCoupling_condDisagreeSq_le_dembo [DecidableEq ι]
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i))
    (h : P.support ⊆ (pi p).support) {θ : ℝ}
    (hθ : ∀ i, ∀ a ∈ (p i).support, θ ≤ (p i a).toReal) :
    ∃ ω, IsCoupling ω P (pi p) ∧
      condDisagreeSqLeft ω ≤ 2 * (1 - θ) * klSum P (pi p) ∧
      condDisagreeSqRight ω ≤ 2 * (1 - θ) * klSum P (pi p) ∧
      condDisagreeSqLeft ω + condDisagreeSqRight ω ≤ 2 * klSum P (pi p) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨ω, hω, _, _, hL, hR, hLR⟩ := exists_martonSeqCoupling_along σ P p h
  exact ⟨ω, hω, hL ▸ seqCondT2Left_le_dembo_klSum σ P p h hθ,
    hR.trans (seqCondT2RightUpper_le_dembo_klSum σ P p h hθ), hLR⟩

/-- **Weighted $W_{1, w}$ bound via `expectedCondTVSq`**: refines `sq_weightedWasserstein1_pi_le`
through the intermediate coordinate-ordered expected squared conditional TV
`W_{1, w}(P, pi p)² ≤ (∑ i, w i²) * expectedCondTVSq σ P p`. -/
theorem sq_weightedWasserstein1_pi_le_expectedCondTVSq [DecidableEq ι] (σ : Fin n ≃ ι)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i))
    (h : P.support ⊆ (pi p).support) :
    weightedWasserstein1 w P (pi p) ^ 2 ≤ (∑ i, w i ^ 2) * expectedCondTVSq σ P p := by
  obtain ⟨ω, hω_coup, _, hω_etv, _, _, _⟩ := exists_martonSeqCoupling_along σ P p h
  exact (sq_weightedWasserstein1_le_of_isCoupling hw hω_coup).trans
    (mul_le_mul_of_nonneg_left hω_etv (Finset.sum_nonneg fun i _ => sq_nonneg (w i)))

/-- **Sharp uniform Boolean hypercube sandwich**: on `ι → Bool` relative to the uniform product
`pi (fun _ => PMF.uniformOfFintype Bool)`, along any ordering `σ : Fin n ≃ ι`,
`expectedCondTVSq ≤ seqCondT2Left ≤ 2 * expectedCondTVSq = seqCondT2RightUpper ≤ klSum` (factor 1
in place of 2 for both `T_2^{σ, X}` and `T̃_2^{σ, Y}`). -/
theorem uniformBool_marton_sandwich [DecidableEq ι] (σ : Fin n ≃ ι) (P : PMF (ι → Bool)) :
    let U : ι → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    expectedCondTVSq σ P U ≤ seqCondT2Left σ P U ∧
      seqCondT2Left σ P U ≤ 2 * expectedCondTVSq σ P U ∧
      2 * expectedCondTVSq σ P U = seqCondT2RightUpper σ P U ∧
      seqCondT2RightUpper σ P U ≤ klSum P (pi U) := by
  intro U
  have hsupp : P.support ⊆ (pi U).support := fun u _ =>
    (mem_support_pi_iff U u).mpr fun _ => by simp [U, PMF.mem_support_iff]
  refine ⟨expectedCondTVSq_le_seqCondT2Left σ P U hsupp, ?_, ?_, ?_⟩
  · rw [seqCondT2Left, expectedCondTVSq, seqCondSumFin_const_mul]
    exact seqCondSumFin_mono_on_support (support_map_piCongrLeft_symm_subset σ hsupp) fun _ μ _ =>
      (oneDimT2_uniformBool_sandwich μ).2.1
  · rw [expectedCondTVSq, seqCondT2RightUpper, seqCondSumFin_const_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg _ (oneDimT2_uniformBool_sandwich _).2.2.1
  · rw [seqCondT2RightUpper]
    simpa only [one_mul] using
      seqCondSumFin_le_const_mul_klSum_along σ (fun _ μ ν => oneDimT2 ν μ) 1 hsupp
        fun _ μ _ => by simpa only [one_mul] using (oneDimT2_uniformBool_sandwich μ).2.2.2

end PublicTheorems

end SequentialTensorization

end Cslib.Probability.PMF
