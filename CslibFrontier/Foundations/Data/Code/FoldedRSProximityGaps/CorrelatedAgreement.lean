/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Echelon
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.FoldedWronskian
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GWCramerExtract
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GWLinearSystem
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GridInjection
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.SymbolicGW
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unified Capacity-Achieving Correlated Agreement for Folded Reed–Solomon Codes

This module combines the symbolic Guruswami–Wang linear system (`gw_setup_subcase_B`),
single-system Cramer extraction (`gw_extend_eval_rows_and_extract`), iterated kernel shrinkage
(`iterated_kernel_shrinkage`), and sub-coordinate point sampling (`point_sampling_injection_count`)
to prove unified zero-loss correlated agreement over arbitrary linearly independent polynomial
families, along with its corollaries for affine subspaces, low-degree parameterized curves, and
multilinear hypercube folding.

This module lifts Wronskian-type local-kernel nullity bounds on subspaces `V ≤ degreeLT F k` to the
weighted polymatroid hereditary bound `IsHereditarilyBounded` with constant `MStar k s d`, and
applies it with `folded_wronskian_nullity_bound` to establish iterated kernel shrinkage over
`m`-tuples of folded Reed–Solomon evaluation blocks.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.frs_correlated_agreement_iks`: unified capacity-achieving
  correlated agreement via Iterated Kernel Shrinkage.
* `Cslib.Code.FoldedRSProximityGaps.frs_correlated_agreement_pts`: companion correlated agreement
  via sub-coordinate point sampling.
* `Cslib.Code.FoldedRSProximityGaps.frs_ca_affine_subspace`: affine subspaces achieve soundness
  error completely independent of subspace dimension `p`.
* `Cslib.Code.FoldedRSProximityGaps.frs_ca_low_degree_curve`: degree-`p` parameterized curves
  (`Δ = p`).
* `Cslib.Code.FoldedRSProximityGaps.frs_ca_multilinear_folding`: multilinear hypercube folding
  (`2^ℓ` words with `Δ = ℓ`).
* `Cslib.Code.FoldedRSProximityGaps.isHereditarilyBounded_of_nullity_bound`: lifts any
  Wronskian-type local-kernel nullity bound for a predicate-defined local kernel family to
  `IsHereditarilyBounded Finset.univ (fun α => localKer α V) μ (MStar k s d)`.
* `Cslib.Code.FoldedRSProximityGaps.iterated_kernel_shrinkage`: lower bound on the number of
  `m`-tuples in `S` on which folded block evaluation is injective on `V`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial Finset

/-- Lift a Wronskian-type local-kernel nullity bound on subspaces of `degreeLT F k` to the weighted
polymatroid hereditary condition `IsHereditarilyBounded` with constant `MStar k s d`. -/
theorem isHereditarilyBounded_of_nullity_bound {F ι : Type*} [Field F] [Fintype ι]
    {s k d : ℕ} (hs : 1 ≤ s) (hdk : d ≤ k) (hds : d ≤ s)
    (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F k) (hd : Module.finrank F V = d)
    (localKer : ι → (W : Submodule F F[X]) → Submodule F W)
    (Pker : ι → F[X] → Prop)
    (hmem : ∀ (α : ι) (W : Submodule F F[X]) (w : W), w ∈ localKer α W ↔ Pker α w.val)
    (hnull : ∀ (U' : Submodule F F[X]), U' ≤ Polynomial.degreeLT F k →
      ∀ {u : ℕ}, Module.finrank F U' = u → 1 ≤ u → u ≤ k → u ≤ s →
        (s - u + 1) * ∑ α : ι, Module.finrank F (localKer α U') ≤ u * (k - u))
    (μ : ι → ℝ) (hμ : ∀ α, 0 ≤ μ α ∧ μ α ≤ 1) :
    IsHereditarilyBounded (Finset.univ : Finset ι) (fun α => localKer α V) μ (MStar k s d) := by
  have hdegLT := degreeLT_finiteDimensional F k
  have : FiniteDimensional F (Polynomial.degreeLT F k) := hdegLT.left
  have : FiniteDimensional F V :=
    FiniteDimensional.of_injective (Submodule.inclusion hV) (Submodule.inclusion_injective hV)
  refine ⟨fun α _ => (hμ α).left, MStar_nonneg hs, fun U => ?_⟩
  let u := Module.finrank F U
  by_cases hu0 : u = 0
  · have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hu0
    subst hbot
    have hinf0 : ∀ α : ι, Module.finrank F (localKer α V ⊓ ⊥ : Submodule F V) = 0 := fun α => by
      rw [inf_bot_eq, finrank_bot]
    simp [hinf0]
  · have hu1 : 1 ≤ u := by omega
    have hud : u ≤ d := by simpa only [u, hd] using Submodule.finrank_le U
    let U' : Submodule F F[X] := U.map V.subtype
    have hU'_le : U' ≤ Polynomial.degreeLT F k := by
      rintro x ⟨v, _, rfl⟩
      exact hV v.property
    have hU'_dim : Module.finrank F U' = u := Submodule.finrank_map_subtype_eq V U
    have hker_eq : ∀ α : ι,
        Module.finrank F (localKer α V ⊓ U : Submodule F V) = Module.finrank F (localKer α U') := by
      intro α
      let e : (localKer α V ⊓ U : Submodule F V) ≃ₗ[F] localKer α U' :=
        { toFun := fun x =>
            ⟨⟨x.val.val, ⟨x.val, x.property.right, rfl⟩⟩,
              (hmem α U' _).mpr ((hmem α V x.val).mp x.property.left)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y =>
            let v : V :=
              ⟨y.val.val, by rcases y.val.property with ⟨w, _, hw⟩; rw [← hw]; exact w.property⟩
            ⟨v, (hmem α V v).mpr ((hmem α U' y.val).mp y.property), by
              rcases y.val.property with ⟨w, hwU, hw⟩
              have hv_eq : v = w := Subtype.ext hw.symm
              rw [hv_eq]; exact hwU⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have hwr := hnull U' hU'_le hU'_dim hu1 (hud.trans hdk) (hud.trans hds)
    have hwrR : ((s : ℝ) - (u : ℝ) + 1) * (∑ α : ι, (Module.finrank F (localKer α U') : ℝ)) ≤
        (u : ℝ) * ((k : ℝ) - (u : ℝ)) := by
      have h1 : (((s - u + 1) * ∑ α : ι, Module.finrank F (localKer α U') : ℕ) : ℝ) ≤
          ((u * (k - u) : ℕ) : ℝ) := by exact_mod_cast hwr
      push_cast [Nat.cast_sub (hud.trans hds), Nat.cast_sub (hud.trans hdk)] at h1
      exact h1
    have hsu_pos : (0 : ℝ) < (s : ℝ) - (u : ℝ) + 1 := by
      have : (u : ℝ) ≤ s := Nat.cast_le.mpr (hud.trans hds)
      linarith
    have hsum_le : ∑ α : ι, (Module.finrank F (localKer α U') : ℝ) ≤
        (u : ℝ) * (((k : ℝ) - (u : ℝ)) / ((s : ℝ) - (u : ℝ) + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hsu_pos, mul_comm]
      exact hwrR
    calc ∑ α : ι, μ α * (Module.finrank F (localKer α V ⊓ U : Submodule F V) : ℝ)
        ≤ ∑ α : ι, 1 * (Module.finrank F (localKer α U') : ℝ) := by
          apply Finset.sum_le_sum
          intro α _
          rw [hker_eq α]
          exact mul_le_mul_of_nonneg_right (hμ α).right (Nat.cast_nonneg _)
      _ = ∑ α : ι, (Module.finrank F (localKer α U') : ℝ) := by simp only [one_mul]
      _ ≤ (u : ℝ) * (((k : ℝ) - (u : ℝ)) / ((s : ℝ) - (u : ℝ) + 1)) := hsum_le
      _ ≤ (u : ℝ) * MStar k s d :=
          mul_le_mul_of_nonneg_left (psi_le_MStar hs hu1 hud hdk hds) (Nat.cast_nonneg _)
      _ = MStar k s d * (u : ℝ) := mul_comm _ _

/-- Local-kernel dimension shrinkage sum over `m`-tuples of blocks (core of Lemma 14). -/
private lemma sum_finrank_iterated_ker_le {F : Type*} [Field F]
    (P : FRSParams F) (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F P.k)
    {d : ℕ} (hd : Module.finrank F V = d) (hdk : d ≤ P.k) (hds : d ≤ P.s)
    (S : Finset P.D) :
    ∀ m : ℕ,
      (∑ T : Fin m → S,
        (Module.finrank F
          (⨅ a : Fin m, frsLocalKer P.s P.γ ((T a).val : F) V : Submodule F V) : ℝ)) ≤
        (d : ℝ) * (MStar P.k P.s d) ^ m := by
  classical
  have hdegLT := degreeLT_finiteDimensional F P.k
  have : FiniteDimensional F (Polynomial.degreeLT F P.k) := hdegLT.left
  have : FiniteDimensional F V :=
    FiniteDimensional.of_injective (Submodule.inclusion hV) (Submodule.inclusion_injective hV)
  let μ : P.D → ℝ := fun α => if α ∈ S then 1 else 0
  have hhb : IsHereditarilyBounded (Finset.univ : Finset P.D)
      (fun α => frsLocalKer P.s P.γ (α : F) V) μ (MStar P.k P.s d) :=
    isHereditarilyBounded_of_nullity_bound P.hs hdk hds V hV hd
      (fun (α : P.D) W => frsLocalKer P.s P.γ (α : F) W)
      (fun (α : P.D) f => frsEval P.s P.γ (α : F) f = 0)
      (fun _ _ _ => Iff.rfl)
      (fun U' hU' _ hU'dim hu1 huk hus =>
        folded_wronskian_nullity_bound P U' hU' hU'dim hu1 huk hus)
      μ (fun α => by dsimp only [μ]; split_ifs <;> constructor <;> norm_num)
  intro m
  induction m with
  | zero =>
    have hcard1 : (Finset.univ : Finset (Fin 0 → S)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim f Fin.elim0
    rw [hcard1, Finset.sum_singleton, pow_zero, mul_one]
    have htop :
        (⨅ a : Fin 0, frsLocalKer P.s P.γ (((Fin.elim0 a : S).val : F)) V : Submodule F V) = ⊤ :=
      by simp
    rw [htop, finrank_top, hd]
  | succ m ih =>
    let e : S × (Fin m → S) ≃ (Fin (m + 1) → S) :=
      { toFun := fun p => Fin.cons p.fst p.snd
        invFun := fun T => (T 0, Fin.tail T)
        left_inv := fun ⟨a, T⟩ => by ext <;> simp
        right_inv := fun T => by simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    have hstep : ∀ T' : Fin m → S,
        let U : Submodule F V := ⨅ a : Fin m, frsLocalKer P.s P.γ ((T' a).val : F) V
        (∑ α : S, (Module.finrank F (⨅ a : Fin (m + 1),
            frsLocalKer P.s P.γ ((e (α, T') a).val : F) V : Submodule F V) : ℝ)) ≤
          (Module.finrank F U : ℝ) * MStar P.k P.s d := by
      intro T' U
      have hinf_eq : ∀ α : S,
          (⨅ a : Fin (m + 1), frsLocalKer P.s P.γ ((e (α, T') a).val : F) V : Submodule F V) =
            frsLocalKer P.s P.γ (α.val : F) V ⊓ U := by
        intro α
        apply le_antisymm
        · exact le_inf (iInf_le _ 0) (le_iInf fun a => iInf_le _ a.succ)
        · refine le_iInf fun a => ?_
          induction a using Fin.cases with
          | zero => exact inf_le_left
          | succ a' => exact inf_le_right.trans (iInf_le _ a')
      calc ∑ α : S, (Module.finrank F (⨅ a : Fin (m + 1),
              frsLocalKer P.s P.γ ((e (α, T') a).val : F) V : Submodule F V) : ℝ)
          = ∑ α : S, (Module.finrank F
              (frsLocalKer P.s P.γ (α.val : F) V ⊓ U : Submodule F V) : ℝ) :=
            Finset.sum_congr rfl fun α _ => by rw [hinf_eq α]
        _ = ∑ α ∈ S, (Module.finrank F
              (frsLocalKer P.s P.γ (α : F) V ⊓ U : Submodule F V) : ℝ) :=
            Finset.sum_attach S fun α =>
              (Module.finrank F (frsLocalKer P.s P.γ (α : F) V ⊓ U : Submodule F V) : ℝ)
        _ = ∑ α : P.D, μ α * (Module.finrank F
              (frsLocalKer P.s P.γ (α : F) V ⊓ U : Submodule F V) : ℝ) := by
            simp only [μ, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        _ ≤ MStar P.k P.s d * (Module.finrank F U : ℝ) := hhb.right.right U
        _ = (Module.finrank F U : ℝ) * MStar P.k P.s d := mul_comm _ _
    calc ∑ T' : Fin m → S, ∑ α : S, (Module.finrank F (⨅ a : Fin (m + 1),
            frsLocalKer P.s P.γ ((e (α, T') a).val : F) V : Submodule F V) : ℝ)
        ≤ ∑ T' : Fin m → S, (Module.finrank F (⨅ a : Fin m,
            frsLocalKer P.s P.γ ((T' a).val : F) V : Submodule F V) : ℝ) * MStar P.k P.s d :=
          Finset.sum_le_sum fun T' _ => hstep T'
      _ = (∑ T' : Fin m → S, (Module.finrank F (⨅ a : Fin m,
            frsLocalKer P.s P.γ ((T' a).val : F) V : Submodule F V) : ℝ)) * MStar P.k P.s d :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((d : ℝ) * (MStar P.k P.s d) ^ m) * MStar P.k P.s d :=
          mul_le_mul_of_nonneg_right ih (MStar_nonneg P.hs)
      _ = (d : ℝ) * (MStar P.k P.s d) ^ (m + 1) := by rw [pow_succ, mul_assoc]

open scoped Classical in
/-- Lemma 14: Iterated folded-Wronskian kernel shrinkage over `m`-tuples of blocks. -/
theorem iterated_kernel_shrinkage {F : Type*} [Field F] (P : FRSParams F)
    (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F P.k)
    {d : ℕ} (hd : Module.finrank F V = d) (hdk : d ≤ P.k) (hds : d ≤ P.s)
    (S : Finset P.D) (m : ℕ) :
    ((S.card : ℝ) ^ m - (d : ℝ) * (MStar P.k P.s d) ^ m) ≤
      ((Finset.univ.filter (fun T : Fin m → S =>
        ∀ v ∈ V, (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0)).card : ℝ) := by
  have hdegLT := degreeLT_finiteDimensional F P.k
  have : FiniteDimensional F (Polynomial.degreeLT F P.k) := hdegLT.left
  have : FiniteDimensional F V :=
    FiniteDimensional.of_injective (Submodule.inclusion hV) (Submodule.inclusion_injective hV)
  let Good := Finset.univ.filter (fun T : Fin m → S =>
    ∀ v ∈ V, (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0)
  let Bad := Finset.univ.filter (fun T : Fin m → S =>
    ¬ ∀ v ∈ V, (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0)
  have hpart : Good.card + Bad.card = S.card ^ m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → S)))
      (p := fun T : Fin m → S => ∀ v ∈ V, (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hsum
    exact hsum
  have hBad_le : (Bad.card : ℝ) ≤ (d : ℝ) * (MStar P.k P.s d) ^ m := by
    have hge1 : ∀ T ∈ Bad, (1 : ℝ) ≤ (Module.finrank F
        (⨅ a : Fin m, frsLocalKer P.s P.γ ((T a).val : F) V : Submodule F V) : ℝ) := by
      intro T hT
      have hnot := (Finset.mem_filter.mp hT).right
      push Not at hnot
      obtain ⟨v, hvV, hv0, hvne⟩ := hnot
      have hmem : (⟨v, hvV⟩ : V) ∈
          (⨅ a : Fin m, frsLocalKer P.s P.γ ((T a).val : F) V : Submodule F V) :=
        (Submodule.mem_iInf _).mpr hv0
      exact_mod_cast one_le_finrank_of_exists_ne_zero hmem fun h0 => hvne (congrArg Subtype.val h0)
    calc (Bad.card : ℝ)
        = ∑ _T ∈ Bad, (1 : ℝ) := by simp
      _ ≤ ∑ T ∈ Bad, (Module.finrank F
            (⨅ a : Fin m, frsLocalKer P.s P.γ ((T a).val : F) V : Submodule F V) : ℝ) :=
          Finset.sum_le_sum hge1
      _ ≤ ∑ T : Fin m → S, (Module.finrank F
            (⨅ a : Fin m, frsLocalKer P.s P.γ ((T a).val : F) V : Submodule F V) : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ ≤ (d : ℝ) * (MStar P.k P.s d) ^ m := sum_finrank_iterated_ker_le P V hV hd hdk hds S m
  have hpartR : (Good.card : ℝ) + (Bad.card : ℝ) = (S.card : ℝ) ^ m := by exact_mod_cast hpart
  linarith

end Cslib.Code.FoldedRSProximityGaps

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial MvPolynomial Finset

/-- Shared density-to-correlated-agreement driver combining `gw_setup_subcase_B`, double-counting
pigeonhole over a witness space `Ω`, and `gw_extend_eval_rows_and_extract`. -/
private theorem frs_correlated_agreement_of_density.{u} {F : Type u} [Field F] [DecidableEq F]
    {ℓ p Δ r t qA : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (A : Fin ℓ → Finset F) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (f : (Fin ℓ → F) → F[X]) (hf : ∀ z ∈ H, f z ∈ frsList P (evalWordFamily P Φ u z) t)
    {σ : ℝ} (hσ_pos : 0 < σ)
    (hsize : ((P.k * gwDZ P.D.card P.k P.s r Δ : ℝ) +
      ((P.k * gwDZ P.D.card P.k P.s r Δ +
        (P.D.card - t + 1) * gwBZ P.D.card P.k P.s r Δ : ℝ)) / σ) *
        (Fintype.piFinset A).card < (qA * H.card : ℝ))
    (hdensity : ∀ (Igood : Finset (Fin P.k)) (d : ℕ)
      (Lmat : Matrix (Fin P.k) (Fin P.k) (MvPolynomial (Fin ℓ) F))
      (H1 : Finset (Fin ℓ → F)),
      d ≤ gwDMax P.k r → H1 ⊆ H →
      (∀ z ∈ H1, Module.finrank F (gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood) = d) →
      ∃ (Ω : Type u) (_ : Fintype Ω) (_ : Nonempty Ω) (ι : Type) (_ : Finite ι)
        (evalPts : Ω → ι → P.D × Fin P.s),
        ∀ z ∈ H1, σ * (Fintype.card Ω : ℝ) ≤
          open scoped Classical in
          ((Finset.univ.filter (fun ω : Ω =>
            (∀ i : ι, (evalPts ω i).fst ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z)) ∧
            (∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
              (∀ i : ι, v.eval (P.γ ^ ((evalPts ω i).snd : ℕ) * ((evalPts ω i).fst : F)) = 0) →
                v = 0))).card : ℝ)) :
    ∃ g ∈ canonicalList P u t, ∃ z ∈ H, evalPolyTuple Φ g z = f z := by
  classical
  let dZ := gwDZ P.D.card P.k P.s r Δ
  let BZ := gwBZ P.D.card P.k P.s r Δ
  have herr_eq : (P.k * dZ : ℝ) + ((P.k * dZ + (P.D.card - t + 1) * BZ : ℝ)) / σ =
      ((P.k * dZ : ℕ) : ℝ) + (((P.k * dZ + (P.D.card - t + 1) * BZ : ℕ) : ℝ)) / σ := by
    push_cast [Nat.cast_sub hthi]
    rfl
  have hH_gt_kdZ : ((P.k * dZ : ℕ) : ℝ) * (Fintype.piFinset A).card < (qA * H.card : ℝ) := by
    have hnn : (0 : ℝ) ≤ (((P.k * dZ + (P.D.card - t + 1) * BZ : ℕ) : ℝ)) / σ :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hσ_pos)
    have hmul := mul_le_mul_of_nonneg_right
      (show ((P.k * dZ : ℕ) : ℝ) ≤
        ((P.k * dZ : ℕ) : ℝ) + (((P.k * dZ + (P.D.card - t + 1) * BZ : ℕ) : ℝ)) / σ by linarith)
      (Nat.cast_nonneg (Fintype.piFinset A).card)
    rw [herr_eq] at hsize
    linarith
  obtain ⟨Igood, d, Lmat, rhs, H1, hIgood_card, hd_le_dmax, hH1_sub, hLdeg, hrhs_deg,
    hH1_size, hsys1, hli_dim1⟩ :=
    gw_setup_subcase_B P Φ hr1 hrs hkn htlo A hq u H hH f hf hH_gt_kdZ
  have hH1_gt : ((P.k * dZ + (P.D.card - t + 1) * BZ : ℕ) : ℝ) / σ *
      (Fintype.piFinset A).card < (qA * H1.card : ℝ) := by
    rw [herr_eq] at hsize
    linarith
  obtain ⟨Ω, _, _, ι, _, evalPts, hcount_z⟩ :=
    hdensity Igood d Lmat H1 hd_le_dmax hH1_sub (fun z hz => (hli_dim1 z hz).right)
  let goodPair (z : Fin ℓ → F) (ω : Ω) : Prop :=
    (∀ i : ι, (evalPts ω i).fst ∈ frsAgreeSet P (evalWordFamily P Φ u z) (f z)) ∧
    (∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
      (∀ i : ι, v.eval (P.γ ^ ((evalPts ω i).snd : ℕ) * ((evalPts ω i).fst : F)) = 0) → v = 0)
  have hex_ω : ∃ ω : Ω, σ * (H1.card : ℝ) ≤ ((H1.filter (fun z => goodPair z ω)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ ω : Ω, ((H1.filter (fun z => goodPair z ω)).card : ℝ) <
        ∑ _ω : Ω, σ * (H1.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hall ω
    have hsum_ge : (H1.card : ℝ) * (σ * (Fintype.card Ω : ℝ)) ≤
        ∑ ω : Ω, ((H1.filter (fun z => goodPair z ω)).card : ℝ) := by
      have hswap : ∑ ω : Ω, ((H1.filter (fun z => goodPair z ω)).card : ℝ) =
          ∑ z ∈ H1, ((Finset.univ.filter (fun ω : Ω => goodPair z ω)).card : ℝ) := by
        have hnat : ∑ ω : Ω, (H1.filter (fun z => goodPair z ω)).card =
            ∑ z ∈ H1, (Finset.univ.filter (fun ω : Ω => goodPair z ω)).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
        exact_mod_cast hnat
      rw [hswap]
      calc (H1.card : ℝ) * (σ * (Fintype.card Ω : ℝ))
          = ∑ _z ∈ H1, σ * (Fintype.card Ω : ℝ) := by simp
        _ ≤ ∑ z ∈ H1, ((Finset.univ.filter (fun ω : Ω => goodPair z ω)).card : ℝ) :=
            Finset.sum_le_sum hcount_z
    have hrhs_eq : ∑ _ω : Ω, σ * (H1.card : ℝ) = (H1.card : ℝ) * (σ * (Fintype.card Ω : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    linarith
  obtain ⟨ω, hω⟩ := hex_ω
  let H2 := H1.filter (fun z => goodPair z ω)
  have hH2_size : ((P.k * dZ + (P.D.card - t + 1) * BZ : ℕ) : ℝ) * (Fintype.piFinset A).card <
      (qA * H2.card : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hH1_gt hσ_pos
    have hcancel : σ * (((P.k * dZ + (P.D.card - t + 1) * BZ : ℕ) : ℝ) / σ *
        (Fintype.piFinset A).card) =
        ((P.k * dZ + (P.D.card - t + 1) * BZ : ℕ) : ℝ) * (Fintype.piFinset A).card := by
      field_simp [ne_of_gt hσ_pos]
    have hle : σ * (qA * H1.card : ℝ) ≤ (qA * H2.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg qA)
      linarith
    linarith
  exact gw_extend_eval_rows_and_extract P Φ hr1 hrs hkn htlo hthi A hq u H H1 H2 hH hH1_sub
    (Finset.filter_subset _ _) f hf Igood hIgood_card Lmat rhs hLdeg hrhs_deg hsys1
    (fun z hz => (hli_dim1 z hz).left) (evalPts ω)
    (fun z hz i => (Finset.mem_filter.mp hz).right.left i)
    (fun z hz v hv hv_ev => (Finset.mem_filter.mp hz).right.right v hv hv_ev) hH2_size

/-- Theorem 16: Unified capacity-achieving correlated agreement via Iterated Kernel Shrinkage. -/
theorem frs_correlated_agreement_iks {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t m qA : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (f : (Fin ℓ → F) → F[X]) (hf : ∀ z ∈ H, f z ∈ frsList P (evalWordFamily P Φ u z) t)
    (hsize : errIKS P.D.card P.k P.s r t Δ m * (Fintype.piFinset A).card < (qA * H.card : ℝ)) :
    ∃ g ∈ canonicalList P u t, ∃ z ∈ H, evalPolyTuple Φ g z = f z := by
  classical
  have _ := hq1
  have hn_pos : (0 : ℝ) < (P.D.card : ℝ) := Nat.cast_pos.mpr P.hD.card_pos
  have hσ_pos : 0 < sigmaIKS P.D.card P.k P.s r t m := div_pos (sub_pos.mpr hm) (pow_pos hn_pos m)
  refine frs_correlated_agreement_of_density P Φ hr1 hrs hkn htlo hthi A hq u H hH f hf hσ_pos
    hsize fun Igood d Lmat H1 hd_le_dmax hH1_sub hdim1 => ?_
  refine ⟨Fin m → P.D, inferInstance, ⟨fun _ => ⟨P.hD.choose, P.hD.choose_spec⟩⟩,
    Fin m × Fin P.s, inferInstance, fun T aj => (T aj.fst, aj.snd), fun z hz => ?_⟩
  dsimp only
  have hdk : d ≤ P.k := hd_le_dmax.trans (Nat.min_le_right _ _)
  have hds : d ≤ P.s := hd_le_dmax.trans ((Nat.min_le_left _ _).trans (by omega))
  have hdmax_k : gwDMax P.k r ≤ P.k := Nat.min_le_right _ _
  have hdmax_s : gwDMax P.k r ≤ P.s := (Nat.min_le_left _ _).trans (by omega)
  let Sz := frsAgreeSet P (evalWordFamily P Φ u z) (f z)
  have hSz_t : t ≤ Sz.card := (hf z (hH1_sub hz)).right
  have hiks :=
    iterated_kernel_shrinkage P (gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood) inf_le_right
      (hdim1 z hz) hdk hds Sz m
  let emb : (Fin m → Sz) → (Fin m → P.D) := fun T a => (T a).val
  have hemb_inj : Function.Injective emb := fun T1 T2 h => by
    funext a
    exact Subtype.ext (congr_fun h a)
  have hsub : (Finset.univ.filter (fun T : Fin m → Sz =>
      ∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
        (∀ a, frsEval P.s P.γ ((T a).val : F) v = 0) → v = 0)).image emb ⊆
      Finset.univ.filter (fun T : Fin m → P.D =>
        (∀ aj : Fin m × Fin P.s, T aj.fst ∈ Sz) ∧
        (∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
          (∀ aj : Fin m × Fin P.s, v.eval (P.γ ^ (aj.snd : ℕ) * (T aj.fst : F)) = 0) → v = 0)) := by
    intro T hT
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun aj => (T' aj.fst).property, ?_⟩
    intro v hv hv_ev
    exact (Finset.mem_filter.mp hT').right v hv fun a => funext fun j => hv_ev (a, j)
  have hcard_ge := (Nat.cast_le (α := ℝ)).mpr <|
    (Finset.card_image_of_injective _ hemb_inj).symm.le.trans (Finset.card_le_card hsub)
  have hM_mono : MStar P.k P.s d ≤ MStar P.k P.s (gwDMax P.k r) :=
    MStar_mono P.hs hd_le_dmax hdmax_k hdmax_s
  have hM_nn : 0 ≤ MStar P.k P.s d := MStar_nonneg P.hs
  have hpow_le : (d : ℝ) * (MStar P.k P.s d) ^ m ≤
      (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m :=
    mul_le_mul (Nat.cast_le.mpr hd_le_dmax) (pow_le_pow_left₀ hM_nn hM_mono m)
      (pow_nonneg hM_nn m) (Nat.cast_nonneg _)
  have ht_le_S : (t : ℝ) ^ m ≤ (Sz.card : ℝ) ^ m :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hSz_t) m
  have hσ_mul : sigmaIKS P.D.card P.k P.s r t m * (Fintype.card (Fin m → P.D) : ℝ) =
      (t : ℝ) ^ m - (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m := by
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
    exact div_mul_cancel₀ _ (ne_of_gt (pow_pos hn_pos m))
  calc sigmaIKS P.D.card P.k P.s r t m * (Fintype.card (Fin m → P.D) : ℝ)
      = (t : ℝ) ^ m - (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m := hσ_mul
    _ ≤ (Sz.card : ℝ) ^ m - (d : ℝ) * (MStar P.k P.s d) ^ m := by linarith
    _ ≤ _ := hiks.trans (by convert hcard_ge)

/-- Theorem 17: Companion correlated agreement via sub-coordinate point sampling. -/
theorem frs_correlated_agreement_pts {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t qA : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (f : (Fin ℓ → F) → F[X]) (hf : ∀ z ∈ H, f z ∈ frsList P (evalWordFamily P Φ u z) t)
    (hsize : errPts P.D.card P.k P.s r t Δ * (Fintype.piFinset A).card < (qA * H.card : ℝ)) :
    ∃ g ∈ canonicalList P u t, ∃ z ∈ H, evalPolyTuple Φ g z = f z := by
  classical
  have _ := hq1
  obtain ⟨_, hD0_ge_k, _, _⟩ := gw_params_arith P.hk hr1 hrs hkn
  have hst_ge_k : P.k ≤ P.s * t := by
    have h1 : (P.s - r + 1) * t ≤ P.s * t := Nat.mul_le_mul_right t (by omega)
    omega
  have hnum_pos : (0 : ℝ) < (P.s * t : ℝ) - (P.k : ℝ) + 1 := by
    have : (P.k : ℝ) ≤ (P.s : ℝ) * (t : ℝ) := by exact_mod_cast hst_ge_k
    linarith
  have hden_pos : (0 : ℝ) < (P.s * P.D.card : ℝ) := by
    exact_mod_cast Nat.mul_pos P.hs P.hD.card_pos
  have hσ_pos : 0 < sigmaPts P.D.card P.k P.s r t := pow_pos (div_pos hnum_pos hden_pos) _
  refine frs_correlated_agreement_of_density P Φ hr1 hrs hkn htlo hthi A hq u H hH f hf hσ_pos
    hsize fun Igood d Lmat H1 hd_le_dmax hH1_sub hdim1 => ?_
  refine ⟨Fin d → P.D × Fin P.s, inferInstance,
    ⟨fun _ => (⟨P.hD.choose, P.hD.choose_spec⟩, ⟨0, P.hs⟩)⟩, Fin d, inferInstance, fun ω b => ω b,
    fun z hz => ?_⟩
  dsimp only
  have hdk : d ≤ P.k := hd_le_dmax.trans (Nat.min_le_right _ _)
  let Sz := frsAgreeSet P (evalWordFamily P Φ u z) (f z)
  have hSz_t : t ≤ Sz.card := (hf z (hH1_sub hz)).right
  have hS_cond : P.k - 1 ≤ P.s * Sz.card := by
    have : P.s * t ≤ P.s * Sz.card := Nat.mul_le_mul_left P.s hSz_t
    omega
  have hpts :=
    point_sampling_injection_count P (gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood) inf_le_right
      (hdim1 z hz) hdk Sz hS_cond
  let emb : (Fin d → Sz × Fin P.s) → (Fin d → P.D × Fin P.s) :=
    fun J b => ((J b).fst.val, (J b).snd)
  have hemb_inj : Function.Injective emb := fun J1 J2 h => by
    funext b
    have hb := congr_fun h b
    exact Prod.ext
      (Subtype.ext (congr_arg (fun x : P.D × Fin P.s => x.fst) hb))
      (congr_arg (fun x : P.D × Fin P.s => x.snd) hb)
  have hsub : (Finset.univ.filter (fun J : Fin d → Sz × Fin P.s =>
      ∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
        (∀ a, v.eval (P.γ ^ ((J a).snd : ℕ) * ((J a).fst : F)) = 0) → v = 0)).image emb ⊆
      Finset.univ.filter (fun ω : Fin d → P.D × Fin P.s =>
        (∀ b : Fin d, (ω b).fst ∈ Sz) ∧
        (∀ v ∈ gwRowKer (Lmat.map (MvPolynomial.eval z)) Igood,
          (∀ b : Fin d, v.eval (P.γ ^ ((ω b).snd : ℕ) * ((ω b).fst : F)) = 0) → v = 0)) := by
    intro ω hω
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hω
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun b => (J b).fst.property, (Finset.mem_filter.mp hJ).right⟩
  have hcard_ge := (Nat.cast_le (α := ℝ)).mpr <| hpts.trans
    ((Finset.card_image_of_injective _ hemb_inj).symm.le.trans (Finset.card_le_card hsub))
  rw [Nat.cast_pow] at hcard_ge
  have hratio_le1 : ((P.s * t : ℝ) - (P.k : ℝ) + 1) / (P.s * P.D.card : ℝ) ≤ 1 := by
    rw [div_le_one hden_pos]
    have h1 : (P.s : ℝ) * (t : ℝ) ≤ (P.s : ℝ) * (P.D.card : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left P.s hthi
    have h2 : (1 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
    linarith
  have hσ_le : sigmaPts P.D.card P.k P.s r t ≤
      (((P.s * t : ℝ) - (P.k : ℝ) + 1) / (P.s * P.D.card : ℝ)) ^ d :=
    pow_le_pow_of_le_one (le_of_lt (div_pos hnum_pos hden_pos)) hratio_le1 hd_le_dmax
  have hbase_le : (P.s * t : ℝ) - (P.k : ℝ) + 1 ≤ ((P.s * Sz.card - (P.k - 1) : ℕ) : ℝ) := by
    have h1 : (P.s * t - (P.k - 1) : ℕ) ≤ P.s * Sz.card - (P.k - 1) :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left P.s hSz_t) _
    have h1R : ((P.s * t - (P.k - 1) : ℕ) : ℝ) ≤ ((P.s * Sz.card - (P.k - 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_sub (by omega : P.k - 1 ≤ P.s * t), Nat.cast_sub P.hk] at h1R
    push_cast at h1R
    linarith
  have hcard_Ω : (Fintype.card (Fin d → P.D × Fin P.s) : ℝ) = (P.s * P.D.card : ℝ) ^ d := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_mul, mul_comm (P.D.card : ℝ)]
  rw [hcard_Ω]
  calc sigmaPts P.D.card P.k P.s r t * ((P.s * P.D.card : ℝ) ^ d)
      ≤ ((((P.s * t : ℝ) - (P.k : ℝ) + 1) / (P.s * P.D.card : ℝ)) ^ d) *
          ((P.s * P.D.card : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_right hσ_le (pow_nonneg (le_of_lt hden_pos) d)
    _ = ((P.s * t : ℝ) - (P.k : ℝ) + 1) ^ d := by
        rw [div_pow, div_mul_cancel₀ _ (ne_of_gt (pow_pos hden_pos d))]
    _ ≤ ((P.s * Sz.card - (P.k - 1) : ℕ) : ℝ) ^ d :=
        pow_le_pow_left₀ (le_of_lt hnum_pos) hbase_le d
    _ ≤ _ := by convert hcard_ge

/-- Corollary 18a: Affine subspaces achieve soundness error completely independent of dimension
`p`. -/
theorem frs_ca_affine_subspace {F : Type*} [Field F] [DecidableEq F]
    {p r t m qA : ℕ} (P : FRSParams F)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Fin p → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset (Fin p → F)) (hH : H ⊆ Fintype.piFinset A)
    (hf : ∀ z ∈ H,
      (frsList P (fun α j => u 0 α j + ∑ i : Fin p, z i * u i.succ α j) t).Nonempty)
    (hsize : errIKS P.D.card P.k P.s r t 1 m * (Fintype.piFinset A).card < (qA * H.card : ℝ)) :
    (canonicalList P u t).Nonempty := by
  let Φ : PolyFamily F p p 1 :=
    { φ := Fin.cases 1 (fun i : Fin p => MvPolynomial.X i)
      lindep := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc0 : c 0 = 0 := by
          have h := congr_arg (MvPolynomial.eval (0 : Fin p → F)) hc
          rw [map_zero, map_sum, Fin.sum_univ_succ] at h
          simpa only [Fin.cases_zero, Fin.cases_succ, MvPolynomial.smul_eq_C_mul, map_mul,
            MvPolynomial.eval_C, map_one, mul_one, MvPolynomial.eval_X, Pi.zero_apply, mul_zero,
            Finset.sum_const_zero, add_zero] using h
        intro b
        induction b using Fin.cases with
        | zero => exact hc0
        | succ i =>
          have h := congr_arg (MvPolynomial.eval (Pi.single i (1 : F))) hc
          rw [map_zero, map_sum, Fin.sum_univ_succ] at h
          simp only [Fin.cases_zero, Fin.cases_succ, MvPolynomial.smul_eq_C_mul, map_mul,
            MvPolynomial.eval_C, mul_one, MvPolynomial.eval_X, hc0, zero_add] at h
          rw [Finset.sum_eq_single i] at h
          · simpa [Pi.single_eq_same] using h
          · intro j _ hne; simp [Pi.single_eq_of_ne hne]
          · intro hm'; exact absurd (Finset.mem_univ i) hm'
      deg_le := fun b => by
        induction b using Fin.cases with
        | zero => simp
        | succ i => simp [MvPolynomial.totalDegree_X] }
  let f : (Fin p → F) → F[X] := fun z =>
    if h : z ∈ H then Classical.choose (hf z h) else 0
  have hf' : ∀ z ∈ H, f z ∈ frsList P (evalWordFamily P Φ u z) t := by
    intro z hz
    have hword : evalWordFamily P Φ u z =
        fun α j => u 0 α j + ∑ i : Fin p, z i * u i.succ α j := by
      funext α j
      simp [evalWordFamily, Φ, Fin.sum_univ_succ]
    rw [hword]
    simp only [f, hz, ↓reduceDIte]
    exact Classical.choose_spec (hf z hz)
  obtain ⟨g, hg, _⟩ :=
    frs_correlated_agreement_iks P Φ hr1 hrs hkn htlo hthi hm A hq1 hq u H hH f hf' hsize
  exact ⟨g, hg⟩

/-- Corollary 18b: Degree-`p` parameterized curves (`Δ = p`). -/
theorem frs_ca_low_degree_curve {F : Type*} [Field F] [DecidableEq F]
    {p r t m : ℕ} (P : FRSParams F)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Finset F) (hA : A.Nonempty) (u : Fin (p + 1) → P.D → Fin P.s → F)
    (H : Finset F) (hH : H ⊆ A)
    (hf : ∀ z ∈ H,
      (frsList P (fun α j => ∑ b : Fin (p + 1), z ^ (b : ℕ) * u b α j) t).Nonempty)
    (hsize : errIKS P.D.card P.k P.s r t p m < (H.card : ℝ)) :
    (canonicalList P u t).Nonempty := by
  let Φ : PolyFamily F 1 p p :=
    { φ := fun b => (MvPolynomial.X (0 : Fin 1)) ^ (b : ℕ)
      lindep := by
        rw [Fintype.linearIndependent_iff]
        intro c hc b
        have hcoeff := congr_arg (MvPolynomial.lcoeff F (Finsupp.single (0 : Fin 1) (b : ℕ))) hc
        rw [map_zero, map_sum] at hcoeff
        have hterm : ∀ b' : Fin (p + 1),
            MvPolynomial.lcoeff F (Finsupp.single (0 : Fin 1) (b : ℕ))
              (c b' • (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) F) ^ (b' : ℕ)) =
              if b' = b then c b' else 0 := by
          intro b'
          rw [map_smul, smul_eq_mul, MvPolynomial.lcoeff_apply, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial]
          by_cases h : b' = b
          · subst h; simp
          · have hne :
                Finsupp.single (0 : Fin 1) (b' : ℕ) ≠ Finsupp.single (0 : Fin 1) (b : ℕ) := by
              intro heq
              have := congr_arg (fun f : Fin 1 →₀ ℕ => f 0) heq
              simp only [Finsupp.single_eq_same] at this
              exact h (Fin.ext this)
            simp [h, hne.symm]
        simp_rw [hterm] at hcoeff
        simpa using hcoeff
      deg_le := fun b => by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
          Finsupp.sum_single_index rfl]
        omega }
  let Agrid : Fin 1 → Finset F := fun _ => A
  let emb : F → (Fin 1 → F) := fun z _ => z
  have hemb_inj : Function.Injective emb := fun _ _ h => congr_fun h 0
  let Hgrid : Finset (Fin 1 → F) := H.image emb
  have hHgrid_sub : Hgrid ⊆ Fintype.piFinset Agrid := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    exact Fintype.mem_piFinset.mpr fun _ => hH hz
  have hHgrid_card : Hgrid.card = H.card := Finset.card_image_of_injective _ hemb_inj
  have hAgrid_card : (Fintype.piFinset Agrid).card = A.card := by
    simp [Fintype.card_piFinset, Agrid]
  let f : (Fin 1 → F) → F[X] := fun v =>
    if h : v 0 ∈ H then Classical.choose (hf (v 0) h) else 0
  have hf' : ∀ v ∈ Hgrid, f v ∈ frsList P (evalWordFamily P Φ u v) t := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    have hword : evalWordFamily P Φ u (emb z) =
        fun α j => ∑ b : Fin (p + 1), z ^ (b : ℕ) * u b α j := by
      funext α j
      simp [evalWordFamily, Φ, emb]
    rw [hword]
    simp only [f, emb, hz, ↓reduceDIte]
    exact Classical.choose_spec (hf z hz)
  have hsize' : errIKS P.D.card P.k P.s r t p m * (Fintype.piFinset Agrid).card <
      (A.card * Hgrid.card : ℝ) := by
    rw [hAgrid_card, hHgrid_card]
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    nlinarith
  obtain ⟨g, hg, _⟩ := frs_correlated_agreement_iks P Φ hr1 hrs hkn htlo hthi hm Agrid
    hA.card_pos (fun _ => le_rfl) u Hgrid hHgrid_sub f hf' hsize'
  exact ⟨g, hg⟩

/-- Corollary 18c: Multilinear hypercube folding (`2^ℓ` words with `Δ = ℓ`). -/
theorem frs_ca_multilinear_folding {F : Type*} [Field F] [DecidableEq F]
    {ℓ r t m qA : ℕ} (P : FRSParams F)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (hm : (gwDMax P.k r : ℝ) * (MStar P.k P.s (gwDMax P.k r)) ^ m < (t : ℝ) ^ m)
    (A : Fin ℓ → Finset F) (hq1 : 1 ≤ qA) (hq : ∀ i, qA ≤ (A i).card)
    (u : (Fin ℓ → Bool) → P.D → Fin P.s → F)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A)
    (hf : ∀ z ∈ H, (frsList P (fun α j =>
      ∑ b : Fin ℓ → Bool, (∏ i, MvPolynomial.eval z (mlFactor i (b i))) * u b α j) t).Nonempty)
    (hsize : errIKS P.D.card P.k P.s r t ℓ m * (Fintype.piFinset A).card < (qA * H.card : ℝ)) :
    ∃ g : (Fin ℓ → Bool) → F[X], (∀ b, g b ∈ Polynomial.degreeLT F P.k) ∧
      t ≤ (Finset.univ.filter
        (fun α : P.D => ∀ b, frsEval P.s P.γ (α : F) (g b) = u b α)).card := by
  let p := 2 ^ ℓ - 1
  have hp1 : p + 1 = 2 ^ ℓ := Nat.sub_add_cancel Nat.one_le_two_pow
  have hcardB : Fintype.card (Fin ℓ → Bool) = p + 1 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hp1]
  obtain ⟨eB⟩ : Nonempty (Fin (p + 1) ≃ (Fin ℓ → Bool)) :=
    ⟨(Fintype.equivFinOfCardEq hcardB).symm⟩
  let Φ : PolyFamily F ℓ p ℓ :=
    { φ := fun idx => ∏ i : Fin ℓ, mlFactor i (eB idx i)
      lindep := by
        rw [Fintype.linearIndependent_iff]
        intro c hc idx0
        let z0 : Fin ℓ → F := fun i => if eB idx0 i then 1 else 0
        have heval_ind : ∀ idx : Fin (p + 1),
            MvPolynomial.eval z0 (∏ i : Fin ℓ, mlFactor i (eB idx i)) =
              if idx = idx0 then 1 else 0 := by
          intro idx
          rw [map_prod]
          by_cases h : idx = idx0
          · subst h
            simp only [↓reduceIte]
            apply Finset.prod_eq_one
            intro i _
            cases hb : eB idx i <;> simp [mlFactor, z0, hb]
          · simp only [h, ↓reduceIte]
            have hne_fn : eB idx ≠ eB idx0 := fun heq => h (eB.injective heq)
            have hex_i : ∃ i : Fin ℓ, eB idx i ≠ eB idx0 i := by
              by_contra hall
              push Not at hall
              exact hne_fn (funext hall)
            obtain ⟨i0, hi0⟩ := hex_i
            apply Finset.prod_eq_zero (Finset.mem_univ i0)
            cases h1 : eB idx i0 <;> cases h2 : eB idx0 i0 <;> simp_all [mlFactor, z0]
        have h := congr_arg (MvPolynomial.eval z0) hc
        rw [map_zero, map_sum] at h
        simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, heval_ind, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        exact h
      deg_le := fun idx => by
        have h1 : (∏ i : Fin ℓ, mlFactor (F := F) i (eB idx i)).totalDegree ≤ ∑ _i : Fin ℓ, 1 := by
          apply mvPoly_totalDegree_prod_le
          intro i _
          cases eB idx i
          · change ((1 : MvPolynomial (Fin ℓ) F) - MvPolynomial.X i).totalDegree ≤ 1
            exact (MvPolynomial.totalDegree_sub _ _).trans
              (max_le (by rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1)
                (by rw [MvPolynomial.totalDegree_X]))
          · change (MvPolynomial.X i : MvPolynomial (Fin ℓ) F).totalDegree ≤ 1
            rw [MvPolynomial.totalDegree_X]
        exact h1.trans (by simp) }
  let u' : Fin (p + 1) → P.D → Fin P.s → F := fun idx => u (eB idx)
  let f : (Fin ℓ → F) → F[X] := fun z =>
    if h : z ∈ H then Classical.choose (hf z h) else 0
  have hf' : ∀ z ∈ H, f z ∈ frsList P (evalWordFamily P Φ u' z) t := by
    intro z hz
    have hword : evalWordFamily P Φ u' z = fun α j =>
        ∑ b : Fin ℓ → Bool, (∏ i, MvPolynomial.eval z (mlFactor i (b i))) * u b α j := by
      funext α j
      simp only [evalWordFamily, Φ, u', map_prod]
      exact Equiv.sum_comp eB (fun b => (∏ i, MvPolynomial.eval z (mlFactor i (b i))) * u b α j)
    rw [hword]
    simp only [f, hz, ↓reduceDIte]
    exact Classical.choose_spec (hf z hz)
  obtain ⟨g', hg', _⟩ :=
    frs_correlated_agreement_iks P Φ hr1 hrs hkn htlo hthi hm A hq1 hq u' H hH f hf' hsize
  refine ⟨fun b => g' (eB.symm b), fun b => hg'.left (eB.symm b), ?_⟩
  have hfilt_eq : Finset.univ.filter
      (fun α : P.D => ∀ b : Fin ℓ → Bool, frsEval P.s P.γ (α : F) (g' (eB.symm b)) = u b α) =
      corrAgreeSet P u' g' := by
    ext α
    simp only [corrAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and, u']
    constructor
    · intro h idx; simpa using h (eB idx)
    · intro h b; simpa using h (eB.symm b)
  rw [hfilt_eq]
  exact hg'.right

end Cslib.Code.FoldedRSProximityGaps
