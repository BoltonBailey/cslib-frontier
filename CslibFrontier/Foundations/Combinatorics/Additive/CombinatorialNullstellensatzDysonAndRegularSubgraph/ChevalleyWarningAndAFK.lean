/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import CslibFrontier.Foundations.Data.Nat.Choose.PrimePowerDvd
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Norm.Defs

/-!
# Chevalley–Warning Sharpness and Alon–Friedland–Kalai Regular Subgraphs

Strictly zero-`Real` and zero-`Complex` formalization of Chevalley–Warning's second-zero and
norm-form sharpness theorems [Chevalley1935] [Warning1935] together with the Alon–Friedland–Kalai
prime-power divisible and regular subgraph theorems [AlonFriedlandKalai1984a]
[AlonFriedlandKalai1984b]:

* `chevalley_exists_ne_common_zero`: one common zero yields at least `ringChar F` common zeros.
* `chevalley_norm_form_sharp`: degree-`n` homogeneous field-norm polynomial whose unique zero over
  `F ^ n` is `0`, proved via `Algebra.norm_eq_matrix_det` and `Algebra.norm_eq_zero_iff`.
* `hasRegularSubgraph_iff_subgraph`: equivalence between `HasRegularSubgraph` and spanning
  subgraphs `H ≤ G`.
* `afk_divisible_subgraph_of_edges`, `afk_primePow_regular_subgraph`,
  `afk_odd_regular_and_plus_edge`: arbitrary-maximum-degree `(p ^ k)`-divisible subgraphs,
  all-prime-power regular subgraphs, and the classical `(2 q - 1)`-regular / `maxDeg ≤ 5` /
  `maxDeg ≤ 7` corollaries.

## Main definitions

* `Cslib.Combinatorics.CombinatorialNullstellensatz.IsRegularEdgeSubset`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.HasRegularSubgraph`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.HasDivisibleSubgraph`

## Main results

* `Cslib.Combinatorics.CombinatorialNullstellensatz.chevalley_exists_ne_common_zero`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.chevalley_norm_form_sharp`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.hasRegularSubgraph_iff_subgraph`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.afk_divisible_subgraph_of_edges`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.afk_primePow_regular_subgraph`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.afk_odd_regular_and_plus_edge`

## References

* [C. Chevalley, *Démonstration d'une hypothèse de M. Artin*][Chevalley1935]
* [E. Warning, *Bemerkung zur vorstehenden Arbeit von Herrn Chevalley*][Warning1935]
* [N. Alon, S. Friedland, G. Kalai, *Regular subgraphs of almost regular
  graphs*][AlonFriedlandKalai1984a]
* [N. Alon, S. Friedland, G. Kalai, *Every 4-regular graph plus an edge contains a 3-regular
  subgraph*][AlonFriedlandKalai1984b]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.CombinatorialNullstellensatz

open scoped BigOperators

universe u

/-- Chevalley's (1935) second-zero corollary [Chevalley1935] [Warning1935]: one common zero implies
at least `ringChar F` zeros, hence a second distinct common zero. -/
theorem chevalley_exists_ne_common_zero {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) F)
    (hdeg : ∑ j : Fin m, (f j).totalDegree < n)
    (x₀ : Fin n → F) (hx₀ : ∀ j : Fin m, MvPolynomial.eval x₀ (f j) = 0) :
    ringChar F ≤
      (Finset.univ.filter fun x : Fin n → F => ∀ j : Fin m, MvPolynomial.eval x (f j) = 0).card ∧
    ∃ x : Fin n → F, x ≠ x₀ ∧ ∀ j : Fin m, MvPolynomial.eval x (f j) = 0 := by
  have : CharP F (ringChar F) := ringChar.charP F
  let Z : Finset (Fin n → F) :=
    Finset.univ.filter fun x : Fin n → F => ∀ j : Fin m, MvPolynomial.eval x (f j) = 0
  have hpos : 0 < Z.card :=
    Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  have hdvd : ringChar F ∣ Z.card := by
    simpa only [Z, Fintype.card_subtype] using char_dvd_card_solutions_of_fintype_sum_lt
      (K := F) (σ := Fin n) (ι := Fin m) (f := f) (ringChar F)
      (by simpa only [Fintype.card_fin] using hdeg)
  have hle : ringChar F ≤ Z.card := Nat.le_of_dvd hpos hdvd
  obtain ⟨x, hxZ, hne⟩ :=
    Finset.exists_mem_ne (lt_of_lt_of_le (CharP.prime_ringChar F).one_lt hle) x₀
  exact ⟨hle, x, hne, (Finset.mem_filter.mp hxZ).right⟩

/-- Generic left-multiplication matrix of `∑ i, X_i • b_i` in a finite-dimensional field
extension `L / F` with basis `b : Module.Basis (Fin n) F L`. -/
private noncomputable def normFormMatrix {F : Type u} {L : Type*} [Field F] [Field L]
    [Algebra F L] {n : ℕ} (b : Module.Basis (Fin n) F L) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F) :=
  Matrix.of fun u v => ∑ i : Fin n, MvPolynomial.C (b.repr (b i * b v) u) * MvPolynomial.X i

private theorem normFormMatrix_det_eval_eq_zero_iff {F : Type u} {L : Type*} [Field F] [Field L]
    [Algebra F L] {n : ℕ} (b : Module.Basis (Fin n) F L) (x : Fin n → F) :
    MvPolynomial.eval x (normFormMatrix b).det = 0 ↔ x = 0 := by
  have : Module.Finite F L := Module.Finite.of_basis b
  have heval_mat : (normFormMatrix b).map (MvPolynomial.eval x) =
      Algebra.leftMulMatrix b (b.equivFun.symm x) := by
    ext u v
    simp only [normFormMatrix, Matrix.map_apply, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Module.Basis.equivFun_symm_apply, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Finset.sum_mul, smul_mul_assoc, map_smul, sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, heval_mat, ← Algebra.norm_eq_matrix_det,
    Algebra.norm_eq_zero_iff, b.equivFun.symm.map_eq_zero_iff]

private theorem normFormMatrix_det_isHomogeneous {F : Type u} {L : Type*} [Field F] [Field L]
    [Algebra F L] {n : ℕ} (b : Module.Basis (Fin n) F L) :
    (normFormMatrix b).det.IsHomogeneous n := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod_hom : (∏ u : Fin n, normFormMatrix b (σ u) u).IsHomogeneous n := by
    have h1 : ∀ u : Fin n, (normFormMatrix b (σ u) u).IsHomogeneous 1 := fun u => by
      dsimp only [normFormMatrix, Matrix.of_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin n) (b.repr (b i * b u) (σ u))).mul
          (MvPolynomial.isHomogeneous_X F i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
      MvPolynomial.IsHomogeneous.prod Finset.univ (fun u => normFormMatrix b (σ u) u)
        (fun _ => 1) (fun u _ => h1 u)
  rw [Units.smul_def, zsmul_eq_mul]
  simpa only [map_intCast, zero_add] using
    (MvPolynomial.isHomogeneous_C (Fin n) ((Equiv.Perm.sign σ : ℤ) : F)).mul hprod_hom

/-- Exact degree-sum sharpness of Chevalley–Warning over every finite field `F` and every `n ≥ 1`
[Chevalley1935] [Warning1935]: there exists a homogeneous polynomial `f` of degree `n` whose unique
zero on `F ^ n` is `0`. -/
theorem chevalley_norm_form_sharp (F : Type u) [Field F] [Finite F] {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : MvPolynomial (Fin n) F,
      f.IsHomogeneous n ∧ f.totalDegree = n ∧
      ∀ x : Fin n → F, MvPolynomial.eval x f = 0 ↔ x = 0 := by
  let p : ℕ := ringChar F
  have : CharP F p := ringChar.charP F
  have : Fact p.Prime := ⟨CharP.prime_ringChar F⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let r : ℕ := Module.finrank (ZMod p) F
  have hr_pos : 0 < r := Module.finrank_pos
  let L := GaloisField p (r * n)
  have hfinL : Module.finrank (ZMod p) L = r * n :=
    GaloisField.finrank p (Nat.mul_ne_zero hr_pos.ne' (by omega))
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) L := by
    rw [hfinL]
    exact dvd_mul_right r n
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  let _ : Algebra F L := φ.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) F L :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hfinFL : Module.finrank F L = n :=
    Nat.eq_of_mul_eq_mul_left hr_pos ((Module.finrank_mul_finrank (ZMod p) F L).trans hfinL)
  let b : Module.Basis (Fin n) F L := (Module.finBasis F L).reindex (finCongr hfinFL)
  have heval := normFormMatrix_det_eval_eq_zero_iff b
  have hhom := normFormMatrix_det_isHomogeneous b
  have hf_ne : (normFormMatrix b).det ≠ 0 := fun hf0 =>
    one_ne_zero (b.equivFun.injective (by
      rw [map_zero]
      exact (heval (b.equivFun 1)).mp (by rw [hf0, map_zero])))
  exact ⟨(normFormMatrix b).det, hhom, hhom.totalDegree hf_ne, heval⟩

/-- An edge-nonempty subset `E ⊆ G.edgeFinset` giving every vertex degree `0` or `q` (so `E`
induces an edge-nonempty `q`-regular simple subgraph of `G`). -/
@[expose] def IsRegularEdgeSubset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (E : Finset (Sym2 V)) : Prop :=
  E.Nonempty ∧ E ⊆ G.edgeFinset ∧
    ∀ v : V, (E.filter fun e => v ∈ e).card = 0 ∨ (E.filter fun e => v ∈ e).card = q

/-- `G` contains an edge-nonempty `q`-regular simple subgraph. -/
@[expose] def HasRegularSubgraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Prop :=
  ∃ E : Finset (Sym2 V), IsRegularEdgeSubset G q E

/-- `G` contains an edge-nonempty simple subgraph in which every vertex degree is divisible by
`q`. -/
@[expose] def HasDivisibleSubgraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Prop :=
  ∃ E : Finset (Sym2 V), E.Nonempty ∧ E ⊆ G.edgeFinset ∧
    ∀ v : V, q ∣ (E.filter fun e => v ∈ e).card

/-- Equivalence between `HasRegularSubgraph G q` and existence of a decidable spanning subgraph
`H ≤ G` with nonempty edge set and all vertex degrees in `{0, q}`. -/
theorem hasRegularSubgraph_iff_subgraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    HasRegularSubgraph G q ↔
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        H ≤ G ∧ H.edgeFinset.Nonempty ∧ ∀ v : V, H.degree v = 0 ∨ H.degree v = q := by
  constructor
  · rintro ⟨E, hne, hsub, hdeg⟩
    let H : SimpleGraph V :=
      { Adj := fun u v => u ≠ v ∧ s(u, v) ∈ E
        symm := ⟨fun _ _ ⟨hne', hmem⟩ => ⟨hne'.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
    let _ : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ E))
    have hHedge : H.edgeFinset = E := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset]
        exact ⟨And.right, fun hmem => ⟨(G.mem_edgeFinset.mp (hsub hmem)).ne, hmem⟩⟩
    refine ⟨H, inferInstance, fun _ _ ⟨_, hmem⟩ => G.mem_edgeFinset.mp (hsub hmem),
      hHedge.symm ▸ hne, fun v => ?_⟩
    rw [← H.card_incidenceFinset_eq_degree v, H.incidenceFinset_eq_filter, hHedge]
    exact hdeg v
  · rintro ⟨H, hdec, hle, hne, hdeg⟩
    let _ : DecidableRel H.Adj := hdec
    refine ⟨H.edgeFinset, hne,
      fun e he => G.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (H.mem_edgeFinset.mp he)),
      fun v => by
        rw [← H.incidenceFinset_eq_filter, H.card_incidenceFinset_eq_degree v]
        exact hdeg v⟩

/-- Elementary symmetric degree-`(p - 1) p ^ r` polynomial over `ZMod p` on a set `I` of edges. -/
private noncomputable def afkElemSymPoly {m p : ℕ} (I : Finset (Fin m)) (r : ℕ) :
    MvPolynomial (Fin m) (ZMod p) :=
  ∑ T ∈ I.powersetCard (p ^ r), ∏ i ∈ T, (MvPolynomial.X i) ^ (p - 1)

private theorem afkElemSymPoly_totalDegree_le {m p : ℕ}
    (I : Finset (Fin m)) (r : ℕ) :
    (afkElemSymPoly (p := p) I r).totalDegree ≤ (p - 1) * p ^ r := by
  total_degree [afkElemSymPoly]
  rw [(Finset.mem_powersetCard.mp ‹_›).right, mul_comm]

private theorem afkElemSymPoly_eval_eq_choose {m p : ℕ} (hp : p.Prime)
    (I : Finset (Fin m)) (r : ℕ) (x : Fin m → ZMod p) :
    MvPolynomial.eval x (afkElemSymPoly (p := p) I r) =
      (((I.filter fun i => x i ≠ 0).card.choose (p ^ r) : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let A : Finset (Fin m) := I.filter fun i => x i ≠ 0
  simp only [afkElemSymPoly, map_sum, map_prod, map_pow, MvPolynomial.eval_X]
  have hterm : ∀ T ∈ I.powersetCard (p ^ r),
      (∏ i ∈ T, x i ^ (p - 1)) = if T ⊆ A then (1 : ZMod p) else 0 := fun T hT => by
    split_ifs with hTA
    · exact Finset.prod_eq_one fun i hi =>
        ZMod.pow_card_sub_one_eq_one (Finset.mem_filter.mp (hTA hi)).right
    · obtain ⟨i, hiT, hiA⟩ := Finset.not_subset.mp hTA
      have hxi0 : x i = 0 := by
        have hI := (Finset.mem_powersetCard.mp hT).left hiT
        simpa [A, hI] using hiA
      exact Finset.prod_eq_zero hiT (by rw [hxi0, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)])
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  have hfilt : (I.powersetCard (p ^ r)).filter (fun T => T ⊆ A) = A.powersetCard (p ^ r) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩,
      fun ⟨hs, hc⟩ => ⟨⟨hs.trans (Finset.filter_subset _ _), hc⟩, hs⟩⟩
  rw [hfilt, Finset.card_powersetCard]

private theorem afkPoly_sum_totalDegree_le {m N p k : ℕ} (hp : p.Prime)
    (I : Fin N → Finset (Fin m)) :
    ∑ u : Fin (N * k),
      (afkElemSymPoly (p := p) (I (finProdFinEquiv.symm u).fst)
        (finProdFinEquiv.symm u).snd.val).totalDegree ≤
      (p ^ k - 1) * N := by
  calc
    ∑ u : Fin (N * k),
        (afkElemSymPoly (p := p) (I (finProdFinEquiv.symm u).fst)
          (finProdFinEquiv.symm u).snd.val).totalDegree
        ≤ ∑ u : Fin (N * k), (p - 1) * p ^ (finProdFinEquiv.symm u).snd.val :=
          Finset.sum_le_sum fun u _ => afkElemSymPoly_totalDegree_le _ _
    _ = ∑ _iv : Fin N, ∑ r : Fin k, (p - 1) * p ^ r.val := by
          rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun pair => (p - 1) * p ^ pair.snd.val)
            (fun _ => rfl), Fintype.sum_prod_type]
    _ = N * ((∑ r ∈ Finset.range k, p ^ r) * (p - 1)) := by
          rw [Fin.sum_univ_eq_sum_range (fun r => (p - 1) * p ^ r) k]
          sum_ring [Fintype.card_fin]
    _ = (p ^ k - 1) * N := by
          rw [geom_sum_mul_of_one_le hp.one_lt.le k, mul_comm]

/-- Arbitrary-maximum-degree Alon–Friedland–Kalai (1984) `q`-divisible subgraph theorem
[AlonFriedlandKalai1984a]: for every prime `p` and exponent `k`, every finite simple graph `G` with
`(p ^ k - 1) |V| < |E|` (with no maximum-degree hypothesis) contains an edge-nonempty
`(p ^ k)`-divisible subgraph. -/
theorem afk_divisible_subgraph_of_edges {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p k : ℕ} (hp : p.Prime)
    (hedge : (p ^ k - 1) * Fintype.card V < G.edgeFinset.card) :
    HasDivisibleSubgraph G (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  let m : ℕ := G.edgeFinset.card
  let N : ℕ := Fintype.card V
  let eEdge : Fin m ≃ {e // e ∈ G.edgeFinset} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
  let eVert : Fin N ≃ V := (Fintype.equivFin V).symm
  let inc : V → Finset (Fin m) := fun v => Finset.univ.filter fun i : Fin m => v ∈ (eEdge i).val
  let f : Fin (N * k) → MvPolynomial (Fin m) (ZMod p) := fun u =>
    afkElemSymPoly (inc (eVert (finProdFinEquiv.symm u).fst)) (finProdFinEquiv.symm u).snd.val
  have hsum_deg : ∑ u : Fin (N * k), (f u).totalDegree < m :=
    (afkPoly_sum_totalDegree_le hp fun iv => inc (eVert iv)).trans_lt hedge
  have h0 : ∀ u : Fin (N * k), MvPolynomial.eval 0 (f u) = 0 := fun u => by
    rw [afkElemSymPoly_eval_eq_choose hp]
    simp [Nat.choose_eq_zero_of_lt (pow_pos hp.pos _)]
  obtain ⟨_, x, hxne, hxeval⟩ := chevalley_exists_ne_common_zero f hsum_deg 0 h0
  let E : Finset (Sym2 V) := (Finset.univ.filter fun i : Fin m => x i ≠ 0).image (eEdge · |>.val)
  have hinj : Function.Injective (fun i : Fin m => (eEdge i).val) :=
    Subtype.val_injective.comp eEdge.injective
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxne
  refine ⟨E, ⟨(eEdge i₀).val, Finset.mem_image.mpr
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩, rfl⟩⟩,
    fun e he => by
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact (eEdge i).property,
    fun v => ?_⟩
  let A : Finset (Fin m) := (inc v).filter fun i => x i ≠ 0
  have himg : E.filter (fun e => v ∈ e) = A.image (fun i => (eEdge i).val) := by
    ext e
    simp only [E, A, inc, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨i, hxi, h⟩, hve⟩ => ⟨i, ⟨h ▸ hve, hxi⟩, h⟩,
      fun ⟨i, ⟨hve, hxi⟩, h⟩ => ⟨⟨i, hxi, h⟩, h ▸ hve⟩⟩
  rw [himg, Finset.card_image_of_injective A hinj]
  refine (Cslib.ForMathlib.Nat.pow_dvd_iff_forall_dvd_choose hp k A.card).mpr fun r hr => ?_
  have hev := hxeval (finProdFinEquiv (eVert.symm v, ⟨r, hr⟩))
  simp only [f, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at hev
  rw [afkElemSymPoly_eval_eq_choose hp] at hev
  exact (ZMod.natCast_eq_zero_iff _ _).mp hev

/-- N. Alon, S. Friedland, and G. Kalai's (1984) all-prime-power regular subgraph theorem
[AlonFriedlandKalai1984a]: for every prime `p` and exponent `k` (`q = p ^ k`), every finite simple
graph `G` with `maxDeg ≤ 2 q - 1` and `(q - 1) |V| < |E|` contains an edge-nonempty `q`-regular
subgraph. -/
theorem afk_primePow_regular_subgraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p k : ℕ} (hp : p.Prime)
    (hdeg : ∀ v : V, G.degree v ≤ 2 * p ^ k - 1)
    (hedge : (p ^ k - 1) * Fintype.card V < G.edgeFinset.card) :
    HasRegularSubgraph G (p ^ k) := by
  obtain ⟨E, hne, hsub, hdvd⟩ := afk_divisible_subgraph_of_edges G hp hedge
  refine ⟨E, hne, hsub, fun v => ?_⟩
  obtain ⟨t, ht⟩ := hdvd v
  have hle : (E.filter fun e => v ∈ e).card ≤ 2 * p ^ k - 1 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans
      (by simpa [← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree] using hdeg v)
  have hqpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  rcases t with _ | _ | t
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · have hmul : 2 * p ^ k ≤ p ^ k * (t + 1 + 1) := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left (p ^ k) (by omega)
    omega

/-- Classic Alon–Friedland–Kalai (1984) corollaries [AlonFriedlandKalai1984a]
[AlonFriedlandKalai1984b]: every nonempty `(2 q - 1)`-regular graph has an edge-nonempty
`q`-regular subgraph (e.g. `5`-reg `→ 3`-reg, `7`-reg `→ 4`-reg), every graph with `maxDeg ≤ 5`
and `2 |V| < |E|` (in particular every `4`-regular graph plus an edge, motivated by the
Berge–Sauer conjecture proved by Tashkinov 1982; [AlonFriedlandKalai1984b]) has a `3`-regular
subgraph, and every graph with `maxDeg ≤ 7` and `3 |V| < |E|` [AlonFriedlandKalai1984a] has a
`4`-regular subgraph. -/
theorem afk_odd_regular_and_plus_edge {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ {p k : ℕ}, p.Prime → 1 ≤ Fintype.card V →
      (∀ v : V, G.degree v = 2 * p ^ k - 1) → HasRegularSubgraph G (p ^ k)) ∧
    ((∀ v : V, G.degree v ≤ 5) → 2 * Fintype.card V < G.edgeFinset.card →
      HasRegularSubgraph G 3) ∧
    ((∀ v : V, G.degree v ≤ 7) → 3 * Fintype.card V < G.edgeFinset.card →
      HasRegularSubgraph G 4) := by
  refine ⟨fun {p k} hp hV hreg => ?_,
    fun hdeg hedge => afk_primePow_regular_subgraph G (p := 3) (k := 1) (by decide) hdeg hedge,
    fun hdeg hedge => afk_primePow_regular_subgraph G (p := 2) (k := 2) (by decide) hdeg hedge⟩
  refine afk_primePow_regular_subgraph G hp (fun v => (hreg v).le) ?_
  have hhand : Fintype.card V * (2 * p ^ k - 1) = 2 * G.edgeFinset.card := by
    simpa [hreg] using G.sum_degrees_eq_twice_card_edges
  have hqpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hsub : 2 * (p ^ k - 1) + 1 = 2 * p ^ k - 1 := by omega
  have hlt : 2 * ((p ^ k - 1) * Fintype.card V) < Fintype.card V * (2 * p ^ k - 1) := by
    rw [← hsub, Nat.mul_add_one]
    have : 2 * ((p ^ k - 1) * Fintype.card V) = Fintype.card V * (2 * (p ^ k - 1)) := by ring
    omega
  omega

end Cslib.Combinatorics.CombinatorialNullstellensatz
