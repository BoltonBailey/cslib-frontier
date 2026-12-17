/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.LinearMap
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Shearer
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Ramp Secret-Sharing Schemes, Share-Size Lower Bounds, and Packed Shamir Sharpness

This module develops an unregistered formalization of information-theoretic ramp secret-sharing
definitions, share-entropy / share-cardinality lower bounds, and exact equivocation analysis for
non-interactive packed Shamir schemes after [BlakleyMeadows1985], [Yamamoto1986], and
[FranklinYung1992], pending primary-source verification and `CslibFrontierResults/` registration
rather than claiming finished cited endpoints.

A `(t, r)`-**ramp secret-sharing scheme** relaxes threshold secret sharing by introducing a gap
between the privacy threshold `t` and the reconstruction threshold `r` (`t < r`; in particular,
`r = t + 1` recovers threshold secret sharing):
* Every coalition `A` of size `r ≤ |A|` determines the secret (`H(S | V_A) = 0`).
* Every coalition `A` of size `|A| ≤ t` learns nothing about the secret (`H(S | V_A) = H(S)`,
  which implies `I(V_A; S) = 0`).

A `(t, r)`-**linear ramp scheme** (`IsLinearRampScheme`) additionally requires that secret
equivocation drop linearly across coalition sizes `t ≤ |A| ≤ r`:
`H(S | V_A) = ((r - |A|) / (r - t)) * H(S)`, with strictly positive denominator `r - t > 0`
guaranteed by `t < r`. This total-equivocation linearity is distinct from
Yamamoto's coordinate-wise strong ramp security (`H(S_J | V_A) = H(S_J)` for sub-secret subsets).

This module establishes:
1. **Share-Size Lower Bounds** (`yamamoto_shareEntropy_lower_bound`,
   `yamamoto_max_shareEntropy_ge`, `yamamoto_card_secret_le_pow`): in any `(t, r)`-ramp scheme,
   any `r - t` parties disjoint from a `t`-coalition carry combined share entropy at least `H(S)`,
   so some party has share entropy at least `H(S) / (r - t)`, forcing `|Secret| ≤ |Share i| ^ (r -
   t)` when the secret achieves maximal entropy `H(S) = log₂ |Secret|`.
2. **Packed Shamir / Polynomial Ramp Instantiation** reusing
   `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed`,
   `CslibFrontier.Probability.Entropy.LinearMap`, and `Cslib.Code.finrank_reedSolomon`:
   * `packedShamir_isRampScheme_of_prior`: for **any** secret prior `pS`, `Shamir.packShare` is a
     `(t, d + 1)`-ramp scheme (`H(S | V_A) = 0` for `d + 1 ≤ |A|`, `H(S | V_A) = H(S)` and
     `I(V_A; S) = 0` for `|A| ≤ t`).
   * `packedShamir_entropy_shares`, `packedShamir_conditionalEntropy_secret`,
     `packedShamir_isLinearRampScheme`: under jointly uniform randomness and secrets in the tight
     regime `t + |SecretIdx| = d + 1`, `Shamir.packShare` is a `(t, d + 1)`-linear ramp scheme.
   * `packedShamir_yamamoto_sharp`: every party's share achieves `H(V_i) = log₂ |F| = H(S) /
     (d + 1 - t)`, matching the share-entropy lower bound with equality.
   * `exists_tight_packedParams`: explicit tight parameters exist over any finite field with
     `n + (r - t) ≤ |F|`.

## Scope

This module formalizes information-theoretic ramp secret-sharing definitions, share-size lower
bounds, and the exact entropy/equivocation analysis of non-interactive packed Shamir ramp schemes,
pending primary-source verification and `CslibFrontierResults/` registration. Coordinate-wise
strong ramp security and interactive MPC protocols from [FranklinYung1992] are out of scope. No
primary-source section/theorem/page locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.IsRampScheme`: `(t, r)`-ramp secret-sharing scheme over a
  finite probability space.
* `Cslib.Crypto.Protocols.SecretSharing.IsLinearRampScheme`: `(t, r)`-linear ramp scheme (linear
  total equivocation across `t ≤ |A| ≤ r`).

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.yamamoto_shareEntropy_lower_bound`,
  `Cslib.Crypto.Protocols.SecretSharing.yamamoto_max_shareEntropy_ge`,
  `Cslib.Crypto.Protocols.SecretSharing.yamamoto_card_secret_le_pow`: share-entropy and
  share-cardinality lower bounds for `(t, r)`-ramp schemes.
* `Cslib.Crypto.Protocols.SecretSharing.packedShamir_isRampScheme_of_prior`,
  `Cslib.Crypto.Protocols.SecretSharing.packedShamir_conditionalEntropy_secret`,
  `Cslib.Crypto.Protocols.SecretSharing.packedShamir_isLinearRampScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.packedShamir_yamamoto_sharp`,
  `Cslib.Crypto.Protocols.SecretSharing.exists_tight_packedParams`: polynomial ramp schemes via
  `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed`.

## References

* [G. R. Blakley, C. Meadows, *Security of Ramp Schemes*][BlakleyMeadows1985]
* [H. Yamamoto, *Secret Sharing System Using (k, L, n) Threshold Scheme*][Yamamoto1986]
* [M. Franklin, M. Yung, *Communication Complexity of Secure Computation*][FranklinYung1992]
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability

/-! ## Section 1: Ramp Secret-Sharing Schemes and Yamamoto Share-Size Bounds -/

section RampDefinitions

variable {Ω Secret Party : Type*} {Share : Party → Type*}
variable [Finite Secret] [∀ i, Finite (Share i)]

/-- A `(t, r)`-**ramp secret-sharing scheme** on a finite probability space `(Ω, P)` with secret
`S : Ω → Secret` and party shares `V i : Ω → Share i`:
* **Strict threshold gap**: `t < r` (in particular, `r = t + 1` recovers threshold secret sharing,
  and degenerate zero- or negative-gap parameters `r ≤ t` are excluded).
* **Perfect `r`-reconstruction**: every coalition `A` of size at least `r` determines the secret,
  `H(S | V_A) = 0`.
* **Perfect `t`-privacy**: every coalition `A` of size at most `t` learns nothing about the secret,
  `H(S | V_A) = H(S)`. -/
structure IsRampScheme (t r : ℕ) (S : Ω → Secret)
    (V : ∀ i : Party, Ω → Share i) (P : PMF Ω) : Prop where
  /-- Strict ramp gap `t < r`: the privacy threshold is strictly below the reconstruction
  threshold. -/
  threshold_lt : t < r
  /-- Perfect `r`-reconstruction: every coalition of size at least `r` determines the secret,
  `H(S | V_A) = 0`. -/
  reconstruct : ∀ A : Finset Party, r ≤ A.card →
    PMF.conditionalEntropy (P.map fun ω => (fun i : A => V i ω, S ω)) = 0
  /-- Perfect `t`-privacy: every coalition of size at most `t` learns nothing about the secret,
  `H(S | V_A) = H(S)`. -/
  privacy : ∀ A : Finset Party, A.card ≤ t →
    PMF.conditionalEntropy (P.map fun ω => (fun i : A => V i ω, S ω)) =
      PMF.entropy (P.map S)

/-- A `(t, r)`-**linear ramp secret-sharing scheme**: a `(t, r)`-ramp scheme (`t < r`) whose total
secret equivocation drops linearly across the ramp gap `t ≤ |A| ≤ r`,
`H(S | V_A) = ((r - |A|) / (r - t)) * H(S)`. Because `IsRampScheme` enforces `t < r`, the
denominator `r - t` is strictly positive and never collapses via division by zero. Note that linear
total equivocation is distinct from Yamamoto's coordinate-wise strong ramp security
(`H(S_J | V_A) = H(S_J)` for sub-secret subsets). -/
structure IsLinearRampScheme (t r : ℕ) (S : Ω → Secret)
    (V : ∀ i : Party, Ω → Share i) (P : PMF Ω) : Prop extends IsRampScheme t r S V P where
  /-- Linear total equivocation across the ramp gap `t ≤ |A| ≤ r`. -/
  linear : ∀ A : Finset Party, t ≤ A.card → A.card ≤ r →
    PMF.conditionalEntropy (P.map fun ω => (fun i : A => V i ω, S ω)) =
      ((r - A.card : ℕ) : ℝ) / ((r - t : ℕ) : ℝ) * PMF.entropy (P.map S)

/-- Perfect `t`-privacy in a ramp scheme implies zero mutual information `I(V_A; S) = 0`
for every coalition `A` of size at most `t`. -/
theorem IsRampScheme.mutualInfo_eq_zero {t r : ℕ} {S : Ω → Secret}
    {V : ∀ i : Party, Ω → Share i} {P : PMF Ω}
    (h : IsRampScheme t r S V P) {A : Finset Party} (hA : A.card ≤ t) :
    PMF.mutualInfo (P.map fun ω => (fun i : A => V i ω, S ω)) = 0 := by
  rw [PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, h.privacy A hA, PMF.map_comp]
  change PMF.entropy (P.map S) - PMF.entropy (P.map S) = 0
  ring

/-- Share-entropy lower bound (after [Yamamoto1986]): in any `(t, r)`-ramp scheme, for disjoint
coalitions `A` (`|A| = t`) and `B` (`|B| = r - t`), the combined entropy of `B`'s shares is at
least the entropy of the secret `H(S)`. -/
theorem yamamoto_shareEntropy_lower_bound {t r : ℕ} {S : Ω → Secret}
    {V : ∀ i : Party, Ω → Share i} {P : PMF Ω}
    (h : IsRampScheme t r S V P)
    {A B : Finset Party} (hdisj : Disjoint A B) (hA : A.card = t) (hB : B.card = r - t) :
    PMF.entropy (P.map S) ≤ ∑ i ∈ B, PMF.entropy (P.map (V i)) := by
  classical
  have htr : t < r := h.threshold_lt
  have hAB : (A ∪ B).card = r := by
    rw [Finset.card_union_of_disjoint hdisj, hA, hB]
    omega
  have hrec := h.reconstruct (A ∪ B) hAB.ge
  have hpriv := h.privacy A hA.le
  simp only [PMF.conditionalEntropy, PMF.map_comp, Function.comp_def] at hrec hpriv
  let proj : ((∀ i : ↥(A ∪ B), Share i) × Secret) → ((∀ i : A, Share i) × Secret) :=
    fun p => (fun i => p.1 ⟨i.val, Finset.mem_union_left B i.property⟩, p.2)
  have hmono := PMF.entropy_map_le (P.map fun ω => (fun i : ↥(A ∪ B) => V i ω, S ω)) proj
  rw [PMF.map_comp] at hmono
  let split : (∀ i : ↥(A ∪ B), Share i) → (∀ i : A, Share i) × (∀ i : B, Share i) :=
    fun v => (fun i => v ⟨i.val, Finset.mem_union_left B i.property⟩,
      fun i => v ⟨i.val, Finset.mem_union_right A i.property⟩)
  have hsplit_inj : Function.Injective split := by
    intro u v huv
    ext ⟨i, hi⟩
    rcases Finset.mem_union.mp hi with hiA | hiB
    · exact congrFun (congrArg Prod.fst huv) ⟨i, hiA⟩
    · exact congrFun (congrArg Prod.snd huv) ⟨i, hiB⟩
  have hsub := PMF.entropy_le_entropy_map_fst_add_entropy_map_snd
    ((P.map fun ω => fun i : ↥(A ∪ B) => V i ω).map split)
  rw [PMF.entropy_map_of_injective _ hsplit_inj] at hsub
  simp only [PMF.map_comp] at hsub
  have hBsum : PMF.entropy (P.map fun ω (i : B) => V i ω) ≤
      ∑ i ∈ B, PMF.entropy (P.map (V i)) := by
    have hle := PMF.entropy_le_sum_entropy_map_eval (P.map fun ω (i : B) => V i ω)
    simp only [PMF.map_comp, Function.comp_def] at hle
    rwa [Finset.sum_coe_sort B (fun i => PMF.entropy (P.map (V i)))] at hle
  change PMF.entropy (P.map fun ω => (fun i : A => V i ω, S ω)) ≤
    PMF.entropy (P.map fun ω => (fun i : ↥(A ∪ B) => V i ω, S ω)) at hmono
  change PMF.entropy (P.map fun ω => fun i : ↥(A ∪ B) => V i ω) ≤
    PMF.entropy (P.map fun ω => fun i : A => V i ω) +
      PMF.entropy (P.map fun ω => fun i : B => V i ω) at hsub
  linarith

/-- Average / maximum share-entropy lower bound (after [Yamamoto1986]): in any `(t, r)`-ramp
scheme with `r ≤ |Party|`, at least one party holds a share with entropy at least
`H(S) / (r - t)`. -/
theorem yamamoto_max_shareEntropy_ge [Fintype Party] {t r : ℕ} {S : Ω → Secret}
    {V : ∀ i : Party, Ω → Share i} {P : PMF Ω}
    (hrn : r ≤ Fintype.card Party) (h : IsRampScheme t r S V P) :
    ∃ i : Party, PMF.entropy (P.map S) / ((r - t : ℕ) : ℝ) ≤ PMF.entropy (P.map (V i)) := by
  classical
  have htr : t < r := h.threshold_lt
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Party))
    (by rw [Finset.card_univ]; omega : t ≤ (Finset.univ : Finset Party).card)
  have hcompl : r - t ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hA]
    omega
  obtain ⟨B, hBsub, hB⟩ := Finset.exists_subset_card_eq hcompl
  have hdisj : Disjoint A B :=
    (Finset.disjoint_sdiff (s := A) (t := Finset.univ)).mono_right hBsub
  have hsum := yamamoto_shareEntropy_lower_bound h hdisj hA hB
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image B (fun i => PMF.entropy (P.map (V i))) hBne
  have hle : ∑ i ∈ B, PMF.entropy (P.map (V i)) ≤
      ((r - t : ℕ) : ℝ) * PMF.entropy (P.map (V i₀)) := by
    calc ∑ i ∈ B, PMF.entropy (P.map (V i))
        ≤ ∑ _i ∈ B, PMF.entropy (P.map (V i₀)) := Finset.sum_le_sum fun i hi => hi₀ i hi
      _ = ((r - t : ℕ) : ℝ) * PMF.entropy (P.map (V i₀)) := by
          rw [Finset.sum_const, hB, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((r - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt htr
  exact ⟨i₀, (div_le_iff₀ hpos).mpr (by linarith)⟩

end RampDefinitions

/-- Share-cardinality lower bound (after [Yamamoto1986]): if the secret achieves maximal entropy
`H(S) = log₂ |Secret|` in a `(t, r)`-ramp scheme with `r ≤ |Party|`, then some party
satisfies `|Secret| ≤ |Share i| ^ (r - t)`. -/
theorem yamamoto_card_secret_le_pow {Ω Secret Party : Type*} {Share : Party → Type*}
    [Fintype Party] [Fintype Secret] [∀ i, Fintype (Share i)]
    {t r : ℕ} {S : Ω → Secret} {V : ∀ i : Party, Ω → Share i} {P : PMF Ω}
    (hrn : r ≤ Fintype.card Party) (h : IsRampScheme t r S V P)
    (hS : PMF.entropy (P.map S) = Real.logb 2 (Fintype.card Secret)) :
    ∃ i : Party, Fintype.card Secret ≤ Fintype.card (Share i) ^ (r - t) := by
  obtain ⟨i, hi⟩ := yamamoto_max_shareEntropy_ge hrn h
  have hi_card := hi.trans (PMF.entropy_le_log_card _)
  rw [hS] at hi_card
  have hpos_rt : (0 : ℝ) < ((r - t : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt h.threshold_lt
  have hlog : Real.logb 2 (Fintype.card Secret) ≤
      Real.logb 2 ((Fintype.card (Share i) : ℝ) ^ (r - t)) := by
    rw [Real.logb_pow, mul_comm]
    exact (div_le_iff₀ hpos_rt).mp hi_card
  have hSpos : (0 : ℝ) < Fintype.card Secret := by
    have : Nonempty Secret := ⟨(P.map S).support_nonempty.choose⟩
    exact_mod_cast Fintype.card_pos (α := Secret)
  have hVpos : (0 : ℝ) < Fintype.card (Share i) := by
    have : Nonempty (Share i) := ⟨(P.map (V i)).support_nonempty.choose⟩
    exact_mod_cast Fintype.card_pos (α := Share i)
  have hreal : (Fintype.card Secret : ℝ) ≤ (Fintype.card (Share i) : ℝ) ^ (r - t) := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hSpos,
      ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (pow_pos hVpos _)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  exact ⟨i, by exact_mod_cast hreal⟩

/-! ## Section 2: Packed Shamir Polynomial Ramp Schemes and Share-Size Sharpness -/

section PackedShamirRamp

variable {F SecretIdx Party : Type*} [Field F] [Fintype SecretIdx] [Fintype Party]

/-- Evaluation of degree-bounded polynomials `Polynomial.degreeLT F d` at an indexed point
family. -/
private noncomputable def evalDegreeLT (d : ℕ) {ι : Type*} (pt : ι → F) :
    _root_.Polynomial.degreeLT F d →ₗ[F] (ι → F) where
  toFun p i := p.val.eval (pt i)
  map_add' p q := funext fun i => _root_.Polynomial.eval_add
  map_smul' c p := funext fun i => by simp [_root_.Polynomial.eval_smul]

private theorem finrank_range_evalDegreeLT {ι : Type*} [Fintype ι] (d : ℕ) {pt : ι → F}
    (hpt : Function.Injective pt) :
    Module.finrank F (LinearMap.range (evalDegreeLT d pt)) = min (Fintype.card ι) d := by
  have hrange : LinearMap.range (evalDegreeLT d pt) = Cslib.Code.reedSolomon pt d := by
    ext w
    simp only [LinearMap.mem_range, Cslib.Code.mem_reedSolomon, Subtype.exists,
      _root_.Polynomial.mem_degreeLT, evalDegreeLT, LinearMap.coe_mk, AddHom.coe_mk, exists_prop]
  rw [hrange]
  rcases le_total (Fintype.card ι) d with hle | hle
  · have hsub : Cslib.Code.reedSolomon pt (Fintype.card ι) ≤ Cslib.Code.reedSolomon pt d := by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := Cslib.Code.mem_reedSolomon.mp hw
      exact Cslib.Code.eval_mem_reedSolomon pt (hp.trans_le (by exact_mod_cast hle))
    have hlo : Fintype.card ι ≤ Module.finrank F (Cslib.Code.reedSolomon pt d) := by
      simpa only [Cslib.Code.finrank_reedSolomon hpt le_rfl] using Submodule.finrank_mono hsub
    have hhi : Module.finrank F (Cslib.Code.reedSolomon pt d) ≤ Fintype.card ι := by
      simpa only [Module.finrank_fintype_fun_eq_card] using
        Submodule.finrank_le (Cslib.Code.reedSolomon pt d)
    rw [le_antisymm hhi hlo, Nat.min_eq_left hle]
  · rw [Cslib.Code.finrank_reedSolomon hpt hle, Nat.min_eq_right hle]

/-- `Shamir.packPoly` as an `F`-linear map into `Polynomial.degreeLT F (params.degree + 1)`. -/
private noncomputable def packPolyLinearMap (params : Shamir.PackedParams F SecretIdx Party) :
    (Shamir.PackedRandomness params × (SecretIdx → F)) →ₗ[F]
      _root_.Polynomial.degreeLT F (params.degree + 1) where
  toFun p := ⟨Shamir.packPoly params p.1 p.2,
    _root_.Polynomial.mem_degreeLT.mpr (Shamir.degree_packPoly_lt params p.1 p.2)⟩
  map_add' p q := Subtype.ext (Shamir.packPoly_add params p.1 q.1 p.2 q.2)
  map_smul' c p := Subtype.ext (Shamir.packPoly_smul params c p.1 p.2)

private theorem packPolyLinearMap_bijective (params : Shamir.PackedParams F SecretIdx Party) :
    Function.Bijective (packPolyLinearMap params) := by
  have hinj : Function.Injective (packPolyLinearMap params) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨r, s⟩ h
    have hpoly : Shamir.packPoly params r s = 0 := congrArg Subtype.val h
    have hs : s = 0 := funext fun j => by
      have := congrArg (fun p : _root_.Polynomial F => p.eval (params.secretPoint j)) hpoly
      simpa [Shamir.eval_packPoly_secretPoint] using this
    subst hs
    classical
    simp only [Shamir.packPoly, map_zero, zero_add, mul_eq_zero] at hpoly
    have hnodal : _root_.Lagrange.nodal Finset.univ params.secretPoint ≠ 0 := by
      have hne : Nonempty Party := Fintype.card_pos_iff.mp (by have := params.degree_lt_card; omega)
      intro h0
      have hev := congrArg (fun p : _root_.Polynomial F => p.eval (params.partyPoint hne.some)) h0
      rw [_root_.Polynomial.eval_zero] at hev
      exact _root_.Lagrange.eval_nodal_not_at_node
        (fun j _ => (params.disjoint_points j hne.some).symm) hev
    have htail : Shamir.Polynomial.tailPolynomial params.paddingDim r = 0 :=
      hpoly.resolve_left hnodal
    have hr : r = 0 := by
      have h1 : (_root_.Polynomial.degreeLTEquiv F params.paddingDim).symm r = 0 :=
        Subtype.ext htail
      exact (_root_.Polynomial.degreeLTEquiv F params.paddingDim).symm.injective
        (h1.trans (map_zero _).symm)
    exact Prod.ext hr rfl
  have : FiniteDimensional F (_root_.Polynomial.degreeLT F (params.degree + 1)) :=
    (_root_.Polynomial.degreeLTEquiv F (params.degree + 1)).symm.finiteDimensional
  have hfin : Module.finrank F (Shamir.PackedRandomness params × (SecretIdx → F)) =
      Module.finrank F (_root_.Polynomial.degreeLT F (params.degree + 1)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      (_root_.Polynomial.degreeLTEquiv F (params.degree + 1)).finrank_eq, Module.finrank_fin_fun]
    have hle := params.privacyThreshold_add_card_le
    dsimp [Shamir.PackedParams.paddingDim]
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- `Shamir.packPoly` as an `F`-linear isomorphism from
`(PackedRandomness params × (SecretIdx → F))` onto `Polynomial.degreeLT F (params.degree + 1)`. -/
private noncomputable def packPolyLinearEquiv (params : Shamir.PackedParams F SecretIdx Party) :
    (Shamir.PackedRandomness params × (SecretIdx → F)) ≃ₗ[F]
      _root_.Polynomial.degreeLT F (params.degree + 1) :=
  LinearEquiv.ofBijective (packPolyLinearMap params) (packPolyLinearMap_bijective params)

/-- Packed Shamir ramp scheme for arbitrary secret priors (after [BlakleyMeadows1985] and
[FranklinYung1992]): for any `Shamir.PackedParams` over a finite field `F` with strict threshold
gap `params.privacyThreshold < params.degree + 1` (automatic whenever `SecretIdx` is nonempty) and
**any** secret distribution `pS : PMF (SecretIdx → F)`, pairing `pS` with independent uniform
padding randomness produces a `(params.privacyThreshold, params.degree + 1)`-ramp scheme. -/
theorem packedShamir_isRampScheme_of_prior [Fintype F]
    (params : Shamir.PackedParams F SecretIdx Party)
    (htr : params.privacyThreshold < params.degree + 1)
    (pS : PMF (SecretIdx → F)) :
    IsRampScheme params.privacyThreshold (params.degree + 1)
      Prod.snd
      (fun i p => Shamir.packShare params p.1 p.2 i)
      ((PMF.uniformOfFintype (Shamir.PackedRandomness params)).bind fun r => pS.map (r, ·)) := by
  classical
  set P : PMF (Shamir.PackedRandomness params × (SecretIdx → F)) :=
    (PMF.uniformOfFintype (Shamir.PackedRandomness params)).bind fun r => pS.map (r, ·)
  have hS : P.map Prod.snd = pS := by
    simp only [P, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
    exact PMF.map_id pS
  refine ⟨htr, fun A hA => ?_, fun T hT => ?_⟩
  · rw [PMF.conditionalEntropy, PMF.map_comp]
    have hdet :
        (P.map fun p => (fun i : A => Shamir.packShare params p.1 p.2 i, p.2)) =
          (P.map fun p (i : A) => Shamir.packShare params p.1 p.2 i).map
            (fun v => (v, Shamir.packReconstruct params A v)) := by
      rw [PMF.map_comp]
      exact congrArg (P.map) (funext fun p =>
        Prod.ext rfl (Shamir.packReconstruct_packShare_eq params p.1 p.2 hA).symm)
    rw [hdet, PMF.entropy_map_of_injective _ fun _ _ h => congrArg Prod.fst h]
    change PMF.entropy (P.map fun p (i : A) => Shamir.packShare params p.1 p.2 i) -
      PMF.entropy (P.map fun p (i : A) => Shamir.packShare params p.1 p.2 i) = 0
    ring
  · have hjoint :
        (P.map fun p => (fun i : T => Shamir.packShare params p.1 p.2 i, p.2)) =
          (PMF.uniformOfFintype (T → F)).bind fun v => pS.map (v, ·) := by
      calc (P.map fun p => (fun i : T => Shamir.packShare params p.1 p.2 i, p.2))
          = (PMF.uniformOfFintype (Shamir.PackedRandomness params)).bind fun r =>
              pS.bind fun s => PMF.pure (fun i : T => Shamir.packShare params r s i, s) := by
            simp [P, PMF.map, Function.comp_def]
        _ = pS.bind fun s =>
              (PMF.uniformOfFintype (Shamir.PackedRandomness params)).bind fun r =>
                PMF.pure (fun i : T => Shamir.packShare params r s i, s) := PMF.bind_comm _ _ _
        _ = pS.bind fun s =>
              ((PMF.uniformOfFintype (Shamir.PackedRandomness params)).map
                fun r (i : T) => Shamir.packShare params r s i).map (·, s) := by
            simp [PMF.map, Function.comp_def]
        _ = pS.bind fun s => (PMF.uniformOfFintype (T → F)).map (·, s) := by
            refine congrArg (pS.bind) (funext fun s => ?_)
            rw [Shamir.uniformOfFintype_map_restrict_packShare params T hT s]
        _ = (PMF.uniformOfFintype (T → F)).bind fun v => pS.map (v, ·) := by
            simpa only [PMF.map, Function.comp_def] using
              PMF.bind_comm pS (PMF.uniformOfFintype (T → F)) fun s v => PMF.pure (v, s)
    rw [hjoint, hS, PMF.conditionalEntropy, PMF.entropy_prod, PMF.map_fst_bind_pair]
    ring

/-- Under jointly uniform randomness and secrets, the secret vector entropy in packed Shamir is
`|SecretIdx| * log₂ |F|`. -/
theorem packedShamir_entropy_secret [Fintype F] [DecidableEq SecretIdx]
    (params : Shamir.PackedParams F SecretIdx Party) :
    PMF.entropy
        ((PMF.uniformOfFintype (Shamir.PackedRandomness params × (SecretIdx → F))).map Prod.snd) =
      (Fintype.card SecretIdx : ℝ) * Real.logb 2 (Fintype.card F) := by
  have hL := PMF.entropy_map_linearMap_uniform
    (LinearMap.snd F (Shamir.PackedRandomness params) (SecretIdx → F))
  rw [LinearMap.range_eq_top.mpr Prod.snd_surjective, finrank_top,
    Module.finrank_fintype_fun_eq_card] at hL
  exact hL

/-- Under jointly uniform randomness and secrets, any coalition `A`'s packed Shamir shares have
exact entropy `min |A| (params.degree + 1) * log₂ |F|`. -/
theorem packedShamir_entropy_shares [Fintype F] [DecidableEq SecretIdx]
    (params : Shamir.PackedParams F SecretIdx Party) (A : Finset Party) :
    PMF.entropy
        ((PMF.uniformOfFintype (Shamir.PackedRandomness params × (SecretIdx → F))).map
          fun p (i : A) => Shamir.packShare params p.1 p.2 i) =
      ((min A.card (params.degree + 1) : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) := by
  let L : (Shamir.PackedRandomness params × (SecretIdx → F)) →ₗ[F] (A → F) :=
    (evalDegreeLT (params.degree + 1) (fun i : A => params.partyPoint i)).comp
      (packPolyLinearEquiv params).toLinearMap
  have hfun : (L : _ → _) = fun p (i : A) => Shamir.packShare params p.1 p.2 i := rfl
  rw [← hfun, PMF.entropy_map_linearMap_uniform L,
    LinearMap.range_comp_of_range_eq_top _ (packPolyLinearEquiv params).range,
    finrank_range_evalDegreeLT (params.degree + 1)
      (fun _ _ h => Subtype.ext (params.partyPoint_injective h)),
    Fintype.card_coe]

/-- Exact secret equivocation `H(S | V_A)` for packed Shamir under jointly uniform randomness and
secrets:
`H(S | V_A) = (min (|SecretIdx| + |A|) (d + 1) - min |A| (d + 1)) * log₂ |F|`. -/
theorem packedShamir_conditionalEntropy_secret [Fintype F] [DecidableEq SecretIdx]
    (params : Shamir.PackedParams F SecretIdx Party) (A : Finset Party) :
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (Shamir.PackedRandomness params × (SecretIdx → F))).map
          fun p => (fun i : A => Shamir.packShare params p.1 p.2 i, p.2)) =
      (((min (Fintype.card SecretIdx + A.card) (params.degree + 1) : ℕ) : ℝ) -
        ((min A.card (params.degree + 1) : ℕ) : ℝ)) * Real.logb 2 (Fintype.card F) := by
  rw [PMF.conditionalEntropy, PMF.map_comp]
  have hfst :
      PMF.entropy
          ((PMF.uniformOfFintype (Shamir.PackedRandomness params × (SecretIdx → F))).map
            (Prod.fst ∘ fun p => (fun i : A => Shamir.packShare params p.1 p.2 i, p.2))) =
        ((min A.card (params.degree + 1) : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) :=
    packedShamir_entropy_shares params A
  let pt : SecretIdx ⊕ A → F := Sum.elim params.secretPoint (fun i : A => params.partyPoint i)
  have hpt : Function.Injective pt := by
    rintro (j₁ | i₁) (j₂ | i₂) h
    · exact congrArg Sum.inl (params.secretPoint_injective h)
    · exact absurd h (params.disjoint_points j₁ i₂)
    · exact absurd h.symm (params.disjoint_points j₂ i₁)
    · exact congrArg Sum.inr (Subtype.ext (params.partyPoint_injective h))
  let Ljoint : (Shamir.PackedRandomness params × (SecretIdx → F)) →ₗ[F] (SecretIdx ⊕ A → F) :=
    (evalDegreeLT (params.degree + 1) pt).comp (packPolyLinearEquiv params).toLinearMap
  let e : ((A → F) × (SecretIdx → F)) → (SecretIdx ⊕ A → F) :=
    fun q => Sum.elim q.2 q.1
  have he_inj : Function.Injective e := by
    intro q₁ q₂ hq
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simpa [e] using congrFun hq (Sum.inr i)
    · simpa [e] using congrFun hq (Sum.inl j)
  have hcomp : e ∘ (fun p => (fun i : A => Shamir.packShare params p.1 p.2 i, p.2)) = Ljoint := by
    funext p x
    rcases x with j | i
    · exact (Shamir.eval_packPoly_secretPoint params p.1 p.2 j).symm
    · rfl
  have hjoint :
      PMF.entropy
          ((PMF.uniformOfFintype (Shamir.PackedRandomness params × (SecretIdx → F))).map
            fun p => (fun i : A => Shamir.packShare params p.1 p.2 i, p.2)) =
        ((min (Fintype.card SecretIdx + A.card) (params.degree + 1) : ℕ) : ℝ) *
          Real.logb 2 (Fintype.card F) := by
    rw [← PMF.entropy_map_of_injective _ he_inj, PMF.map_comp, hcomp,
      PMF.entropy_map_linearMap_uniform Ljoint,
      LinearMap.range_comp_of_range_eq_top _ (packPolyLinearEquiv params).range,
      finrank_range_evalDegreeLT (params.degree + 1) hpt, Fintype.card_sum, Fintype.card_coe]
  rw [hjoint, hfst]
  ring

/-- Linear ramp equivocation of tight packed Shamir (after [BlakleyMeadows1985], [Yamamoto1986],
and [FranklinYung1992]): when `params.privacyThreshold + |SecretIdx| = params.degree + 1` with
`0 < |SecretIdx|`, packed Shamir under jointly uniform randomness and secrets is a
`(params.privacyThreshold, params.degree + 1)`-linear ramp scheme. -/
theorem packedShamir_isLinearRampScheme [Fintype F] [DecidableEq SecretIdx]
    (params : Shamir.PackedParams F SecretIdx Party)
    (htight : params.privacyThreshold + Fintype.card SecretIdx = params.degree + 1)
    (hpos : 0 < Fintype.card SecretIdx) :
    IsLinearRampScheme params.privacyThreshold (params.degree + 1)
      Prod.snd
      (fun i p => Shamir.packShare params p.1 p.2 i)
      (PMF.uniformOfFintype (Shamir.PackedRandomness params × (SecretIdx → F))) := by
  refine ⟨⟨by omega, fun A hA => ?_, fun A hA => ?_⟩, fun A hlo hhi => ?_⟩
  · rw [packedShamir_conditionalEntropy_secret]
    have h1 : min (Fintype.card SecretIdx + A.card) (params.degree + 1) = params.degree + 1 :=
      Nat.min_eq_right (by omega)
    have h2 : min A.card (params.degree + 1) = params.degree + 1 := Nat.min_eq_right hA
    simp [h1, h2]
  · rw [packedShamir_conditionalEntropy_secret, packedShamir_entropy_secret]
    have h1 : min (Fintype.card SecretIdx + A.card) (params.degree + 1) =
        Fintype.card SecretIdx + A.card := Nat.min_eq_left (by omega)
    have h2 : min A.card (params.degree + 1) = A.card := Nat.min_eq_left (by omega)
    rw [h1, h2]
    push_cast
    ring
  · rw [packedShamir_conditionalEntropy_secret, packedShamir_entropy_secret]
    have h1 : min (Fintype.card SecretIdx + A.card) (params.degree + 1) = params.degree + 1 :=
      Nat.min_eq_right (by omega)
    have h2 : min A.card (params.degree + 1) = A.card := Nat.min_eq_left hhi
    have hgap : params.degree + 1 - params.privacyThreshold = Fintype.card SecretIdx := by omega
    have hne : (Fintype.card SecretIdx : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [h1, h2, hgap, Nat.cast_sub hhi]
    field_simp [hne]

/-- Share-entropy bound sharpness for tight packed Shamir: when `t + |SecretIdx| = d + 1` with
`0 < |SecretIdx|`, every single party's share achieves `H(V_i) = log₂ |F| = H(S) / (d + 1 - t)`,
matching `yamamoto_max_shareEntropy_ge` with equality. -/
theorem packedShamir_yamamoto_sharp [Fintype F] [DecidableEq SecretIdx]
    (params : Shamir.PackedParams F SecretIdx Party)
    (htight : params.privacyThreshold + Fintype.card SecretIdx = params.degree + 1)
    (hpos : 0 < Fintype.card SecretIdx) (i : Party) :
    PMF.entropy
        ((PMF.uniformOfFintype (Shamir.PackedRandomness params × (SecretIdx → F))).map
          fun p => Shamir.packShare params p.1 p.2 i) =
      Real.logb 2 (Fintype.card F) ∧
    PMF.entropy
        ((PMF.uniformOfFintype (Shamir.PackedRandomness params × (SecretIdx → F))).map
          fun p => Shamir.packShare params p.1 p.2 i) =
      PMF.entropy
          ((PMF.uniformOfFintype (Shamir.PackedRandomness params × (SecretIdx → F))).map Prod.snd) /
        ((params.degree + 1 - params.privacyThreshold : ℕ) : ℝ) := by
  have hsingle :
      PMF.entropy
          ((PMF.uniformOfFintype (Shamir.PackedRandomness params × (SecretIdx → F))).map
            fun p => Shamir.packShare params p.1 p.2 i) =
        Real.logb 2 (Fintype.card F) := by
    have hA := packedShamir_entropy_shares params ({i} : Finset Party)
    have hmin : min ({i} : Finset Party).card (params.degree + 1) = 1 := by
      rw [Finset.card_singleton]
      exact Nat.min_eq_left (Nat.succ_pos _)
    rw [hmin, Nat.cast_one, one_mul] at hA
    let e : (({i} : Finset Party) → F) → F := fun v => v ⟨i, Finset.mem_singleton_self i⟩
    have he_inj : Function.Injective e := by
      intro u v huv
      ext ⟨j, hj⟩
      rcases Finset.mem_singleton.mp hj with rfl
      exact huv
    rw [← PMF.entropy_map_of_injective _ he_inj, PMF.map_comp] at hA
    exact hA
  refine ⟨hsingle, ?_⟩
  rw [hsingle, packedShamir_entropy_secret]
  have hgap : params.degree + 1 - params.privacyThreshold = Fintype.card SecretIdx := by omega
  have hne : (Fintype.card SecretIdx : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hgap]
  field_simp [hne]

omit [Field F] in
/-- Existence of tight packed Shamir ramp parameters: whenever `t < r ≤ n` and
`n + (r - t) ≤ |F|`, there exist tight `Shamir.PackedParams F (Fin (r - t)) (Fin n)` with privacy
threshold `t` and degree `r - 1` (`t + (r - t) = (r - 1) + 1 = r`). -/
theorem exists_tight_packedParams [Fintype F] {t r n : ℕ}
    (htr : t < r) (hrn : r ≤ n) (hF : n + (r - t) ≤ Fintype.card F) :
    ∃ params : Shamir.PackedParams F (Fin (r - t)) (Fin n),
      params.privacyThreshold = t ∧ params.degree = r - 1 := by
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  refine ⟨{
    privacyThreshold := t
    degree := r - 1
    privacyThreshold_add_card_le := by rw [Fintype.card_fin]; omega
    degree_lt_card := by rw [Fintype.card_fin]; omega
    secretPoint := fun j => e.symm ⟨j.val, by omega⟩
    secretPoint_injective := fun j₁ j₂ h => Fin.ext (by
      have := congrArg Fin.val (e.symm.injective h)
      simpa using this)
    partyPoint := fun i => e.symm ⟨(r - t) + i.val, by omega⟩
    partyPoint_injective := fun i₁ i₂ h => Fin.ext (by
      have := congrArg Fin.val (e.symm.injective h)
      dsimp at this
      omega)
    disjoint_points := fun j i h => by
      have := congrArg Fin.val (e.symm.injective h)
      dsimp at this
      omega
  }, rfl, rfl⟩

end PackedShamirRamp

end Cslib.Crypto.Protocols.SecretSharing
