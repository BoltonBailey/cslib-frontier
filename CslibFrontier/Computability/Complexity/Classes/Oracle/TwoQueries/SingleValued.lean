/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Refinement
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.Refinement
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.AcceptCount.Unique
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness

/-!
# Single-valued refinements and `NP = UP^(NP ∩ coNP)` from one query

If `P^{NP[1]} = P^{NP[2]}`, then `P^NP = P^{NP[1]}` ([Fortnow2026, Theorem 2], due to Buhrman
and Fortnow, not proved here), and
the refinement `Cslib.Complexity.TwoQueries.exists_refinement` of a polynomial-time relation
`W (x, y)` gives two consequences stated in [Fortnow2026, Theorem 19]:

* every `NPMV` function has an `NPSV` refinement, `NPMV ⊆c NPSV`;
* `NP = UP^(NP ∩ coNP)`: the oracle is the graph of the refinement of a verifier of the language.

Both theorems assume `Cslib.Complexity.TwoQueries.PNPCollapse`, the content of that equality of
classes (it gives the two-queries hypothesis too). They are conditional on the cited theorem and
say nothing about the collapse itself.

## Main results

* `Cslib.Complexity.TwoQueries.NPMV_refinement`: `NPMV ⊆c NPSV` under `PNPCollapse`.
* `Cslib.Complexity.TwoQueries.iUnion_UPWithOracle_eq_NP`: `NP = UP^(NP ∩ coNP)` under
  `PNPCollapse`.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

section UP

open Classical in
/-- **[Fortnow2026, Theorem 19]**, `NP = UP^(NP ∩ coNP)`. Under `PNPCollapse`
(equivalent to `P^{NP[1]} = P^{NP[2]}` by [Fortnow2026, Theorem 2]), the union over the oracles in
`NP ∩ coNP` of `UP` relative to the oracle is `NP`. The inclusion `UP^A ⊆ NP^A = NP` holds
unconditionally; for the other, the oracle is the graph of the single-valued refinement
`exists_refinement` of a verifier of the language, and the unambiguous machine guesses the witness
and checks it with a query. -/
theorem iUnion_UPWithOracle_eq_NP (HP : PNPCollapse) :
    (⋃ A ∈ NP encBits ∩ coNP encBits, UPWithOracle A encBits) = NP encBits := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun A hA L hL => ?_) fun L hL => ?_
  · have h := UPWithOracle_subset_NPWithOracle A encBits hL
    rwa [NPWithOracle_eq_NP_of_mem_NP_of_mem_coNP hA.1 hA.2] at h
  obtain ⟨q, W, hWP, hlen, hLW⟩ := mem_NP_iff_exists_length_eq.mp hL
  obtain ⟨G, hGW, hGNP, hGco, hGu⟩ :=
    exists_refinement HP hWP (ℓ := q) fun x y hxy => by simpa [encBits_apply] using hlen _ hxy
  let D : Decoder (encProd encBits encBits) := Decoder.bits.pair Decoder.bits
  refine Set.mem_iUnion₂.mpr ⟨_, ⟨mem_NP_image D hGNP, mem_coNP_image D hGco⟩, ?_⟩
  let Vo : Str × Str → Bool := fun r => decide (encProd encBits encBits r ∈
    (encProd encBits encBits) '' G)
  have hVo : ComputableInPolyTimeWithOracle ((encProd encBits encBits) '' G) Vo
      (encProd encBits encBits) encBool :=
    (computableInPolyTimeWithOracle_mem _).preprocess
      (g := fun r : Str × Str => encProd encBits encBits r) (.of_eq fun _ => rfl)
  have hVoG : ∀ r, Vo r = true ↔ r ∈ G := fun r => by
    simp only [Vo, decide_eq_true_eq]
    exact ⟨fun ⟨r', hr', h⟩ => (encProd encBits encBits).injective h ▸ hr',
      fun h => ⟨r, h, rfl⟩⟩
  have hle : ∀ a, acceptCount Vo a (q.eval (encBits a).length) ≤ 1 := fun a =>
    acceptCount_le_one fun y y' hy hy' h h' => by
      have hxy := hGW ((hVoG _).mp h)
      obtain ⟨y₀, -, hu⟩ := hGu a ⟨y, hxy⟩
      exact (hu y ((hVoG _).mp h)).trans (hu y' ((hVoG _).mp h')).symm
  refine mem_UPWithOracle.mpr ⟨q, Vo, hVo, hle, fun a => ?_⟩
  have hmem : a ∈ L ↔ ∃ w, (a, w) ∈ W := by
    rw [← hLW]
    exact ⟨fun ⟨⟨x, w⟩, hr, h⟩ => ⟨w, h ▸ hr⟩, fun ⟨w, hw⟩ => ⟨(a, w), hw, rfl⟩⟩
  rw [hmem]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨y₀, hy₀, -⟩ := hGu a ⟨w, hw⟩
    exact le_antisymm (hle a)
      (acceptCount_pos_iff.mpr ⟨y₀, hlen _ (hGW hy₀), (hVoG _).mpr hy₀⟩)
  · intro h
    have hpos : 0 < acceptCount Vo a (q.eval (encBits a).length) := by omega
    obtain ⟨y, -, hVy⟩ := acceptCount_pos_iff.mp hpos
    exact ⟨y, hGW ((hVoG _).mp hVy)⟩

end UP

section NPMV

/-- **[Fortnow2026, Theorem 19]**, `NPMV ⊆c NPSV`. Under `PNPCollapse` (equivalent to
`P^{NP[1]} = P^{NP[2]}` by [Fortnow2026, Theorem 2]), every `NPMV` function `R` (a relation with
polynomially bounded values whose graph is in `NP`) has a refinement in `NPSV` (a single-valued
function of the same kind): it has at most one value at each instance, every value is a value of
`R`, and it has a value wherever `R` has one. Plain `NPMV` and `NPSV` are the classes relative to
the empty oracle. -/
theorem NPMV_refinement (HP : PNPCollapse) {R : Str → Str → Prop}
    (hR : R ∈ NPMVWithOracle (∅ : Set (List Bool)) encBits) :
    ∃ R' ∈ NPSVWithOracle (∅ : Set (List Bool)) encBits,
      (∀ a w, R' a w → R a w) ∧ ∀ a, (∃ w, R a w) → ∃ w, R' a w := by
  obtain ⟨⟨p, hp⟩, -⟩ := mem_NPMVWithOracle.1 hR
  simp only [encBits_apply] at hp
  -- `R` as a relation in `FNP` (a framed value and a certificate), padded to a fixed length
  obtain ⟨T, hT, hTR, hTex⟩ := NPMVWithOracle.exists_FNPWithOracle hR
  obtain ⟨hbal, hTP⟩ := mem_FNPWithOracle_iff.1 hT
  rw [PWithOracle_eq_P empty_mem_P] at hTP
  obtain ⟨q, hq⟩ := hbal.exists_polynomial
  have hWP : padWitnesses encBits q (searchGraph T) ∈ P (encProd encBits encBits) :=
    padWitnesses_mem_P hTP q
  obtain ⟨G, hGW, hGNP, hGco, hGu⟩ := exists_refinement HP hWP (ℓ := q + 1)
    fun x y hxy => by simpa [encBits_apply] using hxy.1
  refine ⟨fun a w => ∃ y, (a, y) ∈ G ∧ undelimit (unpadWitness y) = w, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine mem_NPMVWithOracle.2 ⟨⟨p, ?_⟩, ?_⟩
    · rintro a w ⟨y, hy, rfl⟩
      simpa only [encBits_apply] using hp a _ (hTR a _ (hGW hy).2.2)
    · rw [NPWithOracle_eq_NP_of_mem_NP_of_mem_coNP (P_subset_NP empty_mem_P)
        (P_subset_coNP empty_mem_P)]
      have hB : {t : (Str × Str) × Str | (t.1.1, t.2) ∈ G ∧ undelimit (unpadWitness t.2) = t.1.2} ∈
          NP (encProd (encProd encBits encBits) encBits) := by
        have h1 : {t : (Str × Str) × Str | (t.1.1, t.2) ∈ G} ∈
            NP (encProd (encProd encBits encBits) encBits) :=
          PolyTimeReducible.mem_NP ⟨fun t => (t.1.1, t.2), by fun_prop, fun _ => Iff.rfl⟩ hGNP
        have h2 : {t : (Str × Str) × Str | undelimit (unpadWitness t.2) = t.1.2} ∈
            NP (encProd (encProd encBits encBits) encBits) :=
          P_subset_NP (mem_P.mpr ⟨fun t => decide (undelimit (unpadWitness t.2) = t.1.2),
            by fun_prop, fun _ => by simp⟩)
        exact inter_mem_NP h1 h2
      have hex := mem_NP_setOf_exists_mem (enc := encProd encBits encBits) Decoder.bits hB (q + 1)
      convert hex using 1
      ext ⟨a, w⟩
      simp only [searchGraph, Set.mem_ofPred_eq, encBits_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y, ?_, hy, rfl⟩
        rw [(hGW hy).1, Polynomial.eval_add, Polynomial.eval_one]
        have h2 := length_le_encProd_left encBits encBits (a, undelimit (unpadWitness y))
        simp only [encBits_apply] at h2 ⊢
        have := q.eval_mono h2
        omega
      · rintro ⟨y, -, hy, hyw⟩
        exact ⟨y, hy, hyw⟩
  · rintro a w w' ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    obtain ⟨y₀, -, hu⟩ := hGu a ⟨y, hGW hy⟩
    rw [hu y hy, hu y' hy']
  · rintro a w ⟨y, hy, rfl⟩
    exact hTR a _ (hGW hy).2.2
  · rintro a ⟨w, hw⟩
    obtain ⟨z, hz, rfl⟩ := hTex a w hw
    obtain ⟨y, hy⟩ : ∃ y, (a, y) ∈ padWitnesses encBits q (searchGraph T) :=
      ⟨_, mem_padWitnesses.2 ⟨z, hz, hq (a, z) hz, rfl⟩⟩
    obtain ⟨y₀, hy₀, -⟩ := hGu a ⟨y, hy⟩
    exact ⟨undelimit (unpadWitness y₀), y₀, hy₀, rfl⟩

end NPMV

end Cslib.Complexity.TwoQueries
