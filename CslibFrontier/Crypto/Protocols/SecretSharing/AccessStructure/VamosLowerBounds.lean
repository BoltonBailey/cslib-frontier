/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.InformationBounds
import CslibFrontier.Tactic.FinsetCard

/-!
# Vámos Matroid Secret-Sharing Lower Bounds and Seymour Non-Ideality

This module formalizes non-Shannon information-theoretic share-size lower bounds and
non-ideality for the secret-sharing access structures (matroid ports) induced by the
8-element Vámos matroid $V_8$, connecting
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/InformationBounds.lean` directly
to the non-Shannon information inequalities in `CslibFrontier/Probability/NonShannon.lean`
(`zhangYeung_ineq_almostEntropic` and `matusFirst_ineq_almostEntropic`) and the cone-closure
lemmas in `CslibFrontier/Probability/AlmostEntropicCone.lean`.

## Mathematical setting

The Vámos matroid $V_8$ on `Fin 8` has four disjoint pairs
$A = \{0, 1\}$, $B = \{2, 3\}$, $C = \{4, 5\}$, $D = \{6, 7\}$ and five circuit non-bases of
size $4$: $AB, AC, BC, BD, CD$ ([MetcalfBurton2011], `arXiv:0809.3010v1`, Section 5, p. 5).
Every element of $V_8$ induces a matroid port access structure on the remaining $7$
participants (`vamosPortAccess σ`, transporting the dealer `σ 7` to `secretIdx 7`). Up to
isomorphism there are two ports:

* **`vamosV1Access`** (end-pair dealer `7 ∈ D`, isomorphic to $V_1$ of [MetcalfBurton2011]
  and identical to $V_8$ of [BeimelLivnePadro2008]),
* **`vamosV6Access`** (middle-pair dealer `2 ∈ B`, isomorphic to $V_6$ of
  [MetcalfBurton2011] and [BeimelLivnePadro2008]).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.vamosRank` and `vamosRankVec`: closed-form rank
  function of the Vámos matroid $V_8$ on `Fin 8`.
* `Cslib.Crypto.Protocols.SecretSharing.vamosPortAccess`: matroid port access structure of
  $V_8$ parameterized by a coordinate permutation `σ : Equiv.Perm (Fin 8)`.
* `Cslib.Crypto.Protocols.SecretSharing.vamosV1Access` and `vamosV6Access`: the two
  non-isomorphic Vámos matroid ports $V_1$ and $V_6$ on `Fin 7`.

## Main results

1. **Polymatroidal (`κ`-) ideality of every Vámos port:**
   * `vamosRankVec_isPolymatroid` and `vamosPortAccess_isIdeal_rankVec`: every port
     `vamosPortAccess σ` (in particular both `vamosV1Access` and `vamosV6Access`) is
     nontrivial (`vamosPortAccess_isNontrivial`) and admits an ideal Shannon polymatroid
     realization with `shareRatio = 1` (`κ`-ideal).
2. **Non-Shannon share-size lower bounds on `V_6` and `V_1`:**
   * `vamosV6_shareRatio_ge`: every almost-entropic realization `h ∈ AlmostEntropicCone 8` of
     `vamosV6Access` satisfies `19 / 17 ≤ shareRatio` (`infoRate ≤ 17 / 19`), formalizing
     [MetcalfBurton2011] (`arXiv:0809.3010v1`, Section 6, Theorem 9, p. 8, and Section 7,
     p. 10) via `matusFirst_ineq_almostEntropic 2` (matching DFZ inequality (i)) and strictly
     improving the `10 / 9` (`infoRate ≤ 9 / 10`) bound of [BeimelLivnePadro2008] (consulted
     via [MetcalfBurton2011], Abstract & Section 6, pp. 1–2, 8).
   * `vamosV1_shareRatio_ge`: every almost-entropic realization `h ∈ AlmostEntropicCone 8` of
     `vamosV1Access` satisfies `9 / 8 ≤ shareRatio` (`infoRate ≤ 8 / 9`), proved via a
     16-automorphism-averaged Zhang–Yeung certificate; this strictly improves both
     [MetcalfBurton2011] (`arXiv:0809.3010v1`, Section 6, Theorem 10, pp. 8–9, and Section 7,
     p. 10: `21 / 19 ≤ shareRatio`, `infoRate ≤ 19 / 21`) and [BeimelLivnePadro2008]
     (consulted via [MetcalfBurton2011], Abstract & Section 6, pp. 1–2, 8: `11 / 10`,
     `infoRate ≤ 10 / 11`).
3. **Uniform all-ports bound, Seymour (`'92`) non-ideality, and `AccessScheme` corollaries:**
   * `vamosPortAccess_shareRatio_ge` and `vamosPortAccess_not_ideal_almostEntropic`: by orbit
     reduction under `Aut(V_8)`, every port `vamosPortAccess σ` satisfies
     `19 / 17 ≤ shareRatio` throughout `AlmostEntropicCone 8` and therefore admits no
     almost-entropic (in particular, no entropic / `AccessScheme`) ideal realization
     ([Seymour1992], separating polymatroidal `κ`-ideality from entropic ideality).
   * `AccessScheme.vamosPortAccess_exists_large_share` and
     `AccessScheme.vamosV1_exists_large_share`: concrete finite-alphabet `AccessScheme`
     share-size lower bounds
     `(19 / 17) * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i))` for every port
     `vamosPortAccess σ` (including `vamosV6Access`) and
     `(9 / 8) * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i))` for `vamosV1Access`.

## Implementation notes

* **Matroid port representation:** `vamosRank` encodes the rank function of `V_8` directly from its
  five 4-element circuits `vamosCircuits`, and `vamosPortAccess σ` places dealer `σ (secretIdx 7)`
  at `secretIdx 7` so `vamosV1Access` (`σ = 1`) and `vamosV6Access` (`σ = Equiv.swap 2 7`) represent
  the two automorphism orbits of ports.
* **Non-Shannon certificates:** For `V_6` (`19/17`), a single `matusFirstExpr 2` certificate
  (`v6_core_bound`) suffices; for `V_1` (`9/8`), `avgV1` averages `h` over the 16-element
  stabilizer subgroup `v1AutPerm` before combining `zhangYeungExpr` with three orbit-reduced
  submodularity chains (`v1_avg_small_chain`, `v1_avg_mid_chain`, `v1_avg_top_chain`).
* **Orbit transport:** `vamosOrbitAut` maps every element `e : Fin 8` into either the `V_1` or `V_6`
  orbit, and `transport_port_shareRatio` transports any port realization along `Aut(V_8)` while
  preserving `AlmostEntropicCone 8` and `shareRatio`.

## References

* [P. D. Seymour, *On secret-sharing matroids*][Seymour1992] (paywalled; bibliographic
  metadata verified via Crossref; non-ideality of the Vámos matroid is the foundational result
  strengthened quantitatively in [BeimelLivnePadro2008] and [MetcalfBurton2011]).
* [A. Beimel, N. Livne, C. Padró, *Matroids Can Be Far from Ideal Secret
  Sharing*][BeimelLivnePadro2008] (paywalled; `10 / 9` on $V_6$ and `11 / 10` on $V_1$/$V_8$
  consulted via [MetcalfBurton2011], Abstract, Section 1 p. 2, and Section 6 p. 8).
* [J. R. Metcalf-Burton, *Improved upper bounds for the information rates of the secret
  sharing schemes induced by the Vámos matroid*][MetcalfBurton2011], `arXiv:0809.3010v1`,
  Section 5 (p. 5), Section 6 Theorems 9–10 (pp. 8–9), and Section 7 (p. 10).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability.PMF

universe u v

/-! ## Section 1: Vámos Matroid Rank Function and Matroid Ports -/

section VamosMatroidPorts

/-- Closed-form rank function of the 8-element Vámos matroid `V_8` on `Fin 8` with pairs
`{0, 1}`, `{2, 3}`, `{4, 5}`, `{6, 7}` and five circuit non-bases of size `4`:
`{0, 1, 2, 3}`, `{0, 1, 4, 5}`, `{2, 3, 4, 5}`, `{2, 3, 6, 7}`, and `{4, 5, 6, 7}`
([MetcalfBurton2011], `arXiv:0809.3010v1`, Section 5, p. 5). -/
@[expose] def vamosRank (S : Finset (Fin 8)) : ℕ :=
  if S.card ≤ 3 then S.card
  else if S = {0, 1, 2, 3} ∨ S = {0, 1, 4, 5} ∨ S = {2, 3, 4, 5} ∨
      S = {2, 3, 6, 7} ∨ S = {4, 5, 6, 7} then 3
  else 4

/-- Real-valued rank vector of the Vámos matroid `V_8` in `Finset (Fin 8) → ℝ`. -/
@[expose] def vamosRankVec (S : Finset (Fin 8)) : ℝ :=
  (vamosRank S : ℝ)

private abbrev IsVamosCircuit4 (X : Finset (Fin 8)) : Prop :=
  X = {0, 1, 2, 3} ∨ X = {0, 1, 4, 5} ∨ X = {2, 3, 4, 5} ∨
    X = {2, 3, 6, 7} ∨ X = {4, 5, 6, 7}

private def vamosCircuits : Finset (Finset (Fin 8)) :=
  {{0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}}

private theorem isVamosCircuit4_card {X : Finset (Fin 8)} (hX : IsVamosCircuit4 X) :
    X.card = 4 := by
  rcases hX with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem vamosRank_eq (X : Finset (Fin 8)) :
    vamosRank X = min 4 X.card - if IsVamosCircuit4 X then 1 else 0 := by
  by_cases hX : IsVamosCircuit4 X
  · have := isVamosCircuit4_card hX
    simp only [vamosRank, show ¬ X.card ≤ 3 by omega, hX, ↓reduceIte]
    omega
  · simp only [vamosRank, hX, ↓reduceIte]
    split_ifs <;> omega

private theorem vamosRank_mono {S T : Finset (Fin 8)} (hST : S ⊆ T) :
    vamosRank S ≤ vamosRank T := by
  have hc := Finset.card_le_card hST
  simp only [vamosRank_eq]
  by_cases hT : IsVamosCircuit4 T
  · have := isVamosCircuit4_card hT
    have hne : IsVamosCircuit4 S ∨ S.card < 4 := or_iff_not_imp_left.mpr fun hS =>
      lt_of_le_of_ne (by omega) fun h => hS (Finset.eq_of_subset_of_card_le hST (by omega) ▸ hT)
    rcases hne with hS | hS <;> simp_all only [↓reduceIte] <;> (try split_ifs) <;> omega
  · simp only [hT, ↓reduceIte]
    omega

private theorem vamosRank_submod (S T : Finset (Fin 8)) :
    vamosRank (S ∪ T) + vamosRank (S ∩ T) ≤ vamosRank S + vamosRank T := by
  by_cases hboth : IsVamosCircuit4 S ∧ IsVamosCircuit4 T
  · rcases hboth.1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases hboth.2 with rfl | rfl | rfl | rfl | rfl <;> decide
  have hcard : (S ∪ T).card + (S ∩ T).card = S.card + T.card ∧
      S.card ≤ (S ∪ T).card ∧ (S ∩ T).card ≤ S.card ∧ T.card ≤ (S ∪ T).card := by finset_card
  by_cases hnone : ¬ IsVamosCircuit4 S ∧ ¬ IsVamosCircuit4 T
  · simp only [vamosRank_eq, hnone.1, hnone.2, ↓reduceIte]
    omega
  wlog hS : IsVamosCircuit4 S generalizing S T with H
  · rw [Finset.union_comm, Finset.inter_comm, add_comm (vamosRank S)]
    exact H T S (by tauto) (by finset_card) (by tauto) (by tauto)
  have hT : ¬ IsVamosCircuit4 T := fun h => hboth ⟨hS, h⟩
  have hSc := isVamosCircuit4_card hS
  have hU : IsVamosCircuit4 (S ∪ T) ∨ (S ∪ T).card ≠ 4 := or_iff_not_imp_right.mpr fun hc => by
    rwa [← Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := S) (s₂ := T)) (by omega)]
  have hI : IsVamosCircuit4 (S ∩ T) ∨ (S ∩ T).card ≠ 4 := or_iff_not_imp_right.mpr fun hc => by
    rwa [Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := S) (s₂ := T)) (by omega)]
  simp only [vamosRank_eq, hS, hT, ↓reduceIte]
  rcases hU with hU | hU <;> rcases hI with hI | hI <;> simp_all only [↓reduceIte] <;>
    (try split_ifs) <;> omega

/-- The Vámos matroid rank vector `vamosRankVec` is a Shannon polymatroid. -/
theorem vamosRankVec_isPolymatroid : IsPolymatroid vamosRankVec where
  empty_eq := by simp [vamosRankVec, vamosRank]
  mono hST := Nat.cast_le.mpr (vamosRank_mono hST)
  submod S T := by
    simpa only [vamosRankVec, ← Nat.cast_add] using Nat.cast_le.mpr (vamosRank_submod S T)

private theorem perm_preserves_vamosRank (φ : Equiv.Perm (Fin 8))
    (hclosed : ∀ B : Finset (Fin 8), IsVamosCircuit4 B → IsVamosCircuit4 (B.image φ))
    (S : Finset (Fin 8)) :
    vamosRank (S.image φ) = vamosRank S := by
  have hmem (X : Finset (Fin 8)) : X ∈ vamosCircuits ↔ IsVamosCircuit4 X := by simp [vamosCircuits]
  have hinj : Function.Injective (Finset.image φ) := Finset.image_injective φ.injective
  have hsub : vamosCircuits.image (Finset.image φ) ⊆ vamosCircuits := fun _ hX => by
    rcases Finset.mem_image.mp hX with ⟨B, hB, rfl⟩
    exact (hmem _).mpr (hclosed B ((hmem B).mp hB))
  have heq : vamosCircuits.image (Finset.image φ) = vamosCircuits :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hinj])
  have hiff : IsVamosCircuit4 (S.image φ) ↔ IsVamosCircuit4 S := by
    rw [← hmem, ← hmem]
    conv_lhs => rw [← heq]
    simp [hinj.eq_iff]
  simp only [vamosRank_eq, Finset.card_image_of_injective S φ.injective, hiff]

/-- Matroid port access structure on `Fin 7` induced by the Vámos matroid `V_8` with the dealer
(secret) placed at `σ (secretIdx 7) = σ 7`: coalition `X : Finset (Fin 7)` is authorized iff
adding the secret does not increase the Vámos rank. -/
@[expose] def vamosPortAccess (σ : Equiv.Perm (Fin 8)) : AccessStructure (Fin 7) where
  authorized X :=
    vamosRank ((liftPart X ∪ {secretIdx 7}).image σ) = vamosRank ((liftPart X).image σ)
  mono X Y hXY hX := by
    have hsm := vamosRank_submod ((liftPart X ∪ {secretIdx 7}).image σ) ((liftPart Y).image σ)
    have hmo := vamosRank_mono
      (Finset.image_subset_image (f := σ) (Finset.subset_union_left (s₁ := liftPart Y)
        (s₂ := {secretIdx 7})))
    have hu : (liftPart X ∪ {secretIdx 7}).image σ ∪ (liftPart Y).image σ =
        (liftPart Y ∪ {secretIdx 7}).image σ := by
      rw [← Finset.image_union]
      congr 1
      ext a
      simp only [Finset.mem_union]
      exact ⟨fun h => h.elim
        (fun h1 => h1.elim (fun hx => Or.inl (Finset.map_subset_map.mpr hXY hx)) Or.inr) Or.inl,
        fun h => h.elim (fun hy => Or.inr hy) (fun hs => Or.inl (Or.inr hs))⟩
    have hi : (liftPart X ∪ {secretIdx 7}).image σ ∩ (liftPart Y).image σ =
        (liftPart X).image σ := by
      rw [← Finset.image_inter _ _ σ.injective]
      congr 1
      ext a
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      refine ⟨fun ⟨h1, h2⟩ => h1.elim id
          (fun heq => absurd (heq ▸ h2) (secretIdx_notMem_liftPart Y)),
        fun hx => ⟨Or.inl hx, Finset.map_subset_map.mpr hXY hx⟩⟩
    rw [hu, hi, hX] at hsm
    omega

/-- End-element Vámos matroid port `V_1` on `Fin 7` (dealer at end-pair element `7 ∈ {6, 7}`,
isomorphic to `V_1` of [MetcalfBurton2011], Section 5, p. 5, and identical to `V_8` of
[BeimelLivnePadro2008]). -/
abbrev vamosV1Access : AccessStructure (Fin 7) := vamosPortAccess 1

/-- Middle-element Vámos matroid port `V_6` on `Fin 7` (dealer at middle-pair element
`2 ∈ {2, 3}`, transported to `secretIdx 7 = 7` via `Equiv.swap 2 7`, isomorphic to `V_6` of
[MetcalfBurton2011], Section 5, p. 5, and [BeimelLivnePadro2008]). -/
abbrev vamosV6Access : AccessStructure (Fin 7) := vamosPortAccess (Equiv.swap 2 7)

/-- Every Vámos matroid port `vamosPortAccess σ` is nontrivial: `∅` is unauthorized and `univ`
is authorized. -/
theorem vamosPortAccess_isNontrivial (σ : Equiv.Perm (Fin 8)) :
    (vamosPortAccess σ).IsNontrivial := by
  refine ⟨by simp [vamosPortAccess, vamosRank], ?_⟩
  have hcard (S : Finset (Fin 8)) (h : 4 < S.card := by decide) : 4 < (S.image σ).card := by
    rwa [Finset.card_image_of_injective _ σ.injective]
  have hrank (S : Finset (Fin 8)) (h : 4 < S.card) : vamosRank S = 4 := by
    have hc : ¬ IsVamosCircuit4 S := fun hc => by
      have := isVamosCircuit4_card hc
      omega
    simp only [vamosRank, show ¬ S.card ≤ 3 by omega, hc, ↓reduceIte]
  change vamosRank _ = vamosRank _
  rw [hrank _ (hcard _), hrank _ (hcard _)]

/-- Every Vámos matroid port `vamosPortAccess σ` (including both `vamosV1Access` and
`vamosV6Access`) is **polymatroidally (`κ`-) ideal**, witnessed by the permuted Vámos rank
vector `S ↦ vamosRankVec (S.image σ)` with `shareRatio = 1`. -/
theorem vamosPortAccess_isIdeal_rankVec (σ : Equiv.Perm (Fin 8)) :
    IsIdealSecretSharing (by decide : 0 < 7) (vamosPortAccess σ)
      (fun S => vamosRankVec (S.image σ)) := by
  have hsing (x : Fin 8) : vamosRankVec (({x} : Finset (Fin 8)).image σ) = 1 := by
    simp [vamosRankVec, vamosRank]
  refine ⟨⟨vamosRankVec_isPolymatroid.comp_image_perm σ, hsing _ ▸ zero_lt_one,
    fun X hX => congrArg Nat.cast hX, fun X hX => ?_⟩, ?_⟩
  · have hle := vamosRank_mono (Finset.image_subset_image (f := σ)
      (Finset.subset_union_left (s₁ := liftPart X) (s₂ := {secretIdx 7})))
    have hsm := vamosRank_submod ((liftPart X).image σ) (({secretIdx 7} : Finset (Fin 8)).image σ)
    have h1 : vamosRank (({secretIdx 7} : Finset (Fin 8)).image σ) = 1 := by simp [vamosRank]
    rw [← Finset.image_union] at hsm
    have hne : vamosRank ((liftPart X ∪ {secretIdx 7}).image σ) ≠
        vamosRank ((liftPart X).image σ) := hX
    rw [hsing]
    unfold vamosRankVec
    exact_mod_cast (show vamosRank ((liftPart X ∪ {secretIdx 7}).image σ) =
      vamosRank ((liftPart X).image σ) + 1 by omega)
  · rw [shareRatio, hsing, div_one]
    exact le_antisymm ((maxShare_le_iff _ _).mpr fun i => (hsing _).le)
      ((hsing (0 : Fin 7).castSucc).symm.trans_le
        (single_le_maxShare (by decide : 0 < 7) (fun S => vamosRankVec (S.image σ)) 0))

end VamosMatroidPorts

/-! ## Section 2: Shared Certificate and Permutation Helpers -/

section SharedHelpers

variable {n : ℕ}

private theorem submod_of_eq {h : Finset (Fin n) → ℝ} (hpm : IsPolymatroid h)
    (A B U I : Finset (Fin n)) (hU : A ∪ B = U := by decide) (hI : A ∩ B = I := by decide) :
    h U + h I ≤ h A + h B := by
  have := hpm.submod A B
  rwa [hU, hI] at this

private def portDelta (σ : Equiv.Perm (Fin 8)) (S : Finset (Fin 8)) : ℤ :=
  if secretIdx 7 ∈ S ∧ vamosRank (S.image σ) ≠ vamosRank ((S.erase (secretIdx 7)).image σ)
  then 1 else 0

private theorem port_erase7_eq {σ : Equiv.Perm (Fin 8)} {h : Finset (Fin 8) → ℝ}
    (hss : IsSecretSharingPolymatroid (vamosPortAccess σ) h) (h1 : h {secretIdx 7} = 1)
    (S : Finset (Fin 8)) :
    h S = h (S.erase (secretIdx 7)) + (portDelta σ S : ℝ) := by
  by_cases h7 : secretIdx 7 ∈ S
  · have hX : liftPart (projPart (S.erase (secretIdx 7))) = S.erase (secretIdx 7) := by
      ext z
      exact Fin.lastCases
        (by simp [show Fin.last 7 = secretIdx 7 from rfl, secretIdx_notMem_liftPart])
        (fun _ => by simp [liftPart, projPart]) z
    have hS : liftPart (projPart (S.erase (secretIdx 7))) ∪ {secretIdx 7} = S := by
      rw [hX, Finset.union_singleton, Finset.insert_erase h7]
    have hauth : (vamosPortAccess σ).authorized (projPart (S.erase (secretIdx 7))) ↔
        vamosRank (S.image σ) = vamosRank ((S.erase (secretIdx 7)).image σ) := by
      simp only [vamosPortAccess]
      rw [hS, hX]
    by_cases hr : vamosRank (S.image σ) = vamosRank ((S.erase (secretIdx 7)).image σ)
    · have hrec := hss.reconstruct _ (hauth.mpr hr)
      rw [hS, hX] at hrec
      simp [portDelta, h7, hr, hrec]
    · have hsec := hss.secrecy _ (mt hauth.mp hr)
      rw [hS, hX, h1] at hsec
      simp [portDelta, h7, hr, hsec]
  · simp [portDelta, h7]

private theorem port_eq {σ : Equiv.Perm (Fin 8)} {h : Finset (Fin 8) → ℝ}
    (hss : IsSecretSharingPolymatroid (vamosPortAccess σ) h) (h1 : h {secretIdx 7} = 1)
    (S T : Finset (Fin 8)) (d : ℤ) (c : ℝ)
    (hT : S.erase (secretIdx 7) = T := by decide) (hd : portDelta σ S = d := by decide)
    (hc : (d : ℝ) = c := by norm_num) : h S = h T + c := by
  rw [port_erase7_eq hss h1 S, hT, hd, hc]

private theorem port_gap_le {σ : Equiv.Perm (Fin 8)} {h : Finset (Fin 8) → ℝ}
    (hss : IsSecretSharingPolymatroid (vamosPortAccess σ) h) (h1 : h {secretIdx 7} = 1)
    (A B : Finset (Fin 8))
    (hsub : insert (secretIdx 7) A ⊆ insert (secretIdx 7) B := by decide)
    (h7A : secretIdx 7 ∉ A := by decide)
    (hdA : portDelta σ (insert (secretIdx 7) A) = 1 := by decide)
    (hdB : portDelta σ (insert (secretIdx 7) B) = 0 := by decide) :
    h A + 1 ≤ h B := by
  have hm := hss.isPolymatroid.mono hsub
  rw [port_erase7_eq hss h1 (insert (secretIdx 7) A), Finset.erase_insert h7A, hdA, Int.cast_one,
    port_erase7_eq hss h1 (insert (secretIdx 7) B), hdB, Int.cast_zero, add_zero] at hm
  exact hm.trans (hss.isPolymatroid.mono (Finset.erase_insert_subset _ _))

private theorem shareRatio_ge_and_infoRate_le {hn : 0 < n} {Γ : AccessStructure (Fin n)}
    {h : Finset (Fin (n + 1)) → ℝ} (hss : IsSecretSharingPolymatroid Γ h) {r : ℝ} (hr : 0 < r)
    (hsr : r ≤ shareRatio hn h) :
    r ≤ shareRatio hn h ∧ infoRate hn h ≤ r⁻¹ :=
  ⟨hsr, (infoRate_le_iff_le_shareRatio hn h hss.secret_pos
    ((div_pos_iff_of_pos_right hss.secret_pos).mp (lt_of_lt_of_le hr hsr)) hr).mpr hsr⟩

private theorem perm_fix7_castSucc (φ : Equiv.Perm (Fin 8))
    (hφ7 : φ (secretIdx 7) = secretIdx 7) (i : Fin 7) :
    ∃ j : Fin 7, φ i.castSucc = j.castSucc := by
  have hne : (φ i.castSucc).val ≠ 7 := fun h =>
    castSucc_ne_secretIdx i (φ.injective ((Fin.ext h).trans hφ7.symm))
  exact ⟨⟨(φ i.castSucc).val, by omega⟩, Fin.ext rfl⟩

private theorem perm_fix7_liftPart (φ : Equiv.Perm (Fin 8))
    (hφ7 : φ (secretIdx 7) = secretIdx 7) (X : Finset (Fin 7)) :
    (liftPart X).image φ = liftPart (projPart ((liftPart X).image φ)) := by
  ext z
  refine Fin.lastCases ?_ (fun i => by simp [liftPart, projPart]) z
  simp only [show Fin.last 7 = secretIdx 7 from rfl, secretIdx_notMem_liftPart, iff_false,
    Finset.mem_image, not_exists, not_and]
  exact fun x hx hfx => secretIdx_notMem_liftPart X (φ.injective (hfx.trans hφ7.symm) ▸ hx)

private theorem maxShare_image_perm_eq (φ : Equiv.Perm (Fin 8))
    (hφ7 : φ (secretIdx 7) = secretIdx 7) (h : Finset (Fin 8) → ℝ) :
    maxShare (by decide : 0 < 7) (fun S => h (S.image φ)) =
      maxShare (by decide : 0 < 7) h := by
  have hle (ψ : Equiv.Perm (Fin 8)) (hψ : ψ (secretIdx 7) = secretIdx 7) (g : Finset (Fin 8) → ℝ) :
      maxShare (by decide : 0 < 7) (fun S => g (S.image ψ)) ≤ maxShare (by decide : 0 < 7) g :=
    (maxShare_le_iff _ _).mpr fun i => by
      obtain ⟨j, hj⟩ := perm_fix7_castSucc ψ hψ i
      simpa [Finset.image_singleton, hj] using single_le_maxShare (by decide : 0 < 7) g j
  refine le_antisymm (hle φ hφ7 h) ?_
  simpa [Finset.image_image] using
    hle φ.symm (φ.symm_apply_eq.mpr hφ7.symm) (fun S => h (S.image φ))

private theorem port_comp_perm {σ ρ : Equiv.Perm (Fin 8)} {h : Finset (Fin 8) → ℝ}
    (hss : IsSecretSharingPolymatroid (vamosPortAccess σ) h) (φ : Equiv.Perm (Fin 8))
    (hφ7 : φ (secretIdx 7) = secretIdx 7)
    (hrank : ∀ S : Finset (Fin 8), vamosRank ((S.image φ).image σ) = vamosRank (S.image ρ)) :
    IsSecretSharingPolymatroid (vamosPortAccess ρ) (fun S => h (S.image φ)) := by
  have hY (X : Finset (Fin 7)) := perm_fix7_liftPart φ hφ7 X
  have hU (X : Finset (Fin 7)) : liftPart (projPart ((liftPart X).image φ)) ∪ {secretIdx 7} =
      (liftPart X ∪ {secretIdx 7}).image φ := by
    rw [Finset.image_union, Finset.image_singleton, hφ7, ← hY]
  have hauth (X : Finset (Fin 7)) :
      (vamosPortAccess σ).authorized (projPart ((liftPart X).image φ)) ↔
        (vamosPortAccess ρ).authorized X := by
    change vamosRank ((liftPart _ ∪ {secretIdx 7}).image σ) = vamosRank ((liftPart _).image σ) ↔
      vamosRank ((liftPart X ∪ {secretIdx 7}).image ρ) = vamosRank ((liftPart X).image ρ)
    rw [hU, ← hY, hrank, hrank]
  refine ⟨hss.isPolymatroid.comp_image_perm φ,
    by simpa [Finset.image_singleton, hφ7] using hss.secret_pos, fun X hX => ?_, fun X hX => ?_⟩
  · have hrec := hss.reconstruct _ ((hauth X).mpr hX)
    rwa [hU, ← hY] at hrec
  · have hsec := hss.secrecy _ (mt (hauth X).mp hX)
    rw [Finset.image_singleton, hφ7]
    rwa [hU, ← hY] at hsec

end SharedHelpers

/-! ## Section 3: Vámos Middle-Element Port `V_6` (`19/17` via Matúš `M_2^{(1)}`) -/

section VamosV6Bound

private theorem v6_core_bound {h : Finset (Fin 8) → ℝ} (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV6Access h) (h1 : h {secretIdx 7} = 1)
    {σ : ℝ} (hs0 : h {0} ≤ σ) (hs1 : h {1} ≤ σ) (hs3 : h {3} ≤ σ) :
    (19 : ℝ) ≤ 17 * σ := by
  have hpm := hss.isPolymatroid
  have hmc := matusFirst_ineq_almostEntropic 2 halm {0, 1} {2, 6} {3, 7} {4, 5}
  unfold matusFirstExpr ingletonExpr vecCondMutualInfo vecMutualInfo at hmc
  rw [port_eq hss h1 ({3, 7} ∪ {4, 5} ∪ {0, 1}) {0, 1, 3, 4, 5} 0 0,
    port_eq hss h1 ({0, 1} ∪ {4, 5} ∪ {3, 7}) {0, 1, 3, 4, 5} 0 0,
    port_eq hss h1 ({0, 1} ∪ {3, 7} ∪ {4, 5}) {0, 1, 3, 4, 5} 0 0,
    port_eq hss h1 ({3, 7} ∪ {4, 5} ∪ {2, 6}) {2, 3, 4, 5, 6} 0 0,
    port_eq hss h1 ({3, 7} ∪ {0, 1}) {0, 1, 3} 0 0, port_eq hss h1 ({0, 1} ∪ {3, 7}) {0, 1, 3} 0 0,
    port_eq hss h1 ({4, 5} ∪ {0, 1}) {0, 1, 4, 5} 0 0,
    port_eq hss h1 ({0, 1} ∪ {4, 5}) {0, 1, 4, 5} 0 0,
    port_eq hss h1 ({3, 7} ∪ {2, 6}) {2, 3, 6} 0 0,
    port_eq hss h1 ({4, 5} ∪ {2, 6}) {2, 4, 5, 6} 0 0,
    port_eq hss h1 ({0, 1} ∪ {2, 6}) {0, 1, 2, 6} 0 0,
    port_eq hss h1 ({3, 7} ∪ {4, 5}) {3, 4, 5} 0 0, port_eq hss h1 ({4, 5} ∪ {3, 7}) {3, 4, 5} 0 0,
    port_eq hss h1 {3, 7} {3} 1 1] at hmc
  linarith [hpm.empty_eq,
    port_gap_le hss h1 {0, 1, 4, 5} {0, 1, 3, 4, 5},
    port_gap_le hss h1 {2, 4, 5, 6} {2, 3, 4, 5, 6},
    port_gap_le hss h1 {4, 5, 6} {0, 4, 5, 6},
    port_gap_le hss h1 {0, 2, 6} {0, 1, 2, 6},
    port_gap_le hss h1 {1, 2, 6} {0, 1, 2, 6},
    hpm.mono (by decide : ({0, 4, 5} : Finset (Fin 8)) ⊆ {0, 1, 4, 5}),
    submod_of_eq hpm {0, 4, 5} {4, 5, 6} {0, 4, 5, 6} {4, 5},
    submod_of_eq hpm {0, 2, 6} {1, 2, 6} {0, 1, 2, 6} {2, 6},
    submod_of_eq hpm {3} {0, 1} {0, 1, 3} ∅, submod_of_eq hpm {3} {4, 5} {3, 4, 5} ∅,
    submod_of_eq hpm {3} {2, 6} {2, 3, 6} ∅, submod_of_eq hpm {0} {1} {0, 1} ∅]

/-- **Metcalf–Burton (`'11`) Lower Bound on Vámos Port `V_6`:**
Every almost-entropic secret-sharing realization `h ∈ AlmostEntropicCone 8` of the middle-element
Vámos port `vamosV6Access` satisfies `19 / 17 ≤ shareRatio` and `infoRate ≤ 17 / 19`
([MetcalfBurton2011], `arXiv:0809.3010v1`, Section 6, Theorem 9, p. 8, and Section 7, p. 10),
strictly improving the `10 / 9` (`infoRate ≤ 9 / 10`) bound of [BeimelLivnePadro2008] (consulted
via [MetcalfBurton2011], Abstract & Section 6, pp. 1–2, 8). -/
theorem vamosV6_shareRatio_ge {h : Finset (Fin 8) → ℝ} (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV6Access h) :
    (19 : ℝ) / 17 ≤ shareRatio (by decide : 0 < 7) h ∧
      infoRate (by decide : 0 < 7) h ≤ 17 / 19 := by
  obtain ⟨hss', h1, _, _, hle, halm_fn⟩ := normalize_secretSharing (by decide : 0 < 7) hss
  have hcore := v6_core_bound (halm_fn halm) hss' h1 (hle 0) (hle 1) (hle 3)
  simpa [inv_div] using shareRatio_ge_and_infoRate_le (hn := by decide) hss (r := 19 / 17)
    (by norm_num) (by linarith)

end VamosV6Bound

/-! ## Section 4: Vámos End-Element Port `V_1` (`9/8` via Automorphism-Averaged Zhang–Yeung) -/

section VamosV1Bound

private def v1AutFun (g : Fin 16) (x : Fin 8) : Fin 8 :=
  let s01 := (g.val / 8) % 2 == 1
  let s23 := (g.val / 4) % 2 == 1
  let s45 := (g.val / 2) % 2 == 1
  let smid := g.val % 2 == 1
  let y : Fin 8 :=
    match x.val with
    | 0 => if s01 then 1 else 0
    | 1 => if s01 then 0 else 1
    | 2 => if s23 then 3 else 2
    | 3 => if s23 then 2 else 3
    | 4 => if s45 then 5 else 4
    | 5 => if s45 then 4 else 5
    | 6 => 6
    | _ => 7
  if smid then
    match y.val with
    | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | _ => y
  else y

private def v1AutComp (a b : Fin 16) : Fin 16 :=
  let s01 := ((a.val / 8) % 2 + (b.val / 8) % 2) % 2
  let b_mid := b.val % 2
  let a23 := (a.val / 4) % 2
  let a45 := (a.val / 2) % 2
  let b23 := (b.val / 4) % 2
  let b45 := (b.val / 2) % 2
  let c23 := if b_mid = 1 then (a45 + b23) % 2 else (a23 + b23) % 2
  let c45 := if b_mid = 1 then (a23 + b45) % 2 else (a45 + b45) % 2
  let cmid := (a.val % 2 + b_mid) % 2
  ⟨s01 * 8 + c23 * 4 + c45 * 2 + cmid, by
    have h1 : s01 < 2 := Nat.mod_lt _ (by omega)
    have h2 : c23 < 2 := by
      dsimp only [c23]
      split_ifs <;> exact Nat.mod_lt _ (by omega)
    have h3 : c45 < 2 := by
      dsimp only [c45]
      split_ifs <;> exact Nat.mod_lt _ (by omega)
    have h4 : cmid < 2 := Nat.mod_lt _ (by omega)
    omega⟩

private structure V1AutSpec : Prop where
  fix7 : ∀ g : Fin 16, v1AutFun g (secretIdx 7) = secretIdx 7
  comp : ∀ a b : Fin 16, ∀ x : Fin 8, v1AutFun a (v1AutFun b x) = v1AutFun (v1AutComp a b) x
  surj : ∀ b c : Fin 16, ∃ a : Fin 16, v1AutComp a b = c
  inj : ∀ g : Fin 16, ∀ x y : Fin 8, v1AutFun g x = v1AutFun g y → x = y

private theorem v1Aut_spec : V1AutSpec := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private noncomputable def v1AutPerm (g : Fin 16) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective (v1AutFun g)
    ⟨v1Aut_spec.inj g, Finite.injective_iff_surjective.mp (v1Aut_spec.inj g)⟩

private theorem v1Aut_circuit4_closed (g : Fin 16) (B : Finset (Fin 8))
    (hB : IsVamosCircuit4 B) : IsVamosCircuit4 (B.image (v1AutPerm g)) := by
  change IsVamosCircuit4 (B.image (v1AutFun g))
  rcases hB with rfl | rfl | rfl | rfl | rfl <;> (fin_cases g <;> decide)

private noncomputable def avgV1 (h : Finset (Fin 8) → ℝ) : Finset (Fin 8) → ℝ :=
  fun S => (1 / 16 : ℝ) * ∑ g : Fin 16, h (S.image (v1AutFun g))

variable {h : Finset (Fin 8) → ℝ}

private theorem avgV1_mem_almostEntropic (halm : h ∈ AlmostEntropicCone 8) :
    avgV1 h ∈ AlmostEntropicCone 8 :=
  almostEntropicCone_smul_mem (by norm_num : (0 : ℝ) ≤ 1 / 16) <| by
    suffices ∀ G : Finset (Fin 16),
        (fun S => ∑ g ∈ G, h (S.image (v1AutFun g))) ∈ AlmostEntropicCone 8 from this Finset.univ
    intro G
    induction G using Finset.induction_on with
    | empty =>
        convert almostEntropicCone_zero_mem 8 using 1
        exact funext fun _ => Finset.sum_empty
    | @insert a s ha ih =>
        convert almostEntropicCone_add_mem (almostEntropicCone_perm_mem (v1AutPerm a) halm) ih
          using 1
        exact funext fun _ => Finset.sum_insert ha

private theorem avgV1_perm_inv (h : Finset (Fin 8) → ℝ) (b : Fin 16) (S : Finset (Fin 8)) :
    avgV1 h (S.image (v1AutFun b)) = avgV1 h S := by
  unfold avgV1
  congr 1
  let e : Fin 16 ≃ Fin 16 := Equiv.ofBijective (fun a => v1AutComp a b)
    ⟨Finite.injective_iff_surjective.mpr (v1Aut_spec.surj b), v1Aut_spec.surj b⟩
  rw [← Equiv.sum_comp e (fun c => h (S.image (v1AutFun c)))]
  refine Finset.sum_congr rfl fun a _ => congrArg h ?_
  rw [Finset.image_image]
  exact Finset.image_congr fun x _ => v1Aut_spec.comp a b x

private theorem avgV1_isSecretSharing
    (hss : IsSecretSharingPolymatroid vamosV1Access h) (h1 : h {secretIdx 7} = 1)
    {σ : ℝ} (hσ : ∀ i : Fin 7, h {i.castSucc} ≤ σ) :
    IsSecretSharingPolymatroid vamosV1Access (avgV1 h) ∧
      avgV1 h {secretIdx 7} = 1 ∧
      ∀ i : Fin 7, avgV1 h {i.castSucc} ≤ σ := by
  have hg (g : Fin 16) :
      IsSecretSharingPolymatroid vamosV1Access (fun S => h (S.image (v1AutFun g))) :=
    port_comp_perm hss (v1AutPerm g) (v1Aut_spec.fix7 g) fun S => by
      simpa using perm_preserves_vamosRank _ (v1Aut_circuit4_closed g) S
  have hs1 : avgV1 h {secretIdx 7} = 1 := by simp [avgV1, v1Aut_spec.fix7, h1]
  refine ⟨⟨⟨by simp [avgV1, hss.isPolymatroid.empty_eq],
      fun hST => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun g _ => (hg g).isPolymatroid.mono hST) (by norm_num),
      fun S T => by
        have hsum :=
          Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (hg g).isPolymatroid.submod S T
        simp only [avgV1, Finset.sum_add_distrib] at hsum ⊢
        linarith⟩,
      hs1 ▸ zero_lt_one,
      fun X hX => by simp only [avgV1, (hg _).reconstruct X hX],
      fun X hX => by
        rw [hs1]
        simp only [avgV1, (hg _).secrecy X hX, Finset.sum_add_distrib, Finset.image_singleton,
          v1Aut_spec.fix7, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring⟩,
    hs1, fun i => ?_⟩
  have hle :
      ∑ g : Fin 16, h (({i.castSucc} : Finset (Fin 8)).image (v1AutFun g)) ≤ ∑ _ : Fin 16, σ :=
    Finset.sum_le_sum fun g _ =>
      (maxShare_image_perm_eq (v1AutPerm g) (v1Aut_spec.fix7 g) h ▸
        single_le_maxShare (by decide : 0 < 7) (fun S => h (S.image (v1AutPerm g))) i).trans
        ((maxShare_le_iff _ _).mpr hσ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hle
  unfold avgV1
  linarith

private theorem v1_canon (hbss : IsSecretSharingPolymatroid vamosV1Access (avgV1 h))
    (hb1 : avgV1 h {secretIdx 7} = 1) (S T : Finset (Fin 8))
    (horb : ∃ g : Fin 16, (S.erase (secretIdx 7)).image (v1AutFun g) = T := by decide) :
    avgV1 h S = avgV1 h T + (portDelta 1 S : ℝ) := by
  obtain ⟨g, hg⟩ := horb
  rw [port_erase7_eq hbss hb1 S, ← hg, avgV1_perm_inv]

private theorem v1_canon_eq (hbss : IsSecretSharingPolymatroid vamosV1Access (avgV1 h))
    (hb1 : avgV1 h {secretIdx 7} = 1) (S T : Finset (Fin 8)) (c : ℝ) (d : ℤ)
    (horb : ∃ g : Fin 16, (S.erase (secretIdx 7)).image (v1AutFun g) = T := by decide)
    (hd : portDelta 1 S = d := by decide) (hc : (d : ℝ) = c := by norm_num) :
    avgV1 h S = avgV1 h T + c := by
  rw [v1_canon hbss hb1 S T horb, hd, hc]

private theorem v1_submod (hbss : IsSecretSharingPolymatroid vamosV1Access (avgV1 h))
    (hb1 : avgV1 h {secretIdx 7} = 1) (A B U' I' A' B' : Finset (Fin 8)) (d : ℤ) (c : ℝ)
    (hU : ∃ g : Fin 16, ((A ∪ B).erase (secretIdx 7)).image (v1AutFun g) = U' := by decide)
    (hI : ∃ g : Fin 16, ((A ∩ B).erase (secretIdx 7)).image (v1AutFun g) = I' := by decide)
    (hA : ∃ g : Fin 16, (A.erase (secretIdx 7)).image (v1AutFun g) = A' := by decide)
    (hB : ∃ g : Fin 16, (B.erase (secretIdx 7)).image (v1AutFun g) = B' := by decide)
    (hd : portDelta 1 (A ∪ B) + portDelta 1 (A ∩ B) - portDelta 1 A - portDelta 1 B = d :=
      by decide)
    (hc : (d : ℝ) = c := by norm_num) :
    avgV1 h U' + avgV1 h I' + c ≤ avgV1 h A' + avgV1 h B' := by
  have hsm := hbss.isPolymatroid.submod A B
  rw [v1_canon hbss hb1 (A ∪ B) U' hU, v1_canon hbss hb1 (A ∩ B) I' hI,
    v1_canon hbss hb1 A A' hA, v1_canon hbss hb1 B B' hB] at hsm
  have : (portDelta 1 (A ∪ B) : ℝ) + portDelta 1 (A ∩ B) - portDelta 1 A - portDelta 1 B = c :=
    hc ▸ by exact_mod_cast hd
  linarith

private theorem v1_avg_zy_reduced
    (halm : avgV1 h ∈ AlmostEntropicCone 8)
    (hbss : IsSecretSharingPolymatroid vamosV1Access (avgV1 h)) (hb1 : avgV1 h {secretIdx 7} = 1) :
    (2 : ℝ) ≤ 6 * avgV1 h {2, 3, 6} - 4 * avgV1 h {2, 3, 4, 5, 6} - avgV1 h {6} +
      2 * avgV1 h {0, 1, 2, 3} - avgV1 h {0, 1, 2, 3, 4, 5} - avgV1 h {0, 1, 6} -
      4 * avgV1 h {2, 3} + 3 * avgV1 h {2, 3, 4, 5} := by
  have hzy := zhangYeung_ineq_almostEntropic halm {6, 7} {0, 1} {2, 3} {4, 5}
  unfold zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo at hzy
  rw [v1_canon_eq hbss hb1 ({2, 3} ∪ {4, 5} ∪ {6, 7}) {2, 3, 4, 5, 6} 0 0,
    v1_canon_eq hbss hb1 ({6, 7} ∪ {4, 5} ∪ {2, 3}) {2, 3, 4, 5, 6} 0 0,
    v1_canon_eq hbss hb1 ({6, 7} ∪ {2, 3} ∪ {4, 5}) {2, 3, 4, 5, 6} 0 0,
    v1_canon_eq hbss hb1 ({2, 3} ∪ {4, 5} ∪ {0, 1}) {0, 1, 2, 3, 4, 5} 0 0,
    v1_canon_eq hbss hb1 ({2, 3} ∪ {6, 7}) {2, 3, 6} 0 0,
    v1_canon_eq hbss hb1 ({6, 7} ∪ {2, 3}) {2, 3, 6} 0 0,
    v1_canon_eq hbss hb1 ({4, 5} ∪ {6, 7}) {2, 3, 6} 0 0,
    v1_canon_eq hbss hb1 ({6, 7} ∪ {4, 5}) {2, 3, 6} 0 0,
    v1_canon_eq hbss hb1 ({2, 3} ∪ {0, 1}) {0, 1, 2, 3} 0 0,
    v1_canon_eq hbss hb1 ({4, 5} ∪ {0, 1}) {0, 1, 2, 3} 0 0,
    v1_canon_eq hbss hb1 ({6, 7} ∪ {0, 1}) {0, 1, 6} 1 1,
    v1_canon_eq hbss hb1 ({2, 3} ∪ {4, 5}) {2, 3, 4, 5} 0 0,
    v1_canon_eq hbss hb1 ({4, 5} ∪ {2, 3}) {2, 3, 4, 5} 0 0,
    v1_canon_eq hbss hb1 {6, 7} {6} 1 1, v1_canon_eq hbss hb1 {4, 5} {2, 3} 0 0] at hzy
  linarith

private theorem v1_avg_small_chain
    (hbss : IsSecretSharingPolymatroid vamosV1Access (avgV1 h)) (hb1 : avgV1 h {secretIdx 7} = 1) :
    (0 : ℝ) ≤ 5 * avgV1 h {6} + 4 * avgV1 h {2} + avgV1 h {2, 6} + 4 * avgV1 h {2, 3} +
      avgV1 h {0, 1, 6} - 6 * avgV1 h {2, 3, 6} - avgV1 h {0, 1, 2, 6} := by
  linarith [hbss.isPolymatroid.empty_eq,
    v1_submod hbss hb1 {2} {0} {0, 2} ∅ {2} {0} 0 0,
    v1_submod hbss hb1 {1, 2} {0, 1} {0, 1, 2} {0} {0, 2} {0, 1} 0 0,
    v1_submod hbss hb1 {0, 1, 6} {0, 1, 2} {0, 1, 2, 6} {0, 1} {0, 1, 6} {0, 1, 2} 0 0,
    v1_submod hbss hb1 {3, 6} {2, 3} {2, 3, 6} {2} {2, 6} {2, 3} 0 0,
    v1_submod hbss hb1 {2} {3} {2, 3} ∅ {2} {2} 0 0,
    v1_submod hbss hb1 {6} {2} {2, 6} ∅ {6} {2} 0 0]

private theorem v1_avg_mid_chain
    (hbss : IsSecretSharingPolymatroid vamosV1Access (avgV1 h)) (hb1 : avgV1 h {secretIdx 7} = 1) :
    (2 : ℝ) ≤ avgV1 h {0, 1, 2, 6} - avgV1 h {2, 6} - avgV1 h {0, 1, 2, 3, 6} +
      avgV1 h {2, 3, 4, 5, 6} + 2 * avgV1 h {0, 2, 3, 4, 6} -
      2 * avgV1 h {0, 2, 3, 4, 5, 6} := by
  linarith [
    v1_submod hbss hb1 {2, 4, 6} {0, 4, 6} {0, 2, 4, 6} {2, 6} {2, 4, 6} {0, 2, 6} 0 0,
    v1_submod hbss hb1 {1, 2, 3, 6, 7} {0, 1, 3, 6, 7} {0, 1, 2, 3, 6} {0, 2, 6}
      {0, 2, 3, 6} {0, 1, 2, 6} 1 1,
    v1_submod hbss hb1 {2, 3, 4, 5, 6} {0, 3, 4, 5, 6} {0, 2, 3, 4, 5, 6} {2, 3, 4, 6}
      {2, 3, 4, 5, 6} {0, 2, 3, 4, 6} 0 0,
    v1_submod hbss hb1 {2, 3, 4, 6, 7} {0, 3, 4, 6, 7} {0, 2, 3, 4, 6} {2, 4, 6}
      {2, 3, 4, 6} {0, 2, 4, 6} 1 1,
    v1_submod hbss hb1 {0, 2, 4, 5, 6} {0, 3, 4, 5, 6} {0, 2, 3, 4, 5, 6} {0, 2, 3, 6}
      {0, 2, 3, 4, 6} {0, 2, 3, 4, 6} 0 0]

private theorem v1_avg_top_chain
    (hbss : IsSecretSharingPolymatroid vamosV1Access (avgV1 h)) (hb1 : avgV1 h {secretIdx 7} = 1) :
    (5 : ℝ) ≤ 2 * avgV1 h {0, 2, 3, 4, 5, 6} - 2 * avgV1 h {0, 2, 3, 4, 6} +
      avgV1 h {0, 1, 2, 3, 6} - 2 * avgV1 h {0, 1, 2, 3} + avgV1 h {0, 1, 2, 3, 4, 5} +
      3 * avgV1 h {2, 3, 4, 5, 6} - 3 * avgV1 h {2, 3, 4, 5} := by
  linarith [
    v1_submod hbss hb1 {1, 2, 3, 4, 5, 6} {0, 1, 3, 4, 5, 6}
      {0, 1, 2, 3, 4, 5, 6} {0, 2, 3, 4, 6} {0, 2, 3, 4, 5, 6} {0, 1, 2, 3, 4, 6} 0 0,
    v1_submod hbss hb1 {0, 1, 4, 5, 6, 7} {0, 1, 2, 4, 5, 7}
      {0, 1, 2, 3, 4, 6} {0, 1, 2, 3} {0, 1, 2, 3, 6} {0, 1, 2, 3, 4} 1 1,
    v1_submod hbss hb1 {0, 1, 3, 4, 5, 6, 7} {0, 1, 2, 3, 4, 5, 7}
      {0, 1, 2, 3, 4, 5, 6} {0, 1, 2, 3, 4} {0, 1, 2, 3, 4, 6} {0, 1, 2, 3, 4, 5} 0 0,
    v1_submod hbss hb1 {2, 3, 4, 5, 6, 7} {0, 2, 3, 4, 5, 7}
      {0, 2, 3, 4, 5, 6} {2, 3, 4, 5} {2, 3, 4, 5, 6} {0, 2, 3, 4, 5} 1 1,
    v1_submod hbss hb1 {1, 2, 3, 4, 5, 6} {0, 1, 2, 3, 4, 5}
      {0, 1, 2, 3, 4, 5, 6} {0, 2, 3, 4, 5} {0, 2, 3, 4, 5, 6} {0, 1, 2, 3, 4, 5} 0 0,
    v1_submod hbss hb1 {0, 1, 2, 4, 5, 7} {0, 1, 3, 4, 5, 7}
      {0, 1, 2, 3, 4, 5} {0, 1, 2, 3} {0, 1, 2, 3, 4} {0, 1, 2, 3, 4} 1 1,
    hbss.isPolymatroid.mono
      (by decide : ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) ⊆ {0, 1, 2, 3, 4, 5, 6}),
    hbss.isPolymatroid.mono
      (by decide : ({0, 1, 2, 3, 4, 6} : Finset (Fin 8)) ⊆ {0, 1, 2, 3, 4, 5, 6})]

private theorem v1_averaged_9_8 (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV1Access h) (h1 : h {secretIdx 7} = 1)
    {σ : ℝ} (hσ : ∀ i : Fin 7, h {i.castSucc} ≤ σ) : (9 : ℝ) ≤ 8 * σ := by
  obtain ⟨hbss, hb1, hbσ⟩ := avgV1_isSecretSharing hss h1 hσ
  linarith [v1_avg_zy_reduced (avgV1_mem_almostEntropic halm) hbss hb1,
    v1_avg_small_chain hbss hb1, v1_avg_mid_chain hbss hb1,
    v1_avg_top_chain hbss hb1, show avgV1 h {2} ≤ σ from hbσ 2, show avgV1 h {6} ≤ σ from hbσ 6]

/-- **Lower Bound `9 / 8` on Vámos Port `V_1`:**
Every almost-entropic secret-sharing realization `h ∈ AlmostEntropicCone 8` of the end-element
Vámos port `vamosV1Access` satisfies `9 / 8 ≤ shareRatio` and `infoRate ≤ 8 / 9`, proved via a
16-automorphism-averaged Zhang–Yeung certificate. This strictly implies both the `21 / 19`
(`infoRate ≤ 19 / 21`) bound of [MetcalfBurton2011] (`arXiv:0809.3010v1`, Section 6,
Theorem 10, pp. 8–9, and Section 7, p. 10) and the `11 / 10` (`infoRate ≤ 10 / 11`) bound of
[BeimelLivnePadro2008] (consulted via [MetcalfBurton2011], Abstract & Section 6, pp. 1–2, 8). -/
theorem vamosV1_shareRatio_ge (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV1Access h) :
    (9 : ℝ) / 8 ≤ shareRatio (by decide : 0 < 7) h ∧
      infoRate (by decide : 0 < 7) h ≤ 8 / 9 := by
  obtain ⟨hss', h1, _, _, hle, halm_fn⟩ := normalize_secretSharing (by decide : 0 < 7) hss
  have h98 := v1_averaged_9_8 (halm_fn halm) hss' h1 hle
  simpa [inv_div] using shareRatio_ge_and_infoRate_le (hn := by decide) hss (r := 9 / 8)
    (by norm_num) (by linarith)

end VamosV1Bound

/-! ## Section 5: All-Ports Bound, Seymour Non-Ideality, and `AccessScheme` Corollaries -/

section AllPortsAndAccessScheme

private def vamosOrbitAut (e : Fin 8) : Equiv.Perm (Fin 8) :=
  match e.val with
  | 0 => Equiv.swap 0 7 * Equiv.swap 1 6
  | 1 => Equiv.swap 1 7 * Equiv.swap 0 6
  | 2 => 1
  | 3 => Equiv.swap 2 3
  | 4 => Equiv.swap 2 4 * Equiv.swap 3 5
  | 5 => Equiv.swap 2 5 * Equiv.swap 3 4
  | 6 => Equiv.swap 6 7
  | _ => 1

private theorem vamosOrbitAut_circuit4_closed (e : Fin 8) (B : Finset (Fin 8))
    (hB : IsVamosCircuit4 B) : IsVamosCircuit4 (B.image (vamosOrbitAut e)) := by
  rcases hB with rfl | rfl | rfl | rfl | rfl <;> (fin_cases e <;> decide)

private theorem transport_port_shareRatio {σ ρ : Equiv.Perm (Fin 8)} {h : Finset (Fin 8) → ℝ}
    (halm : h ∈ AlmostEntropicCone 8) (hss : IsSecretSharingPolymatroid (vamosPortAccess σ) h)
    (τ : Equiv.Perm (Fin 8)) (hτ : ∀ S : Finset (Fin 8), vamosRank (S.image τ) = vamosRank S)
    (h7 : τ (σ (secretIdx 7)) = ρ (secretIdx 7)) :
    ∃ h' : Finset (Fin 8) → ℝ,
      h' ∈ AlmostEntropicCone 8 ∧
      IsSecretSharingPolymatroid (vamosPortAccess ρ) h' ∧
      shareRatio (by decide : 0 < 7) h' = shareRatio (by decide : 0 < 7) h := by
  let φ : Equiv.Perm (Fin 8) := σ.symm * τ.symm * ρ
  have hφ7 : φ (secretIdx 7) = secretIdx 7 := by simp [φ, ← h7]
  have hrank (S : Finset (Fin 8)) : vamosRank ((S.image φ).image σ) = vamosRank (S.image ρ) := by
    rw [← hτ ((S.image φ).image σ), Finset.image_image, Finset.image_image]
    exact congrArg vamosRank (Finset.image_congr fun x _ => by simp [φ])
  refine ⟨fun S => h (S.image φ), almostEntropicCone_perm_mem φ halm,
    port_comp_perm hss φ hφ7 hrank, ?_⟩
  simp only [shareRatio, maxShare_image_perm_eq φ hφ7 h, Finset.image_singleton, hφ7]

/-- **Uniform All-Ports Bound on `V_8`:**
For *every* port `vamosPortAccess σ` of the Vámos matroid `V_8` (covering all 8 dealer choices
via orbit reduction under `Aut(V_8)` to `V_1` and `V_6`) and every almost-entropic realization
`h ∈ AlmostEntropicCone 8`, `19 / 17 ≤ shareRatio` and `infoRate ≤ 17 / 19`. -/
theorem vamosPortAccess_shareRatio_ge (σ : Equiv.Perm (Fin 8)) {h : Finset (Fin 8) → ℝ}
    (halm : h ∈ AlmostEntropicCone 8) (hss : IsSecretSharingPolymatroid (vamosPortAccess σ) h) :
    (19 : ℝ) / 17 ≤ shareRatio (by decide : 0 < 7) h ∧
      infoRate (by decide : 0 < 7) h ≤ 17 / 19 := by
  have hτ := perm_preserves_vamosRank _ (vamosOrbitAut_circuit4_closed (σ (secretIdx 7)))
  have horb : vamosOrbitAut (σ (secretIdx 7)) (σ (secretIdx 7)) =
      (1 : Equiv.Perm (Fin 8)) (secretIdx 7) ∨
      vamosOrbitAut (σ (secretIdx 7)) (σ (secretIdx 7)) =
        (Equiv.swap (2 : Fin 8) 7) (secretIdx 7) := by
    generalize σ (secretIdx 7) = e
    fin_cases e <;> decide
  have hsr : (19 : ℝ) / 17 ≤ shareRatio (by decide : 0 < 7) h := by
    rcases horb with hV1 | hV6
    · obtain ⟨_, halm', hss', hsr'⟩ := transport_port_shareRatio halm hss _ hτ hV1
      linarith [(vamosV1_shareRatio_ge halm' hss').1]
    · obtain ⟨_, halm', hss', hsr'⟩ := transport_port_shareRatio halm hss _ hτ hV6
      linarith [(vamosV6_shareRatio_ge halm' hss').1]
  simpa [inv_div] using shareRatio_ge_and_infoRate_le (hn := by decide) hss (r := 19 / 17)
    (by norm_num) hsr

/-- **Seymour (`'92`) Non-Ideality of the Vámos Matroid:**
No port `vamosPortAccess σ` of the Vámos matroid `V_8` admits an ideal (`shareRatio = 1`)
almost-entropic secret-sharing realization (`h ∈ AlmostEntropicCone 8`), even though every port
is polymatroidally (`κ`-) ideal (`vamosPortAccess_isIdeal_rankVec`) ([Seymour1992]). -/
theorem vamosPortAccess_not_ideal_almostEntropic (σ : Equiv.Perm (Fin 8))
    {h : Finset (Fin 8) → ℝ} (halm : h ∈ AlmostEntropicCone 8) :
    ¬ IsIdealSecretSharing (by decide : 0 < 7) (vamosPortAccess σ) h := fun ⟨hss, hsr⟩ => by
  linarith [(vamosPortAccess_shareRatio_ge σ halm hss).1]

variable {Secret : Type u} {Key : Type v} {Share : Fin 7 → Type u}
  [Finite Secret] [∀ i, Fintype (Share i)]

private theorem AccessScheme.exists_large_share_of_ratio_bound {Γ : AccessStructure (Fin 7)}
    {r : ℝ} (hbound : ∀ h ∈ AlmostEntropicCone 8, IsSecretSharingPolymatroid Γ h →
      r ≤ shareRatio (by decide : 0 < 7) h)
    (scheme : AccessScheme Secret Key (Fin 7) Share) (hacc : scheme.access = Γ)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {secretDist : PMF Secret} (hpos : 0 < entropy secretDist) :
    ∃ i : Fin 7, r * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i)) := by
  have hratio := hbound _ (subset_closure (scheme.entVec_mem_entropicRegion P secretDist))
    (hacc ▸ scheme.entVec_isSecretSharingPolymatroid hP hpos)
  rw [shareRatio, scheme.entVec_secret, le_div_iff₀ hpos] at hratio
  obtain ⟨i, hi⟩ := exists_eq_maxShare (by decide : 0 < 7) (scheme.entVec P secretDist)
  exact ⟨i, hratio.trans (hi ▸ scheme.entVec_share_le_log_card P secretDist i)⟩

/-- Concrete `AccessScheme` corollary for every Vámos matroid port `vamosPortAccess σ`
(including `vamosV6Access = vamosPortAccess (Equiv.swap 2 7)`): every finite-alphabet
secret-sharing scheme realizing `vamosPortAccess σ` with a positive-entropy secret prior assigns
some participant a share alphabet satisfying
`(19 / 17) * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i))` ([MetcalfBurton2011],
`arXiv:0809.3010v1`, Section 6, Theorem 9, p. 8, and Section 7, p. 10). -/
theorem AccessScheme.vamosPortAccess_exists_large_share (σ : Equiv.Perm (Fin 8))
    (scheme : AccessScheme Secret Key (Fin 7) Share)
    (hacc : scheme.access = vamosPortAccess σ)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {secretDist : PMF Secret} (hpos : 0 < entropy secretDist) :
    ∃ i : Fin 7, (19 : ℝ) / 17 * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i)) :=
  scheme.exists_large_share_of_ratio_bound
    (fun _ halm hss => (vamosPortAccess_shareRatio_ge σ halm hss).1) hacc hP hpos

/-- Concrete `AccessScheme` corollary for the end Vámos port `vamosV1Access`: every
finite-alphabet secret-sharing scheme realizing `V_1` with a positive-entropy secret prior
assigns some participant a share alphabet satisfying
`(9 / 8) * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i))`. -/
theorem AccessScheme.vamosV1_exists_large_share
    (scheme : AccessScheme Secret Key (Fin 7) Share)
    (hacc : scheme.access = vamosV1Access)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {secretDist : PMF Secret} (hpos : 0 < entropy secretDist) :
    ∃ i : Fin 7, (9 : ℝ) / 8 * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i)) :=
  scheme.exists_large_share_of_ratio_bound (fun _ halm hss => (vamosV1_shareRatio_ge halm hss).1)
    hacc hP hpos

end AllPortsAndAccessScheme

end Cslib.Crypto.Protocols.SecretSharing
