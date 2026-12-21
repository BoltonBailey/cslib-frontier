/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Optimization.FirstOrder.FrankWolfe
public import CslibFrontier.Algorithms.Optimization.FirstOrder.NesterovAGD
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.VamosLowerBounds
import Mathlib.FieldTheory.Finite.Basic

set_option linter.privateModule false

/-!
# Hypothesis-Tightness Counterexamples: Secret Sharing and First-Order Optimization (Wave 4)

Kernel-checked necessity counterexamples showing that dropping individual structural hypotheses
(while retaining all remaining hypotheses) breaks the conclusions of flagship theorems in:

1. `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/InformationBounds.lean`
   (`csirmaz_shareRatio_lower_bound`, `AccessScheme.csirmaz_exists_large_share`)
2. `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/VamosLowerBounds.lean`
   (`vamosPortAccess_shareRatio_ge`, `AccessScheme.vamosPortAccess_exists_large_share`,
   `AccessScheme.vamosV1_exists_large_share`)
3. `CslibFrontier/Algorithms/Optimization/FirstOrder/{SmoothConvex,NesterovAGD,FrankWolfe}.lean`
   (`IsLSmoothOn.cocoercive_value_le`, `gdIterate_convergence_le`,
   `gdIterate_strongConvex_rate_of_step`, `nesterovAGD_convergence_le`,
   `fw_convergence_le_of_isLSmoothOn`)

Witnesses already covered in `CslibFrontierTests/Crypto/SecretSharingInformationBounds.lean`
(`vamosRankVec` failing `AlmostEntropicCone 8` for Seymour non-ideality) and
`CslibFrontierTests/Algorithms/Optimization/FirstOrder.lean` (`L * η ≤ 2` step-size overshoot in
`gdIterate_step_le`) are intentionally omitted here to avoid duplication.
-/

public section

namespace CslibFrontierTests.HypothesisTightness

open Set
open scoped RealInnerProductSpace
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF
open Cslib.Algorithms.Optimization.FirstOrder

/-! ### 1. Csirmaz Secret-Sharing Lower Bounds (`InformationBounds`) -/

private theorem shareRatio_not_ge {n : ℕ} (hn : 0 < n) {h : Finset (Fin (n + 1)) → ℝ}
    {B c : ℝ} (hsec : h {secretIdx n} = 1) (hB : ∀ i : Fin n, h {i.castSucc} ≤ B)
    (hc : B < c) : ¬ (c ≤ shareRatio hn h) := by
  have hmax : maxShare hn h ≤ B := (maxShare_le_iff hn h).mpr hB
  unfold shareRatio
  rw [hsec, div_one]
  linarith

private theorem liftPart_ne_empty {n : ℕ} {X : Finset (Fin n)} (hX : X ≠ ∅) :
    liftPart X ≠ ∅ := fun h0 => by
  have hproj : projPart (∅ : Finset (Fin (n + 1))) = ∅ := by simp [projPart]
  exact hX (by simpa [h0, hproj] using (projPart_liftPart X).symm)

private theorem bool_uniform_entropy : entropy (uniformOfFintype Bool) = 1 := by
  rw [entropy_uniform, Fintype.card_bool]
  norm_num [Real.logb_self_eq_one]

private theorem logb_two_card_bool : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
  rw [Fintype.card_bool]
  norm_num [Real.logb_self_eq_one]

/-- Direct-copy `Bool` sharing scheme over any monotone access structure whose empty coalition is
unauthorized, parameterized by the admitted source class `S`. -/
private def directBoolScheme {n : ℕ} (Γ : AccessStructure (Fin n)) (S : SourceClass Unit)
    (hempty : ¬ Γ.authorized ∅)
    (hpriv : ∀ P ∈ S, ∀ (s : Finset (Fin n)), ¬ Γ.authorized s →
      ∀ b₀ b₁ : Bool,
        AccessStructure.viewDistOf P (fun _ (b : Bool) (_ : Fin n) => b) s b₀ =
          AccessStructure.viewDistOf P (fun _ (b : Bool) (_ : Fin n) => b) s b₁) :
    AccessScheme Bool Unit (Fin n) (fun _ => Bool) where
  access := Γ
  sources := S
  share _ b _ := b
  reconstruct s v := if h : s.Nonempty then v ⟨s.min' h, s.min'_mem h⟩ else false
  correct _ b s hs := by
    have hne : s.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 => hempty (h0 ▸ hs)
    simp only [hne, ↓reduceDIte]
  view_indist := hpriv

private theorem directBool_drop_source {n : ℕ} (acc : AccessStructure (Fin n))
    (hne : ¬ acc.authorized ∅) {c : ℝ} (hc : 1 < c) :
    ∃ (scheme : AccessScheme Bool Unit (Fin n) (fun _ => Bool))
      (P : PMF Unit) (secretDist : PMF Bool),
      scheme.access = acc ∧
      P ∉ scheme.sources ∧
      0 < entropy secretDist ∧
      ¬ (∃ _ : Fin n, c * entropy secretDist ≤ Real.logb 2 (Fintype.card Bool)) := by
  let scheme := directBoolScheme acc ∅ hne (fun _ hP => absurd hP (Set.notMem_empty _))
  have hfail : ¬ (∃ _ : Fin n, c * entropy (uniformOfFintype Bool) ≤
      Real.logb 2 (Fintype.card Bool)) := by
    rintro ⟨_, hi⟩
    rw [bool_uniform_entropy, logb_two_card_bool] at hi
    linarith
  exact ⟨scheme, PMF.pure (), uniformOfFintype Bool, rfl, Set.notMem_empty _,
    bool_uniform_entropy ▸ zero_lt_one, hfail⟩

private theorem threshold_one_not_auth_empty (n : ℕ) :
    ¬ (AccessStructure.threshold (Fin n) 1).authorized ∅ := by
  simp only [AccessStructure.threshold_authorized_iff, Finset.card_empty]
  omega

private theorem threshold_one_view_indist (n : ℕ) :
    ∀ P ∈ ({PMF.pure ()} : SourceClass Unit), ∀ (s : Finset (Fin n)),
      ¬ (AccessStructure.threshold (Fin n) 1).authorized s →
      ∀ b₀ b₁ : Bool,
        AccessStructure.viewDistOf P (fun _ (b : Bool) (_ : Fin n) => b) s b₀ =
          AccessStructure.viewDistOf P (fun _ (b : Bool) (_ : Fin n) => b) s b₁ := by
  intro P _ s hs b₀ b₁
  simp only [AccessStructure.threshold_authorized_iff, not_le, Nat.lt_one_iff,
    Finset.card_eq_zero] at hs
  subst hs
  unfold AccessStructure.viewDistOf
  congr 1
  funext _ i
  exact absurd i.property (Finset.notMem_empty _)

/-- Necessity of `hss.isPolymatroid` in `csirmaz_shareRatio_lower_bound` (at `d = 2`, `n = 6`):
a non-polymatroid set function satisfies positive secret entropy, exact reconstruction, and exact
secrecy for `csirmazAccess 2` yet achieves `shareRatio = 1 / 2 < 3 / 2`. -/
theorem csirmaz_shareRatio_drop_isPolymatroid :
    ∃ h : Finset (Fin 7) → ℝ,
      ¬ IsPolymatroid h ∧
      0 < h {secretIdx 6} ∧
      (∀ X : Finset (Fin 6), (csirmazAccess 2).authorized X →
        h (liftPart X ∪ {secretIdx 6}) = h (liftPart X)) ∧
      (∀ X : Finset (Fin 6), ¬ (csirmazAccess 2).authorized X →
        h (liftPart X ∪ {secretIdx 6}) = h (liftPart X) + h {secretIdx 6}) ∧
      ¬ (((2 ^ 2 - 1 : ℕ) : ℝ) / (2 : ℝ) ≤
        shareRatio (Nat.add_pos_right 2 (Nat.two_pow_pos 2)) h) := by
  classical
  let h : Finset (Fin 7) → ℝ := fun S =>
    let base : ℝ := if projPart S = ∅ then 0 else 1 / 2
    if secretIdx 6 ∈ S then
      if (csirmazAccess 2).authorized (projPart S) then base else base + 1
    else base
  have hsec : h {secretIdx 6} = 1 := by
    have hp : projPart ({secretIdx 6} : Finset (Fin 7)) = ∅ := by decide
    have hna : ¬ (csirmazAccess 2).authorized ∅ := (csirmazAccess_isNontrivial 2).1
    simp only [h, Finset.mem_singleton_self, ↓reduceIte, hp, hna, zero_add]
  have hrec : ∀ X : Finset (Fin 6), (csirmazAccess 2).authorized X →
      h (liftPart X ∪ {secretIdx 6}) = h (liftPart X) := fun X hX => by
    have hproj : projPart (liftPart X ∪ {secretIdx 6}) = X := projPart_liftPart_union_secret X
    simp only [h, Finset.mem_union, Finset.mem_singleton_self, or_true, ↓reduceIte,
      secretIdx_notMem_liftPart, hproj, projPart_liftPart, hX]
  have hpriv : ∀ X : Finset (Fin 6), ¬ (csirmazAccess 2).authorized X →
      h (liftPart X ∪ {secretIdx 6}) = h (liftPart X) + h {secretIdx 6} := fun X hX => by
    have hproj : projPart (liftPart X ∪ {secretIdx 6}) = X := projPart_liftPart_union_secret X
    rw [hsec]
    simp only [h, Finset.mem_union, Finset.mem_singleton_self, or_true, ↓reduceIte,
      secretIdx_notMem_liftPart, hproj, projPart_liftPart, hX]
  have hmax : maxShare (Nat.add_pos_right 2 (Nat.two_pow_pos 2)) h ≤ 1 / 2 := by
    rw [maxShare_le_iff]
    intro i
    have hne : secretIdx 6 ∉ ({i.castSucc} : Finset (Fin 7)) := by
      simp only [Finset.mem_singleton]
      exact (castSucc_ne_secretIdx i).symm
    simp only [h, hne, ↓reduceIte]
    split_ifs <;> norm_num
  have hfail : ¬ (((2 ^ 2 - 1 : ℕ) : ℝ) / (2 : ℝ) ≤
      shareRatio (Nat.add_pos_right 2 (Nat.two_pow_pos 2)) h) := by
    unfold shareRatio
    rw [hsec, div_one]
    norm_num
    linarith
  refine ⟨h, fun hpm => hfail (csirmaz_shareRatio_lower_bound (d := 2) (by decide)
    ⟨hpm, hsec ▸ zero_lt_one, hrec, hpriv⟩).1, hsec ▸ zero_lt_one, hrec, hpriv, hfail⟩

/-- Necessity of `hss.reconstruct` in `csirmaz_shareRatio_lower_bound` (at `d = 2`, `n = 6`):
the secret-only indicator `h S = [secretIdx 6 ∈ S]` is a Shannon polymatroid with positive secret
entropy and perfect secrecy, yet achieves `shareRatio = 0 < 3 / 2`. -/
theorem csirmaz_shareRatio_drop_reconstruct :
    ∃ h : Finset (Fin 7) → ℝ,
      IsPolymatroid h ∧
      0 < h {secretIdx 6} ∧
      ¬ (∀ X : Finset (Fin 6), (csirmazAccess 2).authorized X →
        h (liftPart X ∪ {secretIdx 6}) = h (liftPart X)) ∧
      (∀ X : Finset (Fin 6), ¬ (csirmazAccess 2).authorized X →
        h (liftPart X ∪ {secretIdx 6}) = h (liftPart X) + h {secretIdx 6}) ∧
      ¬ (((2 ^ 2 - 1 : ℕ) : ℝ) / (2 : ℝ) ≤
        shareRatio (Nat.add_pos_right 2 (Nat.two_pow_pos 2)) h) := by
  let h : Finset (Fin 7) → ℝ := fun S => if secretIdx 6 ∈ S then 1 else 0
  have hpm : IsPolymatroid h :=
    { empty_eq := by simp [h]
      mono := fun hST => by
        dsimp only [h]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hST h1) h2
        · norm_num
        · exact le_rfl
      submod := fun S T => by
        dsimp only [h]
        by_cases hS : secretIdx 6 ∈ S <;> by_cases hT : secretIdx 6 ∈ T <;> simp [hS, hT] }
  have hsec : h {secretIdx 6} = 1 := by simp [h]
  have hpriv : ∀ X : Finset (Fin 6), ¬ (csirmazAccess 2).authorized X →
      h (liftPart X ∪ {secretIdx 6}) = h (liftPart X) + h {secretIdx 6} := fun X _ => by
    simp [h, secretIdx_notMem_liftPart]
  have hfail := shareRatio_not_ge (Nat.add_pos_right 2 (Nat.two_pow_pos 2)) hsec
    (fun i => by simp [h, (castSucc_ne_secretIdx i).symm])
    (by norm_num : (0 : ℝ) < ((2 ^ 2 - 1 : ℕ) : ℝ) / 2)
  exact ⟨h, hpm, hsec ▸ zero_lt_one,
    fun hrec => hfail (csirmaz_shareRatio_lower_bound (d := 2) (by decide)
      ⟨hpm, hsec ▸ zero_lt_one, hrec, hpriv⟩).1,
    hpriv, hfail⟩

/-- Necessity of `hss.secrecy` in `csirmaz_shareRatio_lower_bound` (at `d = 2`, `n = 6`):
the nonempty-set indicator `h S = [S ≠ ∅]` is a Shannon polymatroid with positive secret entropy
and exact reconstruction on `csirmazAccess 2`, yet achieves `shareRatio = 1 < 3 / 2`. -/
theorem csirmaz_shareRatio_drop_secrecy :
    ∃ h : Finset (Fin 7) → ℝ,
      IsPolymatroid h ∧
      0 < h {secretIdx 6} ∧
      (∀ X : Finset (Fin 6), (csirmazAccess 2).authorized X →
        h (liftPart X ∪ {secretIdx 6}) = h (liftPart X)) ∧
      ¬ (∀ X : Finset (Fin 6), ¬ (csirmazAccess 2).authorized X →
        h (liftPart X ∪ {secretIdx 6}) = h (liftPart X) + h {secretIdx 6}) ∧
      ¬ (((2 ^ 2 - 1 : ℕ) : ℝ) / (2 : ℝ) ≤
        shareRatio (Nat.add_pos_right 2 (Nat.two_pow_pos 2)) h) := by
  let h : Finset (Fin 7) → ℝ := fun S => if S = ∅ then 0 else 1
  have hpm : IsPolymatroid h :=
    { empty_eq := by simp [h]
      mono := fun {S T} hST => by
        dsimp only [h]
        by_cases hS : S = ∅
        · simp only [hS, ↓reduceIte]
          split_ifs <;> norm_num
        · have hT : T ≠ ∅ := fun h0 => hS (Finset.subset_empty.mp (h0 ▸ hST))
          simp only [hS, hT, ↓reduceIte, le_rfl]
      submod := fun S T => by
        dsimp only [h]
        by_cases hS : S = ∅ <;> by_cases hT : T = ∅
        · simp [hS, hT]
        · simp [hS, hT]
        · simp [hS, hT]
        · have hne : S ∪ T ≠ ∅ := fun h0 => hS (Finset.union_eq_empty.mp h0).1
          simp only [hS, hT, hne, ↓reduceIte]
          split_ifs <;> norm_num }
  have hsec : h {secretIdx 6} = 1 := by simp [h]
  have hrec : ∀ X : Finset (Fin 6), (csirmazAccess 2).authorized X →
      h (liftPart X ∪ {secretIdx 6}) = h (liftPart X) := fun X hX => by
    simp [h, liftPart_ne_empty (fun h0 => (csirmazAccess_isNontrivial 2).1 (h0 ▸ hX))]
  have hfail := shareRatio_not_ge (Nat.add_pos_right 2 (Nat.two_pow_pos 2)) hsec
    (fun i => by simp [h]) (by norm_num : (1 : ℝ) < ((2 ^ 2 - 1 : ℕ) : ℝ) / 2)
  exact ⟨h, hpm, hsec ▸ zero_lt_one, hrec,
    fun hpriv => hfail (csirmaz_shareRatio_lower_bound (d := 2) (by decide)
      ⟨hpm, hsec ▸ zero_lt_one, hrec, hpriv⟩).1,
    hfail⟩

/-- Necessity of `hacc : scheme.access = csirmazAccess d` in
`AccessScheme.csirmaz_exists_large_share`
(at `d = 2`, `n = 6`): the 1-threshold direct-copy `Bool` scheme admits `PMF.pure ()` and a
1-bit uniform secret, yet every share has `log₂ |Share i| = 1 < 3 / 2`. -/
theorem csirmaz_exists_large_share_drop_access :
    ∃ (scheme : AccessScheme Bool Unit (Fin 6) (fun _ => Bool))
      (P : PMF Unit) (secretDist : PMF Bool),
      scheme.access ≠ csirmazAccess 2 ∧
      P ∈ scheme.sources ∧
      0 < entropy secretDist ∧
      ¬ (∃ _ : Fin 6, ((2 ^ 2 - 1 : ℕ) : ℝ) / (2 : ℝ) * entropy secretDist ≤
        Real.logb 2 (Fintype.card Bool)) := by
  let scheme := directBoolScheme (AccessStructure.threshold (Fin 6) 1) {PMF.pure ()}
    (threshold_one_not_auth_empty 6) (threshold_one_view_indist 6)
  have hfail : ¬ (∃ _ : Fin 6, ((2 ^ 2 - 1 : ℕ) : ℝ) / (2 : ℝ) *
      entropy (uniformOfFintype Bool) ≤ Real.logb 2 (Fintype.card Bool)) := by
    rintro ⟨_, hi⟩
    rw [bool_uniform_entropy, logb_two_card_bool] at hi
    norm_num at hi
  exact ⟨scheme, PMF.pure (), uniformOfFintype Bool,
    fun hacc => hfail (scheme.csirmaz_exists_large_share (d := 2) (by decide) hacc rfl
      (bool_uniform_entropy ▸ zero_lt_one)),
    rfl, bool_uniform_entropy ▸ zero_lt_one, hfail⟩

/-- Necessity of `hP : P ∈ scheme.sources` in `AccessScheme.csirmaz_exists_large_share`
(at `d = 2`, `n = 6`): copying the `Bool` secret to every party realizes `csirmazAccess 2` with
`sources = ∅`, so `P = PMF.pure () ∉ scheme.sources` violates the `3 / 2`-bit share lower bound. -/
theorem csirmaz_exists_large_share_drop_source :
    ∃ (scheme : AccessScheme Bool Unit (Fin 6) (fun _ => Bool))
      (P : PMF Unit) (secretDist : PMF Bool),
      scheme.access = csirmazAccess 2 ∧
      P ∉ scheme.sources ∧
      0 < entropy secretDist ∧
      ¬ (∃ _ : Fin 6, ((2 ^ 2 - 1 : ℕ) : ℝ) / (2 : ℝ) * entropy secretDist ≤
        Real.logb 2 (Fintype.card Bool)) := by
  exact directBool_drop_source (csirmazAccess 2) (csirmazAccess_isNontrivial 2).1 (by norm_num)

/-! ### 2. Vámos Matroid Secret-Sharing Lower Bounds (`VamosLowerBounds`) -/

/-- Necessity of `hss.reconstruct` in `vamosPortAccess_shareRatio_ge` (for `σ = 1`,
`vamosV1Access`):
the secret-only subspace-rank vector lies in `AlmostEntropicCone 8` and satisfies `IsPolymatroid`,
positive secret entropy, and secrecy, yet has `shareRatio = 0 < 19 / 17`. -/
theorem vamosPortAccess_shareRatio_drop_reconstruct :
    ∃ h : Finset (Fin 8) → ℝ,
      h ∈ AlmostEntropicCone 8 ∧
      IsPolymatroid h ∧
      0 < h {secretIdx 7} ∧
      ¬ (∀ X : Finset (Fin 7), (vamosPortAccess 1).authorized X →
        h (liftPart X ∪ {secretIdx 7}) = h (liftPart X)) ∧
      (∀ X : Finset (Fin 7), ¬ (vamosPortAccess 1).authorized X →
        h (liftPart X ∪ {secretIdx 7}) = h (liftPart X) + h {secretIdx 7}) ∧
      ¬ ((19 : ℝ) / 17 ≤ shareRatio (by decide : 0 < 7) h) := by
  let W : Fin 8 → Submodule (ZMod 2) (Fin 1 → ZMod 2) := fun k =>
    if k = secretIdx 7 then ⊤ else ⊥
  let h : Finset (Fin 8) → ℝ := subspaceRankVec W
  have heval : ∀ S : Finset (Fin 8), h S = if secretIdx 7 ∈ S then 1 else 0 := fun S => by
    unfold h subspaceRankVec
    by_cases hmem : secretIdx 7 ∈ S
    · simp only [hmem, ↓reduceIte]
      have htop : (⨆ k ∈ S, W k) = ⊤ := top_unique <|
        (by simp [W] : (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) ≤ W (secretIdx 7)).trans
          (le_biSup W hmem)
      rw [htop, finrank_top, Module.finrank_fin_fun]
      norm_num
    · simp only [hmem, ↓reduceIte]
      have hbot : (⨆ k ∈ S, W k) = ⊥ := eq_bot_iff.mpr <| iSup₂_le fun k hk => by
        have hne : k ≠ secretIdx 7 := fun e => hmem (e ▸ hk)
        simp [W, hne]
      rw [hbot, finrank_bot]
      norm_num
  have halm : h ∈ AlmostEntropicCone 8 :=
    subspaceRankCone_subset_almostEntropic
      (IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 1, W, rfl⟩)
  have hpm : IsPolymatroid h := subspaceRankVec_isPolymatroid W
  have hsec : h {secretIdx 7} = 1 := by simp [heval]
  have hpriv : ∀ X : Finset (Fin 7), ¬ (vamosPortAccess 1).authorized X →
      h (liftPart X ∪ {secretIdx 7}) = h (liftPart X) + h {secretIdx 7} := fun X _ => by
    simp [heval, secretIdx_notMem_liftPart]
  have hfail := shareRatio_not_ge (by decide : 0 < 7) hsec
    (fun i => by simp [heval, (castSucc_ne_secretIdx i).symm]) (by norm_num : (0 : ℝ) < 19 / 17)
  exact ⟨h, halm, hpm, hsec ▸ zero_lt_one,
    fun hrec => hfail (vamosPortAccess_shareRatio_ge 1 halm
      ⟨hpm, hsec ▸ zero_lt_one, hrec, hpriv⟩).1,
    hpriv, hfail⟩

/-- Necessity of `hss.secrecy` in `vamosPortAccess_shareRatio_ge` (for `σ = 1`, `vamosV1Access`):
the all-`⊤` 1-dimensional subspace-rank vector lies in `AlmostEntropicCone 8` and satisfies
`IsPolymatroid`, positive secret entropy, and exact reconstruction, yet has
`shareRatio = 1 < 19 / 17`. -/
theorem vamosPortAccess_shareRatio_drop_secrecy :
    ∃ h : Finset (Fin 8) → ℝ,
      h ∈ AlmostEntropicCone 8 ∧
      IsPolymatroid h ∧
      0 < h {secretIdx 7} ∧
      (∀ X : Finset (Fin 7), (vamosPortAccess 1).authorized X →
        h (liftPart X ∪ {secretIdx 7}) = h (liftPart X)) ∧
      ¬ (∀ X : Finset (Fin 7), ¬ (vamosPortAccess 1).authorized X →
        h (liftPart X ∪ {secretIdx 7}) = h (liftPart X) + h {secretIdx 7}) ∧
      ¬ ((19 : ℝ) / 17 ≤ shareRatio (by decide : 0 < 7) h) := by
  let W : Fin 8 → Submodule (ZMod 2) (Fin 1 → ZMod 2) := fun _ => ⊤
  let h : Finset (Fin 8) → ℝ := subspaceRankVec W
  have heval : ∀ S : Finset (Fin 8), h S = if S = ∅ then 0 else 1 := fun S => by
    unfold h subspaceRankVec
    by_cases hS : S = ∅
    · subst hS
      simp
    · simp only [hS, ↓reduceIte]
      obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.mp hS
      have htop : (⨆ i ∈ S, W i) = ⊤ := top_unique <|
        (le_rfl : (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) ≤ W k).trans (le_biSup W hk)
      rw [htop, finrank_top, Module.finrank_fin_fun]
      norm_num
  have halm : h ∈ AlmostEntropicCone 8 :=
    subspaceRankCone_subset_almostEntropic
      (IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 1, W, rfl⟩)
  have hpm : IsPolymatroid h := subspaceRankVec_isPolymatroid W
  have hsec : h {secretIdx 7} = 1 := by simp [heval]
  have hrec : ∀ X : Finset (Fin 7), (vamosPortAccess 1).authorized X →
      h (liftPart X ∪ {secretIdx 7}) = h (liftPart X) := fun X hX => by
    simp [heval, liftPart_ne_empty (fun h0 => (vamosPortAccess_isNontrivial 1).1 (h0 ▸ hX))]
  have hfail := shareRatio_not_ge (by decide : 0 < 7) hsec
    (fun i => by simp [heval]) (by norm_num : (1 : ℝ) < 19 / 17)
  exact ⟨h, halm, hpm, hsec ▸ zero_lt_one, hrec,
    fun hpriv => hfail (vamosPortAccess_shareRatio_ge 1 halm
      ⟨hpm, hsec ▸ zero_lt_one, hrec, hpriv⟩).1,
    hfail⟩

/-- Necessity of `hacc : scheme.access = vamosPortAccess σ` in
`AccessScheme.vamosPortAccess_exists_large_share` (for `σ = Equiv.swap 2 7`, `vamosV6Access`):
the 1-threshold direct-copy `Bool` scheme on `Fin 7` admits `PMF.pure ()` and a 1-bit uniform
secret, yet every share has `log₂ |Share i| = 1 < 19 / 17`. -/
theorem vamosPortAccess_exists_large_share_drop_access :
    ∃ (scheme : AccessScheme Bool Unit (Fin 7) (fun _ => Bool))
      (P : PMF Unit) (secretDist : PMF Bool),
      scheme.access ≠ vamosPortAccess (Equiv.swap 2 7) ∧
      P ∈ scheme.sources ∧
      0 < entropy secretDist ∧
      ¬ (∃ _ : Fin 7, (19 : ℝ) / 17 * entropy secretDist ≤ Real.logb 2 (Fintype.card Bool)) := by
  let scheme := directBoolScheme (AccessStructure.threshold (Fin 7) 1) {PMF.pure ()}
    (threshold_one_not_auth_empty 7) (threshold_one_view_indist 7)
  have hfail : ¬ (∃ _ : Fin 7, (19 : ℝ) / 17 * entropy (uniformOfFintype Bool) ≤
      Real.logb 2 (Fintype.card Bool)) := by
    rintro ⟨_, hi⟩
    rw [bool_uniform_entropy, logb_two_card_bool] at hi
    linarith
  exact ⟨scheme, PMF.pure (), uniformOfFintype Bool,
    fun hacc => hfail (scheme.vamosPortAccess_exists_large_share (Equiv.swap 2 7) hacc rfl
      (bool_uniform_entropy ▸ zero_lt_one)),
    rfl, bool_uniform_entropy ▸ zero_lt_one, hfail⟩

/-- Necessity of `hP : P ∈ scheme.sources` in `AccessScheme.vamosPortAccess_exists_large_share`
(for `σ = Equiv.swap 2 7`, `vamosV6Access`): a direct-copy `Bool` scheme realizing `vamosV6Access`
with `sources = ∅` violates the `19 / 17`-bit share bound at `P = PMF.pure ()`. -/
theorem vamosPortAccess_exists_large_share_drop_source :
    ∃ (scheme : AccessScheme Bool Unit (Fin 7) (fun _ => Bool))
      (P : PMF Unit) (secretDist : PMF Bool),
      scheme.access = vamosPortAccess (Equiv.swap 2 7) ∧
      P ∉ scheme.sources ∧
      0 < entropy secretDist ∧
      ¬ (∃ _ : Fin 7, (19 : ℝ) / 17 * entropy secretDist ≤ Real.logb 2 (Fintype.card Bool)) := by
  exact directBool_drop_source (vamosPortAccess (Equiv.swap 2 7))
    (vamosPortAccess_isNontrivial (Equiv.swap 2 7)).1 (by norm_num)

/-- Necessity of `hP : P ∈ scheme.sources` in `AccessScheme.vamosV1_exists_large_share`:
a direct-copy `Bool` scheme realizing `vamosV1Access` with `sources = ∅` violates the `9 / 8`-bit
share bound at `P = PMF.pure ()`. -/
theorem vamosV1_exists_large_share_drop_source :
    ∃ (scheme : AccessScheme Bool Unit (Fin 7) (fun _ => Bool))
      (P : PMF Unit) (secretDist : PMF Bool),
      scheme.access = vamosV1Access ∧
      P ∉ scheme.sources ∧
      0 < entropy secretDist ∧
      ¬ (∃ _ : Fin 7, (9 : ℝ) / 8 * entropy secretDist ≤ Real.logb 2 (Fintype.card Bool)) := by
  exact directBool_drop_source vamosV1Access (vamosPortAccess_isNontrivial 1).1 (by norm_num)

/-! ### 3. First-Order Optimization (`SmoothConvex`, `NesterovAGD`, `FrankWolfe`) -/

private theorem quad_half_smooth :
    IsLSmoothOn (Set.univ : Set ℝ) 1 (fun x : ℝ => x ^ 2 / 2) id := by
  intro x _ y _
  simp only [id_eq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith

private theorem quad_half_strongConvex :
    ∀ x y : ℝ, x ^ 2 / 2 + ⟪(id x : ℝ), y - x⟫ + 1 / 2 * ‖y - x‖ ^ 2 ≤ y ^ 2 / 2 := by
  intro x y
  simp only [id_eq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith

private theorem quad_half_convex :
    ∀ x y : ℝ, x ^ 2 / 2 + ⟪(id x : ℝ), y - x⟫ ≤ y ^ 2 / 2 := fun x y => by
  have h := quad_half_strongConvex x y
  nlinarith [sq_nonneg ‖y - x‖]

private theorem neg_quad_half_smooth :
    IsLSmoothOn (Set.univ : Set ℝ) 1 (fun x : ℝ => -(x ^ 2 / 2)) (fun x : ℝ => -x) := by
  intro x _ y _
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (y - x)]

private theorem two_sq_convex :
    ∀ x y : ℝ, 2 * x ^ 2 + ⟪(4 * x : ℝ), y - x⟫ ≤ 2 * y ^ 2 := by
  intro x y
  simp only [RCLike.inner_apply, conj_trivial]
  nlinarith [sq_nonneg (y - x)]

/-- Necessity of `hf : IsLSmoothOn Set.univ L f grad` in `IsLSmoothOn.cocoercive_value_le`:
for convex `f x = 2 * x ^ 2` (`grad x = 4 * x`) with `L = 1`, co-coercivity at `(0, 1)` fails
(`8 > 2`). -/
theorem firstOrder_cocoercive_drop_smooth :
    ∃ (L : ℝ) (f grad : ℝ → ℝ) (x y : ℝ),
      0 < L ∧
      ¬ IsLSmoothOn Set.univ L f grad ∧
      (∀ a b : ℝ, f a + ⟪grad a, b - a⟫ ≤ f b) ∧
      ¬ (f x + ⟪grad x, y - x⟫ + 1 / (2 * L) * ‖grad y - grad x‖ ^ 2 ≤ f y) := by
  have hfail : ¬ ((fun x : ℝ => 2 * x ^ 2) 0 + ⟪(4 * (0 : ℝ) : ℝ), (1 : ℝ) - 0⟫ +
      1 / (2 * (1 : ℝ)) * ‖(4 * (1 : ℝ) : ℝ) - 4 * 0‖ ^ 2 ≤ 2 * (1 : ℝ) ^ 2) := by
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    norm_num
  exact ⟨1, fun x => 2 * x ^ 2, fun x => 4 * x, 0, 1, zero_lt_one,
    fun hf => hfail (hf.cocoercive_value_le zero_lt_one two_sq_convex 0 1),
    two_sq_convex, hfail⟩

/-- Necessity of `hconv` in `IsLSmoothOn.cocoercive_value_le`:
for `1`-smooth concave `f x = -(x ^ 2 / 2)` (`grad x = -x`), co-coercivity at `(0, 1)` fails
(`1 / 2 > -1 / 2`). -/
theorem firstOrder_cocoercive_drop_convex :
    ∃ (L : ℝ) (f grad : ℝ → ℝ) (x y : ℝ),
      0 < L ∧
      IsLSmoothOn Set.univ L f grad ∧
      ¬ (∀ a b : ℝ, f a + ⟪grad a, b - a⟫ ≤ f b) ∧
      ¬ (f x + ⟪grad x, y - x⟫ + 1 / (2 * L) * ‖grad y - grad x‖ ^ 2 ≤ f y) := by
  have hfail : ¬ (-(0 ^ 2 / 2 : ℝ) + ⟪(-(0 : ℝ) : ℝ), (1 : ℝ) - 0⟫ +
      1 / (2 * (1 : ℝ)) * ‖(-(1 : ℝ) : ℝ) - -(0 : ℝ)‖ ^ 2 ≤ -(1 ^ 2 / 2 : ℝ)) := by
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    norm_num
  exact ⟨1, fun x => -(x ^ 2 / 2), fun x => -x, 0, 1, zero_lt_one, neg_quad_half_smooth,
    fun hconv => hfail (neg_quad_half_smooth.cocoercive_value_le zero_lt_one hconv 0 1), hfail⟩

/-- Necessity of `hη : 0 < η` in `gdIterate_convergence_le`:
with `η = -1`, `L = 1`, `f x = x ^ 2 / 2`, gradient ascent moves `x₀ = 1` to `x₁ = 2` and fails
`f 2 - f 0 = 2 ≤ -1 / 2`. -/
theorem firstOrder_gdConvergence_drop_step_pos :
    ∃ (L η : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      ¬ (0 < η) ∧ η * L ≤ 1 ∧ IsLSmoothOn Set.univ L f grad ∧
      (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ ≤ f y) ∧ 0 < T ∧
      ¬ (f (gdIterate grad η x₀ T) - f u ≤ ‖x₀ - u‖ ^ 2 / (2 * (T : ℝ) * η)) := by
  refine ⟨1, -1, fun x => x ^ 2 / 2, id, 1, 0, 1, by norm_num, by norm_num, quad_half_smooth,
    quad_half_convex, Nat.zero_lt_one, ?_⟩
  simp only [gdIterate_succ, gdIterate_zero, id_eq, smul_eq_mul, Real.norm_eq_abs, sq_abs,
    Nat.cast_one]
  norm_num

/-- Necessity of `hηL : η * L ≤ 1` in `gdIterate_convergence_le`:
with `η = 3`, `L = 1`, `f x = x ^ 2 / 2`, step `x₁ = -2` violates `f (-2) - f 0 = 2 ≤ 1 / 6`. -/
theorem firstOrder_gdConvergence_drop_step_le_inv_L :
    ∃ (L η : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      0 < η ∧ ¬ (η * L ≤ 1) ∧ IsLSmoothOn Set.univ L f grad ∧
      (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ ≤ f y) ∧ 0 < T ∧
      ¬ (f (gdIterate grad η x₀ T) - f u ≤ ‖x₀ - u‖ ^ 2 / (2 * (T : ℝ) * η)) := by
  refine ⟨1, 3, fun x => x ^ 2 / 2, id, 1, 0, 1, by norm_num, by norm_num, quad_half_smooth,
    quad_half_convex, Nat.zero_lt_one, ?_⟩
  simp only [gdIterate_succ, gdIterate_zero, id_eq, smul_eq_mul, Real.norm_eq_abs, sq_abs,
    Nat.cast_one]
  norm_num

/-- Necessity of `hf : IsLSmoothOn Set.univ L f grad` in `gdIterate_convergence_le`:
for convex `f x = 2 * x ^ 2` with `L = 1, η = 1`, step `x₁ = -3` violates
`f (-3) - f 0 = 18 ≤ 1 / 2`. -/
theorem firstOrder_gdConvergence_drop_smooth :
    ∃ (L η : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      0 < η ∧ η * L ≤ 1 ∧ ¬ IsLSmoothOn Set.univ L f grad ∧
      (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ ≤ f y) ∧ 0 < T ∧
      ¬ (f (gdIterate grad η x₀ T) - f u ≤ ‖x₀ - u‖ ^ 2 / (2 * (T : ℝ) * η)) := by
  have hfail : ¬ (2 * (gdIterate (fun x : ℝ => 4 * x) 1 1 1) ^ 2 - 2 * (0 : ℝ) ^ 2 ≤
      ‖(1 : ℝ) - 0‖ ^ 2 / (2 * ((1 : ℕ) : ℝ) * 1)) := by
    simp only [gdIterate_succ, gdIterate_zero, smul_eq_mul, Real.norm_eq_abs, sq_abs, Nat.cast_one]
    norm_num
  exact ⟨1, 1, fun x => 2 * x ^ 2, fun x => 4 * x, 1, 0, 1, zero_lt_one, by norm_num,
    fun hf => hfail (gdIterate_convergence_le zero_lt_one (by norm_num) hf two_sq_convex 1 0
      Nat.zero_lt_one),
    two_sq_convex, Nat.zero_lt_one, hfail⟩

/-- Necessity of `hconv` in `gdIterate_convergence_le`:
for `1`-smooth concave `f x = -(x ^ 2 / 2)` with `η = 1`, `x₀ = 1`, `u = 10`, `T = 1`,
`x₁ = 2` violates `f 2 - f 10 = 48 ≤ 81 / 2`. -/
theorem firstOrder_gdConvergence_drop_convex :
    ∃ (L η : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      0 < η ∧ η * L ≤ 1 ∧ IsLSmoothOn Set.univ L f grad ∧
      ¬ (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ ≤ f y) ∧ 0 < T ∧
      ¬ (f (gdIterate grad η x₀ T) - f u ≤ ‖x₀ - u‖ ^ 2 / (2 * (T : ℝ) * η)) := by
  have hfail : ¬ (-(gdIterate (fun x : ℝ => -x) 1 1 1 ^ 2 / 2) - -((10 : ℝ) ^ 2 / 2) ≤
      ‖(1 : ℝ) - 10‖ ^ 2 / (2 * ((1 : ℕ) : ℝ) * 1)) := by
    simp only [gdIterate_succ, gdIterate_zero, smul_eq_mul, Real.norm_eq_abs, sq_abs, Nat.cast_one]
    norm_num
  exact ⟨1, 1, fun x => -(x ^ 2 / 2), fun x => -x, 1, 10, 1, zero_lt_one, by norm_num,
    neg_quad_half_smooth,
    fun hconv => hfail (gdIterate_convergence_le zero_lt_one (by norm_num) neg_quad_half_smooth
      hconv 1 10 Nat.zero_lt_one),
    Nat.zero_lt_one, hfail⟩

/-- Necessity of `hμ : 0 ≤ μ` in `gdIterate_strongConvex_rate_of_step`:
with `μ = -2`, `L = 1`, `η = 1`, linear `f x = x` (`grad _ = 1`) satisfies `IsLSmoothOn` and
`-2`-strong convexity, yet `f (-1) - f 10 = -11 > -30 = (1 - (-2) * 1) * (f 0 - f 10)`. -/
theorem firstOrder_gdStrongConvex_drop_mu_nonneg :
    ∃ (μ L η : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      ¬ (0 ≤ μ) ∧ 0 ≤ η ∧ η * L ≤ 1 ∧ IsLSmoothOn Set.univ L f grad ∧
      (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) ∧
      ¬ (f (gdIterate grad η x₀ T) - f u ≤ (1 - μ * η) ^ T * (f x₀ - f u)) := by
  have hsm : IsLSmoothOn (Set.univ : Set ℝ) 1 id (fun _ => (1 : ℝ)) := by
    intro x _ y _
    simp only [id_eq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y - x)]
  have hsc : ∀ x y : ℝ, id x + ⟪(1 : ℝ), y - x⟫ + (-2 : ℝ) / 2 * ‖y - x‖ ^ 2 ≤ id y := by
    intro x y
    simp only [id_eq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y - x)]
  refine ⟨-2, 1, 1, id, fun _ => 1, 0, 10, 1, by norm_num, zero_le_one, by norm_num, hsm, hsc, ?_⟩
  simp only [gdIterate_succ, gdIterate_zero, id_eq, smul_eq_mul]
  norm_num

/-- Necessity of `hη : 0 ≤ η` in `gdIterate_strongConvex_rate_of_step`:
with `μ = 1, L = 1, η = -1`, `f x = x ^ 2 / 2` gives `x₁ = 2` and `f 2 - f 0 = 2 > 1`. -/
theorem firstOrder_gdStrongConvex_drop_step_nonneg :
    ∃ (μ L η : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      0 ≤ μ ∧ ¬ (0 ≤ η) ∧ η * L ≤ 1 ∧ IsLSmoothOn Set.univ L f grad ∧
      (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) ∧
      ¬ (f (gdIterate grad η x₀ T) - f u ≤ (1 - μ * η) ^ T * (f x₀ - f u)) := by
  refine ⟨1, 1, -1, fun x => x ^ 2 / 2, id, 1, 0, 1, zero_le_one, by norm_num, by norm_num,
    quad_half_smooth, quad_half_strongConvex, ?_⟩
  simp only [gdIterate_succ, gdIterate_zero, id_eq, smul_eq_mul]
  norm_num

/-- Necessity of `hηL : η * L ≤ 1` in `gdIterate_strongConvex_rate_of_step`:
with `μ = 1, L = 1, η = 2`, `f x = x ^ 2 / 2` gives `x₁ = -1` and
`f (-1) - f 0 = 1 / 2 > -1 / 2 = (1 - 2) * (1 / 2)`. -/
theorem firstOrder_gdStrongConvex_drop_step_le_inv_L :
    ∃ (μ L η : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      0 ≤ μ ∧ 0 ≤ η ∧ ¬ (η * L ≤ 1) ∧ IsLSmoothOn Set.univ L f grad ∧
      (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) ∧
      ¬ (f (gdIterate grad η x₀ T) - f u ≤ (1 - μ * η) ^ T * (f x₀ - f u)) := by
  refine ⟨1, 1, 2, fun x => x ^ 2 / 2, id, 1, 0, 1, zero_le_one, by norm_num, by norm_num,
    quad_half_smooth, quad_half_strongConvex, ?_⟩
  simp only [gdIterate_succ, gdIterate_zero, id_eq, smul_eq_mul]
  norm_num

/-- Necessity of `hf : IsLSmoothOn Set.univ L f grad` in `gdIterate_strongConvex_rate_of_step`:
for `1`-strongly convex `f x = 2 * x ^ 2` with `μ = L = η = 1`, step `x₁ = -3` gives
`f (-3) - f 0 = 18 > 0 = (1 - 1) * 2`. -/
theorem firstOrder_gdStrongConvex_drop_smooth :
    ∃ (μ L η : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      0 ≤ μ ∧ 0 ≤ η ∧ η * L ≤ 1 ∧ ¬ IsLSmoothOn Set.univ L f grad ∧
      (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) ∧
      ¬ (f (gdIterate grad η x₀ T) - f u ≤ (1 - μ * η) ^ T * (f x₀ - f u)) := by
  have hsc : ∀ x y : ℝ, 2 * x ^ 2 + ⟪(4 * x : ℝ), y - x⟫ + 1 / 2 * ‖y - x‖ ^ 2 ≤ 2 * y ^ 2 := by
    intro x y
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y - x)]
  have hfail : ¬ (2 * (gdIterate (fun x : ℝ => 4 * x) 1 1 1) ^ 2 - 2 * (0 : ℝ) ^ 2 ≤
      (1 - (1 : ℝ) * 1) ^ 1 * (2 * (1 : ℝ) ^ 2 - 2 * 0 ^ 2)) := by
    simp only [gdIterate_succ, gdIterate_zero, smul_eq_mul]
    norm_num
  exact ⟨1, 1, 1, fun x => 2 * x ^ 2, fun x => 4 * x, 1, 0, 1, zero_le_one, zero_le_one,
    by norm_num,
    fun hf => hfail (gdIterate_strongConvex_rate_of_step zero_le_one zero_le_one (by norm_num)
      hf hsc 1 0 1),
    hsc, hfail⟩

/-- Necessity of `hsc` (`μ`-strong convexity) in `gdIterate_strongConvex_rate_of_step`:
for `1`-smooth `f x = x ^ 2 / 4` (`grad x = x / 2`) with `μ = L = η = 1`, step `x₁ = 1 / 2` gives
`f (1 / 2) - f 0 = 1 / 16 > 0 = (1 - 1) * (1 / 4)`. -/
theorem firstOrder_gdStrongConvex_drop_strongConvex :
    ∃ (μ L η : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      0 ≤ μ ∧ 0 ≤ η ∧ η * L ≤ 1 ∧ IsLSmoothOn Set.univ L f grad ∧
      ¬ (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) ∧
      ¬ (f (gdIterate grad η x₀ T) - f u ≤ (1 - μ * η) ^ T * (f x₀ - f u)) := by
  have hsm : IsLSmoothOn (Set.univ : Set ℝ) 1 (fun x : ℝ => x ^ 2 / 4) (fun x : ℝ => x / 2) := by
    intro x _ y _
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y - x)]
  have hfail : ¬ ((gdIterate (fun x : ℝ => x / 2) 1 1 1) ^ 2 / 4 - (0 : ℝ) ^ 2 / 4 ≤
      (1 - (1 : ℝ) * 1) ^ 1 * ((1 : ℝ) ^ 2 / 4 - 0 ^ 2 / 4)) := by
    simp only [gdIterate_succ, gdIterate_zero, smul_eq_mul]
    norm_num
  exact ⟨1, 1, 1, fun x => x ^ 2 / 4, fun x => x / 2, 1, 0, 1, zero_le_one, zero_le_one,
    by norm_num, hsm,
    fun hsc => hfail (gdIterate_strongConvex_rate_of_step zero_le_one zero_le_one (by norm_num)
      hsm hsc 1 0 1),
    hfail⟩

/-- Necessity of `hf : IsLSmoothOn Set.univ L f grad` in `nesterovAGD_convergence_le`:
for convex `f x = 2 * x ^ 2` with `L = 1`, `x₀ = 1`, `u = 0`, `T = 1`, the first AGD iterate is
`x₁ = -3`, violating `f (-3) - f 0 = 18 ≤ 1 / 2`. -/
theorem firstOrder_nesterovAGD_drop_smooth :
    ∃ (L : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      0 < L ∧ ¬ IsLSmoothOn Set.univ L f grad ∧
      (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ ≤ f y) ∧ 0 < T ∧
      ¬ (f (nesterovAGD grad L x₀ T) - f u ≤ 2 * L * ‖x₀ - u‖ ^ 2 / ((T : ℝ) + 1) ^ 2) := by
  have hx1 : nesterovAGD (fun x : ℝ => 4 * x) 1 1 1 = -3 := by
    have hmom := (nesterovAGD_momentum_eq (fun x : ℝ => 4 * x) 1 1 0).1
    rw [nesterovAGDQuery_zero, smul_eq_mul] at hmom
    linarith
  have hfail : ¬ (2 * (nesterovAGD (fun x : ℝ => 4 * x) 1 1 1) ^ 2 - 2 * (0 : ℝ) ^ 2 ≤
      2 * (1 : ℝ) * ‖(1 : ℝ) - 0‖ ^ 2 / (((1 : ℕ) : ℝ) + 1) ^ 2) := by
    rw [hx1]
    simp only [Real.norm_eq_abs, sq_abs, Nat.cast_one]
    norm_num
  exact ⟨1, fun x => 2 * x ^ 2, fun x => 4 * x, 1, 0, 1, zero_lt_one,
    fun hf => hfail (nesterovAGD_convergence_le zero_lt_one hf two_sq_convex 1 0 Nat.zero_lt_one),
    two_sq_convex, Nat.zero_lt_one, hfail⟩

/-- Necessity of `hconv` in `nesterovAGD_convergence_le`:
for `1`-smooth concave `f x = -(x ^ 2 / 2)` with `x₀ = 1`, `u = 10`, `T = 1`, the first AGD iterate
is `x₁ = 2`, violating `f 2 - f 10 = 48 ≤ 81 / 2`. -/
theorem firstOrder_nesterovAGD_drop_convex :
    ∃ (L : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      0 < L ∧ IsLSmoothOn Set.univ L f grad ∧
      ¬ (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ ≤ f y) ∧ 0 < T ∧
      ¬ (f (nesterovAGD grad L x₀ T) - f u ≤ 2 * L * ‖x₀ - u‖ ^ 2 / ((T : ℝ) + 1) ^ 2) := by
  have hx1 : nesterovAGD (fun x : ℝ => -x) 1 1 1 = 2 := by
    have hmom := (nesterovAGD_momentum_eq (fun x : ℝ => -x) 1 1 0).1
    rw [nesterovAGDQuery_zero, smul_eq_mul] at hmom
    linarith
  have hfail : ¬ (-(nesterovAGD (fun x : ℝ => -x) 1 1 1 ^ 2 / 2) - -((10 : ℝ) ^ 2 / 2) ≤
      2 * (1 : ℝ) * ‖(1 : ℝ) - 10‖ ^ 2 / (((1 : ℕ) : ℝ) + 1) ^ 2) := by
    rw [hx1]
    simp only [Real.norm_eq_abs, sq_abs, Nat.cast_one]
    norm_num
  exact ⟨1, fun x => -(x ^ 2 / 2), fun x => -x, 1, 10, 1, zero_lt_one, neg_quad_half_smooth,
    fun hconv => hfail (nesterovAGD_convergence_le zero_lt_one neg_quad_half_smooth hconv 1 10
      Nat.zero_lt_one),
    Nat.zero_lt_one, hfail⟩

/-- Necessity of `hT : 0 < T` in `nesterovAGD_convergence_le`:
at `T = 0`, `f x = x ^ 2 / 2` (`L = 1`) at `x₀ = 10`, `u = 9` has
`f 10 - f 9 = 19 / 2 > 2 = 2 * 1 * ‖10 - 9‖ ^ 2 / (0 + 1) ^ 2`. -/
theorem firstOrder_nesterovAGD_drop_T_pos :
    ∃ (L : ℝ) (f grad : ℝ → ℝ) (x₀ u : ℝ) (T : ℕ),
      0 < L ∧ IsLSmoothOn Set.univ L f grad ∧
      (∀ x y : ℝ, f x + ⟪grad x, y - x⟫ ≤ f y) ∧ ¬ (0 < T) ∧
      ¬ (f (nesterovAGD grad L x₀ T) - f u ≤ 2 * L * ‖x₀ - u‖ ^ 2 / ((T : ℝ) + 1) ^ 2) := by
  refine ⟨1, fun x => x ^ 2 / 2, id, 10, 9, 0, zero_lt_one, quad_half_smooth, quad_half_convex,
    Nat.not_lt_zero 0, ?_⟩
  simp only [nesterovAGD_zero, Real.norm_eq_abs, sq_abs, Nat.cast_zero]
  norm_num

/-- Necessity of `hK : Convex ℝ K` in `fw_convergence_le_of_isLSmoothOn`:
on the disconnected two-point set `K = {0, 2}`, a `0`-smooth convex function vanishing on `K`
jumps to `100` off `K`; after `T = 2` Frank–Wolfe steps `x₂ = 4 / 3 ∉ K` violates
`f (4 / 3) - f 0 = 100 ≤ 0`. -/
theorem firstOrder_fw_drop_convex_domain :
    ∃ (K : Set ℝ) (f grad lmo : ℝ → ℝ) (L D x₀ u : ℝ) (T : ℕ),
      ¬ Convex ℝ K ∧ 0 ≤ L ∧ IsLSmoothOn K L f grad ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) ∧
      (∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b) ∧
      x₀ ∈ K ∧ u ∈ K ∧ 0 < T ∧
      (∀ k < T, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep x₀ k))
        (lmo (fwIterate lmo fwHarmonicStep x₀ k))) ∧
      ¬ (f (fwIterate lmo fwHarmonicStep x₀ T) - f u ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2)) := by
  classical
  let K : Set ℝ := {0, 2}
  let f : ℝ → ℝ := fun x => if x ∈ K then 0 else 100
  let grad : ℝ → ℝ := fun _ => 0
  let lmo : ℝ → ℝ := fun x => if x = 0 then 2 else 0
  have hsm : IsLSmoothOn K 0 f grad := fun x hx y hy => by
    simp only [f, grad, hx, hy, ↓reduceIte, inner_zero_left, add_zero, zero_div, zero_mul, le_rfl]
  have hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 2 := by
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  have hconv : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b := fun a ha b hb => by
    simp only [f, grad, ha, hb, ↓reduceIte, inner_zero_left, add_zero, le_rfl]
  have hlmo : ∀ k < 2, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep 2 k))
      (lmo (fwIterate lmo fwHarmonicStep 2 k)) := fun k _ => by
    refine ⟨?_, fun v _ => by simp [grad]⟩
    dsimp only [lmo, K]
    split_ifs <;> simp
  have hx2 : fwIterate lmo fwHarmonicStep 2 2 = 4 / 3 := by
    have hx1 : fwIterate lmo fwHarmonicStep 2 1 = 0 := by
      simp [fwIterate_succ, fwIterate_zero, fwHarmonicStep_zero, lmo]
    rw [fwIterate_succ, hx1]
    simp only [lmo, ↓reduceIte, fwHarmonicStep, AffineMap.lineMap_apply_ring, Nat.cast_one]
    norm_num
  have hnotK : (4 / 3 : ℝ) ∉ K := by
    rintro (h | h) <;> norm_num at h
  have hfail : ¬ (f (fwIterate lmo fwHarmonicStep 2 2) - f 0 ≤
      2 * (0 : ℝ) * (2 : ℝ) ^ 2 / (((2 : ℕ) : ℝ) + 2)) := by
    rw [hx2]
    have h0K : (0 : ℝ) ∈ K := Or.inl rfl
    simp only [f, hnotK, h0K, ↓reduceIte]
    norm_num
  exact ⟨K, f, grad, lmo, 0, 2, 2, 0, 2,
    fun hK => hfail (fw_convergence_le_of_isLSmoothOn hK le_rfl hsm hD hconv
      (Or.inr rfl) (Or.inl rfl) (by decide) hlmo),
    le_rfl, hsm, hD, hconv, Or.inr rfl, Or.inl rfl, by decide, hlmo, hfail⟩

/-- Necessity of `hD` (domain diameter bound) in `fw_convergence_le_of_isLSmoothOn`:
on `K = [0, 10]` with underestimated `D = 1` and `f x = (x - 5) ^ 2 / 2` (`L = 1`),
`x₁ = 0` gives `f 0 - f 5 = 25 / 2 > 2 / 3 = 2 * 1 * 1 ^ 2 / 3`. -/
theorem firstOrder_fw_drop_diam :
    ∃ (K : Set ℝ) (f grad lmo : ℝ → ℝ) (L D x₀ u : ℝ) (T : ℕ),
      Convex ℝ K ∧ 0 ≤ L ∧ IsLSmoothOn K L f grad ∧
      ¬ (∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) ∧
      (∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b) ∧
      x₀ ∈ K ∧ u ∈ K ∧ 0 < T ∧
      (∀ k < T, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep x₀ k))
        (lmo (fwIterate lmo fwHarmonicStep x₀ k))) ∧
      ¬ (f (fwIterate lmo fwHarmonicStep x₀ T) - f u ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2)) := by
  let K : Set ℝ := Icc 0 10
  let f : ℝ → ℝ := fun x => (x - 5) ^ 2 / 2
  let grad : ℝ → ℝ := fun x => x - 5
  let lmo : ℝ → ℝ := fun _ => 0
  have hsm : IsLSmoothOn K 1 f grad := fun x _ y _ => by
    simp only [f, grad, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hconv : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b := fun a _ b _ => by
    simp only [f, grad, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (b - a)]
  have hlmo : ∀ k < 1, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep 10 k))
      (lmo (fwIterate lmo fwHarmonicStep 10 k)) := fun k hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨⟨le_rfl, by norm_num⟩, fun v hv => ?_⟩
    simp only [fwIterate_zero, grad, lmo, RCLike.inner_apply, conj_trivial]
    linarith [hv.1]
  have hfail : ¬ (f (fwIterate lmo fwHarmonicStep 10 1) - f 5 ≤
      2 * (1 : ℝ) * (1 : ℝ) ^ 2 / (((1 : ℕ) : ℝ) + 2)) := by
    simp only [fwIterate_succ, fwIterate_zero, fwHarmonicStep_zero, lmo,
      AffineMap.lineMap_apply_one, f, Nat.cast_one]
    norm_num
  exact ⟨K, f, grad, lmo, 1, 1, 10, 5, 1, convex_Icc 0 10, zero_le_one, hsm,
    fun hD => hfail (fw_convergence_le_of_isLSmoothOn (convex_Icc 0 10) zero_le_one hsm hD hconv
      ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩ Nat.zero_lt_one hlmo),
    hconv, ⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩, Nat.zero_lt_one, hlmo, hfail⟩

/-- Necessity of `hconv` in `fw_convergence_le_of_isLSmoothOn`:
for `1`-smooth concave `f x = -(x ^ 2 / 2)` on `[0, 2]` (`D = 2`), starting at the stationary point
`x₀ = 0` keeps `x_k = 0` under the exact LMO `lmo _ = 0`, so at `T = 4`,
`f 0 - f 2 = 2 > 4 / 3 = 2 * 1 * 2 ^ 2 / 6`. -/
theorem firstOrder_fw_drop_convex_obj :
    ∃ (K : Set ℝ) (f grad lmo : ℝ → ℝ) (L D x₀ u : ℝ) (T : ℕ),
      Convex ℝ K ∧ 0 ≤ L ∧ IsLSmoothOn K L f grad ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) ∧
      ¬ (∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b) ∧
      x₀ ∈ K ∧ u ∈ K ∧ 0 < T ∧
      (∀ k < T, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep x₀ k))
        (lmo (fwIterate lmo fwHarmonicStep x₀ k))) ∧
      ¬ (f (fwIterate lmo fwHarmonicStep x₀ T) - f u ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2)) := by
  let K : Set ℝ := Icc 0 2
  let f : ℝ → ℝ := fun x => -(x ^ 2 / 2)
  let grad : ℝ → ℝ := fun x => -x
  let lmo : ℝ → ℝ := fun _ => 0
  have hsm : IsLSmoothOn K 1 f grad := neg_quad_half_smooth.mono_set (subset_univ K)
  have hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 2 := fun x hx y hy => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hx_zero : ∀ k : ℕ, fwIterate lmo fwHarmonicStep 0 k = 0 := fun k => by
    induction k with
    | zero => rfl
    | succ m ih => simp [fwIterate_succ, ih, lmo]
  have hlmo : ∀ k < 4, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep 0 k))
      (lmo (fwIterate lmo fwHarmonicStep 0 k)) := fun k _ => by
    rw [hx_zero k]
    refine ⟨⟨le_rfl, by norm_num⟩, fun v _ => ?_⟩
    simp [grad, lmo]
  have hfail : ¬ (f (fwIterate lmo fwHarmonicStep 0 4) - f 2 ≤
      2 * (1 : ℝ) * (2 : ℝ) ^ 2 / (((4 : ℕ) : ℝ) + 2)) := by
    rw [hx_zero 4]
    simp only [f, Nat.cast_ofNat]
    norm_num
  exact ⟨K, f, grad, lmo, 1, 2, 0, 2, 4, convex_Icc 0 2, zero_le_one, hsm, hD,
    fun hconv => hfail (fw_convergence_le_of_isLSmoothOn (convex_Icc 0 2) zero_le_one hsm hD hconv
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by decide) hlmo),
    ⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩, by decide, hlmo, hfail⟩

/-- Necessity of `hlmo` (`IsExactLMO`) in `fw_convergence_le_of_isLSmoothOn`:
for `f x = x ^ 2 / 2` on `[0, 2]` (`L = 1, D = 2`), the faulty oracle `lmo _ = 2` traps
`x_k = 2`, so at `T = 4`, `f 2 - f 0 = 2 > 4 / 3 = 2 * 1 * 2 ^ 2 / 6`. -/
theorem firstOrder_fw_drop_lmo :
    ∃ (K : Set ℝ) (f grad lmo : ℝ → ℝ) (L D x₀ u : ℝ) (T : ℕ),
      Convex ℝ K ∧ 0 ≤ L ∧ IsLSmoothOn K L f grad ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) ∧
      (∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b) ∧
      x₀ ∈ K ∧ u ∈ K ∧ 0 < T ∧
      ¬ (∀ k < T, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep x₀ k))
        (lmo (fwIterate lmo fwHarmonicStep x₀ k))) ∧
      ¬ (f (fwIterate lmo fwHarmonicStep x₀ T) - f u ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2)) := by
  let K : Set ℝ := Icc 0 2
  let f : ℝ → ℝ := fun x => x ^ 2 / 2
  let grad : ℝ → ℝ := id
  let lmo : ℝ → ℝ := fun _ => 2
  have hsm : IsLSmoothOn K 1 f grad := quad_half_smooth.mono_set (subset_univ K)
  have hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 2 := fun x hx y hy => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hconv : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b := fun a _ b _ => quad_half_convex a b
  have hx_two : ∀ k : ℕ, fwIterate lmo fwHarmonicStep 2 k = 2 := fun k => by
    induction k with
    | zero => rfl
    | succ m ih => simp [fwIterate_succ, ih, lmo]
  have hfail : ¬ (f (fwIterate lmo fwHarmonicStep 2 4) - f 0 ≤
      2 * (1 : ℝ) * (2 : ℝ) ^ 2 / (((4 : ℕ) : ℝ) + 2)) := by
    rw [hx_two 4]
    simp only [f, Nat.cast_ofNat]
    norm_num
  exact ⟨K, f, grad, lmo, 1, 2, 2, 0, 4, convex_Icc 0 2, zero_le_one, hsm, hD, hconv,
    ⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩, by decide,
    fun hlmo => hfail (fw_convergence_le_of_isLSmoothOn (convex_Icc 0 2) zero_le_one hsm hD hconv
      ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ (by decide) hlmo),
    hfail⟩

/-- Necessity of `hT : 0 < T` in `fw_convergence_le_of_isLSmoothOn`:
for `0`-smooth linear `f x = 10 * x` on `[0, 2]` (`D = 2`) at `T = 0`, the oracle prefix `k < 0`
is vacuous yet `f 2 - f 0 = 20 > 0 = 2 * 0 * 2 ^ 2 / (0 + 2)`. -/
theorem firstOrder_fw_drop_T_pos :
    ∃ (K : Set ℝ) (f grad lmo : ℝ → ℝ) (L D x₀ u : ℝ) (T : ℕ),
      Convex ℝ K ∧ 0 ≤ L ∧ IsLSmoothOn K L f grad ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) ∧
      (∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b) ∧
      x₀ ∈ K ∧ u ∈ K ∧ ¬ (0 < T) ∧
      (∀ k < T, IsExactLMO K (grad (fwIterate lmo fwHarmonicStep x₀ k))
        (lmo (fwIterate lmo fwHarmonicStep x₀ k))) ∧
      ¬ (f (fwIterate lmo fwHarmonicStep x₀ T) - f u ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2)) := by
  let K : Set ℝ := Icc 0 2
  have hsm : IsLSmoothOn K 0 (fun x : ℝ => 10 * x) (fun _ => (10 : ℝ)) := fun x _ y _ => by
    simp only [RCLike.inner_apply, conj_trivial, zero_div, zero_mul, add_zero]
    linarith
  have hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 2 := fun x hx y hy => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hconv : ∀ a ∈ K, ∀ b ∈ K, (10 : ℝ) * a + ⟪(10 : ℝ), b - a⟫ ≤ 10 * b := fun a _ b _ => by
    simp only [RCLike.inner_apply, conj_trivial]
    linarith
  refine ⟨K, fun x => 10 * x, fun _ => 10, fun _ => 0, 0, 2, 2, 0, 0, convex_Icc 0 2, le_rfl, hsm,
    hD, hconv, ⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩, Nat.not_lt_zero 0,
    fun _ hk => absurd hk (Nat.not_lt_zero _), ?_⟩
  simp only [fwIterate_zero, Nat.cast_zero]
  norm_num

end CslibFrontierTests.HypothesisTightness
