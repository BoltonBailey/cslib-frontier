/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Probability.NonShannon
public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
import Mathlib.FieldTheory.Finite.Basic

/-!
# Information-Theoretic Secret-Sharing Share-Size Bounds and Csirmaz's Barrier

This module bridges `Cslib.Crypto.Protocols.SecretSharing.AccessScheme` (over general monotone
`AccessStructure (Fin n)`) directly into the polymatroid / entropic-cone framework
(`Cslib.Probability.PMF.IsPolymatroid`, `EntropicRegion`, `AlmostEntropicCone`, `SubspaceRankCone`),
and establishes the foundational information-theoretic lower bounds and Shannon-inequality ceiling
for secret sharing:

1. **Polymatroid Framework & `AccessScheme → EntropicRegion` Bridge:**
   - `IsSecretSharingPolymatroid Γ h`: a Shannon polymatroid `h : Finset (Fin (n + 1)) → ℝ`
     (with the secret at `secretIdx n := Fin.last n` and participant `i` at `i.castSucc`) having
     positive secret entropy `0 < h {secretIdx n}`, perfect reconstruction `H(X ∪ {S}) = H(X)` on
     authorized coalitions, and perfect secrecy `H(X ∪ {S}) = H(X) + H({S})` on unauthorized
     coalitions.
   - `shareRatio` ($\sigma = \max_i H(S_i) / H(S) \ge 1$) and `infoRate`
     ($\rho = H(S) / \max_i H(S_i) = \sigma^{-1} \le 1$) with exact reciprocity and scale
     invariance.
   - `AccessScheme.entVec_isSecretSharingPolymatroid` & `AccessScheme.entVec_mem_entropicRegion`:
     every finite-alphabet `AccessScheme Secret Key (Fin n) Share` paired with a key source
     `P ∈ scheme.sources` and positive-entropy secret prior `secretDist` induces an entropic
     secret-sharing polymatroid `scheme.entVec P secretDist ∈ EntropicRegion (n + 1)` whose
     individual share entropies are bounded by `Real.logb 2 (Fintype.card (Share i))`.
2. **Polymatroidally Ideal (`κ`-Ideal) Secret Sharing:**
   - `IsIdealSecretSharing`: a secret-sharing polymatroid achieving unit share ratio
     `shareRatio hn h = 1` (polymatroidal / `κ`-ideality as distinguished from entropic ideality in
     [CsirmazMatusPadro2024], Section 1, p. 2), together with its elementary unit-share, unit-rate,
     and subadditive coalition bounds (`IsIdealSecretSharing.share_eq_secret_of_relevant`,
     `IsIdealSecretSharing.infoRate_eq_one`, `IsIdealSecretSharing.liftPart_le_card_mul_secret`).
3. **Csirmaz (`'97`) $\Omega(n / \log n)$ Share-Size Lower Bound vs. Shannon Ceiling:**
   - `csirmazAccess d`: Csirmaz's explicit access structure on `n = d + 2 ^ d` participants.
   - `csirmaz_shareRatio_lower_bound`: every secret-sharing polymatroid realizing `csirmazAccess d`
     (`d ≥ 1`) satisfies `((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ) ≤ shareRatio` and
     `infoRate ≤ (d : ℝ) / ((2 ^ d - 1 : ℕ) : ℝ)`, yielding the concrete `AccessScheme` alphabet
     lower bound `AccessScheme.csirmaz_exists_large_share` ([Csirmaz1997]; asymptotic statement
     consulted via [CsirmazMatusPadro2024], Section 1, p. 2).
   - `pairBit`, `pairSumVec`, `deltaAccessVec`, `boVec`, and `csirmaz_shannon_upper_bound`: every
     nontrivial `AccessStructure (Fin n)` (`n ≥ 1`) is realized by a Shannon polymatroid `boVec 1 Γ`
     with `shareRatio ≤ n` (`infoRate ≥ 1 / n`), showing that Shannon inequalities alone can never
     prove a share-ratio lower bound exceeding `n` ([Csirmaz1997]; statement consulted via
     [CsirmazMatusPadro2024], Section 1, p. 2).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.infoRate?`: information rate guarded by positive secret
  and share entropy. Its interface lemma `infoRate?_eq_none_of_maxShare_zero` rejects zero
  maximum-share entropy; the zero-boundary consumer is tracked in
  [#17934](https://github.com/cslib-community/cslib-frontier/issues/17934).

## Implementation notes

* **Coordinate layout:** The secret sits at `secretIdx n = Fin.last n`, and participant coalitions
  `X : Finset (Fin n)` embed via `liftPart X = X.map Fin.castSuccEmb` with left inverse `projPart`.
  Normalization to unit secret entropy rescales `h` by `(h {secretIdx n})⁻¹`.
* **Polymatroidal ideality:** `IsIdealSecretSharing` is modeled as a `Prop`-valued `structure`
  bundling `IsSecretSharingPolymatroid` and `shareRatio hn h = 1`.
* **Csirmaz lower bound vs. Shannon ceiling:** `csirmazAccess d` orders subsets of the `d`-element
  core `U` in reverse binary order (`csirmazMaskSub`) so a monotone prefix chain `csirmazPrefixB`
  telescopes submodularity into `(2 ^ d - 1) * H(S) ≤ H(U)`. Conversely, `boVec c Γ` combines the
  subspace-rank pair-sum vector `pairSumVec n` with the monotone access indicator `deltaAccessVec Γ`
  to absorb every non-comparable submodularity deficit of `deltaAccessVec Γ` at cost `c * n`.

## References

* [L. Csirmaz, *The Size of a Share Must Be Large*][Csirmaz1997] (paywalled; asymptotic lower bound
  `Ω(n / log n)` and universal Shannon ceiling `κ(Γ) ≤ n` consulted via [CsirmazMatusPadro2024],
  Section 1, p. 2).
* [L. Csirmaz, F. Matúš, C. Padró, *Bipartite secret sharing and
  staircases*][CsirmazMatusPadro2024], `arXiv:2103.04904v2`, Section 1, p. 2.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability.PMF

universe u v

/-! ## Section 1: Secret-Sharing Polymatroids, Share Ratio, and Information Rate -/

section PolymatroidFramework

/-- Index of the secret random variable in `Fin (n + 1)` (`Fin.last n`). -/
@[expose] def secretIdx (n : ℕ) : Fin (n + 1) := Fin.last n

variable {n : ℕ}

/-- Embed a participant coalition `X : Finset (Fin n)` into `Finset (Fin (n + 1))` via
`Fin.castSucc`. -/
@[expose] def liftPart (X : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  X.map Fin.castSuccEmb

/-- Project a subset `S : Finset (Fin (n + 1))` onto participants `Fin n` by dropping
`secretIdx n`. -/
@[expose] def projPart (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.castSucc ∈ S

theorem castSucc_ne_secretIdx (i : Fin n) : i.castSucc ≠ secretIdx n :=
  (Fin.castSucc_lt_last i).ne

theorem secretIdx_notMem_liftPart (X : Finset (Fin n)) :
    secretIdx n ∉ liftPart X := by
  simp only [liftPart, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  exact fun i _ h => castSucc_ne_secretIdx i h

@[simp]
theorem castSucc_mem_liftPart (X : Finset (Fin n)) (i : Fin n) :
    i.castSucc ∈ liftPart X ↔ i ∈ X := by
  simp [liftPart]

@[simp]
theorem mem_projPart (S : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ projPart S ↔ i.castSucc ∈ S := by
  simp [projPart]

@[simp]
theorem projPart_liftPart (X : Finset (Fin n)) : projPart (liftPart X) = X := by
  ext i
  simp [projPart, liftPart]

theorem projPart_liftPart_union_secret (X : Finset (Fin n)) :
    projPart (liftPart X ∪ {secretIdx n}) = X := by
  ext i
  simp [projPart, liftPart, castSucc_ne_secretIdx i]

theorem projPart_mono {S T : Finset (Fin (n + 1))} (h : S ⊆ T) :
    projPart S ⊆ projPart T :=
  fun i hi => (mem_projPart T i).mpr (h ((mem_projPart S i).mp hi))

theorem projPart_union (S T : Finset (Fin (n + 1))) :
    projPart (S ∪ T) = projPart S ∪ projPart T := by
  ext i
  simp [projPart, Finset.mem_union]

theorem projPart_inter (S T : Finset (Fin (n + 1))) :
    projPart (S ∩ T) = projPart S ∩ projPart T := by
  ext i
  simp [projPart, Finset.mem_inter]

@[simp]
theorem liftPart_union (X Y : Finset (Fin n)) :
    liftPart (X ∪ Y) = liftPart X ∪ liftPart Y :=
  Finset.map_union _ _

@[simp]
theorem liftPart_inter (X Y : Finset (Fin n)) :
    liftPart (X ∩ Y) = liftPart X ∩ liftPart Y :=
  Finset.map_inter _ _

@[simp]
theorem liftPart_empty : liftPart (∅ : Finset (Fin n)) = ∅ :=
  Finset.map_empty _

@[simp]
theorem liftPart_singleton (i : Fin n) :
    liftPart ({i} : Finset (Fin n)) = {i.castSucc} :=
  Finset.map_singleton _ _

theorem liftPart_insert (i : Fin n) (X : Finset (Fin n)) :
    liftPart (insert i X) = liftPart X ∪ {i.castSucc} := by
  ext x
  simp [liftPart]

/-- A Shannon polymatroid `h : Finset (Fin (n + 1)) → ℝ` realizing a monotone access structure
`Γ : AccessStructure (Fin n)` with positive secret entropy `0 < h {secretIdx n}`, perfect
reconstruction on authorized coalitions, and perfect secrecy on unauthorized coalitions. -/
structure IsSecretSharingPolymatroid (Γ : AccessStructure (Fin n))
    (h : Finset (Fin (n + 1)) → ℝ) : Prop where
  /-- Underlying Shannon polymatroid condition. -/
  isPolymatroid : IsPolymatroid h
  /-- Positive secret entropy `H(S) > 0`. -/
  secret_pos : 0 < h {secretIdx n}
  /-- Perfect reconstruction: `H(X ∪ {S}) = H(X)` whenever `X` is authorized. -/
  reconstruct : ∀ X : Finset (Fin n), Γ.authorized X →
    h (liftPart X ∪ {secretIdx n}) = h (liftPart X)
  /-- Perfect secrecy: `H(X ∪ {S}) = H(X) + H({S})` whenever `X` is unauthorized. -/
  secrecy : ∀ X : Finset (Fin n), ¬ Γ.authorized X →
    h (liftPart X ∪ {secretIdx n}) = h (liftPart X) + h {secretIdx n}

/-- Any access structure realized by a secret-sharing polymatroid leaves `∅` unauthorized. -/
theorem IsSecretSharingPolymatroid.not_authorized_empty {Γ : AccessStructure (Fin n)}
    {h : Finset (Fin (n + 1)) → ℝ} (hss : IsSecretSharingPolymatroid Γ h) :
    ¬ Γ.authorized ∅ := by
  intro hempty
  have hrec := hss.reconstruct ∅ hempty
  rw [liftPart_empty, Finset.empty_union, hss.isPolymatroid.empty_eq] at hrec
  linarith [hss.secret_pos]

/-- Maximum individual participant share entropy `max_{i ∈ Fin n} h {i.castSucc}`. -/
@[expose] noncomputable def maxShare (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => h {i.castSucc})

/-- Every participant's share entropy is at most `maxShare hn h`. -/
theorem single_le_maxShare (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) (i : Fin n) :
    h {i.castSucc} ≤ maxShare hn h :=
  Finset.le_sup' (f := fun j : Fin n => h {j.castSucc}) (Finset.mem_univ i)

/-- `maxShare hn h ≤ B` iff every participant's share entropy is at most `B`. -/
theorem maxShare_le_iff (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) {B : ℝ} :
    maxShare hn h ≤ B ↔ ∀ i : Fin n, h {i.castSucc} ≤ B := by
  unfold maxShare
  constructor
  · intro hle i
    exact le_trans (Finset.le_sup' (f := fun j : Fin n => h {j.castSucc}) (Finset.mem_univ i)) hle
  · intro hall
    exact Finset.sup'_le _ _ fun i _ => hall i

/-- There exists a participant achieving `maxShare hn h`. -/
theorem exists_eq_maxShare (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) :
    ∃ i : Fin n, h {i.castSucc} = maxShare hn h := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => h {j.castSucc})
  exact ⟨i, hi.symm⟩

/-- Share ratio (information ratio / complexity) `σ = max_i H(S_i) / H(S)`. -/
@[expose] noncomputable def shareRatio (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) : ℝ :=
  maxShare hn h / h {secretIdx n}

/-- Raw information-rate expression `ρ = H(S) / max_i H(S_i) = σ⁻¹`. Total division gives zero
at a zero denominator. Use `infoRate?` for a rate with statistical meaning. -/
@[expose] noncomputable def infoRate (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) : ℝ :=
  h {secretIdx n} / maxShare hn h

/-- The information rate is interpretable only for positive secret and maximum share entropy. -/
@[expose]
noncomputable def infoRate? (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) : Option ℝ :=
  if 0 < h {secretIdx n} ∧ 0 < maxShare hn h then some (infoRate hn h) else none

/-- A constant maximum share has no defined information rate. -/
theorem infoRate?_eq_none_of_maxShare_zero (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ)
    (hz : maxShare hn h = 0) : infoRate? hn h = none := by
  simp [infoRate?, hz]

/-- Exact reciprocal identity `infoRate hn h = (shareRatio hn h)⁻¹`. -/
theorem infoRate_eq_inv_shareRatio (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) :
    infoRate hn h = (shareRatio hn h)⁻¹ := by
  unfold infoRate shareRatio
  rw [inv_div]

/-- Equivalence between share-ratio lower bounds `r ≤ σ` and information-rate upper bounds
`ρ ≤ r⁻¹`. -/
theorem infoRate_le_iff_le_shareRatio (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ)
    (hs : 0 < h {secretIdx n}) (hm : 0 < maxShare hn h) {r : ℝ} (hr : 0 < r) :
    infoRate hn h ≤ r⁻¹ ↔ r ≤ shareRatio hn h := by
  rw [infoRate_eq_inv_shareRatio]
  exact inv_le_inv₀ (div_pos hm hs) hr

/-- Every relevant participant holds a share at least as large as the secret (entropic form
of the classical share-size bound `AccessScheme.card_le_share_of_essential_party`). -/
theorem secret_le_share_of_relevant {Γ : AccessStructure (Fin n)}
    {h : Finset (Fin (n + 1)) → ℝ} (hss : IsSecretSharingPolymatroid Γ h)
    {i : Fin n} (hrel : Γ.IsRelevant i) :
    h {secretIdx n} ≤ h {i.castSucc} := by
  rcases hrel with ⟨X, hno, hyes⟩
  have h1 := hss.secrecy X hno
  have h2 := hss.reconstruct (insert i X) hyes
  have hsub : liftPart X ∪ {secretIdx n} ⊆ liftPart (insert i X) ∪ {secretIdx n} :=
    Finset.union_subset_union_left (Finset.map_subset_map.mpr (Finset.subset_insert i X))
  have hmono := hss.isPolymatroid.mono hsub
  have hsubm := hss.isPolymatroid.submod (liftPart X) {i.castSucc}
  have hnn := hss.isPolymatroid.nonneg (liftPart X ∩ {i.castSucc})
  rw [h1, h2, liftPart_insert] at hmono
  linarith

/-- Whenever `Γ` has a relevant participant, every secret-sharing polymatroid satisfies
`1 ≤ shareRatio hn h`, `0 < maxShare hn h`, and `infoRate hn h ≤ 1`. -/
theorem shareRatio_ge_one_of_relevant (hn : 0 < n) {Γ : AccessStructure (Fin n)}
    {h : Finset (Fin (n + 1)) → ℝ} (hss : IsSecretSharingPolymatroid Γ h)
    {i : Fin n} (hrel : Γ.IsRelevant i) :
    1 ≤ shareRatio hn h ∧ 0 < maxShare hn h ∧ infoRate hn h ≤ 1 := by
  have hle : h {secretIdx n} ≤ maxShare hn h :=
    (secret_le_share_of_relevant hss hrel).trans (single_le_maxShare hn h i)
  have hm : 0 < maxShare hn h := lt_of_lt_of_le hss.secret_pos hle
  refine ⟨?_, hm, ?_⟩
  · unfold shareRatio
    exact (one_le_div hss.secret_pos).mpr hle
  · unfold infoRate
    exact (div_le_one hm).mpr hle

/-- Positive scalar rescaling `α • h` (`0 < α`) preserves `IsSecretSharingPolymatroid`,
`shareRatio`, and `infoRate`. -/
theorem scale_secretSharingPolymatroid (hn : 0 < n) {Γ : AccessStructure (Fin n)}
    {h : Finset (Fin (n + 1)) → ℝ} (hss : IsSecretSharingPolymatroid Γ h) {α : ℝ} (hα : 0 < α) :
    IsSecretSharingPolymatroid Γ (α • h) ∧
      shareRatio hn (α • h) = shareRatio hn h ∧
      infoRate hn (α • h) = infoRate hn h := by
  have hss' : IsSecretSharingPolymatroid Γ (α • h) :=
    { isPolymatroid := hss.isPolymatroid.smul hα.le
      secret_pos := mul_pos hα hss.secret_pos
      reconstruct := fun X hX => by
        simp only [Pi.smul_apply, smul_eq_mul, hss.reconstruct X hX]
      secrecy := fun X hX => by
        simp only [Pi.smul_apply, smul_eq_mul, hss.secrecy X hX, mul_add] }
  have hmax : maxShare hn (α • h) = α * maxShare hn h := by
    apply le_antisymm
    · rw [maxShare_le_iff]
      exact fun i => mul_le_mul_of_nonneg_left (single_le_maxShare hn h i) hα.le
    · obtain ⟨i, hi⟩ := exists_eq_maxShare hn h
      calc α * maxShare hn h = (α • h) {i.castSucc} := by simp [hi]
        _ ≤ maxShare hn (α • h) := single_le_maxShare hn (α • h) i
  have hsr : shareRatio hn (α • h) = shareRatio hn h := by
    unfold shareRatio
    rw [hmax, Pi.smul_apply, smul_eq_mul]
    field_simp [hα.ne', hss.secret_pos.ne']
  have hir : infoRate hn (α • h) = infoRate hn h := by
    rw [infoRate_eq_inv_shareRatio, infoRate_eq_inv_shareRatio, hsr]
  exact ⟨hss', hsr, hir⟩

/-- Normalize a secret-sharing polymatroid to unit secret entropy `(h {secretIdx n})⁻¹ • h`,
preserving membership in `AlmostEntropicCone (n + 1)`. -/
theorem normalize_secretSharing (hn : 0 < n) {Γ : AccessStructure (Fin n)}
    {h : Finset (Fin (n + 1)) → ℝ} (hss : IsSecretSharingPolymatroid Γ h) :
    IsSecretSharingPolymatroid Γ ((h {secretIdx n})⁻¹ • h) ∧
      ((h {secretIdx n})⁻¹ • h) {secretIdx n} = 1 ∧
      shareRatio hn ((h {secretIdx n})⁻¹ • h) = shareRatio hn h ∧
      infoRate hn ((h {secretIdx n})⁻¹ • h) = infoRate hn h ∧
      (∀ i : Fin n, ((h {secretIdx n})⁻¹ • h) {i.castSucc} ≤ shareRatio hn h) ∧
      (h ∈ AlmostEntropicCone (n + 1) →
        (h {secretIdx n})⁻¹ • h ∈ AlmostEntropicCone (n + 1)) := by
  have hα : 0 < (h {secretIdx n})⁻¹ := inv_pos.mpr hss.secret_pos
  obtain ⟨hss', hsr, hir⟩ := scale_secretSharingPolymatroid hn hss hα
  have hs1 : ((h {secretIdx n})⁻¹ • h) {secretIdx n} = 1 :=
    inv_mul_cancel₀ hss.secret_pos.ne'
  refine ⟨hss', hs1, hsr, hir, ?_, fun halm => almostEntropicCone_smul_mem hα.le halm⟩
  intro i
  have hi := single_le_maxShare hn ((h {secretIdx n})⁻¹ • h) i
  rw [← hsr]
  unfold shareRatio
  rwa [hs1, div_one]

/-- Subadditivity of a polymatroid over `liftPart X` in terms of `maxShare`. -/
private theorem polymatroid_liftPart_le_card_mul_maxShare (hn : 0 < n)
    {h : Finset (Fin (n + 1)) → ℝ} (hpm : IsPolymatroid h) (X : Finset (Fin n)) :
    h (liftPart X) ≤ (X.card : ℝ) * maxShare hn h := by
  induction X using Finset.induction_on with
  | empty =>
      rw [liftPart_empty, hpm.empty_eq, Finset.card_empty, Nat.cast_zero, zero_mul]
  | @insert a s ha ih =>
      have hsm := hpm.submod (liftPart s) {a.castSucc}
      have hnn := hpm.nonneg (liftPart s ∩ {a.castSucc})
      have ha_le := single_le_maxShare hn h a
      rw [liftPart_insert, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      linarith

end PolymatroidFramework

/-! ## Section 2: Bridge from `AccessScheme` to `EntropicRegion` and `IsSecretSharingPolymatroid` -/

section AccessSchemeBridge

variable {n : ℕ} {Secret : Type u} {Key : Type v} {Share : Fin n → Type u}

/-- Combined `(n + 1)`-coordinate type family placing participant `i`'s share at `i.castSucc`
and the secret at `secretIdx n = Fin.last n`. -/
abbrev AccessScheme.varType (Secret : Type u) (Share : Fin n → Type u) :
    Fin (n + 1) → Type u :=
  Fin.lastCases Secret Share

instance AccessScheme.instFiniteVarType [Finite Secret] [∀ i, Finite (Share i)] :
    ∀ r : Fin (n + 1), Finite (AccessScheme.varType Secret Share r) :=
  Fin.lastCases (motive := fun r => Finite (AccessScheme.varType Secret Share r))
    (by simpa [AccessScheme.varType] using (inferInstance : Finite Secret))
    (fun i => by simpa [AccessScheme.varType] using (inferInstance : Finite (Share i)))

/-- Joint distribution of all `n` participant shares together with the secret under key source `P`
and secret prior `secretDist`. -/
@[expose] noncomputable def AccessScheme.jointShareSecretDist
    (scheme : AccessScheme Secret Key (Fin n) Share)
    (P : PMF Key) (secretDist : PMF Secret) :
    PMF (∀ r : Fin (n + 1), AccessScheme.varType Secret Share r) :=
  secretDist.bind fun m => P.map fun k =>
    Fin.lastCases (motive := AccessScheme.varType Secret Share)
      (cast (@Fin.lastCases_last n (fun _ => Type u) Secret Share).symm m)
      (fun i =>
        cast (@Fin.lastCases_castSucc n (fun _ => Type u) Secret Share i).symm (scheme.share k m i))

/-- The `(n + 1)`-variable Shannon entropy vector induced by an `AccessScheme` under key source `P`
and secret prior `secretDist`. -/
@[expose] noncomputable def AccessScheme.entVec [Finite Secret] [∀ i, Finite (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share)
    (P : PMF Key) (secretDist : PMF Secret) : Finset (Fin (n + 1)) → ℝ :=
  Cslib.Probability.PMF.entVec (scheme.jointShareSecretDist P secretDist)

/-- Every finite-alphabet `AccessScheme` induces an entropy vector in `EntropicRegion (n + 1)`. -/
theorem AccessScheme.entVec_mem_entropicRegion [Finite Secret] [∀ i, Finite (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share)
    (P : PMF Key) (secretDist : PMF Secret) :
    scheme.entVec P secretDist ∈ EntropicRegion (n + 1) :=
  Cslib.Probability.PMF.entVec_mem_entropicRegion (scheme.jointShareSecretDist P secretDist)

/-- The secret coordinate of `scheme.entVec P secretDist` has entropy `entropy secretDist`. -/
@[simp]
theorem AccessScheme.entVec_secret [Finite Secret] [∀ i, Finite (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share)
    (P : PMF Key) (secretDist : PMF Secret) :
    scheme.entVec P secretDist {secretIdx n} = entropy secretDist := by
  let e : AccessScheme.varType Secret Share (Fin.last n) ≃ Secret :=
    Equiv.cast (@Fin.lastCases_last n (fun _ => Type u) Secret Share)
  unfold AccessScheme.entVec
  rw [entVec_singleton]
  dsimp only [secretIdx]
  rw [← entropy_map_of_injective _ e.injective, PMF.map_comp]
  have hmap : (scheme.jointShareSecretDist P secretDist).map (e ∘ fun x => x (Fin.last n)) =
      secretDist := by
    have hfun : ∀ m : Secret,
        e (cast (@Fin.lastCases_last n (fun _ => Type u) Secret Share).symm m) = m :=
      fun m => by simp [e]
    simp [AccessScheme.jointShareSecretDist, Function.comp_def, hfun, PMF.map]
  rw [hmap]

/-- Each participant's share entropy is bounded by `Real.logb 2 (Fintype.card (Share i))`. -/
theorem AccessScheme.entVec_share_le_log_card [Finite Secret] [∀ i, Fintype (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share)
    (P : PMF Key) (secretDist : PMF Secret) (i : Fin n) :
    scheme.entVec P secretDist {i.castSucc} ≤ Real.logb 2 (Fintype.card (Share i)) := by
  let e : AccessScheme.varType Secret Share i.castSucc ≃ Share i :=
    Equiv.cast (@Fin.lastCases_castSucc n (fun _ => Type u) Secret Share i)
  unfold AccessScheme.entVec
  rw [entVec_singleton, ← entropy_map_of_injective _ e.injective]
  exact entropy_le_log_card _

private theorem AccessScheme.entVec_liftPart_eq [Finite Secret] [∀ i, Finite (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share)
    (P : PMF Key) (secretDist : PMF Secret) (X : Finset (Fin n)) :
    scheme.entVec P secretDist (liftPart X) =
      entropy ((jointSecretView P scheme.share X secretDist).map Prod.snd) := by
  let ν := scheme.jointShareSecretDist P secretDist
  let e : (∀ r : ↥(liftPart X), AccessScheme.varType Secret Share r.val) →
      (i : X) → Share i.val :=
    fun y i => cast (@Fin.lastCases_castSucc n (fun _ => Type u) Secret Share i.val)
      (y ⟨i.val.castSucc, (castSucc_mem_liftPart X i.val).mpr i.property⟩)
  have he : Function.Injective e := fun y z hyz => funext fun ⟨r, hr⟩ => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hr
    exact (Equiv.cast (@Fin.lastCases_castSucc n (fun _ => Type u) Secret Share i)).injective
      (congrFun hyz ⟨i, hi⟩)
  have hmap : ν.map (e ∘ (liftPart X).restrict) =
      (jointSecretView P scheme.share X secretDist).map Prod.snd := by
    unfold ν e AccessScheme.jointShareSecretDist jointSecretView AccessStructure.viewDistOf
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  unfold AccessScheme.entVec Cslib.Probability.PMF.entVec
  rw [← hmap, ← PMF.map_comp]
  exact (entropy_map_of_injective _ he).symm

private theorem AccessScheme.entVec_liftPart_union_secret_eq [Finite Secret]
    [∀ i, Finite (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share)
    (P : PMF Key) (secretDist : PMF Secret) (X : Finset (Fin n)) :
    scheme.entVec P secretDist (liftPart X ∪ {secretIdx n}) =
      entropy (jointSecretView P scheme.share X secretDist) := by
  let ν := scheme.jointShareSecretDist P secretDist
  let e : (∀ r : ↥(liftPart X ∪ {secretIdx n}), AccessScheme.varType Secret Share r.val) →
      Secret × ((i : X) → Share i.val) :=
    fun y => (cast (@Fin.lastCases_last n (fun _ => Type u) Secret Share)
        (y ⟨secretIdx n, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩),
      fun i => cast (@Fin.lastCases_castSucc n (fun _ => Type u) Secret Share i.val)
        (y ⟨i.val.castSucc,
          Finset.mem_union_left _ ((castSucc_mem_liftPart X i.val).mpr i.property)⟩))
  have he : Function.Injective e := fun y z hyz => funext fun ⟨r, hr⟩ => by
    rcases Finset.mem_union.mp hr with hrX | hrS
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hrX
      exact (Equiv.cast (@Fin.lastCases_castSucc n (fun _ => Type u) Secret Share i)).injective
        (congrFun (congrArg Prod.snd hyz) ⟨i, hi⟩)
    · obtain rfl := Finset.mem_singleton.mp hrS
      exact (Equiv.cast (@Fin.lastCases_last n (fun _ => Type u) Secret Share)).injective
        (congrArg Prod.fst hyz)
  have hmap : ν.map (e ∘ (liftPart X ∪ {secretIdx n}).restrict) =
      jointSecretView P scheme.share X secretDist := by
    unfold ν e AccessScheme.jointShareSecretDist jointSecretView AccessStructure.viewDistOf
      secretIdx
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def, cast_cast]
  unfold AccessScheme.entVec Cslib.Probability.PMF.entVec
  rw [← hmap, ← PMF.map_comp]
  exact (entropy_map_of_injective _ he).symm

/-- **Bridge Theorem (`AccessScheme.entVec_isSecretSharingPolymatroid`):**
Every finite-alphabet `AccessScheme` paired with a key source `P ∈ scheme.sources` and a
positive-entropy secret prior `secretDist` induces a secret-sharing polymatroid
`scheme.entVec P secretDist` for `scheme.access` inside `EntropicRegion (n + 1)`. -/
theorem AccessScheme.entVec_isSecretSharingPolymatroid [Finite Secret] [∀ i, Finite (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {secretDist : PMF Secret} (hpos : 0 < entropy secretDist) :
    IsSecretSharingPolymatroid scheme.access (scheme.entVec P secretDist) where
  isPolymatroid := entVec_isPolymatroid (scheme.jointShareSecretDist P secretDist)
  secret_pos := by rwa [scheme.entVec_secret]
  reconstruct X hX := by
    rw [scheme.entVec_liftPart_union_secret_eq, scheme.entVec_liftPart_eq]
    have hcond := scheme.conditionalEntropy_secret_given_view_eq_zero P hX secretDist
    unfold conditionalEntropy at hcond
    have hswap : entropy ((jointSecretView P scheme.share X secretDist).map Prod.swap) =
        entropy (jointSecretView P scheme.share X secretDist) :=
      entropy_map_of_injective _ Prod.swap_injective
    have hfst : ((jointSecretView P scheme.share X secretDist).map Prod.swap).map Prod.fst =
        (jointSecretView P scheme.share X secretDist).map Prod.snd := by
      rw [PMF.map_comp]
      rfl
    rw [hswap, hfst] at hcond
    linarith
  secrecy X hX := by
    rw [scheme.entVec_liftPart_union_secret_eq, scheme.entVec_liftPart_eq, scheme.entVec_secret]
    have hmi := scheme.mutualInfo_view_eq_zero hP hX secretDist
    rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy] at hmi
    unfold conditionalEntropy at hmi
    rw [map_fst_jointSecretView] at hmi
    linarith

/-- Concrete share-alphabet upper bound on `maxShare`: for any `AccessScheme` over finite
`Fintype` share alphabets, `maxShare` is bounded above by the maximum bit-length
`max_i Real.logb 2 (Fintype.card (Share i))`. -/
theorem AccessScheme.maxShare_le_max_log_card (hn : 0 < n) [Finite Secret]
    [∀ i, Fintype (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share) (P : PMF Key) (secretDist : PMF Secret) :
    maxShare hn (scheme.entVec P secretDist) ≤
      (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i => Real.logb 2 (Fintype.card (Share i))) := by
  rw [maxShare_le_iff]
  intro i
  exact (scheme.entVec_share_le_log_card P secretDist i).trans
    (Finset.le_sup' (f := fun j : Fin n => Real.logb 2 (Fintype.card (Share j)))
      (Finset.mem_univ i))

end AccessSchemeBridge

/-! ## Section 3: Polymatroidally Ideal (`κ`-Ideal) Secret Sharing -/

section PolymatroidalIdeal

/-- A *polymatroidally ideal* (`κ`-ideal) secret-sharing polymatroid achieves unit share ratio
`shareRatio hn h = 1`. Note that this is polymatroidal ideality (in the sense of
[CsirmazMatusPadro2024], Section 1, p. 2), which is weaker than entropic ideality when `h` is not
required to lie in `EntropicRegion (n + 1)`. -/
structure IsIdealSecretSharing {n : ℕ} (hn : 0 < n) (Γ : AccessStructure (Fin n))
    (h : Finset (Fin (n + 1)) → ℝ) : Prop where
  /-- Underlying secret-sharing polymatroid realization of `Γ`. -/
  isSecretSharing : IsSecretSharingPolymatroid Γ h
  /-- Unit share ratio `max_i H(S_i) / H(S) = 1`. -/
  shareRatio_eq_one : shareRatio hn h = 1

variable {n : ℕ} {hn : 0 < n} {Γ : AccessStructure (Fin n)} {h : Finset (Fin (n + 1)) → ℝ}

private theorem IsIdealSecretSharing.maxShare_eq_secret (hideal : IsIdealSecretSharing hn Γ h) :
    maxShare hn h = h {secretIdx n} :=
  (div_eq_one_iff_eq hideal.isSecretSharing.secret_pos.ne').mp hideal.shareRatio_eq_one

/-- In a polymatroidally ideal secret-sharing polymatroid, every relevant participant holds exact
unit share entropy `h {i.castSucc} = h {secretIdx n}`. -/
theorem IsIdealSecretSharing.share_eq_secret_of_relevant (hideal : IsIdealSecretSharing hn Γ h)
    {i : Fin n} (hrel : Γ.IsRelevant i) :
    h {i.castSucc} = h {secretIdx n} :=
  le_antisymm (hideal.maxShare_eq_secret ▸ single_le_maxShare hn h i)
    (secret_le_share_of_relevant hideal.isSecretSharing hrel)

/-- Every polymatroidally ideal secret-sharing polymatroid has unit information rate. -/
theorem IsIdealSecretSharing.infoRate_eq_one (hideal : IsIdealSecretSharing hn Γ h) :
    infoRate hn h = 1 := by
  rw [infoRate_eq_inv_shareRatio, hideal.shareRatio_eq_one, inv_one]

/-- In a polymatroidally ideal secret-sharing polymatroid, every coalition `X` has entropy at most
`(X.card : ℝ) * h {secretIdx n}`. -/
theorem IsIdealSecretSharing.liftPart_le_card_mul_secret (hideal : IsIdealSecretSharing hn Γ h)
    (X : Finset (Fin n)) :
    h (liftPart X) ≤ (X.card : ℝ) * h {secretIdx n} := by
  simpa [hideal.maxShare_eq_secret] using
    polymatroid_liftPart_le_card_mul_maxShare hn hideal.isSecretSharing.isPolymatroid X

end PolymatroidalIdeal

/-! ## Section 4: Csirmaz (`'97`) $\Omega(n / \log n)$ Lower Bound -/

section CsirmazLowerBound

/-- Embed `r : Fin d` into the `d`-element core `U` (`0 .. d - 1`) of Csirmaz's access structure
on `d + 2 ^ d` participants. -/
@[expose] def csirmazUIdx (d : ℕ) (r : Fin d) : Fin (d + 2 ^ d) :=
  ⟨r.val, Nat.lt_add_right _ r.isLt⟩

/-- Embed `j : Fin (2 ^ d)` into the chain `B` (`d .. d + 2 ^ d - 1`) of Csirmaz's access structure
on `d + 2 ^ d` participants. -/
@[expose] def csirmazBIdx (d : ℕ) (j : Fin (2 ^ d)) : Fin (d + 2 ^ d) :=
  ⟨d + j.val, by omega⟩

private def csirmazU (d : ℕ) : Finset (Fin (d + 2 ^ d)) :=
  Finset.univ.image (csirmazUIdx d)

/-- The `j`-th subset `U_j ⊆ U` encoded in reverse binary order by bitmask `2 ^ d - 1 - j`:
`j₁ < j₂` implies `¬ (U_{j₁} ⊆ U_{j₂})`. -/
@[expose] def csirmazMaskSub (d : ℕ) (j : Fin (2 ^ d)) : Finset (Fin (d + 2 ^ d)) :=
  ((Finset.univ : Finset (Fin d)).filter fun r =>
    ((2 ^ d - 1 - j.val) / 2 ^ r.val) % 2 = 1).image (csirmazUIdx d)

/-- Csirmaz's (`'97`) access structure on `n = d + 2 ^ d` participants: a coalition `X` is
authorized iff there exists `j : Fin (2 ^ d)` with `csirmazBIdx d j ∈ X` and
`csirmazMaskSub d j ⊆ X`. -/
@[expose] def csirmazAccess (d : ℕ) : AccessStructure (Fin (d + 2 ^ d)) where
  authorized X := ∃ j : Fin (2 ^ d), csirmazBIdx d j ∈ X ∧ csirmazMaskSub d j ⊆ X
  mono _ _ hXY := fun ⟨j, hj, hsub⟩ => ⟨j, hXY hj, hsub.trans hXY⟩

/-- `csirmazAccess d` is nontrivial for every `d : ℕ`. -/
theorem csirmazAccess_isNontrivial (d : ℕ) : (csirmazAccess d).IsNontrivial :=
  ⟨fun ⟨_, hj, _⟩ => Finset.notMem_empty _ hj,
   ⟨⟨0, pow_pos (by norm_num) d⟩, Finset.mem_univ _, Finset.subset_univ _⟩⟩

private theorem csirmazUIdx_ne_BIdx (d : ℕ) (r : Fin d) (j : Fin (2 ^ d)) :
    csirmazUIdx d r ≠ csirmazBIdx d j := by
  intro h
  have := congrArg Fin.val h
  dsimp [csirmazUIdx, csirmazBIdx] at this
  omega

private theorem csirmazUIdx_inj (d : ℕ) : Function.Injective (csirmazUIdx d) :=
  fun _ _ h => Fin.ext (by simpa [csirmazUIdx] using congrArg Fin.val h)

private theorem csirmazBIdx_inj (d : ℕ) : Function.Injective (csirmazBIdx d) := by
  intro j₁ j₂ h
  have hval := congrArg Fin.val h
  dsimp [csirmazBIdx] at hval
  exact Fin.ext (by omega)

private theorem nat_le_of_bits_le : ∀ {d m₁ m₂ : ℕ}, m₁ < 2 ^ d → m₂ < 2 ^ d →
    (∀ r < d, (m₁ / 2 ^ r) % 2 = 1 → (m₂ / 2 ^ r) % 2 = 1) → m₁ ≤ m₂
  | 0, _, _, h1, h2, _ => by omega
  | k + 1, m₁, m₂, h1, h2, hbits => by
      have hq : m₁ / 2 ≤ m₂ / 2 := nat_le_of_bits_le
        (Nat.div_lt_of_lt_mul (pow_succ' 2 k ▸ h1))
        (Nat.div_lt_of_lt_mul (pow_succ' 2 k ▸ h2)) fun r hr hb => by
          rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hb
          simpa [Nat.div_div_eq_div_mul, ← pow_succ'] using hbits (r + 1) (by omega) hb
      have h0 : m₁ % 2 = 1 → m₂ % 2 = 1 := by simpa using hbits 0 (Nat.zero_lt_succ k)
      omega

private theorem csirmazMaskSub_not_subset {d : ℕ} {j₁ j₂ : Fin (2 ^ d)} (hlt : j₁.val < j₂.val) :
    ¬ csirmazMaskSub d j₁ ⊆ csirmazMaskSub d j₂ := by
  intro hsub
  have hle : 2 ^ d - 1 - j₁.val ≤ 2 ^ d - 1 - j₂.val :=
    nat_le_of_bits_le (d := d) (by omega) (by omega) fun r hr hbit => by
      have hmem := hsub (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨r, hr⟩, hbit⟩))
      rcases Finset.mem_image.mp hmem with ⟨r', hr', heq⟩
      obtain rfl := csirmazUIdx_inj d heq
      exact (Finset.mem_filter.mp hr').2
  omega

private def csirmazPrefixB (d k : ℕ) : Finset (Fin (d + 2 ^ d)) :=
  ((Finset.univ : Finset (Fin (2 ^ d))).filter fun j => j.val < k).image (csirmazBIdx d)

private theorem csirmazPrefixB_mono (d k : ℕ) : csirmazPrefixB d k ⊆ csirmazPrefixB d (k + 1) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp hj).2⟩)

private theorem csirmazPrefixB_disjoint_U (d k : ℕ) :
    Disjoint (csirmazPrefixB d k) (csirmazU d) := by
  rw [Finset.disjoint_left]
  intro x hxB hxU
  rcases Finset.mem_image.mp hxB with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp hxU with ⟨r, _, hEq⟩
  exact csirmazUIdx_ne_BIdx d r j hEq

private theorem csirmazMaskSub_subset_U (d : ℕ) (j : Fin (2 ^ d)) :
    csirmazMaskSub d j ⊆ csirmazU d := fun _ hx => by
  rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_univ r)

private theorem csirmazPrefixB_union_mask_not_authorized {d k : ℕ} (hk : k < 2 ^ d) :
    ¬ (csirmazAccess d).authorized (csirmazPrefixB d k ∪ csirmazMaskSub d ⟨k, hk⟩) := by
  rintro ⟨j, hj, hsub⟩
  have hB_notU : csirmazBIdx d j ∉ csirmazU d := by
    simp [csirmazU, csirmazUIdx_ne_BIdx]
  have hjB : csirmazBIdx d j ∈ csirmazPrefixB d k :=
    (Finset.mem_union.mp hj).resolve_right fun h => hB_notU (csirmazMaskSub_subset_U d _ h)
  rcases Finset.mem_image.mp hjB with ⟨j', hj', hEq⟩
  obtain rfl := csirmazBIdx_inj d hEq
  have hdisj : Disjoint (csirmazMaskSub d j') (csirmazPrefixB d k) :=
    (csirmazPrefixB_disjoint_U d k).symm.mono_left (csirmazMaskSub_subset_U d j')
  exact csirmazMaskSub_not_subset (Finset.mem_filter.mp hj').2
    fun x hx => (Finset.mem_union.mp (hsub hx)).resolve_left (Finset.disjoint_left.mp hdisj hx)

private theorem csirmaz_step_submod_sets {d k : ℕ} (hk : k < 2 ^ d) :
    liftPart (csirmazPrefixB d (k + 1)) ∪
        liftPart (csirmazPrefixB d k ∪ csirmazMaskSub d ⟨k, hk⟩) =
      liftPart (csirmazPrefixB d (k + 1) ∪ csirmazMaskSub d ⟨k, hk⟩) ∧
    liftPart (csirmazPrefixB d (k + 1)) ∩
        liftPart (csirmazPrefixB d k ∪ csirmazMaskSub d ⟨k, hk⟩) =
      liftPart (csirmazPrefixB d k) ∧
    (liftPart (csirmazPrefixB d (k + 1) ∪ csirmazMaskSub d ⟨k, hk⟩) ∪ {secretIdx (d + 2 ^ d)}) ∪
        (liftPart (csirmazPrefixB d k ∪ csirmazU d) ∪ {secretIdx (d + 2 ^ d)}) =
      liftPart (csirmazPrefixB d (k + 1) ∪ csirmazU d) ∪ {secretIdx (d + 2 ^ d)} ∧
    (liftPart (csirmazPrefixB d (k + 1) ∪ csirmazMaskSub d ⟨k, hk⟩) ∪ {secretIdx (d + 2 ^ d)}) ∩
        (liftPart (csirmazPrefixB d k ∪ csirmazU d) ∪ {secretIdx (d + 2 ^ d)}) =
      liftPart (csirmazPrefixB d k ∪ csirmazMaskSub d ⟨k, hk⟩) ∪ {secretIdx (d + 2 ^ d)} := by
  have hBk := csirmazPrefixB_mono d k
  have hUk := csirmazMaskSub_subset_U d ⟨k, hk⟩
  have hdisj := csirmazPrefixB_disjoint_U d (k + 1)
  have h1 : csirmazPrefixB d (k + 1) ∪ (csirmazPrefixB d k ∪ csirmazMaskSub d ⟨k, hk⟩) =
      csirmazPrefixB d (k + 1) ∪ csirmazMaskSub d ⟨k, hk⟩ := by
    rw [← Finset.union_assoc, Finset.union_eq_left.mpr hBk]
  have h2 : csirmazPrefixB d (k + 1) ∩ (csirmazPrefixB d k ∪ csirmazMaskSub d ⟨k, hk⟩) =
      csirmazPrefixB d k := by
    rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hBk,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hUk), Finset.union_empty]
  have h3 : (csirmazPrefixB d (k + 1) ∪ csirmazMaskSub d ⟨k, hk⟩) ∪
      (csirmazPrefixB d k ∪ csirmazU d) = csirmazPrefixB d (k + 1) ∪ csirmazU d := by
    rw [Finset.union_union_union_comm, Finset.union_eq_left.mpr hBk, Finset.union_eq_right.mpr hUk]
  have h4 : (csirmazPrefixB d (k + 1) ∪ csirmazMaskSub d ⟨k, hk⟩) ∩
      (csirmazPrefixB d k ∪ csirmazU d) = csirmazPrefixB d k ∪ csirmazMaskSub d ⟨k, hk⟩ := by
    rw [Finset.union_inter_distrib_right, Finset.inter_union_distrib_left,
      Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hBk,
      Finset.disjoint_iff_inter_eq_empty.mp hdisj,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono hUk hBk),
      Finset.inter_eq_left.mpr hUk, Finset.union_empty, Finset.empty_union]
  refine ⟨by rw [← liftPart_union, h1], by rw [← liftPart_inter, h2], ?_, ?_⟩
  · rw [Finset.union_union_union_comm, Finset.union_self, ← liftPart_union, h3]
  · rw [← Finset.inter_union_distrib_right, ← liftPart_inter, h4]

private theorem csirmaz_telescope_step {d k : ℕ} (hk : k < 2 ^ d)
    {h : Finset (Fin (d + 2 ^ d + 1)) → ℝ}
    (hss : IsSecretSharingPolymatroid (csirmazAccess d) h) :
    h {secretIdx (d + 2 ^ d)} ≤
      (h (liftPart (csirmazPrefixB d (k + 1))) - h (liftPart (csirmazPrefixB d k))) -
      (h (liftPart (csirmazPrefixB d (k + 1) ∪ csirmazU d) ∪ {secretIdx (d + 2 ^ d)}) -
        h (liftPart (csirmazPrefixB d k ∪ csirmazU d) ∪ {secretIdx (d + 2 ^ d)})) := by
  let jk : Fin (2 ^ d) := ⟨k, hk⟩
  have hmem : csirmazBIdx d jk ∈ csirmazPrefixB d (k + 1) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self k⟩)
  have hyes : (csirmazAccess d).authorized (csirmazPrefixB d (k + 1) ∪ csirmazMaskSub d jk) :=
    ⟨jk, Finset.mem_union_left _ hmem, Finset.subset_union_right⟩
  have hsec := hss.secrecy _ (csirmazPrefixB_union_mask_not_authorized hk)
  have hrec := hss.reconstruct _ hyes
  obtain ⟨hu1, hi1, hu2, hi2⟩ := csirmaz_step_submod_sets hk
  have hsm1 := hss.isPolymatroid.submod (liftPart (csirmazPrefixB d (k + 1)))
    (liftPart (csirmazPrefixB d k ∪ csirmazMaskSub d jk))
  have hsm2 := hss.isPolymatroid.submod
    (liftPart (csirmazPrefixB d (k + 1) ∪ csirmazMaskSub d jk) ∪ {secretIdx (d + 2 ^ d)})
    (liftPart (csirmazPrefixB d k ∪ csirmazU d) ∪ {secretIdx (d + 2 ^ d)})
  rw [hu1, hi1] at hsm1
  rw [hu2, hi2] at hsm2
  linarith

private theorem csirmaz_core_entropy_lower_bound (d : ℕ)
    {h : Finset (Fin (d + 2 ^ d + 1)) → ℝ}
    (hss : IsSecretSharingPolymatroid (csirmazAccess d) h) :
    ((2 ^ d - 1 : ℕ) : ℝ) * h {secretIdx (d + 2 ^ d)} ≤ h (liftPart (csirmazU d)) := by
  have htel : ∀ m : ℕ, m ≤ 2 ^ d →
      (m : ℝ) * h {secretIdx (d + 2 ^ d)} ≤
        (h (liftPart (csirmazPrefixB d m)) - h (liftPart (csirmazPrefixB d 0))) -
        (h (liftPart (csirmazPrefixB d m ∪ csirmazU d) ∪ {secretIdx (d + 2 ^ d)}) -
          h (liftPart (csirmazPrefixB d 0 ∪ csirmazU d) ∪ {secretIdx (d + 2 ^ d)})) := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
        have h1 := ih (by omega)
        have h2 := csirmaz_telescope_step (show k < 2 ^ d by omega) hss
        rw [Nat.cast_add, Nat.cast_one]
        linarith
  have hfull := htel (2 ^ d) le_rfl
  have hB0 : csirmazPrefixB d 0 = ∅ := by simp [csirmazPrefixB]
  have hU_sec := hss.secrecy (csirmazU d) fun ⟨j, hj, _⟩ => by
    rcases Finset.mem_image.mp hj with ⟨r, _, hEq⟩
    exact csirmazUIdx_ne_BIdx d r j hEq
  have hmono_top := hss.isPolymatroid.mono
    (show liftPart (csirmazPrefixB d (2 ^ d)) ⊆
        liftPart (csirmazPrefixB d (2 ^ d) ∪ csirmazU d) ∪ {secretIdx (d + 2 ^ d)} from
      (Finset.map_subset_map.mpr Finset.subset_union_left).trans Finset.subset_union_left)
  rw [hB0, liftPart_empty, hss.isPolymatroid.empty_eq, Finset.empty_union, hU_sec] at hfull
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one]
  linarith

/-- **Csirmaz (`'97`) $\Omega(n / \log n)$ Secret-Sharing Lower Bound:**
For every `d ≥ 1` and every Shannon polymatroid `h` realizing `csirmazAccess d` on `n = d + 2 ^ d`
participants, `((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ) ≤ shareRatio` and
`infoRate ≤ (d : ℝ) / ((2 ^ d - 1 : ℕ) : ℝ)` ([Csirmaz1997], consulted via
[CsirmazMatusPadro2024], Section 1, p. 2). -/
theorem csirmaz_shareRatio_lower_bound {d : ℕ} (hd : 1 ≤ d)
    {h : Finset (Fin (d + 2 ^ d + 1)) → ℝ}
    (hss : IsSecretSharingPolymatroid (csirmazAccess d) h) :
    ((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ) ≤
        shareRatio (Nat.add_pos_right d (Nat.two_pow_pos d)) h ∧
      infoRate (Nat.add_pos_right d (Nat.two_pow_pos d)) h ≤
        (d : ℝ) / ((2 ^ d - 1 : ℕ) : ℝ) := by
  have hn : 0 < d + 2 ^ d := Nat.add_pos_right d (Nat.two_pow_pos d)
  -- Compare the telescoping core lower bound against subadditivity over the `d`-element core `U`.
  have hU_lb := csirmaz_core_entropy_lower_bound d hss
  have hU_card : (csirmazU d).card = d := by
    rw [csirmazU, Finset.card_image_of_injective _ (csirmazUIdx_inj d), Finset.card_univ,
      Fintype.card_fin]
  have hU_ub : h (liftPart (csirmazU d)) ≤ (d : ℝ) * maxShare hn h := by
    simpa [hU_card] using
      polymatroid_liftPart_le_card_mul_maxShare hn hss.isPolymatroid (csirmazU d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h2d_sub_pos : (0 : ℝ) < ((2 ^ d - 1 : ℕ) : ℝ) := by
    have h2 : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
    exact_mod_cast (show 0 < 2 ^ d - 1 by omega)
  have hratio : ((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ) ≤ shareRatio hn h := by
    unfold shareRatio
    rw [div_le_div_iff₀ hd_pos hss.secret_pos]
    linarith
  -- Deduce the reciprocal information-rate upper bound from `hratio`.
  have hmax_pos : 0 < maxShare hn h := by
    have : (0 : ℝ) < ((2 ^ d - 1 : ℕ) : ℝ) * h {secretIdx (d + 2 ^ d)} :=
      mul_pos h2d_sub_pos hss.secret_pos
    nlinarith
  have hrate : infoRate hn h ≤ (d : ℝ) / ((2 ^ d - 1 : ℕ) : ℝ) := by
    rw [← inv_div]
    exact (infoRate_le_iff_le_shareRatio hn h hss.secret_pos hmax_pos
      (div_pos h2d_sub_pos hd_pos)).mpr hratio
  exact ⟨hratio, hrate⟩

/-- Concrete `AccessScheme` corollary of Csirmaz's lower bound: every finite-alphabet
`AccessScheme` realizing `csirmazAccess d` (`d ≥ 1`) with key source `P ∈ scheme.sources` and
positive-entropy secret prior `secretDist` must assign some participant a share alphabet satisfying
`((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ) * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i))`. -/
theorem AccessScheme.csirmaz_exists_large_share {d : ℕ} (hd : 1 ≤ d) {Secret : Type u}
    {Key : Type v} {Share : Fin (d + 2 ^ d) → Type u} [Finite Secret] [∀ i, Fintype (Share i)]
    (scheme : AccessScheme Secret Key (Fin (d + 2 ^ d)) Share)
    (hacc : scheme.access = csirmazAccess d)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {secretDist : PMF Secret} (hpos : 0 < entropy secretDist) :
    ∃ i : Fin (d + 2 ^ d),
      ((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ) * entropy secretDist ≤
        Real.logb 2 (Fintype.card (Share i)) := by
  have hn : 0 < d + 2 ^ d := Nat.add_pos_right d (Nat.two_pow_pos d)
  have hss : IsSecretSharingPolymatroid (csirmazAccess d) (scheme.entVec P secretDist) :=
    hacc ▸ scheme.entVec_isSecretSharingPolymatroid hP hpos
  have hratio := (csirmaz_shareRatio_lower_bound hd hss).1
  unfold shareRatio at hratio
  rw [scheme.entVec_secret, le_div_iff₀ hpos] at hratio
  obtain ⟨i, hi⟩ := exists_eq_maxShare hn (scheme.entVec P secretDist)
  exact ⟨i, hratio.trans (hi ▸ scheme.entVec_share_le_log_card P secretDist i)⟩

end CsirmazLowerBound

/-! ## Section 5: Csirmaz (`'97`) Universal Shannon Ceiling $\sigma \le n$ -/

section CsirmazShannonCeiling

/-- The `1`-bit pair polymatroid on `Fin (n + 1)` supported on participants `{i, j}`: equals `1`
iff `i.castSucc ∈ S ∨ j.castSucc ∈ S`, else `0`. -/
@[expose] def pairBit {n : ℕ} (i j : Fin n) : Finset (Fin (n + 1)) → ℝ :=
  fun S => if i.castSucc ∈ S ∨ j.castSucc ∈ S then 1 else 0

/-- Every `pairBit i j` lies in `SubspaceRankCone (n + 1)`, realized by `1`-dimensional subspaces
over `ZMod 2`. -/
theorem pairBit_mem_subspaceRankCone {n : ℕ} (i j : Fin n) :
    pairBit i j ∈ SubspaceRankCone (n + 1) := by
  let W : Fin (n + 1) → Submodule (ZMod 2) (Fin 1 → ZMod 2) := fun k =>
    if k = i.castSucc ∨ k = j.castSucc then ⊤ else ⊥
  refine IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 1, W, ?_⟩
  funext S
  unfold pairBit subspaceRankVec
  by_cases hmem : i.castSucc ∈ S ∨ j.castSucc ∈ S
  · simp only [hmem, ↓reduceIte]
    have htop : (⨆ k ∈ S, W k) = ⊤ := top_unique <| by
      rcases hmem with hi | hj
      · exact (by simp [W] : (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) ≤ W i.castSucc).trans
          (le_biSup W hi)
      · exact (by simp [W] : (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) ≤ W j.castSucc).trans
          (le_biSup W hj)
    rw [htop, finrank_top, Module.finrank_fin_fun]
    norm_num
  · simp only [hmem, ↓reduceIte]
    have hbot : (⨆ k ∈ S, W k) = ⊥ := eq_bot_iff.mpr <| iSup₂_le fun k hk => by
      have hne : ¬ (k = i.castSucc ∨ k = j.castSucc) := fun h =>
        h.elim (fun e => hmem (Or.inl (e ▸ hk))) (fun e => hmem (Or.inr (e ▸ hk)))
      simp [W, hne]
    rw [hbot, finrank_bot]
    norm_num

/-- Strictly ordered participant pairs `(i, j) ∈ Fin n × Fin n` with `i < j`. -/
@[expose] def pairsLT (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2

/-- The universal pair-sum polymatroid `S ↦ ∑_{i < j} pairBit i j S` on `Fin (n + 1)`. -/
@[expose] def pairSumVec (n : ℕ) : Finset (Fin (n + 1)) → ℝ :=
  fun S => ∑ p ∈ pairsLT n, pairBit p.1 p.2 S

/-- `pairSumVec n` lies in `SubspaceRankCone (n + 1)`. -/
theorem pairSumVec_mem_subspaceRankCone (n : ℕ) : pairSumVec n ∈ SubspaceRankCone (n + 1) :=
  subspaceRankCone_sum_mem (pairsLT n) fun p _ => pairBit_mem_subspaceRankCone p.1 p.2

/-- `pairSumVec n` is a Shannon polymatroid. -/
theorem pairSumVec_isPolymatroid (n : ℕ) : IsPolymatroid (pairSumVec n) :=
  (subspaceRankCone_subset_ingletonCone (n + 1) (pairSumVec_mem_subspaceRankCone n)).1

theorem pairSumVec_insert_secret (n : ℕ) (S : Finset (Fin (n + 1))) :
    pairSumVec n (S ∪ {secretIdx n}) = pairSumVec n S := by
  unfold pairSumVec
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold pairBit
  simp [castSucc_ne_secretIdx]

theorem pairSumVec_secret (n : ℕ) : pairSumVec n {secretIdx n} = 0 := by
  unfold pairSumVec
  refine Finset.sum_eq_zero fun p _ => ?_
  unfold pairBit
  simp [castSucc_ne_secretIdx]

/-- On every participant singleton `{i.castSucc}`, `pairSumVec n {i.castSucc} = (n - 1 : ℕ)`. -/
theorem pairSumVec_singleton (n : ℕ) (i : Fin n) :
    pairSumVec n {i.castSucc} = ((n - 1 : ℕ) : ℝ) := by
  unfold pairSumVec pairBit
  simp only [Finset.mem_singleton, Fin.castSucc_inj]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  let F := (pairsLT n).filter fun p : Fin n × Fin n => p.1 = i ∨ p.2 = i
  -- Biject ordered pairs incident to `i` with the `n - 1` other participants `univ.erase i`.
  have hcard : F.card = (Finset.univ.erase i).card := by
    refine Finset.card_bij (fun p _ => if p.1 = i then p.2 else p.1) ?_ ?_ ?_
    · intro p hp
      simp only [F, pairsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_erase]
      rcases hp.2 with rfl | rfl
      · simp [hp.1.ne']
      · simp [hp.1.ne]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [F, pairsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases hp₁.2 with h1 | h1 <;> rcases hp₂.2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq
        exact Prod.ext (h1.trans h2.symm) heq
      · simp only [h1, show p₂.1 ≠ i from h2 ▸ hp₂.1.ne, ↓reduceIte] at heq
        exact absurd (lt_trans (h2 ▸ hp₂.1) (heq ▸ h1 ▸ hp₁.1)) (lt_irrefl _)
      · simp only [show p₁.1 ≠ i from h1 ▸ hp₁.1.ne, h2, ↓reduceIte] at heq
        exact absurd (lt_trans (h1 ▸ hp₁.1) (heq.symm ▸ h2 ▸ hp₂.1)) (lt_irrefl _)
      · simp only [show p₁.1 ≠ i from h1 ▸ hp₁.1.ne, show p₂.1 ≠ i from h2 ▸ hp₂.1.ne,
          ↓reduceIte] at heq
        exact Prod.ext heq (h1.trans h2.symm)
    · intro j hj
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hji | hij
      · exact ⟨(j, i), by simp [F, pairsLT, hji], by simp [hji.ne]⟩
      · exact ⟨(i, j), by simp [F, pairsLT, hij], by simp⟩
  change (F.card : ℝ) = ((n - 1 : ℕ) : ℝ)
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

variable {n : ℕ}

open Classical in
/-- Access-structure indicator `δ_Γ(S) := 1` if `secretIdx n ∈ S ∨ Γ.authorized (projPart S)`,
else `0`. -/
@[expose] noncomputable def deltaAccessVec (Γ : AccessStructure (Fin n)) :
    Finset (Fin (n + 1)) → ℝ :=
  fun S => if secretIdx n ∈ S ∨ Γ.authorized (projPart S) then 1 else 0

theorem deltaAccessVec_mono (Γ : AccessStructure (Fin n)) {S T : Finset (Fin (n + 1))}
    (hST : S ⊆ T) : deltaAccessVec Γ S ≤ deltaAccessVec Γ T := by
  classical
  unfold deltaAccessVec
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    exact h2 (h1.elim (fun hs => Or.inl (hST hs))
      (fun ha => Or.inr (Γ.mono (projPart_mono hST) ha)))
  · norm_num
  · exact le_rfl

theorem deltaAccessVec_bounds (Γ : AccessStructure (Fin n)) (S : Finset (Fin (n + 1))) :
    0 ≤ deltaAccessVec Γ S ∧ deltaAccessVec Γ S ≤ 1 := by
  classical
  unfold deltaAccessVec
  split_ifs <;> norm_num

private theorem deltaAccessVec_submod_of_subset (Γ : AccessStructure (Fin n))
    {S T : Finset (Fin (n + 1))} (hST : projPart S ⊆ projPart T) :
    deltaAccessVec Γ (S ∪ T) + deltaAccessVec Γ (S ∩ T) ≤
      deltaAccessVec Γ S + deltaAccessVec Γ T := by
  classical
  dsimp only [deltaAccessVec]
  rw [projPart_union, projPart_inter, Finset.union_eq_right.mpr hST, Finset.inter_eq_left.mpr hST]
  by_cases hsS : secretIdx n ∈ S <;> by_cases hsT : secretIdx n ∈ T
  · simp [hsS, hsT]
  · by_cases hS : Γ.authorized (projPart S)
    · have hT : Γ.authorized (projPart T) := Γ.mono hST hS
      simp [hsS, hsT, hS, hT]
    · by_cases hT : Γ.authorized (projPart T) <;> simp [hsS, hsT, hS, hT]
  · simp [hsS, hsT]
    linarith
  · simp only [Finset.mem_union, Finset.mem_inter, hsS, hsT, or_self, and_self, false_or]
    linarith

private theorem pairSumVec_submod_gap_of_incomp {S T : Finset (Fin (n + 1))}
    (hST : ¬ projPart S ⊆ projPart T) (hTS : ¬ projPart T ⊆ projPart S) :
    pairSumVec n (S ∪ T) + pairSumVec n (S ∩ T) + 1 ≤ pairSumVec n S + pairSumVec n T := by
  -- Extract witnesses `i ∈ projPart S \ projPart T` and `j ∈ projPart T \ projPart S`.
  rw [Finset.not_subset] at hST hTS
  rcases hST with ⟨i, hiS, hiT⟩
  rcases hTS with ⟨j, hjT, hjS⟩
  have hij_ne : i ≠ j := fun h => hiT (h ▸ hjT)
  let p₀ : Fin n × Fin n := if i < j then (i, j) else (j, i)
  have hp₀_mem : p₀ ∈ pairsLT n := by
    unfold pairsLT p₀
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · simp [hlt]
    · simp [not_lt.mpr hgt.le, hgt]
  -- The separating pair `p₀` contributes strict submodularity slack `+1`.
  have hp₀_gap : pairBit p₀.1 p₀.2 (S ∪ T) + pairBit p₀.1 p₀.2 (S ∩ T) + 1 =
      pairBit p₀.1 p₀.2 S + pairBit p₀.1 p₀.2 T := by
    have hiS' : i.castSucc ∈ S := (mem_projPart S i).mp hiS
    have hiT' : i.castSucc ∉ T := fun h => hiT ((mem_projPart T i).mpr h)
    have hjT' : j.castSucc ∈ T := (mem_projPart T j).mp hjT
    have hjS' : j.castSucc ∉ S := fun h => hjS ((mem_projPart S j).mpr h)
    unfold p₀ pairBit
    split_ifs <;> simp_all
  -- All remaining pairs in `pairsLT n` are submodular; sum them with `p₀`.
  have hterm : ∀ p ∈ pairsLT n,
      pairBit p.1 p.2 (S ∪ T) + pairBit p.1 p.2 (S ∩ T) ≤
        pairBit p.1 p.2 S + pairBit p.1 p.2 T := fun p _ =>
    (subspaceRankCone_subset_ingletonCone (n + 1)
      (pairBit_mem_subspaceRankCone p.1 p.2)).1.submod S T
  have h1 := Finset.add_sum_erase (pairsLT n)
    (fun p => pairBit p.1 p.2 (S ∪ T) + pairBit p.1 p.2 (S ∩ T)) hp₀_mem
  have h2 := Finset.add_sum_erase (pairsLT n)
    (fun p => pairBit p.1 p.2 S + pairBit p.1 p.2 T) hp₀_mem
  have hrest : ∑ p ∈ (pairsLT n).erase p₀,
      (pairBit p.1 p.2 (S ∪ T) + pairBit p.1 p.2 (S ∩ T)) ≤
      ∑ p ∈ (pairsLT n).erase p₀, (pairBit p.1 p.2 S + pairBit p.1 p.2 T) :=
    Finset.sum_le_sum fun p hp => hterm p (Finset.mem_of_mem_erase hp)
  unfold pairSumVec
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  linarith

/-- Csirmaz / Beimel–Orlov linear-share polymatroid family `c • pairSumVec n + deltaAccessVec Γ`.
For any `c ≥ 1` and any access structure `Γ` with `¬ Γ.authorized ∅`, it realizes `Γ` with
`shareRatio ≤ c * n`. -/
@[expose] noncomputable def boVec (c : ℝ) (Γ : AccessStructure (Fin n)) :
    Finset (Fin (n + 1)) → ℝ :=
  fun S => c * pairSumVec n S + deltaAccessVec Γ S

/-- Evaluating `boVec c Γ` on the secret singleton always yields `1`. -/
@[simp]
theorem boVec_secret (c : ℝ) (Γ : AccessStructure (Fin n)) :
    boVec c Γ {secretIdx n} = 1 := by
  unfold boVec deltaAccessVec
  rw [pairSumVec_secret, mul_zero, zero_add]
  simp

/-- For every `c ≥ 1` and every `Γ` with `¬ Γ.authorized ∅`, `boVec c Γ` is a secret-sharing
polymatroid for `Γ`. -/
theorem boVec_isSecretSharingPolymatroid {c : ℝ} (hc : 1 ≤ c)
    {Γ : AccessStructure (Fin n)} (hempty : ¬ Γ.authorized ∅) :
    IsSecretSharingPolymatroid Γ (boVec c Γ) := by
  classical
  have hpmW := pairSumVec_isPolymatroid n
  have hc0 : 0 ≤ c := by linarith
  refine
    { isPolymatroid :=
        { empty_eq := by
            unfold boVec deltaAccessVec
            rw [hpmW.empty_eq, mul_zero, zero_add]
            simp [projPart, hempty]
          mono := fun {S T} hST => by
            unfold boVec
            linarith [mul_le_mul_of_nonneg_left (hpmW.mono hST) hc0, deltaAccessVec_mono Γ hST]
          submod := fun S T => by
            unfold boVec
            by_cases hST : projPart S ⊆ projPart T
            · linarith [mul_le_mul_of_nonneg_left (hpmW.submod S T) hc0,
                deltaAccessVec_submod_of_subset Γ hST]
            · by_cases hTS : projPart T ⊆ projPart S
              · have hd := deltaAccessVec_submod_of_subset Γ hTS
                rw [Finset.union_comm, Finset.inter_comm] at hd
                linarith [mul_le_mul_of_nonneg_left (hpmW.submod S T) hc0]
              · -- Non-comparable projections: `pairSumVec` contributes slack ≥ 1, absorbing `δ_Γ`.
                have hW := pairSumVec_submod_gap_of_incomp hST hTS
                have hd : deltaAccessVec Γ (S ∪ T) + deltaAccessVec Γ (S ∩ T) ≤
                    deltaAccessVec Γ S + deltaAccessVec Γ T + 1 := by
                  linarith [(deltaAccessVec_bounds Γ (S ∪ T)).2, (deltaAccessVec_bounds Γ T).1,
                    deltaAccessVec_mono Γ (Finset.inter_subset_left (s₁ := S) (s₂ := T))]
                nlinarith }
      secret_pos := boVec_secret c Γ ▸ zero_lt_one
      reconstruct := fun X hX => by
        unfold boVec deltaAccessVec
        rw [pairSumVec_insert_secret, projPart_liftPart_union_secret, projPart_liftPart]
        simp [hX]
      secrecy := fun X hX => by
        unfold boVec deltaAccessVec
        rw [pairSumVec_insert_secret, pairSumVec_secret, mul_zero, zero_add,
          projPart_liftPart_union_secret, projPart_liftPart]
        simp [hX, secretIdx_notMem_liftPart] }

/-- Explicit linear share-ratio upper bound and reciprocal information-rate lower bound for
`boVec c Γ`. -/
theorem boVec_shareRatio_le (hn : 0 < n) {c : ℝ} (hc : 1 ≤ c)
    {Γ : AccessStructure (Fin n)} (huniv : Γ.authorized Finset.univ) :
    shareRatio hn (boVec c Γ) ≤ c * (n : ℝ) ∧
      (1 : ℝ) / (c * (n : ℝ)) ≤ infoRate hn (boVec c Γ) := by
  have hmax : maxShare hn (boVec c Γ) ≤ c * (n : ℝ) := by
    rw [maxShare_le_iff]
    intro i
    unfold boVec
    rw [pairSumVec_singleton n i, Nat.cast_sub hn, Nat.cast_one]
    have hd := (deltaAccessVec_bounds Γ {i.castSucc}).2
    nlinarith
  have hsr : shareRatio hn (boVec c Γ) ≤ c * (n : ℝ) := by
    unfold shareRatio
    rwa [boVec_secret, div_one]
  refine ⟨hsr, ?_⟩
  have hcn_pos : 0 < c * (n : ℝ) := mul_pos (by linarith) (by exact_mod_cast hn)
  have hsr_pos : 0 < shareRatio hn (boVec c Γ) := by
    unfold shareRatio
    rw [boVec_secret, div_one]
    have hi : c * pairSumVec n {(⟨0, hn⟩ : Fin n).castSucc} +
        deltaAccessVec Γ {(⟨0, hn⟩ : Fin n).castSucc} ≤ maxShare hn (boVec c Γ) :=
      single_le_maxShare hn (boVec c Γ) ⟨0, hn⟩
    rw [pairSumVec_singleton n ⟨0, hn⟩] at hi
    have hd0 := (deltaAccessVec_bounds Γ {(⟨0, hn⟩ : Fin n).castSucc}).1
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
    · have hproj : projPart ({(⟨0, hn⟩ : Fin 1).castSucc} : Finset (Fin 2)) = Finset.univ := by
        ext x
        fin_cases x
        simp
      unfold deltaAccessVec at hi
      simp only [hproj, huniv, or_true, ↓reduceIte] at hi
      rw [Nat.sub_self, Nat.cast_zero, mul_zero, zero_add] at hi
      linarith
    · have hpos1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      nlinarith
  rw [infoRate_eq_inv_shareRatio, one_div]
  exact (inv_le_inv₀ hcn_pos hsr_pos).mpr hsr

/-- **Csirmaz (`'97`) Universal Shannon Ceiling:**
For every `n ≥ 1` and every nontrivial `Γ : AccessStructure (Fin n)`, there exists a Shannon
polymatroid `h` realizing `Γ` with `shareRatio hn h ≤ n` and `1 / n ≤ infoRate hn h`, proving that
Shannon inequalities alone can never yield a lower bound exceeding `n` ([Csirmaz1997], consulted
via [CsirmazMatusPadro2024], Section 1, p. 2). -/
theorem csirmaz_shannon_upper_bound (hn : 0 < n) {Γ : AccessStructure (Fin n)}
    (hnt : Γ.IsNontrivial) :
    ∃ h : Finset (Fin (n + 1)) → ℝ, IsSecretSharingPolymatroid Γ h ∧
      shareRatio hn h ≤ (n : ℝ) ∧ (1 : ℝ) / (n : ℝ) ≤ infoRate hn h := by
  refine ⟨boVec 1 Γ, boVec_isSecretSharingPolymatroid le_rfl hnt.1, ?_⟩
  simpa using boVec_shareRatio_le hn le_rfl hnt.2

end CsirmazShannonCeiling

end Cslib.Crypto.Protocols.SecretSharing
