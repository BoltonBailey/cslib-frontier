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
  simp [liftPart, castSucc_ne_secretIdx]

@[simp]
theorem castSucc_mem_liftPart (X : Finset (Fin n)) (i : Fin n) :
    i.castSucc ∈ liftPart X ↔ i ∈ X := by
  simp [liftPart]

@[simp]
theorem mem_projPart (S : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ projPart S ↔ i.castSucc ∈ S := by
  simp [projPart]

@[simp]
theorem projPart_liftPart (X : Finset (Fin n)) : projPart (liftPart X) = X :=
  Finset.ext fun _ => by simp

theorem projPart_liftPart_union_secret (X : Finset (Fin n)) :
    projPart (liftPart X ∪ {secretIdx n}) = X :=
  Finset.ext fun i => by simp [castSucc_ne_secretIdx i]

theorem projPart_mono {S T : Finset (Fin (n + 1))} (h : S ⊆ T) :
    projPart S ⊆ projPart T :=
  fun i hi => (mem_projPart T i).mpr (h ((mem_projPart S i).mp hi))

theorem projPart_union (S T : Finset (Fin (n + 1))) :
    projPart (S ∪ T) = projPart S ∪ projPart T :=
  Finset.ext fun _ => by simp

theorem projPart_inter (S T : Finset (Fin (n + 1))) :
    projPart (S ∩ T) = projPart S ∩ projPart T :=
  Finset.ext fun _ => by simp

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
    liftPart (insert i X) = liftPart X ∪ {i.castSucc} :=
  Finset.ext fun _ => by simp [liftPart]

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
    ¬ Γ.authorized ∅ := fun hempty =>
  hss.secret_pos.ne' (by simpa [hss.isPolymatroid.empty_eq] using hss.reconstruct ∅ hempty)

/-- Maximum individual participant share entropy `max_{i ∈ Fin n} h {i.castSucc}`. -/
@[expose] noncomputable def maxShare (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => h {i.castSucc})

/-- Every participant's share entropy is at most `maxShare hn h`. -/
theorem single_le_maxShare (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) (i : Fin n) :
    h {i.castSucc} ≤ maxShare hn h :=
  Finset.le_sup' (f := fun j : Fin n => h {j.castSucc}) (Finset.mem_univ i)

/-- `maxShare hn h ≤ B` iff every participant's share entropy is at most `B`. -/
theorem maxShare_le_iff (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) {B : ℝ} :
    maxShare hn h ≤ B ↔ ∀ i : Fin n, h {i.castSucc} ≤ B :=
  (Finset.sup'_le_iff _ _).trans (by simp)

/-- There exists a participant achieving `maxShare hn h`. -/
theorem exists_eq_maxShare (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ) :
    ∃ i : Fin n, h {i.castSucc} = maxShare hn h := by
  simpa [maxShare, eq_comm] using Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin n)))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => h {j.castSucc})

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
    infoRate hn h = (shareRatio hn h)⁻¹ :=
  (inv_div _ _).symm

/-- Equivalence between share-ratio lower bounds `r ≤ σ` and information-rate upper bounds
`ρ ≤ r⁻¹`. -/
theorem infoRate_le_iff_le_shareRatio (hn : 0 < n) (h : Finset (Fin (n + 1)) → ℝ)
    (hs : 0 < h {secretIdx n}) (hm : 0 < maxShare hn h) {r : ℝ} (hr : 0 < r) :
    infoRate hn h ≤ r⁻¹ ↔ r ≤ shareRatio hn h :=
  infoRate_eq_inv_shareRatio hn h ▸ inv_le_inv₀ (div_pos hm hs) hr

/-- Every relevant participant holds a share at least as large as the secret (entropic form
of the classical share-size bound `AccessScheme.card_le_share_of_essential_party`). -/
theorem secret_le_share_of_relevant {Γ : AccessStructure (Fin n)}
    {h : Finset (Fin (n + 1)) → ℝ} (hss : IsSecretSharingPolymatroid Γ h)
    {i : Fin n} (hrel : Γ.IsRelevant i) :
    h {secretIdx n} ≤ h {i.castSucc} := by
  rcases hrel with ⟨X, hno, hyes⟩
  have hmono := hss.isPolymatroid.mono (S := liftPart X ∪ {secretIdx n})
    (T := liftPart (insert i X) ∪ {secretIdx n})
    (Finset.union_subset_union_left (Finset.map_subset_map.mpr (Finset.subset_insert i X)))
  rw [hss.secrecy X hno, hss.reconstruct (insert i X) hyes, liftPart_insert] at hmono
  linarith [hss.isPolymatroid.submod (liftPart X) {i.castSucc},
    hss.isPolymatroid.nonneg (liftPart X ∩ {i.castSucc})]

/-- Whenever `Γ` has a relevant participant, every secret-sharing polymatroid satisfies
`1 ≤ shareRatio hn h`, `0 < maxShare hn h`, and `infoRate hn h ≤ 1`. -/
theorem shareRatio_ge_one_of_relevant (hn : 0 < n) {Γ : AccessStructure (Fin n)}
    {h : Finset (Fin (n + 1)) → ℝ} (hss : IsSecretSharingPolymatroid Γ h)
    {i : Fin n} (hrel : Γ.IsRelevant i) :
    1 ≤ shareRatio hn h ∧ 0 < maxShare hn h ∧ infoRate hn h ≤ 1 :=
  have hle := (secret_le_share_of_relevant hss hrel).trans (single_le_maxShare hn h i)
  have hm := lt_of_lt_of_le hss.secret_pos hle
  ⟨(one_le_div hss.secret_pos).mpr hle, hm, (div_le_one hm).mpr hle⟩

/-- Positive scalar rescaling `α • h` (`0 < α`) preserves `IsSecretSharingPolymatroid`,
`shareRatio`, and `infoRate`. -/
theorem scale_secretSharingPolymatroid (hn : 0 < n) {Γ : AccessStructure (Fin n)}
    {h : Finset (Fin (n + 1)) → ℝ} (hss : IsSecretSharingPolymatroid Γ h) {α : ℝ} (hα : 0 < α) :
    IsSecretSharingPolymatroid Γ (α • h) ∧
      shareRatio hn (α • h) = shareRatio hn h ∧
      infoRate hn (α • h) = infoRate hn h := by
  obtain ⟨i, hi⟩ := exists_eq_maxShare hn h
  have hmax : maxShare hn (α • h) = α * maxShare hn h :=
    le_antisymm ((maxShare_le_iff hn _).mpr fun j =>
      mul_le_mul_of_nonneg_left (single_le_maxShare hn h j) hα.le)
      (hi ▸ single_le_maxShare hn (α • h) i)
  have hsr : shareRatio hn (α • h) = shareRatio hn h := by
    simp [shareRatio, hmax, mul_div_mul_left _ _ hα.ne']
  exact ⟨⟨hss.isPolymatroid.smul hα.le, mul_pos hα hss.secret_pos,
      fun X hX => by simp only [Pi.smul_apply, smul_eq_mul, hss.reconstruct X hX],
      fun X hX => by simp only [Pi.smul_apply, smul_eq_mul, hss.secrecy X hX, mul_add]⟩,
    hsr, by simp [infoRate_eq_inv_shareRatio, hsr]⟩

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
  have hα := inv_pos.mpr hss.secret_pos
  obtain ⟨hss', hsr, hir⟩ := scale_secretSharingPolymatroid hn hss hα
  have hs1 : ((h {secretIdx n})⁻¹ • h) {secretIdx n} = 1 := inv_mul_cancel₀ hss.secret_pos.ne'
  exact ⟨hss', hs1, hsr, hir,
    fun i => (single_le_maxShare hn _ i).trans_eq (by rw [← hsr, shareRatio, hs1, div_one]),
    almostEntropicCone_smul_mem hα.le⟩

/-- Subadditivity of a polymatroid over `liftPart X` in terms of `maxShare`. -/
private theorem polymatroid_liftPart_le_card_mul_maxShare (hn : 0 < n)
    {h : Finset (Fin (n + 1)) → ℝ} (hpm : IsPolymatroid h) (X : Finset (Fin n)) :
    h (liftPart X) ≤ (X.card : ℝ) * maxShare hn h := by
  induction X using Finset.induction_on with
  | empty => simp [hpm.empty_eq]
  | insert a s ha ih =>
      rw [liftPart_insert, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      linarith [hpm.submod (liftPart s) {a.castSucc}, hpm.nonneg (liftPart s ∩ {a.castSucc}),
        single_le_maxShare hn h a]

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
  rw [AccessScheme.entVec, entVec_singleton, secretIdx,
    ← entropy_map_of_injective _
      (Equiv.cast (@Fin.lastCases_last n (fun _ => Type u) Secret Share)).injective, PMF.map_comp]
  exact congrArg entropy (by simp [AccessScheme.jointShareSecretDist, Function.comp_def, PMF.map])

/-- Each participant's share entropy is bounded by `Real.logb 2 (Fintype.card (Share i))`. -/
theorem AccessScheme.entVec_share_le_log_card [Finite Secret] [∀ i, Fintype (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share)
    (P : PMF Key) (secretDist : PMF Secret) (i : Fin n) :
    scheme.entVec P secretDist {i.castSucc} ≤ Real.logb 2 (Fintype.card (Share i)) := by
  rw [AccessScheme.entVec, entVec_singleton,
    ← entropy_map_of_injective _
      (Equiv.cast (@Fin.lastCases_castSucc n (fun _ => Type u) Secret Share i)).injective]
  exact entropy_le_log_card _

private theorem AccessScheme.entVec_liftPart_eq [Finite Secret] [∀ i, Finite (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share)
    (P : PMF Key) (secretDist : PMF Secret) (X : Finset (Fin n)) :
    scheme.entVec P secretDist (liftPart X) =
      entropy ((jointSecretView P scheme.share X secretDist).map Prod.snd) := by
  have he : Function.Injective (fun (y : ∀ r : ↥(liftPart X), varType Secret Share r.val)
      (i : X) => cast (@Fin.lastCases_castSucc n (fun _ => Type u) Secret Share i.val)
        (y ⟨i.val.castSucc, by simp [i.property]⟩)) := fun _ _ h => funext fun ⟨_, hr⟩ => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hr
    exact (Equiv.cast _).injective (congrFun h ⟨i, hi⟩)
  rw [entVec, Cslib.Probability.PMF.entVec, ← entropy_map_of_injective _ he, PMF.map_comp]
  exact congrArg entropy (by simp [jointShareSecretDist, jointSecretView,
    AccessStructure.viewDistOf, PMF.map_bind, PMF.map_comp, Function.comp_def])

private theorem AccessScheme.entVec_liftPart_union_secret_eq [Finite Secret]
    [∀ i, Finite (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share)
    (P : PMF Key) (secretDist : PMF Secret) (X : Finset (Fin n)) :
    scheme.entVec P secretDist (liftPart X ∪ {secretIdx n}) =
      entropy (jointSecretView P scheme.share X secretDist) := by
  have he : Function.Injective (fun (y : ∀ r : ↥(liftPart X ∪ {secretIdx n}),
      varType Secret Share r.val) =>
      (cast (@Fin.lastCases_last n (fun _ => Type u) Secret Share) (y ⟨secretIdx n, by simp⟩),
        fun i : X => cast (@Fin.lastCases_castSucc n (fun _ => Type u) Secret Share i.val)
          (y ⟨i.val.castSucc, by simp [i.property]⟩))) := fun _ _ h => funext fun ⟨_, hr⟩ => by
    rcases Finset.mem_union.mp hr with hrX | hrS
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hrX
      exact (Equiv.cast _).injective (congrFun (congrArg Prod.snd h) ⟨i, hi⟩)
    · obtain rfl := Finset.mem_singleton.mp hrS
      exact (Equiv.cast _).injective (congrArg Prod.fst h)
  rw [entVec, Cslib.Probability.PMF.entVec, ← entropy_map_of_injective _ he, PMF.map_comp]
  exact congrArg entropy (by simp [jointShareSecretDist, jointSecretView,
    AccessStructure.viewDistOf, secretIdx, PMF.map_bind, PMF.map_comp, Function.comp_def])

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
  reconstruct X hX := sub_eq_zero.mp <| by
    have hcond := scheme.conditionalEntropy_secret_given_view_eq_zero P hX secretDist
    rwa [conditionalEntropy, entropy_map_of_injective _ Prod.swap_injective, PMF.map_comp,
      show Prod.fst ∘ Prod.swap = Prod.snd from rfl, ← scheme.entVec_liftPart_union_secret_eq,
      ← scheme.entVec_liftPart_eq] at hcond
  secrecy X hX := by
    have hmi := scheme.mutualInfo_view_eq_zero hP hX secretDist
    rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, conditionalEntropy,
      map_fst_jointSecretView, ← scheme.entVec_liftPart_union_secret_eq,
      ← scheme.entVec_liftPart_eq, ← scheme.entVec_secret] at hmi
    linarith

/-- Concrete share-alphabet upper bound on `maxShare`: for any `AccessScheme` over finite
`Fintype` share alphabets, `maxShare` is bounded above by the maximum bit-length
`max_i Real.logb 2 (Fintype.card (Share i))`. -/
theorem AccessScheme.maxShare_le_max_log_card (hn : 0 < n) [Finite Secret]
    [∀ i, Fintype (Share i)]
    (scheme : AccessScheme Secret Key (Fin n) Share) (P : PMF Key) (secretDist : PMF Secret) :
    maxShare hn (scheme.entVec P secretDist) ≤
      (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i => Real.logb 2 (Fintype.card (Share i))) :=
  (maxShare_le_iff hn _).mpr fun i =>
    (scheme.entVec_share_le_log_card P secretDist i).trans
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

private theorem csirmazMaskSub_not_subset {d : ℕ} {j₁ j₂ : Fin (2 ^ d)} (hlt : j₁.val < j₂.val) :
    ¬ csirmazMaskSub d j₁ ⊆ csirmazMaskSub d j₂ := fun hsub =>
  have hand : (2 ^ d - 1 - j₁.val) &&& (2 ^ d - 1 - j₂.val) = 2 ^ d - 1 - j₁.val :=
    Nat.eq_of_testBit_eq fun r => by
      rw [Nat.testBit_and]
      by_cases h1 : (2 ^ d - 1 - j₁.val).testBit r
      · have hr : r < d := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
          (lt_of_le_of_lt (Nat.ge_two_pow_of_testBit h1) (by omega))
        have := hsub (Finset.mem_image_of_mem (csirmazUIdx d)
          (by simpa [Nat.testBit_eq_decide_div_mod_eq] using h1 : ⟨r, hr⟩ ∈ _))
        grind [csirmazMaskSub, csirmazUIdx]
      · simp [h1]
  absurd (hand ▸ Nat.and_le_right) (by omega)

private theorem csirmaz_core_entropy_lower_bound (d : ℕ)
    {h : Finset (Fin (d + 2 ^ d + 1)) → ℝ}
    (hss : IsSecretSharingPolymatroid (csirmazAccess d) h) :
    ((2 ^ d - 1 : ℕ) : ℝ) * h {secretIdx (d + 2 ^ d)} ≤ h (liftPart (csirmazU d)) := by
  let S : Finset (Fin (d + 2 ^ d + 1)) := {secretIdx (d + 2 ^ d)}
  let U := csirmazU d
  let B (m : ℕ) : Finset (Fin (d + 2 ^ d)) :=
    Finset.univ.filter fun x => d ≤ x.val ∧ x.val < d + m
  have hmarg {X Y : Finset (Fin (d + 2 ^ d))} {T : Finset (Fin (d + 2 ^ d + 1))} {b}
      (hXY : X ⊆ Y) (hb : b ∉ Y) :
      h (liftPart (insert b Y) ∪ T) + h (liftPart X ∪ T) ≤
        h (liftPart (insert b X) ∪ T) + h (liftPart Y ∪ T) := by
    have := hss.isPolymatroid.submod (liftPart (insert b X) ∪ T) (liftPart Y ∪ T)
    rwa [Finset.union_union_union_comm, Finset.union_self, ← liftPart_union, Finset.insert_union,
      Finset.union_eq_right.mpr hXY, ← Finset.inter_union_distrib_right, ← liftPart_inter,
      Finset.insert_inter_of_notMem hb, Finset.inter_eq_left.mpr hXY] at this
  have hsubU (j) : csirmazMaskSub d j ⊆ U := Finset.image_subset_image (Finset.filter_subset _ _)
  have hU_lt {x} (hx : x ∈ U) : x.val < d := by grind [csirmazU, csirmazUIdx]
  have htel (m : ℕ) (hm : m ≤ 2 ^ d) : (m : ℝ) * h S + h (liftPart (B m ∪ U) ∪ S) ≤
      h (liftPart (B m)) + h (liftPart U ∪ S) := by
    induction m with
    | zero =>
      simp [show B 0 = ∅ from Finset.filter_eq_empty_iff.mpr fun _ _ => by omega,
        hss.isPolymatroid.empty_eq]
    | succ k ih =>
      let b := csirmazBIdx d ⟨k, by omega⟩
      let Mk := csirmazMaskSub d ⟨k, by omega⟩
      have hstep : B (k + 1) = insert b (B k) := Finset.ext fun x => by grind [csirmazBIdx]
      have hno : ¬ (csirmazAccess d).authorized (B k ∪ Mk) := fun ⟨j, hj, hsub⟩ =>
        csirmazMaskSub_not_subset (j₁ := j) (j₂ := ⟨k, by omega⟩)
          (by grind [csirmazBIdx]) fun x hx => by grind [csirmazBIdx]
      have hsm1 := hmarg (X := B k) (Y := B k ∪ Mk) (T := ∅) (b := b) Finset.subset_union_left
        (by grind [csirmazBIdx])
      simp only [Finset.union_empty] at hsm1
      rw [hstep, Finset.insert_union, Nat.cast_add, Nat.cast_one]
      linarith [ih (by omega), hss.secrecy _ hno, hsm1,
        hmarg (X := B k ∪ Mk) (Y := B k ∪ U) (T := S) (b := b)
          (Finset.union_subset_union_right (hsubU _)) (by grind [csirmazBIdx]),
        hss.reconstruct (insert b (B k ∪ Mk)) ⟨⟨k, by omega⟩, Finset.mem_insert_self _ _,
          Finset.subset_union_right.trans (Finset.subset_insert _ _)⟩]
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one]
  linarith [htel (2 ^ d) le_rfl,
    hss.isPolymatroid.mono (S := liftPart (B (2 ^ d))) (T := liftPart (B (2 ^ d) ∪ U) ∪ S)
      ((Finset.map_subset_map.mpr Finset.subset_union_left).trans Finset.subset_union_left),
    hss.secrecy U fun ⟨_, hj, _⟩ => absurd (hU_lt hj) (by simp [csirmazBIdx])]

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
  have hn := Nat.add_pos_right d (Nat.two_pow_pos d)
  have hU_ub : h (liftPart (csirmazU d)) ≤ d * maxShare hn h := by
    simpa [csirmazU, Finset.card_image_of_injective (f := csirmazUIdx d) _
      (fun _ _ e => by grind [csirmazUIdx])] using
      polymatroid_liftPart_le_card_mul_maxShare hn hss.isPolymatroid (csirmazU d)
  have h2d_pos : (0 : ℝ) < (2 ^ d - 1 : ℕ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))
  have hratio : ((2 ^ d - 1 : ℕ) : ℝ) / d ≤ shareRatio hn h :=
    (div_le_div_iff₀ (by positivity) hss.secret_pos).mpr
      (by linarith [csirmaz_core_entropy_lower_bound d hss])
  exact ⟨hratio, inv_div ((2 ^ d - 1 : ℕ) : ℝ) d ▸
    (infoRate_le_iff_le_shareRatio hn h hss.secret_pos
      (by nlinarith [mul_pos h2d_pos hss.secret_pos, csirmaz_core_entropy_lower_bound d hss])
      (by positivity)).mpr hratio⟩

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
  have hratio := (csirmaz_shareRatio_lower_bound hd
    (hacc ▸ scheme.entVec_isSecretSharingPolymatroid hP hpos)).1
  rw [shareRatio, scheme.entVec_secret, le_div_iff₀ hpos] at hratio
  obtain ⟨i, hi⟩ := exists_eq_maxShare (Nat.add_pos_right d (Nat.two_pow_pos d))
    (scheme.entVec P secretDist)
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
  refine IsSubspaceRankCone.of_subspace
    ⟨ZMod 2, inferInstance, inferInstance, 1, W, funext fun S => ?_⟩
  unfold pairBit subspaceRankVec
  split_ifs with hmem
  · have htop : (⨆ k ∈ S, W k) = ⊤ :=
      top_unique (by rcases hmem with h | h <;> exact le_trans (by simp [W]) (le_biSup W h))
    rw [htop, finrank_top, Module.finrank_fin_fun, Nat.cast_one]
  · rw [eq_bot_iff.mpr (iSup₂_le fun k hk => by
      simp [W, show ¬ (k = i.castSucc ∨ k = j.castSucc) by grind]), finrank_bot, Nat.cast_zero]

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
    pairSumVec n (S ∪ {secretIdx n}) = pairSumVec n S :=
  Finset.sum_congr rfl fun _ _ => by simp [pairBit, castSucc_ne_secretIdx]

theorem pairSumVec_secret (n : ℕ) : pairSumVec n {secretIdx n} = 0 :=
  Finset.sum_eq_zero fun _ _ => by simp [pairBit, castSucc_ne_secretIdx]

/-- On every participant singleton `{i.castSucc}`, `pairSumVec n {i.castSucc} = (n - 1 : ℕ)`. -/
theorem pairSumVec_singleton (n : ℕ) (i : Fin n) :
    pairSumVec n {i.castSucc} = ((n - 1 : ℕ) : ℝ) := by
  have hcard : ((pairsLT n).filter fun p => p.1 = i ∨ p.2 = i).card = (Finset.univ.erase i).card :=
    Finset.card_nbij' (fun p => if p.1 = i then p.2 else p.1)
      (fun j => if j < i then (j, i) else (i, j))
      (fun _ _ => by grind [pairsLT]) (fun _ _ => by grind [pairsLT])
      (fun _ _ => by grind [pairsLT]) (fun _ _ => by grind [pairsLT])
  simp [pairSumVec, pairBit, hcard]

variable {n : ℕ}

open Classical in
/-- Access-structure indicator `δ_Γ(S) := 1` if `secretIdx n ∈ S ∨ Γ.authorized (projPart S)`,
else `0`. -/
@[expose] noncomputable def deltaAccessVec (Γ : AccessStructure (Fin n)) :
    Finset (Fin (n + 1)) → ℝ :=
  fun S => if secretIdx n ∈ S ∨ Γ.authorized (projPart S) then 1 else 0

theorem deltaAccessVec_mono (Γ : AccessStructure (Fin n)) {S T : Finset (Fin (n + 1))}
    (hST : S ⊆ T) : deltaAccessVec Γ S ≤ deltaAccessVec Γ T := by
  have : Γ.authorized (projPart S) → Γ.authorized (projPart T) := Γ.mono (projPart_mono hST)
  have : secretIdx n ∈ S → secretIdx n ∈ T := fun h => hST h
  grind [deltaAccessVec]

theorem deltaAccessVec_bounds (Γ : AccessStructure (Fin n)) (S : Finset (Fin (n + 1))) :
    0 ≤ deltaAccessVec Γ S ∧ deltaAccessVec Γ S ≤ 1 := by
  grind [deltaAccessVec]

private theorem deltaAccessVec_submod_of_subset (Γ : AccessStructure (Fin n))
    {S T : Finset (Fin (n + 1))} (hST : projPart S ⊆ projPart T) :
    deltaAccessVec Γ (S ∪ T) + deltaAccessVec Γ (S ∩ T) ≤
      deltaAccessVec Γ S + deltaAccessVec Γ T := by
  have : Γ.authorized (projPart S) → Γ.authorized (projPart T) := Γ.mono hST
  have := Finset.union_eq_right.mpr hST
  have := Finset.inter_eq_left.mpr hST
  grind [deltaAccessVec, projPart_union, projPart_inter]

private theorem pairSumVec_submod_gap_of_incomp {S T : Finset (Fin (n + 1))}
    (hST : ¬ projPart S ⊆ projPart T) (hTS : ¬ projPart T ⊆ projPart S) :
    pairSumVec n (S ∪ T) + pairSumVec n (S ∩ T) + 1 ≤ pairSumVec n S + pairSumVec n T := by
  obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hST
  obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hTS
  let p₀ : Fin n × Fin n := if i < j then (i, j) else (j, i)
  have hrest := Finset.sum_le_sum (s := (pairsLT n).erase p₀) fun p _ =>
    (by grind [pairBit] : pairBit p.1 p.2 (S ∪ T) + pairBit p.1 p.2 (S ∩ T) ≤
      pairBit p.1 p.2 S + pairBit p.1 p.2 T)
  simp only [Finset.sum_add_distrib] at hrest
  simp only [pairSumVec, ← Finset.add_sum_erase _ _ (by grind [pairsLT] : p₀ ∈ pairsLT n)]
  linarith [show pairBit p₀.1 p₀.2 (S ∪ T) + pairBit p₀.1 p₀.2 (S ∩ T) + 1 =
    pairBit p₀.1 p₀.2 S + pairBit p₀.1 p₀.2 T by grind [pairBit, mem_projPart]]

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
  simp [boVec, deltaAccessVec, pairSumVec_secret]

/-- For every `c ≥ 1` and every `Γ` with `¬ Γ.authorized ∅`, `boVec c Γ` is a secret-sharing
polymatroid for `Γ`. -/
theorem boVec_isSecretSharingPolymatroid {c : ℝ} (hc : 1 ≤ c)
    {Γ : AccessStructure (Fin n)} (hempty : ¬ Γ.authorized ∅) :
    IsSecretSharingPolymatroid Γ (boVec c Γ) := by
  have hpmW := pairSumVec_isPolymatroid n
  refine ⟨⟨by simp [boVec, deltaAccessVec, hpmW.empty_eq, projPart, hempty],
    fun hST => add_le_add (mul_le_mul_of_nonneg_left (hpmW.mono hST) (by linarith))
      (deltaAccessVec_mono Γ hST), fun S T => ?_⟩, boVec_secret c Γ ▸ zero_lt_one,
    fun X hX => by simp only [boVec, pairSumVec_insert_secret, deltaAccessVec,
      projPart_liftPart_union_secret, projPart_liftPart, hX, or_true, ↓reduceIte],
    fun X hX => by simp only [boVec, pairSumVec_insert_secret, pairSumVec_secret, mul_zero,
      zero_add, deltaAccessVec, projPart_liftPart_union_secret, projPart_liftPart, hX, or_false,
      secretIdx_notMem_liftPart, Finset.mem_union, Finset.mem_singleton_self, true_or, or_true,
      ↓reduceIte, add_zero]⟩
  unfold boVec
  by_cases hST : projPart S ⊆ projPart T
  · nlinarith [hpmW.submod S T, deltaAccessVec_submod_of_subset Γ hST]
  · by_cases hTS : projPart T ⊆ projPart S
    · nlinarith [hpmW.submod S T, Finset.union_comm T S ▸ Finset.inter_comm T S ▸
        deltaAccessVec_submod_of_subset Γ hTS]
    · nlinarith [pairSumVec_submod_gap_of_incomp hST hTS,
        (deltaAccessVec_bounds Γ (S ∪ T)).2, (deltaAccessVec_bounds Γ T).1,
        deltaAccessVec_mono Γ (Finset.inter_subset_left (s₁ := S) (s₂ := T))]

/-- Explicit linear share-ratio upper bound and reciprocal information-rate lower bound for
`boVec c Γ`. -/
theorem boVec_shareRatio_le (hn : 0 < n) {c : ℝ} (hc : 1 ≤ c)
    {Γ : AccessStructure (Fin n)} (huniv : Γ.authorized Finset.univ) :
    shareRatio hn (boVec c Γ) ≤ c * (n : ℝ) ∧
      (1 : ℝ) / (c * (n : ℝ)) ≤ infoRate hn (boVec c Γ) := by
  have hsr_eq : shareRatio hn (boVec c Γ) = maxShare hn (boVec c Γ) := by simp [shareRatio]
  have hsr : shareRatio hn (boVec c Γ) ≤ c * (n : ℝ) :=
    hsr_eq.trans_le <| (maxShare_le_iff hn _).mpr fun i => by
      rw [boVec, pairSumVec_singleton, Nat.cast_sub hn, Nat.cast_one]
      nlinarith [(deltaAccessVec_bounds Γ {i.castSucc}).2]
  have hsr_pos : 0 < shareRatio hn (boVec c Γ) := by
    have hi := single_le_maxShare hn (boVec c Γ) ⟨0, hn⟩
    rw [boVec, pairSumVec_singleton] at hi
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
    · have hproj : projPart ({(⟨0, hn⟩ : Fin 1).castSucc} : Finset (Fin 2)) = Finset.univ :=
        Finset.eq_univ_of_forall fun x => by simp [Fin.eq_zero x]
      simp only [deltaAccessVec, hproj, huniv, or_true, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
        mul_zero, zero_add] at hi
      linarith
    · nlinarith [(deltaAccessVec_bounds Γ {(⟨0, hn⟩ : Fin n).castSucc}).1,
        (by exact_mod_cast Nat.le_sub_one_of_lt hn2 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ))]
  exact ⟨hsr, by simpa [infoRate_eq_inv_shareRatio, one_div] using
    (inv_le_inv₀ (by positivity) hsr_pos).mpr hsr⟩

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
