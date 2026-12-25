/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Composition
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichter
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Tactic.UniformRelabel
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Massey Linear-Code Secret Sharing Step and Span Program Composition Bridges

This module develops an intermediate algebraic step after Massey (1993), Karchmer and Wigderson
(1993), and [BonehShoup2023] (Section 22.5.2, pp. 977-984; Construction 22.2 on pp. 979-980,
monotone formulas in Section 22.5.2.4 on pp. 982-984) toward #5684, pending primary-source
verification and `CslibFrontierResults/` registration rather than claiming finished cited
endpoints. Pure monotone span program combinators (`singleton`, `or`, `and`) live in
`CslibFrontier.Computability.Circuit.SpanProgram.Composition`; this module connects linear-code
generator matrices and composed monotone span programs to
`Cslib.Crypto.Protocols.SecretSharing.linearAccessScheme` and `linearUniformAccessScheme`
(`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`), and positive
formulas to `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter`:

1. **Massey's code-based LSSS:** given a generator matrix `G : Matrix (Fin k) (Fin (n + 1)) F` over
   a field `F`, column `0` represents the secret coordinate and columns `1, …, n` (`i.succ` for
   `i : Fin n`) represent the `n` parties.
   - `masseyAccessStructure G` characterizes authorized coalitions `A : Finset (Fin n)` by
     `masseyTargetCol G ∈ span {masseyPartyCol G i | i ∈ A}`.
   - `massey_codeword_reconstruct`: linear dependencies `∑ i : A, w i • masseyPartyCol G i.val =
     masseyTargetCol G` reconstruct `(u ᵥ* G) 0` from `{(u ᵥ* G) i.val.succ}_{i ∈ A}` for every
     codeword `u ᵥ* G`.
   - `massey_authorized_iff_exists_dualCodeword` and
     `isMinimalAuthorized_iff_existsUnique_minimalDualCodeword`: coalition `A` is authorized iff
     there exists a normalized dual codeword `c ∈ ker G` (`c 0 = 1`) supported in `A`, and minimal
     authorized sets correspond bijectively to minimal-support normalized dual codewords.
   - `masseyMSP` embeds any non-degenerate generator matrix (`masseyTargetCol G ≠ 0`) as a
     `MonotoneSpanProgram F (Fin n)` with `(masseyMSP G h).accessStructure =
     masseyAccessStructure G` whose `linearShare` map realizes the codewords of `G`
     (`masseyCodeword_of_linearShare`, `linearShare_of_masseyCodeword`). The secret-sharing scheme
     of the code is `linearUniformAccessScheme (masseyMSP G h)`.
   - Over a finite field, the encoding vectors of a secret form an affine fiber of cardinality
     `|F| ^ (k - 1)` (`card_masseySecretVectorFinset`), and
     `shareDist_masseyMSP_eq_masseyCodewordDist` says that sharing with a uniform key under
     `masseyMSP` equals `masseyCodewordDist`, the pushforward of a uniform encoding vector `u` to
     party coordinates, which yields the exact uniform distribution over codewords in
     `MasseyCodewordFiber G secret` regardless of row rank (`masseyCodewordDist_eq_uniform`) and
     joint uniformity with a uniform secret (`joint_masseyShareDist_eq_uniform`).

2. **`AccessStructure` and `linearShare` bridges for span-program composition:**
   - `or_accessStructure` and `and_accessStructure`: `(P₁.or P₂).accessStructure =
     P₁.accessStructure.union P₂.accessStructure` and `(P₁.and P₂).accessStructure =
     P₁.accessStructure.inter P₂.accessStructure`.
   - `linearShare_or_inl`, `linearShare_or_inr`, `linearShare_and_inl`, `linearShare_and_inr`:
     block share-splitting identities under `linearShare`.
   - `shareDist_linearUniformAccessScheme_or` and `shareDist_linearUniformAccessScheme_and`: with
     a uniform key, sharing under `P₁.or P₂` is two independent sharings whose blocks are
     concatenated with `Fin.append`, and sharing under `P₁.and P₂` first splits the secret with a
     uniform mask.

3. **Positive formulas:** `posFormulaMSP F φ` is the span program of a positive formula
   `φ : PosFormula n`, after Karchmer and Wigderson, over any field `F`. It has
   `tailDim = φ.numAnd`, `rowDim p = φ.partyLeafCount p` and access structure `φ.accessStructure`,
   and over a finite field its uniform share distribution is that of
   `BenalohLeichter.uniformScheme φ F` up to the relabeling `posFormulaShareEquiv`
   (`shareDist_linearUniformAccessScheme_posFormula`).

## Scope

* Correctness and privacy of the induced schemes follow directly from `linearAccessScheme` and
  `linearUniformAccessScheme`
  (`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`).
  There, `linearReconstruct` selects row weights via `Classical.choose` and carries no efficiency
  certificate (#5293), and when `F` is infinite and `P.tailDim ≥ 1`,
  `SourceClass.translationInvariant (LinearKey P) = ∅` so `linearAccessScheme P` has vacuous
  privacy (while correctness still holds; use `linearUniformAccessScheme` over finite fields).
* No primary-source theorem, section, or page locators in Massey (1993) or Karchmer and Wigderson
  (1993) are claimed here, and no endpoint is registered in `CslibFrontierResults/`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.masseyTargetCol`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyPartyCol`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyDualSupport`: code columns and dual support.
* `Cslib.Crypto.Protocols.SecretSharing.IsMasseyDualCodeword`,
  `Cslib.Crypto.Protocols.SecretSharing.IsMinimalDualCodeword`: dual codewords normalized at `0`.
* `Cslib.Crypto.Protocols.SecretSharing.masseyAccessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyMSPMatrix`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyMSP`: linear-code access structure and MSP embedding.
* `Cslib.Crypto.Protocols.SecretSharing.masseySecretVectorFinset`,
  `Cslib.Crypto.Protocols.SecretSharing.MasseyCodewordFiber`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyCodewordDist`: encoding vectors and codeword fibers
  of a secret, and the codeword-encoding share distribution.
* `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaPartyShareEquiv`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaShareEquiv`: the span program of a positive
  formula and the per-party and full-profile relabelings of Benaloh–Leichter shares.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.massey_weight_sum_eq`: explicit-weight secret
  reconstruction for `masseyMSP G h` from spanning party columns without `Classical.choose`.
* `Cslib.Crypto.Protocols.SecretSharing.masseyAccessStructure_authorized_iff_exists_weights`,
  `Cslib.Crypto.Protocols.SecretSharing.massey_codeword_reconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.massey_authorized_iff_exists_dualCodeword`,
  `Cslib.Crypto.Protocols.SecretSharing.isMinimalAuthorized_iff_existsUnique_minimalDualCodeword`:
  spanning and dual-code characterizations, after Massey (1993).
* `Cslib.Crypto.Protocols.SecretSharing.masseyMSP_accepts_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyMSP_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyCodeword_of_linearShare`,
  `Cslib.Crypto.Protocols.SecretSharing.linearShare_of_masseyCodeword`: codeword / `linearShare`
  correspondence.
* `Cslib.Crypto.Protocols.SecretSharing.card_masseySecretVectorFinset`,
  `Cslib.Crypto.Protocols.SecretSharing.nonempty_masseyCodewordFiber`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_masseyMSP_eq_masseyCodewordDist`,
  `Cslib.Crypto.Protocols.SecretSharing.joint_masseyShareDist_eq_uniform`,
  `Cslib.Crypto.Protocols.SecretSharing.masseyCodewordDist_eq_uniform`: the number
  `|F| ^ (k - 1)` of encoding vectors of a secret, share-distribution agreement, joint uniformity,
  and rank-independent codeword uniformity for `masseyCodewordDist`.
* `Cslib.Crypto.Protocols.SecretSharing.or_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.and_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_linearUniformAccessScheme_or`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_linearUniformAccessScheme_and`: access
  structures and share distributions of span-program `or` and `and`.
* `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP_tailDim`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP_rowDim`,
  `Cslib.Crypto.Protocols.SecretSharing.posFormulaMSP_accessStructure`,
  `Cslib.Crypto.Protocols.SecretSharing.shareDist_linearUniformAccessScheme_posFormula`:
  parameters, access structure and share distribution of `posFormulaMSP`.

## References

* J. L. Massey, *Minimal Codewords and Secret Sharing*, Proceedings of the 6th Joint Swedish-Russian
  International Workshop on Information Theory, pp. 276–279, 1993.
* M. Karchmer and A. Wigderson, *On Span Programs*, Proceedings of Structure in Complexity Theory,
  pp. 102–111, 1993.
* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6,
  Section 22.5.2 (pp. 977-984; Construction 22.2 on pp. 979-980, monotone formulas in
  Section 22.5.2.4 on pp. 982-984).
-/

public section

open scoped Matrix

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset)

section Massey

variable {F : Type*} [Field F] {k n : ℕ}

/-- Target (secret) column `0` of generator matrix `G`. -/
@[expose] def masseyTargetCol (G : Matrix (Fin k) (Fin (n + 1)) F) : Fin k → F :=
  fun r => G r 0

/-- Column `i.succ` assigned to party `i : Fin n` in generator matrix `G`. -/
@[expose] def masseyPartyCol (G : Matrix (Fin k) (Fin (n + 1)) F) (i : Fin n) : Fin k → F :=
  fun r => G r i.succ

/-- Party coordinates `{i : Fin n | c i.succ ≠ 0}` in the support of a dual vector `c`. -/
@[expose] def masseyDualSupport [DecidableEq F] (c : Fin (n + 1) → F) : Finset (Fin n) :=
  Finset.univ.filter fun i => c i.succ ≠ 0

@[simp]
theorem mem_masseyDualSupport [DecidableEq F] {c : Fin (n + 1) → F} {i : Fin n} :
    i ∈ masseyDualSupport c ↔ c i.succ ≠ 0 := by
  simp [masseyDualSupport]

/-- Dual-code parity vector normalized so coordinate `0` equals `1`: `G *ᵥ c = 0 ∧ c 0 = 1`. -/
@[expose] def IsMasseyDualCodeword (G : Matrix (Fin k) (Fin (n + 1)) F)
    (c : Fin (n + 1) → F) : Prop :=
  G *ᵥ c = 0 ∧ c 0 = 1

/-- A normalized dual codeword whose party support is inclusion-minimal among all `c'` with
`G *ᵥ c' = 0` and `c' 0 = 1`. -/
@[expose] def IsMinimalDualCodeword [DecidableEq F] (G : Matrix (Fin k) (Fin (n + 1)) F)
    (c : Fin (n + 1) → F) : Prop :=
  IsMasseyDualCodeword G c ∧
    ∀ c', IsMasseyDualCodeword G c' →
      masseyDualSupport c' ⊆ masseyDualSupport c →
        masseyDualSupport c' = masseyDualSupport c

/-- Monotone access structure induced by linear code generator matrix `G`: coalition `A` is
authorized iff `masseyTargetCol G` lies in the span of `{masseyPartyCol G i | i ∈ A}`. -/
@[expose] def masseyAccessStructure (G : Matrix (Fin k) (Fin (n + 1)) F) :
    AccessStructure (Fin n) where
  authorized A :=
    masseyTargetCol G ∈ Submodule.span F (Set.range fun i : A => masseyPartyCol G i.val)
  mono A B hAB hA := by
    refine Submodule.span_mono ?_ hA
    rintro v ⟨i, rfl⟩
    exact ⟨⟨i.val, hAB i.property⟩, rfl⟩

/-- Authorized coalitions correspond to linear combinations of party columns summing to column `0`.
-/
theorem masseyAccessStructure_authorized_iff_exists_weights
    (G : Matrix (Fin k) (Fin (n + 1)) F) (A : Finset (Fin n)) :
    (masseyAccessStructure G).authorized A ↔
      ∃ w : A → F, ∑ i : A, w i • masseyPartyCol G i.val = masseyTargetCol G :=
  Submodule.mem_span_range_iff_exists_fun F

/-- Any linear combination `∑ i : A, w i • masseyPartyCol G i.val = masseyTargetCol G` reconstructs
coordinate `0` of every codeword `u ᵥ* G` from party coordinates `{i.val.succ | i ∈ A}`. -/
theorem massey_codeword_reconstruct (G : Matrix (Fin k) (Fin (n + 1)) F) {A : Finset (Fin n)}
    (w : A → F) (hw : ∑ i : A, w i • masseyPartyCol G i.val = masseyTargetCol G)
    (u : Fin k → F) :
    ∑ i : A, w i * (u ᵥ* G) i.val.succ = (u ᵥ* G) 0 := by
  change ∑ i : A, w i * (u ⬝ᵥ masseyPartyCol G i.val) = u ⬝ᵥ masseyTargetCol G
  simpa only [dotProduct_sum, dotProduct_smul, smul_eq_mul] using congrArg (dotProduct u) hw

private theorem mulVec_eq_target_add_partyCols (G : Matrix (Fin k) (Fin (n + 1)) F)
    (c : Fin (n + 1) → F) :
    G *ᵥ c = c 0 • masseyTargetCol G + ∑ i : Fin n, c i.succ • masseyPartyCol G i :=
  funext fun r => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, masseyTargetCol, masseyPartyCol, mul_comm]

private theorem masseyAuthorized_of_dualCodeword [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) {c : Fin (n + 1) → F} (hc : IsMasseyDualCodeword G c) :
    (masseyAccessStructure G).authorized (masseyDualSupport c) := by
  refine (masseyAccessStructure_authorized_iff_exists_weights G _).mpr ⟨fun i => -c i.val.succ, ?_⟩
  rw [Finset.sum_coe_sort _ (fun i => (-c i.succ) • masseyPartyCol G i),
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simp [show c i.succ = 0 by simpa using hi]]
  simpa [hc.2, Finset.sum_neg_distrib, neg_eq_iff_add_eq_zero, add_comm] using
    (mulVec_eq_target_add_partyCols G c).symm.trans hc.1

/-- Dual-code characterization for `masseyAccessStructure` (after Massey, 1993): coalition `A` is
authorized iff there exists a normalized dual codeword `c ∈ ker G` (`c 0 = 1`) whose party
support is contained in `A`. -/
theorem massey_authorized_iff_exists_dualCodeword [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (A : Finset (Fin n)) :
    (masseyAccessStructure G).authorized A ↔
      ∃ c : Fin (n + 1) → F, IsMasseyDualCodeword G c ∧ masseyDualSupport c ⊆ A := by
  classical
  refine ⟨fun hA => ?_, fun ⟨_, hc, hsub⟩ =>
    (masseyAccessStructure G).mono hsub (masseyAuthorized_of_dualCodeword G hc)⟩
  obtain ⟨w, hw⟩ := (masseyAccessStructure_authorized_iff_exists_weights G A).mp hA
  let c : Fin (n + 1) → F := Fin.cons 1 fun i => if h : i ∈ A then -w ⟨i, h⟩ else 0
  refine ⟨c, ⟨?_, rfl⟩, fun i hi => by_contra fun h => by simp [c, h] at hi⟩
  rw [mulVec_eq_target_add_partyCols, show c 0 = 1 from rfl, one_smul, add_eq_zero_iff_neg_eq, ← hw,
    ← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ A)
      (fun i _ hi => by simp [c, hi]), ← Finset.sum_coe_sort A]
  exact Finset.sum_congr rfl fun i _ => by simp [c, i.property]

/-- Minimal-authorized-set bijection for `masseyAccessStructure` (after Massey, 1993): minimal
authorized coalitions of `masseyAccessStructure G` correspond bijectively to minimal-support
normalized dual codewords `c ∈ ker G` with `c 0 = 1`. -/
theorem isMinimalAuthorized_iff_existsUnique_minimalDualCodeword [DecidableEq F]
    (G : Matrix (Fin k) (Fin (n + 1)) F) (A : Finset (Fin n)) :
    (masseyAccessStructure G).IsMinimalAuthorized A ↔
      ∃! c : Fin (n + 1) → F, IsMinimalDualCodeword G c ∧ masseyDualSupport c = A := by
  constructor
  · intro hmin
    have hEq {c : Fin (n + 1) → F} (hc : IsMasseyDualCodeword G c)
        (hsub : masseyDualSupport c ⊆ A) : masseyDualSupport c = A :=
      hsub.eq_of_not_ssubset fun hss => hmin.2 _ hss (masseyAuthorized_of_dualCodeword G hc)
    obtain ⟨c, hc, hsub⟩ := (massey_authorized_iff_exists_dualCodeword G A).mp hmin.1
    have hsupp := hEq hc hsub
    refine ⟨c, ⟨⟨hc, fun c' hc' hle => (hEq hc' (hle.trans hsub)).trans hsupp.symm⟩, hsupp⟩,
      fun c' ⟨⟨hc', _⟩, hsupp'⟩ => funext fun j => j.cases (hc'.2.trans hc.2.symm) fun i₀ =>
        by_contra fun hi₀ => ?_⟩
    let c₃ : Fin (n + 1) → F := c' - (c' i₀.succ * (c' i₀.succ - c i₀.succ)⁻¹) • (c' - c)
    refine hmin.2 (A.erase i₀) (Finset.erase_ssubset (by grind [mem_masseyDualSupport])) <|
      (massey_authorized_iff_exists_dualCodeword G _).mpr ⟨c₃,
        ⟨by simp [c₃, Matrix.mulVec_sub, Matrix.mulVec_smul, hc'.1, hc.1],
         by simp [c₃, hc'.2, hc.2]⟩,
        fun i hi => Finset.mem_erase.mpr ⟨fun h => by
            simp [h, c₃, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hi₀)] at hi,
          by_contra fun h => by
            simp [c₃, show c' i.succ = 0 by grind [mem_masseyDualSupport],
              show c i.succ = 0 by grind [mem_masseyDualSupport]] at hi⟩⟩
  · rintro ⟨c, ⟨⟨hc, hmin⟩, rfl⟩, _⟩
    refine ⟨masseyAuthorized_of_dualCodeword G hc, fun B hBsub hBauth => ?_⟩
    obtain ⟨c', hc', hc'sub⟩ := (massey_authorized_iff_exists_dualCodeword G B).mp hBauth
    exact not_lt_of_ge hc'sub (hmin c' hc' (hc'sub.trans hBsub.subset) ▸ hBsub)

section MasseyToMSP

private def masseyShear [NeZero k] (w : Fin k → F) (hw : w 0 ≠ 0) :
    (Fin k → F) ≃ₗ[F] (Fin k → F) where
  toFun x j := if j = 0 then (w 0)⁻¹ * x 0 else x j - (w 0)⁻¹ * x 0 * w j
  invFun y j := if j = 0 then y 0 * w 0 else y j + y 0 * w j
  map_add' _ _ := funext fun j => by by_cases hj : j = 0 <;> simp [hj] <;> ring
  map_smul' _ _ := funext fun j => by by_cases hj : j = 0 <;> simp [hj] <;> ring
  left_inv _ := funext fun j => by
    by_cases hj : j = 0 <;> simp [hj, mul_right_comm, inv_mul_cancel₀ hw]
  right_inv _ := funext fun j => by
    by_cases hj : j = 0 <;> simp [hj, mul_left_comm, inv_mul_cancel₀ hw]

private def masseyTargetEquiv [NeZero k] (v₀ : Fin k → F) (r₀ : Fin k) (hv₀ : v₀ r₀ ≠ 0) :
    (Fin k → F) ≃ₗ[F] (Fin k → F) :=
  let sw := LinearEquiv.funCongrLeft F F (Equiv.swap (0 : Fin k) r₀)
  sw.trans (masseyShear (sw v₀) (by simpa [sw] using hv₀))

private noncomputable def masseyPivot (v₀ : Fin k → F) (hv₀ : v₀ ≠ 0) :
    {r₀ : Fin k // v₀ r₀ ≠ 0} :=
  open Classical in
  let r₀ := Classical.choose (Function.ne_iff.mp hv₀)
  ⟨r₀, Classical.choose_spec (Function.ne_iff.mp hv₀)⟩

private theorem massey_k_pos {v₀ : Fin k → F} (hv₀ : v₀ ≠ 0) : 0 < k :=
  Fin.pos (masseyPivot v₀ hv₀).val

private noncomputable def masseyFinCongr (v₀ : Fin k → F) (hv₀ : v₀ ≠ 0) :
    Fin ((k - 1) + 1) ≃ Fin k :=
  finCongr (Nat.sub_add_cancel (Nat.succ_le_of_lt (massey_k_pos hv₀)))

/-- Non-exposed matrix construction underlying `masseyMSP`. -/
noncomputable def masseyMSPMatrix (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (i : Fin n) :
    Matrix (Fin 1) (Fin ((k - 1) + 1)) F :=
  fun _ j =>
    let _ : NeZero k := ⟨(massey_k_pos htarget).ne'⟩
    let p := masseyPivot (masseyTargetCol G) htarget
    masseyTargetEquiv (masseyTargetCol G) p.val p.property (masseyPartyCol G i)
      (masseyFinCongr (masseyTargetCol G) htarget j)

/-- Embed a generator matrix `G` with `masseyTargetCol G ≠ 0` into a `MonotoneSpanProgram` over
`Fin n` with `1` row per party and `tailDim = k - 1`. -/
@[expose] noncomputable def masseyMSP (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) : MonotoneSpanProgram F (Fin n) where
  tailDim := k - 1
  rowDim _ := 1
  matrix := masseyMSPMatrix G htarget

private noncomputable def masseyCoordEquiv (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    (Fin k → F) ≃ₗ[F] (Fin ((masseyMSP G htarget).tailDim + 1) → F) :=
  let _ : NeZero k := ⟨(massey_k_pos htarget).ne'⟩
  let p := masseyPivot (masseyTargetCol G) htarget
  (masseyTargetEquiv (masseyTargetCol G) p.val p.property).trans
    (LinearEquiv.funCongrLeft F F (masseyFinCongr (masseyTargetCol G) htarget))

private theorem masseyCoordEquiv_target (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    masseyCoordEquiv G htarget (masseyTargetCol G) = (masseyMSP G htarget).target := by
  have : NeZero k := ⟨(massey_k_pos htarget).ne'⟩
  have hv := (masseyPivot (masseyTargetCol G) htarget).property
  ext j
  change masseyTargetEquiv (masseyTargetCol G) _ hv (masseyTargetCol G)
    (masseyFinCongr (masseyTargetCol G) htarget j) = Pi.single (M := fun _ => F) 0 1 j
  have hj0 : masseyFinCongr (masseyTargetCol G) htarget j = 0 ↔ j = 0 := by
    simp only [Fin.ext_iff, masseyFinCongr, Fin.val_zero]
    exact Iff.rfl
  simp only [masseyTargetEquiv, masseyShear, LinearEquiv.trans_apply,
    LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Equiv.swap_apply_left, hj0, Pi.single_apply]
  split_ifs <;> simp [inv_mul_cancel₀ hv]

/-- Acceptance of `masseyMSP G htarget` coincides with `masseyAccessStructure G`. -/
@[simp]
theorem masseyMSP_accepts_iff (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (A : Finset (Fin n)) :
    (masseyMSP G htarget).Accepts A ↔ (masseyAccessStructure G).authorized A := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul,
    masseyAccessStructure_authorized_iff_exists_weights]
  have hmul (i : Fin n) (v : Fin ((masseyMSP G htarget).rowDim i) → F) :
      v ᵥ* (masseyMSP G htarget).matrix i =
        masseyCoordEquiv G htarget (v ⟨0, Nat.zero_lt_one⟩ • masseyPartyCol G i) :=
    (Matrix.vecMul_eq_sum ..).trans <|
      (Fin.sum_univ_one _).trans (map_smul (masseyCoordEquiv G htarget) _ _).symm
  exact ⟨fun ⟨w, hw⟩ => ⟨fun i => w i ⟨0, Nat.zero_lt_one⟩, (masseyCoordEquiv G htarget).injective
      (by simpa only [map_sum, masseyCoordEquiv_target, ← hmul] using hw)⟩,
    fun ⟨w, hw⟩ => ⟨fun i _ => w i, by simp only [hmul, ← map_sum, hw, masseyCoordEquiv_target]⟩⟩

/-- The access structure of `masseyMSP G htarget` is equal to `masseyAccessStructure G`. -/
theorem masseyMSP_accessStructure (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    (masseyMSP G htarget).accessStructure = masseyAccessStructure G :=
  AccessStructure.ext <| funext fun _ => propext (masseyMSP_accepts_iff G htarget _)

/-- The coordinate change on encoding vectors dual to `masseyCoordEquiv`: `u ↦ u ᵥ* M'`, where
`M'` is the matrix of the inverse of `masseyCoordEquiv`. It sends an encoding vector `u` of `G` to
the vector `(secret, ρ)` whose `masseyMSP` shares are the party coordinates of `u ᵥ* G`. -/
private noncomputable def masseyAdjointEquiv (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) :
    (Fin k → F) ≃ₗ[F] (Fin ((masseyMSP G htarget).tailDim + 1) → F) :=
  Matrix.toLinearEquivRight'OfInv
    (M := LinearMap.toMatrix' (masseyCoordEquiv G htarget).toLinearMap)
    (M' := LinearMap.toMatrix' (masseyCoordEquiv G htarget).symm.toLinearMap)
    (by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id])
    (by rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id])

/-- `masseyAdjointEquiv` is the transpose of the inverse of `masseyCoordEquiv`: together they
preserve the dot product. -/
private theorem masseyCoordEquiv_dotProduct_masseyAdjointEquiv
    (G : Matrix (Fin k) (Fin (n + 1)) F) (htarget : masseyTargetCol G ≠ 0) (x u : Fin k → F) :
    dotProduct (masseyCoordEquiv G htarget x) (masseyAdjointEquiv G htarget u) =
      dotProduct x u := by
  change dotProduct ((masseyCoordEquiv G htarget).toLinearMap x)
    (u ᵥ* LinearMap.toMatrix' (masseyCoordEquiv G htarget).symm.toLinearMap) = _
  rw [← LinearMap.toMatrix'_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp,
    LinearMap.toMatrix'_id, Matrix.vecMul_one, dotProduct_comm]

private theorem masseyAdjointEquiv_apply_zero (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (u : Fin k → F) :
    masseyAdjointEquiv G htarget u 0 = (u ᵥ* G) 0 := by
  have h := masseyCoordEquiv_dotProduct_masseyAdjointEquiv G htarget (masseyTargetCol G) u
  rw [masseyCoordEquiv_target, MonotoneSpanProgram.target, single_one_dotProduct] at h
  exact h.trans (dotProduct_comm _ _)

private theorem masseyAdjointEquiv_party (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (u : Fin k → F) (i : Fin n) :
    dotProduct ((masseyMSP G htarget).matrix i ⟨0, Nat.zero_lt_one⟩)
        (masseyAdjointEquiv G htarget u) = (u ᵥ* G) i.succ :=
  (masseyCoordEquiv_dotProduct_masseyAdjointEquiv G htarget (masseyPartyCol G i) u).trans
    (dotProduct_comm _ _)

/-- Every `linearShare (masseyMSP G htarget) ρ secret` realizes an actual codeword `u ᵥ* G` of
`G` with `(u ᵥ* G) 0 = secret` and `(u ᵥ* G) i.succ = linearShare ... i ⟨0, Nat.zero_lt_one⟩`. -/
theorem masseyCodeword_of_linearShare (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (ρ : LinearKey (masseyMSP G htarget)) (secret : F) :
    ∃ u : Fin k → F,
      (u ᵥ* G) 0 = secret ∧
        ∀ i : Fin n,
          (u ᵥ* G) i.succ =
            linearShare (masseyMSP G htarget) ρ secret i ⟨0, Nat.zero_lt_one⟩ :=
  ⟨(masseyAdjointEquiv G htarget).symm (Fin.cons secret ρ),
    by simp [← masseyAdjointEquiv_apply_zero G htarget],
    fun i => (masseyAdjointEquiv_party G htarget _ i).symm.trans
      (by simp [linearShare, Matrix.mulVec])⟩

/-- Conversely, every codeword `u ᵥ* G` of `G` arises from a `(secret, ρ)` pair of
`masseyMSP G htarget`. -/
theorem linearShare_of_masseyCodeword (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (u : Fin k → F) :
    ∃ (secret : F) (ρ : LinearKey (masseyMSP G htarget)),
      (u ᵥ* G) 0 = secret ∧
        ∀ i : Fin n,
          linearShare (masseyMSP G htarget) ρ secret i ⟨0, Nat.zero_lt_one⟩ =
            (u ᵥ* G) i.succ :=
  ⟨masseyAdjointEquiv G htarget u 0, Fin.tail (masseyAdjointEquiv G htarget u),
    (masseyAdjointEquiv_apply_zero G htarget u).symm, fun i => by
      rw [← masseyAdjointEquiv_party G htarget u i, linearShare, Matrix.mulVec_apply]
      exact congrArg (dotProduct _) (Fin.cons_self_tail _)⟩

end MasseyToMSP

section MasseyDistributional

/-- Finset of encoding row vectors `u : Fin k → F` whose codeword encodes `secret` at coordinate
`0`. -/
@[expose] noncomputable def masseySecretVectorFinset (G : Matrix (Fin k) (Fin (n + 1)) F)
    [Fintype F] [DecidableEq F] (secret : F) : Finset (Fin k → F) :=
  Finset.univ.filter fun u : Fin k → F => (u ᵥ* G) 0 = secret

@[simp]
theorem mem_masseySecretVectorFinset (G : Matrix (Fin k) (Fin (n + 1)) F)
    [Fintype F] [DecidableEq F] (u : Fin k → F) (secret : F) :
    u ∈ masseySecretVectorFinset G secret ↔ (u ᵥ* G) 0 = secret := by
  simp [masseySecretVectorFinset]

private noncomputable def equivLinearKeySecretVectors (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    LinearKey (masseyMSP G htarget) ≃ masseySecretVectorFinset G secret where
  toFun ρ := ⟨(masseyAdjointEquiv G htarget).symm (Fin.cons secret ρ), by
    rw [mem_masseySecretVectorFinset, ← masseyAdjointEquiv_apply_zero G htarget,
      LinearEquiv.apply_symm_apply, Fin.cons_zero]⟩
  invFun u := Fin.tail (masseyAdjointEquiv G htarget u.val)
  left_inv ρ := by simp
  right_inv u := Subtype.ext <| (masseyAdjointEquiv G htarget).injective <| by
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (Fin.cons · _)
      ((masseyAdjointEquiv_apply_zero G htarget u.val).trans
        ((mem_masseySecretVectorFinset ..).mp u.property)).symm).trans (Fin.cons_self_tail _)

/-- Every secret value admits at least one encoding vector when `masseyTargetCol G ≠ 0`. -/
theorem masseySecretVectorFinset_nonempty (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    (masseySecretVectorFinset G secret).Nonempty :=
  let u := equivLinearKeySecretVectors G htarget secret 0
  ⟨u.val, u.property⟩

/-- `|F| ^ (k - 1)` encoding vectors in `Fin k → F` encode any given `secret : F`. -/
theorem card_masseySecretVectorFinset (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    (masseySecretVectorFinset G secret).card = Fintype.card F ^ (k - 1) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (equivLinearKeySecretVectors G htarget secret)]
  exact (Fintype.card_fun (α := Fin (k - 1))).trans (by simp)

/-- Codeword share distribution of Massey's scheme over a finite field `F`: sample an encoding
vector `u` uniformly from `{u | (u ᵥ* G) 0 = secret}` and output the party shares
`fun i => (u ᵥ* G) i.succ`. -/
@[expose] noncomputable def masseyCodewordDist (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    PMF (Fin n → F) :=
  (uniformOfFinset (masseySecretVectorFinset G secret)
      (masseySecretVectorFinset_nonempty G htarget secret)).map
    fun u i => (u ᵥ* G) i.succ

/-- Reparameterize `masseyCodewordDist G htarget secret` as the pushforward of uniform keys
`LinearKey (masseyMSP G htarget)` via `equivLinearKeySecretVectors`. -/
private theorem masseyCodewordDist_eq_map_linearKey (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    masseyCodewordDist G htarget secret =
      (uniformOfFintype (LinearKey (masseyMSP G htarget))).map fun ρ i =>
        (((masseyAdjointEquiv G htarget).symm (Fin.cons secret ρ)) ᵥ* G) i.succ := by
  let _ := (masseySecretVectorFinset_nonempty G htarget secret).coe_sort
  rw [masseyCodewordDist, ← Cslib.Probability.PMF.uniformOfFintype_finset_map_val, PMF.map_comp]
  relabel_uniform (equivLinearKeySecretVectors G htarget secret)

/-- Sharing `secret` with a uniform key under the span program `masseyMSP G htarget` has the
codeword share distribution `masseyCodewordDist G htarget secret`. -/
theorem shareDist_masseyMSP_eq_masseyCodewordDist (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    ((linearUniformAccessScheme (masseyMSP G htarget)).shareDist
        (uniformOfFintype (LinearKey (masseyMSP G htarget))) secret).map
      (fun sh i => sh i ⟨0, Nat.zero_lt_one⟩) =
      masseyCodewordDist G htarget secret := by
  rw [masseyCodewordDist_eq_map_linearKey, AccessScheme.shareDist, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ρ => funext fun i => ?_)
  simpa [linearUniformAccessScheme, linearAccessScheme, AccessScheme.monoSources,
    linearShare, Matrix.mulVec] using
    masseyAdjointEquiv_party G htarget ((masseyAdjointEquiv G htarget).symm (Fin.cons secret ρ)) i

/-- Affine codeword fiber `{c : Fin (n + 1) → F // (∃ u, u ᵥ* G = c) ∧ c 0 = secret}` of generator
matrix `G` for a fixed `secret : F`. -/
abbrev MasseyCodewordFiber (G : Matrix (Fin k) (Fin (n + 1)) F) (secret : F) : Type _ :=
  {c : Fin (n + 1) → F // (∃ u : Fin k → F, u ᵥ* G = c) ∧ c 0 = secret}

/-- Every secret admits at least one codeword in `MasseyCodewordFiber G secret` when
`masseyTargetCol G ≠ 0`. -/
theorem nonempty_masseyCodewordFiber (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) (secret : F) :
    Nonempty (MasseyCodewordFiber G secret) :=
  let ⟨u, hu0, _⟩ := masseyCodeword_of_linearShare G htarget 0 secret
  ⟨⟨u ᵥ* G, ⟨u, rfl⟩, hu0⟩⟩

/-- Joint uniformity: drawing `secret` uniformly in `F` and sharing via `masseyCodewordDist`
induces the exact distribution of `(u ᵥ* G) 0` paired with `(u ᵥ* G) i.succ` for uniform
`u : Fin k → F`. -/
theorem joint_masseyShareDist_eq_uniform (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] :
    ((uniformOfFintype F).bind fun secret =>
        (masseyCodewordDist G htarget secret).map fun sh => (secret, sh)) =
      (uniformOfFintype (Fin k → F)).map fun u =>
        ((u ᵥ* G) 0, fun i : Fin n => (u ᵥ* G) i.succ) := by
  simp_rw [masseyCodewordDist_eq_map_linearKey]
  relabel_uniform ((Fin.consEquiv fun _ => F).trans (masseyAdjointEquiv G htarget).symm.toEquiv)
    with p
  exact Prod.ext (by simp [← masseyAdjointEquiv_apply_zero G htarget]) rfl

/-- Rank-independent codeword uniformity: for every generator matrix `G` with
`masseyTargetCol G ≠ 0` (even when rows are linearly dependent), prepending `secret` to
`masseyCodewordDist G htarget secret` gives the uniform distribution over
`MasseyCodewordFiber G secret`. -/
theorem masseyCodewordDist_eq_uniform (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) [Fintype F] [DecidableEq F] (secret : F) :
    letI : Nonempty (MasseyCodewordFiber G secret) :=
      nonempty_masseyCodewordFiber G htarget secret
    (masseyCodewordDist G htarget secret).map (Fin.cons secret) =
      (uniformOfFintype (MasseyCodewordFiber G secret)).map Subtype.val := by
  let _ := nonempty_masseyCodewordFiber G htarget secret
  let _ := Finset.nonempty_coe_sort.mpr (masseySecretVectorFinset_nonempty G htarget secret)
  let toCW : masseySecretVectorFinset G secret → MasseyCodewordFiber G secret :=
    fun u => ⟨u.val ᵥ* G, ⟨u.val, rfl⟩, (mem_masseySecretVectorFinset G u.val secret).mp u.property⟩
  have huni : (uniformOfFintype (masseySecretVectorFinset G secret)).map toCW =
      uniformOfFintype (MasseyCodewordFiber G secret) := by
    simpa [uniformOfFintype] using
      Cslib.Probability.PMF.uniformOfFintype_map_eq_uniformOfFinset_of_equiv toCW
        Finset.univ Finset.univ_nonempty (fun _ => Finset.mem_univ _) fun c₁ _ c₂ _ => by
        obtain ⟨u₁, hu₁⟩ := c₁.property.1
        obtain ⟨u₂, hu₂⟩ := c₂.property.1
        have hΔ : (u₂ - u₁) ᵥ* G = c₂.val - c₁.val := by rw [Matrix.sub_vecMul, hu₁, hu₂]
        exact ⟨Equiv.subtypeEquiv (Equiv.addRight (u₂ - u₁)) fun u => by
            simp [Matrix.add_vecMul, hΔ, c₁.property.2, c₂.property.2],
          fun u => by simp [toCW, Subtype.ext_iff, Matrix.add_vecMul, hΔ, ← eq_sub_iff_add_eq]⟩
  rw [← huni, masseyCodewordDist, ← Cslib.Probability.PMF.uniformOfFintype_finset_map_val,
    PMF.map_comp, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) <| funext fun u =>
    (congrArg (Fin.cons · (Fin.tail (u.val ᵥ* G)))
      ((mem_masseySecretVectorFinset ..).mp u.property).symm).trans (Fin.cons_self_tail _)

end MasseyDistributional

end Massey

section MasseyWeightReconstruction

variable {F : Type*} [Field F] {k n : ℕ}

/-- Any linear combination `∑ i : A, w i • masseyPartyCol G i.val = masseyTargetCol G`
reconstructs `secret` from `linearShare (masseyMSP G htarget) ρ secret` without invoking
`Classical.choose`. -/
theorem massey_weight_sum_eq (G : Matrix (Fin k) (Fin (n + 1)) F)
    (htarget : masseyTargetCol G ≠ 0) {A : Finset (Fin n)} (w : A → F)
    (hw : ∑ i : A, w i • masseyPartyCol G i.val = masseyTargetCol G)
    (ρ : LinearKey (masseyMSP G htarget)) (secret : F) :
    ∑ i : A, w i * linearShare (masseyMSP G htarget) ρ secret i.val ⟨0, Nat.zero_lt_one⟩ =
      secret := by
  obtain ⟨u, rfl, hui⟩ := masseyCodeword_of_linearShare G htarget ρ secret
  simpa only [← hui] using massey_codeword_reconstruct G w hw u

end MasseyWeightReconstruction

section MSPAccessComposition

variable {F Party : Type*} [Field F]

/-- `P₁.or P₂` recognizes the union access structure `P₁.accessStructure.union P₂.accessStructure`.
-/
theorem or_accessStructure (P₁ P₂ : MonotoneSpanProgram F Party) :
    (P₁.or P₂).accessStructure = P₁.accessStructure.union P₂.accessStructure :=
  AccessStructure.ext <| funext fun _ => propext (MonotoneSpanProgram.or_accepts_iff P₁ P₂ _)

/-- `P₁.and P₂` recognizes the intersection access structure
`P₁.accessStructure.inter P₂.accessStructure`. -/
theorem and_accessStructure (P₁ P₂ : MonotoneSpanProgram F Party) :
    (P₁.and P₂).accessStructure = P₁.accessStructure.inter P₂.accessStructure :=
  AccessStructure.ext <| funext fun _ => propext (MonotoneSpanProgram.and_accepts_iff P₁ P₂ _)

/-- Left share block of `P₁.or P₂` equals `linearShare P₁ k₁ secret`. -/
theorem linearShare_or_inl (P₁ P₂ : MonotoneSpanProgram F Party)
    (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F) (i : Party) (r₁ : Fin (P₁.rowDim i)) :
    linearShare (P₁.or P₂) (Fin.append k₁ k₂) secret i (finSumFinEquiv (Sum.inl r₁)) =
      linearShare P₁ k₁ secret i r₁ :=
  MonotoneSpanProgram.or_mulVec_inl P₁ P₂ i secret k₁ k₂ r₁

/-- Right share block of `P₁.or P₂` equals `linearShare P₂ k₂ secret`. -/
theorem linearShare_or_inr (P₁ P₂ : MonotoneSpanProgram F Party)
    (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F) (i : Party) (r₂ : Fin (P₂.rowDim i)) :
    linearShare (P₁.or P₂) (Fin.append k₁ k₂) secret i (finSumFinEquiv (Sum.inr r₂)) =
      linearShare P₂ k₂ secret i r₂ :=
  MonotoneSpanProgram.or_mulVec_inr P₁ P₂ i secret k₁ k₂ r₂

/-- Left share block of `P₁.and P₂` shares `secret - rSplit` under `P₁`. -/
theorem linearShare_and_inl (P₁ P₂ : MonotoneSpanProgram F Party)
    (rSplit : F) (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F)
    (i : Party) (r₁ : Fin (P₁.rowDim i)) :
    linearShare (P₁.and P₂) (Fin.cons (α := fun _ => F) rSplit (Fin.append k₁ k₂)) secret i
        (finSumFinEquiv (Sum.inl r₁)) =
      linearShare P₁ k₁ (secret - rSplit) i r₁ :=
  MonotoneSpanProgram.and_mulVec_inl P₁ P₂ i secret rSplit k₁ k₂ r₁

/-- Right share block of `P₁.and P₂` shares `rSplit` under `P₂`. -/
theorem linearShare_and_inr (P₁ P₂ : MonotoneSpanProgram F Party)
    (rSplit : F) (k₁ : LinearKey P₁) (k₂ : LinearKey P₂) (secret : F)
    (i : Party) (r₂ : Fin (P₂.rowDim i)) :
    linearShare (P₁.and P₂) (Fin.cons (α := fun _ => F) rSplit (Fin.append k₁ k₂)) secret i
        (finSumFinEquiv (Sum.inr r₂)) =
      linearShare P₂ k₂ rSplit i r₂ :=
  MonotoneSpanProgram.and_mulVec_inr P₁ P₂ i secret rSplit k₁ k₂ r₂

end MSPAccessComposition

section MSPDistributional

variable {F Party : Type*} [Field F]

/-- Share distribution of `P₁.or P₂`: sharing `secret` under a uniform key independently shares
`secret` under `P₁` and `P₂` and concatenates each party's blocks. -/
theorem shareDist_linearUniformAccessScheme_or (P₁ P₂ : MonotoneSpanProgram F Party)
    [Fintype F] (secret : F) :
    (linearUniformAccessScheme (P₁.or P₂)).shareDist
        (uniformOfFintype (LinearKey (P₁.or P₂))) secret =
      ((linearUniformAccessScheme P₁).shareDist (uniformOfFintype (LinearKey P₁)) secret).bind
        fun sh₁ =>
          ((linearUniformAccessScheme P₂).shareDist (uniformOfFintype (LinearKey P₂)) secret).map
            fun sh₂ =>
              (fun i => Fin.append (sh₁ i) (sh₂ i) : (i : Party) → LinearShare (P₁.or P₂) i) := by
  simp only [AccessScheme.shareDist]
  relabel_uniform (Fin.appendEquiv P₁.tailDim P₂.tailDim) with p
  exact funext fun i =>
    ((Fin.append_castAdd_natAdd (m := P₁.rowDim i) (n := P₂.rowDim i)).symm.trans
      (congrArg₂ Fin.append (funext (linearShare_or_inl P₁ P₂ p.1 p.2 secret i))
        (funext (linearShare_or_inr P₁ P₂ p.1 p.2 secret i)))).symm

/-- Share distribution of `P₁.and P₂`: sharing `secret` under a uniform key samples a uniform mask
`rSplit : F`, independently shares `secret - rSplit` under `P₁` and `rSplit` under `P₂`, and
concatenates each party's blocks. -/
theorem shareDist_linearUniformAccessScheme_and (P₁ P₂ : MonotoneSpanProgram F Party)
    [Fintype F] (secret : F) :
    (linearUniformAccessScheme (P₁.and P₂)).shareDist
        (uniformOfFintype (LinearKey (P₁.and P₂))) secret =
      (uniformOfFintype F).bind fun rSplit =>
        ((linearUniformAccessScheme P₁).shareDist
            (uniformOfFintype (LinearKey P₁)) (secret - rSplit)).bind fun sh₁ =>
          ((linearUniformAccessScheme P₂).shareDist
              (uniformOfFintype (LinearKey P₂)) rSplit).map
            fun sh₂ =>
              (fun i => Fin.append (sh₁ i) (sh₂ i) : (i : Party) → LinearShare (P₁.and P₂) i) := by
  simp only [AccessScheme.shareDist]
  relabel_uniform (((Equiv.refl F).prodCongr (Fin.appendEquiv P₁.tailDim P₂.tailDim)).trans
    (Fin.consEquiv fun _ => F)) with p
  exact funext fun i =>
    ((Fin.append_castAdd_natAdd (m := P₁.rowDim i) (n := P₂.rowDim i)).symm.trans
      (congrArg₂ Fin.append (funext (linearShare_and_inl P₁ P₂ p.1 p.2.1 p.2.2 secret i))
        (funext (linearShare_and_inr P₁ P₂ p.1 p.2.1 p.2.2 secret i)))).symm

end MSPDistributional

section PosFormulaMSP

open Cslib.Circuits.Boolean

variable {n : ℕ}

/-- The monotone span program of a positive formula, after Karchmer and Wigderson (1993): a
variable becomes `singleton`, and `∧` and `∨` become `and` and `or`. The field `F` is arbitrary. -/
@[expose] def posFormulaMSP (F : Type*) [Field F] :
    PosFormula n → MonotoneSpanProgram F (Fin n)
  | .var i => MonotoneSpanProgram.singleton F i
  | .and L R => (posFormulaMSP F L).and (posFormulaMSP F R)
  | .or L R => (posFormulaMSP F L).or (posFormulaMSP F R)

@[simp]
theorem posFormulaMSP_tailDim (F : Type*) [Field F] :
    ∀ φ : PosFormula n, (posFormulaMSP F φ).tailDim = φ.numAnd := by
  intro φ
  induction φ <;> simp_all [posFormulaMSP, MonotoneSpanProgram.singleton,
    MonotoneSpanProgram.and, MonotoneSpanProgram.or]

@[simp]
theorem posFormulaMSP_rowDim (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) (p : Fin n), (posFormulaMSP F φ).rowDim p = φ.partyLeafCount p := by
  intro φ p
  induction φ <;>
    simp_all [posFormulaMSP, MonotoneSpanProgram.singleton, PosFormula.partyLeafCount, eq_comm]

/-- `posFormulaMSP F φ` accepts coalition `s` iff `φ.accessStructure.authorized s`. -/
@[simp]
theorem posFormulaMSP_accepts_iff (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) (s : Finset (Fin n)),
      (posFormulaMSP F φ).Accepts s ↔ φ.accessStructure.authorized s := by
  intro φ s
  induction φ <;>
    simp_all [posFormulaMSP, MonotoneSpanProgram.singleton_accepts_iff,
      MonotoneSpanProgram.and_accepts_iff, MonotoneSpanProgram.or_accepts_iff,
      PosFormula.accessStructure]

/-- The access structure realized by `posFormulaMSP F φ` equals `φ.accessStructure`. -/
theorem posFormulaMSP_accessStructure (F : Type*) [Field F] (φ : PosFormula n) :
    (posFormulaMSP F φ).accessStructure = φ.accessStructure :=
  AccessStructure.ext <| funext fun _ => propext (posFormulaMSP_accepts_iff F φ _)

/-- Per-party bijection between Benaloh–Leichter share trees `BenalohLeichter.Share F p φ` and
span-program share vectors `LinearShare (posFormulaMSP F φ) p`: the shares of the two subformulas
are concatenated. -/
@[expose] def posFormulaPartyShareEquiv (F : Type*) [Field F] :
    (φ : PosFormula n) → (p : Fin n) →
      BenalohLeichter.Share F p φ ≃ LinearShare (posFormulaMSP F φ) p
  | .var i, p =>
      if hp : p = i then
        have h1 : (posFormulaMSP F (.var i)).rowDim p = 1 := by
          simp [posFormulaMSP, MonotoneSpanProgram.singleton, hp]
        { toFun := fun sh _ => sh ⟨hp.symm⟩
          invFun := fun g _ => g (Fin.cast h1.symm 0)
          left_inv := fun sh => funext fun h => congrArg sh (Subsingleton.elim h ⟨hp.symm⟩)
          right_inv := fun g => funext fun r =>
            congrArg g (Fin.ext (by
              have hlt : r.val < 1 := h1 ▸ r.isLt
              have h0 : (Fin.cast h1.symm (0 : Fin 1)).val = 0 := rfl
              omega)) }
      else
        { toFun := fun _ r =>
            Fin.elim0 (r.cast (by simp [posFormulaMSP, MonotoneSpanProgram.singleton, hp]))
          invFun := fun _ ⟨h⟩ => absurd h.symm hp
          left_inv := fun _ => funext fun ⟨h⟩ => absurd h.symm hp
          right_inv := fun _ => funext fun r =>
            Fin.elim0 (r.cast (by simp [posFormulaMSP, MonotoneSpanProgram.singleton, hp])) }
  | .and L R, p | .or L R, p =>
      ((posFormulaPartyShareEquiv F L p).prodCongr (posFormulaPartyShareEquiv F R p)).trans
        (Fin.appendEquiv _ _)

/-- Bijection between full share profiles of `BenalohLeichter.uniformScheme φ F` and
`linearUniformAccessScheme (posFormulaMSP F φ)`. -/
@[expose] def posFormulaShareEquiv (F : Type*) [Field F] (φ : PosFormula n) :
    ((p : Fin n) → BenalohLeichter.Share F p φ) ≃
      ((p : Fin n) → LinearShare (posFormulaMSP F φ) p) :=
  Equiv.piCongrRight (posFormulaPartyShareEquiv F φ)

/-- Over a finite field `F`, uniform linear secret sharing on the span program `posFormulaMSP F φ`
has the share distribution of `BenalohLeichter.uniformScheme φ F`, relabeled by
`posFormulaShareEquiv F φ`. -/
theorem shareDist_linearUniformAccessScheme_posFormula (F : Type*) [Field F] [Fintype F] :
    ∀ (φ : PosFormula n) (secret : F),
      (linearUniformAccessScheme (posFormulaMSP F φ)).shareDist
          (uniformOfFintype (LinearKey (posFormulaMSP F φ))) secret =
        ((BenalohLeichter.uniformScheme φ F).shareDist
            (uniformOfFintype (BenalohLeichter.Randomness F φ)) secret).map
          (posFormulaShareEquiv F φ)
  | .var i, secret => by
      simp only [AccessScheme.shareDist, PMF.map_comp, Function.comp_def]
      let e : LinearKey (posFormulaMSP F (.var i)) ≃ PUnit :=
        ⟨fun _ => PUnit.unit, fun _ => Fin.elim0,
          fun _ => funext fun j => Fin.elim0 j, fun ⟨⟩ => rfl⟩
      relabel_uniform e with r
      funext p s
      by_cases hp : p = i
      · subst hp
        change (Matrix.mulVec ((posFormulaMSP F (.var p)).matrix p) (Fin.cons secret _)) s =
          posFormulaPartyShareEquiv F (.var p) p
            (BenalohLeichter.share (F := .var p) PUnit.unit secret p) s
        rw [Matrix.mulVec_apply, dotProduct, posFormulaPartyShareEquiv.eq_1]
        simp only [↓reduceDIte, BenalohLeichter.share]
        exact (Fin.sum_univ_one _).trans (one_mul secret)
      · exact Fin.elim0 (s.cast (by simp [posFormulaMSP, MonotoneSpanProgram.singleton, hp]))
  | .or L R, secret => by
      refine (shareDist_linearUniformAccessScheme_or ..).trans ?_
      rw [shareDist_linearUniformAccessScheme_posFormula F L,
        shareDist_linearUniformAccessScheme_posFormula F R]
      simp only [AccessScheme.shareDist, PMF.bind_map, PMF.map_comp, Function.comp_def,
        Cslib.Probability.PMF.uniformOfFintype_bind_map]
      relabel_uniform (Equiv.cast rfl :
        (BenalohLeichter.Randomness F L × BenalohLeichter.Randomness F R) ≃
          BenalohLeichter.Randomness F (L.or R))
  | .and L R, secret => by
      refine (shareDist_linearUniformAccessScheme_and ..).trans ?_
      simp_rw [shareDist_linearUniformAccessScheme_posFormula F L,
        shareDist_linearUniformAccessScheme_posFormula F R]
      simp only [AccessScheme.shareDist, PMF.bind_map, PMF.map_comp, Function.comp_def,
        Cslib.Probability.PMF.uniformOfFintype_bind_map]
      relabel_uniform ((((Equiv.subLeft secret).prodCongr (Equiv.refl _)).trans (Equiv.cast rfl)) :
        (F × BenalohLeichter.Randomness F L × BenalohLeichter.Randomness F R) ≃
          BenalohLeichter.Randomness F (L.and R)) with r
      rcases r with ⟨rSplit, _, rR⟩
      funext p
      exact congrArg (fun x => Fin.append _
        (posFormulaPartyShareEquiv F R p (BenalohLeichter.share rR x p)))
        (sub_sub_cancel secret rSplit).symm

end PosFormulaMSP

end Cslib.Crypto.Protocols.SecretSharing
